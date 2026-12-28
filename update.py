#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Tango-Kalender Steiermark, Kärnten, Wien & Slowenien.

Ruft die Quellen ab und erzeugt kalender.html aus vorlage.html.
Braucht nur Python 3.9 oder neuer, keine Zusatzpakete.

Grundsätze
- Es werden keine Termine erfunden. Hochgerechnete Wochentermine und Einträge,
  die nur in Sammelkalendern stehen, sind als "unbestätigt" gekennzeichnet.
- Fällt eine Quelle aus, bleiben ihre alten Daten erhalten, und die Seite
  zeigt einen Hinweis.
- Facebook wird nicht automatisch ausgelesen, nur verlinkt.
- Mit TANGO_OEFFENTLICH=1 entsteht eine Fassung zum Veröffentlichen: ohne
  fremde Beschreibungstexte, ohne Kontaktdaten und ohne Quellen, die eine
  Weiterverwendung untersagen.
"""

import hashlib
import html
import json
import os
import re
import sys
import threading
import time
import unicodedata
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone

ORDNER = os.path.dirname(os.path.abspath(__file__))
VORLAGE = os.path.join(ORDNER, "vorlage.html")
AUSGABE = os.path.join(ORDNER, "kalender.html")
DATEN = os.path.join(ORDNER, "daten.json")
MANUELL = os.path.join(ORDNER, "manuell.json")
BETREIBER = os.path.join(ORDNER, "betreiber.txt")
ZAEHLER = os.path.join(ORDNER, "zaehler.txt")
OEFFENTLICH = os.environ.get("TANGO_OEFFENTLICH") == "1"

HEUTE = date.today()
AB = (HEUTE.replace(day=1) - timedelta(days=1)).replace(day=1)  # ab Vormonat
BIS = HEUTE + timedelta(days=400)
NEU_TAGE = 3            # so lange gilt ein Termin als neu hinzugekommen
SERIEN_WOCHEN = 8       # so weit werden reine Wochentermine hochgerechnet
KENNUNG = "Mozilla/5.0 (compatible; TangoKalender/1.0%s)" % ("" if OEFFENTLICH else "; privater Kalender")


# ---------------------------------------------------------------- Hilfsmittel

ANTWORT = threading.local()              # letzte Antwort je Abruf, nur für Fehlermeldungen


def hole(url, versuche=2, zeichensatz="iso-8859-15"):
    """Lädt eine Seite und gibt Text zurück. Wirft bei Fehlern eine Ausnahme."""
    for nr in range(versuche):
        try:
            anfrage = urllib.request.Request(url, headers={
                "User-Agent": KENNUNG, "Accept-Language": "de-AT,de;q=0.9,sl;q=0.8,en;q=0.7"})
            with urllib.request.urlopen(anfrage, timeout=25) as antwort:
                roh = antwort.read()
            break
        except Exception:
            if nr == versuche - 1:
                raise
            time.sleep(3)
    try:
        text = roh.decode("utf-8")
    except UnicodeDecodeError:
        text = roh.decode(zeichensatz, "replace")
    ANTWORT.text = text
    return text


def ohne_treffer():
    """Unterscheidet eine umgebaute Seite von einer Schutz- oder Wartungsseite."""
    text = als_text(getattr(ANTWORT, "text", ""))
    if len(text) < 500:
        return "Statt der Seite kam nur eine kurze Antwort (%d Zeichen: „%s“), vermutlich ein Schutz gegen " \
               "automatische Abrufe oder eine Wartung" % (len(text), einzeilig(text)[:70])
    return "Seite erreichbar, aber keine Termine erkannt (vermutlich umgebaut)"


def als_text(quelltext):
    """HTML zu Text, Blockelemente werden zu Zeilenumbrüchen."""
    t = re.sub(r"(?is)<(script|style|svg|noscript)\b.*?</\1>", " ", quelltext)
    t = re.sub(r"(?s)<!--.*?-->", "", t)
    t = re.sub(r"(?i)<br\s*/?>|</(p|div|li|h\d|tr|td|th|section|article)>", "\n", t)
    t = html.unescape(re.sub(r"<[^>]+>", " ", t))
    t = re.sub(r"[ \t\r\xa0\u200b]+", " ", t)
    return re.sub(r"\s*\n\s*", "\n", t).strip()


def einzeilig(t):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", t or ""))).strip()


def ohne_akzente(t):
    return "".join(c for c in unicodedata.normalize("NFKD", t.lower())
                   if not unicodedata.combining(c))


def zeitpunkt(tag, uhr):
    """tag: date, uhr: '20:00', '22.00' oder '24:00'."""
    std, minute = re.split(r"[:.]", uhr)
    return datetime(tag.year, tag.month, tag.day) + timedelta(hours=int(std), minutes=int(minute))


def spanne(tag, von, bis=None):
    """Beginn und Ende als ISO-Text. Ein Ende nach Mitternacht zählt zum Folgetag."""
    a = zeitpunkt(tag, von)
    if not bis:
        return iso(a), None
    b = zeitpunkt(tag, bis)
    if b <= a:
        b += timedelta(days=1)
    return iso(a), iso(b)


def iso(z):
    return z.strftime("%Y-%m-%dT%H:%M") if isinstance(z, datetime) else z.isoformat()


def termin(titel, art, start, ende=None, **rest):
    t = {"titel": titel, "art": art, "start": start, "ende": ende, "ort": "", "adresse": "",
         "stadt": "", "kontakt": "", "preis": "", "beschreibung": "",
         "status": "laut_quelle", "hinweise": [], "url": ""}
    t.update(rest)
    return t


MONATE = {n: i for i, namen in enumerate([
    "januar jänner january januarja", "februar feber february februarja", "märz march marec marca",
    "april aprila", "mai may maj maja", "juni june junij junija", "juli july julij julija",
    "august avgust avgusta", "september septembra", "oktober october oktobra",
    "november novembra", "dezember december decembra"], 1) for n in namen.split()}


def art_erkennen(titel, zusatz=""):
    """Leitet die Veranstaltungsart aus dem Titel ab, sonst aus Zusatzangaben."""
    regeln = [
        ("Practica", r"pr[aá]ctica|practilonga|praktika|praktik|praktikolonga"),
        ("Festival", r"festival|marathon|encuentro|tango[- ]?wochenende|tango vikend"),
        ("Workshop", r"workshop|seminar|delavnic|intensiv"),
        ("Konzert", r"konzert|koncert|concert|chanson|orquesta|konzertant"),
        ("Kurs", r"\bkurs|te[cč]aj|technique|tehnika|unterricht"),
        ("Show", r"\bshow|performance|theater|tanzabend mit show"),
        ("Milonga", r"milong|neolonga|neotango|modern tango|alternative tango"),
    ]
    # "Workshop & MILONGA" ist vor allem ein Tanzabend.
    if re.search(r"workshop\s*&\s*milonga", titel, re.I):
        return "Milonga"
    for text in (titel, zusatz):
        for art, muster in regeln:
            if re.search(muster, text, re.I):
                return art
    return "Sonstiges"


def preis_erkennen(text):
    m = re.search(r"(?:Eintritt|Entrance fee|Vstopnina|Prispevek)\b\s*:?\s*"
                  r"((?:EUR\s*)?\d+(?:[.,]\d+|[.,]-)?\s*(?:€|Euro|EUR)?(?:\s*pro Person)?"
                  r"(?:\s*\(erm[^)]*\))?|frei für|frei\b|Wertschätzungsbeitrag)", text, re.I)
    if not m:
        return ""
    p = m[1].strip()
    return "teilweise frei, siehe Beschreibung" if p.lower() == "frei für" else p


# Spielorte, so wie sie in den Quellen selbst angegeben sind.
SPIELORTE = [
    (r"donchev", "Tanzschule Iliyan Donchev", "Friedrichgasse 24, 8010 Graz", "Graz"),
    (r"tango-?\s?baustelle", "Tango-Baustelle", "Brückenkopfgasse 2 (Zugang Schiffgasse 6), 8020 Graz", "Graz"),
    (r"tanzvilla", "Tanzvilla am Geidorfplatz", "Geidorfplatz, Graz", "Graz"),
    (r"inffeldgasse", "TU Graz, Hörsaal i8", "Inffeldgasse 13, Graz", "Graz"),
    (r"pierre.{0,2}s caf", "Pierre’s Cafe & Bar", "Lendplatz, Graz", "Graz"),
    (r"atelier 12", "Atelier 12", "Münzgrabenstraße 24, Graz", "Graz"),
    (r"retzhof", "Schloss Retzhof", "Leibnitz", "Leibnitz"),
    (r"mo\.xx", "mo.xx", "Moserhofgasse 34a, 8010 Graz", "Graz"),
    (r"schauspielhaus graz", "Schauspielhaus Graz", "Graz", "Graz"),
    (r"vetrinj", "Vetrinjski dvor", "Vetrinjska ulica 30, Maribor", "Maribor"),
]

STEIERMARK = ("leibnitz kapfenberg leoben bruck weiz hartberg feldbach deutschlandsberg voitsberg "
              "gleisdorf fürstenfeld knittelfeld judenburg murau liezen schladming mürzzuschlag "
              "frohnleiten preding köflach zeltweg wagna gleinstätten pöllau gamlitz").split()
KAERNTEN = ("kärnten klagenfurt villach feldkirchen spittal wolfsberg st.veit völkermarkt hermagor velden "
            "ferlach ossiach pörtschach krumpendorf millstatt radenthein friesach bleiburg gmünd").split()
CELJE = "celje dobrna laško rogaška velenje žalec šentjur šmarje zreče konjice žreče".split()


def region(stadt):
    s = stadt.lower()
    if s.startswith("graz"):
        return "Graz"
    if any(s.startswith(x) for x in STEIERMARK) or s == "steiermark":
        return "Steiermark außerhalb von Graz"
    if any(s.replace(" ", "").replace("sankt", "st.").startswith(x) for x in KAERNTEN):
        return "Kärnten"
    if "wien" in s or "vienna" in s:
        return "Wien und Umgebung"
    if s.startswith("ljubljana"):
        return "Ljubljana"
    if s.startswith("maribor"):
        return "Maribor"
    if any(s.startswith(x) for x in CELJE):
        return "Celje und Umgebung"
    return "Übriges Slowenien"


def gruppe(stadt):
    """Auswahl auf der Seite. Zum Erkennen doppelter Termine dient weiterhin region()."""
    r = region(stadt)
    if r in ("Wien und Umgebung", "Kärnten"):
        return r
    return "Steiermark" if r in ("Graz", "Steiermark außerhalb von Graz") else "Slowenien"


# Veranstalter für die Auswahl auf der Seite: (Region, Muster für Titel, Ort und Quelle, Name).
# Der erste Treffer zählt. Was nirgends passt, steht unter SONSTIGE.
SONSTIGE = "Weitere Veranstalter"
VERANSTALTER = [
    ("Steiermark", r"donchev|\brecuerda\b", "Tanzschule Donchev"),
    ("Steiermark", r"conny & dado", "Tanzschule Conny & Dado"),
    ("Steiermark", r"tango-?\s?baustelle|viernes de milonga|milonga obra|h[eé]ctor & silvina|dúo ranas", "Tango-Baustelle"),
    ("Steiermark", r"tanzvilla", "Tanzvilla am Geidorfplatz"),
    ("Steiermark", r"tu graz", "Tango an der TU Graz"),
    ("Steiermark", r"pierre.{0,2}s caf|atelier 12", "Tevango (Pierre’s Cafe, Atelier 12)"),
    ("Steiermark", r"retzhof", "Schloss Retzhof"),
    ("Steiermark", r"gute geschichte", "Gute Geschichte, Kapfenberg"),
    ("Kärnten", r"tango sur\b", "Tango Sur"),
    ("Kärnten", r"amthof", "kultur-forum-amthof"),
    ("Slowenien", r"calesita", "Calesita Tango"),
    ("Slowenien", r"festivalito rural|milonguero\W*s[ií]\b", "Milonguero?Sí!"),
    ("Slowenien", r"la milonguita", "La Milonguita"),
    ("Slowenien", r"tangofestival|ljubljana tango festival|ljubljana international tango", "Ljubljana Tango Festival"),
    ("Slowenien", r"pingi", "Plesna šola Pingi"),
    ("Slowenien", r"matango|vetrinj", "MaTango"),
    ("Slowenien", r"tango\W{0,2}si\b|dijaški dom tabor", "Tango.si"),
    ("Slowenien", r"vija vaja|dobrna tango", "Vija Vaja"),
    ("Slowenien", r"ziva center|infinit[ao]", "Buenas Vibras"),
    ("Slowenien", r"studio ba tango|floortech", "Studio BA Tango"),
    ("Wien und Umgebung", r"morocha", "La Morocha"),
    ("Wien und Umgebung", r"osvaldo", "Osvaldo Tango Marathon"),
    ("Wien und Umgebung", r"vienna calling", "Vienna Calling"),
    ("Wien und Umgebung", r"amigos del tango|amigos practilonga", "Amigos del Tango"),
    ("Wien und Umgebung", r"tango mango", "Tango Mango"),
    ("Wien und Umgebung", r"one\s?tango salon|\bone tango\b|onederful", "ONE Tango"),
    ("Wien und Umgebung", r"lillis", "Lillis Ballroom"),
    ("Wien und Umgebung", r"galeria ideal", "Galeria Ideal"),
    ("Wien und Umgebung", r"abrazatango|tres mil|jessica gerdel", "Abrazatango"),
    ("Wien und Umgebung", r"acostango|schönbrunner str\. 58", "Studio Acostango"),
    ("Wien und Umgebung", r"sayaka", "Sayaka & Joscha"),
    ("Wien und Umgebung", r"martin maldonado", "Martin Maldonado"),
    ("Wien und Umgebung", r"rafael ramirez|be tango\. be art", "Nastasja Sas & Rafael Ramirez"),
    ("Wien und Umgebung", r"tango caf[eé]", "Tango Café Vienna"),
    ("Wien und Umgebung", r"mit traude", "Tango mit Traude"),
    ("Wien und Umgebung", r"tangobar\b", "Tangobar"),
    ("Wien und Umgebung", r"rote[nr]? bar", "Rote Bar im Volkstheater"),
    ("Wien und Umgebung", r"tangoacademia|tangoloft", "Tangoacademia im Tangoloft"),
    ("Wien und Umgebung", r"atelier sol", "Atelier SOL"),
    ("Wien und Umgebung", r"tango interactive", "Tango Interactive"),
    ("Wien und Umgebung", r"tango brothers", "Tango Brothers"),
    ("Wien und Umgebung", r"ayres de tango", "Ayres de Tango"),
    ("Wien und Umgebung", r"talquenca|malzgas+e 12", "Jorge Talquenca"),
    ("Wien und Umgebung", r"fiferna|hernán toledo", "Anita Fiferna & Hernán Toledo"),
    ("Wien und Umgebung", r"sylvia & bernd", "Sylvia & Bernd"),
    ("Wien und Umgebung", r"\btando\b|neolonga", "TanDo e.V."),
]


def veranstalter(t):
    """Ordnet einen Termin nach Titel, Ort und Quelle einem Veranstalter zu."""
    text = " | ".join([t["titel"], t["ort"]] + [q["name"] for q in t["quellen"]])
    return next((name for r, muster, name in VERANSTALTER if r == t["region"] and re.search(muster, text, re.I)), SONSTIGE)


# Tanzorte für die Karte: (Region, Muster für Ort und Adresse, Name, Adresse, Breite, Länge, genaue Lage).
# Die Lage wurde einmalig bei OpenStreetMap nachgeschlagen (© OpenStreetMap-Mitwirkende, ODbL). False: nur die Ortschaft ist bekannt.
# Neue Orte hier ergänzen. Fehlt ein Ort, bietet der Termin statt der Karte eine Suche in Google Maps an.
TANZORTE = [
    ("Steiermark", r"baustelle", "Tango-Baustelle", "Brückenkopfgasse 2, 8020 Graz", 47.06655, 15.43366, True),
    ("Steiermark", r"donchev", "Tanzschule Donchev", "Friedrichgasse 24, 8010 Graz", 47.06402, 15.43630, True),
    ("Steiermark", r"conny & dado|körösistraße 81", "Tanzschule Conny & Dado", "Körösistraße 81, 8010 Graz", 47.08534, 15.42938, True),
    ("Steiermark", r"tanzvilla", "Tanzvilla am Geidorfplatz", "Körblergasse 1, 8010 Graz", 47.07869, 15.44341, True),
    ("Steiermark", r"pierre", "Pierre’s Cafe & Bar", "Lendplatz 45, 8020 Graz", 47.07474, 15.43194, True),
    ("Steiermark", r"atelier 12", "Atelier 12", "Münzgrabenstraße 24, 8010 Graz", 47.06414, 15.44891, True),
    ("Steiermark", r"tu graz|inffeldgasse 13", "TU Graz, Hörsaal i8", "Inffeldgasse 13, 8010 Graz", 47.05919, 15.46330, True),
    ("Steiermark", r"mo\.xx", "mo.xx", "Moserhofgasse 34a, 8010 Graz", 47.06047, 15.45545, True),
    ("Steiermark", r"theater der komödie|münzgrabenstraße 36", "Theater der Komödie", "Münzgrabenstraße 36, 8010 Graz", 47.06375, 15.45020, True),
    ("Steiermark", r"schauspielhaus", "Schauspielhaus Graz", "Hofgasse 11, 8010 Graz", 47.07271, 15.44151, True),
    ("Steiermark", r"retzhof", "Schloss Retzhof", "Dorfstraße 17, 8435 Wagna", 46.77906, 15.56908, True),
    ("Steiermark", r"laubegg", "Schloss Laubegg", "Laubegg 1, Ragnitz", 46.82386, 15.59620, True),
    ("Kärnten", r"galerie anima|mondgasse 14", "Galerie Anima", "Mondgasse 14, 9020 Klagenfurt", 46.62874, 14.30668, True),
    ("Kärnten", r"injoy|magdalener stra(ß|ss)e 29", "Injoy Villach", "St. Magdalener Straße 29, 9500 Villach", 46.61574, 13.86664, True),
    ("Kärnten", r"^velden", "Velden am Wörthersee", "", 46.61519, 14.04506, False),
    ("Slowenien", r"tabor|kotnikova( ulica)? 4", "Dijaški dom Tabor", "Kotnikova ulica 4, 1000 Ljubljana", 46.05374, 14.51326, True),
    ("Slowenien", r"slovenčeva ulica 24", "Milonga Alma, Slovenčeva ulica 24", "Slovenčeva ulica 24, 1000 Ljubljana", 46.07672, 14.50695, True),
    ("Slowenien", r"festivalna dvorana|vilharjeva( cesta)? 11", "Festivalna dvorana", "Vilharjeva cesta 11, 1000 Ljubljana", 46.06106, 14.51029, True),
    ("Slowenien", r"moj korak|vilharjeva( cesta)? 3", "Studio Moj korak", "Vilharjeva cesta 3, 1000 Ljubljana", 46.05987, 14.50805, True),
    ("Slowenien", r"ba tango|mesarska cesta 4", "Studio BA Tango", "Mesarska cesta 4, 1000 Ljubljana", 46.04835, 14.52380, True),
    ("Slowenien", r"dancelife|šmartinska( cesta)? 106", "Studio Dancelife", "Šmartinska cesta 106, 1000 Ljubljana", 46.06775, 14.53746, True),
    ("Slowenien", r"vija vaja|dolenjska( cesta)? 43", "Vija Vaja", "Dolenjska cesta 43, 1000 Ljubljana", 46.03582, 14.52478, True),
    ("Slowenien", r"vetrinj", "Vetrinjski dvor", "Vetrinjska ulica 30, 2000 Maribor", 46.55963, 15.64860, True),
    ("Slowenien", r"dom kulture velenje", "Kulturni dom Velenje", "Titov trg 4, 3320 Velenje", 46.35971, 15.11478, True),
    ("Slowenien", r"dobrna", "Dobrna", "", 46.33764, 15.22592, False),
    ("Slowenien", r"veržej", "Veržej", "", 46.58281, 16.16273, False),
    ("Wien und Umgebung", r"amigos del tango|heiligenstädter str\S* 157", "Amigos del Tango", "Heiligenstädter Straße 157, 1190 Wien", 48.25489, 16.36537, True),
    ("Wien und Umgebung", r"one tango|salzgries 4\b", "ONE Tango Salon", "Salzgries 4, 1010 Wien", 48.21298, 16.37312, True),
    ("Wien und Umgebung", r"tango mango|währinger gürtel 81", "Tango Mango Studio", "Währinger Gürtel 81, 1180 Wien", 48.22427, 16.34868, True),
    ("Wien und Umgebung", r"lillis|spittelauer lände 12", "Lillis Ballroom", "Spittelauer Lände 12, 1090 Wien", 48.23318, 16.36089, True),
    ("Wien und Umgebung", r"galeria ideal|geibelgasse 14", "Galeria Ideal", "Geibelgasse 14–16, 1150 Wien", 48.18916, 16.33242, True),
    ("Wien und Umgebung", r"hegelgasse 14", "Abrazatango, Hegelgasse 14", "Hegelgasse 14, 1010 Wien", 48.20287, 16.37446, True),
    ("Wien und Umgebung", r"schönbrunner str\S* 58", "Studio Acostango", "Schönbrunner Straße 58, 1050 Wien", 48.19037, 16.35351, True),
    ("Wien und Umgebung", r"n[uú]menes|margaretengürtel 10[02]", "Númenes", "Margaretengürtel 100–102, 1050 Wien", 48.18218, 16.34824, True),
    ("Wien und Umgebung", r"little buenos aires|paulusgasse 4", "Studio Little Buenos Aires", "Paulusgasse 4, 1030 Wien", 48.19335, 16.40034, True),
    ("Wien und Umgebung", r"iaspis|ross?auer\s?lände 23", "Studio Iaspis", "Rossauer Lände 23a, 1090 Wien", 48.22262, 16.36707, True),
    ("Wien und Umgebung", r"sechshauser str\S* 9\b", "Tango Café Vienna", "Sechshauser Straße 9, 1150 Wien", 48.18913, 16.33573, True),
    ("Wien und Umgebung", r"studio 0\.1|rienößlgasse 4", "Studio 0.1", "Rienößlgasse 4, 1040 Wien", 48.19456, 16.36619, True),
    ("Wien und Umgebung", r"schweitzer|schwarzspanier\S* 13", "Tangobar im Albert Schweitzer Haus", "Schwarzspanierstraße 13, 1090 Wien", 48.21655, 16.35680, True),
    ("Wien und Umgebung", r"tangoloft|cothmannstra\S* 9", "Tangoloft", "Cothmannstraße 9, 1120 Wien", 48.17231, 16.33332, True),
    ("Wien und Umgebung", r"atelier sol|lassnig", "Atelier SOL", "Maria-Lassnig-Straße 33, 1100 Wien", 48.17797, 16.38881, True),
    ("Wien und Umgebung", r"urania", "Urania", "Uraniastraße 1, 1010 Wien", 48.21155, 16.38375, True),
    ("Wien und Umgebung", r"kundmanngasse 30", "Ballsaal Kundmanngasse", "Kundmanngasse 30, 1030 Wien", 48.20238, 16.39225, True),
    ("Wien und Umgebung", r"casino baumgarten|linzer ?str\S* 297", "Casino Baumgarten", "Linzer Straße 297, 1140 Wien", 48.19688, 16.27658, True),
    ("Wien und Umgebung", r"louis braille|hägelingasse 4", "Louis Braille Saal", "Hägelingasse 4–6, 1140 Wien", 48.19953, 16.30820, True),
    ("Wien und Umgebung", r"robert-hamerling-gasse 1\b", "Tango Interactive", "Robert-Hamerling-Gasse 1, 1150 Wien", 48.19462, 16.33772, True),
    ("Wien und Umgebung", r"volkstheater|rote bar", "Rote Bar im Volkstheater", "Arthur-Schnitzler-Platz 1, 1070 Wien", 48.20520, 16.35699, True),
    ("Wien und Umgebung", r"freiraum|rennweg 79", "FREIRAUM", "Rennweg 79–81, 1030 Wien", 48.19304, 16.39259, True),
    ("Wien und Umgebung", r"vindobona|wallensteinplatz 6", "Das Vindobona", "Wallensteinplatz 6, 1200 Wien", 48.22921, 16.37134, True),
    ("Wien und Umgebung", r"\bmuth\b|augartenspitz 1", "MuTh", "Am Augartenspitz 1, 1020 Wien", 48.22005, 16.38004, True),
    ("Wien und Umgebung", r"konzerthaus", "Wiener Konzerthaus", "Lothringerstraße 20, 1030 Wien", 48.20065, 16.37761, True),
    ("Wien und Umgebung", r"hofburg", "Hofburg", "Hofburg, 1010 Wien", 48.20633, 16.36563, True),
    ("Wien und Umgebung", r"rathaus", "Wiener Rathaus", "Rathausplatz 1, 1010 Wien", 48.21083, 16.35657, True),
    ("Wien und Umgebung", r"ayres de tango|argentinierstra\S* 17", "Ayres de Tango", "Argentinierstraße 17, 1040 Wien", 48.19600, 16.37276, True),
    ("Wien und Umgebung", r"malzgass?e 12", "Jorge Talquenca, Malzgasse 12A", "Malzgasse 12A, 1020 Wien", 48.21999, 16.37616, True),
    ("Wien und Umgebung", r"vida-?dance|lange gasse 45", "VIDA-Dance Studio", "Lange Gasse 45, 1080 Wien", 48.21073, 16.35164, True),
    ("Wien und Umgebung", r"ybbsstra\S* 15|ybbstra\S* 15", "La Morocha, Ybbsstraße 15", "Ybbsstraße 15, 1020 Wien", 48.22144, 16.39862, True),
    ("Wien und Umgebung", r"modena|neubaugasse 40a", "TSK Modena", "Neubaugasse 40A, 1070 Wien", 48.20157, 16.34919, True),
    ("Wien und Umgebung", r"ötk\b|bäckerstra\S* 16", "ÖTK Bäckerstraße", "Bäckerstraße 16, 1010 Wien", 48.20868, 16.37667, True),
    ("Wien und Umgebung", r"freizeittempel", "Freizeittempel Wiener Neustadt", "Wiener Straße 109, 2700 Wiener Neustadt", 47.83475, 16.24381, True),
]


def platz(t):
    """Name des Tanzortes aus TANZORTE oder "", wenn seine Lage nicht bekannt ist."""
    text = " | ".join([t["ort"], t["adresse"]])
    return next((o[2] for o in TANZORTE if o[0] == t["region"] and re.search(o[1], text, re.I)), "")


def ort_erkennen(ort, titel, beschreibung, stadt):
    """Findet den Spielort zuerst im Ortsfeld, dann in Titel und Beschreibung."""
    for feld in (ort, titel, beschreibung):
        funde = []
        for muster, name, adresse, st in SPIELORTE:
            m = re.search(muster, feld or "", re.I)
            if m:
                funde.append((m.start(), name, adresse, st))
        if funde:                               # der zuerst genannte Ort zählt
            return min(funde)[1:]
    for st in STEIERMARK:
        if re.search(r"\bin " + st + r"\b", titel + " " + beschreibung, re.I):
            return ort, "", st.capitalize()
    if not ort or re.fullmatch(r"(www\.\S+|t\.?b\.?[ad]\.?|https?://\S+)", ort.strip(), re.I):
        ort = ""
    return ort, "", stadt


# ----------------------------------------------------------------- iCalendar

def letzter_sonntag(jahr, monat):
    t = date(jahr, monat, 31)
    return t - timedelta(days=(t.weekday() + 1) % 7)


def utc_zu_lokal(z):
    """UTC nach Mitteleuropa, ohne Zeitzonendatenbank."""
    def grenze(m):
        s = letzter_sonntag(z.year, m)
        return datetime(s.year, s.month, s.day, 1)
    return z + timedelta(hours=2 if grenze(3) <= z < grenze(10) else 1)


def ics_zeit(wert):
    w = wert.strip()
    if len(w) == 8:
        return datetime.strptime(w, "%Y%m%d").date()
    z = datetime.strptime(w.rstrip("Z")[:15], "%Y%m%dT%H%M%S")
    return utc_zu_lokal(z) if w.endswith("Z") else z


def ics_text(t):
    t = re.sub(r"\\n", "\n", t, flags=re.I)
    return re.sub(r"\\([,;\\])", r"\1", t)


def ics_wiederholen(start, regel, ausnahmen):
    """Einfache Wiederholungsregeln (täglich, wöchentlich, monatlich, jährlich)."""
    r = dict(x.split("=", 1) for x in regel.split(";") if "=" in x)
    tagvon = start.date() if isinstance(start, datetime) else start
    schritt = int(r.get("INTERVAL", 1))
    anzahl = int(r["COUNT"]) if "COUNT" in r else None
    ende = BIS
    if "UNTIL" in r:
        u = ics_zeit(r["UNTIL"])
        ende = min(BIS, u.date() if isinstance(u, datetime) else u)
    wt = ["MO", "TU", "WE", "TH", "FR", "SA", "SU"]
    regeltage = [x for x in r.get("BYDAY", "").split(",") if x]
    freq = r.get("FREQ")
    if freq not in ("DAILY", "WEEKLY", "MONTHLY", "YEARLY"):
        return [start]
    treffer, tag = [], tagvon
    gezaehlt = 0
    while tag <= ende and (tag - tagvon).days < 366 * 15:
        monate = (tag.year - tagvon.year) * 12 + tag.month - tagvon.month
        if freq == "DAILY":
            ok = (tag - tagvon).days % schritt == 0 and (
                not regeltage or wt[tag.weekday()] in regeltage)
        elif freq == "WEEKLY":
            woche = ((tag - timedelta(days=tag.weekday())) -
                     (tagvon - timedelta(days=tagvon.weekday()))).days // 7
            ok = woche % schritt == 0 and wt[tag.weekday()] in (regeltage or [wt[tagvon.weekday()]])
        elif freq == "MONTHLY":
            ok = monate % schritt == 0
            if ok and regeltage:
                nr = (tag.day - 1) // 7 + 1
                letzte = (tag + timedelta(days=7)).month != tag.month
                k = wt[tag.weekday()]
                ok = any(x in (k, "%d%s" % (nr, k), "+%d%s" % (nr, k)) or
                         (letzte and x == "-1" + k) for x in regeltage)
            elif ok and "BYMONTHDAY" in r:
                ok = str(tag.day) in r["BYMONTHDAY"].split(",")
            elif ok:
                ok = tag.day == tagvon.day
        else:
            ok = monate % (12 * schritt) == 0 and tag.day == tagvon.day
        if ok:
            gezaehlt += 1
            if anzahl and gezaehlt > anzahl:
                break
            z = datetime.combine(tag, start.time()) if isinstance(start, datetime) else tag
            if z not in ausnahmen and tag not in ausnahmen:
                treffer.append(z)
        tag += timedelta(days=1)
    return treffer


def ics_lesen(text):
    """Liest einen iCal-Feed und liefert einzelne Vorkommnisse als dict."""
    text = re.sub(r"\n[ \t]", "", text.replace("\r\n", "\n"))
    if "BEGIN:VCALENDAR" not in text:
        raise ValueError("Antwort ist kein iCal-Kalender")
    roh = []
    for block in re.findall(r"BEGIN:VEVENT\n(.*?)END:VEVENT", text, re.S):
        e = {"EXDATE": set()}
        for zeile in block.splitlines():
            m = re.match(r"([A-Z-]+)(;[^:]*)?:(.*)", zeile)
            if not m:
                continue
            if m[1] == "EXDATE":
                e["EXDATE"].update(ics_zeit(x) for x in m[3].split(",") if x)
            elif m[1] in ("DTSTART", "DTEND", "RECURRENCE-ID"):
                e[m[1]] = ics_zeit(m[3])
            else:
                e.setdefault(m[1], m[3])
        if "DTSTART" in e:
            roh.append(e)
    # Einzeln verschobene Serientermine ersetzen den ursprünglichen Termin.
    for e in roh:
        if "RECURRENCE-ID" in e:
            for serie in roh:
                if serie.get("UID") == e.get("UID") and "RRULE" in serie:
                    serie["EXDATE"].add(e["RECURRENCE-ID"])
    ergebnis = []
    for e in roh:
        s = e["DTSTART"]
        ende = e.get("DTEND")
        dauer = ende - s if ende is not None and type(ende) is type(s) else None
        for z in (ics_wiederholen(s, e["RRULE"], e["EXDATE"]) if "RRULE" in e else [s]):
            f = z + dauer if dauer is not None else None
            if f is not None and not isinstance(f, datetime):
                f -= timedelta(days=1)          # DTEND ist bei Ganztägigen exklusiv
                f = f if f > z else None
            ergebnis.append({
                "start": iso(z), "ende": iso(f) if f else None,
                "titel": einzeilig(ics_text(e.get("SUMMARY", ""))) or "Ohne Titel",
                "beschreibung": einzeilig(ics_text(e.get("DESCRIPTION", ""))),
                "ort": einzeilig(ics_text(e.get("LOCATION", ""))),
                "kategorie": e.get("CATEGORIES", ""),
                "abgesagt": e.get("STATUS") == "CANCELLED", "vorlaeufig": e.get("STATUS") == "TENTATIVE"})
    return ergebnis


# ------------------------------------------------------------------- Quellen
# Jede Funktion liefert (Termine, Anzahl erkannter Einträge). Null erkannte
# Einträge gelten als Hinweis auf eine umgebaute Seite.

def uhrzeit_widerspruch(start, text):
    """Meldet, wenn die Beschreibung eine andere Beginnzeit nennt als der Kalendereintrag."""
    if "T" not in start:
        return []
    beginn = int(start[11:13]) * 60 + int(start[14:16])
    m = re.search(r"\bvon (\d{1,2})(?::(\d\d))? bis (\d{1,2})(?::(\d\d))? Uhr", text)
    if m:
        genannt = int(m[1]) * 60 + int(m[2] or 0)
    else:
        m = re.search(r"\b(\d{1,2}):(\d\d)\s*[-–]\s*(\d{1,2}):(\d\d)", text)
        # Weit entfernte Zeiten sind meist Bürozeiten oder Ähnliches.
        genannt = int(m[1]) * 60 + int(m[2]) if m else beginn
        if abs(genannt - beginn) > 180:
            return []
    if genannt == beginn or re.search(r"Teil 1", text):
        return []
    return ["Uhrzeit prüfen: Der Kalendereintrag beginnt um %s, die Beschreibung nennt %d:%02d."
            % (start[11:], genannt // 60, genannt % 60)]


def aus_ics(url, stadt, link):
    termine = []
    eintraege = ics_lesen(hole(url))
    for e in eintraege:
        if e["start"][:10] < AB.isoformat():
            continue
        ort, adresse, st = ort_erkennen(e["ort"], e["titel"], e["beschreibung"], stadt)
        t = termin(e["titel"], art_erkennen(e["titel"], e["kategorie"] + " " + e["beschreibung"][:300]),
                   e["start"], e["ende"], ort=ort, adresse=adresse, stadt=st,
                   beschreibung=e["beschreibung"], preis=preis_erkennen(e["beschreibung"]), url=link)
        mail = re.search(r"[\w.+-]+@[\w-]+\.[\w.-]*\w", e["beschreibung"])
        netz = re.search(r"\bwww\.[\w.-]+\.\w+[\w/]*", e["ort"] + " " + e["beschreibung"])
        t["kontakt"] = ", ".join(x[0] for x in (mail, netz) if x)
        if e["abgesagt"] or re.search(r"\babgesagt\b|\bentfällt\b|\bodpade\b|\bodpovedan", e["titel"], re.I):
            t["status"] = "abgesagt"
        elif e["vorlaeufig"]:
            t["status"] = "unbestaetigt"
        if re.fullmatch(r"t\.?\s?b\.?\s?[ad]\.?", e["ort"].strip(), re.I):
            t["hinweise"].append("Ort laut Quelle noch nicht fixiert" + (
                ", in der Beschreibung wird %s genannt." % ort if ort else "."))
        t["hinweise"] += uhrzeit_widerspruch(e["start"], e["beschreibung"])
        termine.append(t)
    return termine, len(eintraege)


def q_tangograz():
    return aus_ics("https://localendar.com/public/Tango2024.ics", "Graz",
                   "https://tango-graz.at/veranstaltungskalender/")


def q_matango():
    return aus_ics("https://calendar.google.com/calendar/ical/ptg1arsd3npbvoajefunjtjqlo%40group."
                   "calendar.google.com/public/basic.ics", "Maribor", "https://www.matango.si/")


def q_tangokalender():
    """Offene Feeds des Tangokalenders Österreich. Ein leerer Feed ist dort kein Fehler."""
    termine = []
    for land, name in (("kaernten", "Kärnten"), ("steiermark", "Steiermark"), ("wien", "Wien")):
        for t in aus_ics("https://tangokalender.at/feeds/region-%s-de.ics" % land, name,
                         "https://tangokalender.at/de/kalender/")[0]:
            ort = re.search(r"\b[89]\d{3} ([A-ZÄÖÜ][^,\n]+)", t["ort"])
            if ort and t["stadt"] == name and name != "Wien":
                t["stadt"] = ort[1].strip()
            termine.append(t)
    return termine, len(termine) + 1


WOCHENTAGE = "montag dienstag mittwoch donnerstag freitag samstag sonntag".split()


def tag_pruefen(wochentag, tag):
    """Hinweis, wenn der genannte Wochentag nicht zum Datum passt."""
    echt = WOCHENTAGE[tag.weekday()]
    if echt.startswith(wochentag.lower()):
        return {}
    return {"status": "unbestaetigt", "hinweise": ["Datum prüfen: Die Quelle nennt %s, der %d.%d.%d ist aber ein %s." % (
        wochentag.capitalize(), tag.day, tag.month, tag.year, echt.capitalize())]}


def tangosur_lesen(kurse, abende, url):
    """Tango Sur, Klagenfurt: Wochenplan, Workshops und die Milonga Sur."""
    anima = dict(ort="Galerie Anima", adresse="Mondgasse 14, 9020 Klagenfurt", stadt="Klagenfurt")
    ruprecht = dict(ort="Gemeindezentrum St. Ruprecht", adresse="Kinoplatz 3, 9020 Klagenfurt", stadt="Klagenfurt")
    villach = dict(ort="Injoy", adresse="St. Magdalener Straße 29, 9500 Villach", stadt="Villach")
    tage = "|".join(WOCHENTAGE)
    termine, anzahl = [], 0
    for titel, art, muster, ort in (
            ("Tango Sur: Basics, Technik und Themenkurse", "Kurs",
             r"wöchentlich, am (%s)\b.{0,200}?beginn (\d\d:\d\d) bis (\d\d:\d\d)" % tage, anima),
            ("Práctica Klagenfurt", "Practica",
             r"ctica klagenfurt:.{0,120}?immer (%s)s?\s+ab (\d\d:\d\d)()" % tage, anima),
            ("Práctica Villach", "Practica",
             r"ctica villach:\s*jeden (%s) (\d\d:\d\d) - (\d\d:\d\d)" % tage, villach)):
        m = re.search(muster, kurse, re.I | re.S)
        if m:
            anzahl += 1
            termine += serie(titel, art, WOCHENTAGE.index(m[1].lower()), m[2], m[3] or None, url=url + "/kurse", **ort)
    jahr = re.search(r"\d+\. bis \d+\. \w+ (20\d\d)", kurse)
    for m in re.finditer(r"(%s), (\d\d)\.(\d\d)\.[^\n]*?(\d\d:\d\d) Uhr([^\n]*(?:\n[^\n]+){1,3})" % tage, kurse, re.I):
        if jahr:
            anzahl += 1
            tag = date(int(jahr[1]), int(m[3]), int(m[2]))
            zeilen = [z.strip(" :,") for z in m[5].split("\n") if z.strip() and "ruprecht" not in z.lower()
                      and "galerie anima" not in z.lower()]
            termine.append(termin("Tango Sur: " + zeilen[0] if zeilen else "Tango Sur: Workshop", "Workshop",
                                  spanne(tag, m[4])[0], url=url + "/kurse", **tag_pruefen(m[1], tag),
                                  **(ruprecht if "ruprecht" in m[5].lower() else anima)))
    for m in re.finditer(r"(%s), (\d+)\. (\w+) (20\d\d)(.*?)(?=(?:%s), \d+\. \w+ 20\d\d|\Z)" % (tage, tage), abende, re.I | re.S):
        beginn = re.search(r"milonga sur\s+ab (\d\d:\d\d) uhr", m[5], re.I)
        if beginn and m[3].lower() in MONATE:
            anzahl += 1
            tag = date(int(m[4]), MONATE[m[3].lower()], int(m[2]))
            termine.append(termin("Milonga Sur", "Milonga", spanne(tag, beginn[1])[0], url=url + "/events",
                                  **tag_pruefen(m[1], tag), **(ruprecht if "ruprecht" in m[5].lower() else
                                                              {"stadt": "Klagenfurt"})))
    return termine, anzahl


def q_tangosur():
    url = "https://tango-sur.wixsite.com/tango-sur"
    return tangosur_lesen(als_text(hole(url + "/kurse")), als_text(hole(url + "/events")), url)


def vor_ende(jahr, monat, von, bis):
    """Erster und letzter Tag. Bei "30. - 2. Mai" liegt der Beginn im Vormonat."""
    if not bis:
        return date(jahr, monat, von), None
    ende = date(jahr, monat, int(bis))
    return (ende.replace(day=1) - timedelta(days=1) if von > ende.day else ende).replace(day=von), ende


def amthof_lesen(tango, festival):
    """kultur-forum-amthof, Feldkirchen: Die Tangoseite nennt kein Jahr, es folgt aus dem Wochentag."""
    basis = dict(stadt="Feldkirchen in Kärnten", ort="Amthof", adresse="Amthof, 9560 Feldkirchen in Kärnten",
                 kontakt="tango@kultur-forum-amthof.at")
    termine, anzahl = [], 0
    monate = "|".join(MONATE)
    for m in re.finditer(r"\n([^\n]*TANGO[^\n]*)\n(Mo|Di|Mi|Do|Fr|Sa|So)\. (\d+)\.(?: ?- ?\w\w\. (\d+)\.)? (%s) (\d\d[.:]\d\d)" % monate,
                         tango, re.I):
        anzahl += 1
        passend = [t for t in (vor_ende(j, MONATE[m[5].lower()], int(m[3]), m[4])
                               for j in (HEUTE.year - 1, HEUTE.year, HEUTE.year + 1))
                   if WOCHENTAGE[t[0].weekday()].startswith(m[2].lower())]
        if not passend:
            continue
        tag, letzter = min(passend, key=lambda t: abs((t[0] - HEUTE).days))
        titel = re.sub(r"\s+", " ", m[1]).strip().title()
        url = "https://www.kultur-forum-amthof.at/tango.html"
        if letzter:
            termine.append(termin(titel, art_erkennen(titel, "Workshop"), tag.isoformat(), letzter.isoformat(),
                                  url=url, **basis))
        else:
            preis = re.search(r"Eintritt (\d+),-", tango[m.end():m.end() + 900])
            termine.append(termin(titel, art_erkennen(titel, "Milonga"), spanne(tag, m[6])[0], url=url,
                                  preis=preis[1] + " €" if preis else "", **basis))
    jahr = re.search(r"Veranstaltungen (20\d\d)(.*)", festival, re.S)
    if jahr:
        for m in re.finditer(r"\n(\d+)\.(?: ?- ?(\d+)\.)? (%s)(?:, (\d+) Uhr)?: (\w+)" % monate, jahr[2], re.I):
            anzahl += 1
            tag, letzter = vor_ende(int(jahr[1]), MONATE[m[3].lower()], int(m[1]), m[2])
            start = spanne(tag, m[4] + ":00")[0] if m[4] else tag.isoformat()
            ende = letzter.isoformat() if letzter else None
            termine.append(termin("Tangofestival Carinthia: " + m[5], art_erkennen(m[5]), start, ende,
                                  url="https://www.tangofestival-carinthia.at/", **basis))
    return termine, anzahl


def q_amthof():
    return amthof_lesen(als_text(hole("https://www.kultur-forum-amthof.at/tango.html")),
                        als_text(hole("https://www.tangofestival-carinthia.at/")))


SLO_ARTEN = {"milonga": "Milonga", "praktika": "Practica", "tečaj": "Kurs", "delavnica": "Workshop", "koncert": "Konzert",
             "festival": "Festival", "maraton": "Festival"}


def nuxt_daten(seite):
    """Löst die in Nuxt-Seiten eingebetteten Daten auf (Liste mit Verweisen auf Positionen)."""
    m = re.search(r'<script[^>]*id="__NUXT_DATA__"[^>]*>(.*?)</script>', seite, re.S)
    if not m:
        raise ValueError(ohne_treffer())
    roh = json.loads(m[1])

    def lies(i, tiefe=0):
        if not isinstance(i, int) or isinstance(i, bool) or not 0 <= i < len(roh) or tiefe > 12:
            return None
        v = roh[i]
        if isinstance(v, dict):
            return {k: lies(x, tiefe + 1) for k, x in v.items()}
        if isinstance(v, list):
            if v and isinstance(v[0], str):          # Hülle wie ["ShallowReactive", 1] oder ["Date", "..."]
                return lies(v[1], tiefe + 1) if len(v) > 1 and isinstance(v[1], int) else v[1:]
            return [lies(x, tiefe + 1) for x in v]
        return v
    return lies(0)


def q_tangoslovenija():
    """Gemeinschaftskalender der slowenischen Szene. E-Mail-Adressen der Eintragenden bleiben außen vor."""
    url = "https://tangoslovenija.si/"
    eintraege = (nuxt_daten(hole(url)).get("data") or {}).get("events") or []
    termine = []
    for e in eintraege:
        titel = titel_glaetten(e.get("titleSI") or e.get("titleEN") or "")
        s, f = ((e.get(k) or "").replace(" ", "T")[:16] for k in ("startStr", "endStr"))
        if not titel or not re.fullmatch(r"20\d\d-\d\d-\d\dT\d\d:\d\d", s) or (e.get("country") or "Slovenija") != "Slovenija":
            continue
        f = f if len(f) == 16 and f > s else None
        if f and datetime.fromisoformat(f) - datetime.fromisoformat(s) > timedelta(hours=20):
            s, f = s[:10], f[:10]                    # mehrtägig
        ort = einzeilig(e.get("location") or "").replace("Viaj Vaja", "Vija Vaja")
        teile = [x.strip() for x in einzeilig(e.get("address") or "").split(",") if x.strip()]
        plz = re.match(r"\d{4} (.+)", teile[-1]) if teile else None
        stadt = plz[1] if plz else ""
        if re.search("dobrna", ort + " " + titel, re.I):     # dort steht die Adresse des Veranstalters
            stadt, teile = "Dobrna", []
        elif re.search("ziva center", ort, re.I) or (not teile and e.get("organizer") == "Buenas Vibras Tango School"):
            stadt = "Ljubljana"                      # Sitz der Schule laut infinitotango.com
        art = SLO_ARTEN.get(e.get("category"), art_erkennen(titel))
        if art_erkennen(titel) == "Festival" or (art == "Kurs" and "workshop" in titel.lower()):
            art = art_erkennen(titel)
        t = termin(titel, art, s, f, ort=ort, adresse=", ".join([teile[0], teile[-1]] if len(teile) > 1 else teile),
                   stadt=stadt or "Slowenien", kontakt=einzeilig(e.get("organizer") or ""), url=url)
        if e.get("status") not in ("active", None):
            t["status"] = "abgesagt" if "cancel" in str(e.get("status")) else "unbestaetigt"
        termine.append(t)
    return termine, len(eintraege)


WIEN_ARTEN = {"1": "Milonga", "2": "Kurs", "3": "Practica", "4": "Workshop"}
WIEN_TAGE = 180         # so weit voraus wird der Wiener Kalender gelesen


def titel_glaetten(titel):
    """Zierschrift wird normale Schrift, Emojis fallen weg."""
    t = unicodedata.normalize("NFKC", html.unescape(html.unescape(titel)))
    t = "".join(" " if unicodedata.category(c) in ("So", "Sk", "Cs", "Co", "Cn", "Cc") else c
                for c in t if c not in "\ufe0f\u200d")
    t = re.sub(r"\s+", " ", t).strip(" |-–•·:#")
    return t if len(t) <= 150 else t[:147].rsplit(" ", 1)[0] + " …"


def wien_art(kategorie, titel):
    if kategorie in WIEN_ARTEN:
        return WIEN_ARTEN[kategorie]
    if re.search(r"workshop|\bws\b|seminar|class\b|intensiv|boost|laborator|schnupper", titel, re.I):
        return "Workshop"
    if re.search(r"milonga|party", titel, re.I) and not re.search(r"marathon|encuentro", titel, re.I):
        return "Milonga"
    return art_erkennen(titel)


def wien_ort(text):
    """Liefert (Ort, Adresse, Stadt) oder None, wenn der Termin weit außerhalb von Wien liegt."""
    ort = re.sub(r",?\s*(Österreich|Austria)\s*$", "", einzeilig(html.unescape(text)), flags=re.I).strip(" ,-")
    if re.search(r"bratislava|budapest|https?://", ort, re.I):
        return None if "http" not in ort else ("", "", "Wien")
    if re.search(r"\b[45689]\d{3} [A-ZÄÖÜ][a-zäöü]{2}", ort):      # andere Bundesländer
        return None
    m = re.search(r",?\s*\b(\d{4})\s+([A-ZÄÖÜ][\wäöüß.-]+(?: (?:am|an|bei|im)[^,]*)?)\s*$", ort)
    if not m:
        return ("" if re.fullmatch(r"(?i)t\.?b\.?a\.?", ort) else ort), "", "Wien"
    if m[1][0] not in "1237":
        return None
    stadt = "Wien" if m[1][0] == "1" else m[2] if "wien" in m[2].lower() else m[2] + " (bei Wien)"
    return ort[:m.start()].strip(" ,-"), m[1] + " " + (m[2] if stadt != "Wien" else "Wien"), stadt


def wien_lesen(seite, monat):
    """Eine Monatsseite von tango-vienna.com. Liefert (Termine, Anzahl erkannter Einträge)."""
    termine, anzahl = [], 0
    teile = re.split(r'<div class="Cat(?=\d">)', seite)
    for vorher, teil in zip(teile, teile[1:]):
        m = re.search(r"""^(\d)">.*?eventDetailsBox\('(.*?)'\);".*?(event\.php\?calendar=\d+)&category=\d*&event=(\d+)&date=([\d-]{10})""",
                      teil, re.S)
        if not m or not m[5].startswith(monat):
            continue
        anzahl += 1
        feld = {k: v for k, v in re.findall(r"<b>([^<:]+):</b> (.*?)<br />", m[2])}
        titel = titel_glaetten(feld.get("Titel", ""))
        ort = wien_ort(feld.get("Veranstaltungsort", ""))
        if not titel or ort is None or "TANGO SHOP" in titel:      # Öffnungszeiten eines Geschäfts
            continue
        zeit = re.match(r"(\d\d:\d\d)(?:\s*-\s*(\d\d:\d\d))?", feld.get("Zeit", ""))
        tag = date.fromisoformat(m[5])
        s, e = spanne(tag, zeit[1], zeit[2]) if zeit and zeit[2] else (m[5] + "T" + zeit[1], None) if zeit else (m[5], None)
        preis = feld.get("Preis", "").strip(" *")
        t = termin(titel, wien_art(m[1], titel), s, e, ort=ort[0], adresse=ort[1], stadt=ort[2],
                   kontakt=", ".join(titel_glaetten(feld[k]) for k in ("Kontakt", "E-Mail") if feld.get(k)),
                   preis=preis + " €" if re.fullmatch(r"\d+([.,]\d+)?", preis) else titel_glaetten(preis).strip(";, "),
                   url="https://www.tango-vienna.com/cal/%s&event=%s&date=%s" % (m[3], m[4], m[5]))
        # Das Symbol "abgesagt" steht unmittelbar vor dem Eintrag.
        if "icon_cancelled" in vorher or re.search(r"\babgesagt\b|\bentfällt\b|cancell?ed|verschoben|out of town", titel, re.I):
            t["status"] = "abgesagt"
        elif m[1] == "6":
            t["status"] = "unbestaetigt"
            t["hinweise"].append("Laut Quelle noch in Planung, Änderungen vorbehalten.")
        termine.append((m[4], t))
    return termine, anzahl


def q_wien():
    """Szenekalender tango-vienna.com, Monat für Monat."""
    alle, anzahl, letzter = [], 0, HEUTE + timedelta(days=WIEN_TAGE)
    tag = HEUTE.replace(day=1)
    while tag <= letzter:
        seite = hole("https://www.tango-vienna.com/cal/calendar.php?type=month&calendar=1&category=0&day=1"
                     "&month=%02d&year=%d" % (tag.month, tag.year), zeichensatz="cp1252")
        neue, n = wien_lesen(seite, tag.strftime("%Y-%m"))
        alle += neue
        anzahl += n
        tag = (tag + timedelta(days=32)).replace(day=1)
    termine, ganztags, gesehen = [], {}, set()
    for nr, t in alle:
        doppelt = (t["start"], t["titel"], t["ort"])
        if t["start"][:10] > letzter.isoformat() or doppelt in gesehen:
            continue
        gesehen.add(doppelt)
        vorher = ganztags.get((nr, t["titel"]))      # mehrtägig: jeder Tag steht einzeln im Kalender
        if len(t["start"]) == 10:
            if vorher and (date.fromisoformat(t["start"]) - date.fromisoformat(vorher["ende"] or vorher["start"])).days == 1:
                vorher["ende"] = t["start"]
                continue
            ganztags[(nr, t["titel"])] = t
        termine.append(t)
    return termine, anzahl


def q_graztourismus():
    """Konzerte und Shows: Suche nach "Tango" im Veranstaltungskalender der Stadt."""
    basis = "https://www.graztourismus.at"
    links = set(re.findall(r'href="(/de/veranstaltungen/veranstaltungskalender/[^"?#]*_evt_\d+)"',
                           hole(basis + "/de/veranstaltungen/veranstaltungskalender?q=tango")))
    termine = []
    for pfad in sorted(x for x in links if re.search(r"tango|milonga", x)):
        q = next((b for b in re.findall(r"<script[^>]*ld\+json[^>]*>(.*?)</script>", hole(basis + pfad), re.S)
                  if '"Event"' in b), "")

        def feld(name, text=q):
            m = re.search(r'"%s":\s*"([^"]*)"' % name, text)
            return html.unescape(m[1]).strip() if m else ""
        if not (feld("name") and re.match(r"20\d\d-\d\d-\d\d", feld("startDate"))):
            continue
        start, ende = (feld(x)[:16].replace(" ", "T") for x in ("startDate", "endDate"))
        stadt = feld("addressLocality") or "Graz"
        termine.append(termin(feld("name"), art_erkennen(feld("name"), "Konzert"), start, ende or None,
                              ort=feld("name", q[q.find('"location"'):]), stadt=stadt, url=basis + pfad,
                              adresse=("%s, %s %s" % (feld("streetAddress"), feld("postalCode"), stadt)).strip(", ")))
    return termine, len(links)


def q_donchev():
    """Die Seite bringt ihre Kursdaten als JSON mit: Jeder Kurs hat eigene Termine."""
    t = hole("https://donchev.at/calendar")
    i = t.find('{"component"')
    if i < 0:
        raise ValueError("Eingebettete Kursdaten nicht gefunden")
    p = json.JSONDecoder().raw_decode(t[i:])[0]["props"]
    adressen = {a["id"]: a for a in p["addresses"]}

    def ort(nr):
        a = adressen.get(nr)
        if not a:
            return {"stadt": "Graz", "hinweise": ["Kursort auf der Website prüfen."]}
        return {"ort": "Tanzschule Iliyan Donchev", "stadt": a["city_name"],
                "adresse": "%s, %s %s" % (a["address_line_1"], a["postal_code"], a["city_name"])}

    def zeiten(a):
        return a["start_date_time"][:16].replace(" ", "T"), a["end_date_time"][:16].replace(" ", "T")

    kontakt = "office@donchev.at, +43 664 6581959"
    termine, anzahl = [], 0
    for k in p["courses"]:
        if k["course_type"] != "Tango Argentino":
            continue
        liste = sorted(k["course_appointments"], key=lambda a: a["start_date_time"])
        tage = ["%d.%d.%s" % (int(a["start_date_time"][8:10]), int(a["start_date_time"][5:7]),
                              a["start_date_time"][:4]) for a in liste]
        name = re.sub(r"\s*\(", " (", k["name"]).strip()
        stufe = (k.get("level") or {}).get("name", "")
        for nr, a in enumerate(liste, 1):
            anzahl += 1
            s, e = zeiten(a)
            zusatz = " – Einheit %d/%d" % (nr, len(liste)) if len(liste) > 1 else ""
            preis = ("%s € pro Person" % k["price_per_person"]).replace(".00", "")
            if len(liste) > 1:
                preis += " für %d Einheiten" % len(liste)
            termine.append(termin(name + zusatz, "Kurs", s, e, kontakt=kontakt, preis=preis,
                                  beschreibung="Niveau: %s. Kurstermine: %s." % (stufe, ", ".join(tage)),
                                  url="https://donchev.at/course/tango-argentino", **ort(a["location"])))
    for v in p["events"]:
        if not re.search(r"tango|milonga|practi|neolonga", v["name"], re.I):
            continue
        for a in v["event_appointments"]:
            anzahl += 1
            s, e = zeiten(a)
            termine.append(termin(v["name"], art_erkennen(v["name"]), s, e, kontakt=kontakt,
                                  url="https://donchev.at/events", **ort(a["location"])))
    return termine, anzahl


VORHER = {}             # zuletzt gelesene Termine je Quelle


def connydado_lesen(daten, vorher, jetzt):
    """Tanzschule Conny & Dado: jeder Kurs mit allen Abenden, Zeiten in UTC.

    Hat ein Kurs begonnen, kann er aus der Liste fallen, weil man sich nicht mehr anmelden kann.
    Seine angekündigten Abende bleiben dann stehen. Fehlt ein Kurs schon vor dem Beginn, verschwindet er.
    """
    termine, anzahl, gelistet = [], 0, set()
    for bereich in daten["levelCategories"]:
        for stufe in bereich["levels"]:
            for k in stufe["courses"]:
                nummer = str(k["dataCourseId"]).split("-")[0]
                abende = sorted((e["startDate"], e["endDate"]) for e in k["events"])
                if not abende:
                    continue
                gelistet.add(nummer)
                gesamt = max(int(k.get("numberOfEvents") or 0), len(abende))
                name = einzeilig(k.get("displayName") or stufe["name"])
                if not re.search("tango", name, re.I):
                    name = "Tango Argentino " + name
                preis = re.search(r"(\d+)(?:,(\d\d))?", k.get("price") or "")
                preis = preis[1] + ("," + preis[2] if preis[2] not in (None, "00") else "") + " € pro Person" if preis else ""
                if preis and gesamt > 1:
                    preis += " für %d Einheiten" % gesamt
                saal = einzeilig(k.get("floor") or "")
                if "tanzvilla" in (k.get("location") or "").lower():
                    ort = dict(ort="Tanzvilla am Geidorfplatz", adresse="Geidorfplatz, Graz")
                elif (k.get("location") or "").strip().lower() == "tanzschule":
                    ort = dict(ort="Tanzschule Conny & Dado" + (", " + saal if saal else ""), adresse="Körösistraße 81, 8010 Graz")
                else:
                    ort = dict(ort=einzeilig(k.get("location") or ""), hinweise=["Kursort auf der Website prüfen."])
                for nr, (a, b) in enumerate(abende, gesamt - len(abende) + 1):
                    anzahl += 1
                    s, e = (iso(utc_zu_lokal(datetime.strptime(z[:16], "%Y-%m-%dT%H:%M"))) for z in (a, b))
                    termine.append(termin(name + (" – Einheit %d/%d" % (nr, gesamt) if gesamt > 1 else ""), "Kurs", s, e,
                                          stadt="Graz", preis=preis, kontakt="info@connydado.at, +43 664 1583322",
                                          beschreibung="Unterricht: %s." % einzeilig(k["teacher"]).rstrip(".") if k.get("teacher") else "",
                                          url="https://www.connydado.at/kurse/tango-argentino/", kurs=nummer, **ort))
    da = {(t["kurs"], t["start"]) for t in termine}
    beginn = {}
    for t in vorher:
        beginn[t.get("kurs")] = min(t["start"], beginn.get(t.get("kurs"), t["start"]))
    for t in vorher:
        if t.get("kurs") and (t["kurs"], t["start"]) not in da and (
                t["start"] < jetzt or (t["kurs"] not in gelistet and beginn[t["kurs"]] < jetzt)):
            t = dict(t, hinweise=list(t["hinweise"]))
            merksatz = "Kurs läuft bereits, Termin laut Ankündigung vor Kursbeginn. Einstieg bitte bei der Tanzschule erfragen."
            if t["kurs"] not in gelistet and merksatz not in t["hinweise"]:
                t["hinweise"].append(merksatz)
            termine.append(t)
    return termine, anzahl


def q_connydado():
    """Kursplan, den die Tanzschule auf ihrer Seite einbindet. Typ 16 ist Tango Argentino."""
    daten = json.loads(hole("https://tanzschule-conny-and-dado-production.up.railway.app/api/two?type=16"))
    if daten.get("name") != "Tango Argentino":
        raise ValueError("Kursplan enthält nicht mehr Tango Argentino")
    return connydado_lesen(daten, VORHER.get("connydado", []), datetime.now().strftime("%Y-%m-%dT%H:%M"))


def q_tangodanza():
    """Österreichische Einträge mit Postleitzahl 1 (Wien), 8 (Steiermark) oder 9 (Kärnten, ohne Osttirol)."""
    basis = "https://www.tangodanza.de/"
    t = hole(basis + "tanztermine.php")
    termine, anzahl, jahr = [], 0, None
    for m in re.finditer(r"<th>\s*([^<]+?)\s+(20\d\d)\s*</th>|<table[^>]*class='(art [^']*)'>(.*?)</table>", t, re.S):
        if m[2]:
            jahr = int(m[2])
            continue
        anzahl += 1
        klassen = m[3].split()
        if "AT" not in klassen or not {"plz_1", "plz_8", "plz_9"} & set(klassen):
            continue
        if "plz_9" in klassen and region(klassen[4].replace("_", " ")) != "Kärnten":
            continue
        text = einzeilig(m[4])
        titel = re.search(r"<td valign='top' class='border_bottom'[^>]*>\s*<span class='fett'>(.*?)</span>", m[4], re.S)
        uhr = re.search(r"(\d{1,2}[:.]\d\d)\s*-\s*(\d{1,2}[:.]\d\d)\s*Uhr", text)
        nr = re.search(r"zeig_mich=(\d+)", m[4])
        titel = einzeilig(titel[1]) if titel else ""
        info = re.search(r"Infoline:\s*(.*?)\s*Details", text)
        angaben = {"stadt": "Graz" if "graz" in klassen else "Wien" if "plz_1" in klassen else klassen[4].replace("_", " ").title(),
                   "kontakt": info[1].strip(" ·") if info else "",
                   "url": basis + "tanztermine.php"}
        if nr:
            angaben.update(tangodanza_details(basis, nr[1]))
        if "nicht_woechentlich" in klassen:
            tag = re.search(r"(\d\d)\.(\d\d)\.", text)
            if not (tag and uhr and jahr and titel):
                continue
            s, e = spanne(date(jahr, int(tag[2]), int(tag[1])), uhr[1], uhr[2])
            termine.append(termin(titel, art_erkennen(titel, "Milonga"), s, e, **angaben))
        elif uhr and titel:
            for i, name in enumerate(("Montag", "Dienstag", "Mittwoch", "Donnerstag", "Freitag", "Samstag", "Sonntag")):
                if re.search(r"jeden\s+(?:\S+\s+)?" + name, text):
                    termine += serie(titel, art_erkennen(titel, "Milonga"), i, uhr[1], uhr[2],
                                     hinweis=einzeilig(text)[:300], **angaben)
    return termine, anzahl


CACHE = {}


def tangodanza_details(basis, nr):
    """Spielort und DJ stehen nur in der Detailansicht. Sieben Tage zwischengespeichert."""
    alt = CACHE.get(nr)
    if alt and alt["stand"] > (HEUTE - timedelta(days=7)).isoformat():
        return alt["angaben"]
    try:
        q = hole(basis + "tanzzeiger.php?zeig_mich=%s&event_id=1&wie_zeigen=&was_zeigen=" % nr)
        time.sleep(0.2)
        angaben = {}
        ort = re.search(r"</h3>.*?<b>(.*?)</b>(.*?)<br", q, re.S)
        if ort:
            adresse = einzeilig(ort[2]).strip(" ·").replace(" · AT-", ", ").replace(" · ", ", ")
            angaben["ort"], angaben["adresse"] = einzeilig(ort[1]), adresse
        dj = re.search(r"DJ/DJane:\s*(.*?)(?:·|Musikauswahl|<br)", einzeilig(q))
        paar = re.search(r"Tanzpaar:\s*(.{3,80})", einzeilig(q))
        zeilen = []
        if dj and not re.fullmatch(r"t\.?b\.?[ad]\.?", dj[1].strip(), re.I):
            zeilen.append("DJ: %s." % dj[1].strip())
        if paar:
            zeilen.append("Tanzpaar: %s." % paar[1].strip())
        angaben["beschreibung"] = " ".join(zeilen)
        CACHE[nr] = {"stand": HEUTE.isoformat(), "angaben": angaben}
        return angaben
    except Exception:
        return alt["angaben"] if alt else {}


def serie(titel, art, wochentag, von, bis, hinweis="", **rest):
    """Wochentermine ohne veröffentlichte Einzeldaten: immer unbestätigt."""
    ergebnis = []
    tag = HEUTE + timedelta(days=(wochentag - HEUTE.weekday()) % 7)
    for _ in range(SERIEN_WOCHEN):
        if not ((tag.month == 12 and tag.day >= 24) or (tag.month == 1 and tag.day <= 2)):
            s, e = spanne(tag, von, bis)
            t = termin(titel, art, s, e, **dict(rest))
            t["status"] = "unbestaetigt"
            t["hinweise"] = ["Hochgerechnet aus dem Wochenplan der Quelle. Ferien und Ausfälle sind "
                             "nicht berücksichtigt (nur 24.12. bis 2.1. ausgelassen), bitte vorher nachfragen."] + ([hinweis] if hinweis else [])
            ergebnis.append(t)
        tag += timedelta(days=7)
    return ergebnis


def q_milonguita():
    url = "https://tangodjalenka.eu/la-milonguita/"
    t = als_text(hole(url))
    uhr = re.search(r"from (\d\d?\.\d\d).{0,12}? to (\d\d?\.\d\d)", t)
    ort = re.search(r"Location:\s*([^,\n]+),\s*([^,\n]+),\s*Ljubljana", t)
    preis = re.search(r"Entrance fee:\s*(\d+) EUR([^\n]{0,60})", t)
    preis = preis[1] + " €" + (", inkl. Getränke und Snacks" if "drinks" in preis[2] else "") if preis else ""
    termine, anzahl = [], 0
    abschnitte = re.split(r"LA MILONGUITA (?:DATES )?IN (20\d\d)\n", t)
    for jahr, block in zip(abschnitte[1::2], abschnitte[2::2]):
        for zeile in block.splitlines():
            m = re.match(r"([A-Z][a-z]+) (\d{1,2})(?:st|nd|rd|th)?\b\s*[-–:]?\s*(.*)", zeile.strip())
            if not m or m[1].lower() not in MONATE:
                if anzahl and re.match(r"HOW |past events|I WOULD", zeile, re.I):
                    break
                continue
            anzahl += 1
            s, e = spanne(date(int(jahr), MONATE[m[1].lower()], int(m[2])),
                          uhr[1] if uhr else "20:00", uhr[2] if uhr else None)
            x = termin("La Milonguita Ljubljana", "Milonga", s, e, stadt="Ljubljana",
                       ort=ort[1].strip() if ort else "", preis=preis,
                       adresse=ort[2].strip() + ", Ljubljana" if ort else "", url=url,
                       kontakt="Tango DJ Alenka Dermol, tangodjalenka.eu", beschreibung=m[3].strip())
            if not uhr:
                x["hinweise"].append("Beginnzeit auf der Website prüfen.")
            if re.search(r"cancel", m[3], re.I):
                x["status"] = "abgesagt"
            termine.append(x)
    return termine, anzahl


def q_tangofestival():
    url = "https://tangofestival.si/EN"
    for block in re.findall(r"(?s)<script[^>]*ld\+json[^>]*>(.*?)</script>", hole(url)):
        d = json.loads(block)
        for e in d if isinstance(d, list) else [d]:
            if e.get("@type") == "Event":
                o = e.get("location", {})
                a = o.get("address", {})
                t = termin(e["name"], "Festival", e["startDate"][:10], e["endDate"][:10],
                           ort=o.get("name", ""), stadt=a.get("addressLocality", "Ljubljana"),
                           adresse="%s, %s %s" % (a.get("streetAddress", ""), a.get("postalCode", ""),
                                                  a.get("addressLocality", "")),
                           beschreibung=e.get("description", ""), url=url, kontakt="tangofestival.si",
                           preis="siehe tangofestival.si/EN/prices")
                if "Cancelled" in e.get("eventStatus", ""):
                    t["status"] = "abgesagt"
                return [t], 1
    return [], 0


def q_calesita():
    url = "https://www.calesitatango.si/milonga/"
    termine, anzahl = [], 0
    tage = ["ponedeljek", "torek", "sreda", "četrtek", "petek", "sobota", "nedelja"]
    for m in re.finditer(r'<time class="eventItemTime" datetime="([\d-]+)">.*?<h3><a href="([^"]+)">(.*?)</a></h3>'
                         r"\s*<p>(.*?)</p>", hole(url), re.S):
        anzahl += 1
        titel, text = einzeilig(m[3]), einzeilig(m[4])
        d = re.search(r"(\d{1,2})\.(\d{1,2})\.(20\d\d)", titel)
        uhr = re.search(r"Ura:\s*(\d\d?:\d\d)\s*-\s*(\d\d?:\d\d)", text)
        if not d:
            continue
        tag = date(int(d[3]), int(d[2]), int(d[1]))
        s, e = spanne(tag, uhr[1], uhr[2]) if uhr else (tag.isoformat(), None)
        name = re.split(r"\s+[–-]\s+", titel)[0].title()
        x = termin(name, "Milonga", s, e, ort="Studio Dancelife", adresse="Šmartinska 106, Ljubljana (BTC)",
                   stadt="Ljubljana", kontakt="Calesita Tango, +386 40 755 696", url=m[2],
                   preis=preis_erkennen(text))
        if m[1] != tag.isoformat():
            x["hinweise"].append("Datum prüfen: Der Titel nennt %d.%d.%d, das Datumsfeld der Seite "
                                 "aber %s." % (tag.day, tag.month, tag.year, ".".join(
                                     str(int(z)) for z in reversed(m[1].split("-")))))
        wt = re.search("|".join(tage), titel.lower())
        if wt and tage.index(wt[0]) != tag.weekday():
            x["hinweise"].append("Datum prüfen: Der angegebene Wochentag passt nicht zum Datum.")
        if x["hinweise"]:
            x["status"] = "unbestaetigt"
        termine.append(x)
    return termine, anzahl


def q_vijavaja():
    url = "https://www.vija-vaja.org/"
    t = als_text(hole(url))
    basis = dict(ort="Vija Vaja", adresse="Dolenjska 43, Ljubljana", stadt="Ljubljana", url=url,
                 kontakt="Irena Čugalj, +386 41 752 139, irenacugalj@gmail.com")
    termine = []
    m = re.search(r"tango praktike\s*\(([^)]*)\)", t, re.I)
    for d in re.findall(r"(\d{1,2})\.(\d{1,2})\.(20\d\d)", m[1] if m else ""):
        termine.append(termin("Tango-Praktika und Gesellschaftstanz", "Practica",
                              date(int(d[2]), int(d[1]), int(d[0])).isoformat(),
                              hinweise=["Die Quelle nennt keine Uhrzeit."], **basis))
    m = re.search(r"DOBRNA TANGO VIKEND\s*(\d\d)\.(\d\d)\.\s*-\s*(\d\d)\.(\d\d)\.\s*(20\d\d)", t)
    if m:
        preis = re.search(r"Cena za paket[^.]*?(\d+\s*€[^.\n]*)", t)
        termine.append(termin("Dobrna Tango Vikend", "Festival",
                              date(int(m[5]), int(m[2]), int(m[1])).isoformat(),
                              date(int(m[5]), int(m[4]), int(m[3])).isoformat(),
                              **dict(basis, ort="Dobrna", adresse="Dobrna", stadt="Dobrna",
                                     preis="120 € pro Person für Workshops und Milongas"
                                     if preis and preis[1].startswith("120") else "",
                                     beschreibung="Tango-Wochenende von Vija Vaja mit Workshops und Milongas.")))
    anzahl = len(termine)
    for name, tag, muster in (("Tango 1 (Fortsetzungskurs, Stufe 1)", 2, r"SREDA ob (\d\d)\.(\d\d)"),
                              ("Tango 2 (Fortsetzungskurs, Stufe 2)", 0, r"PONEDELJEK ob (\d\d)\.(\d\d)"),
                              ("Tango 3 (Fortgeschrittene)", 3, r"ČETRTEK ob (\d\d)\.(\d\d)")):
        block = re.search(r"\n\s*TANGO %s\s*\n(.*?)(?=\n\s*(?:TANGO \d|DRUŽABNI PLES))" % name[6], t, re.S)
        uhr = re.search(muster, block[1]) if block else None
        if uhr:
            termine += serie(name, "Kurs", tag, uhr[1] + ":" + uhr[2], None,
                             preis="110 € für 8 Einheiten, 16 € einzeln" if "je 110€" in t else "", **basis)
    return termine, anzahl


def q_pingi():
    url = "https://pingi.si/tango-argentino/"
    t = als_text(hole(url))
    basis = dict(ort="Plesna šola Pingi", stadt="Maribor", adresse="Ulica slovenske osamosvojitve 3, Maribor",
                 kontakt="+386 2 250 8000, info@pingi.si", url=url,
                 preis="90 € für 8 Einheiten" if re.search(r"€\s*90\s*/ 8 vaj", t) else "")
    tage = {"PONEDELJEK": 0, "TOREK": 1, "SREDA": 2, "ČETRTEK": 3, "PETEK": 4, "SOBOTA": 5}
    termine = []
    for m in re.finditer(r"(NADALJEVALNI TEČAJ|ZAČETNI TEČAJ|KLUB)\s*Pričetek:\s*(\w+),\s*(\d+)\.\s*(\d+)\.\s*(20\d\d)"
                         r"\s*(\d\d:\d\d)-(\d\d:\d\d)\s*([^\n]*)", t, re.I):
        name = {"NADALJEVALNI TEČAJ": "Fortsetzungskurs", "ZAČETNI TEČAJ": "Anfängerkurs", "KLUB": "Klub"}[m[1].upper()]
        beginn = date(int(m[5]), int(m[4]), int(m[3]))
        if m[2].upper() in tage and beginn <= HEUTE < beginn + timedelta(days=300):
            termine += serie("Tango Argentino " + name, "Kurs", tage[m[2].upper()], m[6], m[7],
                             beschreibung="Kurs seit %d.%d.%d. Leitung: %s." % (
                                 beginn.day, beginn.month, beginn.year, m[8].strip()), **basis)
    return termine, len(termine)


def q_tangosi():
    termine, anzahl = [], 0
    basis = dict(ort="Dijaški dom Tabor", adresse="Kotnikova ulica 4, Ljubljana", stadt="Ljubljana",
                 kontakt="info@tango.si")
    url = "https://tango.si/milonga-tabor/"
    t = als_text(hole(url))
    m = re.search(r"ob petkih med (\d\d?:\d\d) in (\d\d?:\d\d)", t)
    if m:
        anzahl += 1
        termine += serie("Milonga Tabor", "Milonga", 4, m[1], m[2], url=url,
                         preis="10 €, Mitglieder 8 €, Studierende 5 €"
                         if re.search(r"8 € za člane\s*10 € za nečlane\s*5 €", t) else "",
                         hinweis="Entfällt laut Quelle in den Schulferien und bei anderen Tango-Veranstaltungen.",
                         **basis)
    url = "https://tango.si/zacetni-tecaj/"
    m = re.search(r"Tečaji potekajo ob petkih (\d\d?:\d\d)-(\d\d?:\d\d)", als_text(hole(url)))
    if m:
        anzahl += 1
        termine += serie("Anfängerkurs Tango.si", "Kurs", 4, m[1], m[2], url=url, **basis)
    return termine, anzahl


def q_festivalito():
    url = "https://www.milonguero.si/index.php?page=en"
    t = als_text(hole(url))
    m = re.search(r"Festivalito (20\d\d)\s*Rural\s*([A-Z][a-z]+) (\d+)\s*[–-]\s*(\d+)\s*(\S+), Slovenia", t)
    if not m:
        return [], 0
    mon = MONATE[m[2].lower()]
    return [termin("Festivalito Rural", "Festival", date(int(m[1]), mon, int(m[3])).isoformat(),
                   date(int(m[1]), mon, int(m[4])).isoformat(), stadt=m[5], ort=m[5], url=url,
                   kontakt="milonguero.si", beschreibung="Veranstaltet von Alja, Sašo und Blaž.")], 1


def q_medialuna():
    """Sammelkalender für Festivals, Marathons und Encuentros."""
    termine, anzahl = [], 0
    for land in ("si", "at"):
        url = "https://agenda.medialuna.org/en/events/pays/" + land
        t = als_text(hole(url))
        for m in re.finditer(r"([^\n]+)\n(?:([^\n]+)\n)?(20\d\d-\d\d-\d\d)(?: → (20\d\d-\d\d-\d\d))? · ([^,\n]+), (SI|AT)"
                             r"(?:\n(?!Source)[^\n]+)?(?:\nSource ?: ?([^\n]+))?", t):
            anzahl += 1
            if m[6] == "AT" and region(m[5]) not in (
                    "Graz", "Steiermark außerhalb von Graz", "Kärnten", "Wien und Umgebung"):
                continue
            termine.append(termin(m[1].strip(), "Festival", m[3], m[4], stadt=m[5].strip(), ort=m[5].strip(),
                                  url=url, status="unbestaetigt", beschreibung=(m[2] or "").replace("Other", ""),
                                  hinweise=["Nur aus einem Sammelkalender (%s), nicht beim Veranstalter geprüft."
                                            % (m[7] or "medialuna").strip()]))
    return termine, anzahl


def gutegeschichte_lesen(url, t):
    """Liest eine Veranstaltungsseite des Vereins Gute Geschichte (Kapfenberg)."""
    titel = re.search(r"\n([^\n]*Tango[^\n]*)\n", t, re.I)
    titel = titel[1].strip() if titel else "Tango Argentino"
    jahr = re.search(r"\n(\d\d)\.(\d\d)\.(20\d\d) (\d\d:\d\d) - (\d\d:\d\d)", t)
    if not jahr:
        return []
    kontakt = re.search(r"Anmeldung[^\n]*?bei ([^\n]+)", t)
    preis = re.search(r"Teilnahmekosten:\s*([^\n]+)", t)
    liste = re.search(r"Termine:\s*([^\n]+)", t)
    tage = re.findall(r"(\d\d)\.(\d\d)\.", liste[1]) if liste else [(jahr[1], jahr[2])]
    termine, j, vor = [], int(jahr[3]), int(jahr[2])
    for nr, (tag, mon) in enumerate(tage, 1):
        if int(mon) < vor:
            j += 1
        vor = int(mon)
        s, e = spanne(date(j, int(mon), int(tag)), jahr[4], jahr[5])
        zusatz = " – Einheit %d/%d" % (nr, len(tage)) if len(tage) > 1 else ""
        termine.append(termin(titel + zusatz, art_erkennen(titel, "Kurs"), s, e, stadt="Kapfenberg",
                              ort="Gute Geschichte Raum, ece Kapfenberg", url=url,
                              adresse="Wiener Straße 35a, 8605 Kapfenberg",
                              kontakt=kontakt[1].replace(" unter", ",") if kontakt else "",
                              preis=preis[1] if preis else ""))
    return termine


def q_gutegeschichte():
    seite = hole("https://gute-geschichte.at/events/")
    alle = set(re.findall(r'https://gute-geschichte\.at/events/[a-z0-9-]+/', seite))
    termine = []
    for url in sorted(u for u in alle if "tango" in u):
        termine += gutegeschichte_lesen(url, als_text(hole(url)))
    return termine, len(alle)


QUELLEN = [  # Reihenfolge = Vorrang beim Zusammenführen doppelter Einträge
    ("donchev", "Tanzschule Donchev, Graz", "https://donchev.at/calendar", q_donchev),
    ("connydado", "Tanzschule Conny & Dado, Graz", "https://www.connydado.at/kurse/tango-argentino/", q_connydado),
    ("tangofestival", "Ljubljana Tango Festival", "https://tangofestival.si/EN", q_tangofestival),
    ("festivalito", "Festivalito Rural, Veržej", "https://www.milonguero.si/index.php?page=en", q_festivalito),
    ("milonguita", "La Milonguita, Ljubljana", "https://tangodjalenka.eu/la-milonguita/", q_milonguita),
    ("calesita", "Calesita Tango, Ljubljana", "https://www.calesitatango.si/milonga/", q_calesita),
    ("tangosi", "Tango.si, Ljubljana", "https://tango.si/milonga-tabor/", q_tangosi),
    ("vijavaja", "Vija Vaja, Ljubljana und Dobrna", "https://www.vija-vaja.org/", q_vijavaja),
    ("matango", "MaTango, Maribor (iCal)", "https://www.matango.si/", q_matango),
    ("pingi", "Plesna šola Pingi, Maribor", "https://pingi.si/tango-argentino/", q_pingi),
    ("gutegeschichte", "Gute Geschichte, Kapfenberg", "https://gute-geschichte.at/events/", q_gutegeschichte),
    ("tangosur", "Tango Sur, Klagenfurt und Villach", "https://tango-sur.wixsite.com/tango-sur/kurse", q_tangosur),
    ("amthof", "kultur-forum-amthof, Feldkirchen", "https://www.kultur-forum-amthof.at/tango.html", q_amthof),
    ("tangograz", "Tango Graz, Kalender (iCal)", "https://tango-graz.at/veranstaltungskalender/", q_tangograz),
    ("tangoslovenija", "Tango Slovenija, Gesamtkalender", "https://tangoslovenija.si/", q_tangoslovenija),
    ("wien", "tango-vienna.com, Wien", "https://www.tango-vienna.com/", q_wien),
    ("tangokalender", "Tangokalender Österreich (iCal)", "https://tangokalender.at/de/kalender/", q_tangokalender),
    ("graztourismus", "Graz Tourismus, Suche „Tango“",
     "https://www.graztourismus.at/de/veranstaltungen/veranstaltungskalender?q=tango", q_graztourismus),
    ("tangodanza", "Tangodanza, Steiermark, Kärnten und Wien", "https://www.tangodanza.de/tanztermine.php", q_tangodanza),
    ("medialuna", "Media Luna, Festivalkalender", "https://agenda.medialuna.org/en/events/pays/si", q_medialuna),
]

# Diese Seiten untersagen die Weiterverwendung ohne Zustimmung (Impressum bzw. Legal notices).
# Sie fehlen in der öffentlichen Fassung und werden dort nur verlinkt.
NUR_PRIVAT = ("amthof", "graztourismus", "tangodanza", "medialuna")

# Seiten ohne auslesbare Termine: Es wird nur angezeigt, wenn sich der Text ändert.
BEOBACHTET = [
    ("Tango Objem Celje", "https://www.tangoembracecelje.si/"),
    ("Milonguero?Sí!, Celje", "https://www.milonguero.si/index.php?page=sl-celje"),
    ("MaTango, Aktuelles (Maribor)", "https://www.matango.si/"),
    ("Tango.si, Workshops (Ljubljana)", "https://tango.si/dogodki/"),
    ("Tango Graz, Infos", "https://tango-graz.at/rund-um-den-tango/"),
    ("Tango GRAZioso, Unterricht (Tango-Baustelle, Graz)", "https://www.tangograzioso.at/page/Kurs/kurse.htm"),
    ("Tango Sur, Veranstaltungen (Klagenfurt)", "https://tango-sur.wixsite.com/tango-sur/events"),
    ("Tangofestival Carinthia (Feldkirchen)", "https://www.tangofestival-carinthia.at/"),
]
if OEFFENTLICH:                          # dort werden die Termine nicht übernommen
    BEOBACHTET.append(("kultur-forum-amthof, Tango (Feldkirchen)", "https://www.kultur-forum-amthof.at/tango.html"))

# Tanzschulen, deren Unterricht nicht im Kalender steht: ohne aktuelle Termine auf der Website
# oder mit einem Impressum, das die Übernahme von Inhalten untersagt.
TANZSCHULEN = [
    ("Graz", "Tango-Baustelle (Tango GRAZioso)", "https://www.tangograzioso.at/page/Kurs/kurse.htm"),
    ("Pöllau", "Nicolás Bertucci", "https://www.steiermark.com/de/Oststeiermark/Urlaub-planen/Erlebnisse/Nicolas-Betucci-Tango-Argentino_asd_57042164"),
    ("Kärnten", "Cali-Cube Sports, Tango Argentino (Sportunion)", "https://sportunion.at/ktn/sport-angebote/tango-argentino-2/"),
    ("Wien", "Tanzschule Lamp", "https://www.tanzschule-lamp.at/tanzkurse/specials"),
]

# Facebook wird bewusst nicht ausgelesen, nur zum Nachsehen verlinkt.
FACEBOOK = [
    ("Graz", "Tango-Baustelle", "https://www.facebook.com/TangoBaustelle"),
    ("Graz", "Tango GRAZioso", "https://www.facebook.com/TangoGRAZioso"),
    ("Graz", "Tanzschule Iliyan Donchev", "https://www.facebook.com/TanzschuleIliyanDonchev/events"),
    ("Kapfenberg", "Gute Geschichte", "https://www.facebook.com/profile.php?id=61569878207474"),
    ("Klagenfurt", "Tango Sur (Gruppe)", "https://www.facebook.com/groups/tangosur/"),
    ("Feldkirchen", "kultur-forum-amthof", "https://www.facebook.com/kulturforumamthof/"),
    ("Maribor", "MaTango", "https://www.facebook.com/MaTango.si/"),
    ("Maribor", "Plesna šola Pingi", "https://www.facebook.com/pingislovenia"),
    ("Celje", "Tango Objem Celje (Gruppe)", "https://www.facebook.com/groups/626272809734589"),
    ("Celje", "Milonguero?Sí!", "https://www.facebook.com/milonguerosi.celje"),
    ("Nova Gorica", "GOtango", "https://www.facebook.com/GOtangoSLOVENIA/"),
    ("Wien", "Tango Argentino in Wien (Gruppe)", "http://www.facebook.com/home.php?sk=group_158186497581303"),
    ("Ljubljana", "Calesita Tango", "https://www.facebook.com/tangoljubljana/"),
    ("Ljubljana", "Tango.si", "https://www.facebook.com/www.tango.si/"),
    ("Ljubljana", "Tango DJ Alenka (La Milonguita)", "https://www.facebook.com/TangoDJAlenka"),
    ("Ljubljana", "Vija Vaja", "https://www.facebook.com/vijavajatangodance"),
    ("Ljubljana", "Ljubljana Tango Festival", "https://www.facebook.com/Ljubljana.Tango.Festival/"),
]


# ------------------------------------------------------------ Zusammenführen

FUELLWOERTER = set("tango argentino mit und the der die das in im de del la el slovenia international "
                   "ljubljana graz rural".split())


def woerter(titel):
    w = {x for x in re.findall(r"\w+", ohne_akzente(titel)) if not re.fullmatch(r"(20\d\d|\d+(th|st|nd|rd))", x)}
    return (w - FUELLWOERTER) or w


def ist_gleich(a, b):
    if region(a["stadt"]) != region(b["stadt"]):
        return False
    wa, wb = woerter(a["titel"]), woerter(b["titel"])
    if a["art"] == b["art"] == "Festival" and len(a["start"]) == len(b["start"]) == 10:
        ueberlappt = a["start"] <= (b["ende"] or b["start"]) and b["start"] <= (a["ende"] or a["start"])
        return ueberlappt and bool(wa & wb)
    if len(a["start"]) != len(b["start"]) and a["art"] != b["art"]:    # Festival und einzelner Abend darin
        return False
    if a["start"][:10] != b["start"][:10] or "Kurs" in (a["art"], b["art"]):
        return False
    if len(a["start"]) > 10 and len(b["start"]) > 10:
        diff = datetime.fromisoformat(a["start"]) - datetime.fromisoformat(b["start"])
        if abs(diff) > timedelta(hours=1):
            return False
    return wa <= wb or wb <= wa


def gleicher_abend(a, b):
    """Zwei Quellen nennen am selben Tag im selben Lokal je eine Milonga oder Practica, nur mit anderem Titel."""
    if a["art"] != b["art"] or a["art"] not in ("Milonga", "Practica") or a["start"][:10] != b["start"][:10]:
        return False
    oa, ob = woerter(a["ort"]), woerter(b["ort"])
    if not oa or not ob or not (oa <= ob or ob <= oa) or region(a["stadt"]) != region(b["stadt"]):
        return False
    if len(a["start"]) == len(b["start"]) == 16:
        return abs(datetime.fromisoformat(a["start"]) - datetime.fromisoformat(b["start"])) <= timedelta(hours=1)
    return True


def de_datum(s):
    return "%d.%d.%s" % (int(s[8:10]), int(s[5:7]), s[:4]) + (" " + s[11:] if len(s) > 10 else "")


def zusammenfuehren(gruppen):
    """gruppen: Liste (Quellenname, Termine) nach Vorrang geordnet."""
    ergebnis = []
    for name, termine in gruppen:
        for t in termine:
            t = dict(t, hinweise=list(t["hinweise"]), quellen=[{"name": name, "url": t["url"]}])
            treffer = next((x for x in ergebnis if ist_gleich(x, t)), None) or next(
                (x for x in ergebnis if name not in [q["name"] for q in x["quellen"]] and gleicher_abend(x, t)), None)
            if not treffer:
                ergebnis.append(t)
                continue
            if len(treffer["start"]) == 10 and len(t["start"]) == 16 and treffer["art"] == t["art"] and not treffer["ende"]:
                treffer["start"], treffer["ende"] = t["start"], t["ende"]      # nur die zweite Quelle nennt die Uhrzeit
                treffer["hinweise"] = [h for h in treffer["hinweise"] if h != "Die Quelle nennt keine Uhrzeit."]
                treffer["hinweise"].append("Uhrzeit laut %s." % name)
            geplant = [h for h in treffer["hinweise"] if h.startswith("Hochgerechnet")]
            if geplant and t["status"] == "laut_quelle" and len(t["start"]) == 16:
                # Ein angekündigter Termin geht vor dem hochgerechneten Wochenplan.
                treffer["hinweise"] = [h for h in treffer["hinweise"] if h not in geplant]
                if t["start"] != treffer["start"]:
                    treffer["hinweise"].append("Laut Wochenplan bei %s sonst um %s." % (
                        treffer["quellen"][0]["name"], treffer["start"][11:] or "offener Uhrzeit"))
                treffer["start"], treffer["ende"], treffer["status"] = t["start"], t["ende"], "laut_quelle"
            if t["start"] != treffer["start"] or (len(t["start"]) == 10 and t["ende"] != treffer["ende"]):
                bis = " bis " + de_datum(t["ende"]) if t["ende"] and len(t["start"]) == 10 else ""
                treffer["hinweise"].append("Abweichende Angabe bei %s: %s%s." % (name, de_datum(t["start"]), bis))
            for feld in ("ort", "adresse", "kontakt", "preis", "ende"):
                if not treffer[feld]:
                    treffer[feld] = t[feld]
            if t["beschreibung"] and t["beschreibung"] not in treffer["beschreibung"]:
                treffer["beschreibung"] = (treffer["beschreibung"] + "\n" + t["beschreibung"]).strip()
            if len(t["titel"]) > len(treffer["titel"]):
                treffer["titel"] = t["titel"]
            if "abgesagt" in (t["status"], treffer["status"]) and t["status"] != treffer["status"]:
                treffer["hinweise"].append("Achtung: Eine Quelle meldet diesen Termin als abgesagt.")
            elif treffer["status"] == "unbestaetigt" and t["status"] == "laut_quelle":
                treffer["status"] = "laut_quelle"
            if name not in [q["name"] for q in treffer["quellen"]]:
                treffer["quellen"].append({"name": name, "url": t["url"]})
    orte = {}
    for t in ergebnis:
        if t["ort"]:
            orte.setdefault((t["titel"], t["stadt"]), set()).add((t["ort"], t["adresse"]))
    for t in ergebnis:
        bekannt = orte.get((t["titel"], t["stadt"]), ())
        if not t["ort"] and len(bekannt) == 1:
            t["ort"], t["adresse"] = next(iter(bekannt))
            t["hinweise"].append("Ort in der Quelle nicht angegeben, übernommen von gleichnamigen Terminen.")
        elif not t["ort"]:
            t["hinweise"].append("Die Quelle nennt keinen genauen Ort.")
        t.pop("url", None)
        t["region"] = gruppe(t["stadt"])
        t["veranstalter"] = veranstalter(t)
        t["platz"] = platz(t)
        t["hinweise"] = list(dict.fromkeys(t["hinweise"]))
        t["id"] = hashlib.md5((t["start"] + t["titel"] + t["stadt"]).encode()).hexdigest()[:10]
    return sorted(ergebnis, key=lambda t: (t["start"], t["titel"]))


FENSTER = {"tango-vienna.com, Wien": WIEN_TAGE}     # Quellen, die nur ein Stück voraus gelesen werden


def neues_merken(termine, stand, jetzt):
    """Merkt sich, wann ein Termin zum ersten Mal da war, und setzt t["neu"] für NEU_TAGE.

    Nicht neu sind Termine, die nur nachrücken: weitere Wochen einer hochgerechneten Serie
    und Termine, die bisher hinter dem Ende des Zeitraums (BIS, FENSTER) lagen. Kommt eine ganze
    Quelle dazu, gilt ihr Bestand ebenfalls nicht als neu.
    """
    fenster_alt = stand.get("gesehen_fenster", {})
    gelesen = {name for k, name, _, _ in QUELLEN if stand.get("quellen", {}).get(k, {}).get("stand")} | {"Von Hand eingetragen"}
    bekannt = stand.get("gesehen")
    bisher_bis = stand.get("gesehen_bis", BIS.isoformat())
    grenze = (datetime.fromisoformat(jetzt) - timedelta(days=NEU_TAGE)).strftime("%Y-%m-%dT%H:%M")

    def kennung(t):
        if any(h.startswith("Hochgerechnet") for h in t.get("hinweise", [])):
            tag = date.fromisoformat(t["start"][:10]).weekday()
            return "Serie|%d|%s|%s" % (tag, t["titel"], t["stadt"])
        return "%s|%s|%s" % (t["start"][:10], t["titel"], t["stadt"])

    alt = {b["kennung"]: b for b in bekannt or []}
    merken = {}
    for t in termine:
        k = kennung(t)
        treffer = alt.get(k) or next((b for b in alt.values() if ist_gleich(b, t)), None)
        if treffer:
            neu = treffer.get("neu")
        else:
            quelle = (t.get("quellen") or [{"name": ""}])[0]["name"]
            sichtbar_bis = min(bisher_bis, fenster_alt.get(quelle, bisher_bis))
            neu = jetzt if bekannt is not None and (not quelle or quelle in gelesen) and t["start"][:10] <= sichtbar_bis else None
        t["neu"] = neu if neu and neu > grenze else None
        merken[k] = dict({f: t[f] for f in ("start", "ende", "titel", "stadt", "art")}, kennung=k, neu=t["neu"])
    # Verschwundene Termine eine Weile behalten: Tauchen sie wieder auf, sind sie nicht neu.
    alt_ab = (HEUTE - timedelta(days=60)).isoformat()
    for k, b in alt.items():
        if k not in merken and b["start"][:10] >= alt_ab:
            merken[k] = b
    return {"gesehen": list(merken.values()), "gesehen_bis": max(BIS.isoformat(), bisher_bis),
            "gesehen_fenster": {q: (HEUTE + timedelta(days=n)).isoformat() for q, n in FENSTER.items()}}


def manuell_lesen(meldungen):
    try:
        with open(MANUELL, encoding="utf-8") as f:
            eintraege = json.load(f).get("termine", [])
    except FileNotFoundError:
        return []
    except (ValueError, AttributeError) as fehler:
        meldungen.append("manuell.json ist fehlerhaft und wurde übersprungen: %s" % fehler)
        return []
    gut = []
    for nr, e in enumerate(eintraege, 1):
        try:
            for feld in ("start", "ende"):
                if e.get(feld):
                    datetime.fromisoformat(e[feld])
            t = termin(e["titel"], e.get("art") or art_erkennen(e["titel"]), e["start"])
            t.update({k: v for k, v in e.items() if k in t and v is not None})
            if t["status"] not in ("laut_quelle", "unbestaetigt", "abgesagt"):
                raise ValueError("unbekannter Status " + str(t["status"]))
            t["hinweise"] = list(t["hinweise"])
            gut.append(t)
        except (KeyError, TypeError, ValueError) as fehler:
            meldungen.append("manuell.json, Eintrag %d wurde übersprungen: %s" % (nr, fehler))
    return gut


# ----------------------------------------------------------------- Hauptteil

def schreibe(pfad, text):
    """Erst vollständig schreiben, dann ersetzen: So bleibt nie eine halbe Datei zurück."""
    tmp = pfad + ".neu"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, pfad)


def zaehler_lesen():
    """Code bei goatcounter.com aus zaehler.txt. Ohne Code werden keine Aufrufe gezählt."""
    try:
        with open(ZAEHLER, encoding="utf-8") as f:
            code = "".join(z.strip() for z in f if not z.startswith("#")).lower()
    except FileNotFoundError:
        return ""
    return code if re.fullmatch(r"[a-z0-9][a-z0-9-]*", code) else ""


def abrufen(quelle):
    schluessel, _, _, funktion = quelle
    ANTWORT.text = ""
    try:
        termine, anzahl = funktion()
        if not anzahl:
            raise ValueError(ohne_treffer())
        return schluessel, termine, None
    except Exception as fehler:
        return schluessel, None, "%s: %s" % (type(fehler).__name__, fehler)


def fuer_alle(t):
    """Nur Eckdaten behalten: keine fremden Texte, keine Kontaktdaten."""
    def ohne_kontakt(x):
        return re.sub(r"\S+@\S+|(?:\+|\b00?)\d[\d /-]{6,}\d", "", x).strip(" ,;")
    t = dict(t, beschreibung="", kontakt="", hinweise=[ohne_kontakt(h) for h in t["hinweise"]])
    for feld in ("titel", "ort", "adresse", "preis"):
        t[feld] = ohne_kontakt(t[feld])
    t["preis"] = t["preis"].replace("siehe Beschreibung", "siehe Quelle")
    return t


def beobachten(eintrag, alt):
    name, url = eintrag
    neu = dict(alt or {}, name=name, url=url)
    try:
        text = als_text(hole(url))
        if len(text) < 300:                 # Schutz- oder Wartungsseite, keine echte Änderung
            raise ValueError(ohne_treffer())
        summe = hashlib.sha256(re.sub(r"\s+", " ", text).encode()).hexdigest()
        if neu.get("summe") and neu["summe"] != summe:
            neu["geaendert"] = HEUTE.isoformat()
        neu.update(summe=summe, fehler=None)
    except Exception as fehler:
        neu["fehler"] = "%s: %s" % (type(fehler).__name__, fehler)
    return neu


def ics_datei(t):
    """Ein Termin als iCalendar-Datei, Zeiten in UTC."""
    def frei(x):
        return re.sub(r"([\\;,])", r"\\\1", x).replace("\n", "\\n")

    def zeit(s, plus=0):
        if len(s) == 10:
            return ";VALUE=DATE:" + (date.fromisoformat(s) + timedelta(days=plus)).strftime("%Y%m%d")
        lokal = datetime.fromisoformat(s)
        return ":" + next(u for u in (lokal - timedelta(hours=2), lokal - timedelta(hours=1))
                          if utc_zu_lokal(u) == lokal or u == lokal - timedelta(hours=1)).strftime("%Y%m%dT%H%M%SZ")
    text = ["Unbestätigt, bitte beim Veranstalter nachfragen."] if t["status"] == "unbestaetigt" else []
    text += [t["art"], "Preis: " + t["preis"] if t["preis"] else "", t["beschreibung"], "Kontakt: " + t["kontakt"] if t["kontakt"] else ""]
    if len(t["start"]) > 10 and not t["ende"]:
        text.append("Die Quelle nennt kein Ende.")
    text += t["hinweise"] + ["Quelle: " + q["url"] for q in t["quellen"] if q["url"]] + ["Angaben ohne Gewähr."]
    ort = ", ".join(dict.fromkeys(x for x in (t["ort"], t["adresse"], "" if t["stadt"] in t["adresse"] else t["stadt"]) if x))
    zeilen = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Tango-Kalender//DE", "METHOD:PUBLISH", "BEGIN:VEVENT",
              "UID:%s@tango-kalender" % t["id"], "DTSTAMP:" + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ"),
              "DTSTART" + zeit(t["start"])]
    if t["ende"] or len(t["start"]) == 10:
        zeilen.append("DTEND" + zeit(t["ende"] or t["start"], 1))
    zeilen += ["SUMMARY:" + frei({"unbestaetigt": "Unbestätigt: ", "abgesagt": "Abgesagt: "}.get(t["status"], "") + t["titel"]),
               "LOCATION:" + frei(ort), "DESCRIPTION:" + frei("\n".join(x for x in text if x)),
               "STATUS:" + {"unbestaetigt": "TENTATIVE", "abgesagt": "CANCELLED"}.get(t["status"], "CONFIRMED"),
               "END:VEVENT", "END:VCALENDAR"]
    aus = []
    for z in zeilen:                     # höchstens 75 Byte je Zeile
        while len(z.encode()) > 74:
            n = 74
            while len(z[:n].encode()) > 74:
                n -= 1
            aus.append(z[:n])
            z = " " + z[n:]
        aus.append(z)
    return "\r\n".join(aus) + "\r\n"


def main():
    jetzt = datetime.now().strftime("%Y-%m-%dT%H:%M")
    meldungen = []
    try:
        with open(DATEN, encoding="utf-8") as f:
            stand = json.load(f)
    except FileNotFoundError:
        stand = {}
    except ValueError:
        meldungen.append("daten.json war beschädigt, ältere Daten fehlen.")
        stand = {}
    alt = stand.get("quellen", {})
    CACHE.update(stand.get("cache", {}))
    VORHER.update({k: q.get("termine", []) for k, q in alt.items()})

    aktiv = [q for q in QUELLEN if not (OEFFENTLICH and q[0] in NUR_PRIVAT)]
    with ThreadPoolExecutor(6) as pool:
        ergebnisse = list(pool.map(abrufen, aktiv))
        beobachtet = list(pool.map(lambda b: beobachten(b, stand.get("beobachtet", {}).get(b[1])), BEOBACHTET))

    quellen, gruppen, anzeige = {}, [], []
    manuell = manuell_lesen(meldungen)
    if manuell:
        gruppen.append(("Von Hand eingetragen", manuell))
    for (schluessel, name, url, _), (_, termine, fehler) in zip(aktiv, ergebnisse):
        eintrag = dict(alt.get(schluessel, {}))
        if fehler is None:
            eintrag = {"termine": termine, "stand": jetzt}
        eintrag["fehler"] = fehler
        if OEFFENTLICH:                  # auch daten.json liegt öffentlich im Projekt
            eintrag["termine"] = [fuer_alle(t) for t in eintrag.get("termine", [])]
        quellen[schluessel] = eintrag
        bereich = [t for t in eintrag.get("termine", [])
                   if (t["ende"] or t["start"])[:10] >= AB.isoformat() and t["start"][:10] <= BIS.isoformat()]
        gruppen.append((name, bereich))
        kommend = sum((t["ende"] or t["start"])[:10] >= HEUTE.isoformat() for t in bereich)
        anzeige.append({"name": name, "url": url, "stand": eintrag.get("stand"), "fehler": fehler, "kommend": kommend})
        print("%-34s %4d kommende Termine  %s" % (name, kommend, "FEHLER " + fehler if fehler else "ok"))

    termine = zusammenfuehren(gruppen)
    gemerkt = neues_merken(termine, stand, jetzt)
    cache_ab = (HEUTE - timedelta(days=30)).isoformat()
    schreibe(DATEN, json.dumps({
        **gemerkt, "quellen": quellen, "beobachtet": {b["url"]: b for b in beobachtet},
        "cache": {k: v for k, v in CACHE.items() if v["stand"] >= cache_ab and not OEFFENTLICH}}, ensure_ascii=False, indent=1))

    if os.environ.get("TANGO_ICS"):      # online: je Termin eine Datei für den Button "In Kalender übernehmen"
        os.makedirs(os.environ["TANGO_ICS"], exist_ok=True)
        for t in termine:
            with open(os.path.join(os.environ["TANGO_ICS"], t["id"] + ".ics"), "w", encoding="utf-8", newline="") as f:
                f.write(ics_datei(t))

    seite = {"erstellt": jetzt,
             "neu_tage": NEU_TAGE, "zeiten": os.environ.get("TANGO_ZEITEN", ""), "termine": termine, "quellen": anzeige, "meldungen": meldungen,
             "beobachtet": [{k: b.get(k) for k in ("name", "url", "geaendert", "fehler")} for b in beobachtet],
             "sonstige": SONSTIGE,
             "orte": [{"name": n, "adresse": a, "lat": b, "lon": l, "genau": g} for _, _, n, a, b, l, g in TANZORTE
                      if any(t["platz"] == n for t in termine)],
             "tanzschulen": [{"stadt": s, "name": n, "url": u} for s, n, u in TANZSCHULEN],
             "facebook": [{"stadt": s, "name": n, "url": u} for s, n, u in FACEBOOK]}
    if OEFFENTLICH:
        seite["oeffentlich"] = [{"name": n, "url": u} for k, n, u, _ in QUELLEN if k in NUR_PRIVAT]
        try:
            with open(BETREIBER, encoding="utf-8") as f:
                seite["betreiber"] = " ".join(z.strip() for z in f if z.strip() and not z.startswith("#"))
        except FileNotFoundError:
            pass
        seite["zaehler"] = zaehler_lesen()
    with open(VORLAGE, encoding="utf-8") as f:
        vorlage = f.read()
    if "/*DATEN*/null" not in vorlage:
        raise SystemExit("vorlage.html enthält die Stelle /*DATEN*/null nicht mehr.")
    schreibe(AUSGABE, vorlage.replace(
        "/*DATEN*/null", json.dumps(seite, ensure_ascii=False).replace("<", "\\u003c"), 1))
    for m in meldungen:
        print("Hinweis:", m)
    print("%s: %d Termine in kalender.html, %d Quellen mit Fehler" % (
        jetzt, len(termine), sum(bool(q["fehler"]) for q in anzeige)))


if __name__ == "__main__":
    sys.exit(main())

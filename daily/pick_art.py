"""Pick today's picture for every Nuvio card and draw it, ready to publish.

Runs every hour in GitHub Actions on the public assets repo (stumpy-streams-assets). For each
card in cards.json it reads the card's own lists from the owner's Stumpy MetaData addon, keeps the
good titles (English, well rated, real art, nothing another card or the same franchise already
shows, nothing this card showed in its last few days, and where possible nothing any card showed
in the last three days) and draws the first one. A card keeps today's title all day and changes
only when the day turns over (9:00 UTC), so the TV's cached hero always matches it. Seasons draw
from a hand-picked pool instead, a new film every 2 days. It writes into the output folder:
- art/<id>.jpg: the card, 960x540, today's backdrop with the card's name (or service logo) on it
- art/<id>-tall.jpg: the 2:3 card for the Genres shelf, from the film's text-free poster
- poster/<id>.jpg: that text-free poster (fanart.tv first, then TMDB)
- hero/<id>.jpg: the plain backdrop, 1920x1080, for the TV app's full-screen backdrop on focus
- logo/<id>.png: the card's name (or service logo) alone, for the TV app's title over that backdrop
- picks.json: which title each card shows today
- history.json: what each card showed lately, so it keeps changing

The workflow keeps the folder on the assets repo's "daily" branch, which the apps read through
fixed raw GitHub links, so the cards change by themselves with no new import. GitHub Pages serves
the Stumpy Top 10 addon from top10/.

The addon link holds the owner's keys. It comes from the STUMPY_METADATA_URL secret and is never
printed: messages name the card and the error type only. When a card's lists fail, yesterday's
picture is kept; with no picture yet, the card's fallback backdrop from Metahub is used.

Usage: python pick_art.py cards.json out/
"""

import functools
import hashlib
import http.client
import io
import json
import os
import re
import shutil
import sys
import time
import traceback
import urllib.request
from collections.abc import Sequence
from datetime import UTC, date, datetime, timedelta
from pathlib import Path

HERE = Path(__file__).resolve().parent
FONT = HERE / "fonts" / "InterDisplay-ExtraBold.ttf"
NUMBER_FONT = HERE / "fonts" / "Anton-Regular.ttf"  # tall narrow top 10 numbers (OFL)
LABEL_FONT = HERE / "fonts" / "InterDisplay-SemiBold.ttf"  # the film's name on cards and titles
LOGOS = HERE / "logos"
CARD_SIZE = (960, 540)
HERO_SIZE = (1920, 1080)
LOGO_HEIGHT = 160
IMDB_ID = re.compile(r"tt\d{7,9}")
TMDB_IMAGE = re.compile(r"https://image\.tmdb\.org/t/p/[a-z0-9]+/([A-Za-z0-9]+\.(?:jpg|png))")
METAHUB = "https://images.metahub.space/background/large/{}/img"
METAHUB_LOGO = "https://images.metahub.space/logo/medium/{}/img"
METAHUB_POSTER = "https://images.metahub.space/poster/medium/{}/img"
# title art links the addon gives (it asks for English art); only these hosts are trusted
LOGO_LINK = re.compile(
    r"https://(?:assets\.fanart\.tv|image\.tmdb\.org|artworks\.thetvdb\.com"
    r"|images\.metahub\.space)/[A-Za-z0-9._/-]{1,300}"
)
TOP10_ADDON = "community.stumpy.top10"
TOP10_TILE = (960, 540)  # 16:9, the same height as every other row on the home screen
TOP10_GROUND = (36, 36, 36)  # NuvioTV's card colour (#242424, Theme.kt), so no edge shows
# the wide tile's number height as a share of the tile's (owner, Dec 26: 80%, then the mockup's
# poster numbers, looked too big)
TOP10_NUMBER = 0.42
TOP10_NUMBER_ROOM = 0.19  # the strip the number stands in, as a share of the tile's width
TOP10_PICTURE = 0.84  # the picture's share of the width, melting into the strip
# the square tile the Top 10 rows show at rest (owner's pick Dec 27, 2026, Netflix style): a
# big outlined number in the left third, the title's real poster (2:3, its own title printed on
# it) in the rest; the app opens the focused one into the wide tile (landscapePoster)
TOP10_SQUARE = (900, 900)
TOP10_SQUARE_NUMBER = 0.86  # the number's height, as a share of the tile's
TOP10_HIDDEN = 0.22  # the share of the number standing behind the poster (more for a 10)
TALL_SIZE = (600, 900)  # tall genre cards (2:3, NuvioTV's poster shape)
# daytime and late-night TV, which makes poor card art (TMDB and TVDB name them differently)
SKIP_GENRES = {"Soap", "Talk", "Talk Show", "News", "Reality", "Game Show"}
ENGLISH = {"en", "eng"}
ENGLISH_COUNTRIES = {
    "usa", "gbr", "can", "aus", "irl", "nzl",
    "United States", "United Kingdom", "Canada", "Australia", "Ireland", "New Zealand",
}  # fmt: skip
# studios whose films count as one franchise, so one card a day shows them
FRANCHISE_STUDIOS = {
    "Marvel Studios": "marvel",
    "Lucasfilm Ltd.": "star wars",
    "Lucasfilm": "star wars",
    "DC Studios": "dc",
    "DC Entertainment": "dc",
    "DC Films": "dc",
}
MIN_RATING = 6.5
BACKUP_RATING = 5.8  # the floor when no title passes the strict rules
FOREIGN_RATING = 7.5  # a non-English title only as a backup, and only this good
TOO_BRIGHT = 0.72  # mostly white: no fade keeps the name readable
TOO_BLANK = 0.40  # this share is plain bright space (a poster-style backdrop such as Crime 101)
ART_CONTRAST = 3.0  # large lettering with a shadow: the 3:1 large-text bar, under the letters
FOCUS_CONTRAST = 4.0  # coloured title art against the dark fade: navy (Inception) reads dim
FOCUS_GROUND = 24  # the TV app's dark hero fade, where the focus title sits
TOO_DARK = 0.08  # nearly black: reads as an empty card even with the name on it
LOGO_TOO_DARK = 0.14  # a logo alone on a very dark picture reads as an empty card
# the TV app draws the focus title over the left of the big backdrop: a bright patch there
# (a white skyline, a sunset sky, a pale meadow) swallows the white lettering
# the TV draws the hero full screen (Fullscreen Hero Backdrop on, owner's pick Dec 25) with
# its own fades: dark over the left 65% and the bottom 36%. The cards sit on what shows
# through, so a picture that stays bright there (a white studio background) washes them out.
CARD_AREA = (0.05, 0.55, 1.0, 0.95)  # left, top, right, bottom, as shares of the screen
CARDS_BRIGHT = 0.32  # average brightness there, after the app's fades
CARDS_WHITE = 0.14  # or this share of it near white
PAGE = 13  # the app's page colour, #0D0D0D
MIN_STROKE = 4.0  # title art's average stroke on the card, in pixels: script and hairline type
# (Give Me Some Sugah, Sweetpea, Werwulf's blackletter) blurs into a smudge from the couch
DARK_ART = 3.6  # one-colour art darker than this against the dark fade (John Wick's red) goes white
PLATE = 0.85  # title art filling more of its box than this is a sign or a block, not letters
HAZE = 0.6  # title art with more than this share half see-through is haze or glow
FOCUS_BOX = 2.2  # the app fits focus titles into a 220 by 100 dp box, bottom left
PICK_FROM = 4  # the best-voted backdrops that pass the checks: the one whose subject shows wins
VOTE_EDGE = 0.06  # the best-voted one keeps its place unless another shows this much more
VIEW_DIM = 0.15  # darker than this where the TV shows it: murky (a dark window), never preferred
REGION = "US"  # where the service lists come from, for checking what each service includes
FETCH_SECONDS = 15
RUN_SECONDS = 9 * 60  # the workflow is stopped at 15 minutes; leave time to publish
FALLBACK_SECONDS = 90  # past that, a card with no picture at all may still draw its fallback
MAX_BYTES = 15_000_000
HISTORY_DAYS = 14
HISTORY_PICKS = 40  # a card's remembered picks: several a day when its lists move fast
DAY_STARTS_UTC = 9  # a card's day turns over at 9:00 UTC (4 or 5 am Eastern), not at 7 pm
SHOWN_DAYS = 3  # a title any card showed this many days back goes to the back of the queue
HOP_DAYS = 7  # a title one card showed stays off every other card this long
SEASON_DAYS = 2  # a season card shows each hand-picked film this long, so it stays fresh
FETCH_ERRORS = (OSError, ValueError, http.client.HTTPException)


def fetch(url: str, headers: dict[str, str] | None = None) -> bytes:
    if not url.startswith("https://"):
        raise ValueError("not https")
    # https only (checked above), so no file: or custom schemes
    request = urllib.request.Request(  # noqa: S310
        url, headers={"User-Agent": "stumpy-daily-art", **(headers or {})}
    )
    with urllib.request.urlopen(request, timeout=FETCH_SECONDS) as reply:  # noqa: S310
        data = reply.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("too large")
    return data


# the only fields the picker reads; nothing else is kept (posters and links can carry the
# addon's own address)
KEEP_FIELDS = (
    "imdb_id", "_imdbId", "id", "name", "type", "imdbRating", "year", "releaseInfo", "released",
    "_originalLanguage", "country", "countries", "genres", "studios", "_hasBackground",
)  # fmt: skip


def slim(meta: dict) -> dict:
    """A title with only what the picker needs, safe to keep in the public state branch."""
    out = {k: meta[k] for k in KEEP_FIELDS if k in meta}
    background = meta.get("background")
    if isinstance(background, str) and TMDB_IMAGE.fullmatch(background):
        out["background"] = background
    logo = meta.get("logo")
    if isinstance(logo, str) and LOGO_LINK.fullmatch(logo):
        out["logo"] = logo
    return out


def catalog_page(base: str, kind: str, catalog_id: str, page: int = 0) -> list[dict]:
    """One page (20 titles) of a list from the addon, best first."""
    extra = f"/skip={page * 20}" if page else ""
    data = json.loads(fetch(f"{base}/catalog/{kind}/{catalog_id}{extra}.json"))
    metas = data.get("metas") if isinstance(data, dict) else None
    return [slim(m) for m in metas or [] if isinstance(m, dict)]


def catalog(base: str, kind: str, catalog_id: str, pages: int = 1) -> list[dict]:
    """One list from the addon: its titles, best first, 20 to a page."""
    titles: list[dict] = []
    for page in range(pages):
        found = catalog_page(base, kind, catalog_id, page)
        titles += found
        if len(found) < 20:
            break
    return titles


def interleave(lists: list[list[dict]]) -> list[dict]:
    """Movie and show lists merged by rank: number 1 of each, then number 2 of each."""
    merged = []
    for i in range(max((len(x) for x in lists), default=0)):
        merged += [x[i] for x in lists if i < len(x)]
    return merged


def rating(meta: dict) -> float | None:
    value = meta.get("imdbRating")
    if not isinstance(value, (str, int, float)):
        return None
    try:
        return float(value)
    except ValueError:
        return None


def year(meta: dict) -> int | None:
    for key in ("year", "releaseInfo", "released"):
        match = re.match(r"\d{4}", str(meta.get(key) or ""))
        if match:
            return int(match.group())
    return None


def imdb_of(meta: dict) -> str | None:
    for key in ("imdb_id", "_imdbId", "id"):
        value = meta.get(key)
        if isinstance(value, str) and IMDB_ID.fullmatch(value):
            return value
    return None


def english(meta: dict) -> bool:
    """English-language, by the language where the list gives one, else by the country."""
    places = {meta.get("country")} | set(meta.get("countries") or [])
    places = {p for p in places if isinstance(p, str) and p}
    language = meta.get("_originalLanguage")
    if language:
        return language in ENGLISH and (not places or bool(places & ENGLISH_COUNTRIES))
    return bool(places & ENGLISH_COUNTRIES)


def franchise(meta: dict) -> set[str]:
    """What counts as the same franchise: the title before any colon, number or "and the", less
    a leading "the" (The Batman and Batman: Knightfall; Harry Potter and the ...), and the
    studio."""
    name = str(meta.get("name") or "").lower().removeprefix("the ")
    stem = re.split(r"[:(]| part | \d| and the ", name)[0].strip(" .-")
    keys = {stem} if stem else set()
    for studio in meta.get("studios") or []:
        if isinstance(studio, str) and studio in FRANCHISE_STUDIOS:
            keys.add(FRANCHISE_STUDIOS[studio])
    return keys


def suitable(meta: dict, card: dict, strict: bool) -> bool:
    """A title worth putting on this card. Strict first; the backup only if nothing passes."""
    if not imdb_of(meta) or meta.get("_hasBackground") is False:
        return False
    genres = {g for g in meta.get("genres") or [] if isinstance(g, str)}
    if genres & SKIP_GENRES or genres & set(card.get("skip_genres") or []):
        return False
    if not set(card.get("need_genres") or []) <= genres:
        return False  # Rom-Coms: romance and comedy both, not Anora or Poor Things
    if lead := set(card.get("lead_genres") or []):
        # mainly this genre: a film's first genre is its main one (Toy Story is listed under
        # Comedy too), its first two in the backup tier so a thin card can't run dry; a show's
        # genres come in no useful order, so any place counts
        listed = [g for g in meta.get("genres") or [] if isinstance(g, str)]
        depth = card.get("lead_depth") or (1 if strict else 2)
        if not lead & set(listed if meta.get("type") == "series" else listed[:depth]):
            return False
    score = rating(meta)
    if score is None:
        return bool(card.get("unrated_ok")) and english(meta)
    if strict:
        return english(meta) and score >= MIN_RATING
    return score >= (BACKUP_RATING if english(meta) else FOREIGN_RATING)


def choose(
    titles: list[dict],
    card: dict,
    used: set[str],
    franchises: set[str],
    recent: list[str],
    lately: set[str] | None = None,
    this_year: int | None = None,
    elsewhere: set[str] | None = None,
    seen: list[str] | None = None,
    elsewhere_keys: set[str] | None = None,
) -> tuple[list[dict], list[dict]]:
    """Candidates for one card: the strict ones in order, and the rest as a backup.

    Never a title or franchise another card shows today, nor one this card showed lately, nor
    (for cards that ask) anything older than max_age years. Titles any card showed lately go
    last among the strict ones, so the home page doesn't move one title from card to card.
    Newer titles go first where the card asks for them. A title another card showed this week
    (elsewhere) comes only as a last resort, and among the rest, titles this card never showed
    come first, then the ones it showed longest ago (seen, newest first), so it doesn't cycle.
    """
    this_year = this_year or date.today().year
    lately = lately or set()
    elsewhere = elsewhere or set()
    elsewhere_keys = elsewhere_keys or set()
    seen = seen or []
    fresh = [
        m
        for m in titles
        if imdb_of(m) not in used and imdb_of(m) not in recent and not franchise(m) & franchises
    ]
    if card.get("max_age") is not None:
        oldest = this_year - card["max_age"]
        fresh = [m for m in fresh if (year(m) or this_year) >= oldest]
    if card.get("series_max_age") is not None:
        # no shows that started decades ago (Law & Order on Drama, The Simpsons on Popular)
        oldest = this_year - card["series_max_age"]
        fresh = [m for m in fresh if m.get("type") != "series" or (year(m) or this_year) >= oldest]
    strict = [m for m in fresh if suitable(m, card, True)]
    if card.get("recent_years"):
        newest = this_year - card["recent_years"]
        new = [m for m in strict if (year(m) or 0) >= newest]
        strict = new + [m for m in strict if m not in new]
    strict = [m for m in strict if imdb_of(m) not in lately] + [
        m for m in strict if imdb_of(m) in lately
    ]
    # never shown here first; then the ones shown longest ago (a stable sort keeps the rest)
    age = {i: n for n, i in reversed(list(enumerate(seen)))}  # 0 is yesterday's
    strict.sort(key=lambda m: -age.get(imdb_of(m) or "", len(seen) + 1))
    backup = [m for m in fresh if m not in strict and suitable(m, card, False)]
    if card.get("classic_after") is not None:
        # an owner who wants new things: older films only once the newer ones are used up
        newest = this_year - card["classic_after"]
        old = [m for m in strict if (year(m) or this_year) < newest]
        strict = [m for m in strict if m not in old]
        backup = old + backup
    # a title, or its franchise, another card showed this week only as a last resort
    last = [m for m in strict + backup if imdb_of(m) in elsewhere or franchise(m) & elsewhere_keys]
    strict = [m for m in strict if m not in last]
    backup = [m for m in backup if m not in last] + last
    return strict, backup


def image_urls(meta: dict) -> list[str]:
    """Where to get a title's backdrop: TMDB at full size if the addon names one, else Metahub."""
    urls = []
    background = meta.get("background")
    if isinstance(background, str) and (match := TMDB_IMAGE.fullmatch(background)):
        urls.append(f"https://image.tmdb.org/t/p/original/{match.group(1)}")
    imdb = imdb_of(meta)
    if imdb:
        urls.append(METAHUB.format(imdb))
    return urls


TMDB_API = "https://api.themoviedb.org/3/"
TMDB_PATH = re.compile(r"/[A-Za-z0-9]+\.(?:jpg|png)")
# with a TMDB key, a title needs this many votes on TMDB (shows get far fewer votes than films)...
MIN_VOTES = {"movie": 500, "tv": 150}
# ...or, out in the last 60 days or not out yet (too new for votes), this much popularity. Older
# titles can't get in on popularity alone: TMDB rates little-known ones (Kiff) above 20.
NEW_DAYS = 60
MIN_POPULARITY = 15.0


def tmdb_key() -> str | None:
    """The optional TMDB key (a v3 API key or a v4 read token), from the TMDB_API_KEY secret."""
    key = os.environ.get("TMDB_API_KEY", "").strip()
    return key if re.fullmatch(r"[A-Za-z0-9._-]{20,400}", key) else None


def tmdb_get(path: str, key: str) -> dict:
    """One TMDB API call. A read token goes in a header; a v3 key has to go in the link, which is
    never printed (problems carry no links) and is masked in the workflow log."""
    url = TMDB_API + path
    if key.startswith("eyJ"):
        data = fetch(url, {"Authorization": f"Bearer {key}", "Accept": "application/json"})
    else:
        data = fetch(f"{url}{'&' if '?' in url else '?'}api_key={key}")
    found = json.loads(data)
    if not isinstance(found, dict):
        raise ValueError("not a TMDB answer")
    return found


def tmdb_backdrops(
    meta: dict, key: str, vote_floor: float = 1.0, today: date | None = None
) -> tuple[list[str], bool | None]:
    """With a TMDB key: the title's best backdrops with no text printed on them (TMDB gives
    those no language), best voted first, and whether it is popular enough to show. (None for
    unknown: TMDB failed or has no match.) vote_floor scales the votes needed (Discovery+ is all
    niche shows with a few dozen votes)."""
    imdb = imdb_of(meta)
    if not imdb:
        return [], None
    TMDB_CALLS["tried"] += 1
    try:
        found = tmdb_get(f"find/{imdb}?external_source=imdb_id", key)
        order = ["tv_results", "movie_results"]
        if meta.get("type") != "series":
            order.reverse()
        kind, match = next(
            (
                (("tv" if r == "tv_results" else "movie"), found[r][0])
                for r in order
                if found.get(r)
            ),
            (None, None),
        )
        if not kind or not isinstance(match, dict) or not isinstance(match.get("id"), int):
            return [], None
        votes = match.get("vote_count") or 0
        popularity = match.get("popularity") or 0
        out_on = match.get("release_date") or match.get("first_air_date") or ""
        try:
            age = ((today or date.today()) - date.fromisoformat(out_on)).days
        except TypeError, ValueError:
            age = None  # no date: only votes count
        new = age is not None and age <= NEW_DAYS
        popular = votes >= MIN_VOTES[kind] * vote_floor or (new and popularity >= MIN_POPULARITY)
        images = tmdb_get(f"{kind}/{match['id']}/images?include_image_language=en,null", key)
    except (*FETCH_ERRORS, json.JSONDecodeError, KeyError, IndexError, TypeError):
        return [], None
    TMDB_CALLS["answered"] += 1
    # its English title art, best voted; the list's own link can be in another language (a
    # German logo on The Love Hypothesis), so with TMDB's answer only this one is used
    logos = [
        g
        for g in images.get("logos") or []
        if isinstance(g, dict)
        and g.get("iso_639_1") == "en"
        and isinstance(g.get("file_path"), str)
        and TMDB_PATH.fullmatch(g["file_path"])
    ]
    logos.sort(key=lambda g: (g.get("vote_average") or 0, g.get("vote_count") or 0))
    TMDB_LOGOS[imdb] = [f"https://image.tmdb.org/t/p/w500{g['file_path']}" for g in logos[::-1]]
    TMDB_IDS[imdb] = (kind, match["id"])

    def tmdb_posters(language: str | None) -> list[str]:
        found = [
            g
            for g in images.get("posters") or []
            if isinstance(g, dict)
            and g.get("iso_639_1") == language
            and isinstance(g.get("file_path"), str)
            and TMDB_PATH.fullmatch(g["file_path"])
        ]
        found.sort(key=lambda g: (g.get("vote_average") or 0, g.get("vote_count") or 0))
        return [f"https://image.tmdb.org/t/p/w780{g['file_path']}" for g in found[::-1]]

    extra: list[str] = []
    textless, english_posters = tmdb_posters(None), tmdb_posters("en")
    if fanart := fanart_key():
        # fanart.tv first: hand-picked art, its backgrounds never carry text or logos
        backgrounds, fan_logos, fan_bare, fan_english = fanart_art(
            imdb, kind, match["id"], fanart, key
        )
        extra = backgrounds
        TMDB_LOGOS[imdb] = fan_logos + TMDB_LOGOS[imdb]
        textless, english_posters = fan_bare + textless, fan_english + english_posters
    POSTERS[imdb] = {"textless": textless, "english": english_posters}
    backdrops = [
        b
        for b in images.get("backdrops") or []
        if isinstance(b, dict)
        and b.get("iso_639_1") is None  # no language: no title printed on it
        and isinstance(b.get("file_path"), str)
        and TMDB_PATH.fullmatch(b["file_path"])
        and (b.get("width") or 0) >= 1280
    ]
    backdrops.sort(key=lambda b: (b.get("vote_average") or 0, b.get("vote_count") or 0))
    backdrops.reverse()
    urls = [f"https://image.tmdb.org/t/p/original{b['file_path']}" for b in backdrops[:4]]
    return extra[:PICK_FROM] + [u for u in urls if u not in extra], popular


TMDB_CALLS = {"tried": 0, "answered": 0}  # a key that never gets an answer fails the run

FANART_API = "https://webservice.fanart.tv/v3.2/"
FANART_LINK = re.compile(r"https://assets\.fanart\.tv/[A-Za-z0-9._/-]{1,300}")
FANART_CALLS = {"tried": 0, "answered": 0}
FANART_HEADER = {"name": "api-key"}  # switched to client-key if a personal key is given


def fanart_key() -> str | None:
    """The optional fanart.tv key, from the FANART_API_KEY secret (project or personal key)."""
    key = os.environ.get("FANART_API_KEY", "").strip()
    # fanart.tv keys are 32 hex characters; a label pasted along with one is ignored
    found = re.findall(r"(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])", key)
    if len(found) == 1:
        return found[0]
    return key if re.fullmatch(r"[A-Za-z0-9]{16,64}", key) else None


def fanart_get(path: str, key: str) -> dict | None:
    """One fanart.tv call; None when it has no entry for the title (404). The key goes in a
    header, never in a link. A project key is sent as api-key; if fanart.tv refuses it, the
    run switches to client-key once (a personal key)."""
    import urllib.error

    FANART_CALLS["tried"] += 1
    for header in dict.fromkeys([FANART_HEADER["name"], "api-key", "client-key"]):
        try:
            found = json.loads(fetch(FANART_API + path, {header: key}))
        except urllib.error.HTTPError as error:
            if error.code == 404:
                FANART_CALLS["answered"] += 1
                return None
            if error.code in (401, 403):
                continue
            raise
        FANART_HEADER["name"] = header
        FANART_CALLS["answered"] += 1
        return found if isinstance(found, dict) else None
    return None


def fanart_art(
    imdb: str, kind: str, tmdb_id: int, key: str, tmdb: str
) -> tuple[list[str], list[str], list[str], list[str]]:
    """fanart.tv's art for one title, each most liked first: its backgrounds (text-free by its
    rules), English title logos, text-free posters (language "00") and English posters. Shows
    are filed by TVDB id, which TMDB supplies."""
    try:
        if kind == "movie":
            found = fanart_get(f"movies/{imdb}", key)
            back_types, logo_types = (
                ("moviebackground", "movie4kbackground"),
                (
                    "hdmovielogo",
                    "movielogo",
                ),
            )
        else:
            tvdb = tmdb_get(f"tv/{tmdb_id}/external_ids", tmdb).get("tvdb_id")
            if not isinstance(tvdb, int):
                return [], [], [], []
            found = fanart_get(f"tv/{tvdb}", key)
            back_types, logo_types = (
                ("showbackground", "show4kbackground"),
                (
                    "hdtvlogo",
                    "clearlogo",
                ),
            )
    except (*FETCH_ERRORS, json.JSONDecodeError):
        return [], [], [], []
    if not found:
        return [], [], [], []
    entry: dict = found
    poster_type = "movieposter" if kind == "movie" else "tvposter"

    def ranked(kinds: tuple[str, ...], english: bool, langs: tuple[str, ...] = ()) -> list[str]:
        images = [
            i
            for k in kinds
            for i in entry.get(k) or []
            if isinstance(i, dict)
            and isinstance(i.get("url"), str)
            and FANART_LINK.fullmatch(i["url"])
            and (not english or i.get("lang") in ("en", "00", ""))
            and (not langs or i.get("lang") in langs)
            and str(i.get("season", "all")) in ("all", "0", "")
        ]
        images.sort(key=lambda i: int(i["likes"]) if str(i.get("likes")).isdigit() else 0)
        return [i["url"] for i in reversed(images)]

    return (
        ranked(back_types, english=False),
        ranked(logo_types, english=True),
        ranked((poster_type,), english=False, langs=("00",)),
        ranked((poster_type,), english=False, langs=("en",)),
    )


TMDB_LOGOS: dict[str, list[str]] = {}  # IMDb id: its English title art, best first (or none)
# IMDb id: its posters, best first, fanart.tv's before TMDB's: text-free ones (for the tall genre
# cards, which carry the card's own name) and English ones (the Top 10, whose title is the name)
POSTERS: dict[str, dict[str, list[str]]] = {}
TMDB_IDS: dict[str, tuple[str, int]] = {}  # IMDb id: TMDB's kind and id
TMDB_SERVICES: dict[str, set[int] | None] = {}  # IMDb id: the services that include it


HOME: dict[str, bool | None] = {}  # IMDb id: whether a film is out at home in the region
# the answers saved in history.json ("_home": IMDb id: [answer, day]): a film out at home stays
# so, one not out yet is asked again once a day, and a failed call keeps the last answer, so the
# Top 10's order can't jump mid-day because TMDB missed one call
HOME_BEFORE: dict[str, tuple[bool, int]] = {}
HOME_DAYS = 30  # answers older than this are dropped


def at_home(meta: dict, key: str, today: date) -> bool | None:
    """Whether a film can be watched at home yet: a digital, disc or TV release in the region
    on or before today, by TMDB's release dates (owner's call, Dec 27, 2026: Avengers: Doomsday,
    only in theaters, led the Top 10 and Trending). Shows always are; None when unknown."""
    imdb = imdb_of(meta)
    if not imdb or meta.get("type") == "series":
        return True
    saved = HOME_BEFORE.get(imdb)
    if imdb not in HOME and saved and (saved[0] or saved[1] == today.toordinal()):
        HOME[imdb] = saved[0]  # out at home stays so; not out yet was asked today
    if imdb not in HOME:
        HOME[imdb] = saved[0] if saved else None  # kept if the call below fails
        try:
            if imdb not in TMDB_IDS:
                found = tmdb_get(f"find/{imdb}?external_source=imdb_id", key)
                match = (found.get("movie_results") or [None])[0]
                if isinstance(match, dict) and isinstance(match.get("id"), int):
                    TMDB_IDS[imdb] = ("movie", match["id"])
            kind, tmdb_id = TMDB_IDS.get(imdb, ("", 0))
            if kind == "movie":
                found = tmdb_get(f"movie/{tmdb_id}/release_dates", key)
                region = next(
                    (r for r in found.get("results") or [] if r.get("iso_3166_1") == REGION), None
                )
                if region is not None:
                    HOME[imdb] = any(
                        d.get("type") in (4, 5, 6)
                        and str(d.get("release_date", ""))[:10] <= today.isoformat()
                        for d in region.get("release_dates") or []
                        if isinstance(d, dict)
                    )
        except (*FETCH_ERRORS, json.JSONDecodeError, AttributeError, TypeError):
            pass
    return HOME[imdb]


def home_first(
    metas: list[dict], key: str | None, today: date, deadline: float | None = None
) -> list[dict]:
    """The titles with films still only in theaters moved after the rest, in order. Past the
    deadline only saved answers count."""
    if not key:
        return metas

    def in_theaters(meta: dict) -> bool:
        if deadline is not None and time.monotonic() > deadline:
            saved = HOME_BEFORE.get(imdb_of(meta) or "")
            return HOME.get(imdb_of(meta) or "", saved[0] if saved else None) is False
        return at_home(meta, key, today) is False

    away = [m for m in metas if in_theaters(m)]
    return [m for m in metas if m not in away] + away


def on_service(imdb: str, providers: list[int], key: str) -> bool | None:
    """Whether a service's subscription includes the title, by TMDB's (JustWatch's) list for
    the region; None when unknown. The service lists also take a title the service only rents,
    or gives one free episode of (Stick, an Apple TV show, on Prime Video)."""
    if imdb not in TMDB_SERVICES:
        TMDB_SERVICES[imdb] = None
        if imdb in TMDB_IDS:
            kind, tmdb_id = TMDB_IDS[imdb]
            try:
                found = tmdb_get(f"{kind}/{tmdb_id}/watch/providers", key)
                offers = (found.get("results") or {}).get(REGION) or {}
                TMDB_SERVICES[imdb] = {
                    p["provider_id"]
                    for p in offers.get("flatrate") or []
                    if isinstance(p, dict) and isinstance(p.get("provider_id"), int)
                }
            except (*FETCH_ERRORS, json.JSONDecodeError, AttributeError):
                pass
    services = TMDB_SERVICES[imdb]
    return None if services is None else bool(services & set(providers))


def display(name: str) -> str:
    return name.replace("'", "’")


ROMAN = re.compile(r"[IVXLC]+")  # numbered parts stay in capitals (PART II)
# small words kept lower case when a shouted all-caps name is turned to title case
SMALL_WORDS = {"a", "an", "and", "as", "at", "by", "for", "in", "of", "on", "or", "the", "to"}


def film_name(name: object) -> str:
    """A film's name as a label: one line, and a shouted all-caps name (THE FURTHER
    MIS-ADVENTURES OF CLIFF BOOTH) in title case."""
    text = " ".join(str(name or "").split())[:120]
    if text.isupper() and sum(c.isalpha() for c in text) > 12:

        def word(i: int, w: str) -> str:
            core = w.rstrip(":,.!?")  # MISSION: as a word, its colon kept
            if ROMAN.fullmatch(core) or not all(c.isalpha() or c in "-'’" for c in core):
                return w  # PART II, WALL·E, 9-1-1: as written
            low = core.lower()
            low = low if i and low in SMALL_WORDS else low[:1].upper() + low[1:]
            return low + w[len(core) :]

        text = " ".join(word(i, w) for i, w in enumerate(text.split(" ")))
    return display(text)


def film_year(meta: dict | None) -> str:
    """The year a title came out (a show's first year), or nothing."""
    found = re.search(
        r"(?:19|20)\d\d", str((meta or {}).get("releaseInfo") or (meta or {}).get("year") or "")
    )
    return found.group(0) if found else ""


def fit_line(font, text: str, room: float) -> str:
    """The text, cut with an ellipsis if it is wider than room."""
    if font.getlength(text) <= room:
        return text
    while text and font.getlength(text.rstrip(" :,-") + "…") > room:
        text = text[:-1]
    return text.rstrip(" :,-") + "…" if text else ""


def film_line(film: str, year: str, size: int, room: float):
    """The focus title's film line and its type: "Name · Year" at the usual size when it fits,
    else the name alone, in smaller type until it fits on one line (owner's call, Dec 27, 2026:
    the full name on one line, neither cut nor wrapped; the TV fits the whole title into a fixed
    220 by 100 dp box, so a long name can only be smaller). Cut with an ellipsis only past
    half size."""
    from PIL import ImageFont

    font = ImageFont.truetype(str(LABEL_FONT), size)
    full = f"{film} · {year}" if year else film
    if font.getlength(full) <= room:
        return full, font
    floor = max(12, size // 2)
    while font.getlength(film) > room and font.size > floor:
        font = ImageFont.truetype(str(LABEL_FONT), font.size - 1)
    return fit_line(font, film, room), font


def title_font(name: str, w: int, h: int, size: int | None = None):
    """The name's type: 15% of the card's height (or the shelf's size), smaller only if it
    would not fit."""
    from PIL import ImageFont

    size = size or round(h * 0.15)
    font = ImageFont.truetype(str(FONT), size)
    while font.getlength(display(name)) > w * 0.86 and size > 24:
        size -= 2
        font = ImageFont.truetype(str(FONT), size)
    return font


def shelf_sizes(cards: list[dict]) -> None:
    """One name size per shelf and card shape (owner's call, Dec 27, 2026: Action stood half
    again as tall as Documentary on the same shelf), set by the shelf's longest name, as
    Netflix and Apple TV do: name_size for the wide cards, tall_size for the tall ones."""
    shelves: dict[str, list[dict]] = {}
    for card in cards:
        if not card.get("logo"):
            shelves.setdefault(str(card.get("shelf", card["id"])), []).append(card)
    for group in shelves.values():
        wide = min(title_font(c["name"], *CARD_SIZE).size for c in group)
        tall = min(title_font(c["name"], *TALL_SIZE).size for c in group)
        for card in group:
            card["name_size"], card["tall_size"] = round(wide), round(tall)


def service_logo(logo: str, w: int, h: int):
    """A service's white logo, sized halfway between equal ink and equal outline area, so a thin
    logo isn't huge and a dense one (HBO Max) isn't tiny."""
    from PIL import Image

    with Image.open(LOGOS / logo) as opened:
        mark = opened.convert("RGBA")
    from PIL import ImageStat

    alpha = mark.getchannel("A")
    ink = ImageStat.Stat(alpha).sum[0] / 255  # inked pixels
    by_ink = (w * h * 0.018 / ink) ** 0.5
    by_area = (w * h * 0.055 / (mark.width * mark.height)) ** 0.5
    scale = (by_ink * by_area) ** 0.5
    scale = min(scale, w * 0.5 / mark.width, h * 0.3 / mark.height)
    scale = max(scale, h * 0.1 / mark.height)
    return mark.resize(
        (round(mark.width * scale), round(mark.height * scale)), Image.Resampling.LANCZOS
    )


def brightness(image, box: tuple[int, int, int, int]) -> float:
    from PIL import ImageStat

    return ImageStat.Stat(image.convert("L").crop(box)).mean[0] / 255


def blank_share(image) -> float:
    """The share of the picture that is plain, bright space: 60 pixel squares that are light
    and nearly flat. A detailed bright picture scores low; a poster-style backdrop high."""
    from PIL import ImageOps, ImageStat

    grey = ImageOps.fit(image.convert("L"), CARD_SIZE)
    squares = blank = 0
    for y in range(0, CARD_SIZE[1], 60):
        for x in range(0, CARD_SIZE[0], 60):
            stat = ImageStat.Stat(grey.crop((x, y, x + 60, y + 60)))
            squares += 1
            blank += stat.mean[0] > 190 and stat.stddev[0] < 14
    return blank / squares


def framed(image) -> bool:
    """True for a picture with a plain light band along an edge: white bars beside a
    letterboxed poster (Guardians of the Galaxy) or a cream strip over a collage. Fitted
    to the card, these show as flat white edges that no fade hides."""
    from PIL import ImageOps, ImageStat

    grey = ImageOps.fit(image.convert("L"), CARD_SIZE)
    w, h = CARD_SIZE
    side, band = round(w * 0.04), round(h * 0.05)
    edges = ((0, 0, side, h), (w - side, 0, w, h), (0, 0, w, band), (0, h - band, w, h))
    for box in edges:
        stat = ImageStat.Stat(grey.crop(box))
        if stat.mean[0] > 200 and stat.stddev[0] < 6:  # a white door (The Shining) is not flat
            return True
    return False


def _fade(t: float, stops: Sequence[tuple[float, float]]) -> float:
    for (a, va), (b, vb) in zip(stops, stops[1:], strict=False):
        if a <= t <= b:
            return va + (vb - va) * (t - a) / (b - a)
    return stops[-1][1]


@functools.cache
def hero_scrim(width: int = 192, height: int = 108):
    """How dark the TV app's fullscreen hero fades are at each point (255 = page colour):
    NuvioTV ModernHomeHero, left fade over 65% of the width, bottom fade from 64% down."""
    from PIL import Image

    side = ((0, 1), (0.22, 0.9), (0.46, 0.8), (0.76, 0.42), (1, 0))
    foot = ((0, 0), (0.3, 0.35), (0.6, 0.75), (1, 1))
    mask = Image.new("L", (width, height))
    for y in range(height):
        ty = y / (height - 1)
        bottom = 0.0 if ty < 0.64 else _fade((ty - 0.64) / 0.36, foot)
        for x in range(width):
            tx = x / (width - 1) / 0.65
            left = _fade(tx, side) if tx <= 1 else 0
            mask.putpixel((x, y), round(255 * (1 - (1 - left) * (1 - bottom))))
    return mask


def behind_cards_bright(image) -> bool:
    """True when the picture, as the TV shows it full screen behind the rows, stays bright
    where the cards sit: white studio backgrounds (Forrest Gump's bench, Ted's family)."""
    from PIL import Image, ImageStat

    scrim = hero_scrim()
    grey = image.convert("L").resize(scrim.size)
    shown = Image.composite(Image.new("L", scrim.size, PAGE), grey, scrim)
    w, h = scrim.size
    left, top, right, bottom = CARD_AREA
    area = shown.crop((round(w * left), round(h * top), round(w * right), round(h * bottom)))
    counts = area.histogram()
    white = sum(counts[180:]) / max(1, sum(counts))
    light = ImageStat.Stat(area).mean[0] / 255
    return light > CARDS_BRIGHT or white > CARDS_WHITE


TOP_GLARE = 0.10  # share of near-white where the TV shows the hero clearly: more glares


def top_glare(image) -> float:
    """The share of the hero that is near white where the TV shows it clearly, above the rows
    and clear of the left fade (a white wall behind Fight Club's Tyler Durden flashed on the
    dark home screen, Dec 27, 2026)."""
    from PIL import Image

    scrim = hero_scrim()
    grey = image.convert("L").resize(scrim.size)
    shown = Image.composite(Image.new("L", scrim.size, PAGE), grey, scrim)
    w, h = scrim.size
    area = shown.crop((round(w * 0.35), 0, w, round(h * CARD_AREA[1])))
    counts = area.histogram()
    return sum(counts[226:]) / max(1, sum(counts))


@functools.cache
def view_weights(width: int = 384, height: int = 216):
    """Where the TV leaves the hero in view (255 = fully seen): clear of the fullscreen fades
    and above the rows, so mostly the top right."""
    from PIL import ImageDraw, ImageOps

    view = ImageOps.invert(hero_scrim(width, height))
    ImageDraw.Draw(view).rectangle((0, round(height * CARD_AREA[1]), width, height), fill=0)
    return view


def in_view(image) -> float:
    """The share of the picture's detail (its edges: faces, figures, things) that the TV shows,
    0 to 1. A subject on the right scores high; one on the left, under the dark fade, or low
    behind the rows scores low. Plain sky and fog carry little detail either way. A picture
    that is murky where the TV shows it (under VIEW_DIM) scores 0."""
    from PIL import ImageChops, ImageFilter, ImageOps, ImageStat

    view = view_weights()
    w, h = view.size
    grey = ImageOps.fit(image.convert("L"), (w, h))
    # multiply scales by 1/255, so this weighted average is already 0 to 1
    light = ImageStat.Stat(ImageChops.multiply(grey, view)).sum[0] / ImageStat.Stat(view).sum[0]
    if light < VIEW_DIM:
        return 0.0
    edges = grey.filter(ImageFilter.FIND_EDGES).crop((1, 1, w - 1, h - 1))
    total = ImageStat.Stat(edges).sum[0]
    seen = ImageStat.Stat(ImageChops.multiply(edges, view.crop((1, 1, w - 1, h - 1)))).sum[0]
    return seen / total if total else 0.0


def shows_subject(data: bytes, small_logo: bool = False) -> float:
    """How much of a backdrop's subject the TV shows (in_view), after the cards' checks: raises
    ValueError for a picture no card or hero should use."""
    from PIL import Image, ImageOps

    with Image.open(io.BytesIO(data)) as opened:
        source = opened.convert("RGB")
    vet(ImageOps.fit(source, CARD_SIZE, Image.Resampling.LANCZOS), small_logo)
    return in_view(source)


def by_subject(found: list[tuple[float, bytes]]) -> list[bytes]:
    """Backdrops in the order to use them: the most of the subject in view first, with the best
    voted one (first found) ahead unless another shows VOTE_EDGE more."""
    order = sorted(
        range(len(found)), key=lambda i: found[i][0] + (VOTE_EDGE if i == 0 else 0), reverse=True
    )
    return [found[i][1] for i in order]


def fanart_first(found: list[tuple[float, bytes, str]]) -> list[tuple[bytes, str]]:
    """Backdrops in the order to use them, with their links: fanart.tv's before any other
    (owner, Dec 27, 2026: its hand-picked art whenever it can), each group by_subject, so its
    most liked one leads unless another of its own shows the subject much better."""
    out: list[tuple[bytes, str]] = []
    for fan in (True, False):
        group = [f for f in found if bool(FANART_LINK.fullmatch(f[2])) is fan]
        links = {id(data): url for _, data, url in group}
        out += [(d, links[id(d)]) for d in by_subject([(score, d) for score, d, _ in group])]
    return out


def source_of(url: str) -> str:
    """Where a picture came from, kept with each pick so the art's sources can be checked."""
    if FANART_LINK.fullmatch(url):
        return "fanart"
    if url.startswith("https://image.tmdb.org/"):
        return "tmdb"
    return "metahub" if "metahub" in url else "list"


def boxed(image) -> bool:
    """True for a small picture set in the middle of flat bars (a framed Beetlejuice portrait
    on black): the outer fifths on both sides are one flat tone, so the card looks empty."""
    from PIL import ImageOps, ImageStat

    grey = ImageOps.fit(image.convert("L"), CARD_SIZE)
    w, h = CARD_SIZE
    side = round(w * 0.225)
    flat = [ImageStat.Stat(grey.crop(box)).stddev[0] < 10 for box in
            ((0, 0, side, h), (w - side, 0, w, h))]  # fmt: skip
    middle = ImageStat.Stat(grey.crop((side, 0, w - side, h))).stddev[0]
    return all(flat) and middle > 25


def luminance(value: float) -> float:
    """Relative luminance of a grey level, as used for contrast ratios."""
    v = value / 255
    return v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4


def contrast(a: float, b: float) -> float:
    la, lb = sorted((luminance(a), luminance(b)), reverse=True)
    return (la + 0.05) / (lb + 0.05)


def open_art(data: bytes | None):
    """A film's title art (a clear PNG logo), trimmed to its ink, or None if it is unusable."""
    if not data:
        return None
    from PIL import Image, ImageStat, UnidentifiedImageError

    try:
        with Image.open(io.BytesIO(data)) as opened:
            art = opened.convert("RGBA")
    except UnidentifiedImageError, OSError, ValueError:
        return None
    if ImageStat.Stat(art.getchannel("A")).extrema[0][0] > 200:
        return None  # no clear background: a photo, not a logo
    box = art.getchannel("A").point(lambda a: 255 if a > 40 else 0).getbbox()
    if not box:
        return None
    art = art.crop(box)
    ink = ImageStat.Stat(art.getchannel("A")).mean[0] / 255
    # a hairline or a speck is not a title
    if ink < 0.04 or art.width < 40 or art.height < 12:
        return None
    solid = art.getchannel("A").point(lambda a: 255 if a > 128 else 0)
    if not solid.getbbox():
        return art
    # a plate (lettering printed on a sign, as one Beetlejuice logo is) fills its whole box;
    # letters never do
    if ImageStat.Stat(solid).mean[0] / 255 > PLATE:
        return None
    # mostly see-through: a cloud or glow behind the letters (Gone Girl, John Wick's neon)
    # turns to haze over a picture
    alpha = art.getchannel("A").histogram()
    if sum(alpha[31:220]) > HAZE * sum(alpha[31:]):
        return None
    # lettering in one even tone only (dark letters on a light sign would become a blob):
    # grey, silver or black (Gone Girl, Avengers) reads faint on a dark picture, and so does
    # dark art in one colour (John Wick's deep red); make it white. Coloured art keeps its
    # colours
    level = ImageStat.Stat(art.convert("L"), solid)
    even = level.stddev[0] < 50
    grey = ImageStat.Stat(art.convert("HSV").getchannel("S"), solid).mean[0] < 40
    dark = contrast(level.mean[0], FOCUS_GROUND) < DARK_ART
    if even and (grey or dark):
        white = Image.new("RGBA", art.size, (255, 255, 255, 0))
        white.putalpha(art.getchannel("A"))
        art = white
    return art


def fit_art(art, max_w: float, max_h: float):
    from PIL import Image

    scale = min(max_w / art.width, max_h / art.height)
    return art.resize(
        (max(1, round(art.width * scale)), max(1, round(art.height * scale))),
        Image.Resampling.LANCZOS,
    )


def ink_level(art) -> float | None:
    """The average grey level of the title art's solid ink, or None if it has none."""
    from PIL import ImageStat

    mask = art.getchannel("A").point(lambda a: 255 if a > 128 else 0)
    if not mask.getbbox():
        return None
    return ImageStat.Stat(art.convert("L"), mask).mean[0]


def stands_out(card, art, x: int, y: int) -> bool:
    """True when the title art's ink contrasts enough with the picture right behind it."""
    from PIL import ImageStat

    ink = ink_level(art)
    if ink is None:
        return False
    # the picture right under the letters, and its brighter parts, not the average: gold art
    # on a busy gold backdrop averages out fine but reads as a smudge
    mask = art.getchannel("A").point(lambda a: 255 if a > 128 else 0)
    behind = card.convert("L").crop((x, y, x + art.width, y + art.height))
    counts = behind.histogram(mask)
    total, seen, bright = sum(counts), 0, 255
    for level in range(255, -1, -1):
        seen += counts[level]
        if seen >= total * 0.1:
            bright = level
            break
    ground = max(ImageStat.Stat(behind, mask).mean[0], bright * 0.8)
    if ink < ground:  # dark art on a light patch: judge it against the light parts
        ground = bright
    return contrast(ink, ground) >= ART_CONTRAST


def hairline(art) -> bool:
    """True for art that is mostly air: thin letters spread wide (Tenet), which shrink to a
    sliver as a focus title."""
    from PIL import ImageStat

    solid = ImageStat.Stat(art.getchannel("A")).mean[0] / 255
    return solid < 0.12 or art.width > art.height * 7


def biggest_line(art) -> int:
    """The height of the art's tallest line of lettering, in pixels."""
    mask = art.getchannel("A").point(lambda a: 255 if a > 128 else 0)
    rows = [mask.crop((0, y, art.width, y + 1)).getbbox() is not None for y in range(art.height)]
    best = run = 0
    for inked in rows:
        run = run + 1 if inked else 0
        best = max(best, run)
    return best


def stroke(art) -> float:
    """The lettering's average stroke width in pixels: twice the ink over its outline."""
    from PIL import ImageChops, ImageFilter, ImageStat

    mask = art.getchannel("A").point(lambda a: 255 if a > 128 else 0)
    ink = ImageStat.Stat(mask).sum[0] / 255
    edge = ImageStat.Stat(ImageChops.subtract(mask, mask.filter(ImageFilter.MinFilter(3))))
    return 2 * ink / max(1.0, edge.sum[0] / 255)


def legible(art, w: int, h: int) -> bool:
    """Title art as drawn on the card is big and bold enough to read from the couch: not a
    small emblem (Jurassic Park's badge), not thin lines, not script or hairline type."""
    big_enough = art.height >= h * 0.075 and art.width >= w * 0.15
    readable = biggest_line(art) >= h * 0.06  # 32px lines on the card
    return big_enough and readable and stroke(art) >= MIN_STROKE


def card_art(art, w: int, h: int, cap: float):
    """Title art at its size on the card, under a card name whose capitals are cap tall."""
    art = size_art(art, w, h)
    # the film's lettering stays clearly smaller than the card's name (Fjord over Drama)
    line = biggest_line(art)
    if line > cap * 0.85:
        shrink = cap * 0.85 / line
        art = fit_art(art, art.width * shrink, art.height * shrink)
    return art


def size_art(art, w: int, h: int):
    """Title art scaled until it touches one side of a fixed wide box, 30% of the card's width
    by 17% of its height (about 3.1:1), as Apple TV and Max size title treatments: a wide logo
    fills the width, a stacked one the height, and neither swings in size from card to card."""
    return fit_art(art, w * 0.30, h * 0.17)


def name_fade(card):
    """The dark fade under a card's name, as a mask: made stronger where the picture is bright,
    so the name always reads."""
    from PIL import Image

    w, h = card.size
    under = brightness(card, (0, round(h * 0.62), round(w * 0.62), h))
    strength = min(1.0, 0.92 + max(0.0, under - 0.35))
    fade = Image.new("L", (w, h))
    px = fade.load()
    if px is None:
        raise RuntimeError("could not draw the fade")
    for y in range(h):
        # dark at the bottom, clear by 40% from the top
        v = max(0.0, (y / h - 0.4) / 0.6)
        for x in range(w):
            # a little darker on the left, where the name sits
            px[x, y] = round(255 * min(1.0, v**1.3 * strength + max(0.0, 0.4 - x / w) * v))
    return fade


FADE_INK = (8, 8, 8)


def letter(image, name: str, logo: str | None = None, size: int | None = None):
    """The card's name (or service logo) bottom left, over a dark fade made stronger where the
    picture is bright, so the name always reads. The film's name is not on the card (owner's
    call, Dec 27, 2026: tried in the top right corner and taken off the same day); the focus
    title names it."""
    from PIL import Image, ImageDraw

    w, h = image.size
    card = image.convert("RGB")
    card = Image.composite(Image.new("RGB", (w, h), FADE_INK), card, name_fade(card))
    pad = round(w * 0.06)  # clear of the tile's rounded corners and TV overscan
    if logo:
        mark = service_logo(logo, w, h)
        card.paste(mark, (pad, round(h - pad * 0.75 - mark.height)), mark)
        return card
    draw = ImageDraw.Draw(card)
    font = title_font(name, w, h, size)
    baseline = round(h - pad * 0.75)
    draw.text((pad, baseline), display(name), font=font, fill=(255, 255, 255), anchor="ls")
    return card


def subject_left(image, width: int) -> int:
    """Where a crop width pixels wide should start to hold the most of the picture's detail
    (its edges: faces, figures), so a tall card cut from a wide backdrop keeps the subject."""
    from PIL import ImageFilter, ImageOps, ImageStat

    small_w = 192
    scale = image.width / small_w
    grey = ImageOps.fit(image.convert("L"), (small_w, round(image.height / scale)))
    edges = grey.filter(ImageFilter.FIND_EDGES).crop((1, 1, small_w - 1, grey.height - 1))
    columns = (
        [0.0]
        + [
            ImageStat.Stat(edges.crop((x, 0, x + 1, edges.height))).sum[0]
            for x in range(edges.width)
        ]
        + [0.0]
    )
    span = max(1, round(width / scale))
    best, start = -1.0, 0
    for x in range(0, len(columns) - span + 1):
        total = sum(columns[x : x + span])
        if total > best:
            best, start = total, x
    return max(0, min(image.width - width, round(start * scale)))


def tall_crop(picture: bytes) -> bytes:
    """A 2:3 cut of a wide picture around its subject, as a JPEG."""
    from PIL import Image

    with Image.open(io.BytesIO(picture)) as opened:
        source = opened.convert("RGB")
    crop_w = round(source.height * 2 / 3)
    left = subject_left(source, crop_w)
    out = io.BytesIO()
    source.crop((left, 0, left + crop_w, source.height)).save(out, "JPEG", quality=92)
    return out.getvalue()


def tall_card(
    hero: bytes, name: str, poster: bytes | None = None, size: int | None = None
) -> bytes:
    """A tall (2:3) category card with the card's name over the same dark fade as the wide
    card: the title's text-free poster when it has one (made for this shape), else a cut of
    the card's own hero around its subject."""
    from PIL import Image, ImageOps

    w, h = TALL_SIZE
    with Image.open(io.BytesIO(poster or hero)) as opened:
        source = opened.convert("RGB")
    if poster:
        picture = ImageOps.fit(source, (w, h), Image.Resampling.LANCZOS)
    else:
        crop_w = round(source.height * w / h)
        left = subject_left(source, crop_w)
        picture = source.crop((left, 0, left + crop_w, source.height)).resize(
            (w, h), Image.Resampling.LANCZOS
        )
    out = io.BytesIO()
    letter(picture, name, size=size).save(out, "JPEG", quality=84, optimize=True, progressive=True)
    return out.getvalue()


# Remove the files of cards that are gone (owner's rule: nothing is deleted without his yes, so
# this stays off until he approves the list the job prints). Turn it on only after
# collections.json was imported again in Nuvio, or the TV's old card links show broken pictures.
PRUNE = False
CARD_FOLDERS = ("art", "hero", "logo", "poster", "focus")


def stray_files(out: Path, cards: list[dict]) -> list[Path]:
    """Card pictures no card uses any more: the files of retired or renamed cards, the old
    square service tiles and the hero video files (focus/, switched off Dec 26, 2026)."""
    wanted: set[str] = set()
    for card in cards:
        cid = card["id"]
        wanted |= {f"art/{cid}.jpg", f"hero/{cid}.jpg", f"logo/{cid}.png", f"poster/{cid}.jpg"}
        if card.get("shape"):
            wanted.add(f"art/{cid}-{card['shape']}.jpg")
    return sorted(
        file
        for folder in CARD_FOLDERS
        if (out / folder).is_dir()
        for file in (out / folder).iterdir()
        if file.is_file() and f"{folder}/{file.name}" not in wanted
    )


def prune(out: Path, cards: list[dict], history: dict, remove: bool) -> list[str]:
    """List (and with remove, delete) stray card files and the history of cards that are gone.
    The shared history keys (those starting with _) stay, except the retired hero video's."""
    files = stray_files(out, cards)
    ids = {card["id"] for card in cards}
    keys = [k for k in history if (not k.startswith("_") and k not in ids) or k == "_focus"]
    if not files and not keys:
        return []
    size = sum(file.stat().st_size for file in files) / 1e6
    names = ", ".join(f"{f.parent.name}/{f.name}" for f in files)
    if not remove:
        return [
            f"{len(files)} stray files ({size:.1f} MB) and {len(keys)} old history entries wait"
            f" for the owner's yes to be removed: {names}"
        ]
    for file in files:
        file.unlink()
    for key in keys:
        history.pop(key, None)
    return [f"removed {len(files)} stray files ({size:.1f} MB) and {len(keys)} history entries"]


def shaped_cards(out: Path, cards: list[dict]) -> None:
    """The tall versions of cards whose shelf shows them that shape (layout C, owner's pick
    Dec 26): art/<id>-tall.jpg from the title's poster (poster/<id>.jpg) or else the card's
    hero. Drawn the same from the same pictures, so an unchanged card keeps the same bytes."""
    for card in cards:
        shape = card.get("shape")
        file = out / "art" / f"{card['id']}-{shape}.jpg"
        hero = out / "hero" / f"{card['id']}.jpg"
        if shape != "tall" or not hero.is_file():
            continue
        poster = out / "poster" / f"{card['id']}.jpg"
        data = tall_card(
            hero.read_bytes(),
            card["name"],
            poster.read_bytes() if poster.is_file() else None,
            card.get("tall_size"),
        )
        if not file.is_file() or file.read_bytes() != data:
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(data)


def rgb(color: str) -> tuple[int, int, int]:
    value = color.removeprefix("#")
    return (int(value[0:2], 16), int(value[2:4], 16), int(value[4:6], 16))


SERVICE_LOGO_GROW = 1.8  # the logo's size on the tile (owner, Dec 27: larger logos)


def service_tile(logo: str, tile: dict, size: tuple[int, int] = CARD_SIZE):
    """A streaming service's card: its logo, centred and sharp, on its one flat brand colour
    (owner's call Dec 27, 2026: the old glow and fade looked blurry and off-colour). Drawn at
    twice size and made smaller, the same every run, so its bytes (and the apps' cached copy)
    never change."""
    from PIL import Image

    w, h = size[0] * 2, size[1] * 2
    card = Image.new("RGB", (w, h), rgb(tile["color"]))
    # a per-service nudge where equal sizing still looks off by eye (HBO Max's dense block)
    grow = float(tile.get("scale", 1.0)) * SERVICE_LOGO_GROW
    mark = service_logo(logo, round(w * grow), round(h * grow))
    if tile.get("mark"):
        tinted = Image.new("RGBA", mark.size, (*rgb(tile["mark"]), 0))
        tinted.putalpha(mark.getchannel("A"))
        mark = tinted
    card.paste(mark, ((w - mark.width) // 2, (h - mark.height) // 2), mark)
    return card.resize(size, Image.Resampling.LANCZOS)


def tile_jpeg(card) -> bytes:
    """A service tile as a JPEG: full colour detail (no chroma subsampling), so a red or green
    logo's edges stay sharp."""
    out = io.BytesIO()
    card.save(out, "JPEG", quality=92, optimize=True, progressive=True, subsampling=0)
    return out.getvalue()


def focus_ready(art) -> bool:
    """Title art that reads on the app's dark hero fade (dark art like The Odyssey's vanishes)
    and is not a hairline."""
    ink = ink_level(art)
    return ink is not None and contrast(ink, FOCUS_GROUND) >= FOCUS_CONTRAST and not hairline(art)


# a film whose title is a genre word ("The Drama") reads as a mislabelled card under its art
GENRE_WORDS = {
    "action", "animation", "comedy", "crime", "documentary", "drama", "family", "fantasy",
    "horror", "mystery", "romance", "thriller",
}  # fmt: skip


def names_a_genre(title: str) -> bool:
    return bool(set(re.findall(r"[a-z]+", title.lower())) & GENRE_WORDS)


def title_logo(
    name: str,
    logo: str | None = None,
    label: tuple[str, str] | None = None,
) -> bytes:
    """The TV app's focus title, on a clear background: the card's name big, on one line, or a
    service's logo in the name's place, and above it, in the top left, a small line naming the
    film or show the card shows today and its year (owner's ask, Dec 27, 2026: not right next to
    the name). The app fits the picture into a 220 by 100 dp box (Apple TV's title art size,
    owner's pick Dec 25), so every picture is that box's shape: a long name gets smaller type
    instead of a wider picture."""
    from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageStat

    font = title_font("H", 4000, round(LOGO_HEIGHT / 0.15 * 0.75))
    ascent, descent = font.getmetrics()
    top = font.getbbox("H")[1]  # from the top of the line to the top of the capitals
    cap = ascent - top
    band = ascent + descent - top  # the name's line: top of its capitals to its lowest descender
    small = ImageFont.truetype(str(LABEL_FONT), round(cap * 0.46))
    s_ascent, s_descent = small.getmetrics()
    s_top = small.getbbox("H")[1]
    row = s_ascent + s_descent - s_top  # the film line's row, kept even when empty
    gap = round(cap * 0.7)  # clear space between the film line and the name
    height = row + gap + band
    widest = round(height * FOCUS_BOX)  # the box's shape
    baseline = row + gap + cap  # the name's baseline, the same on every card
    mark = Image.new("RGBA", (widest, height))
    draw = ImageDraw.Draw(mark)
    if logo:
        # every logo covers the same area as a wordmark about as tall as the names' capitals
        # (so a stacked HBO Max or a round Disney+ isn't tiny next to Netflix), sitting on the
        # names' baseline
        with Image.open(LOGOS / logo) as opened:
            sign = opened.convert("RGBA")
        sign = sign.crop(sign.getchannel("A").getbbox() or (0, 0, 1, 1))
        # sized halfway between equal outline area and equal ink, like the service tiles, so a
        # light script logo (Paramount+, discovery+) isn't half the weight of a dense one
        area = (cap * 1.25) ** 2 * 3.6
        ink = ImageStat.Stat(sign.getchannel("A")).sum[0] / 255
        by_area = (area / (sign.width * sign.height)) ** 0.5
        by_ink = (area * 0.45 / max(1.0, ink)) ** 0.5
        scale = max((by_area * by_ink) ** 0.5, cap * 0.8 / sign.height)
        scale = min(scale, widest / sign.width, (cap + gap * 0.5) / sign.height)
        sign = fit_art(sign, sign.width * scale, sign.height * scale)
        mark.alpha_composite(sign, (0, baseline - sign.height))
    else:
        text = display(name)  # one line always (owner's call, Dec 25)
        while font.getlength(text) > widest and font.size > 24:
            font = ImageFont.truetype(str(FONT), font.size - 2)  # long names: smaller type
        left = font.getbbox(text)[0]
        draw.text((-left, baseline), text, font=font, fill=(255, 255, 255, 255), anchor="ls")
    if label and label[0]:
        # on the usual line's baseline, whatever its size, so it keeps clear of the name
        line, font_line = film_line(label[0], label[1], round(small.size), widest)
        left = font_line.getbbox(line)[0]
        draw.text(
            (-left, s_ascent - s_top), line, font=font_line, fill=(232, 232, 232, 255), anchor="ls"
        )
    pad = 24
    out = Image.new("RGBA", (mark.width + 2 * pad, mark.height + 2 * pad))
    # a soft shadow so the title reads on a bright backdrop
    shadow = Image.new("RGBA", out.size)
    shadow.paste((0, 0, 0, 150), (pad, pad), mark)
    out = Image.alpha_composite(out, shadow.filter(ImageFilter.GaussianBlur(10)))
    out.alpha_composite(mark, (pad, pad))
    data = io.BytesIO()
    out.save(data, "PNG", optimize=True)
    return data.getvalue()


def render(
    data: bytes,
    name: str,
    logo: str | None = None,
    tile: dict | None = None,
    size: int | None = None,
) -> tuple[bytes, bytes]:
    """The lettered card and the plain hero backdrop, both 16:9 JPEGs.

    Raises ValueError for a picture that is mostly white or has a white band along an edge,
    which no fade can rescue, for a nearly
    black one, and for a very dark one on a service card, where only a small logo sits on it.
    """
    from PIL import Image, ImageOps

    with Image.open(io.BytesIO(data)) as opened:
        source = opened.convert("RGB")
    fitted = ImageOps.fit(source, CARD_SIZE, Image.Resampling.LANCZOS)
    vet(fitted, bool(logo and not tile))
    hero = ImageOps.fit(source, HERO_SIZE, Image.Resampling.LANCZOS)
    card = service_tile(logo, tile) if logo and tile else letter(fitted, name, logo, size)
    out_card, out_hero = io.BytesIO(), io.BytesIO()
    if logo and tile:
        out_card.write(tile_jpeg(card))
    else:
        card.save(out_card, "JPEG", quality=84, optimize=True, progressive=True)
    hero.save(out_hero, "JPEG", quality=80, optimize=True, progressive=True)
    return out_card.getvalue(), out_hero.getvalue()


def reletter(out: Path, card: dict) -> bool:
    """Draw a card again from its own saved hero in today's design: for a card that keeps
    yesterday's picture (its lists failed) on a new design day, so it doesn't keep the old
    drawing until its next change. Service tiles are redrawn every run anyway."""
    from PIL import Image, ImageOps

    hero = out / "hero" / f"{card['id']}.jpg"
    if card.get("tile"):
        return True
    if not hero.is_file():
        return False
    with Image.open(hero) as opened:
        fitted = ImageOps.fit(opened.convert("RGB"), CARD_SIZE, Image.Resampling.LANCZOS)
    data = io.BytesIO()
    letter(fitted, card["name"], card.get("logo"), card.get("name_size")).save(
        data, "JPEG", quality=84, optimize=True, progressive=True
    )
    (out / "art" / f"{card['id']}.jpg").write_bytes(data.getvalue())
    return True


def vet(fitted, small_logo: bool = False) -> None:
    """Raise ValueError for a backdrop no card, hero or focus title should sit on: mostly white,
    a white band along an edge, a small picture between flat bars, nearly black (very dark
    under a small service logo), still bright behind the cards once the TV's fades apply, or
    glaring white in the part of the hero the TV shows clearly."""
    light = brightness(fitted, (0, 0, *CARD_SIZE))
    if light > TOO_BRIGHT:
        raise ValueError("too bright")
    if blank_share(fitted) > TOO_BLANK:
        raise ValueError("too bright: mostly plain white space")
    if framed(fitted):
        raise ValueError("too bright: a plain white band along an edge")
    if boxed(fitted):
        raise ValueError("a small picture between flat bars")
    if light < TOO_DARK:
        raise ValueError("too dark")
    if small_logo and light < LOGO_TOO_DARK:
        raise ValueError("too dark for a logo")
    if behind_cards_bright(fitted):
        raise ValueError("too bright behind the cards")
    if top_glare(fitted) > TOP_GLARE:
        raise ValueError("glares white above the rows")


def plain_hero(data: bytes) -> bytes:
    """A 1920x1080 hero from a backdrop that passes the cards' checks (ValueError if not)."""
    from PIL import Image, ImageOps

    with Image.open(io.BytesIO(data)) as opened:
        source = opened.convert("RGB")
    vet(ImageOps.fit(source, CARD_SIZE, Image.Resampling.LANCZOS))
    out = io.BytesIO()
    ImageOps.fit(source, HERO_SIZE, Image.Resampling.LANCZOS).save(
        out, "JPEG", quality=80, optimize=True, progressive=True
    )
    return out.getvalue()


def top10_hero(meta: dict, kind: str, deadline: float) -> tuple[bytes | None, bytes | None]:
    """A top 10 title's big picture and title art, chosen like the cards' (text-free, not too
    bright behind the rows; English title art that reads on the dark fade), so the TV's hero
    matches the folder cards' when "Prefer meta from external addon" is off. The picture is
    None when none passes; the art is None when none reads (the TV then writes the name)."""
    from PIL import UnidentifiedImageError

    imdb = imdb_of(meta)
    if not imdb:
        return None, None
    urls = backdrops_of(imdb, kind)
    if own := https(meta.get("background")):
        urls.append(own)
    found: list[tuple[float, bytes, str]] = []
    for url in urls:
        if len(found) >= PICK_FROM or time.monotonic() > deadline:
            break
        try:
            data = fetch(url)
            found.append((shows_subject(data), data, url))
        except (*FETCH_ERRORS, UnidentifiedImageError, ValueError):
            continue
    if not found:
        return None, None  # the TV keeps the list's own picture and title art
    hero = plain_hero(fanart_first(found)[0][0])
    data = None
    if english(meta) and not names_a_genre(str(meta.get("name", ""))):
        if imdb in TMDB_LOGOS:  # TMDB answered: its English art or none
            data = title_art(imdb, TMDB_LOGOS[imdb], False)
        else:
            data = title_art(imdb, meta.get("logo"))
    art = open_art(data)
    if art is None or not focus_ready(art):
        return hero, None
    out = io.BytesIO()
    art.save(out, "PNG", optimize=True)
    return hero, out.getvalue()


def save(out: Path, card: dict, pictures: tuple[bytes, bytes]) -> None:
    for folder, data in zip(("art", "hero"), pictures, strict=True):
        (out / folder).mkdir(parents=True, exist_ok=True)
        (out / folder / f"{card['id']}.jpg").write_bytes(data)


def usable_art(art, name: str = "Drama") -> bool:
    """Title art that will read both on the card (at its drawn size, under this card name) and
    as the focus title."""
    font = title_font(name, *CARD_SIZE)
    cap = -font.getbbox("H", anchor="ls")[1]
    return focus_ready(art) and legible(card_art(art, *CARD_SIZE, cap), *CARD_SIZE)


ART_SKIP: set[str] = set()  # title art links never used (cards.json "art_skip")
ART_CACHE: dict[tuple, bytes | None] = {}  # one run's answers, so a second try fetches nothing


def title_art(
    imdb: str | None,
    link: str | list[str] | None = None,
    english_title: bool = True,
    name: str = "Drama",
) -> bytes | None:
    """The film's own title art, or None; a card is fine without it. The first of its links
    that reads at card size (fanart.tv and TMDB offer several: Jurassic Park's small badge,
    then its wide lettering). The list's own link first (the addon asks for English art);
    Metahub's has no language, so only for English titles (it gave "Los Dinosaurios" for an
    English documentary)."""
    links = link if isinstance(link, list) else [link]
    urls = [
        u for u in links if isinstance(u, str) and LOGO_LINK.fullmatch(u) and u not in ART_SKIP
    ][:6]
    if english_title and imdb and IMDB_ID.fullmatch(imdb):
        urls.append(METAHUB_LOGO.format(imdb))
    cached = (tuple(urls), name)
    if cached in ART_CACHE:
        return ART_CACHE[cached]
    ART_CACHE[cached] = None
    for url in urls:
        try:
            data = fetch(url)
        except FETCH_ERRORS:
            continue
        art = open_art(data)
        if art is not None and usable_art(art, name):
            ART_CACHE[cached] = data
            break
    return ART_CACHE[cached]


def draw_from(
    out: Path,
    card: dict,
    urls: list[str],
    deadline: float | None = None,
    imdb: str | None = None,
    meta: dict | None = None,
    label: tuple[str, str] | None = None,
) -> str:
    """Draw the card, its hero and its focus title, and say where the picture came from ("" if
    nothing drew). label is the film's name and year for the focus title (from meta when not
    given). Of the first PICK_FROM backdrops that load and pass the checks, fanart.tv's come
    first, the one that shows the most of its subject beside the TV's fades leading
    (fanart_first). A tall card also keeps the title's text-free poster (card_poster). Only
    download and picture problems move on to the next source; anything else (a missing font
    or logo) stops the run."""
    from PIL import UnidentifiedImageError

    found: list[tuple[float, bytes, str]] = []
    small_logo = bool(card.get("logo") and not card.get("tile"))
    if label is None:
        label = (film_name(meta.get("name")), film_year(meta)) if meta else ("", "")
    for url in urls:
        if len(found) >= PICK_FROM or (deadline is not None and time.monotonic() > deadline):
            break
        try:
            data = fetch(url)
        except FETCH_ERRORS:
            continue
        try:
            found.append((shows_subject(data, small_logo), data, url))
        except UnidentifiedImageError, ValueError:
            continue
    for data, url in fanart_first(found):
        try:
            pictures = render(
                data, card["name"], card.get("logo"), card.get("tile"), card.get("name_size")
            )
        except UnidentifiedImageError, ValueError:
            continue
        save(out, card, pictures)
        (out / "logo").mkdir(parents=True, exist_ok=True)
        (out / "logo" / f"{card['id']}.png").write_bytes(
            title_logo(card["name"], card.get("logo"), label)
        )
        if card.get("shape") == "tall":
            card_poster(out, card["id"], POSTERS.get(imdb or "", {}).get("textless", []), deadline)
        return source_of(url)
    return ""


POSTER_WHITE = 0.12  # a tall card's poster with more of it near white than this is passed over


def white_share(picture) -> float:
    """The share of a picture that is near white."""
    grey = picture.convert("L").resize((60, 90))
    return sum(1 for v in grey.tobytes() if v > 225) / (60 * 90)


def card_poster(out: Path, cid: str, urls: list[str], deadline: float | None = None) -> None:
    """A tall card's picture (owner, Dec 27, 2026: cuts of a wide backdrop lost the people):
    the title's best text-free poster, fanart.tv's first, saved as poster/<id>.jpg for
    shaped_cards; without one, the old file goes, so the card is cut from today's hero
    instead of showing yesterday's film."""
    from PIL import Image, ImageOps, UnidentifiedImageError

    file = out / "poster" / f"{cid}.jpg"
    for url in urls[:3]:
        if deadline is not None and time.monotonic() > deadline:
            break
        try:
            with Image.open(io.BytesIO(fetch(url))) as opened:
                if opened.height < opened.width * 1.3:
                    continue  # not a poster's shape
                picture = ImageOps.fit(opened.convert("RGB"), TALL_SIZE, Image.Resampling.LANCZOS)
        except (*FETCH_ERRORS, UnidentifiedImageError):
            continue
        if white_share(picture) > POSTER_WHITE:
            continue  # a white frame or sky glares on the dark home screen (Young Sheldon's)
        file.parent.mkdir(parents=True, exist_ok=True)
        data = io.BytesIO()
        picture.save(data, "JPEG", quality=88, optimize=True, progressive=True)
        file.write_bytes(data.getvalue())
        return
    file.unlink(missing_ok=True)


def https(value: object, limit: int = 500) -> str | None:
    """A picture link from the addon, only if it is plain https."""
    if isinstance(value, str) and value.startswith("https://") and len(value) <= limit:
        return value
    return None


def poster_urls(meta: dict) -> list[str]:
    """Where to get a title's poster with its title printed on it (the Top 10's tiles): with a
    TMDB key, fanart.tv's best English posters, then TMDB's; then the addon's own link at a
    sharp size, then Metahub."""
    urls: list[str] = []
    imdb = imdb_of(meta)
    if imdb and (key := tmdb_key()):
        if imdb not in POSTERS:
            tmdb_backdrops(meta, key)
        urls += POSTERS.get(imdb, {}).get("english", [])[:3]
    poster = https(meta.get("poster"))
    if poster and (match := TMDB_IMAGE.fullmatch(poster)):
        urls.append(f"https://image.tmdb.org/t/p/w780/{match.group(1)}")
    elif poster:
        urls.append(poster)
    if imdb:
        urls.append(METAHUB_POSTER.format(imdb))
    return list(dict.fromkeys(urls))


# lists other MDBList users keep up by hand: if their newest title gets this many days old, the
# owner has walked away from it and the card goes stale with no error (checked Dec 26, 2026);
# seasonal lists are left out, they rightly stop growing between seasons
FRESH_LISTS = {"mdblist.86934": 45, "mdblist.2194": 45, "mdblist.18137": 60}
FIRST_TRIES = 10  # a number-one card looks this far down its list for a usable picture
# raise when the cards' drawing or picture sources change, so every card redraws on the next run
ART_DESIGN = "2026-12-27-shelf-sizes"  # redraw: one name size per shelf, text-free posters
TOP10_HERO = "b"  # raise when the top 10 big pictures' choice changes: all redrawn next run
# raise when the tile design changes: w = wide 16:9 tile, x = smaller number, y = tall poster
# tiles that open into the wide one (Dec 26), z = title art beside the number (Dec 27),
# n = square Netflix-style tiles with the real poster (Dec 27), o = fanart.tv's poster first and
# a thicker outline
TILE_STYLE = "o"


def rank_number(rank: int, height: int, room: int):
    """The rank as a tall white Anton number with a thin dark outline and a soft shadow, as an
    RGBA layer. Every rank is sized to fit both the widest digit and a narrowed 10 in room, so
    all ten numbers stand at one height (owner's call, Dec 25)."""
    from PIL import Image, ImageDraw, ImageFilter, ImageFont

    text = str(rank)
    squeeze = 0.66  # a 10 is drawn narrower, so it can stand as tall as the single digits
    stroke = max(2, height // 90)

    def measure(size: int):
        font = ImageFont.truetype(str(NUMBER_FONT), size)

        def wide(d: str) -> int:
            left, _, right, _ = font.getbbox(d)
            return round(right - left)

        overlap = round(size * 0.01)
        ten = round(wide("1") * squeeze) + round(wide("0") * squeeze) - overlap
        need = max(max(wide(d) for d in "023456789"), ten)
        scale = squeeze if len(text) > 1 else 1.0
        return font, [round(wide(d) * scale) for d in text], overlap, need

    size = height * 2
    while True:
        font, widths, overlap, need = measure(size)
        _, top, _, bottom = font.getbbox("8")
        if (need + 2 * stroke <= room and bottom - top <= height) or size <= 40:
            break
        size -= 4
    overlap = overlap if len(text) > 1 else 0
    tall = bottom - top + 2 * stroke + 4
    pad = max(8, height // 12)  # room for the shadow
    width = sum(widths) - overlap * (len(text) - 1) + 2 * stroke + 4
    layer = Image.new("RGBA", (width + 2 * pad, tall + 2 * pad))
    x = pad
    for digit, w in zip(text, widths, strict=True):
        left, _, right, _ = (round(v) for v in font.getbbox(digit))
        glyph = Image.new("RGBA", (right - left + 2 * stroke + 4, tall))
        ImageDraw.Draw(glyph).text(
            (stroke + 2 - left, stroke + 2 - top),
            digit,
            font=font,
            fill=(255, 255, 255),
            stroke_width=stroke,
            stroke_fill=(0, 0, 0),
        )
        if w != right - left:
            glyph = glyph.resize((w + 2 * stroke + 4, tall), Image.Resampling.LANCZOS)
        layer.alpha_composite(glyph, (x, pad))
        x += w - overlap
    shade = Image.new("RGBA", layer.size)
    shade.paste((0, 0, 0, 170), (0, 0), layer)
    shade = shade.filter(ImageFilter.GaussianBlur(max(2, height // 40)))
    out = Image.new("RGBA", layer.size)
    out.alpha_composite(shade, (0, max(1, height // 70)))
    out.alpha_composite(layer)
    return out, pad


def ramp(length: int, stops: Sequence[tuple[float, float]]):
    """A one-pixel strip of alpha values along length, from (position, alpha) stops."""
    from PIL import Image

    strip = Image.new("L", (length, 1))
    strip.putdata([round(_fade(i / max(1, length - 1), stops)) for i in range(length)])
    return strip


def wide_tile(rank: int, picture: bytes, art: bytes | None = None, poster: bool = False) -> bytes:
    """A 16:9 top 10 tile, as tall as every other row (owner's pick, Dec 26: the square tiles
    stood 45% taller): the rank as a tall white number on the TV app's card colour at the left,
    the title's own big picture filling the rest, its English title art small bottom right.
    With poster, the picture is the title's poster (no backdrop passed the checks): it stands
    full height at the right over a blurred copy of itself."""
    from PIL import Image, ImageFilter, ImageOps

    w, h = TOP10_TILE
    tile = Image.new("RGB", (w, h), TOP10_GROUND)
    with Image.open(io.BytesIO(picture)) as opened:
        source = opened.convert("RGB")
    bw = round(w * TOP10_PICTURE)  # the picture's share; the number stands in the rest
    if poster:
        back = ImageOps.fit(source, (bw, h), Image.Resampling.LANCZOS)
        back = back.filter(ImageFilter.GaussianBlur(28))
        back = Image.blend(back, Image.new("RGB", back.size, TOP10_GROUND), 0.45)
        pw = round(h * 2 / 3)
        front = ImageOps.fit(source, (pw, h), Image.Resampling.LANCZOS)
        back.paste(front, (bw - pw, 0))
    else:
        # the subject sits right of centre on the chosen backdrops (in_view), so keep that side
        back = ImageOps.fit(source, (bw, h), Image.Resampling.LANCZOS, centering=(0.62, 0.45))
    tile.paste(back, (w - bw, 0))
    # the picture darkens toward the bottom, then melts into the card colour under the number
    # (in that order, so its left edge meets the strip with no lighter band)
    # turned a quarter clockwise, the strip's start is at the top
    shade = ramp(h, [(0, 0), (0.55, 0), (1, 150)]).transpose(Image.Transpose.ROTATE_270)
    shade = shade.resize((bw, h))
    tile.paste(Image.new("RGB", (bw, h), (0, 0, 0)), (w - bw, 0), shade)
    ground = Image.new("RGB", (bw, h), TOP10_GROUND)
    tile.paste(ground, (w - bw, 0), ramp(bw, [(0, 255), (0.28, 120), (0.5, 0)]).resize((bw, h)))
    room = round(w * TOP10_NUMBER_ROOM)
    number, pad = rank_number(rank, round(h * TOP10_NUMBER), room)
    x = room - number.width + pad
    y = h - number.height + pad - round(h * 0.07)
    tile.paste(number, (x, y), number)
    logo = open_art(art)
    if logo is not None and not poster:
        logo = fit_art(logo, w * 0.40, h * 0.24)
        lx, ly = w - logo.width - round(w * 0.05), h - logo.height - round(h * 0.08)
        if stands_out(tile, logo, lx, ly):
            glow = Image.new("RGBA", (logo.width + 40, logo.height + 40))
            glow.paste((0, 0, 0, 170), (20, 20), logo)
            glow = glow.filter(ImageFilter.GaussianBlur(8))
            tile.paste(glow, (lx - 20, ly - 18), glow)
            tile.paste(logo, (lx, ly), logo)
    out = io.BytesIO()
    # full colour detail: the default halves it, blurring coloured edges by the white number
    tile.save(out, "JPEG", quality=86, optimize=True, progressive=True, subsampling=0)
    return out.getvalue()


def outlined_number(rank: int, height: int):
    """The rank Netflix style: a tall Anton number, near black with a grey outline, as an RGBA
    layer cropped to its ink. A 10 is drawn narrower, at the same height."""
    from PIL import Image, ImageDraw, ImageFont

    text = str(rank)
    font = ImageFont.truetype(str(NUMBER_FONT), height * 2)
    # about 2 dp on the TV's square tile, so the number holds up from the couch (owner's ask,
    # Dec 27, 2026: the hairline outline looked faint)
    stroke = max(3, round(height * 0.028))  # drawn at twice the size, then halved
    left, top, right, bottom = (round(v) for v in font.getbbox(text, stroke_width=stroke))
    layer = Image.new("RGBA", (right - left + 8, bottom - top + 8))
    ImageDraw.Draw(layer).text(
        (4 - left, 4 - top),
        text,
        font=font,
        fill=(12, 12, 12, 255),
        stroke_width=stroke,
        stroke_fill=(178, 178, 178, 255),
    )
    layer = layer.crop(layer.getchannel("A").getbbox() or (0, 0, 1, 1))
    squeeze = 0.6 if len(text) > 1 else 1.0  # a 10 as wide as a 4, so its 0 still shows
    scale = height / layer.height
    return layer.resize(
        (max(1, round(layer.width * scale * squeeze)), height), Image.Resampling.LANCZOS
    )


def square_tile(rank: int, poster: bytes, art: bytes | None = None, name: str = "") -> bytes:
    """A square top 10 tile (owner's pick Dec 27, 2026: Netflix style, the names on the tiles):
    the rank as a big outlined number in the left third, partly behind the title's real poster,
    which carries its own printed title, standing full height on the right. Without a poster
    the picture is a 2:3 cut of the title's big picture, with its English title art (or its
    name in plain type) at the bottom instead."""
    from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageOps

    w, h = TOP10_SQUARE
    tile = Image.new("RGB", (w, h), TOP10_GROUND)
    pw = round(h * 2 / 3)
    with Image.open(io.BytesIO(poster)) as opened:
        picture = ImageOps.fit(opened.convert("RGB"), (pw, h), Image.Resampling.LANCZOS)
    title = open_art(art)
    if title is not None and not focus_ready(title):
        title = None  # dark or hairline title art would vanish on the dark bottom
    if title is not None or name:
        bottom = ramp(h, [(0, 0), (0.55, 0), (1, 200)]).transpose(Image.Transpose.ROTATE_270)
        picture.paste(Image.new("RGB", (pw, h), (0, 0, 0)), (0, 0), bottom.resize((pw, h)))
        foot, room = round(h * 0.95), round(pw * 0.86)
        if title is not None:
            title = fit_art(title, room, h * 0.18)
            picture.paste(title, ((pw - title.width) // 2, foot - title.height), title)
        else:
            font = ImageFont.truetype(str(LABEL_FONT), round(h * 0.06))
            text = fit_line(font, name, room)
            draw = ImageDraw.Draw(picture)
            draw.text((pw // 2, foot), text, font=font, fill="white", anchor="ms")
    number = outlined_number(rank, round(h * TOP10_SQUARE_NUMBER))
    space = w - pw - round(w * 0.03)  # the number's clear room, off the tile's rounded corner
    hidden = max(TOP10_HIDDEN, 1 - space / number.width)
    if hidden > 0.4:  # never so far behind the poster that it misreads: smaller instead
        k = space / (number.width * 0.6)
        number = number.resize((round(number.width * k), round(number.height * k)))
        hidden = 0.4
    x = w - pw - round(number.width * (1 - hidden))
    tile.paste(number, (x, h - number.height - round(h * 0.02)), number)
    # a soft shadow where the poster stands over the number
    shadow = Image.new("L", (w, h))
    ImageDraw.Draw(shadow).rectangle((w - pw, 0, w, h), fill=150)
    tile.paste(Image.new("RGB", (w, h)), (0, 0), shadow.filter(ImageFilter.GaussianBlur(14)))
    tile.paste(picture, (w - pw, 0))
    out = io.BytesIO()
    tile.save(out, "JPEG", quality=86, optimize=True, progressive=True, subsampling=0)
    return out.getvalue()


def top10_item(
    meta: dict,
    rank: int,
    kind: str,
    poster: str,
    background: str | None = None,
    logo: str | None = None,
    wide: str | None = None,
) -> dict:
    """One title in our top 10 catalog: the addon's own details, our square numbered tile as its
    poster and the wide one as its landscapePoster. Nuvio shows the backdrop, title art and
    description in the big picture when it is selected."""
    word = "movies" if kind == "movie" else "shows"
    about = str(meta.get("description") or "").strip()
    item: dict = {
        "id": imdb_of(meta),
        "type": kind,
        "name": str(meta.get("name", ""))[:120],
        "poster": poster,
        # the wide numbered tile when the TV opens a focused card wide, so the number stays
        # (without it, the app swaps in a bare backdrop)
        "landscapePoster": wide or poster,
        "posterShape": "square" if wide else "landscape",
        "description": f"No. {rank} in {word} this week. {about}"[:600].strip(),
    }
    if background:  # our own picks: the list's can be bright or carry text
        item["background"] = background
        if logo:
            item["logo"] = logo
    else:
        for field in ("background", "logo"):
            if link := https(meta.get(field)):
                item[field] = link
    # no year: it shows under each numbered tile (owner's call, Dec 25)
    for field in ("imdbRating", "runtime"):
        if isinstance(meta.get(field), (str, int, float)):
            item[field] = str(meta[field])[:40]
    genres = meta.get("genres")
    if isinstance(genres, list):
        item["genres"] = [str(g)[:40] for g in genres if isinstance(g, str)][:4]
    return item


def top10_manifest(entries: list[dict]) -> dict:
    return {
        "id": TOP10_ADDON,
        "version": "1.0.0",
        "name": "Stumpy Top 10",
        "description": "This week's 10 most watched movies and shows, numbered.",
        "resources": ["catalog"],
        "types": sorted({e["kind"] for e in entries}),
        "idPrefixes": ["tt"],
        "catalogs": [{"type": e["kind"], "id": e["id"], "name": e["name"]} for e in entries],
    }


def top10_metas(out: Path, entries: list[dict]) -> list[dict]:
    """The titles in the top 10 catalogs as they stand (yesterday's, if today's failed)."""
    metas: list[dict] = []
    for entry in entries:
        file = out / "top10" / "catalog" / entry["kind"] / f"{entry['id']}.json"
        if file.is_file():
            metas += json.loads(file.read_text()).get("metas", [])
    return metas


def top_ten(
    entries: list[dict],
    base: str | None,
    out: Path,
    site: str,
    deadline: float,
    skip: set[str] | None = None,
) -> tuple[list[str], bool]:
    """Write the top 10 catalogs and their numbered tiles. Returns the problems met and whether
    any chart failed. A chart that can't be read keeps yesterday's catalog."""
    from PIL import UnidentifiedImageError

    problems: list[str] = []
    failed = False
    folder = out / "top10"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "manifest.json").write_text(json.dumps(top10_manifest(entries), indent=1) + "\n")
    for entry in entries:
        kind, cid = entry["kind"], entry["id"]
        try:
            if not base:
                raise ValueError("no addon link")
            data = json.loads(fetch(f"{base}/catalog/{kind}/{entry['list']}.json"))
            metas = data.get("metas") if isinstance(data, dict) else None
            if not isinstance(metas, list):
                raise ValueError("no titles")
        except (*FETCH_ERRORS, json.JSONDecodeError) as error:
            problems.append(f"{cid}: the chart failed ({type(error).__name__}), kept yesterday's")
            failed = True
            continue
        items: list[dict] = []
        keep: set[str] = set()
        late = False
        # films still only in theaters go after the ones out at home (owner's call, Dec 27,
        # 2026), so the row leads with what can be watched
        metas = home_first(
            [m for m in metas if isinstance(m, dict)][:20], tmdb_key(), date.today(), deadline
        )
        for meta in metas:
            imdb = imdb_of(meta) if isinstance(meta, dict) else None
            if not imdb or not meta.get("name") or imdb in {i["id"] for i in items}:
                continue
            if imdb in (skip or set()):
                # a title the chart lists by mistake (The Story of Film, 2011, at No. 4 in shows
                # on Dec 25, 2026): the next title takes its rank. The card SKIP list is about
                # backdrops, so it does not apply here (Nocturne's poster is fine)
                continue
            rank = len(items) + 1
            # a new title, rank or tile design is a new link, so the apps fetch the new tile
            name = f"{cid}-{rank}-{imdb}-{TILE_STYLE}.jpg"
            path = folder / name
            # its big picture and title art, drawn once per title and design: the tile is cut
            # from the same picture, so the tile and the hero behind it always agree
            hero_name = f"{cid}-{imdb}-hero-{TOP10_HERO}.jpg"
            logo_name = f"{cid}-{imdb}-logo-{TOP10_HERO}.png"
            hero_file, logo_file = folder / hero_name, folder / logo_name
            if not path.is_file():
                if time.monotonic() > deadline:
                    late = True  # out of time, not out of pictures: don't renumber the chart
                    break
                if not hero_file.is_file():
                    hero, art = top10_hero(meta, kind, deadline)
                    if hero:
                        hero_file.write_bytes(hero)
                        if art:
                            logo_file.write_bytes(art)
                if hero_file.is_file():
                    art_data = logo_file.read_bytes() if logo_file.is_file() else None
                    path.write_bytes(wide_tile(rank, hero_file.read_bytes(), art_data))
                else:
                    # no backdrop passed the checks: the poster, standing in the tile
                    for url in poster_urls(meta):
                        if time.monotonic() > deadline:
                            late = True
                            break
                        try:
                            path.write_bytes(wide_tile(rank, fetch(url), poster=True))
                            break
                        except (*FETCH_ERRORS, UnidentifiedImageError):
                            continue
                if not path.is_file() and time.monotonic() > deadline:
                    late = True  # the last download ran past the limit
            if late:
                break
            if not path.is_file():
                continue  # no picture anywhere: the next title takes this rank
            # the square tile the row shows at rest: the title's real poster with its own
            # printed title beside the number. When no poster loads, a cut of its big picture
            # stands in under its own name, and each run tries the poster again, so a passing
            # fault doesn't leave one odd tile in the row for as long as the title holds its rank
            poster_name = name.removesuffix(".jpg") + "-s.jpg"
            stand_name = name.removesuffix(".jpg") + "-sh.jpg"
            poster_path, stand_path = folder / poster_name, folder / stand_name
            if not poster_path.is_file():
                for url in poster_urls(meta):
                    if time.monotonic() > deadline:
                        break
                    try:
                        poster_path.write_bytes(square_tile(rank, fetch(url)))
                        break
                    except (*FETCH_ERRORS, UnidentifiedImageError):
                        continue
            if not poster_path.is_file() and not stand_path.is_file() and hero_file.is_file():
                art_data = logo_file.read_bytes() if logo_file.is_file() else None
                stand_path.write_bytes(
                    square_tile(
                        rank,
                        tall_crop(hero_file.read_bytes()),
                        art_data,
                        film_name(meta.get("name")),
                    )
                )
            tall_name = poster_name if poster_path.is_file() else stand_name
            if not (folder / tall_name).is_file():
                late = time.monotonic() > deadline
                if late:
                    break
                continue  # no poster and no picture: the next title takes this rank
            keep.update({name, tall_name})
            background = logo = None
            if hero_file.is_file():
                keep.add(hero_name)
                background = f"{site}/top10/{hero_name}"
                if logo_file.is_file():
                    keep.add(logo_name)
                    logo = f"{site}/top10/{logo_name}"
            items.append(
                top10_item(
                    meta,
                    rank,
                    kind,
                    f"{site}/top10/{tall_name}",
                    background,
                    logo,
                    wide=f"{site}/top10/{name}",
                )
            )
            if len(items) == 10:
                break
        catalog_file = folder / "catalog" / kind / f"{cid}.json"
        if late and catalog_file.is_file():
            # a half-drawn chart would show wrong numbers: yesterday's stays until the next run
            problems.append(f"{cid}: ran out of time, kept the last chart")
            failed = True  # not updated today: counts toward the stuck-chart alarm
            continue
        if not items:
            problems.append(f"{cid}: no titles could be drawn, kept yesterday's")
            failed = True
            continue
        if len(items) < 10:
            problems.append(f"{cid}: only {len(items)} titles")
        catalog_file.parent.mkdir(parents=True, exist_ok=True)
        catalog_file.write_text(json.dumps({"metas": items}, indent=1, ensure_ascii=False) + "\n")
        # the job's own tiles that dropped out of today's top 10
        for old in [*folder.glob(f"{cid}-*.jpg"), *folder.glob(f"{cid}-*.png")]:
            if old.name not in keep:
                old.unlink()
    return problems, failed


def backdrops_of(imdb: str, kind: str = "movie") -> list[str]:
    """A hand-picked title's backdrops (a season film or a card's fallback): with a TMDB key,
    its clean fanart.tv and TMDB ones first, then Metahub's, whose one picture is often bright
    where the focus title sits."""
    urls = [METAHUB.format(imdb)]
    if key := tmdb_key():
        urls = tmdb_backdrops({"imdb_id": imdb, "type": kind}, key)[0] + urls
    return urls


def rotation_window(past: dict, rotate: int, today: int) -> int:
    """How many of a card's latest picks fall inside its rotation (What's New 3 days, genres 7):
    counted in days, so a day with several mid-day changes doesn't shorten it. Picks saved
    before days were kept count one a day, as they used to."""
    recent = past.get("recent", [])
    saved = past.get("days")
    days: list = saved if isinstance(saved, list) else []
    dated = [d for d in days if isinstance(d, int)]
    window = undated = 0
    for index in range(len(recent)):
        day = days[index] if index < len(days) else None
        if isinstance(day, int):
            inside = today - day < rotate
        elif dated:  # saved before days were kept: one a day, before the oldest dated pick
            inside = today - (min(dated) - 1 - undated) < rotate
            undated += 1
        else:
            inside = index < rotate - 1
        if not inside:
            break
        window += 1
    return window


def check_files(cards: list[dict]) -> None:
    """Every file the drawing needs is here, before anything is fetched."""
    needed = [FONT, NUMBER_FONT, LABEL_FONT] + [LOGOS / c["logo"] for c in cards if c.get("logo")]
    missing = [p.name for p in needed if not p.is_file()]
    if missing:
        raise FileNotFoundError(f"missing: {', '.join(missing)}")


def run(
    cards: list[dict],
    out: Path,
    base: str | None,
    today: int | None = None,
    skip: list[str] | None = None,
    top10_skip: list[str] | None = None,
    deadline: float | None = None,
    art_skip: list[str] | None = None,
    top10: list[dict] | None = None,
    site: str = "",
) -> tuple[dict, list[str], bool]:
    """Draw every card. Returns today's picks, the problems met (no links in them), and whether
    any of them is serious enough to fail the run."""
    check_files(cards)
    shelf_sizes(cards)
    if today is None:
        today = (datetime.now(UTC) - timedelta(hours=DAY_STARTS_UTC)).date().toordinal()
    deadline = time.monotonic() + RUN_SECONDS if deadline is None else deadline
    old = out / "picks.json"
    previous = json.loads(old.read_text()) if old.is_file() else {}
    history_file = out / "history.json"
    history = json.loads(history_file.read_text()) if history_file.is_file() else {}
    # what any card showed in the last few days, so one title doesn't hop from card to card
    shown: dict[str, int] = history.get("_shown", {})
    lately = {i for i, day in shown.items() if today - day <= SHOWN_DAYS}
    # and which card showed it, so it stays off the others for a week
    where: dict[str, list] = history.get("_where", {})
    keys_where: dict[str, list] = history.get("_keys_where", {})  # and each franchise's card
    today_keys: dict[str, list[str]] = {}
    this_year = date.fromordinal(today).year
    picks: dict = {}
    late = False  # a card ran out of time this run
    problems: list[str] = []
    serious = False
    TMDB_CALLS.update(tried=0, answered=0)
    FANART_CALLS.update(tried=0, answered=0)
    FANART_HEADER["name"] = "api-key"
    TMDB_LOGOS.clear()
    POSTERS.clear()
    TMDB_IDS.clear()
    TMDB_SERVICES.clear()
    HOME.clear()
    HOME_BEFORE.clear()
    for imdb, saved in (history.get("_home") or {}).items():
        if isinstance(saved, list) and len(saved) == 2 and isinstance(saved[0], bool):
            if isinstance(saved[1], int):
                HOME_BEFORE[imdb] = (saved[0], saved[1])
    ART_CACHE.clear()
    ART_SKIP.clear()
    ART_SKIP.update(art_skip or [])
    used: set[str] = set(skip or [])
    skipped = set(skip or [])  # titles with bad art: never drawn, whatever the card's rules
    franchises: set[str] = set()
    # the numbered rows' titles and franchises: off every card but What's New (owner's call,
    # Dec 25: a new release there may also be in the top 10)
    top_used: set[str] = set()
    top_keys: set[str] = set()
    if top10:
        found, failed = top_ten(top10, base, out, site, deadline, set(top10_skip or []))
        problems += found
        # and their franchises: no Home Alone 2 on Comedy while Home Alone is No. 4
        for meta in top10_metas(out, top10):
            top_used.add(meta.get("id", ""))
            top_keys |= franchise({"name": meta.get("name", "")})
        last = history.setdefault("_top10", today)  # the last day both charts were read
        if not failed:
            history["_top10"] = today
        elif today - last >= 2:
            problems.append(f"top 10: not updated for {today - last} days")
            serious = True
    lists: dict[tuple[str, str], list[dict]] = {}

    # The first page of each list is read every run; deeper pages once a day, then reused, to
    # go easy on the volunteer-run addon server.
    cache_file = out / "lists.json"
    cache = json.loads(cache_file.read_text()) if cache_file.is_file() else {}
    deep: dict = cache.get("pages", {}) if cache.get("day") == today else {}

    def read(kind: str, catalog_id: str, card_id: str, pages: int = 1) -> list[dict]:
        key = (kind, catalog_id)
        if key not in lists and time.monotonic() > deadline:
            return []
        if key not in lists:
            titles: list[dict] = []
            try:
                for page in range(pages if base else 0):
                    name = f"{kind}/{catalog_id}/{page}"
                    if page and name in deep:
                        found = deep[name]
                    else:
                        found = catalog_page(base or "", kind, catalog_id, page)
                        if page:
                            deep[name] = found
                    titles += found
                    if len(found) < 20:
                        break
            except FETCH_ERRORS as error:
                problems.append(f"{card_id}: a list failed ({type(error).__name__})")
                titles = []
            lists[key] = titles
        return lists[key]

    # The job runs every few hours. A card keeps today's title all day, even when its lists
    # drop it, and changes only when the day turns over (DAY_STARTS_UTC, owner's call Dec 26,
    # 2026): the TV app never rechecks a hero it holds in memory, so a card that changed mid-day
    # showed one film while the hero behind it still showed the last one.
    # Today's titles are held for their own card, so another card can't take one meanwhile.
    held = {
        cid: pick["imdb"]
        for cid, pick in previous.items()
        if isinstance(pick, dict)
        and pick.get("imdb")
        and pick.get("kind") != "fallback"
        and history.get(cid, {}).get("fresh") == today
        and (out / "art" / f"{cid}.jpg").is_file()
    }
    # a new card design redraws every held card at once from its own saved hero (keep), instead
    # of waiting for tomorrow's change
    redesign = history.get("_design") != ART_DESIGN
    # and their franchises, so a card that changes mid-day can't take a sequel of another card's
    held_franchises = {cid: franchise({"name": previous[cid].get("title", "")}) for cid in held}

    def off_limits(card: dict) -> tuple[set[str], set[str]]:
        """The top 10's titles and franchises, unless this card may share them."""
        return (set(), set()) if card.get("top10_ok") else (top_used, top_keys)

    def keep(card: dict) -> bool:
        """Keep today's title and picture on this card all day, whatever its lists or the top
        10 do meanwhile, so its lists needn't be read. On a new design day it is drawn again
        from its own saved hero (reletter), so the picture can't change mid-day under the TV's
        cached hero; a tall card without a poster yet gets one now."""
        cid = card["id"]
        imdb = held.get(cid)
        if not imdb or imdb in used or imdb in skipped:
            return False
        name = str(previous[cid].get("title", ""))
        if redesign:
            if not reletter(out, card):
                problems.append(f"{cid}: no saved hero, so it keeps its old drawing today")
            if card.get("shape") == "tall" and not (out / "poster" / f"{cid}.jpg").is_file():
                kind = "series" if previous[cid].get("kind") == "series" else "movie"
                if key := tmdb_key():
                    tmdb_backdrops({"imdb_id": imdb, "type": kind}, key)
                card_poster(out, cid, POSTERS.get(imdb, {}).get("textless", []), deadline)
        picks[cid] = previous[cid]
        franchises.update(franchise({"name": name}))
        used.add(imdb)
        return True

    # seasons first, so their hand-picked title is theirs and the lists pick around it; then the
    # cards that show their list's number one, so the other cards pick around those
    for card in sorted(cards, key=lambda c: (not c.get("pool"), not c.get("first"))):
        cid = card["id"]
        if keep(card):  # cheap, so even a run past its deadline keeps today's titles
            continue
        past = history.get(cid, {})
        window = rotation_window(past, card.get("rotate", 1), today)
        recent = past.get("recent", [])[:window]
        # nor the same franchise this card showed lately (no two Mission: Impossible days running)
        own = {k for n in past.get("names", [])[:window] for k in franchise({"name": n})}
        own |= {k for keys in past.get("keys", [])[:window] for k in keys}
        top_ids, top_franchises = off_limits(card)
        others = used | top_ids | {i for c, i in held.items() if c != cid}
        blocked = franchises.union(
            top_franchises, *(f for c, f in held_franchises.items() if c != cid)
        )
        done = False
        if time.monotonic() > deadline:
            pass
        elif card.get("pool"):
            # a hand-picked pool, a different film every SEASON_DAYS days, the next if one fails
            pool = card["pool"]
            start = (today // SEASON_DAYS) % len(pool)
            key = tmdb_key()
            for imdb, name in pool[start:] + pool[:start]:
                if imdb in others or franchise({"name": name}) & blocked:
                    continue
                if source := draw_from(
                    out, card, backdrops_of(imdb), deadline, imdb, label=(film_name(name), "")
                ):
                    picks[cid] = {"imdb": imdb, "title": name, "kind": "pool", "source": source}
                    franchises |= franchise({"name": name})
                    done = True
                    break
        elif card.get("first"):
            # the title at the top of the card's first list, the one the owner sees first on
            # opening it (owner's call, Dec 26, 2026: Rising showed Elf, which wasn't in it);
            # the next one down only when a title has no usable picture or another card
            # already shows it (owner's call, Dec 27, 2026: Trending and Popular This Week both
            # showed the same film). No rotation, no rating floor, no skipping the top 10's
            # titles. Taken when the
            # day turns over (4 or 5 am Eastern) and kept all day like the other cards (owner's
            # call: a card that changes mid-day doesn't match the TV's cached hero)
            # a title a card earlier in the order already took this run (the same film topping
            # two lists) moves this card on to its next one down
            kinds = set(card.get("art_kinds") or ["movie", "series"])
            titles = [
                m
                for k, c in card["lists"]
                if k in kinds
                for m in read(k, c, cid, card.get("pages", 1))
            ]
            if card.get("max_age") is not None:
                # the card's age limit (Hot on Streaming: 5 years, not It's a Wonderful Life)
                oldest = this_year - card["max_age"]
                titles = [m for m in titles if (year(m) or this_year) >= oldest]
            if card.get("home_only"):
                titles = home_first(
                    titles[:FIRST_TRIES], tmdb_key(), date.fromordinal(today), deadline
                )
            tried = titles[:FIRST_TRIES]
            # a card retrying mid-day (on its fallback, or its picture lost) must not take a
            # title another card holds today, or that card would change mid-day; nor one a card
            # earlier in the order took this run
            taken = used | {i for c, i in held.items() if c != cid}
            key = tmdb_key()
            for meta in tried:
                imdb = imdb_of(meta) or ""
                if not imdb or imdb in skipped or imdb in taken:
                    continue
                urls = image_urls(meta)
                if key:
                    best, popular = tmdb_backdrops(meta, key, 0.0, date.fromordinal(today))
                    if popular is not None:
                        if not best:
                            continue  # only backdrops with the title printed on them
                        urls = best
                if source := draw_from(out, card, urls, deadline, imdb, meta):
                    picks[cid] = {
                        "imdb": imdb,
                        "title": str(meta.get("name", ""))[:120],
                        "kind": str(meta.get("type", "")),
                        "year": film_year(meta),
                        "source": source,
                    }
                    franchises |= franchise(meta)
                    today_keys[cid] = sorted(franchise(meta))
                    done = True
                    break
        else:
            kinds = set(card.get("art_kinds") or ["movie", "series"])
            pages = card.get("pages", 1)
            titles = interleave([read(k, c, cid, pages) for k, c in card["lists"] if k in kinds])
            elsewhere = {i for i, (c, day) in where.items() if c != cid and today - day <= HOP_DAYS}
            elsewhere_keys = {
                k for k, (c, day) in keys_where.items() if c != cid and today - day <= HOP_DAYS
            }
            strict, backup = choose(
                titles,
                card,
                others,
                blocked | own,
                recent,
                lately,
                this_year,
                elsewhere,
                past.get("recent", []),
                elsewhere_keys,
            )
            key = tmdb_key()
            # a few refused backdrops (white, framed, too dark) must not leave a card stuck
            # with a key, more tries: brand-new films often have only titled backdrops at first
            tried = (strict + backup)[: 20 if key else 14]
            answers: dict[str, tuple[list[str], bool | None]] = {}
            for meta in tried:
                imdb = imdb_of(meta) or ""
                urls = image_urls(meta)
                if key:
                    if imdb not in answers:
                        answers[imdb] = tmdb_backdrops(
                            meta, key, card.get("vote_floor", 1.0), date.fromordinal(today)
                        )
                    best, popular = answers[imdb]
                    if popular is False:
                        continue  # too obscure to put on the home screen
                    if popular is not None:
                        # TMDB answered: only its backdrops with no title printed on them
                        # (the list's own and Metahub's often say DEXTER); none, next title
                        if not best:
                            continue
                        urls = best
                    # only rented there, or one free episode: not that service's show
                    if card.get("providers") and on_service(imdb, card["providers"], key) is False:
                        continue
                if source := draw_from(out, card, urls, deadline, imdb, meta):
                    picks[cid] = {
                        "imdb": imdb,
                        "title": str(meta.get("name", ""))[:120],
                        "kind": str(meta.get("type", "")),
                        "year": film_year(meta),
                        "source": source,
                    }
                    franchises |= franchise(meta)
                    today_keys[cid] = sorted(franchise(meta))
                    done = True
                    break
        if not done and time.monotonic() > deadline:
            problems.append(f"{cid}: ran out of time")
            late = True
        if done:
            used.add(picks[cid]["imdb"])
            if picks[cid]["imdb"] == held.get(cid):
                continue  # a held title is never added to its history twice
            older = past.get("recent", [])
            saved = past.get("days")
            days: list = saved if isinstance(saved, list) else []
            days = (days + [None] * len(older))[: len(older)]  # older history has no days
            history[cid] = {
                "recent": ([picks[cid]["imdb"]] + older)[:HISTORY_PICKS],
                "names": ([picks[cid]["title"]] + past.get("names", []))[:HISTORY_PICKS],
                "keys": (
                    [today_keys.get(cid) or sorted(franchise({"name": picks[cid]["title"]}))]
                    + past.get("keys", [])
                )[:HISTORY_PICKS],
                "days": ([today] + days)[:HISTORY_PICKS],
                "fresh": today,
            }
            continue
        if cid in previous and (out / "art" / f"{cid}.jpg").is_file():
            picks[cid] = previous[cid]
            used.add(previous[cid].get("imdb", ""))
            franchises |= franchise({"name": previous[cid].get("title", "")})
            stale = today - past.get("fresh", today)
            problems.append(f"{cid}: kept yesterday's picture ({stale} days old)")
            serious |= stale >= 2
            if redesign:
                reletter(out, card)
            continue
        if time.monotonic() > deadline + FALLBACK_SECONDS:
            problems.append(f"{cid}: no picture at all (out of time)")
            serious = True
        elif source := draw_from(
            out,
            card,
            backdrops_of(card["fallback"]),
            deadline + FALLBACK_SECONDS,
            imdb=card["fallback"],
        ):
            picks[cid] = {
                "imdb": card["fallback"],
                "title": "",
                "kind": "fallback",
                "source": source,
            }
            used.add(card["fallback"])
            # a card on its fallback counts as failing since its last real pick, so a card
            # that never finds a title still fails the run after two days
            fresh = past.get("fresh", today)
            history[cid] = {**past, "fresh": fresh}
            stale = today - fresh
            problems.append(f"{cid}: used the fallback picture ({stale} days since a real pick)")
            serious |= stale >= 2
        else:
            problems.append(f"{cid}: no picture at all")
            serious = True

    # every card's focus title, from today's pick: the card's name (or service logo) and the
    # film it shows, so a kept card and a service (whose logo is redrawn each run) keep
    # theirs. Drawn the same from the same pick, so an unchanged one keeps its bytes.
    (out / "logo").mkdir(parents=True, exist_ok=True)
    for card in cards:
        if card.get("logo") and card.get("tile") and (out / "art" / f"{card['id']}.jpg").is_file():
            # a service's tile never changes, even on a day its lists can't be read
            (out / "art" / f"{card['id']}.jpg").write_bytes(
                tile_jpeg(service_tile(card["logo"], card["tile"]))
            )
        pick = picks.get(card["id"]) or {}
        named = pick.get("kind") != "fallback" and bool(pick.get("title"))
        label = (film_name(pick.get("title")), str(pick.get("year", ""))) if named else None
        logo = out / "logo" / f"{card['id']}.png"
        data = title_logo(card["name"], card.get("logo"), label=label)
        if not logo.is_file() or logo.read_bytes() != data:
            logo.write_bytes(data)
    shaped_cards(out, cards)
    if base is None:
        problems.append("no addon link: every card is on its fallback")
        serious = True
    if tmdb_key() and TMDB_CALLS["tried"] >= 3 and not TMDB_CALLS["answered"]:
        # a wrong or expired key fails quietly otherwise, bringing title text back
        problems.append("the TMDB key got no answers: check the TMDB_API_KEY secret")
        serious = True
    if fanart_key() and FANART_CALLS["tried"] >= 3 and not FANART_CALLS["answered"]:
        problems.append("the fanart.tv key got no answers: check the FANART_API_KEY secret")
        serious = True
    for (_kind, catalog_id), titles in lists.items():
        if catalog_id not in FRESH_LISTS or not titles:
            continue
        dates = []
        for m in titles:
            try:
                day = date.fromisoformat(str(m.get("released", ""))[:10]).toordinal()
            except ValueError:
                continue
            if day <= today:  # a title dated ahead would hide a list that stopped growing
                dates.append(day)
        if dates and today - max(dates) > FRESH_LISTS[catalog_id]:
            problems.append(
                f"{catalog_id}: its newest title is {today - max(dates)} days old, so the list"
                " may have stopped updating; swap it in tools/build_genres.py"
            )
            serious = True
    # GitHub emails the owner on each failed run; once a day is enough
    if serious and history.get("_alerted") == today:
        problems.append("already reported today, so this run is not marked failed")
        serious = False
    elif serious:
        history["_alerted"] = today
    history["_day"] = today
    problems += prune(out, cards, history, PRUNE)
    if not late:
        # a card that ran out of time kept its old drawing: the next run redraws it
        history["_design"] = ART_DESIGN
    cache_file.write_text(json.dumps({"day": today, "pages": deep}, ensure_ascii=False) + "\n")
    for cid, pick in picks.items():
        if pick.get("imdb") and pick.get("kind") != "fallback":
            shown[pick["imdb"]] = today
            where[pick["imdb"]] = [cid, today]
            for key in (history.get(cid, {}).get("keys") or [[]])[0]:
                keys_where[key] = [cid, today]
    history["_shown"] = {i: day for i, day in shown.items() if today - day <= HISTORY_DAYS}
    # the answers asked or used this run, dated today; the rest until HOME_DAYS old
    saved_home = {i: [v, day] for i, (v, day) in HOME_BEFORE.items() if today - day <= HOME_DAYS}
    history["_home"] = saved_home | {i: [v, today] for i, v in HOME.items() if v is not None}
    history["_where"] = {i: v for i, v in where.items() if today - v[1] <= HISTORY_DAYS}
    history["_keys_where"] = {k: v for k, v in keys_where.items() if today - v[1] <= HISTORY_DAYS}
    old.write_text(json.dumps(picks, indent=1, ensure_ascii=False) + "\n")
    history_file.write_text(json.dumps(history, indent=1) + "\n")
    return picks, problems, serious


def stamp(out: Path, now: int | None = None) -> bool:
    """Give each picture a modified time that changes only when its bytes do, and say whether
    any picture changed.

    GitHub Pages builds each file's ETag from its modified time and size. The run restores
    yesterday's files from git (which stamps them all with the commit time), so without this
    every picture would look new after every run, and the TV and phone apps would reload all of
    them every hour.
    """
    now = int(time.time()) if now is None else now
    file = out / "stamps.json"
    stamps = json.loads(file.read_text()) if file.is_file() else {}
    fresh, changed = {}, False
    for path in sorted(
        p for d in ("art", "hero", "logo", "top10") for p in (out / d).rglob("*") if p.is_file()
    ):
        name = path.relative_to(out).as_posix()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        old = stamps.get(name)
        if old and old[0] == digest:
            mtime = old[1]
        else:
            mtime, changed = now, True
        os.utime(path, (mtime, mtime))
        fresh[name] = [digest, mtime]
    changed |= set(fresh) != set(stamps)
    file.write_text(json.dumps(fresh, indent=0) + "\n")
    return changed


def addon_base() -> str | None:
    link = os.environ.get("STUMPY_METADATA_URL", "").strip()
    if not link.startswith("https://") or not link.endswith("/manifest.json"):
        return None
    return link.removesuffix("/manifest.json")


def crashed(out: Path, error: Exception) -> int:
    """A crash keeps yesterday's pictures (drawn in a copy, so out/ is untouched) and fails the run
    at most once a day, like any other problem, so an hourly schedule can't flood the owner's
    email. Only the error's type is printed: its message could hold a link with keys."""
    today = (datetime.now(UTC) - timedelta(hours=DAY_STARTS_UTC)).date().toordinal()
    history_file = out / "history.json"
    history = json.loads(history_file.read_text()) if history_file.is_file() else {}
    print(f"note: the card job crashed ({type(error).__name__}); yesterday's pictures stay")
    # where it crashed (file, line and code only, never the message)
    print("".join(traceback.format_tb(error.__traceback__)[-4:]))
    if history.get("_alerted") == today:
        print("note: already reported today, so this run is not marked failed")
        return 0
    history["_alerted"] = today
    history_file.write_text(json.dumps(history, indent=1) + "\n")
    return 1


def main() -> int:
    config = json.loads(Path(sys.argv[1]).read_text())
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    base = addon_base()
    if not base:
        print("STUMPY_METADATA_URL is missing or not an addon link; using fallbacks")
    if not tmdb_key():
        print("no TMDB_API_KEY: backdrops may carry title text and picks may be obscure")
    cards = config["cards"]
    history_file = out / "history.json"
    day_before = (
        json.loads(history_file.read_text()).get("_day") if history_file.is_file() else None
    )
    # drawn in a copy and swapped in only when the whole run is through, so a crash part way
    # can't publish some cards' new films while the history still holds the old ones
    staging = out.with_name(out.name + ".staging")
    shutil.rmtree(staging, ignore_errors=True)
    shutil.copytree(out, staging)  # with the files' times, which stamp() compares
    try:
        picks, problems, serious = run(
            cards,
            staging,
            base,
            skip=config.get("skip"),
            top10_skip=config.get("top10_skip"),
            art_skip=config.get("art_skip"),
            top10=config.get("top10"),
            site=config.get("site", ""),
        )
    except Exception as error:  # noqa: BLE001 - any crash: keep yesterday's pictures, alert once
        shutil.rmtree(staging, ignore_errors=True)
        return crashed(out, error)
    old = out.with_name(out.name + ".old")
    shutil.rmtree(old, ignore_errors=True)
    out.rename(old)
    staging.rename(out)
    shutil.rmtree(old, ignore_errors=True)
    changed = stamp(out)
    new_day = json.loads(history_file.read_text()).get("_day") != day_before
    # tell the workflow whether to publish: when a picture changed, and once a day regardless
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a") as file:
            file.write(f"publish={'true' if changed or new_day else 'false'}\n")
    for card in cards:
        pick = picks.get(card["id"], {})
        print(f"{card['id']}: {pick.get('title') or pick.get('imdb', 'nothing')}")
    for problem in problems:
        print(f"note: {problem}")
    # fail the job so the owner gets GitHub's email (once a day); the pictures are written anyway
    return 1 if serious else 0


if __name__ == "__main__":
    sys.exit(main())

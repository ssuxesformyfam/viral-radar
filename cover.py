#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
커버 차트 : "오늘 커버를 올리면 검색·알고리즘에 걸릴 곡" 고르기

레이더(scan.py)와 뭐가 다른가
-----------------------------
레이더는 "원곡이 막 퍼지기 시작했나"를 본다 (가사 영상 채널 뭉침).
그런데 형이 커버를 올릴 날 알아야 하는 건 그게 아니라

    "지금 이 곡 커버를 올리면, 구독자 적은 채널도 조회수를 받나?"

이다. 원곡이 아무리 떠도 커버 수요가 없으면(랩, 밈 사운드) 소용없고,
반대로 원곡은 잔잔해도 커버가 계속 터지는 곡이 있다.

그래서 이 차트는 곡마다 최근 2주 커버 영상을 직접 뒤져서
**작은 채널(구독 1만 미만) 커버가 실제로 조회수를 받는 비율(= 터짐률)**
을 잰다. 큰 채널 커버가 잘 되는 건 그 채널 덕이라 형한테 의미가 없고,
작은 채널 커버가 터진다는 건 검색이나 쇼츠 피드가 그 곡 커버를
밀어주고 있다는 뜻이다.

후보 곡은 네 군데서 온다
  1) 레이더 상위 곡 (원곡이 막 뜨는 중 — 커버가 아직 적으면 '선점')
  2) 어제 커버 차트 상위 곡 (추세를 이어서 보기 위해)
  3) Shazam 한국 상위 곡 (대중 수요가 이미 있는 곡)
  4) 지난 7일간 조회수 붙은 커버 영상에서 뽑은 곡

할당량 (검색 1회 = 100유닛, 하루 10,000)
  발굴 검색 4회 + 곡별 확인 16회 = 2,000유닛 남짓.
  레이더가 약 5,700유닛을 쓰니 합쳐서 약 7,800.
"""

import os
import re
import html
import json
import math
from datetime import datetime, timedelta, timezone
from statistics import median
from urllib.parse import quote_plus

# ---------------------------------------------------------------- 설정

# 커버 확인할 기간 (일). 이보다 오래된 커버는 '지금' 수요가 아니다.
COVER_DAYS = 14

# 발굴 검색: 최근 이 일수 안에 올라온 커버 중 조회수 붙은 것
DISCOVERY_DAYS = 7
DISCOVERY_QUERIES = [
    "커버",
    "노래 커버",
    "cover",
    "남자 커버",      # 형이 남자 보컬이라 남자 커버 시장을 따로 한 번 더 본다
]

# 곡별로 커버를 깊게 확인할 곡 수. 1곡 = 검색 1회 = 100유닛.
# 올리면 정확해지지만 할당량이 바로 줄어든다. 16이 안전선.
CHECK_N = 16

# 후보 칸 배분 (합이 CHECK_N 을 넘어도 된다 — 앞에서부터 채우고 잘린다)
SLOTS_RADAR = 4        # 레이더 상위 곡
SLOTS_YESTERDAY = 4    # 지난번 커버 차트 상위 곡 (추세를 이어 보기 위해)
SLOTS_SHAZAM = 3       # Shazam 한국 상위 곡

# '작은 채널' 기준 구독자 수. 형 채널 규모에 맞춰 조절.
SMALL_SUBS = 10_000

# 작은 채널 커버가 '터졌다'의 기준:
# 조회수가 1,000회 이상이면서 그 채널 구독자 수보다 많을 것.
# 구독자보다 많이 봤다 = 구독자 밖(검색·추천)에서 사람이 들어왔다.
HIT_MIN_VIEWS = 1_000

# 올라온 지 이보다 짧은 커버는 아직 판정하지 않는다 (조회수 쌓일 시간)
MIN_AGE_DAYS = 1.0

# 터짐률을 계산하려면 작은 채널 커버가 최소 이만큼 있어야 한다
MIN_SAMPLE = 3

# 최근 7일 새 커버가 이 이상이면 '포화' 후보
SATURATED_7D = 30

# '🔥 지금 올려' 판정 조건
GO_MIN_SAMPLE = 5       # 작은 채널 커버가 최소 이만큼은 있어야 확신한다
GO_MIN_LOWER = 0.30     # 터짐률 하한(표본 적으면 깎인 값)이 이 이상
GO_MIN_DEMAND = 150     # 작은 채널 커버 하루 조회 중앙값이 이 이상
OK_MIN_RATE = 0.15      # '👀 해볼 만' 최소 터짐률

# 레이더 곡이 '🌱 선점'으로 뜨는 최대 일차 (이보다 오래된 곡은 선점이 아니다)
EARLY_MAX_DAYS = 14

# "short" = 4분 미만(쇼츠 포함)만 본다. 형이 숏폼이라 기본값.
# 롱폼 커버까지 보려면 "any".
FORMAT = "short"

CHART_N = 10      # 리포트 본 표에 실을 곡 수
MAIL_N = 5        # 메일에 실을 곡 수

STATE_PATH = "state/cover.json"
REPORT_DIR = "reports/cover"

YT_SEARCH = "https://www.youtube.com/results?search_query="
YT_THIS_WEEK = "&sp=EgIIAw%3D%3D"   # 업로드 날짜: 이번 주


# ---------------------------------------------------------------- 아티스트 씨앗 목록
#
# 커버 제목은 "아티스트 - 곡명" / "곡명 - 아티스트" 순서가 제멋대로다.
# 어느 쪽이 아티스트인지 알아야 곡을 제대로 묶는다.
# 레이더 기록 + Shazam에서 나온 이름에 더해, 커버가 자주 올라오는
# 이름들을 미리 넣어둔다. 빠진 이름은 여기 추가하면 된다.
SEED_ARTISTS = """
아이유 IU 성시경 데이식스 DAY6 잔나비 10cm 십센치 폴킴 윤하 이무진 김광석 박효신 나얼
임재범 이승철 이소라 김범수 김연우 정승환 백예린 볼빨간사춘기 악뮤 AKMU 악동뮤지션 멜로망스
경서 너드커넥션 한로로 실리카겔 검정치마 혁오 새소년 엔플라잉 하현상 황가람 우즈 WOODZ
비투비 BTOB 임영웅 이찬원 영탁 송가인 태연 TAEYEON 백현 도경수 뉴진스 NewJeans 아이브 IVE
르세라핌 에스파 aespa 블랙핑크 BLACKPINK 제니 JENNIE 로제 ROSÉ 리사 LISA 지수 방탄소년단 BTS
정국 지민 세븐틴 SEVENTEEN 투모로우바이투게더 TXT 엔하이픈 ENHYPEN 스트레이키즈 라이즈 RIIZE
보이넥스트도어 투어스 TWS 플레이브 PLAVE 아일릿 ILLIT 베이비몬스터 트와이스 TWICE 레드벨벳
마마무 화사 빅뱅 BIGBANG 지드래곤 태양 장범준 버스커버스커 김필 최유리 정준일 어반자카파
다비치 거미 에일리 소향 효린 헤이즈 Heize 크러쉬 Crush 자이언티 지코 ZICO 이하이 로이킴
정은지 케이윌 허각 박재정 노을 먼데이키즈 엠씨더맥스 버즈 윤도현 국카스텐 하동균 김나영
QWER 프로미스나인 우디 순순희 비비 BIBI 이영지 기리보이 빈지노 식케이 양홍원 릴러말즈
pH-1 한요한 김승민 원슈타인 조째즈 이석훈 SG워너비 성진환 권진아 이진아 적재 정동원
김동률 이적 015B 유재하 신승훈 조성모 김건모 이문세 변진섭 윤종신 김현식 이은미 박정현
Ed Sheeran Bruno Mars Taylor Swift Justin Bieber Ariana Grande Billie Eilish Olivia Rodrigo
Charlie Puth Lauv Mariah Carey Sabrina Carpenter Lady Gaga Coldplay keshi YOASOBI 요아소비
아이묭 aimyon 요네즈켄시 米津玄師 Vaundy 유우리 優里 백넘버 Ado 아도 히게단
"""

# 여러 단어짜리 이름 (공백 포함) — 위 목록은 공백으로 쪼개지므로 따로 둔다
SEED_ARTISTS_MULTI = [
    "Ed Sheeran", "Bruno Mars", "Taylor Swift", "Justin Bieber", "Ariana Grande",
    "Billie Eilish", "Olivia Rodrigo", "Charlie Puth", "Mariah Carey",
    "Sabrina Carpenter", "Lady Gaga", "Stray Kids", "LE SSERAFIM", "back number",
    "Official髭男dism", "King Gnu", "Red Velvet", "Zion.T", "D.O.",
]


# ---------------------------------------------------------------- 커버 제목 해석

EMOJI_RE = re.compile(
    "[\U0001F000-\U0001FAFF\u2600-\u27BF\u2B00-\u2BFF\uFE0F\u200D\u20E3"
    "\u2190-\u21FF\u2300-\u23FF\u25A0-\u25FF]"
)
# 짝이 맞는 유니코드 따옴표/괄호형 인용
UQUOTE_RE = re.compile(r"[‘“「『《〈]\s*([^‘’“”「」『』《》〈〉]{1,40}?)\s*[’”」』》〉]")
# ASCII 따옴표는 영어 아포스트로피(Don't)와 헷갈리지 않게 앞뒤 경계를 본다
AQUOTE_RE = re.compile(
    r"(?<![0-9A-Za-z가-힣])['\"]([^'\"]{1,40}?)['\"](?![0-9A-Za-z가-힣])"
)
BRACKET_RE = re.compile(r"[\[\(\{【（]([^\]\)\}】）]*)[\]\)\}】）]")
ORIGINAL_RE = re.compile(
    r"원곡\s*[:：\-]?\s*([A-Za-z][A-Za-z.\-]*(?:\s[A-Za-z][A-Za-z.\-]*)?|[^\s\)\]\|/,]+)"
)
SEP_RE = re.compile(r"\s+[-–—|/·:]+\s+|\s*[|·ㅣ│｜┃]\s*|\s+[-–—]\s*|\s*[-–—]\s+")
# 붙어 쓴 커버 표시를 떼어내기 위한 것: "밤편지커버" → "밤편지 커버"
GLUE_RE = re.compile(r"(?i)(커버|cover|불러|부르|부른|불렀)")

# 이 단어(토큰)는 곡 이름이 아니라 커버 영상의 장식이다
TOKEN_DROP = re.compile(
    r"(?i)^("
    r"#\S*|@\S*|"
    r"covers?|covered|커버\S*|"
    r"(남|여|남자|여자)(키|키로|버전|가|로|보컬|커버|가수|ver\.?)?|"
    r"원키|키[+-]?\d*|[+-]?\d+키|키업|키다운|낮은키|높은키|"
    r"불러\S*|부르\S*|부른|불렀\S*|부름|노래\S*|"
    r"라이브|live|full|풀버전|버전|ver\.?|version|"
    r"shorts?|쇼츠|숏츠|"
    r"어쿠스틱|acoustic|피아노|piano|기타|guitar|통기타|우쿨렐레|ukulele|"
    r"녹음|홈레코딩|레코딩|recording|일반인|직장인|학생|고딩|고등학생|대학생|중학생|"
    r"보컬|vocal|원곡\S*|가사|lyrics?|듣기|추천|감성|짧게|1절|2절|하이라이트|후렴|고음|"
    r"노래방|코노|코인노래방|mr|ar|"
    r"ft\.?|feat\.?|"
    r"[ㄱ-ㅎㅏ-ㅣ]+|"
    r"버스킹|busking|연습|도전|"
    r"[\W_]+"
    r")$"
)
VERB_RE = re.compile(r"^(불러|부르|부른|불렀|부름)")

# 커버가 아닌 것 / 형 커버랑 다른 시장인 것
NOT_VOCAL_COVER = re.compile(
    r"(?i)(리액션|reaction|챌린지|challenge|안무|커버\s*댄스|cover\s*dance|dance\s*cover|"
    r"댄스|dance|피아노\s*커버|piano\s*cover|드럼|drum|베이스\s*커버|bass\s*cover|"
    r"바이올린|violin|첼로|cello|칼림바|kalimba|오카리나|해금|가야금|색소폰|saxophone|"
    r"(?<![a-z])ai(?![a-z])|ai커버|인공지능|"
    r"(?<![a-z])mr(?![a-z])|inst(rumental)?|반주|karaoke|tj노래방|금영|"
    r"플레이리스트|playlist|메들리|모음|1시간|1 hour|연속\s*재생|강의|레슨|lesson|"
    r"발성|튜토리얼|tutorial|코드\s*악보|악보|tab)"
)
COVER_MARK = re.compile(
    r"(?i)(커버|(?<![a-z])cover|불러|부르|부른|불렀|(?<![a-z])sing|"
    r"남자\s*키|여자\s*키|원키|홈레코딩)"
)


def _n(s):
    s = (s or "").lower()
    return re.sub(r"[^0-9a-z가-힣ぁ-んァ-ン一-龥]", "", s)


def info(s):
    """정보량: 한글/한자/가나 1자 = 2, 영문·숫자 1자 = 1. 너무 짧은 제목 오탐 방지용."""
    n = _n(s)
    return sum(1 if c.isascii() else 2 for c in n)


def _clean_piece(s):
    s = GLUE_RE.sub(r" \1", s)
    s = re.sub(r"(?i)(cover(ed)?|커버|vocal|sung|노래)\s*(by|[:：])\s*.*$", " ", s)
    s = re.sub(r"(?i)^\s*by\s+.*$", " ", s)
    toks = s.split()
    kept = []
    for tok in toks:
        core = tok.strip(".,!?~:;'\"`’”“‘")
        if not core or TOKEN_DROP.match(core):
            # "밤편지를 불러봤어요" → 앞 토큰의 목적격 조사 떼기
            if VERB_RE.match(core or "") and kept and len(kept[-1]) > 2 \
                    and kept[-1][-1] in "을를":
                kept[-1] = kept[-1][:-1]
            continue
        kept.append(core)
    out = " ".join(kept).strip(" -–—|/·:,.ㅣ")
    return out


def parse_cover_title(raw):
    """parse_full 의 간단판: (조각 목록, 원곡 아티스트 힌트)"""
    p = parse_full(raw)
    return [x for x, _ in p["pieces"]], p["hint"]


def parse_full(raw):
    """
    커버 영상 제목 → {"pieces": [(조각, 출처)], "full": 정규화 전문, "hint", "tags"}

    조각 순서: 따옴표 안 → 본문 조각들 → 괄호 안.
    따옴표 안 글자는 거의 항상 곡 이름이라 맨 앞에 둔다.
    출처는 'q'(따옴표) / 'm'(본문) / 'b'(괄호).
    """
    t = html.unescape(raw or "")
    t = EMOJI_RE.sub(" ", t)
    tags = [x for x in re.findall(r"#([^\s#]+)", t)]

    hint = ""
    m = ORIGINAL_RE.search(t)
    if m:
        hint = _clean_piece(m.group(1))
        t = t[:m.start()] + " " + t[m.end():]

    quoted = [q.strip() for q in UQUOTE_RE.findall(t)]
    quoted += [q.strip() for q in AQUOTE_RE.findall(t)]
    t = UQUOTE_RE.sub(lambda mm: " | " + mm.group(1) + " | ", t)
    t = AQUOTE_RE.sub(lambda mm: " | " + mm.group(1) + " | ", t)

    brackets = [b.strip() for b in BRACKET_RE.findall(t)]
    t = BRACKET_RE.sub(" | ", t)

    main = [p for p in SEP_RE.split(t) if p and p.strip()]

    pieces, seen, alltext = [], set(), []
    srcs = [(x, "q") for x in quoted] + [(x, "m") for x in main] + [(x, "b") for x in brackets]
    for p, src in srcs:
        c = _clean_piece(p)
        k = _n(c)
        if len(k) < 2:
            continue
        alltext.append(c)
        if k in seen:
            continue
        # 문장처럼 긴 조각은 곡 이름 후보에서는 뺀다 (전문 일치에는 쓴다)
        if len(c) > 40 or len(c.split()) > 7:
            continue
        seen.add(k)
        pieces.append((c, src))
    return {"pieces": pieces, "full": _n(" ".join(alltext)), "hint": hint, "tags": tags}


def is_vocal_cover(title):
    t = html.unescape(title or "")
    return bool(COVER_MARK.search(t)) and not NOT_VOCAL_COVER.search(t)


# ---------------------------------------------------------------- 아는 곡 사전

class Known:
    """레이더 기록 + Shazam + 씨앗 목록으로 만든 '아는 곡/아티스트' 사전."""

    def __init__(self):
        self.titles = {}      # _n(title) → (artist, title)
        self.long = []        # 부분 일치용 (정보량 충분한 제목만)
        self.artists = set()  # _n(artist)

    def add_artist(self, a):
        k = _n(a)
        if len(k) >= 2:
            self.artists.add(k)

    def add_song(self, artist, title):
        kt = _n(title)
        if len(kt) < 2:
            return
        # 같은 제목이 이미 있으면 아티스트가 있는 쪽을 남긴다
        if kt not in self.titles or (artist and not self.titles[kt][0]):
            self.titles[kt] = (artist or "", title)
        if artist:
            self.add_artist(artist)

    def finalize(self):
        # 아티스트 이름과 똑같은 '제목'은 부분 일치에 쓰지 않는다
        # (안 그러면 '아이유' 들어간 커버가 전부 한 곡으로 묶인다)
        self.long = sorted(
            [(k, v) for k, v in self.titles.items()
             if info(v[1]) >= 6 and k not in self.artists],
            key=lambda kv: -len(kv[0]),
        )


def build_known(R, prev_radar, radar_results, shazam_pairs):
    K = Known()
    for a in SEED_ARTISTS.split():
        K.add_artist(a)
    for a in SEED_ARTISTS_MULTI:
        K.add_artist(a)
    for v in (prev_radar or {}).values():
        K.add_song(v.get("artist", ""), v.get("title", ""))
    for r in radar_results or []:
        K.add_song(r.get("artist", ""), r.get("title", ""))
    for a, t in shazam_pairs or []:
        K.add_song(a, t)
    return K


def identify(raw, K):
    """
    커버 제목 하나 → 곡 dict 또는 None.
    {"artist", "title", "certain"}  certain=False 면 아티스트/곡명 순서를 모름.
    """
    P = parse_full(raw)
    pieces = [x for x, _ in P["pieces"]]
    src = {x: s for x, s in P["pieces"]}
    hint = P["hint"]
    if not hint:
        # 해시태그에 아는 아티스트가 있으면 힌트로 쓴다 (#성시경)
        hint = next((t for t in P["tags"] if _n(t) in K.artists), "")
    if not pieces and not P["full"]:
        return None

    # 1) 조각이 아는 제목과 정확히 같다
    for p in pieces:
        hit = K.titles.get(_n(p))
        if hit and _n(p) not in K.artists:
            a = hit[0] or hint or next((q for q in pieces if _n(q) in K.artists), "")
            return {"artist": a, "title": hit[1], "certain": True}

    # 2) 아는 제목이 제목 전체 안에 들어 있다 (정보량 충분한 것만)
    full = P["full"]
    for kt, (a, t) in K.long:
        if kt in full:
            return {"artist": a or hint, "title": t, "certain": True}

    # 3) 모르는 곡 — 아티스트로 알려진 조각을 빼고 남은 게 곡명
    arts = [p for p in pieces if _n(p) in K.artists]
    rest = [p for p in pieces if _n(p) not in K.artists and _n(p) != _n(hint)]
    if not rest:
        return None
    if arts or hint:
        return {"artist": arts[0] if arts else hint, "title": rest[0], "certain": True}
    if len(rest) == 1:
        return {"artist": "", "title": rest[0], "certain": True, "lone": True}

    # 둘 다 모름 — 순서 불확실. 확인 단계에서 두 조각이 다 있어야 인정한다.
    a, b = rest[0], rest[1]
    # 따옴표 안이 곡명, 괄호 안이 아티스트일 확률이 높다.
    # 그 외엔 띄어쓰기 있는 쪽이 곡명 (아티스트 이름은 대개 한 덩어리).
    def title_score(x):
        return (2 if src.get(x) == "q" else 0) - (2 if src.get(x) == "b" else 0) \
            + (1 if " " in x.strip() else 0)
    if title_score(b) > title_score(a):
        a, b = b, a
    return {"artist": b, "title": a, "certain": False}


def song_key(artist, title, certain=True):
    if not certain:
        return "?" + "|".join(sorted([_n(artist), _n(title)]))
    nt = _n(title)
    if info(title) >= 6:
        return nt
    return f"{_n(artist)}|{nt}"


def matches_song(video_title, song):
    """확인 단계: 검색 결과 영상이 정말 이 곡의 커버인가."""
    if not is_vocal_cover(video_title):
        return False
    P = parse_full(video_title)
    pieces = [x for x, _ in P["pieces"]]
    full = P["full"] or _n(video_title)
    nt, na = _n(song["title"]), _n(song.get("artist", ""))
    if not nt or nt not in full:
        return False
    if not song.get("certain", True):
        return bool(na) and na in full
    if info(song["title"]) >= 6:
        return True
    if na and na in full:
        return True
    return any(_n(p) == nt for p in pieces)


# ---------------------------------------------------------------- 수집 도우미

def _iso(dt):
    return dt.strftime("%Y-%m-%dT%H:%M:%SZ")


def _search(R, key, q, after, order, n=50):
    params = dict(part="snippet", q=q, type="video", order=order,
                  regionCode="KR", relevanceLanguage="ko",
                  publishedAfter=after, maxResults=n)
    if FORMAT in ("short", "medium", "long"):
        params["videoDuration"] = FORMAT
    data = R.yt("search", key, **params)
    out = []
    for it in data.get("items", []):
        vid = (it.get("id") or {}).get("videoId")
        sn = it.get("snippet") or {}
        if not vid:
            continue
        out.append({
            "videoId": vid,
            "title": html.unescape(sn.get("title", "")),
            "channelId": sn.get("channelId", ""),
            "channelTitle": html.unescape(sn.get("channelTitle", "")),
            "publishedAt": sn.get("publishedAt", ""),
        })
    return out


def _views(R, key, vids):
    ids = list({v["videoId"] for v in vids})
    got = {}
    for i in range(0, len(ids), 50):
        data = R.yt("videos", key, part="statistics", id=",".join(ids[i:i + 50]),
                    maxResults=50)
        for it in data.get("items", []):
            st = it.get("statistics") or {}
            got[it["id"]] = int(st.get("viewCount", 0) or 0)
    for v in vids:
        v["views"] = got.get(v["videoId"], 0)


def _subs(R, key, vids, cache):
    need = sorted({v["channelId"] for v in vids if v["channelId"] and v["channelId"] not in cache})
    for i in range(0, len(need), 50):
        data = R.yt("channels", key, part="statistics", id=",".join(need[i:i + 50]),
                    maxResults=50)
        for it in data.get("items", []):
            st = it.get("statistics") or {}
            cache[it["id"]] = (None if st.get("hiddenSubscriberCount")
                               else int(st.get("subscriberCount", 0) or 0))
    for v in vids:
        v["subs"] = cache.get(v["channelId"])


def _age_days(published, now):
    try:
        dt = datetime.strptime(published[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
        return max((now - dt).total_seconds() / 86400.0, 0.05)
    except Exception:
        return None


# ---------------------------------------------------------------- 1) 발굴

def discover(R, key, K, now, diag):
    after = _iso(now - timedelta(days=DISCOVERY_DAYS))
    vids, seen = [], set()
    for q in DISCOVERY_QUERIES:
        got = _search(R, key, q, after, "viewCount")
        diag["queries"][q] = len(got)
        R.log(f"  커버 발굴 '{q}' → {len(got)}건")
        for v in got:
            if v["videoId"] not in seen:
                seen.add(v["videoId"])
                vids.append(v)

    vids = [v for v in vids if is_vocal_cover(v["title"])]
    diag["disc_vocal"] = len(vids)
    if not vids:
        return {}
    _views(R, key, vids)

    # 1차 해석으로 '여러 곡과 짝지어 나오는 조각' = 아티스트를 찾아낸다.
    partners = {}
    for v in vids:
        ps, _ = parse_cover_title(v["title"])
        ns = [_n(p) for p in ps[:3] if _n(p)]
        for a in ns:
            for b in ns:
                if a != b:
                    partners.setdefault(a, set()).add(b)
    for k, ps in partners.items():
        if len(ps) >= 3 and k not in K.titles:
            K.artists.add(k)
    K.finalize()

    clusters = {}
    for v in vids:
        s = identify(v["title"], K)
        diag["samples"].append((v["title"], s))
        if not s:
            diag["unparsed"] += 1
            continue
        k = song_key(s["artist"], s["title"], s["certain"])
        c = clusters.setdefault(k, {"key": k, "votes": {}, "channels": set(),
                                    "views": 0, "certain": s["certain"],
                                    "lone": s.get("lone", False)})
        c["votes"][s["title"]] = c["votes"].get(s["title"], 0) + 1
        if s["artist"]:
            av = c.setdefault("avotes", {})
            av[s["artist"]] = av.get(s["artist"], 0) + 1
        c["channels"].add(v["channelId"])
        c["views"] += v.get("views", 0)

    out = {}
    for k, c in clusters.items():
        title = max(c["votes"].items(), key=lambda kv: kv[1])[0]
        av = c.get("avotes") or {}
        artist = max(av.items(), key=lambda kv: kv[1])[0] if av else ""
        n_ch = len(c["channels"])
        if n_ch < 2 and (c["lone"] or c["views"] < 30_000):
            continue
        out[k] = {
            "key": k, "artist": artist, "title": title, "certain": c["certain"],
            "src": "커버 발굴",
            "rank": n_ch * math.log10(1 + c["views"]),
        }
    return out


# ---------------------------------------------------------------- 2) 후보 모으기

def radar_picks(radar_results):
    """레이더 결과 중 커버 차트에 넘길 곡. 오래 식은 곡은 뺀다."""
    picks = []
    for r in radar_results or []:
        if r.get("stale"):
            continue
        if r.get("passes") or (r.get("views", 0) >= 20_000 and r.get("days", 99) <= 3):
            picks.append(r)
    picks.sort(key=lambda r: r.get("score", 0), reverse=True)
    return picks


def build_pool(radar_results, yesterday, shazam_pairs, discovered):
    pool, order = {}, []

    def put(s):
        if s["key"] in pool or len(order) >= CHECK_N:
            # 이미 있으면 출처만 합친다
            if s["key"] in pool and s["src"] not in pool[s["key"]]["src"]:
                pool[s["key"]]["src"] += " · " + s["src"]
                pool[s["key"]].update({k: v for k, v in s.items()
                                       if k.startswith("radar_") and v is not None})
            return
        pool[s["key"]] = dict(s)
        order.append(s["key"])

    for r in radar_picks(radar_results)[:SLOTS_RADAR]:
        put({"key": song_key(r["artist"], r["title"]), "artist": r["artist"],
             "title": r["title"], "certain": True, "src": "레이더",
             "radar_days": r.get("days"), "radar_video": r.get("best_video"),
             "radar_shazam": r.get("on_shazam", False)})

    for y in (yesterday or [])[:SLOTS_YESTERDAY]:
        put({"key": y["key"], "artist": y["artist"], "title": y["title"],
             "certain": y.get("certain", True), "src": "지난 차트"})

    n_sh = 0
    for a, t in shazam_pairs or []:
        if n_sh >= SLOTS_SHAZAM:
            break
        k = song_key(a, t)
        if k in pool:
            continue
        put({"key": k, "artist": a, "title": t, "certain": True, "src": "Shazam"})
        n_sh += 1

    for d in sorted(discovered.values(), key=lambda d: -d["rank"]):
        put(d)

    return [pool[k] for k in order]


# ---------------------------------------------------------------- 3) 곡별 커버 확인

def check_songs(R, key, pool, now, diag):
    after = _iso(now - timedelta(days=COVER_DAYS))
    per_song = []
    for s in pool:
        if R.API_ERRORS.get("quota"):
            diag["skipped_quota"] += 1
            per_song.append((s, None))
            continue
        q = f"{s['title']} {s['artist']} 커버".strip() if s["artist"] else f"{s['title']} 커버"
        before = R.API_ERRORS.get("quota", 0)
        got = _search(R, key, q, after, "relevance")
        if R.API_ERRORS.get("quota", 0) > before:
            # 이 검색 자체가 거절됐다 — '커버 0개'가 아니라 '모름'이다
            diag["skipped_quota"] += 1
            per_song.append((s, None))
            continue
        covers = [v for v in got if matches_song(v["title"], s)]
        R.log(f"  커버 확인 '{q[:30]}' → 검색 {len(got)} · 커버 {len(covers)}")
        per_song.append((s, covers))

    allv = [v for _, cs in per_song if cs for v in cs]
    if allv:
        _views(R, key, allv)
        _subs(R, key, allv, {})
    return per_song


def measure(s, covers, now):
    if covers is None:
        return None
    # 한 채널이 같은 곡을 여러 번 올렸으면 제일 잘 된 것 하나만
    best_by_ch = {}
    for v in covers:
        v["age"] = _age_days(v["publishedAt"], now)
        if v["age"] is None:
            continue
        b = best_by_ch.get(v["channelId"])
        if b is None or v.get("views", 0) > b.get("views", 0):
            best_by_ch[v["channelId"]] = v
    cs = list(best_by_ch.values())

    n14 = len(cs)
    n7 = sum(1 for v in cs if v["age"] <= 7)
    n3 = sum(1 for v in cs if v["age"] <= 3)

    small = [v for v in cs
             if v.get("subs") is not None and v["subs"] < SMALL_SUBS
             and v["age"] >= MIN_AGE_DAYS]
    hits = [v for v in small if v.get("views", 0) >= max(HIT_MIN_VIEWS, v["subs"])]
    hit_rate = (len(hits) / len(small)) if len(small) >= MIN_SAMPLE else None
    vpd = [v.get("views", 0) / v["age"] for v in small]
    demand = median(vpd) if vpd else 0.0

    ref = max(hits or small or cs, key=lambda v: v.get("views", 0)) if cs else None
    return {
        "n14": n14, "n7": n7, "n3": n3,
        "n_small": len(small), "n_hits": len(hits),
        "hit_rate": hit_rate, "demand": round(demand, 1),
        "ref": None if not ref else {
            "title": ref["title"], "url": f"https://youtu.be/{ref['videoId']}",
            "views": ref.get("views", 0), "subs": ref.get("subs"),
            "channel": ref["channelTitle"],
        },
    }


VERDICTS = {
    "go":    ("🔥", "지금 올려"),
    "ok":    ("👀", "해볼 만"),
    "early": ("🌱", "선점"),
    "full":  ("⚠️", "포화"),
    "weak":  ("💤", "반응 약함"),
    "thin":  ("❔", "표본 부족"),
    "none":  ("⛔", "확인 못 함"),
}


def lower_bound(hits, n, z=1.28):
    """
    터짐률의 '보수적인 값'(윌슨 하한).
    3개 중 2개(67%)와 20개 중 13개(65%)는 같은 67%가 아니다.
    표본이 적을수록 깎아서, 운 좋은 소수 표본이 1위를 먹지 못하게 한다.
    """
    if n == 0:
        return 0.0
    p = hits / n
    zz = z * z
    num = p + zz / (2 * n) - z * math.sqrt(p * (1 - p) / n + zz / (4 * n * n))
    return max(0.0, num / (1 + zz / n))


def judge(s, m, prev):
    if m is None:
        return "none", 0.0
    hr = m["hit_rate"]
    lb = lower_bound(m["n_hits"], m["n_small"])
    m["lower"] = round(lb, 3)
    radar_days = s.get("radar_days")
    fresh_radar = radar_days is not None and radar_days <= EARLY_MAX_DAYS
    if hr is None:
        v = "early" if (fresh_radar and m["n14"] < 5) else "thin"
    elif m["n7"] >= SATURATED_7D and hr < 0.5:
        v = "full"
    elif (m["n_small"] >= GO_MIN_SAMPLE and lb >= GO_MIN_LOWER
          and m["demand"] >= GO_MIN_DEMAND):
        v = "go"
    elif hr >= OK_MIN_RATE:
        v = "ok"
    else:
        v = "weak"

    # 점수: 터짐률 하한 × 수요(로그) × 혼잡 감점 × 추세
    score = lb * math.log10(1 + m["demand"]) / (1 + m["n3"] / 8.0)
    p = (prev or {}).get(s["key"])
    if p and p.get("demand"):
        if m["demand"] > p["demand"] * 1.2:
            score *= 1.2
        elif m["demand"] < p["demand"] * 0.7:
            score *= 0.85
    return v, round(score, 3)


def trend(s, m, prev):
    p = (prev or {}).get(s["key"])
    if not m:
        return ""
    if not p or not p.get("demand"):
        return "NEW"
    if m["demand"] > p["demand"] * 1.2:
        return "↑"
    if m["demand"] < p["demand"] * 0.7:
        return "↓"
    return "→"


# ---------------------------------------------------------------- 상태

def load_state():
    try:
        with open(STATE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_state(rows, prev_state, today):
    os.makedirs(os.path.dirname(STATE_PATH), exist_ok=True)
    songs = dict(prev_state.get("songs") or {})
    for r in rows:
        if r["m"] is None:
            continue
        old = songs.get(r["key"], {})
        songs[r["key"]] = {
            "artist": r["artist"], "title": r["title"], "certain": r["certain"],
            "first_seen": old.get("first_seen", today), "last_seen": today,
            "demand": r["m"]["demand"], "hit_rate": r["m"]["hit_rate"], "n7": r["m"]["n7"],
        }
    cutoff = (datetime.strptime(today, "%Y-%m-%d") - timedelta(days=30)).strftime("%Y-%m-%d")
    songs = {k: v for k, v in songs.items() if v.get("last_seen", "") >= cutoff}
    chart = [{"key": r["key"], "artist": r["artist"], "title": r["title"],
              "certain": r["certain"]}
             for r in rows if r["verdict"] in ("go", "ok")][:SLOTS_YESTERDAY]
    with open(STATE_PATH, "w", encoding="utf-8") as f:
        json.dump({"date": today, "chart": chart, "songs": songs},
                  f, ensure_ascii=False, indent=1)


# ---------------------------------------------------------------- 리포트

WEEKDAY = "월화수목금토일"


def _subs_txt():
    if SMALL_SUBS % 10_000 == 0:
        return f"{SMALL_SUBS // 10_000}만"
    return f"{SMALL_SUBS:,}"


def _label(r):
    if r["artist"]:
        return f"{r['title']} – {r['artist']}"
    return r["title"]


def _pct(x):
    return "—" if x is None else f"{round(x * 100)}%"


def _yt_search(q, week=False):
    return YT_SEARCH + quote_plus(q) + (YT_THIS_WEEK if week else "")


def write_report(R, out, today):
    rows, diag = out["rows"], out["diag"]
    d = datetime.strptime(today, "%Y-%m-%d")
    L = []
    L.append(f"# 커버 차트 — {today} ({WEEKDAY[d.weekday()]})")
    L.append("")
    L.append(f"_작은 채널(구독 {_subs_txt()} 미만)이 올린 최근 {COVER_DAYS}일 커버가 "
             f"실제로 조회수를 받는지로 매긴 순위야. 큰 채널 성적은 안 봐._")
    L.append("")

    if out.get("quota_hit"):
        L.append("> ## ⚠ 오늘 커버 차트는 불완전해")
        L.append(f"> API 하루 할당량이 바닥나서 곡 {diag['skipped_quota']}개를 확인 못 했어. "
                 "한국시간 오후 4~5시쯤 초기화돼.")
        L.append("")

    main = [r for r in rows if r["verdict"] in ("go", "ok")][:CHART_N]
    early = [r for r in rows if r["verdict"] == "early"]
    rest = [r for r in rows if r["verdict"] not in ("go", "ok", "early")]

    if not main:
        L.append("_오늘은 작은 채널 커버가 확실히 터지는 곡이 없어. 아래 선점 후보를 봐._")
        L.append("")
    else:
        L.append("| # | 판정 | 곡 | 터짐률 | 하루 조회 | 7일 커버 | 추세 | 출처 |")
        L.append("|---|------|-----|--------|----------|----------|------|------|")
        for i, r in enumerate(main, 1):
            e, name = VERDICTS[r["verdict"]]
            m = r["m"]
            L.append(f"| {i} | {e} {name} | **{_label(r)}** | "
                     f"{_pct(m['hit_rate'])} ({m['n_hits']}/{m['n_small']}) | "
                     f"{R.fmt_num(int(m['demand']))} | {m['n7']} | {r['trend']} | {r['src']} |")
        L.append("")
        L.append("---")
        L.append("")
        for i, r in enumerate(main, 1):
            e, name = VERDICTS[r["verdict"]]
            m = r["m"]
            L.append(f"### {i}. {e} {_label(r)}")
            L.append("")
            L.append(f"- 작은 채널 커버 **{m['n_small']}개 중 {m['n_hits']}개 터짐** "
                     f"(터짐률 {_pct(m['hit_rate'])})")
            L.append(f"- 작은 채널 커버 하루 조회 중앙값 **{R.fmt_num(int(m['demand']))}회** "
                     f"· 추세 {r['trend']}")
            L.append(f"- 최근 7일 새 커버 {m['n7']}개 (3일 {m['n3']}개) · 2주 전체 {m['n14']}개")
            if r.get("radar_days") is not None:
                late = " · ⚠ Shazam 진입" if r.get("radar_shazam") else ""
                L.append(f"- 레이더 {r['radar_days']}일차{late}")
            ref = m.get("ref")
            if ref:
                subs = "비공개" if ref["subs"] is None else R.fmt_num(ref["subs"])
                L.append(f"- 참고할 커버: [{ref['title']}]({ref['url']}) "
                         f"— {ref['channel']} · 구독 {subs} · 조회 {R.fmt_num(ref['views'])}")
            L.append(f"- [이번 주 커버 둘러보기]({_yt_search(r['title'] + ' 커버', True)})")
            L.append("")

    if early:
        L.append("---")
        L.append("")
        L.append("## 🌱 선점 후보 (원곡 뜨는 중 · 커버 아직 적음)")
        L.append("")
        L.append("_커버가 거의 없어서 터짐률을 못 재. 원곡이 불붙는 중이라 "
                 "먼저 올리면 검색을 독차지할 수 있는 자리야. 부를 만한 곡인지는 형 귀로._")
        L.append("")
        for r in early:
            link = r.get("radar_video") or _yt_search(f"{r['artist']} {r['title']}")
            L.append(f"- **{_label(r)}** · 레이더 {r.get('radar_days', '?')}일차 · "
                     f"2주 커버 {r['m']['n14']}개 · [원곡]({link})")
        L.append("")

    if rest:
        L.append("---")
        L.append("")
        L.append("## 나머지 (오늘은 비추)")
        L.append("")
        for r in rest:
            e, name = VERDICTS[r["verdict"]]
            m = r["m"]
            if m is None:
                L.append(f"- {e} {_label(r)} · {name}")
                continue
            rate = (f"작은 채널 커버 {m['n_small']}개뿐" if m["hit_rate"] is None else
                    f"터짐률 {_pct(m['hit_rate'])} ({m['n_hits']}/{m['n_small']})")
            L.append(f"- {e} {_label(r)} · {name} · {rate} · 7일 커버 {m['n7']}개 · {r['src']}")
        L.append("")

    # 진단
    L.append("---")
    L.append("")
    L.append("## 커버 차트 진단")
    L.append("")
    L.append("| 발굴 검색어 | 수확 |")
    L.append("|------|------|")
    for q, c in diag["queries"].items():
        L.append(f"| `{q}` | {c} |")
    L.append("")
    L.append(f"보컬 커버로 인정 {diag.get('disc_vocal', 0)}건 · 곡 인식 실패 {diag['unparsed']}건 · "
             f"확인한 곡 {len(rows)}개")
    L.append("")
    if diag["samples"]:
        L.append("제목 → 인식 결과 표본 (곡 인식이 틀리면 이걸 보고 고친다):")
        L.append("")
        for raw, s in diag["samples"][:25]:
            if s:
                tag = "" if s["certain"] else " (순서 불확실)"
                got = f"{s['title']} / {s['artist'] or '아티스트 모름'}{tag}"
            else:
                got = "인식 실패"
            L.append(f"- `{raw[:70]}` → {got}")
        L.append("")
    L.append("**읽는 법** — `터짐률`은 작은 채널 커버 중 조회수가 1,000회와 구독자 수를 "
             "둘 다 넘은 비율이야. 구독자보다 많이 봤다는 건 검색·쇼츠 피드에서 사람이 "
             "들어왔다는 뜻. `하루 조회`는 그 작은 채널 커버들의 하루 평균 조회 중앙값. "
             "`7일 커버`가 30개를 넘으면 경쟁이 세서 묻히기 쉬워.")
    L.append("")

    os.makedirs(REPORT_DIR, exist_ok=True)
    path = f"{REPORT_DIR}/{today}.md"
    text = "\n".join(L)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    return path, text


def write_latest(cover_text, radar_path):
    """LATEST.md = 커버 차트(위) + 레이더(아래). 형은 이 파일 하나만 보면 된다."""
    parts = []
    if cover_text:
        parts.append(cover_text)
    if radar_path and os.path.exists(radar_path):
        with open(radar_path, encoding="utf-8") as f:
            parts.append(f.read())
    with open("LATEST.md", "w", encoding="utf-8") as f:
        f.write("\n\n---\n\n".join(parts))


# ---------------------------------------------------------------- 메일

def _card(R, i, r):
    e, name = VERDICTS[r["verdict"]]
    m = r["m"]
    ref = m.get("ref")
    links = [f"<a href='{_yt_search(r['title'] + ' 커버', True)}'>이번 주 커버</a>"]
    if ref:
        links.insert(0, f"<a href='{ref['url']}'>잘 된 커버</a>")
    artist = (f" <span style='font-weight:400;color:#666'>– {html.escape(r['artist'])}</span>"
              if r["artist"] else "")
    trend_txt = {"↑": " · 수요 ↑", "↓": " · 수요 ↓", "NEW": " · 새로 등장"}.get(r["trend"], "")
    return f"""
      <div style="border:1px solid #e6e6e6;border-radius:12px;padding:12px 14px;margin:10px 0">
        <div style="font-size:12px;color:#888">{i}위 · {e} {name}</div>
        <div style="font-size:17px;font-weight:700;margin-top:2px">{html.escape(r['title'])}{artist}</div>
        <div style="font-size:14px;margin-top:6px">
          작은 채널 커버 <b>{m['n_small']}개 중 {m['n_hits']}개</b> 터짐 ·
          하루 조회 <b>{R.fmt_num(int(m['demand']))}회</b>
        </div>
        <div style="font-size:13px;color:#666;margin-top:2px">
          최근 7일 새 커버 {m['n7']}개{trend_txt}
        </div>
        <div style="font-size:13px;margin-top:8px">{' · '.join(links)}</div>
      </div>"""


def send_mail(R, out, radar_results, today, quota_hit):
    import smtplib
    from email.message import EmailMessage

    to = os.environ.get("MAIL_TO", "").strip()
    frm = os.environ.get("MAIL_FROM", "").strip()
    pw = os.environ.get("MAIL_APP_PASSWORD", "").strip()
    if not (to and frm and pw):
        R.log("메일 설정 없음 — 발송 건너뜀")
        return

    rows = out["rows"] if out else []
    main = [r for r in rows if r["verdict"] in ("go", "ok")][:MAIL_N]
    early = [r for r in rows if r["verdict"] == "early"][:3]
    radar_hits = [r for r in (radar_results or []) if r.get("passes")][:3]

    if not main and not early and not radar_hits and not quota_hit:
        R.log("커버 차트·레이더 모두 빈 날 — 메일 보내지 않음")
        return

    d = datetime.strptime(today, "%Y-%m-%d")
    day = f"{d.month}/{d.day}({WEEKDAY[d.weekday()]})"
    if main:
        subject = f"[커버 차트] {day} 1위 {main[0]['title']}"
        if len(main) > 1:
            subject += f" 외 {len(main) - 1}곡"
    elif early:
        subject = f"[커버 차트] {day} 선점 후보 {early[0]['title']}"
    else:
        subject = f"[커버 차트] {day} 오늘은 조용함"
    if quota_hit:
        subject += " · 점검 필요"

    warn = ""
    if quota_hit:
        warn = ("<p style='background:#fdecea;padding:10px;border-radius:8px;font-size:13px'>"
                "<b>API 하루 할당량이 바닥났어.</b> 오늘 결과는 일부만 확인된 거야.</p>")

    cards = "".join(_card(R, i, r) for i, r in enumerate(main, 1)) or (
        "<p style='font-size:14px;color:#666'>오늘은 작은 채널 커버가 확실히 터지는 곡이 없어.</p>")

    early_html = ""
    if early:
        items = "".join(
            f"<li style='margin:4px 0'><b>{html.escape(r['title'])}</b>"
            f"{(' – ' + html.escape(r['artist'])) if r['artist'] else ''}"
            f" · 레이더 {r.get('radar_days', '?')}일차 · 커버 {r['m']['n14']}개"
            f" · <a href='{r.get('radar_video') or _yt_search(r['artist'] + ' ' + r['title'])}'>원곡</a></li>"
            for r in early)
        early_html = (
            "<h3 style='margin:18px 0 4px;font-size:15px'>🌱 선점 후보</h3>"
            "<p style='font-size:12px;color:#888;margin:0 0 4px'>원곡이 뜨는 중인데 커버가 거의 없어. "
            "부를 만하면 먼저 올리는 자리.</p>"
            f"<ul style='padding-left:18px;font-size:14px;margin:0'>{items}</ul>")

    radar_html = ""
    if radar_hits:
        late = " · <span style='color:#c0392b'>늦음</span>"
        items = "".join(
            f"<li style='margin:4px 0'>{html.escape(r['artist'])} – {html.escape(r['title'])}"
            f" · {r['days']}일차 · 진영 {r['channels']}"
            f"{late if r.get('on_shazam') else ''}"
            f" · <a href='{r['best_video']}'>듣기</a></li>"
            for r in radar_hits)
        radar_html = (
            "<h3 style='margin:18px 0 4px;font-size:15px'>📡 바이럴 레이더</h3>"
            f"<ul style='padding-left:18px;font-size:14px;margin:0'>{items}</ul>")

    body = f"""<div style="font-family:-apple-system,'Apple SD Gothic Neo','Malgun Gothic',sans-serif;
                            max-width:520px;color:#222;line-height:1.45">
      <h2 style="margin:0 0 2px;font-size:20px">커버 차트 · {day}</h2>
      <p style="margin:0 0 8px;font-size:12px;color:#888">
        작은 채널(구독 {_subs_txt()} 미만) 커버가 실제로 터지는 곡 순서</p>
      {warn}
      {cards}
      {early_html}
      {radar_html}
      <p style="font-size:12px;color:#999;margin-top:18px">
        <b>터짐</b> = 조회수가 1,000회와 그 채널 구독자 수를 둘 다 넘은 커버.
        구독자보다 많이 봤다는 건 검색·쇼츠 피드가 밀어줬다는 뜻이야.
        전체 표는 저장소 LATEST.md 에 있어.</p>
    </div>"""

    msg = EmailMessage()
    msg["Subject"] = subject
    msg["From"] = frm
    msg["To"] = to
    msg.set_content("HTML 메일이야. 텍스트만 보이면 저장소 LATEST.md 를 봐줘.")
    msg.add_alternative(body, subtype="html")

    host, _, port = os.environ.get("MAIL_SMTP", "smtp.gmail.com:587").partition(":")
    try:
        with smtplib.SMTP(host, int(port or 587), timeout=30) as s:
            s.starttls()
            s.login(frm, pw)
            s.send_message(msg)
        R.log(f"메일 발송 완료 → {to} (커버 {len(main)}곡 · 선점 {len(early)} · 레이더 {len(radar_hits)})")
    except Exception as e:
        R.log(f"! 메일 발송 실패: {e}")


# ---------------------------------------------------------------- 실행

def run(R, key, today, radar_results, prev_radar, shazam_pairs):
    """
    R = scan.py 모듈 자체 (yt, log, fmt_num, API_ERRORS 를 같이 쓰기 위해).
    반환: {"rows", "diag", "path", "text", "quota_hit"}
    """
    now = datetime.now(timezone.utc)
    diag = {"queries": {}, "samples": [], "unparsed": 0, "skipped_quota": 0}
    state = load_state()
    prev = state.get("songs") or {}
    yesterday = state.get("chart") or []

    K = build_known(R, prev_radar, radar_results, shazam_pairs)
    for v in prev.values():
        K.add_song(v.get("artist", ""), v.get("title", ""))

    R.log("  커버 발굴")
    discovered = discover(R, key, K, now, diag)
    R.log(f"   → 발굴 곡 {len(discovered)}개")

    pool = build_pool(radar_results, yesterday, shazam_pairs, discovered)
    R.log(f"  곡별 확인 {len(pool)}곡")
    checked = check_songs(R, key, pool, now, diag)

    rows = []
    for s, covers in checked:
        m = measure(s, covers, now)
        v, score = judge(s, m, prev)
        rows.append({**s, "m": m, "verdict": v, "score": score, "trend": trend(s, m, prev)})

    rank = {"go": 0, "ok": 1, "early": 2, "thin": 3, "weak": 4, "full": 5, "none": 6}
    rows.sort(key=lambda r: (rank[r["verdict"]], -r["score"]))

    out = {"rows": rows, "diag": diag, "quota_hit": bool(R.API_ERRORS.get("quota"))}
    out["path"], out["text"] = write_report(R, out, today)
    save_state(rows, state, today)
    return out

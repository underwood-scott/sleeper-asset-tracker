#!/usr/bin/env python3
"""
sleeper_trace.py - trace asset history in a Sleeper (dynasty) league.

Walks the league back through every prior season (previous_league_id), pulls
every transaction and draft, and lets you trace:

  * a player:  every trade / waiver / FA move they were part of, plus the
               draft pick they came from (if they were drafted in-league)
  * a pick:    every trade it moved in, who it became, and then that
               player's history

Usage
  python sleeper_trace.py LEAGUE_ID --player "Bijan Robinson"
  python sleeper_trace.py LEAGUE_ID --pick 2025 1 3        # season round original_roster_id
  python sleeper_trace.py LEAGUE_ID --pick 2025 1 scottu   # ...or original owner's name
  python sleeper_trace.py LEAGUE_ID --trades               # every trade, oldest first
  python sleeper_trace.py LEAGUE_ID --teams                # roster_id -> owner per season
  python sleeper_trace.py LEAGUE_ID --dump assets.csv      # flat CSV of every asset movement

Responses are cached in ./.sleeper_cache. Use --refresh to re-pull the
current season (older seasons never change, so they stay cached).
Standard library only; Python 3.8+.
"""
import argparse
import csv
import json
import os
import sys
import time
import urllib.request
from collections import defaultdict
from datetime import datetime

API = "https://api.sleeper.app/v1"
CACHE_DIR = ".sleeper_cache"
MAX_WEEK = 18  # weeks 0..18 cover offseason + regular season + playoffs


# --------------------------------------------------------------------------- #
# HTTP + cache
# --------------------------------------------------------------------------- #
def _cache_path(path):
    return os.path.join(CACHE_DIR, path.strip("/").replace("/", "__") + ".json")


def get(path, use_cache=True, max_age=None):
    """GET {API}{path}, cached on disk. max_age in seconds (None = forever)."""
    os.makedirs(CACHE_DIR, exist_ok=True)
    cp = _cache_path(path)
    if use_cache and os.path.exists(cp):
        if max_age is None or time.time() - os.path.getmtime(cp) < max_age:
            with open(cp) as f:
                return json.load(f)
    req = urllib.request.Request(API + path, headers={"User-Agent": "sleeper-trace/1.0"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                data = json.loads(r.read().decode() or "null")
            break
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 3:
                time.sleep(2 ** attempt * 5)
                continue
            if e.code == 404:
                data = None
                break
            raise
    time.sleep(0.07)  # stay far below the 1000 calls/min limit
    with open(cp, "w") as f:
        json.dump(data, f)
    return data


# --------------------------------------------------------------------------- #
# Crawl
# --------------------------------------------------------------------------- #
def crawl(league_id, refresh=False):
    """Return a list of season dicts, oldest first."""
    seasons = []
    lid = str(league_id)
    first = True
    while lid and lid != "0":
        # Only the newest season can still change.
        fresh = not (refresh and first)
        league = get(f"/league/{lid}", use_cache=fresh)
        if not league:
            break
        users = get(f"/league/{lid}/users", use_cache=fresh) or []
        rosters = get(f"/league/{lid}/rosters", use_cache=fresh) or []
        txns = []
        for wk in range(0, MAX_WEEK + 1):
            txns += get(f"/league/{lid}/transactions/{wk}", use_cache=fresh) or []
        drafts = []
        for d in get(f"/league/{lid}/drafts", use_cache=fresh) or []:
            full = get(f"/draft/{d['draft_id']}", use_cache=fresh) or d
            full["picks"] = get(f"/draft/{d['draft_id']}/picks", use_cache=fresh) or []
            drafts.append(full)
        traded = get(f"/league/{lid}/traded_picks", use_cache=fresh) or []
        seasons.append(dict(league=league, users=users, rosters=rosters,
                            txns=txns, drafts=drafts, traded_picks=traded))
        lid = league.get("previous_league_id")
        first = False
    seasons.reverse()
    return seasons


def load_players(refresh=False):
    # ~5MB; Sleeper asks you to fetch it at most once a day.
    return get("/players/nfl", use_cache=not refresh, max_age=86400) or {}


# --------------------------------------------------------------------------- #
# Index
# --------------------------------------------------------------------------- #
ORD = {1: "1st", 2: "2nd", 3: "3rd"}
WIDTH = 96


def ordinal(n):
    return ORD.get(n, f"{n}th")


def ms_date(ms):
    return datetime.fromtimestamp(ms / 1000).strftime("%Y-%m-%d") if ms else "????-??-??"


def _asset_sort(label):
    # players first (as given), then picks by season/round, then FAAB
    if label.startswith("$"):
        return (2, "", 0)
    if label[:4].isdigit():
        rnd = int("".join(c for c in label[5:7] if c.isdigit()) or 0)
        return (1, label[:4], rnd)
    return (0, "", 0)


def wrap_list(label, items, indent):
    """'label: a' then one item per line, aligned under the first."""
    if not items:
        return []
    items = sorted(items, key=_asset_sort)
    head = f"{indent}{label} "
    return [head + items[0]] + [" " * len(head) + it for it in items[1:]]


class League:
    def __init__(self, seasons, players):
        self.seasons = seasons
        self.players = players
        self.n_teams = int(seasons[-1]["league"].get("total_rosters") or 12)
        self.owner = {}               # (season, roster_id) -> display name
        self.player_events = defaultdict(list)
        self.pick_events = defaultdict(list)    # (season, round, orig_rid) -> [txn]
        self.pick_result = {}         # pick key -> draft pick dict
        self.player_drafted_from = {} # player_id -> pick key
        self.trades = []
        self.current_pick_owner = {}  # pick key -> owner roster_id (future picks)
        self.current_roster = {}      # player_id -> roster_id (latest season)
        self._build()

    # ---- names ----
    def pname(self, pid, pos=True):
        p = self.players.get(str(pid)) or {}
        name = p.get("full_name") or " ".join(
            x for x in (p.get("first_name"), p.get("last_name")) if x) or f"player {pid}"
        if not pos:
            return name
        extra = " ".join(x for x in (p.get("position"), p.get("team")) if x)
        return f"{name} ({extra})" if extra else name

    def team(self, rid, season=None):
        if rid is None:
            return "?"
        if season is None:
            season = self.latest
        return self.owner.get((str(season), int(rid))) or self.owner.get(
            (self.latest, int(rid)), f"Roster {rid}")

    @property
    def latest(self):
        return str(self.seasons[-1]["league"]["season"])

    def pick_slot(self, p):
        """'1.01'-style pick number."""
        rnd, no = int(p["round"]), p.get("pick_no")
        within = (no - (rnd - 1) * self.n_teams) if no else p.get("draft_slot")
        return f"{rnd}.{int(within):02d}" if within else f"Rd {rnd}"

    def pick_label(self, key, show_result=True):
        season, rnd, orig = key
        lbl = f"{season} {ordinal(rnd)} ({self.team(orig, season)})"
        res = self.pick_result.get(key)
        if show_result and res and res.get("player_id"):
            lbl += f" = {self.pname(res['player_id'], pos=False)} ({self.pick_slot(res)})"
        return lbl

    # ---- build ----
    def _build(self):
        for s in self.seasons:
            season = str(s["league"]["season"])
            umap = {u["user_id"]: u for u in s["users"]}
            for r in s["rosters"]:
                u = umap.get(r.get("owner_id")) or {}
                self.owner[(season, int(r["roster_id"]))] = u.get("display_name") or f"Roster {r['roster_id']}"

        for r in self.seasons[-1]["rosters"]:
            for pid in r.get("players") or []:
                self.current_roster[str(pid)] = int(r["roster_id"])

        for s in self.seasons:
            season = str(s["league"]["season"])
            seen = set()
            for t in sorted(s["txns"], key=self.ts):
                if t.get("status") != "complete" or t["transaction_id"] in seen:
                    continue
                seen.add(t["transaction_id"])
                t["_season"] = season
                for pid in set(t.get("adds") or {}) | set(t.get("drops") or {}):
                    self.player_events[str(pid)].append(t)
                for dp in t.get("draft_picks") or []:
                    self.pick_events[self._pkey(dp)].append(t)
                if t.get("type") == "trade":
                    self.trades.append(t)

            # If a season has several drafts (e.g. a restarted rookie draft),
            # process smallest first so the real (largest) one wins.
            for d in sorted(s["drafts"], key=lambda d: len(d["picks"])):
                dseason = str(d.get("season") or season)
                s2r = {int(k): int(v) for k, v in (d.get("slot_to_roster_id") or {}).items()
                       if k and v is not None}
                for p in d["picks"]:
                    slot = p.get("draft_slot")
                    orig = s2r.get(int(slot)) if slot is not None else None
                    if orig is None:
                        continue
                    key = (dseason, int(p["round"]), orig)
                    p["_time"] = d.get("start_time") or 0
                    p["_startup"] = d.get("type") == "snake" and int(d["settings"].get("rounds", 0)) > 6
                    self.pick_result[key] = p
                    if p.get("player_id"):
                        self.player_drafted_from[str(p["player_id"])] = key

        for tp in self.seasons[-1]["traded_picks"]:
            self.current_pick_owner[self._pkey(tp)] = int(tp["owner_id"])

    @staticmethod
    def ts(t):
        return t.get("status_updated") or t.get("created") or 0

    @staticmethod
    def _pkey(dp):
        return (str(dp["season"]), int(dp["round"]), int(dp["roster_id"]))

    # ---- what each side of a trade sent / received ----
    def sides(self, t):
        """roster_id -> {'got': [...], 'gave': [...]} as display strings."""
        s = t["_season"]
        out = {rid: {"got": [], "gave": []} for rid in t.get("roster_ids") or []}
        adds, drops = t.get("adds") or {}, t.get("drops") or {}
        for pid, to in adds.items():
            out.setdefault(to, {"got": [], "gave": []})["got"].append(self.pname(pid))
            fr = drops.get(pid)
            if fr is not None:
                out.setdefault(fr, {"got": [], "gave": []})["gave"].append(self.pname(pid))
        for dp in t.get("draft_picks") or []:
            lbl = self.pick_label(self._pkey(dp))
            out.setdefault(dp["owner_id"], {"got": [], "gave": []})["got"].append(lbl)
            out.setdefault(dp["previous_owner_id"], {"got": [], "gave": []})["gave"].append(lbl)
        for w in t.get("waiver_budget") or []:
            out.setdefault(w["receiver"], {"got": [], "gave": []})["got"].append(f"${w['amount']} FAAB")
            out.setdefault(w["sender"], {"got": [], "gave": []})["gave"].append(f"${w['amount']} FAAB")
        return out

    # ---- one line-block per event, from the asset's point of view ----
    def asset_event(self, t, fr, to, self_label, indent="  "):
        s = t["_season"]
        date = ms_date(self.ts(t))
        pad = indent + " " * 12
        typ = t.get("type")
        if typ == "trade":
            sd = self.sides(t)
            lines = [f"{indent}{date}  Traded  {self.team(fr, s)} → {self.team(to, s)}"]
            got_back = sd.get(to, {}).get("gave", [])
            with_ = [x for x in sd.get(fr, {}).get("gave", []) if x != self_label]
            lines += wrap_list("for: ", got_back, pad) or [pad + "for:  nothing"]
            lines += wrap_list("with:", with_, pad)
            if len(sd) > 2:
                others = [r for r in sd if r not in (fr, to)]
                lines.append(pad + f"(multi-team trade, also: {', '.join(self.team(r, s) for r in others)})")
            return lines
        if typ == "commissioner":
            if to is not None:
                return [f"{indent}{date}  Commissioner moved to {self.team(to, s)}"]
            return [f"{indent}{date}  Commissioner removed from {self.team(fr, s)}"]
        bid = (t.get("settings") or {}).get("waiver_bid")
        if to is not None:
            how = "Waiver claim" if typ == "waiver" else "Free agent pickup"
            cost = f" (${bid})" if typ == "waiver" and bid is not None else ""
            return [f"{indent}{date}  {how} by {self.team(to, s)}{cost}"]
        return [f"{indent}{date}  Dropped by {self.team(fr, s)}"]

    def drafted_line(self, key, indent="  "):
        p = self.pick_result[key]
        who = self.team(p.get("roster_id") or key[2], key[0])
        kind = "Startup draft" if p.get("_startup") else "Drafted"
        return f"{indent}{ms_date(p['_time'])}  {kind} {self.pick_slot(p)} by {who}"

    # ---- traces ----
    def find_player(self, query):
        if query.isdigit():
            return query
        q = query.lower().strip()
        known = set(self.player_events) | set(self.player_drafted_from) | set(self.current_roster)
        exact = [pid for pid in known if (self.players.get(pid) or {}).get("full_name", "").lower() == q]
        if len(exact) == 1:
            return exact[0]
        matches = [pid for pid in known if q in (self.players.get(pid) or {}).get("full_name", "").lower()]
        if not matches:
            matches = [pid for pid, p in self.players.items() if q in (p.get("full_name") or "").lower()]
        if len(matches) == 1:
            return matches[0]
        if not matches:
            sys.exit(f"No player matching '{query}'.")
        print(f"'{query}' is ambiguous:")
        for pid in matches[:15]:
            print(f"  {pid:>6}  {self.pname(pid)}")
        sys.exit("Re-run with the player id or a fuller name.")

    def rule(self, title):
        return f"── {title} " + "─" * max(4, WIDTH - len(title) - 4)

    def print_pick_section(self, key):
        evs = self.pick_events.get(key, [])
        print(self.rule(f"As the {self.pick_label(key, show_result=False)}"))
        if not evs:
            print("  Never traded.")
        for t in evs:
            dp = next(d for d in t["draft_picks"] if self._pkey(d) == key)
            print("\n".join(self.asset_event(t, dp["previous_owner_id"], dp["owner_id"],
                                             self.pick_label(key))))

    def print_player_section(self, pid):
        print(self.rule("As a player"))
        key = self.player_drafted_from.get(pid)
        if key:
            print(self.drafted_line(key))
        evs = self.player_events.get(pid, [])
        if key:
            dtime = self.pick_result[key]["_time"]
            # a restarted draft shows up as a commissioner drop just before the real draft
            evs = [t for t in evs if not (t.get("type") == "commissioner"
                   and not (t.get("adds") or {}).get(pid)
                   and 0 <= dtime - self.ts(t) < 3 * 86400 * 1000)]
        for t in evs:
            fr = (t.get("drops") or {}).get(pid)
            to = (t.get("adds") or {}).get(pid)
            print("\n".join(self.asset_event(t, fr, to, self.pname(pid))))
        if not key and not evs:
            print("  No transactions.")

    def now_line(self, pid):
        rid = self.current_roster.get(pid)
        return f"Now on: {self.team(rid)}" if rid else "Now: free agent"

    def trace_player(self, pid):
        print(f"\n{self.pname(pid)}")
        print(self.now_line(pid) + "\n")
        key = self.player_drafted_from.get(pid)
        # startup-draft "picks" were never tradeable assets, so skip that section
        if key and not self.pick_result[key].get("_startup"):
            self.print_pick_section(key)
            print()
        self.print_player_section(pid)
        print()

    def resolve_pick_arg(self, season, rnd, who):
        if str(who).isdigit():
            return (str(season), int(rnd), int(who))
        w = who.lower()
        hits = {rid for (s, rid), name in self.owner.items() if s == str(season) and w in name.lower()} \
            or {rid for (s, rid), name in self.owner.items() if w in name.lower()}
        if len(hits) != 1:
            sys.exit(f"Couldn't resolve team '{who}' to one roster_id (got {sorted(hits)}). "
                     "Use --teams to see ids.")
        return (str(season), int(rnd), hits.pop())

    def trace_pick(self, key, follow=True):
        res = self.pick_result.get(key)
        print(f"\n{self.pick_label(key)}")
        if res and res.get("player_id"):
            pid = str(res["player_id"])
            print(self.now_line(pid) + "\n")
            self.print_pick_section(key)
            print()
            if follow:
                self.print_player_section(pid)
            else:
                print(self.drafted_line(key))
        else:
            owner = self.current_pick_owner.get(key, key[2])
            print(f"Not yet used. Current owner: {self.team(owner)}\n")
            self.print_pick_section(key)
        print()

    def print_trades(self):
        for t in self.trades:
            s = t["_season"]
            print(f"{ms_date(self.ts(t))}  ({s} wk {t.get('leg')})")
            for rid, v in self.sides(t).items():
                print("\n".join(wrap_list(f"{self.team(rid, s)} gets:", v["got"] or ["nothing"], "  ")))
            print()

    def print_teams(self):
        by_season = defaultdict(list)
        for (s, rid), name in sorted(self.owner.items()):
            by_season[s].append((rid, name))
        for s, rows in by_season.items():
            print(s)
            for rid, name in rows:
                print(f"  {rid:>2}  {name}")

    def dump(self, path):
        with open(path, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["date", "season", "week", "type", "transaction_id",
                        "asset_type", "asset_id", "asset", "from_roster", "from_team",
                        "to_roster", "to_team", "pick_became"])
            all_txns = sorted({t["transaction_id"]: t for evs in
                               list(self.player_events.values()) + list(self.pick_events.values())
                               for t in evs}.values(), key=self.ts)
            for t in all_txns:
                s = t["_season"]
                base = [ms_date(self.ts(t)), s, t.get("leg"), t.get("type"), t["transaction_id"]]
                adds, drops = t.get("adds") or {}, t.get("drops") or {}
                for pid in set(adds) | set(drops):
                    fr, to = drops.get(pid), adds.get(pid)
                    w.writerow(base + ["player", pid, self.pname(pid), fr,
                                       self.team(fr, s) if fr else "",
                                       to, self.team(to, s) if to else "", ""])
                for dp in t.get("draft_picks") or []:
                    key = self._pkey(dp)
                    res = self.pick_result.get(key) or {}
                    became = self.pname(res["player_id"]) if res.get("player_id") else ""
                    w.writerow(base + ["pick", "-".join(map(str, key)), self.pick_label(key, False),
                                       dp["previous_owner_id"], self.team(dp["previous_owner_id"], s),
                                       dp["owner_id"], self.team(dp["owner_id"], s), became])
        print(f"Wrote {path}")


# --------------------------------------------------------------------------- #
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("league_id")
    ap.add_argument("--player", help="player name or Sleeper player id")
    ap.add_argument("--pick", nargs=3, metavar=("SEASON", "ROUND", "ORIG_TEAM"),
                    help="original team = roster_id or part of owner name")
    ap.add_argument("--no-follow", action="store_true", help="don't trace the drafted player")
    ap.add_argument("--trades", action="store_true", help="print every trade")
    ap.add_argument("--teams", action="store_true", help="print roster_id -> owner by season")
    ap.add_argument("--dump", metavar="CSV", help="write every asset movement to CSV")
    ap.add_argument("--refresh", action="store_true", help="re-pull the current season")
    a = ap.parse_args()

    seasons = crawl(a.league_id, refresh=a.refresh)
    if not seasons:
        sys.exit("League not found.")
    lg = League(seasons, load_players())
    names = [s["league"]["season"] for s in seasons]
    print(f"{seasons[-1]['league'].get('name')}: {names[0]}–{names[-1]}, {len(lg.trades)} trades")

    did = False
    if a.teams:
        lg.print_teams(); did = True
    if a.trades:
        lg.print_trades(); did = True
    if a.player:
        lg.trace_player(lg.find_player(a.player)); did = True
    if a.pick:
        lg.trace_pick(lg.resolve_pick_arg(*a.pick), follow=not a.no_follow); did = True
    if a.dump:
        lg.dump(a.dump); did = True
    if not did:
        ap.print_help()


if __name__ == "__main__":
    main()

import random, math, time, asyncio, json
from fastapi import FastAPI, WebSocket, WebSocketDisconnect
from fastapi.responses import FileResponse
import uvicorn

I0, I1, I2, I3, I4, I5, I6, I7 = 0, 1, 2, 3, 4, 5, 6, 7
VALS = {'P': 1, 'G': 2, 'N': 3, 'B': 3, 'C': 5, 'H': 5, 'R': 5, 'T': 7, 'Q': 9, 'K': 100, 'E': 100}
ENGINE_VALS = {'P': 100, 'G': 210, 'N': 320, 'B': 330, 'C': 490, 'H': 490, 'R': 500, 'T': 690, 'Q': 900, 'K': 20000, 'E': 20060}

def _parse_pst(s):
    nums = [int(x) for x in s.split()]
    return [nums[i:i+8] for i in range(0, 64, 8)]

PST_P = _parse_pst("0 0 0 0 0 0 0 0 50 50 50 50 50 50 50 50 10 10 20 30 30 20 10 10 5 5 10 25 25 10 5 5 0 0 0 20 20 0 0 0 5 -5 -10 0 0 -10 -5 5 5 10 10 -20 -20 10 10 5 0 0 0 0 0 0 0 0")
PST_N = _parse_pst("-50 -40 -30 -30 -30 -30 -40 -50 -40 -20 0 0 0 0 -20 -40 -30 0 10 15 15 10 0 -30 -30 5 15 20 20 15 5 -30 -30 0 15 20 20 15 0 -30 -30 5 10 15 15 10 5 -30 -40 -20 0 5 5 0 -20 -40 -50 -40 -30 -30 -30 -30 -40 -50")
PST_B = _parse_pst("-20 -10 -10 -10 -10 -10 -10 -20 -10 0 0 0 0 0 0 -10 -10 0 5 10 10 5 0 -10 -10 5 5 10 10 5 5 -10 -10 0 10 10 10 10 0 -10 -10 10 10 10 10 10 10 -10 -10 5 0 0 0 0 5 -10 -20 -10 -10 -10 -10 -10 -10 -20")
PST_R = _parse_pst("0 0 0 0 0 0 0 0 5 10 10 10 10 10 10 5 -5 0 0 0 0 0 0 -5 -5 0 0 0 0 0 0 -5 -5 0 0 0 0 0 0 -5 -5 0 0 0 0 0 0 -5 -5 0 0 0 0 0 0 -5 0 0 0 5 5 0 0 0")
PST_K = _parse_pst("-30 -40 -40 -50 -50 -40 -40 -30 -30 -40 -40 -50 -50 -40 -40 -30 -30 -40 -40 -50 -50 -40 -40 -30 -30 -40 -40 -50 -50 -40 -40 -30 -20 -30 -30 -40 -40 -30 -30 -20 -10 -20 -20 -20 -20 -20 -20 -10 20 20 0 0 0 0 20 20 20 30 10 0 0 10 30 20")
PST_MAP = {'P': PST_P, 'G': PST_P, 'N': PST_N, 'H': PST_N, 'B': PST_B, 'C': PST_B, 'R': PST_R, 'T': PST_R, 'K': PST_K, 'E': PST_K}

def init_board():
    b = [[None]*8 for _ in range(8)]
    b[I0], b[I1], b[I6], b[I7] = ['bR','bN','bB','bQ','bK','bB','bN','bR'], ['bP']*8, ['wP']*8, ['wR','wN','wB','wQ','wK','wB','wN','wR']
    return b

def path_clear(bd, sr, sc, r, c):
    step_r, step_c = (r > sr) - (r < sr), (c > sc) - (c < sc)
    cr, cc = sr + step_r, sc + step_c
    while (cr, cc) != (r, c):
        if not (0 <= cr < 8 and 0 <= cc < 8) or bd[cr][cc]: return False
        cr += step_r; cc += step_c
    return True

def is_valid(bd, sr, sc, r, c, piece, ep, km, rm, ecd):
    if not (0 <= r < 8 and 0 <= c < 8 and 0 <= sr < 8 and 0 <= sc < 8): return False
    dr, dc, target = r - sr, c - sc, bd[r][c]
    pc, pt = piece
    if target and target[I0] == pc: return False
    d = -1 if pc == 'w' else 1
    if pt in ('P', 'G'):
        if dc == 0 and dr == d and not target: return True
        if dc == 0 and dr == 2*d and not target and sr == (I6 if pc == 'w' else I1) and not bd[sr+d][sc]: return True
        if abs(dc) == 1 and dr == d and (target or ep == (r, c)): return True
        return pt == 'G' and dc == 0 and dr == d and bool(target)
    if pt in ('N', 'H'):
        if (abs(dr), abs(dc)) in ((2, 1), (1, 2)): return True
        return pt == 'H' and not target and (abs(dr), abs(dc)) in ((3, 1), (1, 3))
    if pt in ('B', 'C', 'R', 'T', 'Q'):
        if pt == 'C' and abs(dr) + abs(dc) == 1 and not target: return True
        if pt == 'T' and abs(dr) == 1 and abs(dc) == 1: return True
        if pt in ('B', 'C') and abs(dr) != abs(dc): return False
        if pt in ('R', 'T') and dr != 0 and dc != 0: return False
        if pt == 'Q' and dr != 0 and dc != 0 and abs(dr) != abs(dc): return False
        return path_clear(bd, sr, sc, r, c)
    if pt in ('K', 'E'):
        if abs(dr) <= 1 and abs(dc) <= 1: return True
        en = 'b' if pc == 'w' else 'w'
        if abs(dc) == 2 and dr == 0 and not km[pc]:
            if dc == 2 and not rm[pc]['R'] and not bd[sr][sc+1] and not bd[sr][sc+2]:
                if not is_attacked(bd, sr, sc, en) and not is_attacked(bd, sr, sc+1, en) and not is_attacked(bd, sr, sc+2, en): return True
            if dc == -2 and not rm[pc]['L'] and not bd[sr][sc-1] and not bd[sr][sc-2] and not bd[sr][sc-3]:
                if not is_attacked(bd, sr, sc, en) and not is_attacked(bd, sr, sc-1, en) and not is_attacked(bd, sr, sc-2, en): return True
        if pt == 'E' and ecd[pc] == 0:
            if (dr == 0 or dc == 0 or abs(dr) == abs(dc)) and max(abs(dr), abs(dc)) == 2:
                if path_clear(bd, sr, sc, r, c) and not is_attacked(bd, sr, sc, en) and not is_attacked(bd, sr + dr//2, sc + dc//2, en): return True
    return False
def is_attacked(bd, r, c, by_col):
    d = -1 if by_col == 'w' else 1
    for row in range(8):
        for col in range(8):
            p = bd[row][col]
            if p and p[I0] == by_col:
                pt, dr, dc = p[I1], r - row, c - col
                if pt in ('P', 'G') and abs(dc) == 1 and dr == d: return True
                if pt == 'G' and dc == 0 and dr == d and bd[r][c] and bd[r][c][I0] != by_col: return True
                if pt in ('N', 'H') and (abs(dr), abs(dc)) in ((2, 1), (1, 2)): return True
                if pt in ('K', 'E') and abs(dr) <= 1 and abs(dc) <= 1: return True
                if pt == 'T' and abs(dr) == 1 and abs(dc) == 1: return True
                if pt in ('B', 'C', 'R', 'T', 'Q'):
                    if pt in ('B', 'C') and abs(dr) != abs(dc): continue
                    if pt in ('R', 'T') and dr != 0 and dc != 0: continue
                    if pt == 'Q' and dr != 0 and dc != 0 and abs(dr) != abs(dc): continue
                    if path_clear(bd, row, col, r, c): return True
    return False

def is_in_check(bd, col):
    for r in range(8):
        for c in range(8):
            if bd[r][c] in (col + 'K', col + 'E'): return is_attacked(bd, r, c, 'b' if col == 'w' else 'w')
    return False

def in_check_after(bd, sr, sc, r, c, col, ep):
    p, t = bd[sr][sc], bd[r][c]
    ep_cap = bd[sr][c] if (p[I1] in ('P', 'G') and ep == (r, c) and not t) else None
    bd[r][c], bd[sr][sc] = p, None
    if ep_cap: bd[sr][c] = None
    ch = is_in_check(bd, col)
    bd[sr][sc], bd[r][c] = p, t
    if ep_cap: bd[sr][c] = ep_cap
    return ch

def get_moves(bd, col, ep, km, rm, ecd, caps_only=False):
    res = []
    for sr in range(8):
        for sc in range(8):
            p = bd[sr][sc]
            if p and p[I0] == col:
                pt = p[I1]
                for r in range(8):
                    for c in range(8):
                        t = bd[r][c]
                        is_ep = (pt in ('P', 'G') and ep == (r, c) and not t)
                        is_promo = (pt in ('P', 'G') and r in (I0, I7))
                        if caps_only and not t and not is_ep and not is_promo: continue
                        if is_valid(bd, sr, sc, r, c, p, ep, km, rm, ecd) and not in_check_after(bd, sr, sc, r, c, col, ep):
                            sc_v = (10 * ENGINE_VALS[t[I1]] - ENGINE_VALS[pt]) if t else (900 if is_ep else 0)
                            if is_promo: sc_v += 800
                            res.append((sc_v, sr, sc, r, c))
    res.sort(key=lambda x: x[I0], reverse=True)
    return [(sr, sc, r, c) for _, sr, sc, r, c in res]

def eval_pos(bd, ecd):
    sc = 0
    for r in range(8):
        for c in range(8):
            p = bd[r][c]
            if p:
                pc, pt = p
                val = ENGINE_VALS[pt] + (PST_MAP[pt][r if pc == 'w' else (7 - r)][c] if pt in PST_MAP else int((7 - abs(r - 3.5) - abs(c - 3.5)) * 3))
                if pt == 'E' and ecd[pc] == 0: val += 25
                sc += val if pc == 'w' else -val
    return sc

def make_sim_move(bd, sr, sc, r, c, ep, km, rm, ecd):
    p, t = bd[sr][sc], bd[r][c]
    pc, pt = p
    ep_c = bd[sr][c] if (pt in ('P', 'G') and ep == (r, c) and not t) else None
    n_km, n_rm, n_ecd = km.copy(), {k: v.copy() for k, v in rm.items()}, ecd.copy()
    bd[sr][sc] = None
    if ep_c: bd[sr][c] = None
    rcast = None
    if pt in ('K', 'E'):
        n_km[pc] = True
        if abs(c - sc) == 2 and r == sr and not km[pc]:
            if c > sc: rcast = (sr, I7, sr, c - 1, bd[sr][I7]); bd[sr][c - 1], bd[sr][I7] = bd[sr][I7], None
            else: rcast = (sr, I0, sr, c + 1, bd[sr][I0]); bd[sr][c + 1], bd[sr][I0] = bd[sr][I0], None
            if pt == 'E' and n_ecd[pc] > 0: n_ecd[pc] -= 1
        elif pt == 'E':
            if max(abs(r - sr), abs(c - sc)) == 2: n_ecd[pc] = 4
            elif n_ecd[pc] > 0: n_ecd[pc] -= 1
    elif pt in ('R', 'T'):
        if sc == I0: n_rm[pc]['L'] = True
        elif sc == I7: n_rm[pc]['R'] = True
    bd[r][c] = pc + 'Q' if (pt in ('P', 'G') and r in (I0, I7)) else p
    return (p, t, ep_c, rcast), (((sr + r) // 2, sc) if (pt in ('P', 'G') and abs(r - sr) == 2) else None), n_km, n_rm, n_ecd
def unmake_sim_move(bd, sr, sc, r, c, u):
    p, t, ep_c, rcast = u
    bd[sr][sc], bd[r][c] = p, t
    if ep_c: bd[sr][c] = ep_c
    if rcast: bd[rcast[I0]][rcast[I1]], bd[rcast[I2]][rcast[I3]] = rcast[I4], None

def quiescence(bd, a, b, mx, ep, km, rm, ecd, dl, qd=0):
    if time.time() > dl or qd > 3: return eval_pos(bd, ecd)
    st = eval_pos(bd, ecd)
    if mx:
        if st >= b: return b
        if st > a: a = st
    else:
        if st <= a: return a
        if st < b: b = st
    for sr, sc, r, c in get_moves(bd, 'w' if mx else 'b', ep, km, rm, ecd, True):
        if time.time() > dl: break
        u, nep, nkm, nrm, necd = make_sim_move(bd, sr, sc, r, c, ep, km, rm, ecd)
        v = quiescence(bd, a, b, not mx, nep, nkm, nrm, necd, dl, qd + 1)
        unmake_sim_move(bd, sr, sc, r, c, u)
        if mx:
            if v >= b: return b
            if v > a: a = v
        else:
            if v <= a: return a
            if v < b: b = v
    return a if mx else b

def alpha_beta(bd, d, a, b, mx, ep, km, rm, ecd, dl, tt):
    if time.time() > dl: return eval_pos(bd, ecd), True
    col = 'w' if mx else 'b'
    key = (tuple(tuple(row) for row in bd), col, ep, ecd[col])
    if key in tt and tt[key][I0] >= d: return tt[key][I1], False
    if d <= 0: return quiescence(bd, a, b, mx, ep, km, rm, ecd, dl), False
    mvs = get_moves(bd, col, ep, km, rm, ecd)
    if not mvs: return ((-19000 - d*100 if mx else 19000 + d*100) if is_in_check(bd, col) else 0), False
    best = -99999 if mx else 99999
    for sr, sc, r, c in mvs:
        if time.time() > dl: return best, True
        u, nep, nkm, nrm, necd = make_sim_move(bd, sr, sc, r, c, ep, km, rm, ecd)
        ev, to = alpha_beta(bd, d - 1, a, b, not mx, nep, nkm, nrm, necd, dl, tt)
        unmake_sim_move(bd, sr, sc, r, c, u)
        if to: return best, True
        if mx:
            if ev > best: best = ev
            if best > a: a = best
        else:
            if ev < best: best = ev
            if best < b: b = best
        if b <= a: break
    if len(tt) < 40000: tt[key] = (d, best)
    return best, False

def compute_best_move(bd, b_col, diff_lvl, ep, km, rm, ecd):
    mvs = get_moves(bd, b_col, ep, km, rm, ecd)
    if not mvs or len(mvs) == 1: return mvs[I0] if mvs else None
    mx = (b_col == 'w')
    if diff_lvl == "easy":
        sc = []
        for sr, sc_c, r, c in mvs:
            u, nep, nkm, nrm, necd = make_sim_move(bd, sr, sc_c, r, c, ep, km, rm, ecd)
            ev, _ = alpha_beta(bd, 1, -99999, 99999, not mx, nep, nkm, nrm, necd, time.time() + 0.3, {})
            unmake_sim_move(bd, sr, sc_c, r, c, u)
            sc.append((ev + random.randint(-140, 140), (sr, sc_c, r, c)))
        sc.sort(key=lambda x: x[I0], reverse=mx)
        return random.choice(sc[:min(3, len(sc))])[I1]
    dl = time.time() + (0.8 if diff_lvl == "med" else 3.0)
    best_mv, tt = mvs[I0], {}
    for d in range(1, (4 if diff_lvl == "med" else 7)):
        if time.time() > dl: break
        cb, cv, a, b, ab = None, (-99999 if mx else 99999), -99999, 99999, False
        for sr, sc_c, r, c in ([best_mv] + [m for m in mvs if m != best_mv]):
            if time.time() > dl: ab = True; break
            u, nep, nkm, nrm, necd = make_sim_move(bd, sr, sc_c, r, c, ep, km, rm, ecd)
            ev, to = alpha_beta(bd, d - 1, a, b, not mx, nep, nkm, nrm, necd, dl, tt)
            unmake_sim_move(bd, sr, sc_c, r, c, u)
            if to: ab = True; break
            if (mx and ev > cv) or (not mx and ev < cv):
                cv, cb = ev, (sr, sc_c, r, c)
                if mx: a = max(a, cv)
                else: b = min(b, cv)
        if not ab and cb:
            best_mv = cb
            if abs(cv) > 18000: break
    return best_mv

def gen_bot_rows(bc, diff):
    pr = [bc + 'P'] * 8
    kr = [bc+'R', bc+'N', bc+'B', bc+'Q', bc+'K', bc+'B', bc+'N', bc+'R']
    coins = random.randint(10, 12)
    if diff in ("med", "hard"):
        for idx, code in [(random.choice([I1, I6]), 'H'), (I4, 'E'), (random.choice([I2, I5]), 'C'), (random.choice([I0, I7]), 'T')]:
            if coins >= 2 and random.random() < 0.6:
                kr[idx] = bc + code; coins -= 2
    for c in random.sample(range(8), min(8, coins)): pr[c] = bc + 'G'
    return pr, kr
app = FastAPI()
ROOMS = {}

class Room:
    def __init__(self, code, mode, host_col, diff, time_sec):
        self.code, self.mode, self.diff, self.time_sec = code, mode, diff, time_sec
        self.host_col = random.choice(['w', 'b']) if host_col == 'rand' else host_col
        self.guest_col = 'b' if self.host_col == 'w' else 'w'
        self.sockets = {'host': None, 'guest': None}
        self.ready = {'w': False, 'b': False}
        self.saved = {'w': None, 'b': None}
        self.reset_state()

    def reset_state(self):
        self.phase = 'lobby'
        self.board = init_board()
        if self.saved['w']: self.board[I6], self.board[I7] = self.saved['w'][I0][:], self.saved['w'][I1][:]
        if self.saved['b']: self.board[I1], self.board[I0] = self.saved['b'][I0][:], self.saved['b'][I1][:]
        self.turn, self.ep, self.last_move = 'w', None, None
        self.km = {'w': False, 'b': False}
        self.rm = {'w': {'L': False, 'R': False}, 'b': {'L': False, 'R': False}}
        self.ecd = {'w': 0, 'b': 0}
        self.caps = {'w': [], 'b': []}
        self.log, self.snapshots = [], []
        self.game_over, self.over_txt = False, ""
        self.time_left = {'w': float(self.time_sec), 'b': float(self.time_sec)}
        self.last_tick = time.time()

    def snap(self):
        self.snapshots.append({'board': [r[:] for r in self.board], 'last_move': self.last_move})

    def payload(self, role):
        my_c = self.host_col if role == 'host' else self.guest_col
        return {
            'type': 'state', 'code': self.code, 'mode': self.mode, 'phase': self.phase,
            'my_col': my_c, 'guest_joined': self.sockets['guest'] is not None,
            'board': self.board, 'turn': self.turn, 'last_move': self.last_move,
            'ecd': self.ecd, 'caps': self.caps, 'log': self.log, 'snapshots': self.snapshots,
            'time_sec': self.time_sec, 'time_left': self.time_left,
            'game_over': self.game_over, 'over_txt': self.over_txt,
            'in_check': is_in_check(self.board, self.turn)
        }

    async def broadcast(self, extra=None):
        for role, ws in list(self.sockets.items()):
            if ws:
                try: await ws.send_text(json.dumps(extra if extra else self.payload(role)))
                except Exception: pass

    def tick(self):
        if self.phase != 'play' or self.game_over or self.time_sec <= 0: return
        now = time.time()
        self.time_left[self.turn] = max(0.0, self.time_left[self.turn] - (now - self.last_tick))
        self.last_tick = now
        if self.time_left[self.turn] <= 0:
            self.game_over = True
            self.over_txt = f"ВРЕМЯ! ПОБЕДА {'ЧЕРНЫХ' if self.turn=='w' else 'БЕЛЫХ'}!"

    def apply_move(self, sr, sc, r, c, promo='Q'):
        self.tick()
        if self.game_over: return None
        p = self.board[sr][sc]
        if not p or p[I0] != self.turn: return None
        if not is_valid(self.board, sr, sc, r, c, p, self.ep, self.km, self.rm, self.ecd): return None
        if in_check_after(self.board, sr, sc, r, c, self.turn, self.ep): return None
        pc, pt, cap = p[I0], p[I1], self.board[r][c]
        adr, adc = abs(r - sr), abs(c - sc)
        is_spec = (pt == 'E' and max(adr, adc) == 2 and not (r == sr and adc == 2 and not self.km[pc])) or (pt == 'H' and (adr, adc) in ((3, 1), (1, 3))) or (pt == 'C' and adr + adc == 1) or (pt == 'T' and adr == 1 and adc == 1)
        ep_cap = self.board[sr][c] if (pt in ('P', 'G') and self.ep == (r, c) and not cap) else None
        if cap: self.caps[pc].append(cap[I1])
        elif ep_cap: self.caps[pc].append(ep_cap[I1]); self.board[sr][c] = None

        dest = f"{'abcdefgh'[c]}{8 - r}"
        if pt in ('K', 'E') and adc == 2 and r == sr and not self.km[pc]: nota = "O-O" if c > sc else "O-O-O"
        elif pt == 'P': nota = f"{'abcdefgh'[sc]}x{dest}" if (cap or ep_cap) else dest
        else: nota = f"{pt}{'x' if (cap or ep_cap) else ''}{dest}"

        self.board[sr][sc] = None
        if pt in ('K', 'E'):
            self.km[pc] = True
            if adc == 2 and r == sr:
                if c > sc: self.board[sr][c-1], self.board[sr][I7] = self.board[sr][I7], None
                else: self.board[sr][c+1], self.board[sr][I0] = self.board[sr][I0], None
                if pt == 'E' and self.ecd[pc] > 0: self.ecd[pc] -= 1
            elif pt == 'E':
                if max(adr, adc) == 2: self.ecd[pc] = 4
                elif self.ecd[pc] > 0: self.ecd[pc] -= 1
        elif pt in ('R', 'T'):
            if sc == I0: self.rm[pc]['L'] = True
            elif sc == I7: self.rm[pc]['R'] = True

        self.board[r][c] = p
        self.ep = ((sr + r) // 2, sc) if (pt in ('P', 'G') and adr == 2) else None
        if pt in ('P', 'G') and r in (I0, I7):
            pr_t = promo if promo in ('Q', 'R', 'B', 'N') else 'Q'
            self.board[r][c] = pc + pr_t; nota += f"={pr_t}"

        self.turn = 'b' if self.turn == 'w' else 'w'
        self.last_move, self.last_tick = (sr, sc, r, c), time.time()
        in_chk = is_in_check(self.board, self.turn)
        no_mvs = not get_moves(self.board, self.turn, self.ep, self.km, self.rm, self.ecd)
        if no_mvs:
            nota += "#" if in_chk else "="
            self.game_over = True
            self.over_txt = "МАТ! ПОБЕДА!" if in_chk else "ПАТ! (НИЧЬЯ)"
        elif in_chk: nota += "+"
        self.log.append(nota); self.snap()
        return 'end' if no_mvs else ('check' if in_chk else ('cap' if (cap or ep_cap) else ('spec' if is_spec else 'move')))
@app.get("/")
async def index():
    return FileResponse("index.html")

@app.websocket("/ws")
async def ws_endpoint(ws: WebSocket):
    await ws.accept()
    room, role = None, None
    try:
        while True:
            msg = json.loads(await ws.receive_text())
            act = msg.get('act')
            if act == 'create':
                code = str(random.randint(1000, 9999))
                while code in ROOMS: code = str(random.randint(1000, 9999))
                room = Room(code, msg.get('mode', 'net'), msg.get('col', 'w'), msg.get('diff', 'hard'), int(msg.get('time', 0)))
                ROOMS[code], role, room.sockets['host'] = room, 'host', ws
                await room.broadcast()
            elif act == 'join':
                code = str(msg.get('code', '')).strip()
                if code not in ROOMS or ROOMS[code].sockets['guest']:
                    await ws.send_text(json.dumps({'type': 'err', 'msg': 'Комната не найдена или занята'})); continue
                room, role, room.sockets['guest'] = ROOMS[code], 'guest', ws
                await room.broadcast()
            elif act == 'ready' and room:
                my_c = room.host_col if role == 'host' else room.guest_col
                room.saved[my_c], room.ready[my_c] = msg.get('rows'), True
                if room.mode == 'pvp':
                    room.saved['b'], room.ready['b'] = msg.get('rows2'), True
                elif room.mode == 'bot':
                    bc = room.guest_col
                    room.saved[bc], room.ready[bc] = list(gen_bot_rows(bc, room.diff)), True
                if room.ready['w'] and room.ready['b']:
                    room.reset_state(); room.phase = 'play'; room.snap(); await room.broadcast()
                    if room.mode == 'bot' and room.turn == room.guest_col:
                        asyncio.create_task(run_bot_turn(room))
                else: await room.broadcast()
            elif act == 'move' and room and room.phase == 'play':
                my_c = room.host_col if role == 'host' else room.guest_col
                if room.mode != 'pvp' and room.turn != my_c: continue
                sfx = room.apply_move(msg['sr'], msg['sc'], msg['r'], msg['c'], msg.get('promo', 'Q'))
                if sfx:
                    await room.broadcast({'type': 'sfx', 'kind': sfx}); await room.broadcast()
                    if room.mode == 'bot' and not room.game_over and room.turn == room.guest_col:
                        asyncio.create_task(run_bot_turn(room))
            elif act == 'resign' and room and room.phase == 'play' and not room.game_over:
                my_c = room.host_col if role == 'host' else room.guest_col
                room.game_over, room.over_txt = True, f"СДАЧА! ПОБЕДА {'ЧЕРНЫХ' if my_c=='w' else 'БЕЛЫХ'}!"
                await room.broadcast({'type': 'sfx', 'kind': 'end'}); await room.broadcast()
            elif act == 'offer_draw' and room and room.phase == 'play' and not room.game_over:
                other = 'guest' if role == 'host' else 'host'
                if room.sockets[other]: await room.sockets[other].send_text(json.dumps({'type': 'draw_offer'}))
            elif act == 'accept_draw' and room and room.phase == 'play' and not room.game_over:
                room.game_over, room.over_txt = True, "НИЧЬЯ ПО СОГЛАШЕНИЮ!"
                await room.broadcast({'type': 'sfx', 'kind': 'end'}); await room.broadcast()
            elif act == 'timeout' and room and room.phase == 'play' and not room.game_over:
                room.tick()
                if room.game_over: await room.broadcast({'type': 'sfx', 'kind': 'end'}); await room.broadcast()
            elif act == 'rematch' and room:
                if room.mode == 'bot': room.saved[room.guest_col] = list(gen_bot_rows(room.guest_col, room.diff))
                room.reset_state(); room.phase = 'play'; room.snap(); await room.broadcast()
                if room.mode == 'bot' and room.turn == room.guest_col: asyncio.create_task(run_bot_turn(room))
    except WebSocketDisconnect:
        if room and role: room.sockets[role] = None

async def run_bot_turn(room):
    await asyncio.sleep(0.2)
    if room.game_over or room.turn != room.guest_col: return
    mv = await asyncio.to_thread(compute_best_move, [r[:] for r in room.board], room.guest_col, room.diff, room.ep, room.km.copy(), {k: v.copy() for k, v in room.rm.items()}, room.ecd.copy())
    if mv and not room.game_over and room.turn == room.guest_col:
        sfx = room.apply_move(*mv, 'Q')
        if sfx: await room.broadcast({'type': 'sfx', 'kind': sfx}); await room.broadcast()

if __name__ == "__main__":
    import os
    uvicorn.run(app, host="0.0.0.0", port=int(os.environ.get("PORT", 8000)))

    uvicorn.run(app, host="0.0.0.0", port=8000)

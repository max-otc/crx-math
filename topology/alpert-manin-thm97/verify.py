#!/usr/bin/env python3
"""
Exact verification for unordered hard disks in an infinite strip ucell(n, w).
Verifies:
1. d^2 = 0 for the Alpert-Manin cellular chain complex ucel(n, w).
2. Refutation of Alpert-Manin (Geom. Topol. 28, 2024, Sec 9.2, Thm 9.7 / arXiv:2107.04574v2 lines 3183-3199)
   at (n, w, p) = (6, 4, 3), (6, 5, 3), (6, 6, 3), and (10, 8, 5), (10, 9, 5), (10, 10, 5),
   plus explicit integral Bockstein cycles beta_{p,1} = (1/p) * del(o^{2p}) mod p.
3. Exact match of the closed-form rational Q-Poincare series P_{w,Q}(x,t) and exact binomial
   formula against direct exact Q-boundary-matrix homology ranks (w=2..8, n=1..10).
4. Exact match of the Anick resolution of the truncated divided-power monomial algebra
   A_{w,p} = F_p[e, u_0, ..., u_l] / (e^2, u_k^p, wt > w) against direct F_p-boundary-matrix
   homology ranks across 396 (n, w, p) triples (w=2..10, n<=12 for p=2,3 and n<=10 for p=5,7).
"""
import math
from fractions import Fraction

def boundary_block(m):
    res = []
    for k in range(1, m):
        r = m - k
        if k % 2 == 1 and r % 2 == 1:
            continue
        if m % 2 == 0 and k % 2 == 0:
            c = math.comb(m // 2, k // 2)
        elif m % 2 == 1 and k % 2 == 0:
            c = math.comb((m - 1) // 2, k // 2)
        elif m % 2 == 1 and k % 2 == 1:
            c = -math.comb((m - 1) // 2, (k - 1) // 2)
        else:
            continue
        if c != 0:
            res.append((c, (k, r)))
    return res

BB_CACHE = {}
def boundary_cell(cell, p=0):
    out = {}
    deg_prefix = 0
    for i, m in enumerate(cell):
        sign = -1 if (deg_prefix % 2 == 1) else 1
        bb = BB_CACHE.get(m)
        if bb is None:
            bb = boundary_block(m)
            BB_CACHE[m] = bb
        for coeff, (a, b) in bb:
            val = sign * coeff
            if p > 0:
                val %= p
            if val != 0:
                nc = cell[:i] + (a, b) + cell[i+1:]
                nv = out.get(nc, 0) + val
                if p > 0:
                    nv %= p
                out[nc] = nv
        deg_prefix += (m - 1)
    return {k: v for k, v in out.items() if v != 0}

def cells_ucel(n, w):
    res = []
    def gen(rem, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for x in range(1, min(w, rem) + 1):
            cur.append(x)
            gen(rem - x, cur)
            cur.pop()
    gen(n, [])
    return res

def sparse_rank_Q(cols_dicts):
    pivots = {}
    rank = 0
    for col in cols_dicts:
        cur = {r: Fraction(v) for r, v in col.items() if v != 0}
        while cur:
            r = min(cur.keys())
            if r in pivots:
                fac = cur[r]
                pv = pivots[r]
                for k, v in pv.items():
                    nv = cur.get(k, Fraction(0)) - fac * v
                    if nv == 0:
                        cur.pop(k, None)
                    else:
                        cur[k] = nv
            else:
                inv = Fraction(1) / cur[r]
                pivots[r] = {k: v * inv for k, v in cur.items()}
                rank += 1
                break
    return rank

def sparse_rank_fp(cols_dicts, p):
    pivots = {}
    rank = 0
    for col in cols_dicts:
        cur = {r: v % p for r, v in col.items() if v % p != 0}
        while cur:
            r = min(cur.keys())
            if r in pivots:
                fac = cur[r]
                pv = pivots[r]
                for k, v in pv.items():
                    nv = (cur.get(k, 0) - fac * v) % p
                    if nv == 0:
                        cur.pop(k, None)
                    else:
                        cur[k] = nv
            else:
                inv = pow(cur[r], p - 2, p)
                pivots[r] = {k: (v * inv) % p for k, v in cur.items()}
                rank += 1
                break
    return rank

def betti_direct(n, w, p=0):
    cs = cells_ucel(n, w)
    by_d = {}
    for c in cs:
        by_d.setdefault(sum(x - 1 for x in c), []).append(c)
    maxd = max(by_d.keys())
    ranks = {}
    for d in range(1, maxd + 1):
        cols = by_d.get(d, [])
        rows = by_d.get(d - 1, [])
        ridx = {c: i for i, c in enumerate(rows)}
        col_dicts = []
        for c in cols:
            cd = {ridx[nc]: v for nc, v in boundary_cell(c, p).items() if nc in ridx and v != 0}
            if cd:
                col_dicts.append(cd)
        ranks[d] = sparse_rank_Q(col_dicts) if p == 0 else sparse_rank_fp(col_dicts, p)
    return {
        d: len(by_d.get(d, [])) - ranks.get(d, 0) - ranks.get(d + 1, 0)
        for d in range(maxd + 1)
        if len(by_d.get(d, [])) - ranks.get(d, 0) - ranks.get(d + 1, 0) > 0
    }

def betti_Q_closed(n, w, j):
    if w == 2:
        return math.comb(n - j, j) if 0 <= 2 * j <= n else 0
    if w == 3:
        return 1 if 0 <= 2 * j <= n else 0
    if w % 2 == 1:
        q, r = divmod(j, w - 1)
        if r == 0 and n >= q * (w + 1):
            return 1
        if r == 1 and n >= q * (w + 1) + 2:
            return 1
        return 0
    # w >= 4 even
    def coeff(N, J):
        if N < 0 or J < 0:
            return 0
        tot = 0
        # (w-1)*b + w*c = J
        for c in range(J // w + 1):
            rem = J - w * c
            if rem % (w - 1) != 0:
                continue
            b = rem // (w - 1)
            a = N - (w + 1) * b - (w + 2) * c
            if a >= 0:
                tot += math.factorial(a + b + c) // (math.factorial(a) * math.factorial(b) * math.factorial(c))
        return tot
    return coeff(n, j) + coeff(n - 2, j - 1)

def is_pow_p(x, p):
    if x < 1:
        return False
    while x % p == 0:
        x //= p
    return x == 1

def am_published_fp_critical(n, w, p):
    """Exact implementation of Alpert-Manin (2024) Sec 9.2 / Thm 9.7 published rule (arXiv v2 lines 3183-3199)."""
    by_d = {}
    for cur in cells_ucel(n, w):
        i = 0
        ok = True
        while i < len(cur):
            if i + 1 < len(cur):
                a, b = cur[i], cur[i+1]
                is_lf = False
                if a == 1 and b >= 2 and b % 2 == 0:
                    is_lf = True
                elif a % 2 == 0 and a >= 2 and is_pow_p(a // 2, p) and b > 0 and b % a == 0:
                    m = (b // a) + 1
                    if m % p != 0:
                        is_lf = True
                if is_lf:
                    if a + b <= w:
                        ok = False
                        break
                    i += 2
                    continue
            a = cur[i]
            if not (a == 1 or (a % 2 == 0 and is_pow_p(a // 2, p))):
                ok = False
                break
            i += 1
        if ok:
            d = sum(x - 1 for x in cur)
            by_d[d] = by_d.get(d, 0) + 1
    return by_d

def leading_monomials(w, p):
    wts = [1]
    k = 0
    while 2 * (p ** k) <= w:
        wts.append(2 * (p ** k))
        k += 1
    nv = len(wts)
    forb = [(j, i) for j in range(nv) for i in range(j)]
    min_inc = []
    q = [(i,) for i in range(nv)]
    while q:
        word = q.pop(0)
        exps = [0] * nv
        for x in word:
            exps[x] += 1
        wt = sum(exps[i] * wts[i] for i in range(nv))
        van = (exps[0] >= 2) or any(exps[i] >= p for i in range(1, nv)) or (wt > w)
        if van:
            e2 = [0] * nv
            for x in word[1:]:
                e2[x] += 1
            wt2 = sum(e2[i] * wts[i] for i in range(nv))
            van2 = (e2[0] >= 2) or any(e2[i] >= p for i in range(1, nv)) or (wt2 > w)
            if not van2:
                min_inc.append(word)
        else:
            for nxt in range(word[-1], nv):
                q.append(word + (nxt,))
    return wts, forb + min_inc

def anick_betti(n, w, p):
    wts, G = leading_monomials(w, p)
    G_set = set(G)
    max_g = max(len(g) for g in G) if G else 1
    def contains_G(word):
        L = len(word)
        for i in range(L):
            for l in range(1, min(max_g, L - i) + 1):
                if word[i:i+l] in G_set:
                    return True
        return False
    valid_words = []
    def gen_vw(word, cur_wt):
        if word:
            valid_words.append(word)
        start = word[-1] if word else 0
        for nxt in range(start, len(wts)):
            nw = word + (nxt,)
            nwt = cur_wt + wts[nxt]
            if nwt <= w and not contains_G(nw):
                gen_vw(nw, nwt)
    gen_vw((), 0)
    trans = {}
    for u in valid_words:
        cand_vs = set()
        for g in G:
            for s in range(1, len(g)):
                if len(u) >= s and u[-s:] == g[:s]:
                    cand_vs.add(g[s:])
        trans[u] = [v for v in cand_vs if not contains_G(v) and not contains_G(u + v[:-1])]
    dp = {((i,), wts[i], 1): 1 for i in range(len(wts)) if wts[i] <= n}
    counts = {}
    for wt in range(1, n + 1):
        for (u, cw, k), c in list(dp.items()):
            if cw != wt:
                continue
            counts[(wt, wt - k)] = counts.get((wt, wt - k), 0) + c
            for v in trans[u]:
                vw = sum(wts[x] for x in v)
                if wt + vw <= n:
                    dp[(v, wt + vw, k + 1)] = dp.get((v, wt + vw, k + 1), 0) + c
    return {d: c for (cw, d), c in counts.items() if cw == n and c > 0}

def verify_bockstein(p):
    """Verify beta_{p,1} = (1/p) * del(o^{2p}) is an integral cycle with max block 2(p-1) and non-zero mod p."""
    cycle = {}
    for j in range(1, p):
        c = math.comb(p, j) // p
        assert math.comb(p, j) % p == 0
        assert c % p != 0
        cycle[(2 * j, 2 * (p - j))] = c
    # Compute integral boundary
    bd = {}
    for cell, mult in cycle.items():
        for nc, v in boundary_cell(cell, 0).items():
            bd[nc] = bd.get(nc, 0) + mult * v
    bd = {k: v for k, v in bd.items() if v != 0}
    assert not bd, f"Bockstein beta_{p},1 not a cycle: {bd}"
    return cycle

def main():
    # 1. Verify d^2 = 0 on ucel(8, 8)
    for c in cells_ucel(8, 8):
        d1 = boundary_cell(c, 0)
        d2 = {}
        for c1, v1 in d1.items():
            for c2, v2 in boundary_cell(c1, 0).items():
                d2[c2] = d2.get(c2, 0) + v1 * v2
        assert all(v == 0 for v in d2.values()), f"d^2 != 0 on {c}"
    print("[PASS] 1. d^2 = 0 verified on all 128 cells of ucel(8, 8).")

    # 2. Verify Bockstein cycles beta_{p,1} for p = 3, 5, 7, 11
    for p in [3, 5, 7, 11]:
        cyc = verify_bockstein(p)
        assert max(max(cell) for cell in cyc) == 2 * (p - 1)
    print("[PASS] 2. Integral Bockstein cycles beta_{p,1} verified for p = 3, 5, 7, 11.")

    # 3. Refutation of Alpert-Manin (2024) Sec 9.2 / Thm 9.7
    refutations = [
        (6, 4, 3, 4), (6, 5, 3, 4), (6, 6, 3, 4),
        (10, 8, 5, 8), (10, 9, 5, 8), (10, 10, 5, 8),
    ]
    for n, w, p, deg in refutations:
        dt = betti_direct(n, w, p)
        dam = am_published_fp_critical(n, w, p)
        dan = anick_betti(n, w, p)
        assert dt.get(deg, 0) >= 1, f"Expected nonzero beta_{deg} at {(n,w,p)}"
        assert dam.get(deg, 0) == 0, f"Expected AM published = 0 at {(n,w,p)}"
        assert dt == dan, f"Anick mismatch at {(n,w,p)}"
        print(f"  [REFUTATION] (n={n}, w={w}, p={p}): true beta_{deg}={dt[deg]}, AM_2024={dam.get(deg,0)}, Anick={dan[deg]}")
    print("[PASS] 3. Alpert-Manin (2024) Thm 9.7 (Sec 9.2) refuted on 6 explicit (n,w,p) instances.")

    # 4. Closed-form Q-Poincare series & exact binomial formula (w=2..8, n=1..10)
    q_cases = 0
    for w in range(2, 9):
        for n in range(1, 11):
            dt = betti_direct(n, w, 0)
            df = {j: betti_Q_closed(n, w, j) for j in range(n) if betti_Q_closed(n, w, j) > 0}
            assert dt == df, f"Q mismatch at w={w}, n={n}: {dt} vs {df}"
            q_cases += 1
    print(f"[PASS] 4. Closed-form rational P_{{w,Q}}(x,t) & exact binomial formula verified on {q_cases} (n,w) pairs.")

    # 5. Anick resolution of A_{w,p} against direct F_p homology ranks
    fp_cases = 0
    for p in [2, 3, 5, 7]:
        for w in range(2, 11):
            max_n = 12 if p in (2, 3) else 10
            for n in range(1, max_n + 1):
                dt = betti_direct(n, w, p)
                da = anick_betti(n, w, p)
                assert dt == da, f"Anick F_p mismatch at {(n,w,p)}: {dt} vs {da}"
                fp_cases += 1
    print(f"[PASS] 5. Anick resolution of A_{{w,p}} matched direct F_p homology on {fp_cases}/{fp_cases} triples (0 mismatches).")

if __name__ == "__main__":
    main()

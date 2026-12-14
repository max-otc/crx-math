#!/usr/bin/env python3
"""
Computer check for the note "Homology of Hard Spheres in a Narrow Cylinder" (2 <= D < 1 + 2/sqrt(3)).
Python 3.8 or later, standard library only. Run: python3 verify.py (about 0.2 s). One PASS line per check:

1. Ordered model C_3^eq(n), n = 2, 3, 4: d^2 = 0 over Z; Betti numbers over F_101 and F_2 equal
   (1, 0, 1), (1, 1, 6) and (1, 7, 24, 0, 6).
2. Unordered model U_3(n), the weight-n part of T(1, a, b) with d(b) = 2a, n = 1, ..., 8:
   - d^2 = 0, and (d h + h d)(w) = 2w over Z on every word w other than 1^n;
   - acyclic over F_3, F_5 and F_101;
   - F_2 Betti numbers equal the coefficients of 1 / (1 - x - x^2 t - x^2 t^2); their total is (2^{n+1} + (-1)^n)/3;
   - F_2 Betti numbers equal r_{n,j} + r_{n,j-1} (Universal Coefficient split for pure Z/2 torsion), with r_{n,j}
     the coefficients of x^2 t / ((1 - x)(1 - x - x^2 t - x^2 t^2)).
3. Control: with d(b) = 3a, the identity d h + h d = 2 fails on the word ab.

The vertical-gap identity (Lemma 3 of the note) is checked in HardSpheresCylinder.lean, not here.
"""
import math, itertools

def fp_rank(rows, p):
    pivs = {}
    for r in rows:
        x = {c: v % p for c, v in r.items() if v % p != 0}
        while x:
            c = min(x.keys())
            if c in pivs:
                fac = x[c]
                for pc, pv in pivs[c].items():
                    nv = (x.get(pc, 0) - fac * pv) % p
                    if nv == 0: x.pop(pc, None)
                    else: x[pc] = nv
            else:
                inv = pow(x[c], p - 2, p)
                pivs[c] = {k: (v * inv) % p for k, v in x.items()}
                break
    return len(pivs)

def build_C3_eq(n):
    cb = {}
    def gen(rem_set, cur, deg):
        if not rem_set:
            cb.setdefault(deg, []).append(tuple(cur))
            return
        rem = sorted(rem_set)
        for i in rem:
            gen(rem_set - {i}, cur + [('1', i)], deg)
        for idx_i, i in enumerate(rem):
            for j in rem[idx_i+1:]:
                nxt = rem_set - {i, j}
                for sgn in (1, -1):
                    gen(nxt, cur + [('I', i, j, sgn)], deg + 1)
                    gen(nxt, cur + [('E', i, j, sgn)], deg + 2)
    gen(set(range(n)), [], 0)
    return cb

def bd_C3(cell):
    out = {}
    deg_b = 0
    for idx, blk in enumerate(cell):
        kind = blk[0]
        k = -1 if deg_b % 2 == 1 else 1
        if kind == 'I':
            _, i, j, sgn = blk
            c1 = cell[:idx] + (('1', j), ('1', i)) + cell[idx+1:]
            c0 = cell[:idx] + (('1', i), ('1', j)) + cell[idx+1:]
            out[c1] = out.get(c1, 0) + k
            out[c0] = out.get(c0, 0) - k
            deg_b += 1
        elif kind == 'E':
            _, i, j, sgn = blk
            cp = cell[:idx] + (('I', i, j, sgn),) + cell[idx+1:]
            cm = cell[:idx] + (('I', i, j, -sgn),) + cell[idx+1:]
            out[cp] = out.get(cp, 0) + k
            out[cm] = out.get(cm, 0) - k
            deg_b += 2
    return {c: v for c, v in out.items() if v != 0}

def build_U3(n):
    cb = {}
    def gen(rem, cur, deg):
        if rem == 0: cb.setdefault(deg, []).append(tuple(cur)); return
        gen(rem - 1, cur + ['1'], deg)
        if rem >= 2:
            gen(rem - 2, cur + ['a'], deg + 1)
            gen(rem - 2, cur + ['b'], deg + 2)
    gen(n, [], 0)
    return cb

def d_U3(word, coeff_b=2):
    out = {}
    deg_b = 0
    for i, ch in enumerate(word):
        if ch == 'a': deg_b += 1
        elif ch == 'b':
            sgn = -1 if deg_b % 2 == 1 else 1
            f = word[:i] + ('a',) + word[i+1:]
            out[f] = out.get(f, 0) + coeff_b * sgn
            deg_b += 2
    return {k: v for k, v in out.items() if v != 0}

def h_U3(word):
    for i, ch in enumerate(word):
        if ch == '1': continue
        if ch == 'a': return {word[:i] + ('b',) + word[i+1:]: 1}
        if ch == 'b': return {}
    return {}

def apply_lin(fn, vec):
    out = {}
    for w, c in vec.items():
        for w2, c2 in fn(w).items():
            out[w2] = out.get(w2, 0) + c * c2
    return {k: v for k, v in out.items() if v != 0}

def main():
    # 1. Exact ordered C_3^eq(n) verification for n = 2, 3, 4
    expected_ord = {2: [1, 0, 1], 3: [1, 1, 6], 4: [1, 7, 24, 0, 6]}
    for n, exp in expected_ord.items():
        cb = build_C3_eq(n)
        idx = {d: {c: i for i, c in enumerate(cs)} for d, cs in cb.items()}
        maxd = max(cb)
        for d in range(2, maxd + 1):
            for c in cb[d]:
                d2 = {}
                for f1, v1 in bd_C3(c).items():
                    for f2, v2 in bd_C3(f1).items():
                        d2[f2] = d2.get(f2, 0) + v1 * v2
                assert all(v == 0 for v in d2.values())
        for p in [101, 2]:
            ranks = {0: 0}
            for d in range(1, maxd + 1):
                prev = idx[d - 1]
                rows = [{prev[f]: v % p for f, v in bd_C3(c).items() if v % p != 0} for c in cb[d]]
                ranks[d] = fp_rank(rows, p)
            betti = [len(cb.get(d, [])) - ranks.get(d, 0) - ranks.get(d+1, 0) for d in range(maxd + 1)]
            assert betti == exp, f"n={n}, p={p}: {betti} != {exp}"
    print("[PASS] 1. Ordered C_3^eq(n) (n=2,3,4): d^2=0 over Z and exact Betti [1,0,1], [1,1,6], [1,7,24,0,6] verified.")

    # 2. Exact unordered U_3(n) verification for n = 1..8
    # Precompute generating-function coefficients of 1/(1 - x - x^2 t - x^2 t^2) and x^2 t / ((1-x)(1-x-x^2 t-x^2 t^2))
    Nmax = 8
    gf_f2 = [[0]*(Nmax + 1) for _ in range(Nmax + 1)]
    gf_f2[0][0] = 1
    for n in range(1, Nmax + 1):
        for j in range(n + 1):
            v = gf_f2[n-1][j]
            if n >= 2 and j >= 1: v += gf_f2[n-2][j-1]
            if n >= 2 and j >= 2: v += gf_f2[n-2][j-2]
            gf_f2[n][j] = v
    # r_{n, j}: coefficient of x^n t^j in x^2 t / ((1-x)(1-x-x^2 t-x^2 t^2))
    gf_tor = [[0]*(Nmax + 1) for _ in range(Nmax + 1)]
    for n in range(2, Nmax + 1):
        for j in range(1, n + 1):
            # sum_{m=0}^{n-2} gf_f2[m][j-1]
            gf_tor[n][j] = sum(gf_f2[m][j-1] for m in range(n - 1))

    for n in range(1, Nmax + 1):
        cb = build_U3(n)
        idx = {d: {c: i for i, c in enumerate(cs)} for d, cs in cb.items()}
        maxd = max(cb)
        # Check d^2 = 0 and (d h + h d)(w) = 2w for every basis word w != 1^n
        for d, cs in cb.items():
            for w in cs:
                d2 = apply_lin(d_U3, d_U3(w))
                assert not d2, f"d^2 != 0 on {w}"
                if any(ch != '1' for ch in w):
                    dh = apply_lin(d_U3, h_U3(w))
                    hd = apply_lin(h_U3, d_U3(w))
                    comb = {}
                    for k, v in dh.items(): comb[k] = comb.get(k, 0) + v
                    for k, v in hd.items(): comb[k] = comb.get(k, 0) + v
                    comb = {k: v for k, v in comb.items() if v != 0}
                    assert comb == {w: 2}, f"Homotopy failed on {w}: {comb}"
        # Check acyclicity over F_3, F_5, F_101 and exact F_2 Betti + Jacobsthal + UCT torsion ranks
        for p in [3, 5, 101, 2]:
            ranks = {0: 0}
            for d in range(1, maxd + 1):
                prev = idx[d - 1]
                rows = [{prev[f]: v % p for f, v in d_U3(w).items() if v % p != 0} for w in cb[d]]
                ranks[d] = fp_rank(rows, p)
            betti = [len(cb.get(d, [])) - ranks.get(d, 0) - ranks.get(d+1, 0) for d in range(maxd + 1)]
            if p != 2:
                assert betti == [1] + [0]*maxd
            else:
                assert betti == gf_f2[n][:maxd + 1]
                assert sum(betti) == (2**(n+1) + (-1)**n) // 3
                # Check UCT pure Z/2 torsion formula: betti[j] == r_{n,j} + r_{n,j-1} for all j >= 1
                for j in range(1, maxd + 1):
                    assert betti[j] == gf_tor[n][j] + gf_tor[n][j-1]
    print("[PASS] 2. Unordered U_3(n) (n=1..8): (dh+hd)=2*id on all non-1^n words; F_3/F_5/F_101 acyclic; F_2 Betti, Jacobsthal totals, and pure Z/2 torsion ranks verified.")

    # 3. Corrupted-certificate rejection: changing d(b)=2a to d(b)=3a breaks (dh+hd)=2w and F_2 vanishing!
    w_test = ('a', 'b')
    dh_bad = apply_lin(lambda w: d_U3(w, coeff_b=3), h_U3(w_test))
    hd_bad = apply_lin(h_U3, d_U3(w_test, coeff_b=3))
    comb_bad = {k: dh_bad.get(k, 0) + hd_bad.get(k, 0) for k in set(dh_bad) | set(hd_bad)}
    assert comb_bad != {w_test: 2}
    print(f"[PASS] 3. Corrupted differential (d(b)=3a) properly rejected: (dh+hd)(a,b)={comb_bad} != 2*(a,b).")

if __name__ == "__main__":
    main()

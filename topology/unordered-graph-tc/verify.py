#!/usr/bin/env python3
"""
Exact checks for NOTE.tex: topological complexity of unordered graph configuration spaces B_k(Gamma).
Run: python3 -I verify.py (Python 3.8+, standard library only, about 11 s). Each PASS line checks:
1.  Abrams complexes UD_k(Gamma^sub): greedy elementary cubical collapses reach a 1-dimensional complex
    with the stated Euler characteristic, for Theta_3 (k=2, sub=2; k=3, sub=2 and sub=3), Theta_4 (k=2, sub=2)
    and K_4 (k=2, sub=1). TC = 2 follows on paper (Farber), not in this script.
2.  UD_3(Theta_4^sub2) = UD_3(K_{2,4}): f = (20, 48, 24), every edge in exactly 2 squares, every vertex link
    one cycle, beta(F_3) = (1, 6, 1), zcl from H^1 zero-divisors = 4 over F_3 and 3 over F_2.
    For m = 3..6: beta(UD_3(K_{2,m}); F_3) = (1, C(m,2), C(m-1,3)).
2b. For m = 4..7, X = UD_3(K_{2,m-1}) in Y = UD_3(K_{2,m}): the relative 2-cycles of (Y, X) over F_101 have
    dimension C(m-2,2), and the integral cycles Sigma_3({2,a,b,w*}) (boundary 0 over Z) span them.
3.  Abrams complexes: Theta_3, k=4, sub=3 over F_3: beta = (1, 3, 1, 0, 0), every H^1 cup is 0, so zcl from
    H^1 classes = 2. K_4, k=3, sub=2: beta(F_5) = (1, 4, 3, 0), 6 of 6 H^1 pair cups nonzero, zcl from H^1
    zero-divisors = 3 over F_5 and over F_2.
4a-4g. Swiatkowski complex of the graph, over F_101 (for Q) and F_2, each value asserted against Table 1:
    Betti numbers; H^1 and H^2 bases; cup H^1 x H^1 -> H^2 (Serre cubical formula, checked to give cocycles
    and to be graded-commutative); exact zcl = longest nonzero product of zero-divisors y(x)1 - 1(x)y, searched
    over all basis classes of H^1 and H^2 (H^{>=3} = 0 is asserted). Rows: B_4(Theta_3), B_3 and B_4 of
    W_4 = K_4 and W_5, B_3(K_5), B_3(K_{3,3}). Wheels: W_AJ (Abel-Jacobi cocycles) has dimension b1 - 1,
    W_AJ cup W_AJ = 0 and x^2 = 0 for every x in H^1, over both fields. Theta_3: H^1 cup H^1 = 0 over both.
    K_5, K_{3,3}: H^1 cup H^1 = 0 over F_101; a nonzero 4-fold zero-divisor product over F_2 (printed).
4h. Must-fail control: B_3(K_5) over F_101 with one cup changed to nonzero; the Table 1 check rejects it.
"""
import itertools, collections, math

def build_subdivided_graph(n_orig, orig_edges, sub):
    next_v = n_orig
    edges = []
    for u, v in orig_edges:
        prev = u
        for _ in range(sub - 1):
            w = next_v; next_v += 1
            edges.append((min(prev, w), max(prev, w)))
            prev = w
        edges.append((min(prev, v), max(prev, v)))
    return next_v, sorted(edges)

def build_UDk(n_verts, edges, k):
    cells_by_dim = {d: [] for d in range(k + 1)}
    def gen_edges(start_idx, cur_edges, used_verts):
        d = len(cur_edges)
        rem_v = [v for v in range(n_verts) if v not in used_verts]
        if k - d <= len(rem_v):
            for vs in itertools.combinations(rem_v, k - d):
                cells_by_dim[d].append((vs, tuple(cur_edges)))
        if d == k:
            return
        for idx in range(start_idx, len(edges)):
            u, v = edges[idx]
            if u not in used_verts and v not in used_verts:
                used_verts.add(u); used_verts.add(v)
                cur_edges.append((u, v))
                gen_edges(idx + 1, cur_edges, used_verts)
                cur_edges.pop()
                used_verts.remove(u); used_verts.remove(v)
    gen_edges(0, [], set())
    for d in cells_by_dim:
        cells_by_dim[d].sort()
    return cells_by_dim

def cubical_faces(cell):
    vs, es = cell
    res = []
    for i, (u, v) in enumerate(es):
        re = es[:i] + es[i+1:]
        res.append((tuple(sorted(vs + (v,))), re))
        res.append((tuple(sorted(vs + (u,))), re))
    return res

def cubical_bd(cell):
    vs, es = cell
    out = {}
    for i, (u, v) in enumerate(es):
        sgn = -1 if (i % 2 == 1) else 1
        re = es[:i] + es[i+1:]
        f_hi = (tuple(sorted(vs + (v,))), re)
        f_lo = (tuple(sorted(vs + (u,))), re)
        out[f_hi] = out.get(f_hi, 0) + sgn
        out[f_lo] = out.get(f_lo, 0) - sgn
    return {k: v for k, v in out.items() if v != 0}

def greedy_collapse(cells_by_dim):
    rem = {d: set(cs) for d, cs in cells_by_dim.items() if cs}
    maxd = max(rem.keys())
    total = 0
    for d in range(maxd, 1, -1):
        while rem.get(d):
            cof = collections.defaultdict(list)
            for c in rem[d]:
                for f in cubical_faces(c):
                    if f in rem[d - 1]:
                        cof[f].append(c)
            free = [f for f, cs in cof.items() if len(cs) == 1]
            if not free:
                break
            used_top = set()
            prog = False
            for f in free:
                c = cof[f][0]
                if c not in used_top:
                    used_top.add(c)
                    rem[d].remove(c)
                    rem[d - 1].remove(f)
                    total += 1
                    prog = True
            if not prog:
                break
    return {d: len(s) for d, s in rem.items() if s}, total

def rref_pivs(rows, p):
    piv = {}
    for row in rows:
        cur = {k: v % p for k, v in row.items() if v % p != 0}
        while cur:
            col = min(cur.keys())
            if col in piv:
                fac = cur[col]; pv = piv[col]
                for k, v in pv.items():
                    nv = (cur.get(k, 0) - fac * v) % p
                    if nv == 0: cur.pop(k, None)
                    else: cur[k] = nv
            else:
                inv = pow(cur[col], p - 2, p)
                piv[col] = {k: (v * inv) % p for k, v in cur.items()}
                break
    for col in sorted(piv.keys(), reverse=True):
        row = piv[col]
        for c2 in list(row.keys()):
            if c2 > col and c2 in piv:
                fac = row[c2]
                for k2, v2 in piv[c2].items():
                    nv = (row.get(k2, 0) - fac * v2) % p
                    if nv == 0: row.pop(k2, None)
                    else: row[k2] = nv
    return piv

def betti_and_cup4_zcl(cells, p):
    maxd = max(d for d, cs in cells.items() if cs)
    idx = {d: {x: i for i, x in enumerate(cells[d])} for d in range(maxd + 1)}
    bd_rows = {}
    ranks = {}
    for d in range(1, maxd + 1):
        bd_rows[d] = [{idx[d-1][f]: v % p for f, v in cubical_bd(x).items() if v % p != 0} for x in cells[d]]
        ranks[d] = len(rref_pivs(bd_rows[d], p))
    betti = [len(cells[d]) - ranks.get(d, 0) - ranks.get(d + 1, 0) for d in range(maxd + 1)]
    b1 = betti[1] if maxd >= 1 else 0
    if maxd < 2 or betti[2] == 0:
        return betti, (2 if b1 >= 2 else (1 if b1 == 1 else 0)), 0
    n1 = len(cells[1])
    piv2 = rref_pivs(bd_rows[2], p)
    ker1 = []
    for fc in [col for col in range(n1) if col not in piv2]:
        vec = {fc: 1}
        for pc, row in piv2.items():
            if fc in row: vec[pc] = (-row[fc]) % p
        ker1.append(vec)
    im0_rows = [{} for _ in range(len(cells[0]))]
    for j, rd in enumerate(bd_rows[1]):
        for i0, v in rd.items(): im0_rows[i0][j] = v
    piv_im0 = rref_pivs(im0_rows, p)
    H1_basis = []
    piv_cur = {k: dict(v) for k, v in piv_im0.items()}
    for vec in ker1:
        cur = dict(vec)
        while cur:
            col = min(cur.keys())
            if col in piv_cur:
                fac = cur[col]; pv = piv_cur[col]
                for k2, v2 in pv.items():
                    nv = (cur.get(k2, 0) - fac * v2) % p
                    if nv == 0: cur.pop(k2, None)
                    else: cur[k2] = nv
            else:
                inv = pow(cur[col], p - 2, p)
                piv_cur[col] = {k2: (v2 * inv) % p for k2, v2 in cur.items()}
                H1_basis.append(vec); break
    assert len(H1_basis) == b1
    im1_rows = [{} for _ in range(n1)]
    for j2, rd in enumerate(bd_rows[2]):
        for i1, v in rd.items(): im1_rows[i1][j2] = v
    piv_im1 = rref_pivs(im1_rows, p)
    def red_H2(vec2):
        cur = {k: v % p for k, v in vec2.items() if v % p != 0}
        out = {}
        while cur:
            col = min(cur.keys())
            if col in piv_im1:
                fac = cur[col]; pv = piv_im1[col]
                for k2, v2 in pv.items():
                    nv = (cur.get(k2, 0) - fac * v2) % p
                    if nv == 0: cur.pop(k2, None)
                    else: cur[k2] = nv
            else:
                out[col] = cur.pop(col)
        return tuple(sorted(out.items()))
    diag2 = [
        (
            idx[1][(tuple(sorted(vs + (e1[0],))), (e0,))],
            idx[1][(tuple(sorted(vs + (e0[1],))), (e1,))],
            idx[1][(tuple(sorted(vs + (e0[0],))), (e1,))],
            idx[1][(tuple(sorted(vs + (e1[1],))), (e0,))],
        )
        for vs, (e0, e1) in cells[2]
    ]
    cup_tab = [[None] * b1 for _ in range(b1)]
    for i in range(b1):
        for j in range(b1):
            res = {}
            for j2, (fA1, fB1, fA2, fB2) in enumerate(diag2):
                v = (H1_basis[i].get(fA1, 0) * H1_basis[j].get(fB1, 0) - H1_basis[i].get(fA2, 0) * H1_basis[j].get(fB2, 0)) % p
                if v != 0: res[j2] = v
            cup_tab[i][j] = red_H2(res)
    nonzero_pairs = sum(1 for i in range(b1) for j in range(i + 1, b1) if cup_tab[i][j])
    all_h2_cols = sorted({col for row in cup_tab for tup in row for col, _ in tup})
    if not all_h2_cols:
        return betti, (2 if b1 >= 2 else 1), 0
    h2_cidx = {col: i for i, col in enumerate(all_h2_cols)}
    ct = [[tuple(dict(cup_tab[i][j]).get(col, 0) % p for col in all_h2_cols) for j in range(b1)] for i in range(b1)]
    zcl = 2
    # Check zcl >= 3
    for a, b, c in itertools.combinations_with_replacement(range(b1), 3):
        comp = {}
        for h1_i, v2, sgn in [(c, ct[a][b], -1), (b, ct[a][c], 1), (a, ct[b][c], -1)]:
            cur = comp.get(h1_i, [0] * len(all_h2_cols))
            for q in range(len(all_h2_cols)):
                cur[q] = (cur[q] + sgn * v2[q]) % p
            comp[h1_i] = cur
        if any(any(v) for v in comp.values()):
            zcl = 3; break
    # Check zcl >= 4
    if zcl == 3:
        for xs in itertools.combinations_with_replacement(range(b1), 4):
            mat = {}
            for L in itertools.combinations(range(4), 2):
                R = tuple(i for i in range(4) if i not in L)
                invs = sum(1 for r in R for l in L if r < l)
                sgn = -1 if (invs % 2 == 1) else 1
                vl = ct[xs[L[0]]][xs[L[1]]]
                vr = ct[xs[R[0]]][xs[R[1]]]
                for i2, vi in enumerate(vl):
                    if vi == 0: continue
                    for j2, vj in enumerate(vr):
                        if vj == 0: continue
                        mat[(i2, j2)] = (mat.get((i2, j2), 0) + sgn * vi * vj) % p
            if any(v != 0 for v in mat.values()):
                zcl = 4; break
    return betti, zcl, nonzero_pairs

# ---------- Check 4: Swiatkowski complex, cohomology ring and exact zcl ----------
def build_swiatkowski(V_ess, edges, k):
    inc = {v: [ei for ei, (a, b) in enumerate(edges) if a == v or b == v] for v in V_ess}
    E = len(edges)
    def comps(tot, parts):
        if parts == 1: yield (tot,); return
        for x in range(tot + 1):
            for rest in comps(tot - x, parts - 1): yield (x,) + rest
    cells = {}
    v_choices = [[('0', 0), ('1', 1)] + [('A', ei) for ei in inc[v]] for v in V_ess]
    for vs in itertools.product(*v_choices):
        used = sum(0 if s[0] == '0' else 1 for s in vs)
        if used > k: continue
        d = sum(1 for s in vs if s[0] == 'A')
        lst = cells.setdefault(d, [])
        for ew in comps(k - used, E): lst.append((vs, ew))
    idx = {d: {c: i for i, c in enumerate(cs)} for d, cs in cells.items()}
    return cells, idx

def sw_face(c, vi, side):
    vs, ew = c; ei = vs[vi][1]
    if side == 0: return (vs[:vi] + (('1', 1),) + vs[vi+1:], ew)
    return (vs[:vi] + (('0', 0),) + vs[vi+1:], ew[:ei] + (ew[ei] + 1,) + ew[ei+1:])

def sw_bd_rows(cells, idx, d, p):
    """Rows of the boundary d -> d-1: d = sum_pos (-1)^pos (face at side 1 - face at side 0)."""
    prev = idx[d - 1]; rows = []
    for c in cells[d]:
        axes = [vi for vi, st in enumerate(c[0]) if st[0] == 'A']
        r = {}
        for pos, vi in enumerate(axes):
            sgn = 1 if pos % 2 == 0 else -1
            f1 = prev[sw_face(c, vi, 1)]; f0 = prev[sw_face(c, vi, 0)]
            r[f1] = (r.get(f1, 0) + sgn) % p; r[f0] = (r.get(f0, 0) - sgn) % p
        rows.append({col: val for col, val in r.items() if val})
    return rows

def transpose(rows, ncols):
    cols = [{} for _ in range(ncols)]
    for i, r in enumerate(rows):
        for j, v in r.items(): cols[j][i] = v
    return cols

def kernel_basis(rows, ncols, p):
    """Basis of {z in F_p^ncols : r . z = 0 for every row r}."""
    piv = rref_pivs(rows, p)
    colmap = collections.defaultdict(list)
    for pc, row in piv.items():
        for col, v in row.items():
            if col != pc: colmap[col].append((pc, v))
    out = []
    for fc in range(ncols):
        if fc in piv: continue
        z = {fc: 1}
        for pc, v in colmap[fc]: z[pc] = (-v) % p
        out.append(z)
    return out

class Span:
    """Echelon basis of a subspace of F_p^n. Rows added with a tag carry coordinates:
    every stored row is congruent, modulo the untagged rows, to the tagged combination it records."""
    def __init__(self, p): self.p = p; self.piv = {}
    def reduce(self, vec):
        p = self.p
        cur = {k: v % p for k, v in vec.items() if v % p}
        comb = {}
        while cur:
            col = min(cur)
            if col not in self.piv: break
            row, rc = self.piv[col]; fac = cur[col]
            for k2, v2 in row.items():
                nv = (cur.get(k2, 0) - fac * v2) % p
                if nv: cur[k2] = nv
                else: cur.pop(k2, None)
            for k2, v2 in rc.items():
                comb[k2] = (comb.get(k2, 0) + fac * v2) % p
        return cur, {k2: v2 for k2, v2 in comb.items() if v2}
    def add(self, vec, tag=None):
        cur, comb = self.reduce(vec)
        if not cur: return False
        p = self.p; col = min(cur); inv = pow(cur[col], p - 2, p)
        rc = {k2: (-v2) % p for k2, v2 in comb.items()}
        if tag is not None: rc[tag] = (rc.get(tag, 0) + 1) % p
        self.piv[col] = ({k2: v2 * inv % p for k2, v2 in cur.items()},
                         {k2: v2 * inv % p for k2, v2 in rc.items() if v2 * inv % p})
        return True

def sw_ring(V, E, k, p, non_tree=()):
    """Betti numbers over F_p, an H^1 basis, an H^2 basis and the cup product H^1 x H^1 -> H^2
    (in H^2 coordinates) of the Swiatkowski complex of the graph (V, E) with k particles.
    non_tree: edges whose Abel-Jacobi 1-cocycles span W_AJ."""
    cells, idx = build_swiatkowski(V, E, k)
    top = max(cells)
    n = [len(cells.get(d, [])) for d in range(top + 1)]
    bd = {d: sw_bd_rows(cells, idx, d, p) for d in range(1, top + 1)}
    rk = {d: len(rref_pivs(bd[d], p)) for d in bd}
    betti = [n[d] - rk.get(d, 0) - rk.get(d + 1, 0) for d in range(top + 1)] + [0] * (k - top)
    assert all(b == 0 for b in betti[3:]), betti  # H^{>=3} = 0, so the ring is F + H^1 + H^2
    b1, b2 = betti[1], betti[2]
    def is_cocycle1(z):
        return all(sum(r.get(j, 0) * v for j, v in z.items()) % p == 0 for r in bd[2])
    # Abel-Jacobi cocycles: one per non-tree edge e = (u, w), the indicator of half-edge cells (u, e)
    aj = []
    for ei in non_tree:
        u = E[ei][0]
        aj.append({i: 1 for i, c in enumerate(cells[1])
                   if any(st == ('A', ei) and V[vi] == u for vi, st in enumerate(c[0]))})
    assert all(is_cocycle1(z) for z in aj)
    # H^1 = Z^1 / B^1: AJ classes first, then kernel vectors, until b1 classes are independent mod B^1
    S1 = Span(p)
    for v in transpose(bd[1], n[0]): S1.add(v)            # B^1 = image of delta_0
    H1 = [z for z in aj if S1.add(z)]
    dim_aj = len(H1)
    for z in kernel_basis(bd[2], n[1], p):                 # Z^1 = ker delta_1
        if len(H1) == b1: break
        if S1.add(z): H1.append(z)
    assert len(H1) == b1
    # H^2 = Z^2 / B^2 with coordinates
    S2 = Span(p)
    for v in transpose(bd[2], n[1]): S2.add(v)            # B^2 = image of delta_1
    Z2 = kernel_basis(bd[3], n[2], p) if 3 in bd else [{j: 1} for j in range(n[2])]
    H2 = []
    for z in Z2:
        if len(H2) == b2: break
        if S2.add(z, tag=len(H2)): H2.append(z)
    assert len(H2) == b2
    sq = []
    for c in cells.get(2, []):
        v1, v2 = [vi for vi, st in enumerate(c[0]) if st[0] == 'A']
        sq.append((idx[1][sw_face(c, v2, 0)], idx[1][sw_face(c, v1, 1)],
                   idx[1][sw_face(c, v1, 0)], idx[1][sw_face(c, v2, 1)]))
    def cup11(a, b):
        """Serre cubical cup product of 1-cochains on each square."""
        res = {}
        for f_i, (f1, b2_, f2, b1_) in enumerate(sq):
            val = (a.get(f1, 0) * b.get(b2_, 0) - a.get(f2, 0) * b.get(b1_, 0)) % p
            if val: res[f_i] = val
        return res
    def h2(cochain):
        cur, comb = S2.reduce(cochain)
        assert not cur, "cup product of cocycles is not a cocycle"
        return comb
    mul = {(i, j): h2(cup11(H1[i], H1[j])) for i in range(b1) for j in range(b1)}
    aj_iso = all(not h2(cup11(a, b)) for a in aj for b in aj)
    return {"p": p, "betti": betti, "b1": b1, "b2": b2, "mul": mul, "dim_aj": dim_aj, "aj_iso": aj_iso}

def ring_zcl(R):
    """Exact zero-divisor cup-length of A = F_p + H^1 + H^2 (H^{>=3} = 0) with product table R['mul'].
    zcl = longest nonzero product of zero-divisors y x 1 - 1 x y in A (x) A. Such a product is multilinear,
    so it suffices to try basis classes y; zero-divisors commute up to sign, so multisets suffice.
    Depth-first over multisets of basis classes, pruned at a zero prefix and at total degree > 4."""
    p, b1, b2, mul = R["p"], R["b1"], R["b2"], R["mul"]
    one = (0, 0)
    def m(x, y):
        if x == one: return {y: 1}
        if y == one: return {x: 1}
        if x[0] == 1 and y[0] == 1: return {(2, kk): v for kk, v in mul[(x[1], y[1])].items()}
        return {}
    def tmul(T, U):
        out = {}
        for (x, y), c in T.items():
            for (x2, y2), c2 in U.items():
                L = m(x, x2)
                if not L: continue
                R_ = m(y, y2)
                s = -1 if (y[0] * x2[0]) % 2 else 1
                for l, lv in L.items():
                    for r, rv in R_.items():
                        out[(l, r)] = (out.get((l, r), 0) + s * c * c2 * lv * rv) % p
        return {kk: v for kk, v in out.items() if v}
    gens = [(1, i) for i in range(b1)] + [(2, i) for i in range(b2)]
    best = [0, ()]
    def dfs(start, T, d, word):
        for gi in range(start, len(gens)):
            g = gens[gi]
            if d + g[0] > 4: break
            T2 = tmul(T, {(g, one): 1, (one, g): p - 1})
            if T2:
                if len(word) + 1 > best[0]: best[0], best[1] = len(word) + 1, word + (g,)
                dfs(gi, T2, d + g[0], word + (g,))
    dfs(0, {(one, one): 1}, 0, ())
    return best[0], best[1]

def ring_facts(R):
    """Derived ring facts: graded commutativity, x^2 = 0 on H^1, H^1 cup H^1 = 0, zcl and its witness."""
    p, b1, mul = R["p"], R["b1"], R["mul"]
    neg = lambda v: {kk: (-x) % p for kk, x in v.items() if x % p}
    comm = all(mul[(i, j)] == neg(mul[(j, i)]) for i in range(b1) for j in range(b1))
    sq0 = comm and all(not mul[(i, i)] for i in range(b1))  # x^2 = sum l_i^2 e_i^2 + sum_{i<j} l_i l_j (e_i e_j + e_j e_i)
    cup0 = all(not v for v in mul.values())
    z, wit = ring_zcl(R)
    return {"comm": comm, "sq0": sq0, "cup0": cup0, "zcl": z, "wit": wit}

def table1_check(row, R101, R2):
    """Assert every Table 1 value of one row against the computed rings; return the computed facts."""
    name, exp_bq, exp_b2, exp_zq, exp_z2, kind = row
    F101, F2 = ring_facts(R101), ring_facts(R2)
    assert R101["betti"] == exp_bq, f"{name}: beta(F_101) {R101['betti']} != Table 1 {exp_bq}"
    assert R2["betti"] == exp_b2, f"{name}: beta(F_2) {R2['betti']} != Table 1 {exp_b2}"
    assert F101["zcl"] == exp_zq, f"{name}: computed zcl(F_101) = {F101['zcl']} != Table 1 value {exp_zq}"
    assert F2["zcl"] == exp_z2, f"{name}: computed zcl(F_2) = {F2['zcl']} != Table 1 value {exp_z2}"
    assert F101["comm"] and F2["comm"], f"{name}: cup product not graded-commutative on H^1"
    if kind == "wheel":
        for R, F in ((R101, F101), (R2, F2)):
            assert R["dim_aj"] == R["b1"] - 1, f"{name}: dim W_AJ = {R['dim_aj']} over F_{R['p']}"
            assert R["aj_iso"], f"{name}: W_AJ not isotropic over F_{R['p']}"
            assert F["sq0"], f"{name}: x^2 != 0 for some x in H^1 over F_{R['p']}"
    else:  # "cup0": H^1 cup H^1 = 0 over F_101; Theta_3 also over F_2
        assert F101["cup0"], f"{name}: H^1 cup H^1 != 0 over F_101"
        if kind == "cup0-both": assert F2["cup0"], f"{name}: H^1 cup H^1 != 0 over F_2"
    return F101, F2


def main():
    # 1. Exact 1D collapses (TC = 2)
    collapse_targets = [
        ("Theta_3 k=2 (sub=2)", 2, [(0,1)]*3, 2, 2, -2),
        ("Theta_3 k=3 (sub=2)", 2, [(0,1)]*3, 3, 2, -2),
        ("Theta_3 k=3 (sub=3)", 2, [(0,1)]*3, 3, 3, -2),
        ("Theta_4 k=2 (sub=2)", 2, [(0,1)]*4, 2, 2, -5),
        ("K_4 k=2 (sub=1)",     4, list(itertools.combinations(range(4), 2)), 2, 1, -3),
    ]
    for name, n_o, oe, k, sub, exp_chi in collapse_targets:
        nv, es = build_subdivided_graph(n_o, oe, sub)
        rem, nc = greedy_collapse(build_UDk(nv, es, k))
        assert set(rem.keys()) == {0, 1}, f"{name} did not collapse to 1D: {rem}"
        assert rem[0] - rem[1] == exp_chi
    print("[PASS] 1. Exact elementary cubical collapses to 1D graphs verified (TC = 2) for Theta_3 (k=2,3), Theta_4 (k=2), K_4 (k=2).")

    # 2. UD_3(Theta_4^sub2) = closed orientable surface Sigma_3, and Betti series for m=3..6
    nv4, es4 = build_subdivided_graph(2, [(0,1)]*4, 2)
    c4 = build_UDk(nv4, es4, 3)
    assert (len(c4[0]), len(c4[1]), len(c4[2])) == (20, 48, 24)
    ec = collections.Counter()
    v_inc = collections.defaultdict(list)
    for vs, (e0, e1) in c4[2]:
        for f in cubical_faces((vs, (e0, e1))): ec[f] += 1
        for a in (0, 1):
            for b in (0, 1):
                v = tuple(sorted(vs + (e0[a], e1[b])))
                v_inc[v].append((tuple(sorted(vs + (e0[1-a], e1[b]))), tuple(sorted(vs + (e0[a], e1[1-b])))))
    assert set(ec.values()) == {2}
    for v, pairs in v_inc.items():
        g = collections.defaultdict(list)
        for x, y in pairs: g[x].append(y); g[y].append(x)
        assert all(len(nb) == 2 for nb in g.values())
        st = next(iter(g)); vis = {st}; cur = st; prev = None
        while True:
            nxts = [x for x in g[cur] if x != prev]
            if not nxts: break
            prev, cur = cur, nxts[0]
            if cur in vis: break
            vis.add(cur)
        assert len(vis) == len(g)
    b4_3, z4_3, _ = betti_and_cup4_zcl(c4, 3)
    b4_2, z4_2, _ = betti_and_cup4_zcl(c4, 2)
    assert b4_3 == [1, 6, 1] and z4_3 == 4 and z4_2 == 3
    for m in [3, 4, 5, 6]:
        nv, es = build_subdivided_graph(2, [(0,1)]*m, 2)
        cm = build_UDk(nv, es, 3)
        idx0 = {x: i for i, x in enumerate(cm[0])}; idx1 = {x: i for i, x in enumerate(cm[1])}
        r1 = len(rref_pivs([{idx0[f]: v % 3 for f, v in cubical_bd(e).items() if v % 3 != 0} for e in cm[1]], 3))
        r2 = len(rref_pivs([{idx1[f]: v % 3 for f, v in cubical_bd(q).items() if v % 3 != 0} for q in cm[2]], 3))
        bm = (len(cm[0]) - r1, len(cm[1]) - r1 - r2, len(cm[2]) - r2)
        assert bm == (1, math.comb(m, 2), math.comb(m - 1, 3)), f"m={m}: {bm}"
    print("[PASS] 2. UD_3(Theta_4^sub2) = Sigma_3 (zcl_3=4, zcl_2=3) and beta(B_3(Theta_m)) = (1, C(m,2), C(m-1,3)) verified for m=3..6.")

    # 2b. Verify explicit integral Sigma_3({2,a,b,w*}) cycles span H_2(UD_3(K_{2,m}), UD_3(K_{2,m-1}); Q) for m=4..7
    def bd2_k2m(q):
        (_, wa), (_, wb), wc = q
        return {
            ((1, wb), tuple(sorted((wa, wc)))): 1,
            ((1, wb), tuple(sorted((0, wc)))): -1,
            ((0, wa), tuple(sorted((wb, wc)))): -1,
            ((0, wa), tuple(sorted((1, wc)))): 1,
        }
    def sigma3_zcycle(S4):
        z = {}
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for i in range(4) for j in range(i+1, 4) if perm[i] > perm[j])
            z[((0, S4[perm[0]]), (1, S4[perm[1]]), S4[perm[2]])] = -1 if inv % 2 else 1
        bd = collections.Counter()
        for q, c in z.items():
            for e, s in bd2_k2m(q).items(): bd[e] += c * s
        assert all(v == 0 for v in bd.values())
        return z
    for m in [4, 5, 6, 7]:
        wstar = m + 1
        rel_c2 = [((0, wa), (1, wb), wc)
                  for wa in range(2, m + 2) for wb in range(2, m + 2) if wb != wa
                  for wc in range(2, m + 2) if wc != wa and wc != wb
                  if wstar in (wa, wb, wc)]
        rel_c1 = sorted({e for q in rel_c2 for e in bd2_k2m(q) if wstar in e[0] or wstar in e[1]})
        eidx = {e: i for i, e in enumerate(rel_c1)}
        qidx = {q: i for i, q in enumerate(rel_c2)}
        rk_rel = len(rref_pivs([{eidx[e]: s % 101 for e, s in bd2_k2m(q).items() if e in eidx} for q in rel_c2], 101))
        dim_rel = len(rel_c2) - rk_rel
        assert dim_rel == math.comb(m - 2, 2)
        cyc_rows = []
        for a in range(3, m + 1):
            for b in range(a + 1, m + 1):
                z = sigma3_zcycle((2, a, b, wstar))
                cyc_rows.append({qidx[q]: v % 101 for q, v in z.items() if q in qidx})
        assert len(rref_pivs(cyc_rows, 101)) == math.comb(m - 2, 2)
    print("[PASS] 2b. Relative-cycle surjectivity H_2(Y;Q) -> H_2(Y,X;Q) via explicit integral Sigma_3({2,a,b,w*}) cycles verified for m=4..7.")

    # 3. Theta_3 k=4 homological blindness & K_4 k=3 Pfaffian syzygy (exact zcl = 3)
    nv_t34, es_t34 = build_subdivided_graph(2, [(0,1)]*3, 3)
    b_t34, z_t34, np_t34 = betti_and_cup4_zcl(build_UDk(nv_t34, es_t34, 4), 3)
    assert b_t34 == [1, 3, 1, 0, 0] and np_t34 == 0 and z_t34 == 2
    nv_k43, es_k43 = build_subdivided_graph(4, list(itertools.combinations(range(4), 2)), 2)
    c_k43 = build_UDk(nv_k43, es_k43, 3)
    b_k43_5, z_k43_5, np_k43_5 = betti_and_cup4_zcl(c_k43, 5)
    b_k43_2, z_k43_2, _ = betti_and_cup4_zcl(c_k43, 2)
    assert b_k43_5 == [1, 4, 3, 0] and np_k43_5 == 6 and z_k43_5 == 3 and z_k43_2 == 3
    print("[PASS] 3. Theta_3 k=4 (betti=[1,3,1], cup=0, zcl=2) and K_4 k=3 (betti=[1,4,3], all 6 cups nonzero, Pfaffian syzygy => exact zcl=3) verified.")

    # 4. Swiatkowski complex: every Table 1 value of NOTE.tex, computed over F_101 (for Q) and F_2
    K4_E = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    W5_E = [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(1,4)]
    K5_E = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
    K33_E = [(a,b) for a in (0,1,2) for b in (3,4,5)]
    graphs = {"Theta_3": ([0,1], [(0,1)]*3, ()), "K_4": ([0,1,2,3], K4_E, (3,4,5)),
              "W_5": ([0,1,2,3,4], W5_E, (4,5,6,7)), "K_5": ([0,1,2,3,4], K5_E, ()),
              "K_{3,3}": ([0,1,2,3,4,5], K33_E, ())}
    # (label, graph, k, beta(Q), beta(F_2), zcl_Q, zcl_F2, kind) as in Table 1
    table1 = [
        ("4a", "Theta_3", 4, [1,3,1,0,0], [1,3,1,0,0], 2, 2, "cup0-both"),
        ("4b", "K_4", 3, [1,4,3,0], [1,4,3,0], 3, 3, "wheel"),
        ("4c", "K_4", 4, [1,4,9,0,0], [1,4,9,0,0], 3, 3, "wheel"),
        ("4d", "W_5", 3, [1,5,8,0], [1,5,8,0], 3, 3, "wheel"),
        ("4e", "W_5", 4, [1,5,22,0,0], [1,5,22,0,0], 3, 3, "wheel"),
        ("4f", "K_5", 3, [1,6,30,0], [1,7,31,0], 2, 4, "cup0"),
        ("4g", "K_{3,3}", 3, [1,4,8,0], [1,5,9,0], 2, 4, "cup0"),
    ]
    fmt = lambda b: "(" + ",".join(map(str, b)) + ")"
    word = lambda w: " ".join(("e" if g[0] == 1 else "f") + str(g[1]) for g in w)
    rings = {}
    for lab, g, k, bq, b2, zq, z2, kind in table1:
        V, E, nt = graphs[g]
        R101, R2 = sw_ring(V, E, k, 101, nt), sw_ring(V, E, k, 2, nt)
        rings[lab] = (R101, R2)
        F101, F2 = table1_check((f"B_{k}({g})", bq, b2, zq, z2, kind), R101, R2)
        line = (f"[PASS] {lab}. B_{k}({g}): beta(F_101)={fmt(R101['betti'])}, beta(F_2)={fmt(R2['betti'])}; "
                f"zcl(F_101)={F101['zcl']} [{word(F101['wit'])}], zcl(F_2)={F2['zcl']} [{word(F2['wit'])}]")
        if kind == "wheel":
            line += (f"; W_AJ dim {R101['dim_aj']} = b1-1, W_AJ cup W_AJ = 0, x^2 = 0 on H^1 (F_101 and F_2)")
        elif kind == "cup0-both":
            line += "; H^1 cup H^1 = 0 (F_101 and F_2)"
        else:
            line += f"; H^1 cup H^1 = 0 (F_101), nonzero 4-fold zero-divisor product (F_2)"
        print(line + ".")

    # 4h. Must-fail control: give B_3(K_5) over F_101 one nonzero cup e0 e1 = f0 = -e1 e0; the check must reject it
    R101, R2 = rings["4f"]
    bad_mul = dict(R101["mul"]); bad_mul[(0, 1)] = {0: 1}; bad_mul[(1, 0)] = {0: 100}
    bad = dict(R101, mul=bad_mul)
    try:
        table1_check(("B_3(K_5) perturbed", [1,6,30,0], [1,7,31,0], 2, 4, "cup0"), bad, R2)
        rejected = None
    except AssertionError as err:
        rejected = str(err)
    assert rejected and "zcl(F_101) = 3" in rejected, rejected
    print(f"[PASS] 4h. Control: B_3(K_5) over F_101 with one cup set nonzero (e0 e1 = f0) is rejected: {rejected}.")

if __name__ == "__main__":
    main()

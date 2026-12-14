# Topological Complexity of Three Unordered Points on a Banana Graph: $\operatorname{TC}(B_3(\Theta_m)) = 4$ for $m \ge 5$

**Author:** Max Guillabert, CRX  
**Date:** 13 December 2026  
**MSC 2020:** 55M30 (primary); 55R80, 20F36  
**Tools:** Found and checked with AI tools; role per step in §7.

## 1. Claim

Let $\Theta_m$ be the banana graph (two vertices joined by $m$ edges) and $B_k(\Theta_m) = \operatorname{Conf}_k(\Theta_m)/S_k$ its unordered configuration space of $k$ points. With reduced topological complexity ($\operatorname{TC}(\mathrm{pt}) = 0$):

> For every $m \ge 5$, $\operatorname{TC}(B_3(\Theta_m)) = 4$.

With known results this gives, for every $m \ge 4$: $\operatorname{TC}(B_k(\Theta_m)) = 2$ for $k = 1, 2$ and $4$ for $k \ge 3$. The unordered stable range of $\Theta_m$ therefore starts at $k = 3$. The case $m = 4$ follows from Ko–Park and Farber; the range $k \ge 4$ is Knudsen's theorem.

The proof is on paper ([`NOTE.pdf`](NOTE.pdf), Theorem 1). Lean checks cell counts, three finite collapses and one integer identity (§5); the case $m \ge 5$ is not in Lean.

## 2. Files

| File | Content |
|---|---|
| [`NOTE.pdf`](NOTE.pdf), [`NOTE.tex`](NOTE.tex) | Statement, proofs, small cases $m = 4, 5$ |
| [`verify.py`](verify.py) | Computer check; Python 3.8 or later, standard library only |
| [`UnorderedGraphTC.lean`](UnorderedGraphTC.lean) | Lean 4 checks, `Init` only |
| [`lean-toolchain`](lean-toolchain) | `leanprover/lean4:v4.35.0` |
| [`Challenge.lean`](Challenge.lean), [`comparator.json`](comparator.json) | Main statements with `sorry`; theorem names and permitted axioms for `lake comparator` |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Lake package, no dependencies |
| [`comparator.log`](comparator.log) | Log of the `lake comparator` run (§4) |
| [`Tests.lean`](Tests.lean), [`tests.log`](tests.log) | Must-hold and must-fail checks on the Lean definitions; log of their run |
| [`kernel-replay.log`](kernel-replay.log) | Second-kernel replay of every declaration (nanoda, lean4checker) |
| [`formalization.yaml`](formalization.yaml) | Sources with DOIs, files, axioms and comparator settings (schema v0.4) |

## 3. Summary

Subdividing each edge once gives $K_{2,m}$. By Prue–Scrimshaw, the discrete model $\mathrm{UD}_k(K_{2,m})$ is homotopy equivalent to $B_k(\Theta_m)$ for $k \le 3$. The model has dimension 2, so $\operatorname{TC} \le 4$. For $m = 4$ it is the closed orientable surface of genus 3 (Ko–Park). For $m \ge 5$, explicit integral genus-3 surface cycles span $H_2(Y, X; \mathbb{Q})$ for $X = \mathrm{UD}_3(K_{2,m-1}) \subset Y = \mathrm{UD}_3(K_{2,m})$. Hence $H_1$ of the surface injects into $H_1(B_3(\Theta_m); \mathbb{Q})$, Farber's zero-divisor product lifts, and $\operatorname{TC} \ge 4$. The note also records small-$k$ collapses and zero-divisor cup-length data (Proposition 2, Table 1); these are not part of the claim.

## 4. Reproduce

```bash
python3 verify.py
```

About 5 to 15 s. Twelve PASS lines:

- 1: elementary collapses to graphs for $\Theta_3$ ($k = 2, 3$), $\Theta_4$ ($k = 2$) and $K_4$ ($k = 2$).
- 2: $\mathrm{UD}_3(K_{2,4})$ has $f = (20, 48, 24)$, every edge in 2 squares, every vertex link a cycle and $\chi = -4$; zero-divisor cup-length 4 over $\mathbb{F}_3$ and 3 over $\mathbb{F}_2$; mod-3 Betti numbers of $B_3(\Theta_m)$ equal $(1, \binom{m}{2}, \binom{m-1}{3})$ for $m = 3, \dots, 6$.
- 2b: the explicit surface cycles span $H_2(Y, X; \mathbb{Q})$ for $m = 4, \dots, 7$.
- 3: Betti numbers and cup products for $B_4(\Theta_3)$ and $B_3(K_4)$.
- 4a–4g: on the Świątkowski complex, for each space in Table 1: Betti numbers over $\mathbb{F}_{101}$ and $\mathbb{F}_2$, the zero-divisor cup-length over both fields with a witness product, and the remaining Table 1 entries ($H^1 \smile H^1 = 0$, or $W_{AJ}$ of dimension $b_1 - 1$, isotropic, with $x^2 = 0$ on $H^1$).
- 4h: control: $B_3(K_5)$ over $\mathbb{F}_{101}$ with one cup product set nonzero is rejected.

```bash
lean --trust=0 -DwarningAsError=true UnorderedGraphTC.lean
```

Lean 4.35.0, about 1.5 s; no `sorry`, no `native_decide`. To list the axioms:

```bash
{ cat UnorderedGraphTC.lean; grep -oE '^theorem [A-Za-z_0-9]+' UnorderedGraphTC.lean | sed 's/^theorem /#print axioms UnorderedGraphTC./'; } > Axioms.lean
lean Axioms.lean
```

Each of the 4 theorems depends on a subset of `{propext, Quot.sound}`. The file has 181 non-blank lines, all new; it reuses no code and does not use Mathlib.

Statement check with `lake comparator` (Lean 4.35.0, Linux, bubblewrap sandbox). `Challenge.lean` holds the definitions and the main statements with `sorry`; `comparator.json` names the theorems and permits only `propext`, `Quot.sound` and `Classical.choice`. On a fresh Ubuntu 24.04 box, as a non-root user, before any build of the result file:

```bash
sudo apt-get install -y bubblewrap
# Ubuntu 24.04 blocks unprivileged user namespaces; allow them for bwrap only.
sudo tee /etc/apparmor.d/bwrap >/dev/null <<'EOF'
abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,

  include if exists <local/bwrap>
}
EOF
sudo apparmor_parser -r /etc/apparmor.d/bwrap
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
. ~/.elan/env
lake comparator        # in this folder; exit 0 = accepted
```

`comparator.log` records the run (Ubuntu 24.04 aarch64, Lean 4.35.0, bubblewrap 0.9.0, `LEAN_NUM_THREADS=1`, 8 GiB cap): 4 of 4 theorems accepted. A copy of `Challenge.lean` with one statement changed is rejected with a statement mismatch.

## 5. What the Lean 4 File Checks (and What It Does Not)

| Lean theorem | What it proves | NOTE step |
|---|---|---|
| `UD2_K4_collapses_1D` | $\mathrm{UD}_2(K_4)$: $f = (6, 12, 3)$; all 3 squares collapse | Proposition 2(1) |
| `UD2_UD3_Theta3_collapse_1D` | $\mathrm{UD}_2(K_{2,3})$ and $\mathrm{UD}_3(K_{2,3})$: $f = (10, 18, 6)$; all 6 squares collapse | Proposition 2(1) |
| `UD3_Theta4_closed_surface_Sigma3` | $\mathrm{UD}_3(K_{2,4})$: $f = (20, 48, 24)$, $\chi = -4$, every edge in exactly 2 squares | Theorem 1(2a) |
| `codim1_isotropic_zd4_zero` | The integer identity behind the cup-length bound | Proposition 2(2) |

On paper only: the Prue–Scrimshaw equivalence; the collapse of $\mathrm{UD}_2(K_{2,m})$ for every $m$; the vertex links and orientability of the genus-3 surface (checked in `verify.py`); the relative-cycle proof for every $m \ge 5$ (`verify.py` checks $m \le 7$); the lift of the zero-divisor product; Farber's theorem; Knudsen's theorem for $k \ge 4$.

- **Edge cases.** Unordered spaces only; the ordered analogue is Lütgehetmann–Recio-Mitter, Theorem B. For $m = 3$ the value differs: $\operatorname{TC}(B_3(\Theta_3)) = 2$ (Proposition 2(1)). The case $m = 4$ is prior work.
- **Source.** Own statement. It gives data for Problems 4 (stable range) and 5 (small $k$) of Knudsen's survey (`arXiv:2402.03022`).

## 6. Novelty Check and Credits

Novelty check (2026-12-13 14:38 ET): a targeted search of arXiv TeX sources, arXiv listing and full-text queries and web search found no prior statement of $\operatorname{TC}(B_3(\Theta_m)) = 4$ for $m \ge 5$, or of the unordered threshold $k = 3$ for $\Theta_m$.

Prior work:

- **Ko and Park** (`arXiv:1101.2648`, doi:[10.1007/s00454-012-9459-8](https://doi.org/10.1007/s00454-012-9459-8), Example 4.3): $\mathrm{UD}_3(\Theta_4)$ is the closed orientable surface of genus 3; with **Farber** (*Discrete Comput. Geom.* 29 (2003), doi:[10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9)) this gives $\operatorname{TC}(B_3(\Theta_4)) = 4$. Also Chettih–Lütgehetmann (`arXiv:1612.08290`, doi:[10.2140/agt.2018.18.2443](https://doi.org/10.2140/agt.2018.18.2443)), Wiltshire-Gordon (`arXiv:1706.06626`, doi:[10.4064/cm7331-5-2018](https://doi.org/10.4064/cm7331-5-2018)), Maciążek–Sawicki (`arXiv:1806.02846`, doi:[10.1007/s00220-019-03583-5](https://doi.org/10.1007/s00220-019-03583-5)), Appiah et al. (`arXiv:2403.08623`, $f$-vector) and Jain–Vo (`arXiv:2603.07807`).
- **An, Drummond-Cole and Knudsen** (`arXiv:1806.05585`, doi:[10.2140/gt.2020.24.421](https://doi.org/10.2140/gt.2020.24.421)): Betti numbers of $B_k(\Theta_m)$.
- **Lütgehetmann and Recio-Mitter** (`arXiv:1806.00659`, doi:[10.1007/s00454-019-00105-x](https://doi.org/10.1007/s00454-019-00105-x), Theorem B): the ordered threshold 3.
- **Knudsen** (`arXiv:2302.04346`, doi:[10.1007/s41468-026-00232-4](https://doi.org/10.1007/s41468-026-00232-4)) and **Jankiewicz and Schreve** (`arXiv:2404.08863`, doi:[10.1007/s00209-025-03871-y](https://doi.org/10.1007/s00209-025-03871-y)): the stable range.
- **Prue and Scrimshaw** (`arXiv:0909.5511`, doi:[10.1016/j.topol.2014.09.009](https://doi.org/10.1016/j.topol.2014.09.009)): the subdivision bound $k - 1$.

Credits: Abrams (thesis, 2000), Genevois (`arXiv:1912.10674`, doi:[10.1142/s0218196721500053](https://doi.org/10.1142/s0218196721500053)), González–González (`arXiv:2207.07046`, doi:[10.2140/agt.2024.24.3719](https://doi.org/10.2140/agt.2024.24.3719)), Scheirer (`arXiv:1905.12838`, doi:[10.1016/j.topol.2020.107382](https://doi.org/10.1016/j.topol.2020.107382)) and Świątkowski (*Colloq. Math.* 89 (2001), doi:[10.4064/cm89-1-5](https://doi.org/10.4064/cm89-1-5)).

## 7. AI Role and Responsibility

- Statement, proof, Lean file and `verify.py`: drafted with an AI system.
- Literature search (§6): run with AI tools on 13 December 2026.
- Referee read: a second, different AI system re-read the proof, recomputed the Betti numbers and cup-lengths independently and checked prior work. It found no error in the mathematics; its corrections are in this version.
- Max Guillabert is responsible for this result and answers questions about it.

## 8. Licence and History

Apache-2.0 ([`LICENSE`](../../LICENSE)).

- v1, 14 December 2026: first public version.

## 9. Cite

```bibtex
@misc{guillabert2026bananatc,
  author       = {Guillabert, Max},
  title        = {Topological Complexity of Three Unordered Points on a Banana Graph: {$\mathrm{TC}(B_3(\Theta_m)) = 4$} for {$m \ge 5$}},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/max-otc/crx-math/tree/main/topology/unordered-graph-tc}},
  note         = {13 December 2026. For every m >= 5, TC(B_3(Theta_m)) = 4 (reduced topological complexity, unordered configuration space of 3 points on the banana graph with m edges); with known results, TC(B_k(Theta_m)) = 2 for k = 1, 2 and 4 for k >= 3, for every m >= 4. Proof on paper; Lean 4.35.0 checks cell counts, collapses and one identity. Found and checked with AI tools.}
}
```

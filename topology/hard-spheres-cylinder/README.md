# Homology of Hard Spheres in a Narrow Cylinder, $2 \le D < 1 + 2/\sqrt{3}$

**Author:** Max Guillabert, CRX  
**Date:** 13 December 2026  
**MSC 2020:** 55R80 (primary); 52C17  
**Tools:** Found and checked with AI tools; role per step in §7.

## 1. Claim

Let $\operatorname{Conf}_n^{\mathrm{cyl}}(D)$ and $\operatorname{UConf}_n^{\mathrm{cyl}}(D)$ be the ordered and unordered configuration spaces of $n$ unit-diameter hard spheres in the infinite cylinder $\mathbb{R} \times B^2(D/2)$. For every $D$ with $2 \le D < 1 + 2/\sqrt{3}$ and every $n \ge 0$:

- **Unordered.** $\widetilde{H}_*(\operatorname{UConf}_n^{\mathrm{cyl}}(D); \mathbb{F}) = 0$ for every field $\mathbb{F}$ of characteristic $\neq 2$. The reduced integral homology is a direct sum of copies of $\mathbb{Z}/2$. The $\mathbb{F}_2$-Betti numbers sum to $(2^{n+1} + (-1)^n)/3$.
- **Ordered.** $H_*(\operatorname{Conf}_n^{\mathrm{cyl}}(D); \mathbb{Z})$ is torsion-free, with exponential generating function $G/(1 - \tfrac{1}{2} t^2 x^2 G)$, where $G$ is the Björner–Welker series of the no-3-equal spaces.

Full statement, with the integral chain model and the torsion-rank generating function: [`NOTE.pdf`](NOTE.pdf), Theorem 2. For $1 \le D < 2$ the unordered space is contractible (Proposition 1). Both results hold verbatim in the finite cylinder $[0, \ell] \times B^2(D/2)$ with flat ends for $\ell \ge n$, and in the half-infinite cylinder (Corollary 5).

The proof is on paper. Lean checks the integer gap identity, the chain-level identities and the closed form of $J(n)$ (§5), and the word count for $n \le 6$; it does not formalise the configuration spaces.

## 2. Files

| File | Content |
|---|---|
| [`NOTE.pdf`](NOTE.pdf), [`NOTE.tex`](NOTE.tex) | Statement, proofs, small cases $n = 2, 3, 4$ |
| [`verify.py`](verify.py) | Computer check; Python 3.8 or later, standard library only |
| [`HardSpheresCylinder.lean`](HardSpheresCylinder.lean) | Lean 4 checks, `Init` only |
| [`lean-toolchain`](lean-toolchain) | `leanprover/lean4:v4.35.0` |
| [`Challenge.lean`](Challenge.lean), [`comparator.json`](comparator.json) | Main statements with `sorry`; theorem names and permitted axioms for `lake comparator` |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Lake package, no dependencies |
| [`comparator.log`](comparator.log) | Log of the `lake comparator` run (§4) |
| [`Tests.lean`](Tests.lean), [`tests.log`](tests.log) | Must-hold and must-fail checks on the Lean definitions; log of their run |
| [`kernel-replay.log`](kernel-replay.log) | Second-kernel replay of every declaration (nanoda, lean4checker) |
| [`formalization.yaml`](formalization.yaml) | Sources with DOIs, files, axioms and comparator settings (schema v0.4) |
| [`LIFT-LOG.md`](LIFT-LOG.md) | Extensions tried after the proof: the one that holds (Corollary 5) and why the others fail |

## 3. Summary

For $D < 1 + 2/\sqrt{3}$, a planar identity shows that among any three spheres some pair has vertical gap at least $\sqrt{1 - 3R^2}$, $R = (D-1)/2$. This gives an $S_n$-equivariant open cover indexed by ordered partitions into blocks of size 1 and 2. Each piece is homotopy equivalent to a product of 2-spheres, and the free quotient has the cellular chain complex of the weight-$n$ part of $T(1, a, b)$ with $\partial b = 2a$. A chain homotopy with $\partial h + h\partial = 2$ on every word other than $1^n$ gives the unordered homology. The ordered count follows from the Björner–Welker series.

## 4. Reproduce

```bash
python3 verify.py
```

About 0.2 s. Three PASS lines:

- Ordered model, $n = 2, 3, 4$: $\partial^2 = 0$ over $\mathbb{Z}$; Betti numbers $(1, 0, 1)$, $(1, 1, 6)$, $(1, 7, 24, 0, 6)$.
- Unordered model, $n = 1, \dots, 8$: $\partial h + h\partial = 2$ on every word other than $1^n$; acyclic over $\mathbb{F}_3$, $\mathbb{F}_5$, $\mathbb{F}_{101}$; $\mathbb{F}_2$-Betti numbers, totals and $\mathbb{Z}/2$ torsion ranks match the generating functions.
- Control: the altered differential $\partial b = 3a$ is rejected.

```bash
lean --trust=0 -DwarningAsError=true HardSpheresCylinder.lean
```

Lean 4.35.0, about 2 s; no `sorry`, no `native_decide`. To list the axioms:

```bash
{ cat HardSpheresCylinder.lean; grep -oE '^theorem [A-Za-z_0-9]+' HardSpheresCylinder.lean | sed 's/^theorem /#print axioms HardSpheresCylinder./'; } > Axioms.lean
lean Axioms.lean
```

Each of the 18 theorems depends on a subset of `{propext, Quot.sound}`. The file has 302 non-blank lines, all new; it reuses no code and does not use Mathlib.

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

`comparator.log` records the run (Ubuntu 24.04 aarch64, Lean 4.35.0, bubblewrap 0.9.0, `LEAN_NUM_THREADS=1`, 8 GiB cap): 5 of 5 theorems accepted. A copy of `Challenge.lean` with one statement changed is rejected with a statement mismatch.

## 5. What the Lean 4 File Checks (and What It Does Not)

| Lean theorem | What it proves | NOTE step |
|---|---|---|
| `jung_three_points_sq_sum`, `three_spheres_z_gap_sq` | Over `Int`: the planar identity and the squared vertical gap for three spheres | Lemma 3, integer form |
| `d_sq_zero` | $\partial^2 = 0$ on integer chains over words in $1, a, b$, with $\partial b = 2a$ and the graded Leibniz rule | Theorem 2(2), chain model |
| `homotopy_eq_two_id` | $(\partial h + h\partial) f(u) = 2 f(u)$ for every word $u \neq 1^n$ | Theorem 2(3)–(4) |
| `jacobsthal_closed_form` | $3 J(n) = 2^{n+1} + (-1)^n$, $J(n)$ the number of weight-$n$ words | Theorem 2(4), total |

On paper only: the real form of Lemma 3; Proposition 1; Corollary 5; the cover, homotopy colimit and $S_n$-equivariant cellular model (Theorem 4); the ordered generating function; the step from the chain homotopy to homology over each field; the Universal Coefficient step.

- **Edge cases.** $D = 2$ is included: $\operatorname{Conf}_2^{\mathrm{cyl}}(2) \simeq S^2$ (Theorem 4(2)). $D \ge 1 + 2/\sqrt{3}$ is not covered: three spheres can then share a cross-section.
- **Source.** Own statement. Nearest posed question: Alpert–Manin, *Open questions*, item 1 (configurations in a bundle $E \to B$ with at most $w$ points per fibre; a prediction for a 1-dimensional base). This result is a hard-sphere case with base $\mathbb{R}$ and disk fibre.

## 6. Novelty Check and Credits

Novelty check (2026-12-13 14:38 ET): a targeted search of arXiv TeX sources, OpenAlex forward citations of Alpert–Kahle–MacPherson (24 works) and Alpert–Manin (23 works), Semantic Scholar and web search found no computation of configuration-space homology for hard spheres in a 3D tube, cylinder, channel or slab.

Nearest prior work:

- **Alpert, Kahle and MacPherson** (`arXiv:1908.04241`, doi:[10.1007/s41468-021-00070-6](https://doi.org/10.1007/s41468-021-00070-6)) and **Alpert and Manin** (`arXiv:2107.04574`, doi:[10.2140/gt.2024.28.641](https://doi.org/10.2140/gt.2024.28.641)): disks in a 2D strip. At width 2 the unordered strip space has large rational homology; the cylinder is rationally acyclic.
- **Ericok, Ganesan and Mason** (`arXiv:2106.10315`, doi:[10.1103/physreve.104.055304](https://doi.org/10.1103/physreve.104.055304)): hard spheres in the 3-torus.
- **Baryshnikov, Bubenik and Kahle** (`arXiv:1108.3061`, doi:[10.1093/imrn/rnt012](https://doi.org/10.1093/imrn/rnt012)): hard spheres in bounded regions.

Credits: Björner–Welker (*Adv. Math.* 110 (1995), doi:[10.1006/aima.1995.1012](https://doi.org/10.1006/aima.1995.1012)) for the no-3-equal series; Dugger–Isaksen (*Math. Z.* 246 (2004), doi:[10.1007/s00209-003-0607-y](https://doi.org/10.1007/s00209-003-0607-y)) for homotopy colimits of covers; Fu, Steinhardt, Zhao, Socolar and Charbonneau (`arXiv:1511.08472`, doi:[10.1039/c5sm02875b](https://doi.org/10.1039/c5sm02875b)) and Davis–Klotz (`arXiv:2608.17850`) for the threshold $1 + 2/\sqrt{3}$ in cylinder packings.

## 7. AI Role and Responsibility

- Statement, proof, Lean file and `verify.py`: drafted with an AI system.
- Literature search (§6): run with AI tools on 13 December 2026.
- Referee read: a second, different AI system re-read the proof, recomputed the cell models independently and checked prior work. It found no error in the mathematics; its text corrections are in this version.
- Max Guillabert is responsible for this result and answers questions about it.

## 8. Licence and History

Apache-2.0 ([`LICENSE`](../../LICENSE)).

- v1, 14 December 2026: first public version.

## 9. Cite

```bibtex
@misc{guillabert2026hardspheres,
  author       = {Guillabert, Max},
  title        = {Homology of Hard Spheres in a Narrow Cylinder, $2 \le D < 1 + 2/\sqrt{3}$},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/max-otc/crx-math/tree/main/topology/hard-spheres-cylinder}},
  note         = {13 December 2026. For unit hard spheres in R x B^2(D/2), 2 <= D < 1 + 2/sqrt(3), and every n: the unordered configuration space is acyclic over every field of characteristic not 2, its reduced integral homology is a sum of copies of Z/2, and its F_2-Betti numbers sum to (2^{n+1} + (-1)^n)/3; the ordered space is torsion-free with EGF G/(1 - t^2 x^2 G/2). Proof on paper; Lean 4.35.0 checks the algebraic steps. Found and checked with AI tools.}
}
```

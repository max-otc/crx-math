# Counterexample to Alpert–Manin Theorem 9.7 for Odd Primes

**Author:** Max Guillabert, CRX  
**Tools:** Found and checked with AI tools; the $(6, 4, 3)$ case checks by hand.

## 1. Theorem as Stated

In *Configuration spaces of disks in a strip, twisted algebras, persistence, and other stories* (*Geometry & Topology* 28 (2024) 641–699, §9.2, pp. 690–691; `arXiv:2107.04574v2`), Hannah Alpert and Fedor Manin define the cellular complex $\operatorname{ucell}(n, w)$ for the unordered configuration space of $n$ open unit-diameter disks in an infinite strip of width $w$ (macro `\ucel` in the arXiv source). Its cells are compositions $(b_1, \dots, b_r)$ of $n$ with $1 \le b_i \le w$, written $\circ^{b_1} \mid \cdots \mid \circ^{b_r}$, of homological degree $\sum (b_i - 1) = n - r$.

In §9.2 (Definition, p. 690), two consecutive blocks form a *leader–follower pair in characteristic $p$* if they have the form $\circ^1 \mid \circ^{2k'}$ for some $k'$ ($k' \ge 1$, nonempty follower) or $\circ^{2p^k} \mid \circ^{2p^k(a-1)}$ for some $k \ge 0$ and $a$ not divisible by $p$ ($a \ge 2$, nonempty follower), assigned disjointly from left to right. **Theorem 9.7** (p. 691, first two sentences) states:

> For each prime $p$, there is a discrete gradient vector field on $\operatorname{ucell}(n, w)$ with $\mathbb{F}_p$ coefficients such that the critical cells are in bijection with a basis for $H_*(\operatorname{ucell}(n, w); \mathbb{F}_p)$. The critical cells are those with the properties that every leader–follower pair has total weight greater than $w$, and every block that is not a follower is either $\circ^1$ or has the form $\circ^{2p^k}$ for some $k \ge 0$. [...]

## 2. The Counterexample

**Theorem 9.7 fails for every odd prime $p$.** The characteristic $p = 2$ case is unaffected.

### Hand-checkable first case: $(n, w, p) = (6, 4, 3)$

In $\operatorname{ucell}(6, 4)$, the 4-cells (2 blocks, each of weight $\le 4$) are $(\circ^2 \mid \circ^4)$, $(\circ^4 \mid \circ^2)$, and $(\circ^3 \mid \circ^3)$. By Lemma 9.1, $\partial(\circ^2) = 0$ (Lemma 9.1: $k = 1$ and $m - k = 1$ are both odd) and $\partial(\circ^4) = \binom{2}{1}(\circ^2 \mid \circ^2) = 2(\circ^2 \mid \circ^2)$. By the graded Leibniz rule:
$$\partial(\circ^2 \mid \circ^4) = -2(\circ^2 \mid \circ^2 \mid \circ^2), \qquad \partial(\circ^4 \mid \circ^2) = +2(\circ^2 \mid \circ^2 \mid \circ^2).$$
Hence $\beta_{3,1} := (\circ^2 \mid \circ^4) + (\circ^4 \mid \circ^2)$ satisfies $\partial(\beta_{3,1}) = 0$ over $\mathbb{Z}$ and over $\mathbb{F}_3$. Since $w = 4 < 6$, there are no 5-cells ($C_5 = 0$; at $w = 5$ still $C_5 = 0$; at $w = 6$ the sole 5-cell $\circ^6$ has $\partial(\circ^6) = 3(\circ^2 \mid \circ^4) + 3(\circ^4 \mid \circ^2) \equiv 0 \pmod 3$). Therefore:
$$\beta_4(\operatorname{ucell}(6, w); \mathbb{F}_3) = 1 \qquad (w \in \{4, 5, 6\}).$$

Under Theorem 9.7, a 2-block critical cell of total weight $6$ requires either non-follower blocks (only $\circ^1, \circ^2$ have weight $\le 4$) or a leader–follower pair $\circ^2 \mid \circ^4$ with $2 + 4 = 2 \cdot 3$, which is excluded because $3 \mid 3$. Theorem 9.7 therefore predicts **0** critical cells in degree $4$ (and contradicts the Universal Coefficient Theorem against Theorem 9.3, which gives $\beta_4(\operatorname{ucell}(6, w); \mathbb{Q}) = 1$ for $w \in \{4, 5\}$).

**Root cause:** The informal left-to-right rule sends both $(\circ^2 \mid \circ^4)$ and $(\circ^4 \mid \circ^2)$ to $(\circ^2 \mid \circ^2 \mid \circ^2)$. Under the formal ordering, $(\circ^2 \mid \circ^2 \mid \circ^2)$ pairs with $(\circ^4 \mid \circ^2)$ only, so $(\circ^2 \mid \circ^4)$ is critical and absent from the stated list.

### General odd-prime family

For every odd prime $p$ and every strip width $w \ge 2p - 2$, the integral Bockstein cycle
$$\beta_{p,1} := \frac{1}{p}\,\partial(\circ^{2p}) = \sum_{j=1}^{p-1} \frac{1}{p}\binom{p}{j}\left(\circ^{2j} \mid \circ^{2(p-j)}\right) \in C_{2p-2}(\operatorname{ucell}(2p, w); \mathbb{F}_p)$$
is a nonzero cycle with $\operatorname{im}(\partial_{2p-1}) = 0$ mod $p$, so $\beta_{2p-2}(\operatorname{ucell}(2p, w); \mathbb{F}_p) \ge 1$, whereas Theorem 9.7 predicts $0$ critical cells in degree $2p - 2$. Full proof and details are in [`NOTE.pdf`](NOTE.pdf) ([`NOTE.tex`](NOTE.tex)).

## 3. Reproduce in One Command

```bash
python3 verify.py
```

Expected output (zero external dependencies, Python 3.9+):

- Verifies $\partial^2 = 0$ on all 128 cells of $\operatorname{ucell}(8, 8)$.
- Verifies the integral Bockstein cycles $\beta_{p,1}$ for $p \in \{3, 5, 7, 11\}$.
- Confirms 6 explicit counterexamples to Theorem 9.7: $(6, 4, 3)$, $(6, 5, 3)$, $(6, 6, 3)$ (true $\beta_4 = 1$, Theorem 9.7 $= 0$) and $(10, 8, 5)$, $(10, 9, 5)$, $(10, 10, 5)$ (true $\beta_8 = 1$, Theorem 9.7 $= 0$).
- Checks the closed-form rational Poincaré series (a counting corollary of Theorem 9.3) on 70 pairs ($2 \le w \le 8, 1 \le n \le 10$) and the Anick resolution upper bound against direct $\mathbb{F}_p$ homology on 396 triples.

## 4. What the Lean 4 File Checks (and What It Does Not)

To check the Lean file (self-contained Lean 4, `Init` only, tested on Lean 4.35.0):

```bash
lean HardDisksStrip.lean
```

- **What `HardDisksStrip.lean` checks (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):**
  - `del_o2p_zero_mod_p`: for every prime $p \ge 2$ (stated via Euclid's lemma), $p \mid c(2p, k)$ for all $k$ and $c(2p, 2) = p$, giving $\partial(\circ^{2p}) \equiv 0 \pmod p$ and leading Bockstein coefficient $1 \pmod p$.
  - `del_o6_zero_mod_3`, `del_o10_zero_mod_5`, `bockstein_3_1_is_cycle`, `bockstein_3_1_leading_nonzero_mod_3`, `bockstein_5_1_is_cycle`: scalar sign-cancellation arithmetic for $\beta_{3,1}$ ($-x + x = 0$, signs as in §3 of `NOTE.pdf`) and $\beta_{5,1}$.
  - `even_poincare_denominator_cancel` and `bettiQ_w4_certified`: denominator cancellation for the even-$w$ rational Poincaré series and 7 spot-checked recurrence values.
- **What `HardDisksStrip.lean` does NOT check:** It covers **coefficient arithmetic only**. It does not formalize the chain complex $\operatorname{ucell}(n, w)$, homology groups, the Universal Coefficient Theorem, or Alpert–Manin's discrete Morse matching rule. The homological proof is in [`NOTE.pdf`](NOTE.pdf) and checked directly by matrix ranks in [`verify.py`](verify.py).

## 5. Novelty Check and Credits

Novelty check (2026-12-13 10:22 ET): targeted search of `arXiv:2107.04574` (v1 and v2 TeX sources), the published *Geometry & Topology* 28 (2024) 641–699 page and PDF (MSP), zbMATH Open (Zbl 1554.55005), OpenAlex, Semantic Scholar, arXiv, and the TeX sources of 18 citing preprints from 2023–2026 found no published erratum or prior report that Theorem 9.7 fails for odd primes $p$.

- **Credits:** This note builds directly on the cellular model $\operatorname{ucell}(n, w)$, boundary formula (Lemma 9.1), and characteristic-0 discrete Morse basis (Theorem 9.3) of **Hannah Alpert and Fedor Manin** (*Geom. Topol.* 28 (2024) 641–699), following Alpert–Kahle–MacPherson (*J. Appl. Comput. Topol.* 5 (2021) 357–390). We also acknowledge **Nicholas Wawrykow**, whose paper *The sequential (distributional) topological complexity of the ordered configuration space of disks in a strip* (*Bull. London Math. Soc.* 58 (2026), `arXiv:2412.19943`) cites Theorems 9.3 and 9.7.

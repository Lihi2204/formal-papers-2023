# The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate (`arXiv:2310.04820v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Haihua Deng, Hexiang Huang, Guobiao Weng, Qing Xiang, *"The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate"*, `arXiv:2310.04820v1` (`main.tex`).

Two compiled claims in `arXiv:2310.04820v1` do not hold as stated under the paper's standing assumptions. Each has an explicit, kernel-checked counterexample in [`Errata.lean`](Papers/arxiv_2310_04820/Errata.lean) and a repaired formalization in the main development.

### 1. Section 3 Triangle-Freeness Criterion (`main.tex` L601–603 & L608)

- **Source statement (`main.tex`, Section 3 Lemma, L601–603, and proof L608)**:
  > The graph $\Gamma_{n,m}$ is not triangle-free if and only if the equation $(x+1)^n+1=x^n+1$ has solution other than $x=0,1$.
  *(In the proof at L606 the equation is written correctly as $(x+1)^n=x^n+1$, whereas L602 and L608 add $+1$ on the left-hand side. In characteristic $2$, $(x+1)^n+1=x^n+1$ cancels to $(x+1)^n=x^n$, which fails in both directions.)*
- **Standing assumptions**: `1 < n ≤ 2^m - 1`, `Odd n`, and `(bchGraph n m).Connected`.
- **Counterexamples (`Errata.lean`)**:
  - Forward failure (`erratum_triangleFree_forward_counterexample`, `not_source_triangleFree_iff_three_four`): at $n = 3$, $m = 4$, `bchGraph 3 4` is connected and triangle-free, yet $\mathbb{F}_{16}$ contains a primitive cube root of unity $x \notin \{0, 1\}$ satisfying $(x+1)^3 + 1 = x^3 + 1$ (since $(x^2)^3 = 1 = x^3$).
  - Converse failure (`erratum_triangleFree_converse_counterexample`, `not_source_triangleFree_iff_five_six`): at $n = 5$, $m = 6$, `bchGraph 5 6` is connected and contains a triangle ($\gcd(2, 6) = 2 \neq 1$), yet $\gcd(5, 63) = 1$, so $z \mapsto z^5$ is injective on $\mathbb{F}_{64}$ and $(x+1)^5 + 1 = x^5 + 1$ has no solution $x \in \mathbb{F}_{64}$.
- **Amended formalization**: `not_bchGraph_cliqueFree_three_iff` and `bchGraph_cliqueFree_three_iff` in [`CayleyBCH.lean`](Papers/arxiv_2310_04820/CayleyBCH.lean) prove the exact equivalence using $(x+1)^n = x^n + 1$.

### 2. Section 4 General Bound on $N_m^{(r)}$ (`main.tex` L739–741 & L757)

- **Source statement (`main.tex`, Section 4 Theorem, L739–741, and proof L757)**:
  > We have $N_m \le \left(\frac{15}{16}\right)^{\frac{m}{r+1}} 4^m$.
  *(At L757, writing $m = t(r+1) + a$ with $0 \le a \le r$, the proof bounds $\left(\frac{15}{16}\right)^t \le \left(\frac{15}{16}\right)^{\frac{m}{r+1}}$, reversing the monotonicity of $x \mapsto (15/16)^x$ since $15/16 < 1$ and $t = \lfloor m / (r+1) \rfloor \le m / (r+1)$.)*
- **Standing assumptions**: $r \ge 1$ and $m \ge 1$.
- **Counterexamples (`Errata.lean`)**:
  - Minimal case (`erratum_general_nm_bound_counterexample`, `not_source_general_nm_bound`): at $r = 1$, $m = 1$, `bchCarrySum 1 1 = 4 > (15 / 16) ^ (1 / 2) * 4`.
  - General family (`erratum_general_nm_bound_counterexample_all`): for all $r \ge 1$ and $1 \le m \le r$, every $s < 2^m$ satisfies $B_s^{(r)} = [0, 2^m)$, so `bchCarrySum r m = 4^m > (15 / 16) ^ (m / (r + 1)) * 4^m`.
  *(Similarly, at L768, the stated matrix-rate bound $(15/16)^{m/(r+1)}$ only holds with the integer-division exponent $\lfloor m/(r+1) \rfloor$ or with the prefactor $(16/15)$.)*
- **Amended formalization**: `bchCarrySum_le_pow_div` and `bchCarrySum_le_real` in [`BinarySets.lean`](Papers/arxiv_2310_04820/BinarySets.lean) (and `generalized_bch_matrixRate_bound` in [`BCHUnitRate.lean`](Papers/arxiv_2310_04820/BCHUnitRate.lean)) prove both the exact integer-floor bound $(15/16)^{\lfloor m/(r+1) \rfloor} \cdot 4^m$ and the repaired real-exponent bound $\frac{16}{15} (15/16)^{m/(r+1)} \cdot 4^m$.

## Source & Attribution

- **Title**: *The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate*
- **Author(s)**: Haihua Deng, Hexiang Huang, Guobiao Weng, Qing Xiang
- **Copyright**: Copyright © 2023 Haihua Deng, Hexiang Huang, Guobiao Weng, Qing Xiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04820 (`arXiv:2310.04820v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the compiled mathematical results and proofs of Haihua Deng, Hexiang Huang, Guobiao Weng, and Qing Xiang (*"The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate"*, `arXiv:2310.04820v1`, `main.tex`) in Lean 4 inside `namespace Papers.arxiv_2310_04820`.

All declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents | Source Location (`main.tex`) |
| --- | --- | --- |
| [`StorageCodes.lean`](Papers/arxiv_2310_04820/StorageCodes.lean) | Cayley graphs, binary linear storage codes (`A(Γ) + I`), code/matrix rates, `rank(A + J)` stability, generalized BCH family `F_n`, even-exponent rank invariance (`H_{2k,m}`) | Sec. 1 (L233–237), Sec. 2.1 (L257–300), Sec. 3 (L572–574) |
| [`CayleyBCH.lean`](Papers/arxiv_2310_04820/CayleyBCH.lean) | Vertex/edge counts, connectedness (`2^(m/2) + 1 > n`, `n = 2^r + 1`), triangle-freeness (`n = 3`, `n = 2^r + 1`, `n = 2^r - 1`) | Sec. 2.3 (L555–563), Sec. 3 (L581–643) |
| [`BinarySets.lean`](Papers/arxiv_2310_04820/BinarySets.lean) | Carryless sets `B_s`, recursion & closed form for `N_m` (`r = 1`), splitting & exponential bound for `N_m^{(r)}` (`r ≥ 1`) | Sec. 2.2 (L381–532), Sec. 4 (L699–760) |
| [`BCHUnitRate.lean`](Papers/arxiv_2310_04820/BCHUnitRate.lean) | Polynomial evaluation `W_{2^r+1,m} ↔ D_m^{(r)}`, `D_m^{(r)} = L R` factorization, unit-rate proofs for `F_3` (`r = 1`) and `F_{2^r+1}` (`r ≥ 1`) | Sec. 2.1 (L282–360), Sec. 4 (L669–695, L762–770) |
| [`PolynomialRank.lean`](Papers/arxiv_2310_04820/PolynomialRank.lean) | Hadamard/Kronecker rank bounds, Frobenius invariance, polynomial coefficient rank, unit-rate criterion `rank(d^{2^t-1}) < 4^t` | Sec. 5 (L772–894) |
| [`ComputationalEvaluators.lean`](Papers/arxiv_2310_04820/ComputationalEvaluators.lean) | Exposed kernel evaluators (`Nat`/`Bool`) for carryless block coverage, `ZMod 2` row-elimination checks, and tree-folded rank sums | Sec. 5 (L876–900) |
| [`ComputationalBlockMatrix.lean`](Papers/arxiv_2310_04820/ComputationalBlockMatrix.lean) | Block decomposition of `bchDiffPoly n ^ (P - 1)` into `blockMatrix n P A` blocks via carryless multinomial Lucas | Sec. 5 (L876–900) |
| [`ComputationalRankTheory.lean`](Papers/arxiv_2310_04820/ComputationalRankTheory.lean) | Soundness proofs linking kernel bitmask & row-basis certificates to `polyRank (bchDiffPoly n ^ (P - 1)) < 4^t` | Sec. 5 (L876–900) |
| [`ComputationalCert7.lean`](Papers/arxiv_2310_04820/ComputationalCert7.lean) | Kernel-verified rank bound `polyRank (bchDiffPoly 7 ^ 63) ≤ 3680 < 4096 = 4^6` | Sec. 5 (L895–900) |
| [`ComputationalCert11TablesA.lean`](Papers/arxiv_2310_04820/ComputationalCert11TablesA.lean)–[`C.lean`](Papers/arxiv_2310_04820/ComputationalCert11TablesC.lean), [`CertsA.lean`](Papers/arxiv_2310_04820/ComputationalCert11CertsA.lean)–[`B.lean`](Papers/arxiv_2310_04820/ComputationalCert11CertsB.lean), [`ComputationalCert11.lean`](Papers/arxiv_2310_04820/ComputationalCert11.lean) | Kernel-verified rank bound `polyRank (bchDiffPoly 11 ^ 127) ≤ 16382 < 16384 = 4^7` | Sec. 5 (L895–900) |
| [`ComputationalCert13TablesA.lean`](Papers/arxiv_2310_04820/ComputationalCert13TablesA.lean)–[`C.lean`](Papers/arxiv_2310_04820/ComputationalCert13TablesC.lean), [`Certs.lean`](Papers/arxiv_2310_04820/ComputationalCert13Certs.lean), [`ComputationalCert13.lean`](Papers/arxiv_2310_04820/ComputationalCert13.lean) | Kernel-verified rank bound `polyRank (bchDiffPoly 13 ^ 127) ≤ 16374 < 16384 = 4^7` | Sec. 5 (L895–900) |
| [`ComputationalUnitRate.lean`](Papers/arxiv_2310_04820/ComputationalUnitRate.lean) | Unit-rate theorems `F7_isUnitRateFamily`, `F11_isUnitRateFamily`, `F13_isUnitRateFamily`, and combined corollary | Sec. 5 (L895–900) |
| [`Errata.lean`](Papers/arxiv_2310_04820/Errata.lean) | Formal counterexamples on `bchGraph` and `bchCarrySum` for the two formalization notes in `arXiv:2310.04820v1` | Sec. 3 (L601–603, L608), Sec. 4 (L739–741, L757) |

Reusable paper-independent multinomial Lucas and carryless addition prerequisites were formalized in [`PaperLib/Combinatorics/Enumerative/MultinomialLucas.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/MultinomialLucas.lean).

## Scope

- **Verified scope**: All compiled definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2310.04820v1` (Sections 1–5) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Computational rank certificates (`F_7`, `F_{11}`, `F_{13}`)**: Instead of external Magma computations reporting exact ranks (`3256`, `15018`, `14442`), [`ComputationalCert7.lean`](Papers/arxiv_2310_04820/ComputationalCert7.lean), [`ComputationalCert11.lean`](Papers/arxiv_2310_04820/ComputationalCert11.lean), and [`ComputationalCert13.lean`](Papers/arxiv_2310_04820/ComputationalCert13.lean) establish machine-checked upper bounds (`3680 < 4^6`, `16382 < 4^7`, and `16374 < 4^7`) directly in the Lean kernel, which suffice for `polyRank_bchDiffPoly_* < 4^t` and unit rate via `isUnitRateFamily_of_polyRank_lt`.
- **Formalization notes**: Two mathematical statements in `arXiv:2310.04820v1` do not hold as stated (Section 3 L601–603 triangle-freeness condition and Section 4 L739–741 real-exponent bound for `N_m^{(r)}`); both are documented with verified counterexamples and adjusted formulations in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2310_04820/Errata.lean).

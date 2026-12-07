# Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in Banach Algebras

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhenhua Wang, *"Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in Banach Algebras"* (`arXiv:2306.13791v4`, 2023; v4 updated March 2025).

## Source & Attribution

- **Title**: *Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in Banach Algebras*
- **Author(s)**: Zhenhua Wang
- **Copyright**: Copyright © 2023 Zhenhua Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13791 (`arXiv:2306.13791v4`); arXiv quant-ph (2023; v4, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, error estimates, convergence theorems, and non-associative Jordan subalgebra extensions in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Banach algebra carrier & unit-norm-free estimates**: Unital Banach algebras over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ are modeled via `[RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸]`, with `NormedSpace.exp` for the exponential map. Both quantitative $O(1/n^2)$ Suzuki error bounds (`tsuzuki_jordan_estimate`, `tsuzuki_triple_estimate`), Suzuki's symmetrized estimate (`suzuki_symmetrized_estimate`), their closed Jordan subalgebra versions (`tsuzuki_jordan_estimate_closedJordanSubalgebra`, `tsuzuki_triple_estimate_closedJordanSubalgebra`), and all generalized Lie–Trotter limit formulas (`tendsto_suzukiJordanApprox`, `tendsto_suzukiJordanApprox_two`, `tendsto_suzukiTripleApprox`, `tendsto_suzukiSymmetrizedApprox`) hold unconditionally for every `[NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸]` without requiring `‖(1 : 𝔸)‖ ≤ 1` (using the unit-norm-free telescoping bound `norm_pow_sub_pow_le_of_sub_one_le`, with the quantitative bounds guarding only the natural-number denominator `hn : 0 < n`).
- **Complete coverage of `arXiv:2306.13791v4`**: Every mathematical result in `arXiv:2306.13791v4` is formalized: Section 1 definitions and norm bounds, Section 2 (Theorem 2.1 and Corollary 2.2), and Section 3 (Theorem 3.1, Remark 3.2, and Corollary 3.3).
- **Extensions beyond `arXiv:2306.13791v4`**: Motivated by Section 1's discussion of Jordan–Banach algebras, the symmetrized algebra `(𝔸, ∘)` is bridged directly to `NormSymAlg 𝕜 𝔸` (`JordanBanachAlgebra 𝕜 (NormSymAlg 𝕜 𝔸)`), and both $O(1/n^2)$ Suzuki estimates are transferred to closed unital Jordan subalgebras `PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)` and instantiated concretely on the non-associative Pauli JB-algebra `CStarAlgebra.selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`.

## Formalization Notes

- **Remark 3.2 indexing convention**: In Remark 3.2, the $(2p + 1)$-tuple reduction of Theorem 3.1 to Suzuki's symmetrized product takes `B : Fin (p + 1) → 𝔸` with $A_1 = B_1$ and $A_{2k} = A_{2k+1} = B_{k+1}/2$ for $1 \le k \le p$ (`symmetrizedTripleFamily`), clarifying the minor trailing subscript written as $B_p/2$ in the paper prose to $B_{p+1}/2$.
- **Unit-norm-free telescoping**: Because Lean's `[NormedRing 𝔸]` class does not assume `‖(1 : 𝔸)‖ ≤ 1`, the main error estimates avoid assuming `‖(1 : 𝔸)‖ ≤ 1` by bounding `‖C ^ n - D ^ n‖` through deviations `‖C - 1‖` and `‖D - 1‖` (`norm_pow_sub_pow_le_of_sub_one_le`), while intermediate helper bounds that require `‖(1 : 𝔸)‖ ≤ 1` (`norm_leftJordanIter_le`, `norm_leftJordanIter_exp_le`, `norm_nestedJordanTripleExpSeries_le`) take it explicitly as a hypothesis.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1 | Jordan product $A \circ B = (AB + BA)/2$, commutativity, submultiplicativity, Jordan triple product $\{ABC\} = (ABC + CBA)/2$, triple norm bound, unit-norm-free telescoping power bound, and bridges to `NormSymAlg 𝕜 𝔸` | `Papers.arxiv_2306_13791.JordanProduct` (`jordanProd`, `jordanProd_comm`, `norm_jordanProd_le`, `jordanTripleProd`, `jordanTripleProd_eq_assoc`, `norm_jordanTripleProd_le`, `norm_pow_sub_pow_le_of_sub_one_le`, `ofNormSym_jordanBanach_exp`) |
| Section 2, Theorem 2.1 | Left-iterated Jordan approximant $g_n(\{A_j\})$, unit-norm-free deviation and degree-2 Taylor remainder bounds, and $O(1/n^2)$ error estimate $\lVert \exp(\sum_{j=1}^m A_j) - g_n(\{A_j\}) \rVert \le \frac{1}{3n^2}(\sum_{j=1}^m \lVert A_j\rVert)^3 \exp(\sum_{j=1}^m \lVert A_j\rVert)$ | `Papers.arxiv_2306_13791.JordanProduct` (`leftJordanIter`, `suzukiJordanApprox`), `Papers.arxiv_2306_13791.SuzukiJordanEstimate` (`norm_leftJordanIter_exp_le`, `norm_leftJordanIter_exp_sub_one_le`, `norm_exp_sub_quadratic_le`, `norm_leftJordanIter_exp_sub_quadratic_le`, `tsuzuki_jordan_estimate`) |
| Section 2, Corollary 2.2 | Generalized Lie–Trotter product formula for $m$ elements via $g_n(\{A_j\})$ (deduced directly from Theorem 2.1) and $m = 2$ specialization $\exp(A+B) = \lim_{n \to \infty} [\frac{1}{2}(\exp(A/n)\exp(B/n) + \exp(B/n)\exp(A/n))]^n$ | `Papers.arxiv_2306_13791.SuzukiJordanEstimate` (`tendsto_suzukiJordanApprox`, `tendsto_suzukiJordanApprox_two`) |
| Section 3, Theorem 3.1 | Nested Jordan triple approximant $h_n(\{A_j\})$, homogeneous Taylor expansion, unit-norm-free deviation bound, and $O(1/n^2)$ error estimate for $2p + 1$ elements | `Papers.arxiv_2306_13791.JordanProduct` (`nestedJordanTripleIter`, `suzukiTripleApprox`), `Papers.arxiv_2306_13791.SuzukiTripleEstimate` (`nestedJordanTripleExpSeries`, `hasSum_nestedJordanTripleExpSeries`, `norm_nestedJordanTripleIter_exp_sub_one_le`, `norm_nestedJordanTripleIter_exp_sub_quadratic_le`, `tsuzuki_triple_estimate`) |
| Section 3, Remark 3.2 & Corollary 3.3 | Reduction of Theorem 3.1 to Suzuki's 1985 symmetrized exponential product approximation and generalized Lie–Trotter limits for $h_n$ (deduced directly from Theorem 3.1) and the symmetrized approximants | `Papers.arxiv_2306_13791.SuzukiTripleEstimate` (`symmetrizedTripleFamily`, `suzukiSymmetrizedIter`, `suzukiSymmetrizedApprox`, `suzuki_symmetrized_estimate`, `tendsto_suzukiTripleApprox`, `tendsto_suzukiSymmetrizedApprox`) |
| Extension beyond `arXiv:2306.13791v4` | Invariance of $\exp$, $g_n$, and $h_n$ in closed unital Jordan subalgebras `PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)`, both unit-norm-free $O(1/n^2)$ Suzuki bounds inside such Jordan–Banach subalgebras, and a non-associative Pauli JB-algebra witness | `Papers.arxiv_2306_13791.SuzukiTripleEstimate` (`exp_mem_closedJordanSubalgebra`, `suzukiJordanApprox_mem_closedJordanSubalgebra`, `suzukiTripleApprox_mem_closedJordanSubalgebra`, `tsuzuki_jordan_estimate_closedJordanSubalgebra`, `tsuzuki_triple_estimate_closedJordanSubalgebra`, `pauli_suzuki_witness`) |

## Upstream Infrastructure Reused

- `Mathlib.Analysis.Normed.Algebra.Exponential` (`NormedSpace.exp`, `NormedSpace.exp_series_hasSum_exp'`)
- `PaperLib.Analysis.JordanBanach.Basic` (`JordanBanachAlgebra`, `PaperLib.CommJordan.jordanTriple`, `PaperLib.CommJordan.ClosedJordanSubalgebra`)
- `PaperLib.Analysis.JordanBanach.Subalgebras` (`NormSymAlg`, `CStarAlgebra.selfAdjointSubalgebra`, `CStarAlgebra.pauliX`, `CStarAlgebra.pauliZ`)
- `PaperLib.Analysis.JordanBanach.Exponential` (`JordanBanach.exp`, `JordanBanach.expTail`, `JordanBanach.norm_expTail_le`, `JordanBanach.norm_exp_sub_one_le`, `Real.exp_sub_quadratic_le`)
- `PaperLib.Analysis.JordanBanach.LieTrotter` (`JordanBanach.leftJordanProd`, `JordanBanach.leftJordanExpSeries`, `JordanBanach.norm_leftJordanProd_exp_sub_expPartialSum_le`, `CStarAlgebra.pauli_lieTrotter_witness`)

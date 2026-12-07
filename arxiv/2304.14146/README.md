# A Kannappan-Sine Addition Law on Semigroups (`arXiv:2304.14146v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Non-vanishing hypothesis `f ≠ 0` in topological continuity statements (Proposition 4.3, lines 370–372, proof line 488; Theorem 4.4, lines 547–549, proof line 686)**:
   - **Preprint statement**: Proposition 4.3 states that if `S` is a topological semigroup and `f ∈ C(S)`, then `χ ∈ C(S)`, `A ∈ C(S \ I_χ)`, and `ρ ∈ C(P_χ)`. Theorem 4.4 similarly states that if `S` is a topological semigroup and `f ∈ C(S)`, then `g, χ, χ₁, χ₂ ∈ C(S)`, `A ∈ C(S \ I_χ)`, `f_{z₀} ∈ C(S \ S^2 z₀)`, and `ρ ∈ C(P_χ)`.
   - **Boundary observation**: In both proofs (line 488 and line 686), the authors explicitly invoke `f ≠ 0` (choosing `a ∈ S` with `f(a) ≠ 0` in Proposition 4.3, and writing "since `f ≠ 0`" in Theorem 4.4). When `f = 0`, `f ∈ C(S)` holds automatically, while `χ` in Proposition 4.3 and `g` (as well as `χ` in family (7) with `A = 0, ρ = 0`) in Theorem 4.4 need not be continuous.
   - **Lean formalization and counterexamples**: `IsKannappanSpecialSineLaw.continuous_witnesses` (`Papers/arxiv_2304_14146/SpecialSineLaw.lean`) and `IsKannappanSineLaw.continuous_right` / `IsKannappanSineLaw.continuous_witnesses` (`Papers/arxiv_2304_14146/MainTheorem.lean`) include the explicit hypothesis `hf0 : f ≠ 0`. In `Papers/arxiv_2304_14146/Errata.lean`:
     - `prop_t2_zero_continuity_counterexample` constructs `f = 0` and the discontinuous exponential `χ(x) = if x = 0 then 0 else 1` on the multiplicative topological semigroup `(ℝ, *)` with `z₀ = 1`.
     - `thm_t1_zero_continuity_counterexample` constructs `f = 0` and the discontinuous indicator `g(x) = if x = 0 then 1 else 0` on the multiplicative topological semigroup `(ℝ, *)` with `z₀ = 0`.

## Source & Attribution

- **Title**: *A Kannappan-sine addition law on semigroups*
- **Author(s)**: Ahmed Jafar, Omar Ajebbar, Elhoucien Elqorachi
- **Copyright**: Copyright © 2023 Ahmed Jafar, Omar Ajebbar, Elhoucien Elqorachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.14146 (`arXiv:2304.14146v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This Lean 4 formalization covers every compiled definition, lemma, proposition, and theorem in `A_Kannappan_sine_addition_law.tex` (`arXiv:2304.14146v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`Papers.arxiv_2304_14146.Defs`** (`Papers/arxiv_2304_14146/Defs.lean`):
  - Semigroup function classes (`IsAdditive`, `IsMultiplicative`, `IsExponential`, `IsCentral`, `IsAbelian`, and the two-generator characterization `isAbelian_iff_central_and_right_comm`).
  - Null ideal `I_χ = zeroIdeal χ`, non-zero subsemigroup `S \ I_χ = nonZeroSubsemigroup χ hχ`, product sets `T^2` (`sqSet`) and `T^2 * z₀` (`sqSetMulRight`), Ebanks residual set `P_χ` (`primeResidual`), and invariance under left, right, and two-sided multiplication by `S \ I_χ` (`mul_left_mem_primeResidual`, `mul_right_mem_primeResidual`, `mul_sandwich_mem_primeResidual`; Lemma 2.1).
  - Piecewise builders (`kannappanEbanksPiecewise`, `outsideSqMulRightPiecewise`) and functional equation predicates (`IsSineAddLaw`, `IsKannappanSineLaw`, `IsKannappanMulLaw`, `IsKannappanSineSubLaw`, `IsKannappanAddLaw`, `IsKannappanSpecialSineLaw`).
- **`Papers.arxiv_2304_14146.Preparatory`** (`Papers/arxiv_2304_14146/Preparatory.lean`):
  - Dedekind's linear independence of distinct exponential functions (`linearIndependent_isExponential`, `linearIndependent_fin_isExponential`; Lemma 3.1(a)) and linear independence of `{χ * A, χ}` on `S \ I_χ` (`linearIndependent_mul_additive_pair`; Lemma 3.1(b)).
  - Classification of solutions of `f (x * y * z₀) = f x + f y` (`isKannappanAddLaw_iff_exists_isAdditive`; Lemma 3.2), Stetkær's classification of non-zero solutions of `f (x * y * z₀) = f x * f y` (`isKannappanMulLaw_iff_of_ne_zero`), and Ebanks' classification of linearly independent solutions of the sine addition law (`isSineAddLaw_of_linearIndependent`).
- **`Papers.arxiv_2304_14146.SpecialSineLaw`** (`Papers/arxiv_2304_14146/SpecialSineLaw.lean`):
  - Reduction identities when `f z₀ = 0` or `f z₀ ≠ 0` (`IsKannappanSineLaw.eq_of_apply_right_eq_zero`, `IsKannappanSineLaw.exists_sq_eq_of_apply_right_ne_zero`; Lemma 4.1) and non-vanishing properties of `g z₀` and `g (z₀ * z₀)` (`IsKannappanSineLaw.apply_sq_eq_zero_of_apply_sq_ne_zero`, `IsKannappanSineLaw.apply_right_ne_zero_of_linearIndependent`, `IsKannappanSineLaw.apply_sq_ne_zero_of_apply_sq_eq_zero`; Lemma 4.2).
  - Complete piecewise classification, abelianness, and witness continuity for `f (x * y * z₀) = χ z₀ * f x * χ y + χ z₀ * f y * χ x` (`isSpecialKannappanSineLaw_iff`, `IsKannappanSpecialSineLaw.isAbelian`, `IsKannappanSpecialSineLaw.continuous_witnesses`; Proposition 4.3).
- **`Papers.arxiv_2304_14146.MainTheorem`** (`Papers/arxiv_2304_14146/MainTheorem.lean`):
  - Complete classification of all complex-valued solutions `(f, g)` of `f (x * y * z₀) = f x * g y + f y * g x` on an arbitrary semigroup `S` into the seven solution families (`isKannappanSineLaw_iff_solutionFamily`; Theorem 4.4), abelianness in families (2)–(5) and (7) (`isAbelian_of_kannappanSineFamily_two_to_five_or_seven`), continuity of `g` and all family witnesses on topological semigroups when `f ≠ 0` (`IsKannappanSineLaw.continuous_right`, `IsKannappanSineLaw.continuous_witnesses`), and a non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℂ` with non-central `z₀` (`kannappanSineLaw_nonabelian_witness`).
- **`Papers.arxiv_2304_14146.SkewSineLaw`** (`Papers/arxiv_2304_14146/SkewSineLaw.lean`):
  - Complete classification of solutions of `f (x * y * z₀) = f x * g y - f y * g x` (`isKannappanSineSubLaw_iff_solutionFamily`; Proposition 4.5).
- **`Papers.arxiv_2304_14146.Errata`** (`Papers/arxiv_2304_14146/Errata.lean`):
  - Topological semigroup counterexamples documenting the `f ≠ 0` boundary condition for continuity in Proposition 4.3 and Theorem 4.4 (`prop_t2_zero_continuity_counterexample`, `thm_t1_zero_continuity_counterexample`); see `## Formalization Notes`.

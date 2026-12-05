module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.IndexSets
public import Papers.arxiv_2306_09174.MixedBasis

/-!
# Mixed-Basis ANOVA Decomposition, Least-Squares Approximation, and Thresholding

Formalization of Section 3.1 (`\label{sec:3.1}`, lines 260–295), Section 3.2.2 (`\label{sec:3.2.2}`,
`\eqref{eq:5}`, lines 490–513), and Section 3.2.3 (`\label{sec:3.2.3}`, `\eqref{eq:25}`, lines
514–529) of Daniel Potts and Pascal Schröter, *ANOVA approximation with mixed tensor product basis
on scattered points* (`NFMT.tex`), built on
`Papers.«arxiv-2306.09174».IndexSets` and `Papers.«arxiv-2306.09174».MixedBasis`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Section 3.1: Mixed-basis ANOVA decomposition, variance, sensitivity, and thresholding**:
  * `hasSum_mixedHilbertBasis_repr`, `norm_sq_eq_tsum_mixedHilbertBasis_repr`,
    `repr_mixedAnovaTerm`, `hasSum_mixedAnovaTerm`, `sum_mixedAnovaTerm_eq`,
    `inner_mixedAnovaTerm_eq_zero_of_ne`, `sum_norm_sq_mixedAnovaTerm_eq`,
    `eq_mixedAnovaTerm_of_sum_eq`, `exists_dependsOn_coeFn_mixedAnovaTerm`.
  * `probVariance_mixedMeasure_eq_integral`, `probVariance_mixedMeasure_eq_weighted_integral`,
    `probVariance_mixedMeasure_eq_norm_sq_sub`, `probVariance_mixedMeasure_eq_tsum_ne_zero`,
    `probVariance_mixedAnovaTerm_empty`, `probVariance_mixedAnovaTerm_of_ne_empty`,
    `erratum_sec31_anovaTerm_empty_variance`.
  * `globalSensitivityIndex_mixed_nonneg`, `globalSensitivityIndex_mixed_le_one`,
    `globalSensitivityIndex_mixed_empty`, `sum_globalSensitivityIndex_mixed_univ_eq_one`,
    `sum_globalSensitivityIndex_mixed_eq_one`.
  * `norm_sq_sub_mixedAnovaTrunc`, `analyticThresholdSet`, `analyticThresholdSet_def`,
    `mem_analyticThresholdSet_iff`, `empty_notMem_analyticThresholdSet`,
    `norm_sq_sub_mixedAnovaTrunc_insert_empty_analyticThresholdSet_le`,
    `norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le`,
    `norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le_of_probMean_eq_zero`,
    `erratum_sec31_analyticThresholdSet_empty_omitted`.
* **Section 3.2.2: Least-squares approximation and normal equations**:
  * `mixedEvalSubspace`, `mixedEvalSubspace_def`, `mem_mixedEvalSubspace_iff`,
    `exists_leastSquares_coeff`, `leastSquares_coeff_iff_normalEq`,
    `leastSquares_coeff_unique_of_injective`, `eval_leastSquares_poly_at_test`.
* **Section 3.2.3: Grouped mixed polynomials, approximated GSIs, and thresholding**:
  * `groupedPolyLp`, `groupedPolyLp_def`, `groupedPolyFun`, `groupedPolyFun_def`,
    `toLp_groupedPolyFun_eq`, `groupedPolyLp_mem_mixedWienerSubmodule`,
    `mixedWienerRep_groupedPolyLp_eq`, `repr_groupedPolyLp`.
  * `anovaTerm_groupedPolyLp`, `probVariance_groupedPolyLp`,
    `probVariance_anovaTerm_groupedPolyLp_of_ne_empty`, `globalSensitivityIndex_groupedPolyLp`,
    `erratum_sec323_poly_gsi_empty`.
  * `thresholdTruncSet`, `thresholdTruncSet_def`, `mem_thresholdTruncSet_iff`,
    `thresholdTruncSet_subset`, `empty_notMem_thresholdTruncSet`.

## Source correspondence

* `NFMT.tex`:
  * Section `\label{sec:3.1}` (lines 260–295): mixed-basis expansion, Parseval identity, ANOVA
    terms, coordinate independence, variance decomposition, analytic global sensitivity indices,
    and thresholded ANOVA truncation.
  * Section `\label{sec:3.2.2}` (lines 490–513), `\eqref{eq:5}`: least-squares coefficient
    minimization on scattered nodes, normal equations, uniqueness under full column rank, and test
    node evaluation.
  * Section `\label{sec:3.2.3}` (lines 514–529), `\eqref{eq:25}`: approximated grouped mixed
    polynomials, approximated GSIs, and threshold truncation sets.

## Formalization notes

1. **Variance of the empty-subset ANOVA term (`\label{sec:3.1}`, line 284)**: `NFMT.tex` states
   `σ²(f_u) = ∑_{k ≠ 0} |c_k(f_u)|² = ∑_{supp k = u} |c_k(f_u)|² = ‖f_u‖_{L²}²` for every subset
   `u ⊆ [d]`. At `u = ∅`, `supp k = ∅` selects `k = 0`, so `σ²(f_∅) = 0` whereas
   `‖f_∅‖_{L²}² = |c_0(f)|²`. `Papers.«arxiv-2306.09174».erratum_sec31_anovaTerm_empty_variance`
   provides an explicit counterexample on `![BasisKind.exp]` with constant function `1`, where
   `σ²(f_∅) = 0` and `‖f_∅‖_{L²}² = 1`.
2. **Threshold truncation set omitting `\emptyset` (`\label{sec:3.1}`, line 294)**: `NFMT.tex` sets
   `U = {u ⊂ [d] | ρ(u, f) > θ}` for `θ ∈ [0, 1)`. Since `ρ(∅, f) = 0 ≤ θ` for `0 ≤ θ`,
   `∅ ∉ U` (`Papers.«arxiv-2306.09174».empty_notMem_analyticThresholdSet`), so `‖f - T_U f‖_{L²}²`
   retains the mean energy `|c_0(f)|²`
   (`Papers.«arxiv-2306.09174».norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le`,
   `Papers.«arxiv-2306.09174».erratum_sec31_analyticThresholdSet_empty_omitted`) unless `∅` is
   inserted into `U`
   (`Papers.«arxiv-2306.09174».norm_sq_sub_mixedAnovaTrunc_insert_empty_analyticThresholdSet_le`) or
   `probMean (mixedMeasure sig) f = 0`.
3. **Approximated polynomial GSI formula at `u = ∅` (`\label{sec:3.2.3}`, line 521)**:
   `NFMT.tex` writes `ρ(u, f^d) = (∑_{k ∈ Ĩ(N^u)} |f̂_k|²) / (∑_{k ∈ I(U_{d_s}) \ {0}} |f̂_k|²)`
   for all `u ∈ U_{d_s}`. At `u = ∅` with `N^∅ = 0`, `Ĩ(0) = {0}`, so the ratio equals
   `|f̂_0|² / σ²(f^d)`, whereas `ρ(∅, f^d) = 0`.
   `Papers.«arxiv-2306.09174».erratum_sec323_poly_gsi_empty` exhibits this discrepancy
   (`0` vs `1 / 3`) on `![BasisKind.exp]` with `U = {∅, {0}}` and bandwidth `4` on `{0}`.
-/

public section

namespace Papers.arxiv_2306_09174

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Mixed-Basis ANOVA Decomposition, Variance, Sensitivity, and Thresholding -/

section MixedAnovaDecomposition

variable {ι : Type*} [Fintype ι] (sig : ι → BasisKind)

/-- Unconditional `L²(mixedMeasure sig)` series expansion of `f` in `mixedHilbertBasis sig`. -/
theorem hasSum_mixedHilbertBasis_repr (f : Lp ℂ 2 (mixedMeasure sig)) :
    HasSum (fun k ↦ (mixedHilbertBasis sig).repr f k • mixedHilbertBasis sig k) f :=
  (mixedHilbertBasis sig).hasSum_repr f

/-- Parseval identity for `mixedHilbertBasis sig` in `L²(mixedMeasure sig)`. -/
theorem norm_sq_eq_tsum_mixedHilbertBasis_repr (f : Lp ℂ 2 (mixedMeasure sig)) :
    ‖f‖ ^ 2 = ∑' k, ‖(mixedHilbertBasis sig).repr f k‖ ^ 2 := by
  simpa only [basisCoeff_apply] using (tsum_sq_norm_basisCoeff (mixedHilbertBasis sig) f).symm

/-- Basis-coordinate formula for mixed ANOVA terms. -/
@[simp, grind =]
theorem repr_mixedAnovaTerm [DecidableEq ι] (u : Finset ι) (f : Lp ℂ 2 (mixedMeasure sig))
    (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr
        (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f) k =
      if Function.coeffSupp k = u then (mixedHilbertBasis sig).repr f k else 0 := by
  rw [mixedHilbertBasis_def]
  exact repr_anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f k

/-- Series expansion of a mixed ANOVA term over multi-indices of support `u`. -/
theorem hasSum_mixedAnovaTerm (u : Finset ι) (f : Lp ℂ 2 (mixedMeasure sig)) :
    HasSum
      (fun k : {k : MixedIndex sig // Function.coeffSupp k = u} ↦
        (mixedHilbertBasis sig).repr f k.1 • mixedHilbertBasis sig k.1)
      (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f) := by
  rw [mixedHilbertBasis_def]
  exact hasSum_anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f

/-- Orthogonal mixed ANOVA decomposition `f = ∑ u, anovaTerm ... u f` in `L²(mixedMeasure sig)`.
-/
theorem sum_mixedAnovaTerm_eq (f : Lp ℂ 2 (mixedMeasure sig)) :
    ∑ u : Finset ι,
        anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f =
      f :=
  sum_anovaTerm_eq (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) f

/-- Distinct mixed ANOVA terms are orthogonal in `L²(mixedMeasure sig)`. -/
theorem inner_mixedAnovaTerm_eq_zero_of_ne {u v : Finset ι} (huv : u ≠ v)
    (f g : Lp ℂ 2 (mixedMeasure sig)) :
    inner ℂ
        (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f)
        (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) v g) =
      0 :=
  inner_anovaTerm_eq_zero_of_ne (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) huv f g

/-- Pythagorean norm decomposition across all mixed ANOVA terms. -/
theorem sum_norm_sq_mixedAnovaTerm_eq (f : Lp ℂ 2 (mixedMeasure sig)) :
    ∑ u : Finset ι,
        ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f‖ ^ 2 =
      ‖f‖ ^ 2 :=
  sum_norm_sq_anovaTerm_eq (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) f

/-- Uniqueness of the mixed ANOVA decomposition: any family `h u ∈ anovaSubmodule ... u` summing
to `f` coincides termwise with `anovaTerm ... u f`. -/
theorem eq_mixedAnovaTerm_of_sum_eq {f : Lp ℂ 2 (mixedMeasure sig)}
    {h : Finset ι → Lp ℂ 2 (mixedMeasure sig)}
    (hmem : ∀ u, h u ∈ anovaSubmodule (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u)
    (hsum : ∑ u : Finset ι, h u = f) (u : Finset ι) :
    h u = anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f :=
  eq_anovaTerm_of_sum_eq (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) hmem hsum u

/-- Every mixed ANOVA term admits a measurable representative depending only on the coordinates in
`u`. -/
theorem exists_dependsOn_coeFn_mixedAnovaTerm (u : Finset ι) (f : Lp ℂ 2 (mixedMeasure sig)) :
    ∃ g : MixedDomain sig → ℂ,
      Measurable g ∧
        g =ᵐ[mixedMeasure sig]
          ⇑(anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f) ∧
        DependsOn g (u : Set ι) :=
  exists_dependsOn_coeFn_anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
    (fun j ↦ (sig j).hilbertBasis_zero_ae_one) u f

/-- Integral expression for the variance of `f ∈ L²(mixedMeasure sig)` centered at the zeroth
mixed-basis coefficient. -/
theorem probVariance_mixedMeasure_eq_integral (f : Lp ℂ 2 (mixedMeasure sig)) :
    probVariance (mixedMeasure sig) f =
      ∫ x, ‖f x - (mixedHilbertBasis sig).repr f 0‖ ^ 2 ∂mixedMeasure sig := by
  rw [probVariance_def, mixedHilbertBasis_def,
    repr_piHilbertBasis_zero_eq_probMean (fun j ↦ (sig j).measure)
      (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f]

/-- Weighted reference-measure integral expression for the variance of `f ∈ L²(mixedMeasure sig)`
with explicit density `mixedWeightReal sig`. -/
theorem probVariance_mixedMeasure_eq_weighted_integral (f : Lp ℂ 2 (mixedMeasure sig)) :
    probVariance (mixedMeasure sig) f =
      ∫ x, mixedWeightReal sig x *
        ‖f x - (mixedHilbertBasis sig).repr f 0‖ ^ 2 ∂mixedRefMeasure sig := by
  rw [probVariance_mixedMeasure_eq_integral, integral_mixedMeasure]
  rfl

/-- Bias-variance identity `σ²(f) = ‖f‖² - |c₀(f)|²` for `f ∈ L²(mixedMeasure sig)`. -/
theorem probVariance_mixedMeasure_eq_norm_sq_sub (f : Lp ℂ 2 (mixedMeasure sig)) :
    probVariance (mixedMeasure sig) f =
      ‖f‖ ^ 2 - ‖(mixedHilbertBasis sig).repr f 0‖ ^ 2 := by
  rw [probVariance_eq_norm_sq_sub_norm_probMean_sq, mixedHilbertBasis_def,
    repr_piHilbertBasis_zero_eq_probMean (fun j ↦ (sig j).measure)
      (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f]

/-- Parseval series formula for the variance of `f ∈ L²(mixedMeasure sig)` over nonzero mixed
multi-indices. -/
theorem probVariance_mixedMeasure_eq_tsum_ne_zero (f : Lp ℂ 2 (mixedMeasure sig)) :
    probVariance (mixedMeasure sig) f =
      ∑' k : {k : MixedIndex sig // k ≠ 0}, ‖(mixedHilbertBasis sig).repr f k.1‖ ^ 2 := by
  rw [mixedHilbertBasis_def]
  exact probVariance_eq_tsum_ne_zero (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f

/-- Variance of the empty-subset mixed ANOVA term is zero. -/
@[simp]
theorem probVariance_mixedAnovaTerm_empty (f : Lp ℂ 2 (mixedMeasure sig)) :
    probVariance (mixedMeasure sig)
        (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅ f) =
      0 :=
  probVariance_anovaTerm_empty (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
    (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f

/-- For every nonempty coordinate subset `u ≠ ∅`, the variance of the mixed ANOVA term equals its
squared `L²` norm and the Parseval sum over `coeffSupp k = u`. -/
theorem probVariance_mixedAnovaTerm_of_ne_empty {u : Finset ι} (hu : u ≠ ∅)
    (f : Lp ℂ 2 (mixedMeasure sig)) :
    probVariance (mixedMeasure sig)
          (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f) =
        ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f‖ ^ 2 ∧
      ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f‖ ^ 2 =
        ∑' k : {k : MixedIndex sig // Function.coeffSupp k = u},
          ‖(mixedHilbertBasis sig).repr f k.1‖ ^ 2 := by
  refine ⟨probVariance_anovaTerm_of_ne_empty (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) hu f, ?_⟩
  rw [mixedHilbertBasis_def]
  exact norm_sq_anovaTerm_eq_tsum (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f

/-- Counterexample for empty-subset ANOVA variance: on `![BasisKind.exp]` and the constant
function `1`, the `∅`-th ANOVA term has variance `0` while its squared `L²` norm is `1`. -/
theorem erratum_sec31_anovaTerm_empty_variance :
    let sig : Fin 1 → BasisKind := ![BasisKind.exp]
    let f : Lp ℂ 2 (mixedMeasure sig) := Lp.const 2 (mixedMeasure sig) (1 : ℂ)
    probVariance (mixedMeasure sig)
        (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅ f) = 0 ∧
      ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅ f‖ ^ 2 = 1 := by
  intro sig f
  refine ⟨probVariance_mixedAnovaTerm_empty sig f, ?_⟩
  have hempty :
      anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅ f = f := by
    rw [anovaTerm_empty_eq_const (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
      (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f]
    simp [f]
  rw [hempty, Lp.norm_const' 2 (mixedMeasure sig) (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- Every mixed global sensitivity index is nonnegative. -/
theorem globalSensitivityIndex_mixed_nonneg (u : Finset ι) (f : Lp ℂ 2 (mixedMeasure sig)) :
    0 ≤ globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f :=
  globalSensitivityIndex_nonneg (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f

/-- Every mixed global sensitivity index is at most `1`. -/
theorem globalSensitivityIndex_mixed_le_one (u : Finset ι) (f : Lp ℂ 2 (mixedMeasure sig)) :
    globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f ≤ 1 :=
  globalSensitivityIndex_le_one (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
    (fun j ↦ (sig j).hilbertBasis_zero_ae_one) u f

/-- The mixed global sensitivity index of `∅` is `0`. -/
@[simp]
theorem globalSensitivityIndex_mixed_empty (f : Lp ℂ 2 (mixedMeasure sig)) :
    globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅ f = 0 :=
  globalSensitivityIndex_empty (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
    (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f

/-- Under positive total variance, the mixed global sensitivity indices over all subsets sum to
`1`. -/
theorem sum_globalSensitivityIndex_mixed_univ_eq_one {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : 0 < probVariance (mixedMeasure sig) f) :
    ∑ u : Finset ι,
        globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f =
      1 :=
  sum_globalSensitivityIndex_univ_eq_one (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) hf

/-- Under positive total variance, the mixed global sensitivity indices over nonempty subsets sum
to `1`. -/
theorem sum_globalSensitivityIndex_mixed_eq_one [DecidableEq ι] {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : 0 < probVariance (mixedMeasure sig) f) :
    ∑ u ∈ Finset.univ.erase ∅,
        globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f =
      1 :=
  sum_globalSensitivityIndex_eq_one (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
    (fun j ↦ (sig j).hilbertBasis_zero_ae_one) hf

/-- Squared `L²` truncation error formula for `anovaTrunc` in the mixed basis. -/
theorem norm_sq_sub_mixedAnovaTrunc (U : Finset (Finset ι)) (f : Lp ℂ 2 (mixedMeasure sig)) :
    ‖f - anovaTrunc (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) U f‖ ^ 2 =
      ‖f‖ ^ 2 -
        ∑ u ∈ U, ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f‖ ^ 2 :=
  norm_sq_sub_anovaTrunc (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) U f

/-- Analytic threshold truncation set `U = {u | ρ(u, f) > θ}` defined from global sensitivity
indices. -/
noncomputable def analyticThresholdSet (f : Lp ℂ 2 (mixedMeasure sig)) (θ : ℝ) :
    Finset (Finset ι) :=
  let _ := Classical.decPred fun u : Finset ι ↦
    θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f
  Finset.univ.filter fun u : Finset ι ↦
    θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f

/-- Defining equation for `Papers.«arxiv-2306.09174».analyticThresholdSet`. -/
theorem analyticThresholdSet_def (f : Lp ℂ 2 (mixedMeasure sig)) (θ : ℝ)
    [DecidablePred fun u : Finset ι ↦
      θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f] :
    analyticThresholdSet sig f θ =
      Finset.univ.filter fun u : Finset ι ↦
        θ <
          globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f := by
  unfold analyticThresholdSet
  have hdec :
      (Classical.decPred fun u : Finset ι ↦
        θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f) =
        ‹_› := Subsingleton.elim _ _
  dsimp only
  rw [hdec]

/-- Membership characterization for `Papers.«arxiv-2306.09174».analyticThresholdSet`. -/
@[simp, grind =]
theorem mem_analyticThresholdSet_iff (f : Lp ℂ 2 (mixedMeasure sig)) (θ : ℝ) (u : Finset ι) :
    u ∈ analyticThresholdSet sig f θ ↔
      θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f := by
  classical
  simp only [analyticThresholdSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `0 ≤ θ`, the empty subset does not belong to `analyticThresholdSet sig f θ`. -/
theorem empty_notMem_analyticThresholdSet (f : Lp ℂ 2 (mixedMeasure sig)) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ∅ ∉ analyticThresholdSet sig f θ := by
  rw [mem_analyticThresholdSet_iff, globalSensitivityIndex_mixed_empty]
  exact not_lt.mpr hθ

private lemma sum_omitted_mixedAnovaTerm_norm_sq_le [DecidableEq ι]
    (f : Lp ℂ 2 (mixedMeasure sig)) (θ : ℝ) :
    ∑ u ∈ (Finset.univ \ analyticThresholdSet sig f θ).erase ∅,
        ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f‖ ^ 2 ≤
      ((Finset.univ \ analyticThresholdSet sig f θ).erase ∅).card * θ *
        probVariance (mixedMeasure sig) f := by
  have hterm :
      ∀ u ∈ (Finset.univ \ analyticThresholdSet sig f θ).erase ∅,
        ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f‖ ^ 2 ≤
          θ * probVariance (mixedMeasure sig) f := by
    intro u hu
    have hne : u ≠ ∅ := Finset.ne_of_mem_erase hu
    have hnot : u ∉ analyticThresholdSet sig f θ :=
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).2
    have hle :
        globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f ≤
          θ :=
      not_lt.mp fun hlt ↦ hnot ((mem_analyticThresholdSet_iff sig f θ u).mpr hlt)
    rw [← (probVariance_mixedAnovaTerm_of_ne_empty sig hne f).1]
    by_cases hvar : probVariance (mixedMeasure sig) f = 0
    · have hsum :
          ∑ v : Finset ι,
              probVariance (mixedMeasure sig)
                (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) v f) =
            0 := by
        rw [sum_probVariance_anovaTerm_eq (fun j ↦ (sig j).measure)
          (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f, hvar]
      have hu0 :
          probVariance (mixedMeasure sig)
              (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u f) =
            0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
          probVariance_nonneg (mixedMeasure sig) _).mp hsum u (Finset.mem_univ u)
      rw [hu0, hvar, mul_zero]
    · have hpos : 0 < probVariance (mixedMeasure sig) f :=
        lt_of_le_of_ne (probVariance_nonneg (mixedMeasure sig) f) (Ne.symm hvar)
      rw [globalSensitivityIndex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvar,
        div_le_iff₀ hpos] at hle
      exact hle
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- When `∅` is included alongside `analyticThresholdSet sig f θ`, the squared `L²` truncation
error is bounded by the number of omitted nonempty subsets times `θ * σ²(f)`. -/
theorem norm_sq_sub_mixedAnovaTrunc_insert_empty_analyticThresholdSet_le [DecidableEq ι]
    (f : Lp ℂ 2 (mixedMeasure sig)) (θ : ℝ) :
    ‖f -
        anovaTrunc (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
          (insert ∅ (analyticThresholdSet sig f θ)) f‖ ^ 2 ≤
      ((Finset.univ \ analyticThresholdSet sig f θ).erase ∅).card * θ *
        probVariance (mixedMeasure sig) f := by
  rw [norm_sq_sub_anovaTrunc_eq_sum_compl]
  have hcompl :
      (insert ∅ (analyticThresholdSet sig f θ))ᶜ =
        (Finset.univ \ analyticThresholdSet sig f θ).erase ∅ := by
    ext u; simp [Finset.mem_erase, Finset.mem_sdiff]
  rw [hcompl]
  exact sum_omitted_mixedAnovaTerm_norm_sq_le sig f θ

/-- Exact squared `L²` truncation error bound for `analyticThresholdSet sig f θ` when `0 ≤ θ`:
retains the constant mean energy `‖repr f 0‖²` (since `∅ ∉ analyticThresholdSet sig f θ`) plus
the omitted nonempty variance bound. -/
theorem norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le [DecidableEq ι]
    (f : Lp ℂ 2 (mixedMeasure sig)) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖f -
        anovaTrunc (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
          (analyticThresholdSet sig f θ) f‖ ^ 2 ≤
      ‖(mixedHilbertBasis sig).repr f 0‖ ^ 2 +
        ((Finset.univ \ analyticThresholdSet sig f θ).erase ∅).card * θ *
          probVariance (mixedMeasure sig) f := by
  rw [norm_sq_sub_anovaTrunc_eq_sum_compl]
  have hcompl :
      (analyticThresholdSet sig f θ)ᶜ = Finset.univ \ analyticThresholdSet sig f θ := by
    ext u; simp
  have hmem : (∅ : Finset ι) ∈ Finset.univ \ analyticThresholdSet sig f θ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ ∅, empty_notMem_analyticThresholdSet sig f hθ⟩
  have hnorm0 :
      ‖anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅ f‖ ^ 2 =
        ‖(mixedHilbertBasis sig).repr f 0‖ ^ 2 := by
    rw [anovaTerm_empty_eq_const (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
      (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f,
      Lp.norm_const' 2 (mixedMeasure sig) _ two_ne_zero ENNReal.ofNat_ne_top,
      mixedHilbertBasis_def,
      repr_piHilbertBasis_zero_eq_probMean (fun j ↦ (sig j).measure)
        (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f]
    simp
  rw [hcompl, ← Finset.add_sum_erase _ _ hmem, hnorm0]
  gcongr
  exact sum_omitted_mixedAnovaTerm_norm_sq_le sig f θ

/-- When `probMean (mixedMeasure sig) f = 0` and `0 ≤ θ`, the squared `L²` truncation error of
`analyticThresholdSet sig f θ` satisfies the pure variance-tail bound without an extra mean term. -/
theorem norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le_of_probMean_eq_zero [DecidableEq ι]
    {f : Lp ℂ 2 (mixedMeasure sig)} (hmean : probMean (mixedMeasure sig) f = 0) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ‖f -
        anovaTrunc (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
          (analyticThresholdSet sig f θ) f‖ ^ 2 ≤
      ((Finset.univ \ analyticThresholdSet sig f θ).erase ∅).card * θ *
        probVariance (mixedMeasure sig) f := by
  have h0 : (mixedHilbertBasis sig).repr f 0 = 0 := by
    rw [mixedHilbertBasis_def, repr_piHilbertBasis_zero_eq_probMean (fun j ↦ (sig j).measure)
      (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f, hmean]
  have hle := norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le sig f hθ
  simpa [h0] using hle

/-- Erratum witness showing why the `u = ∅` mean energy is unavoidable in
`norm_sq_sub_mixedAnovaTrunc_analyticThresholdSet_le`: for `sig = ![BasisKind.exp]`,
`f = Lp.const 2 (mixedMeasure sig) 1`, and `θ = 0`, `analyticThresholdSet sig f 0 = ∅` and the
truncation error is `1`, while the omitted nonempty variance bound is `0`. -/
theorem erratum_sec31_analyticThresholdSet_empty_omitted :
    let sig : Fin 1 → BasisKind := ![BasisKind.exp]
    let f : Lp ℂ 2 (mixedMeasure sig) := Lp.const 2 (mixedMeasure sig) (1 : ℂ)
    analyticThresholdSet sig f 0 = ∅ ∧
      ‖f -
          anovaTrunc (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis)
            (analyticThresholdSet sig f 0) f‖ ^ 2 = 1 ∧
      ((Finset.univ \ analyticThresholdSet sig f 0).erase ∅).card * (0 : ℝ) *
          probVariance (mixedMeasure sig) f = 0 := by
  intro sig f
  have hset : analyticThresholdSet sig f 0 = ∅ := by
    ext u
    simp only [mem_analyticThresholdSet_iff, Finset.notMem_empty, iff_false, not_lt]
    rw [globalSensitivityIndex_def, probVariance_const]
    simp
  refine ⟨hset, ?_, by simp⟩
  rw [hset, anovaTrunc_apply, Finset.sum_empty, sub_zero,
    Lp.norm_const' 2 (mixedMeasure sig) (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]
  simp

end MixedAnovaDecomposition

/-! ### 2. Least-Squares Approximation and Normal Equations -/

section LeastSquaresApproximation

/-- Column-span subspace of `EuclideanSpace ℂ ιX` spanned by the columns of
`mixedEvalMatrix sig X I`. -/
def mixedEvalSubspace {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) :
    Submodule ℂ (EuclideanSpace ℂ ιX) :=
  Submodule.span ℂ
    (Set.range fun k : I ↦ WithLp.toLp 2 (fun j : ιX ↦ mixedModeFun sig k.1 (X j)))

/-- Defining equation for `Papers.«arxiv-2306.09174».mixedEvalSubspace`. -/
theorem mixedEvalSubspace_def {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) :
    mixedEvalSubspace sig X I =
      Submodule.span ℂ
        (Set.range fun k : I ↦ WithLp.toLp 2 (fun j : ιX ↦ mixedModeFun sig k.1 (X j))) := by
  unfold mixedEvalSubspace; rfl

private lemma toLp_mixedEvalMatrix_mulVec_eq {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) (c : I → ℂ) :
    WithLp.toLp 2 (mixedEvalMatrix sig X I *ᵥ c) =
      ∑ k : I, c k • WithLp.toLp 2 (fun j : ιX ↦ mixedModeFun sig k.1 (X j)) := by
  ext j; simp [mixedEvalMatrix_mulVec]

/-- Membership in `mixedEvalSubspace sig X I` is equivalent to lying in the column range of
`mixedEvalMatrix sig X I`. -/
theorem mem_mixedEvalSubspace_iff {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) (v : EuclideanSpace ℂ ιX) :
    v ∈ mixedEvalSubspace sig X I ↔
      ∃ c : I → ℂ, v = WithLp.toLp 2 (mixedEvalMatrix sig X I *ᵥ c) := by
  classical
  constructor
  · intro hv
    rw [mixedEvalSubspace_def] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro - ⟨k, rfl⟩
      refine ⟨fun k' ↦ if k' = k then 1 else 0, ?_⟩
      rw [toLp_mixedEvalMatrix_mulVec_eq]; simp
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩; ext j; simp [Matrix.mulVec_add]
    · rintro a _ _ ⟨c, rfl⟩
      refine ⟨a • c, ?_⟩; ext j; simp [Matrix.mulVec_smul]
  · rintro ⟨c, rfl⟩
    rw [toLp_mixedEvalMatrix_mulVec_eq, mixedEvalSubspace_def]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma residual_sum_eq_norm_sq {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (y : ιX → ℂ) (c : I → ℂ) :
    ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c) j‖ ^ 2 =
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (mixedEvalMatrix sig X I *ᵥ c)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma inner_sub_eq_zero_iff_normalEq {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (y : ιX → ℂ) (c₀ : I → ℂ) :
    (∀ w ∈ mixedEvalSubspace sig X I,
        ⟪WithLp.toLp 2 y - WithLp.toLp 2 (mixedEvalMatrix sig X I *ᵥ c₀), w⟫_ℂ = 0) ↔
      ((mixedEvalMatrix sig X I)ᴴ * mixedEvalMatrix sig X I) *ᵥ c₀ =
        (mixedEvalMatrix sig X I)ᴴ *ᵥ y := by
  let Φ := mixedEvalMatrix sig X I
  let r : ιX → ℂ := y - Φ *ᵥ c₀
  have hr : WithLp.toLp 2 y - WithLp.toLp 2 (Φ *ᵥ c₀) = WithLp.toLp 2 r := rfl
  have hcol : ∀ k : I,
      ⟪WithLp.toLp 2 (fun j : ιX ↦ mixedModeFun sig k.1 (X j)), WithLp.toLp 2 r⟫_ℂ =
        (Φᴴ *ᵥ r) k := by
    intro k
    rw [EuclideanSpace.inner_toLp_toLp, mixedEvalMatrix_conjTranspose_mulVec]
    simp [dotProduct, r]
  constructor
  · intro horth
    have hzero : Φᴴ *ᵥ r = 0 := by
      ext k
      rw [← hcol k, Pi.zero_apply, inner_eq_zero_symm, ← hr]
      refine horth _ ?_
      rw [mixedEvalSubspace_def]
      exact Submodule.subset_span ⟨k, rfl⟩
    have hsub : Φᴴ *ᵥ y - Φᴴ *ᵥ (Φ *ᵥ c₀) = 0 := by
      simpa [r, Matrix.mulVec_sub] using hzero
    simpa only [Φ, Matrix.mulVec_mulVec] using (sub_eq_zero.mp hsub).symm
  · intro hnorm w hw
    have hzero : Φᴴ *ᵥ r = 0 := by
      have hmul : Φᴴ *ᵥ (Φ *ᵥ c₀) = Φᴴ *ᵥ y := by
        simpa [Φ, Matrix.mulVec_mulVec] using hnorm
      rw [show r = y - Φ *ᵥ c₀ from rfl, Matrix.mulVec_sub, hmul, sub_self]
    change ⟪WithLp.toLp 2 y - WithLp.toLp 2 (Φ *ᵥ c₀), w⟫_ℂ = 0
    rw [hr]
    rw [mixedEvalSubspace_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro - ⟨k, rfl⟩
      rw [inner_eq_zero_symm, hcol k, hzero, Pi.zero_apply]
    · exact inner_zero_right _
    · intro w₁ w₂ _ _ h1 h2
      rw [inner_add_right, h1, h2, add_zero]
    · intro a w₁ _ h1
      rw [inner_smul_right, h1, mul_zero]

/-- Characterization of least-squares minimizers via the normal equations: `c₀` minimizes
`∑ j, ‖y j - (Φ *ᵥ c) j‖²` over all `c : I → ℂ` if and only if `(Φᴴ * Φ) *ᵥ c₀ = Φᴴ *ᵥ y`. -/
theorem leastSquares_coeff_iff_normalEq {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (y : ιX → ℂ) (c₀ : I → ℂ) :
    (∀ c : I → ℂ,
        ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c₀) j‖ ^ 2 ≤
          ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c) j‖ ^ 2) ↔
      ((mixedEvalMatrix sig X I)ᴴ * mixedEvalMatrix sig X I) *ᵥ c₀ =
        (mixedEvalMatrix sig X I)ᴴ *ᵥ y := by
  let Φ := mixedEvalMatrix sig X I
  let K := mixedEvalSubspace sig X I
  let yLp : EuclideanSpace ℂ ιX := WithLp.toLp 2 y
  let v₀ : EuclideanSpace ℂ ιX := WithLp.toLp 2 (Φ *ᵥ c₀)
  have hv₀ : v₀ ∈ K := (mem_mixedEvalSubspace_iff sig X I v₀).mpr ⟨c₀, rfl⟩
  rw [← inner_sub_eq_zero_iff_normalEq]
  constructor
  · intro hmin
    let p := K.starProjection yLp
    obtain ⟨cp, hcp⟩ := (mem_mixedEvalSubspace_iff sig X I p).mp (K.starProjection_apply_mem yLp)
    have hle_sq : ‖yLp - v₀‖ ^ 2 ≤ ‖yLp - p‖ ^ 2 := by
      simpa only [residual_sum_eq_norm_sq, yLp, v₀, hcp] using hmin cp
    have horth : inner ℂ (yLp - p) (p - v₀) = 0 :=
      Submodule.starProjection_inner_eq_zero yLp (p - v₀)
        (K.sub_mem (K.starProjection_apply_mem yLp) hv₀)
    have hpyth : ‖yLp - v₀‖ ^ 2 = ‖yLp - p‖ ^ 2 + ‖p - v₀‖ ^ 2 := by
      rw [show yLp - v₀ = (yLp - p) + (p - v₀) by abel]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hpv : p - v₀ = 0 := by
      have hsq0 : ‖p - v₀‖ ^ 2 ≤ 0 := by linarith
      have hsq_eq : ‖p - v₀‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
    have hv₀_eq : v₀ = p := (sub_eq_zero.mp hpv).symm
    intro w hw
    change ⟪yLp - v₀, w⟫_ℂ = 0
    rw [hv₀_eq]
    exact Submodule.starProjection_inner_eq_zero yLp w hw
  · intro horth c
    let v : EuclideanSpace ℂ ιX := WithLp.toLp 2 (Φ *ᵥ c)
    have hv : v ∈ K := (mem_mixedEvalSubspace_iff sig X I v).mpr ⟨c, rfl⟩
    have hdiff : v₀ - v ∈ K := K.sub_mem hv₀ hv
    have hpyth : ‖yLp - v‖ ^ 2 = ‖yLp - v₀‖ ^ 2 + ‖v₀ - v‖ ^ 2 := by
      rw [show yLp - v = (yLp - v₀) + (v₀ - v) by abel]
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth (v₀ - v) hdiff)
    rw [residual_sum_eq_norm_sq, residual_sum_eq_norm_sq]
    change ‖yLp - v₀‖ ^ 2 ≤ ‖yLp - v‖ ^ 2
    linarith [sq_nonneg ‖v₀ - v‖]

/-- Existence of a least-squares coefficient vector `c₀ : I → ℂ` minimizing the discrete `ℓ²`
residual and satisfying the normal equations `Φᴴ *ᵥ (Φ *ᵥ c₀) = Φᴴ *ᵥ y`. -/
theorem exists_leastSquares_coeff {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (y : ιX → ℂ) :
    ∃ c₀ : I → ℂ,
      (∀ c : I → ℂ,
        ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c₀) j‖ ^ 2 ≤
          ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c) j‖ ^ 2) ∧
      (mixedEvalMatrix sig X I)ᴴ *ᵥ (mixedEvalMatrix sig X I *ᵥ c₀) =
        (mixedEvalMatrix sig X I)ᴴ *ᵥ y := by
  let K := mixedEvalSubspace sig X I
  let yLp : EuclideanSpace ℂ ιX := WithLp.toLp 2 y
  let p := K.starProjection yLp
  obtain ⟨c₀, hc₀⟩ := (mem_mixedEvalSubspace_iff sig X I p).mp (K.starProjection_apply_mem yLp)
  have hnorm :
      ((mixedEvalMatrix sig X I)ᴴ * mixedEvalMatrix sig X I) *ᵥ c₀ =
        (mixedEvalMatrix sig X I)ᴴ *ᵥ y := by
    rw [← inner_sub_eq_zero_iff_normalEq]
    intro w hw
    rw [← hc₀]
    exact Submodule.starProjection_inner_eq_zero yLp w hw
  refine ⟨c₀, (leastSquares_coeff_iff_normalEq sig X I y c₀).mpr hnorm, ?_⟩
  simpa only [Matrix.mulVec_mulVec] using hnorm

/-- When `mixedEvalMatrix sig X I` has injective column map (`mulVec`), any two least-squares
minimizers coincide. -/
theorem leastSquares_coeff_unique_of_injective {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (y : ιX → ℂ) (hinj : Function.Injective (mixedEvalMatrix sig X I).mulVec)
    {c₁ c₂ : I → ℂ}
    (hc₁ : ∀ c : I → ℂ,
      ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c₁) j‖ ^ 2 ≤
        ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c) j‖ ^ 2)
    (hc₂ : ∀ c : I → ℂ,
      ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c₂) j‖ ^ 2 ≤
        ∑ j : ιX, ‖y j - (mixedEvalMatrix sig X I *ᵥ c) j‖ ^ 2) :
    c₁ = c₂ := by
  let Φ := mixedEvalMatrix sig X I
  let K := mixedEvalSubspace sig X I
  let yLp : EuclideanSpace ℂ ιX := WithLp.toLp 2 y
  have horth₁ : ∀ w ∈ K, ⟪yLp - WithLp.toLp 2 (Φ *ᵥ c₁), w⟫_ℂ = 0 :=
    (inner_sub_eq_zero_iff_normalEq sig X I y c₁).mpr
      ((leastSquares_coeff_iff_normalEq sig X I y c₁).mp hc₁)
  have horth₂ : ∀ w ∈ K, ⟪yLp - WithLp.toLp 2 (Φ *ᵥ c₂), w⟫_ℂ = 0 :=
    (inner_sub_eq_zero_iff_normalEq sig X I y c₂).mpr
      ((leastSquares_coeff_iff_normalEq sig X I y c₂).mp hc₂)
  have hp₁ : K.starProjection yLp = WithLp.toLp 2 (Φ *ᵥ c₁) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((mem_mixedEvalSubspace_iff sig X I _).mpr ⟨c₁, rfl⟩) horth₁
  have hp₂ : K.starProjection yLp = WithLp.toLp 2 (Φ *ᵥ c₂) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((mem_mixedEvalSubspace_iff sig X I _).mpr ⟨c₂, rfl⟩) horth₂
  have hmul : Φ *ᵥ c₁ = Φ *ᵥ c₂ := by
    ext j
    exact congrArg (fun v : EuclideanSpace ℂ ιX ↦ v j) (hp₁.symm.trans hp₂)
  exact hinj hmul

/-- Evaluating the mixed polynomial `∑ k : I, c₀ k • mixedModeFun sig k.1` on test nodes
`X_test` coincides with `mixedEvalMatrix sig X_test I *ᵥ c₀`. -/
theorem eval_leastSquares_poly_at_test {ι ιTest : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X_test : ιTest → MixedDomain sig) (I : Finset (MixedIndex sig)) (c₀ : I → ℂ) :
    let g : C(MixedDomain sig, ℂ) := ∑ k : I, c₀ k • mixedModeFun sig k.1
    (fun j ↦ g (X_test j)) = mixedEvalMatrix sig X_test I *ᵥ c₀ := by
  intro g
  ext j
  rw [mixedEvalMatrix_mulVec]
  simp [g]

end LeastSquaresApproximation

/-! ### 3. Approximated Polynomial GSIs and Thresholding -/

section GroupedPolySensitivity

/-- Approximated grouped mixed polynomial `f^d` in `L²(mixedMeasure sig)`. -/
noncomputable def groupedPolyLp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    Lp ℂ 2 (mixedMeasure sig) :=
  ∑ k ∈ groupedFreqSet sig U N, c k • mixedHilbertBasis sig k

/-- Defining equation for `Papers.«arxiv-2306.09174».groupedPolyLp`. -/
theorem groupedPolyLp_def {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    groupedPolyLp sig U N c = ∑ k ∈ groupedFreqSet sig U N, c k • mixedHilbertBasis sig k := by
  unfold groupedPolyLp; rfl

/-- Approximated grouped mixed polynomial `f^d` in `C(MixedDomain sig, ℂ)`. -/
noncomputable def groupedPolyFun {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    C(MixedDomain sig, ℂ) :=
  ∑ k ∈ groupedFreqSet sig U N, c k • mixedModeFun sig k

/-- Defining equation for `Papers.«arxiv-2306.09174».groupedPolyFun`. -/
theorem groupedPolyFun_def {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    groupedPolyFun sig U N c = ∑ k ∈ groupedFreqSet sig U N, c k • mixedModeFun sig k := by
  unfold groupedPolyFun; rfl

/-- The `L²(mixedMeasure sig)` class of `groupedPolyFun sig U N c` equals
`groupedPolyLp sig U N c`. -/
@[simp]
theorem toLp_groupedPolyFun_eq {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    ContinuousMap.toLp 2 (mixedMeasure sig) ℂ (groupedPolyFun sig U N c) =
      groupedPolyLp sig U N c := by
  rw [groupedPolyFun_def, groupedPolyLp_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, mixedHilbertBasis_eq_toLp]

/-- Every grouped mixed polynomial `groupedPolyLp sig U N c` belongs to `mixedWienerSubmodule sig`.
-/
theorem groupedPolyLp_mem_mixedWienerSubmodule {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    groupedPolyLp sig U N c ∈ mixedWienerSubmodule sig := by
  rw [groupedPolyLp_def]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (basis_mem_mixedWienerSubmodule sig k)

/-- The continuous Wiener representative of `groupedPolyLp sig U N c` is `groupedPolyFun sig U N c`.
-/
@[simp]
theorem mixedWienerRep_groupedPolyLp_eq {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    mixedWienerRep sig (groupedPolyLp sig U N c) = groupedPolyFun sig U N c := by
  have hrep := mixed_wiener_continuous_rep sig (groupedPolyLp_mem_mixedWienerSubmodule sig U N c)
  have hae :
      (groupedPolyFun sig U N c : MixedDomain sig → ℂ) =ᵐ[mixedMeasure sig]
        groupedPolyLp sig U N c := by
    rw [← toLp_groupedPolyFun_eq sig U N c]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (mixedMeasure sig)
      (groupedPolyFun sig U N c)).symm
  exact (hrep.2.2.2.2.2 (groupedPolyFun sig U N c) hae).symm

/-- Mixed Hilbert-basis coordinates of `groupedPolyLp sig U N c`. -/
@[simp, grind =]
theorem repr_groupedPolyLp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ)
    (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr (groupedPolyLp sig U N c) k =
      if k ∈ groupedFreqSet sig U N then c k else 0 := by
  classical
  rw [groupedPolyLp_def, map_sum, lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp [← basisCoeff_apply, basisCoeff_basis_self]
    · intro j _ hjk
      simp [← basisCoeff_apply, basisCoeff_basis_of_ne _ hjk]
    · intro hnot
      exact absurd hk hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp [← basisCoeff_apply, basisCoeff_basis_of_ne _ hjk]

/-- ANOVA decomposition of `groupedPolyLp sig U N c`: under the coordinate-support condition on
`N`, the `u`-th ANOVA term retains precisely the thinned frequency block `thinnedFreqSet sig (N u)`
when `u ∈ U`, and vanishes otherwise. -/
theorem anovaTerm_groupedPolyLp {ι : Type*} [Fintype ι] [DecidableEq ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) {N : Finset ι → ι → ℕ}
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (c : MixedIndex sig → ℂ) (u : Finset ι) :
    anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
        (groupedPolyLp sig U N c) =
      if u ∈ U then ∑ k ∈ thinnedFreqSet sig (N u), c k • mixedHilbertBasis sig k else 0 := by
  rw [groupedPolyLp_def, map_sum]
  simp_rw [map_smul, mixedHilbertBasis_def,
    anovaTerm_piHilbertBasis_eq_ite (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u]
  split_ifs with hu
  · have hfilter :
        (groupedFreqSet sig U N).filter (fun k ↦ Function.coeffSupp k = u) =
          thinnedFreqSet sig (N u) := by
      ext k
      simp only [Finset.mem_filter, mem_groupedFreqSet_iff]
      constructor
      · rintro ⟨⟨v, hv, hkv⟩, hsupp⟩
        have hvu : v = u := (coeffSupp_eq_of_mem_thinnedFreqSet sig (hN v hv) hkv).symm.trans hsupp
        exact hvu ▸ hkv
      · intro hku
        exact ⟨⟨u, hu, hku⟩, coeffSupp_eq_of_mem_thinnedFreqSet sig (hN u hu) hku⟩
    rw [← hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmem : Function.coeffSupp k ∈ U := coeffSupp_mem_of_mem_groupedFreqSet sig hN hk
    have hne : Function.coeffSupp k ≠ u := fun h ↦ hu (h ▸ hmem)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]

/-- Variance of `groupedPolyLp sig U N c` equals the sum of squared coefficient norms over
`(groupedFreqSet sig U N).erase 0`. -/
theorem probVariance_groupedPolyLp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) :
    probVariance (mixedMeasure sig) (groupedPolyLp sig U N c) =
      ∑ k ∈ (groupedFreqSet sig U N).erase 0, ‖c k‖ ^ 2 := by
  rw [probVariance_mixedMeasure_eq_norm_sq_sub, norm_sq_eq_tsum_mixedHilbertBasis_repr]
  have hvan :
      ∀ k ∉ groupedFreqSet sig U N,
        ‖(mixedHilbertBasis sig).repr (groupedPolyLp sig U N c) k‖ ^ 2 = 0 := by
    intro k hk
    rw [repr_groupedPolyLp, ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_zero]
    norm_num
  rw [tsum_eq_sum hvan]
  have hsum :
      ∑ k ∈ groupedFreqSet sig U N,
          ‖(mixedHilbertBasis sig).repr (groupedPolyLp sig U N c) k‖ ^ 2 =
        ∑ k ∈ groupedFreqSet sig U N, ‖c k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [repr_groupedPolyLp, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  rw [hsum, repr_groupedPolyLp]
  by_cases h0 : (0 : MixedIndex sig) ∈ groupedFreqSet sig U N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
      ← Finset.add_sum_erase (groupedFreqSet sig U N) (fun k ↦ ‖c k‖ ^ 2) h0, add_sub_cancel_left]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, norm_zero, zero_pow two_ne_zero, sub_zero,
      Finset.erase_eq_of_notMem h0]

/-- Variance of a nonempty ANOVA term of `groupedPolyLp sig U N c` under the support condition. -/
theorem probVariance_anovaTerm_groupedPolyLp_of_ne_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sig : ι → BasisKind) (U : Finset (Finset ι)) {N : Finset ι → ι → ℕ}
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (c : MixedIndex sig → ℂ) {u : Finset ι}
    (hu : u ≠ ∅) :
    probVariance (mixedMeasure sig)
        (anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
          (groupedPolyLp sig U N c)) =
      if u ∈ U then ∑ k ∈ thinnedFreqSet sig (N u), ‖c k‖ ^ 2 else 0 := by
  rw [(probVariance_mixedAnovaTerm_of_ne_empty sig hu _).1, anovaTerm_groupedPolyLp sig U hN c u]
  split_ifs with huU
  · have hnorm :
        ‖∑ k ∈ thinnedFreqSet sig (N u), c k • mixedHilbertBasis sig k‖ ^ 2 =
          ∑ k ∈ thinnedFreqSet sig (N u), ‖c k‖ ^ 2 := by
      have h :=
        (mixedHilbertBasis sig).orthonormal.orthogonalFamily.norm_sum c (thinnedFreqSet sig (N u))
      simpa [LinearIsometry.toSpanSingleton_apply] using h
    exact hnorm
  · simp

/-- Exact approximated polynomial GSI formula for nonempty subsets `u ∈ U`, `u ≠ ∅`, when the
total variance of `groupedPolyLp sig U N c` is positive. -/
theorem globalSensitivityIndex_groupedPolyLp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {U : Finset (Finset ι)} {N : Finset ι → ι → ℕ}
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (c : MixedIndex sig → ℂ) {u : Finset ι}
    (huU : u ∈ U) (hu : u ≠ ∅)
    (hvar : 0 < ∑ k ∈ (groupedFreqSet sig U N).erase 0, ‖c k‖ ^ 2) :
    globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
        (groupedPolyLp sig U N c) =
      (∑ k ∈ thinnedFreqSet sig (N u), ‖c k‖ ^ 2) /
        ∑ k ∈ (groupedFreqSet sig U N).erase 0, ‖c k‖ ^ 2 := by
  classical
  have hvar_eq :
      probVariance (mixedMeasure sig) (groupedPolyLp sig U N c) =
        ∑ k ∈ (groupedFreqSet sig U N).erase 0, ‖c k‖ ^ 2 :=
    probVariance_groupedPolyLp sig U N c
  have hne : probVariance (mixedMeasure sig) (groupedPolyLp sig U N c) ≠ 0 :=
    ne_of_gt (hvar_eq ▸ hvar)
  rw [globalSensitivityIndex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    probVariance_anovaTerm_groupedPolyLp_of_ne_empty sig U hN c hu,
    ite_eq_left_iff.mpr fun h ↦ absurd huU h, hvar_eq]

/-- Counterexample for the empty-subset polynomial GSI ratio: on `![BasisKind.exp]` with
`U = {∅, {0}}`, `N ∅ = ![0]`, `N {0} = ![4]`, and constant coefficients `1`, the true GSI at `∅` is
`0`, whereas the naive thinned-block ratio evaluates to `1 / 3 ≠ 0`. -/
theorem erratum_sec323_poly_gsi_empty :
    let sig : Fin 1 → BasisKind := ![BasisKind.exp]
    let U : Finset (Finset (Fin 1)) := {∅, {0}}
    let N : Finset (Fin 1) → Fin 1 → ℕ := fun u ↦ if u = ∅ then ![0] else ![4]
    let c : MixedIndex sig → ℂ := fun _ ↦ (1 : ℂ)
    globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) ∅
        (groupedPolyLp sig U N c) = 0 ∧
      (∑ k ∈ thinnedFreqSet sig (N ∅), ‖c k‖ ^ 2) /
          ∑ k ∈ (groupedFreqSet sig U N).erase 0, ‖c k‖ ^ 2 =
        1 / 3 ∧
      ((1 / 3 : ℝ) ≠ 0) := by
  intro sig U N c
  refine ⟨globalSensitivityIndex_mixed_empty sig _, ?_, by norm_num⟩
  have hc0 : (thinnedFreqSet sig (N ∅)).card = 1 := by
    rw [card_thinnedFreqSet sig (fun j ↦ by fin_cases j; decide)]; decide
  have hc1 : (thinnedFreqSet sig (N {0})).card = 3 := by
    rw [card_thinnedFreqSet sig (fun j ↦ by fin_cases j; decide)]; decide
  have hSupp : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0 := by
    intro u hu j
    dsimp only [U, N] at hu ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> fin_cases j <;> decide
  have hcard_all : (groupedFreqSet sig U N).card = 4 := by
    rw [card_groupedFreqSet sig U hSupp]
    have hnot : (∅ : Finset (Fin 1)) ∉ ({({0} : Finset (Fin 1))} :
        Finset (Finset (Fin 1))) := by decide
    dsimp only [U]
    rw [Finset.sum_insert hnot, Finset.sum_singleton, hc0, hc1]
  have h0mem : (0 : MixedIndex sig) ∈ groupedFreqSet sig U N := by
    rw [mem_groupedFreqSet_iff]
    refine ⟨∅, by simp [U], ?_⟩
    rw [mem_thinnedFreqSet_iff]
    intro j; fin_cases j
    change (0 : (sig 0).Index) ∈ coordThinned (sig 0) (N ∅ 0)
    rw [zero_mem_coordThinned_iff]; decide
  have hnum : ∑ k ∈ thinnedFreqSet sig (N ∅), ‖c k‖ ^ 2 = (1 : ℝ) := by simp [c, hc0]
  have hden : ∑ k ∈ (groupedFreqSet sig U N).erase 0, ‖c k‖ ^ 2 = (3 : ℝ) := by
    have hcard_erase : ((groupedFreqSet sig U N).erase 0).card = 3 := by
      rw [Finset.card_erase_of_mem h0mem, hcard_all]
    simp [c, hcard_erase]
  rw [hnum, hden]

/-- Empirical threshold truncation set `U_θ = {u ∈ U | ρ(u, f^d) > θ}`. -/
noncomputable def thresholdTruncSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) (θ : ℝ) :
    Finset (Finset ι) :=
  let _ := Classical.decPred fun u : Finset ι ↦
    θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
      (groupedPolyLp sig U N c)
  U.filter fun u : Finset ι ↦
    θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
      (groupedPolyLp sig U N c)

/-- Defining equation for `Papers.«arxiv-2306.09174».thresholdTruncSet`. -/
theorem thresholdTruncSet_def {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) (θ : ℝ)
    [DecidablePred fun u : Finset ι ↦
      θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
        (groupedPolyLp sig U N c)] :
    thresholdTruncSet sig U N c θ =
      U.filter fun u : Finset ι ↦
        θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
          (groupedPolyLp sig U N c) := by
  unfold thresholdTruncSet
  have hdec :
      (Classical.decPred fun u : Finset ι ↦
        θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
          (groupedPolyLp sig U N c)) = ‹_› := Subsingleton.elim _ _
  dsimp only; rw [hdec]

/-- Membership characterization for `Papers.«arxiv-2306.09174».thresholdTruncSet`. -/
@[simp, grind =]
theorem mem_thresholdTruncSet_iff {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) (θ : ℝ)
    (u : Finset ι) :
    u ∈ thresholdTruncSet sig U N c θ ↔
      u ∈ U ∧
        θ < globalSensitivityIndex (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
          (groupedPolyLp sig U N c) := by
  classical
  rw [thresholdTruncSet_def, Finset.mem_filter]

/-- `thresholdTruncSet sig U N c θ` is a subset of `U`. -/
theorem thresholdTruncSet_subset {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) (θ : ℝ) :
    thresholdTruncSet sig U N c θ ⊆ U :=
  fun u hu ↦ ((mem_thresholdTruncSet_iff sig U N c θ u).mp hu).1

/-- For `0 ≤ θ`, the empty subset does not belong to `thresholdTruncSet sig U N c θ`. -/
theorem empty_notMem_thresholdTruncSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (c : MixedIndex sig → ℂ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ∅ ∉ thresholdTruncSet sig U N c θ := by
  rw [mem_thresholdTruncSet_iff, globalSensitivityIndex_mixed_empty]
  exact fun h ↦ not_lt.mpr hθ h.2

end GroupedPolySensitivity

end

end Papers.arxiv_2306_09174

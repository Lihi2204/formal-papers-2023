module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Chor, Milad Sefidgaran, and
   Abdellatif Zaidi, "More Communication Does Not Result in Smaller Generalization Error in
   Federated Learning", arXiv:2304.12216 (v2), https://arxiv.org/abs/2304.12216. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_12216.LeaveOneOut
public import Papers.arxiv_2304_12216.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compiling Counterexamples for Source Discrepancies in `arXiv:2304.12216v2`

This module constructs genuine, fully verified counterexamples on `EuclideanSpace ℝ (Fin 1)`
satisfying every standing and local assumption of `arXiv:2304.12216v2` (continuously differentiable
and strictly convex potential `F(w) = (1 / 2) * ‖w‖ ^ 2`, `1`-smooth gradient, Bregman divergence
loss `halfNormSqLoss1D`, symmetric Rademacher probability distribution `rademacher1D`, positive
parameters `0 < K`, `0 < R`, `0 < τ`, positive step sizes `η > 0`, data-independent initialization
`w₀ = 0`, and full Bochner integrability) to witness three mathematical discrepancies in the
compiled source:

1. **Missing `1 / K` factor in Lemma 3**: for `K = 2`, `R = 2`, `τ = 1`,
   `η = 1`, `w₀ = 0`, the LHS of Lemma 3 equals `1 / 2` while the RHS equals `1`
   (`erratum_lemma_term_A_counterexample`).
2. **Untrained round-1 reference model in Theorem 1(i)**: for `K = 1`,
   `R = 1`, `τ = 1`, `η = 1`, `w₀ = 0`, using `SGD(0, S_{k,1}) := W_k^{(1,0)} = 0` yields RHS `0`,
   whereas the true expected generalization error is `1 > 0`
   (`erratum_th_multi_rounds_round1_init_counterexample`).
3. **Unamplified `b_{r+1}` coefficient in Theorem 1(iii)**: for
   `K = 1`, `R = 3`, `τ = 1`, `η = 7`, `w₀ = 0`, even with the repaired round-1 SGD output, the
   Theorem 1 bound evaluated with `paperUnamplifiedCoeff η 1 r` equals `56`, whereas the true
   expected generalization error is `217 / 3` (`56 < 217 / 3`,
   `erratum_th_multi_rounds_b_factor_counterexample`).

## Main declarations

- **1D quadratic Bregman setup and Rademacher distribution**:
  `Papers.arxiv_2304_12216.e₀`, `Papers.arxiv_2304_12216.halfNormSq1D`,
  `Papers.arxiv_2304_12216.halfNormSqLoss1D`,
  `Papers.arxiv_2304_12216.isBregmanLoss_halfNormSq_1d`,
  `Papers.arxiv_2304_12216.isLSmoothGradient_halfNormSq_1d`,
  `Papers.arxiv_2304_12216.rademacher1D`,
  `Papers.arxiv_2304_12216.isProbabilityMeasure_rademacher1D`.
- **Finite-support product integration and Bochner integrability**:
  `Papers.arxiv_2304_12216.integral_rademacher1D`,
  `Papers.arxiv_2304_12216.integral_pi_finOne`,
  `Papers.arxiv_2304_12216.integral_pi_finSucc`,
  `Papers.arxiv_2304_12216.integral_pi_fin1_rademacher1D`,
  `Papers.arxiv_2304_12216.integral_pi_fin2_rademacher1D`,
  `Papers.arxiv_2304_12216.integral_pi_fin3_rademacher1D`,
  `Papers.arxiv_2304_12216.integrable_pi_fin_rademacher1D`,
  `Papers.arxiv_2304_12216.integrable_piThree_rademacher1D`,
  `Papers.arxiv_2304_12216.integrable_piThree_prod_rademacher1D`,
  `Papers.arxiv_2304_12216.integrable_piThree_prod_piThree_rademacher1D`.
- **Unamplified coefficient and errata counterexamples**:
  `Papers.arxiv_2304_12216.paperUnamplifiedCoeff`,
  `Papers.arxiv_2304_12216.paperUnamplifiedCoeff_def`,
  `Papers.arxiv_2304_12216.paperUnamplifiedCoeff_apply`,
  `Papers.arxiv_2304_12216.erratum_lemma_term_A_counterexample`,
  `Papers.arxiv_2304_12216.erratum_th_multi_rounds_round1_init_counterexample`,
  `Papers.arxiv_2304_12216.erratum_th_multi_rounds_b_factor_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2304.12216v2`):
  - Section IV-A and Appendix A.2: `erratum_lemma_term_A_counterexample`.
  - Section II-B (`\label{th:multi_rounds}`, item `(i)`):
    `erratum_th_multi_rounds_round1_init_counterexample`.
  - Section II-B (`\label{th:multi_rounds}`, item `(iii)`) and Section IV-B (item `(iii)`):
    `paperUnamplifiedCoeff`, `erratum_th_multi_rounds_b_factor_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the three formalized errata.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2304_12216

/-! ### One-dimensional quadratic potential and symmetric Rademacher distribution -/

section Setup1D

/-- Standard unit basis vector in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional unfolding of `e₀`. -/
private lemma e₀_def : e₀ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

/-- The standard unit vector `e₀` has Euclidean norm `1`. -/
@[simp]
theorem norm_e₀ : ‖e₀‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0

/-- The negated unit vector `-e₀` has Euclidean norm `1`. -/
private lemma norm_neg_e₀ : ‖-e₀‖ = 1 := by
  rw [norm_neg, norm_e₀]

/-- The self-inner product `⟪e₀, e₀⟫_ℝ` equals `1`. -/
private lemma inner_e₀_self : ⟪e₀, e₀⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow]

/-- `e₀` and `-e₀` are distinct points in `EuclideanSpace ℝ (Fin 1)`. -/
theorem e₀_ne_neg_e₀ : e₀ ≠ -e₀ := by
  intro h
  have hnorm : ‖e₀ - (-e₀)‖ = 0 := by rw [← h, sub_self, norm_zero]
  have htwo : e₀ - (-e₀) = (2 : ℝ) • e₀ := by module
  rw [htwo, norm_smul, Real.norm_of_nonneg (by positivity), norm_e₀, mul_one] at hnorm
  norm_num at hnorm

/-- Half-squared-norm potential `w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def halfNormSq1D (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- Definitional unfolding of `halfNormSq1D`. -/
theorem halfNormSq1D_def (w : EuclideanSpace ℝ (Fin 1)) :
    halfNormSq1D w = (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `halfNormSq1D`. -/
@[simp, grind =]
theorem halfNormSq1D_apply (w : EuclideanSpace ℝ (Fin 1)) :
    halfNormSq1D w = (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
  rfl

/-- The potential `halfNormSq1D` is `C^1` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_halfNormSq1D : ContDiff ℝ 1 halfNormSq1D :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

/-- The Bregman divergence generated by `halfNormSq1D` equals `(1 / 2 : ℝ) * ‖w - z‖ ^ 2`. -/
theorem bregmanDivergence_halfNormSq1D (w z : EuclideanSpace ℝ (Fin 1)) :
    bregmanDivergence halfNormSq1D w z = (1 / 2 : ℝ) * ‖w - z‖ ^ 2 :=
  bregmanDivergence_half_norm_sq w z

/-- The potential `halfNormSq1D` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_halfNormSq1D : StrictConvexOn ℝ Set.univ halfNormSq1D := by
  have hdiff : Differentiable ℝ halfNormSq1D := contDiff_halfNormSq1D.differentiable one_ne_zero
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos hdiff]
  intro x y hxy
  rw [bregmanDivergence_halfNormSq1D]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  positivity

/-- The gradient of `halfNormSq1D` at `w` is `w`. -/
@[simp]
theorem gradient_halfNormSq1D (w : EuclideanSpace ℝ (Fin 1)) : gradient halfNormSq1D w = w := by
  have hfd : HasFDerivAt halfNormSq1D (innerSL ℝ w) w := hasFDerivAt_half_norm_sq w
  apply _root_.ext_inner_right ℝ
  intro y
  rw [hfd.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Bregman divergence loss generated by `halfNormSq1D`. -/
noncomputable def halfNormSqLoss1D (z w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  bregmanDivergence halfNormSq1D w z

/-- Definitional unfolding of `halfNormSqLoss1D`. -/
theorem halfNormSqLoss1D_def (z w : EuclideanSpace ℝ (Fin 1)) :
    halfNormSqLoss1D z w = bregmanDivergence halfNormSq1D w z :=
  rfl

/-- Pointwise evaluation of `halfNormSqLoss1D` in terms of `bregmanDivergence`. -/
@[simp, grind =]
theorem halfNormSqLoss1D_apply (z w : EuclideanSpace ℝ (Fin 1)) :
    halfNormSqLoss1D z w = bregmanDivergence halfNormSq1D w z :=
  rfl

/-- Explicit squared-distance formula for `halfNormSqLoss1D`. -/
theorem halfNormSqLoss1D_eq (z w : EuclideanSpace ℝ (Fin 1)) :
    halfNormSqLoss1D z w = (1 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
  rw [halfNormSqLoss1D_apply, bregmanDivergence_halfNormSq1D]

/-- `halfNormSqLoss1D` satisfies `IsBregmanLoss` with generating potential `halfNormSq1D`. -/
theorem isBregmanLoss_halfNormSq_1d : IsBregmanLoss halfNormSqLoss1D halfNormSq1D := by
  rw [isBregmanLoss_iff]
  refine ⟨contDiff_halfNormSq1D, strictConvexOn_halfNormSq1D, fun z w ↦ ?_⟩
  rw [halfNormSqLoss1D_apply]

/-- `halfNormSq1D` has a `1`-Lipschitz (`1`-smooth) gradient. -/
theorem isLSmoothGradient_halfNormSq_1d : IsLSmoothGradient 1 halfNormSq1D := by
  rw [isLSmoothGradient_iff]
  refine ⟨one_pos, fun w w' ↦ ?_⟩
  rw [gradient_halfNormSq1D, gradient_halfNormSq1D, one_mul]

/-- Symmetric Rademacher probability measure supported on `{-e₀, e₀}` in
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def rademacher1D : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀

/-- Definitional unfolding of `rademacher1D`. -/
theorem rademacher1D_def :
    rademacher1D = (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ :=
  rfl

/-- `rademacher1D` is a probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isProbabilityMeasure_rademacher1D : IsProbabilityMeasure rademacher1D := by
  constructor
  rw [rademacher1D_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

instance : IsProbabilityMeasure rademacher1D :=
  isProbabilityMeasure_rademacher1D

end Setup1D

/-! ### Finite-support integration and full Bochner integrability on product measures -/

section IntegrationAndIntegrability

/-- Every function on `EuclideanSpace ℝ (Fin 1)` into a normed space is Bochner integrable with
respect to `rademacher1D`. -/
theorem integrable_rademacher1D {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin 1) → F) : Integrable f rademacher1D := by
  rw [rademacher1D_def]
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  exact h1.add_measure h2

/-- Evaluation of the Bochner integral against `rademacher1D` in any Banach space. -/
theorem integral_rademacher1D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : EuclideanSpace ℝ (Fin 1) → F) :
    ∫ x, f x ∂rademacher1D = (1 / 2 : ℝ) • f (-e₀) + (1 / 2 : ℝ) • f e₀ := by
  rw [rademacher1D_def]
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hhalf]

/-- Scalar specialization of `integral_rademacher1D`. -/
theorem integral_rademacher1D_real (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, f x ∂rademacher1D = (1 / 2 : ℝ) * f (-e₀) + (1 / 2 : ℝ) * f e₀ := by
  simpa only [smul_eq_mul] using integral_rademacher1D f

/-- Product of `rademacher1D` with an arbitrary `SFinite` measure decomposes into two mapped
slices. -/
theorem rademacher1D_prod {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν] :
    rademacher1D.prod ν =
      (1 / 2 : ℝ≥0∞) • Measure.map (Prod.mk (-e₀)) ν +
        (1 / 2 : ℝ≥0∞) • Measure.map (Prod.mk e₀) ν := by
  rw [rademacher1D_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod]

/-- Integrability with respect to `rademacher1D.prod ν` reduces to slice integrability on `-e₀`
and `e₀`. -/
theorem integrable_rademacher1D_prod {β F : Type*} [MeasurableSpace β] [NormedAddCommGroup F]
    {ν : Measure β} [SFinite ν] {f : EuclideanSpace ℝ (Fin 1) × β → F}
    (hneg : Integrable (fun y ↦ f (-e₀, y)) ν)
    (hpos : Integrable (fun y ↦ f (e₀, y)) ν) :
    Integrable f (rademacher1D.prod ν) := by
  rw [rademacher1D_prod]
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.map (Prod.mk (-e₀)) ν) :=
    ((measurableEmbedding_prodMk_left (-e₀)).integrable_map_iff.mpr hneg).smul_measure
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.map (Prod.mk e₀) ν) :=
    ((measurableEmbedding_prodMk_left e₀).integrable_map_iff.mpr hpos).smul_measure
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  exact h1.add_measure h2

/-- Evaluation of the Bochner integral against `rademacher1D.prod ν`. -/
theorem integral_rademacher1D_prod {β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure β} [SFinite ν]
    {f : EuclideanSpace ℝ (Fin 1) × β → F}
    (hneg : Integrable (fun y ↦ f (-e₀, y)) ν)
    (hpos : Integrable (fun y ↦ f (e₀, y)) ν) :
    ∫ p, f p ∂(rademacher1D.prod ν) =
      (1 / 2 : ℝ) • ∫ y, f (-e₀, y) ∂ν + (1 / 2 : ℝ) • ∫ y, f (e₀, y) ∂ν := by
  rw [rademacher1D_prod]
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.map (Prod.mk (-e₀)) ν) :=
    ((measurableEmbedding_prodMk_left (-e₀)).integrable_map_iff.mpr hneg).smul_measure
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.map (Prod.mk e₀) ν) :=
    ((measurableEmbedding_prodMk_left e₀).integrable_map_iff.mpr hpos).smul_measure
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    (measurableEmbedding_prodMk_left (-e₀)).integral_map,
    (measurableEmbedding_prodMk_left e₀).integral_map]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hhalf]

/-- Scalar specialization of `integral_rademacher1D_prod`. -/
theorem integral_rademacher1D_prod_real {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {f : EuclideanSpace ℝ (Fin 1) × β → ℝ}
    (hneg : Integrable (fun y ↦ f (-e₀, y)) ν)
    (hpos : Integrable (fun y ↦ f (e₀, y)) ν) :
    ∫ p, f p ∂(rademacher1D.prod ν) =
      (1 / 2 : ℝ) * ∫ y, f (-e₀, y) ∂ν + (1 / 2 : ℝ) * ∫ y, f (e₀, y) ∂ν := by
  simpa only [smul_eq_mul] using integral_rademacher1D_prod hneg hpos

/-- Reduction of integration over `Measure.pi (fun _ : Fin 1 ↦ μ)` to `μ` via
`measurePreserving_piUnique`. -/
theorem integral_pi_finOne {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure α) (f : (Fin 1 → α) → F) :
    ∫ d : Fin 1 → α, f d ∂(Measure.pi fun _ : Fin 1 ↦ μ) = ∫ x : α, f (fun _ ↦ x) ∂μ := by
  have he := (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)).symm
  rw [← he.integral_comp']
  rfl

/-- Reduction of integration over `Measure.pi (fun _ : Fin (n + 1) ↦ μ)` to
`μ.prod (Measure.pi fun _ : Fin n ↦ μ)` via `measurePreserving_piFinSuccAbove`. -/
theorem integral_pi_finSucc {n : ℕ} {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure α) [SigmaFinite μ]
    (f : (Fin (n + 1) → α) → F) :
    ∫ d : Fin (n + 1) → α, f d ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ p : α × (Fin n → α), f (Fin.cons p.1 p.2)
        ∂(μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
  rw [← he.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  change f (Fin.insertNth 0 p.1 (fun j ↦ p.2 j)) = f (Fin.cons p.1 p.2)
  rw [Fin.insertNth_zero]
  rfl

/-- Every function on `Fin n → EuclideanSpace ℝ (Fin 1)` is Bochner integrable with respect to
`Measure.pi (fun _ : Fin n ↦ rademacher1D)`. -/
theorem integrable_pi_fin_rademacher1D {F : Type*} [NormedAddCommGroup F] :
    ∀ (n : ℕ) (f : (Fin n → EuclideanSpace ℝ (Fin 1)) → F),
      Integrable f (Measure.pi fun _ : Fin n ↦ rademacher1D)
  | 0, f => by
    have hf : f = fun _ ↦ f default := funext fun d ↦ congrArg f (Subsingleton.elim d default)
    rw [hf]
    exact integrable_const _
  | n + 1, f => by
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacher1D) 0).symm
    rw [← he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact integrable_rademacher1D_prod
      (integrable_pi_fin_rademacher1D n _) (integrable_pi_fin_rademacher1D n _)

/-- Every function on `(Fin n → EuclideanSpace ℝ (Fin 1)) × β` is integrable against
`(Measure.pi fun _ : Fin n ↦ rademacher1D).prod ν` whenever every function on `β` is integrable
against `ν`. -/
theorem integrable_pi_fin_rademacher1D_prod {β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] {ν : Measure β} [SFinite ν]
    (hν : ∀ g : β → F, Integrable g ν) :
    ∀ (n : ℕ) (f : (Fin n → EuclideanSpace ℝ (Fin 1)) × β → F),
      Integrable f ((Measure.pi fun _ : Fin n ↦ rademacher1D).prod ν)
  | 0, f => by
    let e0 := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → EuclideanSpace ℝ (Fin 1)) Unit
    have he0 :
        MeasurePreserving e0 (Measure.pi fun _ : Fin 0 ↦ rademacher1D) (Measure.dirac ()) :=
      measurePreserving_pi_empty _
    let eqv := e0.prodCongr (MeasurableEquiv.refl β)
    have hmp :
        MeasurePreserving eqv
          ((Measure.pi fun _ : Fin 0 ↦ rademacher1D).prod ν)
          ((Measure.dirac ()).prod ν) :=
      he0.prod (MeasurePreserving.id ν)
    rw [← hmp.symm.integrable_comp_emb eqv.symm.measurableEmbedding, Measure.dirac_prod]
    exact (measurableEmbedding_prodMk_left ()).integrable_map_iff.mpr (hν _)
  | n + 1, f => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin 1)) 0
    have he :
        MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ rademacher1D)
          (rademacher1D.prod (Measure.pi fun _ : Fin n ↦ rademacher1D)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacher1D) 0
    let mp1 := he.prod (MeasurePreserving.id ν)
    let mp2 :=
      MeasureTheory.measurePreserving_prodAssoc rademacher1D
        (Measure.pi fun _ : Fin n ↦ rademacher1D) ν
    let eqv := (e.prodCongr (MeasurableEquiv.refl β)).trans MeasurableEquiv.prodAssoc
    have hcomp : MeasurePreserving eqv.symm
        (rademacher1D.prod ((Measure.pi fun _ : Fin n ↦ rademacher1D).prod ν))
        ((Measure.pi fun _ : Fin (n + 1) ↦ rademacher1D).prod ν) :=
      (mp2.comp mp1).symm
    rw [← hcomp.integrable_comp_emb eqv.symm.measurableEmbedding]
    exact integrable_rademacher1D_prod
      (integrable_pi_fin_rademacher1D_prod hν n _)
      (integrable_pi_fin_rademacher1D_prod hν n _)

/-- Exact evaluation of the integral over `Measure.pi (fun _ : Fin 1 ↦ rademacher1D)`. -/
theorem integral_pi_fin1_rademacher1D (f : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ) :
    ∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1), f d ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D) =
      (1 / 2 : ℝ) * f (fun _ ↦ -e₀) + (1 / 2 : ℝ) * f (fun _ ↦ e₀) := by
  rw [integral_pi_finOne, integral_rademacher1D_real]

/-- Exact evaluation of the integral over `Measure.pi (fun _ : Fin 2 ↦ rademacher1D)`. -/
theorem integral_pi_fin2_rademacher1D (f : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ) :
    ∫ d : Fin 2 → EuclideanSpace ℝ (Fin 1), f d ∂(Measure.pi fun _ : Fin 2 ↦ rademacher1D) =
      (1 / 4 : ℝ) *
        (f (Fin.cons (-e₀) fun _ ↦ -e₀) + f (Fin.cons (-e₀) fun _ ↦ e₀) +
          f (Fin.cons e₀ fun _ ↦ -e₀) + f (Fin.cons e₀ fun _ ↦ e₀)) := by
  rw [integral_pi_finSucc,
    integral_rademacher1D_prod_real (integrable_pi_fin_rademacher1D 1 _)
      (integrable_pi_fin_rademacher1D 1 _),
    integral_pi_fin1_rademacher1D, integral_pi_fin1_rademacher1D]
  ring

/-- Exact evaluation of the integral over `Measure.pi (fun _ : Fin 3 ↦ rademacher1D)`. -/
theorem integral_pi_fin3_rademacher1D (f : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ) :
    ∫ d : Fin 3 → EuclideanSpace ℝ (Fin 1), f d ∂(Measure.pi fun _ : Fin 3 ↦ rademacher1D) =
      (1 / 8 : ℝ) *
        (f (Fin.cons (-e₀) (Fin.cons (-e₀) fun _ ↦ -e₀)) +
          f (Fin.cons (-e₀) (Fin.cons (-e₀) fun _ ↦ e₀)) +
          f (Fin.cons (-e₀) (Fin.cons e₀ fun _ ↦ -e₀)) +
          f (Fin.cons (-e₀) (Fin.cons e₀ fun _ ↦ e₀)) +
          f (Fin.cons e₀ (Fin.cons (-e₀) fun _ ↦ -e₀)) +
          f (Fin.cons e₀ (Fin.cons (-e₀) fun _ ↦ e₀)) +
          f (Fin.cons e₀ (Fin.cons e₀ fun _ ↦ -e₀)) +
          f (Fin.cons e₀ (Fin.cons e₀ fun _ ↦ e₀))) := by
  rw [integral_pi_finSucc,
    integral_rademacher1D_prod_real (integrable_pi_fin_rademacher1D 2 _)
      (integrable_pi_fin_rademacher1D 2 _),
    integral_pi_fin2_rademacher1D, integral_pi_fin2_rademacher1D]
  ring

/-- Every function on three-level sample arrays is Bochner integrable with respect to the i.i.d.
product measure of `rademacher1D`. -/
theorem integrable_piThree_rademacher1D {K R τ : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) → F) :
    Integrable f
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D) := by
  have he := (measurePreserving_piFinThree K R τ rademacher1D).symm
  rw [← he.integrable_comp_emb
    (piFinThree K R τ (EuclideanSpace ℝ (Fin 1))).symm.measurableEmbedding]
  exact integrable_pi_fin_rademacher1D (K * (R * τ)) _

/-- Every function on pairs `(S, z)` is Bochner integrable against `μ3.prod rademacher1D`. -/
theorem integrable_piThree_prod_rademacher1D {K R τ : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) → F) :
    Integrable f
      ((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D).prod
        rademacher1D) := by
  have he := (measurePreserving_piFinThree K R τ rademacher1D).prod
    (MeasurePreserving.id rademacher1D)
  let eqv := (piFinThree K R τ (EuclideanSpace ℝ (Fin 1))).prodCongr
    (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 1)))
  rw [← he.symm.integrable_comp_emb eqv.symm.measurableEmbedding]
  exact integrable_pi_fin_rademacher1D_prod integrable_rademacher1D (K * (R * τ)) _

/-- Every function on pairs `(S, S')` is Bochner integrable against `μ3.prod μ3`. -/
theorem integrable_piThree_prod_piThree_rademacher1D {K R τ : ℕ} {F : Type*}
    [NormedAddCommGroup F]
    (f : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) ×
        (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) → F) :
    Integrable f
      ((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D)) := by
  have hmp := (measurePreserving_piFinThree K R τ rademacher1D).prod
    (measurePreserving_piFinThree K R τ rademacher1D)
  let eqv := (piFinThree K R τ (EuclideanSpace ℝ (Fin 1))).prodCongr
    (piFinThree K R τ (EuclideanSpace ℝ (Fin 1)))
  rw [← hmp.symm.integrable_comp_emb eqv.symm.measurableEmbedding]
  exact integrable_pi_fin_rademacher1D_prod
    (integrable_pi_fin_rademacher1D (K * (R * τ))) (K * (R * τ)) _

private theorem measurePreserving_evalThree {K R τ : ℕ} (k : Fin K) (r : Fin R) (t : Fin τ) :
    MeasurePreserving (fun s : Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1) ↦ s k r t)
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D)
      rademacher1D :=
  ((measurePreserving_eval (fun _ : Fin τ ↦ rademacher1D) t).comp
    (measurePreserving_eval
      (fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D) r)).comp
    (measurePreserving_eval
      (fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D) k)

private theorem integral_piThree_eval_id {K R τ : ℕ} (k : Fin K) (r : Fin R) (t : Fin τ) :
    ∫ s : Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1), s k r t
      ∂(Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D) = 0 := by
  have hmp := measurePreserving_evalThree k r t
  have h1 := integral_map hmp.aemeasurable continuous_id.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  dsimp only [id] at h1
  rw [← h1, integral_rademacher1D]
  simp only [smul_neg]
  module

private theorem integral_piThree_pair {K R τ : ℕ} (k : Fin K) (r : Fin R) (t : Fin τ)
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ} (hh : Continuous h) :
    ∫ p : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) ×
          (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)),
      h (p.1 k r t, p.2 k r t)
    ∂((Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D).prod
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D)) =
      (1 / 4 : ℝ) * (h (-e₀, -e₀) + h (-e₀, e₀) + h (e₀, -e₀) + h (e₀, e₀)) := by
  have hmp := (measurePreserving_evalThree k r t).prod (measurePreserving_evalThree k r t)
  have h1 := integral_map hmp.aemeasurable hh.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  dsimp only [Prod.map] at h1
  rw [← h1, integral_rademacher1D_prod_real (integrable_rademacher1D _)
    (integrable_rademacher1D _), integral_rademacher1D_real, integral_rademacher1D_real]
  ring

/-- All Bochner integrability assumptions of the three-level Bregman Leave-One-Out framework
hold unconditionally for `halfNormSq1D` under `rademacher1D` and any FL-SGD configuration. -/
theorem standing_integrability_halfNormSq1D (K R τ : ℕ)
    (alg : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) :
    Integrable
      (fun p : (Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1)) ×
          EuclideanSpace ℝ (Fin 1) ↦
        bregmanDivergence halfNormSq1D (alg p.1) p.2)
      ((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D).prod
        rademacher1D) ∧
      (∀ (k : Fin K) (r : Fin R) (t : Fin τ),
        Integrable
          (fun s : Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1) ↦
            bregmanDivergence halfNormSq1D (alg s) (s k r t))
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D)) ∧
      Integrable
        (fun s : Fin K → Fin R → Fin τ → EuclideanSpace ℝ (Fin 1) ↦
          halfNormSq1D (alg s))
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ rademacher1D) :=
  ⟨integrable_piThree_prod_rademacher1D _, fun _ _ _ ↦ integrable_piThree_rademacher1D _,
    integrable_piThree_rademacher1D _⟩

end IntegrationAndIntegrability

/-! ### Paper unamplified multi-round coefficient and local FL-SGD evaluations -/

section PaperCoeffAndHelpers

/-- Unamplified multi-round coupling coefficient from the paper:
`b_{r+1} = ∑_{q > r} ∑_{t=1}^τ η_{q,t} ∏_{h=1}^{t-1} (1 + L η_{q,h})`, omitting the
round-to-round amplification product `∏_{u=r+1}^{q-1} ∏_{h=1}^τ (1 + L η_{u,h})`. -/
def paperUnamplifiedCoeff {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ) (r : Fin R) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
    ∑ t : Fin τ, η q t * ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h)

/-- Definitional unfolding of `paperUnamplifiedCoeff`. -/
theorem paperUnamplifiedCoeff_def {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ) (r : Fin R) :
    paperUnamplifiedCoeff η L r =
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
        ∑ t : Fin τ, η q t * ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h) :=
  rfl

/-- Pointwise evaluation of `paperUnamplifiedCoeff`. -/
@[simp]
theorem paperUnamplifiedCoeff_apply {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ) (r : Fin R) :
    paperUnamplifiedCoeff η L r =
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
        ∑ t : Fin τ, η q t * ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h) :=
  rfl

private lemma sgdStep_halfNormSqLoss1D (η : ℝ) (z w : EuclideanSpace ℝ (Fin 1)) :
    sgdStep halfNormSqLoss1D η z w = (1 - η) • w + η • z := by
  rw [sgdStep_bregman isBregmanLoss_halfNormSq_1d, gradient_halfNormSq1D, gradient_halfNormSq1D]
  module

private lemma localSgdRun_one_halfNormSqLoss1D (η : Fin 1 → ℝ)
    (wInit : EuclideanSpace ℝ (Fin 1)) (d : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    localSgdRun halfNormSqLoss1D η wInit d = (1 - η 0) • wInit + η 0 • d 0 := by
  rw [localSgdRun_eq_last]
  have hlast : Fin.last 1 = (0 : Fin 1).succ := rfl
  have hcast : (0 : Fin 1).castSucc = 0 := rfl
  rw [hlast, localSgdIter_succ, hcast, localSgdIter_zero, sgdStep_halfNormSqLoss1D]

private lemma samplePopulationRisk_rademacher1D (w : EuclideanSpace ℝ (Fin 1)) :
    samplePopulationRisk rademacher1D halfNormSqLoss1D w = (1 / 2 : ℝ) * (‖w‖ ^ 2 + 1) := by
  rw [samplePopulationRisk_apply, integral_rademacher1D_real]
  simp only [halfNormSqLoss1D_eq]
  rw [norm_sub_sq_real w (-e₀), norm_sub_sq_real w e₀, norm_neg, norm_e₀, inner_neg_right]
  ring

private lemma sampleGenError_rademacher1D_one (d : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 1)) :
    sampleGenError rademacher1D halfNormSqLoss1D d w =
      ⟪w, d 0⟫_ℝ + (1 / 2 : ℝ) * (1 - ‖d 0‖ ^ 2) := by
  rw [sampleGenError_apply, samplePopulationRisk_rademacher1D, sampleEmpiricalRisk_apply,
    Fin.sum_univ_one, halfNormSqLoss1D_eq, Nat.cast_one, inv_one, one_mul, norm_sub_sq_real]
  ring

private lemma flSgdClientModel_one_sub_replace {K R : ℕ} (η : Fin R → Fin 1 → ℝ)
    (w₀ : Fin K → EuclideanSpace ℝ (Fin 1))
    (S S' : Fin K → Fin R → Fin 1 → EuclideanSpace ℝ (Fin 1)) (k : Fin K) (r : Fin R) :
    flSgdClientModel halfNormSqLoss1D η w₀ (replaceSample S S' k r 0) r k -
        flSgdClientModel halfNormSqLoss1D η w₀ S r k =
      η r 0 • (S' k r 0 - S k r 0) := by
  rw [flSgdClientModel_def, flSgdClientModel_def,
    flSgdRoundInit_replaceSample_of_le (le_rfl : r ≤ r) k,
    localSgdRun_one_halfNormSqLoss1D, localSgdRun_one_halfNormSqLoss1D,
    replaceSample_apply_self]
  module

end PaperCoeffAndHelpers

/-! ### Compiling counterexamples for source discrepancies -/

section Counterexamples

/-- Explicit counterexample witnessing the missing `1 / K` aggregation factor in the round-1
leave-one-out inner product identity (`K = 2`, `R = 2`, `τ = 1`, `η = 1`, `w₀ = 0`, `k = 0`).
All standing assumptions hold, the LHS evaluates to `1 / 2`, and the RHS evaluates to `1`, so
`LHS ≠ RHS` and `LHS = (2 : ℝ)⁻¹ * RHS`. -/
theorem erratum_lemma_term_A_counterexample :
    let η : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ)
    let w₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
    let μ3 : Measure (Fin 2 → Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ : Fin 2 ↦
        Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D
    let lhs : ℝ := (1 : ℝ)⁻¹ * ∑ i : Fin 1,
      ∫ p, ⟪gradient halfNormSq1D (p.2 0 0 i),
        flSgdRoundAgg halfNormSqLoss1D η w₀ (replaceSample p.1 p.2 0 0 i) 0 -
          flSgdRoundAgg halfNormSqLoss1D η w₀ p.1 0⟫_ℝ ∂(μ3.prod μ3)
    let rhs : ℝ :=
      ∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
        sampleGenError rademacher1D halfNormSqLoss1D d
          (flSgdClientModel halfNormSqLoss1D η w₀ (fun _ _ ↦ d) 0 0)
        ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D)
    IsBregmanLoss halfNormSqLoss1D halfNormSq1D ∧
      IsLSmoothGradient 1 halfNormSq1D ∧
      IsProbabilityMeasure rademacher1D ∧
      (∀ r t, 0 < η r t) ∧
      lhs = 1 / 2 ∧
      rhs = 1 ∧
      lhs ≠ rhs ∧
      lhs = (2 : ℝ)⁻¹ * rhs := by
  dsimp only
  have hlhs_eq :
      ((1 : ℝ)⁻¹ * ∑ i : Fin 1,
        ∫ p, ⟪gradient halfNormSq1D (p.2 0 0 i),
          flSgdRoundAgg halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 (replaceSample p.1 p.2 0 0 i) 0 -
            flSgdRoundAgg halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 p.1 0⟫_ℝ
        ∂((Measure.pi fun _ : Fin 2 ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D).prod
          (Measure.pi fun _ : Fin 2 ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D))) = 1 / 2 := by
    have hagg :
        ∀ (S S' : Fin 2 → Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)),
          flSgdRoundAgg halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 (replaceSample S S' 0 0 0) 0 -
              flSgdRoundAgg halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S 0 =
            (2 : ℝ)⁻¹ • (S' 0 0 0 - S 0 0 0) := by
      intro S S'
      rw [flSgdRoundAgg_replaceSample_sub_self, flSgdClientModel_one_sub_replace]
      simp
    have hcont : Continuous
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ⟪q.2, (2 : ℝ)⁻¹ • (q.2 - q.1)⟫_ℝ) :=
      continuous_snd.inner ((continuous_snd.sub continuous_fst).const_smul (2 : ℝ)⁻¹)
    rw [Fin.sum_univ_one, inv_one, one_mul]
    have hint :
        (∫ p : (Fin 2 → Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)) ×
              (Fin 2 → Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)),
            ⟪gradient halfNormSq1D (p.2 0 0 0),
              flSgdRoundAgg halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 (replaceSample p.1 p.2 0 0 0) 0 -
                flSgdRoundAgg halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 p.1 0⟫_ℝ
          ∂((Measure.pi fun _ : Fin 2 ↦
              Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D).prod
            (Measure.pi fun _ : Fin 2 ↦
              Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D))) =
          ∫ p : (Fin 2 → Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)) ×
                (Fin 2 → Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)),
            ⟪p.2 0 0 0, (2 : ℝ)⁻¹ • (p.2 0 0 0 - p.1 0 0 0)⟫_ℝ
          ∂((Measure.pi fun _ : Fin 2 ↦
              Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D).prod
            (Measure.pi fun _ : Fin 2 ↦
              Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [gradient_halfNormSq1D, hagg p.1 p.2]
    rw [hint, integral_piThree_pair (0 : Fin 2) (0 : Fin 2) (0 : Fin 1) hcont]
    simp only [sub_self, smul_zero, inner_zero_right, inner_smul_right, inner_sub_right,
      inner_neg_left, inner_neg_right, neg_neg, inner_e₀_self]
    norm_num
  have hrhs_eq :
      (∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
        sampleGenError rademacher1D halfNormSqLoss1D d
          (flSgdClientModel halfNormSqLoss1D (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0
            (fun (_ : Fin 2) (_ : Fin 2) ↦ d) (0 : Fin 2) (0 : Fin 2))
        ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D)) = 1 := by
    have hrhs_pt :
        ∀ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
          sampleGenError rademacher1D halfNormSqLoss1D d
              (flSgdClientModel halfNormSqLoss1D (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0
                (fun (_ : Fin 2) (_ : Fin 2) ↦ d) (0 : Fin 2) (0 : Fin 2)) =
            ‖d 0‖ ^ 2 + (1 / 2 : ℝ) * (1 - ‖d 0‖ ^ 2) := by
      intro d
      have h0 : (0 : Fin 2) = ⟨0, Nat.succ_pos 1⟩ := rfl
      rw [flSgdClientModel_def, h0, flSgdRoundInit_zero, localSgdRun_one_halfNormSqLoss1D]
      simp only [Pi.zero_apply, sub_self, zero_smul, one_smul, zero_add]
      rw [sampleGenError_rademacher1D_one, real_inner_self_eq_norm_sq]
    simp_rw [hrhs_pt]
    rw [integral_pi_fin1_rademacher1D]
    simp only [norm_neg_e₀, norm_e₀]
    norm_num
  refine ⟨isBregmanLoss_halfNormSq_1d, isLSmoothGradient_halfNormSq_1d,
    isProbabilityMeasure_rademacher1D, fun _ _ ↦ zero_lt_one, hlhs_eq, hrhs_eq, ?_, ?_⟩
  · rw [hlhs_eq, hrhs_eq]
    norm_num
  · rw [hlhs_eq, hrhs_eq]
    norm_num

/-- Explicit counterexample showing that defining the round-1 reference model in the multi-round
generalization upper bound as the untrained initialization `w₀ 0 = 0` fails (`K = 1`, `R = 1`,
`τ = 1`, `η = 1`, `w₀ = 0`): the literal paper RHS equals `0`, while the true expected
generalization error equals `1 > 0`. -/
theorem erratum_th_multi_rounds_round1_init_counterexample :
    let η : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ)
    let w₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
    let μ3 : Measure (Fin 1 → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ : Fin 1 ↦
        Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D
    let paperRhs : ℝ :=
      ((1 * 1 ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 1, ∑ k : Fin 1,
        ∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
          sampleGenError rademacher1D halfNormSqLoss1D d
            (∫ S, flSgdRoundInit halfNormSqLoss1D η w₀ S r k ∂μ3)
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D) +
      ∑ r : Fin (1 - 1),
        (1 * paperUnamplifiedCoeff η 1 ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ /
            ((1 * 1 * 1 ^ 2 : ℕ) : ℝ)) *
          ∑ t : Fin 1, ∑ k : Fin 1,
            ∫ p,
              ‖gradient halfNormSq1D (p.2 k ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ t)‖ *
                ‖flSgdClientModel halfNormSqLoss1D η w₀
                    (replaceSample p.1 p.2 k ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ t)
                    ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ k -
                  flSgdClientModel halfNormSqLoss1D η w₀ p.1
                    ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ k‖
              ∂(μ3.prod μ3)
    let trueGenErr : ℝ :=
      ∫ S,
        (samplePopulationRisk rademacher1D halfNormSqLoss1D
            (flSgdOutput halfNormSqLoss1D η w₀ S) -
          flEmpiricalRisk halfNormSqLoss1D S (flSgdOutput halfNormSqLoss1D η w₀ S))
        ∂μ3
    IsBregmanLoss halfNormSqLoss1D halfNormSq1D ∧
      IsLSmoothGradient 1 halfNormSq1D ∧
      IsProbabilityMeasure rademacher1D ∧
      (∀ r t, 0 < η r t) ∧
      paperRhs = 0 ∧
      trueGenErr = 1 ∧
      0 < trueGenErr ∧
      paperRhs < trueGenErr := by
  dsimp only
  have hpap_eq :
      (((1 * 1 ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 1, ∑ k : Fin 1,
        ∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
          sampleGenError rademacher1D halfNormSqLoss1D d
            (∫ S, flSgdRoundInit halfNormSqLoss1D (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 0 S r k
              ∂(Measure.pi fun _ : Fin 1 ↦
                Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D))
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D) +
      ∑ r : Fin (1 - 1),
        (1 * paperUnamplifiedCoeff (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 1
            ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ /
            ((1 * 1 * 1 ^ 2 : ℕ) : ℝ)) *
          ∑ t : Fin 1, ∑ k : Fin 1,
            ∫ p,
              ‖gradient halfNormSq1D (p.2 k ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ t)‖ *
                ‖flSgdClientModel halfNormSqLoss1D (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 0
                    (replaceSample p.1 p.2 k ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ t)
                    ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ k -
                  flSgdClientModel halfNormSqLoss1D (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 0 p.1
                    ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le 1 1)⟩ k‖
              ∂((Measure.pi fun _ : Fin 1 ↦
                  Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D).prod
                (Measure.pi fun _ : Fin 1 ↦
                  Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D))) = 0 := by
    have hinit :
        ∀ (r : Fin 1) (k : Fin 1),
          (∫ S : Fin 1 → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1),
              flSgdRoundInit halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S r k
            ∂(Measure.pi fun _ : Fin 1 ↦
              Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D)) = 0 := by
      intro r k
      have hr : r = ⟨0, zero_lt_one⟩ := Subsingleton.elim r _
      subst hr
      simp_rw [flSgdRoundInit_zero]
      simp
    simp only [Fin.sum_univ_one, Nat.cast_one, one_pow, mul_one,
      inv_one, one_mul, hinit, sampleGenError_rademacher1D_one, inner_zero_left, zero_add]
    rw [integral_pi_fin1_rademacher1D]
    simp only [norm_neg_e₀, norm_e₀]
    norm_num
  have htrue_eq :
      (∫ S : Fin 1 → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1),
        (samplePopulationRisk rademacher1D halfNormSqLoss1D
            (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S) -
          flEmpiricalRisk halfNormSqLoss1D S
            (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S))
        ∂(Measure.pi fun _ : Fin 1 ↦
          Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D)) = 1 := by
    have htrue_pt :
        ∀ S : Fin 1 → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          samplePopulationRisk rademacher1D halfNormSqLoss1D
              (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S) -
            flEmpiricalRisk halfNormSqLoss1D S
              (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S) =
            ‖S 0 0 0‖ ^ 2 + (1 / 2 : ℝ) * (1 - ‖S 0 0 0‖ ^ 2) := by
      intro S
      rw [flSgdOutput_of_oneShot, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
        localSgdRun_one_halfNormSqLoss1D]
      simp only [Pi.zero_apply, sub_self, zero_smul, one_smul, zero_add]
      rw [samplePopulationRisk_rademacher1D, flEmpiricalRisk_apply, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one, halfNormSqLoss1D_eq]
      simp only [Nat.cast_one, mul_one, inv_one, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      ring
    have hint_eq :
        (∫ S : Fin 1 → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1),
            (samplePopulationRisk rademacher1D halfNormSqLoss1D
                (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S) -
              flEmpiricalRisk halfNormSqLoss1D S
                (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (1 : ℝ)) 0 S))
          ∂(Measure.pi fun _ : Fin 1 ↦
            Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D)) =
          ∫ S : Fin 1 → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1),
            (‖S 0 0 0‖ ^ 2 + (1 / 2 : ℝ) * (1 - ‖S 0 0 0‖ ^ 2))
          ∂(Measure.pi fun _ : Fin 1 ↦
            Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D) :=
      integral_congr_ae (Filter.Eventually.of_forall htrue_pt)
    rw [hint_eq, ← (measurePreserving_piFinThree 1 1 1 rademacher1D).symm.integral_comp']
    rw [integral_pi_fin1_rademacher1D]
    simp only [piFinThree_symm_apply, norm_neg_e₀, norm_e₀]
    norm_num
  refine ⟨isBregmanLoss_halfNormSq_1d, isLSmoothGradient_halfNormSq_1d,
    isProbabilityMeasure_rademacher1D, fun _ _ ↦ zero_lt_one, hpap_eq, htrue_eq, ?_, ?_⟩
  · rw [htrue_eq]
    norm_num
  · rw [hpap_eq, htrue_eq]
    norm_num

/-- Explicit counterexample showing that the unamplified coefficient `paperUnamplifiedCoeff η 1 r`
in the multi-round generalization upper bound fails for `R ≥ 3` even when round 1 uses the repaired
SGD reference model (`K = 1`, `R = 3`, `τ = 1`, `η = 7`, `w₀ = 0`): the unamplified RHS equals
`56`, whereas the true expected generalization error equals `217 / 3`, and `56 < 217 / 3`. -/
theorem erratum_th_multi_rounds_b_factor_counterexample :
    let η : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ (7 : ℝ)
    let w₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
    let μ3 : Measure (Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ : Fin 1 ↦
        Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D
    let paperBound : ℝ :=
      ((3 * 1 ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 3, ∑ k : Fin 1,
        ∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
          sampleGenError rademacher1D halfNormSqLoss1D d
            (avgRoundSgd halfNormSqLoss1D η w₀ rademacher1D r k d)
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D) +
      ∑ r : Fin 2,
        (1 * paperUnamplifiedCoeff η 1 r.castSucc / ((3 * 1 * 1 ^ 2 : ℕ) : ℝ)) *
          ∑ t : Fin 1, ∑ k : Fin 1,
            ∫ p,
              ‖gradient halfNormSq1D (p.2 k r.castSucc t)‖ *
                ‖flSgdClientModel halfNormSqLoss1D η w₀
                    (replaceSample p.1 p.2 k r.castSucc t) r.castSucc k -
                  flSgdClientModel halfNormSqLoss1D η w₀ p.1 r.castSucc k‖
              ∂(μ3.prod μ3)
    let trueGenErr : ℝ :=
      ∫ S,
        (samplePopulationRisk rademacher1D halfNormSqLoss1D
            (flSgdOutput halfNormSqLoss1D η w₀ S) -
          flEmpiricalRisk halfNormSqLoss1D S (flSgdOutput halfNormSqLoss1D η w₀ S))
        ∂μ3
    IsBregmanLoss halfNormSqLoss1D halfNormSq1D ∧
      IsLSmoothGradient 1 halfNormSq1D ∧
      IsProbabilityMeasure rademacher1D ∧
      (∀ r t, 0 < η r t) ∧
      paperBound = 56 ∧
      trueGenErr = 217 / 3 ∧
      paperBound < trueGenErr := by
  dsimp only
  have hpb_eq :
      (((3 * 1 ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 3, ∑ k : Fin 1,
        ∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
          sampleGenError rademacher1D halfNormSqLoss1D d
            (avgRoundSgd halfNormSqLoss1D (fun (_ : Fin 3) (_ : Fin 1) ↦ (7 : ℝ)) 0
              rademacher1D r k d)
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D) +
      ∑ r : Fin 2,
        (1 * paperUnamplifiedCoeff (fun (_ : Fin 3) (_ : Fin 1) ↦ (7 : ℝ)) 1 r.castSucc /
            ((3 * 1 * 1 ^ 2 : ℕ) : ℝ)) *
          ∑ t : Fin 1, ∑ k : Fin 1,
            ∫ p,
              ‖gradient halfNormSq1D (p.2 k r.castSucc t)‖ *
                ‖flSgdClientModel halfNormSqLoss1D (fun (_ : Fin 3) (_ : Fin 1) ↦ (7 : ℝ)) 0
                    (replaceSample p.1 p.2 k r.castSucc t) r.castSucc k -
                  flSgdClientModel halfNormSqLoss1D (fun (_ : Fin 3) (_ : Fin 1) ↦ (7 : ℝ)) 0 p.1
                    r.castSucc k‖
              ∂((Measure.pi fun _ : Fin 1 ↦
                  Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D).prod
                (Measure.pi fun _ : Fin 1 ↦
                  Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D))) = 56 := by
    let η : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ (7 : ℝ)
    let μ3 : Measure (Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ : Fin 1 ↦
        Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D
    have hinit0 :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdRoundInit halfNormSqLoss1D η 0 S 0 0 = 0 := fun S ↦
      flSgdRoundInit_zero halfNormSqLoss1D η 0 S (Nat.succ_pos 2) 0
    have hinit1 :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdRoundInit halfNormSqLoss1D η 0 S 1 0 = (7 : ℝ) • S 0 0 0 := by
      intro S
      have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      rw [h1, flSgdRoundInit_succ, flSgdRoundAgg_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
        one_smul, flSgdClientModel_def]
      change localSgdRun halfNormSqLoss1D (η 0) (flSgdRoundInit halfNormSqLoss1D η 0 S 0 0)
          (S 0 0) = (7 : ℝ) • S 0 0 0
      rw [hinit0 S, localSgdRun_one_halfNormSqLoss1D]
      dsimp only [η]
      module
    have hinit2 :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdRoundInit halfNormSqLoss1D η 0 S 2 0 =
            (-42 : ℝ) • S 0 0 0 + (7 : ℝ) • S 0 1 0 := by
      intro S
      have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
      rw [h2, flSgdRoundInit_succ, flSgdRoundAgg_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
        one_smul, flSgdClientModel_def]
      change localSgdRun halfNormSqLoss1D (η 1) (flSgdRoundInit halfNormSqLoss1D η 0 S 1 0)
          (S 0 1) = (-42 : ℝ) • S 0 0 0 + (7 : ℝ) • S 0 1 0
      rw [hinit1 S, localSgdRun_one_halfNormSqLoss1D]
      dsimp only [η]
      module
    have havg :
        ∀ (r : Fin 3) (d : Fin 1 → EuclideanSpace ℝ (Fin 1)),
          avgRoundSgd halfNormSqLoss1D η 0 rademacher1D r (0 : Fin 1) d = (7 : ℝ) • d 0 := by
      intro r d
      rcases r with ⟨_ | _ | _ | _, hr⟩
      · have hr0 : (⟨0, hr⟩ : Fin 3) = ⟨0, Nat.succ_pos 2⟩ := rfl
        rw [hr0, avgRoundSgd_zero, localSgdRun_one_halfNormSqLoss1D]
        simp only [η, Pi.zero_apply]
        module
      · have hr1 : (⟨1, hr⟩ : Fin 3) = 1 := rfl
        rw [hr1, avgRoundSgd_def]
        have heq :
            (fun S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
                localSgdRun halfNormSqLoss1D (η 1) (flSgdRoundInit halfNormSqLoss1D η 0 S 1 0) d) =
              fun S ↦ (-42 : ℝ) • S 0 0 0 + (7 : ℝ) • d 0 := by
          ext S
          rw [hinit1 S, localSgdRun_one_halfNormSqLoss1D]
          simp only [η, smul_smul]
          norm_num
        rw [heq, integral_add (integrable_piThree_rademacher1D _) (integrable_const _),
          integral_smul, integral_piThree_eval_id 0 0 0, smul_zero, zero_add,
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      · have hr2 : (⟨2, hr⟩ : Fin 3) = 2 := rfl
        rw [hr2, avgRoundSgd_def]
        have heq :
            (fun S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
                localSgdRun halfNormSqLoss1D (η 2) (flSgdRoundInit halfNormSqLoss1D η 0 S 2 0) d) =
              fun S ↦ ((252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0) + (7 : ℝ) • d 0 := by
          ext S i
          rw [hinit2 S, localSgdRun_one_halfNormSqLoss1D]
          simp only [η, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [heq, integral_add (integrable_piThree_rademacher1D _) (integrable_const _),
          integral_add (integrable_piThree_rademacher1D _) (integrable_piThree_rademacher1D _),
          integral_smul, integral_smul, integral_piThree_eval_id 0 0 0,
          integral_piThree_eval_id 0 1 0, smul_zero, smul_zero, add_zero, zero_add,
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      · omega
    have hterm1_r :
        ∀ r : Fin 3,
          (∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
              sampleGenError rademacher1D halfNormSqLoss1D d
                (avgRoundSgd halfNormSqLoss1D η 0 rademacher1D r (0 : Fin 1) d)
            ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D)) = 7 := by
      intro r
      simp_rw [havg r, sampleGenError_rademacher1D_one, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      rw [integral_pi_fin1_rademacher1D]
      simp only [norm_neg_e₀, norm_e₀]
      norm_num
    have hterm2_r :
        ∀ r : Fin 2,
          (∫ p : (Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1)) ×
                (Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1)),
              ‖gradient halfNormSq1D (p.2 0 r.castSucc 0)‖ *
                ‖flSgdClientModel halfNormSqLoss1D η 0
                    (replaceSample p.1 p.2 0 r.castSucc 0) r.castSucc 0 -
                  flSgdClientModel halfNormSqLoss1D η 0 p.1 r.castSucc 0‖
            ∂(μ3.prod μ3)) = 7 := by
      intro r
      have heq :
          (fun p : (Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1)) ×
                (Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
              ‖gradient halfNormSq1D (p.2 0 r.castSucc 0)‖ *
                ‖flSgdClientModel halfNormSqLoss1D η 0
                    (replaceSample p.1 p.2 0 r.castSucc 0) r.castSucc 0 -
                  flSgdClientModel halfNormSqLoss1D η 0 p.1 r.castSucc 0‖) =
            fun p ↦
              ‖p.2 0 r.castSucc 0‖ * ‖(7 : ℝ) • (p.2 0 r.castSucc 0 - p.1 0 r.castSucc 0)‖ := by
        ext p
        rw [gradient_halfNormSq1D, flSgdClientModel_one_sub_replace]
      have hcont : Continuous
          (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            ‖q.2‖ * ‖(7 : ℝ) • (q.2 - q.1)‖) :=
        continuous_snd.norm.mul ((continuous_snd.sub continuous_fst).const_smul (7 : ℝ)).norm
      rw [heq, integral_piThree_pair (0 : Fin 1) r.castSucc (0 : Fin 1) hcont]
      have htwo : ‖e₀ - -e₀‖ = 2 := by
        have h : e₀ - -e₀ = (2 : ℝ) • e₀ := by module
        rw [h, norm_smul, Real.norm_of_nonneg (by positivity), norm_e₀, mul_one]
      have hntwo : ‖-e₀ - e₀‖ = 2 := by
        rw [← norm_neg, neg_sub, htwo]
      simp only [sub_self, smul_zero, norm_zero, mul_zero, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 7), norm_neg_e₀, norm_e₀,
        htwo, hntwo]
      norm_num
    have hb0 : paperUnamplifiedCoeff η 1 (0 : Fin 2).castSucc = 14 := by
      rw [paperUnamplifiedCoeff_apply, Finset.sum_filter, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, Finset.prod_filter, Fin.prod_univ_one]
      norm_num [η]
    have hb1 : paperUnamplifiedCoeff η 1 (1 : Fin 2).castSucc = 7 := by
      rw [paperUnamplifiedCoeff_apply, Finset.sum_filter, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, Finset.prod_filter, Fin.prod_univ_one]
      norm_num [η]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
    change ((3 * 1 ^ 2 : ℕ) : ℝ)⁻¹ *
        ((∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
            sampleGenError rademacher1D halfNormSqLoss1D d
              (avgRoundSgd halfNormSqLoss1D η 0 rademacher1D 0 0 d)
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D)) +
          (∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
            sampleGenError rademacher1D halfNormSqLoss1D d
              (avgRoundSgd halfNormSqLoss1D η 0 rademacher1D 1 0 d)
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D)) +
          (∫ d : Fin 1 → EuclideanSpace ℝ (Fin 1),
            sampleGenError rademacher1D halfNormSqLoss1D d
              (avgRoundSgd halfNormSqLoss1D η 0 rademacher1D 2 0 d)
          ∂(Measure.pi fun _ : Fin 1 ↦ rademacher1D))) +
        ((1 * paperUnamplifiedCoeff η 1 (0 : Fin 2).castSucc / ((3 * 1 * 1 ^ 2 : ℕ) : ℝ)) *
            (∫ p,
              ‖gradient halfNormSq1D (p.2 0 (0 : Fin 2).castSucc 0)‖ *
                ‖flSgdClientModel halfNormSqLoss1D η 0
                    (replaceSample p.1 p.2 0 (0 : Fin 2).castSucc 0) (0 : Fin 2).castSucc 0 -
                  flSgdClientModel halfNormSqLoss1D η 0 p.1 (0 : Fin 2).castSucc 0‖
            ∂(μ3.prod μ3)) +
          (1 * paperUnamplifiedCoeff η 1 (1 : Fin 2).castSucc / ((3 * 1 * 1 ^ 2 : ℕ) : ℝ)) *
            (∫ p,
              ‖gradient halfNormSq1D (p.2 0 (1 : Fin 2).castSucc 0)‖ *
                ‖flSgdClientModel halfNormSqLoss1D η 0
                    (replaceSample p.1 p.2 0 (1 : Fin 2).castSucc 0) (1 : Fin 2).castSucc 0 -
                  flSgdClientModel halfNormSqLoss1D η 0 p.1 (1 : Fin 2).castSucc 0‖
            ∂(μ3.prod μ3))) = 56
    rw [hterm1_r 0, hterm1_r 1, hterm1_r 2, hterm2_r 0, hterm2_r 1, hb0, hb1]
    norm_num
  have htg_eq :
      (∫ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
        (samplePopulationRisk rademacher1D halfNormSqLoss1D
            (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (7 : ℝ)) 0 S) -
          flEmpiricalRisk halfNormSqLoss1D S
            (flSgdOutput halfNormSqLoss1D (fun _ _ ↦ (7 : ℝ)) 0 S))
        ∂(Measure.pi fun _ : Fin 1 ↦
          Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D)) = 217 / 3 := by
    let η : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ (7 : ℝ)
    have hinit0 :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdRoundInit halfNormSqLoss1D η 0 S 0 0 = 0 := fun S ↦
      flSgdRoundInit_zero halfNormSqLoss1D η 0 S (Nat.succ_pos 2) 0
    have hinit1 :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdRoundInit halfNormSqLoss1D η 0 S 1 0 = (7 : ℝ) • S 0 0 0 := by
      intro S
      have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      rw [h1, flSgdRoundInit_succ, flSgdRoundAgg_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
        one_smul, flSgdClientModel_def]
      change localSgdRun halfNormSqLoss1D (η 0) (flSgdRoundInit halfNormSqLoss1D η 0 S 0 0)
          (S 0 0) = (7 : ℝ) • S 0 0 0
      rw [hinit0 S, localSgdRun_one_halfNormSqLoss1D]
      dsimp only [η]
      module
    have hinit2 :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdRoundInit halfNormSqLoss1D η 0 S 2 0 =
            (-42 : ℝ) • S 0 0 0 + (7 : ℝ) • S 0 1 0 := by
      intro S
      have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
      rw [h2, flSgdRoundInit_succ, flSgdRoundAgg_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
        one_smul, flSgdClientModel_def]
      change localSgdRun halfNormSqLoss1D (η 1) (flSgdRoundInit halfNormSqLoss1D η 0 S 1 0)
          (S 0 1) = (-42 : ℝ) • S 0 0 0 + (7 : ℝ) • S 0 1 0
      rw [hinit1 S, localSgdRun_one_halfNormSqLoss1D]
      dsimp only [η]
      module
    have hout :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          flSgdOutput halfNormSqLoss1D η 0 S =
            (252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0 := by
      intro S
      rw [flSgdOutput_of_pos halfNormSqLoss1D η 0 S (Nat.succ_pos 2), flSgdRoundAgg_def,
        Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, flSgdClientModel_def]
      change localSgdRun halfNormSqLoss1D (η 2) (flSgdRoundInit halfNormSqLoss1D η 0 S 2 0)
          (S 0 2) = (252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0
      rw [hinit2 S, localSgdRun_one_halfNormSqLoss1D]
      dsimp only [η]
      module
    have hdiff :
        ∀ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
          samplePopulationRisk rademacher1D halfNormSqLoss1D
              (flSgdOutput halfNormSqLoss1D η 0 S) -
            flEmpiricalRisk halfNormSqLoss1D S (flSgdOutput halfNormSqLoss1D η 0 S) =
            (1 / 3 : ℝ) *
              (⟪(252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0,
                  S 0 0 0 + S 0 1 0 + S 0 2 0⟫_ℝ +
                (1 / 2 : ℝ) * ((1 - ‖S 0 0 0‖ ^ 2) + (1 - ‖S 0 1 0‖ ^ 2) +
                  (1 - ‖S 0 2 0‖ ^ 2))) := by
      intro S
      rw [hout S, samplePopulationRisk_rademacher1D, flEmpiricalRisk_apply, Fin.sum_univ_one,
        Fin.sum_univ_three, Fin.sum_univ_one]
      simp only [halfNormSqLoss1D_eq, norm_sub_sq_real]
      have hinner :
          ⟪(252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0,
              S 0 0 0 + S 0 1 0 + S 0 2 0⟫_ℝ =
            ⟪(252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0, S 0 0 0⟫_ℝ +
              ⟪(252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0, S 0 1 0⟫_ℝ +
              ⟪(252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0, S 0 2 0⟫_ℝ := by
        simp only [inner_add_right]
      rw [hinner]
      norm_num
      ring
    have hint_eq :
        (∫ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
            (samplePopulationRisk rademacher1D halfNormSqLoss1D
                (flSgdOutput halfNormSqLoss1D η 0 S) -
              flEmpiricalRisk halfNormSqLoss1D S (flSgdOutput halfNormSqLoss1D η 0 S))
          ∂(Measure.pi fun _ : Fin 1 ↦
            Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D)) =
          ∫ S : Fin 1 → Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 1),
            (1 / 3 : ℝ) *
              (⟪(252 : ℝ) • S 0 0 0 + (-42 : ℝ) • S 0 1 0 + (7 : ℝ) • S 0 2 0,
                  S 0 0 0 + S 0 1 0 + S 0 2 0⟫_ℝ +
                (1 / 2 : ℝ) * ((1 - ‖S 0 0 0‖ ^ 2) + (1 - ‖S 0 1 0‖ ^ 2) +
                  (1 - ‖S 0 2 0‖ ^ 2)))
          ∂(Measure.pi fun _ : Fin 1 ↦
            Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 1 ↦ rademacher1D) :=
      integral_congr_ae (Filter.Eventually.of_forall hdiff)
    rw [hint_eq, ← (measurePreserving_piFinThree 1 3 1 rademacher1D).symm.integral_comp']
    rw [integral_pi_fin3_rademacher1D]
    simp only [piFinThree_symm_apply]
    have h0 :
        finProdFinEquiv ((0 : Fin 1), finProdFinEquiv ((0 : Fin 3), (0 : Fin 1))) =
          (0 : Fin (1 * (3 * 1))) := rfl
    have h1 :
        finProdFinEquiv ((0 : Fin 1), finProdFinEquiv ((1 : Fin 3), (0 : Fin 1))) =
          (1 : Fin (1 * (3 * 1))) := rfl
    have h2 :
        finProdFinEquiv ((0 : Fin 1), finProdFinEquiv ((2 : Fin 3), (0 : Fin 1))) =
          (2 : Fin (1 * (3 * 1))) := rfl
    have hc1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have hc2 : (2 : Fin 3) = ((0 : Fin 1).succ).succ := rfl
    rw [h0, h1, h2]
    simp only [Fin.cons_zero, hc1, hc2, Fin.cons_succ, norm_neg_e₀, norm_e₀]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_neg_left, inner_neg_right,
      inner_e₀_self]
    norm_num
  refine ⟨isBregmanLoss_halfNormSq_1d, isLSmoothGradient_halfNormSq_1d,
    isProbabilityMeasure_rademacher1D, fun _ _ ↦ by norm_num, hpb_eq, htg_eq, ?_⟩
  rw [hpb_eq, htg_eq]
  norm_num

end Counterexamples

end Papers.arxiv_2304_12216

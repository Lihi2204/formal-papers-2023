module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Frequency-Based Optimal Portfolio with Transaction Costs", arXiv:2301.02754 (v1),
   https://arxiv.org/abs/2301.02754, DOI: https://doi.org/10.1109/LCSYS.2023.3334951. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02754.Market
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic Approximation, KKT Optimality, and Two-Fund Theorem

This module formalizes the second-order Taylor quadratic approximation of the frequency-dependent
expected logarithmic growth ($\mathrm{ELG}$) program with proportional transaction costs, its
necessary and sufficient Karush–Kuhn–Tucker ($\mathrm{KKT}$) optimality conditions, the Jensen
gap bound relating the true and approximate log-optimal portfolios, and the two-fund theorem:

1. **Taylor quadratic approximation**: `Papers.arxiv_2301_02754.expectedFeeAdjustedReturn`,
   `Papers.arxiv_2301_02754.secondMomentFeeAdjustedReturn`, and
   `Papers.arxiv_2301_02754.approxFreqELG`, together with Bochner integrability of first and
   second moments under bounded returns, symmetry and positive semidefiniteness of the second
   moment matrix, global and simplex concavity, continuity, and attainment on `unitSimplex m`.
2. **Necessary and sufficient KKT optimality conditions**: `Papers.arxiv_2301_02754.approxGrad`,
   `Papers.arxiv_2301_02754.approxMultiplier`, and
   `Papers.arxiv_2301_02754.IsApproxLogOptimalKKT`, together with the characterization
   `Papers.arxiv_2301_02754.isMaxOn_approxFreqELG_iff_kkt`.
3. **Jensen gap bound**: `Papers.arxiv_2301_02754.reducedFreqELG_sub_le_div_n_log_integral` and
   `Papers.arxiv_2301_02754.reducedFreqELG_sub_le_log_integral_of_isMaxOn`.
4. **Two-fund theorem**: `Papers.arxiv_2301_02754.convexCombo`,
   `Papers.arxiv_2301_02754.secondMoment_mulVec_eq_of_isApproxLogOptimalKKT`,
   `Papers.arxiv_2301_02754.two_fund_theorem_of_posSemidef`, and
   `Papers.arxiv_2301_02754.two_fund_theorem`.

## Main declarations

* `Papers.arxiv_2301_02754.expectedFeeAdjustedReturn`,
  `Papers.arxiv_2301_02754.secondMomentFeeAdjustedReturn`,
  `Papers.arxiv_2301_02754.approxFreqELG`,
  `Papers.arxiv_2301_02754.approxFreqELG_eq_sum`
* `Papers.arxiv_2301_02754.integrable_feeAdjusted_and_sq_of_bounded`,
  `Papers.arxiv_2301_02754.isHermitian_secondMomentFeeAdjustedReturn`,
  `Papers.arxiv_2301_02754.dotProduct_secondMoment_mulVec_eq_integral_sq`,
  `Papers.arxiv_2301_02754.posSemidef_secondMomentFeeAdjustedReturn`,
  `Papers.arxiv_2301_02754.concaveOn_univ_approxFreqELG`,
  `Papers.arxiv_2301_02754.concaveOn_approxFreqELG`,
  `Papers.arxiv_2301_02754.continuous_approxFreqELG`,
  `Papers.arxiv_2301_02754.exists_isMaxOn_approxFreqELG`
* `Papers.arxiv_2301_02754.approxGrad`, `Papers.arxiv_2301_02754.approxMultiplier`,
  `Papers.arxiv_2301_02754.IsApproxLogOptimalKKT`,
  `Papers.arxiv_2301_02754.approxMultiplier_eq_expanded`,
  `Papers.arxiv_2301_02754.isApproxLogOptimalKKT_iff_expanded`,
  `Papers.arxiv_2301_02754.isApproxLogOptimalKKT_iff_forall_le`,
  `Papers.arxiv_2301_02754.isMaxOn_approxFreqELG_iff_kkt_of_posSemidef`,
  `Papers.arxiv_2301_02754.isMaxOn_approxFreqELG_iff_kkt`
* `Papers.arxiv_2301_02754.reducedFreqELG_sub_le_div_n_log_integral`,
  `Papers.arxiv_2301_02754.reducedFreqELG_sub_le_log_integral_of_isMaxOn`
* `Papers.arxiv_2301_02754.convexCombo`, `Papers.arxiv_2301_02754.convexCombo_mem_unitSimplex`,
  `Papers.arxiv_2301_02754.secondMoment_mulVec_eq_of_isApproxLogOptimalKKT`,
  `Papers.arxiv_2301_02754.two_fund_theorem_of_posSemidef`,
  `Papers.arxiv_2301_02754.two_fund_theorem`

## Source correspondence

Corresponds to `main_arxiv.tex`
(`\label{section: Taylor}` and `\label{theorem: two-fund theorem}`):
* `\label{eq: approximate expected log growth}`,
  `\label{problem: approximate log-optimal portfolio problem}`:
  `expectedFeeAdjustedReturn`, `secondMomentFeeAdjustedReturn`, `approxFreqELG`,
  `approxFreqELG_eq_sum`, `integrable_feeAdjusted_and_sq_of_bounded`,
  `isHermitian_secondMomentFeeAdjustedReturn`, `dotProduct_secondMoment_mulVec_eq_integral_sq`,
  `posSemidef_secondMomentFeeAdjustedReturn`, `concaveOn_univ_approxFreqELG`,
  `concaveOn_approxFreqELG`, `continuous_approxFreqELG`, `exists_isMaxOn_approxFreqELG`.
* `\label{lemma: Optimality conditions}`, `\label{eq:condition 2}`:
  `approxGrad`, `approxMultiplier`, `IsApproxLogOptimalKKT`, `approxMultiplier_eq_expanded`,
  `isApproxLogOptimalKKT_iff_expanded`, `isApproxLogOptimalKKT_iff_forall_le`,
  `isMaxOn_approxFreqELG_iff_kkt_of_posSemidef`, `isMaxOn_approxFreqELG_iff_kkt`.
* `\label{rmk:approx K* is close to true K*}`:
  `reducedFreqELG_sub_le_div_n_log_integral`, `reducedFreqELG_sub_le_log_integral_of_isMaxOn`.
* `\label{theorem: two-fund theorem}`:
  `convexCombo`, `convexCombo_mem_unitSimplex`,
  `secondMoment_mulVec_eq_of_isApproxLogOptimalKKT`, `two_fund_theorem_of_posSemidef`,
  `two_fund_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2301_02754

/-! ### Taylor quadratic approximation and concave quadratic program -/

section TaylorApproximation

/-- Expected `n`-period fee-adjusted net return $\mathbb{E}[\widetilde{\mathcal{X}}_{n,i}]$ of
asset `i` under measure `P`. -/
noncomputable def expectedFeeAdjustedReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  ∫ ω, feeAdjustedReturn X c n i ω ∂P

/-- Functional definitional identity for `expectedFeeAdjustedReturn`. -/
theorem expectedFeeAdjustedReturn_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    expectedFeeAdjustedReturn P X c n = fun i ↦ ∫ ω, feeAdjustedReturn X c n i ω ∂P :=
  rfl

/-- Coordinatewise evaluation of `expectedFeeAdjustedReturn`. -/
@[simp, grind =]
theorem expectedFeeAdjustedReturn_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    expectedFeeAdjustedReturn P X c n i = ∫ ω, feeAdjustedReturn X c n i ω ∂P :=
  rfl

/-- Second moment matrix $\mathbb{E}[\widetilde{\mathcal{X}}_n \widetilde{\mathcal{X}}_n^T]$ of
`n`-period fee-adjusted net returns under measure `P`. -/
noncomputable def secondMomentFeeAdjustedReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω ∂P

/-- Definitional unfolding of `secondMomentFeeAdjustedReturn`. -/
theorem secondMomentFeeAdjustedReturn_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    secondMomentFeeAdjustedReturn P X c n =
      Matrix.of fun i j ↦ ∫ ω, feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω ∂P :=
  rfl

/-- Entrywise evaluation of `secondMomentFeeAdjustedReturn`. -/
@[simp, grind =]
theorem secondMomentFeeAdjustedReturn_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (i j : Fin m) :
    secondMomentFeeAdjustedReturn P X c n i j =
      ∫ ω, feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω ∂P :=
  rfl

/-- Second-order Taylor quadratic approximation $\widehat{g}_n(K) = \frac{1}{n}(K^T
\mathbb{E}[\widetilde{\mathcal{X}}_n] - \frac{1}{2} K^T \mathbb{E}[\widetilde{\mathcal{X}}_n
\widetilde{\mathcal{X}}_n^T] K)$ of the frequency-dependent expected logarithmic growth. -/
noncomputable def approxFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (K ⬝ᵥ expectedFeeAdjustedReturn P X c n -
    (1 / 2) * (K ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ K)))

/-- Functional definitional identity for `approxFreqELG`. -/
theorem approxFreqELG_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) :
    approxFreqELG P X K c = fun n : ℕ ↦
      (1 / (n : ℝ)) * (K ⬝ᵥ expectedFeeAdjustedReturn P X c n -
        (1 / 2) * (K ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ K))) :=
  rfl

/-- Pointwise evaluation formula for `approxFreqELG`. -/
@[simp, grind =]
theorem approxFreqELG_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) :
    approxFreqELG P X K c n =
      (1 / (n : ℝ)) * (K ⬝ᵥ expectedFeeAdjustedReturn P X c n -
        (1 / 2) * (K ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ K))) :=
  rfl

/-- Explicit finite-sum expansion of `approxFreqELG`. -/
theorem approxFreqELG_eq_sum {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) :
    approxFreqELG P X K c n =
      (1 / (n : ℝ)) * (∑ i, K i * expectedFeeAdjustedReturn P X c n i -
        (1 / 2) * ∑ i, ∑ j, K i * secondMomentFeeAdjustedReturn P X c n i j * K j) := by
  rw [approxFreqELG_apply]
  congr 2
  have hquad : K ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ K) =
      ∑ i, ∑ j, K i * secondMomentFeeAdjustedReturn P X c n i j * K j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]

private lemma measurable_feeAdjustedReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : ℕ → Ω → Fin m → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    Measurable (feeAdjustedReturn X c n i) := by
  have hterm : ∀ k ∈ Finset.range n, Measurable (fun ω ↦ 1 + X k ω i) := fun k _ ↦
    measurable_const.add ((measurable_pi_apply i).comp (hX_meas k))
  have hprod : Measurable (fun ω ↦ ∏ k ∈ Finset.range n, (1 + X k ω i)) :=
    Finset.measurable_prod (Finset.range n) hterm
  have hfun : feeAdjustedReturn X c n i =
      fun ω ↦ (∏ k ∈ Finset.range n, (1 + X k ω i)) - (1 + c i) := by
    ext ω
    rw [feeAdjustedReturn_apply, compoundReturn_apply]
    ring
  rw [hfun]
  exact hprod.sub_const (1 + c i)

/-- Under per-period return bounds `X_min i ≤ X k ω i ≤ X_max i` with `-1 < X_min i` and
measurability of each `X k`, both the fee-adjusted returns and all their pairwise products are
`P`-integrable on a probability space. -/
theorem integrable_feeAdjusted_and_sq_of_bounded {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i) :
    (∀ i, Integrable (feeAdjustedReturn X c n i) P) ∧
      (∀ i j,
        Integrable (fun ω ↦ feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω) P) := by
  let M : Fin m → ℝ := fun i ↦
    max |compoundReturnMin X_min n i - c i| |compoundReturnMax X_max n i - c i|
  have hae_bound : ∀ i, ∀ᵐ ω ∂P, ‖feeAdjustedReturn X c n i ω‖ ≤ M i := by
    intro i
    filter_upwards [ae_all_iff.mpr hX_bnd] with ω hω
    obtain ⟨hlow, hupp⟩ := compoundReturn_bounds (hX_min i) (fun k _ ↦ hω k i)
    rw [Real.norm_eq_abs, feeAdjustedReturn_apply, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (compoundReturnMin X_min n i - c i),
        le_max_left |compoundReturnMin X_min n i - c i| |compoundReturnMax X_max n i - c i|]
    · linarith [le_abs_self (compoundReturnMax X_max n i - c i),
        le_max_right |compoundReturnMin X_min n i - c i| |compoundReturnMax X_max n i - c i|]
  have hint1 : ∀ i, Integrable (feeAdjustedReturn X c n i) P := fun i ↦
    (integrable_const (M i)).mono'
      (measurable_feeAdjustedReturn hX_meas c n i).aestronglyMeasurable (hae_bound i)
  refine ⟨hint1, fun i j ↦ ?_⟩
  have hmeas_prod :
      Measurable (fun ω ↦ feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω) :=
    (measurable_feeAdjustedReturn hX_meas c n i).mul (measurable_feeAdjustedReturn hX_meas c n j)
  refine (integrable_const (M i * M j)).mono' hmeas_prod.aestronglyMeasurable ?_
  filter_upwards [hae_bound i, hae_bound j] with ω hi hj
  rw [norm_mul]
  exact mul_le_mul hi hj (norm_nonneg _) (le_trans (norm_nonneg _) hi)

/-- Symmetry (`IsHermitian`) of `secondMomentFeeAdjustedReturn P X c n`. -/
theorem isHermitian_secondMomentFeeAdjustedReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    (secondMomentFeeAdjustedReturn P X c n).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply, secondMomentFeeAdjustedReturn_apply,
    secondMomentFeeAdjustedReturn_apply, star_trivial]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- Quadratic-form identity expressing `v ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ v)` as the
second moment $\mathbb{E}[(\sum_i v_i \widetilde{\mathcal{X}}_{n,i})^2]$. -/
theorem dotProduct_secondMoment_mulVec_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (hsq_int : ∀ i j,
      Integrable (fun ω ↦ feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω) P)
    (v : Fin m → ℝ) :
    v ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ v) =
      ∫ ω, (∑ i, v i * feeAdjustedReturn X c n i ω) ^ 2 ∂P := by
  have hterm_int : ∀ i j, Integrable
      (fun ω ↦ (v i * v j) * (feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω)) P :=
    fun i j ↦ (hsq_int i j).const_mul (v i * v j)
  have hrow_int : ∀ i, Integrable
      (fun ω ↦ ∑ j, (v i * v j) * (feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω)) P :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  have hsq_eq : (fun ω ↦ (∑ i, v i * feeAdjustedReturn X c n i ω) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (v i * v j) *
        (feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq_eq, integral_finsetSum Finset.univ fun i _ ↦ hrow_int i]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, secondMomentFeeAdjustedReturn_apply]
  ring

/-- Positive semidefiniteness of `secondMomentFeeAdjustedReturn P X c n` whenever all pairwise
products of fee-adjusted returns are `P`-integrable. -/
theorem posSemidef_secondMomentFeeAdjustedReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (hsq_int : ∀ i j,
      Integrable (fun ω ↦ feeAdjustedReturn X c n i ω * feeAdjustedReturn X c n j ω) P) :
    (secondMomentFeeAdjustedReturn P X c n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_secondMomentFeeAdjustedReturn P X c n, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_secondMoment_mulVec_eq_integral_sq hsq_int v]
  exact integral_nonneg fun ω ↦ sq_nonneg _

private lemma dotProduct_mulVec_comm_of_isHermitian {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsHermitian) (u v : Fin m → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  have hsymm : ∀ i j, Q i j = Q j i := fun i j ↦ by
    have hij := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply] using hij.symm
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsymm i j]
  ring

private lemma approxFreqELG_combo_sub {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    {a b : ℝ} (hab : a + b = 1) (K₁ K₂ : Fin m → ℝ) :
    approxFreqELG P X (a • K₁ + b • K₂) c n -
        (a * approxFreqELG P X K₁ c n + b * approxFreqELG P X K₂ c n) =
      (1 / (n : ℝ)) * (1 / 2) * (a * b) *
        ((K₁ - K₂) ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ (K₁ - K₂))) := by
  set Q := secondMomentFeeAdjustedReturn P X c n
  set μ := expectedFeeAdjustedReturn P X c n
  have hcomm : K₁ ⬝ᵥ (Q *ᵥ K₂) = K₂ ⬝ᵥ (Q *ᵥ K₁) :=
    dotProduct_mulVec_comm_of_isHermitian (isHermitian_secondMomentFeeAdjustedReturn P X c n)
      K₁ K₂
  have hlin : (a • K₁ + b • K₂) ⬝ᵥ μ = a * (K₁ ⬝ᵥ μ) + b * (K₂ ⬝ᵥ μ) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hquad_combo : (a • K₁ + b • K₂) ⬝ᵥ (Q *ᵥ (a • K₁ + b • K₂)) =
      a ^ 2 * (K₁ ⬝ᵥ (Q *ᵥ K₁)) + 2 * a * b * (K₁ ⬝ᵥ (Q *ᵥ K₂)) +
        b ^ 2 * (K₂ ⬝ᵥ (Q *ᵥ K₂)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hcomm]
    ring
  have hquad_diff : (K₁ - K₂) ⬝ᵥ (Q *ᵥ (K₁ - K₂)) =
      K₁ ⬝ᵥ (Q *ᵥ K₁) - 2 * (K₁ ⬝ᵥ (Q *ᵥ K₂)) + K₂ ⬝ᵥ (Q *ᵥ K₂) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← hcomm]
    ring
  have ha2 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (1 - a) := by ring
      _ = a * b := by rw [← hab, add_sub_cancel_left]
  have hb2 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (1 - b) := by ring
      _ = a * b := by rw [← hab, add_sub_cancel_right, mul_comm]
  have hquad_id :
      a * (K₁ ⬝ᵥ (Q *ᵥ K₁)) + b * (K₂ ⬝ᵥ (Q *ᵥ K₂)) -
        (a • K₁ + b • K₂) ⬝ᵥ (Q *ᵥ (a • K₁ + b • K₂)) =
      (a * b) * ((K₁ - K₂) ⬝ᵥ (Q *ᵥ (K₁ - K₂))) := by
    rw [hquad_combo, hquad_diff]
    calc a * (K₁ ⬝ᵥ (Q *ᵥ K₁)) + b * (K₂ ⬝ᵥ (Q *ᵥ K₂)) -
          (a ^ 2 * (K₁ ⬝ᵥ (Q *ᵥ K₁)) + 2 * a * b * (K₁ ⬝ᵥ (Q *ᵥ K₂)) +
            b ^ 2 * (K₂ ⬝ᵥ (Q *ᵥ K₂)))
        = (a - a ^ 2) * (K₁ ⬝ᵥ (Q *ᵥ K₁)) - 2 * a * b * (K₁ ⬝ᵥ (Q *ᵥ K₂)) +
            (b - b ^ 2) * (K₂ ⬝ᵥ (Q *ᵥ K₂)) := by ring
      _ = (a * b) * (K₁ ⬝ᵥ (Q *ᵥ K₁)) - 2 * a * b * (K₁ ⬝ᵥ (Q *ᵥ K₂)) +
            (a * b) * (K₂ ⬝ᵥ (Q *ᵥ K₂)) := by rw [ha2, hb2]
      _ = (a * b) * (K₁ ⬝ᵥ (Q *ᵥ K₁) - 2 * (K₁ ⬝ᵥ (Q *ᵥ K₂)) + K₂ ⬝ᵥ (Q *ᵥ K₂)) := by ring
  rw [approxFreqELG_apply, approxFreqELG_apply, approxFreqELG_apply]
  change (1 / (n : ℝ)) * ((a • K₁ + b • K₂) ⬝ᵥ μ -
      (1 / 2) * ((a • K₁ + b • K₂) ⬝ᵥ (Q *ᵥ (a • K₁ + b • K₂)))) -
    (a * ((1 / (n : ℝ)) * (K₁ ⬝ᵥ μ - (1 / 2) * (K₁ ⬝ᵥ (Q *ᵥ K₁)))) +
      b * ((1 / (n : ℝ)) * (K₂ ⬝ᵥ μ - (1 / 2) * (K₂ ⬝ᵥ (Q *ᵥ K₂))))) =
    (1 / (n : ℝ)) * (1 / 2) * (a * b) * ((K₁ - K₂) ⬝ᵥ (Q *ᵥ (K₁ - K₂)))
  rw [hlin, mul_assoc ((1 / (n : ℝ)) * (1 / 2)) (a * b), ← hquad_id]
  ring

/-- Global concavity of `K ↦ approxFreqELG P X K c n` on `Set.univ` whenever
`secondMomentFeeAdjustedReturn P X c n` is positive semidefinite. -/
theorem concaveOn_univ_approxFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef) :
    ConcaveOn ℝ Set.univ (fun K ↦ approxFreqELG P X K c n) := by
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, ← sub_nonneg, approxFreqELG_combo_sub P X c n hab K₁ K₂]
  have hpsd : 0 ≤ (K₁ - K₂) ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ (K₁ - K₂)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (K₁ - K₂)
  positivity

/-- Concavity of `K ↦ approxFreqELG P X K c n` on `unitSimplex m` whenever
`secondMomentFeeAdjustedReturn P X c n` is positive semidefinite. -/
theorem concaveOn_approxFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef) :
    ConcaveOn ℝ (unitSimplex m) (fun K ↦ approxFreqELG P X K c n) :=
  ⟨convex_unitSimplex m, fun K₁ _ K₂ _ _ _ ha hb hab ↦
    (concaveOn_univ_approxFreqELG hQ).2 (Set.mem_univ K₁) (Set.mem_univ K₂) ha hb hab⟩

/-- Continuity of `K ↦ approxFreqELG P X K c n` across `Fin m → ℝ`. -/
theorem continuous_approxFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    Continuous (fun K ↦ approxFreqELG P X K c n) := by
  have hfun : (fun K : Fin m → ℝ ↦ approxFreqELG P X K c n) = fun K ↦
      (1 / (n : ℝ)) * (∑ i, K i * expectedFeeAdjustedReturn P X c n i -
        (1 / 2) * ∑ i, ∑ j, K i * secondMomentFeeAdjustedReturn P X c n i j * K j) := by
    ext K
    exact approxFreqELG_eq_sum P X K c n
  rw [hfun]
  refine continuous_const.mul ((continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).mul continuous_const).sub (continuous_const.mul
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply i).mul continuous_const).mul (continuous_apply j))))

/-- Existence of a global maximizer `KHatStar ∈ unitSimplex m` for `K ↦ approxFreqELG P X K c n`
whenever `0 < m`. -/
theorem exists_isMaxOn_approxFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (hm : 0 < m) :
    ∃ KHatStar ∈ unitSimplex m,
      IsMaxOn (fun K ↦ approxFreqELG P X K c n) (unitSimplex m) KHatStar :=
  (isCompact_unitSimplex m).exists_isMaxOn (nonempty_unitSimplex hm)
    (continuous_approxFreqELG P X c n).continuousOn

end TaylorApproximation

/-! ### Necessary and sufficient KKT optimality conditions -/

section OptimalityConditions

/-- Coordinate `i` of the unscaled gradient $\mathbb{E}[\widetilde{\mathcal{X}}_n] -
\mathbb{E}[\widetilde{\mathcal{X}}_n \widetilde{\mathcal{X}}_n^T] K$ of the quadratic
approximation objective at portfolio weight `K`. -/
noncomputable def approxGrad {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) (i : Fin m) : ℝ :=
  expectedFeeAdjustedReturn P X c n i - (secondMomentFeeAdjustedReturn P X c n *ᵥ K) i

/-- Functional definitional identity for `approxGrad`. -/
theorem approxGrad_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (K : Fin m → ℝ) :
    approxGrad P X c n K = fun i ↦
      expectedFeeAdjustedReturn P X c n i - (secondMomentFeeAdjustedReturn P X c n *ᵥ K) i :=
  rfl

/-- Coordinatewise evaluation of `approxGrad`. -/
@[simp, grind =]
theorem approxGrad_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) (i : Fin m) :
    approxGrad P X c n K i =
      expectedFeeAdjustedReturn P X c n i - (secondMomentFeeAdjustedReturn P X c n *ᵥ K) i :=
  rfl

/-- Simplex Lagrange multiplier $\lambda(K) = K^T (\mathbb{E}[\widetilde{\mathcal{X}}_n] -
\mathbb{E}[\widetilde{\mathcal{X}}_n \widetilde{\mathcal{X}}_n^T] K)$ associated with weight `K`. -/
noncomputable def approxMultiplier {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (K : Fin m → ℝ) : ℝ :=
  K ⬝ᵥ approxGrad P X c n K

/-- Functional definitional identity for `approxMultiplier`. -/
theorem approxMultiplier_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    approxMultiplier P X c n = fun K ↦ K ⬝ᵥ approxGrad P X c n K :=
  rfl

/-- Pointwise evaluation formula for `approxMultiplier`. -/
@[simp, grind =]
theorem approxMultiplier_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (K : Fin m → ℝ) :
    approxMultiplier P X c n K = K ⬝ᵥ approxGrad P X c n K :=
  rfl

/-- Expanded dot-product formula for `approxMultiplier`. -/
theorem approxMultiplier_eq_expanded {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (K : Fin m → ℝ) :
    approxMultiplier P X c n K =
      K ⬝ᵥ expectedFeeAdjustedReturn P X c n -
        K ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ K) := by
  rw [approxMultiplier_apply]
  have hfun : approxGrad P X c n K =
      expectedFeeAdjustedReturn P X c n - secondMomentFeeAdjustedReturn P X c n *ᵥ K := by
    ext i
    rfl
  rw [hfun, dotProduct_sub]

/-- Karush–Kuhn–Tucker ($\mathrm{KKT}$) optimality conditions for the approximate log-optimal
portfolio problem at `KStar`: `approxGrad P X c n KStar i = approxMultiplier P X c n KStar`
whenever `0 < KStar i`, and `approxGrad P X c n KStar i ≤ approxMultiplier P X c n KStar`
whenever `KStar i = 0`. -/
def IsApproxLogOptimalKKT {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (KStar : Fin m → ℝ) : Prop :=
  (∀ i, 0 < KStar i → approxGrad P X c n KStar i = approxMultiplier P X c n KStar) ∧
    (∀ i, KStar i = 0 → approxGrad P X c n KStar i ≤ approxMultiplier P X c n KStar)

/-- Definitional unfolding of `IsApproxLogOptimalKKT`. -/
theorem isApproxLogOptimalKKT_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (KStar : Fin m → ℝ) :
    IsApproxLogOptimalKKT P X c n KStar =
      ((∀ i, 0 < KStar i → approxGrad P X c n KStar i = approxMultiplier P X c n KStar) ∧
        (∀ i, KStar i = 0 → approxGrad P X c n KStar i ≤ approxMultiplier P X c n KStar)) :=
  rfl

/-- Characterization of `IsApproxLogOptimalKKT`. -/
@[simp, grind =]
theorem isApproxLogOptimalKKT_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (KStar : Fin m → ℝ) :
    IsApproxLogOptimalKKT P X c n KStar ↔
      (∀ i, 0 < KStar i → approxGrad P X c n KStar i = approxMultiplier P X c n KStar) ∧
        (∀ i, KStar i = 0 → approxGrad P X c n KStar i ≤ approxMultiplier P X c n KStar) :=
  Iff.rfl

/-- Expanded coordinate-sum and quadratic-form characterization of `IsApproxLogOptimalKKT`. -/
theorem isApproxLogOptimalKKT_iff_expanded {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (KStar : Fin m → ℝ) :
    IsApproxLogOptimalKKT P X c n KStar ↔
      (∀ i, 0 < KStar i →
        expectedFeeAdjustedReturn P X c n i -
          ∑ j, KStar j * secondMomentFeeAdjustedReturn P X c n i j =
        KStar ⬝ᵥ expectedFeeAdjustedReturn P X c n -
          KStar ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ KStar)) ∧
      (∀ i, KStar i = 0 →
        expectedFeeAdjustedReturn P X c n i -
          ∑ j, KStar j * secondMomentFeeAdjustedReturn P X c n i j ≤
        KStar ⬝ᵥ expectedFeeAdjustedReturn P X c n -
          KStar ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ KStar)) := by
  rw [isApproxLogOptimalKKT_iff, approxMultiplier_eq_expanded]
  have hgrad : ∀ i, approxGrad P X c n KStar i =
      expectedFeeAdjustedReturn P X c n i -
        ∑ j, KStar j * secondMomentFeeAdjustedReturn P X c n i j := by
    intro i
    rw [approxGrad_apply, Matrix.mulVec]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hgrad]

/-- For `KStar ∈ unitSimplex m`, `IsApproxLogOptimalKKT P X c n KStar` holds if and only if
`approxGrad P X c n KStar i ≤ approxMultiplier P X c n KStar` for every coordinate `i`. -/
theorem isApproxLogOptimalKKT_iff_forall_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    {KStar : Fin m → ℝ} (hKStar : KStar ∈ unitSimplex m) :
    IsApproxLogOptimalKKT P X c n KStar ↔
      ∀ i, approxGrad P X c n KStar i ≤ approxMultiplier P X c n KStar := by
  rw [isApproxLogOptimalKKT_iff]
  refine ⟨fun ⟨hpos, hzero⟩ i ↦ ?_, fun hle ↦ ⟨fun i hi ↦ ?_, fun i _ ↦ hle i⟩⟩
  · rcases (nonneg_of_mem_unitSimplex hKStar i).eq_or_lt with hi0 | hi_pos
    · exact hzero i hi0.symm
    · exact (hpos i hi_pos).le
  · have hsum : ∑ j, KStar j *
        (approxMultiplier P X c n KStar - approxGrad P X c n KStar j) = 0 := by
      calc ∑ j, KStar j * (approxMultiplier P X c n KStar - approxGrad P X c n KStar j)
          = (∑ j, KStar j) * approxMultiplier P X c n KStar -
              KStar ⬝ᵥ approxGrad P X c n KStar := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, dotProduct]
        _ = 1 * approxMultiplier P X c n KStar - approxMultiplier P X c n KStar := by
            rw [sum_eq_one_of_mem_unitSimplex hKStar, approxMultiplier_apply]
        _ = 0 := by ring
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_unitSimplex hKStar j) (sub_nonneg.mpr (hle j))).mp
      hsum i (Finset.mem_univ i)
    linarith [(mul_eq_zero.mp heach).resolve_left hi.ne']

private lemma approxFreqELG_sub_eq_taylor {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K KStar : Fin m → ℝ) :
    approxFreqELG P X K c n - approxFreqELG P X KStar c n =
      (1 / (n : ℝ)) * ((K - KStar) ⬝ᵥ approxGrad P X c n KStar -
        (1 / 2) * ((K - KStar) ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ (K - KStar)))) := by
  set Q := secondMomentFeeAdjustedReturn P X c n
  set μ := expectedFeeAdjustedReturn P X c n
  have hcomm : K ⬝ᵥ (Q *ᵥ KStar) = KStar ⬝ᵥ (Q *ᵥ K) :=
    dotProduct_mulVec_comm_of_isHermitian (isHermitian_secondMomentFeeAdjustedReturn P X c n)
      K KStar
  have hgrad_fun : approxGrad P X c n KStar = μ - Q *ᵥ KStar := by
    ext i
    rfl
  have h1 : (K - KStar) ⬝ᵥ approxGrad P X c n KStar =
      K ⬝ᵥ μ - KStar ⬝ᵥ μ - K ⬝ᵥ (Q *ᵥ KStar) + KStar ⬝ᵥ (Q *ᵥ KStar) := by
    rw [hgrad_fun, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have h2 : (K - KStar) ⬝ᵥ (Q *ᵥ (K - KStar)) =
      K ⬝ᵥ (Q *ᵥ K) - 2 * (K ⬝ᵥ (Q *ᵥ KStar)) + KStar ⬝ᵥ (Q *ᵥ KStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← hcomm]
    ring
  rw [approxFreqELG_apply, approxFreqELG_apply]
  dsimp only [Q, μ] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- Characterization of global maximizers of `approxFreqELG` on `unitSimplex m` via
`IsApproxLogOptimalKKT` whenever `1 ≤ n` and `secondMomentFeeAdjustedReturn P X c n` is
positive semidefinite. -/
theorem isMaxOn_approxFreqELG_iff_kkt_of_posSemidef {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ} {KStar : Fin m → ℝ}
    (hn : 1 ≤ n) (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef)
    (hKStar : KStar ∈ unitSimplex m) :
    IsMaxOn (fun K ↦ approxFreqELG P X K c n) (unitSimplex m) KStar ↔
      IsApproxLogOptimalKKT P X c n KStar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  rw [isApproxLogOptimalKKT_iff_forall_le P X c n hKStar]
  constructor
  · intro hmax i
    classical
    let e : Fin m → ℝ := Pi.single i (1 : ℝ)
    have he : e ∈ unitSimplex m := single_mem_unitSimplex i
    let C : ℝ := (e - KStar) ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ (e - KStar))
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
        approxGrad P X c n KStar i - approxMultiplier P X c n KStar ≤ (1 / 2) * t * C := by
      intro t ht0 ht1
      let Kt : Fin m → ℝ := (1 - t) • KStar + t • e
      have hKt : Kt ∈ unitSimplex m :=
        convex_unitSimplex m hKStar he (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      have hle : approxFreqELG P X Kt c n - approxFreqELG P X KStar c n ≤ 0 :=
        sub_nonpos.mpr (hmax hKt)
      have hdiff : Kt - KStar = t • (e - KStar) := by
        ext j
        simp [Kt]
        ring
      have hlin : (Kt - KStar) ⬝ᵥ approxGrad P X c n KStar =
          t * (approxGrad P X c n KStar i - approxMultiplier P X c n KStar) := by
        rw [hdiff, smul_dotProduct, smul_eq_mul, sub_dotProduct, ← approxMultiplier_apply]
        have he_dot : e ⬝ᵥ approxGrad P X c n KStar = approxGrad P X c n KStar i := by
          simp [e, single_dotProduct]
        rw [he_dot]
      have hquad : (Kt - KStar) ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ (Kt - KStar)) =
          t ^ 2 * C := by
        rw [hdiff, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [C]
        ring
      rw [approxFreqELG_sub_eq_taylor, hlin, hquad] at hle
      have hinner : t * (approxGrad P X c n KStar i - approxMultiplier P X c n KStar) -
          (1 / 2) * (t ^ 2 * C) ≤ 0 :=
        nonpos_of_mul_nonpos_right hle hinv_pos
      have hdiv : (t * (approxGrad P X c n KStar i - approxMultiplier P X c n KStar) -
          (1 / 2) * (t ^ 2 * C)) / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hinner ht0.le
      have hsimp : (t * (approxGrad P X c n KStar i - approxMultiplier P X c n KStar) -
          (1 / 2) * (t ^ 2 * C)) / t =
          approxGrad P X c n KStar i - approxMultiplier P X c n KStar - (1 / 2) * t * C := by
        field_simp [ht0.ne']
      linarith
    by_contra! hgt
    set d : ℝ := approxGrad P X c n KStar i - approxMultiplier P X c n KStar
    have hd_pos : 0 < d := sub_pos.mpr hgt
    rcases le_or_gt C 0 with hC0 | hC_pos
    · have h1 := hstep 1 zero_lt_one le_rfl
      nlinarith
    · set t : ℝ := min 1 (d / C)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hd_pos hC_pos)
      have ht_le1 : t ≤ 1 := min_le_left 1 (d / C)
      have ht_le_div : t ≤ d / C := min_le_right 1 (d / C)
      have htC : t * C ≤ d := (le_div_iff₀ hC_pos).mp ht_le_div
      have ht := hstep t ht_pos ht_le1
      linarith
  · intro hkkt K hK
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [← sub_nonpos, approxFreqELG_sub_eq_taylor]
    have hlin_nonpos : (K - KStar) ⬝ᵥ approxGrad P X c n KStar ≤ 0 := by
      have hsum_eq : (K - KStar) ⬝ᵥ approxGrad P X c n KStar =
          ∑ i, K i * (approxGrad P X c n KStar i - approxMultiplier P X c n KStar) := by
        rw [sub_dotProduct, ← approxMultiplier_apply]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_eq_one_of_mem_unitSimplex hK, one_mul, dotProduct]
      rw [hsum_eq]
      exact Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mem_unitSimplex hK i) (sub_nonpos.mpr (hkkt i))
    have hquad_nonneg : 0 ≤
        (K - KStar) ⬝ᵥ (secondMomentFeeAdjustedReturn P X c n *ᵥ (K - KStar)) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (K - KStar)
    exact mul_nonpos_of_nonneg_of_nonpos hinv_pos.le (by linarith)

/-- Necessary and sufficient Karush–Kuhn–Tucker optimality conditions for the approximate
frequency-dependent log-optimal portfolio problem under bounded measurable per-period returns. -/
theorem isMaxOn_approxFreqELG_iff_kkt {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ} {KStar : Fin m → ℝ}
    (hn : 1 ≤ n) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hKStar : KStar ∈ unitSimplex m) :
    IsMaxOn (fun K ↦ approxFreqELG P X K c n) (unitSimplex m) KStar ↔
      IsApproxLogOptimalKKT P X c n KStar := by
  obtain ⟨_, hsq_int⟩ := integrable_feeAdjusted_and_sq_of_bounded hX_meas hX_min hX_bnd
  exact isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn
    (posSemidef_secondMomentFeeAdjustedReturn hsq_int) hKStar

end OptimalityConditions

/-! ### Jensen gap bound between true and approximate optima -/

section JensenGapBound

/-- Jensen's inequality bound on the expected logarithmic growth gap between any two
log-admissible simplex portfolios `K` and `KHat`. -/
theorem reducedFreqELG_sub_le_div_n_log_integral {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {K KHat c : Fin m → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hK : K ∈ unitSimplex m) (hKHat : KHat ∈ unitSimplex m)
    (hK_adm : ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K)
    (hKHat_adm :
      ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) KHat)
    (h_div_int : Integrable (fun ω ↦
      (1 + ∑ i, K i * feeAdjustedReturn X c n i ω) /
        (1 + ∑ i, KHat i * feeAdjustedReturn X c n i ω)) P) :
    reducedFreqELG P X K c n - reducedFreqELG P X KHat c n ≤
      (1 / (n : ℝ)) * Real.log (∫ ω, (1 + ∑ i, K i * feeAdjustedReturn X c n i ω) /
        (1 + ∑ i, KHat i * feeAdjustedReturn X c n i ω) ∂P) := by
  let Z : Ω → ℝ := fun ω ↦
    (1 + ∑ i, K i * feeAdjustedReturn X c n i ω) /
      (1 + ∑ i, KHat i * feeAdjustedReturn X c n i ω)
  have hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω := by
    filter_upwards [hK_adm.2.1, hKHat_adm.2.1] with ω h1 h2
    rw [portfolioGrossReturn_feeAdjustedGrossReturn_eq X K c n ω hK] at h1
    rw [portfolioGrossReturn_feeAdjustedGrossReturn_eq X KHat c n ω hKHat] at h2
    exact div_pos h1 h2
  set μ : ℝ := ∫ ω, Z ω ∂P
  have hZ_nonneg : 0 ≤ᵐ[P] Z := hZ_pos.mono fun _ h ↦ h.le
  have hμ_nonneg : 0 ≤ μ := integral_nonneg_of_ae hZ_nonneg
  have hμ_pos : 0 < μ := by
    rcases hμ_nonneg.eq_or_lt with h0 | hpos
    · have hZ0 : Z =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hZ_nonneg h_div_int).mp h0.symm
      obtain ⟨ω, hω_pos, hω_zero⟩ := (hZ_pos.and hZ0).exists
      exfalso
      exact hω_pos.ne' hω_zero
    · exact hpos
  have hlog_ae :
      (fun ω ↦ ProbabilityTheory.portfolioLogGrowth K (feeAdjustedGrossReturn X c n) ω -
        ProbabilityTheory.portfolioLogGrowth KHat (feeAdjustedGrossReturn X c n) ω) =ᵐ[P]
      fun ω ↦ Real.log (Z ω) := by
    filter_upwards [hK_adm.2.1, hKHat_adm.2.1] with ω h1 h2
    rw [ProbabilityTheory.portfolioLogGrowth_apply, ProbabilityTheory.portfolioLogGrowth_apply,
      ← Real.log_div h1.ne' h2.ne',
      portfolioGrossReturn_feeAdjustedGrossReturn_eq X K c n ω hK,
      portfolioGrossReturn_feeAdjustedGrossReturn_eq X KHat c n ω hKHat]
  have hlogZ_int : Integrable (fun ω ↦ Real.log (Z ω)) P :=
    (hK_adm.2.2.sub hKHat_adm.2.2).congr hlog_ae
  have hle_tangent : (fun ω ↦ Real.log (Z ω) - Real.log μ) ≤ᵐ[P] fun ω ↦ Z ω / μ - 1 := by
    filter_upwards [hZ_pos] with ω hω
    rw [← Real.log_div hω.ne' hμ_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hω hμ_pos)
  have hint_tangent : ∫ ω, (Real.log (Z ω) - Real.log μ) ∂P ≤ ∫ ω, (Z ω / μ - 1) ∂P :=
    integral_mono_ae (hlogZ_int.sub (integrable_const (Real.log μ)))
      ((h_div_int.div_const μ).sub (integrable_const 1)) hle_tangent
  have hlog_le : ∫ ω, Real.log (Z ω) ∂P ≤ Real.log μ := by
    rw [integral_sub hlogZ_int (integrable_const (Real.log μ)),
      integral_sub (h_div_int.div_const μ) (integrable_const 1),
      integral_div, integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      one_mul, one_mul, div_self hμ_pos.ne', sub_self] at hint_tangent
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := (div_pos zero_lt_one hn_pos).le
  rw [reducedFreqELG_def, reducedFreqELG_def, ← mul_sub,
    ProbabilityTheory.expectedLogGrowth_def, ProbabilityTheory.expectedLogGrowth_def,
    ← integral_sub hK_adm.2.2 hKHat_adm.2.2, integral_congr_ae hlog_ae]
  exact mul_le_mul_of_nonneg_left hlog_le hinv_nonneg

/-- Nonnegativity and Jensen logarithmic integral upper bound on `reducedFreqELG P X KStar c n -
reducedFreqELG P X KHatStar c n` when `KStar` maximizes `reducedFreqELG` on `unitSimplex m`. -/
theorem reducedFreqELG_sub_le_log_integral_of_isMaxOn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {KStar KHatStar c : Fin m → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hKStar : KStar ∈ unitSimplex m) (hKHatStar : KHatStar ∈ unitSimplex m)
    (hKStar_adm :
      ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) KStar)
    (hKHatStar_adm :
      ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) KHatStar)
    (h_div_int : Integrable (fun ω ↦
      (1 + ∑ i, KStar i * feeAdjustedReturn X c n i ω) /
        (1 + ∑ i, KHatStar i * feeAdjustedReturn X c n i ω)) P)
    (hmax : IsMaxOn (fun w ↦ reducedFreqELG P X w c n) (unitSimplex m) KStar) :
    0 ≤ reducedFreqELG P X KStar c n - reducedFreqELG P X KHatStar c n ∧
      reducedFreqELG P X KStar c n - reducedFreqELG P X KHatStar c n ≤
        Real.log (∫ ω, (1 + ∑ i, KStar i * feeAdjustedReturn X c n i ω) /
          (1 + ∑ i, KHatStar i * feeAdjustedReturn X c n i ω) ∂P) := by
  have h0 : 0 ≤ reducedFreqELG P X KStar c n - reducedFreqELG P X KHatStar c n :=
    sub_nonneg.mpr (hmax hKHatStar)
  have h1 := reducedFreqELG_sub_le_div_n_log_integral hn hKStar hKHatStar hKStar_adm
    hKHatStar_adm h_div_int
  set L : ℝ := Real.log (∫ ω, (1 + ∑ i, KStar i * feeAdjustedReturn X c n i ω) /
    (1 + ∑ i, KHatStar i * feeAdjustedReturn X c n i ω) ∂P)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  have hL_nonneg : 0 ≤ L := nonneg_of_mul_nonneg_right (h0.trans h1) hinv_pos
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge hn_pos.le
  have h2 : (1 / (n : ℝ)) * L ≤ L := by
    calc (1 / (n : ℝ)) * L ≤ 1 * L := mul_le_mul_of_nonneg_right hinv_le hL_nonneg
      _ = L := one_mul L
  exact ⟨h0, h1.trans h2⟩

end JensenGapBound

/-! ### Two-fund theorem for approximate log-optimal portfolios -/

section TwoFundTheorem

/-- Convex combination $\overline{K}_\alpha = \alpha K' + (1 - \alpha) K''$ of two portfolio weight
vectors `K'` and `K''` with mixing parameter `α : ℝ`. -/
def convexCombo {m : ℕ} (α : ℝ) (K' K'' : Fin m → ℝ) : Fin m → ℝ :=
  α • K' + (1 - α) • K''

/-- Definitional unfolding of `convexCombo`. -/
theorem convexCombo_def {m : ℕ} (α : ℝ) (K' K'' : Fin m → ℝ) :
    convexCombo α K' K'' = α • K' + (1 - α) • K'' :=
  rfl

/-- Coordinatewise evaluation of `convexCombo`. -/
@[simp, grind =]
theorem convexCombo_apply {m : ℕ} (α : ℝ) (K' K'' : Fin m → ℝ) (i : Fin m) :
    convexCombo α K' K'' i = α * K' i + (1 - α) * K'' i :=
  rfl

/-- Any convex combination `convexCombo α K' K''` with `α ∈ Set.Icc 0 1` of two weights
`K', K'' ∈ unitSimplex m` lies in `unitSimplex m`. -/
theorem convexCombo_mem_unitSimplex {m : ℕ} {α : ℝ} {K' K'' : Fin m → ℝ}
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    convexCombo α K' K'' ∈ unitSimplex m := by
  rw [convexCombo_def]
  exact convex_unitSimplex m hK' hK'' hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)

private lemma mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) {v : Fin m → ℝ}
    (hv : v ⬝ᵥ (Q *ᵥ v) = 0) :
    Q *ᵥ v = 0 := by
  ext i
  classical
  let w : Fin m → ℝ := Pi.single i (1 : ℝ)
  have hw_dot : w ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) i := by
    simp [w, single_dotProduct]
  rw [← hw_dot]
  by_contra! hb
  set a : ℝ := w ⬝ᵥ (Q *ᵥ w)
  set b : ℝ := w ⬝ᵥ (Q *ᵥ v)
  have ha : 0 ≤ a := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg w
  set t : ℝ := -b / (a + 1)
  have hnonneg : 0 ≤ (v + t • w) ⬝ᵥ (Q *ᵥ (v + t • w)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (v + t • w)
  have hcomm : v ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ (Q *ᵥ v) :=
    dotProduct_mulVec_comm_of_isHermitian hQ.isHermitian v w
  have hexpand : (v + t • w) ⬝ᵥ (Q *ᵥ (v + t • w)) = 2 * t * b + t ^ 2 * a := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hv, hcomm]
    dsimp only [a, b]
    ring
  have hneg : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2) / (a + 1) ^ 2) := by
    dsimp only [t]
    have ha1 : a + 1 ≠ 0 := by linarith
    field_simp [ha1]
    ring
  have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have ha1_pos : 0 < a + 1 := by linarith
  have ha2_pos : 0 < a + 2 := by linarith
  have hpos : 0 < b ^ 2 * (a + 2) / (a + 1) ^ 2 :=
    div_pos (mul_pos hb_sq ha2_pos) (sq_pos_of_pos ha1_pos)
  linarith

/-- Any two KKT points `K', K'' ∈ unitSimplex m` of the concave quadratic approximation share the
same second-moment action `secondMomentFeeAdjustedReturn P X c n *ᵥ K' =
secondMomentFeeAdjustedReturn P X c n *ᵥ K''` and the same Lagrange multiplier
`approxMultiplier P X c n K' = approxMultiplier P X c n K''`. -/
theorem secondMoment_mulVec_eq_of_isApproxLogOptimalKKT {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ} {K' K'' : Fin m → ℝ}
    (hn : 1 ≤ n) (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef)
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hkkt' : IsApproxLogOptimalKKT P X c n K')
    (hkkt'' : IsApproxLogOptimalKKT P X c n K'') :
    secondMomentFeeAdjustedReturn P X c n *ᵥ K' = secondMomentFeeAdjustedReturn P X c n *ᵥ K'' ∧
      approxMultiplier P X c n K' = approxMultiplier P X c n K'' := by
  set Q := secondMomentFeeAdjustedReturn P X c n
  set μ := expectedFeeAdjustedReturn P X c n
  have hmax' := (isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn hQ hK').mpr hkkt'
  have hmax'' := (isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn hQ hK'').mpr hkkt''
  have hval_eq : approxFreqELG P X K' c n = approxFreqELG P X K'' c n :=
    le_antisymm (hmax'' hK') (hmax' hK'')
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_mem : convexCombo (1 / 2) K' K'' ∈ unitSimplex m :=
    convexCombo_mem_unitSimplex hK' hK'' hhalf_mem
  have hmid_le : approxFreqELG P X (convexCombo (1 / 2) K' K'') c n ≤ approxFreqELG P X K' c n :=
    hmax' hmid_mem
  have hsub := approxFreqELG_combo_sub P X c n (by norm_num : (1 / 2 : ℝ) + (1 - 1 / 2) = 1) K' K''
  have hcombo_eq : (1 / 2 : ℝ) • K' + (1 - 1 / 2 : ℝ) • K'' = convexCombo (1 / 2) K' K'' := rfl
  rw [hcombo_eq, ← hval_eq] at hsub
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcoeff_pos : (0 : ℝ) < (1 / (n : ℝ)) * (1 / 2) * ((1 / 2) * (1 - 1 / 2)) := by
    positivity
  have hquad_nonpos : (K' - K'') ⬝ᵥ (Q *ᵥ (K' - K'')) ≤ 0 := by
    have hprod_nonpos : (1 / (n : ℝ)) * (1 / 2) * ((1 / 2) * (1 - 1 / 2)) *
        ((K' - K'') ⬝ᵥ (Q *ᵥ (K' - K''))) ≤ 0 := by
      linarith
    exact nonpos_of_mul_nonpos_right hprod_nonpos hcoeff_pos
  have hquad_nonneg : 0 ≤ (K' - K'') ⬝ᵥ (Q *ᵥ (K' - K'')) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (K' - K'')
  have hquad_zero : (K' - K'') ⬝ᵥ (Q *ᵥ (K' - K'')) = 0 :=
    le_antisymm hquad_nonpos hquad_nonneg
  have hmulVec_zero : Q *ᵥ (K' - K'') = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hQ hquad_zero
  have hQ_eq : Q *ᵥ K' = Q *ᵥ K'' := by
    rw [Matrix.mulVec_sub] at hmulVec_zero
    exact sub_eq_zero.mp hmulVec_zero
  refine ⟨hQ_eq, ?_⟩
  have hcomm : (K' - K'') ⬝ᵥ (Q *ᵥ K') = K' ⬝ᵥ (Q *ᵥ (K' - K'')) :=
    dotProduct_mulVec_comm_of_isHermitian hQ.isHermitian (K' - K'') K'
  have hquad_eq : K' ⬝ᵥ (Q *ᵥ K') = K'' ⬝ᵥ (Q *ᵥ K'') := by
    have h0 : K' ⬝ᵥ (Q *ᵥ K') - K'' ⬝ᵥ (Q *ᵥ K'') = 0 := by
      calc K' ⬝ᵥ (Q *ᵥ K') - K'' ⬝ᵥ (Q *ᵥ K'')
          = K' ⬝ᵥ (Q *ᵥ K') - K'' ⬝ᵥ (Q *ᵥ K') := by rw [hQ_eq]
        _ = (K' - K'') ⬝ᵥ (Q *ᵥ K') := (sub_dotProduct K' K'' (Q *ᵥ K')).symm
        _ = K' ⬝ᵥ (Q *ᵥ (K' - K'')) := hcomm
        _ = K' ⬝ᵥ 0 := by rw [hmulVec_zero]
        _ = 0 := dotProduct_zero K'
    exact sub_eq_zero.mp h0
  have hinv_ne : (1 / (n : ℝ)) ≠ 0 := (div_pos zero_lt_one hn_pos).ne'
  rw [approxFreqELG_apply, approxFreqELG_apply] at hval_eq
  have hinner_eq := mul_left_cancel₀ hinv_ne hval_eq
  dsimp only [Q] at hquad_eq
  have hlin_eq : K' ⬝ᵥ μ = K'' ⬝ᵥ μ := by
    dsimp only [μ]
    linarith
  rw [approxMultiplier_eq_expanded, approxMultiplier_eq_expanded]
  dsimp only [μ] at hlin_eq
  linarith

/-- **Two-Fund Theorem (positive semidefinite form)**: any convex combination `convexCombo α K' K''`
with `α ∈ Set.Icc 0 1` of two KKT points `K', K'' ∈ unitSimplex m` belongs to `unitSimplex m`,
satisfies the KKT optimality conditions `IsApproxLogOptimalKKT`, and achieves the same objective
value `approxFreqELG P X K' c n`. -/
theorem two_fund_theorem_of_posSemidef {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    {K' K'' : Fin m → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (hQ : (secondMomentFeeAdjustedReturn P X c n).PosSemidef)
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hkkt' : IsApproxLogOptimalKKT P X c n K')
    (hkkt'' : IsApproxLogOptimalKKT P X c n K'')
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    convexCombo α K' K'' ∈ unitSimplex m ∧
      IsApproxLogOptimalKKT P X c n (convexCombo α K' K'') ∧
      approxFreqELG P X (convexCombo α K' K'') c n = approxFreqELG P X K' c n := by
  have hKbar : convexCombo α K' K'' ∈ unitSimplex m :=
    convexCombo_mem_unitSimplex hK' hK'' hα
  obtain ⟨hQ_eq, hmult_eq⟩ :=
    secondMoment_mulVec_eq_of_isApproxLogOptimalKKT hn hQ hK' hK'' hkkt' hkkt''
  have hQ_bar : secondMomentFeeAdjustedReturn P X c n *ᵥ convexCombo α K' K'' =
      secondMomentFeeAdjustedReturn P X c n *ᵥ K' := by
    rw [convexCombo_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hQ_eq,
      ← add_smul, add_sub_cancel, one_smul]
  have hgrad_bar : approxGrad P X c n (convexCombo α K' K'') = approxGrad P X c n K' := by
    ext i
    rw [approxGrad_apply, approxGrad_apply, hQ_bar]
  have hgrad_eq : approxGrad P X c n K' = approxGrad P X c n K'' := by
    ext i
    rw [approxGrad_apply, approxGrad_apply, hQ_eq]
  have hmult_bar : approxMultiplier P X c n (convexCombo α K' K'') =
      approxMultiplier P X c n K' := by
    rw [approxMultiplier_apply, hgrad_bar, convexCombo_def, add_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, ← approxMultiplier_apply, hgrad_eq,
      ← approxMultiplier_apply, ← hmult_eq]
    ring
  refine ⟨hKbar, ?_, ?_⟩
  · rw [isApproxLogOptimalKKT_iff_forall_le P X c n hKbar]
    intro i
    rw [hgrad_bar, hmult_bar]
    exact (isApproxLogOptimalKKT_iff_forall_le P X c n hK').mp hkkt' i
  · have hmax' := (isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn hQ hK').mpr hkkt'
    have hmax_bar : IsMaxOn (fun K ↦ approxFreqELG P X K c n) (unitSimplex m)
        (convexCombo α K' K'') := by
      refine (isMaxOn_approxFreqELG_iff_kkt_of_posSemidef hn hQ hKbar).mpr ?_
      rw [isApproxLogOptimalKKT_iff_forall_le P X c n hKbar]
      intro i
      rw [hgrad_bar, hmult_bar]
      exact (isApproxLogOptimalKKT_iff_forall_le P X c n hK').mp hkkt' i
    exact le_antisymm (hmax' hKbar) (hmax_bar hK')

/-- **Two-Fund Theorem**: under bounded measurable per-period
returns and `1 ≤ n`, any convex combination `convexCombo α K' K''` (`α ∈ Set.Icc 0 1`) of two
KKT-optimal weights `K', K'' ∈ unitSimplex m` belongs to `unitSimplex m`, satisfies
`IsApproxLogOptimalKKT`, and achieves the same approximate expected logarithmic growth rate
`approxFreqELG P X K' c n`. -/
theorem two_fund_theorem {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    {K' K'' : Fin m → ℝ} {α : ℝ}
    (hn : 1 ≤ n) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hK' : K' ∈ unitSimplex m) (hK'' : K'' ∈ unitSimplex m)
    (hkkt' : IsApproxLogOptimalKKT P X c n K')
    (hkkt'' : IsApproxLogOptimalKKT P X c n K'')
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    convexCombo α K' K'' ∈ unitSimplex m ∧
      IsApproxLogOptimalKKT P X c n (convexCombo α K' K'') ∧
      approxFreqELG P X (convexCombo α K' K'') c n = approxFreqELG P X K' c n := by
  obtain ⟨_, hsq_int⟩ := integrable_feeAdjusted_and_sq_of_bounded hX_meas hX_min hX_bnd
  exact two_fund_theorem_of_posSemidef hn
    (posSemidef_secondMomentFeeAdjustedReturn hsq_int) hK' hK'' hkkt' hkkt'' hα

end TwoFundTheorem

end Papers.arxiv_2301_02754

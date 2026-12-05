module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Vacek, Erin Carson, Kirk M.
   Soodhalter, "The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid
   V-Cycle Methods", arXiv:2306.06182 (v2, arXiv:2306.06182v2), https://arxiv.org/abs/2306.06182,
   DOI: https://doi.org/10.1137/23m1578255, SIAM Journal on Scientific Computing (2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2306_06182.Perturbation

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relative and Absolute Coarsest-Level Convergence Analysis of Inexact V-Cycle Methods

Formalization of Sections 3.1 and 3.2 (relative and absolute coarsest-level accuracy analyses of
inexact V-cycle multigrid methods, uniform convergence across parameter families, multi-step
perturbation recurrences, and geometric-series error bounds) of Petr Vacek, Erin Carson, and
Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves on the Convergence of
Multigrid V-Cycle Methods* (`arXiv:2306.06182v2`, *SIAM Journal on Scientific Computing*, 2024,
`doi:10.1137/23m1578255`), proved under standard Lean axioms on canonical `Mathlib` and
`PaperLib` matrix and Euclidean-space carriers.

## Main declarations

- **Relative accuracy & uniform convergence** (`\label{subsec:analysis_relative}`,
  `\label{thm:oneV-cycle}`): `energyNorm_exVCycleStep_sub_vCycleStep_le_of_rel`,
  `energyNorm_exVCycleStep_sub_vCycleStep_div_le_of_rel`, `energyNorm_sub_vCycleStep_le_of_rel`,
  `energyNorm_sub_inVCycleIterate_le_of_rel`, `tendsto_energyNorm_sub_inVCycleIterate_of_rel`,
  `tendsto_inVCycleIterate_of_rel`, `thm_oneVCycle`, `uniform_inVCycle_rate_lt`,
  `uniform_inVCycle_convergence`.
- **Absolute accuracy & non-vacuity witness** (`\label{subsec:analysis_absolute}`,
  `\label{thm:absolute_approach}`): `inVCycleStepPerturbation`, `inVCycleStepPerturbation_def`,
  `sub_inVCycleIterate_succ`, `sub_inVCycleIterate_eq_add_sum`,
  `exVCycleIterate_sub_inVCycleIterate_eq_sum`,
  `energyNorm_exVCycleIterate_sub_inVCycleIterate_le_sum_perturbation`,
  `energyNorm_exVCycleIterate_sub_inVCycleIterate_le_sum_coarse`,
  `energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_abs`,
  `energyNorm_sub_inVCycleIterate_le_add_of_abs`, `thm_absolute_approach`,
  `exists_vCycle_relative_and_absolute_convergence_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06182

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Private Norm, Algebraic, and Series Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma toEuclideanLin_inv_cancel {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (v : EuclideanSpace ℝ n) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin_one_apply]

private lemma energyNorm_sub_pos {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {x y : EuclideanSpace ℝ n} (hne : y ≠ x) : 0 < A.energyNorm (x - y) :=
  lt_of_le_of_ne (A.energyNorm_nonneg _)
    (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp (sub_ne_zero.mpr hne.symm)))

private lemma norm_le_sqrt_l2_opNorm_inv_mul_energyNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ n) :
    ‖v‖ ≤ Real.sqrt ‖A⁻¹‖ * A.energyNorm v := by
  have hv_one : (1 : Matrix n n ℝ).energyNorm ((1 : Matrix n n ℝ).toEuclideanLin v) = ‖v‖ := by
    simp only [energyNorm_def, toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id, id_eq, RCLike.re_to_real, Real.sqrt_sq (norm_nonneg v)]
  have hop_one :
      twoMetricEnergyOpNorm A (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) = Real.sqrt ‖A⁻¹‖ := by
    simp [twoMetricEnergyOpNorm_def, hA.l2_opNorm_inv_cfcSqrt_eq_sqrt]
  simpa only [hv_one, hop_one] using hA.energyNorm_mulVec_le_twoMetricEnergyOpNorm
    (PosDef.one : (1 : Matrix n n ℝ).PosDef) (1 : Matrix n n ℝ) v

private lemma energyNorm_sum_le {ι n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (s : Finset ι) (f : ι → EuclideanSpace ℝ n) :
    A.energyNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, A.energyNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (energyNorm_add_le hA _ _).trans (add_le_add le_rfl ih)

private lemma sum_range_pow_rev_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - 1 - k) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction n with
  | zero => simp [h1r.le]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hsum_eq : ∑ k ∈ Finset.range m, r ^ (m - k) =
        r * ∑ k ∈ Finset.range m, r ^ (m - 1 - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']
    rw [hsum_eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl).trans_eq
      (by field_simp [h1r.ne']; ring)

private lemma rate_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A₀ : Matrix m m ℝ} {A E : Matrix n n ℝ} {S : Matrix n m ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ twoMetricEnergyOpNorm A A E + twoMetricEnergyOpNorm A₀ A S * γ :=
  add_nonneg (twoMetricEnergyOpNorm_nonneg A A E)
    (mul_nonneg (twoMetricEnergyOpNorm_nonneg A₀ A S) hγ)

end Helpers

/-! ### 2. Relative Coarsest-Level Accuracy and Uniform Convergence -/

section RelativeSingleStep

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
  (M N : ∀ k, Matrix (I k) (I k) ℝ) (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))

/-- Single-step multiplicative `A J`-energy discrepancy bound between the exact and inexact
V-cycle updates under relative coarsest-level error bound `γ`. -/
theorem energyNorm_exVCycleStep_sub_vCycleStep_le_of_rel {J : ℕ} (hA0 : (A 0).PosDef)
    (hAJ : (A J).PosDef) {b x x_prev : EuclideanSpace ℝ (I J)} {γ : ℝ}
    (hrel : (A 0).energyNorm (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
      sc (vCycleCoarseRhs A P M J b x_prev)) ≤ γ * (A J).energyNorm (x - x_prev)) :
    (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) ≤
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ *
        (A J).energyNorm (x - x_prev) :=
  (energyNorm_exVCycleStep_sub_inVCycleStep_le A P M N sc hA0 hAJ b x_prev).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrel (twoMetricEnergyOpNorm_nonneg _ _ _)

/-- Single-step relative discrepancy ratio bound between the exact and inexact V-cycle updates
for any non-equilibrium previous approximation `x_prev ≠ x`. -/
theorem energyNorm_exVCycleStep_sub_vCycleStep_div_le_of_rel {J : ℕ} (hA0 : (A 0).PosDef)
    (hAJ : (A J).PosDef) {b x x_prev : EuclideanSpace ℝ (I J)} {γ : ℝ} (hx_ne : x_prev ≠ x)
    (hrel : (A 0).energyNorm (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
      sc (vCycleCoarseRhs A P M J b x_prev)) ≤ γ * (A J).energyNorm (x - x_prev)) :
    (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) /
        (A J).energyNorm (x - x_prev) ≤
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ :=
  (div_le_iff₀ (energyNorm_sub_pos hAJ hx_ne)).mpr
    (energyNorm_exVCycleStep_sub_vCycleStep_le_of_rel A P M N sc hA0 hAJ hrel)

end RelativeSingleStep

section RelativeHierarchy

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] {J : ℕ}
  {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}

/-- Single-step `A J`-energy error contraction bound for the inexact V-cycle method under
relative coarsest-level accuracy. -/
theorem energyNorm_sub_vCycleStep_le_of_rel (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ) (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b) {γ : ℝ}
    (hrel : (A 0).energyNorm (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
      sc (vCycleCoarseRhs A P M J b x_prev)) ≤ γ * (A J).energyNorm (x - x_prev)) :
    (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev) ≤
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ) *
        (A J).energyNorm (x - x_prev) := by
  rw [add_mul]
  exact (energyNorm_sub_inVCycleStep_le A P M N sc hH.isUnit_level hH.posDef_finest hx
    x_prev).trans (add_le_add le_rfl (energyNorm_exVCycleStep_sub_vCycleStep_le_of_rel A P M N sc
      (hH.posDef_level 0 (Nat.zero_le J)) hH.posDef_finest hrel))

/-- Multi-step geometric `A J`-energy error bound for `inVCycleIterate` when every coarsest-level
solve satisfies the relative accuracy bound with factor `γ ≥ 0`. -/
theorem energyNorm_sub_inVCycleIterate_le_of_rel (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {b x x₀ : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b) {γ : ℝ} (hγ : 0 ≤ γ)
    (hrel : ∀ k : ℕ, (A 0).energyNorm (exactSolveCoarse (A 0)
        (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤
      γ * (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ k)) (n : ℕ) :
    (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ) ^ n *
        (A J).energyNorm (x - x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [inVCycleIterate_succ]
    refine (energyNorm_sub_vCycleStep_le_of_rel hH M N (scSeq (k + 1)) hx (hrel k)).trans ?_
    rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih (rate_nonneg hγ)

/-- Convergence to zero of `(A J).energyNorm (x - inVCycleIterate ... n)` under relative
coarsest-level accuracy with `‖E_J‖_{A_J} + ‖S_J‖_{A_0, A_J} * γ < 1`. -/
theorem tendsto_energyNorm_sub_inVCycleIterate_of_rel (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {b x x₀ : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcontr : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ < 1)
    (hrel : ∀ k : ℕ, (A 0).energyNorm (exactSolveCoarse (A 0)
        (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤
      γ * (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ k)) :
    Filter.Tendsto (fun n ↦ (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ (A J).energyNorm_nonneg _)
    (energyNorm_sub_inVCycleIterate_le_of_rel hH M N scSeq hx hγ hrel) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg hγ) hcontr).mul_const
      ((A J).energyNorm (x - x₀))

/-- Convergence of `inVCycleIterate` to the exact finest-level solution `x` in
`EuclideanSpace ℝ (I J)` when `‖E_J‖_{A_J} + ‖S_J‖_{A_0, A_J} * γ < 1`. -/
theorem tendsto_inVCycleIterate_of_rel (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {b x x₀ : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcontr : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ < 1)
    (hrel : ∀ k : ℕ, (A 0).energyNorm (exactSolveCoarse (A 0)
        (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤
      γ * (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ k)) :
    Filter.Tendsto (inVCycleIterate A P M N scSeq J b x₀) Filter.atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_energyNorm_sub_inVCycleIterate_of_rel hH M N scSeq
      hx hγ hcontr hrel).const_mul (Real.sqrt ‖(A J)⁻¹‖))
  rw [norm_sub_rev]; exact norm_le_sqrt_l2_opNorm_inv_mul_energyNorm hH.posDef_finest _

/-- Relative coarsest-level accuracy convergence theorem for the inexact V-cycle method on a
Galerkin hierarchy with admissible post-smoothers and `‖E_J‖_{A_J} < 1`: proves
`‖S_J‖_{A_0, A_J} ≤ 1`, the guarded single-step relative discrepancy ratio bound, the single-step
contraction estimate, existence of `γ' > 0` with `‖E_J‖_{A_J} + ‖S_J‖_{A_0, A_J} * γ' < 1`, and
iterate convergence to `x` whenever `‖E_J‖_{A_J} + ‖S_J‖_{A_0, A_J} * γ < 1`. -/
theorem thm_oneVCycle (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    (hE : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1)
    (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    {b x x_prev : EuclideanSpace ℝ (I J)} (hx : (A J).toEuclideanLin x = b) {γ : ℝ} (hγ : 0 ≤ γ)
    (hrel : (A 0).energyNorm (exactSolveCoarse (A 0) (vCycleCoarseRhs A P M J b x_prev) -
      sc (vCycleCoarseRhs A P M J b x_prev)) ≤ γ * (A J).energyNorm (x - x_prev)) :
    twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) ≤ 1 ∧
    (x_prev ≠ x →
      (A J).energyNorm (exVCycleStep A P M N J b x_prev - vCycleStep A P M N sc J b x_prev) /
          (A J).energyNorm (x - x_prev) ≤
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ) ∧
    (A J).energyNorm (x - vCycleStep A P M N sc J b x_prev) ≤
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ) *
        (A J).energyNorm (x - x_prev) ∧
    (∃ γ' > 0, twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
      twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ' < 1) ∧
    (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) +
        twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) * γ < 1 →
      ∀ scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0),
        (∀ k : ℕ, (A 0).energyNorm (exactSolveCoarse (A 0)
            (inVCycleCoarseRhs A P M N scSeq J b x_prev k) -
          scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x_prev k)) ≤
          γ * (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x_prev k)) →
        Filter.Tendsto (inVCycleIterate A P M N scSeq J b x_prev) Filter.atTop (nhds x)) := by
  have hS_le := energyOpNorm_coarseErrorPropMatrix_le_one hH hN
  refine ⟨hS_le, fun hne ↦ energyNorm_exVCycleStep_sub_vCycleStep_div_le_of_rel A P M N sc
      (hH.posDef_level 0 (Nat.zero_le J)) hH.posDef_finest hne hrel,
    energyNorm_sub_vCycleStep_le_of_rel hH M N sc hx hrel, ?_,
    fun hcontr scSeq hseq ↦ tendsto_inVCycleIterate_of_rel hH M N scSeq hx hγ hcontr hseq⟩
  refine ⟨(1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) / 2,
    by linarith, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hS_le
    (show 0 ≤ (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) / 2 by
      linarith)
  linarith

end RelativeHierarchy

section UniformConvergence

variable {α : Type*} {I : α → ℕ → Type*} [∀ p k, Fintype (I p k)] [∀ p k, DecidableEq (I p k)]
  (J : α → ℕ) (A : ∀ p k, Matrix (I p k) (I p k) ℝ)
  (P : ∀ p k, Matrix (I p (k + 1)) (I p k) ℝ) (M N : ∀ p k, Matrix (I p k) (I p k) ℝ)

/-- Strict uniform contraction-rate bound `‖E_{J_p}‖ + ‖S_{J_p}‖ * γ < ρ_ex + γ` across any
family `α` of multilevel (`1 ≤ J p`) Galerkin hierarchies with contractive post-smoothers and
`0 < γ`. -/
theorem uniform_inVCycle_rate_lt (hJ : ∀ p, 1 ≤ J p)
    (hH : ∀ p, IsGalerkinHierarchy (J p) (A p) (P p))
    (hN : ∀ p, ∀ k < J p, IsContractiveSmoother (A p (k + 1)) (N p (k + 1))) {ρ_ex γ : ℝ}
    (hE : ∀ p, twoMetricEnergyOpNorm (A p (J p)) (A p (J p))
      (exVCycleErrorMatrix (A p) (P p) (M p) (N p) (J p)) ≤ ρ_ex) (hγ : 0 < γ) (p : α) :
    twoMetricEnergyOpNorm (A p (J p)) (A p (J p))
        (exVCycleErrorMatrix (A p) (P p) (M p) (N p) (J p)) +
      twoMetricEnergyOpNorm (A p 0) (A p (J p))
        (coarseErrorPropMatrix (A p) (P p) (N p) (J p)) * γ <
      ρ_ex + γ :=
  add_lt_add_of_le_of_lt (hE p) (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right
      (energyOpNorm_coarseErrorPropMatrix_lt_one (hJ p) (hH p) (hN p)) hγ)

/-- Uniform convergence of the inexact V-cycle method across a parameter family `α` of Galerkin
hierarchies (varying in depth `J p` and coarsest/finest problem sizes) with admissible
post-smoothers, uniform exact rate `ρ_ex`, and parameter-independent `0 ≤ γ` with
`ρ_ex + γ < 1`. -/
theorem uniform_inVCycle_convergence
    (scSeq : ∀ p, ℕ → EuclideanSpace ℝ (I p 0) → EuclideanSpace ℝ (I p 0))
    (hH : ∀ p, IsGalerkinHierarchy (J p) (A p) (P p))
    (hN : ∀ p, ∀ k < J p, IsAdmissibleSmoother (A p (k + 1)) (N p (k + 1)))
    {b x x₀ : ∀ p, EuclideanSpace ℝ (I p (J p))}
    (hx : ∀ p, (A p (J p)).toEuclideanLin (x p) = b p) {ρ_ex γ : ℝ}
    (hE : ∀ p, twoMetricEnergyOpNorm (A p (J p)) (A p (J p))
      (exVCycleErrorMatrix (A p) (P p) (M p) (N p) (J p)) ≤ ρ_ex)
    (hγ : 0 ≤ γ) (hργ : ρ_ex + γ < 1)
    (hrel : ∀ p k, (A p 0).energyNorm (exactSolveCoarse (A p 0)
        (inVCycleCoarseRhs (A p) (P p) (M p) (N p) (scSeq p) (J p) (b p) (x₀ p) k) -
      scSeq p (k + 1)
        (inVCycleCoarseRhs (A p) (P p) (M p) (N p) (scSeq p) (J p) (b p) (x₀ p) k)) ≤
      γ * (A p (J p)).energyNorm
        (x p - inVCycleIterate (A p) (P p) (M p) (N p) (scSeq p) (J p) (b p) (x₀ p) k)) (p : α) :
    twoMetricEnergyOpNorm (A p (J p)) (A p (J p))
        (exVCycleErrorMatrix (A p) (P p) (M p) (N p) (J p)) +
      twoMetricEnergyOpNorm (A p 0) (A p (J p))
        (coarseErrorPropMatrix (A p) (P p) (N p) (J p)) * γ ≤
      ρ_ex + γ ∧
    twoMetricEnergyOpNorm (A p (J p)) (A p (J p))
        (exVCycleErrorMatrix (A p) (P p) (M p) (N p) (J p)) +
      twoMetricEnergyOpNorm (A p 0) (A p (J p))
        (coarseErrorPropMatrix (A p) (P p) (N p) (J p)) * γ < 1 ∧
    (∀ n : ℕ, (A p (J p)).energyNorm
      (x p - inVCycleIterate (A p) (P p) (M p) (N p) (scSeq p) (J p) (b p) (x₀ p) n) ≤
      (ρ_ex + γ) ^ n * (A p (J p)).energyNorm (x p - x₀ p)) ∧
    Filter.Tendsto (inVCycleIterate (A p) (P p) (M p) (N p) (scSeq p) (J p) (b p) (x₀ p))
      Filter.atTop (nhds (x p)) := by
  have hS := energyOpNorm_coarseErrorPropMatrix_le_one (hH p) (hN p)
  have hle : twoMetricEnergyOpNorm (A p (J p)) (A p (J p))
        (exVCycleErrorMatrix (A p) (P p) (M p) (N p) (J p)) +
      twoMetricEnergyOpNorm (A p 0) (A p (J p))
        (coarseErrorPropMatrix (A p) (P p) (N p) (J p)) * γ ≤ ρ_ex + γ := by
    refine add_le_add (hE p) ?_; simpa only [one_mul] using mul_le_mul_of_nonneg_right hS hγ
  have hlt := lt_of_le_of_lt hle hργ
  refine ⟨hle, hlt, fun n ↦ (energyNorm_sub_inVCycleIterate_le_of_rel (hH p) (M p) (N p)
    (scSeq p) (hx p) hγ (hrel p) n).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rate_nonneg hγ) hle n) ((A p (J p)).energyNorm_nonneg _)),
    tendsto_inVCycleIterate_of_rel (hH p) (M p) (N p) (scSeq p) (hx p) hγ hlt (hrel p)⟩

end UniformConvergence

/-! ### 3. Absolute Coarsest-Level Accuracy and Multi-Step Perturbation Sum -/

section PerturbationDefs

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
  (M N : ∀ k, Matrix (I k) (I k) ℝ) (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))

/-- Finest-level perturbation vector `g^{(k+1)} = S_J (v_0^{(k+1)} - v_{0, in}^{(k+1)})` injected
during step `k + 1` of `inVCycleIterate` by the coarsest-level solver error. -/
noncomputable def inVCycleStepPerturbation (J : ℕ) (b x₀ : EuclideanSpace ℝ (I J)) (k : ℕ) :
    EuclideanSpace ℝ (I J) :=
  (coarseErrorPropMatrix A P N J).toEuclideanLin
    (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k))

/-- Definitional expansion of `inVCycleStepPerturbation`. -/
theorem inVCycleStepPerturbation_def (J : ℕ) (b x₀ : EuclideanSpace ℝ (I J)) (k : ℕ) :
    inVCycleStepPerturbation A P M N scSeq J b x₀ k =
      (coarseErrorPropMatrix A P N J).toEuclideanLin
        (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
          scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) := rfl

end PerturbationDefs

section AbsoluteAccuracy

variable {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] {J : ℕ}
  {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}

/-- Single-step perturbed error recurrence for `inVCycleIterate`:
`x - x^{(k+1)}_{in} = E_J (x - x^{(k)}_{in}) + g^{(k+1)}`. -/
theorem sub_inVCycleIterate_succ (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {b x : EuclideanSpace ℝ (I J)}
    (hx : (A J).toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ (I J)) (k : ℕ) :
    x - inVCycleIterate A P M N scSeq J b x₀ (k + 1) =
      (exVCycleErrorMatrix A P M N J).toEuclideanLin
        (x - inVCycleIterate A P M N scSeq J b x₀ k) +
      inVCycleStepPerturbation A P M N scSeq J b x₀ k := by
  rw [inVCycleIterate_succ, sub_inVCycleStep_eq A P M N (scSeq (k + 1)) hH.isUnit_level hx,
    exVCycleStep_sub_vCycleStep, ← inVCycleCoarseRhs_def, ← inVCycleStepPerturbation_def]

/-- Unrolled `n`-step error formula for `inVCycleIterate`:
`x - x^{(n)}_{in} = E_J^n (x - x_0) + ∑_{k < n} E_J^{n - 1 - k} g^{(k+1)}`. -/
theorem sub_inVCycleIterate_eq_add_sum (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {b x : EuclideanSpace ℝ (I J)}
    (hx : (A J).toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ (I J)) (n : ℕ) :
    x - inVCycleIterate A P M N scSeq J b x₀ n =
      (exVCycleErrorMatrix A P M N J ^ n).toEuclideanLin (x - x₀) +
        ∑ k ∈ Finset.range n, (exVCycleErrorMatrix A P M N J ^ (n - 1 - k)).toEuclideanLin
          (inVCycleStepPerturbation A P M N scSeq J b x₀ k) := by
  set E := exVCycleErrorMatrix A P M N J; set g := inVCycleStepPerturbation A P M N scSeq J b x₀
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sub_inVCycleIterate_succ hH M N scSeq hx x₀ m, ih, map_add, ← toEuclideanLin_mul_apply,
      ← pow_succ', map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      toEuclideanLin_one_apply]
    have hsum_congr : ∑ k ∈ Finset.range m,
        E.toEuclideanLin ((E ^ (m - 1 - k)).toEuclideanLin (g k)) =
        ∑ k ∈ Finset.range m, (E ^ (m - k)).toEuclideanLin (g k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [← toEuclideanLin_mul_apply, ← pow_succ', show m - k = (m - 1 - k) + 1 by omega]
    rw [hsum_congr, add_assoc]

/-- Exact multi-step difference formula between the exact and inexact V-cycle iterates after `n`
iterations starting from the same `x₀`:
`x^{(n)}_{ex} - x^{(n)}_{in} = ∑_{k < n} E_J^{n - 1 - k} g^{(k+1)}`. -/
theorem exVCycleIterate_sub_inVCycleIterate_eq_sum (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x₀ : EuclideanSpace ℝ (I J)) (n : ℕ) :
    exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n =
      ∑ k ∈ Finset.range n, (exVCycleErrorMatrix A P M N J ^ (n - 1 - k)).toEuclideanLin
        (inVCycleStepPerturbation A P M N scSeq J b x₀ k) := by
  let x : EuclideanSpace ℝ (I J) := (A J)⁻¹.toEuclideanLin b
  have hx : (A J).toEuclideanLin x = b := toEuclideanLin_inv_cancel (hH.isUnit_level J le_rfl) b
  rw [show exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n =
      (x - inVCycleIterate A P M N scSeq J b x₀ n) -
        (x - exVCycleIterate A P M N J b x₀ n) by abel,
    sub_inVCycleIterate_eq_add_sum hH M N scSeq hx x₀ n,
    exVCycleIterate_error_eq A P M N hH.isUnit_level hx x₀ n, add_sub_cancel_left]

/-- `A J`-energy norm bound on the `n`-step iterate difference `x^{(n)}_{ex} - x^{(n)}_{in}` in
terms of the step perturbation norms `‖g^{(k+1)}‖_{A_J}`. -/
theorem energyNorm_exVCycleIterate_sub_inVCycleIterate_le_sum_perturbation
    (hH : IsGalerkinHierarchy J A P) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x₀ : EuclideanSpace ℝ (I J)) (n : ℕ) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      ∑ k ∈ Finset.range n, twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ^
        (n - 1 - k) * (A J).energyNorm (inVCycleStepPerturbation A P M N scSeq J b x₀ k) := by
  have hAJ := hH.posDef_finest
  rw [exVCycleIterate_sub_inVCycleIterate_eq_sum hH M N scSeq b x₀ n]
  refine (energyNorm_sum_le hAJ _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
  exact (hAJ.energyNorm_mulVec_le_twoMetricEnergyOpNorm hAJ _ _).trans
    (mul_le_mul_of_nonneg_right (hAJ.twoMetricEnergyOpNorm_pow_le _ _) ((A J).energyNorm_nonneg _))

/-- A posteriori `A J`-energy norm bound on `x^{(n)}_{ex} - x^{(n)}_{in}` in terms of the
individual coarsest-level solver errors `‖v_0^{(k+1)} - v_{0, in}^{(k+1)}‖_{A_0}`. -/
theorem energyNorm_exVCycleIterate_sub_inVCycleIterate_le_sum_coarse
    (hH : IsGalerkinHierarchy J A P) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x₀ : EuclideanSpace ℝ (I J)) (n : ℕ) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      ∑ k ∈ Finset.range n, twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ^
        (n - 1 - k) * (twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) *
          (A 0).energyNorm (exactSolveCoarse (A 0) (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
            scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k))) := by
  refine (energyNorm_exVCycleIterate_sub_inVCycleIterate_le_sum_perturbation
    hH M N scSeq b x₀ n).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (twoMetricEnergyOpNorm_nonneg _ _ _) _)
  rw [inVCycleStepPerturbation_def]
  exact (hH.posDef_level 0 (Nat.zero_le J)).energyNorm_mulVec_le_twoMetricEnergyOpNorm
    hH.posDef_finest _ _

/-- Geometric-series bound on `‖x^{(n)}_{ex} - x^{(n)}_{in}‖_{A_J}` under uniform absolute
coarsest-level accuracy `≤ ε` (`0 ≤ ε`) and `‖E_J‖_{A_J} < 1`. -/
theorem energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_abs
    (hH : IsGalerkinHierarchy J A P) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (hE : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x₀ : EuclideanSpace ℝ (I J)) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (habs : ∀ k < n, (A 0).energyNorm (exactSolveCoarse (A 0)
        (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε) :
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      ε * twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) /
        (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) := by
  set r := twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)
  set s := twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J)
  have hr0 : 0 ≤ r := twoMetricEnergyOpNorm_nonneg _ _ _
  have hs0 : 0 ≤ s := twoMetricEnergyOpNorm_nonneg _ _ _
  calc (A J).energyNorm
        (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n)
      ≤ ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * (s * ε) :=
        (energyNorm_exVCycleIterate_sub_inVCycleIterate_le_sum_coarse hH M N scSeq b x₀ n).trans
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (habs k (Finset.mem_range.mp hk)) hs0) (pow_nonneg hr0 _))
    _ = (ε * s) * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) := by rw [← Finset.sum_mul]; ring
    _ ≤ (ε * s) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (sum_range_pow_rev_le hr0 hE n) (mul_nonneg hε hs0)
    _ = ε * s / (1 - r) := mul_one_div (ε * s) (1 - r)

/-- Triangle-inequality upper bound on `‖x - x^{(n)}_{in}‖_{A_J}` in terms of
`‖x - x^{(n)}_{ex}‖_{A_J}` under uniform absolute coarsest-level accuracy `≤ ε`. -/
theorem energyNorm_sub_inVCycleIterate_le_add_of_abs (hH : IsGalerkinHierarchy J A P)
    (M N : ∀ k, Matrix (I k) (I k) ℝ)
    (hE : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
    (b x x₀ : EuclideanSpace ℝ (I J)) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (habs : ∀ k < n, (A 0).energyNorm (exactSolveCoarse (A 0)
        (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε) :
    (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      (A J).energyNorm (x - exVCycleIterate A P M N J b x₀ n) +
        ε * twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) /
          (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) := by
  rw [show x - inVCycleIterate A P M N scSeq J b x₀ n = (x - exVCycleIterate A P M N J b x₀ n) +
    (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n) by abel]
  exact (energyNorm_add_le hH.posDef_finest _ _).trans (add_le_add le_rfl
    (energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_abs hH M N hE scSeq b x₀ hε habs))

/-- Absolute coarsest-level accuracy convergence theorem for `n` iterations of the inexact V-cycle
method on a Galerkin hierarchy with admissible post-smoothers and `‖E_J‖_{A_J} < 1`: establishes
`‖S_J‖_{A_0, A_J} ≤ 1`, the iterate-difference bound `≤ ε * ‖S_J‖ / (1 - ‖E_J‖)`, and both the
exact-iterate comparison bound and geometric error decay bound for `‖x - x^{(n)}_{in}‖_{A_J}`. -/
theorem thm_absolute_approach (hH : IsGalerkinHierarchy J A P) (M : ∀ k, Matrix (I k) (I k) ℝ)
    {N : ∀ k, Matrix (I k) (I k) ℝ} (hN : ∀ k < J, IsAdmissibleSmoother (A (k + 1)) (N (k + 1)))
    (hE : twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) < 1)
    (scSeq : ℕ → EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0)) {b x : EuclideanSpace ℝ (I J)}
    (hx : (A J).toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ (I J)) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (habs : ∀ k < n, (A 0).energyNorm (exactSolveCoarse (A 0)
        (inVCycleCoarseRhs A P M N scSeq J b x₀ k) -
      scSeq (k + 1) (inVCycleCoarseRhs A P M N scSeq J b x₀ k)) ≤ ε) :
    twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) ≤ 1 ∧
    (A J).energyNorm (exVCycleIterate A P M N J b x₀ n - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      ε * twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) /
        (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) ∧
    (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      (A J).energyNorm (x - exVCycleIterate A P M N J b x₀ n) +
        ε * twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) /
          (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) ∧
    (A J).energyNorm (x - inVCycleIterate A P M N scSeq J b x₀ n) ≤
      twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J) ^ n *
          (A J).energyNorm (x - x₀) +
        ε * twoMetricEnergyOpNorm (A 0) (A J) (coarseErrorPropMatrix A P N J) /
          (1 - twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) := by
  have hadd := energyNorm_sub_inVCycleIterate_le_add_of_abs hH M N hE scSeq b x x₀ hε habs
  have hex := energyNorm_sub_exVCycleIterate_le A P M N hH.isUnit_level hH.posDef_finest hx x₀ n
  exact ⟨energyOpNorm_coarseErrorPropMatrix_le_one hH hN,
    energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_abs hH M N hE scSeq b x₀ hε habs, hadd,
    hadd.trans (add_le_add hex le_rfl)⟩

end AbsoluteAccuracy

/-! ### 4. Concrete Two-Level SPD Poisson Non-Vacuity Witness -/

section Witness

private abbrev convIdx : ℕ → Type | 0 => Fin 1 | _ + 1 => Fin 2
private instance convIdxFintype : ∀ k, Fintype (convIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 1)) | _ + 1 => inferInstanceAs (Fintype (Fin 2))
private instance convIdxDecEq : ∀ k, DecidableEq (convIdx k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1)) | _ + 1 => inferInstanceAs (DecidableEq (Fin 2))
private def convP : ∀ k, Matrix (convIdx (k + 1)) (convIdx k) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1 | _ + 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
private def convA1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
private noncomputable def convA : ∀ k, Matrix (convIdx k) (convIdx k) ℝ
  | 0 => Matrix.amgCoarseMatrix (convP 0)ᵀ convA1 (convP 0) | _ + 1 => convA1
private noncomputable def convS : ∀ k, Matrix (convIdx k) (convIdx k) ℝ
  | 0 => 1 | _ + 1 => (1 / 3 : ℝ) • 1
private def convVec1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1

private lemma convA1_quad (u : Fin 2 → ℝ) :
    (convA1 *ᵥ u) ⬝ᵥ u = (1 / 2 : ℝ) * (u 0 + u 1) ^ 2 + (3 / 2 : ℝ) * (u 0 - u 1) ^ 2 := by
  simp only [convA1, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
    (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]; ring

private lemma conv_jacobi_mulVec (u : Fin 2 → ℝ) :
    ((1 - ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * convA1) *ᵥ u) =
      fun _ ↦ (u 0 + u 1) / 3 := by
  ext i; fin_cases i <;> simp [convA1, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma convA1_posDef : convA1.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [convA1]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [star_trivial, dotProduct_comm, convA1_quad]
  rcases hne with h0 | h1 <;>
    nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

private lemma convA0_eq : convA 0 = Matrix.of fun _ _ : Fin 1 ↦ 2 := by
  ext i j; fin_cases i; fin_cases j
  simp [convA, amgCoarseMatrix_def, convP, convA1, Matrix.mul_apply, Function.swap,
    Fin.sum_univ_two]; norm_num

private lemma convA0_inv : (convA 0)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) :=
  Matrix.inv_eq_right_inv
    (by rw [convA0_eq]; ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply]; norm_num)

private lemma conv_exactSolveCoarse_rhs (v : EuclideanSpace ℝ (Fin 2)) :
    exactSolveCoarse (convA 0) (vCycleCoarseRhs convA convP convS 1 convVec1 v) 0 =
      ((1 - v 0) + (1 - v 1)) / 3 := by
  rw [exactSolveCoarse_apply, vCycleCoarseRhs_succ, vCycleCoarseRhs_zero, convA0_inv]
  let J1 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • 1
  change ((Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) *ᵥ ((convP 0)ᵀ *ᵥ
    ((fun _ : Fin 2 ↦ (1 : ℝ)) - convA1 *ᵥ
      (v.ofLp + J1 *ᵥ ((fun _ : Fin 2 ↦ (1 : ℝ)) - convA1 *ᵥ v.ofLp))))) 0 = _
  simp only [J1, convP, convA1, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
    (by decide : (1 : Fin 2) ≠ 0)]; ring

private lemma conv_coarse_rel_bound (v : EuclideanSpace ℝ (Fin 2)) :
    let sc := fun f₀ : EuclideanSpace ℝ (Fin 1) ↦ (9 / 10 : ℝ) • exactSolveCoarse (convA 0) f₀
    (convA 0).energyNorm (exactSolveCoarse (convA 0)
        (vCycleCoarseRhs convA convP convS 1 convVec1 v) -
      sc (vCycleCoarseRhs convA convP convS 1 convVec1 v)) ≤
      (1 / 15 : ℝ) * (convA 1).energyNorm (convVec1 - v) := by
  intro sc; set w := exactSolveCoarse (convA 0) (vCycleCoarseRhs convA convP convS 1 convVec1 v)
  let dw := w - (9 / 10 : ℝ) • w
  have hw : w 0 = ((1 - v 0) + (1 - v 1)) / 3 := conv_exactSolveCoarse_rhs v
  rw [energyNorm_def, energyNorm_def]
  have hlhs : RCLike.re ⟪dw, (convA 0).toEuclideanLin dw⟫_ℝ =
      (1 / 450 : ℝ) * ((1 - v 0) + (1 - v 1)) ^ 2 := by
    rw [convA0_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
    change (((Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) *ᵥ dw.ofLp) ⬝ᵥ dw.ofLp) = _
    simp only [dw, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change 2 * (w 0 - 9 / 10 * w 0) * (w 0 - 9 / 10 * w 0) = _; rw [hw]; ring
  have hrhs : RCLike.re ⟪convVec1 - v, (convA 1).toEuclideanLin (convVec1 - v)⟫_ℝ =
      (1 / 2 : ℝ) * ((1 - v 0) + (1 - v 1)) ^ 2 + (3 / 2 : ℝ) * ((1 - v 0) - (1 - v 1)) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
    exact convA1_quad (convVec1 - v).ofLp
  rw [hlhs, hrhs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 15),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt
    (by nlinarith [sq_nonneg ((1 - v 0) - (1 - v 1)), sq_nonneg ((1 - v 0) + (1 - v 1))])

/-- Concrete non-diagonal two-level SPD Poisson hierarchy (`I 0 = Fin 1`, `I 1 = Fin 2`,
`A₁ = [[2, -1], [-1, 2]]`, constant prolongation `P₀ = [1, 1]ᵀ`, damped Jacobi smoothers
`M₁ = N₁ = (1 / 3) • I`, nonzero right-hand side `b`, `x₀ = 0 ≠ x`, and genuinely inexact coarse
solver `sc f₀ = (9 / 10) • exactSolveCoarse (A 0) f₀` with `exVCycleStep ≠ vCycleStep`)
simultaneously inhabiting all hypotheses of `thm_oneVCycle` and `thm_absolute_approach`. -/
theorem exists_vCycle_relative_and_absolute_convergence_fin_two :
    ∃ (I : ℕ → Type) (_ : ∀ k, Fintype (I k)) (_ : ∀ k, DecidableEq (I k))
      (A : ∀ k, Matrix (I k) (I k) ℝ) (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ)
      (M N : ∀ k, Matrix (I k) (I k) ℝ) (sc : EuclideanSpace ℝ (I 0) → EuclideanSpace ℝ (I 0))
      (b x x₀ : EuclideanSpace ℝ (I 1)) (γ ε : ℝ),
      A 1 ≠ Matrix.diagonal (A 1).diag ∧ IsGalerkinHierarchy 1 A P ∧
      (∀ k < 1, IsAdmissibleSmoother (A (k + 1)) (N (k + 1))) ∧
      twoMetricEnergyOpNorm (A 1) (A 1) (exVCycleErrorMatrix A P M N 1) < 1 ∧
      (A 1).toEuclideanLin x = b ∧ b ≠ 0 ∧ x₀ ≠ x ∧
      exVCycleStep A P M N 1 b x₀ ≠ vCycleStep A P M N sc 1 b x₀ ∧ 0 < γ ∧ 0 < ε ∧
      twoMetricEnergyOpNorm (A 1) (A 1) (exVCycleErrorMatrix A P M N 1) +
        twoMetricEnergyOpNorm (A 0) (A 1) (coarseErrorPropMatrix A P N 1) * γ < 1 ∧
      (∀ k : ℕ, (A 0).energyNorm (exactSolveCoarse (A 0)
          (inVCycleCoarseRhs A P M N (fun _ ↦ sc) 1 b x₀ k) -
        sc (inVCycleCoarseRhs A P M N (fun _ ↦ sc) 1 b x₀ k)) ≤
        γ * (A 1).energyNorm (x - inVCycleIterate A P M N (fun _ ↦ sc) 1 b x₀ k)) ∧
      (∀ n : ℕ, ∀ k < n, (A 0).energyNorm (exactSolveCoarse (A 0)
          (inVCycleCoarseRhs A P M N (fun _ ↦ sc) 1 b x₀ k) -
        sc (inVCycleCoarseRhs A P M N (fun _ ↦ sc) 1 b x₀ k)) ≤ ε) ∧
      Filter.Tendsto (inVCycleIterate A P M N (fun _ ↦ sc) 1 b x₀) Filter.atTop (nhds x) := by
  have hH : IsGalerkinHierarchy 1 convA convP :=
    { posDef_finest := convA1_posDef
      injective_prolongation := fun k hk u v huv ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; have huv0 := congr_fun huv (0 : Fin 2)
        change (convP 0 *ᵥ u) (0 : Fin 2) = (convP 0 *ᵥ v) (0 : Fin 2) at huv0
        simp only [convP, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at huv0
        funext j; fin_cases j; exact huv0
      galerkin_eq := fun k hk ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rfl }
  have hS1_adm : ∀ k < 1, IsAdmissibleSmoother (convA (k + 1)) (convS (k + 1)) := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    change IsAdmissibleSmoother convA1 ((1 / 3 : ℝ) • 1)
    refine Or.inl ⟨isUnit_iff_exists_inv.mpr ⟨(3 : ℝ) • 1, ?_⟩, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
    · refine lt_of_le_of_lt ((convA1_posDef.twoMetricEnergyOpNorm_le_iff convA1_posDef _
        (by norm_num)).mpr fun v ↦ ?_) (by norm_num : (2 / 3 : ℝ) < 1)
      rw [energyNorm_def, energyNorm_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
      let Jerr := 1 - ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * convA1
      change (convA1 *ᵥ (Jerr *ᵥ v.ofLp)) ⬝ᵥ (Jerr *ᵥ v.ofLp) ≤
        (2 / 3 : ℝ) ^ 2 * ((convA1 *ᵥ v.ofLp) ⬝ᵥ v.ofLp)
      rw [conv_jacobi_mulVec, convA1_quad, convA1_quad]
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1)]
  let sc := fun f₀ : EuclideanSpace ℝ (Fin 1) ↦ (9 / 10 : ℝ) • exactSolveCoarse (convA 0) f₀
  have hx : (convA 1).toEuclideanLin convVec1 = convVec1 := by
    apply WithLp.ofLp_injective 2; ext i; change (convA1 *ᵥ fun _ ↦ 1) i = 1
    fin_cases i <;> simp [convA1, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hE0 : twoMetricEnergyOpNorm (convA 1) (convA 1)
      (exVCycleErrorMatrix convA convP convS convS 1) = 0 := by
    suffices h : exVCycleErrorMatrix convA convP convS convS 1 = 0 by
      rw [h, twoMetricEnergyOpNorm_zero_right]
    rw [exVCycleErrorMatrix_one, convA0_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [convA, convA1, convP, convS, Matrix.mul_apply, Function.swap,
        Fin.sum_univ_two] <;> norm_num
  have hcontr :
      twoMetricEnergyOpNorm (convA 1) (convA 1) (exVCycleErrorMatrix convA convP convS convS 1) +
      twoMetricEnergyOpNorm (convA 0) (convA 1) (coarseErrorPropMatrix convA convP convS 1) *
        (1 / 15 : ℝ) < 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (energyOpNorm_coarseErrorPropMatrix_le_one hH hS1_adm) (by norm_num : (0 : ℝ) ≤ 1 / 15)
    linarith
  have hrel_seq : ∀ k : ℕ, (convA 0).energyNorm (exactSolveCoarse (convA 0)
        (inVCycleCoarseRhs convA convP convS convS (fun _ ↦ sc) 1 convVec1 0 k) -
      sc (inVCycleCoarseRhs convA convP convS convS (fun _ ↦ sc) 1 convVec1 0 k)) ≤
      (1 / 15 : ℝ) * (convA 1).energyNorm
        (convVec1 - inVCycleIterate convA convP convS convS (fun _ ↦ sc) 1 convVec1 0 k) :=
    fun _ ↦ conv_coarse_rel_bound _
  have hx0_en : (convA 1).energyNorm (convVec1 - 0) ≤ 2 := by
    rw [sub_zero, energyNorm_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
    change (convA1 *ᵥ convVec1.ofLp) ⬝ᵥ convVec1.ofLp ≤ 2 ^ 2
    rw [convA1_quad]; norm_num [convVec1]
  have habs_seq : ∀ n : ℕ, ∀ k < n, (convA 0).energyNorm (exactSolveCoarse (convA 0)
        (inVCycleCoarseRhs convA convP convS convS (fun _ ↦ sc) 1 convVec1 0 k) -
      sc (inVCycleCoarseRhs convA convP convS convS (fun _ ↦ sc) 1 convVec1 0 k)) ≤
      (1 / 5 : ℝ) := fun _ k _ ↦ by
    have hiter := energyNorm_sub_inVCycleIterate_le_of_rel hH convS convS (fun _ ↦ sc) hx
      (by norm_num : (0 : ℝ) ≤ 1 / 15) hrel_seq k
    have hqk_le := pow_le_one₀ (rate_nonneg (by norm_num)) hcontr.le (n := k)
    exact ((hrel_seq k).trans (mul_le_mul_of_nonneg_left
      (hiter.trans (mul_le_mul hqk_le hx0_en ((convA 1).energyNorm_nonneg _) zero_le_one))
      (by norm_num))).trans (by norm_num)
  have hstep_ne : exVCycleStep convA convP convS convS 1 convVec1 0 ≠
      vCycleStep convA convP convS convS sc 1 convVec1 0 := fun heq ↦ by
    have hsub0 : (exVCycleStep convA convP convS convS 1 convVec1 0 -
        vCycleStep convA convP convS convS sc 1 convVec1 0) 0 = 0 := by rw [heq, sub_self]; rfl
    rw [exVCycleStep_sub_vCycleStep, coarseErrorPropMatrix_one] at hsub0
    set w0 := exactSolveCoarse (convA 0) (vCycleCoarseRhs convA convP convS 1 convVec1 0)
    have hw0 : w0 0 = 2 / 3 := by
      rw [show w0 = _ from rfl, conv_exactSolveCoarse_rhs 0]
      norm_num [show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl,
        show (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 from rfl]
    change (((1 - convS 1 * convA 1) * convP 0) *ᵥ (w0 - (9 / 10 : ℝ) • w0).ofLp) 0 = 0 at hsub0
    simp only [convA, convA1, convP, convS, mulVec, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)] at hsub0
    change _ * (w0 0 - 9 / 10 * w0 0) = 0 at hsub0; rw [hw0] at hsub0; norm_num at hsub0
  refine ⟨convIdx, convIdxFintype, convIdxDecEq, convA, convP, convS, convS, sc, convVec1,
    convVec1, 0, 1 / 15, 1 / 5, ?_, hH, hS1_adm, by linarith, hx, ?_, ?_, hstep_ne, by norm_num,
    by norm_num, hcontr, hrel_seq, habs_seq,
    tendsto_inVCycleIterate_of_rel hH convS convS (fun _ ↦ sc) hx (by norm_num) hcontr hrel_seq⟩
  · intro hdiag; have h01 := congr_fun (congr_fun hdiag 0) 1; simp [convA, convA1] at h01
  · intro hb0; have hb00 : convVec1 0 = 0 := by rw [hb0]; rfl
    simp [convVec1] at hb00
  · intro hx0; have hx00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = convVec1 0 := by rw [hx0]
    simp [convVec1] at hx00

end Witness

end Papers.arxiv_2306_06182

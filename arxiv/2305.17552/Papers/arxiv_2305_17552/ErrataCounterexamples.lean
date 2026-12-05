module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Measure
public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.FirstOrder.DelayedGradient.Basic
public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples for Compiled-Source Discrepancies in arXiv:2305.17552v1

Self-contained counterexamples on genuine Euclidean and matrix carriers (`EuclideanSpace ℝ (Fin d)`
and `Matrix`) for six discrepancies in Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic
Model-Free Reinforcement Learning*, arXiv:2305.17552v1):

1. **Comparator-set and condition-number scaling (`thm:main_appendix`)**:
   `erratumPlant`, `erratumCost`, `erratumMstar`, `erratum_main_appendix_unscaled_comparator`, and
   `erratum_main_appendix_condition_number_only` (using `dacComparatorSetScaled`).
2. **Envelope formula and one-sided cost bound (`lem:lem6-cassel`, `eq:state_bound`)**:
   `erratum_state_bound_zero_disturbance` and `erratum_one_sided_cost_bound`.
3. **Sphere vs. ball smoothing gradient estimator (`lem:smooth`, `proofs.tex:109, 218`)**:
   `erratum_sphere_smooth_deriv_ne_estimator`.
4. **Transfer matrix indexing (`proofs.tex:78, 89`) and PD2 discount factor (`pdproof.tex:60-73`)**:
   `erratum_transfer_psi_indexing` (using `paperTransferPsi`) and
   `erratum_pd2_missing_discount_factor`.

## Source correspondence

- `proofs.tex`: `\label{thm:main_appendix}`,
  `\label{lem:smooth}` (lines 78, 89, 109, 120, 218).
- `pdproof.tex`: `\label{lem:pd2}` (lines 60--73).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory Metric PaperLib Set
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Comparator-Set and Condition-Number Scaling in Theorem 2 (`thm:main_appendix`) -/

section Theorem2Scaling

/-- Unit basis vector `e₀` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumUnitVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

/-- Euclidean norm of `erratumUnitVec` is `1`. -/
@[simp] theorem norm_erratumUnitVec : ‖erratumUnitVec‖ = 1 := by simp [erratumUnitVec]

/-- Coordinate evaluation of `erratumUnitVec`. -/
@[simp] theorem erratumUnitVec_apply : erratumUnitVec 0 = 1 := by simp [erratumUnitVec]

private lemma l2_opNorm_one_fin1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp

private lemma l2_opNorm_smul_one_fin1 (a : ℝ) : ‖a • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |a| := by
  rw [show a • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ a) by
    ext i j; fin_cases i; fin_cases j; simp, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

private lemma abs_mat00_le_l2_opNorm (M : Matrix (Fin 1) (Fin 1) ℝ) : |M 0 0| ≤ ‖M‖ := by
  have h1 := Optimization.norm_matMulVecEuc_le M erratumUnitVec
  rw [norm_erratumUnitVec, mul_one] at h1
  have hc : Optimization.matMulVecEuc M erratumUnitVec 0 = M 0 0 := by
    simp [Optimization.matMulVecEuc_apply]
  have h2 : |M 0 0| ≤ ‖Optimization.matMulVecEuc M erratumUnitVec‖ := by
    rw [← hc, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
  exact h2.trans h1

/-- Strongly stable 1D linear plant `x_{t+1} = (1 / 2) x_t + u_t + w_t`. -/
noncomputable def erratumPlant : Optimization.LinearPlant 1 1 where
  A := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  B := (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- `erratumPlant.A` is `(1, 1 / 2)`-strongly stable. -/
theorem isStronglyStable_erratumPlant : Optimization.IsStronglyStable erratumPlant.A 1 (1 / 2) := by
  refine ⟨1, erratumPlant.A, isUnit_one, by simp, ?_, by simp, ?_⟩
  · rw [l2_opNorm_one_fin1]
  · simp only [erratumPlant, l2_opNorm_smul_one_fin1]; norm_num

/-- `‖erratumPlant.B‖ ≤ 1`. -/
theorem norm_erratumPlant_B_le : ‖erratumPlant.B‖ ≤ 1 := by simp [erratumPlant]

private lemma erratumPlant_nextState_apply (x u w : EuclideanSpace ℝ (Fin 1)) :
    Optimization.ldsNextState erratumPlant x u w 0 = (1 / 2 : ℝ) * x 0 + u 0 + w 0 := by
  simp [Optimization.ldsNextState_def, erratumPlant, Optimization.matMulVecEuc_apply]

/-- Constant unit disturbance sequence `w_t = e₀`. -/
noncomputable def erratumDisturbance : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ erratumUnitVec

/-- Pointwise evaluation of `erratumDisturbance`. -/
@[simp] theorem erratumDisturbance_apply (s : ℤ) : erratumDisturbance s = erratumUnitVec := rfl

/-- Constant disturbances satisfy `‖erratumDisturbance s‖ ≤ 1`. -/
theorem norm_erratumDisturbance_le (s : ℤ) : ‖erratumDisturbance s‖ ≤ 1 := by simp

/-- Linear stage cost `c(x, u) = x_0` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratumCost (x _u : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- Definitional evaluation of `erratumCost`. -/
@[simp] theorem erratumCost_apply (x u : EuclideanSpace ℝ (Fin 1)) : erratumCost x u = x 0 := rfl

/-- Joint convexity of `erratumCost` on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
theorem convexOn_erratumCost :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ erratumCost p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b _ _ _ ↦ ?_⟩
  simp only [erratumCost_apply, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linarith

/-- `0`-smoothness (Lipschitz gradient) of `erratumCost`. -/
theorem erratumCost_smooth (p q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ erratumCost z.1 z.2) p -
      fderiv ℝ
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ erratumCost z.1 z.2) q‖ ≤
      (0 : ℝ) * ‖p - q‖ := by
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  change ‖fderiv ℝ L p - fderiv ℝ L q‖ ≤ _
  rw [L.fderiv, L.fderiv, sub_self, norm_zero, zero_mul]

/-- Value and gradient bounds `C = 1`, `G = 1` for `erratumCost`. -/
theorem erratumCost_growth_and_grad_bound {D : ℝ} (_hD : 0 ≤ D)
    {x u : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ ≤ D) (_hu : ‖u‖ ≤ D) :
    erratumCost x u ≤ 1 * max (D ^ 2) 1 ∧
      ‖gradient (fun y ↦ erratumCost y u) x‖ ≤ 1 * max D 1 ∧
      ‖gradient (fun v ↦ erratumCost x v) u‖ ≤ 1 * max D 1 := by
  have hx0 : |x 0| ≤ D := by
    have h := PiLp.norm_apply_le x 0; rw [Real.norm_eq_abs] at h; exact h.trans hx
  have hval : erratumCost x u ≤ 1 * max (D ^ 2) 1 := by
    rw [erratumCost_apply, one_mul]
    by_cases hD1 : D ≤ 1
    · exact (le_abs_self (x 0)).trans (hx0.trans (hD1.trans (le_max_right _ _)))
    · push Not at hD1
      exact (le_abs_self (x 0)).trans (hx0.trans ((by nlinarith : D ≤ D ^ 2).trans
        (le_max_left _ _)))
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp₀ : p₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) erratumUnitVec := by
    ext y; simp [p₀, erratumUnitVec, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  have hgx : gradient (fun y ↦ erratumCost y u) x = erratumUnitVec := by
    have hfd : HasFDerivAt (fun y ↦ erratumCost y u) p₀ x := p₀.hasFDerivAt
    rw [hp₀] at hfd; rw [gradient, hfd.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hgu : gradient (fun v ↦ erratumCost x v) u = 0 := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ x 0) u) = 0
    rw [(hasFDerivAt_const (x 0) u).fderiv, map_zero]
  refine ⟨hval, ?_, ?_⟩
  · rw [hgx, norm_erratumUnitVec, one_mul]; exact le_max_right D 1
  · rw [hgu, norm_zero, one_mul]; exact le_trans zero_le_one (le_max_right D 1)

/-- Benchmark comparator DAC policy `Mstar`: `Mstar 0 = -1` and `Mstar i = 0` for `i ≥ 1`. -/
noncomputable def erratumMstar (h : ℕ) : Fin h → Matrix (Fin 1) (Fin 1) ℝ :=
  fun i ↦ if i.1 = 0 then -1 else 0

/-- `erratumMstar h` belongs to `Optimization.dacComparatorSet h 1 1 1 (1 / 2)`. -/
theorem erratumMstar_mem_dacComparatorSet (h : ℕ) :
    erratumMstar h ∈ Optimization.dacComparatorSet h 1 1 1 (1 / 2 : ℝ) := by
  intro i; dsimp only [erratumMstar]; split_ifs with hi
  · rw [hi, zero_add, pow_one, one_pow, mul_one,
      show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = (-1 : ℝ) • 1 by simp,
      l2_opNorm_smul_one_fin1, abs_neg, abs_one]
    norm_num
  · rw [norm_zero]; positivity

/-- Under `erratumMstar h` (`1 ≤ h`), the DAC control equals `-erratumUnitVec` at every step. -/
theorem dacControl_erratumMstar {h : ℕ} (hh : 1 ≤ h) (t : ℕ) :
    Optimization.dacControl h (erratumMstar h) erratumDisturbance t = -erratumUnitVec := by
  rw [Optimization.dacControl_def]
  let i₀ : Fin h := ⟨0, hh⟩
  have hsingle :
      (∑ i : Fin h,
        Optimization.matMulVecEuc (erratumMstar h i)
          (erratumDisturbance ((t : ℤ) - (i.1 + 1 : ℕ)))) =
        Optimization.matMulVecEuc (erratumMstar h i₀)
          (erratumDisturbance ((t : ℤ) - (i₀.1 + 1 : ℕ))) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim)
    have hne : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp [erratumMstar, hne]
  rw [hsingle]
  have hM0 : erratumMstar h i₀ = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [erratumMstar, i₀]
  ext j; fin_cases j; simp [hM0, Optimization.matMulVecEuc_apply]

/-- From `x₀ = 0` (and hence also from `x₁ = 0`), `erratumMstar h` keeps the state at `0` for all
`t : ℕ` and incurs `0` cumulative cost. -/
theorem erratumMstar_zero_traj_and_cost {h : ℕ} (hh : 1 ≤ h) (T_horizon : ℕ) :
    let uStar := Optimization.dacControl h (erratumMstar h) erratumDisturbance
    let xStar := Optimization.ldsTraj erratumPlant 0 uStar (fun k ↦ erratumDisturbance k)
    (∀ t : ℕ, xStar t = 0) ∧
      ∑ t ∈ Finset.Icc 1 T_horizon, erratumCost (xStar t) (uStar t) = 0 := by
  intro uStar xStar
  have hx : ∀ t : ℕ, xStar t = 0 := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      ext j; fin_cases j; dsimp only [xStar]; rw [Optimization.ldsTraj_succ]
      change Optimization.ldsNextState erratumPlant (xStar t) (uStar t) (erratumDisturbance t) 0 = 0
      rw [erratumPlant_nextState_apply, ih]; simp [uStar, dacControl_erratumMstar hh t]
  refine ⟨hx, Finset.sum_eq_zero fun t _ ↦ ?_⟩
  rw [hx t]; rfl

private lemma inv_smul_one_fin1 {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hmul :
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]
  exact Matrix.inv_eq_right_inv hmul

private lemma rpow_neg_quarter_le_quarter {T_horizon : ℕ} (hT : 256 ≤ T_horizon) :
    (T_horizon : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
  have h256 : (256 : ℝ) ≤ (T_horizon : ℝ) := by exact_mod_cast hT
  have hrpow := Real.rpow_le_rpow_of_nonpos (by norm_num) h256 (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
  have hval : (256 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 4 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact hrpow.trans_eq hval

private lemma abs_noise_mul_le_quarter {T_horizon : ℕ} (hT : 256 ≤ T_horizon)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    |(T_horizon : ℝ) ^ (-(1 / 4 : ℝ)) * v 0| ≤ 1 / 4 := by
  have hv0 : |v 0| ≤ 1 := by
    have h := PiLp.norm_apply_le v 0
    rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hv] at h; exact h
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T_horizon) _)]
  calc (T_horizon : ℝ) ^ (-(1 / 4 : ℝ)) * |v 0|
      ≤ (1 / 4) * 1 := mul_le_mul (rpow_neg_quarter_le_quarter hT) hv0 (abs_nonneg _) (by norm_num)
    _ = 1 / 4 := mul_one _

private lemma sum_Icc_one_ge_of_step_ge {b : ℝ} (hb : 0 ≤ b) {x u w : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hx1 : x 1 = 0)
    (hx_step : ∀ t ≥ 1, x (t + 1) = Optimization.ldsNextState erratumPlant (x t) (u t) (w t))
    (T_horizon : ℕ) (hstep : ∀ t, 1 ≤ t → t ≤ T_horizon → b ≤ u t 0 + w t 0) :
    2 * b * (T_horizon : ℝ) - 4 * b ≤ ∑ t ∈ Finset.Icc 1 T_horizon, erratumCost (x t) (u t) := by
  have hx_ge : ∀ k : ℕ, k + 1 ≤ T_horizon → 2 * b * (1 - (1 / 2 : ℝ) ^ k) ≤ x (k + 1) 0 := by
    intro k hk; induction k with
    | zero => simp [hx1]
    | succ k ih =>
      rw [hx_step (k + 1) (by omega), erratumPlant_nextState_apply]
      have hs := hstep (k + 1) (by omega) (by omega); have ih' := ih (by omega)
      rw [pow_succ']; linarith
  have hsum1 :
      ∑ t ∈ Finset.Icc 1 T_horizon, (2 * b - 2 * b * (1 - (1 / 2 : ℝ)) ^ (t - 1)) ≤
        ∑ t ∈ Finset.Icc 1 T_horizon, erratumCost (x t) (u t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht; obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
    have h1 := hx_ge k ht.2
    rw [erratumCost_apply, show (1 - (1 / 2 : ℝ)) ^ (k + 1 - 1) = (1 / 2 : ℝ) ^ k by norm_num]
    linarith
  have hgeom :
      (∑ t ∈ Finset.Icc 1 T_horizon, (2 * b - 2 * b * (1 - (1 / 2 : ℝ)) ^ (t - 1))) =
        2 * b * (T_horizon : ℝ) -
          2 * b * ∑ k ∈ Finset.range T_horizon, (1 - (1 / 2 : ℝ)) ^ k := by
    rw [show Finset.Icc 1 T_horizon = Finset.Ico 1 (T_horizon + 1) from rfl,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1 _]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have htail : ∑ k ∈ Finset.range T_horizon, (1 - (1 / 2 : ℝ)) ^ k ≤ 2 := by
    have h := Optimization.sum_one_sub_pow_le T_horizon
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    linarith
  have hmul : 2 * b * ∑ k ∈ Finset.range T_horizon, (1 - (1 / 2 : ℝ)) ^ k ≤ 4 * b :=
    (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq (by ring)
  linarith

/-- **Theorem 2 (`thm:main_appendix`) unscaled-comparator counterexample**: for `T = (1 / 4) I_1`
(`‖T‖ * ‖T⁻¹‖ = 1`), any policy sequence `M t ∈ Optimization.dacComparatorSet` acting on
`wHat t = T w_t` with unit-sphere noise `n t ∈ Metric.sphere 0 1` and `δ = T_horizon ^ (-1/4)`
(`T_horizon ≥ 256`) incurs cumulative cost `≥ T_horizon - 2` (linear `Ω(T)` regret). -/
theorem erratum_main_appendix_unscaled_comparator
    (T_horizon : ℕ) (hT : 256 ≤ T_horizon)
    (M : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
    (hM : ∀ t : ℕ, M t ∈ Optimization.dacComparatorSet 1 1 1 1 (1 / 2 : ℝ))
    (n : ℕ → EuclideanSpace ℝ (Fin 1))
    (hn : ∀ t : ℕ, n t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (x : ℕ → EuclideanSpace ℝ (Fin 1)) (hx1 : x 1 = 0)
    (hx_step : ∀ t ≥ 1,
      x (t + 1) =
        Optimization.ldsNextState erratumPlant (x t)
          (Optimization.dacControl 1 (M t)
            (fun s ↦ Optimization.matMulVecEuc ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
              (erratumDisturbance s)) t +
            ((T_horizon : ℝ) ^ (-(1 / 4 : ℝ))) • n t)
          (erratumDisturbance t)) :
    let Tmat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let wHat : ℤ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ Optimization.matMulVecEuc Tmat (erratumDisturbance s)
    let δ : ℝ := (T_horizon : ℝ) ^ (-(1 / 4 : ℝ))
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Optimization.dacControl 1 (M t) wHat t + δ • n t
    ‖Tmat‖ * ‖Tmat⁻¹‖ = 1 ∧
      (T_horizon : ℝ) - 2 ≤ ∑ t ∈ Finset.Icc 1 T_horizon, erratumCost (x t) (u t) := by
  intro Tmat wHat δ u
  have hcond : ‖Tmat‖ * ‖Tmat⁻¹‖ = 1 := by
    rw [show Tmat⁻¹ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      simpa [Tmat] using inv_smul_one_fin1 (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    simp only [Tmat, l2_opNorm_smul_one_fin1]; norm_num
  refine ⟨hcond, ?_⟩
  have hbound := sum_Icc_one_ge_of_step_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) hx1 hx_step T_horizon
    fun t _ _ ↦ ?_
  · linarith
  · have hM0 : |(M t 0) 0 0| ≤ 1 := by
      have hmem := hM t 0; simp only [Fin.val_zero, zero_add, pow_one, one_pow, mul_one] at hmem
      exact (abs_mat00_le_l2_opNorm (M t 0)).trans (by linarith)
    have hdac : |Optimization.dacControl 1 (M t) wHat t 0| ≤ 1 / 4 := by
      have hc : Optimization.dacControl 1 (M t) wHat t 0 = (M t 0) 0 0 * (1 / 4) := by
        simp [Optimization.dacControl_def, wHat, Tmat, Optimization.matMulVecEuc_apply]
      rw [hc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
    have hdac_ge : -(1 / 4 : ℝ) ≤ Optimization.dacControl 1 (M t) wHat t 0 := (abs_le.mp hdac).1
    have hnoise_ge : -(1 / 4 : ℝ) ≤ δ * n t 0 :=
      (abs_le.mp (abs_noise_mul_le_quarter hT (hn t))).1
    simp only [wHat, Tmat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      erratumDisturbance_apply, erratumUnitVec_apply] at hdac_ge ⊢
    linarith

/-- Scaled DAC comparator set `dacComparatorSetScaled h dw du κ α R` scaling the policy matrix
norm envelope by `R` (e.g. `R = ‖T⁻¹‖`). -/
def dacComparatorSetScaled (h dw du : ℕ) (κ α R : ℝ) :
    Set (Fin h → Matrix (Fin du) (Fin dw) ℝ) :=
  { M | ∀ i : Fin h, ‖M i‖ ≤ 2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1) }

/-- Membership characterization of `dacComparatorSetScaled`. -/
@[simp]
theorem mem_dacComparatorSetScaled_iff {h dw du : ℕ} {κ α R : ℝ}
    {M : Fin h → Matrix (Fin du) (Fin dw) ℝ} :
    M ∈ dacComparatorSetScaled h dw du κ α R ↔
      ∀ i : Fin h, ‖M i‖ ≤ 2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1) :=
  Iff.rfl

/-- Linear equivalence identifying `Fin h → Matrix (Fin du) (Fin dw) ℝ` with
`EuclideanSpace ℝ (Fin h × Fin du × Fin dw)`. -/
noncomputable def frobEquiv (h du dw : ℕ) :
    (Fin h → Matrix (Fin du) (Fin dw) ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin h × Fin du × Fin dw) where
  toFun M := (EuclideanSpace.equiv (Fin h × Fin du × Fin dw) ℝ).symm (fun p ↦ M p.1 p.2.1 p.2.2)
  invFun v i a b := v (i, a, b)
  left_inv M := by ext i a b; rfl
  right_inv v := by ext p; rcases p with ⟨i, a, b⟩; rfl
  map_add' M N := by ext p; rcases p with ⟨i, a, b⟩; rfl
  map_smul' c M := by ext p; rcases p with ⟨i, a, b⟩; rfl

private lemma frobEquiv_fin1_norm (M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) :
    ‖frobEquiv 1 1 1 M‖ = |M 0 0 0| := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_eq_single (0, 0, 0)]
  · rw [Real.norm_eq_abs, sq_abs]; exact Real.sqrt_sq_eq_abs _
  · rintro ⟨i, a, b⟩ hne; fin_cases i; fin_cases a; fin_cases b; exact (hne rfl).elim

/-- Nonemptiness, closedness, and convexity of the Frobenius-space image of
`dacComparatorSetScaled`. -/
theorem frobEquiv_image_props (h du dw : ℕ) {κ α R : ℝ}
    (_hκ : 0 ≤ κ) (hα : 0 ≤ 1 - α) (hR : 0 ≤ R) :
    let K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dw)) :=
      frobEquiv h du dw '' dacComparatorSetScaled h dw du κ α R
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := by
  intro K
  have h0_mem :
      (0 : Fin h → Matrix (Fin du) (Fin dw) ℝ) ∈ dacComparatorSetScaled h dw du κ α R := by
    intro i; simp only [Pi.zero_apply, norm_zero]; positivity
  have hKne : K.Nonempty := ⟨frobEquiv h du dw 0, ⟨0, h0_mem, rfl⟩⟩
  have hconv_set : Convex ℝ (dacComparatorSetScaled h dw du κ α R) := by
    intro x hx y hy a b ha hb hab i; rw [mem_dacComparatorSetScaled_iff] at hx hy
    calc ‖(a • x + b • y) i‖ = ‖a • x i + b • y i‖ := rfl
      _ ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
      _ = a * ‖x i‖ + b * ‖y i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1)) +
            b * (2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = 2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1) := by rw [← add_mul, hab, one_mul]
  have hK_eq : K = ⋂ i : Fin h, { v : EuclideanSpace ℝ (Fin h × Fin du × Fin dw) |
      ‖(frobEquiv h du dw).symm v i‖ ≤ 2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1) } := by
    ext v; simp only [K, Set.mem_image, mem_dacComparatorSetScaled_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨M, hM, hEq⟩ i ↦ hEq ▸ hM i,
      fun hv ↦ ⟨(frobEquiv h du dw).symm v, hv, (frobEquiv h du dw).apply_symm_apply v⟩⟩
  refine ⟨hKne, ?_, hconv_set.linear_image (frobEquiv h du dw).toLinearMap⟩
  rw [hK_eq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_norm.comp
    ((continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional _))) continuous_const

/-- Single-sample outer-product bandit gradient
`(c_t / δ) ∑_j n_{t-j} ⊗ wHat_{t-j-1:t-j-h}`. -/
noncomputable def banditOuterGrad (h : ℕ) (δ c_t : ℝ)
    (n : ℤ → EuclideanSpace ℝ (Fin 1)) (wHat : ℤ → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    Fin h → Matrix (Fin 1) (Fin 1) ℝ :=
  (c_t / δ) • ∑ j : Fin h, fun k : Fin h ↦
    Matrix.of fun a b ↦
      n ((t : ℤ) - (j : ℕ)) a * wHat ((t : ℤ) - (j : ℕ) - ((k : ℕ) + 1 : ℕ)) b

/-- Coupled delayed projected OGD and LDS state trajectory `(M^t, x_t, cost_history)`. -/
noncomputable def banditTrajAux (h : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin h × Fin 1 × Fin 1)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (η δ : ℝ) (wHat : ℤ → EuclideanSpace ℝ (Fin 1)) (n : ℤ → EuclideanSpace ℝ (Fin 1)) :
    ℕ → (Fin h → Matrix (Fin 1) (Fin 1) ℝ) × EuclideanSpace ℝ (Fin 1) × (Fin (h + 1) → ℝ)
  | 0 => (0, 0, 0)
  | t + 1 =>
    let cur := banditTrajAux h K hKne hKc hKconv η δ wHat n t
    let u := Optimization.dacControl h cur.1 wHat t + δ • n t
    let hist' : Fin (h + 1) → ℝ :=
      fun i ↦ if i.1 = 0 then erratumCost cur.2.1 u else cur.2.2 ⟨i.1 - 1, by omega⟩
    let M_next := (frobEquiv h 1 1).symm (Optimization.convexProj K
      (frobEquiv h 1 1 cur.1 -
        η • frobEquiv h 1 1 (banditOuterGrad h δ (hist' ⟨h, Nat.lt_succ_self h⟩) n wHat (t - h))))
    let x_next :=
      if t = 0 then 0 else Optimization.ldsNextState erratumPlant cur.2.1 u (erratumDisturbance t)
    (M_next, x_next, hist')

private lemma banditTrajAux_succ_fst (h : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin h × Fin 1 × Fin 1)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (η δ : ℝ) (wHat : ℤ → EuclideanSpace ℝ (Fin 1)) (n : ℤ → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    (banditTrajAux h K hKne hKc hKconv η δ wHat n (t + 1)).1 =
      (frobEquiv h 1 1).symm (Optimization.convexProj K
        (frobEquiv h 1 1 (banditTrajAux h K hKne hKc hKconv η δ wHat n t).1 -
          η • frobEquiv h 1 1 (banditOuterGrad h δ
            (if h = 0 then erratumCost (banditTrajAux h K hKne hKc hKconv η δ wHat n t).2.1
                (Optimization.dacControl h (banditTrajAux h K hKne hKc hKconv η δ wHat n t).1
                  wHat t + δ • n t)
              else (banditTrajAux h K hKne hKc hKconv η δ wHat n t).2.2 ⟨h - 1, by omega⟩)
            n wHat (t - h)))) := rfl

private lemma banditTrajAux_succ_snd_fst (h : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin h × Fin 1 × Fin 1)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (η δ : ℝ) (wHat : ℤ → EuclideanSpace ℝ (Fin 1)) (n : ℤ → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    (banditTrajAux h K hKne hKc hKconv η δ wHat n (t + 1)).2.1 =
      if t = 0 then 0 else
        Optimization.ldsNextState erratumPlant
          (banditTrajAux h K hKne hKc hKconv η δ wHat n t).2.1
          (Optimization.dacControl h (banditTrajAux h K hKne hKc hKconv η δ wHat n t).1
            wHat t + δ • n t)
          (erratumDisturbance t) := rfl

/-- **Theorem 2 (`thm:main_appendix`) condition-number-only scaling counterexample**: even when
projecting onto `dacComparatorSetScaled` scaled by `‖T⁻¹‖ = T_horizon ^ 3` from `M¹ = 0` with
unrescaled `η = T_horizon ^ (-3/4)` and `δ = T_horizon ^ (-1/4)`, for `T = T_horizon ^ (-3) • 1`
(`‖T‖ * ‖T⁻¹‖ = 1`, `T_horizon ≥ 256`), `‖M^{t+1} - M^t‖_F ≤ 6 h T_horizon ^ (-7/2)`,
`|∑ i, (M^t i *ᵥ wHat_{t-i-1}) 0| ≤ 1 / 4`, and cumulative cost is `≥ (1 / 2) T_horizon - 2`. -/
theorem erratum_main_appendix_condition_number_only
    (T_horizon : ℕ) (hT : 256 ≤ T_horizon)
    (n : ℤ → EuclideanSpace ℝ (Fin 1))
    (hn : ∀ t : ℤ, n t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    let h : ℕ := 1
    let Tmat : Matrix (Fin 1) (Fin 1) ℝ :=
      ((T_horizon : ℝ) ^ (-3 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let wHat : ℤ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ Optimization.matMulVecEuc Tmat (erratumDisturbance s)
    let η : ℝ := (T_horizon : ℝ) ^ (-(3 / 4 : ℝ))
    let δ : ℝ := (T_horizon : ℝ) ^ (-(1 / 4 : ℝ))
    let K_mat : Set (Fin h → Matrix (Fin 1) (Fin 1) ℝ) :=
      dacComparatorSetScaled h 1 1 1 (1 / 2) ‖Tmat⁻¹‖
    let K_frob : Set (EuclideanSpace ℝ (Fin h × Fin 1 × Fin 1)) :=
      frobEquiv h 1 1 '' K_mat
    have hK := frobEquiv_image_props h 1 1 (by norm_num) (by norm_num) (norm_nonneg Tmat⁻¹)
    let traj := banditTrajAux h K_frob hK.1 hK.2.1 hK.2.2 η δ wHat n
    let M : ℕ → Fin h → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ (traj t).1
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (traj t).2.1
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Optimization.dacControl h (M t) wHat t + δ • n t
    ‖Tmat‖ * ‖Tmat⁻¹‖ = 1 ∧ M 1 = 0 ∧ x 1 = 0 ∧
      (∀ t : ℕ, t ≤ T_horizon →
        ‖frobEquiv h 1 1 (M (t + 1) - M t)‖ ≤
          6 * (h : ℝ) * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ))) ∧
      (∀ t : ℕ, t ≤ T_horizon →
        |(∑ i : Fin h, Optimization.matMulVecEuc (M t i) (wHat ((t : ℤ) - (i.1 + 1 : ℕ)))) 0| ≤
          1 / 4) ∧
      (1 / 2 : ℝ) * (T_horizon : ℝ) - 2 ≤
        ∑ t ∈ Finset.Icc 1 T_horizon, erratumCost (x t) (u t) := by
  intro h Tmat wHat η δ K_mat K_frob hK traj M x u
  have hT_pos : (0 : ℝ) < (T_horizon : ℝ) := by positivity
  have hT_ne : (T_horizon : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hTinv_eq : Tmat⁻¹ = ((T_horizon : ℝ) ^ (3 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simpa [Tmat, zpow_neg] using inv_smul_one_fin1 (zpow_ne_zero (-3) hT_ne)
  have hcond : ‖Tmat‖ * ‖Tmat⁻¹‖ = 1 := by
    rw [hTinv_eq, l2_opNorm_smul_one_fin1, l2_opNorm_smul_one_fin1,
      abs_of_pos (zpow_pos hT_pos (-3)), abs_of_pos (zpow_pos hT_pos 3), ← zpow_add₀ hT_ne]
    norm_num
  have h0K : (0 : EuclideanSpace ℝ (Fin h × Fin 1 × Fin 1)) ∈ K_frob :=
    ⟨0, fun i ↦ by simp only [Pi.zero_apply, norm_zero]; positivity, map_zero _⟩
  have hM1_eq : M 1 = 0 := by
    dsimp only [M, traj]; rw [banditTrajAux_succ_fst]
    have hzero : (banditTrajAux h K_frob hK.1 hK.2.1 hK.2.2 η δ wHat n 0).1 = 0 := rfl
    have hhist0 :
        (banditTrajAux h K_frob hK.1 hK.2.1 hK.2.2 η δ wHat n 0).2.2 ⟨h - 1, by omega⟩ = 0 := rfl
    simp only [h, one_ne_zero, ↓reduceIte, hzero, hhist0, banditOuterGrad, zero_div, zero_smul,
      map_zero, smul_zero, sub_zero]
    rw [Optimization.convexProj_eq_self_of_mem hK.2.2 h0K, map_zero]
  have hwHat_0 : ∀ s : ℤ, wHat s 0 = (T_horizon : ℝ) ^ (-3 : ℤ) := fun s ↦ by
    simp [wHat, Tmat, Optimization.matMulVecEuc_apply]
  have hn_0 : ∀ s : ℤ, |n s 0| ≤ 1 := fun s ↦ by
    have h1 := PiLp.norm_apply_le (n s) 0
    rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (hn s)] at h1; exact h1
  have hδ_nonneg : 0 ≤ δ := Real.rpow_nonneg hT_pos.le _
  have hη_nonneg : 0 ≤ η := Real.rpow_nonneg hT_pos.le _
  have hM_mem : ∀ t : ℕ, frobEquiv h 1 1 (M t) ∈ K_frob := fun t ↦ by
    induction t with
    | zero => exact h0K
    | succ t _ =>
      dsimp only [M, traj]; rw [banditTrajAux_succ_fst, (frobEquiv h 1 1).apply_symm_apply]
      exact Optimization.convexProj_mem hK.1 hK.2.1 hK.2.2 _
  have hrpow_prod :
      η * (1 / δ) * (T_horizon : ℝ) ^ (-3 : ℤ) = (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) := by
    simp only [η, δ, one_div, ← Real.rpow_neg hT_pos.le]
    rw [← Real.rpow_intCast (T_horizon : ℝ) (-3), ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    norm_num
  have hstep_of_bound :
      ∀ s : ℕ, (∀ r ≤ s, |x r 0| ≤ 3) →
        ‖frobEquiv h 1 1 (M (s + 1) - M s)‖ ≤ 3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) := by
    intro s hxs
    set c_del : ℝ := if h = 0 then erratumCost (x s) (u s) else (traj s).2.2 ⟨h - 1, by omega⟩
    have hdiff_eq : frobEquiv h 1 1 (M (s + 1) - M s) =
        Optimization.convexProj K_frob
          (frobEquiv h 1 1 (M s) -
            η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) -
        frobEquiv h 1 1 (M s) := by
      rw [map_sub]; dsimp only [M, traj]
      rw [banditTrajAux_succ_fst, (frobEquiv h 1 1).apply_symm_apply]
    have hproj : ‖Optimization.convexProj K_frob
        (frobEquiv h 1 1 (M s) - η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) -
        frobEquiv h 1 1 (M s)‖ ≤
        ‖(frobEquiv h 1 1 (M s) - η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) -
          frobEquiv h 1 1 (M s)‖ := by
      have hsq := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hK.1 hK.2.1 hK.2.2
        (frobEquiv h 1 1 (M s) - η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h)))
        (hM_mem s)
      have hnn : 0 ≤ ‖Optimization.convexProj K_frob
          (frobEquiv h 1 1 (M s) - η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) -
          (frobEquiv h 1 1 (M s) -
            η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h)))‖ ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg (Optimization.convexProj K_frob
        (frobEquiv h 1 1 (M s) - η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) -
        frobEquiv h 1 1 (M s)), norm_nonneg ((frobEquiv h 1 1 (M s) -
        η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) - frobEquiv h 1 1 (M s))]
    rw [← hdiff_eq, show
      (frobEquiv h 1 1 (M s) - η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) -
        frobEquiv h 1 1 (M s) =
      -(η • frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη_nonneg] at hproj
    have hhist_bound :
        ∀ t : ℕ, (∀ r ≤ t, |x r 0| ≤ 3) → ∀ idx : Fin (h + 1), |(traj t).2.2 idx| ≤ 3 := by
      intro t hxt idx; induction t generalizing idx with
      | zero => simp [traj, banditTrajAux]
      | succ t' iht' =>
        change |(if idx.1 = 0 then erratumCost (x t') (u t')
          else (traj t').2.2 ⟨idx.1 - 1, by omega⟩)| ≤ 3
        split_ifs
        · simpa [erratumCost_apply] using hxt t' (Nat.le_succ t')
        · exact iht' (fun r hr ↦ hxt r (hr.trans (Nat.le_succ t'))) ⟨idx.1 - 1, by omega⟩
    have hdel_le : |c_del| ≤ 3 := by
      dsimp only [c_del, h]; norm_num; exact hhist_bound s hxs ⟨0, by omega⟩
    have hg_norm : ‖frobEquiv h 1 1 (banditOuterGrad h δ c_del n wHat (s - h))‖ ≤
        3 * (1 / δ) * (T_horizon : ℝ) ^ (-3 : ℤ) := by
      rw [frobEquiv_fin1_norm, show banditOuterGrad h δ c_del n wHat (s - h) 0 0 0 =
        (c_del / δ) * (n ((s - h : ℕ) : ℤ) 0 * (T_horizon : ℝ) ^ (-3 : ℤ)) by
        simp [banditOuterGrad, h, hwHat_0],
        abs_mul, abs_mul, abs_div, abs_of_nonneg hδ_nonneg, abs_of_pos (zpow_pos hT_pos (-3))]
      calc (|c_del| / δ) * (|n ((s - h : ℕ) : ℤ) 0| * (T_horizon : ℝ) ^ (-3 : ℤ))
          ≤ (3 / δ) * (1 * (T_horizon : ℝ) ^ (-3 : ℤ)) := by gcongr; exact hn_0 _
        _ = 3 * (1 / δ) * (T_horizon : ℝ) ^ (-3 : ℤ) := by ring
    exact (hproj.trans (mul_le_mul_of_nonneg_left hg_norm hη_nonneg)).trans_eq
      (by rw [← hrpow_prod]; ring)
  have hx_step : ∀ t ≥ 1,
      x (t + 1) = Optimization.ldsNextState erratumPlant (x t) (u t) (erratumDisturbance t) := by
    intro t ht1; dsimp only [x, traj]; rw [banditTrajAux_succ_snd_fst]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · dsimp only [M, u]
  have hinv : ∀ t : ℕ, t ≤ T_horizon → |x t 0| ≤ 3 ∧
      |(∑ i : Fin h, Optimization.matMulVecEuc (M t i) (wHat ((t : ℤ) - (i.1 + 1 : ℕ)))) 0| ≤
        1 / 4 := by
    intro t; induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      have hx_le : |x t 0| ≤ 3 := by
        rcases t with _ | _ | t''
        · simp [x, traj, banditTrajAux]
        · simp [x, traj, banditTrajAux]
        · obtain ⟨hx_prev, hdac_prev⟩ :=
            ih (t'' + 1) (Nat.lt_succ_self (t'' + 1)) ((Nat.le_succ (t'' + 1)).trans ht)
          have hx_eq : x (t'' + 2) 0 = (1 / 2 : ℝ) * x (t'' + 1) 0 +
              (∑ i : Fin h, Optimization.matMulVecEuc (M (t'' + 1) i)
                (wHat (((t'' + 1 : ℕ) : ℤ) - (i.1 + 1 : ℕ)))) 0 + δ * n (t'' + 1) 0 + 1 := by
            rw [hx_step (t'' + 1) (by omega), erratumPlant_nextState_apply]; dsimp only [u]
            rw [Optimization.dacControl_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              erratumDisturbance_apply, erratumUnitVec_apply]
            push_cast; ring
          have hnoise := abs_noise_mul_le_quarter hT (hn (t'' + 1))
          rw [hx_eq]
          calc |(1 / 2 : ℝ) * x (t'' + 1) 0 +
                (∑ i : Fin h, Optimization.matMulVecEuc (M (t'' + 1) i)
                  (wHat (((t'' + 1 : ℕ) : ℤ) - (i.1 + 1 : ℕ)))) 0 + δ * n (t'' + 1) 0 + 1|
              ≤ |(1 / 2 : ℝ) * x (t'' + 1) 0| +
                |(∑ i : Fin h, Optimization.matMulVecEuc (M (t'' + 1) i)
                  (wHat (((t'' + 1 : ℕ) : ℤ) - (i.1 + 1 : ℕ)))) 0| +
                |δ * n (t'' + 1) 0| + |(1 : ℝ)| := by grw [abs_add_le, abs_add_le, abs_add_le]
            _ ≤ (1 / 2 : ℝ) * 3 + 1 / 4 + 1 / 4 + 1 := by
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_one]; gcongr
            _ = 3 := by norm_num
      refine ⟨hx_le, ?_⟩
      have hM_bound : |M t 0 0 0| ≤ (t : ℝ) * (3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ))) := by
        have hM0 : M 0 = 0 := rfl
        rw [show (M t 0 0 0 : ℝ) = ∑ s ∈ Finset.range t, (M (s + 1) 0 0 0 - M s 0 0 0) by
          rw [Finset.sum_range_sub (fun s ↦ M s 0 0 0) t, hM0]; simp]
        calc |∑ s ∈ Finset.range t, (M (s + 1) 0 0 0 - M s 0 0 0)|
            ≤ ∑ s ∈ Finset.range t, |M (s + 1) 0 0 0 - M s 0 0 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s ∈ Finset.range t, 3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_; rw [Finset.mem_range] at hs
              rw [show |M (s + 1) 0 0 0 - M s 0 0 0| = ‖frobEquiv h 1 1 (M (s + 1) - M s)‖ by
                rw [frobEquiv_fin1_norm]; rfl]
              refine hstep_of_bound s fun r hr ↦ ?_
              rcases lt_or_eq_of_le (hr.trans hs.le) with hrt | rfl
              · exact (ih r hrt (hrt.le.trans ht)).1
              · exact hx_le
          _ = (t : ℝ) * (3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ))) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show |(∑ i : Fin h, Optimization.matMulVecEuc (M t i)
        (wHat ((t : ℤ) - (i.1 + 1 : ℕ)))) 0| = |M t 0 0 0| * (T_horizon : ℝ) ^ (-3 : ℤ) by
        simp only [h, Fin.sum_univ_one, Fin.isValue, Optimization.matMulVecEuc_apply,
          hwHat_0, abs_mul, abs_of_pos (zpow_pos hT_pos (-3))]]
      have ht_real : (t : ℝ) ≤ (T_horizon : ℝ) := by exact_mod_cast ht
      have hpow_comb : (T_horizon : ℝ) * (3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ))) *
          (T_horizon : ℝ) ^ (-3 : ℤ) = 3 * (T_horizon : ℝ) ^ (-(11 / 2 : ℝ)) := by
        have h1 : (T_horizon : ℝ) ^ (1 : ℝ) = (T_horizon : ℝ) := Real.rpow_one _
        have h3 : (T_horizon : ℝ) ^ (-3 : ℝ) = (T_horizon : ℝ) ^ (-3 : ℤ) := by
          exact_mod_cast Real.rpow_intCast (T_horizon : ℝ) (-3)
        rw [show (T_horizon : ℝ) * (3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ))) *
          (T_horizon : ℝ) ^ (-3 : ℤ) = 3 * ((T_horizon : ℝ) ^ (1 : ℝ) *
            (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) * (T_horizon : ℝ) ^ (-3 : ℝ)) by rw [h1, h3]; ring,
          ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        norm_num
      have h11_le : (T_horizon : ℝ) ^ (-(11 / 2 : ℝ)) ≤ 1 / 12 := by
        have h256 : (256 : ℝ) ≤ (T_horizon : ℝ) := by exact_mod_cast hT
        have hr1 := Real.rpow_le_rpow_of_nonpos
          (by norm_num) h256 (by norm_num : (-(11 / 2 : ℝ)) ≤ 0)
        have hr2 : (256 : ℝ) ^ (-(11 / 2 : ℝ)) ≤ 1 / 12 := by
          rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact hr1.trans hr2
      calc |M t 0 0 0| * (T_horizon : ℝ) ^ (-3 : ℤ)
          ≤ ((t : ℝ) * (3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)))) * (T_horizon : ℝ) ^ (-3 : ℤ) :=
            mul_le_mul_of_nonneg_right hM_bound (zpow_nonneg hT_pos.le (-3))
        _ ≤ ((T_horizon : ℝ) * (3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)))) *
              (T_horizon : ℝ) ^ (-3 : ℤ) := by gcongr
        _ = 3 * (T_horizon : ℝ) ^ (-(11 / 2 : ℝ)) := hpow_comb
        _ ≤ 3 * (1 / 12 : ℝ) := by gcongr
        _ = 1 / 4 := by norm_num
  refine ⟨hcond, hM1_eq, rfl, fun t ht ↦ ?_, fun t ht ↦ (hinv t ht).2, ?_⟩
  · have h3 := hstep_of_bound t fun r hr ↦ (hinv r (hr.trans ht)).1
    have hnn : 0 ≤ (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg hT_pos.le _
    calc ‖frobEquiv h 1 1 (M (t + 1) - M t)‖
        ≤ 3 * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) := h3
      _ ≤ 6 * (h : ℝ) * (T_horizon : ℝ) ^ (-(7 / 2 : ℝ)) := by
          simp only [h, Nat.cast_one, mul_one]; linarith
  · have hbound := sum_Icc_one_ge_of_step_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) rfl hx_step
      T_horizon fun t _ htT ↦ by
        have hdac_ge : -(1 / 4 : ℝ) ≤
            (∑ i : Fin h, Optimization.matMulVecEuc (M t i) (wHat ((t : ℤ) - (i.1 + 1 : ℕ)))) 0 :=
          (abs_le.mp (hinv t htT).2).1
        have hnoise_ge : -(1 / 4 : ℝ) ≤ δ * n t 0 :=
          (abs_le.mp (abs_noise_mul_le_quarter hT (hn t))).1
        simp only [u, Optimization.dacControl_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          erratumDisturbance_apply, erratumUnitVec_apply]
        linarith
    have hT_real : (256 : ℝ) ≤ (T_horizon : ℝ) := by exact_mod_cast hT
    linarith

end Theorem2Scaling

/-! ### 2. Envelope Formula and One-Sided Cost Growth in Lemma 4 (`lem:lem6-cassel`) -/

section Lemma4Envelope

/-- **Lemma 4 / Equation `(13)` (`eq:state_bound`) zero-disturbance counterexample**: for
`d_x = d_u = 1`, `A = 0`, `B = 4 I_1`, `κ = 4`, `α = 1 / 2`, `W = 0`, `T_horizon = 16`, and
`δ = 1 / 2`, the envelope formula evaluates to `1`, whereas for `M^1 = 0` and `n_1 = e_0`
(`‖n_1‖ = 1`), `‖x_2‖ = 2 > 1`. -/
theorem erratum_state_bound_zero_disturbance (h : ℕ) :
    let plant : Optimization.LinearPlant 1 1 := ⟨0, (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⟩
    let κ : ℝ := 4
    let α : ℝ := 1 / 2
    let W : ℝ := 0
    let δ : ℝ := 1 / 2
    let w : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let M : ℕ → Fin h → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let n : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ erratumUnitVec
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Optimization.dacControl h (M t) w t + δ • n t
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let x₂ : EuclideanSpace ℝ (Fin 1) := Optimization.ldsNextState plant x₁ (u 1) (w 1)
    Optimization.IsStronglyStable plant.A κ α ∧ ‖plant.B‖ ≤ κ ∧ ‖n 1‖ = 1 ∧
      max (10 * α⁻¹ * κ ^ 4 * W * ((h : ℝ) * κ + 1)) 1 = 1 ∧ ‖x₂‖ = 2 ∧ 1 < ‖x₂‖ := by
  intro plant κ α W δ w M n u x₁ x₂
  have hss : Optimization.IsStronglyStable plant.A κ α := by
    refine ⟨1, 0, isUnit_one, by simp [plant], ?_, ?_, ?_⟩
    · rw [l2_opNorm_one_fin1]; norm_num [κ]
    · simp only [inv_one, l2_opNorm_one_fin1]; norm_num [κ]
    · rw [norm_zero]; norm_num [α]
  have hB : ‖plant.B‖ ≤ κ := by simp only [plant, κ, l2_opNorm_smul_one_fin1]; norm_num
  have hx2_eq : x₂ = (2 : ℝ) • erratumUnitVec := by
    have hu1 : u 1 = (1 / 2 : ℝ) • erratumUnitVec := by
      simp [u, Optimization.dacControl_def, M, δ, n]
    rw [show x₂ = Optimization.ldsNextState plant x₁ (u 1) (w 1) from rfl,
      Optimization.ldsNextState_def]
    simp only [x₁, w, hu1, plant, Optimization.matMulVecEuc_zero, zero_add, add_zero]
    ext j; fin_cases j; simp [Optimization.matMulVecEuc_apply]; norm_num
  have hx2_norm : ‖x₂‖ = 2 := by
    rw [hx2_eq, norm_smul, Real.norm_of_nonneg (by norm_num), norm_erratumUnitVec, mul_one]
  exact ⟨hss, hB, norm_erratumUnitVec, by simp [W], hx2_norm, by linarith⟩

/-- **Lemma 4 (`lem:lem6-cassel`) one-sided cost bound counterexample**: constant cost
`c(x, u) = -100` is convex and `0`-smooth and satisfies `c(x, u) ≤ C max (D ^ 2) 1` and
`‖∇ c‖ ≤ G max D 1` with `C = G = 1`, yet `|c(x, u)| = 100 > C * D ^ 2` when `D = 1`. -/
theorem erratum_one_sided_cost_bound :
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ (-100 : ℝ)
    let C : ℝ := 1
    let G : ℝ := 1
    let D : ℝ := 1
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c p.1 p.2) ∧
      (∀ p q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        ‖fderiv ℝ
            (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c z.1 z.2) p -
          fderiv ℝ
            (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c z.1 z.2) q‖ ≤
          (0 : ℝ) * ‖p - q‖) ∧
      (∀ x u : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ D → ‖u‖ ≤ D →
        c x u ≤ C * max (D ^ 2) 1 ∧ ‖gradient (fun y ↦ c y u) x‖ ≤ G * max D 1 ∧
          ‖gradient (fun v ↦ c x v) u‖ ≤ G * max D 1 ∧ |c x u| = 100 ∧ C * D ^ 2 < |c x u|) := by
  intro c C G D
  have hconv : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c p.1 p.2) :=
    ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by simp only [c, smul_eq_mul]; linarith⟩
  have hsmooth : ∀ p q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ
          (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c z.1 z.2) p -
        fderiv ℝ
          (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c z.1 z.2) q‖ ≤
        (0 : ℝ) * ‖p - q‖ := fun p q ↦ by
    have hp := (hasFDerivAt_const (-100 : ℝ) p :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c z.1 z.2)
        (0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) p)
    have hq := (hasFDerivAt_const (-100 : ℝ) q :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ c z.1 z.2)
        (0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) q)
    rw [hp.fderiv, hq.fderiv, sub_self, norm_zero, zero_mul]
  refine ⟨hconv, hsmooth, fun x u _ _ ↦ ?_⟩
  have hgx : gradient (fun y ↦ c y u) x = 0 := by
    rw [gradient, (hasFDerivAt_const (-100 : ℝ) x :
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-100 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x).fderiv, map_zero]
  have hgu : gradient (fun v ↦ c x v) u = 0 := by
    rw [gradient, (hasFDerivAt_const (-100 : ℝ) u :
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-100 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) u).fderiv, map_zero]
  refine ⟨by norm_num [c, C, D], ?_, ?_, by norm_num [c], by norm_num [c, C, D]⟩
  · rw [hgx, norm_zero]; norm_num [G, D]
  · rw [hgu, norm_zero]; norm_num [G, D]

end Lemma4Envelope

/-! ### 3. Sphere vs. Ball Smoothing Gradient Discrepancy in Lemma 5 (`lem:smooth`) -/

section Lemma5Smoothing

/-- Randomized unit-sphere smoothing of `f : EuclideanSpace ℝ (Fin d) → ℝ` at radius `δ`. -/
noncomputable def erratumSphereSmooth {d : ℕ} (δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    f (u + δ • (v : EuclideanSpace ℝ (Fin d))) ∂Optimization.unitSphereMeasure d

/-- **Lemma 5 (`lem:smooth`, `proofs.tex:109, 218`) sphere-smoothing counterexample**: for
`d_u = 1`, `f(u) = u_0^3`, and `δ = 1`,
`deriv (fun t ↦ erratumSphereSmooth 1 f (EuclideanSpace.single 0 t)) 0 = 3`,
whereas `(1 / 1) • ∫ v, f(v) • v ∂unitSphereMeasure 1` has coordinate `0` equal to `1 ≠ 3`. -/
theorem erratum_sphere_smooth_deriv_ne_estimator :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (u 0) ^ 3
    deriv (fun t : ℝ ↦ erratumSphereSmooth 1 f (EuclideanSpace.single 0 t)) 0 = 3 ∧
      (((1 / 1 : ℝ) • ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        f (v : EuclideanSpace ℝ (Fin 1)) • (v : EuclideanSpace ℝ (Fin 1))
        ∂Optimization.unitSphereMeasure 1) 0) = 1 ∧
      (3 : ℝ) ≠ 1 := by
  intro f
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hs2 : ∀ v : S1, ((v : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := fun v ↦ by
    have hsq := EuclideanSpace.real_norm_sq_eq (v : EuclideanSpace ℝ (Fin 1))
    rw [norm_eq_of_mem_sphere v, one_pow, Fin.sum_univ_one] at hsq; exact hsq.symm
  have hint_coe :
      Integrable (fun v : S1 ↦ (v : EuclideanSpace ℝ (Fin 1))) (Optimization.unitSphereMeasure 1) :=
    Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ (norm_eq_of_mem_sphere v).le)
  have hint_s0 :
      (∫ v : S1, (v : EuclideanSpace ℝ (Fin 1)) 0 ∂Optimization.unitSphereMeasure 1) = 0 := by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_coe
    rw [Optimization.integral_coe_unitSphereMeasure, map_zero] at hcomm; exact hcomm
  have hsphere_eq :
      (fun t : ℝ ↦ erratumSphereSmooth 1 f (EuclideanSpace.single 0 t)) =
        fun t : ℝ ↦ t ^ 3 + 3 * t := by
    ext t; rw [erratumSphereSmooth]
    have hcongr :
        (∫ v : S1, f (EuclideanSpace.single 0 t + (1 : ℝ) • (v : EuclideanSpace ℝ (Fin 1)))
          ∂Optimization.unitSphereMeasure 1) =
        ∫ v : S1, ((t ^ 3 + 3 * t) + (3 * t ^ 2 + 1) * (v : EuclideanSpace ℝ (Fin 1)) 0)
          ∂Optimization.unitSphereMeasure 1 := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); have hv2 := hs2 v
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, PiLp.single_apply,
        ↓reduceIte]
      linear_combination (3 * t + (v : EuclideanSpace ℝ (Fin 1)) 0) * hv2
    have hint2 :
        Integrable (fun v : S1 ↦ (3 * t ^ 2 + 1) * (v : EuclideanSpace ℝ (Fin 1)) 0)
          (Optimization.unitSphereMeasure 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint_coe).const_mul _
    rw [hcongr, integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul,
      integral_const_mul, hint_s0, mul_zero, add_zero]
  have hderiv :
      deriv (fun t : ℝ ↦ erratumSphereSmooth 1 f (EuclideanSpace.single 0 t)) 0 = 3 := by
    rw [hsphere_eq]
    have hd :
        HasDerivAt (fun t : ℝ ↦ t ^ 3 + 3 * t) (3 * (0 : ℝ) ^ 2 + (0 * id 0 + 3 * 1)) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).add ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).mul (hasDerivAt_id 0))
    rw [hd.deriv]; norm_num
  have hest :
      (((1 / 1 : ℝ) • ∫ v : S1, f (v : EuclideanSpace ℝ (Fin 1)) • (v : EuclideanSpace ℝ (Fin 1))
        ∂Optimization.unitSphereMeasure 1) 0) = 1 := by
    have hint_const :
        (∫ v : S1, f (v : EuclideanSpace ℝ (Fin 1)) • (v : EuclideanSpace ℝ (Fin 1))
          ∂Optimization.unitSphereMeasure 1) =
        ∫ _ : S1, erratumUnitVec ∂Optimization.unitSphereMeasure 1 := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      have hv2 : ((v : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := hs2 v
      ext j; fin_cases j; simp only [f, PiLp.smul_apply, smul_eq_mul]
      change ((v : EuclideanSpace ℝ (Fin 1)) 0) ^ 3 * (v : EuclideanSpace ℝ (Fin 1)) 0 = 1
      linear_combination (((v : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 + 1) * hv2
    rw [hint_const, integral_const, probReal_univ, one_smul, one_div_one, one_smul,
      erratumUnitVec_apply]
  exact ⟨hderiv, hest, by norm_num⟩

end Lemma5Smoothing

/-! ### 4. Transfer Matrix Indexing (`proofs.tex:78, 89`) and PD2 Discount (`pdproof.tex:60-73`) -/

section TransferPsiAndPD2

/-- Literal transfer matrix `Ψ_i` from `proofs.tex:78`:
`A^i * 1_{i ≤ h} + ∑ j ∈ Icc 1 h, A^j * B * M^{h - j + 1}_{i - j - 1} * 1_{1 ≤ i - j - 1 ≤ h}`. -/
noncomputable def paperTransferPsi {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (h : ℕ) (M : ℕ → ℕ → Matrix (Fin du) (Fin dx) ℝ) (i : ℕ) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  (if i ≤ h then plant.A ^ i else 0) +
    ∑ j ∈ Finset.Icc 1 h,
      if 1 ≤ (i : ℤ) - j - 1 ∧ (i : ℤ) - j - 1 ≤ h then
        plant.A ^ j * plant.B * M (h - j + 1) (Int.toNat ((i : ℤ) - j - 1))
      else 0

/-- **Transfer-matrix indexing counterexample (`proofs.tex:78, 89`)**: on `d_x = d_u = 1`, `h = 1`,
`A = 0`, `B = 1`, `M^1_1 = 1`, `x_0 = 0`, `w_0 = e_0`, `w_1 = 0`, `δ = 0`,
`Optimization.ldsTraj plant 0 u w 2 = e_0` whereas the literal unrolling formula using
`paperTransferPsi` evaluates to `0 ≠ e_0`. -/
theorem erratum_transfer_psi_indexing :
    let plant : Optimization.LinearPlant 1 1 := ⟨0, 1⟩
    let h : ℕ := 1
    let M : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let w : ℤ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s = 0 then erratumUnitVec else 0
    let u : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ Optimization.matMulVecEuc (M 1 1) (w ((t : ℤ) - 1))
    let unrolled : EuclideanSpace ℝ (Fin 1) :=
      Optimization.matMulVecEuc (plant.A ^ (h + 1))
          (Optimization.ldsTraj plant 0 u (fun k : ℕ ↦ w k) (1 - h)) +
        ∑ i ∈ Finset.range (2 * h + 1),
          Optimization.matMulVecEuc (paperTransferPsi plant h M i) (w ((1 : ℤ) - i)) +
        (0 : ℝ) • ∑ i ∈ Finset.range h,
          Optimization.matMulVecEuc (plant.A ^ i * plant.B) (0 : EuclideanSpace ℝ (Fin 1))
    Optimization.ldsTraj plant 0 u (fun k : ℕ ↦ w k) 2 = erratumUnitVec ∧
      unrolled = 0 ∧ (0 : EuclideanSpace ℝ (Fin 1)) ≠ erratumUnitVec := by
  intro plant h M w u unrolled
  have hx1 : Optimization.ldsTraj plant 0 u (fun k : ℕ ↦ w k) 1 = erratumUnitVec := by
    rw [Optimization.ldsTraj_succ, Optimization.ldsTraj_zero, Optimization.ldsNextState_def]
    simp [plant, u, w]
  have hx2 : Optimization.ldsTraj plant 0 u (fun k : ℕ ↦ w k) 2 = erratumUnitVec := by
    rw [Optimization.ldsTraj_succ, hx1, Optimization.ldsNextState_def]; simp [plant, u, w, M]
  have hpsi1 : paperTransferPsi plant 1 M 1 = 0 := by simp [paperTransferPsi, plant]
  have hunroll : unrolled = 0 := by
    have hsum :
        (∑ i ∈ Finset.range (2 * h + 1),
          Optimization.matMulVecEuc (paperTransferPsi plant h M i) (w ((1 : ℤ) - i))) = 0 := by
      have hr : Finset.range 3 = {0, 1, 2} := rfl
      dsimp only [h]; rw [hr]; simp [w, hpsi1]
    dsimp only [unrolled]; rw [hsum]; simp [plant, h]
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ erratumUnitVec := by
    intro heq; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq; simp at h0
  exact ⟨hx2, hunroll, hne⟩

/-- Discounted infinite-horizon vector value matrix `∑_{t=0}^∞ γ^t L Aπ^t`. -/
noncomputable def erratumVectorValueMatrix {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ) : Matrix (Fin dw) (Fin dx) ℝ :=
  ∑' t : ℕ, γ ^ t • (L * Aπ ^ t)

/-- Discounted infinite-horizon vector state value function. -/
noncomputable def erratumVectorValueFun {dx dw : ℕ} (Aπ : Matrix (Fin dx) (Fin dx) ℝ)
    (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dw) :=
  Optimization.matMulVecEuc (erratumVectorValueMatrix Aπ L γ) x

/-- Discounted infinite-horizon vector Q-function. -/
noncomputable def erratumVectorQFun {dx du dw : ℕ} (plant : Optimization.LinearPlant dx du)
    (Aπ : Matrix (Fin dx) (Fin dx) ℝ) (L : Matrix (Fin dw) (Fin dx) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin dw) :=
  Optimization.matMulVecEuc L x +
    γ • erratumVectorValueFun Aπ L γ
      (Optimization.matMulVecEuc plant.A x + Optimization.matMulVecEuc plant.B u)

/-- PD Class II signal `c(x) + γ • V(x_next) - Q(x, u)`. -/
noncomputable def erratumPd2Signal {dx du dw : ℕ} (γ : ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (V : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dw))
    (Q : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dw))
    (x_next x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin dw) :=
  c x + γ • V x_next - Q x u

/-- **PD Class II discount-factor counterexample (`pdproof.tex:60-73`)**: on `d_x = d_u = d_w = 1`
with `A = 0`, `B = 1`, `K = 0`, `L = 1`, `A_π = A - B K = 0` (Schur stable), and `w = e_0`,
`erratumPd2Signal` equals `(1 / 2) • e_0` at `γ = 1 / 2` and vanishes (`0`) at `γ = 0`, rather
than `L * (1 - γ A_π)⁻¹ *ᵥ w = e_0`. -/
theorem erratum_pd2_missing_discount_factor :
    let plant : Optimization.LinearPlant 1 1 := ⟨0, 1⟩
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Aπ : Matrix (Fin 1) (Fin 1) ℝ := plant.A - plant.B * K
    let w : EuclideanSpace ℝ (Fin 1) := erratumUnitVec
    Matrix.IsSchurStable Aπ ∧ IsUnit L ∧
      (∀ x u : EuclideanSpace ℝ (Fin 1),
        erratumPd2Signal (1 / 2) (Optimization.matMulVecEuc L)
            (erratumVectorValueFun Aπ L (1 / 2)) (erratumVectorQFun plant Aπ L (1 / 2))
            (Optimization.ldsNextState plant x u w) x u =
          (1 / 2 : ℝ) • erratumUnitVec) ∧
      Optimization.matMulVecEuc (L * (1 - (1 / 2 : ℝ) • Aπ)⁻¹) w = erratumUnitVec ∧
      (1 / 2 : ℝ) • erratumUnitVec ≠ erratumUnitVec ∧
      (∀ x u : EuclideanSpace ℝ (Fin 1),
        erratumPd2Signal 0 (Optimization.matMulVecEuc L)
            (erratumVectorValueFun Aπ L 0) (erratumVectorQFun plant Aπ L 0)
            (Optimization.ldsNextState plant x u w) x u = 0) ∧
      Optimization.matMulVecEuc (L * (1 - (0 : ℝ) • Aπ)⁻¹) w = erratumUnitVec := by
  intro plant K L Aπ w
  have hAπ : Aπ = 0 := by simp [Aπ, plant, K]
  have hschur : Matrix.IsSchurStable Aπ := by
    rw [hAπ, ← zero_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hV_eq : ∀ γ : ℝ, erratumVectorValueMatrix Aπ L γ = 1 := by
    intro γ; rw [erratumVectorValueMatrix, tsum_eq_single 0]
    · simp [L]
    · intro t ht; have hpow : Aπ ^ t = 0 := by rw [hAπ]; exact zero_pow ht
      simp [hpow]
  have hpd2_half : ∀ x u : EuclideanSpace ℝ (Fin 1),
      erratumPd2Signal (1 / 2) (Optimization.matMulVecEuc L)
          (erratumVectorValueFun Aπ L (1 / 2)) (erratumVectorQFun plant Aπ L (1 / 2))
          (Optimization.ldsNextState plant x u w) x u =
        (1 / 2 : ℝ) • erratumUnitVec := by
    intro x u
    simp only [erratumPd2Signal, erratumVectorValueFun, erratumVectorQFun, hV_eq,
      Optimization.ldsNextState_def, L, Optimization.one_matMulVecEuc, plant,
      Optimization.zero_matMulVecEuc, zero_add, smul_add, w]
    abel
  have hpd2_zero : ∀ x u : EuclideanSpace ℝ (Fin 1),
      erratumPd2Signal 0 (Optimization.matMulVecEuc L)
          (erratumVectorValueFun Aπ L 0) (erratumVectorQFun plant Aπ L 0)
          (Optimization.ldsNextState plant x u w) x u = 0 := by
    intro x u; simp [erratumPd2Signal, erratumVectorValueFun, erratumVectorQFun, L]
  have hne : (1 / 2 : ℝ) • erratumUnitVec ≠ erratumUnitVec := by
    intro heq; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    simp only [PiLp.smul_apply, smul_eq_mul, erratumUnitVec_apply] at h0; norm_num at h0
  refine ⟨hschur, isUnit_one, hpd2_half, ?_, hne, hpd2_zero, ?_⟩ <;> simp [hAπ, L, w]

end TransferPsiAndPD2

end Papers.arxiv_2305_17552

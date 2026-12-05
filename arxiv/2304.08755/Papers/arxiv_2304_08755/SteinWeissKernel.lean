module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Stein–Weiss Homogeneous `SO(n)`-Invariant Kernels and Sharp Constant

Setup, kernel integrability, `SO(n)` transitivity, dual kernel symmetry, `n = 1` counterexample,
and `n = 2` radial non-vacuity check for Theorem 1 of `arXiv:2304.08755v1`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `steinWeissOp`, `steinWeissConst`, and `IsSteinWeissKernel`: operator, constant `A`, and
   kernel hypotheses.
2. `steinWeissConst_finite`, `steinWeissRadialKernel`, and `so1_counterexample_violates_bound`:
   finiteness for `1 ≤ n`, explicit positive-constant radial witness in `n = 2`, and `n = 1`
   counterexample.
3. `soEquiv`, `exists_smul_soEquiv_e1_eq`, and `lintegral_kernel_e1_right_eq_const`: `SO(n)`
   isometries and dual kernel identity for `2 ≤ n`. -/

namespace Papers.arxiv_2304_08755

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

public section

/-! ### Definitions and Public API -/

/-- The integral operator `T f (x) = ∫ y, K x y * f y` on `EuclideanSpace ℝ (Fin n)` with
respect to Lebesgue volume. -/
@[expose] noncomputable def steinWeissOp {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∫ y, K x y * f y

/-- Unapplied definitional equality for `steinWeissOp`. -/
theorem steinWeissOp_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : steinWeissOp K f = fun x ↦ ∫ y, K x y * f y := rfl

/-- Pointwise evaluation of `steinWeissOp`. -/
@[simp] theorem steinWeissOp_apply {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissOp K f x = ∫ y, K x y * f y := rfl

/-- The Stein–Weiss–Beckner sharp constant
`A = ∫ x, K x e₁ * ‖x‖ ^ (-n / p')`, where `p' = p / (p - 1)`. -/
@[expose] noncomputable def steinWeissConst (n : ℕ) (p : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := if hn : 0 < n then
    ∫ x, K x (EuclideanSpace.single ⟨0, hn⟩ 1) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) else 0

/-- Definitional expansion of `steinWeissConst` for `0 < n`. -/
theorem steinWeissConst_def {n : ℕ} (hn : 0 < n) (p : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : steinWeissConst n p K =
      ∫ x, K x (EuclideanSpace.single ⟨0, hn⟩ 1) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) := by
  simp [steinWeissConst, hn]

/-- Definitional expansion of `steinWeissConst` when `[NeZero n]` is in scope. -/
@[simp] theorem steinWeissConst_eq_integral {n : ℕ} [NeZero n] (p : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : steinWeissConst n p K =
      ∫ x, K x (EuclideanSpace.single 0 1) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) := by
  rw [steinWeissConst_def (NeZero.pos n)]; rfl

/-- A kernel `K` on `ℝⁿ × ℝⁿ` is a Stein–Weiss kernel if it is nonnegative, continuous away
from `(0, 0)`, homogeneous of degree `-n`, and `SO(n)`-invariant. -/
def IsSteinWeissKernel {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop := (∀ u v, 0 ≤ K u v) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ K p.1 p.2)
    {p | p ≠ 0} ∧ (∀ {δ : ℝ}, 0 < δ → ∀ u v, K (δ • u) (δ • v) = δ ^ (-(n : ℝ)) * K u v) ∧
  (∀ (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) u v,
    K ((EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ u)))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ v))) =
      K u v)

/-- Unfolding equivalence for `IsSteinWeissKernel`. -/
theorem isSteinWeissKernel_iff {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSteinWeissKernel K ↔ (∀ u v, 0 ≤ K u v) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ K p.1 p.2)
        {p | p ≠ 0} ∧ (∀ {δ : ℝ}, 0 < δ → ∀ u v, K (δ • u) (δ • v) = δ ^ (-(n : ℝ)) * K u v) ∧
      (∀ (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) u v,
        K ((EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ u)))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ v))) = K u v) := Iff.rfl

/-- Nonnegativity projection from `IsSteinWeissKernel`. -/
theorem IsSteinWeissKernel.nonneg {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ K u v := hK.1 u v

/-- Continuity away from `(0, 0)` projection from `IsSteinWeissKernel`. -/
theorem IsSteinWeissKernel.continuousOn {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ K p.1 p.2)
      {p | p ≠ 0} := hK.2.1

/-- Degree `-n` homogeneity projection from `IsSteinWeissKernel`. -/
theorem IsSteinWeissKernel.homog {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {δ : ℝ} (hδ : 0 < δ) (u v : EuclideanSpace ℝ (Fin n)) :
    K (δ • u) (δ • v) = δ ^ (-(n : ℝ)) * K u v := hK.2.2.1 hδ u v

/-- `SO(n)`-invariance projection from `IsSteinWeissKernel`. -/
theorem IsSteinWeissKernel.so_inv {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    K ((EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ u)))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ v))) =
      K u v := hK.2.2.2 R u v

/-! ### Auxiliary Geometry and Kernel Scaling Lemmas -/

/-- First standard basis unit vector `e₁` in `EuclideanSpace ℝ (Fin n)` for `0 < n`. -/
@[expose] noncomputable def e1Vec {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

/-- Definitional expansion of `e1Vec`. -/
theorem e1Vec_def {n : ℕ} (hn : 0 < n) : e1Vec hn = EuclideanSpace.single ⟨0, hn⟩ 1 := rfl

/-- Euclidean norm of `e1Vec` equals `1`. -/
@[simp] theorem norm_e1Vec {n : ℕ} (hn : 0 < n) : ‖e1Vec hn‖ = 1 := by simp [e1Vec]

/-- `e1Vec hn` is nonzero. -/
theorem e1Vec_ne_zero {n : ℕ} (hn : 0 < n) : e1Vec hn ≠ 0 := by
  intro h; have := congr_arg norm h; simp [norm_e1Vec hn] at this

/-- Existence of a uniform upper bound for `K` on the unit sphere of `ℝⁿ × ℝⁿ`. -/
theorem exists_sphere_upper_bound {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ‖p‖ = 1 → K p.1 p.2 ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 1)
    |>.bddAbove_image (hK.continuousOn.mono fun p hp h0 ↦ by simp [h0] at hp)
  exact ⟨max M 0, le_max_right M 0, fun p hp ↦
    (hM ⟨p, by simpa [mem_sphere_iff_norm] using hp, rfl⟩).trans (le_max_left M 0)⟩

/-- Decay bound `K u v ≤ M * ‖(u, v)‖ ^ (-n)` away from `(0, 0)`. -/
theorem kernel_le_sphere_bound {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {M : ℝ}
    (hM : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ‖p‖ = 1 → K p.1 p.2 ≤ M)
    {u v : EuclideanSpace ℝ (Fin n)} (huv : (u, v) ≠ 0) : K u v ≤ M * ‖(u, v)‖ ^ (-(n : ℝ)) := by
  have hr : 0 < ‖(u, v)‖ := norm_pos_iff.mpr huv
  have hunit : ‖(‖(u, v)‖⁻¹ • u, ‖(u, v)‖⁻¹ • v)‖ = 1 := by
    change ‖‖(u, v)‖⁻¹ • (u, v)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hhom := hK.homog hr (‖(u, v)‖⁻¹ • u) (‖(u, v)‖⁻¹ • v)
  rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne'] at hhom; rw [hhom, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hunit) (Real.rpow_nonneg hr.le _)

/-- Continuity of `x ↦ K x e₁` on `ℝⁿ`. -/
theorem continuous_kernel_right_e1 {n : ℕ} (hn : 0 < n)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ K x (e1Vec hn)) :=
  hK.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ by
    simp only [mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and]; exact fun _ ↦ e1Vec_ne_zero hn

/-- Continuity of `z ↦ K e₁ z` on `ℝⁿ`. -/
theorem continuous_kernel_left_e1 {n : ℕ} (hn : 0 < n)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ K (e1Vec hn) z) :=
  hK.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun z ↦ by
    simp only [mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and]
    exact fun h0 ↦ absurd h0 (e1Vec_ne_zero hn)

/-! ### Integrability of the Sharp Constant -/

/-- For `1 ≤ n` and `1 < p`, the integrand defining `steinWeissConst n p K` is integrable
on `EuclideanSpace ℝ (Fin n)`. -/
theorem steinWeissConst_finite {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    Integrable (fun x ↦ K x (EuclideanSpace.single ⟨0, hn⟩ 1) *
      ‖x‖ ^ (-(n : ℝ) / (p / (p - 1)))) volume := by
  have hn0 : 0 < n := hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hp' : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
    simp [finrank_euclideanSpace]
  obtain ⟨M, _, hM⟩ := exists_sphere_upper_bound hK
  have haes : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      K x (e1Vec hn0) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1)))) volume :=
    ((continuous_kernel_right_e1 hn0 hK).measurable.mul
      (measurable_norm.pow_const _)).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
  refine IntegrableOn.union ?_ ?_
  · have h_exp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) <
        -(n : ℝ) / (p / (p - 1)) := by
      rw [hfinrank, neg_div]; exact neg_lt_neg (div_lt_self (Nat.cast_pos.mpr hn0) hp')
    refine ((TauCeti.integrableOn_norm_rpow_ball h_exp).const_mul M).mono' haes.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx_norm : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
    have h1 : ‖(x, e1Vec hn0)‖ = 1 := by rw [Prod.norm_def, norm_e1Vec hn0, max_eq_right hx_norm.le]
    change ‖K x (e1Vec hn0) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1)))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hK.nonneg x _) (Real.rpow_nonneg (norm_nonneg x) _))]
    exact mul_le_mul_of_nonneg_right (hM _ h1) (Real.rpow_nonneg (norm_nonneg x) _)
  · have h_exp2 : -(n : ℝ) + -(n : ℝ) / (p / (p - 1)) <
        -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
      rw [hfinrank]; have : -(n : ℝ) / (p / (p - 1)) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hn0)) (zero_lt_one.trans hp')
      linarith
    have hae_set : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ =ᵐ[volume]
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      rw [ae_eq_set]
      refine ⟨by rw [Set.sdiff_eq_empty.mpr (Set.compl_subset_compl.mpr ball_subset_closedBall),
        measure_empty], ?_⟩
      have heq : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ \
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        ext x; simp only [Set.mem_sdiff, mem_compl_iff, not_not]; exact and_comm
      rw [heq, measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
    have hdom_compl : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        M * ‖x‖ ^ (-(n : ℝ) + -(n : ℝ) / (p / (p - 1)))) (Metric.closedBall 0 1)ᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one).mpr h_exp2).const_mul M
    refine (hdom_compl.congr_set_ae hae_set.symm).mono' haes.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx_ge : 1 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx
    have hx_norm : ‖(x, e1Vec hn0)‖ = ‖x‖ := by
      rw [Prod.norm_def, norm_e1Vec hn0, max_eq_left hx_ge]
    have hK_le : K x (e1Vec hn0) ≤ M * ‖x‖ ^ (-(n : ℝ)) := by
      have h := @kernel_le_sphere_bound n K hK M hM x (e1Vec hn0) fun h0 ↦ by
        have : x = 0 := congr_arg Prod.fst h0; rw [this, norm_zero] at hx_ge; linarith
      rwa [hx_norm] at h
    change ‖K x (e1Vec hn0) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1)))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hK.nonneg x _) (Real.rpow_nonneg (norm_nonneg x) _))]
    exact (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (norm_nonneg x) _)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hx_ge)])

/-- Nonnegativity of `steinWeissConst`. -/
theorem steinWeissConst_nonneg (n : ℕ) (p : ℝ)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    0 ≤ steinWeissConst n p K := by
  by_cases hn : 0 < n
  · rw [steinWeissConst_def hn]
    exact integral_nonneg fun x ↦ mul_nonneg (hK.nonneg x _) (Real.rpow_nonneg (norm_nonneg x) _)
  · simp [steinWeissConst, hn]

/-! ### Dimension-Guard Counterexample in `n = 1` and Non-Vacuity in `2 ≤ n` -/

/-- Counterexample kernel in dimension `n = 1`: nonnegative, continuous away from `(0, 0)`,
homogeneous of degree `-1`, and trivially `SO(1)`-invariant since `SO(1) = {1}`, yet
`K x e₁ = 0` for all `x` while `K x y > 0` for `x > 0` and `y < 0`. -/
@[expose] noncomputable def so1CounterexampleKernel (u v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max (u 0) 0 * max (-v 0) 0 * (u 0 ^ 2 + v 0 ^ 2) ^ (-(3 : ℝ) / 2)

/-- Unapplied definitional equality for `so1CounterexampleKernel`. -/
theorem so1CounterexampleKernel_def :
    so1CounterexampleKernel = fun u v : EuclideanSpace ℝ (Fin 1) ↦
      max (u 0) 0 * max (-v 0) 0 * (u 0 ^ 2 + v 0 ^ 2) ^ (-(3 : ℝ) / 2) := rfl

/-- Pointwise evaluation of `so1CounterexampleKernel`. -/
@[simp] theorem so1CounterexampleKernel_apply (u v : EuclideanSpace ℝ (Fin 1)) :
    so1CounterexampleKernel u v =
      max (u 0) 0 * max (-v 0) 0 * (u 0 ^ 2 + v 0 ^ 2) ^ (-(3 : ℝ) / 2) := rfl

/-- `so1CounterexampleKernel` satisfies all hypotheses of `IsSteinWeissKernel` in `n = 1`. -/
theorem isSteinWeissKernel_so1Counterexample : IsSteinWeissKernel so1CounterexampleKernel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v; simp only [so1CounterexampleKernel_apply]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      (Real.rpow_nonneg (by positivity) _)
  · intro p hp
    have hpos : 0 < p.1 0 ^ 2 + p.2 0 ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.2 0)]
      have h2 : p.2 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.2 0)]
      apply hp; ext i <;> (fin_cases i; assumption)
    exact ((by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        max (q.1 0) 0 * max (-q.2 0) 0).continuousAt.mul
      (ContinuousAt.rpow_const (by fun_prop) (Or.inl hpos.ne'))).continuousWithinAt
  · intro δ hδ u v
    simp only [so1CounterexampleKernel_apply, PiLp.smul_apply, smul_eq_mul]
    have hmax1 : max (δ * u 0) 0 = δ * max (u 0) 0 := by
      simpa [mul_zero] using (mul_max_of_nonneg (u 0) (0 : ℝ) hδ.le).symm
    have hmax2 : max (-(δ * v 0)) 0 = δ * max (-v 0) 0 := by
      rw [show -(δ * v 0) = δ * (-v 0) by ring]
      simpa [mul_zero] using (mul_max_of_nonneg (-v 0) (0 : ℝ) hδ.le).symm
    have hsq : (δ * u 0) ^ 2 + (δ * v 0) ^ 2 = δ ^ 2 * (u 0 ^ 2 + v 0 ^ 2) := by ring
    rw [hmax1, hmax2, hsq, Real.mul_rpow (sq_nonneg δ) (by positivity), ← Real.rpow_natCast δ 2,
      ← Real.rpow_mul hδ.le, show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = (-3 : ℝ) by norm_num]
    calc δ * max (u 0) 0 * (δ * max (-v 0) 0) *
          (δ ^ (-3 : ℝ) * (u 0 ^ 2 + v 0 ^ 2) ^ (-(3 : ℝ) / 2))
        = (δ ^ (1 : ℝ) * δ ^ (1 : ℝ) * δ ^ (-3 : ℝ)) *
            (max (u 0) 0 * max (-v 0) 0 * (u 0 ^ 2 + v 0 ^ 2) ^ (-(3 : ℝ) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = δ ^ (-(1 : ℕ) : ℝ) *
            (max (u 0) 0 * max (-v 0) 0 * (u 0 ^ 2 + v 0 ^ 2) ^ (-(3 : ℝ) / 2)) := by
          rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 2; norm_num
  · intro R u v
    have hR : R.1 = 1 := by
      ext i j; fin_cases i; fin_cases j
      have hdet : R.1.det = 1 := R.2.2; rw [Matrix.det_fin_one] at hdet; simpa using hdet
    simp [hR]

/-- For `n = 1` and `p = 2`, the formal Stein–Weiss constant of `so1CounterexampleKernel`
vanishes identically. -/
theorem steinWeissConst_so1Counterexample : steinWeissConst 1 2 so1CounterexampleKernel = 0 := by
  rw [steinWeissConst_eq_integral]
  have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      so1CounterexampleKernel x (EuclideanSpace.single 0 1) *
        ‖x‖ ^ (-(1 : ℕ) / ((2 : ℝ) / (2 - 1)))) = 0 := by
    ext x; simp [so1CounterexampleKernel_apply]
  rw [hzero]; exact integral_zero _ _

/-- In dimension `n = 1`, `so1CounterexampleKernel` violates the Stein–Weiss–Beckner bound:
`steinWeissConst 1 2 so1CounterexampleKernel = 0`, yet `steinWeissOp so1CounterexampleKernel f`
has strictly positive `L²` norm for `f = 1_{[-2, -1]}`. -/
theorem so1_counterexample_violates_bound :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := Set.indicator
        (Metric.closedBall (EuclideanSpace.single 0 (-3 / 2) : EuclideanSpace ℝ (Fin 1))
          (1 / 2)) 1
    MemLp f 2 volume ∧ 0 < eLpNorm (steinWeissOp so1CounterexampleKernel f) 2 volume := by
  intro f
  let S_y : Set (EuclideanSpace ℝ (Fin 1)) :=
    Metric.closedBall (EuclideanSpace.single 0 (-3 / 2) : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  let S_x : Set (EuclideanSpace ℝ (Fin 1)) :=
    Metric.closedBall (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  have hSy_meas : MeasurableSet S_y := measurableSet_closedBall
  have hSx_meas : MeasurableSet S_x := measurableSet_closedBall
  refine ⟨memLp_indicator_const 2 hSy_meas.nullMeasurableSet (1 : ℝ)
    (Or.inr measure_closedBall_lt_top.ne), ?_⟩
  have hSy_pos : 0 < volume.real S_y := ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  have hSx_pos : 0 < volume S_x :=
    (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  let c : ℝ := (4 / 125 : ℝ) * volume.real S_y
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ x ∈ S_x, c ≤ steinWeissOp so1CounterexampleKernel f x := by
    intro x hx
    have hx_dist : ‖x - EuclideanSpace.single 0 (1 : ℝ)‖ ≤ 1 / 2 := by
      simpa [S_x, mem_closedBall, dist_eq_norm] using hx
    have hx0_abs : |x 0 - 1| ≤ 1 / 2 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - EuclideanSpace.single 0 (1 : ℝ)) 0).trans hx_dist
    have hx_lo : 1 / 2 ≤ x 0 := by linarith [(abs_le.mp hx0_abs).1]
    have hx_hi : x 0 ≤ 3 / 2 := by linarith [(abs_le.mp hx0_abs).2]
    rw [steinWeissOp_apply, show (fun y ↦ so1CounterexampleKernel x y * f y) =
      S_y.indicator (fun y ↦ so1CounterexampleKernel x y) by ext y; simp [f, S_y, Set.indicator],
      integral_indicator hSy_meas]
    have hker_lo : ∀ y ∈ S_y, (4 / 125 : ℝ) ≤ so1CounterexampleKernel x y := by
      intro y hy
      have hy_dist : ‖y - EuclideanSpace.single 0 (-3 / 2 : ℝ)‖ ≤ 1 / 2 := by
        simpa [S_y, mem_closedBall, dist_eq_norm] using hy
      have hy0_abs : |y 0 - (-3 / 2)| ≤ 1 / 2 := by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (y - EuclideanSpace.single 0 (-3 / 2 : ℝ)) 0).trans hy_dist
      have hy_lo : -2 ≤ y 0 := by linarith [(abs_le.mp hy0_abs).1]
      have hy_hi : y 0 ≤ -1 := by linarith [(abs_le.mp hy0_abs).2]
      simp only [so1CounterexampleKernel_apply]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have hval : (25 / 4 : ℝ) ^ (-(3 : ℝ) / 2) = 8 / 125 := by
        rw [show (25 / 4 : ℝ) = (5 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast (5 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = (-3 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
        norm_num
      have hrpow_ge : 8 / 125 ≤ (x 0 ^ 2 + y 0 ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [← hval]; exact Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith) (by norm_num)
      have hprod : (1 / 2 : ℝ) * 1 ≤ x 0 * (-y 0) := by nlinarith
      nlinarith
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ so1CounterexampleKernel x y) :=
      isSteinWeissKernel_so1Counterexample.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun y ↦ by
          simp only [mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and]; intro hx0
          have : x 0 = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx0; linarith
    calc c = ∫ _ in S_y, (4 / 125 : ℝ) := by simp [c, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in S_y, so1CounterexampleKernel x y :=
        setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
          (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hSy_meas hker_lo
  have hmono : eLpNorm (S_x.indicator fun _ ↦ c) 2 volume ≤
      eLpNorm (steinWeissOp so1CounterexampleKernel f) 2 volume := by
    refine eLpNorm_mono_real (memLp_indicator_const (μ := volume) 2 hSx_meas.nullMeasurableSet c
      (Or.inr measure_closedBall_lt_top.ne)).aestronglyMeasurable fun x ↦ ?_
    by_cases hx : x ∈ S_x
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hc_pos.le]; exact hpt x hx
    · rw [Set.indicator_of_notMem hx, norm_zero, steinWeissOp_apply]
      exact integral_nonneg fun y ↦ mul_nonneg (isSteinWeissKernel_so1Counterexample.nonneg x y)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  rw [eLpNorm_indicator_const hSx_meas.nullMeasurableSet (by norm_num) (by norm_num)] at hmono
  exact (ENNReal.mul_pos (eNorm_ne_zero.mpr hc_pos.ne')
    (ENNReal.rpow_pos hSx_pos measure_closedBall_lt_top.ne).ne').trans_le hmono

/-- Explicit negation of the `L^2(\mathbb{R}^1)` Stein–Weiss–Beckner inequality (`main.tex:58`)
for `so1CounterexampleKernel` at `n = 1`: `so1CounterexampleKernel` satisfies all `n = 1`
hypotheses of `IsSteinWeissKernel`, yet violates `‖T f‖_{L^2} ≤ A ‖f‖_{L^2}`. -/
theorem not_steinWeiss_bound_one :
    ¬ ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ, MemLp f (ENNReal.ofReal 2) volume →
      eLpNorm (steinWeissOp so1CounterexampleKernel f) (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal (steinWeissConst 1 2 so1CounterexampleKernel) *
          eLpNorm f (ENNReal.ofReal 2) volume := by
  intro h
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := Set.indicator
    (Metric.closedBall (EuclideanSpace.single 0 (-3 / 2) : EuclideanSpace ℝ (Fin 1)) (1 / 2)) 1
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hcex : MemLp f 2 volume ∧ 0 < eLpNorm (steinWeissOp so1CounterexampleKernel f) 2 volume :=
    so1_counterexample_violates_bound
  have hmem : MemLp f (ENNReal.ofReal 2) volume := by rw [h2]; exact hcex.1
  have hle := h f hmem
  rw [steinWeissConst_so1Counterexample, ENNReal.ofReal_zero, zero_mul, h2] at hle
  exact (not_le_of_gt hcex.2) hle

/-! ### Special Orthogonal Group Action and Dual Kernel Symmetry -/

/-- Linear isometry of `EuclideanSpace ℝ (Fin n)` induced by `R ∈ SO(n)`. -/
@[expose] noncomputable def soEquiv {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv := {
      toFun := fun x ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ x))
      invFun := fun x ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ x))
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        ext i; change (R⁻¹.1.mulVec (R.1.mulVec (WithLp.ofLp x))) i = x.ofLp i
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
          Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext i; change (R.1.mulVec (R⁻¹.1.mulVec (WithLp.ofLp x))) i = x.ofLp i
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
          Matrix.one_mulVec] }
  norm_map' := fun x ↦ by
    have horth : Matrix.transpose R.1 * R.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self
        (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin n) ℝ)
    have hsq : ∀ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ ^ 2 = dotProduct (WithLp.ofLp v) (WithLp.ofLp v) := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, hsq]
    change dotProduct (R.1.mulVec (WithLp.ofLp x)) (R.1.mulVec (WithLp.ofLp x)) =
      dotProduct (WithLp.ofLp x) (WithLp.ofLp x)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]

/-- Pointwise evaluation of `soEquiv R`. -/
theorem soEquiv_apply {n : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : soEquiv R x =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (R.1.mulVec (EuclideanSpace.equiv (Fin n) ℝ x)) := rfl

/-- Multiplicative group action law for `soEquiv`. -/
theorem soEquiv_mul {n : ℕ}
    (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    soEquiv (R₁ * R₂) x = soEquiv R₁ (soEquiv R₂ x) := by
  ext i; change ((R₁.1 * R₂.1).mulVec (WithLp.ofLp x)) i =
    (R₁.1.mulVec (R₂.1.mulVec (WithLp.ofLp x))) i; rw [Matrix.mulVec_mulVec]

/-- Invariance of a Stein–Weiss kernel under `soEquiv R`. -/
theorem kernel_soEquiv {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    K (soEquiv R u) (soEquiv R v) = K u v := hK.so_inv R u v

/-- Joint continuity of the `SO(n)` action `(R, x) ↦ soEquiv R x`. -/
theorem continuous_soEquiv_act (n : ℕ) :
    Continuous (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      soEquiv p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  have hmat : Continuous (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ R.1) :=
    continuous_subtype_val
  have hsum : ∀ s : Finset (Fin n), Continuous
      (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∑ j ∈ s, p.1.1 i j * p.2.ofLp j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert j s hjs ih =>
      have hij : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hent : Continuous
          (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
            p.1.1 i j) := hij.comp (hmat.comp continuous_fst)
      have hvec : Continuous
          (fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
            p.2.ofLp j) :=
        (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
      simp_rw [Finset.sum_insert hjs]
      exact (hent.mul hvec).add ih
  exact hsum Finset.univ

/-- Transitivity of `SO(n)` on the unit sphere `S^{n-1}` for `2 ≤ n`. -/
theorem exists_soEquiv_e1_eq {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, soEquiv R (e1Vec (by omega)) = u := by
  have hn0 : 0 < n := by omega
  let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨e1Vec hn0, by simp [norm_e1Vec hn0]⟩
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨u, by simp [hu]⟩
  by_cases hy : y ≠ -b
  · exact ⟨TauCeti.sphereRotation b y,
      by ext i; exact congr_fun (TauCeti.sphereRotation_mulVec hy) i⟩
  · push Not at hy
    let e₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, hn⟩ 1
    let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨e₂, by simp [e₂]⟩
    have hzb : z ≠ -b := fun h ↦ by
      have h1 := congr_arg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (w : EuclideanSpace ℝ (Fin n)) ⟨1, hn⟩) h
      simp [z, e₂, b, e1Vec] at h1
    have hyz : y ≠ -z := fun h ↦ by
      rw [hy] at h
      have h1 := congr_arg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (w : EuclideanSpace ℝ (Fin n)) ⟨1, hn⟩) h
      simp [z, e₂, b, e1Vec] at h1
    refine ⟨TauCeti.sphereRotation z y * TauCeti.sphereRotation b z, ?_⟩
    rw [soEquiv_mul, show soEquiv (TauCeti.sphereRotation b z) (e1Vec hn0) = e₂ by
      ext i; exact congr_fun (TauCeti.sphereRotation_mulVec hzb) i]
    ext i; exact congr_fun (TauCeti.sphereRotation_mulVec hyz) i

/-- Polar decomposition `‖x‖ • soEquiv R e₁ = x` for nonzero `x` when `2 ≤ n`. -/
theorem exists_smul_soEquiv_e1_eq {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, ‖x‖ • soEquiv R (e1Vec (by omega)) = x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  obtain ⟨R, hR⟩ := exists_soEquiv_e1_eq hn hu; exact ⟨R, by rw [hR, smul_inv_smul₀ hr.ne']⟩

/-- Change of variables `y = r • soEquiv R z` in Lebesgue integrals over `ℝⁿ`. -/
theorem lintegral_eq_rpow_mul_lintegral_smul_soEquiv {n : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ y, g y = ENNReal.ofReal (r ^ n) * ∫⁻ z, g (r • soEquiv R z) := by
  have hrot : ∫⁻ z, g (r • soEquiv R z) = ∫⁻ w, g (r • w) :=
    (soEquiv R).measurePreserving.lintegral_comp_emb (soEquiv R).toHomeomorph.measurableEmbedding
      (fun w ↦ g (r • w))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
  rw [hrot, Measure.lintegral_comp_smul volume g hr.ne', hfin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n)), ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg
      hr.le n), mul_inv_cancel₀ (pow_ne_zero n hr.ne'), ENNReal.ofReal_one, one_mul]

private lemma rpow_dim_cancel {r : ℝ} (hr : 0 < r) (n : ℕ) : r ^ n * r ^ (-(n : ℝ)) = 1 := by
  rw [← Real.rpow_natCast r n, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]

private lemma rpow_neg_dim_div_conj {r : ℝ} (hr : 0 < r) (n : ℕ) {p : ℝ} (hp : 1 < p) :
    r ^ (-(n : ℝ) / (p / (p - 1))) * r ^ (-(n : ℝ) / p) = r ^ (-(n : ℝ)) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hinv : 1 / p + 1 / (p / (p - 1)) = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  rw [← Real.rpow_add hr]; congr 1
  calc -(n : ℝ) / (p / (p - 1)) + -(n : ℝ) / p = -(n : ℝ) * (1 / p + 1 / (p / (p - 1))) := by ring
    _ = -(n : ℝ) := by rw [hinv, mul_one]

private noncomputable def kernelZero {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ := if q = 0 then 0 else K q.1 q.2

private lemma measurable_kernelZero {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    Measurable (kernelZero K) := by
  let U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {0}ᶜ
  have hcont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ K q.1 q.2) U := by
    simpa [U, Set.compl_singleton_eq] using hK.continuousOn
  have heq : kernelZero K = U.piecewise (fun q ↦ K q.1 q.2) 0 := by
    ext q; by_cases hq : q = 0 <;> simp [kernelZero, U, hq]
  rw [heq]
  exact hcont.measurable_piecewise continuous_zero.continuousOn
    isClosed_singleton.isOpen_compl.measurableSet

private noncomputable def unitAnnulus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 2 \ Metric.closedBall 0 1

private lemma unitAnnulus_pos_lt_top {n : ℕ} (hn0 : 0 < n) :
    0 < ∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ))) ∧
      ∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ))) < ⊤ := by
  have : NeZero n := ⟨hn0.ne'⟩
  have hS_meas : MeasurableSet (unitAnnulus n) := measurableSet_ball.diff measurableSet_closedBall
  have hS_iff : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ unitAnnulus n ↔ 1 < ‖u‖ ∧ ‖u‖ < 2 :=
    fun u ↦ by simp [unitAnnulus, and_comm]
  refine ⟨?_, ?_⟩
  · have hopen : IsOpen (unitAnnulus n) := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hne : (unitAnnulus n).Nonempty := ⟨(3 / 2 : ℝ) • e1Vec hn0, by
      rw [hS_iff, norm_smul, norm_e1Vec hn0, mul_one, Real.norm_of_nonneg (by norm_num)]
      constructor <;> norm_num⟩
    have hle : ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) * volume (unitAnnulus n) ≤
        ∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ))) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      rw [hS_iff] at hu; exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hu.1) hu.2.le
        (neg_nonpos.mpr (Nat.cast_nonneg n))
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
      (hopen.measure_pos volume hne).ne').trans_le hle
  · have hle : ∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ))) ≤
        ∫⁻ _ in unitAnnulus n, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' hS_meas fun u hu ↦ ?_
      rw [hS_iff] at hu; exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
        hu.1.le (neg_nonpos.mpr (Nat.cast_nonneg n)))).trans_eq ENNReal.ofReal_one
    rw [setLIntegral_const, one_mul] at hle
    exact hle.trans_lt ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top)

private lemma lintegral_double_kernel_left {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    ∫⁻ x, ∫⁻ y, (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
      (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x =
      (∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) *
        ∫⁻ z, ENNReal.ofReal (K (e1Vec (by omega)) z * ‖z‖ ^ (-(n : ℝ) / p)) := by
  have hn0 : 0 < n := by omega
  have hS_meas : MeasurableSet (unitAnnulus n) := measurableSet_ball.diff measurableSet_closedBall
  have hinner : ∀ x, ∫⁻ y, (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
      (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x =
      (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) *
        ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p))) x := by
    intro x; by_cases hx : x ∈ unitAnnulus n
    · rw [Set.indicator_of_mem hx]
      have hr : 0 < ‖x‖ := zero_lt_one.trans (by simpa [unitAnnulus] using hx.2)
      have hx0 : x ≠ 0 := norm_pos_iff.mp hr
      obtain ⟨R, hR⟩ := exists_smul_soEquiv_e1_eq hn hx0
      calc ∫⁻ y, (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
              (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x
          = ∫⁻ y, ENNReal.ofReal
              (K x y * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p)) :=
            lintegral_congr fun y ↦ by
              simp only [hx, Set.indicator_of_mem, kernelZero, Prod.mk_eq_zero]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx0]
        _ = ENNReal.ofReal (‖x‖ ^ n) * ∫⁻ z, ENNReal.ofReal
              (K x (‖x‖ • soEquiv R z) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) *
                ‖‖x‖ • soEquiv R z‖ ^ (-(n : ℝ) / p)) :=
            lintegral_eq_rpow_mul_lintegral_smul_soEquiv R hr _
        _ = ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) *
              ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun z ↦ ?_
            have hK_sc : K x (‖x‖ • soEquiv R z) = ‖x‖ ^ (-(n : ℝ)) * K (e1Vec hn0) z := by
              rw [congr_arg (fun u ↦ K u (‖x‖ • soEquiv R z)) hR.symm, hK.homog hr,
                kernel_soEquiv hK R]
            have hnz : ‖‖x‖ • soEquiv R z‖ = ‖x‖ * ‖z‖ := by
              rw [norm_smul, Real.norm_of_nonneg hr.le, LinearIsometryEquiv.norm_map]
            rw [hK_sc, hnz, Real.mul_rpow hr.le (norm_nonneg z),
              ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
            congr 1; calc ‖x‖ ^ n * (‖x‖ ^ (-(n : ℝ)) * K (e1Vec hn0) z *
                    ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) *
                    (‖x‖ ^ (-(n : ℝ) / p) * ‖z‖ ^ (-(n : ℝ) / p)))
                = (‖x‖ ^ n * ‖x‖ ^ (-(n : ℝ))) *
                    (‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖x‖ ^ (-(n : ℝ) / p)) *
                    (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) := by ring
              _ = ‖x‖ ^ (-(n : ℝ)) * (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) := by
                  rw [rpow_dim_cancel hr n, rpow_neg_dim_div_conj hr n hp, one_mul]
    · simp [hx]
  simp_rw [hinner]
  rw [lintegral_indicator hS_meas,
    lintegral_mul_const'' _ (measurable_norm.pow_const _).ennreal_ofReal.aemeasurable, mul_comm]

private noncomputable def dualKernelIntegrand {n : ℕ} (hn0 : 0 < n) (p : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  {y : EuclideanSpace ℝ (Fin n) | ‖w‖ • y ∈ unitAnnulus n}.indicator
    (fun y ↦ ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) *
      ENNReal.ofReal (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1))))) y

private lemma measurable_dualKernelIntegrand {n : ℕ} (hn0 : 0 < n) (p : ℝ)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    Measurable (Function.uncurry (dualKernelIntegrand hn0 p K)) := by
  have hS_meas : MeasurableSet (unitAnnulus n) := measurableSet_ball.diff measurableSet_closedBall
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ‖q.1‖ • q.2 ∈ unitAnnulus n} :=
    hS_meas.preimage ((measurable_norm.comp measurable_fst).smul measurable_snd)
  have heq : Function.uncurry (dualKernelIntegrand hn0 p K) =
      {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ‖q.1‖ • q.2 ∈ unitAnnulus n}.indicator (fun q ↦ ENNReal.ofReal (‖q.2‖ ^ (-(n : ℝ))) *
          ENNReal.ofReal (kernelZero K (q.1, e1Vec hn0) *
            ‖q.1‖ ^ (-(n : ℝ) / (p / (p - 1))))) := by
    ext ⟨w, y⟩; by_cases hq : ‖w‖ • y ∈ unitAnnulus n
    · have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0, unitAnnulus] at hq
      simp only [Function.uncurry_apply_pair, dualKernelIntegrand, kernelZero,
        Set.mem_ofPred_eq, hq, Set.indicator_of_mem, Prod.mk_eq_zero]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hw0]
    · simp [dualKernelIntegrand, hq]
  rw [heq]; exact (((measurable_norm.comp measurable_snd).pow_const _).ennreal_ofReal.mul
    (((measurable_kernelZero hK).comp (measurable_fst.prodMk measurable_const)).mul
      ((measurable_norm.comp measurable_fst).pow_const _)).ennreal_ofReal).indicator hset

private lemma lintegral_dualKernelIntegrand_eq {n : ℕ} (hn0 : 0 < n) (p : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ∫⁻ y, dualKernelIntegrand hn0 p K w y =
      (∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) *
        ENNReal.ofReal (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
  have hS_meas : MeasurableSet (unitAnnulus n) := measurableSet_ball.diff measurableSet_closedBall
  have hws : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hset_eq : (fun y ↦ dualKernelIntegrand hn0 p K w y) =
      fun y ↦ (unitAnnulus n).indicator (fun u ↦ ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) (‖w‖ • y) *
        (ENNReal.ofReal (‖w‖ ^ n) *
          ENNReal.ofReal (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1))))) := by
    ext y; by_cases hy : ‖w‖ • y ∈ unitAnnulus n
    · simp only [dualKernelIntegrand, Set.mem_ofPred_eq, hy, Set.indicator_of_mem]
      rw [norm_smul, Real.norm_of_nonneg hws.le, Real.mul_rpow hws.le (norm_nonneg y),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg y) _),
        ← ENNReal.ofReal_mul (pow_nonneg hws.le n), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc ‖y‖ ^ (-(n : ℝ)) * (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1))))
          = (‖w‖ ^ n * ‖w‖ ^ (-(n : ℝ))) * ‖y‖ ^ (-(n : ℝ)) *
              (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
            rw [rpow_dim_cancel hws n, one_mul]
        _ = ‖w‖ ^ (-(n : ℝ)) * ‖y‖ ^ (-(n : ℝ)) *
              (‖w‖ ^ n * (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1))))) := by ring
    · simp [dualKernelIntegrand, hy]
  simp_rw [hset_eq]
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    Measure.lintegral_comp_smul volume _ hws.ne',
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by simp [finrank_euclideanSpace],
    abs_of_pos (inv_pos.mpr (pow_pos hws n)), mul_assoc, ← mul_assoc (∫⁻ _, _),
    mul_comm (∫⁻ _, _), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hws.le n)),
    inv_mul_cancel₀ (pow_ne_zero n hws.ne'), ENNReal.ofReal_one, one_mul,
    lintegral_indicator hS_meas]

private lemma lintegral_unitAnnulus_kernel_right_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∫⁻ x, (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
      (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x =
      ∫⁻ w, dualKernelIntegrand (by omega) p K w y := by
  have hn0 : 0 < n := by omega
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨Q, hQ⟩ := exists_smul_soEquiv_e1_eq hn hy
  rw [lintegral_eq_rpow_mul_lintegral_smul_soEquiv Q hr _,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w ↦ ?_
  have hnx : ‖‖y‖ • soEquiv Q w‖ = ‖w‖ * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, LinearIsometryEquiv.norm_map, mul_comm]
  have hnwy : ‖‖w‖ • y‖ = ‖w‖ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg w)]
  have hmem : ‖y‖ • soEquiv Q w ∈ unitAnnulus n ↔ ‖w‖ • y ∈ unitAnnulus n := by
    simp only [unitAnnulus, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hnx, hnwy]
  by_cases hw : ‖w‖ • y ∈ unitAnnulus n
  · have hxS : ‖y‖ • soEquiv Q w ∈ unitAnnulus n := hmem.mpr hw
    simp only [hxS, hw, Set.mem_ofPred_eq, Set.indicator_of_mem, kernelZero,
      dualKernelIntegrand, Prod.mk_eq_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy]
    have hK_sc : K (‖y‖ • soEquiv Q w) y = ‖y‖ ^ (-(n : ℝ)) * K w (e1Vec hn0) := by
      rw [congr_arg (fun u ↦ K (‖y‖ • soEquiv Q w) u) hQ.symm, hK.homog hr, kernel_soEquiv hK Q]
    rw [hK_sc, hnx, mul_comm ‖w‖ ‖y‖, Real.mul_rpow hr.le (norm_nonneg w),
      ← ENNReal.ofReal_mul (pow_nonneg hr.le n), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1; calc ‖y‖ ^ n * (‖y‖ ^ (-(n : ℝ)) * K w (e1Vec hn0) *
            (‖y‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) *
            ‖y‖ ^ (-(n : ℝ) / p))
        = (‖y‖ ^ n * ‖y‖ ^ (-(n : ℝ))) *
            (‖y‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p)) *
            (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by ring
      _ = ‖y‖ ^ (-(n : ℝ)) * (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
          rw [rpow_dim_cancel hr n, rpow_neg_dim_div_conj hr n hp, one_mul]
  · have hxNS : ‖y‖ • soEquiv Q w ∉ unitAnnulus n := fun h ↦ hw (hmem.mp h)
    simp [dualKernelIntegrand, hxNS, hw]

private lemma lintegral_double_kernel_right {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    ∫⁻ y, ∫⁻ x, (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
      (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x =
      (∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) *
        ∫⁻ w, ENNReal.ofReal (K w (e1Vec (by omega)) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hinner_y : (fun y ↦ ∫⁻ x, (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
      (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x)
      =ᵐ[volume] fun y ↦ ∫⁻ w, dualKernelIntegrand hn0 p K w y := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with y hy using lintegral_unitAnnulus_kernel_right_of_ne_zero hn hp hK hy
  have houter_w : (fun w ↦ ∫⁻ y, dualKernelIntegrand hn0 p K w y) =ᵐ[volume]
      fun w ↦ (∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) *
        ENNReal.ofReal (K w (e1Vec (by omega)) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with w hw using lintegral_dualKernelIntegrand_eq hn0 p K hw
  have hswap : ∫⁻ y, ∫⁻ w, dualKernelIntegrand hn0 p K w y =
      ∫⁻ w, ∫⁻ y, dualKernelIntegrand hn0 p K w y :=
    lintegral_lintegral_swap (f := fun y w ↦ dualKernelIntegrand hn0 p K w y)
      ((measurable_dualKernelIntegrand hn0 p hK).comp measurable_swap).aemeasurable
  let c₀ : ℝ≥0∞ := ∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))
  have hmul : ∫⁻ w, c₀ *
      ENNReal.ofReal (K w (e1Vec (by omega)) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) =
      c₀ * ∫⁻ w, ENNReal.ofReal (K w (e1Vec (by omega)) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) :=
    lintegral_const_mul' c₀ _ (unitAnnulus_pos_lt_top hn0).2.ne
  rw [lintegral_congr_ae hinner_y, hswap, lintegral_congr_ae houter_w, hmul]

private lemma lintegral_kernel_left_e1_eq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    ∫⁻ z, ENNReal.ofReal (K (e1Vec (by omega)) z * ‖z‖ ^ (-(n : ℝ) / p)) =
      ∫⁻ w, ENNReal.ofReal (K w (e1Vec (by omega)) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
  have hn0 : 0 < n := by omega
  have hS_meas : MeasurableSet (unitAnnulus n) := measurableSet_ball.diff measurableSet_closedBall
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x y ↦ (unitAnnulus n).indicator (fun x ↦ ENNReal.ofReal
      (kernelZero K (x, y) * ‖x‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖y‖ ^ (-(n : ℝ) / p))) x
  have hF_meas : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = (unitAnnulus n ×ˢ univ).indicator
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal
          (kernelZero K q * ‖q.1‖ ^ (-(n : ℝ) / (p / (p - 1))) * ‖q.2‖ ^ (-(n : ℝ) / p))) := by
      ext ⟨x, y⟩; by_cases hx : x ∈ unitAnnulus n <;> simp [F, hx]
    rw [heq]; exact (((measurable_kernelZero hK).mul
      ((measurable_norm.comp measurable_fst).pow_const _)).mul
      ((measurable_norm.comp measurable_snd).pow_const _)).ennreal_ofReal.indicator
      (hS_meas.prod MeasurableSet.univ)
  obtain ⟨hc₀_pos, hc₀_lt_top⟩ := unitAnnulus_pos_lt_top hn0
  have heq : (∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) *
        ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) =
      (∫⁻ u in unitAnnulus n, ENNReal.ofReal (‖u‖ ^ (-(n : ℝ)))) *
        ∫⁻ w, ENNReal.ofReal (K w (e1Vec hn0) * ‖w‖ ^ (-(n : ℝ) / (p / (p - 1)))) := by
    rw [← lintegral_double_kernel_left hn hp hK, ← lintegral_double_kernel_right hn hp hK,
      lintegral_lintegral_swap hF_meas.aemeasurable]
  exact (ENNReal.mul_right_inj hc₀_pos.ne' hc₀_lt_top.ne).mp heq

/-- Dual kernel integral identity equating `∫ K e₁ z ‖z‖^(-n/p)` to `steinWeissConst n p K`
when `2 ≤ n` and `1 < p`. -/
theorem lintegral_kernel_e1_right_eq_const {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K) :
    ∫⁻ z, ENNReal.ofReal (K (e1Vec (by omega)) z * ‖z‖ ^ (-(n : ℝ) / p)) =
      ENNReal.ofReal (steinWeissConst n p K) := by
  have hn0 : 0 < n := by omega
  rw [lintegral_kernel_left_e1_eq hn hp hK]; simp_rw [e1Vec_def hn0]
  rw [← ofReal_integral_eq_lintegral_ofReal (steinWeissConst_finite (by omega) hp hK)
    (Filter.Eventually.of_forall fun w ↦
      mul_nonneg (hK.nonneg w _) (Real.rpow_nonneg (norm_nonneg w) _)),
    steinWeissConst_def hn0]

/-! ### Non-Vacuity Instantiation in Dimension `n ≥ 2` -/

/-- Canonical radial Stein–Weiss kernel `(‖u‖^2 + ‖v‖^2)^(-n/2)` away from `(0, 0)`. -/
@[expose] noncomputable def steinWeissRadialKernel (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if u = 0 ∧ v = 0 then 0 else (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ (-(n : ℝ) / 2)

/-- Pointwise evaluation of `steinWeissRadialKernel` away from `(0, 0)`. -/
@[simp] theorem steinWeissRadialKernel_of_ne {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (h : (u, v) ≠ 0) :
    steinWeissRadialKernel n u v = (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ (-(n : ℝ) / 2) := by
  classical
  exact ite_eq_right_iff.mpr fun huv ↦ absurd (Prod.ext huv.1 huv.2) h

/-- `steinWeissRadialKernel n` satisfies `IsSteinWeissKernel` for every `n : ℕ`. -/
theorem isSteinWeissKernel_steinWeissRadialKernel (n : ℕ) :
    IsSteinWeissKernel (steinWeissRadialKernel n) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v; dsimp only [steinWeissRadialKernel]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (by positivity) _
  · intro p hp
    have hne : (p.1, p.2) ≠ 0 := hp
    have hpos : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : p.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
      have h2 : p.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
      exact hne (Prod.ext h1 h2)
    have hcont : ContinuousAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-(n : ℝ) / 2)) p :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl hpos.ne')
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (steinWeissRadialKernel_of_ne hne)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hp)] with q hq
    exact steinWeissRadialKernel_of_ne hq
  · intro δ hδ u v
    by_cases huv : (u, v) = 0
    · rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
      simp [steinWeissRadialKernel]
    · have hduv : (δ • u, δ • v) ≠ 0 := fun h ↦ huv (Prod.ext
        ((smul_eq_zero.mp (Prod.mk.inj h).1).resolve_left hδ.ne')
        ((smul_eq_zero.mp (Prod.mk.inj h).2).resolve_left hδ.ne'))
      rw [steinWeissRadialKernel_of_ne hduv, steinWeissRadialKernel_of_ne huv,
        norm_smul, norm_smul, Real.norm_of_nonneg hδ.le]
      have hsum : (δ * ‖u‖) ^ 2 + (δ * ‖v‖) ^ 2 = δ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      rw [hsum, Real.mul_rpow (sq_nonneg δ) (by positivity), ← Real.rpow_natCast δ 2,
        ← Real.rpow_mul hδ.le]
      congr 2; ring
  · intro R u v
    change steinWeissRadialKernel n (soEquiv R u) (soEquiv R v) = steinWeissRadialKernel n u v
    have heq : (soEquiv R u = 0 ∧ soEquiv R v = 0) ↔ (u = 0 ∧ v = 0) := by simp
    dsimp only [steinWeissRadialKernel]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- Joint non-vacuity check in `n = 2, p = 2`: `steinWeissRadialKernel 2` satisfies all
hypotheses of Theorem 1 with strictly positive finite Stein–Weiss constant. -/
theorem steinWeissRadialKernel_nonvacuous_n2 :
    IsSteinWeissKernel (steinWeissRadialKernel 2) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        steinWeissRadialKernel 2 x (EuclideanSpace.single 0 1) *
          ‖x‖ ^ (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1)))) volume ∧
      0 < steinWeissConst 2 2 (steinWeissRadialKernel 2) := by
  have hK := isSteinWeissKernel_steinWeissRadialKernel 2
  have hint := steinWeissConst_finite (by decide : 1 ≤ 2) (by norm_num : (1 : ℝ) < 2) hK
  refine ⟨hK, hint, ?_⟩
  rw [steinWeissConst_eq_integral]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (e1Vec (by decide : 0 < 2)) (1 / 2)
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_pos : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩).ne'
    measure_ball_lt_top.ne
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ steinWeissRadialKernel 2 x (EuclideanSpace.single 0 1) *
        ‖x‖ ^ (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1))) := fun x ↦
    mul_nonneg (hK.nonneg x _) (Real.rpow_nonneg (norm_nonneg x) _)
  have hlo : ∀ x ∈ B, (4 / 39 : ℝ) ≤
      steinWeissRadialKernel 2 x (EuclideanSpace.single 0 1) *
        ‖x‖ ^ (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1))) := by
    intro x hx
    have hx_dist : ‖x - e1Vec (by decide : 0 < 2)‖ < 1 / 2 := by
      simpa [B, mem_ball, dist_eq_norm] using hx
    have hx_lo : 1 / 2 < ‖x‖ := by
      have := norm_sub_norm_le (e1Vec (by decide : 0 < 2)) x
      rw [norm_e1Vec, norm_sub_rev] at this; linarith
    have hx_hi : ‖x‖ < 3 / 2 := by
      have := norm_le_norm_add_norm_sub' x (e1Vec (by decide : 0 < 2))
      rw [norm_e1Vec] at this; linarith
    have he1_ne : (x, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
      intro h0; have hx0 : x = 0 := congr_arg Prod.fst h0; rw [hx0, norm_zero] at hx_lo; linarith
    rw [steinWeissRadialKernel_of_ne he1_ne,
      show (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1))) = -1 by norm_num,
      show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
      show (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
        e1Vec (by decide : 0 < 2) from rfl, norm_e1Vec, one_pow]
    have hden1 : 0 < ‖x‖ ^ 2 + 1 := by positivity
    have hden1_le : ‖x‖ ^ 2 + 1 ≤ 13 / 4 := by nlinarith
    have hinv1 : (4 / 13 : ℝ) ≤ (‖x‖ ^ 2 + 1)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hden1]; linarith
    have hinv2 : (2 / 3 : ℝ) ≤ ‖x‖⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; linarith
    calc (4 / 39 : ℝ) ≤ (4 / 13 : ℝ) * (2 / 3 : ℝ) := by norm_num
      _ ≤ (‖x‖ ^ 2 + 1)⁻¹ * ‖x‖⁻¹ := mul_le_mul hinv1 hinv2 (by norm_num) (by positivity)
  have hint_B : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      steinWeissRadialKernel 2 x (EuclideanSpace.single 0 1) *
        ‖x‖ ^ (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1)))) B volume := hint.integrableOn
  calc (0 : ℝ) < (4 / 39 : ℝ) * volume.real B := by positivity
    _ = ∫ _ in B, (4 / 39 : ℝ) := by simp [Measure.real, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in B, steinWeissRadialKernel 2 x (EuclideanSpace.single 0 1) *
          ‖x‖ ^ (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1))) :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_B hB_meas hlo
    _ ≤ ∫ x, steinWeissRadialKernel 2 x (EuclideanSpace.single 0 1) *
          ‖x‖ ^ (-(2 : ℝ) / ((2 : ℝ) / ((2 : ℝ) - 1))) :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)

end
end Papers.arxiv_2304_08755

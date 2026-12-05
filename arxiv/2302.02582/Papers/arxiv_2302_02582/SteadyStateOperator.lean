module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.PDE.IntervalNeumann.ResolventSpectral
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Papers.arxiv_2302_02582.Defs
public import Papers.arxiv_2302_02582.HomogeneousStability

import PaperLib.Analysis.Fourier.CosineSeries
import PaperLib.Analysis.PDE.IntervalNeumann.Resolvent
import PaperLib.Dynamics.FixedPoints.LinearizationIndex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Stationary Neumann Fixed-Point Operator, Linearization, and Spectral Index (§3.3.2)

This module sets up the Banach-space fixed-point framework on `C([0, L], ℝ) × C([0, L], ℝ)`
used in §3.3.2 (`main.tex` lines 590–613) of Subrata Dey, S Ghorai, and Malay Banerjee,
*Analytical detection of stationary and dynamic patterns in a prey-predator model with reproductive
Allee effect in prey growth* (`arXiv:2302.02582v1`).

## Main declarations

* Banach space, cone, box & compact operator: `SteadyStateSpace`, `positiveSteadyStateCone`,
  `mem_positiveSteadyStateCone_iff`, `steadyStateBox`, `mem_steadyStateBox_iff`,
  `constSteadyState`, `constSteadyState_def`, `constSteadyState_fst`, `constSteadyState_snd`,
  `steadyStateCompactMap`, `steadyStateCompactMap_apply`, `steadyStateOperator`,
  `steadyStateOperator_apply`, `isOpen_positiveSteadyStateCone`, `isOpen_steadyStateBox`,
  `isBounded_steadyStateBox`, `continuous_steadyStateCompactMap`,
  `continuousOn_steadyStateCompactMap_positiveCone`,
  `isCompact_closure_image_steadyStateCompactMap_bounded`,
  `isCompactAdmissibleHomotopyOn_steadyStateCompactMap`.
* Fixed-point equivalence, linearization & modal projection index:
  `fixedPoint_steadyStateCompactMap_iff`,
  `fixedPoint_steadyStateCompactMap_one_iff_isNeumannSteadyState`,
  `equilibriumJacobian_entry_zero_zero_vs_coexistenceJacA10`, `steadyStateLinearMap`,
  `steadyStateLinearMap_apply`, `hasFDerivAt_steadyStateCompactMap_const`, `modalCosProj`,
  `steadyStateLinearMap_norm_rem_lt`, `steadyStateLinearMap_index_sign_det`.
-/

public section

open Filter MeasureTheory Metric Real Set Topology intervalIntegral
open scoped ContDiff Interval

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Banach-Space Operator Formulation and Positive Cone / Persistence Box -/

/-- Banach space `C([0, L], ℝ) × C([0, L], ℝ)` for the stationary Neumann operator (`main.tex`,
line 592). -/
abbrev SteadyStateSpace (L : ℝ) : Type := C(Icc 0 L, ℝ) × C(Icc 0 L, ℝ)

/-- Open positive cone `𝒲⁺ = { (u, v) ∈ SteadyStateSpace L | ∀ x ∈ [0, L], 0 < u x ∧ 0 < v x }`
(`main.tex`, line 593). -/
def positiveSteadyStateCone (L : ℝ) : Set (SteadyStateSpace L) :=
  {W : SteadyStateSpace L | ∀ x : Icc 0 L, 0 < W.1 x ∧ 0 < W.2 x}

/-- Membership characterization for `positiveSteadyStateCone`. -/
@[simp]
theorem mem_positiveSteadyStateCone_iff (L : ℝ) (W : SteadyStateSpace L) :
    W ∈ positiveSteadyStateCone L ↔ ∀ x : Icc 0 L, 0 < W.1 x ∧ 0 < W.2 x := Iff.rfl

/-- Open bounded persistence box `𝔹(M̃) = { (u, v) | M̃⁻¹ < u, v < M̃ }` on `[0, L]` (`main.tex`,
line 668). -/
def steadyStateBox (L M : ℝ) : Set (SteadyStateSpace L) :=
  {W : SteadyStateSpace L | ∀ x : Icc 0 L, M⁻¹ < W.1 x ∧ W.1 x < M ∧ M⁻¹ < W.2 x ∧ W.2 x < M}

/-- Membership characterization for `steadyStateBox`. -/
@[simp]
theorem mem_steadyStateBox_iff (L M : ℝ) (W : SteadyStateSpace L) :
    W ∈ steadyStateBox L M ↔
      ∀ x : Icc 0 L, M⁻¹ < W.1 x ∧ W.1 x < M ∧ M⁻¹ < W.2 x ∧ W.2 x < M := Iff.rfl

/-- Constant spatial profile `(x ↦ u₀, x ↦ v₀)` in `SteadyStateSpace L`. -/
def constSteadyState (L u₀ v₀ : ℝ) : SteadyStateSpace L :=
  (ContinuousMap.const (Icc 0 L) u₀, ContinuousMap.const (Icc 0 L) v₀)

/-- Definitional unfolding of `constSteadyState`. -/
theorem constSteadyState_def (L u₀ v₀ : ℝ) :
    constSteadyState L u₀ v₀ =
      (ContinuousMap.const (Icc 0 L) u₀, ContinuousMap.const (Icc 0 L) v₀) := by rfl

/-- First coordinate of `constSteadyState`. -/
@[simp]
theorem constSteadyState_fst (L u₀ v₀ : ℝ) :
    (constSteadyState L u₀ v₀).1 = ContinuousMap.const (Icc 0 L) u₀ := by rfl

/-- Second coordinate of `constSteadyState`. -/
@[simp]
theorem constSteadyState_snd (L u₀ v₀ : ℝ) :
    (constSteadyState L u₀ v₀).2 = ContinuousMap.const (Icc 0 L) v₀ := by rfl

private lemma clamp_denom_ne_zero (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (p : ℝ × ℝ) :
    α + max 0 p.1 + β * max 0 p.2 ≠ 0 := by
  linarith [le_max_left (0 : ℝ) p.1, mul_nonneg hβ.le (le_max_left (0 : ℝ) p.2)]

private noncomputable def clampedF₁ (σ η α β L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (W : SteadyStateSpace L) : C(Icc 0 L, ℝ) :=
  ⟨fun x ↦ (σ * (W.1 x) ^ 2 * (1 - W.1 x) - η * W.1 x) -
      W.1 x * W.2 x / (α + max 0 (W.1 x) + β * max 0 (W.2 x)),
    (((continuous_const.mul (W.1.continuous.pow 2)).mul
      (continuous_const.sub W.1.continuous)).sub (continuous_const.mul W.1.continuous)).sub
        ((W.1.continuous.mul W.2.continuous).div
          ((continuous_const.add (continuous_const.max W.1.continuous)).add
            (continuous_const.mul (continuous_const.max W.2.continuous)))
          fun x ↦ clamp_denom_ne_zero α β hα hβ (W.1 x, W.2 x))⟩

private noncomputable def clampedF₂ (α β γ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (W : SteadyStateSpace L) : C(Icc 0 L, ℝ) :=
  ⟨fun x ↦ γ * W.1 x * W.2 x / (α + max 0 (W.1 x) + β * max 0 (W.2 x)) - W.2 x,
    (((continuous_const.mul W.1.continuous).mul W.2.continuous).div
      ((continuous_const.add (continuous_const.max W.1.continuous)).add
        (continuous_const.mul (continuous_const.max W.2.continuous)))
      fun x ↦ clamp_denom_ne_zero α β hα hβ (W.1 x, W.2 x)).sub W.2.continuous⟩

private noncomputable def steadyStateRHS₁ (σ η α β d₁ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (W : SteadyStateSpace L) : C(Icc 0 L, ℝ) :=
  d₁⁻¹ • clampedF₁ σ η α β L hα hβ W + W.1

private noncomputable def steadyStateRHS₂ (α β γ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (W : SteadyStateSpace L) : C(Icc 0 L, ℝ) :=
  d₂⁻¹ • clampedF₂ α β γ L hα hβ W + W.2

private lemma steadyStateRHS₁_apply_of_nonneg (σ η α β d₁ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    {W : SteadyStateSpace L} {x : Icc 0 L} (hu : 0 ≤ W.1 x) (hv : 0 ≤ W.2 x) :
    steadyStateRHS₁ σ η α β d₁ L hα hβ W x =
      d₁⁻¹ * reactionF₁ σ η α β (W.1 x) (W.2 x) + W.1 x := by
  simp only [steadyStateRHS₁, clampedF₁, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, reactionF₁_apply, max_eq_right hu, max_eq_right hv]

private lemma steadyStateRHS₂_apply_of_nonneg (α β γ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    {W : SteadyStateSpace L} {x : Icc 0 L} (hu : 0 ≤ W.1 x) (hv : 0 ≤ W.2 x) :
    steadyStateRHS₂ α β γ d₂ L hα hβ W x =
      d₂⁻¹ * reactionF₂ α β γ (W.1 x) (W.2 x) + W.2 x := by
  simp only [steadyStateRHS₂, clampedF₂, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, reactionF₂_apply, max_eq_right hu, max_eq_right hv]

/-- Compact fixed-point map `W ↦ (I - d²/dx²)⁻¹(diag(d₁⁻¹, d₂⁻¹) F(W) + W)` on
`SteadyStateSpace L` (`main.tex`, line 603). Outside the nonnegative cone the denominator is
totalized via `max 0 ·` while agreeing identically with `reactionF₁, reactionF₂` on all
nonnegative pairs `(u, v)`. -/
def steadyStateCompactMap (σ η α β γ d₁ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (W : SteadyStateSpace L) : SteadyStateSpace L :=
  (PDE.neumannResolventCLM L hL (steadyStateRHS₁ σ η α β d₁ L hα hβ W),
   PDE.neumannResolventCLM L hL (steadyStateRHS₂ α β γ d₂ L hα hβ W))

/-- Evaluation of `steadyStateCompactMap` on any nonnegative spatial profile
`∀ x, 0 ≤ W.1 x ∧ 0 ≤ W.2 x`. -/
theorem steadyStateCompactMap_apply (σ η α β γ d₁ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) {W : SteadyStateSpace L} (hW : ∀ x : Icc 0 L, 0 ≤ W.1 x ∧ 0 ≤ W.2 x)
    (x : Icc 0 L) :
    (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W).1 x =
        PDE.intervalNeumannResolvent L
          (Set.IccExtend hL.le fun y : Icc 0 L ↦
            d₁⁻¹ * reactionF₁ σ η α β (W.1 y) (W.2 y) + W.1 y) x.1 ∧
      (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W).2 x =
        PDE.intervalNeumannResolvent L
          (Set.IccExtend hL.le fun y : Icc 0 L ↦
            d₂⁻¹ * reactionF₂ α β γ (W.1 y) (W.2 y) + W.2 y) x.1 := by
  constructor <;>
    (rw [steadyStateCompactMap, PDE.neumannResolventCLM_apply,
      PDE.intervalNeumannResolvent_def, PDE.intervalNeumannResolvent_def]
     refine intervalIntegral.integral_congr fun s hs ↦ ?_
     rw [uIcc_of_le hL.le] at hs
     rw [Set.IccExtend_of_mem hL.le _ hs, Set.IccExtend_of_mem hL.le _ hs]; congr 1)
  · exact steadyStateRHS₁_apply_of_nonneg σ η α β d₁ L hα hβ (hW ⟨s, hs⟩).1 (hW ⟨s, hs⟩).2
  · exact steadyStateRHS₂_apply_of_nonneg α β γ d₂ L hα hβ (hW ⟨s, hs⟩).1 (hW ⟨s, hs⟩).2

/-- Leray–Schauder operator `𝒯(W) = W - steadyStateCompactMap(W)` (`main.tex`, line 603). -/
def steadyStateOperator (σ η α β γ d₁ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (W : SteadyStateSpace L) : SteadyStateSpace L :=
  W - steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W

/-- Pointwise evaluation of `steadyStateOperator`. -/
theorem steadyStateOperator_apply (σ η α β γ d₁ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (W : SteadyStateSpace L) :
    steadyStateOperator σ η α β γ d₁ d₂ L hα hβ hL W =
      W - steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W := by rfl

private lemma coe_sub_lt_of_dist_lt {L ε : ℝ} {V W : SteadyStateSpace L}
    (hV : dist V W < ε) (x : Icc 0 L) : |V.1 x - W.1 x| < ε ∧ |V.2 x - W.2 x| < ε := by
  rw [Prod.dist_eq, max_lt_iff] at hV
  exact ⟨(Real.norm_eq_abs _ ▸ (V.1 - W.1).norm_coe_le_norm x).trans_lt
      (dist_eq_norm V.1 W.1 ▸ hV.1),
    (Real.norm_eq_abs _ ▸ (V.2 - W.2).norm_coe_le_norm x).trans_lt
      (dist_eq_norm V.2 W.2 ▸ hV.2)⟩

/-- `positiveSteadyStateCone L` is open in `SteadyStateSpace L` (`main.tex`, line 593). -/
theorem isOpen_positiveSteadyStateCone (L : ℝ) : IsOpen (positiveSteadyStateCone L) := by
  rw [Metric.isOpen_iff]; intro W hW
  by_cases hL : 0 ≤ L
  · have hne : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, left_mem_Icc.mpr hL⟩⟩
    obtain ⟨x₀, _, hx₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (W.1.continuous.min W.2.continuous).continuousOn
    refine ⟨min (W.1 x₀) (W.2 x₀), lt_min (hW x₀).1 (hW x₀).2, fun V hV x ↦ ?_⟩
    obtain ⟨h1, h2⟩ := coe_sub_lt_of_dist_lt hV x
    have hm : min (W.1 x₀) (W.2 x₀) ≤ min (W.1 x) (W.2 x) := hx₀_min (mem_univ x)
    exact ⟨by linarith [(abs_lt.mp h1).1, le_trans hm (min_le_left _ _)],
      by linarith [(abs_lt.mp h2).1, le_trans hm (min_le_right _ _)]⟩
  · have hemp : IsEmpty (Icc (0 : ℝ) L) := ⟨fun x ↦ hL (x.2.1.trans x.2.2)⟩
    exact ⟨1, one_pos, fun _ _ x ↦ hemp.elim x⟩

/-- `steadyStateBox L M` is open in `SteadyStateSpace L` (`main.tex`, line 668). -/
theorem isOpen_steadyStateBox (L M : ℝ) : IsOpen (steadyStateBox L M) := by
  rw [Metric.isOpen_iff]; intro W hW
  by_cases hL : 0 ≤ L
  · have hne : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, left_mem_Icc.mpr hL⟩⟩
    let φ : Icc 0 L → ℝ := fun x ↦
      min (min (W.1 x - M⁻¹) (M - W.1 x)) (min (W.2 x - M⁻¹) (M - W.2 x))
    have hcont : Continuous φ :=
      ((W.1.continuous.sub continuous_const).min (continuous_const.sub W.1.continuous)).min
        ((W.2.continuous.sub continuous_const).min (continuous_const.sub W.2.continuous))
    obtain ⟨x₀, _, hx₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hφ0 : 0 < φ x₀ := by
      have hx := hW x₀
      exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    refine ⟨φ x₀, hφ0, fun V hV x ↦ ?_⟩
    obtain ⟨h1, h2⟩ := coe_sub_lt_of_dist_lt hV x
    have hm := hx₀_min (mem_univ x)
    have hle1 : φ x₀ ≤ W.1 x - M⁻¹ := hm.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hle2 : φ x₀ ≤ M - W.1 x := hm.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hle3 : φ x₀ ≤ W.2 x - M⁻¹ := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hle4 : φ x₀ ≤ M - W.2 x := hm.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2],
      by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
  · have hemp : IsEmpty (Icc (0 : ℝ) L) := ⟨fun x ↦ hL (x.2.1.trans x.2.2)⟩
    exact ⟨1, one_pos, fun _ _ x ↦ hemp.elim x⟩

/-- `steadyStateBox L M` is bounded in `SteadyStateSpace L` whenever `0 < M`. -/
theorem isBounded_steadyStateBox (L : ℝ) {M : ℝ} (hM : 0 < M) :
    Bornology.IsBounded (steadyStateBox L M) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : SteadyStateSpace L)]
  refine ⟨M, fun W hW ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  refine ⟨(ContinuousMap.norm_le _ hM.le).mpr fun x ↦ ?_,
    (ContinuousMap.norm_le _ hM.le).mpr fun x ↦ ?_⟩ <;> rw [Real.norm_eq_abs, abs_le]
  · exact ⟨by linarith [(hW x).1], (hW x).2.1.le⟩
  · exact ⟨by linarith [(hW x).2.2.1], (hW x).2.2.2.le⟩

private noncomputable def pairEquiv (L : ℝ) : SteadyStateSpace L ≃L[ℝ] C(Icc 0 L, ℝ × ℝ) where
  toFun := fun W ↦ W.1.prodMk W.2
  invFun := fun f ↦ (⟨fun x ↦ (f x).1, continuous_fst.comp f.continuous⟩,
    ⟨fun x ↦ (f x).2, continuous_snd.comp f.continuous⟩)
  left_inv := fun _ ↦ by ext x <;> rfl
  right_inv := fun _ ↦ by ext x <;> rfl
  map_add' := fun _ _ ↦ by ext x <;> rfl
  map_smul' := fun _ _ ↦ by ext x <;> rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]; intro W ε hε; refine ⟨ε, hε, fun V hV ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]; intro x
    obtain ⟨h1, h2⟩ := coe_sub_lt_of_dist_lt hV x
    rw [ContinuousMap.prod_eval, ContinuousMap.prod_eval, Prod.dist_eq, max_lt_iff]
    exact ⟨(Real.dist_eq _ _).trans_lt h1, (Real.dist_eq _ _).trans_lt h2⟩
  continuous_invFun := by
    rw [Metric.continuous_iff]; intro f ε hε; refine ⟨ε, hε, fun g hg ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff]; rw [ContinuousMap.dist_lt_iff hε] at hg
    refine ⟨(ContinuousMap.dist_lt_iff hε).mpr fun x ↦ ?_,
      (ContinuousMap.dist_lt_iff hε).mpr fun x ↦ ?_⟩
    · have hgx := hg x; rw [Prod.dist_eq, max_lt_iff] at hgx; exact hgx.1
    · have hgx := hg x; rw [Prod.dist_eq, max_lt_iff] at hgx; exact hgx.2

private lemma continuous_clampedF (σ η α β γ L : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Continuous (clampedF₁ σ η α β L hα hβ) ∧ Continuous (clampedF₂ α β γ L hα hβ) := by
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ (σ * p.1 ^ 2 * (1 - p.1) - η * p.1) -
    p.1 * p.2 / (α + max 0 p.1 + β * max 0 p.2)
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ γ * p.1 * p.2 / (α + max 0 p.1 + β * max 0 p.2) - p.2
  have hf₁_cont : Continuous f₁ :=
    (((continuous_const.mul (continuous_fst.pow 2)).mul
      (continuous_const.sub continuous_fst)).sub (continuous_const.mul continuous_fst)).sub
        ((continuous_fst.mul continuous_snd).div
          ((continuous_const.add (continuous_const.max continuous_fst)).add
            (continuous_const.mul (continuous_const.max continuous_snd)))
          (clamp_denom_ne_zero α β hα hβ))
  have hf₂_cont : Continuous f₂ :=
    (((continuous_const.mul continuous_fst).mul continuous_snd).div
      ((continuous_const.add (continuous_const.max continuous_fst)).add
        (continuous_const.mul (continuous_const.max continuous_snd)))
      (clamp_denom_ne_zero α β hα hβ)).sub continuous_snd
  refine ⟨((ContinuousMap.continuous_postcomp ⟨f₁, hf₁_cont⟩).comp
      (pairEquiv L).continuous).congr fun W ↦ by ext x; rfl,
    ((ContinuousMap.continuous_postcomp ⟨f₂, hf₂_cont⟩).comp
      (pairEquiv L).continuous).congr fun W ↦ by ext x; rfl⟩

private lemma isBounded_clampedF_image (σ η α β γ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    {s : Set (SteadyStateSpace L)} (hs : Bornology.IsBounded s) :
    ∃ R₀ C₁ C₂ : ℝ, 0 ≤ R₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ W ∈ s, ‖W‖ ≤ R₀ ∧ ‖clampedF₁ σ η α β L hα hβ W‖ ≤ C₁ ∧
        ‖clampedF₂ α β γ L hα hβ W‖ ≤ C₂ := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : SteadyStateSpace L)
  set R₀ : ℝ := max R 0; have hR₀_nn : 0 ≤ R₀ := le_max_right _ _
  let C₁ : ℝ := |σ| * R₀ ^ 2 * (1 + R₀) + |η| * R₀ + R₀ ^ 2 / α
  let C₂ : ℝ := |γ| * R₀ ^ 2 / α + R₀
  refine ⟨R₀, C₁, C₂, hR₀_nn, by positivity, by positivity, fun W hWs ↦ ?_⟩
  have hWn := mem_closedBall_zero_iff.mp (hR hWs)
  have hWR₀ : ‖W‖ ≤ R₀ := hWn.trans (le_max_left _ _)
  rw [Prod.norm_def, max_le_iff] at hWn
  have hpt : ∀ x : Icc 0 L, |W.1 x| ≤ R₀ ∧ |W.2 x| ≤ R₀ ∧
      α ≤ α + max 0 (W.1 x) + β * max 0 (W.2 x) := fun x ↦
    ⟨(Real.norm_eq_abs _ ▸ W.1.norm_coe_le_norm x).trans (hWn.1.trans (le_max_left _ _)),
     (Real.norm_eq_abs _ ▸ W.2.norm_coe_le_norm x).trans (hWn.2.trans (le_max_left _ _)),
     by linarith [le_max_left (0 : ℝ) (W.1 x), mul_nonneg hβ.le (le_max_left (0 : ℝ) (W.2 x))]⟩
  refine ⟨hWR₀, (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_,
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_⟩
  · obtain ⟨hu, hv, hden⟩ := hpt x
    have hfrac : |W.1 x * W.2 x / (α + max 0 (W.1 x) + β * max 0 (W.2 x))| ≤ R₀ ^ 2 / α := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hα hden), abs_mul]
      exact div_le_div₀ (by positivity) (by rw [sq]; exact mul_le_mul hu hv (abs_nonneg _) hR₀_nn)
        hα hden
    have h1u : |1 - W.1 x| ≤ 1 + R₀ :=
      (abs_sub 1 (W.1 x)).trans (by rw [abs_one]; exact add_le_add_right hu 1)
    have hpoly : |σ * W.1 x ^ 2 * (1 - W.1 x) - η * W.1 x| ≤
        |σ| * R₀ ^ 2 * (1 + R₀) + |η| * R₀ :=
      calc |σ * W.1 x ^ 2 * (1 - W.1 x) - η * W.1 x|
          ≤ |σ * W.1 x ^ 2 * (1 - W.1 x)| + |η * W.1 x| := abs_sub _ _
        _ = |σ| * |W.1 x| ^ 2 * |1 - W.1 x| + |η| * |W.1 x| := by simp only [abs_mul, abs_pow]
        _ ≤ |σ| * R₀ ^ 2 * (1 + R₀) + |η| * R₀ := by gcongr
    change |(σ * W.1 x ^ 2 * (1 - W.1 x) - η * W.1 x) -
        W.1 x * W.2 x / (α + max 0 (W.1 x) + β * max 0 (W.2 x))| ≤ C₁
    exact (abs_sub _ _).trans (add_le_add hpoly hfrac)
  · obtain ⟨hu, hv, hden⟩ := hpt x
    have hfrac : |γ * W.1 x * W.2 x / (α + max 0 (W.1 x) + β * max 0 (W.2 x))| ≤
        |γ| * R₀ ^ 2 / α := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hα hden), abs_mul, abs_mul, mul_assoc, sq]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (mul_le_mul hu hv (abs_nonneg _) hR₀_nn) (abs_nonneg γ)) hα hden
    change |γ * W.1 x * W.2 x / (α + max 0 (W.1 x) + β * max 0 (W.2 x)) - W.2 x| ≤ C₂
    exact (abs_sub _ _).trans (add_le_add hfrac hv)

/-- Continuity of `steadyStateCompactMap` on the entire space `SteadyStateSpace L` (hence on
`positiveSteadyStateCone L` and any bounded subset). -/
theorem continuous_steadyStateCompactMap (σ η α β γ d₁ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) : Continuous (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL) := by
  obtain ⟨hc₁, hc₂⟩ := continuous_clampedF σ η α β γ L hα hβ
  have hrhs₁ : Continuous (steadyStateRHS₁ σ η α β d₁ L hα hβ) :=
    ((continuous_const_smul d₁⁻¹).comp hc₁).add continuous_fst
  have hrhs₂ : Continuous (steadyStateRHS₂ α β γ d₂ L hα hβ) :=
    ((continuous_const_smul d₂⁻¹).comp hc₂).add continuous_snd
  exact ((PDE.neumannResolventCLM L hL).continuous.comp hrhs₁).prodMk
    ((PDE.neumannResolventCLM L hL).continuous.comp hrhs₂)

/-- Continuity of `steadyStateCompactMap` on `positiveSteadyStateCone L`. -/
theorem continuousOn_steadyStateCompactMap_positiveCone (σ η α β γ d₁ d₂ L : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) :
    ContinuousOn (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL)
      (positiveSteadyStateCone L) :=
  (continuous_steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL).continuousOn

/-- Compactness of `steadyStateCompactMap` on any bounded set `s ⊆ SteadyStateSpace L`:
`closure (steadyStateCompactMap ... '' s)` is compact. -/
theorem isCompact_closure_image_steadyStateCompactMap_bounded (σ η α β γ d₁ d₂ L : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) {s : Set (SteadyStateSpace L)}
    (hs : Bornology.IsBounded s) :
    IsCompact (closure (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL '' s)) := by
  obtain ⟨R₀, C₁, C₂, _, _, _, hbd⟩ := isBounded_clampedF_image σ η α β γ L hα hβ hs
  have hbd_comp : ∀ (d : ℝ) (F : SteadyStateSpace L → C(Icc 0 L, ℝ))
      (proj : SteadyStateSpace L → C(Icc 0 L, ℝ)) (C : ℝ),
      (∀ W ∈ s, ‖proj W‖ ≤ R₀ ∧ ‖F W‖ ≤ C) →
      Bornology.IsBounded ((fun W ↦ d⁻¹ • F W + proj W) '' s) := by
    intro d F proj C hFC
    rw [Metric.isBounded_iff_subset_closedBall (0 : C(Icc 0 L, ℝ))]
    refine ⟨|d⁻¹| * C + R₀, ?_⟩; rintro _ ⟨W, hWs, rfl⟩
    obtain ⟨hproj, hF⟩ := hFC W hWs; rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖d⁻¹ • F W + proj W‖ ≤ |d⁻¹| * ‖F W‖ + ‖proj W‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (d⁻¹ • F W) (proj W)
      _ ≤ |d⁻¹| * C + R₀ := by gcongr
  have hcomp₁ := PDE.isCompact_closure_image_neumannResolventCLM L hL
    (hbd_comp d₁ (clampedF₁ σ η α β L hα hβ) Prod.fst C₁ fun W hW ↦
      ⟨(le_max_left _ _).trans (hbd W hW).1, (hbd W hW).2.1⟩)
  have hcomp₂ := PDE.isCompact_closure_image_neumannResolventCLM L hL
    (hbd_comp d₂ (clampedF₂ α β γ L hα hβ) Prod.snd C₂ fun W hW ↦
      ⟨(le_max_right _ _).trans (hbd W hW).1, (hbd W hW).2.2⟩)
  refine (hcomp₁.prod hcomp₂).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hcomp₁.prod hcomp₂).isClosed)
  rintro _ ⟨W, hWs, rfl⟩
  exact ⟨subset_closure ⟨_, ⟨W, hWs, rfl⟩, rfl⟩, subset_closure ⟨_, ⟨W, hWs, rfl⟩, rfl⟩⟩

/-- Compact admissibility of a continuous positive-diffusion homotopy
`τ ↦ steadyStateCompactMap ... (d₁ τ) (d₂ τ)` on an open bounded subset `U ⊆ SteadyStateSpace L`
having no fixed points on `frontier U`. -/
theorem isCompactAdmissibleHomotopyOn_steadyStateCompactMap (σ η α β γ L : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hL : 0 < L) (d₁ d₂ : ℝ → ℝ)
    (hd₁_cont : ContinuousOn d₁ (Icc 0 1)) (hd₂_cont : ContinuousOn d₂ (Icc 0 1))
    (hd₁_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < d₁ τ) (hd₂_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < d₂ τ)
    {U : Set (SteadyStateSpace L)} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ W ∈ frontier U,
      steadyStateCompactMap σ η α β γ (d₁ τ) (d₂ τ) L hα hβ hL W ≠ W) :
    Dynamics.IsCompactAdmissibleHomotopyOn
      (fun τ W ↦ steadyStateCompactMap σ η α β γ (d₁ τ) (d₂ τ) L hα hβ hL W) U := by
  let H : ℝ → SteadyStateSpace L → SteadyStateSpace L :=
    fun τ W ↦ steadyStateCompactMap σ η α β γ (d₁ τ) (d₂ τ) L hα hβ hL W
  let Hu : ℝ × SteadyStateSpace L → SteadyStateSpace L := fun p ↦ H p.1 p.2
  obtain ⟨hc₁, hc₂⟩ := continuous_clampedF σ η α β γ L hα hβ
  have hcont_all : ContinuousOn Hu (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hinv₁ : ContinuousOn (fun p : ℝ × SteadyStateSpace L ↦ (d₁ p.1)⁻¹)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (hd₁_cont.comp continuousOn_fst mapsTo_fst_prod).inv₀ fun p hp ↦ (hd₁_pos p.1 hp.1).ne'
    have hinv₂ : ContinuousOn (fun p : ℝ × SteadyStateSpace L ↦ (d₂ p.1)⁻¹)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (hd₂_cont.comp continuousOn_fst mapsTo_fst_prod).inv₀ fun p hp ↦ (hd₂_pos p.1 hp.1).ne'
    have h1 := (hinv₁.smul (hc₁.continuousOn.comp continuousOn_snd mapsTo_snd_prod)).add
      (continuous_fst.comp continuous_snd).continuousOn
    have h2 := (hinv₂.smul (hc₂.continuousOn.comp continuousOn_snd mapsTo_snd_prod)).add
      (continuous_snd.comp continuous_snd).continuousOn
    exact ((PDE.neumannResolventCLM L hL).continuous.continuousOn.comp h1 (mapsTo_univ _ _)).prodMk
      ((PDE.neumannResolventCLM L hL).continuous.continuousOn.comp h2 (mapsTo_univ _ _))
  have hcomp_of_bdd : ∀ {s : Set (SteadyStateSpace L)}, Bornology.IsBounded s →
      IsCompact (closure (Hu '' (Icc (0 : ℝ) 1 ×ˢ s))) := by
    intro s hs
    obtain ⟨R₀, C₁, C₂, _, _, _, hbd⟩ := isBounded_clampedF_image σ η α β γ L hα hβ hs
    have hbd_rhs : ∀ (d : ℝ → ℝ) (hd_c : ContinuousOn d (Icc 0 1))
        (hd_p : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < d τ)
        (F proj : SteadyStateSpace L → C(Icc 0 L, ℝ)) (C : ℝ),
        (∀ W ∈ s, ‖proj W‖ ≤ R₀ ∧ ‖F W‖ ≤ C) →
        Bornology.IsBounded ((fun p : ℝ × SteadyStateSpace L ↦ (d p.1)⁻¹ • F p.2 + proj p.2) ''
          (Icc (0 : ℝ) 1 ×ˢ s)) := by
      intro d hd_c hd_p F proj C hFC
      obtain ⟨B, hB⟩ := ((isCompact_Icc.image_of_continuousOn
        (hd_c.inv₀ fun τ hτ ↦ (hd_p τ hτ).ne')).isBounded).subset_closedBall (0 : ℝ)
      rw [Metric.isBounded_iff_subset_closedBall (0 : C(Icc 0 L, ℝ))]
      refine ⟨max B 0 * C + R₀, ?_⟩; rintro _ ⟨⟨τ, W⟩, ⟨hτ, hWs⟩, rfl⟩
      obtain ⟨hproj, hF⟩ := hFC W hWs
      have hτB : |(d τ)⁻¹| ≤ max B 0 := ((Real.norm_eq_abs _).symm.trans_le
        (mem_closedBall_zero_iff.mp (hB ⟨τ, hτ, rfl⟩))).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖(d τ)⁻¹ • F W + proj W‖ ≤ |(d τ)⁻¹| * ‖F W‖ + ‖proj W‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_add_le ((d τ)⁻¹ • F W) (proj W)
        _ ≤ max B 0 * C + R₀ := by gcongr
    have hcomp₁ := PDE.isCompact_closure_image_neumannResolventCLM L hL
      (hbd_rhs d₁ hd₁_cont hd₁_pos (clampedF₁ σ η α β L hα hβ) Prod.fst C₁ fun W hW ↦
        ⟨(le_max_left _ _).trans (hbd W hW).1, (hbd W hW).2.1⟩)
    have hcomp₂ := PDE.isCompact_closure_image_neumannResolventCLM L hL
      (hbd_rhs d₂ hd₂_cont hd₂_pos (clampedF₂ α β γ L hα hβ) Prod.snd C₂ fun W hW ↦
        ⟨(le_max_right _ _).trans (hbd W hW).1, (hbd W hW).2.2⟩)
    refine (hcomp₁.prod hcomp₂).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hcomp₁.prod hcomp₂).isClosed)
    rintro _ ⟨⟨τ, W⟩, hmem, rfl⟩
    exact ⟨subset_closure ⟨_, ⟨⟨τ, W⟩, hmem, rfl⟩, rfl⟩,
      subset_closure ⟨_, ⟨⟨τ, W⟩, hmem, rfl⟩, rfl⟩⟩
  let K := closure (Hu '' (Icc (0 : ℝ) 1 ×ˢ closure U))
  let A := Icc (0 : ℝ) 1 ×ˢ (closure U ∩ K)
  have hA_comp : IsCompact A :=
    isCompact_Icc.prod ((hcomp_of_bdd hU_bdd.closure).inter_left isClosed_closure)
  let Z := A ∩ {p | H p.1 p.2 = p.2}
  have hZ_closed : IsClosed Z := by
    have hcont_pair : ContinuousOn (fun p : ℝ × SteadyStateSpace L ↦ (Hu p, p.2)) A :=
      (hcont_all.mono (prod_mono le_rfl (subset_univ _))).prodMk continuousOn_snd
    simpa [Z, Hu, Set.preimage] using
      hcont_pair.preimage_isClosed_of_isClosed hA_comp.isClosed isClosed_diagonal
  have hfix_eq : {W ∈ U | ∃ τ ∈ Icc (0 : ℝ) 1, H τ W = W} = Prod.snd '' Z := by
    ext W; constructor
    · rintro ⟨hWU, τ, hτ, hfix⟩
      exact ⟨(τ, W), ⟨⟨hτ, subset_closure hWU, hfix ▸
        subset_closure ⟨(τ, W), ⟨hτ, subset_closure hWU⟩, rfl⟩⟩, hfix⟩, rfl⟩
    · rintro ⟨⟨τ, W'⟩, ⟨⟨hτ, hWcl, _⟩, hfix⟩, rfl⟩
      have hWU : W' ∈ U := by
        by_contra hnot; exact hfr τ hτ W' ⟨hWcl, by rwa [hU_open.interior_eq]⟩ hfix
      exact ⟨hWU, τ, hτ, hfix⟩
  refine ⟨hU_open, hcont_all.mono (prod_mono le_rfl (subset_univ _)), hcomp_of_bdd hU_bdd, ?_⟩
  rw [hfix_eq]; exact (hA_comp.of_isClosed_subset hZ_closed inter_subset_left).image continuous_snd

/-! ### 2. Fixed-Point Equivalence, Fréchet Derivative, and Modal Spectral Reduction -/

private lemma denom_pos_of_pos (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : 0 < α + u + β * v := by nlinarith

private lemma derivWithin_Icc_eq_zero_of_hasDerivWithinAt_local {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (h0 : HasDerivWithinAt w 0 (Ici 0) 0) (hL_bc : HasDerivWithinAt w 0 (Iic L) L) :
    derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0 :=
  ⟨(h0.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hL _ (left_mem_Icc.mpr hL.le)),
   (hL_bc.mono Icc_subset_Iic_self).derivWithin (uniqueDiffOn_Icc hL _ (right_mem_Icc.mpr hL.le))⟩

private lemma differentiableAt_and_deriv_of_contDiffOn_two_Icc_local {L x : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hx : x ∈ Ioo 0 L) :
    DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x := by
  have hc : ContDiffAt ℝ 2 w x := hw.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hc1 : ContDiffAt ℝ 1 (fderiv ℝ w) x := hc.fderiv_right (m := 1) (by norm_num)
  refine ⟨hc.differentiableAt two_ne_zero, ?_⟩
  simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      (hc1.differentiableAt one_ne_zero))

/-- One-to-one equivalence between positive fixed points of `steadyStateCompactMap` and positive
classical Neumann steady states (`main.tex`, equation `(14)` / `(PSSS)`). For general positive
diffusion rates `(d₁, d₂)`, `d₁ * u'' + F₁(u, v) = 0` and `d₂ * v'' + F₂(u, v) = 0`; when
`d₁ = 1` and `d₂ = d`, this is `IsNeumannSteadyState σ η α β γ d L`. -/
theorem fixedPoint_steadyStateCompactMap_iff (σ η α β γ d₁ d₂ L : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hL : 0 < L) {W : SteadyStateSpace L}
    (hpos : W ∈ positiveSteadyStateCone L) :
    steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W = W ↔
      ∃ u v : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 L) ∧ ContDiffOn ℝ 2 v (Icc 0 L) ∧
        (∀ x (hx : x ∈ Icc 0 L), u x = W.1 ⟨x, hx⟩ ∧ v x = W.2 ⟨x, hx⟩) ∧
        (∀ x ∈ Ioo 0 L,
          d₁ * deriv (deriv u) x + reactionF₁ σ η α β (u x) (v x) = 0 ∧
          d₂ * deriv (deriv v) x + reactionF₂ α β γ (u x) (v x) = 0) ∧
        (derivWithin u (Icc 0 L) 0 = 0 ∧ derivWithin u (Icc 0 L) L = 0) ∧
        (derivWithin v (Icc 0 L) 0 = 0 ∧ derivWithin v (Icc 0 L) L = 0) := by
  let g₁ := steadyStateRHS₁ σ η α β d₁ L hα hβ W
  let g₂ := steadyStateRHS₂ α β γ d₂ L hα hβ W
  have hg₁_c : ContinuousOn (Set.IccExtend hL.le g₁) (Icc 0 L) :=
    (g₁.continuous.Icc_extend' (h := hL.le)).continuousOn
  have hg₂_c : ContinuousOn (Set.IccExtend hL.le g₂) (Icc 0 L) :=
    (g₂.continuous.Icc_extend' (h := hL.le)).continuousOn
  constructor
  · intro hfix
    let u := PDE.intervalNeumannResolvent L (Set.IccExtend hL.le g₁)
    let v := PDE.intervalNeumannResolvent L (Set.IccExtend hL.le g₂)
    obtain ⟨hu_eq, _, _, _, _, _, hu0, huL, _⟩ := PDE.neumannResolventCLM_ode L hL g₁
    obtain ⟨hv_eq, _, _, _, _, _, hv0, hvL, _⟩ := PDE.neumannResolventCLM_ode L hL g₂
    have hmatch : ∀ x (hx : x ∈ Icc 0 L), u x = W.1 ⟨x, hx⟩ ∧ v x = W.2 ⟨x, hx⟩ := fun x hx ↦
      ⟨(hu_eq x hx).symm.trans
          (congrArg (fun f : C(Icc 0 L, ℝ) ↦ f ⟨x, hx⟩) (congrArg Prod.fst hfix)),
       (hv_eq x hx).symm.trans
          (congrArg (fun f : C(Icc 0 L, ℝ) ↦ f ⟨x, hx⟩) (congrArg Prod.snd hfix))⟩
    refine ⟨u, v, PDE.contDiffOn_intervalNeumannResolvent hL hg₁_c,
      PDE.contDiffOn_intervalNeumannResolvent hL hg₂_c, hmatch, fun x hx ↦ ?_,
      derivWithin_Icc_eq_zero_of_hasDerivWithinAt_local hL hu0 huL,
      derivWithin_Icc_eq_zero_of_hasDerivWithinAt_local hL hv0 hvL⟩
    have hx_icc := Ioo_subset_Icc_self hx
    have hud := PDE.sub_deriv_deriv_intervalNeumannResolvent hL hg₁_c hx
    have hvd := PDE.sub_deriv_deriv_intervalNeumannResolvent hL hg₂_c hx
    rw [Set.IccExtend_of_mem hL.le g₁ hx_icc, steadyStateRHS₁_apply_of_nonneg σ η α β d₁ L hα hβ
      (hpos ⟨x, hx_icc⟩).1.le (hpos ⟨x, hx_icc⟩).2.le, ← (hmatch x hx_icc).1,
      ← (hmatch x hx_icc).2] at hud
    rw [Set.IccExtend_of_mem hL.le g₂ hx_icc, steadyStateRHS₂_apply_of_nonneg α β γ d₂ L hα hβ
      (hpos ⟨x, hx_icc⟩).1.le (hpos ⟨x, hx_icc⟩).2.le, ← (hmatch x hx_icc).1,
      ← (hmatch x hx_icc).2] at hvd
    exact ⟨by have hid : -deriv (deriv u) x = d₁⁻¹ * reactionF₁ σ η α β (u x) (v x) := by linarith
              field_simp [hd₁.ne'] at hid; linarith,
      by have hid : -deriv (deriv v) x = d₂⁻¹ * reactionF₂ α β γ (u x) (v x) := by linarith
         field_simp [hd₂.ne'] at hid; linarith⟩
  · rintro ⟨u, v, hu_c2, hv_c2, hmatch, heq, hu_bc, hv_bc⟩
    have hbc_map : ∀ {w : ℝ → ℝ}, ContDiffOn ℝ 2 w (Icc 0 L) →
        (derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0) →
        HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L := fun hw_c2 hbc ↦
      ⟨((hw_c2.differentiableOn two_ne_zero 0 (left_mem_Icc.mpr hL.le)).hasDerivWithinAt
          |>.mono_of_mem_nhdsWithin (by
            rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds hL))).congr_deriv
            hbc.1,
       ((hw_c2.differentiableOn two_ne_zero L (right_mem_Icc.mpr hL.le)).hasDerivWithinAt
          |>.mono_of_mem_nhdsWithin (by
            rw [← Ici_inter_Iic, inter_comm]
            exact inter_mem_nhdsWithin _ (Ici_mem_nhds hL))).congr_deriv hbc.2⟩
    obtain ⟨hu0, huL⟩ := hbc_map hu_c2 hu_bc
    obtain ⟨hv0, hvL⟩ := hbc_map hv_c2 hv_bc
    have hu_res := PDE.eq_intervalNeumannResolvent_of_ode hL hg₁_c hu_c2.continuousOn
      (fun x hx ↦ (differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hu_c2 hx).1)
      (fun x hx ↦ (differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hu_c2 hx).2)
      (fun x hx ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        rw [Set.IccExtend_of_mem hL.le g₁ hx_icc, steadyStateRHS₁_apply_of_nonneg σ η α β d₁ L hα hβ
          (hpos ⟨x, hx_icc⟩).1.le (hpos ⟨x, hx_icc⟩).2.le, ← (hmatch x hx_icc).1,
          ← (hmatch x hx_icc).2]
        have hode := (heq x hx).1
        have hmul : deriv (deriv u) x = -(d₁⁻¹ * reactionF₁ σ η α β (u x) (v x)) := by
          field_simp [hd₁.ne']; linarith
        linarith) hu0 huL
    have hv_res := PDE.eq_intervalNeumannResolvent_of_ode hL hg₂_c hv_c2.continuousOn
      (fun x hx ↦ (differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hv_c2 hx).1)
      (fun x hx ↦ (differentiableAt_and_deriv_of_contDiffOn_two_Icc_local hv_c2 hx).2)
      (fun x hx ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        rw [Set.IccExtend_of_mem hL.le g₂ hx_icc, steadyStateRHS₂_apply_of_nonneg α β γ d₂ L hα hβ
          (hpos ⟨x, hx_icc⟩).1.le (hpos ⟨x, hx_icc⟩).2.le, ← (hmatch x hx_icc).1,
          ← (hmatch x hx_icc).2]
        have hode := (heq x hx).2
        have hmul : deriv (deriv v) x = -(d₂⁻¹ * reactionF₂ α β γ (u x) (v x)) := by
          field_simp [hd₂.ne']; linarith
        linarith) hv0 hvL
    ext x <;> rw [steadyStateCompactMap, PDE.neumannResolventCLM_apply]
    · exact (hu_res x.1 x.2).symm.trans (hmatch x.1 x.2).1
    · exact (hv_res x.1 x.2).symm.trans (hmatch x.1 x.2).2

/-- Specialization of `fixedPoint_steadyStateCompactMap_iff` to `d₁ = 1`, `d₂ = d`: positive fixed
points of `steadyStateCompactMap ... 1 d` in `positiveSteadyStateCone L` correspond 1-to-1 to
positive solutions of `IsNeumannSteadyState σ η α β γ d L`. -/
theorem fixedPoint_steadyStateCompactMap_one_iff_isNeumannSteadyState
    (σ η α β γ d L : ℝ) (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    {W : SteadyStateSpace L} (hpos : W ∈ positiveSteadyStateCone L) :
    steadyStateCompactMap σ η α β γ 1 d L hα hβ hL W = W ↔
      ∃ u v : ℝ → ℝ, IsNeumannSteadyState σ η α β γ d L u v ∧
        ∀ x (hx : x ∈ Icc 0 L), u x = W.1 ⟨x, hx⟩ ∧ v x = W.2 ⟨x, hx⟩ := by
  rw [fixedPoint_steadyStateCompactMap_iff σ η α β γ 1 d L hα hβ one_pos hd hL hpos]
  exact ⟨fun ⟨u, v, hc1, hc2, hm, heq, hbc1, hbc2⟩ ↦ ⟨u, v, ⟨hc1, hc2, fun x hx ↦ by
      simpa using (heq x hx).1, fun x hx ↦ (heq x hx).2, hbc1, hbc2⟩, hm⟩,
    fun ⟨u, v, hs, hm⟩ ↦ ⟨u, v, hs.u_c2, hs.v_c2, hm,
      fun x hx ↦ ⟨by simpa using hs.u_eq x hx, hs.v_eq x hx⟩, hs.u_neumann, hs.v_neumann⟩⟩

/-- Exact comparison between `equilibriumJacobian ... 0 0` and `coexistenceJacA10` (`main.tex`,
equations `(10)` and `(11)`): at any interior equilibrium `(u_*, v_*)`,
`equilibriumJacobian σ η α β γ u_* v_* 0 0 = -u_* (2 u_* - 1) σ + u_* v_* / (β v_* + α + u_*)²`,
which strictly differs from `coexistenceJacA10` (`-u_* (2 u_* - 1) σ + v_* / (β v_* + α + u_*)²`)
whenever `u_* ≠ 1` and `v_* ≠ 0`. -/
theorem equilibriumJacobian_entry_zero_zero_vs_coexistenceJacA10
    {σ η α β γ uStar vStar : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    let D₀ := β * vStar + α + uStar
    equilibriumJacobian σ η α β γ uStar vStar 0 0 =
        -uStar * (2 * uStar - 1) * σ + uStar * vStar / D₀ ^ 2 ∧
      equilibriumJacobian σ η α β γ uStar vStar 0 0 =
        coexistenceJacA10 σ α β uStar vStar - (1 - uStar) * vStar / D₀ ^ 2 := by
  obtain ⟨hJ00, _, _, _⟩ := equilibriumJacobian_coexistence_relation hα hβ heq
  refine ⟨?_, hJ00⟩; rw [hJ00, coexistenceJacA10_apply]; ring

/-- Linearized compact operator `K = (I - d²/dx²)⁻¹ (I + diag(d₁⁻¹, d₂⁻¹) J)` on
`SteadyStateSpace L` corresponding to a `2 × 2` real matrix `J` (`main.tex`, line 605). -/
def steadyStateLinearMap (d₁ d₂ L : ℝ) (hL : 0 < L) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    SteadyStateSpace L →L[ℝ] SteadyStateSpace L :=
  let R := PDE.neumannResolventCLM L hL
  let M₁ : SteadyStateSpace L →L[ℝ] C(Icc 0 L, ℝ) :=
    (1 + d₁⁻¹ * J 0 0) • ContinuousLinearMap.fst ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ) +
      (d₁⁻¹ * J 0 1) • ContinuousLinearMap.snd ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ)
  let M₂ : SteadyStateSpace L →L[ℝ] C(Icc 0 L, ℝ) :=
    (d₂⁻¹ * J 1 0) • ContinuousLinearMap.fst ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ) +
      (1 + d₂⁻¹ * J 1 1) • ContinuousLinearMap.snd ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ)
  (R.comp M₁).prod (R.comp M₂)

/-- Pointwise evaluation of `steadyStateLinearMap`. -/
@[simp]
theorem steadyStateLinearMap_apply (d₁ d₂ L : ℝ) (hL : 0 < L) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (h : SteadyStateSpace L) :
    steadyStateLinearMap d₁ d₂ L hL J h =
      (PDE.neumannResolventCLM L hL ((1 + d₁⁻¹ * J 0 0) • h.1 + (d₁⁻¹ * J 0 1) • h.2),
       PDE.neumannResolventCLM L hL ((d₂⁻¹ * J 1 0) • h.1 + (1 + d₂⁻¹ * J 1 1) • h.2)) := by rfl

/-- Fréchet differentiability of `steadyStateCompactMap` at any constant positive state
`constSteadyState L u₀ v₀` (`0 < u₀, 0 < v₀`), with exact Fréchet derivative
`steadyStateLinearMap d₁ d₂ L hL (equilibriumJacobian σ η α β γ u₀ v₀)` (`main.tex`, line 605). -/
theorem hasFDerivAt_steadyStateCompactMap_const (σ η α β γ d₁ d₂ L u₀ v₀ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    HasFDerivAt (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL)
      (steadyStateLinearMap d₁ d₂ L hL (equilibriumJacobian σ η α β γ u₀ v₀))
      (constSteadyState L u₀ v₀) := by
  let g₁ : ℝ × ℝ → ℝ := fun p ↦
    d₁⁻¹ * ((σ * p.1 ^ 2 * (1 - p.1) - η * p.1) - p.1 * p.2 / (α + p.1 + β * p.2)) + p.1
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ d₂⁻¹ * (γ * p.1 * p.2 / (α + p.1 + β * p.2) - p.2) + p.2
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hden_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ α + p.1 + β * p.2) S :=
    (contDiffOn_const.add contDiffOn_fst).add (contDiffOn_const.mul contDiffOn_snd)
  have hg₁_cd : ContDiffOn ℝ 1 g₁ S :=
    (contDiffOn_const.mul ((((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul
      (contDiffOn_const.sub contDiffOn_fst)).sub (contDiffOn_const.mul contDiffOn_fst)).sub
        ((contDiffOn_fst.mul contDiffOn_snd).div hden_cd
          fun p hp ↦ (denom_pos_of_pos α β hα hβ hp.1 hp.2).ne'))).add contDiffOn_fst
  have hg₂_cd : ContDiffOn ℝ 1 g₂ S :=
    (contDiffOn_const.mul ((((contDiffOn_const.mul contDiffOn_fst).mul
      contDiffOn_snd).div hden_cd fun p hp ↦ (denom_pos_of_pos α β hα hβ hp.1 hp.2).ne').sub
        contDiffOn_snd)).add contDiffOn_snd
  have hD0_ne : α + u₀ + β * v₀ ≠ 0 := (denom_pos_of_pos α β hα hβ hu₀ hv₀).ne'
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_snd
  have hden : HasFDerivAt (fun p : ℝ × ℝ ↦ α + p.1 + β * p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    ((hfst.const_add α).add (hsnd.const_mul β)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp)
  have hinv := (hasFDerivAt_inv hD0_ne).comp (u₀, v₀) hden
  have hg₁_deriv : HasFDerivAt g₁
      ((1 + d₁⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (d₁⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u₀, v₀) := by
    have hpoly : HasFDerivAt (fun p : ℝ × ℝ ↦ σ * p.1 ^ 2 * (1 - p.1) - η * p.1)
        ((σ * u₀ * (2 - 3 * u₀) - η) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) := by
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) ((2 * u₀) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (u₀, v₀) := by simpa [pow_one] using hfst.pow 2
      refine (((h2.const_mul σ).mul (hfst.const_sub 1)).sub (hfst.const_mul η)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
      simp [ContinuousLinearMap.coe_fst']; ring
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (v₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + u₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
      (hfst.mul hsnd).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp; ring)
    have hfrac := (hnum.mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
    refine (((hpoly.sub hfrac).const_mul d₁⁻¹).add hfst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
    simp only [equilibriumJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
    field_simp [hD0_ne]; ring
  have hg₂_deriv : HasFDerivAt g₂
      ((d₂⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 + d₂⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u₀, v₀) := by
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ γ * p.1 * p.2)
        ((γ * v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + (γ * u₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (u₀, v₀) :=
      ((hfst.const_mul γ).mul hsnd).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp; ring)
    have hfrac := ((hnum.mul hinv).sub hsnd).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      change γ * p.1 * p.2 * (α + p.1 + β * p.2)⁻¹ - p.2 =
        γ * p.1 * p.2 / (α + p.1 + β * p.2) - p.2
      rw [div_eq_mul_inv])
    refine ((hfrac.const_mul d₂⁻¹).add hsnd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
    simp only [equilibriumJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
    field_simp [hD0_ne]; ring
  let pairL := pairEquiv L
  let c₀ : C(Icc 0 L, ℝ × ℝ) := pairL (constSteadyState L u₀ v₀)
  have hpre : pairL.symm ⁻¹' positiveSteadyStateCone L ∈ 𝓝 c₀ :=
    pairL.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (isOpen_positiveSteadyStateCone L).mem_nhds fun _ ↦ ⟨hu₀, hv₀⟩)
  have hd₁_pair := ContinuousMap.hasFDerivAt_of_eventually_apply_eq (isOpen_Ioi.prod isOpen_Ioi)
    hg₁_cd (g := c₀) (fun _ ↦ ⟨hu₀, hv₀⟩) (by
      filter_upwards [hpre] with h hh t
      exact (steadyStateRHS₁_apply_of_nonneg σ η α β d₁ L hα hβ (hh t).1.le (hh t).2.le).trans
        (by simp [g₁, reactionF₁_apply, pairL]; rfl))
  have hd₂_pair := ContinuousMap.hasFDerivAt_of_eventually_apply_eq (isOpen_Ioi.prod isOpen_Ioi)
    hg₂_cd (g := c₀) (fun _ ↦ ⟨hu₀, hv₀⟩) (by
      filter_upwards [hpre] with h hh t
      exact (steadyStateRHS₂_apply_of_nonneg α β γ d₂ L hα hβ (hh t).1.le (hh t).2.le).trans
        (by simp [g₂, reactionF₂_apply, pairL]; rfl))
  have hd₁_rhs : HasFDerivAt (steadyStateRHS₁ σ η α β d₁ L hα hβ)
      ((1 + d₁⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 0 0) •
          ContinuousLinearMap.fst ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ) +
        (d₁⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 0 1) •
          ContinuousLinearMap.snd ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ))
      (constSteadyState L u₀ v₀) := by
    have hcomp := hd₁_pair.comp (constSteadyState L u₀ v₀) pairL.hasFDerivAt
    have hfunc : (fun h ↦ steadyStateRHS₁ σ η α β d₁ L hα hβ (pairL.symm h)) ∘ pairL =
        steadyStateRHS₁ σ η α β d₁ L hα hβ := by ext W x; simp
    rw [hfunc] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun W ↦ ContinuousMap.ext fun x ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousMap.coe_mk, show c₀ x = (u₀, v₀) from rfl, hg₁_deriv.fderiv,
      ContinuousLinearEquiv.coe_coe, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply]
    rfl
  have hd₂_rhs : HasFDerivAt (steadyStateRHS₂ α β γ d₂ L hα hβ)
      ((d₂⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 1 0) •
          ContinuousLinearMap.fst ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ) +
        (1 + d₂⁻¹ * equilibriumJacobian σ η α β γ u₀ v₀ 1 1) •
          ContinuousLinearMap.snd ℝ C(Icc 0 L, ℝ) C(Icc 0 L, ℝ))
      (constSteadyState L u₀ v₀) := by
    have hcomp := hd₂_pair.comp (constSteadyState L u₀ v₀) pairL.hasFDerivAt
    have hfunc : (fun h ↦ steadyStateRHS₂ α β γ d₂ L hα hβ (pairL.symm h)) ∘ pairL =
        steadyStateRHS₂ α β γ d₂ L hα hβ := by ext W x; simp
    rw [hfunc] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun W ↦ ContinuousMap.ext fun x ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousMap.coe_mk, show c₀ x = (u₀, v₀) from rfl, hg₂_deriv.fderiv,
      ContinuousLinearEquiv.coe_coe, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply]
    rfl
  exact ((PDE.neumannResolventCLM L hL).hasFDerivAt.comp _ hd₁_rhs).prodMk
    ((PDE.neumannResolventCLM L hL).hasFDerivAt.comp _ hd₂_rhs)

/-- Finite-rank Neumann cosine modal projection on `SteadyStateSpace L` (`main.tex`, line 606). -/
noncomputable def modalCosProj (L : ℝ) (hL : 0 < L) (N : ℕ) :
    SteadyStateSpace L →L[ℝ] SteadyStateSpace L :=
  (PDE.neumannCosProj L hL N).prodMap (PDE.neumannCosProj L hL N)

private noncomputable def modalCosSubspace (L : ℝ) (N : ℕ) : Submodule ℝ (SteadyStateSpace L) :=
  (PDE.neumannCosSubspace L N).prod (PDE.neumannCosSubspace L N)

private noncomputable def modalBasisFun (L : ℝ) (N : ℕ) (p : Fin 2 × Fin (N + 1)) :
    SteadyStateSpace L :=
  if p.1 = 0 then (PDE.neumannCosMode L p.2.1, 0) else (0, PDE.neumannCosMode L p.2.1)

private noncomputable def spaceComp (L : ℝ) (i : Fin 2) :
    SteadyStateSpace L →L[ℝ] C(Icc 0 L, ℝ) :=
  if i = 0 then ContinuousLinearMap.fst ℝ _ _ else ContinuousLinearMap.snd ℝ _ _

private lemma spaceComp_modalBasisFun (L : ℝ) (N : ℕ) (i : Fin 2) (q : Fin 2 × Fin (N + 1)) :
    spaceComp L i (modalBasisFun L N q) =
      if q.1 = i then PDE.neumannCosMode L q.2.1 else 0 := by
  rcases q with ⟨j, k⟩; fin_cases i <;> fin_cases j <;> simp [spaceComp, modalBasisFun]

private lemma modalBasisFun_mem (L : ℝ) (N : ℕ) (p : Fin 2 × Fin (N + 1)) :
    modalBasisFun L N p ∈ modalCosSubspace L N := by
  have hm : PDE.neumannCosMode L p.2.1 ∈ PDE.neumannCosSubspace L N := by
    rw [PDE.neumannCosSubspace_def]
    exact Submodule.subset_span ⟨p.2.1, Nat.lt_succ_iff.mp p.2.2, rfl⟩
  rcases p with ⟨i, k⟩; fin_cases i <;> simp [modalBasisFun, modalCosSubspace, hm]

private lemma modalBasisFun_linearIndependent (L : ℝ) (hL : 0 < L) (N : ℕ) :
    LinearIndependent ℝ (modalBasisFun L N) := by
  rw [Fintype.linearIndependent_iff]; intro c hc p
  have h0 : PDE.neumannCosCoeff L hL p.2.1
      (spaceComp L p.1 (∑ q : Fin 2 × Fin (N + 1), c q • modalBasisFun L N q)) = 0 := by
    rw [hc, map_zero, map_zero]
  rw [map_sum, map_sum] at h0
  have hsum : ∑ q : Fin 2 × Fin (N + 1),
      c q * PDE.neumannCosCoeff L hL p.2.1 (spaceComp L p.1 (modalBasisFun L N q)) = 0 := by
    simpa only [map_smul, smul_eq_mul] using h0
  have hkill : ∀ q : Fin 2 × Fin (N + 1), q ≠ p →
      c q * PDE.neumannCosCoeff L hL p.2.1 (spaceComp L p.1 (modalBasisFun L N q)) = 0 := by
    intro q hqp; rw [spaceComp_modalBasisFun]
    by_cases h1 : q.1 = p.1
    · have h2 : p.2.1 ≠ q.2.1 := fun heq ↦ hqp (Prod.ext h1 (Fin.ext heq.symm))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, PDE.neumannCosCoeff_neumannCosMode,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, map_zero, mul_zero]
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ hkill q hqp) (fun h ↦ (h (Finset.mem_univ _)).elim),
    spaceComp_modalBasisFun, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    PDE.neumannCosCoeff_neumannCosMode, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at hsum
  exact hsum

private lemma modalBasisFun_span (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Submodule.span ℝ (Set.range (modalBasisFun L N)) = modalCosSubspace L N := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨p, rfl⟩; exact modalBasisFun_mem L N p
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    let S := ∑ j : Fin (N + 1),
      (PDE.neumannCosCoeff L hL j.1 u • modalBasisFun L N (0, j) +
       PDE.neumannCosCoeff L hL j.1 v • modalBasisFun L N (1, j))
    have hcomp : ∀ i : Fin 2, spaceComp L i S = if i = 0 then u else v := fun i ↦ by
      have hfix : (if i = 0 then u else v) =
          PDE.neumannCosProj L hL N (if i = 0 then u else v) :=
        (PDE.neumannCosProj_fix L hL N (by fin_cases i <;> assumption)).symm
      rw [hfix, PDE.neumannCosProj_eq_sum, ← Fin.sum_univ_eq_sum_range]
      dsimp only [S]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_smul, map_smul, spaceComp_modalBasisFun, spaceComp_modalBasisFun]
      fin_cases i <;> simp
    rw [show (u, v) = S from Prod.ext (hcomp 0).symm (hcomp 1).symm]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, j), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, j), rfl⟩))

private noncomputable def modalBasis (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Module.Basis (Fin 2 × Fin (N + 1)) ℝ (modalCosSubspace L N) :=
  (Module.Basis.span (modalBasisFun_linearIndependent L hL N)).map
    (LinearEquiv.ofEq _ _ (modalBasisFun_span L hL N))

private lemma steadyStateLinearMap_comp_proj (d₁ d₂ L : ℝ) (hL : 0 < L)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    (steadyStateLinearMap d₁ d₂ L hL J).comp (modalCosProj L hL N) =
      (modalCosProj L hL N).comp (steadyStateLinearMap d₁ d₂ L hL J) := by
  refine ContinuousLinearMap.ext fun W ↦ ?_
  have h1 : ∀ g, PDE.neumannResolventCLM L hL (PDE.neumannCosProj L hL N g) =
      PDE.neumannCosProj L hL N (PDE.neumannResolventCLM L hL g) :=
    DFunLike.congr_fun (PDE.neumannResolventCLM_comp_neumannCosProj L hL N)
  change steadyStateLinearMap d₁ d₂ L hL J
      (PDE.neumannCosProj L hL N W.1, PDE.neumannCosProj L hL N W.2) =
    (PDE.neumannCosProj L hL N (steadyStateLinearMap d₁ d₂ L hL J W).1,
     PDE.neumannCosProj L hL N (steadyStateLinearMap d₁ d₂ L hL J W).2)
  simp only [steadyStateLinearMap_apply, map_add, map_smul, h1]

private lemma steadyStateLinearMap_mem_subspace (d₁ d₂ L : ℝ) (hL : 0 < L)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) {W : SteadyStateSpace L}
    (hW : W ∈ modalCosSubspace L N) :
    steadyStateLinearMap d₁ d₂ L hL J W ∈ modalCosSubspace L N := by
  have hmem := DFunLike.congr_fun (steadyStateLinearMap_comp_proj d₁ d₂ L hL J N) W
  change steadyStateLinearMap d₁ d₂ L hL J (modalCosProj L hL N W) =
    modalCosProj L hL N (steadyStateLinearMap d₁ d₂ L hL J W) at hmem
  have hfix : modalCosProj L hL N W = W := Prod.ext
    (PDE.neumannCosProj_fix L hL N hW.1) (PDE.neumannCosProj_fix L hL N hW.2)
  rw [hfix] at hmem
  change steadyStateLinearMap d₁ d₂ L hL J W ∈ modalCosSubspace L N; rw [hmem]
  exact ⟨PDE.neumannCosProj_mem L hL N _, PDE.neumannCosProj_mem L hL N _⟩

private lemma steadyStateLinearMap_block (d₁ d₂ L : ℝ) (hL : 0 < L)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) :
    let μ := (1 + neumannEigenvalue L j)⁻¹
    steadyStateLinearMap d₁ d₂ L hL J (PDE.neumannCosMode L j, 0) =
      (μ * (1 + d₁⁻¹ * J 0 0)) • (PDE.neumannCosMode L j, 0) +
        (μ * (d₂⁻¹ * J 1 0)) • (0, PDE.neumannCosMode L j) ∧
    steadyStateLinearMap d₁ d₂ L hL J (0, PDE.neumannCosMode L j) =
      (μ * (d₁⁻¹ * J 0 1)) • (PDE.neumannCosMode L j, 0) +
        (μ * (1 + d₂⁻¹ * J 1 1)) • (0, PDE.neumannCosMode L j) := by
  set μ := (1 + neumannEigenvalue L j)⁻¹
  have heig : PDE.neumannResolventCLM L hL (PDE.neumannCosMode L j) =
      μ • PDE.neumannCosMode L j := by
    simpa [μ, neumannEigenvalue_apply] using PDE.neumannResolventCLM_neumannCosMode L hL j
  have h1 : ∀ a : ℝ, PDE.neumannResolventCLM L hL (a • PDE.neumannCosMode L j) =
      (μ * a) • PDE.neumannCosMode L j := fun a ↦ by
    rw [map_smul, heig, smul_smul, mul_comm a μ]
  refine ⟨?_, ?_⟩ <;>
    (rw [steadyStateLinearMap_apply]; dsimp only
     simp only [smul_zero, add_zero, zero_add, h1]; ext x <;> simp [μ])

private lemma eq_zero_of_forall_neumannCosCoeff_eq_zero {L : ℝ} (hL : 0 < L)
    (f : C(Icc 0 L, ℝ)) (hf : ∀ j : ℕ, PDE.neumannCosCoeff L hL j f = 0) : f = 0 := by
  have hcos : ∀ j : ℕ, ∫ x in (0 : ℝ)..L,
      Set.IccExtend hL.le f x * Real.cos (j * π * (x - 0) / (L - 0)) = 0 := fun j ↦ by
    have hj := hf j; rw [PDE.neumannCosCoeff_apply] at hj
    have hwt : (if j = 0 then L⁻¹ else 2 / L) ≠ 0 := by
      split_ifs <;> [exact inv_ne_zero hL.ne'; exact div_ne_zero two_ne_zero hL.ne']
    simpa only [sub_zero] using (mul_eq_zero.mp hj).resolve_left hwt
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hm : MemLp (Set.IccExtend hL.le f) 2 (volume.restrict (Ioc 0 L)) :=
    ((f.continuous.Icc_extend' (h := hL.le)).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hm hcos
  have heq := Measure.eqOn_Icc_of_ae_eq volume hL.ne
    (by rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae)
    (f.continuous.Icc_extend' (h := hL.le)).continuousOn continuousOn_const
  ext x; exact (Set.IccExtend_of_mem hL.le f x.2).symm.trans (heq x.2)

private lemma steadyStateLinearMap_injective_of_det_ne_zero (d₁ d₂ L : ℝ) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hL : 0 < L) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ j : ℕ, d₁ * d₂ * neumannEigenvalue L j ^ 2 -
      (d₂ * J 0 0 + d₁ * J 1 1) * neumannEigenvalue L j + J.det ≠ 0) :
    Function.Injective (fun W : SteadyStateSpace L ↦ W - steadyStateLinearMap d₁ d₂ L hL J W) := by
  rw [Dynamics.injective_sub_iff_forall_eq_zero]; intro W hW
  have hzero_coeff : ∀ j : ℕ,
      PDE.neumannCosCoeff L hL j W.1 = 0 ∧ PDE.neumannCosCoeff L hL j W.2 = 0 := fun j ↦ by
    have h1 := congrArg (PDE.neumannCosCoeff L hL j) (congrArg Prod.fst hW)
    have h2 := congrArg (PDE.neumannCosCoeff L hL j) (congrArg Prod.snd hW)
    simp only [steadyStateLinearMap_apply, map_add, map_smul, smul_eq_mul,
      PDE.neumannCosCoeff_neumannResolventCLM, ← neumannEigenvalue_apply] at h1 h2
    set c1 := PDE.neumannCosCoeff L hL j W.1; set c2 := PDE.neumannCosCoeff L hL j W.2
    set k := neumannEigenvalue L j; set μ := (1 + k)⁻¹
    have h1k : 1 + k ≠ 0 := by linarith [neumannEigenvalue_nonneg L j]
    have hmat_det : (1 - μ * (1 + d₁⁻¹ * J 0 0)) * (1 - μ * (1 + d₂⁻¹ * J 1 1)) -
        (-(μ * (d₁⁻¹ * J 0 1))) * (-(μ * (d₂⁻¹ * J 1 0))) ≠ 0 := by
      have hid : (1 - μ * (1 + d₁⁻¹ * J 0 0)) * (1 - μ * (1 + d₂⁻¹ * J 1 1)) -
            (-(μ * (d₁⁻¹ * J 0 1))) * (-(μ * (d₂⁻¹ * J 1 0))) =
          (d₁ * d₂ * k ^ 2 - (d₂ * J 0 0 + d₁ * J 1 1) * k + J.det) /
            (d₁ * d₂ * (1 + k) ^ 2) := by
        rw [Matrix.det_fin_two]; dsimp [μ]; field_simp [hd₁.ne', hd₂.ne', h1k]; ring
      rw [hid]
      exact div_ne_zero (hdet j) (mul_ne_zero (mul_ne_zero hd₁.ne' hd₂.ne') (pow_ne_zero 2 h1k))
    have heq1 : (1 - μ * (1 + d₁⁻¹ * J 0 0)) * c1 - (μ * (d₁⁻¹ * J 0 1)) * c2 = 0 := by linarith
    have heq2 : -(μ * (d₂⁻¹ * J 1 0)) * c1 + (1 - μ * (1 + d₂⁻¹ * J 1 1)) * c2 = 0 := by linarith
    have hc1 : ((1 - μ * (1 + d₁⁻¹ * J 0 0)) * (1 - μ * (1 + d₂⁻¹ * J 1 1)) -
          (-(μ * (d₁⁻¹ * J 0 1))) * (-(μ * (d₂⁻¹ * J 1 0)))) * c1 = 0 := by
      linear_combination (1 - μ * (1 + d₂⁻¹ * J 1 1)) * heq1 + (μ * (d₁⁻¹ * J 0 1)) * heq2
    have hc2 : ((1 - μ * (1 + d₁⁻¹ * J 0 0)) * (1 - μ * (1 + d₂⁻¹ * J 1 1)) -
          (-(μ * (d₁⁻¹ * J 0 1))) * (-(μ * (d₂⁻¹ * J 1 0)))) * c2 = 0 := by
      linear_combination (μ * (d₂⁻¹ * J 1 0)) * heq1 + (1 - μ * (1 + d₁⁻¹ * J 0 0)) * heq2
    exact ⟨(mul_eq_zero.mp hc1).resolve_left hmat_det, (mul_eq_zero.mp hc2).resolve_left hmat_det⟩
  exact Prod.ext
    (eq_zero_of_forall_neumannCosCoeff_eq_zero hL W.1 fun j ↦ (hzero_coeff j).1)
    (eq_zero_of_forall_neumannCosCoeff_eq_zero hL W.2 fun j ↦ (hzero_coeff j).2)

private lemma steadyStateLinearMap_sub_det (d₁ d₂ L : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hL : 0 < L) (J : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    LinearMap.det (LinearMap.id -
      ((steadyStateLinearMap d₁ d₂ L hL J : SteadyStateSpace L →ₗ[ℝ] SteadyStateSpace L)).restrict
        (p := modalCosSubspace L N) (q := modalCosSubspace L N)
        fun _ hW ↦ steadyStateLinearMap_mem_subspace d₁ d₂ L hL J N hW) =
      ∏ j ∈ Finset.range (N + 1),
        (d₁ * d₂ * neumannEigenvalue L j ^ 2 - (d₂ * J 0 0 + d₁ * J 1 1) * neumannEigenvalue L j +
          J.det) / (d₁ * d₂ * (1 + neumannEigenvalue L j) ^ 2) := by
  let b := modalBasis L hL N
  let K₀ : modalCosSubspace L N →ₗ[ℝ] modalCosSubspace L N :=
    ((steadyStateLinearMap d₁ d₂ L hL J : SteadyStateSpace L →ₗ[ℝ] SteadyStateSpace L)).restrict
      (p := modalCosSubspace L N) (q := modalCosSubspace L N)
      fun _ hW ↦ steadyStateLinearMap_mem_subspace d₁ d₂ L hL J N hW
  let D₀ : modalCosSubspace L N →ₗ[ℝ] modalCosSubspace L N := LinearMap.id - K₀
  rw [← LinearMap.det_toMatrix b D₀]
  let B : Fin (N + 1) → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
    let μ := (1 + neumannEigenvalue L j.1)⁻¹
    !![1 - μ * (1 + d₁⁻¹ * J 0 0), -(μ * (d₁⁻¹ * J 0 1));
       -(μ * (d₂⁻¹ * J 1 0)), 1 - μ * (1 + d₂⁻¹ * J 1 1)]
  have hM_eq : LinearMap.toMatrix b b D₀ = Matrix.blockDiagonal B := by
    ext ⟨r, i⟩ ⟨s, j⟩; rw [Matrix.blockDiagonal_apply, LinearMap.toMatrix_apply]
    obtain ⟨hb0, hb1⟩ := steadyStateLinearMap_block d₁ d₂ L hL J j.1
    set μ := (1 + neumannEigenvalue L j.1)⁻¹
    have hm0 : (b (0, j) : SteadyStateSpace L) = (PDE.neumannCosMode L j.1, 0) := by
      simp [b, modalBasis, modalBasisFun]
    have hm1 : (b (1, j) : SteadyStateSpace L) = (0, PDE.neumannCosMode L j.1) := by
      simp [b, modalBasis, modalBasisFun]
    have hvec : (D₀ (b (s, j)) : SteadyStateSpace L) =
        B j 0 s • (b (0, j) : SteadyStateSpace L) + B j 1 s • (b (1, j) : SteadyStateSpace L) := by
      fin_cases s
      · change (b (0, j) : SteadyStateSpace L) -
            steadyStateLinearMap d₁ d₂ L hL J (b (0, j) : SteadyStateSpace L) = _
        rw [hm0, hm1, hb0]; dsimp [B]; ext x <;> simp [μ]; ring
      · change (b (1, j) : SteadyStateSpace L) -
            steadyStateLinearMap d₁ d₂ L hL J (b (1, j) : SteadyStateSpace L) = _
        rw [hm0, hm1, hb1]; dsimp [B]; ext x <;> simp [μ]; ring
    have hsub : D₀ (b (s, j)) = B j 0 s • b (0, j) + B j 1 s • b (1, j) := Subtype.ext hvec
    rw [hsub, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    fin_cases r <;> by_cases hij : i = j <;> simp [hij]
  rw [hM_eq, Matrix.det_blockDiagonal, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [B]; rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1k : 1 + neumannEigenvalue L j.1 ≠ 0 := by linarith [neumannEigenvalue_nonneg L j.1]
  field_simp [hd₁.ne', hd₂.ne', h1k]; ring

/-- Operator norm tail decay for `steadyStateLinearMap` composed with `id - modalCosProj L hL N`. -/
theorem steadyStateLinearMap_norm_rem_lt (d₁ d₂ L : ℝ) (hL : 0 < L)
    (J : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖(steadyStateLinearMap d₁ d₂ L hL J).comp
        (ContinuousLinearMap.id ℝ (SteadyStateSpace L) - modalCosProj L hL N)‖ < 1 := by
  let a₁ := |1 + d₁⁻¹ * J 0 0| + |d₁⁻¹ * J 0 1|
  let a₂ := |d₂⁻¹ * J 1 0| + |1 + d₂⁻¹ * J 1 1|
  let A := max (max a₁ a₂) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L ^ 2 / (A⁻¹ * Real.pi))
  refine ⟨N₀, fun N hNN₀ ↦ ?_⟩
  have hN1 : L ^ 2 / (A⁻¹ * Real.pi) < (N + 1 : ℝ) := by
    have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hNN₀; linarith
  have hN : ‖(PDE.neumannResolventCLM L hL).comp
      (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - PDE.neumannCosProj L hL N)‖ < A⁻¹ := by
    refine (PDE.norm_neumannResolventCLM_comp_sub_neumannCosProj_le L hL N).trans_lt ?_
    have hN1_pos : (0 : ℝ) < N + 1 := by positivity
    rw [div_lt_iff₀ (mul_pos hN1_pos Real.pi_pos)]
    rw [div_lt_iff₀ (mul_pos (inv_pos.mpr hA_pos) Real.pi_pos)] at hN1; linarith
  set R_rem := (PDE.neumannResolventCLM L hL).comp
    (ContinuousLinearMap.id ℝ C(Icc 0 L, ℝ) - PDE.neumannCosProj L hL N)
  have hrem_bound : ∀ W : SteadyStateSpace L,
      ‖((steadyStateLinearMap d₁ d₂ L hL J).comp
          (ContinuousLinearMap.id ℝ (SteadyStateSpace L) - modalCosProj L hL N)) W‖ ≤
        (A * ‖R_rem‖) * ‖W‖ := fun W ↦ by
    have hlin : ∀ c₁ c₂ : ℝ, |c₁| + |c₂| ≤ A →
        ‖R_rem (c₁ • W.1 + c₂ • W.2)‖ ≤ (A * ‖R_rem‖) * ‖W‖ := fun c₁ c₂ hc ↦ by
      have h1 : ‖c₁ • W.1 + c₂ • W.2‖ ≤ A * ‖W‖ :=
        calc ‖c₁ • W.1 + c₂ • W.2‖
            ≤ |c₁| * ‖W.1‖ + |c₂| * ‖W.2‖ := by
              simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (c₁ • W.1) (c₂ • W.2)
          _ ≤ |c₁| * ‖W‖ + |c₂| * ‖W‖ := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
          _ = (|c₁| + |c₂|) * ‖W‖ := by ring
          _ ≤ A * ‖W‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      exact (R_rem.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq
        (by ring))
    rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
    change ‖steadyStateLinearMap d₁ d₂ L hL J
        (W.1 - PDE.neumannCosProj L hL N W.1, W.2 - PDE.neumannCosProj L hL N W.2)‖ ≤ _
    rw [steadyStateLinearMap_apply, Prod.norm_def, max_le_iff]
    have hcmp : ∀ (c₁ c₂ : ℝ),
        PDE.neumannResolventCLM L hL (c₁ • (W.1 - PDE.neumannCosProj L hL N W.1) +
          c₂ • (W.2 - PDE.neumannCosProj L hL N W.2)) = R_rem (c₁ • W.1 + c₂ • W.2) := by
      intro c₁ c₂
      simp only [R_rem, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul]
    rw [hcmp, hcmp]
    exact ⟨hlin _ _ ((le_max_left _ _).trans (le_max_left _ _)),
      hlin _ _ ((le_max_right _ _).trans (le_max_left _ _))⟩
  exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hrem_bound).trans_lt
    ((mul_lt_mul_of_pos_left hN hA_pos).trans_eq (mul_inv_cancel₀ hA_pos.ne'))

private lemma constSteadyState_fixedPoint_of_interiorEquilibrium (σ η α β γ d₁ d₂ L uStar vStar : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hL : 0 < L)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL (constSteadyState L uStar vStar) =
      constSteadyState L uStar vStar := by
  rw [isInteriorEquilibrium_iff, temporalField_apply, Prod.mk.injEq] at heq
  obtain ⟨hu, hv, hF1, hF2⟩ := heq; dsimp only at hu hv hF1 hF2
  rw [fixedPoint_steadyStateCompactMap_iff σ η α β γ d₁ d₂ L hα hβ hd₁ hd₂ hL fun _ ↦ ⟨hu, hv⟩]
  refine ⟨fun _ ↦ uStar, fun _ ↦ vStar, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ ⟨rfl, rfl⟩, fun x hx ↦ ?_, by simp, by simp⟩
  simp [reactionF₁_apply] at hF1; simp [reactionF₂_apply] at hF2; simp [hF1, hF2]

/-- Local Leray–Schauder index reduction at a hyperbolic interior equilibrium `(u_*, v_*)` to the
sign of the finite-rank modal determinant product up to cutoff `N`. -/
theorem steadyStateLinearMap_index_sign_det (σ η α β γ d₁ d₂ L uStar vStar : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hL : 0 < L)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hdet : ∀ j : ℕ,
      let J := equilibriumJacobian σ η α β γ uStar vStar
      d₁ * d₂ * neumannEigenvalue L j ^ 2 -
        (d₂ * J 0 0 + d₁ * J 1 1) * neumannEigenvalue L j + J.det ≠ 0) :
    ∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
      Metric.ball (constSteadyState L uStar vStar) r ⊆ positiveSteadyStateCone L ∧
      (∀ W ∈ Metric.closedBall (constSteadyState L uStar vStar) r,
        steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL W = W →
          W = constSteadyState L uStar vStar) ∧
      Dynamics.IsCompactAdmissibleOn (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL)
        (Metric.ball (constSteadyState L uStar vStar) r) ∧
      ∀ N : ℕ,
        ‖(steadyStateLinearMap d₁ d₂ L hL (equilibriumJacobian σ η α β γ uStar vStar)).comp
          (ContinuousLinearMap.id ℝ (SteadyStateSpace L) - modalCosProj L hL N)‖ < 1 →
        Dynamics.leraySchauderIndex (steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL)
            (Metric.ball (constSteadyState L uStar vStar) r) =
          (SignType.sign (∏ j ∈ Finset.range (N + 1),
            let J := equilibriumJacobian σ η α β γ uStar vStar
            (d₁ * d₂ * neumannEigenvalue L j ^ 2 -
              (d₂ * J 0 0 + d₁ * J 1 1) * neumannEigenvalue L j + J.det) /
              (d₁ * d₂ * (1 + neumannEigenvalue L j) ^ 2)) : ℤ) := by
  have heq' := heq; rw [isInteriorEquilibrium_iff] at heq'; obtain ⟨hu, hv, _⟩ := heq'
  let W₀ := constSteadyState L uStar vStar
  let T := steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL
  let J := equilibriumJacobian σ η α β γ uStar vStar
  let K := steadyStateLinearMap d₁ d₂ L hL J
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_positiveSteadyStateCone L) W₀ fun _ ↦ ⟨hu, hv⟩
  have hT_comp : IsCompact (closure (T '' Metric.ball W₀ r₀)) :=
    isCompact_closure_image_steadyStateCompactMap_bounded σ η α β γ d₁ d₂ L hα hβ hL
      Metric.isBounded_ball
  have hd : HasFDerivAt T K W₀ :=
    hasFDerivAt_steadyStateCompactMap_const σ η α β γ d₁ d₂ L uStar vStar hα hβ hL hu hv
  have hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    Dynamics.isCompact_closure_fderiv_image_of_isCompact hr₀_pos hT_comp hd
  have hinj : Function.Injective (fun v : SteadyStateSpace L ↦ v - K v) :=
    steadyStateLinearMap_injective_of_det_ne_zero d₁ d₂ L hd₁ hd₂ hL J hdet
  obtain ⟨r₁, hr₁_pos, _, hlin⟩ := Dynamics.leraySchauderIndex_eq_linear_of_hasFDerivAt hr₀_pos
    (continuous_steadyStateCompactMap σ η α β γ d₁ d₂ L hα hβ hL).continuousOn hT_comp
    (constSteadyState_fixedPoint_of_interiorEquilibrium σ η α β γ d₁ d₂ L uStar vStar hα hβ hd₁
      hd₂ hL heq) hd hK_comp hinj
  refine ⟨r₁, hr₁_pos, fun r hr ↦ ?_⟩
  obtain ⟨hsub, huniq, hadm, hidx⟩ := hlin r hr
  refine ⟨hsub.trans hr₀_sub, huniq, hadm, fun N hrem ↦ ?_⟩
  have hfin : FiniteDimensional ℝ (modalCosSubspace L N) :=
    (modalBasis L hL N).finiteDimensional_of_finite
  have hP_mem : ∀ W : SteadyStateSpace L, modalCosProj L hL N W ∈ modalCosSubspace L N :=
    fun W ↦ ⟨PDE.neumannCosProj_mem L hL N W.1, PDE.neumannCosProj_mem L hL N W.2⟩
  have hP_fix : ∀ W ∈ modalCosSubspace L N, modalCosProj L hL N W = W := fun _ ⟨h1, h2⟩ ↦
    Prod.ext (PDE.neumannCosProj_fix L hL N h1) (PDE.neumannCosProj_fix L hL N h2)
  have hproj := (Dynamics.leraySchauderIndex_linear_of_projection hK_comp hinj
    (modalCosProj L hL N) hP_mem hP_fix (steadyStateLinearMap_comp_proj d₁ d₂ L hL J N)
    hrem hr.1).2
  rw [steadyStateLinearMap_sub_det d₁ d₂ L hd₁ hd₂ hL J N] at hproj
  exact hidx.trans hproj

end Papers.arxiv_2302_02582

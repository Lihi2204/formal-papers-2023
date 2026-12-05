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

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCBias
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCSmoothness
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Efficient Bandit GPC Regret Bounds

Formalization of the counterfactual comparator tracking bounds and online stage-cost tracking and
integrability for Bandit GPC from Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic
Model-Free Reinforcement Learning*, arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.dacComparatorSetScaled_one_eq`,
  `Papers.arxiv_2305_17552.stateEnvelope_mono_delta`,
  `Papers.arxiv_2305_17552.abs_dacTraj_cost_sub_windowCostEval_le`,
  `Papers.arxiv_2305_17552.abs_dacTraj_cost_sub_smoothedIdealCost_le`,
  `Papers.arxiv_2305_17552.abs_dacTraj_cost_sub_smoothedIdealCost_le_of_smooth`,
  `Papers.arxiv_2305_17552.bddBelow_sum_dacTraj_cost`: counterfactual DAC comparator tracking
  and boundedness below of the cumulative comparator objective.
- `Papers.arxiv_2305_17552.abs_banditGpc_cost_sub_smoothedIdealCost_le`,
  `Papers.arxiv_2305_17552.integrable_banditGpc_cost`,
  `Papers.arxiv_2305_17552.integrable_sum_banditGpc_cost`,
  `Papers.arxiv_2305_17552.integral_banditGpc_cost_sub_smoothedIdealCost_le_of_smooth`:
  pointwise and expected online cost-tracking bounds and Bochner integrability.

## Source correspondence

- `proofs.tex`: `\label{algo:banditgpc}` (lines 29--46),
  `\label{thm:34}` (lines 63--68), `\label{eq:state_bound}` (line 120),
  `\label{lem:lem6-cassel}` (lines 124--131), `\label{lem:smooth}` (lines 133--139),
  `\label{lem:cost_track}` (lines 147--149), `\label{lem:ogd}` (lines 162--167), and
  `\label{lem:smooth2}` (lines 183--186).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`) (Items 2, 3, and 4).
-/

public section

namespace Papers.arxiv_2305_17552

open Filter Finset MeasureTheory Metric PaperLib ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Comparator and Online Cost-Tracking Bounds -/

section CostTrackingAndIntegrability

/-- At unit scale `R = 1`, `dacComparatorSetScaled` coincides with `Optimization.dacComparatorSet`.
-/
@[simp]
theorem dacComparatorSetScaled_one_eq (h dx du : ℕ) (κ α : ℝ) :
    dacComparatorSetScaled h dx du κ α 1 = Optimization.dacComparatorSet h dx du κ α := by
  ext M
  simp [mem_dacComparatorSetScaled_iff, Optimization.mem_dacComparatorSet_iff]

/-- Monotonicity of `stateEnvelope` in the exploration radius `δ`. -/
theorem stateEnvelope_mono_delta {κ α W R δ₁ δ₂ : ℝ}
    (hκ : 0 ≤ κ) (hα : 0 < α) (hδ : δ₁ ≤ δ₂) :
    stateEnvelope κ α W δ₁ R ≤ stateEnvelope κ α W δ₂ R := by
  rw [stateEnvelope_def, stateEnvelope_def, controlEnvelope_def, controlEnvelope_def]
  exact max_le_max_right 1 (by gcongr)

private lemma delayedOGDTraj_zero_step {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (hKconv : Convex ℝ K)
    {M₀ : H} (hM₀ : M₀ ∈ K) (h : ℕ) (s : ℕ) :
    Optimization.delayedOGDTraj K M₀ 0 h 0 s = M₀ := by
  induction s with
  | zero => exact Optimization.delayedOGDTraj_zero K M₀ 0 h 0
  | succ s ih =>
    rw [Optimization.delayedOGDTraj_succ, ih, Optimization.delayedOGDStep_def, zero_smul, sub_zero]
    exact Optimization.convexProj_eq_self_of_mem hKconv hM₀

/-- Counterfactual stationary DAC trajectory stage-cost truncation bound against `windowCostEval`.
-/
theorem abs_dacTraj_cost_sub_windowCostEval_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du) (hh : 1 ≤ h)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W R G D_xu T : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R) (hG : 0 ≤ G)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSetScaled h dx du κ α R)
    (hXD : stateEnvelope κ α W 0 R ≤ D_xu)
    {t : ℕ} (ht : h - 1 ≤ t)
    (hcx : ∀ x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c t x v - c t y v| ≤ G * D_xu * ‖x - y‖)
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)) :
    |c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t) -
        windowCostEval plant h c w t (dacWindow h w t M)| ≤
      G * D_xu ^ 2 / T := by
  let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one]) (sub_nonneg.mpr hα_le) hR
  let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
  have hM₀ : frobEquiv h du dx M ∈ K := ⟨M, hM, rfl⟩
  have htrack := abs_cost_sub_windowCostEval_le plant hh (fun _ ↦ c t) w 0
    hA hα_pos hα_le hκ_one hB hw (fun _ ↦ by simp) le_rfl hR hG hXD
    (fun _ ↦ hcx) hT hexp le_rfl (frobEquiv h du dx M) hM₀ 0 (Ghat := 0) (fun _ ↦ by simp) ht
  dsimp only at htrack
  have hM_eq : ∀ s : ℕ,
      (frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K (frobEquiv h du dx M) 0 h 0 s) = M :=
    fun s ↦ by
      rw [delayedOGDTraj_zero_step K hK.2.2 hM₀ h s, (frobEquiv h du dx).symm_apply_apply]
  have hu_eq : (fun s ↦ Optimization.dacControl h
      ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K (frobEquiv h du dx M) 0 h 0 s)) w s +
        (0 : ℝ) • (0 : ℕ → EuclideanSpace ℝ (Fin du)) s) =
      fun s ↦ Optimization.dacControl h M w s :=
    funext fun s ↦ by simp [hM_eq s]
  have hx_eq : Optimization.ldsTraj plant 0 (fun s ↦ Optimization.dacControl h M w s)
      (fun k ↦ w k) t = Optimization.dacTraj plant h M w t := by
    rw [Optimization.dacTraj_def]
  rw [hu_eq, hx_eq, hM_eq t] at htrack
  simp only [Pi.zero_apply, zero_smul, add_zero, zero_mul, mul_zero] at htrack
  exact htrack

/-- First-order counterfactual DAC cost approximation bound against `smoothedIdealCost`. -/
theorem abs_dacTraj_cost_sub_smoothedIdealCost_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du) (hh : 1 ≤ h)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R G D_xu T : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hG : 0 ≤ G)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSetScaled h dx du κ α R)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    {t : ℕ} (ht : h - 1 ≤ t)
    (hcx : ∀ x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c t x v - c t y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c t x u - c t x v| ≤ G * D_xu * ‖u - v‖)
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)) :
    |c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t) -
        smoothedIdealCost plant h c w δ t M| ≤
      G * D_xu ^ 2 / T + δ * (h : ℝ) * G * D_xu * κ ^ 3 := by
  have hXD0 : stateEnvelope κ α W 0 R ≤ D_xu :=
    (stateEnvelope_mono_delta (by linarith) hα_pos hδ).trans hXD
  have h1 := abs_dacTraj_cost_sub_windowCostEval_le plant hh c w hA hα_pos hα_le hκ_one hB hw
    hR hG hM hXD0 ht hcx hT hexp
  have hXD_box : κ ^ 2 * (κ * (2 * R * κ ^ 4 * W / α + |δ|) + W) / α ≤ D_xu := by
    rw [abs_of_nonneg hδ, ← controlEnvelope_def]
    exact (le_max_left _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD)
  have h2 := abs_smoothedIdealCost_sub_windowCostEval_le plant c w δ t hA hα_pos hα_le hκ_one hB
    hw hR hM hG hXD_box hcx hcu
  rw [abs_sub_comm, abs_of_nonneg hδ] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Second-order counterfactual DAC cost approximation bound against `smoothedIdealCost` for
`L`-smooth stage costs. -/
theorem abs_dacTraj_cost_sub_smoothedIdealCost_le_of_smooth {dx du h : ℕ} [NeZero du]
    (plant : Optimization.LinearPlant dx du) (hh : 1 ≤ h)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) {κ α W R G L D_xu T : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R) (hG : 0 ≤ G)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSetScaled h dx du κ α R)
    (hXD0 : stateEnvelope κ α W 0 R ≤ D_xu)
    {t : ℕ} (ht : h - 1 ≤ t)
    (hcx : ∀ x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c t x v - c t y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)) :
    |c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t) -
        smoothedIdealCost plant h c w δ t M| ≤
      G * D_xu ^ 2 / T + L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α := by
  have h1 := abs_dacTraj_cost_sub_windowCostEval_le plant hh c w hA hα_pos hα_le hκ_one hB hw
    hR hG hM hXD0 ht hcx hT hexp
  have h2 := abs_smoothedIdealCost_sub_windowCostEval_le_of_smooth plant h c w δ t hA hα_pos
    hα_le hκ_one hB hc_diff hc_lip M
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Nonemptiness of `dacComparatorSetScaled` and boundedness below of the cumulative counterfactual
DAC cost over `Finset.range T`. -/
theorem bddBelow_sum_dacTraj_cost {T dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W R C D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hR : 0 ≤ R)
    (hXD0 : stateEnvelope κ α W 0 R ≤ D_xu)
    (hc_bound : ∀ t x u, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → |c t x u| ≤ C * D_xu ^ 2) :
    (dacComparatorSetScaled h dx du κ α R).Nonempty ∧
      BddBelow ((fun M ↦ ∑ t ∈ Finset.range T,
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t)) ''
        dacComparatorSetScaled h dx du κ α R) := by
  have h0_mem :
      (0 : Fin h → Matrix (Fin du) (Fin dx) ℝ) ∈ dacComparatorSetScaled h dx du κ α R := by
    intro i; simp only [Pi.zero_apply, norm_zero]
    have hκ : 0 ≤ κ := by linarith
    have hsub : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
    positivity
  refine ⟨⟨0, h0_mem⟩, ⟨-(T : ℝ) * (C * D_xu ^ 2), ?_⟩⟩
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB hw
    (n := 0) (fun _ ↦ by simp) le_rfl hR (M := fun _ ↦ M) (fun _ ↦ hM)
    (u := fun s ↦ Optimization.dacControl h M w s) (fun _ ↦ by simp)
  have hterm : ∀ t ∈ Finset.range T,
      -(C * D_xu ^ 2) ≤
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t) := by
    intro t _
    rw [Optimization.dacTraj_def]
    exact neg_le_of_abs_le (hc_bound t _ _ ((hx_b t).trans hXD0)
      ((hu_b t).trans (hUX.trans hXD0)))
  calc -(T : ℝ) * (C * D_xu ^ 2)
      = ∑ _ ∈ Finset.range T, -(C * D_xu ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ Finset.range T,
          c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t) :=
        Finset.sum_le_sum hterm

private lemma abs_windowCostEval_sub_sum_le {dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) {κ α Umax W G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hXD : κ ^ 2 * (κ * Umax + W) / α ≤ D_xu)
    (hcx : ∀ x y a, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖a‖ ≤ D_xu →
      |c t x a - c t y a| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ x a b, ‖x‖ ≤ D_xu → ‖a‖ ≤ D_xu → ‖b‖ ≤ D_xu →
      |c t x a - c t x b| ≤ G * D_xu * ‖a - b‖)
    {u v : Fin h → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ k : Fin h, ‖u k‖ ≤ Umax) (hv : ∀ k : Fin h, ‖v k‖ ≤ Umax) :
    |windowCostEval plant h c w t u - windowCostEval plant h c w t v| ≤
      G * D_xu * κ ^ 3 * ∑ i : Fin h, ‖u i - v i‖ := by
  let path : ℕ → Fin h → EuclideanSpace ℝ (Fin du) := fun m j ↦ if (j : ℕ) < m then u j else v j
  have hpath : ∀ m : ℕ, ∀ j : Fin h, ‖path m j‖ ≤ Umax := fun m j ↦ by
    dsimp only [path]; split_ifs <;> [exact hu j; exact hv j]
  conv_lhs =>
    rw [show v = path 0 by ext j; simp [path], show u = path h by ext j; simp [path, j.isLt],
      ← Finset.sum_range_sub (fun m ↦ windowCostEval plant h c w t (path m)) h]
  calc _ ≤ ∑ m ∈ Finset.range h,
          |windowCostEval plant h c w t (path (m + 1)) -
            windowCostEval plant h c w t (path m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range h,
          (if hm : m < h then G * D_xu * κ ^ 3 * ‖u ⟨m, hm⟩ - v ⟨m, hm⟩‖ else 0) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm; rw [dite_eq_left hm]
        simpa [path] using abs_windowCostEval_sub_le_of_coord plant c w t hA hα_pos hα_le
          hκ_one hB hw hXD hcx hcu ⟨m, hm⟩ (hpath (m + 1)) (hpath m) fun j hj ↦ by
            have hne : (j : ℕ) ≠ m := fun hjm ↦ hj (Fin.ext hjm)
            simp only [path, Nat.lt_succ_iff_lt_or_eq, hne, or_false]
    _ = G * D_xu * κ ^ 3 * ∑ i : Fin h, ‖u i - v i‖ := by
        rw [← Fin.sum_univ_eq_sum_range
            (fun m : ℕ ↦ if hm : m < h then G * D_xu * κ ^ 3 * ‖u ⟨m, hm⟩ - v ⟨m, hm⟩‖ else 0) h,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private lemma banditGpcPolicy_mem_scaled {T dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α R : ℝ}
    (hκ : 0 ≤ κ) (hα_le : α ≤ 1) (hR : 0 ≤ R)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (η δ : ℝ) (s : ℕ) (ω : BanditSampleSpace T du) :
    let hK := frobEquiv_image_props h du dx hκ (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω ∈
      dacComparatorSetScaled h dx du κ α R := by
  intro hK K
  rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h
    (fun r ↦ banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ r ω) s with
    ⟨M', hM', hEq⟩
  have hMEq : banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω = M' := by
    rw [banditGpcPolicy_def, ← hEq, (frobEquiv h du dx).symm_apply_apply]
  exact hMEq ▸ hM'

/-- Pointwise online stage-cost tracking bound between `banditGpcState` / `banditGpcControl` and
`smoothedIdealCost` evaluated at `banditGpcPolicy`. -/
theorem abs_banditGpc_cost_sub_smoothedIdealCost_le {T dx du h : ℕ}
    (hT : 1 ≤ T) (hh : 1 ≤ h)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hcu : ∀ s x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x u - c s x v| ≤ G * D_xu * ‖u - v‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 ≤ η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    {t : ℕ} (ht : h - 1 ≤ t) (ω : BanditSampleSpace T du) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    |c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω) -
        smoothedIdealCost plant h c w δ t
          (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)| ≤
      G * D_xu ^ 2 / (T : ℝ) +
        η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ +
        2 * δ * (h : ℝ) * G * D_xu * κ ^ 3 := by
  intro hK K
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  let g_fn := banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let M_t := banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω
  let n_win : Fin h → EuclideanSpace ℝ (Fin du) := fun k ↦ banditNoise T du (t - (h - 1 - k.1)) ω
  have hpart1 :
      |c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω) -
        windowCostEval plant h c w t (dacWindow h w t M_t + δ • n_win)| ≤
      G * D_xu ^ 2 / (T : ℝ) +
        η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ := by
    have htr := abs_cost_sub_windowCostEval_le plant hh c w (fun s ↦ banditNoise T du s ω)
      hA hα_pos hα_le hκ_one hB hw (fun s ↦ norm_banditNoise_le_one T du s ω) hδ.le hR hG hXD
      hcx hT_pos hexp hη M₀ hM₀ (fun s ↦ g_fn s ω)
      (fun s ↦ norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR
        hC hXD hc_bound M₀ hM₀ s ω) ht
    simpa only [banditGpcState_def, banditGpcControl_def, banditGpcPolicy_def, K, g_fn, M_t, n_win]
      using htr
  have hMt_mem : M_t ∈ dacComparatorSetScaled h dx du κ α R :=
    banditGpcPolicy_mem_scaled plant c w hκ hα_le hR M₀ hM₀ η δ t ω
  have hXD_env : κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α ≤ D_xu :=
    (le_max_left _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD)
  have hu_box : ∀ k : Fin h, ‖(dacWindow h w t M_t + δ • n_win) k‖ ≤ controlEnvelope κ α W δ R :=
    fun k ↦ by
      rw [controlEnvelope_def, Pi.add_apply, Pi.smul_apply, dacWindow_apply]
      have hn_k : ‖δ • n_win k‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ.le]
        exact (mul_le_mul_of_nonneg_left (norm_banditNoise_le_one T du _ ω) hδ.le).trans_eq
          (mul_one δ)
      exact (norm_add_le _ _).trans
        (add_le_add (norm_dacControl_scaled_le hMt_mem hw hR hκ hα_pos hα_le hW _) hn_k)
  have hv_box : ∀ k : Fin h, ‖dacWindow h w t M_t k‖ ≤ controlEnvelope κ α W δ R := fun k ↦ by
    rw [controlEnvelope_def, dacWindow_apply]
    exact (norm_dacControl_scaled_le hMt_mem hw hR hκ hα_pos hα_le hW _).trans (by linarith)
  have hpart2 :
      |windowCostEval plant h c w t (dacWindow h w t M_t + δ • n_win) -
        windowCostEval plant h c w t (dacWindow h w t M_t)| ≤
      δ * (h : ℝ) * G * D_xu * κ ^ 3 := by
    refine (abs_windowCostEval_sub_sum_le plant c w t hA hα_pos hα_le hκ_one hB hw hXD_env
      (hcx t) (hcu t) hu_box hv_box).trans ?_
    have hsum_le : ∑ i : Fin h, ‖(dacWindow h w t M_t + δ • n_win) i - dacWindow h w t M_t i‖ ≤
        (h : ℝ) * δ := by
      calc _ ≤ ∑ _ : Fin h, δ := Finset.sum_le_sum fun i _ ↦ by
            rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul,
              Real.norm_of_nonneg hδ.le]
            exact (mul_le_mul_of_nonneg_left (norm_banditNoise_le_one T du _ ω) hδ.le).trans_eq
              (mul_one δ)
        _ = (h : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hXD_abs : κ ^ 2 * (κ * (2 * R * κ ^ 4 * W / α + |δ|) + W) / α ≤ D_xu := by
    rwa [abs_of_pos hδ, ← controlEnvelope_def]
  have hpart3 := abs_smoothedIdealCost_sub_windowCostEval_le plant c w δ t hA hα_pos hα_le hκ_one
    hB hw hR hMt_mem hG hXD_abs (hcx t) (hcu t)
  rw [abs_sub_comm, abs_of_pos hδ] at hpart3
  have h23 :
      |windowCostEval plant h c w t (dacWindow h w t M_t + δ • n_win) -
        smoothedIdealCost plant h c w δ t M_t| ≤
      2 * δ * (h : ℝ) * G * D_xu * κ ^ 3 :=
    (abs_sub_le _ _ _).trans ((add_le_add hpart2 hpart3).trans_eq (by ring))
  exact (abs_sub_le _ _ _).trans (add_le_add hpart1 h23)

private lemma measurable_banditGpcControl_and_state (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_cont : ∀ s,
      Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    (∀ s : ℕ, Measurable (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s)) ∧
      (∀ s : ℕ, Measurable (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ s)) := by
  have hu : ∀ s : ℕ,
      Measurable (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s) := fun s ↦ by
    let L_dac : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →ₗ[ℝ] EuclideanSpace ℝ (Fin du) :=
      { toFun := fun v ↦ Optimization.dacControl h ((frobEquiv h du dx).symm v) w s
        map_add' := fun u v ↦ by
          simp only [map_add, Optimization.dacControl_def, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            ext a; simp [Optimization.matMulVecEuc_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [map_smul, Optimization.dacControl_def, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            ext a; simp [Optimization.matMulVecEuc_apply, mul_assoc, Finset.mul_sum] }
    have hM_meas : Measurable (fun ω ↦ frobEquiv h du dx
        (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)) :=
      (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hKne hKc hKconv M₀ η δ
        s).1.mono (banditFiltration_le T h du s) le_rfl
    have hn_meas : Measurable (banditNoise T du s) :=
      (stronglyMeasurable_banditNoise_filtration (T := T) (h := h) (du := du) (s := s) (t := s + h)
        le_rfl).measurable.mono (banditFiltration_le T h du (s + h)) le_rfl
    rw [show banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s =
        fun ω ↦ L_dac (frobEquiv h du dx
          (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)) +
          δ • banditNoise T du s ω from funext fun ω ↦ by
      rw [banditGpcControl_def]; simp [L_dac, (frobEquiv h du dx).symm_apply_apply]]
    exact ((LinearMap.continuous_of_finiteDimensional L_dac).measurable.comp hM_meas).add
      (hn_meas.const_smul δ)
  refine ⟨hu, fun s ↦ ?_⟩
  induction s with
  | zero =>
    rw [show banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ 0 = fun _ ↦ 0 from
      funext fun _ ↦ by rw [banditGpcState_def, Optimization.ldsTraj_zero]]
    exact measurable_const
  | succ s ih =>
    let L_next : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin dx) :=
      { toFun := fun p ↦ Optimization.matMulVecEuc plant.A p.1 +
          Optimization.matMulVecEuc plant.B p.2
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Optimization.matMulVecEuc_add]; abel
        map_smul' := fun r p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Optimization.matMulVecEuc_smul,
            RingHom.id_apply, smul_add] }
    rw [show banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ (s + 1) =
        fun ω ↦ L_next (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω,
          banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω) + w s from
      funext fun ω ↦ by
        rw [banditGpcState_def, Optimization.ldsTraj_succ, Optimization.ldsNextState_def]
        rfl]
    exact (((LinearMap.continuous_of_finiteDimensional L_next).add
      continuous_const).measurable).comp (ih.prodMk (hu s))

private lemma abs_banditGpc_cost_le {T dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    |c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
        (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)| ≤
      C * D_xu ^ 2 := by
  intro hK K
  obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB hw
    (fun s ↦ norm_banditNoise_le_one T du s ω) hδ hR
    (fun s ↦ banditGpcPolicy_mem_scaled plant c w (by linarith) hα_le hR M₀ hM₀ η δ s ω)
    (u := fun s ↦ banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω)
    (fun s ↦ banditGpcControl_def T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω)
  rw [banditGpcState_def]
  exact hc_bound t _ _ ((hx_b t).trans hXD) ((hu_b t).trans (hUX.trans hXD))

/-- Bochner integrability of the Bandit GPC stage cost at round `t` under `banditMeasure T h du`. -/
theorem integrable_banditGpc_cost {T dx du h : ℕ} [NeZero du]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_cont : ∀ s,
      Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (t : ℕ) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    Integrable
      (fun ω ↦ c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
        (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
      (banditMeasure T h du) := by
  intro hK K
  obtain ⟨hu_m, hx_m⟩ := measurable_banditGpcControl_and_state T dx du h plant c hc_cont w
    K hK.1 hK.2.1 hK.2.2 M₀ η δ
  have hmeas : Measurable
      (fun ω ↦ c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
        (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)) :=
    (hc_cont t).measurable.comp ((hx_m t).prodMk (hu_m t))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * D_xu ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_banditGpc_cost_le plant c w hA hα_pos hα_le hκ_one hB hw hδ hR hXD hc_bound M₀ hM₀ t ω

private lemma integrable_finset_sum_fun'' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Bochner integrability of the cumulative Bandit GPC cost over `Finset.range T`. -/
theorem integrable_sum_banditGpc_cost {T dx du h : ℕ} [NeZero du]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_cont : ∀ s,
      Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T,
        c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
      (banditMeasure T h du) := by
  intro hK K
  exact integrable_finset_sum_fun'' (Finset.range T) fun t _ ↦
    integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ hR hXD hc_bound
      M₀ hM₀ t

private lemma continuous_windowCostEval {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) {h : ℕ} (hh : 1 ≤ h)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ)
    (hc : Continuous
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)) :
    Continuous (windowCostEval plant h c w t) := by
  let L : (Fin h → EuclideanSpace ℝ (Fin du)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
    { toFun := fun v ↦
        (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
          (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩)),
         v ⟨h - 1, by omega⟩)
      map_add' := fun u v ↦ Prod.ext (by
        dsimp only [Prod.fst_add]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Pi.add_apply, Optimization.matMulVecEuc_add]) rfl
      map_smul' := fun r v ↦ Prod.ext (by
        dsimp only [Prod.smul_fst]; rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Pi.smul_apply, Optimization.matMulVecEuc_smul]) rfl }
  have heq : windowCostEval plant h c w t = fun v ↦
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)
        (L v + (∑ j : Fin (h - 1),
          Optimization.matMulVecEuc (plant.A ^ j.1) (w ((t : ℤ) - 1 - j.1)), 0)) :=
    funext fun v ↦ by
      rw [windowCostEval_apply plant hh]; dsimp only
      congr 1
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
          Optimization.matMulVecEuc_add, Finset.sum_add_distrib]
      · simp [L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [heq]
  exact hc.comp ((LinearMap.continuous_of_finiteDimensional L).add continuous_const)

/-- Expected online stage-cost tracking bound with `O(δ^2)` smoothing error for `L`-smooth costs. -/
theorem integral_banditGpc_cost_sub_smoothedIdealCost_le_of_smooth {T dx du h : ℕ} [NeZero du]
    (hh : 1 ≤ h) {t : ℕ} (ht1 : h - 1 ≤ t) (ht2 : t < T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_cont : ∀ s,
      Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G L D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 ≤ η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    ∫ ω,
        (c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
            (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω) -
          smoothedIdealCost plant h c w δ t
            (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω))
        ∂banditMeasure T h du ≤
      G * D_xu ^ 2 / (T : ℝ) +
        η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ +
        2 * (L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α) := by
  intro hK K
  let P := banditMeasure T h du
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le t) ht2
  have hκ : 0 ≤ κ := by linarith
  have hXD0 : stateEnvelope κ α W 0 R ≤ D_xu :=
    (stateEnvelope_mono_delta hκ hα_pos hδ.le).trans hXD
  let Ghat : ℝ := banditGradBound du h W C D_xu δ
  let B₁ : ℝ := G * D_xu ^ 2 / (T : ℝ) + η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat
  let B₂ : ℝ := L * κ ^ 6 * (h : ℝ) * δ ^ 2 / α
  let M_fn := banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let g_fn := banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let c_on : BanditSampleSpace T du → ℝ := fun ω ↦
    c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
      (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)
  let w_pert : BanditSampleSpace T du → ℝ := fun ω ↦
    windowCostEval plant h c w t
      (dacWindow h w t (M_fn t ω) + δ • fun k : Fin h ↦ banditNoise T du (t - (h - 1 - k.1)) ω)
  let w_det : BanditSampleSpace T du → ℝ := fun ω ↦
    windowCostEval plant h c w t (dacWindow h w t (M_fn t ω))
  let s_id : BanditSampleSpace T du → ℝ := fun ω ↦
    smoothedIdealCost plant h c w δ t (M_fn t ω)
  have hΔ1_pt : ∀ ω, |c_on ω - w_pert ω| ≤ B₁ := fun ω ↦ by
    simpa only [c_on, w_pert, M_fn, B₁, Ghat, banditGpcState_def, banditGpcControl_def,
      banditGpcPolicy_def] using
      abs_cost_sub_windowCostEval_le plant hh c w (fun s ↦ banditNoise T du s ω)
        hA hα_pos hα_le hκ_one hB hw (fun s ↦ norm_banditNoise_le_one T du s ω) hδ.le hR hG hXD
        hcx hT_pos hexp hη M₀ hM₀ (fun s ↦ g_fn s ω)
        (fun s ↦ norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR
          hC hXD hc_bound M₀ hM₀ s ω) ht1
  have hΔ3_pt : ∀ ω, |w_det ω - s_id ω| ≤ B₂ := fun ω ↦ by
    rw [abs_sub_comm]
    exact abs_smoothedIdealCost_sub_windowCostEval_le_of_smooth plant h c w δ t hA hα_pos hα_le
      hκ_one hB hc_diff hc_lip (M_fn t ω)
  have hM_meas : Measurable (fun ω ↦ frobEquiv h du dx (M_fn t ω)) :=
    (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2 M₀ η δ
      t).1.mono (banditFiltration_le T h du t) le_rfl
  have hdac_cont : Continuous (fun v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) ↦
      dacWindow h w t ((frobEquiv h du dx).symm v)) :=
    LinearMap.continuous_of_finiteDimensional
      ((dacWindowLM h w t).comp (frobEquiv h du dx).symm.toLinearMap)
  have heval_cont : Continuous (windowCostEval plant h c w t) :=
    continuous_windowCostEval plant hh c w t (hc_cont t)
  have hn_win_meas : Measurable (fun ω : BanditSampleSpace T du ↦
      fun k : Fin h ↦ banditNoise T du (t - (h - 1 - k.1)) ω) :=
    measurable_pi_iff.mpr fun k ↦
      (stronglyMeasurable_banditNoise_filtration (T := T) (h := h) (du := du)
        (s := t - (h - 1 - k.1)) (t := t + h) (by omega)).measurable.mono
        (banditFiltration_le T h du (t + h)) le_rfl
  have hint_con : Integrable c_on P :=
    integrable_banditGpc_cost plant c hc_cont w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
      hc_bound M₀ hM₀ t
  have hw_pert_meas : Measurable w_pert := by
    rw [show w_pert = fun ω ↦ windowCostEval plant h c w t
        (dacWindow h w t ((frobEquiv h du dx).symm (frobEquiv h du dx (M_fn t ω))) +
          δ • fun k : Fin h ↦ banditNoise T du (t - (h - 1 - k.1)) ω) from
      funext fun ω ↦ by simp [w_pert, (frobEquiv h du dx).symm_apply_apply]]
    exact heval_cont.measurable.comp ((hdac_cont.measurable.comp hM_meas).add
      (hn_win_meas.const_smul δ))
  have hint_wpert : Integrable w_pert P := by
    refine Integrable.of_bound hw_pert_meas.aestronglyMeasurable (C * D_xu ^ 2 + B₁)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hc_b : |c_on ω| ≤ C * D_xu ^ 2 :=
      abs_banditGpc_cost_le plant c w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD hc_bound M₀ hM₀ t ω
    have hsub := hΔ1_pt ω
    rw [abs_sub_comm] at hsub
    have htr : |w_pert ω| ≤ |w_pert ω - c_on ω| + |c_on ω| := by
      have h0 := abs_sub_le (w_pert ω) (c_on ω) 0; rwa [sub_zero, sub_zero] at h0
    linarith
  have hw_det_bdd : ∀ M' ∈ dacComparatorSetScaled h dx du κ α R,
      |windowCostEval plant h c w t (dacWindow h w t M')| ≤
        C * D_xu ^ 2 + G * D_xu ^ 2 / (T : ℝ) := by
    intro M' hM'
    obtain ⟨hu_b, hx_b, hUX⟩ := norm_ldsTraj_scaled_le (plant := plant) hA hα_pos hα_le hκ_one hB
      hw (n := 0) (fun _ ↦ by simp) le_rfl hR (M := fun _ ↦ M') (fun _ ↦ hM')
      (u := fun s ↦ Optimization.dacControl h M' w s) (fun _ ↦ by simp)
    have hc_M' : |c t (Optimization.dacTraj plant h M' w t) (Optimization.dacControl h M' w t)| ≤
        C * D_xu ^ 2 := by
      rw [Optimization.dacTraj_def]
      exact hc_bound t _ _ ((hx_b t).trans hXD0) ((hu_b t).trans (hUX.trans hXD0))
    have htr_M' := abs_dacTraj_cost_sub_windowCostEval_le plant hh c w hA hα_pos hα_le hκ_one hB
      hw hR hG hM' hXD0 ht1 (hcx t) hT_pos hexp
    rw [abs_sub_comm] at htr_M'
    have htr : |windowCostEval plant h c w t (dacWindow h w t M')| ≤
        |windowCostEval plant h c w t (dacWindow h w t M') -
            c t (Optimization.dacTraj plant h M' w t) (Optimization.dacControl h M' w t)| +
          |c t (Optimization.dacTraj plant h M' w t) (Optimization.dacControl h M' w t)| := by
      have h0 := abs_sub_le (windowCostEval plant h c w t (dacWindow h w t M'))
        (c t (Optimization.dacTraj plant h M' w t) (Optimization.dacControl h M' w t)) 0
      rwa [sub_zero, sub_zero] at h0
    linarith
  have hw_det_meas : Measurable w_det := by
    rw [show w_det = fun ω ↦ windowCostEval plant h c w t
        (dacWindow h w t ((frobEquiv h du dx).symm (frobEquiv h du dx (M_fn t ω)))) from
      funext fun ω ↦ by simp [w_det, (frobEquiv h du dx).symm_apply_apply]]
    exact heval_cont.measurable.comp (hdac_cont.measurable.comp hM_meas)
  have hint_wdet : Integrable w_det P := by
    refine Integrable.of_bound hw_det_meas.aestronglyMeasurable
      (C * D_xu ^ 2 + G * D_xu ^ 2 / (T : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hw_det_bdd (M_fn t ω) (banditGpcPolicy_mem_scaled plant c w hκ hα_le hR M₀ hM₀ η δ t ω)
  have hs_id_cont : Continuous (fun v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) ↦
      smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm v)) :=
    continuous_iff_continuousAt.mpr fun v ↦
      (hasGradientAt_smoothedIdealCost plant hh c w hδ t
        (contDiff_one_of_l2_grad_lipschitz hc_diff hc_lip) v).differentiableAt.continuousAt
  have hs_id_meas : Measurable s_id := by
    rw [show s_id = fun ω ↦ smoothedIdealCost plant h c w δ t
        ((frobEquiv h du dx).symm (frobEquiv h du dx (M_fn t ω))) from
      funext fun ω ↦ by simp [s_id, (frobEquiv h du dx).symm_apply_apply]]
    exact hs_id_cont.measurable.comp hM_meas
  have hint_sid : Integrable s_id P := by
    refine Integrable.of_bound hs_id_meas.aestronglyMeasurable
      (C * D_xu ^ 2 + G * D_xu ^ 2 / (T : ℝ) + B₂) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hwd := hw_det_bdd (M_fn t ω)
      (banditGpcPolicy_mem_scaled plant c w hκ hα_le hR M₀ hM₀ η δ t ω)
    have hsub := hΔ3_pt ω
    rw [abs_sub_comm] at hsub
    have htr : |s_id ω| ≤ |s_id ω - w_det ω| + |w_det ω| := by
      have h0 := abs_sub_le (s_id ω) (w_det ω) 0; rwa [sub_zero, sub_zero] at h0
    linarith
  let M_past : ({r : Fin T // r.1 + h ≤ t} → StepSample du) →
      Fin h → Matrix (Fin du) (Fin dx) ℝ :=
    fun p ↦ M_fn t (extendPast T h du t p)
  let Φ : ({r : Fin T // r.1 + h ≤ t} → StepSample du) → (Fin h → StepSample du) → ℝ :=
    fun p win ↦
      windowCostEval plant h c w t
        (dacWindow h w t (M_past p) + δ • fun m : Fin h ↦ stepNoise (win m)) -
      windowCostEval plant h c w t (dacWindow h w t (M_past p))
  have hext_meas : Measurable (extendPast T h du t) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    change Measurable (fun p : {r : Fin T // r.1 + h ≤ t} → StepSample du ↦
      if hr : r.1 + h ≤ t then p ⟨r, hr⟩ else defaultStepSample du)
    split_ifs with hr
    · exact measurable_pi_apply (⟨r, hr⟩ : {r : Fin T // r.1 + h ≤ t})
    · exact measurable_const
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hMp : Measurable (fun q :
        ({r : Fin T // r.1 + h ≤ t} → StepSample du) × (Fin h → StepSample du) ↦
        dacWindow h w t (M_past q.1)) := by
      rw [show (fun q : ({r : Fin T // r.1 + h ≤ t} → StepSample du) × (Fin h → StepSample du) ↦
          dacWindow h w t (M_past q.1)) = fun q ↦
          dacWindow h w t ((frobEquiv h du dx).symm
            (frobEquiv h du dx (M_fn t (extendPast T h du t q.1)))) from
        funext fun q ↦ by simp [M_past, (frobEquiv h du dx).symm_apply_apply]]
      exact hdac_cont.measurable.comp (hM_meas.comp (hext_meas.comp measurable_fst))
    have hwin_n : Measurable (fun q :
        ({r : Fin T // r.1 + h ≤ t} → StepSample du) × (Fin h → StepSample du) ↦
        fun m : Fin h ↦ stepNoise (q.2 m)) :=
      measurable_pi_iff.mpr fun m ↦
        (measurable_stepNoise du).comp ((measurable_pi_apply m).comp measurable_snd)
    exact (heval_cont.measurable.comp (hMp.add (hwin_n.const_smul δ))).sub
      (heval_cont.measurable.comp hMp)
  let C_Φ : ℝ := (C * D_xu ^ 2 + B₁) + (C * D_xu ^ 2 + G * D_xu ^ 2 / (T : ℝ))
  have hΦ_bdd : ∀ p win, ‖Φ p win‖ ≤ C_Φ := by
    intro p win
    rw [Real.norm_eq_abs]
    have hMp_mem : M_past p ∈ dacComparatorSetScaled h dx du κ α R :=
      banditGpcPolicy_mem_scaled plant c w hκ hα_le hR M₀ hM₀ η δ t (extendPast T h du t p)
    have hdet_le := hw_det_bdd (M_past p) hMp_mem
    let ω_win := reconstructSample T h du t hh ht1 ht2 p win
    have hM_rec : M_fn t ω_win = M_past p := by
      dsimp only [M_fn, M_past]
      rw [banditGpcPolicy_def, banditGpcPolicy_def]
      congr 1
      have hcongr : ∀ r, r + h < t → g_fn r ω_win = g_fn r (extendPast T h du t p) := by
        intro r hr
        refine banditGpcGrad_eq_of_eq_le T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ r
          fun q hq ↦ ?_
        have hqh : q.1 + h ≤ t := by omega
        dsimp only [ω_win]
        rw [reconstructSample_apply, extendPast_apply, dite_eq_left hqh, dite_eq_left hqh]
      have htraj_eq : ∀ u ≤ t,
          Optimization.delayedOGDTraj K M₀ η h (fun r ↦ g_fn r ω_win) u =
          Optimization.delayedOGDTraj K M₀ η h (fun r ↦ g_fn r (extendPast T h du t p)) u := by
        intro u hu
        induction u with
        | zero => rfl
        | succ u ihu =>
          rw [Optimization.delayedOGDTraj_succ, Optimization.delayedOGDTraj_succ,
            Optimization.delayedOGDStep_def, Optimization.delayedOGDStep_def,
            ihu (Nat.le_of_succ_le hu)]
          split_ifs with hhu
          · rw [hcongr (u - h) (by omega)]
          · rfl
      exact htraj_eq t le_rfl
    have hn_rec : (fun m : Fin h ↦ stepNoise (win m)) =
        fun k : Fin h ↦ banditNoise T du (t - (h - 1 - k.1)) ω_win := by
      ext k a
      have hk := k.isLt
      rw [banditNoise_def, dite_eq_left (lt_of_le_of_lt (Nat.sub_le _ _) ht2)]
      dsimp only [ω_win]
      rw [reconstructSample_apply, dite_eq_right (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega)]
      exact congrArg (fun m ↦ stepNoise (win m) a) (Fin.ext (by dsimp only; omega))
    have hwpert_eq : windowCostEval plant h c w t
        (dacWindow h w t (M_past p) + δ • fun m : Fin h ↦ stepNoise (win m)) = w_pert ω_win := by
      dsimp only [w_pert]; rw [hM_rec, hn_rec]
    have hpert_le : |w_pert ω_win| ≤ C * D_xu ^ 2 + B₁ := by
      have hc_b := abs_banditGpc_cost_le plant c w hA hα_pos hα_le hκ_one hB hw hδ.le hR hXD
        (η := η) hc_bound M₀ hM₀ t ω_win
      have hsub := hΔ1_pt ω_win
      rw [abs_sub_comm] at hsub
      have htr : |w_pert ω_win| ≤ |w_pert ω_win - c_on ω_win| + |c_on ω_win| := by
        have h0 := abs_sub_le (w_pert ω_win) (c_on ω_win) 0; rwa [sub_zero, sub_zero] at h0
      linarith
    dsimp only [Φ]
    rw [hwpert_eq]
    exact (abs_sub _ _).trans (add_le_add hpert_le hdet_le)
  have hcond := condExp_past_window_ae_eq t hh ht1 ht2 Φ hΦ_meas.stronglyMeasurable hΦ_bdd
  have hcongr_slice :
      (fun ω ↦ Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω)) =
        fun ω ↦ w_pert ω - w_det ω := by
    funext ω
    have hM_ext : M_past (restrictPast T h du t ω) = M_fn t ω := by
      dsimp only [M_past, M_fn]
      rw [banditGpcPolicy_def, banditGpcPolicy_def]
      congr 1
      have hcongr : ∀ r, r + h < t →
          g_fn r (extendPast T h du t (restrictPast T h du t ω)) = g_fn r ω := by
        intro r hr
        refine banditGpcGrad_eq_of_eq_le T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ r
          fun q hq ↦ ?_
        have hqh : q.1 + h ≤ t := by omega
        rw [extendPast_apply, dite_eq_left hqh, restrictPast_def]
      have htraj_eq : ∀ u ≤ t,
          Optimization.delayedOGDTraj K M₀ η h
            (fun r ↦ g_fn r (extendPast T h du t (restrictPast T h du t ω))) u =
          Optimization.delayedOGDTraj K M₀ η h (fun r ↦ g_fn r ω) u := by
        intro u hu
        induction u with
        | zero => rfl
        | succ u ihu =>
          rw [Optimization.delayedOGDTraj_succ, Optimization.delayedOGDTraj_succ,
            Optimization.delayedOGDStep_def, Optimization.delayedOGDStep_def,
            ihu (Nat.le_of_succ_le hu)]
          split_ifs with hhu
          · rw [hcongr (u - h) (by omega)]
          · rfl
      exact htraj_eq t le_rfl
    have hn_ext : (fun m : Fin h ↦ stepNoise (windowSlice T h du t hh ht1 ht2 ω m)) =
        fun k : Fin h ↦ banditNoise T du (t - (h - 1 - k.1)) ω := by
      ext k a
      rw [banditNoise_def, dite_eq_left (lt_of_le_of_lt (Nat.sub_le _ _) ht2), windowSlice_def]
    dsimp only [Φ, w_pert, w_det]
    rw [hM_ext, hn_ext]
  have hF_diff : Differentiable ℝ (windowCostEval plant h c w t) := by
    let L_state : (Fin h → EuclideanSpace ℝ (Fin du)) →L[ℝ]
        EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
              (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩)),
             v ⟨h - 1, by omega⟩)
          map_add' := fun u v ↦ Prod.ext
            (by ext i; simp [Optimization.matMulVecEuc_add, Finset.sum_add_distrib]) rfl
          map_smul' := fun r v ↦ Prod.ext
            (by ext i; simp [Optimization.matMulVecEuc_smul, Finset.smul_sum]) rfl }
    let offset : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      (∑ j : Fin (h - 1),
        Optimization.matMulVecEuc (plant.A ^ j.1) (w ((t : ℤ) - 1 - j.1)), 0)
    rw [show windowCostEval plant h c w t =
        (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2) ∘
          fun v ↦ L_state v + offset from funext fun v ↦ by
      rw [windowCostEval_apply plant hh]; dsimp only [Function.comp_def, L_state, offset,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
        Prod.snd_add]
      congr 1
      · simp only [Optimization.matMulVecEuc_add, Finset.sum_add_distrib]
      · simp]
    exact hc_diff.comp (L_state.differentiable.add (differentiable_const offset))
  have hF_lip := l2_grad_lipschitz_windowCostEval plant h c w t hA hα_pos hα_le hκ_one hB
    hc_diff hc_lip
  have hcond_pt : ∀ p : {r : Fin T // r.1 + h ≤ t} → StepSample du,
      |∫ win : Fin h → StepSample du, Φ p win
          ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)| ≤ B₂ := by
    intro p
    let Fp : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ := fun u ↦
      windowCostEval plant h c w t (dacWindow h w t (M_past p) + u)
    have hFp_diff : Differentiable ℝ Fp := fun u ↦
      (hF_diff (dacWindow h w t (M_past p) + u)).comp u
        ((hasFDerivAt_id u).const_add (dacWindow h w t (M_past p))).differentiableAt
    have hFp_lip : ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
        |(fderiv ℝ Fp u - fderiv ℝ Fp v) ξ| ≤
          (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by
      intro u v ξ
      have hfd : ∀ z, fderiv ℝ Fp z = fderiv ℝ (windowCostEval plant h c w t)
          (dacWindow h w t (M_past p) + z) := fun z ↦ by
        change fderiv ℝ
            ((windowCostEval plant h c w t) ∘ fun y ↦ dacWindow h w t (M_past p) + y) z =
          _
        simpa using ((hF_diff (dacWindow h w t (M_past p) + z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_add (dacWindow h w t (M_past p)))).fderiv
      rw [hfd u, hfd v]
      exact (hF_lip (dacWindow h w t (M_past p) + u) (dacWindow h w t (M_past p) + v) ξ).trans_eq
        (by
          congr 1; congr 1; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Pi.add_apply, add_sub_add_left_eq_sub])
    have hht := abs_integral_hybrid_taylor_sub_le hFp_diff hFp_lip δ
    have hFp0 : Fp 0 = windowCostEval plant h c w t (dacWindow h w t (M_past p)) := by
      simp [Fp]
    have hΦ_eq : (fun win : Fin h → StepSample du ↦ Φ p win) =
        fun win ↦ Fp (fun m ↦ δ • stepNoise (win m)) - Fp 0 := by
      funext win; simp only [Φ, Fp, hFp0]; rfl
    have hint_Fp : Integrable (fun win : Fin h → StepSample du ↦
        Fp (fun m ↦ δ • stepNoise (win m)))
        (Measure.pi fun _ : Fin h ↦ banditStepMeasure h du) := by
      have hcont_Fp : Continuous Fp := hFp_diff.continuous
      have hmeas_Fp : Measurable (fun win : Fin h → StepSample du ↦
          Fp (fun m ↦ δ • stepNoise (win m))) :=
        hcont_Fp.measurable.comp (measurable_pi_iff.mpr fun m ↦
          ((measurable_stepNoise du).comp (measurable_pi_apply m)).const_smul δ)
      refine Integrable.of_bound hmeas_Fp.aestronglyMeasurable
        (C_Φ + (C * D_xu ^ 2 + G * D_xu ^ 2 / (T : ℝ))) (ae_of_all _ fun win ↦ ?_)
      have hΦp := hΦ_bdd p win
      have hdet_p := hw_det_bdd (M_past p)
        (banditGpcPolicy_mem_scaled plant c w hκ hα_le hR M₀ hM₀ η δ t (extendPast T h du t p))
      rw [Real.norm_eq_abs] at hΦp ⊢
      have hsub : Fp (fun m ↦ δ • stepNoise (win m)) = Φ p win +
          windowCostEval plant h c w t (dacWindow h w t (M_past p)) := by
        simp only [Φ, Fp]
        have heq : (dacWindow h w t (M_past p) + fun m ↦ δ • stepNoise (win m)) =
            dacWindow h w t (M_past p) + δ • fun m ↦ stepNoise (win m) := rfl
        rw [heq]; ring
      rw [hsub]
      exact (abs_add_le _ _).trans (add_le_add hΦp hdet_p)
    rw [hΦ_eq, integral_sub hint_Fp (integrable_const (Fp 0)), integral_const, probReal_univ,
      one_smul]
    exact hht.trans_eq (by dsimp only [B₂]; ring)
  have hint_ce_arg : Integrable (fun ω ↦ ∫ win : Fin h → StepSample du,
      Φ (restrictPast T h du t ω) win ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ∫ win : Fin h → StepSample du,
        Φ (restrictPast T h du t ω) win ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)) :=
      (hΦ_meas.stronglyMeasurable.integral_prod_right'.comp_measurable
        (Measurable.of_comap_le (m₁ := banditFiltration T h du t) le_rfl)).mono
        (banditFiltration_le T h du t)
    exact Integrable.of_bound hsm.aestronglyMeasurable B₂
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hcond_pt _)
  have hΔ2 : ∫ ω, (w_pert ω - w_det ω) ∂P ≤ B₂ := by
    rw [← hcongr_slice]
    have hce_int : ∫ ω, Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω) ∂P =
        ∫ ω, P[fun ω' ↦ Φ (restrictPast T h du t ω') (windowSlice T h du t hh ht1 ht2 ω') |
          banditFiltration T h du t] ω ∂P := (integral_condExp (banditFiltration_le T h du t)).symm
    rw [hce_int, ← integral_congr_ae hcond]
    calc ∫ ω, ∫ win : Fin h → StepSample du, Φ (restrictPast T h du t ω) win
            ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du) ∂P
        ≤ ∫ _ : BanditSampleSpace T du, B₂ ∂P :=
          integral_mono hint_ce_arg (integrable_const B₂)
            fun ω ↦ (le_abs_self _).trans (hcond_pt _)
      _ = B₂ := by simp
  have hΔ1 : ∫ ω, (c_on ω - w_pert ω) ∂P ≤ B₁ := by
    calc ∫ ω, (c_on ω - w_pert ω) ∂P
        ≤ ∫ _ : BanditSampleSpace T du, B₁ ∂P :=
          integral_mono (hint_con.sub hint_wpert) (integrable_const B₁)
            fun ω ↦ (le_abs_self _).trans (hΔ1_pt ω)
      _ = B₁ := by simp
  have hΔ3 : ∫ ω, (w_det ω - s_id ω) ∂P ≤ B₂ := by
    calc ∫ ω, (w_det ω - s_id ω) ∂P
        ≤ ∫ _ : BanditSampleSpace T du, B₂ ∂P :=
          integral_mono (hint_wdet.sub hint_sid) (integrable_const B₂)
            fun ω ↦ (le_abs_self _).trans (hΔ3_pt ω)
      _ = B₂ := by simp
  have hsplit : (fun ω ↦ c_on ω - s_id ω) =
      fun ω ↦ (c_on ω - w_pert ω) + (w_pert ω - w_det ω) + (w_det ω - s_id ω) := by
    funext ω; ring
  have hint_12 : Integrable (fun ω ↦ (c_on ω - w_pert ω) + (w_pert ω - w_det ω)) P :=
    (hint_con.sub hint_wpert).add (hint_wpert.sub hint_wdet)
  have hadd1 := integral_add hint_12 (hint_wdet.sub hint_sid)
  have hadd2 := integral_add (hint_con.sub hint_wpert) (hint_wpert.sub hint_wdet)
  dsimp only [Pi.sub_apply] at hadd1 hadd2
  calc ∫ ω, (c_on ω - s_id ω) ∂P
      = ∫ ω, ((c_on ω - w_pert ω) + (w_pert ω - w_det ω) + (w_det ω - s_id ω)) ∂P := by
          rw [hsplit]
    _ = ∫ ω, ((c_on ω - w_pert ω) + (w_pert ω - w_det ω)) ∂P +
          ∫ ω, (w_det ω - s_id ω) ∂P := hadd1
    _ = (∫ ω, (c_on ω - w_pert ω) ∂P + ∫ ω, (w_pert ω - w_det ω) ∂P) +
          ∫ ω, (w_det ω - s_id ω) ∂P := by rw [hadd2]
    _ ≤ (B₁ + B₂) + B₂ := add_le_add (add_le_add hΔ1 hΔ2) hΔ3
    _ = B₁ + 2 * B₂ := by ring

end CostTrackingAndIntegrability

end Papers.arxiv_2305_17552

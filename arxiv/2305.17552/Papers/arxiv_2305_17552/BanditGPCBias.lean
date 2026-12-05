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
public import PaperLib.Optimization.FirstOrder.DelayedGradient.Basic
public import PaperLib.Optimization.Control.Disturbance.Basic
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal Bandit GPC Process, Conditional Gradient Bias, and Warmup-Delayed OGD

Formalization of the causal closed-loop Bandit GPC stochastic process, filtration measurability,
conditional expectation gradient bias (`lem:smooth` part 1), and time-truncated biased delayed OGD
regret (`lem:ogd`) from Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic Model-Free
Reinforcement Learning*, arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.banditGpcGrad`, `Papers.arxiv_2305_17552.banditGpcPolicy`,
  `Papers.arxiv_2305_17552.banditGpcControl`, `Papers.arxiv_2305_17552.banditGpcState`:
  causal delayed projected OGD stochastic gradient, DAC policy, control, and state trajectories.
- `Papers.arxiv_2305_17552.norm_banditGpcGrad_le`: uniform Frobenius bound
  `banditGradBound du h W C D_xu δ` on the causal bandit gradient (`lem:cost_tracking`).
- `Papers.arxiv_2305_17552.measurable_banditGpc_filtration`: adaptedness of
  `banditGpcPolicy ... t` to `banditFiltration T h du t` and of `banditGpcGrad ... t` to
  `banditFiltration T h du (t + h)`.
- `Papers.arxiv_2305_17552.condExp_banditGpcGrad_sub_smoothedIdealCostGrad_ae_le`: almost-sure
  conditional gradient bias bound between `E[g_t | ℱ_t]` and `smoothedIdealCostGrad`
  (`lem:smooth` part 1).
- `Papers.arxiv_2305_17552.integral_sum_Ico_sub_delayedOGDTraj_le`: stochastic biased delayed
  OGD expected regret over `Finset.Ico a T` accounting for initial warmup rounds (`lem:ogd`).

## Source correspondence

- `proofs.tex`: `\label{algo:banditgpc}`, `\label{lem:cost_tracking}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_17552

open Filter Finset MeasureTheory Metric PaperLib ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Causal Bandit GPC Process and Uniform Bounds -/

section CausalProcess

/-- Causal stochastic bandit gradient `g_t(ω)` generated recursively by Bandit GPC along sample
`ω : BanditSampleSpace T du`. -/
noncomputable def banditGpcGrad (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    ℕ → BanditSampleSpace T du → EuclideanSpace ℝ (Fin h × Fin du × Fin dx)
  | t, ω =>
    let g_prev : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) := fun s ↦
      if _ : s < t then banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω else 0
    let M_traj : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ := fun s ↦
      (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h g_prev s)
    let u_traj : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦
      Optimization.dacControl h (M_traj s) w s + δ • banditNoise T du s ω
    let x_traj : ℕ → EuclideanSpace ℝ (Fin dx) :=
      Optimization.ldsTraj plant 0 u_traj (fun k ↦ w k)
    frobEquiv h du dx
      (banditGradEst h δ (c t (x_traj t) (u_traj t))
        (fun s ↦ banditNoise T du s ω) w (banditSelWeight T h du t ω) t)
termination_by t _ => t

/-- Causal Bandit GPC DAC policy `M_t(ω)` at round `t`. -/
noncomputable def banditGpcPolicy (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) : Fin h → Matrix (Fin du) (Fin dx) ℝ :=
  (frobEquiv h du dx).symm
    (Optimization.delayedOGDTraj K M₀ η h
      (fun s ↦ banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω) t)

/-- Definitional unfolding of `banditGpcPolicy`. -/
theorem banditGpcPolicy_def (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω =
      (frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h
          (fun s ↦ banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω) t) := rfl

/-- Causal Bandit GPC control action `u_t(ω)` at round `t`. -/
noncomputable def banditGpcControl (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) : EuclideanSpace ℝ (Fin du) :=
  Optimization.dacControl h
    (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω) w t +
    δ • banditNoise T du t ω

/-- Definitional unfolding of `banditGpcControl`. -/
theorem banditGpcControl_def (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω =
      Optimization.dacControl h
        (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω) w t +
        δ • banditNoise T du t ω := rfl

/-- Causal Bandit GPC closed-loop state `x_t(ω)` at round `t`. -/
noncomputable def banditGpcState (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) : EuclideanSpace ℝ (Fin dx) :=
  Optimization.ldsTraj plant 0
    (fun s ↦ banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
    (fun k ↦ w k) t

/-- Definitional unfolding of `banditGpcState`. -/
theorem banditGpcState_def (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω =
      Optimization.ldsTraj plant 0
        (fun s ↦ banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
        (fun k ↦ w k) t := rfl

private lemma delayedOGDTraj_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (K : Set H) (M₀ : H) (η : ℝ) (h : ℕ) {g₁ g₂ : ℕ → H} {s : ℕ}
    (hg : ∀ r, r + h < s → g₁ r = g₂ r) :
    Optimization.delayedOGDTraj K M₀ η h g₁ s =
      Optimization.delayedOGDTraj K M₀ η h g₂ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Optimization.delayedOGDTraj_succ, Optimization.delayedOGDTraj_succ,
      Optimization.delayedOGDStep_def, Optimization.delayedOGDStep_def,
      ih fun r hr ↦ hg r (by omega)]
    split_ifs with hs
    · rw [hg (s - h) (by omega)]
    · rfl

private lemma ldsTraj_congr {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin du)}
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) {t : ℕ} (hu : ∀ s < t, u₁ s = u₂ s) :
    Optimization.ldsTraj plant x₀ u₁ w t = Optimization.ldsTraj plant x₀ u₂ w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Optimization.ldsTraj_succ, Optimization.ldsTraj_succ, ih fun s hs ↦ hu s (by omega),
      hu t (Nat.lt_succ_self t)]

/-- Unfolding identity expressing `banditGpcGrad` directly in terms of `banditGpcState` and
`banditGpcControl`. -/
theorem banditGpcGrad_eq (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω =
      frobEquiv h du dx
        (banditGradEst h δ
          (c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
            (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω))
          (fun s ↦ banditNoise T du s ω) w (banditSelWeight T h du t ω) t) := by
  conv_lhs => rw [banditGpcGrad]
  have hM_congr : ∀ s ≤ t,
      (frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h
          (fun r ↦ if _ : r < t then
            banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ r ω else 0) s) =
      banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω := fun s hs ↦ by
    rw [banditGpcPolicy_def]
    congr 1
    refine delayedOGDTraj_congr K M₀ η h fun r hr ↦ ?_
    rw [dite_eq_left (by omega)]
  have hu_congr : ∀ s ≤ t,
      Optimization.dacControl h ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h
          (fun r ↦ if _ : r < t then
            banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ r ω else 0) s)) w s +
        δ • banditNoise T du s ω =
      banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω := fun s hs ↦ by
    rw [hM_congr s hs, banditGpcControl_def]
  have hx_congr :
      Optimization.ldsTraj plant 0 (fun s ↦ Optimization.dacControl h ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h
          (fun r ↦ if _ : r < t then
            banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ r ω else 0) s)) w s +
        δ • banditNoise T du s ω) (fun k ↦ w k) t =
      banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω := by
    rw [banditGpcState_def]
    exact ldsTraj_congr plant 0 _ fun s hs ↦ hu_congr s hs.le
  dsimp only
  rw [hx_congr, hu_congr t le_rfl]

/-- Uniform Frobenius norm bound `banditGradBound du h W C D_xu δ` on `banditGpcGrad` along any
trajectory (`lem:cost_tracking`). -/
theorem norm_banditGpcGrad_le (T dx du h : ℕ) (hh : 1 ≤ h)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    ‖banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω‖ ≤
      banditGradBound du h W C D_xu δ := by
  intro hK K
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hGhat_nn : 0 ≤ banditGradBound du h W C D_xu δ := by
    rw [banditGradBound_def]; positivity
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let g_trunc : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) := fun s ↦
      if hs : s < t then banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω else 0
    have hg_trunc_bdd : ∀ s : ℕ, ‖g_trunc s‖ ≤ banditGradBound du h W C D_xu δ := fun s ↦ by
      dsimp only [g_trunc]; split_ifs with hs
      · exact ih s hs
      · simpa using hGhat_nn
    let M_tr : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ := fun s ↦
      (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h g_trunc s)
    let u_tr : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦
      Optimization.dacControl h (M_tr s) w s + δ • banditNoise T du s ω
    have hM_mem : ∀ s : ℕ, M_tr s ∈ dacComparatorSetScaled h dx du κ α R := fun s ↦ by
      rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h g_trunc s with
        ⟨M', hM', hEq⟩
      exact (by dsimp only [M_tr]; rw [← hEq, (frobEquiv h du dx).symm_apply_apply] :
        M_tr s = M') ▸ hM'
    obtain ⟨hu_bound, hx_bound, hUX⟩ := norm_ldsTraj_scaled_le hA hα_pos hα_le hκ_one hB hw
      (fun s ↦ norm_banditNoise_le_one T du s ω) hδ.le hR hM_mem (fun _ ↦ rfl)
    have hcost_le :
        |c t (Optimization.ldsTraj plant 0 u_tr (fun k ↦ w k) t) (u_tr t)| ≤ C * D_xu ^ 2 :=
      hc_bound t _ _ ((hx_bound t).trans hXD) ((hu_bound t).trans (hUX.trans hXD))
    have hgrad_le := norm_frobEquiv_banditGradEst_le (dw := dx) hh hδ hW hC hD hcost_le
      (fun s ↦ banditNoise T du s ω) (fun s ↦ norm_banditNoise_le_one T du s ω) w hw
      (banditSelWeight T h du t ω) (banditSelWeight_nonneg T h du t ω)
      (sum_banditSelWeight_le T h du t ω) t
    conv_lhs => rw [banditGpcGrad]
    exact hgrad_le

end CausalProcess

/-! ### 2. Filtration Measurability and Past-Window Factorization -/

section FiltrationAndFactorization

/-- Congruence of `banditGpcGrad ... t` under agreeing trajectory prefixes on `r ≤ t`. -/
theorem banditGpcGrad_eq_of_eq_le (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    ∀ (t : ℕ) {ω₁ ω₂ : BanditSampleSpace T du},
      (∀ r : Fin T, r.1 ≤ t → ω₁ r = ω₂ r) →
      banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω₁ =
        banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω₂ := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ω₁ ω₂ hω
    have hg_eq : ∀ s < t,
        banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω₁ =
          banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω₂ :=
      fun s hs ↦ ih s hs fun r hr ↦ hω r (hr.trans hs.le)
    have hnoise_eq : ∀ s ≤ t, banditNoise T du s ω₁ = banditNoise T du s ω₂ := fun s hs ↦ by
      rw [banditNoise_def, banditNoise_def]; split_ifs with hlt
      · rw [hω ⟨s, hlt⟩ hs]
      · rfl
    have hM_eq : ∀ s ≤ t,
        banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω₁ =
          banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω₂ := fun s hs ↦ by
      rw [banditGpcPolicy_def, banditGpcPolicy_def]
      congr 1
      exact delayedOGDTraj_congr K M₀ η h fun r hr ↦ hg_eq r (by omega)
    have hu_eq : ∀ s ≤ t,
        banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω₁ =
          banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω₂ := fun s hs ↦ by
      rw [banditGpcControl_def, banditGpcControl_def, hM_eq s hs, hnoise_eq s hs]
    have hx_eq :
        banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω₁ =
          banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω₂ := by
      rw [banditGpcState_def, banditGpcState_def]
      exact ldsTraj_congr plant 0 _ fun s hs ↦ hu_eq s hs.le
    have hsel_eq : banditSelWeight T h du t ω₁ = banditSelWeight T h du t ω₂ := by
      ext k; rw [banditSelWeight_def, banditSelWeight_def]; congr 1; ext m
      split_ifs with hm
      · rw [hω ⟨t - (h - 1 - m.1), hm⟩ (Nat.sub_le _ _)]
      · rfl
    rw [banditGpcGrad_eq, banditGpcGrad_eq, hx_eq, hu_eq t le_rfl, hsel_eq]
    congr 1; ext j a b
    simp only [banditGradEst_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hnoise_eq (t - (h - 1 - k.1)) (Nat.sub_le _ _)]

private lemma measurable_banditNoise_filt {T h du s t : ℕ} (hst : s + h ≤ t) :
    Measurable[banditFiltration T h du t] (banditNoise T du s) :=
  (stronglyMeasurable_banditNoise_filtration hst).measurable

private lemma measurable_banditSelWeight_filt {T h du t : ℕ} (k : Fin h) :
    Measurable[banditFiltration T h du (t + h)] (fun ω ↦ banditSelWeight T h du t ω k) := by
  let ψ : (Fin h → Bool) → ℝ := fun b ↦ windowBoolWeight h b k
  have hψ : Measurable ψ := Measurable.of_discrete
  have hb : Measurable[banditFiltration T h du (t + h)]
      (fun (ω : BanditSampleSpace T du) (m : Fin h) ↦
        if hm : t - (h - 1 - m.1) < T then (ω ⟨t - (h - 1 - m.1), hm⟩).1 else false) := by
    refine (@measurable_pi_iff _ _ _ (banditFiltration T h du (t + h)) _).mpr fun m ↦ ?_
    by_cases hm : t - (h - 1 - m.1) < T
    · simp only [dite_eq_left hm]
      have hle : t - (h - 1 - m.1) + h ≤ t + h := Nat.add_le_add_right (Nat.sub_le _ _) h
      refine measurable_banditFiltration_of_factor (g := fun p ↦ (p ⟨⟨_, hm⟩, hle⟩).1) ?_
        (fun _ ↦ rfl)
      exact measurable_fst.comp (measurable_pi_apply _)
    · simp only [dite_eq_right hm]; exact measurable_const
  exact hψ.comp hb

private lemma measurable_frobEquiv {h du dw : ℕ} :
    Measurable (frobEquiv h du dw :
      (Fin h → Matrix (Fin du) (Fin dw) ℝ) → EuclideanSpace ℝ (Fin h × Fin du × Fin dw)) :=
  (LinearMap.continuous_of_finiteDimensional (frobEquiv h du dw).toLinearMap).measurable

private lemma measurable_frobEquiv_symm {h du dw : ℕ} :
    Measurable ((frobEquiv h du dw).symm :
      EuclideanSpace ℝ (Fin h × Fin du × Fin dw) → Fin h → Matrix (Fin du) (Fin dw) ℝ) :=
  (LinearMap.continuous_of_finiteDimensional (frobEquiv h du dw).symm.toLinearMap).measurable

private lemma measurable_dacControl_frob {h dx du : ℕ} (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (t : ℕ) :
    Measurable (fun v : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) ↦
      Optimization.dacControl h ((frobEquiv h du dx).symm v) w t) := by
  let L : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →ₗ[ℝ] EuclideanSpace ℝ (Fin du) :=
    { toFun := fun v ↦ Optimization.dacControl h ((frobEquiv h du dx).symm v) w t
      map_add' := fun u v ↦ by
        simp only [map_add, Optimization.dacControl_def]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          ext a; simp [Optimization.matMulVecEuc_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [map_smul, Optimization.dacControl_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          ext a; simp [Optimization.matMulVecEuc_apply, mul_assoc, Finset.mul_sum] }
  exact (LinearMap.continuous_of_finiteDimensional L).measurable

private lemma measurable_outerProd_left {du dx : ℕ} (y : EuclideanSpace ℝ (Fin dx)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin du) ↦ outerProd x y) := by
  let L : EuclideanSpace ℝ (Fin du) →ₗ[ℝ] Matrix (Fin du) (Fin dx) ℝ :=
    { toFun := fun x ↦ outerProd x y
      map_add' := fun u v ↦ by ext a b; simp [outerProd_apply, add_mul]
      map_smul' := fun r x ↦ by ext a b; simp [outerProd_apply, mul_assoc] }
  exact (LinearMap.continuous_of_finiteDimensional L).measurable

private lemma measurable_ldsNextState {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (w : EuclideanSpace ℝ (Fin dx)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
      Optimization.ldsNextState plant p.1 p.2 w) := by
  let L : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin dx) :=
    { toFun := fun p ↦ Optimization.matMulVecEuc plant.A p.1 +
        Optimization.matMulVecEuc plant.B p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Optimization.matMulVecEuc_add]; abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Optimization.matMulVecEuc_smul,
          RingHom.id_apply, smul_add] }
  exact ((LinearMap.continuous_of_finiteDimensional L).add continuous_const).measurable

private lemma measurable_ldsNextState_comp {Ω : Type*} [MeasurableSpace Ω]
    {dx du : ℕ} (plant : Optimization.LinearPlant dx du) (w : EuclideanSpace ℝ (Fin dx))
    {x : Ω → EuclideanSpace ℝ (Fin dx)} {u : Ω → EuclideanSpace ℝ (Fin du)}
    (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun ω ↦ Optimization.ldsNextState plant (x ω) (u ω) w) := by
  change Measurable ((fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
    Optimization.ldsNextState plant p.1 p.2 w) ∘ fun ω ↦ (x ω, u ω))
  exact (measurable_ldsNextState plant w).comp (hx.prodMk hu)

private lemma measurable_cost_comp {Ω : Type*} {m : MeasurableSpace Ω} {dx du : ℕ}
    {ct : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hc : Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ ct p.1 p.2))
    {x : Ω → EuclideanSpace ℝ (Fin dx)} {u : Ω → EuclideanSpace ℝ (Fin du)}
    (hx : Measurable[m] x) (hu : Measurable[m] u) :
    Measurable[m] (fun ω ↦ ct (x ω) (u ω)) :=
  @Measurable.comp Ω _ _ m _ _ _ _ hc.measurable (@Measurable.prodMk Ω m _ _ _ _ _ _ hx hu)

/-- Adaptedness of the causal Bandit GPC process: for every `t : ℕ`,
`ω ↦ frobEquiv h du dx (banditGpcPolicy ... t ω)` is measurable with respect to
`banditFiltration T h du t`, and `banditGpcGrad ... t` is measurable with respect to
`banditFiltration T h du (t + h)`. -/
theorem measurable_banditGpc_filtration (T dx du h : ℕ)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_cont : ∀ t,
      Continuous (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) (t : ℕ) :
    Measurable[banditFiltration T h du t]
        (fun ω ↦ frobEquiv h du dx
          (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)) ∧
      Measurable[banditFiltration T h du (t + h)]
        (banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ t) := by
  have hproj_cont : Continuous (Optimization.convexProj K) :=
    (Optimization.lipschitzWith_one_convexProj hKne hKc hKconv).continuous
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hM_all : ∀ s ≤ t, Measurable[banditFiltration T h du s]
        (fun ω ↦ frobEquiv h du dx
          (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)) := by
      intro s hs
      induction s with
      | zero =>
        simp only [banditGpcPolicy_def, Optimization.delayedOGDTraj_zero,
          (frobEquiv h du dx).apply_symm_apply]
        exact measurable_const
      | succ s ihs =>
        simp only [banditGpcPolicy_def, (frobEquiv h du dx).apply_symm_apply,
          Optimization.delayedOGDTraj_succ, Optimization.delayedOGDStep_def]
        refine hproj_cont.measurable.comp (Measurable.sub ?_ (Measurable.const_smul ?_ η))
        · have hprev := (ihs (Nat.le_of_succ_le hs)).mono
            (banditFiltration_mono (Nat.le_succ s)) le_rfl
          simp only [banditGpcPolicy_def, (frobEquiv h du dx).apply_symm_apply] at hprev
          exact hprev
        · by_cases hhs : h ≤ s
          · simp only [ite_eq_left hhs]
            have hgrad : Measurable[banditFiltration T h du s]
                (banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ (s - h)) := by
              have h0 := (ih (s - h) (by omega)).2
              rwa [show (s - h) + h = s by omega] at h0
            exact hgrad.mono (banditFiltration_mono (Nat.le_succ s)) le_rfl
          · simp only [ite_eq_right hhs]; exact measurable_const
    refine ⟨hM_all t le_rfl, ?_⟩
    have hu_all : ∀ s ≤ t, Measurable[banditFiltration T h du (t + h)]
        (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s) := fun s hs ↦ by
      rw [show banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s =
        fun ω ↦ Optimization.dacControl h ((frobEquiv h du dx).symm (frobEquiv h du dx
          (banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω))) w s +
          δ • banditNoise T du s ω from funext fun ω ↦ by
        rw [banditGpcControl_def, (frobEquiv h du dx).symm_apply_apply]]
      exact ((measurable_dacControl_frob w s).comp
        ((hM_all s hs).mono (banditFiltration_mono (by omega)) le_rfl)).add
        ((measurable_banditNoise_filt (t := t + h) (by omega)).const_smul δ)
    have hx_all : ∀ s ≤ t, Measurable[banditFiltration T h du (t + h)]
        (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ s) := by
      intro s hs
      induction s with
      | zero =>
        rw [show banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ 0 =
          fun _ ↦ 0 from funext fun _ ↦ rfl]
        exact measurable_const
      | succ s ihs =>
        rw [show banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ (s + 1) = fun ω ↦
            Optimization.ldsNextState plant
              (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
              (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
              (w s) from funext fun ω ↦ by
          rw [banditGpcState_def, Optimization.ldsTraj_succ]; rfl]
        exact @measurable_ldsNextState_comp _ (banditFiltration T h du (t + h)) _ _ plant (w s)
          _ _ (ihs (Nat.le_of_succ_le hs)) (hu_all s (Nat.le_of_succ_le hs))
    have hc_meas : Measurable[banditFiltration T h du (t + h)] (fun ω ↦
        c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)) :=
      measurable_cost_comp (hc_cont t) (hx_all t le_rfl) (hu_all t le_rfl)
    have hgrad_eq : banditGpcGrad T dx du h plant c w K hKne hKc hKconv M₀ η δ t = fun ω ↦
        ((du : ℝ) / δ * c t (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)
          (banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ t ω)) •
          ∑ k : Fin h, banditSelWeight T h du t ω k •
            frobEquiv h du dx (fun j : Fin h ↦
              outerProd (banditNoise T du (t - (h - 1 - k.1)) ω)
                (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))) := by
      funext ω; rw [banditGpcGrad_eq, banditGradEst_def, map_smul, map_sum]
      simp only [map_smul]
    rw [hgrad_eq]
    refine (hc_meas.const_smul ((du : ℝ) / δ)).smul
      (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    refine (measurable_banditSelWeight_filt k).smul (measurable_frobEquiv.comp ?_)
    refine (@measurable_pi_iff _ _ _ (banditFiltration T h du (t + h)) _).mpr fun j ↦
      (measurable_outerProd_left _).comp ?_
    exact measurable_banditNoise_filt (t := t + h) (by omega)

/-- Default fallback coordinate sample `(false, 0, e₀)` for out-of-window completion. -/
noncomputable def defaultStepSample (du : ℕ) [NeZero du] : StepSample du :=
  (false, 0, ⟨EuclideanSpace.single ⟨0, NeZero.pos du⟩ (1 : ℝ), by simp⟩)

/-- Right inverse extending a past-window history `r + h ≤ t` to a full sample space trajectory. -/
noncomputable def extendPast (T h du t : ℕ) [NeZero du]
    (p : {r : Fin T // r.1 + h ≤ t} → StepSample du) : BanditSampleSpace T du :=
  fun r ↦ if hr : r.1 + h ≤ t then p ⟨r, hr⟩ else defaultStepSample du

/-- Unapplied definitional unfolding of `extendPast`. -/
theorem extendPast_def (T h du t : ℕ) [NeZero du]
    (p : {r : Fin T // r.1 + h ≤ t} → StepSample du) :
    extendPast T h du t p =
      fun r ↦ if hr : r.1 + h ≤ t then p ⟨r, hr⟩ else defaultStepSample du := rfl

/-- Pointwise evaluation of `extendPast`. -/
@[simp, grind =]
theorem extendPast_apply (T h du t : ℕ) [NeZero du]
    (p : {r : Fin T // r.1 + h ≤ t} → StepSample du) (r : Fin T) :
    extendPast T h du t p r =
      if hr : r.1 + h ≤ t then p ⟨r, hr⟩ else defaultStepSample du := rfl

/-- `restrictPast T h du t` is a left inverse of `extendPast T h du t`. -/
theorem restrictPast_extendPast (T h du t : ℕ) [NeZero du]
    (p : {r : Fin T // r.1 + h ≤ t} → StepSample du) :
    restrictPast T h du t (extendPast T h du t p) = p := by
  rw [restrictPast_def]; funext ⟨r, hr⟩; rw [extendPast_apply, dite_eq_left hr]

/-- Any map measurable with respect to `banditFiltration T h du t` into a `MeasurableSingletonClass`
space factors measurably through `restrictPast T h du t`. -/
theorem factor_restrictPast {T h du t : ℕ} [NeZero du] {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : BanditSampleSpace T du → α}
    (hf : Measurable[banditFiltration T h du t] f) :
    Measurable (f ∘ extendPast T h du t) ∧
      ∀ ω, f ω = (f ∘ extendPast T h du t) (restrictPast T h du t ω) := by
  have hmeas : Measurable (f ∘ extendPast T h du t) := by
    intro s hs; rw [banditFiltration_def] at hf
    obtain ⟨U, hU, hpre⟩ := hf hs
    rw [Set.preimage_comp, ← hpre, ← Set.preimage_comp,
      show restrictPast T h du t ∘ extendPast T h du t = id from
        funext (restrictPast_extendPast T h du t), Set.preimage_id]
    exact hU
  refine ⟨hmeas, fun ω ↦ ?_⟩
  rw [banditFiltration_def] at hf
  obtain ⟨U, _, hpre⟩ :=
    hf (measurableSet_singleton (f (extendPast T h du t (restrictPast T h du t ω))))
  have h1 : extendPast T h du t (restrictPast T h du t ω) ∈
      f ⁻¹' {f (extendPast T h du t (restrictPast T h du t ω))} := Set.mem_singleton _
  rw [← hpre, Set.mem_preimage, restrictPast_extendPast] at h1
  have h2 : ω ∈ f ⁻¹' {f (extendPast T h du t (restrictPast T h du t ω))} := by
    rw [← hpre]; exact h1
  exact Set.mem_singleton_iff.mp h2

/-- Reconstruct a trajectory in `BanditSampleSpace T du` from past coordinates (`r + h ≤ t`) and
an `h`-step window slice ending at `t`. -/
noncomputable def reconstructSample (T h du t : ℕ) [NeZero du] (_hh : 1 ≤ h) (_ht1 : h - 1 ≤ t)
    (_ht2 : t < T) (p : {r : Fin T // r.1 + h ≤ t} → StepSample du)
    (win : Fin h → StepSample du) : BanditSampleSpace T du :=
  fun r ↦ if hr1 : r.1 + h ≤ t then p ⟨r, hr1⟩
    else if hr2 : r.1 ≤ t then win ⟨r.1 - (t - (h - 1)), by omega⟩
    else defaultStepSample du

/-- Unapplied definitional unfolding of `reconstructSample`. -/
theorem reconstructSample_def (T h du t : ℕ) [NeZero du] (hh : 1 ≤ h) (ht1 : h - 1 ≤ t)
    (ht2 : t < T) (p : {r : Fin T // r.1 + h ≤ t} → StepSample du)
    (win : Fin h → StepSample du) :
    reconstructSample T h du t hh ht1 ht2 p win =
      fun r ↦ if hr1 : r.1 + h ≤ t then p ⟨r, hr1⟩
        else if hr2 : r.1 ≤ t then win ⟨r.1 - (t - (h - 1)), by omega⟩
        else defaultStepSample du := rfl

/-- Pointwise evaluation of `reconstructSample`. -/
@[simp, grind =]
theorem reconstructSample_apply (T h du t : ℕ) [NeZero du] (hh : 1 ≤ h) (ht1 : h - 1 ≤ t)
    (ht2 : t < T) (p : {r : Fin T // r.1 + h ≤ t} → StepSample du)
    (win : Fin h → StepSample du) (r : Fin T) :
    reconstructSample T h du t hh ht1 ht2 p win r =
      if hr1 : r.1 + h ≤ t then p ⟨r, hr1⟩
      else if hr2 : r.1 ≤ t then win ⟨r.1 - (t - (h - 1)), by omega⟩
      else defaultStepSample du := rfl

private lemma reconstructSample_self (T h du t : ℕ) [NeZero du] (hh : 1 ≤ h) (ht1 : h - 1 ≤ t)
    (ht2 : t < T) (ω : BanditSampleSpace T du) {r : Fin T} (hr : r.1 ≤ t) :
    reconstructSample T h du t hh ht1 ht2 (restrictPast T h du t ω)
      (windowSlice T h du t hh ht1 ht2 ω) r = ω r := by
  rw [reconstructSample_apply]
  by_cases hr1 : r.1 + h ≤ t
  · rw [dite_eq_left hr1]; rfl
  · rw [dite_eq_right hr1, dite_eq_left hr, windowSlice_def]
    dsimp only; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma reconstructSample_window (T h du t : ℕ) [NeZero du] (hh : 1 ≤ h) (ht1 : h - 1 ≤ t)
    (ht2 : t < T) (p : {r : Fin T // r.1 + h ≤ t} → StepSample du)
    (win : Fin h → StepSample du) (m : Fin h) :
    reconstructSample T h du t hh ht1 ht2 p win
      ⟨t - (h - 1 - m.1), lt_of_le_of_lt (Nat.sub_le _ _) ht2⟩ = win m := by
  have hm := m.isLt
  rw [reconstructSample_apply, dite_eq_right (by dsimp only; omega),
    dite_eq_left (by dsimp only; omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

private lemma measurable_reconstructSample (T h du t : ℕ) [NeZero du] (hh : 1 ≤ h) (ht1 : h - 1 ≤ t)
    (ht2 : t < T) :
    Measurable (Function.uncurry (reconstructSample T h du t hh ht1 ht2)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  change Measurable (fun q :
      ({r : Fin T // r.1 + h ≤ t} → StepSample du) × (Fin h → StepSample du) ↦
    if hr1 : r.1 + h ≤ t then q.1 ⟨r, hr1⟩
    else if hr2 : r.1 ≤ t then q.2 ⟨r.1 - (t - (h - 1)), by omega⟩
    else defaultStepSample du)
  split_ifs with hr1 hr2
  · exact (measurable_pi_apply (⟨r, hr1⟩ : {r : Fin T // r.1 + h ≤ t})).comp measurable_fst
  · exact (measurable_pi_apply (⟨r.1 - (t - (h - 1)), by omega⟩ : Fin h)).comp measurable_snd
  · exact measurable_const

end FiltrationAndFactorization

/-! ### 3. Conditional Bias Bound (`lem:smooth`) and Delayed OGD over `Ico a T` -/

section ConditionalBiasAndIcoOGD

/-- **Conditional gradient bias bound (`lem:smooth` part 1)**: for `1 ≤ h` and `h - 1 ≤ t < T`,
the conditional expectation of `banditGpcGrad ... t` given `banditFiltration T h du t` tracks
`smoothedIdealCostGrad ... (banditGpcPolicy ... t ω)` within
`(4 * du * h^2 * W / δ) * (G * D_xu^2 / T + η * G * D_xu * W * κ^3 * h^3 * Ghat)`
almost surely. -/
theorem condExp_banditGpcGrad_sub_smoothedIdealCostGrad_ae_le {T dx du h : ℕ} [NeZero du]
    (hh : 1 ≤ h) {t : ℕ} (ht1 : h - 1 ≤ t) (ht2 : t < T)
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {κ α W δ R C G D_xu η : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W δ R ≤ D_xu)
    (hc_bound : ∀ s x v, ‖x‖ ≤ D_xu → ‖v‖ ≤ D_xu → |c s x v| ≤ C * D_xu ^ 2)
    (hcx : ∀ s x y v, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖v‖ ≤ D_xu →
      |c s x v - c s y v| ≤ G * D_xu * ‖x - y‖)
    (hexp : (2 * κ ^ 3 * (T : ℝ) : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (hη : 0 ≤ η)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R) :
    let hK := frobEquiv_image_props h du dx (κ := κ) (by linarith [hκ_one])
      (sub_nonneg.mpr hα_le) hR
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    ∀ᵐ ω ∂banditMeasure T h du,
      ‖(banditMeasure T h du)[
          banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t |
          banditFiltration T h du t] ω -
        smoothedIdealCostGrad plant h c w δ t
          (banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω)‖ ≤
        (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) *
          (G * D_xu ^ 2 / (T : ℝ) +
            η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * banditGradBound du h W C D_xu δ) := by
  intro hK K
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le t) ht2
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hD : 0 ≤ D_xu :=
    zero_le_one.trans ((le_max_right _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD))
  have hc_cont : ∀ s, Continuous
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2) :=
    fun s ↦ continuousOn_univ.mp ((hc_conv s).continuousOn isOpen_univ)
  let Ghat : ℝ := banditGradBound du h W C D_xu δ
  let g_fn := banditGpcGrad T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let M_fn := banditGpcPolicy T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ
  let Φ : ({r : Fin T // r.1 + h ≤ t} → StepSample du) → (Fin h → StepSample du) →
      EuclideanSpace ℝ (Fin h × Fin du × Fin dx) :=
    fun p win ↦ g_fn t (reconstructSample T h du t hh ht1 ht2 p win)
  have hg_meas : Measurable (g_fn t) :=
    (measurable_banditGpc_filtration T dx du h plant c hc_cont w K hK.1 hK.2.1 hK.2.2 M₀ η δ
      t).2.mono (banditFiltration_le T h du (t + h)) le_rfl
  have hΦ_sm : StronglyMeasurable (Function.uncurry Φ) :=
    (hg_meas.comp (measurable_reconstructSample T h du t hh ht1 ht2)).stronglyMeasurable
  have hΦ_bdd : ∀ p win, ‖Φ p win‖ ≤ Ghat := fun p win ↦
    norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR hC hXD
      hc_bound M₀ hM₀ t _
  have hcond := condExp_past_window_ae_eq t hh ht1 ht2 Φ hΦ_sm hΦ_bdd
  have hcongr_ω :
      (fun ω ↦ Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω)) = g_fn t :=
    funext fun ω ↦ banditGpcGrad_eq_of_eq_le T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t
      fun r hr ↦ reconstructSample_self T h du t hh ht1 ht2 ω hr
  rw [hcongr_ω] at hcond
  filter_upwards [hcond] with ω hω_cond
  rw [← hω_cond]
  let ε_tr : ℝ := G * D_xu ^ 2 / (T : ℝ) + η * G * D_xu * W * κ ^ 3 * (h : ℝ) ^ 3 * Ghat
  have hGhat_nn : 0 ≤ Ghat := by
    dsimp only [Ghat]; rw [banditGradBound_def]; positivity
  have hε_tr_nn : 0 ≤ ε_tr := by positivity
  let μWin := Measure.pi fun _ : Fin h ↦ banditStepMeasure h du
  let F_win : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ := fun v ↦
    windowCostEval plant h c w t (dacWindow h w t (M_fn t ω) + δ • v)
  let Φ_id : (Fin h → StepSample du) → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) := fun win ↦
    frobEquiv h du dx (banditGradEst h δ (F_win (fun m ↦ stepNoise (win m)))
      (fun s ↦ if hm : t - (h - 1) ≤ s ∧ s ≤ t then stepNoise (win ⟨s - (t - (h - 1)), by omega⟩)
        else 0)
      w (windowBoolWeight h (fun m ↦ (win m).1)) t)
  have hF_win_meas : Measurable F_win := by
    have hcont_eval : Continuous (windowCostEval plant h c w t) := by
      let L : (Fin h → EuclideanSpace ℝ (Fin du)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
        { toFun := fun v ↦
            (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
              (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩)),
             v ⟨h - 1, by omega⟩)
          map_add' := fun u v ↦ Prod.ext (by
            dsimp only [Prod.fst_add]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [Pi.add_apply, Optimization.matMulVecEuc_add]) rfl
          map_smul' := fun r v ↦ Prod.ext (by
            dsimp only [Prod.smul_fst]
            rw [RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [Pi.smul_apply, Optimization.matMulVecEuc_smul]) rfl }
      have heq_eval : windowCostEval plant h c w t = fun v ↦ (fun p :
          EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)
          (L v + (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
            (w ((t : ℤ) - 1 - j.1)), 0)) := funext fun v ↦ by
        rw [windowCostEval_apply plant hh]; dsimp only
        congr 1
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
            Optimization.matMulVecEuc_add, Finset.sum_add_distrib]
        · simp [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [heq_eval]
      exact (hc_cont t).comp
        ((LinearMap.continuous_of_finiteDimensional L).add continuous_const)
    exact (hcont_eval.comp (continuous_const.add (continuous_id.const_smul δ))).measurable
  have hF_win_bdd : ∃ CF : ℝ, ∀ v : Fin h → EuclideanSpace ℝ (Fin du),
      (∀ m, ‖v m‖ ≤ 1) → |F_win v| ≤ CF := by
    refine ⟨C * D_xu ^ 2, fun v hv ↦ ?_⟩
    have hM_mem : M_fn t ω ∈ dacComparatorSetScaled h dx du κ α R := by
      rcases Optimization.delayedOGDTraj_mem K hK.1 hK.2.1 hK.2.2 M₀ hM₀ η h
        (fun s ↦ g_fn s ω) t with ⟨M', hM', hEq⟩
      have hMEq : M_fn t ω = M' := by
        dsimp only [M_fn, banditGpcPolicy]
        rw [← hEq, (frobEquiv h du dx).symm_apply_apply]
      exact hMEq ▸ hM'
    let v_tot : Fin h → EuclideanSpace ℝ (Fin du) := fun m ↦ dacWindow h w t (M_fn t ω) m + δ • v m
    have hv_tot_bdd : ∀ m : Fin h, ‖v_tot m‖ ≤ controlEnvelope κ α W δ R := fun m ↦ by
      rw [controlEnvelope_def]
      calc ‖dacWindow h w t (M_fn t ω) m + δ • v m‖
          ≤ ‖dacWindow h w t (M_fn t ω) m‖ + ‖δ • v m‖ := norm_add_le _ _
        _ ≤ 2 * R * κ ^ 4 * W / α + δ * 1 := by
            refine add_le_add (norm_dacControl_scaled_le hM_mem hw hR (by linarith) hα_pos
              hα_le hW _) ?_
            rw [norm_smul, Real.norm_of_nonneg hδ.le]; exact mul_le_mul_of_nonneg_left (hv m) hδ.le
        _ = 2 * R * κ ^ 4 * W / α + δ := by ring
    have hU_nn : 0 ≤ controlEnvelope κ α W δ R := by rw [controlEnvelope_def]; positivity
    have hU_le_D : controlEnvelope κ α W δ R ≤ D_xu := by
      have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
      have hκU : controlEnvelope κ α W δ R ≤ κ * controlEnvelope κ α W δ R := by nlinarith
      exact (calc controlEnvelope κ α W δ R = 1 * (1 * controlEnvelope κ α W δ R + 0) / 1 := by ring
        _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α := by gcongr).trans
        ((le_max_left _ 1).trans hXD)
    have hx_le : ‖∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
        (Optimization.matMulVecEuc plant.B (v_tot ⟨h - 2 - j.1, by omega⟩) +
          w ((t : ℤ) - 1 - j.1))‖ ≤ D_xu := by
      have hsub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
      calc _ ≤ ∑ j : Fin (h - 1), ‖Optimization.matMulVecEuc (plant.A ^ j.1)
              (Optimization.matMulVecEuc plant.B (v_tot ⟨h - 2 - j.1, by omega⟩) +
                w ((t : ℤ) - 1 - j.1))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (h - 1), (κ ^ 2 * (1 - α) ^ j.1) *
              (κ * controlEnvelope κ α W δ R + W) := Finset.sum_le_sum fun j _ ↦ by
            refine (Optimization.norm_matMulVecEuc_le _ _).trans (mul_le_mul
              (hA.norm_pow_le (by linarith) hsub_nn j.1) ?_ (norm_nonneg _) (by positivity))
            calc _ ≤ ‖Optimization.matMulVecEuc plant.B (v_tot _)‖ + ‖w _‖ := norm_add_le _ _
              _ ≤ ‖plant.B‖ * ‖v_tot _‖ + W :=
                  add_le_add (Optimization.norm_matMulVecEuc_le _ _) (hw _)
              _ ≤ κ * controlEnvelope κ α W δ R + W :=
                  add_le_add (mul_le_mul hB (hv_tot_bdd _) (norm_nonneg _) (by linarith)) le_rfl
        _ = κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) *
              ∑ k ∈ Finset.range (h - 1), (1 - α) ^ k := by
            rw [Fin.sum_univ_eq_sum_range (fun k ↦ (κ ^ 2 * (1 - α) ^ k) *
              (κ * controlEnvelope κ α W δ R + W)) (h - 1), Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) * (1 / α) :=
            mul_le_mul_of_nonneg_left (Optimization.sum_one_sub_pow_le (h - 1) hα_pos hα_le)
              (by positivity)
        _ = κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α := by ring
        _ ≤ D_xu := (le_max_left _ 1).trans ((stateEnvelope_def κ α W δ R).symm ▸ hXD)
    dsimp only [F_win]; rw [windowCostEval_apply plant hh]
    exact hc_bound t _ _ hx_le ((hv_tot_bdd ⟨h - 1, by omega⟩).trans hU_le_D)
  obtain ⟨CF, hCF⟩ := hF_win_bdd
  have hΦ_id_eq : ∫ win : Fin h → StepSample du, Φ_id win ∂μWin =
      smoothedIdealCostGrad plant h c w δ t (M_fn t ω) := by
    let L_outer : Fin h → EuclideanSpace ℝ (Fin du) →L[ℝ]
        EuclideanSpace ℝ (Fin h × Fin du × Fin dx) := fun k ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ frobEquiv h du dx (fun j : Fin h ↦
            outerProd v (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))))
          map_add' := fun u v ↦ by
            rw [← map_add]; congr 1; ext j a b; simp [outerProd_apply, add_mul]
          map_smul' := fun r v ↦ by
            rw [← map_smul]; congr 1; ext j a b; simp [outerProd_apply, mul_assoc] }
    have hΦ_decomp : ∀ win : Fin h → StepSample du, Φ_id win =
        ((du : ℝ) / δ) • ∑ k : Fin h, L_outer k
          ((windowBoolWeight h (fun m ↦ (win m).1) k * F_win (fun m ↦ stepNoise (win m))) •
            stepNoise (win k)) := fun win ↦ by
      apply (frobEquiv h du dx).symm.injective
      ext j a b
      simp only [Φ_id, L_outer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, map_smul, map_sum, LinearEquiv.symm_apply_apply, Pi.smul_apply,
        Matrix.smul_apply, Finset.sum_apply, Matrix.sum_apply, smul_eq_mul, banditGradEst_apply,
        outerProd_apply]
      have hterm : ∀ k : Fin h,
          (if hm : t - (h - 1) ≤ t - (h - 1 - k.1) ∧ t - (h - 1 - k.1) ≤ t then
            stepNoise (win ⟨t - (h - 1 - k.1) - (t - (h - 1)), by omega⟩) else 0) a =
          stepNoise (win k) a := fun k ↦ by
        split_ifs with hm
        · exact congrArg (fun m ↦ stepNoise (win m) a) (Fin.ext (by dsimp only; omega))
        · exfalso; exact hm ⟨by omega, Nat.sub_le _ _⟩
      simp_rw [hterm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_term : ∀ k : Fin h, Integrable (fun win : Fin h → StepSample du ↦
        (windowBoolWeight h (fun m ↦ (win m).1) k * F_win (fun m ↦ stepNoise (win m))) •
          stepNoise (win k)) μWin := fun k ↦ by
      have hnoise_meas : Measurable (fun win : Fin h → StepSample du ↦
          fun m : Fin h ↦ stepNoise (win m)) :=
        measurable_pi_iff.mpr fun m ↦ (measurable_stepNoise du).comp (measurable_pi_apply m)
      have hmeas : Measurable (fun win : Fin h → StepSample du ↦
          (windowBoolWeight h (fun m ↦ (win m).1) k * F_win (fun m ↦ stepNoise (win m))) •
            stepNoise (win k)) :=
        (((Measurable.of_discrete (f := fun b : Fin h → Bool ↦ windowBoolWeight h b k)).comp
          (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m))).mul
          (hF_win_meas.comp hnoise_meas)).smul
          ((measurable_stepNoise du).comp (measurable_pi_apply k))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (4 * (h : ℝ) * max CF 0)
        (ae_of_all _ fun win ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (windowBoolWeight_nonneg h _ k)]
      have hwt : windowBoolWeight h (fun m ↦ (win m).1) k ≤ 4 * (h : ℝ) :=
        (Finset.single_le_sum (fun j _ ↦ windowBoolWeight_nonneg h _ j) (Finset.mem_univ k)).trans
          (sum_windowBoolWeight_le h _)
      have hF_le := (hCF _ fun m ↦ norm_stepNoise_le_one (win m)).trans (le_max_left CF 0)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hwt hF_le (abs_nonneg _) (by positivity))
        (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left (norm_stepNoise_le_one (win k))
        (by positivity)).trans_eq (mul_one _))
    simp_rw [hΦ_decomp]
    rw [integral_smul, integral_finsetSum Finset.univ fun k _ ↦
      (L_outer k).integrable_comp (hint_term k)]
    rw [smoothedIdealCostGrad_def, map_sum]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(L_outer k).integral_comp_comm (hint_term k),
      integral_hybrid_window_eq F_win hF_win_meas hCF k]
    simp only [L_outer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_smul]; congr 1; ext j a b
    dsimp only [F_win]
    simp only [Pi.smul_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, outerProd_apply]
    simp_rw [show ∀ (z : Fin h → EuclideanSpace ℝ (Fin du))
        (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1),
        (fun m ↦ dacWindow h w t (M_fn t ω) m +
          δ • Function.update z k (ν : EuclideanSpace ℝ (Fin du)) m) =
        dacWindow h w t (M_fn t ω) + δ • Function.update z k (ν : EuclideanSpace ℝ (Fin du))
      from fun _ _ ↦ rfl]
    ring
  have hΦ_diff : ∀ win : Fin h → StepSample du, ‖Φ (restrictPast T h du t ω) win - Φ_id win‖ ≤
      (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * ε_tr := by
    intro win
    let ω' := reconstructSample T h du t hh ht1 ht2 (restrictPast T h du t ω) win
    have hM_ω' : M_fn t ω' = M_fn t ω := by
      dsimp only [M_fn]; rw [banditGpcPolicy_def, banditGpcPolicy_def]
      congr 1
      refine delayedOGDTraj_congr K M₀ η h fun r hr ↦ ?_
      exact banditGpcGrad_eq_of_eq_le T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ r
        fun q hq ↦ by
          dsimp only [ω']
          rw [reconstructSample_apply, dite_eq_left (by omega)]; rfl
    let g_tr : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) :=
      fun s ↦ if _ : s < t then g_fn s ω' else 0
    have hg_tr_bdd : ∀ s : ℕ, ‖g_tr s‖ ≤ Ghat := fun s ↦ by
      dsimp only [g_tr]; split_ifs
      · exact norm_banditGpcGrad_le T dx du h hh plant c w hA hα_pos hα_le hκ_one hB hw hδ hR
          hC hXD hc_bound M₀ hM₀ s ω'
      · rw [norm_zero]; exact hGhat_nn
    have hM_tr_eq : ∀ s : ℕ, s ≤ t →
        (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h g_tr s) =
          M_fn s ω' := fun s hs ↦ by
      dsimp only [M_fn]; rw [banditGpcPolicy_def]; congr 1
      refine delayedOGDTraj_congr K M₀ η h fun r hr ↦ ?_
      dsimp only [g_tr]; rw [dite_eq_left (by omega)]
    let u_tr : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦
      Optimization.dacControl h ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h g_tr s)) w s +
      δ • banditNoise T du s ω'
    have hu_tr_eq : ∀ s ≤ t,
        u_tr s = banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ s ω' :=
      fun s hs ↦ by dsimp only [u_tr]; rw [hM_tr_eq s hs, banditGpcControl_def]
    have hx_tr_eq : Optimization.ldsTraj plant 0 u_tr (fun k ↦ w k) t =
        banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω' := by
      rw [banditGpcState_def]; exact ldsTraj_congr plant 0 _ fun s hs ↦ hu_tr_eq s hs.le
    have htrack := abs_cost_sub_windowCostEval_le plant hh c w (fun s ↦ banditNoise T du s ω')
      hA hα_pos hα_le hκ_one hB hw (fun s ↦ norm_banditNoise_le_one T du s ω') hδ.le hR hG hXD
      hcx hT_pos hexp hη M₀ hM₀ g_tr hg_tr_bdd ht1
    dsimp only at htrack
    have hu_t_eq : Optimization.dacControl h ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h g_tr t)) w t +
        δ • banditNoise T du t ω' =
        banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω' :=
      hu_tr_eq t le_rfl
    rw [hx_tr_eq, hu_t_eq, hM_tr_eq t le_rfl, hM_ω'] at htrack
    have hnoise_win : ∀ k : Fin h,
        banditNoise T du (t - (h - 1 - k.1)) ω' = stepNoise (win k) := fun k ↦ by
      rw [banditNoise_def, dite_eq_left (lt_of_le_of_lt (Nat.sub_le _ _) ht2)]
      dsimp only [ω']; rw [reconstructSample_window]
    have hwin_eq :
        (dacWindow h w t (M_fn t ω) + δ • fun k : Fin h ↦ banditNoise T du (t - (h - 1 - k.1)) ω') =
        (dacWindow h w t (M_fn t ω) + δ • fun m : Fin h ↦ stepNoise (win m)) := by
      congr 1; ext k a; simp [hnoise_win k]
    rw [hwin_eq] at htrack
    have hsel_eq : banditSelWeight T h du t ω' = windowBoolWeight h (fun m ↦ (win m).1) := by
      ext k; rw [banditSelWeight_def]; congr 1; ext m
      rw [dite_eq_left (lt_of_le_of_lt (Nat.sub_le _ _) ht2)]
      dsimp only [ω']; rw [reconstructSample_window]
    have hdiff_eq : Φ (restrictPast T h du t ω) win - Φ_id win =
        frobEquiv h du dx (banditGradEst h δ
          (c t (banditGpcState T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω')
            (banditGpcControl T dx du h plant c w K hK.1 hK.2.1 hK.2.2 M₀ η δ t ω') -
            F_win (fun m ↦ stepNoise (win m)))
          (fun s ↦ if hm : t - (h - 1) ≤ s ∧ s ≤ t then
            stepNoise (win ⟨s - (t - (h - 1)), by omega⟩) else 0)
          w (windowBoolWeight h (fun m ↦ (win m).1)) t) := by
      dsimp only [Φ, Φ_id, g_fn]
      rw [show reconstructSample T h du t hh ht1 ht2 (restrictPast T h du t ω) win = ω' from rfl,
        banditGpcGrad_eq, ← map_sub]
      congr 1; ext j a b
      simp only [Matrix.sub_apply, Pi.sub_apply, banditGradEst_apply, hsel_eq]
      have hterm : ∀ k : Fin h, banditNoise T du (t - (h - 1 - k.1)) ω' a =
          (if hm : t - (h - 1) ≤ t - (h - 1 - k.1) ∧ t - (h - 1 - k.1) ≤ t then
            stepNoise (win ⟨t - (h - 1 - k.1) - (t - (h - 1)), by omega⟩) else 0) a := fun k ↦ by
        rw [hnoise_win k, dite_eq_left ⟨by omega, Nat.sub_le _ _⟩]
        exact congrArg (fun m ↦ stepNoise (win m) a) (Fin.ext (by dsimp only; omega))
      simp_rw [hterm]; ring
    rw [hdiff_eq]
    have hbound_diff := norm_frobEquiv_banditGradEst_le (dw := dx) (C := ε_tr) (D_xu := 1)
      hh hδ hW hε_tr_nn zero_le_one (by simpa only [mul_one, one_pow] using htrack)
      (fun s ↦ if hm : t - (h - 1) ≤ s ∧ s ≤ t then
        stepNoise (win ⟨s - (t - (h - 1)), by omega⟩) else 0)
      (fun s ↦ by split_ifs <;> [exact norm_stepNoise_le_one _; simp]) w hw
      (windowBoolWeight h (fun m ↦ (win m).1)) (windowBoolWeight_nonneg h _)
      (sum_windowBoolWeight_le h _) t
    calc _ ≤ banditGradBound du h W ε_tr 1 δ := hbound_diff
      _ = (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * ε_tr := by
          rw [banditGradBound_def]; ring
  have hint1 :
      Integrable (fun win : Fin h → StepSample du ↦ Φ (restrictPast T h du t ω) win) μWin :=
    Integrable.of_bound
      ((hΦ_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (max Ghat 0) (ae_of_all _ fun win ↦ (hΦ_bdd _ win).trans (le_max_left _ _))
  have hint2 : Integrable Φ_id μWin := by
    have h1 : Integrable (fun win : Fin h → StepSample du ↦
        Φ (restrictPast T h du t ω) win - Φ_id win) μWin := by
      have hdiff_meas : Measurable (fun win : Fin h → StepSample du ↦
          Φ (restrictPast T h du t ω) win - Φ_id win) := by
        refine (hΦ_sm.measurable.comp (measurable_const.prodMk measurable_id)).sub ?_
        have hnoise_win_meas : Measurable (fun win : Fin h → StepSample du ↦
            fun m : Fin h ↦ stepNoise (win m)) :=
          measurable_pi_iff.mpr fun m ↦ (measurable_stepNoise du).comp (measurable_pi_apply m)
        have hF_meas : Measurable (fun win : Fin h → StepSample du ↦
            F_win (fun m ↦ stepNoise (win m))) := hF_win_meas.comp hnoise_win_meas
        have hsel_meas : ∀ k : Fin h, Measurable (fun win : Fin h → StepSample du ↦
            windowBoolWeight h (fun m ↦ (win m).1) k) := fun k ↦
          (Measurable.of_discrete (f := fun b : Fin h → Bool ↦ windowBoolWeight h b k)).comp
            (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m))
        let Φ_rw : (Fin h → StepSample du) → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) :=
          fun win ↦ ((du : ℝ) / δ * F_win (fun m ↦ stepNoise (win m))) •
            ∑ k : Fin h, windowBoolWeight h (fun m ↦ (win m).1) k •
              frobEquiv h du dx (fun j ↦ outerProd
                (if hm : t - (h - 1) ≤ t - (h - 1 - k.1) ∧ t - (h - 1 - k.1) ≤ t then
                  stepNoise (win ⟨t - (h - 1 - k.1) - (t - (h - 1)), by omega⟩) else 0)
                (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ))))
        have heq_id : Φ_id = Φ_rw := funext fun win ↦ by
          dsimp only [Φ_id, Φ_rw, banditGradEst_def]
          rw [map_smul, map_sum]; refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [map_smul]
        rw [heq_id]
        refine (hF_meas.const_smul ((du : ℝ) / δ)).smul
          (Finset.measurable_sum Finset.univ fun k _ ↦ (hsel_meas k).smul
            (measurable_frobEquiv.comp (measurable_pi_iff.mpr fun j ↦
              (measurable_outerProd_left _).comp ?_)))
        split_ifs
        · exact (measurable_stepNoise du).comp (measurable_pi_apply _)
        · exact measurable_const
      exact Integrable.of_bound hdiff_meas.aestronglyMeasurable
        ((4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * ε_tr) (ae_of_all _ hΦ_diff)
    have h2 : Φ_id = fun win ↦ Φ (restrictPast T h du t ω) win -
        (Φ (restrictPast T h du t ω) win - Φ_id win) := funext fun _ ↦ (sub_sub_cancel _ _).symm
    exact h2 ▸ hint1.sub h1
  rw [← hΦ_id_eq, ← integral_sub hint1 hint2]
  calc ‖∫ win, (Φ (restrictPast T h du t ω) win - Φ_id win) ∂μWin‖
      ≤ ∫ win, ‖Φ (restrictPast T h du t ω) win - Φ_id win‖ ∂μWin :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Fin h → StepSample du,
          (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * ε_tr ∂μWin :=
        integral_mono (hint1.sub hint2).norm (integrable_const _) hΦ_diff
    _ = (4 * (du : ℝ) * (h : ℝ) ^ 2 * W / δ) * ε_tr := by
        rw [integral_const, probReal_univ, one_smul]

private lemma sub_le_inner_of_convexOn_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {gradf : H → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ z, HasGradientAt f (gradf z) z) (x y : H) :
    f x - f y ≤ ⟪gradf x, x - y⟫_ℝ := by
  have hslope : ∀ s ∈ Ioo (0 : ℝ) 1, (f (x + s • (y - x)) - f x) / s ≤ f y - f x := by
    intro s hs
    have hmem : (1 - s) • x + s • y = x + s • (y - x) := by module
    have hconv := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    simp only [smul_eq_mul, hmem] at hconv; rw [div_le_iff₀ hs.1]; linarith
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf x))
      (x + (0 : ℝ) • (y - x)) := by simpa using (hf_grad x).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) ⟪gradf x, y - x⟫_ℝ 0 := by
    convert hf0.comp_hasDerivAt 0
      (hasDerivAt_iff_isLittleO_nhds_zero.mpr (by simp) :
        HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) 0) using 1 <;> rfl
  have htend : Tendsto (fun s : ℝ ↦ (f (x + s • (y - x)) - f x) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradf x, y - x⟫_ℝ) := by
    simpa [div_eq_inv_mul] using hcomp.tendsto_slope_zero_right
  have hlim := le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  have hneg : ⟪gradf x, x - y⟫_ℝ = -⟪gradf x, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

private lemma norm_gradient_le_of_convexOn_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {gradf : H → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ z, HasGradientAt f (gradf z) z) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : H) R, ‖gradf x‖ ≤ C := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf_grad z).differentiableAt.continuousAt
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : H) (R + 1)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hf_cont.continuousOn
  obtain ⟨zmin, _, hzmin⟩ := (isCompact_closedBall (0 : H) (R + 1)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hf_cont.continuousOn
  rw [isMaxOn_iff] at hzmax
  rw [isMinOn_iff] at hzmin
  refine ⟨f zmax - f zmin, fun x hx ↦ ?_⟩
  by_cases hgx : gradf x = 0
  · simp only [hgx, norm_zero]
    have h0 : (0 : H) ∈ Metric.closedBall (0 : H) (R + 1) :=
      Metric.mem_closedBall_self (by linarith)
    linarith [hzmin 0 h0, hzmax 0 h0]
  · set v : H := (‖gradf x‖)⁻¹ • gradf x
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgx)]
    have hxv_mem : x + v ∈ Metric.closedBall (0 : H) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact (norm_add_le x v).trans (by linarith)
    have hsub := sub_le_inner_of_convexOn_hasGradientAt hf_conv hf_grad x (x + v)
    have hinner : ⟪gradf x, x - (x + v)⟫_ℝ = -‖gradf x‖ := by
      rw [show x - (x + v) = -v by abel, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hne0 : ‖gradf x‖ ≠ 0 := norm_ne_zero_iff.mpr hgx
      field_simp
    have hmax := hzmax (x + v) hxv_mem
    have hmin := hzmin x (Metric.closedBall_subset_closedBall (by linarith) hx)
    linarith

private lemma stronglyMeasurable_gradient_comp {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    {m : MeasurableSpace Ω} {f : H → ℝ} {gradf : H → H}
    (hf_grad : ∀ z, HasGradientAt f (gradf z) z) {M : Ω → H} (hM : StronglyMeasurable[m] M) :
    StronglyMeasurable[m] (fun ω ↦ gradf (M ω)) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf_grad z).differentiableAt.continuousAt
  set b := stdOrthonormalBasis ℝ H
  have hcoord : ∀ i : Fin (Module.finrank ℝ H),
      StronglyMeasurable[m] (fun ω ↦ ⟪b i, gradf (M ω)⟫_ℝ) := fun i ↦ by
    let φ : ℕ → Ω → ℝ := fun n ω ↦
      (1 / ((n : ℝ) + 1))⁻¹ * (f (M ω + (1 / ((n : ℝ) + 1)) • b i) - f (M ω))
    have hφ_sm : ∀ n : ℕ, StronglyMeasurable[m] (φ n) := fun n ↦
      (by fun_prop : Continuous fun x : H ↦
        (1 / ((n : ℝ) + 1))⁻¹ * (f (x + (1 / ((n : ℝ) + 1)) • b i) - f x)).comp_stronglyMeasurable
        hM
    have hφ_tendsto : Tendsto φ atTop (𝓝 (fun ω ↦ ⟪b i, gradf (M ω)⟫_ℝ)) := by
      rw [tendsto_pi_nhds]; intro ω
      have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf (M ω)))
          (M ω + (0 : ℝ) • b i) := by simpa using (hf_grad (M ω)).hasFDerivAt
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (M ω + s • b i)) ⟪gradf (M ω), b i⟫_ℝ 0 := by
        convert hf0.comp_hasDerivAt 0
          (hasDerivAt_iff_isLittleO_nhds_zero.mpr (by simp) :
            HasDerivAt (fun s : ℝ ↦ M ω + s • b i) (b i) 0) using 1 <;> rfl
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity))
      rw [real_inner_comm]
      simpa [φ, Function.comp_def, smul_eq_mul] using hcomp.tendsto_slope_zero.comp hinv
    exact stronglyMeasurable_of_tendsto atTop hφ_sm hφ_tendsto
  rw [show (fun ω ↦ gradf (M ω)) =
      fun ω ↦ ∑ i : Fin (Module.finrank ℝ H), ⟪b i, gradf (M ω)⟫_ℝ • b i from
    funext fun ω ↦ (b.sum_repr' (gradf (M ω))).symm]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)

private lemma integrable_inner_of_integrable_bdd {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → H} (hY : Integrable Y P) (hZ_sm : StronglyMeasurable Z)
    {C : ℝ} (hZ_bdd : ∀ ω, ‖Z ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.prodMk hZ_sm.aestronglyMeasurable)
  refine Integrable.mono' (hY.norm.const_mul C) hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪Y ω, Z ω⟫_ℝ| ≤ ‖Y ω‖ * ‖Z ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Y ω‖ * C := mul_le_mul_of_nonneg_left (hZ_bdd ω) (norm_nonneg _)
    _ = C * ‖Y ω‖ := by ring

private lemma integrable_finset_sum_fun' {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun' {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Time-truncated stochastic biased delayed OGD regret (`lem:ogd`)**: over `t ∈ Finset.Ico a T`
(`a ≤ T`), if conditional gradient bias, convexity/differentiability, and adaptedness hold on
`Finset.Ico a T` and all gradients satisfy `‖g t ω‖ ≤ G`, then expected regret over
`Finset.Ico a T` is bounded by `2 * ε * R * T + 2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T +`
`2 * a * R * G`. -/
theorem integral_sum_Ico_sub_delayedOGDTraj_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ t, F t ≤ m₀)
    (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (f : ℕ → H → ℝ) (gradf : ℕ → H → H) {a T : ℕ} (haT : a ≤ T)
    (hf_conv : ∀ t ∈ Finset.Ico a T, ConvexOn ℝ Set.univ (f t))
    (hf_grad : ∀ t ∈ Finset.Ico a T, ∀ x, HasGradientAt (f t) (gradf t x) x)
    (M₀ : H) (hM₀ : M₀ ∈ K) (η : ℝ) (hη : 0 < η) (h : ℕ) (g : ℕ → Ω → H)
    (hg_int : ∀ t, Integrable (g t) P) {G : ℝ} (hg_bdd : ∀ t ω, ‖g t ω‖ ≤ G)
    {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (Mstar : H) (hMstar : Mstar ∈ K)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbias : ∀ t ∈ Finset.Ico a T, ∀ᵐ ω ∂P,
      ‖P[g t | F t] ω -
        gradf t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t)‖ ≤ ε)
    (hmeas : ∀ t ∈ Finset.Ico a T,
      StronglyMeasurable[F t]
        (fun ω ↦ Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t)) :
    ∫ ω, (∑ t ∈ Finset.Ico a T,
      (f t (Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t) - f t Mstar))
      ∂P ≤
      2 * ε * R * (T : ℝ) + 2 * R ^ 2 / η + η * ((h : ℝ) + 1 / 2) * G ^ 2 * (T : ℝ) +
        2 * (a : ℝ) * R * G := by
  let M : ℕ → Ω → H := fun t ω ↦
    Optimization.delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t
  have hM_mem : ∀ t ω, M t ω ∈ K := fun t ω ↦
    Optimization.delayedOGDTraj_mem K hKne hKc hKconv M₀ hM₀ η h (fun s ↦ g s ω) t
  have hR_nn : 0 ≤ R := (norm_nonneg Mstar).trans (hR Mstar hMstar)
  obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by simp)
  have hG_nn : 0 ≤ G := (norm_nonneg (g 0 ω₀)).trans (hg_bdd 0 ω₀)
  have hM_sub : ∀ t ω, ‖M t ω - Mstar‖ ≤ 2 * R := fun t ω ↦
    (norm_sub_le (M t ω) Mstar).trans (by linarith [hR (M t ω) (hM_mem t ω), hR Mstar hMstar])
  have h_det : ∀ ω : Ω, ∑ t ∈ Finset.Ico a T, ⟪g t ω, M t ω - Mstar⟫_ℝ ≤
      2 * R ^ 2 / η + η * ((h : ℝ) + 1 / 2) * G ^ 2 * (T : ℝ) + 2 * (a : ℝ) * R * G := fun ω ↦ by
    have hrange := Optimization.sum_inner_delayedOGDTraj_sub_le K hKne hKc hKconv M₀ hM₀ η hη h
      (fun s ↦ g s ω) (fun s ↦ hg_bdd s ω) hR Mstar hMstar T
    rw [← Finset.sum_range_add_sum_Ico (fun t ↦ ⟪g t ω, M t ω - Mstar⟫_ℝ) haT] at hrange
    have hwarm : -∑ t ∈ Finset.range a, ⟪g t ω, M t ω - Mstar⟫_ℝ ≤ 2 * (a : ℝ) * R * G := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ t ∈ Finset.range a, -⟪g t ω, M t ω - Mstar⟫_ℝ
          ≤ ∑ t ∈ Finset.range a, |⟪g t ω, M t ω - Mstar⟫_ℝ| :=
            Finset.sum_le_sum fun t _ ↦ neg_le_abs _
        _ ≤ ∑ _ ∈ Finset.range a, G * (2 * R) := Finset.sum_le_sum fun t _ ↦
            (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg_bdd t ω) (hM_sub t ω)
              (norm_nonneg _) hG_nn)
        _ = 2 * (a : ℝ) * R * G := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  have h_pt : ∀ ω : Ω, ∑ t ∈ Finset.Ico a T, (f t (M t ω) - f t Mstar) ≤
      ∑ t ∈ Finset.Ico a T, ⟪g t ω, M t ω - Mstar⟫_ℝ +
        ∑ t ∈ Finset.Ico a T, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ := fun ω ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hconv := sub_le_inner_of_convexOn_hasGradientAt (hf_conv t ht) (hf_grad t ht) (M t ω) Mstar
    have hsplit : ⟪gradf t (M t ω), M t ω - Mstar⟫_ℝ =
        ⟪g t ω, M t ω - Mstar⟫_ℝ + ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have hφ_int : ∀ t ∈ Finset.Ico a T, Integrable (fun ω ↦ f t (M t ω) - f t Mstar) P := by
    intro t ht
    have hf_cont : Continuous (f t) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hf_grad t ht z).differentiableAt.continuousAt
    have hsm : StronglyMeasurable (fun ω ↦ f t (M t ω) - f t Mstar) :=
      (hf_cont.sub continuous_const).comp_stronglyMeasurable ((hmeas t ht).mono (hF t))
    obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : H) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR_nn⟩ hf_cont.continuousOn
    obtain ⟨zmin, _, hzmin⟩ := (isCompact_closedBall (0 : H) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_nn⟩ hf_cont.continuousOn
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (max |f t zmax - f t Mstar| |f t zmin - f t Mstar|) (Eventually.of_forall fun ω ↦ ?_)
    have hMx : M t ω ∈ Metric.closedBall (0 : H) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR (M t ω) (hM_mem t ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sub_le_sub_right (hzmax hMx) (f t Mstar),
      sub_le_sub_right (hzmin hMx) (f t Mstar), neg_le_abs (f t zmin - f t Mstar),
      le_abs_self (f t zmax - f t Mstar),
      le_max_left |f t zmax - f t Mstar| |f t zmin - f t Mstar|,
      le_max_right |f t zmax - f t Mstar| |f t zmin - f t Mstar|]
  have hYZ_int : ∀ t ∈ Finset.Ico a T,
      Integrable (fun ω ↦ ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ) P := fun t ht ↦ by
    have hgrad_sm : StronglyMeasurable[F t] (fun ω ↦ gradf t (M t ω)) :=
      stronglyMeasurable_gradient_comp (hf_grad t ht) (hmeas t ht)
    obtain ⟨C_g, hC_g⟩ :=
      norm_gradient_le_of_convexOn_closedBall (hf_conv t ht) (hf_grad t ht) hR_nn
    have hgrad_int : Integrable (fun ω ↦ gradf t (M t ω)) P :=
      Integrable.of_bound (hgrad_sm.mono (hF t)).aestronglyMeasurable C_g
        (Eventually.of_forall fun ω ↦ hC_g (M t ω) (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hR (M t ω) (hM_mem t ω)))
    exact integrable_inner_of_integrable_bdd (hgrad_int.sub (hg_int t))
      (((hmeas t ht).mono (hF t)).sub stronglyMeasurable_const) (hM_sub t)
  have hgZ_int : ∀ t ∈ Finset.Ico a T, Integrable (fun ω ↦ ⟪g t ω, M t ω - Mstar⟫_ℝ) P :=
    fun t ht ↦ integrable_inner_of_integrable_bdd (hg_int t)
      (((hmeas t ht).mono (hF t)).sub stronglyMeasurable_const) (hM_sub t)
  have hbias_int : ∀ t ∈ Finset.Ico a T,
      ∫ ω, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ ∂P ≤ 2 * ε * R := fun t ht ↦ by
    have hgrad_sm : StronglyMeasurable[F t] (fun ω ↦ gradf t (M t ω)) :=
      stronglyMeasurable_gradient_comp (hf_grad t ht) (hmeas t ht)
    obtain ⟨C_g, hC_g⟩ :=
      norm_gradient_le_of_convexOn_closedBall (hf_conv t ht) (hf_grad t ht) hR_nn
    have hgrad_int : Integrable (fun ω ↦ gradf t (M t ω)) P :=
      Integrable.of_bound (hgrad_sm.mono (hF t)).aestronglyMeasurable C_g
        (Eventually.of_forall fun ω ↦ hC_g (M t ω) (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hR (M t ω) (hM_mem t ω)))
    have hY_int : Integrable (fun ω ↦ gradf t (M t ω) - g t ω) P := hgrad_int.sub (hg_int t)
    have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
      ((hmeas t ht).sub stronglyMeasurable_const) (hYZ_int t ht) hY_int
    have hsub_ce : P[fun ω ↦ gradf t (M t ω) - g t ω | F t] =ᵐ[P]
        fun ω ↦ gradf t (M t ω) - P[g t | F t] ω := by
      have h1 := condExp_sub hgrad_int (hg_int t) (F t)
      have h2 := condExp_of_stronglyMeasurable (hF t) hgrad_sm hgrad_int
      rw [show ((fun ω ↦ gradf t (M t ω)) - g t) = fun ω ↦ gradf t (M t ω) - g t ω from rfl]
        at h1
      filter_upwards [h1] with ω hω1
      rw [hω1, Pi.sub_apply, h2]
    have hae_le : (fun ω ↦ ⟪P[fun ω' ↦ gradf t (M t ω') - g t ω' | F t] ω, M t ω - Mstar⟫_ℝ) ≤ᵐ[P]
        fun _ ↦ 2 * ε * R := by
      filter_upwards [hsub_ce, hbias t ht] with ω hω_ce hω_b
      rw [hω_ce]
      calc ⟪gradf t (M t ω) - P[g t | F t] ω, M t ω - Mstar⟫_ℝ
          ≤ ‖gradf t (M t ω) - P[g t | F t] ω‖ * ‖M t ω - Mstar‖ := real_inner_le_norm _ _
        _ = ‖P[g t | F t] ω - gradf t (M t ω)‖ * ‖M t ω - Mstar‖ := by rw [norm_sub_rev]
        _ ≤ ε * (2 * R) := mul_le_mul hω_b (hM_sub t ω) (norm_nonneg _) hε
        _ = 2 * ε * R := by ring
    have hint_ce := integrable_inner_of_integrable_bdd
      (integrable_condExp (μ := P) (m := F t) (f := fun ω' ↦ gradf t (M t ω') - g t ω'))
      (((hmeas t ht).mono (hF t)).sub stronglyMeasurable_const) (hM_sub t)
    calc ∫ ω, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ ∂P
        = ∫ ω, P[fun ω' ↦ ⟪gradf t (M t ω') - g t ω', M t ω' - Mstar⟫_ℝ | F t] ω ∂P :=
          (integral_condExp (hF t)).symm
      _ = ∫ ω, ⟪P[fun ω' ↦ gradf t (M t ω') - g t ω' | F t] ω, M t ω - Mstar⟫_ℝ ∂P :=
          integral_congr_ae hpull
      _ ≤ ∫ _ : Ω, (2 * ε * R : ℝ) ∂P := integral_mono_ae hint_ce (integrable_const _) hae_le
      _ = 2 * ε * R := by simp
  have hsum_phi := integrable_finset_sum_fun' (Finset.Ico a T) hφ_int
  have hsum_det := integrable_finset_sum_fun' (Finset.Ico a T) hgZ_int
  have hsum_yz := integrable_finset_sum_fun' (Finset.Ico a T) hYZ_int
  calc ∫ ω, (∑ t ∈ Finset.Ico a T, (f t (M t ω) - f t Mstar)) ∂P
      ≤ ∫ ω, ((∑ t ∈ Finset.Ico a T, ⟪g t ω, M t ω - Mstar⟫_ℝ) +
          ∑ t ∈ Finset.Ico a T, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ) ∂P :=
        integral_mono hsum_phi (hsum_det.add hsum_yz) h_pt
    _ = (∫ ω, (∑ t ∈ Finset.Ico a T, ⟪g t ω, M t ω - Mstar⟫_ℝ) ∂P) +
          ∫ ω, (∑ t ∈ Finset.Ico a T, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ) ∂P :=
        integral_add hsum_det hsum_yz
    _ ≤ (2 * R ^ 2 / η + η * ((h : ℝ) + 1 / 2) * G ^ 2 * (T : ℝ) + 2 * (a : ℝ) * R * G) +
          ∑ t ∈ Finset.Ico a T, ∫ ω, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ ∂P := by
        have h1 : ∫ ω, (∑ t ∈ Finset.Ico a T, ⟪g t ω, M t ω - Mstar⟫_ℝ) ∂P ≤
            2 * R ^ 2 / η + η * ((h : ℝ) + 1 / 2) * G ^ 2 * (T : ℝ) + 2 * (a : ℝ) * R * G :=
          (integral_mono hsum_det (integrable_const _) h_det).trans_eq (by simp)
        rw [integral_finset_sum_fun' (Finset.Ico a T) hYZ_int]
        linarith
    _ ≤ (2 * R ^ 2 / η + η * ((h : ℝ) + 1 / 2) * G ^ 2 * (T : ℝ) + 2 * (a : ℝ) * R * G) +
          ∑ _t ∈ Finset.Ico a T, (2 * ε * R) := by gcongr with t ht; exact hbias_int t ht
    _ ≤ 2 * ε * R * (T : ℝ) + 2 * R ^ 2 / η + η * ((h : ℝ) + 1 / 2) * G ^ 2 * (T : ℝ) +
          2 * (a : ℝ) * R * G := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hcard : ((T - a : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T a
        have h2εR : 0 ≤ 2 * ε * R := by positivity
        linarith [mul_le_mul_of_nonneg_right hcard h2εR]

end ConditionalBiasAndIcoOGD

end Papers.arxiv_2305_17552

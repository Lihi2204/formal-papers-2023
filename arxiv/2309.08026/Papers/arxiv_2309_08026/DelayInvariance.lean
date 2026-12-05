module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08026.DelayWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Boundary Face Invariance, Positivity, and Asymptotic Convergence Tools

Formalizes forward invariance of the boundary faces `v = 0`, `x = 0`, and `x = 1`, strict
positivity `0 < v t` and `x t ∈ (0, 1)`, and reusable Lyapunov, barrier, and asymptotic
convergence lemmas for coupled social-climate delay trajectories of Shu and Fu (2023),
`arXiv:2309.08026v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Boundary face invariance and strict positivity: `coupledTrajectory_v_zero`,
  `coupledTrajectory_x_zero`, `coupledTrajectory_x_one`, `coupledTrajectory_v_pos`,
  `coupledTrajectory_x_mem_Ioo`.
- Shared asymptotic convergence and barrier helpers: `coupledForestFactor_eq_phi`,
  `tendsto_mul_exp_neg_sub_atTop`, `tendsto_root_of_coupledVegetation_pert`,
  `tendsto_x_one_of_growthFactor_pos`, `v_tendsto_zero_of_factor_neg`, `le_barrier_Ici10`,
  `ge_barrier_Ici10`, `left_limit_ge_of_Ioo`, `left_limit_deriv_nonpos`,
  `boundary_attractor_converge`.

## Source correspondence

- `elsarticle-template-num.tex:222-233` (Eq. `(social-couple)`) and
  `elsarticle-template-num.tex:345-408` (boundary-face and attractor dynamics).
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set Filter
open scoped Topology

/-! ### Invariant Boundaries and Strict Positivity -/

private theorem mitigationCost_mem_Icc (Tc v d : ℝ) :
    5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * d - Tc))) ∈ Icc (0 : ℝ) 5 := by
  have hexp := Real.exp_pos (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * d - Tc))
  exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Express `coupledForestFactor Tv v x` linearly in terms of `phiUncoupled Tv v`. -/
theorem coupledForestFactor_eq_phi (Tv v x : ℝ) :
    coupledForestFactor Tv v x =
      2 * (1 / 5 + (2 / 5 : ℝ) * x) * phiUncoupled Tv v - 1 / 5 := by
  rw [coupledForestFactor_apply, mitigationFactor_apply, phiUncoupled_apply]; ring

private theorem phiUncoupled_le_one_of_Icc {Tv w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    phiUncoupled Tv w ≤ 1 := by
  rw [phiUncoupled_apply]; nlinarith [sq_nonneg (Tv - 23 - 5 * w), hw.1, hw.2]

private theorem coupledTrajectory_x_exp_bounds {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x) :
    ∀ t ≥ (10 : ℝ), x t ≤ x₀ * Real.exp (5 * (t - 10)) ∧
      x₀ * Real.exp (-2 * (t - 10)) ≤ x t ∧
      1 - x t ≤ (1 - x₀) * Real.exp (2 * (t - 10)) ∧
      x t - 1 ≤ (x₀ - 1) * Real.exp (-5 * (t - 10)) := by
  have hinv := coupledTrajectory_invariant_Icc hv₀ hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, _, hx_cont, hphase1, hphase2⟩
  have hx10 : x 10 = x₀ := (hphase1 10 ⟨by norm_num, le_rfl⟩).2
  have hx_c := hx_cont.mono (Ici_subset_Ici.mpr (by norm_num : (0 : ℝ) ≤ 10))
  have hd : ∀ s ∈ Ici (10 : ℝ), HasDerivWithinAt x
      (coupledMitigationRhs Tc (x s) (v s) (v (s - 10))) (Ici s) s :=
    fun s hs ↦ (hphase2 s hs).2.mono (Ici_subset_Ici.mpr hs)
  have hxs_prop : ∀ s ∈ Ici (10 : ℝ), x s ∈ Icc (0 : ℝ) 1 ∧
      5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - Tc))) ∈
        Icc (0 : ℝ) 5 := fun s hs ↦
    ⟨(hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2,
      mitigationCost_mem_Icc Tc (v s) (v (s - 10))⟩
  intro t ht
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := x) (a := 10) (lam := -5)
    hx_c hd (fun s hs ↦ by
      obtain ⟨hxs, hm⟩ := hxs_prop s hs
      rw [coupledMitigationRhs_apply]
      nlinarith [mul_nonneg hxs.1 (sub_nonneg.mpr hxs.2), hxs.1, hxs.2, hm.2]) ht
  have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -x s) (a := 10) (lam := 2)
    hx_c.neg (fun s hs ↦ (hd s hs).neg) (fun s hs ↦ by
      obtain ⟨hxs, hm⟩ := hxs_prop s hs
      rw [coupledMitigationRhs_apply]
      nlinarith [mul_nonneg hxs.1 (sub_nonneg.mpr hxs.2), hxs.1, hxs.2, hm.1]) ht
  have h3 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ 1 - x s) (a := 10)
    (lam := -2) (continuousOn_const.sub hx_c) (fun s hs ↦ (hd s hs).const_sub 1) (fun s hs ↦ by
      obtain ⟨hxs, hm⟩ := hxs_prop s hs
      rw [coupledMitigationRhs_apply]
      nlinarith [mul_nonneg hxs.1 (sub_nonneg.mpr hxs.2), hxs.1, hxs.2, hm.1]) ht
  have h4 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ x s - 1) (a := 10)
    (lam := 5) (hx_c.sub continuousOn_const) (fun s hs ↦ (hd s hs).sub_const 1) (fun s hs ↦ by
      obtain ⟨hxs, hm⟩ := hxs_prop s hs
      rw [coupledMitigationRhs_apply]
      nlinarith [mul_nonneg hxs.1 (sub_nonneg.mpr hxs.2), hxs.1, hxs.2, hm.2]) ht
  rw [hx10] at h1 h2 h3 h4
  exact ⟨by simpa only [neg_neg] using h1, by linarith, by simpa only [neg_neg] using h3, h4⟩

/-- The barren boundary `v = 0` is forward-invariant under coupled delay evolution. -/
theorem coupledTrajectory_v_zero {Tv Tc x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc 0 x₀ v x) :
    ∀ t ∈ Set.Ici (0 : ℝ), v t = 0 := by
  have hinv := coupledTrajectory_invariant_Icc (v₀ := 0) (by norm_num) hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨hv0, _, hv_cont, _, hphase1, hphase2⟩
  have hle0_10 : ∀ t ∈ Icc (0 : ℝ) 10, v t ≤ 0 := fun t ht ↦ by
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -2)
      (hv_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
      (fun s hs ↦ by
        have hvs := (hinv s hs.1).1; have hphi := phiUncoupled_le_one_of_Icc (Tv := Tv) hvs
        rw [uncoupledRhs_eq, uncoupledReduced_apply]; nlinarith [hvs.1]) ht
    rwa [hv0, zero_mul] at hbd
  intro t ht
  rcases le_or_gt t 10 with ht10 | h10t
  · exact le_antisymm (hle0_10 t ⟨ht, ht10⟩) (hinv t ht).1.1
  · have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := 10) (lam := -1)
      (hv_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
      (fun s hs ↦ (hphase2 s hs).1.mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ by
        have hs0 : (0 : ℝ) ≤ s := (by norm_num : (0 : ℝ) ≤ 10).trans hs
        have hvs := (hinv s hs0).1; have hxs := (hinv s hs0).2
        have hphi := phiUncoupled_le_one_of_Icc (Tv := Tv) hvs
        have hcf : coupledForestFactor Tv (v s) (x s) ≤ 1 := by
          rw [coupledForestFactor_eq_phi]; nlinarith [hxs.1, hxs.2]
        rw [coupledVegetationRhs_apply]; nlinarith [hvs.1]) h10t.le
    rw [le_antisymm (hle0_10 10 ⟨by norm_num, le_rfl⟩) (hinv 10 (by norm_num)).1.1,
      zero_mul] at hbd
    exact le_antisymm hbd (hinv t ht).1.1

/-- The non-mitigator boundary `x = 0` is forward-invariant under coupled delay evolution. -/
theorem coupledTrajectory_x_zero {Tv Tc v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ 0 v x) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t = 0 := by
  have hinv := coupledTrajectory_invariant_Icc hv₀ (x₀ := 0) (by norm_num) h
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, _, _, hphase1, _⟩
  intro t ht; rcases le_or_gt t 10 with ht10 | h10t
  · exact (hphase1 t ⟨ht, ht10⟩).2
  · have hbd := (coupledTrajectory_x_exp_bounds hv₀ (by norm_num) h t h10t.le).1
    rw [zero_mul] at hbd; exact le_antisymm hbd (hinv t ht).2.1

/-- The full-mitigation boundary `x = 1` is forward-invariant under coupled delay evolution. -/
theorem coupledTrajectory_x_one {Tv Tc v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ 1 v x) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t = 1 := by
  have hinv := coupledTrajectory_invariant_Icc hv₀ (x₀ := 1) (by norm_num) h
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, _, _, hphase1, _⟩
  intro t ht; rcases le_or_gt t 10 with ht10 | h10t
  · exact (hphase1 t ⟨ht, ht10⟩).2
  · have hbd := (coupledTrajectory_x_exp_bounds hv₀ (by norm_num) h t h10t.le).2.2.1
    rw [sub_self, zero_mul] at hbd; linarith [(hinv t ht).2.2]

/-- Strict positivity `0 < v t` is forward-invariant whenever `v₀ ∈ (0, 1]`. -/
theorem coupledTrajectory_v_pos {Tv Tc v₀ x₀ : ℝ} (hv₀ : v₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x) :
    ∀ t ∈ Set.Ici (0 : ℝ), 0 < v t := by
  have hinv := coupledTrajectory_invariant_Icc ⟨hv₀.1.le, hv₀.2⟩ hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨hv0, _, hv_cont, _, hphase1, hphase2⟩
  let K : ℝ := (1 / 25 : ℝ) * (Tv - 23) ^ 2 + 1
  have hphi_lb : ∀ w ∈ Icc (0 : ℝ) 1, -((1 / 50 : ℝ) * (Tv - 23) ^ 2) ≤ phiUncoupled Tv w :=
    fun w hw ↦ by
      have hsq : (Tv - 23 - 5 * w) ^ 2 ≤ 2 * (Tv - 23) ^ 2 + 50 := by
        nlinarith [sq_nonneg (Tv - 23 + 5 * w), hw.1, hw.2]
      rw [phiUncoupled_apply]; nlinarith [hw.1, hw.2]
  have hpos_10 : ∀ t ∈ Icc (0 : ℝ) 10, 0 < v t := fun t ht ↦ by
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -v s) (a := 0)
      (b := 10) (lam := K) (hv_cont.mono Icc_subset_Ici_self).neg
      (fun s hs ↦ (hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs).neg)
      (fun s hs ↦ by
        have hvs := (hinv s hs.1).1; rw [uncoupledRhs_eq, uncoupledReduced_apply]
        dsimp [K]; nlinarith [hphi_lb (v s) hvs, hvs.1]) ht
    rw [hv0] at hbd; linarith [mul_pos hv₀.1 (Real.exp_pos (-(K * (t - 0))))]
  intro t ht; rcases le_or_gt t 10 with ht10 | h10t
  · exact hpos_10 t ⟨ht, ht10⟩
  · have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -v s) (a := 10)
      (lam := K) (hv_cont.mono (Ici_subset_Ici.mpr (by norm_num))).neg
      (fun s hs ↦ ((hphase2 s hs).1.mono (Ici_subset_Ici.mpr hs)).neg)
      (fun s hs ↦ by
        have hs0 : (0 : ℝ) ≤ s := (by norm_num : (0 : ℝ) ≤ 10).trans hs
        have hvs := (hinv s hs0).1; have hxs := (hinv s hs0).2
        have hcf : -K ≤ coupledForestFactor Tv (v s) (x s) := by
          rw [coupledForestFactor_eq_phi]; dsimp [K]; nlinarith [hphi_lb (v s) hvs, hxs.1, hxs.2]
        rw [coupledVegetationRhs_apply]; nlinarith [hvs.1]) h10t.le
    linarith [mul_pos (hpos_10 10 ⟨by norm_num, le_rfl⟩) (Real.exp_pos (-K * (t - 10)))]

/-- Open-interval invariance `x t ∈ (0, 1)` is preserved for all `t ≥ 0` when `x₀ ∈ (0, 1)`. -/
theorem coupledTrajectory_x_mem_Ioo {Tv Tc v₀ x₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, _, _, hphase1, _⟩
  intro t ht; rcases le_or_gt t 10 with ht10 | h10t
  · rw [(hphase1 t ⟨ht, ht10⟩).2]; exact hx₀
  · obtain ⟨_, hlow, _, hup⟩ :=
      coupledTrajectory_x_exp_bounds hv₀ ⟨hx₀.1.le, hx₀.2.le⟩ h t h10t.le
    exact ⟨lt_of_lt_of_le (mul_pos hx₀.1 (Real.exp_pos _)) hlow,
      by linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hx₀.2) (Real.exp_pos (-5 * (t - 10)))]⟩

/-! ### Shared Asymptotic Convergence and Barrier Helpers -/

/-- Exponential decay `t ↦ A * exp(-μ * (t - T)) → 0` as `t → ∞` when `μ > 0`. -/
theorem tendsto_mul_exp_neg_sub_atTop (A T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-μ * (t - T))) atTop (nhds 0) := by
  have hshift : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  simpa using (tendsto_const_nhds (x := A)).mul
    (Real.tendsto_exp_atBot.comp (hshift.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)))

private theorem phiUncoupled_sector_bound {Tv c v_star m M : ℝ}
    (hm_vs : m ≤ v_star) (hvs_M : v_star ≤ M) (hvs_eq : phiUncoupled Tv v_star = c)
    (hleft : ∀ w ∈ Ico m v_star, c < phiUncoupled Tv w)
    (hright : ∀ w ∈ Ioc v_star M, phiUncoupled Tv w < c)
    (hder : deriv (phiUncoupled Tv) v_star < 0) :
    ∃ κ > 0, ∀ w ∈ Icc m M, (w - v_star) * (phiUncoupled Tv w - c) ≤ -κ * (w - v_star) ^ 2 := by
  let Q : ℝ → ℝ := fun w ↦ -(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2) +
    (1 - v_star) * (1 / 20 : ℝ) * (2 * (Tv - 23) - 5 * (w + v_star))
  have hfac : ∀ w, phiUncoupled Tv w - c = (w - v_star) * Q w := fun w ↦ by
    rw [← hvs_eq, phiUncoupled_apply, phiUncoupled_apply]; dsimp [Q]; ring
  have hQ_vs : Q v_star = deriv (phiUncoupled Tv) v_star := by
    rw [(hasDerivAt_phiUncoupled Tv v_star).deriv]; dsimp [Q]; ring
  have hQ_neg : ∀ w ∈ Icc m M, Q w < 0 := fun w hw ↦ by
    rcases lt_trichotomy w v_star with hlt | rfl | hgt
    · have : 0 < (w - v_star) * Q w := by rw [← hfac]; linarith [hleft w ⟨hw.1, hlt⟩]
      nlinarith
    · rwa [hQ_vs]
    · have : (w - v_star) * Q w < 0 := by rw [← hfac]; linarith [hright w ⟨hgt, hw.2⟩]
      nlinarith
  obtain ⟨w_max, hw_mem, hw_max⟩ := isCompact_Icc.exists_isMaxOn ⟨v_star, hm_vs, hvs_M⟩
    (by dsimp [Q]; fun_prop : Continuous Q).continuousOn
  refine ⟨-Q w_max, neg_pos.mpr (hQ_neg w_max hw_mem), fun w hw ↦ ?_⟩
  have hq := mul_le_mul_of_nonneg_left (hw_max hw) (sq_nonneg (w - v_star))
  rw [hfac]; linarith

/-- Quadratic Lyapunov convergence `v(t) → v_star` for a perturbed vegetation ODE trapped in a
strictly contracting sector `[m, M] ⊂ (0, ∞)` around a simple root `phiUncoupled Tv v_star = c`.
-/
theorem tendsto_root_of_coupledVegetation_pert
    {Tv c v_star m M r : ℝ} {v err : ℝ → ℝ}
    (hm_pos : 0 < m) (hm_vs : m ≤ v_star) (hvs_M : v_star ≤ M) (hr_pos : 0 < r)
    (hvs_eq : phiUncoupled Tv v_star = c)
    (hleft : ∀ w ∈ Ico m v_star, c < phiUncoupled Tv w)
    (hright : ∀ w ∈ Ioc v_star M, phiUncoupled Tv w < c)
    (hder : deriv (phiUncoupled Tv) v_star < 0)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_mem : ∀ s ∈ Ici (10 : ℝ), v s ∈ Icc m M)
    (hvd : ∀ s ∈ Ici (10 : ℝ),
      HasDerivWithinAt v (v s * r * (phiUncoupled Tv (v s) - c) + err s) (Ici 10) s)
    (herr : Tendsto err atTop (nhds 0)) :
    Tendsto v atTop (nhds v_star) := by
  obtain ⟨κ, hκ, hsec⟩ := phiUncoupled_sector_bound hm_vs hvs_M hvs_eq hleft hright hder
  let μ : ℝ := 2 * m * r * κ
  have hμ : 0 < μ := by positivity
  let B : ℝ := max (M - v_star) (v_star - m) + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith [le_max_left (M - v_star) (v_star - m)]
  have hB_bd : ∀ w ∈ Icc m M, |w - v_star| ≤ B := fun w hw ↦ abs_le.mpr
    ⟨by linarith [hw.1, le_max_right (M - v_star) (v_star - m)],
     by linarith [hw.2, le_max_left (M - v_star) (v_star - m)]⟩
  let V : ℝ → ℝ := fun s ↦ (v s - v_star) ^ 2
  have hV_tend : Tendsto V atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp herr (μ * ε / (4 * B)) (by positivity)
    let T : ℝ := max 10 T₀
    have hT10 : 10 ≤ T := le_max_left _ _
    have hV_est : ∀ t ≥ T, V t ≤ V T * Real.exp (-μ * (t - T)) + ε / 2 := fun t ht ↦ by
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le (V := V)
        (V' := fun s ↦ 2 * (v s - v_star) * (v s * r * (phiUncoupled Tv (v s) - c) + err s))
        (a := T) (μ := μ) (c := μ * ε / 2) hμ
        (((hv_cont.mono (Ici_subset_Ici.mpr (by linarith))).sub continuousOn_const).pow 2)
        (fun s hs ↦ ((((hvd s (hT10.trans hs)).mono (Ici_subset_Ici.mpr (hT10.trans hs))).sub_const
          v_star).fun_pow 2).congr_deriv (by norm_num))
        (fun s hs ↦ by
          have hs10 : (10 : ℝ) ≤ s := hT10.trans hs
          have herr_bd : |err s| < μ * ε / (4 * B) := by
            simpa [Real.dist_eq] using hT₀ s ((le_max_right 10 T₀).trans hs)
          have h1 : 2 * (v s - v_star) * (v s * r * (phiUncoupled Tv (v s) - c)) ≤ -μ * V s := by
            have hstep := mul_le_mul_of_nonneg_left (hsec (v s) (hv_mem s hs10))
              (by nlinarith [(hv_mem s hs10).1] : 0 ≤ 2 * v s * r)
            have hkm : 2 * m * r * κ * V s ≤ 2 * v s * r * κ * V s := by
              nlinarith [(hv_mem s hs10).1, show 0 ≤ 2 * r * κ * V s by dsimp [V]; positivity]
            dsimp [μ, V] at hstep hkm ⊢; linarith
          have hmul : 2 * |v s - v_star| * |err s| ≤ 2 * B * (μ * ε / (4 * B)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB_bd (v s) (hv_mem s hs10)) (by norm_num))
              herr_bd.le (abs_nonneg _) (by positivity)
          have hdiv : 2 * B * (μ * ε / (4 * B)) = μ * ε / 2 := by field_simp; ring
          have habs : 2 * (v s - v_star) * err s ≤ 2 * |v s - v_star| * |err s| :=
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)])
          dsimp [V] at h1 ⊢; linarith) ht
      rw [show (μ * ε / 2) / μ = ε / 2 by field_simp] at haff
      dsimp [V] at haff ⊢; nlinarith [Real.exp_pos (-μ * (t - T))]
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_mul_exp_neg_sub_atTop (V T) T hμ)
      (ε / 2) (half_pos hε)
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have hd_t : V T * Real.exp (-μ * (t - T)) < ε / 2 := by
      have h := hT₁ t ((le_max_right T T₁).trans ht)
      rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans_lt h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    linarith [hV_est t ((le_max_left T T₁).trans ht)]
  have habs_tend : Tendsto (fun t ↦ |v t - v_star|) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hV_tend
    rw [Real.sqrt_zero] at hsqrt; simpa [Function.comp_def, V, Real.sqrt_sq_eq_abs] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)

/-- Convergence `x(t) → 1` whenever `x T > 0` at some `T ≥ 10` and `mitigationGrowthFactor`
remains uniformly bounded below by `δ > 0` on `[T, ∞)`. -/
theorem tendsto_x_one_of_growthFactor_pos {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    {T δ : ℝ} (hT : 10 ≤ T) (hδ : 0 < δ) (hxT_pos : 0 < x T)
    (hgf : ∀ s ∈ Ici T, δ ≤ mitigationGrowthFactor Tc (x s) (v s) (v (s - 10))) :
    Tendsto x atTop (nhds 1) := by
  have hinv := coupledTrajectory_invariant_Icc hv₀ hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, _, hx_cont, _, hphase2⟩
  let y : ℝ → ℝ := fun s ↦ 1 - x s
  have hy_cont : ContinuousOn y (Ici T) :=
    continuousOn_const.sub (hx_cont.mono (Ici_subset_Ici.mpr (by linarith)))
  have hyd : ∀ s ∈ Ici T, HasDerivWithinAt y
      (-((1 - x s) * (x s * mitigationGrowthFactor Tc (x s) (v s) (v (s - 10))))) (Ici s) s :=
    fun s hs ↦ ((hphase2 s (hT.trans hs)).2.mono (Ici_subset_Ici.mpr (hT.trans hs))).const_sub
      1 |>.congr_deriv (by rw [mitigationGrowthFactor_apply, coupledMitigationRhs_apply]; ring)
  have hx_ge : ∀ s ∈ Ici T, x T ≤ x s := fun s hs ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := y) (a := T) (lam := 0) hy_cont
      hyd (fun r hr ↦ by
        have hxr := (hinv r (mem_Ici.mpr (by linarith [mem_Ici.mp hr]))).2
        linarith [mul_nonneg (sub_nonneg.mpr hxr.2) (mul_nonneg hxr.1 (hδ.le.trans (hgf r hr)))])
      hs
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle; dsimp [y] at hle; linarith
  have hy_decay : ∀ t ≥ T, 1 - x t ≤ (1 - x T) * Real.exp (-(x T * δ) * (t - T)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := y) (a := T) (lam := x T * δ) hy_cont hyd
      (fun r hr ↦ by
        have hxr := (hinv r (mem_Ici.mpr (by linarith [mem_Ici.mp hr]))).2
        have hx_le := mul_le_mul (hx_ge r hr) (hgf r hr) hδ.le hxr.1
        dsimp [y]; nlinarith [sub_nonneg.mpr hxr.2]) ht
  have hy_tend : Tendsto y atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_exp_neg_sub_atTop (1 - x T) T (mul_pos hxT_pos hδ))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ sub_nonneg.mpr (hinv t ht).2.2)
      (eventually_ge_atTop T |>.mono hy_decay)
  simpa [show (fun t ↦ 1 - y t) = x from funext fun _ ↦ by dsimp [y]; ring] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hy_tend

/-- Exponential decay `v(t) ≤ v 10 * exp(-c * (t - 10))` and `v(t) → 0` when
`coupledForestFactor Tv (v s) (x s) ≤ -c < 0` for all `s ≥ 10`. -/
theorem v_tendsto_zero_of_factor_neg {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    {c : ℝ} (hc : 0 < c) (hcf : ∀ s ∈ Ici (10 : ℝ), coupledForestFactor Tv (v s) (x s) ≤ -c) :
    (∀ t ≥ 10, v t ≤ v 10 * Real.exp (-c * (t - 10))) ∧ Tendsto v atTop (nhds 0) := by
  have hinv := coupledTrajectory_invariant_Icc hv₀ hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, hv_cont, _, _, hphase2⟩
  have hv_le : ∀ t ≥ 10, v t ≤ v 10 * Real.exp (-c * (t - 10)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := v) (a := 10) (lam := c)
      (hv_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
      (fun s hs ↦ by simpa only [coupledVegetationRhs_apply] using
        (hphase2 s hs).1.mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ by
        have hvs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).1.1
        nlinarith [hcf s hs]) ht
  exact ⟨hv_le, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_neg_sub_atTop (v 10) 10 hc)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hinv t ht).1.1)
    (eventually_ge_atTop (10 : ℝ) |>.mono hv_le)⟩

/-- Upper-barrier comparison on `[10, ∞)`: if `u 10 ≤ B` and `u' s < 0` whenever `u s = B` on
`[10, ∞)`, then `u t ≤ B` for all `t ≥ 10`. -/
theorem le_barrier_Ici10 {u u' : ℝ → ℝ} {B : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hd : ∀ s ∈ Ici (10 : ℝ), HasDerivWithinAt u (u' s) (Ici 10) s)
    (h10 : u 10 ≤ B) (hneg : ∀ s ∈ Ici (10 : ℝ), u s = B → u' s < 0) :
    ∀ t ∈ Ici (10 : ℝ), u t ≤ B := fun t ht ↦
  le_of_hasDerivWithinAt_at_barrier_neg_Icc
    (hu.mono fun _ hr ↦ (by norm_num : (0 : ℝ) ≤ 10).trans hr.1)
    (fun s hs ↦ (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) h10 (fun s hs ↦ hneg s hs.1)
    t ⟨ht, le_rfl⟩

/-- Lower-barrier comparison on `[10, ∞)`: if `B ≤ u 10` and `0 < u' s` whenever `u s = B` on
`[10, ∞)`, then `B ≤ u t` for all `t ≥ 10`. -/
theorem ge_barrier_Ici10 {u u' : ℝ → ℝ} {B : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hd : ∀ s ∈ Ici (10 : ℝ), HasDerivWithinAt u (u' s) (Ici 10) s)
    (h10 : B ≤ u 10) (hpos : ∀ s ∈ Ici (10 : ℝ), u s = B → 0 < u' s) :
    ∀ t ∈ Ici (10 : ℝ), B ≤ u t := fun t ht ↦
  ge_of_hasDerivWithinAt_at_barrier_pos_Icc
    (hu.mono fun _ hr ↦ (by norm_num : (0 : ℝ) ≤ 10).trans hr.1)
    (fun s hs ↦ (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) h10 (fun s hs ↦ hpos s hs.1)
    t ⟨ht, le_rfl⟩

/-- Left-limit lower bound at a first-exit time `tstar > 10`. -/
theorem left_limit_ge_of_Ioo {u : ℝ → ℝ} {tstar B : ℝ} (htstar : 10 < tstar)
    (hu : ContinuousOn u (Ici 0)) (hB : ∀ s ∈ Ioo 10 tstar, B ≤ u s) : B ≤ u tstar :=
  ge_of_tendsto ((hu tstar ((by norm_num : (0 : ℝ) ≤ 10).trans htstar.le)).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT htstar)
      fun _ hs ↦ (by norm_num : (0 : ℝ) ≤ 10).trans hs.1.le)))
    (mem_of_superset (Ioo_mem_nhdsLT htstar) hB)

/-- Nonpositivity of the derivative at a first-exit time `tstar > 10` where `u s > B` on
`(10, tstar)` and `u tstar = B`. -/
theorem left_limit_deriv_nonpos {u : ℝ → ℝ} {u' tstar B : ℝ} (htstar : 10 < tstar)
    (hd : HasDerivWithinAt u u' (Ici 10) tstar) (hgt : ∀ s ∈ Ioo 10 tstar, B < u s)
    (heq : u tstar = B) : u' ≤ 0 :=
  le_of_tendsto ((hd.hasDerivAt (Ici_mem_nhds htstar)).tendsto_slope.mono_left
    (nhdsWithin_mono tstar fun _ hs ↦ ne_of_lt hs))
    (mem_of_superset (Ioo_mem_nhdsLT htstar) fun s hs ↦ by
      change slope u tstar s ≤ 0; rw [slope_def_field, heq]
      exact (div_neg_of_pos_of_neg (sub_pos.mpr (hgt s hs)) (sub_neg.mpr hs.2)).le)

/-- Convergence `v(t) → v_star` along any invariant constant-mitigation boundary `x(t) = x_const`
whenever `v 10 > a` lies in the basin of attraction `(a, 1]` of `v_star`. -/
theorem boundary_attractor_converge {Tv Tc v₀ x₀ x_const a v_star : ℝ}
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    (hx_const : ∀ t ∈ Ici (0 : ℝ), x t = x_const) (hx_c0 : 0 ≤ x_const)
    (ha_nn : 0 ≤ a) (ha_lt_v10 : a < v 10) (ha_lt_vs : a < v_star) (hvs_lt1 : v_star < 1)
    (hvs_eq : phiUncoupled Tv v_star = mitigationThreshold x_const)
    (hleft : ∀ w ∈ Ioo a v_star, mitigationThreshold x_const < phiUncoupled Tv w)
    (hright : ∀ w ∈ Ioc v_star 1, phiUncoupled Tv w < mitigationThreshold x_const)
    (hder : deriv (phiUncoupled Tv) v_star < 0) :
    Tendsto v atTop (nhds v_star) := by
  have hinv := coupledTrajectory_invariant_Icc hv₀ hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, hv_cont, _, _, hphase2⟩
  let r := 2 * mitigationFactor x_const
  have hr : 0 < r := by dsimp [r]; rw [mitigationFactor_apply]; linarith
  have hcf_eq : ∀ w, coupledForestFactor Tv w x_const =
      r * (phiUncoupled Tv w - mitigationThreshold x_const) := fun w ↦ by
    dsimp [r]; rw [coupledForestFactor_eq_phi, mitigationThreshold_apply, mitigationFactor_apply]
    have hne : (2 : ℝ) + 4 * x_const ≠ 0 := by linarith
    field_simp; ring
  let m := min (v 10) ((a + v_star) / 2)
  have ha_lt_m : a < m := lt_min ha_lt_v10 (by linarith)
  have hm_lt_vs : m < v_star := (min_le_right _ _).trans_lt (by linarith)
  have hv_ge_m : ∀ s ∈ Ici (10 : ℝ), m ≤ v s :=
    ge_barrier_Ici10 hv_cont (fun s hs ↦ (hphase2 s hs).1) (min_le_left _ _) fun s hs hvs ↦ by
      rw [coupledVegetationRhs_apply, hx_const s ((by norm_num : (0 : ℝ) ≤ 10).trans hs),
        hcf_eq, hvs]
      exact mul_pos (ha_nn.trans_lt ha_lt_m)
        (mul_pos hr (sub_pos.mpr (hleft m ⟨ha_lt_m, hm_lt_vs⟩)))
  exact tendsto_root_of_coupledVegetation_pert (ha_nn.trans_lt ha_lt_m) hm_lt_vs.le hvs_lt1.le hr
    hvs_eq (fun w hw ↦ hleft w ⟨ha_lt_m.trans_le hw.1, hw.2⟩) hright hder hv_cont
    (fun s hs ↦ ⟨hv_ge_m s hs, (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).1.2⟩)
    (fun s hs ↦ (hphase2 s hs).1.congr_deriv (by
      rw [coupledVegetationRhs_apply, hx_const s ((by norm_num : (0 : ℝ) ≤ 10).trans hs), hcf_eq]
      ring))
    tendsto_const_nhds

end Papers.arxiv_2309_08026

end

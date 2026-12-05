module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.Region4Statement

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-!
# Main Results: Existence of Periodic Orbit and Theorem A

Formalizes **Theorem A** of Lundström–Söderbacka (`arXiv:2311.16735v1`) under the standing
small-parameter assumption `IsSmallParam` (`(**)`):

1. Every non-constant periodic positive solution `γ` of system `(*)` satisfies all four two-sided
   bounds of Theorem A:
   - `0.8 < s_max < 1` and `sminLower x_hat < s_min < sminUpper x_check`,
   - `x_check < x_max < x_hat` and `xminLower x_hat < x_min < xminUpper λ x_check`,
   where `x_check = xmaxLower 0.8` and `x_hat = xmaxUpper`.
2. Existence under standard Lean axioms of a non-constant periodic positive
   solution `γ` of system `(*)` under `IsSmallParam`, proved via continuous dependence of the
   forward ODE flow (Grönwall's inequality), continuity of the Poincaré first-return map
   `s₀ ↦ s₄(s₀)` on `[0.8, s_cap]`, and the intermediate value theorem applied to `Statement 4`.
3. Concrete non-degenerate parameter witnesses (Cases 1 and 2 of `IsSmallParam` and a biological
   Rosenzweig–MacArthur parameter set).

## Main declarations

* `Papers.«arxiv-2311.16735».Params.theoremA_of_isPeriodicPositiveSol`
* `Papers.«arxiv-2311.16735».Params.exists_isPeriodicPositiveSol_of_isSmallParam`
* `Papers.«arxiv-2311.16735».Params.theoremA`
* `Papers.«arxiv-2311.16735».Params.sampleSmallParamCase1`,
  `Papers.«arxiv-2311.16735».Params.sampleSmallParamCase2`,
  `Papers.«arxiv-2311.16735».Params.sampleBiologicalParams`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 1 ("Introduction", lines 256–316 and 519–525): Theorem A and its proof from
    Statements 1–4.

## Formalization notes

See `README.md#formalization-notes` for Lemma 1 / Lemma 3.1 (`th:minimal-lemma`) in Section 3;
Theorem A itself (`λ^* = λ`) is unaffected.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Theorem A Bounds for Any Periodic Positive Solution -/

/-- **Theorem A (universal bounds on every periodic orbit)**: under `IsSmallParam`, any
non-constant periodic positive solution `γ` of system `(*)` attains global extrema
`s_max, s_min, x_max, x_min` satisfying all four two-sided estimates of Theorem A, with
`\check x = xmaxLower 0.8` and `\hat x = xmaxUpper`. -/
theorem theoremA_of_isPeriodicPositiveSol (p : Params) (hp : p.IsSmallParam)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hper : p.IsPeriodicPositiveSol γ T) :
    ∃ s_max s_min x_max x_min : ℝ,
      (∀ t : ℝ, (γ t).1 ≤ s_max) ∧ (∃ t : ℝ, (γ t).1 = s_max) ∧
      (∀ t : ℝ, s_min ≤ (γ t).1) ∧ (∃ t : ℝ, (γ t).1 = s_min) ∧
      (∀ t : ℝ, (γ t).2 ≤ x_max) ∧ (∃ t : ℝ, (γ t).2 = x_max) ∧
      (∀ t : ℝ, x_min ≤ (γ t).2) ∧ (∃ t : ℝ, (γ t).2 = x_min) ∧
      4 / 5 < s_max ∧ s_max < 1 ∧
      p.xmaxLower (4 / 5) < x_max ∧ x_max < p.xmaxUpper ∧
      p.sminLower p.xmaxUpper < s_min ∧ s_min < p.sminUpper (p.xmaxLower (4 / 5)) ∧
      p.xminLower p.xmaxUpper < x_min ∧ x_min < p.xminUpper p.lam (p.xmaxLower (4 / 5)) := by
  obtain ⟨t₀, _, c, _, hs_max, hs_min, hx_max, hx_min, hx₀, hsmax_gt, hsmax_lt1⟩ :=
    p.periodicOrbit_cycle_decomposition hper
  have hγ_univ : p.IsPositiveSolOn γ univ := hper.2.1
  have hs₀_gt45 : 4 / 5 < (γ t₀).1 := by
    have h08 := hp.one_sub_a_sub_lam_gt.trans hsmax_gt
    norm_num at h08 ⊢; linarith
  have hhalf_45 : (1 - p.a) / 2 ≤ 4 / 5 := by linarith [p.ha]
  have hhalf_s0 : (1 - p.a) / 2 ≤ (γ t₀).1 := hhalf_45.trans hs₀_gt45.le
  have h_sol1 : p.IsPositiveSolOn γ (Icc t₀ c.t₁) := hγ_univ.mono (subset_univ _)
  have h_sol3 : p.IsPositiveSolOn γ (Icc t₀ c.t₃) := hγ_univ.mono (subset_univ _)
  have hinit : γ t₀ = ((γ t₀).1, p.h (γ t₀).1) := Prod.ext rfl hx₀
  have hst1 := c.statement1 h_sol1 hhalf_s0 hsmax_lt1 hinit
  have hst2 := c.statement2 h_sol3 hhalf_s0 hsmax_lt1 hinit
  have hst3 := c.statement3 h_sol3 hhalf_s0 hsmax_lt1 hinit
  have hxlow_mono : p.xmaxLower (4 / 5) ≤ p.xmaxLower (γ t₀).1 :=
    p.xmaxLower_mono hhalf_45 hs₀_gt45.le
  have hh45 : p.h p.lam < p.xmaxLower (4 / 5) := p.hlam_lt_xmaxLower hhalf_45
  have hhs0 : p.h p.lam < p.xmaxLower (γ t₀).1 := hh45.trans_le hxlow_mono
  have hsmin_anti : p.sminUpper (p.xmaxLower (γ t₀).1) ≤ p.sminUpper (p.xmaxLower (4 / 5)) :=
    p.sminUpper_strictAnti.antitoneOn hh45 hhs0 hxlow_mono
  have hxmin_anti :
      p.xminUpper p.lam (p.xmaxLower (γ t₀).1) ≤ p.xminUpper p.lam (p.xmaxLower (4 / 5)) :=
    p.xminUpper_strictAnti.antitoneOn hh45 hhs0 hxlow_mono
  refine ⟨(γ t₀).1, (γ c.t₂).1, (γ c.t₁).2, (γ c.t₃).2,
    hs_max, ⟨t₀, rfl⟩, hs_min, ⟨c.t₂, rfl⟩, hx_max, ⟨c.t₁, rfl⟩, hx_min, ⟨c.t₃, rfl⟩,
    hs₀_gt45, hsmax_lt1,
    hxlow_mono.trans_lt hst1.1, hst1.2,
    hst2.1, hst2.2.trans_le hsmin_anti,
    hst3.1, hst3.2.trans_le hxmin_anti⟩


/-! ### 2. Poincaré Return Map, Continuity via Grönwall, and Existence of Periodic Orbit -/

private noncomputable def poincareCross (p : Params) {s₀ : ℝ}
    (hs₀_gt : p.lam < s₀) (hs₀_lt : s₀ < 1) :
    p.CycleCrossings (p.forwardFlow s₀ (p.h s₀)) 0 s₀ :=
  have hs₀_pos : 0 < s₀ := p.hlam.trans hs₀_gt
  have hx₀_pos : 0 < p.h s₀ := p.h_pos_of_mem_Icc hs₀_pos.le hs₀_lt
  p.cycleCrossings (p.forwardFlow_isPositiveSolOn hs₀_pos hx₀_pos) hs₀_gt hs₀_lt
    (p.forwardFlow_apply_zero hs₀_pos hx₀_pos)

private noncomputable def returnS (p : Params) (s₀ : ℝ) : ℝ :=
  if h : p.lam < s₀ ∧ s₀ < 1 then
    (p.forwardFlow s₀ (p.h s₀) (p.poincareCross h.1 h.2).t₄).1
  else s₀

private lemma returnS_eq {p : Params} {s₀ : ℝ} (hgt : p.lam < s₀) (hlt : s₀ < 1) :
    p.returnS s₀ = (p.forwardFlow s₀ (p.h s₀) (p.poincareCross hgt hlt).t₄).1 := by
  rw [returnS]; split_ifs with hc
  · rfl
  · exact absurd ⟨hgt, hlt⟩ hc

private lemma returnS_lt_cap (p : Params) {s₀ : ℝ}
    (hs₀_ge : 4 / 5 ≤ s₀) (hs₀_lt : s₀ < 1) (hp : p.IsSmallParam) :
    p.returnS s₀ < 1 - p.xminLower p.xmaxUpper / (1 + p.a) := by
  have hs₀_gt : p.lam < s₀ := by linarith [hp.lam_le]
  rw [returnS_eq hs₀_gt hs₀_lt]
  let c := p.poincareCross hs₀_gt hs₀_lt
  let γ := p.forwardFlow s₀ (p.h s₀)
  have hs₀_pos : 0 < s₀ := p.hlam.trans hs₀_gt
  have hx₀_pos : 0 < p.h s₀ := p.h_pos_of_mem_Icc hs₀_pos.le hs₀_lt
  have hγ := p.forwardFlow_isPositiveSolOn hs₀_pos hx₀_pos
  have hst3 := c.statement3 (hγ.mono (Icc_subset_Ici_self))
    (by linarith [p.ha] : (1 - p.a) / 2 ≤ s₀) hs₀_lt (p.forwardFlow_apply_zero hs₀_pos hx₀_pos)
  have hx3_lt_x4 : (γ c.t₃).2 < (γ c.t₄).2 :=
    c.hx_mono₄ (left_mem_Icc.mpr c.ht₃₄.le) (right_mem_Icc.mpr c.ht₃₄.le) c.ht₃₄
  have hx4_lt : (γ c.t₄).2 < (1 - (γ c.t₄).1) * (1 + p.a) := by
    rw [c.hx₄, h_apply]
    have hs4_diff : 0 < 1 - (γ c.t₄).1 := sub_pos.mpr c.hs₄_lt
    nlinarith [c.hs₄_lt]
  have h_xmin_lt : p.xminLower p.xmaxUpper < (1 - (γ c.t₄).1) * (1 + p.a) :=
    hst3.1.trans (hx3_lt_x4.trans hx4_lt)
  have h1a : 0 < 1 + p.a := by linarith [p.ha]
  rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt]
  exact (div_lt_iff₀ h1a).mpr h_xmin_lt

private lemma min_pos_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_pos : ∀ t ∈ Icc a b, 0 < f t) :
    ∃ g > 0, ∀ t ∈ Icc a b, g ≤ f t := by
  obtain ⟨t_min, ht_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hf_cont
  exact ⟨f t_min, hf_pos t_min ht_mem, fun t ht ↦ ht_min ht⟩

private lemma gronwall_tube_flow (p : Params) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀1 : s₀ < 1)
    {T : ℝ} (hT : 0 < T) {ε_tube : ℝ} (hε : 0 < ε_tube) :
    ∃ R₀ > 0, ∃ δ > 0,
      (∀ t ∈ Icc 0 T, ‖p.forwardFlow s₀ (p.h s₀) t‖ ≤ R₀) ∧
      ∀ s₁ : ℝ, |s₁ - s₀| < δ → 0 < s₁ ∧ s₁ < 1 ∧
        (∀ t ∈ Icc 0 T, ‖p.forwardFlow s₁ (p.h s₁) t‖ ≤ R₀ + 1) ∧
        ∀ t ∈ Icc 0 T,
          dist (p.forwardFlow s₁ (p.h s₁) t) (p.forwardFlow s₀ (p.h s₀) t) < ε_tube := by
  let γ₀ := p.forwardFlow s₀ (p.h s₀)
  have hx₀ : 0 < p.h s₀ := p.h_pos_of_mem_Icc hs₀.le hs₀1
  have hγ₀ := p.forwardFlow_isPositiveSolOn hs₀ hx₀
  obtain ⟨R₀_raw, hR₀_raw⟩ :=
    (isCompact_Icc.image_of_continuousOn (hγ₀.continuousOn.mono Icc_subset_Ici_self).norm).bddAbove
  let R₀ : ℝ := max R₀_raw 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR₀ : ∀ t ∈ Icc 0 T, ‖γ₀ t‖ ≤ R₀ := fun t ht ↦
    (hR₀_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let R : ℝ := R₀ + 1
  obtain ⟨K, hLip⟩ := p.contDiff_vectorField.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall (0 : ℝ × ℝ) R)
  let η : ℝ := min ε_tube (1 / 2)
  have hη_pos : 0 < η := lt_min hε (by norm_num)
  have hexp_pos : 0 < Real.exp ((K : ℝ) * T) := Real.exp_pos _
  have hcont_init : ContinuousAt (fun s : ℝ ↦ (s, p.h s)) s₀ :=
    continuousAt_id.prodMk (p.contDiff_h.continuous.continuousAt)
  obtain ⟨δ_init, hδ_init_pos, hδ_init⟩ :=
    Metric.continuousAt_iff.mp hcont_init (η / Real.exp ((K : ℝ) * T)) (div_pos hη_pos hexp_pos)
  let δ : ℝ := min δ_init (min (s₀ / 2) ((1 - s₀) / 2))
  have hδ_pos : 0 < δ := lt_min hδ_init_pos (lt_min (half_pos hs₀) (half_pos (sub_pos.mpr hs₀1)))
  refine ⟨R₀, hR₀_pos, δ, hδ_pos, hR₀, fun s₁ hs₁_lt ↦ ?_⟩
  have h_abs_s1 := abs_lt.mp (lt_of_lt_of_le hs₁_lt (min_le_right _ _))
  have hs₁_pos : 0 < s₁ := by linarith [h_abs_s1.1, min_le_left (s₀ / 2) ((1 - s₀) / 2)]
  have hs₁_lt1 : s₁ < 1 := by linarith [h_abs_s1.2, min_le_right (s₀ / 2) ((1 - s₀) / 2)]
  let γ₁ := p.forwardFlow s₁ (p.h s₁)
  have hx₁ : 0 < p.h s₁ := p.h_pos_of_mem_Icc hs₁_pos.le hs₁_lt1
  have hγ₁ := p.forwardFlow_isPositiveSolOn hs₁_pos hx₁
  have hγ1_0 : γ₁ 0 = (s₁, p.h s₁) := p.forwardFlow_apply_zero hs₁_pos hx₁
  have hγ0_0 : γ₀ 0 = (s₀, p.h s₀) := p.forwardFlow_apply_zero hs₀ hx₀
  have hdist0 : dist (γ₁ 0) (γ₀ 0) < η / Real.exp ((K : ℝ) * T) := by
    rw [hγ1_0, hγ0_0]
    exact hδ_init (lt_of_lt_of_le hs₁_lt (min_le_left _ _))
  have hbound0 : dist (γ₁ 0) (γ₀ 0) * Real.exp ((K : ℝ) * T) < η :=
    (lt_div_iff₀ hexp_pos).mp hdist0
  have hstay : ∀ u ∈ Icc 0 T, ‖γ₁ u‖ < R₀ + 1 / 2 := by
    by_contra hex
    push Not at hex
    let S : Set ℝ := {u ∈ Icc 0 T | R₀ + 1 / 2 ≤ ‖γ₁ u‖}
    have hS_ne : S.Nonempty := hex
    have hS_closed : IsClosed S := by
      have hcont_norm : ContinuousOn (fun u ↦ ‖γ₁ u‖) (Icc 0 T) :=
        (hγ₁.continuousOn.mono (Icc_subset_Ici_self)).norm
      exact hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
    obtain ⟨t_e, ht_e_mem, ht_e_min⟩ := hS_comp.exists_isLeast hS_ne
    have ht_e_pos : 0 < t_e := by
      rcases eq_or_lt_of_le ht_e_mem.1.1 with rfl | hgt
      · have h0_lt : ‖γ₁ 0‖ ≤ ‖γ₀ 0‖ + dist (γ₁ 0) (γ₀ 0) := by
          simpa [dist_eq_norm] using norm_add_le (γ₀ 0) (γ₁ 0 - γ₀ 0)
        have hexp_ge1 : 1 ≤ Real.exp ((K : ℝ) * T) := Real.one_le_exp (mul_nonneg K.2 hT.le)
        have hd_lt : dist (γ₁ 0) (γ₀ 0) < 1 / 2 := by
          calc dist (γ₁ 0) (γ₀ 0) ≤ dist (γ₁ 0) (γ₀ 0) * Real.exp ((K : ℝ) * T) :=
                le_mul_of_one_le_right dist_nonneg hexp_ge1
            _ < η := hbound0
            _ ≤ 1 / 2 := min_le_right _ _
        have hγ0_0 : ‖γ₀ 0‖ ≤ R₀ := hR₀ 0 ⟨le_rfl, hT.le⟩
        linarith [ht_e_mem.2]
      · exact hgt
    have h_gron_e := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ z ↦ p.vectorField z) (s := fun _ ↦ closedBall (0 : ℝ × ℝ) R)
      (fun _ _ ↦ hLip) (hγ₁.continuousOn.mono (Icc_subset_Ici_self))
      (fun u hu ↦ (hγ₁ u (hu.1 : 0 ≤ u)).2.hasDerivWithinAt)
      (fun u hu ↦ by
        rw [mem_closedBall, dist_zero_right]
        by_contra hge
        push Not at hge
        have hu_mem : u ∈ S := ⟨⟨hu.1, hu.2.le.trans ht_e_mem.1.2⟩, by linarith⟩
        exact absurd (ht_e_min hu_mem) (not_le.mpr hu.2))
      (hγ₀.continuousOn.mono (Icc_subset_Ici_self))
      (fun u hu ↦ (hγ₀ u (hu.1 : 0 ≤ u)).2.hasDerivWithinAt)
      (fun u hu ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hR₀ u ⟨hu.1, hu.2.le.trans ht_e_mem.1.2⟩).trans (by linarith))
      (le_refl (dist (γ₁ 0) (γ₀ 0))) t_e ⟨ht_e_pos.le, le_rfl⟩
    have hexp_le : Real.exp ((K : ℝ) * (t_e - 0)) ≤ Real.exp ((K : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht_e_mem.1.2]) K.2)
    have hdist_e : dist (γ₁ t_e) (γ₀ t_e) < 1 / 2 := by
      calc dist (γ₁ t_e) (γ₀ t_e) ≤ dist (γ₁ 0) (γ₀ 0) * Real.exp ((K : ℝ) * (t_e - 0)) := h_gron_e
        _ ≤ dist (γ₁ 0) (γ₀ 0) * Real.exp ((K : ℝ) * T) :=
            mul_le_mul_of_nonneg_left hexp_le dist_nonneg
        _ < η := hbound0
        _ ≤ 1 / 2 := min_le_right _ _
    have h_norm_e : ‖γ₁ t_e‖ ≤ ‖γ₀ t_e‖ + dist (γ₁ t_e) (γ₀ t_e) := by
      simpa [dist_eq_norm] using norm_add_le (γ₀ t_e) (γ₁ t_e - γ₀ t_e)
    have hγ0_e : ‖γ₀ t_e‖ ≤ R₀ := hR₀ t_e ht_e_mem.1
    linarith [ht_e_mem.2]
  refine ⟨hs₁_pos, hs₁_lt1, fun t ht ↦ (hstay t ht).le.trans (by linarith), fun t ht ↦ ?_⟩
  have h_gron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ z ↦ p.vectorField z) (s := fun _ ↦ closedBall (0 : ℝ × ℝ) R)
    (fun _ _ ↦ hLip) (hγ₁.continuousOn.mono (Icc_subset_Ici_self))
    (fun u hu ↦ (hγ₁ u (hu.1 : 0 ≤ u)).2.hasDerivWithinAt)
    (fun u hu ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hstay u ⟨hu.1, hu.2.le⟩).le.trans (by linarith))
    (hγ₀.continuousOn.mono (Icc_subset_Ici_self))
    (fun u hu ↦ (hγ₀ u (hu.1 : 0 ≤ u)).2.hasDerivWithinAt)
    (fun u hu ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₀ u ⟨hu.1, hu.2.le⟩).trans (by linarith))
    (le_refl (dist (γ₁ 0) (γ₀ 0))) t ht
  have hexp_le : Real.exp ((K : ℝ) * (t - 0)) ≤ Real.exp ((K : ℝ) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) K.2)
  calc dist (γ₁ t) (γ₀ t) ≤ dist (γ₁ 0) (γ₀ 0) * Real.exp ((K : ℝ) * (t - 0)) := h_gron
    _ ≤ dist (γ₁ 0) (γ₀ 0) * Real.exp ((K : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hexp_le dist_nonneg
    _ < η := hbound0
    _ ≤ ε_tube := min_le_left _ _

private lemma continuousOn_returnS (p : Params) {s_hi : ℝ} (hs_hi : s_hi < 1) :
    ContinuousOn (p.returnS) (Icc (4 / 5) s_hi) := by
  by_cases h_emp : 4 / 5 ≤ s_hi
  · intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hs₀_pos : 0 < s₀ := by linarith [hs₀.1]
    have hs₀_lt : s₀ < 1 := hs₀.2.trans_lt hs_hi
    have hs₀_gt : p.lam < s₀ := by
      have hlam1 : p.lam < 1 / 2 := by linarith [p.hcond, p.ha]
      linarith [hs₀.1]
    let γ₀ := p.forwardFlow s₀ (p.h s₀)
    let c₀ := p.poincareCross hs₀_gt hs₀_lt
    have hx₀_pos : 0 < p.h s₀ := p.h_pos_of_mem_Icc hs₀_pos.le hs₀_lt
    have hγ₀ := p.forwardFlow_isPositiveSolOn hs₀_pos hx₀_pos
    have ht₄_pos : 0 < c₀.t₄ := c₀.ht₀₁.trans (c₀.ht₁₂.trans (c₀.ht₂₃.trans c₀.ht₃₄))
    let ψ₀ : ℝ → ℝ := fun t ↦ (γ₀ t).2 - p.h (γ₀ t).1
    have hψ₀_deriv : HasDerivAt ψ₀ (p.m * ((γ₀ c₀.t₄).1 - p.lam) * (γ₀ c₀.t₄).2) c₀.t₄ := by
      have h1 := hγ₀.hasDerivAt_x ht₄_pos.le
      have h2 := (p.hasDerivAt_h (γ₀ c₀.t₄).1).comp c₀.t₄ (hγ₀.hasDerivAt_s ht₄_pos.le)
      refine (h1.sub h2).congr_deriv ?_
      rw [c₀.hx₄]; ring
    have hdψ_pos : 0 < p.m * ((γ₀ c₀.t₄).1 - p.lam) * (γ₀ c₀.t₄).2 :=
      mul_pos (mul_pos p.hm (sub_pos.mpr c₀.hs₄_gt)) (hγ₀.x_pos ht₄_pos.le)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp
      (hψ₀_deriv.tendsto_slope_zero_right (Ioi_mem_nhds hdψ_pos))
    have h_after : ∀ r ∈ Ioo 0 δ₀, 0 < ψ₀ (c₀.t₄ + r) := fun r hr ↦ by
      have hball : r ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
      have hpos : 0 < r⁻¹ • (ψ₀ (c₀.t₄ + r) - ψ₀ c₀.t₄) := hδ₀ ⟨hball, hr.1⟩
      rw [show ψ₀ c₀.t₄ = 0 from sub_eq_zero.mpr c₀.hx₄, sub_zero, smul_eq_mul,
        inv_mul_eq_div] at hpos
      exact (div_pos_iff_of_pos_right hr.1).mp hpos
    let T := c₀.t₄ + δ₀ / 2
    have hT_pos : 0 < T := by dsimp [T]; linarith
    obtain ⟨R₀_raw, hR₀_raw⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
        (hγ₀.continuousOn.mono Icc_subset_Ici_self).norm).bddAbove
    let R₀ : ℝ := max R₀_raw 1
    let R : ℝ := R₀ + 1
    let C_vec : ℝ := ((1 + R) * (R + p.a) + R) * R + 1
    have hC_vec_pos : 0 < C_vec := by
      have hR_pos : 0 < R := by dsimp [R, R₀]; linarith [le_max_right R₀_raw (1 : ℝ)]
      have hpa : 0 < p.a := p.ha
      positivity
    obtain ⟨σ_cont, hσ_cont_pos, hσ_cont⟩ := Metric.continuousAt_iff.mp
      (hγ₀.continuousOn.continuousAt (Ici_mem_nhds ht₄_pos)) (ε / 2) (half_pos hε)
    let σ : ℝ := min (c₀.t₁ / 3) (min ((c₀.t₂ - c₀.t₁) / 3)
      (min ((c₀.t₃ - c₀.t₂) / 3) (min ((c₀.t₄ - c₀.t₃) / 3)
      (min (δ₀ / 2) (min ((s₀ - p.lam) / (4 * C_vec)) (σ_cont / 2))))))
    have hσ_pos : 0 < σ := lt_min (by linarith [c₀.ht₀₁])
      (lt_min (by linarith [c₀.ht₁₂]) (lt_min (by linarith [c₀.ht₂₃])
      (lt_min (by linarith [c₀.ht₃₄]) (lt_min (half_pos hδ₀_pos)
      (lt_min (div_pos (sub_pos.mpr hs₀_gt) (by positivity)) (half_pos hσ_cont_pos))))))
    have hσ_t1_le : σ ≤ c₀.t₁ / 3 := min_le_left _ _
    have hσ_12_le : σ ≤ (c₀.t₂ - c₀.t₁) / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hσ_23_le : σ ≤ (c₀.t₃ - c₀.t₂) / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hσ_34_le : σ ≤ (c₀.t₄ - c₀.t₃) / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have hσ_δ0 : σ ≤ δ₀ / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hσ_C : σ ≤ (s₀ - p.lam) / (4 * C_vec) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hσ_cont_le : σ ≤ σ_cont / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hγ₀_cont_Ici : ContinuousOn γ₀ (Ici 0) := hγ₀.continuousOn
    have hψ₀_cont : ContinuousOn ψ₀ (Ici 0) :=
      hγ₀_cont_Ici.snd.sub (p.contDiff_h.continuous.comp_continuousOn hγ₀_cont_Ici.fst)
    obtain ⟨g₁, hg₁_pos, hg₁⟩ := min_pos_on_Icc (by linarith [hσ_t1_le] : σ ≤ c₀.t₁ - σ)
      ((hγ₀_cont_Ici.fst.mono (fun t ht ↦ by
        change (0 : ℝ) ≤ t; linarith [ht.1, hσ_pos])).sub continuousOn_const)
      (fun t ht ↦ sub_pos.mpr (c₀.hR1 t ⟨by linarith [ht.1, hσ_pos],
        by linarith [ht.2, hσ_pos]⟩).2)
    have hg₂_pos : 0 < p.lam - (γ₀ (c₀.t₁ + σ)).1 :=
      sub_pos.mpr (c₀.hR2 (c₀.t₁ + σ) ⟨by linarith [hσ_pos],
        by linarith [hσ_12_le, c₀.ht₁₂]⟩).2
    obtain ⟨g₃, hg₃_pos, hg₃⟩ := min_pos_on_Icc (by linarith [c₀.ht₁₂] : c₀.t₁ - σ ≤ c₀.t₂ - σ)
      (hψ₀_cont.mono (fun t ht ↦ by change (0 : ℝ) ≤ t; linarith [ht.1, hσ_t1_le, c₀.ht₀₁]))
      (fun t ht ↦ by
        rcases lt_trichotomy t c₀.t₁ with ht₁ | rfl | ht₁
        · exact sub_pos.mpr (c₀.hR1 t ⟨by linarith [ht.1, hσ_t1_le, c₀.ht₀₁], ht₁⟩).1
        · dsimp [ψ₀]; rw [c₀.hs₁]; exact sub_pos.mpr c₀.hx₁_gt
        · exact sub_pos.mpr (c₀.hR2 t ⟨ht₁, by linarith [ht.2, hσ_pos]⟩).1)
    have hg₄_pos : 0 < p.h (γ₀ (c₀.t₂ + σ)).1 - (γ₀ (c₀.t₂ + σ)).2 :=
      sub_pos.mpr (c₀.hR3 (c₀.t₂ + σ) ⟨by linarith [hσ_pos],
        by linarith [hσ_23_le, c₀.ht₂₃]⟩).1
    obtain ⟨g₅, hg₅_pos, hg₅⟩ := min_pos_on_Icc (by linarith [c₀.ht₂₃] : c₀.t₂ - σ ≤ c₀.t₃ - σ)
      (continuousOn_const.sub (hγ₀_cont_Ici.fst.mono
        (fun t ht ↦ by change (0 : ℝ) ≤ t; linarith [ht.1, hσ_12_le, hσ_t1_le, c₀.ht₀₁, c₀.ht₁₂])))
      (fun t ht ↦ by
        rcases lt_trichotomy t c₀.t₂ with ht₂ | rfl | ht₂
        · exact sub_pos.mpr (c₀.hR2 t ⟨by linarith [ht.1, hσ_12_le, c₀.ht₁₂], ht₂⟩).2
        · exact sub_pos.mpr c₀.hs₂_lt
        · exact sub_pos.mpr (c₀.hR3 t ⟨ht₂, by linarith [ht.2, hσ_pos]⟩).2)
    have hg₆_pos : 0 < (γ₀ (c₀.t₃ + σ)).1 - p.lam :=
      sub_pos.mpr (c₀.hR4 (c₀.t₃ + σ) ⟨by linarith [hσ_pos],
        by linarith [hσ_34_le, c₀.ht₃₄]⟩).2
    obtain ⟨g₇, hg₇_pos, hg₇⟩ := min_pos_on_Icc (by linarith [c₀.ht₃₄] : c₀.t₃ - σ ≤ c₀.t₄ - σ)
      ((hψ₀_cont.mono (fun t ht ↦ by
        change (0 : ℝ) ≤ t
        linarith [ht.1, hσ_23_le, hσ_12_le, hσ_t1_le, c₀.ht₀₁, c₀.ht₁₂, c₀.ht₂₃])).neg)
      (fun t ht ↦ by
        dsimp [ψ₀]; rw [neg_sub]
        rcases lt_trichotomy t c₀.t₃ with ht₃ | rfl | ht₃
        · exact sub_pos.mpr (c₀.hR3 t ⟨by linarith [ht.1, hσ_23_le, c₀.ht₂₃], ht₃⟩).1
        · rw [c₀.hs₃]; exact sub_pos.mpr c₀.hx₃_lt
        · exact sub_pos.mpr (c₀.hR4 t ⟨ht₃, by linarith [ht.2, hσ_pos]⟩).1)
    have hg₈_pos : 0 < (γ₀ (c₀.t₄ + σ)).2 - p.h (γ₀ (c₀.t₄ + σ)).1 :=
      h_after σ ⟨hσ_pos, by linarith⟩
    let g₂ := p.lam - (γ₀ (c₀.t₁ + σ)).1
    let g₄ := p.h (γ₀ (c₀.t₂ + σ)).1 - (γ₀ (c₀.t₂ + σ)).2
    let g₆ := (γ₀ (c₀.t₃ + σ)).1 - p.lam
    let g₈ := (γ₀ (c₀.t₄ + σ)).2 - p.h (γ₀ (c₀.t₄ + σ)).1
    let g_min : ℝ := min (min g₁ g₂) (min (min g₃ g₄) (min (min g₅ g₆) (min g₇ g₈)))
    have hg_min_pos : 0 < g_min :=
      lt_min (lt_min hg₁_pos hg₂_pos) (lt_min (lt_min hg₃_pos hg₄_pos)
        (lt_min (lt_min hg₅_pos hg₆_pos) (lt_min hg₇_pos hg₈_pos)))
    have hL_pos : 0 < 2 + p.a + 2 * R := by
      have : 0 < R := by linarith [le_max_right R₀_raw 1]
      linarith [p.ha]
    let ε_tube : ℝ := min (ε / 2) (min (g_min / (2 + p.a + 2 * R))
      (min (1 / 2) ((s₀ - p.lam) / 4)))
    have hε_tube_pos : 0 < ε_tube := lt_min (half_pos hε)
      (lt_min (div_pos hg_min_pos hL_pos) (lt_min (by norm_num) (div_pos (sub_pos.mpr hs₀_gt)
        (by norm_num))))
    obtain ⟨_, _, δ_tube, hδ_tube_pos, _, h_tube⟩ :=
      p.gronwall_tube_flow hs₀_pos hs₀_lt hT_pos hε_tube_pos
    let δ : ℝ := min δ_tube ((s₀ - p.lam) / 4)
    have hδ_pos : 0 < δ := lt_min hδ_tube_pos (div_pos (sub_pos.mpr hs₀_gt) (by norm_num))
    refine ⟨δ, hδ_pos, fun {s₁} _ hs₁_dist ↦ ?_⟩
    rw [Real.dist_eq] at hs₁_dist ⊢
    obtain ⟨hs₁_pos, hs₁_lt1, _, hdist₁⟩ :=
      h_tube s₁ (lt_of_lt_of_le hs₁_dist (min_le_left _ _))
    have hs₁_gt : p.lam < s₁ := by
      have : |s₁ - s₀| < (s₀ - p.lam) / 4 := lt_of_lt_of_le hs₁_dist (min_le_right _ _)
      linarith [(abs_lt.mp this).1]
    rw [returnS_eq hs₁_gt hs₁_lt1, returnS_eq hs₀_gt hs₀_lt]
    let γ₁ := p.forwardFlow s₁ (p.h s₁)
    let c₁ := p.poincareCross hs₁_gt hs₁_lt1
    have hx₁_pos : 0 < p.h s₁ := p.h_pos_of_mem_Icc hs₁_pos.le hs₁_lt1
    have hγ₁ := p.forwardFlow_isPositiveSolOn hs₁_pos hx₁_pos
    have h_fst_err : ∀ t ∈ Icc 0 T, |(γ₁ t).1 - (γ₀ t).1| < ε_tube := fun t ht ↦ by
      have h1 : |(γ₁ t).1 - (γ₀ t).1| ≤ dist (γ₁ t) (γ₀ t) := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      exact h1.trans_lt (hdist₁ t ht)
    have h_snd_err : ∀ t ∈ Icc 0 T, |(γ₁ t).2 - (γ₀ t).2| < ε_tube := fun t ht ↦ by
      have h2 : |(γ₁ t).2 - (γ₀ t).2| ≤ dist (γ₁ t) (γ₀ t) := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      exact h2.trans_lt (hdist₁ t ht)
    have h_norm0 : ∀ t ∈ Icc 0 T, ‖γ₀ t‖ ≤ R₀ := fun t ht ↦
      (hR₀_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have h_lip_err : ∀ t ∈ Icc 0 T,
        |((γ₁ t).2 - p.h (γ₁ t).1) - ((γ₀ t).2 - p.h (γ₀ t).1)| < g_min := fun t ht ↦ by
      have h_b0 : |(γ₀ t).1| ≤ R := by
        have h1 : |(γ₀ t).1| ≤ ‖γ₀ t‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
        exact h1.trans ((h_norm0 t ht).trans (by linarith))
      have h_b1 : |(γ₁ t).1| ≤ R := by
        have h1 : |(γ₁ t).1| ≤ ‖γ₁ t‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
        have h_n1 : ‖γ₁ t‖ ≤ R := by
          have htri : ‖γ₁ t‖ ≤ ‖γ₀ t‖ + dist (γ₁ t) (γ₀ t) := by
            simpa [dist_eq_norm] using norm_add_le (γ₀ t) (γ₁ t - γ₀ t)
          have hd : dist (γ₁ t) (γ₀ t) ≤ 1 / 2 :=
            (hdist₁ t ht).le.trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))
          linarith [h_norm0 t ht]
        exact h1.trans h_n1
      have h_lip : |p.h (γ₁ t).1 - p.h (γ₀ t).1| ≤ (1 + p.a + 2 * R) * |(γ₁ t).1 - (γ₀ t).1| := by
        have heq : p.h (γ₁ t).1 - p.h (γ₀ t).1 =
            (1 - p.a - (γ₁ t).1 - (γ₀ t).1) * ((γ₁ t).1 - (γ₀ t).1) := by
          rw [h_apply, h_apply]; ring
        rw [heq, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 := abs_sub (1 - p.a - (γ₁ t).1) (γ₀ t).1
        have h2 := abs_sub (1 - p.a) (γ₁ t).1
        have h3 := abs_sub (1 : ℝ) p.a
        rw [abs_of_pos one_pos, abs_of_pos p.ha] at h3
        linarith
      have h_sum_err : |((γ₁ t).2 - p.h (γ₁ t).1) - ((γ₀ t).2 - p.h (γ₀ t).1)| ≤
          |(γ₁ t).2 - (γ₀ t).2| + |p.h (γ₀ t).1 - p.h (γ₁ t).1| := by
        rw [show ((γ₁ t).2 - p.h (γ₁ t).1) - ((γ₀ t).2 - p.h (γ₀ t).1) =
            ((γ₁ t).2 - (γ₀ t).2) + (p.h (γ₀ t).1 - p.h (γ₁ t).1) by ring]
        exact abs_add_le _ _
      have h_e1 : |(γ₁ t).2 - (γ₀ t).2| < ε_tube := h_snd_err t ht
      have h_e2 : |p.h (γ₀ t).1 - p.h (γ₁ t).1| ≤ (1 + p.a + 2 * R) * |(γ₁ t).1 - (γ₀ t).1| := by
        rw [abs_sub_comm (p.h (γ₀ t).1)]; exact h_lip
      have h_e3 : (1 + p.a + 2 * R) * |(γ₁ t).1 - (γ₀ t).1| < (1 + p.a + 2 * R) * ε_tube :=
        mul_lt_mul_of_pos_left (h_fst_err t ht)
          (by linarith [p.ha, show 0 < R by linarith [le_max_right R₀_raw 1]])
      have h_tube_le : ε_tube ≤ g_min / (2 + p.a + 2 * R) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h_bound : (2 + p.a + 2 * R) * ε_tube ≤ g_min := by
        rw [mul_comm]; exact (le_div_iff₀ hL_pos).mp h_tube_le
      linarith
    have h_eps_gmin : ε_tube ≤ g_min := by
      have h1 : ε_tube ≤ g_min / (2 + p.a + 2 * R) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : g_min / (2 + p.a + 2 * R) ≤ g_min :=
        div_le_self hg_min_pos.le
          (by linarith [p.ha, show 0 < R by linarith [le_max_right R₀_raw 1]])
      exact h1.trans h2
    have h_init_s : ∀ t ∈ Icc 0 σ, p.lam < (γ₁ t).1 := fun t ht ↦ by
      have h_deriv_bd : ∀ u ∈ Icc 0 σ, ‖((p.h (γ₁ u).1 - (γ₁ u).2) * (γ₁ u).1)‖ ≤ C_vec := by
        intro u hu
        have hσ_T : σ ≤ T := by dsimp [T]; linarith [hσ_δ0, c₀.ht₀₁, c₀.ht₁₂, c₀.ht₂₃, c₀.ht₃₄]
        have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hσ_T⟩
        have h_n1 : ‖γ₁ u‖ ≤ R := by
          have htri : ‖γ₁ u‖ ≤ ‖γ₀ u‖ + dist (γ₁ u) (γ₀ u) := by
            simpa [dist_eq_norm] using norm_add_le (γ₀ u) (γ₁ u - γ₀ u)
          have hd : dist (γ₁ u) (γ₀ u) ≤ 1 / 2 :=
            (hdist₁ u huT).le.trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))
          linarith [h_norm0 u huT]
        have ha1 : |(γ₁ u).1| ≤ R := by
          have h1 : |(γ₁ u).1| ≤ ‖γ₁ u‖ := by
            rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
          exact h1.trans h_n1
        have ha2 : |(γ₁ u).2| ≤ R := by
          have h2 : |(γ₁ u).2| ≤ ‖γ₁ u‖ := by
            rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
          exact h2.trans h_n1
        have hh_bd : |p.h (γ₁ u).1| ≤ (1 + R) * (R + p.a) := by
          rw [h_apply, abs_mul]
          exact mul_le_mul (by calc |1 - (γ₁ u).1| ≤ |1| + |(γ₁ u).1| := abs_sub _ _
            _ ≤ 1 + R := by rw [abs_one]; linarith)
            (by calc |(γ₁ u).1 + p.a| ≤ |(γ₁ u).1| + |p.a| := abs_add_le _ _
              _ ≤ R + p.a := by rw [abs_of_pos p.ha]; linarith)
            (abs_nonneg _) (by positivity)
        have h_diff_bd : |p.h (γ₁ u).1 - (γ₁ u).2| ≤ (1 + R) * (R + p.a) + R :=
          (abs_sub _ _).trans (add_le_add hh_bd ha2)
        have hR_nn : 0 ≤ R := by linarith [le_max_right R₀_raw 1]
        have hpa_nn : 0 ≤ p.a := p.ha.le
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul h_diff_bd ha1 (abs_nonneg _) (by positivity)).trans
          (by dsimp [C_vec]; linarith)
      have h_mvt := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu ↦ (hγ₁.hasDerivAt_s hu.1).hasDerivWithinAt)
        (fun u hu ↦ h_deriv_bd u (Ico_subset_Icc_self hu)) t ht
      rw [sub_zero] at h_mvt
      have h_prod : C_vec * t ≤ C_vec * σ := mul_le_mul_of_nonneg_left ht.2 hC_vec_pos.le
      have hγ₁₀ : γ₁ 0 = (s₁, p.h s₁) := p.forwardFlow_apply_zero hs₁_pos hx₁_pos
      have h_ds : |s₁ - s₀| < (s₀ - p.lam) / 4 := lt_of_lt_of_le hs₁_dist (min_le_right _ _)
      have h_cs : C_vec * σ ≤ (s₀ - p.lam) / 4 := by
        calc C_vec * σ ≤ C_vec * ((s₀ - p.lam) / (4 * C_vec)) :=
              mul_le_mul_of_nonneg_left hσ_C hC_vec_pos.le
          _ = (s₀ - p.lam) / 4 := by field_simp [hC_vec_pos.ne']
      change |(γ₁ t).1 - (γ₁ 0).1| ≤ C_vec * t at h_mvt
      rw [hγ₁₀] at h_mvt
      linarith [(abs_le.mp (h_mvt.trans (h_prod.trans h_cs))).1, (abs_lt.mp h_ds).1]
    have hT_gt : c₀.t₄ + σ ≤ T := by dsimp [T]; linarith [hσ_δ0]
    have ht1_range : c₁.t₁ ∈ Ioo (c₀.t₁ - σ) (c₀.t₁ + σ) := by
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have h_gt_σ : σ < c₁.t₁ := by
          by_contra hleσ
          push Not at hleσ
          have h1 := h_init_s c₁.t₁ ⟨c₁.ht₀₁.le, hleσ⟩
          linarith [c₁.hs₁]
        have h_mem : c₁.t₁ ∈ Icc σ (c₀.t₁ - σ) := ⟨h_gt_σ.le, hle⟩
        have h_T : c₁.t₁ ∈ Icc 0 T :=
          ⟨c₁.ht₀₁.le, hle.trans (by linarith [hT_gt, c₀.ht₁₂, c₀.ht₂₃, c₀.ht₃₄])⟩
        have h_gap : g₁ ≤ (γ₀ c₁.t₁).1 - p.lam := hg₁ c₁.t₁ h_mem
        have h_err : |(γ₁ c₁.t₁).1 - (γ₀ c₁.t₁).1| < g_min :=
          (h_fst_err c₁.t₁ h_T).trans_le h_eps_gmin
        have h_gmin : g_min ≤ g₁ := (min_le_left _ _).trans (min_le_left _ _)
        linarith [(abs_lt.mp h_err).1, c₁.hs₁]
      · by_contra hle
        push Not at hle
        have h_T : c₀.t₁ + σ ∈ Icc 0 T :=
          ⟨by linarith [c₀.ht₀₁], by linarith [hT_gt, c₀.ht₁₂, c₀.ht₂₃, c₀.ht₃₄]⟩
        have h_ge_lam : p.lam ≤ (γ₁ (c₀.t₁ + σ)).1 := by
          rcases lt_or_eq_of_le (by linarith : c₀.t₁ + σ ≤ c₁.t₁) with hlt | heq
          · exact (c₁.hR1 (c₀.t₁ + σ) ⟨by linarith [c₀.ht₀₁], hlt⟩).2.le
          · rw [heq, c₁.hs₁]
        have h_err : |(γ₁ (c₀.t₁ + σ)).1 - (γ₀ (c₀.t₁ + σ)).1| < g_min :=
          (h_fst_err (c₀.t₁ + σ) h_T).trans_le h_eps_gmin
        have h_gmin : g_min ≤ g₂ := (min_le_left _ _).trans (min_le_right _ _)
        linarith [(abs_lt.mp h_err).2]
    have ht2_range : c₁.t₂ ∈ Ioo (c₀.t₂ - σ) (c₀.t₂ + σ) := by
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have h_mem : c₁.t₂ ∈ Icc (c₀.t₁ - σ) (c₀.t₂ - σ) :=
          ⟨(ht1_range.1.trans c₁.ht₁₂).le, hle⟩
        have h_T : c₁.t₂ ∈ Icc 0 T :=
          ⟨(c₁.ht₀₁.trans c₁.ht₁₂).le, hle.trans (by linarith [hT_gt, c₀.ht₂₃, c₀.ht₃₄])⟩
        have h_gap : g₃ ≤ (γ₀ c₁.t₂).2 - p.h (γ₀ c₁.t₂).1 := hg₃ c₁.t₂ h_mem
        have h_err := h_lip_err c₁.t₂ h_T
        have h_gmin : g_min ≤ g₃ :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith [(abs_lt.mp h_err).1, c₁.hx₂]
      · by_contra hle
        push Not at hle
        have h_T : c₀.t₂ + σ ∈ Icc 0 T :=
          ⟨by linarith [c₀.ht₀₁, c₀.ht₁₂], by linarith [hT_gt, c₀.ht₂₃, c₀.ht₃₄]⟩
        have h_gt1 : c₁.t₁ < c₀.t₂ + σ := by linarith [ht1_range.2]
        have h_ge_h : p.h (γ₁ (c₀.t₂ + σ)).1 ≤ (γ₁ (c₀.t₂ + σ)).2 := by
          rcases lt_or_eq_of_le (by linarith : c₀.t₂ + σ ≤ c₁.t₂) with hlt | heq
          · exact (c₁.hR2 (c₀.t₂ + σ) ⟨h_gt1, hlt⟩).1.le
          · rw [heq, c₁.hx₂]
        have h_err := h_lip_err (c₀.t₂ + σ) h_T
        have h_gmin : g_min ≤ g₄ :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith [(abs_lt.mp h_err).2]
    have ht3_range : c₁.t₃ ∈ Ioo (c₀.t₃ - σ) (c₀.t₃ + σ) := by
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have h_mem : c₁.t₃ ∈ Icc (c₀.t₂ - σ) (c₀.t₃ - σ) :=
          ⟨(ht2_range.1.trans c₁.ht₂₃).le, hle⟩
        have h_T : c₁.t₃ ∈ Icc 0 T :=
          ⟨(c₁.ht₀₁.trans (c₁.ht₁₂.trans c₁.ht₂₃)).le, hle.trans (by linarith [hT_gt, c₀.ht₃₄])⟩
        have h_gap : g₅ ≤ p.lam - (γ₀ c₁.t₃).1 := hg₅ c₁.t₃ h_mem
        have h_err : |(γ₁ c₁.t₃).1 - (γ₀ c₁.t₃).1| < g_min :=
          (h_fst_err c₁.t₃ h_T).trans_le h_eps_gmin
        have h_gmin : g_min ≤ g₅ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
            (min_le_left _ _)))
        linarith [(abs_lt.mp h_err).2, c₁.hs₃]
      · by_contra hle
        push Not at hle
        have h_T : c₀.t₃ + σ ∈ Icc 0 T :=
          ⟨by linarith [c₀.ht₀₁, c₀.ht₁₂, c₀.ht₂₃], by linarith [hT_gt, c₀.ht₃₄]⟩
        have h_gt2 : c₁.t₂ < c₀.t₃ + σ := by linarith [ht2_range.2]
        have h_le_lam : (γ₁ (c₀.t₃ + σ)).1 ≤ p.lam := by
          rcases lt_or_eq_of_le (by linarith : c₀.t₃ + σ ≤ c₁.t₃) with hlt | heq
          · exact (c₁.hR3 (c₀.t₃ + σ) ⟨h_gt2, hlt⟩).2.le
          · rw [heq, c₁.hs₃]
        have h_err : |(γ₁ (c₀.t₃ + σ)).1 - (γ₀ (c₀.t₃ + σ)).1| < g_min :=
          (h_fst_err (c₀.t₃ + σ) h_T).trans_le h_eps_gmin
        have h_gmin : g_min ≤ g₆ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
            (min_le_right _ _)))
        linarith [(abs_lt.mp h_err).1]
    have ht4_range : c₁.t₄ ∈ Ioo (c₀.t₄ - σ) (c₀.t₄ + σ) := by
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have h_mem : c₁.t₄ ∈ Icc (c₀.t₃ - σ) (c₀.t₄ - σ) :=
          ⟨(ht3_range.1.trans c₁.ht₃₄).le, hle⟩
        have h_T : c₁.t₄ ∈ Icc 0 T :=
          ⟨(c₁.ht₀₁.trans (c₁.ht₁₂.trans (c₁.ht₂₃.trans c₁.ht₃₄))).le,
            hle.trans (by linarith [hT_gt])⟩
        have h_gap : g₇ ≤ p.h (γ₀ c₁.t₄).1 - (γ₀ c₁.t₄).2 := by
          have h_g := hg₇ c₁.t₄ h_mem; dsimp [ψ₀] at h_g; rw [h_apply]; linarith
        have h_err := h_lip_err c₁.t₄ h_T
        have h_gmin : g_min ≤ g₇ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _)))
        linarith [(abs_lt.mp h_err).2, c₁.hx₄]
      · by_contra hle
        push Not at hle
        have h_T : c₀.t₄ + σ ∈ Icc 0 T :=
          ⟨by linarith [c₀.ht₀₁, c₀.ht₁₂, c₀.ht₂₃, c₀.ht₃₄], hT_gt⟩
        have h_gt3 : c₁.t₃ < c₀.t₄ + σ := by linarith [ht3_range.2]
        have h_le_h : (γ₁ (c₀.t₄ + σ)).2 ≤ p.h (γ₁ (c₀.t₄ + σ)).1 := by
          rcases lt_or_eq_of_le (by linarith : c₀.t₄ + σ ≤ c₁.t₄) with hlt | heq
          · exact (c₁.hR4 (c₀.t₄ + σ) ⟨h_gt3, hlt⟩).1.le
          · rw [heq, c₁.hx₄]
        have h_err := h_lip_err (c₀.t₄ + σ) h_T
        have h_gmin : g_min ≤ g₈ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_right _ _)))
        linarith [(abs_lt.mp h_err).1]
    have hc1_t4_T : c₁.t₄ ∈ Icc 0 T :=
      ⟨(c₁.ht₀₁.trans (c₁.ht₁₂.trans (c₁.ht₂₃.trans c₁.ht₃₄))).le, by linarith [ht4_range.2, hT_gt]⟩
    have h_e_tube : |(γ₁ c₁.t₄).1 - (γ₀ c₁.t₄).1| < ε / 2 :=
      (h_fst_err c₁.t₄ hc1_t4_T).trans_le (min_le_left _ _)
    have h_e_cont : |(γ₀ c₁.t₄).1 - (γ₀ c₀.t₄).1| < ε / 2 := by
      have h_dist_t : dist c₁.t₄ c₀.t₄ < σ_cont := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht4_range.1], by linarith [ht4_range.2]⟩
      have h_cont_g := hσ_cont h_dist_t
      have h1 : |(γ₀ c₁.t₄).1 - (γ₀ c₀.t₄).1| ≤ dist (γ₀ c₁.t₄) (γ₀ c₀.t₄) := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      exact h1.trans_lt h_cont_g
    calc |(γ₁ c₁.t₄).1 - (γ₀ c₀.t₄).1|
        ≤ |(γ₁ c₁.t₄).1 - (γ₀ c₁.t₄).1| + |(γ₀ c₁.t₄).1 - (γ₀ c₀.t₄).1| := by
          rw [show (γ₁ c₁.t₄).1 - (γ₀ c₀.t₄).1 =
              ((γ₁ c₁.t₄).1 - (γ₀ c₁.t₄).1) + ((γ₀ c₁.t₄).1 - (γ₀ c₀.t₄).1) by ring]
          exact abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h_e_tube h_e_cont
      _ = ε := add_halves ε
  · intro s₀ hs₀; exfalso; exact h_emp (hs₀.1.trans hs₀.2)

/-- **Unconditional periodic orbit existence under `IsSmallParam`**: using `Statement 4` at
`s₀ = 0.8`, the uniform exit bound `s₄ < s_cap < 1`, Grönwall continuous dependence, and the
intermediate value theorem on `[0.8, s_cap]`, system `(*)` admits a non-constant periodic
positive solution in the open positive quadrant. -/
theorem exists_isPeriodicPositiveSol_of_isSmallParam (p : Params) (hp : p.IsSmallParam) :
    ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), p.IsPeriodicPositiveSol γ T := by
  let xm_lo := p.xminLower p.xmaxUpper
  have hxm_pos : 0 < xm_lo := by
    have ha_lt := (p.a_lt_xmaxLower (by linarith [p.ha] : (1 - p.a) / 2 ≤ 4 / 5)).trans
      (p.xmaxLower_lt_xmaxUpper (by linarith [p.ha]) (by norm_num))
    exact p.xminLower_pos ha_lt
  have h1a_pos : 0 < 1 + p.a := by linarith [p.ha]
  let s_cap : ℝ := 1 - xm_lo / (2 * (1 + p.a))
  have hs_cap_lt1 : s_cap < 1 := by
    have hdiv : 0 < xm_lo / (2 * (1 + p.a)) := div_pos hxm_pos (by positivity)
    dsimp [s_cap]; linarith
  have hs45_gt : 4 / 5 < p.returnS (4 / 5) := by
    have hs₀_gt : p.lam < 4 / 5 := by linarith [hp.lam_le]
    rw [returnS_eq hs₀_gt (by norm_num)]
    let c := p.poincareCross hs₀_gt (by norm_num)
    have hx45_pos : 0 < p.h (4 / 5) := p.h_pos_of_mem_Icc (by norm_num) (by norm_num)
    have h45_pos : (0 : ℝ) < 4 / 5 := by norm_num
    have hγ := p.forwardFlow_isPositiveSolOn h45_pos hx45_pos
    exact (c.statement4 hp (hγ.mono Icc_subset_Ici_self) le_rfl (by norm_num)
      (p.forwardFlow_apply_zero h45_pos hx45_pos)).1
  have hs45_lt_cap : 4 / 5 < s_cap := by
    have h1 := p.returnS_lt_cap (le_refl (4 / 5)) (by norm_num) hp
    have h_gap : xm_lo / (2 * (1 + p.a)) < xm_lo / (1 + p.a) :=
      div_lt_div_of_pos_left hxm_pos h1a_pos (by linarith)
    linarith [h1, h_gap]
  have hs_cap_ret : p.returnS s_cap < s_cap := by
    have h1 := p.returnS_lt_cap hs45_lt_cap.le hs_cap_lt1 hp
    have h_gap : xm_lo / (2 * (1 + p.a)) < xm_lo / (1 + p.a) :=
      div_lt_div_of_pos_left hxm_pos h1a_pos (by linarith)
    linarith [h1, h_gap]
  let g : ℝ → ℝ := fun s ↦ p.returnS s - s
  have hg_cont : ContinuousOn g (Icc (4 / 5) s_cap) :=
    (p.continuousOn_returnS hs_cap_lt1).sub continuousOn_id
  have hg_45 : 0 < g (4 / 5) := sub_pos.mpr hs45_gt
  have hg_cap : g s_cap < 0 := sub_neg.mpr hs_cap_ret
  obtain ⟨s_star, hs_star_mem, hs_star_zero⟩ :=
    intermediate_value_Icc' hs45_lt_cap.le hg_cont ⟨hg_cap.le, hg_45.le⟩
  have hs_star_ret : p.returnS s_star = s_star := sub_eq_zero.mp hs_star_zero
  have hs_star_lt1 : s_star < 1 := hs_star_mem.2.trans_lt hs_cap_lt1
  have hs_star_gt : p.lam < s_star := by linarith [hp.lam_le, hs_star_mem.1]
  have hs_star_pos : 0 < s_star := p.hlam.trans hs_star_gt
  have hx_star_pos : 0 < p.h s_star := p.h_pos_of_mem_Icc hs_star_pos.le hs_star_lt1
  let γ := p.forwardFlow s_star (p.h s_star)
  have hγ_sol := p.forwardFlow_isPositiveSolOn hs_star_pos hx_star_pos
  let c := p.poincareCross hs_star_gt hs_star_lt1
  let T := c.t₄
  have hT_pos : 0 < T := c.ht₀₁.trans (c.ht₁₂.trans (c.ht₂₃.trans c.ht₃₄))
  have hs_T : (γ T).1 = s_star := by
    have hret : p.returnS s_star = (γ T).1 := returnS_eq hs_star_gt hs_star_lt1
    rw [← hret, hs_star_ret]
  have hγ₀_val : γ 0 = (s_star, p.h s_star) := p.forwardFlow_apply_zero hs_star_pos hx_star_pos
  have hγ_T_eq_0 : γ T = γ 0 := by
    rw [hγ₀_val]
    exact Prod.ext hs_T (by rw [c.hx₄, hs_T])
  let γ_per : ℝ → ℝ × ℝ := fun t ↦ γ (t - (⌊t / T⌋ : ℝ) * T)
  have h_mod_mem : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Ico 0 T := fun t ↦ by
    have h1 := Int.floor_le (t / T)
    have h2 := Int.lt_floor_add_one (t / T)
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hT_pos).mp h1; linarith
    · have := (div_lt_iff₀ hT_pos).mp h2; linarith
  have h_floor_eq : ∀ (t : ℝ) (k : ℤ), (k : ℝ) * T ≤ t → t < ((k : ℝ) + 1) * T →
      ⌊t / T⌋ = k := fun t k hk1 hk2 ↦ by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hT_pos).mpr (by linarith), (div_lt_iff₀ hT_pos).mpr (by linarith)⟩
  have hγ_per_sol : p.IsPositiveSolOn γ_per univ := by
    intro t _
    have h_mem := h_mod_mem t
    refine ⟨(hγ_sol _ h_mem.1).1, ?_⟩
    let k := ⌊t / T⌋
    have h_ge : (k : ℝ) * T ≤ t := (le_div_iff₀ hT_pos).mp (Int.floor_le (t / T))
    have h_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T))
    rcases eq_or_lt_of_le h_ge with heq | hgt
    · have ht_eq : t = (k : ℝ) * T := heq.symm
      rw [ht_eq]
      have h_mod_zero : γ_per ((k : ℝ) * T) = γ 0 := by
        dsimp [γ_per]
        rw [h_floor_eq ((k : ℝ) * T) k le_rfl (by nlinarith)]
        simp
      have h_right : HasDerivWithinAt γ_per (p.vectorField (γ 0)) (Ici ((k : ℝ) * T))
          ((k : ℝ) * T) := by
        have h_base : HasDerivAt (fun u : ℝ ↦ γ (u - (k : ℝ) * T)) (p.vectorField (γ 0))
            ((k : ℝ) * T) := by
          have hg : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 ((k : ℝ) * T) :=
            (hasDerivAt_id' ((k : ℝ) * T)).sub_const ((k : ℝ) * T)
          have hd := (hγ_sol 0 le_rfl).2.scomp_of_eq ((k : ℝ) * T) hg (sub_self _).symm
          rw [one_smul] at hd
          convert hd using 1; rfl
        have h_nhds : Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈
            𝓝[Ici ((k : ℝ) * T)] ((k : ℝ) * T) :=
          Ico_mem_nhdsGE (by linarith)
        refine h_base.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
          (le_rfl : (k : ℝ) * T ∈ Ici ((k : ℝ) * T))
        filter_upwards [h_nhds] with u hu
        dsimp [γ_per]
        rw [h_floor_eq u k hu.1 hu.2]
      have h_left : HasDerivWithinAt γ_per (p.vectorField (γ 0)) (Iic ((k : ℝ) * T))
          ((k : ℝ) * T) := by
        have h_sub_eq : (k : ℝ) * T - ((k - 1 : ℤ) : ℝ) * T = T := by push_cast; ring
        have h_base : HasDerivAt (fun u : ℝ ↦ γ (u - ((k - 1 : ℤ) : ℝ) * T))
            (p.vectorField (γ 0)) ((k : ℝ) * T) := by
          have hg : HasDerivAt (fun u : ℝ ↦ u - ((k - 1 : ℤ) : ℝ) * T) 1 ((k : ℝ) * T) :=
            (hasDerivAt_id' ((k : ℝ) * T)).sub_const (((k - 1 : ℤ) : ℝ) * T)
          have hd := (hγ_sol T hT_pos.le).2.scomp_of_eq ((k : ℝ) * T) hg h_sub_eq.symm
          change HasDerivAt (γ ∘ fun u ↦ u - ((k - 1 : ℤ) : ℝ) * T)
            (1 • p.vectorField (γ T)) ((k : ℝ) * T) at hd
          rw [hγ_T_eq_0, one_smul] at hd
          convert hd using 1; rfl
        have h_lt_k : ((k - 1 : ℤ) : ℝ) * T < (k : ℝ) * T := by
          have : ((k - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
          exact mul_lt_mul_of_pos_right this hT_pos
        have h_nhds : Ioc (((k - 1 : ℤ) : ℝ) * T) ((k : ℝ) * T) ∈
            𝓝[Iic ((k : ℝ) * T)] ((k : ℝ) * T) :=
          Ioc_mem_nhdsLE h_lt_k
        refine h_base.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
          (le_rfl : (k : ℝ) * T ∈ Iic ((k : ℝ) * T))
        filter_upwards [h_nhds] with u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
        · dsimp [γ_per]
          rw [h_floor_eq ((k : ℝ) * T) k le_rfl (by nlinarith), sub_self, h_sub_eq, hγ_T_eq_0]
        · dsimp [γ_per]
          rw [h_floor_eq u (k - 1) hu.1.le (by push_cast; linarith)]
      have h_union := h_left.union h_right
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at h_union
      rwa [h_mod_zero]
    · have h_base : HasDerivAt (fun u : ℝ ↦ γ (u - (k : ℝ) * T))
          (p.vectorField (γ (t - (k : ℝ) * T))) t := by
        have hg : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 t :=
          (hasDerivAt_id' t).sub_const ((k : ℝ) * T)
        have hd := (hγ_sol (t - (k : ℝ) * T) h_mem.1).2.scomp t hg
        rw [one_smul] at hd
        convert hd using 1; rfl
      have h_nhds : Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ 𝓝 t :=
        Ioo_mem_nhds hgt h_lt
      have h_ev : γ_per =ᶠ[𝓝 t] fun u ↦ γ (u - (k : ℝ) * T) := by
        filter_upwards [h_nhds] with u hu
        dsimp [γ_per]
        rw [h_floor_eq u k hu.1.le hu.2]
      refine h_base.congr_of_eventuallyEq h_ev
  have hγ_per_per : Function.Periodic γ_per T := fun t ↦ by
    dsimp [γ_per]
    have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT_pos.ne']
    rw [hdiv, Int.floor_add_one]
    congr 1; push_cast; ring
  have h_neq : γ_per 0 ≠ γ_per c.t₁ := by
    intro heq
    have h0 : (γ_per 0).1 = s_star := by
      dsimp [γ_per]
      rw [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero, hγ₀_val]
    have h1 : (γ_per c.t₁).1 = p.lam := by
      dsimp [γ_per]
      have ht1_lt : c.t₁ < T := c.ht₁₂.trans (c.ht₂₃.trans c.ht₃₄)
      rw [h_floor_eq c.t₁ 0 (by push_cast; linarith [c.ht₀₁]) (by push_cast; linarith),
        Int.cast_zero, zero_mul, sub_zero]
      exact c.hs₁
    have := congrArg Prod.fst heq
    linarith [h0, h1, hs_star_gt]
  exact ⟨γ_per, T, hT_pos, hγ_per_sol, hγ_per_per, 0, c.t₁, h_neq⟩

/-- **Theorem A (complete statement)**: under `IsSmallParam` (`(**)`), system `(*)` admits a
non-constant periodic positive solution `γ`, and every non-constant periodic positive solution
satisfies all four two-sided estimates of Theorem A for `(s_max, s_min, x_max, x_min)`. -/
theorem theoremA (p : Params) (hp : p.IsSmallParam) :
    (∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), p.IsPeriodicPositiveSol γ T) ∧
    (∀ {γ : ℝ → ℝ × ℝ} {T : ℝ}, p.IsPeriodicPositiveSol γ T →
      ∃ s_max s_min x_max x_min : ℝ,
        (∀ t : ℝ, (γ t).1 ≤ s_max) ∧ (∃ t : ℝ, (γ t).1 = s_max) ∧
        (∀ t : ℝ, s_min ≤ (γ t).1) ∧ (∃ t : ℝ, (γ t).1 = s_min) ∧
        (∀ t : ℝ, (γ t).2 ≤ x_max) ∧ (∃ t : ℝ, (γ t).2 = x_max) ∧
        (∀ t : ℝ, x_min ≤ (γ t).2) ∧ (∃ t : ℝ, (γ t).2 = x_min) ∧
        4 / 5 < s_max ∧ s_max < 1 ∧
        p.xmaxLower (4 / 5) < x_max ∧ x_max < p.xmaxUpper ∧
        p.sminLower p.xmaxUpper < s_min ∧ s_min < p.sminUpper (p.xmaxLower (4 / 5)) ∧
        p.xminLower p.xmaxUpper < x_min ∧ x_min < p.xminUpper p.lam (p.xmaxLower (4 / 5))) :=
  ⟨p.exists_isPeriodicPositiveSol_of_isSmallParam hp,
    fun hper ↦ p.theoremA_of_isPeriodicPositiveSol hp hper⟩


/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate Case 1 witness (`a = 1/20`, `λ = 1/20`, `m = 1/2 ≠ 1`) satisfying
`IsSmallParam`. -/
noncomputable def sampleSmallParamCase1 : Params where
  a := 1 / 20
  lam := 1 / 20
  m := 1 / 2
  ha := by norm_num
  hlam := by norm_num
  hm := by norm_num
  hcond := by norm_num

theorem sampleSmallParamCase1_isSmallParam : sampleSmallParamCase1.IsSmallParam :=
  Or.inl ⟨le_rfl, le_rfl⟩

/-- Non-degenerate Case 2 witness (`a = 1/10`, `λ = 1/100`, `m = 2`) satisfying `IsSmallParam`. -/
noncomputable def sampleSmallParamCase2 : Params where
  a := 1 / 10
  lam := 1 / 100
  m := 2
  ha := by norm_num
  hlam := by norm_num
  hm := by norm_num
  hcond := by norm_num

theorem sampleSmallParamCase2_isSmallParam : sampleSmallParamCase2.IsSmallParam :=
  Or.inr ⟨le_rfl, le_rfl⟩

/-- Biological Rosenzweig–MacArthur parameter witness (`r = 1, K = 100, q = 1, H = 5, p = 2, d = 1`)
giving `a = 1/20, λ = 1/20, m = 1` via `ofRosenzweigMacArthur`. -/
noncomputable def sampleBiologicalParams : Params :=
  ofRosenzweigMacArthur (r := 1) (K := 100) (H := 5) (peff := 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem sampleBiologicalParams_isSmallParam : sampleBiologicalParams.IsSmallParam := by
  refine Or.inl ⟨?_, ?_⟩
  · change (5 : ℝ) / 100 ≤ 1 / 20; norm_num
  · change (1 : ℝ) * 5 / ((2 - 1) * 100) ≤ 1 / 20; norm_num

end Params

end Papers.arxiv_2311_16735

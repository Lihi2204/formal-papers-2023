module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Energy Conservation, CFHS Inequality, and Fisher Dissipation Identity (`arXiv:2303.12522`)

This module formalizes the foundational identities and inequalities for classical regular solutions
of the 1D minimal thermoelasticity system (1) from Sections 1 and 3 of Bies and Cieślak
(`arXiv:2303.12522`):

* `Papers.«arxiv-2303.12522».cfhs_ineq_1d`: Lemma 1.4, 1D CFHS logarithmic
  Hessian inequality.
* `Papers.«arxiv-2303.12522».energy_conservation`: Proposition 1.1,
  conservation of total mechanical and thermal energy `E(t) = E(0)`.
* `Papers.«arxiv-2303.12522».fisher_energy_identity`: Lemma 3.1, exact time
  derivative identity for the Fisher-information energy functional `F(t)`.

## Source correspondence

* `main.tex`:
  * Proposition 1.1: `energy_conservation`.
  * Lemma 1.4: `cfhs_ineq_1d`.
  * Lemma 3.1: `fisher_energy_identity`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Private Calculus and Parametric Integral Helpers -/

section Helpers

private lemma nhds_mem_Icc_of_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) : Icc a b ∈ 𝓝 x :=
  Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self

private lemma continuousOn_parametric_intervalIntegral_of_continuousOn {a b T : ℝ} (hab : a ≤ b)
    {F : ℝ × ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ x in a..b, F (t, x)) (Icc 0 T) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [continuousOn_const]
  · rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have hcomp : IsCompact (Icc 0 T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp.uniformContinuousOn_of_continuous hF_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    have hba : 0 < b - a := sub_pos.mpr hlt
    obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / (2 * (b - a))) (by positivity)
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hF_t : ContinuousOn (fun x ↦ F (t, x)) (Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩
    have hF_t₀ : ContinuousOn (fun x ↦ F (t₀, x)) (Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hF_t.intervalIntegrable_of_Icc hab)
      (hF_t₀.intervalIntegrable_of_Icc hab)]
    have hbound : ∀ x ∈ Icc a b, ‖F (t, x) - F (t₀, x)‖ ≤ ε / (2 * (b - a)) := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ_unif (t, x) ⟨ht, hx⟩ (t₀, x) ⟨ht₀, hx⟩ ?_).le
      simpa [Prod.dist_eq] using hdist
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun x hx ↦ hbound x (by rw [uIoc_of_le hab] at hx; exact Ioc_subset_Icc_self hx))
    rw [Real.norm_eq_abs] at hle
    have hmul : (ε / (2 * (b - a))) * |b - a| = ε / 2 := by
      rw [abs_of_pos hba]
      field_simp
    linarith [hle]

private lemma hasDerivWithinAt_integral_param_Icc {a b T : ℝ} (hab : a ≤ b)
    {F F' : ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 T ×ˢ Icc a b))
    (hF'_cont : ContinuousOn F' (Icc 0 T ×ˢ Icc a b))
    (hder : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun r ↦ F (r, x)) (F' (s, x)) (Icc 0 T) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ x in a..b, F (t, x)) (∫ x in a..b, F' (t₀, x)) (Icc 0 T) t₀ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [hasDerivWithinAt_const]
  · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcomp : IsCompact (Icc 0 T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp.uniformContinuousOn_of_continuous hF'_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    have hba : 0 < b - a := sub_pos.mpr hlt
    obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / (2 * (b - a))) (by positivity)
    refine ⟨δ, hδ, fun t ⟨ht_icc, hne⟩ hdist ↦ ?_⟩
    have hF_t : ContinuousOn (fun x ↦ F (t, x)) (Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht_icc, hx⟩
    have hF_t₀ : ContinuousOn (fun x ↦ F (t₀, x)) (Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩
    have hF'_t₀ : ContinuousOn (fun x ↦ F' (t₀, x)) (Icc a b) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩
    have hslope_eq : slope (fun s ↦ ∫ x in a..b, F (s, x)) t₀ t - ∫ x in a..b, F' (t₀, x) =
        ∫ x in a..b, ((t - t₀)⁻¹ * (F (t, x) - F (t₀, x)) - F' (t₀, x)) := by
      have hi2 : IntervalIntegrable (fun x ↦ (t - t₀)⁻¹ * (F (t, x) - F (t₀, x))) volume a b :=
        (continuousOn_const.mul (hF_t.sub hF_t₀)).intervalIntegrable_of_Icc hab
      rw [slope_def_module, smul_eq_mul,
        ← intervalIntegral.integral_sub (hF_t.intervalIntegrable_of_Icc hab)
          (hF_t₀.intervalIntegrable_of_Icc hab),
        ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_sub hi2 (hF'_t₀.intervalIntegrable_of_Icc hab)).symm
    rw [Real.dist_eq, hslope_eq]
    have hpt : ∀ x ∈ Icc a b,
        ‖(t - t₀)⁻¹ * (F (t, x) - F (t₀, x)) - F' (t₀, x)‖ ≤ ε / (2 * (b - a)) := by
      intro x hx
      have hmvt : ∃ c ∈ Ioo (min t₀ t) (max t₀ t),
          F' (c, x) = (F (t, x) - F (t₀, x)) / (t - t₀) := by
        rcases lt_or_gt_of_ne hne with ht_lt | ht_gt
        · rw [min_eq_right ht_lt.le, max_eq_left ht_lt.le]
          have hsub : Icc t t₀ ⊆ Icc 0 T := Icc_subset_Icc ht_icc.1 ht₀.2
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ F (r, x))
            (fun s ↦ F' (s, x)) ht_lt
            ((hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun r hr ↦ ⟨hsub hr, hx⟩))
            (fun s hs ↦ (hder s (hsub (Ioo_subset_Icc_self hs)) x hx).hasDerivAt
              (nhds_mem_Icc_of_Ioo ⟨lt_of_le_of_lt ht_icc.1 hs.1, lt_of_lt_of_le hs.2 ht₀.2⟩))
          refine ⟨c, hc, ?_⟩
          rw [hslope]
          have hne' : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_lt.ne
          have hne'' : t₀ - t ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
          field_simp
          ring
        · rw [min_eq_left ht_gt.le, max_eq_right ht_gt.le]
          have hsub : Icc t₀ t ⊆ Icc 0 T := Icc_subset_Icc ht₀.1 ht_icc.2
          exact exists_hasDerivAt_eq_slope (fun r ↦ F (r, x)) (fun s ↦ F' (s, x)) ht_gt
            ((hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun r hr ↦ ⟨hsub hr, hx⟩))
            (fun s hs ↦ (hder s (hsub (Ioo_subset_Icc_self hs)) x hx).hasDerivAt
              (nhds_mem_Icc_of_Ioo ⟨lt_of_le_of_lt ht₀.1 hs.1, lt_of_lt_of_le hs.2 ht_icc.2⟩))
      obtain ⟨c, hc, hc_eq⟩ := hmvt
      have hc_icc : c ∈ Icc 0 T := by
        have h1 : min t₀ t ≤ c := hc.1.le
        have h2 : c ≤ max t₀ t := hc.2.le
        exact ⟨le_trans (le_min ht₀.1 ht_icc.1) h1, le_trans h2 (max_le ht₀.2 ht_icc.2)⟩
      have hc_dist : dist c t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        rcases lt_or_gt_of_ne hne with ht_lt | ht_gt
        · rw [min_eq_right ht_lt.le, max_eq_left ht_lt.le] at hc
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at hdist
          exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
        · rw [min_eq_left ht_gt.le, max_eq_right ht_gt.le] at hc
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)] at hdist
          exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have heq_mul : (t - t₀)⁻¹ * (F (t, x) - F (t₀, x)) = F' (c, x) := by
        rw [hc_eq, inv_mul_eq_div]
      rw [heq_mul, Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ_unif (c, x) ⟨hc_icc, hx⟩ (t₀, x) ⟨ht₀, hx⟩ ?_).le
      simpa [Prod.dist_eq] using hc_dist
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun x hx ↦ hpt x (by
        rw [uIoc_of_le hab] at hx
        exact Ioc_subset_Icc_self hx))
    rw [Real.norm_eq_abs] at hle
    have hmul : (ε / (2 * (b - a))) * |b - a| = ε / 2 := by
      rw [abs_of_pos hba]
      field_simp
    linarith [hle]

private lemma hasDerivWithinAt_time_section {a b T : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ g (s, x))
      (fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) (t, x) (1, 0)) (Icc 0 T) t := by
  have hdiff := (hg.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) x)
  have hcomp : HasFDerivWithinAt (fun s : ℝ ↦ g (s, x))
      ((fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) (t, x)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ))))
      (Icc 0 T) t :=
    hdiff.comp t hline.hasFDerivWithinAt (fun s hs ↦ show (s, x) ∈ Icc 0 T ×ˢ Icc a b from ⟨hs, hx⟩)
  simpa using hcomp.hasDerivWithinAt

private lemma hasDerivWithinAt_space_section {a b T : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ g (t, y))
      (fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) (t, x) (0, 1)) (Icc a b) x := by
  have hdiff := (hg.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) (Icc a b) x :=
    (hasDerivWithinAt_const x (Icc a b) t).prodMk (hasDerivWithinAt_id x (Icc a b))
  have hcomp : HasFDerivWithinAt (fun y : ℝ ↦ g (t, y))
      ((fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) (t, x)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((0 : ℝ), (1 : ℝ))))
      (Icc a b) x :=
    hdiff.comp x hline.hasFDerivWithinAt (fun y hy ↦ show (t, y) ∈ Icc 0 T ×ˢ Icc a b from ⟨ht, hy⟩)
  simpa using hcomp.hasDerivWithinAt

private lemma derivWithin_time_section {a b T : ℝ} (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun s ↦ g (s, x)) (Icc 0 T) t =
      fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) (t, x) (1, 0) :=
  (hasDerivWithinAt_time_section hg ht hx).derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma derivWithin_space_section {a b T : ℝ} (hab : a < b)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun y ↦ g (t, y)) (Icc a b) x =
      fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) (t, x) (0, 1) :=
  (hasDerivWithinAt_space_section hg ht hx).derivWithin (uniqueDiffOn_Icc hab x hx)

private lemma hasDerivWithinAt_time_section_dw {a b T : ℝ} (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ g (s, x))
      (derivWithin (fun s ↦ g (s, x)) (Icc 0 T) t) (Icc 0 T) t := by
  rw [derivWithin_time_section hT hg ht hx]
  exact hasDerivWithinAt_time_section hg ht hx

private lemma hasDerivWithinAt_space_section_dw {a b T : ℝ} (hab : a < b)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ g (t, y))
      (derivWithin (fun y ↦ g (t, y)) (Icc a b) x) (Icc a b) x := by
  rw [derivWithin_space_section hab hg ht hx]
  exact hasDerivWithinAt_space_section hg ht hx

private lemma contDiffOn_time_deriv {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} {n : ℕ} (hg : ContDiffOn ℝ (n + 1) g (Icc 0 T ×ˢ Icc a b)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ g (s, p.2)) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ Icc a b) := by
  have hS : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc a b) :=
    (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hab)
  have hfd : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) p (1, 0))
      (Icc 0 T ×ˢ Icc a b) :=
    (hg.fderivWithin hS (by norm_cast)).clm_apply contDiffOn_const
  refine hfd.congr fun p hp ↦ ?_
  exact derivWithin_time_section hT (hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)) hp.1 hp.2

private lemma contDiffOn_space_deriv {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} {n : ℕ} (hg : ContDiffOn ℝ (n + 1) g (Icc 0 T ×ˢ Icc a b)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ g (p.1, y)) (Icc a b) p.2)
      (Icc 0 T ×ˢ Icc a b) := by
  have hS : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc a b) :=
    (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hab)
  have hfd : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderivWithin ℝ g (Icc 0 T ×ˢ Icc a b) p (0, 1))
      (Icc 0 T ×ˢ Icc a b) :=
    (hg.fderivWithin hS (by norm_cast)).clm_apply contDiffOn_const
  refine hfd.congr fun p hp ↦ ?_
  exact derivWithin_space_section hab
    (hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)) hp.1 hp.2

private lemma derivWithin_time_space_comm_prod {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun s ↦ derivWithin (fun y ↦ g (s, y)) (Icc a b) x) (Icc 0 T) t =
      derivWithin (fun y ↦ derivWithin (fun s ↦ g (s, y)) (Icc 0 T) t) (Icc a b) x := by
  let S := Icc 0 T ×ˢ Icc a b
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hab)
  have h1 : EqOn (fun s ↦ derivWithin (fun y ↦ g (s, y)) (Icc a b) x)
      (fun s ↦ fderivWithin ℝ g S (s, x) (0, 1)) (Icc 0 T) := fun s hs ↦
    derivWithin_space_section hab (hg.of_le (by norm_num)) hs hx
  have h2 : EqOn (fun y ↦ derivWithin (fun s ↦ g (s, y)) (Icc 0 T) t)
      (fun y ↦ fderivWithin ℝ g S (t, y) (1, 0)) (Icc a b) := fun y hy ↦
    derivWithin_time_section hT (hg.of_le (by norm_num)) ht hy
  rw [derivWithin_congr h1 (h1 ht), derivWithin_congr h2 (h2 hx)]
  have hfd_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ g S) S := hg.fderivWithin hS (by norm_num)
  have hd1 : HasDerivWithinAt (fun s ↦ fderivWithin ℝ g S (s, x) (0, 1))
      (fderivWithin ℝ (fderivWithin ℝ g S) S (t, x) (1, 0) (0, 1)) (Icc 0 T) t := by
    have hdiff := (hfd_c1.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) (Icc 0 T) t :=
      (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) x)
    have hcomp : HasFDerivWithinAt (fun s : ℝ ↦ fderivWithin ℝ g S (s, x))
        ((fderivWithin ℝ (fderivWithin ℝ g S) S (t, x)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ))))
        (Icc 0 T) t :=
      hdiff.comp t hline.hasFDerivWithinAt (fun s hs ↦ show (s, x) ∈ S from ⟨hs, hx⟩)
    exact (hcomp.hasDerivWithinAt.clm_apply
      (hasDerivWithinAt_const t (Icc 0 T) ((0, 1) : ℝ × ℝ))).congr_deriv (by simp)
  have hd2 : HasDerivWithinAt (fun y ↦ fderivWithin ℝ g S (t, y) (1, 0))
      (fderivWithin ℝ (fderivWithin ℝ g S) S (t, x) (0, 1) (1, 0)) (Icc a b) x := by
    have hdiff := (hfd_c1.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) (Icc a b) x :=
      (hasDerivWithinAt_const x (Icc a b) t).prodMk (hasDerivWithinAt_id x (Icc a b))
    have hcomp : HasFDerivWithinAt (fun y : ℝ ↦ fderivWithin ℝ g S (t, y))
        ((fderivWithin ℝ (fderivWithin ℝ g S) S (t, x)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((0 : ℝ), (1 : ℝ))))
        (Icc a b) x :=
      hdiff.comp x hline.hasFDerivWithinAt (fun y hy ↦ show (t, y) ∈ S from ⟨ht, hy⟩)
    exact (hcomp.hasDerivWithinAt.clm_apply
      (hasDerivWithinAt_const x (Icc a b) ((1, 0) : ℝ × ℝ))).congr_deriv (by simp)
  rw [hd1.derivWithin (uniqueDiffOn_Icc hT t ht), hd2.derivWithin (uniqueDiffOn_Icc hab x hx)]
  have hcl : (t, x) ∈ closure (interior S) := by
    have hint : interior S = Ioo 0 T ×ˢ Ioo a b := by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
    rw [hint, closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hab.ne]
    exact ⟨ht, hx⟩
  exact ((hg (t, x) ⟨ht, hx⟩).isSymmSndFDerivWithinAt (by norm_num) hS hcl ⟨ht, hx⟩).eq
    (1, 0) (0, 1)

private lemma eq_zero_on_Icc_of_eq_zero_on_Ioo {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_ioo : ∀ t ∈ Ioo 0 T, f t = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = 0 := by
  have hcl : closure (Ioo 0 T) ⊆ {x | x ∈ Icc 0 T ∧ f x = 0} := by
    have hcl_set : IsClosed {x | x ∈ Icc 0 T ∧ f x = 0} :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    exact hcl_set.closure_subset_iff.mpr fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hf_ioo s hs⟩
  rw [closure_Ioo hT.ne] at hcl
  exact (hcl ht).2

private lemma is_const_Icc_of_derivWithin_zero_Ioo {f : ℝ → ℝ} {T : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_der : ∀ t ∈ Ioo 0 T, HasDerivWithinAt f 0 (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht0
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ (hf_der x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩).hasDerivAt
        (nhds_mem_Icc_of_Ioo ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩))
    rw [eq_comm, div_eq_iff (sub_ne_zero.mpr ht0.ne'), zero_mul, sub_eq_zero] at hslope
    exact hslope

private lemma derivWithin_time_zero_on_Icc_of_vanish {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hvanish : ∀ t ∈ Icc 0 T, g (t, x₀) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun s ↦ g (s, x₀)) (Icc 0 T) t = 0 := by
  have hc : ContinuousOn (fun s ↦ derivWithin (fun r ↦ g (r, x₀)) (Icc 0 T) s) (Icc 0 T) :=
    (contDiffOn_time_deriv hab hT (n := 0) hg).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hx₀⟩
  refine eq_zero_on_Icc_of_eq_zero_on_Ioo hT hc (fun s hs ↦ ?_) ht
  have hev : (fun r ↦ g (r, x₀)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hvanish r (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo hs), hev.deriv_eq]
  simp

private lemma ibp_zero_boundary_on {a b : ℝ} (hab : a ≤ b) {f g f' g' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hf'_cont : ContinuousOn f' (Icc a b)) (hg'_cont : ContinuousOn g' (Icc a b))
    (hbc : f b * g b = f a * g a) :
    (∫ x in a..b, f x * g' x) = -∫ x in a..b, f' x * g x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (uIcc_of_le hab ▸ hf_cont) (uIcc_of_le hab ▸ hg_cont)
      (fun x hx ↦ by
        rw [min_eq_left hab, max_eq_right hab] at hx
        exact (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (nhds_mem_Icc_of_Ioo hx))
      (fun x hx ↦ by
        rw [min_eq_left hab, max_eq_right hab] at hx
        exact (hg x (Ioo_subset_Icc_self hx)).hasDerivAt (nhds_mem_Icc_of_Ioo hx))
      (hf'_cont.intervalIntegrable_of_Icc hab) (hg'_cont.intervalIntegrable_of_Icc hab)
    linarith

private lemma hasDerivWithinAt_integral_sq_prod {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 T ×ˢ Icc a b))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ x in a..b, g (r, x) ^ 2)
      (∫ x in a..b, 2 * g (s, x) * derivWithin (fun τ ↦ g (τ, x)) (Icc 0 T) s) (Icc 0 T) s := by
  have hgt : ContDiffOn ℝ 0 (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ g (τ, p.2)) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ Icc a b) :=
    contDiffOn_time_deriv hab hT (n := 0) hg
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p ^ 2) (Icc 0 T ×ˢ Icc a b) :=
    hg.continuousOn.pow 2
  have hf'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      2 * g p * derivWithin (fun τ ↦ g (τ, p.2)) (Icc 0 T) p.1) (Icc 0 T ×ˢ Icc a b) :=
    (hg.continuousOn.const_mul 2).mul hgt.continuousOn
  refine hasDerivWithinAt_integral_param_Icc hab.le hf_cont hf'_cont (fun r hr x hx ↦ ?_) hs
  have hd : HasDerivWithinAt (fun τ ↦ g (τ, x))
      (derivWithin (fun τ ↦ g (τ, x)) (Icc 0 T) r) (Icc 0 T) r :=
    hasDerivWithinAt_time_section_dw hT hg hr hx
  convert hd.pow 2 using 1
  ring

end Helpers

/-! ### Section 1: CFHS Inequality (Lemma 1.4) and Energy Conservation (Proposition 1.1) -/

/-- **Lemma 1.4:** One-dimensional Cieślak--Fuest--Hajduk--Sierżęga
logarithmic Hessian inequality for positive `C²([a, b])` functions satisfying homogeneous
Neumann boundary conditions `ψ'(a) = ψ'(b) = 0`. -/
theorem cfhs_ineq_1d {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    (∫ x in a..b, iteratedDeriv 2 (fun y ↦ Real.sqrt (ψ y)) x ^ 2) ≤
      (13 / 8 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun y ↦ Real.log (ψ y)) x ^ 2 :=
  MeasureTheory.logHessian_cfhs_ineq_Icc hab hψ hpos ha hb

/-- **Proposition 1.1:** Conservation of total energy along regular
solutions of the 1D minimal thermoelasticity system (1). -/
theorem energy_conservation {a b T μ : ℝ} (hab : a < b) (hT : 0 < T) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) t)
        (fun x ↦ derivWithin (fun y ↦ u t y) (Icc a b) x) (fun x ↦ θ t x) =
      totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
        (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let Θ : ℝ × ℝ → ℝ := Function.uncurry θ
  have hu3 : ContDiffOn ℝ 3 U S := hsol.1
  have hθ2 : ContDiffOn ℝ 2 Θ S := hsol.2.1
  have hmom := hsol.2.2.2.1
  have hent := hsol.2.2.2.2.1
  have hbc_u := hsol.2.2.2.2.2.1
  have hbc_θ := hsol.2.2.2.2.2.2
  let ut : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ U (s, p.2)) (Icc 0 T) p.1
  let ux : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ U (p.1, y)) (Icc a b) p.2
  let utt : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ ut (s, p.2)) (Icc 0 T) p.1
  let utx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ ut (p.1, y)) (Icc a b) p.2
  let uxx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ ux (p.1, y)) (Icc a b) p.2
  let θt : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ Θ (s, p.2)) (Icc 0 T) p.1
  let θx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ Θ (p.1, y)) (Icc a b) p.2
  let θxx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ θx (p.1, y)) (Icc a b) p.2
  have hut_c2 : ContDiffOn ℝ 2 ut S := contDiffOn_time_deriv hab hT (n := 2) hu3
  have hux_c2 : ContDiffOn ℝ 2 ux S := contDiffOn_space_deriv hab hT (n := 2) hu3
  have hutt_c1 : ContDiffOn ℝ 1 utt S := contDiffOn_time_deriv hab hT (n := 1) hut_c2
  have hutx_c1 : ContDiffOn ℝ 1 utx S := contDiffOn_space_deriv hab hT (n := 1) hut_c2
  have huxx_c1 : ContDiffOn ℝ 1 uxx S := contDiffOn_space_deriv hab hT (n := 1) hux_c2
  have hθt_c1 : ContDiffOn ℝ 1 θt S := contDiffOn_time_deriv hab hT (n := 1) hθ2
  have hθx_c1 : ContDiffOn ℝ 1 θx S := contDiffOn_space_deriv hab hT (n := 1) hθ2
  have hθxx_c0 : ContDiffOn ℝ 0 θxx S := contDiffOn_space_deriv hab hT (n := 0) hθx_c1
  have hE_cont : ContinuousOn (fun s ↦
      totalEnergy1D a b (fun x ↦ ut (s, x)) (fun x ↦ ux (s, x)) (fun x ↦ Θ (s, x))) (Icc 0 T) := by
    simp_rw [totalEnergy1D_def]
    refine ((continuousOn_const.mul
        (continuousOn_parametric_intervalIntegral_of_continuousOn hab.le
          (hut_c2.continuousOn.pow 2))).add
      (continuousOn_const.mul
        (continuousOn_parametric_intervalIntegral_of_continuousOn hab.le
          (hux_c2.continuousOn.pow 2)))).add
      (continuousOn_parametric_intervalIntegral_of_continuousOn hab.le hθ2.continuousOn)
  refine is_const_Icc_of_derivWithin_zero_Ioo hE_cont (fun s hs_ioo ↦ ?_) ht
  have hs : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_ioo
  have h_ut_sq := hasDerivWithinAt_integral_sq_prod hab hT (hut_c2.of_le (by norm_num)) hs
  have h_ux_sq := hasDerivWithinAt_integral_sq_prod hab hT (hux_c2.of_le (by norm_num)) hs
  have h_θ : HasDerivWithinAt (fun r ↦ ∫ x in a..b, Θ (r, x)) (∫ x in a..b, θt (s, x))
      (Icc 0 T) s :=
    hasDerivWithinAt_integral_param_Icc hab.le hθ2.continuousOn hθt_c1.continuousOn
      (fun r hr x hx ↦ by
        dsimp only [θt]
        exact hasDerivWithinAt_time_section_dw hT (hθ2.of_le (by norm_num)) hr hx) hs
  have hut_a : ut (s, a) = 0 :=
    derivWithin_time_zero_on_Icc_of_vanish hab hT (hu3.of_le (by norm_num))
      (left_mem_Icc.mpr hab.le) (fun r hr ↦ (hbc_u r hr).1) hs
  have hut_b : ut (s, b) = 0 :=
    derivWithin_time_zero_on_Icc_of_vanish hab hT (hu3.of_le (by norm_num))
      (right_mem_Icc.mpr hab.le) (fun r hr ↦ (hbc_u r hr).2) hs
  have h_ux_ibp : (∫ x in a..b, ux (s, x) * utx (s, x)) = -∫ x in a..b, uxx (s, x) * ut (s, x) :=
    ibp_zero_boundary_on hab.le
      (hux_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (hut_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (fun x hx ↦ by
        dsimp only [uxx]
        exact hasDerivWithinAt_space_section_dw hab (hux_c2.of_le (by norm_num)) hs hx)
      (fun x hx ↦ by
        dsimp only [utx]
        exact hasDerivWithinAt_space_section_dw hab (hut_c2.of_le (by norm_num)) hs hx)
      (huxx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (hutx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (by simp [hut_a, hut_b])
  have h_θ_ibp : (∫ x in a..b, Θ (s, x) * utx (s, x)) = -∫ x in a..b, θx (s, x) * ut (s, x) :=
    ibp_zero_boundary_on hab.le
      (hθ2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (hut_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (fun x hx ↦ by
        dsimp only [θx]
        exact hasDerivWithinAt_space_section_dw hab (hθ2.of_le (by norm_num)) hs hx)
      (fun x hx ↦ by
        dsimp only [utx]
        exact hasDerivWithinAt_space_section_dw hab (hut_c2.of_le (by norm_num)) hs hx)
      (hθx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (hutx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (by simp [hut_a, hut_b])
  have h_θxx_zero : (∫ x in a..b, θxx (s, x)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (f := fun y ↦ θx (s, y)) (f' := fun y ↦ θxx (s, y))
      (hθx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩)
      (fun x hx ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        dsimp only [θxx]
        exact (hasDerivWithinAt_space_section_dw hab hθx_c1 hs hx_icc).hasDerivAt
          (nhds_mem_Icc_of_Ioo hx))
      ((hθxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩).intervalIntegrable_of_Icc hab.le)
    rw [hftc]
    change derivWithin (fun y ↦ θ s y) (Icc a b) b - derivWithin (fun y ↦ θ s y) (Icc a b) a = 0
    rw [(hbc_θ s hs).1, (hbc_θ s hs).2, sub_self]
  have h_half_comb : (1 / 2 : ℝ) * (∫ x in a..b, 2 * ut (s, x) * utt (s, x)) +
      (1 / 2 : ℝ) *
        (∫ x in a..b, 2 * ux (s, x) * derivWithin (fun τ ↦ ux (τ, x)) (Icc 0 T) s) =
      μ * ∫ x in a..b, θx (s, x) * ut (s, x) := by
    have h1 : (1 / 2 : ℝ) * (∫ x in a..b, 2 * ut (s, x) * utt (s, x)) =
        ∫ x in a..b, ut (s, x) * utt (s, x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have h2 : (1 / 2 : ℝ) *
          (∫ x in a..b, 2 * ux (s, x) * derivWithin (fun τ ↦ ux (τ, x)) (Icc 0 T) s) =
        ∫ x in a..b, ux (s, x) * utx (s, x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      dsimp only [ux, utx, ut]
      rw [derivWithin_time_space_comm_prod hab hT (hu3.of_le (by norm_num)) hs hx]; ring
    rw [h1, h2, h_ux_ibp, ← intervalIntegral.integral_const_mul]
    have hsub : (∫ x in a..b, ut (s, x) * utt (s, x)) +
        -∫ x in a..b, uxx (s, x) * ut (s, x) =
        ∫ x in a..b, (ut (s, x) * utt (s, x) - uxx (s, x) * ut (s, x)) := by
      rw [← sub_eq_add_neg]
      exact (intervalIntegral.integral_sub
        (((hut_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hs, hx⟩).mul
          (hutt_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hs, hx⟩)).intervalIntegrable_of_Icc hab.le)
        (((huxx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hs, hx⟩).mul
          (hut_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hs, hx⟩)).intervalIntegrable_of_Icc hab.le)).symm
    rw [hsub]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    have hm := hmom s hs x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_succ, iteratedDerivWithin_one] at hm
    change utt (s, x) - uxx (s, x) = μ * θx (s, x) at hm
    calc ut (s, x) * utt (s, x) - uxx (s, x) * ut (s, x)
        = (utt (s, x) - uxx (s, x)) * ut (s, x) := by ring
      _ = (μ * θx (s, x)) * ut (s, x) := by rw [hm]
      _ = μ * (θx (s, x) * ut (s, x)) := by ring
  have h_θ_comb : (∫ x in a..b, θt (s, x)) = -μ * ∫ x in a..b, θx (s, x) * ut (s, x) := by
    have heq : EqOn (fun x ↦ θt (s, x)) (fun x ↦ θxx (s, x) + μ * (Θ (s, x) * utx (s, x)))
        (Icc a b) := by
      intro x hx
      have he := hent s hs x hx
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at he
      change θt (s, x) - θxx (s, x) = μ * Θ (s, x) * utx (s, x) at he
      linarith
    have h_add := intervalIntegral.integral_add (μ := volume)
      (f := fun x ↦ θxx (s, x)) (g := fun x ↦ μ * (Θ (s, x) * utx (s, x)))
      ((hθxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩).intervalIntegrable_of_Icc hab.le)
      ((continuousOn_const.mul
        ((hθ2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨hs, hx⟩).mul
        (hutx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨hs, hx⟩))).intervalIntegrable_of_Icc hab.le)
    rw [intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ heq), h_add,
      h_θxx_zero, zero_add, intervalIntegral.integral_const_mul, h_θ_ibp]
    ring
  have htot := ((h_ut_sq.const_mul (1 / 2 : ℝ)).add (h_ux_sq.const_mul (1 / 2 : ℝ))).add h_θ
  exact htot.congr_deriv (by rw [h_half_comb, h_θ_comb]; ring)

/-! ### Section 3: Fisher-Information Dissipation Identity (Lemma 3.1) -/

/-- **Lemma 3.1:** Exact time-derivative identity for the Fisher-information
energy functional `F(t) = ∫_a^b (θ_x^2 / θ + u_{tx}^2 + u_{xx}^2) dx` along regular solutions
of the 1D minimal thermoelasticity system (1). -/
theorem fisher_energy_identity {a b T μ : ℝ} (hab : a < b) (hT : 0 < T) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ fisherEnergy1D a b (fun x ↦ θ s x)
      (fun x ↦ derivWithin (fun y ↦ derivWithin (fun r ↦ u r y) (Icc 0 T) s) (Icc a b) x)
      (fun x ↦ iteratedDerivWithin 2 (fun y ↦ u s y) (Icc a b) x))
      (2 * (-(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
        (μ / 2 : ℝ) * ∫ x in a..b,
          (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x))
      (Icc 0 T) t := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let Θ : ℝ × ℝ → ℝ := Function.uncurry θ
  have hu3 : ContDiffOn ℝ 3 U S := hsol.1
  have hθ2 : ContDiffOn ℝ 2 Θ S := hsol.2.1
  have hpos := hsol.2.2.1
  have hmom := hsol.2.2.2.1
  have hent := hsol.2.2.2.2.1
  have hbc_u := hsol.2.2.2.2.2.1
  have hbc_θ := hsol.2.2.2.2.2.2
  let ut : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ U (s, p.2)) (Icc 0 T) p.1
  let ux : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ U (p.1, y)) (Icc a b) p.2
  let utt : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ ut (s, p.2)) (Icc 0 T) p.1
  let utx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ ut (p.1, y)) (Icc a b) p.2
  let uxx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ ux (p.1, y)) (Icc a b) p.2
  let utxx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ utx (p.1, y)) (Icc a b) p.2
  let θt : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ Θ (s, p.2)) (Icc 0 T) p.1
  let θx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ Θ (p.1, y)) (Icc a b) p.2
  let θxx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ θx (p.1, y)) (Icc a b) p.2
  let θxt : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ θx (s, p.2)) (Icc 0 T) p.1
  let θtx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun y ↦ θt (p.1, y)) (Icc a b) p.2
  have hut_c2 : ContDiffOn ℝ 2 ut S := contDiffOn_time_deriv hab hT (n := 2) hu3
  have hux_c2 : ContDiffOn ℝ 2 ux S := contDiffOn_space_deriv hab hT (n := 2) hu3
  have hutt_c1 : ContDiffOn ℝ 1 utt S := contDiffOn_time_deriv hab hT (n := 1) hut_c2
  have hutx_c1 : ContDiffOn ℝ 1 utx S := contDiffOn_space_deriv hab hT (n := 1) hut_c2
  have huxx_c1 : ContDiffOn ℝ 1 uxx S := contDiffOn_space_deriv hab hT (n := 1) hux_c2
  have hutxx_c0 : ContDiffOn ℝ 0 utxx S := contDiffOn_space_deriv hab hT (n := 0) hutx_c1
  have hθt_c1 : ContDiffOn ℝ 1 θt S := contDiffOn_time_deriv hab hT (n := 1) hθ2
  have hθx_c1 : ContDiffOn ℝ 1 θx S := contDiffOn_space_deriv hab hT (n := 1) hθ2
  have hθxx_c0 : ContDiffOn ℝ 0 θxx S := contDiffOn_space_deriv hab hT (n := 0) hθx_c1
  have hθxt_c0 : ContDiffOn ℝ 0 θxt S := contDiffOn_time_deriv hab hT (n := 0) hθx_c1
  have hθtx_c0 : ContDiffOn ℝ 0 θtx S := contDiffOn_space_deriv hab hT (n := 0) hθt_c1
  let G : ℝ × ℝ → ℝ := fun p ↦ θx p ^ 2 / Θ p
  let G' : ℝ × ℝ → ℝ := fun p ↦
    (2 * θx p * θxt p * Θ p - θx p ^ 2 * θt p) / Θ p ^ 2
  have hG_cont : ContinuousOn G S :=
    (hθx_c1.continuousOn.pow 2).div hθ2.continuousOn (fun p hp ↦ (hpos p.1 hp.1 p.2 hp.2).ne')
  have hG'_cont : ContinuousOn G' S := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
        2 * θx p * θxt p * Θ p - θx p ^ 2 * θt p) S :=
      (((hθx_c1.continuousOn.const_mul 2).mul hθxt_c0.continuousOn).mul hθ2.continuousOn).sub
        ((hθx_c1.continuousOn.pow 2).mul hθt_c1.continuousOn)
    exact hnum.div (hθ2.continuousOn.pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hpos p.1 hp.1 p.2 hp.2).ne')
  have hI1 : HasDerivWithinAt (fun s ↦ ∫ x in a..b, θx (s, x) ^ 2 / Θ (s, x))
      (∫ x in a..b, G' (t, x)) (Icc 0 T) t := by
    refine hasDerivWithinAt_integral_param_Icc hab.le hG_cont hG'_cont (fun s hs x hx ↦ ?_) ht
    have hΘ_pos : 0 < Θ (s, x) := hpos s hs x hx
    have hd1 : HasDerivWithinAt (fun r ↦ θx (r, x) ^ 2) (2 * θx (s, x) * θxt (s, x))
        (Icc 0 T) s := by
      have h0 : HasDerivWithinAt (fun r ↦ θx (r, x)) (θxt (s, x)) (Icc 0 T) s := by
        dsimp only [θxt]
        exact hasDerivWithinAt_time_section_dw hT hθx_c1 hs hx
      convert h0.pow 2 using 1; ring
    have hd2 : HasDerivWithinAt (fun r ↦ Θ (r, x)) (θt (s, x)) (Icc 0 T) s := by
      dsimp only [θt]
      exact hasDerivWithinAt_time_section_dw hT (hθ2.of_le (by norm_num)) hs hx
    convert hd1.div hd2 hΘ_pos.ne' using 1
  have hI2 := hasDerivWithinAt_integral_sq_prod hab hT hutx_c1 ht
  have hI3 := hasDerivWithinAt_integral_sq_prod hab hT huxx_c1 ht
  have hθ_pos_t : ∀ x ∈ Icc a b, 0 < Θ (t, x) := fun x hx ↦ hpos t ht x hx
  have hΘ_t_cont : ContinuousOn (fun y ↦ Θ (t, y)) (Icc a b) :=
    hθ2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩
  have hθx_t_cont : ContinuousOn (fun y ↦ θx (t, y)) (Icc a b) :=
    hθx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩
  have hθxx_t_cont : ContinuousOn (fun y ↦ θxx (t, y)) (Icc a b) :=
    hθxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩
  have hθt_t_cont : ContinuousOn (fun y ↦ θt (t, y)) (Icc a b) :=
    hθt_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩
  have hθtx_t_cont : ContinuousOn (fun y ↦ θtx (t, y)) (Icc a b) :=
    hθtx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩
  have hutx_t_cont : ContinuousOn (fun y ↦ utx (t, y)) (Icc a b) :=
    hutx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hx⟩
  have hI1_ibp : (∫ x in a..b, (2 * θx (t, x) / Θ (t, x)) * θtx (t, x)) =
      -∫ x in a..b,
        ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x) := by
    refine ibp_zero_boundary_on hab.le
      ((continuousOn_const.mul hθx_t_cont).div hΘ_t_cont (fun x hx ↦ (hθ_pos_t x hx).ne'))
      hθt_t_cont
      (fun x hx ↦ ?_)
      (fun x hx ↦ by
        dsimp only [θtx]
        exact hasDerivWithinAt_space_section_dw hab hθt_c1 ht hx)
      ((((hθxx_t_cont.const_mul 2).mul hΘ_t_cont).sub
        ((hθx_t_cont.pow 2).const_mul 2)).div
        (hΘ_t_cont.pow 2) (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne'))
      hθtx_t_cont
      (by
        change 2 * derivWithin (fun y ↦ θ t y) (Icc a b) b / Θ (t, b) * θt (t, b) =
          2 * derivWithin (fun y ↦ θ t y) (Icc a b) a / Θ (t, a) * θt (t, a)
        simp [(hbc_θ t ht).1, (hbc_θ t ht).2])
    have hd1 : HasDerivWithinAt (fun y ↦ 2 * θx (t, y)) (2 * θxx (t, x)) (Icc a b) x := by
      dsimp only [θxx]
      exact (hasDerivWithinAt_space_section_dw hab hθx_c1 ht hx).const_mul 2
    have hd2 : HasDerivWithinAt (fun y ↦ Θ (t, y)) (θx (t, x)) (Icc a b) x := by
      dsimp only [θx]
      exact hasDerivWithinAt_space_section_dw hab (hθ2.of_le (by norm_num)) ht hx
    convert hd1.div hd2 (hθ_pos_t x hx).ne' using 1
    ring
  have hflux_zero : (∫ x in a..b,
      (3 * θxx (t, x) * θx (t, x) ^ 2 / Θ (t, x) ^ 2 -
        2 * θx (t, x) ^ 4 / Θ (t, x) ^ 3)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (f := fun y ↦ Θ (t, y) * (θx (t, y) / Θ (t, y)) ^ 3)
      (f' := fun y ↦ 3 * θxx (t, y) * θx (t, y) ^ 2 / Θ (t, y) ^ 2 -
        2 * θx (t, y) ^ 4 / Θ (t, y) ^ 3)
      (hΘ_t_cont.mul ((hθx_t_cont.div hΘ_t_cont (fun x hx ↦ (hθ_pos_t x hx).ne')).pow 3))
      (fun x hx ↦ ?_)
      ((((((hθxx_t_cont.const_mul 3).mul (hθx_t_cont.pow 2)).div
        (hΘ_t_cont.pow 2) (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).sub
        (((hθx_t_cont.pow 4).const_mul 2).div
          (hΘ_t_cont.pow 3)
          (fun x hx ↦ pow_ne_zero 3 (hθ_pos_t x hx).ne')))).intervalIntegrable_of_Icc hab.le)
    · rw [hftc]
      change Θ (t, b) * (derivWithin (fun y ↦ θ t y) (Icc a b) b / Θ (t, b)) ^ 3 -
        Θ (t, a) * (derivWithin (fun y ↦ θ t y) (Icc a b) a / Θ (t, a)) ^ 3 = 0
      simp [(hbc_θ t ht).1, (hbc_θ t ht).2]
    · have hx_icc := Ioo_subset_Icc_self hx
      have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx_icc).ne'
      have hd_Θ : HasDerivAt (fun y ↦ Θ (t, y)) (θx (t, x)) x := by
        dsimp only [θx]
        exact (hasDerivWithinAt_space_section_dw hab (hθ2.of_le (by norm_num))
          ht hx_icc).hasDerivAt (nhds_mem_Icc_of_Ioo hx)
      have hd_θx : HasDerivAt (fun y ↦ θx (t, y)) (θxx (t, x)) x := by
        dsimp only [θxx]
        exact (hasDerivWithinAt_space_section_dw hab hθx_c1 ht hx_icc).hasDerivAt
          (nhds_mem_Icc_of_Ioo hx)
      have hd_q : HasDerivAt (fun y ↦ θx (t, y) / Θ (t, y))
          ((θxx (t, x) * Θ (t, x) - θx (t, x) * θx (t, x)) / Θ (t, x) ^ 2) x :=
        hd_θx.div hd_Θ hne
      convert hd_Θ.mul (hd_q.pow 3) using 1
      simp only [Pi.pow_apply]
      norm_num
      field_simp
      ring
  have hI1_val : (∫ x in a..b, G' (t, x)) =
      -(2 * ∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) -
        2 * μ * (∫ x in a..b, θxx (t, x) * utx (t, x)) +
        μ * (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)) := by
    have hsplit1 : (∫ x in a..b, G' (t, x)) =
        (∫ x in a..b, (2 * θx (t, x) / Θ (t, x)) * θtx (t, x)) -
          ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x) := by
      have hcongr : EqOn (fun x ↦ G' (t, x))
          (fun x ↦ (2 * θx (t, x) / Θ (t, x)) * θtx (t, x) -
            (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) (Icc a b) := by
        intro x hx
        have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx).ne'
        dsimp only [G', θxt, θtx, θt, θx]
        rw [derivWithin_time_space_comm_prod hab hT (hθ2.of_le (by norm_num)) ht hx]
        field_simp
      rw [intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr)]
      exact intervalIntegral.integral_sub
        ((((continuousOn_const.mul hθx_t_cont).div hΘ_t_cont
          (fun x hx ↦ (hθ_pos_t x hx).ne')).mul
          hθtx_t_cont).intervalIntegrable_of_Icc hab.le)
        ((((hθx_t_cont.pow 2).div (hΘ_t_cont.pow 2)
          (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθt_t_cont).intervalIntegrable_of_Icc hab.le)
    have hcomb_θt : -(∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x)) -
        (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) =
        -(∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x)) -
        2 * μ * (∫ x in a..b, θxx (t, x) * utx (t, x)) +
        μ * (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)) := by
      have hi_a : IntervalIntegrable (fun x ↦
          ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x))
          volume a b :=
        ((((((hθxx_t_cont.const_mul 2).mul hΘ_t_cont).sub
          ((hθx_t_cont.pow 2).const_mul 2)).div
          (hΘ_t_cont.pow 2) (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθt_t_cont).intervalIntegrable_of_Icc hab.le)
      have hi_b : IntervalIntegrable (fun x ↦
          (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) volume a b :=
        ((((hθx_t_cont.pow 2).div (hΘ_t_cont.pow 2)
          (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθt_t_cont).intervalIntegrable_of_Icc hab.le)
      have hjoin : -(∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x)) -
          (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) =
          -∫ x in a..b,
            (((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x) +
              (2 * μ * (θxx (t, x) * utx (t, x)) -
                μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)))) := by
        have hadd1 := intervalIntegral.integral_add hi_a hi_b
        have hcongr2 : EqOn (fun x ↦
            ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x) +
              (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x))
            (fun x ↦
              ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x) +
                (2 * μ * (θxx (t, x) * utx (t, x)) -
                  μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)))) (Icc a b) := by
          intro x hx
          have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx).ne'
          have he := hent t ht x hx
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at he
          change θt (t, x) - θxx (t, x) = μ * Θ (t, x) * utx (t, x) at he
          have hθt_eq : θt (t, x) = θxx (t, x) + μ * Θ (t, x) * utx (t, x) := by linarith
          dsimp only
          rw [hθt_eq]
          field_simp
          ring
        rw [sub_eq_add_neg, ← neg_add, ← hadd1,
          intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr2)]
      have hi1 : IntervalIntegrable (fun x ↦
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x)) volume a b :=
        ((((((hθxx_t_cont.const_mul 2).mul hΘ_t_cont).sub
          (hθx_t_cont.pow 2)).div
          (hΘ_t_cont.pow 2) (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθxx_t_cont).intervalIntegrable_of_Icc hab.le)
      have hi2 : IntervalIntegrable (fun x ↦ 2 * μ * (θxx (t, x) * utx (t, x))) volume a b :=
        ((continuousOn_const.mul (hθxx_t_cont.mul hutx_t_cont)).intervalIntegrable_of_Icc hab.le)
      have hi3 : IntervalIntegrable (fun x ↦
          μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x))) volume a b :=
        ((continuousOn_const.mul (((hθx_t_cont.pow 2).div hΘ_t_cont
          (fun x hx ↦ (hθ_pos_t x hx).ne')).mul
          hutx_t_cont)).intervalIntegrable_of_Icc hab.le)
      have hconst2 : (∫ x in a..b, 2 * μ * (θxx (t, x) * utx (t, x))) =
          2 * μ * ∫ x in a..b, θxx (t, x) * utx (t, x) :=
        intervalIntegral.integral_const_mul _ _
      have hconst3 : (∫ x in a..b, μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x))) =
          μ * ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x) :=
        intervalIntegral.integral_const_mul _ _
      rw [hjoin, intervalIntegral.integral_add hi1 (hi2.sub hi3),
        intervalIntegral.integral_sub hi2 hi3, hconst2, hconst3]
      abel
    have hlog_eq : (∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x)) =
        2 * ∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2 := by
      have hΘ_slice_c2 : ContDiffOn ℝ 2 (fun y ↦ Θ (t, y)) (Icc a b) :=
        hθ2.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨ht, hy⟩
      have h_eq_Ioo : ∀ x ∈ Ioo a b,
          iteratedDeriv 2 (fun y ↦ Θ (t, y)) x = θxx (t, x) ∧
            deriv (fun y ↦ Θ (t, y)) x = θx (t, x) ∧
            ContDiffAt ℝ 2 (fun y ↦ Θ (t, y)) x := fun x hx ↦ by
        have hx_nhds : Icc a b ∈ 𝓝 x := nhds_mem_Icc_of_Ioo hx
        have hcd : ContDiffAt ℝ 2 (fun y ↦ Θ (t, y)) x :=
          (hΘ_slice_c2 x (Ioo_subset_Icc_self hx)).contDiffAt hx_nhds
        have hd1 : deriv (fun y ↦ Θ (t, y)) x = θx (t, x) := by
          dsimp only [θx]
          rw [derivWithin_of_mem_nhds hx_nhds]
        have hd2 : iteratedDeriv 2 (fun y ↦ Θ (t, y)) x = θxx (t, x) := by
          have hev : deriv (fun y ↦ Θ (t, y)) =ᶠ[𝓝 x] fun y ↦ θx (t, y) := by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
            dsimp only [θx]
            rw [derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo hy)]
          rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
          dsimp only [θxx]
          rw [derivWithin_of_mem_nhds hx_nhds]
        exact ⟨hd2, hd1, hcd⟩
      have hcongr3 : ∀ᵐ x ∂volume, x ∈ Ι a b →
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x) =
            2 * (Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) +
              (3 * θxx (t, x) * θx (t, x) ^ 2 / Θ (t, x) ^ 2 -
                2 * θx (t, x) ^ 4 / Θ (t, x) ^ 3) := by
        filter_upwards [volume.ae_ne b] with x hxb hxI
        rw [uIoc_of_le hab.le] at hxI
        have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
        have hx_icc := Ioo_subset_Icc_self hx_ioo
        have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx_icc).ne'
        obtain ⟨hθ2_eq, hθ1_eq, hcd⟩ := h_eq_Ioo x hx_ioo
        have hlog2 := MeasureTheory.iteratedDeriv_two_log_of_contDiffAt hcd (hθ_pos_t x hx_icc)
        rw [hlog2, hθ2_eq, hθ1_eq]
        field_simp
        ring
      have hsq_cont : ContinuousOn
          (fun x ↦ 2 * (Θ (t, x) * (θxx (t, x) / Θ (t, x) - θx (t, x) ^ 2 / Θ (t, x) ^ 2) ^ 2))
          (Icc a b) :=
        (continuousOn_const.mul (hΘ_t_cont.mul
          (((hθxx_t_cont.div hΘ_t_cont (fun x hx ↦ (hθ_pos_t x hx).ne')).sub
            ((hθx_t_cont.pow 2).div (hΘ_t_cont.pow 2)
              (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne'))).pow 2)))
      have hlog_int : IntervalIntegrable
          (fun x ↦ 2 * (Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2))
          volume a b := by
        refine (hsq_cont.intervalIntegrable_of_Icc hab.le).congr_ae ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [volume.ae_ne b] with x hxb hxI
        rw [uIoc_of_le hab.le] at hxI
        have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
        have hx_icc := Ioo_subset_Icc_self hx_ioo
        obtain ⟨hθ2_eq, hθ1_eq, hcd⟩ := h_eq_Ioo x hx_ioo
        have hlog2 := MeasureTheory.iteratedDeriv_two_log_of_contDiffAt hcd (hθ_pos_t x hx_icc)
        simp only [hlog2, hθ2_eq, hθ1_eq, div_pow]
      have hflux_contOn : ContinuousOn
          (fun x ↦ 3 * θxx (t, x) * θx (t, x) ^ 2 / Θ (t, x) ^ 2 -
            2 * θx (t, x) ^ 4 / Θ (t, x) ^ 3) (Icc a b) :=
        ((((hθxx_t_cont.const_mul 3).mul (hθx_t_cont.pow 2)).div
          (hΘ_t_cont.pow 2) (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).sub
          (((hθx_t_cont.pow 4).const_mul 2).div
            (hΘ_t_cont.pow 3) (fun x hx ↦ pow_ne_zero 3 (hθ_pos_t x hx).ne')))
      rw [intervalIntegral.integral_congr_ae hcongr3,
        intervalIntegral.integral_add hlog_int (hflux_contOn.intervalIntegrable_of_Icc hab.le),
        hflux_zero, add_zero, intervalIntegral.integral_const_mul]
    rw [hsplit1, hI1_ibp, hcomb_θt, hlog_eq]
  -- Simplify `hI2.deriv + hI3.deriv` via spatial integration by parts and the wave PDE
  have hutt_a : utt (t, a) = 0 := by
    refine derivWithin_time_zero_on_Icc_of_vanish hab hT (hut_c2.of_le (by norm_num))
      (left_mem_Icc.mpr hab.le) (fun r hr ↦ ?_) ht
    exact derivWithin_time_zero_on_Icc_of_vanish hab hT (hu3.of_le (by norm_num))
      (left_mem_Icc.mpr hab.le) (fun s hs ↦ (hbc_u s hs).1) hr
  have hutt_b : utt (t, b) = 0 := by
    refine derivWithin_time_zero_on_Icc_of_vanish hab hT (hut_c2.of_le (by norm_num))
      (right_mem_Icc.mpr hab.le) (fun r hr ↦ ?_) ht
    exact derivWithin_time_zero_on_Icc_of_vanish hab hT (hu3.of_le (by norm_num))
      (right_mem_Icc.mpr hab.le) (fun s hs ↦ (hbc_u s hs).2) hr
  have hI23_val :
      (∫ x in a..b, 2 * utx (t, x) * derivWithin (fun τ ↦ utx (τ, x)) (Icc 0 T) t) +
        (∫ x in a..b, 2 * uxx (t, x) * derivWithin (fun τ ↦ uxx (τ, x)) (Icc 0 T) t) =
      2 * μ * ∫ x in a..b, θxx (t, x) * utx (t, x) := by
    have h1 : (∫ x in a..b, 2 * utx (t, x) * derivWithin (fun τ ↦ utx (τ, x)) (Icc 0 T) t) =
        2 * ∫ x in a..b, utx (t, x) * derivWithin (fun y ↦ utt (t, y)) (Icc a b) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      dsimp only [utx, utt]
      rw [derivWithin_time_space_comm_prod hab hT (hut_c2.of_le (by norm_num)) ht hx]; ring
    have h2 : (∫ x in a..b, 2 * uxx (t, x) * derivWithin (fun τ ↦ uxx (τ, x)) (Icc 0 T) t) =
        2 * ∫ x in a..b, uxx (t, x) * utxx (t, x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      have hcomm : derivWithin (fun τ ↦ uxx (τ, x)) (Icc 0 T) t = utxx (t, x) := by
        calc derivWithin (fun τ ↦ derivWithin (fun y ↦ ux (τ, y)) (Icc a b) x) (Icc 0 T) t
            = derivWithin (fun y ↦ derivWithin (fun τ ↦ ux (τ, y)) (Icc 0 T) t) (Icc a b) x :=
              derivWithin_time_space_comm_prod hab hT (hux_c2.of_le (by norm_num)) ht hx
          _ = derivWithin (fun y ↦ utx (t, y)) (Icc a b) x := by
              refine derivWithin_congr (fun y hy ↦ ?_) ?_
              · exact derivWithin_time_space_comm_prod hab hT (hu3.of_le (by norm_num)) ht hy
              · exact derivWithin_time_space_comm_prod hab hT (hu3.of_le (by norm_num)) ht hx
      rw [hcomm]; ring
    have hibp_utt :
        (∫ x in a..b, utx (t, x) * derivWithin (fun y ↦ utt (t, y)) (Icc a b) x) =
        -∫ x in a..b, utxx (t, x) * utt (t, x) :=
      ibp_zero_boundary_on hab.le
        hutx_t_cont
        (hutt_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩)
        (fun x hx ↦ by
          dsimp only [utxx]
          exact hasDerivWithinAt_space_section_dw hab hutx_c1 ht hx)
        (fun x hx ↦ hasDerivWithinAt_space_section_dw hab hutt_c1 ht hx)
        (hutxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩)
        ((contDiffOn_space_deriv hab hT (n := 0) hutt_c1).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩)
        (by simp [hutt_a, hutt_b])
    have hibp_θx : (∫ x in a..b, θx (t, x) * utxx (t, x)) =
        -∫ x in a..b, θxx (t, x) * utx (t, x) :=
      ibp_zero_boundary_on hab.le
        hθx_t_cont
        hutx_t_cont
        (fun x hx ↦ by
          dsimp only [θxx]
          exact hasDerivWithinAt_space_section_dw hab hθx_c1 ht hx)
        (fun x hx ↦ by
          dsimp only [utxx]
          exact hasDerivWithinAt_space_section_dw hab hutx_c1 ht hx)
        hθxx_t_cont
        (hutxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩)
        (by
          change derivWithin (fun y ↦ θ t y) (Icc a b) b * utx (t, b) =
            derivWithin (fun y ↦ θ t y) (Icc a b) a * utx (t, a)
          simp [(hbc_θ t ht).1, (hbc_θ t ht).2])
    have hwave_comb : -(∫ x in a..b, utxx (t, x) * utt (t, x)) +
        (∫ x in a..b, uxx (t, x) * utxx (t, x)) =
        -μ * ∫ x in a..b, θx (t, x) * utxx (t, x) := by
      have hi_a : IntervalIntegrable (fun x ↦ utxx (t, x) * utt (t, x)) volume a b :=
        ((hutxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨ht, hx⟩).mul
          (hutt_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨ht, hx⟩)).intervalIntegrable_of_Icc hab.le
      have hi_b : IntervalIntegrable (fun x ↦ uxx (t, x) * utxx (t, x)) volume a b :=
        ((huxx_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨ht, hx⟩).mul
          (hutxx_c0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨ht, hx⟩)).intervalIntegrable_of_Icc hab.le
      have hsub : -(∫ x in a..b, utxx (t, x) * utt (t, x)) +
          (∫ x in a..b, uxx (t, x) * utxx (t, x)) =
          -∫ x in a..b, (utt (t, x) - uxx (t, x)) * utxx (t, x) := by
        have hs := intervalIntegral.integral_sub hi_a hi_b
        have hcongr : EqOn (fun x ↦ utxx (t, x) * utt (t, x) - uxx (t, x) * utxx (t, x))
            (fun x ↦ (utt (t, x) - uxx (t, x)) * utxx (t, x)) (Icc a b) := fun _ _ ↦ by ring
        rw [neg_add_eq_sub, ← neg_sub, ← hs,
          intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr)]
      have hcongr_w : EqOn (fun x ↦ (utt (t, x) - uxx (t, x)) * utxx (t, x))
          (fun x ↦ μ * (θx (t, x) * utxx (t, x))) (Icc a b) := by
        intro x hx
        have hm := hmom t ht x hx
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
          iteratedDerivWithin_succ, iteratedDerivWithin_one] at hm
        change utt (t, x) - uxx (t, x) = μ * θx (t, x) at hm
        dsimp only
        rw [hm]; ring
      rw [hsub, intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr_w),
        intervalIntegral.integral_const_mul]
      ring
    rw [h1, h2, hibp_utt, ← mul_add, hwave_comb, hibp_θx]
    ring
  have hI1' : HasDerivWithinAt (fun s ↦ ∫ x in a..b, deriv (fun y ↦ θ s y) x ^ 2 / θ s x)
      (∫ x in a..b, G' (t, x)) (Icc 0 T) t := by
    refine hI1.congr_of_mem (fun s _ ↦ ?_) ht
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with x hxb hxI
    rw [uIoc_of_le hab.le] at hxI
    have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
    dsimp only [θx, Θ, Function.uncurry_apply_pair]
    rw [derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo hx_ioo)]
  have hI3_congr : (fun s ↦ ∫ x in a..b, uxx (s, x) ^ 2) =
      fun s ↦ ∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u s y) (Icc a b) x ^ 2 := by
    ext s; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]; rfl
  rw [hI3_congr] at hI3
  have htot := (hI1'.add hI2).add hI3
  refine htot.congr_deriv ?_
  have hθx_ae : (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)) =
      ∫ x in a..b, (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
        derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with x hxb hxI
    rw [uIoc_of_le hab.le] at hxI
    have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
    dsimp only [θx, Θ, utx, ut, U, Function.uncurry_apply_pair]
    rw [derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo hx_ioo)]
  change ((∫ x in a..b, G' (t, x)) +
      (∫ x in a..b, 2 * utx (t, x) * derivWithin (fun τ ↦ utx (τ, x)) (Icc 0 T) t)) +
      (∫ x in a..b, 2 * uxx (t, x) * derivWithin (fun τ ↦ uxx (τ, x)) (Icc 0 T) t) =
    2 * (-(∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) +
      (μ / 2 : ℝ) * ∫ x in a..b, (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
        derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x)
  have hsc1 : -(2 * ∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) =
      2 * -(∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) := by ring
  have hsc2 : μ * ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x) =
      2 * ((μ / 2 : ℝ) * ∫ x in a..b, (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
        derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) := by
    rw [hθx_ae]; ring
  rw [hI1_val, add_assoc, hI23_val, mul_add, hsc1, hsc2]
  abel

end Papers.arxiv_2303_12522

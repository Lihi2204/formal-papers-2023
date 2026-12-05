module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2307_15041.ContinuationBranches

import Mathlib.Analysis.Convex.Deriv

/-!
# Branch Concavity/Convexity, Asymptotics, and `(0, 1)` Range Partition

This module extends `Papers.«arxiv-2307.15041».ContinuationBranches` to prove strict
monotonicity of `B₁', B₂', B₃'`, strict concavity/convexity of the analytical continuation branches
`B₁, B₂, B₃`, asymptotic `±∞` limits `B₁'(+∞) = 0` and `B₁'(-∞) = B₃'(-∞) = 1`, exact critical
threshold orderings `0 < Z_c < Z_{c1} < Z_{c11} < Z_{c2} < Z_{c21} < 1`, and the resulting
bijective `(0, 1)` range partition for Tables III–V of `arXiv:2307.15041v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».strictAnti_psiBranch1Deriv_of_le_xi1`,
  `Papers.«arxiv-2307.15041».strictAntiOn_psiBranch1Deriv_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».strictMonoOn_psiBranch2Deriv`,
  `Papers.«arxiv-2307.15041».strictAntiOn_psiBranch3Deriv`: monotonicity of branch derivatives.
* `Papers.«arxiv-2307.15041».strictConcaveOn_psiBranch1_of_le_xi1`,
  `Papers.«arxiv-2307.15041».strictConcaveOn_psiBranch1_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».strictConvexOn_psiBranch2`,
  `Papers.«arxiv-2307.15041».strictConcaveOn_psiBranch3`: strict concavity/convexity of branches.
* `Papers.«arxiv-2307.15041».tendsto_psiBranch1Deriv_atTop`,
  `Papers.«arxiv-2307.15041».tendsto_psiBranch1Deriv_atBot_of_le_xi1`,
  `Papers.«arxiv-2307.15041».tendsto_psiBranch3Deriv_atBot_of_gt_xi1`: asymptotic branch limits.
* `Papers.«arxiv-2307.15041».critZ`, `Papers.«arxiv-2307.15041».critZ1`,
  `Papers.«arxiv-2307.15041».critZ2`, `Papers.«arxiv-2307.15041».critZ11`,
  `Papers.«arxiv-2307.15041».critZ21`, `Papers.«arxiv-2307.15041».critH`,
  `Papers.«arxiv-2307.15041».critH1`, `Papers.«arxiv-2307.15041».critH2`,
  `Papers.«arxiv-2307.15041».critH11`, `Papers.«arxiv-2307.15041».critH21`: critical thresholds
  and strict ordering chains `critZ_chain_of_gt_xi1`, `critZ_chain_of_gt_xi2`,
  `critH_chain_of_gt_xi1`, `critH_chain_of_gt_xi2`.
* `Papers.«arxiv-2307.15041».existsUnique_psiBranch1Deriv_of_le_xi1`,
  `Papers.«arxiv-2307.15041».existsUnique_psiBranch1Deriv_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».existsUnique_psiBranch2Deriv`,
  `Papers.«arxiv-2307.15041».existsUnique_psiBranch3Deriv`: bijective `(0, 1)` range partition.

## Source correspondence

* Appendix A.1 (`\label{tab:MainTextTableJump}`, Fig. 10) and Appendix A.2
  (`\label{sec:supp-mat-table-legendre}`, Tables III–V).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Second-Derivative Monotonicity and Concavity / Convexity -/

private lemma strictAntiOn_glue {f : ℝ → ℝ} {s₁ s₂ : Set ℝ} {c : ℝ}
    (h1 : StrictAntiOn f s₁) (h2 : StrictAntiOn f s₂) (hc1 : c ∈ s₁) (hc2 : c ∈ s₂)
    (hs1 : ∀ x ∈ s₁, x ≤ c) (hs2 : ∀ x ∈ s₂, c ≤ x) : StrictAntiOn f (s₁ ∪ s₂) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact h1 hx hy hxy
  · rcases eq_or_lt_of_le (hs1 x hx) with rfl | hxc
    · exact h2 hc2 hy hxy
    · rcases eq_or_lt_of_le (hs2 y hy) with rfl | hcy
      · exact h1 hx hc1 hxc
      · exact (h2 hc2 hy hcy).trans (h1 hx hc1 hxc)
  · linarith [hs2 x hx, hs1 y hy]
  · exact h2 hx hy hxy

private lemma strictMonoOn_glue {f : ℝ → ℝ} {s₁ s₂ : Set ℝ} {c : ℝ}
    (h1 : StrictMonoOn f s₁) (h2 : StrictMonoOn f s₂) (hc1 : c ∈ s₁) (hc2 : c ∈ s₂)
    (hs1 : ∀ x ∈ s₁, x ≤ c) (hs2 : ∀ x ∈ s₂, c ≤ x) : StrictMonoOn f (s₁ ∪ s₂) := by
  have := strictAntiOn_glue (f := -f) (fun _ h1a _ h2a hlt ↦ neg_lt_neg (h1 h1a h2a hlt))
    (fun _ h1a _ h2a hlt ↦ neg_lt_neg (h2 h1a h2a hlt)) hc1 hc2 hs1 hs2
  exact fun _ hx _ hy hlt ↦ neg_lt_neg_iff.mp (this hx hy hlt)

private lemma zCrit1_lt_zCrit_at_xi1_loc : zCrit1 xi1 < zCrit xi1 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [zCrit1_xi1, zCrit_apply, xi1_sq, xi1_def, hsqrt8,
    show (2 : ℝ) / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 by field_simp [hsqrt2.ne'],
    show (8 : ℝ) / 4 = 3 / 2 + 1 / 2 by norm_num, Real.exp_add]
  have he := Real.exp_pos (3 / 2 : ℝ)
  have hlt : Real.exp (3 / 2) * Real.exp (1 / 2) / Real.sqrt 2 < Real.exp (3 / 2) * Real.sqrt 2 :=
    (div_lt_iff₀ hsqrt2).mpr (by nlinarith)
  linarith [show (1 / Real.sqrt 2) * (Real.exp (3 / 2) * Real.exp (1 / 2)) =
    Real.exp (3 / 2) * Real.exp (1 / 2) / Real.sqrt 2 by ring]

/-- Strict decreasing monotonicity of `B₁'(ξ, ·)` on `ℝ` for `0 < ξ ≤ ξ₁`. -/
theorem strictAnti_psiBranch1Deriv_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    StrictAnti (psiBranch1Deriv ξ) := by
  have hcont : ContinuousOn (psiBranch1Deriv ξ) univ :=
    (continuous_psiBranch1Deriv_of_le_xi1 hξ0 hξ1).continuousOn
  have hneg_lt : ∀ z < zCrit ξ, ξ < xi1 ∨ z ≠ zCrit1 ξ → deriv (psiBranch1Deriv ξ) z < 0 := by
    intro z hz hne
    have hev : psiBranch1Deriv ξ =ᶠ[𝓝 z]
        fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot1 ξ y) := by
      filter_upwards [Iio_mem_nhds hz] with y hy
      exact psiBranch1Deriv_of_le_zCrit hξ0 (mem_Iio.mp hy).le
    rw [hev.deriv_eq]
    exact second_deriv_psiBranch1_neg_of_lt_zCrit_le_xi1 hξ0 hξ1 hz hne
  have hleft : StrictAntiOn (psiBranch1Deriv ξ) (Iic (zCrit ξ)) := by
    rcases eq_or_lt_of_le hξ1 with rfl | hlt
    · have hzc1 : zCrit1 xi1 < zCrit xi1 := zCrit1_lt_zCrit_at_xi1_loc
      have h1 : StrictAntiOn (psiBranch1Deriv xi1) (Iic (zCrit1 xi1)) :=
        strictAntiOn_of_deriv_neg (convex_Iic _) (hcont.mono (subset_univ _))
          fun z hz ↦ by
            rw [interior_Iic] at hz
            exact hneg_lt z ((mem_Iio.mp hz).trans hzc1) (Or.inr (mem_Iio.mp hz).ne)
      have h2 : StrictAntiOn (psiBranch1Deriv xi1) (Icc (zCrit1 xi1) (zCrit xi1)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono (subset_univ _))
          fun z hz ↦ by
            rw [interior_Icc] at hz
            exact hneg_lt z hz.2 (Or.inr hz.1.ne')
      have hcov : Iic (zCrit1 xi1) ∪ Icc (zCrit1 xi1) (zCrit xi1) = Iic (zCrit xi1) := by
        ext z; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro hz
        · rcases hz with h | h
          · exact h.trans hzc1.le
          · exact h.2
        · rcases le_or_gt z (zCrit1 xi1) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.le, hz⟩
      rw [← hcov]
      exact strictAntiOn_glue h1 h2 le_rfl ⟨le_rfl, hzc1.le⟩ (fun _ h ↦ h) (fun _ h ↦ h.1)
    · exact strictAntiOn_of_deriv_neg (convex_Iic _) (hcont.mono (subset_univ _))
        fun z hz ↦ by
          rw [interior_Iic] at hz
          exact hneg_lt z (mem_Iio.mp hz) (Or.inl hlt)
  have hright : StrictAntiOn (psiBranch1Deriv ξ) (Ici (zCrit ξ)) :=
    (strictAntiOn_deriv_psiMainBranch_of_Ici_zCrit hξ0).congr
      fun _ hz ↦ (psiBranch1Deriv_of_ge_zCrit hξ0 hz).symm
  rw [← strictAntiOn_univ, show (univ : Set ℝ) = Iic (zCrit ξ) ∪ Ici (zCrit ξ) by
    ext z; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total z (zCrit ξ)]
  exact strictAntiOn_glue hleft hright le_rfl le_rfl (fun _ h ↦ h) (fun _ h ↦ h)

/-- Strict decreasing monotonicity of `B₁'(ξ, ·)` on `[z_{c1}(ξ), +∞)` for `ξ > ξ₁`. -/
theorem strictAntiOn_psiBranch1Deriv_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (psiBranch1Deriv ξ) (Ici (zCrit1 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hzc : zCrit1 ξ < zCrit ξ := zCrit1_lt_zCrit hξ
  have hcont := continuousOn_psiBranch1Deriv_of_gt_xi1 hξ
  have hleft : StrictAntiOn (psiBranch1Deriv ξ) (Icc (zCrit1 ξ) (zCrit ξ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono fun _ hz ↦ (mem_Icc.mp hz).1) fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have hev : psiBranch1Deriv ξ =ᶠ[𝓝 z]
        fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot1 ξ y) := by
      filter_upwards [Iio_mem_nhds hz.2] with y hy
      exact psiBranch1Deriv_of_le_zCrit hξ0 (mem_Iio.mp hy).le
    rw [hev.deriv_eq]
    exact second_deriv_psiBranch1_neg_of_Ioo_gt_xi1 hξ hz.1 hz.2
  have hright : StrictAntiOn (psiBranch1Deriv ξ) (Ici (zCrit ξ)) :=
    (strictAntiOn_deriv_psiMainBranch_of_Ici_zCrit hξ0).congr
      fun _ hz ↦ (psiBranch1Deriv_of_ge_zCrit hξ0 hz).symm
  have hcov : Icc (zCrit1 ξ) (zCrit ξ) ∪ Ici (zCrit ξ) = Ici (zCrit1 ξ) := by
    ext z; simp only [mem_union, mem_Icc, mem_Ici]; constructor <;> intro hz
    · rcases hz with h | h
      · exact h.1
      · exact hzc.le.trans h
    · rcases le_or_gt z (zCrit ξ) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h.le
  rw [← hcov]
  exact strictAntiOn_glue hleft hright ⟨hzc.le, le_rfl⟩ le_rfl (fun _ h ↦ h.2) (fun _ h ↦ h)

/-- Strict increasing monotonicity of `B₂'(ξ, ·)` on `[z_{c1}(ξ), z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem strictMonoOn_psiBranch2Deriv {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (psiBranch2Deriv ξ) (Icc (zCrit1 ξ) (zCrit2 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hcont := continuousOn_psiBranch2Deriv hξ
  rcases le_or_gt ξ xi2 with hξ2 | hξ2
  · have hzc2 : zCrit2 ξ ≤ zCrit ξ := (eq_or_lt_of_le hξ2).elim
      (fun h ↦ h ▸ zCrit2_eq_zCrit_at_xi2.le) (fun h ↦ (zCrit2_lt_zCrit_of_lt_xi2 hξ h).le)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have hzc : z < zCrit ξ := hz.2.trans_le hzc2
    have hev : psiBranch2Deriv ξ =ᶠ[𝓝 z]
        fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot2 ξ y) := by
      filter_upwards [Iio_mem_nhds hzc] with y hy
      exact psiBranch2Deriv_of_le_zCrit hξ0 (mem_Iio.mp hy).le
    rw [hev.deriv_eq]
    exact second_deriv_psiBranch2_pos_of_lt_zCrit hξ hz.1 hz.2 hzc
  · have hzc1 : zCrit1 ξ < zCrit ξ := zCrit1_lt_zCrit hξ
    have hzc2 : zCrit ξ < zCrit2 ξ := zCrit_lt_zCrit2_of_gt_xi2 hξ2
    have hL : StrictMonoOn (psiBranch2Deriv ξ) (Icc (zCrit1 ξ) (zCrit ξ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc_right hzc2.le)) fun z hz ↦ ?_
      rw [interior_Icc] at hz
      have hev : psiBranch2Deriv ξ =ᶠ[𝓝 z]
          fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot2 ξ y) := by
        filter_upwards [Iio_mem_nhds hz.2] with y hy
        exact psiBranch2Deriv_of_le_zCrit hξ0 (mem_Iio.mp hy).le
      rw [hev.deriv_eq]
      exact second_deriv_psiBranch2_pos_of_lt_zCrit hξ hz.1 (hz.2.trans hzc2) hz.2
    have hR : StrictMonoOn (psiBranch2Deriv ξ) (Icc (zCrit ξ) (zCrit2 ξ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc_left hzc1.le)) fun z hz ↦ ?_
      rw [interior_Icc] at hz
      have hev : psiBranch2Deriv ξ =ᶠ[𝓝 z] fun y ↦
          deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot2 ξ y) -
            deltaRootDeriv ξ (branchRoot1 ξ y) := by
        filter_upwards [Ioi_mem_nhds hz.1] with y hy
        exact psiBranch2Deriv_of_ge_zCrit (mem_Ioi.mp hy).le
      rw [hev.deriv_eq]
      exact second_deriv_psiBranch2_pos_of_gt_zCrit hξ2 hz.1 hz.2
    have hcov : Icc (zCrit1 ξ) (zCrit ξ) ∪ Icc (zCrit ξ) (zCrit2 ξ) =
        Icc (zCrit1 ξ) (zCrit2 ξ) := by
      ext z; simp only [mem_union, mem_Icc]; constructor <;> intro hz
      · rcases hz with h | h
        · exact ⟨h.1, h.2.trans hzc2.le⟩
        · exact ⟨hzc1.le.trans h.1, h.2⟩
      · rcases le_or_gt z (zCrit ξ) with h | h
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨h.le, hz.2⟩
    rw [← hcov]
    exact strictMonoOn_glue hL hR ⟨hzc1.le, le_rfl⟩ ⟨le_rfl, hzc2.le⟩
      (fun _ h ↦ h.2) (fun _ h ↦ h.1)

/-- Strict decreasing monotonicity of `B₃'(ξ, ·)` on `(-∞, z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem strictAntiOn_psiBranch3Deriv {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (psiBranch3Deriv ξ) (Iic (zCrit2 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hcont := continuousOn_psiBranch3Deriv hξ
  rcases le_or_gt ξ xi2 with hξ2 | hξ2
  · have hzc2 : zCrit2 ξ ≤ zCrit ξ := (eq_or_lt_of_le hξ2).elim
      (fun h ↦ h ▸ zCrit2_eq_zCrit_at_xi2.le) (fun h ↦ (zCrit2_lt_zCrit_of_lt_xi2 hξ h).le)
    refine strictAntiOn_of_deriv_neg (convex_Iic _) hcont fun z hz ↦ ?_
    rw [interior_Iic] at hz
    have hzc : z < zCrit ξ := hz.trans_le hzc2
    have hev : psiBranch3Deriv ξ =ᶠ[𝓝 z]
        fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot3 ξ y) := by
      filter_upwards [Iio_mem_nhds hzc] with y hy
      exact psiBranch3Deriv_of_le_zCrit hξ0 (mem_Iio.mp hy).le
    rw [hev.deriv_eq]
    exact second_deriv_psiBranch3_neg_of_lt_zCrit hξ hz hzc
  · have hzc2 : zCrit ξ < zCrit2 ξ := zCrit_lt_zCrit2_of_gt_xi2 hξ2
    have hL : StrictAntiOn (psiBranch3Deriv ξ) (Iic (zCrit ξ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic _)
        (hcont.mono (Iic_subset_Iic.mpr hzc2.le)) fun z hz ↦ ?_
      rw [interior_Iic] at hz
      have hev : psiBranch3Deriv ξ =ᶠ[𝓝 z]
          fun y ↦ deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot3 ξ y) := by
        filter_upwards [Iio_mem_nhds hz] with y hy
        exact psiBranch3Deriv_of_le_zCrit hξ0 (mem_Iio.mp hy).le
      rw [hev.deriv_eq]
      exact second_deriv_psiBranch3_neg_of_lt_zCrit hξ (hz.trans hzc2) hz
    have hR : StrictAntiOn (psiBranch3Deriv ξ) (Icc (zCrit ξ) (zCrit2 ξ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hcont.mono Icc_subset_Iic_self) fun z hz ↦ ?_
      rw [interior_Icc] at hz
      have hev : psiBranch3Deriv ξ =ᶠ[𝓝 z] fun y ↦
          deriv (psiMainBranch ξ) y + deltaRootDeriv ξ (branchRoot3 ξ y) -
            deltaRootDeriv ξ (branchRoot1 ξ y) := by
        filter_upwards [Ioi_mem_nhds hz.1] with y hy
        exact psiBranch3Deriv_of_ge_zCrit (mem_Ioi.mp hy).le
      rw [hev.deriv_eq]
      exact second_deriv_psiBranch3_neg_of_gt_zCrit hξ2 hz.1 hz.2
    have hcov : Iic (zCrit ξ) ∪ Icc (zCrit ξ) (zCrit2 ξ) = Iic (zCrit2 ξ) := by
      ext z; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro hz
      · rcases hz with h | h
        · exact h.trans hzc2.le
        · exact h.2
      · rcases le_or_gt z (zCrit ξ) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hz⟩
    rw [← hcov]
    exact strictAntiOn_glue hL hR le_rfl ⟨le_rfl, hzc2.le⟩ (fun _ h ↦ h) (fun _ h ↦ h.1)

/-- Strict concavity of `B₁(ξ, ·)` on `ℝ` for `0 < ξ ≤ ξ₁`. -/
theorem strictConcaveOn_psiBranch1_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    StrictConcaveOn ℝ univ (psiBranch1 ξ) := by
  have hanti : StrictAntiOn (deriv (psiBranch1 ξ)) (interior univ) := by
    intro x _ y _ hxy
    rw [(hasDerivAt_psiBranch1_of_le_xi1 hξ0 hξ1 x).deriv,
      (hasDerivAt_psiBranch1_of_le_xi1 hξ0 hξ1 y).deriv]
    exact strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1 hxy
  exact hanti.strictConcaveOn_of_deriv convex_univ
    (continuous_psiBranch1_of_le_xi1 hξ0 hξ1).continuousOn

/-- Strict concavity of `B₁(ξ, ·)` on `[z_{c1}(ξ), +∞)` for `ξ > ξ₁`. -/
theorem strictConcaveOn_psiBranch1_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictConcaveOn ℝ (Ici (zCrit1 ξ)) (psiBranch1 ξ) :=
  ((strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ).mono interior_subset |>.congr
    fun _ hz ↦ (hasDerivAt_psiBranch1_of_gt_xi1 hξ
      (by rwa [interior_Ici] at hz)).deriv.symm).strictConcaveOn_of_deriv
    (convex_Ici _) (continuousOn_psiBranch1_of_gt_xi1 hξ)

/-- Strict convexity of `B₂(ξ, ·)` on `[z_{c1}(ξ), z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem strictConvexOn_psiBranch2 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictConvexOn ℝ (Icc (zCrit1 ξ) (zCrit2 ξ)) (psiBranch2 ξ) :=
  ((strictMonoOn_psiBranch2Deriv hξ).mono interior_subset |>.congr
    fun _ hz ↦ by
      rw [interior_Icc] at hz
      exact (hasDerivAt_psiBranch2 hξ hz.1 hz.2).deriv.symm).strictConvexOn_of_deriv
    (convex_Icc _ _) (continuousOn_psiBranch2 hξ)

/-- Strict concavity of `B₃(ξ, ·)` on `(-∞, z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem strictConcaveOn_psiBranch3 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictConcaveOn ℝ (Iic (zCrit2 ξ)) (psiBranch3 ξ) :=
  ((strictAntiOn_psiBranch3Deriv hξ).mono interior_subset |>.congr
    fun _ hz ↦ (hasDerivAt_psiBranch3 hξ
      (by rwa [interior_Iic] at hz)).deriv.symm).strictConcaveOn_of_deriv
    (convex_Iic _) (continuousOn_psiBranch3 hξ)

/-! ### 2. Limits, Critical Thresholds, and `(0, 1)` Range Partition -/

private lemma continuous_deltaRootDeriv_range {ξ : ℝ} (hξ : 0 < ξ) :
    Continuous (deltaRootDeriv ξ) := by
  rw [deltaRootDeriv_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ mul_ne_zero hξ.ne' (Real.exp_ne_zero _)

/-- Asymptotic limit `B₁'(ξ, z) → 0` as `z → +∞` for `ξ > 0`. -/
theorem tendsto_psiBranch1Deriv_atTop {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (psiBranch1Deriv ξ) atTop (𝓝 0) :=
  (tendsto_deriv_psiMainBranch_atTop hξ).congr' <|
    (eventually_ge_atTop (zCrit ξ)).mono fun _ hz ↦ (psiBranch1Deriv_of_ge_zCrit hξ hz).symm

/-- Asymptotic limit `B₁'(ξ, z) → 1` as `z → -∞` for `0 < ξ ≤ ξ₁`. -/
theorem tendsto_psiBranch1Deriv_atBot_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    Tendsto (psiBranch1Deriv ξ) atBot (𝓝 1) := by
  have h1 := tendsto_deriv_psiMainBranch_atBot hξ0
  have h2 : Tendsto (fun z ↦ deltaRootDeriv ξ (branchRoot1 ξ z)) atBot (𝓝 1) := by
    simpa [Function.comp_def, deltaRootDeriv_neg_half hξ0.ne'] using
      (continuous_deltaRootDeriv_range hξ0).continuousAt.tendsto.comp
        (tendsto_branchRoot1_atBot_of_le_xi1 hξ0 hξ1)
  simpa using (h1.add h2).congr' <| (eventually_le_atBot (zCrit ξ)).mono fun _ hz ↦
    (psiBranch1Deriv_of_le_zCrit hξ0 hz).symm

/-- Asymptotic limit `B₃'(ξ, z) → 1` as `z → -∞` for `ξ > ξ₁`. -/
theorem tendsto_psiBranch3Deriv_atBot_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    Tendsto (psiBranch3Deriv ξ) atBot (𝓝 1) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have h1 := tendsto_deriv_psiMainBranch_atBot hξ0
  have h2 : Tendsto (fun z ↦ deltaRootDeriv ξ (branchRoot3 ξ z)) atBot (𝓝 1) := by
    simpa [Function.comp_def, deltaRootDeriv_neg_half hξ0.ne'] using
      (continuous_deltaRootDeriv_range hξ0).continuousAt.tendsto.comp
        (tendsto_branchRoot3_atBot_of_gt_xi1 hξ)
  simpa using (h1.add h2).congr' <| (eventually_le_atBot (zCrit ξ)).mono fun _ hz ↦
    (psiBranch3Deriv_of_le_zCrit hξ0 hz).symm

/-- Critical probability `Z_c(ξ) = B₁'(ξ, z_c(ξ)) = Ψ_ξ'(z_c(ξ))`. -/
def critZ (ξ : ℝ) : ℝ := psiBranch1Deriv ξ (zCrit ξ)
/-- Unfolding of `critZ`. -/
theorem critZ_def (ξ : ℝ) : critZ ξ = psiBranch1Deriv ξ (zCrit ξ) := by unfold critZ; rfl

/-- Critical probability `Z_{c1}(ξ) = B₁'(ξ, z_{c1}(ξ)) = B₂'(ξ, z_{c1}(ξ))`. -/
def critZ1 (ξ : ℝ) : ℝ := psiBranch1Deriv ξ (zCrit1 ξ)
/-- Unfolding of `critZ1`. -/
theorem critZ1_def (ξ : ℝ) : critZ1 ξ = psiBranch1Deriv ξ (zCrit1 ξ) := by unfold critZ1; rfl

/-- Critical probability `Z_{c2}(ξ) = B₂'(ξ, z_{c2}(ξ)) = B₃'(ξ, z_{c2}(ξ))`. -/
def critZ2 (ξ : ℝ) : ℝ := psiBranch2Deriv ξ (zCrit2 ξ)
/-- Unfolding of `critZ2`. -/
theorem critZ2_def (ξ : ℝ) : critZ2 ξ = psiBranch2Deriv ξ (zCrit2 ξ) := by unfold critZ2; rfl

/-- Supercritical middle-branch critical probability `Z_{c11}(ξ) = B₂'(ξ, z_c(ξ))`. -/
def critZ11 (ξ : ℝ) : ℝ := psiBranch2Deriv ξ (zCrit ξ)
/-- Unfolding of `critZ11`. -/
theorem critZ11_def (ξ : ℝ) : critZ11 ξ = psiBranch2Deriv ξ (zCrit ξ) := by unfold critZ11; rfl

/-- Supercritical lower-branch critical probability `Z_{c21}(ξ) = B₃'(ξ, z_c(ξ))`. -/
def critZ21 (ξ : ℝ) : ℝ := psiBranch3Deriv ξ (zCrit ξ)
/-- Unfolding of `critZ21`. -/
theorem critZ21_def (ξ : ℝ) : critZ21 ξ = psiBranch3Deriv ξ (zCrit ξ) := by unfold critZ21; rfl

/-- Critical log-probability `H_c(ξ) = log Z_c(ξ)`. -/
def critH (ξ : ℝ) : ℝ := Real.log (critZ ξ)
/-- Unfolding of `critH`. -/
theorem critH_def (ξ : ℝ) : critH ξ = Real.log (critZ ξ) := by unfold critH; rfl

/-- Critical log-probability `H_{c1}(ξ) = log Z_{c1}(ξ)` (also denoted `H_{c10}`). -/
def critH1 (ξ : ℝ) : ℝ := Real.log (critZ1 ξ)
/-- Unfolding of `critH1`. -/
theorem critH1_def (ξ : ℝ) : critH1 ξ = Real.log (critZ1 ξ) := by unfold critH1; rfl

/-- Critical log-probability `H_{c2}(ξ) = log Z_{c2}(ξ)` (also denoted `H_{c20}`). -/
def critH2 (ξ : ℝ) : ℝ := Real.log (critZ2 ξ)
/-- Unfolding of `critH2`. -/
theorem critH2_def (ξ : ℝ) : critH2 ξ = Real.log (critZ2 ξ) := by unfold critH2; rfl

/-- Supercritical threshold `H_{c11}(ξ) = log Z_{c11}(ξ)` for `ξ > ξ₂`. -/
def critH11 (ξ : ℝ) : ℝ := Real.log (critZ11 ξ)
/-- Unfolding of `critH11`. -/
theorem critH11_def (ξ : ℝ) : critH11 ξ = Real.log (critZ11 ξ) := by unfold critH11; rfl

/-- Supercritical threshold `H_{c21}(ξ) = log Z_{c21}(ξ)` for `ξ > ξ₂`. -/
def critH21 (ξ : ℝ) : ℝ := Real.log (critZ21 ξ)
/-- Unfolding of `critH21`. -/
theorem critH21_def (ξ : ℝ) : critH21 ξ = Real.log (critZ21 ξ) := by unfold critH21; rfl

/-- Unit-interval containment `B₁'(ξ, z) ∈ (0, 1)` for `0 < ξ ≤ ξ₁` and all `z : ℝ`. -/
theorem psiBranch1Deriv_mem_Ioo_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (z : ℝ) :
    psiBranch1Deriv ξ z ∈ Ioo 0 1 := by
  refine ⟨psiBranch1Deriv_pos_of_le_xi1 hξ0 hξ1 z, ?_⟩
  have hanti := strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1
  have hz1_le : psiBranch1Deriv ξ (z - 1) ≤ 1 :=
    ge_of_tendsto (tendsto_psiBranch1Deriv_atBot_of_le_xi1 hξ0 hξ1)
      ((eventually_le_atBot (z - 1)).mono fun _ hy ↦ hanti.antitone hy)
  exact (hanti (by linarith : z - 1 < z)).trans_le hz1_le

/-- Unit-interval containment `B₃'(ξ, z) ∈ (0, 1)` for `ξ > ξ₁` and `z ≤ z_{c2}(ξ)`. -/
theorem psiBranch3Deriv_mem_Ioo {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit2 ξ) :
    psiBranch3Deriv ξ z ∈ Ioo 0 1 := by
  refine ⟨psiBranch3Deriv_pos hξ hz, ?_⟩
  have hanti := strictAntiOn_psiBranch3Deriv hξ
  set y₀ : ℝ := min (z - 1) (zCrit2 ξ - 1)
  have hy₀_lt_z : y₀ < z := (min_le_left _ _).trans_lt (by linarith)
  have hy₀_le : y₀ ≤ zCrit2 ξ := (min_le_right _ _).trans (by linarith)
  have hy₀_le1 : psiBranch3Deriv ξ y₀ ≤ 1 :=
    ge_of_tendsto (tendsto_psiBranch3Deriv_atBot_of_gt_xi1 hξ)
      ((eventually_le_atBot y₀).mono fun _ hy ↦ hanti.antitoneOn (hy.trans hy₀_le) hy₀_le hy)
  exact (hanti hy₀_le hz hy₀_lt_z).trans_le hy₀_le1

/-- Strict ordering `Z_c(ξ) < Z_{c1}(ξ)` for `ξ > ξ₁`. -/
theorem critZ_lt_critZ1 {ξ : ℝ} (hξ : xi1 < ξ) : critZ ξ < critZ1 ξ :=
  strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ le_rfl (zCrit1_lt_zCrit hξ).le (zCrit1_lt_zCrit hξ)

/-- Strict ordering `Z_{c1}(ξ) < Z_{c2}(ξ)` for `ξ > ξ₁`. -/
theorem critZ1_lt_critZ2 {ξ : ℝ} (hξ : xi1 < ξ) : critZ1 ξ < critZ2 ξ := by
  rw [critZ1_def, psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ, critZ2_def]
  exact strictMonoOn_psiBranch2Deriv hξ ⟨le_rfl, (zCrit1_lt_zCrit2 hξ).le⟩
    ⟨(zCrit1_lt_zCrit2 hξ).le, le_rfl⟩ (zCrit1_lt_zCrit2 hξ)

/-- Strict upper bound `Z_{c2}(ξ) < 1` for `ξ > ξ₁`. -/
theorem critZ2_lt_one {ξ : ℝ} (hξ : xi1 < ξ) : critZ2 ξ < 1 := by
  rw [critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
  exact (psiBranch3Deriv_mem_Ioo hξ le_rfl).2

/-- Unit-interval containment `B₁'(ξ, z) ∈ (0, 1)` for `ξ > ξ₁` and `z_{c1}(ξ) ≤ z`. -/
theorem psiBranch1Deriv_mem_Ioo_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zCrit1 ξ ≤ z) :
    psiBranch1Deriv ξ z ∈ Ioo 0 1 := by
  refine ⟨psiBranch1Deriv_pos_of_gt_xi1 hξ hz, ?_⟩
  have hle : psiBranch1Deriv ξ z ≤ critZ1 ξ :=
    (strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ).antitoneOn le_rfl hz hz
  exact hle.trans_lt ((critZ1_lt_critZ2 hξ).trans (critZ2_lt_one hξ))

/-- Unit-interval containment `B₂'(ξ, z) ∈ (0, 1)` for `ξ > ξ₁` and
`z_{c1}(ξ) ≤ z ≤ z_{c2}(ξ)`. -/
theorem psiBranch2Deriv_mem_Ioo {ξ z : ℝ} (hξ : xi1 < ξ) (hz1 : zCrit1 ξ ≤ z)
    (hz2 : z ≤ zCrit2 ξ) : psiBranch2Deriv ξ z ∈ Ioo 0 1 := by
  refine ⟨psiBranch2Deriv_pos hξ hz1 hz2, ?_⟩
  have hle : psiBranch2Deriv ξ z ≤ critZ2 ξ :=
    (strictMonoOn_psiBranch2Deriv hξ).monotoneOn ⟨hz1, hz2⟩
      ⟨(zCrit1_lt_zCrit2 hξ).le, le_rfl⟩ hz2
  exact hle.trans_lt (critZ2_lt_one hξ)

/-- Critical probability `critZ ξ ∈ (0, 1)` for all `ξ > 0`. -/
theorem critZ_mem_Ioo {ξ : ℝ} (hξ : 0 < ξ) : critZ ξ ∈ Ioo 0 1 := by
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · exact psiBranch1Deriv_mem_Ioo_of_le_xi1 hξ hξ1 (zCrit ξ)
  · exact psiBranch1Deriv_mem_Ioo_of_gt_xi1 hξ1 (zCrit1_lt_zCrit hξ1).le

/-- Strict negativity `H_c(ξ) < 0` for all `ξ > 0`. -/
theorem critH_neg {ξ : ℝ} (hξ : 0 < ξ) : critH ξ < 0 :=
  Real.log_neg (critZ_mem_Ioo hξ).1 (critZ_mem_Ioo hξ).2

/-- Strict threshold chain `0 < Z_c < Z_{c1} < Z_{c2} < 1` for `ξ > ξ₁`. -/
theorem critZ_chain_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    0 < critZ ξ ∧ critZ ξ < critZ1 ξ ∧ critZ1 ξ < critZ2 ξ ∧ critZ2 ξ < 1 :=
  ⟨(critZ_mem_Ioo (xi1_pos.trans hξ)).1, critZ_lt_critZ1 hξ, critZ1_lt_critZ2 hξ,
    critZ2_lt_one hξ⟩

/-- Strict log-threshold chain `H_c < H_{c1} < H_{c2} < 0` for `ξ > ξ₁`. -/
theorem critH_chain_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    critH ξ < critH1 ξ ∧ critH1 ξ < critH2 ξ ∧ critH2 ξ < 0 := by
  have hc := critZ_chain_of_gt_xi1 hξ
  exact ⟨Real.log_lt_log hc.1 hc.2.1, Real.log_lt_log (hc.1.trans hc.2.1) hc.2.2.1,
    Real.log_neg (hc.1.trans (hc.2.1.trans hc.2.2.1)) hc.2.2.2⟩

/-- Strict threshold chain `0 < Z_c < Z_{c1} < Z_{c11} < Z_{c2} < Z_{c21} < 1` for `ξ > ξ₂`. -/
theorem critZ_chain_of_gt_xi2 {ξ : ℝ} (hξ : xi2 < ξ) :
    0 < critZ ξ ∧ critZ ξ < critZ1 ξ ∧ critZ1 ξ < critZ11 ξ ∧
      critZ11 ξ < critZ2 ξ ∧ critZ2 ξ < critZ21 ξ ∧ critZ21 ξ < 1 := by
  have hξ1 := xi2_gt_xi1.trans hξ
  have hzc1 := zCrit1_lt_zCrit hξ1
  have hzc2 := zCrit_lt_zCrit2_of_gt_xi2 hξ
  have hmono := strictMonoOn_psiBranch2Deriv hξ1
  have hanti := strictAntiOn_psiBranch3Deriv hξ1
  have h1 : critZ1 ξ < critZ11 ξ := by
    rw [critZ1_def, psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ1, critZ11_def]
    exact hmono ⟨le_rfl, (zCrit1_lt_zCrit2 hξ1).le⟩ ⟨hzc1.le, hzc2.le⟩ hzc1
  have h2 : critZ11 ξ < critZ2 ξ :=
    hmono ⟨hzc1.le, hzc2.le⟩ ⟨(zCrit1_lt_zCrit2 hξ1).le, le_rfl⟩ hzc2
  have h3 : critZ2 ξ < critZ21 ξ := by
    rw [critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ1, critZ21_def]
    exact hanti hzc2.le le_rfl hzc2
  have h4 : critZ21 ξ < 1 := (psiBranch3Deriv_mem_Ioo hξ1 hzc2.le).2
  exact ⟨(critZ_mem_Ioo (xi1_pos.trans hξ1)).1, critZ_lt_critZ1 hξ1, h1, h2, h3, h4⟩

/-- Strict log-threshold chain `H_c < H_{c1} < H_{c11} < H_{c2} < H_{c21} < 0` for `ξ > ξ₂`. -/
theorem critH_chain_of_gt_xi2 {ξ : ℝ} (hξ : xi2 < ξ) :
    critH ξ < critH1 ξ ∧ critH1 ξ < critH11 ξ ∧ critH11 ξ < critH2 ξ ∧
      critH2 ξ < critH21 ξ ∧ critH21 ξ < 0 := by
  have hc := critZ_chain_of_gt_xi2 hξ
  have hz1 : 0 < critZ1 ξ := hc.1.trans hc.2.1
  have hz11 : 0 < critZ11 ξ := hz1.trans hc.2.2.1
  have hz2 : 0 < critZ2 ξ := hz11.trans hc.2.2.2.1
  have hz21 : 0 < critZ21 ξ := hz2.trans hc.2.2.2.2.1
  exact ⟨Real.log_lt_log hc.1 hc.2.1, Real.log_lt_log hz1 hc.2.2.1,
    Real.log_lt_log hz11 hc.2.2.2.1, Real.log_lt_log hz2 hc.2.2.2.2.1,
    Real.log_neg hz21 hc.2.2.2.2.2⟩

/-- Global bijection of `B₁'(ξ, ·) : ℝ → (0, 1)` for `0 < ξ ≤ ξ₁`. -/
theorem existsUnique_psiBranch1Deriv_of_le_xi1 {ξ Z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hZ : Z ∈ Ioo 0 1) : ∃! z : ℝ, psiBranch1Deriv ξ z = Z := by
  have hanti := strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1
  obtain ⟨b, hb⟩ := ((tendsto_psiBranch1Deriv_atTop hξ0).eventually (gt_mem_nhds hZ.1)).exists
  obtain ⟨a, ha⟩ :=
    ((tendsto_psiBranch1Deriv_atBot_of_le_xi1 hξ0 hξ1).eventually (lt_mem_nhds hZ.2)).exists
  have hab : a < b := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hanti hlt]
  obtain ⟨z, _, hz⟩ := intermediate_value_Ioo' hab.le
    (continuous_psiBranch1Deriv_of_le_xi1 hξ0 hξ1).continuousOn ⟨hb, ha⟩
  exact ⟨z, hz, fun y hy ↦ hanti.injective (hy.trans hz.symm)⟩

/-- Bijection of `B₁'(ξ, ·) : [z_{c1}(ξ), +∞) → (0, Z_{c1}(ξ)]` for `ξ > ξ₁`. -/
theorem existsUnique_psiBranch1Deriv_of_gt_xi1 {ξ Z : ℝ} (hξ : xi1 < ξ)
    (hZ : Z ∈ Ioc 0 (critZ1 ξ)) : ∃! z ∈ Ici (zCrit1 ξ), psiBranch1Deriv ξ z = Z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hanti := strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ
  rcases eq_or_lt_of_le hZ.2 with rfl | hlt
  · exact ⟨zCrit1 ξ, ⟨le_rfl, (critZ1_def ξ).symm⟩, fun y hy ↦ hanti.injOn hy.1 le_rfl hy.2⟩
  · obtain ⟨b, hb1, hb2⟩ := (((tendsto_psiBranch1Deriv_atTop hξ0).eventually
      (gt_mem_nhds hZ.1)).and (eventually_gt_atTop (zCrit1 ξ))).exists
    have hmem : Z ∈ Ioo (psiBranch1Deriv ξ b) (psiBranch1Deriv ξ (zCrit1 ξ)) :=
      ⟨hb1, by rwa [← critZ1_def]⟩
    obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Ioo' hb2.le
      ((continuousOn_psiBranch1Deriv_of_gt_xi1 hξ).mono fun _ hx ↦ (mem_Icc.mp hx).1) hmem
    exact ⟨z, ⟨hz_mem.1.le, hz⟩,
      fun y hy ↦ hanti.injOn hy.1 hz_mem.1.le (hy.2.trans hz.symm)⟩

/-- Bijection of `B₂'(ξ, ·) : (z_{c1}(ξ), z_{c2}(ξ)] → (Z_{c1}(ξ), Z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem existsUnique_psiBranch2Deriv {ξ Z : ℝ} (hξ : xi1 < ξ)
    (hZ : Z ∈ Ioc (critZ1 ξ) (critZ2 ξ)) :
    ∃! z ∈ Ioc (zCrit1 ξ) (zCrit2 ξ), psiBranch2Deriv ξ z = Z := by
  have hmono := strictMonoOn_psiBranch2Deriv hξ
  have hz12 : zCrit1 ξ < zCrit2 ξ := zCrit1_lt_zCrit2 hξ
  rcases eq_or_lt_of_le hZ.2 with rfl | hlt
  · exact ⟨zCrit2 ξ, ⟨⟨hz12, le_rfl⟩, (critZ2_def ξ).symm⟩,
      fun y hy ↦ hmono.injOn ⟨hy.1.1.le, hy.1.2⟩ ⟨hz12.le, le_rfl⟩ hy.2⟩
  · have hzc1_eq : psiBranch2Deriv ξ (zCrit1 ξ) = critZ1 ξ := by
      rw [← psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ, critZ1_def]
    have hmem : Z ∈ Ioo (psiBranch2Deriv ξ (zCrit1 ξ)) (psiBranch2Deriv ξ (zCrit2 ξ)) :=
      ⟨by rw [hzc1_eq]; exact hZ.1, by rw [← critZ2_def]; exact hlt⟩
    obtain ⟨z, hz_mem, hz⟩ :=
      intermediate_value_Ioo hz12.le (continuousOn_psiBranch2Deriv hξ) hmem
    exact ⟨z, ⟨⟨hz_mem.1, hz_mem.2.le⟩, hz⟩,
      fun y hy ↦ hmono.injOn ⟨hy.1.1.le, hy.1.2⟩ ⟨hz_mem.1.le, hz_mem.2.le⟩ (hy.2.trans hz.symm)⟩

/-- Bijection of `B₃'(ξ, ·) : (-∞, z_{c2}(ξ)) → (Z_{c2}(ξ), 1)` for `ξ > ξ₁`. -/
theorem existsUnique_psiBranch3Deriv {ξ Z : ℝ} (hξ : xi1 < ξ)
    (hZ : Z ∈ Ioo (critZ2 ξ) 1) :
    ∃! z ∈ Iio (zCrit2 ξ), psiBranch3Deriv ξ z = Z := by
  have hanti := strictAntiOn_psiBranch3Deriv hξ
  obtain ⟨a, ha1, ha2⟩ := (((tendsto_psiBranch3Deriv_atBot_of_gt_xi1 hξ).eventually
    (lt_mem_nhds hZ.2)).and (eventually_lt_atBot (zCrit2 ξ))).exists
  have hzc2_eq : psiBranch3Deriv ξ (zCrit2 ξ) = critZ2 ξ := by
    rw [← psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ, critZ2_def]
  have hmem : Z ∈ Ioo (psiBranch3Deriv ξ (zCrit2 ξ)) (psiBranch3Deriv ξ a) :=
    ⟨by rw [hzc2_eq]; exact hZ.1, ha1⟩
  obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Ioo' ha2.le
    ((continuousOn_psiBranch3Deriv hξ).mono fun _ hx ↦ (mem_Icc.mp hx).2) hmem
  exact ⟨z, ⟨hz_mem.2, hz⟩,
    fun y hy ↦ hanti.injOn (mem_Iio.mp hy.1).le hz_mem.2.le (hy.2.trans hz.symm)⟩

end Papers.arxiv_2307_15041
end

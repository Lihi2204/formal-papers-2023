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

public import Papers.arxiv_2307_15041.LegendreTables

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Convexity Transition, Optimal Cumulant `Ψ_opt(z)`, and Equal-Area Maxwell Law

This module extends `Papers.«arxiv-2307.15041».LegendreTables` to formalize Section III.A
(Eq. (13)), Section III.B (Eq. (15)), Section V.E, and Appendix A.3 (Eqs. (A11)–(A15)) of
`arXiv:2307.15041v1` under standard Lean axioms:

1. **Convexity vs. non-convexity transition at `ξ₁ = √8`**:
   `strictConvexOn_phiHatCont_of_le_xi1` (strict convexity of `Φ̂_ξ` on `(0, 1)` for `0 ≤ ξ ≤ ξ₁`),
   piecewise convexity/concavity (`strictConvexOn_phiHatCont_left`,
   `strictConcaveOn_phiHatCont_middle`, `strictConvexOn_phiHatCont_right`), and strict
   non-convexity `not_convexOn_phiHatCont_of_gt_xi1` for `ξ > ξ₁`, together with nonnegativity and
   the unique global minimum `Φ̂_ξ(Z_typ) = 0` at `Z_typ = (1 / 2) Erfc(ξ / 2)`.
2. **Optimal cumulant `Ψ_opt(z)` and Legendre duality**:
   `psiOpt`, `rwPsiOpt`, single-branch identification for `0 ≤ ξ ≤ ξ₁`, three-branch extrema
   stability (`Z₁`, `Z₃` strict local minima; `Z₂` strict local maximum), and the exact minimum
   formula `Ψ_opt(z) = min (B₁(z)) (B₃(z)) = min_{j=1,2,3} [Φ̂_ξ(Z_j) + z Z_j]` (Eqs. (A11),
   (A13)).
3. **First-order phase transition at `z*(ξ)` and equal-area law**:
   `zStar`, branch switching across `z*(ξ)`, left/right derivative jump `B₁'(z*) < B₃'(z*)`,
   non-differentiability `not_differentiableAt_psiOpt_zStar`, the equal-area Maxwell law
   `equal_area_law`, and the Beta random-walk transition at `z^{*,RW} = (α / √2) z*(ξ)`.

## Main declarations

* `Papers.«arxiv-2307.15041».strictConvexOn_phiHatCont_of_le_xi1`,
  `Papers.«arxiv-2307.15041».strictConcaveOn_phiHatCont_middle`,
  `Papers.«arxiv-2307.15041».not_convexOn_phiHatCont_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».phiHatCont_pos`, `Papers.«arxiv-2307.15041».phiHatCont_eq_zero_iff`:
  convexity transition and nonnegativity of `Φ̂_ξ`.
* `Papers.«arxiv-2307.15041».psiOpt`, `Papers.«arxiv-2307.15041».rwPsiOpt`,
  `Papers.«arxiv-2307.15041».psiOpt_of_le_xi1`,
  `Papers.«arxiv-2307.15041».psiOpt_of_gt_xi1_mem_Icc`,
  `Papers.«arxiv-2307.15041».rwPsiOpt_eq_inf_legendre`,
  `Papers.«arxiv-2307.15041».concaveOn_psiOpt`: optimal Legendre cumulant and concavity.
* `Papers.«arxiv-2307.15041».zStar`, `Papers.«arxiv-2307.15041».psiOpt_of_gt_xi1_le_zStar`,
  `Papers.«arxiv-2307.15041».psiOpt_of_gt_xi1_zStar_le`,
  `Papers.«arxiv-2307.15041».not_differentiableAt_psiOpt_zStar`,
  `Papers.«arxiv-2307.15041».equal_area_law`: first-order phase transition and equal-area law.

## Source correspondence

* Section III.A, L251–254 (Eq. (13)) and Section III.B, L272–274 (Eq. (15)):
  `psiOpt`, `rwPsiOpt`, `rwPsiOpt_eq_inf_legendre`.
* Section V.E, L829–836 & Appendix A.3, L1340–1381 (Eqs. (A11)–(A15), Fig. 10 inset):
  all remaining declarations.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Convexity / Non-Convexity Transition and Typical Minimum of `Φ̂_ξ(Z)` -/

/-- Strict convexity of `Φ̂_ξ` on `(0, 1)` for `0 ≤ ξ ≤ ξ₁`. -/
theorem strictConvexOn_phiHatCont_of_le_xi1 {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ xi1) :
    StrictConvexOn ℝ (Ioo 0 1) (phiHatCont ξ) := by
  refine ((strictAntiOn_invZCont_of_le_xi1 hξ0 hξ1).neg.mono interior_subset |>.congr
    fun Z hZ ↦ ?_).strictConvexOn_of_deriv (convex_Ioo 0 1) (continuousOn_phiHatCont hξ0)
  rw [interior_Ioo] at hZ
  exact (hasDerivAt_phiHatCont hξ0 hZ).deriv.symm

/-- Strict convexity of `Φ̂_ξ^RW` on `(0, 1)` for `α > 0` and `0 ≤ ξ ≤ ξ₁`. -/
theorem strictConvexOn_rwPhiHatCont_of_le_xi1 {α ξ : ℝ} (hα : 0 < α) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ xi1) : StrictConvexOn ℝ (Ioo 0 1) (rwPhiHatCont α ξ) := by
  refine ⟨convex_Ioo 0 1, fun Z₁ hZ₁ Z₂ hZ₂ hne a b ha hb hab ↦ ?_⟩
  have hc : 0 < α / Real.sqrt 2 := div_pos hα (Real.sqrt_pos.mpr zero_lt_two)
  have hs := (strictConvexOn_phiHatCont_of_le_xi1 hξ0 hξ1).2 hZ₁ hZ₂ hne ha hb hab
  rw [rwPhiHatCont_def, rwPhiHatCont_def, rwPhiHatCont_def]
  simp only [smul_eq_mul] at hs ⊢
  nlinarith

/-- Strict convexity of `Φ̂_ξ` on the left branch `(0, Z_{c1}(ξ)]` for `ξ > ξ₁`. -/
theorem strictConvexOn_phiHatCont_left {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictConvexOn ℝ (Ioc 0 (critZ1 ξ)) (phiHatCont ξ) := by
  have hξ0 : 0 ≤ ξ := (xi1_pos.trans hξ).le
  have hc := critZ_chain_of_gt_xi1 hξ
  have hsub : Ioc 0 (critZ1 ξ) ⊆ Ioo 0 1 :=
    fun _ hZ ↦ ⟨hZ.1, hZ.2.trans_lt (hc.2.2.1.trans hc.2.2.2)⟩
  exact (((strictAntiOn_invZCont_left hξ).neg.mono interior_subset).congr fun Z hZ ↦
    (hasDerivAt_phiHatCont hξ0 (hsub (interior_subset hZ))).deriv.symm).strictConvexOn_of_deriv
    (convex_Ioc 0 (critZ1 ξ)) ((continuousOn_phiHatCont hξ0).mono hsub)

/-- Strict concavity of `Φ̂_ξ` on the unstable middle branch `[Z_{c1}(ξ), Z_{c2}(ξ)]` for
`ξ > ξ₁`. -/
theorem strictConcaveOn_phiHatCont_middle {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictConcaveOn ℝ (Icc (critZ1 ξ) (critZ2 ξ)) (phiHatCont ξ) := by
  have hξ0 : 0 ≤ ξ := (xi1_pos.trans hξ).le
  have hc := critZ_chain_of_gt_xi1 hξ
  have hsub : Icc (critZ1 ξ) (critZ2 ξ) ⊆ Ioo 0 1 :=
    fun _ hZ ↦ ⟨(hc.1.trans hc.2.1).trans_le hZ.1, hZ.2.trans_lt hc.2.2.2⟩
  exact (((strictMonoOn_invZCont_middle hξ).neg.mono interior_subset).congr fun Z hZ ↦
    (hasDerivAt_phiHatCont hξ0 (hsub (interior_subset hZ))).deriv.symm).strictConcaveOn_of_deriv
    (convex_Icc _ _) ((continuousOn_phiHatCont hξ0).mono hsub)

/-- Strict convexity of `Φ̂_ξ` on the right branch `[Z_{c2}(ξ), 1)` for `ξ > ξ₁`. -/
theorem strictConvexOn_phiHatCont_right {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictConvexOn ℝ (Ico (critZ2 ξ) 1) (phiHatCont ξ) := by
  have hξ0 : 0 ≤ ξ := (xi1_pos.trans hξ).le
  have hc := critZ_chain_of_gt_xi1 hξ
  have hsub : Ico (critZ2 ξ) 1 ⊆ Ioo 0 1 :=
    fun _ hZ ↦ ⟨(hc.1.trans (hc.2.1.trans hc.2.2.1)).trans_le hZ.1, hZ.2⟩
  exact (((strictAntiOn_invZCont_right hξ).neg.mono interior_subset).congr fun Z hZ ↦
    (hasDerivAt_phiHatCont hξ0 (hsub (interior_subset hZ))).deriv.symm).strictConvexOn_of_deriv
    (convex_Ico _ _) ((continuousOn_phiHatCont hξ0).mono hsub)

/-- Non-convexity of `Φ̂_ξ` on `(0, 1)` for all `ξ > ξ₁ = √8`. -/
theorem not_convexOn_phiHatCont_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ¬ ConvexOn ℝ (Ioo 0 1) (phiHatCont ξ) := by
  intro hconv
  have hc := critZ_chain_of_gt_xi1 hξ
  have hZ1_Ioo : critZ1 ξ ∈ Ioo 0 1 := ⟨hc.1.trans hc.2.1, hc.2.2.1.trans hc.2.2.2⟩
  have hZ2_Ioo : critZ2 ξ ∈ Ioo 0 1 := ⟨(hc.1.trans hc.2.1).trans hc.2.2.1, hc.2.2.2⟩
  have hle := hconv.2 hZ1_Ioo hZ2_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlt := (strictConcaveOn_phiHatCont_middle hξ).2
    ⟨le_rfl, hc.2.2.1.le⟩ ⟨hc.2.2.1.le, le_rfl⟩ hc.2.2.1.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  linarith

/-- Non-convexity of `Φ̂_ξ^RW` on `(0, 1)` for `α > 0` and `ξ > ξ₁ = √8`. -/
theorem not_convexOn_rwPhiHatCont_of_gt_xi1 {α ξ : ℝ} (hα : 0 < α) (hξ : xi1 < ξ) :
    ¬ ConvexOn ℝ (Ioo 0 1) (rwPhiHatCont α ξ) := by
  intro hconv
  apply not_convexOn_phiHatCont_of_gt_xi1 hξ
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < α / Real.sqrt 2 := div_pos hα (Real.sqrt_pos.mpr zero_lt_two)
  have hle := hconv.2 hx hy ha hb hab
  rw [rwPhiHatCont_def, rwPhiHatCont_def, rwPhiHatCont_def] at hle
  simp only [smul_eq_mul] at hle ⊢
  nlinarith

private lemma psiBranch1_deriv_zero_mem_Ioo {ξ : ℝ} (hξ : 0 ≤ ξ) :
    psiBranch1Deriv ξ 0 ∈ Ioo 0 1 := by
  rcases eq_or_lt_of_le hξ with rfl | hpos
  · rw [psiBranch1Deriv_zero_param]; exact deriv_psiMainBranch_zero_mem_Ioo 0
  · rcases le_or_gt ξ xi1 with hξ1 | hξ1
    · exact psiBranch1Deriv_mem_Ioo_of_le_xi1 hpos hξ1 0
    · exact psiBranch1Deriv_mem_Ioo_of_gt_xi1 hξ1 (zCrit1_neg hξ1).le

/-- Vanishing of `Φ̂_ξ` at the typical value `Z_typ = (1 / 2) Erfc(ξ / 2)` for `ξ ≥ 0`. -/
theorem phiHatCont_typical {ξ : ℝ} (hξ : 0 ≤ ξ) :
    phiHatCont ξ (TauCeti.Real.erfc (ξ / 2) / 2) = 0 := by
  rw [← psiBranch1Deriv_zero hξ]
  rcases eq_or_lt_of_le hξ with rfl | hpos
  · rw [psiBranch1Deriv_zero_param,
      phiHatCont_zero_param (deriv_psiMainBranch_zero_mem_Ioo 0), phiHatZero_deriv_eq 0,
      psiMainBranch_zero, zero_mul, sub_zero]
  · rcases le_or_gt ξ xi1 with hξ1 | hξ1
    · rw [phiHatCont_psiBranch1_of_le_xi1 hpos hξ1 0, psiBranch1_zero hξ, zero_mul, sub_zero]
    · rw [phiHatCont_psiBranch1_of_gt_xi1 hξ1 (zCrit1_neg hξ1).le, psiBranch1_zero hξ, zero_mul,
        sub_zero]

private lemma strictAnti_of_neg_deriv_on_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ Z ∈ Ioo a b, HasDerivAt f (f' Z) Z)
    (hf' : ∀ Z ∈ Ioo a b, f' Z < 0) : StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) hc fun Z hZ ↦ by
    rw [interior_Icc] at hZ
    rw [(hd Z hZ).deriv]
    exact hf' Z hZ

private lemma strictMono_of_pos_deriv_on_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ Z ∈ Ioo a b, HasDerivAt f (f' Z) Z)
    (hf' : ∀ Z ∈ Ioo a b, 0 < f' Z) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun Z hZ ↦ by
    rw [interior_Icc] at hZ
    rw [(hd Z hZ).deriv]
    exact hf' Z hZ

private lemma invZCont_zero_at_typical {ξ : ℝ} (hξ : 0 ≤ ξ) :
    invZCont ξ (TauCeti.Real.erfc (ξ / 2) / 2) = 0 := by
  rw [← psiBranch1Deriv_zero hξ]
  rcases eq_or_lt_of_le hξ with rfl | hpos
  · rw [invZCont_zero_param, psiBranch1Deriv_zero_param]
    exact branchInv0_eq (deriv_psiMainBranch_zero_mem_Ioo 0) rfl
  · rcases le_or_gt ξ xi1 with hξ1 | hξ1
    · rw [invZCont_of_le_xi1 hpos hξ1]
      exact branchInv1Le_eq hpos hξ1 rfl
    · have hZtyp_lt : psiBranch1Deriv ξ 0 < critZ1 ξ := by
        rw [critZ1_def]
        exact strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ1 le_rfl (zCrit1_neg hξ1).le (zCrit1_neg hξ1)
      rw [invZCont_of_gt_xi1_left hξ1 hZtyp_lt.le]
      exact branchInv1Gt_eq hξ1 (zCrit1_neg hξ1).le rfl

private lemma invZCont_pos_of_lt_typical {ξ Z : ℝ} (hξ : 0 ≤ ξ) (hZ0 : 0 < Z)
    (hZ : Z < TauCeti.Real.erfc (ξ / 2) / 2) : 0 < invZCont ξ Z := by
  have hZtyp : TauCeti.Real.erfc (ξ / 2) / 2 ∈ Ioo 0 1 := by
    rw [← psiBranch1Deriv_zero hξ]; exact psiBranch1_deriv_zero_mem_Ioo hξ
  rw [← invZCont_zero_at_typical hξ]
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · exact strictAntiOn_invZCont_of_le_xi1 hξ hξ1 ⟨hZ0, hZ.trans hZtyp.2⟩ hZtyp hZ
  · have hZtyp_lt : TauCeti.Real.erfc (ξ / 2) / 2 < critZ1 ξ := by
      rw [← psiBranch1Deriv_zero hξ, critZ1_def]
      exact strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ1 le_rfl (zCrit1_neg hξ1).le (zCrit1_neg hξ1)
    exact strictAntiOn_invZCont_left hξ1 ⟨hZ0, (hZ.trans hZtyp_lt).le⟩
      ⟨hZtyp.1, hZtyp_lt.le⟩ hZ

private lemma invZCont_neg_of_typical_lt {ξ Z : ℝ} (hξ : 0 ≤ ξ)
    (hZ : TauCeti.Real.erfc (ξ / 2) / 2 < Z) (hZ1 : Z < 1) : invZCont ξ Z < 0 := by
  have hZtyp : TauCeti.Real.erfc (ξ / 2) / 2 ∈ Ioo 0 1 := by
    rw [← psiBranch1Deriv_zero hξ]; exact psiBranch1_deriv_zero_mem_Ioo hξ
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · rw [← invZCont_zero_at_typical hξ]
    exact strictAntiOn_invZCont_of_le_xi1 hξ hξ1 hZtyp ⟨hZtyp.1.trans hZ, hZ1⟩ hZ
  · rcases le_or_gt Z (critZ1 ξ) with hle1 | hgt1
    · rw [← invZCont_zero_at_typical hξ]
      exact strictAntiOn_invZCont_left hξ1 ⟨hZtyp.1, (hZ.trans_le hle1).le⟩ ⟨hZtyp.1.trans hZ, hle1⟩
        hZ
    · rcases le_or_gt Z (critZ2 ξ) with hle2 | hgt2
      · rw [invZCont_of_gt_xi1_middle hξ1 hgt1 hle2]
        exact (branchInv2_spec hξ1 ⟨hgt1, hle2⟩).1.2.trans_lt (zCrit2_neg hξ1)
      · rw [invZCont_of_gt_xi1_right hξ1 hgt2]
        exact (mem_Iio.mp (branchInv3_spec hξ1 ⟨hgt2, hZ1⟩).1).trans (zCrit2_neg hξ1)

/-- Strict positivity `Φ̂_ξ(Z) > 0` away from `Z_typ = (1 / 2) Erfc(ξ / 2)` for all `ξ ≥ 0`. -/
theorem phiHatCont_pos {ξ Z : ℝ} (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1)
    (hne : Z ≠ TauCeti.Real.erfc (ξ / 2) / 2) : 0 < phiHatCont ξ Z := by
  set Ztyp : ℝ := TauCeti.Real.erfc (ξ / 2) / 2
  have hZtyp : Ztyp ∈ Ioo 0 1 := by
    dsimp only [Ztyp]; rw [← psiBranch1Deriv_zero hξ]; exact psiBranch1_deriv_zero_mem_Ioo hξ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc Z Ztyp ⊆ Ioo 0 1 := fun _ hx ↦ ⟨hZ.1.trans_le hx.1, hx.2.trans_lt hZtyp.2⟩
    have hanti := strictAnti_of_neg_deriv_on_Icc ((continuousOn_phiHatCont hξ).mono hsub)
      (fun x hx ↦ hasDerivAt_phiHatCont hξ (hsub (Ioo_subset_Icc_self hx)))
      fun x hx ↦ neg_neg_of_pos (invZCont_pos_of_lt_typical hξ (hZ.1.trans hx.1) hx.2)
    have h0 := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    rwa [phiHatCont_typical hξ] at h0
  · have hsub : Icc Ztyp Z ⊆ Ioo 0 1 := fun _ hx ↦ ⟨hZtyp.1.trans_le hx.1, hx.2.trans_lt hZ.2⟩
    have hmono := strictMono_of_pos_deriv_on_Icc ((continuousOn_phiHatCont hξ).mono hsub)
      (fun x hx ↦ hasDerivAt_phiHatCont hξ (hsub (Ioo_subset_Icc_self hx)))
      fun x hx ↦ neg_pos.mpr (invZCont_neg_of_typical_lt hξ hx.1 (hx.2.trans hZ.2))
    have h0 := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    rwa [phiHatCont_typical hξ] at h0

/-- Nonnegativity `0 ≤ Φ̂_ξ(Z)` on `(0, 1)` for all `ξ ≥ 0`. -/
theorem phiHatCont_nonneg {ξ Z : ℝ} (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1) : 0 ≤ phiHatCont ξ Z := by
  by_cases h : Z = TauCeti.Real.erfc (ξ / 2) / 2
  · rw [h, phiHatCont_typical hξ]
  · exact (phiHatCont_pos hξ hZ h).le

/-- Exact zero locus `Φ̂_ξ(Z) = 0 ↔ Z = (1 / 2) Erfc(ξ / 2)` on `(0, 1)` for all `ξ ≥ 0`. -/
theorem phiHatCont_eq_zero_iff {ξ Z : ℝ} (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1) :
    phiHatCont ξ Z = 0 ↔ Z = TauCeti.Real.erfc (ξ / 2) / 2 :=
  ⟨fun h0 ↦ by by_contra hne; linarith [phiHatCont_pos hξ hZ hne],
    fun h ↦ h ▸ phiHatCont_typical hξ⟩

/-- Nonnegativity `0 ≤ Φ_ξ(H)` for `ξ ≥ 0` and `H < 0`. -/
theorem phiCont_nonneg {ξ H : ℝ} (hξ : 0 ≤ ξ) (hH : H < 0) : 0 ≤ phiCont ξ H := by
  rw [phiCont_def]
  exact phiHatCont_nonneg hξ ⟨Real.exp_pos H, Real.exp_lt_one_iff.mpr hH⟩

/-- Nonnegativity `0 ≤ Φ̂_ξ^RW(Z)` for `α ≥ 0`, `ξ ≥ 0`, and `Z ∈ (0, 1)`. -/
theorem rwPhiHatCont_nonneg {α ξ Z : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1) :
    0 ≤ rwPhiHatCont α ξ Z := by
  rw [rwPhiHatCont_def]
  exact mul_nonneg (div_nonneg hα (Real.sqrt_nonneg 2)) (phiHatCont_nonneg hξ hZ)

/-- Vanishing of `Φ̂_ξ^RW` at the typical value `Z_typ = (1 / 2) Erfc(ξ / 2)` for `ξ ≥ 0`. -/
theorem rwPhiHatCont_typical (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    rwPhiHatCont α ξ (TauCeti.Real.erfc (ξ / 2) / 2) = 0 := by
  rw [rwPhiHatCont_def, phiHatCont_typical hξ, mul_zero]

/-! ### 2. Optimal Cumulant `Ψ_opt(z)`, Tilted Extrema, and Branch Classification -/

/-- Optimal continuum cumulant generating function
`Ψ_opt(ξ, z) = inf_{Z ∈ (0, 1)} (Φ̂_ξ(Z) + z Z)`. -/
def psiOpt (ξ z : ℝ) : ℝ :=
  sInf {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1}

/-- Definitional unfolding of `psiOpt`. -/
theorem psiOpt_def (ξ z : ℝ) : psiOpt ξ z = sInf {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1} := by
  unfold psiOpt; rfl

/-- Optimal Beta random-walk cumulant generating function `Ψ_opt^RW(α, ξ, z)`. -/
def rwPsiOpt (α ξ z : ℝ) : ℝ :=
  rwCumulantOfContinuum α (psiOpt ξ) z

/-- Definitional unfolding of `rwPsiOpt`. -/
theorem rwPsiOpt_def (α ξ z : ℝ) :
    rwPsiOpt α ξ z = (α / Real.sqrt 2) * psiOpt ξ (z * Real.sqrt 2 / α) := by
  unfold rwPsiOpt; rw [rwCumulantOfContinuum_def]

private lemma tilted_hasDerivAt {ξ z Z : ℝ} (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ phiHatCont ξ x + z * x) (z - invZCont ξ Z) Z :=
  ((hasDerivAt_phiHatCont hξ hZ).add ((hasDerivAt_id Z).const_mul z)).congr_deriv (by ring)

private lemma tilted_continuousOn {ξ z : ℝ} (hξ : 0 ≤ ξ) :
    ContinuousOn (fun x ↦ phiHatCont ξ x + z * x) (Ioo 0 1) :=
  (continuousOn_phiHatCont hξ).add (continuousOn_const.mul continuousOn_id)

private lemma tilted_strictAnti_left {ξ z Z₀ : ℝ} (hξ : 0 ≤ ξ) (hZ₀ : Z₀ ∈ Ioo 0 1)
    (hderiv_neg : ∀ Z ∈ Ioo 0 Z₀, invZCont ξ Z > z) :
    ∀ Z ∈ Ioo 0 Z₀, phiHatCont ξ Z₀ + z * Z₀ < phiHatCont ξ Z + z * Z := by
  intro Z hZ
  have hsub : Icc Z Z₀ ⊆ Ioo 0 1 := fun _ hx ↦ ⟨hZ.1.trans_le hx.1, hx.2.trans_lt hZ₀.2⟩
  have ha := strictAnti_of_neg_deriv_on_Icc ((tilted_continuousOn hξ).mono hsub)
    (fun x hx ↦ tilted_hasDerivAt hξ (hsub (Ioo_subset_Icc_self hx)))
    fun x hx ↦ sub_neg.mpr (hderiv_neg x ⟨hZ.1.trans hx.1, hx.2⟩)
  exact ha ⟨le_rfl, hZ.2.le⟩ ⟨hZ.2.le, le_rfl⟩ hZ.2

private lemma tilted_strictMono_right {ξ z Z₀ : ℝ} (hξ : 0 ≤ ξ) (hZ₀ : Z₀ ∈ Ioo 0 1)
    (hderiv_pos : ∀ Z ∈ Ioo Z₀ 1, invZCont ξ Z < z) :
    ∀ Z ∈ Ioo Z₀ 1, phiHatCont ξ Z₀ + z * Z₀ < phiHatCont ξ Z + z * Z := by
  intro Z hZ
  have hsub : Icc Z₀ Z ⊆ Ioo 0 1 := fun _ hx ↦ ⟨hZ₀.1.trans_le hx.1, hx.2.trans_lt hZ.2⟩
  have hm := strictMono_of_pos_deriv_on_Icc ((tilted_continuousOn hξ).mono hsub)
    (fun x hx ↦ tilted_hasDerivAt hξ (hsub (Ioo_subset_Icc_self hx)))
    fun x hx ↦ sub_pos.mpr (hderiv_pos x ⟨hx.1, hx.2.trans hZ.2⟩)
  exact hm ⟨le_rfl, hZ.1.le⟩ ⟨hZ.1.le, le_rfl⟩ hZ.1

private lemma tilted_strictAnti_Icc {ξ z a b : ℝ} (hξ : 0 ≤ ξ) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hderiv_neg : ∀ Z ∈ Ioo a b, invZCont ξ Z > z) :
    StrictAntiOn (fun x ↦ phiHatCont ξ x + z * x) (Icc a b) := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun _ hx ↦ ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  exact strictAnti_of_neg_deriv_on_Icc ((tilted_continuousOn hξ).mono hsub)
    (fun x hx ↦ tilted_hasDerivAt hξ (hsub (Ioo_subset_Icc_self hx)))
    fun x hx ↦ sub_neg.mpr (hderiv_neg x hx)

private lemma tilted_strictMono_Icc {ξ z a b : ℝ} (hξ : 0 ≤ ξ) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hderiv_pos : ∀ Z ∈ Ioo a b, invZCont ξ Z < z) :
    StrictMonoOn (fun x ↦ phiHatCont ξ x + z * x) (Icc a b) := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun _ hx ↦ ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  exact strictMono_of_pos_deriv_on_Icc ((tilted_continuousOn hξ).mono hsub)
    (fun x hx ↦ tilted_hasDerivAt hξ (hsub (Ioo_subset_Icc_self hx)))
    fun x hx ↦ sub_pos.mpr (hderiv_pos x hx)

private lemma tilted_min_le_xi1 {ξ z : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ xi1) :
    ∃ Z₀ ∈ Ioo 0 1,
      (∀ Z ∈ Ioo 0 1, Z ≠ Z₀ → phiHatCont ξ Z₀ + z * Z₀ < phiHatCont ξ Z + z * Z) ∧
        phiHatCont ξ Z₀ + z * Z₀ = psiBranch1 ξ z := by
  rcases eq_or_lt_of_le hξ0 with rfl | hpos
  · set Z₀ := deriv (psiMainBranch 0) z
    have hZ₀ : Z₀ ∈ Ioo 0 1 := deriv_psiMainBranch_zero_mem_Ioo z
    have hinv : invZCont 0 Z₀ = z := by
      rw [invZCont_zero_param]; exact branchInv0_eq hZ₀ rfl
    refine ⟨Z₀, hZ₀, fun Z hZ hne ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact tilted_strictAnti_left le_rfl hZ₀ (fun x hx ↦ by
          rw [← hinv]; exact strictAntiOn_invZCont_of_le_xi1 le_rfl hξ1
            ⟨hx.1, hx.2.trans hZ₀.2⟩ hZ₀ hx.2) Z ⟨hZ.1, hlt⟩
      · exact tilted_strictMono_right le_rfl hZ₀ (fun x hx ↦ by
          rw [← hinv]; exact strictAntiOn_invZCont_of_le_xi1 le_rfl hξ1
            hZ₀ ⟨hZ₀.1.trans hx.1, hx.2⟩ hx.1) Z ⟨hgt, hZ.2⟩
    · rw [phiHatCont_zero_param hZ₀, phiHatZero_deriv_eq z, psiBranch1_zero_param]; ring
  · set Z₀ := psiBranch1Deriv ξ z
    have hZ₀ : Z₀ ∈ Ioo 0 1 := psiBranch1Deriv_mem_Ioo_of_le_xi1 hpos hξ1 z
    have hinv : invZCont ξ Z₀ = z := by
      rw [invZCont_of_le_xi1 hpos hξ1]; exact branchInv1Le_eq hpos hξ1 rfl
    refine ⟨Z₀, hZ₀, fun Z hZ hne ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact tilted_strictAnti_left hpos.le hZ₀ (fun x hx ↦ by
          rw [← hinv]; exact strictAntiOn_invZCont_of_le_xi1 hpos.le hξ1
            ⟨hx.1, hx.2.trans hZ₀.2⟩ hZ₀ hx.2) Z ⟨hZ.1, hlt⟩
      · exact tilted_strictMono_right hpos.le hZ₀ (fun x hx ↦ by
          rw [← hinv]; exact strictAntiOn_invZCont_of_le_xi1 hpos.le hξ1
            hZ₀ ⟨hZ₀.1.trans hx.1, hx.2⟩ hx.1) Z ⟨hgt, hZ.2⟩
    · rw [phiHatCont_psiBranch1_of_le_xi1 hpos hξ1 z]; ring

/-- Subcritical identity `Ψ_opt(ξ, z) = B₁(ξ, z)` for `0 ≤ ξ ≤ ξ₁`. -/
theorem psiOpt_of_le_xi1 {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ xi1) (z : ℝ) :
    psiOpt ξ z = psiBranch1 ξ z := by
  obtain ⟨Z₀, hZ₀, hmin, hval⟩ := tilted_min_le_xi1 hξ0 hξ1 (z := z)
  rw [psiOpt_def, ← hval]
  have hle : ∀ y ∈ {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1}, phiHatCont ξ Z₀ + z * Z₀ ≤ y := by
    rintro _ ⟨Z, hZ, rfl⟩
    by_cases h : Z = Z₀
    · rw [h]
    · exact (hmin Z hZ h).le
  exact le_antisymm (csInf_le ⟨_, hle⟩ ⟨Z₀, hZ₀, rfl⟩) (le_csInf ⟨_, Z₀, hZ₀, rfl⟩ hle)

/-- Subcritical zero-position identity `Ψ_opt(0, z) = Ψ_0(z)`. -/
theorem psiOpt_zero_param (z : ℝ) : psiOpt 0 z = psiMainBranch 0 z := by
  rw [psiOpt_of_le_xi1 le_rfl xi1_pos.le z, psiBranch1_zero_param]

/-- **Universal concavity of `Ψ_opt(ξ, ·)`** on `ℝ` for every `ξ ≥ 0`. -/
theorem concaveOn_psiOpt {ξ : ℝ} (hξ : 0 ≤ ξ) : ConcaveOn ℝ univ (psiOpt ξ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hbdd : ∀ z : ℝ, BddBelow {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1} := fun z ↦ by
    refine ⟨min (-max |z| 0) 0, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    have hphi := phiHatCont_nonneg hξ hZ
    have hmul : -|z| ≤ z * Z := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]; nlinarith [hZ.1]
      · rw [abs_of_nonpos hz]; nlinarith [hZ.2]
    linarith [min_le_left (-max |z| 0) 0, le_max_left |z| 0]
  have hne : ∀ z : ℝ, {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1}.Nonempty :=
    fun z ↦ ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [psiOpt_def, psiOpt_def, psiOpt_def]
  simp only [smul_eq_mul]
  refine le_csInf (hne _) ?_
  rintro _ ⟨Z, hZ, rfl⟩
  have h1 : psiOpt ξ z₁ ≤ phiHatCont ξ Z + z₁ * Z := csInf_le (hbdd z₁) ⟨Z, hZ, rfl⟩
  have h2 : psiOpt ξ z₂ ≤ phiHatCont ξ Z + z₂ * Z := csInf_le (hbdd z₂) ⟨Z, hZ, rfl⟩
  rw [psiOpt_def] at h1 h2
  have hid : phiHatCont ξ Z + (a * z₁ + b * z₂) * Z =
      a * (phiHatCont ξ Z + z₁ * Z) + b * (phiHatCont ξ Z + z₂ * Z) := by
    linear_combination (phiHatCont ξ Z) * hab.symm
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma invZCont_lt_of_gt_xi1_Ioo {ξ Z : ℝ} (hξ : xi1 < ξ)
    (hZ1 : critZ1 ξ < Z) (hZ2 : Z < 1) (hne : Z ≠ critZ2 ξ) : invZCont ξ Z < zCrit2 ξ := by
  rcases le_or_gt Z (critZ2 ξ) with hle | hgt
  · have hlt : Z < critZ2 ξ := lt_of_le_of_ne hle hne
    rw [← invZCont_critZ2 hξ]
    have hc := critZ_chain_of_gt_xi1 hξ
    exact strictMonoOn_invZCont_middle hξ ⟨hZ1.le, hle⟩ ⟨hc.2.2.1.le, le_rfl⟩ hlt
  · rw [← invZCont_critZ2 hξ]
    exact strictAntiOn_invZCont_right hξ ⟨le_rfl, (critZ_chain_of_gt_xi1 hξ).2.2.2⟩
      ⟨hgt.le, hZ2⟩ hgt

private lemma zCrit1_lt_invZCont_of_gt_xi1_Ioo {ξ Z : ℝ} (hξ : xi1 < ξ)
    (hZ0 : 0 < Z) (hZ2 : Z < critZ2 ξ) (hne : Z ≠ critZ1 ξ) : zCrit1 ξ < invZCont ξ Z := by
  rcases le_or_gt Z (critZ1 ξ) with hle | hgt
  · have hlt : Z < critZ1 ξ := lt_of_le_of_ne hle hne
    rw [← invZCont_critZ1 hξ]
    exact strictAntiOn_invZCont_left hξ ⟨hZ0, hle⟩ ⟨(critZ_chain_of_gt_xi1 hξ).1.trans
      (critZ_chain_of_gt_xi1 hξ).2.1, le_rfl⟩ hlt
  · rw [← invZCont_critZ1 hξ]
    exact strictMonoOn_invZCont_middle hξ ⟨le_rfl, (critZ_chain_of_gt_xi1 hξ).2.2.1.le⟩
      ⟨hgt.le, hZ2.le⟩ hgt

private lemma tilted_min_gt_xi1_ge_zCrit2 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zCrit2 ξ ≤ z) :
    ∃ Z₁ ∈ Ioo 0 1,
      (∀ Z ∈ Ioo 0 1, Z ≠ Z₁ → phiHatCont ξ Z₁ + z * Z₁ < phiHatCont ξ Z + z * Z) ∧
        phiHatCont ξ Z₁ + z * Z₁ = psiBranch1 ξ z := by
  have hξ0 : 0 ≤ ξ := (xi1_pos.trans hξ).le
  have hc := critZ_chain_of_gt_xi1 hξ
  have hZ1_mem : critZ1 ξ ∈ Ioo 0 1 := ⟨hc.1.trans hc.2.1, hc.2.2.1.trans hc.2.2.2⟩
  have hZ2_mem : critZ2 ξ ∈ Ioo 0 1 := ⟨(hc.1.trans hc.2.1).trans hc.2.2.1, hc.2.2.2⟩
  set Z₁ := psiBranch1Deriv ξ z
  have hz1 : zCrit1 ξ < z := (zCrit1_lt_zCrit2 hξ).trans_le hz
  have hZ₁_mem : Z₁ ∈ Ioo 0 1 := psiBranch1Deriv_mem_Ioo_of_gt_xi1 hξ hz1.le
  have hZ₁_lt : Z₁ < critZ1 ξ := by
    rw [critZ1_def]; exact strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ le_rfl hz1.le hz1
  have hinv1 : invZCont ξ Z₁ = z := by
    rw [invZCont_of_gt_xi1_left hξ hZ₁_lt.le]; exact branchInv1Gt_eq hξ hz1.le rfl
  have hmono_mid : StrictMonoOn (fun x ↦ phiHatCont ξ x + z * x) (Icc (critZ1 ξ) (critZ2 ξ)) :=
    tilted_strictMono_Icc hξ0 hZ1_mem hZ2_mem fun x hx ↦
      (invZCont_lt_of_gt_xi1_Ioo hξ hx.1 (hx.2.trans hc.2.2.2) hx.2.ne).trans_le hz
  have hm_top : StrictMonoOn (fun x ↦ phiHatCont ξ x + z * x) (Icc Z₁ (critZ1 ξ)) :=
    tilted_strictMono_Icc hξ0 hZ₁_mem hZ1_mem fun x hx ↦ by
      rw [← hinv1]
      exact strictAntiOn_invZCont_left hξ ⟨hZ₁_mem.1, hZ₁_lt.le⟩
        ⟨hZ₁_mem.1.trans hx.1, hx.2.le⟩ hx.1
  refine ⟨Z₁, hZ₁_mem, fun Z hZ hne ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact tilted_strictAnti_left hξ0 hZ₁_mem (fun x hx ↦ by
        rw [← hinv1]
        exact strictAntiOn_invZCont_left hξ ⟨hx.1, hx.2.le.trans hZ₁_lt.le⟩
          ⟨hZ₁_mem.1, hZ₁_lt.le⟩ hx.2) Z ⟨hZ.1, hlt⟩
    · rcases le_or_gt Z (critZ1 ξ) with hle1 | hgt1
      · exact hm_top ⟨le_rfl, hZ₁_lt.le⟩ ⟨hgt.le, hle1⟩ hgt
      · have h1 := hm_top ⟨le_rfl, hZ₁_lt.le⟩ ⟨hZ₁_lt.le, le_rfl⟩ hZ₁_lt
        rcases le_or_gt Z (critZ2 ξ) with hle2 | hgt2
        · exact h1.trans (hmono_mid ⟨le_rfl, hc.2.2.1.le⟩ ⟨hgt1.le, hle2⟩ hgt1)
        · have h2 := hmono_mid ⟨le_rfl, hc.2.2.1.le⟩ ⟨hc.2.2.1.le, le_rfl⟩ hc.2.2.1
          have h3 := tilted_strictMono_right hξ0 hZ2_mem (fun x hx ↦ by
            have hx1 : critZ1 ξ < x := hc.2.2.1.trans hx.1
            exact (invZCont_lt_of_gt_xi1_Ioo hξ hx1 hx.2 hx.1.ne').trans_le hz)
            Z ⟨hgt2, hZ.2⟩
          exact (h1.trans h2).trans h3
  · rw [phiHatCont_psiBranch1_of_gt_xi1 hξ hz1.le]; ring

private lemma tilted_min_gt_xi1_le_zCrit1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit1 ξ) :
    ∃ Z₃ ∈ Ioo 0 1,
      (∀ Z ∈ Ioo 0 1, Z ≠ Z₃ → phiHatCont ξ Z₃ + z * Z₃ < phiHatCont ξ Z + z * Z) ∧
        phiHatCont ξ Z₃ + z * Z₃ = psiBranch3 ξ z := by
  have hξ0 : 0 ≤ ξ := (xi1_pos.trans hξ).le
  have hc := critZ_chain_of_gt_xi1 hξ
  have hZ1_mem : critZ1 ξ ∈ Ioo 0 1 := ⟨hc.1.trans hc.2.1, hc.2.2.1.trans hc.2.2.2⟩
  have hZ2_mem : critZ2 ξ ∈ Ioo 0 1 := ⟨(hc.1.trans hc.2.1).trans hc.2.2.1, hc.2.2.2⟩
  set Z₃ := psiBranch3Deriv ξ z
  have hz2 : z < zCrit2 ξ := hz.trans_lt (zCrit1_lt_zCrit2 hξ)
  have hZ₃_mem : Z₃ ∈ Ioo 0 1 := psiBranch3Deriv_mem_Ioo hξ hz2.le
  have hZ₃_gt : critZ2 ξ < Z₃ := by
    rw [critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
    exact strictAntiOn_psiBranch3Deriv hξ hz2.le le_rfl hz2
  have hinv3 : invZCont ξ Z₃ = z := by
    rw [invZCont_of_gt_xi1_right hξ hZ₃_gt]; exact branchInv3_eq hξ hz2 rfl
  have hanti_mid : StrictAntiOn (fun x ↦ phiHatCont ξ x + z * x) (Icc (critZ1 ξ) (critZ2 ξ)) :=
    tilted_strictAnti_Icc hξ0 hZ1_mem hZ2_mem fun x hx ↦
      hz.trans_lt (zCrit1_lt_invZCont_of_gt_xi1_Ioo hξ ((hc.1.trans hc.2.1).trans hx.1)
        hx.2 hx.1.ne')
  have ha_bot : StrictAntiOn (fun x ↦ phiHatCont ξ x + z * x) (Icc (critZ2 ξ) Z₃) :=
    tilted_strictAnti_Icc hξ0 hZ2_mem hZ₃_mem fun x hx ↦ by
      rw [← hinv3]
      exact strictAntiOn_invZCont_right hξ ⟨hx.1.le, hx.2.trans hZ₃_mem.2⟩
        ⟨hZ₃_gt.le, hZ₃_mem.2⟩ hx.2
  refine ⟨Z₃, hZ₃_mem, fun Z hZ hne ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt (critZ2 ξ) Z with hle2 | hlt2
      · exact ha_bot ⟨hle2, hlt.le⟩ ⟨hZ₃_gt.le, le_rfl⟩ hlt
      · have h3 := ha_bot ⟨le_rfl, hZ₃_gt.le⟩ ⟨hZ₃_gt.le, le_rfl⟩ hZ₃_gt
        rcases le_or_gt (critZ1 ξ) Z with hle1 | hlt1
        · exact (hanti_mid ⟨hle1, hlt2.le⟩ ⟨hc.2.2.1.le, le_rfl⟩ hlt2).trans' h3
        · have h2 := hanti_mid ⟨le_rfl, hc.2.2.1.le⟩ ⟨hc.2.2.1.le, le_rfl⟩ hc.2.2.1
          have h1 := tilted_strictAnti_left hξ0 hZ1_mem (fun x hx ↦ hz.trans_lt
            (zCrit1_lt_invZCont_of_gt_xi1_Ioo hξ hx.1 (hx.2.trans hc.2.2.1) hx.2.ne))
            Z ⟨hZ.1, hlt1⟩
          exact (h3.trans h2).trans h1
    · exact tilted_strictMono_right hξ0 hZ₃_mem (fun x hx ↦ by
        rw [← hinv3]
        exact strictAntiOn_invZCont_right hξ ⟨hZ₃_gt.le, hZ₃_mem.2⟩
          ⟨(hZ₃_gt.trans hx.1).le, hx.2⟩ hx.1)
        Z ⟨hgt, hZ.2⟩
  · rw [phiHatCont_psiBranch3 hξ hz2.le]; ring

/-- For `ξ > ξ₁` and `z ≥ z_{c2}(ξ)`, `Ψ_opt(ξ, z) = B₁(ξ, z)`. -/
theorem psiOpt_of_gt_xi1_ge_zCrit2 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zCrit2 ξ ≤ z) :
    psiOpt ξ z = psiBranch1 ξ z := by
  obtain ⟨Z₁, hZ₁, hmin, hval⟩ := tilted_min_gt_xi1_ge_zCrit2 hξ hz
  rw [psiOpt_def, ← hval]
  have hle : ∀ y ∈ {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1}, phiHatCont ξ Z₁ + z * Z₁ ≤ y := by
    rintro _ ⟨Z, hZ, rfl⟩
    by_cases h : Z = Z₁
    · rw [h]
    · exact (hmin Z hZ h).le
  exact le_antisymm (csInf_le ⟨_, hle⟩ ⟨Z₁, hZ₁, rfl⟩) (le_csInf ⟨_, Z₁, hZ₁, rfl⟩ hle)

/-- For `ξ > ξ₁` and `z ≤ z_{c1}(ξ)`, `Ψ_opt(ξ, z) = B₃(ξ, z)`. -/
theorem psiOpt_of_gt_xi1_le_zCrit1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit1 ξ) :
    psiOpt ξ z = psiBranch3 ξ z := by
  obtain ⟨Z₃, hZ₃, hmin, hval⟩ := tilted_min_gt_xi1_le_zCrit1 hξ hz
  rw [psiOpt_def, ← hval]
  have hle : ∀ y ∈ {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1}, phiHatCont ξ Z₃ + z * Z₃ ≤ y := by
    rintro _ ⟨Z, hZ, rfl⟩
    by_cases h : Z = Z₃
    · rw [h]
    · exact (hmin Z hZ h).le
  exact le_antisymm (csInf_le ⟨_, hle⟩ ⟨Z₃, hZ₃, rfl⟩) (le_csInf ⟨_, Z₃, hZ₃, rfl⟩ hle)

/-- Three-extrema stability: for `ξ > ξ₁` and `z ∈ (z_{c1}(ξ), z_{c2}(ξ))`, `Z₁ = B₁'(ξ, z)`,
`Z₂ = B₂'(ξ, z)`, and `Z₃ = B₃'(ξ, z)` are the three critical points of `F_z(Z) = Φ̂_ξ(Z) + z Z`,
with `Z₁`, `Z₃` strict local minima ("stable") and `Z₂` a strict local maximum ("unstable"). -/
theorem tilted_three_extrema_of_Ioo {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    let Z₁ := psiBranch1Deriv ξ z
    let Z₂ := psiBranch2Deriv ξ z
    let Z₃ := psiBranch3Deriv ξ z
    Z₁ ∈ Ioo 0 (critZ1 ξ) ∧ Z₂ ∈ Ioo (critZ1 ξ) (critZ2 ξ) ∧ Z₃ ∈ Ioo (critZ2 ξ) 1 ∧
      HasDerivAt (fun Z ↦ phiHatCont ξ Z + z * Z) 0 Z₁ ∧
      HasDerivAt (fun Z ↦ phiHatCont ξ Z + z * Z) 0 Z₂ ∧
      HasDerivAt (fun Z ↦ phiHatCont ξ Z + z * Z) 0 Z₃ ∧
      (∀ Z ∈ Ioo 0 Z₂, Z ≠ Z₁ → phiHatCont ξ Z₁ + z * Z₁ < phiHatCont ξ Z + z * Z) ∧
      (∀ Z ∈ Ioo Z₁ Z₃, Z ≠ Z₂ → phiHatCont ξ Z + z * Z < phiHatCont ξ Z₂ + z * Z₂) ∧
      (∀ Z ∈ Ioo Z₂ 1, Z ≠ Z₃ → phiHatCont ξ Z₃ + z * Z₃ < phiHatCont ξ Z + z * Z) := by
  have hξ0 : 0 ≤ ξ := (xi1_pos.trans hξ).le
  have hc := critZ_chain_of_gt_xi1 hξ
  have hZ1_mem : critZ1 ξ ∈ Ioo 0 1 := ⟨hc.1.trans hc.2.1, hc.2.2.1.trans hc.2.2.2⟩
  have hZ2_mem : critZ2 ξ ∈ Ioo 0 1 := ⟨(hc.1.trans hc.2.1).trans hc.2.2.1, hc.2.2.2⟩
  set Z₁ := psiBranch1Deriv ξ z
  set Z₂ := psiBranch2Deriv ξ z
  set Z₃ := psiBranch3Deriv ξ z
  have hZ₁ : Z₁ ∈ Ioo 0 (critZ1 ξ) :=
    ⟨(psiBranch1Deriv_mem_Ioo_of_gt_xi1 hξ hz1.le).1,
      by rw [critZ1_def]; exact strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ le_rfl hz1.le hz1⟩
  have hZ₂ : Z₂ ∈ Ioo (critZ1 ξ) (critZ2 ξ) :=
    ⟨by rw [critZ1_def, psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ]
        exact strictMonoOn_psiBranch2Deriv hξ ⟨le_rfl, (zCrit1_lt_zCrit2 hξ).le⟩
          ⟨hz1.le, hz2.le⟩ hz1,
      by rw [critZ2_def]
         exact strictMonoOn_psiBranch2Deriv hξ ⟨hz1.le, hz2.le⟩
           ⟨(zCrit1_lt_zCrit2 hξ).le, le_rfl⟩ hz2⟩
  have hZ₃ : Z₃ ∈ Ioo (critZ2 ξ) 1 :=
    ⟨by rw [critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
        exact strictAntiOn_psiBranch3Deriv hξ hz2.le le_rfl hz2,
      (psiBranch3Deriv_mem_Ioo hξ hz2.le).2⟩
  have hZ₁_Ioo : Z₁ ∈ Ioo 0 1 := ⟨hZ₁.1, hZ₁.2.trans (hc.2.2.1.trans hc.2.2.2)⟩
  have hZ₂_Ioo : Z₂ ∈ Ioo 0 1 := ⟨(hc.1.trans hc.2.1).trans hZ₂.1, hZ₂.2.trans hc.2.2.2⟩
  have hZ₃_Ioo : Z₃ ∈ Ioo 0 1 :=
    ⟨(hc.1.trans (hc.2.1.trans hc.2.2.1)).trans hZ₃.1, hZ₃.2⟩
  have hinv1 : invZCont ξ Z₁ = z := by
    rw [invZCont_of_gt_xi1_left hξ hZ₁.2.le]; exact branchInv1Gt_eq hξ hz1.le rfl
  have hinv2 : invZCont ξ Z₂ = z := by
    rw [invZCont_of_gt_xi1_middle hξ hZ₂.1 hZ₂.2.le]; exact branchInv2_eq hξ ⟨hz1, hz2.le⟩ rfl
  have hinv3 : invZCont ξ Z₃ = z := by
    rw [invZCont_of_gt_xi1_right hξ hZ₃.1]; exact branchInv3_eq hξ hz2 rfl
  have hmid_lt : ∀ x ∈ Ioo (critZ1 ξ) Z₂, invZCont ξ x < z := fun x hx ↦ by
    rw [← hinv2]
    exact strictMonoOn_invZCont_middle hξ ⟨hx.1.le, hx.2.le.trans hZ₂.2.le⟩
      ⟨hZ₂.1.le, hZ₂.2.le⟩ hx.2
  have hmid_gt : ∀ x ∈ Ioo Z₂ (critZ2 ξ), z < invZCont ξ x := fun x hx ↦ by
    rw [← hinv2]
    exact strictMonoOn_invZCont_middle hξ ⟨hZ₂.1.le, hZ₂.2.le⟩
      ⟨hZ₂.1.le.trans hx.1.le, hx.2.le⟩ hx.1
  have hleft_lt : ∀ x ∈ Ioo Z₁ (critZ1 ξ), invZCont ξ x < z := fun x hx ↦ by
    rw [← hinv1]
    exact strictAntiOn_invZCont_left hξ ⟨hZ₁.1, hZ₁.2.le⟩
      ⟨hZ₁.1.trans hx.1, hx.2.le⟩ hx.1
  have hright_gt : ∀ x ∈ Ioo (critZ2 ξ) Z₃, z < invZCont ξ x := fun x hx ↦ by
    rw [← hinv3]
    exact strictAntiOn_invZCont_right hξ ⟨hx.1.le, hx.2.trans hZ₃.2⟩
      ⟨hZ₃.1.le, hZ₃.2⟩ hx.2
  have hm_L1 := tilted_strictMono_Icc hξ0 hZ₁_Ioo hZ1_mem hleft_lt
  have hm_L2 := tilted_strictMono_Icc hξ0 hZ1_mem hZ₂_Ioo hmid_lt
  have ha_R1 := tilted_strictAnti_Icc hξ0 hZ₂_Ioo hZ2_mem hmid_gt
  have ha_R2 := tilted_strictAnti_Icc hξ0 hZ2_mem hZ₃_Ioo hright_gt
  refine ⟨hZ₁, hZ₂, hZ₃,
    by simpa [hinv1] using tilted_hasDerivAt (z := z) hξ0 hZ₁_Ioo,
    by simpa [hinv2] using tilted_hasDerivAt (z := z) hξ0 hZ₂_Ioo,
    by simpa [hinv3] using tilted_hasDerivAt (z := z) hξ0 hZ₃_Ioo,
    fun Z hZ hne ↦ ?_, fun Z hZ hne ↦ ?_, fun Z hZ hne ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact tilted_strictAnti_left hξ0 hZ₁_Ioo (fun x hx ↦ by
        rw [← hinv1]
        exact strictAntiOn_invZCont_left hξ ⟨hx.1, hx.2.le.trans hZ₁.2.le⟩
          ⟨hZ₁.1, hZ₁.2.le⟩ hx.2) Z ⟨hZ.1, hlt⟩
    · rcases le_or_gt Z (critZ1 ξ) with hle1 | hgt1
      · exact hm_L1 ⟨le_rfl, hZ₁.2.le⟩ ⟨hgt.le, hle1⟩ hgt
      · exact (hm_L1 ⟨le_rfl, hZ₁.2.le⟩ ⟨hZ₁.2.le, le_rfl⟩ hZ₁.2).trans
          (hm_L2 ⟨le_rfl, hZ₂.1.le⟩ ⟨hgt1.le, hZ.2.le⟩ hgt1)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt (critZ1 ξ) Z with hle1 | hlt1
      · exact hm_L2 ⟨hle1, hlt.le⟩ ⟨hZ₂.1.le, le_rfl⟩ hlt
      · exact (hm_L1 ⟨hZ.1.le, hlt1.le⟩ ⟨hZ₁.2.le, le_rfl⟩ hlt1).trans
          (hm_L2 ⟨le_rfl, hZ₂.1.le⟩ ⟨hZ₂.1.le, le_rfl⟩ hZ₂.1)
    · rcases le_or_gt Z (critZ2 ξ) with hle2 | hgt2
      · exact ha_R1 ⟨le_rfl, hZ₂.2.le⟩ ⟨hgt.le, hle2⟩ hgt
      · exact (ha_R1 ⟨le_rfl, hZ₂.2.le⟩ ⟨hZ₂.2.le, le_rfl⟩ hZ₂.2).trans'
          (ha_R2 ⟨le_rfl, hZ₃.1.le⟩ ⟨hgt2.le, hZ.2.le⟩ hgt2)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt (critZ2 ξ) Z with hle2 | hlt2
      · exact ha_R2 ⟨hle2, hlt.le⟩ ⟨hZ₃.1.le, le_rfl⟩ hlt
      · exact (ha_R1 ⟨hZ.1.le, hlt2.le⟩ ⟨hZ₂.2.le, le_rfl⟩ hlt2).trans'
          (ha_R2 ⟨le_rfl, hZ₃.1.le⟩ ⟨hZ₃.1.le, le_rfl⟩ hZ₃.1)
    · exact tilted_strictMono_right hξ0 hZ₃_Ioo (fun x hx ↦ by
        rw [← hinv3]
        exact strictAntiOn_invZCont_right hξ ⟨hZ₃.1.le, hZ₃.2⟩
          ⟨(hZ₃.1.trans hx.1).le, hx.2⟩ hx.1)
        Z ⟨hgt, hZ.2⟩

/-- Optimal cumulant identity on the hysteresis interval: for `ξ > ξ₁` and
`z ∈ [z_{c1}(ξ), z_{c2}(ξ)]`,
`Ψ_opt(ξ, z) = min (B₁(ξ, z)) (B₃(ξ, z)) = min_{j=1,2,3} [Φ̂_ξ(Z_j) + z Z_j]`. -/
theorem psiOpt_of_gt_xi1_mem_Icc {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz2 : z ≤ zCrit2 ξ) :
    psiOpt ξ z = min (psiBranch1 ξ z) (psiBranch3 ξ z) ∧
      min (psiBranch1 ξ z) (psiBranch3 ξ z) =
        min (min (phiHatCont ξ (psiBranch1Deriv ξ z) + z * psiBranch1Deriv ξ z)
          (phiHatCont ξ (psiBranch2Deriv ξ z) + z * psiBranch2Deriv ξ z))
          (phiHatCont ξ (psiBranch3Deriv ξ z) + z * psiBranch3Deriv ξ z) := by
  have h1 : phiHatCont ξ (psiBranch1Deriv ξ z) + z * psiBranch1Deriv ξ z = psiBranch1 ξ z := by
    rw [phiHatCont_psiBranch1_of_gt_xi1 hξ hz1]; ring
  have h2 : phiHatCont ξ (psiBranch2Deriv ξ z) + z * psiBranch2Deriv ξ z = psiBranch2 ξ z := by
    rw [phiHatCont_psiBranch2 hξ hz1 hz2]; ring
  have h3 : phiHatCont ξ (psiBranch3Deriv ξ z) + z * psiBranch3Deriv ξ z = psiBranch3 ξ z := by
    rw [phiHatCont_psiBranch3 hξ hz2]; ring
  have hmin_eq : min (psiBranch1 ξ z) (psiBranch3 ξ z) =
      min (min (psiBranch1 ξ z) (psiBranch2 ξ z)) (psiBranch3 ξ z) := by
    rcases eq_or_lt_of_le hz1 with rfl | hz1'
    · rw [psiBranch1_eq_psiBranch2_zCrit1 hξ, min_self]
    · rcases eq_or_lt_of_le hz2 with rfl | hz2'
      · rw [psiBranch2_eq_psiBranch3_zCrit2 hξ, min_assoc, min_self]
      · have hd12 : psiBranch1 ξ z < psiBranch2 ξ z := by
          have hd := deltaBranch1_lt_deltaBranch2 hξ hz1' hz2
          rcases le_or_gt z (zCrit ξ) with hzc | hzc
          · rw [psiBranch1_of_le_zCrit (xi1_pos.trans hξ) hzc,
              psiBranch2_of_le_zCrit (xi1_pos.trans hξ) hzc]; linarith
          · rw [psiBranch1_of_ge_zCrit (xi1_pos.trans hξ) hzc.le,
              psiBranch2_of_ge_zCrit hzc.le]; linarith
        rw [min_eq_left hd12.le]
  rw [h1, h2, h3, ← hmin_eq]
  refine ⟨?_, rfl⟩
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · rw [psiOpt_of_gt_xi1_le_zCrit1 hξ le_rfl]
    have hlt := deltaBranch3_lt_deltaBranch2 hξ le_rfl (zCrit1_lt_zCrit2 hξ)
    rw [← deltaBranch1_eq_deltaBranch2_zCrit1 hξ] at hlt
    have h31 : psiBranch3 ξ (zCrit1 ξ) ≤ psiBranch1 ξ (zCrit1 ξ) := by
      have hsub := psiBranch3_sub_psiBranch1 (xi1_pos.trans hξ) (z := zCrit1 ξ)
      linarith
    exact (min_eq_right h31).symm
  · rcases eq_or_lt_of_le hz2 with rfl | hz2'
    · rw [psiOpt_of_gt_xi1_ge_zCrit2 hξ le_rfl]
      have hlt := deltaBranch1_lt_deltaBranch2 hξ (zCrit1_lt_zCrit2 hξ) le_rfl
      rw [deltaBranch2_eq_deltaBranch3_zCrit2 hξ] at hlt
      have h13 : psiBranch1 ξ (zCrit2 ξ) ≤ psiBranch3 ξ (zCrit2 ξ) := by
        have hsub := psiBranch3_sub_psiBranch1 (xi1_pos.trans hξ) (z := zCrit2 ξ)
        linarith
      exact (min_eq_left h13).symm
    · obtain ⟨_, _, _, _, _, _, hloc1, _, hloc3⟩ := tilted_three_extrema_of_Ioo hξ hz1' hz2'
      set Z₁ := psiBranch1Deriv ξ z
      set Z₂ := psiBranch2Deriv ξ z
      set Z₃ := psiBranch3Deriv ξ z
      have hZ₁_Ioo := psiBranch1Deriv_mem_Ioo_of_gt_xi1 hξ hz1
      have hZ₂_Ioo := psiBranch2Deriv_mem_Ioo hξ hz1 hz2
      have hZ₃_Ioo := psiBranch3Deriv_mem_Ioo hξ hz2
      have hlb : ∀ Z ∈ Ioo 0 1, min (psiBranch1 ξ z) (psiBranch3 ξ z) ≤
          phiHatCont ξ Z + z * Z := fun Z hZ ↦ by
        rcases lt_trichotomy Z Z₂ with hlt2 | rfl | hgt2
        · by_cases hZ1_eq : Z = Z₁
          · rw [hZ1_eq, h1]; exact min_le_left _ _
          · exact (min_le_left _ _).trans (h1 ▸ (hloc1 Z ⟨hZ.1, hlt2⟩ hZ1_eq).le)
        · rw [h2]
          have h12 : psiBranch1 ξ z ≤ psiBranch2 ξ z := by
            have hd := deltaBranch1_lt_deltaBranch2 hξ hz1' hz2
            rcases le_or_gt z (zCrit ξ) with hzc | hzc
            · rw [psiBranch1_of_le_zCrit (xi1_pos.trans hξ) hzc,
                psiBranch2_of_le_zCrit (xi1_pos.trans hξ) hzc]; linarith
            · rw [psiBranch1_of_ge_zCrit (xi1_pos.trans hξ) hzc.le,
                psiBranch2_of_ge_zCrit hzc.le]; linarith
          exact (min_le_left _ _).trans h12
        · by_cases hZ3_eq : Z = Z₃
          · rw [hZ3_eq, h3]; exact min_le_right _ _
          · exact (min_le_right _ _).trans (h3 ▸ (hloc3 Z ⟨hgt2, hZ.2⟩ hZ3_eq).le)
      have hle_set : ∀ y ∈ {phiHatCont ξ Z + z * Z | Z ∈ Ioo 0 1},
          min (psiBranch1 ξ z) (psiBranch3 ξ z) ≤ y := by
        rintro _ ⟨Z, hZ, rfl⟩; exact hlb Z hZ
      rw [psiOpt_def]
      refine le_antisymm (le_min ?_ ?_) (le_csInf ⟨_, Z₁, hZ₁_Ioo, rfl⟩ hle_set)
      · rw [← h1]; exact csInf_le ⟨_, hle_set⟩ ⟨Z₁, hZ₁_Ioo, rfl⟩
      · rw [← h3]; exact csInf_le ⟨_, hle_set⟩ ⟨Z₃, hZ₃_Ioo, rfl⟩

/-- Beta random-walk Legendre duality for all `ξ ≥ 0`: for `α > 0`, `ξ ≥ 0`,
`Ψ_opt^RW(α, ξ, z) = inf_{Z ∈ (0, 1)} (Φ̂_ξ^RW(Z) + z Z)`. -/
theorem rwPsiOpt_eq_inf_legendre {α ξ : ℝ} (hα : 0 < α) (hξ : 0 ≤ ξ) (z : ℝ) :
    rwPsiOpt α ξ z = sInf {rwPhiHatCont α ξ Z + z * Z | Z ∈ Ioo 0 1} := by
  let c : ℝ := α / Real.sqrt 2
  have hc_pos : 0 < c := div_pos hα (Real.sqrt_pos.mpr zero_lt_two)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpt : ∀ Z : ℝ, rwPhiHatCont α ξ Z + z * Z =
      c * (phiHatCont ξ Z + (z * Real.sqrt 2 / α) * Z) := fun Z ↦ by
    rw [rwPhiHatCont_def]; dsimp only [c]; field_simp [hα.ne', hsq2_ne]
  have hset : {rwPhiHatCont α ξ Z + z * Z | Z ∈ Ioo 0 1} =
      (fun y ↦ c * y) '' {phiHatCont ξ Z + (z * Real.sqrt 2 / α) * Z | Z ∈ Ioo 0 1} := by
    ext y; constructor
    · rintro ⟨Z, hZ, rfl⟩; exact ⟨_, ⟨Z, hZ, rfl⟩, (hpt Z).symm⟩
    · rintro ⟨w, ⟨Z, hZ, rfl⟩, rfl⟩; exact ⟨Z, hZ, hpt Z⟩
  have hne : {phiHatCont ξ Z + (z * Real.sqrt 2 / α) * Z | Z ∈ Ioo 0 1}.Nonempty :=
    ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  let z' : ℝ := z * Real.sqrt 2 / α
  have hbdd : BddBelow {phiHatCont ξ Z + z' * Z | Z ∈ Ioo 0 1} := by
    refine ⟨min (-max |z'| 0) 0, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    have hphi := phiHatCont_nonneg hξ hZ
    have hmul : -|z'| ≤ z' * Z := by
      rcases le_total 0 z' with hz | hz
      · rw [abs_of_nonneg hz]; nlinarith [hZ.1]
      · rw [abs_of_nonpos hz]; nlinarith [hZ.2]
    linarith [min_le_left (-max |z'| 0) 0, le_max_left |z'| 0]
  rw [rwPsiOpt_def, psiOpt_def, hset]
  exact Monotone.map_csInf_of_continuousAt
    (f := fun y ↦ c * y) (continuous_const.mul continuous_id).continuousAt
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc_pos.le) hne hbdd

/-! ### 3. First-Order Transition Fugacity `z*(ξ)`, Derivative Jump, and Equal-Area Law -/

/-- Critical transition fugacity `z*(ξ) ∈ (z_{c1}(ξ), z_{c2}(ξ))` solving `Δ₁(z*) = Δ₃(z*)`
for `ξ > ξ₁`. -/
def zStar (ξ : ℝ) : ℝ :=
  if h : xi1 < ξ then Classical.choose (existsUnique_deltaBranch1_eq_deltaBranch3 h) else 0

/-- Specification of `zStar`: for `ξ > ξ₁`, `z*(ξ) ∈ (z_{c1}(ξ), z_{c2}(ξ))` and
`Δ₁(z*(ξ)) = Δ₃(z*(ξ))`. -/
theorem zStar_spec {ξ : ℝ} (hξ : xi1 < ξ) :
    zStar ξ ∈ Ioo (zCrit1 ξ) (zCrit2 ξ) ∧ deltaBranch1 ξ (zStar ξ) = deltaBranch3 ξ (zStar ξ) := by
  unfold zStar; simp only [hξ, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_deltaBranch1_eq_deltaBranch3 hξ)).1

/-- Uniqueness of `z*(ξ)` on `(z_{c1}(ξ), z_{c2}(ξ))` via `Δ₁(z) = Δ₃(z)`. -/
theorem zStar_eq {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ∈ Ioo (zCrit1 ξ) (zCrit2 ξ))
    (heq : deltaBranch1 ξ z = deltaBranch3 ξ z) : z = zStar ξ :=
  (existsUnique_deltaBranch1_eq_deltaBranch3 hξ).unique ⟨hz, heq⟩ (zStar_spec hξ)

/-- Branch equality `B₁(ξ, z*(ξ)) = B₃(ξ, z*(ξ))` at the transition point for `ξ > ξ₁`. -/
theorem psiBranch1_eq_psiBranch3_zStar {ξ : ℝ} (hξ : xi1 < ξ) :
    psiBranch1 ξ (zStar ξ) = psiBranch3 ξ (zStar ξ) := by
  have hsub := psiBranch3_sub_psiBranch1 (xi1_pos.trans hξ) (z := zStar ξ)
  linarith [(zStar_spec hξ).2]

private lemma strictMonoOn_psiBranch3_sub_psiBranch1 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (fun z ↦ psiBranch3 ξ z - psiBranch1 ξ z) (Icc (zCrit1 ξ) (zCrit2 ξ)) := by
  have hc : ContinuousOn (fun z ↦ psiBranch3 ξ z - psiBranch1 ξ z) (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
    ((continuousOn_psiBranch3 hξ).mono Icc_subset_Iic_self).sub
      ((continuousOn_psiBranch1_of_gt_xi1 hξ).mono fun _ hz ↦ (mem_Icc.mp hz).1)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun z hz ↦ ?_
  rw [interior_Icc] at hz
  have hd : HasDerivAt (fun y ↦ psiBranch3 ξ y - psiBranch1 ξ y)
      (psiBranch3Deriv ξ z - psiBranch1Deriv ξ z) z :=
    (hasDerivAt_psiBranch3 hξ hz.2).sub (hasDerivAt_psiBranch1_of_gt_xi1 hξ hz.1)
  rw [hd.deriv]
  have hord := psiBranchDeriv_strictOrder hξ hz.1 hz.2
  linarith

/-- For `ξ > ξ₁` and `z ∈ [z_{c1}(ξ), z*(ξ))`, `B₃(ξ, z) < B₁(ξ, z)`. -/
theorem psiBranch3_lt_psiBranch1_of_lt_zStar {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz_lt : z < zStar ξ) : psiBranch3 ξ z < psiBranch1 ξ z := by
  have hs := zStar_spec hξ
  have hm := strictMonoOn_psiBranch3_sub_psiBranch1 hξ
    ⟨hz1, hz_lt.le.trans hs.1.2.le⟩ ⟨hs.1.1.le, hs.1.2.le⟩ hz_lt
  linarith [psiBranch1_eq_psiBranch3_zStar hξ]

/-- For `ξ > ξ₁` and `z ∈ (z*(ξ), z_{c2}(ξ)]`, `B₁(ξ, z) < B₃(ξ, z)`. -/
theorem psiBranch1_lt_psiBranch3_of_zStar_lt {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz_gt : zStar ξ < z) (hz2 : z ≤ zCrit2 ξ) : psiBranch1 ξ z < psiBranch3 ξ z := by
  have hs := zStar_spec hξ
  have hm := strictMonoOn_psiBranch3_sub_psiBranch1 hξ
    ⟨hs.1.1.le, hs.1.2.le⟩ ⟨hs.1.1.le.trans hz_gt.le, hz2⟩ hz_gt
  linarith [psiBranch1_eq_psiBranch3_zStar hξ]

/-- For `ξ > ξ₁` and `z ≤ z*(ξ)`, `Ψ_opt(ξ, z) = B₃(ξ, z)`. -/
theorem psiOpt_of_gt_xi1_le_zStar {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zStar ξ) :
    psiOpt ξ z = psiBranch3 ξ z := by
  rcases le_or_gt z (zCrit1 ξ) with hle1 | hgt1
  · exact psiOpt_of_gt_xi1_le_zCrit1 hξ hle1
  · have hz2 : z ≤ zCrit2 ξ := hz.trans (zStar_spec hξ).1.2.le
    rw [(psiOpt_of_gt_xi1_mem_Icc hξ hgt1.le hz2).1]
    rcases eq_or_lt_of_le hz with rfl | hlt
    · rw [psiBranch1_eq_psiBranch3_zStar hξ, min_self]
    · exact min_eq_right (psiBranch3_lt_psiBranch1_of_lt_zStar hξ hgt1.le hlt).le

/-- For `ξ > ξ₁` and `z*(ξ) ≤ z`, `Ψ_opt(ξ, z) = B₁(ξ, z)`. -/
theorem psiOpt_of_gt_xi1_zStar_le {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zStar ξ ≤ z) :
    psiOpt ξ z = psiBranch1 ξ z := by
  rcases le_or_gt (zCrit2 ξ) z with hge2 | hlt2
  · exact psiOpt_of_gt_xi1_ge_zCrit2 hξ hge2
  · have hz1 : zCrit1 ξ ≤ z := (zStar_spec hξ).1.1.le.trans hz
    rw [(psiOpt_of_gt_xi1_mem_Icc hξ hz1 hlt2.le).1]
    rcases eq_or_lt_of_le hz with rfl | hgt
    · rw [psiBranch1_eq_psiBranch3_zStar hξ, min_self]
    · exact min_eq_left (psiBranch1_lt_psiBranch3_of_zStar_lt hξ hgt hlt2.le).le

/-- Global continuity of `Ψ_opt(ξ, ·)` on `ℝ` for every `ξ ≥ 0`. -/
theorem continuous_psiOpt {ξ : ℝ} (hξ : 0 ≤ ξ) : Continuous (psiOpt ξ) := by
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · have heq : psiOpt ξ = psiBranch1 ξ := funext (psiOpt_of_le_xi1 hξ hξ1)
    rw [heq]
    rcases eq_or_lt_of_le hξ with rfl | hpos
    · simp only [show psiBranch1 0 = psiMainBranch 0 from funext psiBranch1_zero_param]
      exact continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_psiMainBranch_zero_param z).continuousAt
    · exact continuous_psiBranch1_of_le_xi1 hpos hξ1
  · rw [← continuousOn_univ, show (univ : Set ℝ) = Iic (zStar ξ) ∪ Ici (zStar ξ) by
      ext z; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total _ _]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact ((continuousOn_psiBranch3 hξ1).mono
        (Iic_subset_Iic.mpr (zStar_spec hξ1).1.2.le)).congr
        fun _ hz ↦ psiOpt_of_gt_xi1_le_zStar hξ1 hz
    · exact ((continuousOn_psiBranch1_of_gt_xi1 hξ1).mono
        (Ici_subset_Ici.mpr (zStar_spec hξ1).1.1.le)).congr
        fun _ hz ↦ psiOpt_of_gt_xi1_zStar_le hξ1 hz

/-- Differentiability `Ψ_opt'(ξ, z) = B₃'(ξ, z)` for `ξ > ξ₁` and `z < z*(ξ)`. -/
theorem hasDerivAt_psiOpt_of_lt_zStar {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zStar ξ) :
    HasDerivAt (psiOpt ξ) (psiBranch3Deriv ξ z) z :=
  (hasDerivAt_psiBranch3 hξ (hz.trans (zStar_spec hξ).1.2)).congr_of_eventuallyEq <|
    Filter.Eventually.mono (Iio_mem_nhds hz) fun _ hy ↦
      psiOpt_of_gt_xi1_le_zStar hξ (mem_Iio.mp hy).le

/-- Differentiability `Ψ_opt'(ξ, z) = B₁'(ξ, z)` for `ξ > ξ₁` and `z*(ξ) < z`. -/
theorem hasDerivAt_psiOpt_of_zStar_lt {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zStar ξ < z) :
    HasDerivAt (psiOpt ξ) (psiBranch1Deriv ξ z) z :=
  (hasDerivAt_psiBranch1_of_gt_xi1 hξ ((zStar_spec hξ).1.1.trans hz)).congr_of_eventuallyEq <|
    Filter.Eventually.mono (Ioi_mem_nhds hz) fun _ hy ↦
      psiOpt_of_gt_xi1_zStar_le hξ (mem_Ioi.mp hy).le

/-- Left derivative of `Ψ_opt(ξ, ·)` at `z*(ξ)` equals `B₃'(ξ, z*(ξ))` for `ξ > ξ₁`. -/
theorem hasDerivWithinAt_psiOpt_zStar_left {ξ : ℝ} (hξ : xi1 < ξ) :
    HasDerivWithinAt (psiOpt ξ) (psiBranch3Deriv ξ (zStar ξ)) (Iic (zStar ξ)) (zStar ξ) :=
  ((hasDerivAt_psiBranch3 hξ (zStar_spec hξ).1.2).hasDerivWithinAt).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun _ hz ↦ psiOpt_of_gt_xi1_le_zStar hξ hz)
    (psiOpt_of_gt_xi1_le_zStar hξ le_rfl)

/-- Right derivative of `Ψ_opt(ξ, ·)` at `z*(ξ)` equals `B₁'(ξ, z*(ξ))` for `ξ > ξ₁`. -/
theorem hasDerivWithinAt_psiOpt_zStar_right {ξ : ℝ} (hξ : xi1 < ξ) :
    HasDerivWithinAt (psiOpt ξ) (psiBranch1Deriv ξ (zStar ξ)) (Ici (zStar ξ)) (zStar ξ) :=
  ((hasDerivAt_psiBranch1_of_gt_xi1 hξ (zStar_spec hξ).1.1).hasDerivWithinAt).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun _ hz ↦ psiOpt_of_gt_xi1_zStar_le hξ hz)
    (psiOpt_of_gt_xi1_zStar_le hξ le_rfl)

/-- First-order phase transition at `z*(ξ)`: for `ξ > ξ₁ = √8`, `B₁'(ξ, z*) < B₃'(ξ, z*)`, so
`Ψ_opt(ξ, ·)` is not differentiable at `z*(ξ)`. -/
theorem not_differentiableAt_psiOpt_zStar {ξ : ℝ} (hξ : xi1 < ξ) :
    psiBranch1Deriv ξ (zStar ξ) < psiBranch3Deriv ξ (zStar ξ) ∧
      ¬ DifferentiableAt ℝ (psiOpt ξ) (zStar ξ) := by
  have hs := zStar_spec hξ
  have hord := psiBranchDeriv_strictOrder hξ hs.1.1 hs.1.2
  have hlt : psiBranch1Deriv ξ (zStar ξ) < psiBranch3Deriv ξ (zStar ξ) := hord.1.trans hord.2
  refine ⟨hlt, fun hdiff ↦ ?_⟩
  have hL := ((hasDerivWithinAt_psiOpt_zStar_left hξ).derivWithin
    (uniqueDiffOn_Iic (zStar ξ) _ le_rfl)).symm.trans
      (hdiff.derivWithin (uniqueDiffOn_Iic (zStar ξ) _ le_rfl))
  have hR := ((hasDerivWithinAt_psiOpt_zStar_right hξ).derivWithin
    (uniqueDiffOn_Ici (zStar ξ) _ le_rfl)).symm.trans
      (hdiff.derivWithin (uniqueDiffOn_Ici (zStar ξ) _ le_rfl))
  linarith

/-- Equal-area Maxwell law: for `ξ > ξ₁ = √8`, the regions between `B₂'` and `B₁'` on
`[z_{c1}(ξ), z*(ξ)]` and between `B₃'` and `B₂'` on `[z*(ξ), z_{c2}(ξ)]` have equal integrals:
`∫ z in z_{c1}..z*, (B₂'(ξ, z) - B₁'(ξ, z)) = ∫ z in z*..z_{c2}, (B₃'(ξ, z) - B₂'(ξ, z))`. -/
theorem equal_area_law {ξ : ℝ} (hξ : xi1 < ξ) :
    (∫ z in zCrit1 ξ..zStar ξ, (psiBranch2Deriv ξ z - psiBranch1Deriv ξ z)) =
      ∫ z in zStar ξ..zCrit2 ξ, (psiBranch3Deriv ξ z - psiBranch2Deriv ξ z) := by
  have hs := zStar_spec hξ
  have hI₁ : IntervalIntegrable (fun z ↦ psiBranch2Deriv ξ z - psiBranch1Deriv ξ z) volume
      (zCrit1 ξ) (zStar ξ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1.1.le]
    exact ((continuousOn_psiBranch2Deriv hξ).mono (Icc_subset_Icc_right hs.1.2.le)).sub
      ((continuousOn_psiBranch1Deriv_of_gt_xi1 hξ).mono fun _ hz ↦ (mem_Icc.mp hz).1)
  have hI₂ : IntervalIntegrable (fun z ↦ psiBranch3Deriv ξ z - psiBranch2Deriv ξ z) volume
      (zStar ξ) (zCrit2 ξ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1.2.le]
    exact ((continuousOn_psiBranch3Deriv hξ).mono fun _ hz ↦ (mem_Icc.mp hz).2).sub
      ((continuousOn_psiBranch2Deriv hξ).mono (Icc_subset_Icc_left hs.1.1.le))
  have hL : ∫ z in zCrit1 ξ..zStar ξ, (psiBranch2Deriv ξ z - psiBranch1Deriv ξ z) =
      (psiBranch2 ξ (zStar ξ) - psiBranch1 ξ (zStar ξ)) -
        (psiBranch2 ξ (zCrit1 ξ) - psiBranch1 ξ (zCrit1 ξ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.1.le
      (((continuousOn_psiBranch2 hξ).mono (Icc_subset_Icc_right hs.1.2.le)).sub
        ((continuousOn_psiBranch1_of_gt_xi1 hξ).mono fun _ hz ↦ (mem_Icc.mp hz).1))
      (fun z hz ↦ (hasDerivAt_psiBranch2 hξ hz.1 (hz.2.trans hs.1.2)).sub
        (hasDerivAt_psiBranch1_of_gt_xi1 hξ hz.1)) hI₁
  have hR : ∫ z in zStar ξ..zCrit2 ξ, (psiBranch3Deriv ξ z - psiBranch2Deriv ξ z) =
      (psiBranch3 ξ (zCrit2 ξ) - psiBranch2 ξ (zCrit2 ξ)) -
        (psiBranch3 ξ (zStar ξ) - psiBranch2 ξ (zStar ξ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.2.le
      (((continuousOn_psiBranch3 hξ).mono fun _ hz ↦ (mem_Icc.mp hz).2).sub
        ((continuousOn_psiBranch2 hξ).mono (Icc_subset_Icc_left hs.1.1.le)))
      (fun z hz ↦ (hasDerivAt_psiBranch3 hξ hz.2).sub
        (hasDerivAt_psiBranch2 hξ (hs.1.1.trans hz.1) hz.2)) hI₂
  rw [hL, hR, psiBranch1_eq_psiBranch2_zCrit1 hξ, psiBranch2_eq_psiBranch3_zCrit2 hξ,
    psiBranch1_eq_psiBranch3_zStar hξ]
  ring

/-- Critical transition fugacity for the discrete Beta random walk `z^{*,RW} = (α / √2) z*(ξ)`. -/
def rwZStar (α ξ : ℝ) : ℝ :=
  (α / Real.sqrt 2) * zStar ξ

/-- Definitional unfolding of `rwZStar`. -/
theorem rwZStar_def (α ξ : ℝ) : rwZStar α ξ = (α / Real.sqrt 2) * zStar ξ := by
  unfold rwZStar; rfl

/-- Beta random-walk first-order transition at `z^{*,RW}(α, ξ)` for `α > 0` and `ξ > ξ₁`:
`Ψ_opt^RW` switches from `B₃` to `B₁` and fails to be differentiable at `z^{*,RW}`. -/
theorem rwPsiOpt_first_order_transition {α ξ : ℝ} (hα : 0 < α) (hξ : xi1 < ξ) :
    (∀ z ≤ rwZStar α ξ, rwPsiOpt α ξ z = rwCumulantOfContinuum α (psiBranch3 ξ) z) ∧
      (∀ z ≥ rwZStar α ξ, rwPsiOpt α ξ z = rwCumulantOfContinuum α (psiBranch1 ξ) z) ∧
      ¬ DifferentiableAt ℝ (rwPsiOpt α ξ) (rwZStar α ξ) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_pos : 0 < α / Real.sqrt 2 := div_pos hα hsq2
  have hscale : rwZStar α ξ * Real.sqrt 2 / α = zStar ξ := by
    rw [rwZStar_def]; field_simp [hα.ne', hsq2.ne']
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun hdiff ↦ ?_⟩
  · rw [rwPsiOpt_def, rwCumulantOfContinuum_def, psiOpt_of_gt_xi1_le_zStar hξ]
    rw [← hscale]; gcongr
  · rw [rwPsiOpt_def, rwCumulantOfContinuum_def, psiOpt_of_gt_xi1_zStar_le hξ]
    rw [← hscale]; gcongr
  · apply (not_differentiableAt_psiOpt_zStar hξ).2
    have heq : (fun u ↦ (Real.sqrt 2 / α) * rwPsiOpt α ξ ((α / Real.sqrt 2) * u)) = psiOpt ξ := by
      ext u
      rw [rwPsiOpt_def]
      have harg : (α / Real.sqrt 2) * u * Real.sqrt 2 / α = u := by
        field_simp [hα.ne', hsq2.ne']
      rw [harg]
      field_simp [hα.ne', hsq2.ne']
    rw [← heq]
    have hcomp : DifferentiableAt ℝ (fun u ↦ rwPsiOpt α ξ ((α / Real.sqrt 2) * u)) (zStar ξ) := by
      refine hdiff.comp (zStar ξ) ?_
      change DifferentiableAt ℝ (fun u ↦ (α / Real.sqrt 2) * u) (zStar ξ)
      exact (differentiableAt_id.const_mul _)
    exact hcomp.const_mul (Real.sqrt 2 / α)

end Papers.arxiv_2307_15041
end

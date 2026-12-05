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

public import Papers.arxiv_2307_15041.GlaserBounds

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Analytical Continuation Branches `B₁, B₂, B₃`: Differentiability, Coalescences, and Positivity

This module extends `Papers.«arxiv-2307.15041».GlaserBounds` to construct the three analytical
continuation branches `B₁, B₂, B₃` of the continuum cumulant generating function `Ψ_ξ(z)` from
Table II (`\label{tab:MainTextTableJump}`) and Appendix A.1–A.2 of `arXiv:2307.15041v1` under
standard Lean axioms:

1. Global branch functions `psiBranch1`, `psiBranch2`, `psiBranch3` and derivative profiles
   `psiBranch1Deriv`, `psiBranch2Deriv`, `psiBranch3Deriv`, incorporating the Erratum 5 jump sign
   and the Table II branch-cut subtractions for `ξ > ξ₂`.
2. Global differentiability (`HasDerivAt`) across `z_c(ξ)` and at the cusp `(ξ₁, z_{c1}(ξ₁))`,
   plus continuity of `psiBranch{1,2,3}` and `psiBranch{1,2,3}Deriv`.
3. Turning-point coalescences at `z_{c1}(ξ)` and `z_{c2}(ξ)`, strict derivative ordering
   `B₁'(z) < B₂'(z) < B₃'(z)` on `(z_{c1}(ξ), z_{c2}(ξ))`, and strict positivity `0 < B_ℓ'(z)`.

## Main declarations

* `Papers.«arxiv-2307.15041».psiBranch1`, `Papers.«arxiv-2307.15041».psiBranch2`,
  `Papers.«arxiv-2307.15041».psiBranch3`: analytical continuation branches `B₁, B₂, B₃`.
* `Papers.«arxiv-2307.15041».psiBranch1Deriv`, `Papers.«arxiv-2307.15041».psiBranch2Deriv`,
  `Papers.«arxiv-2307.15041».psiBranch3Deriv`: first-derivative profiles `B₁', B₂', B₃'`.
* `Papers.«arxiv-2307.15041».hasDerivAt_psiBranch1_of_le_xi1`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiBranch1_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiBranch2`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiBranch3`: branch differentiability (including at `z_c`
  and `(ξ₁, z_{c1}(ξ₁))`).
* `Papers.«arxiv-2307.15041».psiBranch1_eq_psiBranch2_zCrit1`,
  `Papers.«arxiv-2307.15041».psiBranch2_eq_psiBranch3_zCrit2`,
  `Papers.«arxiv-2307.15041».psiBranchDeriv_strictOrder`,
  `Papers.«arxiv-2307.15041».psiBranch1Deriv_pos_of_le_xi1`,
  `Papers.«arxiv-2307.15041».psiBranch1Deriv_pos_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».psiBranch2Deriv_pos`,
  `Papers.«arxiv-2307.15041».psiBranch3Deriv_pos`: coalescences, strict ordering, and positivity.

## Source correspondence

* Appendix A.1 (`\label{tab:MainTextTableJump}`, Eqs. (A3)–(A8)) and Figure 10:
  `psiBranch1`, `psiBranch2`, `psiBranch3`, `psiBranch{1,2,3}Deriv`,
  `psiBranchDeriv_strictOrder`, `psiBranch{1,2,3}Deriv_pos*`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Continuation Branches `B₁, B₂, B₃` and Derivative Profiles -/

/-- Uppermost analytical continuation branch `B₁(ξ, z)`: equals `Ψ_ξ^0(z)` for `ξ ≤ 0` or
`z ≥ z_c(ξ)`, and `Ψ_ξ^0(z) + Δ₁(z)` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
def psiBranch1 (ξ z : ℝ) : ℝ :=
  psiMainBranch ξ z + if 0 < ξ ∧ z ≤ zCrit ξ then deltaBranch1 ξ z else 0

/-- Definitional unfolding of `psiBranch1`. -/
theorem psiBranch1_def :
    psiBranch1 = fun ξ z ↦
      psiMainBranch ξ z + if 0 < ξ ∧ z ≤ zCrit ξ then deltaBranch1 ξ z else 0 := by
  unfold psiBranch1; rfl

/-- Pointwise evaluation identity for `psiBranch1`. -/
theorem psiBranch1_apply (ξ z : ℝ) :
    psiBranch1 ξ z =
      psiMainBranch ξ z + if 0 < ξ ∧ z ≤ zCrit ξ then deltaBranch1 ξ z else 0 := by
  unfold psiBranch1; rfl

/-- Evaluation of `psiBranch1` at `ξ = 0`. -/
theorem psiBranch1_zero_param (z : ℝ) : psiBranch1 0 z = psiMainBranch 0 z := by
  simp [psiBranch1_apply]

/-- Evaluation of `psiBranch1` for `ξ > 0` and `z_c(ξ) ≤ z`. -/
theorem psiBranch1_of_ge_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ ≤ z) :
    psiBranch1 ξ z = psiMainBranch ξ z := by
  rw [psiBranch1_apply]
  rcases eq_or_lt_of_le hz with rfl | hgt
  · simp [hξ, deltaBranch1_zCrit hξ]
  · simp [hgt.not_ge]

/-- Evaluation of `psiBranch1` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
theorem psiBranch1_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≤ zCrit ξ) :
    psiBranch1 ξ z = psiMainBranch ξ z + deltaBranch1 ξ z := by
  rw [psiBranch1_apply]; simp [hξ, hz]

/-- Vanishing of `psiBranch1 ξ 0` for `ξ ≥ 0`. -/
theorem psiBranch1_zero {ξ : ℝ} (hξ : 0 ≤ ξ) : psiBranch1 ξ 0 = 0 := by
  rcases eq_or_lt_of_le hξ with rfl | hpos
  · simp [psiBranch1_zero_param]
  · rw [psiBranch1_of_ge_zCrit hpos (zCrit_neg hpos).le, psiMainBranch_zero]

/-- Derivative profile `B₁'(ξ, z)` of the primary branch. -/
def psiBranch1Deriv (ξ z : ℝ) : ℝ :=
  deriv (psiMainBranch ξ) z +
    if 0 < ξ ∧ z ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ z) else 0

/-- Definitional unfolding of `psiBranch1Deriv`. -/
theorem psiBranch1Deriv_def :
    psiBranch1Deriv = fun ξ z ↦ deriv (psiMainBranch ξ) z +
      if 0 < ξ ∧ z ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ z) else 0 := by
  unfold psiBranch1Deriv; rfl

/-- Pointwise evaluation identity for `psiBranch1Deriv`. -/
theorem psiBranch1Deriv_apply (ξ z : ℝ) :
    psiBranch1Deriv ξ z = deriv (psiMainBranch ξ) z +
      if 0 < ξ ∧ z ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ z) else 0 := by
  unfold psiBranch1Deriv; rfl

/-- Evaluation of `psiBranch1Deriv` at `ξ = 0`. -/
theorem psiBranch1Deriv_zero_param (z : ℝ) :
    psiBranch1Deriv 0 z = deriv (psiMainBranch 0) z := by
  simp [psiBranch1Deriv_apply]

/-- Evaluation of `psiBranch1Deriv` for `ξ > 0` and `z_c(ξ) ≤ z`. -/
theorem psiBranch1Deriv_of_ge_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ ≤ z) :
    psiBranch1Deriv ξ z = deriv (psiMainBranch ξ) z := by
  rw [psiBranch1Deriv_apply]
  rcases eq_or_lt_of_le hz with rfl | hgt
  · simp [hξ, branchRoot1_zCrit hξ]
  · simp [hgt.not_ge]

/-- Evaluation of `psiBranch1Deriv` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
theorem psiBranch1Deriv_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≤ zCrit ξ) :
    psiBranch1Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot1 ξ z) := by
  rw [psiBranch1Deriv_apply]; simp [hξ, hz]

/-- Evaluation of `psiBranch1Deriv ξ 0 = (1 / 2) Erfc(ξ / 2)` for `ξ ≥ 0`. -/
theorem psiBranch1Deriv_zero {ξ : ℝ} (hξ : 0 ≤ ξ) :
    psiBranch1Deriv ξ 0 = TauCeti.Real.erfc (ξ / 2) / 2 := by
  rcases eq_or_lt_of_le hξ with rfl | hpos
  · simp [psiBranch1Deriv_zero_param, deriv_psiMainBranch_zero le_rfl]
  · rw [psiBranch1Deriv_of_ge_zCrit hpos (zCrit_neg hpos).le, deriv_psiMainBranch_zero hξ]

/-- Middle analytical continuation branch `B₂(ξ, z)` on `[z_{c1}(ξ), z_{c2}(ξ)]`: equals
`Ψ_ξ^0(z) + Δ₂(z)` for `z ≤ z_c(ξ)` and `Ψ_ξ^0(z) + Δ₂(z) - Δ₁(z)` for `z ≥ z_c(ξ)`. -/
def psiBranch2 (ξ z : ℝ) : ℝ :=
  psiMainBranch ξ z + deltaBranch2 ξ z - if zCrit ξ ≤ z then deltaBranch1 ξ z else 0

/-- Definitional unfolding of `psiBranch2`. -/
theorem psiBranch2_def :
    psiBranch2 = fun ξ z ↦
      psiMainBranch ξ z + deltaBranch2 ξ z - if zCrit ξ ≤ z then deltaBranch1 ξ z else 0 := by
  unfold psiBranch2; rfl

/-- Pointwise evaluation identity for `psiBranch2`. -/
theorem psiBranch2_apply (ξ z : ℝ) :
    psiBranch2 ξ z =
      psiMainBranch ξ z + deltaBranch2 ξ z - if zCrit ξ ≤ z then deltaBranch1 ξ z else 0 := by
  unfold psiBranch2; rfl

/-- Evaluation of `psiBranch2` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
theorem psiBranch2_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≤ zCrit ξ) :
    psiBranch2 ξ z = psiMainBranch ξ z + deltaBranch2 ξ z := by
  rw [psiBranch2_apply]
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [deltaBranch1_zCrit hξ]
  · simp [hlt.not_ge]

/-- Evaluation of `psiBranch2` for `z_c(ξ) ≤ z`. -/
theorem psiBranch2_of_ge_zCrit {ξ z : ℝ} (hz : zCrit ξ ≤ z) :
    psiBranch2 ξ z = psiMainBranch ξ z + deltaBranch2 ξ z - deltaBranch1 ξ z := by
  rw [psiBranch2_apply]; simp [hz]

/-- Derivative profile `B₂'(ξ, z)` of the middle branch. -/
def psiBranch2Deriv (ξ z : ℝ) : ℝ :=
  deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot2 ξ z) -
    if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0

/-- Definitional unfolding of `psiBranch2Deriv`. -/
theorem psiBranch2Deriv_def :
    psiBranch2Deriv = fun ξ z ↦ deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot2 ξ z) -
      if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0 := by
  unfold psiBranch2Deriv; rfl

/-- Pointwise evaluation identity for `psiBranch2Deriv`. -/
theorem psiBranch2Deriv_apply (ξ z : ℝ) :
    psiBranch2Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot2 ξ z) -
      if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0 := by
  unfold psiBranch2Deriv; rfl

/-- Evaluation of `psiBranch2Deriv` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
theorem psiBranch2Deriv_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≤ zCrit ξ) :
    psiBranch2Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot2 ξ z) := by
  rw [psiBranch2Deriv_apply]
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [branchRoot1_zCrit hξ]
  · simp [hlt.not_ge]

/-- Evaluation of `psiBranch2Deriv` for `z_c(ξ) ≤ z`. -/
theorem psiBranch2Deriv_of_ge_zCrit {ξ z : ℝ} (hz : zCrit ξ ≤ z) :
    psiBranch2Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot2 ξ z) -
      deltaRootDeriv ξ (branchRoot1 ξ z) := by
  rw [psiBranch2Deriv_apply]; simp [hz]

/-- Lowermost analytical continuation branch `B₃(ξ, z)` on `(-∞, z_{c2}(ξ)]`: equals
`Ψ_ξ^0(z) + Δ₃(z)` for `z ≤ z_c(ξ)` and `Ψ_ξ^0(z) + Δ₃(z) - Δ₁(z)` for `z ≥ z_c(ξ)`. -/
def psiBranch3 (ξ z : ℝ) : ℝ :=
  psiMainBranch ξ z + deltaBranch3 ξ z - if zCrit ξ ≤ z then deltaBranch1 ξ z else 0

/-- Definitional unfolding of `psiBranch3`. -/
theorem psiBranch3_def :
    psiBranch3 = fun ξ z ↦
      psiMainBranch ξ z + deltaBranch3 ξ z - if zCrit ξ ≤ z then deltaBranch1 ξ z else 0 := by
  unfold psiBranch3; rfl

/-- Pointwise evaluation identity for `psiBranch3`. -/
theorem psiBranch3_apply (ξ z : ℝ) :
    psiBranch3 ξ z =
      psiMainBranch ξ z + deltaBranch3 ξ z - if zCrit ξ ≤ z then deltaBranch1 ξ z else 0 := by
  unfold psiBranch3; rfl

/-- Evaluation of `psiBranch3` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
theorem psiBranch3_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≤ zCrit ξ) :
    psiBranch3 ξ z = psiMainBranch ξ z + deltaBranch3 ξ z := by
  rw [psiBranch3_apply]
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [deltaBranch1_zCrit hξ]
  · simp [hlt.not_ge]

/-- Evaluation of `psiBranch3` for `z_c(ξ) ≤ z`. -/
theorem psiBranch3_of_ge_zCrit {ξ z : ℝ} (hz : zCrit ξ ≤ z) :
    psiBranch3 ξ z = psiMainBranch ξ z + deltaBranch3 ξ z - deltaBranch1 ξ z := by
  rw [psiBranch3_apply]; simp [hz]

/-- Derivative profile `B₃'(ξ, z)` of the lower branch. -/
def psiBranch3Deriv (ξ z : ℝ) : ℝ :=
  deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot3 ξ z) -
    if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0

/-- Definitional unfolding of `psiBranch3Deriv`. -/
theorem psiBranch3Deriv_def :
    psiBranch3Deriv = fun ξ z ↦ deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot3 ξ z) -
      if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0 := by
  unfold psiBranch3Deriv; rfl

/-- Pointwise evaluation identity for `psiBranch3Deriv`. -/
theorem psiBranch3Deriv_apply (ξ z : ℝ) :
    psiBranch3Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot3 ξ z) -
      if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0 := by
  unfold psiBranch3Deriv; rfl

/-- Evaluation of `psiBranch3Deriv` for `ξ > 0` and `z ≤ z_c(ξ)`. -/
theorem psiBranch3Deriv_of_le_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≤ zCrit ξ) :
    psiBranch3Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot3 ξ z) := by
  rw [psiBranch3Deriv_apply]
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [branchRoot1_zCrit hξ]
  · simp [hlt.not_ge]

/-- Evaluation of `psiBranch3Deriv` for `z_c(ξ) ≤ z`. -/
theorem psiBranch3Deriv_of_ge_zCrit {ξ z : ℝ} (hz : zCrit ξ ≤ z) :
    psiBranch3Deriv ξ z = deriv (psiMainBranch ξ) z + deltaRootDeriv ξ (branchRoot3 ξ z) -
      deltaRootDeriv ξ (branchRoot1 ξ z) := by
  rw [psiBranch3Deriv_apply]; simp [hz]

/-- Exact jump difference `B₃(ξ, z) - B₁(ξ, z) = Δ₃(z) - Δ₁(z)` on `[z_{c1}(ξ), z_{c2}(ξ)]`
across all `ξ > ξ₁` (both below and above `z_c(ξ)`). -/
theorem psiBranch3_sub_psiBranch1 {ξ z : ℝ} (hξ : 0 < ξ) :
    psiBranch3 ξ z - psiBranch1 ξ z = deltaBranch3 ξ z - deltaBranch1 ξ z := by
  rcases le_or_gt z (zCrit ξ) with hz | hz
  · rw [psiBranch3_of_le_zCrit hξ hz, psiBranch1_of_le_zCrit hξ hz]; ring
  · rw [psiBranch3_of_ge_zCrit hz.le, psiBranch1_of_ge_zCrit hξ hz.le]; ring

/-! ### 2. Differentiability Across `z_c(ξ)` and `(ξ₁, z_{c1}(ξ₁))` -/

private lemma continuous_deltaRootDeriv_loc {ξ : ℝ} (hξ : 0 < ξ) :
    Continuous (deltaRootDeriv ξ) := by
  rw [deltaRootDeriv_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ mul_ne_zero hξ.ne' (Real.exp_ne_zero _)

private def negProfLoc (ξ p : ℝ) : ℝ := -Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2)

private lemma negProfLoc_eq_of_root {ξ z p : ℝ} (hp : -ξ / 2 < p)
    (hroot : branchCutLHS ξ z p = 0) : negProfLoc ξ p = z := by
  rw [branchCutLHS_apply] at hroot
  dsimp only [negProfLoc]
  rw [div_eq_iff (by linarith)]
  linarith

private lemma hasDerivAt_negProfLoc {ξ p : ℝ} (hp : p ≠ -ξ / 2) :
    HasDerivAt (negProfLoc ξ)
      ((2 * p ^ 2 + ξ * p + 1) * Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) ^ 2) p := by
  have hfn : (-fun t : ℝ ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2)) = negProfLoc ξ := by
    ext t; dsimp [negProfLoc]; ring
  rw [← hfn]
  exact (hasDerivAt_branchCutProfile hp).neg.congr_deriv (by ring)

private lemma hasDerivAt_deltaBranch1_at_zCrit1_xi1 :
    HasDerivAt (deltaBranch1 xi1)
      (deltaRootDeriv xi1 (branchRoot1 xi1 (zCrit1 xi1))) (zCrit1 xi1) := by
  set z₀ : ℝ := zCrit1 xi1
  set p₀ : ℝ := branchRoot1 xi1 z₀
  have hz₀_neg : z₀ < 0 := by
    rw [show z₀ = zCrit1 xi1 from rfl, zCrit1_xi1]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (Real.sqrt_pos.mpr two_pos)
  have hroot_half : branchCutLHS xi1 z₀ (-xi1 / 4) = 0 := by
    have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [branchCutLHS_apply, show z₀ = zCrit1 xi1 from rfl, zCrit1_xi1,
      show -(-xi1 / 4) ^ 2 + xi1 ^ 2 / 4 = 3 / 2 by linear_combination (3 / 16 : ℝ) * xi1_sq,
      show -xi1 / 4 + xi1 / 2 = xi1 / 4 by ring, xi1_def, hsqrt8]
    linear_combination -(Real.exp (3 / 2) / 2) * h2
  have hp₀_eq : p₀ = -xi1 / 4 :=
    (existsUnique_branchCutLHS_eq_zero_of_le_xi1 xi1_pos le_rfl hz₀_neg).unique
      (branchRoot1_spec_of_le_xi1 xi1_pos le_rfl hz₀_neg).1 hroot_half
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcont_drd⟩ := Metric.continuousAt_iff.mp
    ((continuous_deltaRootDeriv_loc xi1_pos).continuousAt (x := p₀)) ε hε
  have hcont_r1 : ContinuousAt (branchRoot1 xi1) z₀ :=
    (continuousOn_branchRoot1_of_le_xi1 xi1_pos le_rfl).continuousAt (Iio_mem_nhds hz₀_neg)
  obtain ⟨δ₂, hδ₂, hcont_r1'⟩ := Metric.continuousAt_iff.mp hcont_r1 δ₁ hδ₁
  refine ⟨min δ₂ (-z₀), lt_min hδ₂ (neg_pos.mpr hz₀_neg), fun z hz_ne hz_dist ↦ ?_⟩
  have hz_ne' : z ≠ z₀ := by simpa using hz_ne
  have hz_neg : z < 0 := by
    have hd : |z - z₀| < -z₀ := (Real.dist_eq z z₀ ▸ hz_dist).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hd).2]
  have hp_dist : dist (branchRoot1 xi1 z) p₀ < δ₁ :=
    hcont_r1' (hz_dist.trans_le (min_le_left _ _))
  set p : ℝ := branchRoot1 xi1 z
  have hspec := branchRoot1_spec_of_le_xi1 xi1_pos le_rfl hz_neg
  have hspec₀ := branchRoot1_spec_of_le_xi1 xi1_pos le_rfl hz₀_neg
  have hp_eq_z : negProfLoc xi1 p = z := negProfLoc_eq_of_root hspec.2 hspec.1
  have hp₀_eq_z₀ : negProfLoc xi1 p₀ = z₀ := negProfLoc_eq_of_root hspec₀.2 hspec₀.1
  have hp_ne : p ≠ p₀ := fun h ↦ hz_ne' (by rw [← hp_eq_z, ← hp₀_eq_z₀, h])
  set a : ℝ := min p p₀
  set b : ℝ := max p p₀
  have hab : a < b := min_lt_max.mpr hp_ne
  have ha_gt : -xi1 / 2 < a := lt_min hspec.2 hspec₀.2
  have hfc : ContinuousOn (hatDelta xi1) (Icc a b) :=
    (continuousOn_hatDelta xi1_pos).mono fun _ ht ↦ lt_of_lt_of_le ha_gt ht.1
  have hff' : ∀ t ∈ Ioo a b, HasDerivAt (hatDelta xi1)
      (-(2 * t * (2 * t ^ 2 + xi1 * t + 1)) / (xi1 * (t + xi1 / 2) ^ 2)) t :=
    fun t ht ↦ hasDerivAt_hatDelta xi1_pos (ha_gt.trans ht.1)
  have hgc : ContinuousOn (negProfLoc xi1) (Icc a b) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      ne_of_gt (by linarith [lt_of_lt_of_le ha_gt ht.1])
  have hgg' : ∀ t ∈ Ioo a b, HasDerivAt (negProfLoc xi1)
      ((2 * t ^ 2 + xi1 * t + 1) * Real.exp (-t ^ 2 + xi1 ^ 2 / 4) / (t + xi1 / 2) ^ 2) t :=
    fun t ht ↦ hasDerivAt_negProfLoc (ha_gt.trans ht.1).ne'
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (hatDelta xi1) _ hab hfc hff' (negProfLoc xi1) _ hgc hgg'
  have hc_ne_p₀ : c ≠ -xi1 / 4 := by
    rw [← hp₀_eq]
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · rw [show b = p₀ from max_eq_right hlt.le] at hc_mem; exact hc_mem.2.ne
    · rw [show a = p₀ from min_eq_right hgt.le] at hc_mem; exact hc_mem.1.ne'
  have hquad_ne : 2 * c ^ 2 + xi1 * c + 1 ≠ 0 := by
    have h8 : 8 * (2 * c ^ 2 + xi1 * c + 1) = (4 * c + xi1) ^ 2 + (8 - xi1 ^ 2) := by ring
    have h4_pos : 0 < (4 * c + xi1) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hc_ne_p₀ (by linarith))
    linarith [xi1_sq]
  have hc_gt : -xi1 / 2 < c := ha_gt.trans hc_mem.1
  have hden_c : c + xi1 / 2 ≠ 0 := by linarith
  have hg'_ne : (2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) / (c + xi1 / 2) ^ 2 ≠
      0 :=
    div_ne_zero (mul_ne_zero hquad_ne (Real.exp_ne_zero _)) (pow_ne_zero 2 hden_c)
  have hslope_eq : slope (deltaBranch1 xi1) z₀ z = deltaRootDeriv xi1 c := by
    have hratio_flip :
        (z - z₀) * (-(2 * c * (2 * c ^ 2 + xi1 * c + 1)) / (xi1 * (c + xi1 / 2) ^ 2)) =
          (deltaBranch1 xi1 z - deltaBranch1 xi1 z₀) *
            ((2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) /
              (c + xi1 / 2) ^ 2) := by
      rw [deltaBranch1_apply, deltaBranch1_apply]
      conv_lhs => rw [← hp_eq_z, ← hp₀_eq_z₀]
      rcases lt_or_gt_of_ne hp_ne with hlt | hgt
      · rw [show a = p from min_eq_left hlt.le, show b = p₀ from max_eq_right hlt.le] at hc_eq
        linarith [hc_eq]
      · rw [show a = p₀ from min_eq_right hgt.le, show b = p from max_eq_left hgt.le] at hc_eq
        exact hc_eq
    have hzm : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne'
    rw [slope_def_field, div_eq_iff hzm]
    have hid : deltaRootDeriv xi1 c *
        ((2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) / (c + xi1 / 2) ^ 2) =
        -(2 * c * (2 * c ^ 2 + xi1 * c + 1)) / (xi1 * (c + xi1 / 2) ^ 2) := by
      rw [deltaRootDeriv_apply]
      field_simp [xi1_pos.ne', hden_c, (Real.exp_pos (-c ^ 2 + xi1 ^ 2 / 4)).ne']
    have hmul_rhs : (deltaBranch1 xi1 z - deltaBranch1 xi1 z₀) *
        ((2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) / (c + xi1 / 2) ^ 2) =
        (deltaRootDeriv xi1 c * (z - z₀)) *
          ((2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) /
            (c + xi1 / 2) ^ 2) := by
      calc (deltaBranch1 xi1 z - deltaBranch1 xi1 z₀) *
              ((2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) / (c + xi1 / 2) ^ 2)
          = (z - z₀) * (-(2 * c * (2 * c ^ 2 + xi1 * c + 1)) / (xi1 * (c + xi1 / 2) ^ 2)) :=
            hratio_flip.symm
        _ = (z - z₀) * (deltaRootDeriv xi1 c *
              ((2 * c ^ 2 + xi1 * c + 1) * Real.exp (-c ^ 2 + xi1 ^ 2 / 4) /
                (c + xi1 / 2) ^ 2)) := by rw [hid]
        _ = _ := by ring
    exact mul_right_cancel₀ hg'_ne hmul_rhs
  have hc_dist : dist c p₀ < δ₁ := by
    rw [Real.dist_eq] at hp_dist ⊢
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · rw [show a = p from min_eq_left hlt.le, show b = p₀ from max_eq_right hlt.le] at hc_mem
      rw [abs_of_neg (sub_neg.mpr hlt)] at hp_dist
      rw [abs_of_neg (sub_neg.mpr hc_mem.2)]
      linarith [hc_mem.1]
    · rw [show a = p₀ from min_eq_right hgt.le, show b = p from max_eq_left hgt.le] at hc_mem
      rw [abs_of_pos (sub_pos.mpr hgt)] at hp_dist
      rw [abs_of_pos (sub_pos.mpr hc_mem.1)]
      linarith [hc_mem.2]
  rw [hslope_eq]
  exact hcont_drd hc_dist

private lemma hasDerivAt_deltaBranch1_of_le_xi1_all {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) : HasDerivAt (deltaBranch1 ξ) (deltaRootDeriv ξ (branchRoot1 ξ z)) z := by
  by_cases hne : ξ < xi1 ∨ z ≠ zCrit1 ξ
  · exact hasDerivAt_deltaBranch1_of_le_xi1 hξ0 hξ1 hz hne
  · push Not at hne
    have hξ_eq : ξ = xi1 := le_antisymm hξ1 hne.1
    subst hξ_eq; rw [hne.2]
    exact hasDerivAt_deltaBranch1_at_zCrit1_xi1

private lemma hasDerivAt_piecewise_point {f g₁ g₂ : ℝ → ℝ} {c f' : ℝ}
    (h1 : ∀ z ≤ c, f z = g₁ z) (h2 : ∀ z ≥ c, f z = g₂ z)
    (hg₁ : HasDerivAt g₁ f' c) (hg₂ : HasDerivAt g₂ f' c) : HasDerivAt f f' c := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_, ?_⟩
  · have hev : slope f c =ᶠ[𝓝[<] c] slope g₁ c := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hlt : z < c := hz
      simp only [slope_def_field, h1 z hlt.le, h1 c le_rfl]
    exact (hg₁.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (a := c))).congr' hev.symm
  · have hev : slope f c =ᶠ[𝓝[>] c] slope g₂ c := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hgt : c < z := hz
      simp only [slope_def_field, h2 z hgt.le, h2 c le_rfl]
    exact (hg₂.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (a := c))).congr' hev.symm

private lemma hasDerivAt_ite_le_zCrit_deltaBranch1 {ξ z : ℝ} (hξ : 0 < ξ)
    (hdom : ξ ≤ xi1 ∨ zCrit1 ξ < z) :
    HasDerivAt (fun y ↦ if 0 < ξ ∧ y ≤ zCrit ξ then deltaBranch1 ξ y else 0)
      (if 0 < ξ ∧ z ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ z) else 0) z := by
  rcases lt_trichotomy z (zCrit ξ) with hz_lt | rfl | hz_gt
  · have hev : (fun y ↦ if 0 < ξ ∧ y ≤ zCrit ξ then deltaBranch1 ξ y else 0) =ᶠ[𝓝 z]
        deltaBranch1 ξ := by
      filter_upwards [Iio_mem_nhds hz_lt] with y hy
      simp [hξ, (mem_Iio.mp hy).le]
    rw [show (if 0 < ξ ∧ z ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ z) else 0) =
      deltaRootDeriv ξ (branchRoot1 ξ z) by simp [hξ, hz_lt.le]]
    have hz_neg : z < 0 := hz_lt.trans (zCrit_neg hξ)
    rcases le_or_gt ξ xi1 with hξ1 | hξ1
    · exact (hasDerivAt_deltaBranch1_of_le_xi1_all hξ hξ1 hz_neg).congr_of_eventuallyEq hev
    · exact (hasDerivAt_deltaBranch1_of_gt_xi1 hξ1
        (hdom.resolve_left hξ1.not_ge) hz_neg).congr_of_eventuallyEq hev
  · rw [show (if 0 < ξ ∧ zCrit ξ ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ (zCrit ξ)) else 0) =
      0 by simp [hξ, branchRoot1_zCrit hξ, deltaRootDeriv_zero]]
    refine hasDerivAt_piecewise_point (g₁ := deltaBranch1 ξ) (g₂ := fun _ ↦ 0)
      (fun y hy ↦ by simp [hξ, hy]) (fun y hy ↦ ?_)
      (hasDerivAt_deltaBranch1_zCrit hξ) (hasDerivAt_const (zCrit ξ) 0)
    rcases eq_or_lt_of_le hy with rfl | hgt
    · simp [deltaBranch1_zCrit hξ]
    · simp [hgt.not_ge]
  · rw [show (if 0 < ξ ∧ z ≤ zCrit ξ then deltaRootDeriv ξ (branchRoot1 ξ z) else 0) = 0 by
      simp [hz_gt.not_ge]]
    refine (hasDerivAt_const z 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz_gt] with y hy
    simp [(mem_Ioi.mp hy).not_ge]

private lemma hasDerivAt_ite_ge_zCrit_deltaBranch1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz_neg : z < 0) :
    HasDerivAt (fun y ↦ if zCrit ξ ≤ y then deltaBranch1 ξ y else 0)
      (if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0) z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rcases lt_trichotomy z (zCrit ξ) with hz_lt | rfl | hz_gt
  · simp only [hz_lt.not_ge, ↓reduceIte]
    refine (hasDerivAt_const z 0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz_lt] with y hy
    simp [(mem_Iio.mp hy).not_ge]
  · simp only [le_rfl, ↓reduceIte, branchRoot1_zCrit hξ0, deltaRootDeriv_zero]
    refine hasDerivAt_piecewise_point (g₁ := fun _ ↦ 0) (g₂ := deltaBranch1 ξ)
      (fun y hy ↦ ?_) (fun y hy ↦ by simp [hy])
      (hasDerivAt_const (zCrit ξ) 0) (hasDerivAt_deltaBranch1_zCrit hξ0)
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp [deltaBranch1_zCrit hξ0]
    · simp [hlt.not_ge]
  · simp only [hz_gt.le, ↓reduceIte]
    refine (hasDerivAt_deltaBranch1_of_gt_xi1 hξ ((zCrit1_lt_zCrit hξ).trans hz_gt)
      hz_neg).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz_gt] with y hy
    simp [(mem_Ioi.mp hy).le]

/-- Differentiability of `B₁(ξ, ·)` on all of `ℝ` for `0 < ξ ≤ ξ₁`. -/
theorem hasDerivAt_psiBranch1_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (z : ℝ) :
    HasDerivAt (psiBranch1 ξ) (psiBranch1Deriv ξ z) z :=
  ((hasDerivAt_psiMainBranch_of_pos hξ0 z).add
    (hasDerivAt_ite_le_zCrit_deltaBranch1 hξ0 (Or.inl hξ1))).congr_deriv (by
      rw [psiBranch1Deriv_apply, (hasDerivAt_psiMainBranch_of_pos hξ0 z).deriv])

/-- Differentiability of `B₁(ξ, ·)` on `(z_{c1}(ξ), +∞)` for `ξ > ξ₁`. -/
theorem hasDerivAt_psiBranch1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zCrit1 ξ < z) :
    HasDerivAt (psiBranch1 ξ) (psiBranch1Deriv ξ z) z :=
  ((hasDerivAt_psiMainBranch_of_pos (xi1_pos.trans hξ) z).add
    (hasDerivAt_ite_le_zCrit_deltaBranch1 (xi1_pos.trans hξ) (Or.inr hz))).congr_deriv (by
      rw [psiBranch1Deriv_apply, (hasDerivAt_psiMainBranch_of_pos (xi1_pos.trans hξ) z).deriv])

/-- Differentiability of `B₂(ξ, ·)` on `(z_{c1}(ξ), z_{c2}(ξ))` for `ξ > ξ₁`. -/
theorem hasDerivAt_psiBranch2 {ξ z : ℝ} (hξ : xi1 < ξ) (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    HasDerivAt (psiBranch2 ξ) (psiBranch2Deriv ξ z) z :=
  (((hasDerivAt_psiMainBranch_of_pos (xi1_pos.trans hξ) z).add
    (hasDerivAt_deltaBranch2_of_gt_xi1 hξ hz1 hz2)).sub
      (hasDerivAt_ite_ge_zCrit_deltaBranch1 hξ (hz2.trans (zCrit2_neg hξ)))).congr_deriv (by
        rw [psiBranch2Deriv_apply,
          (hasDerivAt_psiMainBranch_of_pos (xi1_pos.trans hξ) z).deriv])

/-- Differentiability of `B₃(ξ, ·)` on `(-∞, z_{c2}(ξ))` for `ξ > ξ₁`. -/
theorem hasDerivAt_psiBranch3 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    HasDerivAt (psiBranch3 ξ) (psiBranch3Deriv ξ z) z :=
  (((hasDerivAt_psiMainBranch_of_pos (xi1_pos.trans hξ) z).add
    (hasDerivAt_deltaBranch3_of_gt_xi1 hξ hz)).sub
      (hasDerivAt_ite_ge_zCrit_deltaBranch1 hξ (hz.trans (zCrit2_neg hξ)))).congr_deriv (by
        rw [psiBranch3Deriv_apply,
          (hasDerivAt_psiMainBranch_of_pos (xi1_pos.trans hξ) z).deriv])

private lemma continuous_psiMainBranch_pos {ξ : ℝ} (hξ : 0 < ξ) :
    Continuous (psiMainBranch ξ) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_psiMainBranch_of_pos hξ z).continuousAt

private lemma continuousOn_ite_ge_zCrit_deltaBranch1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (fun z ↦ if zCrit ξ ≤ z then deltaBranch1 ξ z else 0) (Iic (zCrit2 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rcases le_or_gt (zCrit ξ) (zCrit2 ξ) with hle | hgt
  · have hcov : Iic (zCrit2 ξ) = Iic (zCrit ξ) ∪ Icc (zCrit ξ) (zCrit2 ξ) := by
      ext z; simp only [mem_Iic, mem_union, mem_Icc]; constructor <;> intro hz
      · rcases le_or_gt z (zCrit ξ) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hz⟩
      · rcases hz with h | h
        · exact h.trans hle
        · exact h.2
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
      rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
      · simp [deltaBranch1_zCrit hξ0]
      · simp [hlt.not_ge]
    · exact ((continuousOn_deltaBranch1 hξ).mono fun z hz ↦
        ⟨(zCrit1_lt_zCrit hξ).le.trans (mem_Icc.mp hz).1,
          (mem_Icc.mp hz).2.trans_lt (zCrit2_neg hξ)⟩).congr
        fun _ hz ↦ by simp [(mem_Icc.mp hz).1]
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
    simp [((mem_Iic.mp hz).trans_lt hgt).not_ge]

private lemma continuousOn_ite_ge_zCrit_deltaRootDeriv {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (fun z ↦ if zCrit ξ ≤ z then deltaRootDeriv ξ (branchRoot1 ξ z) else 0)
      (Iic (zCrit2 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rcases le_or_gt (zCrit ξ) (zCrit2 ξ) with hle | hgt
  · have hcov : Iic (zCrit2 ξ) = Iic (zCrit ξ) ∪ Icc (zCrit ξ) (zCrit2 ξ) := by
      ext z; simp only [mem_Iic, mem_union, mem_Icc]; constructor <;> intro hz
      · rcases le_or_gt z (zCrit ξ) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hz⟩
      · rcases hz with h | h
        · exact h.trans hle
        · exact h.2
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
      rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
      · simp [branchRoot1_zCrit hξ0, deltaRootDeriv_zero]
      · simp [hlt.not_ge]
    · exact ((continuous_deltaRootDeriv_loc hξ0).comp_continuousOn
        ((continuousOn_branchRoot1_of_gt_xi1 hξ).mono fun z hz ↦
          ⟨(zCrit1_lt_zCrit hξ).le.trans (mem_Icc.mp hz).1,
            (mem_Icc.mp hz).2.trans_lt (zCrit2_neg hξ)⟩)).congr
        fun _ hz ↦ by simp [(mem_Icc.mp hz).1]
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
    simp [((mem_Iic.mp hz).trans_lt hgt).not_ge]

/-- Continuity of `psiBranch1 ξ` on `ℝ` for `0 < ξ ≤ ξ₁`. -/
theorem continuous_psiBranch1_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    Continuous (psiBranch1 ξ) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_psiBranch1_of_le_xi1 hξ0 hξ1 z).continuousAt

/-- Continuity of `psiBranch1 ξ` on `[z_{c1}(ξ), +∞)` for `ξ > ξ₁`. -/
theorem continuousOn_psiBranch1_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (psiBranch1 ξ) (Ici (zCrit1 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hcov : Ici (zCrit1 ξ) = Icc (zCrit1 ξ) (zCrit ξ) ∪ Ici (zCrit ξ) := by
    ext z; simp only [mem_Ici, mem_union, mem_Icc]; constructor <;> intro hz
    · rcases le_or_gt z (zCrit ξ) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h.le
    · rcases hz with h | h
      · exact h.1
      · exact (zCrit1_lt_zCrit hξ).le.trans h
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · exact ((continuous_psiMainBranch_pos hξ0).continuousOn.add
      ((continuousOn_deltaBranch1 hξ).mono fun _ hz ↦
        ⟨(mem_Icc.mp hz).1, (mem_Icc.mp hz).2.trans_lt (zCrit_neg hξ0)⟩)).congr
      fun _ hz ↦ psiBranch1_of_le_zCrit hξ0 (mem_Icc.mp hz).2
  · exact (continuous_psiMainBranch_pos hξ0).continuousOn.congr
      fun _ hz ↦ psiBranch1_of_ge_zCrit hξ0 hz

/-- Continuity of `psiBranch2 ξ` on `[z_{c1}(ξ), z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem continuousOn_psiBranch2 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (psiBranch2 ξ) (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
  (((continuous_psiMainBranch_pos (xi1_pos.trans hξ)).continuousOn.add
    (continuousOn_deltaBranch2 hξ)).sub
      ((continuousOn_ite_ge_zCrit_deltaBranch1 hξ).mono Icc_subset_Iic_self)).congr
    fun _ _ ↦ psiBranch2_apply _ _

/-- Continuity of `psiBranch3 ξ` on `(-∞, z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem continuousOn_psiBranch3 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (psiBranch3 ξ) (Iic (zCrit2 ξ)) :=
  (((continuous_psiMainBranch_pos (xi1_pos.trans hξ)).continuousOn.add
    (continuousOn_deltaBranch3 hξ)).sub (continuousOn_ite_ge_zCrit_deltaBranch1 hξ)).congr
    fun _ _ ↦ psiBranch3_apply _ _

/-- Continuity of `psiBranch1Deriv ξ` on `ℝ` for `0 < ξ ≤ ξ₁`. -/
theorem continuous_psiBranch1Deriv_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    Continuous (psiBranch1Deriv ξ) := by
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic (zCrit ξ) ∪ Ici (zCrit ξ) by
    ext z; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total z (zCrit ξ)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact ((continuous_deriv_psiMainBranch_of_pos hξ0).continuousOn.add
      ((continuous_deltaRootDeriv_loc hξ0).comp_continuousOn
        ((continuousOn_branchRoot1_of_le_xi1 hξ0 hξ1).mono fun _ hz ↦
          (mem_Iic.mp hz).trans_lt (zCrit_neg hξ0)))).congr
      fun _ hz ↦ psiBranch1Deriv_of_le_zCrit hξ0 hz
  · exact (continuous_deriv_psiMainBranch_of_pos hξ0).continuousOn.congr
      fun _ hz ↦ psiBranch1Deriv_of_ge_zCrit hξ0 hz

/-- Continuity of `psiBranch1Deriv ξ` on `[z_{c1}(ξ), +∞)` for `ξ > ξ₁`. -/
theorem continuousOn_psiBranch1Deriv_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (psiBranch1Deriv ξ) (Ici (zCrit1 ξ)) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hcov : Ici (zCrit1 ξ) = Icc (zCrit1 ξ) (zCrit ξ) ∪ Ici (zCrit ξ) := by
    ext z; simp only [mem_Ici, mem_union, mem_Icc]; constructor <;> intro hz
    · rcases le_or_gt z (zCrit ξ) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h.le
    · rcases hz with h | h
      · exact h.1
      · exact (zCrit1_lt_zCrit hξ).le.trans h
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · exact ((continuous_deriv_psiMainBranch_of_pos hξ0).continuousOn.add
      ((continuous_deltaRootDeriv_loc hξ0).comp_continuousOn
        ((continuousOn_branchRoot1_of_gt_xi1 hξ).mono fun _ hz ↦
          ⟨(mem_Icc.mp hz).1, (mem_Icc.mp hz).2.trans_lt (zCrit_neg hξ0)⟩))).congr
      fun _ hz ↦ psiBranch1Deriv_of_le_zCrit hξ0 (mem_Icc.mp hz).2
  · exact (continuous_deriv_psiMainBranch_of_pos hξ0).continuousOn.congr
      fun _ hz ↦ psiBranch1Deriv_of_ge_zCrit hξ0 hz

/-- Continuity of `psiBranch2Deriv ξ` on `[z_{c1}(ξ), z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem continuousOn_psiBranch2Deriv {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (psiBranch2Deriv ξ) (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
  (((continuous_deriv_psiMainBranch_of_pos (xi1_pos.trans hξ)).continuousOn.add
    ((continuous_deltaRootDeriv_loc (xi1_pos.trans hξ)).comp_continuousOn
      (continuousOn_branchRoot2_of_gt_xi1 hξ))).sub
      ((continuousOn_ite_ge_zCrit_deltaRootDeriv hξ).mono Icc_subset_Iic_self)).congr
    fun _ _ ↦ psiBranch2Deriv_apply _ _

/-- Continuity of `psiBranch3Deriv ξ` on `(-∞, z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem continuousOn_psiBranch3Deriv {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (psiBranch3Deriv ξ) (Iic (zCrit2 ξ)) :=
  (((continuous_deriv_psiMainBranch_of_pos (xi1_pos.trans hξ)).continuousOn.add
    ((continuous_deltaRootDeriv_loc (xi1_pos.trans hξ)).comp_continuousOn
      (continuousOn_branchRoot3_of_gt_xi1 hξ))).sub
      (continuousOn_ite_ge_zCrit_deltaRootDeriv hξ)).congr
    fun _ _ ↦ psiBranch3Deriv_apply _ _

/-! ### 3. Coalescences, Derivative Positivity, and Branch Ordering -/

/-- Branch coalescence `B₁(ξ, z_{c1}(ξ)) = B₂(ξ, z_{c1}(ξ))` for `ξ > ξ₁`. -/
theorem psiBranch1_eq_psiBranch2_zCrit1 {ξ : ℝ} (hξ : xi1 < ξ) :
    psiBranch1 ξ (zCrit1 ξ) = psiBranch2 ξ (zCrit1 ξ) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rw [psiBranch1_of_le_zCrit hξ0 (zCrit1_lt_zCrit hξ).le,
    psiBranch2_of_le_zCrit hξ0 (zCrit1_lt_zCrit hξ).le, deltaBranch1_eq_deltaBranch2_zCrit1 hξ]

/-- Branch coalescence `B₂(ξ, z_{c2}(ξ)) = B₃(ξ, z_{c2}(ξ))` for `ξ > ξ₁`. -/
theorem psiBranch2_eq_psiBranch3_zCrit2 {ξ : ℝ} (hξ : xi1 < ξ) :
    psiBranch2 ξ (zCrit2 ξ) = psiBranch3 ξ (zCrit2 ξ) := by
  simp only [psiBranch2_apply, psiBranch3_apply, deltaBranch2_eq_deltaBranch3_zCrit2 hξ]

/-- Derivative coalescence `B₁'(ξ, z_{c1}(ξ)) = B₂'(ξ, z_{c1}(ξ))` for `ξ > ξ₁`. -/
theorem psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 {ξ : ℝ} (hξ : xi1 < ξ) :
    psiBranch1Deriv ξ (zCrit1 ξ) = psiBranch2Deriv ξ (zCrit1 ξ) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rw [psiBranch1Deriv_of_le_zCrit hξ0 (zCrit1_lt_zCrit hξ).le,
    psiBranch2Deriv_of_le_zCrit hξ0 (zCrit1_lt_zCrit hξ).le,
    branchRoot1_zCrit1 hξ, branchRoot2_zCrit1 hξ]

/-- Derivative coalescence `B₂'(ξ, z_{c2}(ξ)) = B₃'(ξ, z_{c2}(ξ))` for `ξ > ξ₁`. -/
theorem psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 {ξ : ℝ} (hξ : xi1 < ξ) :
    psiBranch2Deriv ξ (zCrit2 ξ) = psiBranch3Deriv ξ (zCrit2 ξ) := by
  simp only [psiBranch2Deriv_apply, psiBranch3Deriv_apply,
    branchRoot2_zCrit2 hξ, branchRoot3_zCrit2 hξ]

/-- Strict derivative ordering `B₁'(ξ, z) < B₂'(ξ, z) < B₃'(ξ, z)` on `(z_{c1}(ξ), z_{c2}(ξ))`
for `ξ > ξ₁`. -/
theorem psiBranchDeriv_strictOrder {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    psiBranch1Deriv ξ z < psiBranch2Deriv ξ z ∧ psiBranch2Deriv ξ z < psiBranch3Deriv ξ z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hord := branchRoot_strict_order hξ hz1 hz2
  have hanti := strictAnti_deltaRootDeriv ξ hξ0
  have hd12 : deltaRootDeriv ξ (branchRoot1 ξ z) < deltaRootDeriv ξ (branchRoot2 ξ z) :=
    hanti (hord.2.2.2.1.trans hord.2.2.2.2)
  have hd23 : deltaRootDeriv ξ (branchRoot2 ξ z) < deltaRootDeriv ξ (branchRoot3 ξ z) :=
    hanti (hord.2.1.trans hord.2.2.1)
  rcases le_or_gt z (zCrit ξ) with hzc | hzc
  · rw [psiBranch1Deriv_of_le_zCrit hξ0 hzc, psiBranch2Deriv_of_le_zCrit hξ0 hzc,
      psiBranch3Deriv_of_le_zCrit hξ0 hzc]
    exact ⟨by linarith, by linarith⟩
  · rw [psiBranch1Deriv_of_ge_zCrit hξ0 hzc.le, psiBranch2Deriv_of_ge_zCrit hzc.le,
      psiBranch3Deriv_of_ge_zCrit hzc.le]
    exact ⟨by linarith, by linarith⟩

private lemma branch_sum_pos_of_neg_root {ξ z p : ℝ} (hξ : 0 < ξ) (hz_neg : z < 0)
    (hp_gt : -ξ / 2 < p) (hp_lt : p < 0) (hroot : branchCutLHS ξ z p = 0) :
    0 < deriv (psiMainBranch ξ) z + deltaRootDeriv ξ p := by
  by_cases hz2 : 2 * zCrit ξ ≤ z
  · exact add_pos (deriv_psiMainBranch_pos_of_two_zCrit_le_zero hξ hz2 hz_neg.le)
      (deltaRootDeriv_pos_of_neg hξ hp_lt)
  · push Not at hz2
    have h1 := neg_bound_deriv_psiMainBranch_of_le_two_zCrit hξ hz2.le
    have h2 := deltaRootDeriv_ge_half_exp_of_le_two_zCrit hξ hz2.le hp_gt hroot
    have hexp : Real.exp (-ξ ^ 2 / 4) ≤ Real.exp (-(3 / 16 : ℝ) * ξ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ])
    have hexp_pos : 0 < Real.exp (-ξ ^ 2 / 4) := Real.exp_pos _
    linarith

/-- Strict positivity `0 < B₁'(ξ, z)` on `ℝ` for `0 < ξ ≤ ξ₁`. -/
theorem psiBranch1Deriv_pos_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (z : ℝ) :
    0 < psiBranch1Deriv ξ z := by
  by_cases hzc : zCrit ξ ≤ z
  · rw [psiBranch1Deriv_of_ge_zCrit hξ0 hzc]; exact deriv_psiMainBranch_pos_of_ge_zCrit hξ0 hzc
  · push Not at hzc
    rw [psiBranch1Deriv_of_le_zCrit hξ0 hzc.le]
    have hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 (hzc.trans (zCrit_neg hξ0))
    exact branch_sum_pos_of_neg_root hξ0 (hzc.trans (zCrit_neg hξ0)) hspec.2
      (branchRoot1_neg_of_lt_zCrit hξ0 (Or.inl hξ1) hzc) hspec.1

/-- Strict positivity `0 < B₁'(ξ, z)` on `[z_{c1}(ξ), +∞)` for `ξ > ξ₁`. -/
theorem psiBranch1Deriv_pos_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zCrit1 ξ ≤ z) :
    0 < psiBranch1Deriv ξ z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  by_cases hzc : zCrit ξ ≤ z
  · rw [psiBranch1Deriv_of_ge_zCrit hξ0 hzc]; exact deriv_psiMainBranch_pos_of_ge_zCrit hξ0 hzc
  · push Not at hzc
    rw [psiBranch1Deriv_of_le_zCrit hξ0 hzc.le]
    exact add_pos (deriv_psiMainBranch_pos_of_ge_zCrit1 hξ hz)
      (deltaRootDeriv_pos_of_neg hξ0 (branchRoot1_neg_of_lt_zCrit hξ0 (Or.inr hz) hzc))

/-- Strict positivity `0 < B₂'(ξ, z)` on `[z_{c1}(ξ), z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem psiBranch2Deriv_pos {ξ z : ℝ} (hξ : xi1 < ξ) (hz1 : zCrit1 ξ ≤ z) (hz2 : z ≤ zCrit2 ξ) :
    0 < psiBranch2Deriv ξ z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · rw [← psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ]
    exact psiBranch1Deriv_pos_of_gt_xi1 hξ le_rfl
  · rcases eq_or_lt_of_le hz2 with rfl | hz2'
    · have h1 := psiBranch1Deriv_pos_of_gt_xi1 hξ hz1'.le
      have hspec1 := branchRoot1_spec_of_gt_xi1 hξ hz1'.le (zCrit2_neg hξ)
      have hlt_roots : branchRoot2 ξ (zCrit2 ξ) < branchRoot1 ξ (zCrit2 ξ) := by
        rw [branchRoot2_zCrit2 hξ]
        exact (turningPoints_ordered hξ).2.1.trans_le hspec1.2
      have hd := strictAnti_deltaRootDeriv ξ hξ0 hlt_roots
      rcases le_or_gt (zCrit2 ξ) (zCrit ξ) with hzc | hzc
      · rw [psiBranch1Deriv_of_le_zCrit hξ0 hzc] at h1
        rw [psiBranch2Deriv_of_le_zCrit hξ0 hzc]; linarith
      · rw [psiBranch1Deriv_of_ge_zCrit hξ0 hzc.le] at h1
        rw [psiBranch2Deriv_of_ge_zCrit hzc.le]; linarith
    · exact (psiBranch1Deriv_pos_of_gt_xi1 hξ hz1'.le).trans
        (psiBranchDeriv_strictOrder hξ hz1' hz2').1

/-- Strict positivity `0 < B₃'(ξ, z)` on `(-∞, z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem psiBranch3Deriv_pos {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit2 ξ) :
    0 < psiBranch3Deriv ξ z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rcases le_or_gt (zCrit1 ξ) z with hz1 | hz1
  · rcases eq_or_lt_of_le hz1 with rfl | hz1'
    · have h2 := psiBranch2Deriv_pos hξ le_rfl (zCrit1_lt_zCrit2 hξ).le
      have hzc := zCrit1_lt_zCrit hξ
      have hspec3 := branchRoot3_spec_of_gt_xi1 hξ (zCrit1_lt_zCrit2 hξ).le
      have hlt_roots : branchRoot3 ξ (zCrit1 ξ) < branchRoot2 ξ (zCrit1 ξ) := by
        rw [branchRoot2_zCrit1 hξ]
        exact hspec3.2.2.trans_lt (turningPoints_ordered hξ).2.1
      have hd := strictAnti_deltaRootDeriv ξ hξ0 hlt_roots
      rw [psiBranch2Deriv_of_le_zCrit hξ0 hzc.le] at h2
      rw [psiBranch3Deriv_of_le_zCrit hξ0 hzc.le]; linarith
    · rcases eq_or_lt_of_le hz with rfl | hz2'
      · rw [← psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
        exact psiBranch2Deriv_pos hξ hz1'.le le_rfl
      · exact (psiBranch2Deriv_pos hξ hz1'.le hz).trans
          (psiBranchDeriv_strictOrder hξ hz1' hz2').2
  · have hzc : z < zCrit ξ := hz1.trans (zCrit1_lt_zCrit hξ)
    rw [psiBranch3Deriv_of_le_zCrit hξ0 hzc.le]
    have hspec := branchRoot3_spec_of_gt_xi1 hξ hz
    exact branch_sum_pos_of_neg_root hξ0 (hz.trans_lt (zCrit2_neg hξ)) hspec.2.1
      (hspec.2.2.trans_lt ((turningPoints_ordered hξ).2.1.trans (turningPoints_ordered hξ).2.2))
      hspec.1

end Papers.arxiv_2307_15041
end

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

public import Papers.arxiv_2307_15041.BranchRange
public import Papers.arxiv_2307_15041.ZeroPositionLegendre

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Legendre Rate Functions `Φ̂_ξ(Z)` and `Φ_ξ(H)` and Global Differentiability

This module extends `Papers.«arxiv-2307.15041».BranchRange` and
`Papers.«arxiv-2307.15041».ZeroPositionLegendre` to construct the branch inverse selector
`invZCont`, the complete parametric Legendre rate functions `Φ̂_ξ(Z)` (`phiHatCont`) and
`Φ_ξ(H) = Φ̂_ξ(e^H)` (`phiCont`), their Beta random-walk rescalings `rwPhiHatCont` and
`rwPhiCont` (Eq. (14)), and global differentiability `Φ̂_ξ'(Z) = -z` across branch boundaries in
`arXiv:2307.15041v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».branchInv0`, `Papers.«arxiv-2307.15041».branchInv1Le`,
  `Papers.«arxiv-2307.15041».branchInv1Gt`, `Papers.«arxiv-2307.15041».branchInv2`,
  `Papers.«arxiv-2307.15041».branchInv3`, `Papers.«arxiv-2307.15041».invZCont`: unique branch
  inverse selectors mapping `Z ∈ (0, 1)` to the corresponding saddle parameter `z`.
* `Papers.«arxiv-2307.15041».phiHatCont`, `Papers.«arxiv-2307.15041».phiCont`,
  `Papers.«arxiv-2307.15041».rwPhiHatCont`, `Papers.«arxiv-2307.15041».rwPhiCont`: continuum and
  Beta random-walk rate functions for all `ξ ≥ 0`.
* `Papers.«arxiv-2307.15041».hasDerivAt_phiHatCont`,
  `Papers.«arxiv-2307.15041».continuousOn_phiHatCont`,
  `Papers.«arxiv-2307.15041».continuousOn_invZCont`: global differentiability `Φ̂_ξ'(Z) = -z(Z)`
  and continuity on `(0, 1)`, including across `Z_c`, `Z_{c1}`, and `Z_{c2}`.

## Source correspondence

* Section III.B, L268–270 (Eq. (14)): `rwPhiHatCont`, `rwPhiCont`, `rwPhiCont_eq_parametric`.
* Section III.E, L531–573 (`\eqref{eq:ParametricRepresentationZ}`, Table I):
  `phiHatCont_zero_param`, `phiCont_zero_param`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Branch Inverse Selectors and Continuity Helpers -/

private lemma continuousOn_inv_of_strictMonoOn_loc {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : Convex ℝ s) (hf : StrictMonoOn f s)
    (hg : ∀ z ∈ t, g z ∈ s ∧ f (g z) = z) : ContinuousOn g t := by
  intro z₀ hz₀; rw [Metric.continuousWithinAt_iff]; intro ε hε; obtain ⟨hg₀, hfg₀⟩ := hg z₀ hz₀
  have hlo : ∃ δ₁ > 0, ∀ z ∈ t, z₀ - δ₁ < z → g z₀ - ε < g z := by
    by_cases hq : ∃ q ∈ s, q < g z₀
    · obtain ⟨q, hqm, hql⟩ := hq; set p₁ := max q (g z₀ - ε / 2)
      have hp₁l : p₁ < g z₀ := max_lt hql (by linarith)
      have hp₁m : p₁ ∈ s := hs.ordConnected.out hqm hg₀ ⟨le_max_left _ _, hp₁l.le⟩
      refine ⟨z₀ - f p₁, sub_pos.mpr (hfg₀ ▸ hf hp₁m hg₀ hp₁l), fun z hz _ ↦ ?_⟩
      by_contra hle; push Not at hle
      linarith [hf.monotoneOn (hg z hz).1 hp₁m
        (hle.trans (by linarith [le_max_right q (g z₀ - ε / 2)])), (hg z hz).2]
    · push Not at hq; exact ⟨1, one_pos, fun z hz _ ↦ by linarith [hq (g z) (hg z hz).1]⟩
  have hhi : ∃ δ₂ > 0, ∀ z ∈ t, z < z₀ + δ₂ → g z < g z₀ + ε := by
    by_cases hr : ∃ r ∈ s, g z₀ < r
    · obtain ⟨r, hrm, hrg⟩ := hr; set p₂ := min r (g z₀ + ε / 2)
      have hp₂g : g z₀ < p₂ := lt_min hrg (by linarith)
      have hp₂m : p₂ ∈ s := hs.ordConnected.out hg₀ hrm ⟨hp₂g.le, min_le_left _ _⟩
      refine ⟨f p₂ - z₀, sub_pos.mpr (hfg₀ ▸ hf hg₀ hp₂m hp₂g), fun z hz _ ↦ ?_⟩
      by_contra hge; push Not at hge
      linarith [hf.monotoneOn hp₂m (hg z hz).1
        (by linarith [min_le_right r (g z₀ + ε / 2)] : p₂ ≤ g z), (hg z hz).2]
    · push Not at hr; exact ⟨1, one_pos, fun z hz _ ↦ by linarith [hr (g z) (hg z hz).1]⟩
  obtain ⟨δ₁, hδ₁, hlo'⟩ := hlo; obtain ⟨δ₂, hδ₂, hhi'⟩ := hhi
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hd ↦ ?_⟩; rw [Real.dist_eq, abs_lt] at hd ⊢
  exact ⟨by linarith [hlo' z hz (by linarith [min_le_left δ₁ δ₂])],
    by linarith [hhi' z hz (by linarith [min_le_right δ₁ δ₂])]⟩

private lemma continuousOn_inv_of_strictAntiOn_loc {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : Convex ℝ s) (hf : StrictAntiOn f s)
    (hg : ∀ z ∈ t, g z ∈ s ∧ f (g z) = z) : ContinuousOn g t := by
  have hc : ContinuousOn (fun y : ℝ ↦ g (-y)) ((-·) ⁻¹' t) :=
    continuousOn_inv_of_strictMonoOn_loc hs (fun _ h1 _ h2 hlt ↦ neg_lt_neg (hf h1 h2 hlt))
      fun y hy ↦ ⟨(hg (-y) hy).1, by simp [(hg (-y) hy).2]⟩
  simpa [Function.comp_def] using hc.comp continuousOn_neg fun _ hz ↦ by simpa using hz

/-- Unique inverse `z = (Ψ_0')⁻¹(Z)` for `ξ = 0` and `Z ∈ (0, 1)`. -/
def branchInv0 (Z : ℝ) : ℝ :=
  if hZ : Z ∈ Ioo 0 1 then Classical.choose (existsUnique_deriv_psiMainBranch_zero hZ) else 0

/-- Specification of `branchInv0`: `Ψ_0'(branchInv0 Z) = Z` for `Z ∈ (0, 1)`. -/
theorem branchInv0_spec {Z : ℝ} (hZ : Z ∈ Ioo 0 1) :
    deriv (psiMainBranch 0) (branchInv0 Z) = Z := by
  unfold branchInv0; simp only [hZ, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_deriv_psiMainBranch_zero hZ)).1

/-- Uniqueness characterization of `branchInv0`: if `Ψ_0'(z) = Z`, then `branchInv0 Z = z`. -/
theorem branchInv0_eq {z Z : ℝ} (hZ : Z ∈ Ioo 0 1)
    (hz : deriv (psiMainBranch 0) z = Z) : branchInv0 Z = z :=
  strictAnti_deriv_psiMainBranch_zero.injective ((branchInv0_spec hZ).trans hz.symm)

/-- Strict anti-monotonicity of `branchInv0` on `(0, 1)`. -/
theorem strictAntiOn_branchInv0 : StrictAntiOn branchInv0 (Ioo 0 1) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · linarith [branchInv0_spec hZ₁, branchInv0_spec hZ₂, congrArg (deriv (psiMainBranch 0)) heq]
  · linarith [strictAnti_deriv_psiMainBranch_zero hgt, branchInv0_spec hZ₁, branchInv0_spec hZ₂]

/-- Continuity of `branchInv0` on `(0, 1)`. -/
theorem continuousOn_branchInv0 : ContinuousOn branchInv0 (Ioo 0 1) :=
  continuousOn_inv_of_strictAntiOn_loc convex_univ
    (strictAnti_deriv_psiMainBranch_zero.strictAntiOn univ)
    fun _ hZ ↦ ⟨trivial, branchInv0_spec hZ⟩

/-- Unique inverse `z = (B₁'(ξ, ·))⁻¹(Z)` for `0 < ξ ≤ ξ₁` and `Z ∈ (0, 1)`. -/
def branchInv1Le (ξ Z : ℝ) : ℝ :=
  if h : 0 < ξ ∧ ξ ≤ xi1 ∧ Z ∈ Ioo 0 1 then
    Classical.choose (existsUnique_psiBranch1Deriv_of_le_xi1 h.1 h.2.1 h.2.2)
  else 0

/-- Specification of `branchInv1Le`: `B₁'(ξ, branchInv1Le ξ Z) = Z` for `0 < ξ ≤ ξ₁`,
`Z ∈ (0, 1)`. -/
theorem branchInv1Le_spec {ξ Z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (hZ : Z ∈ Ioo 0 1) :
    psiBranch1Deriv ξ (branchInv1Le ξ Z) = Z := by
  unfold branchInv1Le; simp only [hξ0, hξ1, hZ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_psiBranch1Deriv_of_le_xi1 hξ0 hξ1 hZ)).1

/-- Uniqueness characterization of `branchInv1Le`: if `B₁'(ξ, z) = Z`, then
`branchInv1Le ξ Z = z`. -/
theorem branchInv1Le_eq {ξ z Z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : psiBranch1Deriv ξ z = Z) : branchInv1Le ξ Z = z := by
  have hZ : Z ∈ Ioo 0 1 := hz ▸ psiBranch1Deriv_mem_Ioo_of_le_xi1 hξ0 hξ1 z
  exact (strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1).injective
    ((branchInv1Le_spec hξ0 hξ1 hZ).trans hz.symm)

/-- Strict anti-monotonicity of `branchInv1Le ξ` on `(0, 1)` for `0 < ξ ≤ ξ₁`. -/
theorem strictAntiOn_branchInv1Le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    StrictAntiOn (branchInv1Le ξ) (Ioo 0 1) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · linarith [branchInv1Le_spec hξ0 hξ1 hZ₁, branchInv1Le_spec hξ0 hξ1 hZ₂,
      congrArg (psiBranch1Deriv ξ) heq]
  · linarith [strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1 hgt,
      branchInv1Le_spec hξ0 hξ1 hZ₁, branchInv1Le_spec hξ0 hξ1 hZ₂]

/-- Continuity of `branchInv1Le ξ` on `(0, 1)` for `0 < ξ ≤ ξ₁`. -/
theorem continuousOn_branchInv1Le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    ContinuousOn (branchInv1Le ξ) (Ioo 0 1) :=
  continuousOn_inv_of_strictAntiOn_loc convex_univ
    ((strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1).strictAntiOn univ)
    fun _ hZ ↦ ⟨trivial, branchInv1Le_spec hξ0 hξ1 hZ⟩

/-- Unique primary-branch inverse `z ∈ [z_{c1}(ξ), +∞)` for `ξ > ξ₁` and `Z ∈ (0, Z_{c1}(ξ)]`. -/
def branchInv1Gt (ξ Z : ℝ) : ℝ :=
  if h : xi1 < ξ ∧ Z ∈ Ioc 0 (critZ1 ξ) then
    Classical.choose (existsUnique_psiBranch1Deriv_of_gt_xi1 h.1 h.2)
  else 0

/-- Specification of `branchInv1Gt`. -/
theorem branchInv1Gt_spec {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ : Z ∈ Ioc 0 (critZ1 ξ)) :
    branchInv1Gt ξ Z ∈ Ici (zCrit1 ξ) ∧ psiBranch1Deriv ξ (branchInv1Gt ξ Z) = Z := by
  unfold branchInv1Gt; simp only [hξ, hZ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_psiBranch1Deriv_of_gt_xi1 hξ hZ)).1

/-- Uniqueness characterization of `branchInv1Gt`. -/
theorem branchInv1Gt_eq {ξ z Z : ℝ} (hξ : xi1 < ξ) (hz_dom : z ∈ Ici (zCrit1 ξ))
    (hz : psiBranch1Deriv ξ z = Z) : branchInv1Gt ξ Z = z := by
  have hZ : Z ∈ Ioc 0 (critZ1 ξ) := by
    refine ⟨hz ▸ psiBranch1Deriv_pos_of_gt_xi1 hξ hz_dom, ?_⟩
    rw [← hz, critZ1_def]
    exact (strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ).antitoneOn le_rfl hz_dom hz_dom
  have hspec := branchInv1Gt_spec hξ hZ
  exact (strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ).injOn hspec.1 hz_dom (hspec.2.trans hz.symm)

/-- Endpoint evaluation `branchInv1Gt ξ (critZ1 ξ) = zCrit1 ξ` for `ξ > ξ₁`. -/
@[simp]
theorem branchInv1Gt_critZ1 {ξ : ℝ} (hξ : xi1 < ξ) : branchInv1Gt ξ (critZ1 ξ) = zCrit1 ξ :=
  branchInv1Gt_eq hξ le_rfl (critZ1_def ξ).symm

/-- Strict anti-monotonicity of `branchInv1Gt ξ` on `(0, Z_{c1}(ξ)]` for `ξ > ξ₁`. -/
theorem strictAntiOn_branchInv1Gt {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (branchInv1Gt ξ) (Ioc 0 (critZ1 ξ)) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  have hs1 := branchInv1Gt_spec hξ hZ₁; have hs2 := branchInv1Gt_spec hξ hZ₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · linarith [hs1.2, hs2.2, congrArg (psiBranch1Deriv ξ) heq]
  · linarith [strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ hs1.1 hs2.1 hgt, hs1.2, hs2.2]

/-- Continuity of `branchInv1Gt ξ` on `(0, Z_{c1}(ξ)]` for `ξ > ξ₁`. -/
theorem continuousOn_branchInv1Gt {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (branchInv1Gt ξ) (Ioc 0 (critZ1 ξ)) :=
  continuousOn_inv_of_strictAntiOn_loc (convex_Ici _) (strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ)
    fun _ hZ ↦ branchInv1Gt_spec hξ hZ

/-- Unique middle-branch inverse `z ∈ (z_{c1}(ξ), z_{c2}(ξ)]` for `ξ > ξ₁`,
`Z ∈ (Z_{c1}(ξ), Z_{c2}(ξ)]`. -/
def branchInv2 (ξ Z : ℝ) : ℝ :=
  if h : xi1 < ξ ∧ Z ∈ Ioc (critZ1 ξ) (critZ2 ξ) then
    Classical.choose (existsUnique_psiBranch2Deriv h.1 h.2)
  else 0

/-- Specification of `branchInv2`. -/
theorem branchInv2_spec {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ : Z ∈ Ioc (critZ1 ξ) (critZ2 ξ)) :
    branchInv2 ξ Z ∈ Ioc (zCrit1 ξ) (zCrit2 ξ) ∧ psiBranch2Deriv ξ (branchInv2 ξ Z) = Z := by
  unfold branchInv2; simp only [hξ, hZ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_psiBranch2Deriv hξ hZ)).1

/-- Uniqueness characterization of `branchInv2`. -/
theorem branchInv2_eq {ξ z Z : ℝ} (hξ : xi1 < ξ) (hz_dom : z ∈ Ioc (zCrit1 ξ) (zCrit2 ξ))
    (hz : psiBranch2Deriv ξ z = Z) : branchInv2 ξ Z = z := by
  have hmono := strictMonoOn_psiBranch2Deriv hξ
  have hz12 : zCrit1 ξ < zCrit2 ξ := zCrit1_lt_zCrit2 hξ
  have hZ : Z ∈ Ioc (critZ1 ξ) (critZ2 ξ) := by
    refine ⟨?_, ?_⟩
    · rw [← hz, critZ1_def, psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ]
      exact hmono ⟨le_rfl, hz12.le⟩ ⟨hz_dom.1.le, hz_dom.2⟩ hz_dom.1
    · rw [← hz, critZ2_def]
      exact hmono.monotoneOn ⟨hz_dom.1.le, hz_dom.2⟩ ⟨hz12.le, le_rfl⟩ hz_dom.2
  have hspec := branchInv2_spec hξ hZ
  exact hmono.injOn ⟨hspec.1.1.le, hspec.1.2⟩ ⟨hz_dom.1.le, hz_dom.2⟩ (hspec.2.trans hz.symm)

/-- Endpoint evaluation `branchInv2 ξ (critZ2 ξ) = zCrit2 ξ` for `ξ > ξ₁`. -/
@[simp]
theorem branchInv2_critZ2 {ξ : ℝ} (hξ : xi1 < ξ) : branchInv2 ξ (critZ2 ξ) = zCrit2 ξ :=
  branchInv2_eq hξ ⟨zCrit1_lt_zCrit2 hξ, le_rfl⟩ (critZ2_def ξ).symm

/-- Strict monotonicity of `branchInv2 ξ` on `(Z_{c1}(ξ), Z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem strictMonoOn_branchInv2 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (branchInv2 ξ) (Ioc (critZ1 ξ) (critZ2 ξ)) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  have hs1 := branchInv2_spec hξ hZ₁; have hs2 := branchInv2_spec hξ hZ₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · linarith [hs1.2, hs2.2, congrArg (psiBranch2Deriv ξ) heq]
  · linarith [strictMonoOn_psiBranch2Deriv hξ ⟨hs2.1.1.le, hs2.1.2⟩ ⟨hs1.1.1.le, hs1.1.2⟩ hgt,
      hs1.2, hs2.2]

/-- Unique lower-branch inverse `z ∈ (-∞, z_{c2}(ξ))` for `ξ > ξ₁` and `Z ∈ (Z_{c2}(ξ), 1)`. -/
def branchInv3 (ξ Z : ℝ) : ℝ :=
  if h : xi1 < ξ ∧ Z ∈ Ioo (critZ2 ξ) 1 then
    Classical.choose (existsUnique_psiBranch3Deriv h.1 h.2)
  else 0

/-- Specification of `branchInv3`. -/
theorem branchInv3_spec {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ : Z ∈ Ioo (critZ2 ξ) 1) :
    branchInv3 ξ Z ∈ Iio (zCrit2 ξ) ∧ psiBranch3Deriv ξ (branchInv3 ξ Z) = Z := by
  unfold branchInv3; simp only [hξ, hZ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_psiBranch3Deriv hξ hZ)).1

/-- Uniqueness characterization of `branchInv3`. -/
theorem branchInv3_eq {ξ z Z : ℝ} (hξ : xi1 < ξ) (hz_dom : z ∈ Iio (zCrit2 ξ))
    (hz : psiBranch3Deriv ξ z = Z) : branchInv3 ξ Z = z := by
  have hanti := strictAntiOn_psiBranch3Deriv hξ
  have hZ : Z ∈ Ioo (critZ2 ξ) 1 := by
    refine ⟨?_, hz ▸ (psiBranch3Deriv_mem_Ioo hξ (mem_Iio.mp hz_dom).le).2⟩
    rw [← hz, critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
    exact hanti (mem_Iio.mp hz_dom).le le_rfl hz_dom
  have hspec := branchInv3_spec hξ hZ
  exact hanti.injOn (mem_Iio.mp hspec.1).le (mem_Iio.mp hz_dom).le (hspec.2.trans hz.symm)

/-- Strict anti-monotonicity of `branchInv3 ξ` on `(Z_{c2}(ξ), 1)` for `ξ > ξ₁`. -/
theorem strictAntiOn_branchInv3 {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (branchInv3 ξ) (Ioo (critZ2 ξ) 1) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  have hs1 := branchInv3_spec hξ hZ₁; have hs2 := branchInv3_spec hξ hZ₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · linarith [hs1.2, hs2.2, congrArg (psiBranch3Deriv ξ) heq]
  · linarith [strictAntiOn_psiBranch3Deriv hξ (mem_Iio.mp hs1.1).le (mem_Iio.mp hs2.1).le hgt,
      hs1.2, hs2.2]

/-- Global canonical inverse saddle parameter `z(ξ, Z)` across `(0, 1)` for `ξ ≥ 0`. -/
def invZCont (ξ Z : ℝ) : ℝ :=
  if ξ ≤ 0 then branchInv0 Z
  else if ξ ≤ xi1 then branchInv1Le ξ Z
  else if Z ≤ critZ1 ξ then branchInv1Gt ξ Z
  else if Z ≤ critZ2 ξ then branchInv2 ξ Z
  else branchInv3 ξ Z

/-- Unfolding of `invZCont` at `ξ = 0`. -/
theorem invZCont_zero_param (Z : ℝ) : invZCont 0 Z = branchInv0 Z := by
  unfold invZCont; simp

/-- Evaluation of `invZCont` for `0 < ξ ≤ ξ₁`. -/
theorem invZCont_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (Z : ℝ) :
    invZCont ξ Z = branchInv1Le ξ Z := by
  unfold invZCont; simp [hξ0.not_ge, hξ1]

/-- Evaluation of `invZCont` for `ξ > ξ₁` and `Z ≤ critZ1 ξ`. -/
theorem invZCont_of_gt_xi1_left {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ : Z ≤ critZ1 ξ) :
    invZCont ξ Z = branchInv1Gt ξ Z := by
  unfold invZCont; simp [(xi1_pos.trans hξ).not_ge, hξ.not_ge, hZ]

/-- Evaluation of `invZCont` for `ξ > ξ₁` and `critZ1 ξ < Z ≤ critZ2 ξ`. -/
theorem invZCont_of_gt_xi1_middle {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ1 : critZ1 ξ < Z)
    (hZ2 : Z ≤ critZ2 ξ) : invZCont ξ Z = branchInv2 ξ Z := by
  unfold invZCont; simp [(xi1_pos.trans hξ).not_ge, hξ.not_ge, hZ1.not_ge, hZ2]

/-- Evaluation of `invZCont` for `ξ > ξ₁` and `critZ2 ξ < Z`. -/
theorem invZCont_of_gt_xi1_right {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ2 : critZ2 ξ < Z) :
    invZCont ξ Z = branchInv3 ξ Z := by
  have hZ1 : critZ1 ξ < Z := (critZ1_lt_critZ2 hξ).trans hZ2
  unfold invZCont; simp [(xi1_pos.trans hξ).not_ge, hξ.not_ge, hZ1.not_ge, hZ2.not_ge]

/-- Continuity of `invZCont ξ` on `(0, 1)` for every `ξ ≥ 0`. -/
theorem continuousOn_invZCont {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ContinuousOn (invZCont ξ) (Ioo 0 1) := by
  rcases eq_or_lt_of_le hξ with rfl | hξ0
  · exact continuousOn_branchInv0.congr fun _ _ ↦ invZCont_zero_param _
  · rcases le_or_gt ξ xi1 with hξ1 | hξ1
    · exact (continuousOn_branchInv1Le hξ0 hξ1).congr fun _ _ ↦ invZCont_of_le_xi1 hξ0 hξ1 _
    · have hc := critZ_chain_of_gt_xi1 hξ1
      have hcov : Ioo 0 1 = Ioc 0 (critZ1 ξ) ∪
          (Icc (critZ1 ξ) (critZ2 ξ) ∪ Ico (critZ2 ξ) 1) := by
        ext Z; simp only [mem_Ioo, mem_union, mem_Ioc, mem_Icc, mem_Ico]; constructor <;> intro h
        · rcases le_or_gt Z (critZ1 ξ) with h1 | h1
          · exact Or.inl ⟨h.1, h1⟩
          · rcases le_or_gt Z (critZ2 ξ) with h2 | h2
            · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
            · exact Or.inr (Or.inr ⟨h2.le, h.2⟩)
        · rcases h with h | h | h
          · exact ⟨h.1, h.2.trans_lt (hc.2.2.1.trans hc.2.2.2)⟩
          · exact ⟨(hc.1.trans hc.2.1).trans_le h.1, h.2.trans_lt hc.2.2.2⟩
          · exact ⟨(hc.1.trans (hc.2.1.trans hc.2.2.1)).trans_le h.1, h.2⟩
      have hleft : ContinuousOn (invZCont ξ) (Ioc 0 (critZ1 ξ)) :=
        (continuousOn_branchInv1Gt hξ1).congr fun _ hZ ↦ invZCont_of_gt_xi1_left hξ1 hZ.2
      have hmid : ContinuousOn (invZCont ξ) (Icc (critZ1 ξ) (critZ2 ξ)) := by
        refine (continuousOn_inv_of_strictMonoOn_loc (convex_Icc _ _)
          (strictMonoOn_psiBranch2Deriv hξ1) (t := Icc (critZ1 ξ) (critZ2 ξ))
          (g := invZCont ξ) fun Z hZ ↦ ?_)
        rcases eq_or_lt_of_le hZ.1 with rfl | hZ1
        · rw [invZCont_of_gt_xi1_left hξ1 le_rfl, branchInv1Gt_critZ1 hξ1]
          exact ⟨⟨le_rfl, (zCrit1_lt_zCrit2 hξ1).le⟩,
            by rw [← psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ1, critZ1_def]⟩
        · rw [invZCont_of_gt_xi1_middle hξ1 hZ1 hZ.2]
          have hs := branchInv2_spec hξ1 ⟨hZ1, hZ.2⟩
          exact ⟨⟨hs.1.1.le, hs.1.2⟩, hs.2⟩
      have hright : ContinuousOn (invZCont ξ) (Ico (critZ2 ξ) 1) := by
        refine (continuousOn_inv_of_strictAntiOn_loc (convex_Iic _)
          (strictAntiOn_psiBranch3Deriv hξ1) (t := Ico (critZ2 ξ) 1)
          (g := invZCont ξ) fun Z hZ ↦ ?_)
        rcases eq_or_lt_of_le hZ.1 with rfl | hZ2
        · rw [invZCont_of_gt_xi1_middle hξ1 (critZ1_lt_critZ2 hξ1) le_rfl,
            branchInv2_critZ2 hξ1]
          exact ⟨le_rfl, by rw [← psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ1, critZ2_def]⟩
        · rw [invZCont_of_gt_xi1_right hξ1 hZ2]
          have hs := branchInv3_spec hξ1 ⟨hZ2, hZ.2⟩
          exact ⟨(mem_Iio.mp hs.1).le, hs.2⟩
      have h_contAt : ∀ Z ∈ Ioo 0 1, ContinuousAt (invZCont ξ) Z := by
        intro Z hZ
        rcases lt_trichotomy Z (critZ1 ξ) with hZ1 | rfl | hZ1
        · exact (hleft Z ⟨hZ.1, hZ1.le⟩).continuousAt
            (Filter.mem_of_superset (Ioo_mem_nhds hZ.1 hZ1) Ioo_subset_Ioc_self)
        · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
          · have hL := hleft (critZ1 ξ) ⟨hc.1.trans hc.2.1, le_rfl⟩
            rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem'
              (nhdsWithin_le_nhds (Ioi_mem_nhds (hc.1.trans hc.2.1))), Set.inter_comm,
              Ioi_inter_Iic]
            exact hL
          · have hM := hmid (critZ1 ξ) ⟨le_rfl, hc.2.2.1.le⟩
            rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem'
              (nhdsWithin_le_nhds (Iio_mem_nhds hc.2.2.1))]
            exact hM.mono (fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
        · rcases lt_trichotomy Z (critZ2 ξ) with hZ2 | rfl | hZ2
          · exact (hmid Z ⟨hZ1.le, hZ2.le⟩).continuousAt
              (Filter.mem_of_superset (Ioo_mem_nhds hZ1 hZ2) Ioo_subset_Icc_self)
          · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
            · have hM := hmid (critZ2 ξ) ⟨hc.2.2.1.le, le_rfl⟩
              rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem'
                (nhdsWithin_le_nhds (Ioi_mem_nhds hc.2.2.1)), Set.inter_comm]
              exact hM.mono (fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
            · have hR := hright (critZ2 ξ) ⟨le_rfl, hc.2.2.2⟩
              rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem'
                (nhdsWithin_le_nhds (Iio_mem_nhds hc.2.2.2))]
              exact hR
          · exact (hright Z ⟨hZ2.le, hZ.2⟩).continuousAt
              (Filter.mem_of_superset (Ioo_mem_nhds hZ2 hZ.2) Ioo_subset_Ico_self)
      exact fun Z hZ ↦ (h_contAt Z hZ).continuousWithinAt

/-- Endpoint value `invZCont ξ (critZ1 ξ) = zCrit1 ξ` for `ξ > ξ₁`. -/
@[simp]
theorem invZCont_critZ1 {ξ : ℝ} (hξ : xi1 < ξ) : invZCont ξ (critZ1 ξ) = zCrit1 ξ := by
  rw [invZCont_of_gt_xi1_left hξ le_rfl, branchInv1Gt_critZ1 hξ]

/-- Endpoint value `invZCont ξ (critZ2 ξ) = zCrit2 ξ` for `ξ > ξ₁`. -/
@[simp]
theorem invZCont_critZ2 {ξ : ℝ} (hξ : xi1 < ξ) : invZCont ξ (critZ2 ξ) = zCrit2 ξ := by
  rw [invZCont_of_gt_xi1_middle hξ (critZ1_lt_critZ2 hξ) le_rfl, branchInv2_critZ2 hξ]

/-- Strict anti-monotonicity of `invZCont ξ` on `(0, 1)` for `0 ≤ ξ ≤ ξ₁`. -/
theorem strictAntiOn_invZCont_of_le_xi1 {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ xi1) :
    StrictAntiOn (invZCont ξ) (Ioo 0 1) := by
  rcases eq_or_lt_of_le hξ0 with rfl | hpos
  · exact strictAntiOn_branchInv0.congr fun _ _ ↦ (invZCont_zero_param _).symm
  · exact (strictAntiOn_branchInv1Le hpos hξ1).congr fun _ _ ↦ (invZCont_of_le_xi1 hpos hξ1 _).symm

/-- Strict anti-monotonicity of `invZCont ξ` on `(0, Z_{c1}(ξ)]` for `ξ > ξ₁`. -/
theorem strictAntiOn_invZCont_left {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (invZCont ξ) (Ioc 0 (critZ1 ξ)) :=
  (strictAntiOn_branchInv1Gt hξ).congr fun _ hZ ↦ (invZCont_of_gt_xi1_left hξ hZ.2).symm

/-- Strict monotonicity of `invZCont ξ` on `[Z_{c1}(ξ), Z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem strictMonoOn_invZCont_middle {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (invZCont ξ) (Icc (critZ1 ξ) (critZ2 ξ)) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  rcases eq_or_lt_of_le hZ₁.1 with rfl | h1
  · have h2 : critZ1 ξ < Z₂ := hlt
    rw [invZCont_critZ1 hξ, invZCont_of_gt_xi1_middle hξ h2 hZ₂.2]
    exact (branchInv2_spec hξ ⟨h2, hZ₂.2⟩).1.1
  · have h2 : critZ1 ξ < Z₂ := h1.trans hlt
    rw [invZCont_of_gt_xi1_middle hξ h1 hZ₁.2, invZCont_of_gt_xi1_middle hξ h2 hZ₂.2]
    exact strictMonoOn_branchInv2 hξ ⟨h1, hZ₁.2⟩ ⟨h2, hZ₂.2⟩ hlt

/-- Strict anti-monotonicity of `invZCont ξ` on `[Z_{c2}(ξ), 1)` for `ξ > ξ₁`. -/
theorem strictAntiOn_invZCont_right {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (invZCont ξ) (Ico (critZ2 ξ) 1) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  rcases eq_or_lt_of_le hZ₁.1 with rfl | h1
  · have h2 : critZ2 ξ < Z₂ := hlt
    rw [invZCont_critZ2 hξ, invZCont_of_gt_xi1_right hξ h2]
    exact (branchInv3_spec hξ ⟨h2, hZ₂.2⟩).1
  · have h2 : critZ2 ξ < Z₂ := h1.trans hlt
    rw [invZCont_of_gt_xi1_right hξ h1, invZCont_of_gt_xi1_right hξ h2]
    exact strictAntiOn_branchInv3 hξ ⟨h1, hZ₁.2⟩ ⟨h2, hZ₂.2⟩ hlt

/-! ### 2. Continuum and Beta RW Rate Functions `Φ̂_ξ(Z)`, `Φ_ξ(H)`, `Φ̂_ξ^RW(Z)`, `Φ_ξ^RW(H)` -/

/-- Continuum Legendre rate function `Φ̂_ξ(Z)` on `(0, 1)` for `ξ ≥ 0`. -/
def phiHatCont (ξ Z : ℝ) : ℝ :=
  (if ξ ≤ 0 then psiMainBranch 0 (invZCont ξ Z)
   else if ξ ≤ xi1 then psiBranch1 ξ (invZCont ξ Z)
   else if Z ≤ critZ1 ξ then psiBranch1 ξ (invZCont ξ Z)
   else if Z ≤ critZ2 ξ then psiBranch2 ξ (invZCont ξ Z)
   else psiBranch3 ξ (invZCont ξ Z)) - invZCont ξ Z * Z

/-- Definitional unfolding of `phiHatCont`. -/
theorem phiHatCont_def (ξ Z : ℝ) :
    phiHatCont ξ Z =
      (if ξ ≤ 0 then psiMainBranch 0 (invZCont ξ Z)
       else if ξ ≤ xi1 then psiBranch1 ξ (invZCont ξ Z)
       else if Z ≤ critZ1 ξ then psiBranch1 ξ (invZCont ξ Z)
       else if Z ≤ critZ2 ξ then psiBranch2 ξ (invZCont ξ Z)
       else psiBranch3 ξ (invZCont ξ Z)) - invZCont ξ Z * Z := by
  unfold phiHatCont; rfl

/-- Evaluation of `phiHatCont` at `ξ = 0`, recovering `phiHatZero Z` on `(0, 1)`. -/
theorem phiHatCont_zero_param {Z : ℝ} (hZ : Z ∈ Ioo 0 1) :
    phiHatCont 0 Z = phiHatZero Z := by
  rw [phiHatCont_def, invZCont_zero_param]
  simp only [le_rfl, ↓reduceIte]
  conv_rhs => rw [← branchInv0_spec hZ]
  rw [phiHatZero_deriv_eq, branchInv0_spec hZ]

/-- Evaluation of `phiHatCont` for `0 < ξ ≤ ξ₁`. -/
theorem phiHatCont_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (Z : ℝ) :
    phiHatCont ξ Z = psiBranch1 ξ (branchInv1Le ξ Z) - branchInv1Le ξ Z * Z := by
  rw [phiHatCont_def, invZCont_of_le_xi1 hξ0 hξ1]
  simp only [hξ0.not_ge, ↓reduceIte, hξ1]

/-- Evaluation of `phiHatCont` on the left branch `(0, Z_{c1}(ξ)]` for `ξ > ξ₁`. -/
theorem phiHatCont_of_gt_xi1_left {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ : Z ≤ critZ1 ξ) :
    phiHatCont ξ Z = psiBranch1 ξ (branchInv1Gt ξ Z) - branchInv1Gt ξ Z * Z := by
  rw [phiHatCont_def, invZCont_of_gt_xi1_left hξ hZ]
  simp only [(xi1_pos.trans hξ).not_ge, ↓reduceIte, hξ.not_ge, hZ]

/-- Evaluation of `phiHatCont` on the middle branch `[Z_{c1}(ξ), Z_{c2}(ξ)]` for `ξ > ξ₁`. -/
theorem phiHatCont_of_gt_xi1_middle {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ1 : critZ1 ξ ≤ Z)
    (hZ2 : Z ≤ critZ2 ξ) :
    phiHatCont ξ Z = psiBranch2 ξ (invZCont ξ Z) - invZCont ξ Z * Z := by
  rcases eq_or_lt_of_le hZ1 with rfl | hlt
  · rw [phiHatCont_of_gt_xi1_left hξ le_rfl, branchInv1Gt_critZ1 hξ, invZCont_critZ1 hξ,
      psiBranch1_eq_psiBranch2_zCrit1 hξ]
  · rw [phiHatCont_def]
    simp only [(xi1_pos.trans hξ).not_ge, ↓reduceIte, hξ.not_ge, hlt.not_ge, hZ2]

/-- Evaluation of `phiHatCont` on the right branch `[Z_{c2}(ξ), 1)` for `ξ > ξ₁`. -/
theorem phiHatCont_of_gt_xi1_right {ξ Z : ℝ} (hξ : xi1 < ξ) (hZ2 : critZ2 ξ ≤ Z) :
    phiHatCont ξ Z = psiBranch3 ξ (invZCont ξ Z) - invZCont ξ Z * Z := by
  rcases eq_or_lt_of_le hZ2 with rfl | hlt
  · rw [phiHatCont_of_gt_xi1_middle hξ (critZ1_lt_critZ2 hξ).le le_rfl, invZCont_critZ2 hξ,
      psiBranch2_eq_psiBranch3_zCrit2 hξ]
  · have hZ1 : critZ1 ξ < Z := (critZ1_lt_critZ2 hξ).trans hlt
    rw [phiHatCont_def]
    simp only [(xi1_pos.trans hξ).not_ge, ↓reduceIte, hξ.not_ge, hZ1.not_ge, hlt.not_ge]

/-- Parametric evaluation of `phiHatCont` on `B₁` for `0 < ξ ≤ ξ₁`. -/
theorem phiHatCont_psiBranch1_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (z : ℝ) :
    phiHatCont ξ (psiBranch1Deriv ξ z) = psiBranch1 ξ z - z * psiBranch1Deriv ξ z := by
  rw [phiHatCont_of_le_xi1 hξ0 hξ1, branchInv1Le_eq hξ0 hξ1 rfl]

/-- Parametric evaluation of `phiHatCont` on `B₁` for `ξ > ξ₁` and `z ≥ z_{c1}(ξ)`. -/
theorem phiHatCont_psiBranch1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : zCrit1 ξ ≤ z) :
    phiHatCont ξ (psiBranch1Deriv ξ z) = psiBranch1 ξ z - z * psiBranch1Deriv ξ z := by
  have hle : psiBranch1Deriv ξ z ≤ critZ1 ξ := by
    rw [critZ1_def]
    exact (strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ).antitoneOn le_rfl hz hz
  rw [phiHatCont_of_gt_xi1_left hξ hle, branchInv1Gt_eq hξ hz rfl]

/-- Parametric evaluation of `phiHatCont` on `B₂` for `ξ > ξ₁` and `z ∈ [z_{c1}(ξ), z_{c2}(ξ)]`. -/
theorem phiHatCont_psiBranch2 {ξ z : ℝ} (hξ : xi1 < ξ) (hz1 : zCrit1 ξ ≤ z)
    (hz2 : z ≤ zCrit2 ξ) :
    phiHatCont ξ (psiBranch2Deriv ξ z) = psiBranch2 ξ z - z * psiBranch2Deriv ξ z := by
  have hmono := strictMonoOn_psiBranch2Deriv hξ
  have hz12 : zCrit1 ξ < zCrit2 ξ := zCrit1_lt_zCrit2 hξ
  have hZ1 : critZ1 ξ ≤ psiBranch2Deriv ξ z := by
    rw [critZ1_def, psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ]
    exact hmono.monotoneOn ⟨le_rfl, hz12.le⟩ ⟨hz1, hz2⟩ hz1
  have hZ2 : psiBranch2Deriv ξ z ≤ critZ2 ξ := by
    rw [critZ2_def]
    exact hmono.monotoneOn ⟨hz1, hz2⟩ ⟨hz12.le, le_rfl⟩ hz2
  rw [phiHatCont_of_gt_xi1_middle hξ hZ1 hZ2]
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · rw [← psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ, ← critZ1_def, invZCont_critZ1 hξ]
  · have hZ1' : critZ1 ξ < psiBranch2Deriv ξ z := by
      rw [critZ1_def, psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ]
      exact hmono ⟨le_rfl, hz12.le⟩ ⟨hz1, hz2⟩ hz1'
    rw [invZCont_of_gt_xi1_middle hξ hZ1' hZ2, branchInv2_eq hξ ⟨hz1', hz2⟩ rfl]

/-- Parametric evaluation of `phiHatCont` on `B₃` for `ξ > ξ₁` and `z ≤ z_{c2}(ξ)`. -/
theorem phiHatCont_psiBranch3 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit2 ξ) :
    phiHatCont ξ (psiBranch3Deriv ξ z) = psiBranch3 ξ z - z * psiBranch3Deriv ξ z := by
  have hanti := strictAntiOn_psiBranch3Deriv hξ
  have hZ2 : critZ2 ξ ≤ psiBranch3Deriv ξ z := by
    rw [critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
    exact hanti.antitoneOn hz le_rfl hz
  rw [phiHatCont_of_gt_xi1_right hξ hZ2]
  rcases eq_or_lt_of_le hz with rfl | hz'
  · rw [← psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ, ← critZ2_def, invZCont_critZ2 hξ]
  · have hZ2' : critZ2 ξ < psiBranch3Deriv ξ z := by
      rw [critZ2_def, psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ]
      exact hanti hz le_rfl hz'
    rw [invZCont_of_gt_xi1_right hξ hZ2', branchInv3_eq hξ hz' rfl]

/-- Continuum logarithmic rate function `Φ_ξ(H) = Φ̂_ξ(e^H)` for `H < 0`. -/
def phiCont (ξ H : ℝ) : ℝ := phiHatCont ξ (Real.exp H)

/-- Definitional unfolding of `phiCont`. -/
theorem phiCont_def (ξ H : ℝ) : phiCont ξ H = phiHatCont ξ (Real.exp H) := by
  unfold phiCont; rfl

/-- Evaluation of `phiCont` at `ξ = 0` for `H < 0`, recovering `phiZero H`. -/
theorem phiCont_zero_param {H : ℝ} (hH : H < 0) : phiCont 0 H = phiZero H := by
  rw [phiCont_def, phiZero_def,
    phiHatCont_zero_param ⟨Real.exp_pos H, Real.exp_lt_one_iff.mpr hH⟩]

/-- Beta random-walk rescaled continuum rate function `Φ̂_ξ^RW(Z) = (α / √2) Φ̂_ξ(Z)`. -/
def rwPhiHatCont (α ξ Z : ℝ) : ℝ := rwRateZOfContinuum α (phiHatCont ξ) Z

/-- Definitional unfolding of `rwPhiHatCont`. -/
theorem rwPhiHatCont_def (α ξ Z : ℝ) :
    rwPhiHatCont α ξ Z = (α / Real.sqrt 2) * phiHatCont ξ Z := by
  unfold rwPhiHatCont; rw [rwRateZOfContinuum_def]

/-- Characterization of `rwPhiHatCont` via `rwRateZOfContinuum`. -/
theorem rwPhiHatCont_eq_rwRateZOfContinuum (α ξ Z : ℝ) :
    rwPhiHatCont α ξ Z = rwRateZOfContinuum α (phiHatCont ξ) Z := by
  unfold rwPhiHatCont; rfl

/-- Beta random-walk rescaled logarithmic rate function `Φ_ξ^RW(H) = (α / √2) Φ_ξ(H)`. -/
def rwPhiCont (α ξ H : ℝ) : ℝ := rwRateHOfContinuum α (phiCont ξ) H

/-- Definitional unfolding of `rwPhiCont`. -/
theorem rwPhiCont_def (α ξ H : ℝ) :
    rwPhiCont α ξ H = (α / Real.sqrt 2) * phiCont ξ H := by
  unfold rwPhiCont; rw [rwRateHOfContinuum_def]

/-- Characterization of `rwPhiCont` via `rwRateHOfContinuum`. -/
theorem rwPhiCont_eq_rwRateHOfContinuum (α ξ H : ℝ) :
    rwPhiCont α ξ H = rwRateHOfContinuum α (phiCont ξ) H := by
  unfold rwPhiCont; rfl

/-- Exponential change of variables `Φ_ξ^RW(H) = Φ̂_ξ^RW(e^H)`. -/
theorem rwPhiCont_eq_rwPhiHatCont_exp (α ξ H : ℝ) :
    rwPhiCont α ξ H = rwPhiHatCont α ξ (Real.exp H) := by
  rw [rwPhiCont_def, rwPhiHatCont_def, phiCont_def]

/-- Parametric evaluation of `rwPhiCont` via `phiHatCont`. -/
theorem rwPhiCont_eq_parametric (α ξ H : ℝ) :
    rwPhiCont α ξ H = (α / Real.sqrt 2) * phiHatCont ξ (Real.exp H) := by
  rw [rwPhiCont_def, phiCont_def]

/-! ### 3. Global Differentiability `Φ̂_ξ'(Z) = -z(Z)` and Continuity on `(0, 1)` -/

private lemma hasDerivWithinAt_legendre_branch
    {φ b b' z : ℝ → ℝ} {D S : Set ℝ} {Z₀ : ℝ}
    (hS : Convex ℝ S) (hZ₀ : Z₀ ∈ D)
    (hb_cont : ContinuousOn b S)
    (hb_deriv : ∀ u ∈ interior S, HasDerivAt b (b' u) u)
    (hb'_mono : MonotoneOn b' S ∨ AntitoneOn b' S)
    (hz_mem : ∀ Z ∈ D, z Z ∈ S)
    (hz_eq : ∀ Z ∈ D, b' (z Z) = Z)
    (hφ : ∀ Z ∈ D, φ Z = b (z Z) - z Z * Z)
    (hz_cont : ContinuousWithinAt z D Z₀) :
    HasDerivWithinAt φ (-z Z₀) D Z₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hz_lim : Tendsto (fun Z ↦ ‖z Z - z Z₀‖) (𝓝[D \ {Z₀}] Z₀) (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hz_cont.tendsto
    exact h1.mono_left (nhdsWithin_mono Z₀ sdiff_subset)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hz_lim
  refine eventually_nhdsWithin_of_forall fun Z ⟨hZD, hZne⟩ ↦ ?_
  have hZne' : Z ≠ Z₀ := hZne
  have hz_ne : z Z ≠ z Z₀ := fun h ↦ hZne' (by rw [← hz_eq Z hZD, ← hz_eq Z₀ hZ₀, h])
  set u₁ : ℝ := min (z Z) (z Z₀)
  set u₂ : ℝ := max (z Z) (z Z₀)
  have hu₁₂ : u₁ < u₂ := min_lt_max.mpr hz_ne
  have hIcc_S : Icc u₁ u₂ ⊆ S := by
    have hu₁S : u₁ ∈ S := min_rec (fun _ ↦ hz_mem Z hZD) (fun _ ↦ hz_mem Z₀ hZ₀)
    have hu₂S : u₂ ∈ S := max_rec (fun _ ↦ hz_mem Z hZD) (fun _ ↦ hz_mem Z₀ hZ₀)
    exact hS.ordConnected.out hu₁S hu₂S
  have hIoo_int : Ioo u₁ u₂ ⊆ interior S :=
    interior_maximal (Ioo_subset_Icc_self.trans hIcc_S) isOpen_Ioo
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope b b' hu₁₂
    (hb_cont.mono hIcc_S) fun u hu ↦ hb_deriv u (hIoo_int hu)
  have hmv : b (z Z) - b (z Z₀) = b' c * (z Z - z Z₀) := by
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt
    · rw [show u₁ = z Z from min_eq_left hlt.le,
        show u₂ = z Z₀ from max_eq_right hlt.le] at hc_eq
      have hne : z Z₀ - z Z ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have := (eq_div_iff hne).mp hc_eq
      linarith
    · rw [show u₁ = z Z₀ from min_eq_right hgt.le,
        show u₂ = z Z from max_eq_left hgt.le] at hc_eq
      have hne : z Z - z Z₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have := (eq_div_iff hne).mp hc_eq
      linarith
  have hcS : c ∈ S := hIcc_S (Ioo_subset_Icc_self hc_mem)
  have hc_between : min Z Z₀ ≤ b' c ∧ b' c ≤ max Z Z₀ := by
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt
    · rw [show u₁ = z Z from min_eq_left hlt.le,
        show u₂ = z Z₀ from max_eq_right hlt.le] at hc_mem
      rcases hb'_mono with hmono | hanti
      · have h1 := hmono (hz_mem Z hZD) hcS hc_mem.1.le
        have h2 := hmono hcS (hz_mem Z₀ hZ₀) hc_mem.2.le
        rw [hz_eq Z hZD] at h1; rw [hz_eq Z₀ hZ₀] at h2
        exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
      · have h1 := hanti (hz_mem Z hZD) hcS hc_mem.1.le
        have h2 := hanti hcS (hz_mem Z₀ hZ₀) hc_mem.2.le
        rw [hz_eq Z hZD] at h1; rw [hz_eq Z₀ hZ₀] at h2
        exact ⟨le_trans (min_le_right _ _) h2, le_trans h1 (le_max_left _ _)⟩
    · rw [show u₁ = z Z₀ from min_eq_right hgt.le,
        show u₂ = z Z from max_eq_left hgt.le] at hc_mem
      rcases hb'_mono with hmono | hanti
      · have h1 := hmono (hz_mem Z₀ hZ₀) hcS hc_mem.1.le
        have h2 := hmono hcS (hz_mem Z hZD) hc_mem.2.le
        rw [hz_eq Z₀ hZ₀] at h1; rw [hz_eq Z hZD] at h2
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
      · have h1 := hanti (hz_mem Z₀ hZ₀) hcS hc_mem.1.le
        have h2 := hanti hcS (hz_mem Z hZD) hc_mem.2.le
        rw [hz_eq Z₀ hZ₀] at h1; rw [hz_eq Z hZD] at h2
        exact ⟨le_trans (min_le_left _ _) h2, le_trans h1 (le_max_right _ _)⟩
  have hbc_le : |b' c - Z| ≤ |Z - Z₀| := by
    rcases le_total Z Z₀ with hle | hge
    · rw [min_eq_left hle, max_eq_right hle] at hc_between
      rw [abs_of_nonneg (sub_nonneg.mpr hc_between.1), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · rw [min_eq_right hge, max_eq_left hge] at hc_between
      rw [abs_of_nonpos (sub_nonpos.mpr hc_between.2), abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
  have hslope_eq : slope φ Z₀ Z - (-z Z₀) = (b' c - Z) * (z Z - z Z₀) / (Z - Z₀) := by
    have hZsub : Z - Z₀ ≠ 0 := sub_ne_zero.mpr hZne'
    rw [slope_def_field, hφ Z hZD, hφ Z₀ hZ₀]
    field_simp [hZsub]
    linear_combination hmv
  rw [hslope_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hZne'))).mpr <| by
    calc |b' c - Z| * |z Z - z Z₀|
        ≤ |Z - Z₀| * |z Z - z Z₀| := mul_le_mul_of_nonneg_right hbc_le (abs_nonneg _)
      _ = |z Z - z Z₀| * |Z - Z₀| := mul_comm _ _

/-- Global differentiability `Φ̂_ξ'(Z) = -z(ξ, Z)` on `(0, 1)` for all `ξ ≥ 0` (including across
the branch boundaries `Z_c(ξ)`, `Z_{c1}(ξ)`, and `Z_{c2}(ξ)`). -/
theorem hasDerivAt_phiHatCont {ξ Z : ℝ} (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1) :
    HasDerivAt (phiHatCont ξ) (-invZCont ξ Z) Z := by
  have hcont_inv : ContinuousOn (invZCont ξ) (Ioo 0 1) := continuousOn_invZCont hξ
  rcases eq_or_lt_of_le hξ with rfl | hξ0
  · refine (hasDerivWithinAt_legendre_branch convex_univ hZ
      (continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_psiMainBranch_zero_param z).continuousAt).continuousOn
      (fun z _ ↦ (hasDerivAt_psiMainBranch_zero_param z).congr_deriv
        (deriv_psiMainBranch_zero_param z).symm)
      (Or.inr (strictAnti_deriv_psiMainBranch_zero.antitone.antitoneOn univ))
      (fun _ _ ↦ trivial)
      (fun Z' hZ' ↦ by rw [invZCont_zero_param]; exact branchInv0_spec hZ')
      (fun Z' _ ↦ by
        rw [phiHatCont_def, invZCont_zero_param]; simp only [le_rfl, ↓reduceIte])
      (hcont_inv Z hZ)).hasDerivAt (Ioo_mem_nhds hZ.1 hZ.2)
  · rcases le_or_gt ξ xi1 with hξ1 | hξ1
    · refine (hasDerivWithinAt_legendre_branch convex_univ hZ
        (continuous_psiBranch1_of_le_xi1 hξ0 hξ1).continuousOn
        (fun z _ ↦ hasDerivAt_psiBranch1_of_le_xi1 hξ0 hξ1 z)
        (Or.inr ((strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1).antitone.antitoneOn univ))
        (fun _ _ ↦ trivial)
        (fun Z' hZ' ↦ by rw [invZCont_of_le_xi1 hξ0 hξ1]; exact branchInv1Le_spec hξ0 hξ1 hZ')
        (fun Z' _ ↦ by
          rw [phiHatCont_of_le_xi1 hξ0 hξ1, invZCont_of_le_xi1 hξ0 hξ1])
        (hcont_inv Z hZ)).hasDerivAt (Ioo_mem_nhds hZ.1 hZ.2)
    · have hc := critZ_chain_of_gt_xi1 hξ1
      have hleft : ∀ Z₀ ∈ Ioc 0 (critZ1 ξ),
          HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ Z₀) (Ioc 0 (critZ1 ξ)) Z₀ := by
        intro Z₀ hZ₀
        have hZ₀_Ioo : Z₀ ∈ Ioo 0 1 := ⟨hZ₀.1, hZ₀.2.trans_lt (hc.2.2.1.trans hc.2.2.2)⟩
        refine hasDerivWithinAt_legendre_branch (convex_Ici _) hZ₀
          (continuousOn_psiBranch1_of_gt_xi1 hξ1)
          (fun u hu ↦ hasDerivAt_psiBranch1_of_gt_xi1 hξ1 (by rwa [interior_Ici] at hu))
          (Or.inr (strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ1).antitoneOn)
          (fun Z' hZ' ↦ by
            rw [invZCont_of_gt_xi1_left hξ1 hZ'.2]; exact (branchInv1Gt_spec hξ1 hZ').1)
          (fun Z' hZ' ↦ by
            rw [invZCont_of_gt_xi1_left hξ1 hZ'.2]; exact (branchInv1Gt_spec hξ1 hZ').2)
          (fun Z' hZ' ↦ by
            rw [phiHatCont_of_gt_xi1_left hξ1 hZ'.2, invZCont_of_gt_xi1_left hξ1 hZ'.2])
          ((hcont_inv Z₀ hZ₀_Ioo).mono fun _ hx ↦
            ⟨hx.1, hx.2.trans_lt (hc.2.2.1.trans hc.2.2.2)⟩)
      have hmid : ∀ Z₀ ∈ Icc (critZ1 ξ) (critZ2 ξ),
          HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ Z₀) (Icc (critZ1 ξ) (critZ2 ξ)) Z₀ := by
        intro Z₀ hZ₀
        have hZ₀_Ioo : Z₀ ∈ Ioo 0 1 := ⟨(hc.1.trans hc.2.1).trans_le hZ₀.1, hZ₀.2.trans_lt hc.2.2.2⟩
        refine hasDerivWithinAt_legendre_branch (convex_Icc _ _) hZ₀
          (continuousOn_psiBranch2 hξ1)
          (fun u hu ↦ by rw [interior_Icc] at hu; exact hasDerivAt_psiBranch2 hξ1 hu.1 hu.2)
          (Or.inl (strictMonoOn_psiBranch2Deriv hξ1).monotoneOn)
          (fun Z' hZ' ↦ by
            rcases eq_or_lt_of_le hZ'.1 with rfl | h1
            · rw [invZCont_critZ1 hξ1]; exact ⟨le_rfl, (zCrit1_lt_zCrit2 hξ1).le⟩
            · rw [invZCont_of_gt_xi1_middle hξ1 h1 hZ'.2]
              have hs := (branchInv2_spec hξ1 ⟨h1, hZ'.2⟩).1; exact ⟨hs.1.le, hs.2⟩)
          (fun Z' hZ' ↦ by
            rcases eq_or_lt_of_le hZ'.1 with rfl | h1
            · rw [invZCont_critZ1 hξ1, ← psiBranch1Deriv_eq_psiBranch2Deriv_zCrit1 hξ1, critZ1_def]
            · rw [invZCont_of_gt_xi1_middle hξ1 h1 hZ'.2]
              exact (branchInv2_spec hξ1 ⟨h1, hZ'.2⟩).2)
          (fun Z' hZ' ↦ phiHatCont_of_gt_xi1_middle hξ1 hZ'.1 hZ'.2)
          ((hcont_inv Z₀ hZ₀_Ioo).mono fun _ hx ↦
            ⟨(hc.1.trans hc.2.1).trans_le hx.1, hx.2.trans_lt hc.2.2.2⟩)
      have hright : ∀ Z₀ ∈ Ico (critZ2 ξ) 1,
          HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ Z₀) (Ico (critZ2 ξ) 1) Z₀ := by
        intro Z₀ hZ₀
        have hZ₀_Ioo : Z₀ ∈ Ioo 0 1 :=
          ⟨(hc.1.trans (hc.2.1.trans hc.2.2.1)).trans_le hZ₀.1, hZ₀.2⟩
        refine hasDerivWithinAt_legendre_branch (convex_Iic _) hZ₀
          (continuousOn_psiBranch3 hξ1)
          (fun u hu ↦ hasDerivAt_psiBranch3 hξ1 (by rwa [interior_Iic] at hu))
          (Or.inr (strictAntiOn_psiBranch3Deriv hξ1).antitoneOn)
          (fun Z' hZ' ↦ by
            rcases eq_or_lt_of_le hZ'.1 with rfl | h2
            · rw [invZCont_critZ2 hξ1]; exact le_rfl
            · rw [invZCont_of_gt_xi1_right hξ1 h2]
              exact (mem_Iio.mp (branchInv3_spec hξ1 ⟨h2, hZ'.2⟩).1).le)
          (fun Z' hZ' ↦ by
            rcases eq_or_lt_of_le hZ'.1 with rfl | h2
            · rw [invZCont_critZ2 hξ1, ← psiBranch2Deriv_eq_psiBranch3Deriv_zCrit2 hξ1, critZ2_def]
            · rw [invZCont_of_gt_xi1_right hξ1 h2]
              exact (branchInv3_spec hξ1 ⟨h2, hZ'.2⟩).2)
          (fun Z' hZ' ↦ phiHatCont_of_gt_xi1_right hξ1 hZ'.1)
          ((hcont_inv Z₀ hZ₀_Ioo).mono fun _ hx ↦
            ⟨(hc.1.trans (hc.2.1.trans hc.2.2.1)).trans_le hx.1, hx.2⟩)
      rcases lt_trichotomy Z (critZ1 ξ) with hZ1 | rfl | hZ1
      · exact (hleft Z ⟨hZ.1, hZ1.le⟩).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds hZ.1 hZ1) Ioo_subset_Ioc_self)
      · have hL : HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ (critZ1 ξ))
            (Iic (critZ1 ξ)) (critZ1 ξ) :=
          (hleft (critZ1 ξ) ⟨hc.1.trans hc.2.1, le_rfl⟩).mono_of_mem_nhdsWithin <|
            Filter.mem_of_superset
              (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
                (Ioi_mem_nhds (hc.1.trans hc.2.1))))
              fun _ hx ↦ ⟨hx.2, hx.1⟩
        have hR : HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ (critZ1 ξ))
            (Ici (critZ1 ξ)) (critZ1 ξ) :=
          (hmid (critZ1 ξ) ⟨le_rfl, hc.2.2.1.le⟩).mono_of_mem_nhdsWithin <|
            Filter.mem_of_superset
              (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hc.2.2.1)))
              fun _ hx ↦ ⟨hx.1, hx.2.le⟩
        rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic (critZ1 ξ) ∪ Ici (critZ1 ξ) by
          ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total _ _]
        exact hL.union hR
      · rcases lt_trichotomy Z (critZ2 ξ) with hZ2 | rfl | hZ2
        · exact (hmid Z ⟨hZ1.le, hZ2.le⟩).hasDerivAt
            (Filter.mem_of_superset (Ioo_mem_nhds hZ1 hZ2) Ioo_subset_Icc_self)
        · have hL : HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ (critZ2 ξ))
              (Iic (critZ2 ξ)) (critZ2 ξ) :=
            (hmid (critZ2 ξ) ⟨hc.2.2.1.le, le_rfl⟩).mono_of_mem_nhdsWithin <|
              Filter.mem_of_superset
                (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hc.2.2.1)))
                fun _ hx ↦ ⟨hx.2.le, hx.1⟩
          have hR : HasDerivWithinAt (phiHatCont ξ) (-invZCont ξ (critZ2 ξ))
              (Ici (critZ2 ξ)) (critZ2 ξ) :=
            (hright (critZ2 ξ) ⟨le_rfl, hc.2.2.2⟩).mono_of_mem_nhdsWithin <|
              Filter.mem_of_superset
                (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hc.2.2.2)))
                fun _ hx ↦ ⟨hx.1, hx.2⟩
          rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic (critZ2 ξ) ∪ Ici (critZ2 ξ) by
            ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total _ _]
          exact hL.union hR
        · exact (hright Z ⟨hZ2.le, hZ.2⟩).hasDerivAt
            (Filter.mem_of_superset (Ioo_mem_nhds hZ2 hZ.2) Ioo_subset_Ico_self)

/-- Continuity of `Φ̂_ξ(Z)` on `(0, 1)` for all `ξ ≥ 0`. -/
theorem continuousOn_phiHatCont {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ContinuousOn (phiHatCont ξ) (Ioo 0 1) :=
  fun _ hZ ↦ (hasDerivAt_phiHatCont hξ hZ).continuousAt.continuousWithinAt

/-- Global differentiability `(Φ̂_ξ^RW)'(Z) = -(α / √2) z(ξ, Z)` on `(0, 1)` for `ξ ≥ 0`. -/
theorem hasDerivAt_rwPhiHatCont (α : ℝ) {ξ Z : ℝ} (hξ : 0 ≤ ξ) (hZ : Z ∈ Ioo 0 1) :
    HasDerivAt (rwPhiHatCont α ξ) (-(α / Real.sqrt 2) * invZCont ξ Z) Z := by
  have heq : rwPhiHatCont α ξ = fun x ↦ (α / Real.sqrt 2) * phiHatCont ξ x :=
    funext (rwPhiHatCont_def α ξ)
  rw [heq]
  exact ((hasDerivAt_phiHatCont hξ hZ).const_mul (α / Real.sqrt 2)).congr_deriv (by ring)

end Papers.arxiv_2307_15041
end

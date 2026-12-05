module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v1),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13134.Defs
public import Papers.arxiv_2305_13134.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Outer Approximation Propositions and Structural Lemmas

Formalizes Propositions 4.1–4.2 and Lemmas 4.3–4.7 of `arXiv:2305.13134v1`
(Kuwaranancharoen and Sundaram, *The Minimizer of the Sum of Two Strongly Convex Functions*).

## Main declarations

* Proposition 4.1 (`prop: angle nc`): `x₁Star_not_mem_solutionRegion`,
  `x₂Star_not_mem_solutionRegion`, `solutionRegion_subset_outerApprox`.
* Proposition 4.2 (`prop: T_n`): `algBoundarySet_eq_varphiGap_zero`,
  `algBoundarySet_subset_validDomain`, `algBoundarySet_subset_outerApprox`,
  `disjoint_algBoundarySet_strictAngleSet`.
* Lemma 4.3 (`lem: 1D analyze`): `canonicalX1_mem_frontier_outerApprox`,
  `canonicalX1_mem_frontier_innerApprox`, `canonicalX2_mem_frontier_outerApprox`,
  `canonicalX2_mem_frontier_innerApprox`.
* Lemma 4.4 (`lem: point below`): `varphiGap_pos_of_norm_tailVec_lt`.
* Lemma 4.5 (`lem: point on R_n`): `varphiGap_lt_zero_iff_of_mem_sphere1`,
  `varphiGap_eq_zero_iff_of_mem_sphere1`, `varphiGap_pos_iff_of_mem_sphere1`,
  `varphiGap_lt_zero_iff_of_mem_sphere2`, `varphiGap_eq_zero_iff_of_mem_sphere2`,
  `varphiGap_pos_iff_of_mem_sphere2`.
* Lemma 4.6 (`lem: intersection`): `nu1_nonneg`, `nu2_nonneg`, `nu1_sq_eq`, `nu2_sq_eq`,
  `nu1_pos`, `nu2_pos`, `mem_closedBall1_of_eq_lambda1_iff`, `mem_ball1_of_eq_lambda1_iff`,
  `mem_sphere1_of_eq_lambda1_iff`, `mem_closedBall2_of_eq_lambda2_iff`,
  `mem_ball2_of_eq_lambda2_iff`, `mem_sphere2_of_eq_lambda2_iff`,
  `algBoundarySet_inter_sphere1_eq_empty`, `algBoundarySet_inter_sphere2_eq_empty`,
  `algBoundarySet_inter_sphere1_eq_seamSet1`, `algBoundarySet_inter_sphere2_eq_seamSet2`.
* Lemma 4.7 (`lem: compare x1`): `lambda1_ge_of_le`, `lambda1_lt_iff`, `lambda2_le_of_le`,
  `lambda2_gt_iff`, `mid_lt_lambda1`, `lambda2_lt_mid`, `lambda2_lt_lambda1`.

## Source correspondence

* `contents/sec-outer.tex`: Propositions 4.1–4.2 and Lemmas 4.3–4.7.
* `contents/supp-outer.tex`: Proofs of Lemmas 4.3–4.7.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_13134

open Set Metric Filter Topology InnerProductGeometry
open scoped InnerProductSpace

section NegSwapSymmetry

private lemma neg_canonicalX1 {n : ℕ} [NeZero n] (r : ℝ) :
    -(canonicalX1 (n := n) r) = canonicalX2 r := by
  simp [canonicalX1_def, canonicalX2_def]

private lemma neg_canonicalX2 {n : ℕ} [NeZero n] (r : ℝ) :
    -(canonicalX2 (n := n) r) = canonicalX1 r := by
  simp [canonicalX1_def, canonicalX2_def]

private lemma norm_neg_sub_canonicalX1 {n : ℕ} [NeZero n] (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖-x - canonicalX1 r‖ = ‖x - canonicalX2 r‖ := by
  have h : -x - canonicalX1 r = -(x - canonicalX2 r) := by
    rw [← neg_canonicalX2]; abel
  rw [h, norm_neg]

private lemma norm_neg_sub_canonicalX2 {n : ℕ} [NeZero n] (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖-x - canonicalX2 r‖ = ‖x - canonicalX1 r‖ := by
  have h : -x - canonicalX2 r = -(x - canonicalX1 r) := by
    rw [← neg_canonicalX1]; abel
  rw [h, norm_neg]

private lemma tailVec_neg {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    tailVec (-x) = -tailVec x := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

private lemma validDomain_neg_iff {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    -x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L ↔
      x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  simp only [mem_validDomain_iff, mem_closedBall, dist_eq_norm,
    norm_neg_sub_canonicalX1, norm_neg_sub_canonicalX2]
  have h1 : -x ≠ canonicalX1 r ↔ x ≠ canonicalX2 r := by
    rw [← neg_canonicalX2, ne_eq, neg_inj]
  have h2 : -x ≠ canonicalX2 r ↔ x ≠ canonicalX1 r := by
    rw [← neg_canonicalX1, ne_eq, neg_inj]
  rw [h1, h2]
  tauto

private lemma varphiGap_neg {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L (-x) =
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
  simp only [varphiGap_def, phiTilde_def, norm_neg_sub_canonicalX1, norm_neg_sub_canonicalX2,
    psiAngle_def, alphaAngle_def]
  have h1 : -x - canonicalX2 r = -(x - canonicalX1 r) := by
    rw [← neg_canonicalX1, neg_sub_neg, neg_sub]
  have h2 : -x - canonicalX1 r = -(x - canonicalX2 r) := by
    rw [← neg_canonicalX2, neg_sub_neg, neg_sub]
  rw [h1, h2, angle_neg_left, angle_neg_left]
  ring

private lemma lambda2_eq_neg_lambda1 {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hr : 0 < r) :
    lambda2 r σ₁ σ₂ L = -lambda1 r σ₂ σ₁ L := by
  simp only [lambda1_def, lambda2_def, betaParam_def, gammaParam_def]
  have h1 : σ₁ + 2 * σ₂ ≠ 0 := by positivity
  have h2 : 2 * σ₁ + σ₂ ≠ 0 := by positivity
  field_simp [hσ₁.ne', hσ₂.ne', hr.ne', h1, h2]
  ring

private lemma nu2_eq_nu1 {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hr : 0 < r) :
    nu2 r σ₁ σ₂ L = nu1 r σ₂ σ₁ L := by
  simp only [nu1_def, nu2_def, betaParam_def, gammaParam_def]
  have hrad :
      -((L ^ 2 / σ₂ ^ 2 / r ^ 2 - 4) *
        ((1 + σ₁ / σ₂) ^ 2 * (L ^ 2 / σ₂ ^ 2 / r ^ 2) - 4 * (σ₁ / σ₂) ^ 2)) =
      (σ₁ / σ₂) ^ 2 *
        (-((L ^ 2 / σ₂ ^ 2 / r ^ 2 - 4) *
          ((1 + σ₂ / σ₁) ^ 2 * (L ^ 2 / σ₂ ^ 2 / r ^ 2) - 4))) := by
    field_simp [hσ₁.ne', hσ₂.ne', hr.ne']
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hσ₁.le hσ₂.le)]
  have h1 : 2 * σ₁ + σ₂ ≠ 0 := by positivity
  field_simp [hσ₁.ne', hσ₂.ne', h1]
  ring

end NegSwapSymmetry

section Proposition4_1

/-- Part of Proposition 4.1 (`prop: angle nc`): when $x_1^* \neq x_2^*$ and
$\sigma_1, \sigma_2, L > 0$, $x_1^* \notin \mathcal{M}$. -/
theorem x₁Star_not_mem_solutionRegion {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (_hL : 0 < L) :
    x₁Star ∉ solutionRegion x₁Star x₂Star σ₁ σ₂ L := by
  rintro ⟨f₁, hf₁, f₂, hf₂, hgrad, -, -⟩
  have hg1 : gradient f₁ x₁Star = 0 :=
    gradient_eq_zero_of_mem_strongConvexClass hσ₁.le hf₁
  have hg2 : gradient f₂ x₁Star = 0 := by
    rw [hg1] at hgrad
    exact neg_eq_zero.mp hgrad.symm
  have hsc := inner_gradient_ge_of_mem_strongConvexClass hσ₂.le hf₂ x₁Star
  rw [hg2, inner_zero_left] at hsc
  have hpos : 0 < σ₂ * ‖x₁Star - x₂Star‖ ^ 2 :=
    mul_pos hσ₂ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

/-- Part of Proposition 4.1 (`prop: angle nc`): when $x_1^* \neq x_2^*$ and
$\sigma_1, \sigma_2, L > 0$, $x_2^* \notin \mathcal{M}$. -/
theorem x₂Star_not_mem_solutionRegion {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    x₂Star ∉ solutionRegion x₁Star x₂Star σ₁ σ₂ L := by
  rw [solutionRegion_swap]
  exact x₁Star_not_mem_solutionRegion hne.symm hσ₂ hσ₁ hL

/-- Proposition 4.1 (`prop: angle nc`): when $x_1^* \neq x_2^*$ and
$\sigma_1, \sigma_2, L > 0$, the potential solution region satisfies
$\mathcal{M} \subseteq \mathcal{M}^\uparrow$. -/
theorem solutionRegion_subset_outerApprox {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    solutionRegion x₁Star x₂Star σ₁ σ₂ L ⊆ outerApprox x₁Star x₂Star σ₁ σ₂ L := by
  intro x hx
  have hx1 : x ≠ x₁Star := fun h ↦
    x₁Star_not_mem_solutionRegion hne hσ₁ hσ₂ hL (h ▸ hx)
  have hx2 : x ≠ x₂Star := fun h ↦
    x₂Star_not_mem_solutionRegion hne hσ₁ hσ₂ hL (h ▸ hx)
  rcases hx with ⟨f₁, hf₁, f₂, hf₂, hgrad, hnorm_eq, hnorm_le⟩
  have hstep : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (hσ : 0 < σ)
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
      f ∈ strongConvexClass xS σ → x ≠ xS → ‖gradient f x‖ ≤ L →
      x ∈ closedBall xS (L / σ) ∧ gradAngle f xS x ≤ phiTilde xS σ L x := by
    intro xS σ hσ f hf hneS hgf_le
    have hd : 0 < ‖x - xS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneS)
    have hsc := inner_gradient_ge_of_mem_strongConvexClass hσ.le hf x
    have hinner_u : σ * ‖x - xS‖ ≤ ⟪gradient f x, unitDir xS x⟫_ℝ := by
      rw [unitDir_def, real_inner_smul_right]
      have hdiv : σ * ‖x - xS‖ = ‖x - xS‖⁻¹ * (σ * ‖x - xS‖ ^ 2) := by
        field_simp [hd.ne']
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hsc (inv_nonneg.mpr hd.le)
    have hu_norm : ‖unitDir xS x‖ = 1 := by
      rw [unitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
        inv_mul_cancel₀ hd.ne']
    have hcs : ⟪gradient f x, unitDir xS x⟫_ℝ ≤ ‖gradient f x‖ := by
      simpa [hu_norm] using real_inner_le_norm (gradient f x) (unitDir xS x)
    have hgf_pos : 0 < ‖gradient f x‖ := by
      have : 0 < σ * ‖x - xS‖ := mul_pos hσ hd
      linarith
    have hball : x ∈ closedBall xS (L / σ) := by
      rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hσ]
      linarith
    have hcos_ge : σ / L * ‖x - xS‖ ≤ Real.cos (gradAngle f xS x) := by
      rw [gradAngle_def, cos_angle, hu_norm, mul_one]
      have h1 : σ * ‖x - xS‖ / L ≤ ⟪gradient f x, unitDir xS x⟫_ℝ / ‖gradient f x‖ := by
        calc σ * ‖x - xS‖ / L
            ≤ σ * ‖x - xS‖ / ‖gradient f x‖ :=
              div_le_div_of_nonneg_left (mul_pos hσ hd).le hgf_pos hgf_le
          _ ≤ ⟪gradient f x, unitDir xS x⟫_ℝ / ‖gradient f x‖ :=
              div_le_div_of_nonneg_right hinner_u hgf_pos.le
      simpa [div_mul_eq_mul_div] using h1
    have hphi_le : gradAngle f xS x ≤ phiTilde xS σ L x := by
      rw [← cos_phiTilde hσ hL hball] at hcos_ge
      have hm1 : gradAngle f xS x ∈ Set.Icc 0 Real.pi :=
        ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      have hm2 : phiTilde xS σ L x ∈ Set.Icc 0 Real.pi := by
        have h := phiTilde_mem_Icc hσ hL hball
        exact ⟨h.1, le_trans h.2 (by linarith [Real.pi_pos])⟩
      exact (Real.strictAntiOn_cos.le_iff_ge hm2 hm1).mp hcos_ge
    exact ⟨hball, hphi_le⟩
  obtain ⟨hb1, ha1⟩ := hstep x₁Star σ₁ hσ₁ f₁ hf₁ hx1 hnorm_le
  obtain ⟨hb2, ha2⟩ := hstep x₂Star σ₂ hσ₂ f₂ hf₂ hx2 (hnorm_eq ▸ hnorm_le)
  refine ⟨mem_validDomain_iff.mpr ⟨⟨hb1, hb2⟩, hx1, hx2⟩, ?_⟩
  rw [psiAngle_eq_angle_unitDir_neg hne hx1 hx2]
  have htri : angle (unitDir x₁Star x) (-unitDir x₂Star x) ≤
      angle (unitDir x₁Star x) (gradient f₁ x) +
        angle (gradient f₁ x) (-unitDir x₂Star x) :=
    angle_le_angle_add_angle (unitDir x₁Star x) (gradient f₁ x) (-unitDir x₂Star x)
  have hsym : angle (unitDir x₁Star x) (gradient f₁ x) = gradAngle f₁ x₁Star x :=
    angle_comm _ _
  have hneg : angle (gradient f₁ x) (-unitDir x₂Star x) = gradAngle f₂ x₂Star x := by
    rw [hgrad, angle_neg_neg, gradAngle_def]
  linarith

end Proposition4_1

section Proposition4_2

/-- Proposition 4.2 (`prop: T_n`): in canonical coordinates, the algebraic boundary set
$\mathcal{T}$ coincides with $\{x \in \mathrm{dom}(\varphi) : \varphi(x) = 0\}$. -/
theorem algBoundarySet_eq_varphiGap_zero {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    algBoundarySet (n := n) r σ₁ σ₂ L =
      {x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L |
        varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x = 0} := by
  ext x
  simp only [mem_algBoundarySet_iff, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hx, heq⟩ <;> refine ⟨hx, ?_⟩
  · rcases mem_validDomain_iff.mp hx with ⟨⟨hb1, hb2⟩, hx1, hx2⟩
    have hd1 : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hd2 : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
    have hphi1 := phiTilde_mem_Icc hσ₁ hL hb1
    have hphi2 := phiTilde_mem_Icc hσ₂ hL hb2
    have hsum_mem : phiTilde (canonicalX1 r) σ₁ L x + phiTilde (canonicalX2 r) σ₂ L x ∈
        Set.Icc 0 Real.pi := ⟨by linarith [hphi1.1, hphi2.1], by linarith [hphi1.2, hphi2.2]⟩
    have hpsi_mem : psiAngle (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
      psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1 hx2
    rw [varphiGap_def, sub_eq_zero]
    apply Real.injOn_cos hsum_mem hpsi_mem
    rw [Real.cos_add, cos_phiTilde hσ₁ hL hb1, cos_phiTilde hσ₂ hL hb2,
      sin_phiTilde, sin_phiTilde, cos_psiAngle_canonical hr hx1 hx2]
    have hsq1 : Real.sqrt (1 - (σ₁ / L * ‖x - canonicalX1 r‖) ^ 2) =
        ‖x - canonicalX1 r‖ * Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) := by
      have harg : 1 - (σ₁ / L * ‖x - canonicalX1 r‖) ^ 2 =
          ‖x - canonicalX1 r‖ ^ 2 * (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) := by
        field_simp [hd1.ne', hL.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd1.le]
    have hsq2 : Real.sqrt (1 - (σ₂ / L * ‖x - canonicalX2 r‖) ^ 2) =
        ‖x - canonicalX2 r‖ * Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) := by
      have harg : 1 - (σ₂ / L * ‖x - canonicalX2 r‖) ^ 2 =
          ‖x - canonicalX2 r‖ ^ 2 * (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) := by
        field_simp [hd2.ne', hL.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd2.le]
    rw [hsq1, hsq2]
    have hmul_eq :
        ((‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
            σ₁ * σ₂ / L ^ 2) * (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) =
        (Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
            Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2)) *
          (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) := by
      rw [heq]
    have hlhs :
        ((‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
            σ₁ * σ₂ / L ^ 2) * (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) =
        (‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) +
          (σ₁ / L * ‖x - canonicalX1 r‖) * (σ₂ / L * ‖x - canonicalX2 r‖) := by
      field_simp [hd1.ne', hd2.ne', hL.ne']
    have hrhs :
        ‖x - canonicalX1 r‖ * Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
          (‖x - canonicalX2 r‖ * Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2)) =
        Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
          Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) *
          (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) := by
      ring
    rw [hlhs] at hmul_eq
    rw [hrhs, neg_div]
    linarith
  · rcases mem_validDomain_iff.mp hx with ⟨⟨hb1, hb2⟩, hx1, hx2⟩
    have hd1 : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hd2 : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
    rw [varphiGap_def, sub_eq_zero] at heq
    have hcos := congrArg Real.cos heq
    rw [Real.cos_add, cos_phiTilde hσ₁ hL hb1, cos_phiTilde hσ₂ hL hb2,
      sin_phiTilde, sin_phiTilde, cos_psiAngle_canonical hr hx1 hx2] at hcos
    have hsq1 : Real.sqrt (1 - (σ₁ / L * ‖x - canonicalX1 r‖) ^ 2) =
        ‖x - canonicalX1 r‖ * Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) := by
      have harg : 1 - (σ₁ / L * ‖x - canonicalX1 r‖) ^ 2 =
          ‖x - canonicalX1 r‖ ^ 2 * (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) := by
        field_simp [hd1.ne', hL.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd1.le]
    have hsq2 : Real.sqrt (1 - (σ₂ / L * ‖x - canonicalX2 r‖) ^ 2) =
        ‖x - canonicalX2 r‖ * Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) := by
      have harg : 1 - (σ₂ / L * ‖x - canonicalX2 r‖) ^ 2 =
          ‖x - canonicalX2 r‖ ^ 2 * (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) := by
        field_simp [hd2.ne', hL.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd2.le]
    rw [hsq1, hsq2] at hcos
    have hmul : ‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖ ≠ 0 := mul_ne_zero hd1.ne' hd2.ne'
    apply mul_right_cancel₀ hmul
    have hlhs :
        ((‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
            σ₁ * σ₂ / L ^ 2) * (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) =
        (‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) +
          (σ₁ / L * ‖x - canonicalX1 r‖) * (σ₂ / L * ‖x - canonicalX2 r‖) := by
      field_simp [hd1.ne', hd2.ne', hL.ne']
    rw [hlhs]
    have hneg_div : -(‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) =
        -((‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖)) := by ring
    rw [hneg_div] at hcos
    linarith

/-- The algebraic boundary set $\mathcal{T}$ is a subset of $\mathrm{dom}(\varphi)$. -/
theorem algBoundarySet_subset_validDomain {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) :
    algBoundarySet (n := n) r σ₁ σ₂ L ⊆
      validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
  fun _ hx ↦ hx.1

/-- The algebraic boundary set $\mathcal{T}$ is contained in $\mathcal{M}^\uparrow$. -/
theorem algBoundarySet_subset_outerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    algBoundarySet (n := n) r σ₁ σ₂ L ⊆
      outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL]
  intro x ⟨hx, hgap⟩
  exact ⟨hx, by rw [varphiGap_def, sub_eq_zero] at hgap; exact hgap.symm.le⟩

/-- The algebraic boundary set $\mathcal{T}$ is disjoint from the strict angle set
$\widetilde{\mathcal{T}}$. -/
theorem disjoint_algBoundarySet_strictAngleSet {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    Disjoint (algBoundarySet (n := n) r σ₁ σ₂ L)
      (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL, Set.disjoint_left]
  intro x ⟨_, hgap⟩ ⟨_, hlt⟩
  rw [varphiGap_def, sub_eq_zero] at hgap
  linarith

end Proposition4_2

section Lemma4_3

private lemma canonicalX1_add_smul_e1_in {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L ε : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) (hε0 : 0 < ε) (hε1 : ε < L / σ₁) (hε2 : ε < 2 * r) :
    canonicalX1 r + ε • unitVecE1 n ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  set x := canonicalX1 r + ε • unitVecE1 n
  have hx0 : x 0 = -r + ε := by simp [x]
  have htail : tailVec x = 0 := by
    ext i
    by_cases hi : i = 0 <;> simp [x, hi]
  have hd1 : ‖x - canonicalX1 r‖ = ε := by
    have : x - canonicalX1 r = ε • unitVecE1 n := by simp [x]
    rw [this, norm_smul, norm_unitVecE1, mul_one, Real.norm_of_nonneg hε0.le]
  have hd2 : ‖x - canonicalX2 r‖ = 2 * r - ε := by
    have : x - canonicalX2 r = (ε - 2 * r) • unitVecE1 n := by
      ext i
      by_cases hi : i = 0
      · simp [x, hi]; ring
      · simp [x, hi]
    rw [this, norm_smul, norm_unitVecE1, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  have hx1_ne : x ≠ canonicalX1 r := by
    intro h
    rw [h, sub_self, norm_zero] at hd1
    linarith
  have hx2_ne : x ≠ canonicalX2 r := by
    intro h
    rw [h, sub_self, norm_zero] at hd2
    linarith
  have hd2_lt : ‖x - canonicalX2 r‖ < L / σ₂ := by
    have h2r : 2 * r ≤ L / σ₂ := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * σ₂)).mp hr2
      rw [le_div_iff₀ hσ₂]
      linarith
    linarith
  have hb1 : x ∈ closedBall (canonicalX1 r) (L / σ₁) := by
    rw [mem_closedBall, dist_eq_norm, hd1]; exact hε1.le
  have hb2 : x ∈ closedBall (canonicalX2 r) (L / σ₂) := by
    rw [mem_closedBall, dist_eq_norm]; exact hd2_lt.le
  have ha1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x = 0 := by
    have hcos : Real.cos (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) =
        Real.cos 0 := by
      rw [cos_alphaAngle_canonicalX1 hr, hx0, hd1, Real.cos_zero]
      field_simp [hε0.ne']
      ring
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨le_rfl, Real.pi_pos.le⟩ hcos
  have ha2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x = Real.pi := by
    have hcos : Real.cos (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) =
        Real.cos Real.pi := by
      rw [cos_alphaAngle_canonicalX2 hr, hx0, hd2, Real.cos_pi]
      have hne : 2 * r - ε ≠ 0 := by linarith
      have hnum : -r + ε - r = -(2 * r - ε) := by ring
      rw [hnum, neg_div, div_self hne]
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos
  have hpsi : psiAngle (canonicalX1 r) (canonicalX2 r) x = 0 := by
    rw [psiAngle_def, ha1, ha2]; ring
  have hphi1_pos : 0 < phiTilde (canonicalX1 r) σ₁ L x := by
    rw [phiTilde_def, hd1]
    have hlt1 : σ₁ / L * ε < 1 := by
      calc σ₁ / L * ε < σ₁ / L * (L / σ₁) :=
            mul_lt_mul_of_pos_left hε1 (div_pos hσ₁ hL)
        _ = 1 := by field_simp [hσ₁.ne', hL.ne']
    exact Real.arccos_pos.mpr hlt1
  have hphi2_pos : 0 < phiTilde (canonicalX2 r) σ₂ L x := by
    rw [phiTilde_def]
    have hlt1 : σ₂ / L * ‖x - canonicalX2 r‖ < 1 := by
      calc σ₂ / L * ‖x - canonicalX2 r‖ < σ₂ / L * (L / σ₂) :=
            mul_lt_mul_of_pos_left hd2_lt (div_pos hσ₂ hL)
        _ = 1 := by field_simp [hσ₂.ne', hL.ne']
    exact Real.arccos_pos.mpr hlt1
  exact ⟨mem_validDomain_iff.mpr ⟨⟨hb1, hb2⟩, hx1_ne, hx2_ne⟩, by linarith⟩

private lemma canonicalX1_sub_smul_e1_out {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L ε : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hε0 : 0 < ε) :
    canonicalX1 r + (-ε) • unitVecE1 n ∉ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  set x := canonicalX1 r + (-ε) • unitVecE1 n
  have hx0 : x 0 = -r - ε := by simp [x]; ring
  have hd1 : ‖x - canonicalX1 r‖ = ε := by
    have : x - canonicalX1 r = (-ε) • unitVecE1 n := by simp [x]
    rw [this, norm_smul, norm_unitVecE1, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos hε0]
  have hd2 : ‖x - canonicalX2 r‖ = 2 * r + ε := by
    have : x - canonicalX2 r = (-(2 * r + ε)) • unitVecE1 n := by
      ext i
      by_cases hi : i = 0
      · simp [x, hi]; ring
      · simp [x, hi]
    rw [this, norm_smul, norm_unitVecE1, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by linarith)]
  rintro ⟨_, hang⟩
  have ha1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x = Real.pi := by
    have hcos : Real.cos (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) =
        Real.cos Real.pi := by
      rw [cos_alphaAngle_canonicalX1 hr, hx0, hd1, Real.cos_pi]
      field_simp [hε0.ne']
      ring
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos
  have ha2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x = Real.pi := by
    have hcos : Real.cos (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) =
        Real.cos Real.pi := by
      rw [cos_alphaAngle_canonicalX2 hr, hx0, hd2, Real.cos_pi]
      have hne : 2 * r + ε ≠ 0 := by linarith
      have hnum : -r - ε - r = -(2 * r + ε) := by ring
      rw [hnum, neg_div, div_self hne]
    exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos
  have hpsi : psiAngle (canonicalX1 r) (canonicalX2 r) x = Real.pi := by
    rw [psiAngle_def, ha1, ha2]; ring
  have hphi1_lt : phiTilde (canonicalX1 r) σ₁ L x < Real.pi / 2 := by
    rw [phiTilde_def, hd1]
    exact Real.arccos_lt_pi_div_two.mpr (mul_pos (div_pos hσ₁ hL) hε0)
  have hphi2_lt : phiTilde (canonicalX2 r) σ₂ L x < Real.pi / 2 := by
    rw [phiTilde_def, hd2]
    exact Real.arccos_lt_pi_div_two.mpr (mul_pos (div_pos hσ₂ hL) (by linarith))
  linarith

private lemma innerApprox_subset_outerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ⊆
      outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  intro x hx
  rcases mem_innerApprox_iff.mp hx with ⟨hxV, hlt⟩ | ht
  · exact ⟨hxV, hlt.le⟩
  · rcases mem_tangentSet_iff.mp ht with ⟨hdist, hd1, hd2⟩
    rw [norm_canonicalX2_sub_canonicalX1 hr] at hdist
    have hx1_ne : x ≠ canonicalX1 r := by
      intro h; rw [h, sub_self, norm_zero] at hd1; exact (div_pos hL hσ₁).ne hd1
    have hx2_ne : x ≠ canonicalX2 r := by
      intro h; rw [h, sub_self, norm_zero] at hd2; exact (div_pos hL hσ₂).ne hd2
    have hsub : (x - canonicalX1 r) - (x - canonicalX2 r) = canonicalX2 r - canonicalX1 r := by
      abel
    have hphi1 : phiTilde (canonicalX1 r) σ₁ L x = 0 := by
      rw [phiTilde_def, hd1]
      have : σ₁ / L * (L / σ₁) = 1 := by field_simp [hσ₁.ne', hL.ne']
      rw [this, Real.arccos_one]
    have hphi2 : phiTilde (canonicalX2 r) σ₂ L x = 0 := by
      rw [phiTilde_def, hd2]
      have : σ₂ / L * (L / σ₂) = 1 := by field_simp [hσ₂.ne', hL.ne']
      rw [this, Real.arccos_one]
    have hinner : ⟪x - canonicalX1 r, x - canonicalX2 r⟫_ℝ = -(L / σ₁ * (L / σ₂)) := by
      have hsq : ‖(x - canonicalX1 r) - (x - canonicalX2 r)‖ ^ 2 =
          ‖canonicalX2 (n := n) r - canonicalX1 r‖ ^ 2 := by rw [hsub]
      rw [norm_sub_sq_real, hd1, hd2, norm_canonicalX2_sub_canonicalX1 hr, hdist] at hsq
      have : (L * (1 / σ₁ + 1 / σ₂)) ^ 2 = (L / σ₁ + L / σ₂) ^ 2 := by ring
      rw [this] at hsq
      linarith
    have hpsi : psiAngle (canonicalX1 r) (canonicalX2 r) x = 0 := by
      have hcos : Real.cos (psiAngle (canonicalX1 r) (canonicalX2 r) x) = Real.cos 0 := by
        rw [psiAngle_eq_angle_unitDir_neg (canonicalX1_ne_canonicalX2 hr) hx1_ne hx2_ne,
          Real.cos_zero]
        have hd1p : 0 < ‖x - canonicalX1 r‖ := by rw [hd1]; exact div_pos hL hσ₁
        have hd2p : 0 < ‖x - canonicalX2 r‖ := by rw [hd2]; exact div_pos hL hσ₂
        rw [unitDir_def, unitDir_def, ← smul_neg,
          angle_smul_left_of_pos _ _ (inv_pos.mpr hd1p),
          angle_smul_right_of_pos _ _ (inv_pos.mpr hd2p),
          cos_angle, norm_neg, inner_neg_right, hinner, hd1, hd2]
        have hne1 : L / σ₁ ≠ 0 := (div_pos hL hσ₁).ne'
        have hne2 : L / σ₂ ≠ 0 := (div_pos hL hσ₂).ne'
        field_simp [hne1, hne2]
      exact Real.injOn_cos (psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1_ne hx2_ne)
        ⟨le_rfl, Real.pi_pos.le⟩ hcos
    refine ⟨mem_validDomain_iff.mpr ⟨⟨?_, ?_⟩, hx1_ne, hx2_ne⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, hd1]
    · rw [mem_closedBall, dist_eq_norm, hd2]
    · rw [hphi1, hphi2, hpsi]; norm_num

private lemma mem_frontier_outer_and_inner {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hcl : x ∈ closure (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L))
    (hni : x ∉ interior (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)) :
    x ∈ frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∧
      x ∈ frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  have hs_in : strictAngleSet (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ⊆
      innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := fun _ hx ↦ Or.inl hx
  have hin_out := innerApprox_subset_outerApprox (n := n) hr hσ₁ hσ₂ hL
  exact ⟨⟨closure_mono (hs_in.trans hin_out) hcl, hni⟩,
    ⟨closure_mono hs_in hcl, fun h ↦ hni (interior_mono hin_out h)⟩⟩

private lemma canonicalX1_mem_frontier_both {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) :
    canonicalX1 (n := n) r ∈ frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∧
      canonicalX1 (n := n) r ∈ frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  apply mem_frontier_outer_and_inner hr hσ₁ hσ₂ hL
  · rw [Metric.mem_closure_iff]
    intro δ hδ
    let ε := min (δ / 2) (min (L / (2 * σ₁)) r)
    have hε0 : 0 < ε := lt_min (half_pos hδ) (lt_min (div_pos hL (by positivity)) hr)
    have hε1 : ε < L / σ₁ := by
      have hle : ε ≤ L / (2 * σ₁) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hpos : 0 < L / (2 * σ₁) := div_pos hL (by positivity)
      have h2 : L / σ₁ = 2 * (L / (2 * σ₁)) := by field_simp [hσ₁.ne']
      linarith
    have hε2 : ε < 2 * r := by
      have hle : ε ≤ r := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    refine ⟨canonicalX1 r + ε • unitVecE1 n,
      canonicalX1_add_smul_e1_in (n := n) hr hσ₁ hσ₂ hL hr2 hε0 hε1 hε2, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitVecE1, mul_one,
      Real.norm_of_nonneg hε0.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    rintro ⟨δ, hδ, hsub⟩
    have hmem : canonicalX1 r + (-(δ / 2)) • unitVecE1 n ∈ ball (canonicalX1 r) δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVecE1, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    exact canonicalX1_sub_smul_e1_out hr hσ₁ hσ₂ hL (half_pos hδ) (hsub hmem)

/-- Lemma 4.3 (`lem: 1D analyze`, part (i) for $\mathcal{M}^\uparrow$): if
$0 < r \le \frac{L}{2 \sigma_2}$, then $x_1^* \in \partial \mathcal{M}^\uparrow$. -/
theorem canonicalX1_mem_frontier_outerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) :
    canonicalX1 (n := n) r ∈ frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :=
  (canonicalX1_mem_frontier_both hr hσ₁ hσ₂ hL hr2).1

/-- Lemma 4.3 (`lem: 1D analyze`, part (i) for $\mathcal{M}_\downarrow$): if
$0 < r \le \frac{L}{2 \sigma_2}$, then $x_1^* \in \partial \mathcal{M}_\downarrow$. -/
theorem canonicalX1_mem_frontier_innerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) :
    canonicalX1 (n := n) r ∈ frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :=
  (canonicalX1_mem_frontier_both hr hσ₁ hσ₂ hL hr2).2

private lemma neg_image_outerApprox {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ -y) ''
        outerApprox (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L =
      outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have h := outerApprox_comp_isometry (LinearIsometryEquiv.neg ℝ) 0
    (canonicalX1 (n := n) r) (canonicalX2 r) σ₂ σ₁ L
  have hneg : ∀ y : EuclideanSpace ℝ (Fin n),
      (LinearIsometryEquiv.neg ℝ) y + 0 = -y := fun _ ↦ add_zero _
  simp_rw [hneg] at h
  rw [neg_canonicalX1, neg_canonicalX2] at h
  conv_rhs at h => rw [outerApprox_swap]
  exact h

private lemma neg_image_innerApprox {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ -y) ''
        innerApprox (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L =
      innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have h := innerApprox_comp_isometry (LinearIsometryEquiv.neg ℝ) 0
    (canonicalX1 (n := n) r) (canonicalX2 r) σ₂ σ₁ L
  have hneg : ∀ y : EuclideanSpace ℝ (Fin n),
      (LinearIsometryEquiv.neg ℝ) y + 0 = -y := fun _ ↦ add_zero _
  simp_rw [hneg] at h
  rw [neg_canonicalX1, neg_canonicalX2] at h
  conv_rhs at h => rw [innerApprox_swap]
  exact h

/-- Lemma 4.3 (`lem: 1D analyze`, part (ii) for $\mathcal{M}^\uparrow$): if
$0 < r \le \frac{L}{2 \sigma_1}$, then $x_2^* \in \partial \mathcal{M}^\uparrow$. -/
theorem canonicalX2_mem_frontier_outerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr1 : r ≤ L / (2 * σ₁)) :
    canonicalX2 (n := n) r ∈ frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  have h1 := canonicalX1_mem_frontier_outerApprox (n := n) hr hσ₂ hσ₁ hL hr1
  have himg : (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) (canonicalX1 r) ∈
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ''
        frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L) :=
    mem_image_of_mem _ h1
  rw [(Homeomorph.neg (EuclideanSpace ℝ (Fin n))).image_frontier] at himg
  change -(canonicalX1 r) ∈
    frontier ((fun y : EuclideanSpace ℝ (Fin n) ↦ -y) ''
      outerApprox (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L) at himg
  rw [neg_canonicalX1, neg_image_outerApprox] at himg
  exact himg

/-- Lemma 4.3 (`lem: 1D analyze`, part (ii) for $\mathcal{M}_\downarrow$): if
$0 < r \le \frac{L}{2 \sigma_1}$, then $x_2^* \in \partial \mathcal{M}_\downarrow$. -/
theorem canonicalX2_mem_frontier_innerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr1 : r ≤ L / (2 * σ₁)) :
    canonicalX2 (n := n) r ∈ frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  have h1 := canonicalX1_mem_frontier_innerApprox (n := n) hr hσ₂ hσ₁ hL hr1
  have himg : (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) (canonicalX1 r) ∈
      (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ''
        frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L) :=
    mem_image_of_mem _ h1
  rw [(Homeomorph.neg (EuclideanSpace ℝ (Fin n))).image_frontier] at himg
  change -(canonicalX1 r) ∈
    frontier ((fun y : EuclideanSpace ℝ (Fin n) ↦ -y) ''
      innerApprox (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L) at himg
  rw [neg_canonicalX1, neg_image_innerApprox] at himg
  exact himg

end Lemma4_3

section Lemma4_4

/-- Lemma 4.4 (`lem: point below`): if $x \in \mathrm{dom}(\varphi)$ with $-r \le x_1 = y_1 \le r$,
$\|\tilde{\mathbf{y}}\| < \|\tilde{\mathbf{x}}\|$, and $\varphi(x) \ge 0$, then either
$y \in \{x_1^*, x_2^*\}$ or $y \in (\mathcal{B}_1 \cap \mathcal{B}_2) \setminus \{x_1^*, x_2^*\}$
with $\varphi(y) > 0$. -/
theorem varphiGap_pos_of_norm_tailVec_lt {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx1_lo : -r ≤ x 0) (hx1_hi : x 0 ≤ r)
    (h0 : x 0 = y 0) (ht : ‖tailVec y‖ < ‖tailVec x‖)
    (hφ : 0 ≤ varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x) :
    y = canonicalX1 r ∨ y = canonicalX2 r ∨
      (y ∈ Metric.ball (canonicalX1 r) (L / σ₁) ∧
       y ∈ Metric.ball (canonicalX2 r) (L / σ₂) ∧
       y ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
       0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L y) := by
  by_cases hy1 : y = canonicalX1 r
  · exact Or.inl hy1
  by_cases hy2 : y = canonicalX2 r
  · exact Or.inr (Or.inl hy2)
  right; right
  rcases mem_validDomain_iff.mp hx with ⟨⟨hxb1, hxb2⟩, hx1_ne, hx2_ne⟩
  rw [mem_closedBall, dist_eq_norm] at hxb1 hxb2
  have ht_sq : ‖tailVec y‖ ^ 2 < ‖tailVec x‖ ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (tailVec y)]) ht
  have hd1_lt : ‖y - canonicalX1 r‖ < ‖x - canonicalX1 r‖ := by
    have hsq : ‖y - canonicalX1 r‖ ^ 2 < ‖x - canonicalX1 r‖ ^ 2 := by
      rw [norm_sub_canonicalX1_sq, norm_sub_canonicalX1_sq, h0]; linarith
    nlinarith [norm_nonneg (y - canonicalX1 r), norm_nonneg (x - canonicalX1 r)]
  have hd2_lt : ‖y - canonicalX2 r‖ < ‖x - canonicalX2 r‖ := by
    have hsq : ‖y - canonicalX2 r‖ ^ 2 < ‖x - canonicalX2 r‖ ^ 2 := by
      rw [norm_sub_canonicalX2_sq, norm_sub_canonicalX2_sq, h0]; linarith
    nlinarith [norm_nonneg (y - canonicalX2 r), norm_nonneg (x - canonicalX2 r)]
  have hyb1 : y ∈ ball (canonicalX1 r) (L / σ₁) := by
    rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hd1_lt hxb1
  have hyb2 : y ∈ ball (canonicalX2 r) (L / σ₂) := by
    rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hd2_lt hxb2
  have hyV : y ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
    mem_validDomain_iff.mpr ⟨⟨ball_subset_closedBall hyb1, ball_subset_closedBall hyb2⟩, hy1, hy2⟩
  have hdy1_pos : 0 < ‖y - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy1)
  have hdy2_pos : 0 < ‖y - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy2)
  have ha1_le : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y ≤
      alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x := by
    have hcos : Real.cos (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) ≤
        Real.cos (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y) := by
      rw [cos_alphaAngle_canonicalX1 hr, cos_alphaAngle_canonicalX1 hr, h0]
      exact div_le_div_of_nonneg_left (by linarith) hdy1_pos hd1_lt.le
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp hcos
  have ha2_ge : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x ≤
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y := by
    have hcos : Real.cos (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y) ≤
        Real.cos (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) := by
      rw [cos_alphaAngle_canonicalX2 hr, cos_alphaAngle_canonicalX2 hr, h0]
      have hneg : 0 ≤ -(y 0 - r) := by linarith
      have hdiv := div_le_div_of_nonneg_left hneg hdy2_pos hd2_lt.le
      have h1 : -(y 0 - r) / ‖x - canonicalX2 r‖ = -((y 0 - r) / ‖x - canonicalX2 r‖) := neg_div _ _
      have h2 : -(y 0 - r) / ‖y - canonicalX2 r‖ = -((y 0 - r) / ‖y - canonicalX2 r‖) := neg_div _ _
      rw [h1, h2] at hdiv
      linarith
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩).mp hcos
  have hpsi_le : psiAngle (canonicalX1 r) (canonicalX2 r) y ≤
      psiAngle (canonicalX1 r) (canonicalX2 r) x := by
    rw [psiAngle_def, psiAngle_def]; linarith
  have hphi1_lt : phiTilde (canonicalX1 r) σ₁ L x < phiTilde (canonicalX1 r) σ₁ L y := by
    rw [phiTilde_def, phiTilde_def]
    apply Real.strictAntiOn_arccos
    · exact ⟨by linarith [mul_nonneg (div_nonneg hσ₁.le hL.le) (norm_nonneg (y - canonicalX1 r))],
        by calc σ₁ / L * ‖y - canonicalX1 r‖ ≤ σ₁ / L * (L / σ₁) :=
              mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hd1_lt hxb1)) (by positivity)
          _ = 1 := by field_simp [hσ₁.ne', hL.ne']⟩
    · exact ⟨by linarith [mul_nonneg (div_nonneg hσ₁.le hL.le) (norm_nonneg (x - canonicalX1 r))],
        by calc σ₁ / L * ‖x - canonicalX1 r‖ ≤ σ₁ / L * (L / σ₁) :=
              mul_le_mul_of_nonneg_left hxb1 (by positivity)
          _ = 1 := by field_simp [hσ₁.ne', hL.ne']⟩
    · exact mul_lt_mul_of_pos_left hd1_lt (div_pos hσ₁ hL)
  have hphi2_lt : phiTilde (canonicalX2 r) σ₂ L x < phiTilde (canonicalX2 r) σ₂ L y := by
    rw [phiTilde_def, phiTilde_def]
    apply Real.strictAntiOn_arccos
    · exact ⟨by linarith [mul_nonneg (div_nonneg hσ₂.le hL.le) (norm_nonneg (y - canonicalX2 r))],
        by calc σ₂ / L * ‖y - canonicalX2 r‖ ≤ σ₂ / L * (L / σ₂) :=
              mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hd2_lt hxb2)) (by positivity)
          _ = 1 := by field_simp [hσ₂.ne', hL.ne']⟩
    · exact ⟨by linarith [mul_nonneg (div_nonneg hσ₂.le hL.le) (norm_nonneg (x - canonicalX2 r))],
        by calc σ₂ / L * ‖x - canonicalX2 r‖ ≤ σ₂ / L * (L / σ₂) :=
              mul_le_mul_of_nonneg_left hxb2 (by positivity)
          _ = 1 := by field_simp [hσ₂.ne', hL.ne']⟩
    · exact mul_lt_mul_of_pos_left hd2_lt (div_pos hσ₂ hL)
  refine ⟨hyb1, hyb2, hyV, ?_⟩
  rw [varphiGap_def] at hφ ⊢
  linarith

end Lemma4_4

section Lemma4_5

private lemma sphere1_cos_diff_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx1 : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁)) :
    (Real.cos (phiTilde (canonicalX2 r) σ₂ L x) -
        Real.cos (psiAngle (canonicalX1 r) (canonicalX2 r) x)) *
      (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) =
      2 * r * (1 + 2 * betaParam σ₁ σ₂) * (lambda1 r σ₁ σ₂ L - x 0) := by
  rcases mem_validDomain_iff.mp hx with ⟨⟨_, hb2⟩, hx1_ne, hx2_ne⟩
  rw [mem_sphere, dist_eq_norm] at hx1
  rw [cos_phiTilde hσ₂ hL hb2, cos_psiAngle_canonical hr hx1_ne hx2_ne]
  have hd1 : ‖x - canonicalX1 r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1_ne)
  have hd2 : ‖x - canonicalX2 r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx2_ne)
  have hnorm_sq := norm_sq_eq_first_sq_add_tailVec_sq x
  have hd1_sq := norm_sub_canonicalX1_sq r x
  have hd2_sq := norm_sub_canonicalX2_sq r x
  have htail : ‖tailVec x‖ ^ 2 = (L / σ₁) ^ 2 - (x 0 + r) ^ 2 := by
    rw [hx1] at hd1_sq; linarith
  have hnorm_x : ‖x‖ ^ 2 - r ^ 2 = (L / σ₁) ^ 2 - 2 * r * x 0 - 2 * r ^ 2 := by
    rw [hnorm_sq, htail]; ring
  have hd2_val : ‖x - canonicalX2 r‖ ^ 2 = (L / σ₁) ^ 2 - 4 * r * x 0 := by
    rw [hd2_sq, htail]; ring
  have hlhs :
      (σ₂ / L * ‖x - canonicalX2 r‖ -
          -(‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖)) *
        (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) =
      σ₂ / L * ‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖ ^ 2 + (‖x‖ ^ 2 - r ^ 2) := by
    field_simp [hd1, hd2, hL.ne']
    ring
  rw [hlhs, hx1, hd2_val, hnorm_x, lambda1_def, betaParam_def, gammaParam_def]
  have hden : σ₁ + 2 * σ₂ ≠ 0 := by positivity
  field_simp [hr.ne', hσ₁.ne', hσ₂.ne', hL.ne', hden]
  ring

private lemma sphere1_varphiGap_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x =
      phiTilde (canonicalX2 r) σ₂ L x - psiAngle (canonicalX1 r) (canonicalX2 r) x := by
  rw [mem_sphere, dist_eq_norm] at hx1
  rw [varphiGap_def, phiTilde_def, hx1]
  have h1 : σ₁ / L * (L / σ₁) = 1 := by field_simp [hσ₁.ne', hL.ne']
  rw [h1, Real.arccos_one, zero_add]

/-- Lemma 4.5 (`lem: point on R_n`, part (i), `<`): on $\partial \mathcal{B}_1 \cap
\mathrm{dom}(\varphi)$, $\varphi(x) < 0 \iff x_1 < \lambda_1$. -/
theorem varphiGap_lt_zero_iff_of_mem_sphere1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx1 : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0 ↔ x 0 < lambda1 r σ₁ σ₂ L := by
  rw [sphere1_varphiGap_eq hσ₁ hL hx1, sub_lt_zero]
  rcases mem_validDomain_iff.mp hx with ⟨⟨_, hb2⟩, hx1_ne, hx2_ne⟩
  have hm1 : phiTilde (canonicalX2 r) σ₂ L x ∈ Set.Icc 0 Real.pi :=
    ⟨(phiTilde_mem_Icc hσ₂ hL hb2).1,
      le_trans (phiTilde_mem_Icc hσ₂ hL hb2).2 (by linarith [Real.pi_pos])⟩
  have hm2 : psiAngle (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
    psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1_ne hx2_ne
  rw [← Real.strictAntiOn_cos.lt_iff_gt hm2 hm1, ← sub_pos]
  have hd_pos : 0 < ‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx1_ne))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hx2_ne))
  have hc_pos : 0 < 2 * r * (1 + 2 * betaParam σ₁ σ₂) := by rw [betaParam_def]; positivity
  rw [← mul_pos_iff_of_pos_right hd_pos, sphere1_cos_diff_eq hr hσ₁ hσ₂ hL hx hx1,
    mul_pos_iff_of_pos_left hc_pos, sub_pos]

/-- Lemma 4.5 (`lem: point on R_n`, part (i), `=`): on $\partial \mathcal{B}_1 \cap
\mathrm{dom}(\varphi)$, $\varphi(x) = 0 \iff x_1 = \lambda_1$. -/
theorem varphiGap_eq_zero_iff_of_mem_sphere1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx1 : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x = 0 ↔ x 0 = lambda1 r σ₁ σ₂ L := by
  rw [sphere1_varphiGap_eq hσ₁ hL hx1, sub_eq_zero]
  rcases mem_validDomain_iff.mp hx with ⟨⟨_, hb2⟩, hx1_ne, hx2_ne⟩
  have hm1 : phiTilde (canonicalX2 r) σ₂ L x ∈ Set.Icc 0 Real.pi :=
    ⟨(phiTilde_mem_Icc hσ₂ hL hb2).1,
      le_trans (phiTilde_mem_Icc hσ₂ hL hb2).2 (by linarith [Real.pi_pos])⟩
  have hm2 : psiAngle (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
    psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1_ne hx2_ne
  rw [← Real.injOn_cos.eq_iff hm1 hm2, ← sub_eq_zero]
  have hd_ne : ‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1_ne))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx2_ne))
  have hc_ne : 2 * r * (1 + 2 * betaParam σ₁ σ₂) ≠ 0 := by rw [betaParam_def]; positivity
  rw [← mul_eq_zero_iff_right hd_ne, sphere1_cos_diff_eq hr hσ₁ hσ₂ hL hx hx1,
    mul_eq_zero_iff_left hc_ne, sub_eq_zero, eq_comm]

/-- Lemma 4.5 (`lem: point on R_n`, part (i), `>`): on $\partial \mathcal{B}_1 \cap
\mathrm{dom}(\varphi)$, $0 < \varphi(x) \iff \lambda_1 < x_1$. -/
theorem varphiGap_pos_iff_of_mem_sphere1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx1 : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁)) :
    0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x ↔ lambda1 r σ₁ σ₂ L < x 0 := by
  have hlt := varphiGap_lt_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hx hx1
  have heq := varphiGap_eq_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hx hx1
  constructor <;> intro h
  · rcases lt_trichotomy (x 0) (lambda1 r σ₁ σ₂ L) with h1 | h1 | h1
    · linarith [hlt.mpr h1]
    · linarith [heq.mpr h1]
    · exact h1
  · rcases lt_trichotomy (varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x) 0 with h1 | h1 | h1
    · linarith [hlt.mp h1]
    · linarith [heq.mp h1]
    · exact h1

private lemma neg_mem_sphere1 {n : ℕ} [NeZero n] {r σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx2 : x ∈ Metric.sphere (canonicalX2 r) (L / σ₂)) :
    -x ∈ Metric.sphere (canonicalX1 r) (L / σ₂) := by
  rw [mem_sphere, dist_eq_norm, norm_neg_sub_canonicalX1]; exact mem_sphere.mp hx2

/-- Lemma 4.5 (`lem: point on R_n`, part (ii), `<`): on $\partial \mathcal{B}_2 \cap
\mathrm{dom}(\varphi)$, $\varphi(x) < 0 \iff \lambda_2 < x_1$. -/
theorem varphiGap_lt_zero_iff_of_mem_sphere2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx2 : x ∈ Metric.sphere (canonicalX2 r) (L / σ₂)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0 ↔ lambda2 r σ₁ σ₂ L < x 0 := by
  have h := varphiGap_lt_zero_iff_of_mem_sphere1 hr hσ₂ hσ₁ hL
    (validDomain_neg_iff.mpr hx) (neg_mem_sphere1 hx2)
  rw [varphiGap_neg] at h
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr]
  change varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0 ↔ -(x 0) < lambda1 r σ₂ σ₁ L at h
  rw [h]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Lemma 4.5 (`lem: point on R_n`, part (ii), `=`): on $\partial \mathcal{B}_2 \cap
\mathrm{dom}(\varphi)$, $\varphi(x) = 0 \iff x_1 = \lambda_2$. -/
theorem varphiGap_eq_zero_iff_of_mem_sphere2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx2 : x ∈ Metric.sphere (canonicalX2 r) (L / σ₂)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x = 0 ↔ x 0 = lambda2 r σ₁ σ₂ L := by
  have h := varphiGap_eq_zero_iff_of_mem_sphere1 hr hσ₂ hσ₁ hL
    (validDomain_neg_iff.mpr hx) (neg_mem_sphere1 hx2)
  rw [varphiGap_neg] at h
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr]
  change varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x = 0 ↔ -(x 0) = lambda1 r σ₂ σ₁ L at h
  rw [h]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Lemma 4.5 (`lem: point on R_n`, part (ii), `>`): on $\partial \mathcal{B}_2 \cap
\mathrm{dom}(\varphi)$, $0 < \varphi(x) \iff x_1 < \lambda_2$. -/
theorem varphiGap_pos_iff_of_mem_sphere2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hx2 : x ∈ Metric.sphere (canonicalX2 r) (L / σ₂)) :
    0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x ↔ x 0 < lambda2 r σ₁ σ₂ L := by
  have h := varphiGap_pos_iff_of_mem_sphere1 hr hσ₂ hσ₁ hL
    (validDomain_neg_iff.mpr hx) (neg_mem_sphere1 hx2)
  rw [varphiGap_neg] at h
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr]
  change 0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x ↔ lambda1 r σ₂ σ₁ L < -(x 0) at h
  rw [h]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

end Lemma4_5

section Lemma4_6

private lemma lambda1_sub_bound_eq {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    lambda1 r σ₁ σ₂ L - (L / σ₁ - r) =
      (L - 2 * σ₁ * r) * ((σ₁ + σ₂) * L - 2 * σ₁ * σ₂ * r) /
        (2 * r * σ₁ ^ 2 * (σ₁ + 2 * σ₂)) := by
  simp only [lambda1_def, betaParam_def, gammaParam_def]
  have h1 : σ₁ + 2 * σ₂ ≠ 0 := by positivity
  field_simp [hr.ne', hσ₁.ne', hσ₂.ne', h1]; ring

private lemma nu1_radicand_factored {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) :
    -((gammaParam σ₁ L / r ^ 2 - 4) *
        ((1 + betaParam σ₁ σ₂) ^ 2 * (gammaParam σ₁ L / r ^ 2) - 4 * betaParam σ₁ σ₂ ^ 2)) =
      ((2 * σ₁ * r) ^ 2 - L ^ 2) * (((σ₁ + σ₂) * L) ^ 2 - (2 * σ₁ * σ₂ * r) ^ 2) /
        (r ^ 4 * σ₁ ^ 6) := by
  simp only [betaParam_def, gammaParam_def]
  field_simp [hr.ne', hσ₁.ne']; ring

private lemma r_hi_to_mul_le {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂)) : 2 * σ₁ * σ₂ * r ≤ (σ₁ + σ₂) * L := by
  have hsum : (L / 2) * (1 / σ₁ + 1 / σ₂) = (σ₁ + σ₂) * L / (2 * σ₁ * σ₂) := by
    field_simp [hσ₁.ne', hσ₂.ne']; ring
  rw [hsum, le_div_iff₀ (by positivity : 0 < 2 * σ₁ * σ₂)] at hr_hi; linarith

private lemma r_hi_to_mul_lt {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) : 2 * σ₁ * σ₂ * r < (σ₁ + σ₂) * L := by
  have hsum : (L / 2) * (1 / σ₁ + 1 / σ₂) = (σ₁ + σ₂) * L / (2 * σ₁ * σ₂) := by
    field_simp [hσ₁.ne', hσ₂.ne']; ring
  rw [hsum, lt_div_iff₀ (by positivity : 0 < 2 * σ₁ * σ₂)] at hr_hi; linarith

/-- Nonnegativity of $\nu_1$. -/
theorem nu1_nonneg {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 ≤ nu1 r σ₁ σ₂ L := by
  rw [nu1_def, betaParam_def]
  exact mul_nonneg (div_nonneg hr.le (by positivity)) (Real.sqrt_nonneg _)

/-- Nonnegativity of $\nu_2$. -/
theorem nu2_nonneg {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 ≤ nu2 r σ₁ σ₂ L := by
  rw [nu2_eq_nu1 hσ₁ hσ₂ hr]; exact nu1_nonneg hr hσ₂ hσ₁

/-- Squared transverse seam radius identity $\nu_1^2 = (L / \sigma_1)^2 - (\lambda_1 + r)^2$. -/
theorem nu1_sq_eq {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    (nu1 r σ₁ σ₂ L) ^ 2 = (L / σ₁) ^ 2 - (lambda1 r σ₁ σ₂ L + r) ^ 2 := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have h1 : L ≤ 2 * σ₁ * r := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * σ₁)).mp hr_lo; linarith
  have h2 := r_hi_to_mul_le hσ₁ hσ₂ hr_hi
  have hp1 : 0 < 2 * σ₁ * σ₂ * r := by positivity
  have hrad : 0 ≤ -((gammaParam σ₁ L / r ^ 2 - 4) *
      ((1 + betaParam σ₁ σ₂) ^ 2 * (gammaParam σ₁ L / r ^ 2) - 4 * betaParam σ₁ σ₂ ^ 2)) := by
    rw [nu1_radicand_factored hr hσ₁]
    exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by positivity)
  rw [nu1_def, mul_pow, Real.sq_sqrt hrad]
  simp only [lambda1_def, betaParam_def, gammaParam_def]
  have hden : σ₁ + 2 * σ₂ ≠ 0 := by positivity
  field_simp [hr.ne', hσ₁.ne', hσ₂.ne', hden]; ring

/-- Squared transverse seam radius identity $\nu_2^2 = (L / \sigma_2)^2 - (\lambda_2 - r)^2$. -/
theorem nu2_sq_eq {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    (nu2 r σ₁ σ₂ L) ^ 2 = (L / σ₂) ^ 2 - (lambda2 r σ₁ σ₂ L - r) ^ 2 := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  rw [nu2_eq_nu1 hσ₁ hσ₂ hr, lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr,
    nu1_sq_eq hσ₂ hσ₁ hL hr_lo (by rwa [add_comm])]; ring

/-- Strict positivity of $\nu_1$ on the open seam regime
$r \in \big(\frac{L}{2\sigma_1}, \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})\big)$. -/
theorem nu1_pos {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    0 < nu1 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have h1 : L < 2 * σ₁ * r := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * σ₁)).mp hr_lo; linarith
  have h2 := r_hi_to_mul_lt hσ₁ hσ₂ hr_hi
  have hp1 : 0 < 2 * σ₁ * σ₂ * r := by positivity
  rw [nu1_def, nu1_radicand_factored hr hσ₁, betaParam_def]
  exact mul_pos (div_pos hr (by positivity))
    (Real.sqrt_pos.mpr (div_pos (mul_pos (by nlinarith) (by nlinarith)) (by positivity)))

/-- Strict positivity of $\nu_2$ on the open seam regime
$r \in \big(\frac{L}{2\sigma_2}, \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})\big)$. -/
theorem nu2_pos {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    0 < nu2 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rw [nu2_eq_nu1 hσ₁ hσ₂ hr]; exact nu1_pos hσ₂ hσ₁ hL hr_lo (by rwa [add_comm])

private lemma norm_sub1_sq_diff_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda1 r σ₁ σ₂ L) :
    ‖x - canonicalX1 r‖ ^ 2 - (L / σ₁) ^ 2 = ‖tailVec x‖ ^ 2 - (nu1 r σ₁ σ₂ L) ^ 2 := by
  rw [norm_sub_canonicalX1_sq, hx0, nu1_sq_eq hσ₁ hσ₂ hL hr_lo hr_hi]; ring

/-- On the hyperplane $x_1 = \lambda_1$, membership in $\overline{\mathcal{B}}_1$ is equivalent
to $\|\tilde{\mathbf{x}}\| \le \nu_1$. -/
theorem mem_closedBall1_of_eq_lambda1_iff {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda1 r σ₁ σ₂ L) :
    x ∈ Metric.closedBall (canonicalX1 r) (L / σ₁) ↔ ‖tailVec x‖ ≤ nu1 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have hsq := norm_sub1_sq_diff_eq hσ₁ hσ₂ hL hr_lo hr_hi hx0
  rw [mem_closedBall, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - canonicalX1 r), norm_nonneg (tailVec x),
    nu1_nonneg (L := L) hr hσ₁ hσ₂, div_pos hL hσ₁]

/-- On the hyperplane $x_1 = \lambda_1$, membership in $\mathcal{B}_1$ is equivalent
to $\|\tilde{\mathbf{x}}\| < \nu_1$. -/
theorem mem_ball1_of_eq_lambda1_iff {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda1 r σ₁ σ₂ L) :
    x ∈ Metric.ball (canonicalX1 r) (L / σ₁) ↔ ‖tailVec x‖ < nu1 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have hsq := norm_sub1_sq_diff_eq hσ₁ hσ₂ hL hr_lo hr_hi hx0
  rw [mem_ball, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - canonicalX1 r), norm_nonneg (tailVec x),
    nu1_nonneg (L := L) hr hσ₁ hσ₂, div_pos hL hσ₁]

/-- On the hyperplane $x_1 = \lambda_1$, membership in $\partial \mathcal{B}_1$ is equivalent
to $\|\tilde{\mathbf{x}}\| = \nu_1$. -/
theorem mem_sphere1_of_eq_lambda1_iff {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda1 r σ₁ σ₂ L) :
    x ∈ Metric.sphere (canonicalX1 r) (L / σ₁) ↔ ‖tailVec x‖ = nu1 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have hsq := norm_sub1_sq_diff_eq hσ₁ hσ₂ hL hr_lo hr_hi hx0
  rw [mem_sphere, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - canonicalX1 r), norm_nonneg (tailVec x),
    nu1_nonneg (L := L) hr hσ₁ hσ₂, div_pos hL hσ₁]

private lemma norm_sub2_sq_diff_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda2 r σ₁ σ₂ L) :
    ‖x - canonicalX2 r‖ ^ 2 - (L / σ₂) ^ 2 = ‖tailVec x‖ ^ 2 - (nu2 r σ₁ σ₂ L) ^ 2 := by
  rw [norm_sub_canonicalX2_sq, hx0, nu2_sq_eq hσ₁ hσ₂ hL hr_lo hr_hi]; ring

/-- On the hyperplane $x_1 = \lambda_2$, membership in $\overline{\mathcal{B}}_2$ is equivalent
to $\|\tilde{\mathbf{x}}\| \le \nu_2$. -/
theorem mem_closedBall2_of_eq_lambda2_iff {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda2 r σ₁ σ₂ L) :
    x ∈ Metric.closedBall (canonicalX2 r) (L / σ₂) ↔ ‖tailVec x‖ ≤ nu2 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have hsq := norm_sub2_sq_diff_eq hσ₁ hσ₂ hL hr_lo hr_hi hx0
  rw [mem_closedBall, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - canonicalX2 r), norm_nonneg (tailVec x),
    nu2_nonneg (L := L) hr hσ₁ hσ₂, div_pos hL hσ₂]

/-- On the hyperplane $x_1 = \lambda_2$, membership in $\mathcal{B}_2$ is equivalent
to $\|\tilde{\mathbf{x}}\| < \nu_2$. -/
theorem mem_ball2_of_eq_lambda2_iff {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda2 r σ₁ σ₂ L) :
    x ∈ Metric.ball (canonicalX2 r) (L / σ₂) ↔ ‖tailVec x‖ < nu2 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have hsq := norm_sub2_sq_diff_eq hσ₁ hσ₂ hL hr_lo hr_hi hx0
  rw [mem_ball, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - canonicalX2 r), norm_nonneg (tailVec x),
    nu2_nonneg (L := L) hr hσ₁ hσ₂, div_pos hL hσ₂]

/-- On the hyperplane $x_1 = \lambda_2$, membership in $\partial \mathcal{B}_2$ is equivalent
to $\|\tilde{\mathbf{x}}\| = \nu_2$. -/
theorem mem_sphere2_of_eq_lambda2_iff {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) ≤ r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda2 r σ₁ σ₂ L) :
    x ∈ Metric.sphere (canonicalX2 r) (L / σ₂) ↔ ‖tailVec x‖ = nu2 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_of_lt_of_le (div_pos hL (by positivity)) hr_lo
  have hsq := norm_sub2_sq_diff_eq hσ₁ hσ₂ hL hr_lo hr_hi hx0
  rw [mem_sphere, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - canonicalX2 r), norm_nonneg (tailVec x),
    nu2_nonneg (L := L) hr hσ₁ hσ₂, div_pos hL hσ₂]

/-- Lemma 4.6 (`lem: intersection`, part (i) for $i = 1$): if $0 < r \le \frac{L}{2 \sigma_1}$,
then $\mathcal{T} \cap \partial \mathcal{B}_1 = \emptyset$. -/
theorem algBoundarySet_inter_sphere1_eq_empty {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr1 : r ≤ L / (2 * σ₁)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ∩ Metric.sphere (canonicalX1 r) (L / σ₁) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxT hxS
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL] at hxT
  rcases hxT with ⟨hxV, hgap⟩
  have hx0 : x 0 = lambda1 r σ₁ σ₂ L :=
    (varphiGap_eq_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxV hxS).mp hgap
  have hnorm : ‖x - canonicalX1 r‖ = L / σ₁ := by simpa [mem_sphere, dist_eq_norm] using hxS
  have hsq : (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 = (L / σ₁) ^ 2 := by
    rw [← norm_sub_canonicalX1_sq, hnorm]
  have hx0_le : x 0 ≤ L / σ₁ - r := by
    have : x 0 + r ≤ L / σ₁ := by nlinarith [sq_nonneg ‖tailVec x‖, div_pos hL hσ₁]
    linarith
  have hfac := lambda1_sub_bound_eq (L := L) hr hσ₁ hσ₂
  have hf1 : 0 ≤ L - 2 * σ₁ * r := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * σ₁)).mp hr1; linarith
  have hf2 : 0 < (σ₁ + σ₂) * L - 2 * σ₁ * σ₂ * r := by nlinarith
  have hlam_ge : L / σ₁ - r ≤ lambda1 r σ₁ σ₂ L := by
    have hden : 0 ≤ 2 * r * σ₁ ^ 2 * (σ₁ + 2 * σ₂) := by positivity
    linarith [div_nonneg (mul_nonneg hf1 hf2.le) hden]
  have hlam_eq : lambda1 r σ₁ σ₂ L = L / σ₁ - r := le_antisymm (hx0 ▸ hx0_le) hlam_ge
  have hf1_zero : L - 2 * σ₁ * r = 0 := by
    have h0 : (L - 2 * σ₁ * r) * ((σ₁ + σ₂) * L - 2 * σ₁ * σ₂ * r) /
        (2 * r * σ₁ ^ 2 * (σ₁ + 2 * σ₂)) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    exact (mul_eq_zero.mp (h0.resolve_right (by positivity))).resolve_right hf2.ne'
  have hR_eq : L / σ₁ = 2 * r := by field_simp [hσ₁.ne']; linarith
  have hx0_r : x 0 = r := by linarith
  have htail0 : tailVec x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
  have hx_eq : x = canonicalX2 r := by
    ext i; by_cases hi : i = 0
    · subst hi; simp [hx0_r]
    · have hti : tailVec x i = 0 := by rw [htail0]; simp
      simpa [hi] using hti
  exact (mem_validDomain_iff.mp hxV).2.2 hx_eq

/-- Lemma 4.6 (`lem: intersection`, part (i) for $i = 2$): if $0 < r \le \frac{L}{2 \sigma_2}$,
then $\mathcal{T} \cap \partial \mathcal{B}_2 = \emptyset$. -/
theorem algBoundarySet_inter_sphere2_eq_empty {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ∩ Metric.sphere (canonicalX2 r) (L / σ₂) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxT hxS
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL] at hxT
  have hxT' : -x ∈ algBoundarySet (n := n) r σ₂ σ₁ L := by
    rw [algBoundarySet_eq_varphiGap_zero hr hσ₂ hσ₁ hL]
    exact ⟨validDomain_neg_iff.mpr hxT.1, by rw [varphiGap_neg]; exact hxT.2⟩
  exact (algBoundarySet_inter_sphere1_eq_empty (n := n) hr hσ₂ hσ₁ hL hr2).subset
    ⟨hxT', neg_mem_sphere1 hxS⟩

/-- Lemma 4.6 (`lem: intersection`, part (ii) for $i = 1$): if
$\frac{L}{2 \sigma_1} < r \le \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{T} \cap \partial \mathcal{B}_1 = \mathcal{C}_1$. -/
theorem algBoundarySet_inter_sphere1_eq_seamSet1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ∩ Metric.sphere (canonicalX1 r) (L / σ₁) =
      seamSet1 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  ext x
  simp only [mem_inter_iff, mem_seamSet1_iff]
  constructor
  · rintro ⟨hxT, hxS⟩
    rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL] at hxT
    have hx0 : x 0 = lambda1 r σ₁ σ₂ L :=
      (varphiGap_eq_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxT.1 hxS).mp hxT.2
    exact ⟨hx0, (mem_sphere1_of_eq_lambda1_iff hσ₁ hσ₂ hL hr_lo.le hr_hi hx0).mp hxS⟩
  · rintro ⟨hx0, htail⟩
    have hxS : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁) :=
      (mem_sphere1_of_eq_lambda1_iff hσ₁ hσ₂ hL hr_lo.le hr_hi hx0).mpr htail
    have hd2_sq : ‖x - canonicalX2 r‖ ^ 2 = (L / σ₁) ^ 2 - 4 * r * lambda1 r σ₁ σ₂ L := by
      rw [norm_sub_canonicalX2_sq, hx0, htail, nu1_sq_eq hσ₁ hσ₂ hL hr_lo.le hr_hi]; ring
    have hdiff_b2 : (L / σ₂) ^ 2 - ((L / σ₁) ^ 2 - 4 * r * lambda1 r σ₁ σ₂ L) =
        (((σ₁ + σ₂) * L) ^ 2 - (2 * σ₁ * σ₂ * r) ^ 2) / (σ₁ * σ₂ ^ 2 * (σ₁ + 2 * σ₂)) := by
      simp only [lambda1_def, betaParam_def, gammaParam_def]
      have hden : σ₁ + 2 * σ₂ ≠ 0 := by positivity
      field_simp [hr.ne', hσ₁.ne', hσ₂.ne', hden]; ring
    have hxb2 : x ∈ Metric.closedBall (canonicalX2 r) (L / σ₂) := by
      rw [mem_closedBall, dist_eq_norm]
      have hmul := r_hi_to_mul_le hσ₁ hσ₂ hr_hi
      have hp : 0 < 2 * σ₁ * σ₂ * r := by positivity
      have hsq_ge : 0 ≤ (L / σ₂) ^ 2 - ‖x - canonicalX2 r‖ ^ 2 := by
        rw [hd2_sq, hdiff_b2]; exact div_nonneg (by nlinarith) (by positivity)
      nlinarith [norm_nonneg (x - canonicalX2 r), div_pos hL hσ₂]
    have hx1_ne : x ≠ canonicalX1 r := fun h ↦
      (div_pos hL hσ₁).ne (by simpa [mem_sphere, dist_eq_norm, h] using hxS)
    have hlam_lt_r : lambda1 r σ₁ σ₂ L < r := by
      have hrew : lambda1 r σ₁ σ₂ L - r =
          (σ₁ + σ₂) * (L ^ 2 - (2 * σ₁ * r) ^ 2) / (2 * r * σ₁ ^ 2 * (σ₁ + 2 * σ₂)) := by
        simp only [lambda1_def, betaParam_def, gammaParam_def]
        have hden : σ₁ + 2 * σ₂ ≠ 0 := by positivity
        field_simp [hr.ne', hσ₁.ne', hσ₂.ne', hden]; ring
      have hmul : L < 2 * σ₁ * r := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * σ₁)).mp hr_lo; linarith
      have hneg : lambda1 r σ₁ σ₂ L - r < 0 := by
        rw [hrew]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by nlinarith))
          (by positivity)
      linarith
    have hx2_ne : x ≠ canonicalX2 r := fun h ↦ by
      have : x 0 = r := by rw [h]; simp
      linarith
    have hxV : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
      mem_validDomain_iff.mpr ⟨⟨sphere_subset_closedBall hxS, hxb2⟩, hx1_ne, hx2_ne⟩
    refine ⟨?_, hxS⟩
    rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL]
    exact ⟨hxV, (varphiGap_eq_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxV hxS).mpr hx0⟩

/-- Lemma 4.6 (`lem: intersection`, part (ii) for $i = 2$): if
$\frac{L}{2 \sigma_2} < r \le \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{T} \cap \partial \mathcal{B}_2 = \mathcal{C}_2$. -/
theorem algBoundarySet_inter_sphere2_eq_seamSet2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r ≤ (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ∩ Metric.sphere (canonicalX2 r) (L / σ₂) =
      seamSet2 r σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have h1 := algBoundarySet_inter_sphere1_eq_seamSet1 (n := n) hσ₂ hσ₁ hL hr_lo
    (by rwa [add_comm])
  ext x
  have hmem := Set.ext_iff.mp h1 (-x)
  simp only [mem_inter_iff, mem_seamSet1_iff, mem_seamSet2_iff] at hmem ⊢
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₂ hσ₁ hL] at hmem
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL]
  simp only [Set.mem_ofPred_eq, validDomain_neg_iff, varphiGap_neg,
    mem_sphere, dist_eq_norm, norm_neg_sub_canonicalX1, tailVec_neg, norm_neg,
    ← nu2_eq_nu1 hσ₁ hσ₂ hr] at hmem ⊢
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr]
  change (x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x = 0) ∧
      ‖x - canonicalX2 r‖ = L / σ₂ ↔
      -(x 0) = lambda1 r σ₂ σ₁ L ∧ ‖tailVec x‖ = nu2 r σ₁ σ₂ L at hmem
  rw [hmem]
  exact ⟨fun ⟨h0, ht⟩ ↦ ⟨by linarith, ht⟩, fun ⟨h0, ht⟩ ↦ ⟨by linarith, ht⟩⟩

end Lemma4_6

section Lemma4_7

/-- Lemma 4.7 (`lem: compare x1`, part (i)): if $0 < r \le \frac{L}{2 \sigma_1}$, then
$\lambda_1 \ge \frac{L}{\sigma_1} - r$, with equality iff $r = \frac{L}{2 \sigma_1}$. -/
theorem lambda1_ge_of_le {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) (hr1 : r ≤ L / (2 * σ₁)) :
    L / σ₁ - r ≤ lambda1 r σ₁ σ₂ L ∧
      (lambda1 r σ₁ σ₂ L = L / σ₁ - r ↔ r = L / (2 * σ₁)) := by
  have hfac := lambda1_sub_bound_eq (L := L) hr hσ₁ hσ₂
  have hf1 : 0 ≤ L - 2 * σ₁ * r := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * σ₁)).mp hr1; linarith
  have hf2 : 0 < (σ₁ + σ₂) * L - 2 * σ₁ * σ₂ * r := by nlinarith
  have hden : 0 < 2 * r * σ₁ ^ 2 * (σ₁ + 2 * σ₂) := by positivity
  refine ⟨by linarith [div_nonneg (mul_nonneg hf1 hf2.le) hden.le], ?_⟩
  rw [← sub_eq_zero, hfac, div_eq_zero_iff]
  constructor
  · intro h0
    have h1 := (mul_eq_zero.mp (h0.resolve_right hden.ne')).resolve_right hf2.ne'
    field_simp [hσ₁.ne']; linarith
  · intro heq; left
    have h1 : L - 2 * σ₁ * r = 0 := by rw [heq]; field_simp [hσ₁.ne']; ring
    rw [h1, zero_mul]

/-- Lemma 4.7 (`lem: compare x1`, part (ii)): for $r, \sigma_1, \sigma_2, L > 0$,
$\lambda_1 < \frac{L}{\sigma_1} - r$ iff
$r \in \big(\frac{L}{2\sigma_1}, \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})\big)$. -/
theorem lambda1_lt_iff {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) :
    lambda1 r σ₁ σ₂ L < L / σ₁ - r ↔
      L / (2 * σ₁) < r ∧ r < (L / 2) * (1 / σ₁ + 1 / σ₂) := by
  have hden : 0 < 2 * r * σ₁ ^ 2 * (σ₁ + 2 * σ₂) := by positivity
  rw [← sub_neg, lambda1_sub_bound_eq hr hσ₁ hσ₂, div_neg_iff]
  have hsum : (L / 2) * (1 / σ₁ + 1 / σ₂) = (σ₁ + σ₂) * L / (2 * σ₁ * σ₂) := by
    field_simp [hσ₁.ne', hσ₂.ne']; ring
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · rw [mul_neg_iff] at hneg
      rcases hneg with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
      · exfalso; nlinarith
      · refine ⟨(div_lt_iff₀ (by positivity : 0 < 2 * σ₁)).mpr (by linarith), ?_⟩
        rw [hsum, lt_div_iff₀ (by positivity : 0 < 2 * σ₁ * σ₂)]; linarith
  · rintro ⟨hlo, hhi⟩; right
    have h1 : L - 2 * σ₁ * r < 0 := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * σ₁)).mp hlo; linarith
    have h2 : 0 < (σ₁ + σ₂) * L - 2 * σ₁ * σ₂ * r := by
      have := r_hi_to_mul_lt hσ₁ hσ₂ hhi; linarith
    exact ⟨mul_neg_of_neg_of_pos h1 h2, hden⟩

/-- Lemma 4.7 (`lem: compare x1`, part (iii)): if $0 < r \le \frac{L}{2 \sigma_2}$, then
$\lambda_2 \le r - \frac{L}{\sigma_2}$, with equality iff $r = \frac{L}{2 \sigma_2}$. -/
theorem lambda2_le_of_le {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) (hr2 : r ≤ L / (2 * σ₂)) :
    lambda2 r σ₁ σ₂ L ≤ r - L / σ₂ ∧
      (lambda2 r σ₁ σ₂ L = r - L / σ₂ ↔ r = L / (2 * σ₂)) := by
  have h := lambda1_ge_of_le hr hσ₂ hσ₁ hL hr2
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr]
  exact ⟨by linarith [h.1], by rw [← h.2]; exact ⟨fun e ↦ by linarith, fun e ↦ by linarith⟩⟩

/-- Lemma 4.7 (`lem: compare x1`, part (iv)): for $r, \sigma_1, \sigma_2, L > 0$,
$r - \frac{L}{\sigma_2} < \lambda_2$ iff
$r \in \big(\frac{L}{2\sigma_2}, \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})\big)$. -/
theorem lambda2_gt_iff {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) :
    r - L / σ₂ < lambda2 r σ₁ σ₂ L ↔
      L / (2 * σ₂) < r ∧ r < (L / 2) * (1 / σ₁ + 1 / σ₂) := by
  have h := lambda1_lt_iff (L := L) hr hσ₂ hσ₁ hL
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr, add_comm (1 / σ₁) (1 / σ₂), ← h]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- For $0 < r < \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$,
$\frac{\gamma_1 - \gamma_2}{4 r} < \lambda_1$. -/
theorem mid_lt_lambda1 {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    (gammaParam σ₁ L - gammaParam σ₂ L) / (4 * r) < lambda1 r σ₁ σ₂ L := by
  have hrew : lambda1 r σ₁ σ₂ L - (gammaParam σ₁ L - gammaParam σ₂ L) / (4 * r) =
      (((σ₁ + σ₂) * L) ^ 2 - (2 * σ₁ * σ₂ * r) ^ 2) /
        (4 * r * σ₁ * σ₂ ^ 2 * (σ₁ + 2 * σ₂)) := by
    simp only [lambda1_def, betaParam_def, gammaParam_def]
    have hden : σ₁ + 2 * σ₂ ≠ 0 := by positivity
    field_simp [hr.ne', hσ₁.ne', hσ₂.ne', hden]; ring
  have hmul := r_hi_to_mul_lt hσ₁ hσ₂ hr_hi
  have hp : 0 < 2 * σ₁ * σ₂ * r := by positivity
  have hLp : 0 < (σ₁ + σ₂) * L := by positivity
  have hpos : 0 < lambda1 r σ₁ σ₂ L - (gammaParam σ₁ L - gammaParam σ₂ L) / (4 * r) := by
    rw [hrew]; exact div_pos (by nlinarith) (by positivity)
  linarith

/-- For $0 < r < \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$,
$\lambda_2 < \frac{\gamma_1 - \gamma_2}{4 r}$. -/
theorem lambda2_lt_mid {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    lambda2 r σ₁ σ₂ L < (gammaParam σ₁ L - gammaParam σ₂ L) / (4 * r) := by
  have h := mid_lt_lambda1 hr hσ₂ hσ₁ hL (by rwa [add_comm])
  rw [lambda2_eq_neg_lambda1 hσ₁ hσ₂ hr]
  have hneg : -((gammaParam σ₂ L - gammaParam σ₁ L) / (4 * r)) =
      (gammaParam σ₁ L - gammaParam σ₂ L) / (4 * r) := by ring
  linarith

/-- For $0 < r < \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$,
$\lambda_2 < \lambda_1$. -/
theorem lambda2_lt_lambda1 {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL : 0 < L) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    lambda2 r σ₁ σ₂ L < lambda1 r σ₁ σ₂ L :=
  lt_trans (lambda2_lt_mid hr hσ₁ hσ₂ hL hr_hi) (mid_lt_lambda1 hr hσ₁ hσ₂ hL hr_hi)

end Lemma4_7

end Papers.arxiv_2305_13134

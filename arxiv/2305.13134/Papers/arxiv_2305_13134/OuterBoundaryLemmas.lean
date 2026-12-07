module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v2),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13134.Defs
public import Papers.arxiv_2305_13134.Basic
public import Papers.arxiv_2305_13134.OuterLemmas

/-!
# Outer Boundary Inclusion and Half-Space Lemmas

Formalizes Lemmas 4.8 and 4.9 of `arXiv:2305.13134v2` (Kuwaranancharoen and Sundaram,
*The Minimizer of the Sum of Two Strongly Convex Functions*), together with the shared
half-space positivity, emptiness, and boundary-intersection lemmas used in Theorems 4.10 and 5.4.

## Main declarations

* Lemma 4.8 (`lem: boundary`): `tailVec_ne_zero_of_mem_algBoundarySet`,
  `algBoundarySet_subset_frontier_outerApprox`, `algBoundarySet_subset_frontier_innerApprox`.
* Lemma 4.9 (`lem: boundary inclusion`): `lambda1_bounds`, `Icc_lambda1_subset_Ioo`,
  `closedBall1_inter_halfSpacePlus_subset_ball2`,
  `closedBall1_inter_halfSpacePlus_subset_validDomain`,
  `sphere1_inter_halfSpacePlus_subset_validDomain`, `lambda2_bounds`,
  `Icc_lambda2_subset_Ioo`, `closedBall2_inter_halfSpaceMinus_subset_ball1`,
  `closedBall2_inter_halfSpaceMinus_subset_validDomain`,
  `sphere2_inter_halfSpaceMinus_subset_validDomain`.
* Half-space helpers (eqs. (26)–(28)):
  `varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus`,
  `varphiGap_pos_on_closedBall2_inter_compl_halfSpacePlus`,
  `algBoundarySet_inter_compl_halfSpaceMinus_eq_empty`,
  `algBoundarySet_inter_compl_halfSpacePlus_eq_empty`,
  `outerApprox_inter_compl_halfSpaceMinus_eq`,
  `outerApprox_inter_compl_halfSpacePlus_eq`.

## Source correspondence

* `contents/sec-outer.tex`: Lemmas 4.8–4.9 and
  eqs. `\eqref{eqn: B1 inclusion}`–`\eqref{eqn: M cap H}`.
* `contents/supp-outer.tex`: Proofs of Lemmas 4.8–4.9.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_13134

open Set Metric Filter Topology InnerProductGeometry
open scoped InnerProductSpace

section NegSwapSymmetry

private lemma neg_sub_canonicalX1' {n : ℕ} [NeZero n] (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -x - canonicalX1 r = -(x - canonicalX2 r) := by
  rw [canonicalX1_def, canonicalX2_def, neg_smul]; abel

private lemma neg_sub_canonicalX2' {n : ℕ} [NeZero n] (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -x - canonicalX2 r = -(x - canonicalX1 r) := by
  rw [canonicalX1_def, canonicalX2_def, neg_smul]; abel

private lemma validDomain_neg_iff' {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    -x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L ↔
      x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  simp only [mem_validDomain_iff, mem_closedBall, dist_eq_norm,
    neg_sub_canonicalX1', neg_sub_canonicalX2', norm_neg]
  have h1 : -x ≠ canonicalX1 r ↔ x ≠ canonicalX2 r := by
    rw [ne_eq, ← neg_inj, neg_neg, canonicalX1_def, canonicalX2_def, neg_smul, neg_neg]
  have h2 : -x ≠ canonicalX2 r ↔ x ≠ canonicalX1 r := by
    rw [ne_eq, ← neg_inj, neg_neg, canonicalX1_def, canonicalX2_def, neg_smul]
  rw [h1, h2]; tauto

private lemma varphiGap_neg' {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L (-x) =
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
  simp only [varphiGap_def, phiTilde_def, psiAngle_def, alphaAngle_def,
    neg_sub_canonicalX1', neg_sub_canonicalX2', norm_neg, angle_neg_left]; ring

private lemma lambda2_eq_neg_lambda1' {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hr : 0 < r) : lambda2 r σ₁ σ₂ L = -lambda1 r σ₂ σ₁ L := by
  simp only [lambda1_def, lambda2_def, betaParam_def, gammaParam_def]
  have h1 : σ₁ + 2 * σ₂ ≠ 0 := by positivity
  have h2 : 2 * σ₁ + σ₂ ≠ 0 := by positivity
  field_simp [hσ₁.ne', hσ₂.ne', hr.ne', h1, h2]; ring

end NegSwapSymmetry

section Lemma4_8

private lemma phiTilde_lt_of_norm_lt {n : ℕ} {xStar x y : EuclideanSpace ℝ (Fin n)}
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (hy : ‖y - xStar‖ ≤ L / σ) (hlt : ‖x - xStar‖ < ‖y - xStar‖) :
    phiTilde xStar σ L y < phiTilde xStar σ L x := by
  rw [phiTilde_def, phiTilde_def]
  have h1 : σ / L * (L / σ) = 1 := by field_simp [hσ.ne', hL.ne']
  exact Real.strictAntiOn_arccos
    ⟨by linarith [mul_nonneg (div_nonneg hσ.le hL.le) (norm_nonneg (x - xStar))],
      h1 ▸ mul_le_mul_of_nonneg_left (le_trans hlt.le hy) (by positivity)⟩
    ⟨by linarith [mul_nonneg (div_nonneg hσ.le hL.le) (norm_nonneg (y - xStar))],
      h1 ▸ mul_le_mul_of_nonneg_left hy (by positivity)⟩
    (mul_lt_mul_of_pos_left hlt (div_pos hσ hL))

private lemma psiAngle_eq_zero_of_tailVec_zero {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (hx1 : x ≠ canonicalX1 r) (hx2 : x ≠ canonicalX2 r)
    (ht : tailVec x = 0) (hlo : -r < x 0) (hhi : x 0 < r) :
    psiAngle (canonicalX1 r) (canonicalX2 r) x = 0 := by
  have htn : ‖tailVec x‖ = 0 := by rw [ht, norm_zero]
  have hd1 : ‖x - canonicalX1 r‖ = x 0 + r := by
    nlinarith [norm_sub_canonicalX1_sq r x, norm_nonneg (x - canonicalX1 r)]
  have hd2 : ‖x - canonicalX2 r‖ = r - x 0 := by
    nlinarith [norm_sub_canonicalX2_sq r x, norm_nonneg (x - canonicalX2 r)]
  have hcos : Real.cos (psiAngle (canonicalX1 r) (canonicalX2 r) x) = Real.cos 0 := by
    rw [cos_psiAngle_canonical hr hx1 hx2, norm_sq_eq_first_sq_add_tailVec_sq, htn, hd1, hd2,
      Real.cos_zero]
    have h1 : x 0 + r ≠ 0 := by linarith
    have h2 : r - x 0 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  exact Real.injOn_cos (psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1 hx2)
    ⟨le_rfl, Real.pi_pos.le⟩ hcos

/-- Part of Lemma 4.8 (`lem: boundary`): for $0 < r < \frac{L}{2}(\frac{1}{\sigma_1} +
\frac{1}{\sigma_2})$, every point $x \in \mathcal{T}$ satisfies $\tilde{\mathbf{x}} \neq 0$. -/
theorem tailVec_ne_zero_of_mem_algBoundarySet {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ algBoundarySet r σ₁ σ₂ L) :
    tailVec x ≠ 0 := by
  intro ht
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL] at hx
  rcases hx with ⟨hxV, hgap⟩
  rcases mem_validDomain_iff.mp hxV with ⟨⟨hb1, hb2⟩, hx1_ne, hx2_ne⟩
  have hd1_pos : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1_ne)
  have hd2_pos : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2_ne)
  have hsq1 : ‖x - canonicalX1 r‖ ^ 2 = (x 0 + r) ^ 2 := by
    rw [norm_sub_canonicalX1_sq, ht, norm_zero]; ring
  have hsq2 : ‖x - canonicalX2 r‖ ^ 2 = (x 0 - r) ^ 2 := by
    rw [norm_sub_canonicalX2_sq, ht, norm_zero]; ring
  rw [varphiGap_def, sub_eq_zero] at hgap
  have hx0_ne1 : x 0 + r ≠ 0 := fun h ↦ hd1_pos.ne' (sq_eq_zero_iff.mp (by rw [hsq1, h]; ring))
  have hx0_ne2 : x 0 - r ≠ 0 := fun h ↦ hd2_pos.ne' (sq_eq_zero_iff.mp (by rw [hsq2, h]; ring))
  by_cases hmid : -r < x 0 ∧ x 0 < r
  · have hpsi := psiAngle_eq_zero_of_tailVec_zero hr hx1_ne hx2_ne ht hmid.1 hmid.2
    have hnn1 := (phiTilde_mem_Icc hσ₁ hL hb1).1; have hnn2 := (phiTilde_mem_Icc hσ₂ hL hb2).1
    have hc1 : σ₁ / L * (x 0 + r) = 1 := by
      rw [← show ‖x - canonicalX1 r‖ = x 0 + r by nlinarith [hmid.1], ← cos_phiTilde hσ₁ hL hb1,
        show phiTilde (canonicalX1 r) σ₁ L x = 0 by linarith, Real.cos_zero]
    have hc2 : σ₂ / L * (r - x 0) = 1 := by
      rw [← show ‖x - canonicalX2 r‖ = r - x 0 by nlinarith [hmid.2], ← cos_phiTilde hσ₂ hL hb2,
        show phiTilde (canonicalX2 r) σ₂ L x = 0 by linarith, Real.cos_zero]
    have h1 : x 0 + r = L / σ₁ := by field_simp [hσ₁.ne', hL.ne'] at hc1 ⊢; linarith
    have h2 : r - x 0 = L / σ₂ := by field_simp [hσ₂.ne', hL.ne'] at hc2 ⊢; linarith
    have hsum : (L / 2) * (1 / σ₁ + 1 / σ₂) = (L / σ₁ + L / σ₂) / 2 := by ring
    linarith
  · have hprod_pos : 0 < (x 0 + r) * (x 0 - r) := by
      rcases lt_or_gt_of_ne hx0_ne1 with hlt | hgt
      · exact mul_pos_of_neg_of_neg hlt (by linarith)
      · exact mul_pos hgt
          (lt_of_le_of_ne (by linarith [not_lt.mp fun h ↦ hmid ⟨by linarith, h⟩]) hx0_ne2.symm)
    have hprod_eq : ‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖ = (x 0 + r) * (x 0 - r) := by
      have : (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) ^ 2 = ((x 0 + r) * (x 0 - r)) ^ 2 := by
        rw [mul_pow, hsq1, hsq2]; ring
      nlinarith [mul_pos hd1_pos hd2_pos]
    have hcos : Real.cos (psiAngle (canonicalX1 r) (canonicalX2 r) x) = Real.cos Real.pi := by
      rw [cos_psiAngle_canonical hr hx1_ne hx2_ne, norm_sq_eq_first_sq_add_tailVec_sq, ht,
        norm_zero, hprod_eq, Real.cos_pi]; field_simp [hx0_ne1, hx0_ne2]; ring
    have hpsi := Real.injOn_cos (psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1_ne hx2_ne)
      ⟨Real.pi_pos.le, le_rfl⟩ hcos
    rw [phiTilde_def, phiTilde_def] at hgap
    linarith [Real.arccos_lt_pi_div_two.mpr (mul_pos (div_pos hσ₁ hL) hd1_pos),
      Real.arccos_lt_pi_div_two.mpr (mul_pos (div_pos hσ₂ hL) hd2_pos)]

private lemma alphaAngles_strict_order {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (ht : tailVec x ≠ 0) :
    0 < alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x ∧
      alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x <
        alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x ∧
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x < Real.pi := by
  have hx1 : x ≠ canonicalX1 r := fun h ↦ ht (by rw [h, tailVec_canonicalX1])
  have hx2 : x ≠ canonicalX2 r := fun h ↦ ht (by rw [h, tailVec_canonicalX2])
  have hd1 : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
  have ht_pos : 0 < ‖tailVec x‖ := norm_pos_iff.mpr ht
  have hs1 : 0 < Real.sin (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) :=
    (sin_alphaAngle_canonicalX1 hr hx1).symm ▸ div_pos ht_pos hd1
  have hs2 : 0 < Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) :=
    (sin_alphaAngle_canonicalX2 hr hx2).symm ▸ div_pos ht_pos hd2
  have hsin_sub : Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x -
        alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) =
      2 * r * ‖tailVec x‖ / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) := by
    rw [Real.sin_sub, sin_alphaAngle_canonicalX2 hr hx2, cos_alphaAngle_canonicalX1 hr,
      cos_alphaAngle_canonicalX2 hr, sin_alphaAngle_canonicalX1 hr hx1]
    field_simp [hd1.ne', hd2.ne']; ring
  refine ⟨lt_of_le_of_ne (angle_nonneg _ _) (fun h ↦ by rw [← h, Real.sin_zero] at hs1; linarith),
    lt_of_le_of_ne (alphaAngle_le_alphaAngle_canonical hr hx1 hx2) (fun h ↦
      (div_pos (mul_pos (mul_pos two_pos hr) ht_pos) (mul_pos hd1 hd2)).ne'
        (by rw [← hsin_sub, h, sub_self, Real.sin_zero])),
    lt_of_le_of_ne (angle_le_pi _ _) (fun h ↦ by rw [h, Real.sin_pi] at hs2; linarith)⟩

private lemma lt_of_sin_sub_pos {a b : ℝ} (ha0 : 0 < a) (hb1 : b < Real.pi)
    (hs : 0 < Real.sin (a - b)) : b < a := by
  by_contra hle; push Not at hle
  have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : b - a ≤ Real.pi)
  have hneg : Real.sin (a - b) = -Real.sin (b - a) := by rw [← Real.sin_neg, neg_sub]
  linarith

private noncomputable def rayPt {n : ℕ} [NeZero n] (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let θ := (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x +
    alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) / 2
  x + ε • (Real.cos θ • unitVecE1 n + Real.sin θ • ((‖tailVec x‖⁻¹) • tailVec x))

private lemma rayPt_props {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (ht : tailVec x ≠ 0) (ε : ℝ)
    (hε_tail : 0 < ‖tailVec x‖ +
      ε * Real.sin ((alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x +
        alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) / 2)) :
    let d := (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x -
      alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) / 2
    ‖rayPt r x ε - x‖ = |ε| ∧ rayPt r x ε ≠ canonicalX1 r ∧ rayPt r x ε ≠ canonicalX2 r ∧
    ‖rayPt r x ε - canonicalX1 r‖ ^ 2 - ‖x - canonicalX1 r‖ ^ 2 =
      ε * (ε + 2 * ‖x - canonicalX1 r‖ * Real.cos d) ∧
    ‖rayPt r x ε - canonicalX2 r‖ ^ 2 - ‖x - canonicalX2 r‖ ^ 2 =
      ε * (ε + 2 * ‖x - canonicalX2 r‖ * Real.cos d) ∧
    (ε < 0 → psiAngle (canonicalX1 r) (canonicalX2 r) (rayPt r x ε) <
        psiAngle (canonicalX1 r) (canonicalX2 r) x) ∧
    (0 < ε → psiAngle (canonicalX1 r) (canonicalX2 r) x <
        psiAngle (canonicalX1 r) (canonicalX2 r) (rayPt r x ε)) := by
  have hx1 : x ≠ canonicalX1 r := fun h ↦ ht (by rw [h, tailVec_canonicalX1])
  have hx2 : x ≠ canonicalX2 r := fun h ↦ ht (by rw [h, tailVec_canonicalX2])
  have ht_pos : 0 < ‖tailVec x‖ := norm_pos_iff.mpr ht
  have hd1 : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
  generalize hα₁ : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x = α₁
  generalize hα₂ : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x = α₂
  rw [hα₁, hα₂] at hε_tail
  let θ := (α₁ + α₂) / 2
  let e₂ : EuclideanSpace ℝ (Fin n) := (‖tailVec x‖⁻¹) • tailVec x
  have hray : rayPt r x ε = x + ε • (Real.cos θ • unitVecE1 n + Real.sin θ • e₂) := by
    simp only [rayPt, hα₁, hα₂, θ, e₂]
  have he2_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
  have he2_0 : e₂ 0 = 0 := by simp [e₂]
  have hv_norm : ‖Real.cos θ • unitVecE1 n + Real.sin θ • e₂‖ = 1 := by
    have hsq : ‖Real.cos θ • unitVecE1 n + Real.sin θ • e₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_unitVecE1, he2_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, inner_unitVecE1_left, he2_0]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg (Real.cos θ • unitVecE1 n + Real.sin θ • e₂)]
  have hx'0 : (rayPt r x ε) 0 = x 0 + ε * Real.cos θ := by simp [hray, he2_0]
  have htail_norm : ‖tailVec (rayPt r x ε)‖ = ‖tailVec x‖ + ε * Real.sin θ := by
    have hteq : tailVec (rayPt r x ε) = (‖tailVec x‖ + ε * Real.sin θ) • e₂ := by
      ext i; by_cases hi : i = 0
      · subst hi; simp [he2_0]
      · simp only [tailVec_apply, hi, ↓reduceIte, hray, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, unitVecE1_apply, mul_zero, zero_add]
        have hmul : ‖tailVec x‖ * e₂ i = x i := by
          simp only [e₂, PiLp.smul_apply, smul_eq_mul, tailVec_apply, hi, ↓reduceIte]
          field_simp [ht_pos.ne']
        linarith
    rw [hteq, norm_smul, he2_norm, mul_one, Real.norm_of_nonneg hε_tail.le]
  have htail'_ne : tailVec (rayPt r x ε) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at htail_norm; linarith
  have hx'1 : rayPt r x ε ≠ canonicalX1 r := fun h ↦ htail'_ne (by rw [h, tailVec_canonicalX1])
  have hx'2 : rayPt r x ε ≠ canonicalX2 r := fun h ↦ htail'_ne (by rw [h, tailVec_canonicalX2])
  have hd1' : 0 < ‖rayPt r x ε - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'1)
  have hd2' : 0 < ‖rayPt r x ε - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'2)
  have hc1 : x 0 + r = ‖x - canonicalX1 r‖ * Real.cos α₁ := by
    rw [← hα₁, cos_alphaAngle_canonicalX1 hr]; field_simp [hd1.ne']
  have hs1 : ‖tailVec x‖ = ‖x - canonicalX1 r‖ * Real.sin α₁ := by
    rw [← hα₁, sin_alphaAngle_canonicalX1 hr hx1]; field_simp [hd1.ne']
  have hc2 : x 0 - r = ‖x - canonicalX2 r‖ * Real.cos α₂ := by
    rw [← hα₂, cos_alphaAngle_canonicalX2 hr]; field_simp [hd2.ne']
  have hs2 : ‖tailVec x‖ = ‖x - canonicalX2 r‖ * Real.sin α₂ := by
    rw [← hα₂, sin_alphaAngle_canonicalX2 hr hx2]; field_simp [hd2.ne']
  have hth1 : (α₂ - α₁) / 2 = θ - α₁ := by simp only [θ]; ring
  have hth2 : (α₂ - α₁) / 2 = α₂ - θ := by simp only [θ]; ring
  have hsin1 : Real.sin (α₁ - alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r)
      (rayPt r x ε)) = -(ε * Real.sin ((α₂ - α₁) / 2)) / ‖rayPt r x ε - canonicalX1 r‖ := by
    rw [Real.sin_sub, ← hα₁, sin_alphaAngle_canonicalX1 hr hx1, cos_alphaAngle_canonicalX1 hr,
      cos_alphaAngle_canonicalX1 hr, sin_alphaAngle_canonicalX1 hr hx'1, hx'0, htail_norm,
      hα₁, hth1, Real.sin_sub]
    field_simp [hd1.ne', hd1'.ne']; linear_combination ε * Real.cos θ * hs1 - ε * Real.sin θ * hc1
  have hsin2 : Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r)
      (rayPt r x ε) - α₂) = -(ε * Real.sin ((α₂ - α₁) / 2)) / ‖rayPt r x ε - canonicalX2 r‖ := by
    rw [Real.sin_sub, ← hα₂, sin_alphaAngle_canonicalX2 hr hx'2, cos_alphaAngle_canonicalX2 hr,
      cos_alphaAngle_canonicalX2 hr, sin_alphaAngle_canonicalX2 hr hx2, hx'0, htail_norm,
      hα₂, hth2, Real.sin_sub]
    field_simp [hd2.ne', hd2'.ne']; linear_combination ε * Real.sin θ * hc2 - ε * Real.cos θ * hs2
  have hord := alphaAngles_strict_order hr ht; rw [hα₁, hα₂] at hord
  have hord' := alphaAngles_strict_order hr htail'_ne
  have hsin_pos : 0 < Real.sin ((α₂ - α₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hord.2.1]) (by linarith [hord.1, hord.2.2])
  refine ⟨by rw [hray, add_sub_cancel_left, norm_smul, hv_norm, mul_one, Real.norm_eq_abs],
    hx'1, hx'2, ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_canonicalX1_sq, norm_sub_canonicalX1_sq, hx'0, htail_norm, hth1, Real.cos_sub]
    linear_combination ε ^ 2 * Real.cos_sq_add_sin_sq θ +
      2 * ε * Real.cos θ * hc1 + 2 * ε * Real.sin θ * hs1
  · rw [norm_sub_canonicalX2_sq, norm_sub_canonicalX2_sq, hx'0, htail_norm, hth2, Real.cos_sub]
    linear_combination ε ^ 2 * Real.cos_sq_add_sin_sq θ +
      2 * ε * Real.cos θ * hc2 + 2 * ε * Real.sin θ * hs2
  · intro hε
    have hp : 0 < -(ε * Real.sin ((α₂ - α₁) / 2)) := neg_pos.mpr (mul_neg_of_neg_of_pos hε hsin_pos)
    rw [psiAngle_def, psiAngle_def, hα₁, hα₂]
    linarith [lt_of_sin_sub_pos hord.1 (lt_trans hord'.2.1 hord'.2.2) (hsin1 ▸ div_pos hp hd1'),
      lt_of_sin_sub_pos (lt_trans hord'.1 hord'.2.1) hord.2.2 (hsin2 ▸ div_pos hp hd2')]
  · intro hε
    have hp : 0 < ε * Real.sin ((α₂ - α₁) / 2) := mul_pos hε hsin_pos
    rw [psiAngle_def, psiAngle_def, hα₁, hα₂]
    linarith [lt_of_sin_sub_pos hord'.1 (lt_trans hord.2.1 hord.2.2) (by
        rw [← neg_sub, Real.sin_neg, hsin1, neg_div, neg_neg]; exact div_pos hp hd1'),
      lt_of_sin_sub_pos (lt_trans hord.1 hord.2.1) hord'.2.2 (by
        rw [← neg_sub, Real.sin_neg, hsin2, neg_div, neg_neg]; exact div_pos hp hd2')]

private lemma norm_lt_of_sq_sub_neg {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (h : ‖u‖ ^ 2 - ‖v‖ ^ 2 < 0) : ‖u‖ < ‖v‖ := by
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma norm_lt_of_sq_sub_pos {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (h : 0 < ‖v‖ ^ 2 - ‖u‖ ^ 2) : ‖u‖ < ‖v‖ := by
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma algBoundarySet_mem_frontier_both {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ algBoundarySet r σ₁ σ₂ L) :
    x ∈ frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∧
      x ∈ frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  have ht := tailVec_ne_zero_of_mem_algBoundarySet hr hσ₁ hσ₂ hL hr_hi hx
  rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL] at hx
  rcases hx with ⟨hxV, hgap⟩
  rcases mem_validDomain_iff.mp hxV with ⟨⟨hb1, hb2⟩, hx1, hx2⟩
  rw [mem_closedBall, dist_eq_norm] at hb1 hb2; rw [varphiGap_def, sub_eq_zero] at hgap
  have hd1 : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
  have ht_pos : 0 < ‖tailVec x‖ := norm_pos_iff.mpr ht
  obtain ⟨hα1, hα12, hα2⟩ := alphaAngles_strict_order hr ht
  set c := Real.cos ((alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x -
    alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) / 2)
  set s := Real.sin ((alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x +
    alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) / 2)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcl : x ∈ closure (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
    rw [Metric.mem_closure_iff]; intro δ hδ
    let t := min (δ / 2) (min (‖tailVec x‖ / 2)
      (min (‖x - canonicalX1 r‖ * c) (‖x - canonicalX2 r‖ * c)))
    have ht_t : 0 < t := lt_min (half_pos hδ) (lt_min (half_pos ht_pos)
      (lt_min (mul_pos hd1 hc_pos) (mul_pos hd2 hc_pos)))
    have ht_tail : t < ‖tailVec x‖ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self ht_pos)
    have ht_d1 : t < 2 * ‖x - canonicalX1 r‖ * c := by
      linarith [(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)) :
        t ≤ ‖x - canonicalX1 r‖ * c), mul_pos hd1 hc_pos]
    have ht_d2 : t < 2 * ‖x - canonicalX2 r‖ * c := by
      linarith [(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)) :
        t ≤ ‖x - canonicalX2 r‖ * c), mul_pos hd2 hc_pos]
    have hε_tail : 0 < ‖tailVec x‖ + (-t) * s := by nlinarith [Real.sin_le_one ((alphaAngle
      (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x +
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) / 2)]
    obtain ⟨hdist, hx'1, hx'2, hdiff1, hdiff2, hpsi_lt, _⟩ := rayPt_props hr ht (-t) hε_tail
    have hd1_lt := norm_lt_of_sq_sub_neg
      (hdiff1 ▸ mul_neg_of_neg_of_pos (by linarith) (by linarith))
    have hd2_lt := norm_lt_of_sq_sub_neg
      (hdiff2 ▸ mul_neg_of_neg_of_pos (by linarith) (by linarith))
    refine ⟨rayPt r x (-t), mem_strictAngleSet_iff.mpr ⟨mem_validDomain_iff.mpr
      ⟨⟨by rw [mem_closedBall, dist_eq_norm]; exact le_trans hd1_lt.le hb1,
        by rw [mem_closedBall, dist_eq_norm]; exact le_trans hd2_lt.le hb2⟩, hx'1, hx'2⟩,
      by linarith [phiTilde_lt_of_norm_lt hσ₁ hL hb1 hd1_lt,
        phiTilde_lt_of_norm_lt hσ₂ hL hb2 hd2_lt, hpsi_lt (by linarith)]⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, hdist, abs_neg, abs_of_pos ht_t]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hni : x ∉ interior (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]; rintro ⟨δ, hδ, hsub⟩
    have hε0 : 0 < δ / 2 := half_pos hδ
    obtain ⟨hdist, _, _, hdiff1, hdiff2, _, hpsi_gt⟩ := rayPt_props hr ht (δ / 2) (by positivity)
    rcases hsub (by rw [mem_ball, dist_eq_norm, hdist, abs_of_pos hε0]; exact half_lt_self hδ)
      with ⟨hx'V, hle'⟩
    rcases mem_validDomain_iff.mp hx'V with ⟨⟨hb1', hb2'⟩, -, -⟩
    rw [mem_closedBall, dist_eq_norm] at hb1' hb2'
    have hd1_gt := norm_lt_of_sq_sub_pos (hdiff1 ▸ mul_pos hε0 (by linarith [mul_pos hd1 hc_pos]))
    have hd2_gt := norm_lt_of_sq_sub_pos (hdiff2 ▸ mul_pos hε0 (by linarith [mul_pos hd2 hc_pos]))
    linarith [phiTilde_lt_of_norm_lt hσ₁ hL hb1' hd1_gt,
      phiTilde_lt_of_norm_lt hσ₂ hL hb2' hd2_gt, hpsi_gt hε0]
  have hinner_eq : innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
      strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
    ext y; simp only [mem_innerApprox_iff, mem_tangentSet_iff, or_iff_left_iff_imp]
    rintro ⟨hd, -, -⟩; rw [norm_canonicalX2_sub_canonicalX1 hr] at hd; linarith
  have hs_out : strictAngleSet (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ⊆
      outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := fun _ hy ↦ ⟨hy.1, hy.2.le⟩
  exact ⟨⟨closure_mono hs_out hcl, hni⟩,
    ⟨hinner_eq.symm ▸ hcl, fun h ↦ hni (interior_mono (hinner_eq ▸ hs_out) h)⟩⟩

/-- Lemma 4.8 (`lem: boundary`, for $\mathcal{M}^\uparrow$):
$\mathcal{T} \subseteq \partial \mathcal{M}^\uparrow$. -/
theorem algBoundarySet_subset_frontier_outerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ⊆
      frontier (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :=
  fun _ hx ↦ (algBoundarySet_mem_frontier_both hr hσ₁ hσ₂ hL hr_hi hx).1

/-- Lemma 4.8 (`lem: boundary`, for $\mathcal{M}_\downarrow$):
$\mathcal{T} \subseteq \partial \mathcal{M}_\downarrow$. -/
theorem algBoundarySet_subset_frontier_innerApprox {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ⊆
      frontier (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :=
  fun _ hx ↦ (algBoundarySet_mem_frontier_both hr hσ₁ hσ₂ hL hr_hi hx).2

end Lemma4_8

section Lemma4_9

/-- Order bounds for $\lambda_1$: $-r < \lambda_1 < \frac{L}{\sigma_1} - r < r$. -/
theorem lambda1_bounds {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    -r < lambda1 r σ₁ σ₂ L ∧ lambda1 r σ₁ σ₂ L < L / σ₁ - r ∧ L / σ₁ - r < r := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hpos : 0 < lambda1 r σ₁ σ₂ L + r := by
    have hrew : lambda1 r σ₁ σ₂ L + r =
        ((1 + betaParam σ₁ σ₂) * gammaParam σ₁ L + 4 * betaParam σ₁ σ₂ * r ^ 2) /
          (2 * r * (1 + 2 * betaParam σ₁ σ₂)) := by
      simp only [lambda1_def, betaParam_def, gammaParam_def]
      have hden : σ₁ + 2 * σ₂ ≠ 0 := by positivity
      field_simp [hr.ne', hσ₁.ne', hσ₂.ne', hden]; ring
    rw [hrew, betaParam_def, gammaParam_def]; positivity
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * σ₁)).mp hr_lo
  have h2 : L / σ₁ < 2 * r := (div_lt_iff₀ hσ₁).mpr (by linarith)
  exact ⟨by linarith, (lambda1_lt_iff hr hσ₁ hσ₂ hL).mpr ⟨hr_lo, hr_hi⟩, by linarith⟩

/-- Lemma 4.9 (`lem: boundary inclusion`, part (i)):
$[\lambda_1, -r + \frac{L}{\sigma_1}] \subseteq (-r, r)$. -/
theorem Icc_lambda1_subset_Ioo {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Set.Icc (lambda1 r σ₁ σ₂ L) (-r + L / σ₁) ⊆ Set.Ioo (-r) r := by
  obtain ⟨hlo, _, hhi⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  exact fun _ ⟨ht1, ht2⟩ ↦ ⟨lt_of_lt_of_le hlo ht1, by linarith⟩

/-- Strict inclusion $\overline{\mathcal{B}}_1 \cap \mathcal{H}_1^+ \subseteq \mathcal{B}_2$. -/
theorem closedBall1_inter_halfSpacePlus_subset_ball2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX1 (n := n) r) (L / σ₁) ∩ halfSpacePlus (lambda1 r σ₁ σ₂ L) ⊆
      Metric.ball (canonicalX2 r) (L / σ₂) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  intro x ⟨hxB1, hxH⟩
  have h4r := (div_lt_iff₀ (by positivity : 0 < 4 * r)).mp
    (lt_of_lt_of_le (mid_lt_lambda1 hr hσ₁ hσ₂ hL hr_hi) (mem_halfSpacePlus_iff.mp hxH))
  have hsq1 : (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 ≤ gammaParam σ₁ L := by
    rw [← norm_sub_canonicalX1_sq, gammaParam_def, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hxB1) 2
  have hsq2 : ‖x - canonicalX2 r‖ ^ 2 < (L / σ₂) ^ 2 := by
    have hident : ‖x - canonicalX2 r‖ ^ 2 = (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 - 4 * r * x 0 := by
      rw [norm_sub_canonicalX2_sq]; ring
    rw [hident, div_pow, ← gammaParam_def]; linarith
  rw [mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (x - canonicalX2 r), div_pos hL hσ₂]

/-- Strengthened Lemma 4.9 (`lem: boundary inclusion`, part (i)):
$\overline{\mathcal{B}}_1 \cap \mathcal{H}_1^+ \subseteq \mathrm{dom}(\varphi)$. -/
theorem closedBall1_inter_halfSpacePlus_subset_validDomain {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX1 (n := n) r) (L / σ₁) ∩ halfSpacePlus (lambda1 r σ₁ σ₂ L) ⊆
      validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  obtain ⟨hlo, _, hhi⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  intro x ⟨hxB1, hxH⟩
  have hxB2 := ball_subset_closedBall
    (closedBall1_inter_halfSpacePlus_subset_ball2 hσ₁ hσ₂ hL hr_lo hr_hi ⟨hxB1, hxH⟩)
  rw [mem_halfSpacePlus_iff] at hxH
  have hx0_le : x 0 ≤ L / σ₁ - r := by
    have h1 : ‖x - canonicalX1 r‖ ^ 2 ≤ (L / σ₁) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hxB1) 2
    rw [norm_sub_canonicalX1_sq] at h1; nlinarith [sq_nonneg ‖tailVec x‖, div_pos hL hσ₁]
  refine mem_validDomain_iff.mpr ⟨⟨hxB1, hxB2⟩, ?_, ?_⟩
  · intro h; have : x 0 = -r := by simp [h]
    linarith
  · intro h; have : x 0 = r := by simp [h]
    linarith

/-- Lemma 4.9 (`lem: boundary inclusion`, part (i)):
$\partial \mathcal{B}_1 \cap \mathcal{H}_1^+ \subseteq \mathrm{dom}(\varphi)$. -/
theorem sphere1_inter_halfSpacePlus_subset_validDomain {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩ halfSpacePlus (lambda1 r σ₁ σ₂ L) ⊆
      validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
  fun _ ⟨hxS, hxH⟩ ↦ closedBall1_inter_halfSpacePlus_subset_validDomain hσ₁ hσ₂ hL hr_lo hr_hi
    ⟨sphere_subset_closedBall hxS, hxH⟩

private lemma neg_mem_closedBall1_halfSpacePlus {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (canonicalX2 r) (L / σ₂) ∩ halfSpaceMinus (lambda2 r σ₁ σ₂ L)) :
    -x ∈ Metric.closedBall (canonicalX1 r) (L / σ₂) ∩ halfSpacePlus (lambda1 r σ₂ σ₁ L) := by
  refine ⟨by rw [mem_closedBall, dist_eq_norm, neg_sub_canonicalX1', norm_neg]; exact hx.1, ?_⟩
  have hH := mem_halfSpaceMinus_iff.mp hx.2; rw [lambda2_eq_neg_lambda1' hσ₁ hσ₂ hr] at hH
  change lambda1 r σ₂ σ₁ L ≤ -(x 0); linarith

/-- Order bounds for $\lambda_2$: $-r < r - \frac{L}{\sigma_2} < \lambda_2 < r$. -/
theorem lambda2_bounds {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    -r < r - L / σ₂ ∧ r - L / σ₂ < lambda2 r σ₁ σ₂ L ∧ lambda2 r σ₁ σ₂ L < r := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  obtain ⟨hlo, hmid, hhi⟩ := lambda1_bounds hσ₂ hσ₁ hL hr_lo (by rwa [add_comm])
  rw [lambda2_eq_neg_lambda1' hσ₁ hσ₂ hr]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Lemma 4.9 (`lem: boundary inclusion`, part (ii)):
$[r - \frac{L}{\sigma_2}, \lambda_2] \subseteq (-r, r)$. -/
theorem Icc_lambda2_subset_Ioo {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Set.Icc (r - L / σ₂) (lambda2 r σ₁ σ₂ L) ⊆ Set.Ioo (-r) r := by
  obtain ⟨hlo, _, hhi⟩ := lambda2_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  exact fun _ ⟨ht1, ht2⟩ ↦ ⟨lt_of_lt_of_le hlo ht1, lt_of_le_of_lt ht2 hhi⟩

/-- Strict inclusion $\overline{\mathcal{B}}_2 \cap \mathcal{H}_2^- \subseteq \mathcal{B}_1$. -/
theorem closedBall2_inter_halfSpaceMinus_subset_ball1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX2 (n := n) r) (L / σ₂) ∩ halfSpaceMinus (lambda2 r σ₁ σ₂ L) ⊆
      Metric.ball (canonicalX1 r) (L / σ₁) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  intro x hx
  have hball := closedBall1_inter_halfSpacePlus_subset_ball2 hσ₂ hσ₁ hL hr_lo
    (by rwa [add_comm]) (neg_mem_closedBall1_halfSpacePlus hr hσ₁ hσ₂ hx)
  rw [mem_ball, dist_eq_norm, neg_sub_canonicalX2', norm_neg] at hball; exact hball

/-- Strengthened Lemma 4.9 (`lem: boundary inclusion`, part (ii)):
$\overline{\mathcal{B}}_2 \cap \mathcal{H}_2^- \subseteq \mathrm{dom}(\varphi)$. -/
theorem closedBall2_inter_halfSpaceMinus_subset_validDomain {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX2 (n := n) r) (L / σ₂) ∩ halfSpaceMinus (lambda2 r σ₁ σ₂ L) ⊆
      validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  exact fun _ hx ↦ validDomain_neg_iff'.mp
    (closedBall1_inter_halfSpacePlus_subset_validDomain hσ₂ hσ₁ hL hr_lo
      (by rwa [add_comm]) (neg_mem_closedBall1_halfSpacePlus hr hσ₁ hσ₂ hx))

/-- Lemma 4.9 (`lem: boundary inclusion`, part (ii)):
$\partial \mathcal{B}_2 \cap \mathcal{H}_2^- \subseteq \mathrm{dom}(\varphi)$. -/
theorem sphere2_inter_halfSpaceMinus_subset_validDomain {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.sphere (canonicalX2 (n := n) r) (L / σ₂) ∩ halfSpaceMinus (lambda2 r σ₁ σ₂ L) ⊆
      validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
  fun _ ⟨hxS, hxH⟩ ↦ closedBall2_inter_halfSpaceMinus_subset_validDomain hσ₁ hσ₂ hL hr_lo hr_hi
    ⟨sphere_subset_closedBall hxS, hxH⟩

end Lemma4_9

section HalfSpaceHelpers

/-- Strict angle-gap positivity on $\overline{\mathcal{B}}_1 \cap (\mathcal{H}_1^-)^c$:
$\overline{\mathcal{B}}_1 \cap (\mathcal{H}_1^-)^c \subseteq \widetilde{\mathcal{T}}$. -/
theorem varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ ⊆
      strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  obtain ⟨hlo, _, hhi⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  intro x ⟨hxB1, hxHc⟩
  have hx0_gt : lambda1 r σ₁ σ₂ L < x 0 := by
    simpa [mem_compl_iff, mem_halfSpaceMinus_iff] using hxHc
  have hxV := closedBall1_inter_halfSpacePlus_subset_validDomain hσ₁ hσ₂ hL hr_lo hr_hi
    ⟨hxB1, hx0_gt.le⟩
  have hxB2 := closedBall1_inter_halfSpacePlus_subset_ball2 hσ₁ hσ₂ hL hr_lo hr_hi
    ⟨hxB1, hx0_gt.le⟩
  refine mem_strictAngleSet_iff.mpr ⟨hxV, ?_⟩
  rw [← sub_pos, ← varphiGap_def]
  by_cases hxS : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁)
  · exact (varphiGap_pos_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxV hxS).mpr hx0_gt
  · have hnorm_lt : ‖x - canonicalX1 r‖ < L / σ₁ :=
      lt_of_le_of_ne (by simpa [mem_closedBall, dist_eq_norm] using hxB1)
        (by simpa [mem_sphere, dist_eq_norm] using hxS)
    have htsq_lt : ‖tailVec x‖ ^ 2 < (L / σ₁) ^ 2 - (x 0 + r) ^ 2 := by
      have hsq : ‖x - canonicalX1 r‖ ^ 2 < (L / σ₁) ^ 2 := by
        nlinarith [norm_nonneg (x - canonicalX1 r), div_pos hL hσ₁]
      rw [norm_sub_canonicalX1_sq] at hsq; linarith
    have hx0_hi : x 0 < r := by nlinarith [sq_nonneg ‖tailVec x‖, div_pos hL hσ₁]
    by_cases hn : n = 1
    · subst hn
      have ht : tailVec x = 0 := by ext i; rw [Subsingleton.elim i 0]; simp
      have hpsi := psiAngle_eq_zero_of_tailVec_zero hr
        (mem_validDomain_iff.mp hxV).2.1 (mem_validDomain_iff.mp hxV).2.2
        ht (lt_trans hlo hx0_gt) hx0_hi
      have hphi2_pos : 0 < phiTilde (canonicalX2 r) σ₂ L x := by
        rw [phiTilde_def]
        have hd2 : ‖x - canonicalX2 r‖ < L / σ₂ := by simpa [mem_ball, dist_eq_norm] using hxB2
        have h1 : σ₂ / L * (L / σ₂) = 1 := by field_simp [hσ₂.ne', hL.ne']
        exact Real.arccos_pos.mpr (h1 ▸ mul_lt_mul_of_pos_left hd2 (div_pos hσ₂ hL))
      rw [varphiGap_def, hpsi]; linarith [(phiTilde_mem_Icc hσ₁ hL hxB1).1]
    · have hn1 : 1 < n := by have := NeZero.ne n; omega
      have h10 : (⟨1, hn1⟩ : Fin n) ≠ 0 := by intro h; simp [Fin.ext_iff] at h
      let e₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, hn1⟩ 1
      let t : ℝ := Real.sqrt ((L / σ₁) ^ 2 - (x 0 + r) ^ 2)
      let y : EuclideanSpace ℝ (Fin n) := (x 0) • unitVecE1 n + t • e₂
      have hrad_nn : 0 ≤ (L / σ₁) ^ 2 - (x 0 + r) ^ 2 := le_trans (sq_nonneg _) htsq_lt.le
      have hy0 : y 0 = x 0 := by simp [y, e₂, h10.symm]
      have htail_y_norm : ‖tailVec y‖ = t := by
        have hty : tailVec y = t • e₂ := by
          ext i; by_cases hi : i = 0
          · subst hi; simp [e₂, h10.symm]
          · simp [y, hi]
        rw [hty, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; simp [e₂, t]
      have hyS : y ∈ Metric.sphere (canonicalX1 r) (L / σ₁) := by
        rw [mem_sphere, dist_eq_norm]
        have hsq : ‖y - canonicalX1 r‖ ^ 2 = (L / σ₁) ^ 2 := by
          rw [norm_sub_canonicalX1_sq, hy0, htail_y_norm, Real.sq_sqrt hrad_nn]; ring
        nlinarith [norm_nonneg (y - canonicalX1 r), div_pos hL hσ₁]
      have hyV := sphere1_inter_halfSpacePlus_subset_validDomain hσ₁ hσ₂ hL hr_lo hr_hi
        ⟨hyS, by rw [mem_halfSpacePlus_iff, hy0]; exact hx0_gt.le⟩
      have hφy := (varphiGap_pos_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hyV hyS).mpr
        (by rw [hy0]; exact hx0_gt)
      have ht_lt : ‖tailVec x‖ < ‖tailVec y‖ := by
        rw [htail_y_norm]
        have hsq : ‖tailVec x‖ ^ 2 < t ^ 2 := by rw [Real.sq_sqrt hrad_nn]; exact htsq_lt
        nlinarith [norm_nonneg (tailVec x), Real.sqrt_nonneg ((L / σ₁) ^ 2 - (x 0 + r) ^ 2)]
      rcases varphiGap_pos_of_norm_tailVec_lt hr hσ₁ hσ₂ hL hyV
          (by rw [hy0]; linarith) (by rw [hy0]; exact hx0_hi.le) hy0 ht_lt hφy.le with
          hx1 | hx2 | ⟨_, _, _, hφx⟩
      · exact False.elim ((mem_validDomain_iff.mp hxV).2.1 hx1)
      · exact False.elim ((mem_validDomain_iff.mp hxV).2.2 hx2)
      · exact hφx

/-- Strict angle-gap positivity on $\overline{\mathcal{B}}_2 \cap (\mathcal{H}_2^+)^c$:
$\overline{\mathcal{B}}_2 \cap (\mathcal{H}_2^+)^c \subseteq \widetilde{\mathcal{T}}$. -/
theorem varphiGap_pos_on_closedBall2_inter_compl_halfSpacePlus {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX2 (n := n) r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ ⊆
      strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  intro x ⟨hxB2, hxHc⟩
  have hnegB1 : -x ∈ Metric.closedBall (canonicalX1 r) (L / σ₂) := by
    rw [mem_closedBall, dist_eq_norm, neg_sub_canonicalX1', norm_neg]; exact hxB2
  have hnegHc : -x ∈ (halfSpaceMinus (lambda1 r σ₂ σ₁ L))ᶜ := by
    rw [mem_compl_iff, mem_halfSpacePlus_iff, not_le, lambda2_eq_neg_lambda1' hσ₁ hσ₂ hr] at hxHc
    rw [mem_compl_iff, mem_halfSpaceMinus_iff, not_le]
    change lambda1 r σ₂ σ₁ L < -(x 0); linarith
  obtain ⟨hnegV, hneg_lt⟩ := varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus
    hσ₂ hσ₁ hL hr_lo (by rwa [add_comm]) ⟨hnegB1, hnegHc⟩
  refine mem_strictAngleSet_iff.mpr ⟨validDomain_neg_iff'.mp hnegV, ?_⟩
  have hgap : 0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
    rw [← varphiGap_neg' x, varphiGap_def]; linarith
  rw [varphiGap_def] at hgap; linarith

/-- Equation (27) (`eqn: T empty`, $i = 1$):
$\mathcal{T} \cap (\mathcal{H}_1^-)^c = \emptyset$. -/
theorem algBoundarySet_inter_compl_halfSpaceMinus_eq_empty {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ = ∅ := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hxT hxHc ↦ Set.disjoint_left.mp (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL)
    hxT (varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus hσ₁ hσ₂ hL hr_lo hr_hi
      ⟨(mem_validDomain_iff.mp (algBoundarySet_subset_validDomain r σ₁ σ₂ L hxT)).1.1, hxHc⟩)

/-- Equation (27) (`eqn: T empty`, $i = 2$):
$\mathcal{T} \cap (\mathcal{H}_2^+)^c = \emptyset$. -/
theorem algBoundarySet_inter_compl_halfSpacePlus_eq_empty {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    algBoundarySet (n := n) r σ₁ σ₂ L ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ = ∅ := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hxT hxHc ↦ Set.disjoint_left.mp (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL)
    hxT (varphiGap_pos_on_closedBall2_inter_compl_halfSpacePlus hσ₁ hσ₂ hL hr_lo hr_hi
      ⟨(mem_validDomain_iff.mp (algBoundarySet_subset_validDomain r σ₁ σ₂ L hxT)).1.2, hxHc⟩)

/-- Equation (28) (`eqn: M cap H`, $i = 1$):
$\mathcal{M}^\uparrow \cap (\mathcal{H}_1^-)^c =
\overline{\mathcal{B}}_1 \cap (\mathcal{H}_1^-)^c$. -/
theorem outerApprox_inter_compl_halfSpaceMinus_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ =
      Metric.closedBall (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ :=
  Set.Subset.antisymm (fun _ ⟨hM, hH⟩ ↦ ⟨(mem_validDomain_iff.mp hM.1).1.1, hH⟩) fun _ h ↦ by
    have hS := varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus hσ₁ hσ₂ hL hr_lo hr_hi h
    exact ⟨⟨hS.1, hS.2.le⟩, h.2⟩

/-- Equation (28) (`eqn: M cap H`, $i = 2$):
$\mathcal{M}^\uparrow \cap (\mathcal{H}_2^+)^c =
\overline{\mathcal{B}}_2 \cap (\mathcal{H}_2^+)^c$. -/
theorem outerApprox_inter_compl_halfSpacePlus_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ =
      Metric.closedBall (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ :=
  Set.Subset.antisymm (fun _ ⟨hM, hH⟩ ↦ ⟨(mem_validDomain_iff.mp hM.1).1.2, hH⟩) fun _ h ↦ by
    have hS := varphiGap_pos_on_closedBall2_inter_compl_halfSpacePlus hσ₁ hσ₂ hL hr_lo hr_hi h
    exact ⟨⟨hS.1, hS.2.le⟩, h.2⟩

end HalfSpaceHelpers

end Papers.arxiv_2305_13134

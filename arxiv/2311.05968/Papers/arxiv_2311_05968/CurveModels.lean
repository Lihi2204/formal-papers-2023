module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2311_05968.CurveSystem

import Mathlib.Analysis.Complex.Basic

/-!
# Concrete Curve-System Models: Euclidean Chords and Homeomorphic Pushforwards

Formalizes the concrete curve-system models from Section 2 and Section 5 of Charalampos Charitos,
Ioannis Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.euclideanChord`: the straight Euclidean chord joining two distinct
  boundary points in $\overline{\mathbb{D}^2}$.
- `Papers.arxiv_2311_05968.euclideanCurveSystem`: the curve system of all Euclidean chords in
  $\mathbb{D}^2$, together with the explicit Euclidean projection formula
  `Papers.arxiv_2311_05968.euclideanCurveSystem_projPt_formula` and collinearity
  `Papers.arxiv_2311_05968.euclideanCurveSystem_projPt_collinear`.
- `Papers.arxiv_2311_05968.ProperDiskCurve.mapHomeomorph`,
  `Papers.arxiv_2311_05968.CurveSystem.mapHomeomorph`: pushforward of proper disk curves and
  curve systems under boundary-preserving self-homeomorphisms of $\overline{\mathbb{D}^2}$.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Euclidean Chords and the Euclidean Curve System -/

private lemma norm_sq_add_smul (a b : ℂ) (t : ℝ) :
    ‖a + t • b‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * (a * star b).re + t ^ 2 * ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Squared norm of an affine combination of two points on the unit circle. -/
theorem norm_sq_affineCombo_circlePt (ξ η : CirclePt) (t : ℝ) :
    ‖(1 - t) • ξ.1 + t • η.1‖ ^ 2 = 1 + t * (t - 1) * ‖η.1 - ξ.1‖ ^ 2 := by
  have hrew : (1 - t) • ξ.1 + t • η.1 = ξ.1 + t • (η.1 - ξ.1) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hrew, norm_sq_add_smul, circlePt_norm, one_pow]
  have h1 : ‖η.1‖ ^ 2 = ‖ξ.1 + (1 : ℝ) • (η.1 - ξ.1)‖ ^ 2 := by
    congr 1; rw [one_smul, add_sub_cancel]
  rw [norm_sq_add_smul, circlePt_norm, circlePt_norm, one_pow] at h1
  have hdot : 2 * (ξ.1 * star (η.1 - ξ.1)).re = -‖η.1 - ξ.1‖ ^ 2 := by linarith
  calc 1 + 2 * t * (ξ.1 * star (η.1 - ξ.1)).re + t ^ 2 * ‖η.1 - ξ.1‖ ^ 2
      = 1 + t * (2 * (ξ.1 * star (η.1 - ξ.1)).re) + t ^ 2 * ‖η.1 - ξ.1‖ ^ 2 := by ring
    _ = 1 + t * (t - 1) * ‖η.1 - ξ.1‖ ^ 2 := by rw [hdot]; ring

/-- The Euclidean straight chord joining two distinct boundary points `ξ` and `η` in
$\overline{\mathbb{D}^2}$. -/
noncomputable def euclideanChord (ξ η : CirclePt) (h : ξ ≠ η) : ProperDiskCurve where
  toFun t := (1 - (t : ℝ)) • ξ.1 + (t : ℝ) • η.1
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  injective_toFun s t hst := by
    have hdiff : ((s : ℝ) - (t : ℝ)) • (η.1 - ξ.1) = 0 := by
      have h1 : (1 - (s : ℝ)) • ξ.1 + (s : ℝ) • η.1 -
          ((1 - (t : ℝ)) • ξ.1 + (t : ℝ) • η.1) = 0 :=
        sub_eq_zero.mpr hst
      convert h1 using 1
      rw [sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
      abel
    have hne : η.1 - ξ.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr h.symm)
    have hst' : (s : ℝ) - (t : ℝ) = 0 := (smul_eq_zero.mp hdiff).resolve_right hne
    exact Subtype.ext (sub_eq_zero.mp hst')
  start_mem_circle := by simp
  end_mem_circle := by simp
  interior_mem_disk t ht0 ht1 := by
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun e ↦ ht0 (Subtype.ext e.symm))
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ ht1 (Subtype.ext e))
    have hne : 0 < ‖η.1 - ξ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr h.symm)))
    have hneg : (t : ℝ) * ((t : ℝ) - 1) < 0 := mul_neg_of_pos_of_neg h0 (sub_neg.mpr h1)
    have hsq : ‖(1 - (t : ℝ)) • ξ.1 + (t : ℝ) • η.1‖ ^ 2 < 1 := by
      rw [norm_sq_affineCombo_circlePt]
      nlinarith
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg ((1 - (t : ℝ)) • ξ.1 + (t : ℝ) • η.1)]

@[simp]
theorem euclideanChord_apply (ξ η : CirclePt) (h : ξ ≠ η) (t : I) :
    (euclideanChord ξ η h).toFun t = (1 - (t : ℝ)) • ξ.1 + (t : ℝ) • η.1 := by
  rfl

@[simp]
theorem euclideanChord_startPt (ξ η : CirclePt) (h : ξ ≠ η) :
    (euclideanChord ξ η h).startPt = ξ := by
  apply Subtype.ext; simp

@[simp]
theorem euclideanChord_endPt (ξ η : CirclePt) (h : ξ ≠ η) :
    (euclideanChord ξ η h).endPt = η := by
  apply Subtype.ext; simp

@[simp]
theorem euclideanChord_endpoints (ξ η : CirclePt) (h : ξ ≠ η) :
    (euclideanChord ξ η h).endpoints = {ξ, η} := by
  rw [ProperDiskCurve.endpoints_def, euclideanChord_startPt, euclideanChord_endPt]

theorem euclideanChord_image_symm (ξ η : CirclePt) (h : ξ ≠ η) :
    (euclideanChord ξ η h).image = (euclideanChord η ξ h.symm).image := by
  ext z
  simp only [ProperDiskCurve.image_def, mem_range, euclideanChord_apply]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, ?_⟩⟩
  · simpa [unitInterval.coe_symm_eq, add_comm] using ht
  · simpa [unitInterval.coe_symm_eq, add_comm] using ht

private lemma euclideanChord_image_eq_of_endpoints_eq {ξ₁ η₁ ξ₂ η₂ : CirclePt}
    {h₁ : ξ₁ ≠ η₁} {h₂ : ξ₂ ≠ η₂} (he : ({ξ₁, η₁} : Set CirclePt) = {ξ₂, η₂}) :
    (euclideanChord ξ₁ η₁ h₁).image = (euclideanChord ξ₂ η₂ h₂).image := by
  have h1 : ξ₁ ∈ ({ξ₂, η₂} : Set CirclePt) := he ▸ Or.inl rfl
  have h2 : η₁ ∈ ({ξ₂, η₂} : Set CirclePt) := he ▸ Or.inr rfl
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact (h₁ rfl).elim
  · rfl
  · exact euclideanChord_image_symm _ _ _
  · exact (h₁ rfl).elim

private lemma euclidean_proj_param {x : ℂ} (hx : x ∈ Disk2D) (ξ : CirclePt) :
    let v := x - ξ.1
    let s := -2 * (ξ.1 * star v).re / ‖v‖ ^ 2
    1 < s ∧ ξ.1 + s • v ∈ Circle2D ∧
      ∀ r : ℝ, r ≠ 0 → ξ.1 + r • v ∈ Circle2D → r = s := by
  intro v s
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hv_ne : v ≠ 0 := by
    intro hv
    have hxξ : x = ξ.1 := sub_eq_zero.mp hv
    have : ‖x‖ = 1 := hxξ ▸ circlePt_norm ξ
    linarith
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hx_eq : ‖x‖ ^ 2 = 1 + 2 * (ξ.1 * star v).re + ‖v‖ ^ 2 := by
    have h : x = ξ.1 + (1 : ℝ) • v := by simp [v]
    rw [h, norm_sq_add_smul, circlePt_norm, one_pow, mul_one, one_mul]
  have hdot : 2 * (ξ.1 * star v).re + ‖v‖ ^ 2 < 0 := by
    have hxsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    linarith
  have hs_gt : 1 < s := by
    dsimp only [s]
    rw [one_lt_div hv_pos]
    linarith
  have hquad : ∀ r : ℝ, ‖ξ.1 + r • v‖ ^ 2 - 1 = r * (r * ‖v‖ ^ 2 + 2 * (ξ.1 * star v).re) := by
    intro r
    rw [norm_sq_add_smul, circlePt_norm, one_pow]
    ring
  have hs_circ : ξ.1 + s • v ∈ Circle2D := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖ξ.1 + s • v‖ ^ 2 = 1 := by
      have h0 : s * ‖v‖ ^ 2 + 2 * (ξ.1 * star v).re = 0 := by
        dsimp only [s]; field_simp [hv_pos.ne']; ring
      have hqs := hquad s
      rw [h0, mul_zero] at hqs
      linarith
    nlinarith [norm_nonneg (ξ.1 + s • v)]
  refine ⟨hs_gt, hs_circ, fun r hr0 hrc ↦ ?_⟩
  have hsq : ‖ξ.1 + r • v‖ ^ 2 - 1 = 0 := by
    rw [mem_sphere_zero_iff_norm.mp hrc]; norm_num
  rw [hquad r] at hsq
  have hlin : r * ‖v‖ ^ 2 + 2 * (ξ.1 * star v).re = 0 := (mul_eq_zero.mp hsq).resolve_left hr0
  dsimp only [s]
  field_simp [hv_pos.ne']
  linarith

/-- The curve system of all Euclidean chords in the open unit disk $\mathbb{D}^2$. -/
noncomputable def euclideanCurveSystem : CurveSystem where
  curves := {c | ∃ (ξ η : CirclePt) (h : ξ ≠ η), c = euclideanChord ξ η h}
  exists_of_disk := by
    intro x y hx hy hxy
    let v := y - x
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hA : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let A := ‖v‖ ^ 2
    have hA' : A ≠ 0 := hA.ne'
    let B := 2 * (x * star v).re
    let C := ‖x‖ ^ 2 - 1
    have hC : C < 0 := by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have := norm_nonneg x
      dsimp only [C]; nlinarith
    let D := B ^ 2 - 4 * A * C
    have hD_pos : 0 < D := by dsimp only [D]; nlinarith [sq_nonneg B]
    have hsqrt_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hsqrt_gt : |B| < Real.sqrt D := by
      have h1 : B ^ 2 < (Real.sqrt D) ^ 2 := by rw [hsqrt_sq]; dsimp only [D]; nlinarith
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg B, Real.sqrt_nonneg D]
    let s₁ := (-B - Real.sqrt D) / (2 * A)
    let s₂ := (-B + Real.sqrt D) / (2 * A)
    have hs₁_neg : s₁ < 0 := by
      dsimp only [s₁]
      exact div_neg_of_neg_of_pos
        (by linarith [(abs_lt.mp hsqrt_gt).1, (abs_lt.mp hsqrt_gt).2])
        (by positivity)
    have hs₂_pos : 0 < s₂ := by
      dsimp only [s₂]
      exact div_pos (by linarith [(abs_lt.mp hsqrt_gt).1, (abs_lt.mp hsqrt_gt).2])
        (by positivity)
    have hquad : ∀ r : ℝ, ‖x + r • v‖ ^ 2 - 1 = A * (r - s₁) * (r - s₂) := by
      intro r
      rw [norm_sq_add_smul]
      have hsum : s₁ + s₂ = -B / A := by dsimp only [s₁, s₂]; field_simp [hA']; ring
      have hprod : s₁ * s₂ = C / A := by
        dsimp only [s₁, s₂]
        have : (-B - Real.sqrt D) * (-B + Real.sqrt D) = B ^ 2 - (Real.sqrt D) ^ 2 := by ring
        rw [div_mul_div_comm, this, hsqrt_sq]
        dsimp only [D]; field_simp [hA']; ring
      calc ‖x‖ ^ 2 + 2 * r * (x * star v).re + r ^ 2 * ‖v‖ ^ 2 - 1
          = A * r ^ 2 + B * r + C := by dsimp only [A, B, C]; ring
        _ = A * (r ^ 2 - (s₁ + s₂) * r + s₁ * s₂) := by
            rw [hsum, hprod]; field_simp [hA']; ring
        _ = A * (r - s₁) * (r - s₂) := by ring
    have hs₂_gt1 : 1 < s₂ := by
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      have hq1 : ‖x + (1 : ℝ) • v‖ ^ 2 - 1 < 0 := by
        have : x + (1 : ℝ) • v = y := by simp [v]
        rw [this]; nlinarith [norm_nonneg y]
      rw [hquad 1] at hq1
      have hA1 : 0 < A * (1 - s₁) := mul_pos hA (by linarith)
      nlinarith
    have hξC : x + s₁ • v ∈ Circle2D := by
      rw [mem_sphere_zero_iff_norm]
      have h0 := hquad s₁
      simp only [sub_self, mul_zero, zero_mul] at h0
      nlinarith [norm_nonneg (x + s₁ • v)]
    have hηC : x + s₂ • v ∈ Circle2D := by
      rw [mem_sphere_zero_iff_norm]
      have h0 := hquad s₂
      simp only [sub_self, mul_zero] at h0
      nlinarith [norm_nonneg (x + s₂ • v)]
    let ξ : CirclePt := ⟨x + s₁ • v, hξC⟩
    let η : CirclePt := ⟨x + s₂ • v, hηC⟩
    have hξη : ξ ≠ η := by
      intro heq
      have hval : (s₁ - s₂) • v = 0 := by
        have h1 : x + s₁ • v - (x + s₂ • v) = 0 := sub_eq_zero.mpr (congrArg Subtype.val heq)
        convert h1 using 1; rw [sub_smul]; abel
      have := (smul_eq_zero.mp hval).resolve_right hv_ne
      linarith
    refine ⟨euclideanChord ξ η hξη, ⟨ξ, η, hξη, rfl⟩, ?_, ?_⟩
    · let tx : I := ⟨-s₁ / (s₂ - s₁), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
      refine ⟨tx, ?_⟩
      change (1 - (-s₁ / (s₂ - s₁))) • (x + s₁ • v) +
        (-s₁ / (s₂ - s₁)) • (x + s₂ • v) = x
      have hden : s₂ - s₁ ≠ 0 := by linarith
      have h1 : 1 - -s₁ / (s₂ - s₁) + -s₁ / (s₂ - s₁) = 1 := by ring
      have h2 : (1 - -s₁ / (s₂ - s₁)) * s₁ + -s₁ / (s₂ - s₁) * s₂ = 0 := by
        field_simp [hden]; ring
      calc (1 - -s₁ / (s₂ - s₁)) • (x + s₁ • v) + (-s₁ / (s₂ - s₁)) • (x + s₂ • v)
          = (1 - -s₁ / (s₂ - s₁) + -s₁ / (s₂ - s₁)) • x +
            ((1 - -s₁ / (s₂ - s₁)) * s₁ + -s₁ / (s₂ - s₁) * s₂) • v := by
            rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
        _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
    · let ty : I := ⟨(1 - s₁) / (s₂ - s₁), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
      refine ⟨ty, ?_⟩
      change (1 - (1 - s₁) / (s₂ - s₁)) • (x + s₁ • v) +
        ((1 - s₁) / (s₂ - s₁)) • (x + s₂ • v) = y
      have hden : s₂ - s₁ ≠ 0 := by linarith
      have h1 : 1 - (1 - s₁) / (s₂ - s₁) + (1 - s₁) / (s₂ - s₁) = 1 := by ring
      have h2 : (1 - (1 - s₁) / (s₂ - s₁)) * s₁ + (1 - s₁) / (s₂ - s₁) * s₂ = 1 := by
        field_simp [hden]; ring
      calc (1 - (1 - s₁) / (s₂ - s₁)) • (x + s₁ • v) + ((1 - s₁) / (s₂ - s₁)) • (x + s₂ • v)
          = (1 - (1 - s₁) / (s₂ - s₁) + (1 - s₁) / (s₂ - s₁)) • x +
            ((1 - (1 - s₁) / (s₂ - s₁)) * s₁ + (1 - s₁) / (s₂ - s₁) * s₂) • v := by
            rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
        _ = y := by rw [h1, h2, one_smul, one_smul]; simp [v]
  unique_of_disk := by
    rintro c₁ c₂ ⟨ξ₁, η₁, h₁, rfl⟩ ⟨ξ₂, η₂, h₂, rfl⟩ x y _ _ hxy hx₁ hy₁ hx₂ hy₂
    have hroots : ∀ (ξ η : CirclePt) (h : ξ ≠ η),
        x ∈ (euclideanChord ξ η h).image → y ∈ (euclideanChord ξ η h).image →
        ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ ξ.1 = x + r₁ • (y - x) ∧ η.1 = x + r₂ • (y - x) := by
      rintro ξ η h ⟨tx, htx⟩ ⟨ty, hty⟩
      have htxy : (tx : ℝ) ≠ (ty : ℝ) := fun e ↦
        hxy (htx.symm.trans ((congrArg _ (Subtype.ext e)).trans hty))
      have hsub : y - x = ((ty : ℝ) - (tx : ℝ)) • (η.1 - ξ.1) := by
        rw [← hty, ← htx]; simp only [euclideanChord_apply, sub_smul, one_smul, smul_sub]; abel
      have hne : (ty : ℝ) - (tx : ℝ) ≠ 0 := sub_ne_zero.mpr htxy.symm
      refine ⟨-(tx : ℝ) / ((ty : ℝ) - (tx : ℝ)),
        (1 - (tx : ℝ)) / ((ty : ℝ) - (tx : ℝ)), ?_, ?_, ?_⟩
      · intro e
        have := congrArg (· * ((ty : ℝ) - (tx : ℝ))) e
        simp only [div_mul_cancel₀ _ hne] at this; linarith
      · rw [hsub, smul_smul, div_mul_cancel₀ _ hne, ← htx]
        simp only [euclideanChord_apply, neg_smul, sub_smul, one_smul, smul_sub]; abel
      · rw [hsub, smul_smul, div_mul_cancel₀ _ hne, ← htx]
        simp only [euclideanChord_apply, sub_smul, one_smul, smul_sub]; abel
    obtain ⟨r₁, r₂, hr₁₂, hξ₁, hη₁⟩ := hroots ξ₁ η₁ h₁ hx₁ hy₁
    obtain ⟨s₁, s₂, hs₁₂, hξ₂, hη₂⟩ := hroots ξ₂ η₂ h₂ hx₂ hy₂
    have hv_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hA : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hq : ∀ r : ℝ, x + r • (y - x) ∈ Circle2D →
        ‖y - x‖ ^ 2 * r ^ 2 + 2 * (x * star (y - x)).re * r + (‖x‖ ^ 2 - 1) = 0 := by
      intro r hr
      have h1 : ‖x + r • (y - x)‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp hr]; norm_num
      linarith [norm_sq_add_smul x (y - x) r]
    have hpair : ∀ s : ℝ, x + s • (y - x) ∈ Circle2D → s = r₁ ∨ s = r₂ := by
      intro s hs
      have hq1 := hq r₁ (hξ₁ ▸ ξ₁.2)
      have hq2 := hq r₂ (hη₁ ▸ η₁.2)
      have hqs := hq s hs
      have hsum : ‖y - x‖ ^ 2 * (r₁ + r₂) + 2 * (x * star (y - x)).re = 0 := by
        have hsub : (r₁ - r₂) *
            (‖y - x‖ ^ 2 * (r₁ + r₂) + 2 * (x * star (y - x)).re) = 0 := by
          linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr₁₂)
      have hfac : ‖y - x‖ ^ 2 * ((s - r₁) * (s - r₂)) = 0 := by
        have : ‖y - x‖ ^ 2 * ((s - r₁) * (s - r₂)) =
            (‖y - x‖ ^ 2 * s ^ 2 + 2 * (x * star (y - x)).re * s + (‖x‖ ^ 2 - 1)) -
            (‖y - x‖ ^ 2 * r₁ ^ 2 + 2 * (x * star (y - x)).re * r₁ + (‖x‖ ^ 2 - 1)) -
            (s - r₁) * (‖y - x‖ ^ 2 * (r₁ + r₂) + 2 * (x * star (y - x)).re) := by ring
        rw [this, hqs, hq1, hsum]; ring
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA.ne') with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    have hs1 : s₁ = r₁ ∨ s₁ = r₂ := hpair s₁ (hξ₂ ▸ ξ₂.2)
    have hs2 : s₂ = r₁ ∨ s₂ = r₂ := hpair s₂ (hη₂ ▸ η₂.2)
    have hend : ({ξ₁, η₁} : Set CirclePt) = {ξ₂, η₂} := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with h | h
      · exact (hs₁₂ h.symm).elim
      · subst h
        have e1 : ξ₁ = ξ₂ := Subtype.ext (hξ₁.trans hξ₂.symm)
        have e2 : η₁ = η₂ := Subtype.ext (hη₁.trans hη₂.symm)
        rw [e1, e2]
      · subst h
        have e1 : ξ₁ = η₂ := Subtype.ext (hξ₁.trans hη₂.symm)
        have e2 : η₁ = ξ₂ := Subtype.ext (hη₁.trans hξ₂.symm)
        rw [e1, e2, pair_comm]
      · exact (hs₁₂ h.symm).elim
    exact euclideanChord_image_eq_of_endpoints_eq hend
  exists_of_circle := fun h ↦
    ⟨euclideanChord _ _ h, ⟨_, _, h, rfl⟩, euclideanChord_endpoints _ _ h⟩
  unique_of_circle := by
    rintro c₁ c₂ ⟨ξ₁, η₁, h₁, rfl⟩ ⟨ξ₂, η₂, h₂, rfl⟩ ξ η _ he₁ he₂
    rw [euclideanChord_endpoints] at he₁ he₂
    exact euclideanChord_image_eq_of_endpoints_eq (he₁.trans he₂.symm)
  exists_of_disk_circle := by
    intro x ξ hx
    obtain ⟨hs_gt, hs_circ, -⟩ := euclidean_proj_param hx ξ
    set s := -2 * (ξ.1 * star (x - ξ.1)).re / ‖x - ξ.1‖ ^ 2
    let η : CirclePt := ⟨ξ.1 + s • (x - ξ.1), hs_circ⟩
    have hξη : ξ ≠ η := by
      intro heq
      have h0 : s • (x - ξ.1) = 0 := by
        have h1 := congrArg Subtype.val heq
        dsimp only [η] at h1; exact (add_eq_left.mp h1.symm)
      rcases smul_eq_zero.mp h0 with hs0 | hv0
      · linarith
      · have : ‖x‖ = 1 := (sub_eq_zero.mp hv0) ▸ circlePt_norm ξ
        linarith [mem_ball_zero_iff.mp hx]
    refine ⟨euclideanChord ξ η hξη, ⟨ξ, η, hξη, rfl⟩, ?_, ?_⟩
    · let t : I := ⟨1 / s, by positivity, (div_le_one (by linarith)).mpr hs_gt.le⟩
      refine ⟨t, ?_⟩
      change (1 - 1 / s) • ξ.1 + (1 / s) • (ξ.1 + s • (x - ξ.1)) = x
      rw [smul_add, smul_smul, one_div_mul_cancel (by linarith : s ≠ 0), one_smul,
        ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
    · rw [euclideanChord_endpoints]; exact Or.inl rfl
  unique_of_disk_circle := by
    rintro c₁ c₂ ⟨ξ₁, η₁, h₁, rfl⟩ ⟨ξ₂, η₂, h₂, rfl⟩ x ξ hx hx₁ hξ₁ hx₂ hξ₂
    obtain ⟨-, -, huniq⟩ := euclidean_proj_param hx ξ
    set s := -2 * (ξ.1 * star (x - ξ.1)).re / ‖x - ξ.1‖ ^ 2
    have hfind : ∀ (a b : CirclePt) (hab : a ≠ b), x ∈ (euclideanChord a b hab).image →
        ξ ∈ (euclideanChord a b hab).endpoints →
        ∃ η : CirclePt, η.1 = ξ.1 + s • (x - ξ.1) ∧ ({a, b} : Set CirclePt) = {ξ, η} := by
      intro a b hab hxa hξab
      rw [euclideanChord_endpoints] at hξab
      have hfrom : ∀ (η : CirclePt) (hξη : ξ ≠ η), x ∈ (euclideanChord ξ η hξη).image →
          η.1 = ξ.1 + s • (x - ξ.1) := by
        rintro η hξη ⟨t, ht⟩
        have ht_ioo : t ∈ Ioo (0 : I) 1 :=
          ((euclideanChord ξ η hξη).toFun_mem_disk_iff t).mp (ht.symm ▸ hx)
        have ht_pos : (0 : ℝ) < t := ht_ioo.1
        have hη_eq : η.1 = ξ.1 + (1 / (t : ℝ)) • (x - ξ.1) := by
          rw [← ht]; simp only [euclideanChord_apply, sub_smul, one_smul]
          have : (ξ.1 - (t : ℝ) • ξ.1 + (t : ℝ) • η.1) - ξ.1 = (t : ℝ) • (η.1 - ξ.1) := by
            rw [smul_sub]; abel
          rw [this, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul, add_sub_cancel]
        have hr_eq : 1 / (t : ℝ) = s :=
          huniq (1 / (t : ℝ)) (one_div_ne_zero ht_pos.ne') (hη_eq ▸ η.2)
        rw [hη_eq, hr_eq]
      rcases hξab with rfl | rfl
      · exact ⟨b, hfrom b hab hxa, rfl⟩
      · exact ⟨a, hfrom a hab.symm (euclideanChord_image_symm a ξ hab ▸ hxa), pair_comm _ _⟩
    obtain ⟨η₁', hη₁', he₁⟩ := hfind ξ₁ η₁ h₁ hx₁ hξ₁
    obtain ⟨η₂', hη₂', he₂⟩ := hfind ξ₂ η₂ h₂ hx₂ hξ₂
    have hηeq : η₁' = η₂' := Subtype.ext (hη₁'.trans hη₂'.symm)
    exact euclideanChord_image_eq_of_endpoints_eq (he₁.trans (hηeq ▸ he₂.symm))

theorem mem_euclideanCurveSystem_curves_iff (c : ProperDiskCurve) :
    c ∈ euclideanCurveSystem.curves ↔
      ∃ (ξ η : CirclePt) (h : ξ ≠ η), c = euclideanChord ξ η h := by
  exact (Iff.rfl : c ∈ euclideanCurveSystem.curves ↔ _)

theorem euclideanCurveSystem_projPt_formula (x : DiskPt) (θ : CirclePt) :
    (euclideanCurveSystem.projPt x θ).1 =
      θ.1 + (-2 * (θ.1 * star (x.1 - θ.1)).re / ‖x.1 - θ.1‖ ^ 2) • (x.1 - θ.1) := by
  obtain ⟨hs_gt, hs_circ, -⟩ := euclidean_proj_param x.2 θ
  set s := -2 * (θ.1 * star (x.1 - θ.1)).re / ‖x.1 - θ.1‖ ^ 2
  let η : CirclePt := ⟨θ.1 + s • (x.1 - θ.1), hs_circ⟩
  have hθη : θ ≠ η := by
    intro heq
    have h0 : s • (x.1 - θ.1) = 0 := add_eq_left.mp (congrArg Subtype.val heq).symm
    rcases smul_eq_zero.mp h0 with hs0 | hv0
    · linarith
    · have : ‖x.1‖ = 1 := (sub_eq_zero.mp hv0) ▸ circlePt_norm θ
      linarith [mem_ball_zero_iff.mp x.2]
  have hxmem : x.1 ∈ (euclideanChord θ η hθη).image := by
    let t : I := ⟨1 / s, by positivity, (div_le_one (by linarith)).mpr hs_gt.le⟩
    refine ⟨t, ?_⟩
    change (1 - 1 / s) • θ.1 + (1 / s) • (θ.1 + s • (x.1 - θ.1)) = x.1
    rw [smul_add, smul_smul, one_div_mul_cancel (by linarith : s ≠ 0), one_smul,
      ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
  have hrep : euclideanCurveSystem.Represents (euclideanChord θ η hθη) :=
    CurveSystem.represents_of_mem ⟨θ, η, hθη, rfl⟩
  have hproj := euclideanCurveSystem.projPt_eq_of_represents hrep hxmem
    (euclideanChord_endpoints θ η hθη)
  rw [hproj]

theorem euclideanCurveSystem_projPt_collinear (x : DiskPt) (θ : CirclePt) :
    ∃ s : ℝ, 1 < s ∧ (euclideanCurveSystem.projPt x θ).1 = θ.1 + s • (x.1 - θ.1) := by
  obtain ⟨hs_gt, -, -⟩ := euclidean_proj_param x.2 θ
  exact ⟨_, hs_gt, euclideanCurveSystem_projPt_formula x θ⟩

/-! ### 2. Pushforwards Under Boundary-Preserving Disk Homeomorphisms -/

/-- Pushforward of a `ProperDiskCurve` under a self-homeomorphism of $\overline{\mathbb{D}^2}$
preserving the boundary circle $\partial \mathbb{D}^2$. -/
def ProperDiskCurve.mapHomeomorph (φ : ClosedDiskPt ≃ₜ ClosedDiskPt)
    (hbd : ∀ z : ClosedDiskPt, z.1 ∈ Circle2D ↔ (φ z).1 ∈ Circle2D)
    (c : ProperDiskCurve) : ProperDiskCurve where
  toFun t := (φ ⟨c.toFun t, c.toFun_mem_closedDisk t⟩).1
  continuous_toFun :=
    continuous_subtype_val.comp (φ.continuous.comp (c.continuous_toFun.subtype_mk _))
  injective_toFun _ _ h :=
    c.injective_toFun (congrArg Subtype.val (φ.injective (Subtype.ext h)))
  start_mem_circle := (hbd ⟨c.toFun 0, c.toFun_mem_closedDisk 0⟩).mp c.start_mem_circle
  end_mem_circle := (hbd ⟨c.toFun 1, c.toFun_mem_closedDisk 1⟩).mp c.end_mem_circle
  interior_mem_disk t ht0 ht1 := by
    set w := φ ⟨c.toFun t, c.toFun_mem_closedDisk t⟩
    have hle : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hne : ‖w.1‖ ≠ 1 := by
      intro h1
      have hC : c.toFun t ∈ Circle2D :=
        (hbd ⟨c.toFun t, c.toFun_mem_closedDisk t⟩).mpr (mem_sphere_zero_iff_norm.mpr h1)
      have hD : ‖c.toFun t‖ < 1 := mem_ball_zero_iff.mp (c.interior_mem_disk t ht0 ht1)
      have hS : ‖c.toFun t‖ = 1 := mem_sphere_zero_iff_norm.mp hC
      linarith
    exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hle hne)

@[simp]
theorem ProperDiskCurve.mapHomeomorph_apply (φ : ClosedDiskPt ≃ₜ ClosedDiskPt)
    (hbd : ∀ z : ClosedDiskPt, z.1 ∈ Circle2D ↔ (φ z).1 ∈ Circle2D)
    (c : ProperDiskCurve) (t : I) :
    (c.mapHomeomorph φ hbd).toFun t = (φ ⟨c.toFun t, c.toFun_mem_closedDisk t⟩).1 := by rfl

theorem ProperDiskCurve.mapHomeomorph_image (φ : ClosedDiskPt ≃ₜ ClosedDiskPt)
    (hbd : ∀ z : ClosedDiskPt, z.1 ∈ Circle2D ↔ (φ z).1 ∈ Circle2D)
    (c : ProperDiskCurve) :
    (c.mapHomeomorph φ hbd).image =
      Subtype.val '' (φ '' (Subtype.val ⁻¹' c.image)) := by
  ext z
  simp only [image_def, mem_range, mem_image, mem_preimage]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨φ ⟨c.toFun t, c.toFun_mem_closedDisk t⟩,
      ⟨⟨c.toFun t, c.toFun_mem_closedDisk t⟩, ⟨t, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨_, _⟩, ⟨t, rfl⟩, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

/-- Pushforward of a `CurveSystem` under a boundary-preserving self-homeomorphism of
$\overline{\mathbb{D}^2}$. -/
def CurveSystem.mapHomeomorph (φ : ClosedDiskPt ≃ₜ ClosedDiskPt)
    (hbd : ∀ z : ClosedDiskPt, z.1 ∈ Circle2D ↔ (φ z).1 ∈ Circle2D)
    (𝒞 : CurveSystem) : CurveSystem := by
  have hbd_symm : ∀ z : ClosedDiskPt, z.1 ∈ Circle2D ↔ (φ.symm z).1 ∈ Circle2D := fun z ↦ by
    simpa [φ.apply_symm_apply] using (hbd (φ.symm z)).symm
  have hdisk : ∀ z : ClosedDiskPt, z.1 ∈ Disk2D ↔ (φ z).1 ∈ Disk2D := fun z ↦ by
    have hD : ∀ u : ClosedDiskPt, u.1 ∈ Disk2D ↔ u.1 ∉ Circle2D := fun u ↦ by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm]
      have hle : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      exact ⟨fun h ↦ h.ne, fun h ↦ lt_of_le_of_ne hle h⟩
    rw [hD, hD, hbd]
  have hdisk_symm : ∀ z : ClosedDiskPt, z.1 ∈ Disk2D ↔ (φ.symm z).1 ∈ Disk2D := fun z ↦ by
    simpa [φ.apply_symm_apply] using (hdisk (φ.symm z)).symm
  have hmem_map : ∀ (c : ProperDiskCurve) (z : ClosedDiskPt),
      z.1 ∈ (c.mapHomeomorph φ hbd).image ↔ (φ.symm z).1 ∈ c.image := by
    intro c z
    simp only [ProperDiskCurve.image_def, mem_range, ProperDiskCurve.mapHomeomorph_apply]
    constructor
    · rintro ⟨t, ht⟩
      have h1 : φ ⟨c.toFun t, c.toFun_mem_closedDisk t⟩ = z := Subtype.ext ht
      exact ⟨t, congrArg Subtype.val (φ.eq_symm_apply.mpr h1)⟩
    · rintro ⟨t, ht⟩
      have h1 : (⟨c.toFun t, c.toFun_mem_closedDisk t⟩ : ClosedDiskPt) = φ.symm z :=
        Subtype.ext ht
      exact ⟨t, by rw [h1, φ.apply_symm_apply]⟩
  have hmem_end : ∀ (c : ProperDiskCurve) (ξ : CirclePt),
      ξ ∈ (c.mapHomeomorph φ hbd).endpoints ↔
        (⟨(φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1,
          (hbd_symm _).mp ξ.2⟩ : CirclePt) ∈ c.endpoints := by
    intro c ξ
    rw [← ProperDiskCurve.mem_image_circle_iff, ← ProperDiskCurve.mem_image_circle_iff]
    exact hmem_map c ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩
  have himg_eq : ∀ {c₁ c₂ : ProperDiskCurve}, c₁.image = c₂.image →
      (c₁.mapHomeomorph φ hbd).image = (c₂.mapHomeomorph φ hbd).image := by
    intro c₁ c₂ h
    rw [c₁.mapHomeomorph_image, c₂.mapHomeomorph_image, h]
  refine
    { curves := (ProperDiskCurve.mapHomeomorph φ hbd) '' 𝒞.curves
      exists_of_disk := by
        intro x y hx hy hxy
        let x' : ClosedDiskPt := φ.symm ⟨x, Metric.ball_subset_closedBall hx⟩
        let y' : ClosedDiskPt := φ.symm ⟨y, Metric.ball_subset_closedBall hy⟩
        have hx' : x'.1 ∈ Disk2D := (hdisk_symm ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx
        have hy' : y'.1 ∈ Disk2D := (hdisk_symm ⟨y, Metric.ball_subset_closedBall hy⟩).mp hy
        have hne' : x'.1 ≠ y'.1 := fun h ↦
          hxy (congrArg Subtype.val (φ.symm.injective (Subtype.ext h)))
        obtain ⟨c, hc, hxc, hyc⟩ := 𝒞.exists_of_disk hx' hy' hne'
        exact ⟨c.mapHomeomorph φ hbd, ⟨c, hc, rfl⟩,
          (hmem_map c ⟨x, Metric.ball_subset_closedBall hx⟩).mpr hxc,
          (hmem_map c ⟨y, Metric.ball_subset_closedBall hy⟩).mpr hyc⟩
      unique_of_disk := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩ x y hx hy hxy hx₁ hy₁ hx₂ hy₂
        let x' : ClosedDiskPt := φ.symm ⟨x, Metric.ball_subset_closedBall hx⟩
        let y' : ClosedDiskPt := φ.symm ⟨y, Metric.ball_subset_closedBall hy⟩
        exact himg_eq (𝒞.unique_of_disk hc₁ hc₂
          ((hdisk_symm ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx)
          ((hdisk_symm ⟨y, Metric.ball_subset_closedBall hy⟩).mp hy)
          (fun h ↦ hxy (congrArg Subtype.val (φ.symm.injective (Subtype.ext h))))
          ((hmem_map c₁ ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx₁)
          ((hmem_map c₁ ⟨y, Metric.ball_subset_closedBall hy⟩).mp hy₁)
          ((hmem_map c₂ ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx₂)
          ((hmem_map c₂ ⟨y, Metric.ball_subset_closedBall hy⟩).mp hy₂))
      exists_of_circle := by
        intro ξ η hξη
        let ξ' : CirclePt := ⟨(φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1,
          (hbd_symm _).mp ξ.2⟩
        let η' : CirclePt := ⟨(φ.symm ⟨η.1, Metric.sphere_subset_closedBall η.2⟩).1,
          (hbd_symm _).mp η.2⟩
        have hne' : ξ' ≠ η' := fun h ↦ by
          have hval : (φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1 =
              (φ.symm ⟨η.1, Metric.sphere_subset_closedBall η.2⟩).1 :=
            congrArg (fun u : CirclePt ↦ u.1) h
          have h1 : φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩ =
              φ.symm ⟨η.1, Metric.sphere_subset_closedBall η.2⟩ := Subtype.ext hval
          exact hξη (Subtype.ext (congrArg (fun u : ClosedDiskPt ↦ u.1) (φ.symm.injective h1)))
        obtain ⟨c, hc, he⟩ := 𝒞.exists_of_circle hne'
        refine ⟨c.mapHomeomorph φ hbd, ⟨c, hc, rfl⟩, ?_⟩
        ext ζ
        rw [hmem_end, he]
        simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl (congrArg (fun u : ClosedDiskPt ↦ u.1) (φ.symm.injective (Subtype.ext h1)))
          · exact Or.inr (congrArg (fun u : ClosedDiskPt ↦ u.1) (φ.symm.injective (Subtype.ext h2)))
        · rintro (h1 | h2)
          · exact Or.inl (by simp [ξ', h1])
          · exact Or.inr (by simp [η', h2])
      unique_of_circle := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩ ξ η hξη he₁ he₂
        let ξ' : CirclePt := ⟨(φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1,
          (hbd_symm _).mp ξ.2⟩
        let η' : CirclePt := ⟨(φ.symm ⟨η.1, Metric.sphere_subset_closedBall η.2⟩).1,
          (hbd_symm _).mp η.2⟩
        have hne' : ξ' ≠ η' := fun h ↦ by
          have hval : (φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1 =
              (φ.symm ⟨η.1, Metric.sphere_subset_closedBall η.2⟩).1 :=
            congrArg (fun u : CirclePt ↦ u.1) h
          have h1 : φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩ =
              φ.symm ⟨η.1, Metric.sphere_subset_closedBall η.2⟩ := Subtype.ext hval
          exact hξη (Subtype.ext (congrArg (fun u : ClosedDiskPt ↦ u.1) (φ.symm.injective h1)))
        have hend_pull : ∀ c : ProperDiskCurve, (c.mapHomeomorph φ hbd).endpoints = {ξ, η} →
            c.endpoints = {ξ', η'} := by
          intro c hc
          ext ζ'
          let ζ : CirclePt := ⟨(φ ⟨ζ'.1, Metric.sphere_subset_closedBall ζ'.2⟩).1,
            (hbd _).mp ζ'.2⟩
          have hζ' : (⟨(φ.symm ⟨ζ.1, Metric.sphere_subset_closedBall ζ.2⟩).1,
              (hbd_symm _).mp ζ.2⟩ : CirclePt) = ζ' := Subtype.ext (by
            change (φ.symm ⟨ζ.1, Metric.sphere_subset_closedBall ζ.2⟩).1 = ζ'.1
            have : (⟨ζ.1, Metric.sphere_subset_closedBall ζ.2⟩ : ClosedDiskPt) =
                φ ⟨ζ'.1, Metric.sphere_subset_closedBall ζ'.2⟩ := Subtype.ext rfl
            rw [this, φ.symm_apply_apply])
          rw [← hζ', ← hmem_end c ζ, hc]
          simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]
          constructor
          · rintro (h1 | h2)
            · exact Or.inl (by simp [ξ', h1])
            · exact Or.inr (by simp [η', h2])
          · rintro (h1 | h2)
            · exact Or.inl
                (congrArg (fun u : ClosedDiskPt ↦ u.1) (φ.symm.injective (Subtype.ext h1)))
            · exact Or.inr
                (congrArg (fun u : ClosedDiskPt ↦ u.1) (φ.symm.injective (Subtype.ext h2)))
        exact himg_eq (𝒞.unique_of_circle hc₁ hc₂ hne' (hend_pull c₁ he₁) (hend_pull c₂ he₂))
      exists_of_disk_circle := by
        intro x ξ hx
        let x' : ClosedDiskPt := φ.symm ⟨x, Metric.ball_subset_closedBall hx⟩
        let ξ' : CirclePt := ⟨(φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1,
          (hbd_symm _).mp ξ.2⟩
        obtain ⟨c, hc, hxc, hξc⟩ :=
          𝒞.exists_of_disk_circle (ξ := ξ')
            ((hdisk_symm ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx)
        exact ⟨c.mapHomeomorph φ hbd, ⟨c, hc, rfl⟩,
          (hmem_map c ⟨x, Metric.ball_subset_closedBall hx⟩).mpr hxc,
          (hmem_end c ξ).mpr hξc⟩
      unique_of_disk_circle := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩ x ξ hx hx₁ hξ₁ hx₂ hξ₂
        let ξ' : CirclePt := ⟨(φ.symm ⟨ξ.1, Metric.sphere_subset_closedBall ξ.2⟩).1,
          (hbd_symm _).mp ξ.2⟩
        exact himg_eq (𝒞.unique_of_disk_circle hc₁ hc₂
          ((hdisk_symm ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx)
          ((hmem_map c₁ ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx₁)
          ((hmem_end c₁ ξ).mp hξ₁)
          ((hmem_map c₂ ⟨x, Metric.ball_subset_closedBall hx⟩).mp hx₂)
          ((hmem_end c₂ ξ).mp hξ₂)) }

end Papers.arxiv_2311_05968

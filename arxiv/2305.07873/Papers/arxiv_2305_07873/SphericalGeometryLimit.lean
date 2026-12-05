module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.SphericalGeometry

/-!
# Limiting Recovery of Theorems 5 and 6 from Lemmas 1 and 2 (Section 4)

Formalization of the limiting derivations in Section 4 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`),
recovering Theorems 5 and 6 directly from `lemma1_spherical_arc_sum` and
`lemma2_circumcircle_radius` as `a → b⁺` (`P₁(a) → P(θ, φ(θ))`).

## Main results

* `Papers.«arxiv-2305.07873».theorem5_and_6_from_lemmas1_and_2_limit` — limiting recovery of
  Theorems 5 and 6 from `lemma1_spherical_arc_sum` and `lemma2_circumcircle_radius`.

## Source correspondence

* Section 4 (`\label{sec4}`): limiting proofs of Theorems 5 and 6 via Lemmas 1 and 2.
-/

open scoped EuclideanGeometry Real
open Filter Topology Set

public section

namespace Papers.arxiv_2305_07873

private lemma sphericalPt_eq_meridian (θ φ : ℝ) :
    sphericalPt θ φ =
      Real.cos (Real.pi / 2 - φ) • equatorPt θ + Real.sin (Real.pi / 2 - φ) • northPoleB := by
  rw [sphericalPt_def, equatorPt_def, northPoleB_def]
  ext i; fin_cases i <;> simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm]

private lemma continuous_equatorPt : Continuous equatorPt := by
  have heq : equatorPt = fun α : ℝ ↦
      Real.cos α • equatorPt 0 + Real.sin α • equatorPt (Real.pi / 2) := by
    ext α i; rw [equatorPt_def, equatorPt_def, equatorPt_def]; fin_cases i <;> simp
  rw [heq]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma equatorPt_sub_eq (θ x : ℝ) :
    equatorPt (θ - x) = Real.cos x • equatorPt θ - Real.sin x • equatorPt (θ + Real.pi / 2) := by
  rw [equatorPt_def, equatorPt_def, equatorPt_def]; ext i
  fin_cases i <;>
    simp [Real.cos_sub, Real.sin_sub, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring

private lemma inner_northPoleB_equatorPt (α : ℝ) : inner ℝ northPoleB (equatorPt α) = 0 := by
  rw [northPoleB_def, equatorPt_def, inner_spacePt]; ring

/-- Any point `cos a • equatorPt α + sin a • northPoleB` lies on the unit sphere `S^2`. -/
theorem meridian_equatorPt_mem_sphere (α a : ℝ) :
    Real.cos a • equatorPt α + Real.sin a • northPoleB ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_unitSphere_iff]
  have hsq : ‖Real.cos a • equatorPt α + Real.sin a • northPoleB‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_equatorPt, norm_northPoleB, real_inner_comm northPoleB,
      inner_northPoleB_equatorPt]
    linear_combination Real.sin_sq_add_cos_sq a
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma tendsto_angle_of_ne_zero {F : Filter ℝ}
    {X Y : ℝ → EuclideanSpace ℝ (Fin 3)} {X₀ Y₀ : EuclideanSpace ℝ (Fin 3)}
    (hX : Tendsto X F (𝓝 X₀)) (hY : Tendsto Y F (𝓝 Y₀)) (hX0 : X₀ ≠ 0) (hY0 : Y₀ ≠ 0) :
    Tendsto (fun a ↦ InnerProductGeometry.angle (X a) (Y a)) F
      (𝓝 (InnerProductGeometry.angle X₀ Y₀)) := by
  have heq : (fun a ↦ InnerProductGeometry.angle (X a) (Y a)) =
      fun a ↦ Real.arccos (inner ℝ (X a) (Y a) / (‖X a‖ * ‖Y a‖)) := by
    ext a; rw [← InnerProductGeometry.cos_angle, Real.arccos_cos
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]
  have hlim0 : InnerProductGeometry.angle X₀ Y₀ =
      Real.arccos (inner ℝ X₀ Y₀ / (‖X₀‖ * ‖Y₀‖)) := by
    rw [← InnerProductGeometry.cos_angle, Real.arccos_cos
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]
  rw [heq, hlim0]
  exact (Real.continuous_arccos.tendsto _).comp ((hX.inner hY).div (hX.norm.mul hY.norm)
    (mul_ne_zero (norm_ne_zero_iff.mpr hX0) (norm_ne_zero_iff.mpr hY0)))

private lemma proj_ne_zero_of_abs_inner_lt_one {P X : EuclideanSpace ℝ (Fin 3)}
    (hX : ‖X‖ = 1) (hlt : |inner ℝ P X| < 1) (hP : ‖P‖ = 1) :
    X - inner ℝ P X • P ≠ 0 := by
  intro h0
  have h1 : ‖X‖ = ‖inner ℝ P X • P‖ := congrArg norm (sub_eq_zero.mp h0)
  rw [hX, norm_smul, Real.norm_eq_abs, hP, mul_one] at h1
  linarith

private lemma sphericalTangentT_eq_unit_dir (θ : ℝ) :
    equatorPt θ + Real.tanh θ • equatorPt (θ + Real.pi / 2) ≠ 0 ∧
    ‖equatorPt θ + Real.tanh θ • equatorPt (θ + Real.pi / 2)‖⁻¹ •
      (equatorPt θ + Real.tanh θ • equatorPt (θ + Real.pi / 2)) = sphericalTangentT θ := by
  set α := Real.arctan (Real.tanh θ)
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htanα : Real.tanh θ = Real.sin α / Real.cos α := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have htan_norm : ‖sphericalTangentT θ‖ = 1 :=
    mem_unitSphere_iff.mp (sphericalTangentT_mem_sphere θ)
  have hvec : equatorPt θ + Real.tanh θ • equatorPt (θ + Real.pi / 2) =
      (Real.cos α)⁻¹ • sphericalTangentT θ := by
    rw [show sphericalTangentT θ = equatorPt (θ + α) from rfl,
      equatorPt_def, equatorPt_def, equatorPt_def]
    ext i; fin_cases i
    · simp [htanα, Real.cos_add]; field_simp [hcosα_pos.ne']; ring
    · simp [htanα, Real.sin_add]; field_simp [hcosα_pos.ne']
    · simp
  have hne : equatorPt θ + Real.tanh θ • equatorPt (θ + Real.pi / 2) ≠ 0 := by
    rw [hvec]; intro h0; have hn := congrArg norm h0
    rw [norm_smul, htan_norm, mul_one, norm_zero, norm_eq_zero] at hn
    exact absurd hn (inv_ne_zero hcosα_pos.ne')
  refine ⟨hne, ?_⟩
  rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcosα_pos.le),
    htan_norm, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hcosα_pos.ne', one_smul]

private lemma meridian_cos_bounds {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2) :
    Real.cos a < Real.cos b ∧ 0 < Real.cos a ∧ 0 < Real.cos b ∧
      0 < 1 - Real.cos a * Real.cos b := by
  have hcos_lt : Real.cos a < Real.cos b :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hb0.le (by linarith [Real.pi_pos]) hba
  have hcosa : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha⟩
  have hcosb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], lt_trans hba ha⟩
  have hcosb1 : Real.cos b < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hb0
  exact ⟨hcos_lt, hcosa, hcosb, by nlinarith⟩

private lemma chord_coeff_algebra_aux {sa sb ca cb : ℝ}
    (hden : 1 - ca * cb ≠ 0) (hsb2 : sb ^ 2 = 1 - cb ^ 2) :
    sa * cb - sb * ca * (sa * sb / (1 - ca * cb)) = ((cb - ca) / (1 - ca * cb)) * sa := by
  have hden' : 1 - cb * ca ≠ 0 := by rw [mul_comm]; exact hden
  field_simp [hden, hden']; rw [hsb2]; ring

private lemma angle_cos_algebra_aux {sa sb ca cb : ℝ}
    (hcb : cb ≠ 0) (hdiff : cb - ca ≠ 0) (hden : 1 - ca * cb ≠ 0) (hsb2 : sb ^ 2 = 1 - cb ^ 2) :
    (sa - (sa * sb / (1 - ca * cb)) * sb) / (((cb - ca) / (1 - ca * cb)) * cb) = sa := by
  field_simp [hden, hdiff, hcb]; rw [hsb2]; ring

private lemma chord_eq_unit_dir {θ a b x : ℝ}
    (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2)
    (hcosx : Real.cos x = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b))
    (hsinx : Real.sin x = (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b)) :
    let Q := equatorPt θ
    let P₁ := Real.cos a • equatorPt (θ - x) + Real.sin a • northPoleB
    let P := Real.cos b • Q + Real.sin b • northPoleB
    sphericalChordEquatorIntersect P₁ P a b =
      ‖Real.sin a • Q + (Real.sin b * Real.cos a) • equatorPt (θ + Real.pi / 2)‖⁻¹ •
        (Real.sin a • Q + (Real.sin b * Real.cos a) • equatorPt (θ + Real.pi / 2)) := by
  intro Q P₁ P
  obtain ⟨hcos_lt, _, _, hden⟩ := meridian_cos_bounds hb0 hba ha
  set s := (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b)
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hcos_lt) hden
  set W := Real.sin a • Q + (Real.sin b * Real.cos a) • equatorPt (θ + Real.pi / 2)
  have hV_eq : Real.sin a • P - Real.sin b • P₁ = s • W := by
    have h1 : Real.sin a • P - Real.sin b • P₁ =
        (Real.sin a * Real.cos b - Real.sin b * Real.cos a * Real.cos x) • Q +
          (Real.sin b * Real.cos a * Real.sin x) • equatorPt (θ + Real.pi / 2) := by
      dsimp only [P, P₁]; rw [equatorPt_sub_eq θ x]; module
    have hc1 : Real.sin a * Real.cos b - Real.sin b * Real.cos a * Real.cos x = s * Real.sin a := by
      rw [hcosx]
      exact chord_coeff_algebra_aux hden.ne' (by linear_combination Real.sin_sq_add_cos_sq b)
    have hc2 : Real.sin b * Real.cos a * Real.sin x = s * (Real.sin b * Real.cos a) := by
      rw [hsinx]; dsimp only [s]; ring
    rw [h1, hc1, hc2, smul_add, smul_smul, smul_smul]
  rw [sphericalChordEquatorIntersect_def, hV_eq, norm_smul, Real.norm_of_nonneg hs_pos.le,
    mul_inv, smul_smul, show s⁻¹ * ‖W‖⁻¹ * s = ‖W‖⁻¹ by field_simp [hs_pos.ne']]

private lemma chord_sphericalAngle_eq {θ a b x : ℝ}
    (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2) (hx0 : 0 < x) (hxpi2 : x < Real.pi / 2)
    (hcosx : Real.cos x = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b))
    (hsinx : Real.sin x = (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b))
    (hP₁_sph : Real.cos a • equatorPt (θ - x) + Real.sin a • northPoleB ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hP_sph : sphericalPt θ (Real.pi / 2 - b) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    InnerProductGeometry.sphericalAngle
      ⟨Real.cos a • equatorPt (θ - x) + Real.sin a • northPoleB, hP₁_sph⟩
      ⟨sphericalPt θ (Real.pi / 2 - b), hP_sph⟩
      ⟨northPoleB, northPoleB_mem_sphere⟩ = Real.pi / 2 - a := by
  set P₁ := Real.cos a • equatorPt (θ - x) + Real.sin a • northPoleB
  set P := sphericalPt θ (Real.pi / 2 - b)
  obtain ⟨hcos_lt, _, hcosb_pos, hden⟩ := meridian_cos_bounds hb0 hba ha
  have hP_eq : P = Real.cos b • equatorPt θ + Real.sin b • northPoleB := by
    dsimp only [P]; rw [sphericalPt_eq_meridian, show Real.pi / 2 - (Real.pi / 2 - b) = b by ring]
  have hQ₁Q_in : inner ℝ (equatorPt (θ - x)) (equatorPt θ) = Real.cos x := by
    rw [equatorPt_def, equatorPt_def, inner_spacePt, ← Real.cos_sub,
      show θ - x - θ = -x by ring, Real.cos_neg]; ring
  have hPP₁_in : inner ℝ P P₁ = Real.cos x := by
    rw [real_inner_comm, hP_eq]; dsimp only [P₁]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_northPoleB, real_inner_comm northPoleB,
      inner_northPoleB_equatorPt, hQ₁Q_in]
    rw [hcosx]
    apply mul_right_cancel₀ hden.ne'
    simp only [add_mul, mul_assoc, div_eq_mul_inv, inv_mul_cancel₀ hden.ne', mul_one]; ring
  have hPP₁ : sphericalDist P P₁ = x :=
    sphericalDist_eq_of_cos_eq (mem_unitSphere_iff.mp hP_sph) (mem_unitSphere_iff.mp hP₁_sph)
      hx0.le (by linarith [Real.pi_pos, hxpi2]) hPP₁_in
  have hPB : sphericalDist P northPoleB = Real.pi / 2 - b := by
    rw [sphericalDist_def, InnerProductGeometry.angle_comm, ← sphericalDist_def]
    exact sphericalDist_northPoleB_sphericalPt θ (by linarith [lt_trans hba ha])
      (by linarith [Real.pi_pos])
  have hP₁B_in : inner ℝ P₁ northPoleB = Real.sin a := by
    dsimp only [P₁]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_northPoleB]
    rw [real_inner_comm, inner_northPoleB_equatorPt]; ring
  have hPB_in : inner ℝ P northPoleB = Real.sin b := by
    rw [hP_eq]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_northPoleB]
    rw [real_inner_comm, inner_northPoleB_equatorPt]; ring
  refine sphericalAngle_eq_of_cos_eq
    (by rw [hPP₁]; exact Real.sin_pos_of_mem_Ioo ⟨hx0, by linarith [Real.pi_pos]⟩)
    (by rw [hPB, Real.sin_pi_div_two_sub]; exact hcosb_pos)
    (by linarith) (by linarith [Real.pi_pos]) ?_
  rw [hPP₁, hPB, Real.sin_pi_div_two_sub, hP₁B_in, hPP₁_in, hPB_in, hcosx, hsinx,
    Real.cos_pi_div_two_sub]
  exact angle_cos_algebra_aux hcosb_pos.ne' (sub_pos.mpr hcos_lt).ne' hden.ne'
    (by linear_combination Real.sin_sq_add_cos_sq b)

private lemma chord_proj_eq {P₁ P : EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hP : ‖P‖ = 1) (hsinb : 0 < Real.sin b)
    (hT_norm : ‖sphericalChordEquatorIntersect P₁ P a b‖ = 1) :
    ∃ r : ℝ, 0 < r ∧
      sphericalChordEquatorIntersect P₁ P a b -
          inner ℝ P (sphericalChordEquatorIntersect P₁ P a b) • P =
        (-r) • (P₁ - inner ℝ P P₁ • P) := by
  set V := Real.sin a • P - Real.sin b • P₁
  have hV_ne : ‖V‖ ≠ 0 := by
    intro h0
    have hT0 : sphericalChordEquatorIntersect P₁ P a b = 0 := by
      rw [sphericalChordEquatorIntersect_def]
      change ‖V‖⁻¹ • V = 0
      rw [h0, inv_zero, zero_smul]
    rw [hT0, norm_zero] at hT_norm
    exact zero_ne_one hT_norm
  have hc_pos : 0 < ‖V‖⁻¹ := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg V) hV_ne.symm)
  refine ⟨‖V‖⁻¹ * Real.sin b, mul_pos hc_pos hsinb, ?_⟩
  have hPP : inner ℝ P P = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
  rw [sphericalChordEquatorIntersect_def]
  change ‖V‖⁻¹ • V - inner ℝ P (‖V‖⁻¹ • V) • P = _
  dsimp only [V]
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, hPP]
  module

private lemma equator_proj_eq {P Q : EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (hP : ‖P‖ = 1) (hcosb : Real.cos b ≠ 0)
    (hP_eq : P = Real.cos b • Q + Real.sin b • northPoleB) :
    Q - inner ℝ P Q • P =
      (-Real.tan b) • (northPoleB - inner ℝ P northPoleB • P) := by
  have hQ_eq : Q = (Real.cos b)⁻¹ • P - Real.tan b • northPoleB := by
    rw [hP_eq, smul_add, smul_smul, inv_mul_cancel₀ hcosb, one_smul, smul_smul,
      Real.tan_eq_sin_div_cos, div_eq_inv_mul]
    module
  have hPP : inner ℝ P P = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
  conv_lhs => rw [hQ_eq]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, hPP]
  module

private lemma sphericalAngle_chord_eq
    {P₁ P Q T : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}
    (hb0 : 0 < b) (hb_lt : b < Real.pi / 2)
    (hP_eq : (P : EuclideanSpace ℝ (Fin 3)) =
      Real.cos b • (Q : EuclideanSpace ℝ (Fin 3)) + Real.sin b • northPoleB)
    (hT_eq : (T : EuclideanSpace ℝ (Fin 3)) =
      sphericalChordEquatorIntersect (P₁ : EuclideanSpace ℝ (Fin 3))
        (P : EuclideanSpace ℝ (Fin 3)) a b) :
    InnerProductGeometry.sphericalAngle ⟨northPoleB, northPoleB_mem_sphere⟩ P T =
      Real.pi - InnerProductGeometry.sphericalAngle P₁ P
        ⟨northPoleB, northPoleB_mem_sphere⟩ ∧
    InnerProductGeometry.sphericalAngle Q P T =
      InnerProductGeometry.sphericalAngle P₁ P ⟨northPoleB, northPoleB_mem_sphere⟩ := by
  have hP_norm : ‖(P : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_unitSphere_iff.mp P.2
  have hT_norm : ‖(T : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_unitSphere_iff.mp T.2
  have hsinb_pos : 0 < Real.sin b := Real.sin_pos_of_mem_Ioo ⟨hb0, by linarith [Real.pi_pos]⟩
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
  have htanb_pos : 0 < Real.tan b := Real.tan_pos_of_pos_of_lt_pi_div_two hb0 hb_lt
  obtain ⟨r, hr_pos, hprojT⟩ := chord_proj_eq hP_norm hsinb_pos (hT_eq ▸ hT_norm)
  have hprojQ := equator_proj_eq hP_norm hcosb_pos.ne' hP_eq
  rw [← hT_eq] at hprojT
  refine ⟨?_, ?_⟩
  · rw [InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.sphericalAngle_def]
    dsimp only
    rw [hprojT, InnerProductGeometry.angle_smul_right_of_neg _ _ (neg_lt_zero.mpr hr_pos),
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_comm]
  · rw [InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.sphericalAngle_def]
    dsimp only
    rw [hprojQ, hprojT,
      InnerProductGeometry.angle_smul_left_of_neg _ _ (neg_lt_zero.mpr htanb_pos),
      InnerProductGeometry.angle_smul_right_of_neg _ _ (neg_lt_zero.mpr hr_pos),
      InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]

private lemma tendsto_sphericalAngle_right
    {b : ℝ} {P X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {T₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {T_of_a : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT_lim : Tendsto T_of_a (nhdsWithin b (Ioi b)) (𝓝 (T₀ : EuclideanSpace ℝ (Fin 3))))
    (hb_lt : b < Real.pi / 2)
    (hX_ne : (X : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (P : EuclideanSpace ℝ (Fin 3)) (X : EuclideanSpace ℝ (Fin 3)) •
        (P : EuclideanSpace ℝ (Fin 3)) ≠ 0)
    (hT₀_ne : (T₀ : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (P : EuclideanSpace ℝ (Fin 3)) (T₀ : EuclideanSpace ℝ (Fin 3)) •
        (P : EuclideanSpace ℝ (Fin 3)) ≠ 0)
    (T_sph : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hT_eq : ∀ a ∈ Ioo b (Real.pi / 2), (T_sph a : EuclideanSpace ℝ (Fin 3)) = T_of_a a) :
    Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle X P (T_sph a))
      (nhdsWithin b (Ioi b)) (𝓝 (InnerProductGeometry.sphericalAngle X P T₀)) := by
  have hT_sph_lim : Tendsto (fun a : ℝ ↦ (T_sph a : EuclideanSpace ℝ (Fin 3)))
      (nhdsWithin b (Ioi b)) (𝓝 (T₀ : EuclideanSpace ℝ (Fin 3))) :=
    hT_lim.congr' (by filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha; exact (hT_eq a ha).symm)
  have hprojT : Tendsto (fun a : ℝ ↦ (T_sph a : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (P : EuclideanSpace ℝ (Fin 3)) (T_sph a : EuclideanSpace ℝ (Fin 3)) •
        (P : EuclideanSpace ℝ (Fin 3)))
      (nhdsWithin b (Ioi b))
      (𝓝 ((T₀ : EuclideanSpace ℝ (Fin 3)) -
        inner ℝ (P : EuclideanSpace ℝ (Fin 3)) (T₀ : EuclideanSpace ℝ (Fin 3)) •
          (P : EuclideanSpace ℝ (Fin 3)))) :=
    hT_sph_lim.sub ((tendsto_const_nhds.inner hT_sph_lim).smul tendsto_const_nhds)
  simp only [InnerProductGeometry.sphericalAngle_def]
  exact tendsto_angle_of_ne_zero tendsto_const_nhds hprojT hX_ne hT₀_ne

/-- **Limiting recovery of Theorems 5 and 6 (Section 4)**: Along `b = π / 2 - φ(θ)`, as `a → b⁺`
(`P₁(a) → P` with `\widehat{P₁ P} = \widehat{Q₁ Q} = x(a) → 0⁺`), `lemma1_spherical_arc_sum` and
`lemma2_circumcircle_radius` applied to `(B, Q₁(a), Q, a, b)` yield the finite-secant identities
and converge to Theorem 5 and Theorem 6. -/
theorem theorem5_and_6_from_lemmas1_and_2_limit {θ : ℝ} (hθ : 0 < θ) :
    let φ := Real.gudermannian θ
    let b := Real.pi / 2 - φ
    let P := sphericalPt θ φ
    let Q := equatorPt θ
    ∃ (x_of_a : ℝ → ℝ) (C_of_a : ℝ → EuclideanSpace ℝ (Fin 3)) (R_of_a : ℝ → ℝ),
      let Q₁ := fun a : ℝ ↦ equatorPt (θ - x_of_a a)
      let P₁ := fun a : ℝ ↦ Real.cos a • Q₁ a + Real.sin a • northPoleB
      let T_of_a := fun a : ℝ ↦ sphericalChordEquatorIntersect (P₁ a) P a b
      (∀ a ∈ Ioo b (Real.pi / 2),
        x_of_a a ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
        Real.cos (x_of_a a) = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b) ∧
        T_of_a a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        inner ℝ northPoleB (T_of_a a) = 0 ∧
        T_of_a a ∈ Submodule.span ℝ {P₁ a, P} ∧
        sphericalDist (P₁ a) (T_of_a a) + sphericalDist (T_of_a a) Q = Real.pi / 2 ∧
        sphericalDist P (T_of_a a) + sphericalDist (T_of_a a) (Q₁ a) = Real.pi / 2 ∧
        IsSphericalSmallCircle (C_of_a a) (R_of_a a) ∧
        MemSphericalSmallCircle (C_of_a a) (R_of_a a) northPoleB ∧
        MemSphericalSmallCircle (C_of_a a) (R_of_a a) (P₁ a) ∧
        MemSphericalSmallCircle (C_of_a a) (R_of_a a) P ∧
        Real.tan (R_of_a a) ^ 2 = (1 / 4 : ℝ) * (Real.cos (x_of_a a / 2))⁻¹ ^ 2 *
          (Real.cos ((Real.pi / 2 - a) / 2))⁻¹ ^ 2 *
          (Real.cos ((Real.pi / 2 - b) / 2))⁻¹ ^ 2 ∧
        InnerProductGeometry.sphericalAngle
          ⟨P₁ a, meridian_equatorPt_mem_sphere (θ - x_of_a a) a⟩
          ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨northPoleB, northPoleB_mem_sphere⟩ = Real.pi / 2 - a) ∧
      Tendsto x_of_a (nhdsWithin b (Ioi b)) (𝓝 0) ∧
      Tendsto Q₁ (nhdsWithin b (Ioi b)) (𝓝 Q) ∧ Tendsto P₁ (nhdsWithin b (Ioi b)) (𝓝 P) ∧
      Tendsto T_of_a (nhdsWithin b (Ioi b)) (𝓝 (sphericalTangentT θ)) ∧
      (Tendsto (fun a : ℝ ↦ sphericalDist P (T_of_a a) + sphericalDist (T_of_a a) (Q₁ a))
          (nhdsWithin b (Ioi b))
          (𝓝 (sphericalDist P (sphericalTangentT θ) + sphericalDist (sphericalTangentT θ) Q)) ∧
        sphericalDist P (sphericalTangentT θ) + sphericalDist (sphericalTangentT θ) Q =
          Real.pi / 2) ∧
      (Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
            ⟨P₁ a, meridian_equatorPt_mem_sphere (θ - x_of_a a) a⟩
            ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨northPoleB, northPoleB_mem_sphere⟩)
          (nhdsWithin b (Ioi b)) (𝓝 (sphericalDist northPoleB P)) ∧
        sphericalDist northPoleB P = InnerProductGeometry.sphericalAngle
          ⟨Q, equatorPt_mem_sphere θ⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩
          ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩) ∧
      ((∀ T_sph : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (∀ a ∈ Ioo b (Real.pi / 2), (T_sph a : EuclideanSpace ℝ (Fin 3)) = T_of_a a) →
          Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
              ⟨northPoleB, northPoleB_mem_sphere⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩ (T_sph a))
            (nhdsWithin b (Ioi b))
            (𝓝 (InnerProductGeometry.sphericalAngle ⟨northPoleB, northPoleB_mem_sphere⟩
              ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨sphericalTangentT θ,
                sphericalTangentT_mem_sphere θ⟩))) ∧
        InnerProductGeometry.sphericalAngle ⟨northPoleB, northPoleB_mem_sphere⟩
          ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ =
            sphericalDist P Q + Real.pi / 2) ∧
      Tendsto (fun a : ℝ ↦ Real.tan (R_of_a a) ^ 2) (nhdsWithin b (Ioi b))
        (𝓝 ((1 / 4 : ℝ) * (Real.cos (sphericalDist northPoleB P / 2))⁻¹ ^ 4)) ∧
      (∀ T_sph : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∀ a ∈ Ioo b (Real.pi / 2), (T_sph a : EuclideanSpace ℝ (Fin 3)) = T_of_a a) →
        Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
            ⟨Q, equatorPt_mem_sphere θ⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩ (T_sph a))
          (nhdsWithin b (Ioi b))
          (𝓝 (InnerProductGeometry.sphericalAngle ⟨Q, equatorPt_mem_sphere θ⟩
            ⟨P, sphericalPt_mem_sphere θ φ⟩
            ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩))) ∧
      Tendsto R_of_a (nhdsWithin b (Ioi b))
        (𝓝 (Real.arctan (Real.sqrt ((1 / 4 : ℝ) *
          (Real.cos (sphericalDist northPoleB P / 2))⁻¹ ^ 4)))) := by
  intro φ b P Q
  have hφ_pos : 0 < φ := gudermannian_pos hθ
  have hφ_lt : φ < Real.pi / 2 := Real.gudermannian_lt_pi_div_two θ
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hb_lt : b < Real.pi / 2 := by dsimp [b]; linarith
  have hP_eq : P = Real.cos b • Q + Real.sin b • northPoleB := by
    dsimp only [P, Q, b]; rw [sphericalPt_eq_meridian]
  choose x_raw hx_mem hx_cos hx_sin using
    fun a (ha : a ∈ Ioo b (Real.pi / 2)) ↦ lemma1_exists_arc_angle hb0 ha.1 ha.2
  let x_of_a : ℝ → ℝ := fun a ↦ if ha : a ∈ Ioo b (Real.pi / 2) then x_raw a ha else 0
  have hx_spec : ∀ a ∈ Ioo b (Real.pi / 2),
      x_of_a a ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      Real.cos (x_of_a a) = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b) ∧
      Real.sin (x_of_a a) = (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b) := by
    intro a ha; simp only [x_of_a, ha, ↓reduceDIte]; exact ⟨hx_mem a ha, hx_cos a ha, hx_sin a ha⟩
  let Q₁ := fun a : ℝ ↦ equatorPt (θ - x_of_a a)
  let P₁ := fun a : ℝ ↦ Real.cos a • Q₁ a + Real.sin a • northPoleB
  let T_of_a := fun a : ℝ ↦ sphericalChordEquatorIntersect (P₁ a) P a b
  have hlemma12 : ∀ a (_ : a ∈ Ioo b (Real.pi / 2)),
      T_of_a a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      inner ℝ northPoleB (T_of_a a) = 0 ∧ T_of_a a ∈ Submodule.span ℝ {P₁ a, P} ∧
      sphericalDist (P₁ a) (T_of_a a) + sphericalDist (T_of_a a) Q = Real.pi / 2 ∧
      sphericalDist P (T_of_a a) + sphericalDist (T_of_a a) (Q₁ a) = Real.pi / 2 ∧
      ∃ C R, IsSphericalSmallCircle C R ∧ MemSphericalSmallCircle C R northPoleB ∧
        MemSphericalSmallCircle C R (P₁ a) ∧ MemSphericalSmallCircle C R P ∧
        Real.tan R ^ 2 = (1 / 4 : ℝ) * (Real.cos (x_of_a a / 2))⁻¹ ^ 2 *
          (Real.cos ((Real.pi / 2 - a) / 2))⁻¹ ^ 2 *
          (Real.cos ((Real.pi / 2 - b) / 2))⁻¹ ^ 2 := by
    intro a ha; obtain ⟨hx_Ioo, hcosx, _⟩ := hx_spec a ha
    obtain ⟨_, _, _, hden⟩ := meridian_cos_bounds hb0 ha.1 ha.2
    have hang_Q : InnerProductGeometry.angle (Q₁ a) Q = x_of_a a := by
      refine sphericalDist_eq_of_cos_eq (norm_equatorPt _) (norm_equatorPt _)
        hx_Ioo.1.le (by linarith [Real.pi_pos, hx_Ioo.2]) ?_
      rw [equatorPt_def, equatorPt_def, inner_spacePt, ← Real.cos_sub,
        show θ - x_of_a a - θ = -(x_of_a a) by ring, Real.cos_neg]; ring
    have hdist_eq : InnerProductGeometry.angle (P₁ a) P = InnerProductGeometry.angle (Q₁ a) Q := by
      rw [hang_Q]
      refine sphericalDist_eq_of_cos_eq (mem_unitSphere_iff.mp (meridian_equatorPt_mem_sphere _ a))
        (mem_unitSphere_iff.mp (sphericalPt_mem_sphere θ φ))
        hx_Ioo.1.le (by linarith [Real.pi_pos, hx_Ioo.2]) ?_
      rw [show sphericalPt θ φ = Real.cos b • Q + Real.sin b • northPoleB from hP_eq,
        inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_northPoleB, real_inner_comm northPoleB,
        inner_northPoleB_equatorPt]
      rw [show Q = equatorPt θ from rfl, inner_northPoleB_equatorPt]
      rw [show inner ℝ (Q₁ a) (equatorPt θ) = Real.cos (x_of_a a) from by
        rw [← cos_sphericalDist_of_unit (norm_equatorPt _) (norm_equatorPt _),
          sphericalDist_def, hang_Q], hcosx]
      apply mul_right_cancel₀ hden.ne'
      simp only [add_mul, mul_assoc, div_eq_mul_inv, inv_mul_cancel₀ hden.ne', mul_one]; ring
    have hdist_eq' : InnerProductGeometry.angle (Real.cos a • Q₁ a + Real.sin a • northPoleB)
        (Real.cos b • Q + Real.sin b • northPoleB) = InnerProductGeometry.angle (Q₁ a) Q := by
      rw [← hP_eq]; exact hdist_eq
    have hL1 := lemma1_spherical_arc_sum northPoleB_mem_sphere (equatorPt_mem_sphere _)
      (equatorPt_mem_sphere _) (inner_northPoleB_equatorPt _) (inner_northPoleB_equatorPt _)
      (by rw [hang_Q]; exact hx_Ioo.1) (by rw [hang_Q]; exact hx_Ioo.2) hb0 ha.1 ha.2 hdist_eq'
    have hL2 := lemma2_circumcircle_radius northPoleB_mem_sphere (equatorPt_mem_sphere _)
      (equatorPt_mem_sphere _) (inner_northPoleB_equatorPt _) (inner_northPoleB_equatorPt _)
      (by rw [hang_Q]; exact hx_Ioo.1) (by rw [hang_Q]; exact hx_Ioo.2) hb0 ha.1 ha.2 hdist_eq'
    rw [← hP_eq] at hL1 hL2
    obtain ⟨hTsph, hBT, hTspan, hsum1, hsum2⟩ := hL1
    obtain ⟨huniq, C, R, hSC, hCB, hCP₁, hCP⟩ := hL2
    have hBP₁ : InnerProductGeometry.angle northPoleB (P₁ a) = Real.pi / 2 - a := by
      refine sphericalDist_eq_of_cos_eq norm_northPoleB
        (mem_unitSphere_iff.mp (meridian_equatorPt_mem_sphere _ a))
        (by linarith [ha.2]) (by linarith [lt_trans hb0 ha.1, Real.pi_pos]) ?_
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_northPoleB, inner_northPoleB_equatorPt,
        Real.cos_pi_div_two_sub]; ring
    have hBP : InnerProductGeometry.angle northPoleB P = Real.pi / 2 - b := by
      have h := sphericalDist_northPoleB_sphericalPt θ hφ_pos.le (by linarith [Real.pi_pos])
      change sphericalDist northPoleB P = φ at h; rw [← sphericalDist_def, h]; dsimp only [b]; ring
    have htanR := huniq C R hSC hCB hCP₁ hCP
    rw [hdist_eq, hang_Q, hBP₁, hBP] at htanR
    exact ⟨hTsph, hBT, hTspan, hsum1, hsum2, C, R, hSC, hCB, hCP₁, hCP, htanR⟩
  choose C_raw R_raw hSC_raw hCB_raw hCP₁_raw hCP_raw htan_raw using
    fun a (ha : a ∈ Ioo b (Real.pi / 2)) ↦ (hlemma12 a ha).2.2.2.2.2
  let C_of_a : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a ↦ if ha : a ∈ Ioo b (Real.pi / 2) then C_raw a ha else northPoleB
  let R_of_a : ℝ → ℝ := fun a ↦ if ha : a ∈ Ioo b (Real.pi / 2) then R_raw a ha else 0
  have hcos_lim : Tendsto (fun a : ℝ ↦ Real.cos (x_of_a a)) (nhdsWithin b (Ioi b)) (𝓝 1) := by
    have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
    have hcosb_lt1 : Real.cos b < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hb0
    have hden_b : 1 - Real.cos b ^ 2 ≠ 0 := by nlinarith
    have ht : Tendsto (fun a : ℝ ↦ Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b))
        (nhdsWithin b (Ioi b)) (𝓝 (Real.sin b * Real.sin b / (1 - Real.cos b * Real.cos b))) :=
      ((Real.continuous_sin.continuousAt.mul continuousAt_const).div
        (continuousAt_const.sub (Real.continuous_cos.continuousAt.mul continuousAt_const))
        (by simpa [sq] using hden_b)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b))
    rw [show Real.sin b * Real.sin b / (1 - Real.cos b * Real.cos b) = 1 from by
      rw [show Real.sin b * Real.sin b / (1 - Real.cos b * Real.cos b) =
        Real.sin b ^ 2 / (1 - Real.cos b ^ 2) by ring, div_eq_iff hden_b]
      linear_combination Real.sin_sq_add_cos_sq b] at ht
    exact ht.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
      exact (hx_spec a ha).2.1.symm)
  have hx_lim : Tendsto x_of_a (nhdsWithin b (Ioi b)) (𝓝 0) := by
    have harccos := (Real.continuous_arccos.tendsto 1).comp hcos_lim
    rw [Real.arccos_one] at harccos
    exact harccos.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
      exact Real.arccos_cos (hx_spec a ha).1.1.le (by linarith [(hx_spec a ha).1.2, Real.pi_pos]))
  have hQ₁_lim : Tendsto Q₁ (nhdsWithin b (Ioi b)) (𝓝 Q) :=
    (continuous_equatorPt.tendsto θ).comp (by simpa using tendsto_const_nhds.sub hx_lim)
  have hP₁_lim : Tendsto P₁ (nhdsWithin b (Ioi b)) (𝓝 P) := by
    rw [hP_eq]
    exact ((Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
      hQ₁_lim).add ((Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
        tendsto_const_nhds)
  have hT_lim : Tendsto T_of_a (nhdsWithin b (Ioi b)) (𝓝 (sphericalTangentT θ)) := by
    set W := fun a : ℝ ↦ Real.sin a • Q + (Real.sin b * Real.cos a) • equatorPt (θ + Real.pi / 2)
    have hsinb_pos : 0 < Real.sin b := Real.sin_pos_of_mem_Ioo ⟨hb0, by linarith [Real.pi_pos]⟩
    have hWb_eq : W b = Real.sin b • (Q + Real.tanh θ • equatorPt (θ + Real.pi / 2)) := by
      dsimp only [W, b]; rw [Real.cos_pi_div_two_sub, Real.sin_gudermannian θ, smul_add, smul_smul]
    obtain ⟨hne_tan, htan_dir⟩ := sphericalTangentT_eq_unit_dir θ
    have hWb_ne : W b ≠ 0 := by rw [hWb_eq]; exact smul_ne_zero hsinb_pos.ne' hne_tan
    have hWb_dir : ‖W b‖⁻¹ • W b = sphericalTangentT θ := by
      rw [hWb_eq, norm_smul, Real.norm_of_nonneg hsinb_pos.le, mul_inv, smul_smul,
        show (Real.sin b)⁻¹ * ‖Q + Real.tanh θ • equatorPt (θ + Real.pi / 2)‖⁻¹ * Real.sin b =
          ‖Q + Real.tanh θ • equatorPt (θ + Real.pi / 2)‖⁻¹ by field_simp [hsinb_pos.ne']]
      exact htan_dir
    have hW_cont : Continuous W := (Real.continuous_sin.smul continuous_const).add
      ((continuous_const.mul Real.continuous_cos).smul continuous_const)
    have hdir_cont : ContinuousAt (fun a : ℝ ↦ ‖W a‖⁻¹ • W a) b :=
      (hW_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hWb_ne)).smul hW_cont.continuousAt
    have hdir_lim : Tendsto (fun a : ℝ ↦ ‖W a‖⁻¹ • W a)
        (nhdsWithin b (Ioi b)) (𝓝 (sphericalTangentT θ)) := by
      rw [← hWb_dir]; exact hdir_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine hdir_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
    obtain ⟨_, hcosx, hsinx⟩ := hx_spec a ha
    dsimp only [W, T_of_a]; rw [hP_eq]; exact (chord_eq_unit_dir hb0 ha.1 ha.2 hcosx hsinx).symm
  have hBP : sphericalDist northPoleB P = φ :=
    sphericalDist_northPoleB_sphericalPt θ hφ_pos.le (by linarith [Real.pi_pos])
  have hrad_lim : Tendsto (fun a : ℝ ↦ Real.tan (R_of_a a) ^ 2) (nhdsWithin b (Ioi b))
      (𝓝 ((1 / 4 : ℝ) * (Real.cos (sphericalDist northPoleB P / 2))⁻¹ ^ 4)) := by
    have hcos_hb : Real.cos ((Real.pi / 2 - b) / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have ht1 := (((Real.continuous_cos.tendsto (0 / 2)).comp (hx_lim.div_const 2)).inv₀
      (by simp)).pow 2
    have ht2 : Tendsto (fun a : ℝ ↦ (Real.cos ((Real.pi / 2 - a) / 2))⁻¹ ^ 2)
        (nhdsWithin b (Ioi b)) (𝓝 ((Real.cos ((Real.pi / 2 - b) / 2))⁻¹ ^ 2)) :=
      ((((Real.continuous_cos.continuousAt.comp ((continuousAt_const.sub continuousAt_id).div_const
        2)).inv₀ hcos_hb).pow 2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b)))
    have hprod := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
      (ht1.mul (ht2.mul (tendsto_const_nhds (x := (Real.cos ((Real.pi / 2 - b) / 2))⁻¹ ^ 2))))
    rw [show (1 / 4 : ℝ) * ((Real.cos (0 / 2))⁻¹ ^ 2 * ((Real.cos ((Real.pi / 2 - b) / 2))⁻¹ ^ 2 *
        (Real.cos ((Real.pi / 2 - b) / 2))⁻¹ ^ 2)) =
      (1 / 4 : ℝ) * (Real.cos (sphericalDist northPoleB P / 2))⁻¹ ^ 4 by
        rw [hBP, show Real.pi / 2 - b = φ by dsimp [b]; ring]
        simp only [zero_div, Real.cos_zero, inv_one, one_pow, one_mul]; ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
    simp only [R_of_a, ha, ↓reduceDIte]; rw [htan_raw a ha]; simp only [Function.comp_apply]; ring
  have hang_eq : ∀ a ∈ Ioo b (Real.pi / 2), InnerProductGeometry.sphericalAngle
      ⟨P₁ a, meridian_equatorPt_mem_sphere (θ - x_of_a a) a⟩
      ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨northPoleB, northPoleB_mem_sphere⟩ = Real.pi / 2 - a := by
    intro a ha; obtain ⟨hx_Ioo, hcosx, hsinx⟩ := hx_spec a ha
    have h := chord_sphericalAngle_eq hb0 ha.1 ha.2 hx_Ioo.1 hx_Ioo.2 hcosx hsinx
      (meridian_equatorPt_mem_sphere (θ - x_of_a a) a)
      (by rw [show Real.pi / 2 - b = φ by dsimp [b]; ring]; exact sphericalPt_mem_sphere θ φ)
    have hPb : P = sphericalPt θ (Real.pi / 2 - b) := by
      dsimp only [P, b]; rw [show Real.pi / 2 - (Real.pi / 2 - φ) = φ by ring]
    convert h using 2; simp only [hPb]
  have hsum_lim : Tendsto
      (fun a : ℝ ↦ sphericalDist P (T_of_a a) + sphericalDist (T_of_a a) (Q₁ a))
      (nhdsWithin b (Ioi b))
      (𝓝 (sphericalDist P (sphericalTangentT θ) + sphericalDist (sphericalTangentT θ) Q)) := by
    have hP_ne : P ≠ 0 := norm_ne_zero_iff.mp
      (by rw [show P = sphericalPt θ φ from rfl, norm_sphericalPt]; exact one_ne_zero)
    have hT_ne : sphericalTangentT θ ≠ 0 := norm_ne_zero_iff.mp
      (by rw [show sphericalTangentT θ = equatorPt _ from rfl, norm_equatorPt]; exact one_ne_zero)
    have hQ_ne : Q ≠ 0 := norm_ne_zero_iff.mp
      (by rw [show Q = equatorPt θ from rfl, norm_equatorPt]; exact one_ne_zero)
    exact (tendsto_angle_of_ne_zero tendsto_const_nhds hT_lim hP_ne hT_ne).add
      (tendsto_angle_of_ne_zero hT_lim hQ₁_lim hT_ne hQ_ne)
  have hsum_eq : sphericalDist P (sphericalTangentT θ) + sphericalDist (sphericalTangentT θ) Q =
      Real.pi / 2 := by
    have hconst_lim : Tendsto
        (fun a : ℝ ↦ sphericalDist P (T_of_a a) + sphericalDist (T_of_a a) (Q₁ a))
        (nhdsWithin b (Ioi b)) (𝓝 (Real.pi / 2)) :=
      (tendsto_const_nhds (x := Real.pi / 2)).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
        exact (hlemma12 a ha).2.2.2.2.1.symm)
    exact tendsto_nhds_unique hsum_lim hconst_lim
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
  have hcosb_lt1 : Real.cos b < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hb0
  have hB_proj_ne : northPoleB - inner ℝ P northPoleB • P ≠ 0 := by
    have hQB : inner ℝ Q northPoleB = 0 := by
      rw [real_inner_comm]; exact inner_northPoleB_equatorPt θ
    have hin : inner ℝ P northPoleB = Real.sin b := by
      rw [hP_eq, inner_add_left]
      simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_northPoleB, hQB]
      ring
    have hsin_lt1 : Real.sin b < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hb_lt
    have hsin_pos : 0 < Real.sin b := Real.sin_pos_of_mem_Ioo ⟨hb0, by linarith [Real.pi_pos]⟩
    exact proj_ne_zero_of_abs_inner_lt_one norm_northPoleB
      (by rw [hin, abs_of_pos hsin_pos]; exact hsin_lt1) (norm_sphericalPt θ φ)
  have hQ_proj_ne : Q - inner ℝ P Q • P ≠ 0 := by
    have hin : inner ℝ P Q = Real.cos b := by
      rw [hP_eq, inner_add_left]
      simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      rw [show Q = equatorPt θ from rfl, norm_equatorPt, inner_northPoleB_equatorPt]
      ring
    exact proj_ne_zero_of_abs_inner_lt_one (norm_equatorPt θ)
      (by rw [hin, abs_of_pos hcosb_pos]; exact hcosb_lt1) (norm_sphericalPt θ φ)
  have hT_proj_ne : sphericalTangentT θ - inner ℝ P (sphericalTangentT θ) • P ≠ 0 := by
    have hT_norm : ‖sphericalTangentT θ‖ = 1 :=
      mem_unitSphere_iff.mp (sphericalTangentT_mem_sphere θ)
    have hin : inner ℝ P (sphericalTangentT θ) = Real.cos b * inner ℝ Q (sphericalTangentT θ) := by
      rw [hP_eq, inner_add_left]
      simp only [inner_smul_left, RCLike.conj_to_real]
      rw [show sphericalTangentT θ = equatorPt _ from rfl, inner_northPoleB_equatorPt]
      ring
    have hcs : |inner ℝ Q (sphericalTangentT θ)| ≤ 1 := by
      have h := abs_real_inner_le_norm Q (sphericalTangentT θ)
      rwa [show ‖Q‖ = 1 from norm_equatorPt θ, hT_norm, mul_one] at h
    have hlt : |inner ℝ P (sphericalTangentT θ)| < 1 := by
      rw [hin, abs_mul, abs_of_pos hcosb_pos]
      nlinarith
    exact proj_ne_zero_of_abs_inner_lt_one hT_norm hlt (norm_sphericalPt θ φ)
  have hQPT_lim : ∀ T_sph : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ a ∈ Ioo b (Real.pi / 2), (T_sph a : EuclideanSpace ℝ (Fin 3)) = T_of_a a) →
      Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
          ⟨Q, equatorPt_mem_sphere θ⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩ (T_sph a))
        (nhdsWithin b (Ioi b))
        (𝓝 (InnerProductGeometry.sphericalAngle ⟨Q, equatorPt_mem_sphere θ⟩
          ⟨P, sphericalPt_mem_sphere θ φ⟩
          ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩)) := fun T_sph hT_eq ↦
    tendsto_sphericalAngle_right hT_lim hb_lt hQ_proj_ne hT_proj_ne T_sph hT_eq
  have hBPT_lim : ∀ T_sph : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ a ∈ Ioo b (Real.pi / 2), (T_sph a : EuclideanSpace ℝ (Fin 3)) = T_of_a a) →
      Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
          ⟨northPoleB, northPoleB_mem_sphere⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩ (T_sph a))
        (nhdsWithin b (Ioi b))
        (𝓝 (InnerProductGeometry.sphericalAngle ⟨northPoleB, northPoleB_mem_sphere⟩
          ⟨P, sphericalPt_mem_sphere θ φ⟩
          ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩)) := fun T_sph hT_eq ↦
    tendsto_sphericalAngle_right hT_lim hb_lt hB_proj_ne hT_proj_ne T_sph hT_eq
  let T_sph0 : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun a ↦
    if ha : a ∈ Ioo b (Real.pi / 2) then ⟨T_of_a a, (hlemma12 a ha).1⟩
    else ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩
  have hT_sph0_eq : ∀ a ∈ Ioo b (Real.pi / 2),
      (T_sph0 a : EuclideanSpace ℝ (Fin 3)) = T_of_a a := by
    intro a ha; simp only [T_sph0, ha, ↓reduceDIte]
  have hP₁PB_lim : Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
        ⟨P₁ a, meridian_equatorPt_mem_sphere (θ - x_of_a a) a⟩
        ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨northPoleB, northPoleB_mem_sphere⟩)
      (nhdsWithin b (Ioi b)) (𝓝 (sphericalDist northPoleB P)) := by
    have hlim_sub : Tendsto (fun a : ℝ ↦ Real.pi / 2 - a) (nhdsWithin b (Ioi b)) (𝓝 φ) := by
      have h : Tendsto (fun a : ℝ ↦ Real.pi / 2 - a)
          (nhdsWithin b (Ioi b)) (𝓝 (Real.pi / 2 - b)) :=
        (continuousAt_const.sub continuousAt_id).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi b))
      rwa [show Real.pi / 2 - b = φ by dsimp [b]; ring] at h
    rw [hBP]
    exact hlim_sub.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
      exact (hang_eq a ha).symm)
  have hpart3_eq : sphericalDist northPoleB P = InnerProductGeometry.sphericalAngle
      ⟨Q, equatorPt_mem_sphere θ⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩
      ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ := by
    have hlim_ang : Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
          ⟨Q, equatorPt_mem_sphere θ⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩ (T_sph0 a))
        (nhdsWithin b (Ioi b)) (𝓝 (sphericalDist northPoleB P)) := by
      refine hP₁PB_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
      exact (sphericalAngle_chord_eq hb0 hb_lt hP_eq (hT_sph0_eq a ha)).2.symm
    exact tendsto_nhds_unique hlim_ang (hQPT_lim T_sph0 hT_sph0_eq)
  have hpart4_eq : InnerProductGeometry.sphericalAngle ⟨northPoleB, northPoleB_mem_sphere⟩
      ⟨P, sphericalPt_mem_sphere θ φ⟩ ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩ =
        sphericalDist P Q + Real.pi / 2 := by
    have hPQ : sphericalDist P Q = b := by
      dsimp only [P, Q, b]
      exact sphericalDist_sphericalPt_equatorPt θ (by linarith [Real.pi_pos]) hφ_lt.le
    have hlim_add : Tendsto (fun a : ℝ ↦ Real.pi / 2 + a)
        (nhdsWithin b (Ioi b)) (𝓝 (sphericalDist P Q + Real.pi / 2)) := by
      have h : Tendsto (fun a : ℝ ↦ Real.pi / 2 + a)
          (nhdsWithin b (Ioi b)) (𝓝 (Real.pi / 2 + b)) :=
        (continuousAt_const.add continuousAt_id).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi b))
      rwa [show Real.pi / 2 + b = sphericalDist P Q + Real.pi / 2 by rw [hPQ, add_comm]] at h
    have hlim_ang : Tendsto (fun a : ℝ ↦ InnerProductGeometry.sphericalAngle
          ⟨northPoleB, northPoleB_mem_sphere⟩ ⟨P, sphericalPt_mem_sphere θ φ⟩ (T_sph0 a))
        (nhdsWithin b (Ioi b)) (𝓝 (sphericalDist P Q + Real.pi / 2)) := by
      refine hlim_add.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
      have hT_eqa : (T_sph0 a : EuclideanSpace ℝ (Fin 3)) =
          sphericalChordEquatorIntersect (P₁ a) P a b := hT_sph0_eq a ha
      have hch := (sphericalAngle_chord_eq
        (P₁ := ⟨P₁ a, meridian_equatorPt_mem_sphere (θ - x_of_a a) a⟩)
        (P := ⟨P, sphericalPt_mem_sphere θ φ⟩)
        (Q := ⟨Q, equatorPt_mem_sphere θ⟩)
        hb0 hb_lt hP_eq hT_eqa).1
      rw [hch, hang_eq a ha]
      ring
    exact tendsto_nhds_unique (hBPT_lim T_sph0 hT_sph0_eq) hlim_ang
  have hR_lim : Tendsto R_of_a (nhdsWithin b (Ioi b))
      (𝓝 (Real.arctan (Real.sqrt ((1 / 4 : ℝ) *
        (Real.cos (sphericalDist northPoleB P / 2))⁻¹ ^ 4)))) := by
    have hcomp := ((Real.continuous_arctan.comp Real.continuous_sqrt).tendsto _).comp hrad_lim
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb_lt] with a ha
    have hSC : IsSphericalSmallCircle (C_of_a a) (R_of_a a) := by
      simp only [C_of_a, R_of_a, ha, ↓reduceDIte]
      exact hSC_raw a ha
    have hR0 : 0 < R_of_a a := hSC.2.1
    have hRpi2 : R_of_a a < Real.pi / 2 := hSC.2.2
    have htan_pos : 0 < Real.tan (R_of_a a) := Real.tan_pos_of_pos_of_lt_pi_div_two hR0 hRpi2
    simp only [Function.comp_apply]
    rw [Real.sqrt_sq htan_pos.le, Real.arctan_tan (by linarith [Real.pi_pos]) hRpi2]
  refine ⟨x_of_a, C_of_a, R_of_a, fun a ha ↦ ?_, hx_lim, hQ₁_lim, hP₁_lim, hT_lim,
    ⟨hsum_lim, hsum_eq⟩, ⟨hP₁PB_lim, hpart3_eq⟩, ⟨hBPT_lim, hpart4_eq⟩, hrad_lim,
    hQPT_lim, hR_lim⟩
  obtain ⟨hx_Ioo, hcosx, _⟩ := hx_spec a ha
  obtain ⟨hTsph, hBT, hTspan, hsum1, hsum2, _⟩ := hlemma12 a ha
  refine ⟨hx_Ioo, hcosx, hTsph, hBT, hTspan, hsum1, hsum2, ?_, ?_, ?_, ?_, ?_, hang_eq a ha⟩ <;>
    simp only [C_of_a, R_of_a, ha, ↓reduceDIte]
  · exact hSC_raw a ha
  · exact hCB_raw a ha
  · exact hCP₁_raw a ha
  · exact hCP_raw a ha
  · exact htan_raw a ha

end Papers.arxiv_2305_07873

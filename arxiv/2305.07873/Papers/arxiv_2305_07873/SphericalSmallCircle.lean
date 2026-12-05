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

public import Papers.arxiv_2305_07873.SphericalCurve
public import PaperLib.Geometry.Sphere.FixedAngle

/-!
# Spherical Small Circle Tangent to the Interception Curve (Theorem 6)

Formalization of Theorem 6 from Section 3 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».IsSphericalSmallCircle` — small circle `(C, R)` on `S^2` with
  center `C ∈ S^2` and spherical radius `R ∈ (0, π / 2)`.
* `Papers.«arxiv-2305.07873».MemSphericalSmallCircle` — membership of `X ∈ S^2` on `(C, R)`.

## Main results

* `Papers.«arxiv-2305.07873».memSphericalSmallCircle_iff_mem_sphericalCircle` — canonical bridge
  between `MemSphericalSmallCircle` and `Metric.sphericalCircle`.
* `Papers.«arxiv-2305.07873».theorem6_tangent_small_circle_radius` — Theorem 6: any small circle
  through `B` tangent to `P(θ, Real.gudermannian θ)` satisfies
  `tan^2 R = (1 / 4) sec^4(\widehat{BP} / 2)`, and such a small circle exists.
-/

public section

namespace Papers.arxiv_2305_07873

/-- A small circle on the unit sphere `S^2` with center `C ∈ S^2` and spherical radius
`R ∈ (0, π / 2)`. -/
@[expose] def IsSphericalSmallCircle (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ) : Prop :=
  C ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ 0 < R ∧ R < Real.pi / 2

lemma isSphericalSmallCircle_def (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    IsSphericalSmallCircle C R ↔
      C ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ 0 < R ∧ R < Real.pi / 2 :=
  Iff.rfl

/-- Membership of `X ∈ S^2` on the small circle with center `C` and spherical radius `R`. -/
@[expose] noncomputable def MemSphericalSmallCircle
    (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : Prop :=
  X ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ sphericalDist C X = R

lemma memSphericalSmallCircle_def (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    MemSphericalSmallCircle C R X ↔
      X ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ sphericalDist C X = R :=
  Iff.rfl

/-- Bridge between `MemSphericalSmallCircle` and `PaperLib`'s canonical `Metric.sphericalCircle`
carrier: on `S^2`, membership on the small circle `(C, R)` is equivalent to membership in
`Metric.sphericalCircle (Real.cos R) ⟨C, hC.1⟩`. -/
theorem memSphericalSmallCircle_iff_mem_sphericalCircle
    {C X : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hC : IsSphericalSmallCircle C R)
    (hX : X ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MemSphericalSmallCircle C R X ↔
      (⟨X, hX⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
        Metric.sphericalCircle (Real.cos R) ⟨C, hC.1⟩ := by
  rw [Metric.mem_sphericalCircle]
  have hC1 : ‖C‖ = 1 := mem_unitSphere_iff.mp hC.1
  have hX1 : ‖X‖ = 1 := mem_unitSphere_iff.mp hX
  constructor
  · intro h
    rw [← cos_sphericalDist_of_unit hC1 hX1, h.2]
  · intro hinner
    exact ⟨hX, sphericalDist_eq_of_cos_eq hC1 hX1 hC.2.1.le
      (by linarith [hC.2.2, Real.pi_pos]) hinner⟩

/-- **Theorem 6**: For any `θ > 0`, any small circle `(C, R)` of `S^2` passing through `B(0, 0, 1)`
and tangent to the spherical interception curve at `P(θ, φ(θ))` satisfies
`tan^2 R = (1 / 4) sec^4((1 / 2) \widehat{BP})`, and such a small circle exists. -/
theorem theorem6_tangent_small_circle_radius {θ : ℝ} (hθ : 0 < θ) :
    (∀ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      IsSphericalSmallCircle C R →
      MemSphericalSmallCircle C R northPoleB →
      MemSphericalSmallCircle C R (sphericalPt θ (Real.gudermannian θ)) →
      inner ℝ C (deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ) = 0 →
      Real.tan R ^ 2 =
        (1 / 4) *
          (Real.cos
            (sphericalDist northPoleB (sphericalPt θ (Real.gudermannian θ)) / 2))⁻¹ ^ 4) ∧
    (∃ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      IsSphericalSmallCircle C R ∧
      MemSphericalSmallCircle C R northPoleB ∧
      MemSphericalSmallCircle C R (sphericalPt θ (Real.gudermannian θ)) ∧
      inner ℝ C (deriv (fun s : ℝ ↦ sphericalPt s (Real.gudermannian s)) θ) = 0) := by
  set φ := Real.gudermannian θ
  have hφ_pos : 0 < φ := gudermannian_pos hθ
  have hφ_lt : φ < Real.pi / 2 := Real.gudermannian_lt_pi_div_two θ
  have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo ⟨hφ_pos, by linarith [Real.pi_pos]⟩
  have hcosφ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩
  have h1cos : 0 < 1 + Real.cos φ := by linarith
  have hBP : sphericalDist northPoleB (sphericalPt θ φ) = φ :=
    sphericalDist_northPoleB_sphericalPt θ hφ_pos.le (by linarith [Real.pi_pos])
  have hsec4_eq : (1 / 4 : ℝ) * (Real.cos (φ / 2))⁻¹ ^ 4 = ((1 + Real.cos φ) ^ 2)⁻¹ := by
    have hcos_half : Real.cos (φ / 2) ^ 2 = (1 + Real.cos φ) / 2 := by
      rw [Real.cos_sq]
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2]
      ring
    calc (1 / 4 : ℝ) * (Real.cos (φ / 2))⁻¹ ^ 4
        = (1 / 4 : ℝ) * ((Real.cos (φ / 2) ^ 2) ^ 2)⁻¹ := by ring
      _ = (1 / 4 : ℝ) * (((1 + Real.cos φ) / 2) ^ 2)⁻¹ := by rw [hcos_half]
      _ = ((1 + Real.cos φ) ^ 2)⁻¹ := by
            field_simp [h1cos.ne']
            ring
  have hd : HasDerivAt Real.gudermannian (Real.cos φ) θ :=
    Real.cos_gudermannian θ ▸ Real.hasDerivAt_gudermannian θ
  refine ⟨?_, ?_⟩
  · intro C R hSC hB hP htan
    obtain ⟨hC_sph, hR0, hRpi2⟩ := hSC
    have hC_norm : ‖C‖ = 1 := mem_unitSphere_iff.mp hC_sph
    have hcosR_pos : 0 < Real.cos R :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi2⟩
    have hCB : inner ℝ C northPoleB = Real.cos R := by
      rw [← cos_sphericalDist_of_unit hC_norm norm_northPoleB, hB.2]
    have hCP : inner ℝ C (sphericalPt θ φ) = Real.cos R := by
      rw [← cos_sphericalDist_of_unit hC_norm (norm_sphericalPt θ φ), hP.2]
    rw [(hasDerivAt_sphericalPt_comp hd).deriv] at htan
    set x := C 0
    set y := C 1
    set z := C 2
    have hC_eq : C = spacePt x y z := by
      ext i
      fin_cases i <;> rfl
    rw [hC_eq, northPoleB_def, inner_spacePt] at hCB
    rw [hC_eq, sphericalPt_def, inner_spacePt] at hCP
    rw [hC_eq, inner_spacePt] at htan
    have hnorm_xyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
      rw [← norm_spacePt_sq, ← hC_eq, hC_norm, one_pow]
    have hz_eq : z = Real.cos R := by linarith
    have hu_eq : Real.cos θ * x + Real.sin θ * y =
        Real.cos R * (1 - Real.cos φ) / Real.sin φ := by
      rw [hz_eq] at hCP
      have h1 : (Real.cos θ * x + Real.sin θ * y) * Real.sin φ =
          Real.cos R * (1 - Real.cos φ) := by linarith
      rw [eq_div_iff hsinφ_pos.ne']
      exact h1
    have hv_eq : -Real.sin θ * x + Real.cos θ * y =
        Real.cos R * Real.cos φ / (1 + Real.cos φ) := by
      rw [hz_eq] at htan
      have h1 : (-Real.sin θ * x + Real.cos θ * y) * Real.sin φ +
          (Real.cos θ * x + Real.sin θ * y) * Real.cos φ ^ 2 -
          Real.cos R * Real.cos φ * Real.sin φ = 0 := by linarith
      have hsin2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq φ
      have h2 : (-Real.sin θ * x + Real.cos θ * y) * Real.sin φ ^ 2 +
          (Real.cos θ * x + Real.sin θ * y) * Real.sin φ * Real.cos φ ^ 2 -
          Real.cos R * Real.cos φ * Real.sin φ ^ 2 = 0 := by
        linear_combination Real.sin φ * h1
      have h3 : (Real.cos θ * x + Real.sin θ * y) * Real.sin φ =
          Real.cos R * (1 - Real.cos φ) := (eq_div_iff hsinφ_pos.ne').mp hu_eq
      rw [h3, hsin2] at h2
      have hfac : (1 - Real.cos φ) *
          ((-Real.sin θ * x + Real.cos θ * y) * (1 + Real.cos φ) -
            Real.cos R * Real.cos φ) = 0 := by linear_combination h2
      have hcosφ_lt : Real.cos φ < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hφ_pos
      have h1sub_ne : 1 - Real.cos φ ≠ 0 := by linarith
      have hlin := (mul_eq_zero.mp hfac).resolve_left h1sub_ne
      rw [eq_div_iff h1cos.ne']
      linarith
    have huv_sq : x ^ 2 + y ^ 2 =
        (Real.cos θ * x + Real.sin θ * y) ^ 2 + (-Real.sin θ * x + Real.cos θ * y) ^ 2 := by
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      linear_combination -(x ^ 2 + y ^ 2) * h1
    rw [huv_sq, hz_eq, hu_eq, hv_eq] at hnorm_xyz
    have hsin2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq φ
    have hcosR_sq_inv : (Real.cos R ^ 2)⁻¹ = 1 + ((1 + Real.cos φ) ^ 2)⁻¹ := by
      have hmul : Real.cos R ^ 2 *
          (((1 - Real.cos φ) / Real.sin φ) ^ 2 +
            (Real.cos φ / (1 + Real.cos φ)) ^ 2 + 1) = 1 := by
        linear_combination hnorm_xyz
      have hcoeff : ((1 - Real.cos φ) / Real.sin φ) ^ 2 +
          (Real.cos φ / (1 + Real.cos φ)) ^ 2 + 1 = 1 + ((1 + Real.cos φ) ^ 2)⁻¹ := by
        field_simp [hsinφ_pos.ne', h1cos.ne']
        rw [hsin2]
        ring
      rw [hcoeff] at hmul
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hBP, hsec4_eq, Real.tan_eq_sin_div_cos, div_pow]
    have htrigR : Real.sin R ^ 2 + Real.cos R ^ 2 = 1 := Real.sin_sq_add_cos_sq R
    have htan_eq : Real.sin R ^ 2 / Real.cos R ^ 2 = (Real.cos R ^ 2)⁻¹ - 1 := by
      field_simp [hcosR_pos.ne']
      linear_combination htrigR
    rw [htan_eq, hcosR_sq_inv]
    ring
  · set tan2R := ((1 + Real.cos φ) ^ 2)⁻¹
    set R := Real.arctan (Real.sqrt tan2R)
    have hR0 : 0 < R := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hRpi2 : R < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have htanR : Real.tan R = Real.sqrt tan2R := Real.tan_arctan _
    have htanR_sq : Real.tan R ^ 2 = tan2R := by
      rw [htanR, Real.sq_sqrt (by positivity)]
    have hcosR_pos : 0 < Real.cos R :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi2⟩
    have hcosR_sq : Real.cos R ^ 2 = (1 + tan2R)⁻¹ := by
      have htrigR : Real.sin R ^ 2 + Real.cos R ^ 2 = 1 := Real.sin_sq_add_cos_sq R
      rw [Real.tan_eq_sin_div_cos, div_pow] at htanR_sq
      have h1 : Real.sin R ^ 2 = tan2R * Real.cos R ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hcosR_pos.ne')] at htanR_sq
        exact htanR_sq
      rw [h1] at htrigR
      have h2 : Real.cos R ^ 2 * (1 + tan2R) = 1 := by linear_combination htrigR
      exact eq_inv_of_mul_eq_one_left h2
    set u := Real.cos R * (1 - Real.cos φ) / Real.sin φ
    set v := Real.cos R * Real.cos φ / (1 + Real.cos φ)
    set C := spacePt
      (Real.cos θ * u - Real.sin θ * v) (Real.sin θ * u + Real.cos θ * v) (Real.cos R)
    have hC_norm : ‖C‖ = 1 := by
      rw [norm_spacePt_eq_one_iff]
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hsin2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq φ
      have huv_id : u ^ 2 + v ^ 2 + Real.cos R ^ 2 = Real.cos R ^ 2 * (1 + tan2R) := by
        dsimp [u, v, tan2R]
        field_simp [hsinφ_pos.ne', h1cos.ne']
        rw [hsin2]
        ring
      have hquad : (Real.cos θ * u - Real.sin θ * v) ^ 2 +
          (Real.sin θ * u + Real.cos θ * v) ^ 2 + Real.cos R ^ 2 =
          u ^ 2 + v ^ 2 + Real.cos R ^ 2 := by
        linear_combination (u ^ 2 + v ^ 2) * h1
      rw [hquad, huv_id, hcosR_sq, inv_mul_cancel₀ (by positivity)]
    refine ⟨C, R, ⟨mem_unitSphere_iff.mpr hC_norm, hR0, hRpi2⟩, ?_, ?_, ?_⟩
    · refine ⟨northPoleB_mem_sphere, sphericalDist_eq_of_cos_eq hC_norm norm_northPoleB
        hR0.le (by linarith [Real.pi_pos]) ?_⟩
      dsimp only [C]
      rw [northPoleB_def, inner_spacePt]
      ring
    · refine ⟨sphericalPt_mem_sphere θ φ, sphericalDist_eq_of_cos_eq hC_norm (norm_sphericalPt θ φ)
        hR0.le (by linarith [Real.pi_pos]) ?_⟩
      dsimp only [C]
      rw [sphericalPt_def, inner_spacePt]
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hlin : (Real.cos θ * u - Real.sin θ * v) * (Real.cos θ * Real.sin φ) +
          (Real.sin θ * u + Real.cos θ * v) * (Real.sin θ * Real.sin φ) +
          Real.cos R * Real.cos φ = u * Real.sin φ + Real.cos R * Real.cos φ := by
        linear_combination (u * Real.sin φ) * h1
      rw [hlin]
      dsimp [u]
      field_simp [hsinφ_pos.ne']
      ring
    · rw [(hasDerivAt_sphericalPt_comp hd).deriv]
      unfold C
      rw [inner_spacePt]
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hsin2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq φ
      have hlin : (Real.cos θ * u - Real.sin θ * v) *
            (-Real.sin θ * Real.sin φ + Real.cos φ * Real.cos θ * Real.cos φ) +
          (Real.sin θ * u + Real.cos θ * v) *
            (Real.cos θ * Real.sin φ + Real.cos φ * Real.sin θ * Real.cos φ) +
          Real.cos R * (-Real.cos φ * Real.sin φ) =
          v * Real.sin φ + u * Real.cos φ ^ 2 - Real.cos R * Real.cos φ * Real.sin φ := by
        linear_combination (v * Real.sin φ + u * Real.cos φ ^ 2) * h1
      rw [hlin]
      dsimp [u, v]
      field_simp [hsinφ_pos.ne', h1cos.ne']
      rw [hsin2]
      ring

end Papers.arxiv_2305_07873

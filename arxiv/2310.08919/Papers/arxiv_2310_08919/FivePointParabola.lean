module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08919.Defs
public import Papers.arxiv_2310_08919.QuadraticConicDefs
public import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Construction of a Conic Section from Five Points: Diameters, Center, and Parabola Axis

This module formalizes the diameter, center, and parabola symmetry axis constructions from
Subsection 5.2, Part 1 (*Construction of a conic section from five points*) of Ákos G. Horváth,
*Elementary Constructions of conic sections*, `arXiv:2310.08919v1`:

1. Collinearity of midpoints of parallel chords along diameters, parallel diameters of a parabola,
   and intersection of two non-parallel diameters at the center `O` of a central conic
   (`fig:paralelchords`, lines 267–268).
2. Construction of the symmetry axis of a parabola from five points as the perpendicular bisector
   of a chord `P₁R₆` perpendicular to the common diameter direction (`fig:axisoftheparabola`,
   lines 275–276).
3. Unconditional concrete witnesses `five_point_parabola_nonvacuous` (on `y - x^2 = 0`) and
   `central_conic_diameters_inter_center_nonvacuous` (on `(x - 1)^2 + (y - 2)^2 = 1`).

## Main declarations

* `Papers.arxiv_2310_08919.midpoint_mem_diameter`,
  `Papers.arxiv_2310_08919.diameter_isLine_of_chord`,
  `Papers.arxiv_2310_08919.diameter_eq_lineThrough_midpoints`,
  `Papers.arxiv_2310_08919.parabola_diameters_parallel`,
  `Papers.arxiv_2310_08919.center_mem_diameter`,
  `Papers.arxiv_2310_08919.central_conic_diameters_inter_center`: midpoint diameter theorem and
  parallel vs. central diameter intersection at `q.center` (`fig:paralelchords` right panel,
  lines 267–268).
* `Papers.arxiv_2310_08919.parabola_asymptoteQuad_ne_zero_of_orth`,
  `Papers.arxiv_2310_08919.parabola_axis_from_five_points`: symmetry axis construction for a
  parabola (`fig:axisoftheparabola`, lines 275–276).
* `Papers.arxiv_2310_08919.five_point_parabola_nonvacuous`,
  `Papers.arxiv_2310_08919.central_conic_diameters_inter_center_nonvacuous`: concrete witnesses
  on `y - x^2 = 0` and `(x - 1)^2 + (y - 2)^2 = 1`.

## Source correspondence

* Subsection 5.2 (`hardconicconstructions_basic.tex`, lines 267–276, `fig:paralelchords`,
  `fig:axisoftheparabola`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-! ### Algebraic and Line Incidence Helpers -/

private lemma eval_add_smul (q : QuadraticConic) (P v : Plane) (t : ℝ) :
    q.eval (P + t • v) = q.eval P +
      t * ((2 * q.A * v 0 + q.B * v 1) * P 0 + (q.B * v 0 + 2 * q.C * v 1) * P 1 +
        (q.D * v 0 + q.E * v 1)) +
      t ^ 2 * q.asymptoteQuad v := by
  simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_eq_zero_of_null_dir {q : QuadraticConic} {v : Plane}
    (hv : v ≠ 0)
    (ha : 2 * q.A * v 0 + q.B * v 1 = 0)
    (hb : q.B * v 0 + 2 * q.C * v 1 = 0)
    (hc : q.D * v 0 + q.E * v 1 = 0) :
    q.det3 = 0 := by
  have hv0 : v 0 * q.det3 = 0 := by
    have hid : v 0 * q.det3 =
        (2 * q.C * q.F - q.E ^ 2 / 2) * (2 * q.A * v 0 + q.B * v 1) +
        (q.D * q.E / 2 - q.B * q.F) * (q.B * v 0 + 2 * q.C * v 1) +
        (q.B * q.E / 2 - q.C * q.D) * (q.D * v 0 + q.E * v 1) := by
      rw [QuadraticConic.det3_apply]; ring
    rw [hid, ha, hb, hc]; ring
  have hv1 : v 1 * q.det3 = 0 := by
    have hid : v 1 * q.det3 =
        (q.D * q.E / 2 - q.B * q.F) * (2 * q.A * v 0 + q.B * v 1) +
        (2 * q.A * q.F - q.D ^ 2 / 2) * (q.B * v 0 + 2 * q.C * v 1) +
        (q.B * q.D / 2 - q.A * q.E) * (q.D * v 0 + q.E * v 1) := by
      rw [QuadraticConic.det3_apply]; ring
    rw [hid, ha, hb, hc]; ring
  by_cases h0 : v 0 ≠ 0
  · exact (mul_eq_zero.mp hv0).resolve_left h0
  · push Not at h0
    have h1 : v 1 ≠ 0 := fun h1 ↦ hv (plane_ext h0 h1)
    exact (mul_eq_zero.mp hv1).resolve_left h1

private lemma eq_of_le_of_isLine {L₁ L₂ : AffineSubspace ℝ Plane}
    (hle : L₁ ≤ L₂) (h₁ : IsLine L₁) (h₂ : IsLine L₂) : L₁ = L₂ := by
  rcases h₁.nonempty with ⟨p, hp⟩
  rw [isLine_iff] at h₁ h₂
  have hdir : L₁.direction = L₂.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (h₁.trans h₂.symm)
  ext x
  constructor
  · exact fun hx ↦ hle hx
  · intro hx
    have hv : x -ᵥ p ∈ L₁.direction := by
      rw [hdir]
      exact AffineSubspace.vsub_mem_direction hx (hle hp)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv hp

private lemma lineLinear_isLine {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsLine (lineLinear a b c) := by
  let p₀ : Plane := if a ≠ 0 then mkPlane (-c / a) 0 else mkPlane 0 (-c / b)
  have hp₀ : p₀ ∈ lineLinear a b c := by
    rw [mem_lineLinear_iff]
    dsimp only [p₀]
    split_ifs with ha
    · simp only [mkPlane_apply_zero, mkPlane_apply_one]
      field_simp [ha]
      ring
    · have hb : b ≠ 0 := hab.resolve_left ha
      simp only [mkPlane_apply_zero, mkPlane_apply_one]
      field_simp [hb]
      ring
  let d : Plane := mkPlane (-b) a
  have hd : d ≠ 0 := by
    intro h
    rcases hab with ha | hb
    · exact ha (by simpa [d] using congr_arg (fun x : Plane ↦ x 1) h)
    · exact hb (neg_eq_zero.mp (by simpa [d] using congr_arg (fun x : Plane ↦ x 0) h))
  have hdir : (lineLinear a b c).direction = ℝ ∙ d := by
    ext v
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hmem : v +ᵥ p₀ ∈ lineLinear a b c := AffineSubspace.vadd_mem_of_mem_direction hv hp₀
      rw [mem_lineLinear_iff] at hmem hp₀
      have horth : a * v 0 + b * v 1 = 0 := by
        simp only [vadd_eq_add, PiLp.add_apply] at hmem
        linarith
      by_cases ha : a ≠ 0
      · refine ⟨v 1 / a, plane_ext ?_ ?_⟩
        · simp only [d, PiLp.smul_apply, mkPlane_apply_zero, smul_eq_mul]
          field_simp [ha]
          linear_combination -horth
        · simp only [d, PiLp.smul_apply, mkPlane_apply_one, smul_eq_mul]
          field_simp [ha]
      · have hb : b ≠ 0 := hab.resolve_left ha
        refine ⟨-v 0 / b, plane_ext ?_ ?_⟩
        · simp only [d, PiLp.smul_apply, mkPlane_apply_zero, smul_eq_mul]
          field_simp [hb]
        · simp only [d, PiLp.smul_apply, mkPlane_apply_one, smul_eq_mul]
          field_simp [hb]
          linear_combination -horth
    · rintro ⟨t, rfl⟩
      have hmem : (t • d) +ᵥ p₀ ∈ lineLinear a b c := by
        rw [mem_lineLinear_iff] at hp₀ ⊢
        dsimp only [d]
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, mkPlane_apply_zero,
          mkPlane_apply_one, smul_eq_mul]
        linear_combination hp₀
      simpa using AffineSubspace.vsub_mem_direction hmem hp₀
  rw [isLine_iff, hdir]
  exact finrank_span_singleton hd

/-! ### 1. Parallel Chord Midpoints, Diameters, and Center (`fig:paralelchords`) -/

/-- **Midpoint of a chord lies on the conjugate diameter** (`hardconicconstructions_basic.tex`,
line 267). -/
theorem midpoint_mem_diameter {q : QuadraticConic} {A B v : Plane}
    (hA : A ∈ q.locus) (hB : B ∈ q.locus) (hAB : A ≠ B) (hv : B - A ∈ ℝ ∙ v) :
    midpoint ℝ A B ∈ q.diameter v := by
  rcases Submodule.mem_span_singleton.mp hv with ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hs
    exact hAB (sub_eq_zero.mp hs.symm).symm
  have hs0' : s * v 0 = B 0 - A 0 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun x : Plane ↦ x 0) hs
  have hs1' : s * v 1 = B 1 - A 1 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun x : Plane ↦ x 1) hs
  set M := midpoint ℝ A B
  have hB_eq : B = M + (s / 2) • v := by
    apply plane_ext <;>
      simp only [M, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;>
      linarith
  have hA_eq : A = M + (-(s / 2)) • v := by
    apply plane_ext <;>
      simp only [M, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;>
      linarith
  have heB := QuadraticConic.mem_locus_iff.mp hB
  have heA := QuadraticConic.mem_locus_iff.mp hA
  rw [hB_eq, eval_add_smul] at heB
  rw [hA_eq, eval_add_smul] at heA
  rw [QuadraticConic.mem_diameter_iff]
  have hmul : s * ((2 * q.A * v 0 + q.B * v 1) * M 0 + (q.B * v 0 + 2 * q.C * v 1) * M 1 +
      (q.D * v 0 + q.E * v 1)) = 0 := by
    linear_combination heB - heA
  exact (mul_eq_zero.mp hmul).resolve_left hs0

/-- On a non-degenerate conic `q`, any direction `v` admitting a nontrivial chord defines a
one-dimensional diameter line `q.diameter v`. -/
theorem diameter_isLine_of_chord {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {A B v : Plane} (hA : A ∈ q.locus) (hB : B ∈ q.locus) (hAB : A ≠ B) (hv : B - A ∈ ℝ ∙ v) :
    IsLine (q.diameter v) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases Submodule.mem_span_singleton.mp hv with ⟨s, hs⟩
    simp only [smul_zero] at hs
    exact hAB (sub_eq_zero.mp hs.symm).symm
  have hM := midpoint_mem_diameter hA hB hAB hv
  rw [QuadraticConic.mem_diameter_iff] at hM
  rw [QuadraticConic.diameter_def]
  refine lineLinear_isLine ?_
  by_contra h
  push Not at h
  have hc : q.D * v 0 + q.E * v 1 = 0 := by
    rw [h.1, h.2] at hM
    linarith
  exact (QuadraticConic.isNonDegenerate_iff q).mp hq
    (det3_eq_zero_of_null_dir hv0 h.1 h.2 hc)

/-- **Diameter from two parallel chords** (`fig:paralelchords` right panel, line 267):
the line joining the midpoints of two parallel chords `(A₁, B₁)` and `(A₂, B₂)` of a
non-degenerate conic `q` equals the conjugate diameter `q.diameter v`. -/
theorem diameter_eq_lineThrough_midpoints {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {A₁ B₁ A₂ B₂ v : Plane}
    (hA₁ : A₁ ∈ q.locus) (hB₁ : B₁ ∈ q.locus) (hAB₁ : A₁ ≠ B₁) (hv₁ : B₁ - A₁ ∈ ℝ ∙ v)
    (hA₂ : A₂ ∈ q.locus) (hB₂ : B₂ ∈ q.locus) (hAB₂ : A₂ ≠ B₂) (hv₂ : B₂ - A₂ ∈ ℝ ∙ v)
    (hM : midpoint ℝ A₁ B₁ ≠ midpoint ℝ A₂ B₂) :
    lineThrough (midpoint ℝ A₁ B₁) (midpoint ℝ A₂ B₂) = q.diameter v := by
  refine eq_of_le_of_isLine ?_ (lineThrough_isLine hM)
    (diameter_isLine_of_chord hq hA₁ hB₁ hAB₁ hv₁)
  rw [lineThrough_def]
  refine affineSpan_le.mpr ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact midpoint_mem_diameter hA₁ hB₁ hAB₁ hv₁
  · exact midpoint_mem_diameter hA₂ hB₂ hAB₂ hv₂

/-- **Parallel diameters of a parabola** (`hardconicconstructions_basic.tex`, line 275):
any two diameter lines of a parabola have the same direction. -/
theorem parabola_diameters_parallel {q : QuadraticConic} {v₁ v₂ : Plane}
    (hq : q.IsParabola) (hd₁ : IsLine (q.diameter v₁)) (hd₂ : IsLine (q.diameter v₂)) :
    (q.diameter v₁).direction = (q.diameter v₂).direction := by
  rcases hd₁.nonempty with ⟨p₁, hp₁⟩
  rcases hd₂.nonempty with ⟨p₂, hp₂⟩
  have h1 := (QuadraticConic.mem_diameter_iff).mp hp₁
  have h2 := (QuadraticConic.mem_diameter_iff).mp hp₂
  have hdisc : q.B ^ 2 - 4 * q.A * q.C = 0 := by
    rw [← QuadraticConic.discriminant_apply]
    exact ((QuadraticConic.isParabola_iff q).mp hq).2
  set a₁ := 2 * q.A * v₁ 0 + q.B * v₁ 1
  set b₁ := q.B * v₁ 0 + 2 * q.C * v₁ 1
  set a₂ := 2 * q.A * v₂ 0 + q.B * v₂ 1
  set b₂ := q.B * v₂ 0 + 2 * q.C * v₂ 1
  have hdet : a₁ * b₂ - b₁ * a₂ = 0 := by
    have hid : a₁ * b₂ - b₁ * a₂ =
        -(q.B ^ 2 - 4 * q.A * q.C) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
      simp only [a₁, b₁, a₂, b₂]
      ring
    rw [hid, hdisc]
    ring
  have hab₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra h
    push Not at h
    have hdir0 : (q.diameter v₁).direction = ⊤ := by
      ext u
      simp only [Submodule.mem_top, iff_true]
      have hmem : (u +ᵥ p₁) ∈ q.diameter v₁ := by
        rw [QuadraticConic.mem_diameter_iff]
        change a₁ * (u +ᵥ p₁) 0 + b₁ * (u +ᵥ p₁) 1 + (q.D * v₁ 0 + q.E * v₁ 1) = 0
        rw [h.1, h.2]
        change a₁ * p₁ 0 + b₁ * p₁ 1 + (q.D * v₁ 0 + q.E * v₁ 1) = 0 at h1
        rw [h.1, h.2] at h1
        linarith
      simpa using AffineSubspace.vsub_mem_direction hmem hp₁
    rw [isLine_iff, hdir0, finrank_top, finrank_euclideanSpace_fin] at hd₁
    omega
  rw [isLine_iff] at hd₁ hd₂
  refine Submodule.eq_of_le_of_finrank_eq ?_ (hd₁.trans hd₂.symm)
  intro u hu
  have hmem₁ : (u +ᵥ p₁) ∈ q.diameter v₁ := AffineSubspace.vadd_mem_of_mem_direction hu hp₁
  rw [QuadraticConic.mem_diameter_iff] at hmem₁
  have horth₁ : a₁ * u 0 + b₁ * u 1 = 0 := by
    change a₁ * (u +ᵥ p₁) 0 + b₁ * (u +ᵥ p₁) 1 + (q.D * v₁ 0 + q.E * v₁ 1) = 0 at hmem₁
    change a₁ * p₁ 0 + b₁ * p₁ 1 + (q.D * v₁ 0 + q.E * v₁ 1) = 0 at h1
    simp only [vadd_eq_add, PiLp.add_apply] at hmem₁
    linarith
  have horth₂ : a₂ * u 0 + b₂ * u 1 = 0 := by
    rcases hab₁ with ha₁ | hb₁
    · apply mul_left_cancel₀ ha₁
      linear_combination a₂ * horth₁ + u 1 * hdet
    · apply mul_left_cancel₀ hb₁
      linear_combination b₂ * horth₁ - u 0 * hdet
  have hmem₂ : (u +ᵥ p₂) ∈ q.diameter v₂ := by
    rw [QuadraticConic.mem_diameter_iff]
    change a₂ * (u +ᵥ p₂) 0 + b₂ * (u +ᵥ p₂) 1 + (q.D * v₂ 0 + q.E * v₂ 1) = 0
    change a₂ * p₂ 0 + b₂ * p₂ 1 + (q.D * v₂ 0 + q.E * v₂ 1) = 0 at h2
    simp only [vadd_eq_add, PiLp.add_apply]
    linarith
  simpa using AffineSubspace.vsub_mem_direction hmem₂ hp₂

/-- Every diameter of a central conic (`q.discriminant ≠ 0`) passes through `q.center`. -/
theorem center_mem_diameter {q : QuadraticConic} (hdisc : q.discriminant ≠ 0) (v : Plane) :
    q.center ∈ q.diameter v := by
  rw [QuadraticConic.mem_diameter_iff, QuadraticConic.center_apply_zero,
    QuadraticConic.center_apply_one]
  field_simp [hdisc]
  rw [QuadraticConic.discriminant_apply]
  ring

/-- **Center `O` as the intersection of two non-parallel diameters** (`fig:paralelchords` right
panel, line 267). -/
theorem central_conic_diameters_inter_center {q : QuadraticConic} {v₁ v₂ : Plane}
    (hdisc : q.discriminant ≠ 0) (hind : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) :
    (q.diameter v₁ : Set Plane) ∩ (q.diameter v₂ : Set Plane) = {q.center} := by
  ext P
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hP₁, hP₂⟩
    have hC₁ := center_mem_diameter hdisc v₁
    have hC₂ := center_mem_diameter hdisc v₂
    rw [QuadraticConic.mem_diameter_iff] at hP₁ hP₂ hC₁ hC₂
    set a₁ := 2 * q.A * v₁ 0 + q.B * v₁ 1
    set b₁ := q.B * v₁ 0 + 2 * q.C * v₁ 1
    set a₂ := 2 * q.A * v₂ 0 + q.B * v₂ 1
    set b₂ := q.B * v₂ 0 + 2 * q.C * v₂ 1
    have heq₁ : a₁ * (P 0 - q.center 0) + b₁ * (P 1 - q.center 1) = 0 := by
      simp only [a₁, b₁]
      linarith
    have heq₂ : a₂ * (P 0 - q.center 0) + b₂ * (P 1 - q.center 1) = 0 := by
      simp only [a₂, b₂]
      linarith
    have hdet : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
      have hid : a₁ * b₂ - b₁ * a₂ =
          -q.discriminant * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
        simp only [a₁, b₁, a₂, b₂, QuadraticConic.discriminant_apply]
        ring
      rw [hid]
      exact mul_ne_zero (neg_ne_zero.mpr hdisc) hind
    have hx : P 0 - q.center 0 = 0 := by
      have hmul : (a₁ * b₂ - b₁ * a₂) * (P 0 - q.center 0) = 0 := by
        linear_combination b₂ * heq₁ - b₁ * heq₂
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hy : P 1 - q.center 1 = 0 := by
      have hmul : (a₁ * b₂ - b₁ * a₂) * (P 1 - q.center 1) = 0 := by
        linear_combination -a₂ * heq₁ + a₁ * heq₂
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    exact plane_ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
  · rintro rfl
    exact ⟨center_mem_diameter hdisc v₁, center_mem_diameter hdisc v₂⟩

/-! ### 2. Symmetry Axis of a Parabola from Five Points (`fig:axisoftheparabola`) -/

private lemma parabola_diameter_dir_null {q : QuadraticConic}
    (hq : q.IsParabola) {v w : Plane}
    (hd : IsLine (q.diameter v)) (hw : w ∈ (q.diameter v).direction) :
    (2 * q.A * w 0 + q.B * w 1 = 0) ∧ (q.B * w 0 + 2 * q.C * w 1 = 0) := by
  rcases hd.nonempty with ⟨p, hp⟩
  have hp' := (QuadraticConic.mem_diameter_iff).mp hp
  have hmem := (QuadraticConic.mem_diameter_iff).mp
    (AffineSubspace.vadd_mem_of_mem_direction hw hp)
  set a := 2 * q.A * v 0 + q.B * v 1
  set b := q.B * v 0 + 2 * q.C * v 1
  have haw : a * w 0 + b * w 1 = 0 := by
    change a * (w +ᵥ p) 0 + b * (w +ᵥ p) 1 + (q.D * v 0 + q.E * v 1) = 0 at hmem
    change a * p 0 + b * p 1 + (q.D * v 0 + q.E * v 1) = 0 at hp'
    simp only [vadd_eq_add, PiLp.add_apply] at hmem
    linarith
  have hdisc : q.B ^ 2 - 4 * q.A * q.C = 0 := by
    rw [← QuadraticConic.discriminant_apply]
    exact ((QuadraticConic.isParabola_iff q).mp hq).2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have hdir0 : (q.diameter v).direction = ⊤ := by
      ext u
      simp only [Submodule.mem_top, iff_true]
      have hmem' : (u +ᵥ p) ∈ q.diameter v := by
        rw [QuadraticConic.mem_diameter_iff]
        change a * (u +ᵥ p) 0 + b * (u +ᵥ p) 1 + (q.D * v 0 + q.E * v 1) = 0
        rw [h.1, h.2]
        change a * p 0 + b * p 1 + (q.D * v 0 + q.E * v 1) = 0 at hp'
        rw [h.1, h.2] at hp'
        linarith
      simpa using AffineSubspace.vsub_mem_direction hmem' hp
    rw [isLine_iff, hdir0, finrank_top, finrank_euclideanSpace_fin] at hd
    omega
  constructor
  · rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      have hid : a * (2 * q.A * w 0 + q.B * w 1) =
          2 * q.A * (a * w 0 + b * w 1) + (q.B ^ 2 - 4 * q.A * q.C) * v 1 * w 1 := by
        simp only [a, b]; ring
      rw [hid, haw, hdisc]; ring
    · apply mul_left_cancel₀ hb
      have hid : b * (2 * q.A * w 0 + q.B * w 1) =
          q.B * (a * w 0 + b * w 1) - (q.B ^ 2 - 4 * q.A * q.C) * v 1 * w 0 := by
        simp only [a, b]; ring
      rw [hid, haw, hdisc]; ring
  · rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      have hid : a * (q.B * w 0 + 2 * q.C * w 1) =
          q.B * (a * w 0 + b * w 1) - (q.B ^ 2 - 4 * q.A * q.C) * v 0 * w 1 := by
        simp only [a, b]; ring
      rw [hid, haw, hdisc]; ring
    · apply mul_left_cancel₀ hb
      have hid : b * (q.B * w 0 + 2 * q.C * w 1) =
          2 * q.C * (a * w 0 + b * w 1) + (q.B ^ 2 - 4 * q.A * q.C) * v 0 * w 0 := by
        simp only [a, b]; ring
      rw [hid, haw, hdisc]; ring

/-- Any nonzero direction `n` orthogonal to the common diameter direction `w` of a parabola `q`
is non-asymptotic (`q.asymptoteQuad n ≠ 0`), so the perpendicular line through `P₁` meets the
parabola transversely (`hardconicconstructions_basic.tex`, line 275). -/
theorem parabola_asymptoteQuad_ne_zero_of_orth {q : QuadraticConic}
    (hq : q.IsParabola) {v w n : Plane}
    (hd : IsLine (q.diameter v)) (hw0 : w ≠ 0) (hw : w ∈ (q.diameter v).direction)
    (hn0 : n ≠ 0) (horth : ⟪n, w⟫ = 0) :
    q.asymptoteQuad n ≠ 0 := by
  intro hasymp
  obtain ⟨hw1, hw2⟩ := parabola_diameter_dir_null hq hd hw
  have hdisc : q.B ^ 2 - 4 * q.A * q.C = 0 := by
    rw [← QuadraticConic.discriminant_apply]
    exact ((QuadraticConic.isParabola_iff q).mp hq).2
  have hsum : (2 * q.A * n 0 + q.B * n 1) ^ 2 + (q.B * n 0 + 2 * q.C * n 1) ^ 2 = 0 := by
    have hid : (2 * q.A * n 0 + q.B * n 1) ^ 2 + (q.B * n 0 + 2 * q.C * n 1) ^ 2 =
        4 * (q.A + q.C) * q.asymptoteQuad n +
          (q.B ^ 2 - 4 * q.A * q.C) * (n 0 ^ 2 + n 1 ^ 2) := by
      rw [QuadraticConic.asymptoteQuad_apply]; ring
    rw [hid, hasymp, hdisc]; ring
  have hn1 : 2 * q.A * n 0 + q.B * n 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (q.B * n 0 + 2 * q.C * n 1)])
      (sq_nonneg _))
  have hn2 : q.B * n 0 + 2 * q.C * n 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (2 * q.A * n 0 + q.B * n 1)])
      (sq_nonneg _))
  have hnw_orth : n 0 * w 0 + n 1 * w 1 = 0 := by
    rw [inner_plane_eq] at horth; exact horth
  have hdet_wn : w 0 * n 1 - w 1 * n 0 ≠ 0 := by
    intro hdet0
    have hsq : (w 0 ^ 2 + w 1 ^ 2) * (n 0 ^ 2 + n 1 ^ 2) = 0 := by
      have hid : (w 0 ^ 2 + w 1 ^ 2) * (n 0 ^ 2 + n 1 ^ 2) =
          (n 0 * w 0 + n 1 * w 1) ^ 2 + (w 0 * n 1 - w 1 * n 0) ^ 2 := by ring
      rw [hid, hnw_orth, hdet0]; ring
    rcases mul_eq_zero.mp hsq with hwsq | hnsq
    · apply hw0; exact plane_ext
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w 1)]) (sq_nonneg _)))
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w 0)]) (sq_nonneg _)))
    · apply hn0; exact plane_ext
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (n 1)]) (sq_nonneg _)))
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (n 0)]) (sq_nonneg _)))
  have hA0 : q.A = 0 := by
    have hmul : 2 * (w 0 * n 1 - w 1 * n 0) * q.A =
        n 1 * (2 * q.A * w 0 + q.B * w 1) - w 1 * (2 * q.A * n 0 + q.B * n 1) := by ring
    rw [hw1, hn1] at hmul
    exact (mul_eq_zero.mp (by linarith)).resolve_left (mul_ne_zero two_ne_zero hdet_wn)
  have hB0 : q.B = 0 := by
    have hmul : (w 0 * n 1 - w 1 * n 0) * q.B =
        w 0 * (2 * q.A * n 0 + q.B * n 1) - n 0 * (2 * q.A * w 0 + q.B * w 1) := by ring
    rw [hw1, hn1] at hmul
    exact (mul_eq_zero.mp (by linarith)).resolve_left hdet_wn
  have hC0 : q.C = 0 := by
    have hmul : 2 * (w 0 * n 1 - w 1 * n 0) * q.C =
        w 0 * (q.B * n 0 + 2 * q.C * n 1) - n 0 * (q.B * w 0 + 2 * q.C * w 1) := by ring
    rw [hw2, hn2] at hmul
    exact (mul_eq_zero.mp (by linarith)).resolve_left (mul_ne_zero two_ne_zero hdet_wn)
  have hdet3 : q.det3 = 0 := by
    rw [QuadraticConic.det3_apply, hA0, hB0, hC0]; ring
  exact (QuadraticConic.isNonDegenerate_iff q).mp ((QuadraticConic.isParabola_iff q).mp hq).1 hdet3

private lemma plane_orth_decomp {w u : Plane} (hw : w ≠ 0) (hu : u ≠ 0) (horth : ⟪u, w⟫ = 0)
    (z : Plane) :
    z = (⟪z, w⟫ / ‖w‖ ^ 2) • w + (⟪z, u⟫ / ‖u‖ ^ 2) • u := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hnw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := norm_sq_plane_eq w
  have hnu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane_eq u
  have huw : u 0 * w 0 + u 1 * w 1 = 0 := by simpa [inner_plane_eq] using horth
  have hden : (w 0 ^ 2 + w 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) ≠ 0 := by
    rw [← hnw, ← hnu]
    exact mul_ne_zero hw2 hu2
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq]
    rw [hnw, hnu, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_add_div _ _ (hnw ▸ hw2) (hnu ▸ hu2)]
    symm
    rw [div_eq_iff hden]
    linear_combination ((u 0 * w 0 - u 1 * w 1) * z 0 + (w 0 * u 1 + w 1 * u 0) * z 1) * huw
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq]
    rw [hnw, hnu, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_add_div _ _ (hnw ▸ hw2) (hnu ▸ hu2)]
    symm
    rw [div_eq_iff hden]
    linear_combination ((w 0 * u 1 + w 1 * u 0) * z 0 + (u 1 * w 1 - u 0 * w 0) * z 1) * huw

/-- **Symmetry axis of a parabola from five points** (`fig:axisoftheparabola`, lines 275–276):
given a parabola `q`, a nonzero vector `w` in the common diameter direction, and a chord `P₁R₆`
orthogonal to `w`, the perpendicular bisector of `P₁R₆` passes through `midpoint ℝ P₁ R₆` in
direction `w` and is the symmetry axis of `q`. -/
theorem parabola_axis_from_five_points {q : QuadraticConic}
    (hq : q.IsParabola) {v w P₁ R₆ : Plane}
    (hd : IsLine (q.diameter v)) (hw0 : w ≠ 0) (hw : w ∈ (q.diameter v).direction)
    (hP₁ : P₁ ∈ q.locus) (hR₆ : R₆ ∈ q.locus) (hPR : P₁ ≠ R₆) (horth : ⟪R₆ - P₁, w⟫ = 0) :
    q.IsSymmetryAxis (AffineSubspace.perpBisector P₁ R₆) ∧
      w ∈ (AffineSubspace.perpBisector P₁ R₆).direction ∧
      midpoint ℝ P₁ R₆ ∈ AffineSubspace.perpBisector P₁ R₆ := by
  set t := AffineSubspace.perpBisector P₁ R₆
  set u := R₆ - P₁
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hPR.symm
  have hw_dir : w ∈ t.direction := by
    rw [AffineSubspace.direction_perpBisector, Submodule.mem_orthogonal]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [vsub_eq_sub, inner_smul_left, RCLike.conj_to_real, horth, mul_zero]
  have hu_orth : u ∈ t.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [AffineSubspace.direction_perpBisector, Submodule.mem_orthogonal] at hx
    rw [real_inner_comm]
    exact hx u (Submodule.mem_span_singleton_self _)
  have ht_line : IsLine t := by
    have hle : (ℝ ∙ w) ≤ t.direction := (Submodule.span_singleton_le_iff_mem w _).mpr hw_dir
    have hne_top : t.direction ≠ ⊤ := by
      intro htop
      have : u ∈ (⊤ : Submodule ℝ Plane)ᗮ := htop ▸ hu_orth
      rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at this
      exact hu0 this
    have hfin : Module.finrank ℝ t.direction < Module.finrank ℝ Plane :=
      Submodule.finrank_lt hne_top
    have hfin_w : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw0
    have hle_fin : Module.finrank ℝ (ℝ ∙ w) ≤ Module.finrank ℝ t.direction :=
      Submodule.finrank_mono hle
    rw [finrank_euclideanSpace_fin] at hfin
    rw [isLine_iff]
    omega
  set M := midpoint ℝ P₁ R₆
  have hM_mem : M ∈ t := AffineSubspace.midpoint_mem_perpBisector P₁ R₆
  have hM_diam : M ∈ q.diameter u :=
    midpoint_mem_diameter hP₁ hR₆ hPR (Submodule.mem_span_singleton_self u)
  rw [QuadraticConic.mem_diameter_iff] at hM_diam
  obtain ⟨hw1, hw2⟩ := parabola_diameter_dir_null hq hd hw
  refine ⟨(QuadraticConic.isSymmetryAxis_def q t).mpr ⟨ht_line, fun P ↦ ?_⟩, hw_dir, hM_mem⟩
  have : Nonempty t := ht_line.nonempty.to_subtype
  set α : ℝ := ⟪P - M, w⟫ / ‖w‖ ^ 2
  set β : ℝ := ⟪P - M, u⟫ / ‖u‖ ^ 2
  have hP_decomp : P = (M + α • w) + β • u := by
    have hsub := plane_orth_decomp hw0 hu0 horth (P - M)
    have hP : P = M + (P - M) := by abel
    rw [hP, hsub, add_assoc]
  have hproj : affineProj t P = M + α • w := by
    rw [hP_decomp]
    refine affineProj_add_orthogonal ?_ (Submodule.smul_mem _ β hu_orth)
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ α hw_dir) hM_mem
  have hrefl : reflectAcross t P = (M + α • w) + (-β) • u := by
    rw [reflectAcross_apply, hproj, hP_decomp]
    module
  have hlin_zero : (2 * q.A * u 0 + q.B * u 1) * (M + α • w) 0 +
      (q.B * u 0 + 2 * q.C * u 1) * (M + α • w) 1 + (q.D * u 0 + q.E * u 1) = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hM_diam + α * u 0 * hw1 + α * u 1 * hw2
  calc
    q.eval (reflectAcross t P) = q.eval ((M + α • w) + (-β) • u) := by rw [hrefl]
    _ = q.eval (M + α • w) + (-β) ^ 2 * q.asymptoteQuad u := by
      rw [eval_add_smul q (M + α • w) u (-β), hlin_zero]
      ring
    _ = q.eval (M + α • w) + β ^ 2 * q.asymptoteQuad u := by ring
    _ = q.eval ((M + α • w) + β • u) := by
      rw [eval_add_smul q (M + α • w) u β, hlin_zero]
      ring
    _ = q.eval P := by rw [← hP_decomp]

/-! ### 3. Unconditional Non-Vacuity Witness on `y - x^2 = 0` -/

/-- Unconditional concrete witness on the parabola `y - x^2 = 0` (`A = 1, B = 0, C = 0, D = 0,
E = -1, F = 0`) realizing the five-point parallel chord directions (`P₁P₆ ∥ P₂P₃` and
`P₅Q₆ ∥ P₁P₂`), the two parallel diameters, and the perpendicular chord `P₁R₆` whose
perpendicular bisector is the symmetry axis `x = 0`. -/
theorem five_point_parabola_nonvacuous :
    let q : QuadraticConic := ⟨1, 0, 0, 0, -1, 0⟩
    let P₁ : Plane := mkPlane (-1) 1
    let P₂ : Plane := mkPlane 0 0
    let P₃ : Plane := mkPlane 2 4
    let P₄ : Plane := mkPlane 4 16
    let P₅ : Plane := mkPlane (-2) 4
    let P₆ : Plane := mkPlane 3 9
    let Q₆ : Plane := mkPlane 1 1
    let R₆ : Plane := mkPlane 1 1
    let w : Plane := mkPlane 0 1
    q.IsParabola ∧
      P₁ ∈ q.locus ∧ P₂ ∈ q.locus ∧ P₃ ∈ q.locus ∧ P₄ ∈ q.locus ∧ P₅ ∈ q.locus ∧
      P₆ ∈ q.locus ∧ Q₆ ∈ q.locus ∧ R₆ ∈ q.locus ∧
      P₆ - P₁ ∈ (lineThrough P₂ P₃).direction ∧
      Q₆ - P₅ ∈ (lineThrough P₁ P₂).direction ∧
      (q.diameter (P₃ - P₂)).direction = (q.diameter (P₂ - P₁)).direction ∧
      ⟪R₆ - P₁, w⟫ = 0 ∧
      q.IsSymmetryAxis (AffineSubspace.perpBisector P₁ R₆) := by
  dsimp only
  have hloc : ∀ x y : ℝ, y = x ^ 2 →
      mkPlane x y ∈ (⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).locus := fun x y h ↦ by
    simp only [QuadraticConic.mem_locus_iff, QuadraticConic.eval_apply, mkPlane_apply_zero,
      mkPlane_apply_one]
    linear_combination -h
  have hq : (⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).IsParabola := by
    rw [QuadraticConic.isParabola_iff, QuadraticConic.isNonDegenerate_iff,
      QuadraticConic.det3_apply, QuadraticConic.discriminant_apply]
    norm_num
  have hnd : (⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).IsNonDegenerate :=
    ((QuadraticConic.isParabola_iff _).mp hq).1
  have hP₁ := hloc (-1) 1 (by norm_num)
  have hP₂ := hloc 0 0 (by norm_num)
  have hP₃ := hloc 2 4 (by norm_num)
  have h₁₂ : mkPlane (-1) 1 ≠ mkPlane 0 0 := fun h ↦ by
    have := congr_arg (fun x : Plane ↦ x 0) h; norm_num at this
  have h₂₃ : mkPlane 0 0 ≠ mkPlane 2 4 := fun h ↦ by
    have := congr_arg (fun x : Plane ↦ x 0) h; norm_num at this
  have hPR : mkPlane (-1) 1 ≠ mkPlane 1 1 := fun h ↦ by
    have := congr_arg (fun x : Plane ↦ x 0) h; norm_num at this
  have hd₁ : IsLine ((⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).diameter (mkPlane 2 4 - mkPlane 0 0)) :=
    diameter_isLine_of_chord hnd hP₂ hP₃ h₂₃ (Submodule.mem_span_singleton_self _)
  have hd₂ : IsLine ((⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).diameter (mkPlane 0 0 -
    mkPlane (-1) 1)) :=
    diameter_isLine_of_chord hnd hP₁ hP₂ h₁₂ (Submodule.mem_span_singleton_self _)
  have hw0 : mkPlane 0 1 ≠ 0 := fun h ↦ by
    have := congr_arg (fun x : Plane ↦ x 1) h; norm_num at this
  have hw_mem : mkPlane 0 1 ∈
      ((⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).diameter (mkPlane 2 4 - mkPlane 0 0)).direction := by
    have hM₁ := midpoint_mem_diameter hP₂ hP₃ h₂₃ (Submodule.mem_span_singleton_self _)
    have hM₂ : (mkPlane 0 1 +ᵥ midpoint ℝ (mkPlane 0 0) (mkPlane 2 4)) ∈
        (⟨1, 0, 0, 0, -1, 0⟩ : QuadraticConic).diameter (mkPlane 2 4 - mkPlane 0 0) := by
      rw [QuadraticConic.mem_diameter_iff] at hM₁ ⊢
      simp only [vadd_eq_add, PiLp.add_apply, mkPlane_apply_zero, mkPlane_apply_one,
        PiLp.sub_apply] at hM₁ ⊢
      linarith
    simpa using AffineSubspace.vsub_mem_direction hM₂ hM₁
  have horth : ⟪mkPlane 1 1 - mkPlane (-1) 1, mkPlane 0 1⟫ = 0 := by
    rw [inner_plane_eq]; norm_num
  refine ⟨hq, hP₁, hP₂, hP₃, hloc 4 16 (by norm_num), hloc (-2) 4 (by norm_num),
    hloc 3 9 (by norm_num), hloc 1 1 (by norm_num), hloc 1 1 (by norm_num), ?_, ?_,
    parabola_diameters_parallel hq hd₁ hd₂, horth,
    (parabola_axis_from_five_points hq hd₁ hw0 hw_mem hP₁ (hloc 1 1 (by norm_num)) hPR horth).1⟩
  · rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-2, plane_ext ?_ ?_⟩ <;> norm_num
  · rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-3, plane_ext ?_ ?_⟩ <;> norm_num

/-- Concrete off-origin witness for `central_conic_diameters_inter_center` on the shifted circle
`(x - 1)^2 + (y - 2)^2 = 1` (`q.center = (1, 2)`). -/
theorem central_conic_diameters_inter_center_nonvacuous :
    let q : QuadraticConic := ⟨1, 0, 1, -2, -4, 4⟩
    let v₁ : Plane := mkPlane 1 0
    let v₂ : Plane := mkPlane 0 1
    q.IsEllipse ∧ q.discriminant ≠ 0 ∧ v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 ∧
      q.center = mkPlane 1 2 ∧
      (q.diameter v₁ : Set Plane) ∩ (q.diameter v₂ : Set Plane) = {mkPlane 1 2} := by
  dsimp only
  let q : QuadraticConic := ⟨1, 0, 1, -2, -4, 4⟩
  have hdisc : q.discriminant ≠ 0 := by
    rw [QuadraticConic.discriminant_apply]
    norm_num [q]
  have hell : q.IsEllipse := by
    rw [QuadraticConic.isEllipse_iff, QuadraticConic.isNonDegenerate_iff,
      QuadraticConic.det3_apply, QuadraticConic.discriminant_apply]
    norm_num [q]
  have hind : (mkPlane 1 0) 0 * (mkPlane 0 1) 1 - (mkPlane 1 0) 1 * (mkPlane 0 1) 0 ≠ 0 := by
    norm_num
  have hcenter : q.center = mkPlane 1 2 := by
    apply plane_ext <;>
      simp only [QuadraticConic.center_apply_zero, QuadraticConic.center_apply_one,
        QuadraticConic.discriminant_apply, mkPlane_apply_zero, mkPlane_apply_one, q] <;>
      norm_num
  refine ⟨hell, hdisc, hind, hcenter, ?_⟩
  rw [← hcenter]
  exact central_conic_diameters_inter_center hdisc hind

end

end Papers.arxiv_2310_08919

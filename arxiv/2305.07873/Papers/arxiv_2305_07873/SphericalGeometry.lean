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

public import Papers.arxiv_2305_07873.SphericalSmallCircle
public import PaperLib.Geometry.Sphere.PolarSimplex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Synthetic Spherical Geometry Lemmas (Section 4)

Formalization of the synthetic spherical geometry results in Section 4 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`),
including Lemma 1, Lemma 2 (with an explicit counterexample to the printed `\sec^4` exponents and a
complete proof of the sharp `\sec^2` identity).

## Main definitions

* `Papers.«arxiv-2305.07873».sphericalChordEquatorIntersect` — the great-circle intersection `T`
  with the equator in Lemma 1.

## Main results

* `Papers.«arxiv-2305.07873».lemma1_exists_arc_angle` — existence of the matching equator
  separation.
* `Papers.«arxiv-2305.07873».lemma1_spherical_arc_sum` — Lemma 1:
  `\widehat{P_1 T} + \widehat{T Q_2} = \widehat{P_2 T} + \widehat{T Q_1} = \pi / 2`.
* `Papers.«arxiv-2305.07873».lemma1_equator_intersect_unique` — geometric uniqueness of `T` on the
  intersection of `S^2`, the equator `B^⊥`, and the great-circle plane `span {P_1, P_2}`.
* `Papers.«arxiv-2305.07873».lemma1_spherical_arc_sum_of_ne` — symmetric version of Lemma 1
  deriving `a ≠ b` from `0 < \widehat{Q_1 Q_2} < \pi / 2`.
* `Papers.«arxiv-2305.07873».lemma2_circumcircle_radius` — repaired Lemma 2: the circumscribed
  small circle about `\triangle B P_1 P_2` has spherical radius `R` satisfying
  `tan^2 R = (1/4) sec^2(\widehat{P_1 P_2}/2) sec^2(\widehat{B P_1}/2) sec^2(\widehat{B P_2}/2)`.
* `Papers.«arxiv-2305.07873».lemma2_isCircumsphere` — canonical bridge to
  `InnerProductGeometry.SphericalSimplex.IsCircumsphere` for `\triangle B P_1 P_2`.
* `Papers.«arxiv-2305.07873».lemma2_paper_statement_false` — explicit counterexample showing that
  replacing `sec^2` by `sec^4` in Lemma 2 fails under the hypotheses of Lemma 1.

## Source correspondence

* Section 4 (`\label{sec4}`): Lemma 1, Lemma 2, and Table 2 (spherical column). The limiting
  derivations of Theorems 5 and 6 live in `Papers.«arxiv-2305.07873».SphericalGeometryLimit`.

## Formalization notes

* Lemma 2 (`untitled-2.tex`, line 394): the paper prints `\sec^4` on each of the three half-angle
  factors; the true identity has `\sec^2` on each factor (see `lemma2_paper_statement_false` and
  `lemma2_circumcircle_radius`).
-/

open scoped EuclideanGeometry Real
open Filter Topology Set

public section

namespace Papers.arxiv_2305_07873

/-! ### Lemma 1: Spherical Great-Circle Chord Lemma -/

/-- Great-circle intersection `T` on the equator `B^⊥` of the great circle through `P_1` and `P_2`
on the `Q_2`-side in Lemma 1. -/
noncomputable def sphericalChordEquatorIntersect
    (P₁ P₂ : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖Real.sin a • P₂ - Real.sin b • P₁‖⁻¹ • (Real.sin a • P₂ - Real.sin b • P₁)

/-- Definitional expansion of `sphericalChordEquatorIntersect`. -/
theorem sphericalChordEquatorIntersect_def
    (P₁ P₂ : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    sphericalChordEquatorIntersect P₁ P₂ a b =
      ‖Real.sin a • P₂ - Real.sin b • P₁‖⁻¹ • (Real.sin a • P₂ - Real.sin b • P₁) := by
  rw [sphericalChordEquatorIntersect]

private lemma meridian_pt_norm_eq_one {B Q : EuclideanSpace ℝ (Fin 3)}
    (hB : ‖B‖ = 1) (hQ : ‖Q‖ = 1) (hBQ : inner ℝ B Q = 0) (a : ℝ) :
    ‖Real.cos a • Q + Real.sin a • B‖ = 1 := by
  have hsq : ‖Real.cos a • Q + Real.sin a • B‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hB, hQ, real_inner_comm B Q, hBQ]
    linear_combination Real.sin_sq_add_cos_sq a
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma meridian_pt_inner_self {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : ‖B‖ = 1) (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0) (a b : ℝ) :
    inner ℝ (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      Real.cos a * Real.cos b * inner ℝ Q₁ Q₂ + Real.sin a * Real.sin b := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hB, real_inner_comm B Q₁, hBQ₁, hBQ₂]
  ring

private lemma meridian_pt_angle {B Q : EuclideanSpace ℝ (Fin 3)}
    (hB : ‖B‖ = 1) (hQ : ‖Q‖ = 1) (hBQ : inner ℝ B Q = 0)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2) :
    InnerProductGeometry.angle B (Real.cos a • Q + Real.sin a • B) = Real.pi / 2 - a := by
  refine sphericalDist_eq_of_cos_eq hB (meridian_pt_norm_eq_one hB hQ hBQ a)
    (by linarith) (by linarith [Real.pi_pos]) ?_
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hB, hBQ, Real.cos_pi_div_two_sub]
  ring

private lemma unit_meridian_norms {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0) {a b : ℝ}
    (P₁ P₂ : EuclideanSpace ℝ (Fin 3))
    (hP₁ : P₁ = Real.cos a • Q₁ + Real.sin a • B)
    (hP₂ : P₂ = Real.cos b • Q₂ + Real.sin b • B) :
    ‖B‖ = 1 ∧ ‖Q₁‖ = 1 ∧ ‖Q₂‖ = 1 ∧ ‖P₁‖ = 1 ∧ ‖P₂‖ = 1 := by
  have hB1 : ‖B‖ = 1 := mem_sphere_zero_iff_norm.mp hB
  have hQ₁1 : ‖Q₁‖ = 1 := mem_sphere_zero_iff_norm.mp hQ₁
  have hQ₂1 : ‖Q₂‖ = 1 := mem_sphere_zero_iff_norm.mp hQ₂
  exact ⟨hB1, hQ₁1, hQ₂1, hP₁ ▸ meridian_pt_norm_eq_one hB1 hQ₁1 hBQ₁ a,
    hP₂ ▸ meridian_pt_norm_eq_one hB1 hQ₂1 hBQ₂ b⟩

private lemma trig_bounds_of_Ioo_pi_div_two {a b : ℝ}
    (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2) :
    0 < a ∧
    b < Real.pi / 2 ∧
    0 < Real.cos a ∧
    0 < Real.cos b ∧
    0 < Real.sin a ∧
    0 < Real.sin b ∧
    Real.cos a < Real.cos b ∧
    Real.cos a < 1 ∧
    Real.cos b < 1 ∧
    0 < 1 - Real.cos a * Real.cos b := by
  have ha_pos : 0 < a := lt_trans hb0 hba
  have hb_lt : b < Real.pi / 2 := lt_trans hba ha
  have hcosa_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha⟩
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
  have hsina_pos : 0 < Real.sin a := Real.sin_pos_of_mem_Ioo ⟨ha_pos, by linarith [Real.pi_pos]⟩
  have hsinb_pos : 0 < Real.sin b := Real.sin_pos_of_mem_Ioo ⟨hb0, by linarith [Real.pi_pos]⟩
  have hcosa_lt1 : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ha_pos
  have hcosb_lt1 : Real.cos b < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hb0
  have hcos_lt : Real.cos a < Real.cos b :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hb0.le (by linarith [Real.pi_pos]) hba
  have hden : 0 < 1 - Real.cos a * Real.cos b := by nlinarith
  exact ⟨ha_pos, hb_lt, hcosa_pos, hcosb_pos, hsina_pos, hsinb_pos, hcos_lt,
    hcosa_lt1, hcosb_lt1, hden⟩

/-- Existence and uniqueness of the equator separation `x ∈ (0, π / 2)` matching
`\widehat{P_1 P_2} = \widehat{Q_1 Q_2}` for any meridian latitudes `0 < b < a < π / 2`. -/
theorem lemma1_exists_arc_angle {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2) :
    ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      Real.cos x = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b) ∧
      Real.sin x = (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b) := by
  obtain ⟨_, _, _, _, hsina_pos, hsinb_pos, hcos_lt, _, _, hden⟩ :=
    trig_bounds_of_Ioo_pi_div_two hb0 hba ha
  set c := Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b)
  have hc_pos : 0 < c := div_pos (mul_pos hsina_pos hsinb_pos) hden
  have hc_lt1 : c < 1 := by
    rw [div_lt_one hden]
    have h1 : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    have h2 : Real.sin b ^ 2 + Real.cos b ^ 2 = 1 := Real.sin_sq_add_cos_sq b
    nlinarith [sq_nonneg (Real.sin a - Real.sin b), sq_nonneg (Real.cos a - Real.cos b)]
  set x := Real.arccos c
  have hx0 : 0 < x := Real.arccos_pos.mpr hc_lt1
  have hxpi2 : x < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc_pos
  have hcosx : Real.cos x = c := Real.cos_arccos (by linarith) hc_lt1.le
  have hsinx_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx0, by linarith [Real.pi_pos]⟩
  have hsinx_sq : Real.sin x ^ 2 =
      ((Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b)) ^ 2 := by
    have hsin_a2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq a
    have hsin_b2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq b
    have h3 : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    rw [hcosx] at h3
    dsimp [c] at h3
    field_simp [hden.ne'] at h3 ⊢
    rw [hsin_a2, hsin_b2] at h3
    linear_combination h3
  have hsinx : Real.sin x = (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b) :=
    (sq_eq_sq₀ hsinx_pos.le (div_nonneg (by linarith) hden.le)).mp hsinx_sq
  exact ⟨x, ⟨hx0, hxpi2⟩, hcosx, hsinx⟩

private lemma spherical_arc_sum_of_cos_eq
    {α β p q n : ℝ}
    (hα_nn : 0 ≤ α) (hα_le : α ≤ Real.pi)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ Real.pi)
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (hcosα : Real.cos α = p / n) (hcosβ : Real.cos β = q / n)
    (hsq : n ^ 2 = p ^ 2 + q ^ 2) :
    α + β = Real.pi / 2 := by
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    have hα0 : α = 0 := le_antisymm hle hα_nn
    have hc1 : Real.cos α = 1 := by rw [hα0, Real.cos_zero]
    rw [hcosα, div_eq_iff hn.ne', one_mul] at hc1
    have hq2 : q ^ 2 = 0 := by linarith [show p ^ 2 + q ^ 2 = p ^ 2 from by rw [← hsq, hc1]]
    exact absurd (sq_pos_of_pos hq) (by linarith)
  have hβ_pos : 0 < β := by
    by_contra hle
    push Not at hle
    have hβ0 : β = 0 := le_antisymm hle hβ_nn
    have hc1 : Real.cos β = 1 := by rw [hβ0, Real.cos_zero]
    rw [hcosβ, div_eq_iff hn.ne', one_mul] at hc1
    have hp2 : p ^ 2 = 0 := by linarith [show p ^ 2 + q ^ 2 = q ^ 2 from by rw [← hsq, hc1]]
    exact absurd (sq_pos_of_pos hp) (by linarith)
  have hα_lt : α < Real.pi / 2 := by
    have hc_pos : 0 < Real.cos α := by rw [hcosα]; exact div_pos hp hn
    by_contra hge
    push Not at hge
    have hc_le : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  have hβ_lt : β < Real.pi / 2 := by
    have hc_pos : 0 < Real.cos β := by rw [hcosβ]; exact div_pos hq hn
    by_contra hge
    push Not at hge
    have hc_le : Real.cos β ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_mem_Ioo ⟨hβ_pos, by linarith [Real.pi_pos]⟩
  have hcos_eq : Real.cos α = Real.cos (Real.pi / 2 - β) := by
    rw [Real.cos_pi_div_two_sub]
    have hsq' : Real.cos α ^ 2 = Real.sin β ^ 2 := by
      rw [hcosα, Real.sin_sq, hcosβ]
      field_simp [hn.ne']
      linarith
    rw [hcosα] at hsq' ⊢
    exact (sq_eq_sq₀ (div_nonneg hp.le hn.le) hsinβ_pos.le).mp hsq'
  have hα_eq : α = Real.pi / 2 - β :=
    Real.injOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hcos_eq
  linarith

private lemma meridian_arc_cos_eq
    {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0)
    {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2)
    (hdist_eq : InnerProductGeometry.angle
      (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      InnerProductGeometry.angle Q₁ Q₂) :
    let P₁ := Real.cos a • Q₁ + Real.sin a • B
    let P₂ := Real.cos b • Q₂ + Real.sin b • B
    let x := InnerProductGeometry.angle Q₁ Q₂
    inner ℝ Q₁ Q₂ = Real.cos x ∧
    inner ℝ P₁ P₂ = Real.cos x ∧
    Real.cos x = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b) := by
  intro P₁ P₂ x
  obtain ⟨hB1, hQ₁1, hQ₂1, hP₁1, hP₂1⟩ := unit_meridian_norms hB hQ₁ hQ₂ hBQ₁ hBQ₂ P₁ P₂ rfl rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hden⟩ := trig_bounds_of_Ioo_pi_div_two hb0 hba ha
  have hQ₁Q₂_in : inner ℝ Q₁ Q₂ = Real.cos x :=
    (cos_sphericalDist_of_unit hQ₁1 hQ₂1).symm
  have hP₁P₂_in : inner ℝ P₁ P₂ = Real.cos x := by
    have h := (cos_sphericalDist_of_unit hP₁1 hP₂1).symm
    rw [sphericalDist_def, hdist_eq] at h
    exact h
  have hcosx : Real.cos x = Real.sin a * Real.sin b / (1 - Real.cos a * Real.cos b) := by
    have hrel : Real.cos a * Real.cos b * Real.cos x + Real.sin a * Real.sin b = Real.cos x := by
      calc Real.cos a * Real.cos b * Real.cos x + Real.sin a * Real.sin b
          = Real.cos a * Real.cos b * inner ℝ Q₁ Q₂ + Real.sin a * Real.sin b := by rw [hQ₁Q₂_in]
        _ = inner ℝ P₁ P₂ := (meridian_pt_inner_self hB1 hBQ₁ hBQ₂ a b).symm
        _ = Real.cos x := hP₁P₂_in
    rw [eq_div_iff hden.ne']
    linarith
  exact ⟨hQ₁Q₂_in, hP₁P₂_in, hcosx⟩

/-- **Lemma 1 (Section 4)**: On the unit sphere `S^2` with pole `B`, if `Q_1, Q_2` lie on the
equator `B^⊥` with `0 < \widehat{Q_1 Q_2} < \pi / 2`, and `P_1, P_2` lie on the meridian arcs
`B Q_1, B Q_2` at latitudes `0 < b < a < \pi / 2` with `\widehat{P_1 P_2} = \widehat{Q_1 Q_2}`,
then the great-circle intersection `T` with the equator lies in `span {P_1, P_2}` and satisfies
`\widehat{P_1 T} + \widehat{T Q_2} = \widehat{P_2 T} + \widehat{T Q_1} = \pi / 2`. -/
theorem lemma1_spherical_arc_sum
    {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0)
    (hx0 : 0 < InnerProductGeometry.angle Q₁ Q₂)
    (hxpi2 : InnerProductGeometry.angle Q₁ Q₂ < Real.pi / 2)
    {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2)
    (hdist_eq : InnerProductGeometry.angle
      (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      InnerProductGeometry.angle Q₁ Q₂) :
    let P₁ := Real.cos a • Q₁ + Real.sin a • B
    let P₂ := Real.cos b • Q₂ + Real.sin b • B
    let T := sphericalChordEquatorIntersect P₁ P₂ a b
    T ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
    inner ℝ B T = 0 ∧
    T ∈ Submodule.span ℝ {P₁, P₂} ∧
    InnerProductGeometry.angle P₁ T + InnerProductGeometry.angle T Q₂ = Real.pi / 2 ∧
    InnerProductGeometry.angle P₂ T + InnerProductGeometry.angle T Q₁ = Real.pi / 2 := by
  intro P₁ P₂ T
  obtain ⟨hB1, hQ₁1, hQ₂1, hP₁1, hP₂1⟩ := unit_meridian_norms hB hQ₁ hQ₂ hBQ₁ hBQ₂ P₁ P₂ rfl rfl
  set x := InnerProductGeometry.angle Q₁ Q₂
  obtain ⟨_, _, hcosa_pos, hcosb_pos, hsina_pos, hsinb_pos, hcos_lt, _, _, hden⟩ :=
    trig_bounds_of_Ioo_pi_div_two hb0 hba ha
  obtain ⟨hQ₁Q₂_in, hP₁P₂_in, hcosx⟩ :=
    meridian_arc_cos_eq hB hQ₁ hQ₂ hBQ₁ hBQ₂ hb0 hba ha hdist_eq
  set V := Real.sin a • P₂ - Real.sin b • P₁
  have hBV : inner ℝ B V = 0 := by
    dsimp [V, P₁, P₂]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hB1, hBQ₁, hBQ₂]
    ring
  have hV_sq : ‖V‖ ^ 2 =
      Real.sin a ^ 2 + Real.sin b ^ 2 - 2 * Real.sin a * Real.sin b * Real.cos x := by
    dsimp [V]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hP₁1, hP₂1]
    rw [real_inner_comm P₁ P₂, hP₁P₂_in]
    ring
  have hcosx_lt1 : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hx0
  have hV_pos : 0 < ‖V‖ := by
    have hsq_pos : 0 < ‖V‖ ^ 2 := by
      rw [hV_sq]
      nlinarith [sq_nonneg (Real.sin a - Real.sin b), mul_pos hsina_pos hsinb_pos]
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hsq_pos; linarith
  have hT1 : ‖T‖ = 1 := by
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hV_pos, inv_mul_cancel₀ hV_pos.ne']
  have hBT : inner ℝ B T = 0 := by
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [inner_smul_right, hBV, mul_zero]
  have hT_span : T ∈ Submodule.span ℝ {P₁, P₂} := by
    let S := Submodule.span ℝ {P₁, P₂}
    have hP₁_mem : P₁ ∈ S := Submodule.subset_span (by simp)
    have hP₂_mem : P₂ ∈ S := Submodule.subset_span (by simp)
    exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hP₂_mem) (S.smul_mem _ hP₁_mem))
  have hVQ₁ : inner ℝ V Q₁ =
      Real.sin b * (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b) := by
    dsimp [V, P₁, P₂]
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hQ₁1]
    rw [real_inner_comm Q₁ Q₂, hQ₁Q₂_in, hBQ₁, hcosx]
    have h1 : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    have hden' : 1 - Real.cos b * Real.cos a ≠ 0 := by linarith
    field_simp [hden.ne', hden']
    linear_combination Real.cos b * h1
  have hVQ₂ : inner ℝ V Q₂ =
      Real.sin a * (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b) := by
    dsimp [V, P₁, P₂]
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hQ₂1]
    rw [hQ₁Q₂_in, hBQ₂, hcosx]
    have h2 : Real.sin b ^ 2 + Real.cos b ^ 2 = 1 := Real.sin_sq_add_cos_sq b
    have hden' : 1 - Real.cos b * Real.cos a ≠ 0 := by linarith
    field_simp [hden.ne', hden']
    linear_combination (-Real.cos a) * h2
  have hVP₁ : inner ℝ V P₁ = Real.cos a * inner ℝ V Q₁ := by
    dsimp [P₁]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm B V, hBV]
    ring
  have hVP₂ : inner ℝ V P₂ = Real.cos b * inner ℝ V Q₂ := by
    dsimp [P₂]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm B V, hBV]
    ring
  have hV_sq_id : ‖V‖ ^ 2 = inner ℝ V P₁ ^ 2 + inner ℝ V Q₂ ^ 2 := by
    rw [hV_sq, hcosx, hVP₁, hVQ₁, hVQ₂]
    have hsin_a2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq a
    have hsin_b2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq b
    field_simp [hden.ne']
    rw [hsin_a2, hsin_b2]
    ring
  have hV_sq_id₂ : ‖V‖ ^ 2 = inner ℝ V P₂ ^ 2 + inner ℝ V Q₁ ^ 2 := by
    rw [hV_sq, hcosx, hVP₂, hVQ₁, hVQ₂]
    have hsin_a2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq a
    have hsin_b2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq b
    field_simp [hden.ne']
    rw [hsin_a2, hsin_b2]
    ring
  have hVQ₁_pos : 0 < inner ℝ V Q₁ := by
    rw [hVQ₁]
    exact div_pos (mul_pos hsinb_pos (by linarith)) hden
  have hVQ₂_pos : 0 < inner ℝ V Q₂ := by
    rw [hVQ₂]
    exact div_pos (mul_pos hsina_pos (by linarith)) hden
  have hVP₁_pos : 0 < inner ℝ V P₁ := by
    rw [hVP₁]
    exact mul_pos hcosa_pos hVQ₁_pos
  have hVP₂_pos : 0 < inner ℝ V P₂ := by
    rw [hVP₂]
    exact mul_pos hcosb_pos hVQ₂_pos
  have hcos_P₁T : Real.cos (InnerProductGeometry.angle P₁ T) = inner ℝ V P₁ / ‖V‖ := by
    have h := cos_sphericalDist_of_unit hP₁1 hT1
    rw [sphericalDist_def] at h
    rw [h]
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [inner_smul_right, real_inner_comm P₁ V]
    ring
  have hcos_TQ₂ : Real.cos (InnerProductGeometry.angle T Q₂) = inner ℝ V Q₂ / ‖V‖ := by
    have h := cos_sphericalDist_of_unit hT1 hQ₂1
    rw [sphericalDist_def] at h
    rw [h]
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  have hcos_P₂T : Real.cos (InnerProductGeometry.angle P₂ T) = inner ℝ V P₂ / ‖V‖ := by
    have h := cos_sphericalDist_of_unit hP₂1 hT1
    rw [sphericalDist_def] at h
    rw [h]
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [inner_smul_right, real_inner_comm P₂ V]
    ring
  have hcos_TQ₁ : Real.cos (InnerProductGeometry.angle T Q₁) = inner ℝ V Q₁ / ‖V‖ := by
    have h := cos_sphericalDist_of_unit hT1 hQ₁1
    rw [sphericalDist_def] at h
    rw [h]
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  have hsum1 : InnerProductGeometry.angle P₁ T + InnerProductGeometry.angle T Q₂ = Real.pi / 2 :=
    spherical_arc_sum_of_cos_eq (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _) (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _) hVP₁_pos hVQ₂_pos hV_pos hcos_P₁T hcos_TQ₂ hV_sq_id
  have hsum2 : InnerProductGeometry.angle P₂ T + InnerProductGeometry.angle T Q₁ = Real.pi / 2 :=
    spherical_arc_sum_of_cos_eq (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _) (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _) hVP₂_pos hVQ₁_pos hV_pos hcos_P₂T hcos_TQ₁ hV_sq_id₂
  exact ⟨mem_sphere_zero_iff_norm.mpr hT1, hBT, hT_span, hsum1, hsum2⟩

/-- **Geometric uniqueness of the equator intersection `T` in Lemma 1**: Under the hypotheses
of `lemma1_spherical_arc_sum`, the great-circle intersection `T = sphericalChordEquatorIntersect
P₁ P₂ a b` satisfies `0 < ⟪Q₂, T⟫`, every unit vector `T' ∈ S^2` lying on the equator
(`⟪B, T'⟫ = 0`) and on the great circle through `P₁, P₂` (`T' ∈ span {P₁, P₂}`) equals `T` or
`-T`, and in the `Q₂`-hemisphere (`0 < ⟪Q₂, T'⟫`) `T'` is uniquely equal to `T`. -/
theorem lemma1_equator_intersect_unique
    {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0)
    (hx0 : 0 < InnerProductGeometry.angle Q₁ Q₂)
    (hxpi2 : InnerProductGeometry.angle Q₁ Q₂ < Real.pi / 2)
    {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2)
    (hdist_eq : InnerProductGeometry.angle
      (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      InnerProductGeometry.angle Q₁ Q₂) :
    let P₁ := Real.cos a • Q₁ + Real.sin a • B
    let P₂ := Real.cos b • Q₂ + Real.sin b • B
    let T := sphericalChordEquatorIntersect P₁ P₂ a b
    0 < inner ℝ Q₂ T ∧
    (∀ T' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      inner ℝ B T' = 0 →
      T' ∈ Submodule.span ℝ {P₁, P₂} →
      T' = T ∨ T' = -T) ∧
    (∀ T' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      inner ℝ B T' = 0 →
      T' ∈ Submodule.span ℝ {P₁, P₂} →
      0 < inner ℝ Q₂ T' →
      T' = T) := by
  intro P₁ P₂ T
  obtain ⟨hB1, hQ₁1, hQ₂1, hP₁1, hP₂1⟩ := unit_meridian_norms hB hQ₁ hQ₂ hBQ₁ hBQ₂ P₁ P₂ rfl rfl
  set x := InnerProductGeometry.angle Q₁ Q₂
  obtain ⟨_, _, _, _, hsina_pos, hsinb_pos, hcos_lt, _, _, hden⟩ :=
    trig_bounds_of_Ioo_pi_div_two hb0 hba ha
  obtain ⟨hQ₁Q₂_in, hP₁P₂_in, hcosx⟩ :=
    meridian_arc_cos_eq hB hQ₁ hQ₂ hBQ₁ hBQ₂ hb0 hba ha hdist_eq
  set V := Real.sin a • P₂ - Real.sin b • P₁
  have hV_sq : ‖V‖ ^ 2 =
      Real.sin a ^ 2 + Real.sin b ^ 2 - 2 * Real.sin a * Real.sin b * Real.cos x := by
    dsimp [V]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hP₁1, hP₂1]
    rw [real_inner_comm P₁ P₂, hP₁P₂_in]
    ring
  have hcosx_lt1 : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hx0
  have hV_pos : 0 < ‖V‖ := by
    have hsq_pos : 0 < ‖V‖ ^ 2 := by
      rw [hV_sq]
      nlinarith [sq_nonneg (Real.sin a - Real.sin b), mul_pos hsina_pos hsinb_pos]
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hsq_pos; linarith
  have hVQ₂ : inner ℝ V Q₂ =
      Real.sin a * (Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b) := by
    dsimp [V, P₁, P₂]
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hQ₂1]
    rw [hQ₁Q₂_in, hBQ₂, hcosx]
    have h2 : Real.sin b ^ 2 + Real.cos b ^ 2 = 1 := Real.sin_sq_add_cos_sq b
    have hden' : 1 - Real.cos b * Real.cos a ≠ 0 := by linarith
    field_simp [hden.ne', hden']
    linear_combination (-Real.cos a) * h2
  have hQ₂T_pos : 0 < inner ℝ Q₂ T := by
    rw [real_inner_comm]
    dsimp only [T, sphericalChordEquatorIntersect]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hVQ₂_pos : 0 < inner ℝ V Q₂ := by
      rw [hVQ₂]
      exact div_pos (mul_pos hsina_pos (by linarith)) hden
    exact mul_pos (inv_pos.mpr hV_pos) hVQ₂_pos
  have hpm : ∀ T' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      inner ℝ B T' = 0 → T' ∈ Submodule.span ℝ {P₁, P₂} → T' = T ∨ T' = -T := by
    intro T' hT'sph hBT' hT'span
    rw [Submodule.mem_span_pair] at hT'span
    obtain ⟨α, β, hT'eq⟩ := hT'span
    have hBP₁ : inner ℝ B P₁ = Real.sin a := by
      dsimp only [P₁]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hBQ₁, real_inner_self_eq_norm_sq,
        hB1]
      ring
    have hBP₂ : inner ℝ B P₂ = Real.sin b := by
      dsimp only [P₂]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hBQ₂, real_inner_self_eq_norm_sq,
        hB1]
      ring
    have hlin : α * Real.sin a + β * Real.sin b = 0 := by
      rw [← hT'eq, inner_add_right, inner_smul_right, inner_smul_right, hBP₁, hBP₂] at hBT'
      exact hBT'
    set c := β / Real.sin a
    have hα : α = -(c * Real.sin b) := by
      dsimp only [c]
      field_simp [hsina_pos.ne']
      linarith
    have hβ : β = c * Real.sin a := by
      dsimp only [c]
      field_simp [hsina_pos.ne']
    have hT'V : T' = c • V := by
      rw [← hT'eq, hα, hβ]
      dsimp only [V]
      module
    have hT'1 : ‖T'‖ = 1 := mem_sphere_zero_iff_norm.mp hT'sph
    have hc_abs : |c| = ‖V‖⁻¹ := by
      have h1 : ‖T'‖ = |c| * ‖V‖ := by rw [hT'V, norm_smul, Real.norm_eq_abs]
      rw [hT'1] at h1
      exact eq_inv_of_mul_eq_one_left h1.symm
    rcases abs_eq (inv_nonneg.mpr hV_pos.le) |>.mp hc_abs with hc | hc
    · left
      rw [hT'V, hc]
      rfl
    · right
      rw [hT'V, hc, neg_smul]
      rfl
  refine ⟨hQ₂T_pos, hpm, fun T' hT'sph hBT' hT'span hQ₂T' ↦ ?_⟩
  rcases hpm T' hT'sph hBT' hT'span with rfl | rfl
  · rfl
  · rw [inner_neg_right] at hQ₂T'
    linarith

/-- **Symmetric Lemma 1 (Section 4)**: Without assuming `b < a`, the assumption
`0 < \widehat{Q_1 Q_2} < \pi / 2` together with `\widehat{P_1 P_2} = \widehat{Q_1 Q_2}` forces
`a ≠ b`, and whichever of `b < a` or `a < b` holds gives the corresponding great-circle equator
intersection `T` satisfying `\widehat{P_1 T} + \widehat{T Q_2} = \widehat{P_2 T} + \widehat{T Q_1} =
  \pi / 2`. -/
theorem lemma1_spherical_arc_sum_of_ne
    {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0)
    (hx0 : 0 < InnerProductGeometry.angle Q₁ Q₂)
    (hxpi2 : InnerProductGeometry.angle Q₁ Q₂ < Real.pi / 2)
    {a b : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hdist_eq : InnerProductGeometry.angle
      (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      InnerProductGeometry.angle Q₁ Q₂) :
    let P₁ := Real.cos a • Q₁ + Real.sin a • B
    let P₂ := Real.cos b • Q₂ + Real.sin b • B
    let T := if b < a then sphericalChordEquatorIntersect P₁ P₂ a b
      else sphericalChordEquatorIntersect P₂ P₁ b a
    a ≠ b ∧
    T ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
    inner ℝ B T = 0 ∧
    T ∈ Submodule.span ℝ {P₁, P₂} ∧
    InnerProductGeometry.angle P₁ T + InnerProductGeometry.angle T Q₂ = Real.pi / 2 ∧
    InnerProductGeometry.angle P₂ T + InnerProductGeometry.angle T Q₁ = Real.pi / 2 := by
  intro P₁ P₂ T
  obtain ⟨hB1, hQ₁1, hQ₂1, hP₁1, hP₂1⟩ := unit_meridian_norms hB hQ₁ hQ₂ hBQ₁ hBQ₂ P₁ P₂ rfl rfl
  set x := InnerProductGeometry.angle Q₁ Q₂
  have hne : a ≠ b := by
    intro hab
    subst hab
    have hQ₁Q₂_in : inner ℝ Q₁ Q₂ = Real.cos x := (cos_sphericalDist_of_unit hQ₁1 hQ₂1).symm
    have hP₁P₂_in : inner ℝ P₁ P₂ = Real.cos x := by
      have h := (cos_sphericalDist_of_unit hP₁1 hP₂1).symm
      rw [sphericalDist_def, hdist_eq] at h
      exact h
    have hrel : Real.cos a ^ 2 * Real.cos x + Real.sin a ^ 2 = Real.cos x := by
      have h' : Real.cos a * Real.cos a * Real.cos x + Real.sin a * Real.sin a = Real.cos x := by
        calc Real.cos a * Real.cos a * Real.cos x + Real.sin a * Real.sin a
            = Real.cos a * Real.cos a * inner ℝ Q₁ Q₂ + Real.sin a * Real.sin a := by
                rw [hQ₁Q₂_in]
          _ = inner ℝ P₁ P₂ := (meridian_pt_inner_self hB1 hBQ₁ hBQ₂ a a).symm
          _ = Real.cos x := hP₁P₂_in
      linear_combination h'
    have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_mem_Ioo ⟨ha0, by linarith [Real.pi_pos]⟩
    have htrig : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
    have hfac : Real.sin a ^ 2 * (1 - Real.cos x) = 0 := by
      rw [show Real.cos a ^ 2 = 1 - Real.sin a ^ 2 from by linear_combination htrig] at hrel
      linear_combination hrel
    have hcos_eq1 : 1 - Real.cos x = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sq_pos_of_pos hsin_pos).ne'
    have hcosx_lt1 : Real.cos x < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hx0
    linarith
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hnot : ¬(b < a) := not_lt.mpr hab.le
    dsimp only [T]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hx0' : 0 < InnerProductGeometry.angle Q₂ Q₁ := by rwa [InnerProductGeometry.angle_comm]
    have hxpi2' : InnerProductGeometry.angle Q₂ Q₁ < Real.pi / 2 := by
      rwa [InnerProductGeometry.angle_comm]
    have hdist_eq' : InnerProductGeometry.angle P₂ P₁ = InnerProductGeometry.angle Q₂ Q₁ := by
      rw [InnerProductGeometry.angle_comm P₂ P₁, InnerProductGeometry.angle_comm Q₂ Q₁]
      exact hdist_eq
    obtain ⟨hTsph, hBT, hspan, hsum2, hsum1⟩ := lemma1_spherical_arc_sum hB hQ₂ hQ₁ hBQ₂ hBQ₁
      hx0' hxpi2' ha0 hab hb hdist_eq'
    rw [Set.pair_comm] at hspan
    exact ⟨hTsph, hBT, hspan, hsum1, hsum2⟩
  · dsimp only [T]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]
    exact lemma1_spherical_arc_sum hB hQ₁ hQ₂ hBQ₁ hBQ₂ hx0 hxpi2 hb0 hba ha hdist_eq

/-- **Lemma 2 (Section 4, sharp repaired identity)**: Under the conditions of Lemma 1, there exists
a small circle `(C, R)` of `S^2` circumscribed about `\triangle B P_1 P_2`, and any such small
circle has spherical radius `R` satisfying
`tan^2 R = (1/4) sec^2(\widehat{P_1 P_2}/2) sec^2(\widehat{B P_1}/2) sec^2(\widehat{B P_2}/2)`. -/
theorem lemma2_circumcircle_radius
    {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0)
    (hx0 : 0 < InnerProductGeometry.angle Q₁ Q₂)
    (hxpi2 : InnerProductGeometry.angle Q₁ Q₂ < Real.pi / 2)
    {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2)
    (hdist_eq : InnerProductGeometry.angle
      (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      InnerProductGeometry.angle Q₁ Q₂) :
    let P₁ := Real.cos a • Q₁ + Real.sin a • B
    let P₂ := Real.cos b • Q₂ + Real.sin b • B
    (∀ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      IsSphericalSmallCircle C R →
      MemSphericalSmallCircle C R B →
      MemSphericalSmallCircle C R P₁ →
      MemSphericalSmallCircle C R P₂ →
      Real.tan R ^ 2 =
        (1 / 4) *
          (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ ^ 2 *
          (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ ^ 2 *
          (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ ^ 2) ∧
    (∃ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      IsSphericalSmallCircle C R ∧
      MemSphericalSmallCircle C R B ∧
      MemSphericalSmallCircle C R P₁ ∧
      MemSphericalSmallCircle C R P₂) := by
  intro P₁ P₂
  obtain ⟨hB1, hQ₁1, hQ₂1, hP₁1, hP₂1⟩ := unit_meridian_norms hB hQ₁ hQ₂ hBQ₁ hBQ₂ P₁ P₂ rfl rfl
  set x := InnerProductGeometry.angle Q₁ Q₂
  obtain ⟨ha_pos, hb_lt, hcosa_pos, hcosb_pos, hsina_pos, hsinb_pos, hcos_lt,
    hcosa_lt1, hcosb_lt1, hden⟩ := trig_bounds_of_Ioo_pi_div_two hb0 hba ha
  have hsina_lt1 : Real.sin a < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl ha
  have hsinb_lt1 : Real.sin b < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hb_lt
  obtain ⟨hQ₁Q₂_in, _, hcosx⟩ :=
    meridian_arc_cos_eq hB hQ₁ hQ₂ hBQ₁ hBQ₂ hb0 hba ha hdist_eq
  have hcosx_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxpi2⟩
  have hsinx_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx0, by linarith [Real.pi_pos]⟩
  have hBP₁ : InnerProductGeometry.angle B P₁ = Real.pi / 2 - a :=
    meridian_pt_angle hB1 hQ₁1 hBQ₁ ha_pos.le ha.le
  have hBP₂ : InnerProductGeometry.angle B P₂ = Real.pi / 2 - b :=
    meridian_pt_angle hB1 hQ₂1 hBQ₂ hb0.le hb_lt.le
  set rhsVal :=
    (1 / 4) *
      (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ ^ 2 *
      (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ ^ 2 *
      (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ ^ 2
  have hrhs_eq : rhsVal = 2 / ((1 + Real.cos x) * (1 + Real.sin a) * (1 + Real.sin b)) := by
    dsimp [rhsVal]
    rw [hdist_eq, hBP₁, hBP₂]
    have hx_half : Real.cos (x / 2) ^ 2 = (1 + Real.cos x) / 2 := by
      rw [Real.cos_sq]
      ring
    have ha_half : Real.cos ((Real.pi / 2 - a) / 2) ^ 2 = (1 + Real.sin a) / 2 := by
      rw [Real.cos_sq]
      have h2 : 2 * ((Real.pi / 2 - a) / 2) = Real.pi / 2 - a := by ring
      rw [h2, Real.cos_pi_div_two_sub]
      ring
    have hb_half : Real.cos ((Real.pi / 2 - b) / 2) ^ 2 = (1 + Real.sin b) / 2 := by
      rw [Real.cos_sq]
      have h2 : 2 * ((Real.pi / 2 - b) / 2) = Real.pi / 2 - b := by ring
      rw [h2, Real.cos_pi_div_two_sub]
      ring
    rw [inv_pow, inv_pow, inv_pow, hx_half, ha_half, hb_half]
    have h1cx : 0 < 1 + Real.cos x := by linarith
    have h1sa : 0 < 1 + Real.sin a := by linarith
    have h1sb : 0 < 1 + Real.sin b := by linarith
    field_simp [h1cx.ne', h1sa.ne', h1sb.ne']
    ring
  have hrhs_pos : 0 < rhsVal := by
    rw [hrhs_eq]
    have h1cx : 0 < 1 + Real.cos x := by linarith
    have h1sa : 0 < 1 + Real.sin a := by linarith
    have h1sb : 0 < 1 + Real.sin b := by linarith
    positivity
  set cx := (1 - Real.sin a) / Real.cos a
  set cy := ((1 - Real.sin b) * Real.cos a - Real.cos x * Real.cos b * (1 - Real.sin a)) /
    (Real.sin x * Real.cos a * Real.cos b)
  have hquad_id : cx ^ 2 + cy ^ 2 = rhsVal := by
    rw [hrhs_eq]
    dsimp [cx, cy]
    have hsin_a2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq a
    have hsin_b2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq b
    have h1sa : 0 < 1 + Real.sin a := by linarith
    have h1sb : 0 < 1 + Real.sin b := by linarith
    have hsinx_sq' : Real.sin x ^ 2 =
        ((Real.cos b - Real.cos a) / (1 - Real.cos a * Real.cos b)) ^ 2 := by
      have h3 : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      rw [hcosx] at h3
      have hden' : 1 - Real.cos b * Real.cos a ≠ 0 := by linarith
      field_simp [hden.ne', hden'] at h3 ⊢
      rw [hsin_a2, hsin_b2] at h3
      linear_combination h3
    have hden' : 1 - Real.cos b * Real.cos a ≠ 0 := by linarith
    have hnum_pos : 0 < 1 - Real.cos a * Real.cos b + Real.sin a * Real.sin b := by positivity
    have hnum_pos' : 0 < 1 - Real.cos b * Real.cos a + Real.sin a * Real.sin b := by linarith
    have hsin_a3 : Real.sin a ^ 3 = Real.sin a * (1 - Real.cos a ^ 2) := by
      linear_combination Real.sin a * hsin_a2
    have hsin_a4 : Real.sin a ^ 4 = (1 - Real.cos a ^ 2) ^ 2 := by
      linear_combination (Real.sin a ^ 2 + 1 - Real.cos a ^ 2) * hsin_a2
    have hsin_a5 : Real.sin a ^ 5 = Real.sin a * (1 - Real.cos a ^ 2) ^ 2 := by
      linear_combination Real.sin a * hsin_a4
    have hsin_a6 : Real.sin a ^ 6 = (1 - Real.cos a ^ 2) ^ 3 := by
      calc Real.sin a ^ 6 = (Real.sin a ^ 2) ^ 3 := by ring
        _ = (1 - Real.cos a ^ 2) ^ 3 := by rw [hsin_a2]
    have hsin_b3 : Real.sin b ^ 3 = Real.sin b * (1 - Real.cos b ^ 2) := by
      linear_combination Real.sin b * hsin_b2
    have hsin_b4 : Real.sin b ^ 4 = (1 - Real.cos b ^ 2) ^ 2 := by
      linear_combination (Real.sin b ^ 2 + 1 - Real.cos b ^ 2) * hsin_b2
    rw [div_pow, div_pow, mul_pow, mul_pow, hsinx_sq', hcosx]
    field_simp [hcosa_pos.ne', hcosb_pos.ne', (sub_pos.mpr hcos_lt).ne',
      hden.ne', hden', hnum_pos.ne', hnum_pos', h1sa.ne', h1sb.ne']
    ring_nf
    rw [hsin_a6, hsin_a5, hsin_a4, hsin_a3, hsin_a2, hsin_b4, hsin_b3, hsin_b2]
    ring
  set E₂ := (Real.sin x)⁻¹ • (Q₂ - Real.cos x • Q₁)
  have hE₂1 : ‖E₂‖ = 1 := by
    have hsq : ‖E₂‖ ^ 2 = 1 ^ 2 := by
      dsimp [E₂]
      rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, inner_sub_left,
        inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right]
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hQ₁1, hQ₂1]
      rw [real_inner_comm Q₁ Q₂, hQ₁Q₂_in]
      have h3 : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      field_simp [hsinx_pos.ne']
      linear_combination -h3
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hBE₂ : inner ℝ B E₂ = 0 := by
    dsimp [E₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hBQ₁, hBQ₂]
    ring
  have hQ₁E₂ : inner ℝ Q₁ E₂ = 0 := by
    dsimp [E₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hQ₁1, hQ₁Q₂_in]
    ring
  have hQ₂_decomp : Q₂ = Real.cos x • Q₁ + Real.sin x • E₂ := by
    dsimp [E₂]
    rw [smul_smul, mul_inv_cancel₀ hsinx_pos.ne', one_smul]
    abel
  have hinner_basis_left : ∀ (u v w : ℝ) (Z : EuclideanSpace ℝ (Fin 3)),
      inner ℝ (u • Q₁ + v • E₂ + w • B) Z =
        u * inner ℝ Q₁ Z + v * inner ℝ E₂ Z + w * inner ℝ B Z := by
    intro u v w Z
    rw [inner_add_left, inner_add_left,
      inner_smul_left (x := Q₁) (y := Z) u,
      inner_smul_left (x := E₂) (y := Z) v,
      inner_smul_left (x := B) (y := Z) w]
    simp only [RCLike.conj_to_real]
  have hbasis_norm : ∀ u v w : ℝ,
      ‖u • Q₁ + v • E₂ + w • B‖ ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
    intro u v w
    rw [← real_inner_self_eq_norm_sq, hinner_basis_left]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hQ₁1, hE₂1, hB1,
      real_inner_comm Q₁ E₂, hQ₁E₂, real_inner_comm B Q₁, hBQ₁, real_inner_comm B E₂, hBE₂]
    ring
  refine ⟨?_, ?_⟩
  · intro C R hSC hCB hCP₁ hCP₂
    obtain ⟨hC_sph, hR0, hRpi2⟩ := hSC
    have hC1 : ‖C‖ = 1 := mem_sphere_zero_iff_norm.mp hC_sph
    have hcosR_pos : 0 < Real.cos R :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi2⟩
    have hin_B : inner ℝ C B = Real.cos R := by
      rw [← cos_sphericalDist_of_unit hC1 hB1, hCB.2]
    have hin_P₁ : inner ℝ C P₁ = Real.cos R := by
      rw [← cos_sphericalDist_of_unit hC1 hP₁1, hCP₁.2]
    have hin_P₂ : inner ℝ C P₂ = Real.cos R := by
      rw [← cos_sphericalDist_of_unit hC1 hP₂1, hCP₂.2]
    set c₁ := inner ℝ C Q₁
    set c₂ := inner ℝ C E₂
    have hc₁ : c₁ = Real.cos R * cx := by
      have h1 : Real.cos a * c₁ + Real.sin a * inner ℝ C B = Real.cos R := by
        have h := hin_P₁
        dsimp only [P₁] at h
        rw [inner_add_right,
          inner_smul_right (x := C) (y := Q₁) (Real.cos a),
          inner_smul_right (x := C) (y := B) (Real.sin a)] at h
        exact h
      rw [hin_B] at h1
      dsimp [cx]
      rw [mul_div_assoc', eq_div_iff hcosa_pos.ne']
      linarith
    have hc₂ : c₂ = Real.cos R * cy := by
      have h2 : Real.cos b * (Real.cos x * c₁ + Real.sin x * c₂) +
          Real.sin b * inner ℝ C B = Real.cos R := by
        have h := hin_P₂
        dsimp only [P₂] at h
        rw [hQ₂_decomp, inner_add_right,
          inner_smul_right (x := C) (y := Real.cos x • Q₁ + Real.sin x • E₂) (Real.cos b),
          inner_add_right,
          inner_smul_right (x := C) (y := Q₁) (Real.cos x),
          inner_smul_right (x := C) (y := E₂) (Real.sin x),
          inner_smul_right (x := C) (y := B) (Real.sin b)] at h
        exact h
      rw [hin_B, hc₁] at h2
      dsimp [cx, cy] at h2 ⊢
      have hden3 : Real.sin x * Real.cos a * Real.cos b ≠ 0 :=
        mul_ne_zero (mul_ne_zero hsinx_pos.ne' hcosa_pos.ne') hcosb_pos.ne'
      field_simp [hcosa_pos.ne', hden3] at h2 ⊢
      linarith
    set W := C - (c₁ • Q₁ + c₂ • E₂ + inner ℝ C B • B)
    have horth_Q₁ : inner ℝ W Q₁ = 0 := by
      dsimp only [W]
      rw [inner_sub_left, hinner_basis_left, real_inner_self_eq_norm_sq, hQ₁1,
        real_inner_comm Q₁ E₂, hQ₁E₂, hBQ₁]
      dsimp only [c₁]
      ring
    have horth_E₂ : inner ℝ W E₂ = 0 := by
      dsimp only [W]
      rw [inner_sub_left, hinner_basis_left, real_inner_self_eq_norm_sq, hE₂1,
        hQ₁E₂, hBE₂]
      dsimp only [c₂]
      ring
    have horth_B : inner ℝ W B = 0 := by
      dsimp only [W]
      rw [inner_sub_left, hinner_basis_left, real_inner_self_eq_norm_sq, hB1,
        real_inner_comm B Q₁, hBQ₁, real_inner_comm B E₂, hBE₂]
      ring
    have hW0 : W = 0 := by
      by_contra hW
      have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
      set e₄ := ‖W‖⁻¹ • W
      have he₄1 : ‖e₄‖ = 1 := by
        dsimp [e₄]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hW_pos,
          inv_mul_cancel₀ hW_pos.ne']
      have horth : Orthonormal ℝ ![Q₁, E₂, B, e₄] := by
        rw [orthonormal_iff_ite]
        intro i j
        have he₄Q₁ : inner ℝ e₄ Q₁ = 0 := by
          dsimp [e₄]; rw [inner_smul_left, horth_Q₁, mul_zero]
        have he₄E₂ : inner ℝ e₄ E₂ = 0 := by
          dsimp [e₄]; rw [inner_smul_left, horth_E₂, mul_zero]
        have he₄B : inner ℝ e₄ B = 0 := by
          dsimp [e₄]; rw [inner_smul_left, horth_B, mul_zero]
        fin_cases i <;> fin_cases j <;>
          simp [hQ₁1, hE₂1, hB1, he₄1, hQ₁E₂, hBQ₁, hBE₂, he₄Q₁, he₄E₂, he₄B,
            real_inner_comm Q₁ E₂, real_inner_comm B Q₁, real_inner_comm B E₂,
            real_inner_comm e₄ Q₁, real_inner_comm e₄ E₂, real_inner_comm e₄ B]
      have hcard := horth.linearIndependent.fintype_card_le_finrank
      simp at hcard
    have hC_eq' : C = c₁ • Q₁ + c₂ • E₂ + inner ℝ C B • B := sub_eq_zero.mp hW0
    have hnorm1 : c₁ ^ 2 + c₂ ^ 2 + inner ℝ C B ^ 2 = 1 := by
      rw [← hbasis_norm, ← hC_eq', hC1, one_pow]
    rw [hc₁, hc₂, hin_B] at hnorm1
    have hcosR_eq : Real.cos R ^ 2 * (1 + rhsVal) = 1 := by
      have hq' : cx ^ 2 + cy ^ 2 = rhsVal := hquad_id
      calc Real.cos R ^ 2 * (1 + rhsVal)
          = Real.cos R ^ 2 * (1 + (cx ^ 2 + cy ^ 2)) := by rw [hq']
        _ = (Real.cos R * cx) ^ 2 + (Real.cos R * cy) ^ 2 + Real.cos R ^ 2 := by ring
        _ = 1 := hnorm1
    have htrigR : Real.sin R ^ 2 + Real.cos R ^ 2 = 1 := Real.sin_sq_add_cos_sq R
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcosR_pos.ne']
    linear_combination htrigR - hcosR_eq
  · set R := Real.arctan (Real.sqrt rhsVal)
    have hR0 : 0 < R := Real.arctan_pos.mpr (Real.sqrt_pos.mpr hrhs_pos)
    have hRpi2 : R < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have htanR : Real.tan R = Real.sqrt rhsVal := Real.tan_arctan _
    have htanR_sq : Real.tan R ^ 2 = rhsVal := by
      rw [htanR, Real.sq_sqrt hrhs_pos.le]
    have hcosR_pos : 0 < Real.cos R :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRpi2⟩
    have hcosR_sq : Real.cos R ^ 2 * (1 + rhsVal) = 1 := by
      rw [← htanR_sq, Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcosR_pos.ne']
      linear_combination Real.sin_sq_add_cos_sq R
    set C := (Real.cos R * cx) • Q₁ + (Real.cos R * cy) • E₂ + Real.cos R • B
    have hC_def : C = (Real.cos R * cx) • Q₁ + (Real.cos R * cy) • E₂ + Real.cos R • B := rfl
    have hC1 : ‖C‖ = 1 := by
      have hsq : ‖C‖ ^ 2 = 1 ^ 2 := by
        rw [hC_def, hbasis_norm]
        linear_combination Real.cos R ^ 2 * hquad_id + hcosR_sq
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hin_CB : inner ℝ C B = Real.cos R := by
      rw [hC_def, hinner_basis_left, real_inner_self_eq_norm_sq, hB1, real_inner_comm B Q₁, hBQ₁,
        real_inner_comm B E₂, hBE₂]
      ring
    have hin_CQ₁ : inner ℝ C Q₁ = Real.cos R * cx := by
      rw [hC_def, hinner_basis_left, real_inner_self_eq_norm_sq, hQ₁1, real_inner_comm Q₁ E₂, hQ₁E₂,
        hBQ₁]
      ring
    have hin_CE₂ : inner ℝ C E₂ = Real.cos R * cy := by
      rw [hC_def, hinner_basis_left, real_inner_self_eq_norm_sq, hE₂1, hQ₁E₂, hBE₂]
      ring
    have hP₁_def : P₁ = Real.cos a • Q₁ + Real.sin a • B := rfl
    have hP₂_def : P₂ = Real.cos b • Q₂ + Real.sin b • B := rfl
    refine ⟨C, R, ⟨mem_sphere_zero_iff_norm.mpr hC1, hR0, hRpi2⟩, ?_, ?_, ?_⟩
    · refine ⟨hB, sphericalDist_eq_of_cos_eq hC1 hB1 hR0.le (by linarith [Real.pi_pos]) hin_CB⟩
    · refine ⟨mem_sphere_zero_iff_norm.mpr hP₁1,
        sphericalDist_eq_of_cos_eq hC1 hP₁1 hR0.le (by linarith [Real.pi_pos]) ?_⟩
      rw [hP₁_def, inner_add_right,
        inner_smul_right (x := C) (y := Q₁) (Real.cos a),
        inner_smul_right (x := C) (y := B) (Real.sin a),
        hin_CQ₁, hin_CB]
      dsimp [cx]
      field_simp [hcosa_pos.ne']
      ring
    · refine ⟨mem_sphere_zero_iff_norm.mpr hP₂1,
        sphericalDist_eq_of_cos_eq hC1 hP₂1 hR0.le (by linarith [Real.pi_pos]) ?_⟩
      rw [hP₂_def, hQ₂_decomp, inner_add_right,
        inner_smul_right (x := C) (y := Real.cos x • Q₁ + Real.sin x • E₂) (Real.cos b),
        inner_add_right,
        inner_smul_right (x := C) (y := Q₁) (Real.cos x),
        inner_smul_right (x := C) (y := E₂) (Real.sin x),
        inner_smul_right (x := C) (y := B) (Real.sin b),
        hin_CQ₁, hin_CE₂, hin_CB]
      dsimp [cx, cy]
      have hden3 : Real.sin x * Real.cos a * Real.cos b ≠ 0 :=
        mul_ne_zero (mul_ne_zero hsinx_pos.ne' hcosa_pos.ne') hcosb_pos.ne'
      field_simp [hcosa_pos.ne', hden3]
      ring

/-- **Canonical `SphericalSimplex.IsCircumsphere` bridge for Lemma 2**: Under the hypotheses of
`lemma2_circumcircle_radius`, the vertices `(B, P₁, P₂)` form a nondegenerate
`InnerProductGeometry.SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3` whose canonical circumsphere
predicate `U.IsCircumsphere C R` is equivalent to `IsSphericalSmallCircle C R` containing
`B, P₁, P₂`, admits a unique `(C, R)`, and satisfies the sharp `\sec^2` radius identity. -/
theorem lemma2_isCircumsphere
    {B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)}
    (hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hBQ₁ : inner ℝ B Q₁ = 0) (hBQ₂ : inner ℝ B Q₂ = 0)
    (hx0 : 0 < InnerProductGeometry.angle Q₁ Q₂)
    (hxpi2 : InnerProductGeometry.angle Q₁ Q₂ < Real.pi / 2)
    {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha : a < Real.pi / 2)
    (hdist_eq : InnerProductGeometry.angle
      (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
      InnerProductGeometry.angle Q₁ Q₂) :
    let P₁ := Real.cos a • Q₁ + Real.sin a • B
    let P₂ := Real.cos b • Q₂ + Real.sin b • B
    ∃ U : InnerProductGeometry.SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3,
      U.vertices = ![B, P₁, P₂] ∧
      U.IsNondegenerate ∧
      (∀ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        U.IsCircumsphere C R ↔
          IsSphericalSmallCircle C R ∧
          MemSphericalSmallCircle C R B ∧
          MemSphericalSmallCircle C R P₁ ∧
          MemSphericalSmallCircle C R P₂) ∧
      (∃! p : EuclideanSpace ℝ (Fin 3) × ℝ, U.IsCircumsphere p.1 p.2) ∧
      (∀ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        U.IsCircumsphere C R →
        Real.tan R ^ 2 =
          (1 / 4) *
            (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ ^ 2 *
            (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ ^ 2 *
            (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ ^ 2) := by
  intro P₁ P₂
  obtain ⟨hB1, hQ₁1, hQ₂1, hP₁1, hP₂1⟩ := unit_meridian_norms hB hQ₁ hQ₂ hBQ₁ hBQ₂ P₁ P₂ rfl rfl
  set x := InnerProductGeometry.angle Q₁ Q₂
  obtain ⟨_, hb_lt, hcosa_pos, hcosb_pos, _, _, _, _, _, _⟩ :=
    trig_bounds_of_Ioo_pi_div_two hb0 hba ha
  obtain ⟨hQ₁Q₂_in, hP₁P₂_in, _⟩ :=
    meridian_arc_cos_eq hB hQ₁ hQ₂ hBQ₁ hBQ₂ hb0 hba ha hdist_eq
  change inner ℝ Q₁ Q₂ = Real.cos x at hQ₁Q₂_in
  change inner ℝ P₁ P₂ = Real.cos x at hP₁P₂_in
  have hsinx_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo ⟨hx0, by linarith [Real.pi_pos]⟩
  have hcosx_lt1 : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hx0
  have hsina_lt1 : Real.sin a < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl ha
  have hsinb_lt1 : Real.sin b < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hb_lt
  have hBP₁_ne : B ≠ P₁ := by
    intro h
    have hin : inner ℝ B P₁ = Real.sin a := by
      dsimp only [P₁]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hBQ₁, real_inner_self_eq_norm_sq,
        hB1]
      ring
    rw [← h, real_inner_self_eq_norm_sq, hB1, one_pow] at hin
    linarith
  have hBP₂_ne : B ≠ P₂ := by
    intro h
    have hin : inner ℝ B P₂ = Real.sin b := by
      dsimp only [P₂]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hBQ₂, real_inner_self_eq_norm_sq,
        hB1]
      ring
    rw [← h, real_inner_self_eq_norm_sq, hB1, one_pow] at hin
    linarith
  have hP₁P₂_ne : P₁ ≠ P₂ := by
    intro h
    rw [← h, real_inner_self_eq_norm_sq, hP₁1, one_pow] at hP₁P₂_in
    linarith
  let U : InnerProductGeometry.SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3 :=
    { vertices := ![B, P₁, P₂]
      norm_vertices := fun i ↦ by fin_cases i <;> simp [hB1, hP₁1, hP₂1]
      injective_vertices := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hBP₁_ne
        · exact absurd hij hBP₂_ne
        · exact absurd hij.symm hBP₁_ne
        · rfl
        · exact absurd hij hP₁P₂_ne
        · exact absurd hij.symm hBP₂_ne
        · exact absurd hij.symm hP₁P₂_ne
        · rfl }
  have hU_nondeg : U.IsNondegenerate := by
    rw [InnerProductGeometry.SphericalSimplex.isNondegenerate_iff, Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • B + g 1 • P₁ + g 2 • P₂ = 0 at hg
    let w : EuclideanSpace ℝ (Fin 3) := Q₂ - Real.cos x • Q₁
    have hwB : inner ℝ B w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, hBQ₂, hBQ₁]
      ring
    have hwQ₁ : inner ℝ Q₁ w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, hQ₁Q₂_in, real_inner_self_eq_norm_sq, hQ₁1]
      ring
    have hwQ₂ : inner ℝ Q₂ w = Real.sin x ^ 2 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hQ₂1,
        real_inner_comm Q₁ Q₂, hQ₁Q₂_in]
      linear_combination -Real.sin_sq_add_cos_sq x
    have hg2 : g 2 = 0 := by
      have h0 : inner ℝ (g 0 • B + g 1 • P₁ + g 2 • P₂) w = 0 := by
        rw [hg, inner_zero_left]
      dsimp only [P₁, P₂] at h0
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left] at h0
      simp only [RCLike.conj_to_real, hwB, hwQ₁, hwQ₂] at h0
      have hfac : g 2 * (Real.cos b * Real.sin x ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right
        (mul_ne_zero hcosb_pos.ne' (sq_pos_of_pos hsinx_pos).ne')
    have hg1 : g 1 = 0 := by
      have h0 : inner ℝ (g 0 • B + g 1 • P₁ + g 2 • P₂) Q₁ = 0 := by
        rw [hg, inner_zero_left]
      rw [hg2, zero_smul, add_zero] at h0
      dsimp only [P₁] at h0
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_smul_left,
        inner_smul_left] at h0
      simp only [RCLike.conj_to_real, hBQ₁, real_inner_self_eq_norm_sq, hQ₁1] at h0
      have hfac : g 1 * Real.cos a = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right hcosa_pos.ne'
    have hg0 : g 0 = 0 := by
      have h0 : inner ℝ (g 0 • B + g 1 • P₁ + g 2 • P₂) B = 0 := by
        rw [hg, inner_zero_left]
      rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero, inner_smul_left,
        real_inner_self_eq_norm_sq, hB1] at h0
      simp only [RCLike.conj_to_real] at h0
      linarith
    intro i
    fin_cases i <;> assumption
  have hbridge : ∀ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      U.IsCircumsphere C R ↔
        IsSphericalSmallCircle C R ∧
        MemSphericalSmallCircle C R B ∧
        MemSphericalSmallCircle C R P₁ ∧
        MemSphericalSmallCircle C R P₂ := by
    intro C R
    rw [InnerProductGeometry.SphericalSimplex.isCircumsphere_iff, isSphericalSmallCircle_def,
      memSphericalSmallCircle_def, memSphericalSmallCircle_def, memSphericalSmallCircle_def,
      mem_unitSphere_iff]
    constructor
    · rintro ⟨hC1, hR0, hRpi2, hin⟩
      have hinB : inner ℝ B C = Real.cos R := hin 0
      have hinP₁ : inner ℝ P₁ C = Real.cos R := hin 1
      have hinP₂ : inner ℝ P₂ C = Real.cos R := hin 2
      refine ⟨⟨hC1, hR0, hRpi2⟩,
        ⟨hB, sphericalDist_eq_of_cos_eq hC1 hB1 hR0.le (by linarith [Real.pi_pos])
          (by rw [real_inner_comm, hinB])⟩,
        ⟨mem_sphere_zero_iff_norm.mpr hP₁1,
          sphericalDist_eq_of_cos_eq hC1 hP₁1 hR0.le (by linarith [Real.pi_pos])
            (by rw [real_inner_comm, hinP₁])⟩,
        ⟨mem_sphere_zero_iff_norm.mpr hP₂1,
          sphericalDist_eq_of_cos_eq hC1 hP₂1 hR0.le (by linarith [Real.pi_pos])
            (by rw [real_inner_comm, hinP₂])⟩⟩
    · rintro ⟨⟨hC1, hR0, hRpi2⟩, ⟨_, hdB⟩, ⟨_, hdP₁⟩, ⟨_, hdP₂⟩⟩
      refine ⟨hC1, hR0, hRpi2, fun i ↦ ?_⟩
      fin_cases i
      · change inner ℝ B C = Real.cos R
        rw [real_inner_comm, ← cos_sphericalDist_of_unit hC1 hB1, hdB]
      · change inner ℝ P₁ C = Real.cos R
        rw [real_inner_comm, ← cos_sphericalDist_of_unit hC1 hP₁1, hdP₁]
      · change inner ℝ P₂ C = Real.cos R
        rw [real_inner_comm, ← cos_sphericalDist_of_unit hC1 hP₂1, hdP₂]
  have hrad := (lemma2_circumcircle_radius hB hQ₁ hQ₂ hBQ₁ hBQ₂ hx0 hxpi2 hb0 hba ha hdist_eq).1
  refine ⟨U, rfl, hU_nondeg, hbridge, hU_nondeg.existsUnique_isCircumsphere (by decide), ?_⟩
  intro C R hcirc
  obtain ⟨hSC, hCB, hCP₁, hCP₂⟩ := (hbridge C R).mp hcirc
  exact hrad C R hSC hCB hCP₁ hCP₂

/-- **Counterexample to printed Lemma 2 formula (`untitled-2.tex` line 394)**: There exist
unit-sphere points `B, Q_1, Q_2` and meridian angles `0 < b < a < \pi / 2` satisfying every
hypothesis of Lemma 1 (and Lemma 2) such that the circumscribed small circle `(C, R)` about
`\triangle B P_1 P_2` violates the printed `\sec^4` identity
`\tan^2 R = \frac{1}{4}\sec^4(\widehat{P_1 P_2}/2)`
`\sec^4(\widehat{B P_1}/2)\sec^4(\widehat{B P_2}/2)`. -/
theorem lemma2_paper_statement_false :
    ∃ (B Q₁ Q₂ : EuclideanSpace ℝ (Fin 3)) (a b : ℝ),
      B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      inner ℝ B Q₁ = 0 ∧
      inner ℝ B Q₂ = 0 ∧
      0 < InnerProductGeometry.angle Q₁ Q₂ ∧
      InnerProductGeometry.angle Q₁ Q₂ < Real.pi / 2 ∧
      0 < b ∧ b < a ∧ a < Real.pi / 2 ∧
      InnerProductGeometry.angle
        (Real.cos a • Q₁ + Real.sin a • B) (Real.cos b • Q₂ + Real.sin b • B) =
        InnerProductGeometry.angle Q₁ Q₂ ∧
      let P₁ := Real.cos a • Q₁ + Real.sin a • B
      let P₂ := Real.cos b • Q₂ + Real.sin b • B
      ∃ (C : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        IsSphericalSmallCircle C R ∧
        MemSphericalSmallCircle C R B ∧
        MemSphericalSmallCircle C R P₁ ∧
        MemSphericalSmallCircle C R P₂ ∧
        Real.tan R ^ 2 ≠
          (1 / 4) *
            (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ ^ 4 *
            (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ ^ 4 *
            (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ ^ 4 := by
  have hb0 : (0 : ℝ) < Real.pi / 6 := by linarith [Real.pi_pos]
  have hba : (Real.pi / 6 : ℝ) < Real.pi / 3 := by linarith [Real.pi_pos]
  have ha : (Real.pi / 3 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨x, ⟨hx0, hxpi2⟩, hcosx, _⟩ := lemma1_exists_arc_angle hb0 hba ha
  let B := northPoleB
  let Q₁ := equatorA
  let Q₂ := equatorPt x
  have hB : B ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := northPoleB_mem_sphere
  have hQ₁ : Q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := equatorA_mem_sphere
  have hQ₂ : Q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := equatorPt_mem_sphere x
  have hBQ₁ : inner ℝ B Q₁ = 0 := by
    dsimp only [B, Q₁]
    rw [northPoleB_def, equatorA_def, inner_spacePt]
    ring
  have hBQ₂ : inner ℝ B Q₂ = 0 := by
    dsimp only [B, Q₂]
    rw [northPoleB_def, equatorPt_def, inner_spacePt]
    ring
  have hang_Q : InnerProductGeometry.angle Q₁ Q₂ = x := by
    refine sphericalDist_eq_of_cos_eq norm_equatorA (norm_equatorPt x) hx0.le
      (by linarith [Real.pi_pos]) ?_
    rw [equatorA_def, equatorPt_def, inner_spacePt]
    ring
  let P₁ := Real.cos (Real.pi / 3) • Q₁ + Real.sin (Real.pi / 3) • B
  let P₂ := Real.cos (Real.pi / 6) • Q₂ + Real.sin (Real.pi / 6) • B
  have hP₁1 : ‖P₁‖ = 1 := meridian_pt_norm_eq_one norm_northPoleB norm_equatorA hBQ₁ _
  have hP₂1 : ‖P₂‖ = 1 := meridian_pt_norm_eq_one norm_northPoleB (norm_equatorPt x) hBQ₂ _
  have hdist_eq : InnerProductGeometry.angle P₁ P₂ = InnerProductGeometry.angle Q₁ Q₂ := by
    rw [hang_Q]
    refine sphericalDist_eq_of_cos_eq hP₁1 hP₂1 hx0.le (by linarith [Real.pi_pos]) ?_
    dsimp only [P₁, P₂]
    rw [meridian_pt_inner_self norm_northPoleB hBQ₁ hBQ₂]
    have hQ₁Q₂_in : inner ℝ Q₁ Q₂ = Real.cos x := by
      dsimp only [Q₁, Q₂]
      rw [equatorA_def, equatorPt_def, inner_spacePt]
      ring
    rw [hQ₁Q₂_in, hcosx]
    obtain ⟨_, _, _, _, _, _, _, _, _, hden⟩ := trig_bounds_of_Ioo_pi_div_two hb0 hba ha
    field_simp [hden.ne']
    ring
  obtain ⟨huniq, C, R, hSC, hCB, hCP₁, hCP₂⟩ := lemma2_circumcircle_radius
    hB hQ₁ hQ₂ hBQ₁ hBQ₂ (by rw [hang_Q]; exact hx0) (by rw [hang_Q]; exact hxpi2)
    hb0 hba ha hdist_eq
  refine ⟨B, Q₁, Q₂, Real.pi / 3, Real.pi / 6, hB, hQ₁, hQ₂, hBQ₁, hBQ₂,
    by rw [hang_Q]; exact hx0, by rw [hang_Q]; exact hxpi2, hb0, hba, ha, hdist_eq,
    C, R, hSC, hCB, hCP₁, hCP₂, ?_⟩
  rw [huniq C R hSC hCB hCP₁ hCP₂]
  have hBP₁ : InnerProductGeometry.angle B P₁ = Real.pi / 2 - Real.pi / 3 :=
    meridian_pt_angle norm_northPoleB norm_equatorA hBQ₁ (by linarith [Real.pi_pos]) ha.le
  have hBP₂ : InnerProductGeometry.angle B P₂ = Real.pi / 2 - Real.pi / 6 :=
    meridian_pt_angle norm_northPoleB (norm_equatorPt x) hBQ₂ hb0.le (by linarith [Real.pi_pos])
  have hsec_gt : ∀ α : ℝ, 0 < α → α < Real.pi / 2 → 1 < (Real.cos α)⁻¹ := by
    intro α hα0 hαpi2
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi2⟩
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hα0
    exact (one_lt_inv₀ hcos_pos).mpr hcos_lt
  have hs1 : 1 < (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ := by
    rw [hdist_eq, hang_Q]
    exact hsec_gt (x / 2) (by linarith) (by linarith)
  have hs2 : 1 < (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ := by
    rw [hBP₁]
    exact hsec_gt _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs3 : 1 < (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ := by
    rw [hBP₂]
    exact hsec_gt _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsq_lt4 : ∀ s : ℝ, 1 < s → s ^ 2 < s ^ 4 := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hs2 : 1 < s ^ 2 := by nlinarith
    nlinarith
  have hlt :
      (1 / 4 : ℝ) *
        (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ ^ 2 *
        (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ ^ 2 *
        (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ ^ 2 <
      (1 / 4 : ℝ) *
        (Real.cos (InnerProductGeometry.angle P₁ P₂ / 2))⁻¹ ^ 4 *
        (Real.cos (InnerProductGeometry.angle B P₁ / 2))⁻¹ ^ 4 *
        (Real.cos (InnerProductGeometry.angle B P₂ / 2))⁻¹ ^ 4 := by
    have h1 := hsq_lt4 _ hs1
    have h2 := hsq_lt4 _ hs2
    have h3 := hsq_lt4 _ hs3
    have h12 := mul_lt_mul'' h1 h2 (sq_nonneg _) (sq_nonneg _)
    have h123 := mul_lt_mul'' h12 h3 (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith
  exact hlt.ne

end Papers.arxiv_2305_07873

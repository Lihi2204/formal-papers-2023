module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergei Drozdov, "Egan conjecture holds",
arXiv:2310.10816 (arXiv:2310.10816v2, 2023-10-16), https://arxiv.org/abs/2310.10816v2.
Original paper copyright © 2023 Sergei Drozdov, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see Section 5
of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.Geometry.Sphere.PolarDuality
public import Papers.arxiv_2310_10816.LorentzNullCone
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical Polar Simplex Inequality and Spherical Grace–Danielsson Inequality

This module formalizes Section 2 (Step 1, Step 2, and the main theorem `\label{th:main}`,
including the `n = 3` Cho–Naranjo equality `\eqref{spherical}`) and Section 3 (Corollary
`\label{cor:sphgd}`) of Sergei Drozdov's paper `arXiv:2310.10816v2`:

1. **Circumradius sum bound (`circumradius_add_gt_angle_add_pi_div_two`, `\eqref{eq:betagamma2}`)**:
   for mutually polar spherical simplices `U, V` in `ℝ^n` (`3 ≤ n`) with circumscribed spheres
   `(O_u, β)` and `(O_v, γ)`, the central angle `α = angle O_u O_v` satisfies
   `α + π / 2 < β + γ`, hence `α < π / 2`, `1 < tan β * tan γ`, and
   `(tan β + tan γ) * sin α < (tan β * tan γ - 1) * cos α`.
2. **Orthonormal frame alignment (`exists_orthonormalFrame_circumcenters`)**: aligns `O_u` with
   `e_0` and `O_v` with `cos α • e_0 + sin α • e_1`, translating mutual polarity and circumsphere
   radii into the Lorentz null-cone matrix hypotheses of `LorentzSVD` and `LorentzNullCone`.
3. **Main spherical polar simplex inequality (`spherical_polar_simplex_inequality`,
   `spherical_polar_simplex_inequality_of_finrank`)**:
   `n - 2 ≤ √((b * c - 1)² * cos² α - (b + c)² * sin² α)` for `3 ≤ n`, with exact equality `= 1`
   when `n = 3` (`spherical_polar_simplex_eq_three`) and equivalence to the Cho–Naranjo spherical
   triangle identity `sin² (R - r) - sin² r * cos² R = sin² d` (`cho_naranjo_spherical_triangle_eq`,
   `\eqref{spherical}`).
4. **Spherical Grace–Danielsson inequality (`spherical_grace_danielsson_inequality`)**: for a
nondegenerate `(n + 1)`-vertex spherical simplex on `S^n`
   (`2 ≤ n`), `d² ≤ (R - n * r) * (R + (n - 2) * r)` for `R = tan β`, `r = tan Γ`, `d = tan α`,
   with strict inequality `d² < (R - n * r) * (R + (n - 2) * r)` whenever `O ≠ I`
   (`spherical_grace_danielsson_strict_of_ne`), and equality `0 = 0` on
   `stdOrthonormalSphericalSimplex (n + 1)`
   (`stdOrthonormalSphericalSimplex_grace_danielsson_eq_zero`).

## Main declarations (in namespace `Papers.arxiv_2310_10816`)

* `circumradius_add_gt_angle_add_pi_div_two`, `angle_circumcenters_lt_pi_div_two`,
  `one_lt_tan_circumradius_mul`, `tan_circumradius_add_mul_sin_lt`.
* `exists_orthonormalFrame_circumcenters`.
* `spherical_polar_simplex_inequality`, `spherical_polar_simplex_inequality_of_finrank`,
  `spherical_polar_simplex_eq_three`, `cho_naranjo_spherical_triangle_eq`.
* `spherical_grace_danielsson_inequality`, `spherical_grace_danielsson_strict_of_ne`,
  `stdOrthonormalSphericalSimplex_grace_danielsson_eq_zero`.

## Source correspondence

* Section 2, Step 1 (`\eqref{eq:betagamma}`, `\eqref{eq:betagamma2}`, `\eqref{eq:ineq1}`,
  `\eqref{eq:ineq2}`, `\eqref{eq:ineq3}`): `circumradius_add_gt_angle_add_pi_div_two`,
  `angle_circumcenters_lt_pi_div_two`, `one_lt_tan_circumradius_mul`,
  `tan_circumradius_add_mul_sin_lt`.
* Section 2, Step 2 (`\eqref{eq:cosbeta}`, `\eqref{eq:sinbeta}`, `\eqref{eq:btan}`,
  `\eqref{eq:polarity}`, `\eqref{eq:pause}`): `exists_orthonormalFrame_circumcenters` and the
  matrix reduction inside `spherical_polar_simplex_inequality`.
* Section 2, Theorem `\label{th:main}` and Step 6 (`\eqref{spherical}`):
  `spherical_polar_simplex_inequality`, `spherical_polar_simplex_inequality_of_finrank`,
  `spherical_polar_simplex_eq_three`, `cho_naranjo_spherical_triangle_eq`.
* Section 3, Corollary `\label{cor:sphgd}`: `spherical_grace_danielsson_inequality`,
  `spherical_grace_danielsson_strict_of_ne`,
  `stdOrthonormalSphericalSimplex_grace_danielsson_eq_zero`.

## Formalization Notes

* In `arXiv:2310.10816v2`, Section 3, Corollary `\label{cor:sphgd}`, the paper asserts strict
  inequality `(R - n * r) * (R + (n - 2) * r) > d²` from `(R - r)² - (1 + R * r)² * d² ≥
  (n - 1)² * (1 + d²) * r²` by invoking `1 + d² > 1`. When the circumcenter and incenter
  coincide (`O = I`, so `α = 0` and `d = 0`), as on `stdOrthonormalSphericalSimplex (n + 1)` where
  `R = √n`, `r = (√n)⁻¹`, and `d = 0`, one has `1 + d² = 1` and
  `(R - n * r) * (R + (n - 2) * r) = 0 = d²`
  (`stdOrthonormalSphericalSimplex_grace_danielsson_eq_zero`).
  `spherical_grace_danielsson_inequality` proves the sharp non-strict inequality
  `d² ≤ (R - n * r) * (R + (n - 2) * r)`, and `spherical_grace_danielsson_strict_of_ne`
  establishes strict inequality when `O ≠ I`.
-/

@[expose] public section

namespace Papers.arxiv_2310_10816

open InnerProductGeometry Matrix
open scoped InnerProductSpace

/-! ### 1. Step 1: Three Weak Inequalities (`\eqref{eq:betagamma2}` – `\eqref{eq:ineq3}`) -/

private lemma exists_unit_ortho_fin {n : ℕ} (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 := by
  have hfin : 1 ≤ Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin n))))
    have hle : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin n)))) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  have hne : (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin n))))ᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem, mul_zero]

private lemma inner_gt_cos_circumradius_of_angle_eq {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ)
    {t : EuclideanSpace ℝ (Fin n)} (ht : ‖t‖ = 1)
    (htOv : InnerProductGeometry.angle t O_v = Real.pi / 2 - γ) :
    Real.cos β < ⟪t, O_u⟫_ℝ := by
  have hinner_tOv : ⟪t, O_v⟫_ℝ = Real.sin γ := by
    have h := InnerProductGeometry.cos_angle t O_v
    rw [ht, hV.norm_eq_one, mul_one, div_one, htOv, Real.cos_pi_div_two_sub] at h
    exact h.symm
  have hang_le : ∀ i : Fin n, InnerProductGeometry.angle t (V.vertices i) ≤ Real.pi / 2 := by
    intro i
    calc
      InnerProductGeometry.angle t (V.vertices i)
          ≤ InnerProductGeometry.angle t O_v + InnerProductGeometry.angle O_v (V.vertices i) :=
            InnerProductGeometry.angle_le_angle_add_angle t O_v (V.vertices i)
      _ = Real.pi / 2 := by
            rw [htOv, InnerProductGeometry.angle_comm, hV.angle_eq i]; ring
  have hinner_nonneg : ∀ i : Fin n, 0 ≤ ⟪t, V.vertices i⟫_ℝ := fun i ↦ by
    have h := InnerProductGeometry.cos_angle t (V.vertices i)
    rw [ht, V.norm_vertices_apply, mul_one, div_one] at h
    rw [← h]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [InnerProductGeometry.angle_nonneg t (V.vertices i), Real.pi_pos], hang_le i⟩
  have hzero_unique : ∀ i j : Fin n, ⟪t, V.vertices i⟫_ℝ = 0 → ⟪t, V.vertices j⟫_ℝ = 0 → i = j := by
    intro i j hi hj
    let w : EuclideanSpace ℝ (Fin n) := (Real.cos γ)⁻¹ • (t - Real.sin γ • O_v)
    have hw_orth : ⟪O_v, w⟫_ℝ = 0 := by
      simp only [w, real_inner_smul_right, inner_sub_right, hV.norm_eq_one,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm, hinner_tOv]
      ring
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      have hsub_sq : ‖t - Real.sin γ • O_v‖ ^ 2 = Real.cos γ ^ 2 := by
        rw [norm_sub_sq_real, ht, norm_smul, Real.norm_of_nonneg hV.sin_pos.le,
          hV.norm_eq_one, mul_one, real_inner_smul_right, hinner_tOv]
        linear_combination -Real.sin_sq_add_cos_sq γ
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.cos_pos.le), mul_pow, inv_pow,
        hsub_sq, inv_mul_cancel₀ (pow_ne_zero 2 hV.cos_pos.ne')]
    have hv_eq : ∀ k : Fin n, ⟪t, V.vertices k⟫_ℝ = 0 →
        V.vertices k = Real.cos γ • O_v - Real.sin γ • w := by
      intro k hk
      have hwk : ⟪w, V.vertices k⟫_ℝ = -Real.sin γ := by
        have htk : ⟪t - Real.sin γ • O_v, V.vertices k⟫_ℝ = -Real.sin γ * Real.cos γ := by
          rw [inner_sub_left, hk, real_inner_smul_left, real_inner_comm, hV.inner_eq k]
          ring
        simp only [w, real_inner_smul_left, htk]
        field_simp [hV.cos_pos.ne']
      have hdiff_sq : ‖V.vertices k - (Real.cos γ • O_v - Real.sin γ • w)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, V.norm_vertices_apply, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg hV.cos_pos.le, Real.norm_of_nonneg hV.sin_pos.le, hV.norm_eq_one,
          mul_one, real_inner_smul_left, real_inner_smul_right, hw_orth,
          inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          hV.inner_eq k, real_inner_comm, hwk]
        have h1 := hw_norm_sq
        have h2 := Real.sin_sq_add_cos_sq γ
        linear_combination Real.sin γ ^ 2 * h1 - h2
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    exact V.injective_vertices ((hv_eq i hi).trans (hv_eq j hj).symm)
  let x : Fin n → ℝ := fun i ↦ ⟪t, V.vertices i⟫_ℝ / ⟪U.vertices i, V.vertices i⟫_ℝ
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦
    div_nonneg (hinner_nonneg i) (hpol.inner_pos i).le
  have hx_pos_of_ne : ∀ i, ⟪t, V.vertices i⟫_ℝ ≠ 0 → 0 < x i := fun i hi ↦
    div_pos (lt_of_le_of_ne (hinner_nonneg i) hi.symm) (hpol.inner_pos i)
  have hexists_two : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ 0 < x i₁ ∧ 0 < x i₂ := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
    have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
    by_cases hz0 : ⟪t, V.vertices i₀⟫_ℝ = 0
    · exact ⟨i₁, i₂, h12,
        hx_pos_of_ne i₁ fun h ↦ h01 (hzero_unique i₀ i₁ hz0 h),
        hx_pos_of_ne i₂ fun h ↦ h02 (hzero_unique i₀ i₂ hz0 h)⟩
    · by_cases hz1 : ⟪t, V.vertices i₁⟫_ℝ = 0
      · exact ⟨i₀, i₂, h02, hx_pos_of_ne i₀ hz0,
          hx_pos_of_ne i₂ fun h ↦ h12 (hzero_unique i₁ i₂ hz1 h)⟩
      · exact ⟨i₀, i₁, h01, hx_pos_of_ne i₀ hz0, hx_pos_of_ne i₁ hz1⟩
  obtain ⟨i₁, i₂, hi12, hx1, hx2⟩ := hexists_two
  have ht_exp : t = ∑ i, x i • U.vertices i := hpol.eq_sum_div_inner_smul_left t
  have hsum_sq : 1 < (∑ i, x i) ^ 2 := by
    have h1 : (1 : ℝ) = ∑ i, ∑ j, x i * x j * ⟪U.vertices i, U.vertices j⟫_ℝ := by
      calc
        (1 : ℝ) = ⟪t, t⟫_ℝ := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
        _ = ∑ i, ∑ j, x i * x j * ⟪U.vertices i, U.vertices j⟫_ℝ := by
              conv_lhs => rw [ht_exp]
              simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm]; ring
    rw [h1, sq, Fintype.sum_mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      ⟨i₁, Finset.mem_univ i₁, Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₂, Finset.mem_univ i₂, ?_⟩⟩
    · exact mul_le_of_le_one_right (mul_nonneg (hx_nonneg i) (hx_nonneg j))
        (abs_le.mp (U.abs_inner_vertices_le_one i j)).2
    · exact mul_le_of_le_one_right (mul_nonneg (hx_nonneg i₁) (hx_nonneg j))
        (abs_le.mp (U.abs_inner_vertices_le_one i₁ j)).2
    · exact mul_lt_of_lt_one_right (mul_pos hx1 hx2) (U.inner_vertices_lt_one_of_ne hi12)
  have hsum_gt_one : 1 < ∑ i, x i := by
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hx_nonneg i]
  calc
    Real.cos β = 1 * Real.cos β := (one_mul _).symm
    _ < (∑ i, x i) * Real.cos β := mul_lt_mul_of_pos_right hsum_gt_one hU.cos_pos
    _ = ⟪t, O_u⟫_ℝ := by
          conv_rhs => rw [ht_exp]
          simp only [sum_inner, real_inner_smul_left, hU.inner_eq, Finset.sum_mul]

/-- **Lemma 2.6 (`\eqref{eq:betagamma2}`)**: for mutually polar spherical simplices `U, V` in
`EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) with circumscribed spheres `(O_u, β)` and `(O_v, γ)`, the
spherical distance `α = angle O_u O_v` satisfies `α + π / 2 < β + γ`. -/
theorem circumradius_add_gt_angle_add_pi_div_two {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    InnerProductGeometry.angle O_u O_v + Real.pi / 2 < β + γ := by
  set α := InnerProductGeometry.angle O_u O_v
  have hα_nonneg : 0 ≤ α := InnerProductGeometry.angle_nonneg O_u O_v
  have hα_le_pi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi O_u O_v
  by_cases hOv_eq : O_v = O_u
  · have hα0 : α = 0 := by
      dsimp only [α]; rw [hOv_eq]
      exact InnerProductGeometry.angle_self (by
        intro h0; have hn := hU.norm_eq_one; rw [h0, norm_zero] at hn; exact zero_ne_one hn)
    obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_ortho_fin (by omega : 2 ≤ n) O_u
    let t : EuclideanSpace ℝ (Fin n) := Real.sin γ • O_u + Real.cos γ • w
    have ht_norm : ‖t‖ = 1 := by
      have hsq : ‖t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hV.sin_pos.le,
          Real.norm_of_nonneg hV.cos_pos.le, hU.norm_eq_one, hw_norm, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, hw_orth]
        linear_combination Real.sin_sq_add_cos_sq γ
      exact (sq_eq_sq₀ (norm_nonneg t) zero_le_one).mp (hsq.trans (one_pow 2).symm)
    have hw_orth' : ⟪w, O_u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
    have ht_inner : ⟪t, O_u⟫_ℝ = Real.sin γ := by
      simp only [t, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hU.norm_eq_one, hw_orth']
      ring
    have ht_ang : InnerProductGeometry.angle t O_v = Real.pi / 2 - γ := by
      rw [hOv_eq, InnerProductGeometry.angle, ht_norm, hU.norm_eq_one, mul_one, div_one, ht_inner,
        ← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith [hV.radius_lt_pi_div_two])
          (by linarith [hV.radius_pos, Real.pi_pos])]
    have hcos_gt := inner_gt_cos_circumradius_of_angle_eq hn hpol hU hV ht_norm ht_ang
    rw [ht_inner, ← Real.cos_pi_div_two_sub] at hcos_gt
    have hlt := Real.strictAntiOn_cos.lt_iff_gt
      ⟨hU.radius_pos.le, by linarith [hU.radius_lt_pi_div_two, Real.pi_pos]⟩
      ⟨by linarith [hV.radius_lt_pi_div_two], by linarith [hV.radius_pos, Real.pi_pos]⟩
      |>.mp hcos_gt
    linarith
  · by_cases hOv_neg : O_v = -O_u
    · obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_ortho_fin (by omega : 2 ≤ n) O_u
      have hw_orth' : ⟪w, O_u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
      let t : EuclideanSpace ℝ (Fin n) := Real.sin γ • (-O_u) + Real.cos γ • w
      have ht_norm : ‖t‖ = 1 := by
        have hsq : ‖t‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hV.sin_pos.le,
            Real.norm_of_nonneg hV.cos_pos.le, norm_neg, hU.norm_eq_one, hw_norm, mul_one,
            mul_one, real_inner_smul_left, real_inner_smul_right, inner_neg_left, hw_orth]
          linear_combination Real.sin_sq_add_cos_sq γ
        exact (sq_eq_sq₀ (norm_nonneg t) zero_le_one).mp (hsq.trans (one_pow 2).symm)
      have ht_inner_Ov : ⟪t, -O_u⟫_ℝ = Real.sin γ := by
        simp only [t, inner_add_left, real_inner_smul_left, inner_neg_left, inner_neg_right,
          real_inner_self_eq_norm_sq, hU.norm_eq_one, hw_orth']
        ring
      have ht_inner_Ou : ⟪t, O_u⟫_ℝ = -Real.sin γ := by
        rw [← neg_neg O_u, inner_neg_right, ht_inner_Ov]
      have ht_ang : InnerProductGeometry.angle t O_v = Real.pi / 2 - γ := by
        rw [hOv_neg, InnerProductGeometry.angle, ht_norm, norm_neg, hU.norm_eq_one, mul_one,
          div_one, ht_inner_Ov, ← Real.cos_pi_div_two_sub,
          Real.arccos_cos (by linarith [hV.radius_lt_pi_div_two])
            (by linarith [hV.radius_pos, Real.pi_pos])]
      have hcos_gt := inner_gt_cos_circumradius_of_angle_eq hn hpol hU hV ht_norm ht_ang
      linarith [hU.cos_pos, hV.sin_pos]
    · have hα_pos : 0 < α := by
        refine lt_of_le_of_ne hα_nonneg fun h0 ↦ hOv_eq ?_
        have h1 : ⟪O_u, O_v⟫_ℝ = 1 := by
          have h := InnerProductGeometry.cos_angle O_u O_v
          change Real.cos α = ⟪O_u, O_v⟫_ℝ / (‖O_u‖ * ‖O_v‖) at h
          rw [hU.norm_eq_one, hV.norm_eq_one, mul_one, div_one, ← h0, Real.cos_zero] at h
          exact h.symm
        have hsq : ‖O_v - O_u‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hV.norm_eq_one, hU.norm_eq_one, real_inner_comm, h1]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hα_lt_pi : α < Real.pi := by
        refine lt_of_le_of_ne hα_le_pi fun hpi ↦ hOv_neg ?_
        have h1 : ⟪O_u, O_v⟫_ℝ = -1 := by
          have h := InnerProductGeometry.cos_angle O_u O_v
          change Real.cos α = ⟪O_u, O_v⟫_ℝ / (‖O_u‖ * ‖O_v‖) at h
          rw [hU.norm_eq_one, hV.norm_eq_one, mul_one, div_one, hpi, Real.cos_pi] at h
          exact h.symm
        have hsq : ‖O_v + O_u‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hV.norm_eq_one, hU.norm_eq_one, real_inner_comm, h1]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
      have hcosα_eq : ⟪O_u, O_v⟫_ℝ = Real.cos α := by
        have h := InnerProductGeometry.cos_angle O_u O_v
        change Real.cos α = ⟪O_u, O_v⟫_ℝ / (‖O_u‖ * ‖O_v‖) at h
        rw [hU.norm_eq_one, hV.norm_eq_one, mul_one, div_one] at h
        exact h.symm
      let w : EuclideanSpace ℝ (Fin n) := (Real.sin α)⁻¹ • (O_v - Real.cos α • O_u)
      have hw_orth : ⟪O_u, w⟫_ℝ = 0 := by
        simp only [w, real_inner_smul_right, inner_sub_right, hcosα_eq, real_inner_smul_right,
          hU.norm_eq_one, real_inner_self_eq_norm_sq]
        ring
      have hw_orth' : ⟪w, O_u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
      have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
        have hsub_sq : ‖O_v - Real.cos α • O_u‖ ^ 2 = Real.sin α ^ 2 := by
          rw [norm_sub_sq_real, hV.norm_eq_one, norm_smul, Real.norm_eq_abs, hU.norm_eq_one,
            mul_one, sq_abs, real_inner_smul_right, real_inner_comm, hcosα_eq]
          linear_combination -Real.sin_sq_add_cos_sq α
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinα_pos.le), mul_pow, inv_pow,
          hsub_sq, inv_mul_cancel₀ (pow_ne_zero 2 hsinα_pos.ne')]
      have hOv_decomp : O_v = Real.cos α • O_u + Real.sin α • w := by
        simp only [w, smul_smul, mul_inv_cancel₀ hsinα_pos.ne', one_smul, add_sub_cancel]
      let φ : ℝ := α + (Real.pi / 2 - γ)
      let t : EuclideanSpace ℝ (Fin n) := Real.cos φ • O_u + Real.sin φ • w
      have ht_norm : ‖t‖ = 1 := by
        have hsq : ‖t‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hU.norm_eq_one, mul_one, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
            real_inner_smul_right, hw_orth]
          have h1 := hw_norm_sq
          have h2 := Real.sin_sq_add_cos_sq φ
          linear_combination Real.sin φ ^ 2 * h1 + h2
        exact (sq_eq_sq₀ (norm_nonneg t) zero_le_one).mp (hsq.trans (one_pow 2).symm)
      have ht_inner_Ou : ⟪t, O_u⟫_ℝ = Real.cos φ := by
        simp only [t, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hU.norm_eq_one, hw_orth']
        ring
      have ht_inner_Ov : ⟪t, O_v⟫_ℝ = Real.cos (Real.pi / 2 - γ) := by
        conv_lhs => rw [hOv_decomp]
        simp only [t, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hU.norm_eq_one, hw_orth, hw_orth']
        have h1 := hw_norm_sq
        have h2 : Real.cos (Real.pi / 2 - γ) = Real.cos (φ - α) := by congr 1; dsimp only [φ]; ring
        rw [h2, Real.cos_sub]
        linear_combination Real.sin φ * Real.sin α * h1
      have ht_ang : InnerProductGeometry.angle t O_v = Real.pi / 2 - γ := by
        rw [InnerProductGeometry.angle, ht_norm, hV.norm_eq_one, mul_one, div_one, ht_inner_Ov,
          Real.arccos_cos (by linarith [hV.radius_lt_pi_div_two])
            (by linarith [hV.radius_pos, Real.pi_pos])]
      have hcos_gt := inner_gt_cos_circumradius_of_angle_eq hn hpol hU hV ht_norm ht_ang
      rw [ht_inner_Ou] at hcos_gt
      have hφ_pos : 0 < φ := by dsimp only [φ]; linarith [hV.radius_lt_pi_div_two]
      have hφ_lt_pi : φ < Real.pi := by
        by_contra! hge
        have hle1 : Real.pi / 2 ≤ φ := by linarith [Real.pi_pos]
        have hle2 : φ ≤ Real.pi + Real.pi / 2 := by dsimp only [φ]; linarith [hV.radius_pos]
        have hcos_np : Real.cos φ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hle1 hle2
        linarith [hU.cos_pos]
      have hlt := Real.strictAntiOn_cos.lt_iff_gt
        ⟨hU.radius_pos.le, by linarith [hU.radius_lt_pi_div_two, Real.pi_pos]⟩
        ⟨hφ_pos.le, hφ_lt_pi.le⟩ |>.mp hcos_gt
      dsimp only [φ] at hlt
      linarith

/-- **Equation `\eqref{eq:ineq2}`**: the central angle `α = angle O_u O_v` between the circumcenters
of mutually polar spherical simplices in `ℝ^n` (`3 ≤ n`) is strictly less than `π / 2`. -/
theorem angle_circumcenters_lt_pi_div_two {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    InnerProductGeometry.angle O_u O_v < Real.pi / 2 := by
  have h := circumradius_add_gt_angle_add_pi_div_two hn hpol hU hV
  linarith [hU.radius_lt_pi_div_two, hV.radius_lt_pi_div_two]

/-- **Equation `\eqref{eq:ineq3}`**: the product of the tangents of the circumradii of mutually
polar spherical simplices in `ℝ^n` (`3 ≤ n`) exceeds `1`. -/
theorem one_lt_tan_circumradius_mul {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    1 < Real.tan β * Real.tan γ := by
  have hsum := circumradius_add_gt_angle_add_pi_div_two hn hpol hU hV
  have hα := InnerProductGeometry.angle_nonneg O_u O_v
  have hlt : Real.pi / 2 - β < γ := by linarith
  have htan_lt : Real.tan (Real.pi / 2 - β) < Real.tan γ :=
    Real.strictMonoOn_tan
      (Set.mem_Ioo.mpr
        ⟨by linarith [hU.radius_lt_pi_div_two, Real.pi_pos], by linarith [hU.radius_pos]⟩)
      (Set.mem_Ioo.mpr ⟨by linarith [hV.radius_pos, Real.pi_pos], hV.radius_lt_pi_div_two⟩) hlt
  rw [Real.tan_pi_div_two_sub] at htan_lt
  rw [mul_comm]
  exact (inv_lt_iff_one_lt_mul₀ hU.tan_pos).mp htan_lt

/-- Trigonometric Lorentz-SVD inequality `(tan β + tan γ) * sin α < (tan β * tan γ - 1) * cos α`
for mutually polar spherical simplices in `ℝ^n` (`3 ≤ n`). -/
theorem tan_circumradius_add_mul_sin_lt {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    let α := InnerProductGeometry.angle O_u O_v
    (Real.tan β + Real.tan γ) * Real.sin α < (Real.tan β * Real.tan γ - 1) * Real.cos α := by
  intro α
  have hsum := circumradius_add_gt_angle_add_pi_div_two hn hpol hU hV
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg O_u O_v
  have hαpi : α < Real.pi / 2 := angle_circumcenters_lt_pi_div_two hn hpol hU hV
  have hbc : 1 < Real.tan β * Real.tan γ := one_lt_tan_circumradius_mul hn hpol hU hV
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  have hθ0 : 0 < β + γ - Real.pi / 2 := by linarith
  have hθpi : β + γ - Real.pi / 2 < Real.pi / 2 := by
    linarith [hU.radius_lt_pi_div_two, hV.radius_lt_pi_div_two]
  have htan_lt : Real.tan α < Real.tan (β + γ - Real.pi / 2) :=
    Real.strictMonoOn_tan
      (Set.mem_Ioo.mpr ⟨by linarith [Real.pi_pos], hαpi⟩)
      (Set.mem_Ioo.mpr ⟨by linarith [Real.pi_pos], hθpi⟩) (by linarith)
  have htan_add : Real.tan (β + γ) =
      (Real.tan β + Real.tan γ) / (1 - Real.tan β * Real.tan γ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos]
    field_simp [hU.cos_pos.ne', hV.cos_pos.ne']
  have htan_id : Real.tan (β + γ - Real.pi / 2) =
      (Real.tan β * Real.tan γ - 1) / (Real.tan β + Real.tan γ) := by
    have hneg : β + γ - Real.pi / 2 = -(Real.pi / 2 - (β + γ)) := by ring
    rw [hneg, Real.tan_neg, Real.tan_pi_div_two_sub, htan_add]
    have hsum_pos : 0 < Real.tan β + Real.tan γ := add_pos hU.tan_pos hV.tan_pos
    field_simp [hsum_pos.ne']
    ring
  rw [htan_id, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcosα (add_pos hU.tan_pos hV.tan_pos)]
    at htan_lt
  linarith

/-! ### 2. Step 2: Orthonormal Frame Alignment and Main Theorem -/

/-- **Orthonormal frame alignment**: given unit vectors `O_u, O_v` in `EuclideanSpace ℝ (Fin n)`
(`2 ≤ n`) with `α = angle O_u O_v < π`, there exists a linear isometric equivalence
`e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` mapping `O_u` to `e_0` and `O_v`
to `cos α • e_0 + sin α • e_1`. -/
theorem exists_orthonormalFrame_circumcenters {n : ℕ} (hn : 2 ≤ n)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} (hOu : ‖O_u‖ = 1) (hOv : ‖O_v‖ = 1)
    (hα : InnerProductGeometry.angle O_u O_v < Real.pi) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      e O_u = EuclideanSpace.single ⟨0, by omega⟩ 1 ∧
      e O_v = Real.cos (InnerProductGeometry.angle O_u O_v) •
          EuclideanSpace.single ⟨0, by omega⟩ 1 +
        Real.sin (InnerProductGeometry.angle O_u O_v) •
          EuclideanSpace.single ⟨1, by omega⟩ 1 := by
  set α := InnerProductGeometry.angle O_u O_v
  have hex_w : ∃ w : EuclideanSpace ℝ (Fin n),
      ‖w‖ = 1 ∧ ⟪O_u, w⟫_ℝ = 0 ∧ O_v = Real.cos α • O_u + Real.sin α • w := by
    by_cases hOv_eq : O_v = O_u
    · have hα0 : α = 0 := by
        dsimp only [α]; rw [hOv_eq]
        exact InnerProductGeometry.angle_self (by
          intro h0; rw [h0, norm_zero] at hOu; exact zero_ne_one hOu)
      obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_ortho_fin hn O_u
      exact ⟨w, hw_norm, hw_orth, by simp [hOv_eq, hα0]⟩
    · have hα_pos : 0 < α := by
        refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg O_u O_v) fun h0 ↦ hOv_eq ?_
        have h1 : ⟪O_u, O_v⟫_ℝ = 1 := by
          have h := InnerProductGeometry.cos_angle O_u O_v
          change Real.cos α = ⟪O_u, O_v⟫_ℝ / (‖O_u‖ * ‖O_v‖) at h
          rw [hOu, hOv, mul_one, div_one, ← h0, Real.cos_zero] at h
          exact h.symm
        have hsq : ‖O_v - O_u‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hOv, hOu, real_inner_comm, h1]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα
      have hcosα_eq : ⟪O_u, O_v⟫_ℝ = Real.cos α := by
        have h := InnerProductGeometry.cos_angle O_u O_v
        change Real.cos α = ⟪O_u, O_v⟫_ℝ / (‖O_u‖ * ‖O_v‖) at h
        rw [hOu, hOv, mul_one, div_one] at h
        exact h.symm
      let w : EuclideanSpace ℝ (Fin n) := (Real.sin α)⁻¹ • (O_v - Real.cos α • O_u)
      have hw_orth : ⟪O_u, w⟫_ℝ = 0 := by
        simp only [w, real_inner_smul_right, inner_sub_right, hcosα_eq, real_inner_smul_right,
          hOu, real_inner_self_eq_norm_sq]
        ring
      have hw_norm : ‖w‖ = 1 := by
        have hsub_sq : ‖O_v - Real.cos α • O_u‖ ^ 2 = Real.sin α ^ 2 := by
          rw [norm_sub_sq_real, hOv, norm_smul, Real.norm_eq_abs, hOu, mul_one, sq_abs,
            real_inner_smul_right, real_inner_comm, hcosα_eq]
          linear_combination -Real.sin_sq_add_cos_sq α
        have hsq : ‖w‖ ^ 2 = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinα_pos.le), mul_pow, inv_pow,
            hsub_sq, inv_mul_cancel₀ (pow_ne_zero 2 hsinα_pos.ne')]
        exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (hsq.trans (one_pow 2).symm)
      exact ⟨w, hw_norm, hw_orth, by
        simp only [w, smul_smul, mul_inv_cancel₀ hsinα_pos.ne', one_smul, add_sub_cancel]⟩
  obtain ⟨w, hw_norm, hw_orth, hOv_eq⟩ := hex_w
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let s : Set (Fin n) := {i₀, i₁}
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ if i = i₀ then O_u else if i = i₁ then w else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [v, h01, h01.symm, hOu, hw_norm, hw_orth, real_inner_comm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b i₀ = O_u := by simpa [v] using hb i₀ (by simp [s])
  have hb1 : b i₁ = w := by simpa [v, h01.symm] using hb i₁ (by simp [s])
  refine ⟨b.repr, ?_, ?_⟩
  · rw [← hb0, b.repr_self]
  · rw [hOv_eq, map_add, map_smul, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]

private lemma lorentz_reduction_setup_of_mutuallyPolar {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    let α := InnerProductGeometry.angle O_u O_v
    let b := Real.tan β
    let c := Real.tan γ
    ∃ K L : ℝ, ∃ U' V' : Matrix (Fin n) (Fin n) ℝ,
      0 < L ∧ L < K ∧
      K - L = Real.sqrt ((b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2) ∧
      (∀ j : Fin n, 0 < U' ⟨0, by omega⟩ j) ∧
      (∀ j : Fin n, 0 < V' ⟨0, by omega⟩ j) ∧
      (∀ j : Fin n, (U'ᵀ * (lorentzSignDiag n * lorentzSingularDiag n K L) * U') j j = 0) ∧
      (∀ j : Fin n, (V'ᵀ * (lorentzSignDiag n * lorentzSingularDiag n K L) * V') j j = 0) ∧
      (∀ i j : Fin n, i ≠ j → (U'ᵀ * V') i j = 0) ∧
      (∀ j : Fin n, 0 < (U'ᵀ * V') j j) := by
  intro α b c
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg O_u O_v
  have hαpi : α < Real.pi / 2 := angle_circumcenters_lt_pi_div_two hn hpol hU hV
  have hα_lt_pi : α < Real.pi := by linarith [Real.pi_pos]
  have hineq := tan_circumradius_add_mul_sin_lt hn hpol hU hV
  obtain ⟨K, L, t, s, hSVD, hKL_sub, hL_pos, hLK⟩ :=
    exists_lorentzSVD2_sphericalCorner hU.tan_pos hV.tan_pos hα0 hαpi hineq
  have hK_pos : 0 < K := hL_pos.trans hLK
  have hCAB := lorentzScaleFirst_mul_rot_mul_scale_eq (by omega : 2 ≤ n) hSVD
  obtain ⟨e, heOu, heOv⟩ :=
    exists_orthonormalFrame_circumcenters (by omega : 2 ≤ n) hU.norm_eq_one hV.norm_eq_one hα_lt_pi
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let A := lorentzRotFirstTwo n α
  let U_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ (e (U.vertices j)) k
  let V₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ (e (V.vertices j)) k
  let V_mat : Matrix (Fin n) (Fin n) ℝ := A * V₀
  have hAtV : Aᵀ * V_mat = V₀ := by
    dsimp only [V_mat]
    rw [← Matrix.mul_assoc, lorentzRotFirstTwo_transpose_mul_self (by omega : 2 ≤ n),
      Matrix.one_mul]
  have hVtV : V_matᵀ * V_mat = V₀ᵀ * V₀ := by
    dsimp only [V_mat]
    calc
      (A * V₀)ᵀ * (A * V₀) = V₀ᵀ * (Aᵀ * A) * V₀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = V₀ᵀ * V₀ := by
        rw [lorentzRotFirstTwo_transpose_mul_self (by omega : 2 ≤ n), Matrix.mul_one]
  have hU_row0 : ∀ j : Fin n, U_mat i₀ j = Real.cos β := by
    intro j
    have h := e.inner_map_map (U.vertices j) O_u
    rw [heOu, hU.inner_eq j, EuclideanSpace.inner_single_right, one_mul] at h
    exact h
  have hV_row0 : ∀ j : Fin n, V_mat i₀ j = Real.cos γ := by
    intro j
    have h := e.inner_map_map (V.vertices j) O_v
    rw [heOv, hV.inner_eq j, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, one_mul, one_mul] at h
    calc
      V_mat i₀ j = ∑ k : Fin n, A i₀ k * V₀ k j := rfl
      _ = (e (V.vertices j)) i₀ * Real.cos α + (e (V.vertices j)) i₁ * Real.sin α := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, A i₀ k * V₀ k j = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
                have hk0 : k.1 ≠ 0 := fun h0 ↦ hk.2 (Fin.ext h0)
                have hk1 : k.1 ≠ 1 := fun h1 ↦ hk.1 (Fin.ext h1)
                simp [A, i₀, hk0, hk1, Ne.symm hk.2]
            rw [hrest]
            simp [A, V₀, i₀, i₁, mul_comm]
      _ = Real.cos γ := by
            simp only [starRingEnd_apply, star_trivial] at h
            linarith
  have hU_cone : ∀ j : Fin n,
      (U_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n b * lorentzScaleFirst n b) * U_mat) j j =
        0 := by
    intro j
    have hnorm : ∑ k : Fin n, (e (U.vertices j)) k ^ 2 = 1 := by
      have h := e.norm_map (U.vertices j)
      rw [U.norm_vertices_apply, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hsum :
        (U_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n b * lorentzScaleFirst n b) * U_mat) j j =
          b ^ 2 * (e (U.vertices j) i₀) ^ 2 -
            ∑ k ∈ Finset.univ.erase i₀, (e (U.vertices j) k) ^ 2 := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hd : ∀ k : Fin n,
          (U_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n b * lorentzScaleFirst n b)) j k =
            U_mat k j * if k.1 = 0 then b ^ 2 else -1 := by
        intro k
        rw [lorentzSignDiag_def, lorentzScaleFirst_def, diagonal_mul_diagonal,
          diagonal_mul_diagonal, Matrix.mul_diagonal, transpose_apply]
        by_cases hk : k.1 = 0 <;> simp [hk, sq]
      rw [hd i₀]
      simp only [i₀, ↓reduceIte]
      have hrest :
          ∑ k ∈ Finset.univ.erase i₀,
              (U_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n b * lorentzScaleFirst n b)) j k *
                U_mat k j =
            -∑ k ∈ Finset.univ.erase i₀, (e (U.vertices j) k) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        rw [hd k]; simp [hk0, U_mat, sq]
      rw [hrest]; simp only [U_mat, of_apply]; ring
    have h0 : e (U.vertices j) i₀ = Real.cos β := hU_row0 j
    have hrest_eq : ∑ k ∈ Finset.univ.erase i₀, (e (U.vertices j) k) ^ 2 = Real.sin β ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h0] at hnorm
      linarith [Real.sin_sq_add_cos_sq β]
    rw [hsum, h0, hrest_eq]
    have htan : b * Real.cos β = Real.sin β := Real.tan_mul_cos hU.cos_pos.ne'
    linear_combination (b * Real.cos β + Real.sin β) * htan
  have hV_norm_cols : ∀ j : Fin n, ∑ k : Fin n, V_mat k j ^ 2 = 1 := by
    intro j
    have hdiag : (V_matᵀ * V_mat) j j = (V₀ᵀ * V₀) j j := congr_fun (congr_fun hVtV j) j
    have hnorm := e.norm_map (V.vertices j)
    rw [V.norm_vertices_apply, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
    have h' : ∑ k : Fin n, (e (V.vertices j)) k ^ 2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs] using hnorm
    have h0 : (V₀ᵀ * V₀) j j = 1 := by
      simpa [Matrix.mul_apply, V₀, sq] using h'
    simpa [Matrix.mul_apply, sq] using hdiag.trans h0
  have hV_cone : ∀ j : Fin n,
      (V_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n c * lorentzScaleFirst n c) * V_mat) j j =
        0 := by
    intro j
    have hnorm := hV_norm_cols j
    have hsum :
        (V_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n c * lorentzScaleFirst n c) * V_mat) j j =
          c ^ 2 * V_mat i₀ j ^ 2 - ∑ k ∈ Finset.univ.erase i₀, V_mat k j ^ 2 := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hd : ∀ k : Fin n,
          (V_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n c * lorentzScaleFirst n c)) j k =
            V_mat k j * if k.1 = 0 then c ^ 2 else -1 := by
        intro k
        rw [lorentzSignDiag_def, lorentzScaleFirst_def, diagonal_mul_diagonal,
          diagonal_mul_diagonal, Matrix.mul_diagonal, transpose_apply]
        by_cases hk : k.1 = 0 <;> simp [hk, sq]
      rw [hd i₀]
      simp only [i₀, ↓reduceIte]
      have hrest :
          ∑ k ∈ Finset.univ.erase i₀,
              (V_matᵀ * (lorentzSignDiag n * lorentzScaleFirst n c * lorentzScaleFirst n c)) j k *
                V_mat k j =
            -∑ k ∈ Finset.univ.erase i₀, V_mat k j ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        rw [hd k]; simp [hk0, sq]
      rw [hrest]; ring
    have h0 : V_mat i₀ j = Real.cos γ := hV_row0 j
    have hrest_eq : ∑ k ∈ Finset.univ.erase i₀, V_mat k j ^ 2 = Real.sin γ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h0] at hnorm
      linarith [Real.sin_sq_add_cos_sq γ]
    rw [hsum, h0, hrest_eq]
    have htan : c * Real.cos γ = Real.sin γ := Real.tan_mul_cos hV.cos_pos.ne'
    linear_combination (c * Real.cos γ + Real.sin γ) * htan
  have hU_top : ∀ j : Fin n,
      0 < b * U_mat i₀ j ∧ |U_mat i₁ j| ≤ b * U_mat i₀ j := by
    intro j
    have hb0 : b * U_mat i₀ j = Real.sin β := by
      rw [hU_row0 j]; exact Real.tan_mul_cos hU.cos_pos.ne'
    refine ⟨hb0.symm ▸ hU.sin_pos, ?_⟩
    rw [hb0]
    have hnorm : ∑ k : Fin n, U_mat k j ^ 2 = 1 := by
      have h := e.norm_map (U.vertices j)
      rw [U.norm_vertices_apply, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [U_mat, Real.norm_eq_abs, sq_abs] using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
      hU_row0 j] at hnorm
    have hrest_nn : 0 ≤ ∑ k ∈ (Finset.univ.erase i₀).erase i₁, U_mat k j ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have h1_sq : U_mat i₁ j ^ 2 ≤ Real.sin β ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq β]
    exact (sq_le_sq₀ (abs_nonneg _) hU.sin_pos.le).mp (by rwa [sq_abs])
  have hV_top : ∀ j : Fin n,
      0 < c * V_mat i₀ j ∧ |V_mat i₁ j| ≤ c * V_mat i₀ j := by
    intro j
    have hc0 : c * V_mat i₀ j = Real.sin γ := by
      rw [hV_row0 j]; exact Real.tan_mul_cos hV.cos_pos.ne'
    refine ⟨hc0.symm ▸ hV.sin_pos, ?_⟩
    rw [hc0]
    have hnorm := hV_norm_cols j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
      hV_row0 j] at hnorm
    have hrest_nn : 0 ≤ ∑ k ∈ (Finset.univ.erase i₀).erase i₁, V_mat k j ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have h1_sq : V_mat i₁ j ^ 2 ≤ Real.sin γ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq γ]
    exact (sq_le_sq₀ (abs_nonneg _) hV.sin_pos.le).mp (by rwa [sq_abs])
  have hgram : ∀ i j : Fin n, (U_matᵀ * Aᵀ * V_mat) i j = ⟪U.vertices i, V.vertices j⟫_ℝ := by
    intro i j
    rw [Matrix.mul_assoc, hAtV, Matrix.mul_apply]
    have h := e.inner_map_map (U.vertices i) (V.vertices j)
    rw [PiLp.inner_apply] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by simp [U_mat, V₀, mul_comm]).trans h
  obtain ⟨hUV_eq, hU_quad, hV_quad, _, hU'_pos, hV'_pos⟩ :=
    lorentzConeReduction (by omega : 2 ≤ n) hU.tan_pos hV.tan_pos hK_pos hL_pos hCAB U_mat V_mat
  let U' := lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-s) * lorentzScaleFirst n b * U_mat
  let V' := lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-t) * lorentzScaleFirst n c * V_mat
  refine ⟨K, L, U', V', hL_pos, hLK, hKL_sub,
    fun j ↦ hU'_pos j (hU_top j).1 (hU_top j).2,
    fun j ↦ hV'_pos j (hV_top j).1 (hV_top j).2,
    fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · rw [← congr_fun (congr_fun hU_quad j) j]; exact hU_cone j
  · rw [← congr_fun (congr_fun hV_quad j) j]; exact hV_cone j
  · rw [← congr_fun (congr_fun hUV_eq i) j, hgram]; exact hpol.inner_eq_zero hij
  · rw [← congr_fun (congr_fun hUV_eq j) j, hgram]; exact hpol.inner_pos j

/-- **Main Theorem** on `EuclideanSpace ℝ (Fin n)`: for `3 ≤ n` and mutually
polar spherical simplices `U, V` with circumscribed spheres `(O_u, β)` and `(O_v, γ)`, letting
`α = angle O_u O_v`, `b = tan β`, and `c = tan γ`, we have
`n - 2 ≤ √((b * c - 1)² * cos² α - (b + c)² * sin² α)`. -/
theorem spherical_polar_simplex_inequality {n : ℕ} (hn : 3 ≤ n)
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin n)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    let α := InnerProductGeometry.angle O_u O_v
    let b := Real.tan β
    let c := Real.tan γ
    ((n : ℝ) - 2) ≤
      Real.sqrt ((b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2) := by
  intro α b c
  obtain ⟨K, L, U', V', hL_pos, hLK, hKL_sub, hU'0, hV'0, hUMU, hVMV, hUV_off, hUV_diag⟩ :=
    lorentz_reduction_setup_of_mutuallyPolar hn hpol hU hV
  have hK_pos : 0 < K := hL_pos.trans hLK
  let m : Fin n → ℝ := fun i ↦ if i.1 = 0 then K else if i.1 = 1 then L else 1
  have hm : ∀ i : Fin n, 0 < m i := fun i ↦ by
    dsimp only [m]
    split_ifs <;> [exact hK_pos; exact hL_pos; exact zero_lt_one]
  have hM_eq : lorentzSignDiag n * lorentzSingularDiag n K L = lorentzMetricDiag m :=
    lorentzSignDiag_mul_lorentzSingularDiag n K L
  have htr_nn := trace_lorentzMetricDiag_nonneg hn hU'0 hV'0 hm
    (fun j ↦ hM_eq ▸ hUMU j) (fun j ↦ hM_eq ▸ hVMV j) hUV_off hUV_diag
  rw [← hM_eq, trace_lorentzSignDiag_mul_lorentzSingularDiag (by omega : 2 ≤ n) K L, hKL_sub]
    at htr_nn
  linarith

/-- Coordinate-free form of **Main Theorem** in any `n`-dimensional real inner
product space `E` (`3 ≤ n`). -/
theorem spherical_polar_simplex_inequality_of_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 3 ≤ n) (hdim : Module.finrank ℝ E = n)
    {U V : SphericalSimplex E n} (hpol : U.MutuallyPolar V)
    {O_u O_v : E} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    let α := InnerProductGeometry.angle O_u O_v
    let b := Real.tan β
    let c := Real.tan γ
    ((n : ℝ) - 2) ≤
      Real.sqrt ((b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ (n := n - 1) (by omega)
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  have h := spherical_polar_simplex_inequality hn (hpol.map e.toLinearIsometry)
    (hU.map e.toLinearIsometry) (hV.map e.toLinearIsometry)
  simpa only [e.toLinearIsometry.angle_map] using h

/-- **Three-dimensional equality case of Main Theorem (`\label{th:main}`, `n = 3`)**: for mutually
polar spherical triangles `U, V` in `EuclideanSpace ℝ (Fin 3)`,
`√((b * c - 1)² * cos² α - (b + c)² * sin² α) = 1`. -/
theorem spherical_polar_simplex_eq_three
    {U V : SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3}
    (hpol : U.MutuallyPolar V)
    {O_u O_v : EuclideanSpace ℝ (Fin 3)} {β γ : ℝ}
    (hU : U.IsCircumsphere O_u β) (hV : V.IsCircumsphere O_v γ) :
    let α := InnerProductGeometry.angle O_u O_v
    let b := Real.tan β
    let c := Real.tan γ
    Real.sqrt ((b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2) = 1 := by
  intro α b c
  obtain ⟨K, L, U', V', hL_pos, hLK, hKL_sub, hU'0, hV'0, hUMU, hVMV, hUV_off, hUV_diag⟩ :=
    lorentz_reduction_setup_of_mutuallyPolar (by decide : 3 ≤ 3) hpol hU hV
  have hK_pos : 0 < K := hL_pos.trans hLK
  let m : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then K else if i.1 = 1 then L else 1
  have hm : ∀ i : Fin 3, 0 < m i := fun i ↦ by
    dsimp only [m]
    split_ifs <;> [exact hK_pos; exact hL_pos; exact zero_lt_one]
  have hM_eq : lorentzSignDiag 3 * lorentzSingularDiag 3 K L = lorentzMetricDiag m :=
    lorentzSignDiag_mul_lorentzSingularDiag 3 K L
  have htr_zero := trace_lorentzMetricDiag_eq_zero_three hU'0 hV'0 hm
    (fun j ↦ hM_eq ▸ hUMU j) (fun j ↦ hM_eq ▸ hVMV j) hUV_off hUV_diag
  rw [← hM_eq, trace_lorentzSignDiag_mul_lorentzSingularDiag (by decide : 2 ≤ 3) K L, hKL_sub]
    at htr_zero
  norm_num at htr_zero
  linarith

/-- **Cho–Naranjo spherical triangle identity (`\eqref{spherical}`)**: for a spherical triangle `U`
in `EuclideanSpace ℝ (Fin 3)` with circumscribed sphere `(O, R)` and inscribed sphere `(I, r)`,
letting `d = angle O I`, we have `sin² (R - r) - sin² r * cos² R = sin² d`. -/
theorem cho_naranjo_spherical_triangle_eq
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin 3)) 3}
    {O I : EuclideanSpace ℝ (Fin 3)} {R r : ℝ}
    (hcirc : U.IsCircumsphere O R) (hins : U.IsInsphere I r) :
    let d := InnerProductGeometry.angle O I
    Real.sin (R - r) ^ 2 - Real.sin r ^ 2 * Real.cos R ^ 2 = Real.sin d ^ 2 := by
  intro d
  have hU : U.IsNondegenerate := hins.isNondegenerate
  have hpol : U.MutuallyPolar (hU.polar (by decide)) := hU.mutuallyPolar_polar (by decide)
  have hV : (hU.polar (by decide)).IsCircumsphere I (Real.pi / 2 - r) :=
    (hpol.symm.isInsphere_iff_isCircumsphere I r).mp hins
  have heq := spherical_polar_simplex_eq_three hpol hcirc hV
  have hrad_nn :
      0 ≤ (Real.tan R * Real.tan (Real.pi / 2 - r) - 1) ^ 2 * Real.cos d ^ 2 -
        (Real.tan R + Real.tan (Real.pi / 2 - r)) ^ 2 * Real.sin d ^ 2 := by
    have hα0 : 0 ≤ d := InnerProductGeometry.angle_nonneg O I
    have hαpi : d < Real.pi / 2 := angle_circumcenters_lt_pi_div_two (by decide) hpol hcirc hV
    exact (sphericalCorner_radicand_pos hcirc.tan_pos hV.tan_pos hα0 hαpi
      (tan_circumradius_add_mul_sin_lt (by decide) hpol hcirc hV)).le
  have hsq :
      (Real.tan R * Real.tan (Real.pi / 2 - r) - 1) ^ 2 * Real.cos d ^ 2 -
        (Real.tan R + Real.tan (Real.pi / 2 - r)) ^ 2 * Real.sin d ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rwa [Real.sq_sqrt hrad_nn, one_pow] at h
  rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at hsq
  have hcR : Real.cos R ≠ 0 := hcirc.cos_pos.ne'
  have hsr : Real.sin r ≠ 0 := hins.sin_pos.ne'
  have htrig :
      (Real.sin R * Real.cos r - Real.cos R * Real.sin r) ^ 2 * Real.cos d ^ 2 -
        (Real.sin R * Real.sin r + Real.cos R * Real.cos r) ^ 2 * Real.sin d ^ 2 =
        Real.cos R ^ 2 * Real.sin r ^ 2 := by
    have hmul := congrArg (fun x : ℝ ↦ x * (Real.cos R ^ 2 * Real.sin r ^ 2)) hsq
    rw [one_mul] at hmul
    convert hmul using 1
    field_simp [hcR, hsr]
  have hsub_sq :
      (Real.sin R * Real.cos r - Real.cos R * Real.sin r) ^ 2 = Real.sin (R - r) ^ 2 := by
    rw [Real.sin_sub]
  have hcos_sub_sq :
      (Real.sin R * Real.sin r + Real.cos R * Real.cos r) ^ 2 = Real.cos (R - r) ^ 2 := by
    rw [Real.cos_sub]; ring
  rw [hsub_sq, hcos_sub_sq] at htrig
  have h1 := Real.sin_sq_add_cos_sq (R - r)
  have h2 := Real.sin_sq_add_cos_sq d
  linear_combination htrig + Real.sin d ^ 2 * h1 - Real.sin (R - r) ^ 2 * h2

/-! ### 3. Section 3: Spherical Grace–Danielsson Inequality -/

private lemma spherical_grace_danielsson_bridge {n : ℕ} (hn : 2 ≤ n)
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)}
    {O I : EuclideanSpace ℝ (Fin (n + 1))} {β Γ : ℝ}
    (hcirc : U.IsCircumsphere O β) (hins : U.IsInsphere I Γ) :
    let α := InnerProductGeometry.angle O I
    let R := Real.tan β
    let r := Real.tan Γ
    let d := Real.tan α
    (n - 1 : ℝ) ^ 2 * (1 + d ^ 2) * r ^ 2 ≤ (R - r) ^ 2 - (1 + R * r) ^ 2 * d ^ 2 := by
  intro α R r d
  have hU : U.IsNondegenerate := hins.isNondegenerate
  have hpol : U.MutuallyPolar (hU.polar (by omega : 2 ≤ n + 1)) :=
    hU.mutuallyPolar_polar (by omega : 2 ≤ n + 1)
  have hV : (hU.polar (by omega : 2 ≤ n + 1)).IsCircumsphere I (Real.pi / 2 - Γ) :=
    (hpol.symm.isInsphere_iff_isCircumsphere I Γ).mp hins
  have hmain := spherical_polar_simplex_inequality (by omega : 3 ≤ n + 1) hpol hcirc hV
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg O I
  have hαpi : α < Real.pi / 2 :=
    angle_circumcenters_lt_pi_div_two (by omega : 3 ≤ n + 1) hpol hcirc hV
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  have hrad_nn :
      0 ≤ (R * Real.tan (Real.pi / 2 - Γ) - 1) ^ 2 * Real.cos α ^ 2 -
        (R + Real.tan (Real.pi / 2 - Γ)) ^ 2 * Real.sin α ^ 2 :=
    (sphericalCorner_radicand_pos hcirc.tan_pos hV.tan_pos hα0 hαpi
      (tan_circumradius_add_mul_sin_lt (by omega : 3 ≤ n + 1) hpol hcirc hV)).le
  have hsq :
      ((n + 1 : ℕ) - 2 : ℝ) ^ 2 ≤
        (R * Real.tan (Real.pi / 2 - Γ) - 1) ^ 2 * Real.cos α ^ 2 -
          (R + Real.tan (Real.pi / 2 - Γ)) ^ 2 * Real.sin α ^ 2 := by
    have hn_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) - 2 : ℝ) := by
      push_cast; linarith [(show (2 : ℝ) ≤ n by exact_mod_cast hn)]
    have hpow := pow_le_pow_left₀ hn_nonneg hmain 2
    rwa [Real.sq_sqrt hrad_nn] at hpow
  have hcos_sq : Real.cos α ^ 2 = (1 + d ^ 2)⁻¹ := by
    have hsec : 1 + d ^ 2 = (Real.cos α ^ 2)⁻¹ := by
      dsimp only [d]; rw [Real.tan_eq_sin_div_cos, div_pow]
      have hc2 : Real.cos α ^ 2 ≠ 0 := pow_ne_zero 2 hcosα.ne'
      field_simp [hc2]
      exact Real.cos_sq_add_sin_sq α
    rw [hsec, inv_inv]
  have hsin_sq : Real.sin α ^ 2 = d ^ 2 * (1 + d ^ 2)⁻¹ := by
    have htan : Real.sin α = d * Real.cos α := (Real.tan_mul_cos hcosα.ne').symm
    rw [htan, mul_pow, hcos_sq]
  rw [Real.tan_pi_div_two_sub, hcos_sq, hsin_sq] at hsq
  have hr_pos : 0 < r := hins.tan_pos
  have hd1_pos : 0 < 1 + d ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg r) hd1_pos.le)
  have hsimp_lhs :
      ((n + 1 : ℕ) - 2 : ℝ) ^ 2 * (r ^ 2 * (1 + d ^ 2)) =
        (n - 1 : ℝ) ^ 2 * (1 + d ^ 2) * r ^ 2 := by
    push_cast; ring
  have hsimp_rhs :
      ((R * r⁻¹ - 1) ^ 2 * (1 + d ^ 2)⁻¹ - (R + r⁻¹) ^ 2 * (d ^ 2 * (1 + d ^ 2)⁻¹)) *
        (r ^ 2 * (1 + d ^ 2)) =
      (R - r) ^ 2 - (1 + R * r) ^ 2 * d ^ 2 := by
    field_simp [hr_pos.ne', hd1_pos.ne']
    ring
  linarith

/-- **Spherical Grace–Danielsson inequality (repaired Corollary `\label{cor:sphgd}`)**: for a
spherical simplex `U` with `n + 1` vertices on `S^n` (`2 ≤ n`), circumscribed sphere `(O, β)`, and
inscribed sphere `(I, Γ)`, letting `α = angle O I`, `R = tan β`, `r = tan Γ`, and `d = tan α`, we
have `d² ≤ (R - n * r) * (R + (n - 2) * r)`. -/
theorem spherical_grace_danielsson_inequality {n : ℕ} (hn : 2 ≤ n)
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)}
    {O I : EuclideanSpace ℝ (Fin (n + 1))} {β Γ : ℝ}
    (hcirc : U.IsCircumsphere O β) (hins : U.IsInsphere I Γ) :
    let α := InnerProductGeometry.angle O I
    let R := Real.tan β
    let r := Real.tan Γ
    let d := Real.tan α
    d ^ 2 ≤ (R - (n : ℝ) * r) * (R + ((n : ℝ) - 2) * r) := by
  intro α R r d
  have hbridge := spherical_grace_danielsson_bridge hn hcirc hins
  have hR_pos : 0 < R := hcirc.tan_pos
  have hr_pos : 0 < r := hins.tan_pos
  have hd_sq_nn : 0 ≤ d ^ 2 := sq_nonneg d
  have h1Rr : 1 ≤ (1 + R * r) ^ 2 := by nlinarith [mul_pos hR_pos hr_pos]
  have hterm1 : d ^ 2 ≤ (1 + R * r) ^ 2 * d ^ 2 :=
    le_mul_of_one_le_left hd_sq_nn h1Rr
  have hterm2 : (n - 1 : ℝ) ^ 2 * r ^ 2 ≤ (n - 1 : ℝ) ^ 2 * (1 + d ^ 2) * r ^ 2 := by
    nlinarith [show 0 ≤ (n - 1 : ℝ) ^ 2 * r ^ 2 by positivity]
  have hfac :
      (R - (n : ℝ) * r) * (R + ((n : ℝ) - 2) * r) = (R - r) ^ 2 - (n - 1 : ℝ) ^ 2 * r ^ 2 := by
    ring
  linarith

/-- **Strict spherical Grace–Danielsson inequality when `O ≠ I`**: whenever the circumcenter `O`
and incenter `I` of `U` are distinct (`2 ≤ n`), strict inequality
`d² < (R - n * r) * (R + (n - 2) * r)` holds. -/
theorem spherical_grace_danielsson_strict_of_ne {n : ℕ} (hn : 2 ≤ n)
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)}
    {O I : EuclideanSpace ℝ (Fin (n + 1))} {β Γ : ℝ}
    (hcirc : U.IsCircumsphere O β) (hins : U.IsInsphere I Γ) (hOI : O ≠ I) :
    let α := InnerProductGeometry.angle O I
    let R := Real.tan β
    let r := Real.tan Γ
    let d := Real.tan α
    d ^ 2 < (R - (n : ℝ) * r) * (R + ((n : ℝ) - 2) * r) := by
  intro α R r d
  have hbridge := spherical_grace_danielsson_bridge hn hcirc hins
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg O I
  have hpol : U.MutuallyPolar (hins.isNondegenerate.polar (by omega : 2 ≤ n + 1)) :=
    hins.isNondegenerate.mutuallyPolar_polar (by omega : 2 ≤ n + 1)
  have hV :
      (hins.isNondegenerate.polar (by omega : 2 ≤ n + 1)).IsCircumsphere I (Real.pi / 2 - Γ) :=
    (hpol.symm.isInsphere_iff_isCircumsphere I Γ).mp hins
  have hαpi : α < Real.pi / 2 :=
    angle_circumcenters_lt_pi_div_two (by omega : 3 ≤ n + 1) hpol hcirc hV
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα0 fun h0 ↦ hOI ?_
    have h1 : ⟪O, I⟫_ℝ = 1 := by
      have h := InnerProductGeometry.cos_angle O I
      change Real.cos α = ⟪O, I⟫_ℝ / (‖O‖ * ‖I‖) at h
      rw [hcirc.norm_eq_one, hins.norm_eq_one, mul_one, div_one, ← h0, Real.cos_zero] at h
      exact h.symm
    have hsq : ‖O - I‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hcirc.norm_eq_one, hins.norm_eq_one, h1]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hd_pos : 0 < d := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hαpi
  have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
  have hR_pos : 0 < R := hcirc.tan_pos
  have hr_pos : 0 < r := hins.tan_pos
  have h1Rr : 1 < (1 + R * r) ^ 2 := by nlinarith [mul_pos hR_pos hr_pos]
  have hterm1 : d ^ 2 < (1 + R * r) ^ 2 * d ^ 2 :=
    lt_mul_of_one_lt_left hd_sq_pos h1Rr
  have hterm2 : (n - 1 : ℝ) ^ 2 * r ^ 2 ≤ (n - 1 : ℝ) ^ 2 * (1 + d ^ 2) * r ^ 2 := by
    nlinarith [show 0 ≤ (n - 1 : ℝ) ^ 2 * r ^ 2 by positivity]
  have hfac :
      (R - (n : ℝ) * r) * (R + ((n : ℝ) - 2) * r) = (R - r) ^ 2 - (n - 1 : ℝ) ^ 2 * r ^ 2 := by
    ring
  linarith

/-- **Sharpness and boundary counterexample for Corollary `\label{cor:sphgd}`**: for the standard
orthonormal spherical simplex `stdOrthonormalSphericalSimplex (n + 1)` in
`EuclideanSpace ℝ (Fin (n + 1))` (`2 ≤ n`), the circumcenter and incenter coincide (`d = 0`),
`R = √n`, `r = (√n)⁻¹`, and `(R - n * r) * (R + (n - 2) * r) = 0 = d²`. -/
theorem stdOrthonormalSphericalSimplex_grace_danielsson_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    let c := (((n + 1 : ℕ) : ℝ).sqrt)⁻¹ •
      ∑ i : Fin (n + 1), EuclideanSpace.single i (1 : ℝ)
    let R := Real.tan (Real.arccos ((((n + 1 : ℕ) : ℝ).sqrt)⁻¹))
    let r := Real.tan (Real.arcsin ((((n + 1 : ℕ) : ℝ).sqrt)⁻¹))
    let d := Real.tan (InnerProductGeometry.angle c c)
    (stdOrthonormalSphericalSimplex (n + 1)).IsCircumsphere c
        (Real.arccos ((((n + 1 : ℕ) : ℝ).sqrt)⁻¹)) ∧
      (stdOrthonormalSphericalSimplex (n + 1)).IsInsphere c
        (Real.arcsin ((((n + 1 : ℕ) : ℝ).sqrt)⁻¹)) ∧
      (R - (n : ℝ) * r) * (R + ((n : ℝ) - 2) * r) = 0 ∧
      d ^ 2 = 0 := by
  intro c R r d
  have hcirc := isCircumsphere_stdOrthonormalSphericalSimplex (by omega : 2 ≤ n + 1)
  have hins := isInsphere_stdOrthonormalSphericalSimplex (by omega : 2 ≤ n + 1)
  have hc_ne : c ≠ 0 := by
    intro h0; have h1 : ‖c‖ = 1 := hcirc.norm_eq_one; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hd0 : d = 0 := by
    dsimp only [d]; rw [InnerProductGeometry.angle_self hc_ne, Real.tan_zero]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hsq_pos : 0 < ((n + 1 : ℕ) : ℝ).sqrt := Real.sqrt_pos.mpr hn1_pos
  have hsq_gt_one : 1 < ((n + 1 : ℕ) : ℝ).sqrt := by
    rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one]
    exact_mod_cast (by omega : 1 < n + 1)
  have hsub_eq : 1 - ((((n + 1 : ℕ) : ℝ).sqrt)⁻¹) ^ 2 =
      (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hn1_pos.le]
    push_cast
    field_simp [hn1_pos.ne']
    ring
  have hsqrt_sub :
      Real.sqrt (1 - ((((n + 1 : ℕ) : ℝ).sqrt)⁻¹) ^ 2) =
        (n : ℝ).sqrt / ((n + 1 : ℕ) : ℝ).sqrt := by
    rw [hsub_eq, Real.sqrt_div hn_pos.le]
  have hR_eq : R = (n : ℝ).sqrt := by
    dsimp only [R]
    rw [Real.tan_arccos, hsqrt_sub, div_inv_eq_mul, div_mul_cancel₀ _ hsq_pos.ne']
  have hr_eq : r = ((n : ℝ).sqrt)⁻¹ := by
    dsimp only [r]
    rw [Real.tan_arcsin, hsqrt_sub]
    field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  refine ⟨hcirc, hins, ?_, by rw [hd0]; ring⟩
  rw [hR_eq, hr_eq]
  have hmul : (n : ℝ) * ((n : ℝ).sqrt)⁻¹ = (n : ℝ).sqrt := by
    calc
      (n : ℝ) * ((n : ℝ).sqrt)⁻¹ = ((n : ℝ).sqrt * (n : ℝ).sqrt) * ((n : ℝ).sqrt)⁻¹ := by
        rw [Real.mul_self_sqrt hn_pos.le]
      _ = (n : ℝ).sqrt := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hn_pos).ne' _
  rw [hmul, sub_self, zero_mul]

end Papers.arxiv_2310_10816

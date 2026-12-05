module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.HullHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Five-Point General-Position Hull Classification (`arXiv:2303.04350`)

Proves `triangle_two_interior_star` and `five_point_hull_cases`, classifying any 5-point
general-position configuration `{l, p₁, p₂, p₃, r}` in a vertical strip into either a 3-ray star
covering `{l, p₁, p₂, p₃, r}` or a split convex quadrilateral `(l, b, r, c)` containing `a`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### 5-Point General-Position Hull Classification -/

section FivePointClassification

/-- A point `x` lies strictly inside the triangle `(u, v, w)` when `orient2 u v x`,
`orient2 v w x`, `orient2 w u x` all have the same strict sign (matching `orient2 u v w`). -/
def StrictInTriangle (u v w x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 < orient2 u v x ∧ 0 < orient2 v w x ∧ 0 < orient2 w u x) ∨
  (orient2 u v x < 0 ∧ orient2 v w x < 0 ∧ orient2 w u x < 0)

/-- Canonical orientation core for `triangle_two_interior_star`. -/
private lemma triangle_two_interior_star_core {u₁ u₂ u₃ p q : EuclideanSpace ℝ (Fin 2)}
    (hp1 : 0 < orient2 u₁ u₂ p) (hp2 : 0 < orient2 u₂ u₃ p) (hp3 : 0 < orient2 u₃ u₁ p)
    (hq1 : 0 < orient2 u₁ u₂ q) (hq2 : 0 < orient2 u₂ u₃ q) (hq3 : 0 < orient2 u₃ u₁ q)
    (hu1 : orient2 p q u₁ < 0) (hu2 : orient2 p q u₂ < 0) (_hu3 : 0 < orient2 p q u₃) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (0 < orient2 u₁ u₂ x ∧ 0 < orient2 u₂ u₃ x ∧ 0 < orient2 u₃ u₁ x) ∧
      p ∈ openSegment ℝ u₁ x ∧ q ∈ openSegment ℝ u₂ x := by
  let Δ := orient2 u₁ u₂ u₃
  have hΔ_eq : Δ = orient2 u₁ u₂ p + orient2 u₂ u₃ p + orient2 u₃ u₁ p := by
    simp only [Δ, orient2_eq]; ring
  have hΔ_pos : 0 < Δ := by linarith
  let a₁ := orient2 u₂ u₃ p / Δ
  let a₂ := orient2 u₃ u₁ p / Δ
  let a₃ := orient2 u₁ u₂ p / Δ
  let b₁ := orient2 u₂ u₃ q / Δ
  let b₂ := orient2 u₃ u₁ q / Δ
  let b₃ := orient2 u₁ u₂ q / Δ
  have ha₁ : 0 < a₁ := div_pos hp2 hΔ_pos
  have ha₂ : 0 < a₂ := div_pos hp3 hΔ_pos
  have ha₃ : 0 < a₃ := div_pos hp1 hΔ_pos
  have hb₁ : 0 < b₁ := div_pos hq2 hΔ_pos
  have hb₂ : 0 < b₂ := div_pos hq3 hΔ_pos
  have hb₃ : 0 < b₃ := div_pos hq1 hΔ_pos
  have hasum : a₁ + a₂ + a₃ = 1 := by
    dsimp only [a₁, a₂, a₃]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hΔ_pos.ne']
    linarith
  have hbsum : b₁ + b₂ + b₃ = 1 := by
    dsimp only [b₁, b₂, b₃]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hΔ_pos.ne']
    have : Δ = orient2 u₁ u₂ q + orient2 u₂ u₃ q + orient2 u₃ u₁ q := by
      simp only [Δ, orient2_eq]; ring
    linarith
  have hΔ_ne : (u₂ 0 - u₁ 0) * (u₃ 1 - u₁ 1) - (u₂ 1 - u₁ 1) * (u₃ 0 - u₁ 0) ≠ 0 := by
    simpa [Δ, orient2_eq] using hΔ_pos.ne'
  have hp_bary : p = a₁ • u₁ + a₂ • u₂ + a₃ • u₃ := by
    apply pt_ext <;>
      simp only [a₁, a₂, a₃, Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hΔ_ne] <;> ring
  have hq_bary : q = b₁ • u₁ + b₂ • u₂ + b₃ • u₃ := by
    apply pt_ext <;>
      simp only [b₁, b₂, b₃, Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hΔ_ne] <;> ring
  have hor_u1 : orient2 p q u₁ = Δ * (a₂ * b₃ - a₃ * b₂) := by
    rw [hp_bary, hq_bary, show a₁ = 1 - a₂ - a₃ by linarith, show b₁ = 1 - b₂ - b₃ by linarith]
    simp only [Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hor_u2 : orient2 p q u₂ = Δ * (a₃ * b₁ - a₁ * b₃) := by
    rw [hp_bary, hq_bary, show a₂ = 1 - a₁ - a₃ by linarith, show b₂ = 1 - b₁ - b₃ by linarith]
    simp only [Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hd1 : a₂ * b₃ < a₃ * b₂ := by nlinarith
  have hd2 : a₃ * b₁ < a₁ * b₃ := by nlinarith
  let den : ℝ := a₂ * b₃ + a₃ * b₁ + a₃ * b₃
  have hden_pos : 0 < den := by positivity
  let s : ℝ := b₃ / den
  let t : ℝ := a₃ / den
  have hs_gt1 : 1 < s := by
    dsimp only [s, den]
    rw [one_lt_div hden_pos]
    have : b₃ - (a₂ * b₃ + a₃ * b₁ + a₃ * b₃) = a₁ * b₃ - a₃ * b₁ := by
      rw [show a₁ = 1 - a₂ - a₃ by linarith]; ring
    linarith
  have ht_gt1 : 1 < t := by
    dsimp only [t, den]
    rw [one_lt_div hden_pos]
    have : a₃ - (a₂ * b₃ + a₃ * b₁ + a₃ * b₃) = a₃ * b₂ - a₂ * b₃ := by
      rw [show b₂ = 1 - b₁ - b₃ by linarith]; ring
    linarith
  let x₁ : ℝ := a₃ * b₁ / den
  let x₂ : ℝ := a₂ * b₃ / den
  let x₃ : ℝ := a₃ * b₃ / den
  have hx₁ : 0 < x₁ := div_pos (mul_pos ha₃ hb₁) hden_pos
  have hx₂ : 0 < x₂ := div_pos (mul_pos ha₂ hb₃) hden_pos
  have hx₃ : 0 < x₃ := div_pos (mul_pos ha₃ hb₃) hden_pos
  have hxsum : x₁ + x₂ + x₃ = 1 := by
    dsimp only [x₁, x₂, x₃, den]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hden_pos.ne']; ring
  let x : EuclideanSpace ℝ (Fin 2) := x₁ • u₁ + x₂ • u₂ + x₃ • u₃
  have hx_eq_p : x = u₁ + s • (p - u₁) := by
    rw [hp_bary]
    have h1 : a₁ = 1 - a₂ - a₃ := by linarith
    apply pt_ext <;>
      simp only [x, x₁, x₂, x₃, s, den, h1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;> field_simp [hden_pos.ne'] <;> ring
  have hx_eq_q : x = u₂ + t • (q - u₂) := by
    rw [hq_bary]
    have h2 : b₂ = 1 - b₁ - b₃ := by linarith
    apply pt_ext <;>
      simp only [x, x₁, x₂, x₃, t, den, h2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;> field_simp [hden_pos.ne'] <;> ring
  have hor1 : orient2 u₁ u₂ x = x₃ * Δ := by
    rw [show x = x₁ • u₁ + x₂ • u₂ + x₃ • u₃ from rfl, show x₁ = 1 - x₂ - x₃ by linarith]
    simp only [Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hor2 : orient2 u₂ u₃ x = x₁ * Δ := by
    rw [show x = x₁ • u₁ + x₂ • u₂ + x₃ • u₃ from rfl, show x₂ = 1 - x₁ - x₃ by linarith]
    simp only [Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hor3 : orient2 u₃ u₁ x = x₂ * Δ := by
    rw [show x = x₁ • u₁ + x₂ • u₂ + x₃ • u₃ from rfl, show x₃ = 1 - x₁ - x₂ by linarith]
    simp only [Δ, orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
  refine ⟨x, ⟨by rw [hor1]; positivity, by rw [hor2]; positivity, by rw [hor3]; positivity⟩,
    ⟨1 - s⁻¹, s⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hs_gt1), inv_pos.mpr hs_pos, by ring, ?_⟩,
    ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1), inv_pos.mpr ht_pos, by ring, ?_⟩⟩
  · rw [hx_eq_p]
    apply pt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hs_pos.ne'] <;> ring
  · rw [hx_eq_q]
    apply pt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [ht_pos.ne'] <;> ring
-- Positive-orientation wrapper for `(u₁, u₂, u₃)` with `b, c` strictly inside.
private lemma triangle_two_interior_star_pos {u₁ u₂ u₃ b c : EuclideanSpace ℝ (Fin 2)}
    (hgen' : InGeneralPosition {u₁, u₂, u₃, b, c}) (hbc : b ≠ c)
    (hb1 : 0 < orient2 u₁ u₂ b) (hb2 : 0 < orient2 u₂ u₃ b) (hb3 : 0 < orient2 u₃ u₁ b)
    (hc1 : 0 < orient2 u₁ u₂ c) (hc2 : 0 < orient2 u₂ u₃ c) (hc3 : 0 < orient2 u₃ u₁ c) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (0 < orient2 u₁ u₂ x ∧ 0 < orient2 u₂ u₃ x ∧ 0 < orient2 u₃ u₁ x) ∧
      ((b ∈ openSegment ℝ u₁ x ∧ c ∈ openSegment ℝ u₂ x) ∨
       (c ∈ openSegment ℝ u₁ x ∧ b ∈ openSegment ℝ u₂ x) ∨
       (b ∈ openSegment ℝ u₁ x ∧ c ∈ openSegment ℝ u₃ x) ∨
       (c ∈ openSegment ℝ u₁ x ∧ b ∈ openSegment ℝ u₃ x) ∨
       (b ∈ openSegment ℝ u₂ x ∧ c ∈ openSegment ℝ u₃ x) ∨
       (c ∈ openSegment ℝ u₂ x ∧ b ∈ openSegment ℝ u₃ x)) := by
  have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen'
  have hbu1 : b ≠ u₁ := fun h ↦ by rw [h, orient2_self_outer] at hb1; exact lt_irrefl 0 hb1
  have hbu2 : b ≠ u₂ := fun h ↦ by rw [h, orient2_self_right] at hb1; exact lt_irrefl 0 hb1
  have hbu3 : b ≠ u₃ := fun h ↦ by rw [h, orient2_self_right] at hb2; exact lt_irrefl 0 hb2
  have hcu1 : c ≠ u₁ := fun h ↦ by rw [h, orient2_self_outer] at hc1; exact lt_irrefl 0 hc1
  have hcu2 : c ≠ u₂ := fun h ↦ by rw [h, orient2_self_right] at hc1; exact lt_irrefl 0 hc1
  have hcu3 : c ≠ u₃ := fun h ↦ by rw [h, orient2_self_right] at hc2; exact lt_irrefl 0 hc2
  have hs1 : orient2 b c u₁ ≠ 0 := hgen_or b (by simp) c (by simp) u₁ (by simp) hbc hbu1 hcu1
  have hs2 : orient2 b c u₂ ≠ 0 := hgen_or b (by simp) c (by simp) u₂ (by simp) hbc hbu2 hcu2
  have hs3 : orient2 b c u₃ ≠ 0 := hgen_or b (by simp) c (by simp) u₃ (by simp) hbc hbu3 hcu3
  -- `b` is a strict convex combination of `u₁, u₂, u₃`, so `s₁, s₂, s₃` cannot share one sign.
  have hcomb : orient2 u₂ u₃ b * orient2 b c u₁ + orient2 u₃ u₁ b * orient2 b c u₂ +
      orient2 u₁ u₂ b * orient2 b c u₃ = 0 := by
    simp only [orient2_eq]; ring
  have hswap : ∀ p : EuclideanSpace ℝ (Fin 2), orient2 c b p = -orient2 b c p :=
    fun p ↦ orient2_swap_ab b c p
  rcases lt_or_gt_of_ne hs1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne hs2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne hs3 with h3 | h3
  · exfalso; nlinarith
  · obtain ⟨x, hx, hbx, hcx⟩ := triangle_two_interior_star_core hb1 hb2 hb3 hc1 hc2 hc3 h1 h2 h3
    exact ⟨x, hx, Or.inl ⟨hbx, hcx⟩⟩
  · obtain ⟨x, ⟨hx1, hx2, hx3⟩, hbx, hcx⟩ :=
      triangle_two_interior_star_core hb3 hb1 hb2 hc3 hc1 hc2 h3 h1 h2
    exact ⟨x, ⟨hx2, hx3, hx1⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨hcx, hbx⟩)))⟩
  · obtain ⟨x, ⟨hx1, hx2, hx3⟩, hcx, hbx⟩ :=
      triangle_two_interior_star_core hc2 hc3 hc1 hb2 hb3 hb1
        (by rw [hswap]; linarith) (by rw [hswap]; linarith) (by rw [hswap]; linarith)
    exact ⟨x, ⟨hx3, hx1, hx2⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcx, hbx⟩))))⟩
  · obtain ⟨x, ⟨hx1, hx2, hx3⟩, hbx, hcx⟩ :=
      triangle_two_interior_star_core hb2 hb3 hb1 hc2 hc3 hc1 h2 h3 h1
    exact ⟨x, ⟨hx3, hx1, hx2⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbx, hcx⟩))))⟩
  · obtain ⟨x, ⟨hx1, hx2, hx3⟩, hcx, hbx⟩ :=
      triangle_two_interior_star_core hc3 hc1 hc2 hb3 hb1 hb2
        (by rw [hswap]; linarith) (by rw [hswap]; linarith) (by rw [hswap]; linarith)
    exact ⟨x, ⟨hx2, hx3, hx1⟩, Or.inr (Or.inr (Or.inl ⟨hbx, hcx⟩))⟩
  · obtain ⟨x, hx, hcx, hbx⟩ := triangle_two_interior_star_core hc1 hc2 hc3 hb1 hb2 hb3
      (by rw [hswap]; linarith) (by rw [hswap]; linarith) (by rw [hswap]; linarith)
    exact ⟨x, hx, Or.inr (Or.inl ⟨hcx, hbx⟩)⟩
  · exfalso; nlinarith

/-- If `b, c` lie strictly inside the triangle `(u, v, w)` with `{u, v, w, b, c}` in general
position, then there is a permutation of `(u, v, w)` as `(u₁, u₂, u₃)` and a labeling of `{b, c}`
as `(b', c')` such that `x = lineInter u₁ b' u₂ c'` lies strictly inside `(u, v, w)` and satisfies
`b' ∈ openSegment ℝ u₁ x` and `c' ∈ openSegment ℝ u₂ x`. -/
theorem triangle_two_interior_star {u v w b c : EuclideanSpace ℝ (Fin 2)}
    (hgen : InGeneralPosition {u, v, w, b, c})
    (_huv : u ≠ v) (_huw : u ≠ w) (_hvw : v ≠ w) (hbc : b ≠ c)
    (hb : StrictInTriangle u v w b) (hc : StrictInTriangle u v w c) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      StrictInTriangle u v w x ∧
      ((b ∈ openSegment ℝ u x ∧ c ∈ openSegment ℝ v x) ∨
       (c ∈ openSegment ℝ u x ∧ b ∈ openSegment ℝ v x) ∨
       (b ∈ openSegment ℝ u x ∧ c ∈ openSegment ℝ w x) ∨
       (c ∈ openSegment ℝ u x ∧ b ∈ openSegment ℝ w x) ∨
       (b ∈ openSegment ℝ v x ∧ c ∈ openSegment ℝ w x) ∨
       (c ∈ openSegment ℝ v x ∧ b ∈ openSegment ℝ w x)) := by
  have hsum_b : orient2 u v w = orient2 u v b + orient2 v w b + orient2 w u b := by
    simp only [orient2_eq]; ring
  have hsum_c : orient2 u v w = orient2 u v c + orient2 v w c + orient2 w u c := by
    simp only [orient2_eq]; ring
  rcases hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
  rcases hc with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
  · obtain ⟨x, hx, hsegs⟩ := triangle_two_interior_star_pos hgen hbc hb1 hb2 hb3 hc1 hc2 hc3
    exact ⟨x, Or.inl hx, hsegs⟩
  · exfalso; linarith
  · exfalso; linarith
  · have hgen_sw : InGeneralPosition {u, w, v, b, c} := by
      have heq : ({u, w, v, b, c} : Finset _) = {u, v, w, b, c} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
               by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
      rw [heq]; exact hgen
    obtain ⟨x, ⟨hx1, hx2, hx3⟩, hsegs⟩ := triangle_two_interior_star_pos hgen_sw hbc
      (by rw [orient2_swap_ab]; exact neg_pos.mpr hb3)
      (by rw [orient2_swap_ab]; exact neg_pos.mpr hb2)
      (by rw [orient2_swap_ab]; exact neg_pos.mpr hb1)
      (by rw [orient2_swap_ab]; exact neg_pos.mpr hc3)
      (by rw [orient2_swap_ab]; exact neg_pos.mpr hc2)
      (by rw [orient2_swap_ab]; exact neg_pos.mpr hc1)
    refine ⟨x, Or.inr ⟨by rw [orient2_swap_ab]; exact neg_lt_zero.mpr hx3,
      by rw [orient2_swap_ab]; exact neg_lt_zero.mpr hx2,
      by rw [orient2_swap_ab]; exact neg_lt_zero.mpr hx1⟩, ?_⟩
    rcases hsegs with h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))

/-- Auxiliary case of `five_point_hull_cases` when at least two of `{q₁, q₂, q₃}` lie strictly
below `ℓ(l', r')`. -/
private lemma five_point_hull_cases_ge2_below {l' q₁ q₂ q₃ r' : EuclideanSpace ℝ (Fin 2)}
    (hgen' : InGeneralPosition {l', q₁, q₂, q₃, r'})
    (hlq1 : l' 0 < q₁ 0) (hq12 : q₁ 0 < q₂ 0) (hq23 : q₂ 0 < q₃ 0) (hq3r : q₃ 0 < r' 0)
    (hcard_below : 2 ≤ (({q₁, q₂, q₃} : Finset _).filter (fun z ↦ orient2 l' r' z < 0)).card) :
    (∃ (a b c x : EuclideanSpace ℝ (Fin 2)),
      ({a, b, c} : Finset _) = {q₁, q₂, q₃} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      l' 0 < x 0 ∧ x 0 < r' 0 ∧
      orient2 x l' r' ≠ 0 ∧ orient2 x l' a ≠ 0 ∧ orient2 x r' a ≠ 0 ∧
      b ∈ segment ℝ x l' ∪ segment ℝ x r' ∪ segment ℝ x a ∧
      c ∈ segment ℝ x l' ∪ segment ℝ x r' ∪ segment ℝ x a) ∨
    (∃ (a b c : EuclideanSpace ℝ (Fin 2)),
      ({a, b, c} : Finset _) = {q₁, q₂, q₃} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      orient2 l' r' b < 0 ∧ 0 < orient2 l' r' c ∧
      0 < orient2 l' b r' ∧ 0 < orient2 b r' c ∧ 0 < orient2 r' c l' ∧ 0 < orient2 c l' b ∧
      0 < orient2 l' b a ∧ 0 < orient2 b r' a ∧
      0 < orient2 r' c a ∧ 0 < orient2 c l' a) := by
  classical
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := {l', q₁, q₂, q₃, r'}
  have hdxQ : DistinctX Q := by
    rw [distinctX_iff]
    intro u hu v hv huv hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | exact huv rfl | linarith
  have hlmin : ∀ z ∈ Q, l' 0 ≤ z 0 := by
    intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hrmax : ∀ z ∈ Q, z 0 ≤ r' 0 := by
    intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hlr' : l' 0 < r' 0 := by linarith
  obtain ⟨k, ch, hk1, hch0, hchlast, hchQ, hch_mono, hch_cup, hch_above, _, _⟩ :=
    exists_lowerHullChain hdxQ (by simp [Q]) (by simp [Q]) hlr' hlmin hrmax
  have hk_le : k ≤ 4 := by
    have hinj : Function.Injective ch := fun i j hij ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact ((hch_mono h).ne (congrArg (· 0) hij)).elim
      · rfl
      · exact ((hch_mono h).ne' (congrArg (· 0) hij)).elim
    have hsub : Finset.univ.image ch ⊆ Q := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact hchQ i
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard_le
    have hQ_le : Q.card ≤ 5 := by
      calc Q.card ≤ ({q₁, q₂, q₃, r'} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({q₂, q₃, r'} : Finset _).card + 2 := by
          linarith [Finset.card_insert_le q₁ {q₂, q₃, r'}]
        _ ≤ ({q₃, r'} : Finset _).card + 3 := by linarith [Finset.card_insert_le q₂ {q₃, r'}]
        _ ≤ ({r'} : Finset _).card + 4 := by linarith [Finset.card_insert_le q₃ {r'}]
        _ = 5 := by simp
    omega
  -- `k ≥ 2` since some point in `Q` lies strictly below `ℓ(l', r')`.
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have hne_below : (({q₁, q₂, q₃} : Finset _).filter (fun z ↦ orient2 l' r' z < 0)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hne_below
    have hz' := Finset.mem_filter.mp hz
    have hzQ : z ∈ Q := by
      have hz1 := hz'.1; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
      rcases hz1 with rfl | rfl | rfl <;> simp
    have h0 := hch_above 0 z hzQ
    have hch0' : ch (0 : Fin 1).castSucc = l' := hch0
    have hch1' : ch (0 : Fin 1).succ = r' := hchlast
    rw [hch0', hch1'] at h0
    linarith [hz'.2]
  -- Helper: extract remaining points from `{q₁, q₂, q₃}`.
  have hmem_mid : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k →
      ch i ∈ ({q₁, q₂, q₃} : Finset _) := by
    intro i hi0 hil
    have hiQ := hchQ i
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hiQ ⊢
    rcases hiQ with h | h | h | h | h
    · exfalso; exact (hch_mono (Fin.pos_of_ne_zero hi0)).ne (by dsimp only; rw [hch0, h])
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      exact (hch_mono (Fin.lt_last_iff_ne_last.mpr hil)).ne (by dsimp only; rw [hchlast, h])
  have hcard_3 : ({q₁, q₂, q₃} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro h; linarith [congrArg (· 0) h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hq12.ne (congrArg (· 0) h), fun h ↦ (hq12.trans hq23).ne (congrArg (· 0) h)⟩
  -- Local cup-to-star helper for `(l', q₁, q₂, q₃, r')`.
  have hcup_star' : ∀ (a b c : EuclideanSpace ℝ (Fin 2)),
      ({a, b, c} : Finset _) = {q₁, q₂, q₃} → a ≠ b → a ≠ c → b ≠ c →
      l' 0 < b 0 → b 0 < c 0 → c 0 < r' 0 →
      slope l' b < slope b c → slope b c < slope c r' →
      ∃ x : EuclideanSpace ℝ (Fin 2),
        l' 0 < x 0 ∧ x 0 < r' 0 ∧
        orient2 x l' r' ≠ 0 ∧ orient2 x l' a ≠ 0 ∧ orient2 x r' a ≠ 0 ∧
        b ∈ segment ℝ x l' ∪ segment ℝ x r' ∪ segment ℝ x a ∧
        c ∈ segment ℝ x l' ∪ segment ℝ x r' ∪ segment ℝ x a := by
    intro a b c hset hab hac hbc hlb hbc_x hcr hs1 hs2
    have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen'
    have hmemQ : ∀ z, z ∈ ({a, b, c} : Finset _) → z ∈ Q := by
      intro z hz; rw [hset] at hz
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    have haQ := hmemQ a (by simp)
    have hbQ := hmemQ b (by simp)
    have hcQ := hmemQ c (by simp)
    let x := lineInter l' b c r'
    obtain ⟨hbx, hxc, hb_seg, hc_seg⟩ := lineInter_four_cup hlb hbc_x hcr hs1 hs2
    have h_or_xl : ∀ z : EuclideanSpace ℝ (Fin 2),
        (b 0 - l' 0) * orient2 x l' z = -(x 0 - l' 0) * orient2 l' b z := by
      intro z
      have hor0 := orient2_lineInter_left l' b c r'
      rw [orient2_eq] at hor0
      simp only [x, orient2_eq] at hor0 ⊢
      linear_combination (z 0 - l' 0) * hor0
    have h_or_xr : ∀ z : EuclideanSpace ℝ (Fin 2),
        (r' 0 - c 0) * orient2 x r' z = (r' 0 - x 0) * orient2 c r' z := by
      intro z
      have hD_ne : cross2 (b - l') (r' - c) ≠ 0 := by
        rw [cross2_sub_eq_mul_slope_sub hlb.ne hcr.ne]
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlb.ne') (sub_ne_zero.mpr hcr.ne'))
          (sub_ne_zero.mpr (hs1.trans hs2).ne')
      have hor0 := orient2_lineInter_right hD_ne
      rw [orient2_eq] at hor0
      simp only [x, orient2_eq] at hor0 ⊢
      linear_combination (z 0 - r' 0) * hor0
    have hxl_ne : ∀ z ∈ Q, z ≠ l' → z ≠ b → orient2 x l' z ≠ 0 := by
      intro z hz hzl hzb heq
      have h1 := h_or_xl z; rw [heq, mul_zero] at h1
      have h2 : orient2 l' b z = 0 :=
        (mul_eq_zero.mp h1.symm).resolve_left
          (neg_ne_zero.mpr (sub_ne_zero.mpr (hlb.trans hbx).ne'))
      exact hgen_or l' (by simp) b hbQ z hz (fun h ↦ hlb.ne (congrArg (· 0) h))
        hzl.symm hzb.symm h2
    have hxr_ne : ∀ z ∈ Q, z ≠ r' → z ≠ c → orient2 x r' z ≠ 0 := by
      intro z hz hzr hzc heq
      have h1 := h_or_xr z; rw [heq, mul_zero] at h1
      have h2 : orient2 c r' z = 0 :=
        (mul_eq_zero.mp h1.symm).resolve_left (sub_ne_zero.mpr (hxc.trans hcr).ne')
      exact hgen_or c hcQ r' (by simp) z hz (fun h ↦ hcr.ne (congrArg (· 0) h))
        hzc.symm hzr.symm h2
    have hal : a ≠ l' := by
      intro h
      have haP : l' ∈ ({q₁, q₂, q₃} : Finset _) := by
        rw [← hset, ← h]; exact Finset.mem_insert_self a {b, c}
      simp only [Finset.mem_insert, Finset.mem_singleton] at haP
      rcases haP with h1 | h1 | h1 <;> linarith [congrArg (· 0) h1]
    have har : a ≠ r' := by
      intro h
      have haP : r' ∈ ({q₁, q₂, q₃} : Finset _) := by
        rw [← hset, ← h]; exact Finset.mem_insert_self a {b, c}
      simp only [Finset.mem_insert, Finset.mem_singleton] at haP
      rcases haP with h1 | h1 | h1 <;> linarith [congrArg (· 0) h1]
    refine ⟨x, hlb.trans hbx, hxc.trans hcr,
      hxl_ne r' (by simp [Q]) (fun h ↦ hlr'.ne' (congrArg (· 0) h))
        (fun h ↦ (hbc_x.trans hcr).ne' (congrArg (· 0) h)),
      hxl_ne a haQ hal hab, hxr_ne a haQ har hac,
      Or.inl (Or.inl (segment_symm ℝ l' x ▸ openSegment_subset_segment ℝ l' x hb_seg)),
      Or.inl (Or.inr (openSegment_subset_segment ℝ x r' hc_seg))⟩
  -- Case split on `k ∈ {2, 3, 4}`.
  by_cases hk_eq3 : k = 3
  · -- 4-cup `(l', ch 1, ch 2, r')`
    subst hk_eq3
    let b := ch 1
    let c := ch 2
    have hb_mid : b ∈ ({q₁, q₂, q₃} : Finset _) := hmem_mid 1 (by decide) (by decide)
    have hc_mid : c ∈ ({q₁, q₂, q₃} : Finset _) := hmem_mid 2 (by decide) (by decide)
    have hbc : b ≠ c := fun h ↦ (hch_mono (by decide : (1 : Fin 4) < 2)).ne (congrArg (· 0) h)
    have hrem : (({q₁, q₂, q₃} : Finset _) \ {b, c}).card = 1 := by
      have hsub : ({b, c} : Finset _) ⊆ {q₁, q₂, q₃} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [hcard_3, Finset.card_pair hbc] at this; omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hrem
    have ha_mem : a ∈ ({q₁, q₂, q₃} : Finset _) \ {b, c} := ha_eq ▸ Finset.mem_singleton_self a
    have ha_mid : a ∈ ({q₁, q₂, q₃} : Finset _) := (Finset.mem_sdiff.mp ha_mem).1
    have hab : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp ha_mem).2 (by simp [h])
    have hac : a ≠ c := fun h ↦ (Finset.mem_sdiff.mp ha_mem).2 (by simp [h])
    have hset : ({a, b, c} : Finset _) = {q₁, q₂, q₃} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [hcard_3, Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hac]
    have hlb : l' 0 < b 0 := hch0 ▸ hch_mono (by decide : (0 : Fin 4) < 1)
    have hbc_x : b 0 < c 0 := hch_mono (by decide : (1 : Fin 4) < 2)
    have hcr : c 0 < r' 0 := hchlast ▸ hch_mono (by decide : (2 : Fin 4) < Fin.last 3)
    have hs1 : slope l' b < slope b c := by
      have := hch_cup.slope_lt 0 (by omega); simpa [b, c, hch0] using this
    have hs2 : slope b c < slope c r' := by
      have := hch_cup.slope_lt 1 (by omega)
      have h3 : ch (3 : Fin 4) = r' := hchlast
      simpa [b, c, h3] using this
    obtain ⟨x, hx⟩ := hcup_star' a b c hset hab hac hbc hlb hbc_x hcr hs1 hs2
    exact Or.inl ⟨a, b, c, x, hset, hab, hac, hbc, hx⟩
  · by_cases hk_eq4 : k = 4
    · -- 5-cup `(l', ch 1, ch 2, ch 3, r')` → `(l', ch 1, ch 2, r')` is a 4-cup!
      subst hk_eq4
      let b := ch 1
      let c := ch 2
      let a := ch 3
      have hb_mid : b ∈ ({q₁, q₂, q₃} : Finset _) := hmem_mid 1 (by decide) (by decide)
      have hc_mid : c ∈ ({q₁, q₂, q₃} : Finset _) := hmem_mid 2 (by decide) (by decide)
      have ha_mid : a ∈ ({q₁, q₂, q₃} : Finset _) := hmem_mid 3 (by decide) (by decide)
      have hbc : b ≠ c := fun h ↦ (hch_mono (by decide : (1 : Fin 5) < 2)).ne (congrArg (· 0) h)
      have hac : a ≠ c := fun h ↦ (hch_mono (by decide : (2 : Fin 5) < 3)).ne' (congrArg (· 0) h)
      have hab : a ≠ b := fun h ↦ (hch_mono (by decide : (1 : Fin 5) < 3)).ne' (congrArg (· 0) h)
      have hset : ({a, b, c} : Finset _) = {q₁, q₂, q₃} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [hcard_3, Finset.card_insert_of_notMem, Finset.card_pair hbc]
          simp [hab, hac]
      have hlb : l' 0 < b 0 := hch0 ▸ hch_mono (by decide : (0 : Fin 5) < 1)
      have hbc_x : b 0 < c 0 := hch_mono (by decide : (1 : Fin 5) < 2)
      have hca_x : c 0 < a 0 := hch_mono (by decide : (2 : Fin 5) < 3)
      have har_x : a 0 < r' 0 := hchlast ▸ hch_mono (by decide : (3 : Fin 5) < Fin.last 4)
      have hcr : c 0 < r' 0 := hca_x.trans har_x
      have hs1 : slope l' b < slope b c := by
        have := hch_cup.slope_lt 0 (by omega); simpa [b, c, hch0] using this
      have hs23 : slope b c < slope c a := by
        have := hch_cup.slope_lt 1 (by omega); simpa [b, c, a] using this
      have hs34 : slope c a < slope a r' := by
        have := hch_cup.slope_lt 2 (by omega)
        have h4 : ch (4 : Fin 5) = r' := hchlast
        simpa [c, a, h4] using this
      have hs2 : slope b c < slope c r' := by
        have hca_sl : slope c a < slope c r' := by
          have h1 : 0 < a 0 - c 0 := sub_pos.mpr hca_x
          have h2 : 0 < r' 0 - a 0 := sub_pos.mpr har_x
          have h3 : 0 < r' 0 - c 0 := sub_pos.mpr hcr
          simp only [slope_eq] at hs34 ⊢
          rw [div_lt_div_iff₀ h1 h2] at hs34
          rw [div_lt_div_iff₀ h1 h3]
          nlinarith
        exact hs23.trans hca_sl
      obtain ⟨x, hx⟩ := hcup_star' a b c hset hab hac hbc hlb hbc_x hcr hs1 hs2
      exact Or.inl ⟨a, b, c, x, hset, hab, hac, hbc, hx⟩
    · -- `k = 2`: lower hull is `l' → d → r'`.
      have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      let d := ch 1
      have hd_mid : d ∈ ({q₁, q₂, q₃} : Finset _) := hmem_mid 1 (by decide) (by decide)
      have hdQ : d ∈ Q := hchQ 1
      have hld_x : l' 0 < d 0 := hch0 ▸ hch_mono (by decide : (0 : Fin 3) < 1)
      have hdr_x : d 0 < r' 0 := hchlast ▸ hch_mono (by decide : (1 : Fin 3) < Fin.last 2)
      have hd_below : orient2 l' r' d < 0 := by
        have hcup0 := hch_cup.slope_lt 0 (by omega)
        have h2 : ch (2 : Fin 3) = r' := hchlast
        have hsl : slope l' d < slope d r' := by simpa [d, hch0, h2] using hcup0
        have hor := (orient2_pos_iff_slope_lt hld_x hdr_x).mpr hsl
        have hcy : orient2 l' r' d = -orient2 l' d r' := orient2_swap_bc l' d r'
        linarith
      -- Extract the other two points `e₁, e₂ ∈ {q₁, q₂, q₃} \ {d}`.
      have hrem : (({q₁, q₂, q₃} : Finset _) \ {d}).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hd_mid)
        rw [hcard_3, Finset.card_singleton] at this; omega
      obtain ⟨e₁, e₂, he12, hrem_eq⟩ := Finset.card_eq_two.mp hrem
      have he1_mem : e₁ ∈ ({q₁, q₂, q₃} : Finset _) \ {d} := hrem_eq ▸ by simp
      have he2_mem : e₂ ∈ ({q₁, q₂, q₃} : Finset _) \ {d} := hrem_eq ▸ by simp
      have he1_mid : e₁ ∈ ({q₁, q₂, q₃} : Finset _) := (Finset.mem_sdiff.mp he1_mem).1
      have he2_mid : e₂ ∈ ({q₁, q₂, q₃} : Finset _) := (Finset.mem_sdiff.mp he2_mem).1
      have he1_ne_d : e₁ ≠ d := by simpa using (Finset.mem_sdiff.mp he1_mem).2
      have he2_ne_d : e₂ ≠ d := by simpa using (Finset.mem_sdiff.mp he2_mem).2
      have hset_de : ({d, e₁, e₂} : Finset _) = {q₁, q₂, q₃} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [hcard_3, Finset.card_insert_of_notMem, Finset.card_pair he12]
          simp [he1_ne_d.symm, he2_ne_d.symm]
      have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen'
      have hmem_above : ∀ z ∈ ({e₁, e₂} : Finset _),
          0 < orient2 l' d z ∧ 0 < orient2 d r' z := by
        intro z hz
        have hz_mid : z ∈ ({q₁, q₂, q₃} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hzQ : z ∈ Q := by
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz_mid ⊢
          rcases hz_mid with rfl | rfl | rfl <;> simp
        have hzd : z ≠ d := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hzl : z ≠ l' := by
          intro h; subst h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mid
          rcases hz_mid with h | h | h <;> linarith [congrArg (· 0) h]
        have hzr : z ≠ r' := by
          intro h; subst h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mid
          rcases hz_mid with h | h | h <;> linarith [congrArg (· 0) h]
        have h0 : 0 ≤ orient2 l' d z := by
          have := hch_above 0 z hzQ; simpa [d, hch0] using this
        have h1 : 0 ≤ orient2 d r' z := by
          have := hch_above 1 z hzQ
          have hc1 : ch (1 : Fin 2).castSucc = d := rfl
          have hc2 : ch (1 : Fin 2).succ = r' := hchlast
          rwa [hc1, hc2] at this
        refine ⟨lt_of_le_of_ne h0 (Ne.symm (hgen_or l' (by simp) d hdQ z hzQ
          (fun h ↦ hld_x.ne (congrArg (· 0) h)) hzl.symm hzd.symm)),
          lt_of_le_of_ne h1 (Ne.symm (hgen_or d hdQ r' (by simp) z hzQ
          (fun h ↦ hdr_x.ne (congrArg (· 0) h)) hzd.symm hzr.symm))⟩
      have he1_ab := hmem_above e₁ (by simp)
      have he2_ab := hmem_above e₂ (by simp)
      -- Check signs of `orient2 l' r' e₁` and `orient2 l' r' e₂`.
      have he1Q : e₁ ∈ Q := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at he1_mid ⊢
        rcases he1_mid with rfl | rfl | rfl <;> simp
      have he2Q : e₂ ∈ Q := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at he2_mid ⊢
        rcases he2_mid with rfl | rfl | rfl <;> simp
      have hmid_x : ∀ z ∈ ({q₁, q₂, q₃} : Finset _), l' 0 < z 0 ∧ z 0 < r' 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨hlq1, hq12.trans (hq23.trans hq3r)⟩
        · exact ⟨hlq1.trans hq12, hq23.trans hq3r⟩
        · exact ⟨hlq1.trans (hq12.trans hq23), hq3r⟩
      have he1_x : l' 0 < e₁ 0 ∧ e₁ 0 < r' 0 := hmid_x e₁ he1_mid
      have he2_x : l' 0 < e₂ 0 ∧ e₂ 0 < r' 0 := hmid_x e₂ he2_mid
      have hs_e1 : orient2 l' r' e₁ ≠ 0 :=
        hgen_or l' (by simp) r' (by simp) e₁ he1Q (fun h ↦ hlr'.ne (congrArg (· 0) h))
          (fun h ↦ he1_x.1.ne (congrArg (· 0) h)) (fun h ↦ he1_x.2.ne' (congrArg (· 0) h))
      have hs_e2 : orient2 l' r' e₂ ≠ 0 :=
        hgen_or l' (by simp) r' (by simp) e₂ he2Q (fun h ↦ hlr'.ne (congrArg (· 0) h))
          (fun h ↦ he2_x.1.ne (congrArg (· 0) h)) (fun h ↦ he2_x.2.ne' (congrArg (· 0) h))
      -- Helper for split quad when `a ∈ {e₁, e₂}` is below `ℓ(l', r')` and `c` is above.
      have hsplit_quad : ∀ (a c : EuclideanSpace ℝ (Fin 2)),
          ({a, d, c} : Finset _) = {q₁, q₂, q₃} → a ≠ d → a ≠ c → d ≠ c →
          l' 0 < c 0 → c 0 < r' 0 →
          0 < orient2 l' d a → 0 < orient2 d r' a → orient2 l' r' a < 0 →
          0 < orient2 l' r' c →
          0 < orient2 l' d r' ∧ 0 < orient2 d r' c ∧ 0 < orient2 r' c l' ∧ 0 < orient2 c l' d ∧
          0 < orient2 l' d a ∧ 0 < orient2 d r' a ∧
          0 < orient2 r' c a ∧ 0 < orient2 c l' a := by
        intro a c _ _ _ _ hlc hcr had1 had2 ha_bel hc_ab
        have hldr : 0 < orient2 l' d r' := by rw [orient2_swap_bc] at hd_below; linarith
        have hrcl : 0 < orient2 r' c l' := by rw [orient2_cycle]; exact hc_ab
        have h_sl_ld : slope l' d < slope l' r' := by
          have h1 : 0 < d 0 - l' 0 := sub_pos.mpr hld_x
          have h2 : 0 < r' 0 - l' 0 := sub_pos.mpr hlr'
          rw [orient2_eq] at hd_below
          simp only [slope_eq]; rw [div_lt_div_iff₀ h1 h2]; linarith
        have h_sl_lr_c : slope l' r' < slope l' c := by
          have h1 : 0 < r' 0 - l' 0 := sub_pos.mpr hlr'
          have h2 : 0 < c 0 - l' 0 := sub_pos.mpr hlc
          rw [orient2_eq] at hc_ab
          simp only [slope_eq]; rw [div_lt_div_iff₀ h1 h2]; linarith
        have hcld : 0 < orient2 c l' d := by
          have hsl : slope l' d < slope l' c := h_sl_ld.trans h_sl_lr_c
          have h1 : 0 < d 0 - l' 0 := sub_pos.mpr hld_x
          have h2 : 0 < c 0 - l' 0 := sub_pos.mpr hlc
          simp only [slope_eq] at hsl; rw [div_lt_div_iff₀ h1 h2] at hsl
          rw [orient2_eq]; linarith
        have h_sl_dr : slope l' r' < slope d r' := by
          have h1 : 0 < r' 0 - l' 0 := sub_pos.mpr hlr'
          have h2 : 0 < r' 0 - d 0 := sub_pos.mpr hdr_x
          rw [orient2_eq] at hd_below
          simp only [slope_eq]; rw [div_lt_div_iff₀ h1 h2]; linarith
        have h_sl_cr : slope c r' < slope l' r' := by
          have h1 : 0 < r' 0 - c 0 := sub_pos.mpr hcr
          have h2 : 0 < r' 0 - l' 0 := sub_pos.mpr hlr'
          rw [orient2_eq] at hc_ab
          simp only [slope_eq]; rw [div_lt_div_iff₀ h1 h2]; linarith
        have hdrc : 0 < orient2 d r' c := by
          have hsl : slope c r' < slope d r' := h_sl_cr.trans h_sl_dr
          have h1 : 0 < r' 0 - c 0 := sub_pos.mpr hcr
          have h2 : 0 < r' 0 - d 0 := sub_pos.mpr hdr_x
          simp only [slope_eq] at hsl; rw [div_lt_div_iff₀ h1 h2] at hsl
          rw [orient2_eq]; linarith
        have harl : 0 < orient2 r' l' a := by rw [orient2_swap_ab] at ha_bel; linarith
        have hcomb1 : orient2 l' d r' * orient2 r' c a =
            orient2 d r' a * orient2 r' c l' + orient2 r' l' a * orient2 d r' c := by
          simp only [orient2_eq]; ring
        have hcomb2 : orient2 l' d r' * orient2 c l' a =
            orient2 r' l' a * orient2 c l' d + orient2 l' d a * orient2 r' c l' := by
          simp only [orient2_eq]; ring
        have hrca : 0 < orient2 r' c a := by nlinarith
        have hcla : 0 < orient2 c l' a := by nlinarith
        exact ⟨hldr, hdrc, hrcl, hcld, had1, had2, hrca, hcla⟩
      rcases lt_or_gt_of_ne hs_e1 with he1_bel | he1_above <;>
      rcases lt_or_gt_of_ne hs_e2 with he2_bel | he2_above
      · -- Both `e₁, e₂` strictly below `ℓ(l', r')` → strictly inside `△ l' d r'`!
        have hgen_tri : InGeneralPosition {l', d, r', e₁, e₂} := by
          have hEq : ({l', d, r', e₁, e₂} : Finset _) = Q := by
            have h1 : ({l', d, r', e₁, e₂} : Finset _) = insert l' (insert r' {d, e₁, e₂}) := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
                     by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
            have h2 : insert l' (insert r' ({q₁, q₂, q₃} : Finset _)) = Q := by
              ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
                     by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
            rw [h1, hset_de, h2]
          rw [hEq]; exact hgen'
        have htri_e1 : StrictInTriangle l' d r' e₁ :=
          Or.inl ⟨he1_ab.1, he1_ab.2, by rw [orient2_swap_ab] at he1_bel; linarith⟩
        have htri_e2 : StrictInTriangle l' d r' e₂ :=
          Or.inl ⟨he2_ab.1, he2_ab.2, by rw [orient2_swap_ab] at he2_bel; linarith⟩
        obtain ⟨x, hx_tri, hx_segs⟩ := triangle_two_interior_star hgen_tri
          (fun h ↦ hld_x.ne (congrArg (· 0) h)) (fun h ↦ hlr'.ne (congrArg (· 0) h))
          (fun h ↦ hdr_x.ne (congrArg (· 0) h)) he12 htri_e1 htri_e2
        have hldr : 0 < orient2 l' d r' := by rw [orient2_swap_bc] at hd_below; linarith
        have hx_pos : 0 < orient2 l' d x ∧ 0 < orient2 d r' x ∧ 0 < orient2 r' l' x := by
          rcases hx_tri with h | ⟨h1, h2, h3⟩
          · exact h
          · exfalso
            have : orient2 l' d r' = orient2 l' d x + orient2 d r' x + orient2 r' l' x := by
              simp only [orient2_eq]; ring
            linarith
        have hx_bary : orient2 l' d r' * x 0 =
            orient2 d r' x * l' 0 + orient2 r' l' x * d 0 + orient2 l' d x * r' 0 := by
          simp only [orient2_eq]; ring
        have hsum_x : orient2 l' d r' =
            orient2 d r' x + orient2 r' l' x + orient2 l' d x := by
          simp only [orient2_eq]; ring
        have hx_gt : l' 0 < x 0 := by
          have h1 : 0 < orient2 r' l' x * (d 0 - l' 0) + orient2 l' d x * (r' 0 - l' 0) :=
            add_pos (mul_pos hx_pos.2.2 (sub_pos.mpr hld_x))
              (mul_pos hx_pos.1 (sub_pos.mpr hlr'))
          have h2 : orient2 l' d r' * (x 0 - l' 0) =
              orient2 r' l' x * (d 0 - l' 0) + orient2 l' d x * (r' 0 - l' 0) := by
            linear_combination hx_bary - l' 0 * hsum_x
          exact sub_pos.mp (pos_of_mul_pos_right (h2 ▸ h1) hldr.le)
        have hx_lt : x 0 < r' 0 := by
          have h1 : 0 < orient2 d r' x * (r' 0 - l' 0) + orient2 r' l' x * (r' 0 - d 0) :=
            add_pos (mul_pos hx_pos.2.1 (sub_pos.mpr hlr'))
              (mul_pos hx_pos.2.2 (sub_pos.mpr hdr_x))
          have h2 : orient2 l' d r' * (r' 0 - x 0) =
              orient2 d r' x * (r' 0 - l' 0) + orient2 r' l' x * (r' 0 - d 0) := by
            linear_combination -hx_bary + r' 0 * hsum_x
          exact sub_pos.mp (pos_of_mul_pos_right (h2 ▸ h1) hldr.le)
        have hxlr : orient2 x l' r' ≠ 0 := by
          have hEq : orient2 x l' r' = -orient2 r' l' x := by simp only [orient2_eq]; ring
          rw [hEq]; exact neg_ne_zero.mpr hx_pos.2.2.ne'
        have hxld : orient2 x l' d ≠ 0 := by
          have hEq : orient2 x l' d = orient2 l' d x := by simp only [orient2_eq]; ring
          rw [hEq]; exact hx_pos.1.ne'
        have hxrd : orient2 x r' d ≠ 0 := by
          have hEq : orient2 x r' d = -orient2 d r' x := by simp only [orient2_eq]; ring
          rw [hEq]; exact neg_ne_zero.mpr hx_pos.2.1.ne'
        have hcov : e₁ ∈ segment ℝ x l' ∪ segment ℝ x r' ∪ segment ℝ x d ∧
            e₂ ∈ segment ℝ x l' ∪ segment ℝ x r' ∪ segment ℝ x d := by
          have toSeg : ∀ u z, z ∈ openSegment ℝ u x → z ∈ segment ℝ x u := fun u z hz ↦
            segment_symm ℝ u x ▸ openSegment_subset_segment ℝ u x hz
          rcases hx_segs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl (Or.inl (toSeg _ _ h1)), Or.inr (toSeg _ _ h2)⟩
          · exact ⟨Or.inr (toSeg _ _ h2), Or.inl (Or.inl (toSeg _ _ h1))⟩
          · exact ⟨Or.inl (Or.inl (toSeg _ _ h1)), Or.inl (Or.inr (toSeg _ _ h2))⟩
          · exact ⟨Or.inl (Or.inr (toSeg _ _ h2)), Or.inl (Or.inl (toSeg _ _ h1))⟩
          · exact ⟨Or.inr (toSeg _ _ h1), Or.inl (Or.inr (toSeg _ _ h2))⟩
          · exact ⟨Or.inl (Or.inr (toSeg _ _ h2)), Or.inr (toSeg _ _ h1)⟩
        exact Or.inl ⟨d, e₁, e₂, x, hset_de, he1_ne_d.symm, he2_ne_d.symm, he12,
          hx_gt, hx_lt, hxlr, hxld, hxrd, hcov.1, hcov.2⟩
      · -- `e₁` below, `e₂` above → Output 2 with `(a, b, c) = (e₁, d, e₂)`!
        have hset' : ({e₁, d, e₂} : Finset _) = {q₁, q₂, q₃} := by
          rw [← hset_de]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        exact Or.inr ⟨e₁, d, e₂, hset', he1_ne_d, he12, he2_ne_d.symm, hd_below, he2_above,
          hsplit_quad e₁ e₂ hset' he1_ne_d he12 he2_ne_d.symm he2_x.1 he2_x.2
            he1_ab.1 he1_ab.2 he1_bel he2_above⟩
      · -- `e₂` below, `e₁` above → Output 2 with `(a, b, c) = (e₂, d, e₁)`!
        have hset' : ({e₂, d, e₁} : Finset _) = {q₁, q₂, q₃} := by
          rw [← hset_de]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        exact Or.inr ⟨e₂, d, e₁, hset', he2_ne_d, he12.symm, he1_ne_d.symm, hd_below, he1_above,
          hsplit_quad e₂ e₁ hset' he2_ne_d he12.symm he1_ne_d.symm he1_x.1 he1_x.2
            he2_ab.1 he2_ab.2 he2_bel he1_above⟩
      · -- Both `e₁, e₂` strictly above `ℓ(l', r')` → contradicts `2 ≤ card_below`!
        exfalso
        have hsub : ({q₁, q₂, q₃} : Finset _).filter (fun z ↦ orient2 l' r' z < 0) ⊆ {d} := by
          intro z hz
          have hz' := Finset.mem_filter.mp hz
          have hz_de : z ∈ ({d, e₁, e₂} : Finset _) := hset_de ▸ hz'.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_de ⊢
          rcases hz_de with rfl | rfl | rfl
          · rfl
          · linarith [hz'.2]
          · linarith [hz'.2]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega

/-- **5-point general-position classification** in a vertical strip (`main.tex:365-403, 497-532`):
given five points `l, p₁, p₂, p₃, r` in general position with `l 0 < p₁ 0 < p₂ 0 < p₃ 0 < r 0`,
either:
1. *(Star case — 3-vertex hull, 5-vertex hull, or same-side 4-vertex hull)*: there exists a star
   center `x` with `l 0 < x 0 < r 0` and a permutation `(a, b, c)` of `{p₁, p₂, p₃}` such that
   `orient2 x l r ≠ 0`, `orient2 x l a ≠ 0`, `orient2 x r a ≠ 0`, and both `b` and `c` lie on
   `segment ℝ x l ∪ segment ℝ x r ∪ segment ℝ x a`; OR
2. *(Split convex quadrilateral case — 4-vertex hull with opposite sides)*: there exists a
   permutation `(a, b, c)` of `{p₁, p₂, p₃}` such that `orient2 l r b < 0`, `0 < orient2 l r c`,
   `(l, b, r, c)` is a strictly convex CCW quadrilateral, and `a` lies strictly inside it
   (`0 < orient2 l b a`, `0 < orient2 b r a`, `0 < orient2 r c a`, `0 < orient2 c l a`). -/
theorem five_point_hull_cases {l p₁ p₂ p₃ r : EuclideanSpace ℝ (Fin 2)}
    (hgen : InGeneralPosition {l, p₁, p₂, p₃, r})
    (hl1 : l 0 < p₁ 0) (h12 : p₁ 0 < p₂ 0) (h23 : p₂ 0 < p₃ 0) (hr3 : p₃ 0 < r 0) :
    (∃ (a b c x : EuclideanSpace ℝ (Fin 2)),
      ({a, b, c} : Finset _) = {p₁, p₂, p₃} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      l 0 < x 0 ∧ x 0 < r 0 ∧
      orient2 x l r ≠ 0 ∧ orient2 x l a ≠ 0 ∧ orient2 x r a ≠ 0 ∧
      b ∈ segment ℝ x l ∪ segment ℝ x r ∪ segment ℝ x a ∧
      c ∈ segment ℝ x l ∪ segment ℝ x r ∪ segment ℝ x a) ∨
    (∃ (a b c : EuclideanSpace ℝ (Fin 2)),
      ({a, b, c} : Finset _) = {p₁, p₂, p₃} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      orient2 l r b < 0 ∧ 0 < orient2 l r c ∧
      0 < orient2 l b r ∧ 0 < orient2 b r c ∧ 0 < orient2 r c l ∧ 0 < orient2 c l b ∧
      0 < orient2 l b a ∧ 0 < orient2 b r a ∧
      0 < orient2 r c a ∧ 0 < orient2 c l a) := by
  classical
  -- Dispatch on whether ≥ 2 of `{p₁, p₂, p₃}` lie below `ℓ(l, r)`; else apply `reflectY`.
  by_cases h2 : 2 ≤ (({p₁, p₂, p₃} : Finset _).filter (fun z ↦ orient2 l r z < 0)).card
  · exact five_point_hull_cases_ge2_below hgen hl1 h12 h23 hr3 h2
  · have hgen_ref : InGeneralPosition {reflectY l, reflectY p₁, reflectY p₂, reflectY p₃,
        reflectY r} := by
      have himg : ({reflectY l, reflectY p₁, reflectY p₂, reflectY p₃, reflectY r} : Finset _) =
          ({l, p₁, p₂, p₃, r} : Finset _).image reflectY := by
        simp [Finset.image_insert]
      rw [himg]
      exact inGeneralPosition_image_equiv reflectY hgen
    have hcard_3 : ({p₁, p₂, p₃} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; intro h; linarith [congrArg (· 0) h]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h12.ne (congrArg (· 0) h), fun h ↦ (h12.trans h23).ne (congrArg (· 0) h)⟩
    have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen
    have hcard_above : 2 ≤ (({p₁, p₂, p₃} : Finset _).filter (fun z ↦ 0 < orient2 l r z)).card := by
      have hpart : ({p₁, p₂, p₃} : Finset _).filter (fun z ↦ orient2 l r z < 0) ∪
          ({p₁, p₂, p₃} : Finset _).filter (fun z ↦ 0 < orient2 l r z) = {p₁, p₂, p₃} := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          have hzQ : z ∈ ({l, p₁, p₂, p₃, r} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl <;> simp
          have hzx : l 0 < z 0 ∧ z 0 < r 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> constructor <;> linarith
          have hne : orient2 l r z ≠ 0 :=
            hgen_or l (by simp) r (by simp) z hzQ
              (fun h ↦ (by linarith : l 0 < r 0).ne (congrArg (· 0) h))
              (fun h ↦ hzx.1.ne (congrArg (· 0) h)) (fun h ↦ hzx.2.ne' (congrArg (· 0) h))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hz, hlt⟩
          · exact Or.inr ⟨hz, hgt⟩
      have hdisj : Disjoint (({p₁, p₂, p₃} : Finset _).filter (fun z ↦ orient2 l r z < 0))
          (({p₁, p₂, p₃} : Finset _).filter (fun z ↦ 0 < orient2 l r z)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        linarith [(Finset.mem_filter.mp hz1).2, (Finset.mem_filter.mp hz2).2]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hpart, hcard_3] at hsum
      omega
    have h2_ref : 2 ≤ (({reflectY p₁, reflectY p₂, reflectY p₃} : Finset _).filter
        (fun z ↦ orient2 (reflectY l) (reflectY r) z < 0)).card := by
      have himg : ({reflectY p₁, reflectY p₂, reflectY p₃} : Finset _).filter
          (fun z ↦ orient2 (reflectY l) (reflectY r) z < 0) =
          (({p₁, p₂, p₃} : Finset _).filter (fun z ↦ 0 < orient2 l r z)).image reflectY := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hor⟩
          refine ⟨reflectY z, ⟨?_, ?_⟩, reflectY_reflectY z⟩
          · rcases hz with rfl | rfl | rfl <;> simp
          · have h1 := orient2_reflectY l r (reflectY z)
            simp only [reflectY_reflectY] at h1
            linarith
        · rintro ⟨w, ⟨hw, hor⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rcases hw with rfl | rfl | rfl <;> simp
          · rw [orient2_reflectY]; linarith
      rw [himg, Finset.card_image_of_injective _ reflectY.injective]
      exact hcard_above
    have href_triple : ∀ u' v' w' : EuclideanSpace ℝ (Fin 2),
        ({u', v', w'} : Finset _) = {reflectY p₁, reflectY p₂, reflectY p₃} →
        ({reflectY u', reflectY v', reflectY w'} : Finset _) = {p₁, p₂, p₃} := by
      intro u' v' w' hEq
      have h1 := congrArg (Finset.image reflectY) hEq
      simpa [Finset.image_insert] using h1
    rcases five_point_hull_cases_ge2_below
        hgen_ref (by simpa using hl1) (by simpa using h12) (by simpa using h23) (by simpa using hr3)
        h2_ref with
      ⟨a', b', c', x', hset', hab', hac', hbc', hxl', hxr', hxlr', hxla', hxra', hb', hc'⟩ |
      ⟨a', b', c', hset', hab', hac', hbc', hbel', habv', h1', h2', h3', h4', ha1', ha2', ha3',
        ha4'⟩
    · let a := reflectY a'; let b := reflectY b'; let c := reflectY c'; let x := reflectY x'
      have hset : ({a, b, c} : Finset _) = {p₁, p₂, p₃} := href_triple a' b' c' hset'
      have hmap_seg : ∀ u v z, z ∈ segment ℝ u v →
          reflectY z ∈ segment ℝ (reflectY u) (reflectY v) := by
        rintro u v z ⟨s, t, hs, ht, hst, rfl⟩
        exact ⟨s, t, hs, ht, hst, by simp [map_add, map_smul]⟩
      have hb_seg : b ∈ segment ℝ x l ∪ segment ℝ x r ∪ segment ℝ x a := by
        rcases hb' with (h | h) | h
        · exact Or.inl (Or.inl (by simpa [b, x] using hmap_seg _ _ _ h))
        · exact Or.inl (Or.inr (by simpa [b, x] using hmap_seg _ _ _ h))
        · exact Or.inr (by simpa [b, x, a] using hmap_seg _ _ _ h)
      have hc_seg : c ∈ segment ℝ x l ∪ segment ℝ x r ∪ segment ℝ x a := by
        rcases hc' with (h | h) | h
        · exact Or.inl (Or.inl (by simpa [c, x] using hmap_seg _ _ _ h))
        · exact Or.inl (Or.inr (by simpa [c, x] using hmap_seg _ _ _ h))
        · exact Or.inr (by simpa [c, x, a] using hmap_seg _ _ _ h)
      refine Or.inl ⟨a, b, c, x, hset,
        fun h ↦ hab' (reflectY.injective h), fun h ↦ hac' (reflectY.injective h),
        fun h ↦ hbc' (reflectY.injective h), by simpa [x] using hxl', by simpa [x] using hxr',
        ?_, ?_, ?_, hb_seg, hc_seg⟩
      · intro h; apply hxlr'
        have := orient2_reflectY x l r; simp only [x, reflectY_reflectY] at this; linarith
      · intro h; apply hxla'
        have := orient2_reflectY x l a; simp only [x, a, reflectY_reflectY] at this; linarith
      · intro h; apply hxra'
        have := orient2_reflectY x r a; simp only [x, a, reflectY_reflectY] at this; linarith
    · -- Reflection of Output 2: swap `b` and `c`!
      let a := reflectY a'; let b := reflectY c'; let c := reflectY b'
      have hset : ({a, b, c} : Finset _) = {p₁, p₂, p₃} := by
        rw [← href_triple a' b' c' hset']; ext z
        simp only [a, b, c, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      refine Or.inr ⟨a, b, c, hset, fun h ↦ hac' (reflectY.injective h),
        fun h ↦ hab' (reflectY.injective h), fun h ↦ hbc' (reflectY.injective h).symm,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [a, b, c]
        simp only [orient2_eq, reflectY_apply_zero, reflectY_apply_one] at hbel' habv' h1' h2' h3'
        simp only [orient2_eq, reflectY_apply_zero, reflectY_apply_one] at h4' ha1' ha2' ha3' ha4' ⊢
        linarith

end FivePointClassification

end Papers.arxiv_2303_04350

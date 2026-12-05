module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.PathRadial

/-!
# Polar Ray Visibility Calculus (Section 4.3 Support)

Develops the pure-algebra polar-ray ordering and non-crossing ray-distance calculus around a
supporting boundary vertex `q`, together with barycentric triple characterization and the
radial-neighbor impossibility lemma for simple polygons.

## Main definitions

* `polarParam`: monotone polar-angle parameter `-lineProj q b z / ‖z - q‖` in a supporting
  upper half-plane at `q`.
* `rayDist`, `rayHit`: ray-intersection distance and intersection point on a non-radial segment.

## Main results

* `filter_isRotated_of_isRotated`
* `rayDist_le_of_noncrossing_overlap`, `rayDist_lt_of_le_in_open_overlap`
* `false_of_both_neighbors_same_ray`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Rotation-Filter Commutation and Polar Ray Primitives -/

/-- Filtering a list by a predicate preserves `List.IsRotated`. -/
theorem filter_isRotated_of_isRotated {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁.IsRotated l₂) : (l₁.filter p).IsRotated (l₂.filter p) := by
  obtain ⟨k, rfl⟩ := h
  have hrot : l₁.rotate k = l₁.drop (k % l₁.length) ++ l₁.take (k % l₁.length) := by
    by_cases hlen : l₁.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simp
    · rw [← List.rotate_mod]
      exact List.rotate_eq_drop_append_take (Nat.mod_lt _ (Nat.pos_of_ne_zero hlen)).le
  rw [hrot, List.filter_append]
  have horig : l₁ = l₁.take (k % l₁.length) ++ l₁.drop (k % l₁.length) :=
    (List.take_append_drop _ _).symm
  conv_lhs => rw [horig, List.filter_append]
  exact ⟨((l₁.take (k % l₁.length)).filter p).length, by rw [List.rotate_append_length_eq]⟩

private theorem norm_sub_sq_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- The Euclidean distance between distinct points is strictly positive. -/
theorem norm_sub_pos_of_ne {u v : EuclideanSpace ℝ (Fin 2)} (h : u ≠ v) :
    0 < ‖u - v‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h)

private theorem norm_sub_sq_pos_of_ne {u v : EuclideanSpace ℝ (Fin 2)} (h : u ≠ v) :
    0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [← norm_sub_sq_eq]; exact sq_pos_of_pos (norm_sub_pos_of_ne h)

private theorem lineProj_sq_add_orient2D_sq (q b z : EuclideanSpace ℝ (Fin 2)) :
    lineProj q b z ^ 2 + orient2D q b z ^ 2 =
      ((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * ((z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2) := by
  rw [lineProj_eq, orient2D_eq]; ring

private theorem norm_sq_mul_orient2D_eq (q b u v : EuclideanSpace ℝ (Fin 2)) :
    ((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * orient2D q u v =
      lineProj q b u * orient2D q b v - orient2D q b u * lineProj q b v := by
  rw [lineProj_eq, lineProj_eq, orient2D_eq, orient2D_eq, orient2D_eq]; ring

/-- Monotone polar-angle parameter `-lineProj q b z / ‖z - q‖` in the upper half-plane at `q`. -/
noncomputable def polarParam (q b z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -lineProj q b z / ‖z - q‖

private noncomputable def invRayScale (q u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (orient2D q u w + orient2D q w v) / orient2D q u v

private noncomputable def rayScale (q u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  orient2D q u v / (orient2D q u w + orient2D q w v)

/-- Radial distance from `q` to the ray intersection with segment `[u, v]` along ray `q → w`. -/
noncomputable def rayDist (q u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rayScale q u v w * ‖w - q‖

/-- Intersection point of the ray `q → w` with segment `[u, v]`. -/
noncomputable def rayHit (q u v w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  q + rayScale q u v w • (w - q)

/-- Positive orientation `0 < orient2D q u v` strictly increases `polarParam q b`. -/
theorem polarParam_lt_of_orient2D_pos {q b u v : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hu : u ≠ q) (hv : v ≠ q) (huy : 0 ≤ orient2D q b u) (hvy : 0 ≤ orient2D q b v)
    (hor : 0 < orient2D q u v) :
    polarParam q b u < polarParam q b v := by
  have hD : 0 < (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := norm_sub_sq_pos_of_ne hqb.symm
  have hnu : 0 < ‖u - q‖ := norm_sub_pos_of_ne hu
  have hnv : 0 < ‖v - q‖ := norm_sub_pos_of_ne hv
  let xu := lineProj q b u / ‖u - q‖
  let yu := orient2D q b u / ‖u - q‖
  let xv := lineProj q b v / ‖v - q‖
  let yv := orient2D q b v / ‖v - q‖
  have hcirc_u : xu ^ 2 + yu ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
    dsimp only [xu, yu]; rw [div_pow, div_pow, ← add_div, lineProj_sq_add_orient2D_sq,
      ← norm_sub_sq_eq u q, mul_div_cancel_right₀ _ (pow_pos hnu 2).ne']
  have hcirc_v : xv ^ 2 + yv ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
    dsimp only [xv, yv]; rw [div_pow, div_pow, ← add_div, lineProj_sq_add_orient2D_sq,
      ← norm_sub_sq_eq v q, mul_div_cancel_right₀ _ (pow_pos hnv 2).ne']
  have hcross : 0 < xu * yv - yu * xv := by
    have hmul : xu * yv - yu * xv =
        (((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * orient2D q u v) / (‖u - q‖ * ‖v - q‖) := by
      dsimp only [xu, yu, xv, yv]; rw [norm_sq_mul_orient2D_eq]; field_simp [hnu.ne', hnv.ne']
    rw [hmul]; exact div_pos (mul_pos hD hor) (mul_pos hnu hnv)
  have hyu_nn : 0 ≤ yu := div_nonneg huy hnu.le
  have hyv_nn : 0 ≤ yv := div_nonneg hvy hnv.le
  suffices h : xv < xu by
    unfold polarParam; dsimp only [xu, xv] at h; rw [neg_div, neg_div]; linarith
  by_contra hle; push Not at hle
  by_cases hxu0 : 0 ≤ xu
  · have hyv_le : yv ≤ yu := by nlinarith
    nlinarith
  · by_cases hxv0 : xv ≤ 0
    · have hyu_le : yu ≤ yv := by nlinarith
      nlinarith
    · nlinarith

private theorem orient2D_nonneg_of_polarParam_le {q b u v : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hu : u ≠ q) (hv : v ≠ q) (huy : 0 ≤ orient2D q b u) (hvy : 0 ≤ orient2D q b v)
    (hle : polarParam q b u ≤ polarParam q b v) :
    0 ≤ orient2D q u v := by
  by_contra hlt; push Not at hlt
  have hgt : 0 < orient2D q v u := by rw [orient2D_swap_bc]; linarith
  linarith [polarParam_lt_of_orient2D_pos hqb hv hu hvy huy hgt]

private theorem orient2D_pos_of_polarParam_lt {q b u v : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hu : u ≠ q) (hv : v ≠ q) (huy : 0 ≤ orient2D q b u) (hvy : 0 ≤ orient2D q b v)
    (hlt : polarParam q b u < polarParam q b v)
    (hnot : ¬(orient2D q b u = 0 ∧ orient2D q b v = 0)) :
    0 < orient2D q u v := by
  have hD : 0 < (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := norm_sub_sq_pos_of_ne hqb.symm
  have hnu : 0 < ‖u - q‖ := norm_sub_pos_of_ne hu
  have hnv : 0 < ‖v - q‖ := norm_sub_pos_of_ne hv
  let xu := lineProj q b u / ‖u - q‖
  let yu := orient2D q b u / ‖u - q‖
  let xv := lineProj q b v / ‖v - q‖
  let yv := orient2D q b v / ‖v - q‖
  have hxv_lt : xv < xu := by
    unfold polarParam at hlt; dsimp only [xu, xv]; rw [neg_div, neg_div] at hlt; linarith
  have hcirc_u : xu ^ 2 + yu ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
    dsimp only [xu, yu]; rw [div_pow, div_pow, ← add_div, lineProj_sq_add_orient2D_sq,
      ← norm_sub_sq_eq u q, mul_div_cancel_right₀ _ (pow_pos hnu 2).ne']
  have hcirc_v : xv ^ 2 + yv ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
    dsimp only [xv, yv]; rw [div_pow, div_pow, ← add_div, lineProj_sq_add_orient2D_sq,
      ← norm_sub_sq_eq v q, mul_div_cancel_right₀ _ (pow_pos hnv 2).ne']
  have hyu_nn : 0 ≤ yu := div_nonneg huy hnu.le
  have hyv_nn : 0 ≤ yv := div_nonneg hvy hnv.le
  have hcross : 0 < xu * yv - yu * xv := by
    by_cases hxv0 : 0 ≤ xv
    · have hlt_y : yu < yv := by nlinarith
      nlinarith
    · by_cases hxu0 : xu ≤ 0
      · have hlt_y : yv < yu := by nlinarith
        nlinarith
      · have : ¬(yu = 0 ∧ yv = 0) := fun ⟨h1, h2⟩ ↦ hnot
          ⟨(div_eq_zero_iff.mp h1).resolve_right hnu.ne',
            (div_eq_zero_iff.mp h2).resolve_right hnv.ne'⟩
        rcases eq_or_lt_of_le hyu_nn with hy0 | hyp
        · have hyvp : 0 < yv := lt_of_le_of_ne hyv_nn (fun h ↦ this ⟨hy0.symm, h.symm⟩)
          nlinarith
        · nlinarith
  have hmul : xu * yv - yu * xv =
      (((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * orient2D q u v) / (‖u - q‖ * ‖v - q‖) := by
    dsimp only [xu, yu, xv, yv]; rw [norm_sq_mul_orient2D_eq]; field_simp [hnu.ne', hnv.ne']
  rw [hmul] at hcross
  have hnum : 0 < ((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * orient2D q u v := by
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonpos_of_nonneg hle (mul_pos hnu hnv).le]
  nlinarith

/-- Two points collinear with `q` whose segment misses `q` have equal `polarParam`. -/
theorem polarParam_eq_of_orient2D_zero_of_notMem_segment
    {q b x y : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b) (hx : x ≠ q) (hy : y ≠ q)
    (hxy1 : 0 ≤ orient2D q b x) (hxy2 : 0 ≤ orient2D q b y)
    (h0 : orient2D q x y = 0) (hq_not : q ∉ segment ℝ x y) :
    polarParam q b x = polarParam q b y := by
  have hopp : ∀ (a c : EuclideanSpace ℝ (Fin 2)), a ≠ q → c ≠ q →
      orient2D q b a = 0 → orient2D q b c = 0 →
      polarParam q b a < polarParam q b c → q ∈ segment ℝ a c := by
    intro a c ha hc ha0 hc0 hlt
    have hD := norm_sub_sq_pos_of_ne hqb.symm
    have hpa : polarParam q b a ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
      unfold polarParam; have hsq := lineProj_sq_add_orient2D_sq q b a
      rw [ha0, zero_pow two_ne_zero, add_zero, ← norm_sub_sq_eq a q] at hsq
      rw [div_pow, neg_sq, hsq, mul_div_cancel_right₀ _ (pow_pos (norm_sub_pos_of_ne ha) 2).ne']
    have hpc : polarParam q b c ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
      unfold polarParam; have hsq := lineProj_sq_add_orient2D_sq q b c
      rw [hc0, zero_pow two_ne_zero, add_zero, ← norm_sub_sq_eq c q] at hsq
      rw [div_pow, neg_sq, hsq, mul_div_cancel_right₀ _ (pow_pos (norm_sub_pos_of_ne hc) 2).ne']
    have hlp_a : 0 < lineProj q b a := by
      unfold polarParam at hlt hpa hpc
      have hneg : -lineProj q b a / ‖a - q‖ < 0 := by nlinarith
      have hmul := mul_neg_of_neg_of_pos hneg (norm_sub_pos_of_ne ha)
      rw [div_mul_cancel₀ _ (norm_sub_pos_of_ne ha).ne'] at hmul; linarith
    have hlp_c : lineProj q b c < 0 := by
      unfold polarParam at hlt hpa hpc
      have hpos : 0 < -lineProj q b c / ‖c - q‖ := by nlinarith
      have hmul := mul_pos hpos (norm_sub_pos_of_ne hc)
      rw [div_mul_cancel₀ _ (norm_sub_pos_of_ne hc).ne'] at hmul; linarith
    let t := lineProj q b a / (lineProj q b a - lineProj q b c)
    refine ⟨1 - t, t, by dsimp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
      div_nonneg (by linarith) (by linarith), by ring, ?_⟩
    apply eq_of_orient2D_zero_of_lineProj_eq hqb
    · rw [orient2D_combo q b a c (by ring), ha0, hc0]; ring
    · exact orient2D_self_outer q b
    · rw [lineProj_combo q b a c (by ring), show lineProj q b q = 0 by rw [lineProj_eq]; ring]
      dsimp only [t]; field_simp [(by linarith : lineProj q b a - lineProj q b c ≠ 0)]; ring
  rcases lt_trichotomy (polarParam q b x) (polarParam q b y) with hlt | heq | hgt
  · exfalso
    have hnb : ¬(orient2D q b x = 0 ∧ orient2D q b y = 0) :=
      fun ⟨h1, h2⟩ ↦ hq_not (hopp x y hx hy h1 h2 hlt)
    linarith [orient2D_pos_of_polarParam_lt hqb hx hy hxy1 hxy2 hlt hnb]
  · exact heq
  · exfalso
    have hnb : ¬(orient2D q b y = 0 ∧ orient2D q b x = 0) :=
      fun ⟨h1, h2⟩ ↦ hq_not (segment_symm ℝ x y ▸ hopp y x hy hx h1 h2 hgt)
    have := orient2D_pos_of_polarParam_lt hqb hy hx hxy2 hxy1 hgt hnb
    rw [orient2D_swap_bc] at this; linarith

/-- Equal `polarParam` in the upper half-plane means the two points lie on the same open ray. -/
theorem exists_pos_smul_of_polarParam_eq {q b u v : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hu : u ≠ q) (hv : v ≠ q) (huy : 0 ≤ orient2D q b u) (hvy : 0 ≤ orient2D q b v)
    (heq : polarParam q b u = polarParam q b v) :
    v = q + (‖v - q‖ / ‖u - q‖) • (u - q) := by
  have hD : 0 < (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := norm_sub_sq_pos_of_ne hqb.symm
  have hnu : 0 < ‖u - q‖ := norm_sub_pos_of_ne hu
  have hnv : 0 < ‖v - q‖ := norm_sub_pos_of_ne hv
  have hlp : lineProj q b u / ‖u - q‖ = lineProj q b v / ‖v - q‖ := by
    unfold polarParam at heq; rw [neg_div, neg_div] at heq; linarith
  have hor_eq : orient2D q b u / ‖u - q‖ = orient2D q b v / ‖v - q‖ := by
    have h1 : (lineProj q b u / ‖u - q‖) ^ 2 + (orient2D q b u / ‖u - q‖) ^ 2 =
        (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
      rw [div_pow, div_pow, ← add_div, lineProj_sq_add_orient2D_sq, ← norm_sub_sq_eq u q,
        mul_div_cancel_right₀ _ (pow_pos hnu 2).ne']
    have h2 : (lineProj q b v / ‖v - q‖) ^ 2 + (orient2D q b v / ‖v - q‖) ^ 2 =
        (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
      rw [div_pow, div_pow, ← add_div, lineProj_sq_add_orient2D_sq, ← norm_sub_sq_eq v q,
        mul_div_cancel_right₀ _ (pow_pos hnv 2).ne']
    have hsq : (orient2D q b u / ‖u - q‖) ^ 2 = (orient2D q b v / ‖v - q‖) ^ 2 := by
      rw [hlp] at h1; linarith
    nlinarith [div_nonneg huy hnu.le, div_nonneg hvy hnv.le]
  let c := ‖v - q‖ / ‖u - q‖
  have hlp' : lineProj q b v = lineProj q b (q + c • (u - q)) := by
    have h1 : lineProj q b (q + c • (u - q)) = c * lineProj q b u := by
      simp only [lineProj_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [h1]; dsimp only [c]; rw [div_eq_div_iff hnu.ne' hnv.ne'] at hlp
    field_simp [hnu.ne']; linarith
  have hor' : orient2D q b v = orient2D q b (q + c • (u - q)) := by
    have h1 : orient2D q b (q + c • (u - q)) = c * orient2D q b u := by
      simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [h1]; dsimp only [c]; rw [div_eq_div_iff hnu.ne' hnv.ne'] at hor_eq
    field_simp [hnu.ne']; linarith
  let d := v - (q + c • (u - q))
  have hd_lp : (b 0 - q 0) * d 0 + (b 1 - q 1) * d 1 = 0 := by
    simp only [d, PiLp.sub_apply]; rw [lineProj_eq, lineProj_eq] at hlp'; linarith
  have hd_or : (b 0 - q 0) * d 1 - (b 1 - q 1) * d 0 = 0 := by
    simp only [d, PiLp.sub_apply]; rw [orient2D_eq, orient2D_eq] at hor'; linarith
  have hd0 : d 0 = 0 := by
    have : ((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * d 0 =
        (b 0 - q 0) * ((b 0 - q 0) * d 0 + (b 1 - q 1) * d 1) -
        (b 1 - q 1) * ((b 0 - q 0) * d 1 - (b 1 - q 1) * d 0) := by ring
    rw [hd_lp, hd_or] at this; nlinarith
  have hd1 : d 1 = 0 := by
    have : ((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * d 1 =
        (b 1 - q 1) * ((b 0 - q 0) * d 0 + (b 1 - q 1) * d 1) +
        (b 0 - q 0) * ((b 0 - q 0) * d 1 - (b 1 - q 1) * d 0) := by ring
    rw [hd_lp, hd_or] at this; nlinarith
  exact sub_eq_zero.mp (eq_of_coord_eq hd0 hd1)

/-- `polarParam` is invariant under positive scaling along a ray from `q`. -/
theorem polarParam_of_ray_smul {q b w : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 < c) :
    polarParam q b (q + c • (w - q)) = polarParam q b w := by
  unfold polarParam
  have h1 : lineProj q b (q + c • (w - q)) = c * lineProj q b w := by
    simp only [lineProj_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have h2 : ‖q + c • (w - q) - q‖ = c * ‖w - q‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
  rw [h1, h2, ← mul_neg, mul_div_mul_left _ _ hc.ne']

private theorem rayHit_eq_combo {q u v w : EuclideanSpace ℝ (Fin 2)}
    (hD : orient2D q u w + orient2D q w v ≠ 0) :
    rayHit q u v w = (orient2D q w v / (orient2D q u w + orient2D q w v)) • u +
      (orient2D q u w / (orient2D q u w + orient2D q w v)) • v := by
  unfold rayHit rayScale
  apply eq_of_coord_eq <;>
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; rw [orient2D_eq, orient2D_eq, orient2D_eq]; ring

/-- Equal `polarParam` implies equal `rayDist` and `rayHit`. -/
theorem rayDist_of_polarParam_eq {q b u v w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hw1 : w₁ ≠ q) (hw2 : w₂ ≠ q) (hy1 : 0 ≤ orient2D q b w₁) (hy2 : 0 ≤ orient2D q b w₂)
    (heq : polarParam q b w₁ = polarParam q b w₂) :
    rayDist q u v w₁ = rayDist q u v w₂ ∧ rayHit q u v w₁ = rayHit q u v w₂ := by
  have hsmul := exists_pos_smul_of_polarParam_eq hqb hw1 hw2 hy1 hy2 heq
  let c := ‖w₂ - q‖ / ‖w₁ - q‖
  have hc : 0 < c := div_pos (norm_sub_pos_of_ne hw2) (norm_sub_pos_of_ne hw1)
  have hor1 : orient2D q u w₂ = c * orient2D q u w₁ := by
    rw [hsmul]; simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hor2 : orient2D q w₂ v = c * orient2D q w₁ v := by
    rw [hsmul]; simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hscale : rayScale q u v w₂ = rayScale q u v w₁ / c := by
    unfold rayScale; rw [hor1, hor2, ← mul_add]; field_simp [hc.ne']
  constructor
  · unfold rayDist; rw [hscale]; dsimp only [c]
    field_simp [(norm_sub_pos_of_ne hw1).ne', (norm_sub_pos_of_ne hw2).ne']
  · unfold rayHit; rw [hscale, hsmul, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']

/-- Between any two distinct polar angles in the upper half-plane lies a strictly intermediate
ray. -/
theorem exists_between_polarParam {q b z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hz1 : z₁ ≠ q) (hz2 : z₂ ≠ q) (hy1 : 0 ≤ orient2D q b z₁) (hy2 : 0 ≤ orient2D q b z₂)
    (hlt : polarParam q b z₁ < polarParam q b z₂) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ q ∧ 0 ≤ orient2D q b w ∧
      polarParam q b z₁ < polarParam q b w ∧ polarParam q b w < polarParam q b z₂ := by
  by_cases hboth : orient2D q b z₁ = 0 ∧ orient2D q b z₂ = 0
  · let nvec : EuclideanSpace ℝ (Fin 2) := !₂[-(b 1 - q 1), b 0 - q 0]
    let w := q + nvec
    have hD : 0 < (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := norm_sub_sq_pos_of_ne hqb.symm
    have hw_or : orient2D q b w = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := by
      simp only [w, nvec, orient2D_eq, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hw_lp : lineProj q b w = 0 := by
      simp only [w, nvec, lineProj_eq, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hw_ne : w ≠ q := fun h ↦ by rw [h, orient2D_self_outer] at hw_or; linarith
    have hw_p : polarParam q b w = 0 := by unfold polarParam; rw [hw_lp]; simp
    have hsq : ∀ (z : EuclideanSpace ℝ (Fin 2)), z ≠ q → orient2D q b z = 0 →
        polarParam q b z ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := fun z hz hz0 ↦ by
      unfold polarParam; have h := lineProj_sq_add_orient2D_sq q b z
      rw [hz0, zero_pow two_ne_zero, add_zero, ← norm_sub_sq_eq z q] at h
      rw [div_pow, neg_sq, h, mul_div_cancel_right₀ _ (pow_pos (norm_sub_pos_of_ne hz) 2).ne']
    have hp1 := hsq z₁ hz1 hboth.1
    have hp2 := hsq z₂ hz2 hboth.2
    exact ⟨w, hw_ne, by linarith, by rw [hw_p]; nlinarith, by rw [hw_p]; nlinarith⟩
  · have hor12 : 0 < orient2D q z₁ z₂ :=
      orient2D_pos_of_polarParam_lt hqb hz1 hz2 hy1 hy2 hlt hboth
    let w := q + (z₁ - q) + (z₂ - q)
    have hor1w : orient2D q z₁ w = orient2D q z₁ z₂ := by
      simp only [w, orient2D_eq, PiLp.add_apply, PiLp.sub_apply]; ring
    have horw2 : orient2D q w z₂ = orient2D q z₁ z₂ := by
      simp only [w, orient2D_eq, PiLp.add_apply, PiLp.sub_apply]; ring
    have hw_ne : w ≠ q := fun h ↦ by rw [h, orient2D_self_outer] at hor1w; linarith
    have hw_y : 0 ≤ orient2D q b w := by
      have : orient2D q b w = orient2D q b z₁ + orient2D q b z₂ := by
        simp only [w, orient2D_eq, PiLp.add_apply, PiLp.sub_apply]; ring
      linarith
    exact ⟨w, hw_ne, hw_y,
      polarParam_lt_of_orient2D_pos hqb hz1 hw_ne hy1 hw_y (by linarith),
      polarParam_lt_of_orient2D_pos hqb hw_ne hz2 hw_y hy2 (by linarith)⟩

/-- Orientation bounds for a ray `w` whose polar angle lies between `u` and `v`. -/
theorem orient2D_bounds_of_polarParam_between {q b u v w : EuclideanSpace ℝ (Fin 2)}
    (hqb : q ≠ b) (hu : u ≠ q) (hv : v ≠ q) (hw : w ≠ q)
    (huy : 0 ≤ orient2D q b u) (hvy : 0 ≤ orient2D q b v) (hwy : 0 ≤ orient2D q b w)
    (hor_uv : 0 < orient2D q u v)
    (hle1 : polarParam q b u ≤ polarParam q b w) (hle2 : polarParam q b w ≤ polarParam q b v) :
    0 ≤ orient2D q u w ∧ 0 ≤ orient2D q w v ∧ 0 < orient2D q u w + orient2D q w v ∧
    (polarParam q b u < polarParam q b w → 0 < orient2D q u w) ∧
    (polarParam q b w < polarParam q b v → 0 < orient2D q w v) := by
  have h1 := orient2D_nonneg_of_polarParam_le hqb hu hw huy hwy hle1
  have h2 := orient2D_nonneg_of_polarParam_le hqb hw hv hwy hvy hle2
  have hD := norm_sub_sq_pos_of_ne hqb.symm
  have hnot_uv : ¬(orient2D q b u = 0 ∧ orient2D q b v = 0) := fun ⟨h1, h2⟩ ↦ by
    have := norm_sq_mul_orient2D_eq q b u v; rw [h1, h2] at this; nlinarith
  have hp_sq_le : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ q →
      polarParam q b z ^ 2 ≤ (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := fun z hz ↦ by
    unfold polarParam; have hsq := lineProj_sq_add_orient2D_sq q b z
    rw [← norm_sub_sq_eq z q] at hsq
    rw [div_pow, neg_sq, div_le_iff₀ (pow_pos (norm_sub_pos_of_ne hz) 2)]
    nlinarith [sq_nonneg (orient2D q b z)]
  have hp_sq_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ q → orient2D q b z = 0 →
      polarParam q b z ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := fun z hz hz0 ↦ by
    unfold polarParam; have hsq := lineProj_sq_add_orient2D_sq q b z
    rw [hz0, zero_pow two_ne_zero, add_zero, ← norm_sub_sq_eq z q] at hsq
    rw [div_pow, neg_sq, hsq, mul_div_cancel_right₀ _ (pow_pos (norm_sub_pos_of_ne hz) 2).ne']
  have hor0_of_sq : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ q →
      polarParam q b z ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 → orient2D q b z = 0 := by
    intro z hz hsqz
    have hsq := lineProj_sq_add_orient2D_sq q b z; rw [← norm_sub_sq_eq z q] at hsq
    unfold polarParam at hsqz; rw [div_pow, neg_sq,
      div_eq_iff (pow_pos (norm_sub_pos_of_ne hz) 2).ne'] at hsqz
    nlinarith
  have hstrict1 : polarParam q b u < polarParam q b w → 0 < orient2D q u w := by
    intro hlt
    refine orient2D_pos_of_polarParam_lt hqb hu hw huy hwy hlt fun ⟨hu0, hw0⟩ ↦ ?_
    have hpu := hp_sq_eq u hu hu0; have hpw := hp_sq_eq w hw hw0; have hpv := hp_sq_le v hv
    have hpw_pos : 0 < polarParam q b w := by nlinarith only [hD, hlt, hpu, hpw]
    have hpv_eq : polarParam q b w = polarParam q b v := by
      nlinarith only [hle2, hpw_pos, hpw, hpv]
    exact hnot_uv ⟨hu0, hor0_of_sq v hv (hpv_eq ▸ hpw)⟩
  have hstrict2 : polarParam q b w < polarParam q b v → 0 < orient2D q w v := by
    intro hlt
    refine orient2D_pos_of_polarParam_lt hqb hw hv hwy hvy hlt fun ⟨hw0, hv0⟩ ↦ ?_
    have hpw := hp_sq_eq w hw hw0; have hpv := hp_sq_eq v hv hv0; have hpu := hp_sq_le u hu
    have hpw_neg : polarParam q b w < 0 := by nlinarith only [hD, hlt, hpw, hpv]
    have hpu_eq : polarParam q b u = polarParam q b w := by
      nlinarith only [hle1, hpw_neg, hpw, hpu]
    exact hnot_uv ⟨hor0_of_sq u hu (hpu_eq.symm ▸ hpw), hv0⟩
  have hlt_uv := polarParam_lt_of_orient2D_pos hqb hu hv huy hvy hor_uv
  have hsum_pos : 0 < orient2D q u w + orient2D q w v := by
    rcases eq_or_lt_of_le hle1 with heq | hlt
    · linarith [hstrict2 (by linarith)]
    · linarith [hstrict1 hlt]
  exact ⟨h1, h2, hsum_pos, hstrict1, hstrict2⟩

/-- Every point on a non-radial segment `[u, v]` has polar angle between `u` and `v`. -/
theorem polarParam_mem_Icc_of_mem_segment_nonradial {q b u v z : EuclideanSpace ℝ (Fin 2)}
    (hqb : q ≠ b) (hu : u ≠ q) (hv : v ≠ q) (hz : z ≠ q)
    (huy : 0 ≤ orient2D q b u) (hvy : 0 ≤ orient2D q b v) (hzy : 0 ≤ orient2D q b z)
    (hor_uv : 0 < orient2D q u v) (hz_seg : z ∈ segment ℝ u v) :
    polarParam q b u ≤ polarParam q b z ∧ polarParam q b z ≤ polarParam q b v := by
  rcases hz_seg with ⟨t₁, t₂, ht₁, ht₂, hts, htc⟩
  have hor1 : 0 ≤ orient2D q u z := by
    rw [← htc, orient2D_combo q u u v hts, orient2D_self_right, mul_zero, zero_add]
    exact mul_nonneg ht₂ hor_uv.le
  have hor2 : 0 ≤ orient2D q z v := by
    have h2 : orient2D q z v = t₁ * orient2D q u v := by
      rw [← htc, orient2D_swap_bc, orient2D_combo q v u v hts, orient2D_self_right, mul_zero,
        add_zero, orient2D_swap_bc q v u]; ring
    rw [h2]; exact mul_nonneg ht₁ hor_uv.le
  have hD := norm_sub_sq_pos_of_ne hqb.symm
  constructor
  · by_contra hlt; push Not at hlt
    have hgt := orient2D_pos_of_polarParam_lt hqb hz hu hzy huy hlt fun ⟨h1, h2⟩ ↦ by
      have h1' : orient2D q b z = t₁ * orient2D q b u + t₂ * orient2D q b v := by
        rw [← htc]; exact orient2D_combo q b u v hts
      rcases eq_or_lt_of_le ht₂ with rfl | ht2p
      · rw [show t₁ = 1 by linarith, one_smul, zero_smul, add_zero] at htc
        rw [← htc] at hlt; exact lt_irrefl _ hlt
      · have hv0 : orient2D q b v = 0 := by nlinarith
        have := norm_sq_mul_orient2D_eq q b u v; rw [h2, hv0] at this; nlinarith
    rw [orient2D_swap_bc] at hgt; linarith
  · by_contra hlt; push Not at hlt
    have hgt := orient2D_pos_of_polarParam_lt hqb hv hz hvy hzy hlt fun ⟨h1, h2⟩ ↦ by
      have h1' : orient2D q b z = t₁ * orient2D q b u + t₂ * orient2D q b v := by
        rw [← htc]; exact orient2D_combo q b u v hts
      rcases eq_or_lt_of_le ht₁ with rfl | ht1p
      · rw [show t₂ = 1 by linarith, zero_smul, one_smul, zero_add] at htc
        rw [← htc] at hlt; exact lt_irrefl _ hlt
      · have hu0 : orient2D q b u = 0 := by nlinarith
        have := norm_sq_mul_orient2D_eq q b u v; rw [h1, hu0] at this; nlinarith
    rw [orient2D_swap_bc] at hgt; linarith

/-- On the open angular overlap of two non-crossing non-radial edges, `rayDist` inequality is
strict. -/
theorem rayDist_lt_of_le_in_open_overlap {q b u₁ v₁ u₂ v₂ w : EuclideanSpace ℝ (Fin 2)}
    (hqb : q ≠ b) (hu1 : u₁ ≠ q) (hv1 : v₁ ≠ q) (hu2 : u₂ ≠ q) (hv2 : v₂ ≠ q) (hw : w ≠ q)
    (huy1 : 0 ≤ orient2D q b u₁) (hvy1 : 0 ≤ orient2D q b v₁)
    (huy2 : 0 ≤ orient2D q b u₂) (hvy2 : 0 ≤ orient2D q b v₂) (hwy : 0 ≤ orient2D q b w)
    (hor1 : 0 < orient2D q u₁ v₁) (hor2 : 0 < orient2D q u₂ v₂)
    (hnc : SegmentsNoncrossing u₁ v₁ u₂ v₂)
    (hw1 : polarParam q b u₁ < polarParam q b w ∧ polarParam q b w < polarParam q b v₁)
    (hw2 : polarParam q b u₂ < polarParam q b w ∧ polarParam q b w < polarParam q b v₂)
    (hle : rayDist q u₁ v₁ w ≤ rayDist q u₂ v₂ w) :
    rayDist q u₁ v₁ w < rayDist q u₂ v₂ w := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hb1 := orient2D_bounds_of_polarParam_between hqb hu1 hv1 hw huy1 hvy1 hwy hor1
    hw1.1.le hw1.2.le
  have hb2 := orient2D_bounds_of_polarParam_between hqb hu2 hv2 hw huy2 hvy2 hwy hor2
    hw2.1.le hw2.2.le
  have hsc : rayScale q u₁ v₁ w = rayScale q u₂ v₂ w :=
    mul_right_cancel₀ (norm_sub_pos_of_ne hw).ne' heq
  have hhit : rayHit q u₁ v₁ w = rayHit q u₂ v₂ w := by unfold rayHit; rw [hsc]
  have hop1 : rayHit q u₁ v₁ w ∈ openSegment ℝ u₁ v₁ := by
    rw [rayHit_eq_combo hb1.2.2.1.ne']
    exact ⟨_, _, div_pos (hb1.2.2.2.2 hw1.2) hb1.2.2.1, div_pos (hb1.2.2.2.1 hw1.1) hb1.2.2.1,
      by field_simp [hb1.2.2.1.ne']; ring, rfl⟩
  have hmem := (segmentsNoncrossing_iff.mp hnc) ⟨openSegment_subset_segment ℝ _ _ hop1, by
    rw [hhit, rayHit_eq_combo hb2.2.2.1.ne']
    exact ⟨_, _, div_nonneg hb2.2.1 hb2.2.2.1.le, div_nonneg hb2.1 hb2.2.2.1.le,
      by field_simp [hb2.2.2.1.ne']; ring, rfl⟩⟩
  have hne : u₁ ≠ v₁ := fun h ↦ by rw [h, orient2D_self_right] at hor1; exact lt_irrefl 0 hor1
  rcases hmem.1 with h | h
  · rw [h] at hop1; exact left_notMem_openSegment_of_ne hne hop1
  · rw [h] at hop1; exact right_notMem_openSegment_of_ne hne hop1

/-- Two non-crossing non-radial edges cannot reverse `rayDist` order across an angular overlap. -/
theorem rayDist_le_of_noncrossing_overlap {q b u₁ v₁ u₂ v₂ w₁ w₂ :
    EuclideanSpace ℝ (Fin 2)} (hqb : q ≠ b)
    (hu1 : u₁ ≠ q) (hv1 : v₁ ≠ q) (hu2 : u₂ ≠ q) (hv2 : v₂ ≠ q) (hw1 : w₁ ≠ q) (hw2 : w₂ ≠ q)
    (huy1 : 0 ≤ orient2D q b u₁) (hvy1 : 0 ≤ orient2D q b v₁)
    (huy2 : 0 ≤ orient2D q b u₂) (hvy2 : 0 ≤ orient2D q b v₂)
    (hwy1 : 0 ≤ orient2D q b w₁) (hwy2 : 0 ≤ orient2D q b w₂)
    (hor1 : 0 < orient2D q u₁ v₁) (hor2 : 0 < orient2D q u₂ v₂)
    (hnc : SegmentsNoncrossing u₁ v₁ u₂ v₂)
    (hw1_in1 : polarParam q b u₁ ≤ polarParam q b w₁ ∧ polarParam q b w₁ ≤ polarParam q b v₁)
    (hw1_in2 : polarParam q b u₂ ≤ polarParam q b w₁ ∧ polarParam q b w₁ ≤ polarParam q b v₂)
    (hw2_in1 : polarParam q b u₁ ≤ polarParam q b w₂ ∧ polarParam q b w₂ ≤ polarParam q b v₁)
    (hw2_in2 : polarParam q b u₂ ≤ polarParam q b w₂ ∧ polarParam q b w₂ ≤ polarParam q b v₂)
    (hopen : (polarParam q b u₁ < polarParam q b w₁ ∧ polarParam q b w₁ < polarParam q b v₁ ∧
              polarParam q b u₂ < polarParam q b w₁ ∧ polarParam q b w₁ < polarParam q b v₂) ∨
             (polarParam q b u₁ < polarParam q b w₂ ∧ polarParam q b w₂ < polarParam q b v₁ ∧
              polarParam q b u₂ < polarParam q b w₂ ∧ polarParam q b w₂ < polarParam q b v₂))
    (hlt1 : rayDist q u₁ v₁ w₁ < rayDist q u₂ v₂ w₁) :
    rayDist q u₁ v₁ w₂ ≤ rayDist q u₂ v₂ w₂ := by
  by_contra hlt2; push Not at hlt2
  have hb11 := orient2D_bounds_of_polarParam_between hqb hu1 hv1 hw1 huy1 hvy1 hwy1 hor1
    hw1_in1.1 hw1_in1.2
  have hb12 := orient2D_bounds_of_polarParam_between hqb hu2 hv2 hw1 huy2 hvy2 hwy1 hor2
    hw1_in2.1 hw1_in2.2
  have hb21 := orient2D_bounds_of_polarParam_between hqb hu1 hv1 hw2 huy1 hvy1 hwy2 hor1
    hw2_in1.1 hw2_in1.2
  have hb22 := orient2D_bounds_of_polarParam_between hqb hu2 hv2 hw2 huy2 hvy2 hwy2 hor2
    hw2_in2.1 hw2_in2.2
  have hnw1 := norm_sub_pos_of_ne hw1
  have hnw2 := norm_sub_pos_of_ne hw2
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ invRayScale q u₁ v₁ w - invRayScale q u₂ v₂ w
  have hΦ1 : 0 < Φ w₁ := by
    unfold rayDist rayScale at hlt1
    have hs1 : orient2D q u₁ v₁ / (orient2D q u₁ w₁ + orient2D q w₁ v₁) <
        orient2D q u₂ v₂ / (orient2D q u₂ w₁ + orient2D q w₁ v₂) := by nlinarith
    dsimp only [Φ]; unfold invRayScale
    rw [div_lt_div_iff₀ hb11.2.2.1 hb12.2.2.1] at hs1
    rw [sub_pos, div_lt_div_iff₀ hor2 hor1]; linarith
  have hΦ2 : Φ w₂ < 0 := by
    unfold rayDist rayScale at hlt2
    have hs2 : orient2D q u₂ v₂ / (orient2D q u₂ w₂ + orient2D q w₂ v₂) <
        orient2D q u₁ v₁ / (orient2D q u₁ w₂ + orient2D q w₂ v₁) := by nlinarith
    dsimp only [Φ]; unfold invRayScale
    rw [div_lt_div_iff₀ hb22.2.2.1 hb21.2.2.1] at hs2
    rw [sub_neg, div_lt_div_iff₀ hor1 hor2]; linarith
  let a := -Φ w₂; let c := Φ w₁
  have ha : 0 < a := by linarith
  have hc : 0 < c := hΦ1
  let wstar := q + a • (w₁ - q) + c • (w₂ - q)
  have hor_lin : ∀ (x y : EuclideanSpace ℝ (Fin 2)),
      orient2D q x wstar = a * orient2D q x w₁ + c * orient2D q x w₂ ∧
      orient2D q wstar y = a * orient2D q w₁ y + c * orient2D q w₂ y := fun x y ↦ by
    constructor <;> (simp only [wstar, orient2D_eq, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring)
  have h1u : 0 < orient2D q u₁ wstar := by
    rw [(hor_lin u₁ v₁).1]; rcases hopen with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
    · nlinarith only [ha, hc, hb11.2.2.2.1 h, hb21.1]
    · nlinarith only [ha, hc, hb21.2.2.2.1 h, hb11.1]
  have h1v : 0 < orient2D q wstar v₁ := by
    rw [(hor_lin u₁ v₁).2]; rcases hopen with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩
    · nlinarith only [ha, hc, hb11.2.2.2.2 h, hb21.2.1]
    · nlinarith only [ha, hc, hb21.2.2.2.2 h, hb11.2.1]
  have h2u : 0 < orient2D q u₂ wstar := by
    rw [(hor_lin u₂ v₂).1]; rcases hopen with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
    · nlinarith only [ha, hc, hb12.2.2.2.1 h, hb22.1]
    · nlinarith only [ha, hc, hb22.2.2.2.1 h, hb12.1]
  have h2v : 0 < orient2D q wstar v₂ := by
    rw [(hor_lin u₂ v₂).2]; rcases hopen with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · nlinarith only [ha, hc, hb12.2.2.2.2 h, hb22.2.1]
    · nlinarith only [ha, hc, hb22.2.2.2.2 h, hb12.2.1]
  have hΦ_star : Φ wstar = 0 := by
    dsimp only [Φ]; unfold invRayScale
    rw [(hor_lin u₁ v₁).1, (hor_lin u₁ v₁).2, (hor_lin u₂ v₂).1, (hor_lin u₂ v₂).2]
    have hcalc : (a * orient2D q u₁ w₁ + c * orient2D q u₁ w₂ +
        (a * orient2D q w₁ v₁ + c * orient2D q w₂ v₁)) / orient2D q u₁ v₁ -
        (a * orient2D q u₂ w₁ + c * orient2D q u₂ w₂ +
        (a * orient2D q w₁ v₂ + c * orient2D q w₂ v₂)) / orient2D q u₂ v₂ =
        a * Φ w₁ + c * Φ w₂ := by
      dsimp only [Φ]; unfold invRayScale; field_simp [hor1.ne', hor2.ne']; ring
    rw [hcalc]; dsimp only [a, c]; ring
  have hscale_eq : rayScale q u₁ v₁ wstar = rayScale q u₂ v₂ wstar := by
    dsimp only [Φ] at hΦ_star; unfold invRayScale at hΦ_star; unfold rayScale
    have hinv : (orient2D q u₁ wstar + orient2D q wstar v₁) / orient2D q u₁ v₁ =
        (orient2D q u₂ wstar + orient2D q wstar v₂) / orient2D q u₂ v₂ := sub_eq_zero.mp hΦ_star
    rw [div_eq_div_iff (by linarith) (by linarith)]
    rw [div_eq_div_iff hor1.ne' hor2.ne'] at hinv; linarith
  have hhit_eq : rayHit q u₁ v₁ wstar = rayHit q u₂ v₂ wstar := by unfold rayHit; rw [hscale_eq]
  have hz_op1 : rayHit q u₁ v₁ wstar ∈ openSegment ℝ u₁ v₁ := by
    rw [rayHit_eq_combo (by linarith)]
    exact ⟨_, _, div_pos h1v (by linarith), div_pos h1u (by linarith),
      by field_simp [(by linarith : orient2D q u₁ wstar + orient2D q wstar v₁ ≠ 0)]; ring, rfl⟩
  have hz_op2 : rayHit q u₂ v₂ wstar ∈ openSegment ℝ u₂ v₂ := by
    rw [rayHit_eq_combo (by linarith)]
    exact ⟨_, _, div_pos h2v (by linarith), div_pos h2u (by linarith),
      by field_simp [(by linarith : orient2D q u₂ wstar + orient2D q wstar v₂ ≠ 0)]; ring, rfl⟩
  have hmem := (segmentsNoncrossing_iff.mp hnc)
    ⟨openSegment_subset_segment ℝ u₁ v₁ hz_op1, hhit_eq ▸ openSegment_subset_segment ℝ u₂ v₂ hz_op2⟩
  have hu1v1 : u₁ ≠ v₁ := fun h ↦ by rw [h, orient2D_self_right] at hor1; exact lt_irrefl 0 hor1
  rcases hmem.1 with h | h
  · rw [h] at hz_op1; exact left_notMem_openSegment_of_ne hu1v1 hz_op1
  · rw [h] at hz_op1; exact right_notMem_openSegment_of_ne hu1v1 hz_op1

/-- A closest vertex of a simple polygon on a ray from `q₀` cannot have both neighbors on that
same ray. -/
theorem false_of_both_neighbors_same_ray {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {Q : List (EuclideanSpace ℝ (Fin 2))} {q₀ b₀ : EuclideanSpace ℝ (Fin 2)}
    (hqb : q₀ ≠ b₀) (hQ : IsSimplePolygonSeq S Q)
    (hQ_ne : ∀ i : Fin Q.length, polyOfList Q i ≠ q₀)
    (hQ_y : ∀ i : Fin Q.length, 0 ≤ orient2D q₀ b₀ (polyOfList Q i))
    {kmin : Fin Q.length}
    (hp_prev : polarParam q₀ b₀ (polyOfList Q
      ⟨(kmin.1 + Q.length - 1) % Q.length,
        Nat.mod_lt _ (by have := (isSimplePolygonSeq_iff.mp hQ).1; omega)⟩) =
      polarParam q₀ b₀ (polyOfList Q kmin))
    (hp_next : polarParam q₀ b₀ (polyOfList Q (finRotate Q.length kmin)) =
      polarParam q₀ b₀ (polyOfList Q kmin))
    (hle_prev : ‖polyOfList Q kmin - q₀‖ ≤ ‖polyOfList Q
      ⟨(kmin.1 + Q.length - 1) % Q.length,
        Nat.mod_lt _ (by have := (isSimplePolygonSeq_iff.mp hQ).1; omega)⟩ - q₀‖)
    (hle_next : ‖polyOfList Q kmin - q₀‖ ≤
      ‖polyOfList Q (finRotate Q.length kmin) - q₀‖) : False := by
  rcases isSimplePolygonSeq_iff.mp hQ with ⟨hQ_len3, hQ_nd, hQ_mem, _, hQ_open⟩
  let prev : Fin Q.length := ⟨(kmin.1 + Q.length - 1) % Q.length, Nat.mod_lt _ (by omega)⟩
  let next : Fin Q.length := finRotate Q.length kmin
  have hprev_rot : finRotate Q.length prev = kmin := by
    apply Fin.ext; rw [finRotate_val_eq]; dsimp only [prev]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show kmin.1 + Q.length - 1 + 1 = kmin.1 + Q.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt kmin.isLt]
  have hpn_ne : prev ≠ next := by
    intro h; have hv := congrArg Fin.val h; dsimp only [prev, next] at hv
    rw [finRotate_val_eq] at hv; have hk := kmin.isLt
    by_cases h0 : kmin.1 = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega : 1 < Q.length)] at hv; omega
    · by_cases hl : kmin.1 + 1 = Q.length
      · rw [hl, Nat.mod_self, show kmin.1 + Q.length - 1 = (kmin.1 - 1) + Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show kmin.1 + Q.length - 1 = (kmin.1 - 1) + Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : kmin.1 - 1 < Q.length),
          Nat.mod_eq_of_lt (by omega : kmin.1 + 1 < Q.length)] at hv; omega
  have hray_p := exists_pos_smul_of_polarParam_eq hqb (hQ_ne kmin) (hQ_ne prev)
    (hQ_y kmin) (hQ_y prev) hp_prev.symm
  have hray_n := exists_pos_smul_of_polarParam_eq hqb (hQ_ne kmin) (hQ_ne next)
    (hQ_y kmin) (hQ_y next) hp_next.symm
  have hpos_k := norm_sub_pos_of_ne (hQ_ne kmin)
  have hr_lt_p : ‖polyOfList Q kmin - q₀‖ < ‖polyOfList Q prev - q₀‖ := by
    refine lt_of_le_of_ne hle_prev fun heq ↦ ?_
    have hsame : polyOfList Q prev = polyOfList Q kmin := by
      rw [hray_p, ← heq, div_self hpos_k.ne', one_smul, add_sub_cancel]
    rw [polyOfList_apply, polyOfList_apply] at hsame
    exact finRotate_ne_self (by omega) prev
      (hprev_rot.trans (Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hsame).symm))
  have hr_lt_n : ‖polyOfList Q kmin - q₀‖ < ‖polyOfList Q next - q₀‖ := by
    refine lt_of_le_of_ne hle_next fun heq ↦ ?_
    have hsame : polyOfList Q next = polyOfList Q kmin := by
      rw [hray_n, ← heq, div_self hpos_k.ne', one_smul, add_sub_cancel]
    rw [polyOfList_apply, polyOfList_apply] at hsame
    exact finRotate_ne_self (by omega) kmin (Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hsame))
  have hr_pn_ne : ‖polyOfList Q prev - q₀‖ ≠ ‖polyOfList Q next - q₀‖ := fun heq ↦ by
    have hsame : polyOfList Q prev = polyOfList Q next := by rw [hray_p, hray_n, heq]
    rw [polyOfList_apply, polyOfList_apply] at hsame
    exact hpn_ne (Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hsame))
  have hmid_open : ∀ (a c : EuclideanSpace ℝ (Fin 2)),
      a = q₀ + (‖a - q₀‖ / ‖polyOfList Q kmin - q₀‖) • (polyOfList Q kmin - q₀) →
      c = q₀ + (‖c - q₀‖ / ‖polyOfList Q kmin - q₀‖) • (polyOfList Q kmin - q₀) →
      ‖polyOfList Q kmin - q₀‖ < ‖a - q₀‖ → ‖a - q₀‖ < ‖c - q₀‖ →
      a ∈ openSegment ℝ (polyOfList Q kmin) c := by
    intro a c ha hc h1 h2
    let t := (‖a - q₀‖ - ‖polyOfList Q kmin - q₀‖) / (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖)
    refine ⟨1 - t, t, by dsimp only [t]; rw [sub_pos, div_lt_one (by linarith)]; linarith,
      div_pos (by linarith) (by linarith), by ring, ?_⟩
    have hcoeff : (1 - t) + t * (‖c - q₀‖ / ‖polyOfList Q kmin - q₀‖) =
        ‖a - q₀‖ / ‖polyOfList Q kmin - q₀‖ := by
      have hden : ‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖ ≠ 0 := by linarith
      have hm : ((1 - t) + t * (‖c - q₀‖ / ‖polyOfList Q kmin - q₀‖)) *
          (‖polyOfList Q kmin - q₀‖ * (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖)) =
          (‖a - q₀‖ / ‖polyOfList Q kmin - q₀‖) *
          (‖polyOfList Q kmin - q₀‖ * (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖)) := by
        dsimp only [t]
        have h1 : (‖a - q₀‖ - ‖polyOfList Q kmin - q₀‖) / (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖) *
            (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖) = ‖a - q₀‖ - ‖polyOfList Q kmin - q₀‖ :=
          div_mul_cancel₀ _ hden
        have h2 : ‖c - q₀‖ / ‖polyOfList Q kmin - q₀‖ * ‖polyOfList Q kmin - q₀‖ = ‖c - q₀‖ :=
          div_mul_cancel₀ _ hpos_k.ne'
        have h3 : ‖a - q₀‖ / ‖polyOfList Q kmin - q₀‖ * ‖polyOfList Q kmin - q₀‖ = ‖a - q₀‖ :=
          div_mul_cancel₀ _ hpos_k.ne'
        linear_combination
          -‖polyOfList Q kmin - q₀‖ * h1 +
            ((‖a - q₀‖ - ‖polyOfList Q kmin - q₀‖) / (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖) *
              (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖)) * h2 +
            ‖c - q₀‖ * h1 - (‖c - q₀‖ - ‖polyOfList Q kmin - q₀‖) * h3
      exact mul_right_cancel₀ (mul_ne_zero hpos_k.ne' hden) hm
    have hcomb_eq : (1 - t) • polyOfList Q kmin +
        t • (q₀ + (‖c - q₀‖ / ‖polyOfList Q kmin - q₀‖) • (polyOfList Q kmin - q₀)) =
        q₀ + ((1 - t) + t * (‖c - q₀‖ / ‖polyOfList Q kmin - q₀‖)) •
          (polyOfList Q kmin - q₀) := by
      simp only [smul_add, smul_sub, add_smul, sub_smul, one_smul, smul_smul]; abel
    rw [hc, hcomb_eq, hcoeff, ← ha]
  rcases lt_or_gt_of_ne hr_pn_ne with hlt | hgt
  · exact Set.disjoint_left.mp (hQ_open kmin)
      (hmid_open _ _ hray_p hray_n hr_lt_p hlt)
      (Finset.mem_coe.mpr (hQ_mem _ (by rw [polyOfList_apply]; exact List.getElem_mem _)))
  · have hopen_p := hQ_open prev; rw [hprev_rot, openSegment_symm] at hopen_p
    exact Set.disjoint_left.mp hopen_p
      (hmid_open _ _ hray_n hray_p hr_lt_n hgt)
      (Finset.mem_coe.mpr (hQ_mem _ (by rw [polyOfList_apply]; exact List.getElem_mem _)))

/-- Evaluating `rayDist` at the left endpoint `u` yields `‖u - q‖`. -/
theorem rayDist_self_left {q u v : EuclideanSpace ℝ (Fin 2)} (hor : 0 < orient2D q u v) :
    rayDist q u v u = ‖u - q‖ := by
  unfold rayDist rayScale
  rw [orient2D_self_right, zero_add, div_self hor.ne', one_mul]

/-- Evaluating `rayDist` at the right endpoint `v` yields `‖v - q‖`. -/
theorem rayDist_self_right {q u v : EuclideanSpace ℝ (Fin 2)} (hor : 0 < orient2D q u v) :
    rayDist q u v v = ‖v - q‖ := by
  unfold rayDist rayScale
  rw [orient2D_self_right, add_zero, div_self hor.ne', one_mul]

/-- If `z ∈ segment ℝ u v` and `0 < orient2D q u v`, then `rayDist q u v z = ‖z - q‖`. -/
theorem rayDist_eq_norm_of_mem_segment {q u v z : EuclideanSpace ℝ (Fin 2)}
    (hor : 0 < orient2D q u v) (hz : z ∈ segment ℝ u v) :
    rayDist q u v z = ‖z - q‖ := by
  rcases hz with ⟨t₁, t₂, _, _, hts, htc⟩
  unfold rayDist rayScale
  have h1 : orient2D q u z = t₂ * orient2D q u v := by
    rw [← htc, orient2D_combo q u u v hts, orient2D_self_right]; ring
  have h2 : orient2D q z v = t₁ * orient2D q u v := by
    rw [← htc, orient2D_swap_bc, orient2D_combo q v u v hts, orient2D_self_right, mul_zero,
      add_zero, orient2D_swap_bc q v u]; ring
  have hsum_or : orient2D q u z + orient2D q z v = orient2D q u v := by
    rw [h1, h2, ← add_mul, add_comm, hts, one_mul]
  rw [hsum_or, div_self hor.ne', one_mul]

/-- If `rayDist q u₁ v₁ u₁ = rayDist q u₂ v₂ u₁` with `polarParam q b u₁` strictly between
`polarParam q b u₂` and `polarParam q b v₂`, then `u₁ ∈ openSegment ℝ u₂ v₂`. -/
theorem mem_openSegment_of_rayDist_eq_self_left {q b u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hqb : q ≠ b) (hu1 : u₁ ≠ q) (hu2 : u₂ ≠ q) (hv2 : v₂ ≠ q)
    (hy1 : 0 ≤ orient2D q b u₁) (hy2 : 0 ≤ orient2D q b u₂) (hyv2 : 0 ≤ orient2D q b v₂)
    (hor1 : 0 < orient2D q u₁ v₁) (hor2 : 0 < orient2D q u₂ v₂)
    (hlt1 : polarParam q b u₂ < polarParam q b u₁) (hlt2 : polarParam q b u₁ < polarParam q b v₂)
    (heq : rayDist q u₁ v₁ u₁ = rayDist q u₂ v₂ u₁) :
    u₁ ∈ openSegment ℝ u₂ v₂ := by
  have hsc : rayScale q u₁ v₁ u₁ = rayScale q u₂ v₂ u₁ :=
    mul_right_cancel₀ (norm_sub_pos_of_ne hu1).ne' heq
  have hz_self : rayHit q u₁ v₁ u₁ = u₁ := by
    unfold rayHit rayScale
    rw [orient2D_self_right, zero_add, div_self hor1.ne', one_smul, add_sub_cancel]
  have hhit : u₁ = rayHit q u₂ v₂ u₁ :=
    calc u₁ = rayHit q u₁ v₁ u₁ := hz_self.symm
      _ = rayHit q u₂ v₂ u₁ := by unfold rayHit; rw [hsc]
  have hb2 := orient2D_bounds_of_polarParam_between hqb hu2 hv2 hu1 hy2 hyv2 hy1 hor2
    hlt1.le hlt2.le
  rw [hhit, rayHit_eq_combo hb2.2.2.1.ne']
  exact ⟨_, _, div_pos (hb2.2.2.2.2 hlt2) hb2.2.2.1, div_pos (hb2.2.2.2.1 hlt1) hb2.2.2.1,
    by field_simp [hb2.2.2.1.ne']; ring, rfl⟩

end Papers.arxiv_2303_00147

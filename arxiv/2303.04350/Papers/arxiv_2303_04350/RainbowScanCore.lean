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

public import Papers.arxiv_2303_04350.RainbowMoveLeaf

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covering-Tree Scan Invariant and Primitives (`arXiv:2303.04350`, Section 4)

This module sets up the inductive scan state `RainbowScanState` and reusable primitives for the
proof of **Theorem 4 (`\label{tree-polygon-thr}`, `main.tex:476-542`)** and **Theorem 3
(`\label{polygon-thr}`, `main.tex:465-468`)**:

* `RainbowScanState`: tracks the noncrossing tree `T`, its segment partition `M` of size `s`,
  total fork multiplicity `t`, vertical barrier `segment ℝ (mkPt x₀ (-M_Y)) (mkPt x₀ M_Y)`,
  rightmost degree-1 leaf `vl` (whose incident line avoids `F`), and the pairwise-disjoint set `B`
  of leaf-ended `Case A2-4cup` leg segments that are the sole edges of `T` permitted to meet `F`.
* `scanState_reflectY` and `scanState_base`: vertical reflection invariance and the `m = 2` base
  tree (`s = 2`, `t = 1`).
* `attachSegAtPoint_full`: strengthened point-attachment primitive preserving both leaf status
  and non-leaf neighbor ray directions.
* `tri_inner_pair_inter` and `exists_perturbation_avoiding`: triangle-pair line intersection and
  1-parameter perturbation avoiding finitely many lines through a pivot.
* `moveLeaf_preserve_BF`, `addLeaf_preserve_BF`, `attachFull_preserve_BF`: leg-set preservation.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Elementary Planar & Ray-Line Helpers -/

section GeomHelpers

/-- Leftward `y`-intercept at `x = x₀` of the line through `p_dir` and `p_start`. -/
noncomputable def lineInterceptAt (x₀ : ℝ) (p_start p_dir : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p_start 1 + ((p_start 0 - x₀) / (p_start 0 - p_dir 0)) * (p_dir 1 - p_start 1)

/-- Explicit formula for `lineInterceptAt`. -/
theorem lineInterceptAt_eq (x₀ : ℝ) (p_start p_dir : EuclideanSpace ℝ (Fin 2)) :
    lineInterceptAt x₀ p_start p_dir =
      p_start 1 + ((p_start 0 - x₀) / (p_start 0 - p_dir 0)) * (p_dir 1 - p_start 1) := by rfl

/-- `lineInterceptAt` is symmetric in its two point arguments when `p 0 ≠ q 0`. -/
theorem lineInterceptAt_symm {x₀ : ℝ} {p q : EuclideanSpace ℝ (Fin 2)} (hne : p 0 ≠ q 0) :
    lineInterceptAt x₀ p q = lineInterceptAt x₀ q p := by
  simp only [lineInterceptAt]
  have h1 : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hne
  have h2 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h1, h2]; ring

/-- If `a, b, c` are collinear with `a 0 ≠ b 0` and `a 0 ≠ c 0`, then `lineInterceptAt` agrees on
`(a, b)` and `(a, c)`. -/
theorem lineInterceptAt_of_orient2_zero {x₀ : ℝ} {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hac : a 0 ≠ c 0) (hcol : orient2 a b c = 0) :
    lineInterceptAt x₀ a b = lineInterceptAt x₀ a c := by
  rw [orient2_eq] at hcol
  simp only [lineInterceptAt]
  have h1 : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr hab
  have h2 : a 0 - c 0 ≠ 0 := sub_ne_zero.mpr hac
  field_simp [h1, h2]
  linear_combination (a 0 - x₀) * hcol

/-- `lineInterceptAt` negates under `reflectY`. -/
theorem lineInterceptAt_reflectY (x₀ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    lineInterceptAt x₀ (reflectY p) (reflectY q) = -lineInterceptAt x₀ p q := by
  simp only [lineInterceptAt, reflectY_apply_zero, reflectY_apply_one]; ring

/-- If `a ≠ b` and `z ∈ segment ℝ a b` with `z ≠ a`, then `orient2 a c z ≠ 0 ↔ orient2 a c b ≠ 0`.
-/
theorem orient2_ne_zero_of_mem_segment_ne_left {a b c z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ a b) (hza : z ≠ a) :
    orient2 a c z ≠ 0 ↔ orient2 a c b ≠ 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have hs1 : s = 1 := by linarith
      subst hs1; exact (hza (by simp)).elim
    · exact hpos
  have hrel : orient2 a c (s • a + t • b) = t * orient2 a c b := by
    simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((c 0 - a 0) * a 1 - (c 1 - a 1) * a 0) * hst
  rw [hrel]
  exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero]), fun h ↦ mul_ne_zero ht_pos.ne' h⟩

/-- If `a, b, c` are collinear (`orient2 a b c = 0`) with `a ≠ b`, `a ≠ c`, then any point `z`
has `orient2 a c z = 0 ↔ orient2 a b z = 0`. -/
theorem orient2_eq_zero_iff_of_collinear {a b c z : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hac : a ≠ c) (hcol : orient2 a b c = 0) :
    orient2 a c z = 0 ↔ orient2 a b z = 0 := by
  have hrel_x : (b 0 - a 0) * orient2 a c z = (c 0 - a 0) * orient2 a b z := by
    rw [orient2_eq] at hcol; simp only [orient2_eq]
    linear_combination -(z 0 - a 0) * hcol
  have hrel_y : (b 1 - a 1) * orient2 a c z = (c 1 - a 1) * orient2 a b z := by
    rw [orient2_eq] at hcol; simp only [orient2_eq]
    linear_combination -(z 1 - a 1) * hcol
  constructor
  · intro h
    rw [h, mul_zero] at hrel_x hrel_y
    by_cases hcx : c 0 - a 0 ≠ 0
    · exact (mul_eq_zero.mp hrel_x.symm).resolve_left hcx
    · push Not at hcx
      have hcy : c 1 - a 1 ≠ 0 := fun h0 ↦ hac (pt_ext (by linarith) (by linarith))
      exact (mul_eq_zero.mp hrel_y.symm).resolve_left hcy
  · intro h
    rw [h, mul_zero] at hrel_x hrel_y
    by_cases hbx : b 0 - a 0 ≠ 0
    · exact (mul_eq_zero.mp hrel_x).resolve_left hbx
    · push Not at hbx
      have hby : b 1 - a 1 ≠ 0 := fun h0 ↦ hab (pt_ext (by linarith) (by linarith))
      exact (mul_eq_zero.mp hrel_y).resolve_left hby

/-- If `a, b, c, d` are collinear (`orient2 a b c = 0`, `orient2 a b d = 0`) with `a ≠ b` and
`c ≠ d`, then `orient2 c d z = 0 ↔ orient2 a b z = 0`. -/
theorem orient2_eq_zero_iff_of_collinear4 {a b c d z : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hcd : c ≠ d) (hc : orient2 a b c = 0) (hd : orient2 a b d = 0) :
    orient2 c d z = 0 ↔ orient2 a b z = 0 := by
  have h1 : (b 0 - a 0) * orient2 c d z = (d 0 - c 0) * orient2 a b z := by
    rw [orient2_eq] at hc hd; simp only [orient2_eq]
    linear_combination (z 0 - d 0) * hc + (c 0 - z 0) * hd
  have h2 : (b 1 - a 1) * orient2 c d z = (d 1 - c 1) * orient2 a b z := by
    rw [orient2_eq] at hc hd; simp only [orient2_eq]
    linear_combination (z 1 - d 1) * hc + (c 1 - z 1) * hd
  constructor
  · intro h
    rw [h, mul_zero] at h1 h2
    by_cases hdx : d 0 - c 0 ≠ 0
    · exact (mul_eq_zero.mp h1.symm).resolve_left hdx
    · push Not at hdx
      have hdy : d 1 - c 1 ≠ 0 := fun h0 ↦ hcd (pt_ext (by linarith) (by linarith))
      exact (mul_eq_zero.mp h2.symm).resolve_left hdy
  · intro h
    rw [h, mul_zero] at h1 h2
    by_cases hbx : b 0 - a 0 ≠ 0
    · exact (mul_eq_zero.mp h1).resolve_left hbx
    · push Not at hbx
      have hby : b 1 - a 1 ≠ 0 := fun h0 ↦ hab (pt_ext (by linarith) (by linarith))
      exact (mul_eq_zero.mp h2).resolve_left hby

/-- If `u, v ∈ P` are distinct and `z ∈ P` with `z ≠ u` and `z ≠ v` under `InGeneralPosition P`,
then `orient2 u v z ≠ 0`. -/
theorem orient2_ne_zero_of_inGeneralPosition {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P) {u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ P) (hv : v ∈ P) (hz : z ∈ P) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    orient2 u v z ≠ 0 :=
  (inGeneralPosition_iff_orient2_ne_zero.mp hgen) u hu v hv z hz huv huz hvz

/-- Every point on `segment ℝ a b` has `x`-coordinate strictly bounded by `c` when both endpoints
are. -/
theorem seg_x_lt_of_endpoints {a b z : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : a 0 < c) (hb : b 0 < c) (hz : z ∈ segment ℝ a b) : z 0 < c := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have hrel : s * a 0 + t * b 0 - c = s * (a 0 - c) + t * (b 0 - c) := by
      linear_combination c * hst
    linarith [mul_neg_of_pos_of_neg hs' (sub_neg.mpr ha),
      mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hb.le)]

/-- Every point on `segment ℝ a b` has `x`-coordinate strictly greater than `c` when both endpoints
are. -/
theorem seg_x_gt_of_endpoints {a b z : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : c < a 0) (hb : c < b 0) (hz : z ∈ segment ℝ a b) : c < z 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have hrel : s * a 0 + t * b 0 - c = s * (a 0 - c) + t * (b 0 - c) := by
      linear_combination c * hst
    linarith [mul_pos hs' (sub_pos.mpr ha), mul_nonneg ht (sub_nonneg.mpr hb.le)]

/-- Every point on `segment ℝ a b` has `x`-coordinate `≤ c` when both endpoints do. -/
theorem seg_x_le_of_endpoints {a b z : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : a 0 ≤ c) (hb : b 0 ≤ c) (hz : z ∈ segment ℝ a b) : z 0 ≤ c := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hrel : s * a 0 + t * b 0 - c = s * (a 0 - c) + t * (b 0 - c) := by
    linear_combination c * hst
  linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr ha),
    mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hb)]

/-- Every point of `T.pointSet` has `x`-coordinate `≤ c` when every vertex of `T` does. -/
theorem tree_pointSet_x_le {V : Type*} {T : GeometricTree V} {c : ℝ}
    (h : ∀ u : V, (T.pos u) 0 ≤ c) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ T.pointSet) :
    z 0 ≤ c := by
  rcases (T.mem_pointSet_iff z).mp hz with ⟨u, rfl⟩ | ⟨u, v, _, hseg⟩
  · exact h u
  · exact seg_x_le_of_endpoints (h u) (h v) hseg

/-- **Triangle Inner-Pair Intersection Lemma** (used in both `Case A2-Tri-L` and `Case A2-Tri-R`):
Given a positively oriented triangle `△ A B C` (`0 < orient2 A B C`), two interior points `e₁, e₂`
strictly inside `△ A B C` (`0 < orient2 A B eᵢ`, `0 < orient2 B C eᵢ`, `0 < orient2 C A eᵢ`), such
that `ℓ(e₁, e₂)` separates `C` from `{A, B}` with `0 < orient2 e₂ e₁ A` and `0 < orient2 e₂ e₁ B`,
the intersection `v := lineInter A e₁ B e₂` satisfies:
* `0 < cross2 (e₁ - A) (e₂ - B)`,
* `v` lies strictly inside `△ A B C` (`0 < orient2 A B v`, `0 < orient2 B C v`,
  `0 < orient2 C A v`),
* `e₁ ∈ openSegment ℝ A v` and `e₂ ∈ openSegment ℝ B v`. -/
theorem tri_inner_pair_inter {A B C e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (hΔ : 0 < orient2 A B C)
    (he1_AB : 0 < orient2 A B e₁) (he1_CA : 0 < orient2 C A e₁)
    (he2_AB : 0 < orient2 A B e₂) (he2_BC : 0 < orient2 B C e₂)
    (hsepA : 0 < orient2 e₂ e₁ A) (hsepB : 0 < orient2 e₂ e₁ B) :
    let v := lineInter A e₁ B e₂
    0 < cross2 (e₁ - A) (e₂ - B) ∧
    0 < orient2 A B v ∧ 0 < orient2 B C v ∧ 0 < orient2 C A v ∧
    e₁ ∈ openSegment ℝ A v ∧ e₂ ∈ openSegment ℝ B v := by
  set D := cross2 (e₁ - A) (e₂ - B)
  set v := lineInter A e₁ B e₂
  have hnum_s : cross2 (B - A) (e₂ - B) = orient2 A B e₂ := by
    simp only [cross2_eq, orient2_eq, PiLp.sub_apply]; ring
  have hnum_t : cross2 (B - A) (e₁ - A) = orient2 A B e₁ := by
    simp only [cross2_eq, orient2_eq, PiLp.sub_apply]
  have hs_id : orient2 A B e₂ - D = orient2 e₂ e₁ B := by
    simp only [D, orient2_eq, cross2_eq, PiLp.sub_apply]; ring
  have ht_id : orient2 A B e₁ - D = orient2 e₂ e₁ A := by
    simp only [D, orient2_eq, cross2_eq, PiLp.sub_apply]; ring
  have hD_id : orient2 A B C * D =
      orient2 A B e₁ * orient2 B C e₂ +
      orient2 A B e₁ * orient2 A B e₂ +
      orient2 C A e₁ * orient2 A B e₂ := by
    simp only [D, orient2_eq, cross2_eq, PiLp.sub_apply]; ring
  have hD_pos : 0 < D := by
    have hprod : 0 < orient2 A B C * D := by
      rw [hD_id]
      exact add_pos (add_pos (mul_pos he1_AB he2_BC) (mul_pos he1_AB he2_AB))
        (mul_pos he1_CA he2_AB)
    exact pos_of_mul_pos_right hprod hΔ.le
  have hv_left : v = A + (orient2 A B e₂ / D) • (e₁ - A) := by
    simp only [v, lineInter_eq_left, D, hnum_s]
  have hv_right : v = B + (orient2 A B e₁ / D) • (e₂ - B) := by
    have h := lineInter_eq_right (a := A) (b := e₁) (c := B) (d := e₂) hD_pos.ne'
    simpa only [D, hnum_t] using h
  have hv_AB : orient2 A B v = (orient2 A B e₁ * orient2 A B e₂) / D := by
    rw [hv_left]; simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hD_pos.ne']; ring
  have hv_CA : orient2 C A v = (orient2 C A e₁ * orient2 A B e₂) / D := by
    rw [hv_left]; simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    field_simp [hD_pos.ne']; ring
  have hv_BC : orient2 B C v = (orient2 A B e₁ * orient2 B C e₂) / D := by
    have hsum : orient2 A B v + orient2 B C v + orient2 C A v = orient2 A B C := by
      simp only [orient2_eq]; ring
    have hAB' : orient2 A B v * D = orient2 A B e₁ * orient2 A B e₂ := by
      rw [hv_AB]; field_simp [hD_pos.ne']
    have hCA' : orient2 C A v * D = orient2 C A e₁ * orient2 A B e₂ := by
      rw [hv_CA]; field_simp [hD_pos.ne']
    have h1 : orient2 A B C * (orient2 B C v * D) =
        orient2 A B C * (orient2 A B e₁ * orient2 B C e₂) := by
      linear_combination orient2 A B C * D * hsum - orient2 A B C * hAB' -
        orient2 A B C * hCA' + orient2 A B C * hD_id
    rw [eq_div_iff hD_pos.ne']
    exact mul_left_cancel₀ hΔ.ne' h1
  have hs_gt1 : 1 < orient2 A B e₂ / D := by
    rw [one_lt_div hD_pos]; linarith [hs_id]
  have ht_gt1 : 1 < orient2 A B e₁ / D := by
    rw [one_lt_div hD_pos]; linarith [ht_id]
  have he1_open : e₁ ∈ openSegment ℝ A v := by
    set s := orient2 A B e₂ / D
    have hs_pos : 0 < s := by linarith
    refine ⟨1 - 1 / s, 1 / s, by rw [sub_pos, div_lt_one hs_pos]; exact hs_gt1,
      div_pos zero_lt_one hs_pos, by ring, ?_⟩
    rw [hv_left, smul_add, smul_smul]
    have h1 : (1 / s) * s = 1 := by field_simp [hs_pos.ne']
    rw [h1, one_smul]; module
  have he2_open : e₂ ∈ openSegment ℝ B v := by
    set t := orient2 A B e₁ / D
    have ht_pos : 0 < t := by linarith
    refine ⟨1 - 1 / t, 1 / t, by rw [sub_pos, div_lt_one ht_pos]; exact ht_gt1,
      div_pos zero_lt_one ht_pos, by ring, ?_⟩
    rw [hv_right, smul_add, smul_smul]
    have h1 : (1 / t) * t = 1 := by field_simp [ht_pos.ne']
    rw [h1, one_smul]; module
  exact ⟨hD_pos, hv_AB ▸ div_pos (mul_pos he1_AB he2_AB) hD_pos,
    hv_BC ▸ div_pos (mul_pos he1_AB he2_BC) hD_pos,
    hv_CA ▸ div_pos (mul_pos he1_CA he2_AB) hD_pos,
    he1_open, he2_open⟩

/-- For a pivot `p₀`, base point `d`, and direction `dir` with `orient2 p₀ d (d + dir) ≠ 0`,
given any finite set of forbidden points `S` (avoiding `p₀`) and `t_hi > 0`, there exists
`t ∈ Set.Ioo 0 t_hi` such that for every `z ∈ S`, `orient2 p₀ (d + t • dir) z ≠ 0`. -/
theorem exists_perturbation_avoiding {p₀ d dir : EuclideanSpace ℝ (Fin 2)}
    (hnd : orient2 p₀ d (d + dir) ≠ 0) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ z ∈ S, z ≠ p₀) {t_hi : ℝ} (ht_hi : 0 < t_hi) :
    ∃ t ∈ Set.Ioo (0 : ℝ) t_hi, ∀ z ∈ S, orient2 p₀ (d + t • dir) z ≠ 0 := by
  classical
  -- For each `z ∈ S`, `t ↦ orient2 p₀ (d + t • dir) z = orient2 p₀ d z + t * cross2 dir (z - p₀)`
  -- is affine in `t` and cannot vanish identically because `d - p₀` and `dir` are linearly
  -- independent (`orient2 p₀ d (d + dir) = cross2 (d - p₀) dir ≠ 0`).
  have hbad_sub : ∀ z ∈ S,
      {t : ℝ | orient2 p₀ (d + t • dir) z = 0}.Subsingleton := by
    intro z hz t₁ ht₁ t₂ ht₂
    have hlin : ∀ t : ℝ, orient2 p₀ (d + t • dir) z =
        orient2 p₀ d z + t * cross2 dir (z - p₀) := by
      intro t; simp only [orient2_eq, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; ring
    rw [Set.mem_ofPred_eq, hlin] at ht₁ ht₂
    have hcr_ne : cross2 dir (z - p₀) ≠ 0 ∨ orient2 p₀ d z ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hcr1 : cross2 (d - p₀) dir ≠ 0 := by
        convert hnd using 1; simp only [orient2_eq, cross2_eq, PiLp.add_apply, PiLp.sub_apply]; ring
      have hrel0 : (z 0 - p₀ 0) * cross2 (d - p₀) dir = 0 := by
        have h1 := hboth.1; have h2 := hboth.2
        simp only [cross2_eq, orient2_eq, PiLp.sub_apply] at h1 h2 ⊢
        linear_combination -(d 0 - p₀ 0) * h1 + dir 0 * h2
      have hrel1 : (z 1 - p₀ 1) * cross2 (d - p₀) dir = 0 := by
        have h1 := hboth.1; have h2 := hboth.2
        simp only [cross2_eq, orient2_eq, PiLp.sub_apply] at h1 h2 ⊢
        linear_combination -(d 1 - p₀ 1) * h1 + dir 1 * h2
      have hx0 : z 0 - p₀ 0 = 0 := (mul_eq_zero.mp hrel0).resolve_right hcr1
      have hy0 : z 1 - p₀ 1 = 0 := (mul_eq_zero.mp hrel1).resolve_right hcr1
      exact hS z hz (pt_ext (by linarith) (by linarith))
    rcases hcr_ne with hcr | h0
    · have hsub : (t₁ - t₂) * cross2 dir (z - p₀) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hcr)
    · by_cases hcr : cross2 dir (z - p₀) = 0
      · rw [hcr, mul_zero, add_zero] at ht₁; exact (h0 ht₁).elim
      · have hsub : (t₁ - t₂) * cross2 dir (z - p₀) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hcr)
  let bad : Set ℝ := ⋃ z ∈ (S : Set (EuclideanSpace ℝ (Fin 2))),
    {t : ℝ | orient2 p₀ (d + t • dir) z = 0}
  have hbad_fin : bad.Finite :=
    S.finite_toSet.biUnion fun z hz ↦ (hbad_sub z hz).finite
  have hinf : (Set.Ioo (0 : ℝ) t_hi \ bad).Infinite :=
    (Set.Ioo_infinite ht_hi).sdiff hbad_fin
  obtain ⟨t, ht_ioo, ht_not⟩ := hinf.nonempty
  refine ⟨t, ht_ioo, fun z hz h0 ↦ ht_not ?_⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr hz) h0

end GeomHelpers

/-! ### Strengthened Point Attachment Primitive -/

section AttachFull

/-- Strengthened version of `attachSegAtPoint_spec` that also tracks how every vertex's incident
edges behave (preserving both leaf status and non-leaf degree, and locating every new neighbor of
`ι v` either at `q` when `T.pos v = f` or on an existing incident edge of `v`). -/
theorem attachSegAtPoint_full {e s : ℕ} {T : GeometricTree (Fin (e + 1))}
    {M : Fin s → TreeSegment (Fin (e + 1))} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {f q : EuclideanSpace ℝ (Fin 2)} (hf : f ∈ T.pointSet) (hfq : f ≠ q)
    (hinter : segment ℝ f q ∩ T.pointSet = {f}) :
    ∃ (e' : ℕ) (T' : GeometricTree (Fin (e' + 1))) (M' : Fin (s + 1) → TreeSegment (Fin (e' + 1)))
      (vq vf : Fin (e' + 1)) (ι : Fin (e + 1) → Fin (e' + 1)),
      T'.IsNoncrossing ∧
      IsSegmentPartition T' M' ∧
      T'.pointSet = T.pointSet ∪ segment ℝ f q ∧
      totalForkMultiplicity T' M' ≤ totalForkMultiplicity T M + 1 ∧
      T'.pos vq = q ∧ T'.pos vf = f ∧
      T'.graph.Adj vf vq ∧ (∀ u, T'.graph.Adj u vq → u = vf) ∧
      Function.Injective ι ∧
      (∀ i : Fin (e + 1), T'.pos (ι i) = T.pos i) ∧
      (∀ w : Fin (e' + 1), T'.pos w = q ∨ T'.pos w = f ∨ ∃ i : Fin (e + 1), T'.pos w = T.pos i) ∧
      (∀ (v : Fin (e + 1)) (w : Fin (e + 1)), T.pos v ≠ f →
        T.graph.Adj w v → (∀ u, T.graph.Adj u v → u = w) →
        ∃ w' : Fin (e' + 1), T'.graph.Adj w' (ι v) ∧ (∀ u', T'.graph.Adj u' (ι v) → u' = w') ∧
          T'.pos w' ∈ segment ℝ (T.pos w) (T.pos v) ∧ T'.pos w' ≠ T.pos v) ∧
      (∀ (v w₁ w₂ : Fin (e + 1)), T.graph.Adj v w₁ → T.graph.Adj v w₂ → w₁ ≠ w₂ →
        ∃ w₁' w₂' : Fin (e' + 1), T'.graph.Adj (ι v) w₁' ∧ T'.graph.Adj (ι v) w₂' ∧ w₁' ≠ w₂') ∧
      (∀ (v : Fin (e + 1)) (w' : Fin (e' + 1)), T'.graph.Adj (ι v) w' →
        (T.pos v = f ∧ T'.pos w' = q) ∨
        ∃ w : Fin (e + 1), T.graph.Adj v w ∧
          T'.pos w' ∈ segment ℝ (T.pos v) (T.pos w) ∧ T'.pos w' ≠ T.pos v) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  by_cases hv : ∃ u : Fin (e + 1), T.pos u = f
  · obtain ⟨u, rfl⟩ := hv
    have hsp := attachNewSegAtVertex_spec hnc hM hfq hinter
    refine ⟨e + 1, T.addLeaf u q, attachNewSegPart M u, Fin.last (e + 1), u.castSucc,
      Fin.castSucc, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, by simp, by simp,
      (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      fun w hw ↦ (GeometricTree.addLeaf_adj_last_iff T u q w).mp hw,
      Fin.castSucc_injective _, fun i ↦ by simp,
      fun w ↦ Fin.lastCases (Or.inl (by simp)) (fun i ↦ Or.inr (Or.inr ⟨i, by simp⟩)) w,
      fun v w hvf hwv hdeg ↦ ?_,
      fun v w₁ w₂ h1 h2 h12 ↦ ⟨w₁.castSucc, w₂.castSucc,
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨v, w₁, rfl, rfl, h1⟩),
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨v, w₂, rfl, rfl, h2⟩),
        fun h ↦ h12 (Fin.castSucc_injective _ h)⟩,
      fun v w' hw' ↦ ?_⟩
    · refine ⟨w.castSucc, (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨w, v, rfl, rfl, hwv⟩),
        fun u' hu' ↦ ?_, by simp [left_mem_segment], by
          simp only [GeometricTree.addLeaf_pos_castSucc, ne_eq]
          exact fun h ↦ hwv.ne (hnc_raw.2.1 h)⟩
      rw [GeometricTree.addLeaf_adj_iff] at hu'
      rcases hu' with ⟨a, b, rfl, hb, hab⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
      · have hbv : b = v := Fin.castSucc_injective _ hb.symm
        subst hbv; exact congrArg Fin.castSucc (hdeg a hab)
      · exact ((Fin.castSucc_lt_last v).ne hbad).elim
      · exact (hvf (congrArg T.pos (Fin.castSucc_injective _ hbad))).elim
    · rw [GeometricTree.addLeaf_adj_iff] at hw'
      rcases hw' with ⟨a, b, ha, rfl, hab⟩ | ⟨ha, rfl⟩ | ⟨hbad, _⟩
      · have hav : a = v := Fin.castSucc_injective _ ha.symm
        subst hav
        exact Or.inr ⟨b, hab, by simp [right_mem_segment], by
          simp only [GeometricTree.addLeaf_pos_castSucc, ne_eq]
          exact fun h ↦ hab.ne' (hnc_raw.2.1 h)⟩
      · have hvu : v = u := Fin.castSucc_injective _ ha
        subst hvu; exact Or.inl ⟨rfl, by simp⟩
      · exact ((Fin.castSucc_lt_last v).ne hbad).elim
  · push Not at hv
    rcases (T.mem_pointSet_iff f).mp hf with ⟨u, hu⟩ | ⟨a, b, hab, hf_seg⟩
    · exact (hv u hu).elim
    · have hf_open : f ∈ openSegment ℝ (T.pos a) (T.pos b) := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hab.ne (hnc_raw.2.1 h))]
        exact ⟨hf_seg, by simp [Ne.symm (hv a), Ne.symm (hv b)]⟩
      obtain ⟨i₀, hi₀, _⟩ := hM_raw.2.1 s(a, b) ((SimpleGraph.mem_edgeSet ..).mpr hab)
      have hsub := subdivideEdge_spec hnc hM hab hi₀ hf_open
      let T1 := T.subdivideEdge a b f
      let M1 := subdivideSegPart M a b i₀
      have hinter1 : segment ℝ (T1.pos (Fin.last (e + 1))) q ∩ T1.pointSet =
          {T1.pos (Fin.last (e + 1))} := by
        simpa [T1, hsub.2.2.1] using hinter
      have hsp := attachNewSegAtVertex_spec hsub.1 hsub.2.1 (by simpa [T1] using hfq) hinter1
      let ι : Fin (e + 1) → Fin (e + 3) := fun i ↦ i.castSucc.castSucc
      have hι_inj : Function.Injective ι :=
        (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
      -- Map each neighbor `w` of `v` in `T` to a distinct neighbor of `ι v` in `T'`!
      have hlift_nbr : ∀ v w : Fin (e + 1), T.graph.Adj v w →
          ∃ w' : Fin (e + 3), (T1.addLeaf (Fin.last (e + 1)) q).graph.Adj (ι v) w' ∧
            (if s(v, w) = s(a, b) then w' = (Fin.last (e + 1)).castSucc else w' = ι w) := by
        intro v w hvw
        by_cases heq : s(v, w) = s(a, b)
        · refine ⟨(Fin.last (e + 1)).castSucc, ?_, by simp [heq]⟩
          refine (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨v.castSucc, Fin.last (e + 1),
            rfl, rfl, ?_⟩)
          rw [GeometricTree.subdivideEdge_adj_iff]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · refine ⟨ι w, ?_, by simp [heq]⟩
          exact (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨v.castSucc, w.castSucc, rfl, rfl,
            (GeometricTree.subdivideEdge_adj_iff ..).mpr (Or.inl ⟨v, w, rfl, rfl, hvw, heq⟩)⟩)
      refine ⟨e + 2, T1.addLeaf (Fin.last (e + 1)) q, attachNewSegPart M1 (Fin.last (e + 1)),
        Fin.last (e + 2), (Fin.last (e + 1)).castSucc, ι,
        hsp.1, hsp.2.1, by simpa [T1, hsub.2.2.1] using hsp.2.2.1,
        by linarith [hsp.2.2.2.1, hsub.2.2.2], by simp, by simp [T1],
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        fun w hw ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hw,
        hι_inj, fun i ↦ by simp [ι, T1],
        fun w ↦ Fin.lastCases (Or.inl (by simp)) (fun w1 ↦
          Fin.lastCases (Or.inr (Or.inl (by simp [T1])))
            (fun i ↦ Or.inr (Or.inr ⟨i, by simp [T1]⟩)) w1) w,
        fun v w hvf hwv hdeg ↦ ?_,
        fun v w₁ w₂ h1 h2 h12 ↦ ?_,
        fun v w' hw' ↦ ?_⟩
      · by_cases heq_ab : s(w, v) = s(a, b)
        · have hf_wv : f ∈ segment ℝ (T.pos w) (T.pos v) := by
            rcases Sym2.eq_iff.mp heq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hf_seg
            · rwa [segment_symm]
          have hadj_f : T1.graph.Adj (Fin.last (e + 1)) v.castSucc := by
            rw [GeometricTree.subdivideEdge_adj_iff]
            rcases Sym2.eq_iff.mp heq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          refine ⟨(Fin.last (e + 1)).castSucc,
            (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨_, _, rfl, rfl, hadj_f⟩),
            fun u' hu' ↦ ?_, by simpa [T1] using hf_wv, by simpa [T1] using hvf.symm⟩
          rw [GeometricTree.addLeaf_adj_iff] at hu'
          rcases hu' with ⟨x1, y1, rfl, hy1, hxy1⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
          · have hy1_eq : y1 = v.castSucc := Fin.castSucc_injective _ hy1.symm
            subst hy1_eq
            rw [GeometricTree.subdivideEdge_adj_iff] at hxy1
            rcases hxy1 with ⟨x0, y0, rfl, hy0, hxy0, hne_e⟩ | ⟨_, hbad⟩ | ⟨rfl, _⟩ |
              ⟨_, hbad⟩ | ⟨rfl, _⟩
            · have hy0_eq : y0 = v := Fin.castSucc_injective _ hy0.symm
              subst hy0_eq; exact (hne_e (hdeg x0 hxy0 ▸ heq_ab)).elim
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · rfl
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · rfl
          · exact ((Fin.castSucc_lt_last _).ne hbad).elim
          · exact ((Fin.castSucc_lt_last v).ne (Fin.castSucc_injective _ hbad)).elim
        · have hadj_w : T1.graph.Adj w.castSucc v.castSucc :=
            (GeometricTree.subdivideEdge_adj_iff ..).mpr (Or.inl ⟨w, v, rfl, rfl, hwv, heq_ab⟩)
          refine ⟨ι w, (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨_, _, rfl, rfl, hadj_w⟩),
            fun u' hu' ↦ ?_, by simp [ι, T1, left_mem_segment], by
              simp only [ι, GeometricTree.addLeaf_pos_castSucc,
                GeometricTree.subdivideEdge_pos_castSucc, T1, ne_eq]
              exact fun h ↦ hwv.ne (hnc_raw.2.1 h)⟩
          rw [GeometricTree.addLeaf_adj_iff] at hu'
          rcases hu' with ⟨x1, y1, rfl, hy1, hxy1⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
          · have hy1_eq : y1 = v.castSucc := Fin.castSucc_injective _ hy1.symm
            subst hy1_eq
            rw [GeometricTree.subdivideEdge_adj_iff] at hxy1
            rcases hxy1 with ⟨x0, y0, rfl, hy0, hxy0, _⟩ | ⟨_, hbad⟩ | ⟨rfl, hv_eq⟩ |
              ⟨_, hbad⟩ | ⟨rfl, hv_eq⟩
            · have hy0_eq : y0 = v := Fin.castSucc_injective _ hy0.symm
              subst hy0_eq; exact congrArg ι (hdeg x0 hxy0)
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · have hva : v = a := Fin.castSucc_injective _ hv_eq
              subst hva; exact (heq_ab (by rw [hdeg b hab.symm, Sym2.eq_swap])).elim
            · exact ((Fin.castSucc_lt_last v).ne hbad).elim
            · have hvb : v = b := Fin.castSucc_injective _ hv_eq
              subst hvb; exact (heq_ab (by rw [hdeg a hab])).elim
          · exact ((Fin.castSucc_lt_last _).ne hbad).elim
          · exact ((Fin.castSucc_lt_last v).ne (Fin.castSucc_injective _ hbad)).elim
      · obtain ⟨w₁', hw₁', hdef₁⟩ := hlift_nbr v w₁ h1
        obtain ⟨w₂', hw₂', hdef₂⟩ := hlift_nbr v w₂ h2
        refine ⟨w₁', w₂', hw₁', hw₂', fun hEq ↦ ?_⟩
        by_cases he1 : s(v, w₁) = s(a, b) <;> by_cases he2 : s(v, w₂) = s(a, b)
        · have hsw : s(v, w₁) = s(v, w₂) := he1.trans he2.symm
          rcases Sym2.eq_iff.mp hsw with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact h12 rfl
          · exact h1.ne rfl
        · simp only [he1, he2, ↓reduceIte] at hdef₁ hdef₂
          rw [hdef₁, hdef₂] at hEq
          exact (Fin.castSucc_lt_last w₂).ne' (Fin.castSucc_injective _ hEq)
        · simp only [he1, he2, ↓reduceIte] at hdef₁ hdef₂
          rw [hdef₁, hdef₂] at hEq
          exact (Fin.castSucc_lt_last w₁).ne (Fin.castSucc_injective _ hEq)
        · simp only [he1, he2, ↓reduceIte] at hdef₁ hdef₂
          rw [hdef₁, hdef₂] at hEq; exact h12 (hι_inj hEq)
      · rw [GeometricTree.addLeaf_adj_iff] at hw'
        rcases hw' with ⟨x1, y1, hx1, rfl, hxy1⟩ | ⟨hx1, _⟩ | ⟨hbad, _⟩
        · have hx1_eq : x1 = v.castSucc := Fin.castSucc_injective _ hx1.symm
          subst hx1_eq
          rw [GeometricTree.subdivideEdge_adj_iff] at hxy1
          rcases hxy1 with ⟨x0, y0, hx0, rfl, hxy0, _⟩ | ⟨hva, rfl⟩ | ⟨hbad, _⟩ |
            ⟨hvb, rfl⟩ | ⟨hbad, _⟩
          · have hx0_eq : x0 = v := Fin.castSucc_injective _ hx0.symm
            subst hx0_eq
            exact Or.inr ⟨y0, hxy0, by simp [T1, right_mem_segment], by
              simp only [GeometricTree.addLeaf_pos_castSucc,
                GeometricTree.subdivideEdge_pos_castSucc, T1, ne_eq]
              exact fun h ↦ hxy0.ne' (hnc_raw.2.1 h)⟩
          · have hva' : v = a := Fin.castSucc_injective _ hva
            subst hva'
            exact Or.inr ⟨b, hab, by simpa [T1] using hf_seg, by simpa [T1] using (hv v).symm⟩
          · exact ((Fin.castSucc_lt_last v).ne hbad).elim
          · have hvb' : v = b := Fin.castSucc_injective _ hvb
            subst hvb'
            exact Or.inr ⟨a, hab.symm, by simpa [T1, segment_symm] using hf_seg,
              by simpa [T1] using (hv v).symm⟩
          · exact ((Fin.castSucc_lt_last v).ne hbad).elim
        · exact ((Fin.castSucc_lt_last v).ne (Fin.castSucc_injective _ hx1)).elim
        · exact ((Fin.castSucc_lt_last _).ne hbad).elim

end AttachFull

/-! ### Inductive Scan State (`RainbowScanState`) and Reflection / Base Case -/

section ScanStateDef

/-- Inductive scan state for **Theorem 4** and **Theorem 3** after covering the leftmost `m`
points (`2 ≤ m ≤ k`) of a sorted `k`-point subset `K ⊆ P` (`F := P \ K`), with a symmetric
vertical barrier `segment ℝ (mkPt x₀ (-M_Y)) (mkPt x₀ M_Y)` at `x₀ := (pts 0) 0`. -/
structure RainbowScanState {k : ℕ} (hk2 : 2 ≤ k)
    (K F : Finset (EuclideanSpace ℝ (Fin 2)))
    (pts : Fin k → EuclideanSpace ℝ (Fin 2)) (M_Y : ℝ) (m : ℕ) (hm2 : 2 ≤ m) (hmk : m ≤ k) where
  /-- Number of tree edges (`e + 1` vertices). -/
  e : ℕ
  /-- Number of segments in the partition `M`. -/
  s : ℕ
  /-- The noncrossing geometric tree. -/
  T : GeometricTree (Fin (e + 1))
  /-- Segment partition of `T` into `s` pairwise noncrossing segments. -/
  M : Fin s → TreeSegment (Fin (e + 1))
  /-- `T` is noncrossing. -/
  hnc : T.IsNoncrossing
  /-- `M` is a valid segment partition of `T`. -/
  hM : IsSegmentPartition T M
  /-- Segment-count invariant `s ≤ 3 * ((m - 2) / 5) + 2`. -/
  hs : s ≤ 3 * ((m - 2) / 5) + 2
  /-- Total fork multiplicity invariant `t ≤ (m - 2) / 5 + 1`. -/
  ht : totalForkMultiplicity T M ≤ (m - 2) / 5 + 1
  /-- All `m` scanned points of `K` are covered by `T`. -/
  hcov : ∀ i : Fin k, i.1 < m → pts i ∈ T.pointSet
  /-- The vertical barrier at `x₀ = (pts 0) 0` is contained in `T.pointSet`. -/
  hbar : segment ℝ (mkPt ((pts ⟨0, by omega⟩) 0) (-M_Y))
      (mkPt ((pts ⟨0, by omega⟩) 0) M_Y) ⊆ T.pointSet
  /-- Rightmost leaf vertex of `T`. -/
  vl : Fin (e + 1)
  /-- Unique neighbor of `vl` in `T`. -/
  vl' : Fin (e + 1)
  /-- `vl` sits at the rightmost scanned point `pts (m - 1)`. -/
  hvl_pos : T.pos vl = pts ⟨m - 1, by omega⟩
  /-- `vl'` is adjacent to `vl`. -/
  hadj : T.graph.Adj vl' vl
  /-- `vl` has degree `1` in `T`. -/
  hdeg : ∀ u, T.graph.Adj u vl → u = vl'
  /-- Every vertex `u ≠ vl` lies strictly to the left of `pts (m - 1)`. -/
  hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (pts ⟨m - 1, by omega⟩) 0
  /-- The entire line through `vl'—vl` avoids `F`. -/
  hlast_no_F : ∀ q ∈ F, orient2 (T.pos vl') (T.pos vl) q ≠ 0
  /-- No vertex of `T` equals any point of `F`. -/
  hF_no_vert : ∀ q ∈ F, ∀ u : Fin (e + 1), T.pos u ≠ q
  /-- Set of leaf-ended `Case A2-4cup` leg segments `(r_v, l_v)` in `T`. -/
  B : Finset (Fin (e + 1) × Fin (e + 1))
  /-- Each `(r_v, l_v) ∈ B` is a straight segment in `T` from a non-leaf `r_v` to a leaf `l_v`. -/
  hB_struct : ∀ p ∈ B, p.1 ≠ p.2 ∧
    (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
    (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
    segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet
  /-- Every `(r_v, l_v) ∈ B` lies strictly left of `pts (m - 1)`. -/
  hB_xrange : ∀ p ∈ B, (T.pos p.1) 0 < (pts ⟨m - 1, by omega⟩) 0 ∧
    (T.pos p.2) 0 < (pts ⟨m - 1, by omega⟩) 0
  /-- Distinct legs in `B` have pairwise disjoint closed segments. -/
  hB_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
    Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2))
  /-- Every leg leaf `l_v` sits at a point of `K`. -/
  hB_leafK : ∀ p ∈ B, T.pos p.2 ∈ K
  /-- No point of `K` lies on a leg segment except its leaf endpoint `l_v`. -/
  hB_noK : ∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2
  /-- No non-leg edge incident to `r_v` is collinear with `r_v—l_v`. -/
  hB_noncol : ∀ p ∈ B, ∀ w : Fin (e + 1), T.graph.Adj p.1 w →
    T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) →
    orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0
  /-- Every point of `F ∩ T.pointSet` lies in the open interior of some leg in `B`. -/
  hF_only_B : ∀ q ∈ F, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2)

/-- Vertical reflection `reflectY` maps a `RainbowScanState` on `(K, F, pts)` to one on
`(K.image reflectY, F.image reflectY, reflectY ∘ pts)` with the same symmetric `M_Y`. -/
noncomputable def scanState_reflectY {k : ℕ} {hk2 : 2 ≤ k}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} {M_Y : ℝ} {m : ℕ} {hm2 : 2 ≤ m} {hmk : m ≤ k}
    (st : RainbowScanState hk2 K F pts M_Y m hm2 hmk) :
    RainbowScanState hk2 (K.image reflectY) (F.image reflectY) (reflectY ∘ pts) M_Y m hm2 hmk := by
  let haff := reflectY.toAffineEquiv.toAffineMap
  have hps : (st.T.map reflectY).pointSet = reflectY '' st.T.pointSet :=
    GeometricTree.pointSet_map_affine haff st.T
  have hseg : ∀ a b : EuclideanSpace ℝ (Fin 2),
      segment ℝ (reflectY a) (reflectY b) = reflectY '' segment ℝ a b :=
    fun a b ↦ (image_segment ℝ haff a b).symm
  have hopen : ∀ a b : EuclideanSpace ℝ (Fin 2),
      openSegment ℝ (reflectY a) (reflectY b) = reflectY '' openSegment ℝ a b :=
    fun a b ↦ (image_openSegment ℝ haff a b).symm
  refine
    { e := st.e
      s := st.s
      T := st.T.map reflectY
      M := st.M
      hnc := st.hnc.map_affine haff reflectY.injective
      hM := isSegmentPartition_map_reflectY.mpr st.hM
      hs := st.hs
      ht := by rw [totalForkMultiplicity_map_reflectY st.hM]; exact st.ht
      hcov := fun i hi ↦ by
        rw [hps]; exact Set.mem_image_of_mem _ (st.hcov i hi)
      hbar := by
        rw [hps]
        have hbar_img : segment ℝ (mkPt ((reflectY (pts ⟨0, by omega⟩)) 0) (-M_Y))
            (mkPt ((reflectY (pts ⟨0, by omega⟩)) 0) M_Y) =
            reflectY '' segment ℝ (mkPt ((pts ⟨0, by omega⟩) 0) (-M_Y))
              (mkPt ((pts ⟨0, by omega⟩) 0) M_Y) := by
          rw [← hseg, segment_symm]
          congr 1 <;> (apply pt_ext <;> simp)
        simpa only [Function.comp_apply, hbar_img] using Set.image_mono st.hbar
      vl := st.vl
      vl' := st.vl'
      hvl_pos := by simp [st.hvl_pos]
      hadj := by simpa using st.hadj
      hdeg := fun u hu ↦ st.hdeg u (by simpa using hu)
      hleft := fun u hu ↦ by simpa using st.hleft u hu
      hlast_no_F := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        simp only [GeometricTree.map_pos, orient2_reflectY, neg_ne_zero]
        exact st.hlast_no_F q₀ hq₀
      hF_no_vert := fun q hq u hEq ↦ by
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        rw [GeometricTree.map_pos] at hEq
        exact st.hF_no_vert q₀ hq₀ u (reflectY.injective hEq)
      B := st.B
      hB_struct := fun p hp ↦ by
        obtain ⟨hne, hl, hnl, hsub⟩ := st.hB_struct p hp
        refine ⟨hne, by simpa using hl, by simpa using hnl, ?_⟩
        rw [hps]; simp only [GeometricTree.map_pos, hseg]; exact Set.image_mono hsub
      hB_xrange := fun p hp ↦ by simpa using st.hB_xrange p hp
      hB_disj := fun p₁ hp₁ p₂ hp₂ hne ↦ by
        simp only [GeometricTree.map_pos, hseg]
        exact Set.disjoint_image_of_injective reflectY.injective
          (st.hB_disj p₁ hp₁ p₂ hp₂ hne)
      hB_leafK := fun p hp ↦ by
        rw [GeometricTree.map_pos]; exact Finset.mem_image_of_mem _ (st.hB_leafK p hp)
      hB_noK := fun p hp z hz hzm ↦ by
        rcases Finset.mem_image.mp hz with ⟨z₀, hz₀, rfl⟩
        simp only [GeometricTree.map_pos, hseg] at hzm
        rcases hzm with ⟨w, hw, hwz⟩
        have hEq := reflectY.injective hwz; subst hEq
        rw [GeometricTree.map_pos]
        exact congrArg reflectY (st.hB_noK p hp w hz₀ hw)
      hB_noncol := fun p hp w hadj hnot ↦ by
        simp only [GeometricTree.map_pos, orient2_reflectY, neg_ne_zero]
        refine st.hB_noncol p hp w (by simpa using hadj) fun hmem ↦ hnot ?_
        simp only [GeometricTree.map_pos, hseg]; exact Set.mem_image_of_mem _ hmem
      hF_only_B := fun q hq hqm ↦ by
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        rw [hps] at hqm
        rcases hqm with ⟨z, hz, hzq⟩
        have hEq := reflectY.injective hzq; subst hEq
        obtain ⟨p, hp, hmem⟩ := st.hF_only_B z hq₀ hz
        refine ⟨p, hp, ?_⟩
        simp only [GeometricTree.map_pos, hopen]
        exact Set.mem_image_of_mem _ hmem }

/-- The reflected scan state's rightmost leaf `vl` sits at `reflectY (st.T.pos st.vl)`. -/
theorem scanState_reflectY_pos_vl {k : ℕ} {hk2 : 2 ≤ k}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} {M_Y : ℝ} {m : ℕ} {hm2 : 2 ≤ m} {hmk : m ≤ k}
    (st : RainbowScanState hk2 K F pts M_Y m hm2 hmk) :
    (scanState_reflectY st).T.pos (scanState_reflectY st).vl = reflectY (st.T.pos st.vl) := by
  simp [scanState_reflectY]

/-- The reflected scan state's neighbor `vl'` sits at `reflectY (st.T.pos st.vl')`. -/
theorem scanState_reflectY_pos_vl' {k : ℕ} {hk2 : 2 ≤ k}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} {M_Y : ℝ} {m : ℕ} {hm2 : 2 ≤ m} {hmk : m ≤ k}
    (st : RainbowScanState hk2 K F pts M_Y m hm2 hmk) :
    (scanState_reflectY st).T.pos (scanState_reflectY st).vl' = reflectY (st.T.pos st.vl') := by
  simp [scanState_reflectY]

private def baseStarGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h rfl⟩

private def baseStarPos (bot p₀ top p₁ : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => bot
  | ⟨1, _⟩ => p₀
  | ⟨2, _⟩ => top
  | ⟨3, _⟩ => p₁

private def baseStarTree (bot p₀ top p₁ : EuclideanSpace ℝ (Fin 2)) : GeometricTree (Fin 4) :=
  ⟨baseStarGraph, baseStarPos bot p₀ top p₁⟩

private def baseStarSegPart : Fin 2 → TreeSegment (Fin 4)
  | ⟨0, _⟩ => ⟨0, 2, {s(0, 1), s(1, 2)}⟩
  | ⟨1, _⟩ => ⟨1, 3, {s(1, 3)}⟩

/-- Base case (`m = 2`) of `RainbowScanState`: a 3-edge noncrossing tree formed by the vertical
barrier `segment ℝ (mkPt x₀ (-M_Y)) (mkPt x₀ M_Y)` through `p₀ := pts 0` plus the segment
`p₀—p₁` (`s = 2`, `totalForkMultiplicity = 1`, `B = ∅`). -/
theorem exists_scanState_base {k : ℕ} (hk2 : 2 ≤ k)
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P) (hdx : DistinctX P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_lo : -M_Y < (pts ⟨0, by omega⟩) 1) (hMY_hi : (pts ⟨0, by omega⟩) 1 < M_Y) :
    Nonempty (RainbowScanState hk2 K F pts M_Y 2 le_rfl hk2) := by
  classical
  set p₀ := pts ⟨0, by omega⟩
  set p₁ := pts ⟨1, by omega⟩
  set x₀ := p₀ 0
  have hx₀_lt : x₀ < p₁ 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  set bot := mkPt x₀ (-M_Y)
  set top := mkPt x₀ M_Y
  have hbot_lt_p0 : bot 1 < p₀ 1 := by simp [bot, hMY_lo]
  have hp0_lt_top : p₀ 1 < top 1 := by simp [top, hMY_hi]
  have hbot_lt_top : bot 1 < top 1 := hbot_lt_p0.trans hp0_lt_top
  set T : GeometricTree (Fin 4) := baseStarTree bot p₀ top p₁
  set M : Fin 2 → TreeSegment (Fin 4) := baseStarSegPart
  have hTpos0 : T.pos 0 = bot := rfl
  have hTpos1 : T.pos 1 = p₀ := rfl
  have hTpos2 : T.pos 2 = top := rfl
  have hTpos3 : T.pos 3 = p₁ := rfl
  have hp0_open : p₀ ∈ openSegment ℝ bot top := by
    have hden : 0 < M_Y - (-M_Y) := by linarith
    have hM_ne : M_Y ≠ 0 := by linarith
    let t := (p₀ 1 - (-M_Y)) / (M_Y - (-M_Y))
    refine ⟨1 - t, t, ?_, div_pos (by linarith) hden, by ring, ?_⟩
    · rw [sub_pos, div_lt_one hden]; linarith
    · apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, top, mkPt_zero, x₀]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, top, mkPt_one, t]
        field_simp [hden.ne', hM_ne]; ring
  have hseg_bt : segment ℝ bot top = segment ℝ bot p₀ ∪ segment ℝ p₀ top :=
    segment_eq_union_of_mem_segment (openSegment_subset_segment ℝ _ _ hp0_open)
  have hpos_inj : Function.Injective T.pos := by
    intro u v hEq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    rcases u with ⟨_ | _ | _ | _ | _, hu⟩ <;> rcases v with ⟨_ | _ | _ | _ | _, hv⟩
    all_goals first
      | rfl
      | omega
      | (exfalso; simp only [T, baseStarTree, baseStarPos, bot, top, mkPt_one] at h1; linarith)
      | (exfalso; simp only [T, baseStarTree, baseStarPos, bot, top, mkPt_zero, x₀] at h0; linarith)
  have hG_tree : T.graph.IsTree := by
    refine ⟨⟨fun u v ↦ ?_⟩, fun u c hc ↦ ?_⟩
    · have hreach : ∀ w : Fin 4, T.graph.Reachable w 1 := fun w ↦ by
        by_cases hw : w = 1
        · rw [hw]
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hw⟩)
      exact (hreach u).trans (hreach v).symm
    · have hno_ne1 : ∀ w : Fin 4, w ≠ 1 → w ∉ c.support := by
        intro w hw hmem
        generalize hc'_eq : c.rotate w hmem = c'
        have hc' : c'.IsCycle := hc'_eq ▸ hc.rotate hmem
        cases c' with
        | nil => exact hc'.ne_nil rfl
        | cons h1 w1 =>
          rename_i v1
          have hv1 : v1 = 1 := by
            rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (hw rfl).elim
            · rfl
          subst hv1
          have hrev_ne : (SimpleGraph.Walk.cons h1 w1).reverse ≠ .nil := by
            intro h; have := SimpleGraph.Walk.length_reverse (SimpleGraph.Walk.cons h1 w1)
            rw [h] at this; simp at this
          cases hrev : (SimpleGraph.Walk.cons h1 w1).reverse with
          | nil => exact (hrev_ne hrev).elim
          | cons hr wr =>
            rename_i z1
            have hz1 : z1 = 1 := by
              rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact (hw rfl).elim
              · rfl
            subst hz1
            cases w1 with
            | nil => exact h1.ne rfl
            | cons h2 w2 =>
              have hrev_e : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w2)).edges.reverse =
                  s(w, 1) :: wr.edges := by
                rw [← SimpleGraph.Walk.edges_reverse, hrev, SimpleGraph.Walk.edges_cons]
              cases htail : (SimpleGraph.Walk.cons h2 w2).edges.reverse with
              | nil => simp at htail
              | cons e0 rest =>
                have hEq : e0 :: (rest ++ [s(w, 1)]) = s(w, 1) :: wr.edges := by
                  rw [← List.cons_append, ← htail, ← List.reverse_cons,
                    ← SimpleGraph.Walk.edges_cons]
                  exact hrev_e
                have he0 : e0 = s(w, 1) := (List.cons.inj hEq).1
                have hin : s(w, 1) ∈ (SimpleGraph.Walk.cons h2 w2).edges :=
                  List.mem_reverse.mp (he0 ▸ htail ▸ List.mem_cons_self)
                have hnd := hc'.edges_nodup
                rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
                exact hnd.1 hin
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h1 w1 =>
        rename_i v1
        by_cases hu : u = 1
        · subst hu
          refine hno_ne1 v1 h1.ne' ?_
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ w1.start_mem_support
        · exact hno_ne1 u hu (SimpleGraph.Walk.start_mem_support _)
  have hnc_pair : ∀ a b : Fin 4, a ≠ 1 → b ≠ 1 → a ≠ b →
      SegmentsNoncrossing (T.pos 1) (T.pos a) (T.pos 1) (T.pos b) := by
    have hseg_bt_nc : SegmentsNoncrossing p₀ bot p₀ top := by
      rw [segmentsNoncrossing_iff]
      intro z ⟨hz1, hz2⟩
      have h1 : z 1 ≤ p₀ 1 := by
        rcases hz1 with ⟨s, t, _, ht, hst, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrel : s * p₀ 1 + t * bot 1 - p₀ 1 = t * (bot 1 - p₀ 1) := by
          linear_combination p₀ 1 * hst
        linarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hbot_lt_p0.le)]
      have h2 : p₀ 1 ≤ z 1 := by
        rcases hz2 with ⟨s, t, _, ht, hst, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrel : s * p₀ 1 + t * top 1 - p₀ 1 = t * (top 1 - p₀ 1) := by
          linear_combination p₀ 1 * hst
        linarith [mul_nonneg ht (sub_nonneg.mpr hp0_lt_top.le)]
      have h0 : z 0 = x₀ := by
        rcases hz1 with ⟨s, t, _, _, hst, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, mkPt_zero, x₀]
        linear_combination p₀ 0 * hst
      have hz_eq : z = p₀ := pt_ext h0 (by linarith)
      subst hz_eq; simp
    have hseg_vert_p1 : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = x₀ →
        SegmentsNoncrossing p₀ w p₀ p₁ := by
      intro w hw0
      rw [segmentsNoncrossing_iff]
      intro z ⟨hz1, hz2⟩
      have h0 : z 0 = x₀ := by
        rcases hz1 with ⟨s, t, _, _, hst, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0, x₀]
        linear_combination p₀ 0 * hst
      rcases hz2 with ⟨s, t, _, _, hst, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      have ht0 : t = 0 := by
        have : t * (p₁ 0 - x₀) = 0 := by linear_combination h0 - x₀ * hst
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hx₀_lt.ne')
      have hs1 : s = 1 := by linarith
      subst ht0; subst hs1; simp
    intro a b ha hb hab
    rcases a with ⟨_ | _ | _ | _ | _, ha_lt⟩ <;> rcases b with ⟨_ | _ | _ | _ | _, hb_lt⟩
    all_goals first
      | exact (hab rfl).elim
      | exact (ha rfl).elim
      | exact (hb rfl).elim
      | omega
      | exact hseg_bt_nc
      | exact hseg_bt_nc.symm
      | exact hseg_vert_p1 bot (mkPt_zero x₀ (-M_Y))
      | exact hseg_vert_p1 top (mkPt_zero x₀ M_Y)
      | exact (hseg_vert_p1 bot (mkPt_zero x₀ (-M_Y))).symm
      | exact (hseg_vert_p1 top (mkPt_zero x₀ M_Y)).symm
  have hnc : T.IsNoncrossing := by
    rw [GeometricTree.isNoncrossing_iff]
    refine ⟨hG_tree, hpos_inj, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ ?_⟩
    rcases h₁ with ⟨rfl, hv₁⟩ | ⟨rfl, hu₁⟩ <;> rcases h₂ with ⟨rfl, hv₂⟩ | ⟨rfl, hu₂⟩
    · exact hnc_pair v₁ v₂ hv₁ hv₂ (fun h ↦ hne (h ▸ rfl))
    · exact (hnc_pair v₁ u₂ hv₁ hu₂ (fun h ↦ hne (by rw [h, Sym2.eq_swap]))).swap_right
    · exact (hnc_pair u₁ v₂ hu₁ hv₂ (fun h ↦ hne (by rw [h, Sym2.eq_swap]))).swap_left
    · exact (hnc_pair u₁ u₂ hu₁ hu₂ (fun h ↦ hne (h ▸ rfl))).swap_left.swap_right
  have hM : IsSegmentPartition T M := by
    rw [isSegmentPartition_iff]
    refine ⟨fun i ↦ ?_, fun e he ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases i with ⟨_ | _ | _, hi⟩
      · refine ⟨show (0 : Fin 4) ≠ 2 by decide, ?_, Set.insert_nonempty _ _, ?_⟩
        · rintro e (rfl | rfl)
          · exact (SimpleGraph.mem_edgeSet ..).mpr (Or.inr ⟨rfl, by decide⟩)
          · exact (SimpleGraph.mem_edgeSet ..).mpr (Or.inl ⟨rfl, by decide⟩)
        · change ⋃ e ∈ ({s(0, 1), s(1, 2)} : Set (Sym2 (Fin 4))), T.sym2Segment e =
            segment ℝ bot top
          rw [Set.biUnion_insert, Set.biUnion_singleton, GeometricTree.sym2Segment_mk,
            GeometricTree.sym2Segment_mk]
          exact hseg_bt.symm
      · refine ⟨show (1 : Fin 4) ≠ 3 by decide, ?_, Set.singleton_nonempty _, ?_⟩
        · rintro e rfl; exact (SimpleGraph.mem_edgeSet ..).mpr (Or.inl ⟨rfl, by decide⟩)
        · change ⋃ e ∈ ({s(1, 3)} : Set (Sym2 (Fin 4))), T.sym2Segment e = segment ℝ p₀ p₁
          rw [Set.biUnion_singleton, GeometricTree.sym2Segment_mk]; rfl
      · omega
    · induction e using Sym2.ind with
      | _ u v =>
        have huv : baseStarGraph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp he
        have huniq_e : ∀ w : Fin 4, w ≠ 1 → ∃! i : Fin 2, s(1, w) ∈ (M i).edges := by
          intro w hw
          rcases w with ⟨_ | _ | _ | _ | _, hw_lt⟩
          · refine ⟨0, by simp [M, baseStarSegPart, Sym2.eq_swap], fun j hj ↦ ?_⟩
            rcases j with ⟨_ | _ | _, hj_lt⟩
            · rfl
            · exfalso; simp [M, baseStarSegPart] at hj
            · omega
          · exact (hw rfl).elim
          · refine ⟨0, by simp [M, baseStarSegPart], fun j hj ↦ ?_⟩
            rcases j with ⟨_ | _ | _, hj_lt⟩
            · rfl
            · exfalso; simp [M, baseStarSegPart] at hj
            · omega
          · refine ⟨1, by simp [M, baseStarSegPart], fun j hj ↦ ?_⟩
            rcases j with ⟨_ | _ | _, hj_lt⟩
            · exfalso; simp [M, baseStarSegPart] at hj
            · rfl
            · omega
          · omega
        rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · exact huniq_e v hv
        · simpa [Sym2.eq_swap] using huniq_e u hu
    · rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
      all_goals first
        | exact (hij rfl).elim
        | omega
        | (change openSegment ℝ bot top ∩ openSegment ℝ p₀ p₁ = ∅
           rw [Set.eq_empty_iff_forall_notMem]
           rintro z ⟨hz1, hz2⟩
           have h0 : z 0 = x₀ := by
             rcases openSegment_subset_segment ℝ _ _ hz1 with ⟨s, t, _, _, hst, rfl⟩
             simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, top, mkPt_zero, x₀]
             linear_combination p₀ 0 * hst
           linarith [(x_lt_of_mem_openSegment hx₀_lt hz2).1])
        | (change openSegment ℝ p₀ p₁ ∩ openSegment ℝ bot top = ∅
           rw [Set.eq_empty_iff_forall_notMem]
           rintro z ⟨hz1, hz2⟩
           have h0 : z 0 = x₀ := by
             rcases openSegment_subset_segment ℝ _ _ hz2 with ⟨s, t, _, _, hst, rfl⟩
             simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, top, mkPt_zero, x₀]
             linear_combination p₀ 0 * hst
           linarith [(x_lt_of_mem_openSegment hx₀_lt hz1).1])
  have htf : totalForkMultiplicity T M ≤ 1 := by
    rw [totalForkMultiplicity_eq_sum, Fin.sum_univ_four]
    have hf0 : forkMultiplicity T M 0 = 0 := forkMultiplicity_eq_zero fun h ↦ by
      rcases (isFork_iff T M 0).mp h with ⟨⟨_ | _ | _, hi_lt⟩, hi, _⟩
      · exact left_not_mem_openSegment (fun hEq ↦ hbot_lt_top.ne (congrArg (· 1) hEq)) hi
      · change bot ∈ openSegment ℝ p₀ p₁ at hi
        have hgt := (x_lt_of_mem_openSegment hx₀_lt hi).1
        simp only [bot, mkPt_zero, x₀] at hgt; linarith
      · omega
    have hf2 : forkMultiplicity T M 2 = 0 := forkMultiplicity_eq_zero fun h ↦ by
      rcases (isFork_iff T M 2).mp h with ⟨⟨_ | _ | _, hi_lt⟩, hi, _⟩
      · exact right_not_mem_openSegment (fun hEq ↦ hbot_lt_top.ne (congrArg (· 1) hEq)) hi
      · change top ∈ openSegment ℝ p₀ p₁ at hi
        have hgt := (x_lt_of_mem_openSegment hx₀_lt hi).1
        simp only [top, mkPt_zero, x₀] at hgt; linarith
      · omega
    have hf3 : forkMultiplicity T M 3 = 0 := forkMultiplicity_eq_zero fun h ↦ by
      rcases (isFork_iff T M 3).mp h with ⟨⟨_ | _ | _, hi_lt⟩, hi, _⟩
      · change p₁ ∈ openSegment ℝ bot top at hi
        rcases openSegment_subset_segment ℝ _ _ hi with ⟨s, t, _, _, hst, hEq⟩
        have h0 := congrArg (· 0) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, top, mkPt_zero, x₀] at h0
        linarith [show s * p₀ 0 + t * p₀ 0 = p₀ 0 by linear_combination p₀ 0 * hst]
      · exact right_not_mem_openSegment (fun hEq ↦ hx₀_lt.ne (congrArg (· 0) hEq)) hi
      · omega
    have hf1_le : forkMultiplicity T M 1 ≤ 1 := by
      have hnot_pos : ¬ HasForkBranchPos T M 0 1 := by
        rw [hasForkBranchPos_iff]
        rintro ⟨⟨_ | _ | _, hj_lt⟩, hj0, hbr⟩
        · exact hj0 rfl
        · rcases hbr with ⟨_, hpos⟩ | ⟨hbad, _⟩
          · change 0 < orient2 bot top p₁ at hpos
            simp only [orient2_eq, bot, top, mkPt_zero, mkPt_one, x₀] at hpos
            have h1 : 0 < (M_Y - -M_Y) * (p₁ 0 - p₀ 0) :=
              mul_pos (by linarith) (sub_pos.mpr hx₀_lt)
            linarith
          · exact (by decide : (1 : Fin 4) ≠ 3) hbad
        · omega
      by_cases hf1 : IsFork T M 1
      · rcases (isFork_iff T M 1).mp hf1 with ⟨⟨_ | _ | _, hi_lt⟩, hi, hbr⟩
        · exact le_of_eq (forkMultiplicity_eq_one hM hi hbr (fun h ↦ hnot_pos h.1))
        · exact (left_not_mem_openSegment (fun hEq ↦ hx₀_lt.ne (congrArg (· 0) hEq)) hi).elim
        · omega
      · exact (forkMultiplicity_eq_zero hf1).symm ▸ Nat.zero_le 1
    omega
  have hps_eq : T.pointSet = segment ℝ bot top ∪ segment ℝ p₀ p₁ := by
    ext z
    simp only [GeometricTree.mem_pointSet_iff, Set.mem_union]
    constructor
    · rintro (⟨⟨_ | _ | _ | _ | _, hu_lt⟩, rfl⟩ | ⟨u, v, huv, hz⟩)
      · exact Or.inl (left_mem_segment ℝ bot top)
      · exact Or.inl (openSegment_subset_segment ℝ _ _ hp0_open)
      · exact Or.inl (right_mem_segment ℝ bot top)
      · exact Or.inr (right_mem_segment ℝ p₀ p₁)
      · omega
      · have hmem_w : ∀ w : Fin 4, w ≠ 1 → z ∈ segment ℝ (T.pos 1) (T.pos w) →
            z ∈ segment ℝ bot top ∨ z ∈ segment ℝ p₀ p₁ := by
          rintro ⟨_ | _ | _ | _ | _, hw_lt⟩ hw hzw
          · exact Or.inl (hseg_bt ▸ Or.inl (segment_symm ℝ bot p₀ ▸ hzw))
          · exact (hw rfl).elim
          · exact Or.inl (hseg_bt ▸ Or.inr hzw)
          · exact Or.inr hzw
          · omega
        rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · exact hmem_w v hv hz
        · exact hmem_w u hu (segment_symm ℝ (T.pos u) (T.pos 1) ▸ hz)
    · rintro (hz | hz)
      · rw [hseg_bt] at hz
        rcases hz with h1 | h2
        · exact Or.inr ⟨0, 1, Or.inr ⟨rfl, by decide⟩, h1⟩
        · exact Or.inr ⟨1, 2, Or.inl ⟨rfl, by decide⟩, h2⟩
      · exact Or.inr ⟨1, 3, Or.inl ⟨rfl, by decide⟩, hz⟩
  have hF_ne_x0 : ∀ q ∈ F, q 0 ≠ x₀ := fun q hq ↦
    hdx.ne_x (hFP hq) (hKP (hpts_K ⟨0, by omega⟩))
      (fun hEq ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨0, by omega⟩) (hEq ▸ hq))
  have hF_no_p01 : ∀ q ∈ F, orient2 p₀ p₁ q ≠ 0 := fun q hq ↦
    orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨0, by omega⟩))
      (hKP (hpts_K ⟨1, by omega⟩)) (hFP hq)
      (fun hEq ↦ hx₀_lt.ne (congrArg (· 0) hEq))
      (fun hEq ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨0, by omega⟩) (hEq ▸ hq))
      (fun hEq ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨1, by omega⟩) (hEq ▸ hq))
  exact ⟨{
    e := 3
    s := 2
    T := T
    M := M
    hnc := hnc
    hM := hM
    hs := by norm_num
    ht := by simpa using htf
    hcov := fun i hi ↦ by
      rw [hps_eq]
      have : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases this with h | h
      · have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this]
        exact Or.inl (openSegment_subset_segment ℝ _ _ hp0_open)
      · have : i = ⟨1, by omega⟩ := Fin.ext h; rw [this]
        exact Or.inr (right_mem_segment ℝ p₀ p₁)
    hbar := fun z hz ↦ hps_eq ▸ Or.inl hz
    vl := 3
    vl' := 1
    hvl_pos := hTpos3
    hadj := Or.inl ⟨rfl, by decide⟩
    hdeg := fun u hu ↦ by
      rcases hu with ⟨rfl, _⟩ | ⟨hbad, _⟩
      · rfl
      · exact ((by decide : (3 : Fin 4) ≠ 1) hbad).elim
    hleft := fun u hu ↦ by
      rcases u with ⟨_ | _ | _ | _ | _, hu_lt⟩
      · simpa [hTpos0, bot, x₀] using hx₀_lt
      · simpa [hTpos1, x₀] using hx₀_lt
      · simpa [hTpos2, top, x₀] using hx₀_lt
      · exact (hu rfl).elim
      · omega
    hlast_no_F := hF_no_p01
    hF_no_vert := fun q hq u hEq ↦ by
      rcases u with ⟨_ | _ | _ | _ | _, hu_lt⟩
      · exact hF_ne_x0 q hq (by simpa [hTpos0, bot] using congrArg (· 0) hEq.symm)
      · exact hF_ne_x0 q hq (by simpa [hTpos1, x₀] using congrArg (· 0) hEq.symm)
      · exact hF_ne_x0 q hq (by simpa [hTpos2, top] using congrArg (· 0) hEq.symm)
      · change p₁ = q at hEq
        exact Finset.disjoint_left.mp hKF (hpts_K ⟨1, by omega⟩) (hEq ▸ hq)
      · omega
    B := ∅
    hB_struct := by simp
    hB_xrange := by simp
    hB_disj := by simp
    hB_leafK := by simp
    hB_noK := by simp
    hB_noncol := by simp
    hF_only_B := fun q hq hqm ↦ by
      rw [hps_eq] at hqm
      rcases hqm with h1 | h2
      · exfalso
        rcases h1 with ⟨s, t, _, _, hst, rfl⟩
        apply hF_ne_x0 _ hq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bot, top, mkPt_zero, x₀]
        linear_combination p₀ 0 * hst
      · exfalso
        exact hF_no_p01 q hq
          (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h2) }⟩

end ScanStateDef

/-! ### Reusable `B`-Preservation Helpers Under Tree Operations -/

section BPreservation

/-- After `T.moveLeaf vl x` along `vl' → vl → x` (with `vl` strictly rightmost, `T.pos vl`
strictly right of every endpoint in `B`, and the line `vl'—vl` avoiding `F`), all `B` and `F`
invariants are preserved on the exact same `B`. -/
theorem moveLeaf_preserve_BF {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {vl vl' : Fin (e + 1)}
    (hnc : T.IsNoncrossing) (hadj : T.graph.Adj vl' vl) (hdeg : ∀ u, T.graph.Adj u vl → u = vl')
    (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (T.pos vl) 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hl_seg : T.pos vl ∈ segment ℝ (T.pos vl') x)
    (hx_gt : (T.pos vl) 0 < x 0)
    (hlast_no_F : ∀ q ∈ F, orient2 (T.pos vl') (T.pos vl) q ≠ 0)
    (hF_no_vert : ∀ q ∈ F, ∀ u, T.pos u ≠ q)
    {B : Finset (Fin (e + 1) × Fin (e + 1))}
    (hB_struct : ∀ p ∈ B, p.1 ≠ p.2 ∧
      (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet)
    (hB_xrange : ∀ p ∈ B, (T.pos p.1) 0 < (T.pos vl) 0 ∧ (T.pos p.2) 0 < (T.pos vl) 0)
    (hB_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
      Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2)))
    (hB_leafK : ∀ p ∈ B, T.pos p.2 ∈ K)
    (hB_noK : ∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2)
    (hB_noncol : ∀ p ∈ B, ∀ w, T.graph.Adj p.1 w →
      T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) → orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0)
    (hF_only_B : ∀ q ∈ F, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2)) :
    let T' := T.moveLeaf vl x
    (∀ q ∈ F, ∀ u, T'.pos u ≠ q) ∧
    (∀ p ∈ B, p.1 ≠ p.2 ∧
      (∃ w, T'.graph.Adj p.2 w ∧ ∀ u, T'.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T'.graph.Adj p.1 w₁ ∧ T'.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T'.pos p.1) (T'.pos p.2) ⊆ T'.pointSet) ∧
    (∀ p ∈ B, (T'.pos p.1) 0 < x 0 ∧ (T'.pos p.2) 0 < x 0) ∧
    (∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
      Disjoint (segment ℝ (T'.pos p₁.1) (T'.pos p₁.2)) (segment ℝ (T'.pos p₂.1) (T'.pos p₂.2))) ∧
    (∀ p ∈ B, T'.pos p.2 ∈ K) ∧
    (∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T'.pos p.1) (T'.pos p.2) → z = T'.pos p.2) ∧
    (∀ p ∈ B, ∀ w, T'.graph.Adj p.1 w → T'.pos w ∉ segment ℝ (T'.pos p.1) (T'.pos p.2) →
      orient2 (T'.pos p.1) (T'.pos p.2) (T'.pos w) ≠ 0) ∧
    (∀ q ∈ F, q ∈ T'.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T'.pos p.1) (T'.pos p.2)) := by
  let T' := T.moveLeaf vl x
  have hmv := GeometricTree.moveLeaf_spec hnc hadj hdeg hleft hl_seg hx_gt
  have hl'_lt : (T.pos vl') 0 < (T.pos vl) 0 := hleft vl' hadj.ne
  have hcol_x : orient2 (T.pos vl') (T.pos vl) x = 0 := by
    have h0 := orient2_eq_zero_of_mem_segment (orient2_self_outer (T.pos vl') x)
      (orient2_self_right (T.pos vl') x) hl_seg
    have : orient2 (T.pos vl') (T.pos vl) x = -orient2 (T.pos vl') x (T.pos vl) := by
      simp only [orient2_eq]; ring
    linarith
  have hB_ne_vl : ∀ p ∈ B, p.1 ≠ vl ∧ p.2 ≠ vl := fun p hp ↦
    ⟨fun h ↦ (hB_xrange p hp).1.ne (congrArg (· 0) (congrArg T.pos h)),
     fun h ↦ (hB_xrange p hp).2.ne (congrArg (· 0) (congrArg T.pos h))⟩
  have hT'_pts : T'.pointSet ⊆ T.pointSet ∪ segment ℝ (T.pos vl') x := by
    intro z hz
    rcases (T'.mem_pointSet_iff z).mp hz with ⟨u, rfl⟩ | ⟨u, v, huv, hseg⟩
    · by_cases hu : u = vl
      · subst hu; exact Or.inr (by simpa [T'] using right_mem_segment ℝ (T.pos vl') x)
      · exact Or.inl (by simpa [T', hu] using T.pos_mem_pointSet u)
    · rw [GeometricTree.moveLeaf_graph] at huv
      by_cases hu : u = vl
      · subst hu
        have hv : v = vl' := hdeg v huv.symm; subst hv
        exact Or.inr (by simpa [T', hadj.ne, segment_symm] using hseg)
      · by_cases hv : v = vl
        · subst hv
          have hu' : u = vl' := hdeg u huv; subst hu'
          exact Or.inr (by simpa [T', hadj.ne] using hseg)
        · exact Or.inl (T.segment_subset_pointSet huv (by simpa [T', hu, hv] using hseg))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq u hEq
    by_cases hu : u = vl
    · subst hu; simp only [GeometricTree.moveLeaf_pos_self] at hEq
      exact hlast_no_F q hq (hEq ▸ hcol_x)
    · exact hF_no_vert q hq u (by simpa [T', hu] using hEq)
  · intro p hp
    obtain ⟨hne, hl, hnl, hsub⟩ := hB_struct p hp
    have hnv := hB_ne_vl p hp
    rw [GeometricTree.moveLeaf_pos_ne _ _ hnv.1, GeometricTree.moveLeaf_pos_ne _ _ hnv.2,
      GeometricTree.moveLeaf_graph]
    exact ⟨hne, hl, hnl, hsub.trans hmv.2.1⟩
  · intro p hp
    have hnv := hB_ne_vl p hp
    rw [GeometricTree.moveLeaf_pos_ne _ _ hnv.1, GeometricTree.moveLeaf_pos_ne _ _ hnv.2]
    exact ⟨(hB_xrange p hp).1.trans hx_gt, (hB_xrange p hp).2.trans hx_gt⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    have h1 := hB_ne_vl p₁ hp₁; have h2 := hB_ne_vl p₂ hp₂
    simp only [GeometricTree.moveLeaf_pos_ne _ _ h1.1, GeometricTree.moveLeaf_pos_ne _ _ h1.2,
      GeometricTree.moveLeaf_pos_ne _ _ h2.1, GeometricTree.moveLeaf_pos_ne _ _ h2.2]
    exact hB_disj p₁ hp₁ p₂ hp₂ hne
  · intro p hp
    rw [GeometricTree.moveLeaf_pos_ne _ _ (hB_ne_vl p hp).2]; exact hB_leafK p hp
  · intro p hp z hz hzm
    have hnv := hB_ne_vl p hp
    simp only [GeometricTree.moveLeaf_pos_ne _ _ hnv.1, GeometricTree.moveLeaf_pos_ne _ _ hnv.2]
      at hzm ⊢
    exact hB_noK p hp z hz hzm
  · intro p hp w hadj_pw hnot
    rw [GeometricTree.moveLeaf_graph] at hadj_pw
    have hnv := hB_ne_vl p hp
    simp only [GeometricTree.moveLeaf_pos_ne _ _ hnv.1, GeometricTree.moveLeaf_pos_ne _ _ hnv.2]
      at hnot ⊢
    by_cases hw : w = vl
    · rw [hw] at hadj_pw hnot ⊢
      have hp1_vl' : p.1 = vl' := hdeg p.1 hadj_pw
      rw [GeometricTree.moveLeaf_pos_self]
      have hne_old : orient2 (T.pos p.1) (T.pos p.2) (T.pos vl) ≠ 0 :=
        hB_noncol p hp vl hadj_pw fun hm ↦ by
          have hlt := seg_x_lt_of_endpoints (hB_xrange p hp).1 (hB_xrange p hp).2 hm
          linarith
      rw [hp1_vl'] at hne_old ⊢
      exact (orient2_ne_zero_of_mem_segment_ne_left hl_seg
        (fun h ↦ hl'_lt.ne' (congrArg (· 0) h))).mp hne_old
    · rw [GeometricTree.moveLeaf_pos_ne _ _ hw] at hnot ⊢
      exact hB_noncol p hp w hadj_pw hnot
  · intro q hq hqm
    rcases hT'_pts hqm with h1 | h2
    · obtain ⟨p, hp, hmem⟩ := hF_only_B q hq h1
      have hnv := hB_ne_vl p hp
      exact ⟨p, hp, by
        simpa [T', GeometricTree.moveLeaf_pos_ne _ _ hnv.1,
          GeometricTree.moveLeaf_pos_ne _ _ hnv.2] using hmem⟩
    · exfalso
      have hq_col : orient2 (T.pos vl') x q = 0 :=
        orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h2
      have hq_vl : orient2 (T.pos vl') (T.pos vl) q = 0 :=
        (orient2_eq_zero_iff_of_collinear (fun h ↦ hl'_lt.ne (congrArg (· 0) h))
          (fun h ↦ (hl'_lt.trans hx_gt).ne (congrArg (· 0) h)) hcol_x).mp hq_col
      exact hlast_no_F q hq hq_vl

/-- After `attachNewSegAtVertex` attaching `attach—q_new` (where `segment ℝ (T.pos attach) q_new`
avoids `F`, `attach` is NOT any leg leaf `p.2` for `p ∈ B`, and if `attach = p.1` then
`orient2 (T.pos p.1) (T.pos p.2) q_new ≠ 0`), all `B` and `F` invariants lift via
`Fin.castSucc` onto `B.image (Prod.map Fin.castSucc Fin.castSucc)`. -/
theorem addLeaf_preserve_BF {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {attach : Fin (e + 1)}
    {q_new : EuclideanSpace ℝ (Fin 2)}
    (hseg_no_F : ∀ q ∈ F, q ∉ segment ℝ (T.pos attach) q_new)
    (hF_no_vert : ∀ q ∈ F, ∀ u, T.pos u ≠ q)
    {B : Finset (Fin (e + 1) × Fin (e + 1))}
    (hB_struct : ∀ p ∈ B, p.1 ≠ p.2 ∧
      (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet)
    (hB_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
      Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2)))
    (hB_leafK : ∀ p ∈ B, T.pos p.2 ∈ K)
    (hB_noK : ∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2)
    (hB_noncol : ∀ p ∈ B, ∀ w, T.graph.Adj p.1 w →
      T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) → orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0)
    (hF_only_B : ∀ q ∈ F, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2))
    (hatt_ne_leaf : ∀ p ∈ B, p.2 ≠ attach)
    (hatt_noncol : ∀ p ∈ B, p.1 = attach → orient2 (T.pos p.1) (T.pos p.2) q_new ≠ 0) :
    let T' := T.addLeaf attach q_new
    let B' := B.image (Prod.map Fin.castSucc Fin.castSucc)
    (∀ q ∈ F, ∀ u, T'.pos u ≠ q) ∧
    (∀ p ∈ B', p.1 ≠ p.2 ∧
      (∃ w, T'.graph.Adj p.2 w ∧ ∀ u, T'.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T'.graph.Adj p.1 w₁ ∧ T'.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T'.pos p.1) (T'.pos p.2) ⊆ T'.pointSet) ∧
    (∀ p₁ ∈ B', ∀ p₂ ∈ B', p₁ ≠ p₂ →
      Disjoint (segment ℝ (T'.pos p₁.1) (T'.pos p₁.2)) (segment ℝ (T'.pos p₂.1) (T'.pos p₂.2))) ∧
    (∀ p ∈ B', T'.pos p.2 ∈ K) ∧
    (∀ p ∈ B', ∀ z ∈ K, z ∈ segment ℝ (T'.pos p.1) (T'.pos p.2) → z = T'.pos p.2) ∧
    (∀ p ∈ B', ∀ w, T'.graph.Adj p.1 w → T'.pos w ∉ segment ℝ (T'.pos p.1) (T'.pos p.2) →
      orient2 (T'.pos p.1) (T'.pos p.2) (T'.pos w) ≠ 0) ∧
    (∀ q ∈ F, q ∈ T'.pointSet → ∃ p ∈ B', q ∈ openSegment ℝ (T'.pos p.1) (T'.pos p.2)) := by
  let T' := T.addLeaf attach q_new
  let B' := B.image (Prod.map Fin.castSucc Fin.castSucc)
  have hpts : T'.pointSet = T.pointSet ∪ segment ℝ (T.pos attach) q_new :=
    GeometricTree.pointSet_addLeaf T attach q_new
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq u
    refine Fin.lastCases ?_ (fun i ↦ by simpa [T'] using hF_no_vert q hq i) u
    simp only [GeometricTree.addLeaf_pos_last]
    intro hEq; exact hseg_no_F q hq (hEq ▸ right_mem_segment ℝ _ _)
  · intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    obtain ⟨hne, ⟨w, hpw, huniq⟩, ⟨w₁, w₂, h1, h2, h12⟩, hsub⟩ := hB_struct p hp
    refine ⟨fun h ↦ hne (Fin.castSucc_injective _ h),
      ⟨w.castSucc, (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨p.2, w, rfl, rfl, hpw⟩),
        fun u' hu' ↦ ?_⟩,
      ⟨w₁.castSucc, w₂.castSucc,
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨p.1, w₁, rfl, rfl, h1⟩),
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨p.1, w₂, rfl, rfl, h2⟩),
        fun h ↦ h12 (Fin.castSucc_injective _ h)⟩,
      by simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc,
           GeometricTree.pointSet_addLeaf]
         exact hsub.trans Set.subset_union_left⟩
    rw [GeometricTree.addLeaf_adj_iff] at hu'
    rcases hu' with ⟨a, b, ha, rfl, hab⟩ | ⟨ha, _⟩ | ⟨hbad, _⟩
    · have hap : a = p.2 := Fin.castSucc_injective _ ha.symm
      subst hap; exact congrArg Fin.castSucc (huniq b hab)
    · exact (hatt_ne_leaf p hp (Fin.castSucc_injective _ ha)).elim
    · exact ((Fin.castSucc_lt_last p.2).ne hbad).elim
  · intro p₁' hp₁' p₂' hp₂' hne
    rcases Finset.mem_image.mp hp₁' with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hp₂' with ⟨p₂, hp₂, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc]
    exact hB_disj p₁ hp₁ p₂ hp₂ (fun h ↦ hne (h ▸ rfl))
  · intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    simpa [T'] using hB_leafK p hp
  · intro p' hp' z hz hzm
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    simpa [T'] using hB_noK p hp z hz (by simpa [T'] using hzm)
  · intro p' hp' w' hadj_pw hnot
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc] at hnot ⊢
    rw [GeometricTree.addLeaf_adj_iff] at hadj_pw
    rcases hadj_pw with ⟨a, b, ha, rfl, hab⟩ | ⟨ha, rfl⟩ | ⟨hbad, _⟩
    · have hap : a = p.1 := Fin.castSucc_injective _ ha.symm
      subst hap
      simp only [GeometricTree.addLeaf_pos_castSucc] at hnot ⊢
      exact hB_noncol p hp b hab hnot
    · simp only [GeometricTree.addLeaf_pos_last]
      exact hatt_noncol p hp (Fin.castSucc_injective _ ha)
    · exact ((Fin.castSucc_lt_last p.1).ne hbad).elim
  · intro q hq hqm
    rw [hpts] at hqm
    rcases hqm with h1 | h2
    · obtain ⟨p, hp, hmem⟩ := hF_only_B q hq h1
      exact ⟨Prod.map Fin.castSucc Fin.castSucc p, Finset.mem_image_of_mem _ hp, by
        simpa [T'] using hmem⟩
    · exact (hseg_no_F q hq h2).elim

/-- After `attachSegAtPoint_full` along a leftward ray `f—q_new` (whose line avoids both `F` and
all leg leaves `T.pos p.2` for `p ∈ B`), all `B` and `F` invariants lift cleanly via `ι`. -/
theorem attachFull_preserve_BF {e e' : ℕ} {T : GeometricTree (Fin (e + 1))}
    {T' : GeometricTree (Fin (e' + 1))} {ι : Fin (e + 1) → Fin (e' + 1)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {f q_new : EuclideanSpace ℝ (Fin 2)}
    (hpts : T'.pointSet = T.pointSet ∪ segment ℝ f q_new)
    (hι_inj : Function.Injective ι)
    (hι_pos : ∀ i, T'.pos (ι i) = T.pos i)
    (hvert_all : ∀ w, T'.pos w = q_new ∨ T'.pos w = f ∨ ∃ i, T'.pos w = T.pos i)
    (hleaf_pres : ∀ (v w : Fin (e + 1)), T.pos v ≠ f →
      T.graph.Adj w v → (∀ u, T.graph.Adj u v → u = w) →
      ∃ w' : Fin (e' + 1), T'.graph.Adj w' (ι v) ∧ (∀ u', T'.graph.Adj u' (ι v) → u' = w') ∧
        T'.pos w' ∈ segment ℝ (T.pos w) (T.pos v) ∧ T'.pos w' ≠ T.pos v)
    (hnl_pres : ∀ (v w₁ w₂ : Fin (e + 1)), T.graph.Adj v w₁ → T.graph.Adj v w₂ → w₁ ≠ w₂ →
      ∃ w₁' w₂' : Fin (e' + 1), T'.graph.Adj (ι v) w₁' ∧ T'.graph.Adj (ι v) w₂' ∧ w₁' ≠ w₂')
    (hnbr_loc : ∀ (v : Fin (e + 1)) (w' : Fin (e' + 1)), T'.graph.Adj (ι v) w' →
      (T.pos v = f ∧ T'.pos w' = q_new) ∨
      ∃ w : Fin (e + 1), T.graph.Adj v w ∧
        T'.pos w' ∈ segment ℝ (T.pos v) (T.pos w) ∧ T'.pos w' ≠ T.pos v)
    (hseg_no_F : ∀ q ∈ F, q ∉ segment ℝ f q_new)
    (hF_no_vert : ∀ q ∈ F, ∀ u, T.pos u ≠ q)
    {B : Finset (Fin (e + 1) × Fin (e + 1))}
    (hB_struct : ∀ p ∈ B, p.1 ≠ p.2 ∧
      (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet)
    (hB_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
      Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2)))
    (hB_leafK : ∀ p ∈ B, T.pos p.2 ∈ K)
    (hB_noK : ∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2)
    (hB_noncol : ∀ p ∈ B, ∀ w, T.graph.Adj p.1 w →
      T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) → orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0)
    (hF_only_B : ∀ q ∈ F, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2))
    (hray_no_leaf : ∀ p ∈ B, T.pos p.2 ≠ f ∧
      (T.pos p.1 = f → orient2 (T.pos p.1) (T.pos p.2) q_new ≠ 0)) :
    let B' := B.image (Prod.map ι ι)
    (∀ q ∈ F, ∀ u, T'.pos u ≠ q) ∧
    (∀ p ∈ B', p.1 ≠ p.2 ∧
      (∃ w, T'.graph.Adj p.2 w ∧ ∀ u, T'.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T'.graph.Adj p.1 w₁ ∧ T'.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T'.pos p.1) (T'.pos p.2) ⊆ T'.pointSet) ∧
    (∀ p₁ ∈ B', ∀ p₂ ∈ B', p₁ ≠ p₂ →
      Disjoint (segment ℝ (T'.pos p₁.1) (T'.pos p₁.2)) (segment ℝ (T'.pos p₂.1) (T'.pos p₂.2))) ∧
    (∀ p ∈ B', T'.pos p.2 ∈ K) ∧
    (∀ p ∈ B', ∀ z ∈ K, z ∈ segment ℝ (T'.pos p.1) (T'.pos p.2) → z = T'.pos p.2) ∧
    (∀ p ∈ B', ∀ w, T'.graph.Adj p.1 w → T'.pos w ∉ segment ℝ (T'.pos p.1) (T'.pos p.2) →
      orient2 (T'.pos p.1) (T'.pos p.2) (T'.pos w) ≠ 0) ∧
    (∀ q ∈ F, q ∈ T'.pointSet → ∃ p ∈ B', q ∈ openSegment ℝ (T'.pos p.1) (T'.pos p.2)) := by
  classical
  let B' := B.image (Prod.map ι ι)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq u hEq
    rcases hvert_all u with h1 | h2 | ⟨i, hi⟩
    · exact hseg_no_F q hq ((h1.symm.trans hEq) ▸ right_mem_segment ℝ _ _)
    · exact hseg_no_F q hq ((h2.symm.trans hEq) ▸ left_mem_segment ℝ _ _)
    · exact hF_no_vert q hq i (hi.symm.trans hEq)
  · intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    obtain ⟨hne, ⟨w, hpw, huniq⟩, ⟨w₁, w₂, h1, h2, h12⟩, hsub⟩ := hB_struct p hp
    obtain ⟨w', hw', huniq', _, _⟩ :=
      hleaf_pres p.2 w (hray_no_leaf p hp).1 hpw.symm (fun u hu ↦ huniq u hu.symm)
    obtain ⟨w₁', w₂', h1', h2', h12'⟩ := hnl_pres p.1 w₁ w₂ h1 h2 h12
    refine ⟨fun h ↦ hne (hι_inj h),
      ⟨w', hw'.symm, fun u hu ↦ huniq' u hu.symm⟩,
      ⟨w₁', w₂', h1', h2', h12'⟩, ?_⟩
    simp only [Prod.map_fst, Prod.map_snd, hι_pos, hpts]
    exact hsub.trans Set.subset_union_left
  · intro p₁' hp₁' p₂' hp₂' hne
    rcases Finset.mem_image.mp hp₁' with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hp₂' with ⟨p₂, hp₂, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hι_pos]
    exact hB_disj p₁ hp₁ p₂ hp₂ (fun h ↦ hne (h ▸ rfl))
  · intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    simpa [hι_pos] using hB_leafK p hp
  · intro p' hp' z hz hzm
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    simpa [hι_pos] using hB_noK p hp z hz (by simpa [hι_pos] using hzm)
  · intro p' hp' w' hadj_pw hnot
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hι_pos] at hnot ⊢
    rcases hnbr_loc p.1 w' hadj_pw with ⟨hf1, hq1⟩ | ⟨w, hadj_w, hseg_w, hne_w⟩
    · rw [hq1]; exact (hray_no_leaf p hp).2 hf1
    · have hw_not : T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) := fun hw_in ↦
        hnot ((convex_segment (T.pos p.1) (T.pos p.2)).segment_subset
          (left_mem_segment ℝ _ _) hw_in hseg_w)
      exact (orient2_ne_zero_of_mem_segment_ne_left hseg_w hne_w).mpr
        (hB_noncol p hp w hadj_w hw_not)
  · intro q hq hqm
    rw [hpts] at hqm
    rcases hqm with h1 | h2
    · obtain ⟨p, hp, hmem⟩ := hF_only_B q hq h1
      exact ⟨Prod.map ι ι p, Finset.mem_image_of_mem _ hp, by simpa [hι_pos] using hmem⟩
    · exact (hseg_no_F q hq h2).elim

end BPreservation

end Papers.arxiv_2303_04350

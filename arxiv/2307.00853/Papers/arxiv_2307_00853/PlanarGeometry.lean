module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Geometry, Line Potential, Splitting Lemma, and Convex Ordering

Foundational planar geometry and flip-game lemmas for `arXiv:2307.00853`:
* algebraic orientation identities (`orient_cramer`, `orient_bary_sum`, `orient_plucker`,
  `orient_affine_comb`) and general-position non-collinearity;
* planar lines (`lineThrough`, normal-vector representation `IsLine.exists_normal`), line-segment
  crossing characterization, and **Lemma 1.1** (`lem:lambda`: monotonicity of `linePotential`);
* segment crossing intersection parameters, convex quadrilateral geometry, the universal
  quad-diagonal lemma (`properCross_quad_diag`), and the Golden Geometric Lemma
  (`ProperCross.cross_diag_of_cross_side`);
* **Lemma 1.2** (`lem:split`: independent-subset splitting for `UntangleR`, `UntangleI`,
  `UntangleRI`, line-potential-zero splitting, and uncrossable-segment removal);
* counterclockwise cyclic ordering of finite sets in convex position (`exists_convex_ccw_order`),
  convex hull separation and interiority lemmas, and the lower bound `n / 2 ≤ d n` for any
  `IsConvexUntangleBoundR d`.

## Main results

* `Papers.arxiv_2307_00853.linePotential_le_of_flipStep` (Lemma 1.1 / `lem:lambda`)
* `Papers.arxiv_2307_00853.untangleR_add_of_indep` (Lemma 1.2 / `lem:split`, R)
* `Papers.arxiv_2307_00853.untangleI_add_of_indep` (Lemma 1.2 / `lem:split`, I)
* `Papers.arxiv_2307_00853.untangleRI_add_of_indep` (Lemma 1.2 / `lem:split`, RI)
* `Papers.arxiv_2307_00853.exists_convex_ccw_order`
* `Papers.arxiv_2307_00853.half_le_of_isConvexUntangleBoundR`
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### Algebraic Orientation Identities -/

/-- Affine combination linearity of `orient` in its third argument. -/
theorem orient_affine_comb (a b p q : Point) (t : ℝ) :
    orient a b ((1 - t) • p + t • q) = (1 - t) * orient a b p + t * orient a b q := by
  simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- General linear combination identity for `orient` in its third argument when weights sum to `1`.
-/
theorem orient_comb₂ (a b p q : Point) {α β : ℝ} (hsum : α + β = 1) :
    orient a b (α • p + β • q) = α * orient a b p + β * orient a b q := by
  have hβ : β = 1 - α := by linarith
  subst hβ
  have : α • p + (1 - α) • q = (1 - (1 - α)) • p + (1 - α) • q := by
    congr 1; simp
  rw [this, orient_affine_comb]
  ring

/-- Barycentric area sum identity in `ℝ²`. -/
theorem orient_bary_sum (a b c p : Point) :
    orient p b c + orient a p c + orient a b p = orient a b c := by
  simp only [orient_eq]; ring

/-- Coordinatewise Cramer identity expressing `orient a b c • p` in barycentric coordinates of
`a, b, c`. -/
theorem orient_cramer (a b c p : Point) :
    orient a b c • p =
      orient p b c • a + orient a p c • b + orient a b p • c := by
  ext i
  fin_cases i <;>
    simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] <;> ring

/-- 2D Plücker / Grassmann identity for `orient`. -/
theorem orient_plucker (a b c d e : Point) :
    orient a b c * orient a d e - orient a b d * orient a c e +
      orient a b e * orient a c d = 0 := by
  simp only [orient_eq]; ring

/-- Diagonal difference identity for four planar points. -/
theorem orient_sub_eq (a b c d : Point) :
    orient a b c - orient a b d = orient c d b - orient c d a := by
  simp only [orient_eq]; ring

/-- Normal vector orthogonal to `b - a` whose inner product computes `orient a b`. -/
def edgeNormal (a b : Point) : Point :=
  WithLp.toLp 2 ![-(b 1 - a 1), b 0 - a 0]

/-- Coordinate evaluation of `edgeNormal`. -/
theorem inner_edgeNormal (a b x : Point) :
    inner ℝ (edgeNormal a b) x - inner ℝ (edgeNormal a b) a = orient a b x := by
  simp only [edgeNormal, orient_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `edgeNormal a b` is nonzero iff `a ≠ b`. -/
theorem edgeNormal_ne_zero {a b : Point} (hab : a ≠ b) : edgeNormal a b ≠ 0 := by
  intro h
  apply hab
  ext i
  have h0 : (edgeNormal a b) 0 = 0 := by rw [h]; rfl
  have h1 : (edgeNormal a b) 1 = 0 := by rw [h]; rfl
  simp only [edgeNormal, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith

/-- Any three distinct points of a set in affine general position in `ℝ²` have nonzero orientation.
-/
theorem orient_ne_zero_of_inAffineGeneralPosition {P : Set Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition P)
    {a b c : Point} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient a b c ≠ 0 := by
  intro h0
  have hall := (EuclideanSpace.inAffineGeneralPosition_iff_forall_inner P).mp hgen
    (edgeNormal a b) (edgeNormal_ne_zero hab) (inner ℝ (edgeNormal a b) a) {a, b, c}
  have hsub : ({a, b, c} : Set Point) ⊆ P := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hinner : ∀ x ∈ ({a, b, c} : Finset Point),
      inner ℝ (edgeNormal a b) x = inner ℝ (edgeNormal a b) a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hdiff := inner_edgeNormal a b x
    rcases hx with rfl | rfl | rfl
    · rfl
    · rw [orient_self_right] at hdiff; linarith
    · rw [h0] at hdiff; linarith
  have hcard : ({a, b, c} : Finset Point).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have hle := hall (by simpa using hsub) hinner
  omega

/-- If `orient a b c ≠ 0`, then `a, b, c` are pairwise distinct. -/
theorem distinct_of_orient_ne_zero {a b c : Point} (h : orient a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact h (orient_self_fst _ _)
  · rintro rfl; exact h (orient_self_left _ _)
  · rintro rfl; exact h (orient_self_right _ _)

/-- Expressing a point in the convex hull of a triangle via non-negative barycentric orientations.
-/
theorem mem_convexHull_triple_of_orient_nonneg {a b c p : Point}
    (habc : 0 < orient a b c)
    (h1 : 0 ≤ orient p b c) (h2 : 0 ≤ orient a p c) (h3 : 0 ≤ orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set Point) := by
  set D := orient a b c
  have hD : 0 < D := habc
  have hw1 : 0 ≤ orient p b c / D := div_nonneg h1 hD.le
  have hw2 : 0 ≤ orient a p c / D := div_nonneg h2 hD.le
  have hw3 : 0 ≤ orient a b p / D := div_nonneg h3 hD.le
  have hsum : orient p b c / D + orient a p c / D + orient a b p / D = 1 := by
    have hb := orient_bary_sum a b c p
    field_simp [hD.ne']
    linarith
  have hp : p = (orient p b c / D) • a + (orient a p c / D) • b + (orient a b p / D) • c := by
    have hc := orient_cramer a b c p
    ext i
    have hci := congrArg (fun x : Point ↦ x i) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci ⊢
    field_simp [hD.ne']
    linarith
  rw [hp]
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({a, b, c} : Set Point)
  by_cases h12 : orient p b c / D + orient a p c / D = 0
  · have h01 : orient p b c / D = 0 := by linarith
    have h02 : orient a p c / D = 0 := by linarith
    have h03 : orient a b p / D = 1 := by linarith
    rw [h01, h02, h03]; simpa using hc
  · set s := orient p b c / D + orient a p c / D
    have hs : 0 < s := lt_of_le_of_ne (add_nonneg hw1 hw2) (Ne.symm h12)
    have hab_mem : ((orient p b c / D) / s) • a + ((orient a p c / D) / s) • b ∈
        convexHull ℝ ({a, b, c} : Set Point) :=
      hconv ha hb (div_nonneg hw1 hs.le) (div_nonneg hw2 hs.le)
        (by rw [← add_div, div_self hs.ne'])
    have hcomb := hconv hab_mem hc hs.le hw3 (by linarith)
    convert hcomb using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne',
      mul_div_cancel₀ _ hs.ne']

/-- A strictly positive barycentric combination of three non-collinear points lies in the interior
of their convex hull. -/
theorem mem_interior_convexHull_triple_of_orient_pos {a b c p : Point}
    (habc : 0 < orient a b c)
    (h1 : 0 < orient p b c) (h2 : 0 < orient a p c) (h3 : 0 < orient a b p) :
    p ∈ interior (convexHull ℝ ({a, b, c} : Set Point)) := by
  have hf1 : Continuous (fun x : Point ↦ orient x b c) := by
    have : (fun x : Point ↦ orient x b c) =
        fun x ↦ (b 0 - x 0) * (c 1 - x 1) - (b 1 - x 1) * (c 0 - x 0) := by
      ext x; exact orient_eq x b c
    rw [this]; fun_prop
  have hf2 : Continuous (fun x : Point ↦ orient a x c) := by
    have : (fun x : Point ↦ orient a x c) =
        fun x ↦ (x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0) := by
      ext x; exact orient_eq a x c
    rw [this]; fun_prop
  have hf3 : Continuous (fun x : Point ↦ orient a b x) := by
    have : (fun x : Point ↦ orient a b x) =
        fun x ↦ (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) := by
      ext x; exact orient_eq a b x
    rw [this]; fun_prop
  let U : Set Point :=
    {x | 0 < orient x b c} ∩ {x | 0 < orient a x c} ∩ {x | 0 < orient a b x}
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const hf1).inter (isOpen_lt continuous_const hf2)).inter
      (isOpen_lt continuous_const hf3)
  have hpU : p ∈ U := ⟨⟨h1, h2⟩, h3⟩
  have hU_sub : U ⊆ convexHull ℝ ({a, b, c} : Set Point) := fun x hx ↦
    mem_convexHull_triple_of_orient_nonneg habc hx.1.1.le hx.1.2.le hx.2.le
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hpU⟩

/-! ### Segment Intersection Parameters and Quadrilateral Geometry -/

/-- A proper crossing `ProperCross a b c d` yields unique interior parameters `t, u ∈ (0, 1)`
giving the crossing point `(1 - t) • a + t • b = (1 - u) • c + u • d`. -/
theorem ProperCross.exists_inter_params {a b c d : Point} (h : ProperCross a b c d) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - t) • a + t • b = (1 - u) • c + u • d := by
  rcases properCross_iff.mp h with ⟨h1, h2⟩
  have hda : orient c d a ≠ 0 := by intro h0; rw [h0, zero_mul] at h2; exact lt_irrefl 0 h2
  have hdb : orient c d b ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; exact lt_irrefl 0 h2
  have hac : orient a b c ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact lt_irrefl 0 h1
  have had : orient a b d ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
  have hdenom1 : orient c d a - orient c d b ≠ 0 := by
    intro h0
    have heq : orient c d a = orient c d b := sub_eq_zero.mp h0
    rw [heq] at h2
    nlinarith [sq_nonneg (orient c d b)]
  have hdenom2 : orient a b c - orient a b d ≠ 0 := by
    intro h0
    have heq : orient a b c = orient a b d := sub_eq_zero.mp h0
    rw [heq] at h1
    nlinarith [sq_nonneg (orient a b d)]
  refine ⟨orient c d a / (orient c d a - orient c d b),
    orient a b c / (orient a b c - orient a b d), ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pos_iff]
    rcases lt_or_gt_of_ne hda with hneg | hpos
    · right; exact ⟨hneg, by nlinarith⟩
    · left; exact ⟨hpos, by nlinarith⟩
  · rcases lt_or_gt_of_ne hda with hneg | hpos
    · have hden : 0 < orient c d b - orient c d a := by nlinarith
      have hrew : orient c d a / (orient c d a - orient c d b) =
          (-orient c d a) / (orient c d b - orient c d a) := by
        field_simp [hdenom1, hden.ne']; ring
      rw [hrew, div_lt_one hden]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  · rw [div_pos_iff]
    rcases lt_or_gt_of_ne hac with hneg | hpos
    · right; exact ⟨hneg, by nlinarith⟩
    · left; exact ⟨hpos, by nlinarith⟩
  · rcases lt_or_gt_of_ne hac with hneg | hpos
    · have hden : 0 < orient a b d - orient a b c := by nlinarith
      have hrew : orient a b c / (orient a b c - orient a b d) =
          (-orient a b c) / (orient a b d - orient a b c) := by
        field_simp [hdenom2, hden.ne']; ring
      rw [hrew, div_lt_one hden]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  · ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hrel : orient a b c - orient a b d = -(orient c d a - orient c d b) := by
      have := orient_sub_eq a b c d; linarith
    have hc := congrArg (fun x : Point ↦ x i) (orient_cramer a b c d)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
    have hdbc : orient d b c = orient c d b := by simp only [orient_eq]; ring
    have hadc : orient a d c = -orient c d a := by simp only [orient_eq]; ring
    rw [hdbc, hadc] at hc
    field_simp [hdenom1, hdenom2]
    linear_combination -(orient c d a - orient c d b) * hc +
      (-orient c d b * a i + orient c d a * b i) * hrel

/-- Converse: an interior intersection point between `[a, b]` and `[c, d]` together with
non-collinearity `orient a b c ≠ 0` implies `ProperCross a b c d`. -/
theorem properCross_of_inter_params {a b c d : Point} {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (heq : (1 - t) • a + t • b = (1 - u) • c + u • d)
    (hnc : orient a b c ≠ 0) :
    ProperCross a b c d := by
  have h01 : orient a b ((1 - u) • c + u • d) = 0 := by
    rw [← heq, orient_affine_comb, orient_self_left, orient_self_right]; ring
  rw [orient_affine_comb] at h01
  have h1 : orient a b c * orient a b d < 0 := by
    have hd : orient a b d = -((1 - u) / u) * orient a b c := by
      field_simp [hu0.ne']; linarith
    rw [hd]
    have hpos : 0 < (1 - u) / u := div_pos (by linarith) hu0
    nlinarith [sq_pos_of_ne_zero hnc]
  have h02 : orient c d ((1 - t) • a + t • b) = 0 := by
    rw [heq, orient_affine_comb, orient_self_left, orient_self_right]; ring
  rw [orient_affine_comb] at h02
  have hdiff : orient c d b - orient c d a ≠ 0 := by
    rw [← orient_sub_eq]
    intro hzero
    have heq' : orient a b c = orient a b d := sub_eq_zero.mp hzero
    rw [heq'] at h1
    nlinarith [sq_nonneg (orient a b d)]
  have hda : orient c d a ≠ 0 := by
    intro h0
    rw [h0] at h02
    have hdb : orient c d b = 0 := by nlinarith
    exact hdiff (by linarith)
  have h2 : orient c d a * orient c d b < 0 := by
    have hb : orient c d b = -((1 - t) / t) * orient c d a := by
      field_simp [ht0.ne']; linarith
    rw [hb]
    have hpos : 0 < (1 - t) / t := div_pos (by linarith) ht0
    nlinarith [sq_pos_of_ne_zero hda]
  exact properCross_iff.mpr ⟨h1, h2⟩

/-- When `ProperCross a b c d` and `0 < orient a b c`, all four boundary orientations of the
convex quadrilateral `(a, d, b, c)` are strictly positive. -/
theorem ProperCross.quad_orients_of_pos {a b c d : Point}
    (h : ProperCross a b c d) (hpos : 0 < orient a b c) :
    orient a b d < 0 ∧ orient c d a < 0 ∧ 0 < orient c d b := by
  have h1 : orient a b d < 0 := by nlinarith [h.left_lt]
  have hsub := orient_sub_eq a b c d
  have hpos_diff : 0 < orient c d b - orient c d a := by linarith
  have h2 := h.right_lt
  refine ⟨h1, ?_, ?_⟩ <;> nlinarith

/-- The crossing point of two properly crossing segments lies in
`interior (convexHull ℝ {a, b, c, d})`. -/
theorem ProperCross.inter_mem_interior_convexHull {a b c d : Point} (h : ProperCross a b c d) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - t) • a + t • b = (1 - u) • c + u • d ∧
      (1 - t) • a + t • b ∈ interior (convexHull ℝ ({a, b, c, d} : Set Point)) := by
  obtain ⟨t, u, ht0, ht1, hu0, hu1, heq⟩ := h.exists_inter_params
  refine ⟨t, u, ht0, ht1, hu0, hu1, heq, ?_⟩
  set x := (1 - t) • a + t • b
  rcases lt_or_gt_of_ne (show orient a b c ≠ 0 from fun h0 ↦ by
      have := h.left_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this) with hneg | hpos
  · have h' : ProperCross a b d c := h.swap_right
    have hpos' : 0 < orient a b d := by nlinarith [h.left_lt]
    obtain ⟨_, h1, h2⟩ := h'.quad_orients_of_pos hpos'
    have hcda : 0 < orient c d a := by rw [orient_swap_left] at h1; linarith
    have hcdb : orient c d b < 0 := by rw [orient_swap_left] at h2; linarith
    have hopen : IsOpen ({y : Point | 0 < orient a c y} ∩ {y | 0 < orient c b y} ∩
        {y | 0 < orient b d y} ∩ {y | 0 < orient d a y}) := by
      have hc : ∀ p q : Point, Continuous (fun y : Point ↦ orient p q y) := fun p q ↦ by
        have : (fun y : Point ↦ orient p q y) =
            fun y ↦ (q 0 - p 0) * (y 1 - p 1) - (q 1 - p 1) * (y 0 - p 0) := by
          ext y; exact orient_eq p q y
        rw [this]; fun_prop
      exact (((isOpen_lt continuous_const (hc a c)).inter
        (isOpen_lt continuous_const (hc c b))).inter
        (isOpen_lt continuous_const (hc b d))).inter
        (isOpen_lt continuous_const (hc d a))
    refine mem_interior.mpr ⟨_, ?_, hopen, ?_⟩
    · intro y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩
      change 0 < orient a c y at hy1
      change 0 < orient c b y at hy2
      change 0 < orient b d y at hy3
      change 0 < orient d a y at hy4
      rcases le_or_gt 0 (orient a b y) with haby | haby
      · have hmem := mem_convexHull_triple_of_orient_nonneg (a := a) (b := b) (c := d)
          hpos' (by have : orient y b d = orient b d y := by simp only [orient_eq]; ring
                    linarith)
          (by have : orient a y d = orient d a y := by simp only [orient_eq]; ring
              linarith) haby
        exact convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz ⊢; rcases hz with rfl | rfl | rfl <;> tauto) hmem
      · have hmem := mem_convexHull_triple_of_orient_nonneg (a := a) (b := c) (c := b)
          (by rw [orient_swap_right]; linarith)
          (by have : orient y c b = orient c b y := by simp only [orient_eq]; ring
              linarith)
          (by have : orient a y b = -orient a b y := by simp only [orient_eq]; ring
              linarith) hy1.le
        exact convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz ⊢; rcases hz with rfl | rfl | rfl <;> tauto) hmem
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change 0 < orient a c x
        rw [heq, orient_affine_comb, orient_self_right, mul_zero, zero_add]
        have : orient a c d = orient c d a := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos hu0 hcda
      · change 0 < orient c b x
        rw [orient_affine_comb, orient_self_right, mul_zero, add_zero]
        have : orient c b a = -orient a b c := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos (by linarith) (by linarith)
      · change 0 < orient b d x
        rw [heq, orient_affine_comb, orient_self_right, mul_zero, add_zero]
        have : orient b d c = -orient c d b := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos (by linarith) (by linarith)
      · change 0 < orient d a x
        rw [orient_affine_comb, orient_self_right, mul_zero, zero_add]
        have : orient d a b = orient a b d := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos ht0 hpos'
  · obtain ⟨habd, hcda, hcdb⟩ := h.quad_orients_of_pos hpos
    have hopen : IsOpen ({y : Point | 0 < orient a d y} ∩ {y | 0 < orient d b y} ∩
        {y | 0 < orient b c y} ∩ {y | 0 < orient c a y}) := by
      have hc : ∀ p q : Point, Continuous (fun y : Point ↦ orient p q y) := fun p q ↦ by
        have : (fun y : Point ↦ orient p q y) =
            fun y ↦ (q 0 - p 0) * (y 1 - p 1) - (q 1 - p 1) * (y 0 - p 0) := by
          ext y; exact orient_eq p q y
        rw [this]; fun_prop
      exact (((isOpen_lt continuous_const (hc a d)).inter
        (isOpen_lt continuous_const (hc d b))).inter
        (isOpen_lt continuous_const (hc b c))).inter
        (isOpen_lt continuous_const (hc c a))
    refine mem_interior.mpr ⟨_, ?_, hopen, ?_⟩
    · intro y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩
      change 0 < orient a d y at hy1
      change 0 < orient d b y at hy2
      change 0 < orient b c y at hy3
      change 0 < orient c a y at hy4
      rcases le_or_gt 0 (orient a b y) with haby | haby
      · have hmem := mem_convexHull_triple_of_orient_nonneg (a := a) (b := b) (c := c)
          hpos (by have : orient y b c = orient b c y := by simp only [orient_eq]; ring
                   linarith)
          (by have : orient a y c = orient c a y := by simp only [orient_eq]; ring
              linarith) haby
        exact convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz ⊢; rcases hz with rfl | rfl | rfl <;> tauto) hmem
      · have hmem := mem_convexHull_triple_of_orient_nonneg (a := a) (b := d) (c := b)
          (by rw [orient_swap_right]; linarith)
          (by have : orient y d b = orient d b y := by simp only [orient_eq]; ring
              linarith)
          (by have : orient a y b = -orient a b y := by simp only [orient_eq]; ring
              linarith) hy1.le
        exact convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz ⊢; rcases hz with rfl | rfl | rfl <;> tauto) hmem
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change 0 < orient a d x
        rw [heq, orient_affine_comb, orient_self_right, mul_zero, add_zero]
        have : orient a d c = -orient c d a := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos (by linarith) (by linarith)
      · change 0 < orient d b x
        rw [orient_affine_comb, orient_self_right, mul_zero, add_zero]
        have : orient d b a = -orient a b d := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos (by linarith) (by linarith)
      · change 0 < orient b c x
        rw [heq, orient_affine_comb, orient_self_right, mul_zero, zero_add]
        have : orient b c d = orient c d b := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos hu0 hcdb
      · change 0 < orient c a x
        rw [orient_affine_comb, orient_self_right, mul_zero, zero_add]
        have : orient c a b = orient a b c := by simp only [orient_eq]; ring
        rw [this]; exact mul_pos ht0 hpos

/-- Opposite sides of a crossing pair's convex quadrilateral never cross each other. -/
theorem ProperCross.not_properCross_sides_left {a b c d : Point} (h : ProperCross a b c d) :
    ¬ ProperCross a c b d := by
  intro hside
  rcases lt_or_gt_of_ne (show orient a b c ≠ 0 from fun h0 ↦ by
      have := h.left_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this) with hneg | hpos
  · have h' : ProperCross a b d c := h.swap_right
    have hpos' : 0 < orient a b d := by nlinarith [h.left_lt]
    obtain ⟨_, h1, _⟩ := h'.quad_orients_of_pos hpos'
    have hcb : 0 < orient a c b := by rw [orient_swap_right]; linarith
    have hcd : 0 < orient a c d := by
      have : orient a c d = -orient d c a := by simp only [orient_eq]; ring
      linarith
    nlinarith [hside.left_lt]
  · obtain ⟨_, hcda, _⟩ := h.quad_orients_of_pos hpos
    have hcb : orient a c b < 0 := by rw [orient_swap_right]; linarith
    have hcd : orient a c d < 0 := by
      have : orient a c d = orient c d a := by simp only [orient_eq]; ring
      linarith
    nlinarith [hside.left_lt]

/-- The other pair of opposite sides of a crossing pair's convex quadrilateral also never crosses.
-/
theorem ProperCross.not_properCross_sides_right {a b c d : Point} (h : ProperCross a b c d) :
    ¬ ProperCross a d b c :=
  h.swap_right.not_properCross_sides_left

/-- The two inserted segments of any flip never cross each other. -/
theorem IsFlipOutcome.not_segCross_out {s₁ s₂ t₁ t₂ : Sym2 Point}
    (h : IsFlipOutcome s₁ s₂ t₁ t₂) : ¬ SegCross t₁ t₂ := by
  rcases isFlipOutcome_iff.mp h with ⟨hcr, a, b, c, d, rfl, rfl, hout⟩
  have hcr' : ProperCross a b c d := (segCross_mk ..).mp hcr
  rcases hout with h1 | h2
  · have hmem₁ : t₁ ∈ ({s(a, c), s(b, d)} : Multiset (Sym2 Point)) := by rw [← h1]; simp
    have hmem₂ : t₂ ∈ ({s(a, c), s(b, d)} : Multiset (Sym2 Point)) := by rw [← h1]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem₁ hmem₂
    rcases hmem₁ with rfl | rfl <;> rcases hmem₂ with rfl | rfl
    · exact not_segCross_self _
    · exact fun hc ↦ hcr'.not_properCross_sides_left ((segCross_mk ..).mp hc)
    · exact fun hc ↦ hcr'.not_properCross_sides_left ((segCross_mk ..).mp hc.symm)
    · exact not_segCross_self _
  · have hmem₁ : t₁ ∈ ({s(a, d), s(b, c)} : Multiset (Sym2 Point)) := by rw [← h2]; simp
    have hmem₂ : t₂ ∈ ({s(a, d), s(b, c)} : Multiset (Sym2 Point)) := by rw [← h2]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem₁ hmem₂
    rcases hmem₁ with rfl | rfl <;> rcases hmem₂ with rfl | rfl
    · exact not_segCross_self _
    · exact fun hc ↦ hcr'.not_properCross_sides_right ((segCross_mk ..).mp hc)
    · exact fun hc ↦ hcr'.not_properCross_sides_right ((segCross_mk ..).mp hc.symm)
    · exact not_segCross_self _

/-- **Universal Quad-Diagonal Identity**: if `qp₁` crosses `p₂p₃` and `qr` crosses `p₁p₂`, then
`qr` also crosses `p₂p₃`. Holds unconditionally for `q` anywhere in `ℝ²`. -/
theorem properCross_quad_diag {q p₁ p₂ p₃ r : Point}
    (h1 : ProperCross q p₁ p₂ p₃) (h2 : ProperCross q r p₁ p₂) :
    ProperCross q r p₂ p₃ := by
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hx⟩ := h1.exists_inter_params
  obtain ⟨α, β, hα0, hα1, hβ0, hβ1, hy⟩ := h2.exists_inter_params
  set D := (1 - β) + t * β
  have hD : 0 < D := by nlinarith
  set τ := t * α / D
  set υ := (1 - β) * u / D
  have hτ0 : 0 < τ := div_pos (mul_pos ht0 hα0) hD
  have hτ1 : τ < 1 := by
    rw [div_lt_one hD]
    nlinarith
  have hυ0 : 0 < υ := div_pos (mul_pos (by linarith) hu0) hD
  have hυ1 : υ < 1 := by
    rw [div_lt_one hD]
    nlinarith
  have hz : (1 - τ) • q + τ • r = (1 - υ) • p₂ + υ • p₃ := by
    ext i
    have hxi := congrArg (fun p : Point ↦ p i) hx
    have hyi := congrArg (fun p : Point ↦ p i) hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxi hyi ⊢
    dsimp only [τ, υ, D]
    field_simp [hD.ne']
    linear_combination (1 - β) * hxi + t * hyi
  have hnc : orient q r p₂ ≠ 0 := by
    intro h0
    have := h2.left_lt
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  exact properCross_of_inter_params hτ0 hτ1 hυ0 hυ1 hz hnc

/-- **Golden Geometric Lemma**: if `ab` and `cd` cross properly, and a segment `uv` crosses a
boundary side `ac` of their convex quadrilateral while neither `u` nor `v` lies in the interior
of `conv{a, b, c, d}`, then `uv` must cross at least one of the diagonals `ab` or `cd`. -/
theorem ProperCross.cross_diag_of_cross_side {a b c d u v : Point}
    (h : ProperCross a b c d) (hside : ProperCross u v a c)
    (hu : u ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)))
    (hv : v ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point))) :
    ProperCross u v a b ∨ ProperCross u v c d := by
  -- Helper proving the claim assuming `orient a b c > 0` and `orient a c u < 0 < orient a c v`.
  suffices hmain : ∀ {a' b' c' d' u' v' : Point},
      ProperCross a' b' c' d' → 0 < orient a' b' c' →
      ProperCross u' v' a' c' → orient a' c' u' < 0 → 0 < orient a' c' v' →
      u' ∉ interior (convexHull ℝ ({a', b', c', d'} : Set Point)) →
      ProperCross u' v' a' b' ∨ ProperCross u' v' c' d' by
    rcases lt_or_gt_of_ne (show orient a b c ≠ 0 from fun h0 ↦ by
        have := h.left_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this) with hneg | hpos
    · have hcd : ProperCross c d a b := h.symm
      have hpos_cda : 0 < orient c d a := by
        have h' : ProperCross a b d c := h.swap_right
        have hpos' : 0 < orient a b d := by nlinarith [h.left_lt]
        have h1 := (h'.quad_orients_of_pos hpos').2.1
        rw [orient_swap_left] at h1; linarith
      have hside' : ProperCross u v c a := hside.swap_right
      have hsub_eq : ({c, d, a, b} : Set Point) = {a, b, c, d} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hsign := hside'.right_lt
      rcases lt_or_gt_of_ne (show orient c a u ≠ 0 from fun h0 ↦ by
          rw [h0, zero_mul] at hsign; exact lt_irrefl 0 hsign) with hu_neg | hu_pos
      · have hv_pos : 0 < orient c a v := by nlinarith
        rcases hmain hcd hpos_cda hside' hu_neg hv_pos (by rwa [hsub_eq]) with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      · have hv_neg : orient c a v < 0 := by nlinarith
        rcases hmain hcd hpos_cda hside'.swap_left hv_neg hu_pos (by rwa [hsub_eq]) with h1 | h2
        · exact Or.inr h1.swap_left
        · exact Or.inl h2.swap_left
    · have hsign := hside.right_lt
      rcases lt_or_gt_of_ne (show orient a c u ≠ 0 from fun h0 ↦ by
          rw [h0, zero_mul] at hsign; exact lt_irrefl 0 hsign) with hu_neg | hu_pos
      · exact hmain h hpos hside hu_neg (by nlinarith) hu
      · rcases hmain h hpos hside.swap_left (by nlinarith) hu_pos hv with h1 | h2
        · exact Or.inl h1.swap_left
        · exact Or.inr h2.swap_left
  intro a' b' c' d' u' v' h' hpos hside' hu_neg hv_pos hu_not_int
  obtain ⟨t, r, ht0, ht1, hr0, hr1, hx_eq, hx_int⟩ := h'.inter_mem_interior_convexHull
  set x := (1 - t) • a' + t • b'
  obtain ⟨α, s, hα0, hα1, hs0, hs1, hw_eq⟩ := hside'.exists_inter_params
  set w := (1 - α) • u' + α • v'
  -- Compute orientations of `x` and `w` on triangle `(c', a', x)`.
  have h_ac_x : orient a' c' x < 0 := by
    rw [orient_affine_comb, orient_self_left, mul_zero, zero_add, orient_swap_right]
    nlinarith
  have h_cax_pos : 0 < orient c' a' x := by rw [orient_swap_left]; linarith
  have h_cx_w : orient c' x w < 0 := by
    rw [hw_eq, orient_affine_comb, orient_self_left, mul_zero, add_zero]
    have : orient c' x a' = orient a' c' x := by simp only [orient_eq]; ring
    rw [this]; exact mul_neg_of_pos_of_neg (by linarith) h_ac_x
  have h_xa_w : orient x a' w < 0 := by
    rw [hw_eq, orient_affine_comb, orient_self_right, mul_zero, zero_add]
    have : orient x a' c' = orient a' c' x := by simp only [orient_eq]; ring
    rw [this]; exact mul_neg_of_pos_of_neg hs0 h_ac_x
  have hexit : 0 < orient c' x u' ∨ 0 < orient x a' u' := by
    by_contra hno
    push Not at hno
    rcases hno with ⟨hcx_le, hxa_le⟩
    set D := orient c' a' x
    set wc := (-orient x a' u') / D
    set wa := (-orient c' x u') / D
    set wx := (-orient a' c' u') / D
    have hwc : 0 ≤ wc := div_nonneg (by linarith) h_cax_pos.le
    have hwa : 0 ≤ wa := div_nonneg (by linarith) h_cax_pos.le
    have hwx : 0 < wx := div_pos (by linarith) h_cax_pos
    have hsum : wc + wa + wx = 1 := by
      have hb := orient_bary_sum c' a' x u'
      have h1 : orient u' a' x = -orient x a' u' := by simp only [orient_eq]; ring
      have h2 : orient c' u' x = -orient c' x u' := by simp only [orient_eq]; ring
      have h3 : orient c' a' u' = -orient a' c' u' := by simp only [orient_eq]; ring
      rw [h1, h2, h3] at hb
      dsimp only [wc, wa, wx, D]
      rw [← add_div, ← add_div, div_eq_one_iff_eq h_cax_pos.ne']
      linarith
    have hu_eq : u' = wc • c' + wa • a' + wx • x := by
      have hcr := orient_cramer c' a' x u'
      have h1 : orient u' a' x = -orient x a' u' := by simp only [orient_eq]; ring
      have h2 : orient c' u' x = -orient c' x u' := by simp only [orient_eq]; ring
      have h3 : orient c' a' u' = -orient a' c' u' := by simp only [orient_eq]; ring
      rw [h1, h2, h3] at hcr
      ext i
      have hcri := congrArg (fun p : Point ↦ p i) hcr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcri ⊢
      dsimp only [wc, wa, wx, D]
      have hDne : orient c' a' x ≠ 0 := h_cax_pos.ne'
      field_simp [hDne]
      linarith
    set K := convexHull ℝ ({a', b', c', d'} : Set Point)
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    have hmem_int : u' ∈ interior K := by
      by_cases h1x : wx = 1
      · have h0c : wc = 0 := by linarith
        have h0a : wa = 0 := by linarith
        rw [hu_eq, h0c, h0a, h1x]; simpa using hx_int
      · have hwx_lt : wx < 1 := lt_of_le_of_ne (by linarith) h1x
        have hrem : 0 < 1 - wx := by linarith
        have hq_mem : (wc / (1 - wx)) • c' + (wa / (1 - wx)) • a' ∈ K :=
          hK_conv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (div_nonneg hwc hrem.le) (div_nonneg hwa hrem.le)
            (by rw [← add_div, div_eq_one_iff_eq hrem.ne']; linarith)
        have hq_cl : (wc / (1 - wx)) • c' + (wa / (1 - wx)) • a' ∈ closure K :=
          subset_closure hq_mem
        have hopen_seg := hK_conv.openSegment_interior_closure_subset_interior hx_int hq_cl
        have hu_on : u' ∈ openSegment ℝ x ((wc / (1 - wx)) • c' + (wa / (1 - wx)) • a') := by
          refine ⟨wx, 1 - wx, hwx, hrem, by linarith, ?_⟩
          rw [hu_eq]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hrem.ne']
          ring
        exact hopen_seg hu_on
    exact hu_not_int hmem_int
  have hit_cd : ∀ θ : ℝ, 0 < θ → θ < 1 →
      (1 - θ) * orient c' x w + θ * orient c' x u' = 0 →
      (1 - θ) * orient x a' w + θ * orient x a' u' ≤ 0 →
      ProperCross u' v' c' d' := by
    intro θ hθ0 hθ1 hf1 hf2
    set z := (1 - θ) • w + θ • u'
    have hz_cx : orient c' x z = 0 := by rw [orient_affine_comb]; exact hf1
    have hz_xa : orient x a' z ≤ 0 := by rw [orient_affine_comb]; exact hf2
    have hz_ac : orient a' c' z < 0 := by
      rw [orient_affine_comb]
      have haw : orient a' c' w = 0 := by
        rw [hw_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
      rw [haw, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hθ0 hu_neg
    set D := orient c' a' x
    set μ := (-orient a' c' z) / D
    have hμ0 : 0 < μ := div_pos (by linarith) h_cax_pos
    have hμ1 : μ ≤ 1 := by
      rw [div_le_one h_cax_pos]
      have hb := orient_bary_sum c' a' x z
      have h1 : orient z a' x = -orient x a' z := by simp only [orient_eq]; ring
      have h2 : orient c' z x = -orient c' x z := by simp only [orient_eq]; ring
      have h3 : orient c' a' z = -orient a' c' z := by simp only [orient_eq]; ring
      linarith
    have hz_cx_eq : z = (1 - μ) • c' + μ • x := by
      have hcr := orient_cramer c' a' x z
      have h1 : orient z a' x = -orient x a' z := by simp only [orient_eq]; ring
      have h2 : orient c' z x = -orient c' x z := by simp only [orient_eq]; ring
      have h3 : orient c' a' z = -orient a' c' z := by simp only [orient_eq]; ring
      have hb := orient_bary_sum c' a' x z
      rw [h1, h2, h3, hz_cx, neg_zero] at hcr hb
      ext i
      have hcri := congrArg (fun p : Point ↦ p i) hcr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero] at hcri ⊢
      dsimp only [μ, D]
      have hDne : orient c' a' x ≠ 0 := h_cax_pos.ne'
      field_simp [hDne]
      linear_combination hcri + c' i * hb
    have hz_cd : z = (1 - μ * r) • c' + (μ * r) • d' := by
      rw [hz_cx_eq, hx_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hz_uv : z = (1 - (1 - θ) * α) • u' + ((1 - θ) * α) • v' := by
      change (1 - θ) • ((1 - α) • u' + α • v') + θ • u' = _
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hα'0 : 0 < (1 - θ) * α := mul_pos (by linarith) hα0
    have hα'1 : (1 - θ) * α < 1 := by nlinarith
    have hμr0 : 0 < μ * r := mul_pos hμ0 hr0
    have hμr1 : μ * r < 1 := by nlinarith
    have hnc : orient u' v' c' ≠ 0 := by
      intro h0
      have := hside'.left_lt
      rw [h0, mul_zero] at this
      exact lt_irrefl 0 this
    exact properCross_of_inter_params hα'0 hα'1 hμr0 hμr1 (hz_uv.symm.trans hz_cd) hnc
  have hit_ab : ∀ θ : ℝ, 0 < θ → θ < 1 →
      (1 - θ) * orient x a' w + θ * orient x a' u' = 0 →
      (1 - θ) * orient c' x w + θ * orient c' x u' ≤ 0 →
      ProperCross u' v' a' b' := by
    intro θ hθ0 hθ1 hf2 hf1
    set z := (1 - θ) • w + θ • u'
    have hz_xa : orient x a' z = 0 := by rw [orient_affine_comb]; exact hf2
    have hz_cx : orient c' x z ≤ 0 := by rw [orient_affine_comb]; exact hf1
    have hz_ac : orient a' c' z < 0 := by
      rw [orient_affine_comb]
      have haw : orient a' c' w = 0 := by
        rw [hw_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
      rw [haw, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hθ0 hu_neg
    set D := orient c' a' x
    set μ := (-orient a' c' z) / D
    have hμ0 : 0 < μ := div_pos (by linarith) h_cax_pos
    have hμ1 : μ ≤ 1 := by
      rw [div_le_one h_cax_pos]
      have hb := orient_bary_sum c' a' x z
      have h1 : orient z a' x = -orient x a' z := by simp only [orient_eq]; ring
      have h2 : orient c' z x = -orient c' x z := by simp only [orient_eq]; ring
      have h3 : orient c' a' z = -orient a' c' z := by simp only [orient_eq]; ring
      linarith
    have hz_ax_eq : z = (1 - μ) • a' + μ • x := by
      have hcr := orient_cramer c' a' x z
      have h1 : orient z a' x = -orient x a' z := by simp only [orient_eq]; ring
      have h2 : orient c' z x = -orient c' x z := by simp only [orient_eq]; ring
      have h3 : orient c' a' z = -orient a' c' z := by simp only [orient_eq]; ring
      have hb := orient_bary_sum c' a' x z
      rw [h1, h2, h3, hz_xa, neg_zero] at hcr hb
      ext i
      have hcri := congrArg (fun p : Point ↦ p i) hcr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, zero_add] at hcri ⊢
      dsimp only [μ, D]
      have hDne : orient c' a' x ≠ 0 := h_cax_pos.ne'
      field_simp [hDne]
      linear_combination hcri + a' i * hb
    have hz_ab : z = (1 - μ * t) • a' + (μ * t) • b' := by
      rw [hz_ax_eq]
      change (1 - μ) • a' + μ • ((1 - t) • a' + t • b') = _
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hz_uv : z = (1 - (1 - θ) * α) • u' + ((1 - θ) * α) • v' := by
      change (1 - θ) • ((1 - α) • u' + α • v') + θ • u' = _
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hα'0 : 0 < (1 - θ) * α := mul_pos (by linarith) hα0
    have hα'1 : (1 - θ) * α < 1 := by nlinarith
    have hμt0 : 0 < μ * t := mul_pos hμ0 ht0
    have hμt1 : μ * t < 1 := by nlinarith
    have hnc : orient u' v' a' ≠ 0 := by
      intro h0
      have := hside'.left_lt
      rw [h0, zero_mul] at this
      exact lt_irrefl 0 this
    exact properCross_of_inter_params hα'0 hα'1 hμt0 hμt1 (hz_uv.symm.trans hz_ab) hnc
  rcases hexit with h1pos | h2pos
  · set θ₁ := (-orient c' x w) / (orient c' x u' - orient c' x w)
    have hd1 : 0 < orient c' x u' - orient c' x w := by linarith
    have hθ₁0 : 0 < θ₁ := div_pos (by linarith) hd1
    have hθ₁1 : θ₁ < 1 := (div_lt_one hd1).mpr (by linarith)
    have hf1_zero : (1 - θ₁) * orient c' x w + θ₁ * orient c' x u' = 0 := by
      dsimp only [θ₁]; field_simp [hd1.ne']; ring
    by_cases hcheck : (1 - θ₁) * orient x a' w + θ₁ * orient x a' u' ≤ 0
    · exact Or.inr (hit_cd θ₁ hθ₁0 hθ₁1 hf1_zero hcheck)
    · push Not at hcheck
      have h2pos' : 0 < orient x a' u' := by nlinarith [hθ₁0, hθ₁1, h_xa_w, hcheck]
      set θ₂ := (-orient x a' w) / (orient x a' u' - orient x a' w)
      have hd2 : 0 < orient x a' u' - orient x a' w := by linarith
      have hθ₂0 : 0 < θ₂ := div_pos (by linarith) hd2
      have hθ₂1 : θ₂ < 1 := (div_lt_one hd2).mpr (by linarith)
      have hf2_zero : (1 - θ₂) * orient x a' w + θ₂ * orient x a' u' = 0 := by
        dsimp only [θ₂]; field_simp [hd2.ne']; ring
      have hθ₂_lt : θ₂ < θ₁ := by
        have hdiff_pos : 0 < (θ₁ - θ₂) * (orient x a' u' - orient x a' w) := by
          linarith [hf2_zero, hcheck]
        nlinarith [hdiff_pos, hd2]
      have hf1_le : (1 - θ₂) * orient c' x w + θ₂ * orient c' x u' ≤ 0 := by
        have hdiff_neg : (θ₂ - θ₁) * (orient c' x u' - orient c' x w) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hd1
        linarith [hf1_zero, hdiff_neg]
      exact Or.inl (hit_ab θ₂ hθ₂0 hθ₂1 hf2_zero hf1_le)
  · set θ₂ := (-orient x a' w) / (orient x a' u' - orient x a' w)
    have hd2 : 0 < orient x a' u' - orient x a' w := by linarith
    have hθ₂0 : 0 < θ₂ := div_pos (by linarith) hd2
    have hθ₂1 : θ₂ < 1 := (div_lt_one hd2).mpr (by linarith)
    have hf2_zero : (1 - θ₂) * orient x a' w + θ₂ * orient x a' u' = 0 := by
      dsimp only [θ₂]; field_simp [hd2.ne']; ring
    by_cases hcheck : (1 - θ₂) * orient c' x w + θ₂ * orient c' x u' ≤ 0
    · exact Or.inl (hit_ab θ₂ hθ₂0 hθ₂1 hf2_zero hcheck)
    · push Not at hcheck
      have h1pos' : 0 < orient c' x u' := by nlinarith [hθ₂0, hθ₂1, h_cx_w, hcheck]
      set θ₁ := (-orient c' x w) / (orient c' x u' - orient c' x w)
      have hd1 : 0 < orient c' x u' - orient c' x w := by linarith
      have hθ₁0 : 0 < θ₁ := div_pos (by linarith) hd1
      have hθ₁1 : θ₁ < 1 := (div_lt_one hd1).mpr (by linarith)
      have hf1_zero : (1 - θ₁) * orient c' x w + θ₁ * orient c' x u' = 0 := by
        dsimp only [θ₁]; field_simp [hd1.ne']; ring
      have hθ₁_lt : θ₁ < θ₂ := by
        have hdiff_pos : 0 < (θ₂ - θ₁) * (orient c' x u' - orient c' x w) := by
          linarith [hf1_zero, hcheck]
        nlinarith [hdiff_pos, hd1]
      have hf2_le : (1 - θ₁) * orient x a' w + θ₁ * orient x a' u' ≤ 0 := by
        have hdiff_neg : (θ₁ - θ₂) * (orient x a' u' - orient x a' w) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hd2
        linarith [hf2_zero, hdiff_neg]
      exact Or.inr (hit_cd θ₁ hθ₁0 hθ₁1 hf1_zero hf2_le)

/-- Unordered `IsFlipOutcome` version of the Golden Geometric Lemma: if a segment `s` has neither
endpoint in the interior of the flip's convex quadrilateral and crosses neither removed segment
`s₁, s₂`, then `s` crosses neither inserted segment `t₁, t₂`. -/
theorem IsFlipOutcome.not_segCross_of_not_mem_interior {s₁ s₂ t₁ t₂ s : Sym2 Point}
    (hflip : IsFlipOutcome s₁ s₂ t₁ t₂)
    (hno₁ : ¬ SegCross s s₁) (hno₂ : ¬ SegCross s s₂)
    (hnot_int : ∀ a b c d : Point, s₁ = s(a, b) → s₂ = s(c, d) →
      ∀ p ∈ s, p ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point))) :
    ¬ SegCross s t₁ ∧ ¬ SegCross s t₂ := by
  induction s using Sym2.ind with | _ u v =>
  rcases isFlipOutcome_iff.mp hflip with ⟨hcr, a, b, c, d, rfl, rfl, hout⟩
  have hu : u ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) :=
    hnot_int a b c d rfl rfl u (by simp)
  have hv : v ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) :=
    hnot_int a b c d rfl rfl v (by simp)
  have hcr' : ProperCross a b c d := (segCross_mk ..).mp hcr
  have hno₁' : ¬ ProperCross u v a b := fun hc ↦ hno₁ ((segCross_mk ..).mpr hc)
  have hno₂' : ¬ ProperCross u v c d := fun hc ↦ hno₂ ((segCross_mk ..).mpr hc)
  have hno_ac : ¬ ProperCross u v a c := fun hc ↦
    (hcr'.cross_diag_of_cross_side hc hu hv).elim hno₁' hno₂'
  have hno_bd : ¬ ProperCross u v b d := fun hc ↦ by
    have hswap : ({b, a, d, c} : Set Point) = {a, b, c, d} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rcases hcr'.swap_left.swap_right.cross_diag_of_cross_side hc (by rwa [hswap])
        (by rwa [hswap]) with h1 | h2
    · exact hno₁' h1.swap_right
    · exact hno₂' h2.swap_right
  have hno_ad : ¬ ProperCross u v a d := fun hc ↦ by
    have hswap : ({a, b, d, c} : Set Point) = {a, b, c, d} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rcases hcr'.swap_right.cross_diag_of_cross_side hc (by rwa [hswap])
        (by rwa [hswap]) with h1 | h2
    · exact hno₁' h1
    · exact hno₂' h2.swap_right
  have hno_bc : ¬ ProperCross u v b c := fun hc ↦ by
    have hswap : ({b, a, c, d} : Set Point) = {a, b, c, d} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rcases hcr'.swap_left.cross_diag_of_cross_side hc (by rwa [hswap])
        (by rwa [hswap]) with h1 | h2
    · exact hno₁' h1.swap_right
    · exact hno₂' h2
  have hcheck : ∀ t, t ∈ ({t₁, t₂} : Multiset (Sym2 Point)) → ¬ SegCross s(u, v) t := by
    intro t ht
    rcases hout with h1 | h2
    · rw [h1] at ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact fun hc ↦ hno_ac ((segCross_mk ..).mp hc)
      · exact fun hc ↦ hno_bd ((segCross_mk ..).mp hc)
    · rw [h2] at ht
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact fun hc ↦ hno_ad ((segCross_mk ..).mp hc)
      · exact fun hc ↦ hno_bc ((segCross_mk ..).mp hc)
  exact ⟨hcheck t₁ (by simp), hcheck t₂ (by simp)⟩

/-! ### Planar Lines, Normal Representations, and Lemma 1.1 (`lem:lambda`) -/

/-- Any affine hyperplane `{x | inner ℝ v x = c}` with `v ≠ 0` in `ℝ²` is a planar line. -/
noncomputable def normalLine (v : Point) (c : ℝ) : AffineSubspace ℝ Point :=
  AffineSubspace.mk' ((c / inner ℝ v v) • v) (LinearMap.ker (innerSL ℝ v).toLinearMap)

/-- Membership in `normalLine v c` for `v ≠ 0`. -/
theorem mem_normalLine_iff {v : Point} (hv : v ≠ 0) (c : ℝ) (x : Point) :
    x ∈ normalLine v c ↔ inner ℝ v x = c := by
  have hvv : inner ℝ v v ≠ 0 := fun h0 ↦ hv (inner_self_eq_zero.mp h0)
  rw [normalLine, AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, vsub_eq_sub, inner_sub_right, real_inner_smul_right,
    div_mul_cancel₀ c hvv, sub_eq_zero]

/-- `normalLine v c` is a planar line for any `v ≠ 0`. -/
theorem isLine_normalLine {v : Point} (hv : v ≠ 0) (c : ℝ) : IsLine (normalLine v c) := by
  rw [isLine_iff]
  refine ⟨?_, ⟨(c / inner ℝ v v) • v, AffineSubspace.self_mem_mk' _ _⟩⟩
  rw [normalLine, AffineSubspace.direction_mk']
  have hvv : inner ℝ v v ≠ 0 := fun h0 ↦ hv (inner_self_eq_zero.mp h0)
  have hrk := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ v).toLinearMap
  have hsurj : LinearMap.range (innerSL ℝ v).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / inner ℝ v v) • v, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_smul_right]
    exact div_mul_cancel₀ r hvv
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
  omega

/-- The affine line through two points `a` and `b`. -/
noncomputable def lineThrough (a b : Point) : AffineSubspace ℝ Point :=
  affineSpan ℝ ({a, b} : Set Point)

/-- Membership in `lineThrough a b` is characterized by `orient a b x = 0` when `a ≠ b`. -/
theorem mem_lineThrough_iff_orient_eq_zero {a b x : Point} (hab : a ≠ b) :
    x ∈ lineThrough a b ↔ orient a b x = 0 := by
  constructor
  · intro hx
    have hle : lineThrough a b ≤
        normalLine (edgeNormal a b) (inner ℝ (edgeNormal a b) a) := by
      refine affineSpan_le.mpr (fun y hy ↦ ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, mem_normalLine_iff (edgeNormal_ne_zero hab)]
      rcases hy with hy | hy
      · rw [hy]
      · rw [hy]; have := inner_edgeNormal a b b; rw [orient_self_right] at this; linarith
    have hx' := (mem_normalLine_iff (edgeNormal_ne_zero hab) _ x).mp (hle hx)
    have := inner_edgeNormal a b x
    linarith
  · intro h0
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hex : ∃ t : ℝ, x - a = t • (b - a) := by
      by_cases h0x : b 0 - a 0 ≠ 0
      · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
        ext i; fin_cases i
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
          field_simp [h0x]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
          rw [orient_eq] at h0
          field_simp [h0x]; linarith
      · push Not at h0x
        have h1x : b 1 - a 1 ≠ 0 := by
          intro h1; apply hba; ext i
          fin_cases i <;> simp only [PiLp.sub_apply, PiLp.zero_apply, Fin.zero_eta, Fin.mk_one,
            Fin.isValue] <;> assumption
        refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
        ext i; fin_cases i
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
          rw [orient_eq, h0x, zero_mul, zero_sub, neg_eq_zero] at h0
          have hx0 : x 0 - a 0 = 0 := (mul_eq_zero.mp h0).resolve_left h1x
          rw [hx0, h0x, mul_zero]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
          field_simp [h1x]
    rcases hex with ⟨t, ht⟩
    have hx : x = t • (b - a) + a := by rw [← ht, sub_add_cancel]
    have ha : a ∈ lineThrough a b := subset_affineSpan ℝ _ (by simp)
    have hb : b ∈ lineThrough a b := subset_affineSpan ℝ _ (by simp)
    rw [hx]
    have hdir : b -ᵥ a ∈ (lineThrough a b).direction := AffineSubspace.vsub_mem_direction hb ha
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir) ha

/-- For `a ≠ b`, `lineThrough a b` is a planar line (`IsLine`). -/
theorem isLine_lineThrough {a b : Point} (hab : a ≠ b) : IsLine (lineThrough a b) := by
  rw [isLine_iff]
  refine ⟨?_, ⟨a, subset_affineSpan ℝ _ (by simp)⟩⟩
  rw [lineThrough, direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Every planar line `L` (`IsLine L`) is the level set `{x | inner ℝ v x = c}` for some nonzero
normal vector `v` and scalar `c`. -/
theorem IsLine.exists_normal {L : AffineSubspace ℝ Point} (hL : IsLine L) :
    ∃ v : Point, v ≠ 0 ∧ ∃ c : ℝ, ∀ x : Point, x ∈ L ↔ inner ℝ v x = c := by
  rcases isLine_iff.mp hL with ⟨hfr, ⟨x₀, hx₀⟩⟩
  have hsum := Submodule.finrank_add_finrank_orthogonal L.direction
  have hfin2 : Module.finrank ℝ Point = 2 := finrank_euclideanSpace_fin
  have horth_fr : Module.finrank ℝ L.directionᗮ = 1 := by omega
  have horth_ne : L.directionᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_fr
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  refine ⟨v, hv_ne, inner ℝ v x₀, fun x ↦ ?_⟩
  have hdir_eq : L.direction = LinearMap.ker (innerSL ℝ v).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro w hw
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      exact (Submodule.mem_orthogonal' L.direction v).mp hv_mem w hw
    · have hker_fr : Module.finrank ℝ (LinearMap.ker (innerSL ℝ v).toLinearMap) = 1 := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ v).toLinearMap
        have hsurj : LinearMap.range (innerSL ℝ v).toLinearMap = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r
          refine ⟨(r / inner ℝ v v) • v, ?_⟩
          have hvv : inner ℝ v v ≠ 0 := fun h0 ↦ hv_ne (inner_self_eq_zero.mp h0)
          simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_smul_right]
          exact div_mul_cancel₀ r hvv
        rw [hsurj, finrank_top, Module.finrank_self, hfin2] at hrk
        omega
      omega
  constructor
  · intro hx
    have hsub : x - x₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hx hx₀
    rw [hdir_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_sub_right] at hsub
    linarith
  · intro hinner
    have hsub : x - x₀ ∈ L.direction := by
      rw [hdir_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_right, hinner, sub_self]
    have hx_eq : (x - x₀) +ᵥ x₀ = x := by simp
    rw [← hx_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hsub hx₀

/-- A line defined by `inner ℝ v x = c` crosses `s(a, b)` iff `a` and `b` lie strictly on opposite
sides of the line. -/
theorem lineCrossSeg_iff_of_normal {L : AffineSubspace ℝ Point} {v : Point} {c : ℝ}
    (hL : ∀ x : Point, x ∈ L ↔ inner ℝ v x = c) (a b : Point) :
    LineCrossSeg L s(a, b) ↔ (inner ℝ v a - c) * (inner ℝ v b - c) < 0 := by
  rw [lineCrossSeg_iff]
  set fa := inner ℝ v a - c
  set fb := inner ℝ v b - c
  constructor
  · rintro ⟨⟨x, ⟨hxL, hxseg⟩, _⟩, hnotend⟩
    have ha_ne : fa ≠ 0 := fun h0 ↦ hnotend a (by simp) ((hL a).mpr (by linarith))
    have hb_ne : fb ≠ 0 := fun h0 ↦ hnotend b (by simp) ((hL b).mpr (by linarith))
    rw [segSet_mk, segment_eq_image] at hxseg
    rcases hxseg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hfx : (1 - t) * fa + t * fb = 0 := by
      have hx0 : inner ℝ v ((1 - t) • a + t • b) = c := (hL _).mp hxL
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hx0
      linarith
    have ht0' : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · exact absurd (by linarith) ha_ne
      · exact hpos
    have ht1' : t < 1 := by
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · exact absurd (by linarith) hb_ne
      · exact hlt
    have hfb : fb = -((1 - t) / t) * fa := by field_simp [ht0'.ne']; linarith
    rw [hfb]
    have hpos : 0 < (1 - t) / t := div_pos (by linarith) ht0'
    nlinarith [sq_pos_of_ne_zero ha_ne]
  · intro hmul
    have ha_ne : fa ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact lt_irrefl 0 hmul
    have hb_ne : fb ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact lt_irrefl 0 hmul
    have hdiff : fa - fb ≠ 0 := by
      intro h0; have heq : fa = fb := sub_eq_zero.mp h0; rw [heq] at hmul
      nlinarith [sq_nonneg fb]
    set t := fa / (fa - fb)
    have ht0 : 0 < t := by
      rw [div_pos_iff]
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · right; exact ⟨hneg, by nlinarith⟩
      · left; exact ⟨hpos, by nlinarith⟩
    have ht1 : t < 1 := by
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · have hden : 0 < fb - fa := by nlinarith
        have : t = (-fa) / (fb - fa) := by dsimp only [t]; field_simp [hdiff, hden.ne']; ring
        rw [this, div_lt_one hden]
        nlinarith
      · rw [div_lt_one (by nlinarith)]
        nlinarith
    refine ⟨⟨(1 - t) • a + t • b, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, hL, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have : (1 - t) * fa + t * fb = 0 := by dsimp only [t]; field_simp [hdiff]; ring
      linarith
    · rw [segSet_mk, segment_eq_image]
      exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
    · intro y ⟨hyL, hyseg⟩
      rw [segSet_mk, segment_eq_image] at hyseg
      rcases hyseg with ⟨s, _, rfl⟩
      have hys : inner ℝ v ((1 - s) • a + s • b) = c := (hL _).mp hyL
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hys
      have hs : s = t := by
        have hlin : (1 - s) * fa + s * fb = 0 := by linarith
        have : s * (fa - fb) = fa := by linarith
        exact eq_div_of_mul_eq hdiff this
      rw [hs]
    · intro p hp hpL
      simp only [Sym2.mem_iff] at hp
      have hp0 : inner ℝ v p = c := (hL p).mp hpL
      rcases hp with rfl | rfl
      · exact ha_ne (sub_eq_zero.mpr hp0)
      · exact hb_ne (sub_eq_zero.mpr hp0)

/-- Line-segment crossing for `lineThrough p q` (`p ≠ q`) is characterized by `orient`. -/
theorem lineCrossSeg_lineThrough_iff {p q : Point} (hpq : p ≠ q) (a b : Point) :
    LineCrossSeg (lineThrough p q) s(a, b) ↔ orient p q a * orient p q b < 0 := by
  have hnorm : ∀ x : Point, x ∈ lineThrough p q ↔
      inner ℝ (edgeNormal p q) x = inner ℝ (edgeNormal p q) p := by
    intro x
    rw [mem_lineThrough_iff_orient_eq_zero hpq, ← inner_edgeNormal p q x, sub_eq_zero]
  rw [lineCrossSeg_iff_of_normal hnorm, inner_edgeNormal, inner_edgeNormal]

/-- If `SegCross s(a, b) s(c, d)` then `lineThrough a b` crosses `s(c, d)`. -/
theorem SegCross.lineCrossSeg_left {a b c d : Point} (h : SegCross s(a, b) s(c, d)) :
    LineCrossSeg (lineThrough a b) s(c, d) := by
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp h.not_isDiag_left
  rw [lineCrossSeg_lineThrough_iff hab]
  exact ((segCross_mk a b c d).mp h).left_lt

/-- Helper for Lemma 1.1: if `0 ≤ a * b` and `(1 - t) * a + t * b` has a definite sign with
`0 < t < 1`, then both `a` and `b` have that weak sign. -/
private theorem weak_sign_of_convex_comb {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hprod : 0 ≤ a * b) :
    ((1 - t) * a + t * b < 0 → a ≤ 0 ∧ b ≤ 0) ∧
    ((1 - t) * a + t * b = 0 → a = 0 ∧ b = 0) ∧
    (0 < (1 - t) * a + t * b → 0 ≤ a ∧ 0 ≤ b) := by
  have h1t : 0 < 1 - t := by linarith
  refine ⟨fun hneg ↦ ?_, fun hzero ↦ ?_, fun hpos ↦ ?_⟩
  · rcases le_or_gt a 0 with ha | ha
    · rcases le_or_gt b 0 with hb | hb
      · exact ⟨ha, hb⟩
      · rcases eq_or_lt_of_le ha with rfl | ha'
        · exfalso; nlinarith
        · exfalso; exact absurd hprod (not_le.mpr (mul_neg_of_neg_of_pos ha' hb))
    · have hb : 0 ≤ b := nonneg_of_mul_nonneg_right hprod ha
      exfalso; nlinarith
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hb : b ≤ 0 := nonpos_of_mul_nonneg_right hprod ha
      exfalso; nlinarith
    · exact ⟨rfl, by nlinarith⟩
    · have hb : 0 ≤ b := nonneg_of_mul_nonneg_right hprod ha
      exfalso; nlinarith
  · rcases le_or_gt 0 a with ha | ha
    · rcases le_or_gt 0 b with hb | hb
      · exact ⟨ha, hb⟩
      · rcases eq_or_lt_of_le ha with rfl | ha'
        · exfalso; nlinarith
        · exfalso; exact absurd hprod (not_le.mpr (mul_neg_of_pos_of_neg ha' hb))
    · have hb : b ≤ 0 := nonpos_of_mul_nonneg_right hprod ha
      exfalso; nlinarith

/-- Core scalar inequality for Lemma 1.1 (`lem:lambda`). -/
private theorem linePotential_scalar_le {t u fa fb fc fd x y z w : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hfx : (1 - t) * fa + t * fb = (1 - u) * fc + u * fd)
    (hxyzw : (x = fa ∧ y = fc ∧ z = fb ∧ w = fd) ∨ (x = fa ∧ y = fd ∧ z = fb ∧ w = fc)) :
    (if x * y < 0 then (1 : ℕ) else 0) + (if z * w < 0 then 1 else 0) ≤
    (if fa * fb < 0 then 1 else 0) + (if fc * fd < 0 then 1 else 0) := by
  have hprod : (x * y) * (z * w) = (fa * fb) * (fc * fd) := by
    rcases hxyzw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> ring
  by_cases hab : fa * fb < 0 <;> by_cases hcd : fc * fd < 0
  · split_ifs <;> omega
  · have hle0 : (x * y) * (z * w) ≤ 0 := by
      rw [hprod]; exact mul_nonpos_of_nonpos_of_nonneg hab.le (not_lt.mp hcd)
    simp only [hab, hcd, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; exact absurd hle0 (not_le.mpr (mul_pos_of_neg_of_neg h1 h2))
    · omega
    · omega
    · omega
  · have hle0 : (x * y) * (z * w) ≤ 0 := by
      rw [hprod]; exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hab) hcd.le
    simp only [hab, hcd, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; exact absurd hle0 (not_le.mpr (mul_pos_of_neg_of_neg h1 h2))
    · omega
    · omega
    · omega
  · push Not at hab hcd
    have hw1 := weak_sign_of_convex_comb ht0 ht1 hab
    have hw2 := weak_sign_of_convex_comb hu0 hu1 hcd
    have hall : (0 ≤ fa ∧ 0 ≤ fb ∧ 0 ≤ fc ∧ 0 ≤ fd) ∨
        (fa ≤ 0 ∧ fb ≤ 0 ∧ fc ≤ 0 ∧ fd ≤ 0) := by
      rcases lt_trichotomy ((1 - t) * fa + t * fb) 0 with hneg | hzero | hpos
      · have h1 := hw1.1 hneg
        have h2 := hw2.1 (hfx ▸ hneg)
        exact Or.inr ⟨h1.1, h1.2, h2.1, h2.2⟩
      · have h1 := hw1.2.1 hzero
        have h2 := hw2.2.1 (hfx ▸ hzero)
        exact Or.inl ⟨h1.1.ge, h1.2.ge, h2.1.ge, h2.2.ge⟩
      · have h1 := hw1.2.2 hpos
        have h2 := hw2.2.2 (hfx ▸ hpos)
        exact Or.inl ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hnonneg : 0 ≤ x * y ∧ 0 ≤ z * w := by
      rcases hxyzw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases hall with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact ⟨mul_nonneg h1 h3, mul_nonneg h2 h4⟩
      · exact ⟨mul_nonneg_of_nonpos_of_nonpos h1 h3, mul_nonneg_of_nonpos_of_nonpos h2 h4⟩
      · exact ⟨mul_nonneg h1 h4, mul_nonneg h2 h3⟩
      · exact ⟨mul_nonneg_of_nonpos_of_nonpos h1 h4, mul_nonneg_of_nonpos_of_nonpos h2 h3⟩
    have h1 : ¬ (x * y < 0) := not_lt.mpr hnonneg.1
    have h2 : ¬ (z * w < 0) := not_lt.mpr hnonneg.2
    simp [h1, h2]

/-- **Lemma 1.1 (`lem:lambda`)**: A single flip outcome never increases the line potential
`linePotential L` for any planar line `L`. -/
theorem IsFlipOutcome.linePotential_le {L : AffineSubspace ℝ Point} (hL : IsLine L)
    {s₁ s₂ t₁ t₂ : Sym2 Point} (hflip : IsFlipOutcome s₁ s₂ t₁ t₂)
    (R : Multiset (Sym2 Point)) :
    linePotential L (t₁ ::ₘ t₂ ::ₘ R) ≤ linePotential L (s₁ ::ₘ s₂ ::ₘ R) := by
  classical
  obtain ⟨v, _, c, hnorm⟩ := hL.exists_normal
  rcases isFlipOutcome_iff.mp hflip with ⟨hcr, a, b, c', d, rfl, rfl, hout⟩
  have hcr' : ProperCross a b c' d := (segCross_mk ..).mp hcr
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hx_eq⟩ := hcr'.exists_inter_params
  set fa := inner ℝ v a - c
  set fb := inner ℝ v b - c
  set fc := inner ℝ v c' - c
  set fd := inner ℝ v d - c
  have hfx_eq : (1 - t) * fa + t * fb = (1 - u) * fc + u * fd := by
    have h1 := congrArg (fun x : Point ↦ inner ℝ v x - c) hx_eq
    simp only [inner_add_right, real_inner_smul_right] at h1
    linarith
  have hlp_pair : ∀ s₁ s₂ : Sym2 Point,
      linePotential L ({s₁, s₂} : Multiset (Sym2 Point)) =
        (if LineCrossSeg L s₁ then 1 else 0) + (if LineCrossSeg L s₂ then 1 else 0) := by
    intro s₁ s₂
    rw [Multiset.insert_eq_cons, linePotential_cons, ← Multiset.cons_zero, linePotential_cons,
      linePotential_zero, add_zero]
  have hpair : ∀ (p₁ q₁ p₂ q₂ : Point),
      ({s(p₁, q₁), s(p₂, q₂)} : Multiset (Sym2 Point)) = {s(a, c'), s(b, d)} ∨
      ({s(p₁, q₁), s(p₂, q₂)} : Multiset (Sym2 Point)) = {s(a, d), s(b, c')} →
      (if LineCrossSeg L s(p₁, q₁) then 1 else 0) +
        (if LineCrossSeg L s(p₂, q₂) then 1 else 0) ≤
      (if LineCrossSeg L s(a, b) then 1 else 0) +
        (if LineCrossSeg L s(c', d) then 1 else 0) := by
    intro p₁ q₁ p₂ q₂ hcase
    rw [← hlp_pair s(p₁, q₁) s(p₂, q₂)]
    rcases hcase with h1 | h2
    · rw [h1, hlp_pair]
      simp only [lineCrossSeg_iff_of_normal hnorm]
      exact linePotential_scalar_le ht0 ht1 hu0 hu1 hfx_eq (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · rw [h2, hlp_pair]
      simp only [lineCrossSeg_iff_of_normal hnorm]
      exact linePotential_scalar_le ht0 ht1 hu0 hu1 hfx_eq (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  induction t₁ using Sym2.ind with | _ p₁ q₁ =>
  induction t₂ using Sym2.ind with | _ p₂ q₂ =>
  simp only [linePotential_cons]
  have := hpair p₁ q₁ p₂ q₂ hout
  omega

/-- **Lemma 1.1 (`lem:lambda`)** for a single `FlipStep`. -/
theorem linePotential_le_of_flipStep {L : AffineSubspace ℝ Point} (hL : IsLine L)
    {S S' : Multiset (Sym2 Point)} (h : FlipStep S S') :
    linePotential L S' ≤ linePotential L S := by
  rcases flipStep_iff.mp h with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hflip⟩
  exact hflip.linePotential_le hL R

/-- **Lemma 1.1 (`lem:lambda`)**: Once `linePotential L S = 0`, it remains `0` after any flip. -/
theorem FlipStep.linePotential_eq_zero {L : AffineSubspace ℝ Point} (hL : IsLine L)
    {S S' : Multiset (Sym2 Point)} (h : FlipStep S S') (h0 : linePotential L S = 0) :
    linePotential L S' = 0 :=
  Nat.eq_zero_of_le_zero (h0 ▸ linePotential_le_of_flipStep hL h)

end Papers.arxiv_2307_00853

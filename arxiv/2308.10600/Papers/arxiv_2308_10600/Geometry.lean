module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar 2D Euclidean Segment Geometry for RAC Graph Drawings

Provides 2D Euclidean inner product (`dot2`), signed determinant (`cross2`), orthogonality
(`Orthogonal`), affine straight-line segments (`segPt`, `OnClosedSeg`, `OnOpenSeg`), proper and
right-angle segment crossings (`SegProperCrosses`, `SegRightAngleCrosses`), polynomial sign
characterizations used for real-algebraic feasibility, and orientation-preserving planar
similarities (`PlanarSim`) plus complex conjugation.

## Main definitions

* `dot2`, `cross2`, `Orthogonal`: 2D Euclidean inner product, cross product, and orthogonality
  on `ℂ`.
* `segPt`, `OnClosedSeg`, `OnOpenSeg`, `SegProperCrosses`, `SegRightAngleCrosses`: straight-line
  segment membership and crossings.
* `PlanarSim`: orientation-preserving planar similarities `z ↦ a * z + b` (`a ≠ 0`) with
  normalizations `PlanarSim.normalizeZeroOne` and `PlanarSim.normalizeNegOneOne`.

## Main results

* `onClosedSeg_iff_sign`, `onOpenSeg_iff_sign`, `segRightAngleCrosses_iff_sign`,
  `disjoint_closedSeg_iff_sign`: exact degree-2 sign characterizations of segment incidence,
  right-angle crossings, and closed-segment disjointness.
* `PlanarSim.segRightAngleCrosses_iff`: planar similarities preserve and reflect right-angle
  crossings.
-/

public section

namespace Papers.arxiv_2308_10600

/-! ### 1. Planar 2D Euclidean Geometry on `ℂ` -/

/-- The 2D Euclidean inner product of complex numbers viewed as vectors in `ℝ²`. -/
def dot2 (a b : ℂ) : ℝ :=
  a.re * b.re + a.im * b.im

/-- The 2D signed determinant (cross product) `a.re * b.im - a.im * b.re`. -/
def cross2 (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- Two planar vectors are orthogonal when their 2D inner product vanishes. -/
def Orthogonal (a b : ℂ) : Prop :=
  dot2 a b = 0

/-- Affine interpolation `AffineMap.lineMap p q t = (1 - t) • p + t • q` on `ℂ`. -/
noncomputable def segPt (p q : ℂ) (t : ℝ) : ℂ :=
  AffineMap.lineMap p q t

/-- Point `z` lies on the closed straight-line segment `[p, q]`. -/
def OnClosedSeg (p q z : ℂ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, segPt p q t = z

/-- Point `z` lies on the open straight-line segment `(p, q)`. -/
def OnOpenSeg (p q z : ℂ) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, segPt p q t = z

/-- Two segments `(p, q)` and `(r, w)` intersect in their relative interiors. -/
def SegProperCrosses (p q r w : ℂ) : Prop :=
  ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, segPt p q s = segPt r w t

/-- Two segments `(p, q)` and `(r, w)` cross in their relative interiors at a right angle. -/
def SegRightAngleCrosses (p q r w : ℂ) : Prop :=
  SegProperCrosses p q r w ∧ Orthogonal (q - p) (w - r)

/-- Coordinate formula for `dot2`. -/
theorem dot2_eq (a b : ℂ) : dot2 a b = a.re * b.re + a.im * b.im := by rfl

/-- Coordinate formula for `cross2`. -/
theorem cross2_eq (a b : ℂ) : cross2 a b = a.re * b.im - a.im * b.re := by rfl

/-- Semantic characterization of `Orthogonal`. -/
theorem orthogonal_iff (a b : ℂ) : Orthogonal a b ↔ dot2 a b = 0 := by rfl

/-- Equivalence between `segPt` and `AffineMap.lineMap`. -/
theorem segPt_eq_lineMap (p q : ℂ) (t : ℝ) : segPt p q t = AffineMap.lineMap p q t := by rfl

/-- Left endpoint evaluation of `segPt`. -/
@[simp]
theorem segPt_zero (p q : ℂ) : segPt p q 0 = p := by
  simp [segPt]

/-- Right endpoint evaluation of `segPt`. -/
@[simp]
theorem segPt_one (p q : ℂ) : segPt p q 1 = q := by
  simp [segPt]

/-- Semantic characterization of `OnClosedSeg`. -/
theorem onClosedSeg_iff (p q z : ℂ) :
    OnClosedSeg p q z ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, segPt p q t = z := by rfl

/-- Semantic characterization of `OnOpenSeg`. -/
theorem onOpenSeg_iff (p q z : ℂ) :
    OnOpenSeg p q z ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, segPt p q t = z := by rfl

/-- Semantic characterization of `SegProperCrosses`. -/
theorem segProperCrosses_iff (p q r w : ℂ) :
    SegProperCrosses p q r w ↔
      ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, segPt p q s = segPt r w t := by rfl

/-- Semantic characterization of `SegRightAngleCrosses`. -/
theorem segRightAngleCrosses_iff (p q r w : ℂ) :
    SegRightAngleCrosses p q r w ↔
      SegProperCrosses p q r w ∧ Orthogonal (q - p) (w - r) := by rfl

/-- Commutativity of `dot2`. -/
theorem dot2_comm (a b : ℂ) : dot2 a b = dot2 b a := by
  unfold dot2; ring

/-- Self inner product is nonnegative. -/
theorem dot2_self_nonneg (a : ℂ) : 0 ≤ dot2 a a := by
  unfold dot2; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Self inner product is strictly positive for nonzero vectors. -/
theorem dot2_self_pos {a : ℂ} (ha : a ≠ 0) : 0 < dot2 a a := by
  unfold dot2
  by_contra h
  push Not at h
  have h1 : a.re * a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have h2 : a.im * a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  apply ha
  apply Complex.ext
  · simpa using mul_self_eq_zero.mp h1
  · simpa using mul_self_eq_zero.mp h2

/-- Self inner product vanishes iff the vector is zero. -/
@[simp]
theorem dot2_self_eq_zero {a : ℂ} : dot2 a a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [dot2]⟩
  by_contra ha
  exact (dot2_self_pos ha).ne' h

/-- Left additivity of `dot2`. -/
theorem dot2_add_left (a b c : ℂ) : dot2 (a + b) c = dot2 a c + dot2 b c := by
  unfold dot2; simp; ring

/-- Right additivity of `dot2`. -/
theorem dot2_add_right (a b c : ℂ) : dot2 a (b + c) = dot2 a b + dot2 a c := by
  unfold dot2; simp; ring

/-- Left negation of `dot2`. -/
@[simp]
theorem dot2_neg_left (a b : ℂ) : dot2 (-a) b = -dot2 a b := by
  unfold dot2; simp; ring

/-- Right negation of `dot2`. -/
@[simp]
theorem dot2_neg_right (a b : ℂ) : dot2 a (-b) = -dot2 a b := by
  unfold dot2; simp; ring

/-- Left real scaling of `dot2`. -/
theorem dot2_smul_left (t : ℝ) (a b : ℂ) : dot2 (t • a) b = t * dot2 a b := by
  unfold dot2; simp [Complex.real_smul]; ring

/-- Right real scaling of `dot2`. -/
theorem dot2_smul_right (t : ℝ) (a b : ℂ) : dot2 a (t • b) = t * dot2 a b := by
  unfold dot2; simp [Complex.real_smul]; ring

/-- Antisymmetry of `cross2`. -/
theorem cross2_antisymm (a b : ℂ) : cross2 a b = -cross2 b a := by
  unfold cross2; ring

/-- Self cross product vanishes. -/
@[simp]
theorem cross2_self (a : ℂ) : cross2 a a = 0 := by
  unfold cross2; ring

/-- Left additivity of `cross2`. -/
theorem cross2_add_left (a b c : ℂ) : cross2 (a + b) c = cross2 a c + cross2 b c := by
  unfold cross2; simp; ring

/-- Right additivity of `cross2`. -/
theorem cross2_add_right (a b c : ℂ) : cross2 a (b + c) = cross2 a b + cross2 a c := by
  unfold cross2; simp; ring

/-- Left negation of `cross2`. -/
@[simp]
theorem cross2_neg_left (a b : ℂ) : cross2 (-a) b = -cross2 a b := by
  unfold cross2; simp; ring

/-- Right negation of `cross2`. -/
@[simp]
theorem cross2_neg_right (a b : ℂ) : cross2 a (-b) = -cross2 a b := by
  unfold cross2; simp; ring

/-- Left real scaling of `cross2`. -/
theorem cross2_smul_left (t : ℝ) (a b : ℂ) : cross2 (t • a) b = t * cross2 a b := by
  unfold cross2; simp [Complex.real_smul]; ring

/-- Right real scaling of `cross2`. -/
theorem cross2_smul_right (t : ℝ) (a b : ℂ) : cross2 a (t • b) = t * cross2 a b := by
  unfold cross2; simp [Complex.real_smul]; ring

/-- Lagrange identity `dot2 a b ^ 2 + cross2 a b ^ 2 = dot2 a a * dot2 b b`. -/
theorem dot2_sq_add_cross2_sq (a b : ℂ) :
    dot2 a b ^ 2 + cross2 a b ^ 2 = dot2 a a * dot2 b b := by
  unfold dot2 cross2; ring

/-- Two vectors orthogonal to the same nonzero vector are collinear (`cross2 = 0`). -/
theorem cross2_eq_zero_of_orthogonal {u v w : ℂ} (hv : v ≠ 0)
    (hu : Orthogonal u v) (hw : Orthogonal w v) : cross2 u w = 0 := by
  unfold Orthogonal dot2 at hu hw
  unfold cross2
  have hv2 := dot2_self_pos hv
  unfold dot2 at hv2
  have h1 : v.re * (u.re * w.im - u.im * w.re) =
      w.im * (u.re * v.re + u.im * v.im) - u.im * (w.re * v.re + w.im * v.im) := by ring
  have h2 : v.im * (u.re * w.im - u.im * w.re) =
      u.re * (w.re * v.re + w.im * v.im) - w.re * (u.re * v.re + u.im * v.im) := by ring
  rw [hu, hw] at h1 h2
  have h3 : (v.re * v.re + v.im * v.im) * (u.re * w.im - u.im * w.re) = 0 := by
    linear_combination v.re * h1 + v.im * h2
  exact (mul_eq_zero.mp h3).resolve_left hv2.ne'

/-- Two nonzero orthogonal vectors are not collinear. -/
theorem cross2_ne_zero_of_orthogonal {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Orthogonal a b) : cross2 a b ≠ 0 := by
  intro hc
  have hlag := dot2_sq_add_cross2_sq a b
  rw [show dot2 a b = 0 from h, hc] at hlag
  have := mul_pos (dot2_self_pos ha) (dot2_self_pos hb)
  linarith

/-- Symmetry of `Orthogonal`. -/
theorem Orthogonal.symm {a b : ℂ} (h : Orthogonal a b) : Orthogonal b a := by
  unfold Orthogonal at *; rw [dot2_comm]; exact h

/-- Negation preserves orthogonality. -/
theorem Orthogonal.neg_left {a b : ℂ} (h : Orthogonal a b) : Orthogonal (-a) b := by
  unfold Orthogonal at *; simp [h]

/-- Negation on the right preserves orthogonality. -/
theorem Orthogonal.neg_right {a b : ℂ} (h : Orthogonal a b) : Orthogonal a (-b) := by
  unfold Orthogonal at *; simp [h]

/-- Multiplication by `I` rotates a vector by 90 degrees, making it orthogonal. -/
theorem orthogonal_mul_I (a : ℂ) : Orthogonal a (Complex.I * a) := by
  unfold Orthogonal dot2; simp; ring

/-- Collinearity characterization: `cross2 a b = 0` with `a ≠ 0` gives `b = t • a`. -/
theorem exists_smul_eq_of_cross2_eq_zero {a b : ℂ} (ha : a ≠ 0) (hc : cross2 a b = 0) :
    ∃ t : ℝ, b = t • a := by
  refine ⟨dot2 b a / dot2 a a, ?_⟩
  have hpos := dot2_self_pos ha
  unfold dot2 cross2 at *
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    linear_combination -a.im * hc
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    linear_combination a.re * hc

/-- Collinearity is transitive through a nonzero vector. -/
theorem cross2_eq_zero_trans {a b c : ℂ} (hb : b ≠ 0)
    (hab : cross2 a b = 0) (hbc : cross2 b c = 0) : cross2 a c = 0 := by
  obtain ⟨s, rfl⟩ := exists_smul_eq_of_cross2_eq_zero hb (by rw [cross2_antisymm, hab, neg_zero])
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_cross2_eq_zero hb hbc
  rw [cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]

/-- Orthogonality transfers across parallel nonzero vectors. -/
theorem Orthogonal.of_cross2_left {a a' b : ℂ} (ha : a ≠ 0)
    (hpar : cross2 a a' = 0) (h : Orthogonal a b) : Orthogonal a' b := by
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_cross2_eq_zero ha hpar
  unfold Orthogonal at *
  rw [dot2_smul_left, h, mul_zero]

/-- Coordinate expansion of `segPt`. -/
theorem segPt_eq (p q : ℂ) (t : ℝ) : segPt p q t = p + t • (q - p) := by
  unfold segPt
  simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
  push_cast
  ring

/-- Symmetry of `segPt` under `1 - t`. -/
theorem segPt_one_sub (p q : ℂ) (t : ℝ) : segPt p q (1 - t) = segPt q p t := by
  unfold segPt; exact AffineMap.lineMap_apply_one_sub p q t

/-- Symmetry of `OnClosedSeg`. -/
theorem onClosedSeg_comm {p q z : ℂ} : OnClosedSeg p q z ↔ OnClosedSeg q p z := by
  constructor <;> rintro ⟨t, ht, h⟩ <;>
    exact ⟨1 - t, Set.Icc.one_sub_mem ht, by rw [segPt_one_sub]; exact h⟩

/-- Symmetry of `OnOpenSeg`. -/
theorem onOpenSeg_comm {p q z : ℂ} : OnOpenSeg p q z ↔ OnOpenSeg q p z := by
  constructor <;> rintro ⟨t, ht, h⟩ <;>
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact h⟩

/-- Every point of the open segment lies on the closed segment. -/
theorem OnOpenSeg.onClosedSeg {p q z : ℂ} (h : OnOpenSeg p q z) : OnClosedSeg p q z :=
  let ⟨t, ht, hz⟩ := h; ⟨t, ⟨ht.1.le, ht.2.le⟩, hz⟩

/-- Left endpoint lies on the closed segment. -/
theorem left_onClosedSeg (p q : ℂ) : OnClosedSeg p q p :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [segPt]⟩

/-- Right endpoint lies on the closed segment. -/
theorem right_onClosedSeg (p q : ℂ) : OnClosedSeg p q q :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [segPt]⟩

/-- Endpoints do not lie on the open segment when `p ≠ q`. -/
theorem left_not_onOpenSeg {p q : ℂ} (hpq : p ≠ q) : ¬ OnOpenSeg p q p := by
  rintro ⟨t, ht, h⟩
  rw [segPt_eq] at h
  have : (t : ℂ) * (q - p) = 0 := by
    have h' : p + (t : ℂ) * (q - p) = p := by simpa [Complex.real_smul] using h
    linear_combination h'
  rcases mul_eq_zero.mp this with ht0 | hqp
  · exact ht.1.ne' (Complex.ofReal_eq_zero.mp ht0)
  · exact hpq (sub_eq_zero.mp hqp).symm

/-- Right endpoint does not lie on the open segment when `p ≠ q`. -/
theorem right_not_onOpenSeg {p q : ℂ} (hpq : p ≠ q) : ¬ OnOpenSeg p q q := by
  rw [onOpenSeg_comm]; exact left_not_onOpenSeg hpq.symm

/-- Sign characterization of closed-segment membership for distinct endpoints. -/
theorem onClosedSeg_iff_sign {p q z : ℂ} (hpq : p ≠ q) :
    OnClosedSeg p q z ↔
      cross2 (q - p) (z - p) = 0 ∧ 0 ≤ dot2 (z - p) (q - p) ∧ 0 ≤ dot2 (q - z) (q - p) := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hpos := dot2_self_pos hne
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hzp : segPt p q t - p = t • (q - p) := by rw [segPt_eq]; ring
    have hqz : q - segPt p q t = (1 - t) • (q - p) := by
      rw [segPt_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hzp, hqz, cross2_smul_right, cross2_self, mul_zero, dot2_smul_left, dot2_smul_left]
    exact ⟨rfl, mul_nonneg ht0 hpos.le, mul_nonneg (sub_nonneg.mpr ht1) hpos.le⟩
  · rintro ⟨hc, hd1, hd2⟩
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne hc
    have h1 : t * dot2 (q - p) (q - p) = dot2 (z - p) (q - p) := by
      rw [ht, dot2_smul_left]
    have h2 : (1 - t) * dot2 (q - p) (q - p) = dot2 (q - z) (q - p) := by
      have hqz : q - z = (1 - t) • (q - p) := by
        have : z = p + t • (q - p) := eq_add_of_sub_eq' ht
        rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hqz, dot2_smul_left]
    refine ⟨t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [segPt_eq, ← ht]; ring

/-- Sign characterization of open-segment membership for distinct endpoints. -/
theorem onOpenSeg_iff_sign {p q z : ℂ} (hpq : p ≠ q) :
    OnOpenSeg p q z ↔
      cross2 (q - p) (z - p) = 0 ∧ 0 < dot2 (z - p) (q - p) ∧ 0 < dot2 (q - z) (q - p) := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hpos := dot2_self_pos hne
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hzp : segPt p q t - p = t • (q - p) := by rw [segPt_eq]; ring
    have hqz : q - segPt p q t = (1 - t) • (q - p) := by
      rw [segPt_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hzp, hqz, cross2_smul_right, cross2_self, mul_zero, dot2_smul_left, dot2_smul_left]
    exact ⟨rfl, mul_pos ht0 hpos, mul_pos (sub_pos.mpr ht1) hpos⟩
  · rintro ⟨hc, hd1, hd2⟩
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne hc
    have h1 : t * dot2 (q - p) (q - p) = dot2 (z - p) (q - p) := by
      rw [ht, dot2_smul_left]
    have h2 : (1 - t) * dot2 (q - p) (q - p) = dot2 (q - z) (q - p) := by
      have hqz : q - z = (1 - t) • (q - p) := by
        have : z = p + t • (q - p) := eq_add_of_sub_eq' ht
        rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hqz, dot2_smul_left]
    refine ⟨t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [segPt_eq, ← ht]; ring

/-- Non-parallel segments cross in their open interiors iff each pair of endpoints lies on
strictly opposite sides of the other line. -/
theorem segProperCrosses_iff_sign_of_cross2_ne_zero {p q r w : ℂ}
    (hdet : cross2 (q - p) (w - r) ≠ 0) :
    SegProperCrosses p q r w ↔
      cross2 (q - p) (r - p) * cross2 (q - p) (w - p) < 0 ∧
      cross2 (w - r) (p - r) * cross2 (w - r) (q - r) < 0 := by
  set d := cross2 (q - p) (w - r)
  set cr := cross2 (q - p) (r - p)
  set cw := cross2 (q - p) (w - p)
  set cp := cross2 (w - r) (p - r)
  set cq := cross2 (w - r) (q - r)
  have hdiff1 : cw - cr = d := by unfold d cr cw cross2; simp; ring
  have hdiff2 : cp - cq = d := by unfold d cp cq cross2; simp; ring
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, heq⟩
    have h1 : cr + t * d = 0 := by
      have hseg : segPt p q s - p = s • (q - p) := by rw [segPt_eq]; ring
      have hseg' : segPt r w t - p = (r - p) + t • (w - r) := by rw [segPt_eq]; ring
      have hc : cross2 (q - p) (segPt r w t - p) = 0 := by
        rw [← heq, hseg, cross2_smul_right, cross2_self, mul_zero]
      rw [hseg', cross2_add_right, cross2_smul_right] at hc
      exact hc
    have h2 : cp - s * d = 0 := by
      have hseg : segPt r w t - r = t • (w - r) := by rw [segPt_eq]; ring
      have hseg' : segPt p q s - r = (p - r) + s • (q - p) := by rw [segPt_eq]; ring
      have hc : cross2 (w - r) (segPt p q s - r) = 0 := by
        rw [heq, hseg, cross2_smul_right, cross2_self, mul_zero]
      rw [hseg', cross2_add_right, cross2_smul_right, cross2_antisymm (w - r) (q - p)] at hc
      linarith
    have hcr : cr = -t * d := by linarith
    have hcw : cw = (1 - t) * d := by linarith
    have hcp : cp = s * d := by linarith
    have hcq : cq = -(1 - s) * d := by linarith
    have hd2 : 0 < d * d := mul_self_pos.mpr hdet
    constructor
    · rw [hcr, hcw]
      have hpos : 0 < t * (1 - t) * (d * d) := mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hd2
      linarith
    · rw [hcp, hcq]
      have hpos : 0 < s * (1 - s) * (d * d) := mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) hd2
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨cp / d, ?_, -cr / d, ?_, ?_⟩
    · have hprod : (cp / d) * ((cp / d) - 1) = (cp * cq) / (d * d) := by
        field_simp [hdet]; linear_combination cp * hdiff2
      have hd2 : 0 < d * d := mul_self_pos.mpr hdet
      have hneg : (cp / d) * ((cp / d) - 1) < 0 := by
        rw [hprod]; exact div_neg_of_neg_of_pos h2 hd2
      constructor <;> nlinarith
    · have hprod : (-cr / d) * ((-cr / d) - 1) = (cr * cw) / (d * d) := by
        field_simp [hdet]; linear_combination -cr * hdiff1
      have hd2 : 0 < d * d := mul_self_pos.mpr hdet
      have hneg : (-cr / d) * ((-cr / d) - 1) < 0 := by
        rw [hprod]; exact div_neg_of_neg_of_pos h1 hd2
      constructor <;> nlinarith
    · rw [segPt_eq, segPt_eq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
        field_simp [hdet]
        unfold d cp cr cross2
        simp only [Complex.sub_re, Complex.sub_im]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
        field_simp [hdet]
        unfold d cp cr cross2
        simp only [Complex.sub_re, Complex.sub_im]
        ring

/-- Sign characterization of right-angle segment crossings for nondegenerate segments. -/
theorem segRightAngleCrosses_iff_sign {p q r w : ℂ} (hpq : p ≠ q) (hrw : r ≠ w) :
    SegRightAngleCrosses p q r w ↔
      dot2 (q - p) (w - r) = 0 ∧
      cross2 (q - p) (r - p) * cross2 (q - p) (w - p) < 0 ∧
      cross2 (w - r) (p - r) * cross2 (w - r) (q - r) < 0 := by
  constructor
  · rintro ⟨hcross, horth⟩
    have hdet := cross2_ne_zero_of_orthogonal (sub_ne_zero.mpr hpq.symm)
      (sub_ne_zero.mpr hrw.symm) horth
    exact ⟨horth, (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mp hcross⟩
  · rintro ⟨horth, h1, h2⟩
    have hdet := cross2_ne_zero_of_orthogonal (sub_ne_zero.mpr hpq.symm)
      (sub_ne_zero.mpr hrw.symm) horth
    exact ⟨(segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr ⟨h1, h2⟩, horth⟩

/-- Exact 6-case sign characterization of disjoint closed segments when no endpoint lies on the
other segment. -/
theorem disjoint_closedSeg_iff_sign {p q r w : ℂ} (hpq : p ≠ q) (hrw : r ≠ w)
    (hp : ¬ OnClosedSeg r w p) (hq : ¬ OnClosedSeg r w q)
    (hr : ¬ OnClosedSeg p q r) (hw : ¬ OnClosedSeg p q w) :
    (∀ z, ¬ (OnClosedSeg p q z ∧ OnClosedSeg r w z)) ↔
      (0 < cross2 (q - p) (r - p) ∧ 0 < cross2 (q - p) (w - p)) ∨
      (cross2 (q - p) (r - p) < 0 ∧ cross2 (q - p) (w - p) < 0) ∨
      (0 < cross2 (w - r) (p - r) ∧ 0 < cross2 (w - r) (q - r)) ∨
      (cross2 (w - r) (p - r) < 0 ∧ cross2 (w - r) (q - r) < 0) ∨
      (cross2 (q - p) (r - p) = 0 ∧ cross2 (q - p) (w - p) = 0 ∧
        0 < dot2 (r - q) (q - p) ∧ 0 < dot2 (w - q) (q - p)) ∨
      (cross2 (q - p) (r - p) = 0 ∧ cross2 (q - p) (w - p) = 0 ∧
        0 < dot2 (p - r) (q - p) ∧ 0 < dot2 (p - w) (q - p)) := by
  have hne1 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hne2 : w - r ≠ 0 := sub_ne_zero.mpr hrw.symm
  constructor
  · intro hdisj
    by_cases hdet : cross2 (q - p) (w - r) = 0
    · by_cases hcr : cross2 (q - p) (r - p) = 0
      · have hcw : cross2 (q - p) (w - p) = 0 := by
          have : cross2 (q - p) (w - p) - cross2 (q - p) (r - p) = cross2 (q - p) (w - r) := by
            unfold cross2; simp; ring
          linarith
        obtain ⟨tr, htr⟩ := exists_smul_eq_of_cross2_eq_zero hne1 hcr
        obtain ⟨tw, htw⟩ := exists_smul_eq_of_cross2_eq_zero hne1 hcw
        have hpos := dot2_self_pos hne1
        have hr_out : tr < 0 ∨ 1 < tr := by
          by_contra h
          push Not at h
          apply hr
          exact ⟨tr, ⟨h.1, h.2⟩, by rw [segPt_eq, ← htr]; ring⟩
        have hw_out : tw < 0 ∨ 1 < tw := by
          by_contra h
          push Not at h
          apply hw
          exact ⟨tw, ⟨h.1, h.2⟩, by rw [segPt_eq, ← htw]; ring⟩
        have hsame : (1 < tr ∧ 1 < tw) ∨ (tr < 0 ∧ tw < 0) := by
          rcases hr_out with hr0 | hr1 <;> rcases hw_out with hw0 | hw1
          · exact .inr ⟨hr0, hw0⟩
          · exfalso
            refine hdisj p ⟨left_onClosedSeg p q, ?_⟩
            refine ⟨-tr / (tw - tr), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith
            · have hr' : r = p + tr • (q - p) := eq_add_of_sub_eq' htr
              have hw' : w = p + tw • (q - p) := eq_add_of_sub_eq' htw
              rw [segPt_eq, hr', hw', Complex.real_smul, Complex.real_smul, Complex.real_smul]
              have hne' : (tw : ℂ) - (tr : ℂ) ≠ 0 := by
                rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
              push_cast; field_simp [hne']; ring
          · exfalso
            refine hdisj p ⟨left_onClosedSeg p q, ?_⟩
            refine ⟨tr / (tr - tw), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith
            · have hr' : r = p + tr • (q - p) := eq_add_of_sub_eq' htr
              have hw' : w = p + tw • (q - p) := eq_add_of_sub_eq' htw
              rw [segPt_eq, hr', hw', Complex.real_smul, Complex.real_smul, Complex.real_smul]
              have hne' : (tr : ℂ) - (tw : ℂ) ≠ 0 := by
                rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
              push_cast; field_simp [hne']; ring
          · exact .inl ⟨hr1, hw1⟩
        rcases hsame with ⟨hr1, hw1⟩ | ⟨hr0, hw0⟩
        · right; right; right; right; left
          have hrq : r - q = (tr - 1) • (q - p) := by
            have := eq_add_of_sub_eq' htr
            rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
          have hwq : w - q = (tw - 1) • (q - p) := by
            have := eq_add_of_sub_eq' htw
            rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
          rw [hrq, hwq, dot2_smul_left, dot2_smul_left]
          exact ⟨hcr, hcw, mul_pos (by linarith) hpos, mul_pos (by linarith) hpos⟩
        · right; right; right; right; right
          have hpr : p - r = (-tr) • (q - p) := by
            have := eq_add_of_sub_eq' htr
            rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
          have hpw : p - w = (-tw) • (q - p) := by
            have := eq_add_of_sub_eq' htw
            rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
          rw [hpr, hpw, dot2_smul_left, dot2_smul_left]
          exact ⟨hcr, hcw, mul_pos (by linarith) hpos, mul_pos (by linarith) hpos⟩
      · have hcw : cross2 (q - p) (w - p) = cross2 (q - p) (r - p) := by
          have : cross2 (q - p) (w - p) - cross2 (q - p) (r - p) = cross2 (q - p) (w - r) := by
            unfold cross2; simp; ring
          linarith
        rcases lt_or_gt_of_ne hcr with hneg | hpos
        · right; left; exact ⟨hneg, hcw ▸ hneg⟩
        · left; exact ⟨hpos, hcw ▸ hpos⟩
    · have hnotcross : ¬ SegProperCrosses p q r w := by
        rintro ⟨s, hs, t, ht, heq⟩
        exact hdisj (segPt p q s)
          ⟨⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩, ⟨t, ⟨ht.1.le, ht.2.le⟩, heq.symm⟩⟩
      rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet] at hnotcross
      push Not at hnotcross
      by_cases h1 : cross2 (q - p) (r - p) * cross2 (q - p) (w - p) < 0
      · have h2 : 0 ≤ cross2 (w - r) (p - r) * cross2 (w - r) (q - r) := hnotcross h1
        have hcp0 : cross2 (w - r) (p - r) ≠ 0 := by
          intro hz
          obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne2 hz
          have hp_out : t < 0 ∨ 1 < t := by
            by_contra h
            push Not at h
            exact hp ⟨t, ⟨h.1, h.2⟩, by rw [segPt_eq, ← ht]; ring⟩
          have hcr' : cross2 (q - p) (r - p) = -t * cross2 (q - p) (w - r) := by
            have : r - p = (-t) • (w - r) := by
              have := eq_add_of_sub_eq' ht
              rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
            rw [this, cross2_smul_right]
          have hcw' : cross2 (q - p) (w - p) = (1 - t) * cross2 (q - p) (w - r) := by
            have : w - p = (1 - t) • (w - r) := by
              have := eq_add_of_sub_eq' ht
              rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
            rw [this, cross2_smul_right]
          rw [hcr', hcw'] at h1
          have hd2 : 0 < cross2 (q - p) (w - r) ^ 2 := sq_pos_of_ne_zero hdet
          have hfac : -t * cross2 (q - p) (w - r) * ((1 - t) * cross2 (q - p) (w - r)) =
              (-t * (1 - t)) * cross2 (q - p) (w - r) ^ 2 := by ring
          have hnonneg : 0 ≤ -t * (1 - t) := by rcases hp_out with ht0 | ht1 <;> nlinarith
          nlinarith
        have hcq0 : cross2 (w - r) (q - r) ≠ 0 := by
          intro hz
          obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne2 hz
          have hq_out : t < 0 ∨ 1 < t := by
            by_contra h
            push Not at h
            exact hq ⟨t, ⟨h.1, h.2⟩, by rw [segPt_eq, ← ht]; ring⟩
          have hcr' : cross2 (q - p) (r - p) = -t * cross2 (q - p) (w - r) := by
            have : r - p = (q - p) + (-t) • (w - r) := by
              have := eq_add_of_sub_eq' ht
              rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
            rw [this, cross2_add_right, cross2_self, zero_add, cross2_smul_right]
          have hcw' : cross2 (q - p) (w - p) = (1 - t) * cross2 (q - p) (w - r) := by
            have : w - p = (q - p) + (1 - t) • (w - r) := by
              have := eq_add_of_sub_eq' ht
              rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
            rw [this, cross2_add_right, cross2_self, zero_add, cross2_smul_right]
          rw [hcr', hcw'] at h1
          have hd2 : 0 < cross2 (q - p) (w - r) ^ 2 := sq_pos_of_ne_zero hdet
          have hfac : -t * cross2 (q - p) (w - r) * ((1 - t) * cross2 (q - p) (w - r)) =
              (-t * (1 - t)) * cross2 (q - p) (w - r) ^ 2 := by ring
          have hnonneg : 0 ≤ -t * (1 - t) := by rcases hq_out with ht0 | ht1 <;> nlinarith
          nlinarith
        rcases lt_or_gt_of_ne hcp0 with hneg | hpos
        · right; right; right; left
          exact ⟨hneg, lt_of_le_of_ne (by nlinarith) hcq0⟩
        · right; right; left
          exact ⟨hpos, lt_of_le_of_ne (by nlinarith) hcq0.symm⟩
      · push Not at h1
        by_cases hcr0 : cross2 (q - p) (r - p) = 0
        · obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne1 hcr0
          have hr_out : t < 0 ∨ 1 < t := by
            by_contra h
            push Not at h
            exact hr ⟨t, ⟨h.1, h.2⟩, by rw [segPt_eq, ← ht]; ring⟩
          have hcp' : cross2 (w - r) (p - r) = t * cross2 (q - p) (w - r) := by
            have : p - r = (-t) • (q - p) := by
              have := eq_add_of_sub_eq' ht
              rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
            rw [this, cross2_smul_right, cross2_antisymm (w - r) (q - p)]; ring
          have hcq' : cross2 (w - r) (q - r) = (t - 1) * cross2 (q - p) (w - r) := by
            have : q - r = (1 - t) • (q - p) := by
              have := eq_add_of_sub_eq' ht
              rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
            rw [this, cross2_smul_right, cross2_antisymm (w - r) (q - p)]; ring
          rcases lt_or_gt_of_ne hdet with hdneg | hdpos <;> rcases hr_out with ht0 | ht1
          · right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
          · right; right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
          · right; right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
          · right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
        · by_cases hcw0 : cross2 (q - p) (w - p) = 0
          · obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne1 hcw0
            have hw_out : t < 0 ∨ 1 < t := by
              by_contra h
              push Not at h
              exact hw ⟨t, ⟨h.1, h.2⟩, by rw [segPt_eq, ← ht]; ring⟩
            have hcp' : cross2 (w - r) (p - r) = t * cross2 (q - p) (w - r) := by
              have : p - r = (w - r) + (-t) • (q - p) := by
                have := eq_add_of_sub_eq' ht
                rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
              rw [this, cross2_add_right, cross2_self, zero_add, cross2_smul_right,
                cross2_antisymm (w - r) (q - p)]; ring
            have hcq' : cross2 (w - r) (q - r) = (t - 1) * cross2 (q - p) (w - r) := by
              have : q - r = (w - r) + (1 - t) • (q - p) := by
                have := eq_add_of_sub_eq' ht
                rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
              rw [this, cross2_add_right, cross2_self, zero_add, cross2_smul_right,
                cross2_antisymm (w - r) (q - p)]; ring
            rcases lt_or_gt_of_ne hdet with hdneg | hdpos <;> rcases hw_out with ht0 | ht1
            · right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
            · right; right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
            · right; right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
            · right; right; left; rw [hcp', hcq']; exact ⟨by nlinarith, by nlinarith⟩
          · rcases lt_or_gt_of_ne hcr0 with hneg | hpos
            · right; left; exact ⟨hneg, lt_of_le_of_ne (by nlinarith) hcw0⟩
            · left; exact ⟨hpos, lt_of_le_of_ne (by nlinarith) (Ne.symm hcw0)⟩
  · intro h z ⟨⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩
    have hconv_pos : ∀ {a b u : ℝ}, 0 < a → 0 < b → u ∈ Set.Icc (0 : ℝ) 1 →
        0 < (1 - u) * a + u * b := by
      intro a b u ha hb hu
      by_cases hu0 : u = 0
      · subst hu0; linarith
      · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) ha.le, mul_pos hupos hb]
    have hz1 : cross2 (q - p) (z - p) = 0 := by
      rw [← hsz, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hz2 : cross2 (w - r) (z - r) = 0 := by
      rw [← htz, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hzr : cross2 (q - p) (z - p) =
        (1 - t) * cross2 (q - p) (r - p) + t * cross2 (q - p) (w - p) := by
      rw [← htz, segPt_eq]; unfold cross2; simp [Complex.real_smul]; ring
    have hzp : cross2 (w - r) (z - r) =
        (1 - s) * cross2 (w - r) (p - r) + s * cross2 (w - r) (q - r) := by
      rw [← hsz, segPt_eq]; unfold cross2; simp [Complex.real_smul]; ring
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · linarith [hconv_pos h1 h2 ht]
    · linarith [hconv_pos (neg_pos.mpr h1) (neg_pos.mpr h2) ht]
    · linarith [hconv_pos h1 h2 hs]
    · linarith [hconv_pos (neg_pos.mpr h1) (neg_pos.mpr h2) hs]
    · have hdz : dot2 (z - q) (q - p) ≤ 0 := by
        rw [← hsz, segPt_eq]
        have : p + s • (q - p) - q = (-(1 - s)) • (q - p) := by
          simp [Complex.real_smul]; ring
        rw [this, dot2_smul_left]
        nlinarith [hs.2, dot2_self_pos hne1]
      have hdz' : 0 < dot2 (z - q) (q - p) := by
        rw [← htz, segPt_eq]
        have : r + t • (w - r) - q = (1 - t) • (r - q) + t • (w - q) := by
          simp [Complex.real_smul]; ring
        rw [this, dot2_add_left, dot2_smul_left, dot2_smul_left]
        exact hconv_pos h1 h2 ht
      linarith
    · have hdz : dot2 (p - z) (q - p) ≤ 0 := by
        rw [← hsz, segPt_eq]
        have : p - (p + s • (q - p)) = (-s) • (q - p) := by
          simp [Complex.real_smul]
        rw [this, dot2_smul_left]
        nlinarith [hs.1, dot2_self_pos hne1]
      have hdz' : 0 < dot2 (p - z) (q - p) := by
        rw [← htz, segPt_eq]
        have : p - (r + t • (w - r)) = (1 - t) • (p - r) + t • (p - w) := by
          simp [Complex.real_smul]; ring
        rw [this, dot2_add_left, dot2_smul_left, dot2_smul_left]
        exact hconv_pos h1 h2 ht
      linarith

/-! ### 2. Planar Similarities Preserving Orthogonality and Segment Crossings -/

/-- An orientation-preserving planar similarity `z ↦ a * z + b` (`a ≠ 0`). -/
@[ext]
structure PlanarSim where
  /-- Nonzero complex scale and rotation factor. -/
  scale : ℂ
  /-- Translation offset. -/
  shift : ℂ
  /-- The scale factor is nonzero. -/
  scale_ne_zero : scale ≠ 0

namespace PlanarSim

/-- Apply a planar similarity to a point in `ℂ`. -/
def apply (f : PlanarSim) (z : ℂ) : ℂ :=
  f.scale * z + f.shift

/-- Evaluation formula for `PlanarSim.apply`. -/
theorem apply_eq (f : PlanarSim) (z : ℂ) : f.apply z = f.scale * z + f.shift := by rfl

/-- Planar similarities are injective. -/
theorem injective (f : PlanarSim) : Function.Injective f.apply := by
  intro x y h
  have h' : f.scale * (x - y) = 0 := by unfold apply at h; linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left f.scale_ne_zero)

/-- Difference of images scales by `f.scale`. -/
theorem apply_sub (f : PlanarSim) (x y : ℂ) : f.apply x - f.apply y = f.scale * (x - y) := by
  unfold apply; ring

/-- Planar similarities commute with `segPt`. -/
theorem apply_segPt (f : PlanarSim) (p q : ℂ) (t : ℝ) :
    f.apply (segPt p q t) = segPt (f.apply p) (f.apply q) t := by
  rw [segPt_eq, segPt_eq, apply_sub]
  unfold apply
  simp only [Complex.real_smul]
  ring

/-- Planar similarities scale `dot2` of differences by `dot2 f.scale f.scale`. -/
theorem dot2_mul (a u v : ℂ) : dot2 (a * u) (a * v) = dot2 a a * dot2 u v := by
  unfold dot2; simp; ring

/-- Planar similarities scale `cross2` of differences by `dot2 f.scale f.scale`. -/
theorem cross2_mul (a u v : ℂ) : cross2 (a * u) (a * v) = dot2 a a * cross2 u v := by
  unfold dot2 cross2; simp; ring

/-- Planar similarities preserve and reflect orthogonality. -/
theorem orthogonal_iff (f : PlanarSim) {p q r w : ℂ} :
    Orthogonal (f.apply q - f.apply p) (f.apply w - f.apply r) ↔ Orthogonal (q - p) (w - r) := by
  rw [apply_sub, apply_sub, Orthogonal, Orthogonal, dot2_mul]
  exact mul_eq_zero_iff_left (dot2_self_pos f.scale_ne_zero).ne'

/-- Planar similarities preserve and reflect `OnClosedSeg`. -/
theorem onClosedSeg_iff (f : PlanarSim) {p q z : ℂ} :
    OnClosedSeg (f.apply p) (f.apply q) (f.apply z) ↔ OnClosedSeg p q z := by
  constructor <;> rintro ⟨t, ht, h⟩
  · exact ⟨t, ht, f.injective (by rw [f.apply_segPt]; exact h)⟩
  · exact ⟨t, ht, by rw [← f.apply_segPt, h]⟩

/-- Planar similarities preserve and reflect `OnOpenSeg`. -/
theorem onOpenSeg_iff (f : PlanarSim) {p q z : ℂ} :
    OnOpenSeg (f.apply p) (f.apply q) (f.apply z) ↔ OnOpenSeg p q z := by
  constructor <;> rintro ⟨t, ht, h⟩
  · exact ⟨t, ht, f.injective (by rw [f.apply_segPt]; exact h)⟩
  · exact ⟨t, ht, by rw [← f.apply_segPt, h]⟩

/-- Planar similarities preserve and reflect `SegProperCrosses`. -/
theorem segProperCrosses_iff (f : PlanarSim) {p q r w : ℂ} :
    SegProperCrosses (f.apply p) (f.apply q) (f.apply r) (f.apply w) ↔
      SegProperCrosses p q r w := by
  constructor <;> rintro ⟨s, hs, t, ht, h⟩
  · exact ⟨s, hs, t, ht, f.injective (by rw [f.apply_segPt, f.apply_segPt]; exact h)⟩
  · exact ⟨s, hs, t, ht, by rw [← f.apply_segPt, ← f.apply_segPt, h]⟩

/-- Planar similarities preserve and reflect `SegRightAngleCrosses`. -/
theorem segRightAngleCrosses_iff (f : PlanarSim) {p q r w : ℂ} :
    SegRightAngleCrosses (f.apply p) (f.apply q) (f.apply r) (f.apply w) ↔
      SegRightAngleCrosses p q r w :=
  and_congr f.segProperCrosses_iff f.orthogonal_iff

/-- Normalize any two distinct points `u ≠ v` to `0` and `1`. -/
noncomputable def normalizeZeroOne {u v : ℂ} (huv : u ≠ v) : PlanarSim where
  scale := (v - u)⁻¹
  shift := -((v - u)⁻¹ * u)
  scale_ne_zero := inv_ne_zero (sub_ne_zero.mpr huv.symm)

/-- Normalization maps `u` to `0`. -/
theorem normalizeZeroOne_left {u v : ℂ} (huv : u ≠ v) :
    (normalizeZeroOne huv).apply u = 0 := by
  simp [normalizeZeroOne, apply]

/-- Normalization maps `v` to `1`. -/
theorem normalizeZeroOne_right {u v : ℂ} (huv : u ≠ v) :
    (normalizeZeroOne huv).apply v = 1 := by
  simp only [normalizeZeroOne, apply]
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  calc (v - u)⁻¹ * v + -((v - u)⁻¹ * u) = (v - u)⁻¹ * (v - u) := by ring
    _ = 1 := inv_mul_cancel₀ hne

/-- Normalize any two distinct points `u ≠ v` to `-1` and `1`. -/
noncomputable def normalizeNegOneOne {u v : ℂ} (huv : u ≠ v) : PlanarSim where
  scale := 2 * (v - u)⁻¹
  shift := -(2 * (v - u)⁻¹ * u) - 1
  scale_ne_zero := mul_ne_zero two_ne_zero (inv_ne_zero (sub_ne_zero.mpr huv.symm))

/-- Normalization maps `u` to `-1`. -/
theorem normalizeNegOneOne_left {u v : ℂ} (huv : u ≠ v) :
    (normalizeNegOneOne huv).apply u = -1 := by
  simp [normalizeNegOneOne, apply]; ring

/-- Normalization maps `v` to `1`. -/
theorem normalizeNegOneOne_right {u v : ℂ} (huv : u ≠ v) :
    (normalizeNegOneOne huv).apply v = 1 := by
  simp only [normalizeNegOneOne, apply]
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  calc 2 * (v - u)⁻¹ * v + (-(2 * (v - u)⁻¹ * u) - 1)
      = 2 * ((v - u)⁻¹ * (v - u)) - 1 := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hne]; ring

end PlanarSim

/-- Complex conjugation preserves `dot2` and reverses `cross2`. -/
theorem dot2_conj (a b : ℂ) : dot2 (starRingEnd ℂ a) (starRingEnd ℂ b) = dot2 a b := by
  unfold dot2; simp

/-- Complex conjugation negates `cross2`. -/
theorem cross2_conj (a b : ℂ) : cross2 (starRingEnd ℂ a) (starRingEnd ℂ b) = -cross2 a b := by
  unfold cross2; simp; ring

/-- Complex conjugation preserves `segPt`. -/
theorem conj_segPt (p q : ℂ) (t : ℝ) :
    starRingEnd ℂ (segPt p q t) = segPt (starRingEnd ℂ p) (starRingEnd ℂ q) t := by
  rw [segPt_eq, segPt_eq]; simp [Complex.real_smul]

/-- Complex conjugation preserves orthogonality. -/
theorem orthogonal_conj_iff {p q r w : ℂ} :
    Orthogonal (starRingEnd ℂ q - starRingEnd ℂ p) (starRingEnd ℂ w - starRingEnd ℂ r) ↔
      Orthogonal (q - p) (w - r) := by
  rw [← map_sub, ← map_sub, Orthogonal, Orthogonal, dot2_conj]

end Papers.arxiv_2308_10600

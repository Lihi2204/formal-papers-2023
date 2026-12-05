module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions for Non-Parallel Cylinder Packings (`arXiv:2310.06943`)

This module defines the Euclidean spaces `R2` and `R3`, lines in `ℝ³`, infinite circular
cylinders, cylinder packings, non-parallel cylinder packings, planar circle packings, upper and
lower asymptotic packing densities (both centered at the origin and translation-invariant),
dual cylinders and dual circle packings, and planar lattice density, matching Sections 1–3 of
Ofek Eliyahu, *On non-parallel cylinder packings* (`arXiv:2310.06943`).

## Main declarations

* `Papers.arxiv_2310_06943.R2`, `Papers.arxiv_2310_06943.R3`: Euclidean plane and 3-space.
* `Papers.arxiv_2310_06943.Line3`, `Papers.arxiv_2310_06943.lineDist`: lines in `ℝ³` and
  their Euclidean distance, together with the exact cross-product distance formula
  `lineDist_sq_eq`.
* `Papers.arxiv_2310_06943.Cylinder`, `Papers.arxiv_2310_06943.CylinderPacking`,
  `Papers.arxiv_2310_06943.CylinderPacking.IsNonParallel`: infinite circular cylinders and
  non-parallel cylinder packings.
* `Papers.arxiv_2310_06943.CirclePacking`: planar circle packings.
* `Papers.arxiv_2310_06943.upperDensity3`, `Papers.arxiv_2310_06943.lowerDensity3`,
  `Papers.arxiv_2310_06943.upperDensity2`, `Papers.arxiv_2310_06943.lowerDensity2`:
  asymptotic upper and lower densities.
* `Papers.arxiv_2310_06943.dualCylinder`, `Papers.arxiv_2310_06943.dualCirclePacking`:
  dual vertical cylinder and dual circle packing (Definitions 2.1 and 2.2).
* `Papers.arxiv_2310_06943.latticeDensity`: asymptotic point density of a lattice in `ℝ²`
  (Definition 3.1).
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real
open scoped Topology

/-- The Euclidean plane `ℝ²`. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean 3-space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a point `(x, y)` in `R2`. -/
noncomputable def mkR2 (x y : ℝ) : R2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Construct a point `(x, y, z)` in `R3`. -/
noncomputable def mkR3 (x y z : ℝ) : R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

/-- Embed the `(x, y)`-plane into `R3` at `z = 0`. -/
noncomputable def embedXY (p : R2) : R3 :=
  mkR3 (p 0) (p 1) 0

/-- Orthogonal projection of `R3` onto the `(x, y)`-plane `R2`. -/
noncomputable def projXY (p : R3) : R2 :=
  mkR2 (p 0) (p 1)

/-- Cross product of two vectors in `R3`. -/
noncomputable def cross3 (u v : R3) : R3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

@[simp]
lemma mkR2_apply_zero (x y : ℝ) : mkR2 x y 0 = x := by simp [mkR2]

@[simp]
lemma mkR2_apply_one (x y : ℝ) : mkR2 x y 1 = y := by simp [mkR2]

@[simp]
lemma mkR3_apply_zero (x y z : ℝ) : mkR3 x y z 0 = x := by simp [mkR3]

@[simp]
lemma mkR3_apply_one (x y z : ℝ) : mkR3 x y z 1 = y := by simp [mkR3]

@[simp]
lemma mkR3_apply_two (x y z : ℝ) : mkR3 x y z 2 = z := by simp [mkR3]

@[simp]
lemma embedXY_apply_zero (p : R2) : embedXY p 0 = p 0 := by simp [embedXY]

@[simp]
lemma embedXY_apply_one (p : R2) : embedXY p 1 = p 1 := by simp [embedXY]

@[simp]
lemma embedXY_apply_two (p : R2) : embedXY p 2 = 0 := by simp [embedXY]

@[simp]
lemma projXY_apply_zero (p : R3) : projXY p 0 = p 0 := by simp [projXY]

@[simp]
lemma projXY_apply_one (p : R3) : projXY p 1 = p 1 := by simp [projXY]

@[simp]
lemma projXY_embedXY (p : R2) : projXY (embedXY p) = p := by
  ext i; fin_cases i <;> simp

lemma mkR2_eta (p : R2) : mkR2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

lemma mkR3_eta (p : R3) : mkR3 (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> simp

@[simp]
lemma mkR2_zero : mkR2 0 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma mkR3_zero : mkR3 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma embedXY_zero : embedXY 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma embedXY_add (p q : R2) : embedXY (p + q) = embedXY p + embedXY q := by
  ext i; fin_cases i <;> simp [embedXY, mkR3]

@[simp]
lemma embedXY_sub (p q : R2) : embedXY (p - q) = embedXY p - embedXY q := by
  ext i; fin_cases i <;> simp [embedXY, mkR3]

@[simp]
lemma embedXY_smul (c : ℝ) (p : R2) : embedXY (c • p) = c • embedXY p := by
  ext i; fin_cases i <;> simp [embedXY, mkR3]

lemma norm_sq_R2 (p : R2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_mkR2 (x y : ℝ) : ‖mkR2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_R2]; simp

lemma norm_sq_R3 (p : R3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_mkR3 (x y z : ℝ) : ‖mkR3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_R3]; simp

lemma dist_sq_R2 (p q : R2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_R2]; simp

lemma dist_sq_R3 (p q : R3) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_R3]; simp

lemma inner_R2 (p q : R2) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma inner_R3 (p q : R3) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

@[simp]
lemma norm_embedXY (p : R2) : ‖embedXY p‖ = ‖p‖ := by
  have h1 : ‖embedXY p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R2]; simp
  nlinarith [norm_nonneg (embedXY p), norm_nonneg p]

@[simp]
lemma dist_embedXY (p q : R2) : dist (embedXY p) (embedXY q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← embedXY_sub, norm_embedXY]

lemma norm_projXY_le (p : R3) : ‖projXY p‖ ≤ ‖p‖ := by
  have h1 : ‖projXY p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_R2, norm_sq_R3]
    simp only [projXY_apply_zero, projXY_apply_one]
    nlinarith [sq_nonneg (p 2)]
  nlinarith [norm_nonneg (projXY p), norm_nonneg p]

lemma inner_self_cross3_left (u v : R3) : inner ℝ u (cross3 u v) = 0 := by
  rw [inner_R3]; simp [cross3]; ring

lemma inner_self_cross3_right (u v : R3) : inner ℝ v (cross3 u v) = 0 := by
  rw [inner_R3]; simp [cross3]; ring

lemma norm_sq_cross3 (u v : R3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_R3, norm_sq_R3, norm_sq_R3, inner_R3]
  simp [cross3]; ring

lemma cross3_eq_zero_iff (u v : R3) (hu : u ≠ 0) :
    cross3 u v = 0 ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    have hsq : ‖u‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 := by
      have h0 := norm_sq_cross3 u v
      rw [h, norm_zero, zero_pow two_ne_zero] at h0
      linarith
    have hu0 : ‖u‖ ^ 2 ≠ 0 := by positivity
    refine ⟨inner ℝ u v / ‖u‖ ^ 2, ?_⟩
    have hdiff : ‖v - (inner ℝ u v / ‖u‖ ^ 2) • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
        mul_pow, sq_abs]
      field_simp [hu0]
      rw [real_inner_comm u v]
      nlinarith [hsq]
    have hzero : ‖v - (inner ℝ u v / ‖u‖ ^ 2) • u‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [cross3] <;> ring

/-! ### Lines in `ℝ³` and Euclidean distance between lines -/

/-- A straight line in `ℝ³`, represented by a base point and a nonzero direction vector. -/
structure Line3 where
  /-- A point on the line. -/
  base : R3
  /-- A direction vector of the line. -/
  dir : R3
  /-- The direction vector is nonzero. -/
  dir_ne_zero : dir ≠ 0

/-- The point set `{base + t • dir | t ∈ ℝ}` of a line in `ℝ³`. -/
def Line3.carrier (ℓ : Line3) : Set R3 :=
  {p : R3 | ∃ t : ℝ, p = ℓ.base + t • ℓ.dir}

lemma Line3.mem_carrier_iff (ℓ : Line3) (p : R3) :
    p ∈ ℓ.carrier ↔ ∃ t : ℝ, p = ℓ.base + t • ℓ.dir := Iff.rfl

lemma Line3.base_mem_carrier (ℓ : Line3) : ℓ.base ∈ ℓ.carrier :=
  ⟨0, by simp⟩

lemma Line3.carrier_nonempty (ℓ : Line3) : ℓ.carrier.Nonempty :=
  ⟨ℓ.base, ℓ.base_mem_carrier⟩

/-- Two lines in `ℝ³` are parallel if their direction vectors are nonzero scalar multiples. -/
def Line3.IsParallel (ℓ₁ ℓ₂ : Line3) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ℓ₂.dir = c • ℓ₁.dir

lemma Line3.isParallel_iff (ℓ₁ ℓ₂ : Line3) :
    ℓ₁.IsParallel ℓ₂ ↔ ∃ c : ℝ, c ≠ 0 ∧ ℓ₂.dir = c • ℓ₁.dir := Iff.rfl

lemma Line3.isParallel_iff_cross3_eq_zero (ℓ₁ ℓ₂ : Line3) :
    ℓ₁.IsParallel ℓ₂ ↔ cross3 ℓ₁.dir ℓ₂.dir = 0 := by
  rw [Line3.isParallel_iff, cross3_eq_zero_iff ℓ₁.dir ℓ₂.dir ℓ₁.dir_ne_zero]
  constructor
  · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, hc⟩
    intro hc0
    rw [hc0, zero_smul] at hc
    exact ℓ₂.dir_ne_zero hc

lemma Line3.isParallel_symm {ℓ₁ ℓ₂ : Line3} (h : ℓ₁.IsParallel ℓ₂) : ℓ₂.IsParallel ℓ₁ := by
  rcases h with ⟨c, hc, hdir⟩
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [hdir, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Scaling a line by a nonzero real scalar `c`. -/
noncomputable def Line3.smul (c : ℝ) (_hc : c ≠ 0) (ℓ : Line3) : Line3 where
  base := c • ℓ.base
  dir := ℓ.dir
  dir_ne_zero := ℓ.dir_ne_zero

lemma Line3.carrier_smul (c : ℝ) (hc : c ≠ 0) (ℓ : Line3) :
    (ℓ.smul c hc).carrier = (fun x => c • x) '' ℓ.carrier := by
  ext p
  simp only [Line3.mem_carrier_iff, Line3.smul, Set.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨ℓ.base + (c⁻¹ * t) • ℓ.dir, ⟨c⁻¹ * t, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc]
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    exact ⟨c * t, by rw [smul_add, smul_smul]⟩

/-- Translating a line by a vector `w ∈ ℝ³`. -/
noncomputable def Line3.translate (w : R3) (ℓ : Line3) : Line3 where
  base := ℓ.base + w
  dir := ℓ.dir
  dir_ne_zero := ℓ.dir_ne_zero

lemma Line3.carrier_translate (w : R3) (ℓ : Line3) :
    (ℓ.translate w).carrier = (fun x => x + w) '' ℓ.carrier := by
  ext p
  simp only [Line3.mem_carrier_iff, Line3.translate, Set.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨ℓ.base + t • ℓ.dir, ⟨t, rfl⟩, by abel⟩
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by abel⟩

/-- Euclidean distance between two lines in `ℝ³`. -/
noncomputable def lineDist (ℓ₁ ℓ₂ : Line3) : ℝ :=
  sInf {d : ℝ | ∃ p ∈ ℓ₁.carrier, ∃ q ∈ ℓ₂.carrier, d = dist p q}

private lemma lineDist_set_nonempty (ℓ₁ ℓ₂ : Line3) :
    {d : ℝ | ∃ p ∈ ℓ₁.carrier, ∃ q ∈ ℓ₂.carrier, d = dist p q}.Nonempty :=
  ⟨dist ℓ₁.base ℓ₂.base, ℓ₁.base, ℓ₁.base_mem_carrier, ℓ₂.base, ℓ₂.base_mem_carrier, rfl⟩

private lemma lineDist_set_bddBelow (ℓ₁ ℓ₂ : Line3) :
    BddBelow {d : ℝ | ∃ p ∈ ℓ₁.carrier, ∃ q ∈ ℓ₂.carrier, d = dist p q} :=
  ⟨0, by rintro d ⟨p, _, q, _, rfl⟩; exact dist_nonneg⟩

lemma lineDist_nonneg (ℓ₁ ℓ₂ : Line3) : 0 ≤ lineDist ℓ₁ ℓ₂ :=
  le_csInf (lineDist_set_nonempty ℓ₁ ℓ₂) (by rintro d ⟨p, _, q, _, rfl⟩; exact dist_nonneg)

lemma lineDist_le_dist {ℓ₁ ℓ₂ : Line3} {p q : R3}
    (hp : p ∈ ℓ₁.carrier) (hq : q ∈ ℓ₂.carrier) :
    lineDist ℓ₁ ℓ₂ ≤ dist p q :=
  csInf_le (lineDist_set_bddBelow ℓ₁ ℓ₂) ⟨p, hp, q, hq, rfl⟩

lemma le_lineDist_iff {ℓ₁ ℓ₂ : Line3} {r : ℝ} :
    r ≤ lineDist ℓ₁ ℓ₂ ↔ ∀ p ∈ ℓ₁.carrier, ∀ q ∈ ℓ₂.carrier, r ≤ dist p q := by
  rw [lineDist, le_csInf_iff (lineDist_set_bddBelow ℓ₁ ℓ₂) (lineDist_set_nonempty ℓ₁ ℓ₂)]
  constructor
  · intro h p hp q hq; exact h (dist p q) ⟨p, hp, q, hq, rfl⟩
  · rintro h d ⟨p, hp, q, hq, rfl⟩; exact h p hp q hq

lemma lineDist_comm (ℓ₁ ℓ₂ : Line3) : lineDist ℓ₁ ℓ₂ = lineDist ℓ₂ ℓ₁ := by
  apply le_antisymm
  · rw [le_lineDist_iff]; intro q hq p hp; rw [dist_comm]; exact lineDist_le_dist hp hq
  · rw [le_lineDist_iff]; intro p hp q hq; rw [dist_comm]; exact lineDist_le_dist hq hp

lemma lineDist_smul {c : ℝ} (hc : 0 < c) (ℓ₁ ℓ₂ : Line3) :
    lineDist (ℓ₁.smul c hc.ne') (ℓ₂.smul c hc.ne') = c * lineDist ℓ₁ ℓ₂ := by
  apply le_antisymm
  · rw [← div_le_iff₀' hc, le_lineDist_iff]
    intro p hp q hq
    rw [div_le_iff₀' hc]
    have hp' : c • p ∈ (ℓ₁.smul c hc.ne').carrier := by
      rw [Line3.carrier_smul]; exact ⟨p, hp, rfl⟩
    have hq' : c • q ∈ (ℓ₂.smul c hc.ne').carrier := by
      rw [Line3.carrier_smul]; exact ⟨q, hq, rfl⟩
    calc lineDist (ℓ₁.smul c hc.ne') (ℓ₂.smul c hc.ne')
        ≤ dist (c • p) (c • q) := lineDist_le_dist hp' hq'
      _ = c * dist p q := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  · rw [le_lineDist_iff]
    intro p hp q hq
    rw [Line3.carrier_smul] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, rfl⟩
    have hd : dist (c • p₀) (c • q₀) = c * dist p₀ q₀ := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (lineDist_le_dist hp₀ hq₀) hc.le

lemma lineDist_translate_ge (w : R3) (ℓ₁ ℓ₂ : Line3) :
    lineDist ℓ₁ ℓ₂ - ‖w‖ ≤ lineDist (ℓ₁.translate w) ℓ₂ := by
  rw [le_lineDist_iff]
  intro p hp q hq
  rw [Line3.carrier_translate] at hp
  rcases hp with ⟨p₀, hp₀, rfl⟩
  have htri : dist p₀ q ≤ dist (p₀ + w) q + ‖w‖ := by
    have h1 := dist_triangle p₀ (p₀ + w) q
    have h2 : dist p₀ (p₀ + w) = ‖w‖ := by
      rw [dist_eq_norm, show p₀ - (p₀ + w) = -w by abel, norm_neg]
    linarith
  have hle := lineDist_le_dist hp₀ hq
  linarith

/-- Exact Euclidean distance formula for two non-parallel lines in `ℝ³`:
`lineDist ℓ₁ ℓ₂ = |⟨ℓ₂.base - ℓ₁.base, ℓ₁.dir × ℓ₂.dir⟩| / ‖ℓ₁.dir × ℓ₂.dir‖`. -/
theorem lineDist_eq_of_not_parallel {ℓ₁ ℓ₂ : Line3} (hnp : ¬ ℓ₁.IsParallel ℓ₂) :
    lineDist ℓ₁ ℓ₂ =
      |inner ℝ (ℓ₂.base - ℓ₁.base) (cross3 ℓ₁.dir ℓ₂.dir)| / ‖cross3 ℓ₁.dir ℓ₂.dir‖ := by
  set v₁ := ℓ₁.dir
  set v₂ := ℓ₂.dir
  set n := cross3 v₁ v₂
  have hn_ne : n ≠ 0 := by
    intro h0; exact hnp ((Line3.isParallel_iff_cross3_eq_zero ℓ₁ ℓ₂).mpr h0)
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  apply le_antisymm
  · set w := ℓ₂.base - ℓ₁.base
    set D := ‖n‖ ^ 2
    have hD_pos : 0 < D := sq_pos_of_pos hn_pos
    have hdet : ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - (inner ℝ v₁ v₂) ^ 2 = D := (norm_sq_cross3 v₁ v₂).symm
    set b₁ := inner ℝ w v₁
    set b₂ := inner ℝ w v₂
    set s := (b₁ * ‖v₂‖ ^ 2 - b₂ * inner ℝ v₁ v₂) / D
    set t := (b₁ * inner ℝ v₁ v₂ - b₂ * ‖v₁‖ ^ 2) / D
    set d := (ℓ₂.base + t • v₂) - (ℓ₁.base + s • v₁)
    have hd_eq : d = w + t • v₂ - s • v₁ := by
      simp only [d, w]; abel
    have hd_v1 : inner ℝ d v₁ = 0 := by
      rw [hd_eq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm v₁ v₂]
      simp only [conj_trivial, s, t, b₁, b₂]
      field_simp [hD_pos.ne']
      rw [← hdet]; ring
    have hd_v2 : inner ℝ d v₂ = 0 := by
      rw [hd_eq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial, s, t, b₁, b₂]
      field_simp [hD_pos.ne']
      rw [← hdet]; ring
    have hd_n : inner ℝ d n = inner ℝ w n := by
      rw [hd_eq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
      rw [inner_self_cross3_left, inner_self_cross3_right]
      simp
    have hd_norm_sq : ‖d‖ ^ 2 * ‖n‖ ^ 2 = (inner ℝ d n) ^ 2 := by
      rw [norm_sq_R3, norm_sq_R3, inner_R3]
      rw [inner_R3] at hd_v1 hd_v2
      simp only [n, cross3, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
      have hid :
          (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) *
            ((v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) ^ 2 + (v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2) ^ 2 +
              (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2) -
          (d 0 * (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) + d 1 * (v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2) +
            d 2 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) ^ 2 =
          (d 0 * v₁ 0 + d 1 * v₁ 1 + d 2 * v₁ 2) ^ 2 * (v₂ 0 ^ 2 + v₂ 1 ^ 2 + v₂ 2 ^ 2) +
          (d 0 * v₂ 0 + d 1 * v₂ 1 + d 2 * v₂ 2) ^ 2 * (v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2) -
          2 * (d 0 * v₁ 0 + d 1 * v₁ 1 + d 2 * v₁ 2) * (d 0 * v₂ 0 + d 1 * v₂ 1 + d 2 * v₂ 2) *
            (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 + v₁ 2 * v₂ 2) := by ring
      rw [hd_v1, hd_v2] at hid
      linarith
    have hd_norm : ‖d‖ = |inner ℝ w n| / ‖n‖ := by
      rw [eq_div_iff hn_pos.ne']
      have hsq : (‖d‖ * ‖n‖) ^ 2 = |inner ℝ w n| ^ 2 := by
        rw [mul_pow, sq_abs, ← hd_n, hd_norm_sq]
      have hnonneg1 : 0 ≤ ‖d‖ * ‖n‖ := mul_nonneg (norm_nonneg d) hn_pos.le
      have hnonneg2 : 0 ≤ |inner ℝ w n| := abs_nonneg _
      nlinarith [hsq]
    have hle : lineDist ℓ₁ ℓ₂ ≤ dist (ℓ₁.base + s • v₁) (ℓ₂.base + t • v₂) :=
      lineDist_le_dist ⟨s, rfl⟩ ⟨t, rfl⟩
    rw [dist_comm, dist_eq_norm] at hle
    exact hle.trans_eq hd_norm
  · rw [le_lineDist_iff]
    rintro p ⟨s, rfl⟩ q ⟨t, rfl⟩
    rw [div_le_iff₀ hn_pos]
    have hproj : inner ℝ ((ℓ₂.base + t • v₂) - (ℓ₁.base + s • v₁)) n =
        inner ℝ (ℓ₂.base - ℓ₁.base) n := by
      have heq : (ℓ₂.base + t • v₂) - (ℓ₁.base + s • v₁) =
          (ℓ₂.base - ℓ₁.base) + t • v₂ - s • v₁ := by abel
      rw [heq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_self_cross3_left, inner_self_cross3_right]
      simp
    rw [← hproj, dist_comm, dist_eq_norm]
    exact abs_real_inner_le_norm _ n

/-- Squared Euclidean distance formula for two non-parallel lines in `ℝ³`. -/
theorem lineDist_sq_eq_of_not_parallel {ℓ₁ ℓ₂ : Line3} (hnp : ¬ ℓ₁.IsParallel ℓ₂) :
    lineDist ℓ₁ ℓ₂ ^ 2 =
      (inner ℝ (ℓ₂.base - ℓ₁.base) (cross3 ℓ₁.dir ℓ₂.dir)) ^ 2 / ‖cross3 ℓ₁.dir ℓ₂.dir‖ ^ 2 := by
  rw [lineDist_eq_of_not_parallel hnp, div_pow, sq_abs]

/-! ### Cylinders, Cylinder Packings, and Circle Packings -/

/-- An infinite circular cylinder in `ℝ³` with axis `axis` and radius `radius > 0`. -/
structure Cylinder where
  /-- The axis line of the cylinder. -/
  axis : Line3
  /-- The radius of the cylinder. -/
  radius : ℝ
  /-- The radius is strictly positive. -/
  radius_pos : 0 < radius

/-- The open point set `{x ∈ ℝ³ | dist(x, axis) < radius}` of an infinite circular cylinder. -/
def Cylinder.carrier (C : Cylinder) : Set R3 :=
  {x : R3 | Metric.infDist x C.axis.carrier < C.radius}

lemma Cylinder.mem_carrier_iff (C : Cylinder) (x : R3) :
    x ∈ C.carrier ↔ Metric.infDist x C.axis.carrier < C.radius := Iff.rfl

lemma Cylinder.isOpen_carrier (C : Cylinder) : IsOpen C.carrier :=
  isOpen_lt (Metric.continuous_infDist_pt C.axis.carrier) continuous_const

lemma Cylinder.measurableSet_carrier (C : Cylinder) : MeasurableSet C.carrier :=
  C.isOpen_carrier.measurableSet

lemma Cylinder.mem_carrier_iff_exists (C : Cylinder) (x : R3) :
    x ∈ C.carrier ↔ ∃ p ∈ C.axis.carrier, dist x p < C.radius := by
  rw [Cylinder.mem_carrier_iff, Metric.infDist_lt_iff C.axis.carrier_nonempty]

/-- Two cylinders of the same radius `r` are disjoint iff their axes lie at distance `≥ 2r`. -/
theorem disjoint_cylinder_iff_lineDist {C₁ C₂ : Cylinder} (hr : C₁.radius = C₂.radius) :
    Disjoint C₁.carrier C₂.carrier ↔ 2 * C₁.radius ≤ lineDist C₁.axis C₂.axis := by
  constructor
  · intro hdisj
    rw [le_lineDist_iff]
    intro p hp q hq
    by_contra hlt
    push Not at hlt
    set m : R3 := (1 / 2 : ℝ) • (p + q)
    have hmp : dist m p = dist p q / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : m - p = (1 / 2 : ℝ) • (q - p) := by
        simp only [m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      ring
    have hmq : dist m q = dist p q / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : m - q = (1 / 2 : ℝ) • (p - q) := by
        simp only [m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hm1 : m ∈ C₁.carrier :=
      (C₁.mem_carrier_iff_exists m).mpr ⟨p, hp, by linarith⟩
    have hm2 : m ∈ C₂.carrier :=
      (C₂.mem_carrier_iff_exists m).mpr ⟨q, hq, by linarith⟩
    exact Set.disjoint_left.mp hdisj hm1 hm2
  · intro hdist
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, hxp⟩ := (C₁.mem_carrier_iff_exists x).mp hx1
    obtain ⟨q, hq, hxq⟩ := (C₂.mem_carrier_iff_exists x).mp hx2
    have hle := lineDist_le_dist hp hq
    have htri := dist_triangle_left p q x
    linarith

/-- A countable packing of congruent infinite circular cylinders in `ℝ³`. -/
structure CylinderPacking where
  /-- The sequence of cylinders `{C_i}_{i ∈ ℕ}`. -/
  cyl : ℕ → Cylinder
  /-- The common radius of all cylinders in the packing. -/
  radius : ℝ
  /-- The common radius is positive. -/
  radius_pos : 0 < radius
  /-- Every cylinder has radius equal to `radius`. -/
  radius_eq : ∀ i, (cyl i).radius = radius
  /-- The cylinders are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (cyl i).carrier (cyl j).carrier

/-- A cylinder packing is non-parallel if no two distinct cylinders have parallel axes. -/
def CylinderPacking.IsNonParallel (P : CylinderPacking) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≠ j → ¬ (P.cyl i).axis.IsParallel (P.cyl j).axis

/-- The union of all cylinders in a cylinder packing. -/
def CylinderPacking.union (P : CylinderPacking) : Set R3 :=
  ⋃ i : ℕ, (P.cyl i).carrier

lemma CylinderPacking.isOpen_union (P : CylinderPacking) : IsOpen P.union :=
  isOpen_iUnion fun i => (P.cyl i).isOpen_carrier

lemma CylinderPacking.measurableSet_union (P : CylinderPacking) : MeasurableSet P.union :=
  P.isOpen_union.measurableSet

/-- A countable packing of congruent open disks (circles) in `ℝ²`. -/
structure CirclePacking where
  /-- The centers of the disks. -/
  center : ℕ → R2
  /-- The common radius of all disks. -/
  radius : ℝ
  /-- The common radius is positive. -/
  radius_pos : 0 < radius
  /-- The open disks are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j =>
    Disjoint (Metric.ball (center i) radius) (Metric.ball (center j) radius)

/-- The union of all open disks in a circle packing. -/
noncomputable def CirclePacking.union (P : CirclePacking) : Set R2 :=
  ⋃ i : ℕ, Metric.ball (P.center i) P.radius

lemma CirclePacking.isOpen_union (P : CirclePacking) : IsOpen P.union :=
  isOpen_iUnion fun _ => isOpen_ball

lemma CirclePacking.measurableSet_union (P : CirclePacking) : MeasurableSet P.union :=
  P.isOpen_union.measurableSet

lemma disjoint_ball_iff_dist {x y : R2} {r : ℝ} :
    Disjoint (Metric.ball x r) (Metric.ball y r) ↔ 2 * r ≤ dist x y := by
  constructor
  · intro hdisj
    by_contra hlt
    push Not at hlt
    set m : R2 := (1 / 2 : ℝ) • (x + y)
    have hmx : dist m x = dist x y / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : m - x = (1 / 2 : ℝ) • (y - x) := by simp only [m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]; ring
    have hmy : dist m y = dist x y / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : m - y = (1 / 2 : ℝ) • (x - y) := by simp only [m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    exact Set.disjoint_left.mp hdisj (by rw [Metric.mem_ball, hmx]; linarith)
      (by rw [Metric.mem_ball, hmy]; linarith)
  · intro hdist
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball] at hzx hzy
    have htri := dist_triangle_left x y z
    linarith

/-! ### Volumes of Balls and Asymptotic Densities -/

lemma volume_real_ball_R2 (x : R2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = Real.pi * r ^ 2 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma volume_real_ball_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = (4 / 3 : ℝ) * Real.pi * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Volume ratio of a planar set `S ⊆ ℝ²` inside the ball `B²_r(0)`. -/
noncomputable def ballRatio2 (S : Set R2) (r : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : R2) r ∩ S) / volume.real (Metric.ball (0 : R2) r)

/-- Volume ratio of a spatial set `S ⊆ ℝ³` inside the ball `B³_r(x₀)`. -/
noncomputable def ballRatio3At (S : Set R3) (x₀ : R3) (r : ℝ) : ℝ :=
  volume.real (Metric.ball x₀ r ∩ S) / volume.real (Metric.ball (0 : R3) r)

/-- Volume ratio of a spatial set `S ⊆ ℝ³` inside the origin-centered ball `B³_r(0)`. -/
noncomputable def ballRatio3 (S : Set R3) (r : ℝ) : ℝ :=
  ballRatio3At S 0 r

lemma ballRatio2_nonneg (S : Set R2) (r : ℝ) : 0 ≤ ballRatio2 S r :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma ballRatio2_le_one (S : Set R2) (r : ℝ) : ballRatio2 S r ≤ 1 := by
  unfold ballRatio2
  by_cases hr : 0 < r
  · have hpos : 0 < volume.real (Metric.ball (0 : R2) r) := by
      rw [volume_real_ball_R2 0 hr.le]; positivity
    rw [div_le_one hpos]
    exact measureReal_mono Set.inter_subset_left Metric.isBounded_ball.measure_lt_top.ne
  · push Not at hr
    have hempty : Metric.ball (0 : R2) r = ∅ := Metric.ball_eq_empty.mpr hr
    simp [hempty]

lemma ballRatio3At_nonneg (S : Set R3) (x₀ : R3) (r : ℝ) : 0 ≤ ballRatio3At S x₀ r :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma ballRatio3At_le_one (S : Set R3) (x₀ : R3) (r : ℝ) : ballRatio3At S x₀ r ≤ 1 := by
  unfold ballRatio3At
  by_cases hr : 0 < r
  · have hpos : 0 < volume.real (Metric.ball (0 : R3) r) := by
      rw [volume_real_ball_R3 0 hr.le]; positivity
    have heq : volume.real (Metric.ball x₀ r) = volume.real (Metric.ball (0 : R3) r) := by
      rw [volume_real_ball_R3 x₀ hr.le, volume_real_ball_R3 0 hr.le]
    rw [div_le_one hpos, ← heq]
    exact measureReal_mono Set.inter_subset_left Metric.isBounded_ball.measure_lt_top.ne
  · push Not at hr
    have hempty : Metric.ball (0 : R3) r = ∅ := Metric.ball_eq_empty.mpr hr
    simp [hempty]

lemma ballRatio3_nonneg (S : Set R3) (r : ℝ) : 0 ≤ ballRatio3 S r :=
  ballRatio3At_nonneg S 0 r

lemma ballRatio3_le_one (S : Set R3) (r : ℝ) : ballRatio3 S r ≤ 1 :=
  ballRatio3At_le_one S 0 r

/-- Upper asymptotic density `δ⁺(C)` of a cylinder packing `C` in `ℝ³`. -/
noncomputable def upperDensity3 (P : CylinderPacking) : ℝ :=
  Filter.limsup (fun r : ℝ => ballRatio3 P.union r) Filter.atTop

/-- Lower asymptotic density `δ⁻(C)` of a cylinder packing `C` in `ℝ³`. -/
noncomputable def lowerDensity3 (P : CylinderPacking) : ℝ :=
  Filter.liminf (fun r : ℝ => ballRatio3 P.union r) Filter.atTop

/-- A cylinder packing `P` has density `d` if `ballRatio3 P.union r → d` as `r → ∞`. -/
def HasDensity3 (P : CylinderPacking) (d : ℝ) : Prop :=
  Filter.Tendsto (fun r : ℝ => ballRatio3 P.union r) Filter.atTop (nhds d)

/-- Upper asymptotic density `δ⁺(C̃)` of a circle packing `C̃` in `ℝ²`. -/
noncomputable def upperDensity2 (P : CirclePacking) : ℝ :=
  Filter.limsup (fun r : ℝ => ballRatio2 P.union r) Filter.atTop

/-- Lower asymptotic density `δ⁻(C̃)` of a circle packing `C̃` in `ℝ²`. -/
noncomputable def lowerDensity2 (P : CirclePacking) : ℝ :=
  Filter.liminf (fun r : ℝ => ballRatio2 P.union r) Filter.atTop

/-- A circle packing `P` has density `d` if `ballRatio2 P.union r → d` as `r → ∞`. -/
def HasDensity2 (P : CirclePacking) (d : ℝ) : Prop :=
  Filter.Tendsto (fun r : ℝ => ballRatio2 P.union r) Filter.atTop (nhds d)

/-- Translation-invariant upper density `(δ*)⁺(C)` of a cylinder packing `C` in `ℝ³`. -/
noncomputable def transUpperDensity3 (P : CylinderPacking) : ℝ :=
  Filter.limsup (fun r : ℝ => ⨆ x₀ : R3, ballRatio3At P.union x₀ r) Filter.atTop

/-- Translation-invariant lower density `(δ*)⁻(C)` of a cylinder packing `C` in `ℝ³`. -/
noncomputable def transLowerDensity3 (P : CylinderPacking) : ℝ :=
  Filter.liminf (fun r : ℝ => ⨅ x₀ : R3, ballRatio3At P.union x₀ r) Filter.atTop

lemma isBoundedUnder_le_ballRatio3 (P : CylinderPacking) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (fun r : ℝ => ballRatio3 P.union r) :=
  isBoundedUnder_of ⟨1, fun r => ballRatio3_le_one P.union r⟩

lemma isBoundedUnder_ge_ballRatio3 (P : CylinderPacking) :
    IsBoundedUnder (· ≥ ·) Filter.atTop (fun r : ℝ => ballRatio3 P.union r) :=
  isBoundedUnder_of ⟨0, fun r => ballRatio3_nonneg P.union r⟩

lemma isBoundedUnder_le_ballRatio2 (P : CirclePacking) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (fun r : ℝ => ballRatio2 P.union r) :=
  isBoundedUnder_of ⟨1, fun r => ballRatio2_le_one P.union r⟩

lemma isBoundedUnder_ge_ballRatio2 (P : CirclePacking) :
    IsBoundedUnder (· ≥ ·) Filter.atTop (fun r : ℝ => ballRatio2 P.union r) :=
  isBoundedUnder_of ⟨0, fun r => ballRatio2_nonneg P.union r⟩

lemma upperDensity3_le_one (P : CylinderPacking) : upperDensity3 P ≤ 1 := by
  unfold upperDensity3
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le Filter.atTop
    (fun r => ballRatio3_nonneg P.union r))
    (Eventually.of_forall fun r => ballRatio3_le_one P.union r)

lemma lowerDensity3_nonneg (P : CylinderPacking) : 0 ≤ lowerDensity3 P := by
  unfold lowerDensity3
  exact Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop
    (fun r => ballRatio3_le_one P.union r))
    (Eventually.of_forall fun r => ballRatio3_nonneg P.union r)

lemma lowerDensity3_le_upperDensity3 (P : CylinderPacking) :
    lowerDensity3 P ≤ upperDensity3 P :=
  Filter.liminf_le_limsup (isBoundedUnder_le_ballRatio3 P) (isBoundedUnder_ge_ballRatio3 P)

lemma upperDensity2_le_one (P : CirclePacking) : upperDensity2 P ≤ 1 := by
  unfold upperDensity2
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le Filter.atTop
    (fun r => ballRatio2_nonneg P.union r))
    (Eventually.of_forall fun r => ballRatio2_le_one P.union r)

lemma lowerDensity2_nonneg (P : CirclePacking) : 0 ≤ lowerDensity2 P := by
  unfold lowerDensity2
  exact Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop
    (fun r => ballRatio2_le_one P.union r))
    (Eventually.of_forall fun r => ballRatio2_nonneg P.union r)

lemma lowerDensity2_le_upperDensity2 (P : CirclePacking) :
    lowerDensity2 P ≤ upperDensity2 P :=
  Filter.liminf_le_limsup (isBoundedUnder_le_ballRatio2 P) (isBoundedUnder_ge_ballRatio2 P)

lemma upperDensity3_le_transUpperDensity3 (P : CylinderPacking) :
    upperDensity3 P ≤ transUpperDensity3 P := by
  unfold upperDensity3 transUpperDensity3
  apply Filter.limsup_le_limsup
  · exact Eventually.of_forall fun r =>
      le_ciSup (f := fun x₀ => ballRatio3At P.union x₀ r)
        ⟨1, by rintro _ ⟨x₀, rfl⟩; exact ballRatio3At_le_one P.union x₀ r⟩ 0
  · exact isCoboundedUnder_le_of_le Filter.atTop (fun r => ballRatio3_nonneg P.union r)
  · exact isBoundedUnder_of ⟨1, fun r =>
      ciSup_le fun x₀ => ballRatio3At_le_one P.union x₀ r⟩

lemma transLowerDensity3_le_lowerDensity3 (P : CylinderPacking) :
    transLowerDensity3 P ≤ lowerDensity3 P := by
  unfold transLowerDensity3 lowerDensity3
  apply Filter.liminf_le_liminf
  · exact Eventually.of_forall fun r =>
      ciInf_le (f := fun x₀ => ballRatio3At P.union x₀ r)
        ⟨0, by rintro _ ⟨x₀, rfl⟩; exact ballRatio3At_nonneg P.union x₀ r⟩ 0
  · exact isBoundedUnder_of ⟨0, fun r =>
      le_ciInf fun x₀ => ballRatio3At_nonneg P.union x₀ r⟩
  · exact isCoboundedUnder_ge_of_le Filter.atTop (fun r => ballRatio3_le_one P.union r)

lemma HasDensity3.upperDensity3_eq {P : CylinderPacking} {d : ℝ} (h : HasDensity3 P d) :
    upperDensity3 P = d := h.limsup_eq

lemma HasDensity3.lowerDensity3_eq {P : CylinderPacking} {d : ℝ} (h : HasDensity3 P d) :
    lowerDensity3 P = d := h.liminf_eq

lemma HasDensity2.upperDensity2_eq {P : CirclePacking} {d : ℝ} (h : HasDensity2 P d) :
    upperDensity2 P = d := h.limsup_eq

lemma HasDensity2.lowerDensity2_eq {P : CirclePacking} {d : ℝ} (h : HasDensity2 P d) :
    lowerDensity2 P = d := h.liminf_eq

/-! ### Dual Cylinders and Dual Circle Packings (Definitions 2.1 and 2.2) -/

/-- A line `ℓ` intersects the `(x, y)`-plane transversely at `embedXY A` (not contained in the
`(x, y)`-plane). -/
def AxisIntersectsXYAt (ℓ : Line3) (A : R2) : Prop :=
  embedXY A ∈ ℓ.carrier ∧ ℓ.dir 2 ≠ 0

/-- A line `ℓ` intersects the `(x, y)`-plane transversely at `embedXY A` and is perpendicular to
the ray `OA` (i.e. `⟨(A_x, A_y, 0), ℓ.dir⟩ = 0`). -/
def AxisPerpOA (ℓ : Line3) (A : R2) : Prop :=
  AxisIntersectsXYAt ℓ A ∧ inner ℝ (embedXY A) ℓ.dir = 0

/-- Vertical line through `(A_x, A_y, 0)` perpendicular to the `(x, y)`-plane. -/
noncomputable def verticalLine (A : R2) : Line3 where
  base := embedXY A
  dir := mkR3 0 0 1
  dir_ne_zero := by
    intro h
    have h2 : mkR3 0 0 1 2 = (0 : R3) 2 := by rw [h]
    simp at h2

/-- The dual vertical cylinder `C*` of a cylinder `C` whose axis intersects the `(x, y)`-plane at
`A` (Definition 2.2, `paper.tex:327-329`). -/
noncomputable def dualCylinder (C : Cylinder) (A : R2) : Cylinder where
  axis := verticalLine A
  radius := C.radius
  radius_pos := C.radius_pos

lemma dualCylinder_mem_carrier_iff (C : Cylinder) (A : R2) (x : R3) :
    x ∈ (dualCylinder C A).carrier ↔ dist (projXY x) A < C.radius := by
  rw [Cylinder.mem_carrier_iff_exists]
  constructor
  · rintro ⟨p, ⟨t, rfl⟩, hdist⟩
    have hle : dist (projXY x) A ≤ dist x (embedXY A + t • mkR3 0 0 1) := by
      have hsq : dist (projXY x) A ^ 2 ≤ dist x (embedXY A + t • mkR3 0 0 1) ^ 2 := by
        rw [dist_sq_R2, dist_sq_R3]
        simp only [projXY_apply_zero, projXY_apply_one, PiLp.add_apply, PiLp.smul_apply,
          embedXY_apply_zero, embedXY_apply_one, embedXY_apply_two, mkR3_apply_zero,
          mkR3_apply_one, mkR3_apply_two, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
        nlinarith [sq_nonneg (x 2 - t)]
      nlinarith [dist_nonneg (x := projXY x) (y := A),
        dist_nonneg (x := x) (y := embedXY A + t • mkR3 0 0 1)]
    exact hle.trans_lt hdist
  · intro hdist
    refine ⟨embedXY A + (x 2) • mkR3 0 0 1, ⟨x 2, rfl⟩, ?_⟩
    have hsq : dist x (embedXY A + (x 2) • mkR3 0 0 1) ^ 2 = dist (projXY x) A ^ 2 := by
      rw [dist_sq_R3, dist_sq_R2]
      simp only [projXY_apply_zero, projXY_apply_one, PiLp.add_apply, PiLp.smul_apply,
        embedXY_apply_zero, embedXY_apply_one, embedXY_apply_two, mkR3_apply_zero,
        mkR3_apply_one, mkR3_apply_two, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one,
        sub_self, zero_pow two_ne_zero]
    have heq : dist x (embedXY A + (x 2) • mkR3 0 0 1) = dist (projXY x) A := by
      nlinarith [dist_nonneg (x := projXY x) (y := A),
        dist_nonneg (x := x) (y := embedXY A + (x 2) • mkR3 0 0 1)]
    rw [heq]
    exact hdist

/-- The dual circle packing `C̃` in `ℝ²` of a cylinder packing `P` whose axes intersect the
`(x, y)`-plane at `A i` (Definition 2.1, `paper.tex:323-325`). Pairwise disjointness is deduced
automatically because `2r ≤ dist(ℓ_i, ℓ_j) ≤ ‖A_i - A_j‖`. -/
noncomputable def dualCirclePacking (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisIntersectsXYAt (P.cyl i).axis (A i)) : CirclePacking where
  center := A
  radius := P.radius
  radius_pos := P.radius_pos
  pairwise_disjoint := by
    intro i j hij
    rw [disjoint_ball_iff_dist]
    have hdisj := P.pairwise_disjoint hij
    have hreq : (P.cyl i).radius = (P.cyl j).radius := by rw [P.radius_eq i, P.radius_eq j]
    have hld := (disjoint_cylinder_iff_lineDist hreq).mp hdisj
    rw [P.radius_eq i] at hld
    have hle := lineDist_le_dist (hA i).1 (hA j).1
    rw [dist_embedXY] at hle
    exact hld.trans hle

/-! ### Planar Lattice Density (Definition 3.1) -/

/-- The asymptotic density `density(L) = lim_{r → ∞} |B²_r(0) ∩ L| / (π r²)` of a lattice `L` in
`ℝ²` (Definition 3.1, `paper.tex:585-590`). -/
noncomputable def latticeDensity (L : Submodule ℤ R2) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun r : ℝ => ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r ^ 2))

/-! ### Complete Public API Lemmas -/

@[simp]
lemma cross3_apply_zero (u v : R3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3]

@[simp]
lemma cross3_apply_one (u v : R3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3]

@[simp]
lemma cross3_apply_two (u v : R3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3]

@[simp]
lemma Line3.smul_base (c : ℝ) (hc : c ≠ 0) (ℓ : Line3) :
    (ℓ.smul c hc).base = c • ℓ.base := by rfl

@[simp]
lemma Line3.smul_dir (c : ℝ) (hc : c ≠ 0) (ℓ : Line3) :
    (ℓ.smul c hc).dir = ℓ.dir := by rfl

@[simp]
lemma Line3.translate_base (w : R3) (ℓ : Line3) :
    (ℓ.translate w).base = ℓ.base + w := by rfl

@[simp]
lemma Line3.translate_dir (w : R3) (ℓ : Line3) :
    (ℓ.translate w).dir = ℓ.dir := by rfl

lemma lineDist_def (ℓ₁ ℓ₂ : Line3) :
    lineDist ℓ₁ ℓ₂ = sInf {d : ℝ | ∃ p ∈ ℓ₁.carrier, ∃ q ∈ ℓ₂.carrier, d = dist p q} := by rfl

lemma CylinderPacking.isNonParallel_iff (P : CylinderPacking) :
    P.IsNonParallel ↔ ∀ ⦃i j : ℕ⦄, i ≠ j → ¬ (P.cyl i).axis.IsParallel (P.cyl j).axis := by rfl

lemma CylinderPacking.union_def (P : CylinderPacking) :
    P.union = ⋃ i : ℕ, (P.cyl i).carrier := by rfl

lemma CirclePacking.union_def (P : CirclePacking) :
    P.union = ⋃ i : ℕ, Metric.ball (P.center i) P.radius := by rfl

lemma ballRatio2_def (S : Set R2) (r : ℝ) :
    ballRatio2 S r =
      volume.real (Metric.ball (0 : R2) r ∩ S) / volume.real (Metric.ball (0 : R2) r) := by rfl

lemma ballRatio3At_def (S : Set R3) (x₀ : R3) (r : ℝ) :
    ballRatio3At S x₀ r =
      volume.real (Metric.ball x₀ r ∩ S) / volume.real (Metric.ball (0 : R3) r) := by rfl

lemma ballRatio3_def (S : Set R3) (r : ℝ) :
    ballRatio3 S r =
      volume.real (Metric.ball (0 : R3) r ∩ S) / volume.real (Metric.ball (0 : R3) r) := by rfl

lemma upperDensity3_def (P : CylinderPacking) :
    upperDensity3 P = Filter.limsup (fun r : ℝ => ballRatio3 P.union r) Filter.atTop := by rfl

lemma lowerDensity3_def (P : CylinderPacking) :
    lowerDensity3 P = Filter.liminf (fun r : ℝ => ballRatio3 P.union r) Filter.atTop := by rfl

lemma hasDensity3_iff (P : CylinderPacking) (d : ℝ) :
    HasDensity3 P d ↔ Filter.Tendsto (fun r : ℝ => ballRatio3 P.union r) Filter.atTop (nhds d) := by
  rfl

lemma upperDensity2_def (P : CirclePacking) :
    upperDensity2 P = Filter.limsup (fun r : ℝ => ballRatio2 P.union r) Filter.atTop := by rfl

lemma lowerDensity2_def (P : CirclePacking) :
    lowerDensity2 P = Filter.liminf (fun r : ℝ => ballRatio2 P.union r) Filter.atTop := by rfl

lemma hasDensity2_iff (P : CirclePacking) (d : ℝ) :
    HasDensity2 P d ↔ Filter.Tendsto (fun r : ℝ => ballRatio2 P.union r) Filter.atTop (nhds d) := by
  rfl

lemma transUpperDensity3_def (P : CylinderPacking) :
    transUpperDensity3 P =
      Filter.limsup (fun r : ℝ => ⨆ x₀ : R3, ballRatio3At P.union x₀ r) Filter.atTop := by rfl

lemma transLowerDensity3_def (P : CylinderPacking) :
    transLowerDensity3 P =
      Filter.liminf (fun r : ℝ => ⨅ x₀ : R3, ballRatio3At P.union x₀ r) Filter.atTop := by rfl

lemma axisIntersectsXYAt_iff (ℓ : Line3) (A : R2) :
    AxisIntersectsXYAt ℓ A ↔ embedXY A ∈ ℓ.carrier ∧ ℓ.dir 2 ≠ 0 := by rfl

lemma axisPerpOA_iff (ℓ : Line3) (A : R2) :
    AxisPerpOA ℓ A ↔ AxisIntersectsXYAt ℓ A ∧ inner ℝ (embedXY A) ℓ.dir = 0 := by rfl

lemma AxisPerpOA.intersects {ℓ : Line3} {A : R2} (h : AxisPerpOA ℓ A) :
    AxisIntersectsXYAt ℓ A := h.1

lemma AxisPerpOA.inner_eq_zero {ℓ : Line3} {A : R2} (h : AxisPerpOA ℓ A) :
    inner ℝ (embedXY A) ℓ.dir = 0 := h.2

@[simp]
lemma verticalLine_base (A : R2) : (verticalLine A).base = embedXY A := by
  simp [verticalLine]

@[simp]
lemma verticalLine_dir (A : R2) : (verticalLine A).dir = mkR3 0 0 1 := by
  simp [verticalLine]

lemma verticalLine_axisPerpOA (A : R2) : AxisPerpOA (verticalLine A) A := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, by simp [verticalLine]⟩
  · simp [verticalLine]
  · rw [inner_R3]; simp [verticalLine]

@[simp]
lemma dualCylinder_axis (C : Cylinder) (A : R2) : (dualCylinder C A).axis = verticalLine A := by
  simp [dualCylinder]

@[simp]
lemma dualCylinder_radius (C : Cylinder) (A : R2) : (dualCylinder C A).radius = C.radius := by
  simp [dualCylinder]

@[simp]
lemma dualCirclePacking_center (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisIntersectsXYAt (P.cyl i).axis (A i)) :
    (dualCirclePacking P A hA).center = A := by
  simp [dualCirclePacking]

@[simp]
lemma dualCirclePacking_radius (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisIntersectsXYAt (P.cyl i).axis (A i)) :
    (dualCirclePacking P A hA).radius = P.radius := by
  simp [dualCirclePacking]

lemma latticeDensity_def (L : Submodule ℤ R2) :
    latticeDensity L =
      Filter.limUnder Filter.atTop
        (fun r : ℝ =>
          ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r ^ 2)) := by rfl

end Papers.arxiv_2310_06943

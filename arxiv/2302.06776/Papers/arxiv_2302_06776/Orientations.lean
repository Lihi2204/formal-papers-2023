module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Linear Algebra and Symmetric Orientation Sets

This module defines the Euclidean plane carrier `Plane = EuclideanSpace ℝ (Fin 2)`, the planar
determinant `det2` and dot product `dot2`, and symmetric spanning orientation sets `OrientationSet`
(`C`) together with their canonical clockwise cyclic ordering `cwDir`, immediate clockwise
neighbors `cwNext` (`c_{j+1}`) and `cwPrev` (`c_{j-1}`), and open clockwise arcs `phi`
(`φ(c_j, c_k)`) from Sections 1–2 of Geva–Katz–Mitchell–Packer (`arXiv:2302.06776`,
`main.tex`).

## Main definitions

* `Plane`: The Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `det2`, `dot2`: Two-dimensional signed cross product and dot product.
* `OrientationSet`: Finite symmetric set `C` of unit orientations spanning `Plane`.
* `OrientationSet.cwDir`, `OrientationSet.cwIdx`, `OrientationSet.cwNext`,
  `OrientationSet.cwPrev`, `OrientationSet.phi`: Clockwise cyclic structure on `C`.

## Main results

* `cramer_plane`, `eq_or_eq_neg_of_det2_eq_zero`: Planar basis and collinearity lemmas.
* `OrientationSet.four_le_card`: Every symmetric spanning orientation set satisfies `4 ≤ |C|`.
* `OrientationSet.det2_cwDir_shift_neg`, `OrientationSet.det2_cwDir_shift_pos`: Determinant signs
  along clockwise and counterclockwise arcs.
* `OrientationSet.det2_delta_invariance`, `OrientationSet.det2_delta_strict_of_not_adj`: Half-plane
  sign characterizations powering Lemma 4.2 and Claim 4.
-/

public section

namespace Papers.arxiv_2302_06776

/-- The Euclidean plane `ℝ²` modeled via Mathlib's canonical `EuclideanSpace ℝ (Fin 2)`. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from its `(x, y)` coordinates. -/
public noncomputable def mkPlane (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
public theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by
  simp [mkPlane]

@[simp]
public theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by
  simp [mkPlane]

/-- Two-dimensional determinant (signed cross product) `u₀ v₁ - u₁ v₀` on `Plane`. -/
public def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Two-dimensional dot product `u₀ v₀ + u₁ v₁` on `Plane`. -/
public def dot2 (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Extensionality for vectors in `Plane` via their two coordinates. -/
public theorem plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Squared Euclidean norm on `Plane` in terms of coordinates. -/
public theorem norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- Characterization of unit vectors in `Plane` via `u₀² + u₁² = 1`. -/
public theorem norm_eq_one_iff (u : Plane) : ‖u‖ = 1 ↔ u 0 ^ 2 + u 1 ^ 2 = 1 := by
  constructor
  · intro h
    have hsq := norm_sq_eq u
    rw [h] at hsq
    linarith
  · intro h
    have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_eq, h]
    nlinarith [norm_nonneg u]

/-- Antisymmetry of `det2`. -/
public theorem det2_antisymm (u v : Plane) : det2 u v = -det2 v u := by
  simp only [det2]; ring

@[simp]
public theorem det2_self (u : Plane) : det2 u u = 0 := by
  simp only [det2]; ring

@[simp]
public theorem det2_zero_left (v : Plane) : det2 0 v = 0 := by
  simp only [det2, PiLp.zero_apply]; ring

@[simp]
public theorem det2_zero_right (u : Plane) : det2 u 0 = 0 := by
  simp only [det2, PiLp.zero_apply]; ring

@[simp]
public theorem det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  simp only [det2, PiLp.neg_apply]; ring

@[simp]
public theorem det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  simp only [det2, PiLp.neg_apply]; ring

/-- Left additivity of `det2`. -/
public theorem det2_add_left (u₁ u₂ v : Plane) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2, PiLp.add_apply]; ring

/-- Right additivity of `det2`. -/
public theorem det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2, PiLp.add_apply]; ring

/-- Left subtraction linearity of `det2`. -/
public theorem det2_sub_left (u₁ u₂ v : Plane) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2, PiLp.sub_apply]; ring

/-- Right subtraction linearity of `det2`. -/
public theorem det2_sub_right (u v₁ v₂ : Plane) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2, PiLp.sub_apply]; ring

@[simp]
public theorem det2_smul_left (a : ℝ) (u v : Plane) : det2 (a • u) v = a * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
public theorem det2_smul_right (a : ℝ) (u v : Plane) : det2 u (a • v) = a * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

/-- Symmetry of `dot2`. -/
public theorem dot2_comm (u v : Plane) : dot2 u v = dot2 v u := by
  simp only [dot2]; ring

/-- Self dot product equals the sum of squared coordinates. -/
public theorem dot2_self (u : Plane) : dot2 u u = u 0 ^ 2 + u 1 ^ 2 := by
  simp only [dot2]; ring

/-- Self dot product of a unit vector is `1`. -/
public theorem dot2_self_of_norm_one {u : Plane} (hu : ‖u‖ = 1) : dot2 u u = 1 := by
  rw [dot2_self, ← norm_eq_one_iff]
  exact hu

/-- Left additivity of `dot2`. -/
public theorem dot2_add_left (u₁ u₂ v : Plane) : dot2 (u₁ + u₂) v = dot2 u₁ v + dot2 u₂ v := by
  simp only [dot2, PiLp.add_apply]; ring

/-- Right additivity of `dot2`. -/
public theorem dot2_add_right (u v₁ v₂ : Plane) : dot2 u (v₁ + v₂) = dot2 u v₁ + dot2 u v₂ := by
  simp only [dot2, PiLp.add_apply]; ring

/-- Left subtraction linearity of `dot2`. -/
public theorem dot2_sub_left (u₁ u₂ v : Plane) : dot2 (u₁ - u₂) v = dot2 u₁ v - dot2 u₂ v := by
  simp only [dot2, PiLp.sub_apply]; ring

/-- Right subtraction linearity of `dot2`. -/
public theorem dot2_sub_right (u v₁ v₂ : Plane) : dot2 u (v₁ - v₂) = dot2 u v₁ - dot2 u v₂ := by
  simp only [dot2, PiLp.sub_apply]; ring

@[simp]
public theorem dot2_smul_left (a : ℝ) (u v : Plane) : dot2 (a • u) v = a * dot2 u v := by
  simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
public theorem dot2_smul_right (a : ℝ) (u v : Plane) : dot2 u (a • v) = a * dot2 u v := by
  simp only [dot2, PiLp.smul_apply, smul_eq_mul]; ring

/-- Cramer's rule in `Plane`: any pair `(u, v)` with `det2 u v ≠ 0` forms a basis of `Plane`. -/
public theorem cramer_plane {u v : Plane} (huv : det2 u v ≠ 0) (w : Plane) :
    w = (det2 w v / det2 u v) • u + (det2 u w / det2 u v) • v := by
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff huv]
    unfold det2; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff huv]
    unfold det2; ring

/-- Uniqueness of coordinates in a planar basis `(u, v)` with `det2 u v ≠ 0`. -/
public theorem coords_unique_of_det2_ne_zero {u v : Plane} (huv : det2 u v ≠ 0)
    {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ • u + b₁ • v = a₂ • u + b₂ • v) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : det2 (a₁ • u + b₁ • v) v = det2 (a₂ • u + b₂ • v) v := congrArg (det2 · v) h
  have h2 : det2 u (a₁ • u + b₁ • v) = det2 u (a₂ • u + b₂ • v) := congrArg (det2 u ·) h
  simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right,
    det2_self, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨mul_right_cancel₀ huv h1, mul_right_cancel₀ huv h2⟩

/-- Two vectors with `det2 u v = 0` and `u ≠ 0` are collinear. -/
public theorem exists_smul_of_det2_eq_zero {u v : Plane} (hu : u ≠ 0) (hdet : det2 u v = 0) :
    ∃ t : ℝ, v = t • u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h0
    apply hu
    apply plane_ext
    · simp only [PiLp.zero_apply]; nlinarith
    · simp only [PiLp.zero_apply]; nlinarith
  have hd : u 0 * v 1 = u 1 * v 0 := by unfold det2 at hdet; linarith
  refine ⟨dot2 u v / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
  apply plane_ext
  · simp only [PiLp.smul_apply, smul_eq_mul, dot2]
    field_simp [hsq]
    have hrel : u 0 * (u 1 * v 1) = u 1 ^ 2 * v 0 := by
      calc u 0 * (u 1 * v 1) = u 1 * (u 0 * v 1) := by ring
        _ = u 1 * (u 1 * v 0) := by rw [hd]
        _ = u 1 ^ 2 * v 0 := by ring
    linarith
  · simp only [PiLp.smul_apply, smul_eq_mul, dot2]
    field_simp [hsq]
    have hrel : u 1 * (u 0 * v 0) = u 0 ^ 2 * v 1 := by
      calc u 1 * (u 0 * v 0) = u 0 * (u 1 * v 0) := by ring
        _ = u 0 * (u 0 * v 1) := by rw [← hd]
        _ = u 0 ^ 2 * v 1 := by ring
    linarith

/-- Two unit vectors in `Plane` with `det2 u v = 0` are equal or antipodal. -/
public theorem eq_or_eq_neg_of_det2_eq_zero {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hdet : det2 u v = 0) : v = u ∨ v = -u := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  obtain ⟨t, rfl⟩ := exists_smul_of_det2_eq_zero hu0 hdet
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hv with rfl | rfl
  · left; simp
  · right; simp

/-- Nonzero scalar multiple of a unit vector `u` recovers the scalar via `dot2`. -/
public theorem smul_eq_of_det2_eq_zero {u v : Plane} (hu : ‖u‖ = 1) (hdet : det2 u v = 0) :
    v = (dot2 u v) • u := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  obtain ⟨t, rfl⟩ := exists_smul_of_det2_eq_zero hu0 hdet
  rw [dot2_smul_right, dot2_self_of_norm_one hu, mul_one]

/-- Lagrange's identity in `ℝ²`: `(dot2 u v)² + (det2 u v)² = (u₀² + u₁²)(v₀² + v₁²)`. -/
public theorem dot2_sq_add_det2_sq (u v : Plane) :
    dot2 u v ^ 2 + det2 u v ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  simp only [dot2, det2]; ring

/-- Right semicircle predicate used to canonically split antipodal pairs of unit vectors:
`(x > 0) ∨ (x = 0 ∧ y > 0)`. -/
public def inRightSemicircle (u : Plane) : Prop :=
  0 < u 0 ∨ (u 0 = 0 ∧ 0 < u 1)

private theorem inRightSemicircle_iff_not_neg {u : Plane} (hu : ‖u‖ = 1) :
    inRightSemicircle u ↔ ¬inRightSemicircle (-u) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := (norm_eq_one_iff u).mp hu
  simp only [inRightSemicircle, PiLp.neg_apply]
  constructor
  · rintro (h | ⟨h0, h1⟩) (hn | ⟨hn0, hn1⟩) <;> linarith
  · intro h
    push Not at h
    rcases lt_trichotomy (u 0) 0 with hlt | heq | hgt
    · linarith [h.1]
    · right
      refine ⟨heq, ?_⟩
      have h1ne : u 1 ≠ 0 := by
        intro h1; rw [heq, h1] at hsq; norm_num at hsq
      rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
      · exfalso
        have := h.2 (by linarith)
        linarith
      · exact h1gt
    · left; exact hgt

private theorem det2_neg_iff_y_gt_on_rightSemicircle {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hru : inRightSemicircle u) (hrv : inRightSemicircle v) :
    det2 u v < 0 ↔ v 1 < u 1 := by
  have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := (norm_eq_one_iff u).mp hu
  have hvsq : v 0 ^ 2 + v 1 ^ 2 = 1 := (norm_eq_one_iff v).mp hv
  have hu0 : 0 ≤ u 0 := by rcases hru with h | ⟨h, _⟩ <;> linarith
  have hv0 : 0 ≤ v 0 := by rcases hrv with h | ⟨h, _⟩ <;> linarith
  have hdet_eq : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl
  constructor
  · intro hdet
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hsq_eq : u 0 ^ 2 = v 0 ^ 2 := by rw [heq] at husq; linarith
      have hx : u 0 = v 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hu0) (sub_nonneg.2 hv0)]
      rw [hdet_eq, hx, heq] at hdet
      linarith
    · rcases hrv with hv_pos | ⟨hv_zero, hv_y⟩
      · rcases hru with hu_pos | ⟨hu_zero, hu_y⟩
        · have h1 : (u 0 * v 1) ^ 2 - (u 1 * v 0) ^ 2 = v 1 ^ 2 - u 1 ^ 2 := by
            nlinarith [husq, hvsq]
          rcases le_or_gt 0 (u 1) with hu1 | hu1
          · have hv1 : 0 < v 1 := by linarith
            nlinarith [mul_pos hu_pos hv1]
          · rcases le_or_gt 0 (v 1) with hv1 | hv1
            · nlinarith [mul_nonneg hu0 hv1, mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu1) hv0]
            · have : u 0 * v 1 + u 1 * v 0 < 0 := by
                nlinarith [mul_neg_of_pos_of_neg hu_pos hv1, mul_neg_of_neg_of_pos hu1 hv_pos]
              nlinarith
        · have : u 1 = 1 := by nlinarith
          nlinarith
      · have hv1 : v 1 = 1 := by nlinarith
        rw [hdet_eq, hv_zero, hv1] at hdet
        nlinarith
  · intro hlt
    rcases hru with hu_pos | ⟨hu_zero, hu_y⟩
    · rcases hrv with hv_pos | ⟨hv_zero, hv_y⟩
      · have h1 : (u 0 * v 1) ^ 2 - (u 1 * v 0) ^ 2 = v 1 ^ 2 - u 1 ^ 2 := by
          nlinarith [husq, hvsq]
        rcases le_or_gt 0 (v 1) with hv1 | hv1
        · have hu1 : 0 < u 1 := by linarith
          have hsum : 0 < u 0 * v 1 + u 1 * v 0 := by
            nlinarith [mul_nonneg hu0 hv1, mul_pos hu1 hv_pos]
          nlinarith
        · rcases le_or_gt 0 (u 1) with hu1 | hu1
          · nlinarith [mul_neg_of_pos_of_neg hu_pos hv1, mul_nonneg hu1 hv0]
          · have hsum : u 0 * v 1 + u 1 * v 0 < 0 := by
              nlinarith [mul_neg_of_pos_of_neg hu_pos hv1, mul_neg_of_neg_of_pos hu1 hv_pos]
            nlinarith
      · have : v 1 = 1 := by nlinarith
        nlinarith
    · have hu1 : u 1 = 1 := by nlinarith
      rcases hrv with hv_pos | ⟨hv_zero, hv_y⟩
      · rw [hdet_eq, hu_zero, hu1]; linarith
      · have : v 1 = 1 := by nlinarith
        linarith

private theorem eq_of_y_eq_on_rightSemicircle {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hru : inRightSemicircle u) (hrv : inRightSemicircle v) (hy : u 1 = v 1) :
    u = v := by
  have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := (norm_eq_one_iff u).mp hu
  have hvsq : v 0 ^ 2 + v 1 ^ 2 = 1 := (norm_eq_one_iff v).mp hv
  have hu0 : 0 ≤ u 0 := by rcases hru with h | ⟨h, _⟩ <;> linarith
  have hv0 : 0 ≤ v 0 := by rcases hrv with h | ⟨h, _⟩ <;> linarith
  apply plane_ext
  · have hsq_eq : u 0 ^ 2 = v 0 ^ 2 := by rw [hy] at husq; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hu0) (sub_nonneg.2 hv0)]
  · exact hy

/-- A finite symmetric set `C` of unit orientations in `Plane` that spans the plane
(`main.tex:107`). -/
public structure OrientationSet where
  /-- The finite set of unit direction vectors. -/
  dirs : Finset Plane
  /-- Every orientation in `C` is a unit vector on the circle centered at the origin. -/
  unit_mem : ∀ c ∈ dirs, ‖c‖ = 1
  /-- Symmetry: the opposite orientation `-c` belongs to `C` for every `c ∈ C`. -/
  neg_mem : ∀ c ∈ dirs, -c ∈ dirs
  /-- Spanning: any two points `p, q` are connected by a two-link (or shorter) `C`-oriented path. -/
  spans : ∀ p q : Plane, ∃ (c₁ c₂ : Plane) (t₁ t₂ : ℝ),
    c₁ ∈ dirs ∧ c₂ ∈ dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ q = p + t₁ • c₁ + t₂ • c₂

namespace OrientationSet

variable (C : OrientationSet)

/-- Cardinality `|C|` of the orientation set. -/
public abbrev card : ℕ := C.dirs.card

/-- Every orientation in `C` is nonzero. -/
public theorem ne_zero_of_mem {c : Plane} (hc : c ∈ C.dirs) : c ≠ 0 := by
  intro h
  have hu := C.unit_mem c hc
  rw [h, norm_zero] at hu
  norm_num at hu

/-- No orientation in `C` equals its opposite. -/
public theorem neg_ne_self_of_mem {c : Plane} (hc : c ∈ C.dirs) : -c ≠ c := by
  intro h
  apply C.ne_zero_of_mem hc
  apply plane_ext
  · have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp only [PiLp.neg_apply, PiLp.zero_apply] at h0 ⊢; linarith
  · have h1 := congrArg (fun v : Plane ↦ v 1) h
    simp only [PiLp.neg_apply, PiLp.zero_apply] at h1 ⊢; linarith

/-- The subset of orientations lying in the right semicircle `x > 0 ∨ (x = 0 ∧ y > 0)`. -/
public noncomputable def halfDirs : Finset Plane := by
  classical
  exact C.dirs.filter inRightSemicircle

/-- Half the cardinality of `C`, i.e., the number of antipodal pairs. -/
public noncomputable def halfCard : ℕ := C.halfDirs.card

/-- Membership in `C.halfDirs`. -/
public theorem mem_halfDirs_iff {c : Plane} :
    c ∈ C.halfDirs ↔ c ∈ C.dirs ∧ inRightSemicircle c := by
  classical
  simp [halfDirs]

/-- For every `c ∈ C.dirs`, either `c ∈ C.halfDirs` or `-c ∈ C.halfDirs`, and not both. -/
public theorem mem_halfDirs_xor_neg {c : Plane} (hc : c ∈ C.dirs) :
    (c ∈ C.halfDirs ∧ -c ∉ C.halfDirs) ∨ (c ∉ C.halfDirs ∧ -c ∈ C.halfDirs) := by
  have hiff := inRightSemicircle_iff_not_neg (C.unit_mem c hc)
  by_cases hr : inRightSemicircle c
  · left
    exact ⟨(C.mem_halfDirs_iff).2 ⟨hc, hr⟩, fun h ↦ hiff.mp hr ((C.mem_halfDirs_iff).1 h).2⟩
  · right
    have hnr : inRightSemicircle (-c) := by
      by_contra h
      exact hr (hiff.mpr h)
    exact ⟨fun h ↦ hr ((C.mem_halfDirs_iff).1 h).2,
      (C.mem_halfDirs_iff).2 ⟨C.neg_mem c hc, hnr⟩⟩

/-- `C.dirs` is the disjoint union of `C.halfDirs` and its negation. -/
public theorem dirs_eq_halfDirs_union_neg :
    C.dirs = C.halfDirs ∪ C.halfDirs.image Neg.neg := by
  classical
  ext c
  constructor
  · intro hc
    rcases C.mem_halfDirs_xor_neg hc with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-c, h2, neg_neg c⟩)
  · intro h
    rcases Finset.mem_union.1 h with h1 | h2
    · exact (C.mem_halfDirs_iff.1 h1).1
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
      exact C.neg_mem u (C.mem_halfDirs_iff.1 hu).1

/-- `C.halfDirs` and its negation are disjoint. -/
public theorem disjoint_halfDirs_neg : Disjoint C.halfDirs (C.halfDirs.image Neg.neg) := by
  classical
  rw [Finset.disjoint_left]
  intro c hc hneg
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hneg
  have hiff := inRightSemicircle_iff_not_neg (C.unit_mem u (C.mem_halfDirs_iff.1 hu).1)
  exact hiff.mp (C.mem_halfDirs_iff.1 hu).2 (C.mem_halfDirs_iff.1 hc).2

/-- The cardinality of `C` is twice `C.halfCard`. -/
public theorem card_eq_two_mul_halfCard : C.card = 2 * C.halfCard := by
  classical
  unfold card halfCard
  rw [C.dirs_eq_halfDirs_union_neg, Finset.card_union_of_disjoint C.disjoint_halfDirs_neg,
    Finset.card_image_of_injective _ neg_injective, two_mul]

/-- Every orientation set contains two linearly independent orientations (`det2 u v ≠ 0`). -/
public theorem exists_det2_ne_zero : ∃ u ∈ C.dirs, ∃ v ∈ C.dirs, det2 u v ≠ 0 := by
  obtain ⟨c₁, c₂, t₁, t₂, hc₁, hc₂, _, _, hq⟩ := C.spans 0 (mkPlane 1 0)
  by_cases hdet : det2 c₁ c₂ = 0
  · let perp : Plane := mkPlane (-c₁ 1) (c₁ 0)
    obtain ⟨d₁, d₂, s₁, s₂, hd₁, hd₂, _, _, hp⟩ := C.spans 0 perp
    by_cases h1 : det2 c₁ d₁ ≠ 0
    · exact ⟨c₁, hc₁, d₁, hd₁, h1⟩
    · push Not at h1
      by_cases h2 : det2 c₁ d₂ ≠ 0
      · exact ⟨c₁, hc₁, d₂, hd₂, h2⟩
      · push Not at h2
        exfalso
        have hdetp : det2 c₁ perp = 0 := by
          rw [hp, zero_add, det2_add_right, det2_smul_right, det2_smul_right, h1, h2]
          ring
        have hsq : det2 c₁ perp = c₁ 0 ^ 2 + c₁ 1 ^ 2 := by
          simp only [det2, perp, mkPlane_apply_zero, mkPlane_apply_one]; ring
        have hu1 := (norm_eq_one_iff c₁).mp (C.unit_mem c₁ hc₁)
        linarith
  · exact ⟨c₁, hc₁, c₂, hc₂, hdet⟩

/-- Every orientation set has at least two antipodal pairs (`halfCard ≥ 2`). -/
public theorem two_le_halfCard : 2 ≤ C.halfCard := by
  obtain ⟨u, hu, v, hv, hdet⟩ := C.exists_det2_ne_zero
  have hu' : ∃ u' ∈ C.halfDirs, u' = u ∨ u' = -u := by
    rcases C.mem_halfDirs_xor_neg hu with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨u, h, Or.inl rfl⟩
    · exact ⟨-u, h, Or.inr rfl⟩
  have hv' : ∃ v' ∈ C.halfDirs, v' = v ∨ v' = -v := by
    rcases C.mem_halfDirs_xor_neg hv with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨-v, h, Or.inr rfl⟩
  obtain ⟨u', hu'm, hu'eq⟩ := hu'
  obtain ⟨v', hv'm, hv'eq⟩ := hv'
  have hne : u' ≠ v' := by
    intro heq
    have huv_eq : u = v ∨ u = -v := by
      rcases hu'eq with rfl | rfl <;> rcases hv'eq with rfl | rfl
      · exact Or.inl heq
      · exact Or.inr heq
      · exact Or.inr (neg_eq_iff_eq_neg.1 heq)
      · exact Or.inl (neg_injective heq)
    rcases huv_eq with rfl | rfl
    · exact hdet (det2_self _)
    · exact hdet (by simp)
  exact Finset.one_lt_card.2 ⟨u', hu'm, v', hv'm, hne⟩

/-- Every orientation set has at least four orientations (`|C| ≥ 4`). -/
public theorem four_le_card : 4 ≤ C.card := by
  rw [C.card_eq_two_mul_halfCard]
  have := C.two_le_halfCard
  omega

/-- The set of negated `y`-coordinates of `C.halfDirs`, strictly ordered in `ℝ`. -/
private noncomputable def negYs : Finset ℝ := by
  classical
  exact C.halfDirs.image (fun u : Plane ↦ -u 1)

private theorem card_negYs : C.negYs.card = C.halfCard := by
  classical
  unfold negYs halfCard
  apply Finset.card_image_of_injOn
  intro u hu v hv h
  have hy : u 1 = v 1 := by linarith
  exact eq_of_y_eq_on_rightSemicircle
    (C.unit_mem u (C.mem_halfDirs_iff.1 hu).1)
    (C.unit_mem v (C.mem_halfDirs_iff.1 hv).1)
    (C.mem_halfDirs_iff.1 hu).2
    (C.mem_halfDirs_iff.1 hv).2 hy

/-- Clockwise enumeration of the right semicircle `C.halfDirs` by decreasing `y`-coordinate. -/
public noncomputable def halfDir (k : Fin C.halfCard) : Plane := by
  classical
  have hy : (C.negYs.orderEmbOfFin C.card_negYs k) ∈ C.negYs :=
    Finset.orderEmbOfFin_mem C.negYs C.card_negYs k
  exact (Finset.mem_image.1 hy).choose

private theorem halfDir_mem (k : Fin C.halfCard) : C.halfDir k ∈ C.halfDirs := by
  classical
  have hy : (C.negYs.orderEmbOfFin C.card_negYs k) ∈ C.negYs :=
    Finset.orderEmbOfFin_mem C.negYs C.card_negYs k
  exact (Finset.mem_image.1 hy).choose_spec.1

private theorem halfDir_neg_y (k : Fin C.halfCard) :
    -(C.halfDir k 1) = C.negYs.orderEmbOfFin C.card_negYs k := by
  classical
  have hy : (C.negYs.orderEmbOfFin C.card_negYs k) ∈ C.negYs :=
    Finset.orderEmbOfFin_mem C.negYs C.card_negYs k
  exact (Finset.mem_image.1 hy).choose_spec.2

private theorem halfDir_y_strictAnti {i j : Fin C.halfCard} (hij : i < j) :
    C.halfDir j 1 < C.halfDir i 1 := by
  have h1 := C.halfDir_neg_y i
  have h2 := C.halfDir_neg_y j
  have hlt : C.negYs.orderEmbOfFin C.card_negYs i < C.negYs.orderEmbOfFin C.card_negYs j :=
    (C.negYs.orderEmbOfFin C.card_negYs).strictMono hij
  linarith

private theorem halfDir_injective : Function.Injective C.halfDir := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso; have := C.halfDir_y_strictAnti hlt; rw [hij] at this; exact lt_irrefl _ this
  · rfl
  · exfalso; have := C.halfDir_y_strictAnti hgt; rw [hij] at this; exact lt_irrefl _ this

private theorem halfDir_surjective {u : Plane} (hu : u ∈ C.halfDirs) :
    ∃ k : Fin C.halfCard, C.halfDir k = u := by
  classical
  have hmem : -u 1 ∈ C.negYs := Finset.mem_image.2 ⟨u, hu, rfl⟩
  have hrange : -u 1 ∈ Set.range (C.negYs.orderEmbOfFin C.card_negYs) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨k, hk⟩ := hrange
  refine ⟨k, eq_of_y_eq_on_rightSemicircle
    (C.unit_mem _ (C.mem_halfDirs_iff.1 (C.halfDir_mem k)).1)
    (C.unit_mem _ (C.mem_halfDirs_iff.1 hu).1)
    (C.mem_halfDirs_iff.1 (C.halfDir_mem k)).2
    (C.mem_halfDirs_iff.1 hu).2 ?_⟩
  have := C.halfDir_neg_y k
  linarith

/-- Canonical clockwise cyclic enumeration `cwDir : Fin (2 * C.halfCard) → Plane` of `C.dirs`,
satisfying `cwDir (k + m) = -cwDir k`. -/
public noncomputable def cwDir (k : Fin (2 * C.halfCard)) : Plane :=
  if h : k.1 < C.halfCard then
    C.halfDir ⟨k.1, h⟩
  else
    -C.halfDir ⟨k.1 - C.halfCard, by omega⟩

/-- Every `C.cwDir k` belongs to `C.dirs`. -/
public theorem cwDir_mem (k : Fin (2 * C.halfCard)) : C.cwDir k ∈ C.dirs := by
  unfold cwDir
  split_ifs with h
  · exact (C.mem_halfDirs_iff.1 (C.halfDir_mem ⟨k.1, h⟩)).1
  · exact C.neg_mem _ (C.mem_halfDirs_iff.1 (C.halfDir_mem ⟨k.1 - C.halfCard, by omega⟩)).1

/-- `C.cwDir` is injective. -/
public theorem cwDir_injective : Function.Injective C.cwDir := by
  intro i j hij
  unfold cwDir at hij
  split_ifs at hij with hi hj hj
  · have := C.halfDir_injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · exfalso
    have h1 := C.halfDir_mem ⟨i.1, hi⟩
    have h2 := C.halfDir_mem ⟨j.1 - C.halfCard, by omega⟩
    have hdisj := C.disjoint_halfDirs_neg
    rw [Finset.disjoint_left] at hdisj
    exact hdisj h1 (hij ▸ Finset.mem_image.2 ⟨_, h2, rfl⟩)
  · exfalso
    have h1 := C.halfDir_mem ⟨i.1 - C.halfCard, by omega⟩
    have h2 := C.halfDir_mem ⟨j.1, hj⟩
    have hdisj := C.disjoint_halfDirs_neg
    rw [Finset.disjoint_left] at hdisj
    exact hdisj h2 (hij.symm ▸ Finset.mem_image.2 ⟨_, h1, rfl⟩)
  · have hneg := neg_injective hij
    have := C.halfDir_injective hneg
    have hval : i.1 - C.halfCard = j.1 - C.halfCard := by
      simpa using congrArg Fin.val this
    exact Fin.ext (by omega)

/-- Every orientation in `C.dirs` appears in the clockwise enumeration `C.cwDir`. -/
public theorem cwDir_surjective {c : Plane} (hc : c ∈ C.dirs) :
    ∃ k : Fin (2 * C.halfCard), C.cwDir k = c := by
  rcases C.mem_halfDirs_xor_neg hc with ⟨h1, _⟩ | ⟨_, h2⟩
  · obtain ⟨k, hk⟩ := C.halfDir_surjective h1
    refine ⟨⟨k.1, by omega⟩, ?_⟩
    simp [cwDir, k.2, hk]
  · obtain ⟨k, hk⟩ := C.halfDir_surjective h2
    refine ⟨⟨k.1 + C.halfCard, by omega⟩, ?_⟩
    have hnot : ¬ (k.1 + C.halfCard < C.halfCard) := by omega
    simp only [cwDir, hnot, ↓reduceDIte]
    have hsub : (⟨k.1 + C.halfCard - C.halfCard, by omega⟩ : Fin C.halfCard) = k := by
      ext; dsimp; omega
    rw [hsub, hk, neg_neg]

/-- Shift an index `k : Fin (2 * C.halfCard)` forward by `d` steps modulo `2 * C.halfCard`. -/
public noncomputable def shiftIdx (k : Fin (2 * C.halfCard)) (d : ℕ) : Fin (2 * C.halfCard) :=
  ⟨(k.1 + d) % (2 * C.halfCard), Nat.mod_lt _ (by have := C.two_le_halfCard; omega)⟩

/-- Shifting by `C.halfCard` steps produces the opposite orientation `-C.cwDir k`. -/
public theorem cwDir_shift_half (k : Fin (2 * C.halfCard)) :
    C.cwDir (C.shiftIdx k C.halfCard) = -C.cwDir k := by
  unfold cwDir shiftIdx
  by_cases h : k.1 < C.halfCard
  · have hmod : (k.1 + C.halfCard) % (2 * C.halfCard) = k.1 + C.halfCard :=
      Nat.mod_eq_of_lt (by omega)
    simp only [h, ↓reduceDIte, hmod]
    have hnot : ¬ (k.1 + C.halfCard < C.halfCard) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 2
    ext; dsimp; omega
  · have hmod : (k.1 + C.halfCard) % (2 * C.halfCard) = k.1 - C.halfCard := by
      have hk := k.2
      have h1 : k.1 + C.halfCard = (k.1 - C.halfCard) + 2 * C.halfCard := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [h, ↓reduceDIte, hmod]
    have hlt : k.1 - C.halfCard < C.halfCard := by omega
    simp only [hlt, ↓reduceDIte, neg_neg]

/-- Clockwise steps `1 ≤ d < m` have strictly negative determinant. -/
public theorem det2_cwDir_shift_neg (k : Fin (2 * C.halfCard)) {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d < C.halfCard) :
    det2 (C.cwDir k) (C.cwDir (C.shiftIdx k d)) < 0 := by
  have hm := C.two_le_halfCard
  have hk2 := k.2
  by_cases hk : k.1 < C.halfCard
  · have hmod : (k.1 + d) % (2 * C.halfCard) = k.1 + d := Nat.mod_eq_of_lt (by omega)
    by_cases hkd : k.1 + d < C.halfCard
    · simp only [cwDir, shiftIdx, hk, hmod, hkd, ↓reduceDIte]
      have h1 := C.halfDir_mem ⟨k.1, hk⟩
      have h2 := C.halfDir_mem ⟨k.1 + d, hkd⟩
      exact (det2_neg_iff_y_gt_on_rightSemicircle
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h1).1)
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h2).1)
        (C.mem_halfDirs_iff.1 h1).2
        (C.mem_halfDirs_iff.1 h2).2).2
        (C.halfDir_y_strictAnti (show (⟨k.1, hk⟩ : Fin C.halfCard) < ⟨k.1 + d, hkd⟩ by
          simp [Fin.lt_def]; omega))
    · simp only [cwDir, shiftIdx, hk, hmod, hkd, ↓reduceDIte, det2_neg_right]
      have hlt : (⟨k.1 + d - C.halfCard, by omega⟩ : Fin C.halfCard) < ⟨k.1, hk⟩ := by
        simp [Fin.lt_def]; omega
      have h1 := C.halfDir_mem ⟨k.1 + d - C.halfCard, by omega⟩
      have h2 := C.halfDir_mem ⟨k.1, hk⟩
      have hneg := (det2_neg_iff_y_gt_on_rightSemicircle
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h1).1)
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h2).1)
        (C.mem_halfDirs_iff.1 h1).2
        (C.mem_halfDirs_iff.1 h2).2).2 (C.halfDir_y_strictAnti hlt)
      rw [det2_antisymm] at hneg
      linarith
  · let k' : Fin (2 * C.halfCard) := ⟨k.1 - C.halfCard, by omega⟩
    have hk'eq : C.cwDir k = -C.cwDir k' := by
      have : C.shiftIdx k' C.halfCard = k := by
        ext; simp only [shiftIdx, k']; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [← this, C.cwDir_shift_half]
    have hshift : C.cwDir (C.shiftIdx k d) = -C.cwDir (C.shiftIdx k' d) := by
      have : C.shiftIdx (C.shiftIdx k' d) C.halfCard = C.shiftIdx k d := by
        ext
        simp only [shiftIdx, k']
        rw [Nat.mod_add_mod]
        have h1 : k.1 - C.halfCard + d + C.halfCard = k.1 + d := by omega
        rw [h1]
      rw [← this, C.cwDir_shift_half]
    rw [hk'eq, hshift, det2_neg_left, det2_neg_right, neg_neg]
    have hk'lt : k'.1 < C.halfCard := by simp only [k']; omega
    have hmod : (k'.1 + d) % (2 * C.halfCard) = k'.1 + d := Nat.mod_eq_of_lt (by omega)
    by_cases hkd : k'.1 + d < C.halfCard
    · simp only [cwDir, shiftIdx, hk'lt, hmod, hkd, ↓reduceDIte]
      have h1 := C.halfDir_mem ⟨k'.1, hk'lt⟩
      have h2 := C.halfDir_mem ⟨k'.1 + d, hkd⟩
      exact (det2_neg_iff_y_gt_on_rightSemicircle
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h1).1)
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h2).1)
        (C.mem_halfDirs_iff.1 h1).2
        (C.mem_halfDirs_iff.1 h2).2).2
        (C.halfDir_y_strictAnti (show (⟨k'.1, hk'lt⟩ : Fin C.halfCard) < ⟨k'.1 + d, hkd⟩ by
          simp [Fin.lt_def]; omega))
    · simp only [cwDir, shiftIdx, hk'lt, hmod, hkd, ↓reduceDIte, det2_neg_right]
      have hlt : (⟨k'.1 + d - C.halfCard, by omega⟩ : Fin C.halfCard) < ⟨k'.1, hk'lt⟩ := by
        simp [Fin.lt_def]; omega
      have h1 := C.halfDir_mem ⟨k'.1 + d - C.halfCard, by omega⟩
      have h2 := C.halfDir_mem ⟨k'.1, hk'lt⟩
      have hneg := (det2_neg_iff_y_gt_on_rightSemicircle
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h1).1)
        (C.unit_mem _ (C.mem_halfDirs_iff.1 h2).1)
        (C.mem_halfDirs_iff.1 h1).2
        (C.mem_halfDirs_iff.1 h2).2).2 (C.halfDir_y_strictAnti hlt)
      rw [det2_antisymm] at hneg
      linarith

/-- Counterclockwise steps `m < d < 2m` have strictly positive determinant. -/
public theorem det2_cwDir_shift_pos (k : Fin (2 * C.halfCard)) {d : ℕ}
    (hd1 : C.halfCard < d) (hd2 : d < 2 * C.halfCard) :
    0 < det2 (C.cwDir k) (C.cwDir (C.shiftIdx k d)) := by
  have h1 : C.shiftIdx k d = C.shiftIdx (C.shiftIdx k (d - C.halfCard)) C.halfCard := by
    ext
    simp only [shiftIdx]
    rw [Nat.mod_add_mod]
    have : k.1 + (d - C.halfCard) + C.halfCard = k.1 + d := by omega
    rw [this]
  rw [h1, C.cwDir_shift_half, det2_neg_right]
  have hneg := C.det2_cwDir_shift_neg k (d := d - C.halfCard) (by omega) (by omega)
  linarith

/-- Clockwise index of an orientation `c ∈ C.dirs` (default `0` if `c ∉ C.dirs`). -/
public noncomputable def cwIdx (c : Plane) : Fin (2 * C.halfCard) := by
  classical
  exact if h : c ∈ C.dirs then (C.cwDir_surjective h).choose
    else ⟨0, by have := C.two_le_halfCard; omega⟩

/-- Recovering `c` from `C.cwIdx c` for `c ∈ C.dirs`. -/
public theorem cwDir_cwIdx {c : Plane} (hc : c ∈ C.dirs) : C.cwDir (C.cwIdx c) = c := by
  classical
  simp only [cwIdx, hc, ↓reduceDIte]
  exact (C.cwDir_surjective hc).choose_spec

/-- Recovering `k` from `C.cwDir k`. -/
public theorem cwIdx_cwDir (k : Fin (2 * C.halfCard)) : C.cwIdx (C.cwDir k) = k :=
  C.cwDir_injective (C.cwDir_cwIdx (C.cwDir_mem k))

/-- Immediate clockwise successor `c_{j+1}` in `C` (`main.tex:132`). -/
public noncomputable def cwNext (c : Plane) : Plane :=
  C.cwDir (C.shiftIdx (C.cwIdx c) 1)

/-- Immediate clockwise predecessor `c_{j-1}` in `C` (`main.tex:132`). -/
public noncomputable def cwPrev (c : Plane) : Plane :=
  C.cwDir (C.shiftIdx (C.cwIdx c) (2 * C.halfCard - 1))

/-- Open clockwise arc `φ(c_j, c_k)` of orientations strictly between `c_j` and `c_k`
in clockwise order (`main.tex:132`). -/
public noncomputable def phi (c₁ c₂ : Plane) : Finset Plane := by
  classical
  let i₁ := (C.cwIdx c₁).1
  let i₂ := (C.cwIdx c₂).1
  let dist := (i₂ + 2 * C.halfCard - i₁) % (2 * C.halfCard)
  exact C.dirs.filter fun v ↦
    let dv := ((C.cwIdx v).1 + 2 * C.halfCard - i₁) % (2 * C.halfCard)
    0 < dv ∧ dv < dist

/-- `C.cwNext c` belongs to `C.dirs`. -/
public theorem cwNext_mem (c : Plane) : C.cwNext c ∈ C.dirs := C.cwDir_mem _

/-- `C.cwPrev c` belongs to `C.dirs`. -/
public theorem cwPrev_mem (c : Plane) : C.cwPrev c ∈ C.dirs := C.cwDir_mem _

/-- `C.cwIdx (-c)` is `C.cwIdx c` shifted by `C.halfCard`. -/
public theorem cwIdx_neg {c : Plane} (hc : c ∈ C.dirs) :
    C.cwIdx (-c) = C.shiftIdx (C.cwIdx c) C.halfCard := by
  apply C.cwDir_injective
  rw [C.cwDir_cwIdx (C.neg_mem c hc), C.cwDir_shift_half, C.cwDir_cwIdx hc]

/-- `C.cwNext` commutes with negation: `(-c)_{+1} = -(c_{+1})`. -/
public theorem cwNext_neg {c : Plane} (hc : c ∈ C.dirs) : C.cwNext (-c) = -C.cwNext c := by
  unfold cwNext
  rw [C.cwIdx_neg hc]
  have h1 : C.shiftIdx (C.shiftIdx (C.cwIdx c) C.halfCard) 1 =
      C.shiftIdx (C.shiftIdx (C.cwIdx c) 1) C.halfCard := by
    ext; simp only [shiftIdx, Nat.mod_add_mod]; ring_nf
  rw [h1, C.cwDir_shift_half]

/-- `C.cwPrev` commutes with negation: `(-c)_{-1} = -(c_{-1})`. -/
public theorem cwPrev_neg {c : Plane} (hc : c ∈ C.dirs) : C.cwPrev (-c) = -C.cwPrev c := by
  unfold cwPrev
  rw [C.cwIdx_neg hc]
  have h1 : C.shiftIdx (C.shiftIdx (C.cwIdx c) C.halfCard) (2 * C.halfCard - 1) =
      C.shiftIdx (C.shiftIdx (C.cwIdx c) (2 * C.halfCard - 1)) C.halfCard := by
    ext; simp only [shiftIdx, Nat.mod_add_mod]; ring_nf
  rw [h1, C.cwDir_shift_half]

/-- `C.cwPrev` is left inverse to `C.cwNext` on `C.dirs`. -/
public theorem cwPrev_cwNext {c : Plane} (hc : c ∈ C.dirs) : C.cwPrev (C.cwNext c) = c := by
  have hm := C.two_le_halfCard
  unfold cwPrev cwNext
  rw [C.cwIdx_cwDir]
  have h1 : C.shiftIdx (C.shiftIdx (C.cwIdx c) 1) (2 * C.halfCard - 1) = C.cwIdx c := by
    ext
    simp only [shiftIdx]
    rw [Nat.mod_add_mod]
    have h2 : (C.cwIdx c).1 + 1 + (2 * C.halfCard - 1) = (C.cwIdx c).1 + 2 * C.halfCard := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (C.cwIdx c).2]
  rw [h1, C.cwDir_cwIdx hc]

/-- `C.cwNext` is left inverse to `C.cwPrev` on `C.dirs`. -/
public theorem cwNext_cwPrev {c : Plane} (hc : c ∈ C.dirs) : C.cwNext (C.cwPrev c) = c := by
  have hm := C.two_le_halfCard
  unfold cwNext cwPrev
  rw [C.cwIdx_cwDir]
  have h1 : C.shiftIdx (C.shiftIdx (C.cwIdx c) (2 * C.halfCard - 1)) 1 = C.cwIdx c := by
    ext
    simp only [shiftIdx]
    rw [Nat.mod_add_mod]
    have h2 : (C.cwIdx c).1 + (2 * C.halfCard - 1) + 1 = (C.cwIdx c).1 + 2 * C.halfCard := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (C.cwIdx c).2]
  rw [h1, C.cwDir_cwIdx hc]

/-- `det2 c (C.cwNext c) < 0` for `c ∈ C.dirs`. -/
public theorem det2_cwNext_neg {c : Plane} (hc : c ∈ C.dirs) : det2 c (C.cwNext c) < 0 := by
  have hm := C.two_le_halfCard
  have h := C.det2_cwDir_shift_neg (C.cwIdx c) (d := 1) le_rfl (by omega)
  rwa [C.cwDir_cwIdx hc] at h

/-- `0 < det2 c (C.cwPrev c)` for `c ∈ C.dirs`. -/
public theorem det2_cwPrev_pos {c : Plane} (hc : c ∈ C.dirs) : 0 < det2 c (C.cwPrev c) := by
  have hm := C.two_le_halfCard
  have h := C.det2_cwDir_shift_pos (C.cwIdx c) (d := 2 * C.halfCard - 1) (by omega) (by omega)
  rwa [C.cwDir_cwIdx hc] at h

/-- Cyclic clockwise distance from `c₁` to `c₂` in `{0, ..., 2m - 1}`. -/
public noncomputable def cwDist (c₁ c₂ : Plane) : ℕ :=
  ((C.cwIdx c₂).1 + 2 * C.halfCard - (C.cwIdx c₁).1) % (2 * C.halfCard)

/-- `C.cwDir` shifted by `C.cwDist c₁ c₂` reaches `c₂`. -/
public theorem cwDir_shift_cwDist {c₁ c₂ : Plane} (hc₂ : c₂ ∈ C.dirs) :
    C.cwDir (C.shiftIdx (C.cwIdx c₁) (C.cwDist c₁ c₂)) = c₂ := by
  have hm := C.two_le_halfCard
  have hi1 := (C.cwIdx c₁).2
  have hi2 := (C.cwIdx c₂).2
  have h : C.shiftIdx (C.cwIdx c₁) (C.cwDist c₁ c₂) = C.cwIdx c₂ := by
    ext
    simp only [shiftIdx, cwDist]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : (C.cwIdx c₁).1 + ((C.cwIdx c₂).1 + 2 * C.halfCard - (C.cwIdx c₁).1) =
        (C.cwIdx c₂).1 + 2 * C.halfCard := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
  rw [h, C.cwDir_cwIdx hc₂]

/-- `C.cwDist c₁ c₂ < 2 * C.halfCard`. -/
public theorem cwDist_lt (c₁ c₂ : Plane) : C.cwDist c₁ c₂ < 2 * C.halfCard :=
  Nat.mod_lt _ (by have := C.two_le_halfCard; omega)

/-- `C.cwDist c (-c) = C.halfCard`. -/
public theorem cwDist_neg {c : Plane} (hc : c ∈ C.dirs) : C.cwDist c (-c) = C.halfCard := by
  have hm := C.two_le_halfCard
  have hi := (C.cwIdx c).2
  unfold cwDist
  rw [C.cwIdx_neg hc]
  simp only [shiftIdx]
  by_cases hlt : (C.cwIdx c).1 + C.halfCard < 2 * C.halfCard
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : (C.cwIdx c).1 + C.halfCard + 2 * C.halfCard - (C.cwIdx c).1 =
        C.halfCard + 2 * C.halfCard := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hmod : ((C.cwIdx c).1 + C.halfCard) % (2 * C.halfCard) =
        (C.cwIdx c).1 + C.halfCard - 2 * C.halfCard := by
      have h1 : (C.cwIdx c).1 + C.halfCard =
          ((C.cwIdx c).1 + C.halfCard - 2 * C.halfCard) + 2 * C.halfCard := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : (C.cwIdx c).1 + C.halfCard - 2 * C.halfCard + 2 * C.halfCard - (C.cwIdx c).1 =
        C.halfCard := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

/-- `C.cwDist c v = 0 ↔ v = c` for `c, v ∈ C.dirs`. -/
public theorem cwDist_eq_zero_iff {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs) :
    C.cwDist c v = 0 ↔ v = c := by
  constructor
  · intro h0
    have h := C.cwDir_shift_cwDist (c₁ := c) hv
    rw [h0] at h
    have hs : C.shiftIdx (C.cwIdx c) 0 = C.cwIdx c := by
      ext; simp [shiftIdx, Nat.mod_eq_of_lt (C.cwIdx c).2]
    rw [hs, C.cwDir_cwIdx hc] at h
    exact h.symm
  · rintro rfl
    unfold cwDist
    have hi := (C.cwIdx v).2
    have h1 : (C.cwIdx v).1 + 2 * C.halfCard - (C.cwIdx v).1 = 2 * C.halfCard := by omega
    rw [h1, Nat.mod_self]

/-- `C.cwDist c v = C.halfCard ↔ v = -c` for `c, v ∈ C.dirs`. -/
public theorem cwDist_eq_half_iff {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs) :
    C.cwDist c v = C.halfCard ↔ v = -c := by
  constructor
  · intro hm
    have h := C.cwDir_shift_cwDist (c₁ := c) hv
    rw [hm, C.cwDir_shift_half, C.cwDir_cwIdx hc] at h
    exact h.symm
  · rintro rfl
    exact C.cwDist_neg hc

/-- Clockwise half-arc characterization: `det2 c v < 0 ↔ 0 < cwDist c v ∧ cwDist c v < halfCard`. -/
public theorem det2_neg_iff_cwDist {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs) :
    det2 c v < 0 ↔ 0 < C.cwDist c v ∧ C.cwDist c v < C.halfCard := by
  have hdlt := C.cwDist_lt c v
  constructor
  · intro hdet
    by_contra h
    have hcases : C.cwDist c v = 0 ∨ C.cwDist c v = C.halfCard ∨ C.halfCard < C.cwDist c v := by
      omega
    rcases hcases with h0 | hm | hgt
    · rw [(C.cwDist_eq_zero_iff hc hv).1 h0, det2_self] at hdet; linarith
    · rw [(C.cwDist_eq_half_iff hc hv).1 hm, det2_neg_right, det2_self, neg_zero] at hdet
      linarith
    · have hpos := C.det2_cwDir_shift_pos (C.cwIdx c) hgt hdlt
      rw [C.cwDir_cwIdx hc, C.cwDir_shift_cwDist hv] at hpos
      linarith
  · rintro ⟨h1, h2⟩
    have hneg := C.det2_cwDir_shift_neg (C.cwIdx c) h1 h2
    rwa [C.cwDir_cwIdx hc, C.cwDir_shift_cwDist hv] at hneg

/-- Counterclockwise half-arc characterization: `0 < det2 c v ↔ halfCard < cwDist c v`. -/
public theorem det2_pos_iff_cwDist {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs) :
    0 < det2 c v ↔ C.halfCard < C.cwDist c v := by
  have hdlt := C.cwDist_lt c v
  constructor
  · intro hdet
    by_contra h
    have hcases : C.cwDist c v = 0 ∨ C.cwDist c v = C.halfCard ∨
        (0 < C.cwDist c v ∧ C.cwDist c v < C.halfCard) := by omega
    rcases hcases with h0 | hm | hlt
    · rw [(C.cwDist_eq_zero_iff hc hv).1 h0, det2_self] at hdet; linarith
    · rw [(C.cwDist_eq_half_iff hc hv).1 hm, det2_neg_right, det2_self, neg_zero] at hdet
      linarith
    · have hneg := (C.det2_neg_iff_cwDist hc hv).2 hlt
      linarith
  · intro hgt
    have hpos := C.det2_cwDir_shift_pos (C.cwIdx c) hgt hdlt
    rwa [C.cwDir_cwIdx hc, C.cwDir_shift_cwDist hv] at hpos

/-- `v ∈ φ(c, -c) ↔ det2 c v < 0` for `c, v ∈ C.dirs`. -/
public theorem mem_phi_self_neg_iff {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs) :
    v ∈ C.phi c (-c) ↔ det2 c v < 0 := by
  classical
  simp only [phi, Finset.mem_filter]
  have h1 : ((C.cwIdx (-c)).1 + 2 * C.halfCard - (C.cwIdx c).1) % (2 * C.halfCard) = C.halfCard :=
    C.cwDist_neg hc
  rw [h1]
  exact ⟨fun ⟨_, h0, hlt⟩ ↦ (C.det2_neg_iff_cwDist hc hv).2 ⟨h0, hlt⟩,
    fun h ↦ ⟨hv, (C.det2_neg_iff_cwDist hc hv).1 h⟩⟩

/-- `v ∈ φ(-c, c) ↔ 0 < det2 c v` for `c, v ∈ C.dirs`. -/
public theorem mem_phi_neg_self_iff {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs) :
    v ∈ C.phi (-c) c ↔ 0 < det2 c v := by
  have h := C.mem_phi_self_neg_iff (C.neg_mem c hc) hv
  rw [neg_neg, det2_neg_left] at h
  rw [h]
  constructor <;> intro h' <;> linarith

/-- Key left boundary inequality for `Δ_a` (excluding `v = -c`): for `c, v ∈ C.dirs`,
if `0 < det2 c v ∨ v = c ∨ v = C.cwNext c`, then `det2 (C.cwNext (-c)) v ≤ 0`. -/
public theorem det2_cwNext_neg_le_zero {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs)
    (h : 0 < det2 c v ∨ v = c ∨ v = C.cwNext c) : det2 (C.cwNext (-c)) v ≤ 0 := by
  have hm := C.two_le_halfCard
  rcases h with hpos | rfl | rfl
  · have hd1 : C.halfCard < C.cwDist c v := (C.det2_pos_iff_cwDist hc hv).1 hpos
    have hd2 : C.cwDist c v < 2 * C.halfCard := C.cwDist_lt c v
    have hidx : C.cwIdx (C.cwNext (-c)) = C.shiftIdx (C.cwIdx c) (C.halfCard + 1) := by
      unfold cwNext
      rw [C.cwIdx_cwDir, C.cwIdx_neg hc]
      ext; simp only [shiftIdx, Nat.mod_add_mod]; ring_nf
    let d := C.cwDist c v - (C.halfCard + 1)
    have hshift : C.cwDir (C.shiftIdx (C.cwIdx (C.cwNext (-c))) d) = v := by
      rw [hidx]
      have h2 : C.shiftIdx (C.shiftIdx (C.cwIdx c) (C.halfCard + 1)) d =
          C.shiftIdx (C.cwIdx c) (C.cwDist c v) := by
        ext
        simp only [shiftIdx, d]
        rw [Nat.mod_add_mod]
        have : (C.cwIdx c).1 + (C.halfCard + 1) + (C.cwDist c v - (C.halfCard + 1)) =
            (C.cwIdx c).1 + C.cwDist c v := by omega
        rw [this]
      rw [h2, C.cwDir_shift_cwDist hv]
    by_cases hd0 : d = 0
    · have hveq : v = C.cwNext (-c) := by
        rw [← hshift, hd0]
        have hs : C.shiftIdx (C.cwIdx (C.cwNext (-c))) 0 = C.cwIdx (C.cwNext (-c)) := by
          ext; simp [shiftIdx, Nat.mod_eq_of_lt (C.cwIdx _).2]
        rw [hs, C.cwDir_cwIdx (C.cwNext_mem _)]
      rw [hveq, det2_self]
    · have hneg := C.det2_cwDir_shift_neg (C.cwIdx (C.cwNext (-c))) (d := d) (by omega) (by omega)
      rw [C.cwDir_cwIdx (C.cwNext_mem _), hshift] at hneg
      linarith
  · rw [C.cwNext_neg hc, det2_neg_left, det2_antisymm]
    have := C.det2_cwNext_neg hc; linarith
  · rw [C.cwNext_neg hc, det2_neg_left, det2_self, neg_zero]

/-- Key right boundary inequality for `Δ_a`: for `c, v ∈ C.dirs`,
if `det2 c v < 0 ∨ v = c ∨ v = C.cwPrev c`, then `0 ≤ det2 (C.cwPrev (-c)) v`. -/
public theorem det2_cwPrev_neg_ge_zero {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs)
    (h : det2 c v < 0 ∨ v = c ∨ v = C.cwPrev c) : 0 ≤ det2 (C.cwPrev (-c)) v := by
  have hm := C.two_le_halfCard
  rcases h with hneg | rfl | rfl
  · have ⟨hd1, hd2⟩ := (C.det2_neg_iff_cwDist hc hv).1 hneg
    have hidx : C.cwIdx (C.cwPrev (-c)) = C.shiftIdx (C.cwIdx c) (C.halfCard - 1) := by
      unfold cwPrev
      rw [C.cwIdx_cwDir, C.cwIdx_neg hc]
      ext
      simp only [shiftIdx]
      rw [Nat.mod_add_mod]
      have : (C.cwIdx c).1 + C.halfCard + (2 * C.halfCard - 1) =
          ((C.cwIdx c).1 + (C.halfCard - 1)) + 2 * C.halfCard := by omega
      rw [this, Nat.add_mod_right]
    by_cases hdeq : C.cwDist c v = C.halfCard - 1
    · have hveq : v = C.cwPrev (-c) := by
        rw [← C.cwDir_shift_cwDist (c₁ := c) hv, hdeq, ← hidx, C.cwDir_cwIdx (C.cwPrev_mem _)]
      rw [hveq, det2_self]
    · let d := 2 * C.halfCard - (C.halfCard - 1 - C.cwDist c v)
      have hshift : C.cwDir (C.shiftIdx (C.cwIdx (C.cwPrev (-c))) d) = v := by
        rw [hidx]
        have h2 : C.shiftIdx (C.shiftIdx (C.cwIdx c) (C.halfCard - 1)) d =
            C.shiftIdx (C.cwIdx c) (C.cwDist c v) := by
          ext
          simp only [shiftIdx, d]
          rw [Nat.mod_add_mod]
          have : (C.cwIdx c).1 + (C.halfCard - 1) +
              (2 * C.halfCard - (C.halfCard - 1 - C.cwDist c v)) =
              (C.cwIdx c).1 + C.cwDist c v + 2 * C.halfCard := by omega
          rw [this, Nat.add_mod_right]
        rw [h2, C.cwDir_shift_cwDist hv]
      have hpos := C.det2_cwDir_shift_pos (C.cwIdx (C.cwPrev (-c))) (d := d) (by omega) (by omega)
      rw [C.cwDir_cwIdx (C.cwPrev_mem _), hshift] at hpos
      linarith
  · rw [C.cwPrev_neg hc, det2_neg_left, det2_antisymm]
    have := C.det2_cwPrev_pos hc; linarith
  · rw [C.cwPrev_neg hc, det2_neg_left, det2_self, neg_zero]

/-- All three adjacent directions `{c_{a-1}, c_a, c_{a+1}}` satisfy BOTH `Δ_a` half-plane
invariance inequalities `det2 (cwNext (-c)) v ≤ 0` and `0 ≤ det2 (cwPrev (-c)) v`. -/
public theorem det2_delta_invariance {c v : Plane} (hc : c ∈ C.dirs)
    (hv : v = C.cwPrev c ∨ v = c ∨ v = C.cwNext c) :
    det2 (C.cwNext (-c)) v ≤ 0 ∧ 0 ≤ det2 (C.cwPrev (-c)) v := by
  constructor
  · rcases hv with rfl | rfl | rfl
    · exact C.det2_cwNext_neg_le_zero hc (C.cwPrev_mem c) (Or.inl (C.det2_cwPrev_pos hc))
    · exact C.det2_cwNext_neg_le_zero hc hc (Or.inr (Or.inl rfl))
    · exact C.det2_cwNext_neg_le_zero hc (C.cwNext_mem c) (Or.inr (Or.inr rfl))
  · rcases hv with rfl | rfl | rfl
    · exact C.det2_cwPrev_neg_ge_zero hc (C.cwPrev_mem c) (Or.inr (Or.inr rfl))
    · exact C.det2_cwPrev_neg_ge_zero hc hc (Or.inr (Or.inl rfl))
    · exact C.det2_cwPrev_neg_ge_zero hc (C.cwNext_mem c) (Or.inl (C.det2_cwNext_neg hc))

/-- Strict interior characterization for Lemma 4.2: if `v ∈ C.dirs` and
`v ∉ {C.cwPrev c, c, C.cwNext c}`, then `-v` lies strictly inside one of the two half-planes of
`Δ_a` (`det2 (cwNext (-c)) (-v) < 0 ∨ 0 < det2 (cwPrev (-c)) (-v)`). -/
public theorem det2_delta_strict_of_not_adj {c v : Plane} (hc : c ∈ C.dirs) (hv : v ∈ C.dirs)
    (h1 : v ≠ C.cwPrev c) (h2 : v ≠ c) (h3 : v ≠ C.cwNext c) :
    det2 (C.cwNext (-c)) (-v) < 0 ∨ 0 < det2 (C.cwPrev (-c)) (-v) := by
  have hnv : -v ∈ C.dirs := C.neg_mem v hv
  have hnv_ne1 : -v ≠ C.cwPrev (-c) :=
    fun h ↦ h1 (by rw [C.cwPrev_neg hc] at h; exact neg_injective h)
  have hnv_ne2 : -v ≠ -c := fun h ↦ h2 (neg_injective h)
  have hnv_ne3 : -v ≠ C.cwNext (-c) :=
    fun h ↦ h3 (by rw [C.cwNext_neg hc] at h; exact neg_injective h)
  rcases lt_trichotomy (det2 c (-v)) 0 with hlt | heq | hgt
  · right
    have hge := C.det2_cwPrev_neg_ge_zero hc hnv (Or.inl hlt)
    refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
    rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem _ (C.cwPrev_mem _))
        (C.unit_mem _ hnv) h0.symm with he | he
    · exact hnv_ne1 he
    · rw [C.cwPrev_neg hc, neg_neg] at he
      rw [he] at hlt
      linarith [C.det2_cwPrev_pos hc]
  · rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem c hc) (C.unit_mem _ hnv) heq with he | he
    · left
      rw [he, C.cwNext_neg hc, det2_neg_left, det2_antisymm]
      linarith [C.det2_cwNext_neg hc]
    · exact absurd he hnv_ne2
  · left
    have hle := C.det2_cwNext_neg_le_zero hc hnv (Or.inl hgt)
    refine lt_of_le_of_ne hle (fun h0 ↦ ?_)
    rcases eq_or_eq_neg_of_det2_eq_zero (C.unit_mem _ (C.cwNext_mem _))
        (C.unit_mem _ hnv) h0 with he | he
    · exact hnv_ne3 he
    · rw [C.cwNext_neg hc, neg_neg] at he
      rw [he] at hgt
      linarith [C.det2_cwNext_neg hc]

end OrientationSet

end Papers.arxiv_2302_06776

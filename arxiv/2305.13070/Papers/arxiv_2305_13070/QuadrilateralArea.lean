module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Planar Convex Quadrilaterals, Subdivision Strip Areas, and Cones

Foundational geometry and linear-algebraic definitions for Mushkarov and Nikolov, *Areas associated
to a quadrilateral* (`arXiv:2305.13070v1`, Sections 1–3): planar signed determinant `planarDet`,
convex quadrilaterals `IsCCWConvexQuad` and `IsConvexQuad` in `EuclideanSpace ℝ (Fin 2)`, affine
subdivision points `subdivPoint` of opposite sides `AB` and `CD` in positive ratios `p` and `p'`,
strip quadrilateral areas `stripArea`, prefix and suffix cross-weights `prefixWeight` (`s_i`) and
`suffixWeight` (`t_i`), open positive cones (`OpenRay`, `OpenAngle`, `OpenTrihedralAngle`), and
the exact cone-union characterization of area-attainable tuples `AreaAttainableFin`.

## Main declarations

* `Papers.arxiv_2305_13070.planarDet`: signed 2D determinant on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2305_13070.IsCCWConvexQuad`, `Papers.arxiv_2305_13070.IsConvexQuad`: strictly
  convex counter-clockwise and arbitrary planar quadrilaterals.
* `Papers.arxiv_2305_13070.subdivPoint`, `Papers.arxiv_2305_13070.quadArea`,
  `Papers.arxiv_2305_13070.stripArea`: subdivision points and strip quadrilateral areas.
* `Papers.arxiv_2305_13070.prefixWeight`, `Papers.arxiv_2305_13070.suffixWeight`:
  the cumulative cross-weights `s_i` and `t_i`.
* `Papers.arxiv_2305_13070.OpenRay`, `Papers.arxiv_2305_13070.OpenAngle`,
  `Papers.arxiv_2305_13070.OpenTrihedralAngle`: open rays, 2D angles, and trihedral angles.
* `Papers.arxiv_2305_13070.AreaAttainableFin`,
  `Papers.arxiv_2305_13070.areaAttainableFin_eq_union`: exact characterization of finite-tuple
  area-attainable points as the union of the open angle `OpenAngle v₁ v₂` and the two open
  trihedral angles `OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄`.

## Source correspondence

* Introduction (`main.tex`, Section 1, Fig. 1): subdivision of opposite sides `AB` and `CD` of a
  convex quadrilateral `ABCD` in ratios `p₁ : ⋯ : p_n` and `p'₁ : ⋯ : p'_n`, and areas
  `𝒜_i = [A_{i-1} A_i D_i D_{i-1}]`.
* Section 2 (`main.tex`, Definition & proof of Proposition `PON1`) and Section 3 (`main.tex`,
  proof of Proposition `PON2`): strip area formulas in terms of `s_i` and `t_i` and decomposition
  into parallel (`AB ∥ CD`) and non-parallel (`𝒬₁`, `𝒬₂`) regimes.

## Formalization notes

* In Section 2 (`main.tex`, proof of Proposition `PON1`, line 158), the case `AB ∥ CD` is noted
  only to contribute the single ray `l₀` (which corresponds to parallelograms `B - A = C - D`),
  whereas general trapezoids with `AB ∥ CD` sweep out the entire open common face `OpenAngle v₁ v₂`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators

/-- Abbreviated Euclidean plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkE2 (x y : ℝ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

theorem mkE2_def (x y : ℝ) :
    mkE2 x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := rfl

@[simp]
theorem mkE2_zero (x y : ℝ) : (mkE2 x y) 0 = x := rfl

@[simp]
theorem mkE2_one (x y : ℝ) : (mkE2 x y) 1 = y := rfl

/-- Signed planar determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarDet (u v : E2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem planarDet_def (u v : E2) :
    planarDet u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp]
theorem planarDet_self (u : E2) : planarDet u u = 0 := by
  simp only [planarDet_def]; ring

theorem planarDet_swap (u v : E2) : planarDet u v = -planarDet v u := by
  simp only [planarDet_def]; ring

theorem planarDet_add_left (u₁ u₂ v : E2) :
    planarDet (u₁ + u₂) v = planarDet u₁ v + planarDet u₂ v := by
  simp only [planarDet_def, PiLp.add_apply]; ring

theorem planarDet_add_right (u v₁ v₂ : E2) :
    planarDet u (v₁ + v₂) = planarDet u v₁ + planarDet u v₂ := by
  simp only [planarDet_def, PiLp.add_apply]; ring

theorem planarDet_sub_left (u₁ u₂ v : E2) :
    planarDet (u₁ - u₂) v = planarDet u₁ v - planarDet u₂ v := by
  simp only [planarDet_def, PiLp.sub_apply]; ring

theorem planarDet_sub_right (u v₁ v₂ : E2) :
    planarDet u (v₁ - v₂) = planarDet u v₁ - planarDet u v₂ := by
  simp only [planarDet_def, PiLp.sub_apply]; ring

@[simp]
theorem planarDet_smul_left (c : ℝ) (u v : E2) :
    planarDet (c • u) v = c * planarDet u v := by
  simp only [planarDet_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
theorem planarDet_smul_right (c : ℝ) (u v : E2) :
    planarDet u (c • v) = c * planarDet u v := by
  simp only [planarDet_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
theorem planarDet_neg_left (u v : E2) :
    planarDet (-u) v = -planarDet u v := by
  simp only [planarDet_def, PiLp.neg_apply]; ring

@[simp]
theorem planarDet_neg_right (u v : E2) :
    planarDet u (-v) = -planarDet u v := by
  simp only [planarDet_def, PiLp.neg_apply]; ring

@[simp]
theorem planarDet_mkE2 (x₁ y₁ x₂ y₂ : ℝ) :
    planarDet (mkE2 x₁ y₁) (mkE2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := rfl

/-- Reflect a planar point across the first coordinate axis `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectY (P : E2) : E2 :=
  mkE2 (P 0) (-(P 1))

theorem reflectY_def (P : E2) : reflectY P = mkE2 (P 0) (-(P 1)) := rfl

@[simp]
theorem reflectY_zero (P : E2) : (reflectY P) 0 = P 0 := rfl

@[simp]
theorem reflectY_one (P : E2) : (reflectY P) 1 = -(P 1) := rfl

theorem reflectY_sub (P Q : E2) : reflectY (P - Q) = reflectY P - reflectY Q := by
  ext i
  fin_cases i
  · simp [reflectY_def]
  · simp [reflectY_def]; ring

theorem reflectY_add (P Q : E2) : reflectY (P + Q) = reflectY P + reflectY Q := by
  ext i
  fin_cases i
  · simp [reflectY_def]
  · simp [reflectY_def]; ring

theorem reflectY_smul (c : ℝ) (P : E2) : reflectY (c • P) = c • reflectY P := by
  ext i; fin_cases i <;> simp [reflectY_def]

@[simp]
theorem planarDet_reflectY (u v : E2) :
    planarDet (reflectY u) (reflectY v) = -planarDet u v := by
  simp only [planarDet_def, reflectY_zero, reflectY_one]; ring

/-! ### Convex quadrilaterals in the Euclidean plane -/

/-- A planar quadrilateral `ABCD` is strictly convex and counter-clockwise oriented if the signed
corner turns at `A`, `B`, `C`, and `D` are all strictly positive. -/
def IsCCWConvexQuad (A B C D : E2) : Prop :=
  0 < planarDet (B - A) (D - A) ∧
  0 < planarDet (C - B) (A - B) ∧
  0 < planarDet (D - C) (B - C) ∧
  0 < planarDet (A - D) (C - D)

theorem isCCWConvexQuad_def (A B C D : E2) :
    IsCCWConvexQuad A B C D ↔
      0 < planarDet (B - A) (D - A) ∧
      0 < planarDet (C - B) (A - B) ∧
      0 < planarDet (D - C) (B - C) ∧
      0 < planarDet (A - D) (C - D) := Iff.rfl

/-- A planar quadrilateral `ABCD` is strictly convex if its vertices `A, B, C, D` appear in either
counter-clockwise or clockwise strictly convex cyclic order. -/
def IsConvexQuad (A B C D : E2) : Prop :=
  IsCCWConvexQuad A B C D ∨ IsCCWConvexQuad D C B A

theorem isConvexQuad_def (A B C D : E2) :
    IsConvexQuad A B C D ↔ IsCCWConvexQuad A B C D ∨ IsCCWConvexQuad D C B A := Iff.rfl

theorem IsCCWConvexQuad.isConvexQuad {A B C D : E2} (h : IsCCWConvexQuad A B C D) :
    IsConvexQuad A B C D :=
  Or.inl h

theorem IsCCWConvexQuad.rev_reflectY {A B C D : E2} (h : IsCCWConvexQuad A B C D) :
    IsCCWConvexQuad (reflectY D) (reflectY C) (reflectY B) (reflectY A) := by
  rcases h with ⟨hA, hB, hC, hD⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
    have h1 : -planarDet (C - D) (A - D) = planarDet (A - D) (C - D) := by
      simp only [planarDet_def, PiLp.sub_apply]; ring
    linarith
  · rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
    have h1 : -planarDet (B - C) (D - C) = planarDet (D - C) (B - C) := by
      simp only [planarDet_def, PiLp.sub_apply]; ring
    linarith
  · rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
    have h1 : -planarDet (A - B) (C - B) = planarDet (C - B) (A - B) := by
      simp only [planarDet_def, PiLp.sub_apply]; ring
    linarith
  · rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
    have h1 : -planarDet (D - A) (B - A) = planarDet (B - A) (D - A) := by
      simp only [planarDet_def, PiLp.sub_apply]; ring
    linarith

/-- Vector characterization of `IsCCWConvexQuad` in terms of `u = B - A`, `w = D - A`, and
`v = C - D`. -/
theorem isCCWConvexQuad_iff_cross (A B C D : E2) :
    IsCCWConvexQuad A B C D ↔
      0 < planarDet (B - A) (D - A) ∧
      0 < planarDet (C - D) (D - A) ∧
      0 < planarDet (B - A) (D - A) + planarDet (B - A) (C - D) ∧
      0 < planarDet (C - D) (D - A) + planarDet (B - A) (C - D) := by
  have h1 : planarDet (C - B) (A - B) =
      planarDet (B - A) (D - A) + planarDet (B - A) (C - D) := by
    simp only [planarDet_def, PiLp.sub_apply]; ring
  have h2 : planarDet (D - C) (B - C) =
      planarDet (C - D) (D - A) + planarDet (B - A) (C - D) := by
    simp only [planarDet_def, PiLp.sub_apply]; ring
  have h3 : planarDet (A - D) (C - D) = planarDet (C - D) (D - A) := by
    simp only [planarDet_def, PiLp.sub_apply]; ring
  rw [isCCWConvexQuad_def, h1, h2, h3]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, d, b, c⟩, fun ⟨a, d, b, c⟩ ↦ ⟨a, b, c, d⟩⟩

/-- Realize any admissible triple `(c₁, c₂, γ)` of cross-products by an explicit strictly convex
counter-clockwise quadrilateral `ABCD`. -/
theorem exists_isCCWConvexQuad_of_cross {c₁ c₂ γ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₁ : 0 < c₁ + γ) (hγ₂ : 0 < c₂ + γ) :
    ∃ A B C D : E2, IsCCWConvexQuad A B C D ∧
      planarDet (B - A) (D - A) = c₁ ∧
      planarDet (C - D) (D - A) = c₂ ∧
      planarDet (B - A) (C - D) = γ := by
  refine ⟨mkE2 0 0, mkE2 1 0, mkE2 (c₂ / c₁) (c₁ + γ), mkE2 0 c₁, ?_⟩
  have hc₁_ne : c₁ ≠ 0 := ne_of_gt hc₁
  have hdet1 : planarDet (mkE2 1 0 - mkE2 0 0) (mkE2 0 c₁ - mkE2 0 0) = c₁ := by
    simp only [planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]; ring
  have hdet2 : planarDet (mkE2 (c₂ / c₁) (c₁ + γ) - mkE2 0 c₁)
      (mkE2 0 c₁ - mkE2 0 0) = c₂ := by
    simp only [planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]
    calc (c₂ / c₁ - 0) * (c₁ - 0) - (c₁ + γ - c₁) * (0 - 0)
        = (c₂ / c₁) * c₁ := by ring
      _ = c₂ := div_mul_cancel₀ c₂ hc₁_ne
  have hdet3 : planarDet (mkE2 1 0 - mkE2 0 0)
      (mkE2 (c₂ / c₁) (c₁ + γ) - mkE2 0 c₁) = γ := by
    simp only [planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]; ring
  refine ⟨?_, hdet1, hdet2, hdet3⟩
  rw [isCCWConvexQuad_iff_cross, hdet1, hdet2, hdet3]
  exact ⟨hc₁, hc₂, hγ₁, hγ₂⟩

/-- Opposite-side parallelism `AB ∥ CD` for planar points `A, B, C, D`. -/
def AreParallelOpposite (A B C D : E2) : Prop :=
  planarDet (B - A) (C - D) = 0

theorem areParallelOpposite_def (A B C D : E2) :
    AreParallelOpposite A B C D ↔ planarDet (B - A) (C - D) = 0 := Iff.rfl

/-- Parallelogram condition `B - A = C - D` for a planar quadrilateral `ABCD`. -/
def IsParallelogram (A B C D : E2) : Prop :=
  B - A = C - D

theorem isParallelogram_def (A B C D : E2) :
    IsParallelogram A B C D ↔ B - A = C - D := Iff.rfl

theorem IsParallelogram.areParallelOpposite {A B C D : E2} (h : IsParallelogram A B C D) :
    AreParallelOpposite A B C D := by
  rw [areParallelOpposite_def, h, planarDet_self]

/-- Non-parallel regime `𝒬₁`: ray `AB` and ray `DC` intersect at `E` with `A` between `E` and `B`,
equivalently `0 < planarDet (B - A) (C - D)` in counter-clockwise orientation. -/
def InRegimeQ1 (A B C D : E2) : Prop :=
  (IsCCWConvexQuad A B C D ∧ 0 < planarDet (B - A) (C - D)) ∨
  (IsCCWConvexQuad D C B A ∧ 0 < planarDet (C - D) (B - A))

theorem inRegimeQ1_def (A B C D : E2) :
    InRegimeQ1 A B C D ↔
      (IsCCWConvexQuad A B C D ∧ 0 < planarDet (B - A) (C - D)) ∨
      (IsCCWConvexQuad D C B A ∧ 0 < planarDet (C - D) (B - A)) := Iff.rfl

/-- Non-parallel regime `𝒬₂`: ray `BA` and ray `CD` intersect at `E` with `B` between `A` and `E`,
equivalently `planarDet (B - A) (C - D) < 0` in counter-clockwise orientation. -/
def InRegimeQ2 (A B C D : E2) : Prop :=
  (IsCCWConvexQuad A B C D ∧ planarDet (B - A) (C - D) < 0) ∨
  (IsCCWConvexQuad D C B A ∧ planarDet (C - D) (B - A) < 0)

theorem inRegimeQ2_def (A B C D : E2) :
    InRegimeQ2 A B C D ↔
      (IsCCWConvexQuad A B C D ∧ planarDet (B - A) (C - D) < 0) ∨
      (IsCCWConvexQuad D C B A ∧ planarDet (C - D) (B - A) < 0) := Iff.rfl

/-! ### Subdivision points, strip areas, and cumulative cross-weights -/

/-- `i`-th subdivision point (`0 ≤ i ≤ n`) along segment `XY` in positive ratios `p : Fin n → ℝ`. -/
noncomputable def subdivPoint {n : ℕ} (X Y : E2) (p : Fin n → ℝ) (i : Fin (n + 1)) : E2 :=
  X + ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), p j) /
    (∑ j : Fin n, p j)) • (Y - X)

theorem subdivPoint_def {n : ℕ} (X Y : E2) (p : Fin n → ℝ) (i : Fin (n + 1)) :
    subdivPoint X Y p i =
      X + ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), p j) /
        (∑ j : Fin n, p j)) • (Y - X) := rfl

@[simp]
theorem subdivPoint_zero {n : ℕ} (X Y : E2) (p : Fin n → ℝ) :
    subdivPoint X Y p 0 = X := by
  simp [subdivPoint_def]

@[simp]
theorem subdivPoint_last {n : ℕ} (X Y : E2) (p : Fin n → ℝ)
    (hp : ∑ j : Fin n, p j ≠ 0) :
    subdivPoint X Y p (Fin.last n) = Y := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rw [subdivPoint_def, Fin.val_last, hfilt, div_self hp, one_smul, add_sub_cancel]

theorem subdivPoint_succ_sub_castSucc {n : ℕ} (X Y : E2) (p : Fin n → ℝ) (i : Fin n) :
    subdivPoint X Y p i.succ - subdivPoint X Y p i.castSucc =
      (p i / (∑ j : Fin n, p j)) • (Y - X) := by
  have hsplit : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by
    simp
  simp only [subdivPoint_def, Fin.val_succ, Fin.val_castSucc, hsplit,
    Finset.sum_insert hnotmem]
  have hdiff : ((p i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), p j) /
      ∑ j : Fin n, p j) -
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), p j) /
      ∑ j : Fin n, p j) = p i / ∑ j : Fin n, p j := by ring
  rw [add_sub_add_left_eq_sub, ← sub_smul, hdiff]

/-- Euclidean area `[ABCD]` of a planar quadrilateral `ABCD`. -/
noncomputable def quadArea (A B C D : E2) : ℝ :=
  |planarDet (B - A) (D - A) + planarDet (B - D) (C - D)| / 2

theorem quadArea_def (A B C D : E2) :
    quadArea A B C D = |planarDet (B - A) (D - A) + planarDet (B - D) (C - D)| / 2 := rfl

theorem quadArea_reflectY (A B C D : E2) :
    quadArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) = quadArea A B C D := by
  simp only [quadArea_def, ← reflectY_sub, planarDet_reflectY, ← neg_add, abs_neg]

/-- Area `𝒜_i = [A_{i-1} A_i D_i D_{i-1}]` of the `i`-th strip quadrilateral (`0 ≤ i < n`). -/
noncomputable def stripArea {n : ℕ} (A B C D : E2) (p p' : Fin n → ℝ) (i : Fin n) : ℝ :=
  quadArea (subdivPoint A B p i.castSucc) (subdivPoint A B p i.succ)
    (subdivPoint D C p' i.succ) (subdivPoint D C p' i.castSucc)

theorem stripArea_def {n : ℕ} (A B C D : E2) (p p' : Fin n → ℝ) (i : Fin n) :
    stripArea A B C D p p' i =
      quadArea (subdivPoint A B p i.castSucc) (subdivPoint A B p i.succ)
        (subdivPoint D C p' i.succ) (subdivPoint D C p' i.castSucc) := rfl

/-- Cumulative prefix cross-weight `s_i = -p_i p'_i + p_i ∑_{j ≤ i} p'_j + p'_i ∑_{j ≤ i} p_j`. -/
def prefixWeight {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) : ℝ :=
  -p i * p' i +
    p i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p' j) +
    p' i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p j)

theorem prefixWeight_def {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    prefixWeight p p' i =
      -p i * p' i +
        p i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p' j) +
        p' i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p j) := rfl

/-- Cumulative suffix cross-weight `t_i = -p_i p'_i + p_i ∑_{j ≥ i} p'_j + p'_i ∑_{j ≥ i} p_j`. -/
def suffixWeight {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) : ℝ :=
  -p i * p' i +
    p i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p' j) +
    p' i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p j)

theorem suffixWeight_def {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    suffixWeight p p' i =
      -p i * p' i +
        p i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p' j) +
        p' i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p j) := rfl

/-- Fundamental identity `s_i + t_i = (∑ p') p_i + (∑ p) p'_i`. -/
theorem prefixWeight_add_suffixWeight {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    prefixWeight p p' i + suffixWeight p p' i =
      (∑ j : Fin n, p' j) * p i + (∑ j : Fin n, p j) * p' i := by
  have hsum (f : Fin n → ℝ) :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), f j) =
      (∑ j : Fin n, f j) + f i := by
    have hunion : Finset.univ.filter (fun j : Fin n ↦ j ≤ i) ∪
        Finset.univ.filter (fun j : Fin n ↦ i ≤ j) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_total j i
    have hinter : Finset.univ.filter (fun j : Fin n ↦ j ≤ i) ∩
        Finset.univ.filter (fun j : Fin n ↦ i ≤ j) = {i} := by
      ext j; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [← Finset.sum_union_inter, hunion, hinter, Finset.sum_singleton]
  simp only [prefixWeight_def, suffixWeight_def]
  have hp := hsum p
  have hp' := hsum p'
  calc (-p i * p' i + p i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p' j +
          p' i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p j) +
        (-p i * p' i + p i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p' j +
          p' i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p j)
      = -2 * p i * p' i +
          p i * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p' j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p' j)) +
          p' i * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p j)) := by ring
    _ = -2 * p i * p' i + p i * ((∑ j : Fin n, p' j) + p' i) +
          p' i * ((∑ j : Fin n, p j) + p i) := by rw [hp, hp']
    _ = (∑ j : Fin n, p' j) * p i + (∑ j : Fin n, p j) * p' i := by ring

theorem prefixWeight_pos {n : ℕ} {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (i : Fin n) :
    0 < prefixWeight p p' i := by
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i) := by simp
  have hle1 : p' i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p' j :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hp' j)) hi
  have hle2 : p i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), p j :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hp j)) hi
  rw [prefixWeight_def]
  nlinarith [hp i, hp' i]

theorem suffixWeight_pos {n : ℕ} {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (i : Fin n) :
    0 < suffixWeight p p' i := by
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j) := by simp
  have hle1 : p' i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p' j :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hp' j)) hi
  have hle2 : p i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), p j :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hp j)) hi
  rw [suffixWeight_def]
  nlinarith [hp i, hp' i]

/-- Exact formula for `2 * stripArea` in a strictly convex counter-clockwise quadrilateral. -/
theorem two_mul_stripArea_eq {n : ℕ} {A B C D : E2} (hconv : IsCCWConvexQuad A B C D)
    {p p' : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (i : Fin n) :
    2 * stripArea A B C D p p' i =
      (planarDet (B - A) (D - A) / ∑ j : Fin n, p j) * p i +
      (planarDet (C - D) (D - A) / ∑ j : Fin n, p' j) * p' i +
      (planarDet (B - A) (C - D) / ((∑ j : Fin n, p j) * (∑ j : Fin n, p' j))) *
        prefixWeight p p' i := by
  set P := ∑ j : Fin n, p j
  set P' := ∑ j : Fin n, p' j
  have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨i, Finset.mem_univ i⟩
  have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨i, Finset.mem_univ i⟩
  set R := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), p j
  set R' := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), p' j
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg (fun j _ ↦ le_of_lt (hp j))
  have hR'_nonneg : 0 ≤ R' := Finset.sum_nonneg (fun j _ ↦ le_of_lt (hp' j))
  have hR_le : R + p i ≤ P := by
    have hsub : insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) ⊆
        Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by simp
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ le_of_lt (hp j))
    rw [Finset.sum_insert hnot] at hsum
    linarith
  have hR'_le : R' + p' i ≤ P' := by
    have hsub : insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) ⊆
        Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by simp
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ le_of_lt (hp' j))
    rw [Finset.sum_insert hnot] at hsum
    linarith
  have hsplit_le (f : Fin n → ℝ) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), f j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), f j) + f i := by
    have hset : Finset.univ.filter (fun j : Fin n ↦ j ≤ i) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  have hs_eq : prefixWeight p p' i = p i * R' + p' i * R + p i * p' i := by
    rw [prefixWeight_def, hsplit_le p, hsplit_le p']
    dsimp [R, R']; ring
  set u := B - A
  set v := C - D
  set w := D - A
  have hA_diff : subdivPoint A B p i.succ - subdivPoint A B p i.castSucc = (p i / P) • u :=
    subdivPoint_succ_sub_castSucc A B p i
  have hD_diff' : subdivPoint D C p' i.succ - subdivPoint D C p' i.castSucc = (p' i / P') • v :=
    subdivPoint_succ_sub_castSucc D C p' i
  have hBD : subdivPoint A B p i.succ - subdivPoint D C p' i.castSucc =
      ((R + p i) / P) • u - w - (R' / P') • v := by
    have hsplit_lt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by simp
    simp only [subdivPoint_def, Fin.val_succ, Fin.val_castSucc, hsplit_lt,
      Finset.sum_insert hnot]
    dsimp [u, v, w, R, R', P, P']
    module
  have hdet_sum :
      planarDet (subdivPoint A B p i.succ - subdivPoint A B p i.castSucc)
        (subdivPoint D C p' i.castSucc - subdivPoint A B p i.castSucc) +
      planarDet (subdivPoint A B p i.succ - subdivPoint D C p' i.castSucc)
        (subdivPoint D C p' i.succ - subdivPoint D C p' i.castSucc) =
      (planarDet u w / P) * p i + (planarDet v w / P') * p' i +
      (planarDet u v / (P * P')) * prefixWeight p p' i := by
    have hDA : subdivPoint D C p' i.castSucc - subdivPoint A B p i.castSucc =
        w + (R' / P') • v - (R / P) • u := by
      simp only [subdivPoint_def, Fin.val_castSucc]
      dsimp [u, v, w, R, R', P, P']
      module
    rw [hA_diff, hD_diff', hDA, hBD, hs_eq]
    simp only [planarDet_smul_left, planarDet_smul_right,
      planarDet_add_right, planarDet_sub_left, planarDet_sub_right, planarDet_self]
    have hwv : planarDet w v = -planarDet v w := planarDet_swap w v
    rw [hwv]
    have hP_ne : P ≠ 0 := ne_of_gt hP
    have hP'_ne : P' ≠ 0 := ne_of_gt hP'
    field_simp [hP_ne, hP'_ne]
    ring
  rw [stripArea_def, quadArea_def, hdet_sum]
  rcases (isCCWConvexQuad_iff_cross A B C D).mp hconv with ⟨hc1, hc2, hc1g, hc2g⟩
  have hpos : 0 < (planarDet u w / P) * p i + (planarDet v w / P') * p' i +
      (planarDet u v / (P * P')) * prefixWeight p p' i := by
    have hPP' : 0 < P * P' := mul_pos hP hP'
    rw [hs_eq]
    have hnum : 0 < planarDet u w * P' * p i + planarDet v w * P * p' i +
        planarDet u v * (p i * R' + p' i * R + p i * p' i) := by
      have hdecomp : planarDet u w * P' * p i + planarDet v w * P * p' i +
          planarDet u v * (p i * R' + p' i * R + p i * p' i) =
          planarDet u w * (P' - R' - p' i) * p i +
          planarDet v w * (P - R - p i) * p' i +
          (planarDet u w + planarDet u v) * (R' + p' i) * p i +
          (planarDet v w + planarDet u v) * R * p' i +
          planarDet v w * p i * p' i := by ring
      rw [hdecomp]
      have h1 : 0 ≤ planarDet u w * (P' - R' - p' i) * p i :=
        mul_nonneg (mul_nonneg (le_of_lt hc1) (by linarith)) (le_of_lt (hp i))
      have h2 : 0 ≤ planarDet v w * (P - R - p i) * p' i :=
        mul_nonneg (mul_nonneg (le_of_lt hc2) (by linarith)) (le_of_lt (hp' i))
      have h3 : 0 < (planarDet u w + planarDet u v) * (R' + p' i) * p i :=
        mul_pos (mul_pos hc1g (by linarith [hp' i])) (hp i)
      have h4 : 0 ≤ (planarDet v w + planarDet u v) * R * p' i :=
        mul_nonneg (mul_nonneg (le_of_lt hc2g) hR_nonneg) (le_of_lt (hp' i))
      have h5 : 0 < planarDet v w * p i * p' i :=
        mul_pos (mul_pos hc2 (hp i)) (hp' i)
      linarith
    have hquot : (planarDet u w / P) * p i + (planarDet v w / P') * p' i +
        (planarDet u v / (P * P')) * (p i * R' + p' i * R + p i * p' i) =
        (planarDet u w * P' * p i + planarDet v w * P * p' i +
          planarDet u v * (p i * R' + p' i * R + p i * p' i)) / (P * P') := by
      field_simp [ne_of_gt hP, ne_of_gt hP']
    rw [hquot]
    exact div_pos hnum hPP'
  rw [abs_of_pos hpos]
  ring

/-! ### Open rays, open angles, open trihedral angles, and area-attainable sets -/

section Cones

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Open ray `{t • v : t > 0}` emanating from the origin in direction `v`. -/
def OpenRay (v : V) : Set V :=
  {x | ∃ t : ℝ, 0 < t ∧ x = t • v}

theorem openRay_def (v : V) :
    OpenRay v = {x | ∃ t : ℝ, 0 < t ∧ x = t • v} := rfl

@[simp]
theorem mem_openRay_iff {v x : V} :
    x ∈ OpenRay v ↔ ∃ t : ℝ, 0 < t ∧ x = t • v := Iff.rfl

/-- Open two-dimensional cone (angle) `{a • v₁ + b • v₂ : a > 0, b > 0}` with vertex at the
origin and edge directions `v₁, v₂`. -/
def OpenAngle (v₁ v₂ : V) : Set V :=
  {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = a • v₁ + b • v₂}

theorem openAngle_def (v₁ v₂ : V) :
    OpenAngle v₁ v₂ = {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = a • v₁ + b • v₂} := rfl

@[simp]
theorem mem_openAngle_iff {v₁ v₂ x : V} :
    x ∈ OpenAngle v₁ v₂ ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = a • v₁ + b • v₂ := Iff.rfl

theorem openAngle_comm (v₁ v₂ : V) : OpenAngle v₁ v₂ = OpenAngle v₂ v₁ := by
  ext x; simp only [mem_openAngle_iff]
  exact ⟨fun ⟨a, b, ha, hb, hx⟩ ↦ ⟨b, a, hb, ha, hx.trans (add_comm _ _)⟩,
    fun ⟨b, a, hb, ha, hx⟩ ↦ ⟨a, b, ha, hb, hx.trans (add_comm _ _)⟩⟩

theorem openRay_add_subset_openAngle (v₁ v₂ : V) :
    OpenRay (v₁ + v₂) ⊆ OpenAngle v₁ v₂ := by
  rintro x ⟨t, ht, rfl⟩
  exact ⟨t, t, ht, ht, smul_add t v₁ v₂⟩

/-- Open trihedral angle `{a • v₁ + b • v₂ + c • v₃ : a > 0, b > 0, c > 0}` with vertex at the
origin and edge directions `v₁, v₂, v₃`. -/
def OpenTrihedralAngle (v₁ v₂ v₃ : V) : Set V :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • v₁ + b • v₂ + c • v₃}

theorem openTrihedralAngle_def (v₁ v₂ v₃ : V) :
    OpenTrihedralAngle v₁ v₂ v₃ =
      {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • v₁ + b • v₂ + c • v₃} := rfl

@[simp]
theorem mem_openTrihedralAngle_iff {v₁ v₂ v₃ x : V} :
    x ∈ OpenTrihedralAngle v₁ v₂ v₃ ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • v₁ + b • v₂ + c • v₃ := Iff.rfl

/-- Whenever `v₃ + v₄ = c₁ • v₁ + c₂ • v₂` with `c₁ > 0` and `c₂ > 0`, the open angle between
`v₃` and `v₄` is contained in the union of `OpenAngle v₁ v₂` and the two open trihedral angles
`OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄`. -/
theorem openAngle_subset_union_trihedral {v₁ v₂ v₃ v₄ : V} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsum : v₃ + v₄ = c₁ • v₁ + c₂ • v₂) :
    OpenAngle v₃ v₄ ⊆
      OpenAngle v₁ v₂ ∪ OpenTrihedralAngle v₁ v₂ v₃ ∪ OpenTrihedralAngle v₁ v₂ v₄ := by
  rintro x ⟨r, s, hr, hs, rfl⟩
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · right
    refine ⟨r * c₁, r * c₂, s - r, mul_pos hr hc₁, mul_pos hr hc₂, sub_pos.mpr hlt, ?_⟩
    have h1 : r • v₃ + s • v₄ = r • (v₃ + v₄) + (s - r) • v₄ := by module
    rw [h1, hsum, smul_add, mul_smul, mul_smul]
  · left; left
    refine ⟨r * c₁, r * c₂, mul_pos hr hc₁, mul_pos hr hc₂, ?_⟩
    rw [← smul_add, hsum, smul_add, mul_smul, mul_smul]
  · left; right
    refine ⟨s * c₁, s * c₂, r - s, mul_pos hs hc₁, mul_pos hs hc₂, sub_pos.mpr hgt, ?_⟩
    have h1 : r • v₃ + s • v₄ = s • (v₃ + v₄) + (r - s) • v₃ := by module
    rw [h1, hsum, smul_add, mul_smul, mul_smul]

end Cones

/-! ### Generator vectors and area-attainable points in `ℝ^n` -/

/-- Generator vector `v₁ = (p₁, ..., p_n)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecV1Fin {n : ℕ} (p : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm p

@[simp]
theorem vecV1Fin_apply {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : vecV1Fin p i = p i := rfl

/-- Generator vector `v₂ = (p'₁, ..., p'_n)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecV2Fin {n : ℕ} (p' : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm p'

@[simp]
theorem vecV2Fin_apply {n : ℕ} (p' : Fin n → ℝ) (i : Fin n) : vecV2Fin p' i = p' i := rfl

/-- Generator vector `v₃ = (s₁, ..., s_n)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecV3Fin {n : ℕ} (p p' : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (prefixWeight p p')

@[simp]
theorem vecV3Fin_apply {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    vecV3Fin p p' i = prefixWeight p p' i := rfl

/-- Generator vector `v₄ = (t₁, ..., t_n)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecV4Fin {n : ℕ} (p p' : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (suffixWeight p p')

@[simp]
theorem vecV4Fin_apply {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    vecV4Fin p p' i = suffixWeight p p' i := rfl

/-- Identity `v₃ + v₄ = (∑ p') • v₁ + (∑ p) • v₂` in `EuclideanSpace ℝ (Fin n)`. -/
theorem vecV3Fin_add_vecV4Fin {n : ℕ} (p p' : Fin n → ℝ) :
    vecV3Fin p p' + vecV4Fin p p' =
      (∑ j : Fin n, p' j) • vecV1Fin p + (∑ j : Fin n, p j) • vecV2Fin p' := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecV1Fin_apply, vecV2Fin_apply,
    vecV3Fin_apply, vecV4Fin_apply]
  exact prefixWeight_add_suffixWeight p p' i

/-- The strip area vector `(𝒜₁, ..., 𝒜_n) ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stripAreaVec {n : ℕ} (A B C D : E2) (p p' : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (stripArea A B C D p p')

@[simp]
theorem stripAreaVec_apply {n : ℕ} (A B C D : E2) (p p' : Fin n → ℝ) (i : Fin n) :
    stripAreaVec A B C D p p' i = stripArea A B C D p p' i := rfl

theorem subdivPoint_reflectY {n : ℕ} (X Y : E2) (p : Fin n → ℝ) (i : Fin (n + 1)) :
    subdivPoint (reflectY X) (reflectY Y) p i = reflectY (subdivPoint X Y p i) := by
  simp only [subdivPoint_def, reflectY_sub, reflectY_smul, reflectY_add]

theorem stripAreaVec_reflectY {n : ℕ} (A B C D : E2) (p p' : Fin n → ℝ) :
    stripAreaVec (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' =
      stripAreaVec A B C D p p' := by
  ext i
  simp only [stripAreaVec_apply, stripArea_def, subdivPoint_reflectY]
  exact quadArea_reflectY (subdivPoint A B p i.castSucc) (subdivPoint A B p i.succ)
    (subdivPoint D C p' i.succ) (subdivPoint D C p' i.castSucc)

/-- A point `x ∈ EuclideanSpace ℝ (Fin n)` is *area attainable* for positive ratio tuples `p, p'`
if there exists a strictly convex planar quadrilateral `ABCD` whose strip areas equal `x`. -/
def AreaAttainableFin (n : ℕ) (p p' : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ A B C D : E2, IsConvexQuad A B C D ∧ stripAreaVec A B C D p p' = x}

theorem areaAttainableFin_def (n : ℕ) (p p' : Fin n → ℝ) :
    AreaAttainableFin n p p' =
      {x | ∃ A B C D : E2, IsConvexQuad A B C D ∧ stripAreaVec A B C D p p' = x} := rfl

/-- Area-attainable points arising from non-parallel convex quadrilaterals in regime `𝒬₁`. -/
def AreaAttainableQ1Fin (n : ℕ) (p p' : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ A B C D : E2, InRegimeQ1 A B C D ∧ stripAreaVec A B C D p p' = x}

theorem areaAttainableQ1Fin_def (n : ℕ) (p p' : Fin n → ℝ) :
    AreaAttainableQ1Fin n p p' =
      {x | ∃ A B C D : E2, InRegimeQ1 A B C D ∧ stripAreaVec A B C D p p' = x} := rfl

/-- Area-attainable points arising from non-parallel convex quadrilaterals in regime `𝒬₂`. -/
def AreaAttainableQ2Fin (n : ℕ) (p p' : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ A B C D : E2, InRegimeQ2 A B C D ∧ stripAreaVec A B C D p p' = x}

theorem areaAttainableQ2Fin_def (n : ℕ) (p p' : Fin n → ℝ) :
    AreaAttainableQ2Fin n p p' =
      {x | ∃ A B C D : E2, InRegimeQ2 A B C D ∧ stripAreaVec A B C D p p' = x} := rfl

/-- Area-attainable points arising from convex quadrilaterals with parallel opposite sides
`AB ∥ CD`. -/
def AreaAttainableParallelFin (n : ℕ) (p p' : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ A B C D : E2, IsConvexQuad A B C D ∧ AreParallelOpposite A B C D ∧
    stripAreaVec A B C D p p' = x}

theorem areaAttainableParallelFin_def (n : ℕ) (p p' : Fin n → ℝ) :
    AreaAttainableParallelFin n p p' =
      {x | ∃ A B C D : E2, IsConvexQuad A B C D ∧ AreParallelOpposite A B C D ∧
        stripAreaVec A B C D p p' = x} := rfl

private theorem stripArea_eq_half_comb_of_ccw {n : ℕ} {A B C D : E2}
    (hconv : IsCCWConvexQuad A B C D) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (i : Fin n) :
    stripArea A B C D p p' i =
      (planarDet (B - A) (D - A) / (2 * ∑ j : Fin n, p j)) * p i +
      (planarDet (C - D) (D - A) / (2 * ∑ j : Fin n, p' j)) * p' i +
      (planarDet (B - A) (C - D) / (2 * ((∑ j : Fin n, p j) * (∑ j : Fin n, p' j)))) *
        prefixWeight p p' i := by
  have h2 := two_mul_stripArea_eq hconv hp hp' i
  set P := ∑ j : Fin n, p j
  set P' := ∑ j : Fin n, p' j
  have hdiv1 : planarDet (B - A) (D - A) / (2 * P) = (planarDet (B - A) (D - A) / P) / 2 := by
    rw [mul_comm 2 P, ← div_div]
  have hdiv2 : planarDet (C - D) (D - A) / (2 * P') = (planarDet (C - D) (D - A) / P') / 2 := by
    rw [mul_comm 2 P', ← div_div]
  have hdiv3 : planarDet (B - A) (C - D) / (2 * (P * P')) =
      (planarDet (B - A) (C - D) / (P * P')) / 2 := by
    rw [mul_comm 2 (P * P'), ← div_div]
  rw [hdiv1, hdiv2, hdiv3]
  linarith

theorem areaAttainableParallelFin_eq_openAngle {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    AreaAttainableParallelFin n p p' = OpenAngle (vecV1Fin p) (vecV2Fin p') := by
  set P := ∑ j : Fin n, p j
  set P' := ∑ j : Fin n, p' j
  have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  ext x
  simp only [AreaAttainableParallelFin, Set.mem_ofPred_eq, mem_openAngle_iff]
  constructor
  · rintro ⟨A, B, C, D, hconv, hpar, rfl⟩
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        AreParallelOpposite A' B' C' D' →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
          stripAreaVec A' B' C' D' p p' = a • vecV1Fin p + b • vecV2Fin p' by
      rcases hconv with h1 | h2
      · exact hccw A B C D h1 hpar
      · rw [← stripAreaVec_reflectY]
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [areParallelOpposite_def, ← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
        rw [areParallelOpposite_def] at hpar
        rw [hpar, neg_zero]
    intro A' B' C' D' h1 hpar'
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, hc2, _, _⟩
    refine ⟨planarDet (B' - A') (D' - A') / (2 * P),
      planarDet (C' - D') (D' - A') / (2 * P'),
      div_pos hc1 (by linarith), div_pos hc2 (by linarith), ?_⟩
    ext i
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, stripArea_eq_half_comb_of_ccw h1 hp hp' i]
    rw [hpar', zero_div, zero_mul, add_zero]
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases exists_isCCWConvexQuad_of_cross (c₁ := 2 * P * a) (c₂ := 2 * P' * b) (γ := 0)
      (by positivity) (by positivity) (by positivity) (by positivity) with
      ⟨A, B, C, D, hccw, hdet1, hdet2, hdet3⟩
    refine ⟨A, B, C, D, hccw.isConvexQuad, hdet3, ?_⟩
    ext i
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, stripArea_eq_half_comb_of_ccw hccw hp hp' i]
    rw [hdet1, hdet2, hdet3, zero_div, zero_mul, add_zero]
    dsimp [P, P'] at hP hP' ⊢
    field_simp [ne_of_gt hP, ne_of_gt hP']

theorem areaAttainableQ1Fin_eq_openTrihedralAngle {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    AreaAttainableQ1Fin n p p' =
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') := by
  set P := ∑ j : Fin n, p j
  set P' := ∑ j : Fin n, p' j
  have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  ext x
  simp only [AreaAttainableQ1Fin, Set.mem_ofPred_eq, mem_openTrihedralAngle_iff]
  constructor
  · rintro ⟨A, B, C, D, hq1, rfl⟩
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        0 < planarDet (B' - A') (C' - D') →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
          stripAreaVec A' B' C' D' p p' =
            a • vecV1Fin p + b • vecV2Fin p' + c • vecV3Fin p p' by
      rcases hq1 with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
      · exact hccw A B C D h1 hg1
      · rw [← stripAreaVec_reflectY]
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY, planarDet_swap]
        linarith
    intro A' B' C' D' h1 hg1
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, hc2, _, _⟩
    refine ⟨planarDet (B' - A') (D' - A') / (2 * P),
      planarDet (C' - D') (D' - A') / (2 * P'),
      planarDet (B' - A') (C' - D') / (2 * (P * P')),
      div_pos hc1 (by linarith), div_pos hc2 (by linarith),
      div_pos hg1 (by positivity), ?_⟩
    ext i
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply, stripArea_eq_half_comb_of_ccw h1 hp hp' i]
    dsimp [P, P']
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    set c₁ := 2 * P * a
    set c₂ := 2 * P' * b
    set γ := 2 * (P * P') * c
    have hc₁ : 0 < c₁ := by positivity
    have hc₂ : 0 < c₂ := by positivity
    have hγ : 0 < γ := by positivity
    rcases exists_isCCWConvexQuad_of_cross hc₁ hc₂ (add_pos hc₁ hγ) (add_pos hc₂ hγ) with
      ⟨A, B, C, D, hccw, hdet1, hdet2, hdet3⟩
    refine ⟨A, B, C, D, Or.inl ⟨hccw, hdet3 ▸ hγ⟩, ?_⟩
    ext i
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply, stripArea_eq_half_comb_of_ccw hccw hp hp' i]
    rw [hdet1, hdet2, hdet3]
    dsimp [c₁, c₂, γ, P, P'] at hP hP' ⊢
    field_simp [ne_of_gt hP, ne_of_gt hP']

theorem areaAttainableQ2Fin_eq_openTrihedralAngle {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    AreaAttainableQ2Fin n p p' =
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') := by
  set P := ∑ j : Fin n, p j
  set P' := ∑ j : Fin n, p' j
  have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  ext x
  simp only [AreaAttainableQ2Fin, Set.mem_ofPred_eq, mem_openTrihedralAngle_iff]
  constructor
  · rintro ⟨A, B, C, D, hq2, rfl⟩
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        planarDet (B' - A') (C' - D') < 0 →
        ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
          stripAreaVec A' B' C' D' p p' =
            a • vecV1Fin p + b • vecV2Fin p' + c • vecV4Fin p p' by
      rcases hq2 with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
      · exact hccw A B C D h1 hg1
      · rw [← stripAreaVec_reflectY]
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY, planarDet_swap]
        linarith
    intro A' B' C' D' h1 hg1
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, hc2, _, _⟩
    have hc1g : 0 < planarDet (B' - A') (D' - A') + planarDet (B' - A') (C' - D') := by
      have hB : 0 < planarDet (C' - B') (A' - B') := h1.2.1
      have hB' : planarDet (C' - B') (A' - B') =
          planarDet (B' - A') (D' - A') + planarDet (B' - A') (C' - D') := by
        simp only [planarDet_def, PiLp.sub_apply]; ring
      linarith
    set δ := -planarDet (B' - A') (C' - D')
    have hδ : 0 < δ := neg_pos.mpr hg1
    refine ⟨(planarDet (B' - A') (D' - A') - δ) / (2 * P),
      (planarDet (C' - D') (D' - A') - δ) / (2 * P'),
      δ / (2 * (P * P')),
      div_pos (by dsimp [δ]; linarith) (by linarith),
      div_pos (by dsimp [δ]; linarith) (by linarith),
      div_pos hδ (by positivity), ?_⟩
    ext i
    have hst : suffixWeight p p' i = P' * p i + P * p' i - prefixWeight p p' i := by
      linarith [prefixWeight_add_suffixWeight p p' i]
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, vecV4Fin_apply, stripArea_eq_half_comb_of_ccw h1 hp hp' i,
      hst]
    dsimp [δ, P, P'] at hP hP' ⊢
    have hP_ne : ∑ j : Fin n, p j ≠ 0 := ne_of_gt hP
    have hP'_ne : ∑ j : Fin n, p' j ≠ 0 := ne_of_gt hP'
    have hPP'_ne : (∑ j : Fin n, p j) * (∑ j : Fin n, p' j) ≠ 0 := mul_ne_zero hP_ne hP'_ne
    field_simp [hP_ne, hP'_ne, hPP'_ne]; ring
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    set δ := 2 * (P * P') * c
    set c₁ := 2 * P * a + δ
    set c₂ := 2 * P' * b + δ
    have hδ : 0 < δ := by positivity
    have hc₁ : 0 < c₁ := by positivity
    have hc₂ : 0 < c₂ := by positivity
    have hγ₁ : 0 < c₁ + (-δ) := by
      have h1 : c₁ + (-δ) = 2 * P * a := by dsimp [c₁]; ring
      rw [h1]; positivity
    have hγ₂ : 0 < c₂ + (-δ) := by
      have h1 : c₂ + (-δ) = 2 * P' * b := by dsimp [c₂]; ring
      rw [h1]; positivity
    rcases exists_isCCWConvexQuad_of_cross (c₁ := c₁) (c₂ := c₂) (γ := -δ)
      hc₁ hc₂ hγ₁ hγ₂ with ⟨A, B, C, D, hccw, hdet1, hdet2, hdet3⟩
    refine ⟨A, B, C, D, Or.inl ⟨hccw, by rw [hdet3]; linarith⟩, ?_⟩
    ext i
    have hst : suffixWeight p p' i = P' * p i + P * p' i - prefixWeight p p' i := by
      linarith [prefixWeight_add_suffixWeight p p' i]
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, vecV4Fin_apply, stripArea_eq_half_comb_of_ccw hccw hp hp' i,
      hdet1, hdet2, hdet3, hst]
    dsimp [c₁, c₂, δ, P, P'] at hP hP' ⊢
    have hP_ne : ∑ j : Fin n, p j ≠ 0 := ne_of_gt hP
    have hP'_ne : ∑ j : Fin n, p' j ≠ 0 := ne_of_gt hP'
    have hPP'_ne : (∑ j : Fin n, p j) * (∑ j : Fin n, p' j) ≠ 0 := mul_ne_zero hP_ne hP'_ne
    field_simp [hP_ne, hP'_ne, hPP'_ne]; ring

/-- Decomposition `𝒜 = 𝒜_∥ ∪ 𝒜' ∪ 𝒜''` of area-attainable points in `ℝ^n`. -/
theorem areaAttainableFin_eq_union_regimes (n : ℕ) (p p' : Fin n → ℝ) :
    AreaAttainableFin n p p' =
      AreaAttainableParallelFin n p p' ∪
      AreaAttainableQ1Fin n p p' ∪
      AreaAttainableQ2Fin n p p' := by
  ext x
  simp only [AreaAttainableFin, AreaAttainableParallelFin, AreaAttainableQ1Fin,
    AreaAttainableQ2Fin, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hconv, rfl⟩
    rcases hconv with h1 | h2
    · rcases lt_trichotomy (planarDet (B - A) (C - D)) 0 with hlt | heq | hgt
      · right; exact ⟨A, B, C, D, Or.inl ⟨h1, hlt⟩, rfl⟩
      · left; left; exact ⟨A, B, C, D, Or.inl h1, heq, rfl⟩
      · left; right; exact ⟨A, B, C, D, Or.inl ⟨h1, hgt⟩, rfl⟩
    · rcases lt_trichotomy (planarDet (C - D) (B - A)) 0 with hlt | heq | hgt
      · right; exact ⟨A, B, C, D, Or.inr ⟨h2, hlt⟩, rfl⟩
      · left; left
        refine ⟨A, B, C, D, Or.inr h2, ?_, rfl⟩
        rw [areParallelOpposite_def, planarDet_swap, heq, neg_zero]
      · left; right; exact ⟨A, B, C, D, Or.inr ⟨h2, hgt⟩, rfl⟩
  · rintro ((⟨A, B, C, D, hconv, _, rfl⟩ | ⟨A, B, C, D, hq1, rfl⟩) | ⟨A, B, C, D, hq2, rfl⟩)
    · exact ⟨A, B, C, D, hconv, rfl⟩
    · rcases hq1 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ⟨A, B, C, D, Or.inl h1, rfl⟩
      · exact ⟨A, B, C, D, Or.inr h2, rfl⟩
    · rcases hq2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ⟨A, B, C, D, Or.inl h1, rfl⟩
      · exact ⟨A, B, C, D, Or.inr h2, rfl⟩

/-- Exact cone characterization of `AreaAttainableFin n p p'` for all `n ≥ 1` and all positive
ratio tuples `p, p' : Fin n → ℝ`. -/
theorem areaAttainableFin_eq_union {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    AreaAttainableFin n p p' =
      OpenAngle (vecV1Fin p) (vecV2Fin p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') := by
  rw [areaAttainableFin_eq_union_regimes,
    areaAttainableParallelFin_eq_openAngle hp hp',
    areaAttainableQ1Fin_eq_openTrihedralAngle hp hp',
    areaAttainableQ2Fin_eq_openTrihedralAngle hp hp']

/-- Every area-attainable tuple lies in the open first octant `(0, ∞)^n` (`main.tex`, line 121). -/
theorem areaAttainableFin_pos {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ AreaAttainableFin n p p') (i : Fin n) :
    0 < x i := by
  have hP : 0 < ∑ j : Fin n, p j := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < ∑ j : Fin n, p' j := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  have hv1 : 0 < vecV1Fin p i := hp i
  have hv2 : 0 < vecV2Fin p' i := hp' i
  have hv3 : 0 < vecV3Fin p p' i := prefixWeight_pos hp hp' i
  have hv4 : 0 < vecV4Fin p p' i := suffixWeight_pos hp hp' i
  rw [areaAttainableFin_eq_union hp hp'] at hx
  rcases hx with ((⟨a, b, ha, hb, rfl⟩ | ⟨a, b, c, ha, hb, hc, rfl⟩) |
    ⟨a, b, c, ha, hb, hc, rfl⟩)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity

/-- `AreaAttainableFin n p p'` is closed under positive scalar multiplication, i.e. is a union of
open rays from the origin (`main.tex`, line 121). -/
theorem smul_mem_areaAttainableFin {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ AreaAttainableFin n p p') :
    t • x ∈ AreaAttainableFin n p p' := by
  rw [areaAttainableFin_eq_union hp hp'] at hx ⊢
  rcases hx with ((⟨a, b, ha, hb, rfl⟩ | ⟨a, b, c, ha, hb, hc, rfl⟩) |
    ⟨a, b, c, ha, hb, hc, rfl⟩)
  · left; left
    refine ⟨t * a, t * b, mul_pos ht ha, mul_pos ht hb, ?_⟩
    module
  · left; right
    refine ⟨t * a, t * b, t * c, mul_pos ht ha, mul_pos ht hb, mul_pos ht hc, ?_⟩
    module
  · right
    refine ⟨t * a, t * b, t * c, mul_pos ht ha, mul_pos ht hb, mul_pos ht hc, ?_⟩
    module

end Papers.arxiv_2305_13070

module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.OrderTypes

import Mathlib.Data.Fintype.Sort

/-!
# Radial Counterclockwise Sorting Around the Bottom-Leftmost Pivot

For a finite planar point set $P \subset \mathbb{R}^2$ in general position, this module constructs
the bottom-leftmost pivot `bottomLeftPoint`, defines the strict total radial order `radialLt`,
and builds the canonical counterclockwise radial enumeration `radialOrderEquiv : Fin n ≃ ↥P`,
adapted from Section 1 & Section 2.3 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
*Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v1`).

## Main declarations

- `bottomLeftPoint`, `bottomLeftPoint_coord_le`, `bottomLeftPoint_coord_lt_of_ne`,
  `bottomLeftPoint_second_le`, `eq_of_mem_of_second_eq_bottomLeftPoint`.
- `radialLt`, `radialLt_def`, `radialLt_iff`, `isStrictTotalOrder_radialLt`.
- `radialOrderEquiv`, `radialOrderEquiv_zero`, `orientDet_radialOrderEquiv_zero_pos_of_val_pos`,
  `orientDet_radialOrderEquiv_zero_pos`.

## Source correspondence

- Section 1 & Section 2.3 (`Hamiltonicity.tex`, lines 251–278 & 434–450): counterclockwise radial
  enumeration around the bottom-leftmost vertex (`radialOrderEquiv`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Bottom-Leftmost Pivot and Radial Counterclockwise Sorting -/

section RadialSorting

private def lexYX (x : EuclideanSpace ℝ (Fin 2)) : ℝ ×ₗ ℝ :=
  toLex (x 1, x 0)

private lemma lexYX_injective : Function.Injective lexYX := by
  intro x y hxy
  have hp : (x 1, x 0) = (y 1, y 0) := congrArg ofLex hxy
  exact planePoint_ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1

/-- Unique bottom-leftmost point of a nonempty finite planar point set `P`, minimizing `(x 1, x 0)`
in lexicographic order. -/
noncomputable def bottomLeftPoint {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty) :
    ↥P :=
  ⟨(P.exists_min_image lexYX hne).choose, (P.exists_min_image lexYX hne).choose_spec.1⟩

/-- Every element of `P` lies lexicographically at or above `bottomLeftPoint hne` in `(y, x)`
coordinates. -/
theorem bottomLeftPoint_coord_le {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ P) :
    (bottomLeftPoint hne).1 1 < u 1 ∨
      ((bottomLeftPoint hne).1 1 = u 1 ∧ (bottomLeftPoint hne).1 0 ≤ u 0) := by
  have hle : lexYX (bottomLeftPoint hne).1 ≤ lexYX u :=
    (P.exists_min_image lexYX hne).choose_spec.2 u hu
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [lexYX, lexYX, Prod.Lex.lt_iff] at hlt
    exact hlt.imp id fun ⟨h1, h0⟩ ↦ ⟨h1, h0.le⟩
  · have h := lexYX_injective heq
    exact Or.inr ⟨congrArg (· 1) h, (congrArg (· 0) h).le⟩

/-- Every point `u ∈ P` distinct from `bottomLeftPoint hne` strictly exceeds `bottomLeftPoint hne`
in `(y, x)` lexicographic order. -/
theorem bottomLeftPoint_coord_lt_of_ne {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ P) (hne_u : u ≠ (bottomLeftPoint hne).1) :
    (bottomLeftPoint hne).1 1 < u 1 ∨
      ((bottomLeftPoint hne).1 1 = u 1 ∧ (bottomLeftPoint hne).1 0 < u 0) := by
  have hle : lexYX (bottomLeftPoint hne).1 ≤ lexYX u :=
    (P.exists_min_image lexYX hne).choose_spec.2 u hu
  have hne_lex : lexYX (bottomLeftPoint hne).1 ≠ lexYX u :=
    fun h ↦ hne_u (lexYX_injective h).symm
  simpa [lexYX, Prod.Lex.lt_iff] using lt_of_le_of_ne hle hne_lex

/-- The second coordinate of `bottomLeftPoint hne` is minimal among all points in `P`. -/
theorem bottomLeftPoint_second_le {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ P) :
    (bottomLeftPoint hne).1 1 ≤ u 1 := by
  rcases bottomLeftPoint_coord_le hne hu with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- In a general-position planar set `P`, at most one point distinct from `bottomLeftPoint hne`
shares its horizontal line `y = (bottomLeftPoint hne).1 1`. -/
theorem eq_of_mem_of_second_eq_bottomLeftPoint {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hne : P.Nonempty) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ P) (hv : v ∈ P)
    (hu0 : u ≠ (bottomLeftPoint hne).1) (hv0 : v ≠ (bottomLeftPoint hne).1)
    (huy : u 1 = (bottomLeftPoint hne).1 1) (hvy : v 1 = (bottomLeftPoint hne).1 1) :
    u = v := by
  by_contra huv
  refine isInGeneralPosition_iff_orientDet_ne_zero.mp hP
    (bottomLeftPoint hne).2 hu hv hu0.symm huv hv0.symm ?_
  rw [orientDet_eq, huy, hvy]
  ring

/-- Counterclockwise radial strict-order relation around `bottomLeftPoint hne` on the remaining
points `{x : ↥P // x ≠ bottomLeftPoint hne}`. -/
@[expose]
def radialLt {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty)
    (u v : {x : ↥P // x ≠ bottomLeftPoint hne}) : Prop :=
  0 < orientDet (bottomLeftPoint hne).1 u.1.1 v.1.1

/-- Definitional unfolding of `radialLt`. -/
theorem radialLt_def {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty)
    (u v : {x : ↥P // x ≠ bottomLeftPoint hne}) :
    radialLt hne u v = (0 < orientDet (bottomLeftPoint hne).1 u.1.1 v.1.1) := rfl

@[simp, grind =]
theorem radialLt_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} (hne : P.Nonempty)
    {u v : {x : ↥P // x ≠ bottomLeftPoint hne}} :
    radialLt hne u v ↔ 0 < orientDet (bottomLeftPoint hne).1 u.1.1 v.1.1 := Iff.rfl

/-- For any general-position planar point set `P`, counterclockwise radial comparison `radialLt hne`
around `bottomLeftPoint hne` is a strict total order on `{x : ↥P // x ≠ bottomLeftPoint hne}`. -/
theorem isStrictTotalOrder_radialLt {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hne : P.Nonempty) :
    IsStrictTotalOrder {x : ↥P // x ≠ bottomLeftPoint hne} (radialLt hne) where
  irrefl u := by
    rw [radialLt_iff, orientDet_self_right]
    exact lt_irrefl 0
  trichotomous u v h1 h2 := by
    by_contra huv
    have huv_val : u.1.1 ≠ v.1.1 := fun h ↦ huv (Subtype.ext (Subtype.ext h))
    have hu0 : (bottomLeftPoint hne).1 ≠ u.1.1 := fun h ↦ u.2 (Subtype.ext h.symm)
    have hv0 : (bottomLeftPoint hne).1 ≠ v.1.1 := fun h ↦ v.2 (Subtype.ext h.symm)
    have hne_det := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
      (bottomLeftPoint hne).2 u.1.2 v.1.2 hu0 huv_val hv0
    rw [radialLt_iff] at h1 h2
    rw [orientDet_swap_right] at h2
    rcases lt_or_gt_of_ne hne_det with hneg | hpos <;> linarith
  trans u v w huv hvw := by
    rw [radialLt_iff, orientDet_eq] at huv hvw ⊢
    have hu_lt := bottomLeftPoint_coord_lt_of_ne hne u.1.2 (fun h ↦ u.2 (Subtype.ext h))
    have hv_lt := bottomLeftPoint_coord_lt_of_ne hne v.1.2 (fun h ↦ v.2 (Subtype.ext h))
    have hw_lt := bottomLeftPoint_coord_lt_of_ne hne w.1.2 (fun h ↦ w.2 (Subtype.ext h))
    have hyu : 0 ≤ u.1.1 1 - (bottomLeftPoint hne).1 1 := by
      rcases hu_lt with h1 | ⟨h1, _⟩ <;> linarith
    have hyv_pos : 0 < v.1.1 1 - (bottomLeftPoint hne).1 1 := by
      rcases hv_lt with h1 | ⟨h1, _⟩
      · linarith
      · exfalso
        rw [← h1, sub_self, mul_zero, zero_sub] at huv
        nlinarith
    have hyw_pos : 0 < w.1.1 1 - (bottomLeftPoint hne).1 1 := by
      rcases hw_lt with h1 | ⟨h1, _⟩
      · linarith
      · exfalso
        rw [← h1, sub_self, mul_zero, zero_sub] at hvw
        nlinarith
    nlinarith

private noncomputable def monoEquivOfSTO {α : Type*} [Fintype α] (r : α → α → Prop)
    [IsStrictTotalOrder α r] {k : ℕ} (hk : Fintype.card α = k) :
    { e : Fin k ≃ α // ∀ ⦃a b : Fin k⦄, a < b → r (e a) (e b) } :=
  let _ := Classical.decRel r
  let _ : LinearOrder α := linearOrderOfSTO r
  let e := monoEquivOfFin α hk
  ⟨e.toEquiv, fun _ _ hab ↦ e.strictMono hab⟩

private noncomputable def radialRestPack {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) :
    let hne : P.Nonempty := Finset.card_pos.mp (by omega)
    { e : Fin (n - 1) ≃ {x : ↥P // x ≠ bottomLeftPoint hne} //
      ∀ ⦃a b : Fin (n - 1)⦄, a < b → radialLt hne (e a) (e b) } :=
  let hne : P.Nonempty := Finset.card_pos.mp (by omega)
  let _ := isStrictTotalOrder_radialLt hP hne
  let _ := Classical.decEq ↥P
  have hcard : Fintype.card {x : ↥P // x ≠ bottomLeftPoint hne} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hn, Fintype.card_unique]
  monoEquivOfSTO (radialLt hne) hcard

private noncomputable def radialRestEquiv {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) :
    Fin (n - 1) ≃ {x : ↥P // x ≠ bottomLeftPoint (Finset.card_pos.mp (by omega))} :=
  (radialRestPack hP hn hn3).1

private lemma radialRestEquiv_lt {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    {a b : Fin (n - 1)} (hab : a < b) :
    radialLt (Finset.card_pos.mp (by omega))
      (radialRestEquiv hP hn hn3 a) (radialRestEquiv hP hn hn3 b) :=
  (radialRestPack hP hn hn3).2 hab

/-- Canonical counterclockwise radial enumeration `Fin n ≃ ↥P` of a general-position planar point
set `P` of cardinality `n ≥ 3`, sending index `0` to `bottomLeftPoint` and `1, ..., n - 1` to the
remaining points of `P` ordered by `radialLt`. -/
noncomputable def radialOrderEquiv {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) :
    Fin n ≃ ↥P :=
  let hne : P.Nonempty := Finset.card_pos.mp (by omega)
  let eRest := radialRestEquiv hP hn hn3
  { toFun := fun i ↦
      if h0 : i.val = 0 then bottomLeftPoint hne
      else (eRest ⟨i.val - 1, by omega⟩).1
    invFun := fun x ↦
      let _ := Classical.decEq ↥P
      if hx : x = bottomLeftPoint hne then ⟨0, by omega⟩
      else ⟨(eRest.symm ⟨x, hx⟩).val + 1, by omega⟩
    left_inv := fun i ↦ by
      classical
      dsimp only
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0, dite_eq_left rfl]
        exact Fin.ext h0.symm
      · rw [dite_eq_right h0]
        have hne_pt : (eRest ⟨i.val - 1, by omega⟩).1 ≠ bottomLeftPoint hne :=
          (eRest ⟨i.val - 1, by omega⟩).2
        rw [dite_eq_right hne_pt]
        apply Fin.ext
        dsimp only
        have hsub : (⟨(eRest ⟨i.val - 1, by omega⟩).1, hne_pt⟩ :
            {x : ↥P // x ≠ bottomLeftPoint hne}) = eRest ⟨i.val - 1, by omega⟩ :=
          Subtype.ext rfl
        rw [hsub, eRest.symm_apply_apply]
        dsimp only
        omega
    right_inv := fun x ↦ by
      classical
      dsimp only
      by_cases hx : x = bottomLeftPoint hne
      · rw [dite_eq_left hx, dite_eq_left rfl]
        exact hx.symm
      · rw [dite_eq_right hx]
        have hne0 : (⟨(eRest.symm ⟨x, hx⟩).val + 1, by omega⟩ : Fin n).val ≠ 0 := by
          dsimp only; omega
        rw [dite_eq_right hne0]
        have hfin : (⟨(⟨(eRest.symm ⟨x, hx⟩).val + 1, by omega⟩ : Fin n).val - 1, by omega⟩ :
            Fin (n - 1)) = eRest.symm ⟨x, hx⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hfin, eRest.apply_symm_apply] }

private lemma radialOrderEquiv_apply_def {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) (i : Fin n) :
    radialOrderEquiv hP hn hn3 i =
      if _ : i.val = 0 then bottomLeftPoint (Finset.card_pos.mp (by omega))
      else (radialRestEquiv hP hn hn3 ⟨i.val - 1, by omega⟩).1 := rfl

/-- Index `0` under `radialOrderEquiv` is the bottom-leftmost point of `P`. -/
theorem radialOrderEquiv_zero {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n) :
    radialOrderEquiv hP hn hn3 0 = bottomLeftPoint (Finset.card_pos.mp (by omega)) := by
  rw [radialOrderEquiv_apply_def]
  exact dite_eq_left (Fin.val_zero n)

/-- Strict counterclockwise orientation around index `0` for `radialOrderEquiv` (index-value form,
without `[NeZero n]`). -/
theorem orientDet_radialOrderEquiv_zero_pos_of_val_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    {i j : Fin n} (hi : 0 < i.val) (hij : i < j) :
    0 < orientDet (radialOrderEquiv hP hn hn3 ⟨0, by omega⟩)
      (radialOrderEquiv hP hn hn3 i) (radialOrderEquiv hP hn hn3 j) := by
  have hj : 0 < j.val := lt_trans hi (Fin.lt_def.mp hij)
  have hz : radialOrderEquiv hP hn hn3 ⟨0, by omega⟩ =
      bottomLeftPoint (Finset.card_pos.mp (by omega)) := by
    rw [radialOrderEquiv_apply_def]; exact dite_eq_left rfl
  have hi_eq : radialOrderEquiv hP hn hn3 i =
      (radialRestEquiv hP hn hn3 ⟨i.val - 1, by omega⟩).1 := by
    rw [radialOrderEquiv_apply_def]; exact dite_eq_right (by omega)
  have hj_eq : radialOrderEquiv hP hn hn3 j =
      (radialRestEquiv hP hn hn3 ⟨j.val - 1, by omega⟩).1 := by
    rw [radialOrderEquiv_apply_def]; exact dite_eq_right (by omega)
  rw [hz, hi_eq, hj_eq]
  exact radialRestEquiv_lt hP hn hn3 (by rw [Fin.lt_def] at hij ⊢; dsimp only; omega)

/-- Every pair of indices `0 < i < j` in `Fin n` has strictly positive orientation determinant with
the pivot `radialOrderEquiv hP hn hn3 0`. -/
theorem orientDet_radialOrderEquiv_zero_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} [NeZero n]
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    ⦃i j : Fin n⦄ (hi : (0 : Fin n) < i) (hij : i < j) :
    0 < orientDet (radialOrderEquiv hP hn hn3 0)
      (radialOrderEquiv hP hn hn3 i) (radialOrderEquiv hP hn hn3 j) := by
  have hz : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (Fin.val_zero n)
  rw [hz] at hi ⊢
  exact orientDet_radialOrderEquiv_zero_pos_of_val_pos hP hn hn3 hi hij

end RadialSorting

end Papers.arxiv_2303_16700

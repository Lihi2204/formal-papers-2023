module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v2),
   https://arxiv.org/abs/2311.13072v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.Ring

/-!
# Grids, Dihedral Actions, Shifts, and Right Stabilizers

This module formalizes Sections 1.1–1.3 and the foundational group-action carriers of Section 1.5
of Peter Kagey and William Keehn, *Counting tilings of the $n \times m$ grid, cylinder, and torus*
(`arXiv:2311.13072v2`), under standard Lean axioms:

1. **Grids and cells** (`Cell n m := ZMod n × ZMod m`).
2. **Dihedral symmetries** of the square (`DihedralGroup 4`, denoted $D_8$ in the source) and of
   the rectangle (`rectDihedral`, the Klein-four subgroup $\langle r^2, f \rangle \le D_8$
   isomorphic to `DihedralGroup 2`, denoted $D_4$ in the source), together with their right actions
   on cells (`sqCellAct`, `rectCellAct`) and the rectangular-grid group wrapper `RectGridGroup`.
3. **Cylindrical and toroidal shift actions** of $\mathbb{Z}/n\mathbb{Z}$ and
   $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ on cells (`cylShift`, `torusShift`).
4. **Right stabilizers** `rightStabilizer` and their conjugation law under right group actions.

## Main declarations

- `Papers.arxiv_2311_13072.Cell`: the $n \times m$ grid $\mathbb{Z}/n\mathbb{Z} \times
  \mathbb{Z}/m\mathbb{Z}$.
- `Papers.arxiv_2311_13072.rot90`, `Papers.arxiv_2311_13072.flipH`,
  `Papers.arxiv_2311_13072.rectDihedral`, `Papers.arxiv_2311_13072.rectDihedralMulEquiv`:
  generators of $D_8$ and the rectangular dihedral subgroup $D_4 \le D_8$.
- `Papers.arxiv_2311_13072.sqCellAct`, `Papers.arxiv_2311_13072.rectCellAct`,
  `Papers.arxiv_2311_13072.RectGridGroup`: dihedral right actions on grid cells.
- `Papers.arxiv_2311_13072.cylShift`, `Papers.arxiv_2311_13072.torusShift`: cylindrical and
  toroidal shift maps on cells.
- `Papers.arxiv_2311_13072.rightStabilizer`: right stabilizer subgroup $G_x \le G$.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v2`):
  - Section 1.1 (`main.tex:254-257`): `Cell`, `card_cell`, `val_neg_one_sub`.
  - Section 1.2, `\label{def:dihedralAction}` (`main.tex:289-302`): `rot90`, `rot180`, `rot270`,
    `flipH`, `flipDiag`, `flipV`, `flipAntidiag`, `rectDihedral`, `sqCellAct`, `rectCellAct`.
  - Section 1.3, `\label{def:cylindricalAction}` (`main.tex:320-327`) and
    `\label{def:torusAction}` (`main.tex:329-339`): `cylShift`, `torusShift`.
  - Section 1.5 (`main.tex:553-557, 619-621`): `rightStabilizer`, `rightStabilizer_op_smul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### 1.1 Grids and Cells -/

/-- A cell of the $n \times m$ grid $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$. -/
abbrev Cell (n m : ℕ) : Type := ZMod n × ZMod m

/-- Cardinality of the $n \times m$ grid $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ for
positive dimensions $n, m$. -/
theorem card_cell (n m : ℕ) [NeZero n] [NeZero m] : Fintype.card (Cell n m) = n * m := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

/-- In $0$-indexed coordinates on `ZMod n` (`n > 0`), `-1 - x` has representative
`n - 1 - x.val`. -/
theorem val_neg_one_sub {n : ℕ} [NeZero n] (x : ZMod n) :
    (-1 - x).val = n - 1 - x.val := by
  have hx : x.val < n := ZMod.val_lt x
  have hlt : n - 1 - x.val < n := by omega
  have heq : ((n - 1 - x.val : ℕ) : ZMod n) = -1 - x := by
    have hsum : (n - 1 - x.val) + 1 + x.val = n := by omega
    have hcast : (((n - 1 - x.val) + 1 + x.val : ℕ) : ZMod n) = (n : ZMod n) :=
      congrArg Nat.cast hsum
    push_cast at hcast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at hcast
    calc
      ((n - 1 - x.val : ℕ) : ZMod n) =
          (((n - 1 - x.val : ℕ) : ZMod n) + 1 + x) - 1 - x := by ring
      _ = 0 - 1 - x := by rw [hcast]
      _ = -1 - x := by ring
  rw [← heq, ZMod.val_natCast_of_lt hlt]

/-! ### 1.2 Dihedral Symmetries of the Square and Rectangle -/

/-- Counterclockwise $90^\circ$ rotation $r \in D_8$ (`DihedralGroup 4`). -/
def rot90 : DihedralGroup 4 := .r 1

/-- $180^\circ$ rotation $r^2 \in D_8$. -/
def rot180 : DihedralGroup 4 := .r 2

/-- Counterclockwise $270^\circ$ ($-90^\circ$) rotation $r^3 \in D_8$. -/
def rot270 : DihedralGroup 4 := .r 3

/-- Horizontal reflection $f \in D_8$ (across the vertical midline). -/
def flipH : DihedralGroup 4 := .sr 0

/-- Diagonal reflection $rf \in D_8$ (across the line $y = x$). -/
def flipDiag : DihedralGroup 4 := .sr 3

/-- Vertical reflection $r^2 f \in D_8$ (across the horizontal midline). -/
def flipV : DihedralGroup 4 := .sr 2

/-- Antidiagonal reflection $r^3 f \in D_8$ (matrix transposition). -/
def flipAntidiag : DihedralGroup 4 := .sr 1

theorem rot90_def : rot90 = .r 1 := rfl
theorem rot180_def : rot180 = .r 2 := rfl
theorem rot270_def : rot270 = .r 3 := rfl
theorem flipH_def : flipH = .sr 0 := rfl
theorem flipDiag_def : flipDiag = .sr 3 := rfl
theorem flipV_def : flipV = .sr 2 := rfl
theorem flipAntidiag_def : flipAntidiag = .sr 1 := rfl

@[simp] theorem rot90_pow_four : rot90 ^ 4 = 1 := DihedralGroup.r_one_pow_n
@[simp] theorem rot90_sq : rot90 ^ 2 = rot180 := by
  simp only [sq, rot90, rot180, DihedralGroup.r_mul_r]; decide
@[simp] theorem rot90_cube : rot90 ^ 3 = rot270 := by
  rw [pow_succ, rot90_sq]; simp only [rot180, rot90, rot270, DihedralGroup.r_mul_r]; decide
@[simp] theorem rot180_sq : rot180 ^ 2 = 1 := by
  simp only [sq, rot180, DihedralGroup.one_def, DihedralGroup.r_mul_r]; decide
@[simp] theorem flipH_sq : flipH ^ 2 = 1 := by simp [flipH, sq]
@[simp] theorem flipDiag_sq : flipDiag ^ 2 = 1 := by simp [flipDiag, sq]
@[simp] theorem flipV_sq : flipV ^ 2 = 1 := by simp [flipV, sq]
@[simp] theorem flipAntidiag_sq : flipAntidiag ^ 2 = 1 := by simp [flipAntidiag, sq]

@[simp] theorem rot90_inv : rot90⁻¹ = rot270 := by
  simp only [rot90, rot270, DihedralGroup.inv_r]; decide
@[simp] theorem rot180_inv : rot180⁻¹ = rot180 := by
  simp only [rot180, DihedralGroup.inv_r]; decide
@[simp] theorem rot270_inv : rot270⁻¹ = rot90 := by
  simp only [rot90, rot270, DihedralGroup.inv_r]; decide
@[simp] theorem flipH_inv : flipH⁻¹ = flipH := by simp [flipH]
@[simp] theorem flipDiag_inv : flipDiag⁻¹ = flipDiag := by simp [flipDiag]
@[simp] theorem flipV_inv : flipV⁻¹ = flipV := by simp [flipV]
@[simp] theorem flipAntidiag_inv : flipAntidiag⁻¹ = flipAntidiag := by simp [flipAntidiag]

@[simp] theorem rot90_mul_rot90 : rot90 * rot90 = rot180 := by
  simp only [rot90, rot180, DihedralGroup.r_mul_r]; decide
@[simp] theorem rot90_mul_rot180 : rot90 * rot180 = rot270 := by
  simp only [rot90, rot180, rot270, DihedralGroup.r_mul_r]; decide
@[simp] theorem rot90_mul_rot270 : rot90 * rot270 = 1 := by
  simp only [rot90, rot270, DihedralGroup.one_def, DihedralGroup.r_mul_r]; decide
@[simp] theorem rot90_mul_flipH : rot90 * flipH = flipDiag := by
  simp only [rot90, flipH, flipDiag, DihedralGroup.r_mul_sr]; decide
@[simp] theorem rot90_mul_flipDiag : rot90 * flipDiag = flipV := by
  simp only [rot90, flipDiag, flipV, DihedralGroup.r_mul_sr]; decide
@[simp] theorem rot90_mul_flipV : rot90 * flipV = flipAntidiag := by
  simp only [rot90, flipV, flipAntidiag, DihedralGroup.r_mul_sr]; decide
@[simp] theorem rot90_mul_flipAntidiag : rot90 * flipAntidiag = flipH := by
  simp only [rot90, flipAntidiag, flipH, DihedralGroup.r_mul_sr]; decide

@[simp] theorem flipH_mul_rot90 : flipH * rot90 = flipAntidiag := by
  simp only [flipH, rot90, flipAntidiag, DihedralGroup.sr_mul_r]; decide
@[simp] theorem flipH_mul_rot180 : flipH * rot180 = flipV := by
  simp only [flipH, rot180, flipV, DihedralGroup.sr_mul_r]; decide
@[simp] theorem flipH_mul_rot270 : flipH * rot270 = flipDiag := by
  simp only [flipH, rot270, flipDiag, DihedralGroup.sr_mul_r]; decide
@[simp] theorem flipH_mul_self : flipH * flipH = 1 := by simp [flipH]
@[simp] theorem flipH_mul_flipDiag : flipH * flipDiag = rot270 := by
  simp only [flipH, flipDiag, rot270, DihedralGroup.sr_mul_sr]; decide
@[simp] theorem flipH_mul_flipV : flipH * flipV = rot180 := by
  simp only [flipH, flipV, rot180, DihedralGroup.sr_mul_sr]; decide
@[simp] theorem flipH_mul_flipAntidiag : flipH * flipAntidiag = rot90 := by
  simp only [flipH, flipAntidiag, rot90, DihedralGroup.sr_mul_sr]; decide

@[simp] theorem rot180_mul_self : rot180 * rot180 = 1 := by
  simp only [rot180, DihedralGroup.one_def, DihedralGroup.r_mul_r]; decide
@[simp] theorem rot180_mul_flipH : rot180 * flipH = flipV := by
  simp only [rot180, flipH, flipV, DihedralGroup.r_mul_sr]; decide
@[simp] theorem rot180_mul_flipV : rot180 * flipV = flipH := by
  simp only [rot180, flipH, flipV, DihedralGroup.r_mul_sr]; decide
@[simp] theorem flipV_mul_rot180 : flipV * rot180 = flipH := by
  simp only [rot180, flipH, flipV, DihedralGroup.sr_mul_r]; decide
@[simp] theorem flipV_mul_flipH : flipV * flipH = rot180 := by
  simp only [rot180, flipH, flipV, DihedralGroup.sr_mul_sr]; decide
@[simp] theorem flipV_mul_self : flipV * flipV = 1 := by simp [flipV]
@[simp] theorem flipDiag_mul_self : flipDiag * flipDiag = 1 := by simp [flipDiag]
@[simp] theorem flipAntidiag_mul_self : flipAntidiag * flipAntidiag = 1 := by simp [flipAntidiag]

/-- Exhaustive 8-element decomposition of $D_8$ (`DihedralGroup 4`). -/
theorem dihedral4_cases (g : DihedralGroup 4) :
    g = 1 ∨ g = rot90 ∨ g = rot180 ∨ g = rot270 ∨
      g = flipH ∨ g = flipDiag ∨ g = flipV ∨ g = flipAntidiag := by
  rw [DihedralGroup.one_def]
  revert g; decide

/-- The generators $r$ (`rot90`) and $f$ (`flipH`) generate all of $D_8$ (`DihedralGroup 4`). -/
theorem closure_rot90_flipH : Subgroup.closure ({rot90, flipH} : Set (DihedralGroup 4)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rcases dihedral4_cases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (by simp)
  · rw [← rot90_sq]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) 2
  · rw [← rot90_cube]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) 3
  · exact Subgroup.subset_closure (by simp)
  · rw [← rot90_mul_flipH]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
  · rw [← rot180_mul_flipH, ← rot90_sq]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) 2)
      (Subgroup.subset_closure (by simp))
  · rw [← flipH_mul_rot90]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))

/-- Boolean membership test for the rectangular dihedral subgroup
$D_4 = \{1, r^2, f, r^2 f\} \le D_8$. -/
def isRectDihedralElem : DihedralGroup 4 → Bool
  | .r i => match Fin.val i with | 0 | 2 => true | _ => false
  | .sr i => match Fin.val i with | 0 | 2 => true | _ => false

theorem isRectDihedralElem_def (g : DihedralGroup 4) :
    isRectDihedralElem g =
      match g with
      | .r i => match Fin.val i with | 0 | 2 => true | _ => false
      | .sr i => match Fin.val i with | 0 | 2 => true | _ => false := rfl

/-- The dihedral group of the rectangle $D_4 = \langle r^2, f \rangle \le D_8$, realized as a
subgroup of `DihedralGroup 4`. -/
def rectDihedral : Subgroup (DihedralGroup 4) where
  carrier := {g | isRectDihedralElem g = true}
  mul_mem' {a b} ha hb := by
    rcases a with i | i <;> rcases b with j | j <;>
      (simp only [Set.mem_ofPred_eq, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] at ha hb ⊢
       revert i j ha hb; decide)
  one_mem' := by rw [Set.mem_ofPred_eq, DihedralGroup.one_def]; rfl
  inv_mem' {a} ha := by
    rcases a with i | i <;>
      (simp only [Set.mem_ofPred_eq, DihedralGroup.inv_r, DihedralGroup.inv_sr] at ha ⊢
       revert i ha; decide)

/-- Computable decidable membership in `rectDihedral`. -/
instance instDecidableMemRectDihedral (g : DihedralGroup 4) : Decidable (g ∈ rectDihedral) :=
  inferInstanceAs (Decidable (isRectDihedralElem g = true))

theorem mem_rectDihedral_iff (g : DihedralGroup 4) :
    g ∈ rectDihedral ↔ g = 1 ∨ g = rot180 ∨ g = flipH ∨ g = flipV := by
  change isRectDihedralElem g = true ↔ _
  rw [DihedralGroup.one_def]
  revert g; decide

@[simp] theorem rot180_mem_rectDihedral : rot180 ∈ rectDihedral := by
  change isRectDihedralElem rot180 = true; rfl
@[simp] theorem flipH_mem_rectDihedral : flipH ∈ rectDihedral := by
  change isRectDihedralElem flipH = true; rfl
@[simp] theorem flipV_mem_rectDihedral : flipV ∈ rectDihedral := by
  change isRectDihedralElem flipV = true; rfl

/-- $180^\circ$ rotation $r^2$ as an element of `rectDihedral`. -/
def rectRot180 : rectDihedral := ⟨rot180, rot180_mem_rectDihedral⟩

/-- Horizontal reflection $f$ as an element of `rectDihedral`. -/
def rectFlipH : rectDihedral := ⟨flipH, flipH_mem_rectDihedral⟩

/-- Vertical reflection $r^2 f$ as an element of `rectDihedral`. -/
def rectFlipV : rectDihedral := ⟨flipV, flipV_mem_rectDihedral⟩

theorem rectRot180_def : rectRot180 = ⟨rot180, rot180_mem_rectDihedral⟩ := rfl
theorem rectFlipH_def : rectFlipH = ⟨flipH, flipH_mem_rectDihedral⟩ := rfl
theorem rectFlipV_def : rectFlipV = ⟨flipV, flipV_mem_rectDihedral⟩ := rfl

/-- Exhaustive 4-element decomposition of `rectDihedral` ($D_4$). -/
theorem rectDihedral_cases (g : rectDihedral) :
    g = 1 ∨ g = rectRot180 ∨ g = rectFlipH ∨ g = rectFlipV := by
  rcases g with ⟨g, hg⟩
  rw [mem_rectDihedral_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

@[simp] theorem rectRot180_mul_self : rectRot180 * rectRot180 = 1 :=
  Subtype.ext rot180_mul_self
@[simp] theorem rectRot180_mul_flipH : rectRot180 * rectFlipH = rectFlipV :=
  Subtype.ext rot180_mul_flipH
@[simp] theorem rectRot180_mul_flipV : rectRot180 * rectFlipV = rectFlipH :=
  Subtype.ext rot180_mul_flipV
@[simp] theorem rectFlipH_mul_rot180 : rectFlipH * rectRot180 = rectFlipV :=
  Subtype.ext flipH_mul_rot180
@[simp] theorem rectFlipH_mul_self : rectFlipH * rectFlipH = 1 :=
  Subtype.ext flipH_mul_self
@[simp] theorem rectFlipH_mul_flipV : rectFlipH * rectFlipV = rectRot180 :=
  Subtype.ext flipH_mul_flipV
@[simp] theorem rectFlipV_mul_rot180 : rectFlipV * rectRot180 = rectFlipH :=
  Subtype.ext flipV_mul_rot180
@[simp] theorem rectFlipV_mul_flipH : rectFlipV * rectFlipH = rectRot180 :=
  Subtype.ext flipV_mul_flipH
@[simp] theorem rectFlipV_mul_self : rectFlipV * rectFlipV = 1 :=
  Subtype.ext flipV_mul_self

/-- `rectDihedral` agrees with $\langle r^2, f \rangle$. -/
theorem rectDihedral_eq_closure :
    rectDihedral = Subgroup.closure ({rot180, flipH} : Set (DihedralGroup 4)) := by
  apply le_antisymm
  · intro g hg
    rw [mem_rectDihedral_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [← rot180_mul_flipH]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  · rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact rot180_mem_rectDihedral
    · exact flipH_mem_rectDihedral

/-- Explicit group isomorphism `rectDihedral ≃* DihedralGroup 2`. -/
def rectDihedralMulEquiv : rectDihedral ≃* DihedralGroup 2 where
  toFun g := match g.1 with
    | .r i => match Fin.val i with | 2 => .r 1 | _ => .r 0
    | .sr i => match Fin.val i with | 2 => .sr 1 | _ => .sr 0
  invFun h := match h with
    | .r i => match Fin.val i with | 1 => rectRot180 | _ => 1
    | .sr i => match Fin.val i with | 1 => rectFlipV | _ => rectFlipH
  left_inv g := by
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · exact Subtype.ext (by simp only [Subgroup.coe_one, DihedralGroup.one_def])
    · rfl
    · rfl
    · rfl
  right_inv h := by revert h; decide
  map_mul' a b := by
    rcases rectDihedral_cases a with rfl | rfl | rfl | rfl <;>
      rcases rectDihedral_cases b with rfl | rfl | rfl | rfl <;>
      (simp only [one_mul, mul_one, Subgroup.coe_one, DihedralGroup.one_def, rectRot180, rectFlipH,
         rectFlipV, rot180, flipH, flipV, Subgroup.coe_mul, DihedralGroup.r_mul_r,
         DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
       decide)

@[simp]
theorem card_rectDihedral : Fintype.card rectDihedral = 4 := by
  rw [Fintype.card_congr rectDihedralMulEquiv.toEquiv, DihedralGroup.card]

/-- Right action of $D_8$ (`DihedralGroup 4`) on a cell $(x, y)$ of the $n \times n$ grid. -/
def sqCellAct {n : ℕ} (g : DihedralGroup 4) (c : Cell n n) : Cell n n :=
  match g with
  | .r i => match Fin.val i with
    | 0 => (c.1, c.2)
    | 1 => (-1 - c.2, c.1)
    | 2 => (-1 - c.1, -1 - c.2)
    | _ => (c.2, -1 - c.1)
  | .sr i => match Fin.val i with
    | 0 => (-1 - c.1, c.2)
    | 3 => (c.2, c.1)
    | 2 => (c.1, -1 - c.2)
    | _ => (-1 - c.2, -1 - c.1)

@[simp] theorem sqCellAct_one {n : ℕ} (c : Cell n n) : sqCellAct 1 c = c := by
  rw [DihedralGroup.one_def]; rcases c with ⟨x, y⟩; rfl
@[simp] theorem sqCellAct_rot90 {n : ℕ} (x y : ZMod n) :
    sqCellAct rot90 (x, y) = (-1 - y, x) := rfl
@[simp] theorem sqCellAct_rot180 {n : ℕ} (x y : ZMod n) :
    sqCellAct rot180 (x, y) = (-1 - x, -1 - y) := rfl
@[simp] theorem sqCellAct_rot270 {n : ℕ} (x y : ZMod n) :
    sqCellAct rot270 (x, y) = (y, -1 - x) := rfl
@[simp] theorem sqCellAct_flipH {n : ℕ} (x y : ZMod n) :
    sqCellAct flipH (x, y) = (-1 - x, y) := rfl
@[simp] theorem sqCellAct_flipDiag {n : ℕ} (x y : ZMod n) :
    sqCellAct flipDiag (x, y) = (y, x) := rfl
@[simp] theorem sqCellAct_flipV {n : ℕ} (x y : ZMod n) :
    sqCellAct flipV (x, y) = (x, -1 - y) := rfl
@[simp] theorem sqCellAct_flipAntidiag {n : ℕ} (x y : ZMod n) :
    sqCellAct flipAntidiag (x, y) = (-1 - y, -1 - x) := rfl

private lemma sqCellAct_rot90_mul {n : ℕ} (b : DihedralGroup 4) (c : Cell n n) :
    sqCellAct (rot90 * b) c = sqCellAct b (sqCellAct rot90 c) := by
  rcases c with ⟨x, y⟩
  rcases dihedral4_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_one, rot90_mul_rot90, rot90_mul_rot180, rot90_mul_rot270, rot90_mul_flipH,
      rot90_mul_flipDiag, rot90_mul_flipV, rot90_mul_flipAntidiag, sqCellAct_one,
      sqCellAct_rot90, sqCellAct_rot180, sqCellAct_rot270, sqCellAct_flipH, sqCellAct_flipDiag,
      sqCellAct_flipV, sqCellAct_flipAntidiag] <;>
    exact Prod.ext (by ring) (by ring)

private lemma sqCellAct_flipH_mul {n : ℕ} (b : DihedralGroup 4) (c : Cell n n) :
    sqCellAct (flipH * b) c = sqCellAct b (sqCellAct flipH c) := by
  rcases c with ⟨x, y⟩
  rcases dihedral4_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_one, flipH_mul_rot90, flipH_mul_rot180, flipH_mul_rot270, flipH_mul_self,
      flipH_mul_flipDiag, flipH_mul_flipV, flipH_mul_flipAntidiag, sqCellAct_one,
      sqCellAct_rot90, sqCellAct_rot180, sqCellAct_rot270, sqCellAct_flipH, sqCellAct_flipDiag,
      sqCellAct_flipV, sqCellAct_flipAntidiag] <;>
    exact Prod.ext (by ring) (by ring)

/-- Right-action associativity for `sqCellAct`: `(c · a) · b = c · (a * b)`. -/
theorem sqCellAct_mul {n : ℕ} (a b : DihedralGroup 4) (c : Cell n n) :
    sqCellAct (a * b) c = sqCellAct b (sqCellAct a c) := by
  have h180 : ∀ (d : DihedralGroup 4) (p : Cell n n),
      sqCellAct (rot180 * d) p = sqCellAct d (sqCellAct rot180 p) := fun d p ↦ by
    calc
      sqCellAct (rot180 * d) p = sqCellAct (rot90 * (rot90 * d)) p := by
        rw [← mul_assoc, rot90_mul_rot90]
      _ = sqCellAct d (sqCellAct rot90 (sqCellAct rot90 p)) := by
        rw [sqCellAct_rot90_mul, sqCellAct_rot90_mul]
      _ = sqCellAct d (sqCellAct rot180 p) := by
        rw [← sqCellAct_rot90_mul rot90 p, rot90_mul_rot90]
  have h270 : ∀ (d : DihedralGroup 4) (p : Cell n n),
      sqCellAct (rot270 * d) p = sqCellAct d (sqCellAct rot270 p) := fun d p ↦ by
    calc
      sqCellAct (rot270 * d) p = sqCellAct (rot90 * (rot180 * d)) p := by
        rw [← mul_assoc, rot90_mul_rot180]
      _ = sqCellAct d (sqCellAct rot180 (sqCellAct rot90 p)) := by
        rw [sqCellAct_rot90_mul, h180]
      _ = sqCellAct d (sqCellAct rot270 p) := by
        rw [← sqCellAct_rot90_mul rot180 p, rot90_mul_rot180]
  rcases dihedral4_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [one_mul, sqCellAct_one]
  · exact sqCellAct_rot90_mul b c
  · exact h180 b c
  · exact h270 b c
  · exact sqCellAct_flipH_mul b c
  · calc
      sqCellAct (flipDiag * b) c = sqCellAct (rot90 * (flipH * b)) c := by
        rw [← mul_assoc, rot90_mul_flipH]
      _ = sqCellAct b (sqCellAct flipH (sqCellAct rot90 c)) := by
        rw [sqCellAct_rot90_mul, sqCellAct_flipH_mul]
      _ = sqCellAct b (sqCellAct flipDiag c) := by
        rw [← sqCellAct_rot90_mul flipH c, rot90_mul_flipH]
  · calc
      sqCellAct (flipV * b) c = sqCellAct (rot180 * (flipH * b)) c := by
        rw [← mul_assoc, rot180_mul_flipH]
      _ = sqCellAct b (sqCellAct flipH (sqCellAct rot180 c)) := by
        rw [h180, sqCellAct_flipH_mul]
      _ = sqCellAct b (sqCellAct flipV c) := by
        rw [← h180 flipH c, rot180_mul_flipH]
  · calc
      sqCellAct (flipAntidiag * b) c = sqCellAct (flipH * (rot90 * b)) c := by
        rw [← mul_assoc, flipH_mul_rot90]
      _ = sqCellAct b (sqCellAct rot90 (sqCellAct flipH c)) := by
        rw [sqCellAct_flipH_mul, sqCellAct_rot90_mul]
      _ = sqCellAct b (sqCellAct flipAntidiag c) := by
        rw [← sqCellAct_flipH_mul rot90 c, flipH_mul_rot90]

/-- Right `MulAction` of `DihedralGroup 4` on `Cell n n`. -/
scoped instance instMulActionDihedralSqCell {n : ℕ} :
    MulAction (DihedralGroup 4)ᵐᵒᵖ (Cell n n) where
  smul g c := sqCellAct g.unop c
  one_smul := sqCellAct_one
  mul_smul g₁ g₂ c := sqCellAct_mul g₂.unop g₁.unop c

theorem sqCellAct_op_smul {n : ℕ} (g : DihedralGroup 4) (c : Cell n n) :
    MulOpposite.op g • c = sqCellAct g c := rfl

/-- Right action of an element of `rectDihedral` ($D_4$) on a cell $(x, y)$ of the $n \times m$
rectangular grid. -/
def rectCellAct {n m : ℕ} (g : rectDihedral) (c : Cell n m) : Cell n m :=
  match g.1 with
  | .r i => match Fin.val i with | 2 => (-1 - c.1, -1 - c.2) | _ => (c.1, c.2)
  | .sr i => match Fin.val i with | 2 => (c.1, -1 - c.2) | _ => (-1 - c.1, c.2)

@[simp] theorem rectCellAct_one {n m : ℕ} (c : Cell n m) : rectCellAct 1 c = c := by
  rcases c with ⟨x, y⟩
  change (match (1 : DihedralGroup 4) with
    | .r i => match Fin.val i with | 2 => (-1 - x, -1 - y) | _ => (x, y)
    | .sr i => match Fin.val i with | 2 => (x, -1 - y) | _ => (-1 - x, y)) = (x, y)
  rw [DihedralGroup.one_def]
  rfl
@[simp] theorem rectCellAct_rot180 {n m : ℕ} (x : ZMod n) (y : ZMod m) :
    rectCellAct rectRot180 (x, y) = (-1 - x, -1 - y) := rfl
@[simp] theorem rectCellAct_flipH {n m : ℕ} (x : ZMod n) (y : ZMod m) :
    rectCellAct rectFlipH (x, y) = (-1 - x, y) := rfl
@[simp] theorem rectCellAct_flipV {n m : ℕ} (x : ZMod n) (y : ZMod m) :
    rectCellAct rectFlipV (x, y) = (x, -1 - y) := rfl

/-- Right-action associativity for `rectCellAct`: `(c · a) · b = c · (a * b)`. -/
theorem rectCellAct_mul {n m : ℕ} (a b : rectDihedral) (c : Cell n m) :
    rectCellAct (a * b) c = rectCellAct b (rectCellAct a c) := by
  rcases c with ⟨x, y⟩
  rcases rectDihedral_cases a with rfl | rfl | rfl | rfl <;>
    rcases rectDihedral_cases b with rfl | rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, rectRot180_mul_self, rectRot180_mul_flipH,
      rectRot180_mul_flipV, rectFlipH_mul_rot180, rectFlipH_mul_self, rectFlipH_mul_flipV,
      rectFlipV_mul_rot180, rectFlipV_mul_flipH, rectFlipV_mul_self, rectCellAct_one,
      rectCellAct_rot180, rectCellAct_flipH, rectCellAct_flipV] <;>
    exact Prod.ext (by ring) (by ring)

/-- Right `MulAction` of `rectDihedral` on `Cell n m`. -/
instance instMulActionRectDihedralCell {n m : ℕ} : MulAction rectDihedralᵐᵒᵖ (Cell n m) where
  smul g c := rectCellAct g.unop c
  one_smul := rectCellAct_one
  mul_smul g₁ g₂ c := rectCellAct_mul g₂.unop g₁.unop c

theorem rectCellAct_op_smul {n m : ℕ} (g : rectDihedral) (c : Cell n m) :
    MulOpposite.op g • c = rectCellAct g c := rfl

@[simp]
theorem rectCellAct_eq_sqCellAct {n : ℕ} (g : rectDihedral) (c : Cell n n) :
    rectCellAct g c = sqCellAct g.1 c := by
  rcases c with ⟨x, y⟩
  rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
  · simp
  · rfl
  · rfl
  · rfl

/-- Symmetry group wrapper for a rectangular-grid dihedral subgroup $R \le D_4$, avoiding action
typeclass overlap with square-grid subgroups $R \le D_8$ when $m = n$. -/
structure RectGridGroup (R : Subgroup (DihedralGroup 4)) (_hR : R ≤ rectDihedral) : Type where
  /-- Underlying element of $R$. -/
  val : R

namespace RectGridGroup

variable {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}

/-- Decidable equality on `RectGridGroup R hR`. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (RectGridGroup R hR) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨congrArg mk, congrArg val⟩

/-- Group structure on `RectGridGroup R hR` inherited from $R$. -/
instance instGroup : Group (RectGridGroup R hR) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := congrArg mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg mk (one_mul a.val)
  mul_one a := congrArg mk (mul_one a.val)
  inv_mul_cancel a := congrArg mk (inv_mul_cancel a.val)

/-- Finite-type instance on `RectGridGroup R hR` inherited from $R$. -/
instance instFintype [Fintype R] : Fintype (RectGridGroup R hR) :=
  Fintype.ofEquiv R ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical group isomorphism `RectGridGroup R hR ≃* R`. -/
def mulEquiv : RectGridGroup R hR ≃* R where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem card_eq [Fintype R] : Fintype.card (RectGridGroup R hR) = Fintype.card R :=
  Fintype.card_congr mulEquiv.toEquiv

end RectGridGroup

/-- Right action of `RectGridGroup R hR` on `Cell n m`. -/
instance instMulActionRectGridCell {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} : MulAction (RectGridGroup R hR)ᵐᵒᵖ (Cell n m) where
  smul g c := rectCellAct (Subgroup.inclusion hR g.unop.val) c
  one_smul c := by
    change rectCellAct (Subgroup.inclusion hR (1 : R)) c = c
    rw [map_one, rectCellAct_one]
  mul_smul g₁ g₂ c := by
    change rectCellAct (Subgroup.inclusion hR (g₂.unop.val * g₁.unop.val)) c = _
    rw [map_mul, rectCellAct_mul]
    rfl

/-- Right action of $R \le D_8$ on `Cell n n`. -/
scoped instance instMulActionSqGridCell {n : ℕ} {R : Subgroup (DihedralGroup 4)} :
    MulAction Rᵐᵒᵖ (Cell n n) where
  smul g c := sqCellAct g.unop.1 c
  one_smul c := by
    change sqCellAct (1 : R).1 c = c
    rw [Subgroup.coe_one, sqCellAct_one]
  mul_smul g₁ g₂ c := sqCellAct_mul g₂.unop.1 g₁.unop.1 c

/-! ### 1.3 Cylindrical and Toroidal Shifts -/

/-- Cylindrical rightward column-shift action $(x, y) \cdot a = (x + a, y)$ of $a \in
\mathbb{Z}/n\mathbb{Z}$ on `Cell n m`. -/
def cylShift {n m : ℕ} (a : ZMod n) (c : Cell n m) : Cell n m :=
  (c.1 + a, c.2)

@[simp]
theorem cylShift_apply {n m : ℕ} (a : ZMod n) (x : ZMod n) (y : ZMod m) :
    cylShift a (x, y) = (x + a, y) := rfl

/-- Toroidal column-and-row shift action $(x, y) \cdot (a, b) = (x + a, y + b)$ of
$(a, b) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ on `Cell n m`. -/
def torusShift {n m : ℕ} (ab : Cell n m) (c : Cell n m) : Cell n m :=
  (c.1 + ab.1, c.2 + ab.2)

@[simp]
theorem torusShift_apply {n m : ℕ} (a x : ZMod n) (b y : ZMod m) :
    torusShift (a, b) (x, y) = (x + a, y + b) := rfl

/-! ### Right Stabilizers and Conjugation -/

/-- Right stabilizer subgroup $G_x = \{g \in G \mid x \cdot g = x\} \le G$ of an element $x$ in a
right $G$-set. -/
def rightStabilizer (G : Type*) [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X] (x : X) : Subgroup G :=
  (MulAction.stabilizer Gᵐᵒᵖ x).unop

@[simp]
theorem mem_rightStabilizer_iff {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]
    (x : X) (g : G) :
    g ∈ rightStabilizer G x ↔ MulOpposite.op g • x = x := Iff.rfl

/-- Conjugation law for right stabilizers: if $x$ has right stabilizer $G_x$, then $x \cdot g$ has
right stabilizer $g^{-1} G_x g$. -/
theorem rightStabilizer_op_smul {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]
    (x : X) (g : G) :
    rightStabilizer G (MulOpposite.op g • x) =
      (rightStabilizer G x).map (MulAut.conj g⁻¹).toMonoidHom := by
  ext h
  simp only [mem_rightStabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  constructor
  · intro hh
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · have hstep : (MulOpposite.op g⁻¹ * (MulOpposite.op h * MulOpposite.op g)) • x =
          (MulOpposite.op g⁻¹ * MulOpposite.op g) • x := by
        simpa only [mul_smul] using congrArg (MulOpposite.op g⁻¹ • ·) hh
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        mul_inv_cancel, MulOpposite.op_one, one_smul] at hstep
      exact hstep
    · calc
        g⁻¹ * (g * h * g⁻¹) * g = (g⁻¹ * g) * h * (g⁻¹ * g) := by simp [mul_assoc]
        _ = h := by simp
  · rintro ⟨k, hk, rfl⟩
    rw [← mul_smul, ← MulOpposite.op_mul]
    have hmul : g * (g⁻¹ * k * g) = k * g := by
      calc
        g * (g⁻¹ * k * g) = (g * g⁻¹) * k * g := by simp [mul_assoc]
        _ = k * g := by simp
    rw [hmul, MulOpposite.op_mul, mul_smul, hk]

end Papers.arxiv_2311_13072

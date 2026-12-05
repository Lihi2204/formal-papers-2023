module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Blockwise Matrix Inversion Procedures

This module formalizes Section 4 of R. Thiru Senthil, *Blockwise inversion and algorithms for
inverting large partitioned matrices* (`arXiv:2305.11103`), covering the three recursive
block-inversion procedures (`invertor_by_a`, `invertor_inplace_by_a`, and `invertor_by_ad`) on
arbitrary binary block-partition trees over a commutative ring, together with their exact
operation-count recurrences and additional-memory series on dyadic `2^k × 2^k` matrices.

## Main declarations

* `BlockTree`, `BlockTree.toType`, `BlockTree.toFinEquiv`, `dyadicBlockTree`, `dyadicTree`: binary
  partition trees indexing recursively partitioned square matrices and uniform `2^k × 2^k` dyadic
  partitions.
* `invertorByA`, `HasInvertiblePivotA`, `HasInvertiblePivotA.isUnit_and_invertorByA_eq_inv`:
  recursive out-of-place block inversion via the `(1,1)` block and its Schur complement `S_A`,
  and proof of exact inversion under standard Lean axioms.
* `QuadState`, `invertorInplaceByA`, `invertorInplaceByA_eq_invertorByA`,
  `HasInvertiblePivotA.invertorInplaceByA_eq_inv`: explicit 6-step sequential in-place quadrant
  update model and proof that it computes `M⁻¹`.
* `invertorByAD`, `HasInvertiblePivotsAD`, `HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv`:
  recursive symmetric block inversion via `A`, `D`, `S_A`, and `S_D`, plus comparison showing
  `HasInvertiblePivotsAD` implies `HasInvertiblePivotA` (with a `2 × 2` separation witness).
* `invCountA`, `mulCountA`, `redCountA`, `memEntriesA`, `memSumA`, `invCountAD`, `mulCountAD4`,
  `mulCountAD6`, `redCountAD`, `memSumAD`: recursive operation-count and memory functions and their
  exact closed-form theorems on dyadic trees.

## Source correspondence

Corresponds to Section 4 of `invertorarticleJCAM.tex`:
* Section 4.1 (`invertor_by_a`): `invertorByA`, `HasInvertiblePivotA`,
  `HasInvertiblePivotA.isUnit_and_invertorByA_eq_inv`, `invCountA_dyadicBlockTree`,
  `mulCountA_dyadicBlockTree`, `redCountA_dyadicBlockTree`, `memEntriesA_dyadicTree`,
  `memSumA_eq`.
* Section 4.2 (`invertor_inplace_by_a`): `QuadState`, `invertorInplaceByA`,
  `invertorInplaceByA_eq_invertorByA`, `HasInvertiblePivotA.invertorInplaceByA_eq_inv`, and
  `invertorInplaceByALiteral_ne_inv`.
* Section 4.3 (`invertor_by_ad`): `invertorByAD`, `HasInvertiblePivotsAD`,
  `HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv`, `invCountAD_dyadicBlockTree`,
  `mulCountAD4_dyadicBlockTree`, `mulCountAD6_dyadicBlockTree`, `redCountAD_dyadicBlockTree`, and
  `memSumAD_eq`.
* Section 4.4 reports empirical C/OpenMP timing measurements (`m_x ≤ 10^4`) on laptop hardware
  and contains no formal mathematical theorems.

## Formalization Notes

Four mathematical discrepancies in Section 4 are documented and formally resolved here:
1. **Operation-count exponentiation vs. multiplication (Sections 4.1–4.3)**: the source writes
   total multiplications as `6^{2^k-1}` (for `invertor_by_a` and `invertor_inplace_by_a`) and
   `4^{2^k-1}` (for `invertor_by_ad`), and total reductions as `2^{2^k-1}` in Section 4.1 (and
   `2^k` in Section 4.2). The true binary-recursion totals are linear in `2^k - 1`, namely
   `6 * (2^k - 1)` multiplications and `2 * (2^k - 1)` reductions (`mulCountA_lt_paperExp`,
   `redCountA_lt_paperExp`, `two_pow_lt_redCountA`); for branching factor 4 in `invertor_by_ad`,
   the true totals are `(c / 3) * (4^k - 1)` (`mulCountAD4_lt_paperExp`,
   `mulCountAD6_lt_paperExp`).
2. **Additional-memory closed form in `invertor_by_a` (Section 4.1)**: the source writes the sum
   `7 * ∑_{j=0}^{k-1} 2^{k-1-j} * (2^j)^2` as `7 * 2^k * 2^{k-1}`, whereas the exact sum is
   `7 * 2^{k-1} * (2^k - 1)` (`memSumA_eq`, `memSumA_lt_paperBound`).
3. **Final multiplication sign in `invertor_inplace_by_a` (Section 4.2)**: the sixth listed step
   writes `(-A⁻¹ B) * (-S_A⁻¹)`, which yields `+A⁻¹ B S_A⁻¹` rather than `-A⁻¹ B S_A⁻¹` in the
   `(1,2)` block of `X⁻¹` (`invertorInplaceByALiteral_ne_inv`).
4. **Omitted Schur-complement multiplications in `invertor_by_ad` (Section 4.3)**: the four listed
   multiplications omit `C * (-A⁻¹ B)` and `B * (-D⁻¹ C)` needed to form `S_A` and `S_D`, so each
   recursive call performs 6 block multiplications rather than 4
   (`schurA_not_in_addSubgroup_witness`). Meanwhile, the source's geometric series evaluation
   `∑_{i=1}^{k-1} 2^i * (2^{k-i})^2 = 2^{k+1} * (2^{k-1} - 1)` is exact (`memSumAD_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

/-! ### 1. Binary Block-Partition Trees and Block Inversion Identities -/

/-- Binary block-partition tree specifying recursive `2 × 2` block structure on a square matrix,
where `leaf m` represents an unpartitioned `m × m` block and `split l r` splits a matrix along
`l.toType ⊕ r.toType`. -/
inductive BlockTree : Type
  | leaf (m : ℕ)
  | split (l r : BlockTree)
  deriving DecidableEq, Repr

namespace BlockTree

/-- Total row/column order represented by a block-partition tree. -/
def size : BlockTree → ℕ
  | leaf m => m
  | split l r => l.size + r.size

@[simp, grind =]
theorem size_leaf (m : ℕ) : (leaf m).size = m :=
  rfl

@[simp, grind =]
theorem size_split (l r : BlockTree) : (split l r).size = l.size + r.size :=
  rfl

/-- Canonical matrix index type associated with a block-partition tree. -/
@[reducible]
def toType : BlockTree → Type
  | leaf m => Fin m
  | split l r => l.toType ⊕ r.toType

instance instFintypeToType : ∀ t : BlockTree, Fintype t.toType
  | leaf _ => inferInstance
  | split l r =>
      have : Fintype l.toType := instFintypeToType l
      have : Fintype r.toType := instFintypeToType r
      inferInstance

instance instDecidableEqToType : ∀ t : BlockTree, DecidableEq t.toType
  | leaf _ => inferInstance
  | split l r =>
      have : DecidableEq l.toType := instDecidableEqToType l
      have : DecidableEq r.toType := instDecidableEqToType r
      inferInstance

@[simp]
theorem card_toType : ∀ t : BlockTree, Fintype.card t.toType = t.size
  | leaf m => Fintype.card_fin m
  | split l r => by
      simp [toType, size, card_toType l, card_toType r]

/-- Canonical equivalence between the nested sum index type `t.toType` and `Fin t.size`. -/
def toFinEquiv : ∀ t : BlockTree, t.toType ≃ Fin t.size
  | leaf _ => Equiv.refl _
  | split l r => ((toFinEquiv l).sumCongr (toFinEquiv r)).trans finSumFinEquiv

end BlockTree

/-- Uniform binary partition tree of depth `k` with `2 ^ k` square leaf blocks of order `m`. -/
def dyadicBlockTree (m : ℕ) : ℕ → BlockTree
  | 0 => .leaf m
  | k + 1 => .split (dyadicBlockTree m k) (dyadicBlockTree m k)

/-- Uniform binary partition tree of depth `k` partitioning a `2^k × 2^k` matrix into `1 × 1`
scalar leaves. -/
abbrev dyadicTree (k : ℕ) : BlockTree :=
  dyadicBlockTree 1 k

@[simp, grind =]
theorem dyadicBlockTree_zero (m : ℕ) : dyadicBlockTree m 0 = .leaf m :=
  rfl

@[simp, grind =]
theorem dyadicBlockTree_succ (m k : ℕ) :
    dyadicBlockTree m (k + 1) = .split (dyadicBlockTree m k) (dyadicBlockTree m k) :=
  rfl

@[simp, grind =]
theorem size_dyadicBlockTree (m k : ℕ) : (dyadicBlockTree m k).size = 2 ^ k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp [dyadicBlockTree, ih]
      ring

/-- Total row/column order of `dyadicTree k` equals `2^k`. -/
theorem size_dyadicTree (k : ℕ) : (dyadicTree k).size = 2 ^ k := by
  simp

section BlockIdentities

variable {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing α]

/-- Algebraic verification that the `invertor_by_a` 6-multiplication block expression is a right
inverse of `fromBlocks A B C D` whenever `A` and its Schur complement `D - C * A⁻¹ * B` are
units. -/
theorem fromBlocks_mul_schurFormA_eq_one
    (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α)
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) :
    let X1 := -(A⁻¹ * B)
    let X2 := C * A⁻¹
    let S_A := D - X2 * B
    let R12 := X1 * S_A⁻¹
    let R21 := -(S_A⁻¹ * X2)
    let R11 := A⁻¹ + X1 * R21
    Matrix.fromBlocks A B C D * Matrix.fromBlocks R11 R12 R21 S_A⁻¹ = 1 := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hSdet : IsUnit (D - C * A⁻¹ * B).det :=
    (Matrix.isUnit_iff_isUnit_det (D - C * A⁻¹ * B)).mp hS
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hSinv : (D - C * A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (D - C * A⁻¹ * B) hSdet
  dsimp only
  have hSA : D - C * A⁻¹ * B = D - (C * A⁻¹) * B := rfl
  rw [← hSA, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    rw [hAinv, ← Matrix.mul_assoc A A⁻¹, hAinv, Matrix.one_mul, add_neg_cancel_right]
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A⁻¹, hAinv, Matrix.one_mul, neg_add_cancel]
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [add_assoc, ← Matrix.mul_assoc C (A⁻¹ * B), ← Matrix.mul_assoc C A⁻¹ B,
      ← sub_eq_add_neg, ← Matrix.sub_mul, ← neg_sub D, Matrix.neg_mul,
      ← Matrix.mul_assoc (D - C * A⁻¹ * B), hSinv, Matrix.one_mul, add_neg_cancel]
  · simp only [Matrix.mul_neg, Matrix.neg_mul]
    rw [add_comm, ← sub_eq_add_neg, ← Matrix.mul_assoc C (A⁻¹ * B), ← Matrix.mul_assoc C A⁻¹ B,
      ← Matrix.sub_mul, hSinv]

/-- Algebraic verification that the `invertor_by_ad` symmetric block expression is a right inverse
of `fromBlocks A B C D` whenever `A`, `D`, `S_A`, and `S_D` are units. -/
theorem fromBlocks_mul_schurFormAD_eq_one
    (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α)
    (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (D - C * A⁻¹ * B)) (hSD : IsUnit (A - B * D⁻¹ * C)) :
    let X1 := -(A⁻¹ * B)
    let X2 := -(D⁻¹ * C)
    let S_A := D + C * X1
    let S_D := A + B * X2
    Matrix.fromBlocks A B C D *
      Matrix.fromBlocks S_D⁻¹ (X1 * S_A⁻¹) (X2 * S_D⁻¹) S_A⁻¹ = 1 := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hSAdet : IsUnit (D - C * A⁻¹ * B).det :=
    (Matrix.isUnit_iff_isUnit_det (D - C * A⁻¹ * B)).mp hSA
  have hSDdet : IsUnit (A - B * D⁻¹ * C).det :=
    (Matrix.isUnit_iff_isUnit_det (A - B * D⁻¹ * C)).mp hSD
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDdet
  have hSAeq : D + C * (-(A⁻¹ * B)) = D - C * A⁻¹ * B := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
  have hSDeq : A + B * (-(D⁻¹ * C)) = A - B * D⁻¹ * C := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
  have hSAinv : (D - C * A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (D - C * A⁻¹ * B) hSAdet
  have hSDinv : (A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (A - B * D⁻¹ * C) hSDdet
  dsimp only
  rw [hSAeq, hSDeq, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      A * (A - B * D⁻¹ * C)⁻¹ + B * (-(D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹)
        = (A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            rw [← sub_eq_add_neg]
      _ = 1 := hSDinv
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A⁻¹, hAinv, Matrix.one_mul, neg_add_cancel]
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D⁻¹, hDinv, Matrix.one_mul, add_neg_cancel]
  · calc
      C * (-(A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹) + D * (D - C * A⁻¹ * B)⁻¹
        = (D - C * A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
            rw [add_comm, ← sub_eq_add_neg]
      _ = 1 := hSAinv

end BlockIdentities

/-! ### 2. `invertor_by_a`: Recursive Out-of-Place Block Inversion -/

/-- Recursive out-of-place block inversion procedure (`invertor_by_a`), computing the inverse of a
block-partitioned matrix along `t` via six block multiplications and two recursive inversions per
split. -/
noncomputable def invertorByA {α : Type*} [CommRing α] :
    (t : BlockTree) → Matrix t.toType t.toType α → Matrix t.toType t.toType α
  | .leaf _, M => M⁻¹
  | .split l r, M =>
      let A := M.toBlocks₁₁
      let B := M.toBlocks₁₂
      let C := M.toBlocks₂₁
      let D := M.toBlocks₂₂
      let A_inv := invertorByA l A
      let X1 := -(A_inv * B)
      let X2 := C * A_inv
      let S_A := D - X2 * B
      let S_inv := invertorByA r S_A
      let R12 := X1 * S_inv
      let R21 := -(S_inv * X2)
      let R11 := A_inv + X1 * R21
      Matrix.fromBlocks R11 R12 R21 S_inv

/-- Definitional equation for `invertorByA` at a leaf block. -/
@[simp, grind =]
theorem invertorByA_leaf {α : Type*} [CommRing α] (m : ℕ) (M : Matrix (Fin m) (Fin m) α) :
    invertorByA (.leaf m) M = M⁻¹ :=
  rfl

/-- Definitional equation for `invertorByA` at a split node. -/
theorem invertorByA_split {α : Type*} [CommRing α] (l r : BlockTree)
    (M : Matrix (BlockTree.split l r).toType (BlockTree.split l r).toType α) :
    invertorByA (.split l r) M =
      let A := M.toBlocks₁₁
      let B := M.toBlocks₁₂
      let C := M.toBlocks₂₁
      let D := M.toBlocks₂₂
      let A_inv := invertorByA l A
      let X1 := -(A_inv * B)
      let X2 := C * A_inv
      let S_A := D - X2 * B
      let S_inv := invertorByA r S_A
      let R12 := X1 * S_inv
      let R21 := -(S_inv * X2)
      let R11 := A_inv + X1 * R21
      Matrix.fromBlocks R11 R12 R21 S_inv :=
  rfl

/-- Recursive pivot-invertibility condition for `invertorByA` and `invertorInplaceByA`: every leaf
diagonal block is a unit, and at each split node both `A` and `D - C * A⁻¹ * B` satisfy the
recursive condition. -/
def HasInvertiblePivotA {α : Type*} [CommRing α] :
    (t : BlockTree) → Matrix t.toType t.toType α → Prop
  | .leaf _, M => IsUnit M
  | .split l r, M =>
      HasInvertiblePivotA l M.toBlocks₁₁ ∧
        HasInvertiblePivotA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)

@[simp, grind =]
theorem hasInvertiblePivotA_leaf {α : Type*} [CommRing α] (m : ℕ)
    (M : Matrix (Fin m) (Fin m) α) :
    HasInvertiblePivotA (.leaf m) M ↔ IsUnit M :=
  Iff.rfl

@[simp, grind =]
theorem hasInvertiblePivotA_split {α : Type*} [CommRing α] (l r : BlockTree)
    (M : Matrix (BlockTree.split l r).toType (BlockTree.split l r).toType α) :
    HasInvertiblePivotA (.split l r) M ↔
      HasInvertiblePivotA l M.toBlocks₁₁ ∧
        HasInvertiblePivotA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) :=
  Iff.rfl

/-- Under `HasInvertiblePivotA t M`, `M` is a unit and `invertorByA t M` equals `M⁻¹`. -/
theorem HasInvertiblePivotA.isUnit_and_invertorByA_eq_inv {α : Type*} [CommRing α] :
    ∀ (t : BlockTree) (M : Matrix t.toType t.toType α),
      HasInvertiblePivotA t M → IsUnit M ∧ invertorByA t M = M⁻¹
  | .leaf _, _, h => ⟨h, rfl⟩
  | .split l r, M, h => by
      rcases (hasInvertiblePivotA_split l r M).mp h with ⟨hA, hS⟩
      obtain ⟨hA_unit, hA_inv⟩ := isUnit_and_invertorByA_eq_inv l M.toBlocks₁₁ hA
      obtain ⟨hS_unit, hS_inv⟩ :=
        isUnit_and_invertorByA_eq_inv r
          (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) hS
      have hmul :
          Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
            invertorByA (.split l r) M = 1 := by
        rw [invertorByA_split]
        dsimp only
        rw [hA_inv]
        change Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
            Matrix.fromBlocks
              (M.toBlocks₁₁⁻¹ + -(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) *
                -(invertorByA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) *
                  (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹)))
              (-(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) *
                invertorByA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂))
              (-(invertorByA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) *
                (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹)))
              (invertorByA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)) = 1
        rw [hS_inv]
        exact fromBlocks_mul_schurFormA_eq_one
          M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ hA_unit hS_unit
      have hMmul : M * invertorByA (.split l r) M = 1 := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
        exact hmul
      refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_right_inverse hMmul), ?_⟩
      exact (Matrix.inv_eq_right_inv hMmul).symm

/-- `HasInvertiblePivotA t M` implies `IsUnit M`. -/
theorem HasInvertiblePivotA.isUnit {α : Type*} [CommRing α] {t : BlockTree}
    {M : Matrix t.toType t.toType α} (h : HasInvertiblePivotA t M) : IsUnit M :=
  (HasInvertiblePivotA.isUnit_and_invertorByA_eq_inv t M h).1

/-- Exact inversion theorem for `invertorByA`. -/
theorem HasInvertiblePivotA.invertorByA_eq_inv {α : Type*} [CommRing α] {t : BlockTree}
    {M : Matrix t.toType t.toType α} (h : HasInvertiblePivotA t M) : invertorByA t M = M⁻¹ :=
  (HasInvertiblePivotA.isUnit_and_invertorByA_eq_inv t M h).2

/-- Wrapper executing `invertorByA` on a `Fin t.size × Fin t.size` matrix via `t.toFinEquiv`. -/
noncomputable def invertorByAFin {α : Type*} [CommRing α] (t : BlockTree)
    (M : Matrix (Fin t.size) (Fin t.size) α) : Matrix (Fin t.size) (Fin t.size) α :=
  (invertorByA t (M.reindex t.toFinEquiv.symm t.toFinEquiv.symm)).reindex t.toFinEquiv t.toFinEquiv

/-- Exact inversion theorem for `invertorByAFin` on `Fin t.size × Fin t.size` matrices. -/
theorem invertorByAFin_eq_inv {α : Type*} [CommRing α] (t : BlockTree)
    (M : Matrix (Fin t.size) (Fin t.size) α)
    (h : HasInvertiblePivotA t (M.reindex t.toFinEquiv.symm t.toFinEquiv.symm)) :
    invertorByAFin t M = M⁻¹ := by
  rw [invertorByAFin, h.invertorByA_eq_inv, Matrix.inv_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_submatrix]
  simp

/-! ### 3. `invertor_inplace_by_a`: 6-Step Sequential In-Place Procedure -/

/-- Four-quadrant mutable matrix state `(q11, q12, q21, q22)` updated in-place by
`invertorInplaceByA`. -/
@[ext]
structure QuadState (l r : BlockTree) (α : Type*) where
  /-- Top-left block. -/
  q11 : Matrix l.toType l.toType α
  /-- Top-right block. -/
  q12 : Matrix l.toType r.toType α
  /-- Bottom-left block. -/
  q21 : Matrix r.toType l.toType α
  /-- Bottom-right block. -/
  q22 : Matrix r.toType r.toType α

namespace QuadState

/-- Reassemble a four-quadrant state into a block matrix. -/
def toMatrix {l r : BlockTree} {α : Type*} (s : QuadState l r α) :
    Matrix (l.toType ⊕ r.toType) (l.toType ⊕ r.toType) α :=
  Matrix.fromBlocks s.q11 s.q12 s.q21 s.q22

/-- Initial quadrant state extracted from a partitioned matrix. -/
def ofMatrix {l r : BlockTree} {α : Type*}
    (M : Matrix (l.toType ⊕ r.toType) (l.toType ⊕ r.toType) α) : QuadState l r α :=
  ⟨M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₁, M.toBlocks₂₂⟩

@[simp, grind =]
theorem toMatrix_ofMatrix {l r : BlockTree} {α : Type*}
    (M : Matrix (l.toType ⊕ r.toType) (l.toType ⊕ r.toType) α) :
    (ofMatrix M).toMatrix = M :=
  Matrix.fromBlocks_toBlocks M

section Steps

variable {l r : BlockTree} {α : Type*} [CommRing α]

/-- In-place step 1: replace `q12` by `-(q11 * q12)` (`-A⁻¹ * B`). -/
def step1 (s : QuadState l r α) : QuadState l r α :=
  { s with q12 := -(s.q11 * s.q12) }

/-- In-place step 2: update `q22` by `q22 + q21 * q12` (`D + C * (-A⁻¹ B)`). -/
def step2 (s : QuadState l r α) : QuadState l r α :=
  { s with q22 := s.q22 + s.q21 * s.q12 }

/-- In-place step 3: replace `q21` by `-(q21 * q11)` (`-C * A⁻¹`). -/
def step3 (s : QuadState l r α) : QuadState l r α :=
  { s with q21 := -(s.q21 * s.q11) }

/-- In-place step 4: replace `q21` by `q22 * q21` (`S_A⁻¹ * (-C A⁻¹)`). -/
def step4 (s : QuadState l r α) : QuadState l r α :=
  { s with q21 := s.q22 * s.q21 }

/-- In-place step 5: update `q11` by `q11 + q12 * q21` (`A⁻¹ + (-A⁻¹ B) * (-S_A⁻¹ C A⁻¹)`). -/
def step5 (s : QuadState l r α) : QuadState l r α :=
  { s with q11 := s.q11 + s.q12 * s.q21 }

/-- In-place step 6 (corrected): replace `q12` by `q12 * q22` (`(-A⁻¹ B) * S_A⁻¹`). -/
def step6 (s : QuadState l r α) : QuadState l r α :=
  { s with q12 := s.q12 * s.q22 }

/-- Literal variant of in-place step 6 replacing `q12` by `q12 * (-q22)`. -/
def step6Literal (s : QuadState l r α) : QuadState l r α :=
  { s with q12 := s.q12 * (-s.q22) }

end Steps

end QuadState

/-- Recursive sequential in-place block inversion procedure (`invertor_inplace_by_a`), executing
the two recursive inversions and six quadrant updates in order. -/
noncomputable def invertorInplaceByA {α : Type*} [CommRing α] :
    (t : BlockTree) → Matrix t.toType t.toType α → Matrix t.toType t.toType α
  | .leaf _, M => M⁻¹
  | .split l r, M =>
      let s0 := QuadState.ofMatrix M
      let s1 := { s0 with q11 := invertorInplaceByA l s0.q11 }
      let s2 := QuadState.step1 s1
      let s3 := QuadState.step2 s2
      let s4 := QuadState.step3 s3
      let s5 := { s4 with q22 := invertorInplaceByA r s4.q22 }
      let s6 := QuadState.step4 s5
      let s7 := QuadState.step5 s6
      let s8 := QuadState.step6 s7
      s8.toMatrix

@[simp, grind =]
theorem invertorInplaceByA_leaf {α : Type*} [CommRing α] (m : ℕ)
    (M : Matrix (Fin m) (Fin m) α) :
    invertorInplaceByA (.leaf m) M = M⁻¹ :=
  rfl

theorem invertorInplaceByA_split {α : Type*} [CommRing α] (l r : BlockTree)
    (M : Matrix (BlockTree.split l r).toType (BlockTree.split l r).toType α) :
    invertorInplaceByA (.split l r) M =
      let s0 := QuadState.ofMatrix M
      let s1 := { s0 with q11 := invertorInplaceByA l s0.q11 }
      let s2 := QuadState.step1 s1
      let s3 := QuadState.step2 s2
      let s4 := QuadState.step3 s3
      let s5 := { s4 with q22 := invertorInplaceByA r s4.q22 }
      let s6 := QuadState.step4 s5
      let s7 := QuadState.step5 s6
      (QuadState.step6 s7).toMatrix :=
  rfl

/-- Unconditionally, the 6-step sequential in-place procedure `invertorInplaceByA` produces the
exact same matrix as `invertorByA`. -/
theorem invertorInplaceByA_eq_invertorByA {α : Type*} [CommRing α] :
    ∀ (t : BlockTree) (M : Matrix t.toType t.toType α),
      invertorInplaceByA t M = invertorByA t M
  | .leaf _, _ => rfl
  | .split l r, M => by
      have ih1 := invertorInplaceByA_eq_invertorByA l M.toBlocks₁₁
      rw [invertorInplaceByA_split, invertorByA_split]
      dsimp only [QuadState.ofMatrix, QuadState.step1, QuadState.step2, QuadState.step3,
        QuadState.step4, QuadState.step5, QuadState.step6, QuadState.toMatrix]
      rw [ih1]
      have hSA : M.toBlocks₂₂ + M.toBlocks₂₁ * -(invertorByA l M.toBlocks₁₁ * M.toBlocks₁₂) =
          M.toBlocks₂₂ - M.toBlocks₂₁ * invertorByA l M.toBlocks₁₁ * M.toBlocks₁₂ := by
        rw [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
      have ih2 := invertorInplaceByA_eq_invertorByA r
        (M.toBlocks₂₂ - M.toBlocks₂₁ * invertorByA l M.toBlocks₁₁ * M.toBlocks₁₂)
      rw [hSA, ih2]
      simp [Matrix.mul_neg, Matrix.neg_mul]

/-- Exact inversion theorem for `invertorInplaceByA` under `HasInvertiblePivotA`. -/
theorem HasInvertiblePivotA.invertorInplaceByA_eq_inv {α : Type*} [CommRing α]
    {t : BlockTree} {M : Matrix t.toType t.toType α} (h : HasInvertiblePivotA t M) :
    invertorInplaceByA t M = M⁻¹ := by
  rw [invertorInplaceByA_eq_invertorByA, h.invertorByA_eq_inv]

/-- Wrapper executing `invertorInplaceByA` on a `Fin t.size × Fin t.size` matrix. -/
noncomputable def invertorInplaceByAFin {α : Type*} [CommRing α] (t : BlockTree)
    (M : Matrix (Fin t.size) (Fin t.size) α) : Matrix (Fin t.size) (Fin t.size) α :=
  (invertorInplaceByA t (M.reindex t.toFinEquiv.symm t.toFinEquiv.symm)).reindex
    t.toFinEquiv t.toFinEquiv

theorem invertorInplaceByAFin_eq_inv {α : Type*} [CommRing α] (t : BlockTree)
    (M : Matrix (Fin t.size) (Fin t.size) α)
    (h : HasInvertiblePivotA t (M.reindex t.toFinEquiv.symm t.toFinEquiv.symm)) :
    invertorInplaceByAFin t M = M⁻¹ := by
  rw [invertorInplaceByAFin, h.invertorInplaceByA_eq_inv, Matrix.inv_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix]
  simp

/-- Literal implementation of the source's in-place procedure using `QuadState.step6Literal`
(`q12 * (-q22)`) at the final step. -/
noncomputable def invertorInplaceByALiteral {α : Type*} [CommRing α] :
    (t : BlockTree) → Matrix t.toType t.toType α → Matrix t.toType t.toType α
  | .leaf _, M => M⁻¹
  | .split l r, M =>
      let s0 := QuadState.ofMatrix M
      let s1 := { s0 with q11 := invertorInplaceByALiteral l s0.q11 }
      let s2 := QuadState.step1 s1
      let s3 := QuadState.step2 s2
      let s4 := QuadState.step3 s3
      let s5 := { s4 with q22 := invertorInplaceByALiteral r s4.q22 }
      let s6 := QuadState.step4 s5
      let s7 := QuadState.step5 s6
      (QuadState.step6Literal s7).toMatrix

/-- Erratum witness for the literal final step `(-A⁻¹ B) * (-S_A⁻¹)` in `invertor_inplace_by_a`:
on the unitriangular `2 × 2` matrix `fromBlocks 1 1 0 1` over `ℚ` (where `HasInvertiblePivotA`
holds), the literal procedure returns `fromBlocks 1 1 0 1` instead of `fromBlocks 1 (-1) 0 1`. -/
theorem invertorInplaceByALiteral_ne_inv :
    let one1 : Matrix (Fin 1) (Fin 1) ℚ := 1
    let zero1 : Matrix (Fin 1) (Fin 1) ℚ := 0
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks one1 one1 zero1 one1
    HasInvertiblePivotA (dyadicTree 1) M ∧ invertorInplaceByALiteral (dyadicTree 1) M ≠ M⁻¹ := by
  intro one1 zero1 M
  have hunit1 : IsUnit one1 := isUnit_one
  have hS : M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ = one1 := by
    simp [M, one1, zero1]
  have hPiv : HasInvertiblePivotA (.split (.leaf 1) (.leaf 1)) M := by
    rw [hasInvertiblePivotA_split]
    refine ⟨?_, ?_⟩
    · simpa [M] using hunit1
    · rw [hS]
      exact hunit1
  refine ⟨hPiv, ?_⟩
  have hMinv : M⁻¹ = Matrix.fromBlocks one1 (-one1) zero1 one1 := by
    refine Matrix.inv_eq_right_inv ?_
    simp [M, one1, zero1, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hLit : invertorInplaceByALiteral (.split (.leaf 1) (.leaf 1)) M =
      Matrix.fromBlocks one1 one1 zero1 one1 := by
    simp [invertorInplaceByALiteral, QuadState.ofMatrix, QuadState.step1, QuadState.step2,
      QuadState.step3, QuadState.step4, QuadState.step5, QuadState.step6Literal,
      QuadState.toMatrix, M, one1, zero1]
  intro hEq
  change invertorInplaceByALiteral (.split (.leaf 1) (.leaf 1)) M = M⁻¹ at hEq
  rw [hLit, hMinv] at hEq
  have h12 := congrArg Matrix.toBlocks₁₂ hEq
  simp only [Matrix.toBlocks_fromBlocks₁₂] at h12
  have h00 := congrFun (congrFun h12 0) 0
  simp only [one1, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  norm_num at h00

/-! ### 4. `invertor_by_ad`: Symmetric Recursive Procedure and Comparisons -/

/-- Recursive symmetric block inversion procedure (`invertor_by_ad`), inverting `A`, `D`, `S_A`,
and `S_D` at each split node. -/
noncomputable def invertorByAD {α : Type*} [CommRing α] :
    (t : BlockTree) → Matrix t.toType t.toType α → Matrix t.toType t.toType α
  | .leaf _, M => M⁻¹
  | .split l r, M =>
      let A := M.toBlocks₁₁
      let B := M.toBlocks₁₂
      let C := M.toBlocks₂₁
      let D := M.toBlocks₂₂
      let A_inv := invertorByAD l A
      let D_inv := invertorByAD r D
      let X1 := -(A_inv * B)
      let X2 := -(D_inv * C)
      let S_A := D + C * X1
      let S_D := A + B * X2
      let S_A_inv := invertorByAD r S_A
      let S_D_inv := invertorByAD l S_D
      let R12 := X1 * S_A_inv
      let R21 := X2 * S_D_inv
      Matrix.fromBlocks S_D_inv R12 R21 S_A_inv

@[simp, grind =]
theorem invertorByAD_leaf {α : Type*} [CommRing α] (m : ℕ) (M : Matrix (Fin m) (Fin m) α) :
    invertorByAD (.leaf m) M = M⁻¹ :=
  rfl

theorem invertorByAD_split {α : Type*} [CommRing α] (l r : BlockTree)
    (M : Matrix (BlockTree.split l r).toType (BlockTree.split l r).toType α) :
    invertorByAD (.split l r) M =
      let A := M.toBlocks₁₁
      let B := M.toBlocks₁₂
      let C := M.toBlocks₂₁
      let D := M.toBlocks₂₂
      let A_inv := invertorByAD l A
      let D_inv := invertorByAD r D
      let X1 := -(A_inv * B)
      let X2 := -(D_inv * C)
      let S_A := D + C * X1
      let S_D := A + B * X2
      let S_A_inv := invertorByAD r S_A
      let S_D_inv := invertorByAD l S_D
      Matrix.fromBlocks S_D_inv (X1 * S_A_inv) (X2 * S_D_inv) S_A_inv :=
  rfl

/-- Recursive pivot-invertibility condition for `invertorByAD`: every leaf block is a unit, and at
each split node `A`, `D`, `S_A = D - C * A⁻¹ * B`, and `S_D = A - B * D⁻¹ * C` all recursively
satisfy the condition. -/
def HasInvertiblePivotsAD {α : Type*} [CommRing α] :
    (t : BlockTree) → Matrix t.toType t.toType α → Prop
  | .leaf _, M => IsUnit M
  | .split l r, M =>
      let A := M.toBlocks₁₁
      let B := M.toBlocks₁₂
      let C := M.toBlocks₂₁
      let D := M.toBlocks₂₂
      HasInvertiblePivotsAD l A ∧
        HasInvertiblePivotsAD r D ∧
        HasInvertiblePivotsAD r (D - C * A⁻¹ * B) ∧
        HasInvertiblePivotsAD l (A - B * D⁻¹ * C)

@[simp, grind =]
theorem hasInvertiblePivotsAD_leaf {α : Type*} [CommRing α] (m : ℕ)
    (M : Matrix (Fin m) (Fin m) α) :
    HasInvertiblePivotsAD (.leaf m) M ↔ IsUnit M :=
  Iff.rfl

@[simp, grind =]
theorem hasInvertiblePivotsAD_split {α : Type*} [CommRing α] (l r : BlockTree)
    (M : Matrix (BlockTree.split l r).toType (BlockTree.split l r).toType α) :
    HasInvertiblePivotsAD (.split l r) M ↔
      HasInvertiblePivotsAD l M.toBlocks₁₁ ∧
        HasInvertiblePivotsAD r M.toBlocks₂₂ ∧
        HasInvertiblePivotsAD r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) ∧
        HasInvertiblePivotsAD l (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) :=
  Iff.rfl

/-- Any matrix satisfying `HasInvertiblePivotsAD` automatically satisfies `HasInvertiblePivotA`. -/
theorem HasInvertiblePivotsAD.to_hasInvertiblePivotA {α : Type*} [CommRing α] :
    ∀ (t : BlockTree) (M : Matrix t.toType t.toType α),
      HasInvertiblePivotsAD t M → HasInvertiblePivotA t M
  | .leaf _, _, h => h
  | .split l r, M, h => by
      rcases (hasInvertiblePivotsAD_split l r M).mp h with ⟨hA, _, hSA, _⟩
      exact ⟨to_hasInvertiblePivotA l M.toBlocks₁₁ hA,
        to_hasInvertiblePivotA r (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) hSA⟩

/-- Under `HasInvertiblePivotsAD t M`, `M` is a unit and `invertorByAD t M` equals `M⁻¹`. -/
theorem HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv {α : Type*} [CommRing α] :
    ∀ (t : BlockTree) (M : Matrix t.toType t.toType α),
      HasInvertiblePivotsAD t M → IsUnit M ∧ invertorByAD t M = M⁻¹
  | .leaf _, _, h => ⟨h, rfl⟩
  | .split l r, M, h => by
      rcases (hasInvertiblePivotsAD_split l r M).mp h with ⟨hA, hD, hSA, hSD⟩
      obtain ⟨hA_unit, hA_inv⟩ := isUnit_and_invertorByAD_eq_inv l M.toBlocks₁₁ hA
      obtain ⟨hD_unit, hD_inv⟩ := isUnit_and_invertorByAD_eq_inv r M.toBlocks₂₂ hD
      obtain ⟨hSA_unit, hSA_inv⟩ :=
        isUnit_and_invertorByAD_eq_inv r
          (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) hSA
      obtain ⟨hSD_unit, hSD_inv⟩ :=
        isUnit_and_invertorByAD_eq_inv l
          (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) hSD
      have hmul :
          Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
            invertorByAD (.split l r) M = 1 := by
        rw [invertorByAD_split]
        dsimp only
        rw [hA_inv, hD_inv]
        have hSAeq : M.toBlocks₂₂ + M.toBlocks₂₁ * -(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) =
            M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ := by
          rw [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
        have hSDeq : M.toBlocks₁₁ + M.toBlocks₁₂ * -(M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) =
            M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ := by
          rw [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
        rw [hSAeq, hSDeq, hSA_inv, hSD_inv]
        have hfrom := fromBlocks_mul_schurFormAD_eq_one
          M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
          hA_unit hD_unit hSA_unit hSD_unit
        dsimp only at hfrom
        rw [hSAeq, hSDeq] at hfrom
        exact hfrom
      have hMmul : M * invertorByAD (.split l r) M = 1 := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
        exact hmul
      refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_right_inverse hMmul), ?_⟩
      exact (Matrix.inv_eq_right_inv hMmul).symm

theorem HasInvertiblePivotsAD.isUnit {α : Type*} [CommRing α] {t : BlockTree}
    {M : Matrix t.toType t.toType α} (h : HasInvertiblePivotsAD t M) : IsUnit M :=
  (HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv t M h).1

theorem HasInvertiblePivotsAD.invertorByAD_eq_inv {α : Type*} [CommRing α] {t : BlockTree}
    {M : Matrix t.toType t.toType α} (h : HasInvertiblePivotsAD t M) : invertorByAD t M = M⁻¹ :=
  (HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv t M h).2

/-- When `HasInvertiblePivotsAD t M` holds, all three procedures (`invertorByAD`, `invertorByA`,
and `invertorInplaceByA`) agree with `M⁻¹`. -/
theorem HasInvertiblePivotsAD.all_procedures_agree {α : Type*} [CommRing α] {t : BlockTree}
    {M : Matrix t.toType t.toType α} (h : HasInvertiblePivotsAD t M) :
    invertorByAD t M = M⁻¹ ∧ invertorByA t M = M⁻¹ ∧ invertorInplaceByA t M = M⁻¹ :=
  ⟨h.invertorByAD_eq_inv, h.to_hasInvertiblePivotA.invertorByA_eq_inv,
    h.to_hasInvertiblePivotA.invertorInplaceByA_eq_inv⟩

/-- Wrapper executing `invertorByAD` on a `Fin t.size × Fin t.size` matrix. -/
noncomputable def invertorByADFin {α : Type*} [CommRing α] (t : BlockTree)
    (M : Matrix (Fin t.size) (Fin t.size) α) : Matrix (Fin t.size) (Fin t.size) α :=
  (invertorByAD t (M.reindex t.toFinEquiv.symm t.toFinEquiv.symm)).reindex t.toFinEquiv t.toFinEquiv

theorem invertorByADFin_eq_inv {α : Type*} [CommRing α] (t : BlockTree)
    (M : Matrix (Fin t.size) (Fin t.size) α)
    (h : HasInvertiblePivotsAD t (M.reindex t.toFinEquiv.symm t.toFinEquiv.symm)) :
    invertorByADFin t M = M⁻¹ := by
  rw [invertorByADFin, h.invertorByAD_eq_inv, Matrix.inv_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_submatrix]
  simp

/-- Separation witness between `HasInvertiblePivotA` and `HasInvertiblePivotsAD`: on the `2 × 2`
matrix `fromBlocks 1 1 1 0` over `ℚ`, `invertorByA` and `invertorInplaceByA` succeed, whereas
`HasInvertiblePivotsAD` fails because `D = 0` is singular. -/
theorem hasInvertiblePivotA_not_imp_AD :
    let one1 : Matrix (Fin 1) (Fin 1) ℚ := 1
    let zero1 : Matrix (Fin 1) (Fin 1) ℚ := 0
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks one1 one1 one1 zero1
    HasInvertiblePivotA (dyadicTree 1) M ∧ ¬HasInvertiblePivotsAD (dyadicTree 1) M := by
  intro one1 zero1 M
  have hunit1 : IsUnit one1 := isUnit_one
  have hPivA : HasInvertiblePivotA (.split (.leaf 1) (.leaf 1)) M := by
    rw [hasInvertiblePivotA_split]
    refine ⟨?_, ?_⟩
    · simpa [M] using hunit1
    · simp [M, one1, zero1]
  refine ⟨hPivA, ?_⟩
  intro hAD
  have hAD' : HasInvertiblePivotsAD (.split (.leaf 1) (.leaf 1)) M := hAD
  rcases (hasInvertiblePivotsAD_split (.leaf 1) (.leaf 1) M).mp hAD' with ⟨_, hD, _, _⟩
  have hZero : M.toBlocks₂₂ = (0 : Matrix (Fin 1) (Fin 1) ℚ) := by simp [M, zero1]
  rw [hZero, hasInvertiblePivotsAD_leaf] at hD
  exact not_isUnit_zero hD

/-- Witness that the Schur complement `S_A = D - C * A⁻¹ * B` cannot in general be formed purely
by additive reductions from `{A, B, C, D, A⁻¹, D⁻¹, -(A⁻¹ * B), -(D⁻¹ * C)}`, proving that
`invertor_by_ad` requires the multiplications `C * (-A⁻¹ * B)` and `B * (-D⁻¹ * C)` in addition
to the four listed products. -/
theorem schurA_not_in_addSubgroup_witness :
    let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => 1
    let B : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (1 / 2 : ℚ)
    let C : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (1 / 2 : ℚ)
    let D : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => 1
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := Matrix.fromBlocks A B C D
    HasInvertiblePivotsAD (dyadicTree 1) M ∧
      (D - C * A⁻¹ * B) ∉
        AddSubgroup.closure ({A, B, C, D, A⁻¹, D⁻¹, -(A⁻¹ * B), -(D⁻¹ * C)} :
          Set (Matrix (Fin 1) (Fin 1) ℚ)) := by
  intro A B C D M
  have hAeq : A = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  have hDeq : D = 1 := hAeq
  have hS_eval : (D - C * A⁻¹ * B) 0 0 = (3 / 4 : ℚ) := by
    rw [hAeq, inv_one]
    simp [B, C, D, Matrix.mul_apply]
    norm_num
  have hunitFin1 : ∀ (X : Matrix (Fin 1) (Fin 1) ℚ), X 0 0 ≠ 0 → IsUnit X := by
    intro X hX
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    exact Ne.isUnit hX
  have hAD : HasInvertiblePivotsAD (.split (.leaf 1) (.leaf 1)) M := by
    rw [hasInvertiblePivotsAD_split]
    have hSD_eval : (A - B * D⁻¹ * C) 0 0 = (3 / 4 : ℚ) := by
      rw [hDeq, inv_one]
      simp [A, B, C, Matrix.mul_apply]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [M] using hunitFin1 A (by simp [A])
    · simpa [M] using hunitFin1 D (by simp [D])
    · rw [hasInvertiblePivotsAD_leaf]
      apply hunitFin1
      simp only [M, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [hS_eval]
      norm_num
    · rw [hasInvertiblePivotsAD_leaf]
      apply hunitFin1
      simp only [M, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [hSD_eval]
      norm_num
  refine ⟨hAD, ?_⟩
  let P : Matrix (Fin 1) (Fin 1) ℚ → Prop := fun X => ∃ k : ℤ, 2 * X 0 0 = k
  have hP_sub : AddSubgroup.closure ({A, B, C, D, A⁻¹, D⁻¹, -(A⁻¹ * B), -(D⁻¹ * C)} :
      Set (Matrix (Fin 1) (Fin 1) ℚ)) ≤
      { carrier := {X | P X}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro X Y ⟨kx, hkx⟩ ⟨ky, hky⟩
          exact ⟨kx + ky, by simp [mul_add, hkx, hky]⟩
        neg_mem' := by
          rintro X ⟨kx, hkx⟩
          exact ⟨-kx, by simp [hkx]⟩ } := by
    rw [AddSubgroup.closure_le]
    intro X hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp [A]⟩
    · exact ⟨1, by simp [B]⟩
    · exact ⟨1, by simp [C]⟩
    · exact ⟨2, by simp [D]⟩
    · exact ⟨2, by simp [hAeq]⟩
    · exact ⟨2, by simp [hDeq]⟩
    · exact ⟨-1, by simp [hAeq, B]⟩
    · exact ⟨-1, by simp [hDeq, C]⟩
  intro hmem
  obtain ⟨k, hk⟩ := hP_sub hmem
  rw [hS_eval] at hk
  have hk2 : (3 : ℚ) = 2 * (k : ℚ) := by linarith
  have hkInt : (3 : ℤ) = 2 * k := by exact_mod_cast hk2
  omega

/-! ### 5. Non-Vacuity Witnesses on `4 × 4` Dyadic and `3 × 3` Non-Uniform Partitions -/

section NonVacuity

private theorem isUnit_fin1_of_ne_zero (X : Matrix (Fin 1) (Fin 1) ℚ) (h : X 0 0 ≠ 0) :
    IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
  exact Ne.isUnit h

/-- Non-vacuity witness for a dense `4 × 4` matrix (`dyadicTree 2`) over `ℚ` with all entries
strictly positive: `HasInvertiblePivotsAD` (and `HasInvertiblePivotA`) holds, and all three
procedures return `M⁻¹`. -/
theorem dense_4x4_dyadic_witness :
    let one1 : Matrix (Fin 1) (Fin 1) ℚ := 1
    let four1 : Matrix (Fin 1) (Fin 1) ℚ := (4 : ℚ) • one1
    let blockDiag : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks four1 one1 one1 four1
    let blockOff : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks one1 one1 one1 one1
    let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℚ :=
      Matrix.fromBlocks blockDiag blockOff blockOff blockDiag
    HasInvertiblePivotsAD (dyadicTree 2) M ∧
      IsUnit M ∧
      invertorByAD (dyadicTree 2) M = M⁻¹ ∧
      invertorByA (dyadicTree 2) M = M⁻¹ ∧
      invertorInplaceByA (dyadicTree 2) M = M⁻¹ := by
  intro one1 four1 blockDiag blockOff M
  have hDiag_inv : blockDiag⁻¹ =
      Matrix.fromBlocks ((4 / 15 : ℚ) • one1)
        ((-1 / 15 : ℚ) • one1) ((-1 / 15 : ℚ) • one1) ((4 / 15 : ℚ) • one1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [one1, four1] <;> norm_num
  have h4_inv : four1⁻¹ = (1 / 4 : ℚ) • one1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [one1, four1]
  have hPivDiag : HasInvertiblePivotsAD (.split (.leaf 1) (.leaf 1)) blockDiag := by
    rw [hasInvertiblePivotsAD_split]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply isUnit_fin1_of_ne_zero; simp [blockDiag, four1, one1]
    · apply isUnit_fin1_of_ne_zero; simp [blockDiag, four1, one1]
    · apply isUnit_fin1_of_ne_zero
      simp only [blockDiag, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [h4_inv]
      simp [four1, one1]
      norm_num
    · apply isUnit_fin1_of_ne_zero
      simp only [blockDiag, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [h4_inv]
      simp [four1, one1]
      norm_num
  have hSchur_eq : blockDiag - blockOff * blockDiag⁻¹ * blockOff =
      Matrix.fromBlocks ((18 / 5 : ℚ) • one1)
        ((3 / 5 : ℚ) • one1) ((3 / 5 : ℚ) • one1) ((18 / 5 : ℚ) • one1) := by
    rw [hDiag_inv]
    simp only [blockDiag, blockOff, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [one1, four1] <;> norm_num
  have hPivSchur : HasInvertiblePivotsAD (.split (.leaf 1) (.leaf 1))
      (blockDiag - blockOff * blockDiag⁻¹ * blockOff) := by
    rw [hSchur_eq, hasInvertiblePivotsAD_split]
    have h18_inv : ((18 / 5 : ℚ) • one1)⁻¹ = (5 / 18 : ℚ) • one1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [one1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply isUnit_fin1_of_ne_zero; simp [one1]
    · apply isUnit_fin1_of_ne_zero; simp [one1]
    · apply isUnit_fin1_of_ne_zero
      simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [h18_inv]
      simp [one1]
      norm_num
    · apply isUnit_fin1_of_ne_zero
      simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [h18_inv]
      simp [one1]
      norm_num
  have hPiv : HasInvertiblePivotsAD
      (.split (.split (.leaf 1) (.leaf 1)) (.split (.leaf 1) (.leaf 1))) M := by
    rw [hasInvertiblePivotsAD_split]
    simp only [M, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
    exact ⟨hPivDiag, hPivDiag, hPivSchur, hPivSchur⟩
  exact ⟨hPiv, hPiv.isUnit, hPiv.all_procedures_agree⟩

/-- Non-vacuity witness on a non-uniform `3 × 3` partition `.split (.leaf 1) (.leaf 2)` over `ℚ`
with dense nonzero blocks `A, B, C, D`. -/
theorem nonuniform_3x3_witness :
    let t := BlockTree.split (.leaf 1) (.leaf 2)
    let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => 2
    let B : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ => 1
    let C : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun _ _ => 1
    let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = j then 3 else 1
    let M : Matrix t.toType t.toType ℚ := Matrix.fromBlocks A B C D
    HasInvertiblePivotA t M ∧ invertorByA t M = M⁻¹ ∧ invertorInplaceByA t M = M⁻¹ := by
  intro t A B C D M
  have hAinv : A⁻¹ = Matrix.of fun _ _ => (1 / 2 : ℚ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hSdet : (D - C * A⁻¹ * B).det = 6 := by
    rw [hAinv, Matrix.det_fin_two]
    simp [B, C, D, Matrix.mul_apply]
    norm_num
  have hPiv : HasInvertiblePivotA t M := by
    rw [hasInvertiblePivotA_split]
    refine ⟨?_, ?_⟩
    · simpa [M] using isUnit_fin1_of_ne_zero A (by simp [A])
    · rw [hasInvertiblePivotA_leaf, Matrix.isUnit_iff_isUnit_det]
      simp only [M, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
      rw [hSdet]
      norm_num
  exact ⟨hPiv, hPiv.invertorByA_eq_inv, hPiv.invertorInplaceByA_eq_inv⟩

end NonVacuity

/-! ### 6. Exact Operation-Count and Memory Complexity Theorems (Section 4.1–4.3) -/

/-- Number of leaf-block inversions performed by `invertorByA` and `invertorInplaceByA`. -/
def invCountA : BlockTree → ℕ
  | .leaf _ => 1
  | .split l r => invCountA l + invCountA r

/-- Number of block-matrix multiplications performed by `invertorByA` and `invertorInplaceByA`. -/
def mulCountA : BlockTree → ℕ
  | .leaf _ => 0
  | .split l r => mulCountA l + mulCountA r + 6

/-- Number of matrix reduction additions/subtractions performed by `invertorByA` and
`invertorInplaceByA`. -/
def redCountA : BlockTree → ℕ
  | .leaf _ => 0
  | .split l r => redCountA l + redCountA r + 2

/-- Cumulative additional-memory entry count for `invertorByA`, allocating seven `l.size × r.size`
intermediate blocks at each split node (exact for uniform dyadic trees). -/
def memEntriesA : BlockTree → ℕ
  | .leaf _ => 0
  | .split l r => memEntriesA l + memEntriesA r + 7 * (l.size * r.size)

/-- Number of leaf-block inversions performed by `invertorByAD`. -/
def invCountAD : BlockTree → ℕ
  | .leaf _ => 1
  | .split l r => 2 * invCountAD l + 2 * invCountAD r

/-- Number of block-matrix multiplications performed by `invertorByAD` under the source's
4-multiplication count per split. -/
def mulCountAD4 : BlockTree → ℕ
  | .leaf _ => 0
  | .split l r => 2 * mulCountAD4 l + 2 * mulCountAD4 r + 4

/-- Actual number of block-matrix multiplications performed by `invertorByAD` including the two
multiplications `C * (-A⁻¹ * B)` and `B * (-D⁻¹ * C)` forming `S_A` and `S_D` (6 per split). -/
def mulCountAD6 : BlockTree → ℕ
  | .leaf _ => 0
  | .split l r => 2 * mulCountAD6 l + 2 * mulCountAD6 r + 6

/-- Number of matrix reduction operations performed by `invertorByAD` (2 per split). -/
def redCountAD : BlockTree → ℕ
  | .leaf _ => 0
  | .split l r => 2 * redCountAD l + 2 * redCountAD r + 2

/-- Closed-form leaf-inversion count for `invertorByA` and `invertorInplaceByA`: `2^k`. -/
theorem invCountA_dyadicBlockTree (m k : ℕ) : invCountA (dyadicBlockTree m k) = 2 ^ k := by
  induction k with
  | zero => simp [invCountA]
  | succ k ih =>
      simp [invCountA, ih]
      ring

/-- Closed-form block-multiplication count for `invertorByA` and `invertorInplaceByA`:
`6 * (2^k - 1)`. -/
theorem mulCountA_dyadicBlockTree (m k : ℕ) :
    mulCountA (dyadicBlockTree m k) = 6 * (2 ^ k - 1) := by
  induction k with
  | zero => simp [mulCountA]
  | succ k ih =>
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [dyadicBlockTree_succ, mulCountA, ih]
      zify [hk, hk1]
      ring

/-- Closed-form reduction count for `invertorByA` and `invertorInplaceByA`: `2 * (2^k - 1)`. -/
theorem redCountA_dyadicBlockTree (m k : ℕ) :
    redCountA (dyadicBlockTree m k) = 2 * (2 ^ k - 1) := by
  induction k with
  | zero => simp [redCountA]
  | succ k ih =>
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [dyadicBlockTree_succ, redCountA, ih]
      zify [hk, hk1]
      ring

/-- Closed-form cumulative additional-memory entry count for `invertorByA` on `dyadicTree k`:
`7 * 2^(k - 1) * (2^k - 1)`. -/
theorem memEntriesA_dyadicTree (k : ℕ) :
    memEntriesA (dyadicTree k) = 7 * 2 ^ (k - 1) * (2 ^ k - 1) := by
  induction k with
  | zero => simp [memEntriesA]
  | succ k ih =>
      cases k with
      | zero => simp [memEntriesA]
      | succ k =>
          have hk : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          have hk2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
          unfold dyadicTree at ih ⊢
          rw [dyadicBlockTree_succ, memEntriesA, ih, size_dyadicBlockTree, mul_one]
          simp only [Nat.add_one_sub_one] at *
          have hpow : (2 : ℤ) ^ (k + 1 + 1) = 2 * (2 : ℤ) ^ (k + 1) := by ring
          have hpow0 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
          zify [hk, hk2]
          rw [hpow, hpow0]
          ring

/-- Closed-form leaf-inversion count for `invertorByAD`: `4^k`. -/
theorem invCountAD_dyadicBlockTree (m k : ℕ) : invCountAD (dyadicBlockTree m k) = 4 ^ k := by
  induction k with
  | zero => simp [invCountAD]
  | succ k ih =>
      simp [invCountAD, ih]
      ring

/-- Closed-form 4-multiplication count relation for `invertorByAD`:
`3 * mulCountAD4 (dyadicBlockTree m k) = 4 * (4^k - 1)`. -/
theorem mulCountAD4_dyadicBlockTree (m k : ℕ) :
    3 * mulCountAD4 (dyadicBlockTree m k) = 4 * (4 ^ k - 1) := by
  induction k with
  | zero => simp [mulCountAD4]
  | succ k ih =>
      have hk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      have hk1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      rw [dyadicBlockTree_succ, mulCountAD4]
      have ih' : (3 : ℤ) * (mulCountAD4 (dyadicBlockTree m k) : ℤ) =
          4 * ((4 : ℤ) ^ k - 1) := by
        zify [hk] at ih
        exact ih
      have hpow : (4 : ℤ) ^ (k + 1) = 4 * (4 : ℤ) ^ k := by ring
      zify [hk1]
      linarith

theorem mulCountAD4_dyadicBlockTree_div (m k : ℕ) :
    mulCountAD4 (dyadicBlockTree m k) = 4 * (4 ^ k - 1) / 3 := by
  rw [← mulCountAD4_dyadicBlockTree m k]
  omega

/-- Closed-form 6-multiplication count for `invertorByAD`: `2 * (4^k - 1)`. -/
theorem mulCountAD6_dyadicBlockTree (m k : ℕ) :
    mulCountAD6 (dyadicBlockTree m k) = 2 * (4 ^ k - 1) := by
  induction k with
  | zero => simp [mulCountAD6]
  | succ k ih =>
      have hk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      have hk1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      rw [dyadicBlockTree_succ, mulCountAD6, ih]
      zify [hk, hk1]
      ring

/-- Closed-form reduction count relation for `invertorByAD`:
`3 * redCountAD (dyadicBlockTree m k) = 2 * (4^k - 1)`. -/
theorem redCountAD_dyadicBlockTree (m k : ℕ) :
    3 * redCountAD (dyadicBlockTree m k) = 2 * (4 ^ k - 1) := by
  induction k with
  | zero => simp [redCountAD]
  | succ k ih =>
      have hk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      have hk1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      rw [dyadicBlockTree_succ, redCountAD]
      have ih' : (3 : ℤ) * (redCountAD (dyadicBlockTree m k) : ℤ) =
          2 * ((4 : ℤ) ^ k - 1) := by
        zify [hk] at ih
        exact ih
      have hpow : (4 : ℤ) ^ (k + 1) = 4 * (4 : ℤ) ^ k := by ring
      zify [hk1]
      linarith

/-- Explicit additional-memory series for `invertor_by_a` down to `2 × 2` sub-blocks:
`7 * ∑_{j=0}^{k-1} 2^{k-1-j} * (2^j * 2^j)`. -/
def memSumA (k : ℕ) : ℕ :=
  7 * ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) * (2 ^ j * 2 ^ j)

/-- Exact evaluation of the `invertor_by_a` memory series: `7 * 2^(k - 1) * (2^k - 1)` for all
`k ≥ 1`. -/
theorem memSumA_eq {k : ℕ} (hk : 1 ≤ k) : memSumA k = 7 * 2 ^ (k - 1) * (2 ^ k - 1) := by
  unfold memSumA
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hsub : m + 1 + 1 - 1 - (m + 1) = 0 := by omega
      rw [hsub, pow_zero, one_mul]
      have hshift :
          ∑ j ∈ Finset.range (m + 1), 2 ^ (m + 1 + 1 - 1 - j) * (2 ^ j * 2 ^ j) =
            2 * ∑ j ∈ Finset.range (m + 1), 2 ^ (m + 1 - 1 - j) * (2 ^ j * 2 ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : m + 1 + 1 - 1 - j = (m + 1 - 1 - j) + 1 := by omega
        rw [hpow, pow_succ']
        ring
      rw [hshift]
      have hm1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hm2 : 1 ≤ 2 ^ (m + 1 + 1) := Nat.one_le_two_pow
      have hEq1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hEq2 : m + 1 - 1 = m := by omega
      rw [hEq1]
      rw [hEq2] at ih
      have ih' : (7 : ℤ) * (∑ j ∈ Finset.range (m + 1),
          (2 : ℤ) ^ (m + 1 - 1 - j) * ((2 : ℤ) ^ j * (2 : ℤ) ^ j)) =
          7 * 2 ^ m * (2 ^ (m + 1) - 1) := by
        zify [hm1] at ih
        exact ih
      have hpow1 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      have hpow2 : (2 : ℤ) ^ (m + 1 + 1) = 4 * (2 : ℤ) ^ m := by ring
      zify [hm2]
      have hsplit : (7 : ℤ) * (2 * ∑ j ∈ Finset.range (m + 1),
          (2 : ℤ) ^ (m + 1 - 1 - j) * ((2 : ℤ) ^ j * (2 : ℤ) ^ j) +
          (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m + 1)) =
          2 * ((7 : ℤ) * ∑ j ∈ Finset.range (m + 1),
            (2 : ℤ) ^ (m + 1 - 1 - j) * ((2 : ℤ) ^ j * (2 : ℤ) ^ j)) +
          7 * (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m + 1) := by ring
      rw [hsplit, ih', hpow1, hpow2]
      ring

/-- The finite series `memSumA k` agrees identically with `memEntriesA (dyadicTree k)` for all
`k ≥ 1`. -/
theorem memSumA_eq_memEntriesA {k : ℕ} (hk : 1 ≤ k) : memSumA k = memEntriesA (dyadicTree k) := by
  rw [memSumA_eq hk, memEntriesA_dyadicTree]

/-- Strict inequality refuting the source's closed form `7 * 2^k * 2^(k - 1)` for all `k ≥ 1`. -/
theorem memSumA_lt_paperBound {k : ℕ} (hk : 1 ≤ k) :
    memSumA k < 7 * 2 ^ k * 2 ^ (k - 1) := by
  rw [memSumA_eq hk]
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt Nat.one_le_two_pow Nat.one_pos
  calc
    7 * 2 ^ (k - 1) * (2 ^ k - 1) < 7 * 2 ^ (k - 1) * 2 ^ k := by
      exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 7 * 2 ^ k * 2 ^ (k - 1) := by ring

private theorem six_mul_lt_six_pow {m : ℕ} (hm : 3 ≤ m) : 6 * m < 6 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero => norm_num
  | succ r ih =>
      have hpow : 1 ≤ 6 ^ (r + 3) := Nat.one_le_pow _ _ (by omega)
      have hr : 6 * (r + 3) < 6 ^ (r + 3) := ih
      calc
        6 * (r + 1 + 3) = 6 * (r + 3) + 6 := by ring
        _ < 6 ^ (r + 3) + 6 := by omega
        _ ≤ 6 ^ (r + 3) + 5 * 6 ^ (r + 3) := by omega
        _ = 6 ^ (r + 1 + 3) := by ring

private theorem two_mul_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m < 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero => norm_num
  | succ r ih =>
      have hpow : 4 ≤ 2 ^ (r + 3) := by
        have h1 : 2 ^ 2 ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      calc
        2 * (r + 1 + 3) = 2 * (r + 3) + 2 := by ring
        _ < 2 ^ (r + 3) + 2 := by omega
        _ < 2 ^ (r + 3) + 2 ^ (r + 3) := by omega
        _ = 2 ^ (r + 1 + 3) := by ring

private theorem two_pow_sub_one_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ 2 ^ k - 1 := by
  have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- For all `k ≥ 2`, the true multiplication count `6 * (2^k - 1)` of `invertorByA` is strictly
smaller than the source's `6^(2^k - 1)`. -/
theorem mulCountA_lt_paperExp (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    mulCountA (dyadicBlockTree m k) < 6 ^ (2 ^ k - 1) := by
  rw [mulCountA_dyadicBlockTree]
  exact six_mul_lt_six_pow (two_pow_sub_one_ge_three hk)

/-- For all `k ≥ 2`, the true reduction count `2 * (2^k - 1)` of `invertorByA` is strictly
smaller than the source's `2^(2^k - 1)`. -/
theorem redCountA_lt_paperExp (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    redCountA (dyadicBlockTree m k) < 2 ^ (2 ^ k - 1) := by
  rw [redCountA_dyadicBlockTree]
  exact two_mul_lt_two_pow (two_pow_sub_one_ge_three hk)

/-- For all `k ≥ 2`, the true reduction count `2 * (2^k - 1)` is strictly greater than `2^k`. -/
theorem two_pow_lt_redCountA (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k < redCountA (dyadicBlockTree m k) := by
  rw [redCountA_dyadicBlockTree]
  have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

private theorem two_mul_four_pow_lt_four_exp {k : ℕ} (hk : 2 ≤ k) :
    2 * (4 ^ k - 1) < 4 ^ (2 ^ k - 1) := by
  have hk_lt : k + 1 ≤ 2 ^ k - 1 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction r with
    | zero => norm_num
    | succ r ih =>
        have hpow : 2 ^ 2 ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2r : 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) := by ring
        omega
  have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
  calc
    2 * (4 ^ k - 1) < 4 * 4 ^ k := by omega
    _ = 4 ^ (k + 1) := by ring
    _ ≤ 4 ^ (2 ^ k - 1) := Nat.pow_le_pow_right (by decide) hk_lt

private theorem mulCountAD4_le_mulCountAD6 (t : BlockTree) :
    mulCountAD4 t ≤ mulCountAD6 t := by
  induction t with
  | leaf _ => simp [mulCountAD4, mulCountAD6]
  | split l r ihl ihr =>
      rw [mulCountAD4, mulCountAD6]
      omega

/-- For all `k ≥ 2`, the true `invertorByAD` multiplication counts (both 4-mul and 6-mul models)
are strictly smaller than the source's `4^(2^k - 1)`. -/
theorem mulCountAD4_lt_paperExp (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    mulCountAD4 (dyadicBlockTree m k) < 4 ^ (2 ^ k - 1) := by
  exact (mulCountAD4_le_mulCountAD6 _).trans_lt
    (by rw [mulCountAD6_dyadicBlockTree]; exact two_mul_four_pow_lt_four_exp hk)

theorem mulCountAD6_lt_paperExp (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    mulCountAD6 (dyadicBlockTree m k) < 4 ^ (2 ^ k - 1) := by
  rw [mulCountAD6_dyadicBlockTree]
  exact two_mul_four_pow_lt_four_exp hk

/-- Geometric series for the `invertor_by_ad` additional-memory analysis:
`∑_{i=1}^{k-1} 2^i * (2^{k - i})^2`. -/
def memSumAD (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 k, 2 ^ i * (2 ^ (k - i)) ^ 2

/-- Exact geometric-series evaluation for `memSumAD`: for every `k ≥ 1`,
`∑_{i=1}^{k-1} 2^i * (2^{k-i})^2 = 2^(k + 1) * (2^(k - 1) - 1)`. -/
theorem memSumAD_eq {k : ℕ} (hk : 1 ≤ k) :
    memSumAD k = 2 ^ (k + 1) * (2 ^ (k - 1) - 1) := by
  unfold memSumAD
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : 1 ≤ m + 1 := by omega
      rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one h1]
      have hshift :
          ∑ x ∈ Finset.Ico 1 (m + 1), 2 ^ x * (2 ^ (m + 1 + 1 - x)) ^ 2 =
            4 * ∑ x ∈ Finset.Ico 1 (m + 1), 2 ^ x * (2 ^ (m + 1 - x)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hx).2
        have hpow : m + 1 + 1 - x = (m + 1 - x) + 1 := by omega
        rw [hpow, pow_succ']
        ring
      rw [hshift]
      have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [hsub]
      have hEq1 : m + 1 + 1 + 1 = m + 3 := by omega
      have hEq2 : m + 1 + 1 - 1 = m + 1 := by omega
      have hEq3 : m + 1 + 1 = m + 2 := by omega
      have hEq4 : m + 1 - 1 = m := by omega
      rw [hEq1, hEq2]
      rw [hEq3, hEq4] at ih
      have hm0 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hm1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have ih' : (∑ x ∈ Finset.Ico 1 (m + 1),
          (2 : ℤ) ^ x * ((2 : ℤ) ^ (m + 1 - x)) ^ 2) =
          (2 : ℤ) ^ (m + 2) * ((2 : ℤ) ^ m - 1) := by
        zify [hm0] at ih
        exact ih
      zify [hm1]
      rw [ih']
      ring

end Papers.arxiv_2305_11103

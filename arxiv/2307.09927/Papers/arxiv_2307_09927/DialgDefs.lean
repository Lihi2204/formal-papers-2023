module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. S. Rakhimov, "Complete classification of
   two-dimensional associative and diassociative algebras over any basic field",
   arXiv:2307.09927v1, https://arxiv.org/abs/2307.09927v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09927.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Foundations for Two-Dimensional Associative Dialgebras

This module establishes the structure-constant framework for two-dimensional associative dialgebras
(diassociative algebras) over an arbitrary field `F` under standard Lean axioms, building on
`TwoDimAlgebra.StructMatrix`, `M.Alg`, `M.changeBasis`, `Dialg2`, `IsAssocMSC`, and `IsDiasMSC`
from `PaperLib.Algebra.TwoDimAlgebra.Basic` and `Papers.arxiv_2307_09927.Defs`.

## Main declarations

- `dialg2_exists_mul_ne_zero_iff`: non-triviality of `Dialg2 A B` iff
  `A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F`.
- `dialgEquivOfChangeBasis`, `dialgEquivOfChangeBasis_basis`,
  `dialg2_equiv_iff_exists_changeBasis`: `GL (Fin 2) F` simultaneous basis-change action on
  `(A, B)` corresponds faithfully to `DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')`.
- `exists_dialg2_equiv`: every two-dimensional `F`-dialgebra is isomorphic to `Dialg2 A B` for some
  `A B : StructMatrix F`.
- `isDiasMSC_changeBasis_iff`, `isDiasMSC_to_isAssocMSC_left`, `isDiasMSC_to_isAssocMSC_right`,
  `isDiasMSC_self_iff`: invariance and associativity properties of `IsDiasMSC`.
- `IsDiasAx1`, `IsDiasAx2`, `IsDiasAx3`, `IsDiasAx4`, `IsDiasAx5`, `isDiasMSC_iff_poly`,
  `isDiasMSC_iff_of_assoc`: explicit polynomial systems for the five diassociativity axioms.
- `disproof_daa3_printed_ax5`: explicit counterexample over `ℚ` witnessing that the literal
  printed fifth equation `B(B ⊗ I) - B(B ⊗ I) = 0` at `(\ref{DAA3})` (`main.tex:254`) and AXIOM 5
  header (`main.tex:1394`) fails to characterize diassociativity.
- `isDiasMSC_zero_left_iff`, `isDiasMSC_zero_left_normalForm`, `isDiasMSC_zero_left_canonical`,
  `not_dialgEquiv_zero_left`: characteristic-independent classification of the
  `A = StructMatrix.zero F, B ≠ StructMatrix.zero F` case.

## Source correspondence

- `main.tex` (`arXiv:2307.09927v1`), Section 1.2 (lines 185–258)
  and Section 4 (lines 1331–1417).

## Formalization notes

- In `(\ref{DAA3})` (`main.tex:254`) and the AXIOM 5 header (`main.tex:1394`), the fifth matrix
  equation is printed as `B(B \otimes I) - B(B \otimes I) = 0`; the intended fifth identity from
  `(\ref{DAA2})` (`main.tex:243`) and the twelve explicit equations (`main.tex:1397–1406`) is
  `B(B \otimes I) - B(I \otimes B) = 0` (disproved in `disproof_daa3_printed_ax5`).
- In Section 4 (`main.tex:1415`), taking `A` from the non-trivial associative classifications omits
  the case `A = 0, B ≠ 0`, which is classified completely here over every field `F`.
-/

public section

namespace Papers.arxiv_2307_09927

open Matrix TwoDimAlgebra TwoDimAlgebra.StructMatrix

variable {F : Type*} [Field F]

private def toAlgLeft {A B : StructMatrix F} : Dialg2 A B ≃ A.Alg where
  toFun u := ⟨u.fst, u.snd⟩
  invFun u := ⟨u.fst, u.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def toAlgRight {A B : StructMatrix F} : Dialg2 A B ≃ B.Alg where
  toFun u := ⟨u.fst, u.snd⟩
  invFun u := ⟨u.fst, u.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toAlgLeft_dashv {A B : StructMatrix F} (x y : Dialg2 A B) :
    toAlgLeft (DialgebraRing.dashv x y) = toAlgLeft x * toAlgLeft y := by
  ext <;> simp [toAlgLeft]

private theorem toAlgRight_vdash {A B : StructMatrix F} (x y : Dialg2 A B) :
    toAlgRight (DialgebraRing.vdash x y) = toAlgRight x * toAlgRight y := by
  ext <;> simp [toAlgRight]

private theorem toAlgLeft_zero {A B : StructMatrix F} : toAlgLeft (0 : Dialg2 A B) = 0 := rfl
private theorem toAlgRight_zero {A B : StructMatrix F} : toAlgRight (0 : Dialg2 A B) = 0 := rfl

/-- `Dialg2 A B` has at least one non-zero product if and only if
`A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F`. -/
theorem dialg2_exists_mul_ne_zero_iff (A B : StructMatrix F) :
    (∃ x y : Dialg2 A B, DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0) ↔
      A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F := by
  have h1 : (∃ x y : Dialg2 A B, DialgebraRing.dashv x y ≠ 0) ↔ A ≠ StructMatrix.zero F := by
    rw [← structMatrix_isNonZeroMul_iff_ne_zero A, NonAssocAlgebra.isNonZeroMul_iff]
    refine ⟨fun ⟨x, y, h⟩ ↦ ⟨toAlgLeft x, toAlgLeft y, ?_⟩,
      fun ⟨x, y, h⟩ ↦ ⟨toAlgLeft.symm x, toAlgLeft.symm y, ?_⟩⟩
    · rw [← toAlgLeft_dashv]
      exact fun h0 ↦ h (toAlgLeft.injective (h0.trans toAlgLeft_zero.symm))
    · intro h0; apply h
      simpa [toAlgLeft_dashv, toAlgLeft_zero] using congrArg toAlgLeft h0
  have h2 : (∃ x y : Dialg2 A B, DialgebraRing.vdash x y ≠ 0) ↔ B ≠ StructMatrix.zero F := by
    rw [← structMatrix_isNonZeroMul_iff_ne_zero B, NonAssocAlgebra.isNonZeroMul_iff]
    refine ⟨fun ⟨x, y, h⟩ ↦ ⟨toAlgRight x, toAlgRight y, ?_⟩,
      fun ⟨x, y, h⟩ ↦ ⟨toAlgRight.symm x, toAlgRight.symm y, ?_⟩⟩
    · rw [← toAlgRight_vdash]
      exact fun h0 ↦ h (toAlgRight.injective (h0.trans toAlgRight_zero.symm))
    · intro h0; apply h
      simpa [toAlgRight_vdash, toAlgRight_zero] using congrArg toAlgRight h0
  rw [← h1, ← h2]
  exact ⟨fun ⟨x, y, h⟩ ↦ h.elim (fun ha ↦ Or.inl ⟨x, y, ha⟩) (fun hb ↦ Or.inr ⟨x, y, hb⟩),
    fun h ↦ h.elim (fun ⟨x, y, ha⟩ ↦ ⟨x, y, Or.inl ha⟩) (fun ⟨x, y, hb⟩ ↦ ⟨x, y, Or.inr hb⟩)⟩

section BasisChange

/-- When `A.changeBasis g = A'` and `B.changeBasis g = B'`, `g` induces a dialgebra isomorphism
`Dialg2 A' B' ≃ Dialg2 A B`. -/
def dialgEquivOfChangeBasis {g : GL (Fin 2) F} {A B A' B' : StructMatrix F}
    (hA : A.changeBasis g = A') (hB : B.changeBasis g = B') :
    DialgebraEquiv F (Dialg2 A' B') (Dialg2 A B) where
  toFun v := ⟨g 0 0 * v.fst + g 0 1 * v.snd, g 1 0 * v.fst + g 1 1 * v.snd⟩
  invFun u := ⟨g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd, g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd⟩
  left_inv v := by
    obtain ⟨k00, k01, k10, k11⟩ := TwoDimAlgebra.gl2_inv_mul_entries g
    ext <;> dsimp
    · linear_combination v.fst * k00 + v.snd * k01
    · linear_combination v.fst * k10 + v.snd * k11
  right_inv u := by
    obtain ⟨h00, h01, h10, h11⟩ := TwoDimAlgebra.gl2_mul_inv_entries g
    ext <;> dsimp
    · linear_combination u.fst * h00 + u.snd * h01
    · linear_combination u.fst * h10 + u.snd * h11
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  map_dashv' v₁ v₂ := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := (changeBasis_eq_iff g A A').mp hA
    ext <;> simp only [Dialg2.dashv_fst, Dialg2.dashv_snd]
    · linear_combination
        (v₁.fst * v₂.fst) * e1 + (v₁.fst * v₂.snd) * e2 +
        (v₁.snd * v₂.fst) * e3 + (v₁.snd * v₂.snd) * e4
    · linear_combination
        (v₁.fst * v₂.fst) * e5 + (v₁.fst * v₂.snd) * e6 +
        (v₁.snd * v₂.fst) * e7 + (v₁.snd * v₂.snd) * e8
  map_vdash' v₁ v₂ := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := (changeBasis_eq_iff g B B').mp hB
    ext <;> simp only [Dialg2.vdash_fst, Dialg2.vdash_snd]
    · linear_combination
        (v₁.fst * v₂.fst) * e1 + (v₁.fst * v₂.snd) * e2 +
        (v₁.snd * v₂.fst) * e3 + (v₁.snd * v₂.snd) * e4
    · linear_combination
        (v₁.fst * v₂.fst) * e5 + (v₁.fst * v₂.snd) * e6 +
        (v₁.snd * v₂.fst) * e7 + (v₁.snd * v₂.snd) * e8

/-- Explicit action of `dialgEquivOfChangeBasis hA hB` on basis vectors. -/
theorem dialgEquivOfChangeBasis_basis {g : GL (Fin 2) F} {A B A' B' : StructMatrix F}
    (hA : A.changeBasis g = A') (hB : B.changeBasis g = B') (j : Fin 2) :
    dialgEquivOfChangeBasis hA hB (Dialg2.basis A' B' j) = ⟨g 0 j, g 1 j⟩ := by
  fin_cases j
  · change dialgEquivOfChangeBasis hA hB (Dialg2.basis A' B' 0) = ⟨g 0 0, g 1 0⟩
    rw [Dialg2.basis_zero]; ext <;> change _ * 1 + _ * 0 = _ <;> simp
  · change dialgEquivOfChangeBasis hA hB (Dialg2.basis A' B' 1) = ⟨g 0 1, g 1 1⟩
    rw [Dialg2.basis_one]; ext <;> change _ * 0 + _ * 1 = _ <;> simp

private def dialg2EquivMatrix {A B A' B' : StructMatrix F}
    (e : DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (e (Dialg2.e₁ A B)).fst | 0, 1 => (e (Dialg2.e₂ A B)).fst
    | 1, 0 => (e (Dialg2.e₁ A B)).snd | 1, 1 => (e (Dialg2.e₂ A B)).snd

private theorem dialg2EquivMatrix_apply {A B A' B' : StructMatrix F}
    (e : DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')) (v : Dialg2 A B) :
    (e v).fst = dialg2EquivMatrix e 0 0 * v.fst + dialg2EquivMatrix e 0 1 * v.snd ∧
    (e v).snd = dialg2EquivMatrix e 1 0 * v.fst + dialg2EquivMatrix e 1 1 * v.snd := by
  have hlin : e v = v.fst • e (Dialg2.e₁ A B) + v.snd • e (Dialg2.e₂ A B) := by
    conv_lhs => rw [show v = v.fst • Dialg2.e₁ A B + v.snd • Dialg2.e₂ A B by ext <;> simp]
    simp [map_add, map_smul]
  constructor
  · have hf := congrArg Dialg2.fst hlin
    simpa [dialg2EquivMatrix, mul_comm] using hf
  · have hs := congrArg Dialg2.snd hlin
    simpa [dialg2EquivMatrix, mul_comm] using hs

private theorem dialg2EquivMatrix_refl (A B : StructMatrix F) :
    dialg2EquivMatrix (DialgebraEquiv.refl (R := F) (A := Dialg2 A B)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dialg2EquivMatrix]

private theorem dialg2EquivMatrix_trans {A B A' B' A'' B'' : StructMatrix F}
    (e₁ : DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B'))
    (e₂ : DialgebraEquiv F (Dialg2 A' B') (Dialg2 A'' B'')) :
    dialg2EquivMatrix (e₁.trans e₂) = dialg2EquivMatrix e₂ * dialg2EquivMatrix e₁ := by
  have h1 := dialg2EquivMatrix_apply e₂ (e₁ (Dialg2.e₁ A B))
  have h2 := dialg2EquivMatrix_apply e₂ (e₁ (Dialg2.e₂ A B))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dialg2EquivMatrix, DialgebraEquiv.trans_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply]
  · exact h1.1
  · exact h2.1
  · exact h1.2
  · exact h2.2

private def dialg2EquivToGL {A B A' B' : StructMatrix F}
    (e : DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')) : GL (Fin 2) F where
  val := dialg2EquivMatrix e
  inv := dialg2EquivMatrix e.symm
  val_inv := by
    rw [← dialg2EquivMatrix_trans,
      show e.symm.trans e = DialgebraEquiv.refl by ext x <;> simp,
      dialg2EquivMatrix_refl]
  inv_val := by
    rw [← dialg2EquivMatrix_trans,
      show e.trans e.symm = DialgebraEquiv.refl by ext x <;> simp,
      dialg2EquivMatrix_refl]

private theorem dialg2EquivToGL_changeBasis_op {A B A' B' M M' : StructMatrix F}
    (e : DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B'))
    (op : Dialg2 A B → Dialg2 A B → Dialg2 A B)
    (op' : Dialg2 A' B' → Dialg2 A' B' → Dialg2 A' B')
    (hmap : ∀ x y, e.symm (op' x y) = op (e.symm x) (e.symm y))
    (hop'_fst : ∀ x y, (op' x y).fst =
      M'.α₁ * (x.fst * y.fst) + M'.α₂ * (x.fst * y.snd) +
      M'.α₃ * (x.snd * y.fst) + M'.α₄ * (x.snd * y.snd))
    (hop'_snd : ∀ x y, (op' x y).snd =
      M'.β₁ * (x.fst * y.fst) + M'.β₂ * (x.fst * y.snd) +
      M'.β₃ * (x.snd * y.fst) + M'.β₄ * (x.snd * y.snd))
    (hop_fst : ∀ x y, (op x y).fst =
      M.α₁ * (x.fst * y.fst) + M.α₂ * (x.fst * y.snd) +
      M.α₃ * (x.snd * y.fst) + M.α₄ * (x.snd * y.snd))
    (hop_snd : ∀ x y, (op x y).snd =
      M.β₁ * (x.fst * y.fst) + M.β₂ * (x.fst * y.snd) +
      M.β₃ * (x.snd * y.fst) + M.β₄ * (x.snd * y.snd)) :
    M.changeBasis (dialg2EquivToGL e.symm) = M' := by
  rw [changeBasis_eq_iff]
  have hf (x y : Dialg2 A' B') := congrArg Dialg2.fst (hmap x y)
  have hs (x y : Dialg2 A' B') := congrArg Dialg2.snd (hmap x y)
  have ha (x : Dialg2 A' B') := dialg2EquivMatrix_apply e.symm x
  have h00 := hf (Dialg2.e₁ A' B') (Dialg2.e₁ A' B')
  have h01 := hf (Dialg2.e₁ A' B') (Dialg2.e₂ A' B')
  have h10 := hf (Dialg2.e₂ A' B') (Dialg2.e₁ A' B')
  have h11 := hf (Dialg2.e₂ A' B') (Dialg2.e₂ A' B')
  have k00 := hs (Dialg2.e₁ A' B') (Dialg2.e₁ A' B')
  have k01 := hs (Dialg2.e₁ A' B') (Dialg2.e₂ A' B')
  have k10 := hs (Dialg2.e₂ A' B') (Dialg2.e₁ A' B')
  have k11 := hs (Dialg2.e₂ A' B') (Dialg2.e₂ A' B')
  rw [(ha _).1, hop'_fst, hop'_snd, hop_fst] at h00 h01 h10 h11
  rw [(ha _).2, hop'_fst, hop'_snd, hop_snd] at k00 k01 k10 k11
  simp only [Dialg2.e₁_fst, Dialg2.e₁_snd, Dialg2.e₂_fst, Dialg2.e₂_snd] at h00 h01 h10 h11
  simp only [Dialg2.e₁_fst, Dialg2.e₁_snd, Dialg2.e₂_fst, Dialg2.e₂_snd] at k00 k01 k10 k11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using h00
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using h01
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using h10
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using h11
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using k00
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using k01
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using k10
  · simpa [dialg2EquivToGL, dialg2EquivMatrix, mul_assoc] using k11

/-- Two coordinate dialgebras `Dialg2 A B` and `Dialg2 A' B'` are isomorphic over `F` if and only
if `A.changeBasis g = A'` and `B.changeBasis g = B'` for some `g : GL (Fin 2) F`. -/
theorem dialg2_equiv_iff_exists_changeBasis (A B A' B' : StructMatrix F) :
    Nonempty (DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')) ↔
      ∃ g : GL (Fin 2) F, A.changeBasis g = A' ∧ B.changeBasis g = B' := by
  constructor
  · rintro ⟨e⟩
    exact ⟨dialg2EquivToGL e.symm,
      dialg2EquivToGL_changeBasis_op e DialgebraRing.dashv DialgebraRing.dashv e.symm.map_dashv
        (Dialg2.dashv_fst A' B') (Dialg2.dashv_snd A' B')
        (Dialg2.dashv_fst A B) (Dialg2.dashv_snd A B),
      dialg2EquivToGL_changeBasis_op e DialgebraRing.vdash DialgebraRing.vdash e.symm.map_vdash
        (Dialg2.vdash_fst A' B') (Dialg2.vdash_snd A' B')
        (Dialg2.vdash_fst A B) (Dialg2.vdash_snd A B)⟩
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨(dialgEquivOfChangeBasis rfl rfl).symm⟩

private theorem bilin_eq_of_basis {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (b : Module.Basis (Fin 2) F V)
    (f g : V →ₗ[F] V →ₗ[F] W) (h : ∀ j k : Fin 2, f (b j) (b k) = g (b j) (b k))
    (x y : V) : f x y = g x y := by
  have hx : ∀ a : V, ∀ k : Fin 2, f a (b k) = g a (b k) := fun a k ↦
    DFunLike.congr_fun
      (b.ext fun j ↦ h j k : (LinearMap.flip f (b k)) = LinearMap.flip g (b k)) a
  exact DFunLike.congr_fun (b.ext fun k ↦ hx x k : f x = g x) y

/-- Every two-dimensional `F`-dialgebra is isomorphic to `Dialg2 A B` for some
`A B : StructMatrix F`. -/
theorem exists_dialg2_equiv (V : Type*) [DialgebraRing V] [DialgebraModule F V]
    (hdim : Module.finrank F V = 2) :
    ∃ A B : StructMatrix F, Nonempty (DialgebraEquiv F V (Dialg2 A B)) := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) F V := Module.finBasisOfFinrankEq F V hdim
  let A : StructMatrix F :=
    { α₁ := b.repr (DialgebraRing.dashv (b 0) (b 0)) 0
      α₂ := b.repr (DialgebraRing.dashv (b 0) (b 1)) 0
      α₃ := b.repr (DialgebraRing.dashv (b 1) (b 0)) 0
      α₄ := b.repr (DialgebraRing.dashv (b 1) (b 1)) 0
      β₁ := b.repr (DialgebraRing.dashv (b 0) (b 0)) 1
      β₂ := b.repr (DialgebraRing.dashv (b 0) (b 1)) 1
      β₃ := b.repr (DialgebraRing.dashv (b 1) (b 0)) 1
      β₄ := b.repr (DialgebraRing.dashv (b 1) (b 1)) 1 }
  let B : StructMatrix F :=
    { α₁ := b.repr (DialgebraRing.vdash (b 0) (b 0)) 0
      α₂ := b.repr (DialgebraRing.vdash (b 0) (b 1)) 0
      α₃ := b.repr (DialgebraRing.vdash (b 1) (b 0)) 0
      α₄ := b.repr (DialgebraRing.vdash (b 1) (b 1)) 0
      β₁ := b.repr (DialgebraRing.vdash (b 0) (b 0)) 1
      β₂ := b.repr (DialgebraRing.vdash (b 0) (b 1)) 1
      β₃ := b.repr (DialgebraRing.vdash (b 1) (b 0)) 1
      β₄ := b.repr (DialgebraRing.vdash (b 1) (b 1)) 1 }
  refine ⟨A, B, ⟨?_⟩⟩
  let e : V ≃ₗ[F] Dialg2 A B :=
    { toFun := fun v ↦ ⟨b.repr v 0, b.repr v 1⟩
      invFun := fun u ↦ u.fst • b 0 + u.snd • b 1
      left_inv := fun v ↦ by
        have hv := b.sum_repr v
        rw [Fin.sum_univ_two] at hv
        exact hv
      right_inv := fun u ↦ by
        ext <;> simp [map_add, map_smul, Module.Basis.repr_self]
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul] }
  have he_b0 : e (b 0) = Dialg2.e₁ A B := by
    ext <;> simp [e, Module.Basis.repr_self]
  have he_b1 : e (b 1) = Dialg2.e₂ A B := by
    ext <;> simp [e, Module.Basis.repr_self]
  have hbasis_dashv (j k : Fin 2) :
      e (DialgebraRing.dashv (b j) (b k)) = DialgebraRing.dashv (e (b j)) (e (b k)) := by
    fin_cases j <;> fin_cases k <;> ext <;> simp [he_b0, he_b1, e, A]
  have hbasis_vdash (j k : Fin 2) :
      e (DialgebraRing.vdash (b j) (b k)) = DialgebraRing.vdash (e (b j)) (e (b k)) := by
    fin_cases j <;> fin_cases k <;> ext <;> simp [he_b0, he_b1, e, B]
  refine
    { __ := e
      map_dashv' := fun x y ↦
        bilin_eq_of_basis b
          ((DialgebraModule.dashvMap (R := F) (A := V)).compr₂ e.toLinearMap)
          (((DialgebraModule.dashvMap (R := F) (A := Dialg2 A B)).comp e.toLinearMap).compl₂
            e.toLinearMap)
          hbasis_dashv x y
      map_vdash' := fun x y ↦
        bilin_eq_of_basis b
          ((DialgebraModule.vdashMap (R := F) (A := V)).compr₂ e.toLinearMap)
          (((DialgebraModule.vdashMap (R := F) (A := Dialg2 A B)).comp e.toLinearMap).compl₂
            e.toLinearMap)
          hbasis_vdash x y }

end BasisChange

section Diassociativity

/-- Diassociativity of `(A, B)` is invariant under simultaneous basis change `changeBasis g`. -/
theorem isDiasMSC_changeBasis_iff (g : GL (Fin 2) F) (A B : StructMatrix F) :
    IsDiasMSC (A.changeBasis g) (B.changeBasis g) ↔ IsDiasMSC A B := by
  let e : DialgebraEquiv F (Dialg2 (A.changeBasis g) (B.changeBasis g)) (Dialg2 A B) :=
    dialgEquivOfChangeBasis rfl rfl
  have surj (P : Dialg2 A B → Dialg2 A B → Dialg2 A B → Prop)
      (h : ∀ a b c, P (e a) (e b) (e c)) (x y z : Dialg2 A B) : P x y z := by
    obtain ⟨a, rfl⟩ := EquivLike.surjective e x
    obtain ⟨b, rfl⟩ := EquivLike.surjective e y
    obtain ⟨c, rfl⟩ := EquivLike.surjective e z
    exact h a b c
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_,
      surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_⟩
    · rw [← e.map_dashv, ← e.map_dashv, ← e.map_dashv, ← e.map_dashv, h1 a b c]
    · rw [← e.map_dashv, ← e.map_vdash, ← e.map_dashv, ← e.map_dashv, h2 a b c]
    · rw [← e.map_vdash, ← e.map_dashv, ← e.map_dashv, ← e.map_vdash, h3 a b c]
    · rw [← e.map_vdash, ← e.map_dashv, ← e.map_vdash, ← e.map_vdash, h4 a b c]
    · rw [← e.map_vdash, ← e.map_vdash, ← e.map_vdash, ← e.map_vdash, h5 a b c]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun a b c ↦ EquivLike.injective e ?_, fun a b c ↦ EquivLike.injective e ?_,
      fun a b c ↦ EquivLike.injective e ?_, fun a b c ↦ EquivLike.injective e ?_,
      fun a b c ↦ EquivLike.injective e ?_⟩
    · rw [e.map_dashv, e.map_dashv, e.map_dashv, e.map_dashv]; exact h1 (e a) (e b) (e c)
    · rw [e.map_dashv, e.map_dashv, e.map_dashv, e.map_vdash]; exact h2 (e a) (e b) (e c)
    · rw [e.map_dashv, e.map_vdash, e.map_vdash, e.map_dashv]; exact h3 (e a) (e b) (e c)
    · rw [e.map_vdash, e.map_vdash, e.map_vdash, e.map_dashv]; exact h4 (e a) (e b) (e c)
    · rw [e.map_vdash, e.map_vdash, e.map_vdash, e.map_vdash]; exact h5 (e a) (e b) (e c)

/-- The first diassociativity axiom gives associativity of the left product `A`. -/
theorem isDiasMSC_to_isAssocMSC_left {A B : StructMatrix F} (h : IsDiasMSC A B) : IsAssocMSC A :=
  fun x y z ↦ by
    have h1 := congrArg (toAlgLeft (A := A) (B := B))
      (h.1 (toAlgLeft.symm x) (toAlgLeft.symm y) (toAlgLeft.symm z))
    simpa only [toAlgLeft_dashv, Equiv.apply_symm_apply] using h1

/-- The fifth diassociativity axiom gives associativity of the right product `B`. -/
theorem isDiasMSC_to_isAssocMSC_right {A B : StructMatrix F} (h : IsDiasMSC A B) : IsAssocMSC B :=
  fun x y z ↦ by
    have h5 := congrArg (toAlgRight (A := A) (B := B))
      (h.2.2.2.2 (toAlgRight.symm x) (toAlgRight.symm y) (toAlgRight.symm z))
    simpa only [toAlgRight_vdash, Equiv.apply_symm_apply] using h5

/-- A pair `(A, A)` of equal structure-constant matrices is diassociative if and only if `A` is
associative. -/
theorem isDiasMSC_self_iff (A : StructMatrix F) : IsDiasMSC A A ↔ IsAssocMSC A := by
  refine ⟨isDiasMSC_to_isAssocMSC_left, fun h ↦ ⟨?_, fun _ _ _ ↦ rfl, ?_, fun _ _ _ ↦ rfl, ?_⟩⟩
  · intro x y z; apply toAlgLeft.injective
    simpa only [toAlgLeft_dashv] using h (toAlgLeft x) (toAlgLeft y) (toAlgLeft z)
  · intro x y z; apply toAlgLeft.injective
    have heq : ∀ u v : Dialg2 A A, DialgebraRing.vdash u v = DialgebraRing.dashv u v :=
      fun _ _ ↦ rfl
    simp only [heq, toAlgLeft_dashv]
    exact h (toAlgLeft x) (toAlgLeft y) (toAlgLeft z)
  · intro x y z; apply toAlgRight.injective
    simpa only [toAlgRight_vdash] using h (toAlgRight x) (toAlgRight y) (toAlgRight z)

/-- Polynomial system for the first diassociativity axiom (`dashv` associativity). -/
@[expose] def IsDiasAx1 (A : StructMatrix F) : Prop :=
  A.β₁ * (A.α₂ - A.α₃) = 0 ∧ A.α₂ * A.β₂ - A.α₄ * A.β₁ = 0 ∧
  (A.α₁ - A.β₃) * A.α₂ - A.α₃ * (A.α₁ - A.β₂) = 0 ∧
  (A.α₁ - A.β₂) * A.α₄ - A.α₂ * (A.α₂ - A.β₄) = 0 ∧
  A.α₃ * A.β₃ - A.α₄ * A.β₁ = 0 ∧ A.α₄ * (A.β₂ - A.β₃) = 0 ∧
  (A.α₁ - A.β₃) * A.α₄ - A.α₃ * (A.α₃ - A.β₄) = 0 ∧ A.α₄ * (A.α₂ - A.α₃) = 0 ∧
  A.β₁ * (A.β₂ - A.β₃) = 0 ∧ (A.α₂ - A.β₄) * A.β₁ - A.β₂ * (A.α₁ - A.β₂) = 0 ∧
  (A.α₃ - A.β₄) * A.β₁ - A.β₃ * (A.α₁ - A.β₃) = 0 ∧
  (A.α₃ - A.β₄) * A.β₂ - A.β₃ * (A.α₂ - A.β₄) = 0

/-- Polynomial system for the second diassociativity axiom `x ⊣ (y ⊣ z) = x ⊣ (y ⊢ z)`. -/
@[expose] def IsDiasAx2 (A B : StructMatrix F) : Prop :=
  A.α₁ ^ 2 - A.α₁ * B.α₁ + A.α₂ * A.β₁ - A.α₂ * B.β₁ = 0 ∧
  A.α₁ * A.α₂ - A.α₁ * B.α₂ + A.α₂ * A.β₂ - A.α₂ * B.β₂ = 0 ∧
  A.α₁ * A.α₃ - A.α₁ * B.α₃ + A.α₂ * A.β₃ - A.α₂ * B.β₃ = 0 ∧
  A.α₁ * A.α₄ - A.α₁ * B.α₄ + A.α₂ * A.β₄ - A.α₂ * B.β₄ = 0 ∧
  A.α₁ * A.α₃ - A.α₃ * B.α₁ + A.α₄ * A.β₁ - A.α₄ * B.β₁ = 0 ∧
  A.α₂ * A.α₃ - A.α₃ * B.α₂ + A.α₄ * A.β₂ - A.α₄ * B.β₂ = 0 ∧
  A.α₃ ^ 2 - A.α₃ * B.α₃ + A.α₄ * A.β₃ - A.α₄ * B.β₃ = 0 ∧
  A.α₃ * A.α₄ - A.α₃ * B.α₄ + A.α₄ * A.β₄ - A.α₄ * B.β₄ = 0 ∧
  A.α₁ * A.β₁ + A.β₁ * A.β₂ - A.β₁ * B.α₁ - A.β₂ * B.β₁ = 0 ∧
  A.α₂ * A.β₁ - A.β₁ * B.α₂ + A.β₂ ^ 2 - A.β₂ * B.β₂ = 0 ∧
  A.α₃ * A.β₁ - A.β₁ * B.α₃ + A.β₂ * A.β₃ - A.β₂ * B.β₃ = 0 ∧
  A.α₄ * A.β₁ - A.β₁ * B.α₄ + A.β₂ * A.β₄ - A.β₂ * B.β₄ = 0 ∧
  A.α₁ * A.β₃ + A.β₁ * A.β₄ - A.β₃ * B.α₁ - A.β₄ * B.β₁ = 0 ∧
  A.α₂ * A.β₃ + A.β₂ * A.β₄ - A.β₃ * B.α₂ - A.β₄ * B.β₂ = 0 ∧
  A.α₃ * A.β₃ + A.β₃ * A.β₄ - A.β₃ * B.α₃ - A.β₄ * B.β₃ = 0 ∧
  A.α₄ * A.β₃ - A.β₃ * B.α₄ + A.β₄ ^ 2 - A.β₄ * B.β₄ = 0

/-- Polynomial system for the third diassociativity axiom `(x ⊢ y) ⊣ z = x ⊢ (y ⊣ z)`. -/
@[expose] def IsDiasAx3 (A B : StructMatrix F) : Prop :=
  A.α₃ * B.β₁ - A.β₁ * B.α₂ = 0 ∧ A.α₄ * B.β₁ - A.β₂ * B.α₂ = 0 ∧
  (B.β₂ - B.α₁) * A.α₃ + B.α₂ * (A.α₁ - A.β₃) = 0 ∧
  (B.β₂ - B.α₁) * A.α₄ + B.α₂ * (A.α₂ - A.β₄) = 0 ∧
  A.α₃ * B.β₃ - A.β₁ * B.α₄ = 0 ∧ A.α₄ * B.β₃ - A.β₂ * B.α₄ = 0 ∧
  (B.α₃ - B.β₄) * A.α₃ - B.α₄ * (A.α₁ - A.β₃) = 0 ∧
  (B.α₃ - B.β₄) * A.α₄ - B.α₄ * (A.α₂ - A.β₄) = 0 ∧
  (B.α₁ - B.β₂) * A.β₁ - B.β₁ * (A.α₁ - A.β₃) = 0 ∧
  A.β₂ * (B.α₁ - B.β₂) - B.β₁ * (A.α₂ - A.β₄) = 0 ∧
  A.β₁ * (B.α₃ - B.β₄) - B.β₃ * (A.α₁ - A.β₃) = 0 ∧
  (B.α₃ - B.β₄) * A.β₂ - B.β₃ * (A.α₂ - A.β₄) = 0

/-- Polynomial system for the fourth diassociativity axiom `(x ⊢ y) ⊢ z = (x ⊣ y) ⊢ z`. -/
@[expose] def IsDiasAx4 (A B : StructMatrix F) : Prop :=
  A.α₁ * B.α₁ - B.α₁ ^ 2 + (-B.β₁ + A.β₁) * B.α₃ = 0 ∧
  (A.β₁ - B.β₁) * B.α₄ + B.α₂ * (A.α₁ - B.α₁) = 0 ∧
  B.α₁ * (A.α₂ - B.α₂) + B.α₃ * (A.β₂ - B.β₂) = 0 ∧
  A.α₂ * B.α₂ - B.α₂ ^ 2 + B.α₄ * (A.β₂ - B.β₂) = 0 ∧
  (A.β₃ - B.α₁ - B.β₃) * B.α₃ + A.α₃ * B.α₁ = 0 ∧
  B.α₂ * (A.α₃ - B.α₃) + B.α₄ * (A.β₃ - B.β₃) = 0 ∧
  (A.α₄ - B.α₄) * B.α₁ + B.α₃ * (A.β₄ - B.β₄) = 0 ∧
  (A.β₄ - B.α₂ - B.β₄) * B.α₄ + A.α₄ * B.α₂ = 0 ∧
  (A.α₁ - B.β₃ - B.α₁) * B.β₁ + A.β₁ * B.β₃ = 0 ∧
  (A.α₁ - B.α₁) * B.β₂ + B.β₄ * (-B.β₁ + A.β₁) = 0 ∧
  (A.α₂ - B.α₂) * B.β₁ + B.β₃ * (A.β₂ - B.β₂) = 0 ∧
  (A.α₂ - B.α₂ - B.β₄) * B.β₂ + A.β₂ * B.β₄ = 0 ∧
  (A.α₃ - B.α₃) * B.β₁ + B.β₃ * (A.β₃ - B.β₃) = 0 ∧
  (A.α₃ - B.α₃) * B.β₂ + B.β₄ * (A.β₃ - B.β₃) = 0 ∧
  (A.α₄ - B.α₄) * B.β₁ + B.β₃ * (A.β₄ - B.β₄) = 0 ∧
  (A.α₄ - B.α₄) * B.β₂ + B.β₄ * (A.β₄ - B.β₄) = 0

/-- Polynomial system for the fifth diassociativity axiom (`vdash` associativity). -/
@[expose] def IsDiasAx5 (B : StructMatrix F) : Prop :=
  IsDiasAx1 B

/-- `IsDiasAx1 A` is equivalent to associativity of `A.Alg`. -/
theorem isDiasAx1_iff (A : StructMatrix F) : IsDiasAx1 A ↔ IsAssocMSC A :=
  (isAssocMSC_iff_poly A).symm

/-- `IsDiasAx5 B` is equivalent to associativity of `B.Alg`. -/
theorem isDiasAx5_iff (B : StructMatrix F) : IsDiasAx5 B ↔ IsAssocMSC B :=
  isDiasAx1_iff B

private theorem basis_triples_fst {A B : StructMatrix F}
    {lhs rhs : Dialg2 A B → Dialg2 A B → Dialg2 A B → Dialg2 A B}
    (h : ∀ x y z, lhs x y z = rhs x y z) :
    (lhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).fst =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).fst ∧
    (lhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).fst =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).fst ∧
    (lhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).fst =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).fst ∧
    (lhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).fst =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).fst ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).fst =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).fst ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).fst =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).fst ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).fst =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).fst ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).fst =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).fst :=
  ⟨congrArg Dialg2.fst (h _ _ _), congrArg Dialg2.fst (h _ _ _), congrArg Dialg2.fst (h _ _ _),
    congrArg Dialg2.fst (h _ _ _), congrArg Dialg2.fst (h _ _ _), congrArg Dialg2.fst (h _ _ _),
    congrArg Dialg2.fst (h _ _ _), congrArg Dialg2.fst (h _ _ _)⟩

private theorem basis_triples_snd {A B : StructMatrix F}
    {lhs rhs : Dialg2 A B → Dialg2 A B → Dialg2 A B → Dialg2 A B}
    (h : ∀ x y z, lhs x y z = rhs x y z) :
    (lhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).snd =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).snd ∧
    (lhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).snd =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).snd ∧
    (lhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).snd =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).snd ∧
    (lhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).snd =
      (rhs (Dialg2.e₁ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).snd ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).snd =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₁ A B)).snd ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).snd =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₁ A B) (Dialg2.e₂ A B)).snd ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).snd =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₁ A B)).snd ∧
    (lhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).snd =
      (rhs (Dialg2.e₂ A B) (Dialg2.e₂ A B) (Dialg2.e₂ A B)).snd :=
  ⟨congrArg Dialg2.snd (h _ _ _), congrArg Dialg2.snd (h _ _ _), congrArg Dialg2.snd (h _ _ _),
    congrArg Dialg2.snd (h _ _ _), congrArg Dialg2.snd (h _ _ _), congrArg Dialg2.snd (h _ _ _),
    congrArg Dialg2.snd (h _ _ _), congrArg Dialg2.snd (h _ _ _)⟩

/-- Equivalence of `IsDiasAx2 A B` with the second diassociativity axiom. -/
theorem isDiasAx2_iff (A B : StructMatrix F) :
    IsDiasAx2 A B ↔
      ∀ x y z : Dialg2 A B,
        DialgebraRing.dashv x (DialgebraRing.dashv y z) =
          DialgebraRing.dashv x (DialgebraRing.vdash y z) := by
  dsimp only [IsDiasAx2]
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ x y z
    ext <;> simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd]
    · linear_combination (x.fst * y.fst * z.fst) * e1 + (x.fst * y.fst * z.snd) * e2 +
        (x.fst * y.snd * z.fst) * e3 + (x.fst * y.snd * z.snd) * e4 +
        (x.snd * y.fst * z.fst) * e5 + (x.snd * y.fst * z.snd) * e6 +
        (x.snd * y.snd * z.fst) * e7 + (x.snd * y.snd * z.snd) * e8
    · linear_combination (x.fst * y.fst * z.fst) * e9 + (x.fst * y.fst * z.snd) * e10 +
        (x.fst * y.snd * z.fst) * e11 + (x.fst * y.snd * z.snd) * e12 +
        (x.snd * y.fst * z.fst) * e13 + (x.snd * y.fst * z.snd) * e14 +
        (x.snd * y.snd * z.fst) * e15 + (x.snd * y.snd * z.snd) * e16
  · intro h
    obtain ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ :=
      basis_triples_fst (lhs := fun x y z ↦ DialgebraRing.dashv x (DialgebraRing.dashv y z))
        (rhs := fun x y z ↦ DialgebraRing.dashv x (DialgebraRing.vdash y z)) h
    obtain ⟨g000, g001, g010, g011, g100, g101, g110, g111⟩ :=
      basis_triples_snd (lhs := fun x y z ↦ DialgebraRing.dashv x (DialgebraRing.dashv y z))
        (rhs := fun x y z ↦ DialgebraRing.dashv x (DialgebraRing.vdash y z)) h
    clear h
    simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd,
      Dialg2.e₁_fst, Dialg2.e₁_snd, Dialg2.e₂_fst, Dialg2.e₂_snd] at *
    exact ⟨by linear_combination h000, by linear_combination h001, by linear_combination h010,
      by linear_combination h011, by linear_combination h100, by linear_combination h101,
      by linear_combination h110, by linear_combination h111, by linear_combination g000,
      by linear_combination g001, by linear_combination g010, by linear_combination g011,
      by linear_combination g100, by linear_combination g101, by linear_combination g110,
      by linear_combination g111⟩

/-- Equivalence of `IsDiasAx3 A B` with the third diassociativity axiom. -/
theorem isDiasAx3_iff (A B : StructMatrix F) :
    IsDiasAx3 A B ↔
      ∀ x y z : Dialg2 A B,
        DialgebraRing.dashv (DialgebraRing.vdash x y) z =
          DialgebraRing.vdash x (DialgebraRing.dashv y z) := by
  dsimp only [IsDiasAx3]
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ x y z
    ext <;> simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd]
    · linear_combination (x.fst * y.fst * z.fst) * e1 + (x.fst * y.fst * z.snd) * e2 +
        (x.fst * y.snd * z.fst) * e3 + (x.fst * y.snd * z.snd) * e4 +
        (x.snd * y.fst * z.fst) * e5 + (x.snd * y.fst * z.snd) * e6 +
        (x.snd * y.snd * z.fst) * (-e7) + (x.snd * y.snd * z.snd) * (-e8)
    · linear_combination (x.fst * y.fst * z.fst) * e9 + (x.fst * y.fst * z.snd) * e10 +
        (x.fst * y.snd * z.fst) * (-e1) + (x.fst * y.snd * z.snd) * (-e2) +
        (x.snd * y.fst * z.fst) * e11 + (x.snd * y.fst * z.snd) * e12 +
        (x.snd * y.snd * z.fst) * (-e5) + (x.snd * y.snd * z.snd) * (-e6)
  · intro h
    obtain ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ :=
      basis_triples_fst (lhs := fun x y z ↦ DialgebraRing.dashv (DialgebraRing.vdash x y) z)
        (rhs := fun x y z ↦ DialgebraRing.vdash x (DialgebraRing.dashv y z)) h
    obtain ⟨g000, g001, _, _, g100, g101, _, _⟩ :=
      basis_triples_snd (lhs := fun x y z ↦ DialgebraRing.dashv (DialgebraRing.vdash x y) z)
        (rhs := fun x y z ↦ DialgebraRing.vdash x (DialgebraRing.dashv y z)) h
    clear h
    simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd,
      Dialg2.e₁_fst, Dialg2.e₁_snd, Dialg2.e₂_fst, Dialg2.e₂_snd] at *
    exact ⟨by linear_combination h000, by linear_combination h001, by linear_combination h010,
      by linear_combination h011, by linear_combination h100, by linear_combination h101,
      by linear_combination -h110, by linear_combination -h111, by linear_combination g000,
      by linear_combination g001, by linear_combination g100, by linear_combination g101⟩

/-- Equivalence of `IsDiasAx4 A B` with the fourth diassociativity axiom. -/
theorem isDiasAx4_iff (A B : StructMatrix F) :
    IsDiasAx4 A B ↔
      ∀ x y z : Dialg2 A B,
        DialgebraRing.vdash (DialgebraRing.vdash x y) z =
          DialgebraRing.vdash (DialgebraRing.dashv x y) z := by
  dsimp only [IsDiasAx4]
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ x y z
    ext <;> simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd]
    · linear_combination (x.fst * y.fst * z.fst) * (-e1) + (x.fst * y.fst * z.snd) * (-e2) +
        (x.fst * y.snd * z.fst) * (-e3) + (x.fst * y.snd * z.snd) * (-e4) +
        (x.snd * y.fst * z.fst) * (-e5) + (x.snd * y.fst * z.snd) * (-e6) +
        (x.snd * y.snd * z.fst) * (-e7) + (x.snd * y.snd * z.snd) * (-e8)
    · linear_combination (x.fst * y.fst * z.fst) * (-e9) + (x.fst * y.fst * z.snd) * (-e10) +
        (x.fst * y.snd * z.fst) * (-e11) + (x.fst * y.snd * z.snd) * (-e12) +
        (x.snd * y.fst * z.fst) * (-e13) + (x.snd * y.fst * z.snd) * (-e14) +
        (x.snd * y.snd * z.fst) * (-e15) + (x.snd * y.snd * z.snd) * (-e16)
  · intro h
    obtain ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ :=
      basis_triples_fst (lhs := fun x y z ↦ DialgebraRing.vdash (DialgebraRing.vdash x y) z)
        (rhs := fun x y z ↦ DialgebraRing.vdash (DialgebraRing.dashv x y) z) h
    obtain ⟨g000, g001, g010, g011, g100, g101, g110, g111⟩ :=
      basis_triples_snd (lhs := fun x y z ↦ DialgebraRing.vdash (DialgebraRing.vdash x y) z)
        (rhs := fun x y z ↦ DialgebraRing.vdash (DialgebraRing.dashv x y) z) h
    clear h
    simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd,
      Dialg2.e₁_fst, Dialg2.e₁_snd, Dialg2.e₂_fst, Dialg2.e₂_snd] at *
    exact ⟨by linear_combination -h000, by linear_combination -h001, by linear_combination -h010,
      by linear_combination -h011, by linear_combination -h100, by linear_combination -h101,
      by linear_combination -h110, by linear_combination -h111, by linear_combination -g000,
      by linear_combination -g001, by linear_combination -g010, by linear_combination -g011,
      by linear_combination -g100, by linear_combination -g101, by linear_combination -g110,
      by linear_combination -g111⟩

/-- Equivalence of `IsDiasMSC A B` with the five explicit polynomial systems. -/
theorem isDiasMSC_iff_poly (A B : StructMatrix F) :
    IsDiasMSC A B ↔
      IsDiasAx1 A ∧ IsDiasAx2 A B ∧ IsDiasAx3 A B ∧ IsDiasAx4 A B ∧ IsDiasAx5 B := by
  constructor
  · intro h
    exact ⟨(isDiasAx1_iff A).mpr (isDiasMSC_to_isAssocMSC_left h), (isDiasAx2_iff A B).mpr h.2.1,
      (isDiasAx3_iff A B).mpr h.2.2.1, (isDiasAx4_iff A B).mpr h.2.2.2.1,
      (isDiasAx5_iff B).mpr (isDiasMSC_to_isAssocMSC_right h)⟩
  · rintro ⟨a1, a2, a3, a4, a5⟩
    refine ⟨fun x y z ↦ toAlgLeft.injective ?_, (isDiasAx2_iff A B).mp a2,
      (isDiasAx3_iff A B).mp a3, (isDiasAx4_iff A B).mp a4, fun x y z ↦ toAlgRight.injective ?_⟩
    · simpa only [toAlgLeft_dashv] using (isDiasAx1_iff A).mp a1 (toAlgLeft x) (toAlgLeft y)
        (toAlgLeft z)
    · simpa only [toAlgRight_vdash] using (isDiasAx5_iff B).mp a5 (toAlgRight x) (toAlgRight y)
        (toAlgRight z)

/-- Reduced polynomial characterization of `IsDiasMSC A B` when `A` is already associative. -/
theorem isDiasMSC_iff_of_assoc {A B : StructMatrix F} (hA : IsAssocMSC A) :
    IsDiasMSC A B ↔ IsDiasAx2 A B ∧ IsDiasAx3 A B ∧ IsDiasAx4 A B ∧ IsAssocMSC B := by
  rw [isDiasMSC_iff_poly, isDiasAx1_iff, isDiasAx5_iff]
  exact ⟨fun ⟨_, h2, h3, h4, h5⟩ ↦ ⟨h2, h3, h4, h5⟩, fun ⟨h2, h3, h4, h5⟩ ↦ ⟨hA, h2, h3, h4, h5⟩⟩

/-- Disproof of the literal duplicate-LHS fifth identity `B(B ⊗ I) - B(B ⊗ I) = 0` printed at
`(\ref{DAA3})` (`main.tex:254`) and the AXIOM 5 header (`main.tex:1394`): for
`A = StructMatrix.zero ℚ` and `B = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩`, all four of the first
diassociativity axioms together with the literal printed fifth identity hold, yet `¬ IsAssocMSC B`
and `¬ IsDiasMSC A B` (showing the printed equation fails to capture the intended fifth axiom
`B(B ⊗ I) - B(I ⊗ B) = 0` from `main.tex:243, 1397–1406`). -/
theorem disproof_daa3_printed_ax5 :
    let A : StructMatrix ℚ := StructMatrix.zero ℚ
    let B : StructMatrix ℚ := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    (∀ x y z : Dialg2 A B,
      DialgebraRing.dashv (DialgebraRing.dashv x y) z =
        DialgebraRing.dashv x (DialgebraRing.dashv y z)) ∧
    (∀ x y z : Dialg2 A B,
      DialgebraRing.dashv x (DialgebraRing.dashv y z) =
        DialgebraRing.dashv x (DialgebraRing.vdash y z)) ∧
    (∀ x y z : Dialg2 A B,
      DialgebraRing.dashv (DialgebraRing.vdash x y) z =
        DialgebraRing.vdash x (DialgebraRing.dashv y z)) ∧
    (∀ x y z : Dialg2 A B,
      DialgebraRing.vdash (DialgebraRing.vdash x y) z =
        DialgebraRing.vdash (DialgebraRing.dashv x y) z) ∧
    (∀ x y z : Dialg2 A B,
      DialgebraRing.vdash (DialgebraRing.vdash x y) z =
        DialgebraRing.vdash (DialgebraRing.vdash x y) z) ∧
    ¬ IsAssocMSC B ∧ ¬ IsDiasMSC A B := by
  dsimp only
  obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08⟩ :=
    (structMatrix_eq_zero_iff (StructMatrix.zero ℚ)).mp rfl
  have hNotAssoc : ¬ IsAssocMSC (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : StructMatrix ℚ) := by
    intro h
    have hf := congrArg Alg.fst (h (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : StructMatrix ℚ).e₂
      (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : StructMatrix ℚ).e₂
      (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : StructMatrix ℚ).e₁)
    simp at hf
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun _ _ _ ↦ rfl, hNotAssoc, fun h ↦ hNotAssoc (isDiasMSC_to_isAssocMSC_right h)⟩
  · ext <;> simp [h01, h02, h03, h04, h05, h06, h07, h08]
  · ext <;> simp [h01, h02, h03, h04, h05, h06, h07, h08]
  · ext <;> simp [h01, h02, h03, h04, h05, h06, h07, h08]
  · ext <;> simp [h01, h02, h03, h04, h05, h06, h07, h08]

end Diassociativity

section ZeroLeftCase

/-- A dialgebra with zero left product `(StructMatrix.zero F, B)` is diassociative if and only if
all triple products in `B.Alg` vanish. -/
theorem isDiasMSC_zero_left_iff (B : StructMatrix F) :
    IsDiasMSC (StructMatrix.zero F) B ↔
      (∀ x y z : B.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0) := by
  obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08⟩ :=
    (structMatrix_eq_zero_iff (StructMatrix.zero F)).mp rfl
  have hdz (x y : Dialg2 (StructMatrix.zero F) B) : DialgebraRing.dashv x y = 0 := by
    ext <;> simp [h01, h02, h03, h04, h05, h06, h07, h08]
  have hvzl (z : Dialg2 (StructMatrix.zero F) B) : DialgebraRing.vdash 0 z = 0 := by
    ext <;> simp
  have hvzr (x : Dialg2 (StructMatrix.zero F) B) : DialgebraRing.vdash x 0 = 0 := by
    ext <;> simp
  constructor
  · rintro ⟨_, _, _, h4, h5⟩ x y z
    let e := toAlgRight (A := StructMatrix.zero F) (B := B)
    have hl : DialgebraRing.vdash (DialgebraRing.vdash (e.symm x) (e.symm y)) (e.symm z) = 0 := by
      rw [h4, hdz, hvzl]
    have hr : DialgebraRing.vdash (e.symm x) (DialgebraRing.vdash (e.symm y) (e.symm z)) = 0 := by
      rw [← h5, hl]
    exact ⟨by simpa only [e, toAlgRight_vdash, toAlgRight_zero, Equiv.apply_symm_apply] using
        congrArg e hl,
      by simpa only [e, toAlgRight_vdash, toAlgRight_zero, Equiv.apply_symm_apply] using
        congrArg e hr⟩
  · intro h
    refine ⟨fun _ _ _ ↦ by simp [hdz], fun _ _ _ ↦ by simp [hdz],
      fun _ _ _ ↦ by simp [hdz, hvzr], fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rw [hdz, hvzl]; apply toAlgRight.injective
      simpa only [toAlgRight_vdash, toAlgRight_zero] using
        (h (toAlgRight x) (toAlgRight y) (toAlgRight z)).1
    · apply toAlgRight.injective; simp only [toAlgRight_vdash]
      exact (h (toAlgRight x) (toAlgRight y) (toAlgRight z)).1.trans
        (h (toAlgRight x) (toAlgRight y) (toAlgRight z)).2.symm

/-- Every non-trivial diassociative algebra with zero left product `(StructMatrix.zero F, B)` has
`B` in the `GL (Fin 2) F`-orbit of `⟨0, 0, 0, 0, 1, 0, 0, 0⟩`, over an arbitrary field `F`. -/
theorem isDiasMSC_zero_left_normalForm {B : StructMatrix F} (hB : B ≠ StructMatrix.zero F)
    (hd : IsDiasMSC (StructMatrix.zero F) B) :
    ∃ g : GL (Fin 2) F, B.changeBasis g = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  have h3 := (isDiasMSC_zero_left_iff B).mp hd
  obtain ⟨u, v, huv⟩ :=
    (NonAssocAlgebra.isNonZeroMul_iff B.Alg).mp ((structMatrix_isNonZeroMul_iff_ne_zero B).mpr hB)
  set w : B.Alg := u * v
  have hw_mul (x : B.Alg) : w * x = 0 := (h3 u v x).1
  have hmul_w (x : B.Alg) : x * w = 0 := (h3 x u v).2
  have hw_ne : w.fst ≠ 0 ∨ w.snd ≠ 0 := by
    by_contra! h; apply huv; ext <;> [exact h.1; exact h.2]
  obtain ⟨v₁, hd_ne⟩ : ∃ v₁ : B.Alg, v₁.fst * w.snd - v₁.snd * w.fst ≠ 0 :=
    hw_ne.elim (fun hw0 ↦ ⟨B.e₂, by simp [hw0]⟩) (fun hw1 ↦ ⟨B.e₁, by simp [hw1]⟩)
  set d : F := v₁.fst * w.snd - v₁.snd * w.fst
  have decomp (z : B.Alg) :
      z = ((z.fst * w.snd - z.snd * w.fst) / d) • v₁ +
        ((v₁.fst * z.snd - v₁.snd * z.fst) / d) • w := by
    ext
    · simp only [add_fst, smul_fst]; field_simp [hd_ne]; dsimp only [d]; ring
    · simp only [add_snd, smul_snd]; field_simp [hd_ne]; dsimp only [d]; ring
  set α : F := ((v₁ * v₁).fst * w.snd - (v₁ * v₁).snd * w.fst) / d
  set β : F := (v₁.fst * (v₁ * v₁).snd - v₁.snd * (v₁ * v₁).fst) / d
  have hv1sq : v₁ * v₁ = α • v₁ + β • w := decomp (v₁ * v₁)
  have hα : α = 0 := by
    have hcube : (α * α) • v₁ + (α * β) • w = 0 := by
      have h0 : (v₁ * v₁) * v₁ = 0 := (h3 v₁ v₁ v₁).1
      rw [hv1sq, add_mul, smul_mul_assoc, smul_mul_assoc, hw_mul, smul_zero, add_zero, hv1sq,
        smul_add, smul_smul, smul_smul] at h0
      exact h0
    have h0 : α * α * v₁.fst + α * β * w.fst = 0 := congrArg Alg.fst hcube
    have h1 : α * α * v₁.snd + α * β * w.snd = 0 := congrArg Alg.snd hcube
    have had : α * α * d = 0 := by dsimp only [d]; linear_combination w.snd * h0 - w.fst * h1
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp had).resolve_right hd_ne)
  have hv1sq' : v₁ * v₁ = β • w := by rw [hv1sq, hα, zero_smul, zero_add]
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hv1sq0 : v₁ * v₁ = 0 := by rw [hv1sq', hβ0, zero_smul]
    apply huv; change u * v = 0
    rw [decomp u, decomp v, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      hv1sq0, hmul_w, hw_mul, hw_mul]
    simp
  set v₂ : B.Alg := β • w
  have hv2_l : v₁ * v₂ = 0 := by rw [mul_smul_comm, hmul_w, smul_zero]
  have hv2_r : v₂ * v₁ = 0 := by rw [smul_mul_assoc, hw_mul, smul_zero]
  have hv2_s : v₂ * v₂ = 0 := by rw [smul_mul_assoc, hw_mul, smul_zero]
  have hD_ne : v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0 := by
    have hD_eq : v₁.fst * v₂.snd - v₂.fst * v₁.snd = β * d := by
      simp only [v₂, smul_fst, smul_snd, d]; ring
    rw [hD_eq]; exact mul_ne_zero hβ_ne hd_ne
  let g : GL (Fin 2) F := TwoDimAlgebra.gl2Mk v₁.fst v₂.fst v₁.snd v₂.snd hD_ne
  refine ⟨g, (changeBasis_eq_iff g B ⟨0, 0, 0, 0, 1, 0, 0, 0⟩).mpr ?_⟩
  simp only [g, TwoDimAlgebra.gl2Mk_0_0, TwoDimAlgebra.gl2Mk_0_1,
    TwoDimAlgebra.gl2Mk_1_0, TwoDimAlgebra.gl2Mk_1_1]
  have hf11 := (congrArg Alg.fst hv1sq').symm
  have hf12 := (congrArg Alg.fst hv2_l).symm
  have hf21 := (congrArg Alg.fst hv2_r).symm
  have hf22 := (congrArg Alg.fst hv2_s).symm
  have hs11 := (congrArg Alg.snd hv1sq').symm
  have hs12 := (congrArg Alg.snd hv2_l).symm
  have hs21 := (congrArg Alg.snd hv2_r).symm
  have hs22 := (congrArg Alg.snd hv2_s).symm
  simp only [mul_fst, zero_fst] at hf11 hf12 hf21 hf22
  simp only [mul_snd, zero_snd] at hs11 hs12 hs21 hs22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hf11
  · linear_combination hf12
  · linear_combination hf21
  · linear_combination hf22
  · linear_combination hs11
  · linear_combination hs12
  · linear_combination hs21
  · linear_combination hs22

/-- The canonical non-trivial zero-left dialgebra
`(StructMatrix.zero F, ⟨0, 0, 0, 0, 1, 0, 0, 0⟩)` is diassociative over every field `F`. -/
theorem isDiasMSC_zero_left_canonical :
    IsDiasMSC (StructMatrix.zero F) ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  rw [isDiasMSC_zero_left_iff]
  intro x y z
  constructor <;> (ext <;> simp)

/-- A dialgebra with zero left product cannot be isomorphic to one with non-zero left product. -/
theorem not_dialgEquiv_zero_left {A B B' : StructMatrix F} (hA : A ≠ StructMatrix.zero F) :
    ¬ Nonempty (DialgebraEquiv F (Dialg2 (StructMatrix.zero F) B') (Dialg2 A B)) := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  rintro ⟨g, hgA, _⟩
  obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08⟩ :=
    (structMatrix_eq_zero_iff (StructMatrix.zero F)).mp rfl
  apply hA
  rw [← hgA, structMatrix_eq_zero_iff, changeBasis_α₁, changeBasis_α₂, changeBasis_α₃,
    changeBasis_α₄, changeBasis_β₁, changeBasis_β₂, changeBasis_β₃, changeBasis_β₄]
  simp [h01, h02, h03, h04, h05, h06, h07, h08]

end ZeroLeftCase

end Papers.arxiv_2307_09927

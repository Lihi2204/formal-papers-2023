module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2310_19370.Bridges

/-!
# Non-Existence of Cubic Generalized Cayley Graphs on $\mathrm{SL}(2, 3)$

This module proves that the special linear group `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`
($\mathrm{SL}(2, 3)$, order `24`) admits no cubic generalized Cayley graph, following the explicit
automorphism-conjugacy and coboundary calculation:

1. **Generators**: `sl23GenA = !![0, 1; 2, 0]` and `sl23GenB = !![1, 1; 0, 1]` generate
   `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` (`closure_sl23GenA_sl23GenB`).
2. **Conjugacy representatives `sl23Aut7` and `sl23Aut8`**: realized via conjugation by
   invertible matrices in `Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)`, with explicit coboundary
   sets `genCayleyOmega sl23Aut7` (cardinality `6`) and `genCayleyOmega sl23Aut8` (cardinality
   `12`), and empty odd-parity sets `genCayleyBigOmega sl23Aut7 = ∅` and
   `genCayleyBigOmega sl23Aut8 = ∅`.
3. **Classification of involutory automorphisms**: `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`
   has exactly `9` involutory automorphisms (`natCard_isInvolutory_sl23`), divided into two
   conjugacy classes represented by `sl23Aut7` and `sl23Aut8`
   (`isConj_sl23Aut7_or_sl23Aut8_of_isInvolutory`, `not_isConj_sl23Aut7_sl23Aut8`).
4. **Non-existence of cubic generalized Cayley graphs**: every involutory automorphism `α` of
   `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` satisfies `genCayleyBigOmega α = ∅`, so no
   generalized Cayley subset of cardinality `3` exists
   (`not_exists_cubic_genCayleyGraph_specialLinearGroup_two_zmod_three`).

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* `sl23GenA`, `sl23GenB`, `closure_sl23GenA_sl23GenB`.
* `conjByGL`, `sl23Aut7`, `sl23Aut8`, `sl23Aut7_genA`, `sl23Aut7_genB`, `sl23Aut8_genA`,
  `sl23Aut8_genB`, `isInvolutory_sl23Aut7`, `isInvolutory_sl23Aut8`.
* `genCayleyOmega_sl23Aut7`, `genCayleyBigOmega_sl23Aut7`,
  `genCayleyOmega_sl23Aut8`, `genCayleyBigOmega_sl23Aut8`.
* `not_isConj_sl23Aut7_sl23Aut8`, `natCard_isInvolutory_sl23`,
  `isConj_sl23Aut7_or_sl23Aut8_of_isInvolutory`, `genCayleyBigOmega_eq_empty_of_isInvolutory_sl23`.
* `not_exists_cubic_genCayleyGraph_specialLinearGroup_two_zmod_three`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4, proof of Theorem 4.10 (`\label{thm4.16}`), Case 6
($\mathrm{SL}(2, 3)$, lines 741–803).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Pointwise

/-! ### 1. Fast $2 \times 2$ Tuple Coordinates over `ZMod 3` -/

section TupleBridge

private abbrev MatTuple : Type :=
  ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def toTuple (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : MatTuple :=
  (M 0 0, M 0 1, M 1 0, M 1 1)

private def ofTuple (t : MatTuple) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![t.1, t.2.1; t.2.2.1, t.2.2.2]

private lemma ofTuple_toTuple (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : ofTuple (toTuple M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma toTuple_ofTuple (t : MatTuple) : toTuple (ofTuple t) = t := by
  rcases t with ⟨a, b, c, d⟩
  rfl

private lemma toTuple_injective : Function.Injective toTuple := fun M₁ M₂ h ↦ by
  rw [← ofTuple_toTuple M₁, ← ofTuple_toTuple M₂, h]

private def slToTuple (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : MatTuple :=
  toTuple X.1

private lemma slToTuple_injective : Function.Injective slToTuple := fun _ _ h ↦
  Subtype.ext (toTuple_injective h)

private def tupleDet (t : MatTuple) : ZMod 3 :=
  t.1 * t.2.2.2 - t.2.1 * t.2.2.1

private lemma det_ofTuple (t : MatTuple) : (ofTuple t).det = tupleDet t :=
  Matrix.det_fin_two _

private lemma tupleDet_slToTuple (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    tupleDet (slToTuple X) = 1 := by
  rw [← det_ofTuple, slToTuple, ofTuple_toTuple, X.2]

private def mulTuple (x y : MatTuple) : MatTuple :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private lemma toTuple_mul (M N : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    toTuple (M * N) = mulTuple (toTuple M) (toTuple N) := by
  simp [toTuple, mulTuple, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slToTuple_one : slToTuple 1 = (1, 0, 0, 1) :=
  rfl

private lemma slToTuple_mul (X Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple (X * Y) = mulTuple (slToTuple X) (slToTuple Y) :=
  toTuple_mul X.1 Y.1

private def powTuple (x : MatTuple) : ℕ → MatTuple
  | 0 => (1, 0, 0, 1)
  | k + 1 => mulTuple (powTuple x k) x

private lemma slToTuple_pow (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    ∀ k : ℕ, slToTuple (X ^ k) = powTuple (slToTuple X) k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, slToTuple_mul, slToTuple_pow X k]; rfl

private def invSLTuple (x : MatTuple) : MatTuple :=
  (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

private lemma slToTuple_inv (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple X⁻¹ = invSLTuple (slToTuple X) := by
  change toTuple X.1.adjugate = invSLTuple (toTuple X.1)
  rw [Matrix.adjugate_fin_two]
  rfl

private def invGLTuple (p : MatTuple) : MatTuple :=
  let d := tupleDet p
  (d * p.2.2.2, -d * p.2.1, -d * p.2.2.1, d * p.1)

private def conjTuple (p x : MatTuple) : MatTuple :=
  mulTuple (mulTuple p x) (invGLTuple p)

end TupleBridge

/-! ### 2. Generators $A, B$ of $\mathrm{SL}(2, 3)$ and $\mathrm{GL}(2, 3)$ Conjugation -/

section GeneratorsAndConj

/-- Generator $A = \begin{bmatrix} 0 & 1 \\ 2 & 0 \end{bmatrix}$ of order `4` in
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
def sl23GenA : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨ofTuple (0, 1, 2, 0), by rw [det_ofTuple]; decide⟩

/-- Generator $B = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ of order `3` in
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
def sl23GenB : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨ofTuple (1, 1, 0, 1), by rw [det_ofTuple]; decide⟩

private def tupleA : MatTuple := (0, 1, 2, 0)
private def tupleB : MatTuple := (1, 1, 0, 1)

private lemma slToTuple_genA : slToTuple sl23GenA = tupleA := rfl
private lemma slToTuple_genB : slToTuple sl23GenB = tupleB := rfl

private def sl23Tuples : Finset MatTuple :=
  Finset.univ.filter fun t ↦ tupleDet t = 1

private def sl23WordTuples : Finset MatTuple :=
  let a' := mulTuple (mulTuple tupleB tupleA) (powTuple tupleB 2)
  let q8 : Finset MatTuple :=
    {(1, 0, 0, 1), tupleA, powTuple tupleA 2, powTuple tupleA 3,
     a', mulTuple a' tupleA, mulTuple a' (powTuple tupleA 2), mulTuple a' (powTuple tupleA 3)}
  let c3 : Finset MatTuple := {(1, 0, 0, 1), tupleB, powTuple tupleB 2}
  (q8 ×ˢ c3).image fun p ↦ mulTuple p.1 p.2

private lemma sl23WordTuples_eq_sl23Tuples : sl23WordTuples = sl23Tuples := by
  decide

/-- The matrices `sl23GenA` and `sl23GenB` generate
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
theorem closure_sl23GenA_sl23GenB :
    Subgroup.closure ({sl23GenA, sl23GenB} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) =
      ⊤ := by
  let H :=
    Subgroup.closure ({sl23GenA, sl23GenB} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
  have hA : sl23GenA ∈ H := Subgroup.subset_closure (by simp)
  have hB : sl23GenB ∈ H := Subgroup.subset_closure (by simp)
  let A' : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := sl23GenB * sl23GenA * sl23GenB ^ 2
  have hA' : A' ∈ H := H.mul_mem (H.mul_mem hB hA) (H.pow_mem hB 2)
  have hA'_tup : slToTuple A' = mulTuple (mulTuple tupleB tupleA) (powTuple tupleB 2) := by
    rw [slToTuple_mul, slToTuple_mul, slToTuple_pow, slToTuple_genA, slToTuple_genB]
  rw [Subgroup.eq_top_iff']
  intro X
  have hmem_tup : slToTuple X ∈ sl23WordTuples := by
    rw [sl23WordTuples_eq_sl23Tuples]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tupleDet_slToTuple X⟩
  obtain ⟨⟨q, c⟩, hqc, hmul_eq⟩ := Finset.mem_image.mp hmem_tup
  obtain ⟨hq, hc⟩ := Finset.mem_product.mp hqc
  have hq_ex : ∃ Y ∈ H, slToTuple Y = q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, H.one_mem, rfl⟩
    · exact ⟨sl23GenA, hA, rfl⟩
    · exact ⟨sl23GenA ^ 2, H.pow_mem hA 2, slToTuple_pow sl23GenA 2⟩
    · exact ⟨sl23GenA ^ 3, H.pow_mem hA 3, slToTuple_pow sl23GenA 3⟩
    · exact ⟨A', hA', hA'_tup⟩
    · exact ⟨A' * sl23GenA, H.mul_mem hA' hA, by rw [slToTuple_mul, hA'_tup, slToTuple_genA]⟩
    · exact ⟨A' * sl23GenA ^ 2, H.mul_mem hA' (H.pow_mem hA 2),
        by rw [slToTuple_mul, hA'_tup, slToTuple_pow, slToTuple_genA]⟩
    · exact ⟨A' * sl23GenA ^ 3, H.mul_mem hA' (H.pow_mem hA 3),
        by rw [slToTuple_mul, hA'_tup, slToTuple_pow, slToTuple_genA]⟩
  have hc_ex : ∃ Z ∈ H, slToTuple Z = c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨1, H.one_mem, rfl⟩
    · exact ⟨sl23GenB, hB, rfl⟩
    · exact ⟨sl23GenB ^ 2, H.pow_mem hB 2, slToTuple_pow sl23GenB 2⟩
  obtain ⟨Y, hY, rfl⟩ := hq_ex
  obtain ⟨Z, hZ, rfl⟩ := hc_ex
  have hYZ : Y * Z = X := slToTuple_injective ((slToTuple_mul Y Z).trans hmul_eq)
  exact hYZ ▸ H.mul_mem hY hZ

private lemma mulAut_sl23_eq_of_gen {α β : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))}
    (hA : α sl23GenA = β sl23GenA) (hB : α sl23GenB = β sl23GenB) : α = β := by
  have hle : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) ≤
      MonoidHom.eqLocus α.toMonoidHom β.toMonoidHom := by
    rw [← closure_sl23GenA_sl23GenB, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hA
    · exact hB
  ext x : 1
  exact hle (Subgroup.mem_top x)

/-- Conjugation homomorphism from `Matrix.GeneralLinearGroup n R` to
`MulAut (Matrix.SpecialLinearGroup n R)`, sending `P` to `X ↦ P * X * P⁻¹`. -/
def conjByGL {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R] :
    Matrix.GeneralLinearGroup n R →* MulAut (Matrix.SpecialLinearGroup n R) where
  toFun P :=
    { toFun := fun X ↦
        ⟨P.val * X.val * P.inv, by
          rw [Matrix.det_mul, Matrix.det_mul, X.2, mul_one, ← Matrix.det_mul, P.val_inv,
            Matrix.det_one]⟩
      invFun := fun X ↦
        ⟨P.inv * X.val * P.val, by
          rw [Matrix.det_mul, Matrix.det_mul, X.2, mul_one, ← Matrix.det_mul, P.inv_val,
            Matrix.det_one]⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        calc P.inv * (P.val * X.val * P.inv) * P.val
            = (P.inv * P.val) * (X.val * (P.inv * P.val)) := by simp only [Matrix.mul_assoc]
          _ = X.val := by rw [P.inv_val]; simp
      right_inv := fun X ↦ by
        apply Subtype.ext
        calc P.val * (P.inv * X.val * P.val) * P.inv
            = (P.val * P.inv) * (X.val * (P.val * P.inv)) := by simp only [Matrix.mul_assoc]
          _ = X.val := by rw [P.val_inv]; simp
      map_mul' := fun X Y ↦ by
        apply Subtype.ext
        change P.val * (X.val * Y.val) * P.inv =
          (P.val * X.val * P.inv) * (P.val * Y.val * P.inv)
        calc P.val * (X.val * Y.val) * P.inv
            = P.val * (X.val * ((P.inv * P.val) * (Y.val * P.inv))) := by
                rw [P.inv_val, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = (P.val * X.val * P.inv) * (P.val * Y.val * P.inv) := by
                simp only [Matrix.mul_assoc] }
  map_one' := by
    ext X : 1
    apply Subtype.ext
    change (1 : Matrix n n R) * X.val * 1 = X.val
    simp
  map_mul' P Q := by
    ext X : 1
    apply Subtype.ext
    change (P.val * Q.val) * X.val * (Q.inv * P.inv) =
      P.val * (Q.val * X.val * Q.inv) * P.inv
    simp only [Matrix.mul_assoc]

/-- Underlying matrix of `conjByGL P X`. -/
@[simp]
theorem coe_conjByGL_apply {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (P : Matrix.GeneralLinearGroup n R) (X : Matrix.SpecialLinearGroup n R) :
    ((conjByGL P X : Matrix.SpecialLinearGroup n R) : Matrix n n R) = P.val * X.val * P.inv := by
  rfl

private def mkGL2OfTuple (t : MatTuple) (ht : tupleDet t ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  val := ofTuple t
  inv := ofTuple (invGLTuple t)
  val_inv := by
    apply toTuple_injective
    rw [toTuple_mul, toTuple_ofTuple, toTuple_ofTuple]
    exact (by decide : ∀ s : MatTuple, tupleDet s ≠ 0 →
      mulTuple s (invGLTuple s) = (1, 0, 0, 1)) t ht
  inv_val := by
    apply toTuple_injective
    rw [toTuple_mul, toTuple_ofTuple, toTuple_ofTuple]
    exact (by decide : ∀ s : MatTuple, tupleDet s ≠ 0 →
      mulTuple (invGLTuple s) s = (1, 0, 0, 1)) t ht

private lemma slToTuple_conjByGL_mkGL2 (t : MatTuple) (ht : tupleDet t ≠ 0)
    (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple (conjByGL (mkGL2OfTuple t ht) X) = conjTuple t (slToTuple X) := by
  change toTuple (ofTuple t * X.1 * ofTuple (invGLTuple t)) = conjTuple t (toTuple X.1)
  rw [toTuple_mul, toTuple_mul, toTuple_ofTuple, toTuple_ofTuple]
  rfl

end GeneratorsAndConj

/-! ### 3. Representatives $\alpha_7, \alpha_8$ and Explicit $\omega, \Omega$ Sets -/

section Aut7AndAut8

private def tupleP7 : MatTuple := (1, 1, 1, 2)
private def tupleP8 : MatTuple := (1, 1, 0, 2)

private def sl23MatP7 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  mkGL2OfTuple tupleP7 (by decide)

private def sl23MatP8 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  mkGL2OfTuple tupleP8 (by decide)

/-- First involutory automorphism representative `α₇` of
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
def sl23Aut7 : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  conjByGL sl23MatP7

/-- Second involutory automorphism representative `α₈` of
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
def sl23Aut8 : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  conjByGL sl23MatP8

private lemma slToTuple_aut7 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple (sl23Aut7 X) = conjTuple tupleP7 (slToTuple X) :=
  slToTuple_conjByGL_mkGL2 tupleP7 (by decide) X

private lemma slToTuple_aut8 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple (sl23Aut8 X) = conjTuple tupleP8 (slToTuple X) :=
  slToTuple_conjByGL_mkGL2 tupleP8 (by decide) X

private lemma slToTuple_omega7 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple (omegaElem sl23Aut7 X) =
      mulTuple (conjTuple tupleP7 (invSLTuple (slToTuple X))) (slToTuple X) := by
  rw [omegaElem_def, slToTuple_mul, slToTuple_aut7, slToTuple_inv]

private lemma slToTuple_omega8 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    slToTuple (omegaElem sl23Aut8 X) =
      mulTuple (conjTuple tupleP8 (invSLTuple (slToTuple X))) (slToTuple X) := by
  rw [omegaElem_def, slToTuple_mul, slToTuple_aut8, slToTuple_inv]

/-- Image of `sl23GenA` under `sl23Aut7`. -/
theorem sl23Aut7_genA :
    sl23Aut7 sl23GenA = ⟨!![0, 2; 1, 0], by rw [Matrix.det_fin_two]; decide⟩ :=
  slToTuple_injective (by rw [slToTuple_aut7, slToTuple_genA]; rfl)

/-- Image of `sl23GenB` under `sl23Aut7`. -/
theorem sl23Aut7_genB :
    sl23Aut7 sl23GenB = ⟨!![0, 1; 2, 2], by rw [Matrix.det_fin_two]; decide⟩ :=
  slToTuple_injective (by rw [slToTuple_aut7, slToTuple_genB]; rfl)

/-- Image of `sl23GenA` under `sl23Aut8`. -/
theorem sl23Aut8_genA :
    sl23Aut8 sl23GenA = ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two]; decide⟩ :=
  slToTuple_injective (by rw [slToTuple_aut8, slToTuple_genA]; rfl)

/-- Image of `sl23GenB` under `sl23Aut8`. -/
theorem sl23Aut8_genB :
    sl23Aut8 sl23GenB = ⟨!![1, 2; 0, 1], by rw [Matrix.det_fin_two]; decide⟩ :=
  slToTuple_injective (by rw [slToTuple_aut8, slToTuple_genB]; rfl)

/-- `sl23Aut7` is an involutory automorphism of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
theorem isInvolutory_sl23Aut7 : IsInvolutory sl23Aut7 := by
  refine ⟨mulAut_sl23_eq_of_gen ?_ ?_, fun h1 ↦ ?_⟩
  · exact slToTuple_injective (by
      change slToTuple (sl23Aut7 (sl23Aut7 sl23GenA)) = slToTuple sl23GenA
      rw [slToTuple_aut7, slToTuple_aut7, slToTuple_genA]; decide)
  · exact slToTuple_injective (by
      change slToTuple (sl23Aut7 (sl23Aut7 sl23GenB)) = slToTuple sl23GenB
      rw [slToTuple_aut7, slToTuple_aut7, slToTuple_genB]; decide)
  · have h := congrArg slToTuple (DFunLike.congr_fun h1 sl23GenA)
    rw [slToTuple_aut7, slToTuple_genA] at h
    exact (by decide : conjTuple tupleP7 tupleA ≠ tupleA) h

/-- `sl23Aut8` is an involutory automorphism of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
theorem isInvolutory_sl23Aut8 : IsInvolutory sl23Aut8 := by
  refine ⟨mulAut_sl23_eq_of_gen ?_ ?_, fun h1 ↦ ?_⟩
  · exact slToTuple_injective (by
      change slToTuple (sl23Aut8 (sl23Aut8 sl23GenA)) = slToTuple sl23GenA
      rw [slToTuple_aut8, slToTuple_aut8, slToTuple_genA]; decide)
  · exact slToTuple_injective (by
      change slToTuple (sl23Aut8 (sl23Aut8 sl23GenB)) = slToTuple sl23GenB
      rw [slToTuple_aut8, slToTuple_aut8, slToTuple_genB]; decide)
  · have h := congrArg slToTuple (DFunLike.congr_fun h1 sl23GenA)
    rw [slToTuple_aut8, slToTuple_genA] at h
    exact (by decide : conjTuple tupleP8 tupleA ≠ tupleA) h

private def omega7TupleFinset : Finset MatTuple :=
  sl23Tuples.image fun t ↦ mulTuple (conjTuple tupleP7 (invSLTuple t)) t

private def omega8TupleFinset : Finset MatTuple :=
  sl23Tuples.image fun t ↦ mulTuple (conjTuple tupleP8 (invSLTuple t)) t

private lemma mem_genCayleyOmega_sl23Aut7_iff (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    X ∈ genCayleyOmega sl23Aut7 ↔ slToTuple X ∈ omega7TupleFinset := by
  constructor
  · rintro ⟨g, rfl⟩
    refine Finset.mem_image.mpr ⟨slToTuple g, ?_, (slToTuple_omega7 g).symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tupleDet_slToTuple g⟩
  · intro hmem
    obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hmem
    let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
      ⟨ofTuple t, by rw [det_ofTuple]; exact (Finset.mem_filter.mp ht).2⟩
    have hg : slToTuple g = t := toTuple_ofTuple t
    exact ⟨g, slToTuple_injective ((slToTuple_omega7 g).trans (hg ▸ hEq))⟩

private lemma mem_genCayleyOmega_sl23Aut8_iff (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    X ∈ genCayleyOmega sl23Aut8 ↔ slToTuple X ∈ omega8TupleFinset := by
  constructor
  · rintro ⟨g, rfl⟩
    refine Finset.mem_image.mpr ⟨slToTuple g, ?_, (slToTuple_omega8 g).symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tupleDet_slToTuple g⟩
  · intro hmem
    obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hmem
    let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
      ⟨ofTuple t, by rw [det_ofTuple]; exact (Finset.mem_filter.mp ht).2⟩
    have hg : slToTuple g = t := toTuple_ofTuple t
    exact ⟨g, slToTuple_injective ((slToTuple_omega8 g).trans (hg ▸ hEq))⟩

/-- Explicit description of `genCayleyOmega sl23Aut7`:
`{1, A, A^2, A^3, B^2 * A^3 * B, B^2 * A * B}`. -/
theorem genCayleyOmega_sl23Aut7 :
    genCayleyOmega sl23Aut7 =
      ({1, sl23GenA, sl23GenA ^ 2, sl23GenA ^ 3,
        sl23GenB ^ 2 * sl23GenA ^ 3 * sl23GenB,
        sl23GenB ^ 2 * sl23GenA * sl23GenB} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) := by
  let paper7Tuples : Finset MatTuple :=
    {(1, 0, 0, 1), tupleA, powTuple tupleA 2, powTuple tupleA 3,
     mulTuple (mulTuple (powTuple tupleB 2) (powTuple tupleA 3)) tupleB,
     mulTuple (mulTuple (powTuple tupleB 2) tupleA) tupleB}
  have hEqTup : omega7TupleFinset = paper7Tuples := by decide
  ext X
  rw [mem_genCayleyOmega_sl23Aut7_iff, hEqTup]
  simp only [paper7Tuples, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← slToTuple_injective.eq_iff, slToTuple_one, slToTuple_genA,
    slToTuple_genB, slToTuple_mul, slToTuple_pow]

/-- `genCayleyBigOmega sl23Aut7` is empty. -/
theorem genCayleyBigOmega_sl23Aut7 : genCayleyBigOmega sl23Aut7 = ∅ := by
  have hall : ∀ t ∈ sl23Tuples, conjTuple tupleP7 t = invSLTuple t → t ∈ omega7TupleFinset := by
    decide
  ext X
  simp only [mem_genCayleyBigOmega, mem_genCayleyOmega_sl23Aut7_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hnot hinv
  have ht : slToTuple X ∈ sl23Tuples :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, tupleDet_slToTuple X⟩
  have hinv_tup : conjTuple tupleP7 (slToTuple X) = invSLTuple (slToTuple X) := by
    rw [← slToTuple_aut7, ← slToTuple_inv, hinv]
  exact hnot (hall (slToTuple X) ht hinv_tup)

/-- Explicit description of `genCayleyOmega sl23Aut8`:
`{1, B, B^2, A^2, A*B^2*A^3*B, A*B^2*A*B, B^2*A^2, A*B, B^2*A^3, A^3*B, B*A^2, B^2*A}`. -/
theorem genCayleyOmega_sl23Aut8 :
    genCayleyOmega sl23Aut8 =
      ({1, sl23GenB, sl23GenB ^ 2, sl23GenA ^ 2,
        sl23GenA * sl23GenB ^ 2 * sl23GenA ^ 3 * sl23GenB,
        sl23GenA * sl23GenB ^ 2 * sl23GenA * sl23GenB,
        sl23GenB ^ 2 * sl23GenA ^ 2,
        sl23GenA * sl23GenB,
        sl23GenB ^ 2 * sl23GenA ^ 3,
        sl23GenA ^ 3 * sl23GenB,
        sl23GenB * sl23GenA ^ 2,
        sl23GenB ^ 2 * sl23GenA} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) := by
  let paper8Tuples : Finset MatTuple :=
    {(1, 0, 0, 1), tupleB, powTuple tupleB 2, powTuple tupleA 2,
     mulTuple (mulTuple (mulTuple tupleA (powTuple tupleB 2)) (powTuple tupleA 3)) tupleB,
     mulTuple (mulTuple (mulTuple tupleA (powTuple tupleB 2)) tupleA) tupleB,
     mulTuple (powTuple tupleB 2) (powTuple tupleA 2),
     mulTuple tupleA tupleB,
     mulTuple (powTuple tupleB 2) (powTuple tupleA 3),
     mulTuple (powTuple tupleA 3) tupleB,
     mulTuple tupleB (powTuple tupleA 2),
     mulTuple (powTuple tupleB 2) tupleA}
  have hEqTup : omega8TupleFinset = paper8Tuples := by decide
  ext X
  rw [mem_genCayleyOmega_sl23Aut8_iff, hEqTup]
  simp only [paper8Tuples, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← slToTuple_injective.eq_iff, slToTuple_one, slToTuple_genA,
    slToTuple_genB, slToTuple_mul, slToTuple_pow]

/-- `genCayleyBigOmega sl23Aut8` is empty. -/
theorem genCayleyBigOmega_sl23Aut8 : genCayleyBigOmega sl23Aut8 = ∅ := by
  have hall : ∀ t ∈ sl23Tuples, conjTuple tupleP8 t = invSLTuple t → t ∈ omega8TupleFinset := by
    decide
  ext X
  simp only [mem_genCayleyBigOmega, mem_genCayleyOmega_sl23Aut8_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hnot hinv
  have ht : slToTuple X ∈ sl23Tuples :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, tupleDet_slToTuple X⟩
  have hinv_tup : conjTuple tupleP8 (slToTuple X) = invSLTuple (slToTuple X) := by
    rw [← slToTuple_aut8, ← slToTuple_inv, hinv]
  exact hnot (hall (slToTuple X) ht hinv_tup)

/-- `sl23Aut7` and `sl23Aut8` lie in distinct conjugacy classes of
`MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))`. -/
theorem not_isConj_sl23Aut7_sl23Aut8 : ¬ IsConj sl23Aut7 sl23Aut8 := by
  rintro ⟨u, hu⟩
  let β : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := u
  have hconj : β * sl23Aut7 * β⁻¹ = sl23Aut8 := by
    change (u : MulAut _) * sl23Aut7 * (u : MulAut _)⁻¹ = sl23Aut8
    rw [hu.eq, mul_inv_cancel_right]
  have hom_eq : genCayleyOmega sl23Aut8 = β '' genCayleyOmega sl23Aut7 := by
    rw [← hconj, genCayleyOmega_conj]
  have himg7 : slToTuple '' genCayleyOmega sl23Aut7 = (omega7TupleFinset : Set MatTuple) := by
    ext t
    simp only [Set.mem_image, Finset.mem_coe, mem_genCayleyOmega_sl23Aut7_iff]
    refine ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ hX, fun ht ↦ ?_⟩
    have hdet : tupleDet t = 1 :=
      (by decide : ∀ s ∈ omega7TupleFinset, tupleDet s = 1) t ht
    refine ⟨⟨ofTuple t, by rw [det_ofTuple, hdet]⟩, ?_, toTuple_ofTuple t⟩
    change toTuple (ofTuple t) ∈ omega7TupleFinset
    rwa [toTuple_ofTuple]
  have himg8 : slToTuple '' genCayleyOmega sl23Aut8 = (omega8TupleFinset : Set MatTuple) := by
    ext t
    simp only [Set.mem_image, Finset.mem_coe, mem_genCayleyOmega_sl23Aut8_iff]
    refine ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ hX, fun ht ↦ ?_⟩
    have hdet : tupleDet t = 1 :=
      (by decide : ∀ s ∈ omega8TupleFinset, tupleDet s = 1) t ht
    refine ⟨⟨ofTuple t, by rw [det_ofTuple, hdet]⟩, ?_, toTuple_ofTuple t⟩
    change toTuple (ofTuple t) ∈ omega8TupleFinset
    rwa [toTuple_ofTuple]
  have hc7 : (genCayleyOmega sl23Aut7).ncard = 6 := by
    rw [← Set.ncard_image_of_injective _ slToTuple_injective, himg7, Set.ncard_coe_finset]
    decide
  have hc8 : (genCayleyOmega sl23Aut8).ncard = 12 := by
    rw [← Set.ncard_image_of_injective _ slToTuple_injective, himg8, Set.ncard_coe_finset]
    decide
  have hcard_eq : (genCayleyOmega sl23Aut8).ncard = (genCayleyOmega sl23Aut7).ncard := by
    rw [hom_eq, Set.ncard_image_of_injective _ β.injective]
  omega

end Aut7AndAut8

/-! ### 4. Exhaustion of Involutory Automorphisms and Non-Existence Theorem -/

section Exhaustion

private def pgl2TupleFinset : Finset MatTuple :=
  Finset.univ.filter fun t ↦ tupleDet t ≠ 0 ∧ (t.1 = 1 ∨ (t.1 = 0 ∧ t.2.1 = 1))

private def sl23Ord4Tuples : Finset MatTuple :=
  sl23Tuples.filter fun x ↦ powTuple x 4 = (1, 0, 0, 1) ∧ powTuple x 2 ≠ (1, 0, 0, 1)

private def sl23Ord3Tuples : Finset MatTuple :=
  sl23Tuples.filter fun y ↦ powTuple y 3 = (1, 0, 0, 1) ∧ y ≠ (1, 0, 0, 1)

private def sl23GenPairTuples : Finset (MatTuple × MatTuple) :=
  (sl23Ord4Tuples ×ˢ sl23Ord3Tuples).filter fun p ↦ powTuple (mulTuple p.1 p.2) 3 = (1, 0, 0, 1)

private def conjPairTuple (p : MatTuple) : MatTuple × MatTuple :=
  (conjTuple p tupleA, conjTuple p tupleB)

private lemma pgl2TupleFinset_image_eq :
    pgl2TupleFinset.image conjPairTuple = sl23GenPairTuples := by
  decide

private lemma aut_tuple_pair_mem
    (α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :
    (slToTuple (α sl23GenA), slToTuple (α sl23GenB)) ∈ sl23GenPairTuples := by
  have hA4 : sl23GenA ^ 4 = 1 :=
    slToTuple_injective (by rw [slToTuple_pow, slToTuple_genA, slToTuple_one]; decide)
  have hA2 : sl23GenA ^ 2 ≠ 1 := fun h ↦
    (by decide : powTuple tupleA 2 ≠ (1, 0, 0, 1))
      (by simpa [slToTuple_pow, slToTuple_genA, slToTuple_one] using congrArg slToTuple h)
  have hB3 : sl23GenB ^ 3 = 1 :=
    slToTuple_injective (by rw [slToTuple_pow, slToTuple_genB, slToTuple_one]; decide)
  have hB1 : sl23GenB ≠ 1 := fun h ↦
    (by decide : tupleB ≠ (1, 0, 0, 1)) (congrArg slToTuple h)
  have hAB3 : (sl23GenA * sl23GenB) ^ 3 = 1 :=
    slToTuple_injective
      (by rw [slToTuple_pow, slToTuple_mul, slToTuple_genA, slToTuple_genB, slToTuple_one]; decide)
  simp only [sl23GenPairTuples, sl23Ord4Tuples, sl23Ord3Tuples, sl23Tuples, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  refine ⟨⟨⟨tupleDet_slToTuple _, ?_, ?_⟩, ⟨tupleDet_slToTuple _, ?_, ?_⟩⟩, ?_⟩
  · rw [← slToTuple_pow, ← map_pow, hA4, map_one, slToTuple_one]
  · intro h
    rw [← slToTuple_pow, ← map_pow, ← slToTuple_one] at h
    exact hA2 (α.injective ((slToTuple_injective h).trans (map_one α).symm))
  · rw [← slToTuple_pow, ← map_pow, hB3, map_one, slToTuple_one]
  · intro h
    rw [← slToTuple_one] at h
    exact hB1 (α.injective ((slToTuple_injective h).trans (map_one α).symm))
  · rw [← slToTuple_mul, ← slToTuple_pow, ← map_mul, ← map_pow, hAB3, map_one, slToTuple_one]

private lemma exists_pgl2Tuple_conjByGL_eq
    (α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :
    ∃ p ∈ pgl2TupleFinset, ∃ hp : tupleDet p ≠ 0, conjByGL (mkGL2OfTuple p hp) = α := by
  have hmem : (slToTuple (α sl23GenA), slToTuple (α sl23GenB)) ∈
      pgl2TupleFinset.image conjPairTuple := by
    rw [pgl2TupleFinset_image_eq]
    exact aut_tuple_pair_mem α
  obtain ⟨p, hp_mem, hEq⟩ := Finset.mem_image.mp hmem
  have hp : tupleDet p ≠ 0 := (Finset.mem_filter.mp hp_mem).2.1
  refine ⟨p, hp_mem, hp, mulAut_sl23_eq_of_gen ?_ ?_⟩
  · exact slToTuple_injective
      ((slToTuple_conjByGL_mkGL2 p hp sl23GenA).trans (congrArg Prod.fst hEq))
  · exact slToTuple_injective
      ((slToTuple_conjByGL_mkGL2 p hp sl23GenB).trans (congrArg Prod.snd hEq))

private def isInvAutTuple (p : MatTuple) : Bool :=
  decide (conjTuple p (conjTuple p tupleA) = tupleA) &&
    decide (conjTuple p (conjTuple p tupleB) = tupleB) &&
    decide ¬(conjTuple p tupleA = tupleA ∧ conjTuple p tupleB = tupleB)

private lemma isInvAutTuple_iff (p : MatTuple) (hp : tupleDet p ≠ 0) :
    isInvAutTuple p = true ↔ IsInvolutory (conjByGL (mkGL2OfTuple p hp)) := by
  let α := conjByGL (mkGL2OfTuple p hp)
  have hA : slToTuple (α sl23GenA) = conjTuple p tupleA :=
    slToTuple_conjByGL_mkGL2 p hp sl23GenA
  have hB : slToTuple (α sl23GenB) = conjTuple p tupleB :=
    slToTuple_conjByGL_mkGL2 p hp sl23GenB
  have hAA : slToTuple (α (α sl23GenA)) = conjTuple p (conjTuple p tupleA) := by
    rw [slToTuple_conjByGL_mkGL2 p hp (α sl23GenA), hA]
  have hBB : slToTuple (α (α sl23GenB)) = conjTuple p (conjTuple p tupleB) := by
    rw [slToTuple_conjByGL_mkGL2 p hp (α sl23GenB), hB]
  simp only [isInvAutTuple, Bool.and_eq_true, decide_eq_true_eq, isInvolutory_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    refine ⟨mulAut_sl23_eq_of_gen (slToTuple_injective (hAA.trans h1))
      (slToTuple_injective (hBB.trans h2)), fun hid ↦ hne ?_⟩
    exact ⟨hA.symm.trans (congrArg slToTuple (DFunLike.congr_fun hid sl23GenA)),
      hB.symm.trans (congrArg slToTuple (DFunLike.congr_fun hid sl23GenB))⟩
  · rintro ⟨hsq, hne⟩
    refine ⟨⟨hAA.symm.trans (congrArg slToTuple (DFunLike.congr_fun hsq sl23GenA)),
      hBB.symm.trans (congrArg slToTuple (DFunLike.congr_fun hsq sl23GenB))⟩, ?_⟩
    rintro ⟨h1, h2⟩
    exact hne (mulAut_sl23_eq_of_gen
      (slToTuple_injective (hA.trans h1)) (slToTuple_injective (hB.trans h2)))

private def sl23InvPairTuples : Finset (MatTuple × MatTuple) :=
  (pgl2TupleFinset.filter fun p ↦ isInvAutTuple p = true).image conjPairTuple

private lemma card_sl23InvPairTuples : sl23InvPairTuples.card = 9 := by
  decide

/-- `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` has exactly `9` involutory automorphisms. -/
theorem natCard_isInvolutory_sl23 :
    Nat.card {α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) // IsInvolutory α} = 9 := by
  let toPair : {α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) // IsInvolutory α} →
      sl23InvPairTuples := fun ⟨α, hα⟩ ↦
    ⟨(slToTuple (α sl23GenA), slToTuple (α sl23GenB)), by
      obtain ⟨p, hp_mem, hp, rfl⟩ := exists_pgl2Tuple_conjByGL_eq α
      refine Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp_mem, (isInvAutTuple_iff p hp).mpr hα⟩, ?_⟩
      exact Prod.ext (slToTuple_conjByGL_mkGL2 p hp sl23GenA).symm
        (slToTuple_conjByGL_mkGL2 p hp sl23GenB).symm⟩
  have hbij : Function.Bijective toPair := by
    refine ⟨fun ⟨α₁, _⟩ ⟨α₂, _⟩ h ↦ ?_, fun ⟨pair, hpair⟩ ↦ ?_⟩
    · have hp_eq := congrArg Subtype.val h
      exact Subtype.ext (mulAut_sl23_eq_of_gen
        (slToTuple_injective (congrArg Prod.fst hp_eq))
        (slToTuple_injective (congrArg Prod.snd hp_eq)))
    · obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hpair
      obtain ⟨hp_mem, hp_inv⟩ := Finset.mem_filter.mp hp_filt
      have hp : tupleDet p ≠ 0 := (Finset.mem_filter.mp hp_mem).2.1
      have hInv : IsInvolutory (conjByGL (mkGL2OfTuple p hp)) :=
        (isInvAutTuple_iff p hp).mp hp_inv
      refine ⟨⟨conjByGL (mkGL2OfTuple p hp), hInv⟩, Subtype.ext ?_⟩
      exact Prod.ext (slToTuple_conjByGL_mkGL2 p hp sl23GenA)
        (slToTuple_conjByGL_mkGL2 p hp sl23GenB)
  rw [Nat.card_congr (Equiv.ofBijective toPair hbij), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_sl23InvPairTuples]

private lemma pgl2_invAut_conj_P7_or_P8 :
    ∀ p ∈ pgl2TupleFinset, isInvAutTuple p = true →
      ∃ q ∈ pgl2TupleFinset,
        (conjPairTuple (conjTuple q tupleP7) = conjPairTuple p) ∨
          (conjPairTuple (conjTuple q tupleP8) = conjPairTuple p) := by
  decide

private lemma mkGL2OfTuple_conj_eq (q r : MatTuple) (hq : tupleDet q ≠ 0) (hr : tupleDet r ≠ 0)
    (hqr : tupleDet (conjTuple q r) ≠ 0) :
    mkGL2OfTuple (conjTuple q r) hqr =
      mkGL2OfTuple q hq * mkGL2OfTuple r hr * (mkGL2OfTuple q hq)⁻¹ := by
  apply Units.ext
  apply toTuple_injective
  change toTuple (ofTuple (conjTuple q r)) =
    toTuple (ofTuple q * ofTuple r * ofTuple (invGLTuple q))
  rw [toTuple_ofTuple, toTuple_mul, toTuple_mul, toTuple_ofTuple, toTuple_ofTuple, toTuple_ofTuple]
  rfl

/-- Every involutory automorphism of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` is conjugate in
`MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))` to `sl23Aut7` or `sl23Aut8`. -/
theorem isConj_sl23Aut7_or_sl23Aut8_of_isInvolutory
    {α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))} (hα : IsInvolutory α) :
    IsConj sl23Aut7 α ∨ IsConj sl23Aut8 α := by
  obtain ⟨p, hp_mem, hp, rfl⟩ := exists_pgl2Tuple_conjByGL_eq α
  have hp_inv : isInvAutTuple p = true := (isInvAutTuple_iff p hp).mpr hα
  obtain ⟨q, hq_mem, hq_cases⟩ := pgl2_invAut_conj_P7_or_P8 p hp_mem hp_inv
  have hq : tupleDet q ≠ 0 := (Finset.mem_filter.mp hq_mem).2.1
  let Q := mkGL2OfTuple q hq
  let u : (MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))ˣ := Units.mkOfMulEqOne
    (conjByGL Q) (conjByGL Q⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
  rcases hq_cases with h7 | h8
  · left
    have hqr : tupleDet (conjTuple q tupleP7) ≠ 0 :=
      (by decide : ∀ s : MatTuple, tupleDet s ≠ 0 → tupleDet (conjTuple s tupleP7) ≠ 0) q hq
    refine ⟨u, ?_⟩
    change conjByGL Q * sl23Aut7 = conjByGL (mkGL2OfTuple p hp) * conjByGL Q
    have hconj : conjByGL Q * sl23Aut7 * (conjByGL Q)⁻¹ = conjByGL (mkGL2OfTuple p hp) := by
      dsimp only [Q, sl23Aut7, sl23MatP7]
      rw [← map_inv, ← map_mul, ← map_mul, ← mkGL2OfTuple_conj_eq q tupleP7 hq (by decide) hqr]
      exact mulAut_sl23_eq_of_gen
        (slToTuple_injective ((slToTuple_conjByGL_mkGL2 _ hqr sl23GenA).trans
          ((congrArg Prod.fst h7).trans (slToTuple_conjByGL_mkGL2 p hp sl23GenA).symm)))
        (slToTuple_injective ((slToTuple_conjByGL_mkGL2 _ hqr sl23GenB).trans
          ((congrArg Prod.snd h7).trans (slToTuple_conjByGL_mkGL2 p hp sl23GenB).symm)))
    rw [← hconj, inv_mul_cancel_right]
  · right
    have hqr : tupleDet (conjTuple q tupleP8) ≠ 0 :=
      (by decide : ∀ s : MatTuple, tupleDet s ≠ 0 → tupleDet (conjTuple s tupleP8) ≠ 0) q hq
    refine ⟨u, ?_⟩
    change conjByGL Q * sl23Aut8 = conjByGL (mkGL2OfTuple p hp) * conjByGL Q
    have hconj : conjByGL Q * sl23Aut8 * (conjByGL Q)⁻¹ = conjByGL (mkGL2OfTuple p hp) := by
      dsimp only [Q, sl23Aut8, sl23MatP8]
      rw [← map_inv, ← map_mul, ← map_mul, ← mkGL2OfTuple_conj_eq q tupleP8 hq (by decide) hqr]
      exact mulAut_sl23_eq_of_gen
        (slToTuple_injective ((slToTuple_conjByGL_mkGL2 _ hqr sl23GenA).trans
          ((congrArg Prod.fst h8).trans (slToTuple_conjByGL_mkGL2 p hp sl23GenA).symm)))
        (slToTuple_injective ((slToTuple_conjByGL_mkGL2 _ hqr sl23GenB).trans
          ((congrArg Prod.snd h8).trans (slToTuple_conjByGL_mkGL2 p hp sl23GenB).symm)))
    rw [← hconj, inv_mul_cancel_right]

/-- Every involutory automorphism `α` of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` satisfies
`genCayleyBigOmega α = ∅`. -/
theorem genCayleyBigOmega_eq_empty_of_isInvolutory_sl23
    {α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))} (hα : IsInvolutory α) :
    genCayleyBigOmega α = ∅ := by
  rcases isConj_sl23Aut7_or_sl23Aut8_of_isInvolutory hα with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hconj : (u : MulAut _) * sl23Aut7 * (u : MulAut _)⁻¹ = α := by
      rw [hu.eq, mul_inv_cancel_right]
    rw [← hconj, genCayleyBigOmega_conj, genCayleyBigOmega_sl23Aut7, Set.image_empty]
  · have hconj : (u : MulAut _) * sl23Aut8 * (u : MulAut _)⁻¹ = α := by
      rw [hu.eq, mul_inv_cancel_right]
    rw [← hconj, genCayleyBigOmega_conj, genCayleyBigOmega_sl23Aut8, Set.image_empty]

/-- There is no cubic generalized Cayley graph on
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
theorem not_exists_cubic_genCayleyGraph_specialLinearGroup_two_zmod_three :
    ¬ ∃ (α : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
      (S : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))),
      IsInvolutory α ∧
        IsGenCayleySet α (S : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) ∧
        (genCayleyGraph α
          (S : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))).IsRegularOfDegree 3 := by
  rintro ⟨α, S, hα, hS, hReg⟩
  have hcard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  have hodd : Odd S.card := by
    rw [hcard]
    exact ⟨1, rfl⟩
  have hΩ : genCayleyBigOmega α = ∅ := genCayleyBigOmega_eq_empty_of_isInvolutory_sl23 hα
  exact not_exists_isGenCayleySet_coe_odd_of_genCayleyBigOmega_eq_empty hΩ ⟨S, hS, hodd⟩

end Exhaustion

end Papers.arxiv_2310_19370

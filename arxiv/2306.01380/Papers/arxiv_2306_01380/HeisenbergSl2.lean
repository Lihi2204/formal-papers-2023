module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emzar Khmaladze, Manuel Ladra, "$q$-crossed
   modules and $q$-capability of Lie algebras", arXiv:2306.01380v2,
   https://arxiv.org/abs/2306.01380v2, DOI: https://doi.org/10.1142/s0219498825501233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2306_01380.QCrossedModule

import PaperLib.Algebra.Lie.Abelianization

/-!
# The Semidirect Product `𝔥₃ ⋊ 𝔰𝔩₂` and the Central Projection of `𝔥₃`

This module constructs two concrete families of Lie algebras over an arbitrary commutative ring
`R`:

1. **The semidirect product `𝔥₃(R) ⋊ 𝔰𝔩₂(R)`**: the special linear Lie algebra
   `LieAlgebra.SpecialLinear.sl (Fin 2) R` acts on the three-dimensional Heisenberg Lie algebra
   `TauCeti.heisenberg R` by Lie derivations via its defining two-dimensional representation on
   the span of `(x, y)` and trivially on the central generator `z = ⁅x, y⁆` (`sl2HeisenbergAct`).
   The trace-zero condition ensures the Leibniz rule over every commutative ring `R`, yielding the
   semidirect sum `heisenbergSemidirectSl2 R`.
   - Over every commutative ring `R`, the center of `heisenbergSemidirectSl2 R` is the rank-one
     submodule spanned by `inl (TauCeti.heisenbergZ R)`
     (`center_heisenbergSemidirectSl2_toSubmodule`), hence nontrivial whenever `R` is nontrivial
     (`center_heisenbergSemidirectSl2_ne_bot`).
   - Whenever `2` is invertible in `R` (in particular over `ℚ`), `heisenbergSemidirectSl2 R` is
     perfect (`derivedSeries_heisenbergSemidirectSl2_one_eq_top`).
   - Whenever `R` is `q`-torsion-free (in particular over `ℚ` for every `0 < q`), its `q`-center
     vanishes (`qCenter_heisenbergSemidirectSl2_eq_bot`), so `heisenbergSemidirectSl2 R` is
     `q`-capable (`isQCapable_heisenbergSemidirectSl2`).
2. **The central projection `𝔥₃(R) → R × R`**: the surjective Lie algebra homomorphism
   `heisenbergCenterProj R` sending a strictly upper triangular `3 × 3` matrix `A` to its two
   superdiagonal entries `(A 0 1, A 1 2)`, whose kernel is precisely
   `LieAlgebra.center R (TauCeti.heisenberg R)` (`ker_heisenbergCenterProj`).

## Main declarations

* `Papers.«arxiv-2306.01380».sl2HeisenbergAct`,
  `Papers.«arxiv-2306.01380».sl2HeisenbergAct_apply`,
  `Papers.«arxiv-2306.01380».sl2HeisenbergAct_apply_heisenbergX`,
  `Papers.«arxiv-2306.01380».sl2HeisenbergAct_apply_heisenbergY`,
  `Papers.«arxiv-2306.01380».sl2HeisenbergAct_apply_heisenbergZ`: action of `sl (Fin 2) R` on
  `TauCeti.heisenberg R` by Lie derivations.
* `Papers.«arxiv-2306.01380».heisenbergSemidirectSl2`: the semidirect sum `𝔥₃(R) ⋊ 𝔰𝔩₂(R)`.
* `Papers.«arxiv-2306.01380».lie_inr_inl_heisenbergSemidirectSl2`: bracket formula between the
  `sl (Fin 2) R` and `TauCeti.heisenberg R` summands.
* `Papers.«arxiv-2306.01380».derivedSeries_heisenbergSemidirectSl2_one_eq_top`,
  `Papers.«arxiv-2306.01380».derivedSeries_heisenbergSemidirectSl2_rat_one_eq_top`: perfectness of
  `heisenbergSemidirectSl2 R` when `IsUnit (2 : R)` and over `ℚ`.
* `Papers.«arxiv-2306.01380».inl_heisenbergZ_mem_center_heisenbergSemidirectSl2`,
  `Papers.«arxiv-2306.01380».inl_heisenbergZ_ne_zero`,
  `Papers.«arxiv-2306.01380».center_heisenbergSemidirectSl2_ne_bot`,
  `Papers.«arxiv-2306.01380».center_heisenbergSemidirectSl2_toSubmodule`: explicit computation and
  nontriviality of the center of `heisenbergSemidirectSl2 R`.
* `Papers.«arxiv-2306.01380».qCenter_heisenbergSemidirectSl2_eq_bot`,
  `Papers.«arxiv-2306.01380».isQCapable_heisenbergSemidirectSl2`,
  `Papers.«arxiv-2306.01380».qCenter_heisenbergSemidirectSl2_rat_eq_bot`,
  `Papers.«arxiv-2306.01380».isQCapable_heisenbergSemidirectSl2_rat`: vanishing of the `q`-center
  and `q`-capability of `heisenbergSemidirectSl2 R` for `q`-torsion-free `R` and over `ℚ` for
  `0 < q`.
* `Papers.«arxiv-2306.01380».heisenbergCenterProj`,
  `Papers.«arxiv-2306.01380».heisenbergCenterProj_apply`,
  `Papers.«arxiv-2306.01380».heisenbergCenterProj_heisenbergX`,
  `Papers.«arxiv-2306.01380».heisenbergCenterProj_heisenbergY`,
  `Papers.«arxiv-2306.01380».heisenbergCenterProj_heisenbergZ`,
  `Papers.«arxiv-2306.01380».heisenbergCenterProj_surjective`,
  `Papers.«arxiv-2306.01380».ker_heisenbergCenterProj`,
  `Papers.«arxiv-2306.01380».heisenbergZ_mem_center_heisenberg`,
  `Papers.«arxiv-2306.01380».isQCentralExtension_heisenbergCenterProj_zero`: the canonical central
  extension `0 → center R (TauCeti.heisenberg R) → TauCeti.heisenberg R → R × R → 0`.

## Source correspondence

Concrete Lie algebra constructions supporting the formalization of Emzar Khmaladze and Manuel
Ladra, *$q$-crossed modules and $q$-capability of Lie algebras* (`arXiv:2306.01380`).
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

/-! ### 1. The derivation action of `𝔰𝔩₂(R)` on `𝔥₃(R)` -/

section Sl2HeisenbergAct

variable (R : Type*) [CommRing R]

/-- The underlying `R`-linear endomorphism of `TauCeti.heisenberg R` induced by a trace-zero
`2 × 2` matrix `A`, acting by left matrix multiplication on `(x, y)` and killing `z`. -/
private def sl2HeisenbergLinearMap (A : SpecialLinear.sl (Fin 2) R) :
    TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R where
  toFun M :=
    (A.val 0 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
      A.val 0 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) • TauCeti.heisenbergX R +
    (A.val 1 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
      A.val 1 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) • TauCeti.heisenbergY R
  map_add' M N := by
    simp only [AddMemClass.coe_add, Matrix.add_apply, mul_add, add_smul]
    abel
  map_smul' r M := by
    simp only [RingHom.id_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, smul_add,
      smul_smul]
    congr 1 <;> congr 1 <;> ring

private lemma sl2HeisenbergLinearMap_apply (A : SpecialLinear.sl (Fin 2) R)
    (M : TauCeti.heisenberg R) :
    sl2HeisenbergLinearMap R A M =
      (A.val 0 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
        A.val 0 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) • TauCeti.heisenbergX R +
      (A.val 1 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
        A.val 1 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) • TauCeti.heisenbergY R :=
  rfl

private lemma coe_sl2HeisenbergLinearMap_zero_one (A : SpecialLinear.sl (Fin 2) R)
    (M : TauCeti.heisenberg R) :
    ((sl2HeisenbergLinearMap R A M : TauCeti.heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 1 =
      A.val 0 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
        A.val 0 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2 := by
  simp [sl2HeisenbergLinearMap]

private lemma coe_sl2HeisenbergLinearMap_one_two (A : SpecialLinear.sl (Fin 2) R)
    (M : TauCeti.heisenberg R) :
    ((sl2HeisenbergLinearMap R A M : TauCeti.heisenberg R) : Matrix (Fin 3) (Fin 3) R) 1 2 =
      A.val 1 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
        A.val 1 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2 := by
  simp [sl2HeisenbergLinearMap]

/-- Each element `A ∈ sl (Fin 2) R` acts on `TauCeti.heisenberg R` as a Lie derivation. -/
private def sl2HeisenbergDeriv (A : SpecialLinear.sl (Fin 2) R) :
    LieDerivation R (TauCeti.heisenberg R) (TauCeti.heisenberg R) where
  toLinearMap := sl2HeisenbergLinearMap R A
  leibniz' M N := by
    have htr : A.val 1 1 = -A.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero A
    have hLHS : sl2HeisenbergLinearMap R A ⁅M, N⁆ = 0 := by
      rw [TauCeti.lie_eq_smul_heisenbergZ M N]
      simp [sl2HeisenbergLinearMap]
    rw [hLHS, TauCeti.lie_eq_smul_heisenbergZ M, TauCeti.lie_eq_smul_heisenbergZ N,
      coe_sl2HeisenbergLinearMap_zero_one, coe_sl2HeisenbergLinearMap_one_two,
      coe_sl2HeisenbergLinearMap_zero_one, coe_sl2HeisenbergLinearMap_one_two, ← sub_smul, htr]
    have hcoeff :
        ((M : Matrix (Fin 3) (Fin 3) R) 0 1 *
            (A.val 1 0 * (N : Matrix (Fin 3) (Fin 3) R) 0 1 +
              -A.val 0 0 * (N : Matrix (Fin 3) (Fin 3) R) 1 2) -
          (A.val 0 0 * (N : Matrix (Fin 3) (Fin 3) R) 0 1 +
            A.val 0 1 * (N : Matrix (Fin 3) (Fin 3) R) 1 2) *
            (M : Matrix (Fin 3) (Fin 3) R) 1 2) -
        ((N : Matrix (Fin 3) (Fin 3) R) 0 1 *
            (A.val 1 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
              -A.val 0 0 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) -
          (A.val 0 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
            A.val 0 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) *
            (N : Matrix (Fin 3) (Fin 3) R) 1 2) = 0 := by
      ring
    rw [hcoeff, zero_smul]

/-- The Lie algebra homomorphism `sl (Fin 2) R →ₗ⁅R⁆ LieDerivation R (heisenberg R) (heisenberg R)`
given by the standard two-dimensional representation of `sl (Fin 2) R` on the span of
`(heisenbergX R, heisenbergY R)` and the trivial action on the center `heisenbergZ R`. -/
def sl2HeisenbergAct :
    SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆
      LieDerivation R (TauCeti.heisenberg R) (TauCeti.heisenberg R) where
  toFun := sl2HeisenbergDeriv R
  map_add' A B := by
    refine LieDerivation.ext fun M ↦ ?_
    change sl2HeisenbergLinearMap R (A + B) M =
      sl2HeisenbergLinearMap R A M + sl2HeisenbergLinearMap R B M
    simp only [sl2HeisenbergLinearMap, LinearMap.coe_mk, AddHom.coe_mk, AddMemClass.coe_add,
      Matrix.add_apply, add_mul, add_smul]
    abel
  map_smul' r A := by
    refine LieDerivation.ext fun M ↦ ?_
    change sl2HeisenbergLinearMap R (r • A) M = r • sl2HeisenbergLinearMap R A M
    simp only [sl2HeisenbergLinearMap, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
      Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
  map_lie' {A B} := by
    refine LieDerivation.ext fun M ↦ ?_
    rw [LieDerivation.lie_apply]
    change sl2HeisenbergLinearMap R ⁅A, B⁆ M =
      sl2HeisenbergLinearMap R A (sl2HeisenbergLinearMap R B M) -
        sl2HeisenbergLinearMap R B (sl2HeisenbergLinearMap R A M)
    have hAB : ⁅A, B⁆.val = A.val * B.val - B.val * A.val := rfl
    rw [sl2HeisenbergLinearMap_apply R ⁅A, B⁆ M,
      sl2HeisenbergLinearMap_apply R A (sl2HeisenbergLinearMap R B M),
      sl2HeisenbergLinearMap_apply R B (sl2HeisenbergLinearMap R A M),
      coe_sl2HeisenbergLinearMap_zero_one, coe_sl2HeisenbergLinearMap_one_two,
      coe_sl2HeisenbergLinearMap_zero_one, coe_sl2HeisenbergLinearMap_one_two, hAB]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rw [add_sub_add_comm (_ • TauCeti.heisenbergX R), ← sub_smul, ← sub_smul]
    congr 1 <;> congr 1 <;> ring

variable {R}

/-- Explicit coordinate formula for `sl2HeisenbergAct`. -/
theorem sl2HeisenbergAct_apply (A : SpecialLinear.sl (Fin 2) R) (M : TauCeti.heisenberg R) :
    sl2HeisenbergAct R A M =
      (A.val 0 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
        A.val 0 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) • TauCeti.heisenbergX R +
      (A.val 1 0 * (M : Matrix (Fin 3) (Fin 3) R) 0 1 +
        A.val 1 1 * (M : Matrix (Fin 3) (Fin 3) R) 1 2) • TauCeti.heisenbergY R := by
  rfl

/-- `sl2HeisenbergAct R A` sends the generator `heisenbergX R` to
`A 0 0 • heisenbergX R + A 1 0 • heisenbergY R`. -/
@[simp, grind =]
theorem sl2HeisenbergAct_apply_heisenbergX (A : SpecialLinear.sl (Fin 2) R) :
    sl2HeisenbergAct R A (TauCeti.heisenbergX R) =
      A.val 0 0 • TauCeti.heisenbergX R + A.val 1 0 • TauCeti.heisenbergY R := by
  rw [sl2HeisenbergAct_apply]
  simp

/-- `sl2HeisenbergAct R A` sends the generator `heisenbergY R` to
`A 0 1 • heisenbergX R + A 1 1 • heisenbergY R`. -/
@[simp, grind =]
theorem sl2HeisenbergAct_apply_heisenbergY (A : SpecialLinear.sl (Fin 2) R) :
    sl2HeisenbergAct R A (TauCeti.heisenbergY R) =
      A.val 0 1 • TauCeti.heisenbergX R + A.val 1 1 • TauCeti.heisenbergY R := by
  rw [sl2HeisenbergAct_apply]
  simp

/-- `sl2HeisenbergAct R A` annihilates the central generator `heisenbergZ R`. -/
@[simp, grind =]
theorem sl2HeisenbergAct_apply_heisenbergZ (A : SpecialLinear.sl (Fin 2) R) :
    sl2HeisenbergAct R A (TauCeti.heisenbergZ R) = 0 := by
  rw [sl2HeisenbergAct_apply]
  simp

end Sl2HeisenbergAct

/-! ### 2. The semidirect product `𝔥₃(R) ⋊ 𝔰𝔩₂(R)` -/

section HeisenbergSemidirectSl2

variable (R : Type*) [CommRing R]

/-- The semidirect product `𝔥₃(R) ⋊ 𝔰𝔩₂(R)` of the three-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg R` and `LieAlgebra.SpecialLinear.sl (Fin 2) R` with respect to
`sl2HeisenbergAct R`. -/
abbrev heisenbergSemidirectSl2 :=
  SemiDirectSum (TauCeti.heisenberg R) (SpecialLinear.sl (Fin 2) R) (sl2HeisenbergAct R)

variable {R} in
/-- The bracket of a right summand `inr A` with a left summand `inl M` in
`heisenbergSemidirectSl2 R` is `inl (sl2HeisenbergAct R A M)`. -/
theorem lie_inr_inl_heisenbergSemidirectSl2 (A : SpecialLinear.sl (Fin 2) R)
    (M : TauCeti.heisenberg R) :
    ⁅SemiDirectSum.inr (sl2HeisenbergAct R) A, SemiDirectSum.inl (sl2HeisenbergAct R) M⁆ =
      SemiDirectSum.inl (sl2HeisenbergAct R) (sl2HeisenbergAct R A M) := by
  ext <;> simp

/-- Every commutator in a Lie algebra belongs to its first derived ideal. -/
private lemma lie_mem_derivedSeries_one {L : Type*} [LieRing L] [LieAlgebra R L] (x y : L) :
    ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- The image of the central generator `heisenbergZ R` lies in the center of
`heisenbergSemidirectSl2 R`. -/
theorem inl_heisenbergZ_mem_center_heisenbergSemidirectSl2 :
    SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergZ R) ∈
      center R (heisenbergSemidirectSl2 R) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro u
  ext <;> simp

/-- Over a nontrivial commutative ring `R`, the central generator `inl (heisenbergZ R)` is nonzero
in `heisenbergSemidirectSl2 R`. -/
theorem inl_heisenbergZ_ne_zero [Nontrivial R] :
    SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergZ R) ≠ 0 := by
  intro h
  have h0 : SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergZ R) =
      SemiDirectSum.inl (sl2HeisenbergAct R) 0 := by
    rwa [map_zero]
  exact TauCeti.heisenbergZ_ne_zero (SemiDirectSum.inl_injective (sl2HeisenbergAct R) h0)

/-- Over a nontrivial commutative ring `R`, the center of `heisenbergSemidirectSl2 R` is
nontrivial. -/
theorem center_heisenbergSemidirectSl2_ne_bot [Nontrivial R] :
    center R (heisenbergSemidirectSl2 R) ≠ ⊥ := by
  intro hbot
  have hmem := inl_heisenbergZ_mem_center_heisenbergSemidirectSl2 R
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact inl_heisenbergZ_ne_zero R hmem

/-- Over every commutative ring `R`, the underlying `R`-submodule of the center of
`heisenbergSemidirectSl2 R` is the rank-one line `R ∙ inl (TauCeti.heisenbergZ R)`. -/
theorem center_heisenbergSemidirectSl2_toSubmodule :
    (center R (heisenbergSemidirectSl2 R)).toSubmodule =
      R ∙ SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergZ R) := by
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hw
    have hx := congrArg SemiDirectSum.left (hw (SemiDirectSum.inl (sl2HeisenbergAct R)
      (TauCeti.heisenbergX R)))
    have hy := congrArg SemiDirectSum.left (hw (SemiDirectSum.inl (sl2HeisenbergAct R)
      (TauCeti.heisenbergY R)))
    simp only [SemiDirectSum.lie_eq_mk, SemiDirectSum.inl_eq_mk, map_zero,
      LieDerivation.zero_apply, add_zero, SemiDirectSum.zero_eq_mk, sub_eq_zero,
      sl2HeisenbergAct_apply_heisenbergX, sl2HeisenbergAct_apply_heisenbergY] at hx hy
    rw [TauCeti.lie_eq_smul_heisenbergZ] at hx hy
    have entry : ∀ (i j : Fin 3) {M N : TauCeti.heisenberg R}, M = N →
        (M : Matrix (Fin 3) (Fin 3) R) i j = (N : Matrix (Fin 3) (Fin 3) R) i j :=
      fun i j _ _ h ↦ congrArg (fun P : TauCeti.heisenberg R ↦ (P : Matrix (Fin 3) (Fin 3) R) i j) h
    have hA00 : w.right.val 0 0 = 0 := by simpa using (entry 0 1 hx).symm
    have hA10 : w.right.val 1 0 = 0 := by simpa using (entry 1 2 hx).symm
    have hM12 : (w.left : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := by simpa using entry 0 2 hx
    have hA01 : w.right.val 0 1 = 0 := by simpa using (entry 0 1 hy).symm
    have hA11 : w.right.val 1 1 = 0 := by simpa using (entry 1 2 hy).symm
    have hM01 : (w.left : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by simpa using entry 0 2 hy
    have hA : w.right = 0 := by
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA10, hA11]
    have hM : w.left = (w.left : Matrix (Fin 3) (Fin 3) R) 0 2 • TauCeti.heisenbergZ R := by
      rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ w.left, hM01, hM12]
      simp
    rw [Submodule.mem_span_singleton]
    refine ⟨(w.left : Matrix (Fin 3) (Fin 3) R) 0 2, ?_⟩
    refine SemiDirectSum.ext ?_ ?_
    · simp only [SemiDirectSum.smul_eq_mk, SemiDirectSum.inl_eq_mk]
      exact hM.symm
    · simp [hA]
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule]
    exact inl_heisenbergZ_mem_center_heisenbergSemidirectSl2 R

variable {R}

/-- When `2` is a unit in `R`, the semidirect product `heisenbergSemidirectSl2 R` is perfect:
`derivedSeries R (heisenbergSemidirectSl2 R) 1 = ⊤`. -/
theorem derivedSeries_heisenbergSemidirectSl2_one_eq_top (h2 : IsUnit (2 : R)) :
    derivedSeries R (heisenbergSemidirectSl2 R) 1 = ⊤ := by
  let h : SpecialLinear.sl (Fin 2) R := SpecialLinear.singleSubSingle 0 1 (1 : R)
  have hhx : sl2HeisenbergAct R h (TauCeti.heisenbergX R) = TauCeti.heisenbergX R := by
    rw [sl2HeisenbergAct_apply_heisenbergX]
    simp [h]
  have hhy : sl2HeisenbergAct R h (TauCeti.heisenbergY R) = -TauCeti.heisenbergY R := by
    rw [sl2HeisenbergAct_apply_heisenbergY]
    simp [h]
  have hx : SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergX R) ∈
      derivedSeries R (heisenbergSemidirectSl2 R) 1 := by
    rw [← hhx, ← lie_inr_inl_heisenbergSemidirectSl2]
    exact lie_mem_derivedSeries_one R _ _
  have hy : SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergY R) ∈
      derivedSeries R (heisenbergSemidirectSl2 R) 1 := by
    have hneg : -(SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergY R)) ∈
        derivedSeries R (heisenbergSemidirectSl2 R) 1 := by
      rw [← map_neg, ← hhy, ← lie_inr_inl_heisenbergSemidirectSl2]
      exact lie_mem_derivedSeries_one R _ _
    simpa using (derivedSeries R (heisenbergSemidirectSl2 R) 1).neg_mem hneg
  have hz : SemiDirectSum.inl (sl2HeisenbergAct R) (TauCeti.heisenbergZ R) ∈
      derivedSeries R (heisenbergSemidirectSl2 R) 1 := by
    rw [← TauCeti.lie_heisenbergX_heisenbergY, LieHom.map_lie]
    exact lie_mem_derivedSeries_one R _ _
  have hinl : ∀ M : TauCeti.heisenberg R,
      SemiDirectSum.inl (sl2HeisenbergAct R) M ∈
        derivedSeries R (heisenbergSemidirectSl2 R) 1 := by
    intro M
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ M, map_add, map_add,
      map_smul, map_smul, map_smul]
    exact (derivedSeries R (heisenbergSemidirectSl2 R) 1).add_mem
      ((derivedSeries R (heisenbergSemidirectSl2 R) 1).add_mem
        ((derivedSeries R (heisenbergSemidirectSl2 R) 1).smul_mem _ hx)
        ((derivedSeries R (heisenbergSemidirectSl2 R) 1).smul_mem _ hy))
      ((derivedSeries R (heisenbergSemidirectSl2 R) 1).smul_mem _ hz)
  have hinr : ∀ A : SpecialLinear.sl (Fin 2) R,
      SemiDirectSum.inr (sl2HeisenbergAct R) A ∈
        derivedSeries R (heisenbergSemidirectSl2 R) 1 := by
    intro A
    have hA : A ∈ Submodule.span R
        {⁅X, Y⁆ | (X : SpecialLinear.sl (Fin 2) R) (Y : SpecialLinear.sl (Fin 2) R)} := by
      rw [← coe_derivedSeries_one_eq, LieIdeal.toLieSubalgebra_toSubmodule,
        SpecialLinear.derivedSeries_sl_fin_two_eq_top h2]
      exact LieSubmodule.mem_top A
    induction hA using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨X, Y, rfl⟩ := hB
      rw [LieHom.map_lie]
      exact lie_mem_derivedSeries_one R _ _
    | zero =>
      rw [map_zero]
      exact (derivedSeries R (heisenbergSemidirectSl2 R) 1).zero_mem
    | add B₁ B₂ _ _ hB₁ hB₂ =>
      rw [map_add]
      exact (derivedSeries R (heisenbergSemidirectSl2 R) 1).add_mem hB₁ hB₂
    | smul r B _ hB =>
      rw [map_smul]
      exact (derivedSeries R (heisenbergSemidirectSl2 R) 1).smul_mem r hB
  refine eq_top_iff.mpr fun w _ ↦ ?_
  have hw : w = SemiDirectSum.inl (sl2HeisenbergAct R) w.left +
      SemiDirectSum.inr (sl2HeisenbergAct R) w.right := by
    ext <;> simp
  rw [hw]
  exact (derivedSeries R (heisenbergSemidirectSl2 R) 1).add_mem (hinl w.left) (hinr w.right)

/-- When `R` is `q`-torsion-free, the `q`-center of `heisenbergSemidirectSl2 R` is trivial. -/
theorem qCenter_heisenbergSemidirectSl2_eq_bot {q : ℕ} (hR : IsQTorsionFree R q) :
    qCenter R q (heisenbergSemidirectSl2 R) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro w hw
  obtain ⟨hwZ, hwq⟩ := (mem_qCenter_iff_mem_center R q _).mp hw
  have hwZ' : w ∈ (center R (heisenbergSemidirectSl2 R)).toSubmodule := hwZ
  rw [center_heisenbergSemidirectSl2_toSubmodule, Submodule.mem_span_singleton] at hwZ'
  obtain ⟨c, rfl⟩ := hwZ'
  have hqc : q • c = 0 := by
    have hq := congrArg (SemiDirectSum.projl (sl2HeisenbergAct R)) hwq
    rw [map_nsmul, map_smul, SemiDirectSum.projl_inl_apply, map_zero, ← smul_assoc] at hq
    exact TauCeti.smul_heisenbergZ_eq_zero_iff.mp hq
  have hc : c = 0 := (isQTorsionFree_iff R q).mp hR c hqc
  simp [hc]

/-- When `R` is `q`-torsion-free, `heisenbergSemidirectSl2 R` is `q`-capable. -/
theorem isQCapable_heisenbergSemidirectSl2 {q : ℕ} (hR : IsQTorsionFree R q) :
    IsQCapable R q (heisenbergSemidirectSl2 R) :=
  isQCapable_of_qCenter_eq_bot (qCenter_heisenbergSemidirectSl2_eq_bot hR)

/-- Over `ℚ`, the semidirect product `heisenbergSemidirectSl2 ℚ` is perfect. -/
theorem derivedSeries_heisenbergSemidirectSl2_rat_one_eq_top :
    derivedSeries ℚ (heisenbergSemidirectSl2 ℚ) 1 = ⊤ :=
  derivedSeries_heisenbergSemidirectSl2_one_eq_top (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Over `ℚ`, the `q`-center of `heisenbergSemidirectSl2 ℚ` is trivial for every `0 < q`. -/
theorem qCenter_heisenbergSemidirectSl2_rat_eq_bot {q : ℕ} (hq : 0 < q) :
    qCenter ℚ q (heisenbergSemidirectSl2 ℚ) = ⊥ :=
  qCenter_heisenbergSemidirectSl2_eq_bot (isQTorsionFree_rat hq)

/-- Over `ℚ`, `heisenbergSemidirectSl2 ℚ` is `q`-capable for every `0 < q`. -/
theorem isQCapable_heisenbergSemidirectSl2_rat {q : ℕ} (hq : 0 < q) :
    IsQCapable ℚ q (heisenbergSemidirectSl2 ℚ) :=
  isQCapable_heisenbergSemidirectSl2 (isQTorsionFree_rat hq)

end HeisenbergSemidirectSl2

/-! ### 3. The central projection `𝔥₃(R) → R × R` -/

section HeisenbergCenterProj

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

/-- The canonical projection `TauCeti.heisenberg R →ₗ⁅R⁆ R × R` sending a strictly upper
triangular `3 × 3` matrix `A` to its two superdiagonal entries `(A 0 1, A 1 2)`. -/
def heisenbergCenterProj : TauCeti.heisenberg R →ₗ⁅R⁆ R × R where
  toFun A := ((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' {A B} := by
    rw [TauCeti.lie_eq_smul_heisenbergZ, trivial_lie_zero]
    ext <;> simp

variable {R}

/-- Coordinate formula for `heisenbergCenterProj`. -/
@[simp, grind =]
theorem heisenbergCenterProj_apply (A : TauCeti.heisenberg R) :
    heisenbergCenterProj R A =
      ((A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2) := by
  rfl

variable (R)

/-- `heisenbergCenterProj R` sends `heisenbergX R` to `(1, 0)`. -/
theorem heisenbergCenterProj_heisenbergX :
    heisenbergCenterProj R (TauCeti.heisenbergX R) = (1, 0) := by
  simp

/-- `heisenbergCenterProj R` sends `heisenbergY R` to `(0, 1)`. -/
theorem heisenbergCenterProj_heisenbergY :
    heisenbergCenterProj R (TauCeti.heisenbergY R) = (0, 1) := by
  simp

/-- `heisenbergCenterProj R` sends `heisenbergZ R` to `(0, 0)`. -/
theorem heisenbergCenterProj_heisenbergZ :
    heisenbergCenterProj R (TauCeti.heisenbergZ R) = (0, 0) := by
  simp

/-- The central projection `heisenbergCenterProj R : TauCeti.heisenberg R →ₗ⁅R⁆ R × R` is
surjective. -/
theorem heisenbergCenterProj_surjective : Function.Surjective (heisenbergCenterProj R) := by
  rintro ⟨a, b⟩
  refine ⟨a • TauCeti.heisenbergX R + b • TauCeti.heisenbergY R, ?_⟩
  ext <;> simp

/-- The central generator `TauCeti.heisenbergZ R` lies in the center of `TauCeti.heisenberg R`. -/
theorem heisenbergZ_mem_center_heisenberg :
    TauCeti.heisenbergZ R ∈ center R (TauCeti.heisenberg R) := by
  rw [← TauCeti.lie_heisenbergX_heisenbergY]
  exact TauCeti.lie_mem_center_heisenberg _ _

/-- The kernel of `heisenbergCenterProj R` equals `center R (TauCeti.heisenberg R)`. -/
theorem ker_heisenbergCenterProj :
    (heisenbergCenterProj R).ker = center R (TauCeti.heisenberg R) := by
  ext A
  rw [LieHom.mem_ker, heisenbergCenterProj_apply, Prod.mk_eq_zero,
    ← LieSubmodule.mem_toSubmodule, TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h01, h12⟩
    refine ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 2, ?_⟩
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A, h01, h12]
    simp
  · rintro ⟨c, rfl⟩
    simp

/-- `heisenbergCenterProj R` is a `0`-central extension (i.e. a central extension). -/
theorem isQCentralExtension_heisenbergCenterProj_zero :
    IsQCentralExtension 0 (heisenbergCenterProj R) := by
  rw [isQCentralExtension_iff, qCenter_zero, ker_heisenbergCenterProj]
  exact ⟨heisenbergCenterProj_surjective R, le_rfl⟩

end HeisenbergCenterProj

end Papers.arxiv_2306_01380

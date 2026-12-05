module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import Papers.arxiv_2301_06106.Defs

import Mathlib.Algebra.Quaternion
import Papers.arxiv_2301_06106.DivisionRing
import Papers.arxiv_2301_06106.MainTheorem
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Torsion-Plus-Square-Zero Decomposition over Division Rings

Formalization of Remark 3.15 (`main.tex:807-809`), extending Theorem 3.14 to nilpotent matrices
over arbitrary (possibly noncommutative) division rings `D`, together with the general necessary
division-ring rank bound `n ≤ k * A.divRingRank` for `A = U + N` with `U` invertible and
`N ^ k = 0`. All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.card_le_mul_divRingRank_of_isUnit_add_pow_eq_zero`: over any division
  ring `D`, if `A = U + N` with `U` a unit and `N ^ k = 0` (`1 ≤ k`), then
  `n ≤ k * A.divRingRank`.
* `Papers.arxiv_2301_06106.isTorsionNilpotentDecomp_two_iff_of_isNilpotent_divisionRing`:
  Remark 3.15 (`main.tex:807-809`): a nilpotent matrix `A : Matrix (Fin n) (Fin n) D` over any
  division ring `D` decomposes as `T + N` with `IsOfFinOrder T` and `N ^ 2 = 0` iff
  `n ≤ 2 * A.divRingRank`.
* `Papers.arxiv_2301_06106.quaternion_nilpotent_decomp_witness`: non-vacuity witness over the
  noncommutative rational Hamilton quaternions `ℍ[ℚ]`.

## Source correspondence

* Section 3, Remark 3.15 (`main.tex:807-809`):
  `isTorsionNilpotentDecomp_two_iff_of_isNilpotent_divisionRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open Module Submodule
open scoped Matrix Quaternion

section DivisionRingRankBound

private def piOpEquivMain (n D : Type*) [Semiring D] : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    ext i
    change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

private lemma finite_pi_op_main (n D : Type*) [Finite n] [DivisionRing D] :
    Module.Finite Dᵐᵒᵖ (n → D) :=
  Module.Finite.equiv (piOpEquivMain n D).symm

private lemma finrank_pi_op_main (n D : Type*) [Fintype n] [DivisionRing D] :
    Module.finrank Dᵐᵒᵖ (n → D) = Fintype.card n :=
  (piOpEquivMain n D).finrank_eq.trans (Module.finrank_pi Dᵐᵒᵖ)

private lemma rightMulVecLin_pow_main {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (A : Matrix m m R) (k : ℕ) :
    (A ^ k).rightMulVecLin = A.rightMulVecLin ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.rightMulVecLin_one]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.rightMulVecLin_mul, ih]
    rfl

/-- Subadditivity of kernel dimensions for powers of an endomorphism of a finite-dimensional
vector space over a division ring. -/
private lemma finrank_ker_pow_le_mul {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (j : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ j)) ≤ j * Module.finrank K (LinearMap.ker f) := by
  induction j with
  | zero =>
    rw [pow_zero, zero_mul]
    have hker : LinearMap.ker (1 : Module.End K V) = ⊥ := LinearMap.ker_id
    rw [hker, finrank_bot]
  | succ j ih =>
    let g : LinearMap.ker (f ^ (j + 1)) →ₗ[K] V := f.domRestrict (LinearMap.ker (f ^ (j + 1)))
    have hrange : LinearMap.range g ≤ LinearMap.ker (f ^ j) := by
      rintro y ⟨⟨x, hx⟩, rfl⟩
      rw [LinearMap.mem_ker] at hx ⊢
      change (f ^ j) (f x) = 0
      rwa [← _root_.mul_apply_eq_comp, ← pow_succ]
    have hker_le : Module.finrank K (LinearMap.ker g) ≤ Module.finrank K (LinearMap.ker f) := by
      let incl : LinearMap.ker g →ₗ[K] LinearMap.ker f :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective incl := fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ z.1) hxy))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hrg_le : Module.finrank K (LinearMap.range g) ≤
        Module.finrank K (LinearMap.ker (f ^ j)) :=
      Submodule.finrank_mono hrange
    have hdim := g.finrank_range_add_finrank_ker
    have hstep : (j + 1) * Module.finrank K (LinearMap.ker f) =
        j * Module.finrank K (LinearMap.ker f) + Module.finrank K (LinearMap.ker f) := by
      ring
    omega

/-- Necessary rank bound over an arbitrary division ring `D`: if `A = U + N` with `U` invertible
and `N ^ k = 0`, then `n ≤ k * A.divRingRank`. -/
theorem card_le_mul_divRingRank_of_isUnit_add_pow_eq_zero {n k : ℕ} {D : Type*} [DivisionRing D]
    {A U N : Matrix (Fin n) (Fin n) D} (hU : IsUnit U) (hN : N ^ k = 0)
    (hA : A = U + N) :
    n ≤ k * A.divRingRank := by
  have _ : Module.Finite Dᵐᵒᵖ (Fin n → D) := finite_pi_op_main (Fin n) D
  have hU_rank : U.divRingRank = n := by
    simpa using (Matrix.isUnit_iff_divRingRank_eq U).mp hU
  have hsub : U.rightColSpace ≤ A.rightColSpace ⊔ N.rightColSpace := by
    rintro v ⟨x, rfl⟩
    have hUeq : U = A - N := eq_sub_of_add_eq hA.symm
    have hvec : U.rightMulVecLin x = A.rightMulVecLin x + N.rightMulVecLin (-x) := by
      rw [hUeq, Matrix.rightMulVecLin_sub, LinearMap.sub_apply, sub_eq_add_neg, map_neg]
    rw [hvec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨-x, rfl⟩)
  let Ssup : Submodule Dᵐᵒᵖ (Fin n → D) := A.rightColSpace ⊔ N.rightColSpace
  have hsup_le : Module.finrank Dᵐᵒᵖ Ssup ≤ A.divRingRank + N.divRingRank := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A.rightColSpace N.rightColSpace
    change Module.finrank Dᵐᵒᵖ Ssup +
        Module.finrank Dᵐᵒᵖ (↥(A.rightColSpace ⊓ N.rightColSpace)) =
      A.divRingRank + N.divRingRank at h
    omega
  have hadd : n ≤ A.divRingRank + N.divRingRank := by
    have hmono : U.divRingRank ≤ Module.finrank Dᵐᵒᵖ Ssup := Submodule.finrank_mono hsub
    omega
  have hker_top : LinearMap.ker (N.rightMulVecLin ^ k) = ⊤ := by
    rw [← rightMulVecLin_pow_main, hN, Matrix.rightMulVecLin_zero, LinearMap.ker_zero]
  have hker_bound : n ≤ k * Module.finrank Dᵐᵒᵖ (LinearMap.ker N.rightMulVecLin) := by
    have hpow := finrank_ker_pow_le_mul N.rightMulVecLin k
    rw [hker_top, finrank_top, finrank_pi_op_main, Fintype.card_fin] at hpow
    exact hpow
  have hrn : Module.finrank Dᵐᵒᵖ (LinearMap.ker N.rightMulVecLin) + N.divRingRank = n := by
    simpa using Matrix.finrank_ker_rightMulVecLin_add_divRingRank N
  nlinarith

end DivisionRingRankBound

section DivisionRingMainTheorem

/-- **Remark 3.15** (`main.tex:807-809`): Theorem 3.14 extends verbatim to arbitrary (possibly
noncommutative) division rings `D`. Any nilpotent matrix `A : Matrix (Fin n) (Fin n) D` can be
written as the sum of a torsion matrix and a square-zero matrix if and only if
`n ≤ 2 * A.divRingRank`. -/
theorem isTorsionNilpotentDecomp_two_iff_of_isNilpotent_divisionRing {n : ℕ} {D : Type*}
    [DivisionRing D] {A : Matrix (Fin n) (Fin n) D} (hA : IsNilpotent A) :
    IsTorsionNilpotentDecomp A 2 ↔ n ≤ 2 * A.divRingRank := by
  constructor
  · rintro ⟨T, N, hT, hN2, hsum⟩
    exact card_le_mul_divRingRank_of_isUnit_add_pow_eq_zero hT.isUnit hN2 hsum
  · intro hrank
    obtain ⟨p, r, hsum, hr_pos, hsim, hdivRank⟩ :=
      exists_isSimilar_sigmaBlockDiag_singleJordanZero_of_divisionRing A hA
    rw [hdivRank] at hrank
    exact isTorsionNilpotentDecomp_of_isSimilar hsim
      (decomp_sigmaBlockDiag_singleJordanZero_of_rank_bound r hsum hr_pos hrank)

/-- Non-vacuity witness over the noncommutative division ring of rational Hamilton quaternions
`ℍ[ℚ]`: the `3 × 3` nilpotent Jordan block `singleJordanAndZeros 3 0` satisfies the hypotheses
of Remark 3.15 and decomposes as a torsion matrix plus a square-zero matrix. -/
theorem quaternion_nilpotent_decomp_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℍ[ℚ],
      IsNilpotent A ∧ 3 ≤ 2 * A.divRingRank ∧ IsTorsionNilpotentDecomp A 2 := by
  refine ⟨singleJordanAndZeros 3 0, isNilpotent_singleJordanAndZeros 3 0, ?_, ?_⟩
  · have hdecomp : IsTorsionNilpotentDecomp (singleJordanAndZeros (R := ℍ[ℚ]) 3 0) 2 :=
      decomp_singleJordanAndZeros (by omega)
    exact (isTorsionNilpotentDecomp_two_iff_of_isNilpotent_divisionRing
      (isNilpotent_singleJordanAndZeros 3 0)).mp hdecomp
  · exact decomp_singleJordanAndZeros (by omega)

end DivisionRingMainTheorem

end Papers.arxiv_2301_06106

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarl G. Taxerås Flaten, "Formalising Yoneda
   Ext in Univalent Foundations", arXiv:2302.12678 (v1), https://arxiv.org/abs/2302.12678v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2302_12678.BaerSum
public import Papers.arxiv_2302_12678.LongExactSequence
public import Papers.arxiv_2302_12678.PullbackFibreSeq

/-!
# Additive Cyclic `Ext¹` Isomorphism and Intended-Domain Benchmark Computations

This module upgrades the bijection `ext1ZModEquiv` for `Ext1 (ℤ/n) A` to an additive group
isomorphism `Ext1 (AddCommGrpCat.of (ZMod n)) A ≃+ (A ⧸ (zsmulHom (n : ℤ) A).range)` under the Baer
sum, specializes it to `Ext1 (ℤ/n) ℤ ≃+ ℤ/n`, and verifies non-triviality and non-vacuity of the
main theorems on the concrete extensions `intTwoSES` and `zmodFourSES` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12678.intModZsmulEquivZMod`: canonical additive group isomorphism
  `(ℤ ⧸ nℤ) ≃+ ZMod n`.
* `Papers.arxiv_2302_12678.ext1ZModIntAddEquiv`: concrete isomorphism
  `Ext1 (AddCommGrpCat.of (ZMod n)) (AddCommGrpCat.of ℤ) ≃+ ZMod n` for `[NeZero n]`.
* `Papers.arxiv_2302_12678.ext1_zmodTwo_nontrivial`,
  `Papers.arxiv_2302_12678.zmodFourSES_isFibreSequence`,
  `Papers.arxiv_2302_12678.zmodFourSESULift_isFibreSequence`,
  `Papers.arxiv_2302_12678.intTwoSES_les_exact`, and
  `Papers.arxiv_2302_12678.intTwoSES_ulift_les_exact`: intended-domain non-triviality and concrete
  instantiation of the main theorems.

## Source correspondence

* `yext.tex` (`cor:ext-cyclic`, `thm:pullback-fibre-sequence`, `prop:six-term`, `thm:les`):
  additive group isomorphism `Ext1(ℤ/n, A) ≅ A / nA` and concrete non-trivial extensions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

section CyclicAdditiveIso

/-- Canonical additive group isomorphism `(ℤ ⧸ nℤ) ≃+ ZMod n`. -/
noncomputable def intModZsmulEquivZMod (n : ℕ) :
    ((AddCommGrpCat.of ℤ) ⧸ (zsmulHom (n : ℤ) (AddCommGrpCat.of ℤ)).range) ≃+ ZMod n :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift (zsmulHom (n : ℤ) (AddCommGrpCat.of ℤ)).range
      (Int.castAddHom (ZMod n)) (by
        rintro _ ⟨m, rfl⟩
        rw [AddMonoidHom.mem_ker]
        change (((n : ℤ) * m : ℤ) : ZMod n) = 0
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]))
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
      obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hk0 : (k : ZMod n) = 0 := hq
      obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp hk0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨m, rfl⟩,
     fun z ↦ by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := n) z
      exact ⟨QuotientAddGroup.mk k, rfl⟩⟩

/-- Concrete computation `Ext¹(ℤ/n, ℤ) ≃+ ℤ/n` for every positive integer `n`. -/
noncomputable def ext1ZModIntAddEquiv (n : ℕ) [NeZero n] :
    Ext1 (AddCommGrpCat.of (ZMod n)) (AddCommGrpCat.of ℤ) ≃+ ZMod n :=
  (ext1ZModAddEquiv n (AddCommGrpCat.of ℤ)).trans (intModZsmulEquivZMod n)

end CyclicAdditiveIso

section NonVacuityBenchmarks

universe u

/-- The extension `zmodFourSES` (`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`) defines a nonzero element of
`Ext1 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))`. -/
theorem ext1_mk_zmodFourSES_ne_zero :
    Ext1.mk zmodFourSES ≠ (0 : Ext1 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))) := by
  intro h
  exact not_splits_zmodFourSES ((Ext1.mk_eq_pt_iff_splits zmodFourSES).mp h)

/-- `Ext1 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))` is nontrivial. -/
theorem ext1_zmodTwo_nontrivial :
    Nontrivial (Ext1 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))) :=
  ⟨⟨Ext1.mk zmodFourSES, 0, ext1_mk_zmodFourSES_ne_zero⟩⟩

/-- Concrete instantiation of the pullback fibre sequence on `zmodFourSES`. -/
theorem zmodFourSES_isFibreSequence (G : AddCommGrpCat.{0}) :
    IsFibreSequence (pullbackPointedFunctor zmodFourSES.projection G)
      (pullbackPointedFunctor zmodFourSES.inclusion G) :=
  pullback_isFibreSequence zmodFourSES G

/-- Universe-polymorphic instantiation of the pullback fibre sequence on `zmodFourSESULift`. -/
theorem zmodFourSESULift_isFibreSequence (G : AddCommGrpCat.{u}) :
    IsFibreSequence (pullbackPointedFunctor zmodFourSESULift.{u}.projection G)
      (pullbackPointedFunctor zmodFourSESULift.{u}.inclusion G) :=
  pullback_isFibreSequence zmodFourSESULift.{u} G

/-- Concrete instantiation of the contravariant long exact sequence on `intTwoSES` at any
degree `n : ℕ`. -/
theorem intTwoSES_les_exact (G : AddCommGrpCat.{0}) (n : ℕ) (x : ExtN n (AddCommGrpCat.of ℤ) G) :
    spliceExtN x (Ext1.mk intTwoSES) = ExtN.pt (n + 1) (AddCommGrpCat.of (ZMod 2)) G ↔
      ∃ y : ExtN n (AddCommGrpCat.of ℤ) G, pullbackExtN intTwoSES.inclusion y = x :=
  les_exact_at_connecting intTwoSES G n x

/-- Universe-polymorphic instantiation of the contravariant long exact sequence on
`intTwoSES.ulift` at any degree `n : ℕ`. -/
theorem intTwoSES_ulift_les_exact (G : AddCommGrpCat.{u}) (n : ℕ)
    (x : ExtN n (AddCommGrpCat.of (ULift.{u} ℤ)) G) :
    spliceExtN x (Ext1.mk intTwoSES.ulift.{0, u}) =
        ExtN.pt (n + 1) (AddCommGrpCat.of (ULift.{u} (ZMod 2))) G ↔
      ∃ y : ExtN n (AddCommGrpCat.of (ULift.{u} ℤ)) G,
        pullbackExtN intTwoSES.ulift.{0, u}.inclusion y = x :=
  les_exact_at_connecting intTwoSES.ulift.{0, u} G n x

end NonVacuityBenchmarks

end Papers.arxiv_2302_12678

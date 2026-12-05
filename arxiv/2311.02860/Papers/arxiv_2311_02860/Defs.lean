module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.Filtration.HilbertSamuel

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Graded Hilbert Functions, Hilbert Series, Hilbert Coefficients, and Quadratic Ideals

Foundational definitions and structural lemmas for graded Artinian quotients and quadratic ideals
of multivariate polynomial rings `MvPolynomial (Fin n) k` under standard Lean axioms, formalizing
Section 1 (and shared graded Hilbert series and tail infrastructure for Sections 2 and 3) of Ralf
Fröberg, *Hilbert coefficients of quadratic algebras* (`arXiv:2311.02860v1`).

Over a field `k` and variable count `n : ℕ`, this module introduces the graded Hilbert function,
integer-indexed Hilbert function, Hilbert series polynomial, high-degree Hilbert series tail `H_s`
of powers `I ^ s`, Hilbert–Samuel coefficients `e_i(I)` and multiplicity `e_0(I)`, Samuel's
polynomial length formula, and quadratic ideals together with Fröberg's nonnegativity conjecture
predicates.

## Main declarations

* `Papers.«arxiv-2311.02860».isHomogeneous_ideal_pow`: homogeneity of powers `I ^ s` of a
  homogeneous ideal.
* `Papers.«arxiv-2311.02860».quotientHilbertFun`,
  `Papers.«arxiv-2311.02860».quotientHilbertFunInt`,
  `Papers.«arxiv-2311.02860».eq_of_le_of_quotientHilbertFun_eq`: degree-`i` graded Hilbert function
  of `MvPolynomial (Fin n) k ⧸ J`, integer-degree extension, antitonicity, and ideal equality
  criterion.
* `Papers.«arxiv-2311.02860».hilbertSeriesPoly`,
  `Papers.«arxiv-2311.02860».coeff_hilbertSeriesPoly`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_eq_iff`,
  `Papers.«arxiv-2311.02860».eval_one_hilbertSeriesPoly`,
  `Papers.«arxiv-2311.02860».eval_one_hilbertSeriesPoly_eq_length`: Hilbert series polynomial of a
  graded Artinian quotient and evaluation at `1` recovering `k`-dimension and module length.
* `Papers.«arxiv-2311.02860».hilbertSeriesTail`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_eq_iff`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_pow_of_le_idealOfVars_sq`,
  `Papers.«arxiv-2311.02860».finrank_quotient_pow_eq_choose_add_eval_one_tail`: high-degree tail
  `H_s` of the Hilbert series of `MvPolynomial (Fin n) k ⧸ I ^ s` in degrees `≥ 2 * s` and
  colength decomposition when `I ≤ idealOfVars (Fin n) k ^ 2`.
* `Papers.«arxiv-2311.02860».idealHilbertCoeff`,
  `Papers.«arxiv-2311.02860».idealMultiplicity`,
  `Papers.«arxiv-2311.02860».samuel_length_pow_eq_hilbertCoeff_sum`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_eq_of_eventually_finrank_eq`: Hilbert coefficients
  `e_i(I)` and multiplicity `e_0(I)` of a graded Artinian ideal.
* `Papers.«arxiv-2311.02860».IsQuadraticIdeal`,
  `Papers.«arxiv-2311.02860».QuadraticHilbertCoeffNonnegFor`,
  `Papers.«arxiv-2311.02860».QuadraticHilbertCoeffNonnegConjecture`: quadratic ideals generated in
  degree `2` and nonnegativity predicates for Hilbert coefficients of Artinian quadratic algebras.

## Source correspondence

* `arXiv:2311.02860v1`, Section 1 (Introduction, lines 49–68): `quotientHilbertFun`,
  `hilbertSeriesPoly`, `eval_one_hilbertSeriesPoly_eq_length`, `idealHilbertCoeff`,
  `idealMultiplicity`, `samuel_length_pow_eq_hilbertCoeff_sum`, `IsQuadraticIdeal`,
  `QuadraticHilbertCoeffNonnegFor`, `QuadraticHilbertCoeffNonnegConjecture` (Conjecture 1,
  lines 66–68).
* `arXiv:2311.02860v1`, Section 2 (lines 108–112) and Section 3 (line 256):
  `quotientHilbertFunInt`, `hilbertSeriesTail`,
  `finrank_quotient_pow_eq_choose_add_eval_one_tail`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Graded Hilbert function and Hilbert series polynomial -/

section HilbertFunctionAndSeries

/-- Every power `I ^ s` of a homogeneous ideal `I` in `MvPolynomial σ R` is homogeneous. -/
theorem isHomogeneous_ideal_pow {σ R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) :
    ∀ s : ℕ, (I ^ s).IsHomogeneous (homogeneousSubmodule σ R)
  | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top _
  | s + 1 => pow_succ I s ▸ (isHomogeneous_ideal_pow hI s).mul hI

private noncomputable def homPieceInter {k : Type*} [Field k] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    Submodule k (homogeneousSubmodule (Fin n) k i) :=
  (J.restrictScalars k).comap (homogeneousSubmodule (Fin n) k i).subtype

private lemma mem_homPieceInter_iff {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} {i : ℕ}
    {x : homogeneousSubmodule (Fin n) k i} :
    x ∈ homPieceInter J i ↔ (x : MvPolynomial (Fin n) k) ∈ J := Iff.rfl

private noncomputable def homPieceToQuotientPiece {k : Type*} [Field k] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    homogeneousSubmodule (Fin n) k i →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i where
  toFun x := ⟨Ideal.Quotient.mk J x.1,
    TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule (Fin n) k) J x.2⟩
  map_add' x y := Subtype.ext (map_add (Ideal.Quotient.mk J) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (Ideal.Quotient.mkₐ k J) c x.1)

private noncomputable def quotientPieceLinearEquiv {k : Type*} [Field k] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    (homogeneousSubmodule (Fin n) k i ⧸ homPieceInter J i) ≃ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i := by
  have hker : LinearMap.ker (homPieceToQuotientPiece J i) = homPieceInter J i := by
    ext x
    simp [homPieceToQuotientPiece, homPieceInter, Subtype.ext_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective (homPieceToQuotientPiece J i) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff (homogeneousSubmodule (Fin n) k) J).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((homPieceToQuotientPiece J i).quotKerEquivOfSurjective hsurj)

/-- Degree-`i` graded Hilbert function of `MvPolynomial (Fin n) k ⧸ J`, defined as the
`k`-dimension of the `i`-th descended homogeneous piece. -/
noncomputable def quotientHilbertFun (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) : ℕ :=
  Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i)

lemma quotientHilbertFun_def (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    quotientHilbertFun k n J i =
      Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J i) := by
  rfl

private lemma quotientHilbertFun_add_finrank_homPieceInter (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    quotientHilbertFun k n J i + Module.finrank k (homPieceInter J i) = n.multichoose i := by
  rw [quotientHilbertFun_def, ← (quotientPieceLinearEquiv J i).finrank_eq,
    Submodule.finrank_quotient_add_finrank, TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
    Fintype.card_fin]

@[simp, grind =]
theorem quotientHilbertFun_bot (k : Type*) [Field k] (n i : ℕ) :
    quotientHilbertFun k n ⊥ i = n.multichoose i := by
  rw [quotientHilbertFun_def, TauCeti.GradedAlgebra.finrank_quotientPiece_bot,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]

/-- For `1 ≤ n`, the degree-`i` Hilbert function of `MvPolynomial (Fin n) k` modulo `⊥` equals
`Nat.choose (i + n - 1) (n - 1)`. -/
theorem quotientHilbertFun_bot_eq_choose (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    quotientHilbertFun k n ⊥ i = Nat.choose (i + n - 1) (n - 1) := by
  rw [quotientHilbertFun_bot, Nat.multichoose_eq, show n + i - 1 = i + n - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

@[simp, grind =]
theorem quotientHilbertFun_top (k : Type*) [Field k] (n i : ℕ) :
    quotientHilbertFun k n ⊤ i = 0 := by
  rw [quotientHilbertFun_def, (TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff _ _).mpr
    (fun _ _ ↦ Submodule.mem_top), finrank_bot]

/-- Inclusion of ideals `I ≤ J` reverses order on `quotientHilbertFun` in every degree `i`. -/
theorem quotientHilbertFun_anti {k : Type*} [Field k] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) k)} (hIJ : I ≤ J) (i : ℕ) :
    quotientHilbertFun k n J i ≤ quotientHilbertFun k n I i := by
  have hfin := Submodule.finrank_mono
    (show homPieceInter I i ≤ homPieceInter J i from
      fun _ h ↦ mem_homPieceInter_iff.mpr (hIJ (mem_homPieceInter_iff.mp h)))
  have := quotientHilbertFun_add_finrank_homPieceInter k n I i
  have := quotientHilbertFun_add_finrank_homPieceInter k n J i; omega

/-- If `idealOfVars (Fin n) k ^ M ≤ J`, then `quotientHilbertFun k n J i = 0` for all `i ≥ M`. -/
theorem quotientHilbertFun_eq_zero_of_pow_idealOfVars_le {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} {M : ℕ} (hM : idealOfVars (Fin n) k ^ M ≤ J)
    {i : ℕ} (hi : M ≤ i) :
    quotientHilbertFun k n J i = 0 := by
  rw [quotientHilbertFun_def, quotientPiece_eq_bot_of_pow_idealOfVars_le hM hi, finrank_bot]

/-- If `I ≤ J`, `J` is homogeneous, and `quotientHilbertFun k n I i = quotientHilbertFun k n J i`
for all `i : ℕ`, then `I = J`. -/
theorem eq_of_le_of_quotientHilbertFun_eq {k : Type*} [Field k] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) k)} (hIJ : I ≤ J)
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (heq : ∀ i : ℕ, quotientHilbertFun k n I i = quotientHilbertFun k n J i) :
    I = J := by
  refine le_antisymm hIJ fun f hf ↦ ?_
  rw [← sum_homogeneousComponent f]
  refine I.sum_mem fun i _ ↦ ?_
  have hfi_J : homogeneousComponent i f ∈ J := homogeneousComponent_mem_of_mem hJ hf i
  have hfi_hom : homogeneousComponent i f ∈ homogeneousSubmodule (Fin n) k i :=
    (mem_homogeneousSubmodule i _).mpr (homogeneousComponent_isHomogeneous i f)
  have hfin_eq : Module.finrank k (homPieceInter I i) = Module.finrank k (homPieceInter J i) := by
    have := quotientHilbertFun_add_finrank_homPieceInter k n I i
    have := quotientHilbertFun_add_finrank_homPieceInter k n J i
    have := heq i; omega
  have hsub_eq : homPieceInter I i = homPieceInter J i :=
    Submodule.eq_of_le_of_finrank_eq
      (fun _ hx ↦ mem_homPieceInter_iff.mpr (hIJ (mem_homPieceInter_iff.mp hx))) hfin_eq
  have hmem_J : (⟨homogeneousComponent i f, hfi_hom⟩ : homogeneousSubmodule (Fin n) k i) ∈
      homPieceInter J i := mem_homPieceInter_iff.mpr hfi_J
  exact mem_homPieceInter_iff.mp (hsub_eq ▸ hmem_J)

/-- Integer-indexed graded Hilbert function of `MvPolynomial (Fin n) k ⧸ J`, vanishing at negative
integers and agreeing with `quotientHilbertFun k n J m.toNat` for `0 ≤ m`. -/
noncomputable def quotientHilbertFunInt (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) (m : ℤ) : ℕ :=
  if m < 0 then 0 else quotientHilbertFun k n J m.toNat

lemma quotientHilbertFunInt_def (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) (m : ℤ) :
    quotientHilbertFunInt k n J m =
      if m < 0 then 0 else quotientHilbertFun k n J m.toNat := by
  rfl

@[simp, grind =]
theorem quotientHilbertFunInt_natCast (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    quotientHilbertFunInt k n J (i : ℤ) = quotientHilbertFun k n J i := by
  rw [quotientHilbertFunInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by omega)),
    Int.toNat_natCast]

/-- For `m < 0`, `quotientHilbertFunInt k n J m = 0`. -/
theorem quotientHilbertFunInt_of_neg (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) {m : ℤ} (hm : m < 0) :
    quotientHilbertFunInt k n J m = 0 := by
  rw [quotientHilbertFunInt_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- For `0 ≤ m`, `quotientHilbertFunInt k n J m = quotientHilbertFun k n J m.toNat`. -/
theorem quotientHilbertFunInt_of_nonneg (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) {m : ℤ} (hm : 0 ≤ m) :
    quotientHilbertFunInt k n J m = quotientHilbertFun k n J m.toNat := by
  rw [quotientHilbertFunInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)]

private lemma coeff_sum_range_monomial (M : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (∑ j ∈ Finset.range M, Polynomial.monomial j (a j)).coeff i =
      if i < M then a i else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i
      (fun b _ hbi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbi)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hi))),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun b hb ↦
      ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hb; omega)

/-- Hilbert series polynomial `∑ i, dim_k (S_n / J)_i t^i ∈ Polynomial ℤ` when the graded pieces
of `MvPolynomial (Fin n) k ⧸ J` vanish in all sufficiently high degrees, and `0` otherwise (see
`hilbertSeriesPoly_eq_zero_of_not_eventually_zero`). -/
noncomputable def hilbertSeriesPoly (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) : Polynomial ℤ :=
  let _ := Classical.propDecidable
  if h : ∃ M : ℕ, ∀ i ≥ M, quotientHilbertFun k n J i = 0 then
    ∑ i ∈ Finset.range (Nat.find h), Polynomial.monomial i (quotientHilbertFun k n J i : ℤ)
  else 0

lemma hilbertSeriesPoly_def (k : Type*) [Field k] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) k)) :
    hilbertSeriesPoly k n J =
      let _ := Classical.propDecidable
      if h : ∃ M : ℕ, ∀ i ≥ M, quotientHilbertFun k n J i = 0 then
        ∑ i ∈ Finset.range (Nat.find h), Polynomial.monomial i (quotientHilbertFun k n J i : ℤ)
      else 0 := by
  rfl

/-- Fallback value of `hilbertSeriesPoly`: when `quotientHilbertFun k n J` is not eventually zero,
`hilbertSeriesPoly k n J = 0`. -/
theorem hilbertSeriesPoly_eq_zero_of_not_eventually_zero {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (h : ¬ ∃ M : ℕ, ∀ i ≥ M, quotientHilbertFun k n J i = 0) :
    hilbertSeriesPoly k n J = 0 := by
  classical
  rw [hilbertSeriesPoly_def]
  split_ifs
  rfl

/-- Whenever `quotientHilbertFun k n J` vanishes from some degree onward, the `i`-th coefficient
of `hilbertSeriesPoly k n J` equals `(quotientHilbertFun k n J i : ℤ)` for every `i : ℕ`. -/
theorem coeff_hilbertSeriesPoly_of_eventually_zero {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (h : ∃ M : ℕ, ∀ i ≥ M, quotientHilbertFun k n J i = 0) (i : ℕ) :
    (hilbertSeriesPoly k n J).coeff i = (quotientHilbertFun k n J i : ℤ) := by
  classical
  rw [hilbertSeriesPoly_def]
  split_ifs
  rw [coeff_sum_range_monomial]
  split_ifs with hi
  · rfl
  · rw [Nat.find_spec h i (Nat.le_of_not_lt hi), Nat.cast_zero]

/-- For a homogeneous ideal `J` with Artinian quotient, the `i`-th coefficient of
`hilbertSeriesPoly k n J` equals `(quotientHilbertFun k n J i : ℤ)` for every `i : ℕ`. -/
@[simp]
theorem coeff_hilbertSeriesPoly {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] (i : ℕ) :
    (hilbertSeriesPoly k n J).coeff i = (quotientHilbertFun k n J i : ℤ) := by
  obtain ⟨N, hN⟩ := (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hJ).mp inferInstance
  exact coeff_hilbertSeriesPoly_of_eventually_zero
    ⟨N, fun _ hi ↦ quotientHilbertFun_eq_zero_of_pow_idealOfVars_le hN hi⟩ i

/-- For a homogeneous ideal `J` with Artinian quotient, `hilbertSeriesPoly k n J = P` holds if and
only if every coefficient `P.coeff i` equals `(quotientHilbertFun k n J i : ℤ)`. -/
theorem hilbertSeriesPoly_eq_iff {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] (P : Polynomial ℤ) :
    hilbertSeriesPoly k n J = P ↔
      ∀ i : ℕ, (quotientHilbertFun k n J i : ℤ) = P.coeff i := by
  refine ⟨fun h i ↦ by rw [← h, coeff_hilbertSeriesPoly hJ i], fun h ↦ ?_⟩
  ext i
  rw [coeff_hilbertSeriesPoly hJ i, h i]

/-- If `J` is homogeneous with Artinian quotient and `quotientHilbertFun k n J i = 0` for all
`i ≥ M`, then `hilbertSeriesPoly k n J` equals the range-`M` monomial sum. -/
theorem hilbertSeriesPoly_eq_sum_range {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] {M : ℕ}
    (hM : ∀ i ≥ M, quotientHilbertFun k n J i = 0) :
    hilbertSeriesPoly k n J =
      ∑ i ∈ Finset.range M, Polynomial.monomial i (quotientHilbertFun k n J i : ℤ) := by
  rw [hilbertSeriesPoly_eq_iff hJ]
  intro i; rw [coeff_sum_range_monomial]
  split_ifs with hi
  · rfl
  · rw [hM i (Nat.le_of_not_lt hi), Nat.cast_zero]

/-- Evaluating `hilbertSeriesPoly k n J` at `1` for a homogeneous Artinian ideal `J` recovers the
`k`-vector-space dimension of `MvPolynomial (Fin n) k ⧸ J`. -/
theorem eval_one_hilbertSeriesPoly {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] :
    (hilbertSeriesPoly k n J).eval 1 =
      (Module.finrank k (MvPolynomial (Fin n) k ⧸ J) : ℤ) := by
  obtain ⟨N, hN⟩ := (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le hJ).mp inferInstance
  rw [hilbertSeriesPoly_eq_sum_range hJ
      (fun _ hi ↦ quotientHilbertFun_eq_zero_of_pow_idealOfVars_le hN hi),
    Polynomial.eval_finsetSum,
    finrank_quotient_eq_sum_quotientPiece hJ
      (fun _ hi ↦ quotientPiece_eq_bot_of_pow_idealOfVars_le hN hi), Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.eval_monomial, one_pow, mul_one, quotientHilbertFun_def]

/-- Evaluating `hilbertSeriesPoly k n J` at `1` for a homogeneous Artinian ideal `J` recovers the
`MvPolynomial (Fin n) k`-module length of `MvPolynomial (Fin n) k ⧸ J`. -/
theorem eval_one_hilbertSeriesPoly_eq_length {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ J)] :
    (hilbertSeriesPoly k n J).eval 1 =
      ((Module.length (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ J)).toNat : ℤ) := by
  rw [eval_one_hilbertSeriesPoly hJ, toNat_length_quotient_eq_finrank hJ]

end HilbertFunctionAndSeries

/-! ### 2. High-degree Hilbert series tail `H_s` and Hilbert coefficients `e_i(I)` -/

section TailAndHilbertCoefficients

/-- High-degree tail `H_s(S_n / I^s)` of the Hilbert series polynomial of
`MvPolynomial (Fin n) k ⧸ I ^ s`, obtained by removing all terms of degree `< 2 * s`. -/
noncomputable def hilbertSeriesTail (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (s : ℕ) : Polynomial ℤ :=
  hilbertSeriesPoly k n (I ^ s) -
    ∑ i ∈ Finset.range (2 * s), Polynomial.monomial i (quotientHilbertFun k n (I ^ s) i : ℤ)

lemma hilbertSeriesTail_def (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (s : ℕ) :
    hilbertSeriesTail k n I s =
      hilbertSeriesPoly k n (I ^ s) -
        ∑ i ∈ Finset.range (2 * s),
          Polynomial.monomial i (quotientHilbertFun k n (I ^ s) i : ℤ) := by
  rfl

/-- Decomposition of `hilbertSeriesPoly k n (I ^ s)` into its low-degree part below `2 * s` plus
`hilbertSeriesTail k n I s`. -/
theorem hilbertSeriesPoly_pow_eq_add_hilbertSeriesTail (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (s : ℕ) :
    hilbertSeriesPoly k n (I ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.monomial i (quotientHilbertFun k n (I ^ s) i : ℤ)) +
        hilbertSeriesTail k n I s := by
  rw [hilbertSeriesTail_def, add_sub_cancel]

/-- For homogeneous `I` with Artinian quotient, all coefficients of `hilbertSeriesTail k n I s`
in degrees `i < 2 * s` vanish. -/
theorem coeff_hilbertSeriesTail_of_lt {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] (s : ℕ) {i : ℕ} (hi : i < 2 * s) :
    (hilbertSeriesTail k n I s).coeff i = 0 := by
  have := isArtinianRing_quotient_pow hI s
  rw [hilbertSeriesTail_def, Polynomial.coeff_sub,
    coeff_hilbertSeriesPoly (isHomogeneous_ideal_pow hI s) i, coeff_sum_range_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h, sub_self]

/-- For homogeneous `I` with Artinian quotient and `2 * s ≤ i`, the `i`-th coefficient of
`hilbertSeriesTail k n I s` equals `(quotientHilbertFun k n (I ^ s) i : ℤ)`. -/
theorem coeff_hilbertSeriesTail_of_ge {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] (s : ℕ) {i : ℕ} (hi : 2 * s ≤ i) :
    (hilbertSeriesTail k n I s).coeff i = (quotientHilbertFun k n (I ^ s) i : ℤ) := by
  have := isArtinianRing_quotient_pow hI s
  rw [hilbertSeriesTail_def, Polynomial.coeff_sub,
    coeff_hilbertSeriesPoly (isHomogeneous_ideal_pow hI s) i, coeff_sum_range_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hi), sub_zero]

/-- Coefficient characterization of `hilbertSeriesTail k n I s = P` for homogeneous `I` with
Artinian quotient. -/
theorem hilbertSeriesTail_eq_iff {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] (s : ℕ) (P : Polynomial ℤ) :
    hilbertSeriesTail k n I s = P ↔
      (∀ i < 2 * s, P.coeff i = 0) ∧
        ∀ i ≥ 2 * s, (quotientHilbertFun k n (I ^ s) i : ℤ) = P.coeff i := by
  refine ⟨?_, fun ⟨hlt, hge⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun i hi ↦ coeff_hilbertSeriesTail_of_lt hI s hi,
      fun i hi ↦ (coeff_hilbertSeriesTail_of_ge hI s hi).symm⟩
  · ext i
    by_cases hi : i < 2 * s
    · rw [coeff_hilbertSeriesTail_of_lt hI s hi, hlt i hi]
    · rw [coeff_hilbertSeriesTail_of_ge hI s (Nat.le_of_not_lt hi), hge i (Nat.le_of_not_lt hi)]

/-- Whenever `I ≤ idealOfVars (Fin n) k ^ 2`, the Hilbert function of `I ^ s` in every degree
`i < 2 * s` coincides with `n.multichoose i`. -/
theorem quotientHilbertFun_pow_of_le_idealOfVars_sq {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : I ≤ idealOfVars (Fin n) k ^ 2)
    {s i : ℕ} (hi : i < 2 * s) :
    quotientHilbertFun k n (I ^ s) i = n.multichoose i := by
  have hpow_le : I ^ s ≤ idealOfVars (Fin n) k ^ (2 * s) :=
    pow_mul (idealOfVars (Fin n) k) 2 s ▸ Ideal.pow_right_mono hI s
  have hupper : quotientHilbertFun k n (I ^ s) i ≤ n.multichoose i :=
    quotientHilbertFun_bot k n i ▸ quotientHilbertFun_anti bot_le i
  have hinter_bot : homPieceInter (idealOfVars (Fin n) k ^ (2 * s)) i = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨p, hp_hom⟩ hp_mem
    replace hp_mem : p ∈ idealOfVars (Fin n) k ^ (2 * s) := mem_homPieceInter_iff.mp hp_mem
    rw [Submodule.mem_bot, Subtype.ext_iff]; change p = 0; ext α; change p.coeff α = 0
    by_cases hα : α.degree < 2 * s
    · exact (mem_pow_idealOfVars_iff' (2 * s) p).mp hp_mem α hα
    · by_contra hne
      have hdeg : α.degree = i := by
        rw [Finsupp.degree_eq_weight_one]; exact ((mem_homogeneousSubmodule i p).mp hp_hom) hne
      omega
  have hvars_eq : quotientHilbertFun k n (idealOfVars (Fin n) k ^ (2 * s)) i = n.multichoose i := by
    have hsum := quotientHilbertFun_add_finrank_homPieceInter k n
      (idealOfVars (Fin n) k ^ (2 * s)) i
    rwa [hinter_bot, finrank_bot, add_zero] at hsum
  have hlower := hvars_eq ▸ quotientHilbertFun_anti hpow_le i
  omega

/-- For homogeneous `I ≤ idealOfVars (Fin n) k ^ 2` with Artinian quotient and `1 ≤ s`, the
`k`-dimension of `MvPolynomial (Fin n) k ⧸ I ^ s` equals `Nat.choose (2 * s - 1 + n) n` plus the
value of `hilbertSeriesTail k n I s` at `1`. -/
theorem finrank_quotient_pow_eq_choose_add_eval_one_tail {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)]
    (hI_le : I ≤ idealOfVars (Fin n) k ^ 2) {s : ℕ} (hs : 1 ≤ s) :
    (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ s) : ℤ) =
      (Nat.choose (2 * s - 1 + n) n : ℤ) + (hilbertSeriesTail k n I s).eval 1 := by
  have := isArtinianRing_quotient_pow hI s
  rw [← eval_one_hilbertSeriesPoly (isHomogeneous_ideal_pow hI s),
    hilbertSeriesPoly_pow_eq_add_hilbertSeriesTail, Polynomial.eval_add, Polynomial.eval_finsetSum]
  congr 1
  have hlow : (∑ i ∈ Finset.range (2 * s),
      (Polynomial.monomial i (quotientHilbertFun k n (I ^ s) i : ℤ)).eval 1) =
      ((∑ i ∈ Finset.range (2 * s), n.multichoose i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Polynomial.eval_monomial, one_pow, mul_one,
        quotientHilbertFun_pow_of_le_idealOfVars_sq hI_le (Finset.mem_range.mp hi)]
  rw [hlow, show 2 * s = (2 * s - 1) + 1 by omega, Nat.sum_range_multichoose]
  congr 2

/-- The `i`-th Hilbert coefficient `e_i(I) ∈ ℤ` of an ideal `I` in `MvPolynomial (Fin n) k` with
respect to degree `n`, defined via the `I`-adic filtration. -/
noncomputable def idealHilbertCoeff (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) : ℤ :=
  (I.adicFiltration (MvPolynomial (Fin n) k)).hilbertCoeff n i

lemma idealHilbertCoeff_def (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    idealHilbertCoeff k n I i =
      (I.adicFiltration (MvPolynomial (Fin n) k)).hilbertCoeff n i := by
  rfl

/-- The Hilbert–Samuel multiplicity `e_0(I) ∈ ℤ` of an ideal `I` in `MvPolynomial (Fin n) k`. -/
noncomputable def idealMultiplicity (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) : ℤ :=
  idealHilbertCoeff k n I 0

lemma idealMultiplicity_def (k : Type*) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) :
    idealMultiplicity k n I = idealHilbertCoeff k n I 0 := by
  rfl

/-- **Samuel's Hilbert–Samuel polynomial formula for graded Artinian ideals**: for homogeneous `I`
with Artinian quotient, the module length of `MvPolynomial (Fin n) k ⧸ I ^ s` eventually equals
the alternating binomial polynomial with coefficients `idealHilbertCoeff k n I i`. -/
theorem samuel_length_pow_eq_hilbertCoeff_sum {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s ≥ s₀,
      ((Module.length (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k ⧸ I ^ s)).toNat : ℤ) =
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ i * idealHilbertCoeff k n I i *
            (Nat.choose (s + n - i - 1) (n - i) : ℤ) := by
  obtain ⟨U₀, hU₀⟩ := (hasHilbertCoeffs_adicFiltration hI).exists_natCast_toNat_eq
  refine ⟨U₀ + 1, Nat.succ_pos U₀, fun s hs ↦ ?_⟩
  have hstep := hU₀ (s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega, I.adicFiltration_ring_N s,
    Ideal.Filtration.hilbertBinomEval_def] at hstep
  refine hstep.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← idealHilbertCoeff_def, show s - 1 + n - i = s + n - i - 1 by omega]

/-- Uniqueness criterion for `idealHilbertCoeff`: if `I` is homogeneous with Artinian quotient and
the `k`-dimension of `MvPolynomial (Fin n) k ⧸ I ^ s` eventually equals the degree-`n` binomial
sum with coefficients `e`, then `idealHilbertCoeff k n I i = e i` for every `i ≤ n`. -/
theorem idealHilbertCoeff_eq_of_eventually_finrank_eq {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    [IsArtinianRing (MvPolynomial (Fin n) k ⧸ I)] {e : ℕ → ℤ}
    (hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank k (MvPolynomial (Fin n) k ⧸ I ^ s) : ℤ) =
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + n - i - 1) (n - i) : ℤ))
    {i : ℕ} (hi : i ≤ n) :
    idealHilbertCoeff k n I i = e i := by
  obtain ⟨s₀, hs₀, hs_eq⟩ := hev
  have hhas : (I.adicFiltration (MvPolynomial (Fin n) k)).HasHilbertCoeffs n e := by
    refine Ideal.Filtration.hasHilbertCoeffs_iff _ _ _ |>.mpr
      ⟨(hasHilbertCoeffs_adicFiltration hI).length_quotient_ne_top, s₀ - 1, fun u hu ↦ ?_⟩
    have := isArtinianRing_quotient_pow hI (u + 1)
    rw [I.adicFiltration_ring_N (u + 1),
      toNat_length_quotient_eq_finrank (isHomogeneous_ideal_pow hI (u + 1)),
      hs_eq (u + 1) (by omega), Ideal.Filtration.hilbertBinomEval_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show u + 1 + n - j - 1 = u + n - j by omega]
  rw [idealHilbertCoeff_def]
  exact hhas.hilbertCoeff_eq hi

@[simp]
theorem idealHilbertCoeff_idealOfVars_sq {k : Type*} [Field k] {n j : ℕ} (hj : j ≤ n) :
    idealHilbertCoeff k n (idealOfVars (Fin n) k ^ 2) j =
      Ideal.Filtration.veroneseHilbertCoeff n j := by
  rw [idealHilbertCoeff_def, hilbertCoeff_adicFiltration_idealOfVars_sq hj]

end TailAndHilbertCoefficients

/-! ### 3. Quadratic ideals and Fröberg's Hilbert coefficient nonnegativity predicate -/

section QuadraticIdeals

/-- An ideal `I` of `MvPolynomial (Fin n) k` is quadratic if it is spanned by a set of homogeneous
polynomials of degree `2`. -/
def IsQuadraticIdeal {k : Type*} [CommSemiring k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) k), (∀ f ∈ S, f.IsHomogeneous 2) ∧ I = Ideal.span S

lemma isQuadraticIdeal_def {k : Type*} [CommSemiring k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) :
    IsQuadraticIdeal I =
      (∃ S : Set (MvPolynomial (Fin n) k), (∀ f ∈ S, f.IsHomogeneous 2) ∧ I = Ideal.span S) := by
  rfl

@[simp, grind =]
theorem isQuadraticIdeal_iff {k : Type*} [CommSemiring k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)} :
    IsQuadraticIdeal I ↔
      ∃ S : Set (MvPolynomial (Fin n) k), (∀ f ∈ S, f.IsHomogeneous 2) ∧ I = Ideal.span S := by
  rfl

/-- Every quadratic ideal is homogeneous with respect to the standard grading. -/
theorem IsQuadraticIdeal.isHomogeneous {k : Type*} [CommSemiring k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : IsQuadraticIdeal I) :
    I.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
  obtain ⟨S, hS, rfl⟩ := hI
  exact Ideal.homogeneous_span (homogeneousSubmodule (Fin n) k) S fun f hf ↦ ⟨2, hS f hf⟩

/-- Every quadratic ideal is contained in `idealOfVars (Fin n) k ^ 2`. -/
theorem IsQuadraticIdeal.le_idealOfVars_sq {k : Type*} [CommSemiring k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : IsQuadraticIdeal I) :
    I ≤ idealOfVars (Fin n) k ^ 2 := by
  obtain ⟨S, hS, rfl⟩ := hI
  rw [Ideal.span_le]
  exact fun f hf ↦ (mem_pow_idealOfVars_iff 2 f).mpr fun α hα ↦ by
    rw [Finsupp.degree_eq_weight_one]
    exact (hS f hf (mem_support_iff.mp hα)).ge

/-- Fixed-`(k, n)` nonnegativity property asserting that every Artinian quadratic ideal `I` in
`MvPolynomial (Fin n) k` has nonnegative Hilbert coefficients `0 ≤ idealHilbertCoeff k n I i` for
all `i ≤ n`. -/
def QuadraticHilbertCoeffNonnegFor (k : Type*) [Field k] (n : ℕ) : Prop :=
  ∀ I : Ideal (MvPolynomial (Fin n) k),
    IsQuadraticIdeal I → IsArtinianRing (MvPolynomial (Fin n) k ⧸ I) →
      ∀ i ≤ n, 0 ≤ idealHilbertCoeff k n I i

lemma quadraticHilbertCoeffNonnegFor_def (k : Type*) [Field k] (n : ℕ) :
    QuadraticHilbertCoeffNonnegFor k n =
      (∀ I : Ideal (MvPolynomial (Fin n) k),
        IsQuadraticIdeal I → IsArtinianRing (MvPolynomial (Fin n) k ⧸ I) →
          ∀ i ≤ n, 0 ≤ idealHilbertCoeff k n I i) := by
  rfl

@[simp, grind =]
theorem quadraticHilbertCoeffNonnegFor_iff (k : Type*) [Field k] (n : ℕ) :
    QuadraticHilbertCoeffNonnegFor k n ↔
      ∀ I : Ideal (MvPolynomial (Fin n) k),
        IsQuadraticIdeal I → IsArtinianRing (MvPolynomial (Fin n) k ⧸ I) →
          ∀ i ≤ n, 0 ≤ idealHilbertCoeff k n I i := by
  rfl

universe u in
/-- Universe-polymorphic statement of Fröberg's nonnegativity claim asserting that over every
field `k : Type u` and in every number of variables `n : ℕ`, all Hilbert coefficients `e_i(I)`
(`i ≤ n`) of an Artinian quadratic ideal `I` in `MvPolynomial (Fin n) k` are nonnegative
(disproved for `n = 4` in `Papers.«arxiv-2311.02860».FourVarMonomialHigh`). -/
def QuadraticHilbertCoeffNonnegConjecture : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ), QuadraticHilbertCoeffNonnegFor k n

universe u in
lemma quadraticHilbertCoeffNonnegConjecture_def :
    QuadraticHilbertCoeffNonnegConjecture.{u} =
      (∀ (k : Type u) [Field k] (n : ℕ), QuadraticHilbertCoeffNonnegFor k n) := by
  rfl

universe u in
@[simp, grind =]
theorem quadraticHilbertCoeffNonnegConjecture_iff :
    QuadraticHilbertCoeffNonnegConjecture.{u} ↔
      ∀ (k : Type u) [Field k] (n : ℕ), QuadraticHilbertCoeffNonnegFor k n := by
  rfl

end QuadraticIdeals

end Papers.arxiv_2311_02860

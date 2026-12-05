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

public import Mathlib.FieldTheory.PrimeField
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Algebraic.Basic
public import Papers.arxiv_2301_06106.Defs

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import PaperLib.FieldTheory.Minpoly.Charpoly
import PaperLib.LinearAlgebra.Matrix.RationalCanonicalForm
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Papers.arxiv_2301_06106.InvertibleNilpotent
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Torsion-Plus-Nilpotent Decompositions in Prime Characteristic

Formalization of Lemma 2.7 and Theorem 2.8,
including its nilpotent matrix corollary, over fields of prime characteristic, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.decomp_of_algebraic_entries_charP`: over a field `F` of prime
  characteristic `p`, any matrix `A : Matrix (Fin n) (Fin n) F` with `n ≤ k * A.rank` (`1 ≤ k`)
  whose entries are algebraic over the prime subfield `(⊥ : Subfield F)` satisfies
  `IsTorsionNilpotentDecomp A k`.
* `Papers.arxiv_2301_06106.decomp_of_algebraic_charpoly_charP`: over a field `F` of prime
  characteristic `p`, any matrix `A : Matrix (Fin n) (Fin n) F` with `n ≤ k * A.rank` (`1 ≤ k`)
  whose characteristic polynomial has all coefficients algebraic over `(⊥ : Subfield F)` satisfies
  `IsTorsionNilpotentDecomp A k`.
* `Papers.arxiv_2301_06106.decomp_of_isNilpotent_charP`: in particular, over a field `F` of
  prime characteristic `p`, every nilpotent matrix `A : Matrix (Fin n) (Fin n) F` with
  `n ≤ k * A.rank` (`1 ≤ k`) satisfies `IsTorsionNilpotentDecomp A k`.

## Source correspondence

* Section 2, Lemma 2.7 (`main.tex:209-211`): `decomp_of_algebraic_entries_charP`
  (proved for all `n : ℕ`, strictly generalizing the `n ≥ 2` hypothesis of Lemma 2.7).
* Section 2, Theorem 2.8 (`main.tex:219-221`):
  `decomp_of_algebraic_charpoly_charP` and its nilpotent specialization
  `decomp_of_isNilpotent_charP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open PaperLib Polynomial
open scoped Matrix

section PrimeCharHelpers

private lemma isOfFinOrder_of_isUnit_finite {M : Type*} [Monoid M] [Finite M] {u : M}
    (hu : IsUnit u) : IsOfFinOrder u := by
  have _ : Finite Mˣ := Finite.of_injective Units.val Units.val_injective
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite hu.unit)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  rw [← hu.unit_spec, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]

private lemma finite_primeSubfield_of_charP {p : ℕ} (hp : p.Prime)
    (F : Type*) [Field F] [CharP F p] : Finite (⊥ : Subfield F) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact Finite.of_equiv (ZMod p) (Subfield.botEquivZMod F p).symm

private lemma isIntegral_coeff_prod_X_sub_C {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Multiset A) (hs : ∀ μ ∈ s, IsIntegral R μ) :
    ∀ m : ℕ, IsIntegral R ((s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod.coeff m) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | cons a s ih =>
    intro m
    have ha : IsIntegral R a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ μ ∈ s, IsIntegral R μ := fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    refine IsIntegral.sub ?_ (ha.mul (ih hs' m))
    cases m with
    | zero => simp [isIntegral_zero]
    | succ m => simpa [Polynomial.coeff_X_mul] using ih hs' m

/-- If `P : F[X]` is monic with all coefficients algebraic over `(⊥ : Subfield F)` and `Q` is a
monic divisor of `P`, then all coefficients of `Q` are algebraic over `(⊥ : Subfield F)`. -/
private lemma isAlgebraic_coeff_of_dvd {F : Type*} [Field F] {P Q : F[X]}
    (hP_monic : P.Monic) (hQ_monic : Q.Monic) (hdvd : Q ∣ P)
    (hP_alg : ∀ m : ℕ, IsAlgebraic (⊥ : Subfield F) (P.coeff m)) :
    ∀ m : ℕ, IsAlgebraic (⊥ : Subfield F) (Q.coeff m) := by
  classical
  let k := (⊥ : Subfield F)
  let S : Set F := Set.range fun j : Fin P.natDegree ↦ P.coeff j.1
  let K₀ : IntermediateField k F := IntermediateField.adjoin k S
  have hS_int : ∀ x ∈ S, IsIntegral k x := by
    rintro x ⟨j, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (hP_alg j.1)
  have _ : FiniteDimensional k K₀ := IntermediateField.finiteDimensional_adjoin hS_int
  have _ : Algebra.IsIntegral k K₀ := Algebra.IsIntegral.of_finite k K₀
  let P₀ : K₀[X] :=
    Polynomial.X ^ P.natDegree +
      ∑ j : Fin P.natDegree,
        Polynomial.C (⟨P.coeff j.1, IntermediateField.subset_adjoin k S ⟨j, rfl⟩⟩ : K₀) *
          Polynomial.X ^ j.1
  have hP₀_map : P₀.map (algebraMap K₀ F) = P := by
    ext m
    simp only [P₀, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [Matrix.coeff_sum_fin_C_mul_X_pow]
    by_cases hlt : m < P.natDegree
    · rw [ite_eq_right (by omega), zero_add, dite_eq_left hlt]
      rfl
    · rw [dite_eq_right hlt, add_zero]
      by_cases heq : m = P.natDegree
      · subst heq
        simpa using hP_monic.leadingCoeff.symm
      · rw [ite_eq_right heq]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hP₀_monic : P₀.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr fun j _ ↦ ?_
    refine (Polynomial.degree_C_mul_X_pow_le j.1 _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr j.2
  let Ω := AlgebraicClosure F
  have hQΩ_monic : (Q.map (algebraMap F Ω)).Monic := hQ_monic.map (algebraMap F Ω)
  have hQΩ_splits : (Q.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  have hQΩ_eq : Q.map (algebraMap F Ω) =
      ((Q.map (algebraMap F Ω)).roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    hQΩ_splits.eq_prod_roots_of_monic hQΩ_monic
  have hroots_int : ∀ μ ∈ (Q.map (algebraMap F Ω)).roots, IsIntegral k μ := by
    intro μ hμ
    have hμ_Q : (Q.map (algebraMap F Ω)).eval μ = 0 :=
      (Polynomial.mem_roots hQΩ_monic.ne_zero).mp hμ
    have hμ_P : (P.map (algebraMap F Ω)).eval μ = 0 := by
      obtain ⟨R, hPR⟩ := hdvd
      rw [hPR, Polynomial.map_mul, Polynomial.eval_mul, hμ_Q, zero_mul]
    have hμ_P₀ : Polynomial.aeval μ P₀ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        IsScalarTower.algebraMap_eq K₀ F Ω, ← Polynomial.map_map, hP₀_map]
      exact hμ_P
    exact isIntegral_trans (A := K₀) μ ⟨P₀, hP₀_monic, hμ_P₀⟩
  intro m
  have hcoeff_int : IsIntegral k ((Q.map (algebraMap F Ω)).coeff m) := by
    rw [hQΩ_eq]
    exact isIntegral_coeff_prod_X_sub_C _ hroots_int m
  rw [Polynomial.coeff_map] at hcoeff_int
  exact isAlgebraic_iff_isIntegral.mpr
    ((isIntegral_algebraMap_iff (R := k) (A := F) (B := Ω)).mp hcoeff_int)

end PrimeCharHelpers

section MainResults

/-- **Lemma 2.7**: over a field `F` of prime characteristic `p`, for any `n : ℕ`
and `1 ≤ k`, every matrix `A : Matrix (Fin n) (Fin n) F` with `n ≤ k * A.rank` whose entries are
all algebraic over the prime subfield `(⊥ : Subfield F)` decomposes as `A = T + N` with `T` torsion
(`IsOfFinOrder T`) and `N ^ k = 0`. This strictly generalizes the `n ≥ 2` statement in Lemma 2.7,
holding for all `n : ℕ`. -/
theorem decomp_of_algebraic_entries_charP {n k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) {F : Type*} [Field F] [CharP F p]
    {A : Matrix (Fin n) (Fin n) F} (hrank : n ≤ k * A.rank)
    (halg : ∀ i j : Fin n, IsAlgebraic (⊥ : Subfield F) (A i j)) :
    IsTorsionNilpotentDecomp A k := by
  classical
  let k₀ := (⊥ : Subfield F)
  let S : Set F := Set.range fun q : Fin n × Fin n ↦ A q.1 q.2
  let K : IntermediateField k₀ F := IntermediateField.adjoin k₀ S
  have hS_int : ∀ x ∈ S, IsIntegral k₀ x := by
    rintro x ⟨⟨i, j⟩, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (halg i j)
  have _ : Finite k₀ := finite_primeSubfield_of_charP hp F
  have _ : FiniteDimensional k₀ K := IntermediateField.finiteDimensional_adjoin hS_int
  have _ : Finite K := Module.finite_of_finite (R := k₀) (M := K)
  let A₀ : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j ↦ ⟨A i j, IntermediateField.subset_adjoin k₀ S ⟨(i, j), rfl⟩⟩
  have hA₀_map : A₀.map (algebraMap K F) = A := by
    ext i j
    rfl
  have hrank₀ : n ≤ k * A₀.rank := by
    have hreq : (A₀.map (algebraMap K F)).rank = A₀.rank :=
      Matrix.rank_map A₀ (algebraMap K F)
    rw [hA₀_map] at hreq
    rwa [← hreq]
  obtain ⟨U₀, N₀, hU₀, hN₀, hA₀_eq⟩ :=
    (isUnit_add_pow_eq_zero_iff hk A₀).mpr hrank₀
  have hdecomp₀ : IsTorsionNilpotentDecomp A₀ k :=
    ⟨U₀, N₀, isOfFinOrder_of_isUnit_finite hU₀, hN₀, hA₀_eq⟩
  rw [← hA₀_map]
  exact isTorsionNilpotentDecomp_map (algebraMap K F) hdecomp₀

/-- **Theorem 2.8**: over a field `F` of prime characteristic `p`,
for any `n : ℕ` and `1 ≤ k`, if `A : Matrix (Fin n) (Fin n) F` satisfies `n ≤ k * A.rank` and
every coefficient of `A.charpoly` is algebraic over the prime subfield `(⊥ : Subfield F)`, then
`A` decomposes as `A = T + N` with `T` torsion (`IsOfFinOrder T`) and `N ^ k = 0`. -/
theorem decomp_of_algebraic_charpoly_charP {n k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    {F : Type*} [Field F] [CharP F p] {A : Matrix (Fin n) (Fin n) F}
    (hrank : n ≤ k * A.rank)
    (halg : ∀ m : ℕ, IsAlgebraic (⊥ : Subfield F) (A.charpoly.coeff m)) :
    IsTorsionNilpotentDecomp A k := by
  classical
  obtain ⟨s, q, e, hsum, hqe, hsim⟩ := Matrix.exists_isSimilar_sigmaBlockDiag_companion A
  let r : Fin s → ℕ := fun i ↦ (q i ^ e i).natDegree
  let C : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) F :=
    fun i ↦ Matrix.companion (r i) (q i ^ e i)
  let B : Matrix (Fin n) (Fin n) F := Matrix.sigmaBlockDiag r hsum C
  have hB_rank : B.rank = A.rank := hsim.rank_eq.symm
  have hB_charpoly : B.charpoly = ∏ i : Fin s, (q i ^ e i) := by
    rw [show B = Matrix.sigmaBlockDiag r hsum C from rfl, Matrix.sigmaBlockDiag_def,
      Matrix.charpoly_reindex, Matrix.charpoly_blockDiagonal']
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmonic : (q i ^ e i).Monic := (hqe i).1.pow (e i)
    exact Matrix.charpoly_companion hmonic (Polynomial.degree_eq_natDegree hmonic.ne_zero)
  have hA_charpoly : A.charpoly = ∏ i : Fin s, (q i ^ e i) :=
    hsim.charpoly_eq.trans hB_charpoly
  have hq_alg : ∀ (i : Fin s) (m : ℕ), IsAlgebraic (⊥ : Subfield F) ((q i ^ e i).coeff m) := by
    intro i
    have hdvd : q i ^ e i ∣ A.charpoly := by
      rw [hA_charpoly]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact isAlgebraic_coeff_of_dvd A.charpoly_monic ((hqe i).1.pow (e i)) hdvd halg
  have hB_alg : ∀ a b : Fin n, IsAlgebraic (⊥ : Subfield F) (B a b) := by
    intro a b
    rw [show B = Matrix.sigmaBlockDiag r hsum C from rfl, Matrix.sigmaBlockDiag_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · simp only [C, Matrix.companion_apply]
      split_ifs
      · exact isAlgebraic_iff_isIntegral.mpr isIntegral_one
      · exact isAlgebraic_iff_isIntegral.mpr isIntegral_zero
      · exact isAlgebraic_iff_isIntegral.mpr
          (isAlgebraic_iff_isIntegral.mp (hq_alg _ _)).neg
    · exact isAlgebraic_iff_isIntegral.mpr isIntegral_zero
  have hB_decomp : IsTorsionNilpotentDecomp B k :=
    decomp_of_algebraic_entries_charP hk hp (hB_rank ▸ hrank) hB_alg
  exact isTorsionNilpotentDecomp_of_isSimilar hsim hB_decomp

/-- **Theorem 2.8 (nilpotent corollary)**: over a field `F` of
prime characteristic `p`, for any `n : ℕ` and `1 ≤ k`, every nilpotent matrix
`A : Matrix (Fin n) (Fin n) F` with `n ≤ k * A.rank` decomposes as `A = T + N` with `T` torsion
(`IsOfFinOrder T`) and `N ^ k = 0`. -/
theorem decomp_of_isNilpotent_charP {n k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    {F : Type*} [Field F] [CharP F p] {A : Matrix (Fin n) (Fin n) F}
    (hrank : n ≤ k * A.rank) (hnil : IsNilpotent A) :
    IsTorsionNilpotentDecomp A k := by
  have hchar : A.charpoly = Polynomial.X ^ n := by
    have hsub := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
    rw [Fintype.card_fin] at hsub
    exact sub_eq_zero.mp (IsReduced.eq_zero _ hsub)
  refine decomp_of_algebraic_charpoly_charP hk hp hrank fun m ↦ ?_
  rw [hchar, Polynomial.coeff_X_pow]
  split_ifs
  · exact isAlgebraic_iff_isIntegral.mpr isIntegral_one
  · exact isAlgebraic_iff_isIntegral.mpr isIntegral_zero

end MainResults

end Papers.arxiv_2301_06106

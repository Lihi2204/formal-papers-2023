module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finsupp.Lex
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Resultant Ideal and Elimination Characterization

This module formalizes the foundational objects and elimination properties of the resultant ideal
$I_{d,n}$ of $n$ univariate polynomials of degree $d$, following Section 1 of Conner, Michałek,
Schindler, and Szendrői (`arXiv:2306.02085`).

## Main declarations

- `Papers.«arxiv-2306.02085».CoeffVar`, `Papers.«arxiv-2306.02085».CoeffRing`: coefficient variable
  indices `Fin n × Fin (d + 1)` and the multivariate polynomial ring $K[a_{i,j}]$.
- `Papers.«arxiv-2306.02085».genericPoly`: the generic univariate polynomial
  $f_i(x) = \sum_{j=0}^d a_{i,j} x^{d-j}$ in `(CoeffRing K n d)[X]`.
- `Papers.«arxiv-2306.02085».genericBinaryForm`: the generic homogenized binary form
  $g_i(x, y) = \sum_{j=0}^d a_{i,j} x^{d-j} y^j$.
- `Papers.«arxiv-2306.02085».resultantIdeal`: the elimination ideal
  $I_{d,n} = \langle f_1(x), \dots, f_n(x) \rangle \cap K[a_{i,j}]$.
- `Papers.«arxiv-2306.02085».elimParamAlgHom`, `Papers.«arxiv-2306.02085».elimParamCoeffAlgHom`,
  `Papers.«arxiv-2306.02085».ker_elimParamAlgHom_eq_span_genericPoly`,
  `Papers.«arxiv-2306.02085».resultantIdeal_eq_ker`,
  `Papers.«arxiv-2306.02085».isPrime_resultantIdeal`,
  `Papers.«arxiv-2306.02085».isRadical_resultantIdeal`,
  `Papers.«arxiv-2306.02085».isHomogeneous_resultantIdeal`: birational elimination parameterization
  expressing $I_{d,n}$ as the kernel of a $K$-algebra map into a polynomial ring, proving that
  $I_{d,n}$ is prime, radical, and homogeneous.
- Affine common-root characterizations: `mem_zeroLocus_resultantIdeal_of_exists_commonRoot`,
  `exists_commonRoot_or_leadingCoeff_eq_zero_of_mem_zeroLocus_resultantIdeal`.
- Projective common-root characterization:
  `exists_commonHomogRoot_iff_mem_zeroLocus_resultantIdeal`.

## Source correspondence

- `main.tex` (Section 1, `\label{eq:system}`, lines 52–95):
  - Generic univariate system `\eqref{eq:system}`: `genericPoly`, `genericBinaryForm`.
  - Resultant ideal $I_{d,n}$: `resultantIdeal`, `isPrime_resultantIdeal`,
    `isRadical_resultantIdeal`, `isHomogeneous_resultantIdeal`.
  - Resultant properties (a) and (b) (Introduction, items (a)–(b)):
    `mem_zeroLocus_resultantIdeal_of_exists_commonRoot`,
    `exists_commonRoot_or_leadingCoeff_eq_zero_of_mem_zeroLocus_resultantIdeal`,
    `exists_commonHomogRoot_iff_mem_zeroLocus_resultantIdeal`.

-/

@[expose] public section

namespace Papers.arxiv_2306_02085

/-! ### 1. Generic univariate polynomials, binary forms, and the resultant ideal -/

/-- Variable indices `(i, j)` for the coefficients `a_{i,j}` of `n` univariate polynomials of
degree `d`, where `i : Fin n` indexes the polynomial and `j : Fin (d + 1)` indexes the
coefficient of `x ^ (d - j)`. -/
abbrev CoeffVar (n d : ℕ) := Fin n × Fin (d + 1)

/-- The polynomial ring `K[a_{i,j}]` in the `n * (d + 1)` generic coefficients. -/
abbrev CoeffRing (K : Type*) [CommSemiring K] (n d : ℕ) := MvPolynomial (CoeffVar n d) K

section GenericObjects

variable (K : Type*) [CommSemiring K] (n d : ℕ)

/-- The `i`-th generic univariate polynomial
`f_i(x) = a_{i,0} x^d + a_{i,1} x^{d-1} + ... + a_{i,d}` over `CoeffRing K n d`. -/
noncomputable def genericPoly (i : Fin n) : Polynomial (CoeffRing K n d) :=
  ∑ j : Fin (d + 1), Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j))

/-- Unfolding equation for `genericPoly`. -/
theorem genericPoly_def (i : Fin n) :
    genericPoly K n d i =
      ∑ j : Fin (d + 1), Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j)) := rfl

/-- Coefficient of `x ^ k` in `genericPoly K n d i` for `k ≤ d`. -/
@[simp]
theorem coeff_genericPoly_of_le (i : Fin n) {k : ℕ} (hk : k ≤ d) :
    (genericPoly K n d i).coeff k =
      MvPolynomial.X (i, ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩) := by
  have hsum : ∀ s : Finset (Fin (d + 1)),
      (∑ j ∈ s, (Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j)) :
        Polynomial (CoeffRing K n d))).coeff k =
        ∑ j ∈ s, (Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j)) :
          Polynomial (CoeffRing K n d)).coeff k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [genericPoly, hsum]
  rw [Finset.sum_eq_single ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩]
  · simp [Nat.sub_sub_self hk]
  · intro j _ hj
    refine Polynomial.coeff_monomial_of_ne _ ?_
    intro heq
    apply hj
    ext
    dsimp only
    omega
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Coefficient of `x ^ k` in `genericPoly K n d i` vanishes for `d < k`. -/
@[simp]
theorem coeff_genericPoly_of_gt (i : Fin n) {k : ℕ} (hk : d < k) :
    (genericPoly K n d i).coeff k = 0 := by
  have hsum : ∀ s : Finset (Fin (d + 1)),
      (∑ j ∈ s, (Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j)) :
        Polynomial (CoeffRing K n d))).coeff k =
        ∑ j ∈ s, (Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j)) :
          Polynomial (CoeffRing K n d)).coeff k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [genericPoly, hsum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  refine Polynomial.coeff_monomial_of_ne _ ?_
  intro heq
  omega

/-- General coefficient formula for `genericPoly K n d i`. -/
theorem coeff_genericPoly (i : Fin n) (k : ℕ) :
    (genericPoly K n d i).coeff k =
      if k ≤ d then MvPolynomial.X (i, ⟨d - k, Nat.lt_succ_of_le (Nat.sub_le d k)⟩)
      else 0 := by
  split_ifs with hk
  · exact coeff_genericPoly_of_le K n d i hk
  · exact coeff_genericPoly_of_gt K n d i (Nat.lt_of_not_le hk)

/-- The degree of `genericPoly K n d i` is at most `d`. -/
theorem natDegree_genericPoly_le (i : Fin n) :
    (genericPoly K n d i).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  exact coeff_genericPoly_of_gt K n d i hk

/-- Evaluating `genericPoly K n d i` along a ring homomorphism `f` at `x`. -/
@[simp]
theorem eval₂_genericPoly {S : Type*} [Semiring S] (f : CoeffRing K n d →+* S) (x : S)
    (i : Fin n) :
    Polynomial.eval₂ f x (genericPoly K n d i) =
      ∑ j : Fin (d + 1), f (MvPolynomial.X (i, j)) * x ^ (d - j.1) := by
  have hsum : ∀ s : Finset (Fin (d + 1)),
      Polynomial.eval₂ f x (∑ j ∈ s, Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j))) =
        ∑ j ∈ s, Polynomial.eval₂ f x (Polynomial.monomial (d - j.1) (MvPolynomial.X (i, j))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [genericPoly, hsum]
  simp only [Polynomial.eval₂_monomial]

/-- Evaluating `genericPoly K n d i` at `x : CoeffRing K n d`. -/
@[simp]
theorem eval_genericPoly (x : CoeffRing K n d) (i : Fin n) :
    Polynomial.eval x (genericPoly K n d i) =
      ∑ j : Fin (d + 1), MvPolynomial.X (i, j) * x ^ (d - j.1) := by
  simpa using eval₂_genericPoly K n d (RingHom.id _) x i

/-- Specializing the coefficients of `genericPoly K n d i` at `a : CoeffVar n d → K` and
evaluating at `x : K`. -/
@[simp]
theorem eval_map_eval_genericPoly (a : CoeffVar n d → K) (x : K) (i : Fin n) :
    Polynomial.eval x ((genericPoly K n d i).map (MvPolynomial.eval a)) =
      ∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) := by
  rw [Polynomial.eval_map, eval₂_genericPoly]
  simp

/-- The `i`-th generic homogenized binary form
`g_i(x, y) = a_{i,0} x^d + a_{i,1} x^{d-1} y + ... + a_{i,d} y^d` in
`MvPolynomial (Fin 2 ⊕ CoeffVar n d) K`, where `Sum.inl 0` is `x` and `Sum.inl 1` is `y`. -/
noncomputable def genericBinaryForm (i : Fin n) :
    MvPolynomial (Fin 2 ⊕ CoeffVar n d) K :=
  ∑ j : Fin (d + 1),
    MvPolynomial.X (Sum.inr (i, j)) * MvPolynomial.X (Sum.inl 0) ^ (d - j.1) *
      MvPolynomial.X (Sum.inl 1) ^ j.1

/-- Unfolding equation for `genericBinaryForm`. -/
theorem genericBinaryForm_def (i : Fin n) :
    genericBinaryForm K n d i =
      ∑ j : Fin (d + 1),
        MvPolynomial.X (Sum.inr (i, j)) * MvPolynomial.X (Sum.inl 0) ^ (d - j.1) *
          MvPolynomial.X (Sum.inl 1) ^ j.1 := rfl

/-- Evaluating `genericBinaryForm K n d i` at `v : Fin 2 ⊕ CoeffVar n d → K`. -/
@[simp]
theorem eval_genericBinaryForm (v : Fin 2 ⊕ CoeffVar n d → K) (i : Fin n) :
    MvPolynomial.eval v (genericBinaryForm K n d i) =
      ∑ j : Fin (d + 1), v (Sum.inr (i, j)) * v (Sum.inl 0) ^ (d - j.1) * v (Sum.inl 1) ^ j.1 := by
  rw [genericBinaryForm, map_sum]
  simp

/-- Evaluating `genericBinaryForm K n d i` at `Sum.elim xy a`. -/
theorem eval_sumElim_genericBinaryForm (xy : Fin 2 → K) (a : CoeffVar n d → K) (i : Fin n) :
    MvPolynomial.eval (Sum.elim xy a) (genericBinaryForm K n d i) =
      ∑ j : Fin (d + 1), a (i, j) * xy 0 ^ (d - j.1) * xy 1 ^ j.1 := by
  simp

/-- `genericBinaryForm K n d i` is homogeneous of total degree `d + 1` in `(x, y, a_{i,j})`. -/
theorem isHomogeneous_genericBinaryForm (i : Fin n) :
    (genericBinaryForm K n d i).IsHomogeneous (d + 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have h1 : (MvPolynomial.X (Sum.inr (i, j)) : MvPolynomial (Fin 2 ⊕ CoeffVar n d) K).IsHomogeneous
      1 := MvPolynomial.isHomogeneous_X K _
  have h2 : ((MvPolynomial.X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ CoeffVar n d) K) ^
      (d - j.1)).IsHomogeneous (1 * (d - j.1)) :=
    (MvPolynomial.isHomogeneous_X K _).pow (d - j.1)
  have h3 : ((MvPolynomial.X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ CoeffVar n d) K) ^
      j.1).IsHomogeneous (1 * j.1) :=
    (MvPolynomial.isHomogeneous_X K _).pow j.1
  convert (h1.mul h2).mul h3 using 1
  omega

end GenericObjects

/-- The resultant ideal `I_{d,n} ◁ K[a_{i,j}]`, obtained by eliminating the variable `x` from the
ideal generated by `genericPoly K n d 0, ..., genericPoly K n d (n - 1)` in
`Polynomial (CoeffRing K n d)`. -/
noncomputable def resultantIdeal (K : Type*) [CommRing K] (n d : ℕ) : Ideal (CoeffRing K n d) :=
  Ideal.comap Polynomial.C (Ideal.span (Set.range (genericPoly K n d)))

/-- Unfolding equation for `resultantIdeal`. -/
theorem resultantIdeal_def (K : Type*) [CommRing K] (n d : ℕ) :
    resultantIdeal K n d =
      Ideal.comap Polynomial.C (Ideal.span (Set.range (genericPoly K n d))) := rfl

/-- Membership in `resultantIdeal K n d`. -/
theorem mem_resultantIdeal_iff (K : Type*) [CommRing K] (n d : ℕ) (P : CoeffRing K n d) :
    P ∈ resultantIdeal K n d ↔ Polynomial.C P ∈ Ideal.span (Set.range (genericPoly K n d)) :=
  Iff.rfl

/-! ### 2. Elimination parameterization and ideal properties -/

section EliminationParam

variable (K : Type*) [CommRing K] (n d : ℕ)

/-- The `K`-algebra homomorphism on `CoeffRing K n d` parameterizing the generic root locus by
solving each `f_i(x) = 0` for `a_{i,d} = - ∑_{j < d} a_{i,j} x^{d-j}`, where `none` represents
`x` and `some (i, j)` represents `a_{i,j}` for `j < d`. -/
noncomputable def elimParamCoeffAlgHom :
    CoeffRing K n d →ₐ[K] MvPolynomial (Option (Fin n × Fin d)) K :=
  MvPolynomial.aeval fun v : CoeffVar n d ↦
    if hv : v.2.1 < d then
      MvPolynomial.X (some (v.1, ⟨v.2.1, hv⟩))
    else
      -∑ j : Fin d, MvPolynomial.X (some (v.1, j)) * MvPolynomial.X none ^ (d - j.1)

/-- Action of `elimParamCoeffAlgHom` on `X (i, j)` when `j.1 < d`. -/
@[simp]
theorem elimParamCoeffAlgHom_X_of_lt (i : Fin n) (j : Fin (d + 1)) (hj : j.1 < d) :
    elimParamCoeffAlgHom K n d (MvPolynomial.X (i, j)) =
      MvPolynomial.X (some (i, ⟨j.1, hj⟩)) := by
  simp [elimParamCoeffAlgHom, hj]

/-- Action of `elimParamCoeffAlgHom` on the constant coefficient `X (i, ⟨d, _⟩)`. -/
@[simp]
theorem elimParamCoeffAlgHom_X_last (i : Fin n) :
    elimParamCoeffAlgHom K n d (MvPolynomial.X (i, ⟨d, Nat.lt_succ_self d⟩)) =
      -∑ j : Fin d, MvPolynomial.X (some (i, j)) * MvPolynomial.X none ^ (d - j.1) := by
  simp [elimParamCoeffAlgHom]

/-- Extension of `elimParamCoeffAlgHom` to `Polynomial (CoeffRing K n d)` sending
`Polynomial.X ↦ MvPolynomial.X none`. -/
noncomputable def elimParamAlgHom :
    Polynomial (CoeffRing K n d) →ₐ[K] MvPolynomial (Option (Fin n × Fin d)) K where
  toRingHom :=
    Polynomial.eval₂RingHom (elimParamCoeffAlgHom K n d).toRingHom (MvPolynomial.X none)
  commutes' c := by
    simp

/-- `elimParamAlgHom` sends `Polynomial.X` to `MvPolynomial.X none`. -/
@[simp]
theorem elimParamAlgHom_X :
    elimParamAlgHom K n d Polynomial.X = MvPolynomial.X none := by
  simp [elimParamAlgHom]

/-- `elimParamAlgHom` restricts on `Polynomial.C` to `elimParamCoeffAlgHom`. -/
@[simp]
theorem elimParamAlgHom_C (P : CoeffRing K n d) :
    elimParamAlgHom K n d (Polynomial.C P) = elimParamCoeffAlgHom K n d P := by
  simp [elimParamAlgHom]

/-- `elimParamAlgHom` annihilates every generic polynomial `genericPoly K n d i`. -/
@[simp]
theorem elimParamAlgHom_genericPoly (i : Fin n) :
    elimParamAlgHom K n d (genericPoly K n d i) = 0 := by
  rw [genericPoly, Fin.sum_univ_castSucc, map_add, map_sum]
  have hhead :
      ∑ j : Fin d,
        elimParamAlgHom K n d
          (Polynomial.monomial (d - j.castSucc.1) (MvPolynomial.X (i, j.castSucc))) =
      ∑ j : Fin d, MvPolynomial.X (some (i, j)) * MvPolynomial.X none ^ (d - j.1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, elimParamAlgHom_C,
      elimParamAlgHom_X, elimParamCoeffAlgHom_X_of_lt K n d i j.castSucc j.2]
    rfl
  have hlast :
      elimParamAlgHom K n d
        (Polynomial.monomial (d - (Fin.last d).1) (MvPolynomial.X (i, Fin.last d))) =
      -∑ j : Fin d, MvPolynomial.X (some (i, j)) * MvPolynomial.X none ^ (d - j.1) := by
    have hfin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
    rw [hfin, Nat.sub_self, Polynomial.monomial_zero_left, elimParamAlgHom_C,
      elimParamCoeffAlgHom_X_last]
  rw [hhead, hlast, add_neg_cancel]

private noncomputable def elimParamSectionAlgHom :
    MvPolynomial (Option (Fin n × Fin d)) K →ₐ[K] Polynomial (CoeffRing K n d) :=
  MvPolynomial.aeval fun v : Option (Fin n × Fin d) ↦
    match v with
    | none => Polynomial.X
    | some p => Polynomial.C (MvPolynomial.X (p.1, p.2.castSucc))

private lemma coeff_sub_section_elimParamAlgHom_mem_span (P : CoeffRing K n d) :
    Polynomial.C P - elimParamSectionAlgHom K n d (elimParamAlgHom K n d (Polynomial.C P)) ∈
      Ideal.span (Set.range (genericPoly K n d)) := by
  set I := Ideal.span (Set.range (genericPoly K n d))
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : Polynomial.C (MvPolynomial.C a : CoeffRing K n d) =
        algebraMap K (Polynomial (CoeffRing K n d)) a := by
      simp
    rw [hC, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact I.zero_mem
  | add p q hp hq =>
    rw [Polynomial.C_add, map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p v ih =>
    rcases v with ⟨i, j⟩
    have hdecomp :
        Polynomial.C (p * MvPolynomial.X (i, j)) -
          elimParamSectionAlgHom K n d
            (elimParamAlgHom K n d (Polynomial.C (p * MvPolynomial.X (i, j)))) =
        (Polynomial.C p - elimParamSectionAlgHom K n d
          (elimParamAlgHom K n d (Polynomial.C p))) * Polynomial.C (MvPolynomial.X (i, j)) +
        elimParamSectionAlgHom K n d (elimParamAlgHom K n d (Polynomial.C p)) *
          (Polynomial.C (MvPolynomial.X (i, j)) -
            elimParamSectionAlgHom K n d
              (elimParamAlgHom K n d (Polynomial.C (MvPolynomial.X (i, j))))) := by
      rw [Polynomial.C_mul, map_mul, map_mul]
      ring
    rw [hdecomp]
    refine I.add_mem (I.mul_mem_right _ ih) (I.mul_mem_left _ ?_)
    by_cases hj : j.1 < d
    · have hj_eq : (⟨j.1, hj⟩ : Fin d).castSucc = j := by ext; rfl
      simp [elimParamSectionAlgHom, hj, hj_eq]
    · have hj_last : j = ⟨d, Nat.lt_succ_self d⟩ := by
        ext
        dsimp only
        omega
      subst hj_last
      have hsec :
          elimParamSectionAlgHom K n d
            (elimParamAlgHom K n d
              (Polynomial.C (MvPolynomial.X (i, ⟨d, Nat.lt_succ_self d⟩)))) =
          -∑ r : Fin d,
            Polynomial.C (MvPolynomial.X (i, r.castSucc)) * Polynomial.X ^ (d - r.1) := by
        simp [elimParamSectionAlgHom]
      rw [hsec, sub_neg_eq_add]
      have hgen :
          Polynomial.C (MvPolynomial.X (i, ⟨d, Nat.lt_succ_self d⟩)) +
            ∑ r : Fin d,
              Polynomial.C (MvPolynomial.X (i, r.castSucc)) * Polynomial.X ^ (d - r.1) =
          genericPoly K n d i := by
        rw [genericPoly, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial]
          rfl
        · have hfin : (Fin.last d : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := rfl
          rw [hfin, Nat.sub_self, Polynomial.monomial_zero_left]
      rw [hgen]
      exact Ideal.subset_span ⟨i, rfl⟩

private lemma sub_section_elimParamAlgHom_mem_span (F : Polynomial (CoeffRing K n d)) :
    F - elimParamSectionAlgHom K n d (elimParamAlgHom K n d F) ∈
      Ideal.span (Set.range (genericPoly K n d)) := by
  set I := Ideal.span (Set.range (genericPoly K n d))
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | monomial k P =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      elimParamAlgHom_X]
    have hX : elimParamSectionAlgHom K n d (MvPolynomial.X none) = Polynomial.X := by
      simp [elimParamSectionAlgHom]
    rw [hX, ← sub_mul]
    exact I.mul_mem_right _ (coeff_sub_section_elimParamAlgHom_mem_span K n d P)

/-- The kernel of `elimParamAlgHom K n d` is generated by the generic polynomials
`genericPoly K n d 0, ..., genericPoly K n d (n - 1)`. -/
theorem ker_elimParamAlgHom_eq_span_genericPoly :
    RingHom.ker (elimParamAlgHom K n d).toRingHom = Ideal.span (Set.range (genericPoly K n d)) := by
  refine le_antisymm ?_ ?_
  · intro F hF
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hF
    have hsub := sub_section_elimParamAlgHom_mem_span K n d F
    rw [hF, map_zero, sub_zero] at hsub
    exact hsub
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact elimParamAlgHom_genericPoly K n d i

/-- The resultant ideal `resultantIdeal K n d` is the kernel of
`(elimParamAlgHom K n d).toRingHom.comp Polynomial.C`. -/
theorem resultantIdeal_eq_ker :
    resultantIdeal K n d =
      RingHom.ker ((elimParamAlgHom K n d).toRingHom.comp Polynomial.C) := by
  rw [resultantIdeal, ← ker_elimParamAlgHom_eq_span_genericPoly]
  ext P
  simp [RingHom.mem_ker]

/-- Equivalently, `resultantIdeal K n d` is the kernel of `elimParamCoeffAlgHom K n d`. -/
theorem resultantIdeal_eq_ker_coeff :
    resultantIdeal K n d = RingHom.ker (elimParamCoeffAlgHom K n d).toRingHom := by
  rw [resultantIdeal_eq_ker]
  ext P
  simp [RingHom.mem_ker]

/-- Over an integral domain `K`, `resultantIdeal K n d` is a prime ideal. -/
theorem isPrime_resultantIdeal [IsDomain K] :
    (resultantIdeal K n d).IsPrime := by
  rw [resultantIdeal_eq_ker_coeff]
  exact RingHom.ker_isPrime _

/-- Over an integral domain `K`, `resultantIdeal K n d` is a radical ideal. -/
theorem isRadical_resultantIdeal [IsDomain K] :
    (resultantIdeal K n d).IsRadical :=
  (isPrime_resultantIdeal K n d).isRadical

private def someWeight (n d : ℕ) : Option (Fin n × Fin d) → ℕ
  | none => 0
  | some _ => 1

private lemma elimParamCoeffAlgHom_X_isWeightedHomogeneous (v : CoeffVar n d) :
    MvPolynomial.IsWeightedHomogeneous (someWeight n d)
      (elimParamCoeffAlgHom K n d (MvPolynomial.X v)) 1 := by
  rcases v with ⟨i, j⟩
  by_cases hj : j.1 < d
  · rw [elimParamCoeffAlgHom_X_of_lt K n d i j hj]
    simpa [someWeight] using
      MvPolynomial.isWeightedHomogeneous_X K (someWeight n d) (some (i, ⟨j.1, hj⟩))
  · have hj_last : j = ⟨d, Nat.lt_succ_self d⟩ := by
      ext
      dsimp only
      omega
    subst hj_last
    rw [elimParamCoeffAlgHom_X_last]
    refine (MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 1 fun r _ ↦ ?_).neg
    have h1 : MvPolynomial.IsWeightedHomogeneous (someWeight n d)
        (MvPolynomial.X (some (i, r)) : MvPolynomial (Option (Fin n × Fin d)) K) 1 := by
      simpa [someWeight] using MvPolynomial.isWeightedHomogeneous_X K (someWeight n d) (some (i, r))
    have h2 : MvPolynomial.IsWeightedHomogeneous (someWeight n d)
        ((MvPolynomial.X none : MvPolynomial (Option (Fin n × Fin d)) K) ^ (d - r.1)) 0 := by
      simpa [someWeight] using
        (MvPolynomial.isWeightedHomogeneous_X K (someWeight n d) none).pow (d - r.1)
    simpa using h1.mul h2

private lemma elimParamCoeffAlgHom_monomial_isWeightedHomogeneous
    (e : CoeffVar n d →₀ ℕ) (c : K) :
    MvPolynomial.IsWeightedHomogeneous (someWeight n d)
      (elimParamCoeffAlgHom K n d (MvPolynomial.monomial e c)) e.degree := by
  have hc_mul : MvPolynomial.monomial e c = MvPolynomial.C c * MvPolynomial.monomial e 1 := by
    rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← zero_add e.degree]
  refine (MvPolynomial.isWeightedHomogeneous_C (someWeight n d) c).mul ?_
  induction e using Finsupp.induction with
  | zero =>
    simpa using MvPolynomial.isWeightedHomogeneous_one K (someWeight n d)
  | single_add v k f _ _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single v k + f) (1 : K) =
        MvPolynomial.monomial (Finsupp.single v k) 1 * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, map_mul, map_add Finsupp.degree, Finsupp.degree_single,
      ← MvPolynomial.X_pow_eq_monomial, map_pow, add_comm]
    have hv := (elimParamCoeffAlgHom_X_isWeightedHomogeneous K n d v).pow k
    rw [smul_eq_mul, mul_one] at hv
    have ih' := ih (by rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one])
    rw [add_comm]
    exact hv.mul ih'

private lemma elimParamCoeffAlgHom_homogeneousComponent (m : ℕ) (P : CoeffRing K n d) :
    elimParamCoeffAlgHom K n d (MvPolynomial.homogeneousComponent m P) =
      MvPolynomial.weightedHomogeneousComponent (someWeight n d) m
        (elimParamCoeffAlgHom K n d P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.isHomogeneous_monomial c (rfl : e.degree = e.degree))]
    split_ifs with hm
    · subst hm
      rw [MvPolynomial.weightedHomogeneousComponent_of_mem
        (elimParamCoeffAlgHom_monomial_isWeightedHomogeneous K n d e c),
        ite_eq_left rfl]
    · rw [map_zero, MvPolynomial.weightedHomogeneousComponent_of_mem
        (elimParamCoeffAlgHom_monomial_isWeightedHomogeneous K n d e c),
        ite_eq_right hm]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `resultantIdeal K n d` is a homogeneous ideal with respect to the standard total-degree
grading on `CoeffRing K n d`. -/
theorem isHomogeneous_resultantIdeal :
    (resultantIdeal K n d).IsHomogeneous (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K) := by
  intro m P hP
  have hcomp :
      ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K) P m :
        MvPolynomial.homogeneousSubmodule (CoeffVar n d) K m) : CoeffRing K n d) =
      MvPolynomial.homogeneousComponent m P :=
    MvPolynomial.decomposition.decompose'_apply P m
  rw [hcomp]
  rw [resultantIdeal_eq_ker_coeff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at hP ⊢
  rw [elimParamCoeffAlgHom_homogeneousComponent, hP, map_zero]

end EliminationParam

/-! ### 3. Common roots and zero locus characterization (properties (a) and (b)) -/

section CommonRoots

/-- **Resultant property (a)**: if the polynomials `f_i(x) = ∑ j, a_{i,j} x^{d-j}` admit a
common root `x ∈ K`, then `a` lies in the zero locus of `resultantIdeal K n d`. -/
theorem mem_zeroLocus_resultantIdeal_of_exists_commonRoot (K : Type*) [CommRing K]
    {n d : ℕ} {a : CoeffVar n d → K}
    (hroot : ∃ x : K, ∀ i : Fin n, ∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) = 0) :
    ∀ P ∈ resultantIdeal K n d, MvPolynomial.eval a P = 0 := by
  obtain ⟨x, hx⟩ := hroot
  let ev : Polynomial (CoeffRing K n d) →+* K :=
    Polynomial.eval₂RingHom (MvPolynomial.eval a) x
  have hle : Ideal.span (Set.range (genericPoly K n d)) ≤ RingHom.ker ev := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change Polynomial.eval₂ (MvPolynomial.eval a) x (genericPoly K n d i) = 0
    rw [eval₂_genericPoly]
    simpa using hx i
  intro P hP
  have hmem : Polynomial.C P ∈ RingHom.ker ev := hle hP
  rw [RingHom.mem_ker] at hmem
  simpa [ev] using hmem

/-- **Resultant property (b)**: over an algebraically closed field `K` (with `1 ≤ n` and `1 ≤ d`),
if `a` lies in the zero locus of `resultantIdeal K n d`, then either the polynomials `f_i(x)`
admit a common root in `K` or all leading coefficients `a_{i,0}` vanish. -/
theorem exists_commonRoot_or_leadingCoeff_eq_zero_of_mem_zeroLocus_resultantIdeal
    (K : Type*) [Field K] [IsAlgClosed K] {n d : ℕ} (_hn : 1 ≤ n) (hd : 1 ≤ d)
    (a : CoeffVar n d → K)
    (ha : ∀ P ∈ resultantIdeal K n d, MvPolynomial.eval a P = 0) :
    (∃ x : K, ∀ i : Fin n, ∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) = 0) ∨
      (∀ i : Fin n, a (i, ⟨0, Nat.zero_lt_succ d⟩) = 0) := by
  by_cases hlead : ∀ i : Fin n, a (i, ⟨0, Nat.zero_lt_succ d⟩) = 0
  · exact Or.inr hlead
  · left
    push Not at hlead
    obtain ⟨i₀, hi₀⟩ := hlead
    let A := MvPolynomial (Option (Fin n × Fin d)) K
    let φ₀ : CoeffRing K n d →+* A := (elimParamCoeffAlgHom K n d).toRingHom
    let R₀ : Subring A := φ₀.range
    have hker : RingHom.ker φ₀ ≤ RingHom.ker (MvPolynomial.eval a) := by
      intro P hP
      rw [RingHom.mem_ker] at hP ⊢
      exact ha P (by rw [resultantIdeal_eq_ker_coeff]; exact hP)
    let ψ₀ : R₀ →+* K :=
      { toFun := fun y ↦ MvPolynomial.eval a y.2.choose
        map_one' := by
          have heq : φ₀ (1 : R₀).2.choose = φ₀ 1 := (1 : R₀).2.choose_spec.trans (map_one φ₀).symm
          have hsub : (1 : R₀).2.choose - 1 ∈ RingHom.ker φ₀ := by
            rw [RingHom.mem_ker, map_sub, heq, sub_self]
          have hsub0 := hker hsub
          rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hsub0
          exact hsub0
        map_mul' := fun y z ↦ by
          have heq : φ₀ (y * z).2.choose = φ₀ (y.2.choose * z.2.choose) := by
            rw [(y * z).2.choose_spec, map_mul, y.2.choose_spec, z.2.choose_spec]
            rfl
          have hsub : (y * z).2.choose - y.2.choose * z.2.choose ∈ RingHom.ker φ₀ := by
            rw [RingHom.mem_ker, map_sub, heq, sub_self]
          have hsub0 := hker hsub
          rw [RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at hsub0
          exact hsub0
        map_zero' := by
          have heq : φ₀ (0 : R₀).2.choose = φ₀ 0 := (0 : R₀).2.choose_spec.trans (map_zero φ₀).symm
          have hsub : (0 : R₀).2.choose - 0 ∈ RingHom.ker φ₀ := by
            rw [RingHom.mem_ker, map_sub, heq, sub_self]
          have hsub0 := hker hsub
          rw [RingHom.mem_ker, map_sub, map_zero, sub_zero] at hsub0
          exact hsub0
        map_add' := fun y z ↦ by
          have heq : φ₀ (y + z).2.choose = φ₀ (y.2.choose + z.2.choose) := by
            rw [(y + z).2.choose_spec, map_add, y.2.choose_spec, z.2.choose_spec]
            rfl
          have hsub : (y + z).2.choose - (y.2.choose + z.2.choose) ∈ RingHom.ker φ₀ := by
            rw [RingHom.mem_ker, map_sub, heq, sub_self]
          have hsub0 := hker hsub
          rw [RingHom.mem_ker, map_sub, map_add, sub_eq_zero] at hsub0
          exact hsub0 }
    have hψ₀_apply : ∀ P : CoeffRing K n d, ψ₀ ⟨φ₀ P, ⟨P, rfl⟩⟩ = MvPolynomial.eval a P := by
      intro P
      let y : R₀ := ⟨φ₀ P, ⟨P, rfl⟩⟩
      have hsub : y.2.choose - P ∈ RingHom.ker φ₀ := by
        rw [RingHom.mem_ker, map_sub, y.2.choose_spec, sub_self]
      have hsub0 := hker hsub
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hsub0
      exact hsub0
    let u₀ : R₀ := ⟨φ₀ (MvPolynomial.X (i₀, ⟨0, Nat.zero_lt_succ d⟩)),
      ⟨MvPolynomial.X (i₀, ⟨0, Nat.zero_lt_succ d⟩), rfl⟩⟩
    have hψ₀_u₀ : IsUnit (ψ₀ u₀) := by
      rw [hψ₀_apply, MvPolynomial.eval_X]
      exact isUnit_iff_ne_zero.mpr hi₀
    let R₁ := Localization.Away u₀
    let B := Localization.Away (u₀.1 : A)
    let ψ₁ : R₁ →+* K := IsLocalization.Away.lift u₀ hψ₀_u₀
    let ι : R₁ →+* B :=
      IsLocalization.map B R₀.subtype
        (Submonoid.powers_le.mpr
          ((Submonoid.mem_comap (f := R₀.subtype) (S := Submonoid.powers (u₀.1 : A))
            (x := u₀)).mpr (Submonoid.mem_powers (u₀.1 : A))))
    have hu₀_ne : u₀.1 ≠ 0 := by
      intro h0
      have hev := congr_arg (MvPolynomial.eval fun _ ↦ (1 : K)) h0
      change MvPolynomial.eval (fun _ ↦ (1 : K))
        (elimParamCoeffAlgHom K n d (MvPolynomial.X (i₀, ⟨0, Nat.zero_lt_succ d⟩))) = 0 at hev
      rw [elimParamCoeffAlgHom_X_of_lt K n d i₀ ⟨0, Nat.zero_lt_succ d⟩ hd] at hev
      simp at hev
    have hι_inj : Function.Injective ι := by
      rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [Ideal.mem_bot]
      rw [RingHom.mem_ker] at hx
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u₀) x
      dsimp only at hx
      obtain ⟨m, hm⟩ := s.2
      have hs_eq : s = ⟨u₀ ^ m, ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      subst hs_eq
      rw [IsLocalization.map_mk'] at hx
      obtain ⟨c, hc⟩ :=
        (@IsLocalization.mk'_eq_zero_iff A _ (Submonoid.powers u₀.1) B _ _ _
          (r : A) ⟨u₀.1 ^ m, ⟨m, rfl⟩⟩).mp hx
      obtain ⟨k, hk⟩ := c.2
      have hk' : u₀.1 ^ k * (r : A) = 0 := by rwa [← hk] at hc
      rcases mul_eq_zero.mp hk' with hpow0 | hr0
      · exact absurd (eq_zero_of_pow_eq_zero hpow0) hu₀_ne
      · have hr_eq : r = 0 := Subtype.ext hr0
        subst hr_eq
        exact IsLocalization.mk'_zero _
    let _ : Algebra R₁ B := ι.toAlgebra
    have hint_t : IsIntegral R₁ (algebraMap A B (MvPolynomial.X none)) := by
      let inv_u₀ : R₁ := IsLocalization.Away.invSelf u₀
      have hinv_mul : inv_u₀ * algebraMap R₀ R₁ u₀ = 1 := by
        simp [inv_u₀, IsLocalization.Away.invSelf]
      let c : Fin (d + 1) → R₁ := fun j ↦
        inv_u₀ * algebraMap R₀ R₁
          ⟨φ₀ (MvPolynomial.X (i₀, j)), ⟨MvPolynomial.X (i₀, j), rfl⟩⟩
      let H : Polynomial R₁ := ∑ j : Fin (d + 1), Polynomial.monomial (d - j.1) (c j)
      have hH_coeff : ∀ k : ℕ, H.coeff k =
          ∑ j : Fin (d + 1), (Polynomial.monomial (d - j.1) (c j) : Polynomial R₁).coeff k := by
        intro k
        have hsum : ∀ s : Finset (Fin (d + 1)),
            (∑ j ∈ s, (Polynomial.monomial (d - j.1) (c j) : Polynomial R₁)).coeff k =
              ∑ j ∈ s, (Polynomial.monomial (d - j.1) (c j) : Polynomial R₁).coeff k := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]
        exact hsum Finset.univ
      refine ⟨H, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff]
        have hdeg : H.natDegree = d := by
          refine le_antisymm ?_ ?_
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
            rw [hH_coeff]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            refine Polynomial.coeff_monomial_of_ne _ ?_
            intro _
            omega
          · refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [hH_coeff, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
            · simp only [Nat.sub_zero, Polynomial.coeff_monomial_same, c]
              change inv_u₀ * algebraMap R₀ R₁ u₀ ≠ 0
              rw [hinv_mul]
              exact fun h10 ↦ (one_ne_zero : (1 : K) ≠ 0)
                (by simpa only [map_one, map_zero] using congr_arg ψ₁ h10)
            · intro j _ hj
              refine Polynomial.coeff_monomial_of_ne _ ?_
              intro heq
              apply hj
              ext
              dsimp only
              omega
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
        rw [hdeg, hH_coeff, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
        · simp only [Nat.sub_zero, Polynomial.coeff_monomial_same, c]
          exact hinv_mul
        · intro j _ hj
          refine Polynomial.coeff_monomial_of_ne _ ?_
          intro heq
          apply hj
          ext
          dsimp only
          omega
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · change Polynomial.eval₂RingHom ι (algebraMap A B (MvPolynomial.X none)) H = 0
        dsimp only [H]
        rw [map_sum]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        have hfactor :
            ∑ j : Fin (d + 1),
              ι (c j) * (algebraMap A B (MvPolynomial.X none)) ^ (d - j.1) =
            ι inv_u₀ * algebraMap A B
              (∑ j : Fin (d + 1),
                φ₀ (MvPolynomial.X (i₀, j)) * MvPolynomial.X none ^ (d - j.1)) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [c, map_mul, map_pow, mul_assoc]
          congr 1
          rw [IsLocalization.map_eq]
          rfl
        rw [hfactor]
        have hrel :
            ∑ j : Fin (d + 1),
              φ₀ (MvPolynomial.X (i₀, j)) * MvPolynomial.X none ^ (d - j.1) = 0 := by
          have hgen := elimParamAlgHom_genericPoly K n d i₀
          change Polynomial.eval₂ _ _ (genericPoly K n d i₀) = 0 at hgen
          rw [eval₂_genericPoly] at hgen
          exact hgen
        rw [hrel, map_zero, mul_zero]
    have hS_top : Algebra.adjoin R₁ ({algebraMap A B (MvPolynomial.X none)} : Set B) = ⊤ := by
      let S := Algebra.adjoin R₁ ({algebraMap A B (MvPolynomial.X none)} : Set B)
      rw [eq_top_iff]
      rintro b _
      obtain ⟨⟨y, s⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers u₀.1) b
      dsimp only at hb
      obtain ⟨m, hm⟩ := s.2
      have hs_eq : s = ⟨u₀.1 ^ m, ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      subst hs_eq
      rw [← hb]
      clear hb
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      have hinv : IsLocalization.mk' B (1 : A)
          (⟨u₀.1 ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers u₀.1) ∈ S := by
        have hpow : IsLocalization.mk' B (1 : A)
            (⟨u₀.1 ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers u₀.1) =
            ι (IsLocalization.mk' R₁ (1 : R₀)
              (⟨u₀ ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers u₀)) := by
          rw [IsLocalization.map_mk']
          rfl
        rw [hpow]
        exact S.algebraMap_mem _
      refine S.mul_mem ?_ hinv
      induction y using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap A B (MvPolynomial.C c) =
            ι (algebraMap R₀ R₁ ⟨φ₀ (MvPolynomial.C c), ⟨MvPolynomial.C c, rfl⟩⟩) := by
          rw [IsLocalization.map_eq]
          congr 1
          change MvPolynomial.C c = elimParamCoeffAlgHom K n d (MvPolynomial.C c)
          simp
        rw [hc]
        exact S.algebraMap_mem _
      | add _ _ hp hq =>
        rw [(algebraMap A B).map_add]
        exact S.add_mem hp hq
      | mul_X _ v hp =>
        rw [(algebraMap A B).map_mul]
        refine S.mul_mem hp ?_
        rcases v with _ | ⟨i, j⟩
        · exact Algebra.subset_adjoin (Set.mem_singleton _)
        · have hv : algebraMap A B (MvPolynomial.X (some (i, j))) =
              ι (algebraMap R₀ R₁
                ⟨φ₀ (MvPolynomial.X (i, j.castSucc)),
                  ⟨MvPolynomial.X (i, j.castSucc), rfl⟩⟩) := by
            rw [IsLocalization.map_eq]
            congr 1
            change MvPolynomial.X (some (i, j)) =
              elimParamCoeffAlgHom K n d (MvPolynomial.X (i, j.castSucc))
            rw [elimParamCoeffAlgHom_X_of_lt K n d i j.castSucc j.2]
            rfl
          rw [hv]
          exact S.algebraMap_mem _
    have hint_B : Algebra.IsIntegral R₁ B := by
      have hle : Algebra.adjoin R₁ ({algebraMap A B (MvPolynomial.X none)} : Set B) ≤
          integralClosure R₁ B :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hint_t)
      exact ⟨fun b ↦ hle (hS_top ▸ Algebra.mem_top)⟩
    let P := RingHom.ker ψ₁
    have _ : P.IsPrime := RingHom.ker_isPrime ψ₁
    have _ : IsDomain (R₁ ⧸ P) := Ideal.Quotient.isDomain P
    have hbot : (⊥ : Ideal B).under R₁ ≤ P := by
      rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
      change RingHom.ker ι ≤ P
      rw [(RingHom.injective_iff_ker_eq_bot ι).mp hι_inj]
      exact bot_le
    obtain ⟨Q, _, hQ_prime, hQ_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hbot
    let _ : Q.IsPrime := hQ_prime
    let _ : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
    have hQ_comap : Q.comap (algebraMap R₁ B) = P := (Ideal.under_def R₁ Q).symm.trans hQ_over
    let ψ₁_bar : R₁ ⧸ P →+* K := RingHom.kerLift ψ₁
    let _ : Algebra (R₁ ⧸ P) (B ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap hQ_comap.ge
    have hψ₁_bar_inj : Function.Injective ψ₁_bar := RingHom.kerLift_injective ψ₁
    have hquot_mk : ∀ r : R₁,
        algebraMap (R₁ ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P r) =
          Ideal.Quotient.mk Q (algebraMap R₁ B r) := fun _ ↦
      Ideal.quotientMap_mk
    have hι_bar_inj : Function.Injective (algebraMap (R₁ ⧸ P) (B ⧸ Q)) := by
      rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      rw [RingHom.mem_ker, hquot_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      rw [← hQ_comap]
      exact hx
    have _ : FaithfulSMul (R₁ ⧸ P) (B ⧸ Q) :=
      (faithfulSMul_iff_algebraMap_injective (R₁ ⧸ P) (B ⧸ Q)).mpr hι_bar_inj
    have hint_quot : Algebra.IsIntegral (R₁ ⧸ P) (B ⧸ Q) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨f, hf_monic, hf_eval⟩ := hint_B.isIntegral b
      refine ⟨f.map (Ideal.Quotient.mk P), hf_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (R₁ ⧸ P) (B ⧸ Q)).comp (Ideal.Quotient.mk P) =
          (Ideal.Quotient.mk Q).comp (algebraMap R₁ B) :=
        RingHom.ext hquot_mk
      rw [hcomp, ← Polynomial.hom_eval₂, hf_eval, map_zero]
    have _ : Algebra.IsAlgebraic (R₁ ⧸ P) (B ⧸ Q) := hint_quot.isAlgebraic
    let _ : Algebra (R₁ ⧸ P) K := ψ₁_bar.toAlgebra
    have _ : FaithfulSMul (R₁ ⧸ P) K :=
      (faithfulSMul_iff_algebraMap_injective (R₁ ⧸ P) K).mpr hψ₁_bar_inj
    let Φ_quot : (B ⧸ Q) →ₐ[R₁ ⧸ P] K := IsAlgClosed.lift
    let Φ : A →+* K :=
      Φ_quot.toRingHom.comp ((Ideal.Quotient.mk Q).comp (algebraMap A B))
    refine ⟨Φ (MvPolynomial.X none), fun i ↦ ?_⟩
    have hΦ_φ₀ : ∀ P' : CoeffRing K n d, Φ (φ₀ P') = MvPolynomial.eval a P' := by
      intro P'
      have hcomm : (Ideal.Quotient.mk Q) (algebraMap A B (φ₀ P')) =
          (algebraMap (R₁ ⧸ P) (B ⧸ Q))
            (Ideal.Quotient.mk P (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩)) := by
        rw [hquot_mk]
        congr 1
        change algebraMap A B (φ₀ P') = ι (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩)
        rw [IsLocalization.map_eq]
        rfl
      rw [← hψ₀_apply P']
      dsimp only [Φ, RingHom.comp_apply]
      rw [hcomm]
      change Φ_quot
        ((algebraMap (R₁ ⧸ P) (B ⧸ Q))
          (Ideal.Quotient.mk P (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩))) = _
      rw [Φ_quot.commutes]
      change ψ₁_bar (Ideal.Quotient.mk P (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩)) = _
      change ψ₁ (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩) = _
      exact IsLocalization.Away.lift_eq u₀ hψ₀_u₀ ⟨φ₀ P', ⟨P', rfl⟩⟩
    have hgen : elimParamAlgHom K n d (genericPoly K n d i) = 0 :=
      elimParamAlgHom_genericPoly K n d i
    change Polynomial.eval₂ _ _ (genericPoly K n d i) = 0 at hgen
    rw [eval₂_genericPoly] at hgen
    have h0 := congr_arg Φ hgen
    rw [map_zero, map_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, hΦ_φ₀]
    simp

/-- Over any field `K` (with `1 ≤ d`), if all leading coefficients `a_{i,0}` vanish, then `a`
lies in the zero locus of `resultantIdeal K n d`. -/
theorem mem_zeroLocus_resultantIdeal_of_leadingCoeff_eq_zero
    (K : Type*) [Field K] {n d : ℕ} (_hd : 1 ≤ d) (a : CoeffVar n d → K)
    (hlead : ∀ i : Fin n, a (i, ⟨0, Nat.zero_lt_succ d⟩) = 0) :
    ∀ P ∈ resultantIdeal K n d, MvPolynomial.eval a P = 0 := by
  let a_t : CoeffVar n d → Polynomial K := fun v ↦
    if v.2.1 = 0 then
      -∑ r : Fin d, Polynomial.C (a (v.1, r.succ)) * Polynomial.X ^ (r.1 + 1)
    else
      Polynomial.C (a v)
  let t : RatFunc K := algebraMap (Polynomial K) (RatFunc K) Polynomial.X
  have ht_ne : t ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact Polynomial.X_ne_zero
  let a_rat : CoeffVar n d → RatFunc K := fun v ↦ algebraMap (Polynomial K) (RatFunc K) (a_t v)
  have hroot_rat :
      ∀ i : Fin n, ∑ j : Fin (d + 1), a_rat (i, j) * t⁻¹ ^ (d - j.1) = 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    have h0 : a_rat (i, 0) * t⁻¹ ^ (d - (0 : Fin (d + 1)).1) =
        -∑ r : Fin d, algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (a (i, r.succ))) *
          t⁻¹ ^ (d - r.succ.1) := by
      simp only [Fin.val_zero, Nat.sub_zero, a_rat, a_t, ↓reduceIte, map_neg, map_sum, map_mul,
        map_pow, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc]
      congr 1
      have hpow : t⁻¹ ^ d = t⁻¹ ^ (r.1 + 1) * t⁻¹ ^ (d - r.succ.1) := by
        rw [← pow_add]
        congr 1
        simp only [Fin.val_succ]
        omega
      rw [hpow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow, one_mul]
    have htail :
        ∑ r : Fin d, a_rat (i, r.succ) * t⁻¹ ^ (d - r.succ.1) =
        ∑ r : Fin d, algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (a (i, r.succ))) *
          t⁻¹ ^ (d - r.succ.1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [a_rat, a_t]
    rw [h0, htail, neg_add_cancel]
  intro P hP
  have hrat_zero : MvPolynomial.aeval a_rat P = 0 := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    refine mem_zeroLocus_resultantIdeal_of_exists_commonRoot (RatFunc K) ⟨t⁻¹, hroot_rat⟩
      (MvPolynomial.map (algebraMap K (RatFunc K)) P) ?_
    rw [mem_resultantIdeal_iff] at hP ⊢
    let mapP : Polynomial (CoeffRing K n d) →+* Polynomial (CoeffRing (RatFunc K) n d) :=
      Polynomial.mapRingHom (MvPolynomial.map (algebraMap K (RatFunc K)))
    have hmem : mapP (Polynomial.C P) ∈
        Ideal.map mapP (Ideal.span (Set.range (genericPoly K n d))) :=
      Ideal.mem_map_of_mem mapP hP
    rw [Ideal.map_span] at hmem
    have hrange : mapP '' Set.range (genericPoly K n d) =
        Set.range (genericPoly (RatFunc K) n d) := by
      ext q
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun i ↦ ?_
      constructor <;> rintro rfl <;>
        (ext k; simp [mapP, coeff_genericPoly]; split_ifs <;> simp)
    rw [hrange] at hmem
    simpa [mapP, Polynomial.map_C] using hmem
  have hpoly_eq (Q : CoeffRing K n d) : MvPolynomial.aeval a_rat Q =
      algebraMap (Polynomial K) (RatFunc K) (MvPolynomial.aeval a_t Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
    | add p q hp hq => simp [hp, hq]
    | mul_X p v ih => simp [ih, a_rat]
  rw [hpoly_eq P, IsFractionRing.to_map_eq_zero_iff] at hrat_zero
  have heval0 := congr_arg (Polynomial.eval 0) hrat_zero
  rw [Polynomial.eval_zero] at heval0
  have ha_t_zero : ∀ v : CoeffVar n d, Polynomial.eval 0 (a_t v) = a v := by
    rintro ⟨i, j⟩
    change Polynomial.evalRingHom 0 (a_t (i, j)) = a (i, j)
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, Nat.zero_lt_succ d⟩ := by ext; exact hj
      subst hj0
      simp only [a_t, ↓reduceIte, map_neg, map_sum, map_mul, map_pow,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      have hsum0 : ∑ r : Fin d, a (i, r.succ) * (0 : K) ^ (r.1 + 1) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp
      rw [hsum0, neg_zero]
      exact (hlead i).symm
    · have hj0 : j ≠ 0 := fun h ↦ hj (congrArg Fin.val h)
      simp [a_t, hj0]
  have heval_comm (Q : CoeffRing K n d) :
      Polynomial.eval 0 (MvPolynomial.aeval a_t Q) = MvPolynomial.eval a Q := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v ih => simp [ih, ha_t_zero]
  rw [← heval_comm P, heval0]

/-- **Projective common-root characterization**: over an algebraically closed field `K`
(with `1 ≤ n` and `1 ≤ d`), the associated binary forms `g_i(x, y)` share a nontrivial root
`[x : y] ∈ ℙ¹(K)` if and only if `a` lies in the zero locus of `resultantIdeal K n d`. -/
theorem exists_commonHomogRoot_iff_mem_zeroLocus_resultantIdeal
    (K : Type*) [Field K] [IsAlgClosed K] {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (a : CoeffVar n d → K) :
    (∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
      ∀ i : Fin n, ∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) * y ^ j.1 = 0) ↔
      ∀ P ∈ resultantIdeal K n d, MvPolynomial.eval a P = 0 := by
  constructor
  · rintro ⟨x, y, hxy, hroot⟩
    by_cases hy : y ≠ 0
    · refine mem_zeroLocus_resultantIdeal_of_exists_commonRoot K ⟨x / y, fun i ↦ ?_⟩
      have hdiv : (∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) * y ^ j.1) / y ^ d = 0 := by
        rw [hroot i, zero_div]
      rw [div_eq_mul_inv, Finset.sum_mul] at hdiv
      refine Eq.trans ?_ hdiv
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 ≤ d := Nat.le_of_lt_succ j.2
      have hpow : y ^ d = y ^ (d - j.1) * y ^ j.1 := by
        rw [← pow_add]
        congr 1
        omega
      have hinv : y ^ j.1 * (y ^ j.1)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero j.1 hy)
      rw [hpow, div_pow, div_eq_mul_inv, mul_inv]
      calc a (i, j) * (x ^ (d - j.1) * (y ^ (d - j.1))⁻¹)
          = a (i, j) * x ^ (d - j.1) *
              (y ^ j.1 * (y ^ j.1)⁻¹) * (y ^ (d - j.1))⁻¹ := by
              rw [hinv]; ring
        _ = a (i, j) * x ^ (d - j.1) * y ^ j.1 *
              ((y ^ (d - j.1))⁻¹ * (y ^ j.1)⁻¹) := by
              ring
    · push Not at hy
      subst hy
      have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
      refine mem_zeroLocus_resultantIdeal_of_leadingCoeff_eq_zero K hd a fun i ↦ ?_
      have hi := hroot i
      rw [Fin.sum_univ_succ] at hi
      have htail : ∑ r : Fin d, a (i, r.succ) * x ^ (d - r.succ.1) * (0 : K) ^ r.succ.1 = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp
      rw [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, htail, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero d hx)
  · intro ha
    rcases exists_commonRoot_or_leadingCoeff_eq_zero_of_mem_zeroLocus_resultantIdeal
        K hn hd a ha with ⟨x, hx⟩ | hlead
    · refine ⟨x, 1, Or.inr one_ne_zero, fun i ↦ ?_⟩
      simpa using hx i
    · refine ⟨1, 0, Or.inl one_ne_zero, fun i ↦ ?_⟩
      rw [Fin.sum_univ_succ]
      have h0 : a (i, 0) * (1 : K) ^ (d - (0 : Fin (d + 1)).1) *
          (0 : K) ^ (0 : Fin (d + 1)).1 = 0 := by
        have hzero : (0 : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ := rfl
        rw [hzero, hlead i, zero_mul, zero_mul]
      have htail : ∑ r : Fin d,
          a (i, r.succ) * (1 : K) ^ (d - r.succ.1) * (0 : K) ^ r.succ.1 = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp
      rw [h0, htail, add_zero]

end CommonRoots

end Papers.arxiv_2306_02085

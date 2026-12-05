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

public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Multi-Degree Resultant Ideal, Irreducibility, and Bilinear Hilbert Upper Bound

This module formalizes the multi-degree resultant ideal $I_{d_1,\dots,d_n}$ of $n$ univariate
polynomials of arbitrary degrees $d_1, \dots, d_n$, proves its primality (irreducibility of
$X_{d_1,\dots,d_n}$), homogeneity, projective common-root zero-locus characterization, and
establishes the bilinear parameterization and Hilbert function upper bound
$H_{K[a_{i,j}]/I_{d_1,\dots,d_n}}(m) \le (m + 1)\binom{m + D - 1}{D - 1}$ where
$D = \sum_{i=1}^n d_i$ (Section 2, `Proposition 1` of Conner, Michałek, Schindler, and Szendrői,
`arXiv:2306.02085`).

## Main declarations

- General-degree coefficient indexing and binary forms: `degSum`, `degSum_const`,
  `MultiDegCoeffVar`, `card_multiDegCoeffVar`, `MultiDegCoeffRing`, `multiDegBinaryForm`,
  `multiDegBinaryForm_smul_left`, `multiDegBinaryForm_smul_right`.
- Multi-degree resultant ideal $I_{d_1,\dots,d_n}$ and elimination parameterization:
  `multiDegPoly`, `multiDegResultantIdeal`, `multiDegElimCoeffAlgHom`,
  `multiDegResultantIdeal_eq_ker_coeff`, `isPrime_multiDegResultantIdeal`,
  `isRadical_multiDegResultantIdeal`, `isHomogeneous_multiDegResultantIdeal`,
  `exists_commonHomogRoot_iff_mem_zeroLocus_multiDegResultantIdeal`.
- Bilinear parameterization and Hilbert function upper bound: `multiDegBilinearAlgHom`,
  `ker_multiDegBilinearAlgHom_eq_multiDegResultantIdeal`,
  `hilbertFunction_multiDegResultantIdeal_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085`, Section 2,
lines 103–133):
- General-degree binary forms and total degree $D = \sum_{i=1}^n d_i$ (lines 103–106):
  `degSum`, `MultiDegCoeffVar`, `multiDegBinaryForm`, `multiDegResultantIdeal`.
- Irreducibility, projective zero-locus characterization, and Hilbert upper bound
  (`Proposition 1`, lines 107–130): `isPrime_multiDegResultantIdeal`,
  `exists_commonHomogRoot_iff_mem_zeroLocus_multiDegResultantIdeal`,
  `hilbertFunction_multiDegResultantIdeal_le`.

-/

public section

namespace Papers.arxiv_2306_02085

open MvPolynomial

/-! ### 1. General-degree coefficient variables, binary forms, and resultant ideal -/

section BasicDefs

/-- The total degree `D = ∑_{i=1}^n d_i` of an `n`-tuple of binary forms of degrees `d_i`. -/
@[expose] def degSum {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, d i

/-- Unfolding equation for `degSum`. -/
theorem degSum_def {n : ℕ} (d : Fin n → ℕ) :
    degSum d = ∑ i : Fin n, d i := by rfl

/-- For equal degrees `d_1 = ... = d_n = d`, `degSum` equals `n * d`. -/
@[simp]
theorem degSum_const (n d : ℕ) : degSum (fun _ : Fin n ↦ d) = n * d := by
  simp [degSum]

/-- Coefficient index type `{(i, j) | 1 ≤ i ≤ n, 0 ≤ j ≤ d_i}` of cardinality `n + D`. -/
abbrev MultiDegCoeffVar {n : ℕ} (d : Fin n → ℕ) :=
  Σ i : Fin n, Fin (d i + 1)

/-- The polynomial ring `K[a_{i,j}]` in the `n + D` generic coefficients for degrees `d`. -/
abbrev MultiDegCoeffRing (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ) :=
  MvPolynomial (MultiDegCoeffVar d) K

/-- The number of coefficient variables `a_{i,j}` for degrees `(d_1, ..., d_n)` is `n + D`. -/
theorem card_multiDegCoeffVar {n : ℕ} (d : Fin n → ℕ) :
    Fintype.card (MultiDegCoeffVar d) = n + degSum d := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, degSum]
  omega

/-- The `i`-th bivariate homogeneous form `g_i(x, y) = ∑_{j=0}^{d_i} a_{i,j} x^{d_i - j} y^j`. -/
@[expose] def multiDegBinaryForm (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ) (i : Fin n)
    (xy : Fin 2 → K) (a : MultiDegCoeffVar d → K) : K :=
  ∑ j : Fin (d i + 1), a ⟨i, j⟩ * xy 0 ^ (d i - j.1) * xy 1 ^ j.1

/-- Unfolding equation for `multiDegBinaryForm`. -/
theorem multiDegBinaryForm_def (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ) (i : Fin n)
    (xy : Fin 2 → K) (a : MultiDegCoeffVar d → K) :
    multiDegBinaryForm K d i xy a =
      ∑ j : Fin (d i + 1), a ⟨i, j⟩ * xy 0 ^ (d i - j.1) * xy 1 ^ j.1 := by rfl

theorem multiDegBinaryForm_smul_left (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ)
    (i : Fin n) (c : K) (xy : Fin 2 → K) (a : MultiDegCoeffVar d → K) :
    multiDegBinaryForm K d i (c • xy) a = c ^ d i * multiDegBinaryForm K d i xy a := by
  simp only [multiDegBinaryForm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : d i - j.1 + j.1 = d i := Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.2)
  calc a ⟨i, j⟩ * (c ^ (d i - j.1) * xy 0 ^ (d i - j.1)) * (c ^ j.1 * xy 1 ^ j.1)
      = (c ^ (d i - j.1) * c ^ j.1) * (a ⟨i, j⟩ * xy 0 ^ (d i - j.1) * xy 1 ^ j.1) := by ring
    _ = c ^ d i * (a ⟨i, j⟩ * xy 0 ^ (d i - j.1) * xy 1 ^ j.1) := by rw [← pow_add, hexp]

theorem multiDegBinaryForm_smul_right (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ)
    (i : Fin n) (xy : Fin 2 → K) (c : K) (a : MultiDegCoeffVar d → K) :
    multiDegBinaryForm K d i xy (c • a) = c * multiDegBinaryForm K d i xy a := by
  simp only [multiDegBinaryForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The `i`-th generic univariate polynomial
`f_i(x) = ∑_{j=0}^{d_i} a_{i,j} x^{d_i - j}` over `MultiDegCoeffRing K d`. -/
noncomputable def multiDegPoly (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    Polynomial (MultiDegCoeffRing K d) :=
  ∑ j : Fin (d i + 1), Polynomial.monomial (d i - j.1) (MvPolynomial.X ⟨i, j⟩)

/-- Unfolding equation for `multiDegPoly`. -/
theorem multiDegPoly_def (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    multiDegPoly K d i =
      ∑ j : Fin (d i + 1), Polynomial.monomial (d i - j.1) (MvPolynomial.X ⟨i, j⟩) := by rfl

private lemma coeff_sum_monomial {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) (c : ι → R) (k : ℕ) :
    (∑ j ∈ s, Polynomial.monomial (e j) (c j)).coeff k =
      ∑ j ∈ s, (Polynomial.monomial (e j) (c j)).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- General coefficient formula for `multiDegPoly K d i`. -/
theorem coeff_multiDegPoly (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ)
    (i : Fin n) (k : ℕ) :
    (multiDegPoly K d i).coeff k =
      if k ≤ d i then
        MvPolynomial.X ⟨i, ⟨d i - k, Nat.lt_succ_of_le (Nat.sub_le (d i) k)⟩⟩
      else 0 := by
  rw [multiDegPoly, coeff_sum_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨d i - k, Nat.lt_succ_of_le (Nat.sub_le (d i) k)⟩]
    · simp [Polynomial.coeff_monomial, Nat.sub_sub_self hk]
    · intro j _ hj
      have hne : d i - j.1 ≠ k := fun heq ↦ hj (Fin.ext (by dsimp only; omega))
      simp [Polynomial.coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : d i - j.1 ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]

/-- Evaluating `multiDegPoly K d i` along a ring homomorphism `f` at `x`. -/
@[simp]
theorem eval₂_multiDegPoly (K : Type*) [CommSemiring K] {n : ℕ} (d : Fin n → ℕ)
    {S : Type*} [Semiring S] (f : MultiDegCoeffRing K d →+* S) (x : S) (i : Fin n) :
    Polynomial.eval₂ f x (multiDegPoly K d i) =
      ∑ j : Fin (d i + 1), f (MvPolynomial.X ⟨i, j⟩) * x ^ (d i - j.1) := by
  classical
  have hsum : ∀ s : Finset (Fin (d i + 1)),
      Polynomial.eval₂ f x (∑ j ∈ s, Polynomial.monomial (d i - j.1) (MvPolynomial.X ⟨i, j⟩)) =
        ∑ j ∈ s, Polynomial.eval₂ f x
          (Polynomial.monomial (d i - j.1) (MvPolynomial.X ⟨i, j⟩)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [multiDegPoly, hsum]
  simp only [Polynomial.eval₂_monomial]

/-- The multi-degree resultant ideal `I_{d_1,...,d_n} ◁ K[a_{i,j}]`, obtained by eliminating `x`
from `⟨f_1(x), ..., f_n(x)⟩` in `Polynomial (MultiDegCoeffRing K d)`. -/
noncomputable def multiDegResultantIdeal (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ) :
    Ideal (MultiDegCoeffRing K d) :=
  Ideal.comap Polynomial.C (Ideal.span (Set.range (multiDegPoly K d)))

/-- Unfolding equation for `multiDegResultantIdeal`. -/
theorem multiDegResultantIdeal_def (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ) :
    multiDegResultantIdeal K d =
      Ideal.comap Polynomial.C (Ideal.span (Set.range (multiDegPoly K d))) := by rfl

/-- Membership in `multiDegResultantIdeal K d`. -/
@[simp]
theorem mem_multiDegResultantIdeal_iff (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ)
    (P : MultiDegCoeffRing K d) :
    P ∈ multiDegResultantIdeal K d ↔
      Polynomial.C P ∈ Ideal.span (Set.range (multiDegPoly K d)) := by rfl

end BasicDefs

/-! ### 2. Elimination parameterization, primality, and homogeneity -/

section EliminationParam

variable (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ)

/-- The `K`-algebra homomorphism parameterizing the generic root locus by solving each
`f_i(t) = 0` for `a_{i, d_i} = - ∑_{j < d_i} a_{i, j} t^{d_i - j}`. -/
noncomputable def multiDegElimCoeffAlgHom :
    MultiDegCoeffRing K d →ₐ[K] MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K :=
  MvPolynomial.aeval fun v : MultiDegCoeffVar d ↦
    if hv : v.2.1 < d v.1 then
      MvPolynomial.X (some ⟨v.1, ⟨v.2.1, hv⟩⟩)
    else
      -∑ r : Fin (d v.1),
        MvPolynomial.X (some ⟨v.1, r⟩) * MvPolynomial.X none ^ (d v.1 - r.1)

/-- Action of `multiDegElimCoeffAlgHom` on `X ⟨i, j⟩` when `j.1 < d i`. -/
@[simp]
theorem multiDegElimCoeffAlgHom_X_of_lt (i : Fin n) (j : Fin (d i + 1)) (hj : j.1 < d i) :
    multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, j⟩) =
      MvPolynomial.X (some ⟨i, ⟨j.1, hj⟩⟩) := by
  simp [multiDegElimCoeffAlgHom, hj]

/-- Action of `multiDegElimCoeffAlgHom` on `X ⟨i, j.castSucc⟩`. -/
theorem multiDegElimCoeffAlgHom_X_castSucc (i : Fin n) (j : Fin (d i)) :
    multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, j.castSucc⟩) =
      MvPolynomial.X (some ⟨i, j⟩) := by
  simp [multiDegElimCoeffAlgHom, j.2]

/-- Action of `multiDegElimCoeffAlgHom` on the constant coefficient `X ⟨i, Fin.last (d i)⟩`. -/
@[simp]
theorem multiDegElimCoeffAlgHom_X_last (i : Fin n) :
    multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩) =
      -∑ r : Fin (d i), MvPolynomial.X (some ⟨i, r⟩) * MvPolynomial.X none ^ (d i - r.1) := by
  simp [multiDegElimCoeffAlgHom]

/-- Each generic polynomial `f_i(t)` vanishes under `multiDegElimCoeffAlgHom K d` at
`t = X none`. -/
theorem multiDegElimCoeffAlgHom_eval_poly (i : Fin n) :
    ∑ j : Fin (d i + 1),
      multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, j⟩) * MvPolynomial.X none ^ (d i - j.1) =
        0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [multiDegElimCoeffAlgHom_X_castSucc, multiDegElimCoeffAlgHom_X_last,
    Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_neg_cancel]

private noncomputable def multiDegElimAlgHom :
    Polynomial (MultiDegCoeffRing K d) →ₐ[K]
      MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K where
  toRingHom :=
    Polynomial.eval₂RingHom (multiDegElimCoeffAlgHom K d).toRingHom (MvPolynomial.X none)
  commutes' c := by simp

private lemma multiDegElimAlgHom_multiDegPoly (i : Fin n) :
    multiDegElimAlgHom K d (multiDegPoly K d i) = 0 := by
  change Polynomial.eval₂ (multiDegElimCoeffAlgHom K d).toRingHom (MvPolynomial.X none)
    (multiDegPoly K d i) = 0
  rw [eval₂_multiDegPoly]
  exact multiDegElimCoeffAlgHom_eval_poly K d i

private noncomputable def multiDegElimSectionAlgHom :
    MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K →ₐ[K]
      Polynomial (MultiDegCoeffRing K d) :=
  MvPolynomial.aeval fun v : Option (Σ i : Fin n, Fin (d i)) ↦
    match v with
    | none => Polynomial.X
    | some p => Polynomial.C (MvPolynomial.X ⟨p.1, p.2.castSucc⟩)

private lemma coeff_sub_section_multiDegElim_mem_span (P : MultiDegCoeffRing K d) :
    Polynomial.C P -
      multiDegElimSectionAlgHom K d (multiDegElimAlgHom K d (Polynomial.C P)) ∈
      Ideal.span (Set.range (multiDegPoly K d)) := by
  set I := Ideal.span (Set.range (multiDegPoly K d))
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : Polynomial.C (MvPolynomial.C a : MultiDegCoeffRing K d) =
        algebraMap K (Polynomial (MultiDegCoeffRing K d)) a := by simp
    rw [hC, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact I.zero_mem
  | add p q hp hq =>
    rw [Polynomial.C_add, map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p v ih =>
    rcases v with ⟨i, j⟩
    have hdecomp :
        Polynomial.C (p * MvPolynomial.X ⟨i, j⟩) -
          multiDegElimSectionAlgHom K d
            (multiDegElimAlgHom K d (Polynomial.C (p * MvPolynomial.X ⟨i, j⟩))) =
        (Polynomial.C p - multiDegElimSectionAlgHom K d
          (multiDegElimAlgHom K d (Polynomial.C p))) * Polynomial.C (MvPolynomial.X ⟨i, j⟩) +
        multiDegElimSectionAlgHom K d (multiDegElimAlgHom K d (Polynomial.C p)) *
          (Polynomial.C (MvPolynomial.X ⟨i, j⟩) -
            multiDegElimSectionAlgHom K d
              (multiDegElimAlgHom K d (Polynomial.C (MvPolynomial.X ⟨i, j⟩)))) := by
      rw [Polynomial.C_mul, map_mul, map_mul]; ring
    rw [hdecomp]
    refine I.add_mem (I.mul_mem_right _ ih) (I.mul_mem_left _ ?_)
    by_cases hj : j.1 < d i
    · have hj_eq : (⟨j.1, hj⟩ : Fin (d i)).castSucc = j := by ext; rfl
      simp [multiDegElimAlgHom, multiDegElimSectionAlgHom, hj, hj_eq]
    · have hj_last : j = Fin.last (d i) := by ext; dsimp only [Fin.val_last]; omega
      subst hj_last
      have hsec :
          multiDegElimSectionAlgHom K d
            (multiDegElimAlgHom K d (Polynomial.C (MvPolynomial.X ⟨i, Fin.last (d i)⟩))) =
          -∑ r : Fin (d i),
            Polynomial.C (MvPolynomial.X ⟨i, r.castSucc⟩) * Polynomial.X ^ (d i - r.1) := by
        simp [multiDegElimAlgHom, multiDegElimSectionAlgHom]
      rw [hsec, sub_neg_eq_add]
      have hgen :
          Polynomial.C (MvPolynomial.X ⟨i, Fin.last (d i)⟩) +
            ∑ r : Fin (d i),
              Polynomial.C (MvPolynomial.X ⟨i, r.castSucc⟩) * Polynomial.X ^ (d i - r.1) =
          multiDegPoly K d i := by
        rw [multiDegPoly, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial]; rfl
        · simp [Polynomial.monomial_zero_left]
      rw [hgen]
      exact Ideal.subset_span ⟨i, rfl⟩

private lemma sub_section_multiDegElim_mem_span (F : Polynomial (MultiDegCoeffRing K d)) :
    F - multiDegElimSectionAlgHom K d (multiDegElimAlgHom K d F) ∈
      Ideal.span (Set.range (multiDegPoly K d)) := by
  set I := Ideal.span (Set.range (multiDegPoly K d))
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | monomial k P =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hX1 : multiDegElimAlgHom K d Polynomial.X = MvPolynomial.X none := by
      simp [multiDegElimAlgHom]
    have hX2 : multiDegElimSectionAlgHom K d (MvPolynomial.X none) = Polynomial.X := by
      simp [multiDegElimSectionAlgHom]
    rw [hX1, hX2, ← sub_mul]
    exact I.mul_mem_right _ (coeff_sub_section_multiDegElim_mem_span K d P)

/-- `multiDegResultantIdeal K d` equals the kernel of `multiDegElimCoeffAlgHom K d`. -/
theorem multiDegResultantIdeal_eq_ker_coeff :
    multiDegResultantIdeal K d = RingHom.ker (multiDegElimCoeffAlgHom K d).toRingHom := by
  have hker : RingHom.ker (multiDegElimAlgHom K d).toRingHom =
      Ideal.span (Set.range (multiDegPoly K d)) := by
    refine le_antisymm ?_ ?_
    · intro F hF
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hF
      have hsub := sub_section_multiDegElim_mem_span K d F
      rwa [hF, map_zero, sub_zero] at hsub
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact multiDegElimAlgHom_multiDegPoly K d i
  rw [multiDegResultantIdeal, ← hker]
  ext P
  simp [RingHom.mem_ker, multiDegElimAlgHom]

/-- Over an integral domain `K`, `multiDegResultantIdeal K d` is a prime ideal
(irreducibility of `X_{d_1,...,d_n}`). -/
theorem isPrime_multiDegResultantIdeal [IsDomain K] :
    (multiDegResultantIdeal K d).IsPrime := by
  rw [multiDegResultantIdeal_eq_ker_coeff]
  exact RingHom.ker_isPrime _

/-- Over an integral domain `K`, `multiDegResultantIdeal K d` is a radical ideal. -/
theorem isRadical_multiDegResultantIdeal [IsDomain K] :
    (multiDegResultantIdeal K d).IsRadical :=
  (isPrime_multiDegResultantIdeal K d).isRadical

private def multiDegSomeWeight : Option (Σ i : Fin n, Fin (d i)) → ℕ
  | none => 0
  | some _ => 1

private lemma multiDegElimCoeffAlgHom_X_isWeightedHomogeneous (v : MultiDegCoeffVar d) :
    MvPolynomial.IsWeightedHomogeneous (multiDegSomeWeight d)
      (multiDegElimCoeffAlgHom K d (MvPolynomial.X v)) 1 := by
  rcases v with ⟨i, j⟩
  by_cases hj : j.1 < d i
  · rw [multiDegElimCoeffAlgHom_X_of_lt K d i j hj]
    simpa [multiDegSomeWeight] using
      MvPolynomial.isWeightedHomogeneous_X K (multiDegSomeWeight d) (some ⟨i, ⟨j.1, hj⟩⟩)
  · have hj_last : j = Fin.last (d i) := by ext; dsimp only [Fin.val_last]; omega
    subst hj_last
    rw [multiDegElimCoeffAlgHom_X_last]
    refine (MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ 1 fun r _ ↦ ?_).neg
    have h1 : MvPolynomial.IsWeightedHomogeneous (multiDegSomeWeight d)
        (MvPolynomial.X (some ⟨i, r⟩) :
          MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) 1 := by
      simpa [multiDegSomeWeight] using
        MvPolynomial.isWeightedHomogeneous_X K (multiDegSomeWeight d) (some ⟨i, r⟩)
    have h2 : MvPolynomial.IsWeightedHomogeneous (multiDegSomeWeight d)
        ((MvPolynomial.X none :
          MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) ^ (d i - r.1)) 0 := by
      simpa [multiDegSomeWeight] using
        (MvPolynomial.isWeightedHomogeneous_X K (multiDegSomeWeight d) none).pow (d i - r.1)
    simpa using h1.mul h2

private lemma multiDegElimCoeffAlgHom_monomial_isWeightedHomogeneous
    (e : MultiDegCoeffVar d →₀ ℕ) (c : K) :
    MvPolynomial.IsWeightedHomogeneous (multiDegSomeWeight d)
      (multiDegElimCoeffAlgHom K d (MvPolynomial.monomial e c)) e.degree := by
  have hc_mul : MvPolynomial.monomial e c = MvPolynomial.C c * MvPolynomial.monomial e 1 := by
    rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← zero_add e.degree]
  refine (MvPolynomial.isWeightedHomogeneous_C (multiDegSomeWeight d) c).mul ?_
  induction e using Finsupp.induction with
  | zero =>
    simpa using MvPolynomial.isWeightedHomogeneous_one K (multiDegSomeWeight d)
  | single_add v k f _ _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single v k + f) (1 : K) =
        MvPolynomial.monomial (Finsupp.single v k) 1 * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, map_mul, map_add Finsupp.degree, Finsupp.degree_single,
      ← MvPolynomial.X_pow_eq_monomial, map_pow, add_comm]
    have hv := (multiDegElimCoeffAlgHom_X_isWeightedHomogeneous K d v).pow k
    rw [smul_eq_mul, mul_one] at hv
    have ih' := ih (by rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one])
    rw [add_comm]
    exact hv.mul ih'

private lemma multiDegElimCoeffAlgHom_homogeneousComponent (m : ℕ) (P : MultiDegCoeffRing K d) :
    multiDegElimCoeffAlgHom K d (MvPolynomial.homogeneousComponent m P) =
      MvPolynomial.weightedHomogeneousComponent (multiDegSomeWeight d) m
        (multiDegElimCoeffAlgHom K d P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.isHomogeneous_monomial c (rfl : e.degree = e.degree))]
    split_ifs with hm
    · subst hm
      rw [MvPolynomial.weightedHomogeneousComponent_of_mem
        (multiDegElimCoeffAlgHom_monomial_isWeightedHomogeneous K d e c),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [map_zero, MvPolynomial.weightedHomogeneousComponent_of_mem
        (multiDegElimCoeffAlgHom_monomial_isWeightedHomogeneous K d e c),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `multiDegResultantIdeal K d` is a homogeneous ideal with respect to total degree. -/
theorem isHomogeneous_multiDegResultantIdeal :
    (multiDegResultantIdeal K d).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K) := by
  intro m P hP
  have hcomp :
      ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K) P m :
        MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K m) :
        MultiDegCoeffRing K d) =
      MvPolynomial.homogeneousComponent m P :=
    MvPolynomial.decomposition.decompose'_apply P m
  rw [hcomp]
  rw [multiDegResultantIdeal_eq_ker_coeff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at hP ⊢
  rw [multiDegElimCoeffAlgHom_homogeneousComponent, hP, map_zero]

end EliminationParam

/-! ### 3. Projective common-root characterization of `multiDegResultantIdeal` -/

section CommonRoots

private lemma mem_zeroLocus_multiDegResultantIdeal_of_exists_commonRoot
    (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ) {a : MultiDegCoeffVar d → K}
    (hroot : ∃ x : K, ∀ i : Fin n, ∑ j : Fin (d i + 1), a ⟨i, j⟩ * x ^ (d i - j.1) = 0) :
    ∀ P ∈ multiDegResultantIdeal K d, MvPolynomial.eval a P = 0 := by
  obtain ⟨x, hx⟩ := hroot
  let ev : Polynomial (MultiDegCoeffRing K d) →+* K :=
    Polynomial.eval₂RingHom (MvPolynomial.eval a) x
  have hle : Ideal.span (Set.range (multiDegPoly K d)) ≤ RingHom.ker ev := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change Polynomial.eval₂ (MvPolynomial.eval a) x (multiDegPoly K d i) = 0
    rw [eval₂_multiDegPoly]
    simpa using hx i
  intro P hP
  have hmem : Polynomial.C P ∈ RingHom.ker ev := hle hP
  rw [RingHom.mem_ker] at hmem
  simpa [ev] using hmem

private lemma mem_zeroLocus_multiDegResultantIdeal_of_leadingCoeff_eq_zero
    (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) (a : MultiDegCoeffVar d → K)
    (hlead : ∀ i : Fin n, a ⟨i, ⟨0, Nat.zero_lt_succ (d i)⟩⟩ = 0) :
    ∀ P ∈ multiDegResultantIdeal K d, MvPolynomial.eval a P = 0 := by
  let a_t : MultiDegCoeffVar d → Polynomial K := fun v ↦
    if v.2.1 = 0 then
      -∑ r : Fin (d v.1), Polynomial.C (a ⟨v.1, r.succ⟩) * Polynomial.X ^ (r.1 + 1)
    else
      Polynomial.C (a v)
  let t : RatFunc K := algebraMap (Polynomial K) (RatFunc K) Polynomial.X
  have ht_ne : t ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact Polynomial.X_ne_zero
  let a_rat : MultiDegCoeffVar d → RatFunc K := fun v ↦
    algebraMap (Polynomial K) (RatFunc K) (a_t v)
  have hroot_rat :
      ∀ i : Fin n, ∑ j : Fin (d i + 1), a_rat ⟨i, j⟩ * t⁻¹ ^ (d i - j.1) = 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    have h0 : a_rat ⟨i, 0⟩ * t⁻¹ ^ (d i - (0 : Fin (d i + 1)).1) =
        -∑ r : Fin (d i),
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (a ⟨i, r.succ⟩)) *
            t⁻¹ ^ (d i - r.succ.1) := by
      simp only [Fin.val_zero, Nat.sub_zero, a_rat, a_t, ↓reduceIte, map_neg, map_sum, map_mul,
        map_pow, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc]
      congr 1
      have hpow : t⁻¹ ^ d i = t⁻¹ ^ (r.1 + 1) * t⁻¹ ^ (d i - r.succ.1) := by
        rw [← pow_add]; congr 1; simp only [Fin.val_succ]; omega
      rw [hpow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow, one_mul]
    have htail :
        ∑ r : Fin (d i), a_rat ⟨i, r.succ⟩ * t⁻¹ ^ (d i - r.succ.1) =
        ∑ r : Fin (d i),
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (a ⟨i, r.succ⟩)) *
            t⁻¹ ^ (d i - r.succ.1) :=
      Finset.sum_congr rfl fun r _ ↦ by simp [a_rat, a_t]
    rw [h0, htail, neg_add_cancel]
  intro P hP
  have hrat_zero : MvPolynomial.aeval a_rat P = 0 := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    refine mem_zeroLocus_multiDegResultantIdeal_of_exists_commonRoot (RatFunc K) d
      ⟨t⁻¹, hroot_rat⟩ (MvPolynomial.map (algebraMap K (RatFunc K)) P) ?_
    rw [mem_multiDegResultantIdeal_iff] at hP ⊢
    let mapP : Polynomial (MultiDegCoeffRing K d) →+*
        Polynomial (MultiDegCoeffRing (RatFunc K) d) :=
      Polynomial.mapRingHom (MvPolynomial.map (algebraMap K (RatFunc K)))
    have hmem : mapP (Polynomial.C P) ∈
        Ideal.map mapP (Ideal.span (Set.range (multiDegPoly K d))) :=
      Ideal.mem_map_of_mem mapP hP
    rw [Ideal.map_span] at hmem
    have hrange : mapP '' Set.range (multiDegPoly K d) =
        Set.range (multiDegPoly (RatFunc K) d) := by
      ext q
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun i ↦ ?_
      constructor <;> rintro rfl <;>
        (ext k; simp [mapP, coeff_multiDegPoly]; split_ifs <;> simp)
    rw [hrange] at hmem
    simpa [mapP, Polynomial.map_C] using hmem
  have hpoly_eq (Q : MultiDegCoeffRing K d) : MvPolynomial.aeval a_rat Q =
      algebraMap (Polynomial K) (RatFunc K) (MvPolynomial.aeval a_t Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
    | add p q hp hq => simp [hp, hq]
    | mul_X p v ih => simp [ih, a_rat]
  rw [hpoly_eq P, IsFractionRing.to_map_eq_zero_iff] at hrat_zero
  have heval0 := congr_arg (Polynomial.eval 0) hrat_zero
  rw [Polynomial.eval_zero] at heval0
  have ha_t_zero : ∀ v : MultiDegCoeffVar d, Polynomial.eval 0 (a_t v) = a v := by
    rintro ⟨i, j⟩
    change Polynomial.evalRingHom 0 (a_t ⟨i, j⟩) = a ⟨i, j⟩
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, Nat.zero_lt_succ (d i)⟩ := by ext; exact hj
      subst hj0
      simp only [a_t, ↓reduceIte, map_neg, map_sum, map_mul, map_pow,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      have hsum0 : ∑ r : Fin (d i), a ⟨i, r.succ⟩ * (0 : K) ^ (r.1 + 1) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp
      rw [hsum0, neg_zero]
      exact (hlead i).symm
    · have hj0 : j ≠ 0 := fun h ↦ hj (congrArg Fin.val h)
      simp [a_t, hj0]
  have heval_comm (Q : MultiDegCoeffRing K d) :
      Polynomial.eval 0 (MvPolynomial.aeval a_t Q) = MvPolynomial.eval a Q := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v ih => simp [ih, ha_t_zero]
  rw [← heval_comm P, heval0]

private lemma exists_commonRoot_of_mem_zeroLocus_of_lead_ne_zero
    (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (d : Fin n → ℕ)
    (a : MultiDegCoeffVar d → K)
    (ha : ∀ P ∈ multiDegResultantIdeal K d, MvPolynomial.eval a P = 0)
    (i₀ : Fin n) (hd₀ : 1 ≤ d i₀) (hi₀ : a ⟨i₀, ⟨0, Nat.zero_lt_succ (d i₀)⟩⟩ ≠ 0) :
    ∃ x : K, ∀ i : Fin n, ∑ j : Fin (d i + 1), a ⟨i, j⟩ * x ^ (d i - j.1) = 0 := by
  let A := MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K
  let φ₀ : MultiDegCoeffRing K d →+* A := (multiDegElimCoeffAlgHom K d).toRingHom
  let R₀ : Subring A := φ₀.range
  have hker : ∀ P ∈ RingHom.ker φ₀, MvPolynomial.eval a P = 0 := fun P hP ↦
    ha P (by rw [multiDegResultantIdeal_eq_ker_coeff]; exact hP)
  let ψ₀ : R₀ →+* K :=
    (Ideal.Quotient.lift (RingHom.ker φ₀) (MvPolynomial.eval a) hker).comp
      (RingHom.quotientKerEquivRange φ₀).symm.toRingHom
  have hψ₀_apply : ∀ P : MultiDegCoeffRing K d, ψ₀ ⟨φ₀ P, ⟨P, rfl⟩⟩ = MvPolynomial.eval a P := by
    intro P
    change Ideal.Quotient.lift _ _ hker
      ((RingHom.quotientKerEquivRange φ₀).symm ((RingHom.quotientKerEquivRange φ₀)
        (Ideal.Quotient.mk _ P))) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  let u₀ : R₀ := ⟨φ₀ (MvPolynomial.X ⟨i₀, ⟨0, Nat.zero_lt_succ (d i₀)⟩⟩),
    ⟨MvPolynomial.X ⟨i₀, ⟨0, Nat.zero_lt_succ (d i₀)⟩⟩, rfl⟩⟩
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
      (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i₀, ⟨0, Nat.zero_lt_succ (d i₀)⟩⟩)) = 0 at hev
    rw [multiDegElimCoeffAlgHom_X_of_lt K d i₀ ⟨0, Nat.zero_lt_succ (d i₀)⟩ hd₀] at hev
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
    let c : Fin (d i₀ + 1) → R₁ := fun j ↦
      inv_u₀ * algebraMap R₀ R₁ ⟨φ₀ (MvPolynomial.X ⟨i₀, j⟩), ⟨MvPolynomial.X ⟨i₀, j⟩, rfl⟩⟩
    let H : Polynomial R₁ := ∑ j : Fin (d i₀ + 1), Polynomial.monomial (d i₀ - j.1) (c j)
    refine ⟨H, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : H.natDegree = d i₀ := by
        refine le_antisymm ?_ ?_
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          rw [coeff_sum_monomial]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : d i₀ - j.1 ≠ k := by omega
          simp [Polynomial.coeff_monomial, hne]
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [coeff_sum_monomial, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ (d i₀)⟩]
          · simp only [Nat.sub_zero, Polynomial.coeff_monomial_same, c]
            change inv_u₀ * algebraMap R₀ R₁ u₀ ≠ 0
            rw [hinv_mul]
            exact fun h10 ↦ (one_ne_zero : (1 : K) ≠ 0)
              (by simpa only [map_one, map_zero] using congr_arg ψ₁ h10)
          · intro j _ hj
            have hne : d i₀ - j.1 ≠ d i₀ := fun heq ↦ hj (Fin.ext (by dsimp only; omega))
            simp [Polynomial.coeff_monomial, hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hdeg, coeff_sum_monomial, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ (d i₀)⟩]
      · simp only [Nat.sub_zero, Polynomial.coeff_monomial_same, c]
        exact hinv_mul
      · intro j _ hj
        have hne : d i₀ - j.1 ≠ d i₀ := fun heq ↦ hj (Fin.ext (by dsimp only; omega))
        simp [Polynomial.coeff_monomial, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · change Polynomial.eval₂RingHom ι (algebraMap A B (MvPolynomial.X none)) H = 0
      dsimp only [H]
      rw [map_sum]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      have hfactor :
          ∑ j : Fin (d i₀ + 1),
            ι (c j) * (algebraMap A B (MvPolynomial.X none)) ^ (d i₀ - j.1) =
          ι inv_u₀ * algebraMap A B
            (∑ j : Fin (d i₀ + 1),
              φ₀ (MvPolynomial.X ⟨i₀, j⟩) * MvPolynomial.X none ^ (d i₀ - j.1)) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c, map_mul, map_pow, mul_assoc]
        congr 1
        rw [IsLocalization.map_eq]
        rfl
      rw [hfactor]
      have hrel :
          ∑ j : Fin (d i₀ + 1),
            φ₀ (MvPolynomial.X ⟨i₀, j⟩) * MvPolynomial.X none ^ (d i₀ - j.1) = 0 :=
        multiDegElimCoeffAlgHom_eval_poly K d i₀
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
        rw [IsLocalization.map_mk']; rfl
      rw [hpow]
      exact S.algebraMap_mem _
    refine S.mul_mem ?_ hinv
    induction y using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap A B (MvPolynomial.C c) =
          ι (algebraMap R₀ R₁ ⟨φ₀ (MvPolynomial.C c), ⟨MvPolynomial.C c, rfl⟩⟩) := by
        rw [IsLocalization.map_eq]; congr 1
        change MvPolynomial.C c = multiDegElimCoeffAlgHom K d (MvPolynomial.C c); simp
      rw [hc]; exact S.algebraMap_mem _
    | add _ _ hp hq => rw [(algebraMap A B).map_add]; exact S.add_mem hp hq
    | mul_X _ v hp =>
      rw [(algebraMap A B).map_mul]
      refine S.mul_mem hp ?_
      rcases v with _ | ⟨i, j⟩
      · exact Algebra.subset_adjoin (Set.mem_singleton _)
      · have hv : algebraMap A B (MvPolynomial.X (some ⟨i, j⟩)) =
            ι (algebraMap R₀ R₁
              ⟨φ₀ (MvPolynomial.X ⟨i, j.castSucc⟩),
                ⟨MvPolynomial.X ⟨i, j.castSucc⟩, rfl⟩⟩) := by
          rw [IsLocalization.map_eq]; congr 1
          change MvPolynomial.X (some ⟨i, j⟩) =
            multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, j.castSucc⟩)
          rw [multiDegElimCoeffAlgHom_X_castSucc]
        rw [hv]; exact S.algebraMap_mem _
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
  have _ : Q.IsPrime := hQ_prime
  have _ : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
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
  have _ : Module.IsTorsionFree (R₁ ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hι_bar_inj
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
  have _ : Module.IsTorsionFree (R₁ ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hψ₁_bar_inj
  let Φ_quot : (B ⧸ Q) →ₐ[R₁ ⧸ P] K := IsAlgClosed.lift
  let Φ : A →+* K :=
    Φ_quot.toRingHom.comp ((Ideal.Quotient.mk Q).comp (algebraMap A B))
  refine ⟨Φ (MvPolynomial.X none), fun i ↦ ?_⟩
  have hΦ_φ₀ : ∀ P' : MultiDegCoeffRing K d, Φ (φ₀ P') = MvPolynomial.eval a P' := by
    intro P'
    have hcomm : (Ideal.Quotient.mk Q) (algebraMap A B (φ₀ P')) =
        (algebraMap (R₁ ⧸ P) (B ⧸ Q))
          (Ideal.Quotient.mk P (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩)) := by
      rw [hquot_mk]; congr 1
      change algebraMap A B (φ₀ P') = ι (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩)
      rw [IsLocalization.map_eq]; rfl
    rw [← hψ₀_apply P']
    dsimp only [Φ, RingHom.comp_apply]
    rw [hcomm]
    change Φ_quot
      ((algebraMap (R₁ ⧸ P) (B ⧸ Q))
        (Ideal.Quotient.mk P (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩))) = _
    rw [Φ_quot.commutes]
    change ψ₁ (algebraMap R₀ R₁ ⟨φ₀ P', ⟨P', rfl⟩⟩) = _
    exact IsLocalization.Away.lift_eq u₀ hψ₀_u₀ ⟨φ₀ P', ⟨P', rfl⟩⟩
  have h0 := congr_arg Φ (multiDegElimCoeffAlgHom_eval_poly K d i)
  rw [map_zero, map_sum] at h0
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow]
  have hX := hΦ_φ₀ (MvPolynomial.X ⟨i, j⟩)
  rw [MvPolynomial.eval_X] at hX
  rw [← hX]
  rfl

/-- **Projective common-root characterization (`Proposition 1`)**: over an algebraically closed
field `K` with `∀ i, 1 ≤ d i`, the binary forms `g_i(x, y)` share a nontrivial root `[x : y] ∈ ℙ¹`
if and only if the coefficient vector `a` lies in the zero locus of `multiDegResultantIdeal K d`. -/
theorem exists_commonHomogRoot_iff_mem_zeroLocus_multiDegResultantIdeal
    (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (d : Fin n → ℕ)
    (hd : ∀ i, 1 ≤ d i) (a : MultiDegCoeffVar d → K) :
    (∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
      ∀ i : Fin n, multiDegBinaryForm K d i ![x, y] a = 0) ↔
      ∀ P ∈ multiDegResultantIdeal K d, MvPolynomial.eval a P = 0 := by
  constructor
  · rintro ⟨x, y, hxy, hroot⟩
    by_cases hy : y ≠ 0
    · refine mem_zeroLocus_multiDegResultantIdeal_of_exists_commonRoot K d ⟨x / y, fun i ↦ ?_⟩
      have hdiv : (∑ j : Fin (d i + 1), a ⟨i, j⟩ * x ^ (d i - j.1) * y ^ j.1) / y ^ d i = 0 := by
        have hi := hroot i
        simp only [multiDegBinaryForm, Matrix.cons_val_zero, Matrix.cons_val_one] at hi
        rw [hi, zero_div]
      rw [div_eq_mul_inv, Finset.sum_mul] at hdiv
      refine Eq.trans ?_ hdiv
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 ≤ d i := Nat.le_of_lt_succ j.2
      have hpow : y ^ d i = y ^ (d i - j.1) * y ^ j.1 := by
        rw [← pow_add]; congr 1; omega
      have hinv : y ^ j.1 * (y ^ j.1)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero j.1 hy)
      rw [hpow, div_pow, div_eq_mul_inv, mul_inv]
      calc a ⟨i, j⟩ * (x ^ (d i - j.1) * (y ^ (d i - j.1))⁻¹)
          = a ⟨i, j⟩ * x ^ (d i - j.1) *
              (y ^ j.1 * (y ^ j.1)⁻¹) * (y ^ (d i - j.1))⁻¹ := by
              rw [hinv]; ring
        _ = a ⟨i, j⟩ * x ^ (d i - j.1) * y ^ j.1 *
              ((y ^ (d i - j.1))⁻¹ * (y ^ j.1)⁻¹) := by ring
    · push Not at hy
      subst hy
      have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
      refine mem_zeroLocus_multiDegResultantIdeal_of_leadingCoeff_eq_zero K d a fun i ↦ ?_
      have hi := hroot i
      simp only [multiDegBinaryForm, Matrix.cons_val_zero, Matrix.cons_val_one] at hi
      rw [Fin.sum_univ_succ] at hi
      have htail :
          ∑ r : Fin (d i), a ⟨i, r.succ⟩ * x ^ (d i - r.succ.1) * (0 : K) ^ r.succ.1 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp
      rw [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, htail, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero (d i) hx)
  · intro ha
    by_cases hlead : ∀ i : Fin n, a ⟨i, ⟨0, Nat.zero_lt_succ (d i)⟩⟩ = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, fun i ↦ ?_⟩
      simp only [multiDegBinaryForm, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Fin.sum_univ_succ]
      have h0 : a ⟨i, 0⟩ * (1 : K) ^ (d i - (0 : Fin (d i + 1)).1) *
          (0 : K) ^ (0 : Fin (d i + 1)).1 = 0 := by
        have hzero : (0 : Fin (d i + 1)) = ⟨0, Nat.zero_lt_succ (d i)⟩ := rfl
        rw [hzero, hlead i, zero_mul, zero_mul]
      have htail :
          ∑ r : Fin (d i), a ⟨i, r.succ⟩ * (1 : K) ^ (d i - r.succ.1) * (0 : K) ^ r.succ.1 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp
      rw [h0, htail, add_zero]
    · push Not at hlead
      obtain ⟨i₀, hi₀⟩ := hlead
      obtain ⟨x, hx⟩ :=
        exists_commonRoot_of_mem_zeroLocus_of_lead_ne_zero K d a ha i₀ (hd i₀) hi₀
      refine ⟨x, 1, Or.inr one_ne_zero, fun i ↦ ?_⟩
      simpa [multiDegBinaryForm] using hx i

end CommonRoots

/-! ### 4. Bilinear parameterization and Hilbert function upper bound -/

section BilinearUpperBound

variable (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ)

/-- Bilinear parameterization `MultiDegCoeffRing K d →ₐ[K] K[x, y, c_{i,k}]` sending
`a_{i,j} ↦ y c_{i,j} - x c_{i,j-1}` (with `c_{i,-1} = c_{i,d_i} = 0`), corresponding to the
factorization `g_i(x, y) = (y x' - x y') · h_i(x, y)` on the incidence variety `Y_{d_1,...,d_n}`. -/
noncomputable def multiDegBilinearAlgHom :
    MultiDegCoeffRing K d →ₐ[K] MvPolynomial (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) K :=
  MvPolynomial.aeval fun v : MultiDegCoeffVar d ↦
    (if hv : v.2.1 < d v.1 then
      MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr ⟨v.1, ⟨v.2.1, hv⟩⟩)
    else 0) -
    (if hv0 : 0 < v.2.1 then
      MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr ⟨v.1, ⟨v.2.1 - 1, by omega⟩⟩)
    else 0)

/-- Action of `multiDegBilinearAlgHom` on a generator `X ⟨i, j⟩`. -/
@[simp]
theorem multiDegBilinearAlgHom_X (i : Fin n) (j : Fin (d i + 1)) :
    multiDegBilinearAlgHom K d (MvPolynomial.X ⟨i, j⟩) =
      (if hj : j.1 < d i then
        MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr ⟨i, ⟨j.1, hj⟩⟩)
      else 0) -
      (if hj0 : 0 < j.1 then
        MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr ⟨i, ⟨j.1 - 1, by omega⟩⟩)
      else 0) := by
  simp [multiDegBilinearAlgHom]

private noncomputable def dehomogBilinAlgHom :
    MvPolynomial (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) K →ₐ[K]
      MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K :=
  MvPolynomial.aeval fun v ↦
    match v with
    | Sum.inl 0 => MvPolynomial.X none
    | Sum.inl 1 => 1
    | Sum.inr p => MvPolynomial.X (some p)

private noncomputable def shiftFwdAlgHom :
    MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K →ₐ[K]
      MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K :=
  MvPolynomial.aeval fun v ↦
    match v with
    | none => MvPolynomial.X none
    | some ⟨i, k⟩ =>
      ∑ r : Fin (k.1 + 1),
        MvPolynomial.X (some ⟨i, ⟨r.1, by omega⟩⟩) * MvPolynomial.X none ^ (k.1 - r.1)

private noncomputable def shiftBwdAlgHom :
    MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K →ₐ[K]
      MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K :=
  MvPolynomial.aeval fun v ↦
    match v with
    | none => MvPolynomial.X none
    | some ⟨i, k⟩ =>
      MvPolynomial.X (some ⟨i, k⟩) -
        if hk : 0 < k.1 then
          MvPolynomial.X none * MvPolynomial.X (some ⟨i, ⟨k.1 - 1, by omega⟩⟩)
        else 0

private lemma shiftBwd_comp_shiftFwd :
    (shiftBwdAlgHom K d).comp (shiftFwdAlgHom K d) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  rintro (_ | ⟨i, ⟨k, hk⟩⟩)
  · simp [shiftFwdAlgHom, shiftBwdAlgHom]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftFwdAlgHom, MvPolynomial.aeval_X,
      map_sum, map_mul, map_pow]
    have hnone : shiftBwdAlgHom K d (MvPolynomial.X none) = MvPolynomial.X none := by
      simp [shiftBwdAlgHom]
    simp only [hnone]
    have htel : ∀ m (hm : m < d i),
        ∑ r : Fin (m + 1),
          shiftBwdAlgHom K d (MvPolynomial.X (some ⟨i, ⟨r.1, by omega⟩⟩)) *
            MvPolynomial.X none ^ (m - r.1) =
          MvPolynomial.X (some ⟨i, ⟨m, hm⟩⟩) := by
      intro m
      induction m with
      | zero => intro hm; simp [shiftBwdAlgHom]
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hm' : m < d i := by omega
        have hhead :
            ∑ r : Fin (m + 1),
              shiftBwdAlgHom K d (MvPolynomial.X (some ⟨i, ⟨r.1, by omega⟩⟩)) *
                MvPolynomial.X none ^ (m + 1 - r.1) =
            MvPolynomial.X none * MvPolynomial.X (some ⟨i, ⟨m, hm'⟩⟩) := by
          have hpow : ∀ r : Fin (m + 1),
              (MvPolynomial.X none : MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) ^
                (m + 1 - r.1) =
              MvPolynomial.X none * MvPolynomial.X none ^ (m - r.1) := by
            intro r
            have hexp : m + 1 - r.1 = (m - r.1) + 1 := by omega
            rw [hexp, pow_succ, mul_comm]
          rw [← ih hm', Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hpow r]; ring
        have hlast :
            shiftBwdAlgHom K d (MvPolynomial.X (some ⟨i, ⟨m + 1, hm⟩⟩)) *
              MvPolynomial.X none ^ (m + 1 - (m + 1)) =
            MvPolynomial.X (some ⟨i, ⟨m + 1, hm⟩⟩) -
              MvPolynomial.X none * MvPolynomial.X (some ⟨i, ⟨m, hm'⟩⟩) := by
          simp [shiftBwdAlgHom]
        rw [hhead, hlast]
        ring
    exact htel k hk

private lemma shiftFwd_comp_dehomog_comp_bilin :
    ((shiftFwdAlgHom K d).comp (dehomogBilinAlgHom K d)).comp (multiDegBilinearAlgHom K d) =
      multiDegElimCoeffAlgHom K d := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, ⟨j, hj⟩⟩
  simp only [AlgHom.comp_apply, multiDegBilinearAlgHom_X, map_sub]
  by_cases hjd : j < d i
  · rw [multiDegElimCoeffAlgHom_X_of_lt K d i ⟨j, hj⟩ hjd]
    by_cases hj0 : 0 < j
    · simp only [hjd, hj0, ↓reduceDIte, map_mul, dehomogBilinAlgHom, MvPolynomial.aeval_X,
        one_mul, shiftFwdAlgHom]
      have hsplit := Fin.sum_univ_castSucc (n := j) (fun r : Fin (j + 1) ↦
        (MvPolynomial.X (some ⟨i, ⟨r.1, by omega⟩⟩) :
          MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) * MvPolynomial.X none ^ (j - r.1))
      rw [hsplit]
      have hcast :
          MvPolynomial.X none *
            ∑ r : Fin (j - 1 + 1),
              (MvPolynomial.X (some ⟨i, ⟨r.1, by omega⟩⟩) :
                MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) *
                MvPolynomial.X none ^ (j - 1 - r.1) =
          ∑ r : Fin j,
            MvPolynomial.X (some ⟨i, ⟨r.1, by omega⟩⟩) * MvPolynomial.X none ^ (j - r.1) := by
        have hjeq : j - 1 + 1 = j := by omega
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (finCongr hjeq) (fun _ ↦ by simp) fun r _ ↦ ?_
        have hexp : j - r.1 = (j - 1 - r.1) + 1 := by omega
        simp only [finCongr_apply, Fin.val_cast]
        rw [hexp, pow_succ]; ring
      rw [hcast]
      simp
    · have hj_zero : j = 0 := by omega
      subst hj_zero
      simp [dehomogBilinAlgHom, shiftFwdAlgHom, hjd]
  · have hjeq : j = d i := by omega
    subst hjeq
    have hEq : multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, ⟨d i, hj⟩⟩) =
        -∑ r : Fin (d i), MvPolynomial.X (some ⟨i, r⟩) * MvPolynomial.X none ^ (d i - r.1) :=
      multiDegElimCoeffAlgHom_X_last K d i
    rw [hEq]
    by_cases hdi : 0 < d i
    · simp only [lt_irrefl, ↓reduceDIte, map_zero, zero_sub, hdi, map_mul, dehomogBilinAlgHom,
        MvPolynomial.aeval_X, shiftFwdAlgHom]
      congr 1
      have hdeq : d i - 1 + 1 = d i := by omega
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (finCongr hdeq) (fun _ ↦ by simp) fun r _ ↦ ?_
      have hexp : d i - r.1 = (d i - 1 - r.1) + 1 := by omega
      have hfin : (⟨r.1, by omega⟩ : Fin (d i)) = Fin.cast hdeq r := by ext; rfl
      simp only [finCongr_apply, Fin.val_cast]
      rw [hexp, pow_succ, hfin]; ring
    · have hdi0 : d i = 0 := by omega
      simp [hdi0]

private def xyWeight : (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

private def cWeight : (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

private lemma multiDegBilinearAlgHom_isWeightedHomogeneous
    (w : (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) → ℕ)
    (hw : ∀ v : MultiDegCoeffVar d,
      MvPolynomial.IsWeightedHomogeneous w (multiDegBilinearAlgHom K d (MvPolynomial.X v)) 1)
    {m : ℕ} {P : MultiDegCoeffRing K d} (hP : P.IsHomogeneous m) :
    MvPolynomial.IsWeightedHomogeneous w (multiDegBilinearAlgHom K d P) m := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hdeg : e.degree = m := by
    have hw1 := hP (MvPolynomial.mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using hw1
  rw [← hdeg]
  have hc : MvPolynomial.monomial e (P.coeff e) =
      MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e 1 := by
    rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← zero_add e.degree]
  refine (MvPolynomial.isWeightedHomogeneous_C w _).mul ?_
  clear he hdeg hc
  induction e using Finsupp.induction with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one K w
  | single_add v k f _ _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single v k + f) (1 : K) =
        MvPolynomial.monomial (Finsupp.single v k) 1 * MvPolynomial.monomial f 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmon, map_mul, map_add Finsupp.degree, Finsupp.degree_single,
      ← MvPolynomial.X_pow_eq_monomial, map_pow]
    have hv := (hw v).pow k
    rw [smul_eq_mul, mul_one] at hv
    exact hv.mul ih

private lemma multiDegBilinearAlgHom_X_isWeightedHomogeneous_xy (v : MultiDegCoeffVar d) :
    MvPolynomial.IsWeightedHomogeneous (xyWeight d)
      (multiDegBilinearAlgHom K d (MvPolynomial.X v)) 1 := by
  rcases v with ⟨i, j⟩
  rw [multiDegBilinearAlgHom_X]
  refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
  · split_ifs
    · simpa [xyWeight] using
        (MvPolynomial.isWeightedHomogeneous_X K (xyWeight d) (Sum.inl 1)).mul
          (MvPolynomial.isWeightedHomogeneous_X K (xyWeight d) (Sum.inr _))
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  · split_ifs
    · simpa [xyWeight] using
        (MvPolynomial.isWeightedHomogeneous_X K (xyWeight d) (Sum.inl 0)).mul
          (MvPolynomial.isWeightedHomogeneous_X K (xyWeight d) (Sum.inr _))
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

private lemma multiDegBilinearAlgHom_X_isWeightedHomogeneous_c (v : MultiDegCoeffVar d) :
    MvPolynomial.IsWeightedHomogeneous (cWeight d)
      (multiDegBilinearAlgHom K d (MvPolynomial.X v)) 1 := by
  rcases v with ⟨i, j⟩
  rw [multiDegBilinearAlgHom_X]
  refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
  · split_ifs
    · simpa [cWeight] using
        (MvPolynomial.isWeightedHomogeneous_X K (cWeight d) (Sum.inl 1)).mul
          (MvPolynomial.isWeightedHomogeneous_X K (cWeight d) (Sum.inr _))
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  · split_ifs
    · simpa [cWeight] using
        (MvPolynomial.isWeightedHomogeneous_X K (cWeight d) (Sum.inl 0)).mul
          (MvPolynomial.isWeightedHomogeneous_X K (cWeight d) (Sum.inr _))
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

private lemma eq_zero_of_dehomog_eq_zero_of_xyHomog {m : ℕ}
    {Q : MvPolynomial (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) K}
    (hQ : MvPolynomial.IsWeightedHomogeneous (xyWeight d) Q m)
    (h0 : dehomogBilinAlgHom K d Q = 0) : Q = 0 := by
  let proj : ((Fin 2 ⊕ Σ i : Fin n, Fin (d i)) →₀ ℕ) →
      (Option (Σ i : Fin n, Fin (d i)) →₀ ℕ) := fun e ↦
    Finsupp.single none (e (Sum.inl 0)) +
      (Finsupp.comapDomain Sum.inr e Sum.inr_injective.injOn).mapDomain some
  have hproj_none : ∀ e, proj e none = e (Sum.inl 0) := fun e ↦ by
    simp [proj, Finsupp.mapDomain_of_notMem_range]
  have hproj_some : ∀ e p, proj e (some p) = e (Sum.inr p) := fun e p ↦ by
    simp only [proj, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]
    rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective _) _ p,
      Finsupp.comapDomain_apply]
  have hproj_mon : ∀ (e : (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) →₀ ℕ) (c : K),
      dehomogBilinAlgHom K d (MvPolynomial.monomial e c) = MvPolynomial.monomial (proj e) c := by
    intro e c
    have hc : MvPolynomial.monomial e c = MvPolynomial.C c * MvPolynomial.monomial e 1 := by
      rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    have h1 : dehomogBilinAlgHom K d (MvPolynomial.monomial e (1 : K)) =
        MvPolynomial.monomial (proj e) 1 := by
      clear hc c
      induction e using Finsupp.induction with
      | zero =>
        have hz : proj 0 = 0 := by
          ext w; rcases w with _ | p <;> simp [hproj_none, hproj_some]
        rw [hz, MvPolynomial.monomial_zero', MvPolynomial.monomial_zero', map_one, map_one,
          map_one]
      | single_add v k f _ _ ih =>
        have hmon : MvPolynomial.monomial (Finsupp.single v k + f) (1 : K) =
            MvPolynomial.monomial (Finsupp.single v k) 1 * MvPolynomial.monomial f 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        have hproj_add : proj (Finsupp.single v k + f) = proj (Finsupp.single v k) + proj f := by
          ext w; rcases w with _ | p <;> simp [hproj_none, hproj_some]
        have hX_mon : dehomogBilinAlgHom K d (MvPolynomial.X v) ^ k =
            MvPolynomial.monomial (proj (Finsupp.single v k)) (1 : K) := by
          rcases v with i | p
          · fin_cases i
            · simp only [dehomogBilinAlgHom, MvPolynomial.aeval_X, MvPolynomial.X_pow_eq_monomial]
              have heq : Finsupp.single none k = proj (Finsupp.single (Sum.inl 0) k) := by
                ext w; rcases w with _ | q <;> simp [hproj_none, hproj_some]
              change MvPolynomial.monomial (Finsupp.single none k) 1 =
                MvPolynomial.monomial (proj (Finsupp.single (Sum.inl 0) k)) 1
              rw [heq]
            · simp only [dehomogBilinAlgHom, MvPolynomial.aeval_X, one_pow]
              have hzero : proj (Finsupp.single (Sum.inl 1) k) = 0 := by
                ext w; rcases w with _ | q <;> simp [hproj_none, hproj_some]
              change (1 : MvPolynomial _ K) =
                MvPolynomial.monomial (proj (Finsupp.single (Sum.inl 1) k)) 1
              rw [hzero, MvPolynomial.monomial_zero', map_one]
          · simp only [dehomogBilinAlgHom, MvPolynomial.aeval_X, MvPolynomial.X_pow_eq_monomial]
            have heq : Finsupp.single (some p) k = proj (Finsupp.single (Sum.inr p) k) := by
              ext w; rcases w with _ | q <;> simp [hproj_none, hproj_some, Finsupp.single_apply]
            rw [heq]
        rw [hmon, map_mul, ← MvPolynomial.X_pow_eq_monomial, map_pow, ih, hX_mon,
          MvPolynomial.monomial_mul_monomial, one_mul, hproj_add]
    rw [h1, MvPolynomial.C_mul_monomial, mul_one]
  ext e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have he_supp : e ∈ Q.support := MvPolynomial.mem_support_iff.2 hne
  have hxy_sum : ∀ f ∈ Q.support, f (Sum.inl 0) + f (Sum.inl 1) = m := by
    intro f hf
    have hwf := hQ (MvPolynomial.mem_support_iff.1 hf)
    have heval : Finsupp.weight (xyWeight d) f = f (Sum.inl 0) + f (Sum.inl 1) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [xyWeight]
    omega
  have hcoeff0 : (dehomogBilinAlgHom K d Q).coeff (proj e) = 0 := by simp [h0]
  rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
  have hsingle :
      ∑ f ∈ Q.support, (dehomogBilinAlgHom K d (MvPolynomial.monomial f (Q.coeff f))).coeff
          (proj e) = Q.coeff e := by
    rw [Finset.sum_eq_single e]
    · rw [hproj_mon, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro f hf hfe
      rw [hproj_mon, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro hpeq
      exfalso
      apply hfe
      ext v
      rcases v with i | p
      · fin_cases i
        · have := DFunLike.congr_fun hpeq none
          simpa [hproj_none] using this
        · have h0eq : f (Sum.inl 0) = e (Sum.inl 0) := by
            have := DFunLike.congr_fun hpeq none
            simpa [hproj_none] using this
          have hfsum := hxy_sum f hf
          have hesum := hxy_sum e he_supp
          change f (Sum.inl 1) = e (Sum.inl 1)
          omega
      · have := DFunLike.congr_fun hpeq (some p)
        simpa [hproj_some] using this
    · intro hnot; exact absurd he_supp hnot
  rw [hsingle] at hcoeff0
  exact hne hcoeff0

/-- The kernel of `multiDegBilinearAlgHom K d` equals `multiDegResultantIdeal K d`. -/
theorem ker_multiDegBilinearAlgHom_eq_multiDegResultantIdeal :
    RingHom.ker (multiDegBilinearAlgHom K d).toRingHom = multiDegResultantIdeal K d := by
  rw [multiDegResultantIdeal_eq_ker_coeff]
  refine le_antisymm ?_ ?_
  · intro P hP
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hP ⊢
    have hcomp := AlgHom.congr_fun (shiftFwd_comp_dehomog_comp_bilin K d) P
    rw [← hcomp]
    simp [hP]
  · intro P hP
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hP ⊢
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hφm : multiDegElimCoeffAlgHom K d (MvPolynomial.homogeneousComponent m P) = 0 := by
      rw [multiDegElimCoeffAlgHom_homogeneousComponent, hP, map_zero]
    have hdehom0 : dehomogBilinAlgHom K d
        (multiDegBilinearAlgHom K d (MvPolynomial.homogeneousComponent m P)) = 0 := by
      have h1 : shiftFwdAlgHom K d (dehomogBilinAlgHom K d
          (multiDegBilinearAlgHom K d (MvPolynomial.homogeneousComponent m P))) = 0 := by
        have hcomp := AlgHom.congr_fun (shiftFwd_comp_dehomog_comp_bilin K d)
          (MvPolynomial.homogeneousComponent m P)
        simpa [AlgHom.comp_apply, hφm] using hcomp
      have h2 := congr_arg (shiftBwdAlgHom K d) h1
      have hid := AlgHom.congr_fun (shiftBwd_comp_shiftFwd K d)
        (dehomogBilinAlgHom K d
          (multiDegBilinearAlgHom K d (MvPolynomial.homogeneousComponent m P)))
      simpa [AlgHom.comp_apply] using hid.symm.trans h2
    exact eq_zero_of_dehomog_eq_zero_of_xyHomog K d
      (multiDegBilinearAlgHom_isWeightedHomogeneous K d (xyWeight d)
        (multiDegBilinearAlgHom_X_isWeightedHomogeneous_xy K d)
        (MvPolynomial.homogeneousComponent_isHomogeneous m P))
      hdehom0

end BilinearUpperBound

section HilbertUpperBound

/-- For any ideal `I = ker f` of a `K`-algebra map `f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K`,
the Hilbert function `hilbertFunction I m` equals the `K`-rank of the image of the degree-`m`
homogeneous submodule under `f`. -/
theorem hilbertFunction_eq_finrank_range_of_ker {σ τ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hker : RingHom.ker f.toRingHom = I) (m : ℕ) :
    MvPolynomial.hilbertFunction I m =
      Module.finrank K
        (LinearMap.range (f.toLinearMap.domRestrict (MvPolynomial.homogeneousSubmodule σ K m)))
          := by
  let fLin := f.toLinearMap.domRestrict (MvPolynomial.homogeneousSubmodule σ K m)
  have hker_lin : LinearMap.ker fLin = MvPolynomial.idealHomogeneousSubmodule I m := by
    ext ⟨p, hp⟩
    simp only [fLin, LinearMap.mem_ker, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply,
      MvPolynomial.mem_idealHomogeneousSubmodule_iff, ← hker, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hquot : MvPolynomial.GradedQuotient I m ≃ₗ[K] LinearMap.range fLin :=
    (Submodule.quotEquivOfEq _ _ hker_lin.symm).trans (LinearMap.quotKerEquivRange fLin)
  rw [MvPolynomial.hilbertFunction_def, hquot.finrank_eq]

/-- **Hilbert function upper bound for `multiDegResultantIdeal K d`**: for any field `K` and
degrees `d` with `1 ≤ degSum d`,
`hilbertFunction (multiDegResultantIdeal K d) m ≤ (m + 1) * Nat.choose (m + D - 1) (D - 1)`. -/
theorem hilbertFunction_multiDegResultantIdeal_le
    (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) (hD : 1 ≤ degSum d) (m : ℕ) :
    MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m ≤
      (m + 1) * Nat.choose (m + degSum d - 1) (degSum d - 1) := by
  classical
  rw [hilbertFunction_eq_finrank_range_of_ker
    (ker_multiDegBilinearAlgHom_eq_multiDegResultantIdeal K d) m]
  let S₁ := (Finset.univ : Finset (Fin 2)).finsuppAntidiag m
  let S₂ := (Finset.univ : Finset (Σ i : Fin n, Fin (d i))).finsuppAntidiag m
  let combine : ↥S₁ × ↥S₂ → ((Fin 2 ⊕ Σ i : Fin n, Fin (d i)) →₀ ℕ) := fun p ↦
    p.1.1.mapDomain Sum.inl + p.2.1.mapDomain Sum.inr
  let L : (↥S₁ × ↥S₂ → K) →ₗ[K] MvPolynomial (Fin 2 ⊕ Σ i : Fin n, Fin (d i)) K :=
    { toFun := fun c ↦ ∑ p : ↥S₁ × ↥S₂, c p • MvPolynomial.monomial (combine p) (1 : K)
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
  have hle : LinearMap.range ((multiDegBilinearAlgHom K d).toLinearMap.domRestrict
      (MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K m)) ≤ LinearMap.range L := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change multiDegBilinearAlgHom K d P ∈ LinearMap.range L
    have hxy := multiDegBilinearAlgHom_isWeightedHomogeneous K d (xyWeight d)
      (multiDegBilinearAlgHom_X_isWeightedHomogeneous_xy K d) hP
    have hc := multiDegBilinearAlgHom_isWeightedHomogeneous K d (cWeight d)
      (multiDegBilinearAlgHom_X_isWeightedHomogeneous_c K d) hP
    rw [(multiDegBilinearAlgHom K d P).as_sum]
    refine Submodule.sum_mem (LinearMap.range L) fun e he ↦ ?_
    let e₁ : Fin 2 →₀ ℕ := Finsupp.comapDomain Sum.inl e Sum.inl_injective.injOn
    let e₂ : (Σ i : Fin n, Fin (d i)) →₀ ℕ := Finsupp.comapDomain Sum.inr e Sum.inr_injective.injOn
    have he₁ : e₁ ∈ S₁ := by
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hwf := hxy (MvPolynomial.mem_support_iff.1 he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; simp),
        Fintype.sum_sum_type] at hwf
      have h1 : ∑ x : Fin 2, e₁ x = ∑ x : Fin 2, e (Sum.inl x) :=
        Finset.sum_congr rfl fun x _ ↦ Finsupp.comapDomain_apply _ _ _ _
      simpa [xyWeight, h1] using hwf
    have he₂ : e₂ ∈ S₂ := by
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hwf := hc (MvPolynomial.mem_support_iff.1 he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; simp),
        Fintype.sum_sum_type] at hwf
      have h2 : ∑ x : Σ i : Fin n, Fin (d i), e₂ x =
          ∑ x : Σ i : Fin n, Fin (d i), e (Sum.inr x) :=
        Finset.sum_congr rfl fun x _ ↦ Finsupp.comapDomain_apply _ _ _ _
      simpa [cWeight, h2] using hwf
    let p₀ : ↥S₁ × ↥S₂ := (⟨e₁, he₁⟩, ⟨e₂, he₂⟩)
    have hcomb : combine p₀ = e := by
      ext v
      rcases v with i | p
      · simp only [combine, p₀, Finsupp.add_apply]
        have hnot : (Sum.inl i : Fin 2 ⊕ Σ i : Fin n, Fin (d i)) ∉ Set.range Sum.inr := by
          rintro ⟨x, h⟩; cases h
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective e₁ i,
          Finsupp.mapDomain_of_notMem_range e₂ (Sum.inl i) hnot, add_zero,
          Finsupp.comapDomain_apply]
      · simp only [combine, p₀, Finsupp.add_apply]
        have hnot : (Sum.inr p : Fin 2 ⊕ Σ i : Fin n, Fin (d i)) ∉ Set.range Sum.inl := by
          rintro ⟨x, h⟩; cases h
        rw [Finsupp.mapDomain_of_notMem_range e₁ (Sum.inr p) hnot,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective e₂ p, zero_add,
          Finsupp.comapDomain_apply]
    refine ⟨Pi.single p₀ ((multiDegBilinearAlgHom K d P).coeff e), ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p₀]
    · rw [Pi.single_eq_same, hcomb, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · intro p _ hp
      rw [Pi.single_eq_of_ne hp, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h1 : Module.finrank K (LinearMap.range ((multiDegBilinearAlgHom K d).toLinearMap.domRestrict
      (MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K m))) ≤
      Module.finrank K (LinearMap.range L) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank K (LinearMap.range L) ≤ S₁.card * S₂.card := by
    calc Module.finrank K (LinearMap.range L)
        ≤ Module.finrank K (↥S₁ × ↥S₂ → K) := LinearMap.finrank_range_le L
      _ = Fintype.card (↥S₁ × ↥S₂) := Module.finrank_pi K
      _ = S₁.card * S₂.card := by simp
  have hS₁ : S₁.card = m + 1 := by
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    simp only [Finset.card_univ, Fintype.card_fin]
    have heq : 2 + m - 1 = m + 1 := by omega
    rw [heq, Nat.choose_succ_self_right]
  have hS₂ : S₂.card = Nat.choose (m + degSum d - 1) (degSum d - 1) := by
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    have hcard : (Finset.univ : Finset (Σ i : Fin n, Fin (d i))).card = degSum d := by
      simp [degSum]
    rw [hcard]
    have heq1 : degSum d + m - 1 = m + degSum d - 1 := by omega
    rw [heq1]
    have hsymm := Nat.choose_symm (show m ≤ m + degSum d - 1 by omega)
    have hsub : m + degSum d - 1 - m = degSum d - 1 := by omega
    rw [hsub] at hsymm
    exact hsymm.symm
  rw [hS₁, hS₂] at h2
  exact le_trans h1 h2

end HilbertUpperBound

end Papers.arxiv_2306_02085

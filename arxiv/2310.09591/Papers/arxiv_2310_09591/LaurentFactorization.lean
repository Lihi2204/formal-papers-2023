module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Dimitrov, Charles Paquette, David
   Wehlau, Tianyuan Xu, "Idempotents in the group algebra of the infinite dihedral group",
   arXiv:2310.09591, https://arxiv.org/abs/2310.09591. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Polynomial.Laurent.Units
public import TauCeti.RingTheory.Localization.PrincipalIdealRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Twisted Laurent Matrices and Reciprocal Factorization of Involutions

This module formalizes the Laurent-polynomial matrix model and explicit conjugator construction
used to classify involutions in the group algebra of the infinite dihedral group over a field of
characteristic different from `2` (Dimitrov–Paquette–Wehlau–Xu, arXiv:2310.09591, Section 3).
Throughout, no algebraic-closure assumption on the base field `K` is needed: the reciprocal
unique-factorization splitting and explicit matrix conjugation hold over any field `K` with
`(2 : K) ≠ 0`.

## Main declarations

* `UniqueFactorizationMonoid.exists_finset_associated_prod_of_involutive`: reciprocal prime-product
  splitting under an involutive ring endomorphism on an integral domain.
* `LaurentPolynomial.twistingMatrix`: the `2 × 2` matrix `![![f, invert g], ![g, invert f]]` over
  `R[T;T⁻¹]` representing `f(t) + s g(t)`.
* `LaurentPolynomial.IsTwistedBlock`: predicate characterizing `2 × 2` matrices over `R[T;T⁻¹]`
  in the image of `twistingMatrix`, with ring-closure lemmas.
* `LaurentPolynomial.stdInvolutionMatrix`: the model involutions `u_{ε, θ}` for `ε ∈ {1, -1}` and
  `θ ∈ {0, 1}`, coinciding with `{±s, ±st}`.
* `LaurentPolynomial.instIsPrincipalIdealRing`, `LaurentPolynomial.uniqueFactorizationMonoid`:
  principal ideal domain and unique factorization domain structure on `K[T;T⁻¹]` over a field `K`.
* `LaurentPolynomial.exists_prime_factorization_of_twistingMatrix_sq_eq_one`: simultaneous
  reciprocal prime factorization of `1 + f`, `1 - f`, `1 + f * invert f`, `g`, and `invert g`.
* `LaurentPolynomial.leftSplitFactor`, `LaurentPolynomial.rightSplitFactor`,
  `LaurentPolynomial.conjParamA`, `LaurentPolynomial.conjParamB`,
  `LaurentPolynomial.conjMatrixFrac`, `LaurentPolynomial.conjMatrixLaurent`,
  `LaurentPolynomial.conjMatrixLaurentInv`: the split factors `g₁, g₂`, rational parameters `a, b`,
  fraction-field conjugator `ν`, and Laurent preimage `ν₀` with explicit inverse `ν₀_inv`.
* `LaurentPolynomial.conjMatrixFrac_eq_map_conjMatrixLaurent`,
  `LaurentPolynomial.inv_conjMatrixFrac_eq_map_conjMatrixLaurentInv`,
  `LaurentPolynomial.conjMatrixLaurentInv_mul_twistingMatrix_mul_conjMatrixLaurent`,
  `LaurentPolynomial.inv_conjMatrixFrac_mul_map_twistingMatrix_mul_conjMatrixFrac`:
  integrality, unimodularity, invertibility in the twisted block subring, and conjugation of `u`
  to `u_{ε, θ}`.
* `LaurentPolynomial.exists_isTwistedBlock_conj_stdInvolutionMatrix`: every non-scalar twisted
  Laurent involution over a field of characteristic not `2` is conjugate via a twisted-block unit
  to `stdInvolutionMatrix K ε θ` with `ε ∈ {1, -1}` and `θ ∈ {0, 1}`.
* `LaurentPolynomial.eq_and_eq_of_stdInvolutionMatrix_conj`: uniqueness of `(ε, θ)` up to
  twisted-block conjugacy.

## Source correspondence

* `\label{u eps theta}` (`inv.tex` lines 280–293): `LaurentPolynomial.stdInvolutionMatrix`,
  `LaurentPolynomial.stdInvolutionMatrix_sq_eq_one`,
  `LaurentPolynomial.setOf_stdInvolutionMatrix_eq`.
* Involution reduction (`inv.tex` lines 299–317):
  `LaurentPolynomial.twistingMatrix_g_ne_zero_of_sq_eq_one`,
  `LaurentPolynomial.invert_eq_neg_of_twistingMatrix_sq_eq_one`,
  `LaurentPolynomial.mul_invert_sub_mul_invert_of_twistingMatrix_sq_eq_one`,
  `LaurentPolynomial.trace_eq_zero_of_twistingMatrix_sq_eq_one`,
  `LaurentPolynomial.det_eq_neg_one_of_twistingMatrix_sq_eq_one`.
* `\label{1plusf}`, `\label{1minusf}`, `\label{1-f^2}`, `\label{gg*}` (`inv.tex` lines 318–351):
  `UniqueFactorizationMonoid.exists_finset_associated_prod_of_involutive`,
  `LaurentPolynomial.exists_prime_factorization_of_invert_eq_neg`,
  `LaurentPolynomial.exists_prime_factorization_of_twistingMatrix_sq_eq_one`.
* `\label{g1g2}` (`inv.tex` lines 356–360): `LaurentPolynomial.leftSplitFactor`,
  `LaurentPolynomial.rightSplitFactor`, `LaurentPolynomial.leftSplitFactor_mul_rightSplitFactor`.
* `\label{ab def}` (`inv.tex` lines 362–366): `LaurentPolynomial.conjParamA`,
  `LaurentPolynomial.conjParamB`.
* `\label{nu def}` (`inv.tex` lines 368–375): `LaurentPolynomial.conjMatrixFrac`,
  `LaurentPolynomial.conjMatrixLaurent`, `LaurentPolynomial.conjMatrixLaurentInv`.
* `\label{quotients}` (`inv.tex` lines 405–411):
  `LaurentPolynomial.one_add_eq_leftSplitFactor_mul`,
  `LaurentPolynomial.one_sub_eq_rightSplitFactor_mul`.
* `\label{PropositionInvolutions}` (`inv.tex` lines 380–469):
  `LaurentPolynomial.conjMatrixFrac_eq_map_conjMatrixLaurent`,
  `LaurentPolynomial.det_conjMatrixFrac_eq_one`,
  `LaurentPolynomial.isUnit_conjMatrixFrac`,
  `LaurentPolynomial.inv_conjMatrixFrac_eq_map_conjMatrixLaurentInv`,
  `LaurentPolynomial.conjMatrixLaurentInv_mul_twistingMatrix_mul_conjMatrixLaurent`,
  `LaurentPolynomial.inv_conjMatrixFrac_mul_map_twistingMatrix_mul_conjMatrixFrac`,
  `LaurentPolynomial.exists_isTwistedBlock_conj_stdInvolutionMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2310_09591

namespace UniqueFactorizationMonoid

/-- If `σ` is an involutive ring endomorphism of an integral domain `A` and `g * σ g` is associated
to `∏ i, (p i * σ (p i))` for primes `p i`, then `g` is associated to
`(∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, σ (p i))` for some subset `I` of indices. -/
theorem exists_finset_associated_prod_of_involutive
    {A : Type*} [CommRing A] [IsDomain A]
    {σ : A →+* A} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {g : A} (hg : g ≠ 0)
    {p : Fin n → A} (hp : ∀ i, Prime (p i))
    (hprod : Associated (g * σ g) (∏ i, (p i * σ (p i)))) :
    ∃ I : Finset (Fin n), Associated g ((∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, σ (p i))) := by
  induction n generalizing g with
  | zero =>
    refine ⟨∅, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.compl_empty, mul_one] at hprod ⊢
    exact associated_one_iff_isUnit.mpr
      (isUnit_of_mul_isUnit_left (associated_one_iff_isUnit.mp hprod))
  | succ n ih =>
    have hq_prime : Prime (p (Fin.last n)) := hp (Fin.last n)
    have hq_ne : p (Fin.last n) ≠ 0 := hq_prime.ne_zero
    have hσq_ne : σ (p (Fin.last n)) ≠ 0 := fun h0 ↦
      hq_ne (by rw [← hσ (p (Fin.last n)), h0, map_zero])
    have hq_prod_ne : p (Fin.last n) * σ (p (Fin.last n)) ≠ 0 := mul_ne_zero hq_ne hσq_ne
    have hdvd_prod : p (Fin.last n) ∣ ∏ i, (p i * σ (p i)) :=
      dvd_trans ⟨σ (p (Fin.last n)), rfl⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    have hdvd_gg : p (Fin.last n) ∣ g * σ g := hdvd_prod.trans hprod.symm.dvd
    rcases hq_prime.dvd_or_dvd hdvd_gg with hdvd | hdvd
    · obtain ⟨h, rfl⟩ := hdvd
      have hh_ne : h ≠ 0 := right_ne_zero_of_mul hg
      have hprod' : Associated (h * σ h)
          (∏ i : Fin n, (p i.castSucc * σ (p i.castSucc))) := by
        obtain ⟨u, hu⟩ := hprod
        refine ⟨u, mul_left_cancel₀ hq_prod_ne ?_⟩
        rw [Fin.prod_univ_castSucc] at hu
        simp only [map_mul] at hu
        linear_combination hu
      obtain ⟨J, hJ⟩ := ih hh_ne (fun i ↦ hp i.castSucc) hprod'
      refine ⟨insert (Fin.last n) (J.map Fin.castSuccEmb), ?_⟩
      have hnotmem : Fin.last n ∉ J.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _
        exact (Fin.castSucc_lt_last j).ne
      have hcompl : (insert (Fin.last n) (J.map Fin.castSuccEmb))ᶜ =
          Jᶜ.map Fin.castSuccEmb := by
        ext x
        rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl
        · simp [(Fin.castSucc_lt_last j).ne]
        · simp [hnotmem]
      rw [Finset.prod_insert hnotmem, Finset.prod_map, hcompl, Finset.prod_map]
      simp only [Fin.castSuccEmb_apply, mul_assoc]
      exact hJ.mul_left (p (Fin.last n))
    · have hdvd' : σ (p (Fin.last n)) ∣ g := by
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨σ k, ?_⟩
        calc
          g = σ (σ g) := (hσ g).symm
          _ = σ (p (Fin.last n) * k) := by rw [hk]
          _ = σ (p (Fin.last n)) * σ k := map_mul σ _ _
      obtain ⟨h, rfl⟩ := hdvd'
      have hh_ne : h ≠ 0 := right_ne_zero_of_mul hg
      have hprod' : Associated (h * σ h)
          (∏ i : Fin n, (p i.castSucc * σ (p i.castSucc))) := by
        obtain ⟨u, hu⟩ := hprod
        refine ⟨u, mul_left_cancel₀ hq_prod_ne ?_⟩
        rw [Fin.prod_univ_castSucc] at hu
        simp only [map_mul, hσ (p (Fin.last n))] at hu
        linear_combination hu
      obtain ⟨J, hJ⟩ := ih hh_ne (fun i ↦ hp i.castSucc) hprod'
      refine ⟨J.map Fin.castSuccEmb, ?_⟩
      have hnotmem : Fin.last n ∉ Jᶜ.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _
        exact (Fin.castSucc_lt_last j).ne
      have hcompl : (J.map Fin.castSuccEmb)ᶜ =
          insert (Fin.last n) (Jᶜ.map Fin.castSuccEmb) := by
        ext x
        rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl
        · simp [(Fin.castSucc_lt_last j).ne]
        · simp [hnotmem]
      rw [hcompl, Finset.prod_insert hnotmem, Finset.prod_map, Finset.prod_map]
      simp only [Fin.castSuccEmb_apply]
      have hassoc1 := hJ.mul_left (σ (p (Fin.last n)))
      rwa [mul_left_comm] at hassoc1

end UniqueFactorizationMonoid

namespace LaurentPolynomial

open _root_.LaurentPolynomial
open scoped _root_.LaurentPolynomial

/-! ### `2 × 2` twisted Laurent matrices and standard involutions -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `2 × 2` twisted Laurent matrix associated to `f, g : R[T;T⁻¹]`, placing `f` and `invert f`
on the diagonal and `invert g` and `g` off the diagonal. -/
noncomputable def twistingMatrix (f g : R[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) R[T;T⁻¹] :=
  Matrix.of ![![f, invert g], ![g, invert f]]

theorem twistingMatrix_def (f g : R[T;T⁻¹]) :
    twistingMatrix f g = Matrix.of ![![f, invert g], ![g, invert f]] :=
  rfl

@[simp, grind =]
theorem twistingMatrix_apply_zero_zero (f g : R[T;T⁻¹]) :
    twistingMatrix f g 0 0 = f :=
  rfl

@[simp, grind =]
theorem twistingMatrix_apply_zero_one (f g : R[T;T⁻¹]) :
    twistingMatrix f g 0 1 = invert g :=
  rfl

@[simp, grind =]
theorem twistingMatrix_apply_one_zero (f g : R[T;T⁻¹]) :
    twistingMatrix f g 1 0 = g :=
  rfl

@[simp, grind =]
theorem twistingMatrix_apply_one_one (f g : R[T;T⁻¹]) :
    twistingMatrix f g 1 1 = invert f :=
  rfl

private lemma matrix_fin_two_ext {S : Type*} {M N : Matrix (Fin 2) (Fin 2) S}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

@[simp]
theorem twistingMatrix_zero_zero :
    twistingMatrix (0 : R[T;T⁻¹]) 0 = 0 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp

@[simp]
theorem twistingMatrix_one_zero :
    twistingMatrix (1 : R[T;T⁻¹]) 0 = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp

/-- Addition of twisted Laurent matrices adds their parameter pairs componentwise. -/
theorem twistingMatrix_add (f₁ g₁ f₂ g₂ : R[T;T⁻¹]) :
    twistingMatrix (f₁ + f₂) (g₁ + g₂) = twistingMatrix f₁ g₁ + twistingMatrix f₂ g₂ := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [map_add]

/-- Multiplication of twisted Laurent matrices corresponds to the twisted convolution law
`(f₁, g₁) * (f₂, g₂) = (f₁ * f₂ + invert g₁ * g₂, g₁ * f₂ + invert f₁ * g₂)`. -/
theorem twistingMatrix_mul (f₁ g₁ f₂ g₂ : R[T;T⁻¹]) :
    twistingMatrix f₁ g₁ * twistingMatrix f₂ g₂ =
      twistingMatrix (f₁ * f₂ + invert g₁ * g₂) (g₁ * f₂ + invert f₁ * g₂) := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, involutive_invert _, add_comm,
      mul_comm]

@[simp]
theorem twistingMatrix_inj {f₁ g₁ f₂ g₂ : R[T;T⁻¹]} :
    twistingMatrix f₁ g₁ = twistingMatrix f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun M ↦ M 0 0) h,
      by simpa using congr_arg (fun M ↦ M 1 0) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem trace_twistingMatrix (f g : R[T;T⁻¹]) :
    (twistingMatrix f g).trace = f + invert f := by
  rw [Matrix.trace_fin_two]
  rfl

/-- Predicate stating that a `2 × 2` matrix over `R[T;T⁻¹]` has the twisted block form
`M 1 1 = invert (M 0 0)` and `M 0 1 = invert (M 1 0)`. -/
def IsTwistedBlock (M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) : Prop :=
  M 1 1 = invert (M 0 0) ∧ M 0 1 = invert (M 1 0)

@[simp, grind =]
theorem isTwistedBlock_iff {M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]} :
    IsTwistedBlock M ↔ M 1 1 = invert (M 0 0) ∧ M 0 1 = invert (M 1 0) :=
  Iff.rfl

/-- Every `twistingMatrix f g` satisfies `IsTwistedBlock`. -/
theorem isTwistedBlock_twistingMatrix (f g : R[T;T⁻¹]) :
    IsTwistedBlock (twistingMatrix f g) :=
  ⟨rfl, rfl⟩

/-- Every matrix satisfying `IsTwistedBlock` is recovered from its first column via
`twistingMatrix`. -/
theorem eq_twistingMatrix_of_isTwistedBlock {M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]}
    (hM : IsTwistedBlock M) :
    M = twistingMatrix (M 0 0) (M 1 0) :=
  matrix_fin_two_ext rfl hM.2 rfl hM.1

/-- A `2 × 2` Laurent matrix satisfies `IsTwistedBlock` if and only if it is in the image of
`twistingMatrix`. -/
theorem isTwistedBlock_iff_exists_twistingMatrix {M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]} :
    IsTwistedBlock M ↔ ∃ f g : R[T;T⁻¹], M = twistingMatrix f g :=
  ⟨fun hM ↦ ⟨M 0 0, M 1 0, eq_twistingMatrix_of_isTwistedBlock hM⟩,
    fun ⟨f, g, hfg⟩ ↦ hfg ▸ isTwistedBlock_twistingMatrix f g⟩

/-- The zero `2 × 2` matrix satisfies `IsTwistedBlock`. -/
theorem isTwistedBlock_zero :
    IsTwistedBlock (0 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) := by
  simp

/-- The identity `2 × 2` matrix satisfies `IsTwistedBlock`. -/
theorem isTwistedBlock_one :
    IsTwistedBlock (1 : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) := by
  simp

/-- Sums of twisted-block matrices are twisted-block matrices. -/
theorem isTwistedBlock_add {M N : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]}
    (hM : IsTwistedBlock M) (hN : IsTwistedBlock N) :
    IsTwistedBlock (M + N) := by
  rw [isTwistedBlock_iff] at hM hN ⊢
  simp [hM.1, hM.2, hN.1, hN.2, map_add]

/-- Products of twisted-block matrices are twisted-block matrices. -/
theorem isTwistedBlock_mul {M N : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]}
    (hM : IsTwistedBlock M) (hN : IsTwistedBlock N) :
    IsTwistedBlock (M * N) := by
  rw [eq_twistingMatrix_of_isTwistedBlock hM, eq_twistingMatrix_of_isTwistedBlock hN,
    twistingMatrix_mul]
  exact isTwistedBlock_twistingMatrix _ _

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negation of a twisted Laurent matrix negates both parameters. -/
theorem twistingMatrix_neg (f g : R[T;T⁻¹]) :
    twistingMatrix (-f) (-g) = -twistingMatrix f g := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp

/-- Subtraction of twisted Laurent matrices subtracts their parameter pairs componentwise. -/
theorem twistingMatrix_sub (f₁ g₁ f₂ g₂ : R[T;T⁻¹]) :
    twistingMatrix (f₁ - f₂) (g₁ - g₂) = twistingMatrix f₁ g₁ - twistingMatrix f₂ g₂ := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [map_sub]

@[simp]
theorem det_twistingMatrix (f g : R[T;T⁻¹]) :
    (twistingMatrix f g).det = f * invert f - g * invert g := by
  rw [Matrix.det_fin_two]
  simp [mul_comm]

/-- Negation preserves `IsTwistedBlock`. -/
theorem isTwistedBlock_neg {M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]}
    (hM : IsTwistedBlock M) :
    IsTwistedBlock (-M) := by
  rw [isTwistedBlock_iff] at hM ⊢
  simp [hM.1, hM.2]

/-- Subtraction preserves `IsTwistedBlock`. -/
theorem isTwistedBlock_sub {M N : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]}
    (hM : IsTwistedBlock M) (hN : IsTwistedBlock N) :
    IsTwistedBlock (M - N) := by
  rw [sub_eq_add_neg]
  exact isTwistedBlock_add hM (isTwistedBlock_neg hN)

/-- The model off-diagonal matrix `u_{ε, θ} = ![![0, C ε * T (-θ)], ![C ε * T θ, 0]]` over
`K[T;T⁻¹]`. -/
noncomputable def stdInvolutionMatrix (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    Matrix (Fin 2) (Fin 2) K[T;T⁻¹] :=
  Matrix.of ![![0, C ε * T (-θ)], ![C ε * T θ, 0]]

theorem stdInvolutionMatrix_def (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K ε θ = Matrix.of ![![0, C ε * T (-θ)], ![C ε * T θ, 0]] :=
  rfl

@[simp, grind =]
theorem stdInvolutionMatrix_apply_zero_zero (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K ε θ 0 0 = 0 :=
  rfl

@[simp, grind =]
theorem stdInvolutionMatrix_apply_zero_one (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K ε θ 0 1 = C ε * T (-θ) :=
  rfl

@[simp, grind =]
theorem stdInvolutionMatrix_apply_one_zero (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K ε θ 1 0 = C ε * T θ :=
  rfl

@[simp, grind =]
theorem stdInvolutionMatrix_apply_one_one (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K ε θ 1 1 = 0 :=
  rfl

/-- `stdInvolutionMatrix K ε θ` equals `twistingMatrix 0 (C ε * T θ)`. -/
theorem stdInvolutionMatrix_eq_twistingMatrix (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K ε θ = twistingMatrix 0 (C ε * T θ) := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp

/-- Every `stdInvolutionMatrix K ε θ` satisfies `IsTwistedBlock`. -/
theorem isTwistedBlock_stdInvolutionMatrix (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    IsTwistedBlock (stdInvolutionMatrix K ε θ) := by
  rw [stdInvolutionMatrix_eq_twistingMatrix]
  exact isTwistedBlock_twistingMatrix _ _

@[simp]
theorem stdInvolutionMatrix_neg_left (K : Type*) [CommRing K] (ε : K) (θ : ℤ) :
    stdInvolutionMatrix K (-ε) θ = -stdInvolutionMatrix K ε θ := by
  rw [stdInvolutionMatrix_eq_twistingMatrix, stdInvolutionMatrix_eq_twistingMatrix,
    ← twistingMatrix_neg]
  simp

/-- When `ε = 1` or `ε = -1`, `stdInvolutionMatrix K ε θ` squares to `1`. -/
theorem stdInvolutionMatrix_sq_eq_one {K : Type*} [CommRing K] {ε : K}
    (hε : ε = 1 ∨ ε = -1) (θ : ℤ) :
    stdInvolutionMatrix K ε θ ^ 2 = 1 := by
  have hε2 : C ε * C ε = (1 : K[T;T⁻¹]) := by
    rcases hε with rfl | rfl <;> simp
  rw [sq, stdInvolutionMatrix_eq_twistingMatrix, twistingMatrix_mul]
  have h1 : (0 : K[T;T⁻¹]) * 0 + invert (C ε * T θ) * (C ε * T θ) = 1 := by
    calc
      (0 : K[T;T⁻¹]) * 0 + invert (C ε * T θ) * (C ε * T θ)
        = (C ε * C ε) * (T (-θ) * T θ) := by
          simp only [map_mul, invert_C, invert_T, mul_zero, zero_add]
          ring
      _ = 1 := by rw [hε2, ← T_add, neg_add_cancel, T_zero, one_mul]
  rw [h1]
  simp only [mul_zero, map_zero, zero_mul, add_zero, twistingMatrix_one_zero]

/-- `stdInvolutionMatrix K 1 0` is the generator matrix `s = twistingMatrix 0 1`. -/
theorem stdInvolutionMatrix_one_zero (K : Type*) [CommRing K] :
    stdInvolutionMatrix K 1 0 = twistingMatrix 0 1 := by
  simp [stdInvolutionMatrix_eq_twistingMatrix]

/-- `stdInvolutionMatrix K (-1) 0` is `-s = -twistingMatrix 0 1`. -/
theorem stdInvolutionMatrix_neg_one_zero (K : Type*) [CommRing K] :
    stdInvolutionMatrix K (-1) 0 = -twistingMatrix 0 1 := by
  simp [stdInvolutionMatrix_one_zero]

/-- `stdInvolutionMatrix K 1 1` is `st = twistingMatrix 0 (T 1)`. -/
theorem stdInvolutionMatrix_one_one (K : Type*) [CommRing K] :
    stdInvolutionMatrix K 1 1 = twistingMatrix 0 (T 1) := by
  simp [stdInvolutionMatrix_eq_twistingMatrix]

/-- `stdInvolutionMatrix K (-1) 1` is `-st = -twistingMatrix 0 (T 1)`. -/
theorem stdInvolutionMatrix_neg_one_one (K : Type*) [CommRing K] :
    stdInvolutionMatrix K (-1) 1 = -twistingMatrix 0 (T 1) := by
  simp [stdInvolutionMatrix_one_one]

/-- The family `{stdInvolutionMatrix K ε θ | ε ∈ {1, -1}, θ ∈ {0, 1}}` coincides with the four
matrices `{s, -s, st, -st}` represented via `twistingMatrix`. -/
theorem setOf_stdInvolutionMatrix_eq (K : Type*) [CommRing K] :
    {u : Matrix (Fin 2) (Fin 2) K[T;T⁻¹] |
      ∃ ε θ, (ε = 1 ∨ ε = -1) ∧ (θ = 0 ∨ θ = 1) ∧ u = stdInvolutionMatrix K ε θ} =
    {twistingMatrix 0 1, -twistingMatrix 0 1,
      twistingMatrix 0 (T 1), -twistingMatrix 0 (T 1)} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ε, θ, rfl | rfl, rfl | rfl, rfl⟩
    · exact Or.inl (stdInvolutionMatrix_one_zero K)
    · exact Or.inr (Or.inr (Or.inl (stdInvolutionMatrix_one_one K)))
    · exact Or.inr (Or.inl (stdInvolutionMatrix_neg_one_zero K))
    · exact Or.inr (Or.inr (Or.inr (stdInvolutionMatrix_neg_one_one K)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, 0, Or.inl rfl, Or.inl rfl, (stdInvolutionMatrix_one_zero K).symm⟩
    · exact ⟨-1, 0, Or.inr rfl, Or.inl rfl, (stdInvolutionMatrix_neg_one_zero K).symm⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inr rfl, (stdInvolutionMatrix_one_one K).symm⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inr rfl, (stdInvolutionMatrix_neg_one_one K).symm⟩

/-- Left factor `g₁ = C ε * T k₁ * ∏ i ∈ I, p i` in `K[T;T⁻¹]`. -/
noncomputable def leftSplitFactor {K : Type*} [CommRing K] (ε : K) (k₁ : ℤ)
    {n : ℕ} (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n)) : K[T;T⁻¹] :=
  C ε * T k₁ * ∏ i ∈ I, p i

theorem leftSplitFactor_def {K : Type*} [CommRing K] (ε : K) (k₁ : ℤ)
    {n : ℕ} (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n)) :
    leftSplitFactor ε k₁ p I = C ε * T k₁ * ∏ i ∈ I, p i :=
  rfl

/-- Right factor `g₂ = C δ * T k₂ * ∏ i ∈ Iᶜ, invert (p i)` in `K[T;T⁻¹]`. -/
noncomputable def rightSplitFactor {K : Type*} [CommRing K] (δ : K) (k₂ : ℤ)
    {n : ℕ} (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n)) : K[T;T⁻¹] :=
  C δ * T k₂ * ∏ i ∈ Iᶜ, invert (p i)

theorem rightSplitFactor_def {K : Type*} [CommRing K] (δ : K) (k₂ : ℤ)
    {n : ℕ} (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n)) :
    rightSplitFactor δ k₂ p I = C δ * T k₂ * ∏ i ∈ Iᶜ, invert (p i) :=
  rfl

@[simp]
theorem invert_leftSplitFactor {K : Type*} [CommRing K] (ε : K) (k₁ : ℤ)
    {n : ℕ} (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n)) :
    invert (leftSplitFactor ε k₁ p I) = C ε * T (-k₁) * ∏ i ∈ I, invert (p i) := by
  simp [leftSplitFactor_def, map_prod]

@[simp]
theorem invert_rightSplitFactor {K : Type*} [CommRing K] (δ : K) (k₂ : ℤ)
    {n : ℕ} (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n)) :
    invert (rightSplitFactor δ k₂ p I) = C δ * T (-k₂) * ∏ i ∈ Iᶜ, p i := by
  rw [rightSplitFactor_def]
  simp only [map_mul, invert_C, invert_T, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ involutive_invert (p i)

/-- The split factors `leftSplitFactor` and `rightSplitFactor` multiply to `g`. -/
theorem leftSplitFactor_mul_rightSplitFactor {K : Type*} [CommRing K]
    {ε δ γ : K} {k₁ k₂ l : ℤ} {n : ℕ} {p : Fin n → K[T;T⁻¹]} {I : Finset (Fin n)}
    {g : K[T;T⁻¹]} (hγ : γ = ε * δ) (hk : k₁ + k₂ = l)
    (hg : g = C γ * T l * (∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, invert (p i))) :
    leftSplitFactor ε k₁ p I * rightSplitFactor δ k₂ p I = g := by
  rw [leftSplitFactor_def, rightSplitFactor_def, hg, hγ, ← hk, map_mul, T_add]
  ring

/-- Polynomial form of `(1 + f) / g₁ = ε t^{-θ} g₂^*` in `K[T;T⁻¹]`. -/
theorem one_add_eq_leftSplitFactor_mul {K : Type*} [CommRing K]
    {ε δ : K} {k₁ k₂ l m θ : ℤ} {n : ℕ} {p : Fin n → K[T;T⁻¹]} {I : Finset (Fin n)}
    {f : K[T;T⁻¹]} (hε : ε = 1 ∨ ε = -1)
    (hk₁ : 2 * k₁ = l + m + θ) (hk₂ : 2 * k₂ = l - m - θ)
    (h1f : 1 + f = C δ * T m * ∏ i, p i) :
    1 + f = leftSplitFactor ε k₁ p I *
      (C ε * T (-θ) * invert (rightSplitFactor δ k₂ p I)) := by
  have hε2 : C ε * C ε = (1 : K[T;T⁻¹]) := by
    rcases hε with rfl | rfl <;> simp
  have hexp : k₁ + (-θ + -k₂) = m := by omega
  rw [h1f, leftSplitFactor_def, invert_rightSplitFactor, ← Finset.prod_mul_prod_compl I p]
  calc
    C δ * T m * ((∏ i ∈ I, p i) * ∏ i ∈ Iᶜ, p i)
      = (C ε * C ε) * C δ * T (k₁ + (-θ + -k₂)) *
          ((∏ i ∈ I, p i) * ∏ i ∈ Iᶜ, p i) := by rw [hε2, one_mul, hexp]
    _ = C ε * T k₁ * (∏ i ∈ I, p i) *
          (C ε * T (-θ) * (C δ * T (-k₂) * ∏ i ∈ Iᶜ, p i)) := by
        rw [T_add, T_add]
        ring

/-- Polynomial form of `(1 - f) / g₂ = ε t^θ g₁^*` in `K[T;T⁻¹]`. -/
theorem one_sub_eq_rightSplitFactor_mul {K : Type*} [CommRing K]
    {ε δ : K} {k₁ k₂ l m θ : ℤ} {n : ℕ} {p : Fin n → K[T;T⁻¹]} {I : Finset (Fin n)}
    {f : K[T;T⁻¹]} (hε : ε = 1 ∨ ε = -1)
    (hk₁ : 2 * k₁ = l + m + θ) (hk₂ : 2 * k₂ = l - m - θ)
    (h1mf : 1 - f = C δ * T (-m) * ∏ i, invert (p i)) :
    1 - f = rightSplitFactor δ k₂ p I *
      (C ε * T θ * invert (leftSplitFactor ε k₁ p I)) := by
  have hε2 : C ε * C ε = (1 : K[T;T⁻¹]) := by
    rcases hε with rfl | rfl <;> simp
  have hexp : k₂ + (θ + -k₁) = -m := by omega
  rw [h1mf, rightSplitFactor_def, invert_leftSplitFactor,
    ← Finset.prod_mul_prod_compl I (fun i ↦ invert (p i))]
  calc
    C δ * T (-m) * ((∏ i ∈ I, invert (p i)) * ∏ i ∈ Iᶜ, invert (p i))
      = C δ * (C ε * C ε) * T (k₂ + (θ + -k₁)) *
          ((∏ i ∈ I, invert (p i)) * ∏ i ∈ Iᶜ, invert (p i)) := by rw [hε2, mul_one, hexp]
    _ = C δ * T k₂ * (∏ i ∈ Iᶜ, invert (p i)) *
          (C ε * T θ * (C ε * T (-k₁) * ∏ i ∈ I, invert (p i))) := by
        rw [T_add, T_add]
        ring

end CommRing

/-! ### Involution equation reduction and UFD reciprocal factorization -/

/-- Over a field `K`, the Laurent polynomial ring `K[T;T⁻¹]` is a principal ideal ring, as the
localization of the Euclidean domain `Polynomial K` away from `Polynomial.X`. -/
instance instIsPrincipalIdealRing (K : Type*) [Field K] : IsPrincipalIdealRing K[T;T⁻¹] :=
  IsLocalization.isPrincipalIdealRing (Submonoid.powers (Polynomial.X : Polynomial K)) K[T;T⁻¹]

/-- Over a field `K`, `K[T;T⁻¹]` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid (K : Type*) [Field K] :
    _root_.UniqueFactorizationMonoid K[T;T⁻¹] :=
  inferInstance

section Field

variable {K : Type*} [Field K]

private lemma sq_twistingMatrix_iff {f g : K[T;T⁻¹]} :
    twistingMatrix f g ^ 2 = 1 ↔ f ^ 2 + invert g * g = 1 ∧ (g * f + invert f * g) = 0 := by
  rw [sq, twistingMatrix_mul, ← twistingMatrix_one_zero, twistingMatrix_inj]
  simp only [sq]

/-- For a non-scalar involution `u = twistingMatrix f g` (`u ^ 2 = 1`, `u ≠ 1`, `u ≠ -1`), the
off-diagonal entry `g` is nonzero. -/
theorem twistingMatrix_g_ne_zero_of_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    g ≠ 0 := by
  intro hg0
  subst hg0
  obtain ⟨hf2, -⟩ := sq_twistingMatrix_iff.mp hu
  simp only [map_zero, zero_mul, add_zero] at hf2
  rcases sq_eq_one_iff.mp hf2 with rfl | rfl
  · exact hu1 twistingMatrix_one_zero
  · apply hun1
    rw [← twistingMatrix_one_zero, ← twistingMatrix_neg, neg_zero]

/-- For a non-scalar involution `u = twistingMatrix f g`, `f` is skew-reciprocal
(`invert f = -f`). -/
theorem invert_eq_neg_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    invert f = -f := by
  have hg : g ≠ 0 := twistingMatrix_g_ne_zero_of_sq_eq_one hu hu1 hun1
  obtain ⟨-, hgf⟩ := sq_twistingMatrix_iff.mp hu
  have hsum : (f + invert f) * g = 0 := by linear_combination hgf
  have hf0 : f + invert f = 0 := (mul_eq_zero.mp hsum).resolve_right hg
  exact eq_neg_of_add_eq_zero_right hf0

/-- For a non-scalar involution `u = twistingMatrix f g`, `f * invert f - g * invert g = -1` and
`g * invert g = (1 + f) * (1 - f)`. -/
theorem mul_invert_sub_mul_invert_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    f * invert f - g * invert g = -1 ∧ g * invert g = (1 + f) * (1 - f) := by
  have hinv : invert f = -f := invert_eq_neg_of_twistingMatrix_sq_eq_one hu hu1 hun1
  obtain ⟨hf2, -⟩ := sq_twistingMatrix_iff.mp hu
  rw [hinv]
  exact ⟨by linear_combination -hf2, by linear_combination hf2⟩

/-- Every non-scalar involution `twistingMatrix f g` has trace `0`. -/
theorem trace_eq_zero_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    (twistingMatrix f g).trace = 0 := by
  rw [trace_twistingMatrix, invert_eq_neg_of_twistingMatrix_sq_eq_one hu hu1 hun1, add_neg_cancel]

/-- Every non-scalar involution `twistingMatrix f g` has determinant `-1`. -/
theorem det_eq_neg_one_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    (twistingMatrix f g).det = -1 := by
  rw [det_twistingMatrix]
  exact (mul_invert_sub_mul_invert_of_twistingMatrix_sq_eq_one hu hu1 hun1).1

private lemma mul_invert_ne_zero {g : K[T;T⁻¹]} (hg : g ≠ 0) : g * invert g ≠ 0 :=
  mul_ne_zero hg fun h0 ↦ hg (by rw [← involutive_invert g, h0, map_zero])

/-- For a non-scalar involution `twistingMatrix f g`, `1 + f ≠ 0`. -/
theorem one_add_ne_zero_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    1 + f ≠ 0 := by
  have hg : g ≠ 0 := twistingMatrix_g_ne_zero_of_sq_eq_one hu hu1 hun1
  have hprod : g * invert g = (1 + f) * (1 - f) :=
    (mul_invert_sub_mul_invert_of_twistingMatrix_sq_eq_one hu hu1 hun1).2
  exact fun h1f ↦ mul_invert_ne_zero hg (by rw [hprod, h1f, zero_mul])

/-- For a non-scalar involution `twistingMatrix f g`, `1 - f ≠ 0`. -/
theorem one_sub_ne_zero_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    1 - f ≠ 0 := by
  have hg : g ≠ 0 := twistingMatrix_g_ne_zero_of_sq_eq_one hu hu1 hun1
  have hprod : g * invert g = (1 + f) * (1 - f) :=
    (mul_invert_sub_mul_invert_of_twistingMatrix_sq_eq_one hu hu1 hun1).2
  exact fun h1f ↦ mul_invert_ne_zero hg (by rw [hprod, h1f, mul_zero])

/-- Simultaneous reciprocal prime factorization of `1 + f`, `1 - f`, `1 + f * invert f`, `g`, and
`invert g` in `K[T;T⁻¹]` when `invert f = -f`, `1 + f ≠ 0`, `g ≠ 0`, and
`g * invert g = (1 + f) * (1 - f)`. -/
theorem exists_prime_factorization_of_invert_eq_neg {f g : K[T;T⁻¹]}
    (h1f : 1 + f ≠ 0) (hinv : invert f = -f)
    (hgg : g * invert g = (1 + f) * (1 - f)) (hg : g ≠ 0) :
    ∃ (n : ℕ) (δ : K) (m : ℤ) (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n))
      (γ : K) (l : ℤ) (ε : K) (θ : ℤ),
      δ ≠ 0 ∧ γ ≠ 0 ∧ (∀ i, Prime (p i)) ∧
      1 + f = C δ * T m * (∏ i, p i) ∧
      1 - f = C δ * T (-m) * (∏ i, invert (p i)) ∧
      1 + f * invert f = C (δ ^ 2) * (∏ i, (p i * invert (p i))) ∧
      g = C γ * T l * (∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, invert (p i)) ∧
      invert g = C γ * T (-l) * (∏ i ∈ I, invert (p i)) * (∏ i ∈ Iᶜ, p i) ∧
      γ ^ 2 = δ ^ 2 ∧ (ε = 1 ∨ ε = -1) ∧ γ = ε * δ ∧ δ = ε * γ ∧
      (θ = 0 ∨ θ = 1) ∧
      ∃ k₁ k₂ : ℤ, 2 * k₁ = l + m + θ ∧ 2 * k₂ = l - m - θ := by
  obtain ⟨s, hs_prime, hs_assoc⟩ :=
    _root_.UniqueFactorizationMonoid.exists_prime_factors (1 + f) h1f
  let L : List K[T;T⁻¹] := s.toList
  let n : ℕ := L.length
  let p : Fin n → K[T;T⁻¹] := fun i ↦ L[i.1]
  have hp_prime : ∀ i, Prime (p i) := fun i ↦
    hs_prime _ (Multiset.mem_toList.mp (List.getElem_mem i.isLt))
  have hp_prod : ∏ i, p i = s.prod := by
    change ∏ i : Fin L.length, L[i.1] = s.prod
    rw [Fin.prod_univ_getElem, ← Multiset.prod_coe, Multiset.coe_toList]
  obtain ⟨u, hu⟩ := hs_assoc
  obtain ⟨δ, hδ_unit, m, hδm⟩ := isUnit_iff.mp u.isUnit
  have hδ : δ ≠ 0 := isUnit_iff_ne_zero.mp hδ_unit
  have eq_1plusf : 1 + f = C δ * T m * ∏ i, p i := by
    rw [hp_prod, ← hu, ← hδm, mul_comm]
  have eq_1minusf : 1 - f = C δ * T (-m) * ∏ i, invert (p i) := by
    calc
      1 - f = 1 + invert f := by rw [hinv, sub_eq_add_neg]
      _ = invert (1 + f) := by simp
      _ = invert (C δ * T m * ∏ i, p i) := by rw [eq_1plusf]
      _ = C δ * T (-m) * ∏ i, invert (p i) := by simp [map_prod]
  have hprod_mul : (1 + f) * (1 - f) = C (δ ^ 2) * ∏ i, (p i * invert (p i)) := by
    rw [eq_1plusf, eq_1minusf]
    calc
      (C δ * T m * ∏ i, p i) * (C δ * T (-m) * ∏ i, invert (p i))
        = (C δ * C δ) * (T m * T (-m)) * ((∏ i, p i) * ∏ i, invert (p i)) := by ring
      _ = C (δ ^ 2) * ∏ i, (p i * invert (p i)) := by
        rw [← map_mul, ← sq, ← T_add, add_neg_cancel, T_zero, mul_one, ← Finset.prod_mul_distrib]
  have eq_1add_ff : 1 + f * invert f = C (δ ^ 2) * ∏ i, (p i * invert (p i)) := by
    have hff : 1 + f * invert f = (1 + f) * (1 - f) := by
      rw [hinv]
      ring
    rw [hff, hprod_mul]
  let σ : K[T;T⁻¹] →+* K[T;T⁻¹] := (invert : K[T;T⁻¹] ≃ₐ[K] K[T;T⁻¹]).toRingHom
  have hδ2_unit : IsUnit (C (δ ^ 2) : K[T;T⁻¹]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hδ))
  have hassoc_gg : Associated (g * σ g) (∏ i, (p i * σ (p i))) := by
    refine Associated.symm ⟨hδ2_unit.unit, ?_⟩
    change (∏ i, (p i * invert (p i))) * (hδ2_unit.unit : K[T;T⁻¹]) = g * invert g
    rw [IsUnit.unit_spec, mul_comm, ← hprod_mul, hgg]
  obtain ⟨I, hI_assoc⟩ := UniqueFactorizationMonoid.exists_finset_associated_prod_of_involutive
    (fun x ↦ involutive_invert x) hg hp_prime hassoc_gg
  obtain ⟨v, hv⟩ := hI_assoc.symm
  obtain ⟨γ, hγ_unit, l, hγl⟩ := isUnit_iff.mp v.isUnit
  have hγ : γ ≠ 0 := isUnit_iff_ne_zero.mp hγ_unit
  have eq_g : g = C γ * T l * (∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, invert (p i)) := by
    have hv' : ((∏ i ∈ I, p i) * ∏ i ∈ Iᶜ, invert (p i)) * (C γ * T l) = g := by
      simpa [σ, hγl] using hv
    linear_combination -hv'
  have eq_inv_g : invert g = C γ * T (-l) * (∏ i ∈ I, invert (p i)) * (∏ i ∈ Iᶜ, p i) := by
    rw [eq_g]
    simp only [map_mul, invert_C, invert_T, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ involutive_invert (p i)
  have hprod_ne : (∏ i, (p i * invert (p i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_invert_ne_zero (hp_prime i).ne_zero
  have hC_sq : C (γ ^ 2) = (C (δ ^ 2) : K[T;T⁻¹]) := by
    apply mul_right_cancel₀ hprod_ne
    have hgg_γ : g * invert g = C (γ ^ 2) * ∏ i, (p i * invert (p i)) := by
      rw [eq_inv_g, eq_g, ← Finset.prod_mul_prod_compl I (fun i ↦ p i * invert (p i))]
      calc
        C γ * T l * (∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, invert (p i)) *
            (C γ * T (-l) * (∏ i ∈ I, invert (p i)) * ∏ i ∈ Iᶜ, p i)
          = (C γ * C γ) * (T l * T (-l)) *
              (((∏ i ∈ I, p i) * ∏ i ∈ I, invert (p i)) *
                ((∏ i ∈ Iᶜ, p i) * ∏ i ∈ Iᶜ, invert (p i))) := by ring
        _ = C (γ ^ 2) * ((∏ i ∈ I, (p i * invert (p i))) *
              ∏ i ∈ Iᶜ, (p i * invert (p i))) := by
            rw [← map_mul, ← sq, ← T_add, add_neg_cancel, T_zero, mul_one,
              Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [← hgg_γ, hgg, hprod_mul]
  have hγδ_sq : γ ^ 2 = δ ^ 2 := by
    have hc := congr_arg (fun q : K[T;T⁻¹] ↦ q.coeff 0) hC_sq
    simpa only [C_apply, ite_true] using hc
  have hε_exists : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ γ = ε * δ ∧ δ = ε * γ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hγδ_sq with hγδ | hγδ
    · exact ⟨1, Or.inl rfl, by simp [hγδ], by simp [hγδ]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hγδ], by linear_combination hγδ⟩
  obtain ⟨ε, hε, hγ_eq, hδ_eq⟩ := hε_exists
  let θ : ℤ := (l + m) % 2
  have hθ : θ = 0 ∨ θ = 1 := Int.emod_two_eq_zero_or_one (l + m)
  have hk_exists : ∃ k₁ k₂ : ℤ, 2 * k₁ = l + m + θ ∧ 2 * k₂ = l - m - θ :=
    ⟨(l + m + θ) / 2, (l - m - θ) / 2, by omega, by omega⟩
  exact ⟨n, δ, m, p, I, γ, l, ε, θ, hδ, hγ, hp_prime, eq_1plusf, eq_1minusf, eq_1add_ff,
    eq_g, eq_inv_g, hγδ_sq, hε, hγ_eq, hδ_eq, hθ, hk_exists⟩

/-- Simultaneous reciprocal prime factorization attached directly to any non-scalar involution
`twistingMatrix f g` (`twistingMatrix f g ^ 2 = 1`, `≠ 1`, `≠ -1`). -/
theorem exists_prime_factorization_of_twistingMatrix_sq_eq_one {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    ∃ (n : ℕ) (δ : K) (m : ℤ) (p : Fin n → K[T;T⁻¹]) (I : Finset (Fin n))
      (γ : K) (l : ℤ) (ε : K) (θ : ℤ),
      δ ≠ 0 ∧ γ ≠ 0 ∧ (∀ i, Prime (p i)) ∧
      1 + f = C δ * T m * (∏ i, p i) ∧
      1 - f = C δ * T (-m) * (∏ i, invert (p i)) ∧
      1 + f * invert f = C (δ ^ 2) * (∏ i, (p i * invert (p i))) ∧
      g = C γ * T l * (∏ i ∈ I, p i) * (∏ i ∈ Iᶜ, invert (p i)) ∧
      invert g = C γ * T (-l) * (∏ i ∈ I, invert (p i)) * (∏ i ∈ Iᶜ, p i) ∧
      γ ^ 2 = δ ^ 2 ∧ (ε = 1 ∨ ε = -1) ∧ γ = ε * δ ∧ δ = ε * γ ∧
      (θ = 0 ∨ θ = 1) ∧
      ∃ k₁ k₂ : ℤ, 2 * k₁ = l + m + θ ∧ 2 * k₂ = l - m - θ :=
  exists_prime_factorization_of_invert_eq_neg
    (one_add_ne_zero_of_twistingMatrix_sq_eq_one hu hu1 hun1)
    (invert_eq_neg_of_twistingMatrix_sq_eq_one hu hu1 hun1)
    (mul_invert_sub_mul_invert_of_twistingMatrix_sq_eq_one hu hu1 hun1).2
    (twistingMatrix_g_ne_zero_of_sq_eq_one hu hu1 hun1)

/-! ### Explicit conjugator in `FractionRing K[T;T⁻¹]` and preimage in `K[T;T⁻¹]` -/

/-- The rational parameter `a = (ε t^θ g₂ + g₁) / (2 g)` in `FractionRing K[T;T⁻¹]`. -/
noncomputable def conjParamA (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    FractionRing K[T;T⁻¹] :=
  algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε * T θ * g₂ + g₁) /
    algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (2 * g)

theorem conjParamA_def (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjParamA ε θ g g₁ g₂ =
      algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε * T θ * g₂ + g₁) /
        algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (2 * g) :=
  rfl

/-- The rational parameter `b = (ε t^θ g₂ - g₁) / (2 g)` in `FractionRing K[T;T⁻¹]`. -/
noncomputable def conjParamB (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    FractionRing K[T;T⁻¹] :=
  algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε * T θ * g₂ - g₁) /
    algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (2 * g)

theorem conjParamB_def (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjParamB ε θ g g₁ g₂ =
      algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε * T θ * g₂ - g₁) /
        algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (2 * g) :=
  rfl

/-- The `2 × 2` conjugator matrix `ν` over `FractionRing K[T;T⁻¹]` built from `a` and `b`. -/
noncomputable def conjMatrixFrac (f : K[T;T⁻¹]) (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    Matrix (Fin 2) (Fin 2) (FractionRing K[T;T⁻¹]) :=
  let φ := algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])
  let a := conjParamA ε θ g g₁ g₂
  let b := conjParamB ε θ g g₁ g₂
  Matrix.of ![![φ (C ε) * (a + b * φ f), b * φ (T (-θ)) + a * φ (T (-θ)) * φ f],
    ![φ (C ε) * b * φ g, a * φ (T (-θ)) * φ g]]

theorem conjMatrixFrac_def (f : K[T;T⁻¹]) (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixFrac f ε θ g g₁ g₂ =
      Matrix.of
        ![![algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε) *
              (conjParamA ε θ g g₁ g₂ +
                conjParamB ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) f),
            conjParamB ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (T (-θ)) +
              conjParamA ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (T (-θ)) *
                algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) f],
          ![algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε) *
              conjParamB ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) g,
            conjParamA ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (T (-θ)) *
              algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) g]] :=
  rfl

@[simp, grind =]
theorem conjMatrixFrac_apply_zero_zero (f : K[T;T⁻¹]) (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixFrac f ε θ g g₁ g₂ 0 0 =
      algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε) *
        (conjParamA ε θ g g₁ g₂ +
          conjParamB ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) f) :=
  rfl

@[simp, grind =]
theorem conjMatrixFrac_apply_zero_one (f : K[T;T⁻¹]) (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixFrac f ε θ g g₁ g₂ 0 1 =
      conjParamB ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (T (-θ)) +
        conjParamA ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (T (-θ)) *
          algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) f :=
  rfl

@[simp, grind =]
theorem conjMatrixFrac_apply_one_zero (f : K[T;T⁻¹]) (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixFrac f ε θ g g₁ g₂ 1 0 =
      algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C ε) *
        conjParamB ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) g :=
  rfl

@[simp, grind =]
theorem conjMatrixFrac_apply_one_one (f : K[T;T⁻¹]) (ε : K) (θ : ℤ) (g g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixFrac f ε θ g g₁ g₂ 1 1 =
      conjParamA ε θ g g₁ g₂ * algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (T (-θ)) *
        algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) g :=
  rfl

/-- Explicit Laurent-polynomial preimage `ν₀` of `conjMatrixFrac` in
`Matrix (Fin 2) (Fin 2) K[T;T⁻¹]`, with `(1, 1)` entry `C 2⁻¹ * (C ε * g₂ + T (-θ) * g₁)` and
`(1, 0)` entry `C 2⁻¹ * (T θ * g₂ - C ε * g₁)`. -/
noncomputable def conjMatrixLaurent (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    Matrix (Fin 2) (Fin 2) K[T;T⁻¹] :=
  Matrix.of
    ![![invert (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)),
        invert (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁))],
      ![C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁),
        C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)]]

theorem conjMatrixLaurent_def (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurent ε θ g₁ g₂ =
      Matrix.of
        ![![invert (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)),
            invert (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁))],
          ![C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁),
            C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)]] :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurent_apply_zero_zero (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurent ε θ g₁ g₂ 0 0 = invert (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)) :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurent_apply_zero_one (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurent ε θ g₁ g₂ 0 1 = invert (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁)) :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurent_apply_one_zero (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurent ε θ g₁ g₂ 1 0 = C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁) :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurent_apply_one_one (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurent ε θ g₁ g₂ 1 1 = C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁) :=
  rfl

/-- `conjMatrixLaurent` lies in the twisted-block subring (`IsTwistedBlock`). -/
theorem isTwistedBlock_conjMatrixLaurent (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    IsTwistedBlock (conjMatrixLaurent ε θ g₁ g₂) := by
  simp [involutive_invert _]

/-- Explicit adjugate/inverse matrix `ν₀_inv` of `conjMatrixLaurent` over `K[T;T⁻¹]`. -/
noncomputable def conjMatrixLaurentInv (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    Matrix (Fin 2) (Fin 2) K[T;T⁻¹] :=
  let ν₀ := conjMatrixLaurent ε θ g₁ g₂
  Matrix.of ![![ν₀ 1 1, -ν₀ 0 1], ![-ν₀ 1 0, ν₀ 0 0]]

theorem conjMatrixLaurentInv_def (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurentInv ε θ g₁ g₂ =
      Matrix.of ![![conjMatrixLaurent ε θ g₁ g₂ 1 1, -conjMatrixLaurent ε θ g₁ g₂ 0 1],
        ![-conjMatrixLaurent ε θ g₁ g₂ 1 0, conjMatrixLaurent ε θ g₁ g₂ 0 0]] :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurentInv_apply_zero_zero (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurentInv ε θ g₁ g₂ 0 0 = C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁) :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurentInv_apply_zero_one (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurentInv ε θ g₁ g₂ 0 1 = -invert (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁)) :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurentInv_apply_one_zero (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurentInv ε θ g₁ g₂ 1 0 = -(C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁)) :=
  rfl

@[simp, grind =]
theorem conjMatrixLaurentInv_apply_one_one (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    conjMatrixLaurentInv ε θ g₁ g₂ 1 1 = invert (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)) :=
  rfl

/-- `conjMatrixLaurentInv` also satisfies `IsTwistedBlock`. -/
theorem isTwistedBlock_conjMatrixLaurentInv (ε : K) (θ : ℤ) (g₁ g₂ : K[T;T⁻¹]) :
    IsTwistedBlock (conjMatrixLaurentInv ε θ g₁ g₂) := by
  simp [conjMatrixLaurentInv_def]

/-- Intertwining identity `twistingMatrix f g * conjMatrixLaurent = conjMatrixLaurent *
stdInvolutionMatrix K ε θ` directly in `Matrix (Fin 2) (Fin 2) K[T;T⁻¹]`. -/
theorem twistingMatrix_mul_conjMatrixLaurent
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hinv : invert f = -f) (hε : ε = 1 ∨ ε = -1) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂ =
      conjMatrixLaurent ε θ g₁ g₂ * stdInvolutionMatrix K ε θ := by
  have hε2 : C ε * C ε = (1 : K[T;T⁻¹]) := by
    rcases hε with rfl | rfl <;> simp
  have hT1 : (T θ : K[T;T⁻¹]) * T (-θ) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have hT2 : (T (-θ) : K[T;T⁻¹]) * T θ = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hL : IsTwistedBlock (twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂) :=
    isTwistedBlock_mul (isTwistedBlock_twistingMatrix f g)
      (isTwistedBlock_conjMatrixLaurent ε θ g₁ g₂)
  have hR : IsTwistedBlock (conjMatrixLaurent ε θ g₁ g₂ * stdInvolutionMatrix K ε θ) :=
    isTwistedBlock_mul (isTwistedBlock_conjMatrixLaurent ε θ g₁ g₂)
      (isTwistedBlock_stdInvolutionMatrix K ε θ)
  have h10 : (twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂) 1 0 =
      (conjMatrixLaurent ε θ g₁ g₂ * stdInvolutionMatrix K ε θ) 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, twistingMatrix_apply_one_zero,
      twistingMatrix_apply_one_one, hinv, conjMatrixLaurent_apply_zero_zero,
      conjMatrixLaurent_apply_one_zero, conjMatrixLaurent_apply_one_one,
      stdInvolutionMatrix_apply_zero_zero, stdInvolutionMatrix_apply_one_zero,
      mul_zero, zero_add, map_mul, map_add, invert_C, invert_T, neg_neg]
    calc
      g * (C (2 : K)⁻¹ * (C ε * invert g₂ + T θ * invert g₁)) +
          -f * (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁))
        = C (2 : K)⁻¹ * (C ε * (T θ * T (-θ)) * invert g₂ * (g₁ * g₂) +
            (C ε * C ε) * T θ * invert g₁ * (g₁ * g₂) -
            f * (T θ * g₂ - C ε * g₁)) := by
          rw [hT1, hε2, hg_eq]
          ring
      _ = C (2 : K)⁻¹ * (T θ * g₂ * (g₁ * (C ε * T (-θ) * invert g₂)) +
            C ε * g₁ * (g₂ * (C ε * T θ * invert g₁)) -
            f * (T θ * g₂ - C ε * g₁)) := by ring
      _ = C (2 : K)⁻¹ * ((C ε * C ε) * T θ * g₂ + C ε * (T θ * T (-θ)) * g₁) := by
          rw [← hq1, ← hq2, hε2, hT1]
          ring
      _ = C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁) * (C ε * T θ) := by ring
  have h11 : (twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂) 1 1 =
      (conjMatrixLaurent ε θ g₁ g₂ * stdInvolutionMatrix K ε θ) 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, twistingMatrix_apply_one_zero,
      twistingMatrix_apply_one_one, hinv, conjMatrixLaurent_apply_zero_one,
      conjMatrixLaurent_apply_one_zero, conjMatrixLaurent_apply_one_one,
      stdInvolutionMatrix_apply_zero_one, stdInvolutionMatrix_apply_one_one,
      mul_zero, add_zero, map_mul, map_sub, invert_C, invert_T]
    calc
      g * (C (2 : K)⁻¹ * (T (-θ) * invert g₂ - C ε * invert g₁)) +
          -f * (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁))
        = C (2 : K)⁻¹ * ((C ε * C ε) * T (-θ) * invert g₂ * (g₁ * g₂) -
            C ε * (T (-θ) * T θ) * invert g₁ * (g₁ * g₂) -
            f * (C ε * g₂ + T (-θ) * g₁)) := by
          rw [hε2, hT2, hg_eq]
          ring
      _ = C (2 : K)⁻¹ * (C ε * g₂ * (g₁ * (C ε * T (-θ) * invert g₂)) -
            T (-θ) * g₁ * (g₂ * (C ε * T θ * invert g₁)) -
            f * (C ε * g₂ + T (-θ) * g₁)) := by ring
      _ = C (2 : K)⁻¹ * (C ε * (T θ * T (-θ)) * g₂ - (C ε * C ε) * T (-θ) * g₁) := by
          rw [← hq1, ← hq2, hT1, hε2]
          ring
      _ = C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁) * (C ε * T (-θ)) := by ring
  have h00 : (twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂) 0 0 =
      (conjMatrixLaurent ε θ g₁ g₂ * stdInvolutionMatrix K ε θ) 0 0 := by
    rw [← involutive_invert ((twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂) 0 0),
      ← involutive_invert ((conjMatrixLaurent ε θ g₁ g₂ * stdInvolutionMatrix K ε θ) 0 0),
      ← hL.1, ← hR.1, h11]
  rw [eq_twistingMatrix_of_isTwistedBlock hL, eq_twistingMatrix_of_isTwistedBlock hR, h00, h10]

/-- Non-degenerate benchmark witness: `twistingMatrix (T 1 - T (-1)) (1 + T 1 - T (-1))` is a
twisted-block involution (`u ^ 2 = 1`) that is neither `±1` nor off-diagonal (`u 0 0 ≠ 0`),
confirming joint non-vacuity of `exists_isTwistedBlock_conj_stdInvolutionMatrix`. -/
theorem twistingMatrix_T_sub_inv_sq_eq_one :
    let u : Matrix (Fin 2) (Fin 2) K[T;T⁻¹] :=
      twistingMatrix (T 1 - T (-1)) (1 + T 1 - T (-1))
    u ^ 2 = 1 ∧ u ≠ 1 ∧ u ≠ -1 ∧ u 0 0 ≠ 0 := by
  dsimp only
  have h00_ne : (T 1 - T (-1) : K[T;T⁻¹]) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : K[T;T⁻¹] ↦ q.coeff 1) h0
    simp at hc
  refine ⟨?_, ?_, ?_, h00_ne⟩
  · rw [sq_twistingMatrix_iff]
    simp only [map_add, map_sub, map_one, invert_T, neg_neg]
    exact ⟨by ring, by ring⟩
  · intro h1
    have hc := congr_arg (fun M ↦ (M 0 0).coeff 1) h1
    simp [← T_zero] at hc
  · intro hn1
    have hc := congr_arg (fun M ↦ (M 0 0).coeff 1) hn1
    simp [← T_zero] at hc

private lemma eval₂_id_invert (u : Kˣ) (hu : u⁻¹ = u) (h : K[T;T⁻¹]) :
    eval₂ (RingHom.id K) u (invert h) = eval₂ (RingHom.id K) u h := by
  induction h using _root_.LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, invert_C, invert_T, eval₂_C, RingHom.id_apply, eval₂_T]
    congr 1
    congr 1
    rw [zpow_neg, ← inv_zpow, hu]

private lemma eval₂_id_p_or_q_ne_zero (u : Kˣ) (hu_inv : u⁻¹ = u) {p q : K[T;T⁻¹]}
    (hdet : IsUnit (p * invert p - q * invert q)) :
    eval₂ (RingHom.id K) u p ≠ 0 ∨ eval₂ (RingHom.id K) u q ≠ 0 := by
  have hu : IsUnit (eval₂ (RingHom.id K) u (p * invert p - q * invert q)) := hdet.map _
  simp only [map_sub, map_mul, eval₂_id_invert u hu_inv] at hu
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, sub_zero] at hu
  exact not_isUnit_zero hu

end Field

section CharNeTwo

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma two_mul_C_inv_two : (2 : K[T;T⁻¹]) * C (2 : K)⁻¹ = 1 := by
  rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]

private lemma two_mul_ne_zero_frac {g : K[T;T⁻¹]} (hg : g ≠ 0) :
    algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (2 * g) ≠ 0 := by
  have h2_ne : (2 : K[T;T⁻¹]) ≠ 0 := by
    rw [← map_ofNat C 2]
    intro h0
    have hc := congr_arg (fun q : K[T;T⁻¹] ↦ q.coeff 0) h0
    exact (two_ne_zero : (2 : K) ≠ 0) (by simpa [C_apply] using hc)
  exact (map_ne_zero_iff _ (IsFractionRing.injective K[T;T⁻¹] (FractionRing K[T;T⁻¹]))).mpr
    (mul_ne_zero h2_ne hg)

/-- First part of the conjugator proposition: `conjMatrixFrac` is the `algebraMap`-image of the
twisted-block Laurent matrix `conjMatrixLaurent` (meaning `ν ∈ ι(R)`). -/
theorem conjMatrixFrac_eq_map_conjMatrixLaurent
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1) (hg : g ≠ 0) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    conjMatrixFrac f ε θ g g₁ g₂ =
      (conjMatrixLaurent ε θ g₁ g₂).map (algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])) := by
  let φ := algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])
  have hden : φ (2 * g) ≠ 0 := two_mul_ne_zero_frac hg
  have h2 : (2 : K[T;T⁻¹]) * C (2 : K)⁻¹ = 1 := two_mul_C_inv_two
  have hε2 : C ε * C ε = (1 : K[T;T⁻¹]) := by
    rcases hε with rfl | rfl <;> simp
  have hT1 : (T θ : K[T;T⁻¹]) * T (-θ) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have hT2 : (T (-θ) : K[T;T⁻¹]) * T θ = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp only [conjMatrixFrac_def, conjParamA_def, conjParamB_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.map_apply, conjMatrixLaurent_apply_zero_zero]
    rw [div_mul_eq_mul_div, ← add_div, mul_div_assoc', div_eq_iff hden]
    change φ (C ε) * (φ (C ε * T θ * g₂ + g₁) + φ (C ε * T θ * g₂ - g₁) * φ f) =
      φ (invert (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁))) * φ (2 * g)
    rw [← map_mul, ← map_add, ← map_mul, ← map_mul]
    congr 1
    simp only [map_mul, map_add, invert_C, invert_T, neg_neg]
    calc
      C ε * (C ε * T θ * g₂ + g₁ + (C ε * T θ * g₂ - g₁) * f)
        = (C ε * C ε) * T θ * g₂ * (1 + f) + C ε * g₁ * (1 - f) := by ring
      _ = T θ * g₂ * (g₁ * (C ε * T (-θ) * invert g₂)) +
            C ε * g₁ * (g₂ * (C ε * T θ * invert g₁)) := by
          rw [hε2, one_mul, hq1, hq2]
      _ = C ε * (T θ * T (-θ)) * invert g₂ * (g₁ * g₂) +
            (C ε * C ε) * T θ * invert g₁ * (g₁ * g₂) := by ring
      _ = (2 * C (2 : K)⁻¹) * (C ε * invert g₂ + T θ * invert g₁) * g := by
          rw [hT1, hε2, h2, hg_eq]
          ring
      _ = C (2 : K)⁻¹ * (C ε * invert g₂ + T θ * invert g₁) * (2 * g) := by ring
  · simp only [conjMatrixFrac_def, conjParamA_def, conjParamB_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply,
      conjMatrixLaurent_apply_zero_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]
    change φ (C ε * T θ * g₂ - g₁) * φ (T (-θ)) +
        φ (C ε * T θ * g₂ + g₁) * φ (T (-θ)) * φ f =
      φ (invert (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁))) * φ (2 * g)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul]
    congr 1
    simp only [map_mul, map_sub, invert_C, invert_T]
    calc
      (C ε * T θ * g₂ - g₁) * T (-θ) + (C ε * T θ * g₂ + g₁) * T (-θ) * f
        = C ε * (T θ * T (-θ)) * g₂ * (1 + f) - T (-θ) * g₁ * (1 - f) := by ring
      _ = C ε * g₂ * (g₁ * (C ε * T (-θ) * invert g₂)) -
            T (-θ) * g₁ * (g₂ * (C ε * T θ * invert g₁)) := by
          rw [hT1, mul_one, hq1, hq2]
      _ = (C ε * C ε) * T (-θ) * invert g₂ * (g₁ * g₂) -
            C ε * (T (-θ) * T θ) * invert g₁ * (g₁ * g₂) := by ring
      _ = (2 * C (2 : K)⁻¹) * (T (-θ) * invert g₂ - C ε * invert g₁) * g := by
          rw [hε2, hT2, h2, hg_eq]
          ring
      _ = C (2 : K)⁻¹ * (T (-θ) * invert g₂ - C ε * invert g₁) * (2 * g) := by ring
  · simp only [conjMatrixFrac_def, conjParamB_def, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.map_apply, conjMatrixLaurent_apply_one_zero]
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hden]
    change φ (C ε) * φ (C ε * T θ * g₂ - g₁) * φ g =
      φ (C (2 : K)⁻¹ * (T θ * g₂ - C ε * g₁)) * φ (2 * g)
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    linear_combination
      -(T θ * g₂ - C ε * g₁) * g * h2 + T θ * g₂ * g * hε2
  · simp only [conjMatrixFrac_def, conjParamA_def, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.map_apply, conjMatrixLaurent_apply_one_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hden]
    change φ (C ε * T θ * g₂ + g₁) * φ (T (-θ)) * φ g =
      φ (C (2 : K)⁻¹ * (C ε * g₂ + T (-θ) * g₁)) * φ (2 * g)
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    linear_combination
      -(C ε * g₂ + T (-θ) * g₁) * g * h2 + C ε * g₂ * g * hT1

/-- The Laurent conjugator `conjMatrixLaurent` has determinant `1` in `K[T;T⁻¹]`. -/
theorem det_conjMatrixLaurent_eq_one
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    (conjMatrixLaurent ε θ g₁ g₂).det = 1 := by
  have h2 : (2 : K[T;T⁻¹]) * C (2 : K)⁻¹ = 1 := two_mul_C_inv_two
  have hε2 : C ε * C ε = (1 : K[T;T⁻¹]) := by
    rcases hε with rfl | rfl <;> simp
  have hT1 : (T θ : K[T;T⁻¹]) * T (-θ) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have hT2 : (T (-θ) : K[T;T⁻¹]) * T θ = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  rw [Matrix.det_fin_two]
  simp only [conjMatrixLaurent_apply_zero_zero, conjMatrixLaurent_apply_one_one,
    conjMatrixLaurent_apply_zero_one, conjMatrixLaurent_apply_one_zero,
    map_mul, map_add, map_sub, invert_C, invert_T, neg_neg]
  linear_combination
    (2 * C (2 : K)⁻¹ + 1) * h2 +
      (C (2 : K)⁻¹) ^ 2 * (g₂ * invert g₂ - g₁ * invert g₁) * hε2 +
      (C (2 : K)⁻¹) ^ 2 * g₁ * invert g₁ * hT1 -
      (C (2 : K)⁻¹) ^ 2 * g₂ * invert g₂ * hT2 -
      2 * (C (2 : K)⁻¹) ^ 2 * hq1 -
      2 * (C (2 : K)⁻¹) ^ 2 * hq2

/-- Right-inverse identity `conjMatrixLaurent * conjMatrixLaurentInv = 1` over `K[T;T⁻¹]`. -/
theorem conjMatrixLaurent_mul_conjMatrixLaurentInv
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    conjMatrixLaurent ε θ g₁ g₂ * conjMatrixLaurentInv ε θ g₁ g₂ = 1 := by
  have hdet := det_conjMatrixLaurent_eq_one hε hq1 hq2
  rw [Matrix.det_fin_two] at hdet
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    linear_combination hdet
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne zero_ne_one]
    ring
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne one_ne_zero]
    ring
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    linear_combination hdet

/-- Left-inverse identity `conjMatrixLaurentInv * conjMatrixLaurent = 1` over `K[T;T⁻¹]`. -/
theorem conjMatrixLaurentInv_mul_conjMatrixLaurent
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    conjMatrixLaurentInv ε θ g₁ g₂ * conjMatrixLaurent ε θ g₁ g₂ = 1 := by
  have hdet := det_conjMatrixLaurent_eq_one hε hq1 hq2
  rw [Matrix.det_fin_two] at hdet
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    linear_combination hdet
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne zero_ne_one]
    ring
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne one_ne_zero]
    ring
  · simp only [conjMatrixLaurentInv_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    linear_combination hdet

/-- `conjMatrixLaurent` is a unit in `Matrix (Fin 2) (Fin 2) K[T;T⁻¹]`. -/
theorem isUnit_conjMatrixLaurent
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    IsUnit (conjMatrixLaurent ε θ g₁ g₂) :=
  ⟨⟨conjMatrixLaurent ε θ g₁ g₂, conjMatrixLaurentInv ε θ g₁ g₂,
    conjMatrixLaurent_mul_conjMatrixLaurentInv hε hq1 hq2,
    conjMatrixLaurentInv_mul_conjMatrixLaurent hε hq1 hq2⟩, rfl⟩

/-- `conjMatrixFrac` has determinant `1` in `FractionRing K[T;T⁻¹]`. -/
theorem det_conjMatrixFrac_eq_one
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1) (hg : g ≠ 0) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    (conjMatrixFrac f ε θ g g₁ g₂).det = 1 := by
  rw [conjMatrixFrac_eq_map_conjMatrixLaurent hε hg hg_eq hq1 hq2, Matrix.det_fin_two]
  simp only [Matrix.map_apply, ← map_mul, ← map_sub, ← Matrix.det_fin_two,
    det_conjMatrixLaurent_eq_one hε hq1 hq2, map_one]

/-- Second part of the conjugator proposition (invertibility): `conjMatrixFrac` is invertible in
`Matrix (Fin 2) (Fin 2) (FractionRing K[T;T⁻¹])`. -/
theorem isUnit_conjMatrixFrac
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1) (hg : g ≠ 0) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    IsUnit (conjMatrixFrac f ε θ g g₁ g₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_conjMatrixFrac_eq_one hε hg hg_eq hq1 hq2]
  exact isUnit_one

/-- Second part of the conjugator proposition (integrality of `ν⁻¹`): the inverse of
`conjMatrixFrac` in `Matrix (Fin 2) (Fin 2) (FractionRing K[T;T⁻¹])` is the `algebraMap`-image of
the twisted-block matrix `conjMatrixLaurentInv` (meaning `ν⁻¹ ∈ ι(R)`). -/
theorem inv_conjMatrixFrac_eq_map_conjMatrixLaurentInv
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hε : ε = 1 ∨ ε = -1) (hg : g ≠ 0) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    (conjMatrixFrac f ε θ g g₁ g₂)⁻¹ =
      (conjMatrixLaurentInv ε θ g₁ g₂).map (algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])) := by
  apply Matrix.inv_eq_left_inv
  rw [conjMatrixFrac_eq_map_conjMatrixLaurent hε hg hg_eq hq1 hq2,
    ← Matrix.map_mul, conjMatrixLaurentInv_mul_conjMatrixLaurent hε hq1 hq2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Third part of the conjugator proposition over `K[T;T⁻¹]`:
`conjMatrixLaurentInv * twistingMatrix f g * conjMatrixLaurent = stdInvolutionMatrix K ε θ`. -/
theorem conjMatrixLaurentInv_mul_twistingMatrix_mul_conjMatrixLaurent
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hinv : invert f = -f) (hε : ε = 1 ∨ ε = -1) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    conjMatrixLaurentInv ε θ g₁ g₂ * twistingMatrix f g * conjMatrixLaurent ε θ g₁ g₂ =
      stdInvolutionMatrix K ε θ := by
  rw [Matrix.mul_assoc, twistingMatrix_mul_conjMatrixLaurent hinv hε hg_eq hq1 hq2,
    ← Matrix.mul_assoc, conjMatrixLaurentInv_mul_conjMatrixLaurent hε hq1 hq2, Matrix.one_mul]

/-- Third part of the conjugator proposition over `FractionRing K[T;T⁻¹]`:
`ν⁻¹ * u * ν = u_{ε, θ}` in `Matrix (Fin 2) (Fin 2) (FractionRing K[T;T⁻¹])`. -/
theorem inv_conjMatrixFrac_mul_map_twistingMatrix_mul_conjMatrixFrac
    {f : K[T;T⁻¹]} {ε : K} {θ : ℤ} {g g₁ g₂ : K[T;T⁻¹]}
    (hinv : invert f = -f) (hε : ε = 1 ∨ ε = -1) (hg : g ≠ 0) (hg_eq : g₁ * g₂ = g)
    (hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂))
    (hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁)) :
    (conjMatrixFrac f ε θ g g₁ g₂)⁻¹ *
        (twistingMatrix f g).map (algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])) *
        conjMatrixFrac f ε θ g g₁ g₂ =
      (stdInvolutionMatrix K ε θ).map (algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])) := by
  rw [inv_conjMatrixFrac_eq_map_conjMatrixLaurentInv hε hg hg_eq hq1 hq2,
    conjMatrixFrac_eq_map_conjMatrixLaurent hε hg hg_eq hq1 hq2,
    ← Matrix.map_mul, ← Matrix.map_mul,
    conjMatrixLaurentInv_mul_twistingMatrix_mul_conjMatrixLaurent hinv hε hg_eq hq1 hq2]

/-- Every non-scalar involution `u = twistingMatrix f g` (`u ^ 2 = 1`, `u ≠ 1`, `u ≠ -1`) over a
field `K` of characteristic not `2` is conjugate via mutually inverse twisted-block matrices
`v, v_inv` over `K[T;T⁻¹]` to `stdInvolutionMatrix K ε θ` for some `ε ∈ {1, -1}` and
`θ ∈ {0, 1}`. -/
theorem exists_isTwistedBlock_conj_stdInvolutionMatrix {f g : K[T;T⁻¹]}
    (hu : twistingMatrix f g ^ 2 = 1)
    (hu1 : twistingMatrix f g ≠ 1)
    (hun1 : twistingMatrix f g ≠ -1) :
    ∃ (ε : K) (θ : ℤ) (v v_inv : Matrix (Fin 2) (Fin 2) K[T;T⁻¹]),
      (ε = 1 ∨ ε = -1) ∧ (θ = 0 ∨ θ = 1) ∧
      IsTwistedBlock v ∧ IsTwistedBlock v_inv ∧
      v * v_inv = 1 ∧ v_inv * v = 1 ∧
      v_inv * twistingMatrix f g * v = stdInvolutionMatrix K ε θ := by
  have hinv : invert f = -f := invert_eq_neg_of_twistingMatrix_sq_eq_one hu hu1 hun1
  obtain ⟨n, δ, m, p, I, γ, l, ε, θ, -, -, -, eq_1plusf, eq_1minusf, -, eq_g, -, -,
    hε, hγ_eq, -, hθ, ⟨k₁, k₂, hk₁, hk₂⟩⟩ :=
    exists_prime_factorization_of_twistingMatrix_sq_eq_one hu hu1 hun1
  let g₁ := leftSplitFactor ε k₁ p I
  let g₂ := rightSplitFactor δ k₂ p I
  have hk_sum : k₁ + k₂ = l := by omega
  have hg_eq : g₁ * g₂ = g := leftSplitFactor_mul_rightSplitFactor hγ_eq hk_sum eq_g
  have hq1 : 1 + f = g₁ * (C ε * T (-θ) * invert g₂) :=
    one_add_eq_leftSplitFactor_mul hε hk₁ hk₂ eq_1plusf
  have hq2 : 1 - f = g₂ * (C ε * T θ * invert g₁) :=
    one_sub_eq_rightSplitFactor_mul hε hk₁ hk₂ eq_1minusf
  refine ⟨ε, θ, conjMatrixLaurent ε θ g₁ g₂, conjMatrixLaurentInv ε θ g₁ g₂,
    hε, hθ, isTwistedBlock_conjMatrixLaurent ε θ g₁ g₂,
    isTwistedBlock_conjMatrixLaurentInv ε θ g₁ g₂,
    conjMatrixLaurent_mul_conjMatrixLaurentInv hε hq1 hq2,
    conjMatrixLaurentInv_mul_conjMatrixLaurent hε hq1 hq2,
    conjMatrixLaurentInv_mul_twistingMatrix_mul_conjMatrixLaurent hinv hε hg_eq hq1 hq2⟩

/-! ### Uniqueness of the standard involution representative -/

/-- Over a field `K` of characteristic not `2`, the four matrices `stdInvolutionMatrix K ε θ`
with `ε ∈ {1, -1}` and `θ ∈ {0, 1}` are pairwise non-conjugate under invertible twisted-block
matrices over `K[T;T⁻¹]`. -/
theorem eq_and_eq_of_stdInvolutionMatrix_conj
    {ε₁ ε₂ : K} {θ₁ θ₂ : ℤ} {v : Matrix (Fin 2) (Fin 2) K[T;T⁻¹]}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hθ₁ : θ₁ = 0 ∨ θ₁ = 1) (hθ₂ : θ₂ = 0 ∨ θ₂ = 1)
    (hv : IsTwistedBlock v) (hv_unit : IsUnit v)
    (hconj : stdInvolutionMatrix K ε₁ θ₁ * v = v * stdInvolutionMatrix K ε₂ θ₂) :
    ε₁ = ε₂ ∧ θ₁ = θ₂ := by
  obtain ⟨p, q, rfl⟩ := isTwistedBlock_iff_exists_twistingMatrix.mp hv
  have hdet_unit : IsUnit (p * invert p - q * invert q) := by
    rw [← det_twistingMatrix]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hv_unit
  have h10 : C ε₁ * T θ₁ * p = invert p * (C ε₂ * T θ₂) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_arg (fun M ↦ M 1 0) hconj
  have h11 : C ε₁ * T θ₁ * invert q = q * (C ε₂ * T (-θ₂)) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_arg (fun M ↦ M 1 1) hconj
  have hε_eq : ε₁ = ε₂ := by
    have hp₁ := congr_arg (eval₂ (RingHom.id K) (1 : Kˣ)) h10
    have hq₁ := congr_arg (eval₂ (RingHom.id K) (1 : Kˣ)) h11
    simp only [map_mul, eval₂_C, RingHom.id_apply, eval₂_T, one_zpow, Units.val_one, mul_one,
      eval₂_id_invert (1 : Kˣ) inv_one] at hp₁ hq₁
    rcases eval₂_id_p_or_q_ne_zero (1 : Kˣ) inv_one hdet_unit with hp0 | hq0
    · exact mul_right_cancel₀ hp0 (by linear_combination hp₁)
    · exact mul_right_cancel₀ hq0 (by linear_combination hq₁)
  subst hε_eq
  have hε_ne : ε₁ ≠ 0 := by
    rcases hε₁ with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  let u_neg : Kˣ := ⟨-1, -1, by ring, by ring⟩
  have hu_neg : u_neg⁻¹ = u_neg := Units.ext rfl
  have hθ_sign : (u_neg ^ θ₁).val = (u_neg ^ θ₂).val := by
    have hp₂ := congr_arg (eval₂ (RingHom.id K) u_neg) h10
    have hq₂ := congr_arg (eval₂ (RingHom.id K) u_neg) h11
    simp only [map_mul, eval₂_C, RingHom.id_apply, eval₂_T,
      eval₂_id_invert u_neg hu_neg] at hp₂ hq₂
    have hzpow_neg : (u_neg ^ (-θ₂)).val = (u_neg ^ θ₂).val := by
      congr 1
      rw [zpow_neg, ← inv_zpow, hu_neg]
    rw [hzpow_neg] at hq₂
    rcases eval₂_id_p_or_q_ne_zero u_neg hu_neg hdet_unit with hp0 | hq0
    · exact mul_left_cancel₀ hε_ne (mul_right_cancel₀ hp0 (by linear_combination hp₂))
    · exact mul_left_cancel₀ hε_ne (mul_right_cancel₀ hq0 (by linear_combination hq₂))
  refine ⟨rfl, ?_⟩
  rcases hθ₁ with rfl | rfl <;> rcases hθ₂ with rfl | rfl
  · rfl
  · exfalso
    have h1 : (1 : K) = -1 := by simpa [u_neg] using hθ_sign
    exact (two_ne_zero : (2 : K) ≠ 0) (by linear_combination h1)
  · exfalso
    have h1 : (-1 : K) = 1 := by simpa [u_neg] using hθ_sign
    exact (two_ne_zero : (2 : K) ≠ 0) (by linear_combination -h1)
  · rfl

end CharNeTwo

end LaurentPolynomial

end Papers.arxiv_2310_09591

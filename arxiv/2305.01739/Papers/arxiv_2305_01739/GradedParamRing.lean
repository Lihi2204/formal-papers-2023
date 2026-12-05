module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Graded Parameter Polynomial Ring

This module formalizes the graded parameter polynomial ring associated with a parametric
differential system over a commutative semiring `F`, with parameter exponent matrix
`Ltilde : Matrix (Fin ℓ) (Fin n) ℤ`.

## Main declarations

- `Papers.arxiv_2305_01739.paramExpMap`, `Papers.arxiv_2305_01739.paramExpAddMonoidHom`:
  the additive exponent map `ν ↦ ν * Ltilde` from `Fin ℓ →₀ ℕ` to `Fin n → ℤ`, together with
  additivity, basis evaluation, degree-lower-bound, kernel-triviality
  (`eq_zero_of_paramExpMap_eq_zero`), and fiber-finiteness (`paramExpMap_fiber_finite`) results
  when every row sum of `Ltilde` is at least `1`.
- `Papers.arxiv_2305_01739.IsMPoly`: predicate expressing that a polynomial `p` in the
  parameters is `m`-homogeneous with respect to `paramExpMap Ltilde`, together with closure under
  ring and scalar operations.
- `Papers.arxiv_2305_01739.gradedPiece`, `Papers.arxiv_2305_01739.gradedPieceComp`,
  `Papers.arxiv_2305_01739.instGradedAlgebraGradedPiece`,
  `Papers.arxiv_2305_01739.gradedPiece_zero_eq_range_C`: the `F`-submodules `R_m` of
  `m`-polynomials, their internal `ℤ^n`-graded `F`-algebra decomposition, and the identification
  of `R_0` with the constant scalars when all row sums of `Ltilde` are at least `1`.
- `Papers.arxiv_2305_01739.IsParamExponents`, `Papers.arxiv_2305_01739.admissibleTargetSet`,
  `Papers.arxiv_2305_01739.paramExpMap_single_mem_admissibleTargetSet`,
  `Papers.arxiv_2305_01739.isParamExponents_two_negOne_col`: structural conditions on the
  parameter exponent rows, the admissible target exponent set `ℳ`, membership of standard basis
  images, and a sharpness witness showing that `IsParamExponents` allows multiple `-1` entries
  in a single column of `Ltilde`.

## Source correspondence

- `main.tex`, Section 3.1:
  - Equation `\eqref{Lnu}`: `paramExpMap`, `paramExpMap_eq_vecMul`.
  - Row-sum positivity, zero-fiber triviality, and fiber finiteness:
    `degree_le_sum_paramExpMap`, `one_le_sum_paramExpMap_of_ne_zero`,
    `eq_zero_of_paramExpMap_eq_zero`, `paramExpMap_fiber_finite`.
  - Definition `\ref{mpoly}`: `IsMPoly` and algebraic closure lemmas.
  - Graded decomposition `R = \oplus_{m \in \mathbb{Z}^n} R_m` and `R_0 = \mathbb{F}`:
    `gradedPiece`, `gradedPiece_mul_le`, `instGradedAlgebraGradedPiece`,
    `gradedPiece_zero_eq_range_C`.
  - Admissible multi-index set `\mathcal{M}`: `IsParamExponents`, `admissibleTargetSet`,
    `paramExpMap_single_mem_admissibleTargetSet`.

## Formalization Notes

None. Note factually that `eq_zero_of_paramExpMap_eq_zero` relies only on `∀ q, 1 ≤ ∑ j, Ltilde q j`
and does not depend on the Section 3.1 remark that each column of `Ltilde` has at most one `-1`
(which does not follow from `IsParamExponents`, as witnessed by `isParamExponents_two_negOne_col`);
moreover, the row-sum lower bound `1 ≤ ∑ j, paramExpMap Ltilde ν j` requires `ν ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open scoped DirectSum

/-! ### 1. Parameter exponent map -/

section ParamExpMap

variable {ℓ n : ℕ}

/-- The additive exponent map `ν ↦ ν * Ltilde` sending a parameter multi-index `ν : Fin ℓ →₀ ℕ`
to a phase-space multi-index `Fin n → ℤ`. -/
def paramExpMap (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) : Fin n → ℤ :=
  fun j ↦ ∑ q : Fin ℓ, (ν q : ℤ) * Ltilde q j

/-- Definitional unfolding of `paramExpMap`. -/
theorem paramExpMap_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde ν = fun j ↦ ∑ q : Fin ℓ, (ν q : ℤ) * Ltilde q j := rfl

/-- Coordinate evaluation of `paramExpMap`. -/
@[simp, grind =]
theorem paramExpMap_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) (j : Fin n) :
    paramExpMap Ltilde ν j = ∑ q : Fin ℓ, (ν q : ℤ) * Ltilde q j := rfl

/-- `paramExpMap` coincides with left row-vector multiplication by `Ltilde`. -/
theorem paramExpMap_eq_vecMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde ν = Matrix.vecMul (fun q ↦ (ν q : ℤ)) Ltilde := by
  ext j
  simp [Matrix.vecMul, dotProduct]

/-- `paramExpMap` equals `Finsupp.weight` with respect to the rows of `Ltilde`. -/
theorem paramExpMap_eq_weight (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde ν = Finsupp.weight (fun q ↦ Ltilde q) ν := by
  ext j
  rw [paramExpMap_apply, Finsupp.weight_eq_sum]
  simp

/-- The zero multi-index maps to zero under `paramExpMap`. -/
@[simp]
theorem paramExpMap_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    paramExpMap Ltilde 0 = 0 := by
  ext j
  simp

/-- `paramExpMap` preserves addition of parameter multi-indices. -/
@[simp]
theorem paramExpMap_add (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν₁ ν₂ : Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde (ν₁ + ν₂) = paramExpMap Ltilde ν₁ + paramExpMap Ltilde ν₂ := by
  ext j
  simp [add_mul, Finset.sum_add_distrib]

/-- `paramExpMap` commutes with natural-number scalar multiplication. -/
@[simp]
theorem paramExpMap_nsmul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (k : ℕ) (ν : Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde (k • ν) = k • paramExpMap Ltilde ν := by
  ext j
  simp [mul_assoc, Finset.mul_sum]

/-- Evaluating `paramExpMap` on a scaled basis multi-index yields the corresponding scaled row
of `Ltilde`. -/
@[simp]
theorem paramExpMap_single_nsmul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (q : Fin ℓ) (k : ℕ) :
    paramExpMap Ltilde (Finsupp.single q k) = k • Ltilde q := by
  ext j
  simp [Finsupp.single_apply]

/-- Evaluating `paramExpMap` on the `q`-th unit basis vector returns the `q`-th row of `Ltilde`. -/
theorem paramExpMap_single (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (q : Fin ℓ) :
    paramExpMap Ltilde (Finsupp.single q 1) = Ltilde q := by
  simp

/-- `paramExpMap` packaged as an `AddMonoidHom`. -/
def paramExpAddMonoidHom (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    (Fin ℓ →₀ ℕ) →+ (Fin n → ℤ) where
  toFun := paramExpMap Ltilde
  map_zero' := paramExpMap_zero Ltilde
  map_add' := paramExpMap_add Ltilde

/-- Evaluation of `paramExpAddMonoidHom`. -/
@[simp, grind =]
theorem paramExpAddMonoidHom_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) :
    paramExpAddMonoidHom Ltilde ν = paramExpMap Ltilde ν := rfl

/-- The image of `paramExpMap Ltilde` as an additive submonoid of `Fin n → ℤ`. -/
def paramExpRange (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) : AddSubmonoid (Fin n → ℤ) :=
  AddMonoidHom.mrange (paramExpAddMonoidHom Ltilde)

/-- Membership in `paramExpRange Ltilde` means lying in the image of `paramExpMap Ltilde`. -/
@[simp, grind =]
theorem mem_paramExpRange_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ) :
    m ∈ paramExpRange Ltilde ↔ ∃ ν : Fin ℓ →₀ ℕ, paramExpMap Ltilde ν = m :=
  Iff.rfl

/-- `paramExpMap` commutes with finite sums of parameter multi-indices. -/
theorem paramExpMap_sum {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : Finset ι)
    (f : ι → Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde (∑ i ∈ s, f i) = ∑ i ∈ s, paramExpMap Ltilde (f i) :=
  map_sum (paramExpAddMonoidHom Ltilde) f s

/-- The coordinate sum of `paramExpMap Ltilde ν` expands as a weighted sum of row sums of
`Ltilde`. -/
theorem sum_paramExpMap_eq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) :
    ∑ j : Fin n, paramExpMap Ltilde ν j = ∑ q : Fin ℓ, (ν q : ℤ) * ∑ j : Fin n, Ltilde q j := by
  simp only [paramExpMap_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- When every row of `Ltilde` has sum at least `1`, the total coordinate sum of
`paramExpMap Ltilde ν` dominates `ν.degree`. -/
theorem degree_le_sum_paramExpMap {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (ν : Fin ℓ →₀ ℕ) :
    (ν.degree : ℤ) ≤ ∑ j : Fin n, paramExpMap Ltilde ν j := by
  rw [sum_paramExpMap_eq, Finsupp.degree_eq_sum]
  push_cast
  refine Finset.sum_le_sum fun q _ ↦ ?_
  calc
    (ν q : ℤ) = (ν q : ℤ) * 1 := (mul_one _).symm
    _ ≤ (ν q : ℤ) * ∑ j : Fin n, Ltilde q j :=
      mul_le_mul_of_nonneg_left (hsum q) (Int.natCast_nonneg (ν q))

/-- When every row of `Ltilde` has sum at least `1`, every nonzero parameter multi-index `ν` has
`∑ j, paramExpMap Ltilde ν j ≥ 1`. -/
theorem one_le_sum_paramExpMap_of_ne_zero {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {ν : Fin ℓ →₀ ℕ} (hν : ν ≠ 0) :
    1 ≤ ∑ j : Fin n, paramExpMap Ltilde ν j := by
  have hdeg : 1 ≤ ν.degree := Nat.succ_le_of_lt <|
    Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff ν).mp hν)
  exact le_trans (by exact_mod_cast hdeg) (degree_le_sum_paramExpMap hsum ν)

/-- When every row of `Ltilde` has sum at least `1`, `paramExpMap Ltilde ν = 0` implies `ν = 0`. -/
theorem eq_zero_of_paramExpMap_eq_zero {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {ν : Fin ℓ →₀ ℕ}
    (hν : paramExpMap Ltilde ν = 0) : ν = 0 := by
  have hle := degree_le_sum_paramExpMap hsum ν
  rw [hν] at hle
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hle
  have hdeg : ν.degree = 0 := by omega
  exact (Finsupp.degree_eq_zero_iff ν).mp hdeg

/-- Characterization of the zero fiber of `paramExpMap` when all row sums of `Ltilde` are at least
`1`. -/
theorem paramExpMap_eq_zero_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {ν : Fin ℓ →₀ ℕ} :
    paramExpMap Ltilde ν = 0 ↔ ν = 0 :=
  ⟨eq_zero_of_paramExpMap_eq_zero hsum, fun h ↦ h ▸ paramExpMap_zero Ltilde⟩

/-- When every row of `Ltilde` has sum at least `1`, every fiber of `paramExpMap Ltilde` is
finite. -/
theorem paramExpMap_fiber_finite {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (m : Fin n → ℤ) :
    {ν : Fin ℓ →₀ ℕ | paramExpMap Ltilde ν = m}.Finite := by
  refine (Finsupp.finite_of_degree_le (∑ j : Fin n, m j).toNat).subset fun ν hν ↦ ?_
  have hle := degree_le_sum_paramExpMap hsum ν
  rw [hν] at hle
  change ν.degree ≤ (∑ j : Fin n, m j).toNat
  omega

end ParamExpMap

/-! ### 2. `m`-polynomials in parameters -/

section IsMPoly

variable {ℓ n : ℕ} {F : Type*} [CommSemiring F]

/-- A parameter polynomial `p` is an `m`-polynomial with respect to `Ltilde` when every exponent
`ν` in its support satisfies `paramExpMap Ltilde ν = m`. In particular, `0` is an `m`-polynomial
for every `m`. -/
def IsMPoly (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ)
    (p : MvPolynomial (Fin ℓ) F) : Prop :=
  ∀ ν ∈ p.support, paramExpMap Ltilde ν = m

/-- Definitional characterization of `IsMPoly` via the support of `p`. -/
theorem isMPoly_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ)
    (p : MvPolynomial (Fin ℓ) F) :
    IsMPoly Ltilde m p ↔ ∀ ν ∈ p.support, paramExpMap Ltilde ν = m := Iff.rfl

/-- Coefficient characterization of `IsMPoly`. -/
theorem isMPoly_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ)
    (p : MvPolynomial (Fin ℓ) F) :
    IsMPoly Ltilde m p ↔ ∀ ν, p.coeff ν ≠ 0 → paramExpMap Ltilde ν = m := by
  simp only [isMPoly_def, MvPolynomial.mem_support_iff]

/-- Equivalence between `IsMPoly` and Mathlib's `MvPolynomial.IsWeightedHomogeneous` with row
weights `Ltilde`. -/
theorem isMPoly_iff_isWeightedHomogeneous (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ)
    (p : MvPolynomial (Fin ℓ) F) :
    IsMPoly Ltilde m p ↔ MvPolynomial.IsWeightedHomogeneous (fun q ↦ Ltilde q) p m := by
  rw [isMPoly_iff]
  refine forall_congr' fun ν ↦ ?_
  rw [← paramExpMap_eq_weight]

/-- The zero polynomial is an `m`-polynomial for every `m`. -/
@[simp]
theorem isMPoly_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ) :
    IsMPoly Ltilde m (0 : MvPolynomial (Fin ℓ) F) := by
  intro ν hν
  simp at hν

/-- Every constant polynomial is a `0`-polynomial. -/
theorem isMPoly_C (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (c : F) :
    IsMPoly Ltilde 0 (MvPolynomial.C c : MvPolynomial (Fin ℓ) F) := by
  intro ν hν
  have h0 : ν = 0 := by
    have hmem : ν ∈ ({0} : Finset (Fin ℓ →₀ ℕ)) :=
      MvPolynomial.support_monomial_subset (by simpa using hν)
    simpa using hmem
  subst h0
  exact paramExpMap_zero Ltilde

/-- The multiplicative identity `1` is a `0`-polynomial. -/
@[simp]
theorem isMPoly_one (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    IsMPoly Ltilde 0 (1 : MvPolynomial (Fin ℓ) F) := by
  rw [← MvPolynomial.C_1]
  exact isMPoly_C Ltilde 1

/-- Every monomial `c a^ν` is an `Ltilde`-graded polynomial of degree `paramExpMap Ltilde ν`. -/
theorem isMPoly_monomial (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) (c : F) :
    IsMPoly Ltilde (paramExpMap Ltilde ν) (MvPolynomial.monomial ν c) := by
  classical
  intro μ hμ
  have h1 := MvPolynomial.support_monomial_subset hμ
  simp only [Finset.mem_singleton] at h1
  rw [h1]

/-- A monomial `c a^ν` with `paramExpMap Ltilde ν = m` is an `m`-polynomial. -/
theorem isMPoly_monomial_of_eq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {ν : Fin ℓ →₀ ℕ}
    {m : Fin n → ℤ} (hν : paramExpMap Ltilde ν = m) (c : F) :
    IsMPoly Ltilde m (MvPolynomial.monomial ν c) :=
  hν ▸ isMPoly_monomial Ltilde ν c

/-- The `q`-th parameter indeterminate `MvPolynomial.X q` is an `(Ltilde q)`-polynomial. -/
theorem isMPoly_X (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (q : Fin ℓ) :
    IsMPoly Ltilde (Ltilde q) (MvPolynomial.X q : MvPolynomial (Fin ℓ) F) := by
  rw [MvPolynomial.X]
  exact isMPoly_monomial_of_eq Ltilde (paramExpMap_single Ltilde q) 1

/-- The sum of two `m`-polynomials is an `m`-polynomial. -/
theorem IsMPoly.add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p q : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p) (hq : IsMPoly Ltilde m q) :
    IsMPoly Ltilde m (p + q) := by
  classical
  intro ν hν
  rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h | h
  · exact hp ν h
  · exact hq ν h

/-- Scalar multiples of an `m`-polynomial remain `m`-polynomials. -/
theorem IsMPoly.smul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (c : F) (hp : IsMPoly Ltilde m p) :
    IsMPoly Ltilde m (c • p) := by
  intro ν hν
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hν
  exact hp ν (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hν))

/-- Left multiplication by a constant preserves `IsMPoly`. -/
theorem IsMPoly.C_mul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (c : F) (hp : IsMPoly Ltilde m p) :
    IsMPoly Ltilde m (MvPolynomial.C c * p) := by
  simpa [MvPolynomial.C_mul'] using hp.smul c

/-- The product of an `m₁`-polynomial and an `m₂`-polynomial is an `(m₁ + m₂)`-polynomial. -/
theorem IsMPoly.mul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m₁ m₂ : Fin n → ℤ}
    {p q : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m₁ p) (hq : IsMPoly Ltilde m₂ q) :
    IsMPoly Ltilde (m₁ + m₂) (p * q) := by
  rw [isMPoly_iff_isWeightedHomogeneous] at hp hq ⊢
  exact hp.mul hq

/-- Powers of an `m`-polynomial are `(k • m)`-polynomials. -/
theorem IsMPoly.pow {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p) (k : ℕ) :
    IsMPoly Ltilde (k • m) (p ^ k) := by
  rw [isMPoly_iff_isWeightedHomogeneous] at hp ⊢
  exact hp.pow k

/-- Finite sums of `m`-polynomials are `m`-polynomials. -/
theorem IsMPoly.sum {ι : Type*} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin ℓ) F) (hf : ∀ i ∈ s, IsMPoly Ltilde m (f i)) :
    IsMPoly Ltilde m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite products of graded polynomials are graded with the sum of the degrees. -/
theorem IsMPoly.prod {ι : Type*} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin ℓ) F) (μ : ι → Fin n → ℤ)
    (hf : ∀ i ∈ s, IsMPoly Ltilde (μ i) (f i)) :
    IsMPoly Ltilde (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Any coefficient of an `m`-polynomial at an exponent outside the `m`-fiber vanishes. -/
theorem IsMPoly.coeff_eq_zero {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p) {ν : Fin ℓ →₀ ℕ}
    (hν : paramExpMap Ltilde ν ≠ m) : p.coeff ν = 0 := by
  by_contra hc
  exact hν (hp ν (MvPolynomial.mem_support_iff.mpr hc))

/-- The grading degree of a nonzero `m`-polynomial is uniquely determined. -/
theorem IsMPoly.inj_right {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m₁ m₂ : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (hp₀ : p ≠ 0) (hp₁ : IsMPoly Ltilde m₁ p)
    (hp₂ : IsMPoly Ltilde m₂ p) : m₁ = m₂ := by
  obtain ⟨ν, hν⟩ := MvPolynomial.exists_coeff_ne_zero hp₀
  have hmem := MvPolynomial.mem_support_iff.mpr hν
  rw [← hp₁ ν hmem, ← hp₂ ν hmem]

/-- If `m` is not in the image of `paramExpMap Ltilde`, then every `m`-polynomial is zero. -/
theorem IsMPoly.eq_zero_of_notMem_range {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p)
    (hm : ∀ ν : Fin ℓ →₀ ℕ, paramExpMap Ltilde ν ≠ m) : p = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  exact hm ν (hp ν hν)

/-- When all row sums of `Ltilde` are at least `1`, every `0`-polynomial is a constant scalar. -/
theorem IsMPoly.eq_C_of_zero {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {p : MvPolynomial (Fin ℓ) F}
    (hp : IsMPoly Ltilde 0 p) : p = MvPolynomial.C (p.coeff 0) := by
  rw [← MvPolynomial.monomial_zero']
  refine MvPolynomial.eq_monomial_of_support_subset_singleton fun ν hν ↦ ?_
  exact eq_zero_of_paramExpMap_eq_zero hsum (hp ν hν)

/-- An `m`-polynomial can be written as a finite sum of its monomials over the finite `m`-fiber
of `paramExpMap Ltilde`. -/
theorem IsMPoly.eq_sum_fiber {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    (hfin : {ν : Fin ℓ →₀ ℕ | paramExpMap Ltilde ν = m}.Finite)
    {p : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p) :
    p = ∑ ν ∈ hfin.toFinset, MvPolynomial.monomial ν (p.coeff ν) := by
  classical
  nth_rw 1 [MvPolynomial.as_sum p]
  apply Finset.sum_subset (fun ν hν ↦ hfin.mem_toFinset.mpr (hp ν hν))
  intro ν _ hν
  simp [MvPolynomial.notMem_support_iff.mp hν]

end IsMPoly

section IsMPolyRing

variable {ℓ n : ℕ} {F : Type*} [CommRing F]

/-- Negation preserves `IsMPoly`. -/
theorem IsMPoly.neg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p) : IsMPoly Ltilde m (-p) := by
  rw [isMPoly_iff_isWeightedHomogeneous] at hp ⊢
  exact hp.neg

/-- Subtraction preserves `IsMPoly`. -/
theorem IsMPoly.sub {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p q : MvPolynomial (Fin ℓ) F} (hp : IsMPoly Ltilde m p) (hq : IsMPoly Ltilde m q) :
    IsMPoly Ltilde m (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

end IsMPolyRing

/-! ### 3. Graded submodules `R_m` and internal graded algebra structure -/

section GradedPiece

variable {ℓ n : ℕ} {F : Type*} [CommSemiring F]

/-- The `F`-submodule `R_m` of `m`-polynomials in `MvPolynomial (Fin ℓ) F`. -/
def gradedPiece (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ) :
    Submodule F (MvPolynomial (Fin ℓ) F) where
  carrier := {p | IsMPoly Ltilde m p}
  zero_mem' := isMPoly_zero Ltilde m
  add_mem' hp hq := hp.add hq
  smul_mem' c _ hp := hp.smul c

/-- Membership in `gradedPiece Ltilde m` is equivalent to `IsMPoly Ltilde m`. -/
@[simp, grind =]
theorem mem_gradedPiece_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} : p ∈ gradedPiece Ltilde m ↔ IsMPoly Ltilde m p := Iff.rfl

/-- `gradedPiece` coincides with Mathlib's `MvPolynomial.weightedHomogeneousSubmodule` for the
row weights `Ltilde`. -/
theorem gradedPiece_eq_weightedHomogeneousSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (m : Fin n → ℤ) :
    gradedPiece (F := F) Ltilde m =
      MvPolynomial.weightedHomogeneousSubmodule F (fun q ↦ Ltilde q) m := by
  ext p
  exact isMPoly_iff_isWeightedHomogeneous Ltilde m p

/-- Multiplicative compatibility of the submodules `R_m`: `R_{m₁} * R_{m₂} ≤ R_{m₁ + m₂}`. -/
theorem gradedPiece_mul_le (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m₁ m₂ : Fin n → ℤ) :
    gradedPiece (F := F) Ltilde m₁ * gradedPiece (F := F) Ltilde m₂ ≤
      gradedPiece (F := F) Ltilde (m₁ + m₂) := by
  rw [Submodule.mul_le]
  intro p hp q hq
  exact IsMPoly.mul hp hq

/-- `1` belongs to the degree-`0` piece `gradedPiece Ltilde 0`. -/
theorem one_mem_gradedPiece_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    (1 : MvPolynomial (Fin ℓ) F) ∈ gradedPiece Ltilde 0 :=
  isMPoly_one Ltilde

/-- Every constant `MvPolynomial.C c` belongs to `gradedPiece Ltilde 0`. -/
theorem C_mem_gradedPiece_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (c : F) :
    (MvPolynomial.C c : MvPolynomial (Fin ℓ) F) ∈ gradedPiece Ltilde 0 :=
  isMPoly_C Ltilde c

/-- Every indeterminate `MvPolynomial.X q` belongs to `gradedPiece Ltilde (Ltilde q)`. -/
theorem X_mem_gradedPiece (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (q : Fin ℓ) :
    (MvPolynomial.X q : MvPolynomial (Fin ℓ) F) ∈ gradedPiece Ltilde (Ltilde q) :=
  isMPoly_X Ltilde q

/-- Every monomial `MvPolynomial.monomial ν c` belongs to
`gradedPiece Ltilde (paramExpMap Ltilde ν)`. -/
theorem monomial_mem_gradedPiece (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (ν : Fin ℓ →₀ ℕ) (c : F) :
    MvPolynomial.monomial ν c ∈ gradedPiece Ltilde (paramExpMap Ltilde ν) :=
  isMPoly_monomial Ltilde ν c

/-- When all row sums of `Ltilde` are at least `1`, the degree-`0` piece consists precisely of
constant polynomials `MvPolynomial.C c`. -/
theorem gradedPiece_zero_eq_range_C {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (p : MvPolynomial (Fin ℓ) F) :
    p ∈ gradedPiece Ltilde 0 ↔ ∃ c : F, p = MvPolynomial.C c :=
  ⟨fun hp ↦ ⟨p.coeff 0, hp.eq_C_of_zero hsum⟩, fun ⟨c, hc⟩ ↦ hc ▸ isMPoly_C Ltilde c⟩

/-- Submodule form of `gradedPiece_zero_eq_range_C`: `R_0` equals the range of the structure
map `F →ₗ[F] MvPolynomial (Fin ℓ) F`. -/
theorem gradedPiece_zero_eq_range_algebraMap {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) :
    gradedPiece (F := F) Ltilde 0 =
      LinearMap.range (Algebra.linearMap F (MvPolynomial (Fin ℓ) F)) := by
  ext p
  rw [gradedPiece_zero_eq_range_C hsum, LinearMap.mem_range]
  simp [MvPolynomial.algebraMap_eq, eq_comm]

/-- The `F`-linear projection onto the `m`-graded piece `gradedPiece Ltilde m`. -/
def gradedPieceComp (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ) :
    MvPolynomial (Fin ℓ) F →ₗ[F] MvPolynomial (Fin ℓ) F :=
  MvPolynomial.weightedHomogeneousComponent (fun q ↦ Ltilde q) m

/-- Definitional unfolding of `gradedPieceComp`. -/
theorem gradedPieceComp_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ) :
    gradedPieceComp (F := F) Ltilde m =
      MvPolynomial.weightedHomogeneousComponent (fun q ↦ Ltilde q) m := rfl

/-- Coefficient formula for `gradedPieceComp`. -/
@[simp, grind =]
theorem coeff_gradedPieceComp (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ)
    (p : MvPolynomial (Fin ℓ) F) (ν : Fin ℓ →₀ ℕ) :
    (gradedPieceComp Ltilde m p).coeff ν =
      if paramExpMap Ltilde ν = m then p.coeff ν else 0 := by
  classical
  rw [gradedPieceComp_def, MvPolynomial.coeff_weightedHomogeneousComponent, paramExpMap_eq_weight]

/-- Finite-sum formula for `gradedPieceComp` over the support of `p`. -/
theorem gradedPieceComp_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (m : Fin n → ℤ) (p : MvPolynomial (Fin ℓ) F) :
    gradedPieceComp Ltilde m p =
      ∑ ν ∈ p.support with paramExpMap Ltilde ν = m, MvPolynomial.monomial ν (p.coeff ν) := by
  rw [gradedPieceComp_def, MvPolynomial.weightedHomogeneousComponent_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ν
  simp [paramExpMap_eq_weight]

/-- Every projection `gradedPieceComp Ltilde m p` lies in `gradedPiece Ltilde m`. -/
theorem gradedPieceComp_mem (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ)
    (p : MvPolynomial (Fin ℓ) F) :
    gradedPieceComp Ltilde m p ∈ gradedPiece Ltilde m := by
  rw [mem_gradedPiece_iff, isMPoly_iff_isWeightedHomogeneous]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m p

/-- Projection of a homogeneous `m₂`-polynomial onto the `m₁`-piece. -/
theorem gradedPieceComp_of_mem (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (m₁ : Fin n → ℤ) {m₂ : Fin n → ℤ} {p : MvPolynomial (Fin ℓ) F}
    (hp : p ∈ gradedPiece Ltilde m₂) :
    gradedPieceComp Ltilde m₁ p = if m₁ = m₂ then p else 0 := by
  rw [gradedPieceComp_def]
  rw [mem_gradedPiece_iff, isMPoly_iff_isWeightedHomogeneous] at hp
  exact MvPolynomial.weightedHomogeneousComponent_of_mem hp

/-- `gradedPieceComp Ltilde m` fixes elements of `gradedPiece Ltilde m`. -/
theorem gradedPieceComp_eq_self (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {m : Fin n → ℤ}
    {p : MvPolynomial (Fin ℓ) F} (hp : p ∈ gradedPiece Ltilde m) :
    gradedPieceComp Ltilde m p = p := by
  simp [gradedPieceComp_of_mem Ltilde m hp]

/-- Every parameter polynomial is the finite sum of its `gradedPieceComp` components. -/
theorem sum_gradedPieceComp (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (p : MvPolynomial (Fin ℓ) F) :
    (finsum fun m ↦ gradedPieceComp Ltilde m p) = p :=
  MvPolynomial.sum_weightedHomogeneousComponent (fun q ↦ Ltilde q) p

/-- Direct-sum decomposition map sending `p : MvPolynomial (Fin ℓ) F` to its `gradedPieceComp`
components in `⨁ m, gradedPiece Ltilde m`. -/
def gradedPieceDecompose (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (p : MvPolynomial (Fin ℓ) F) :
    ⨁ m : Fin n → ℤ, ↥(gradedPiece (F := F) Ltilde m) :=
  DirectSum.mk (fun m ↦ ↥(gradedPiece (F := F) Ltilde m))
    (Finset.image (paramExpMap Ltilde) p.support)
    fun m ↦ ⟨gradedPieceComp Ltilde m p, gradedPieceComp_mem Ltilde m p⟩

/-- Evaluation of `gradedPieceDecompose` at degree `m`. -/
@[simp, grind =]
theorem gradedPieceDecompose_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (p : MvPolynomial (Fin ℓ) F) (m : Fin n → ℤ) :
    (gradedPieceDecompose (F := F) Ltilde p m : MvPolynomial (Fin ℓ) F) =
      gradedPieceComp Ltilde m p := by
  rw [gradedPieceDecompose]
  by_cases hm : m ∈ Finset.image (paramExpMap Ltilde) p.support
  · simp [DirectSum.mk_apply_of_mem hm]
  · rw [DirectSum.mk_apply_of_notMem hm, Submodule.coe_zero, gradedPieceComp_def]
    refine (MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem (fun q ↦ Ltilde q) p m ?_
      ).symm
    simpa [paramExpMap_eq_weight] using hm

/-- The submodules `gradedPiece Ltilde m` form a graded monoid. -/
instance instGradedMonoidGradedPiece (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    SetLike.GradedMonoid (gradedPiece (F := F) Ltilde) where
  one_mem := one_mem_gradedPiece_zero Ltilde
  mul_mem _ _ _ _ hp hq := IsMPoly.mul hp hq

/-- The submodules `gradedPiece (F := F) Ltilde m` form an internally `(Fin n → ℤ)`-graded
`F`-algebra on `MvPolynomial (Fin ℓ) F`. -/
instance instGradedAlgebraGradedPiece (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    GradedAlgebra (gradedPiece (F := F) Ltilde) where
  toGradedMonoid := instGradedMonoidGradedPiece Ltilde
  decompose' := gradedPieceDecompose Ltilde
  left_inv p := by
    classical
    have hsupp : (Function.support fun m ↦ gradedPieceComp Ltilde m p).Finite :=
      MvPolynomial.weightedHomogeneousComponent_finsupp p
    conv_rhs => rw [← sum_gradedPieceComp Ltilde p]
    rw [← DirectSum.sum_support_of (gradedPieceDecompose Ltilde p), finsum_eq_sum _ hsupp]
    simp only [DirectSum.coeAddMonoidHom_of, map_sum]
    refine Finset.sum_congr ?_ fun m _ ↦ gradedPieceDecompose_apply Ltilde p m
    ext m
    rw [DFinsupp.mem_support_toFun, Set.Finite.mem_toFinset, Function.mem_support, ne_eq,
      not_iff_not, ← Subtype.coe_inj, gradedPieceDecompose_apply, Submodule.coe_zero]
  right_inv x := by
    classical
    apply DFinsupp.ext
    intro m
    rw [← Subtype.coe_inj, gradedPieceDecompose_apply,
      DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    convert @Finset.sum_eq_single (Fin n → ℤ) (MvPolynomial (Fin ℓ) F) _ (DFinsupp.support x) _ m
      _ _
    · rw [gradedPieceComp_eq_self Ltilde (x m).prop]
    · intro k _ hkm
      rw [gradedPieceComp_of_mem Ltilde m (x k).prop, ite_eq_right hkm.symm]
    · rw [DFinsupp.notMem_support_iff]
      intro hm
      rw [hm, Submodule.coe_zero, map_zero]

/-- Evaluation of `DirectSum.decompose` for the `gradedPiece` grading. -/
@[simp, grind =]
theorem decompose_gradedPiece_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (p : MvPolynomial (Fin ℓ) F) (m : Fin n → ℤ) :
    (DirectSum.decompose (gradedPiece (F := F) Ltilde) p m : MvPolynomial (Fin ℓ) F) =
      gradedPieceComp Ltilde m p :=
  gradedPieceDecompose_apply Ltilde p m

/-- The submodules `gradedPiece Ltilde m` form an internal direct sum decomposition of
`MvPolynomial (Fin ℓ) F`. -/
theorem gradedPiece_isInternal (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    DirectSum.IsInternal (gradedPiece (F := F) Ltilde) :=
  DirectSum.Decomposition.isInternal (gradedPiece (F := F) Ltilde)

/-- The canonical graded `F`-algebra isomorphism
`MvPolynomial (Fin ℓ) F ≃ₐ[F] ⨁ m, gradedPiece Ltilde m`. -/
def gradedPieceDecomposeAlgEquiv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    MvPolynomial (Fin ℓ) F ≃ₐ[F] ⨁ m : Fin n → ℤ, gradedPiece (F := F) Ltilde m :=
  DirectSum.decomposeAlgEquiv (gradedPiece (F := F) Ltilde)

end GradedPiece

/-! ### 4. Parameter-exponent conditions and admissible target exponents `ℳ` -/

section AdmissibleTargetSet

variable {ℓ n : ℕ}

/-- Structural assumptions on the parameter exponent matrix `Ltilde` relative to the equation
assignment `eqIdx : Fin ℓ → Fin n`: off-`eqIdx q` entries in row `q` are nonnegative, the
`(eqIdx q)`-th entry is at least `-1`, and every row sum is at least `1`. -/
def IsParamExponents (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) : Prop :=
  (∀ q j, j ≠ eqIdx q → 0 ≤ Ltilde q j) ∧
    (∀ q, -1 ≤ Ltilde q (eqIdx q)) ∧
    (∀ q, 1 ≤ ∑ j, Ltilde q j)

/-- Definitional unfolding of `IsParamExponents`. -/
theorem isParamExponents_def (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    IsParamExponents eqIdx Ltilde ↔
      (∀ q j, j ≠ eqIdx q → 0 ≤ Ltilde q j) ∧
        (∀ q, -1 ≤ Ltilde q (eqIdx q)) ∧
        (∀ q, 1 ≤ ∑ j, Ltilde q j) := Iff.rfl

/-- Characterization of `IsParamExponents`. -/
theorem isParamExponents_iff (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    IsParamExponents eqIdx Ltilde ↔
      (∀ q j, j ≠ eqIdx q → 0 ≤ Ltilde q j) ∧
        (∀ q, -1 ≤ Ltilde q (eqIdx q)) ∧
        (∀ q, 1 ≤ ∑ j, Ltilde q j) := Iff.rfl

/-- Off-equation entries of `Ltilde` are nonnegative under `IsParamExponents`. -/
theorem IsParamExponents.nonneg_of_ne {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde)
    {q : Fin ℓ} {j : Fin n} (hj : j ≠ eqIdx q) : 0 ≤ Ltilde q j :=
  h.1 q j hj

/-- Every `eqIdx q` entry of `Ltilde` is at least `-1` under `IsParamExponents`. -/
theorem IsParamExponents.neg_one_le {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde) (q : Fin ℓ) :
    -1 ≤ Ltilde q (eqIdx q) :=
  h.2.1 q

/-- Every row sum of `Ltilde` is at least `1` under `IsParamExponents`. -/
theorem IsParamExponents.one_le_sum {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde) (q : Fin ℓ) :
    1 ≤ ∑ j, Ltilde q j :=
  h.2.2 q

/-- Every entry of `Ltilde` is at least `-1` under `IsParamExponents`. -/
theorem IsParamExponents.neg_one_le_entry {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde) (q : Fin ℓ)
    (j : Fin n) : -1 ≤ Ltilde q j := by
  by_cases hj : j = eqIdx q
  · rw [hj]; exact h.neg_one_le q
  · exact le_trans (by decide) (h.nonneg_of_ne hj)

/-- Under `IsParamExponents`, the only position in row `q` where `-1` can occur is `eqIdx q`. -/
theorem IsParamExponents.eq_eqIdx_of_eq_neg_one {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde) {q : Fin ℓ}
    {j : Fin n} (hj : Ltilde q j = -1) : j = eqIdx q := by
  by_contra hne
  have h0 : 0 ≤ Ltilde q j := h.nonneg_of_ne hne
  omega

/-- Under `IsParamExponents`, at most one `-1` appears in each row of `Ltilde`. -/
theorem IsParamExponents.unique_neg_one_in_row {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde) {q : Fin ℓ}
    {i j : Fin n} (hi : Ltilde q i = -1) (hj : Ltilde q j = -1) : i = j :=
  (h.eq_eqIdx_of_eq_neg_one hi).trans (h.eq_eqIdx_of_eq_neg_one hj).symm

/-- The admissible target exponent set `ℳ ⊆ Fin n → ℤ` consisting of `m ∈ im(paramExpMap Ltilde)`
with entries in `{-1} ∪ ℕ`, nonnegative total sum, and at most one entry equal to `-1`. -/
def admissibleTargetSet (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) : Set (Fin n → ℤ) :=
  {m | (∀ j, -1 ≤ m j) ∧ 0 ≤ ∑ j, m j ∧ (∃ ν, paramExpMap Ltilde ν = m) ∧
    (∀ i j, m i = -1 → m j = -1 → i = j)}

/-- Definitional unfolding of `admissibleTargetSet`. -/
theorem admissibleTargetSet_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    admissibleTargetSet Ltilde =
      {m | (∀ j, -1 ≤ m j) ∧ 0 ≤ ∑ j, m j ∧ (∃ ν, paramExpMap Ltilde ν = m) ∧
        (∀ i j, m i = -1 → m j = -1 → i = j)} := rfl

/-- Membership characterization for `admissibleTargetSet`. -/
@[simp, grind =]
theorem mem_admissibleTargetSet_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (m : Fin n → ℤ) :
    m ∈ admissibleTargetSet Ltilde ↔
      (∀ j, -1 ≤ m j) ∧ 0 ≤ ∑ j, m j ∧ (∃ ν, paramExpMap Ltilde ν = m) ∧
        (∀ i j, m i = -1 → m j = -1 → i = j) := Iff.rfl

/-- `0` always belongs to `admissibleTargetSet Ltilde`. -/
theorem zero_mem_admissibleTargetSet (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    0 ∈ admissibleTargetSet Ltilde := by
  refine ⟨fun j ↦ by simp, by simp, ⟨0, paramExpMap_zero Ltilde⟩, ?_⟩
  intro i j hi _
  simp at hi

/-- Under `IsParamExponents`, the image `paramExpMap Ltilde (Finsupp.single q 1) = Ltilde q` of
every parameter unit exponent vector lies in `admissibleTargetSet Ltilde`. -/
theorem paramExpMap_single_mem_admissibleTargetSet {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (h : IsParamExponents eqIdx Ltilde) (q : Fin ℓ) :
    paramExpMap Ltilde (Finsupp.single q 1) ∈ admissibleTargetSet Ltilde := by
  rw [paramExpMap_single]
  refine ⟨fun j ↦ h.neg_one_le_entry q j, le_trans (by decide) (h.one_le_sum q),
    ⟨Finsupp.single q 1, paramExpMap_single Ltilde q⟩, ?_⟩
  intro i j hi hj
  exact h.unique_neg_one_in_row hi hj

/-- If `m ∈ admissibleTargetSet Ltilde` and `m j = -1`, then every other entry `m i` (`i ≠ j`)
is nonnegative. -/
theorem admissibleTargetSet_nonneg_of_ne_of_eq_neg_one {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {m : Fin n → ℤ} (hm : m ∈ admissibleTargetSet Ltilde) {i j : Fin n} (hij : i ≠ j)
    (hj : m j = -1) : 0 ≤ m i := by
  have hge : -1 ≤ m i := hm.1 i
  have hne : m i ≠ -1 := fun hi ↦ hij (hm.2.2.2 i j hi hj)
  omega

/-- When all row sums of `Ltilde` are at least `1`, an element `m ∈ admissibleTargetSet Ltilde`
has total sum `0` if and only if `m = 0`. -/
theorem sum_eq_zero_iff_eq_zero_of_mem_admissibleTargetSet {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {m : Fin n → ℤ}
    (hm : m ∈ admissibleTargetSet Ltilde) : ∑ j, m j = 0 ↔ m = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨ν, rfl⟩ := hm.2.2.1
  have hle := degree_le_sum_paramExpMap hsum ν
  rw [h0] at hle
  have hdeg : ν.degree = 0 := by omega
  have hν : ν = 0 := (Finsupp.degree_eq_zero_iff ν).mp hdeg
  rw [hν, paramExpMap_zero]

/-- When all row sums of `Ltilde` are at least `1`, each level `{m ∈ ℳ | ∑ j, m j = k}` is
finite. -/
theorem admissibleTargetSet_level_finite {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (k : ℤ) :
    {m ∈ admissibleTargetSet Ltilde | ∑ j, m j = k}.Finite := by
  refine ((Finsupp.finite_of_degree_le k.toNat).image (paramExpMap Ltilde)).subset ?_
  rintro m ⟨hm, hk⟩
  obtain ⟨ν, rfl⟩ := hm.2.2.1
  refine ⟨ν, ?_, rfl⟩
  have hle := degree_le_sum_paramExpMap hsum ν
  rw [hk] at hle
  change ν.degree ≤ k.toNat
  omega

/-- Sharpness check showing that `IsParamExponents` does not prevent a column of `Ltilde` from
containing two `-1` entries. -/
theorem isParamExponents_two_negOne_col :
    let eqIdx : Fin 2 → Fin 2 := fun _ ↦ 0
    let Ltilde : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 2], ![-1, 2]]
    IsParamExponents eqIdx Ltilde ∧ (Ltilde 0 0 = -1 ∧ Ltilde 1 0 = -1) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro q j hj
    rcases q with ⟨q, hq⟩
    rcases j with ⟨j, hj'⟩
    have hq2 : q = 0 ∨ q = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hq2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> simp_all
  · simp [Fin.forall_fin_two]
  · simp [Fin.forall_fin_two, Fin.sum_univ_two]

/-- Distinct-rows variant of `isParamExponents_two_negOne_col`: even when the rows of `Ltilde`
are pairwise distinct, `IsParamExponents` allows two `-1` entries in a single column. -/
theorem isParamExponents_two_negOne_col_distinct :
    let eqIdx : Fin 2 → Fin 2 := fun _ ↦ 0
    let Ltilde : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 2], ![-1, 3]]
    IsParamExponents eqIdx Ltilde ∧ Ltilde 0 ≠ Ltilde 1 ∧
      (Ltilde 0 0 = -1 ∧ Ltilde 1 0 = -1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, rfl, rfl⟩
  · intro q j hj
    rcases q with ⟨q, hq⟩
    rcases j with ⟨j, hj'⟩
    have hq2 : q = 0 ∨ q = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hq2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> simp_all
  · simp [Fin.forall_fin_two]
  · simp [Fin.forall_fin_two, Fin.sum_univ_two]
  · intro h
    have h01 := congrFun h 1
    simp at h01

end AdmissibleTargetSet

end Papers.arxiv_2305_01739

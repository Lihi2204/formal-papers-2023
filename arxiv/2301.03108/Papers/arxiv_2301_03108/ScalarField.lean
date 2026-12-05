module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poula Tadros, "Fields and strings on non
   commutative q-deformed spaces", arXiv:2301.03108 (v1), https://arxiv.org/abs/2301.03108.
   Original paper copyright (c) 2023 Poula Tadros, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QDeRham
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Star
public import Papers.arxiv_2301_03108.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2301_03108.StarProducts
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Scalar Field Theory on $q$-Deformed Space

This module formalizes the $q$-deformed massive scalar field theory results from Poula Tadros,
*Fields and strings on non commutative q-deformed spaces*, verified under standard Lean axioms.

## Main declarations

* **Commutativity of $\mathcal{U}(U(1))$ and $C(U(1), \mathbb{C})$ and 1D Moyal triviality**:
  `abelianEnveloping_mul_comm`, `abelianOneDimLieAlgEquivPoly`, `u1Char`, `u1Char_exp`,
  `continuousMap_circle_mul_comm`, `u1Char_mul_comm`, `antisymm_finOne_eq_zero`,
  `moyalStarPoly_one_dim_of_antisymm`.
* **Polynomial Jackson $q$-derivative Taylor expansion**:
  `mvQDeriv_eq_pderiv_add_sum`, `mvQDeriv_one_param_eq_pderiv`,
  `mvQDeriv_mul_sub_one_mul_X_law`.
* **Analytic Jackson $q$-derivative series expansion and classical limit**:
  `summable_norm_jacksonHigherTerm`, `summable_jacksonHigherTerm`,
  `hasSum_jacksonHigherTerm`, `partialJacksonDeriv_eq_jacksonSeriesDeriv`,
  `tendsto_partialJacksonDeriv_one`.
* **$q$-deformed scalar field Lagrangian expansion and classical limit**:
  `tendsto_qDeformedScalarLagrangian_one`, `qDeformedScalarLagrangian_expansion`,
  `qDeformedScalarLagrangian_expansion_of_symmetric`,
  `qDeformedScalarLagrangian_expansion_of_diag`.
* **Nonlocality and source discrepancy**:
  `jacksonHigherTerm_exp_ne_zero`, `jacksonHigherTerm_poly_eq_zero`,
  `erroneousLagrangianSecondTerm`, `erroneousLagrangianSecondTerm_ne_quadratic_minkowski`,
  `not_exists_k_erroneousLagrangianSecondTerm_eq`.

## Source correspondence

* Symmetry algebra $\mathcal{U}(\mathfrak{u}(1))$ and $C(U(1), \mathbb{C})$ commutativity and
  1-dimensional Moyal deformation triviality: `abelianEnveloping_mul_comm`,
  `abelianOneDimLieAlgEquivPoly`, `u1Char`, `u1Char_exp`, `continuousMap_circle_mul_comm`,
  `u1Char_mul_comm`, `antisymm_finOne_eq_zero`, `moyalStarPoly_one_dim_of_antisymm`.
* Jackson $q$-derivative series expansion on polynomials and analytic fields:
  `mvQDeriv_eq_pderiv_add_sum`, `mvQDeriv_one_param_eq_pderiv`,
  `mvQDeriv_mul_sub_one_mul_X_law`, `hasSum_jacksonHigherTerm`,
  `partialJacksonDeriv_eq_jacksonSeriesDeriv`, `tendsto_partialJacksonDeriv_one`.
* $q$-deformed scalar field Lagrangian expansion, classical limit, and nonlocality:
  `tendsto_qDeformedScalarLagrangian_one`, `qDeformedScalarLagrangian_expansion`,
  `qDeformedScalarLagrangian_expansion_of_symmetric`,
  `qDeformedScalarLagrangian_expansion_of_diag`, `jacksonHigherTerm_exp_ne_zero`,
  `jacksonHigherTerm_poly_eq_zero`, `erroneousLagrangianSecondTerm`,
  `erroneousLagrangianSecondTerm_ne_quadratic_minkowski`,
  `not_exists_k_erroneousLagrangianSecondTerm_eq`.

## Formalization notes

See `Papers/arxiv-2301.03108/README.md` (`## Formalization Notes`) for details on the index and
exponent discrepancy in the second-order $q$-deformed Lagrangian expansion
(`erroneousLagrangianSecondTerm`, `erroneousLagrangianSecondTerm_ne_quadratic_minkowski`,
`not_exists_k_erroneousLagrangianSecondTerm_eq`).
-/

public section

namespace Papers.arxiv_2301_03108

open scoped ENNReal Topology

/-! ### Commutativity of $\mathcal{U}(U(1))$ and $C(U(1), \mathbb{C})$ -/

/-- For any abelian Lie algebra `L` over a commutative ring `R`, multiplication in the universal
enveloping algebra `UniversalEnvelopingAlgebra R L` is commutative. -/
theorem abelianEnveloping_mul_comm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsLieAbelian L] (u v : UniversalEnvelopingAlgebra R L) : u * v = v * u := by
  have hcomm : ∀ x y : UniversalEnvelopingAlgebra R L, Commute x y := by
    intro x
    induction x using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι a =>
      intro y
      induction y using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | ι b =>
        exact TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero
          (AlgHom.id R (UniversalEnvelopingAlgebra R L)) (trivial_lie_zero L L a b)
      | algebraMap r => exact Algebra.commute_algebraMap_right r _
      | add y₁ y₂ hy₁ hy₂ => exact hy₁.add_right hy₂
      | mul y₁ y₂ hy₁ hy₂ => exact hy₁.mul_right hy₂
    | algebraMap r =>
      intro y
      exact Algebra.commute_algebraMap_left r y
    | add x₁ x₂ hx₁ hx₂ =>
      intro y
      exact (hx₁ y).add_left (hx₂ y)
    | mul x₁ x₂ hx₁ hx₂ =>
      intro y
      exact (hx₁ y).mul_left (hx₂ y)
  exact hcomm u v

/-- Scoped abelian `LieRing` instance on `TrivialLieModule R PUnit.{1} R`. -/
scoped instance instLieRingTrivialPUnit (R : Type*) [CommRing R] :
    LieRing (TrivialLieModule R PUnit.{1} R) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- Scoped `IsLieAbelian` instance on `TrivialLieModule R PUnit.{1} R`. -/
scoped instance instIsLieAbelianTrivialPUnit (R : Type*) [CommRing R] :
    IsLieAbelian (TrivialLieModule R PUnit.{1} R) :=
  ⟨fun _ _ ↦ rfl⟩

/-- Scoped abelian `LieAlgebra` instance on `TrivialLieModule R PUnit.{1} R`. -/
scoped instance instLieAlgebraTrivialPUnit (R : Type*) [CommRing R] :
    LieAlgebra R (TrivialLieModule R PUnit.{1} R) where
  lie_smul r _ _ := (smul_zero r).symm

/-- Explicit $R$-algebra isomorphism `UniversalEnvelopingAlgebra R L ≃ₐ[R] Polynomial R` for the
1-dimensional free $R$-module `L = TrivialLieModule R PUnit.{1} R` with trivial Lie bracket. -/
noncomputable def abelianOneDimLieAlgEquivPoly (R : Type*) [CommRing R] :
    UniversalEnvelopingAlgebra R (TrivialLieModule R PUnit.{1} R) ≃ₐ[R] Polynomial R :=
  let _ : LieRing (Polynomial R) := LieRing.ofAssociativeRing
  AlgEquiv.ofAlgHom
    (UniversalEnvelopingAlgebra.lift R
      { toFun := fun x ↦ Polynomial.C (TrivialLieModule.equiv R PUnit.{1} R x) * Polynomial.X
        map_add' := fun x y ↦ by simp [add_mul]
        map_smul' := fun r x ↦ by simp [Polynomial.smul_eq_C_mul, mul_assoc]
        map_lie' := fun {x y} ↦ by
          have hxy : ⁅x, y⁆ = 0 := trivial_lie_zero _ _ x y
          rw [hxy, map_zero, Polynomial.C_0, zero_mul, LieRing.of_associative_ring_bracket]
          symm
          rw [sub_eq_zero, mul_comm] })
    (Polynomial.aeval
      (UniversalEnvelopingAlgebra.ι R ((TrivialLieModule.equiv R PUnit.{1} R).symm (1 : R))))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      change Polynomial.C (TrivialLieModule.equiv R PUnit.{1} R
        ((TrivialLieModule.equiv R PUnit.{1} R).symm 1)) * Polynomial.X = Polynomial.X
      simp)
    (by
      let _ : LieRing (UniversalEnvelopingAlgebra R (TrivialLieModule R PUnit.{1} R)) :=
        LieRing.ofAssociativeRing
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
        AlgHom.id_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      change Polynomial.aeval
          (UniversalEnvelopingAlgebra.ι R ((TrivialLieModule.equiv R PUnit.{1} R).symm (1 : R)))
          (Polynomial.C (TrivialLieModule.equiv R PUnit.{1} R x) * Polynomial.X) =
        UniversalEnvelopingAlgebra.ι R x
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, ← map_smul]
      congr 1
      apply (TrivialLieModule.equiv R PUnit.{1} R).injective
      simp)

/-- Evaluation of `abelianOneDimLieAlgEquivPoly R` on a canonical Lie generator. -/
@[grind =]
theorem abelianOneDimLieAlgEquivPoly_ι (R : Type*) [CommRing R]
    (x : TrivialLieModule R PUnit.{1} R) :
    abelianOneDimLieAlgEquivPoly R (UniversalEnvelopingAlgebra.ι R x) =
      Polynomial.C (TrivialLieModule.equiv R PUnit.{1} R x) * Polynomial.X := by
  let _ : LieRing (Polynomial R) := LieRing.ofAssociativeRing
  rw [abelianOneDimLieAlgEquivPoly]
  exact UniversalEnvelopingAlgebra.lift_ι_apply R _ x

/-- Evaluation of the inverse of `abelianOneDimLieAlgEquivPoly R` on `Polynomial.X`. -/
@[simp, grind =]
theorem abelianOneDimLieAlgEquivPoly_symm_X (R : Type*) [CommRing R] :
    (abelianOneDimLieAlgEquivPoly R).symm Polynomial.X =
      UniversalEnvelopingAlgebra.ι R ((TrivialLieModule.equiv R PUnit.{1} R).symm (1 : R)) := by
  rw [AlgEquiv.symm_apply_eq, abelianOneDimLieAlgEquivPoly_ι]
  simp

/-- The fundamental character generator $z \mapsto z$ on the unit circle `Circle` ($U(1)$) in the
commutative $C^*$-algebra `C(Circle, ℂ)`. -/
noncomputable def u1Char : C(Circle, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Unfolding lemma for `u1Char`. -/
theorem u1Char_def : u1Char = ⟨Subtype.val, continuous_subtype_val⟩ := by
  rfl

/-- Pointwise evaluation of `u1Char` on `Circle`. -/
@[simp, grind =]
theorem u1Char_apply (z : Circle) : u1Char z = (z : ℂ) := by
  rfl

/-- Exponential parameterization of `u1Char`: evaluating `u1Char` at `Circle.exp t` yields
$e^{i t}$. -/
@[grind =]
theorem u1Char_exp (t : ℝ) : u1Char (Circle.exp t) = Complex.exp (Complex.I * t) := by
  rw [u1Char_apply, Circle.coe_exp, mul_comm]

/-- Multiplication in the $C^*$-algebra `C(Circle, ℂ)` is commutative. -/
theorem continuousMap_circle_mul_comm (f g : C(Circle, ℂ)) : f * g = g * f :=
  mul_comm f g

/-- The character generator `u1Char` commutes with every element of `C(Circle, ℂ)`. -/
theorem u1Char_mul_comm (f : C(Circle, ℂ)) : u1Char * f = f * u1Char :=
  mul_comm u1Char f

/-- Every antisymmetric $1 \times 1$ matrix $\theta : \mathrm{Fin}\ 1 \to \mathrm{Fin}\ 1 \to R$
over a characteristic-zero integral domain vanishes identically. -/
theorem antisymm_finOne_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (θ : Fin 1 → Fin 1 → R) (hθ : ∀ μ ν, θ ν μ = -θ μ ν) : θ = 0 := by
  funext i j
  fin_cases i
  fin_cases j
  have h0 : θ 0 0 = -θ 0 0 := hθ 0 0
  have hmul : (2 : R) * θ 0 0 = 0 := by
    calc
      (2 : R) * θ 0 0 = θ 0 0 + θ 0 0 := two_mul (θ 0 0)
      _ = θ 0 0 + (-θ 0 0) := congrArg (θ 0 0 + ·) h0
      _ = 0 := add_neg_cancel (θ 0 0)
  exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero

/-- On the 1-dimensional polynomial algebra `MvPolynomial (Fin 1) R` (modeling the commutative
1-dimensional symmetry algebra $\mathfrak{u}(1)$), any Moyal star product with an antisymmetric
parameter $\theta$ reduces to the ordinary commutative polynomial product `f * g`. -/
theorem moyalStarPoly_one_dim_of_antisymm {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (hbar : R) (θ : Fin 1 → Fin 1 → R) (hθ : ∀ μ ν, θ ν μ = -θ μ ν)
    (f g : MvPolynomial (Fin 1) R) :
    moyalStarPoly 1 hbar θ f g = f * g := by
  let _ : CharZero R :=
    ⟨fun m n h ↦ Nat.cast_injective
      ((algebraMap ℚ R).injective (by simpa only [map_natCast] using h))⟩
  rw [antisymm_finOne_eq_zero θ hθ, moyalStarPoly_theta_zero]

/-! ### Polynomial Jackson $q$-Derivative Expansion -/

private lemma binomial_sub_one_eq_qInt_mul_rat (d : ℕ) :
    QAnalogue.qInt (Polynomial.X : Polynomial ℚ) d =
      (d : Polynomial ℚ) +
        ∑ k ∈ Finset.Icc 1 d,
          (Nat.choose d (k + 1) : Polynomial ℚ) * (Polynomial.X - 1) ^ k := by
  rcases d with _ | n
  · simp
  · have hX : (Polynomial.X : Polynomial ℚ) - 1 ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      simp at h0
    apply mul_left_cancel₀ hX
    rw [mul_comm (Polynomial.X - 1), QAnalogue.qInt_mul_sub_one]
    have hbinom :
        (Polynomial.X : Polynomial ℚ) ^ (n + 1) = ((Polynomial.X - 1) + 1) ^ (n + 1) := by
      ring
    rw [hbinom, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, pow_one, Nat.sub_zero, one_pow, mul_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_add]
    have hIcc :
        ∑ k ∈ Finset.Icc 1 (n + 1),
            (Polynomial.X - 1 : Polynomial ℚ) *
              ((Nat.choose (n + 1) (k + 1) : Polynomial ℚ) * (Polynomial.X - 1) ^ k) =
          ∑ k ∈ Finset.range n,
            (Polynomial.X - 1 : Polynomial ℚ) ^ (k + 1 + 1) *
              (Nat.choose (n + 1) (k + 1 + 1) : Polynomial ℚ) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), Nat.cast_zero, zero_mul, mul_zero,
        add_zero]
      refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro j hj
        simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        omega
      · intro j _
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk1 : k - 1 + 1 + 1 = k + 1 := by omega
        rw [hk1]
        ring
    conv_rhs => rw [mul_add, Finset.mul_sum, hIcc]
    ring

private lemma binomial_sub_one_eq_qInt_mul {R : Type*} [CommRing R] [Algebra ℚ R] (q : R)
    (d : ℕ) :
    QAnalogue.qInt q d =
      (d : R) + ∑ k ∈ Finset.Icc 1 d, (Nat.choose d (k + 1) : R) * (q - 1) ^ k := by
  have h := congrArg (Polynomial.aeval q).toRingHom (binomial_sub_one_eq_qInt_mul_rat d)
  rw [QAnalogue.map_qInt] at h
  simpa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sum, map_mul, map_pow,
    map_sub, map_one, map_natCast, Polynomial.aeval_X] using h

private lemma iterPDeriv_same_monomial {R : Type*} [CommRing R] {D : ℕ}
    (m : ℕ) (μ : Fin D) (s : Fin D →₀ ℕ) (c : R) :
    iterPDeriv m (fun _ ↦ μ) (MvPolynomial.monomial s c) =
      (Nat.descFactorial (s μ) m : R) • MvPolynomial.monomial (s - Finsupp.single μ m) c := by
  induction m with
  | zero => simp [iterPDeriv_zero]
  | succ m ih =>
    rw [iterPDeriv_succ, LinearMap.comp_apply, ih, LinearMap.map_smul]
    change (Nat.descFactorial (s μ) m : R) •
        MvPolynomial.pderiv μ (MvPolynomial.monomial (s - Finsupp.single μ m) c) =
      (Nat.descFactorial (s μ) (m + 1) : R) •
        MvPolynomial.monomial (s - Finsupp.single μ (m + 1)) c
    rw [MvPolynomial.pderiv_monomial, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_tsub,
      ← Finsupp.single_add, Nat.descFactorial_succ, Nat.cast_mul, MvPolynomial.smul_monomial,
      MvPolynomial.smul_monomial]
    congr 1
    ring

private lemma coeff_choose_mul_descFactorial {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) :
    algebraMap ℚ R (Nat.factorial (k + 1) : ℚ)⁻¹ * (Nat.descFactorial n (k + 1) : R) =
      (Nat.choose n (k + 1) : R) := by
  have hq :
      (Nat.factorial (k + 1) : ℚ)⁻¹ * (Nat.descFactorial n (k + 1) : ℚ) =
        (Nat.choose n (k + 1) : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))), one_mul]
  have hr := congrArg (algebraMap ℚ R) hq
  simpa [map_mul, map_natCast] using hr

/-- Auxiliary polynomial identity: monomial $q$-derivative expansion in terms of iterated formal
partial derivatives. -/
private lemma mvQDeriv_monomial_eq {R : Type*} [CommRing R] [Algebra ℚ R] {D : ℕ}
    (q : R) (μ : Fin D) (s : Fin D →₀ ℕ) (c : R) (N : ℕ) (hN : s μ ≤ N + 1) :
    QAnalogue.mvQDeriv q μ (MvPolynomial.monomial s c) =
      MvPolynomial.pderiv μ (MvPolynomial.monomial s c) +
        ∑ k ∈ Finset.Icc 1 N,
          (algebraMap ℚ R ((Nat.factorial (k + 1) : ℚ)⁻¹) * (q - 1) ^ k) •
            (MvPolynomial.X μ ^ k *
              iterPDeriv (k + 1) (fun _ ↦ μ) (MvPolynomial.monomial s c)) := by
  have hterm (k : ℕ) :
      (algebraMap ℚ R ((Nat.factorial (k + 1) : ℚ)⁻¹) * (q - 1) ^ k) •
          (MvPolynomial.X μ ^ k *
            iterPDeriv (k + 1) (fun _ ↦ μ) (MvPolynomial.monomial s c)) =
        ((Nat.choose (s μ) (k + 1) : R) * (q - 1) ^ k) •
          MvPolynomial.monomial (s - Finsupp.single μ 1) c := by
    rw [iterPDeriv_same_monomial, mul_smul_comm, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, smul_smul]
    by_cases hlt : s μ < k + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.choose_eq_zero_of_lt hlt]
      simp
    · have hle : k + 1 ≤ s μ := Nat.le_of_not_lt hlt
      have hexp :
          Finsupp.single μ k + (s - Finsupp.single μ (k + 1)) = s - Finsupp.single μ 1 := by
        ext j
        by_cases hj : j = μ
        · subst hj
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [hj]
      rw [hexp]
      congr 1
      rw [mul_right_comm, coeff_choose_mul_descFactorial]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 N, (Nat.choose (s μ) (k + 1) : R) * (q - 1) ^ k =
        ∑ k ∈ Finset.Icc 1 (s μ), (Nat.choose (s μ) (k + 1) : R) * (q - 1) ^ k := by
    rcases le_or_gt (s μ) N with hle | hgt
    · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun k hk hkn ↦ ?_).symm
      simp only [Finset.mem_Icc, not_and, not_le] at hk hkn
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · have hEq : s μ = N + 1 := by omega
      rw [hEq, Finset.sum_Icc_succ_top (Nat.succ_pos N),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (N + 1)), Nat.cast_zero, zero_mul, add_zero]
  rw [hsum_eq, QAnalogue.mvQDeriv_monomial]
  conv_rhs =>
    rw [MvPolynomial.pderiv_monomial, mul_comm c (s μ : R), ← smul_eq_mul (a := (s μ : R)),
      ← MvPolynomial.smul_monomial, ← add_smul, ← binomial_sub_one_eq_qInt_mul q (s μ),
      MvPolynomial.smul_monomial, smul_eq_mul, mul_comm (QAnalogue.qInt q (s μ)) c]

/-- Multivariable polynomial Taylor expansion of `QAnalogue.mvQDeriv`:
for any `f : MvPolynomial (Fin D) R` and `N ≥ f.totalDegree`,
$$D_{q,\mu} f = \partial_\mu f + \sum_{k=1}^N \frac{(q - 1)^k}{(k + 1)!}
X_\mu^k \partial_\mu^{k+1} f.$$ -/
theorem mvQDeriv_eq_pderiv_add_sum {R : Type*} [CommRing R] [Algebra ℚ R] {D : ℕ}
    (q : R) (μ : Fin D) (f : MvPolynomial (Fin D) R) {N : ℕ} (hN : f.totalDegree ≤ N) :
    QAnalogue.mvQDeriv q μ f =
      MvPolynomial.pderiv μ f +
        ∑ k ∈ Finset.Icc 1 N,
          (algebraMap ℚ R ((Nat.factorial (k + 1) : ℚ)⁻¹) * (q - 1) ^ k) •
            (MvPolynomial.X μ ^ k * iterPDeriv (k + 1) (fun _ ↦ μ) f) := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, map_sum]
  have hsum_terms :
      ∑ k ∈ Finset.Icc 1 N,
          (algebraMap ℚ R ((Nat.factorial (k + 1) : ℚ)⁻¹) * (q - 1) ^ k) •
            (MvPolynomial.X μ ^ k *
              iterPDeriv (k + 1) (fun _ ↦ μ)
                (∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s))) =
        ∑ s ∈ f.support,
          ∑ k ∈ Finset.Icc 1 N,
            (algebraMap ℚ R ((Nat.factorial (k + 1) : ℚ)⁻¹) * (q - 1) ^ k) •
              (MvPolynomial.X μ ^ k *
                iterPDeriv (k + 1) (fun _ ↦ μ) (MvPolynomial.monomial s (f.coeff s))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [hsum_terms, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s μ ≤ N + 1 := by
    by_cases hμ : μ ∈ s.support
    · have hle := MvPolynomial.le_totalDegree hs
      have hsingle : s μ ≤ s.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hμ
      omega
    · rw [Finsupp.notMem_support_iff.mp hμ]
      exact Nat.zero_le _
  exact mvQDeriv_monomial_eq q μ s (f.coeff s) N hdeg

/-- Specialization of `QAnalogue.mvQDeriv` at $q = 1$ to the classical partial derivative. -/
theorem mvQDeriv_one_param_eq_pderiv {R : Type*} [CommRing R] {D : ℕ}
    (μ : Fin D) (f : MvPolynomial (Fin D) R) :
    QAnalogue.mvQDeriv (1 : R) μ f = MvPolynomial.pderiv μ f :=
  QAnalogue.mvQDeriv_one_param μ f

/-- Fundamental multivariable $q$-difference law
$(q - 1) X_\mu D_{q,\mu} f = \sigma_{q,\mu}(f) - f$. -/
theorem mvQDeriv_mul_sub_one_mul_X_law {R : Type*} [CommRing R] {D : ℕ}
    (q : R) (μ : Fin D) (f : MvPolynomial (Fin D) R) :
    (MvPolynomial.C (q - 1) * MvPolynomial.X μ) * QAnalogue.mvQDeriv q μ f =
      QAnalogue.mvQScale q μ f - f :=
  QAnalogue.mvQDeriv_mul_sub_one_mul_X q μ f

/-! ### Analytic Jackson $q$-Derivative Series Expansion and Classical Limit -/

private lemma formalMultilinearSeries_apply_eq_coordIterDeriv {D : ℕ}
    {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ} {μ : Fin D}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall (coordSlice f x μ) p (x μ) r) (y : ℝ) (n : ℕ) :
    p n (fun _ ↦ y) = y ^ n / (Nat.factorial n : ℝ) * coordIterDeriv n f x μ := by
  have hfac := hf.factorial_smul y n
  rw [nsmul_eq_mul, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← coordIterDeriv_def] at hfac
  have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hne
  rw [hfac]
  field_simp

private lemma formalMultilinearSeries_apply_succ_succ {D : ℕ}
    {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ} {μ : Fin D}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall (coordSlice f x μ) p (x μ) r) (q : ℝ) (k : ℕ) :
    p (k + 2) (fun _ ↦ (q - 1) * x μ) =
      ((q - 1) * x μ) * jacksonHigherTerm q μ f x (k + 1) := by
  rw [formalMultilinearSeries_apply_eq_coordIterDeriv hf ((q - 1) * x μ) (k + 2),
    jacksonHigherTerm_def, mul_pow]
  ring

/-- Absolute summability of the higher-order Taylor terms in the Jackson $q$-derivative series
inside the analyticity ball `Metric.eball 0 r`. -/
theorem summable_norm_jacksonHigherTerm {D : ℕ} {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    {μ : Fin D} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall (coordSlice f x μ) p (x μ) r) {q : ℝ}
    (hr : (q - 1) * x μ ∈ Metric.eball (0 : ℝ) r) :
    Summable (fun k : ℕ ↦ ‖jacksonHigherTerm q μ f x (k + 1)‖) := by
  by_cases hy : (q - 1) * x μ = 0
  · have hzero : ∀ k : ℕ, ‖jacksonHigherTerm q μ f x (k + 1)‖ = 0 := fun k ↦ by
      rcases mul_eq_zero.mp hy with hq | hx
      · have hq1 : q = 1 := sub_eq_zero.mp hq
        subst hq1
        simp
      · simp [jacksonHigherTerm_def, hx]
    simp_rw [hzero]
    exact summable_zero
  · have hrp : (q - 1) * x μ ∈ Metric.eball (0 : ℝ) p.radius :=
      Metric.eball_subset_eball hf.r_le hr
    have hsum : Summable (fun n : ℕ ↦ ‖p n (fun _ ↦ (q - 1) * x μ)‖) :=
      p.summable_norm_apply hrp
    have hsum2 : Summable (fun k : ℕ ↦ ‖p (k + 2) (fun _ ↦ (q - 1) * x μ)‖) :=
      (summable_nat_add_iff 2).mpr hsum
    have heq :
        (fun k : ℕ ↦ ‖jacksonHigherTerm q μ f x (k + 1)‖) =
          fun k : ℕ ↦ ‖((q - 1) * x μ)⁻¹‖ * ‖p (k + 2) (fun _ ↦ (q - 1) * x μ)‖ := by
      ext k
      rw [formalMultilinearSeries_apply_succ_succ hf q k, ← norm_mul, inv_mul_cancel_left₀ hy]
    rw [heq]
    exact hsum2.mul_left _

/-- Summability of the higher-order Taylor terms in the Jackson $q$-derivative series inside the
analyticity ball `Metric.eball 0 r`. -/
theorem summable_jacksonHigherTerm {D : ℕ} {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    {μ : Fin D} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall (coordSlice f x μ) p (x μ) r) {q : ℝ}
    (hr : (q - 1) * x μ ∈ Metric.eball (0 : ℝ) r) :
    Summable (fun k : ℕ ↦ jacksonHigherTerm q μ f x (k + 1)) :=
  (summable_norm_jacksonHigherTerm hf hr).of_norm

/-- `HasSum` identity for the higher-order Jackson $q$-derivative tail:
$$\sum_{k=1}^\infty \frac{(q - 1)^k}{(k + 1)!} x_\mu^k \partial_\mu^{k+1} f(x) =
D_{q,\mu} f(x) - \partial_\mu f(x).$$ -/
theorem hasSum_jacksonHigherTerm {D : ℕ} {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    {μ : Fin D} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall (coordSlice f x μ) p (x μ) r) {q : ℝ}
    (hr : (q - 1) * x μ ∈ Metric.eball (0 : ℝ) r) :
    HasSum (fun k : ℕ ↦ jacksonHigherTerm q μ f x (k + 1))
      (partialJacksonDeriv q μ f x - coordIterDeriv 1 f x μ) := by
  by_cases hq : q = 1
  · subst hq
    simp [hasSum_zero]
  · by_cases hx : x μ = 0
    · rw [partialJacksonDeriv_at_zero hx, sub_self]
      have hzero : (fun k : ℕ ↦ jacksonHigherTerm q μ f x (k + 1)) = 0 := by
        ext k
        simp [jacksonHigherTerm_def, hx]
      rw [hzero]
      exact hasSum_zero
    · have hy : (q - 1) * x μ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq) hx
      have hfull := hf.hasSum_iteratedFDeriv hr
      have hfull' :
          HasSum (fun n : ℕ ↦ p n (fun _ ↦ (q - 1) * x μ))
            (coordSlice f x μ (x μ + (q - 1) * x μ)) := by
        refine hfull.congr_fun fun n ↦ ?_
        rw [formalMultilinearSeries_apply_eq_coordIterDeriv hf ((q - 1) * x μ) n,
          iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← coordIterDeriv_def]
        ring
      have htail := (hasSum_nat_add_iff' 2).mpr hfull'
      have hscale := htail.mul_left ((q - 1) * x μ)⁻¹
      have hfun :
          (fun k : ℕ ↦ ((q - 1) * x μ)⁻¹ * p (k + 2) (fun _ ↦ (q - 1) * x μ)) =
            fun k : ℕ ↦ jacksonHigherTerm q μ f x (k + 1) := by
        ext k
        rw [formalMultilinearSeries_apply_succ_succ hf q k, inv_mul_cancel_left₀ hy]
      rw [hfun] at hscale
      have hlim :
          ((q - 1) * x μ)⁻¹ *
              (coordSlice f x μ (x μ + (q - 1) * x μ) -
                ∑ i ∈ Finset.range 2, p i (fun _ ↦ (q - 1) * x μ)) =
            partialJacksonDeriv q μ f x - coordIterDeriv 1 f x μ := by
        rw [Finset.sum_range_succ, Finset.sum_range_one,
          formalMultilinearSeries_apply_eq_coordIterDeriv hf _ 0,
          formalMultilinearSeries_apply_eq_coordIterDeriv hf _ 1, coordIterDeriv_zero]
        have hxmul : x μ + (q - 1) * x μ = q * x μ := by ring
        rw [hxmul, coordSlice_apply, partialJacksonDeriv_of_ne_one_of_ne_zero hq hx]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
          Nat.factorial_one]
        field_simp
        ring
      rwa [hlim] at hscale

/-- Analytic series expansion of the partial Jackson $q$-derivative:
$$D_{q,\mu} f(x) = \partial_\mu f(x) + \sum_{k=1}^\infty \frac{(q - 1)^k}{(k + 1)!}
x_\mu^k \partial_\mu^{k+1} f(x).$$ -/
theorem partialJacksonDeriv_eq_jacksonSeriesDeriv {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    {x : Fin D → ℝ} {μ : Fin D} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall (coordSlice f x μ) p (x μ) r) {q : ℝ}
    (hr : (q - 1) * x μ ∈ Metric.eball (0 : ℝ) r) :
    partialJacksonDeriv q μ f x = jacksonSeriesDeriv q μ f x := by
  rw [jacksonSeriesDeriv_def, (hasSum_jacksonHigherTerm hf hr).tsum_eq, add_sub_cancel]

/-- Classical limit $q \to 1$ of the partial Jackson $q$-derivative for any function
differentiable along coordinate `μ` at `x μ`. -/
theorem tendsto_partialJacksonDeriv_one {D : ℕ} {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    {μ : Fin D} (hf : DifferentiableAt ℝ (coordSlice f x μ) (x μ)) :
    Filter.Tendsto (fun q : ℝ ↦ partialJacksonDeriv q μ f x) (nhds 1)
      (nhds (coordIterDeriv 1 f x μ)) := by
  by_cases hx : x μ = 0
  · simp [partialJacksonDeriv_at_zero hx]
  · have hslope :
        Filter.Tendsto (slope (coordSlice f x μ) (x μ)) (nhdsWithin (x μ) {x μ}ᶜ)
          (nhds (coordIterDeriv 1 f x μ)) := by
      rw [coordIterDeriv_one]
      exact hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have hmul :
        Filter.Tendsto (fun q : ℝ ↦ q * x μ) (nhdsWithin 1 {1}ᶜ)
          (nhdsWithin (x μ) {x μ}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun q : ℝ ↦ q * x μ) 1 :=
          continuousAt_id.mul continuousAt_const
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        intro heq
        apply hq
        exact mul_right_cancel₀ hx (by simpa using heq)
    have hcomp := hslope.comp hmul
    have heq :
        (fun q : ℝ ↦ partialJacksonDeriv q μ f x) =ᶠ[nhdsWithin 1 {1}ᶜ]
          (slope (coordSlice f x μ) (x μ) ∘ fun q ↦ q * x μ) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [Function.comp_apply, slope_def_field, coordSlice_apply, coordSlice_apply,
        Function.update_eq_self, partialJacksonDeriv_of_ne_one_of_ne_zero hq hx]
      have hsub : q * x μ - x μ = (q - 1) * x μ := by ring
      rw [hsub]
    have hne :
        Filter.Tendsto (fun q : ℝ ↦ partialJacksonDeriv q μ f x) (nhdsWithin 1 {1}ᶜ)
          (nhds (coordIterDeriv 1 f x μ)) :=
      hcomp.congr' heq.symm
    rw [← partialJacksonDeriv_one μ f x] at hne ⊢
    exact continuousWithinAt_compl_self.mp hne

/-! ### $q$-Deformed Scalar Field Lagrangian Expansion and Classical Limit -/

/-- Classical limit $q \to 1$ of the $q$-deformed massive scalar field Lagrangian. -/
theorem tendsto_qDeformedScalarLagrangian_one {D : ℕ} (η : Fin D → Fin D → ℝ) (m : ℝ)
    {φ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : ∀ μ : Fin D, DifferentiableAt ℝ (coordSlice φ x μ) (x μ)) :
    Filter.Tendsto (fun q : ℝ ↦ qDeformedScalarLagrangian η q m φ x) (nhds 1)
      (nhds (classicalScalarLagrangian η m φ x)) := by
  simp_rw [qDeformedScalarLagrangian_def]
  rw [classicalScalarLagrangian_def]
  refine (tendsto_finsetSum Finset.univ fun μ _ ↦
      tendsto_finsetSum Finset.univ fun ν _ ↦ ?_).sub tendsto_const_nhds
  exact (tendsto_const_nhds.mul (tendsto_partialJacksonDeriv_one (hφ μ))).mul
    (tendsto_partialJacksonDeriv_one (hφ ν))

/-- Series expansion of `qDeformedScalarLagrangian η q m φ x` around
`classicalScalarLagrangian` into linear and quadratic `jacksonHigherTerm` contributions. -/
theorem qDeformedScalarLagrangian_expansion {D : ℕ} (η : Fin D → Fin D → ℝ) (q m : ℝ)
    {φ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : ∀ μ : Fin D, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (coordSlice φ x μ) p (x μ) r ∧ (q - 1) * x μ ∈ Metric.eball 0 r) :
    qDeformedScalarLagrangian η q m φ x =
      classicalScalarLagrangian η m φ x +
        ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν *
            (coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
              (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)) * coordIterDeriv 1 φ x ν) +
        ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν * (∑' l : ℕ, jacksonHigherTerm q μ φ x (l + 1)) *
            (∑' m' : ℕ, jacksonHigherTerm q ν φ x (m' + 1)) := by
  have hderiv : ∀ μ : Fin D,
      partialJacksonDeriv q μ φ x =
        coordIterDeriv 1 φ x μ + ∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1) := by
    intro μ
    rcases hφ μ with ⟨p, r, hp, hr⟩
    rw [partialJacksonDeriv_eq_jacksonSeriesDeriv hp hr, jacksonSeriesDeriv_def]
  rw [qDeformedScalarLagrangian_def, classicalScalarLagrangian_def]
  have hterm (μ ν : Fin D) :
      η μ ν * partialJacksonDeriv q μ φ x * partialJacksonDeriv q ν φ x =
        η μ ν * coordIterDeriv 1 φ x μ * coordIterDeriv 1 φ x ν +
          η μ ν *
            (coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
              (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)) * coordIterDeriv 1 φ x ν) +
          η μ ν * (∑' l : ℕ, jacksonHigherTerm q μ φ x (l + 1)) *
            (∑' m' : ℕ, jacksonHigherTerm q ν φ x (m' + 1)) := by
    rw [hderiv μ, hderiv ν]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- Double-series (`ℕ × ℕ`) Cauchy-product form of `qDeformedScalarLagrangian_expansion` using
absolute summability of `jacksonHigherTerm`. -/
theorem qDeformedScalarLagrangian_expansion_tsum_prod {D : ℕ} (η : Fin D → Fin D → ℝ)
    (q m : ℝ) {φ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : ∀ μ : Fin D, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (coordSlice φ x μ) p (x μ) r ∧ (q - 1) * x μ ∈ Metric.eball 0 r) :
    qDeformedScalarLagrangian η q m φ x =
      classicalScalarLagrangian η m φ x +
        ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν *
            (coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
              (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)) * coordIterDeriv 1 φ x ν) +
        ∑ μ : Fin D, ∑ ν : Fin D,
          ∑' p : ℕ × ℕ,
            η μ ν * (jacksonHigherTerm q μ φ x (p.1 + 1) *
              jacksonHigherTerm q ν φ x (p.2 + 1)) := by
  rw [qDeformedScalarLagrangian_expansion η q m hφ]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rcases hφ μ with ⟨pμ, rμ, hpμ, hrμ⟩
  rcases hφ ν with ⟨pν, rν, hpν, hrν⟩
  have hprod :=
    tsum_mul_tsum_of_summable_norm (summable_norm_jacksonHigherTerm hpμ hrμ)
      (summable_norm_jacksonHigherTerm hpν hrν)
  rw [mul_assoc, hprod, tsum_mul_left]

/-- Double-series `HasSum` theorem for the product of two higher-order Jackson $q$-derivative
tails on `ℕ × ℕ`. -/
theorem hasSum_jacksonHigherTerm_prod {D : ℕ} {f : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    {μ ν : Fin D} {pμ pν : FormalMultilinearSeries ℝ ℝ ℝ} {rμ rν : ℝ≥0∞}
    (hfμ : HasFPowerSeriesOnBall (coordSlice f x μ) pμ (x μ) rμ)
    (hfν : HasFPowerSeriesOnBall (coordSlice f x ν) pν (x ν) rν)
    {q : ℝ} (hrμ : (q - 1) * x μ ∈ Metric.eball (0 : ℝ) rμ)
    (hrν : (q - 1) * x ν ∈ Metric.eball (0 : ℝ) rν) :
    HasSum
      (fun p : ℕ × ℕ ↦
        jacksonHigherTerm q μ f x (p.1 + 1) * jacksonHigherTerm q ν f x (p.2 + 1))
      ((partialJacksonDeriv q μ f x - coordIterDeriv 1 f x μ) *
        (partialJacksonDeriv q ν f x - coordIterDeriv 1 f x ν)) := by
  have hsum := summable_mul_of_summable_norm (summable_norm_jacksonHigherTerm hfμ hrμ)
    (summable_norm_jacksonHigherTerm hfν hrν)
  rw [← (hasSum_jacksonHigherTerm hfμ hrμ).tsum_eq,
    ← (hasSum_jacksonHigherTerm hfν hrν).tsum_eq,
    tsum_mul_tsum_of_summable_norm (summable_norm_jacksonHigherTerm hfμ hrμ)
      (summable_norm_jacksonHigherTerm hfν hrν)]
  exact hsum.hasSum

/-- Symmetric-metric specialization of `qDeformedScalarLagrangian_expansion`, combining the two
linear cross terms with factor `2`. -/
theorem qDeformedScalarLagrangian_expansion_of_symmetric {D : ℕ} (η : Fin D → Fin D → ℝ)
    (hη : ∀ μ ν : Fin D, η μ ν = η ν μ) (q m : ℝ) {φ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : ∀ μ : Fin D, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (coordSlice φ x μ) p (x μ) r ∧ (q - 1) * x μ ∈ Metric.eball 0 r) :
    qDeformedScalarLagrangian η q m φ x =
      classicalScalarLagrangian η m φ x +
        2 * ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν * coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
        ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν * (∑' l : ℕ, jacksonHigherTerm q μ φ x (l + 1)) *
            (∑' m' : ℕ, jacksonHigherTerm q ν φ x (m' + 1)) := by
  rw [qDeformedScalarLagrangian_expansion η q m hφ]
  have hlin :
      ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν *
            (coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
              (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)) * coordIterDeriv 1 φ x ν) =
        2 * ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν * coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) := by
    have hsplit :
        ∀ μ ν : Fin D,
          η μ ν *
            (coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
              (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)) * coordIterDeriv 1 φ x ν) =
          η μ ν * coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) +
            η ν μ * coordIterDeriv 1 φ x ν * (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)) := by
      intro μ ν
      rw [hη ν μ]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun μ ν ↦ η ν μ * coordIterDeriv 1 φ x ν *
        (∑' k : ℕ, jacksonHigherTerm q μ φ x (k + 1)))]
    ring
  rw [hlin]

/-- Diagonal-metric specialization of `qDeformedScalarLagrangian_expansion` matching the corrected
form of Section 4 (`main.tex:157-158`), with explicit `x μ ^ (p.1 + 1) * x μ ^ (p.2 + 1)`
factors in the quadratic double series. -/
theorem qDeformedScalarLagrangian_expansion_of_diag {D : ℕ} (η : Fin D → Fin D → ℝ)
    (hη : ∀ μ ν : Fin D, μ ≠ ν → η μ ν = 0) (q m : ℝ) {φ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : ∀ μ : Fin D, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (coordSlice φ x μ) p (x μ) r ∧ (q - 1) * x μ ∈ Metric.eball 0 r) :
    qDeformedScalarLagrangian η q m φ x =
      classicalScalarLagrangian η m φ x +
        2 * ∑ μ : Fin D,
          η μ μ * coordIterDeriv 1 φ x μ *
            (∑' k : ℕ, (q - 1) ^ (k + 1) / (Nat.factorial (k + 2) : ℝ) *
              x μ ^ (k + 1) * coordIterDeriv (k + 2) φ x μ) +
        ∑ μ : Fin D,
          ∑' p : ℕ × ℕ,
            η μ μ * ((q - 1) ^ (p.1 + p.2 + 2) /
              ((Nat.factorial (p.1 + 2) : ℝ) * (Nat.factorial (p.2 + 2) : ℝ)) *
              coordIterDeriv (p.1 + 2) φ x μ * x μ ^ (p.1 + 1) * x μ ^ (p.2 + 1) *
              coordIterDeriv (p.2 + 2) φ x μ) := by
  have hsym : ∀ μ ν : Fin D, η μ ν = η ν μ := fun μ ν ↦ by
    by_cases h : μ = ν
    · subst h
      rfl
    · rw [hη μ ν h, hη ν μ (Ne.symm h)]
  rw [qDeformedScalarLagrangian_expansion_of_symmetric η hsym q m hφ]
  have hlin_diag :
      ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν * coordIterDeriv 1 φ x μ * (∑' k : ℕ, jacksonHigherTerm q ν φ x (k + 1)) =
        ∑ μ : Fin D,
          η μ μ * coordIterDeriv 1 φ x μ *
            (∑' k : ℕ, (q - 1) ^ (k + 1) / (Nat.factorial (k + 2) : ℝ) *
              x μ ^ (k + 1) * coordIterDeriv (k + 2) φ x μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_eq_single μ]
    · simp [jacksonHigherTerm_def]
    · intro ν _ hν
      simp [hη μ ν hν.symm]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  have hquad_diag :
      ∑ μ : Fin D, ∑ ν : Fin D,
          η μ ν * (∑' l : ℕ, jacksonHigherTerm q μ φ x (l + 1)) *
            (∑' m' : ℕ, jacksonHigherTerm q ν φ x (m' + 1)) =
        ∑ μ : Fin D,
          ∑' p : ℕ × ℕ,
            η μ μ * ((q - 1) ^ (p.1 + p.2 + 2) /
              ((Nat.factorial (p.1 + 2) : ℝ) * (Nat.factorial (p.2 + 2) : ℝ)) *
              coordIterDeriv (p.1 + 2) φ x μ * x μ ^ (p.1 + 1) * x μ ^ (p.2 + 1) *
              coordIterDeriv (p.2 + 2) φ x μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_eq_single μ]
    · rcases hφ μ with ⟨pμ, rμ, hpμ, hrμ⟩
      have hprod :=
        tsum_mul_tsum_of_summable_norm (summable_norm_jacksonHigherTerm hpμ hrμ)
          (summable_norm_jacksonHigherTerm hpμ hrμ)
      have htsum := (summable_mul_of_summable_norm (summable_norm_jacksonHigherTerm hpμ hrμ)
        (summable_norm_jacksonHigherTerm hpμ hrμ)).tsum_mul_left (η μ μ)
      rw [mul_assoc, hprod, ← htsum]
      refine tsum_congr fun p ↦ ?_
      simp only [jacksonHigherTerm_def]
      rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by omega, pow_add]
      ring
    · intro ν _ hν
      simp [hη μ ν hν.symm]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  rw [hlin_diag, hquad_diag]

/-! ### Nonlocality and Section 4 Source Discrepancy -/

/-- For the exponential field $\phi(y) = e^{y_\mu}$, every higher-order Jackson series term at
$q \ne 1$ and $x_\mu \ne 0$ is nonzero, witnessing infinite higher-derivative nonlocality. -/
theorem jacksonHigherTerm_exp_ne_zero {D : ℕ} {q : ℝ} (hq : q ≠ 1) {μ : Fin D}
    {x : Fin D → ℝ} (hx : x μ ≠ 0) (k : ℕ) :
    jacksonHigherTerm q μ (fun y : Fin D → ℝ ↦ Real.exp (y μ)) x k ≠ 0 := by
  have hslice :
      coordSlice (fun y : Fin D → ℝ ↦ Real.exp (y μ)) x μ = fun t ↦ Real.exp (1 * t) := by
    ext t
    simp [coordSlice_apply]
  rw [jacksonHigherTerm_def, coordIterDeriv_def, hslice, iteratedDeriv_exp_const_mul]
  simp only [one_pow, one_mul]
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hq))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (pow_ne_zero _ hx)) (Real.exp_ne_zero _)

/-- For any multivariable polynomial field $\phi(y) = p(y)$ with `p.totalDegree < k + 1`, the
`k`-th Jackson higher-order term vanishes identically. -/
theorem jacksonHigherTerm_poly_eq_zero {D : ℕ} (q : ℝ) (μ : Fin D) (x : Fin D → ℝ)
    (p : MvPolynomial (Fin D) ℝ) {k : ℕ} (hp : p.totalDegree < k + 1) :
    jacksonHigherTerm q μ (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x k = 0 := by
  classical
  let qPoly : Polynomial ℝ :=
    MvPolynomial.eval₂ Polynomial.C (fun i ↦ if i = μ then Polynomial.X else Polynomial.C (x i)) p
  have hslice :
      coordSlice (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x μ = fun t ↦ qPoly.eval t := by
    ext t
    rw [coordSlice_apply]
    change MvPolynomial.eval (Function.update x μ t) p = (Polynomial.evalRingHom t) qPoly
    dsimp only [qPoly]
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext r
      simp
    have hvar :
        (fun i ↦ (Polynomial.evalRingHom t)
          (if i = μ then Polynomial.X else Polynomial.C (x i))) = Function.update x μ t := by
      ext i
      by_cases hi : i = μ
      · subst hi
        simp
      · simp [hi]
    rw [hcomp, hvar]
    rfl
  have hdeg : qPoly.natDegree ≤ p.totalDegree := by
    dsimp only [qPoly]
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [MvPolynomial.eval₂_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [MvPolynomial.eval₂_monomial]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ i ∈ s.support, ((if i = μ then Polynomial.X else Polynomial.C (x i)) ^ s i).natDegree
          ≤ ∑ i ∈ s.support, s i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = μ
        · simp [hi]
        · rw [ite_eq_right hi, ← Polynomial.C_pow, Polynomial.natDegree_C]
          exact Nat.zero_le _
      _ = s.sum (fun _ e ↦ e) := rfl
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  have hderiv : coordIterDeriv (k + 1) (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x μ = 0 := by
    rw [coordIterDeriv_def, hslice, Polynomial.iteratedDeriv,
      Polynomial.iterate_derivative_eq_zero (Nat.lt_of_le_of_lt hdeg hp)]
    simp
  rw [jacksonHigherTerm_def, hderiv, mul_zero]

/-- Literal transcription of the second higher-order sum in Section 4 (`main.tex:158`),
retaining the unbound exponent `k` on $x_\mu^k$ and index `l + 1` on $x^{\mu l}$. -/
noncomputable def erroneousLagrangianSecondTerm {D : ℕ} (η : Fin D → Fin D → ℝ) (q : ℝ)
    (k : ℕ) (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) : ℝ :=
  ∑ μ : Fin D, ∑' l : ℕ, ∑' m' : ℕ,
    (q - 1) ^ (l + m' + 2) / ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
      coordIterDeriv (l + 2) φ x μ * (η μ μ * x μ) ^ k * x μ ^ (l + 1) *
      coordIterDeriv (m' + 2) φ x μ

/-- Unfolding lemma for `erroneousLagrangianSecondTerm`. -/
theorem erroneousLagrangianSecondTerm_def {D : ℕ} (η : Fin D → Fin D → ℝ) (q : ℝ)
    (k : ℕ) (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    erroneousLagrangianSecondTerm η q k φ x =
      ∑ μ : Fin D, ∑' l : ℕ, ∑' m' : ℕ,
        (q - 1) ^ (l + m' + 2) / ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
          coordIterDeriv (l + 2) φ x μ * (η μ μ * x μ) ^ k * x μ ^ (l + 1) *
          coordIterDeriv (m' + 2) φ x μ := by
  rfl

/-- Concrete 2D Minkowski counterexample (`D = 2`, $\eta = \mathrm{diag}(1, -1)$,
$\phi(y) = y_0^2 + y_1^2$, $q = 2$, $x = (1, 2)$, $k = 0$) showing that
`erroneousLagrangianSecondTerm` (`= 3`) differs from the actual quadratic correction (`= -3`) in
`qDeformedScalarLagrangian`. -/
theorem erroneousLagrangianSecondTerm_ne_quadratic_minkowski :
    let η : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, -1]]
    let φ : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
    let x : Fin 2 → ℝ := ![1, 2]
    erroneousLagrangianSecondTerm η 2 0 φ x ≠
      ∑ μ : Fin 2, ∑ ν : Fin 2,
        η μ ν * (∑' l : ℕ, jacksonHigherTerm 2 μ φ x (l + 1)) *
          (∑' m' : ℕ, jacksonHigherTerm 2 ν φ x (m' + 1)) := by
  intro η φ x
  have hpoly : ∀ μ : Fin 2, ∃ c : ℝ,
      coordSlice φ x μ = fun t ↦ (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).eval t := by
    intro μ
    fin_cases μ
    · refine ⟨x 1 ^ 2, ?_⟩
      ext t
      simp [φ, coordSlice_apply]
    · refine ⟨x 0 ^ 2, ?_⟩
      ext t
      simp [φ, coordSlice_apply, add_comm]
  have hderiv2 : ∀ μ : Fin 2, coordIterDeriv 2 φ x μ = 2 := by
    intro μ
    rcases hpoly μ with ⟨c, hc⟩
    rw [coordIterDeriv_def, hc, Polynomial.iteratedDeriv]
    simp [Function.iterate_succ_apply']
    ring
  have hderiv_ge3 : ∀ μ : Fin 2, ∀ n : ℕ, coordIterDeriv (n + 3) φ x μ = 0 := by
    intro μ n
    rcases hpoly μ with ⟨c, hc⟩
    have hdeg : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).natDegree < n + 3 := by
      have hle : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp
      omega
    rw [coordIterDeriv_def, hc, Polynomial.iteratedDeriv,
      Polynomial.iterate_derivative_eq_zero hdeg]
    simp
  have hjac : ∀ μ : Fin 2, (∑' n : ℕ, jacksonHigherTerm 2 μ φ x (n + 1)) = x μ := by
    intro μ
    rw [tsum_eq_single 0]
    · simp only [jacksonHigherTerm_def, zero_add, pow_one, hderiv2 μ]
      norm_num
      ring
    · intro n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [jacksonHigherTerm_def, hderiv_ge3 μ j]
  have herr_single : ∀ μ : Fin 2,
      (∑' l : ℕ, ∑' m' : ℕ,
        ((2 : ℝ) - 1) ^ (l + m' + 2) /
            ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
          coordIterDeriv (l + 2) φ x μ * (η μ μ * x μ) ^ 0 * x μ ^ (l + 1) *
          coordIterDeriv (m' + 2) φ x μ) = x μ := by
    intro μ
    rw [tsum_eq_single 0]
    · rw [tsum_eq_single 0]
      · simp only [zero_add, pow_zero, pow_one, mul_one, hderiv2 μ]
        norm_num
        ring
      · intro m' hm'
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'
        simp [hderiv_ge3 μ j]
    · intro l hl
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      simp [hderiv_ge3 μ j]
  rw [erroneousLagrangianSecondTerm_def]
  simp_rw [herr_single, hjac]
  simp [η, x, Fin.sum_univ_two]
  norm_num

/-- Strengthened counterexample to Section 4 (`main.tex:158`): for the 2D Minkowski metric
$\eta = \mathrm{diag}(1, -1)$, cubic field $\phi(y) = y_0^3$, $q = 2$, and $x = (2, 0)$,
no choice of the unbound exponent $k \in \mathbb{N}$ makes `erroneousLagrangianSecondTerm`
(`= 112 * 2^k`) match the exact quadratic correction (`= 256`). -/
theorem not_exists_k_erroneousLagrangianSecondTerm_eq :
    let η : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, -1]]
    let φ : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 ^ 3
    let x : Fin 2 → ℝ := ![2, 0]
    ¬ ∃ k : ℕ, erroneousLagrangianSecondTerm η 2 k φ x =
      ∑ μ : Fin 2, ∑ ν : Fin 2,
        η μ ν * (∑' l : ℕ, jacksonHigherTerm 2 μ φ x (l + 1)) *
          (∑' m' : ℕ, jacksonHigherTerm 2 ν φ x (m' + 1)) := by
  intro η φ x ⟨k, hk⟩
  have hslice0 : coordSlice φ x 0 = fun t ↦ (Polynomial.X ^ 3 : Polynomial ℝ).eval t := by
    ext t; simp [φ, coordSlice_apply]
  have hslice1 : coordSlice φ x 1 = fun t ↦ (Polynomial.C (8 : ℝ) : Polynomial ℝ).eval t := by
    ext t; simp [φ, x, coordSlice_apply]; norm_num
  have hd0_2 : coordIterDeriv 2 φ x 0 = 12 := by
    rw [coordIterDeriv_def, hslice0, Polynomial.iteratedDeriv]
    simp [x, Function.iterate_succ_apply']; norm_num
  have hd0_3 : coordIterDeriv 3 φ x 0 = 6 := by
    rw [coordIterDeriv_def, hslice0, Polynomial.iteratedDeriv]
    simp [x, Function.iterate_succ_apply']; norm_num
  have hd0_ge4 : ∀ n : ℕ, coordIterDeriv (n + 4) φ x 0 = 0 := fun n ↦ by
    have hdeg : (Polynomial.X ^ 3 : Polynomial ℝ).natDegree < n + 4 := by simp
    rw [coordIterDeriv_def, hslice0, Polynomial.iteratedDeriv,
      Polynomial.iterate_derivative_eq_zero hdeg]
    simp
  have hd1_ge2 : ∀ n : ℕ, coordIterDeriv (n + 2) φ x 1 = 0 := fun n ↦ by
    have hdeg : (Polynomial.C (8 : ℝ) : Polynomial ℝ).natDegree < n + 2 := by simp
    rw [coordIterDeriv_def, hslice1, Polynomial.iteratedDeriv,
      Polynomial.iterate_derivative_eq_zero hdeg]
    simp
  have hjac0 : (∑' n : ℕ, jacksonHigherTerm 2 0 φ x (n + 1)) = 16 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide), jacksonHigherTerm_def,
        zero_add, Nat.reduceAdd, hd0_2, hd0_3, x, Matrix.cons_val_zero]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hge : 2 ≤ n := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [jacksonHigherTerm_def, show 2 + j + 1 + 1 = j + 4 by omega, hd0_ge4 j, mul_zero]
  have hjac1 : (∑' n : ℕ, jacksonHigherTerm 2 1 φ x (n + 1)) = 0 := by
    simp [jacksonHigherTerm_def, hd1_ge2]
  have herr1 : (∑' l : ℕ, ∑' m' : ℕ,
      ((2 : ℝ) - 1) ^ (l + m' + 2) /
          ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
        coordIterDeriv (l + 2) φ x 1 * (η 1 1 * x 1) ^ k * x 1 ^ (l + 1) *
        coordIterDeriv (m' + 2) φ x 1) = 0 := by
    simp [hd1_ge2]
  have herr0 : (∑' l : ℕ, ∑' m' : ℕ,
      ((2 : ℝ) - 1) ^ (l + m' + 2) /
          ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
        coordIterDeriv (l + 2) φ x 0 * (η 0 0 * x 0) ^ k * x 0 ^ (l + 1) *
        coordIterDeriv (m' + 2) φ x 0) = 112 * (2 : ℝ) ^ k := by
    have hinner : ∀ l : ℕ,
        (∑' m' : ℕ,
          ((2 : ℝ) - 1) ^ (l + m' + 2) /
              ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
            coordIterDeriv (l + 2) φ x 0 * (η 0 0 * x 0) ^ k * x 0 ^ (l + 1) *
            coordIterDeriv (m' + 2) φ x 0) =
          ∑ m' ∈ ({0, 1} : Finset ℕ),
            ((2 : ℝ) - 1) ^ (l + m' + 2) /
                ((Nat.factorial (l + 2) : ℝ) * (Nat.factorial (m' + 2) : ℝ)) *
              coordIterDeriv (l + 2) φ x 0 * (η 0 0 * x 0) ^ k * x 0 ^ (l + 1) *
              coordIterDeriv (m' + 2) φ x 0 := fun l ↦ by
      refine tsum_eq_sum fun m' hm' ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m' by omega)
      rw [show 2 + j + 2 = j + 4 by omega, hd0_ge4 j, mul_zero]
    simp_rw [hinner]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide), zero_add, Nat.reduceAdd,
        hd0_2, hd0_3, η, x, Matrix.cons_val_zero, one_mul]
      norm_num
      ring
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ l by omega)
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      rw [show 2 + j + 2 = j + 4 by omega, hd0_ge4 j]
      ring
  rw [erroneousLagrangianSecondTerm_def, Fin.sum_univ_two, herr0, herr1, add_zero] at hk
  simp only [Fin.sum_univ_two, hjac0, hjac1, η, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
  have hk' : (112 : ℝ) * (2 : ℝ) ^ k = 256 := by linarith
  rcases k with _ | _ | k
  · norm_num at hk'
  · norm_num at hk'
  · have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_add]
      linarith
    linarith

end Papers.arxiv_2301_03108

end

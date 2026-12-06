module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HochschildCohomology.SeparableVanishing
public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2304_08918.Derivations

import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# $(\sigma,\tau)$-Hochschild cohomology

This file formalizes Section 3 of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918).

## Sign convention note

The bimodule Hochschild coboundary `TauCeti.hochschildBimoduleCoboundary` in degree `0` sends
`m` to `a ↦ σ a • m - op (τ a) • m`, which differs from the paper's
`(δ₀ m)(a) = m · τ(a) - σ(a) · m` only by a global sign `-1`. Consequently `ker δ₀` and
`range δ₀` coincide identically with those in the paper, and in all degrees `n ≥ 1` the
coboundary agrees sign-for-sign. The explicit linear equivalences `sigmaTauCohomologyZeroEquiv`
and `sigmaTauCohomologyOneEquiv` record the resulting identifications in degrees `0` and `1`.

## Main declarations

* `SigmaTauCohomology`: the $n$-th $(\sigma,\tau)$-Hochschild cohomology group
  $H^n_{(\sigma,\tau)}(A, M) = H^n(A, M_{(\sigma,\tau)})$.
* `sigmaTauCenterSubmodule`, `sigmaTauCohomologyZeroEquiv`, `sigmaTauCohomologyOneEquiv`,
  `subsingleton_sigmaTauCohomology_one_iff`: low-degree identifications in degrees `0` and `1`.
* `subsingleton_sigmaTauCohomology_zero_of_regular`,
  `subsingleton_polynomial_sigmaTauCohomology_zero`: vanishing of $H^0_{(\sigma,\tau)}(A, A)$ for
  regular pairs on commutative algebras (Proposition 3.1 and polynomial application).
* `subsingleton_sigmaTauCohomology_one_of_stronglyRegular`,
  `subsingleton_sigmaTauCohomology_one_both_of_stronglyRegular`,
  `subsingleton_sigmaTauCohomology_one_comm_of_stronglyRegular`,
  `prop32_counterexample`: vanishing of $H^1_{(\sigma,\tau)}(A, M)$ for strongly regular pairs
  with symmetric derivations (Proposition 3.2), the sharp two-sided statement, commutative
  corollary, and a counterexample showing symmetry of $(\tau,\sigma)$-derivations is needed for
  the swapped group $H^1_{(\tau,\sigma)}(A, M)$.
* `polynomialSigmaTauDerivationEquiv`, `polynomialSigmaTauCohomologyOneEquiv`: computation
  $H^1_{(\sigma,\tau)}(K[x]) \simeq K[x] / \langle \tau(x) - \sigma(x) \rangle$ (Proposition 3.3).
* `polynomialDilationSigmaTauCohomologyOneEquiv`, `jacksonDerivation_not_isInner`,
  `jacksonDerivation_cohomologyClass_ne_zero`: one-dimensional cohomology for the $q$-dilation
  endomorphism (Proposition 3.4) and outerness of the Jackson derivative (Corollary 3.5).
* `matrixSigmaTauCohomologyZeroEquiv`, `matrixComplexSigmaTauCohomologyZeroEquiv`:
  Skolem–Noether description $H^0_{(\sigma,\tau)}(M_N(\mathbb{C})) \simeq \mathbb{C}$
  (Proposition 3.6).
* `subsingleton_matrix_sigmaTauCohomology`, `subsingleton_matrixComplex_sigmaTauCohomology`,
  `matrix_sigmaTauDerivation_isInner`: vanishing of $H^n_{(\sigma,\tau)}(M_N(\mathbb{C}), M)$ for
  $n \ge 1$ and innerness of all $(\sigma,\tau)$-derivations on matrix algebras (Proposition 3.7).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MulOpposite

namespace Papers.arxiv_2304_08918

universe u v w

/-! ### Section 3.2: $(\sigma,\tau)$-Hochschild cohomology and low-degree bridges -/

section DefinitionAndLowDegree

/-- The $n$-th $(\sigma,\tau)$-Hochschild cohomology group
$H^n_{(\sigma,\tau)}(A, M) := H^n(A, M_{(\sigma,\tau)})$. -/
noncomputable abbrev SigmaTauCohomology (K A M : Type*) [CommRing K] [Semiring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (σ τ : A →ₐ[K] A) (n : ℕ) :=
  HochschildCohomology.hochschildBimoduleCohomology K A (TwistedBimodule σ τ M) n

section CenterSubmodule
variable {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [AddCommMonoid M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]

omit [Module Aᵐᵒᵖ M] [IsScalarTower K Aᵐᵒᵖ M] in
private theorem smul_comm_ground_left_aux (r : K) (a : A) (m : M) :
    r • (a • m) = a • (r • m) := by
  calc r • (a • m)
      = (r • a) • m := (smul_assoc r a m).symm
    _ = (algebraMap K A r * a) • m := by rw [Algebra.smul_def]
    _ = (a * algebraMap K A r) • m := by rw [Algebra.commutes]
    _ = a • (algebraMap K A r • m) := mul_smul _ _ _
    _ = a • (r • m) := by rw [algebraMap_smul]

omit [Module A M] [IsScalarTower K A M] in
private theorem smul_comm_ground_right_aux (r : K) (a : Aᵐᵒᵖ) (m : M) :
    r • (a • m) = a • (r • m) := by
  calc r • (a • m)
      = (r • a) • m := (smul_assoc r a m).symm
    _ = (algebraMap K Aᵐᵒᵖ r * a) • m := by rw [Algebra.smul_def]
    _ = (a * algebraMap K Aᵐᵒᵖ r) • m := by rw [Algebra.commutes]
    _ = a • (algebraMap K Aᵐᵒᵖ r • m) := mul_smul _ _ _
    _ = a • (r • m) := by rw [algebraMap_smul]

/-- The $(\sigma,\tau)$-center submodule
$\{m \in M \mid \forall a \in A,\ m \tau(a) = \sigma(a) m\}$. -/
def sigmaTauCenterSubmodule (σ τ : A →ₐ[K] A) : Submodule K M where
  carrier := {m : M | ∀ a : A, op (τ a) • m = σ a • m}
  zero_mem' a := by simp
  add_mem' {x y} hx hy a := by
    simp only [smul_add, hx a, hy a]
  smul_mem' r {m} hm a := by
    rw [← smul_comm_ground_right_aux, ← smul_comm_ground_left_aux, hm a]

/-- Membership in `sigmaTauCenterSubmodule` characterizes elements satisfying
`op (τ a) • m = σ a • m` for all `a : A`. -/
@[simp]
theorem mem_sigmaTauCenterSubmodule_iff {σ τ : A →ₐ[K] A} {m : M} :
    m ∈ sigmaTauCenterSubmodule (K := K) (A := A) (M := M) σ τ ↔
      ∀ a : A, op (τ a) • m = σ a • m := Iff.rfl

end CenterSubmodule

section LowDegreeEquivs
variable {K A M : Type*} [CommRing K] [Semiring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

private def twistedCenterEquiv (σ τ : A →ₐ[K] A) :
    HochschildCohomology.hochschildBimoduleCenter K A (TwistedBimodule σ τ M) ≃ₗ[K]
      sigmaTauCenterSubmodule (K := K) (A := A) (M := M) σ τ where
  toFun x := ⟨x.1.toM, fun a ↦ by
    have hx :=
      (HochschildCohomology.mem_hochschildBimoduleCenter_iff (R := K) (A := A)).1 x.2 a
    have hto := congrArg TwistedBimodule.toM hx
    simpa only [TwistedBimodule.toM_smul_left, TwistedBimodule.toM_smul_right, unop_op] using
      hto.symm⟩
  invFun m := ⟨TwistedBimodule.of m.1,
    (HochschildCohomology.mem_hochschildBimoduleCenter_iff (R := K) (A := A)).2 fun a ↦ by
      ext
      simpa only [TwistedBimodule.toM_smul_left, TwistedBimodule.toM_smul_right, unop_op,
        TwistedBimodule.toM_of] using (m.2 a).symm⟩
  left_inv x := by ext; rfl
  right_inv m := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Canonical $K$-linear equivalence
$H^0_{(\sigma,\tau)}(A, M) \simeq \{m \in M \mid \forall a \in A,\ m \tau(a) = \sigma(a) m\}$. -/
noncomputable def sigmaTauCohomologyZeroEquiv (σ τ : A →ₐ[K] A) :
    SigmaTauCohomology K A M σ τ 0 ≃ₗ[K]
      sigmaTauCenterSubmodule (K := K) (A := A) (M := M) σ τ :=
  (HochschildCohomology.hochschildBimoduleCohomology.degreeZeroEquiv K A
    (TwistedBimodule σ τ M)).trans (twistedCenterEquiv σ τ)

/-- Evaluating `sigmaTauCohomologyZeroEquiv` on the class of a degree-`0` cocycle. -/
@[simp]
theorem sigmaTauCohomologyZeroEquiv_mk (σ τ : A →ₐ[K] A)
    (z : HochschildCohomology.hochschildBimoduleCocycles K A (TwistedBimodule σ τ M) 0) :
    (sigmaTauCohomologyZeroEquiv σ τ
        (HochschildCohomology.hochschildBimoduleCohomology.mk
          K A (TwistedBimodule σ τ M) 0 z) : M) =
      ((z : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ A) (TwistedBimodule σ τ M)) 0).toM := by
  simp [sigmaTauCohomologyZeroEquiv, twistedCenterEquiv]

/-- Degree-`0` $(\sigma,\tau)$-Hochschild cohomology is subsingleton iff the $(\sigma,\tau)$-center
is trivial. -/
theorem subsingleton_sigmaTauCohomology_zero_iff (σ τ : A →ₐ[K] A) :
    Subsingleton (SigmaTauCohomology K A M σ τ 0) ↔
      ∀ m : M, (∀ a : A, op (τ a) • m = σ a • m) → m = 0 := by
  rw [(sigmaTauCohomologyZeroEquiv (M := M) σ τ).toEquiv.subsingleton_congr,
    subsingleton_iff_forall_eq 0]
  constructor
  · intro h m hm
    exact congrArg Subtype.val (h ⟨m, hm⟩)
  · intro h ⟨m, hm⟩
    ext
    exact h m hm

private def twistedDerivationEquiv (σ τ : A →ₐ[K] A) :
    HochschildCohomology.hochschildBimoduleDerivationSubmodule K A
        (TwistedBimodule σ τ M) ≃ₗ[K]
      SigmaTauDerivation K A M σ τ where
  toFun d :=
    { toLinearMap := (TwistedBimodule.toMLinearEquiv σ τ).toLinearMap.comp d.1
      leibniz' := fun f g ↦ by
        have hd :=
          (HochschildCohomology.mem_hochschildBimoduleDerivationSubmodule_iff
            (R := K) (A := A)).1 d.2 f g
        have hto := congrArg TwistedBimodule.toM hd
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          TwistedBimodule.toMLinearEquiv_apply, TwistedBimodule.toM_add,
          TwistedBimodule.toM_smul_left, TwistedBimodule.toM_smul_right, unop_op] using hto }
  invFun X :=
    ⟨(TwistedBimodule.toMLinearEquiv σ τ).symm.toLinearMap.comp X.toLinearMap,
      (HochschildCohomology.mem_hochschildBimoduleDerivationSubmodule_iff
        (R := K) (A := A)).2 fun f g ↦ by
        ext
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          TwistedBimodule.toMLinearEquiv_symm_apply, TwistedBimodule.toM_of,
          TwistedBimodule.toM_add, TwistedBimodule.toM_smul_left,
          TwistedBimodule.toM_smul_right, unop_op, SigmaTauDerivation.toLinearMap_apply,
          SigmaTauDerivation.leibniz]⟩
  left_inv d := by
    ext a
    simp
  right_inv X := by
    ext a
    simp
  map_add' x y := by
    ext a
    change (TwistedBimodule.toMLinearEquiv σ τ) (x.1 a + y.1 a) =
      (TwistedBimodule.toMLinearEquiv σ τ) (x.1 a) + (TwistedBimodule.toMLinearEquiv σ τ) (y.1 a)
    exact map_add _ _ _
  map_smul' r x := by
    ext a
    change (TwistedBimodule.toMLinearEquiv σ τ) (r • x.1 a) =
      r • (TwistedBimodule.toMLinearEquiv σ τ) (x.1 a)
    exact map_smul _ _ _

private theorem map_twistedDerivationEquiv_inner (σ τ : A →ₐ[K] A) :
    (HochschildCohomology.hochschildBimoduleInnerInDerivationSubmodule K A
        (TwistedBimodule σ τ M)).map (twistedDerivationEquiv σ τ).toLinearMap =
      SigmaTauDerivation.innerSubmodule σ τ := by
  ext X
  rw [Submodule.mem_map, SigmaTauDerivation.mem_innerSubmodule_iff,
    SigmaTauDerivation.isInner_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [HochschildCohomology.mem_hochschildBimoduleInnerInDerivationSubmodule_iff,
      HochschildCohomology.mem_hochschildBimoduleInnerDerivationSubmodule_iff] at hd
    obtain ⟨m, hm⟩ := hd
    refine ⟨-m.toM, SigmaTauDerivation.ext fun a ↦ ?_⟩
    have hto := congrArg TwistedBimodule.toM (hm a)
    simp only [TwistedBimodule.toM_sub, TwistedBimodule.toM_smul_left,
      TwistedBimodule.toM_smul_right, unop_op] at hto
    rw [← SigmaTauDerivation.toLinearMap_apply]
    change (TwistedBimodule.toMLinearEquiv σ τ) (d.1 a) =
      SigmaTauDerivation.innerDerivation σ τ (-m.toM) a
    rw [TwistedBimodule.toMLinearEquiv_apply, hto, SigmaTauDerivation.innerDerivation_apply,
      smul_neg, smul_neg]
    abel
  · rintro ⟨m₀, rfl⟩
    refine ⟨(twistedDerivationEquiv σ τ).symm (SigmaTauDerivation.innerDerivation σ τ m₀), ?_,
      LinearEquiv.apply_symm_apply _ _⟩
    rw [HochschildCohomology.mem_hochschildBimoduleInnerInDerivationSubmodule_iff,
      HochschildCohomology.mem_hochschildBimoduleInnerDerivationSubmodule_iff]
    refine ⟨TwistedBimodule.of (-m₀), fun a ↦ ?_⟩
    ext
    simp only [twistedDerivationEquiv, LinearEquiv.coe_symm_mk, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TwistedBimodule.toMLinearEquiv_symm_apply, TwistedBimodule.toM_of,
      SigmaTauDerivation.toLinearMap_apply, SigmaTauDerivation.innerDerivation_apply,
      TwistedBimodule.toM_sub, TwistedBimodule.toM_smul_left, TwistedBimodule.toM_smul_right,
      unop_op, smul_neg]
    abel

/-- Canonical $K$-linear equivalence
$H^1_{(\sigma,\tau)}(A, M) \simeq
  \mathrm{Der}_{(\sigma,\tau)}(A, M) / \mathrm{Inn}_{(\sigma,\tau)}(A, M)$
identifying degree-`1` $(\sigma,\tau)$-Hochschild cohomology with outer
$(\sigma,\tau)$-derivations. -/
noncomputable def sigmaTauCohomologyOneEquiv (σ τ : A →ₐ[K] A) :
    SigmaTauCohomology K A M σ τ 1 ≃ₗ[K]
      (SigmaTauDerivation K A M σ τ ⧸ SigmaTauDerivation.innerSubmodule σ τ) :=
  let e : (HochschildCohomology.hochschildBimoduleDerivationSubmodule K A
          (TwistedBimodule σ τ M) ⧸
        HochschildCohomology.hochschildBimoduleInnerInDerivationSubmodule K A
          (TwistedBimodule σ τ M)) ≃ₗ[K]
      (SigmaTauDerivation K A M σ τ ⧸ SigmaTauDerivation.innerSubmodule σ τ) :=
    Submodule.Quotient.equiv
      (HochschildCohomology.hochschildBimoduleInnerInDerivationSubmodule K A
        (TwistedBimodule σ τ M))
      (SigmaTauDerivation.innerSubmodule σ τ)
      (twistedDerivationEquiv σ τ)
      (map_twistedDerivationEquiv_inner σ τ)
  (HochschildCohomology.hochschildBimoduleCohomology.degreeOneEquiv K A
    (TwistedBimodule σ τ M)).trans e

/-- The cohomology class of a $(\sigma,\tau)$-derivation `X` vanishes iff `X` is inner. -/
theorem sigmaTauCohomologyOneEquiv_symm_mk_eq_zero_iff (σ τ : A →ₐ[K] A)
    (X : SigmaTauDerivation K A M σ τ) :
    (sigmaTauCohomologyOneEquiv σ τ).symm (Submodule.Quotient.mk X) = 0 ↔ X.IsInner := by
  rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
    SigmaTauDerivation.mem_innerSubmodule_iff]

/-- Degree-`1` $(\sigma,\tau)$-Hochschild cohomology is subsingleton iff every
$(\sigma,\tau)$-derivation is inner. -/
theorem subsingleton_sigmaTauCohomology_one_iff (σ τ : A →ₐ[K] A) :
    Subsingleton (SigmaTauCohomology K A M σ τ 1) ↔
      ∀ X : SigmaTauDerivation K A M σ τ, X.IsInner := by
  rw [(sigmaTauCohomologyOneEquiv (M := M) σ τ).toEquiv.subsingleton_congr,
    subsingleton_iff_forall_eq 0]
  constructor
  · intro h X
    exact (SigmaTauDerivation.mem_innerSubmodule_iff X).1
      ((Submodule.Quotient.mk_eq_zero _).1 (h (Submodule.Quotient.mk X)))
  · intro h q
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((SigmaTauDerivation.mem_innerSubmodule_iff X).2 (h X))

end LowDegreeEquivs

end DefinitionAndLowDegree

/-! ### Proposition 3.1: Vanishing of $H^0_{(\sigma,\tau)}(A, A)$ for regular pairs -/

section Prop31

/-- Proposition 3.1 (`0Hochschild(A)`): for a commutative algebra `A` and a regular pair `(σ, τ)`,
$H^0_{(\sigma,\tau)}(A, A) = 0$. -/
theorem subsingleton_sigmaTauCohomology_zero_of_regular
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {σ τ : A →ₐ[K] A} (hreg : IsRegularPair σ τ) :
    Subsingleton (SigmaTauCohomology K A A σ τ 0) := by
  rw [subsingleton_sigmaTauCohomology_zero_iff]
  intro b hb
  obtain ⟨a₀, ha₀⟩ := (isRegularPair_iff σ τ).1 hreg
  have hmul : b * (τ a₀ - σ a₀) = 0 := by
    have h0 : b * τ a₀ = σ a₀ * b := by
      simpa only [op_smul_eq_mul, smul_eq_mul] using hb a₀
    rw [mul_sub, h0, mul_comm (σ a₀) b, sub_self]
  exact ha₀.right (by simpa only [zero_mul] using hmul)

/-- Polynomial application of Proposition 3.1: over an integral domain `K`, any pair of distinct
$K$-algebra endomorphisms of `Polynomial K` has $H^0_{(\sigma,\tau)}(K[x], K[x]) = 0$. -/
theorem subsingleton_polynomial_sigmaTauCohomology_zero
    {K : Type*} [CommRing K] [IsDomain K]
    {σ τ : Polynomial K →ₐ[K] Polynomial K} (hne : σ ≠ τ) :
    Subsingleton (SigmaTauCohomology K (Polynomial K) (Polynomial K) σ τ 0) :=
  subsingleton_sigmaTauCohomology_zero_of_regular (IsRegularPair.of_ne_of_isDomain hne)

end Prop31

/-! ### Proposition 3.2: Strongly regular pairs and counterexample to unamended swapped half -/

section Prop32

/-- Proposition 3.2 (unconditional $(\sigma,\tau)$ half): if `(σ, τ)` is strongly regular and
every $(\sigma,\tau)$-derivation into `M` is symmetric, then $H^1_{(\sigma,\tau)}(A, M) = 0$. -/
theorem subsingleton_sigmaTauCohomology_one_of_stronglyRegular
    {K A M : Type*} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    {σ τ : A →ₐ[K] A} (hreg : IsStronglyRegularPair σ τ)
    (hsym : ∀ X : SigmaTauDerivation K A M σ τ, X.IsSymmetric) :
    Subsingleton (SigmaTauCohomology K A M σ τ 1) :=
  (subsingleton_sigmaTauCohomology_one_iff σ τ).2 fun X ↦
    isInner_of_stronglyRegular hreg (hsym X)

/-- Sharp two-sided form of Proposition 3.2: if `(σ, τ)` is strongly regular and every
$(\sigma,\tau)$-derivation and every $(\tau,\sigma)$-derivation into `M` is symmetric, then both
$H^1_{(\sigma,\tau)}(A, M) = 0$ and $H^1_{(\tau,\sigma)}(A, M) = 0$. -/
theorem subsingleton_sigmaTauCohomology_one_both_of_stronglyRegular
    {K A M : Type*} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    {σ τ : A →ₐ[K] A} (hreg : IsStronglyRegularPair σ τ)
    (hsym₁ : ∀ X : SigmaTauDerivation K A M σ τ, X.IsSymmetric)
    (hsym₂ : ∀ Y : SigmaTauDerivation K A M τ σ, Y.IsSymmetric) :
    Subsingleton (SigmaTauCohomology K A M σ τ 1) ∧
      Subsingleton (SigmaTauCohomology K A M τ σ 1) :=
  ⟨subsingleton_sigmaTauCohomology_one_of_stronglyRegular hreg hsym₁,
   subsingleton_sigmaTauCohomology_one_of_stronglyRegular hreg.symm hsym₂⟩

/-- Commutative corollary of Proposition 3.2: for a commutative algebra `A` and a strongly regular
pair `(σ, τ)`, both $H^1_{(\sigma,\tau)}(A, A) = 0$ and $H^1_{(\tau,\sigma)}(A, A) = 0$. -/
theorem subsingleton_sigmaTauCohomology_one_comm_of_stronglyRegular
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {σ τ : A →ₐ[K] A} (hreg : IsStronglyRegularPair σ τ) :
    Subsingleton (SigmaTauCohomology K A A σ τ 1) ∧
      Subsingleton (SigmaTauCohomology K A A τ σ 1) :=
  subsingleton_sigmaTauCohomology_one_both_of_stronglyRegular hreg
    isSymmetric_of_commRing isSymmetric_of_commRing

/-! #### Counterexample showing symmetry of $(\tau,\sigma)$-derivations is necessary in Prop. 3.2 -/

/-- The commutative unital associative $\mathbb{Q}$-algebra
$\mathbb{Q} \times \mathbb{Q}[\varepsilon]/(\varepsilon^2)$
used to construct a counterexample to the unamended $H^1_{(\tau,\sigma)}(A, M) = 0$ claim in
Proposition 3.2. -/
abbrev Prop32Alg : Type := ℚ × DualNumber ℚ

/-- The identity endomorphism on `Prop32Alg`. -/
def prop32Sigma : Prop32Alg →ₐ[ℚ] Prop32Alg :=
  AlgHom.id ℚ Prop32Alg

/-- The $\mathbb{Q}$-algebra endomorphism `(c, d) ↦ (d.fst, TrivSqZeroExt.inl c)` on
`Prop32Alg`. -/
def prop32Tau : Prop32Alg →ₐ[ℚ] Prop32Alg where
  toFun x := (x.2.fst, TrivSqZeroExt.inl x.1)
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    ext <;> simp
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  commutes' r := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- Evaluating `prop32Sigma` returns its argument. -/
@[simp]
theorem prop32Sigma_apply (x : Prop32Alg) : prop32Sigma x = x := by rfl

/-- Evaluating `prop32Tau` sends `(c, d)` to `(d.fst, TrivSqZeroExt.inl c)`. -/
@[simp]
theorem prop32Tau_apply (x : Prop32Alg) : prop32Tau x = (x.2.fst, TrivSqZeroExt.inl x.1) := by rfl

/-- Wrapper for the $1$-dimensional $\mathbb{Q}$-vector space endowed with the `Prop32Alg`-bimodule
structure `(c, d) • m = c * m` and `m • (c, d) = d.fst * m`. -/
structure Prop32CounterexampleBimodule where
  of ::
  /-- The underlying rational number. -/
  toRat : ℚ

namespace Prop32CounterexampleBimodule

/-- Extensionality for `Prop32CounterexampleBimodule`. -/
@[ext]
theorem ext {x y : Prop32CounterexampleBimodule} (h : x.toRat = y.toRat) : x = y := by
  cases x
  cases y
  congr

/-- Unwrapping `of q` recovers `q`. -/
@[simp]
theorem toRat_of (q : ℚ) : (of q).toRat = q := rfl

/-- Wrapping `x.toRat` recovers `x`. -/
@[simp]
theorem of_toRat (x : Prop32CounterexampleBimodule) : of x.toRat = x := rfl

instance instZero : Zero Prop32CounterexampleBimodule := ⟨of 0⟩
instance instInhabited : Inhabited Prop32CounterexampleBimodule := ⟨0⟩
instance instAdd : Add Prop32CounterexampleBimodule := ⟨fun x y ↦ of (x.toRat + y.toRat)⟩
instance instNeg : Neg Prop32CounterexampleBimodule := ⟨fun x ↦ of (-x.toRat)⟩
instance instSub : Sub Prop32CounterexampleBimodule := ⟨fun x y ↦ of (x.toRat - y.toRat)⟩

/-- Unwrapping `0` gives `0`. -/
@[simp] theorem toRat_zero : (0 : Prop32CounterexampleBimodule).toRat = 0 := rfl

/-- Unwrapping a sum gives the sum. -/
@[simp] theorem toRat_add (x y : Prop32CounterexampleBimodule) :
    (x + y).toRat = x.toRat + y.toRat := rfl

/-- Unwrapping a negation gives the negation. -/
@[simp] theorem toRat_neg (x : Prop32CounterexampleBimodule) : (-x).toRat = -x.toRat := rfl

/-- Unwrapping a difference gives the difference. -/
@[simp] theorem toRat_sub (x y : Prop32CounterexampleBimodule) :
    (x - y).toRat = x.toRat - y.toRat := rfl

instance instAddCommGroup : AddCommGroup Prop32CounterexampleBimodule where
  add := (· + ·)
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero := 0
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := of (n • x.toRat)
  nsmul_zero _ := by ext; exact AddMonoid.nsmul_zero _
  nsmul_succ _ _ := by ext; exact AddMonoid.nsmul_succ _ _
  add_comm _ _ := by ext; exact add_comm _ _
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul z x := of (z • x.toRat)
  zsmul_zero' _ := by ext; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _

instance instSMulRat : SMul ℚ Prop32CounterexampleBimodule :=
  ⟨fun r x ↦ of (r * x.toRat)⟩

/-- Unwrapping a rational scalar multiple multiplies the underlying rational number. -/
@[simp]
theorem toRat_smul_rat (r : ℚ) (x : Prop32CounterexampleBimodule) :
    (r • x).toRat = r * x.toRat := rfl

instance instModuleRat : Module ℚ Prop32CounterexampleBimodule where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance instSMulLeft : SMul Prop32Alg Prop32CounterexampleBimodule :=
  ⟨fun a x ↦ of (a.1 * x.toRat)⟩

/-- Unwrapping a left `Prop32Alg` action multiplies by the first coordinate. -/
@[simp]
theorem toRat_smul_left (a : Prop32Alg) (x : Prop32CounterexampleBimodule) :
    (a • x).toRat = a.1 * x.toRat := rfl

instance instModuleLeft : Module Prop32Alg Prop32CounterexampleBimodule where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance instSMulRight : SMul Prop32Algᵐᵒᵖ Prop32CounterexampleBimodule :=
  ⟨fun a x ↦ of (a.unop.2.fst * x.toRat)⟩

/-- Unwrapping a right `Prop32Algᵐᵒᵖ` action multiplies by the constant term of the dual-number
coordinate. -/
@[simp]
theorem toRat_smul_right (a : Prop32Algᵐᵒᵖ) (x : Prop32CounterexampleBimodule) :
    (a • x).toRat = a.unop.2.fst * x.toRat := rfl

instance instModuleRight : Module Prop32Algᵐᵒᵖ Prop32CounterexampleBimodule where
  one_smul _ := by ext; simp
  mul_smul a b x := by
    ext
    simp only [toRat_smul_right, unop_mul, Prod.snd_mul, TrivSqZeroExt.fst_mul]
    ring
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance instSMulCommClass :
    SMulCommClass Prop32Alg Prop32Algᵐᵒᵖ Prop32CounterexampleBimodule where
  smul_comm _ _ _ := by
    ext
    simp only [toRat_smul_left, toRat_smul_right]
    ring

instance instIsScalarTowerLeft :
    IsScalarTower ℚ Prop32Alg Prop32CounterexampleBimodule where
  smul_assoc _ _ _ := by
    ext
    simp only [toRat_smul_left, toRat_smul_rat, Prod.smul_fst, smul_eq_mul, mul_assoc]

instance instIsScalarTowerRight :
    IsScalarTower ℚ Prop32Algᵐᵒᵖ Prop32CounterexampleBimodule where
  smul_assoc _ _ _ := by
    ext
    simp only [toRat_smul_right, toRat_smul_rat, unop_smul, Prod.smul_snd,
      TrivSqZeroExt.fst_smul, smul_eq_mul, mul_assoc]

end Prop32CounterexampleBimodule

/-- The pair `(prop32Sigma, prop32Tau)` on `Prop32Alg` is strongly regular,
witnessed by `(1, 0)`. -/
theorem isStronglyRegularPair_prop32 :
    IsStronglyRegularPair prop32Sigma prop32Tau := by
  rw [isStronglyRegularPair_iff]
  refine ⟨(1, 0), ⟨⟨(-1, 1), (-1, 1), ?_, ?_⟩, ?_⟩⟩
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp

private def prop32OuterTauSigmaDerivation :
    SigmaTauDerivation ℚ Prop32Alg Prop32CounterexampleBimodule prop32Tau prop32Sigma where
  toLinearMap :=
    { toFun := fun x ↦ Prop32CounterexampleBimodule.of x.2.snd
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  leibniz' f g := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_mul, TrivSqZeroExt.snd_mul,
      Prop32CounterexampleBimodule.toRat_of, Prop32CounterexampleBimodule.toRat_add,
      Prop32CounterexampleBimodule.toRat_smul_left, Prop32CounterexampleBimodule.toRat_smul_right,
      unop_op, prop32Tau_apply, prop32Sigma_apply, smul_eq_mul, op_smul_eq_mul]
    ring

/-- Compiling counterexample to the unamended `H¹_{(τ,σ)}(A, M) = 0` conclusion in Proposition 3.2:
over the commutative unital $\mathbb{Q}$-algebra `Prop32Alg` and its $1$-dimensional bimodule
`Prop32CounterexampleBimodule`, `(prop32Sigma, prop32Tau)` is strongly regular and every
$(\sigma,\tau)$-derivation is symmetric (in fact zero), yet
$H^1_{(\tau,\sigma)}(\mathrm{Prop32Alg}, \mathrm{Prop32CounterexampleBimodule})$ is nontrivial. -/
theorem prop32_counterexample :
    IsStronglyRegularPair prop32Sigma prop32Tau ∧
      (∀ X : SigmaTauDerivation ℚ Prop32Alg Prop32CounterexampleBimodule
          prop32Sigma prop32Tau, X.IsSymmetric) ∧
      Nontrivial (SigmaTauCohomology ℚ Prop32Alg Prop32CounterexampleBimodule
        prop32Tau prop32Sigma 1) := by
  refine ⟨isStronglyRegularPair_prop32, ?_, ?_⟩
  · intro X
    have hXzero : ∀ x : Prop32Alg, X x = 0 := by
      have h10 : X (1, 0) = 0 := by
        have h := X.leibniz (1, 0) (1, 0)
        have hmul : ((1, 0) : Prop32Alg) * (1, 0) = (1, 0) := by ext <;> simp
        rw [hmul] at h
        have hr := congrArg Prop32CounterexampleBimodule.toRat h
        simp only [Prop32CounterexampleBimodule.toRat_add,
          Prop32CounterexampleBimodule.toRat_smul_left,
          Prop32CounterexampleBimodule.toRat_smul_right, unop_op, prop32Sigma_apply,
          prop32Tau_apply, TrivSqZeroExt.fst_inl, one_mul] at hr
        ext
        rw [Prop32CounterexampleBimodule.toRat_zero]
        linarith
      have h0d : ∀ d : DualNumber ℚ, X (0, d) = 0 := fun d ↦ by
        have h := X.leibniz (0, d) (0, 1)
        have hmul : ((0, d) : Prop32Alg) * (0, 1) = (0, d) := by ext <;> simp
        rw [hmul] at h
        have hr := congrArg Prop32CounterexampleBimodule.toRat h
        simp only [Prop32CounterexampleBimodule.toRat_add,
          Prop32CounterexampleBimodule.toRat_smul_left,
          Prop32CounterexampleBimodule.toRat_smul_right, unop_op, prop32Sigma_apply,
          prop32Tau_apply, TrivSqZeroExt.fst_inl, zero_mul, add_zero] at hr
        ext
        exact hr
      intro ⟨c, d⟩
      have hdecomp : ((c, d) : Prop32Alg) = c • (1, 0) + (0, d) := by ext <;> simp
      rw [hdecomp, map_add, SigmaTauDerivation.map_smul, h10, h0d d, smul_zero, add_zero]
    rw [SigmaTauDerivation.isSymmetric_def]
    intro f g
    simp only [hXzero, smul_zero, add_zero]
  · refine ⟨⟨(sigmaTauCohomologyOneEquiv prop32Tau prop32Sigma).symm
        (Submodule.Quotient.mk prop32OuterTauSigmaDerivation), 0, ?_⟩⟩
    rw [ne_eq, sigmaTauCohomologyOneEquiv_symm_mk_eq_zero_iff, SigmaTauDerivation.isInner_iff]
    rintro ⟨m₀, hm₀⟩
    have hε := congrArg (fun D ↦ (D (0, DualNumber.eps)).toRat) hm₀
    change (1 : ℚ) = _ at hε
    simp only [SigmaTauDerivation.innerDerivation_apply,
      Prop32CounterexampleBimodule.toRat_sub, Prop32CounterexampleBimodule.toRat_smul_left,
      Prop32CounterexampleBimodule.toRat_smul_right, unop_op, prop32Sigma_apply,
      prop32Tau_apply, sub_self] at hε
    exact one_ne_zero hε

end Prop32

/-! ### Proposition 3.3: First $(\sigma,\tau)$-Hochschild cohomology of $K[x]$ -/

section Prop33
variable {K : Type*} [CommRing K]

private noncomputable def polyDerOneLinearMap (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    Polynomial K →ₗ[K] Polynomial K where
  toFun p := p.sum fun i c ↦
    Polynomial.C c * ∑ k ∈ Finset.range i, σ Polynomial.X ^ k * τ Polynomial.X ^ (i - 1 - k)
  map_add' p q := by
    refine Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ ?_)
    rw [map_add, add_mul]
  map_smul' r p := by
    rw [Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp)]
    simp only [smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul]
    rw [Polynomial.sum, Polynomial.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul, mul_assoc]

private theorem polyDerOneLinearMap_monomial (σ τ : Polynomial K →ₐ[K] Polynomial K)
    (c : K) (n : ℕ) :
    polyDerOneLinearMap σ τ (Polynomial.monomial n c) =
      Polynomial.C c * ∑ k ∈ Finset.range n, σ Polynomial.X ^ k * τ Polynomial.X ^ (n - 1 - k) := by
  dsimp only [polyDerOneLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Polynomial.sum_monomial_index]
  simp

private theorem polyDerOneLinearMap_leibniz_monomial (σ τ : Polynomial K →ₐ[K] Polynomial K)
    (c d : K) (m n : ℕ) :
    polyDerOneLinearMap σ τ (Polynomial.monomial m c * Polynomial.monomial n d) =
      σ (Polynomial.monomial m c) * polyDerOneLinearMap σ τ (Polynomial.monomial n d) +
        polyDerOneLinearMap σ τ (Polynomial.monomial m c) * τ (Polynomial.monomial n d) := by
  have hσm : σ (Polynomial.monomial m c) = Polynomial.C c * σ Polynomial.X ^ m := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
      AlgHom.commutes, Polynomial.algebraMap_eq]
  have hτn : τ (Polynomial.monomial n d) = Polynomial.C d * τ Polynomial.X ^ n := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
      AlgHom.commutes, Polynomial.algebraMap_eq]
  rw [Polynomial.monomial_mul_monomial, polyDerOneLinearMap_monomial,
    polyDerOneLinearMap_monomial, polyDerOneLinearMap_monomial, hσm, hτn, Polynomial.C_mul]
  cases m with
  | zero =>
    simp [mul_assoc]
  | succ m =>
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, mul_one,
        add_zero]
      ring
    | succ n =>
      rw [Finset.sum_range_add]
      simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : m + 1 + (n + 1) - 1 - (m + 1 + j) = n + 1 - 1 - j := by omega
        rw [hexp, pow_add]
        ring
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < m + 1 := Finset.mem_range.1 hk
        have hexp : m + 1 + (n + 1) - 1 - k = (m + 1 - 1 - k) + (n + 1) := by omega
        rw [hexp, pow_add]
        ring

private noncomputable def polyDerOne (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ where
  toLinearMap := polyDerOneLinearMap σ τ
  leibniz' f g := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      simp only [add_mul, map_add, hf₁, hf₂, smul_eq_mul, op_smul_eq_mul]
      ring
    | monomial m c =>
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ hg₁ hg₂ =>
        simp only [mul_add, map_add, hg₁, hg₂, smul_eq_mul, op_smul_eq_mul]
        ring
      | monomial n d =>
        simpa only [smul_eq_mul, op_smul_eq_mul] using
          polyDerOneLinearMap_leibniz_monomial σ τ c d m n

private theorem polyDerOne_X (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    polyDerOne σ τ Polynomial.X = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  change polyDerOneLinearMap σ τ (Polynomial.monomial 1 1) = 1
  rw [polyDerOneLinearMap_monomial]
  simp

/-- Two $(\sigma,\tau)$-derivations on `Polynomial K` are equal iff they agree at `Polynomial.X`. -/
theorem polynomial_sigmaTauDerivation_ext {σ τ : Polynomial K →ₐ[K] Polynomial K}
    {X Y : SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ}
    (hX : X Polynomial.X = Y Polynomial.X) : X = Y := by
  refine SigmaTauDerivation.ext fun p ↦ ?_
  induction p using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.algebraMap_eq, SigmaTauDerivation.map_algebraMap,
      SigmaTauDerivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | monomial n a h =>
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hmul, X.leibniz_self, Y.leibniz_self, h, hX]

/-- The `Polynomial K`-linear equivalence evaluating a $(\sigma,\tau)$-derivation on `Polynomial K`
at the indeterminate `Polynomial.X`. -/
noncomputable def polynomialSigmaTauDerivationEquiv (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ ≃ₗ[Polynomial K] Polynomial K where
  toFun X := X Polynomial.X
  invFun f₀ := f₀ • polyDerOne σ τ
  left_inv X := by
    apply polynomial_sigmaTauDerivation_ext
    rw [SigmaTauDerivation.smul_selfComm_apply, polyDerOne_X, mul_one]
  right_inv f₀ := by
    dsimp only
    rw [SigmaTauDerivation.smul_selfComm_apply, polyDerOne_X, mul_one]
  map_add' _ _ := rfl
  map_smul' f X := by
    simp only [RingHom.id_apply, smul_eq_mul, SigmaTauDerivation.smul_selfComm_apply]

/-- Evaluating `polynomialSigmaTauDerivationEquiv` at `X` yields `X Polynomial.X`. -/
@[simp]
theorem polynomialSigmaTauDerivationEquiv_apply (σ τ : Polynomial K →ₐ[K] Polynomial K)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ) :
    polynomialSigmaTauDerivationEquiv σ τ X = X Polynomial.X := by rfl

/-- Applying `(polynomialSigmaTauDerivationEquiv σ τ).symm f₀` to `Polynomial.X` yields `f₀`. -/
@[simp]
theorem polynomialSigmaTauDerivationEquiv_symm_X (σ τ : Polynomial K →ₐ[K] Polynomial K)
    (f₀ : Polynomial K) :
    (polynomialSigmaTauDerivationEquiv σ τ).symm f₀ Polynomial.X = f₀ := by
  rw [← polynomialSigmaTauDerivationEquiv_apply σ τ, LinearEquiv.apply_symm_apply]

/-- A $(\sigma,\tau)$-derivation on `Polynomial K` is inner iff `X Polynomial.X` lies in the
principal ideal generated by `τ Polynomial.X - σ Polynomial.X`. -/
theorem polynomial_isInner_iff_mem_span (σ τ : Polynomial K →ₐ[K] Polynomial K)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ) :
    X.IsInner ↔ X Polynomial.X ∈ Ideal.span {τ Polynomial.X - σ Polynomial.X} := by
  rw [SigmaTauDerivation.isInner_iff, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨g₀, rfl⟩
    refine ⟨g₀, ?_⟩
    rw [SigmaTauDerivation.innerDerivation_self_apply]
    ring
  · rintro ⟨g₀, hg₀⟩
    refine ⟨g₀, polynomial_sigmaTauDerivation_ext ?_⟩
    rw [SigmaTauDerivation.innerDerivation_self_apply, hg₀]
    ring

private noncomputable def polynomialEvalQuotLinearMap (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ →ₗ[K]
      (Polynomial K ⧸ Ideal.span {τ Polynomial.X - σ Polynomial.X}) :=
  (Ideal.Quotient.mkₐ K (Ideal.span {τ Polynomial.X - σ Polynomial.X})).toLinearMap.comp
    ((polynomialSigmaTauDerivationEquiv σ τ).restrictScalars K).toLinearMap

private theorem ker_polynomialEvalQuotLinearMap (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    LinearMap.ker (polynomialEvalQuotLinearMap σ τ) = SigmaTauDerivation.innerSubmodule σ τ := by
  ext X
  rw [LinearMap.mem_ker, SigmaTauDerivation.mem_innerSubmodule_iff,
    polynomial_isInner_iff_mem_span]
  change Ideal.Quotient.mk (Ideal.span {τ Polynomial.X - σ Polynomial.X}) (X Polynomial.X) = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem surjective_polynomialEvalQuotLinearMap (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    Function.Surjective (polynomialEvalQuotLinearMap σ τ) := by
  intro q
  obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨(polynomialSigmaTauDerivationEquiv σ τ).symm f₀, ?_⟩
  change Ideal.Quotient.mk _ ((polynomialSigmaTauDerivationEquiv σ τ).symm f₀ Polynomial.X) = _
  rw [polynomialSigmaTauDerivationEquiv_symm_X]

/-- Proposition 3.3 (`outer der poly alg`): for any $K$-algebra endomorphisms `σ, τ` of
`Polynomial K`,
$H^1_{(\sigma,\tau)}(K[x]) \simeq K[x] / \langle \tau(x) - \sigma(x) \rangle$. -/
noncomputable def polynomialSigmaTauCohomologyOneEquiv (σ τ : Polynomial K →ₐ[K] Polynomial K) :
    SigmaTauCohomology K (Polynomial K) (Polynomial K) σ τ 1 ≃ₗ[K]
      (Polynomial K ⧸ Ideal.span {τ Polynomial.X - σ Polynomial.X}) :=
  (sigmaTauCohomologyOneEquiv σ τ).trans
    ((Submodule.quotEquivOfEq _ _ (ker_polynomialEvalQuotLinearMap σ τ).symm).trans
      ((polynomialEvalQuotLinearMap σ τ).quotKerEquivOfSurjective
        (surjective_polynomialEvalQuotLinearMap σ τ)))

/-- `polynomialSigmaTauCohomologyOneEquiv` maps the cohomology class of `X` to the residue class
of `X Polynomial.X`. -/
@[simp]
theorem polynomialSigmaTauCohomologyOneEquiv_symm_mk (σ τ : Polynomial K →ₐ[K] Polynomial K)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K) σ τ) :
    polynomialSigmaTauCohomologyOneEquiv σ τ
        ((sigmaTauCohomologyOneEquiv σ τ).symm (Submodule.Quotient.mk X)) =
      Ideal.Quotient.mk (Ideal.span {τ Polynomial.X - σ Polynomial.X}) (X Polynomial.X) := by
  dsimp only [polynomialSigmaTauCohomologyOneEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Prop33

/-! ### Proposition 3.4 & Corollary 3.5: $q$-dilation cohomology and Jackson derivative -/

section Prop34AndCor35

/-- For a field `K` and `q ≠ 1`, the ideal generated by `X - dilationAlgHom q X` equals
`Ideal.span {X}`. -/
theorem span_sub_dilationAlgHom_X_eq_span_X {K : Type*} [Field K] {q : K} (hq : q ≠ 1) :
    Ideal.span
        {(AlgHom.id K (Polynomial K)) Polynomial.X - dilationAlgHom q Polynomial.X} =
      Ideal.span {(Polynomial.X : Polynomial K)} := by
  have h1q : (1 - q : K) ≠ 0 := sub_ne_zero.mpr hq.symm
  have hdiff : (AlgHom.id K (Polynomial K)) Polynomial.X - dilationAlgHom q Polynomial.X =
      Polynomial.C (1 - q) * Polynomial.X := by
    simp only [AlgHom.coe_id, id_eq, dilationAlgHom_X, Polynomial.C_sub, Polynomial.C_1]
    ring
  rw [hdiff]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_mul_left Polynomial.X (Polynomial.C (1 - q))
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨Polynomial.C (1 - q)⁻¹, ?_⟩
    rw [mul_comm (Polynomial.C (1 - q)), mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ h1q,
      Polynomial.C_1, mul_one]

private noncomputable def polynomialDilationQuotEquiv {K : Type*} [Field K] {q : K}
    (hq : q ≠ 1) :
    (Polynomial K ⧸
        Ideal.span {(AlgHom.id K (Polynomial K)) Polynomial.X - dilationAlgHom q Polynomial.X})
      ≃ₗ[K] K where
  toFun := Ideal.Quotient.liftₐ
    (Ideal.span {(AlgHom.id K (Polynomial K)) Polynomial.X - dilationAlgHom q Polynomial.X})
    (Polynomial.aeval (0 : K)) fun p hp ↦ by
      rw [span_sub_dilationAlgHom_X_eq_span_X hq, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨r, rfl⟩
      simp
  invFun c := Ideal.Quotient.mk _ (Polynomial.C c)
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (Polynomial.C (p.eval 0)) = Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, span_sub_dilationAlgHom_X_eq_span_X hq, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  right_inv c := by
    change (Polynomial.aeval (0 : K)) (Polynomial.C c) = c
    simp
  map_add' x y := map_add _ x y
  map_smul' r x := by
    simp only [RingHom.id_apply, map_smul]

/-- Proposition 3.4 (`H1(k[x])`): for a field `K` and `q ≠ 1`, the first
$(\sigma,\mathrm{id})$-Hochschild cohomology for $\sigma(x) = qx$ is $1$-dimensional over `K`,
sending the cohomology class of a derivation `X` to `(X Polynomial.X).eval 0`. -/
noncomputable def polynomialDilationSigmaTauCohomologyOneEquiv {K : Type*} [Field K] {q : K}
    (hq : q ≠ 1) :
    SigmaTauCohomology K (Polynomial K) (Polynomial K)
        (dilationAlgHom q) (AlgHom.id K (Polynomial K)) 1 ≃ₗ[K] K :=
  (polynomialSigmaTauCohomologyOneEquiv (dilationAlgHom q) (AlgHom.id K (Polynomial K))).trans
    (polynomialDilationQuotEquiv hq)

/-- Evaluating `polynomialDilationSigmaTauCohomologyOneEquiv` on the class of a derivation `X`
yields `(X Polynomial.X).eval 0`. -/
@[simp]
theorem polynomialDilationSigmaTauCohomologyOneEquiv_symm_mk {K : Type*} [Field K] {q : K}
    (hq : q ≠ 1)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (dilationAlgHom q) (AlgHom.id K (Polynomial K))) :
    polynomialDilationSigmaTauCohomologyOneEquiv hq
        ((sigmaTauCohomologyOneEquiv (dilationAlgHom q) (AlgHom.id K (Polynomial K))).symm
          (Submodule.Quotient.mk X)) = (X Polynomial.X).eval 0 := by
  simp only [polynomialDilationSigmaTauCohomologyOneEquiv, LinearEquiv.trans_apply,
    polynomialSigmaTauCohomologyOneEquiv_symm_mk]
  change (Polynomial.aeval (0 : K)) (X Polynomial.X) = (X Polynomial.X).eval 0
  rfl

/-- `polynomialDilationSigmaTauCohomologyOneEquiv` maps the cohomology class of the Jackson
derivative `jacksonDerivation q` to `1`. -/
theorem polynomialDilationSigmaTauCohomologyOneEquiv_jacksonDerivation {K : Type*} [Field K]
    {q : K} (hq : q ≠ 1) :
    polynomialDilationSigmaTauCohomologyOneEquiv hq
        ((sigmaTauCohomologyOneEquiv (dilationAlgHom q) (AlgHom.id K (Polynomial K))).symm
          (Submodule.Quotient.mk (jacksonDerivation q))) = 1 := by
  rw [polynomialDilationSigmaTauCohomologyOneEquiv_symm_mk, jacksonDerivation_X,
    Polynomial.eval_one]

/-- The inverse of `polynomialDilationSigmaTauCohomologyOneEquiv` sends `c : K` to `c` times the
cohomology class of the Jackson derivative `jacksonDerivation q` (matching
$H^1_{(\sigma,\tau)}(K[x], K[x]) = \{\lambda \cdot 1 : \lambda \in K\}$). -/
@[simp]
theorem polynomialDilationSigmaTauCohomologyOneEquiv_symm_apply {K : Type*} [Field K] {q : K}
    (hq : q ≠ 1) (c : K) :
    (polynomialDilationSigmaTauCohomologyOneEquiv hq).symm c =
      (sigmaTauCohomologyOneEquiv (dilationAlgHom q) (AlgHom.id K (Polynomial K))).symm
        (Submodule.Quotient.mk (Polynomial.C c • jacksonDerivation q)) := by
  apply (polynomialDilationSigmaTauCohomologyOneEquiv hq).injective
  rw [LinearEquiv.apply_symm_apply, polynomialDilationSigmaTauCohomologyOneEquiv_symm_mk,
    SigmaTauDerivation.smul_selfComm_apply, jacksonDerivation_X, mul_one, Polynomial.eval_C]

/-- Corollary 3.5 (`Jack out der`, derivation form): the Jackson derivative is not inner over any
nontrivial commutative ring. -/
theorem jacksonDerivation_not_isInner {K : Type*} [CommRing K] [Nontrivial K] (q : K) :
    ¬ (jacksonDerivation q).IsInner :=
  not_isInner_jacksonDerivation q

/-- Corollary 3.5 (`Jack out der`, cohomology form): for a field `K` and `q ≠ 1`, the cohomology
class of the Jackson derivative `jacksonDerivation q` is nonzero in
$H^1_{(\sigma,\mathrm{id})}(K[x], K[x])$. -/
theorem jacksonDerivation_cohomologyClass_ne_zero {K : Type*} [Field K] {q : K} (hq : q ≠ 1) :
    (sigmaTauCohomologyOneEquiv (dilationAlgHom q) (AlgHom.id K (Polynomial K))).symm
        (Submodule.Quotient.mk (jacksonDerivation q)) ≠ 0 := by
  intro h0
  have h1 := congrArg (polynomialDilationSigmaTauCohomologyOneEquiv hq) h0
  rw [polynomialDilationSigmaTauCohomologyOneEquiv_jacksonDerivation, map_zero] at h1
  exact one_ne_zero h1

end Prop34AndCor35

/-! ### Proposition 3.6: Degree-`0` $(\sigma,\tau)$-Hochschild cohomology of matrix algebras -/

section Prop36

/-- Explicit Skolem–Noether description of the $(\sigma,\tau)$-center of `Matrix ι ι K`:
there exist invertible matrices `u, v` conjugating `τ, σ` such that
`A ∈ sigmaTauCenterSubmodule σ τ` iff `A = z • (v * u⁻¹)` for some `z : K`. -/
theorem exists_units_sigmaTauCenterSubmodule_matrix
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ τ : Matrix ι ι K ≃ₐ[K] Matrix ι ι K) :
    ∃ u v : (Matrix ι ι K)ˣ,
      (∀ B : Matrix ι ι K, τ B = (u : Matrix ι ι K) * B * (↑u⁻¹ : Matrix ι ι K)) ∧
      (∀ B : Matrix ι ι K, σ B = (v : Matrix ι ι K) * B * (↑v⁻¹ : Matrix ι ι K)) ∧
      ∀ A : Matrix ι ι K,
        A ∈ sigmaTauCenterSubmodule (K := K) (A := Matrix ι ι K) (M := Matrix ι ι K)
            σ.toAlgHom τ.toAlgHom ↔
          ∃ z : K, A = z • ((v : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K)) := by
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K τ
  obtain ⟨v, hv⟩ := TauCeti.exists_unit_conj_of_algEquiv K σ
  refine ⟨u, v, hu, hv, fun A ↦ ?_⟩
  rw [mem_sigmaTauCenterSubmodule_iff]
  constructor
  · intro hA
    have hcomm : (↑v⁻¹ : Matrix ι ι K) * A * (u : Matrix ι ι K) ∈
        Subalgebra.center K (Matrix ι ι K) := by
      rw [Subalgebra.mem_center_iff]
      intro B
      have hB : A * τ B = σ B * A := by
        change op (τ.toAlgHom B) • A = σ.toAlgHom B • A
        exact hA B
      rw [hu B, hv B] at hB
      have hmul := congrArg (fun X ↦ (↑v⁻¹ : Matrix ι ι K) * X * (u : Matrix ι ι K)) hB
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using hmul.symm
    have hbot : (↑v⁻¹ : Matrix ι ι K) * A * (u : Matrix ι ι K) ∈
        (⊥ : Subalgebra K (Matrix ι ι K)) :=
      Algebra.IsCentral.out hcomm
    obtain ⟨z, hz⟩ := Algebra.mem_bot.1 hbot
    refine ⟨z, ?_⟩
    have hsolve := congrArg (fun X ↦ (v : Matrix ι ι K) * X * (↑u⁻¹ : Matrix ι ι K)) hz.symm
    have hlhs : (v : Matrix ι ι K) * ((↑v⁻¹ : Matrix ι ι K) * A * (u : Matrix ι ι K)) *
        (↑u⁻¹ : Matrix ι ι K) = A := by
      simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
    rw [hlhs, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_one] at hsolve
    exact hsolve
  · rintro ⟨z, rfl⟩ B
    change op (τ B) • (z • ((v : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K))) =
      σ B • (z • ((v : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K)))
    simp only [op_smul_eq_mul, smul_eq_mul, hu B, hv B, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    congr 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- Proposition 3.6 (`prop:H0.matrix`, general field form): for any field `K`, nonempty finite
index type `ι`, and $K$-algebra automorphisms `σ, τ` of `Matrix ι ι K`,
$H^0_{(\sigma,\tau)}(M_\iota(K)) \simeq K$. -/
noncomputable def matrixSigmaTauCohomologyZeroEquiv
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ τ : Matrix ι ι K ≃ₐ[K] Matrix ι ι K) :
    SigmaTauCohomology K (Matrix ι ι K) (Matrix ι ι K) σ.toAlgHom τ.toAlgHom 0 ≃ₗ[K] K := by
  let h := exists_units_sigmaTauCenterSubmodule_matrix σ τ
  let u : (Matrix ι ι K)ˣ := Classical.choose h
  let v : (Matrix ι ι K)ˣ := Classical.choose (Classical.choose_spec h)
  have huv := Classical.choose_spec (Classical.choose_spec h)
  let φ : K →ₗ[K]
      sigmaTauCenterSubmodule (K := K) (A := Matrix ι ι K) (M := Matrix ι ι K)
        σ.toAlgHom τ.toAlgHom :=
    { toFun := fun z ↦ ⟨z • ((v : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K)),
        (huv.2.2 _).2 ⟨z, rfl⟩⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (add_smul z₁ z₂ _)
      map_smul' := fun r z ↦ Subtype.ext (mul_smul r z _) }
  have hinj : Function.Injective φ := by
    intro z₁ z₂ heq
    have hval : z₁ • ((v : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K)) =
        z₂ • ((v : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K)) := congrArg Subtype.val heq
    have h1 := congrArg (fun X ↦ (↑v⁻¹ : Matrix ι ι K) * X * (u : Matrix ι ι K)) hval
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Units.inv_mul_cancel_left, Units.inv_mul] at h1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hentry := congrArg (fun M : Matrix ι ι K ↦ M i₀ i₀) h1
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hentry
  have hsurj : Function.Surjective φ := by
    rintro ⟨A, hA⟩
    obtain ⟨z, hz⟩ := (huv.2.2 A).1 hA
    exact ⟨z, Subtype.ext hz.symm⟩
  exact (sigmaTauCohomologyZeroEquiv σ.toAlgHom τ.toAlgHom).trans
    (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Proposition 3.6 (`prop:H0.matrix`, complex matrix specialization): for $N \ge 1$ and
automorphisms `σ, τ` of $M_N(\mathbb{C})$,
$H^0_{(\sigma,\tau)}(M_N(\mathbb{C})) \simeq \mathbb{C}$. -/
noncomputable def matrixComplexSigmaTauCohomologyZeroEquiv
    {N : ℕ} [NeZero N]
    (σ τ : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    SigmaTauCohomology ℂ (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ)
        σ.toAlgHom τ.toAlgHom 0 ≃ₗ[ℂ] ℂ :=
  matrixSigmaTauCohomologyZeroEquiv σ τ

/-- Degeneracy at `N = 0` for Proposition 3.6: when `N = 0`, `M_0(ℂ) = {0}`, so
$H^0_{(\sigma,\tau)}(M_0(\mathbb{C}))$ is subsingleton and not isomorphic to `ℂ`
(justifying `[NeZero N]` in `matrixComplexSigmaTauCohomologyZeroEquiv`). -/
theorem subsingleton_matrixComplex_sigmaTauCohomology_zero_dim_zero
    (σ τ : Matrix (Fin 0) (Fin 0) ℂ →ₐ[ℂ] Matrix (Fin 0) (Fin 0) ℂ) :
    Subsingleton (SigmaTauCohomology ℂ (Matrix (Fin 0) (Fin 0) ℂ) (Matrix (Fin 0) (Fin 0) ℂ)
      σ τ 0) :=
  (sigmaTauCohomologyZeroEquiv σ τ).toEquiv.subsingleton

end Prop36

/-! ### Proposition 3.7: Vanishing of positive-degree cohomology for matrix algebras -/

section Prop37

/-- Proposition 3.7 (general form): for any commutative ring `K`, finite index type `ι`,
`Matrix ι ι K`-bimodule `M`, endomorphisms `σ, τ`, and degree `n ≥ 1`,
$H^n_{(\sigma,\tau)}(M_\iota(K), M) = 0$. -/
theorem subsingleton_matrix_sigmaTauCohomology
    {K : Type u} [CommRing K] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {M : Type w} [AddCommGroup M] [Module K M]
    [Module (Matrix ι ι K) M] [Module (Matrix ι ι K)ᵐᵒᵖ M]
    [IsScalarTower K (Matrix ι ι K) M] [IsScalarTower K (Matrix ι ι K)ᵐᵒᵖ M]
    [SMulCommClass (Matrix ι ι K) (Matrix ι ι K)ᵐᵒᵖ M]
    (σ τ : Matrix ι ι K →ₐ[K] Matrix ι ι K) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (SigmaTauCohomology K (Matrix ι ι K) M σ τ n) :=
  HochschildCohomology.subsingleton_hochschildBimoduleCohomology_matrix
    (TwistedBimodule σ τ M) n hn

/-- Proposition 3.7 (complex matrix specialization): for any $N \in \mathbb{N}$,
$M_N(\mathbb{C})$-bimodule `M`, endomorphisms `σ, τ`, and degree `n ≥ 1`,
$H^n_{(\sigma,\tau)}(M_N(\mathbb{C}), M) = 0$. -/
theorem subsingleton_matrixComplex_sigmaTauCohomology
    {N : ℕ} {M : Type w} [AddCommGroup M] [Module ℂ M]
    [Module (Matrix (Fin N) (Fin N) ℂ) M] [Module (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ M]
    [IsScalarTower ℂ (Matrix (Fin N) (Fin N) ℂ) M]
    [IsScalarTower ℂ (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ M]
    [SMulCommClass (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ M]
    (σ τ : Matrix (Fin N) (Fin N) ℂ →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (SigmaTauCohomology ℂ (Matrix (Fin N) (Fin N) ℂ) M σ τ n) :=
  subsingleton_matrix_sigmaTauCohomology σ τ n hn

/-- Immediate consequence of Proposition 3.7: every $(\sigma,\tau)$-derivation on a matrix algebra
into any bimodule is inner. -/
theorem matrix_sigmaTauDerivation_isInner
    {K : Type u} [CommRing K] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {M : Type w} [AddCommGroup M] [Module K M]
    [Module (Matrix ι ι K) M] [Module (Matrix ι ι K)ᵐᵒᵖ M]
    [IsScalarTower K (Matrix ι ι K) M] [IsScalarTower K (Matrix ι ι K)ᵐᵒᵖ M]
    [SMulCommClass (Matrix ι ι K) (Matrix ι ι K)ᵐᵒᵖ M]
    {σ τ : Matrix ι ι K →ₐ[K] Matrix ι ι K}
    (X : SigmaTauDerivation K (Matrix ι ι K) M σ τ) : X.IsInner :=
  (subsingleton_sigmaTauCohomology_one_iff σ τ).1
    (subsingleton_matrix_sigmaTauCohomology σ τ 1 le_rfl) X

end Prop37

end Papers.arxiv_2304_08918

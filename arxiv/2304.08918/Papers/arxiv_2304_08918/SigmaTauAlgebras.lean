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

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Action
public import Papers.arxiv_2304_08918.Derivations

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Symmetric $(\sigma,\tau)$-algebras and $\Sigma$-modules

This file formalizes Sections 4.1–4.2 of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918).

## Main declarations

* `SigmaTauAlgebra`: a $(\sigma,\tau)$-algebra $\Sigma = (A, \{X_a\}_{a \in I})$ consisting of
  endomorphisms $\sigma_a, \tau_a : A \to_K A$ and $(\sigma_a, \tau_a)$-derivations
  $X_a : A \to A$ (Definition 4.1).
* `SigmaTauAlgebra.tangentSpace`, `SigmaTauAlgebra.tangentVec`: the tangent space $T\Sigma$
  spanned by $\{X_a\}_{a \in I}$ in $\mathrm{Hom}_K(A, A)$ (Definition 4.2).
* `SigmaTauAlgebra.IsRegular`, `SigmaTauAlgebra.IsStronglyRegular`,
  `SigmaTauAlgebra.IsSymmetric`: regular, strongly regular, and symmetric $(\sigma,\tau)$-algebras
  together with commutative, domain, and polynomial-shift examples (Definitions 4.3–4.4).
* `LeftSigmaModule`, `RightSigmaModule`, `SigmaBimodule`: left, right, and two-sided
  $\Sigma$-modules equipped with twisted linear actions $\hat{\sigma}_a, \hat{\tau}_a$ and
  $\hat{\delta}_a = \hat{\tau}_a - \hat{\sigma}_a$ (Definition 4.5).
* `freeLeftSigmaModule`, `freeRightSigmaModule`, `freeSigmaBimodule`, `selfLeftSigmaModule`,
  `selfRightSigmaModule`, `selfSigmaBimodule`: free $\Sigma$-module structures on $\iota \to A$
  and $A$ (Example 4.6).
* `matrixConjAlgHom`, `matrixExampleAlgebra`, `matrixProjModule`, `matrixProjSigmaModule`,
  `matrixProjModuleEquiv`, `projective_matrixProjModule`, `projective_fin_complex`,
  `not_free_fin_complex`, `not_free_matrixProjModule`: the matrix $(\sigma,\tau)$-algebra
  example and the projective non-free $\Sigma$-module $M_N(\mathbb{C})p \simeq \mathbb{C}^N$
  for $N \ge 2$ (Example 4.7).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

open MulOpposite

/-! ### $(\sigma,\tau)$-algebras and their tangent spaces (Definitions 4.1–4.2) -/

/-- A $(\sigma,\tau)$-algebra $\Sigma = (A, \{X_a\}_{a \in I})$ over `K`, consisting of indexed
algebra endomorphisms `sigma a`, `tau a` and `K`-linear $(\sigma_a, \tau_a)$-derivations `der a`
on `A` (Definition 4.1). -/
structure SigmaTauAlgebra (K A I : Type*) [CommSemiring K] [Semiring A] [Algebra K A] where
  /-- The left-twisting family of $K$-algebra endomorphisms $\sigma_a : A \to A$. -/
  sigma : I → (A →ₐ[K] A)
  /-- The right-twisting family of $K$-algebra endomorphisms $\tau_a : A \to A$. -/
  tau : I → (A →ₐ[K] A)
  /-- The family of $(\sigma_a, \tau_a)$-derivations $X_a : A \to A$. -/
  der : ∀ a : I, SigmaTauDerivation K A A (sigma a) (tau a)

namespace SigmaTauAlgebra

section DeltaMap
variable {K A I : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- The difference map $\delta_a(f) = \tau_a(f) - \sigma_a(f)$ associated to `a : I`. -/
def deltaMap (S : SigmaTauAlgebra K A I) (a : I) : A →ₗ[K] A :=
  Papers.arxiv_2304_08918.deltaMap (S.sigma a) (S.tau a)

/-- Definitional characterization of `SigmaTauAlgebra.deltaMap`. -/
theorem deltaMap_def (S : SigmaTauAlgebra K A I) (a : I) :
    S.deltaMap a = Papers.arxiv_2304_08918.deltaMap (S.sigma a) (S.tau a) := by rfl

/-- Evaluating `S.deltaMap a` at `f` yields `S.tau a f - S.sigma a f`. -/
@[simp] theorem deltaMap_apply (S : SigmaTauAlgebra K A I) (a : I) (f : A) :
    S.deltaMap a f = S.tau a f - S.sigma a f := by
  rw [S.deltaMap_def, Papers.arxiv_2304_08918.deltaMap_apply]

end DeltaMap

section TangentSpace
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- The tangent space $T\Sigma \subseteq \mathrm{Hom}_K(A, A)$, defined as the $K$-submodule
spanned by $\{X_a\}_{a \in I}$ (Definition 4.2). -/
def tangentSpace (S : SigmaTauAlgebra K A I) : Submodule K (A →ₗ[K] A) :=
  Submodule.span K (Set.range fun a : I ↦ (S.der a : A →ₗ[K] A))

/-- Definitional characterization of `tangentSpace`. -/
theorem tangentSpace_def (S : SigmaTauAlgebra K A I) :
    S.tangentSpace = Submodule.span K (Set.range fun a : I ↦ (S.der a : A →ₗ[K] A)) := by rfl

/-- The generator $X_a$ viewed as an element of the tangent space `S.tangentSpace`. -/
def tangentVec (S : SigmaTauAlgebra K A I) (a : I) : S.tangentSpace :=
  ⟨(S.der a : A →ₗ[K] A), Submodule.subset_span ⟨a, rfl⟩⟩

/-- Coercing `S.tangentVec a` back to `A →ₗ[K] A` yields `S.der a`. -/
@[simp] theorem coe_tangentVec (S : SigmaTauAlgebra K A I) (a : I) :
    ((S.tangentVec a : S.tangentSpace) : A →ₗ[K] A) = (S.der a : A →ₗ[K] A) := by rfl

/-- Evaluating the linear map underlying `S.tangentVec a` at `f` yields `S.der a f`. -/
theorem tangentVec_apply (S : SigmaTauAlgebra K A I) (a : I) (f : A) :
    ((S.tangentVec a : S.tangentSpace) : A →ₗ[K] A) f = S.der a f := by rfl

/-- Membership in `S.tangentSpace` is membership in the `K`-span of `{S.der a}`. -/
@[simp] theorem mem_tangentSpace_iff (S : SigmaTauAlgebra K A I) (φ : A →ₗ[K] A) :
    φ ∈ S.tangentSpace ↔ φ ∈ Submodule.span K (Set.range fun a : I ↦ (S.der a : A →ₗ[K] A)) :=
  by rfl

/-- Every generator `(S.der a : A →ₗ[K] A)` belongs to `S.tangentSpace`. -/
theorem tangentVec_mem_tangentSpace (S : SigmaTauAlgebra K A I) (a : I) :
    (S.der a : A →ₗ[K] A) ∈ S.tangentSpace := (S.tangentVec a).2

/-- The canonical tangent vectors `{S.tangentVec a}` span `S.tangentSpace`. -/
@[simp] theorem tangentVec_span (S : SigmaTauAlgebra K A I) :
    Submodule.span K (Set.range S.tangentVec) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : A →ₗ[K] A) ∈ S.tangentSpace := x.2
  rw [mem_tangentSpace_iff] at hx
  refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : S.tangentSpace) ∈
    Submodule.span K (Set.range S.tangentVec)) ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ Submodule.smul_mem _ r h1) hx
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨a, rfl⟩

/-- Induction principle on `S.tangentSpace`: a property closed under `0`, `+`, `K`-scaling, and
containing every `S.tangentVec a` holds for all elements of `S.tangentSpace`. -/
theorem tangentSpace_induction (S : SigmaTauAlgebra K A I)
    {p : S.tangentSpace → Prop} (zero : p 0) (gen : ∀ a : I, p (S.tangentVec a))
    (add : ∀ x y : S.tangentSpace, p x → p y → p (x + y))
    (smul : ∀ (r : K) (x : S.tangentSpace), p x → p (r • x))
    (x : S.tangentSpace) : p x := by
  have hx : x ∈ Submodule.span K (Set.range S.tangentVec) := by rw [S.tangentVec_span]; trivial
  refine Submodule.span_induction (p := fun v _ ↦ p v) ?_ zero (fun _ _ _ _ ↦ add _ _)
    (fun r _ _ ↦ smul r _) hx
  rintro _ ⟨a, rfl⟩
  exact gen a

end TangentSpace

/-! ### Regularity and symmetry of $(\sigma,\tau)$-algebras (Definitions 4.3–4.4) -/

section RegularityAndSymmetry

section RingProps
variable {K A I : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- A $(\sigma,\tau)$-algebra is *regular* if $(\sigma_a, \tau_a)$ is a regular pair for every
`a : I` (Definition 4.3). -/
def IsRegular (S : SigmaTauAlgebra K A I) : Prop :=
  ∀ a : I, IsRegularPair (S.sigma a) (S.tau a)

/-- Definitional characterization of `SigmaTauAlgebra.IsRegular`. -/
theorem isRegular_def (S : SigmaTauAlgebra K A I) :
    S.IsRegular ↔ ∀ a : I, IsRegularPair (S.sigma a) (S.tau a) := by rfl

/-- Characterization of `SigmaTauAlgebra.IsRegular`. -/
@[simp] theorem isRegular_iff (S : SigmaTauAlgebra K A I) :
    S.IsRegular ↔ ∀ a : I, IsRegularPair (S.sigma a) (S.tau a) := by rfl

/-- A $(\sigma,\tau)$-algebra is *strongly regular* if $(\sigma_a, \tau_a)$ is a strongly regular
pair for every `a : I` (Definition 4.3). -/
def IsStronglyRegular (S : SigmaTauAlgebra K A I) : Prop :=
  ∀ a : I, IsStronglyRegularPair (S.sigma a) (S.tau a)

/-- Definitional characterization of `SigmaTauAlgebra.IsStronglyRegular`. -/
theorem isStronglyRegular_def (S : SigmaTauAlgebra K A I) :
    S.IsStronglyRegular ↔ ∀ a : I, IsStronglyRegularPair (S.sigma a) (S.tau a) := by rfl

/-- Characterization of `SigmaTauAlgebra.IsStronglyRegular`. -/
@[simp] theorem isStronglyRegular_iff (S : SigmaTauAlgebra K A I) :
    S.IsStronglyRegular ↔ ∀ a : I, IsStronglyRegularPair (S.sigma a) (S.tau a) := by rfl

/-- Every strongly regular $(\sigma,\tau)$-algebra is regular. -/
theorem IsStronglyRegular.isRegular {S : SigmaTauAlgebra K A I} (h : S.IsStronglyRegular) :
    S.IsRegular := fun a ↦ (h a).isRegularPair

/-- Any $(\sigma,\tau)$-algebra over a domain with `S.sigma a ≠ S.tau a` for all `a` is
regular. -/
theorem isRegular_of_ne_of_isDomain [IsDomain A] (S : SigmaTauAlgebra K A I)
    (hne : ∀ a : I, S.sigma a ≠ S.tau a) : S.IsRegular :=
  show ∀ a : I, IsRegularPair (S.sigma a) (S.tau a) from
    fun a ↦ IsRegularPair.of_ne_of_isDomain (hne a)

end RingProps

section SemiringProps
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- A $(\sigma,\tau)$-algebra is *symmetric* if every derivation `S.der a` is symmetric
(Definition 4.4). -/
def IsSymmetric (S : SigmaTauAlgebra K A I) : Prop := ∀ a : I, (S.der a).IsSymmetric

/-- Definitional characterization of `SigmaTauAlgebra.IsSymmetric`. -/
theorem isSymmetric_def (S : SigmaTauAlgebra K A I) :
    S.IsSymmetric ↔ ∀ a : I, (S.der a).IsSymmetric := by rfl

/-- Characterization of `SigmaTauAlgebra.IsSymmetric`. -/
@[simp] theorem isSymmetric_iff (S : SigmaTauAlgebra K A I) :
    S.IsSymmetric ↔ ∀ a : I, (S.der a).IsSymmetric := by rfl

end SemiringProps

section CommSelfProps
variable {K I : Type*} [CommSemiring K]

/-- Every $(\sigma,\tau)$-algebra on a commutative algebra is symmetric. -/
theorem isSymmetric_of_commSemiring {A : Type*} [CommSemiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) : S.IsSymmetric :=
  fun a ↦ Papers.arxiv_2304_08918.isSymmetric_of_commSemiring (S.der a)

end CommSelfProps

end RegularityAndSymmetry

end SigmaTauAlgebra

/-! ### Polynomial shift example (Section 4.1) -/

section PolynomialShiftAlgebra
variable {K I : Type*} [CommRing K]

/-- A polynomial-shift $(\sigma,\tau)$-algebra on `Polynomial K` with $\sigma_a(p)(x) = p(x - h)$
and $\tau_a = \mathrm{id}$, equipped with any family of `(shiftAlgHom h, id)`-derivations. -/
noncomputable def polynomialShiftSigmaTauAlgebra (h : K)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) :
    SigmaTauAlgebra K (Polynomial K) I where
  sigma _ := shiftAlgHom h
  tau _ := AlgHom.id K (Polynomial K)
  der := X

/-- Evaluating `sigma` on `polynomialShiftSigmaTauAlgebra`. -/
@[simp]
theorem polynomialShiftSigmaTauAlgebra_sigma (h : K)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) (a : I) :
    (polynomialShiftSigmaTauAlgebra h X).sigma a = shiftAlgHom h := by rfl

/-- Evaluating `tau` on `polynomialShiftSigmaTauAlgebra`. -/
@[simp]
theorem polynomialShiftSigmaTauAlgebra_tau (h : K)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) (a : I) :
    (polynomialShiftSigmaTauAlgebra h X).tau a = AlgHom.id K (Polynomial K) := by rfl

/-- Evaluating `der` on `polynomialShiftSigmaTauAlgebra` at a polynomial `f`. -/
@[simp]
theorem polynomialShiftSigmaTauAlgebra_der_apply (h : K)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) (a : I) (f : Polynomial K) :
    (polynomialShiftSigmaTauAlgebra h X).der a f = X a f := by rfl

/-- Canonical polynomial-shift $(\sigma,\tau)$-algebra realized with the difference derivation
$p(x) \mapsto p(x) - p(x - h)$. -/
noncomputable def polynomialShiftDeltaAlgebra (I : Type*) (h : K) :
    SigmaTauAlgebra K (Polynomial K) I :=
  polynomialShiftSigmaTauAlgebra h
    (fun _ ↦ deltaDerivation (shiftAlgHom h) (AlgHom.id K (Polynomial K)))

/-- Every `polynomialShiftSigmaTauAlgebra` is symmetric since `Polynomial K` is commutative. -/
theorem isSymmetric_polynomialShiftSigmaTauAlgebra (h : K)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) :
    (polynomialShiftSigmaTauAlgebra h X).IsSymmetric :=
  SigmaTauAlgebra.isSymmetric_of_commSemiring _

/-- A `polynomialShiftSigmaTauAlgebra` is strongly regular whenever `h` is a unit in `K`. -/
theorem isStronglyRegular_polynomialShiftSigmaTauAlgebra_of_isUnit {h : K} (hh : IsUnit h)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) :
    (polynomialShiftSigmaTauAlgebra h X).IsStronglyRegular :=
  fun _ ↦ isStronglyRegularPair_shift_id_of_isUnit hh

end PolynomialShiftAlgebra

section PolynomialShiftField
variable {K I : Type*} [Field K]

/-- Over a field, `polynomialShiftSigmaTauAlgebra` is strongly regular whenever `h ≠ 0`. -/
theorem isStronglyRegular_polynomialShiftSigmaTauAlgebra {h : K} (hh : h ≠ 0)
    (X : I → SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (shiftAlgHom h) (AlgHom.id K (Polynomial K))) :
    (polynomialShiftSigmaTauAlgebra h X).IsStronglyRegular :=
  fun _ ↦ isStronglyRegularPair_shift_id hh

/-- The canonical polynomial-shift algebra `polynomialShiftDeltaAlgebra` is symmetric and, over
a field with `h ≠ 0`, strongly regular. -/
theorem isSymmetric_and_isStronglyRegular_polynomialShiftDeltaAlgebra (I : Type*)
    {h : K} (hh : h ≠ 0) :
    (polynomialShiftDeltaAlgebra I h).IsSymmetric ∧
      (polynomialShiftDeltaAlgebra I h).IsStronglyRegular :=
  ⟨isSymmetric_polynomialShiftSigmaTauAlgebra h _,
   isStronglyRegular_polynomialShiftSigmaTauAlgebra hh _⟩

end PolynomialShiftField

/-! ### $\Sigma$-modules and $\Sigma$-bimodules (Definition 4.5) -/

section SigmaModules

/-- A left $\Sigma$-module over a $(\sigma,\tau)$-algebra `S` (Definition 4.5): a left `A`-module
`M` with $K$-linear endomorphisms $\hat{\sigma}_a, \hat{\tau}_a$ twisted by $\sigma_a, \tau_a$. -/
structure LeftSigmaModule {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (M : Type*) [AddCommMonoid M] [Module K M] [Module A M] where
  /-- The left-twisted family of $K$-linear maps $\hat{\sigma}_a : M \to M$. -/
  sigmaHat : I → (M →ₗ[K] M)
  /-- The right-twisted family of $K$-linear maps $\hat{\tau}_a : M \to M$. -/
  tauHat : I → (M →ₗ[K] M)
  /-- Twisted $A$-linearity for $\hat{\sigma}_a$:
  $\hat{\sigma}_a(fm) = \sigma_a(f)\hat{\sigma}_a(m)$. -/
  sigmaHat_smul (a : I) (f : A) (m : M) : sigmaHat a (f • m) = S.sigma a f • sigmaHat a m
  /-- Twisted $A$-linearity for $\hat{\tau}_a$:
  $\hat{\tau}_a(fm) = \tau_a(f)\hat{\tau}_a(m)$. -/
  tauHat_smul (a : I) (f : A) (m : M) : tauHat a (f • m) = S.tau a f • tauHat a m

attribute [local simp] LeftSigmaModule.sigmaHat_smul LeftSigmaModule.tauHat_smul

/-- A right $\Sigma$-module over a $(\sigma,\tau)$-algebra `S` (Definition 4.5): a right
`A`-module `M` with $K$-linear endomorphisms $\hat{\sigma}_a, \hat{\tau}_a$ satisfying
$\hat{\sigma}_a(mf) = \hat{\sigma}_a(m)\sigma_a(f)$ and
$\hat{\tau}_a(mf) = \hat{\tau}_a(m)\tau_a(f)$. -/
structure RightSigmaModule {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (M : Type*) [AddCommMonoid M] [Module K M]
    [Module Aᵐᵒᵖ M] where
  /-- The left-twisted family of $K$-linear maps $\hat{\sigma}_a : M \to M$. -/
  sigmaHat : I → (M →ₗ[K] M)
  /-- The right-twisted family of $K$-linear maps $\hat{\tau}_a : M \to M$. -/
  tauHat : I → (M →ₗ[K] M)
  /-- Twisted right $A$-linearity for $\hat{\sigma}_a$. -/
  sigmaHat_op_smul (a : I) (f : A) (m : M) :
    sigmaHat a (op f • m) = op (S.sigma a f) • sigmaHat a m
  /-- Twisted right $A$-linearity for $\hat{\tau}_a$. -/
  tauHat_op_smul (a : I) (f : A) (m : M) :
    tauHat a (op f • m) = op (S.tau a f) • tauHat a m

attribute [local simp] RightSigmaModule.sigmaHat_op_smul RightSigmaModule.tauHat_op_smul

/-- A $\Sigma$-bimodule over `S` (Definition 4.5), simultaneously a left and right $\Sigma$-module
with the same maps $\hat{\sigma}_a, \hat{\tau}_a$. -/
structure SigmaBimodule {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : SigmaTauAlgebra K A I) (M : Type*) [AddCommMonoid M] [Module K M]
    [Module A M] [Module Aᵐᵒᵖ M] extends LeftSigmaModule S M where
  /-- Twisted right $A$-linearity for $\hat{\sigma}_a$. -/
  sigmaHat_op_smul (a : I) (f : A) (m : M) :
    sigmaHat a (op f • m) = op (S.sigma a f) • sigmaHat a m
  /-- Twisted right $A$-linearity for $\hat{\tau}_a$. -/
  tauHat_op_smul (a : I) (f : A) (m : M) :
    tauHat a (op f • m) = op (S.tau a f) • tauHat a m

attribute [local simp] SigmaBimodule.sigmaHat_op_smul SigmaBimodule.tauHat_op_smul

namespace SigmaBimodule

variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommMonoid M] [Module K M]
  [Module A M] [Module Aᵐᵒᵖ M]

/-- Forget the left structure on a `SigmaBimodule` to obtain a `RightSigmaModule`. -/
def toRightSigmaModule (MS : SigmaBimodule S M) : RightSigmaModule S M where
  sigmaHat := MS.sigmaHat
  tauHat := MS.tauHat
  sigmaHat_op_smul := MS.sigmaHat_op_smul
  tauHat_op_smul := MS.tauHat_op_smul

/-- Definitional characterization of `toRightSigmaModule`. -/
theorem toRightSigmaModule_def (MS : SigmaBimodule S M) :
    MS.toRightSigmaModule =
      { sigmaHat := MS.sigmaHat
        tauHat := MS.tauHat
        sigmaHat_op_smul := MS.sigmaHat_op_smul
        tauHat_op_smul := MS.tauHat_op_smul } := by rfl

/-- `toRightSigmaModule` preserves `sigmaHat`. -/
@[simp] theorem toRightSigmaModule_sigmaHat (MS : SigmaBimodule S M) (a : I) :
    MS.toRightSigmaModule.sigmaHat a = MS.sigmaHat a := by rfl

/-- `toRightSigmaModule` preserves `tauHat`. -/
@[simp] theorem toRightSigmaModule_tauHat (MS : SigmaBimodule S M) (a : I) :
    MS.toRightSigmaModule.tauHat a = MS.tauHat a := by rfl

end SigmaBimodule

namespace LeftSigmaModule

variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommGroup M] [Module K M] [Module A M]

/-- The difference operator $\hat{\delta}_a = \hat{\tau}_a - \hat{\sigma}_a$ on a left
$\Sigma$-module. -/
def deltaHat (MS : LeftSigmaModule S M) (a : I) : M →ₗ[K] M := MS.tauHat a - MS.sigmaHat a

/-- Definitional characterization of `LeftSigmaModule.deltaHat`. -/
theorem deltaHat_def (MS : LeftSigmaModule S M) (a : I) :
    MS.deltaHat a = MS.tauHat a - MS.sigmaHat a := by rfl

/-- Evaluating `MS.deltaHat a` at `m` yields `MS.tauHat a m - MS.sigmaHat a m`. -/
@[simp] theorem deltaHat_apply (MS : LeftSigmaModule S M) (a : I) (m : M) :
    MS.deltaHat a m = MS.tauHat a m - MS.sigmaHat a m := by rfl

end LeftSigmaModule

namespace RightSigmaModule

variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  {S : SigmaTauAlgebra K A I} {M : Type*} [AddCommGroup M] [Module K M] [Module Aᵐᵒᵖ M]

/-- The difference operator $\hat{\delta}_a = \hat{\tau}_a - \hat{\sigma}_a$ on a right
$\Sigma$-module. -/
def deltaHat (MS : RightSigmaModule S M) (a : I) : M →ₗ[K] M := MS.tauHat a - MS.sigmaHat a

/-- Definitional characterization of `RightSigmaModule.deltaHat`. -/
theorem deltaHat_def (MS : RightSigmaModule S M) (a : I) :
    MS.deltaHat a = MS.tauHat a - MS.sigmaHat a := by rfl

/-- Evaluating `MS.deltaHat a` at `m` yields `MS.tauHat a m - MS.sigmaHat a m`. -/
@[simp] theorem deltaHat_apply (MS : RightSigmaModule S M) (a : I) (m : M) :
    MS.deltaHat a m = MS.tauHat a m - MS.sigmaHat a m := by rfl

end RightSigmaModule

end SigmaModules

/-! ### Free $\Sigma$-modules (Example 4.6) -/

section FreeSigmaModules
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  (S : SigmaTauAlgebra K A I)

/-- The canonical free left $\Sigma$-module structure on `ι → A`, acting coordinatewise by
`S.sigma a` and `S.tau a` (Example 4.6). -/
def freeLeftSigmaModule (ι : Type*) : LeftSigmaModule S (ι → A) where
  sigmaHat a :=
    { toFun := fun m i ↦ S.sigma a (m i)
      map_add' := fun m₁ m₂ ↦ funext fun i ↦ map_add (S.sigma a) (m₁ i) (m₂ i)
      map_smul' := fun r m ↦ funext fun i ↦ map_smul (S.sigma a) r (m i) }
  tauHat a :=
    { toFun := fun m i ↦ S.tau a (m i)
      map_add' := fun m₁ m₂ ↦ funext fun i ↦ map_add (S.tau a) (m₁ i) (m₂ i)
      map_smul' := fun r m ↦ funext fun i ↦ map_smul (S.tau a) r (m i) }
  sigmaHat_smul a f m := funext fun i ↦ map_mul (S.sigma a) f (m i)
  tauHat_smul a f m := funext fun i ↦ map_mul (S.tau a) f (m i)

/-- Evaluating `sigmaHat` on `freeLeftSigmaModule S ι`. -/
@[simp] theorem freeLeftSigmaModule_sigmaHat_apply (ι : Type*) (a : I) (m : ι → A) (i : ι) :
    (freeLeftSigmaModule S ι).sigmaHat a m i = S.sigma a (m i) := by rfl

/-- Evaluating `tauHat` on `freeLeftSigmaModule S ι`. -/
@[simp] theorem freeLeftSigmaModule_tauHat_apply (ι : Type*) (a : I) (m : ι → A) (i : ι) :
    (freeLeftSigmaModule S ι).tauHat a m i = S.tau a (m i) := by rfl

/-- The canonical free right $\Sigma$-module structure on `ι → A` (Example 4.6). -/
def freeRightSigmaModule (ι : Type*) : RightSigmaModule S (ι → A) where
  sigmaHat a := (freeLeftSigmaModule S ι).sigmaHat a
  tauHat a := (freeLeftSigmaModule S ι).tauHat a
  sigmaHat_op_smul a f m := funext fun i ↦ map_mul (S.sigma a) (m i) f
  tauHat_op_smul a f m := funext fun i ↦ map_mul (S.tau a) (m i) f

/-- Evaluating `sigmaHat` on `freeRightSigmaModule S ι`. -/
@[simp] theorem freeRightSigmaModule_sigmaHat_apply (ι : Type*) (a : I) (m : ι → A) (i : ι) :
    (freeRightSigmaModule S ι).sigmaHat a m i = S.sigma a (m i) := by rfl

/-- Evaluating `tauHat` on `freeRightSigmaModule S ι`. -/
@[simp] theorem freeRightSigmaModule_tauHat_apply (ι : Type*) (a : I) (m : ι → A) (i : ι) :
    (freeRightSigmaModule S ι).tauHat a m i = S.tau a (m i) := by rfl

/-- The canonical free $\Sigma$-bimodule structure on `ι → A` (Example 4.6). -/
def freeSigmaBimodule (ι : Type*) : SigmaBimodule S (ι → A) where
  toLeftSigmaModule := freeLeftSigmaModule S ι
  sigmaHat_op_smul := (freeRightSigmaModule S ι).sigmaHat_op_smul
  tauHat_op_smul := (freeRightSigmaModule S ι).tauHat_op_smul

/-- Evaluating `sigmaHat` on `freeSigmaBimodule S ι`. -/
@[simp] theorem freeSigmaBimodule_sigmaHat_apply (ι : Type*) (a : I) (m : ι → A) (i : ι) :
    (freeSigmaBimodule S ι).sigmaHat a m i = S.sigma a (m i) := by rfl

/-- Evaluating `tauHat` on `freeSigmaBimodule S ι`. -/
@[simp] theorem freeSigmaBimodule_tauHat_apply (ι : Type*) (a : I) (m : ι → A) (i : ι) :
    (freeSigmaBimodule S ι).tauHat a m i = S.tau a (m i) := by rfl

/-- Specialization of `freeLeftSigmaModule` to $A^n = (\mathrm{Fin}\,n \to A)$ (Example 4.6). -/
def freeLeftSigmaModuleFin (n : ℕ) : LeftSigmaModule S (Fin n → A) :=
  freeLeftSigmaModule S (Fin n)

/-- `freeLeftSigmaModuleFin` equals `freeLeftSigmaModule S (Fin n)`. -/
theorem freeLeftSigmaModuleFin_def (n : ℕ) :
    freeLeftSigmaModuleFin S n = freeLeftSigmaModule S (Fin n) := by rfl

/-- The canonical free left $\Sigma$-module structure on `A` itself. -/
def selfLeftSigmaModule : LeftSigmaModule S A where
  sigmaHat a := (S.sigma a).toLinearMap
  tauHat a := (S.tau a).toLinearMap
  sigmaHat_smul a f m := map_mul (S.sigma a) f m
  tauHat_smul a f m := map_mul (S.tau a) f m

/-- Evaluating `sigmaHat` on `selfLeftSigmaModule S`. -/
@[simp] theorem selfLeftSigmaModule_sigmaHat_apply (a : I) (m : A) :
    (selfLeftSigmaModule S).sigmaHat a m = S.sigma a m := by rfl

/-- Evaluating `tauHat` on `selfLeftSigmaModule S`. -/
@[simp] theorem selfLeftSigmaModule_tauHat_apply (a : I) (m : A) :
    (selfLeftSigmaModule S).tauHat a m = S.tau a m := by rfl

/-- The canonical free right $\Sigma$-module structure on `A` itself. -/
def selfRightSigmaModule : RightSigmaModule S A where
  sigmaHat a := (S.sigma a).toLinearMap
  tauHat a := (S.tau a).toLinearMap
  sigmaHat_op_smul a f m := map_mul (S.sigma a) m f
  tauHat_op_smul a f m := map_mul (S.tau a) m f

/-- Evaluating `sigmaHat` on `selfRightSigmaModule S`. -/
@[simp] theorem selfRightSigmaModule_sigmaHat_apply (a : I) (m : A) :
    (selfRightSigmaModule S).sigmaHat a m = S.sigma a m := by rfl

/-- Evaluating `tauHat` on `selfRightSigmaModule S`. -/
@[simp] theorem selfRightSigmaModule_tauHat_apply (a : I) (m : A) :
    (selfRightSigmaModule S).tauHat a m = S.tau a m := by rfl

/-- The canonical free $\Sigma$-bimodule structure on `A` itself. -/
def selfSigmaBimodule : SigmaBimodule S A where
  toLeftSigmaModule := selfLeftSigmaModule S
  sigmaHat_op_smul := (selfRightSigmaModule S).sigmaHat_op_smul
  tauHat_op_smul := (selfRightSigmaModule S).tauHat_op_smul

/-- Evaluating `sigmaHat` on `selfSigmaBimodule S`. -/
@[simp] theorem selfSigmaBimodule_sigmaHat_apply (a : I) (m : A) :
    (selfSigmaBimodule S).sigmaHat a m = S.sigma a m := by rfl

/-- Evaluating `tauHat` on `selfSigmaBimodule S`. -/
@[simp] theorem selfSigmaBimodule_tauHat_apply (a : I) (m : A) :
    (selfSigmaBimodule S).tauHat a m = S.tau a m := by rfl

end FreeSigmaModules

/-! ### Matrix $(\sigma,\tau)$-algebra and projective non-free $\Sigma$-modules (Example 4.7) -/

section MatrixExample

section GeneralMatrices
variable {K ι I : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Inner conjugation algebra endomorphism $A \mapsto u A u^{-1}$ on `Matrix ι ι K`. -/
def matrixConjAlgHom (u : (Matrix ι ι K)ˣ) : Matrix ι ι K →ₐ[K] Matrix ι ι K where
  toFun A := (u : Matrix ι ι K) * A * (↑u⁻¹ : Matrix ι ι K)
  map_one' := by simp only [mul_one, Units.mul_inv]
  map_mul' A B := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp only [mul_zero, zero_mul]
  map_add' A B := by simp only [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_one, Units.mul_inv]

/-- Definitional formula for `matrixConjAlgHom`. -/
theorem matrixConjAlgHom_def (u : (Matrix ι ι K)ˣ) :
    (matrixConjAlgHom u : Matrix ι ι K → Matrix ι ι K) =
      fun A ↦ (u : Matrix ι ι K) * A * (↑u⁻¹ : Matrix ι ι K) := by rfl

/-- Evaluating `matrixConjAlgHom u` at `A` gives `u * A * u⁻¹`. -/
@[simp]
theorem matrixConjAlgHom_apply (u : (Matrix ι ι K)ˣ) (A : Matrix ι ι K) :
    matrixConjAlgHom u A = (u : Matrix ι ι K) * A * (↑u⁻¹ : Matrix ι ι K) := by rfl

/-- Commuting invertible matrices induce commuting conjugation endomorphisms. -/
theorem matrixConjAlgHom_comm {u v : (Matrix ι ι K)ˣ}
    (huv : Commute (u : Matrix ι ι K) (v : Matrix ι ι K)) (A : Matrix ι ι K) :
    matrixConjAlgHom u (matrixConjAlgHom v A) = matrixConjAlgHom v (matrixConjAlgHom u A) := by
  have hinv : (↑v⁻¹ : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K) =
      (↑u⁻¹ : Matrix ι ι K) * (↑v⁻¹ : Matrix ι ι K) := by
    have hvu : v * u = u * v := Units.ext huv.symm
    have hinv_eq : (v * u)⁻¹ = (u * v)⁻¹ := congrArg (·⁻¹) hvu
    simpa only [Units.val_mul, mul_inv_rev] using (congrArg Units.val hinv_eq).symm
  calc matrixConjAlgHom u (matrixConjAlgHom v A)
      = ((u : Matrix ι ι K) * (v : Matrix ι ι K)) * A *
          ((↑v⁻¹ : Matrix ι ι K) * (↑u⁻¹ : Matrix ι ι K)) := by
        rw [matrixConjAlgHom_apply, matrixConjAlgHom_apply]
        simp only [mul_assoc]
    _ = ((v : Matrix ι ι K) * (u : Matrix ι ι K)) * A *
          ((↑u⁻¹ : Matrix ι ι K) * (↑v⁻¹ : Matrix ι ι K)) := by
        rw [huv, hinv]
    _ = matrixConjAlgHom v (matrixConjAlgHom u A) := by
        rw [matrixConjAlgHom_apply, matrixConjAlgHom_apply]
        simp only [mul_assoc]

/-- The matrix $(\sigma,\tau)$-algebra of Example 4.7 with $\sigma_a(A) = U_a A U_a^{-1}$,
$\tau_a = \mathrm{id}$, and $X_a(A) = A - \sigma_a(A)$. -/
def matrixExampleAlgebra (U : I → (Matrix ι ι K)ˣ) :
    SigmaTauAlgebra K (Matrix ι ι K) I where
  sigma a := matrixConjAlgHom (U a)
  tau _ := AlgHom.id K (Matrix ι ι K)
  der a := deltaDerivation (matrixConjAlgHom (U a)) (AlgHom.id K (Matrix ι ι K))

/-- Evaluating `sigma` on `matrixExampleAlgebra U`. -/
@[simp] theorem matrixExampleAlgebra_sigma (U : I → (Matrix ι ι K)ˣ) (a : I) :
    (matrixExampleAlgebra U).sigma a = matrixConjAlgHom (U a) := by rfl

/-- Evaluating `tau` on `matrixExampleAlgebra U`. -/
@[simp] theorem matrixExampleAlgebra_tau (U : I → (Matrix ι ι K)ˣ) (a : I) :
    (matrixExampleAlgebra U).tau a = AlgHom.id K (Matrix ι ι K) := by rfl

/-- Evaluating `der` on `matrixExampleAlgebra U`. -/
@[simp] theorem matrixExampleAlgebra_der_apply (U : I → (Matrix ι ι K)ˣ) (a : I)
    (A : Matrix ι ι K) :
    (matrixExampleAlgebra U).der a A =
      A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) := by
  change deltaDerivation (matrixConjAlgHom (U a)) (AlgHom.id K (Matrix ι ι K)) A = _
  rw [deltaDerivation_apply, AlgHom.coe_id, id_eq, matrixConjAlgHom_apply]

/-- Every `matrixExampleAlgebra U` is symmetric since each `X_a` is a difference derivation. -/
theorem isSymmetric_matrixExampleAlgebra (U : I → (Matrix ι ι K)ˣ) :
    (matrixExampleAlgebra U).IsSymmetric :=
  fun a ↦ isSymmetric_deltaDerivation (matrixConjAlgHom (U a)) (AlgHom.id K (Matrix ι ι K))

/-- When `[U_a, U_b] = 0`, the derivations `X_a` and `X_b` commute under composition. -/
theorem matrixExampleAlgebra_der_comm {U : I → (Matrix ι ι K)ˣ}
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K))
    (a b : I) (A : Matrix ι ι K) :
    (matrixExampleAlgebra U).der a ((matrixExampleAlgebra U).der b A) =
      (matrixExampleAlgebra U).der b ((matrixExampleAlgebra U).der a A) := by
  have h1 (x : I) (X : Matrix ι ι K) :
      (matrixExampleAlgebra U).der x X = X - matrixConjAlgHom (U x) X := by
    rw [matrixExampleAlgebra_der_apply, matrixConjAlgHom_apply]
  rw [h1 b A, h1 a (A - matrixConjAlgHom (U b) A), h1 a A,
    h1 b (A - matrixConjAlgHom (U a) A), map_sub, map_sub, matrixConjAlgHom_comm (hcomm a b)]
  abel

/-- Right multiplication `X ↦ X * p` as a left `Matrix ι ι K`-linear endomorphism. -/
def matrixRightMulLinearMap (p : Matrix ι ι K) :
    Matrix ι ι K →ₗ[Matrix ι ι K] Matrix ι ι K where
  toFun X := X * p
  map_add' X Y := add_mul X Y p
  map_smul' C X := by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc]

/-- Definitional formula for `matrixRightMulLinearMap`. -/
theorem matrixRightMulLinearMap_def (p : Matrix ι ι K) :
    (matrixRightMulLinearMap p : Matrix ι ι K → Matrix ι ι K) = fun X ↦ X * p := by rfl

/-- Evaluating `matrixRightMulLinearMap p` at `X` yields `X * p`. -/
@[simp] theorem matrixRightMulLinearMap_apply (p X : Matrix ι ι K) :
    matrixRightMulLinearMap p X = X * p := by rfl

/-- The left `Matrix ι ι K`-submodule $M_\iota(K)p = \{ B p \mid B \in M_\iota(K) \}$. -/
def matrixProjModule (p : Matrix ι ι K) : Submodule (Matrix ι ι K) (Matrix ι ι K) :=
  LinearMap.range (matrixRightMulLinearMap p)

/-- Definitional characterization of `matrixProjModule`. -/
theorem matrixProjModule_def (p : Matrix ι ι K) :
    matrixProjModule p = LinearMap.range (matrixRightMulLinearMap p) := by rfl

/-- Membership in `matrixProjModule p` means lying in the left ideal generated on the right by
`p`. -/
@[simp] theorem mem_matrixProjModule_iff (p X : Matrix ι ι K) :
    X ∈ matrixProjModule p ↔ ∃ B : Matrix ι ι K, B * p = X := by
  simp only [matrixProjModule_def, LinearMap.mem_range, matrixRightMulLinearMap_apply]

/-- Any right multiple `B * p` lies in `matrixProjModule p`. -/
theorem mul_mem_matrixProjModule (p B : Matrix ι ι K) : B * p ∈ matrixProjModule p :=
  (mem_matrixProjModule_iff p (B * p)).mpr ⟨B, rfl⟩

/-- When `p` is idempotent (`p * p = p`), `X ∈ matrixProjModule p` iff `X * p = X`. -/
theorem mem_matrixProjModule_iff_mul_eq {p : Matrix ι ι K} (hp : p * p = p)
    (X : Matrix ι ι K) : X ∈ matrixProjModule p ↔ X * p = X := by
  rw [mem_matrixProjModule_iff]
  exact ⟨fun ⟨B, hB⟩ ↦ by rw [← hB, mul_assoc, hp], fun hX ↦ ⟨X, hX⟩⟩

/-- The left $\Sigma$-module structure on `matrixProjModule p` with
$\hat{\sigma}_a(A) = \sigma_a(A)p$ and $\hat{\tau}_a(A) = Ap$ (Example 4.7). -/
def matrixProjSigmaModule (U : I → (Matrix ι ι K)ˣ) (p : Matrix ι ι K) :
    LeftSigmaModule (matrixExampleAlgebra U) (matrixProjModule p) where
  sigmaHat a :=
    { toFun := fun A ↦ ⟨matrixConjAlgHom (U a) A.1 * p, mul_mem_matrixProjModule p _⟩
      map_add' := fun A B ↦ Subtype.ext (by simp [map_add, add_mul])
      map_smul' := fun r A ↦ Subtype.ext (by
        change matrixConjAlgHom (U a) (r • A.1) * p = r • (matrixConjAlgHom (U a) A.1 * p)
        rw [map_smul, Algebra.smul_mul_assoc]) }
  tauHat _ :=
    { toFun := fun A ↦ ⟨A.1 * p, mul_mem_matrixProjModule p A.1⟩
      map_add' := fun A B ↦ Subtype.ext (add_mul A.1 B.1 p)
      map_smul' := fun r A ↦ Subtype.ext (by
        change (r • A.1) * p = r • (A.1 * p); rw [Algebra.smul_mul_assoc]) }
  sigmaHat_smul a f A := Subtype.ext (by
    simp only [SetLike.val_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      matrixExampleAlgebra_sigma, map_mul, mul_assoc])
  tauHat_smul a f A := Subtype.ext (by
    simp only [SetLike.val_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      matrixExampleAlgebra_tau, AlgHom.coe_id, id_eq, mul_assoc])

/-- Evaluating `sigmaHat` on `matrixProjSigmaModule U p`. -/
@[simp] theorem matrixProjSigmaModule_sigmaHat_apply (U : I → (Matrix ι ι K)ˣ)
    (p : Matrix ι ι K) (a : I) (A : matrixProjModule p) :
    (((matrixProjSigmaModule U p).sigmaHat a A : matrixProjModule p) : Matrix ι ι K) =
      matrixConjAlgHom (U a) (A : Matrix ι ι K) * p := by rfl

/-- Evaluating `tauHat` on `matrixProjSigmaModule U p`. -/
@[simp] theorem matrixProjSigmaModule_tauHat_apply (U : I → (Matrix ι ι K)ˣ)
    (p : Matrix ι ι K) (a : I) (A : matrixProjModule p) :
    (((matrixProjSigmaModule U p).tauHat a A : matrixProjModule p) : Matrix ι ι K) =
      (A : Matrix ι ι K) * p := by rfl

/-- When `p` is idempotent, `tauHat` on `matrixProjSigmaModule U p` is the identity. -/
theorem matrixProjSigmaModule_tauHat_eq_id (U : I → (Matrix ι ι K)ˣ) {p : Matrix ι ι K}
    (hp : p * p = p) (a : I) :
    (matrixProjSigmaModule U p).tauHat a = LinearMap.id := by
  refine LinearMap.ext fun A ↦ Subtype.ext ?_
  rw [matrixProjSigmaModule_tauHat_apply, LinearMap.id_apply]
  exact (mem_matrixProjModule_iff_mul_eq hp A.1).1 A.2

/-- Any idempotent matrix `p * p = p` yields a projective left `Matrix ι ι K`-module. -/
theorem projective_matrixProjModule_of_idempotent {p : Matrix ι ι K} (hp : p * p = p) :
    Module.Projective (Matrix ι ι K) (matrixProjModule p) := by
  refine Module.Projective.of_split (matrixProjModule p).subtype
    (matrixRightMulLinearMap p).rangeRestrict ?_
  exact LinearMap.ext fun ⟨X, hX⟩ ↦ Subtype.ext ((mem_matrixProjModule_iff_mul_eq hp X).1 hX)

end GeneralMatrices

section ComplexMatrices

private theorem vecMulVec_star_mul_self {N : ℕ} {v₀ : Fin N → ℂ} (hv₀ : v₀ ⬝ᵥ star v₀ = 1) :
    Matrix.vecMulVec v₀ (star v₀) * Matrix.vecMulVec v₀ (star v₀) =
      Matrix.vecMulVec v₀ (star v₀) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm _ v₀, hv₀, one_smul]

/-- The canonical left `Matrix (Fin N) (Fin N) ℂ`-linear isomorphism
$\mathrm{Mat}_N(\mathbb{C}) p \simeq \mathbb{C}^N$ for $p = v_0 v_0^\dagger$ with
$v_0 \cdot \overline{v_0} = 1$, sending $X \mapsto X v_0$ with inverse
$w \mapsto w v_0^\dagger$ (Example 4.7). -/
def matrixProjModuleEquiv {N : ℕ} {v₀ : Fin N → ℂ} (hv₀ : v₀ ⬝ᵥ star v₀ = 1) :
    matrixProjModule (Matrix.vecMulVec v₀ (star v₀)) ≃ₗ[Matrix (Fin N) (Fin N) ℂ]
      (Fin N → ℂ) where
  toFun X := Matrix.mulVec X.1 v₀
  invFun w := ⟨Matrix.vecMulVec w (star v₀),
    (mem_matrixProjModule_iff _ _).mpr ⟨Matrix.vecMulVec w (star v₀), by
      rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm _ v₀, hv₀, one_smul]⟩⟩
  map_add' X Y := Matrix.add_mulVec X.1 Y.1 v₀
  map_smul' C X := by
    simp only [SetLike.val_smul, Matrix.smul_eq_mulVec, smul_eq_mul, RingHom.id_apply,
      Matrix.mulVec_mulVec]
  left_inv X := Subtype.ext (by
    dsimp only
    have hmul : X.1 * Matrix.vecMulVec v₀ (star v₀) = X.1 :=
      (mem_matrixProjModule_iff_mul_eq (vecMulVec_star_mul_self hv₀) X.1).1 X.2
    rw [← Matrix.mul_vecMulVec, hmul])
  right_inv w := by
    dsimp only; rw [Matrix.vecMulVec_mulVec, dotProduct_comm _ v₀, hv₀, op_one, one_smul]

/-- Evaluating `matrixProjModuleEquiv hv₀` at `X` gives `Matrix.mulVec X v₀`. -/
@[simp] theorem matrixProjModuleEquiv_apply {N : ℕ} {v₀ : Fin N → ℂ} (hv₀ : v₀ ⬝ᵥ star v₀ = 1)
    (X : matrixProjModule (Matrix.vecMulVec v₀ (star v₀))) :
    matrixProjModuleEquiv hv₀ X = Matrix.mulVec (X : Matrix (Fin N) (Fin N) ℂ) v₀ := by rfl

/-- Evaluating `(matrixProjModuleEquiv hv₀).symm` at `w` gives `vecMulVec w (star v₀)`. -/
@[simp] theorem matrixProjModuleEquiv_symm_apply {N : ℕ} {v₀ : Fin N → ℂ}
    (hv₀ : v₀ ⬝ᵥ star v₀ = 1) (w : Fin N → ℂ) :
    ((matrixProjModuleEquiv hv₀).symm w : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.vecMulVec w (star v₀) := by rfl

/-- For any `N : ℕ` and unit vector `v₀ : Fin N → ℂ`, $\mathrm{Mat}_N(\mathbb{C}) p$ is a
projective left `Matrix (Fin N) (Fin N) ℂ`-module (Example 4.7). -/
theorem projective_matrixProjModule {N : ℕ} {v₀ : Fin N → ℂ} (hv₀ : v₀ ⬝ᵥ star v₀ = 1) :
    Module.Projective (Matrix (Fin N) (Fin N) ℂ)
      (matrixProjModule (Matrix.vecMulVec v₀ (star v₀))) :=
  projective_matrixProjModule_of_idempotent (vecMulVec_star_mul_self hv₀)

/-- Given a unit vector `v₀ : Fin N → ℂ`, $\mathbb{C}^N$ is a projective left
`Matrix (Fin N) (Fin N) ℂ`-module via `matrixProjModuleEquiv` (Example 4.7). -/
theorem projective_fin_complex_of_unit {N : ℕ} {v₀ : Fin N → ℂ} (hv₀ : v₀ ⬝ᵥ star v₀ = 1) :
    Module.Projective (Matrix (Fin N) (Fin N) ℂ) (Fin N → ℂ) := by
  have := projective_matrixProjModule hv₀
  exact Module.Projective.of_equiv' (matrixProjModuleEquiv hv₀)

/-- For every `N : ℕ`, $\mathbb{C}^N$ is a projective left `Matrix (Fin N) (Fin N) ℂ`-module
(Example 4.7). -/
theorem projective_fin_complex (N : ℕ) :
    Module.Projective (Matrix (Fin N) (Fin N) ℂ) (Fin N → ℂ) := by
  cases N with
  | zero => infer_instance
  | succ k =>
    let v₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    have hv₀ : v₀ ⬝ᵥ star v₀ = 1 := by
      rw [single_dotProduct, one_mul, Pi.star_apply]
      simp only [v₀, Pi.single_eq_same, star_one]
    exact projective_fin_complex_of_unit hv₀

/-- For `N ≥ 2`, $\mathbb{C}^N$ is not a free left `Matrix (Fin N) (Fin N) ℂ`-module, since any
free basis element would embed $M_N(\mathbb{C})$ `ℂ`-linearly into $\mathbb{C}^N$, forcing
$N^2 \le N$ (Example 4.7). -/
theorem not_free_fin_complex {N : ℕ} (hN : 2 ≤ N) :
    ¬ Module.Free (Matrix (Fin N) (Fin N) ℂ) (Fin N → ℂ) := by
  intro hfree
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N → ℂ) := Pi.nontrivial
  let b := Module.Free.chooseBasis (Matrix (Fin N) (Fin N) ℂ) (Fin N → ℂ)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty
    (Module.Free.ChooseBasisIndex (Matrix (Fin N) (Fin N) ℂ) (Fin N → ℂ)))
  let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] (Fin N → ℂ) :=
    (b.repr.symm.toLinearMap.comp (Finsupp.lsingle i₀)).restrictScalars ℂ
  have hinj : Function.Injective f := by
    change Function.Injective (fun A ↦ b.repr.symm (Finsupp.single i₀ A))
    exact b.repr.symm.injective.comp (Finsupp.single_injective i₀)
  have hle : Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) ≤ Module.finrank ℂ (Fin N → ℂ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_matrix, Module.finrank_self, Module.finrank_fin_fun,
    Fintype.card_fin, mul_one] at hle
  nlinarith

/-- For `N ≥ 2` and any unit vector `v₀ : Fin N → ℂ`, the projective $\Sigma$-module
$\mathrm{Mat}_N(\mathbb{C}) p$ is not a free left `Matrix (Fin N) (Fin N) ℂ`-module
(Example 4.7). -/
theorem not_free_matrixProjModule {N : ℕ} (hN : 2 ≤ N) {v₀ : Fin N → ℂ}
    (hv₀ : v₀ ⬝ᵥ star v₀ = 1) :
    ¬ Module.Free (Matrix (Fin N) (Fin N) ℂ)
      (matrixProjModule (Matrix.vecMulVec v₀ (star v₀))) := fun hfree ↦
  not_free_fin_complex hN (Module.Free.of_equiv' hfree (matrixProjModuleEquiv hv₀))

/-- Sharpness of `2 ≤ N` in Example 4.7: for `N = 1`, `M_1(ℂ) p ≃ ℂ¹` is free of rank `1` over
`M_1(ℂ)`. -/
theorem free_matrixProjModule_one {v₀ : Fin 1 → ℂ} (hv₀ : v₀ ⬝ᵥ star v₀ = 1) :
    Module.Free (Matrix (Fin 1) (Fin 1) ℂ)
      (matrixProjModule (Matrix.vecMulVec v₀ (star v₀))) := by
  let e : (Fin 1 → ℂ) ≃ₗ[Matrix (Fin 1) (Fin 1) ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun w ↦ Matrix.of fun _ _ ↦ w 0
      invFun := fun A _ ↦ A 0 0
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun A w ↦ by
        ext i j; fin_cases i; fin_cases j
        rw [RingHom.id_apply, smul_eq_mul, Matrix.mul_apply]
        simp [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct]
      left_inv := fun w ↦ by ext i; fin_cases i; rfl
      right_inv := fun A ↦ by ext i j; fin_cases i; fin_cases j; rfl }
  exact Module.Free.of_equiv' (Module.Free.self (Matrix (Fin 1) (Fin 1) ℂ))
    ((matrixProjModuleEquiv hv₀).trans e).symm

end ComplexMatrices

end MatrixExample

end Papers.arxiv_2304_08918

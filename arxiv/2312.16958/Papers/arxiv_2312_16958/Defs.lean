module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta,
   "Set-theoretical solutions to the pentagon equation: a survey",
   arXiv:2312.16958 (cimart_16958.tex), https://arxiv.org/abs/2312.16958
   (Communications in Mathematics 33(3), 2025, DOI: https://doi.org/10.46298/cm.12763).
   Original paper copyright (c) 2023-2025 Marzia Mazzotta, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holders is implied. See README.md. -/

public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Foundations of Set-Theoretical Solutions to the Pentagon Equation

This module formalizes the foundational definitions, algebraic characterizations, morphisms,
constructions, concrete examples, and monoid structural identities for linear and set-theoretical
solutions to the pentagon equation from the Introduction, Section 1, and Section 5 of
Marzia Mazzotta, *Set-theoretical solutions to the pentagon equation: a survey*
(`arXiv:2312.16958`, `cimart_16958.tex`).

## Main declarations

- `IsPESolution`, `isPESolution_prodMk_iff`, `peMap`, `IsPESolutionTheta`,
  `isPESolution_peMap_iff`, `PESolution`: set-theoretical pentagon equation
  $s_{23} s_{13} s_{12} = s_{12} s_{23}$, its characterization in terms of associativity together
  with identities `(P1)` and `(P2)`, and bundled semigroup PE solutions.
- `linearMap12`, `linearMap23`, `linearSwap23`, `linearMap13`, `IsLinearPESolution`,
  `pullbackLinearMap`, `piTensorPiEquiv`, `pullbackTensorMap`,
  `IsPESolution.isLinearPESolution_pullback`, `isLinearPESolution_pullbackTensorMap_iff`:
  the linear pentagon equation $S_{12} S_{13} S_{23} = S_{23} S_{12}$ on
  $(V \otimes_F V) \otimes_F V$ and the Kashaev--Sergeev pullback operator on
  $F^{X \times X} \simeq F^X \otimes_F F^X$.
- `PESolution.IsInvolutive`, `PESolution.IsIdempotent`, `PESolution.IsNondegenerate`,
  `IsCommutativeMap`, `IsCocommutativeMap`, `PESolution.IsCommutative`,
  `PESolution.IsCocommutative`, `PESolution.prod`: solution classes, equational
  characterizations, and Cartesian products of PE solutions.
- `PESolution.Equiv`, `PESolution.Isomorphic`: isomorphisms of PE solutions, equivalence with
  intertwining bijections $(\psi \times \psi) \circ s = t \circ (\psi \times \psi)$, and
  invariance of all main solution classes.
- `oppositeEquiv`, `isPESolution_oppositeEquiv_iff`: the opposite bijective PE solution
  $s^{\mathrm{op}} = \tau \circ s^{-1} \circ \tau$.
- `militaruMap`, `endomorphismSol`, `kacTakesakiSol`, `NullThree`, `nullThreeSol`,
  `permExpGroupSol`: foundational families of examples and their properties.
- `PESolution.isIdempotentElem_theta_one`, `PESolution.theta_one_eq_comp`,
  `PESolution.theta_one_eq_mul_self`, `PESolution.theta_one_mem_rightMul`,
  `PESolution.theta_eq_theta_theta_one_comp`: elementary monoid identities for $\theta_x$ and
  $\theta_1$.

## Source correspondence

References in `cimart_16958.tex`:
- Introduction (lines 54--70): `linearMap12`, `linearMap23`, `linearSwap23`, `linearMap13`,
  `IsLinearPESolution`, `pullbackLinearMap`, `piTensorPiEquiv`, `pullbackTensorMap`,
  `IsPESolution`, `IsPESolution.isLinearPESolution_pullback`,
  `isLinearPESolution_pullbackTensorMap_iff`.
- Introduction (lines 70--76) and Section 1, `\label{p_two}` (lines 100--105):
  `isPESolution_prodMk_iff`, `peMap`, `IsPESolutionTheta`, `isPESolution_peMap_iff`, `PESolution`,
  `PESolution.IsInvolutive`, `PESolution.IsIdempotent`, `PESolution.IsNondegenerate`.
- Section 1, Definition 1.1 (lines 106--109): `PESolution.Equiv`,
  `PESolution.prodMap_comp_toMap_iff`, `PESolution.Equiv.ofEquiv`, `PESolution.Isomorphic`.
- Section 1, Example 1.2, `\label{exsKey}` (lines 113--127) and Kac--Takesaki solution (line 171):
  - Item 1: `militaruMap`, `isPESolution_militaruMap`,
    `militaruMap_comp_self`, `isQYBESolution_militaruMap`, `isCommutativeMap_militaruMap`,
    `isCocommutativeMap_militaruMap`.
  - Item 2: `endomorphismSol`, `isNondegenerate_endomorphismSol_iff`, `kacTakesakiSol`.
  - Item 3: `NullThree`, `nullThreeSol`, `isIdempotent_and_isNondegenerate_nullThreeSol`.
  - Item 4: `perm_pow_val_add_two_induction`, `permExpGroupSol`, `bijective_permExpGroupSol`,
    `isInvolutive_permExpGroupSol_iff`, `permExpGroupSol_involutive_counterexample`.
- Section 1, opposite PE solution (line 142): `oppositeEquiv`, `oppositeEquiv_oppositeEquiv`,
  `isPESolution_oppositeEquiv_iff`.
- Section 1, Lemma 1.7, `\label{prop_monoid}` (lines 188--197):
  `PESolution.isIdempotentElem_theta_one`, `PESolution.theta_one_eq_comp`,
  `PESolution.theta_theta_one_apply`, `PESolution.theta_one_eq_mul_self`,
  `PESolution.theta_one_mem_rightMul`, `PESolution.theta_eq_theta_theta_one_comp`,
  `PESolution.theta_theta_one_theta_apply`.
- Section 5, Definition 5.1 and equational characterizations (lines 571--583):
  `IsCommutativeMap`, `IsCocommutativeMap`, `PESolution.IsCommutative`,
  `PESolution.IsCocommutative`, `PESolution.isCommutative_iff_eqns`,
  `PESolution.isCocommutative_iff_eqns`.

## Formalization Notes

- Section 1, Example 1.2(4) (`\label{exsKey}`, lines 121--125): on $S = E \times G$ with
  $E = \{1, \dots, n\}$ a left-zero semigroup and $\sigma \in \mathrm{Sym}(n)$ satisfying
  $\sigma^{\sigma(i) + 1} = \sigma^i$ for all $i \in E$ (modeled on `Fin n` via
  $i \mapsto i.\mathrm{val} + 1$, so $\sigma(i) + 1$ corresponds to $(\sigma(i)).\mathrm{val} + 2$),
  the bijective PE solution $s((i, a), (j, b)) = ((i, ab), (\sigma^i(j), b))$ does not require $G$
  to have finite exponent, and for $n \ge 1$ it is involutive if and only if
  $(\forall b \in G,\, b^2 = 1) \wedge \sigma^2 = 1$ (`isInvolutive_permExpGroupSol_iff`), rather
  than requiring $G$ to have exponent $2$ and $\sigma$ to have order $2$. In particular, for
  $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ (which has exponent $2$), $n = 2$, and
  $\sigma = 1 \in \mathrm{Sym}(2)$, all assumptions hold and $s$ is involutive while
  $\mathrm{ord}(\sigma) = 1 \neq 2$ (`permExpGroupSol_involutive_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2312_16958

open scoped TensorProduct

/-! ### 1. Set-Theoretical Pentagon Equation and Raw Decomposition -/

section SetTheoreticalPE
variable {X : Type*}

/-- A map $s : X \times X \to X \times X$ is a set-theoretical solution of the pentagon equation
(briefly, a PE solution) if $s_{23} \circ s_{13} \circ s_{12} = s_{12} \circ s_{23}$ on
$X \times X \times X$. -/
def IsPESolution (s : X × X → X × X) : Prop :=
  YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
    YangBaxter.map12 s ∘ YangBaxter.map23 s
lemma isPESolution_def (s : X × X → X × X) :
    IsPESolution s = (YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
      YangBaxter.map12 s ∘ YangBaxter.map23 s) := rfl
@[simp, grind =] lemma isPESolution_iff (s : X × X → X × X) :
    IsPESolution s ↔ YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
      YangBaxter.map12 s ∘ YangBaxter.map23 s := Iff.rfl

/-- Pointwise characterization of `IsPESolution` on triples in
$X \times X \times X$. -/
theorem isPESolution_iff_forall (s : X × X → X × X) :
    IsPESolution s ↔ ∀ x y z : X,
      YangBaxter.map23 s (YangBaxter.map13 s (YangBaxter.map12 s (x, y, z))) =
        YangBaxter.map12 s (YangBaxter.map23 s (x, y, z)) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- The identity map on $X \times X$ is a set-theoretical solution of the pentagon equation. -/
theorem isPESolution_id : IsPESolution (id : X × X → X × X) :=
  (isPESolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- Decomposition characterization of `IsPESolution`: writing
$s(x, y) = (x \cdot y, \theta_x(y))$ for two binary operations `mulOp` and `θ` on $X$, $s$ is a
PE solution if and only if `mulOp` is associative and `θ` satisfies
$\theta_x(y) \cdot \theta_{x \cdot y}(z) = \theta_x(y \cdot z)$ and
$\theta_{\theta_x(y)}(\theta_{x \cdot y}(z)) = \theta_y(z)$ for all $x, y, z \in X$. -/
theorem isPESolution_prodMk_iff (mulOp θ : X → X → X) :
    IsPESolution (fun p : X × X ↦ (mulOp p.1 p.2, θ p.1 p.2)) ↔
      (∀ x y z : X, mulOp (mulOp x y) z = mulOp x (mulOp y z)) ∧
        (∀ x y z : X, mulOp (θ x y) (θ (mulOp x y) z) = θ x (mulOp y z)) ∧
        (∀ x y z : X, θ (θ x y) (θ (mulOp x y) z) = θ y z) := by
  rw [isPESolution_iff_forall]
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun x y z ↦ (h x y z).1, fun x y z ↦ (h x y z).2.1, fun x y z ↦ (h x y z).2.2⟩,
    fun ⟨h1, h2, h3⟩ x y z ↦ ⟨h1 x y z, h2 x y z, h3 x y z⟩⟩

/-- A map $s : X \times X \to X \times X$ is commutative if $s_{12} \circ s_{13} =
s_{13} \circ s_{12}$. -/
def IsCommutativeMap (s : X × X → X × X) : Prop :=
  YangBaxter.map12 s ∘ YangBaxter.map13 s = YangBaxter.map13 s ∘ YangBaxter.map12 s
lemma isCommutativeMap_def (s : X × X → X × X) :
    IsCommutativeMap s =
      (YangBaxter.map12 s ∘ YangBaxter.map13 s = YangBaxter.map13 s ∘ YangBaxter.map12 s) := rfl
@[simp, grind =] lemma isCommutativeMap_iff (s : X × X → X × X) :
    IsCommutativeMap s ↔
      YangBaxter.map12 s ∘ YangBaxter.map13 s = YangBaxter.map13 s ∘ YangBaxter.map12 s := Iff.rfl

/-- Pointwise characterization of `IsCommutativeMap`. -/
theorem isCommutativeMap_iff_forall (s : X × X → X × X) :
    IsCommutativeMap s ↔ ∀ x y z : X,
      YangBaxter.map12 s (YangBaxter.map13 s (x, y, z)) =
        YangBaxter.map13 s (YangBaxter.map12 s (x, y, z)) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- Equivalence between `IsCommutativeMap` and `YangBaxter.IsCommutative`. -/
theorem isCommutativeMap_iff_yangBaxter (s : X × X → X × X) :
    IsCommutativeMap s ↔ YangBaxter.IsCommutative s := by
  rw [isCommutativeMap_iff, YangBaxter.isCommutative_iff]

/-- A map $s : X \times X \to X \times X$ is cocommutative if $s_{13} \circ s_{23} =
s_{23} \circ s_{13}$. -/
def IsCocommutativeMap (s : X × X → X × X) : Prop :=
  YangBaxter.map13 s ∘ YangBaxter.map23 s = YangBaxter.map23 s ∘ YangBaxter.map13 s
lemma isCocommutativeMap_def (s : X × X → X × X) :
    IsCocommutativeMap s =
      (YangBaxter.map13 s ∘ YangBaxter.map23 s = YangBaxter.map23 s ∘ YangBaxter.map13 s) := rfl
@[simp, grind =] lemma isCocommutativeMap_iff (s : X × X → X × X) :
    IsCocommutativeMap s ↔
      YangBaxter.map13 s ∘ YangBaxter.map23 s = YangBaxter.map23 s ∘ YangBaxter.map13 s := Iff.rfl

/-- Pointwise characterization of `IsCocommutativeMap`. -/
theorem isCocommutativeMap_iff_forall (s : X × X → X × X) :
    IsCocommutativeMap s ↔ ∀ x y z : X,
      YangBaxter.map13 s (YangBaxter.map23 s (x, y, z)) =
        YangBaxter.map23 s (YangBaxter.map13 s (x, y, z)) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- Equivalence between `IsCocommutativeMap` and `YangBaxter.IsCocommutative`. -/
theorem isCocommutativeMap_iff_yangBaxter (s : X × X → X × X) :
    IsCocommutativeMap s ↔ YangBaxter.IsCocommutative s := by
  rw [isCocommutativeMap_iff, YangBaxter.isCocommutative_iff]

end SetTheoreticalPE

/-! ### 2. Linear Pentagon Equation and Kashaev--Sergeev Pullback -/

section LinearPE
variable {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

private lemma threeTensor_hom_ext {W : Type*} [AddCommMonoid W] [Module F W]
    {L₁ L₂ : ((V ⊗[F] V) ⊗[F] V) →ₗ[F] W}
    (h : ∀ u v w : V, L₁ ((u ⊗ₜ[F] v) ⊗ₜ[F] w) = L₂ ((u ⊗ₜ[F] v) ⊗ₜ[F] w)) : L₁ = L₂ :=
  TensorProduct.ext' fun t w ↦ TensorProduct.inductionOn t (fun u v ↦ h u v w)
    fun _ _ ih₁ ih₂ ↦ by simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂]

/-- For a linear operator $S : V \otimes_F V \to V \otimes_F V$, `linearMap12 S` is
$S_{12} = S \otimes \mathrm{id}_V$ on $(V \otimes_F V) \otimes_F V$. -/
def linearMap12 (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    ((V ⊗[F] V) ⊗[F] V) →ₗ[F] ((V ⊗[F] V) ⊗[F] V) :=
  TensorProduct.map S LinearMap.id
lemma linearMap12_def (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    linearMap12 S = TensorProduct.map S LinearMap.id := rfl
@[simp, grind =] lemma linearMap12_tmul (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) (t : V ⊗[F] V) (w : V) :
    linearMap12 S (t ⊗ₜ[F] w) = S t ⊗ₜ[F] w := rfl

/-- For a linear operator $S : V \otimes_F V \to V \otimes_F V$, `linearMap23 S` is
$S_{23} = \mathrm{id}_V \otimes S$ transported to $(V \otimes_F V) \otimes_F V$ via the tensor
associator. -/
def linearMap23 (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    ((V ⊗[F] V) ⊗[F] V) →ₗ[F] ((V ⊗[F] V) ⊗[F] V) :=
  (TensorProduct.assoc F V V V).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id S ∘ₗ
    (TensorProduct.assoc F V V V).toLinearMap
lemma linearMap23_def (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    linearMap23 S = (TensorProduct.assoc F V V V).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id S ∘ₗ (TensorProduct.assoc F V V V).toLinearMap := rfl
@[simp, grind =] lemma linearMap23_tmul (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) (u v w : V) :
    linearMap23 S ((u ⊗ₜ[F] v) ⊗ₜ[F] w) =
      (TensorProduct.assoc F V V V).symm (u ⊗ₜ[F] S (v ⊗ₜ[F] w)) := rfl

/-- The linear equivalence $\mathrm{id}_V \otimes \Sigma$ on $(V \otimes_F V) \otimes_F V$
swapping the second and third tensor factors: $(u \otimes v) \otimes w \mapsto
(u \otimes w) \otimes v$. -/
def linearSwap23 : ((V ⊗[F] V) ⊗[F] V) ≃ₗ[F] ((V ⊗[F] V) ⊗[F] V) :=
  (TensorProduct.assoc F V V V).trans <|
    (TensorProduct.congr (LinearEquiv.refl F V) (TensorProduct.comm F V V)).trans
      (TensorProduct.assoc F V V V).symm
lemma linearSwap23_def :
    (linearSwap23 (F := F) (V := V)) =
      (TensorProduct.assoc F V V V).trans
        ((TensorProduct.congr (LinearEquiv.refl F V) (TensorProduct.comm F V V)).trans
          (TensorProduct.assoc F V V V).symm) := rfl
@[simp, grind =] lemma linearSwap23_tmul (u v w : V) :
    linearSwap23 ((u ⊗ₜ[F] v) ⊗ₜ[F] w) = (u ⊗ₜ[F] w) ⊗ₜ[F] v := rfl
@[simp, grind =] lemma linearSwap23_symm :
    (linearSwap23 (F := F) (V := V)).symm = linearSwap23 :=
  LinearEquiv.toLinearMap_injective (threeTensor_hom_ext fun _ _ _ ↦ rfl)
@[simp, grind =] lemma linearSwap23_apply_linearSwap23 (x : (V ⊗[F] V) ⊗[F] V) :
    linearSwap23 (linearSwap23 x) = x := by
  simpa only [linearSwap23_symm] using (linearSwap23 (F := F) (V := V)).symm_apply_apply x

/-- For a linear operator $S : V \otimes_F V \to V \otimes_F V$, `linearMap13 S` is
$S_{13} = (\mathrm{id}_V \otimes \Sigma) \circ S_{12} \circ (\mathrm{id}_V \otimes \Sigma)$ on
$(V \otimes_F V) \otimes_F V$. -/
def linearMap13 (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    ((V ⊗[F] V) ⊗[F] V) →ₗ[F] ((V ⊗[F] V) ⊗[F] V) :=
  linearSwap23.toLinearMap ∘ₗ linearMap12 S ∘ₗ linearSwap23.toLinearMap
lemma linearMap13_def (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    linearMap13 S = linearSwap23.toLinearMap ∘ₗ linearMap12 S ∘ₗ linearSwap23.toLinearMap := rfl
@[simp, grind =] lemma linearMap13_tmul (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) (u v w : V) :
    linearMap13 S ((u ⊗ₜ[F] v) ⊗ₜ[F] w) = linearSwap23 (S (u ⊗ₜ[F] w) ⊗ₜ[F] v) := rfl

/-- A linear operator $S : V \otimes_F V \to V \otimes_F V$ is a solution of the linear pentagon
equation if $S_{12} \circ S_{13} \circ S_{23} = S_{23} \circ S_{12}$. -/
def IsLinearPESolution (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) : Prop :=
  linearMap12 S ∘ₗ linearMap13 S ∘ₗ linearMap23 S = linearMap23 S ∘ₗ linearMap12 S
lemma isLinearPESolution_def (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    IsLinearPESolution S =
      (linearMap12 S ∘ₗ linearMap13 S ∘ₗ linearMap23 S = linearMap23 S ∘ₗ linearMap12 S) := rfl
@[simp, grind =] lemma isLinearPESolution_iff (S : (V ⊗[F] V) →ₗ[F] (V ⊗[F] V)) :
    IsLinearPESolution S ↔
      linearMap12 S ∘ₗ linearMap13 S ∘ₗ linearMap23 S = linearMap23 S ∘ₗ linearMap12 S := Iff.rfl

end LinearPE

/-- Canonical $F$-linear equivalence $(X \to F) \otimes_F (Y \to F) \simeq_F (X \times Y \to F)$
for finite types $X$ and $Y$, sending $f \otimes g$ to $(x, y) \mapsto f(x) g(y)$. -/
noncomputable def piTensorPiEquiv {F X Y : Type*} [CommSemiring F] [Finite X] [Finite Y] :
    ((X → F) ⊗[F] (Y → F)) ≃ₗ[F] (X × Y → F) :=
  ((Pi.basisFun F X).tensorProduct (Pi.basisFun F Y)).equivFun

@[simp, grind =] lemma piTensorPiEquiv_tmul {F X Y : Type*} [CommSemiring F] [Finite X] [Finite Y]
    (f : X → F) (g : Y → F) (p : X × Y) :
    piTensorPiEquiv (f ⊗ₜ[F] g) p = f p.1 * g p.2 := by
  rcases p with ⟨x, y⟩
  change (((Pi.basisFun F X).tensorProduct (Pi.basisFun F Y)).repr (f ⊗ₜ[F] g)) (x, y) = f x * g y
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_repr, smul_eq_mul,
    mul_comm]

section Pullback
variable (F : Type*) [CommSemiring F] {X : Type*}

/-- Kashaev--Sergeev pullback linear operator $S(f) = f \circ s$ on the function space
$X \times X \to F$ associated with a map $s : X \times X \to X \times X$. -/
def pullbackLinearMap (s : X × X → X × X) : (X × X → F) →ₗ[F] (X × X → F) where
  toFun f := f ∘ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma pullbackLinearMap_def (s : X × X → X × X) (f : X × X → F) :
    pullbackLinearMap F s f = f ∘ s := rfl
@[simp, grind =] lemma pullbackLinearMap_apply (s : X × X → X × X) (f : X × X → F) (p : X × X) :
    pullbackLinearMap F s f p = f (s p) := rfl

private def pullbackTripleLinearMap (m : X × X × X → X × X × X) :
    (X × X × X → F) →ₗ[F] (X × X × X → F) where
  toFun φ := φ ∘ m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section FinitePullback
variable [Finite X]

/-- Kashaev--Sergeev pullback operator transported across `piTensorPiEquiv` to
$(X \to F) \otimes_F (X \to F)$. -/
noncomputable def pullbackTensorMap (s : X × X → X × X) :
    ((X → F) ⊗[F] (X → F)) →ₗ[F] ((X → F) ⊗[F] (X → F)) :=
  piTensorPiEquiv.symm.toLinearMap ∘ₗ pullbackLinearMap F s ∘ₗ piTensorPiEquiv.toLinearMap
lemma pullbackTensorMap_def (s : X × X → X × X) :
    pullbackTensorMap F s =
      piTensorPiEquiv.symm.toLinearMap ∘ₗ pullbackLinearMap F s ∘ₗ piTensorPiEquiv.toLinearMap :=
  rfl
@[simp, grind =] lemma piTensorPiEquiv_pullbackTensorMap (s : X × X → X × X)
    (t : (X → F) ⊗[F] (X → F)) :
    piTensorPiEquiv (pullbackTensorMap F s t) = pullbackLinearMap F s (piTensorPiEquiv t) := by
  simp only [pullbackTensorMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

private noncomputable def piTensorThreeEquiv :
    (((X → F) ⊗[F] (X → F)) ⊗[F] (X → F)) ≃ₗ[F] (X × X × X → F) :=
  (TensorProduct.congr (piTensorPiEquiv (F := F) (X := X) (Y := X))
      (LinearEquiv.refl F (X → F))).trans <|
    (piTensorPiEquiv (F := F) (X := X × X) (Y := X)).trans <|
      LinearEquiv.piCongrLeft' F (fun _ : (X × X) × X ↦ F) (_root_.Equiv.prodAssoc X X X)

private lemma piTensorThreeEquiv_tmul_two (t : (X → F) ⊗[F] (X → F)) (h : X → F) (x y z : X) :
    piTensorThreeEquiv F (t ⊗ₜ[F] h) (x, y, z) = piTensorPiEquiv t (x, y) * h z :=
  piTensorPiEquiv_tmul (piTensorPiEquiv t) h ((x, y), z)

private lemma piTensorThreeEquiv_tmul (f g h : X → F) (x y z : X) :
    piTensorThreeEquiv F ((f ⊗ₜ[F] g) ⊗ₜ[F] h) (x, y, z) = f x * g y * h z := by
  rw [piTensorThreeEquiv_tmul_two, piTensorPiEquiv_tmul]

private lemma piTensorThreeEquiv_assoc_symm (u : X → F) (t : (X → F) ⊗[F] (X → F)) (x y z : X) :
    piTensorThreeEquiv F ((TensorProduct.assoc F (X → F) (X → F) (X → F)).symm (u ⊗ₜ[F] t))
      (x, y, z) = u x * piTensorPiEquiv t (y, z) := by
  refine TensorProduct.inductionOn t (fun g h ↦ ?_) fun t₁ t₂ ih₁ ih₂ ↦ ?_
  · change piTensorThreeEquiv F ((u ⊗ₜ[F] g) ⊗ₜ[F] h) (x, y, z) =
      u x * piTensorPiEquiv (g ⊗ₜ[F] h) (y, z)
    rw [piTensorThreeEquiv_tmul, piTensorPiEquiv_tmul, mul_assoc]
  · simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, ih₁, ih₂, mul_add]

private lemma piTensorThreeEquiv_linearMap12 (s : X × X → X × X)
    (v : ((X → F) ⊗[F] (X → F)) ⊗[F] (X → F)) (t : X × X × X) :
    piTensorThreeEquiv F (linearMap12 (pullbackTensorMap F s) v) t =
      piTensorThreeEquiv F v (YangBaxter.map12 s t) := by
  have hhom :
      (piTensorThreeEquiv F).toLinearMap ∘ₗ linearMap12 (pullbackTensorMap F s) =
        pullbackTripleLinearMap F (YangBaxter.map12 s) ∘ₗ (piTensorThreeEquiv F).toLinearMap :=
    threeTensor_hom_ext fun f g h ↦ funext fun ⟨x, y, z⟩ ↦ by
      change piTensorThreeEquiv F (pullbackTensorMap F s (f ⊗ₜ[F] g) ⊗ₜ[F] h) (x, y, z) =
        piTensorThreeEquiv F ((f ⊗ₜ[F] g) ⊗ₜ[F] h) (YangBaxter.map12 s (x, y, z))
      rw [piTensorThreeEquiv_tmul_two, piTensorPiEquiv_pullbackTensorMap, pullbackLinearMap_apply,
        piTensorPiEquiv_tmul, YangBaxter.map12_apply, piTensorThreeEquiv_tmul]
  exact congr_fun (LinearMap.congr_fun hhom v) t

private lemma piTensorThreeEquiv_linearMap23 (s : X × X → X × X)
    (v : ((X → F) ⊗[F] (X → F)) ⊗[F] (X → F)) (t : X × X × X) :
    piTensorThreeEquiv F (linearMap23 (pullbackTensorMap F s) v) t =
      piTensorThreeEquiv F v (YangBaxter.map23 s t) := by
  have hhom :
      (piTensorThreeEquiv F).toLinearMap ∘ₗ linearMap23 (pullbackTensorMap F s) =
        pullbackTripleLinearMap F (YangBaxter.map23 s) ∘ₗ (piTensorThreeEquiv F).toLinearMap :=
    threeTensor_hom_ext fun f g h ↦ funext fun ⟨x, y, z⟩ ↦ by
      change piTensorThreeEquiv F
          ((TensorProduct.assoc F (X → F) (X → F) (X → F)).symm
            (f ⊗ₜ[F] pullbackTensorMap F s (g ⊗ₜ[F] h))) (x, y, z) =
        piTensorThreeEquiv F ((f ⊗ₜ[F] g) ⊗ₜ[F] h) (YangBaxter.map23 s (x, y, z))
      rw [piTensorThreeEquiv_assoc_symm, piTensorPiEquiv_pullbackTensorMap,
        pullbackLinearMap_apply, piTensorPiEquiv_tmul, YangBaxter.map23_apply,
        piTensorThreeEquiv_tmul, mul_assoc]
  exact congr_fun (LinearMap.congr_fun hhom v) t

private lemma piTensorThreeEquiv_linearSwap23
    (v : ((X → F) ⊗[F] (X → F)) ⊗[F] (X → F)) (t : X × X × X) :
    piTensorThreeEquiv F (linearSwap23 v) t =
      piTensorThreeEquiv F v (Prod.map id Prod.swap t) := by
  have hhom :
      (piTensorThreeEquiv F).toLinearMap ∘ₗ (linearSwap23 (F := F) (V := X → F)).toLinearMap =
        pullbackTripleLinearMap F (Prod.map id Prod.swap) ∘ₗ (piTensorThreeEquiv F).toLinearMap :=
    threeTensor_hom_ext fun f g h ↦ funext fun ⟨x, y, z⟩ ↦ by
      change piTensorThreeEquiv F ((f ⊗ₜ[F] h) ⊗ₜ[F] g) (x, y, z) =
        piTensorThreeEquiv F ((f ⊗ₜ[F] g) ⊗ₜ[F] h) (x, z, y)
      rw [piTensorThreeEquiv_tmul, piTensorThreeEquiv_tmul, mul_assoc, mul_comm (h y) (g z),
        ← mul_assoc]
  exact congr_fun (LinearMap.congr_fun hhom v) t

private lemma piTensorThreeEquiv_linearMap13 (s : X × X → X × X)
    (v : ((X → F) ⊗[F] (X → F)) ⊗[F] (X → F)) (t : X × X × X) :
    piTensorThreeEquiv F (linearMap13 (pullbackTensorMap F s) v) t =
      piTensorThreeEquiv F v (YangBaxter.map13 s t) := by
  rw [linearMap13_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piTensorThreeEquiv_linearSwap23, piTensorThreeEquiv_linearMap12,
    piTensorThreeEquiv_linearSwap23, YangBaxter.map13_eq_swap_comp, Function.comp_apply,
    Function.comp_apply]

private lemma isLinearPESolution_pullbackTensorMap_iff_forall (s : X × X → X × X) :
    IsLinearPESolution (pullbackTensorMap F s) ↔
      ∀ (φ : X × X × X → F) (t : X × X × X),
        φ ((YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s) t) =
          φ ((YangBaxter.map12 s ∘ YangBaxter.map23 s) t) := by
  rw [isLinearPESolution_iff]
  constructor
  · intro h φ t
    have hv := LinearMap.congr_fun h ((piTensorThreeEquiv F).symm φ)
    have ht := congr_fun (congr_arg (piTensorThreeEquiv F) hv) t
    simpa only [LinearMap.comp_apply, piTensorThreeEquiv_linearMap12,
      piTensorThreeEquiv_linearMap13, piTensorThreeEquiv_linearMap23,
      LinearEquiv.apply_symm_apply, Function.comp_apply] using ht
  · intro h
    refine LinearMap.ext fun v ↦ (piTensorThreeEquiv F).injective (funext fun t ↦ ?_)
    simp only [LinearMap.comp_apply, piTensorThreeEquiv_linearMap12,
      piTensorThreeEquiv_linearMap13, piTensorThreeEquiv_linearMap23]
    exact h (piTensorThreeEquiv F v) t

/-- Kashaev--Sergeev pullback theorem: if $s : X \times X \to X \times X$ is a set-theoretical
PE solution on a finite set $X$, then its pullback `pullbackTensorMap F s` is a solution of the
linear pentagon equation over every commutative semiring $F$. -/
theorem IsPESolution.isLinearPESolution_pullback {s : X × X → X × X} (hs : IsPESolution s) :
    IsLinearPESolution (pullbackTensorMap F s) :=
  (isLinearPESolution_pullbackTensorMap_iff_forall F s).mpr fun φ t ↦ by rw [hs]

/-- Over a nontrivial commutative semiring $F$ and a finite type $X$, the Kashaev--Sergeev
pullback `pullbackTensorMap F s` satisfies the linear pentagon equation if and only if $s$ is a
set-theoretical PE solution. -/
theorem isLinearPESolution_pullbackTensorMap_iff [Nontrivial F] (s : X × X → X × X) :
    IsLinearPESolution (pullbackTensorMap F s) ↔ IsPESolution s := by
  refine ⟨fun h ↦ ?_, fun hs ↦ hs.isLinearPESolution_pullback F⟩
  classical
  have hall := (isLinearPESolution_pullbackTensorMap_iff_forall F s).mp h
  rw [isPESolution_iff]
  funext t
  by_contra hne
  let q := (YangBaxter.map12 s ∘ YangBaxter.map23 s) t
  have hval := hall (Function.update (0 : X × X × X → F) q 1) t
  rw [Function.update_of_ne hne, Function.update_self] at hval
  exact zero_ne_one hval

end FinitePullback
end Pullback

/-! ### 3. Semigroup PE Solutions, Solution Classes, and Direct Products -/

section SemigroupPE
variable {X : Type*} [Semigroup X]

/-- Map $(x, y) \mapsto (x \cdot y, \theta_x(y))$ on a semigroup $X$ associated with an indexed
family $\theta : X \to X \to X$. -/
def peMap (θ : X → X → X) (p : X × X) : X × X := (p.1 * p.2, θ p.1 p.2)
lemma peMap_def (θ : X → X → X) (p : X × X) : peMap θ p = (p.1 * p.2, θ p.1 p.2) := rfl
@[simp, grind =] lemma peMap_apply (θ : X → X → X) (x y : X) :
    peMap θ (x, y) = (x * y, θ x y) := rfl
@[simp, grind =] lemma peMap_fst (θ : X → X → X) (p : X × X) : (peMap θ p).1 = p.1 * p.2 := rfl
@[simp, grind =] lemma peMap_snd (θ : X → X → X) (p : X × X) : (peMap θ p).2 = θ p.1 p.2 := rfl

/-- Predicate on $\theta : X \to X \to X$ over a semigroup $X$ expressing the two pentagon
equations $\theta_x(y) \theta_{xy}(z) = \theta_x(yz)$ and
$\theta_{\theta_x(y)}(\theta_{xy}(z)) = \theta_y(z)$. -/
def IsPESolutionTheta (θ : X → X → X) : Prop :=
  (∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z)) ∧
    (∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z)
lemma isPESolutionTheta_def (θ : X → X → X) :
    IsPESolutionTheta θ = ((∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z)) ∧
      (∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z)) := rfl
@[simp, grind =] lemma isPESolutionTheta_iff (θ : X → X → X) :
    IsPESolutionTheta θ ↔ (∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z)) ∧
      (∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z) := Iff.rfl

/-- On a semigroup $X$, `peMap θ` is a set-theoretical PE solution if and only if `θ` satisfies
`IsPESolutionTheta`. -/
theorem isPESolution_peMap_iff (θ : X → X → X) :
    IsPESolution (peMap θ) ↔ IsPESolutionTheta θ := by
  change IsPESolution (fun p : X × X ↦ (p.1 * p.2, θ p.1 p.2)) ↔ IsPESolutionTheta θ
  rw [isPESolution_prodMk_iff, isPESolutionTheta_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨mul_assoc, h1, h2⟩⟩

end SemigroupPE

/-- A bundled set-theoretical solution of the pentagon equation on a semigroup $X$, given by
$s(x, y) = (xy, \theta_x(y))$ where $\theta : X \to X \to X$ satisfies
$\theta_x(y)\theta_{xy}(z) = \theta_x(yz)$ and
$\theta_{\theta_x(y)}(\theta_{xy}(z)) = \theta_y(z)$. -/
@[ext]
structure PESolution (X : Type*) [Semigroup X] where
  /-- The family of maps $\theta_x : X \to X$ indexed by $x \in X$. -/
  theta : X → X → X
  /-- Multiplicative pentagon law: $\theta_x(y) \theta_{xy}(z) = \theta_x(yz)$. -/
  mul_theta : ∀ x y z : X, theta x y * theta (x * y) z = theta x (y * z)
  /-- Cocycle-action pentagon law: $\theta_{\theta_x(y)}(\theta_{xy}(z)) = \theta_y(z)$. -/
  theta_theta : ∀ x y z : X, theta (theta x y) (theta (x * y) z) = theta y z

namespace PESolution

section Basic
variable {X : Type*} [Semigroup X]

/-- Functional composition form of `PESolution.theta_theta`:
$\theta_{\theta_x(y)} \circ \theta_{xy} = \theta_y$. -/
theorem theta_theta_comp (S : PESolution X) (x y : X) :
    S.theta (S.theta x y) ∘ S.theta (x * y) = S.theta y :=
  funext (S.theta_theta x y)

/-- `S.theta` satisfies `IsPESolutionTheta`. -/
theorem isPESolutionTheta (S : PESolution X) : IsPESolutionTheta S.theta :=
  ⟨S.mul_theta, S.theta_theta⟩

/-- The underlying map $s : X \times X \to X \times X$ of a bundled `PESolution`, sending
$(x, y) \mapsto (xy, \theta_x(y))$. -/
def toMap (S : PESolution X) : X × X → X × X := peMap S.theta
lemma toMap_def (S : PESolution X) : S.toMap = peMap S.theta := rfl
@[simp, grind =] lemma toMap_apply (S : PESolution X) (p : X × X) :
    S.toMap p = (p.1 * p.2, S.theta p.1 p.2) := rfl
lemma toMap_mk (θ : X → X → X)
    (h₁ : ∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z))
    (h₂ : ∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z) :
    (PESolution.mk θ h₁ h₂).toMap = peMap θ := rfl

/-- The map `S.toMap` of a bundled `PESolution` is a set-theoretical PE solution. -/
theorem isPESolution (S : PESolution X) : IsPESolution S.toMap :=
  (isPESolution_peMap_iff S.theta).mpr S.isPESolutionTheta

/-- Two bundled PE solutions on the same semigroup $X$ coincide if their maps on $X \times X$
coincide. -/
theorem toMap_injective : Function.Injective (toMap (X := X)) := by
  intro S T h; ext x y; exact congr_arg Prod.snd (congr_fun h (x, y))

/-- A PE solution $S$ on $X$ is involutive if $s^2 = \mathrm{id}_{X \times X}$. -/
def IsInvolutive (S : PESolution X) : Prop := Function.Involutive S.toMap
lemma isInvolutive_def (S : PESolution X) : S.IsInvolutive = Function.Involutive S.toMap := rfl
@[simp, grind =] lemma isInvolutive_iff (S : PESolution X) :
    S.IsInvolutive ↔ Function.Involutive S.toMap := Iff.rfl

/-- Equational characterization of involutive PE solutions: $s^2 = \mathrm{id}_{X \times X}$ holds
if and only if $xy\theta_x(y) = x$ and $\theta_{xy}(\theta_x(y)) = y$ for all $x, y \in X$. -/
theorem isInvolutive_iff_eqns (S : PESolution X) :
    S.IsInvolutive ↔
      ∀ x y : X, x * y * S.theta x y = x ∧ S.theta (x * y) (S.theta x y) = y := by
  rw [isInvolutive_iff]
  exact ⟨fun h x y ↦ Prod.mk.inj (h (x, y)), fun h ⟨x, y⟩ ↦ Prod.ext (h x y).1 (h x y).2⟩

/-- First coordinate identity $xy\theta_x(y) = x$ of an involutive PE solution. -/
theorem IsInvolutive.mul_theta_eq {S : PESolution X} (h : S.IsInvolutive) (x y : X) :
    x * y * S.theta x y = x := ((S.isInvolutive_iff_eqns.mp h) x y).1

/-- Second coordinate identity $\theta_{xy}(\theta_x(y)) = y$ of an involutive PE solution. -/
theorem IsInvolutive.theta_mul_theta {S : PESolution X} (h : S.IsInvolutive) (x y : X) :
    S.theta (x * y) (S.theta x y) = y := ((S.isInvolutive_iff_eqns.mp h) x y).2

/-- Every involutive PE solution is bijective on $X \times X$. -/
theorem IsInvolutive.bijective {S : PESolution X} (h : S.IsInvolutive) :
    Function.Bijective S.toMap := Function.Involutive.bijective h

/-- A PE solution $S$ on $X$ is idempotent if $s^2 = s$. -/
def IsIdempotent (S : PESolution X) : Prop := S.toMap ∘ S.toMap = S.toMap
lemma isIdempotent_def (S : PESolution X) : S.IsIdempotent = (S.toMap ∘ S.toMap = S.toMap) := rfl
@[simp, grind =] lemma isIdempotent_iff (S : PESolution X) :
    S.IsIdempotent ↔ S.toMap ∘ S.toMap = S.toMap := Iff.rfl

/-- Equational characterization of idempotent PE solutions: $s^2 = s$ holds if and only if
$xy\theta_x(y) = xy$ and $\theta_{xy}(\theta_x(y)) = \theta_x(y)$ for all $x, y \in X$. -/
theorem isIdempotent_iff_eqns (S : PESolution X) :
    S.IsIdempotent ↔
      ∀ x y : X, x * y * S.theta x y = x * y ∧ S.theta (x * y) (S.theta x y) = S.theta x y := by
  rw [isIdempotent_iff]
  exact ⟨fun h x y ↦ Prod.mk.inj (congr_fun h (x, y)),
    fun h ↦ funext fun ⟨x, y⟩ ↦ Prod.ext (h x y).1 (h x y).2⟩

/-- First coordinate identity $xy\theta_x(y) = xy$ of an idempotent PE solution. -/
theorem IsIdempotent.mul_theta_eq {S : PESolution X} (h : S.IsIdempotent) (x y : X) :
    x * y * S.theta x y = x * y := ((S.isIdempotent_iff_eqns.mp h) x y).1

/-- Second coordinate identity $\theta_{xy}(\theta_x(y)) = \theta_x(y)$ of an idempotent PE
solution. -/
theorem IsIdempotent.theta_mul_theta {S : PESolution X} (h : S.IsIdempotent) (x y : X) :
    S.theta (x * y) (S.theta x y) = S.theta x y := ((S.isIdempotent_iff_eqns.mp h) x y).2

/-- A PE solution $S$ on $X$ is non-degenerate if $\theta_x : X \to X$ is bijective for every
$x \in X$. -/
def IsNondegenerate (S : PESolution X) : Prop := ∀ x : X, Function.Bijective (S.theta x)
lemma isNondegenerate_def (S : PESolution X) :
    S.IsNondegenerate = ∀ x : X, Function.Bijective (S.theta x) := rfl
@[simp, grind =] lemma isNondegenerate_iff (S : PESolution X) :
    S.IsNondegenerate ↔ ∀ x : X, Function.Bijective (S.theta x) := Iff.rfl

/-- A PE solution $S$ on $X$ is commutative if $s_{12} \circ s_{13} = s_{13} \circ s_{12}$. -/
def IsCommutative (S : PESolution X) : Prop := IsCommutativeMap S.toMap
lemma isCommutative_def (S : PESolution X) : S.IsCommutative = IsCommutativeMap S.toMap := rfl
@[simp, grind =] lemma isCommutative_iff (S : PESolution X) :
    S.IsCommutative ↔ IsCommutativeMap S.toMap := Iff.rfl

/-- Equational characterization of commutative PE solutions: $S$ is commutative if and only if
$xzy = xyz$ and $\theta_x = \theta_{xy}$ for all $x, y, z \in X$. -/
theorem isCommutative_iff_eqns (S : PESolution X) :
    S.IsCommutative ↔
      (∀ x y z : X, x * z * y = x * y * z) ∧ ∀ x y : X, S.theta x = S.theta (x * y) := by
  rw [isCommutative_iff, isCommutativeMap_iff_forall]
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, toMap_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨fun x y z ↦ (h x y z).1, fun x y ↦ funext fun z ↦ (h x y z).2.2⟩, ?_⟩
  rintro ⟨hmul, hθ⟩ x y z
  exact ⟨hmul x y z, (congr_fun (hθ x z) y).symm, congr_fun (hθ x y) z⟩

/-- A PE solution $S$ on $X$ is cocommutative if $s_{13} \circ s_{23} = s_{23} \circ s_{13}$. -/
def IsCocommutative (S : PESolution X) : Prop := IsCocommutativeMap S.toMap
lemma isCocommutative_def (S : PESolution X) :
    S.IsCocommutative = IsCocommutativeMap S.toMap := rfl
@[simp, grind =] lemma isCocommutative_iff (S : PESolution X) :
    S.IsCocommutative ↔ IsCocommutativeMap S.toMap := Iff.rfl

/-- Equational characterization of cocommutative PE solutions: $S$ is cocommutative if and only if
$x\theta_y(z) = xz$ for all $x, y, z \in X$ and $\theta_x \circ \theta_y = \theta_y \circ \theta_x$
for all $x, y \in X$. -/
theorem isCocommutative_iff_eqns (S : PESolution X) :
    S.IsCocommutative ↔
      (∀ x y z : X, x * S.theta y z = x * z) ∧
        ∀ x y : X, S.theta x ∘ S.theta y = S.theta y ∘ S.theta x := by
  rw [isCocommutative_iff, isCocommutativeMap_iff_forall]
  simp only [YangBaxter.map13_apply, YangBaxter.map23_apply, toMap_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨fun x y z ↦ (h x y z).1, fun x y ↦ funext fun z ↦ (h x y z).2.2⟩, ?_⟩
  rintro ⟨hmul, hθ⟩ x y z
  exact ⟨hmul x y z, (hmul y x z).symm, congr_fun (hθ x y) z⟩

end Basic

section Prod
variable {X Y : Type*} [Semigroup X] [Semigroup Y]

/-- Direct product of two PE solutions $S$ on $X$ and $T$ on $Y$, acting componentwise on
$X \times Y$. -/
def prod (S : PESolution X) (T : PESolution Y) : PESolution (X × Y) where
  theta p q := (S.theta p.1 q.1, T.theta p.2 q.2)
  mul_theta p q r := Prod.ext (S.mul_theta p.1 q.1 r.1) (T.mul_theta p.2 q.2 r.2)
  theta_theta p q r := Prod.ext (S.theta_theta p.1 q.1 r.1) (T.theta_theta p.2 q.2 r.2)
@[simp, grind =] lemma prod_theta (S : PESolution X) (T : PESolution Y) (p q : X × Y) :
    (S.prod T).theta p q = (S.theta p.1 q.1, T.theta p.2 q.2) := rfl

/-- The map of `S.prod T` coincides with `YangBaxter.prodSol S.toMap T.toMap`. -/
theorem prod_toMap (S : PESolution X) (T : PESolution Y) :
    (S.prod T).toMap = YangBaxter.prodSol S.toMap T.toMap :=
  funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- The direct product of two involutive PE solutions is involutive. -/
theorem IsInvolutive.prod {S : PESolution X} {T : PESolution Y}
    (hS : S.IsInvolutive) (hT : T.IsInvolutive) : (S.prod T).IsInvolutive :=
  (isInvolutive_iff_eqns _).mpr fun ⟨x, u⟩ ⟨y, v⟩ ↦
    ⟨Prod.ext (hS.mul_theta_eq x y) (hT.mul_theta_eq u v),
      Prod.ext (hS.theta_mul_theta x y) (hT.theta_mul_theta u v)⟩

/-- On nonempty semigroups $X$ and $Y$, `S.prod T` is involutive if and only if both $S$ and $T$
are involutive. -/
@[grind =]
theorem isInvolutive_prod_iff [Nonempty X] [Nonempty Y] (S : PESolution X) (T : PESolution Y) :
    (S.prod T).IsInvolutive ↔ S.IsInvolutive ∧ T.IsInvolutive := by
  refine ⟨fun h ↦ ?_, fun ⟨hS, hT⟩ ↦ hS.prod hT⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨u₀⟩ := ‹Nonempty Y›
  rw [isInvolutive_iff_eqns] at h ⊢; rw [isInvolutive_iff_eqns]
  refine ⟨fun x y ↦ ?_, fun u v ↦ ?_⟩
  · have hxy := h (x, u₀) (y, u₀); exact ⟨congr_arg Prod.fst hxy.1, congr_arg Prod.fst hxy.2⟩
  · have huv := h (x₀, u) (x₀, v); exact ⟨congr_arg Prod.snd huv.1, congr_arg Prod.snd huv.2⟩

/-- The direct product of two idempotent PE solutions is idempotent. -/
theorem IsIdempotent.prod {S : PESolution X} {T : PESolution Y}
    (hS : S.IsIdempotent) (hT : T.IsIdempotent) : (S.prod T).IsIdempotent :=
  (isIdempotent_iff_eqns _).mpr fun ⟨x, u⟩ ⟨y, v⟩ ↦
    ⟨Prod.ext (hS.mul_theta_eq x y) (hT.mul_theta_eq u v),
      Prod.ext (hS.theta_mul_theta x y) (hT.theta_mul_theta u v)⟩

/-- On nonempty semigroups $X$ and $Y$, `S.prod T` is idempotent if and only if both $S$ and $T$
are idempotent. -/
@[grind =]
theorem isIdempotent_prod_iff [Nonempty X] [Nonempty Y] (S : PESolution X) (T : PESolution Y) :
    (S.prod T).IsIdempotent ↔ S.IsIdempotent ∧ T.IsIdempotent := by
  refine ⟨fun h ↦ ?_, fun ⟨hS, hT⟩ ↦ hS.prod hT⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨u₀⟩ := ‹Nonempty Y›
  rw [isIdempotent_iff_eqns] at h ⊢; rw [isIdempotent_iff_eqns]
  refine ⟨fun x y ↦ ?_, fun u v ↦ ?_⟩
  · have hxy := h (x, u₀) (y, u₀); exact ⟨congr_arg Prod.fst hxy.1, congr_arg Prod.fst hxy.2⟩
  · have huv := h (x₀, u) (x₀, v); exact ⟨congr_arg Prod.snd huv.1, congr_arg Prod.snd huv.2⟩

/-- The direct product of two non-degenerate PE solutions is non-degenerate. -/
theorem IsNondegenerate.prod {S : PESolution X} {T : PESolution Y}
    (hS : S.IsNondegenerate) (hT : T.IsNondegenerate) : (S.prod T).IsNondegenerate :=
  fun ⟨x, u⟩ ↦ (hS x).prodMap (hT u)

/-- On nonempty semigroups $X$ and $Y$, `S.prod T` is non-degenerate if and only if both $S$ and
$T$ are non-degenerate. -/
@[grind =]
theorem isNondegenerate_prod_iff [Nonempty X] [Nonempty Y] (S : PESolution X) (T : PESolution Y) :
    (S.prod T).IsNondegenerate ↔ S.IsNondegenerate ∧ T.IsNondegenerate := by
  refine ⟨fun h ↦ ?_, fun ⟨hS, hT⟩ ↦ hS.prod hT⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨u₀⟩ := ‹Nonempty Y›
  refine ⟨fun x ↦ ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ?_⟩, fun u ↦ ⟨fun v₁ v₂ hv ↦ ?_, fun w ↦ ?_⟩⟩
  · exact congr_arg Prod.fst ((h (x, u₀)).1 (a₁ := (y₁, u₀)) (a₂ := (y₂, u₀)) (Prod.ext hy rfl))
  · obtain ⟨⟨y, _⟩, hy⟩ := (h (x, u₀)).2 (z, u₀); exact ⟨y, congr_arg Prod.fst hy⟩
  · exact congr_arg Prod.snd ((h (x₀, u)).1 (a₁ := (x₀, v₁)) (a₂ := (x₀, v₂)) (Prod.ext rfl hv))
  · obtain ⟨⟨_, v⟩, hv⟩ := (h (x₀, u)).2 (x₀, w); exact ⟨v, congr_arg Prod.snd hv⟩

end Prod

/-! ### 4. Isomorphisms of PE Solutions -/

section Isomorphism
variable {X Y Z : Type*} [Semigroup X] [Semigroup Y] [Semigroup Z]

/-- An isomorphism between two PE solutions $S$ on $X$ and $T$ on $Y$ consists of a semigroup
isomorphism $\psi : X \simeq_* Y$ satisfying $\psi(\theta_x(y)) = \eta_{\psi(x)}(\psi(y))$ for all
$x, y \in X$. -/
structure Equiv (S : PESolution X) (T : PESolution Y) where
  /-- The underlying semigroup isomorphism $X \simeq_* Y$. -/
  toMulEquiv : X ≃* Y
  /-- Equivariance of the auxiliary family: $\psi(\theta_x(y)) = \eta_{\psi(x)}(\psi(y))$. -/
  map_theta : ∀ x y : X, toMulEquiv (S.theta x y) = T.theta (toMulEquiv x) (toMulEquiv y)

/-- For any map $\psi : X \to Y$ between semigroups carrying PE solutions $S$ and $T$, the
intertwining relation $(\psi \times \psi) \circ s = t \circ (\psi \times \psi)$ holds if and only
if $\psi$ preserves multiplication and intertwines $\theta$ with $\eta$. -/
theorem prodMap_comp_toMap_iff (S : PESolution X) (T : PESolution Y) (ψ : X → Y) :
    Prod.map ψ ψ ∘ S.toMap = T.toMap ∘ Prod.map ψ ψ ↔
      (∀ x y : X, ψ (x * y) = ψ x * ψ y) ∧
        (∀ x y : X, ψ (S.theta x y) = T.theta (ψ x) (ψ y)) := by
  refine ⟨fun h ↦ ⟨fun x y ↦ congr_arg Prod.fst (congr_fun h (x, y)),
    fun x y ↦ congr_arg Prod.snd (congr_fun h (x, y))⟩, fun ⟨hmul, hθ⟩ ↦ ?_⟩
  ext ⟨x, y⟩ <;> [exact hmul x y; exact hθ x y]

namespace Equiv
variable {S : PESolution X} {T : PESolution Y} {U : PESolution Z}

/-- `EquivLike` instance on `PESolution.Equiv`, providing coercion to functions and bijectivity. -/
instance instEquivLike : EquivLike (S.Equiv T) X Y where
  coe e := e.toMulEquiv
  inv e := e.toMulEquiv.symm
  left_inv e := e.toMulEquiv.left_inv
  right_inv e := e.toMulEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁ with | mk f₁ _ => cases e₂ with | mk f₂ _ => congr; exact DFunLike.coe_injective h

/-- `MulEquivClass` instance on `PESolution.Equiv`. -/
instance instMulEquivClass : MulEquivClass (S.Equiv T) X Y where
  map_mul e := e.toMulEquiv.map_mul'

@[ext] lemma ext {e₁ e₂ : S.Equiv T} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] lemma coe_toMulEquiv (e : S.Equiv T) (x : X) : e.toMulEquiv x = e x := rfl
@[simp, grind =] lemma apply_mul (e : S.Equiv T) (x y : X) : e (x * y) = e x * e y :=
  map_mul e.toMulEquiv x y
@[simp, grind =] lemma apply_theta (e : S.Equiv T) (x y : X) :
    e (S.theta x y) = T.theta (e x) (e y) := e.map_theta x y

/-- Every isomorphism of PE solutions is bijective on the underlying carrier. -/
theorem bijective (e : S.Equiv T) : Function.Bijective e := EquivLike.bijective e

/-- Identity isomorphism of a PE solution. -/
def refl (S : PESolution X) : S.Equiv S := ⟨MulEquiv.refl X, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma refl_apply (S : PESolution X) (x : X) : refl S x = x := rfl

/-- Inverse isomorphism of an isomorphism of PE solutions. -/
def symm (e : S.Equiv T) : T.Equiv S where
  toMulEquiv := e.toMulEquiv.symm
  map_theta u v := e.toMulEquiv.injective <| by
    have h := e.map_theta (e.toMulEquiv.symm u) (e.toMulEquiv.symm v)
    rw [e.toMulEquiv.apply_symm_apply, e.toMulEquiv.apply_symm_apply] at h
    exact (e.toMulEquiv.apply_symm_apply _).trans h.symm
@[simp, grind =] lemma symm_toMulEquiv (e : S.Equiv T) : e.symm.toMulEquiv = e.toMulEquiv.symm :=
  rfl
@[simp, grind =] lemma apply_symm_apply (e : S.Equiv T) (u : Y) : e (e.symm u) = u :=
  e.toMulEquiv.apply_symm_apply u
@[simp, grind =] lemma symm_apply_apply (e : S.Equiv T) (x : X) : e.symm (e x) = x :=
  e.toMulEquiv.symm_apply_apply x
@[simp, grind =] lemma symm_symm (e : S.Equiv T) : e.symm.symm = e := ext fun _ ↦ rfl
lemma symm_apply_theta (e : S.Equiv T) (u v : Y) :
    e.symm (T.theta u v) = S.theta (e.symm u) (e.symm v) := e.symm.apply_theta u v

/-- Composition of two isomorphisms of PE solutions. -/
def trans (e₁ : S.Equiv T) (e₂ : T.Equiv U) : S.Equiv U where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  map_theta x y := by
    change e₂ (e₁ (S.theta x y)) = U.theta (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.apply_theta, e₂.apply_theta]
@[simp, grind =] lemma trans_apply (e₁ : S.Equiv T) (e₂ : T.Equiv U) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Intertwining identity $(\psi \times \psi) \circ s = t \circ (\psi \times \psi)$ for an
isomorphism of PE solutions. -/
theorem comm_toMap (e : S.Equiv T) : Prod.map e e ∘ S.toMap = T.toMap ∘ Prod.map e e :=
  (prodMap_comp_toMap_iff S T e).mpr ⟨e.apply_mul, e.apply_theta⟩

/-- Construct an isomorphism of PE solutions from a bijection $\psi : X \simeq Y$ satisfying
$(\psi \times \psi) \circ s = t \circ (\psi \times \psi)$. -/
def ofEquiv (ψ : X ≃ Y) (h : Prod.map ψ ψ ∘ S.toMap = T.toMap ∘ Prod.map ψ ψ) : S.Equiv T where
  toMulEquiv := { ψ with map_mul' := ((prodMap_comp_toMap_iff S T ψ).mp h).1 }
  map_theta := ((prodMap_comp_toMap_iff S T ψ).mp h).2
@[simp, grind =] lemma ofEquiv_apply (ψ : X ≃ Y)
    (h : Prod.map ψ ψ ∘ S.toMap = T.toMap ∘ Prod.map ψ ψ) (x : X) :
    ofEquiv ψ h x = ψ x := rfl

/-- Underlying `YangBaxter.SolEquiv` induced by a `PESolution.Equiv`. -/
def toSolEquiv (e : S.Equiv T) : YangBaxter.SolEquiv S.toMap T.toMap where
  toEquiv := e.toMulEquiv.toEquiv
  map_sol x y := (congr_fun e.comm_toMap (x, y)).symm
@[simp, grind =] lemma toSolEquiv_apply (e : S.Equiv T) (x : X) : e.toSolEquiv x = e x := rfl

/-- Equivalence between `PESolution.Equiv S T` and `YangBaxter.SolEquiv S.toMap T.toMap`. -/
def equivSolEquiv : S.Equiv T ≃ YangBaxter.SolEquiv S.toMap T.toMap where
  toFun := toSolEquiv
  invFun σ := ofEquiv σ.toEquiv (funext fun ⟨x, y⟩ ↦ (σ.map_pair x y).symm)
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := YangBaxter.SolEquiv.ext fun _ ↦ rfl

/-- Invariance of `PESolution.IsInvolutive` under isomorphism. -/
theorem isInvolutive_iff (e : S.Equiv T) : S.IsInvolutive ↔ T.IsInvolutive :=
  e.toSolEquiv.involutive_iff

private theorem isIdempotent_mp (e : S.Equiv T) (hS : S.IsIdempotent) : T.IsIdempotent :=
  (isIdempotent_iff_eqns T).mpr fun u v ↦ by
    have h := (isIdempotent_iff_eqns S).mp hS (e.symm u) (e.symm v)
    have h1 := congr_arg e h.1; have h2 := congr_arg e h.2
    simp only [apply_mul, apply_theta, apply_symm_apply] at h1 h2
    exact ⟨h1, h2⟩

/-- Invariance of `PESolution.IsIdempotent` under isomorphism. -/
theorem isIdempotent_iff (e : S.Equiv T) : S.IsIdempotent ↔ T.IsIdempotent :=
  ⟨e.isIdempotent_mp, e.symm.isIdempotent_mp⟩

private theorem isNondegenerate_mp (e : S.Equiv T) (hS : S.IsNondegenerate) : T.IsNondegenerate :=
  fun u ↦ by
    have hc : T.theta u = e ∘ S.theta (e.symm u) ∘ e.symm := funext fun v ↦ by
      rw [Function.comp_apply, Function.comp_apply, apply_theta, apply_symm_apply, apply_symm_apply]
    rw [hc]; exact e.bijective.comp ((hS (e.symm u)).comp e.symm.bijective)

/-- Invariance of `PESolution.IsNondegenerate` under isomorphism. -/
theorem isNondegenerate_iff (e : S.Equiv T) : S.IsNondegenerate ↔ T.IsNondegenerate :=
  ⟨e.isNondegenerate_mp, e.symm.isNondegenerate_mp⟩

private theorem isCommutative_mp (e : S.Equiv T) (hS : S.IsCommutative) : T.IsCommutative := by
  rcases (isCommutative_iff_eqns S).mp hS with ⟨hmul, hθ⟩
  refine (isCommutative_iff_eqns T).mpr ⟨fun u v w ↦ ?_, fun u v ↦ funext fun w ↦ ?_⟩
  · have h := congr_arg e (hmul (e.symm u) (e.symm v) (e.symm w))
    simp only [apply_mul, apply_symm_apply] at h; exact h
  · have h := congr_arg e (congr_fun (hθ (e.symm u) (e.symm v)) (e.symm w))
    simp only [apply_mul, apply_theta, apply_symm_apply] at h; exact h

/-- Invariance of `PESolution.IsCommutative` under isomorphism. -/
theorem isCommutative_iff (e : S.Equiv T) : S.IsCommutative ↔ T.IsCommutative :=
  ⟨e.isCommutative_mp, e.symm.isCommutative_mp⟩

private theorem isCocommutative_mp (e : S.Equiv T) (hS : S.IsCocommutative) :
    T.IsCocommutative := by
  rcases (isCocommutative_iff_eqns S).mp hS with ⟨hmul, hθ⟩
  refine (isCocommutative_iff_eqns T).mpr ⟨fun u v w ↦ ?_, fun u v ↦ funext fun w ↦ ?_⟩
  · have h := congr_arg e (hmul (e.symm u) (e.symm v) (e.symm w))
    simp only [apply_mul, apply_theta, apply_symm_apply] at h; exact h
  · have h := congr_arg e (congr_fun (hθ (e.symm u) (e.symm v)) (e.symm w))
    simp only [Function.comp_apply, apply_theta, apply_symm_apply] at h; exact h

/-- Invariance of `PESolution.IsCocommutative` under isomorphism. -/
theorem isCocommutative_iff (e : S.Equiv T) : S.IsCocommutative ↔ T.IsCocommutative :=
  ⟨e.isCocommutative_mp, e.symm.isCocommutative_mp⟩

end Equiv

/-- Two PE solutions $S$ on $X$ and $T$ on $Y$ are isomorphic if there exists an isomorphism
`PESolution.Equiv S T`. -/
def Isomorphic (S : PESolution X) (T : PESolution Y) : Prop := Nonempty (S.Equiv T)
lemma isomorphic_def (S : PESolution X) (T : PESolution Y) :
    S.Isomorphic T = Nonempty (S.Equiv T) := rfl
@[simp, grind =] lemma isomorphic_iff (S : PESolution X) (T : PESolution Y) :
    S.Isomorphic T ↔ Nonempty (S.Equiv T) := Iff.rfl

namespace Isomorphic
variable {S : PESolution X} {T : PESolution Y} {U : PESolution Z}

/-- Reflexivity of `PESolution.Isomorphic`. -/
theorem refl (S : PESolution X) : S.Isomorphic S := ⟨Equiv.refl S⟩

/-- Symmetry of `PESolution.Isomorphic`. -/
theorem symm (h : S.Isomorphic T) : T.Isomorphic S := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `PESolution.Isomorphic`. -/
theorem trans (h₁ : S.Isomorphic T) (h₂ : T.Isomorphic U) : S.Isomorphic U :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Invariance of `PESolution.IsInvolutive` across isomorphic PE solutions. -/
theorem isInvolutive_iff (h : S.Isomorphic T) : S.IsInvolutive ↔ T.IsInvolutive :=
  let ⟨e⟩ := h; e.isInvolutive_iff

/-- Invariance of `PESolution.IsIdempotent` across isomorphic PE solutions. -/
theorem isIdempotent_iff (h : S.Isomorphic T) : S.IsIdempotent ↔ T.IsIdempotent :=
  let ⟨e⟩ := h; e.isIdempotent_iff

/-- Invariance of `PESolution.IsNondegenerate` across isomorphic PE solutions. -/
theorem isNondegenerate_iff (h : S.Isomorphic T) : S.IsNondegenerate ↔ T.IsNondegenerate :=
  let ⟨e⟩ := h; e.isNondegenerate_iff

/-- Invariance of `PESolution.IsCommutative` across isomorphic PE solutions. -/
theorem isCommutative_iff (h : S.Isomorphic T) : S.IsCommutative ↔ T.IsCommutative :=
  let ⟨e⟩ := h; e.isCommutative_iff

/-- Invariance of `PESolution.IsCocommutative` across isomorphic PE solutions. -/
theorem isCocommutative_iff (h : S.Isomorphic T) : S.IsCocommutative ↔ T.IsCocommutative :=
  let ⟨e⟩ := h; e.isCocommutative_iff

end Isomorphic

end Isomorphism

/-! ### 5. Monoid Properties of PE Solutions -/

section Monoid
variable {M : Type*} [Monoid M]

/-- In a monoid $M$, $\theta_x(1)$ is an idempotent element for every $x \in M$. -/
theorem isIdempotentElem_theta_one (S : PESolution M) (x : M) :
    IsIdempotentElem (S.theta x 1) := by
  simpa only [IsIdempotentElem, mul_one] using S.mul_theta x 1 1

/-- Pointwise monoid factorization $\theta_{\theta_x(1)}(\theta_x(y)) = \theta_1(y)$ for all
$x, y \in M$. -/
theorem theta_theta_one_apply (S : PESolution M) (x y : M) :
    S.theta (S.theta x 1) (S.theta x y) = S.theta 1 y := by
  simpa only [mul_one] using S.theta_theta x 1 y

/-- In a monoid $M$, $\theta_1 = \theta_{\theta_x(1)} \circ \theta_x$ for every $x \in M$. -/
theorem theta_one_eq_comp (S : PESolution M) (x : M) :
    S.theta 1 = S.theta (S.theta x 1) ∘ S.theta x :=
  funext fun y ↦ (S.theta_theta_one_apply x y).symm

/-- In a monoid $M$, $\theta_1(x) = \theta_1(1) \cdot \theta_1(x)$ for every $x \in M$. -/
theorem theta_one_eq_mul_self (S : PESolution M) (x : M) :
    S.theta 1 x = S.theta 1 1 * S.theta 1 x := by
  simpa only [one_mul] using (S.mul_theta 1 1 x).symm

/-- In a monoid $M$, $\theta_1(x)$ belongs to the right principal multiple set $\theta_1(1) M$ for
every $x \in M$. -/
theorem theta_one_mem_rightMul (S : PESolution M) (x : M) :
    ∃ m : M, S.theta 1 x = S.theta 1 1 * m :=
  ⟨S.theta 1 x, S.theta_one_eq_mul_self x⟩

/-- Pointwise monoid stabilization $\theta_{\theta_1(x)}(\theta_x(y)) = \theta_x(y)$ for all
$x, y \in M$. -/
theorem theta_theta_one_theta_apply (S : PESolution M) (x y : M) :
    S.theta (S.theta 1 x) (S.theta x y) = S.theta x y := by
  simpa only [one_mul] using S.theta_theta 1 x y

/-- In a monoid $M$, $\theta_x = \theta_{\theta_1(x)} \circ \theta_x$ for every $x \in M$. -/
theorem theta_eq_theta_theta_one_comp (S : PESolution M) (x : M) :
    S.theta x = S.theta (S.theta 1 x) ∘ S.theta x :=
  funext fun y ↦ (S.theta_theta_one_theta_apply x y).symm

end Monoid

end PESolution

/-! ### 6. Opposite Bijective PE Solution -/

section Opposite
variable {X : Type*}

/-- For a bijection $e : X \times X \simeq X \times X$, `oppositeEquiv e` is the opposite bijection
$e^{\mathrm{op}} = \tau \circ e^{-1} \circ \tau$, where $\tau(x, y) = (y, x)$. -/
def oppositeEquiv (e : (X × X) ≃ (X × X)) : (X × X) ≃ (X × X) :=
  (_root_.Equiv.prodComm X X).trans (e.symm.trans (_root_.Equiv.prodComm X X))
lemma oppositeEquiv_def (e : (X × X) ≃ (X × X)) :
    oppositeEquiv e =
      (_root_.Equiv.prodComm X X).trans (e.symm.trans (_root_.Equiv.prodComm X X)) := rfl
@[simp, grind =] lemma oppositeEquiv_apply (e : (X × X) ≃ (X × X)) (p : X × X) :
    oppositeEquiv e p = Prod.swap (e.symm (Prod.swap p)) := rfl
@[simp, grind =] lemma oppositeEquiv_symm (e : (X × X) ≃ (X × X)) :
    (oppositeEquiv e).symm =
      (_root_.Equiv.prodComm X X).trans (e.trans (_root_.Equiv.prodComm X X)) := rfl

/-- Taking the opposite bijection twice returns the original bijection. -/
@[simp, grind =]
theorem oppositeEquiv_oppositeEquiv (e : (X × X) ≃ (X × X)) :
    oppositeEquiv (oppositeEquiv e) = e := by
  ext ⟨x, y⟩ <;> rfl

private def rev3 (t : X × X × X) : X × X × X := (t.2.2, t.2.1, t.1)
private lemma rev3_rev3 (t : X × X × X) : rev3 (rev3 t) = t := by rcases t with ⟨_, _, _⟩; rfl

private lemma rev3_map12_oppositeEquiv (e : (X × X) ≃ (X × X)) (t : X × X × X) :
    rev3 (YangBaxter.map12 (oppositeEquiv e) (rev3 t)) = YangBaxter.map23 e.symm t := by
  rcases t with ⟨x, y, z⟩
  simp only [rev3, YangBaxter.map12_apply, YangBaxter.map23_apply, oppositeEquiv_apply,
    Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

private lemma rev3_map23_oppositeEquiv (e : (X × X) ≃ (X × X)) (t : X × X × X) :
    rev3 (YangBaxter.map23 (oppositeEquiv e) (rev3 t)) = YangBaxter.map12 e.symm t := by
  rcases t with ⟨x, y, z⟩
  simp only [rev3, YangBaxter.map12_apply, YangBaxter.map23_apply, oppositeEquiv_apply,
    Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

private lemma rev3_map13_oppositeEquiv (e : (X × X) ≃ (X × X)) (t : X × X × X) :
    rev3 (YangBaxter.map13 (oppositeEquiv e) (rev3 t)) = YangBaxter.map13 e.symm t := by
  rcases t with ⟨x, y, z⟩
  simp only [rev3, YangBaxter.map13_apply, oppositeEquiv_apply, Prod.swap_prod_mk, Prod.fst_swap,
    Prod.snd_swap]

private lemma map12_symm_cancel (e : (X × X) ≃ (X × X)) (t : X × X × X) :
    YangBaxter.map12 e (YangBaxter.map12 e.symm t) = t := by
  rcases t with ⟨x, y, z⟩
  rw [YangBaxter.map12_apply, YangBaxter.map12_apply, Prod.mk.eta, e.apply_symm_apply]

private lemma map23_symm_cancel (e : (X × X) ≃ (X × X)) (t : X × X × X) :
    YangBaxter.map23 e (YangBaxter.map23 e.symm t) = t := by
  rcases t with ⟨x, y, z⟩
  rw [YangBaxter.map23_apply, YangBaxter.map23_apply, Prod.mk.eta, e.apply_symm_apply]

private lemma map13_symm_cancel (e : (X × X) ≃ (X × X)) (t : X × X × X) :
    YangBaxter.map13 e (YangBaxter.map13 e.symm t) = t := by
  rcases t with ⟨x, y, z⟩
  rw [YangBaxter.map13_apply, YangBaxter.map13_apply, Prod.mk.eta, e.apply_symm_apply]

private theorem isPESolution_oppositeEquiv_of_isPESolution {e : (X × X) ≃ (X × X)}
    (he : IsPESolution e) : IsPESolution (oppositeEquiv e) := by
  rw [isPESolution_iff]
  funext t
  have hrev : ∀ {a b : X × X × X}, rev3 a = rev3 b → a = b :=
    fun {a b} h ↦ by rw [← rev3_rev3 a, h, rev3_rev3]
  refine hrev ?_
  have hL :
      rev3 ((YangBaxter.map23 (oppositeEquiv e) ∘ YangBaxter.map13 (oppositeEquiv e) ∘
        YangBaxter.map12 (oppositeEquiv e)) t) =
      YangBaxter.map12 e.symm (YangBaxter.map13 e.symm (YangBaxter.map23 e.symm (rev3 t))) := by
    simp only [Function.comp_apply]
    rw [← rev3_rev3 (YangBaxter.map13 (oppositeEquiv e) _), rev3_map23_oppositeEquiv,
      ← rev3_rev3 (YangBaxter.map12 (oppositeEquiv e) _), rev3_map13_oppositeEquiv,
      ← rev3_rev3 t, rev3_map12_oppositeEquiv, rev3_rev3]
  have hR :
      rev3 ((YangBaxter.map12 (oppositeEquiv e) ∘ YangBaxter.map23 (oppositeEquiv e)) t) =
      YangBaxter.map23 e.symm (YangBaxter.map12 e.symm (rev3 t)) := by
    simp only [Function.comp_apply]
    rw [← rev3_rev3 (YangBaxter.map23 (oppositeEquiv e) _), rev3_map12_oppositeEquiv,
      ← rev3_rev3 t, rev3_map23_oppositeEquiv, rev3_rev3]
  rw [hL, hR]
  set u := YangBaxter.map12 e.symm (YangBaxter.map13 e.symm (YangBaxter.map23 e.symm (rev3 t)))
  have hu : (YangBaxter.map23 e ∘ YangBaxter.map13 e ∘ YangBaxter.map12 e) u = rev3 t := by
    simp only [u, Function.comp_apply, map12_symm_cancel, map13_symm_cancel, map23_symm_cancel]
  rw [he] at hu
  have hsymm12 : ∀ w : X × X × X, YangBaxter.map12 e.symm (YangBaxter.map12 e w) = w :=
    fun w ↦ by simpa only [_root_.Equiv.symm_symm] using map12_symm_cancel e.symm w
  have hsymm23 : ∀ w : X × X × X, YangBaxter.map23 e.symm (YangBaxter.map23 e w) = w :=
    fun w ↦ by simpa only [_root_.Equiv.symm_symm] using map23_symm_cancel e.symm w
  rw [← hu, Function.comp_apply, hsymm12, hsymm23]

/-- A bijection $e : X \times X \simeq X \times X$ is a set-theoretical PE solution if and only if
its opposite bijection $e^{\mathrm{op}} = \tau \circ e^{-1} \circ \tau$ is a set-theoretical PE
solution. -/
theorem isPESolution_oppositeEquiv_iff (e : (X × X) ≃ (X × X)) :
    IsPESolution e ↔ IsPESolution (oppositeEquiv e) :=
  ⟨isPESolution_oppositeEquiv_of_isPESolution, fun h ↦ by
    simpa only [oppositeEquiv_oppositeEquiv] using isPESolution_oppositeEquiv_of_isPESolution h⟩

end Opposite

/-! ### 7. Foundational Examples of PE Solutions -/

section MilitaruExample
variable {X : Type*}

/-- Militaru's Cartesian product map $s(x, y) = (f(x), g(y))$ on $X \times X$ associated with a
pair of self-maps $f, g : X \to X$. -/
def militaruMap (f g : X → X) (p : X × X) : X × X := (f p.1, g p.2)
lemma militaruMap_def (f g : X → X) (p : X × X) : militaruMap f g p = (f p.1, g p.2) := rfl
@[simp, grind =] lemma militaruMap_apply (f g : X → X) (x y : X) :
    militaruMap f g (x, y) = (f x, g y) := rfl

/-- If $f, g : X \to X$ are commuting idempotent maps ($f^2 = f$, $g^2 = g$, $f \circ g =
g \circ f$), then `militaruMap f g` is a set-theoretical PE solution. -/
theorem isPESolution_militaruMap {f g : X → X}
    (hf : f ∘ f = f) (hg : g ∘ g = g) (hfg : f ∘ g = g ∘ f) :
    IsPESolution (militaruMap f g) := by
  refine (isPESolution_iff_forall _).mpr fun x y z ↦ ?_
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
    militaruMap_apply, Prod.mk.injEq]
  exact ⟨congr_fun hf x, congr_fun hfg y, congr_fun hg z⟩

/-- If $f^2 = f$ and $g^2 = g$, then `militaruMap f g` is idempotent on $X \times X$. -/
theorem militaruMap_comp_self {f g : X → X} (hf : f ∘ f = f) (hg : g ∘ g = g) :
    militaruMap f g ∘ militaruMap f g = militaruMap f g :=
  funext fun ⟨x, y⟩ ↦ Prod.ext (congr_fun hf x) (congr_fun hg y)

/-- If $f \circ g = g \circ f$, then `militaruMap f g` satisfies the set-theoretic quantum
Yang--Baxter equation (making it a P-QYBE solution when $f$ and $g$ are also idempotent). -/
theorem isQYBESolution_militaruMap {f g : X → X} (hfg : f ∘ g = g ∘ f) :
    YangBaxter.IsQYBESolution (militaruMap f g) :=
  (YangBaxter.IsLyubashenkoType.of_comm fun x ↦ (congr_fun hfg x).symm).1

/-- For any self-maps $f, g : X \to X$, `militaruMap f g` is commutative. -/
theorem isCommutativeMap_militaruMap (f g : X → X) : IsCommutativeMap (militaruMap f g) :=
  (isCommutativeMap_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- For any self-maps $f, g : X \to X$, `militaruMap f g` is cocommutative. -/
theorem isCocommutativeMap_militaruMap (f g : X → X) : IsCocommutativeMap (militaruMap f g) :=
  (isCocommutativeMap_iff_forall _).mpr fun _ _ _ ↦ rfl

end MilitaruExample

section EndomorphismExample
variable {S : Type*} [Semigroup S]

/-- Idempotent semigroup endomorphism PE solution $s(x, y) = (xy, \gamma(y))$ associated with
$\gamma \in \mathrm{End}(S)$ satisfying $\gamma(\gamma(x)) = \gamma(x)$. -/
def endomorphismSol (γ : S →ₙ* S) (hγ : ∀ x : S, γ (γ x) = γ x) : PESolution S where
  theta _ y := γ y
  mul_theta _ y z := (map_mul γ y z).symm
  theta_theta _ _ z := hγ z
@[simp, grind =] lemma endomorphismSol_theta (γ : S →ₙ* S) (hγ : ∀ x : S, γ (γ x) = γ x)
    (x y : S) : (endomorphismSol γ hγ).theta x y = γ y := rfl

/-- The PE solution `endomorphismSol γ hγ` is non-degenerate if and only if $\gamma =
\mathrm{id}_S$. -/
theorem isNondegenerate_endomorphismSol_iff (γ : S →ₙ* S) (hγ : ∀ x : S, γ (γ x) = γ x) :
    (endomorphismSol γ hγ).IsNondegenerate ↔ γ = MulHom.id S := by
  refine ⟨fun hnd ↦ DFunLike.ext γ (MulHom.id S) fun y ↦ (hnd y).1 (hγ y), fun h _ ↦ ?_⟩
  subst h; exact Function.bijective_id

end EndomorphismExample

/-- Kac--Takesaki PE solution $s_S(x, y) = (xy, y)$ on any semigroup $S$. -/
def kacTakesakiSol (S : Type*) [Semigroup S] : PESolution S :=
  endomorphismSol (MulHom.id S) (fun _ ↦ rfl)
lemma kacTakesakiSol_def (S : Type*) [Semigroup S] :
    kacTakesakiSol S = endomorphismSol (MulHom.id S) (fun _ ↦ rfl) := rfl
@[simp, grind =] lemma kacTakesakiSol_theta (S : Type*) [Semigroup S] (x y : S) :
    (kacTakesakiSol S).theta x y = y := rfl

/-- The Kac--Takesaki PE solution is non-degenerate on every semigroup $S$. -/
theorem isNondegenerate_kacTakesakiSol (S : Type*) [Semigroup S] :
    (kacTakesakiSol S).IsNondegenerate :=
  (isNondegenerate_endomorphismSol_iff (MulHom.id S) (fun _ ↦ rfl)).mpr rfl

/-- The Kac--Takesaki PE solution is cocommutative on every semigroup $S$. -/
theorem isCocommutative_kacTakesakiSol (S : Type*) [Semigroup S] :
    (kacTakesakiSol S).IsCocommutative :=
  (PESolution.isCocommutative_iff_eqns _).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

section NullThreeExample

/-- Three-element carrier $\{0, a, b\}$ equipped with the null semigroup multiplication
$x \cdot y = 0$. -/
inductive NullThree
  /-- The absorbing zero element $0$. -/
  | zero
  /-- The first non-zero element $a$. -/
  | a
  /-- The second non-zero element $b$. -/
  | b
  deriving DecidableEq

namespace NullThree

/-- Finite enumeration of `NullThree`. -/
instance instFintype : Fintype NullThree where
  elems := {.zero, .a, .b}
  complete x := by cases x <;> simp

/-- Null semigroup structure on `NullThree` with constant product `NullThree.zero`. -/
instance instSemigroup : Semigroup NullThree where
  mul _ _ := .zero
  mul_assoc _ _ _ := rfl
@[simp, grind =] lemma mul_eq (x y : NullThree) : x * y = .zero := rfl

/-- `NullThree` is a null semigroup in the sense of `Semigroup.IsNullSemigroup`. -/
theorem isNullSemigroup : Semigroup.IsNullSemigroup NullThree := ⟨.zero, fun _ _ ↦ rfl⟩

/-- Auxiliary map $\theta : \mathrm{NullThree} \to \mathrm{NullThree} \to \mathrm{NullThree}$ with
$\theta_0 = \mathrm{id}$ and $\theta_a = \theta_b$ swapping $a$ and $b$ while fixing $0$. -/
def theta : NullThree → NullThree → NullThree
  | .zero, y => y
  | .a, .zero => .zero
  | .a, .a => .b
  | .a, .b => .a
  | .b, .zero => .zero
  | .b, .a => .b
  | .b, .b => .a
@[simp, grind =] lemma theta_zero (y : NullThree) : theta .zero y = y := rfl
@[simp, grind =] lemma theta_a_zero : theta .a .zero = .zero := rfl
@[simp, grind =] lemma theta_a_a : theta .a .a = .b := rfl
@[simp, grind =] lemma theta_a_b : theta .a .b = .a := rfl
@[simp, grind =] lemma theta_b_zero : theta .b .zero = .zero := rfl
@[simp, grind =] lemma theta_b_a : theta .b .a = .b := rfl
@[simp, grind =] lemma theta_b_b : theta .b .b = .a := rfl

end NullThree

/-- Non-degenerate idempotent PE solution on the three-element null semigroup `NullThree` with
$\theta_0 = \mathrm{id}$ and $\theta_a = \theta_b = (a\;b)$. -/
def nullThreeSol : PESolution NullThree where
  theta := NullThree.theta
  mul_theta x y z := by cases x <;> cases y <;> cases z <;> rfl
  theta_theta x y z := by cases x <;> cases y <;> cases z <;> rfl
@[simp, grind =] lemma nullThreeSol_theta (x y : NullThree) :
    nullThreeSol.theta x y = NullThree.theta x y := rfl

/-- `nullThreeSol` is an idempotent PE solution. -/
theorem isIdempotent_nullThreeSol : nullThreeSol.IsIdempotent :=
  (PESolution.isIdempotent_iff_eqns _).mpr fun x y ↦ by cases x <;> cases y <;> exact ⟨rfl, rfl⟩

/-- `nullThreeSol` is a non-degenerate PE solution. -/
theorem isNondegenerate_nullThreeSol : nullThreeSol.IsNondegenerate :=
  fun x ↦ Function.Involutive.bijective fun y ↦ by cases x <;> cases y <;> rfl

/-- `nullThreeSol` is simultaneously idempotent and non-degenerate on `NullThree`. -/
theorem isIdempotent_and_isNondegenerate_nullThreeSol :
    nullThreeSol.IsIdempotent ∧ nullThreeSol.IsNondegenerate :=
  ⟨isIdempotent_nullThreeSol, isNondegenerate_nullThreeSol⟩

end NullThreeExample

section PermExpGroupExample

/-- If $\sigma \in \mathrm{Sym}(n)$ satisfies $\sigma^{(\sigma(i)).\mathrm{val} + 2} =
\sigma^{i.\mathrm{val} + 1}$ for all $i \in \mathrm{Fin}\,n$ (corresponding to
$\sigma^{\sigma(i) + 1} = \sigma^i$ on $E = \{1, \dots, n\}$ via $i \mapsto i.\mathrm{val} + 1$),
then $\sigma^{((\sigma^k)(j)).\mathrm{val} + 1 + k} = \sigma^{j.\mathrm{val} + 1}$ for every
$k \ge 1$ and $j \in \mathrm{Fin}\,n$. -/
theorem perm_pow_val_add_two_induction {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1)) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ j : Fin n, σ ^ (((σ ^ k) j).val + 1 + k) = σ ^ (j.val + 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro j
    rcases eq_or_lt_of_le hk with hm | hm
    · obtain rfl : m = 0 := by omega
      rw [Nat.zero_add, pow_one]
      exact hσ j
    · have hm1 : 1 ≤ m := by omega
      have hexp : (((σ ^ (m + 1)) j).val + 1 + (m + 1)) = ((σ ((σ ^ m) j)).val + 2) + m := by
        rw [pow_succ', Equiv.Perm.mul_apply]; omega
      rw [hexp, pow_add, hσ ((σ ^ m) j), ← pow_add]
      exact ih hm1 j

/-- Bijective PE solution on the left group `Semigroup.LeftZeroSemigroup (Fin n) × G` determined by
a group $G$ and a permutation $\sigma \in \mathrm{Sym}(n)$ satisfying
$\sigma^{(\sigma(i)).\mathrm{val} + 2} = \sigma^{i.\mathrm{val} + 1}$, given by
$s((i, a), (j, b)) = ((i, ab), (\sigma^{i.\mathrm{val} + 1}(j), b))$. -/
def permExpGroupSol (G : Type*) [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1)) :
    PESolution (Semigroup.LeftZeroSemigroup (Fin n) × G) where
  theta p q := (⟨(σ ^ (p.1.val.val + 1)) q.1.val⟩, q.2)
  mul_theta _ _ _ := Prod.ext (Semigroup.LeftZeroSemigroup.mul_eq _ _) rfl
  theta_theta p q r := by
    refine Prod.ext (Semigroup.LeftZeroSemigroup.ext ?_) rfl
    have hk : 1 ≤ p.1.val.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hmul :
        (σ ^ (((σ ^ (p.1.val.val + 1)) q.1.val).val + 1))
            ((σ ^ (p.1.val.val + 1)) r.1.val) =
          (σ ^ (((σ ^ (p.1.val.val + 1)) q.1.val).val + 1 + (p.1.val.val + 1))) r.1.val := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
    change (σ ^ (((σ ^ (p.1.val.val + 1)) q.1.val).val + 1))
        ((σ ^ (p.1.val.val + 1)) r.1.val) = (σ ^ (q.1.val.val + 1)) r.1.val
    rw [hmul, perm_pow_val_add_two_induction σ hσ hk q.1.val]
@[simp, grind =] lemma permExpGroupSol_theta (G : Type*) [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1))
    (p q : Semigroup.LeftZeroSemigroup (Fin n) × G) :
    (permExpGroupSol G σ hσ).theta p q = (⟨(σ ^ (p.1.val.val + 1)) q.1.val⟩, q.2) := rfl

/-- For every group $G$ and valid permutation $\sigma \in \mathrm{Sym}(n)$, the PE solution
`permExpGroupSol G σ hσ` is bijective on
`(Semigroup.LeftZeroSemigroup (Fin n) × G) × (Semigroup.LeftZeroSemigroup (Fin n) × G)`. -/
theorem bijective_permExpGroupSol (G : Type*) [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1)) :
    Function.Bijective (permExpGroupSol G σ hσ).toMap := by
  let inv : (Semigroup.LeftZeroSemigroup (Fin n) × G) ×
      (Semigroup.LeftZeroSemigroup (Fin n) × G) →
      (Semigroup.LeftZeroSemigroup (Fin n) × G) ×
        (Semigroup.LeftZeroSemigroup (Fin n) × G) :=
    fun ⟨⟨i, c⟩, ⟨j, b⟩⟩ ↦ ((i, c * b⁻¹), (⟨(σ ^ (i.val.val + 1)).symm j.val⟩, b))
  refine ⟨Function.LeftInverse.injective (g := inv) ?_,
    Function.RightInverse.surjective (g := inv) ?_⟩
  · rintro ⟨⟨⟨i⟩, a⟩, ⟨⟨j⟩, b⟩⟩
    simp only [inv, PESolution.toMap_apply, Prod.mk_mul_mk, Semigroup.LeftZeroSemigroup.mul_eq,
      permExpGroupSol_theta, mul_inv_cancel_right, _root_.Equiv.symm_apply_apply]
  · rintro ⟨⟨⟨i⟩, c⟩, ⟨⟨j⟩, b⟩⟩
    simp only [inv, PESolution.toMap_apply, Prod.mk_mul_mk, Semigroup.LeftZeroSemigroup.mul_eq,
      permExpGroupSol_theta, inv_mul_cancel_right, _root_.Equiv.apply_symm_apply]

/-- For $n \ge 1$, the PE solution `permExpGroupSol G σ hσ` is involutive if and only if
$b^2 = 1$ for all $b \in G$ and $\sigma^2 = 1$. -/
theorem isInvolutive_permExpGroupSol_iff (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1)) :
    (permExpGroupSol G σ hσ).IsInvolutive ↔ (∀ b : G, b ^ 2 = 1) ∧ σ ^ 2 = 1 := by
  rw [PESolution.isInvolutive_iff_eqns]
  constructor
  · intro h
    let i₀ : Semigroup.LeftZeroSemigroup (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun b ↦ ?_, Equiv.ext fun j ↦ ?_⟩
    · have hb := congr_arg Prod.snd (h (i₀, 1) (i₀, b)).1
      simpa only [Prod.mk_mul_mk, permExpGroupSol_theta, one_mul, sq] using hb
    · have hj := congr_arg (fun p ↦ p.1.val) (h (i₀, 1) (⟨j⟩, 1)).2
      simpa only [i₀, Prod.mk_mul_mk, Semigroup.LeftZeroSemigroup.mul_eq, permExpGroupSol_theta,
        zero_add, pow_one, sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hj
  · rintro ⟨hG, hσ2⟩ ⟨⟨i⟩, a⟩ ⟨⟨j⟩, b⟩
    refine ⟨Prod.ext rfl ?_, Prod.ext (Semigroup.LeftZeroSemigroup.ext ?_) rfl⟩
    · change a * b * b = a; rw [mul_assoc, ← sq, hG b, mul_one]
    · change (σ ^ (i.val + 1)) ((σ ^ (i.val + 1)) j) = j
      have hpow : (σ ^ (i.val + 1)) * (σ ^ (i.val + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, hσ2, one_pow]
      exact Equiv.congr_fun hpow j

/-- Counterexample on $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, $n = 2$, and
$\sigma = 1 \in \mathrm{Sym}(2)$: the group $G$ has finite exponent $2$, $\sigma$ satisfies
$\sigma^{(\sigma(i)).\mathrm{val} + 2} = \sigma^{i.\mathrm{val} + 1}$ for all
$i \in \mathrm{Fin}\,2$, and `permExpGroupSol G σ _` is involutive, yet $\mathrm{ord}(\sigma) = 1
\neq 2$. -/
theorem permExpGroupSol_involutive_counterexample :
    Monoid.ExponentExists (Multiplicative (ZMod 2)) ∧
      Monoid.exponent (Multiplicative (ZMod 2)) = 2 ∧
      ∃ (σ : Equiv.Perm (Fin 2))
        (hσ : ∀ i : Fin 2, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1)),
        (permExpGroupSol (Multiplicative (ZMod 2)) σ hσ).IsInvolutive ∧
          orderOf σ = 1 ∧ orderOf σ ≠ 2 := by
  have hpow2 : ∀ g : Multiplicative (ZMod 2), g ^ 2 = 1 := by
    intro g; obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g; fin_cases x <;> rfl
  have hexists : Monoid.ExponentExists (Multiplicative (ZMod 2)) := ⟨2, by decide, hpow2⟩
  have hexp : Monoid.exponent (Multiplicative (ZMod 2)) = 2 := by
    have hle := Monoid.exponent_min' 2 (by decide) hpow2
    have hpos := Monoid.exponent_pos_of_exists 2 (by decide) hpow2
    have hne1 : Monoid.exponent (Multiplicative (ZMod 2)) ≠ 1 := by
      intro h1
      have hg := Monoid.pow_exponent_eq_one (Multiplicative.ofAdd (1 : ZMod 2))
      rw [h1, pow_one] at hg
      exact absurd (Multiplicative.ofAdd.injective hg) (by decide)
    omega
  refine ⟨hexists, hexp, 1, fun _ ↦ by simp only [one_pow], ?_, orderOf_one,
    by rw [orderOf_one]; decide⟩
  exact (isInvolutive_permExpGroupSol_iff (Multiplicative (ZMod 2)) (by decide) 1 _).mpr
    ⟨hpow2, one_pow 2⟩

/-- Non-degenerate involutive witness on $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and
$n = 2$ using the transposition $\sigma = (0\;1) \in \mathrm{Sym}(2)$ of order $2$. -/
theorem permExpGroupSol_swap_involutive :
    ∃ (σ : Equiv.Perm (Fin 2))
      (hσ : ∀ i : Fin 2, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1)),
      (permExpGroupSol (Multiplicative (ZMod 2)) σ hσ).IsInvolutive ∧ orderOf σ = 2 := by
  let σ : Equiv.Perm (Fin 2) := _root_.Equiv.swap 0 1
  have hσ2 : σ ^ 2 = 1 := by ext i; fin_cases i <;> rfl
  have hσ : ∀ i : Fin 2, σ ^ ((σ i).val + 2) = σ ^ (i.val + 1) := by
    intro i; fin_cases i
    · change σ ^ 3 = σ ^ 1; rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, hσ2, one_mul]
    · rfl
  have hpow2 : ∀ g : Multiplicative (ZMod 2), g ^ 2 = 1 := by
    intro g; obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g; fin_cases x <;> rfl
  have hne1 : σ ≠ 1 := fun h ↦ absurd (_root_.Equiv.congr_fun h 0) (by decide)
  refine ⟨σ, hσ, (isInvolutive_permExpGroupSol_iff _ (by decide) σ hσ).mpr ⟨hpow2, hσ2⟩, ?_⟩
  exact orderOf_eq_prime hσ2 hne1

end PermExpGroupExample

end Papers.arxiv_2312_16958

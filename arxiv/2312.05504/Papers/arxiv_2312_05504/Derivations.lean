module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Incidence
   Coalgebras: Automorphisms and Derivations", arXiv:2312.05504,
   https://arxiv.org/abs/2312.05504v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05504.Automorphisms

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chapter III (§§9–12): Derivation Space of Incidence Coalgebras

This module formalizes Chapter III (Sections 9–12) of Krylov and Tuganbaev, *Incidence Coalgebras:
Automorphisms and Derivations* (`arXiv:2312.05504v1`), together with a concrete joint
intended-domain non-vacuity witness on the 4-element Boolean diamond poset `Finset (Fin 2)` over
`ℚ`:

1. **Section 9 — On Spaces `Der(I(X, F))`**:
   - **Corollary 9.1(1, 2)** (`der_upperRight_zero`, `der_eq_lower_triangular`,
     `derAlpha_is_derivation`, `derBeta_is_derivation`, `derDelta_is_bimoduleDerivation`,
     `derBeta_left_smul_of_delta_eq_zero`, `derBeta_right_smul_of_delta_eq_zero`): lower-triangular
     matrix decomposition
     $\bigl(\begin{smallmatrix} \alpha & 0 \\ \delta & \beta \end{smallmatrix}\bigr)$
     of every derivation $d \in \mathrm{Der}_F(I(X, F))$ along $A = L_1 \oplus M_1$ and its
     bimodule Leibniz laws when $\delta = 0$.
   - **Lemma 9.2** (`isCompl_innerZero_innerOne_derA`):
     $\mathrm{In}(\mathrm{Der}\, A) = \mathrm{In}_0(\mathrm{Der}\, A) \oplus
     \mathrm{In}_1(\mathrm{Der}\, A)$.
   - **Definition 9.3 & Proposition 9.4** (`AdditiveSystem`, `addSystemEquivAddDerA`):
     additive systems $\{c_{xy} \in F \mid x < y\}$ and their $F$-linear isomorphism with
     $\mathrm{Add}\, A$.
   - **Theorem 9.5** (`isCompl_innerOne_addDerA`, `derIncidenceAlgebraDirectSumEquiv`):
     $\mathrm{Der}\, A = \mathrm{In}_1(\mathrm{Der}\, A) \oplus \mathrm{Add}\, A$.
2. **Section 10 — Derivation Space `Der C`**:
   - **Definition 10.1** (`IsCoalgDerivation`, `coalgDerSubmodule`): coderivations
     $\Delta \circ d = (d \otimes 1 + 1 \otimes d) \circ \Delta$ and the $F$-vector space
     $\mathrm{Der}\, C$.
   - **Lemma 10.2** (`dualConvMap_mem_der_of_coalgDer`, `gammaCoalgDerLinearMap`,
     `gammaCoalgDerLinearMap_injective`): if $d \in \mathrm{Der}\, C$, then
     $d^* \in \mathrm{Der}\, C^*$, inducing injective $F$-linear maps
     $\Gamma : \mathrm{Der}\, C \to \mathrm{Der}\, C^*$ and
     $\Theta : \mathrm{Der}\, C \to \mathrm{Der}\, A$ (`thetaDerLinearMap`,
     `thetaDerLinearMap_injective`).
   - Additive coalgebra derivations $\mathrm{Add}\, C$ (`addCoalgDer`, `addCoalgDerSubmodule`) and
     **Proposition 10.3** (`theta_addCoalgDer`, `addCoalgDerEquivAddAlgDer`): $\Theta$ restricts to
     an $F$-linear isomorphism $\mathrm{Add}\, C \simeq_F \mathrm{Add}\, A$.
3. **Section 11 — Inner Derivations of `Co(X, F)`**:
   - **Definition 11.1** (`IsInnerCoalgDer`, `innerCoalgDerSubmodule`): a derivation $\nu$ of an
     arbitrary coalgebra $C$ is inner iff $\nu^*$ is an inner derivation of $C^*$.
   - Explicit inner coalgebra derivation $\nu_g([x, y]) = \sum_{x \le u \le y} g(u, y)[x, u] -
     \sum_{x \le v \le y} g(x, v)[v, y]$ (`toInnerCoalgDer`) and **Proposition 11.2**
     (`isCoalgDerivation_toInnerCoalgDerLinearMap`, `theta_toInnerCoalgDer`,
     `toInnerCoalgDer_mem_innerCoalgDer`).
   - **Corollaries 11.3 & 11.4** (`innerCoalgDerEquivInnerAlgDer`, `innerZeroCoalgDerSubmodule`,
     `innerOneCoalgDerSubmodule`, `isCompl_innerZero_innerOne_coalgDer`):
     $\mathrm{In}(\mathrm{Der}\, C) \simeq_F \mathrm{In}(\mathrm{Der}\, A)$ via $\Theta$, and
     $\mathrm{In}(\mathrm{Der}\, C) = \mathrm{In}_0(\mathrm{Der}\, C) \oplus
     \mathrm{In}_1(\mathrm{Der}\, C)$.
4. **Section 12 — Description of Derivation Space `Der C`**:
   - **Theorem 12.1(1, 2)** (`innerCoalgDer_sup_addCoalgDer_eq_top`,
     `isCompl_innerOne_addCoalgDer`, `coalgDerDirectSumEquiv`, `thetaDerLinearEquiv`):
     $\mathrm{Der}\, C = \mathrm{In}(\mathrm{Der}\, C) + \mathrm{Add}\, C =
     \mathrm{In}_1(\mathrm{Der}\, C) \oplus \mathrm{Add}\, C$, and
     $\Theta : \mathrm{Der}\, C \simeq_F \mathrm{Der}\, A$ is an $F$-linear isomorphism.

## Source correspondence

- `main.tex` (`arXiv:2312.05504v1`, lines 527–744):
  Corollary 9.1, Lemma 9.2, Definition 9.3, Proposition 9.4, Theorem 9.5, Definition 10.1,
  Lemma 10.2, Proposition 10.3, Definition 11.1, Proposition 11.2, Corollary 11.3, Corollary 11.4,
  Theorem 12.1.

## Formalization Notes

None in Chapter III.
-/

@[expose] public section

namespace Papers.arxiv_2312_05504

open scoped TensorProduct
open Finset MulOpposite WithConv IncidenceCoalgebra IncidenceAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 9: On Spaces `Der(I(X, F))` (Cor 9.1, Lem 9.2, Def 9.3, Prop 9.4, Thm 9.5) -/

section Section9

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- **Corollary 9.1(1), vanishing upper-right block**: For every $d \in \mathrm{Der}_F(I(X, F))$,
the upper-right matrix block $\gamma : M_1 \to L_1$ vanishes. -/
theorem der_upperRight_zero
    (d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X)) :
    derGamma F X d = 0 :=
  derGamma_eq_zero F X d

/-- **Corollary 9.1(1), lower-triangular matrix form**: Every derivation
$d \in \mathrm{Der}_F(I(X, F))$ has lower-triangular matrix decomposition
$d(l + m) = \alpha(l) + (\delta(l) + \beta(m))$ along $A = L_1 \oplus M_1$. -/
theorem der_eq_lower_triangular
    (d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X))
    (f : IncidenceAlgebra F X) :
    (d : Module.End F (IncidenceAlgebra F X)) f =
      (derAlpha F X d (diagPartLinearMap F X f)).1 +
        ((derDelta F X d (diagPartLinearMap F X f)).1 +
          (derBeta F X d (strictPartLinearMap F X f)).1) :=
  der_eq_matrix_blocks F X d f

/-- **Corollary 9.1(1), $\alpha \in \mathrm{Der}_F(L_1)$**: The upper-left block $\alpha$ is a
derivation of $L_1$. -/
theorem derAlpha_is_derivation
    (d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X)) :
    derAlpha F X d ∈ TauCeti.derivationLieAlgebra F (diagSubalgebra F X) :=
  derAlpha_mem_derivationLieAlgebra F X d

/-- **Corollary 9.1(1), $\beta \in \mathrm{Der}_F(M_1)$**: The lower-right block $\beta$ is a
derivation of the non-unital algebra $M_1$. -/
theorem derBeta_is_derivation
    (d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X)) :
    derBeta F X d ∈ TauCeti.derivationLieAlgebra F (strictNonUnitalSubalgebra F X) :=
  derBeta_mem_derivationLieAlgebra F X d

/-- **Corollary 9.1(1), $\delta \in \mathrm{Der}_F(L_1, M_1)$**: The lower-left block $\delta$ is a
derivation of $L_1$ with values in the $L_1$–$L_1$-bimodule $M_1$. -/
def derDelta_is_bimoduleDerivation
    (d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X)) :
    TauCeti.BimoduleDerivation F (diagSubalgebra F X) (strictNonUnitalSubalgebra F X) :=
  derDeltaBimoduleDerivation F X d

/-- **Corollary 9.1(2), left bimodule Leibniz rule**: If $\delta = 0$, then
$\beta(a \cdot m) = \alpha(a) \cdot m + a \cdot \beta(m)$ for all $a \in L_1$ and $m \in M_1$. -/
theorem derBeta_left_smul_of_delta_eq_zero
    {d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X)} (hδ : derDelta F X d = 0)
    (a : diagSubalgebra F X) (m : strictNonUnitalSubalgebra F X) :
    derBeta F X d (a • m) = derAlpha F X d a • m + a • derBeta F X d m :=
  derBeta_smul_left_of_derDelta_eq_zero F X hδ a m

/-- **Corollary 9.1(2), right bimodule Leibniz rule**: If $\delta = 0$, then
$\beta(c \cdot b) = \beta(c) \cdot b + c \cdot \alpha(b)$ for all $b \in L_1$ and $c \in M_1$. -/
theorem derBeta_right_smul_of_delta_eq_zero
    {d : TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X)} (hδ : derDelta F X d = 0)
    (b : diagSubalgebra F X) (c : strictNonUnitalSubalgebra F X) :
    derBeta F X d (op b • c) = op b • derBeta F X d c + op (derAlpha F X d b) • c :=
  derBeta_smul_right_of_derDelta_eq_zero F X hδ b c

/-- **Lemma 9.2**: Direct-sum decomposition of inner derivations
$\mathrm{In}(\mathrm{Der}\, A) = \mathrm{In}_0(\mathrm{Der}\, A) \oplus
\mathrm{In}_1(\mathrm{Der}\, A)$. -/
theorem isCompl_innerZero_innerOne_derA :
    IsCompl
      ((innerZeroDerSubmodule F X).comap (innerDerSubmodule F X).subtype)
      ((innerOneDerSubmodule F X).comap (innerDerSubmodule F X).subtype) :=
  isCompl_innerZero_innerOne_der F X

omit [LocallyFiniteOrder X] [DecidableEq X] in
/-- **Definition 9.3**: An additive system $\{c_{xy} \in F \mid x < y\}$ satisfying
$c_{xz} + c_{zy} = c_{xy}$ for all $x < z < y$. -/
abbrev AdditiveSystem := IncidenceAlgebra.AdditiveCocycle F X

/-- **Proposition 9.4**: $F$-linear isomorphism (in particular one-to-one correspondence) between
additive systems $\{c_{xy} \in F \mid x < y\}$ and additive derivations $\mathrm{Add}\, A$ of
$I(X, F)$. -/
noncomputable def addSystemEquivAddDerA :
    AdditiveSystem F X ≃ₗ[F] addDerSubmodule F X :=
  AdditiveCocycle.toAddDerLinearEquiv F X

/-- **Theorem 9.5**: Direct-sum decomposition
$\mathrm{Der}\, A = \mathrm{In}_1(\mathrm{Der}\, A) \oplus \mathrm{Add}\, A$. -/
theorem isCompl_innerOne_addDerA :
    IsCompl (innerOneDerSubmodule F X) (addDerSubmodule F X) :=
  isCompl_innerOne_addDer F X

/-- Explicit $F$-linear isomorphism $(\mathrm{In}_1(\mathrm{Der}\, A) \times \mathrm{Add}\, A)
\simeq_F \mathrm{Der}(I(X, F))$ witnessing Theorem 9.5. -/
noncomputable def derIncidenceAlgebraDirectSumEquiv :
    (innerOneDerSubmodule F X × addDerSubmodule F X) ≃ₗ[F]
      TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X) :=
  innerOneAddDerEquiv F X

end Section9

/-! ### Section 10: Derivation Space `Der C` (Def 10.1, Lem 10.2, Prop 10.3) -/

section Section10General

variable (F C : Type*) [Field F] [AddCommGroup C] [Module F C] [Coalgebra F C]

/-- **Definition 10.1**: A linear mapping $d : C \to C$ is a *derivation* (coderivation) of the
coalgebra $C$ over $F$ if $\Delta \circ d = (d \otimes 1 + 1 \otimes d) \circ \Delta$. -/
abbrev IsCoalgDerivation (d : C →ₗ[F] C) : Prop :=
  Coalgebra.IsCoderivation F C d

/-- The derivation space $\mathrm{Der}\, C$ of an arbitrary coalgebra $C$ over $F$, as an
$F$-subspace of $\mathrm{End}_F(C)$. -/
abbrev coalgDerSubmodule : Submodule F (Module.End F C) :=
  Coalgebra.endCoderivationSubmodule F C

variable {F C} in
/-- **Lemma 10.2**: If $d \in \mathrm{Der}\, C$, then $d^* \in \mathrm{Der}\, C^*$. -/
theorem dualConvMap_mem_der_of_coalgDer {d : C →ₗ[F] C} (hd : IsCoalgDerivation F C d) :
    Coalgebra.dualConvMap d ∈ TauCeti.derivationLieAlgebra F (TauCeti.ConvolutionDual F C) :=
  hd.dualConvMap_mem_derivationLieAlgebra

/-- Injective $F$-linear map $\Gamma : \mathrm{Der}\, C \to \mathrm{Der}\, C^*$ sending $d$ to
$d^*$. -/
def gammaCoalgDerLinearMap :
    coalgDerSubmodule F C →ₗ[F]
      TauCeti.derivationLieAlgebra F (TauCeti.ConvolutionDual F C) :=
  Coalgebra.dualDerLinearMap F C

/-- Injectivity of $\Gamma : \mathrm{Der}\, C \to \mathrm{Der}\, C^*$ over a field $F$. -/
theorem gammaCoalgDerLinearMap_injective :
    Function.Injective (gammaCoalgDerLinearMap F C) :=
  Coalgebra.dualDerLinearMap_injective_of_free

end Section10General

section Section10Incidence

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- $F$-linear isomorphism $\Phi^* : \mathrm{Der}(\mathrm{Co}(X, F)^*) \simeq_F
\mathrm{Der}(I(X, F))$ induced by $\Phi : \mathrm{Co}(X, F)^* \simeq_F I(X, F)$ via conjugation
$\eta \mapsto \Phi \circ \eta \circ \Psi$. -/
noncomputable def phiStarDerEquiv :
    TauCeti.derivationLieAlgebra F (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X)) ≃ₗ[F]
      TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X) where
  toFun η :=
    ⟨phiStarEndEquiv F X (η : Module.End F (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X))),
      by
        rw [TauCeti.mem_derivationLieAlgebra]
        intro f g
        rw [phiStarEndEquiv_apply, map_mul,
          TauCeti.derivationLieAlgebra.leibniz η (psiAlgEquiv F X f) (psiAlgEquiv F X g),
          map_add, map_mul, map_mul, (phiAlgEquiv F X).apply_symm_apply,
          (phiAlgEquiv F X).apply_symm_apply]
        rfl⟩
  invFun ξ :=
    ⟨psiStarEndEquiv F X (ξ : Module.End F (IncidenceAlgebra F X)),
      by
        rw [TauCeti.mem_derivationLieAlgebra]
        intro χ₁ χ₂
        rw [psiStarEndEquiv_apply, map_mul,
          TauCeti.derivationLieAlgebra.leibniz ξ (phiAlgEquiv F X χ₁) (phiAlgEquiv F X χ₂),
          map_add, map_mul, map_mul, (phiAlgEquiv F X).symm_apply_apply,
          (phiAlgEquiv F X).symm_apply_apply]
        rfl⟩
  left_inv η := by
    apply Subtype.ext
    exact (phiStarEndEquiv F X).symm_apply_apply _
  right_inv ξ := by
    apply Subtype.ext
    exact (phiStarEndEquiv F X).apply_symm_apply _
  map_add' η₁ η₂ := by
    apply Subtype.ext
    exact map_add (phiStarEndEquiv F X) _ _
  map_smul' r η := by
    apply Subtype.ext
    exact (phiStarEndEquiv F X).toLinearEquiv.map_smul r (η : Module.End F _)

/-- Injective $F$-linear map
$\Theta = \Phi^* \circ \Gamma : \mathrm{Der}(\mathrm{Co}(X, F)) \to \mathrm{Der}(I(X, F))$
(`main.tex` line 635). -/
noncomputable def thetaDerLinearMap :
    coalgDerSubmodule F (IncidenceCoalgebra F X) →ₗ[F]
      TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X) :=
  (phiStarDerEquiv F X).toLinearMap.comp
    (gammaCoalgDerLinearMap F (IncidenceCoalgebra F X))

/-- Compatibility of `thetaDerLinearMap` with `thetaEndAntiHom` on underlying $F$-linear maps. -/
theorem coe_thetaDerLinearMap (d : coalgDerSubmodule F (IncidenceCoalgebra F X)) :
    (thetaDerLinearMap F X d : Module.End F (IncidenceAlgebra F X)) =
      (thetaEndAntiHom F X d.1).unop := rfl

/-- Pointwise evaluation of $\Theta(d)$ on $f \in I(X, F)$ and $x \le y$. -/
theorem thetaDerLinearMap_apply_apply (d : coalgDerSubmodule F (IncidenceCoalgebra F X))
    (f : IncidenceAlgebra F X) {x y : X} (hxy : x ≤ y) :
    ((thetaDerLinearMap F X d : Module.End F (IncidenceAlgebra F X)) f) x y =
      (psiAlgEquiv F X f).ofConv (d.1 (interval F hxy)) :=
  thetaEnd_apply_apply d.1 f hxy

/-- Injectivity of $\Theta : \mathrm{Der}(\mathrm{Co}(X, F)) \to \mathrm{Der}(I(X, F))$. -/
theorem thetaDerLinearMap_injective :
    Function.Injective (thetaDerLinearMap F X) :=
  (phiStarDerEquiv F X).injective.comp (gammaCoalgDerLinearMap_injective F _)

/-- Underlying $F$-linear map $\lambda_c([x, y]) = c_{xy} [x, y]$ ($c_{xx} = 0$) associated to an
additive system $c = \{c_{xy} \in F \mid x < y\}$. -/
noncomputable def addCoalgLinearMap (c : AdditiveSystem F X) :
    IncidenceCoalgebra F X →ₗ[F] IncidenceCoalgebra F X :=
  lift fun p ↦ c.evalLE p.le • interval F p.le

theorem isCoalgDerivation_addCoalgLinearMap (c : AdditiveSystem F X) :
    IsCoalgDerivation F (IncidenceCoalgebra F X) (addCoalgLinearMap F X c) := by
  rw [IsCoalgDerivation, Coalgebra.isCoderivation_def, Coalgebra.isCoderivationAlong_def]
  refine lhom_ext fun p ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, addCoalgLinearMap, lift_apply_interval, map_smul,
    comul_interval, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz := mem_Icc.mp z.2
  rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
  change c.evalLE p.le • (interval F hz.1 ⊗ₜ[F] interval F hz.2) =
    (interval F hz.1 ⊗ₜ[F]
      lift (fun q ↦ c.evalLE q.le • interval F q.le) (interval F hz.2)) +
    (lift (fun q ↦ c.evalLE q.le • interval F q.le) (interval F hz.1) ⊗ₜ[F]
      interval F hz.2)
  rw [lift_apply_interval (p := ⟨p.fst, z.1, hz.1⟩),
    lift_apply_interval (p := ⟨z.1, p.snd, hz.2⟩),
    ← c.evalLE_add hz.1 hz.2, add_comm (c.evalLE hz.1), add_smul,
    ← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']

/-- The additive coalgebra derivation $\lambda_c \in \mathrm{Der}(\mathrm{Co}(X, F))$ associated to
an additive system $c = \{c_{xy} \in F \mid x < y\}$ (`main.tex` line 641). -/
noncomputable def addCoalgDer :
    AdditiveSystem F X →ₗ[F] coalgDerSubmodule F (IncidenceCoalgebra F X) where
  toFun c :=
    ⟨addCoalgLinearMap F X c,
      Coalgebra.mem_endCoderivationSubmodule.mpr (isCoalgDerivation_addCoalgLinearMap F X c)⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    refine lhom_ext fun p ↦ ?_
    change lift (fun q ↦ (c₁ + c₂).evalLE q.le • interval F q.le) (interval F p.le) =
      lift (fun q ↦ c₁.evalLE q.le • interval F q.le) (interval F p.le) +
        lift (fun q ↦ c₂.evalLE q.le • interval F q.le) (interval F p.le)
    rw [lift_apply_interval, lift_apply_interval, lift_apply_interval,
      AdditiveCocycle.evalLE_add_system, add_smul]
  map_smul' r c := by
    apply Subtype.ext
    refine lhom_ext fun p ↦ ?_
    change lift (fun q ↦ (r • c).evalLE q.le • interval F q.le) (interval F p.le) =
      r • lift (fun q ↦ c.evalLE q.le • interval F q.le) (interval F p.le)
    rw [lift_apply_interval, lift_apply_interval, AdditiveCocycle.evalLE_smul, smul_assoc]

@[simp]
theorem addCoalgDer_apply_interval (c : AdditiveSystem F X) {x y : X} (hxy : x ≤ y) :
    (addCoalgDer F X c).1 (interval F hxy) = c.evalLE hxy • interval F hxy :=
  lift_apply_interval (fun q ↦ c.evalLE q.le • interval F q.le) ⟨x, y, hxy⟩

/-- The $F$-subspace $\mathrm{Add}\, C \le \mathrm{Der}(\mathrm{Co}(X, F))$ of additive coalgebra
derivations (`main.tex` line 643). -/
noncomputable def addCoalgDerSubmodule :
    Submodule F (coalgDerSubmodule F (IncidenceCoalgebra F X)) :=
  LinearMap.range (addCoalgDer F X)

/-- Key identity in Proposition 10.3: $\Theta(\lambda_c)$ is the additive algebra derivation
determined by the same additive system $c$. -/
theorem theta_addCoalgDer (c : AdditiveSystem F X) :
    thetaDerLinearMap F X (addCoalgDer F X c) = c.toDerivation := by
  ext f a b hab
  rw [thetaDerLinearMap_apply_apply F X _ f hab, addCoalgDer_apply_interval, map_smul,
    psiAlgEquiv_apply_interval f hab, smul_eq_mul, c.toDerivation_apply f hab]

/-- **Proposition 10.3**: The spaces $\mathrm{Add}\, C$ and $\mathrm{Add}\, A$ are isomorphic via
the restriction of $\Theta$: $\mathrm{Add}\, C \simeq_F \mathrm{Add}\, A$. -/
noncomputable def addCoalgDerEquivAddAlgDer :
    addCoalgDerSubmodule F X ≃ₗ[F] addDerSubmodule F X :=
  LinearEquiv.ofBijective
    ({ toFun := fun m_der ↦
         ⟨thetaDerLinearMap F X m_der.1, by
           obtain ⟨c, hc⟩ := m_der.2
           rw [← hc, theta_addCoalgDer]
           exact c.toDerivation_mem_addDerSubmodule F X⟩
       map_add' := fun m₁ m₂ ↦ Subtype.ext (map_add (thetaDerLinearMap F X) m₁.1 m₂.1)
       map_smul' := fun r m_der ↦ Subtype.ext (map_smul (thetaDerLinearMap F X) r m_der.1) } :
      addCoalgDerSubmodule F X →ₗ[F] addDerSubmodule F X)
    ⟨fun _ _ h ↦ Subtype.ext (thetaDerLinearMap_injective F X (congrArg Subtype.val h)),
      fun ψ ↦ by
        let c := (addSystemEquivAddDerA F X).symm ψ
        refine ⟨⟨addCoalgDer F X c, LinearMap.mem_range_self (addCoalgDer F X) c⟩, ?_⟩
        apply Subtype.ext
        change thetaDerLinearMap F X (addCoalgDer F X c) = ψ.1
        rw [theta_addCoalgDer]
        exact congrArg Subtype.val ((addSystemEquivAddDerA F X).apply_symm_apply ψ)⟩

end Section10Incidence

/-! ### Section 11: Inner Derivations of `Co(X, F)` (Def 11.1, Prop 11.2, Cors 11.3–11.4) -/

section Section11General

variable (F C : Type*) [Field F] [AddCommGroup C] [Module F C] [Coalgebra F C]

/-- Inner derivation $d_u(\chi) = \chi u - u \chi$ of an arbitrary $F$-algebra $B$. -/
def algInnerDer {B : Type*} [Ring B] [Algebra F B] :
    B →ₗ[F] TauCeti.derivationLieAlgebra F B :=
  -(TauCeti.innerDerivation F).toLinearMap

@[simp]
theorem algInnerDer_apply {B : Type*} [Ring B] [Algebra F B] (u b : B) :
    (algInnerDer F u : Module.End F B) b = b * u - u * b := by
  have hneg : algInnerDer F u = -TauCeti.innerDerivation F u := rfl
  rw [hneg]
  simp [TauCeti.coe_innerDerivation, Ring.lie_def, neg_sub]

/-- **Definition 11.1**: A derivation $\nu \in \mathrm{Der}\, C$ of an arbitrary coalgebra $C$ over
$F$ is *inner* if $\nu^*$ is an inner derivation of the dual convolution algebra $C^*$. -/
def IsInnerCoalgDer (ν : coalgDerSubmodule F C) : Prop :=
  ∃ u : TauCeti.ConvolutionDual F C,
    gammaCoalgDerLinearMap F C ν = algInnerDer F u

/-- The $F$-subspace $\mathrm{In}(\mathrm{Der}\, C) \le \mathrm{Der}\, C$ of inner derivations of
an arbitrary coalgebra $C$ (`main.tex` line 655). -/
def innerCoalgDerSubmodule : Submodule F (coalgDerSubmodule F C) where
  carrier := {ν | IsInnerCoalgDer F C ν}
  zero_mem' := ⟨0, by
    apply Subtype.ext
    ext χ c
    simp⟩
  add_mem' := by
    rintro ν₁ ν₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    refine ⟨u₁ + u₂, ?_⟩
    rw [map_add, hu₁, hu₂, ← map_add]
  smul_mem' := by
    rintro r ν ⟨u, hu⟩
    refine ⟨r • u, ?_⟩
    rw [map_smul, hu, ← map_smul]

end Section11General

section Section11Incidence

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Equivalence between inner coalgebra derivations of $\mathrm{Co}(X, F)$ (Definition 11.1) and
$\Theta(\nu) \in \mathrm{In}(\mathrm{Der}\, A)$ (`main.tex` lines 657–661). -/
theorem mem_innerCoalgDerSubmodule_iff_theta
    (ν : coalgDerSubmodule F (IncidenceCoalgebra F X)) :
    ν ∈ innerCoalgDerSubmodule F (IncidenceCoalgebra F X) ↔
      thetaDerLinearMap F X ν ∈ innerDerSubmodule F X := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨phiAlgEquiv F X u, ?_⟩
    ext f a b _
    rw [innerDer_apply]
    change (f * phiAlgEquiv F X u - phiAlgEquiv F X u * f) a b =
      phiAlgEquiv F X ((gammaCoalgDerLinearMap F (IncidenceCoalgebra F X) ν :
        Module.End F _) (psiAlgEquiv F X f)) a b
    rw [hu, algInnerDer_apply, map_sub, map_mul, map_mul, (phiAlgEquiv F X).apply_symm_apply]
  · rintro ⟨g, hg⟩
    refine ⟨psiAlgEquiv F X g, ?_⟩
    apply (phiStarDerEquiv F X).injective
    rw [show phiStarDerEquiv F X (gammaCoalgDerLinearMap F (IncidenceCoalgebra F X) ν) =
        thetaDerLinearMap F X ν from rfl, ← hg]
    ext f a b _
    rw [innerDer_apply]
    change (f * g - g * f) a b =
      phiAlgEquiv F X ((algInnerDer F (psiAlgEquiv F X g) : Module.End F _)
        (psiAlgEquiv F X f)) a b
    rw [algInnerDer_apply, map_sub, map_mul, map_mul, (phiAlgEquiv F X).apply_symm_apply,
      (phiAlgEquiv F X).apply_symm_apply]

/-- Section 11, equation (1): for $g \in I(X, F)$, the $F$-linear operator
$\nu_g : \mathrm{Co}(X, F) \to \mathrm{Co}(X, F)$ defined on basis intervals by
$\nu_g([x, y]) = \sum_{x \le u \le y} g(u, y)[x, u] - \sum_{x \le v \le y} g(x, v)[v, y]$. -/
noncomputable def toInnerCoalgDerLinearMap (g : IncidenceAlgebra F X) :
    IncidenceCoalgebra F X →ₗ[F] IncidenceCoalgebra F X :=
  lift fun p ↦
    (∑ u ∈ (Icc p.fst p.snd).attach, g u.1 p.snd • interval F (mem_Icc.mp u.2).1) -
      (∑ v ∈ (Icc p.fst p.snd).attach, g p.fst v.1 • interval F (mem_Icc.mp v.2).2)

/-- Action of $\Theta$ on `toInnerCoalgDerLinearMap F X g` equals `innerDer F X g`
(`main.tex` lines 697–702). -/
theorem thetaEnd_toInnerCoalgDerLinearMap (g : IncidenceAlgebra F X) :
    (thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop =
      (innerDer F X g : Module.End F (IncidenceAlgebra F X)) := by
  ext f x y hxy
  have hrhs_der : ((innerDer F X g : Module.End F (IncidenceAlgebra F X)) f) x y =
      (f * g - g * f) x y :=
    congrArg (fun u : IncidenceAlgebra F X ↦ u x y) (innerDer_apply F X g f)
  rw [thetaEnd_apply_apply _ f hxy]
  unfold toInnerCoalgDerLinearMap
  rw [lift_apply_interval (p := ⟨x, y, hxy⟩)]
  change (psiAlgEquiv F X f).ofConv
      ((∑ u ∈ (Icc x y).attach, g u.1 y • interval F (mem_Icc.mp u.2).1) -
        (∑ v ∈ (Icc x y).attach, g x v.1 • interval F (mem_Icc.mp v.2).2)) =
    ((innerDer F X g : Module.End F (IncidenceAlgebra F X)) f) x y
  rw [hrhs_der, map_sub, map_sum, map_sum, IncidenceAlgebra.sub_apply, IncidenceAlgebra.mul_apply,
    IncidenceAlgebra.mul_apply]
  have h1 :
      (∑ u ∈ (Icc x y).attach,
        (psiAlgEquiv F X f).ofConv (g u.1 y • interval F (mem_Icc.mp u.2).1)) =
      ∑ u ∈ Icc x y, f x u * g u y := by
    rw [← Finset.sum_attach (Icc x y) fun u ↦ f x u * g u y]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, psiAlgEquiv_apply_interval f (mem_Icc.mp u.2).1, smul_eq_mul, mul_comm]
  have h2 :
      (∑ v ∈ (Icc x y).attach,
        (psiAlgEquiv F X f).ofConv (g x v.1 • interval F (mem_Icc.mp v.2).2)) =
      ∑ v ∈ Icc x y, g x v * f v y := by
    rw [← Finset.sum_attach (Icc x y) fun v ↦ g x v * f v y]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, psiAlgEquiv_apply_interval f (mem_Icc.mp v.2).2, smul_eq_mul]
  rw [h1, h2]

/-- **Proposition 11.2 (Coderivation part)**: For every $g \in I(X, F)$, the linear mapping
$\nu_g$ from Section 11 equation (1) is a derivation of the coalgebra $\mathrm{Co}(X, F)$. -/
theorem isCoalgDerivation_toInnerCoalgDerLinearMap (g : IncidenceAlgebra F X) :
    IsCoalgDerivation F (IncidenceCoalgebra F X) (toInnerCoalgDerLinearMap F X g) := by
  rw [IsCoalgDerivation, Coalgebra.isCoderivation_def, Coalgebra.isCoderivationAlong_def]
  refine lhom_ext fun p ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  apply ((basis F (X := X)).tensorProduct (basis F (X := X))).repr.injective
  ext ⟨q₁, q₂⟩
  let f₁ : IncidenceAlgebra F X := phiAlgEquiv F X (toConv (coeff q₁))
  let f₂ : IncidenceAlgebra F X := phiAlgEquiv F X (toConv (coeff q₂))
  have hpsi₁ : (psiAlgEquiv F X f₁).ofConv = coeff q₁ := by simp [f₁]
  have hpsi₂ : (psiAlgEquiv F X f₂).ofConv = coeff q₂ := by simp [f₂]
  have hleib :
      ((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop (f₁ * f₂)) p.fst p.snd =
        (((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop f₁) * f₂ +
          f₁ * ((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop f₂))
          p.fst p.snd := by
    rw [thetaEnd_toInnerCoalgDerLinearMap]
    exact congrArg (fun u : IncidenceAlgebra F X ↦ u p.fst p.snd)
      (TauCeti.derivationLieAlgebra.leibniz (innerDer F X g) f₁ f₂)
  have hlhs :
      ((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop (f₁ * f₂)) p.fst p.snd =
        ((basis F (X := X)).tensorProduct (basis F (X := X))).repr
          (CoalgebraStruct.comul (R := F)
            (toInnerCoalgDerLinearMap F X g (interval F p.le)))
          (q₁, q₂) := by
    rw [thetaEnd_apply_apply _ (f₁ * f₂) p.le, map_mul]
    change (psiAlgEquiv F X f₁ * psiAlgEquiv F X f₂).ofConv
        (toInnerCoalgDerLinearMap F X g (interval F p.le)) = _
    rw [LinearMap.convMul_apply]
    change LinearMap.mul' F F (TensorProduct.map (psiAlgEquiv F X f₁).ofConv
        (psiAlgEquiv F X f₂).ofConv
        (CoalgebraStruct.comul (R := F)
          (toInnerCoalgDerLinearMap F X g (interval F p.le)))) = _
    rw [hpsi₁, hpsi₂]
    generalize CoalgebraStruct.comul (R := F)
      (toInnerCoalgDerLinearMap F X g (interval F p.le)) = t
    refine TensorProduct.inductionOn t (fun u v ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
    · simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
        Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_apply, smul_eq_mul, mul_comm]
    · simp only [map_add, Finsupp.add_apply, ih₁, ih₂]
  have hrhs :
      (((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop f₁) * f₂ +
        f₁ * ((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop f₂)) p.fst p.snd =
        ((basis F (X := X)).tensorProduct (basis F (X := X))).repr
          ((TensorProduct.map (CoalgHom.id F (IncidenceCoalgebra F X)).toLinearMap
              (toInnerCoalgDerLinearMap F X g) +
            TensorProduct.map (toInnerCoalgDerLinearMap F X g)
              (CoalgHom.id F (IncidenceCoalgebra F X)).toLinearMap)
            (CoalgebraStruct.comul (R := F) (interval F p.le)))
          (q₁, q₂) := by
    rw [IncidenceAlgebra.add_apply, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply,
      comul_interval, map_sum, map_sum, finsupp_finset_sum_apply]
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, map_add, Finsupp.add_apply,
      Finset.sum_add_distrib]
    rw [add_comm (∑ x ∈ (Icc p.fst p.snd).attach, _)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_attach (Icc p.fst p.snd) fun z ↦
        ((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop f₁) p.fst z * f₂ z p.snd]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := mem_Icc.mp z.2
      rw [thetaEnd_apply_apply _ f₁ hz.1, ← psiAlgEquiv_apply_interval (F := F) f₂ hz.2,
        hpsi₁, hpsi₂, Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_apply,
        basis_repr_apply, smul_eq_mul, mul_comm]
      rfl
    · rw [← Finset.sum_attach (Icc p.fst p.snd) fun z ↦
        f₁ p.fst z * ((thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop f₂) z p.snd]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := mem_Icc.mp z.2
      rw [← psiAlgEquiv_apply_interval (F := F) f₁ hz.1, thetaEnd_apply_apply _ f₂ hz.2,
        hpsi₁, hpsi₂, Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_apply,
        basis_repr_apply, smul_eq_mul, mul_comm]
      rfl
  exact hlhs.symm.trans (hleib.trans hrhs)

/-- Explicit $F$-linear map $I(X, F) \to \mathrm{Der}(\mathrm{Co}(X, F))$ sending $g$ to the inner
coalgebra derivation $\nu_g$ from Section 11 equation (1). -/
noncomputable def toInnerCoalgDer :
    IncidenceAlgebra F X →ₗ[F] coalgDerSubmodule F (IncidenceCoalgebra F X) where
  toFun g :=
    ⟨toInnerCoalgDerLinearMap F X g,
      Coalgebra.mem_endCoderivationSubmodule.mpr
        (isCoalgDerivation_toInnerCoalgDerLinearMap F X g)⟩
  map_add' g₁ g₂ := by
    apply Subtype.ext
    apply thetaEndAntiHom_injective (F := F) (X := X)
    rw [Submodule.coe_add, map_add]
    apply unop_injective
    dsimp only
    rw [unop_add, thetaEnd_toInnerCoalgDerLinearMap, thetaEnd_toInnerCoalgDerLinearMap,
      thetaEnd_toInnerCoalgDerLinearMap, map_add]
    rfl
  map_smul' r g := by
    apply Subtype.ext
    apply thetaEndAntiHom_injective (F := F) (X := X)
    apply unop_injective
    rw [RingHom.id_apply, Submodule.coe_smul]
    dsimp only
    have hs : (thetaEndAntiHom F X (r • toInnerCoalgDerLinearMap F X g)).unop =
        r • (thetaEndAntiHom F X (toInnerCoalgDerLinearMap F X g)).unop := by
      ext f a b hab
      rw [thetaEnd_apply_apply _ f hab, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        IncidenceAlgebra.constSMul_apply, thetaEnd_apply_apply _ f hab]
    rw [thetaEnd_toInnerCoalgDerLinearMap, hs, thetaEnd_toInnerCoalgDerLinearMap, map_smul]
    rfl

/-- **Proposition 11.2 (Dual relation)**: For every $g \in I(X, F)$,
$\Theta(\nu_g) = \mu_g$ (`innerDer F X g`). -/
theorem theta_toInnerCoalgDer (g : IncidenceAlgebra F X) :
    thetaDerLinearMap F X (toInnerCoalgDer F X g) = innerDer F X g := by
  apply Subtype.ext
  exact thetaEnd_toInnerCoalgDerLinearMap F X g

/-- $\nu_g \in \mathrm{In}(\mathrm{Der}\, C)$ for every $g \in I(X, F)$. -/
theorem toInnerCoalgDer_mem_innerCoalgDer (g : IncidenceAlgebra F X) :
    toInnerCoalgDer F X g ∈ innerCoalgDerSubmodule F (IncidenceCoalgebra F X) := by
  rw [mem_innerCoalgDerSubmodule_iff_theta, theta_toInnerCoalgDer]
  exact ⟨g, rfl⟩

/-- **Corollary 11.3**: $\Theta$ restricts to an $F$-linear isomorphism (in particular group
isomorphism) $\mathrm{In}(\mathrm{Der}\, C) \simeq_F \mathrm{In}(\mathrm{Der}\, A)$. -/
noncomputable def innerCoalgDerEquivInnerAlgDer :
    innerCoalgDerSubmodule F (IncidenceCoalgebra F X) ≃ₗ[F] innerDerSubmodule F X :=
  LinearEquiv.ofBijective
    ({ toFun := fun ν ↦
         ⟨thetaDerLinearMap F X ν.1, (mem_innerCoalgDerSubmodule_iff_theta F X ν.1).mp ν.2⟩
       map_add' := fun ν₁ ν₂ ↦ Subtype.ext (map_add (thetaDerLinearMap F X) ν₁.1 ν₂.1)
       map_smul' := fun r ν ↦ Subtype.ext (map_smul (thetaDerLinearMap F X) r ν.1) } :
      innerCoalgDerSubmodule F (IncidenceCoalgebra F X) →ₗ[F] innerDerSubmodule F X)
    ⟨fun ν₁ ν₂ h ↦ Subtype.ext (thetaDerLinearMap_injective F X (congrArg Subtype.val h)),
      fun μ ↦ by
        obtain ⟨g, hg⟩ := μ.2
        refine ⟨⟨toInnerCoalgDer F X g, toInnerCoalgDer_mem_innerCoalgDer F X g⟩, ?_⟩
        apply Subtype.ext
        exact (theta_toInnerCoalgDer F X g).trans hg⟩

/-- Subspace $\mathrm{In}_0(\mathrm{Der}\, C) = \Theta^{-1}(\mathrm{In}_0(\mathrm{Der}\, A))$ of
diagonal inner coalgebra derivations (`main.tex` line 713). -/
noncomputable def innerZeroCoalgDerSubmodule :
    Submodule F (coalgDerSubmodule F (IncidenceCoalgebra F X)) :=
  (innerZeroDerSubmodule F X).comap (thetaDerLinearMap F X)

/-- Subspace $\mathrm{In}_1(\mathrm{Der}\, C) = \Theta^{-1}(\mathrm{In}_1(\mathrm{Der}\, A))$ of
strictly upper-triangular inner coalgebra derivations (`main.tex` line 713). -/
noncomputable def innerOneCoalgDerSubmodule :
    Submodule F (coalgDerSubmodule F (IncidenceCoalgebra F X)) :=
  (innerOneDerSubmodule F X).comap (thetaDerLinearMap F X)

theorem innerZeroCoalgDerSubmodule_le_inner :
    innerZeroCoalgDerSubmodule F X ≤ innerCoalgDerSubmodule F (IncidenceCoalgebra F X) := by
  intro ν hν
  rw [mem_innerCoalgDerSubmodule_iff_theta]
  exact innerZeroDerSubmodule_le_innerDerSubmodule F X hν

theorem innerOneCoalgDerSubmodule_le_inner :
    innerOneCoalgDerSubmodule F X ≤ innerCoalgDerSubmodule F (IncidenceCoalgebra F X) := by
  intro ν hν
  rw [mem_innerCoalgDerSubmodule_iff_theta]
  exact innerOneDerSubmodule_le_innerDerSubmodule F X hν

/-- **Corollary 11.4**: Direct-sum decomposition of $F$-spaces
$\mathrm{In}(\mathrm{Der}\, C) = \mathrm{In}_0(\mathrm{Der}\, C) \oplus
\mathrm{In}_1(\mathrm{Der}\, C)$. -/
theorem isCompl_innerZero_innerOne_coalgDer :
    IsCompl
      ((innerZeroCoalgDerSubmodule F X).comap
        (innerCoalgDerSubmodule F (IncidenceCoalgebra F X)).subtype)
      ((innerOneCoalgDerSubmodule F X).comap
        (innerCoalgDerSubmodule F (IncidenceCoalgebra F X)).subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro ⟨ν, hν⟩ h0 h1
    apply Subtype.ext
    apply thetaDerLinearMap_injective F X
    rw [Submodule.coe_zero, map_zero]
    exact Submodule.disjoint_def.mp (disjoint_innerZero_innerOne_der F X) _ h0 h1
  · rw [codisjoint_iff_le_sup]
    rintro ⟨ν, hν⟩ _
    have hmemA : thetaDerLinearMap F X ν ∈ innerDerSubmodule F X :=
      (mem_innerCoalgDerSubmodule_iff_theta F X ν).mp hν
    rw [← innerZero_sup_innerOne_eq_innerDer, Submodule.mem_sup] at hmemA
    rcases hmemA with ⟨μ₀, hμ₀, μ₁, hμ₁, hsum⟩
    let ν₀ := (innerCoalgDerEquivInnerAlgDer F X).symm
      ⟨μ₀, innerZeroDerSubmodule_le_innerDerSubmodule F X hμ₀⟩
    let ν₁ := (innerCoalgDerEquivInnerAlgDer F X).symm
      ⟨μ₁, innerOneDerSubmodule_le_innerDerSubmodule F X hμ₁⟩
    have hθ₀ : thetaDerLinearMap F X ν₀.1 = μ₀ :=
      congrArg Subtype.val
        ((innerCoalgDerEquivInnerAlgDer F X).apply_symm_apply
          ⟨μ₀, innerZeroDerSubmodule_le_innerDerSubmodule F X hμ₀⟩)
    have hθ₁ : thetaDerLinearMap F X ν₁.1 = μ₁ :=
      congrArg Subtype.val
        ((innerCoalgDerEquivInnerAlgDer F X).apply_symm_apply
          ⟨μ₁, innerOneDerSubmodule_le_innerDerSubmodule F X hμ₁⟩)
    have hν₀_mem : ν₀.1 ∈ innerZeroCoalgDerSubmodule F X := by
      change thetaDerLinearMap F X ν₀.1 ∈ innerZeroDerSubmodule F X
      rwa [hθ₀]
    have hν₁_mem : ν₁.1 ∈ innerOneCoalgDerSubmodule F X := by
      change thetaDerLinearMap F X ν₁.1 ∈ innerOneDerSubmodule F X
      rwa [hθ₁]
    have heq : ν₀ + ν₁ = ⟨ν, hν⟩ := by
      apply Subtype.ext
      apply thetaDerLinearMap_injective F X
      rw [Submodule.coe_add, map_add, hθ₀, hθ₁, hsum]
    rw [← heq]
    exact Submodule.add_mem_sup hν₀_mem hν₁_mem

end Section11Incidence

/-! ### Section 12: Description of Derivation Space `Der C` (Theorem 12.1) -/

section Section12

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Surjectivity of $\Theta : \mathrm{Der}(\mathrm{Co}(X, F)) \to \mathrm{Der}(I(X, F))$
(`main.tex` lines 735–737). -/
theorem thetaDerLinearMap_surjective :
    Function.Surjective (thetaDerLinearMap F X) := by
  intro ξ
  have htop : ξ ∈ innerOneDerSubmodule F X ⊔ addDerSubmodule F X :=
    (isCompl_innerOne_addDer F X).sup_eq_top.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at htop
  rcases htop with ⟨μ, ⟨g, _, rfl⟩, ψ, hψ, rfl⟩
  let c := (addSystemEquivAddDerA F X).symm ⟨ψ, hψ⟩
  refine ⟨toInnerCoalgDer F X g + addCoalgDer F X c, ?_⟩
  rw [map_add, theta_toInnerCoalgDer, theta_addCoalgDer]
  have hc : c.toDerivation = ψ :=
    congrArg Subtype.val ((addSystemEquivAddDerA F X).apply_symm_apply ⟨ψ, hψ⟩)
  rw [hc]

/-- **Theorem 12.1(2)**: The derivation spaces $\mathrm{Der}(\mathrm{Co}(X, F))$ and
$\mathrm{Der}(I(X, F))$ are isomorphic as $F$-vector spaces via $\Theta$:
$\mathrm{Der}(\mathrm{Co}(X, F)) \simeq_F \mathrm{Der}(I(X, F))$. -/
noncomputable def thetaDerLinearEquiv :
    coalgDerSubmodule F (IncidenceCoalgebra F X) ≃ₗ[F]
      TauCeti.derivationLieAlgebra F (IncidenceAlgebra F X) :=
  LinearEquiv.ofBijective (thetaDerLinearMap F X)
    ⟨thetaDerLinearMap_injective F X, thetaDerLinearMap_surjective F X⟩

private lemma theta_comap_addDerSubmodule :
    (addDerSubmodule F X).comap (thetaDerLinearMap F X) = addCoalgDerSubmodule F X := by
  ext d
  constructor
  · intro hd
    let c := (addSystemEquivAddDerA F X).symm ⟨thetaDerLinearMap F X d, hd⟩
    refine ⟨c, ?_⟩
    apply thetaDerLinearMap_injective F X
    rw [theta_addCoalgDer]
    exact congrArg Subtype.val
      ((addSystemEquivAddDerA F X).apply_symm_apply ⟨thetaDerLinearMap F X d, hd⟩)
  · rintro ⟨c, rfl⟩
    change thetaDerLinearMap F X (addCoalgDer F X c) ∈ addDerSubmodule F X
    rw [theta_addCoalgDer]
    exact c.toDerivation_mem_addDerSubmodule F X

/-- **Theorem 12.1(1), direct sum decomposition**:
$\mathrm{Der}(\mathrm{Co}(X, F)) = \mathrm{In}_1(\mathrm{Der}\, C) \oplus \mathrm{Add}\, C$. -/
theorem isCompl_innerOne_addCoalgDer :
    IsCompl (innerOneCoalgDerSubmodule F X) (addCoalgDerSubmodule F X) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro d h1 hadd
    rw [← theta_comap_addDerSubmodule] at hadd
    apply thetaDerLinearMap_injective F X
    rw [map_zero]
    exact Submodule.disjoint_def.mp (isCompl_innerOne_addDer F X).disjoint
      (thetaDerLinearMap F X d) h1 hadd
  · rw [codisjoint_iff_le_sup]
    intro d _
    have hmemA : thetaDerLinearMap F X d ∈ innerOneDerSubmodule F X ⊔ addDerSubmodule F X :=
      (isCompl_innerOne_addDer F X).sup_eq_top.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hmemA
    rcases hmemA with ⟨μ, hμ, ψ, hψ, hsum⟩
    let ν := (thetaDerLinearEquiv F X).symm μ
    let m_der := (thetaDerLinearEquiv F X).symm ψ
    have hν : ν ∈ innerOneCoalgDerSubmodule F X := by
      change thetaDerLinearEquiv F X ν ∈ innerOneDerSubmodule F X
      rwa [(thetaDerLinearEquiv F X).apply_symm_apply]
    have hm : m_der ∈ addCoalgDerSubmodule F X := by
      rw [← theta_comap_addDerSubmodule]
      change thetaDerLinearEquiv F X m_der ∈ addDerSubmodule F X
      rwa [(thetaDerLinearEquiv F X).apply_symm_apply]
    have heq : ν + m_der = d := by
      apply (thetaDerLinearEquiv F X).injective
      rw [map_add, (thetaDerLinearEquiv F X).apply_symm_apply,
        (thetaDerLinearEquiv F X).apply_symm_apply]
      exact hsum
    rw [← heq]
    exact Submodule.add_mem_sup hν hm

/-- **Theorem 12.1(1), first equality**:
$\mathrm{Der}(\mathrm{Co}(X, F)) = \mathrm{In}(\mathrm{Der}\, C) + \mathrm{Add}\, C$. -/
theorem innerCoalgDer_sup_addCoalgDer_eq_top :
    innerCoalgDerSubmodule F (IncidenceCoalgebra F X) ⊔ addCoalgDerSubmodule F X = ⊤ := by
  rw [eq_top_iff, ← (isCompl_innerOne_addCoalgDer F X).sup_eq_top]
  exact sup_le_sup_right (innerOneCoalgDerSubmodule_le_inner F X) _

/-- Explicit $F$-linear isomorphism $(\mathrm{In}_1(\mathrm{Der}\, C) \times \mathrm{Add}\, C)
\simeq_F \mathrm{Der}(\mathrm{Co}(X, F))$ witnessing Theorem 12.1(1). -/
noncomputable def coalgDerDirectSumEquiv :
    (innerOneCoalgDerSubmodule F X × addCoalgDerSubmodule F X) ≃ₗ[F]
      coalgDerSubmodule F (IncidenceCoalgebra F X) :=
  Submodule.prodEquivOfIsCompl (innerOneCoalgDerSubmodule F X) (addCoalgDerSubmodule F X)
    (isCompl_innerOne_addCoalgDer F X)

end Section12

/-! ### Joint Intended-Domain Non-Vacuity Witness for Chapter III (`Finset (Fin 2)` over `ℚ`) -/

section ChapterIIIWitness

/-- Concrete non-vacuity witness on the 4-element Boolean diamond poset `Finset (Fin 2)` over `ℚ`:
both direct summands `innerOneCoalgDerSubmodule` and `addCoalgDerSubmodule` of
`Der(Co(Finset (Fin 2), ℚ))` in Theorem 12.1(1) are simultaneously nontrivial. -/
theorem chapterIII_nonvacuity_witness :
    Nontrivial (innerOneCoalgDerSubmodule ℚ (Finset (Fin 2))) ∧
    Nontrivial (addCoalgDerSubmodule ℚ (Finset (Fin 2))) := by
  obtain ⟨hIn1, hAdd⟩ := fin2_derivation_witness
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩, hne⟩ := hIn1
    let ν₁ := (thetaDerLinearEquiv ℚ (Finset (Fin 2))).symm μ₁
    let ν₂ := (thetaDerLinearEquiv ℚ (Finset (Fin 2))).symm μ₂
    have hν₁ : ν₁ ∈ innerOneCoalgDerSubmodule ℚ (Finset (Fin 2)) := by
      change thetaDerLinearEquiv ℚ (Finset (Fin 2)) ν₁ ∈
        innerOneDerSubmodule ℚ (Finset (Fin 2))
      rwa [(thetaDerLinearEquiv ℚ (Finset (Fin 2))).apply_symm_apply]
    have hν₂ : ν₂ ∈ innerOneCoalgDerSubmodule ℚ (Finset (Fin 2)) := by
      change thetaDerLinearEquiv ℚ (Finset (Fin 2)) ν₂ ∈
        innerOneDerSubmodule ℚ (Finset (Fin 2))
      rwa [(thetaDerLinearEquiv ℚ (Finset (Fin 2))).apply_symm_apply]
    refine ⟨⟨ν₁, hν₁⟩, ⟨ν₂, hν₂⟩, ?_⟩
    intro heq
    apply hne
    apply Subtype.ext
    have h1 := congrArg (fun x ↦ thetaDerLinearEquiv ℚ (Finset (Fin 2)) x.1) heq
    simpa [ν₁, ν₂] using h1
  · exact (addCoalgDerEquivAddAlgDer ℚ (Finset (Fin 2))).toEquiv.nontrivial

end ChapterIIIWitness

end Papers.arxiv_2312_05504

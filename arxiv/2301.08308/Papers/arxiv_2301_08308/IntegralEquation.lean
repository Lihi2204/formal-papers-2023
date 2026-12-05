module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Papers.arxiv_2301_08308.DecoratedTree
public import Papers.arxiv_2301_08308.VolterraOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volterra Integral Equations, Forest Equivalence, and Tree-Level Rota–Baxter Rewrites

Connects the analytic Volterra integral operators of `VolterraOperator.lean` with the
algebraic syntax of integral polynomials and vertex-edge decorated rooted trees and forests of
`DecoratedTree.lean` (`arXiv:2301.08308v1`, Sections 2–4):

1. **Volterra integral equations and solution-set equivalence**: `VolterraEquation.eval`,
   `VolterraEquation.solutionSet`, `VolterraEquation.IsOperatorLinear`,
   `VolterraEquation.IsSeparable`, `VolterraEquation.isSeparable_iff_exists_fun`, and
   `VolterraEquation.Equivalent`.
2. **Concrete Section 2 Volterra equation examples**: `nolExampleEquation`, `olExampleEquation`,
   `productExampleEquation`, `ibpExampleEquation`, and
   `equivalent_productExampleEquation_ibpExampleEquation`.
3. **Forest equivalence in $\mathfrak{E}(\Omega)$**: `DecoratedForest.toVolterraEquation` and
   `DecoratedForest.ForestEquivalent`.
4. **Tree-level matching twisted Rota–Baxter rewrites (Theorem 3, `theorem:RBtrees`)**: `wyeTree`,
   `wyeForestRHS`, `evalWith_wyeTree_eq`, `eval_wyeTree_eq`, `volterra_wyeTree_eval_eq`,
   `forestEquivalent_wyeTree`, `forestEquivalent_wyeTree_const`, `theorem3_wyeTree_witness`,
   `rewriteBranchPairLeft`, `rewriteBranchPairRight`, contextual replacement, and the interior
   six-edge three-branch rewrite (`interior_threeBranch_eval_eq`,
   `interior_threeBranch_forestEquivalent`).
-/

public section

namespace Papers.arxiv_2301_08308

open ContinuousMap

/-! ### 1. Volterra integral equations and solution-set equivalence -/

namespace VolterraEquation

section Basic
variable {Υ Ω : Type*} (E : VolterraEquation Υ Ω)

/-- Evaluate `E : VolterraEquation Υ Ω` at unknown continuous functions
$u : \Upsilon \to C(\mathbb{R}, \mathbb{R})$ via `volterraOp (E.kernel ω)`. -/
@[expose] noncomputable def eval (u : Υ → C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  E.poly.evalWith (MvPolynomial.aeval u).toRingHom fun ω ↦ volterraOp (E.kernel ω)

/-- Definitional equation for `VolterraEquation.eval`. -/
@[grind =] theorem eval_def (u : Υ → C(ℝ, ℝ)) :
    E.eval u =
      E.poly.evalWith (MvPolynomial.aeval u).toRingHom fun ω ↦ volterraOp (E.kernel ω) := rfl

@[simp, grind =] theorem mk_eval (K : Ω → C(ℝ × ℝ, ℝ))
    (e : IntegralExpr (MvPolynomial Υ C(ℝ, ℝ)) Ω) (u : Υ → C(ℝ, ℝ)) :
    (VolterraEquation.mk K e).eval u =
      e.evalWith (MvPolynomial.aeval u).toRingHom fun ω ↦ volterraOp (K ω) := rfl

/-- The solution set $\{u : \Upsilon \to C(\mathbb{R}, \mathbb{R}) \mid E.\mathrm{eval}(u) = 0\}$
of a Volterra integral equation `E`. -/
@[expose] def solutionSet : Set (Υ → C(ℝ, ℝ)) := {u | E.eval u = 0}

/-- Definitional equation for `VolterraEquation.solutionSet`. -/
theorem solutionSet_def : E.solutionSet = {u | E.eval u = 0} := rfl

@[simp, grind =] theorem mem_solutionSet_iff (u : Υ → C(ℝ, ℝ)) :
    u ∈ E.solutionSet ↔ E.eval u = 0 := Iff.rfl

/-- `E` is operator linear if its underlying integral polynomial contains no products of
integrals (`IntegralExpr.IsOperatorLinear`). -/
@[expose] def IsOperatorLinear : Prop := E.poly.IsOperatorLinear

/-- Definitional equation for `VolterraEquation.IsOperatorLinear`. -/
theorem isOperatorLinear_def : E.IsOperatorLinear = E.poly.IsOperatorLinear := rfl

@[simp, grind =] theorem isOperatorLinear_iff :
    E.IsOperatorLinear ↔ E.poly.IsOperatorLinear := Iff.rfl

/-- `E` is separable if every kernel $K_\omega$ in its kernel family is separable. -/
@[expose] def IsSeparable : Prop := ∀ ω : Ω, IsSeparableKernel (E.kernel ω)

/-- Definitional equation for `VolterraEquation.IsSeparable`. -/
theorem isSeparable_def : E.IsSeparable = ∀ ω : Ω, IsSeparableKernel (E.kernel ω) := rfl

@[simp, grind =] theorem isSeparable_iff :
    E.IsSeparable ↔ ∀ ω : Ω, IsSeparableKernel (E.kernel ω) := Iff.rfl

/-- A Volterra integral equation is separable iff each kernel $K_\omega(x, t)$ factors
pointwise as $k_\omega(x) h_\omega(t)$ for functions $k_\omega, h_\omega : \mathbb{R} \to
\mathbb{R}$. -/
theorem isSeparable_iff_exists_fun :
    E.IsSeparable ↔ ∀ ω : Ω, ∃ k h : ℝ → ℝ, ∀ x t : ℝ, E.kernel ω (x, t) = k x * h t := by
  simp only [isSeparable_iff, isSeparableKernel_iff_exists_fun]

end Basic

section Equivalence
variable {Υ Ω Ω₁ Ω₂ Ω₃ : Type*}

/-- Two Volterra integral equations over the same unknown index type $\Upsilon$ are equivalent
when they have the same solution set in $\Upsilon \to C(\mathbb{R}, \mathbb{R})$. -/
@[expose] def Equivalent (E₁ : VolterraEquation Υ Ω₁) (E₂ : VolterraEquation Υ Ω₂) : Prop :=
  E₁.solutionSet = E₂.solutionSet

/-- Definitional equation for `VolterraEquation.Equivalent`. -/
theorem equivalent_def (E₁ : VolterraEquation Υ Ω₁) (E₂ : VolterraEquation Υ Ω₂) :
    E₁.Equivalent E₂ = (E₁.solutionSet = E₂.solutionSet) := rfl

@[simp, grind =] theorem equivalent_iff (E₁ : VolterraEquation Υ Ω₁)
    (E₂ : VolterraEquation Υ Ω₂) : E₁.Equivalent E₂ ↔ E₁.solutionSet = E₂.solutionSet := Iff.rfl

/-- Solution-set equivalence of Volterra integral equations is reflexive. -/
@[refl] theorem Equivalent.refl (E : VolterraEquation Υ Ω) : E.Equivalent E := rfl

/-- Solution-set equivalence of Volterra integral equations is symmetric. -/
@[symm] theorem Equivalent.symm {E₁ : VolterraEquation Υ Ω₁} {E₂ : VolterraEquation Υ Ω₂}
    (h : E₁.Equivalent E₂) : E₂.Equivalent E₁ := Eq.symm h

/-- Solution-set equivalence of Volterra integral equations is transitive. -/
theorem Equivalent.trans {E₁ : VolterraEquation Υ Ω₁} {E₂ : VolterraEquation Υ Ω₂}
    {E₃ : VolterraEquation Υ Ω₃} (h₁₂ : E₁.Equivalent E₂) (h₂₃ : E₂.Equivalent E₃) :
    E₁.Equivalent E₃ := Eq.trans h₁₂ h₂₃

/-- Two Volterra integral equations whose integral polynomials evaluate identically on every
unknown assignment $u : \Upsilon \to C(\mathbb{R}, \mathbb{R})$ are equivalent. -/
theorem equivalent_of_eval_eq {E₁ : VolterraEquation Υ Ω₁} {E₂ : VolterraEquation Υ Ω₂}
    (h : ∀ u : Υ → C(ℝ, ℝ), E₁.eval u = E₂.eval u) : E₁.Equivalent E₂ := by
  rw [equivalent_iff]; ext u; simp only [mem_solutionSet_iff, h u]

end Equivalence
end VolterraEquation

/-! ### 2. Concrete Section 2 Volterra integral equation examples -/

section ConcreteExamples

/-- The separable, non-operator-linear Volterra integral equation
$P_{K_1}(f) P_{K_2}(g) - f = 0$ with $K_1(x, t) = e^{-x + t}$ and $K_2(x, t) = \cos t$. -/
@[expose] noncomputable def nolExampleEquation (g : C(ℝ, ℝ)) : VolterraEquation Unit Bool where
  kernel b := if b then cosSndKernel else expSubAddKernel
  poly :=
    .add (.mul (.intOp false (.coeff (MvPolynomial.X ())))
      (.intOp true (.coeff (MvPolynomial.C g)))) (.neg (.coeff (MvPolynomial.X ())))

/-- Definitional equation for `nolExampleEquation`. -/
theorem nolExampleEquation_def (g : C(ℝ, ℝ)) :
    nolExampleEquation g =
      ⟨fun b ↦ if b then cosSndKernel else expSubAddKernel,
        .add (.mul (.intOp false (.coeff (MvPolynomial.X ())))
          (.intOp true (.coeff (MvPolynomial.C g)))) (.neg (.coeff (MvPolynomial.X ())))⟩ := rfl

/-- `nolExampleEquation g` is separable since both $K_1$ and $K_2$ are separable kernels. -/
theorem isSeparable_nolExampleEquation (g : C(ℝ, ℝ)) : (nolExampleEquation g).IsSeparable := by
  rw [VolterraEquation.isSeparable_iff]
  rintro (_ | _)
  · exact isSeparableKernel_expSubAddKernel
  · exact isSeparableKernel_cosSndKernel

/-- `nolExampleEquation g` is not operator linear since it multiplies $P_{K_1}(f)$ and
$P_{K_2}(g)$. -/
theorem not_isOperatorLinear_nolExampleEquation (g : C(ℝ, ℝ)) :
    ¬ (nolExampleEquation g).IsOperatorLinear := by
  rw [nolExampleEquation_def, VolterraEquation.isOperatorLinear_iff]; intro h
  cases h with
  | of_chain hc => nomatch hc
  | add hprod _ => cases hprod with | of_chain hm => nomatch hm

@[simp, grind =] theorem nolExampleEquation_eval (g : C(ℝ, ℝ)) (u : Unit → C(ℝ, ℝ)) :
    (nolExampleEquation g).eval u =
      volterraOp expSubAddKernel (u ()) * volterraOp cosSndKernel g - u () := by
  simp only [nolExampleEquation_def, VolterraEquation.mk_eval, IntegralExpr.evalWith_add,
    IntegralExpr.evalWith_mul, IntegralExpr.evalWith_intOp, IntegralExpr.evalWith_coeff,
    IntegralExpr.evalWith_neg, Bool.false_eq_true, ↓reduceIte, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, sub_eq_add_neg]

/-- An unknown $u : \mathrm{Unit} \to C(\mathbb{R}, \mathbb{R})$ solves `nolExampleEquation g`
iff $u(()) = P_{K_1}(u(())) \cdot P_{K_2}(g)$. -/
theorem nolExampleEquation_eval_eq_zero_iff (g : C(ℝ, ℝ)) (u : Unit → C(ℝ, ℝ)) :
    (nolExampleEquation g).eval u = 0 ↔
      u () = volterraOp expSubAddKernel (u ()) * volterraOp cosSndKernel g := by
  rw [nolExampleEquation_eval, sub_eq_zero, eq_comm]

/-- The operator-linear, non-separable Volterra integral equation
$P_{K_3}(f^2 P_{K_4}(g)) - f = 0$ with $K_3(x, t) = \sin(x - t)$ and $K_4(x, t) = e^{x t}$. -/
@[expose] noncomputable def olExampleEquation (g : C(ℝ, ℝ)) : VolterraEquation Unit Bool where
  kernel b := if b then expMulKernel else sinSubKernel
  poly :=
    .add (.intOp false (.mul (.coeff (MvPolynomial.X () ^ 2))
      (.intOp true (.coeff (MvPolynomial.C g))))) (.neg (.coeff (MvPolynomial.X ())))

/-- Definitional equation for `olExampleEquation`. -/
theorem olExampleEquation_def (g : C(ℝ, ℝ)) :
    olExampleEquation g =
      ⟨fun b ↦ if b then expMulKernel else sinSubKernel,
        .add (.intOp false (.mul (.coeff (MvPolynomial.X () ^ 2))
          (.intOp true (.coeff (MvPolynomial.C g))))) (.neg (.coeff (MvPolynomial.X ())))⟩ := rfl

/-- `olExampleEquation g` is operator linear since its integrals are strictly iterated. -/
theorem isOperatorLinear_olExampleEquation (g : C(ℝ, ℝ)) :
    (olExampleEquation g).IsOperatorLinear := by
  rw [olExampleEquation_def, VolterraEquation.isOperatorLinear_iff]
  exact .add (.of_chain (.intOp false (.mul_coeff_intOp _ true (.coeff _))))
    (.neg (.of_chain (.coeff _)))

/-- `olExampleEquation g` is not separable because $K_4(x, t) = e^{x t}$ is not separable. -/
theorem not_isSeparable_olExampleEquation (g : C(ℝ, ℝ)) :
    ¬ (olExampleEquation g).IsSeparable := by
  rw [olExampleEquation_def, VolterraEquation.isSeparable_iff]; intro hsep
  exact not_isSeparableKernel_expMulKernel (hsep true)

@[simp, grind =] theorem olExampleEquation_eval (g : C(ℝ, ℝ)) (u : Unit → C(ℝ, ℝ)) :
    (olExampleEquation g).eval u =
      volterraOp sinSubKernel (u () ^ 2 * volterraOp expMulKernel g) - u () := by
  simp only [olExampleEquation_def, VolterraEquation.mk_eval, IntegralExpr.evalWith_add,
    IntegralExpr.evalWith_intOp, IntegralExpr.evalWith_mul, IntegralExpr.evalWith_coeff,
    IntegralExpr.evalWith_neg, Bool.false_eq_true, ↓reduceIte, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, sub_eq_add_neg]

/-- An unknown $u : \mathrm{Unit} \to C(\mathbb{R}, \mathbb{R})$ solves `olExampleEquation g`
iff $u(()) = P_{K_3}(u(())^2 P_{K_4}(g))$. -/
theorem olExampleEquation_eval_eq_zero_iff (g : C(ℝ, ℝ)) (u : Unit → C(ℝ, ℝ)) :
    (olExampleEquation g).eval u = 0 ↔
      u () = volterraOp sinSubKernel (u () ^ 2 * volterraOp expMulKernel g) := by
  rw [olExampleEquation_eval, sub_eq_zero, eq_comm]

/-- Non-operator-linear Volterra equation $P_1(f) P_1(g) - f = 0$ with constant kernel $1$. -/
@[expose] noncomputable def productExampleEquation (g : C(ℝ, ℝ)) : VolterraEquation Unit Unit where
  kernel _ := 1
  poly :=
    .add (.mul (.intOp () (.coeff (MvPolynomial.X ()))) (.intOp () (.coeff (MvPolynomial.C g))))
      (.neg (.coeff (MvPolynomial.X ())))

/-- Definitional equation for `productExampleEquation`. -/
theorem productExampleEquation_def (g : C(ℝ, ℝ)) :
    productExampleEquation g =
      ⟨fun _ ↦ 1, .add (.mul (.intOp () (.coeff (MvPolynomial.X ())))
        (.intOp () (.coeff (MvPolynomial.C g)))) (.neg (.coeff (MvPolynomial.X ())))⟩ := rfl

@[simp, grind =] theorem productExampleEquation_eval (g : C(ℝ, ℝ)) (u : Unit → C(ℝ, ℝ)) :
    (productExampleEquation g).eval u =
      standardVolterraOp (u ()) * standardVolterraOp g - u () := by
  simp only [productExampleEquation_def, VolterraEquation.mk_eval, IntegralExpr.evalWith_add,
    IntegralExpr.evalWith_mul, IntegralExpr.evalWith_intOp, IntegralExpr.evalWith_coeff,
    IntegralExpr.evalWith_neg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_add_neg,
    ← standardVolterraOp_def]

/-- `productExampleEquation g` is not operator linear since it multiplies two standard integrals. -/
theorem not_isOperatorLinear_productExampleEquation (g : C(ℝ, ℝ)) :
    ¬ (productExampleEquation g).IsOperatorLinear := by
  rw [productExampleEquation_def, VolterraEquation.isOperatorLinear_iff]; intro h
  cases h with
  | of_chain hc => nomatch hc
  | add hprod _ => cases hprod with | of_chain hm => nomatch hm

/-- `productExampleEquation g` is separable since its constant kernel $1$ is separable. -/
theorem isSeparable_productExampleEquation (g : C(ℝ, ℝ)) :
    (productExampleEquation g).IsSeparable := by
  rw [productExampleEquation_def, VolterraEquation.isSeparable_iff]; intro _
  rw [isSeparableKernel_iff]; exact ⟨1, 1, by ext p; simp⟩

/-- Operator-linear Volterra equation $(P_1(f P_1(g)) + P_1(g P_1(f))) - f = 0$ obtained by
integration by parts. -/
@[expose] noncomputable def ibpExampleEquation (g : C(ℝ, ℝ)) : VolterraEquation Unit Unit where
  kernel _ := 1
  poly :=
    .add
      (.add (.intOp () (.mul (.coeff (MvPolynomial.X ())) (.intOp () (.coeff (MvPolynomial.C g)))))
        (.intOp () (.mul (.coeff (MvPolynomial.C g)) (.intOp () (.coeff (MvPolynomial.X ()))))))
      (.neg (.coeff (MvPolynomial.X ())))

/-- Definitional equation for `ibpExampleEquation`. -/
theorem ibpExampleEquation_def (g : C(ℝ, ℝ)) :
    ibpExampleEquation g =
      ⟨fun _ ↦ 1, .add (.add (.intOp () (.mul (.coeff (MvPolynomial.X ()))
          (.intOp () (.coeff (MvPolynomial.C g)))))
        (.intOp () (.mul (.coeff (MvPolynomial.C g)) (.intOp () (.coeff (MvPolynomial.X ()))))))
        (.neg (.coeff (MvPolynomial.X ())))⟩ := rfl

@[simp, grind =] theorem ibpExampleEquation_eval (g : C(ℝ, ℝ)) (u : Unit → C(ℝ, ℝ)) :
    (ibpExampleEquation g).eval u =
      (standardVolterraOp (u () * standardVolterraOp g) +
        standardVolterraOp (g * standardVolterraOp (u ()))) - u () := by
  simp only [ibpExampleEquation_def, VolterraEquation.mk_eval, IntegralExpr.evalWith_add,
    IntegralExpr.evalWith_intOp, IntegralExpr.evalWith_mul, IntegralExpr.evalWith_coeff,
    IntegralExpr.evalWith_neg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_add_neg,
    ← standardVolterraOp_def]

/-- `ibpExampleEquation g` is operator linear since its integrals are iterated. -/
theorem isOperatorLinear_ibpExampleEquation (g : C(ℝ, ℝ)) :
    (ibpExampleEquation g).IsOperatorLinear := by
  rw [ibpExampleEquation_def, VolterraEquation.isOperatorLinear_iff]
  exact .add (.add (.of_chain (.intOp () (.mul_coeff_intOp _ () (.coeff _))))
    (.of_chain (.intOp () (.mul_coeff_intOp _ () (.coeff _))))) (.neg (.of_chain (.coeff _)))

/-- `ibpExampleEquation g` is separable since its constant kernel $1$ is separable. -/
theorem isSeparable_ibpExampleEquation (g : C(ℝ, ℝ)) :
    (ibpExampleEquation g).IsSeparable := by
  rw [ibpExampleEquation_def, VolterraEquation.isSeparable_iff]; intro _
  rw [isSeparableKernel_iff]; exact ⟨1, 1, by ext p; simp⟩

/-- `productExampleEquation g` and `ibpExampleEquation g` have the same solution set in
$C(\mathbb{R}, \mathbb{R})$ by integration by parts (`standardVolterraOp_mul_eq`). -/
theorem equivalent_productExampleEquation_ibpExampleEquation (g : C(ℝ, ℝ)) :
    (productExampleEquation g).Equivalent (ibpExampleEquation g) := by
  refine VolterraEquation.equivalent_of_eval_eq fun u ↦ ?_
  rw [productExampleEquation_eval, ibpExampleEquation_eval, standardVolterraOp_mul_eq]

end ConcreteExamples

/-! ### 3. Forest equivalence in $\mathfrak{E}(\Omega)$ -/

namespace DecoratedForest

section ForestEquivalence
variable {Υ Ω : Type*} (K : Ω → C(ℝ × ℝ, ℝ))

/-- Associate a `VolterraEquation` to a decorated forest $F \in \mathfrak{E}(\Omega)$ and
continuous kernel family $K : \Omega \to C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
@[expose] noncomputable def toVolterraEquation
    (F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) : VolterraEquation Υ Ω where
  kernel := K
  poly := DecoratedForest.toIntegralExpr F

/-- Definitional equation for `DecoratedForest.toVolterraEquation`. -/
theorem toVolterraEquation_def (F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    DecoratedForest.toVolterraEquation K F = ⟨K, DecoratedForest.toIntegralExpr F⟩ := rfl

@[simp, grind =] theorem toVolterraEquation_kernel
    (F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    (DecoratedForest.toVolterraEquation K F).kernel = K := rfl

@[simp, grind =] theorem toVolterraEquation_poly
    (F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    (DecoratedForest.toVolterraEquation K F).poly = DecoratedForest.toIntegralExpr F := rfl

/-- Evaluating `DecoratedForest.toVolterraEquation K F` agrees with `DecoratedForest.evalWith`. -/
@[simp, grind =] theorem toVolterraEquation_eval
    (F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) (u : Υ → C(ℝ, ℝ)) :
    (DecoratedForest.toVolterraEquation K F).eval u =
      DecoratedForest.evalWith (MvPolynomial.aeval u).toRingHom
        (fun ω ↦ volterraOp (K ω)) F := by
  rw [toVolterraEquation_def, VolterraEquation.mk_eval, DecoratedForest.evalWith_toIntegralExpr]

/-- If every tree in `F` is branchless, then `toVolterraEquation K F` is operator linear. -/
theorem isOperatorLinear_toVolterraEquation_of_isBranchless
    {F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω} (hF : ∀ T ∈ F, T.IsBranchless) :
    (DecoratedForest.toVolterraEquation K F).IsOperatorLinear := by
  rw [toVolterraEquation_def, VolterraEquation.isOperatorLinear_iff]
  exact DecoratedForest.isOperatorLinear_toIntegralExpr_of_isBranchless hF

/-- Two decorated forests $F_1, F_2 \in \mathfrak{E}(\Omega)$ are equivalent with respect to
kernels $K$ if their associated Volterra integral equations have the same solution set. -/
@[expose] def ForestEquivalent (F₁ F₂ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) : Prop :=
  (DecoratedForest.toVolterraEquation K F₁).Equivalent (DecoratedForest.toVolterraEquation K F₂)

/-- Definitional equation for `DecoratedForest.ForestEquivalent`. -/
theorem forestEquivalent_def (F₁ F₂ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    DecoratedForest.ForestEquivalent K F₁ F₂ =
      (DecoratedForest.toVolterraEquation K F₁).Equivalent
        (DecoratedForest.toVolterraEquation K F₂) := rfl

@[simp, grind =] theorem forestEquivalent_iff
    (F₁ F₂ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    DecoratedForest.ForestEquivalent K F₁ F₂ ↔
      (DecoratedForest.toVolterraEquation K F₁).Equivalent
        (DecoratedForest.toVolterraEquation K F₂) := Iff.rfl

/-- Forest equivalence in $\mathfrak{E}(\Omega)$ is reflexive. -/
@[refl] theorem ForestEquivalent.refl (F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    DecoratedForest.ForestEquivalent K F F := VolterraEquation.Equivalent.refl _

/-- Forest equivalence in $\mathfrak{E}(\Omega)$ is symmetric. -/
@[symm] theorem ForestEquivalent.symm {K : Ω → C(ℝ × ℝ, ℝ)}
    {F₁ F₂ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    (h : DecoratedForest.ForestEquivalent K F₁ F₂) : DecoratedForest.ForestEquivalent K F₂ F₁ :=
  VolterraEquation.Equivalent.symm h

/-- Forest equivalence in $\mathfrak{E}(\Omega)$ is transitive. -/
theorem ForestEquivalent.trans {K : Ω → C(ℝ × ℝ, ℝ)}
    {F₁ F₂ F₃ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    (h₁₂ : DecoratedForest.ForestEquivalent K F₁ F₂)
    (h₂₃ : DecoratedForest.ForestEquivalent K F₂ F₃) : DecoratedForest.ForestEquivalent K F₁ F₃ :=
  VolterraEquation.Equivalent.trans h₁₂ h₂₃

/-- Two decorated forests whose algebraic evaluations agree under every unknown assignment
$u : \Upsilon \to C(\mathbb{R}, \mathbb{R})$ are equivalent in $\mathfrak{E}(\Omega)$. -/
theorem forestEquivalent_of_evalWith_eq {K : Ω → C(ℝ × ℝ, ℝ)}
    {F₁ F₂ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    (h : ∀ u : Υ → C(ℝ, ℝ),
      DecoratedForest.evalWith (MvPolynomial.aeval u).toRingHom
        (fun ω ↦ volterraOp (K ω)) F₁ =
      DecoratedForest.evalWith (MvPolynomial.aeval u).toRingHom
        (fun ω ↦ volterraOp (K ω)) F₂) :
    DecoratedForest.ForestEquivalent K F₁ F₂ := by
  rw [forestEquivalent_iff]
  exact VolterraEquation.equivalent_of_eval_eq fun u ↦ by simp only [toVolterraEquation_eval, h u]

end ForestEquivalence
end DecoratedForest

/-! ### 4. Local branch-pair rewrites and tree-level Rota–Baxter identities -/

section ChainHelpers
variable {B Ω : Type*}

/-- Every chain tree constructed by `DecoratedTree.chainOfList` is branchless. -/
@[simp] theorem DecoratedTree.isBranchless_chainOfList (b : B) (steps : List (Ω × B)) :
    (DecoratedTree.chainOfList b steps).IsBranchless := by
  induction steps generalizing b with
  | nil => simp
  | cons step rest ih => rcases step with ⟨ω, c⟩; simp [ih c]

/-- The edge count of `DecoratedTree.chainOfList b steps` equals `steps.length`. -/
@[simp, grind =] theorem DecoratedTree.edgeCount_chainOfList (b : B) (steps : List (Ω × B)) :
    (DecoratedTree.chainOfList b steps).edgeCount = steps.length := by
  induction steps generalizing b with
  | nil => simp
  | cons step rest ih => rcases step with ⟨ω, c⟩; simp [ih c, Nat.add_comm]

end ChainHelpers

section WyeAndBranchPairDefs

/-- The two-branch wye decorated tree representing $a \, P_\alpha(f) P_\beta(g)$. -/
@[expose] def wyeTree {B Ω : Type*} (a f g : B) (α β : Ω) : DecoratedTree B Ω :=
  .node a [(α, .single f), (β, .single g)]

/-- Definitional equation for `wyeTree`. -/
theorem wyeTree_def {B Ω : Type*} (a f g : B) (α β : Ω) :
    wyeTree a f g α β = .node a [(α, .single f), (β, .single g)] := rfl

@[simp, grind =] theorem edgeCount_wyeTree {B Ω : Type*} (a f g : B) (α β : Ω) :
    (wyeTree a f g α β).edgeCount = 2 := by simp [wyeTree_def]

/-- Evaluating `wyeTree a f g α β` yields
$\varphi(a) (P_\alpha(\varphi(f)) P_\beta(\varphi(g)))$. -/
@[simp, grind =] theorem evalWith_wyeTree {R A B Ω : Type*} [CommSemiring R] [CommRing A]
    [Module R A] [CommRing B] (φ : B →+* A) (P : Ω → A →ₗ[R] A) (a f g : B) (α β : Ω) :
    (wyeTree a f g α β).evalWith φ P = φ a * (P α (φ f) * P β (φ g)) := by
  simp [wyeTree_def, DecoratedTree.single_def]

section BranchPairOps
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- The two-chain forest on the right-hand side of Theorem 3 (`eq:RBtrees`). -/
@[expose] def wyeForestRHS (τ : Ω → Aˣ) (a f g : B) (α β : Ω) : DecoratedForest B Ω :=
  {DecoratedTree.chainOfList ((↑(τ β) : A) • a) [(α, (↑(τ β)⁻¹ : A) • f), (β, g)],
   DecoratedTree.chainOfList ((↑(τ α) : A) • a) [(β, (↑(τ α)⁻¹ : A) • g), (α, f)]}

/-- Definitional equation for `wyeForestRHS`. -/
theorem wyeForestRHS_def (τ : Ω → Aˣ) (a f g : B) (α β : Ω) :
    wyeForestRHS τ a f g α β =
      {DecoratedTree.chainOfList ((↑(τ β) : A) • a) [(α, (↑(τ β)⁻¹ : A) • f), (β, g)],
       DecoratedTree.chainOfList ((↑(τ α) : A) • a) [(β, (↑(τ α)⁻¹ : A) • g), (α, f)]} := rfl

/-- Every decorated tree in `wyeForestRHS τ a f g α β` is branchless. -/
theorem isBranchless_of_mem_wyeForestRHS (τ : Ω → Aˣ) (a f g : B) (α β : Ω)
    {T : DecoratedTree B Ω} (hT : T ∈ wyeForestRHS τ a f g α β) : T.IsBranchless := by
  rw [wyeForestRHS_def] at hT
  rcases Multiset.mem_cons.mp hT with rfl | hT'
  · exact DecoratedTree.isBranchless_chainOfList _ _
  · rw [Multiset.mem_singleton.mp hT']; exact DecoratedTree.isBranchless_chainOfList _ _

/-- Every decorated tree in `wyeForestRHS τ a f g α β` has $2$ edges. -/
theorem edgeCount_of_mem_wyeForestRHS (τ : Ω → Aˣ) (a f g : B) (α β : Ω)
    {T : DecoratedTree B Ω} (hT : T ∈ wyeForestRHS τ a f g α β) : T.edgeCount = 2 := by
  rw [wyeForestRHS_def] at hT
  rcases Multiset.mem_cons.mp hT with rfl | hT'
  · simp
  · rw [Multiset.mem_singleton.mp hT']; simp

/-- First output tree $T_1'$ of the local matching twisted Rota–Baxter rewrite at a branching node
`.node x ((α₁, c₁) :: (α₂, c₂) :: rest)`. -/
@[expose] def rewriteBranchPairLeft (τ : Ω → Aˣ) (x : B) (α₁ : Ω) (c₁ : DecoratedTree B Ω)
    (α₂ : Ω) (c₂ : DecoratedTree B Ω) (rest : List (Ω × DecoratedTree B Ω)) :
    DecoratedTree B Ω :=
  .node ((↑(τ α₂) : A) • x)
    ((α₁, .node ((↑(τ α₂)⁻¹ : A) • c₁.label) (c₁.branches ++ [(α₂, c₂)])) :: rest)

/-- Definitional equation for `rewriteBranchPairLeft`. -/
theorem rewriteBranchPairLeft_def (τ : Ω → Aˣ) (x : B) (α₁ : Ω) (c₁ : DecoratedTree B Ω)
    (α₂ : Ω) (c₂ : DecoratedTree B Ω) (rest : List (Ω × DecoratedTree B Ω)) :
    rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest =
      .node ((↑(τ α₂) : A) • x)
        ((α₁, .node ((↑(τ α₂)⁻¹ : A) • c₁.label) (c₁.branches ++ [(α₂, c₂)])) :: rest) := rfl

/-- Second output tree $T_2'$ of the local matching twisted Rota–Baxter rewrite at a branching node
`.node x ((α₁, c₁) :: (α₂, c₂) :: rest)`. -/
@[expose] def rewriteBranchPairRight (τ : Ω → Aˣ) (x : B) (α₁ : Ω) (c₁ : DecoratedTree B Ω)
    (α₂ : Ω) (c₂ : DecoratedTree B Ω) (rest : List (Ω × DecoratedTree B Ω)) :
    DecoratedTree B Ω :=
  .node ((↑(τ α₁) : A) • x)
    ((α₂, .node ((↑(τ α₁)⁻¹ : A) • c₂.label) ([(α₁, c₁)] ++ c₂.branches)) :: rest)

/-- Definitional equation for `rewriteBranchPairRight`. -/
theorem rewriteBranchPairRight_def (τ : Ω → Aˣ) (x : B) (α₁ : Ω) (c₁ : DecoratedTree B Ω)
    (α₂ : Ω) (c₂ : DecoratedTree B Ω) (rest : List (Ω × DecoratedTree B Ω)) :
    rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest =
      .node ((↑(τ α₁) : A) • x)
        ((α₂, .node ((↑(τ α₁)⁻¹ : A) • c₂.label) ([(α₁, c₁)] ++ c₂.branches)) :: rest) := rfl

/-- `rewriteBranchPairLeft` preserves the total edge count $E(T)$. -/
@[simp, grind =] theorem edgeCount_rewriteBranchPairLeft (τ : Ω → Aˣ) (x : B) (α₁ : Ω)
    (c₁ : DecoratedTree B Ω) (α₂ : Ω) (c₂ : DecoratedTree B Ω)
    (rest : List (Ω × DecoratedTree B Ω)) :
    (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest).edgeCount =
      (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).edgeCount := by
  have hc₁ : (c₁.branches.map fun y ↦ 1 + y.2.edgeCount).sum = c₁.edgeCount := by
    rw [← DecoratedTree.edgeCount_node c₁.label c₁.branches, c₁.node_label_branches]
  simp only [rewriteBranchPairLeft_def, DecoratedTree.edgeCount_node, List.map_cons,
    List.sum_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil, hc₁]; omega

/-- `rewriteBranchPairRight` preserves the total edge count $E(T)$. -/
@[simp, grind =] theorem edgeCount_rewriteBranchPairRight (τ : Ω → Aˣ) (x : B) (α₁ : Ω)
    (c₁ : DecoratedTree B Ω) (α₂ : Ω) (c₂ : DecoratedTree B Ω)
    (rest : List (Ω × DecoratedTree B Ω)) :
    (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest).edgeCount =
      (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).edgeCount := by
  have hc₂ : (c₂.branches.map fun y ↦ 1 + y.2.edgeCount).sum = c₂.edgeCount := by
    rw [← DecoratedTree.edgeCount_node c₂.label c₂.branches, c₂.node_label_branches]
  simp only [rewriteBranchPairRight_def, DecoratedTree.edgeCount_node, List.map_cons,
    List.sum_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil, hc₂]; omega

end BranchPairOps
end WyeAndBranchPairDefs

/-! ### 5. Theorem 3 (`theorem:RBtrees`) and interior multi-branch rewrites -/

section MatchingTwistedTreeIdentities

/-- Evaluation identity for the local branch-pair rewrite at a branching node. -/
theorem evalWith_node_eq_add_rewriteBranchPair {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (x : B) (α₁ : Ω) (c₁ : DecoratedTree B Ω) (α₂ : Ω)
    (c₂ : DecoratedTree B Ω) (rest : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).evalWith φ.toRingHom P =
      (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest).evalWith φ.toRingHom P +
        (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest).evalWith φ.toRingHom P := by
  have hsmul (a : A) (b : B) : φ.toRingHom (a • b) = a * φ.toRingHom b := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]
  have hc₁ : φ.toRingHom c₁.label *
        (c₁.branches.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod =
      c₁.evalWith φ.toRingHom P := by
    rw [← DecoratedTree.evalWith_node, c₁.node_label_branches]
  have hc₂ : φ.toRingHom c₂.label *
        (c₂.branches.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod =
      c₂.evalWith φ.toRingHom P := by
    rw [← DecoratedTree.evalWith_node, c₂.node_label_branches]
  simp only [rewriteBranchPairLeft_def, rewriteBranchPairRight_def, DecoratedTree.evalWith_node,
    List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil,
    mul_one, hsmul]
  have harg₁ : ↑(τ α₂)⁻¹ * φ.toRingHom c₁.label *
        ((c₁.branches.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod *
          P α₂ (c₂.evalWith φ.toRingHom P)) =
      ↑(τ α₂)⁻¹ * c₁.evalWith φ.toRingHom P * P α₂ (c₂.evalWith φ.toRingHom P) := by
    rw [← hc₁]; ring
  have harg₂ : ↑(τ α₁)⁻¹ * φ.toRingHom c₂.label *
        (P α₁ (c₁.evalWith φ.toRingHom P) *
          (c₂.branches.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod) =
      ↑(τ α₁)⁻¹ * c₂.evalWith φ.toRingHom P * P α₁ (c₁.evalWith φ.toRingHom P) := by
    rw [← hc₂]; ring
  rw [harg₁, harg₂]
  have hRB := hM.map_mul_map_comm α₁ α₂ (c₁.evalWith φ.toRingHom P) (c₂.evalWith φ.toRingHom P)
  calc φ.toRingHom x * (P α₁ (c₁.evalWith φ.toRingHom P) *
          (P α₂ (c₂.evalWith φ.toRingHom P) *
            (rest.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod))
      = φ.toRingHom x * (P α₁ (c₁.evalWith φ.toRingHom P) * P α₂ (c₂.evalWith φ.toRingHom P)) *
          (rest.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod := by ring
    _ = φ.toRingHom x *
          (↑(τ α₂) * P α₁ (↑(τ α₂)⁻¹ * c₁.evalWith φ.toRingHom P *
              P α₂ (c₂.evalWith φ.toRingHom P)) +
            ↑(τ α₁) * P α₂ (↑(τ α₁)⁻¹ * c₂.evalWith φ.toRingHom P *
              P α₁ (c₁.evalWith φ.toRingHom P))) *
          (rest.map fun y ↦ P y.1 (y.2.evalWith φ.toRingHom P)).prod := by rw [hRB]
    _ = _ := by ring

section ContextualEdgeCount
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (τ : Ω → Aˣ)
  {T : DecoratedTree B Ω} {p : List ℕ} {x : B} {α₁ α₂ : Ω} {c₁ c₂ : DecoratedTree B Ω}
  {rest : List (Ω × DecoratedTree B Ω)}

/-- Replacing a branching subtree at `p` by `rewriteBranchPairLeft` preserves `edgeCount`. -/
theorem edgeCount_replaceAt_rewriteBranchPairLeft
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    (T.replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)).edgeCount = T.edgeCount :=
  DecoratedTree.edgeCount_replaceAt_eq_of_edgeCount_eq hSub
    (edgeCount_rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)

/-- Replacing a branching subtree at `p` by `rewriteBranchPairRight` preserves `edgeCount`. -/
theorem edgeCount_replaceAt_rewriteBranchPairRight
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    (T.replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)).edgeCount = T.edgeCount :=
  DecoratedTree.edgeCount_replaceAt_eq_of_edgeCount_eq hSub
    (edgeCount_rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)

end ContextualEdgeCount

/-- Contextual evaluation identity for replacing a branching subtree at position `p` by
`rewriteBranchPairLeft` and `rewriteBranchPairRight`. -/
theorem evalWith_replaceAt_rewriteBranchPair {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) {T : DecoratedTree B Ω} {p : List ℕ} {x : B} {α₁ α₂ : Ω}
    {c₁ c₂ : DecoratedTree B Ω} {rest : List (Ω × DecoratedTree B Ω)}
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    T.evalWith φ.toRingHom P =
      (T.replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)).evalWith φ.toRingHom P +
        (T.replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)).evalWith φ.toRingHom P :=
  (DecoratedTree.evalWith_replaceAt_add φ.toRingHom P hSub
    (evalWith_node_eq_add_rewriteBranchPair hM φ x α₁ c₁ α₂ c₂ rest)).symm

/-- Tree-level matching twisted Rota–Baxter evaluation identity along $\varphi : B \to_A A$. -/
theorem evalWith_wyeTree_eq {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g : B) (α β : Ω) :
    (wyeTree a f g α β).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P (wyeForestRHS τ a f g α β) := by
  have h := evalWith_node_eq_add_rewriteBranchPair hM φ a α (.single f) β (.single g) []
  simpa only [wyeTree_def, wyeForestRHS_def, rewriteBranchPairLeft_def, rewriteBranchPairRight_def,
    DecoratedTree.single_def, DecoratedTree.label_node, DecoratedTree.branches_node,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, List.nil_append,
    List.append_nil, Multiset.insert_eq_cons, DecoratedForest.evalWith_cons,
    DecoratedForest.evalWith_singleton] using h

/-- Direct evaluation form of the tree-level matching twisted Rota–Baxter identity on `A`. -/
theorem eval_wyeTree_eq {R A Ω : Type*} [CommSemiring R] [CommRing A] [Module R A]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (a f g : A) (α β : Ω) :
    (wyeTree a f g α β).eval P = DecoratedForest.eval P (wyeForestRHS τ a f g α β) := by
  rw [DecoratedTree.eval_def, DecoratedForest.eval_def]
  exact evalWith_wyeTree_eq hM (AlgHom.id A A) a f g α β

/-- Specialization of the wye-tree Rota–Baxter evaluation identity to separable Volterra
operators on $C(\mathbb{R}, \mathbb{R})$ with twists $\tau_\omega(x) =
  k_\omega(x) / k_\omega(0)$. -/
theorem volterra_wyeTree_eval_eq {Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g : C(ℝ, ℝ)) (α β : Ω) :
    (wyeTree a f g α β).eval (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) =
      DecoratedForest.eval (fun ω ↦ volterraOp (separableKernel (k ω) (h ω)))
        (wyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω)) a f g α β) :=
  eval_wyeTree_eq (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk) a f g α β

section ForestRewrites
variable {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ)) (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0)

/-- Forest equivalence in $\mathfrak{E}(\Omega)$ between `{wyeTree a f g α β}` and
`wyeForestRHS` for polynomial labels $a, f, g \in C(\mathbb{R}, \mathbb{R})[\Upsilon]$. -/
theorem forestEquivalent_wyeTree (a f g : MvPolynomial Υ C(ℝ, ℝ)) (α β : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {wyeTree a f g α β} (wyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω)) a f g α β) := by
  refine DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ ?_
  rw [DecoratedForest.evalWith_singleton]
  exact evalWith_wyeTree_eq (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
    (MvPolynomial.aeval u) a f g α β

/-- Theorem 3 (`theorem:RBtrees`, Eq. `\label{eq:RBtrees}`): for $a, f, g \in C(\mathbb{R},
\mathbb{R})$ embedded via `MvPolynomial.C`, `{wyeTree (C a) (C f) (C g) α β}` is equivalent in
$\mathfrak{E}(\Omega)$ to `wyeForestRHS`. -/
theorem forestEquivalent_wyeTree_const (a f g : C(ℝ, ℝ)) (α β : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {wyeTree (MvPolynomial.C a : MvPolynomial Υ C(ℝ, ℝ))
        (MvPolynomial.C f) (MvPolynomial.C g) α β}
      (wyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
        (MvPolynomial.C a : MvPolynomial Υ C(ℝ, ℝ))
        (MvPolynomial.C f) (MvPolynomial.C g) α β) :=
  forestEquivalent_wyeTree k h hk (MvPolynomial.C a) (MvPolynomial.C f) (MvPolynomial.C g) α β

/-- Forest equivalence in $\mathfrak{E}(\Omega)$ is preserved when replacing `T` in `T ::ₘ G` at
branching position `p` by `rewriteBranchPairLeft` and `rewriteBranchPairRight`. -/
theorem forestEquivalent_replace_branchPair
    {T : DecoratedTree (MvPolynomial Υ C(ℝ, ℝ)) Ω} {p : List ℕ}
    {x : MvPolynomial Υ C(ℝ, ℝ)} {α₁ α₂ : Ω}
    {c₁ c₂ : DecoratedTree (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    {rest : List (Ω × DecoratedTree (MvPolynomial Υ C(ℝ, ℝ)) Ω)}
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (G : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω)) (T ::ₘ G)
      (T.replaceAt p
          (rewriteBranchPairLeft (fun ω ↦ separableTwist (k ω) (hk ω))
            x α₁ c₁ α₂ c₂ rest) ::ₘ
        T.replaceAt p
          (rewriteBranchPairRight (fun ω ↦ separableTwist (k ω) (hk ω))
            x α₁ c₁ α₂ c₂ rest) ::ₘ G) := by
  refine DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ ?_
  simp only [DecoratedForest.evalWith_cons, ← add_assoc]
  rw [evalWith_replaceAt_rewriteBranchPair
    (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
    (MvPolynomial.aeval u) hSub]

end ForestRewrites

/-- Unconditional non-degenerate witness for Theorem 3 (`theorem:RBtrees`) on `Ω = Bool` with
$K_{\mathrm{false}}(x, t) = e^{-x+t}$, $K_{\mathrm{true}}(x, t) = \cos t$, $a = 1$, $f(x) = x$,
and $g(x) = e^x$. -/
theorem theorem3_wyeTree_witness {Υ : Type*} :
    ∃ (k h : Bool → C(ℝ, ℝ)) (hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0) (a f g : C(ℝ, ℝ)),
      separableKernel (k false) (h false) = expSubAddKernel ∧
      separableKernel (k true) (h true) = cosSndKernel ∧
      (wyeTree a f g false true).HasBranchingPoint ∧
      (∀ T ∈ wyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω)) a f g false true,
        T.IsBranchless) ∧
      (wyeTree a f g false true).eval (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) ≠ 0 ∧
      (wyeTree a f g false true).eval (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) =
        DecoratedForest.eval (fun ω ↦ volterraOp (separableKernel (k ω) (h ω)))
          (wyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω)) a f g false true) ∧
      DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
        {wyeTree (MvPolynomial.C a : MvPolynomial Υ C(ℝ, ℝ))
          (MvPolynomial.C f) (MvPolynomial.C g) false true}
        (wyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
          (MvPolynomial.C a : MvPolynomial Υ C(ℝ, ℝ))
          (MvPolynomial.C f) (MvPolynomial.C g) false true) := by
  let k : Bool → C(ℝ, ℝ) := fun ω ↦ if ω then 1 else ⟨fun x ↦ Real.exp (-x), by fun_prop⟩
  let h : Bool → C(ℝ, ℝ) := fun ω ↦
    if ω then ⟨Real.cos, Real.continuous_cos⟩ else ⟨Real.exp, Real.continuous_exp⟩
  have hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0 := by
    rintro (_ | _) x
    · simp only [k, Bool.false_eq_true, ↓reduceIte, ContinuousMap.coe_mk]
      exact Real.exp_ne_zero (-x)
    · simp only [k, ↓reduceIte, ContinuousMap.one_apply, ne_eq, one_ne_zero, not_false_eq_true]
  let a : C(ℝ, ℝ) := 1
  let f : C(ℝ, ℝ) := ContinuousMap.id ℝ
  let g : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
  have hKfalse : separableKernel (k false) (h false) = expSubAddKernel := by
    ext ⟨x, t⟩; simp only [k, h, Bool.false_eq_true, ↓reduceIte, separableKernel_apply,
      ContinuousMap.coe_mk, expSubAddKernel_apply, ← Real.exp_add]
  have hKtrue : separableKernel (k true) (h true) = cosSndKernel := by
    ext ⟨x, t⟩; simp only [k, h, ↓reduceIte, separableKernel_apply, ContinuousMap.one_apply,
      ContinuousMap.coe_mk, one_mul, cosSndKernel_apply]
  refine ⟨k, h, hk, a, f, g, hKfalse, hKtrue, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wyeTree_def, DecoratedTree.hasBranchingPoint_node_iff]
  · exact fun _ hT ↦ isBranchless_of_mem_wyeForestRHS _ _ _ _ _ _ hT
  · intro hev0
    have hev1 := DFunLike.congr_fun hev0 1
    simp only [DecoratedTree.eval_def, evalWith_wyeTree, RingHom.id_apply, a, one_mul,
      ContinuousMap.mul_apply, ContinuousMap.zero_apply] at hev1
    have hPf : volterraOp (separableKernel (k false) (h false)) f 1 = Real.exp (-1) := by
      rw [hKfalse, volterraOp_apply_apply]
      have hcongr : (fun t : ℝ ↦ expSubAddKernel (1, t) * f t) =
          fun t : ℝ ↦ Real.exp (-1) * (t * Real.exp t) := by
        ext t; simp only [expSubAddKernel_apply, f, ContinuousMap.id_apply, Real.exp_add]; ring
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (s - 1) * Real.exp s) (t * Real.exp t) t := by
        intro t _
        have hd := ((hasDerivAt_id t).sub_const (1 : ℝ)).mul (Real.hasDerivAt_exp t)
        convert hd using 1
        · ext s; simp
        · simp; ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_id.mul Real.continuous_exp).intervalIntegrable 0 1)]
      norm_num
    have hPg : volterraOp (separableKernel (k true) (h true)) g 1 =
        (Real.exp 1 * (Real.sin 1 + Real.cos 1) - 1) / 2 := by
      rw [hKtrue, volterraOp_apply_apply]
      have hcongr : (fun t : ℝ ↦ cosSndKernel (1, t) * g t) =
          fun t : ℝ ↦ Real.cos t * Real.exp t := by ext t; simp [g]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ Real.exp s * (Real.sin s + Real.cos s) / 2)
            (Real.cos t * Real.exp t) t := by
        intro t _
        have hd := ((Real.hasDerivAt_exp t).mul
          ((Real.hasDerivAt_sin t).add (Real.hasDerivAt_cos t))).div_const (2 : ℝ)
        convert hd using 1; simp; ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_exp).intervalIntegrable 0 1)]
      simp only [Real.exp_zero, Real.sin_zero, Real.cos_zero]; ring
    rw [hPf, hPg] at hev1
    have hsin : (3 / 4 : ℝ) < Real.sin 1 := by
      linarith [Real.sin_gt_sub_cube (x := 1) zero_lt_one]
    have hcos : 0 ≤ Real.cos 1 :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnum_pos : 0 < Real.exp 1 * (Real.sin 1 + Real.cos 1) - 1 := by nlinarith
    exact (mul_pos (Real.exp_pos _) (half_pos hnum_pos)).ne' hev1
  · exact volterra_wyeTree_eval_eq k h hk a f g false true
  · exact forestEquivalent_wyeTree_const k h hk a f g false true

end MatchingTwistedTreeIdentities

section InteriorThreeBranch

/-- Interior integral polynomial rewrite identity (`main.tex` lines 432–437) inside an outer
iterated integral $a P_\alpha(b P_\gamma(d P_l(g)) P_\delta(e) P_\kappa(f)) P_\beta(c)$. -/
theorem interior_threeBranch_eval_eq {R A Ω : Type*} [CommSemiring R] [CommSemiring A]
    [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (a b c d e f g : A) (α β γ δ κ l : Ω) :
    a * P α (b * P γ (d * P l g) * P δ e * P κ f) * P β c =
      a * P α (↑(τ δ) * b * P γ (↑(τ δ)⁻¹ * d * P l g * P δ e) * P κ f) * P β c +
        a * P α (↑(τ γ) * b * P δ (↑(τ γ)⁻¹ * e * P γ (d * P l g)) * P κ f) * P β c := by
  have hinner : b * P γ (d * P l g) * P δ e * P κ f =
      ↑(τ δ) * b * P γ (↑(τ δ)⁻¹ * d * P l g * P δ e) * P κ f +
        ↑(τ γ) * b * P δ (↑(τ γ)⁻¹ * e * P γ (d * P l g)) * P κ f := by
    calc b * P γ (d * P l g) * P δ e * P κ f
        = b * (P γ (d * P l g) * P δ e) * P κ f := by ring
      _ = b * (↑(τ δ) * P γ (↑(τ δ)⁻¹ * (d * P l g) * P δ e) +
            ↑(τ γ) * P δ (↑(τ γ)⁻¹ * e * P γ (d * P l g))) * P κ f := by
          rw [hM.map_mul_map_comm γ δ (d * P l g) e]
      _ = _ := by rw [← mul_assoc (↑(τ δ)⁻¹) d (P l g)]; ring
  rw [hinner, map_add]; ring

/-- Forest equivalence in $\mathfrak{E}(\Omega)$ for the six-edge interior three-branch tree
rewrite (`main.tex` lines 375–431) at interior branching node $b$ (position `[0]`). -/
theorem interior_threeBranch_forestEquivalent {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0)
    (a b c d e f g : MvPolynomial Υ C(ℝ, ℝ)) (α β γ δ κ l : Ω) :
    let τ := fun ω ↦ separableTwist (k ω) (hk ω)
    let T₀ : DecoratedTree (MvPolynomial Υ C(ℝ, ℝ)) Ω :=
      .node a
        [(α, .node b [(γ, DecoratedTree.chainOfList d [(l, g)]), (δ, .single e), (κ, .single f)]),
         (β, .single c)]
    DecoratedForest.ForestEquivalent
      (fun ω ↦ separableKernel (k ω) (h ω))
      {T₀}
      {T₀.replaceAt [0]
         (rewriteBranchPairLeft τ b γ (DecoratedTree.chainOfList d [(l, g)])
           δ (.single e) [(κ, .single f)]),
       T₀.replaceAt [0]
         (rewriteBranchPairRight τ b γ (DecoratedTree.chainOfList d [(l, g)])
           δ (.single e) [(κ, .single f)])} := by
  intro τ T₀
  exact forestEquivalent_replace_branchPair k h hk (T := T₀) (p := [0]) rfl 0

end InteriorThreeBranch

end Papers.arxiv_2301_08308

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Hamidine, Mahamane Saminou Ali,
   "Riemann-Poisson and K\"ahler-Poisson complex manifolds and structures", arXiv:2307.12739v1,
   https://arxiv.org/abs/2307.12739v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoissonManifold.Cometric
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentAlgebroid
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic

import PaperLib.Geometry.Manifold.Bivector
import PaperLib.Geometry.Manifold.CartanCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Contravariant Connections, Levi-Civita Koszul Formula, and Riemann-Poisson Characterization

This module formalizes the contravariant differential geometry of pseudo-Riemannian Poisson
manifolds developed in Sections 2.2 and 4 of Hamidine--Saminou (`arXiv:2307.12739`), working
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical
shared manifold, Poisson bracket, cotangent algebroid, and cometric carriers.

## Main declarations

- `anchorDeriv`: the smooth derivation `π_#(α) · f` induced by a smooth one-form `α` along the
  Poisson anchor `π_#`.
- `ContravariantConnection`, `IsMetricCompatible`, `IsTorsionFree`: contravariant connections on
  smooth one-forms and their metric-compatibility and torsion-freeness predicates.
- `koszulRhs`, `leviCivitaContravariant`, `koszul_formula`,
  `existsUnique_leviCivitaContravariant`, `existsUnique_leviCivitaContravariant_of_metric`:
  existence, uniqueness, and Koszul characterization of the Levi-Civita contravariant connection
  (Theorem 2.1, Boucetta).
- `covDerivBivector`, `IsRiemannPoisson`, `IsPseudoRiemannPoisson`: covariant derivative of the
  Poisson bivector `D_α π(β, γ)` and the (pseudo-)Riemann-Poisson compatibility condition
  (Definition 4.1).
- `covDerivBivector_cyclic_sum`, `covDerivBivector_eq_neg_mextDeriv_sub`,
  `oneFormField_covDeriv_sub`: the three torsion-free contravariant identities (Remark 4.2).
- `prop_4_2_riemannPoisson_tfae`: three-way equivalence characterizing Riemann-Poisson manifolds
  (Proposition 4.2, Boucetta).
- `euclideanPlaneMetric`, `isRiemannPoisson_darboux_euclideanPlane`: non-vacuity witness showing
  that `ℝ²` with the nonzero Darboux Poisson bracket and standard Euclidean metric is
  pseudo-Riemann-Poisson.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_12739

section ContravariantGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-! ### Anchor derivation along the Poisson sharp map -/

/-- The directional derivative `π_#(α) · f` of a smooth function `f` along the Poisson anchor
vector field `hB.oneFormField α`. -/
def anchorDeriv (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  derivationEquivSmoothVectorField.symm (hB.oneFormField α) f

/-- Definitional expansion of `anchorDeriv`. -/
theorem anchorDeriv_def (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α f = derivationEquivSmoothVectorField.symm (hB.oneFormField α) f := by rfl

/-- Pointwise evaluation formula for `anchorDeriv`. -/
@[simp, grind =]
theorem anchorDeriv_apply (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    anchorDeriv hB α f x = mvfderiv I f x (hB.oneFormField α x) := by
  rw [anchorDeriv_def, ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]
  exact ContMDiffSection.vectorFieldDerivation_apply_apply _ _ _

/-- `anchorDeriv hB α f` agrees with the Poisson pairing `π(α, df)`. -/
theorem anchorDeriv_eq_oneFormPairing (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α f = hB.oneFormPairing α (mextDerivₗ I 0 (SmoothForm.ofFunction f)) := by
  ext x
  rw [anchorDeriv_apply, hB.oneFormPairing_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

/-- `anchorDeriv` is additive in the one-form argument. -/
@[simp]
theorem anchorDeriv_add_left (hB : B.IsPoissonBracket) (α₁ α₂ : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (α₁ + α₂) f = anchorDeriv hB α₁ f + anchorDeriv hB α₂ f := by
  simp only [anchorDeriv_def, map_add, add_apply]

/-- `anchorDeriv` is `C^∞`-linear in the one-form argument. -/
@[simp]
theorem anchorDeriv_smul_left (hB : B.IsPoissonBracket) (g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (g • α) f = g * anchorDeriv hB α f := by
  simp only [anchorDeriv_def, map_smul, smul_apply, smul_eq_mul]

/-- `anchorDeriv` vanishes on the zero one-form. -/
@[simp]
theorem anchorDeriv_zero_left (hB : B.IsPoissonBracket) (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB 0 f = 0 := by
  simp only [anchorDeriv_def, map_zero, zero_apply]

/-- `anchorDeriv` commutes with negation in the one-form argument. -/
@[simp]
theorem anchorDeriv_neg_left (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (-α) f = -anchorDeriv hB α f := by
  simp only [anchorDeriv_def, map_neg, neg_apply]

/-- `anchorDeriv` commutes with subtraction in the one-form argument. -/
@[simp]
theorem anchorDeriv_sub_left (hB : B.IsPoissonBracket) (α₁ α₂ : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (α₁ - α₂) f = anchorDeriv hB α₁ f - anchorDeriv hB α₂ f := by
  simp only [anchorDeriv_def, map_sub, sub_apply]

/-- `anchorDeriv` is additive in the function argument. -/
@[simp]
theorem anchorDeriv_add_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f g : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α (f + g) = anchorDeriv hB α f + anchorDeriv hB α g := by
  simp only [anchorDeriv_def, map_add]

/-- `anchorDeriv` is `ℝ`-linear in the function argument. -/
@[simp]
theorem anchorDeriv_smul_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α (c • f) = c • anchorDeriv hB α f := by
  rw [anchorDeriv_def]
  exact (derivationEquivSmoothVectorField.symm (hB.oneFormField α)).map_smul c f

/-- `anchorDeriv` vanishes on the zero function. -/
@[simp]
theorem anchorDeriv_zero_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1) :
    anchorDeriv hB α 0 = 0 := by
  simp only [anchorDeriv_def, map_zero]

/-- `anchorDeriv` commutes with negation in the function argument. -/
@[simp]
theorem anchorDeriv_neg_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α (-f) = -anchorDeriv hB α f := by
  simp only [anchorDeriv_def, map_neg]

/-- `anchorDeriv` commutes with subtraction in the function argument. -/
@[simp]
theorem anchorDeriv_sub_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f g : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α (f - g) = anchorDeriv hB α f - anchorDeriv hB α g := by
  simp only [anchorDeriv_def, map_sub]

/-- Leibniz rule for `anchorDeriv` on products of smooth functions. -/
theorem anchorDeriv_mul_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f g : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α (f * g) = f * anchorDeriv hB α g + g * anchorDeriv hB α f := by
  simpa only [anchorDeriv_def, smul_eq_mul] using
    (derivationEquivSmoothVectorField.symm (hB.oneFormField α)).leibniz f g

/-- `anchorDeriv` vanishes on constant smooth functions. -/
@[simp]
theorem anchorDeriv_algebraMap_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1) (c : ℝ) :
    anchorDeriv hB α (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) = 0 := by
  simp only [anchorDeriv_def, Derivation.map_algebraMap]

/-- On an exact one-form `df`, `anchorDeriv` recovers the Poisson bracket `B f g`. -/
@[simp]
theorem anchorDeriv_mextDeriv_ofFunction (hB : B.IsPoissonBracket) (f g : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (mextDerivₗ I 0 (SmoothForm.ofFunction f)) g = B f g := by
  rw [anchorDeriv_eq_oneFormPairing, hB.oneFormPairing_mextDeriv_ofFunction]

/-! ### Contravariant connections on smooth one-forms -/

/-- A contravariant connection on the cotangent bundle of a Poisson manifold `(M, B)`,
modeled as an operator `D : Ω¹(M) × Ω¹(M) → Ω¹(M)` that is `C^∞`-linear in the first slot
and satisfies the Leibniz rule along `anchorDeriv hB` in the second slot. -/
structure ContravariantConnection (hB : B.IsPoissonBracket) where
  /-- The contravariant covariant derivative `D_α β`. -/
  covDeriv : SmoothForm I M ℝ 1 → SmoothForm I M ℝ 1 → SmoothForm I M ℝ 1
  /-- Additivity in the differentiation one-form. -/
  add_left : ∀ α₁ α₂ β, covDeriv (α₁ + α₂) β = covDeriv α₁ β + covDeriv α₂ β
  /-- `C^∞`-linearity in the differentiation one-form. -/
  smul_left : ∀ (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1),
    covDeriv (f • α) β = f • covDeriv α β
  /-- Additivity in the differentiated one-form. -/
  add_right : ∀ α β₁ β₂, covDeriv α (β₁ + β₂) = covDeriv α β₁ + covDeriv α β₂
  /-- Leibniz rule along the Poisson anchor derivation in the second argument. -/
  leibniz_right : ∀ (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ 1),
    covDeriv α (f • β) = f • covDeriv α β + anchorDeriv hB α f • β

namespace ContravariantConnection

variable {hB : B.IsPoissonBracket}

/-- Two contravariant connections are equal if they agree on all pairs of smooth one-forms. -/
@[ext]
theorem ext {D₁ D₂ : ContravariantConnection hB}
    (h : ∀ α β, D₁.covDeriv α β = D₂.covDeriv α β) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  funext α β
  exact h α β

/-- A contravariant connection vanishes when its first argument is zero. -/
@[simp]
theorem covDeriv_zero_left (D : ContravariantConnection hB) (β : SmoothForm I M ℝ 1) :
    D.covDeriv 0 β = 0 := by
  have h := D.smul_left 0 0 β
  simpa only [zero_smul] using h

/-- A contravariant connection vanishes when its second argument is zero. -/
@[simp]
theorem covDeriv_zero_right (D : ContravariantConnection hB) (α : SmoothForm I M ℝ 1) :
    D.covDeriv α 0 = 0 := by
  have h := D.leibniz_right α 0 0
  simpa only [zero_smul, anchorDeriv_zero_right, add_zero] using h

/-- Real scalar linearity of a contravariant connection in its first argument. -/
@[simp]
theorem covDeriv_const_smul_left (D : ContravariantConnection hB) (c : ℝ)
    (α β : SmoothForm I M ℝ 1) : D.covDeriv (c • α) β = c • D.covDeriv α β := by
  rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c α, D.smul_left, algebraMap_smul]

/-- Real scalar linearity of a contravariant connection in its second argument. -/
@[simp]
theorem covDeriv_const_smul_right (D : ContravariantConnection hB) (α : SmoothForm I M ℝ 1)
    (c : ℝ) (β : SmoothForm I M ℝ 1) : D.covDeriv α (c • β) = c • D.covDeriv α β := by
  rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c β, D.leibniz_right, anchorDeriv_algebraMap_right,
    zero_smul, add_zero, algebraMap_smul]

/-- Negation compatibility in the first argument of a contravariant connection. -/
@[simp]
theorem covDeriv_neg_left (D : ContravariantConnection hB) (α β : SmoothForm I M ℝ 1) :
    D.covDeriv (-α) β = -D.covDeriv α β := by
  have h := D.add_left (-α) α β
  rw [neg_add_cancel, D.covDeriv_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Negation compatibility in the second argument of a contravariant connection. -/
@[simp]
theorem covDeriv_neg_right (D : ContravariantConnection hB) (α β : SmoothForm I M ℝ 1) :
    D.covDeriv α (-β) = -D.covDeriv α β := by
  have h := D.add_right α (-β) β
  rw [neg_add_cancel, D.covDeriv_zero_right] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Subtraction compatibility in the first argument of a contravariant connection. -/
@[simp]
theorem covDeriv_sub_left (D : ContravariantConnection hB) (α₁ α₂ β : SmoothForm I M ℝ 1) :
    D.covDeriv (α₁ - α₂) β = D.covDeriv α₁ β - D.covDeriv α₂ β := by
  rw [sub_eq_add_neg, D.add_left, D.covDeriv_neg_left, sub_eq_add_neg]

/-- Subtraction compatibility in the second argument of a contravariant connection. -/
@[simp]
theorem covDeriv_sub_right (D : ContravariantConnection hB) (α β₁ β₂ : SmoothForm I M ℝ 1) :
    D.covDeriv α (β₁ - β₂) = D.covDeriv α β₁ - D.covDeriv α β₂ := by
  rw [sub_eq_add_neg, D.add_right, D.covDeriv_neg_right, sub_eq_add_neg]

end ContravariantConnection

/-- Metric compatibility of a contravariant connection `D` with a smooth cometric `gStar`. -/
def IsMetricCompatible {hB : B.IsPoissonBracket} (gStar : CotangentNondegenerateMetric I M)
    (D : ContravariantConnection hB) : Prop :=
  ∀ α β γ : SmoothForm I M ℝ 1,
    anchorDeriv hB α (gStar.eval β γ) =
      gStar.eval (D.covDeriv α β) γ + gStar.eval β (D.covDeriv α γ)

/-- Definitional unfolding of `IsMetricCompatible`. -/
theorem isMetricCompatible_def {hB : B.IsPoissonBracket} (gStar : CotangentNondegenerateMetric I M)
    (D : ContravariantConnection hB) :
    IsMetricCompatible gStar D =
      (∀ α β γ : SmoothForm I M ℝ 1,
        anchorDeriv hB α (gStar.eval β γ) =
          gStar.eval (D.covDeriv α β) γ + gStar.eval β (D.covDeriv α γ)) := by rfl

/-- Characterization of `IsMetricCompatible`. -/
@[simp]
theorem isMetricCompatible_iff {hB : B.IsPoissonBracket} (gStar : CotangentNondegenerateMetric I M)
    (D : ContravariantConnection hB) :
    IsMetricCompatible gStar D ↔
      ∀ α β γ : SmoothForm I M ℝ 1,
        anchorDeriv hB α (gStar.eval β γ) =
          gStar.eval (D.covDeriv α β) γ + gStar.eval β (D.covDeriv α γ) := by rfl

/-- Torsion-freeness of a contravariant connection `D` with respect to the Koszul bracket. -/
def IsTorsionFree {hB : B.IsPoissonBracket} (D : ContravariantConnection hB) : Prop :=
  ∀ α β : SmoothForm I M ℝ 1,
    D.covDeriv α β - D.covDeriv β α = hB.oneFormKoszulBracket α β

/-- Definitional unfolding of `IsTorsionFree`. -/
theorem isTorsionFree_def {hB : B.IsPoissonBracket} (D : ContravariantConnection hB) :
    IsTorsionFree D =
      (∀ α β : SmoothForm I M ℝ 1,
        D.covDeriv α β - D.covDeriv β α = hB.oneFormKoszulBracket α β) := by rfl

/-- Characterization of `IsTorsionFree`. -/
@[simp]
theorem isTorsionFree_iff {hB : B.IsPoissonBracket} (D : ContravariantConnection hB) :
    IsTorsionFree D ↔
      ∀ α β : SmoothForm I M ℝ 1,
        D.covDeriv α β - D.covDeriv β α = hB.oneFormKoszulBracket α β := by rfl

/-! ### Private tensoriality and bundle-lifting helpers for smooth one-forms -/

section TensorialHelpers

omit [BoundarylessManifold I M] in
private def liftCotangentAt (x : M) (v : TangentSpace I x →L[ℝ] ℝ) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, fun y : M ↦ TangentSpace I y →L[ℝ] ℝ⟯ :=
  (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x v).choose

omit [BoundarylessManifold I M] in
private theorem liftCotangentAt_apply (x : M) (v : TangentSpace I x →L[ℝ] ℝ) :
    liftCotangentAt (I := I) x v x = v := by
  rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x]
  exact (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x v).choose_spec

omit [T2Space M] [BoundarylessManifold I M] in
private def cotangentDualToCLM (x : M) (L : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  let e : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x).continuousLinearEquivAt
      ℝ x (FiberBundle.mem_baseSet_trivializationAt _ _ x)
  (L.comp e.symm.toLinearMap).toContinuousLinearMap.comp e.toContinuousLinearMap

omit [T2Space M] [BoundarylessManifold I M] in
private theorem cotangentDualToCLM_apply (x : M) (L : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (v : TangentSpace I x →L[ℝ] ℝ) : cotangentDualToCLM (I := I) x L v = L v :=
  congrArg L (((trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).symm_apply_apply v)

omit [BoundarylessManifold I M] in
private theorem sectionFunctional_eq_of_eq_at
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) {x : M} {s₁ s₂ : Cₛ^∞⟮I; F, V⟯}
    (hs : s₁ x = s₂ x) : L s₁ x = L s₂ x := by
  classical
  let Φ : (Π y : M, V y) → ℝ := fun s ↦ if h : CMDiff ∞ (T% s) then L ⟨s, h⟩ x else 0
  have hadd : ∀ {t₁ t₂ : Π y : M, V y}, CMDiff ∞ (T% t₁) → CMDiff ∞ (T% t₂) →
      Φ (t₁ + t₂) = Φ t₁ + Φ t₂ := fun {t₁ t₂} ht₁ ht₂ ↦ by
    have hsum : CMDiff ∞ (T% (t₁ + t₂)) := ht₁.add_section ht₂
    have hsec : (⟨t₁ + t₂, hsum⟩ : Cₛ^∞⟮I; F, V⟯) = ⟨t₁, ht₁⟩ + ⟨t₂, ht₂⟩ := by ext y; rfl
    simp only [Φ, hsum, ht₁, ht₂, ↓reduceDIte]
    rw [hsec, map_add, ContMDiffMap.coe_add, Pi.add_apply]
  have hsmul : ∀ {f : M → ℝ} {t : Π y : M, V y}, ContMDiff I 𝓘(ℝ) ∞ f →
      CMDiff ∞ (T% t) → Φ (f • t) = f x • Φ t := fun {f t} hf ht ↦ by
    have hprod : CMDiff ∞ (T% (f • t)) := hf.smul_section ht
    let fMap : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    have hsec : (⟨f • t, hprod⟩ : Cₛ^∞⟮I; F, V⟯) = fMap • (⟨t, ht⟩ : Cₛ^∞⟮I; F, V⟯) := by
      ext y; rw [ContMDiffSection.smul_apply]; rfl
    simp only [Φ, hprod, ht, ↓reduceDIte]
    rw [hsec, map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul]
    rfl
  have h := TauCeti.Manifold.eq_of_contMDiff_tensorial Φ x hadd hsmul
    s₁.contMDiff s₂.contMDiff hs
  have heq1 : (⟨s₁, s₁.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = s₁ := rfl
  have heq2 : (⟨s₂, s₂.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = s₂ := rfl
  simpa only [Φ, s₁.contMDiff, s₂.contMDiff, ↓reduceDIte, heq1, heq2] using h

omit [BoundarylessManifold I M] in
private theorem oneFormFunctional_eq_of_eq_at
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) {x : M}
    {α₁ α₂ : SmoothForm I M ℝ 1}
    (hα : SmoothForm.degreeOneEquiv α₁ x = SmoothForm.degreeOneEquiv α₂ x) :
    L α₁ x = L α₂ x := by
  let L' : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun y : M ↦ TangentSpace I y →L[ℝ] ℝ⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      C^∞⟮I, M; ℝ⟯ :=
    L.comp SmoothForm.degreeOneContMDiffLinearEquiv.symm.toLinearMap
  have h := sectionFunctional_eq_of_eq_at L' hα
  simpa only [L', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply] using h

omit [BoundarylessManifold I M] in
private theorem eq_zero_of_Cinfty_linear_of_exact
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hL : ∀ f : C^∞⟮I, M; ℝ⟯, L (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0)
    (α : SmoothForm I M ℝ 1) : L α = 0 := by
  ext x
  obtain ⟨u, c, huc⟩ := exists_local_coframe_expansion (SmoothForm.degreeOneEquiv α)
    (SmoothForm.degreeOneEquiv α).contMDiff x
  let α' : SmoothForm I M ℝ 1 := ∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))
  have hα' : SmoothForm.degreeOneEquiv α x = SmoothForm.degreeOneEquiv α' x := by
    rw [huc.self_of_nhds]
    simp only [α', map_sum]
    rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContMDiffSection.evalLinearMap_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.smul_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  rw [oneFormFunctional_eq_of_eq_at L hα']
  have hzero : L α' = 0 := by
    simp only [α', map_sum, map_smul, hL, smul_zero, Finset.sum_const_zero]
  rw [hzero]

omit [BoundarylessManifold I M] in
private def smoothFunctionalFiberMap (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (x : M) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  cotangentDualToCLM (I := I) x
    { toFun := fun v ↦ L (SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x v)) x
      map_add' := fun u v ↦ by
        have h := oneFormFunctional_eq_of_eq_at L (x := x)
          (α₁ := SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x (u + v)))
          (α₂ := SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x u) +
            SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x v))
          (by simp only [map_add, LinearEquiv.apply_symm_apply, ContMDiffSection.coe_add,
            Pi.add_apply, liftCotangentAt_apply])
        simpa only [map_add, ContMDiffMap.coe_add, Pi.add_apply] using h
      map_smul' := fun c v ↦ by
        have h := oneFormFunctional_eq_of_eq_at L (x := x)
          (α₁ := SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x (c • v)))
          (α₂ := c • SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x v))
          (by simp only [map_smul, LinearEquiv.apply_symm_apply, ContMDiffSection.coe_smul,
            Pi.smul_apply, liftCotangentAt_apply])
        simpa only [LinearMapClass.map_smul_of_tower L c, ContMDiffMap.coe_smul, Pi.smul_apply,
          RingHom.id_apply] using h }

omit [BoundarylessManifold I M] in
private theorem smoothFunctionalFiberMap_apply
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (γ : SmoothForm I M ℝ 1) (x : M) :
    smoothFunctionalFiberMap L x (SmoothForm.degreeOneEquiv γ x) = L γ x := by
  dsimp only [smoothFunctionalFiberMap]
  rw [cotangentDualToCLM_apply]
  exact oneFormFunctional_eq_of_eq_at L (x := x) (by
    simp only [LinearEquiv.apply_symm_apply, liftCotangentAt_apply])

omit [BoundarylessManifold I M] in
private theorem contMDiff_smoothFunctionalFiberMap
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] ℝ)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] ℝ) x
        (smoothFunctionalFiberMap L x)) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) (G := ℝ) (W := Bundle.Trivial M ℝ)]
  intro s hs
  let γ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm ⟨s, hs⟩
  have hfun : (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x
      (smoothFunctionalFiberMap L x (s x))) =
      fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (L γ x) := by
    funext x
    congr 1
    have hγx : SmoothForm.degreeOneEquiv γ x = s x := by
      simp only [γ, LinearEquiv.apply_symm_apply]; rfl
    rw [← hγx, smoothFunctionalFiberMap_apply]
  rw [hfun]
  intro x
  rw [contMDiffAt_section_iff]
  simpa only [Bundle.Trivial.eq_trivialization M ℝ, Bundle.Trivial.trivialization_apply] using
    (L γ).contMDiff x

omit [BoundarylessManifold I M] in
private def oneFormOfSmoothFunctional (gStar : CotangentNondegenerateMetric I M)
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ gStar.sharp x (smoothFunctionalFiberMap L x),
      gStar.contMDiff_sharp (contMDiff_smoothFunctionalFiberMap L)⟩

omit [BoundarylessManifold I M] in
private theorem eval_oneFormOfSmoothFunctional (gStar : CotangentNondegenerateMetric I M)
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (γ : SmoothForm I M ℝ 1) :
    gStar.eval (oneFormOfSmoothFunctional gStar L) γ = L γ := by
  ext x
  simp only [CotangentNondegenerateMetric.eval_apply, oneFormOfSmoothFunctional,
    LinearEquiv.apply_symm_apply]
  change gStar x (gStar.sharp x (smoothFunctionalFiberMap L x)) (SmoothForm.degreeOneEquiv γ x) =
    L γ x
  rw [gStar.apply_sharp_apply, ContinuousLinearMap.coe_coe, smoothFunctionalFiberMap_apply]

omit [BoundarylessManifold I M] in
private theorem eq_of_cometric_eval_eq (gStar : CotangentNondegenerateMetric I M)
    {α₁ α₂ : SmoothForm I M ℝ 1}
    (h : ∀ γ : SmoothForm I M ℝ 1, gStar.eval α₁ γ = gStar.eval α₂ γ) : α₁ = α₂ := by
  apply SmoothForm.degreeOneEquiv.injective
  refine ContMDiffSection.ext fun x ↦ ?_
  apply (gStar.flat x).injective
  ext v
  let γ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm (liftCotangentAt (I := I) x v)
  have hγx : SmoothForm.degreeOneEquiv γ x = v := by
    simp only [γ, LinearEquiv.apply_symm_apply, liftCotangentAt_apply]
  have hx := congrArg (· x) (h γ)
  simpa only [CotangentNondegenerateMetric.flat_apply_apply,
    CotangentNondegenerateMetric.eval_apply, hγx] using hx

end TensorialHelpers

/-! ### Koszul formula and Levi-Civita contravariant connection -/

/-- The right-hand side of the contravariant Koszul formula divided by `2`. -/
def koszulRhs (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M)
    (α β γ : SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  (2⁻¹ : ℝ) •
    (anchorDeriv hB α (gStar.eval β γ) + anchorDeriv hB β (gStar.eval α γ) -
      anchorDeriv hB γ (gStar.eval α β) + gStar.eval (hB.oneFormKoszulBracket α β) γ +
      gStar.eval (hB.oneFormKoszulBracket γ α) β + gStar.eval (hB.oneFormKoszulBracket γ β) α)

/-- Definitional expansion of `koszulRhs`. -/
theorem koszulRhs_def (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M)
    (α β γ : SmoothForm I M ℝ 1) :
    koszulRhs hB gStar α β γ =
      (2⁻¹ : ℝ) •
        (anchorDeriv hB α (gStar.eval β γ) + anchorDeriv hB β (gStar.eval α γ) -
          anchorDeriv hB γ (gStar.eval α β) + gStar.eval (hB.oneFormKoszulBracket α β) γ +
          gStar.eval (hB.oneFormKoszulBracket γ α) β +
          gStar.eval (hB.oneFormKoszulBracket γ β) α) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_zero_left (gStar : CotangentNondegenerateMetric I M)
    (β : SmoothForm I M ℝ 1) :
    gStar.eval 0 β = 0 := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun gStar.evalLinear.map_zero β

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_add_left (gStar : CotangentNondegenerateMetric I M)
    (α₁ α₂ β : SmoothForm I M ℝ 1) :
    gStar.eval (α₁ + α₂) β = gStar.eval α₁ β + gStar.eval α₂ β := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply, LinearMap.add_apply] using
    (gStar.evalLinear.map_add α₁ α₂ |> fun h ↦ LinearMap.congr_fun h β)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_add_right (gStar : CotangentNondegenerateMetric I M)
    (α β₁ β₂ : SmoothForm I M ℝ 1) :
    gStar.eval α (β₁ + β₂) = gStar.eval α β₁ + gStar.eval α β₂ := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply] using
    (gStar.evalLinear α).map_add β₁ β₂

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_smul_left (gStar : CotangentNondegenerateMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) :
    gStar.eval (f • α) β = f * gStar.eval α β := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply, LinearMap.smul_apply,
    smul_eq_mul] using LinearMap.congr_fun (gStar.evalLinear.map_smul f α) β

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_smul_right (gStar : CotangentNondegenerateMetric I M)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ 1) :
    gStar.eval α (f • β) = f * gStar.eval α β := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply, smul_eq_mul] using
    (gStar.evalLinear α).map_smul f β

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_sub_left (gStar : CotangentNondegenerateMetric I M)
    (α₁ α₂ β : SmoothForm I M ℝ 1) :
    gStar.eval (α₁ - α₂) β = gStar.eval α₁ β - gStar.eval α₂ β := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply, LinearMap.sub_apply] using
    LinearMap.congr_fun (gStar.evalLinear.map_sub α₁ α₂) β

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_sub_right (gStar : CotangentNondegenerateMetric I M)
    (α β₁ β₂ : SmoothForm I M ℝ 1) :
    gStar.eval α (β₁ - β₂) = gStar.eval α β₁ - gStar.eval α β₂ := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply] using
    (gStar.evalLinear α).map_sub β₁ β₂

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_neg_left (gStar : CotangentNondegenerateMetric I M)
    (α β : SmoothForm I M ℝ 1) :
    gStar.eval (-α) β = -gStar.eval α β := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply, LinearMap.neg_apply] using
    LinearMap.congr_fun (gStar.evalLinear.map_neg α) β

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma gStar_eval_neg_right (gStar : CotangentNondegenerateMetric I M)
    (α β : SmoothForm I M ℝ 1) :
    gStar.eval α (-β) = -gStar.eval α β := by
  simpa only [CotangentNondegenerateMetric.evalLinear_apply] using
    (gStar.evalLinear α).map_neg β

/-- `koszulRhs hB gStar α β` is `C^∞`-linear in its third one-form argument `γ`. -/
def koszulRhsLinear (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M)
    (α β : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun γ := koszulRhs hB gStar α β γ
  map_add' γ₁ γ₂ := by
    simp only [koszulRhs_def, gStar_eval_add_right, gStar_eval_add_left, anchorDeriv_add_right,
      anchorDeriv_add_left, map_add, LinearMap.add_apply]
    ext x
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  map_smul' f γ := by
    simp only [koszulRhs_def, RingHom.id_apply, smul_eq_mul]
    rw [gStar_eval_smul_right, gStar_eval_smul_right, gStar_eval_smul_right,
      anchorDeriv_mul_right, anchorDeriv_mul_right, anchorDeriv_smul_left,
      hB.oneFormKoszulBracket_smul_left, hB.oneFormKoszulBracket_smul_left,
      ← anchorDeriv_def, ← anchorDeriv_def,
      gStar_eval_sub_left, gStar_eval_sub_left, gStar_eval_smul_left, gStar_eval_smul_left,
      gStar_eval_smul_left, gStar_eval_smul_left,
      gStar.eval_comm γ α, gStar.eval_comm γ β]
    ext x
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    ring

/-- Evaluation formula for `koszulRhsLinear`. -/
@[simp]
theorem koszulRhsLinear_apply (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M)
    (α β γ : SmoothForm I M ℝ 1) :
    koszulRhsLinear hB gStar α β γ = koszulRhs hB gStar α β γ := by rfl

private theorem koszulRhs_add_left (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) (α₁ α₂ β γ : SmoothForm I M ℝ 1) :
    koszulRhs hB gStar (α₁ + α₂) β γ =
      koszulRhs hB gStar α₁ β γ + koszulRhs hB gStar α₂ β γ := by
  simp only [koszulRhs_def, anchorDeriv_add_left, gStar_eval_add_left, gStar_eval_add_right,
    anchorDeriv_add_right, map_add, LinearMap.add_apply]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem koszulRhs_smul_left (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (α β γ : SmoothForm I M ℝ 1) :
    koszulRhs hB gStar (f • α) β γ = f * koszulRhs hB gStar α β γ := by
  simp only [koszulRhs_def]
  rw [anchorDeriv_smul_left, gStar_eval_smul_left, gStar_eval_smul_left, gStar_eval_smul_right,
    anchorDeriv_mul_right, anchorDeriv_mul_right, hB.oneFormKoszulBracket_smul_left,
    hB.oneFormKoszulBracket_smul_right, ← anchorDeriv_def, ← anchorDeriv_def,
    gStar_eval_sub_left, gStar_eval_add_left, gStar_eval_smul_left, gStar_eval_smul_left,
    gStar_eval_smul_left, gStar_eval_smul_left]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

private theorem koszulRhs_add_right (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) (α β₁ β₂ γ : SmoothForm I M ℝ 1) :
    koszulRhs hB gStar α (β₁ + β₂) γ =
      koszulRhs hB gStar α β₁ γ + koszulRhs hB gStar α β₂ γ := by
  simp only [koszulRhs_def, anchorDeriv_add_left, gStar_eval_add_left, gStar_eval_add_right,
    anchorDeriv_add_right, map_add]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem koszulRhs_leibniz_right (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯)
    (β γ : SmoothForm I M ℝ 1) :
    koszulRhs hB gStar α (f • β) γ =
      f * koszulRhs hB gStar α β γ + anchorDeriv hB α f * gStar.eval β γ := by
  simp only [koszulRhs_def]
  rw [anchorDeriv_smul_left, gStar_eval_smul_left, gStar_eval_smul_right, gStar_eval_smul_right,
    anchorDeriv_mul_right, anchorDeriv_mul_right, hB.oneFormKoszulBracket_smul_right,
    hB.oneFormKoszulBracket_smul_right, ← anchorDeriv_def, ← anchorDeriv_def,
    gStar_eval_add_left, gStar_eval_add_left, gStar_eval_smul_left, gStar_eval_smul_left,
    gStar_eval_smul_left, gStar_eval_smul_left, gStar.eval_comm β α]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- The Levi-Civita contravariant connection associated to a Poisson bracket `hB` and a smooth
cometric `gStar`, constructed via the Koszul formula and the cometric musical isomorphism. -/
def leviCivitaContravariant (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) : ContravariantConnection hB where
  covDeriv α β := oneFormOfSmoothFunctional gStar (koszulRhsLinear hB gStar α β)
  add_left α₁ α₂ β := eq_of_cometric_eval_eq gStar fun γ ↦ by
    rw [gStar_eval_add_left, eval_oneFormOfSmoothFunctional, eval_oneFormOfSmoothFunctional,
      eval_oneFormOfSmoothFunctional, koszulRhsLinear_apply, koszulRhsLinear_apply,
      koszulRhsLinear_apply, koszulRhs_add_left]
  smul_left f α β := eq_of_cometric_eval_eq gStar fun γ ↦ by
    rw [gStar_eval_smul_left, eval_oneFormOfSmoothFunctional, eval_oneFormOfSmoothFunctional,
      koszulRhsLinear_apply, koszulRhsLinear_apply, koszulRhs_smul_left]
  add_right α β₁ β₂ := eq_of_cometric_eval_eq gStar fun γ ↦ by
    rw [gStar_eval_add_left, eval_oneFormOfSmoothFunctional, eval_oneFormOfSmoothFunctional,
      eval_oneFormOfSmoothFunctional, koszulRhsLinear_apply, koszulRhsLinear_apply,
      koszulRhsLinear_apply, koszulRhs_add_right]
  leibniz_right α f β := eq_of_cometric_eval_eq gStar fun γ ↦ by
    rw [gStar_eval_add_left, gStar_eval_smul_left, gStar_eval_smul_left,
      eval_oneFormOfSmoothFunctional, eval_oneFormOfSmoothFunctional, koszulRhsLinear_apply,
      koszulRhsLinear_apply, koszulRhs_leibniz_right]

/-- Pointwise pairing of the Levi-Civita contravariant connection equals `koszulRhs`. -/
theorem eval_leviCivitaContravariant (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) (α β γ : SmoothForm I M ℝ 1) :
    gStar.eval ((leviCivitaContravariant hB gStar).covDeriv α β) γ =
      koszulRhs hB gStar α β γ :=
  eval_oneFormOfSmoothFunctional gStar (koszulRhsLinear hB gStar α β) γ

/-- The contravariant Koszul formula characterizing the Levi-Civita contravariant connection. -/
theorem koszul_formula (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M)
    (α β γ : SmoothForm I M ℝ 1) :
    (2 : ℝ) • gStar.eval ((leviCivitaContravariant hB gStar).covDeriv α β) γ =
      anchorDeriv hB α (gStar.eval β γ) + anchorDeriv hB β (gStar.eval α γ) -
        anchorDeriv hB γ (gStar.eval α β) + gStar.eval (hB.oneFormKoszulBracket α β) γ +
        gStar.eval (hB.oneFormKoszulBracket γ α) β +
        gStar.eval (hB.oneFormKoszulBracket γ β) α := by
  rw [eval_leviCivitaContravariant, koszulRhs_def, smul_smul]
  norm_num

/-- The Levi-Civita contravariant connection is metric-compatible with `gStar`. -/
theorem leviCivitaContravariant_isMetricCompatible (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) :
    IsMetricCompatible gStar (leviCivitaContravariant hB gStar) := by
  intro α β γ
  rw [gStar.eval_comm β ((leviCivitaContravariant hB gStar).covDeriv α γ),
    eval_leviCivitaContravariant, eval_leviCivitaContravariant, koszulRhs_def, koszulRhs_def]
  rw [gStar.eval_comm γ β, gStar.eval_comm α γ, gStar.eval_comm α β,
    hB.oneFormKoszulBracket_skew γ β, gStar_eval_neg_left,
    hB.oneFormKoszulBracket_skew α γ, gStar_eval_neg_left,
    hB.oneFormKoszulBracket_skew β α, gStar_eval_neg_left]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The Levi-Civita contravariant connection is torsion-free. -/
theorem leviCivitaContravariant_isTorsionFree (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) :
    IsTorsionFree (leviCivitaContravariant hB gStar) := by
  intro α β
  refine eq_of_cometric_eval_eq gStar fun γ ↦ ?_
  rw [gStar_eval_sub_left, eval_leviCivitaContravariant, eval_leviCivitaContravariant,
    koszulRhs_def, koszulRhs_def, gStar.eval_comm β α,
    hB.oneFormKoszulBracket_skew β α, gStar_eval_neg_left]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Existence and uniqueness of the Levi-Civita contravariant connection associated to a Poisson
bracket `hB` and a smooth cometric `gStar`. -/
theorem existsUnique_leviCivitaContravariant (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) :
    ∃! D : ContravariantConnection hB, IsMetricCompatible gStar D ∧ IsTorsionFree D := by
  refine ⟨leviCivitaContravariant hB gStar,
    ⟨leviCivitaContravariant_isMetricCompatible hB gStar,
      leviCivitaContravariant_isTorsionFree hB gStar⟩, ?_⟩
  rintro D ⟨hM, hT⟩
  refine ContravariantConnection.ext fun α β ↦ ?_
  refine eq_of_cometric_eval_eq gStar fun γ ↦ ?_
  rw [eval_leviCivitaContravariant, koszulRhs_def]
  have h1 := hM α β γ
  have h2 := hM β α γ
  have h3 := hM γ α β
  have ht1 : D.covDeriv β α = D.covDeriv α β - hB.oneFormKoszulBracket α β := by
    rw [← hT α β]; abel
  have ht2 : D.covDeriv α γ = D.covDeriv γ α - hB.oneFormKoszulBracket γ α := by
    rw [← hT γ α]; abel
  have ht3 : D.covDeriv β γ = D.covDeriv γ β - hB.oneFormKoszulBracket γ β := by
    rw [← hT γ β]; abel
  rw [ht2, gStar_eval_sub_right] at h1
  rw [ht1, ht3, gStar_eval_sub_left, gStar_eval_sub_right] at h2
  rw [gStar.eval_comm β (D.covDeriv γ α), gStar.eval_comm β (hB.oneFormKoszulBracket γ α)] at h1
  rw [gStar.eval_comm α (D.covDeriv γ β), gStar.eval_comm α (hB.oneFormKoszulBracket γ β)] at h2
  rw [gStar.eval_comm α (D.covDeriv γ β)] at h3
  ext x
  have hx1 := congrArg (· x) h1
  have hx2 := congrArg (· x) h2
  have hx3 := congrArg (· x) h3
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hx1 hx2 hx3 ⊢
  linarith

/-- Existence and uniqueness of the Levi-Civita contravariant connection associated to a Poisson
bracket `hB` and a pseudo-Riemannian metric `g` via its induced cometric `g.cometric`. -/
theorem existsUnique_leviCivitaContravariant_of_metric (hB : B.IsPoissonBracket)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ∃! D : ContravariantConnection hB, IsMetricCompatible g.cometric D ∧ IsTorsionFree D :=
  existsUnique_leviCivitaContravariant hB g.cometric

/-! ### Covariant derivative of the Poisson bivector and Riemann-Poisson manifolds -/

/-- Covariant derivative `(D_α π)(β, γ)` of the Poisson bivector `π` with respect to a
contravariant connection `D`. -/
def covDerivBivector {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α β γ : SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  anchorDeriv hB α (hB.oneFormPairing β γ) -
    hB.oneFormPairing (D.covDeriv α β) γ -
    hB.oneFormPairing β (D.covDeriv α γ)

/-- Definitional expansion of `covDerivBivector`. -/
theorem covDerivBivector_def {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α β γ : SmoothForm I M ℝ 1) :
    covDerivBivector D α β γ =
      anchorDeriv hB α (hB.oneFormPairing β γ) -
        hB.oneFormPairing (D.covDeriv α β) γ -
        hB.oneFormPairing β (D.covDeriv α γ) := by rfl

/-- Skew-symmetry of `covDerivBivector` in its last two one-form arguments. -/
theorem covDerivBivector_skew {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α β γ : SmoothForm I M ℝ 1) :
    covDerivBivector D α β γ = -covDerivBivector D α γ β := by
  simp only [covDerivBivector_def]
  rw [hB.oneFormPairing_skew β γ, hB.oneFormPairing_skew (D.covDeriv α β) γ,
    hB.oneFormPairing_skew β (D.covDeriv α γ), anchorDeriv_neg_right]
  abel

/-- Additivity of `covDerivBivector` in its first one-form argument. -/
theorem covDerivBivector_add_first {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α₁ α₂ β γ : SmoothForm I M ℝ 1) :
    covDerivBivector D (α₁ + α₂) β γ =
      covDerivBivector D α₁ β γ + covDerivBivector D α₂ β γ := by
  simp only [covDerivBivector_def, anchorDeriv_add_left, D.add_left, map_add, LinearMap.add_apply]
  abel

/-- `C^∞`-linearity of `covDerivBivector` in its first one-form argument. -/
theorem covDerivBivector_smul_first {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (f : C^∞⟮I, M; ℝ⟯) (α β γ : SmoothForm I M ℝ 1) :
    covDerivBivector D (f • α) β γ = f * covDerivBivector D α β γ := by
  simp only [covDerivBivector_def, anchorDeriv_smul_left, D.smul_left, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Additivity of `covDerivBivector` in its second one-form argument. -/
theorem covDerivBivector_add_second {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α β₁ β₂ γ : SmoothForm I M ℝ 1) :
    covDerivBivector D α (β₁ + β₂) γ =
      covDerivBivector D α β₁ γ + covDerivBivector D α β₂ γ := by
  simp only [covDerivBivector_def, D.add_right, map_add, LinearMap.add_apply, anchorDeriv_add_right]
  abel

/-- `C^∞`-linearity of `covDerivBivector` in its second one-form argument. -/
theorem covDerivBivector_smul_second {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (β γ : SmoothForm I M ℝ 1) :
    covDerivBivector D α (f • β) γ = f * covDerivBivector D α β γ := by
  simp only [covDerivBivector_def, D.leibniz_right, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, anchorDeriv_mul_right]
  ring

/-- Additivity of `covDerivBivector` in its third one-form argument. -/
theorem covDerivBivector_add_third {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α β γ₁ γ₂ : SmoothForm I M ℝ 1) :
    covDerivBivector D α β (γ₁ + γ₂) =
      covDerivBivector D α β γ₁ + covDerivBivector D α β γ₂ := by
  rw [covDerivBivector_skew, covDerivBivector_add_second, covDerivBivector_skew D α γ₁ β,
    covDerivBivector_skew D α γ₂ β]
  abel

/-- `C^∞`-linearity of `covDerivBivector` in its third one-form argument. -/
theorem covDerivBivector_smul_third {hB : B.IsPoissonBracket} (D : ContravariantConnection hB)
    (α β : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (γ : SmoothForm I M ℝ 1) :
    covDerivBivector D α β (f • γ) = f * covDerivBivector D α β γ := by
  rw [covDerivBivector_skew, covDerivBivector_smul_second, covDerivBivector_skew D α γ β]
  ring

/-- A Poisson manifold equipped with a cometric `gStar` is Riemann-Poisson if its Levi-Civita
contravariant connection makes the Poisson bivector parallel: `D π = 0`. -/
def IsRiemannPoisson (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M) : Prop :=
  ∀ α β γ : SmoothForm I M ℝ 1,
    covDerivBivector (leviCivitaContravariant hB gStar) α β γ = 0

/-- Definitional unfolding of `IsRiemannPoisson`. -/
theorem isRiemannPoisson_def (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M) :
    IsRiemannPoisson hB gStar =
      (∀ α β γ : SmoothForm I M ℝ 1,
        covDerivBivector (leviCivitaContravariant hB gStar) α β γ = 0) := by rfl

/-- Characterization of `IsRiemannPoisson`. -/
@[simp]
theorem isRiemannPoisson_iff (hB : B.IsPoissonBracket) (gStar : CotangentNondegenerateMetric I M) :
    IsRiemannPoisson hB gStar ↔
      ∀ α β γ : SmoothForm I M ℝ 1,
        covDerivBivector (leviCivitaContravariant hB gStar) α β γ = 0 := by rfl

/-- A Poisson manifold equipped with a pseudo-Riemannian metric `g` is pseudo-Riemann-Poisson if
`(hB, g.cometric)` is Riemann-Poisson. -/
def IsPseudoRiemannPoisson (hB : B.IsPoissonBracket)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  IsRiemannPoisson hB g.cometric

/-- Definitional unfolding of `IsPseudoRiemannPoisson`. -/
theorem isPseudoRiemannPoisson_def (hB : B.IsPoissonBracket)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPseudoRiemannPoisson hB g = IsRiemannPoisson hB g.cometric := by rfl

/-- Characterization of `IsPseudoRiemannPoisson`. -/
@[simp]
theorem isPseudoRiemannPoisson_iff (hB : B.IsPoissonBracket)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPseudoRiemannPoisson hB g ↔ IsRiemannPoisson hB g.cometric := by rfl

/-! ### Torsion-free contravariant identities (Remark 4.2) -/

/-- For any torsion-free contravariant connection `D`, the anchor vector fields of `D_α β - D_β α`
equal the Lie bracket `[π_#(α), π_#(β)]`. -/
theorem oneFormField_covDeriv_sub {hB : B.IsPoissonBracket} {D : ContravariantConnection hB}
    (hT : IsTorsionFree D) (α β : SmoothForm I M ℝ 1) (x : M) :
    hB.oneFormField (D.covDeriv α β) x - hB.oneFormField (D.covDeriv β α) x =
      mlieBracket I (hB.oneFormField α) (hB.oneFormField β) x := by
  have hsub : hB.oneFormField (D.covDeriv α β) x - hB.oneFormField (D.covDeriv β α) x =
      hB.oneFormField (D.covDeriv α β - D.covDeriv β α) x := by
    rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hsub, hT α β, hB.oneFormField_oneFormKoszulBracket]

/-- Cyclic sum identity for any torsion-free contravariant connection `D`:
`Dπ(α, β, γ) + Dπ(β, γ, α) + Dπ(γ, α, β) = 0`. -/
theorem covDerivBivector_cyclic_sum {hB : B.IsPoissonBracket} {D : ContravariantConnection hB}
    (hT : IsTorsionFree D) (α β γ : SmoothForm I M ℝ 1) :
    covDerivBivector D α β γ + covDerivBivector D β γ α + covDerivBivector D γ α β = 0 := by
  have h_exact : ∀ f g h : C^∞⟮I, M; ℝ⟯,
      covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          (mextDerivₗ I 0 (SmoothForm.ofFunction g))
          (mextDerivₗ I 0 (SmoothForm.ofFunction h)) +
        covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction g))
          (mextDerivₗ I 0 (SmoothForm.ofFunction h))
          (mextDerivₗ I 0 (SmoothForm.ofFunction f)) +
        covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction h))
          (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          (mextDerivₗ I 0 (SmoothForm.ofFunction g)) = 0 := by
    intro f g h
    set df := mextDerivₗ I 0 (SmoothForm.ofFunction f)
    set dg := mextDerivₗ I 0 (SmoothForm.ofFunction g)
    set dh := mextDerivₗ I 0 (SmoothForm.ofFunction h)
    have hsplit : covDerivBivector D df dg dh + covDerivBivector D dg dh df +
        covDerivBivector D dh df dg =
        anchorDeriv hB df (hB.oneFormPairing dg dh) +
          anchorDeriv hB dg (hB.oneFormPairing dh df) +
          anchorDeriv hB dh (hB.oneFormPairing df dg) -
          hB.oneFormPairing (hB.oneFormKoszulBracket df dg) dh -
          hB.oneFormPairing (hB.oneFormKoszulBracket dg dh) df -
          hB.oneFormPairing (hB.oneFormKoszulBracket dh df) dg := by
      simp only [covDerivBivector_def, ← hT df dg, ← hT dg dh, ← hT dh df, map_sub,
        LinearMap.sub_apply]
      rw [hB.oneFormPairing_skew dh (D.covDeriv dg df),
        hB.oneFormPairing_skew df (D.covDeriv dh dg),
        hB.oneFormPairing_skew dg (D.covDeriv df dh)]
      abel
    rw [hsplit]
    simp only [df, dg, dh, hB.oneFormPairing_mextDeriv_ofFunction,
      anchorDeriv_mextDeriv_ofFunction, hB.oneFormKoszulBracket_mextDeriv_ofFunction]
    rw [hB.skew (B f g) h, hB.skew (B g h) f, hB.skew (B h f) g]
    have hj := hB.jacobi f g h
    calc
      B f (B g h) + B g (B h f) + B h (B f g) - -B h (B f g) - -B f (B g h) - -B g (B h f) =
          (2 : ℝ) • (B f (B g h) + B g (B h f) + B h (B f g)) := by
        rw [two_smul]; abel
      _ = 0 := by rw [hj, smul_zero]
  have h_fg : ∀ (f g : C^∞⟮I, M; ℝ⟯) (γ' : SmoothForm I M ℝ 1),
      covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          (mextDerivₗ I 0 (SmoothForm.ofFunction g)) γ' +
        covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction g)) γ'
          (mextDerivₗ I 0 (SmoothForm.ofFunction f)) +
        covDerivBivector D γ' (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          (mextDerivₗ I 0 (SmoothForm.ofFunction g)) = 0 := by
    intro f g
    let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
      { toFun := fun γ' ↦
          covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction f))
              (mextDerivₗ I 0 (SmoothForm.ofFunction g)) γ' +
            covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction g)) γ'
              (mextDerivₗ I 0 (SmoothForm.ofFunction f)) +
            covDerivBivector D γ' (mextDerivₗ I 0 (SmoothForm.ofFunction f))
              (mextDerivₗ I 0 (SmoothForm.ofFunction g))
        map_add' := fun γ₁ γ₂ ↦ by
          simp only [covDerivBivector_add_third, covDerivBivector_add_second,
            covDerivBivector_add_first]; abel
        map_smul' := fun u γ' ↦ by
          simp only [covDerivBivector_smul_third, covDerivBivector_smul_second,
            covDerivBivector_smul_first, RingHom.id_apply, smul_eq_mul]; ring }
    exact eq_zero_of_Cinfty_linear_of_exact L (fun h ↦ h_exact f g h)
  have h_f : ∀ (f : C^∞⟮I, M; ℝ⟯) (β' γ' : SmoothForm I M ℝ 1),
      covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction f)) β' γ' +
        covDerivBivector D β' γ' (mextDerivₗ I 0 (SmoothForm.ofFunction f)) +
        covDerivBivector D γ' (mextDerivₗ I 0 (SmoothForm.ofFunction f)) β' = 0 := by
    intro f β' γ'
    let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
      { toFun := fun β'' ↦
          covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction f)) β'' γ' +
            covDerivBivector D β'' γ' (mextDerivₗ I 0 (SmoothForm.ofFunction f)) +
            covDerivBivector D γ' (mextDerivₗ I 0 (SmoothForm.ofFunction f)) β''
        map_add' := fun β₁ β₂ ↦ by
          simp only [covDerivBivector_add_second, covDerivBivector_add_first,
            covDerivBivector_add_third]; abel
        map_smul' := fun u β'' ↦ by
          simp only [covDerivBivector_smul_second, covDerivBivector_smul_first,
            covDerivBivector_smul_third, RingHom.id_apply, smul_eq_mul]; ring }
    exact eq_zero_of_Cinfty_linear_of_exact L (fun g ↦ h_fg f g γ') β'
  let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
    { toFun := fun α' ↦
        covDerivBivector D α' β γ + covDerivBivector D β γ α' + covDerivBivector D γ α' β
      map_add' := fun α₁ α₂ ↦ by
        simp only [covDerivBivector_add_first, covDerivBivector_add_third,
          covDerivBivector_add_second]; abel
      map_smul' := fun u α' ↦ by
        simp only [covDerivBivector_smul_first, covDerivBivector_smul_third,
          covDerivBivector_smul_second, RingHom.id_apply, smul_eq_mul]; ring }
  exact eq_zero_of_Cinfty_linear_of_exact L (fun f ↦ h_f f β γ) α

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem mextDeriv_oneForm_apply_pair (γ : SmoothForm I M ℝ 1)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    mextDeriv γ.1 x ![X x, Y x] =
      mvfderiv I (fun y ↦ γ.1 y ![Y y]) x (X x) -
        mvfderiv I (fun y ↦ γ.1 y ![X y]) x (Y x) -
        γ.1 x ![mlieBracket I X Y x] := by
  have hcartan := congrArg (fun (η : SmoothForm I M ℝ 1) ↦ η.1 x ![Y x])
    (SmoothForm.lieDeriv_eq_interior_mextDeriv_add (I := I) (F := ℝ) (k := 0) X γ)
  rw [SmoothForm.lieDeriv_apply_one] at hcartan
  have h1 : ((mextDerivₗ I (0 + 1) γ).interior X).1 x ![Y x] = mextDeriv γ.1 x ![X x, Y x] := by
    rw [SmoothForm.interior_apply]
    have hvec : Matrix.vecCons (X x) ![Y x] = ![X x, Y x] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, mextDerivₗ_apply]
  have hint : γ.interior X = SmoothForm.ofFunction (SmoothForm.evalVectorField γ X) := by
    apply Subtype.ext
    funext y
    ext v
    have hv : v = ![] := Subsingleton.elim _ _
    rw [hv, SmoothForm.interior_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
      SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  have h2 : (mextDerivₗ I 0 (γ.interior X)).1 x ![Y x] =
      mvfderiv I (fun y ↦ γ.1 y ![X y]) x (Y x) := by
    rw [hint, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    have hfn : (SmoothForm.evalVectorField γ X : M → ℝ) = fun y ↦ γ.1 y ![X y] := by
      funext y
      rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [hfn]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.coe_add, h1, h2] at hcartan
  linarith

/-- Exterior-derivative formula for `covDerivBivector` of any torsion-free contravariant
connection `D`. -/
theorem covDerivBivector_eq_neg_mextDeriv_sub {hB : B.IsPoissonBracket}
    {D : ContravariantConnection hB} (hT : IsTorsionFree D)
    (α β γ : SmoothForm I M ℝ 1) (x : M) :
    covDerivBivector D γ α β x =
      -(mextDeriv γ.1 x ![hB.oneFormField α x, hB.oneFormField β x]) -
        hB.oneFormPairing (D.covDeriv α γ) β x -
        hB.oneFormPairing α (D.covDeriv β γ) x := by
  have hd := mextDeriv_oneForm_apply_pair γ (hB.oneFormField α) (hB.oneFormField β) x
  have hf1 : (fun y ↦ γ.1 y ![hB.oneFormField β y]) = (hB.oneFormPairing β γ : M → ℝ) := by
    funext y
    rw [hB.oneFormPairing_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hf2 : (fun y ↦ γ.1 y ![hB.oneFormField α y]) = (hB.oneFormPairing α γ : M → ℝ) := by
    funext y
    rw [hB.oneFormPairing_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [hf1, hf2, ← anchorDeriv_apply, ← anchorDeriv_apply,
    ← hB.oneFormField_oneFormKoszulBracket, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← hB.oneFormPairing_apply, ← hT α β, map_sub, LinearMap.sub_apply, ContMDiffMap.coe_sub,
    Pi.sub_apply] at hd
  have hcyc := congrArg (· x) (covDerivBivector_cyclic_sum hT α β γ)
  have hsk1 := congrArg (· x) (hB.oneFormPairing_skew α γ)
  have hsk2 := congrArg (· x) (hB.oneFormPairing_skew γ (D.covDeriv β α))
  have hsk3 := congrArg (· x) (hB.oneFormPairing_skew β (D.covDeriv α γ))
  have hsk4 := congrArg (· x) (hB.oneFormPairing_skew (D.covDeriv β γ) α)
  have hneg : anchorDeriv hB β (hB.oneFormPairing α γ) x =
      -anchorDeriv hB β (hB.oneFormPairing γ α) x := by
    rw [hB.oneFormPairing_skew α γ, anchorDeriv_neg_right, ContMDiffMap.coe_neg, Pi.neg_apply]
  simp only [covDerivBivector_def, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
      at hcyc hsk1 hsk2 hsk3 hsk4 ⊢
  linarith

/-! ### Three-way characterization of Riemann-Poisson manifolds (Proposition 4.2) -/

/-- Three-way characterization of Riemann-Poisson manifolds `(M, B, gStar)` via the Levi-Civita
contravariant connection `D = leviCivitaContravariant hB gStar`. -/
theorem prop_4_2_riemannPoisson_tfae (hB : B.IsPoissonBracket)
    (gStar : CotangentNondegenerateMetric I M) :
    let D := leviCivitaContravariant hB gStar
    [ IsRiemannPoisson hB gStar,
      ∀ (α β : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯),
        hB.oneFormPairing (D.covDeriv α (mextDerivₗ I 0 (SmoothForm.ofFunction f))) β +
          hB.oneFormPairing α (D.covDeriv β (mextDerivₗ I 0 (SmoothForm.ofFunction f))) = 0,
      ∀ (α β γ : SmoothForm I M ℝ 1) (x : M),
        mextDeriv γ.1 x ![hB.oneFormField α x, hB.oneFormField β x] +
          hB.oneFormPairing (D.covDeriv α γ) β x +
          hB.oneFormPairing α (D.covDeriv β γ) x = 0 ].TFAE := by
  intro D
  have hT : IsTorsionFree D := leviCivitaContravariant_isTorsionFree hB gStar
  tfae_have 1 → 3 := by
    intro hRP α β γ x
    have h0 := congrArg (· x) (hRP γ α β)
    rw [covDerivBivector_eq_neg_mextDeriv_sub hT α β γ x] at h0
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at h0
    linarith
  tfae_have 3 → 2 := by
    intro h3 α β f
    ext x
    have hx := h3 α β (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x
    have hdd : mextDeriv (mextDerivₗ I 0 (SmoothForm.ofFunction f)).1 = 0 := by
      rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
    rw [hdd] at hx
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_add] at hx
    simpa only [ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply] using hx
  tfae_have 2 → 1 := by
    intro h2 γ α β
    let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
      { toFun := fun γ' ↦ covDerivBivector D γ' α β
        map_add' := fun γ₁ γ₂ ↦ covDerivBivector_add_first D γ₁ γ₂ α β
        map_smul' := fun f γ' ↦ by
          simpa only [RingHom.id_apply, smul_eq_mul] using covDerivBivector_smul_first D f γ' α β }
    refine eq_zero_of_Cinfty_linear_of_exact L (fun f ↦ ?_) γ
    ext x
    change covDerivBivector D (mextDerivₗ I 0 (SmoothForm.ofFunction f)) α β x = 0
    rw [covDerivBivector_eq_neg_mextDeriv_sub hT α β _ x]
    have hdd : mextDeriv (mextDerivₗ I 0 (SmoothForm.ofFunction f)).1 = 0 := by
      rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
    rw [hdd]
    have hf := congrArg (· x) (h2 α β f)
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, neg_zero, zero_sub,
      ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply] at hf ⊢
    linarith
  tfae_finish

end ContravariantGeometry

/-! ### Non-vacuity witness: the Darboux Poisson plane with the standard Euclidean metric -/

section NonVacuityWitness

/-- Standard constant Euclidean Riemannian metric on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def euclideanPlaneMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := EuclideanSpace ℝ (Fin 2)) :=
  constNondegenerateMetric (innerSL ℝ)
    ⟨fun u v ↦ real_inner_comm v u⟩
    ⟨fun u hu ↦ inner_self_eq_zero.mp (hu u), fun v hv ↦ inner_self_eq_zero.mp (hv v)⟩

/-- Evaluation formula for `euclideanPlaneMetric`. -/
@[simp]
theorem euclideanPlaneMetric_apply (x u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneMetric x u v = inner ℝ u v :=
  constNondegenerateMetric_apply (innerSL ℝ) _ _ x u v

/-- The Euclidean plane `(ℝ², {·,·}_Darboux, g_Eucl)` is a non-trivial pseudo-Riemann-Poisson
manifold (with nonzero Darboux Poisson bracket). -/
theorem isRiemannPoisson_darboux_euclideanPlane :
    IsPseudoRiemannPoisson EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
      euclideanPlaneMetric := by
  let hD := EuclideanSpace.isPoissonBracket_darbouxPoissonBracket
  let gStar := euclideanPlaneMetric.cometric
  let D := leviCivitaContravariant hD gStar
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let dx (i : Fin 2) : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
    mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction (b.smoothCoord i))
  have hfderiv_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (b.smoothCoord i) x = (b.coord i).toContinuousLinearMap := by
    have hfun : (b.smoothCoord i : EuclideanSpace ℝ (Fin 2) → ℝ) =
        ((b.coord i).toContinuousLinearMap : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      funext y
      exact b.smoothCoord_apply i y
    rw [hfun]
    exact (b.coord i).toContinuousLinearMap.fderiv
  have hdx_deg (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      SmoothForm.degreeOneEquiv (dx i) x = (b.coord i).toContinuousLinearMap := by
    ext v
    rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply,
      hfderiv_coord i x]
    rfl
  have hsharp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      euclideanPlaneMetric.sharp x (SmoothForm.degreeOneEquiv (dx i) x).toLinearMap =
        (b i : TangentSpace (𝓡 2) x) := by
    let bi : TangentSpace (𝓡 2) x := b i
    refine ((euclideanPlaneMetric.eq_sharp_iff x bi _).mpr fun w ↦ ?_).symm
    let w' : EuclideanSpace ℝ (Fin 2) := w
    change euclideanPlaneMetric x (b i) w' = (SmoothForm.degreeOneEquiv (dx i) x) w'
    rw [euclideanPlaneMetric_apply, hdx_deg]
    change inner ℝ (b i) w' = b.coord i w'
    simp [b, EuclideanSpace.inner_single_left]
  have hgeval (i j : Fin 2) :
      gStar.eval (dx i) (dx j) =
        algebraMap ℝ C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ (if i = j then 1 else 0) := by
    ext x
    rw [CotangentNondegenerateMetric.eval_apply, ContMDiffNondegenerateMetric.cometric_apply,
      hsharp j x, hdx_deg i x]
    change b.coord i (b j) = if i = j then 1 else 0
    rw [b.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hB_const (i j : Fin 2) :
      ∃ c : ℝ, EuclideanSpace.darbouxPoissonBracket (b.smoothCoord i) (b.smoothCoord j) =
        algebraMap ℝ C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ c := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, hD.apply_self _⟩
    · refine ⟨1, ?_⟩
      ext x
      rw [EuclideanSpace.darbouxPoissonBracket_apply]
      change (fderiv ℝ (b.smoothCoord 0) x) (b 0) * (fderiv ℝ (b.smoothCoord 1) x) (b 1) -
        (fderiv ℝ (b.smoothCoord 0) x) (b 1) * (fderiv ℝ (b.smoothCoord 1) x) (b 0) = 1
      rw [hfderiv_coord 0 x, hfderiv_coord 1 x]
      change b.coord 0 (b 0) * b.coord 1 (b 1) - b.coord 0 (b 1) * b.coord 1 (b 0) = 1
      simp [b]
    · refine ⟨-1, ?_⟩
      ext x
      rw [EuclideanSpace.darbouxPoissonBracket_apply]
      change (fderiv ℝ (b.smoothCoord 1) x) (b 0) * (fderiv ℝ (b.smoothCoord 0) x) (b 1) -
        (fderiv ℝ (b.smoothCoord 1) x) (b 1) * (fderiv ℝ (b.smoothCoord 0) x) (b 0) = -1
      rw [hfderiv_coord 0 x, hfderiv_coord 1 x]
      change b.coord 1 (b 0) * b.coord 0 (b 1) - b.coord 1 (b 1) * b.coord 0 (b 0) = -1
      simp [b]
    · exact ⟨0, hD.apply_self _⟩
  have hkosz (i j : Fin 2) : hD.oneFormKoszulBracket (dx i) (dx j) = 0 := by
    rw [hD.oneFormKoszulBracket_mextDeriv_ofFunction]
    obtain ⟨c, hc⟩ := hB_const i j
    rw [hc]
    apply SmoothForm.degreeOneEquiv.injective
    ext x v
    rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, map_zero, ContMDiffSection.coe_zero,
      Pi.zero_apply, zero_apply, mvfderiv_eq_fderiv_apply]
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x (v : EuclideanSpace ℝ (Fin 2)) = 0
    rw [fderiv_const_apply]
    rfl
  have h_eq_zero_of_dx (L : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 →ₗ[
      C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯] C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (hL : ∀ k : Fin 2, L (dx k) = 0) (γ : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1) :
      L γ = 0 := by
    ext x
    let γ' : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
      ∑ k : Fin 2,
        (algebraMap ℝ C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯
          (SmoothForm.degreeOneEquiv γ x (b k))) • dx k
    have hγ' : SmoothForm.degreeOneEquiv γ x = SmoothForm.degreeOneEquiv γ' x := by
      ext v
      let v' : EuclideanSpace ℝ (Fin 2) := v
      let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := SmoothForm.degreeOneEquiv γ x
      have hv : v' = ∑ k : Fin 2, b.repr v' k • b k := (b.sum_repr v').symm
      change f v' = SmoothForm.degreeOneEquiv γ' x v'
      calc
        f v' = f (∑ k : Fin 2, b.repr v' k • b k) := by rw [← hv]
        _ = ∑ k : Fin 2, b.repr v' k * f (b k) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_smul, smul_eq_mul]
        _ = SmoothForm.degreeOneEquiv γ' x v' := by
              simp only [γ', map_sum]
              rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := 𝓡 2)
                (F := EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (n := ∞)
                (V := fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) x, map_sum]
              simp only [ContMDiffSection.evalLinearMap_apply,
                SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
                FunLike.coe_sum]
              rw [Finset.sum_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_apply, hdx_deg k x, smul_eq_mul, mul_comm]
              rfl
    rw [oneFormFunctional_eq_of_eq_at L hγ']
    have hzero : L γ' = 0 := by
      simp only [γ', map_sum, map_smul, hL, smul_zero, Finset.sum_const_zero]
    rw [hzero]
  have hcov (i j : Fin 2) : D.covDeriv (dx i) (dx j) = 0 := by
    refine eq_of_cometric_eval_eq gStar fun γ ↦ ?_
    rw [eval_leviCivitaContravariant, gStar_eval_zero_left]
    let L : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 →ₗ[
        C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯] C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
      koszulRhsLinear hD gStar (dx i) (dx j)
    change L γ = 0
    refine h_eq_zero_of_dx L (fun k ↦ ?_) γ
    change koszulRhs hD gStar (dx i) (dx j) (dx k) = 0
    simp only [koszulRhs_def, hgeval, hkosz, anchorDeriv_algebraMap_right, gStar_eval_zero_left]
    simp
  have hcovBiv_dx (i j k : Fin 2) : covDerivBivector D (dx i) (dx j) (dx k) = 0 := by
    rw [covDerivBivector_def, hcov i j, hcov i k, hD.oneFormPairing_mextDeriv_ofFunction]
    obtain ⟨c, hc⟩ := hB_const j k
    rw [hc, anchorDeriv_algebraMap_right, map_zero, LinearMap.zero_apply, map_zero]
    simp
  have h1 (j k : Fin 2) (α : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1) :
      covDerivBivector D α (dx j) (dx k) = 0 := by
    let L : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 →ₗ[
        C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯] C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
      { toFun := fun ξ ↦ covDerivBivector D ξ (dx j) (dx k)
        map_add' := fun ξ₁ ξ₂ ↦ covDerivBivector_add_first D ξ₁ ξ₂ (dx j) (dx k)
        map_smul' := fun f ξ ↦ by
          simpa only [RingHom.id_apply, smul_eq_mul] using
            covDerivBivector_smul_first D f ξ (dx j) (dx k) }
    exact h_eq_zero_of_dx L (fun i ↦ hcovBiv_dx i j k) α
  have h2 (k : Fin 2) (α β : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1) :
      covDerivBivector D α β (dx k) = 0 := by
    let L : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 →ₗ[
        C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯] C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
      { toFun := fun ξ ↦ covDerivBivector D α ξ (dx k)
        map_add' := fun ξ₁ ξ₂ ↦ covDerivBivector_add_second D α ξ₁ ξ₂ (dx k)
        map_smul' := fun f ξ ↦ by
          simpa only [RingHom.id_apply, smul_eq_mul] using
            covDerivBivector_smul_second D α f ξ (dx k) }
    exact h_eq_zero_of_dx L (fun j ↦ h1 j k α) β
  intro α β γ
  let L : SmoothForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ℝ 1 →ₗ[
      C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯] C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    { toFun := fun ξ ↦ covDerivBivector D α β ξ
      map_add' := fun ξ₁ ξ₂ ↦ covDerivBivector_add_third D α β ξ₁ ξ₂
      map_smul' := fun f ξ ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using
          covDerivBivector_smul_third D α β f ξ }
  exact h_eq_zero_of_dx L (fun k ↦ h2 k α β) γ

end NonVacuityWitness

end Papers.arxiv_2307_12739

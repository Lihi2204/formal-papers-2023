module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankar A. Deka, Sriram S. K. S. Narayanan, Umesh Vaidya,
"Path-Integral Formula for Computing Koopman Eigenfunctions",
arXiv:2307.06805, https://arxiv.org/abs/2307.06805.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Preliminaries for Koopman Eigenfunctions via Path Integrals

This module formalizes the foundational definitions and structural identities for continuous-time
autonomous dynamical systems, their Koopman operators and infinitesimal generators, global and open
Koopman eigenfunctions, and the linear/nonlinear decomposition of principal Koopman eigenfunctions:

1. **Autonomous dynamical systems and flows**:
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.nonlinearPart`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsForwardFlowOf`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsFlowOf`, time reversal
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsFlowOf.reverse`, hyperbolic systems
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsHyperbolicSystem`, and forward/backward domains
   of attraction `Papers.arxiv_2307_06805.KoopmanPathIntegral.domainOfAttraction` and
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.backwardDomainOfAttraction`.
2. **Koopman operators, generators, and eigenfunctions**:
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.koopmanGenerator`,
   the generator limit identity along flow trajectories, global Koopman eigenfunctions
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanEigenfunction`, generator eigenfunctions
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanGenEigenfunction`, their equivalence for
   `C¹` observables on open forward-invariant domains, and open eigenfunctions
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsOpenKoopmanEigenfunction`.
3. **Principal eigenfunction decomposition and spectral abscissa**:
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsLeftEigenvector`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPurelyNonlinear`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPrincipalPDE`, the linear/nonlinear
   decomposition equivalence for principal eigenfunctions, the matrix left-eigenvector bridge,
   anti-stability, and maximal/minimal real-part eigenvalues
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.IsMaxRealPartEigenvalue`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsMinRealPartEigenvalue`).

## Main declarations

- `Papers.arxiv_2307_06805.KoopmanPathIntegral.nonlinearPart`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsForwardFlowOf`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsFlowOf`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsHyperbolicSystem`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.domainOfAttraction`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.backwardDomainOfAttraction`.
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.koopmanGenerator`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasDerivWithinAt_koopmanOp_zero`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_koopmanOp_sub_div_eq_koopmanGenerator`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanEigenfunction`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanGenEigenfunction`,
  `KoopmanPathIntegral.isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsOpenKoopmanEigenfunction`.
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsLeftEigenvector`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPurelyNonlinear`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPrincipalPDE`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_add_iff`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsAntiStable`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsMaxRealPartEigenvalue`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsMinRealPartEigenvalue`.

## Source correspondence

Corresponds to Sections II and III (opening) of Deka, Narayanan, and Vaidya (arXiv:2307.06805v1):
- Assumption 1: `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsHyperbolicSystem`.
- Definition 1 (Equations (2)–(3)): `Dynamics.Semigroup.koopmanOp`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.koopmanGenerator`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasDerivWithinAt_koopmanOp_zero`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_koopmanOp_sub_div_eq_koopmanGenerator`.
- Definition 2 (Equations (4)–(5)):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanEigenfunction`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanGenEigenfunction`,
  `KoopmanPathIntegral.isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction`.
- Definition 3 (Open Eigenfunction):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsOpenKoopmanEigenfunction`.
- Equations (6)–(9):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.nonlinearPart`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsLeftEigenvector`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPurelyNonlinear`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPrincipalPDE`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_add_iff`.
-/

@[expose] public section

open Filter Polynomial Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2307_06805.KoopmanPathIntegral

/-! ### 1. Autonomous Dynamical Systems, Flows, and Domains of Attraction -/

section Flows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The purely nonlinear part `f_n(x) = f(x) - A x` of a vector field `f : E → E` relative to its
linearization `A : E →L[ℝ] E` at the origin. -/
def nonlinearPart (f : E → E) (A : E →L[ℝ] E) (x : E) : E :=
  f x - A x

/-- Definitional expansion of `KoopmanPathIntegral.nonlinearPart`. -/
lemma nonlinearPart_def (f : E → E) (A : E →L[ℝ] E) :
    nonlinearPart f A = fun x ↦ f x - A x := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.nonlinearPart`. -/
@[simp, grind =]
lemma nonlinearPart_apply (f : E → E) (A : E →L[ℝ] E) (x : E) :
    nonlinearPart f A x = f x - A x := rfl

/-- If `f 0 = 0`, then `nonlinearPart f A 0 = 0`. -/
lemma nonlinearPart_zero {f : E → E} (hf0 : f 0 = 0) (A : E →L[ℝ] E) :
    nonlinearPart f A 0 = 0 := by
  simp [nonlinearPart_apply, hf0]

/-- If `f` has Fréchet derivative `A` at `0`, then `nonlinearPart f A` has zero Fréchet derivative
at `0`. -/
theorem hasFDerivAt_nonlinearPart_zero {f : E → E} {A : E →L[ℝ] E} (hf : HasFDerivAt f A 0) :
    HasFDerivAt (nonlinearPart f A) (0 : E →L[ℝ] E) 0 := by
  rw [nonlinearPart_def]
  simpa only [Pi.sub_def, sub_self] using hf.sub A.hasFDerivAt

/-- If `f` has Fréchet derivative `A` at `0`, then `fderiv ℝ (nonlinearPart f A) 0 = 0`. -/
theorem fderiv_nonlinearPart_zero {f : E → E} {A : E →L[ℝ] E} (hf : HasFDerivAt f A 0) :
    fderiv ℝ (nonlinearPart f A) 0 = 0 :=
  (hasFDerivAt_nonlinearPart_zero hf).fderiv

/-- `nonlinearPart f A` inherits `C^m` regularity on any subset `X` from `f`. -/
theorem contDiffOn_nonlinearPart {m : WithTop ℕ∞} {f : E → E} {X : Set E} (A : E →L[ℝ] E)
    (hf : ContDiffOn ℝ m f X) : ContDiffOn ℝ m (nonlinearPart f A) X :=
  hf.sub A.contDiff.contDiffOn

/-- A family `s : ℝ → E → E` is a **forward flow** of `x' = f(x)` on `X ⊆ E` if for every
`x ∈ X`: `s 0 x = x`, `s t x ∈ X` for all `t ≥ 0`, `τ ↦ s τ x` solves the ODE on `[0, ∞)`, and
the semigroup cocycle law `s (t + τ) x = s t (s τ x)` holds for all `t, τ ≥ 0`. -/
def IsForwardFlowOf (f : E → E) (X : Set E) (s : ℝ → E → E) : Prop :=
  (∀ x ∈ X, s 0 x = x) ∧
  (∀ x ∈ X, ∀ t ≥ (0 : ℝ), s t x ∈ X) ∧
  (∀ x ∈ X, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t) ∧
  (∀ x ∈ X, ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), s (t + τ) x = s t (s τ x))

/-- Definitional expansion of `KoopmanPathIntegral.IsForwardFlowOf`. -/
lemma isForwardFlowOf_def (f : E → E) (X : Set E) (s : ℝ → E → E) :
    IsForwardFlowOf f X s =
      ((∀ x ∈ X, s 0 x = x) ∧
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), s t x ∈ X) ∧
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t) ∧
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), s (t + τ) x = s t (s τ x))) := rfl

/-- Characterization of `KoopmanPathIntegral.IsForwardFlowOf`. -/
@[simp, grind =]
lemma isForwardFlowOf_iff {f : E → E} {X : Set E} {s : ℝ → E → E} :
    IsForwardFlowOf f X s ↔
      (∀ x ∈ X, s 0 x = x) ∧
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), s t x ∈ X) ∧
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t) ∧
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), s (t + τ) x = s t (s τ x)) := Iff.rfl

/-- Initial-condition property of a forward flow. -/
lemma IsForwardFlowOf.map_zero {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ X) : s 0 x = x := hs.1 x hx

/-- Forward invariance of `X` under a forward flow. -/
lemma IsForwardFlowOf.mapsTo {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ X) {t : ℝ} (ht : 0 ≤ t) : s t x ∈ X :=
  hs.2.1 x hx t ht

/-- Trajectory ODE derivative of a forward flow on `[0, ∞)`. -/
lemma IsForwardFlowOf.hasDerivWithinAt {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ s τ x) (f (s t x)) (Ici 0) t := hs.2.2.1 x hx t ht

/-- Semigroup cocycle law of a forward flow for `t, τ ≥ 0`. -/
lemma IsForwardFlowOf.map_add {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ X) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    s (t + τ) x = s t (s τ x) := hs.2.2.2 x hx t ht τ hτ

/-- Continuity of forward trajectories on `[0, ∞)`. -/
lemma IsForwardFlowOf.continuousOn_orbit {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ X) :
    ContinuousOn (fun τ ↦ s τ x) (Ici 0) :=
  fun _ ht ↦ (hs.hasDerivWithinAt hx ht).continuousWithinAt

/-- Every global forward flow on `Set.univ` is a `Dynamics.Semigroup.IsSemiflow`. -/
theorem IsForwardFlowOf.isSemiflow {f : E → E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f univ s) : Dynamics.Semigroup.IsSemiflow s :=
  ⟨fun x ↦ hs.map_zero (mem_univ x), fun _ _ ht hτ x ↦ hs.map_add (mem_univ x) ht hτ⟩

/-- A family `s : ℝ → E → E` is a **two-sided flow** of `x' = f(x)` on `X ⊆ E` if for every
`x ∈ X`: `s 0 x = x`, `s t x ∈ X` for all `t : ℝ`, `τ ↦ s τ x` solves `x' = f(x)` on `ℝ`, and
the group law `s (t + τ) x = s t (s τ x)` holds for all `t, τ : ℝ`. -/
def IsFlowOf (f : E → E) (X : Set E) (s : ℝ → E → E) : Prop :=
  (∀ x ∈ X, s 0 x = x) ∧
  (∀ x ∈ X, ∀ t : ℝ, s t x ∈ X) ∧
  (∀ x ∈ X, ∀ t : ℝ, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t) ∧
  (∀ x ∈ X, ∀ t τ : ℝ, s (t + τ) x = s t (s τ x))

/-- Definitional expansion of `KoopmanPathIntegral.IsFlowOf`. -/
lemma isFlowOf_def (f : E → E) (X : Set E) (s : ℝ → E → E) :
    IsFlowOf f X s =
      ((∀ x ∈ X, s 0 x = x) ∧
      (∀ x ∈ X, ∀ t : ℝ, s t x ∈ X) ∧
      (∀ x ∈ X, ∀ t : ℝ, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t) ∧
      (∀ x ∈ X, ∀ t τ : ℝ, s (t + τ) x = s t (s τ x))) := rfl

/-- Characterization of `KoopmanPathIntegral.IsFlowOf`. -/
@[simp, grind =]
lemma isFlowOf_iff {f : E → E} {X : Set E} {s : ℝ → E → E} :
    IsFlowOf f X s ↔
      (∀ x ∈ X, s 0 x = x) ∧
      (∀ x ∈ X, ∀ t : ℝ, s t x ∈ X) ∧
      (∀ x ∈ X, ∀ t : ℝ, HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t) ∧
      (∀ x ∈ X, ∀ t τ : ℝ, s (t + τ) x = s t (s τ x)) := Iff.rfl

/-- Initial-condition property of a two-sided flow. -/
lemma IsFlowOf.map_zero {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsFlowOf f X s) {x : E} (hx : x ∈ X) : s 0 x = x := hs.1 x hx

/-- Two-sided invariance of `X` under a flow. -/
lemma IsFlowOf.mapsTo {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsFlowOf f X s) {x : E} (hx : x ∈ X) (t : ℝ) : s t x ∈ X := hs.2.1 x hx t

/-- Trajectory ODE derivative of a two-sided flow. -/
lemma IsFlowOf.hasDerivAt {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsFlowOf f X s) {x : E} (hx : x ∈ X) (t : ℝ) :
    HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t := hs.2.2.1 x hx t

/-- Group law of a two-sided flow. -/
lemma IsFlowOf.map_add {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsFlowOf f X s) {x : E} (hx : x ∈ X) (t τ : ℝ) :
    s (t + τ) x = s t (s τ x) := hs.2.2.2 x hx t τ

/-- Every two-sided flow is in particular a forward flow. -/
theorem IsFlowOf.isForwardFlowOf {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsFlowOf f X s) : IsForwardFlowOf f X s :=
  ⟨hs.1, fun _ hx t _ ↦ hs.mapsTo hx t, fun _ hx t _ ↦ (hs.hasDerivAt hx t).hasDerivWithinAt,
    fun _ hx t _ τ _ ↦ hs.map_add hx t τ⟩

/-- **Time reversal**: if `s` is a two-sided flow of `x' = f(x)` on `X`, then
`(t, x) ↦ s (-t) x` is a two-sided flow of the time-reversed system `x' = -f(x)` on `X`. -/
theorem IsFlowOf.reverse {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsFlowOf f X s) : IsFlowOf (-f) X (fun t x ↦ s (-t) x) := by
  refine ⟨fun x hx ↦ by simpa using hs.map_zero hx, fun x hx t ↦ hs.mapsTo hx (-t),
    fun x hx t ↦ ?_, fun x hx t τ ↦ ?_⟩
  · have hcomp := HasDerivAt.scomp t (hs.hasDerivAt hx (-t)) (hasDerivAt_neg t)
    simpa only [Function.comp_def, Pi.neg_apply, neg_one_smul, smul_neg, one_smul] using hcomp
  · dsimp only
    rw [neg_add, hs.map_add hx (-t) (-τ)]

/-- A `C²` autonomous dynamical system `x' = f(x)` on an open domain `X ⊆ E` containing the
origin as a hyperbolic equilibrium point. -/
def IsHyperbolicSystem [FiniteDimensional ℝ E] (f : E → E) (X : Set E) (A : E →L[ℝ] E) : Prop :=
  0 ∈ X ∧ IsOpen X ∧ ContDiffOn ℝ 2 f X ∧ f 0 = 0 ∧ HasFDerivAt f A 0 ∧ A.IsSpectrallyHyperbolic

/-- Definitional expansion of `KoopmanPathIntegral.IsHyperbolicSystem`. -/
lemma isHyperbolicSystem_def [FiniteDimensional ℝ E] (f : E → E) (X : Set E) (A : E →L[ℝ] E) :
    IsHyperbolicSystem f X A =
      (0 ∈ X ∧ IsOpen X ∧ ContDiffOn ℝ 2 f X ∧ f 0 = 0 ∧ HasFDerivAt f A 0 ∧
        A.IsSpectrallyHyperbolic) := rfl

/-- Characterization of `KoopmanPathIntegral.IsHyperbolicSystem`. -/
@[simp, grind =]
lemma isHyperbolicSystem_iff [FiniteDimensional ℝ E] {f : E → E} {X : Set E} {A : E →L[ℝ] E} :
    IsHyperbolicSystem f X A ↔
      0 ∈ X ∧ IsOpen X ∧ ContDiffOn ℝ 2 f X ∧ f 0 = 0 ∧ HasFDerivAt f A 0 ∧
        A.IsSpectrallyHyperbolic := Iff.rfl

end Flows

section DomainsOfAttraction

variable {E : Type*} [NormedAddCommGroup E]

/-- The forward domain of attraction `𝒟 = {x ∈ X | lim_{t → ∞} s t x = 0}` of the origin. -/
def domainOfAttraction (s : ℝ → E → E) (X : Set E) : Set E :=
  {x ∈ X | Tendsto (fun t ↦ s t x) atTop (𝓝 0)}

/-- Definitional expansion of `KoopmanPathIntegral.domainOfAttraction`. -/
lemma domainOfAttraction_def (s : ℝ → E → E) (X : Set E) :
    domainOfAttraction s X = {x ∈ X | Tendsto (fun t ↦ s t x) atTop (𝓝 0)} := rfl

/-- Membership characterization for `KoopmanPathIntegral.domainOfAttraction`. -/
@[simp, grind =]
lemma mem_domainOfAttraction_iff {s : ℝ → E → E} {X : Set E} {x : E} :
    x ∈ domainOfAttraction s X ↔ x ∈ X ∧ Tendsto (fun t ↦ s t x) atTop (𝓝 0) := Iff.rfl

/-- The backward domain of attraction `𝒟̄ = {x ∈ X | lim_{t → ∞} s (-t) x = 0}` of the origin. -/
def backwardDomainOfAttraction (s : ℝ → E → E) (X : Set E) : Set E :=
  {x ∈ X | Tendsto (fun t ↦ s (-t) x) atTop (𝓝 0)}

/-- Definitional expansion of `KoopmanPathIntegral.backwardDomainOfAttraction`. -/
lemma backwardDomainOfAttraction_def (s : ℝ → E → E) (X : Set E) :
    backwardDomainOfAttraction s X = {x ∈ X | Tendsto (fun t ↦ s (-t) x) atTop (𝓝 0)} := rfl

/-- Membership characterization for `KoopmanPathIntegral.backwardDomainOfAttraction`. -/
@[simp, grind =]
lemma mem_backwardDomainOfAttraction_iff {s : ℝ → E → E} {X : Set E} {x : E} :
    x ∈ backwardDomainOfAttraction s X ↔ x ∈ X ∧ Tendsto (fun t ↦ s (-t) x) atTop (𝓝 0) := Iff.rfl

/-- The backward domain of attraction equals the forward domain of attraction of the time-reversed
flow. -/
lemma backwardDomainOfAttraction_eq_domainOfAttraction_reverse (s : ℝ → E → E) (X : Set E) :
    backwardDomainOfAttraction s X = domainOfAttraction (fun t x ↦ s (-t) x) X := rfl

/-- The forward domain of attraction is forward invariant under any forward flow. -/
theorem IsForwardFlowOf.mapsTo_domainOfAttraction [NormedSpace ℝ E] {f : E → E} {X : Set E}
    {s : ℝ → E → E} (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ domainOfAttraction s X)
    {t : ℝ} (ht : 0 ≤ t) : s t x ∈ domainOfAttraction s X := by
  refine ⟨hs.mapsTo hx.1 ht, ?_⟩
  have hshift : Tendsto (fun τ : ℝ ↦ s (τ + t) x) atTop (𝓝 0) :=
    hx.2.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact hs.map_add hx.1 hτ ht

end DomainsOfAttraction

/-! ### 2. Koopman Operators, Infinitesimal Generators, and Eigenfunctions -/

section KoopmanSetLevel

variable {X_type : Type*}

/-- Global (forward-time) Koopman eigenfunction on `X` with eigenvalue `lam : ℂ`:
`φ (s t x) = exp (lam * t) * φ x` for all `x ∈ X` and `t ≥ 0`. -/
def IsKoopmanEigenfunction (s : ℝ → X_type → X_type) (X : Set X_type) (lam : ℂ)
    (φ : X_type → ℂ) : Prop :=
  ∀ x ∈ X, ∀ t ≥ (0 : ℝ), φ (s t x) = Complex.exp (lam * (t : ℂ)) * φ x

/-- Definitional expansion of `KoopmanPathIntegral.IsKoopmanEigenfunction`. -/
lemma isKoopmanEigenfunction_def (s : ℝ → X_type → X_type) (X : Set X_type) (lam : ℂ)
    (φ : X_type → ℂ) :
    IsKoopmanEigenfunction s X lam φ =
      (∀ x ∈ X, ∀ t ≥ (0 : ℝ), φ (s t x) = Complex.exp (lam * (t : ℂ)) * φ x) := rfl

/-- Characterization of `KoopmanPathIntegral.IsKoopmanEigenfunction`. -/
@[simp, grind =]
lemma isKoopmanEigenfunction_iff {s : ℝ → X_type → X_type} {X : Set X_type} {lam : ℂ}
    {φ : X_type → ℂ} :
    IsKoopmanEigenfunction s X lam φ ↔
      ∀ x ∈ X, ∀ t ≥ (0 : ℝ), φ (s t x) = Complex.exp (lam * (t : ℂ)) * φ x := Iff.rfl

/-- **Open Koopman eigenfunction**: on a subset `C ⊆ X_type` (not necessarily invariant),
`φ : X_type → ℂ` satisfies `φ (s τ x) = exp (lam * τ) * φ x` on every open interval `(a, b)`
containing `0` whose orbit segment `{s τ x | τ ∈ (a, b)}` stays inside `C`. -/
def IsOpenKoopmanEigenfunction (s : ℝ → X_type → X_type) (C : Set X_type) (lam : ℂ)
    (φ : X_type → ℂ) : Prop :=
  ∀ x ∈ C, ∀ a b : ℝ, a < 0 → 0 < b → (∀ τ ∈ Ioo a b, s τ x ∈ C) →
    ∀ τ ∈ Ioo a b, φ (s τ x) = Complex.exp (lam * (τ : ℂ)) * φ x

/-- Definitional expansion of `KoopmanPathIntegral.IsOpenKoopmanEigenfunction`. -/
lemma isOpenKoopmanEigenfunction_def (s : ℝ → X_type → X_type) (C : Set X_type) (lam : ℂ)
    (φ : X_type → ℂ) :
    IsOpenKoopmanEigenfunction s C lam φ =
      (∀ x ∈ C, ∀ a b : ℝ, a < 0 → 0 < b → (∀ τ ∈ Ioo a b, s τ x ∈ C) →
        ∀ τ ∈ Ioo a b, φ (s τ x) = Complex.exp (lam * (τ : ℂ)) * φ x) := rfl

/-- Characterization of `KoopmanPathIntegral.IsOpenKoopmanEigenfunction`. -/
@[simp, grind =]
lemma isOpenKoopmanEigenfunction_iff {s : ℝ → X_type → X_type} {C : Set X_type} {lam : ℂ}
    {φ : X_type → ℂ} :
    IsOpenKoopmanEigenfunction s C lam φ ↔
      ∀ x ∈ C, ∀ a b : ℝ, a < 0 → 0 < b → (∀ τ ∈ Ioo a b, s τ x ∈ C) →
        ∀ τ ∈ Ioo a b, φ (s τ x) = Complex.exp (lam * (τ : ℂ)) * φ x := Iff.rfl

/-- If `C` is invariant under `s`, then an open Koopman eigenfunction on `C` is a subdomain
eigenfunction (satisfying the eigenvalue law for all `t ∈ ℝ`, and in particular all `t ≥ 0`). -/
theorem IsOpenKoopmanEigenfunction.isKoopmanEigenfunction_of_invariant
    {s : ℝ → X_type → X_type} {C : Set X_type} {lam : ℂ} {φ : X_type → ℂ}
    (hφ : IsOpenKoopmanEigenfunction s C lam φ) (hinv : ∀ x ∈ C, ∀ τ : ℝ, s τ x ∈ C) :
    IsKoopmanEigenfunction s C lam φ := by
  intro x hx t ht
  exact hφ x hx (-1) (t + 1) (by linarith) (by linarith) (fun τ _ ↦ hinv x hx τ) t
    ⟨by linarith, by linarith⟩

end KoopmanSetLevel

section KoopmanDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infinitesimal generator `(𝒦_f ψ)(x) = (Dψ(x))(f(x))` of the Koopman operator associated
with the vector field `f : E → E` acting on a complex-valued observable `ψ : E → ℂ`. -/
noncomputable def koopmanGenerator (f : E → E) (ψ : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ ψ x (f x)

/-- Definitional expansion of `KoopmanPathIntegral.koopmanGenerator`. -/
lemma koopmanGenerator_def (f : E → E) (ψ : E → ℂ) (x : E) :
    koopmanGenerator f ψ x = fderiv ℝ ψ x (f x) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.koopmanGenerator`. -/
@[simp, grind =]
lemma koopmanGenerator_apply (f : E → E) (ψ : E → ℂ) (x : E) :
    koopmanGenerator f ψ x = fderiv ℝ ψ x (f x) := rfl

/-- Along a forward flow `s` of `f`, the right derivative of `t ↦ (U_t ψ)(x) = ψ (s t x)` at
`t = 0` equals `(𝒦_f ψ)(x)` whenever `ψ` is Fréchet differentiable at `x`. -/
theorem hasDerivWithinAt_koopmanOp_zero {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {ψ : E → ℂ} {x : E} (hx : x ∈ X)
    (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivWithinAt (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp s t ψ x)
      (koopmanGenerator f ψ x) (Ici 0) 0 := by
  have hs0 : HasDerivWithinAt (fun τ ↦ s τ x) (f x) (Ici 0) 0 := by
    simpa only [hs.map_zero hx] using hs.hasDerivWithinAt hx le_rfl
  have hψ0 : HasFDerivAt ψ (fderiv ℝ ψ x) (s 0 x) := by
    simpa only [hs.map_zero hx] using hψ.hasFDerivAt
  have hcomp := hψ0.comp_hasDerivWithinAt (0 : ℝ) hs0
  simpa only [Function.comp_def, Dynamics.Semigroup.koopmanOp_apply, koopmanGenerator_apply]
    using hcomp

/-- Difference-quotient limit formula for the Koopman infinitesimal generator:
`lim_{t → 0⁺} (U_t ψ(x) - ψ(x)) / t = 𝒦_f ψ(x)`. -/
theorem tendsto_koopmanOp_sub_div_eq_koopmanGenerator {f : E → E} {X : Set E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {ψ : E → ℂ} {x : E} (hx : x ∈ X)
    (hψ : DifferentiableAt ℝ ψ x) :
    Tendsto (fun t : ℝ ↦ (Dynamics.Semigroup.koopmanOp s t ψ x - ψ x) / (t : ℂ))
      (𝓝[Ioi 0] 0) (𝓝 (koopmanGenerator f ψ x)) := by
  have hd := (hasDerivWithinAt_koopmanOp_zero hs hx hψ).mono Ioi_subset_Ici_self
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [slope_def_module]
  simp only [Dynamics.Semigroup.koopmanOp_apply, hs.map_zero hx, sub_zero, Complex.real_smul,
    Complex.ofReal_inv, div_eq_inv_mul]

/-- Infinitesimal-generator Koopman eigenfunction on `X` with eigenvalue `lam : ℂ`:
`φ` is `C¹` on `X` and `(Dφ(x))(f(x)) = lam * φ(x)` for all `x ∈ X`. -/
def IsKoopmanGenEigenfunction (f : E → E) (X : Set E) (lam : ℂ) (φ : E → ℂ) : Prop :=
  ContDiffOn ℝ 1 φ X ∧ ∀ x ∈ X, koopmanGenerator f φ x = lam * φ x

/-- Definitional expansion of `KoopmanPathIntegral.IsKoopmanGenEigenfunction`. -/
lemma isKoopmanGenEigenfunction_def (f : E → E) (X : Set E) (lam : ℂ) (φ : E → ℂ) :
    IsKoopmanGenEigenfunction f X lam φ =
      (ContDiffOn ℝ 1 φ X ∧ ∀ x ∈ X, koopmanGenerator f φ x = lam * φ x) := rfl

/-- Characterization of `KoopmanPathIntegral.IsKoopmanGenEigenfunction`. -/
@[simp, grind =]
lemma isKoopmanGenEigenfunction_iff {f : E → E} {X : Set E} {lam : ℂ} {φ : E → ℂ} :
    IsKoopmanGenEigenfunction f X lam φ ↔
      ContDiffOn ℝ 1 φ X ∧ ∀ x ∈ X, koopmanGenerator f φ x = lam * φ x := Iff.rfl

private lemma hasDerivAt_complex_exp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h0 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
    simpa only [mul_one] using h0.const_mul c
  simpa only [mul_comm (Complex.exp (c * (t : ℂ))) c] using h1.cexp

/-- **Equivalence of semigroup and generator Koopman eigenfunctions.** For a forward flow `s` of
`f` on an open set `X` and a `C¹` observable `φ : E → ℂ` on `X`, `φ` satisfies
`φ (s t x) = exp (lam * t) * φ x` for all `x ∈ X, t ≥ 0` if and only if
`𝒦_f φ x = lam * φ x` for all `x ∈ X`. -/
theorem isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction {f : E → E} {X : Set E}
    (hX : IsOpen X) {s : ℝ → E → E} (hs : IsForwardFlowOf f X s) {lam : ℂ} {φ : E → ℂ}
    (hφ : ContDiffOn ℝ 1 φ X) :
    IsKoopmanEigenfunction s X lam φ ↔ IsKoopmanGenEigenfunction f X lam φ := by
  constructor
  · intro heig
    refine ⟨hφ, fun x hx ↦ ?_⟩
    have hdiff : DifferentiableAt ℝ φ x :=
      (hφ.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds hx)
    have h1 := hasDerivWithinAt_koopmanOp_zero hs hx hdiff
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * φ x)
        (lam * φ x) (Ici 0) 0 := by
      have hexp := (hasDerivAt_complex_exp_mul lam 0).mul_const (φ x)
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
        hexp.hasDerivWithinAt (s := Ici 0)
    have h2' : HasDerivWithinAt (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp s t φ x)
        (lam * φ x) (Ici 0) 0 :=
      h2.congr (fun t ht ↦ heig x hx t ht) (heig x hx 0 le_rfl)
    exact (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (h2'.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  · intro hgen x hx t ht
    let g : ℝ → ℂ := fun τ ↦ Complex.exp (-lam * (τ : ℂ)) * φ (s τ x)
    have hg_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) τ := by
      intro τ hτ
      have hst : s τ x ∈ X := hs.mapsTo hx hτ
      have hφ_diff : DifferentiableAt ℝ φ (s τ x) :=
        (hφ.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds hst)
      have hφs : HasDerivWithinAt (fun u ↦ φ (s u x)) (koopmanGenerator f φ (s τ x)) (Ici 0) τ :=
        hφ_diff.hasFDerivAt.comp_hasDerivWithinAt τ (hs.hasDerivWithinAt hx hτ)
      have hexp : HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
          (-lam * Complex.exp (-lam * (τ : ℂ))) (Ici 0) τ :=
        (hasDerivAt_complex_exp_mul (-lam) τ).hasDerivWithinAt
      have hmul := hexp.mul hφs
      refine hmul.congr_deriv ?_
      rw [hgen.2 (s τ x) hst]
      ring
    have hconst : g t = g 0 :=
      (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ by
          have := (hg_deriv τ hτ).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Ici (0 : ℝ) τ hτ)
          simpa using this)
        ht le_rfl
    have hconst' : Complex.exp (-lam * (t : ℂ)) * φ (s t x) = φ x := by
      simpa only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hs.map_zero hx]
        using hconst
    calc φ (s t x) = Complex.exp (lam * (t : ℂ)) * (Complex.exp (-lam * (t : ℂ)) * φ (s t x)) := by
          rw [← mul_assoc, ← Complex.exp_add]
          have : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
      _ = Complex.exp (lam * (t : ℂ)) * φ x := by rw [hconst']

/-- Time reversal negates the eigenvalue of a `C¹` generator eigenfunction:
`𝒦_f φ = lam • φ` implies `𝒦_{-f} φ = (-lam) • φ`. -/
theorem IsKoopmanGenEigenfunction.neg {f : E → E} {X : Set E} {lam : ℂ} {φ : E → ℂ}
    (hφ : IsKoopmanGenEigenfunction f X lam φ) :
    IsKoopmanGenEigenfunction (-f) X (-lam) φ := by
  refine ⟨hφ.1, fun x hx ↦ ?_⟩
  rw [koopmanGenerator_apply, Pi.neg_apply, map_neg, ← koopmanGenerator_apply, hφ.2 x hx, neg_mul]

end KoopmanDefinitions

/-! ### 3. Principal Eigenfunction Decomposition and Spectral Abscissa -/

section PrincipalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-linear continuous functional `w : E →L[ℝ] ℂ` is a **left eigenvector** of
`A : E →L[ℝ] E` with eigenvalue `lam : ℂ` if `w (A x) = lam * w x` for all `x : E`
(corresponding to `w_λᵀ A = λ w_λᵀ`). -/
def IsLeftEigenvector (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ) : Prop :=
  ∀ x : E, w (A x) = lam * w x

/-- Definitional expansion of `KoopmanPathIntegral.IsLeftEigenvector`. -/
lemma isLeftEigenvector_def (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ) :
    IsLeftEigenvector A lam w = (∀ x : E, w (A x) = lam * w x) := rfl

/-- Characterization of `KoopmanPathIntegral.IsLeftEigenvector`. -/
@[simp, grind =]
lemma isLeftEigenvector_iff {A : E →L[ℝ] E} {lam : ℂ} {w : E →L[ℝ] ℂ} :
    IsLeftEigenvector A lam w ↔ ∀ x : E, w (A x) = lam * w x := Iff.rfl

/-- Negating `A` negates the eigenvalue of a left eigenvector `w`. -/
lemma IsLeftEigenvector.neg {A : E →L[ℝ] E} {lam : ℂ} {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) : IsLeftEigenvector (-A) (-lam) w := fun x ↦ by
  simp only [neg_apply, map_neg, hw x, neg_mul]

/-- Matrix-to-functional bridge: a complex row vector `w` satisfying `w ᵥ* A = lam • w` induces a
continuous `ℝ`-linear functional `x ↦ ∑ i, w i * (x i : ℂ)` satisfying `IsLeftEigenvector` for
`(Matrix.mulVecLin A).toContinuousLinearMap`. -/
noncomputable def matrixLeftEigenvectorCLM {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (ι → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : ι, w i * (x i : ℂ)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }

/-- Pointwise evaluation of `KoopmanPathIntegral.matrixLeftEigenvectorCLM`. -/
@[simp, grind =]
lemma matrixLeftEigenvectorCLM_apply {ι : Type*} [Fintype ι] (w : ι → ℂ) (x : ι → ℝ) :
    matrixLeftEigenvectorCLM w x = ∑ i : ι, w i * (x i : ℂ) := rfl

/-- If `w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w`, then `matrixLeftEigenvectorCLM w` is a left
eigenvector of `(Matrix.mulVecLin A).toContinuousLinearMap` with eigenvalue `lam`. -/
theorem isLeftEigenvector_matrixLeftEigenvectorCLM {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {lam : ℂ} {w : ι → ℂ}
    (hw : w ᵥ* A.map (algebraMap ℝ ℂ) = lam • w) :
    IsLeftEigenvector (Matrix.mulVecLin A).toContinuousLinearMap lam
      (matrixLeftEigenvectorCLM w) := by
  intro x
  simp only [matrixLeftEigenvectorCLM_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  calc ∑ i : ι, w i * ∑ j : ι, (A i j : ℂ) * (x j : ℂ)
      = ∑ i : ι, ∑ j : ι, w i * (A i j : ℂ) * (x j : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : ι, (∑ i : ι, w i * (A i j : ℂ)) * (x j : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ = ∑ j : ι, (lam * w j) * (x j : ℂ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congrFun hw j
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
          Pi.smul_apply, smul_eq_mul] at hj
        rw [hj]
    _ = lam * ∑ j : ι, w j * (x j : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- A function `h : E → ℂ` is **purely nonlinear** at the origin if `h 0 = 0` and its Fréchet
derivative at `0` vanishes (`HasFDerivAt h (0 : E →L[ℝ] ℂ) 0`). -/
def IsPurelyNonlinear (h : E → ℂ) : Prop :=
  h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] ℂ) 0

/-- Definitional expansion of `KoopmanPathIntegral.IsPurelyNonlinear`. -/
lemma isPurelyNonlinear_def (h : E → ℂ) :
    IsPurelyNonlinear h = (h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] ℂ) 0) := rfl

/-- Characterization of `KoopmanPathIntegral.IsPurelyNonlinear`. -/
@[simp, grind =]
lemma isPurelyNonlinear_iff {h : E → ℂ} :
    IsPurelyNonlinear h ↔ h 0 = 0 ∧ HasFDerivAt h (0 : E →L[ℝ] ℂ) 0 := Iff.rfl

/-- The first-order linear PDE satisfied by the nonlinear part `h` of a principal Koopman
eigenfunction: `(Dh(x))(f(x)) - lam * h(x) + w (f_n(x)) = 0` for all `x ∈ X`. -/
def IsPrincipalPDE (f : E → E) (X : Set E) (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ)
    (h : E → ℂ) : Prop :=
  ∀ x ∈ X, fderiv ℝ h x (f x) - lam * h x + w (nonlinearPart f A x) = 0

/-- Definitional expansion of `KoopmanPathIntegral.IsPrincipalPDE`. -/
lemma isPrincipalPDE_def (f : E → E) (X : Set E) (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ)
    (h : E → ℂ) :
    IsPrincipalPDE f X A lam w h =
      (∀ x ∈ X, fderiv ℝ h x (f x) - lam * h x + w (nonlinearPart f A x) = 0) := rfl

/-- Characterization of `KoopmanPathIntegral.IsPrincipalPDE`. -/
@[simp, grind =]
lemma isPrincipalPDE_iff {f : E → E} {X : Set E} {A : E →L[ℝ] E} {lam : ℂ} {w : E →L[ℝ] ℂ}
    {h : E → ℂ} :
    IsPrincipalPDE f X A lam w h ↔
      ∀ x ∈ X, fderiv ℝ h x (f x) - lam * h x + w (nonlinearPart f A x) = 0 := Iff.rfl

/-- Evaluating the principal PDE at an equilibrium `0 ∈ X` with `f 0 = 0` and `lam ≠ 0`
automatically forces `h 0 = 0`. -/
theorem IsPrincipalPDE.map_zero_eq_zero {f : E → E} {X : Set E} {A : E →L[ℝ] E} {lam : ℂ}
    {w : E →L[ℝ] ℂ} {h : E → ℂ} (hpde : IsPrincipalPDE f X A lam w h) (h0X : 0 ∈ X)
    (hf0 : f 0 = 0) (hlam : lam ≠ 0) : h 0 = 0 := by
  have h0 := hpde 0 h0X
  rw [hf0, nonlinearPart_zero hf0 A, map_zero, map_zero, zero_sub, add_zero, neg_eq_zero,
    mul_eq_zero] at h0
  exact h0.resolve_left hlam

/-- Time-reversal invariance of the principal PDE: if `h` solves the principal PDE for
`(f, A, lam, w)`, then `h` solves the principal PDE for `(-f, -A, -lam, w)`. -/
theorem IsPrincipalPDE.neg {f : E → E} {X : Set E} {A : E →L[ℝ] E} {lam : ℂ} {w : E →L[ℝ] ℂ}
    {h : E → ℂ} (hpde : IsPrincipalPDE f X A lam w h) :
    IsPrincipalPDE (-f) X (-A) (-lam) w h := by
  intro x hx
  have h0 := hpde x hx
  have hnl : nonlinearPart (-f) (-A) x = -(nonlinearPart f A x) := by
    simp only [nonlinearPart_apply, Pi.neg_apply, neg_apply]
    abel
  rw [hnl, Pi.neg_apply, map_neg, map_neg]
  linear_combination -h0

/-- **Linear/nonlinear decomposition of principal Koopman eigenfunctions**: for a `C¹` function `h`
on an open set `X ∋ 0` with `f 0 = 0`, `HasFDerivAt f A 0`, and `HasFDerivAt h (0 : E →L[ℝ] ℂ) 0`,
the sum `φ(x) = w(x) + h(x)` is a Koopman generator eigenfunction with eigenvalue `lam` on `X` if
and only if `w` is a left eigenvector of `A` with eigenvalue `lam` and `h` satisfies the linear PDE
`(Dh(x))(f(x)) - lam * h(x) + w(f_n(x)) = 0` on `X`. -/
theorem isKoopmanGenEigenfunction_add_iff {f : E → E} {X : Set E} (hX : IsOpen X) (h0X : 0 ∈ X)
    {A : E →L[ℝ] E} (hf0 : f 0 = 0) (hfA : HasFDerivAt f A 0) {lam : ℂ} {w : E →L[ℝ] ℂ}
    {h : E → ℂ} (hh : ContDiffOn ℝ 1 h X) (hh0 : HasFDerivAt h (0 : E →L[ℝ] ℂ) 0) :
    IsKoopmanGenEigenfunction f X lam (fun x ↦ w x + h x) ↔
      IsLeftEigenvector A lam w ∧ IsPrincipalPDE f X A lam w h := by
  have hsum_cd : ContDiffOn ℝ 1 (fun x ↦ w x + h x) X := w.contDiff.contDiffOn.add hh
  have hfderiv_add : ∀ x ∈ X,
      fderiv ℝ (fun y ↦ w y + h y) x = w + fderiv ℝ h x := fun x hx ↦ by
    have hh_diff : DifferentiableAt ℝ h x :=
      (hh.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds hx)
    exact (w.hasFDerivAt.add hh_diff.hasFDerivAt).fderiv
  constructor
  · intro hgen
    have heq : ∀ x ∈ X, w (f x) + fderiv ℝ h x (f x) = lam * (w x + h x) := fun x hx ↦ by
      have h1 := hgen.2 x hx
      rw [koopmanGenerator_apply, hfderiv_add x hx, add_apply] at h1
      exact h1
    have hw : IsLeftEigenvector A lam w := by
      intro v
      have hray_mem : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ X :=
        ((continuous_id.smul continuous_const).tendsto 0).eventually
          (by simpa using hX.mem_nhds h0X)
      have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hf_ray : HasDerivAt (fun t : ℝ ↦ f (t • v)) (A v) 0 := by
        have hfA' : HasFDerivAt f A ((0 : ℝ) • v) := by simpa only [zero_smul] using hfA
        simpa only [Function.comp_def] using hfA'.comp_hasDerivAt 0 hsmul
      have hwf : HasDerivAt (fun t : ℝ ↦ w (f (t • v))) (w (A v)) 0 := by
        simpa only [Function.comp_def] using w.hasFDerivAt.comp_hasDerivAt 0 hf_ray
      have hrem : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (t • v) (f (t • v))) 0 0 := by
        have hfd_cont : ContinuousAt (fun t : ℝ ↦ fderiv ℝ h (t • v)) 0 := by
          have h1 : ContinuousAt (fderiv ℝ h) ((0 : ℝ) • v) := by
            simpa only [zero_smul] using
              (hh.continuousOn_fderiv_of_isOpen hX le_rfl).continuousAt (hX.mem_nhds h0X)
          have h2 : ContinuousAt (fun t : ℝ ↦ t • v) 0 :=
            (continuous_id.smul continuous_const).continuousAt
          exact ContinuousAt.comp h1 h2
        have hfd0 : fderiv ℝ h 0 = 0 := hh0.fderiv
        rw [hasDerivAt_iff_isLittleO]
        simp only [zero_smul, hfd0, zero_apply, sub_zero, smul_zero]
        have hO : (fun t : ℝ ↦ ‖f (t • v)‖) =O[𝓝 0] (fun t : ℝ ↦ t) := by
          have := hf_ray.differentiableAt.isBigO_sub.norm_left
          simpa only [zero_smul, hf0, sub_zero] using this
        have ho : (fun t : ℝ ↦ ‖fderiv ℝ h (t • v)‖) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
          rw [Asymptotics.isLittleO_one_iff]
          simpa only [zero_smul, hfd0, norm_zero] using hfd_cont.tendsto.norm
        have hprod := ho.mul_isBigO hO
        refine Asymptotics.IsLittleO.of_norm_left ?_
        refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO
          (by simpa only [one_mul] using hprod)
        filter_upwards with t
        simpa only [one_mul, Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
          ContinuousLinearMap.le_opNorm (fderiv ℝ h (t • v)) (f (t • v))
      have hlhs : HasDerivAt (fun t : ℝ ↦ w (f (t • v)) + fderiv ℝ h (t • v) (f (t • v)))
          (w (A v)) 0 := by
        simpa only [Pi.add_def, add_zero] using HasDerivAt.add hwf hrem
      have hrhs : HasDerivAt (fun t : ℝ ↦ lam * (w (t • v) + h (t • v))) (lam * w v) 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ w (t • v)) (w v) 0 := by
          simpa only [Function.comp_def] using w.hasFDerivAt.comp_hasDerivAt 0 hsmul
        have h3 : HasDerivAt (fun t : ℝ ↦ h (t • v)) 0 0 := by
          have hh0' : HasFDerivAt h (0 : E →L[ℝ] ℂ) ((0 : ℝ) • v) := by
            simpa only [zero_smul] using hh0
          simpa only [Function.comp_def, zero_apply] using hh0'.comp_hasDerivAt 0 hsmul
        have h23 : HasDerivAt (fun t : ℝ ↦ w (t • v) + h (t • v)) (w v) 0 := by
          simpa only [Pi.add_def, add_zero] using HasDerivAt.add h2 h3
        exact HasDerivAt.const_mul lam h23
      have hlhs' : HasDerivAt (fun t : ℝ ↦ lam * (w (t • v) + h (t • v))) (w (A v)) 0 :=
        hlhs.congr_of_eventuallyEq (hray_mem.mono fun t ht ↦ (heq (t • v) ht).symm)
      exact hlhs'.unique hrhs
    refine ⟨hw, fun x hx ↦ ?_⟩
    have h1 := heq x hx
    have hnl : w (nonlinearPart f A x) = w (f x) - lam * w x := by
      rw [nonlinearPart_apply, map_sub, hw x]
    rw [hnl]
    linear_combination h1
  · rintro ⟨hw, hpde⟩
    refine ⟨hsum_cd, fun x hx ↦ ?_⟩
    rw [koopmanGenerator_apply, hfderiv_add x hx, add_apply]
    have h1 := hpde x hx
    have hnl : w (nonlinearPart f A x) = w (f x) - lam * w x := by
      rw [nonlinearPart_apply, map_sub, hw x]
    rw [hnl] at h1
    linear_combination h1

end PrincipalDecomposition

/-! ### 4. Spectral Abscissa and Anti-Stability -/

section SpectralAbscissa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded operator `A : E →L[ℝ] E` is **anti-stable** if every complex root of its
characteristic polynomial has strictly positive real part. -/
def IsAntiStable (A : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → 0 < z.re

/-- Definitional expansion of `KoopmanPathIntegral.IsAntiStable`. -/
lemma isAntiStable_def (A : E →L[ℝ] E) :
    IsAntiStable A = (∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → 0 < z.re) := rfl

/-- Characterization of `KoopmanPathIntegral.IsAntiStable`. -/
@[simp, grind =]
lemma isAntiStable_iff {A : E →L[ℝ] E} :
    IsAntiStable A ↔ ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → 0 < z.re := Iff.rfl

private lemma aeval_charpoly_neg_iff (A : E →L[ℝ] E) (z : ℂ) :
    aeval z ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ↔
      aeval (-z) (A : E →ₗ[ℝ] E).charpoly = 0 := by
  have hneg : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) = -(A : E →ₗ[ℝ] E) := rfl
  rw [hneg]
  let b := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  have hcpA : (A : E →ₗ[ℝ] E).charpoly = M.charpoly :=
    (LinearMap.charpoly_toMatrix (A : E →ₗ[ℝ] E) b).symm
  have hcpNeg : (-(A : E →ₗ[ℝ] E)).charpoly = (-M).charpoly := by
    have : LinearMap.toMatrix b b (-(A : E →ₗ[ℝ] E)) = -M := map_neg _ _
    rw [← this, LinearMap.charpoly_toMatrix]
  rw [hcpA, hcpNeg]
  have heval : ∀ (N : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) (w : ℂ),
      aeval w N.charpoly = (N.map (algebraMap ℝ ℂ)).charpoly.eval w := fun N w ↦ by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [heval (-M) z, heval M (-z), Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin (Module.finrank ℝ E)) z - (-M).map (algebraMap ℝ ℂ) =
      -(Matrix.scalar (Fin (Module.finrank ℝ E)) (-z) - M.map (algebraMap ℝ ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply, map_neg, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hmat, Matrix.det_neg, mul_eq_zero]
  have hpow : (-1 : ℂ) ^ Fintype.card (Fin (Module.finrank ℝ E)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  exact ⟨fun h ↦ h.resolve_left hpow, fun h ↦ Or.inr h⟩

/-- An operator `A` is anti-stable if and only if `-A` is Hurwitz stable. -/
theorem isAntiStable_iff_neg_isHurwitzStable (A : E →L[ℝ] E) :
    IsAntiStable A ↔ (-A).IsHurwitzStable := by
  rw [isAntiStable_iff, ContinuousLinearMap.isHurwitzStable_iff]
  constructor
  · intro h z hz
    have h1 := h (-z) ((aeval_charpoly_neg_iff A z).mp hz)
    simpa only [Complex.neg_re, Left.neg_pos_iff] using h1
  · intro h z hz
    have h1 := h (-z) ((aeval_charpoly_neg_iff A (-z)).mpr (by simpa using hz))
    simpa only [Complex.neg_re, Left.neg_neg_iff] using h1

/-- An eigenvalue `lam_max : ℂ` of `A` has **maximal real part** (i.e. lies closest to the
imaginary axis when `A` is Hurwitz stable) if it is a root of the characteristic polynomial of `A`
and `z.re ≤ lam_max.re` for every complex root `z` of `A.charpoly`. -/
def IsMaxRealPartEigenvalue (A : E →L[ℝ] E) (lam_max : ℂ) : Prop :=
  aeval lam_max (A : E →ₗ[ℝ] E).charpoly = 0 ∧
    ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ lam_max.re

/-- Definitional expansion of `KoopmanPathIntegral.IsMaxRealPartEigenvalue`. -/
lemma isMaxRealPartEigenvalue_def (A : E →L[ℝ] E) (lam_max : ℂ) :
    IsMaxRealPartEigenvalue A lam_max =
      (aeval lam_max (A : E →ₗ[ℝ] E).charpoly = 0 ∧
        ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ lam_max.re) := rfl

/-- Characterization of `KoopmanPathIntegral.IsMaxRealPartEigenvalue`. -/
@[simp, grind =]
lemma isMaxRealPartEigenvalue_iff {A : E →L[ℝ] E} {lam_max : ℂ} :
    IsMaxRealPartEigenvalue A lam_max ↔
      aeval lam_max (A : E →ₗ[ℝ] E).charpoly = 0 ∧
        ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ lam_max.re := Iff.rfl

/-- An eigenvalue `lam_min : ℂ` of `A` has **minimal real part** (i.e. lies closest to the
imaginary axis when `A` is anti-stable) if it is a root of `A.charpoly` and
`lam_min.re ≤ z.re` for every complex root `z` of `A.charpoly`. -/
def IsMinRealPartEigenvalue (A : E →L[ℝ] E) (lam_min : ℂ) : Prop :=
  aeval lam_min (A : E →ₗ[ℝ] E).charpoly = 0 ∧
    ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → lam_min.re ≤ z.re

/-- Definitional expansion of `KoopmanPathIntegral.IsMinRealPartEigenvalue`. -/
lemma isMinRealPartEigenvalue_def (A : E →L[ℝ] E) (lam_min : ℂ) :
    IsMinRealPartEigenvalue A lam_min =
      (aeval lam_min (A : E →ₗ[ℝ] E).charpoly = 0 ∧
        ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → lam_min.re ≤ z.re) := rfl

/-- Characterization of `KoopmanPathIntegral.IsMinRealPartEigenvalue`. -/
@[simp, grind =]
lemma isMinRealPartEigenvalue_iff {A : E →L[ℝ] E} {lam_min : ℂ} :
    IsMinRealPartEigenvalue A lam_min ↔
      aeval lam_min (A : E →ₗ[ℝ] E).charpoly = 0 ∧
        ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → lam_min.re ≤ z.re := Iff.rfl

/-- Negation exchanges minimal-real-part eigenvalues of `A` with maximal-real-part eigenvalues of
`-A`. -/
theorem isMinRealPartEigenvalue_iff_neg_isMaxRealPartEigenvalue (A : E →L[ℝ] E) (lam_min : ℂ) :
    IsMinRealPartEigenvalue A lam_min ↔ IsMaxRealPartEigenvalue (-A) (-lam_min) := by
  rw [isMinRealPartEigenvalue_iff, isMaxRealPartEigenvalue_iff]
  constructor
  · rintro ⟨hroot, hle⟩
    refine ⟨(aeval_charpoly_neg_iff A (-lam_min)).mpr (by simpa using hroot), fun z hz ↦ ?_⟩
    have h1 := hle (-z) ((aeval_charpoly_neg_iff A z).mp hz)
    simp only [Complex.neg_re] at h1 ⊢
    linarith
  · rintro ⟨hroot, hle⟩
    refine ⟨by simpa using (aeval_charpoly_neg_iff A (-lam_min)).mp hroot, fun z hz ↦ ?_⟩
    have h1 := hle (-z) ((aeval_charpoly_neg_iff A (-z)).mpr (by simpa using hz))
    simp only [Complex.neg_re] at h1 ⊢
    linarith

/-- Every operator on a nontrivial finite-dimensional real space has a maximal-real-part
eigenvalue. -/
theorem exists_isMaxRealPartEigenvalue [Nontrivial E] (A : E →L[ℝ] E) :
    ∃ lam_max : ℂ, IsMaxRealPartEigenvalue A lam_max := by
  let p : ℂ[X] := (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)
  have hmonic : p.Monic := (LinearMap.charpoly_monic _).map (algebraMap ℝ ℂ)
  have hdeg : 0 < p.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      LinearMap.charpoly_natDegree]
    exact Module.finrank_pos
  have hne : p.roots.toFinset.Nonempty := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
      exact_mod_cast hdeg.ne')
    exact ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmonic.ne_zero).mpr hz)⟩
  obtain ⟨lam_max, hmem, hmax⟩ := p.roots.toFinset.exists_max_image (fun z : ℂ ↦ z.re) hne
  refine ⟨lam_max, ?_, fun z hz ↦ ?_⟩
  · rw [← Polynomial.eval_map_algebraMap]
    exact (Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
  · refine hmax z (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmonic.ne_zero).mpr ?_))
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hz

end SpectralAbscissa

end Papers.arxiv_2307_06805.KoopmanPathIntegral

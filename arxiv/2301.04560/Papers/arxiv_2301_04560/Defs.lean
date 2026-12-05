module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joar Axås, George Haller, "Model reduction
   for nonlinearizable dynamics via delay-embedded spectral submanifolds", arXiv:2301.04560
   (v1), https://arxiv.org/abs/2301.04560. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.SubmanifoldChart
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Core Definitions for Delay-Embedded Spectral Submanifolds (`arXiv:2301.04560v1`)

This module defines the foundational mathematical objects and predicates from Joar Axås and
George Haller, *Model reduction for nonlinearizable dynamics via delay-embedded spectral
submanifolds* (`arXiv:2301.04560v1`):

1. **Complexification on Euclidean coordinate spaces**: `realToComplex`, `realToComplexCLM`,
   `complexifyFunctional`, `complexifyLin`, and `complexifySubmodule` for passing between real
   tangent spaces in `Fin m → ℝ` and complex spectral/Vandermonde subspaces in `Fin m → ℂ`.
2. **Autonomous dynamical systems with quadratic nonlinearities**: `IsQuadraticRemainder`
   (`g(0) = 0` and `g(x) = O(‖x‖²)`) and `IsAutonomousSystemVectorField`
   (`v(x) = A x + g(x)`), together with Fréchet-derivative linearization at the origin.
3. **Delay sampling maps, Vandermonde matrices, and Khatri–Rao mode-shape products**:
   `delaySamplingMap`, `multiDelaySamplingMap`, `delayFixedPoint`, `delayVandermonde`,
   `khatriRao`, `modalObsJacobian`, `IsGenericScalarObservable`, and
   `IsGenericMultiObservable`.
4. **Fast data-driven SSM reduction (`fastSSM`) constructions**: `projReducedCoords`,
   `MonomialExponent`, `monomialVector`, `polyLiftMap`, `normalFormConjugacyResidual`,
   `normalizeMatrixCols`, and `delayOrthogonalityCost`.

## Main declarations

* `Papers.arxiv_2301_04560.realToComplex`, `Papers.arxiv_2301_04560.complexifyFunctional`,
  `Papers.arxiv_2301_04560.complexifyLin`, `Papers.arxiv_2301_04560.complexifySubmodule`:
  canonical real-to-complex coordinate, functional, linear-map, and subspace complexifications.
* `Papers.arxiv_2301_04560.IsQuadraticRemainder`,
  `Papers.arxiv_2301_04560.IsAutonomousSystemVectorField`: autonomous vector fields near an
  equilibrium at the origin.
* `Papers.arxiv_2301_04560.delaySamplingMap`,
  `Papers.arxiv_2301_04560.multiDelaySamplingMap`,
  `Papers.arxiv_2301_04560.delayFixedPoint`, `Papers.arxiv_2301_04560.delayVandermonde`,
  `Papers.arxiv_2301_04560.khatriRao`, `Papers.arxiv_2301_04560.modalObsJacobian`,
  `Papers.arxiv_2301_04560.IsGenericScalarObservable`,
  `Papers.arxiv_2301_04560.IsGenericMultiObservable`: delay-embedding maps, Vandermonde and
  Khatri–Rao matrices, and genericity predicates.
* `Papers.arxiv_2301_04560.projReducedCoords`, `Papers.arxiv_2301_04560.monomialVector`,
  `Papers.arxiv_2301_04560.polyLiftMap`,
  `Papers.arxiv_2301_04560.normalFormConjugacyResidual`,
  `Papers.arxiv_2301_04560.delayOrthogonalityCost`: fastSSM projection, polynomial
  parameterization, normal form conjugacy residual, and delay-parameter orthogonality cost.

## Source correspondence

* `delaypaper.tex`:
  - Section 2.1, Eq. (1):
    `IsQuadraticRemainder`, `IsAutonomousSystemVectorField`.
  - Section 2.2, Eqs. (2)–(8):
    `projReducedCoords`, `MonomialExponent`, `monomialVector`, `polyLiftMap`,
    `normalFormConjugacyResidual`.
  - Section 3.1, Eqs. (9)–(15) and Remark 1:
    `delaySamplingMap`, `delayFixedPoint`, `delayVandermonde`, `multiDelaySamplingMap`,
    `khatriRao`, `modalObsJacobian`, `IsGenericScalarObservable`, `IsGenericMultiObservable`.
  - Section 3.2, Eqs. (18)–(19):
    `khatriRao`, `normalizeMatrixCols`, `delayOrthogonalityCost`.

See `README.md#formalization-notes` for formal counterexamples and adjustments regarding
distinct delay multipliers vs. distinct eigenvalues (Theorem 1), Eq. (18) block indexing,
Appendix A.1 typos, and complex Gram transposition in Eq. (19).
-/

public section

namespace Papers.arxiv_2301_04560

open Asymptotics Filter Matrix Topology
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Coordinate Complexification Helpers -/

section Complexification

/-- Canonical `ℝ`-linear embedding of `Fin m → ℝ` into `Fin m → ℂ`. -/
def realToComplex (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun x i := (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Definitional unfolding of `realToComplex`. -/
lemma realToComplex_def (m : ℕ) :
    (realToComplex m : (Fin m → ℝ) → (Fin m → ℂ)) = fun x i ↦ (x i : ℂ) := by
  rfl

/-- Componentwise evaluation of `realToComplex`. -/
@[simp, grind =]
lemma realToComplex_apply (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    realToComplex m x i = (x i : ℂ) := by
  rfl

/-- Injectivity of `realToComplex`. -/
lemma realToComplex_injective (m : ℕ) : Function.Injective (realToComplex m) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (congrFun h i)

/-- Continuous `ℝ`-linear embedding of `Fin m → ℝ` into `Fin m → ℂ`. -/
noncomputable def realToComplexCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℂ) :=
  (realToComplex m).toContinuousLinearMap

/-- Definitional unfolding of `realToComplexCLM`. -/
lemma realToComplexCLM_def (m : ℕ) :
    (realToComplexCLM m).toLinearMap = realToComplex m := by
  rfl

/-- Componentwise evaluation of `realToComplexCLM`. -/
@[simp, grind =]
lemma realToComplexCLM_apply (m : ℕ) (x : Fin m → ℝ) :
    realToComplexCLM m x = realToComplex m x := by
  rfl

/-- Complexification of an `ℝ`-linear functional `φ : (Fin m → ℝ) →ₗ[ℝ] ℝ` to a `ℂ`-linear
functional `(Fin m → ℂ) →ₗ[ℂ] ℂ`. -/
def complexifyFunctional {m : ℕ} (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) : (Fin m → ℂ) →ₗ[ℂ] ℂ where
  toFun z := (φ (fun i ↦ (z i).re) : ℂ) + Complex.I * (φ (fun i ↦ (z i).im) : ℂ)
  map_add' z w := by
    have hre : (fun i ↦ ((z + w) i).re) = (fun i ↦ (z i).re) + (fun i ↦ (w i).re) := by
      ext i; simp
    have him : (fun i ↦ ((z + w) i).im) = (fun i ↦ (z i).im) + (fun i ↦ (w i).im) := by
      ext i; simp
    rw [hre, him, map_add, map_add]
    push_cast
    ring
  map_smul' c z := by
    have hre : (fun i ↦ (c * z i).re) =
        c.re • (fun i ↦ (z i).re) - c.im • (fun i ↦ (z i).im) := by
      ext i; simp [Complex.mul_re, sub_eq_add_neg]
    have him : (fun i ↦ (c * z i).im) =
        c.re • (fun i ↦ (z i).im) + c.im • (fun i ↦ (z i).re) := by
      ext i; simp [Complex.mul_im]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hre, him, map_sub, map_add, map_smul]
    apply Complex.ext <;> simp

/-- Entrywise evaluation of `complexifyFunctional`. -/
@[simp, grind =]
lemma complexifyFunctional_apply {m : ℕ} (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (z : Fin m → ℂ) :
    complexifyFunctional φ z =
      (φ (fun i ↦ (z i).re) : ℂ) + Complex.I * (φ (fun i ↦ (z i).im) : ℂ) := by
  rfl

/-- Applying `complexifyFunctional φ` to an embedded real vector yields `(φ x : ℂ)`. -/
lemma complexifyFunctional_realToComplex {m : ℕ} (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (x : Fin m → ℝ) :
    complexifyFunctional φ (realToComplex m x) = (φ x : ℂ) := by
  rw [complexifyFunctional_apply]
  have hre : (fun i ↦ (realToComplex m x i).re) = x := by ext i; simp
  have him : (fun i ↦ (realToComplex m x i).im) = 0 := by ext i; simp
  rw [hre, him, map_zero]
  simp

/-- Complexification of an `ℝ`-linear map `L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)` to a `ℂ`-linear
map `(Fin m → ℂ) →ₗ[ℂ] (Fin p → ℂ)` defined by `z ↦ L(Re z) + i L(Im z)`. -/
def complexifyLin {m p : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin p → ℂ) where
  toFun z := realToComplex p (L (fun i ↦ (z i).re)) +
    Complex.I • realToComplex p (L (fun i ↦ (z i).im))
  map_add' z w := by
    ext j
    have hre : (fun i ↦ (z i + w i).re) = (fun i ↦ (z i).re) + (fun i ↦ (w i).re) := by
      ext i; simp
    have him : (fun i ↦ (z i + w i).im) = (fun i ↦ (z i).im) + (fun i ↦ (w i).im) := by
      ext i; simp
    simp only [Pi.add_apply, Pi.smul_apply, realToComplex_apply, smul_eq_mul, hre, him, map_add]
    ring
  map_smul' c z := by
    ext j
    have hre : (fun i ↦ (c * z i).re) =
        c.re • (fun i ↦ (z i).re) - c.im • (fun i ↦ (z i).im) := by
      ext i; simp [Complex.mul_re, sub_eq_add_neg]
    have him : (fun i ↦ (c * z i).im) =
        c.re • (fun i ↦ (z i).im) + c.im • (fun i ↦ (z i).re) := by
      ext i; simp [Complex.mul_im]
    simp only [Pi.smul_apply, Pi.add_apply, realToComplex_apply, smul_eq_mul, RingHom.id_apply,
      hre, him, map_sub, map_add, map_smul, Pi.sub_apply]
    apply Complex.ext <;> simp

/-- Entrywise evaluation of `complexifyLin`. -/
@[simp, grind =]
lemma complexifyLin_apply {m p : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (z : Fin m → ℂ) (j : Fin p) :
    complexifyLin L z j = (L (fun i ↦ (z i).re) j : ℂ) +
      Complex.I * (L (fun i ↦ (z i).im) j : ℂ) := by
  rfl

/-- Complexifying the identity map gives the identity map. -/
@[simp]
lemma complexifyLin_id (m : ℕ) :
    complexifyLin (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = LinearMap.id := by
  refine LinearMap.ext fun z ↦ funext fun j ↦ ?_
  rw [complexifyLin_apply, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
    mul_comm Complex.I, Complex.re_add_im]

/-- Complexification commutes with composition of `ℝ`-linear maps. -/
@[simp]
lemma complexifyLin_comp {m p q : ℕ} (L₁ : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (L₂ : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    complexifyLin (L₁.comp L₂) = (complexifyLin L₁).comp (complexifyLin L₂) := by
  refine LinearMap.ext fun z ↦ funext fun j ↦ ?_
  have hre : (fun i ↦ (complexifyLin L₂ z i).re) = L₂ (fun i ↦ (z i).re) := by
    ext i; simp
  have him : (fun i ↦ (complexifyLin L₂ z i).im) = L₂ (fun i ↦ (z i).im) := by
    ext i; simp
  rw [LinearMap.comp_apply, complexifyLin_apply, complexifyLin_apply, hre, him,
    LinearMap.comp_apply]
  rfl

/-- Applying `complexifyLin L` to an embedded real vector equals embedding `L x`. -/
@[simp]
lemma complexifyLin_realToComplex {m p : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (x : Fin m → ℝ) :
    complexifyLin L (realToComplex m x) = realToComplex p (L x) := by
  ext j
  rw [complexifyLin_apply]
  have hre : (fun i ↦ (realToComplex m x i).re) = x := by ext i; simp
  have him : (fun i ↦ (realToComplex m x i).im) = 0 := by ext i; simp
  rw [hre, him, map_zero]
  simp

/-- Complexification of a real matrix linear map `A.mulVecLin` is `(A.map (↑)).mulVecLin`. -/
@[simp]
lemma complexifyLin_mulVecLin {m p : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) :
    complexifyLin A.mulVecLin = (A.map (algebraMap ℝ ℂ)).mulVecLin := by
  refine LinearMap.ext fun z ↦ funext fun j ↦ ?_
  simp only [complexifyLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Complex.coe_algebraMap]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply Complex.ext <;> simp

/-- Complexifying a vector-valued linear map then projecting coordinate `l` equals
`complexifyFunctional` of the `l`-th coordinate functional. -/
lemma complexifyLin_apply_eq_complexifyFunctional {m q : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (l : Fin q) (z : Fin m → ℂ) :
    complexifyLin L z l = complexifyFunctional ((LinearMap.proj l).comp L) z := by
  rfl

/-- Complexification of a real linear subspace `W ≤ (Fin m → ℝ)` in `Fin m → ℂ`. -/
def complexifySubmodule {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) : Submodule ℂ (Fin m → ℂ) :=
  Submodule.span ℂ (realToComplex m '' (W : Set (Fin m → ℝ)))

/-- Definitional unfolding of `complexifySubmodule`. -/
lemma complexifySubmodule_def {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) :
    complexifySubmodule W = Submodule.span ℂ (realToComplex m '' (W : Set (Fin m → ℝ))) := by
  rfl

/-- Every vector in `W` embeds into `complexifySubmodule W`. -/
lemma realToComplex_mem_complexifySubmodule {m : ℕ} {W : Submodule ℝ (Fin m → ℝ)}
    {x : Fin m → ℝ} (hx : x ∈ W) :
    realToComplex m x ∈ complexifySubmodule W := by
  rw [complexifySubmodule_def]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- Complexification of a range `LinearMap.range L` equals `LinearMap.range (complexifyLin L)`. -/
theorem complexifySubmodule_range {m p : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    complexifySubmodule (LinearMap.range L) = LinearMap.range (complexifyLin L) := by
  refine le_antisymm ?_ ?_
  · rw [complexifySubmodule_def, Submodule.span_le]
    rintro y ⟨w, ⟨x, rfl⟩, rfl⟩
    exact ⟨realToComplex m x, complexifyLin_realToComplex L x⟩
  · rintro _ ⟨z, rfl⟩
    have hre : realToComplex p (L (fun i ↦ (z i).re)) ∈ complexifySubmodule (LinearMap.range L) :=
      realToComplex_mem_complexifySubmodule ⟨fun i ↦ (z i).re, rfl⟩
    have him : realToComplex p (L (fun i ↦ (z i).im)) ∈ complexifySubmodule (LinearMap.range L) :=
      realToComplex_mem_complexifySubmodule ⟨fun i ↦ (z i).im, rfl⟩
    have hsum : complexifyLin L z = realToComplex p (L (fun i ↦ (z i).re)) +
        Complex.I • realToComplex p (L (fun i ↦ (z i).im)) := by
      ext j; simp
    rw [hsum]
    exact Submodule.add_mem _ hre (Submodule.smul_mem _ Complex.I him)

end Complexification

/-! ### 2. Autonomous Systems and Quadratic Remainders -/

section AutonomousSystems

/-- A map `g : E → F` is a quadratic remainder at the origin (`g(0) = 0` and `g(x) = O(‖x‖²)`),
matching Eq. (1) of `arXiv:2301.04560v1`. -/
def IsQuadraticRemainder {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) : Prop :=
  g 0 = 0 ∧ g =O[𝓝 (0 : E)] (fun x ↦ ‖x‖ ^ 2)

/-- Definitional unfolding of `IsQuadraticRemainder`. -/
lemma isQuadraticRemainder_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) :
    IsQuadraticRemainder g = (g 0 = 0 ∧ g =O[𝓝 (0 : E)] (fun x ↦ ‖x‖ ^ 2)) := by
  rfl

/-- Characterization of `IsQuadraticRemainder`. -/
@[simp, grind =]
lemma isQuadraticRemainder_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} :
    IsQuadraticRemainder g ↔ g 0 = 0 ∧ g =O[𝓝 (0 : E)] (fun x ↦ ‖x‖ ^ 2) := by
  rfl

/-- A quadratic remainder at `0` has zero Fréchet derivative at `0`. -/
theorem IsQuadraticRemainder.hasFDerivAt_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {g : E → F}
    (hg : IsQuadraticRemainder g) :
    HasFDerivAt g (0 : E →L[ℝ] F) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun x' : E ↦ g (0 + x') - g 0 - (0 : E →L[ℝ] F) x') = g := by
    ext x'; simp [hg.1]
  rw [h1, Asymptotics.isLittleO_iff]
  obtain ⟨C, hC⟩ := hg.2.bound
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ C' := le_max_left C 1
  intro c hc
  have hball : ∀ᶠ x : E in 𝓝 (0 : E), ‖x‖ < c / C' :=
    Metric.eventually_nhds_iff.mpr ⟨c / C', div_pos hc hC'_pos, fun {y} hy ↦ by simpa using hy⟩
  filter_upwards [hC, hball] with x hx hx_lt
  have hnorm : ‖g x‖ ≤ C' * (‖x‖ * ‖x‖) := by
    calc ‖g x‖ ≤ C * ‖‖x‖ ^ 2‖ := hx
      _ = C * (‖x‖ * ‖x‖) := by rw [Real.norm_of_nonneg (sq_nonneg ‖x‖), sq]
      _ ≤ C' * (‖x‖ * ‖x‖) := mul_le_mul_of_nonneg_right hC_le (mul_self_nonneg ‖x‖)
  calc ‖g x‖ ≤ (C' * ‖x‖) * ‖x‖ := by rw [mul_assoc]; exact hnorm
    _ ≤ (C' * (c / C')) * ‖x‖ := by gcongr
    _ = c * ‖x‖ := by rw [mul_div_cancel₀ c hC'_pos.ne']

/-- Vector field predicate for the autonomous nonlinear dynamical system
`ẋ = A x + g(x)` with `g(x) = O(|x|²)` (Eq. (1)). -/
def IsAutonomousSystemVectorField {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ x, v x = A *ᵥ x + g x) ∧ IsQuadraticRemainder g

/-- Definitional unfolding of `IsAutonomousSystemVectorField`. -/
lemma isAutonomousSystemVectorField_def {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsAutonomousSystemVectorField v A g =
      ((∀ x, v x = A *ᵥ x + g x) ∧ IsQuadraticRemainder g) := by
  rfl

/-- Characterization of `IsAutonomousSystemVectorField`. -/
@[simp, grind =]
lemma isAutonomousSystemVectorField_iff {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsAutonomousSystemVectorField v A g ↔
      (∀ x, v x = A *ᵥ x + g x) ∧ IsQuadraticRemainder g := by
  rfl

/-- An autonomous vector field `v(x) = A x + g(x)` with quadratic remainder vanishes at `0`. -/
lemma IsAutonomousSystemVectorField.apply_zero {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : IsAutonomousSystemVectorField v A g) :
    v 0 = 0 := by
  rw [hv.1 0, Matrix.mulVec_zero, zero_add, hv.2.1]

/-- An autonomous vector field `v(x) = A x + g(x)` with quadratic remainder has Fréchet
derivative `A.mulVecLin` at `0`. -/
theorem IsAutonomousSystemVectorField.hasFDerivAt_zero {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : IsAutonomousSystemVectorField v A g) :
    HasFDerivAt v A.mulVecLin.toContinuousLinearMap 0 := by
  have hlin : HasFDerivAt (fun x : Fin n → ℝ ↦ A *ᵥ x) A.mulVecLin.toContinuousLinearMap 0 :=
    A.mulVecLin.toContinuousLinearMap.hasFDerivAt
  have hv_eq : v = fun x ↦ A *ᵥ x + g x := funext hv.1
  rw [hv_eq]
  simpa using hlin.add hv.2.hasFDerivAt_zero

end AutonomousSystems

/-! ### 3. Delay Sampling Maps, Vandermonde Matrices, and Khatri–Rao Products -/

section DelayEmbedding

/-- Delay sampling map `S : ℝⁿ → ℝᵖ` (Section 3.1) stacking `p` consecutive observations
`μ(Φ^{jτ}(x))` for `j = 0, ..., p - 1` at timelag `τ`. -/
def delaySamplingMap {n p : ℕ} (μ : (Fin n → ℝ) → ℝ)
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) : Fin p → ℝ :=
  fun j ↦ μ (Φ (((j : ℕ) : ℝ) * τ) x)

/-- Definitional unfolding of `delaySamplingMap`. -/
lemma delaySamplingMap_def {n p : ℕ} (μ : (Fin n → ℝ) → ℝ)
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) :
    delaySamplingMap (p := p) μ Φ τ = fun x (j : Fin p) ↦ μ (Φ (((j : ℕ) : ℝ) * τ) x) := by
  rfl

/-- Componentwise evaluation of `delaySamplingMap`. -/
@[simp, grind =]
lemma delaySamplingMap_apply {n p : ℕ} (μ : (Fin n → ℝ) → ℝ)
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) (j : Fin p) :
    delaySamplingMap (p := p) μ Φ τ x j = μ (Φ (((j : ℕ) : ℝ) * τ) x) := by
  rfl

/-- Diagonal fixed-point vector `q = (c, ..., c) ∈ ℝᵖ` in delay-embedded space. -/
def delayFixedPoint (p : ℕ) (c : ℝ) : Fin p → ℝ :=
  fun _ ↦ c

/-- Definitional unfolding of `delayFixedPoint`. -/
lemma delayFixedPoint_def (p : ℕ) (c : ℝ) :
    delayFixedPoint p c = fun _ ↦ c := by
  rfl

/-- Componentwise evaluation of `delayFixedPoint`. -/
@[simp, grind =]
lemma delayFixedPoint_apply (p : ℕ) (c : ℝ) (j : Fin p) :
    delayFixedPoint p c j = c := by
  rfl

/-- If `0` is fixed by `Φ`, then `delaySamplingMap μ Φ τ 0 = delayFixedPoint p (μ 0)`. -/
@[simp]
lemma delaySamplingMap_zero {n p : ℕ} (μ : (Fin n → ℝ) → ℝ)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hfix : ∀ t, Φ t 0 = 0) (τ : ℝ) :
    delaySamplingMap (p := p) μ Φ τ 0 = delayFixedPoint p (μ 0) := by
  ext j
  simp [hfix]

/-- Multidimensional delay sampling map `S : ℝⁿ → ℝ^{q×p}` (Theorem 3) stacking the
delay vectors of `q` observable components `μ_0, ..., μ_{q-1}`. -/
def multiDelaySamplingMap {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) : Fin q × Fin p → ℝ :=
  fun lj ↦ μ (Φ (((lj.2 : ℕ) : ℝ) * τ) x) lj.1

/-- Definitional unfolding of `multiDelaySamplingMap`. -/
lemma multiDelaySamplingMap_def {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) :
    multiDelaySamplingMap (p := p) μ Φ τ = fun x lj ↦ μ (Φ (((lj.2 : ℕ) : ℝ) * τ) x) lj.1 := by
  rfl

/-- Componentwise evaluation of `multiDelaySamplingMap`. -/
@[simp, grind =]
lemma multiDelaySamplingMap_apply {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) (l : Fin q) (j : Fin p) :
    multiDelaySamplingMap (p := p) μ Φ τ x (l, j) = μ (Φ (((j : ℕ) : ℝ) * τ) x) l := by
  rfl

/-- If `0` is fixed by `Φ`, then `multiDelaySamplingMap μ Φ τ 0` is constant in the lag index. -/
lemma multiDelaySamplingMap_zero {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hfix : ∀ t, Φ t 0 = 0) (τ : ℝ) (l : Fin q)
    (j : Fin p) :
    multiDelaySamplingMap (p := p) μ Φ τ 0 (l, j) = μ 0 l := by
  simp [hfix]

/-- Complex `p × d` delay Vandermonde matrix `V` with entries `V_{j, k} = (exp (λ_k τ))^j`
(Section 3.1). -/
noncomputable def delayVandermonde (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ) :
    Matrix (Fin p) (Fin d) ℂ :=
  Matrix.of fun j k ↦ (Complex.exp (lam k * (τ : ℂ))) ^ (j : ℕ)

/-- Definitional unfolding of `delayVandermonde`. -/
lemma delayVandermonde_def (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ) :
    delayVandermonde p lam τ =
      Matrix.of fun (j : Fin p) (k : Fin d) ↦ (Complex.exp (lam k * (τ : ℂ))) ^ (j : ℕ) := by
  rfl

/-- Entrywise evaluation of `delayVandermonde`. -/
@[simp, grind =]
lemma delayVandermonde_apply (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ) (j : Fin p) (k : Fin d) :
    delayVandermonde p lam τ j k = (Complex.exp (lam k * (τ : ℂ))) ^ (j : ℕ) := by
  rfl

/-- Exponential form `V_{j,k} = exp(λ_k j τ)` of `delayVandermonde`. -/
lemma delayVandermonde_apply_eq_exp (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (j : Fin p) (k : Fin d) :
    delayVandermonde p lam τ j k = Complex.exp (lam k * ((j : ℕ) : ℂ) * (τ : ℂ)) := by
  rw [delayVandermonde_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Columnwise Khatri–Rao product `E ⊙ V` of a `q × d` mode-shape matrix `E` and a `p × d`
matrix `V`, whose `((ℓ, j), k)` entry is `E ℓ k * V j k`. In block form, block `ℓ` equals
`V * Matrix.diagonal (E ℓ)`, matching Eq. (15) and correcting the block-index transposition in
Eq. (18). -/
def khatriRao {q p d : Type*} {R : Type*} [Mul R]
    (E : Matrix q d R) (V : Matrix p d R) : Matrix (q × p) d R :=
  Matrix.of fun lj k ↦ E lj.1 k * V lj.2 k

/-- Definitional unfolding of `khatriRao`. -/
lemma khatriRao_def {q p d R : Type*} [Mul R] (E : Matrix q d R) (V : Matrix p d R) :
    khatriRao E V = Matrix.of fun lj k ↦ E lj.1 k * V lj.2 k := by
  rfl

/-- Entrywise evaluation of `khatriRao`. -/
@[simp, grind =]
lemma khatriRao_apply {q p d R : Type*} [Mul R] (E : Matrix q d R) (V : Matrix p d R)
    (l : q) (j : p) (k : d) :
    khatriRao E V (l, j) k = E l k * V j k := by
  rfl

/-- Block `l` of `khatriRao E V` is `V * Matrix.diagonal (E l)`. -/
lemma khatriRao_block_eq_mul_diagonal {q p d R : Type*} [CommRing R]
    [Fintype d] [DecidableEq d] (E : Matrix q d R) (V : Matrix p d R) (l : q) (j : p) (k : d) :
    khatriRao E V (l, j) k = (V * Matrix.diagonal (E l)) j k := by
  simp [Matrix.mul_diagonal, mul_comm]

/-- Scalar observable genericity predicate (Remark 1): `μ` is differentiable at `0`
and its complexified differential at `0` evaluates nontrivially on every modal eigenvector `e k`. -/
def IsGenericScalarObservable {n d : ℕ} (μ : (Fin n → ℝ) → ℝ)
    (e : Fin d → (Fin n → ℂ)) : Prop :=
  DifferentiableAt ℝ μ 0 ∧
    ∀ k : Fin d, complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k) ≠ 0

/-- Definitional unfolding of `IsGenericScalarObservable`. -/
lemma isGenericScalarObservable_def {n d : ℕ} (μ : (Fin n → ℝ) → ℝ)
    (e : Fin d → (Fin n → ℂ)) :
    IsGenericScalarObservable μ e =
      (DifferentiableAt ℝ μ 0 ∧
        ∀ k : Fin d, complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k) ≠ 0) := by
  rfl

/-- Characterization of `IsGenericScalarObservable`. -/
@[simp, grind =]
lemma isGenericScalarObservable_iff {n d : ℕ} {μ : (Fin n → ℝ) → ℝ}
    {e : Fin d → (Fin n → ℂ)} :
    IsGenericScalarObservable μ e ↔
      DifferentiableAt ℝ μ 0 ∧
        ∀ k : Fin d, complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k) ≠ 0 := by
  rfl

/-- Modal observable sensitivity matrix `(J)_{l, k} = (Dμ(0) e_k)_l` (Theorem 3) for a
multidimensional observable `μ : (Fin n → ℝ) → (Fin q → ℝ)` and eigenvectors `e`. -/
noncomputable def modalObsJacobian {n d q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (e : Fin d → (Fin n → ℂ)) : Matrix (Fin q) (Fin d) ℂ :=
  Matrix.of fun l k ↦ complexifyLin (fderiv ℝ μ 0).toLinearMap (e k) l

/-- Definitional unfolding of `modalObsJacobian`. -/
lemma modalObsJacobian_def {n d q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (e : Fin d → (Fin n → ℂ)) :
    modalObsJacobian μ e =
      Matrix.of fun l k ↦ complexifyLin (fderiv ℝ μ 0).toLinearMap (e k) l := by
  rfl

/-- Entrywise evaluation of `modalObsJacobian`. -/
@[simp, grind =]
lemma modalObsJacobian_apply {n d q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (e : Fin d → (Fin n → ℂ)) (l : Fin q) (k : Fin d) :
    modalObsJacobian μ e l k = complexifyLin (fderiv ℝ μ 0).toLinearMap (e k) l := by
  rfl

/-- Multidimensional observable genericity predicate: `μ` is differentiable at `0` and every mode
`e k` has a nonzero component under `Dμ(0)`. -/
def IsGenericMultiObservable {n d q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (e : Fin d → (Fin n → ℂ)) : Prop :=
  DifferentiableAt ℝ μ 0 ∧ ∀ k : Fin d, ∃ l : Fin q, modalObsJacobian μ e l k ≠ 0

/-- Definitional unfolding of `IsGenericMultiObservable`. -/
lemma isGenericMultiObservable_def {n d q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (e : Fin d → (Fin n → ℂ)) :
    IsGenericMultiObservable μ e =
      (DifferentiableAt ℝ μ 0 ∧ ∀ k : Fin d, ∃ l : Fin q, modalObsJacobian μ e l k ≠ 0) := by
  rfl

/-- Characterization of `IsGenericMultiObservable`. -/
@[simp, grind =]
lemma isGenericMultiObservable_iff {n d q : ℕ} {μ : (Fin n → ℝ) → (Fin q → ℝ)}
    {e : Fin d → (Fin n → ℂ)} :
    IsGenericMultiObservable μ e ↔
      DifferentiableAt ℝ μ 0 ∧ ∀ k : Fin d, ∃ l : Fin q, modalObsJacobian μ e l k ≠ 0 := by
  rfl

end DelayEmbedding

/-! ### 4. FastSSM Projection, Monomial Regression, Normal Form Conjugacy & Delay Cost -/

section FastSSM

/-- Reduced coordinate projection `ξ = T† y` (Section 2.2) via the Moore–Penrose
pseudoinverse. -/
noncomputable def projReducedCoords {p d : ℕ} (T : Matrix (Fin p) (Fin d) ℂ)
    (y : Fin p → ℂ) : Fin d → ℂ :=
  T.pinv *ᵥ y

/-- Definitional unfolding of `projReducedCoords`. -/
lemma projReducedCoords_def {p d : ℕ} (T : Matrix (Fin p) (Fin d) ℂ) :
    projReducedCoords T = fun y ↦ T.pinv *ᵥ y := by
  rfl

/-- Evaluation of `projReducedCoords`. -/
@[simp, grind =]
lemma projReducedCoords_apply {p d : ℕ} (T : Matrix (Fin p) (Fin d) ℂ) (y : Fin p → ℂ) :
    projReducedCoords T y = T.pinv *ᵥ y := by
  rfl

/-- Multi-indices `α : Fin d → Fin (m + 1)` with total degree `1 ≤ |α| ≤ m`, indexing the
monomial vector `(·)^{1:m}` in `fastSSM` (Section 2.2). -/
abbrev MonomialExponent (d m : ℕ) : Type :=
  {α : Fin d → Fin (m + 1) // 1 ≤ ∑ i : Fin d, (α i : ℕ) ∧ ∑ i : Fin d, (α i : ℕ) ≤ m}

/-- Vector `x^{1:m}` of all `d`-variate monomials of total degree `1` through `m`. -/
def monomialVector (d m : ℕ) (x : Fin d → ℂ) (α : MonomialExponent d m) : ℂ :=
  ∏ i : Fin d, x i ^ (α.1 i : ℕ)

/-- Definitional unfolding of `monomialVector`. -/
lemma monomialVector_def (d m : ℕ) (x : Fin d → ℂ) :
    monomialVector d m x = fun α ↦ ∏ i : Fin d, x i ^ (α.1 i : ℕ) := by
  rfl

/-- Componentwise evaluation of `monomialVector`. -/
@[simp, grind =]
lemma monomialVector_apply (d m : ℕ) (x : Fin d → ℂ) (α : MonomialExponent d m) :
    monomialVector d m x α = ∏ i : Fin d, x i ^ (α.1 i : ℕ) := by
  rfl

/-- Multivariate polynomial map `x ↦ M x^{1:m}` parameterized by a coefficient matrix `M`. -/
def polyLiftMap {p d : ℕ} (m : ℕ) (M : Matrix (Fin p) (MonomialExponent d m) ℂ)
    (x : Fin d → ℂ) : Fin p → ℂ :=
  M *ᵥ monomialVector d m x

/-- Definitional unfolding of `polyLiftMap`. -/
lemma polyLiftMap_def {p d : ℕ} (m : ℕ) (M : Matrix (Fin p) (MonomialExponent d m) ℂ) :
    polyLiftMap m M = fun x ↦ M *ᵥ monomialVector d m x := by
  rfl

/-- Evaluation of `polyLiftMap`. -/
@[simp, grind =]
lemma polyLiftMap_apply {p d : ℕ} (m : ℕ) (M : Matrix (Fin p) (MonomialExponent d m) ℂ)
    (x : Fin d → ℂ) :
    polyLiftMap m M x = M *ᵥ monomialVector d m x := by
  rfl

/-- Normal-form conjugacy residual `D_ζ(H ζ^{1:h})(N ζ^{1:h}) - G (H ζ^{1:h})^{1:r}`
(Section 2.2). -/
noncomputable def normalFormConjugacyResidual {d r h : ℕ}
    (G : Matrix (Fin d) (MonomialExponent d r) ℂ)
    (H N : Matrix (Fin d) (MonomialExponent d h) ℂ) (ζ : Fin d → ℂ) : Fin d → ℂ :=
  fderiv ℂ (polyLiftMap h H) ζ (polyLiftMap h N ζ) - polyLiftMap r G (polyLiftMap h H ζ)

/-- Definitional unfolding of `normalFormConjugacyResidual`. -/
lemma normalFormConjugacyResidual_def {d r h : ℕ}
    (G : Matrix (Fin d) (MonomialExponent d r) ℂ)
    (H N : Matrix (Fin d) (MonomialExponent d h) ℂ) (ζ : Fin d → ℂ) :
    normalFormConjugacyResidual G H N ζ =
      fderiv ℂ (polyLiftMap h H) ζ (polyLiftMap h N ζ) - polyLiftMap r G (polyLiftMap h H ζ) := by
  rfl

/-- Column-normalized matrix whose nonzero columns have Euclidean `ℓ²`-norm `1`. -/
noncomputable def normalizeMatrixCols {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℂ) :
    Matrix (Fin p) (Fin d) ℂ :=
  Matrix.of fun j k ↦
    let nrm := Real.sqrt (∑ i : Fin p, ‖V i k‖ ^ 2)
    if nrm = 0 then 0 else V j k / (nrm : ℂ)

/-- Entrywise evaluation of `normalizeMatrixCols`. -/
@[simp, grind =]
lemma normalizeMatrixCols_apply {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℂ) (j : Fin p) (k : Fin d) :
    normalizeMatrixCols V j k =
      let nrm := Real.sqrt (∑ i : Fin p, ‖V i k‖ ^ 2)
      if nrm = 0 then 0 else V j k / (nrm : ℂ) := by
  rfl

/-- Delay-embedding orthogonality cost `‖V_normᴴ V_norm - I‖_F` (Eq. (19), using
Hermitian conjugate transpose `ᴴ` so complex conjugate mode pairs are tested against unitary
orthogonality). -/
noncomputable def delayOrthogonalityCost (p : ℕ) {d : ℕ} (lam : Fin d → ℂ)
    (κ : ℕ) (Δt : ℝ) : ℝ :=
  let V := normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt))
  ‖Vᴴ * V - 1‖

/-- Definitional unfolding of `delayOrthogonalityCost`. -/
lemma delayOrthogonalityCost_def (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (κ : ℕ) (Δt : ℝ) :
    delayOrthogonalityCost p lam κ Δt =
      let V := normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt))
      ‖Vᴴ * V - 1‖ := by
  rfl

end FastSSM

end Papers.arxiv_2301_04560

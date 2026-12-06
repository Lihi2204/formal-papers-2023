module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inviscid Energy Method for Skew-Symmetric IBVPs

Formalizes Section 3 (`sec:theory`) and Subsection 3.1 (`sec:theory_inviscid`) of Jan Nordström,
"Nonlinear Boundary Conditions for Initial Boundary Value Problems with Applications in
Computational Fluid Dynamics" (`arXiv:2306.01297v2`, `BC_CFD_NEW_VISC_V10.tex`) on smooth bounded
Euclidean domains `Ω ⊆ ℝᵏ` (`2 ≤ k`).

## Main declarations

* `Papers.arxiv_2306_01297.energyNormSq`, `Papers.arxiv_2306_01297.initialEnergyNormSq`,
  `Papers.arxiv_2306_01297.boundaryEnergyFlux`, `Papers.arxiv_2306_01297.boundaryDataNormSq`:
  continuous `P`-energy functional and boundary surface integrals.
* `Papers.arxiv_2306_01297.IsEnergyConserving`, `Papers.arxiv_2306_01297.IsEnergyBounded`,
  `Papers.arxiv_2306_01297.IsStronglyEnergyBounded`,
  `Papers.arxiv_2306_01297.IsStronglyEnergyBoundedLiteral`: energy conservation, homogeneous
  boundedness, and strong boundedness definitions (including the exact factor of `2` and the
  unscaled factor-`1` variant).
* `Papers.arxiv_2306_01297.IsSkewSymmetricSystem`,
  `Papers.arxiv_2306_01297.inviscid_energy_rate_identity`,
  `Papers.arxiv_2306_01297.inviscid_energyConserving`,
  `Papers.arxiv_2306_01297.inviscid_energyBounded`,
  `Papers.arxiv_2306_01297.inviscid_stronglyEnergyBounded`: skew-symmetric matrix conditions and
  continuous energy conservation / boundedness theorems (Proposition 3.2, `lemma:Matrixrelation`).

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Section 3 (`sec:theory`), Subsection 3.1
  (`sec:theory_inviscid`), Definition 3.1, and Proposition 3.2 (`lemma:Matrixrelation`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Interval

/-! ### 1. Differential Operators, Norms, and Energy Functionals on `Ω ⊆ ℝᵏ` -/

section ContinuousEnergy

variable {k n : ℕ}

/-- Temporal derivative `U_t(t, x)` of a space-time state `U : ℝ → ℝᵏ → ℝⁿ`. -/
@[expose] def timeDeriv (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin k)) : Fin n → ℝ :=
  deriv (fun s ↦ U s x) t

/-- Spatial partial derivative `U_{x_i}(t, x)` along the `i`-th Euclidean coordinate. -/
@[expose] def spacePartial (i : Fin k) (u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) : Fin n → ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Scalar spatial partial derivative `f_{x_i}(x)`. -/
@[expose] def scalarPartial (i : Fin k) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

@[simp, grind =]
theorem timeDeriv_apply (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    timeDeriv U t x = deriv (fun s ↦ U s x) t := rfl

@[simp, grind =]
theorem spacePartial_apply (i : Fin k) (u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) :
    spacePartial i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

@[simp, grind =]
theorem scalarPartial_apply (i : Fin k) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    scalarPartial i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Normal boundary matrix `∑ i, ν_i A_i(v)` along a normal vector `ν : ℝᵏ`. -/
@[expose] def normalCoeffMat (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (ν : EuclideanSpace ℝ (Fin k)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin k, ν i • A i v

theorem normalCoeffMat_def (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (ν : EuclideanSpace ℝ (Fin k)) :
    normalCoeffMat A v ν = ∑ i : Fin k, ν i • A i v := rfl

/-- Energy norm squared `∫_Ω U(t, x)ᵀ P U(t, x) dx`. -/
@[expose] def energyNormSq (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ∫ x in Ω, U t x ⬝ᵥ (P *ᵥ U t x)

theorem energyNormSq_def (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) :
    energyNormSq Ω P U t = ∫ x in Ω, U t x ⬝ᵥ (P *ᵥ U t x) := rfl

/-- Energy norm squared of initial data `F : ℝᵏ → ℝⁿ`. -/
@[expose] def initialEnergyNormSq (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) : ℝ :=
  ∫ x in Ω, F x ⬝ᵥ (P *ᵥ F x)

theorem initialEnergyNormSq_def (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) :
    initialEnergyNormSq Ω P F = ∫ x in Ω, F x ⬝ᵥ (P *ᵥ F x) := rfl

/-- Inviscid boundary surface integral `∮_{∂Ω} Uᵀ (n_i A_i(V)) U ds`, where the outward unit
normal is `-∇ρ` for a global defining function `ρ` (`ρ > 0` on `Ω`). -/
@[expose] def boundaryEnergyFlux (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ∫ x, U t x ⬝ᵥ (normalCoeffMat A (V t x) (-gradient ρ x) *ᵥ U t x) ∂(surfaceMeasure Ω)

theorem boundaryEnergyFlux_def (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) :
    boundaryEnergyFlux Ω ρ A V U t =
      ∫ x, U t x ⬝ᵥ (normalCoeffMat A (V t x) (-gradient ρ x) *ᵥ U t x)
        ∂(surfaceMeasure Ω) := rfl

/-- Boundary data `L²` surface integral `∮_{∂Ω} Gᵀ G ds`. -/
@[expose] def boundaryDataNormSq {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)) (t : ℝ) : ℝ :=
  ∫ x, G t x ⬝ᵥ G t x ∂(surfaceMeasure Ω)

theorem boundaryDataNormSq_def {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)) (t : ℝ) :
    boundaryDataNormSq Ω G t = ∫ x, G t x ⬝ᵥ G t x ∂(surfaceMeasure Ω) := rfl

/-- Pointwise initial-boundary-value PDE system in first-order divergence/non-conservative form
with viscosity parameter `ε`, viscous fluxes `D`, and state coefficients `V`. -/
@[expose] def SolvesSkewFormIBVP (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) : Prop :=
  (∀ x ∈ Ω, U 0 x = F x) ∧
  ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω,
    P *ᵥ timeDeriv U t x +
      (∑ i : Fin k, spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x) +
      (∑ i : Fin k, B i (V t x) *ᵥ spacePartial i (U t) x) +
      C (V t x) *ᵥ U t x =
    ε • (∑ i : Fin k, spacePartial i (D i t) x)

theorem solvesSkewFormIBVP_iff (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (D : Fin k → ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) :
    SolvesSkewFormIBVP Ω P A B C ε D V U F ↔
      (∀ x ∈ Ω, U 0 x = F x) ∧
      ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω,
        P *ᵥ timeDeriv U t x +
          (∑ i : Fin k, spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x) +
          (∑ i : Fin k, B i (V t x) *ᵥ spacePartial i (U t) x) +
          C (V t x) *ᵥ U t x =
        ε • (∑ i : Fin k, spacePartial i (D i t) x) := Iff.rfl

/-- Matrix skew-symmetry conditions `B_i(v) - A_i(v)ᵀ = 0` and `C(v) + C(v)ᵀ = 0` for all `v`. -/
@[expose] def IsSkewSymmetricSystem
    (A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i v, B i v - (A i v)ᵀ = 0) ∧ (∀ v, C v + (C v)ᵀ = 0)

@[simp, grind =]
theorem isSkewSymmetricSystem_iff
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} :
    IsSkewSymmetricSystem A B C ↔
      (∀ i v, B i v = (A i v)ᵀ) ∧ (∀ v, C v + (C v)ᵀ = 0) := by
  simp [IsSkewSymmetricSystem, sub_eq_zero]

/-- Energy conservation: `d/dt ‖U(t)‖_P^2 = -2 ∮_{∂Ω} Uᵀ (n_i A_i(V)) U ds` for all `t ≥ 0`. -/
@[expose] def IsEnergyConserving (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt (energyNormSq Ω P U) (-2 * boundaryEnergyFlux Ω ρ A V U t) t

theorem isEnergyConserving_iff (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) :
    IsEnergyConserving Ω ρ P A V U ↔
      ∀ t ≥ (0 : ℝ), HasDerivAt (energyNormSq Ω P U) (-2 * boundaryEnergyFlux Ω ρ A V U t) t :=
  Iff.rfl

/-- Homogeneous energy boundedness: `‖U(t)‖_P^2 ≤ ‖F‖_P^2` for all `t ≥ 0`. -/
@[expose] def IsEnergyBounded (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) : Prop :=
  ∀ t ≥ (0 : ℝ), energyNormSq Ω P U t ≤ initialEnergyNormSq Ω P F

theorem isEnergyBounded_iff (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) :
    IsEnergyBounded Ω P U F ↔
      ∀ t ≥ (0 : ℝ), energyNormSq Ω P U t ≤ initialEnergyNormSq Ω P F := Iff.rfl

/-- Strong energy boundedness with inhomogeneous boundary data `G`, including the exact factor `2`
from integrating `1/2 d/dt ‖U‖_P^2 ≤ ∮_{∂Ω} Gᵀ G ds`. -/
@[expose] def IsStronglyEnergyBounded {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)) : Prop :=
  ∀ t ≥ (0 : ℝ),
    energyNormSq Ω P U t ≤
      initialEnergyNormSq Ω P F + 2 * ∫ τ in (0 : ℝ)..t, boundaryDataNormSq Ω G τ

theorem isStronglyEnergyBounded_iff {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)) :
    IsStronglyEnergyBounded Ω P U F G ↔
      ∀ t ≥ (0 : ℝ),
        energyNormSq Ω P U t ≤
          initialEnergyNormSq Ω P F + 2 * ∫ τ in (0 : ℝ)..t, boundaryDataNormSq Ω G τ := Iff.rfl

/-- Unscaled energy bound with factor `1` instead of `2` in front of the boundary data integral,
preserved for the erratum counterexample. -/
@[expose] def IsStronglyEnergyBoundedLiteral {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)) : Prop :=
  ∀ t ≥ (0 : ℝ),
    energyNormSq Ω P U t ≤
      initialEnergyNormSq Ω P F + ∫ τ in (0 : ℝ)..t, boundaryDataNormSq Ω G τ

theorem isStronglyEnergyBoundedLiteral_iff {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)) :
    IsStronglyEnergyBoundedLiteral Ω P U F G ↔
      ∀ t ≥ (0 : ℝ),
        energyNormSq Ω P U t ≤
          initialEnergyNormSq Ω P F + ∫ τ in (0 : ℝ)..t, boundaryDataNormSq Ω G τ := Iff.rfl

end ContinuousEnergy

/-! ### 2. Calculus & Divergence Identities for Energy Rates -/

section CalculusHelpers

variable {k n : ℕ}

private lemma contDiff_uncurry_apply_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → EuclideanSpace ℝ (Fin k) → X} (hf : ContDiff ℝ 1 f.uncurry) (t : ℝ) :
    ContDiff ℝ 1 (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_uncurry_time {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → EuclideanSpace ℝ (Fin k) → X} (hf : ContDiff ℝ 1 f.uncurry)
    (x : EuclideanSpace ℝ (Fin k)) :
    ContDiff ℝ 1 (fun s ↦ f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma dotProduct_mulVec_comm_symm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  calc
    u ⬝ᵥ (P *ᵥ v) = u ⬝ᵥ (Pᵀ *ᵥ v) := by rw [hP.eq]
    _ = v ⬝ᵥ (P *ᵥ u) := Matrix.dotProduct_transpose_mulVec P u v

private lemma hasDerivAt_quadForm (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm)
    {u : ℝ → Fin n → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (P *ᵥ u s))
      (2 * (u t ⬝ᵥ (P *ᵥ deriv u t))) t := by
  have hu' : HasDerivAt u (deriv u t) t := hu.hasDerivAt
  have hPu : HasDerivAt (fun s ↦ P *ᵥ u s) (P *ᵥ deriv u t) t :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).hasFDerivAt.comp_hasDerivAt t hu'
  have hsum : HasDerivAt (∑ a : Fin n, fun s ↦ u s a * (P *ᵥ u s) a)
      (∑ a : Fin n, (deriv u t a * (P *ᵥ u t) a + u t a * (P *ᵥ deriv u t) a)) t :=
    HasDerivAt.sum fun a _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt t
        hu').mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          a).hasFDerivAt.comp_hasDerivAt t hPu)
  have heq : (∑ a : Fin n, fun s ↦ u s a * (P *ᵥ u s) a) = fun s ↦ u s ⬝ᵥ (P *ᵥ u s) := by
    ext s; simp [dotProduct]
  rw [heq] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ a : Fin n, deriv u t a * (P *ᵥ u t) a) = deriv u t ⬝ᵥ (P *ᵥ u t) := rfl
  have h2 : (∑ a : Fin n, u t a * (P *ᵥ deriv u t) a) = u t ⬝ᵥ (P *ᵥ deriv u t) := rfl
  rw [h1, h2, dotProduct_mulVec_comm_symm hP (deriv u t) (u t)]
  ring

/-- Time derivative of the continuous `P`-energy norm squared on a smooth bounded domain. -/
theorem hasDerivAt_energyNormSq {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hΩ : IsSmoothBoundedDomain Ω) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hU : ContDiff ℝ 1 U.uncurry) (t : ℝ) :
    HasDerivAt (energyNormSq Ω P U)
      (2 * ∫ x in Ω, U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) t := by
  let f : ℝ → EuclideanSpace ℝ (Fin k) → ℝ := fun s x ↦ U s x ⬝ᵥ (P *ᵥ U s x)
  have hf_cd : ContDiff ℝ 1 f.uncurry := by
    change ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      ∑ a : Fin n, U.uncurry p a * (∑ b : Fin n, P a b * U.uncurry p b))
    refine ContDiff.sum fun a _ ↦ ?_
    have ha : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ U.uncurry p a) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).contDiff.comp hU
    refine ha.mul (ContDiff.sum fun b _ ↦ contDiff_const.mul ?_)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).contDiff.comp hU
  have hvol_lt : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top
  have hderiv_pt := hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 t) hΩ.isCompact_closure hvol_lt.ne subset_closure
    hf_cd.contDiffOn
  have hderiv : HasDerivAt (energyNormSq Ω P U)
      (∫ x in Ω, deriv (fun s ↦ f s x) t) t := by
    have h1 := hderiv_pt.hasDerivAt
    refine h1.congr_deriv ?_
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ x in Ω, fderiv ℝ (fun s ↦ f s x) t) =
      ∫ x in Ω, deriv (fun s ↦ f s x) t
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm]
    · refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      simp [f]
    · have hcont : Continuous (fun x ↦ fderiv ℝ (fun s ↦ f s x) t) := by
        have hfl : ∀ x, fderiv ℝ (fun s ↦ f s x) t =
            (fderiv ℝ f.uncurry (t, x)).comp
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k))) :=
          fun x ↦ by
            have hd : DifferentiableAt ℝ f.uncurry (t, x) := hf_cd.differentiable (by simp) (t, x)
            have hp : HasFDerivAt (fun s : ℝ ↦ (s, x))
                ((ContinuousLinearMap.id ℝ ℝ).prod
                  (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k))) t :=
              (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)
            exact (hd.hasFDerivAt.comp t hp).fderiv
        simp_rw [hfl]
        exact ((hf_cd.continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_comp continuous_const
      exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
        subset_closure
  refine hderiv.congr_deriv ?_
  have hpt : ∀ x, deriv (fun s ↦ f s x) t = 2 * (U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) := fun x ↦
    (hasDerivAt_quadForm P hP ((contDiff_uncurry_time hU x).differentiable (by simp) t)).deriv
  simp_rw [hpt, integral_const_mul]

private lemma continuous_spacePartial {i : Fin k}
    {u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hu : ContDiff ℝ 1 u) :
    Continuous (spacePartial i u) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma continuous_timeDeriv {U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hU : ContDiff ℝ 1 U.uncurry) (t : ℝ) : Continuous (timeDeriv U t) := by
  have hU_diff : Differentiable ℝ U.uncurry := hU.differentiable (by simp)
  have htd : timeDeriv U t = fun x ↦ fderiv ℝ U.uncurry (t, x) (1, 0) := by
    ext x a
    have hp : HasFDerivAt (fun s : ℝ ↦ (s, x))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k))) t :=
      (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)
    have hcomp := (hU_diff (t, x)).hasFDerivAt.comp t hp
    change deriv (Function.uncurry U ∘ fun s : ℝ ↦ (s, x)) t a =
      fderiv ℝ U.uncurry (t, x) (1, 0) a
    rw [hcomp.hasDerivAt.deriv]
    rfl
  rw [htd]
  exact ((hU.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private lemma contDiff_mat_mulVec {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContDiff ℝ 1 (fun v ↦ A v a b))
    {v u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun x ↦ A (v x) *ᵥ u x) := by
  rw [contDiff_pi]
  intro a
  have hrow : (fun x ↦ (A (v x) *ᵥ u x) a) =
      fun x ↦ ∑ b : Fin n, A (v x) a b * u x b := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [hrow]
  refine ContDiff.sum fun b _ ↦ ?_
  have hu_b : ContDiff ℝ 1 (fun x ↦ u x b) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).contDiff.comp hu
  exact ((hA a b).comp hv).mul hu_b

private lemma spacePartial_dotProduct_eq {i : Fin k}
    {u w : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (x : EuclideanSpace ℝ (Fin k)) :
    scalarPartial i (fun y ↦ u y ⬝ᵥ w y) x =
      spacePartial i u x ⬝ᵥ w x + u x ⬝ᵥ spacePartial i w x := by
  have hf : HasFDerivAt (∑ a : Fin n, fun y ↦ u y a * w y a)
      (∑ a : Fin n,
        (u x a • ((ContinuousLinearMap.proj a).comp (fderiv ℝ w x)) +
         w x a • ((ContinuousLinearMap.proj a).comp (fderiv ℝ u x)))) x :=
    HasFDerivAt.sum fun a _ ↦
      ((ContinuousLinearMap.proj a).hasFDerivAt.comp x (hu x).hasFDerivAt).mul
        ((ContinuousLinearMap.proj a).hasFDerivAt.comp x (hw x).hasFDerivAt)
  have heq : (∑ a : Fin n, fun y ↦ u y a * w y a) = fun y ↦ u y ⬝ᵥ w y := by
    ext y; simp [dotProduct]
  rw [heq] at hf
  rw [scalarPartial_apply, hf.fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
    dotProduct, spacePartial_apply, add_comm]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma contDiff_toLp_sum {f : EuclideanSpace ℝ (Fin k) → Fin k → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun x ↦ f x i)) :
    ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 (f x)) := by
  have heq : (fun x ↦ WithLp.toLp 2 (f x)) =
      fun x ↦ ∑ i : Fin k, f x i • EuclideanSpace.single i (1 : ℝ) := by
    ext x j
    simp [Pi.single_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (hf i).smul contDiff_const

private lemma contDiff_dotProduct {u w : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun x ↦ u x ⬝ᵥ w x) := by
  refine ContDiff.sum fun a _ ↦ ?_
  have hua : ContDiff ℝ 1 (fun x ↦ u x a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).contDiff.comp hu
  have hwa : ContDiff ℝ 1 (fun x ↦ w x a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).contDiff.comp hw
  exact hua.mul hwa

private lemma symm_normalCoeffMat_quadraticForm
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (ν : EuclideanSpace ℝ (Fin k)) (u : Fin n → ℝ) :
    u ⬝ᵥ (normalCoeffMat A v ν *ᵥ u) =
      (1 / 2 : ℝ) * (u ⬝ᵥ ((normalCoeffMat A v ν + (normalCoeffMat A v ν)ᵀ) *ᵥ u)) := by
  rw [add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec, dotProduct_comm u]
  ring

private lemma dotProduct_normalCoeffMat_mulVec
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v u : Fin n → ℝ) (ν : EuclideanSpace ℝ (Fin k)) :
    u ⬝ᵥ (normalCoeffMat A v ν *ᵥ u) = ∑ i : Fin k, ν i * (u ⬝ᵥ (A i v *ᵥ u)) := by
  simp only [normalCoeffMat, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

/-- Divergence integration-by-parts identity reducing
`∫_Ω ∑_i (u_{x_i}ᵀ A_i(v) u + uᵀ (A_i(v) u)_{x_i})` to the boundary integral
`∮_{∂Ω} uᵀ (n_i A_i(v)) u ds`. -/
theorem integral_div_A_mulVec_eq (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {v u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    ∫ x in Ω, ∑ i : Fin k,
        (spacePartial i u x ⬝ᵥ (A i (v x) *ᵥ u x) +
         u x ⬝ᵥ spacePartial i (fun y ↦ A i (v y) *ᵥ u y) x) =
      ∫ x, u x ⬝ᵥ (normalCoeffMat A (v x) (-gradient ρ x) *ᵥ u x) ∂(surfaceMeasure Ω) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by simp)
  have hAu : ∀ i, ContDiff ℝ 1 (fun x ↦ A i (v x) *ᵥ u x) := fun i ↦
    contDiff_mat_mulVec (hA i) hv hu
  have hF_cd : ContDiff ℝ 1 (fun x ↦
      WithLp.toLp 2 (fun i : Fin k ↦ u x ⬝ᵥ (A i (v x) *ᵥ u x))) :=
    contDiff_toLp_sum fun i ↦ contDiff_dotProduct hu (hAu i)
  have hgg := gaussGreen_smoothDomain hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hsurf : -(∫ x, ⟪WithLp.toLp 2 (fun i : Fin k ↦ u x ⬝ᵥ (A i (v x) *ᵥ u x)),
      gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) =
      ∫ x, u x ⬝ᵥ (normalCoeffMat A (v x) (-gradient ρ x) *ᵥ u x) ∂(surfaceMeasure Ω) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_normalCoeffMat_mulVec A (v x) (u x) (-gradient ρ x)]
    simp only [star_trivial, dotProduct, PiLp.neg_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (neg_mul _ _).symm
  rw [← hsurf, ← hgg]
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
  rw [divVec_eq_sum_single (hF_cd.differentiable (by simp) x)]
  exact (Finset.sum_congr rfl fun i _ ↦
    spacePartial_dotProduct_eq hu_diff ((hAu i).differentiable (by simp)) x).symm

/-- Integrability of `x ↦ U(t, x)ᵀ P U_t(t, x)` over a smooth bounded domain `Ω`. -/
theorem integrableOn_timeDeriv_dotProduct
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    (P : Matrix (Fin n) (Fin n) ℝ)
    {U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hU : ContDiff ℝ 1 U.uncurry) (t : ℝ) :
    IntegrableOn (fun x ↦ U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) Ω := by
  have hcont : Continuous (fun x ↦ U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) :=
    (contDiff_uncurry_apply_comp hU t).continuous.dotProduct
      (continuous_const.matrix_mulVec (continuous_timeDeriv hU t))
  exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- Integrability of the expanded flux divergence `∑_i (u_{x_i}ᵀ A_i(v) u + uᵀ (A_i(v) u)_{x_i})`
over a smooth bounded domain `Ω`. -/
theorem integrableOn_div_A_mulVec
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {v u : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x ↦ ∑ i : Fin k,
      (spacePartial i u x ⬝ᵥ (A i (v x) *ᵥ u x) +
       u x ⬝ᵥ spacePartial i (fun y ↦ A i (v y) *ᵥ u y) x)) Ω := by
  have hAu : ∀ i, ContDiff ℝ 1 (fun x ↦ A i (v x) *ᵥ u x) := fun i ↦
    contDiff_mat_mulVec (hA i) hv hu
  have hcont : Continuous (fun x ↦ ∑ i : Fin k,
      (spacePartial i u x ⬝ᵥ (A i (v x) *ᵥ u x) +
       u x ⬝ᵥ spacePartial i (fun y ↦ A i (v y) *ᵥ u y) x)) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_spacePartial hu).dotProduct (hAu i).continuous).add
        (hu.continuous.dotProduct (continuous_spacePartial (hAu i)))
  exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- Pointwise cancellation of volume terms `(∑_i ux_iᵀ A_i(v) u - uᵀ B_i(v) ux_i) - uᵀ C(v) u`
under matrix skew-symmetry. -/
theorem skew_volume_terms_zero
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    (v u : Fin n → ℝ) (ux : Fin k → Fin n → ℝ) :
    (∑ i : Fin k, (ux i ⬝ᵥ (A i v *ᵥ u) - u ⬝ᵥ (B i v *ᵥ ux i))) - u ⬝ᵥ (C v *ᵥ u) = 0 := by
  rw [isSkewSymmetricSystem_iff] at hskew
  have h1 : ∀ i : Fin k, ux i ⬝ᵥ (A i v *ᵥ u) - u ⬝ᵥ (B i v *ᵥ ux i) = 0 := fun i ↦ by
    rw [hskew.1 i v, Matrix.dotProduct_transpose_mulVec, sub_self]
  have h2 : u ⬝ᵥ (C v *ᵥ u) = 0 := by
    have hC := hskew.2 v
    have hdot := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ u ⬝ᵥ (M *ᵥ u)) hC
    simp only [add_mulVec, dotProduct_add, dotProduct_zero, zero_mulVec,
      Matrix.dotProduct_transpose_mulVec] at hdot
    linarith
  simp [h1, h2]

/-- Identification of the `t = 0` energy norm squared with initial data `F`. -/
theorem energyNormSq_eq_initial {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hΩ : IsSmoothBoundedDomain Ω) (P : Matrix (Fin n) (Fin n) ℝ)
    {U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hinit : ∀ x ∈ Ω, U 0 x = F x) :
    energyNormSq Ω P U 0 = initialEnergyNormSq Ω P F := by
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
  rw [hinit x hx]

/-- Continuity in time of the boundary data `L²` surface integral `t ↦ ∮_{∂Ω} G(t)ᵀ G(t) ds`. -/
theorem continuous_boundaryDataNormSq {m : ℕ} (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)} (hG : Continuous G.uncurry) :
    Continuous (boundaryDataNormSq Ω G) := by
  have hfin : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hk hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  let K : Set (ℝ × EuclideanSpace ℝ (Fin k)) := Icc (τ₀ - 1) (τ₀ + 1) ×ˢ frontier Ω
  have hK_cpt : IsCompact K := isCompact_Icc.prod hfr_cpt
  have hcont_fn : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖G p.1 p.2 ⬝ᵥ G p.1 p.2‖) :=
    (hG.dotProduct hG).norm
  obtain ⟨C, hC⟩ := (hK_cpt.image hcont_fn).bddAbove
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · refine Eventually.of_forall fun τ ↦ ?_
    exact ((hG.comp (continuous_const.prodMk continuous_id)).dotProduct
      (hG.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : τ₀ - 1 < τ₀) (by linarith : τ₀ < τ₀ + 1)] with τ hτ
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    exact hC (Set.mem_image_of_mem _ (Set.mk_mem_prod hτ hx))
  · refine Eventually.of_forall fun x ↦ ?_
    exact ((hG.comp (continuous_id.prodMk continuous_const)).dotProduct
      (hG.comp (continuous_id.prodMk continuous_const))).continuousAt

end CalculusHelpers

/-! ### 3. Inviscid Energy Rate, Conservation, and Boundedness -/

section InviscidPropositions

variable {k n : ℕ}

/-- Symmetric-part reformulation of the inviscid boundary surface integral:
`∮_{∂Ω} Uᵀ (n_i A_i) U ds = ∮_{∂Ω} (1/2) Uᵀ ((n_i A_i) + (n_i A_i)ᵀ) U ds`. -/
theorem symm_boundaryEnergyFlux (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ρ : EuclideanSpace ℝ (Fin k) → ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) (t : ℝ) :
    boundaryEnergyFlux Ω ρ A V U t =
      (1 / 2 : ℝ) *
        ∫ x, U t x ⬝ᵥ
          ((normalCoeffMat A (V t x) (-gradient ρ x) +
            (normalCoeffMat A (V t x) (-gradient ρ x))ᵀ) *ᵥ U t x)
          ∂(surfaceMeasure Ω) := by
  rw [boundaryEnergyFlux_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact symm_normalCoeffMat_quadraticForm A (V t x) (-gradient ρ x) (U t x)

/-- Continuous energy rate identity for the inviscid skew-form IBVP on a smooth bounded domain
`Ω ⊆ ℝᵏ` (`2 ≤ k`):
`1/2 d/dt ‖U‖_P^2 + ∮_{∂Ω} Uᵀ (n_i A_i) U ds = ∫_Ω (U_{x_i}ᵀ A_i U - Uᵀ B_i U_{x_i} - Uᵀ C U)`. -/
theorem inviscid_energy_rate_identity (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * energyNormSq Ω P U s)
      (-(boundaryEnergyFlux Ω ρ A V U t) +
        ∫ x in Ω,
          ((∑ i : Fin k, (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) -
            U t x ⬝ᵥ (B i (V t x) *ᵥ spacePartial i (U t) x))) -
            U t x ⬝ᵥ (C (V t x) *ᵥ U t x))) t := by
  have hUt_cd : ContDiff ℝ 1 (U t) := contDiff_uncurry_apply_comp hU t
  have hVt_cd : ContDiff ℝ 1 (V t) := contDiff_uncurry_apply_comp hV t
  have hdiv_int := integral_div_A_mulVec_eq hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hA hVt_cd hUt_cd
  have hderiv_half := (hasDerivAt_energyNormSq hΩ hP hU t).const_mul (1 / 2 : ℝ)
  have hpt : ∀ x ∈ Ω,
      U t x ⬝ᵥ (P *ᵥ timeDeriv U t x) +
        ∑ i : Fin k,
          (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) +
            U t x ⬝ᵥ spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x) =
        (∑ i : Fin k, (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) -
          U t x ⬝ᵥ (B i (V t x) *ᵥ spacePartial i (U t) x))) -
          U t x ⬝ᵥ (C (V t x) *ᵥ U t x) := by
    intro x hx
    have hpde := hsol.2 t ht x hx
    simp only [zero_smul] at hpde
    have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) hpde
    simp only [dotProduct_add, dotProduct_sum, dotProduct_zero] at hdot
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hint1 := integrableOn_timeDeriv_dotProduct hΩ P hU t
  have hint2 := integrableOn_div_A_mulVec hΩ hA hVt_cd hUt_cd
  have hsum_int :
      (∫ x in Ω, U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) +
        boundaryEnergyFlux Ω ρ A V U t =
      ∫ x in Ω,
        ((∑ i : Fin k, (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) -
          U t x ⬝ᵥ (B i (V t x) *ᵥ spacePartial i (U t) x))) -
          U t x ⬝ᵥ (C (V t x) *ᵥ U t x)) := by
    rw [boundaryEnergyFlux_def, ← hdiv_int, ← integral_add hint1 hint2]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet hpt
  refine hderiv_half.congr_deriv ?_
  linarith

/-- Skew-symmetry cancels all volume terms in the inviscid IBVP, yielding energy conservation
`d/dt ‖U(t)‖_P^2 = -2 ∮_{∂Ω} Uᵀ (n_i A_i(V)) U ds` for `t ≥ 0` (covering both linear `V ≠ U`
and nonlinear `V = U` problems). -/
theorem inviscid_energyConserving (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F) :
    IsEnergyConserving Ω ρ P A V U := by
  intro t ht
  have hid := inviscid_energy_rate_identity hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hV hU hsol ht
  have hzero : ∫ x in Ω,
      ((∑ i : Fin k, (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) -
        U t x ⬝ᵥ (B i (V t x) *ᵥ spacePartial i (U t) x))) -
        U t x ⬝ᵥ (C (V t x) *ᵥ U t x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦
      skew_volume_terms_zero hskew (V t x) (U t x) (fun i ↦ spacePartial i (U t) x)
  rw [hzero, add_zero] at hid
  have h2 := (hid.const_mul (2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by ring)
  exact h2.congr_deriv (by ring)

/-- Skew-symmetry plus nonnegativity of the inviscid boundary flux yields homogeneous energy
boundedness `‖U(t)‖_P^2 ≤ ‖F‖_P^2` for all `t ≥ 0`. -/
theorem inviscid_energyBounded (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    (hbdy : ∀ τ ≥ (0 : ℝ), 0 ≤ boundaryEnergyFlux Ω ρ A V U τ) :
    IsEnergyBounded Ω P U F := by
  have hcons := inviscid_energyConserving hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hV hU hsol
  intro t ht
  have hmono : AntitoneOn (energyNormSq Ω P U) (Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hcons τ hτ.1).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hcons τ (interior_subset hτ).1).hasDerivWithinAt)
      (fun τ hτ ↦ by
        have hb := hbdy τ (interior_subset hτ).1
        linarith)
  rw [← energyNormSq_eq_initial hΩ P hsol.1]
  exact hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- Skew-symmetry plus the inhomogeneous boundary flux lower bound `-∮_{∂Ω} Gᵀ G ds ≤ ∮_{∂Ω}
Uᵀ (n_i A_i(V)) U ds` yields strong energy boundedness with exact factor `2`. -/
theorem inviscid_stronglyEnergyBounded (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewSymmetricSystem A B C)
    {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)
    {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    {m : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin k) → (Fin m → ℝ)}
    (hG : Continuous G.uncurry)
    (hbdy : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq Ω G τ ≤ boundaryEnergyFlux Ω ρ A V U τ) :
    IsStronglyEnergyBounded Ω P U F G := by
  have hcons := inviscid_energyConserving hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hV hU hsol
  have hG_cont := continuous_boundaryDataNormSq hk hΩ hG
  intro t ht
  let E : ℝ → ℝ := fun s ↦ energyNormSq Ω P U s - 2 * ∫ τ in (0 : ℝ)..s, boundaryDataNormSq Ω G τ
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt E (-2 * boundaryEnergyFlux Ω ρ A V U τ - 2 * boundaryDataNormSq Ω G τ) τ := by
    intro τ hτ
    have hE1 := hcons τ hτ.1
    have hE2 := intervalIntegral.integral_hasDerivAt_right
      (hG_cont.intervalIntegrable 0 τ)
      (hG_cont.stronglyMeasurableAtFilter _ _)
      hG_cont.continuousAt
    exact hE1.sub (hE2.const_mul 2)
  have hmono : AntitoneOn E (Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ by
        have hb := hbdy τ (interior_subset hτ).1
        linarith)
  have hle := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [E, intervalIntegral.integral_same, mul_zero, sub_zero,
    energyNormSq_eq_initial hΩ P hsol.1] at hle
  linarith

end InviscidPropositions

end Papers.arxiv_2306_01297

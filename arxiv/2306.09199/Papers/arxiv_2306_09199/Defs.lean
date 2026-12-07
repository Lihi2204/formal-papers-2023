module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ConsensusBased.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared Carriers, Definitions, and Solution Predicates for GKBO (`arXiv:2306.09199v2`)

Core two-species population densities, diffusion tensors, Gibbs–Boltzmann estimators, label
transitions, mean-field Fokker–Planck PDE predicates, and moment/Hurwitz structures for
Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-- Total population spatial density `g(x) = f₀(x) + f₁(x)` summing followers (`0`) and
leaders (`1`). -/
def totalDensity {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f₀ x + f₁ x

/-- Definitional expansion of `totalDensity`. -/
lemma totalDensity_def {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    totalDensity f₀ f₁ x = f₀ x + f₁ x :=
  rfl

/-- Total spatial mass `∫ x, f x ∂volume` of a density function `f` on `ℝ^d`. -/
noncomputable def speciesMass {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, f x ∂volume

/-- Definitional expansion of `speciesMass`. -/
lemma speciesMass_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    speciesMass f = ∫ x, f x ∂volume :=
  rfl

/-- Normalization predicate stating that `(f₀, f₁)` are nonnegative integrable spatial densities
on `ℝ^d` with strictly positive species masses `ρ₀, ρ₁ > 0` summing to `ρ₀ + ρ₁ = 1`. -/
structure IsNormalizedTwoSpecies {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ ρ₁ : ℝ) : Prop where
  ρ₀_pos : 0 < ρ₀
  ρ₁_pos : 0 < ρ₁
  sum_eq_one : ρ₀ + ρ₁ = 1
  f₀_nonneg : ∀ x, 0 ≤ f₀ x
  f₁_nonneg : ∀ x, 0 ≤ f₁ x
  integrable_f₀ : Integrable f₀ volume
  integrable_f₁ : Integrable f₁ volume
  mass_f₀_eq : speciesMass f₀ = ρ₀
  mass_f₁_eq : speciesMass f₁ = ρ₁

/-- Choice of exploration diffusion scaling in GKBO: isotropic (`D(y) = ‖y‖ I_d`) or
anisotropic (`D(y) = diag(y_1, …, y_d)`). -/
inductive DiffusionKind : Type
  | isotropic
  | anisotropic
  deriving DecidableEq, Repr

/-- Diffusion matrix `D(y)` on `Fin d` parameterized by relative displacement `y = xHat - x`. -/
noncomputable def diffusionMatrix {d : ℕ} (kind : DiffusionKind)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  match kind with
  | .isotropic => ConsensusBased.isotropicDiffusionMatrix y
  | .anisotropic => ConsensusBased.anisotropicDiffusionMatrix y

@[simp]
lemma diffusionMatrix_isotropic {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    diffusionMatrix .isotropic y = ConsensusBased.isotropicDiffusionMatrix y :=
  rfl

@[simp]
lemma diffusionMatrix_anisotropic {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    diffusionMatrix .anisotropic y = ConsensusBased.anisotropicDiffusionMatrix y :=
  rfl

/-- Dimension factor `k` in `tr(D(y)^2) = k ‖y‖^2`: `k = d` (isotropic) or `k = 1` (anisotropic). -/
def diffusionDimFactor (kind : DiffusionKind) (d : ℕ) : ℝ :=
  match kind with
  | .isotropic => (d : ℝ)
  | .anisotropic => 1

@[simp]
lemma diffusionDimFactor_isotropic (d : ℕ) :
    diffusionDimFactor .isotropic d = (d : ℝ) :=
  rfl

@[simp]
lemma diffusionDimFactor_anisotropic (d : ℕ) :
    diffusionDimFactor .anisotropic d = 1 :=
  rfl

/-- Laplace–Gibbs partition integral `M_α[g] = ∫ x, exp(-α E(x)) g(x) dx`. -/
noncomputable def gibbsPartition {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, Real.exp (-α * E x) * g x ∂volume

/-- Definitional expansion of `gibbsPartition`. -/
lemma gibbsPartition_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPartition E α g = ∫ x, Real.exp (-α * E x) * g x ∂volume :=
  rfl

/-- Global minimizer estimate `xHat = (∫ x, x exp(-α E(x)) g(x) dx) / (∫ exp(-α E(x)) g(x) dx)`. -/
noncomputable def weightedConsensusPoint {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (gibbsPartition E α g)⁻¹ • ∫ x, (Real.exp (-α * E x) * g x) • x ∂volume

/-- Definitional expansion of `weightedConsensusPoint`. -/
lemma weightedConsensusPoint_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedConsensusPoint E α g =
      (gibbsPartition E α g)⁻¹ • ∫ x, (Real.exp (-α * E x) * g x) • x ∂volume :=
  rfl

/-- Follower-only consensus estimator `xHat_F` computed from `f₀`. -/
noncomputable def followerConsensusPoint {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  weightedConsensusPoint E α f₀

/-- Definitional expansion of `followerConsensusPoint`. -/
lemma followerConsensusPoint_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    followerConsensusPoint E α f₀ = weightedConsensusPoint E α f₀ :=
  rfl

/-- Leader-only consensus estimator `xHat_L` computed from `f₁`. -/
noncomputable def leaderConsensusPoint {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  weightedConsensusPoint E α f₁

/-- Definitional expansion of `leaderConsensusPoint`. -/
lemma leaderConsensusPoint_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    leaderConsensusPoint E α f₁ = weightedConsensusPoint E α f₁ :=
  rfl

/-- Upper exponential oscillation factor `b_{\underline{\mathcal{E}}} = exp(α (E_max - E_min))`. -/
noncomputable def gibbsUpperFactor (α eMin eMax : ℝ) : ℝ :=
  Real.exp (α * (eMax - eMin))

/-- Definitional expansion of `gibbsUpperFactor`. -/
lemma gibbsUpperFactor_def (α eMin eMax : ℝ) :
    gibbsUpperFactor α eMin eMax = Real.exp (α * (eMax - eMin)) :=
  rfl

/-- Lower exponential oscillation factor `b_{\overline{\mathcal{E}}} = exp(α (E_min - E_max))`. -/
noncomputable def gibbsLowerFactor (α eMin eMax : ℝ) : ℝ :=
  Real.exp (α * (eMin - eMax))

/-- Definitional expansion of `gibbsLowerFactor`. -/
lemma gibbsLowerFactor_def (α eMin eMax : ℝ) :
    gibbsLowerFactor α eMin eMax = Real.exp (α * (eMin - eMax)) :=
  rfl

/-- Follower transition operator `T[f₀](x) = π_{L→F}(x) f₁(x) - π_{F→L}(x) f₀(x)`. -/
def transitionFollower {d : ℕ} (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  π_LF x * f₁ x - π_FL x * f₀ x

/-- Definitional expansion of `transitionFollower`. -/
lemma transitionFollower_def {d : ℕ} (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    transitionFollower π_LF π_FL f₀ f₁ x = π_LF x * f₁ x - π_FL x * f₀ x :=
  rfl

/-- Leader transition operator `T[f₁](x) = π_{F→L}(x) f₀(x) - π_{L→F}(x) f₁(x)`. -/
def transitionLeader {d : ℕ} (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  π_FL x * f₀ x - π_LF x * f₁ x

/-- Definitional expansion of `transitionLeader`. -/
lemma transitionLeader_def {d : ℕ} (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    transitionLeader π_LF π_FL f₀ f₁ x = π_FL x * f₀ x - π_LF x * f₁ x :=
  rfl

/-- Stationary follower fraction `ρ₀^∞ = π_LF / (π_LF + π_FL)`. -/
noncomputable def stationaryFollowerFraction (π_LF π_FL : ℝ) : ℝ :=
  π_LF / (π_LF + π_FL)

/-- Definitional expansion of `stationaryFollowerFraction`. -/
lemma stationaryFollowerFraction_def (π_LF π_FL : ℝ) :
    stationaryFollowerFraction π_LF π_FL = π_LF / (π_LF + π_FL) :=
  rfl

/-- Stationary leader fraction `ρ₁^∞ = π_FL / (π_LF + π_FL)`. -/
noncomputable def stationaryLeaderFraction (π_LF π_FL : ℝ) : ℝ :=
  π_FL / (π_LF + π_FL)

/-- Definitional expansion of `stationaryLeaderFraction`. -/
lemma stationaryLeaderFraction_def (π_LF π_FL : ℝ) :
    stationaryLeaderFraction π_LF π_FL = π_FL / (π_LF + π_FL) :=
  rfl

/-- Spatial divergence `∇_x · V(x) = ∑_{i=1}^d ∂_{x_i} V_i(x)` of a vector field `V : ℝ^d → ℝ^d`. -/
noncomputable def divergenceField {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, inner ℝ (fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)))
    (EuclideanSpace.single i (1 : ℝ))

/-- Definitional expansion of `divergenceField`. -/
lemma divergenceField_def {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergenceField V x =
      ∑ i : Fin d, inner ℝ (fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- Second-order Fokker–Planck diffusion operator `∑_{i,j=1}^d ∂_{x_i x_j} (A_{ij}(x))`. -/
noncomputable def matrixDiffusionLaplacian {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ))

/-- Definitional expansion of `matrixDiffusionLaplacian`. -/
lemma matrixDiffusionLaplacian_def {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixDiffusionLaplacian A x =
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- Diffusion tensor field `x ↦ f₀(x) D(xHat - x)^2` in `(\ref{eq:boltz_strong_lead_foll})`. -/
noncomputable def followerDiffusionTensor {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  f₀ x • (diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x))

/-- Definitional expansion of `followerDiffusionTensor`. -/
lemma followerDiffusionTensor_def {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    followerDiffusionTensor kind xHat f₀ x =
      f₀ x • (diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x)) :=
  rfl

/-- Right-hand side of the strong follower mean-field PDE `(\ref{eq:boltz_strong_lead_foll})`. -/
noncomputable def followerRHS {d : ℕ} (kind : DiffusionKind)
    (π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ) (ν_F σ_F : ℝ)
    (M₁ xHat : EuclideanSpace ℝ (Fin d))
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  transitionFollower π_LF π_FL f₀ f₁ x +
    (σ_F ^ 2 / 2) * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f₀) x -
    ν_F * divergenceField (fun y ↦ f₀ y • (M₁ - y)) x

/-- Definitional expansion of `followerRHS`. -/
lemma followerRHS_def {d : ℕ} (kind : DiffusionKind)
    (π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ) (ν_F σ_F : ℝ)
    (M₁ xHat : EuclideanSpace ℝ (Fin d))
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    followerRHS kind π_LF π_FL ν_F σ_F M₁ xHat f₀ f₁ x =
      transitionFollower π_LF π_FL f₀ f₁ x +
        (σ_F ^ 2 / 2) * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f₀) x -
        ν_F * divergenceField (fun y ↦ f₀ y • (M₁ - y)) x :=
  rfl

/-- Right-hand side of the strong leader mean-field PDE `(\ref{eq:boltz_strong_lead_foll})`. -/
noncomputable def leaderRHS {d : ℕ}
    (π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ) (ν_L ρ₁ : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d))
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  transitionLeader π_LF π_FL f₀ f₁ x -
    (ν_L / ρ₁) * divergenceField (fun y ↦ f₁ y • (xHat - y)) x

/-- Definitional expansion of `leaderRHS`. -/
lemma leaderRHS_def {d : ℕ}
    (π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ) (ν_L ρ₁ : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d))
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    leaderRHS π_LF π_FL ν_L ρ₁ xHat f₀ f₁ x =
      transitionLeader π_LF π_FL f₀ f₁ x -
        (ν_L / ρ₁) * divergenceField (fun y ↦ f₁ y • (xHat - y)) x :=
  rfl

/-- Unnormalized species first moment `m_λ = ∫ x f_λ(x) dx`. -/
noncomputable def firstMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x, f x • x ∂volume

/-- Definitional expansion of `firstMoment`. -/
lemma firstMoment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    firstMoment f = ∫ x, f x • x ∂volume :=
  rfl

/-- Total population first moment `m = m₀ + m₁`. -/
noncomputable def totalFirstMoment {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  firstMoment f₀ + firstMoment f₁

/-- Definitional expansion of `totalFirstMoment`. -/
lemma totalFirstMoment_def {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalFirstMoment f₀ f₁ = firstMoment f₀ + firstMoment f₁ :=
  rfl

/-- Unnormalized species second moment `e_λ = ∫ ‖x‖^2 f_λ(x) dx`. -/
noncomputable def secondMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ‖x‖ ^ 2 * f x ∂volume

/-- Definitional expansion of `secondMoment`. -/
lemma secondMoment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    secondMoment f = ∫ x, ‖x‖ ^ 2 * f x ∂volume :=
  rfl

/-- Total population second moment `e = e₀ + e₁`. -/
noncomputable def totalSecondMoment {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  secondMoment f₀ + secondMoment f₁

/-- Definitional expansion of `totalSecondMoment`. -/
lemma totalSecondMoment_def {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalSecondMoment f₀ f₁ = secondMoment f₀ + secondMoment f₁ :=
  rfl

/-- Normalized species center of mass `M_λ = ρ_λ⁻¹ m_λ`. -/
noncomputable def normFirstMoment {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ρ⁻¹ • firstMoment f

/-- Definitional expansion of `normFirstMoment`. -/
lemma normFirstMoment_def {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    normFirstMoment ρ f = ρ⁻¹ • firstMoment f :=
  rfl

/-- Normalized species second moment `E_λ = ρ_λ⁻¹ e_λ`. -/
noncomputable def normSecondMoment {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ρ⁻¹ * secondMoment f

/-- Definitional expansion of `normSecondMoment`. -/
lemma normSecondMoment_def {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    normSecondMoment ρ f = ρ⁻¹ * secondMoment f :=
  rfl

/-- Unnormalized subpopulation variance `v_λ = ∫ ‖x - M_λ‖^2 f_λ(x) dx`. -/
noncomputable def speciesVariance {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ‖x - normFirstMoment ρ f‖ ^ 2 * f x ∂volume

/-- Definitional expansion of `speciesVariance`. -/
lemma speciesVariance_def {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    speciesVariance ρ f = ∫ x, ‖x - normFirstMoment ρ f‖ ^ 2 * f x ∂volume :=
  rfl

/-- Normalized subpopulation variance `V_λ = ρ_λ⁻¹ v_λ`. -/
noncomputable def normSpeciesVariance {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ρ⁻¹ * speciesVariance ρ f

/-- Definitional expansion of `normSpeciesVariance`. -/
lemma normSpeciesVariance_def {d : ℕ} (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    normSpeciesVariance ρ f = ρ⁻¹ * speciesVariance ρ f :=
  rfl

/-- Total within-subpopulation variance `V = v₀ + v₁`. -/
noncomputable def totalSubpopVariance {d : ℕ} (ρ₀ ρ₁ : ℝ)
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  speciesVariance ρ₀ f₀ + speciesVariance ρ₁ f₁

/-- Definitional expansion of `totalSubpopVariance`. -/
lemma totalSubpopVariance_def {d : ℕ} (ρ₀ ρ₁ : ℝ)
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalSubpopVariance ρ₀ ρ₁ f₀ f₁ = speciesVariance ρ₀ f₀ + speciesVariance ρ₁ f₁ :=
  rfl

/-- Total population variance `∫ ‖x - m‖^2 g(x) dx` around the global mean `m`. -/
noncomputable def totalPopVariance {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ‖x - totalFirstMoment f₀ f₁‖ ^ 2 * totalDensity f₀ f₁ x ∂volume

/-- Definitional expansion of `totalPopVariance`. -/
lemma totalPopVariance_def {d : ℕ} (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalPopVariance f₀ f₁ =
      ∫ x, ‖x - totalFirstMoment f₀ f₁‖ ^ 2 * totalDensity f₀ f₁ x ∂volume :=
  rfl

/-- Classical PDE regularity and solution predicate for an equilibrated two-species mean-field
GCBO trajectory `(f₀(t), f₁(t))_{t ≥ 0}` on `EuclideanSpace ℝ (Fin d)`. All moment and Gibbs
partition time-derivative identities are proved from `pde_f₀` and `pde_f₁` by differentiation under
the integral sign and Euclidean integration by parts. -/
structure IsMeanFieldGCBOSolution {d : ℕ} (kind : DiffusionKind)
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α π_LF π_FL ν_F ν_L σ_F : ℝ)
    (f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  π_LF_pos : 0 < π_LF
  π_FL_pos : 0 < π_FL
  α_pos : 0 < α
  ν_F_nonneg : 0 ≤ ν_F
  ν_L_nonneg : 0 ≤ ν_L
  measurable_E : Measurable E
  normalized : ∀ t : ℝ, 0 ≤ t →
    IsNormalizedTwoSpecies (f₀ t) (f₁ t)
      (stationaryFollowerFraction π_LF π_FL)
      (stationaryLeaderFraction π_LF π_FL)
  contDiff_f₀ : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 2 (f₀ t)
  contDiff_f₁ : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (f₁ t)
  integrable_poly_f₀ : ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k ≤ 4 →
    Integrable (fun x ↦ ‖x‖ ^ k * f₀ t x) volume
  integrable_poly_f₁ : ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, k ≤ 3 →
    Integrable (fun x ↦ ‖x‖ ^ k * f₁ t x) volume
  integrable_fderiv_f₀ : ∀ t : ℝ, 0 ≤ t →
    Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (f₀ t) x‖) volume
  integrable_fderiv2_f₀ : ∀ t : ℝ, 0 ≤ t →
    Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ (f₀ t)) x‖) volume
  integrable_fderiv_f₁ : ∀ t : ℝ, 0 ≤ t →
    Integrable (fun x ↦ (1 + ‖x‖ ^ 3) * ‖fderiv ℝ (f₁ t) x‖) volume
  pde_f₀ : ∀ (t : ℝ), 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
    HasDerivWithinAt (fun s ↦ f₀ s x)
      (followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_F σ_F
        (normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ t))
        (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)))
        (f₀ t) (f₁ t) x) (Ici 0) t
  pde_f₁ : ∀ (t : ℝ), 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
    HasDerivWithinAt (fun s ↦ f₁ s x)
      (leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_L
        (stationaryLeaderFraction π_LF π_FL)
        (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)))
        (f₀ t) (f₁ t) x) (Ici 0) t
  dominated_deriv_f₀ : ∀ (t : ℝ), 0 ≤ t →
    ∃ δ > 0, ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B volume ∧
      ∀ s ∈ Metric.ball t δ ∩ Ici 0, ∀ x : EuclideanSpace ℝ (Fin d),
        (1 + ‖x‖ ^ 2) *
          |followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_F σ_F
            (normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ s))
            (weightedConsensusPoint E α (totalDensity (f₀ s) (f₁ s)))
            (f₀ s) (f₁ s) x| ≤ B x
  dominated_deriv_f₁ : ∀ (t : ℝ), 0 ≤ t →
    ∃ δ > 0, ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B volume ∧
      ∀ s ∈ Metric.ball t δ ∩ Ici 0, ∀ x : EuclideanSpace ℝ (Fin d),
        (1 + ‖x‖ ^ 2) *
          |leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_L
            (stationaryLeaderFraction π_LF π_FL)
            (weightedConsensusPoint E α (totalDensity (f₀ s) (f₁ s)))
            (f₀ s) (f₁ s) x| ≤ B x

/-- Weak-form evolution identity `(\ref{eq:proof_Malpha})`–`(\ref{eq:I_3})` for
`M_α(t) = gibbsPartition E α (totalDensity (f₀ t) (f₁ t))` when `E ∈ C^2(ℝ^d)`. -/
def HasGibbsPartitionWeakEvolution {d : ℕ} (kind : DiffusionKind)
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α π_LF π_FL ν_F σ_F : ℝ)
    (f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    let col : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦
      WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)
    Integrable (fun x ↦ Real.exp (-α * E x) * fderiv ℝ E x (M₁ - x) * f₀ t x) volume ∧
      Integrable (fun x ↦ Real.exp (-α * E x) *
        (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x) volume ∧
      Integrable (fun x ↦ Real.exp (-α * E x) *
        (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x) volume ∧
      Integrable (fun x ↦ Real.exp (-α * E x) * fderiv ℝ E x (xHat - x) * f₁ t x) volume ∧
      HasDerivWithinAt (fun s ↦ gibbsPartition E α (totalDensity (f₀ s) (f₁ s)))
        (-ν_F * α * ∫ x, Real.exp (-α * E x) * fderiv ℝ E x (M₁ - x) * f₀ t x ∂volume -
          (σ_F ^ 2 / 2) * α * ∫ x, Real.exp (-α * E x) *
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume +
          (σ_F ^ 2 / 2) * α ^ 2 * ∫ x, Real.exp (-α * E x) *
            (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x ∂volume -
          (ν_F / ρ₁) * α * ∫ x, Real.exp (-α * E x) *
            fderiv ℝ E x (xHat - x) * f₁ t x ∂volume) (Ici 0) t

/-- Effective diffusion coefficient `σTilde = k σ_F^2 exp(α (E_max - E_min))`. -/
noncomputable def effectiveDiffusionCoeff (kind : DiffusionKind) (d : ℕ)
    (σ_F α eMin eMax : ℝ) : ℝ :=
  diffusionDimFactor kind d * σ_F ^ 2 * gibbsUpperFactor α eMin eMax

/-- Definitional expansion of `effectiveDiffusionCoeff`. -/
lemma effectiveDiffusionCoeff_def (kind : DiffusionKind) (d : ℕ)
    (σ_F α eMin eMax : ℝ) :
    effectiveDiffusionCoeff kind d σ_F α eMin eMax =
      diffusionDimFactor kind d * σ_F ^ 2 * gibbsUpperFactor α eMin eMax :=
  rfl

/-- Hurwitz stability condition for the coupled `(V, ‖M₀ - M₁‖^2)` differential inequality system
in Corollary 1. -/
structure IsHurwitzMomentParams (kind : DiffusionKind) (d : ℕ)
    (α π_LF π_FL ν_F σ_F eMin eMax : ℝ) : Prop where
  diag_variance_pos :
    0 < 2 * ν_F - effectiveDiffusionCoeff kind d σ_F α eMin eMax
  diag_mean_pos :
    0 < π_FL + π_LF + ν_F
  det_pos :
    (effectiveDiffusionCoeff kind d σ_F α eMin eMax *
        stationaryFollowerFraction π_LF π_FL * stationaryLeaderFraction π_LF π_FL +
        π_LF * stationaryLeaderFraction π_LF π_FL +
        π_FL * stationaryFollowerFraction π_LF π_FL) *
      (ν_F ^ 2 * (gibbsUpperFactor α eMin eMax - 1) /
        ((π_FL + π_LF + ν_F) * stationaryLeaderFraction π_LF π_FL ^ 2)) <
    (2 * ν_F - effectiveDiffusionCoeff kind d σ_F α eMin eMax) *
      (π_FL + π_LF + ν_F)

/-- Laplace principle remainder `r(α) = -α⁻¹ log M_α(0) - eMin`. -/
noncomputable def gibbsModulus {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) (eMin α : ℝ) : ℝ :=
  -(1 / α) * Real.log (gibbsPartition E α g₀) - eMin

/-- Definitional expansion of `gibbsModulus`. -/
lemma gibbsModulus_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) (eMin α : ℝ) :
    gibbsModulus E g₀ eMin α = -(1 / α) * Real.log (gibbsPartition E α g₀) - eMin :=
  rfl

end Papers.arxiv_2306_09199

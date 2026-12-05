module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
public import Papers.arxiv_2301_01870.HadamardEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Nonlinear Clapeyron Identity and Global Minimizers in Star-Shaped Domains

This module formalizes Section 3 of Yury Grabovsky and Lev Truskinovsky,
*A class of nonlinear elasticity problems with no local but many global minimizers*
(`arXiv:2301.01870v1`), under standard Lean axioms:

1. **Piola–Kirchhoff stress and Eshelby energy-momentum tensor (`\eqref{EL}`, `\eqref{Noether}`)**:
   `gradMatrix`, `piolaKirchhoff`, `eshelbyTensor`, and the trace identity `trace_eshelbyTensor`:
   $\mathrm{Tr}(\mathbf{P}^*(\mathbf{F})) = d\, W(\mathbf{F}) -
   \langle \mathbf{P}(\mathbf{F}), \mathbf{F} \rangle_{\mathrm{F}}$.
2. **Stationary configurations (`\label{def:station}`, Definition 3.1) and nonlinear Clapeyron
   theorem (`\label{lem:Clapeyron}`, Lemma 3.2)**:
   `SatisfiesGaussGreen`, `volume_mul_dim_eq_integral_normal_dot_id`,
   `SatisfiesWeakEulerLagrange`, `SatisfiesWeakNoether`, `IsStationary`, and
   `nonlinear_clapeyron`.
3. **Rank-one supporting hyperplane inequality (`\label{lem:r1cx}`, Lemma 3.3)**:
   `rankOneConvex_ge_add_vecMulVec_of_eq` and `rankOneConvex_ge_sub_dotProduct_piolaKirchhoff`.
4. **Sufficient conditions for global minimizers in star-shaped domains (`\label{th:ELA}`,
   Theorem 3.4)**:
   `IsStarShapedAtZero`, `IsBoundaryTangentApproximable`, the boundary rank-one jump identity
   `jacobianMatrix_eq_add_vecMulVec_normal_of_eqOn_frontier`,
   `globalMinimizer_of_stationary_starShaped`, `globalMinimizer_eq_of_quasiconvexLowerBound`, and
   a concrete intended-domain instantiation on the Euclidean unit ball in $\mathbb{R}^d$.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  RealInnerProductSpace Topology

/-! ### 1. Piola–Kirchhoff Stress and Eshelby Energy-Momentum Tensor -/

section Tensors

/-- The Frobenius gradient matrix $(W_{\mathbf{F}}(\mathbf{F}))_{ij} = \partial W(\mathbf{F}) /
\partial F_{ij}$ of a scalar energy density $W : \mathbb{R}^{m \times d} \to \mathbb{R}$. -/
noncomputable def gradMatrix {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ W F (Matrix.single i j 1)

/-- Definitional formula for `gradMatrix`. -/
lemma gradMatrix_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) :
    gradMatrix W F = Matrix.of fun i j ↦ fderiv ℝ W F (Matrix.single i j 1) := rfl

/-- Entrywise evaluation of `gradMatrix`. -/
@[simp, grind =] lemma gradMatrix_apply {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    gradMatrix W F i j = fderiv ℝ W F (Matrix.single i j 1) := rfl

/-- Expansion of `fderiv ℝ W F H` in the Frobenius trace inner product against `gradMatrix W F`. -/
theorem fderiv_eq_frobInner_gradMatrix {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F H : Matrix (Fin m) (Fin d) ℝ) :
    fderiv ℝ W F H = Matrix.frobInner (gradMatrix W F) H := by
  have hH : H = ∑ i : Fin m, ∑ j : Fin d, H i j • Matrix.single i j (1 : ℝ) := by
    ext i₀ j₀
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv_lhs => rw [hH, map_sum]
  rw [Matrix.frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_eq_mul, gradMatrix_apply]
  ring

/-- Directional derivative of `t ↦ W (F + t • H)` at `0` when `DifferentiableAt ℝ W F`. -/
theorem hasDerivAt_add_smul_frobInner_gradMatrix {m d : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ → ℝ} {F : Matrix (Fin m) (Fin d) ℝ}
    (hW : DifferentiableAt ℝ W F) (H : Matrix (Fin m) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ W (F + t • H)) (Matrix.frobInner (gradMatrix W F) H) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ F + t • H) ((1 : ℝ) • H) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add F
  rw [one_smul] at hline
  have hW' : DifferentiableAt ℝ W (F + (0 : ℝ) • H) := by
    simpa only [zero_smul, add_zero] using hW
  have hcomp := hW'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  rw [zero_smul, add_zero] at hcomp
  rw [← fderiv_eq_frobInner_gradMatrix]
  exact hcomp

/-- The first Piola–Kirchhoff stress tensor $\mathbf{P}(\mathbf{F}) = W_{\mathbf{F}}(\mathbf{F})$
(`\eqref{EL}`). -/
noncomputable def piolaKirchhoff {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  gradMatrix W F

/-- Definitional formula for `piolaKirchhoff`. -/
lemma piolaKirchhoff_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) :
    piolaKirchhoff W F = gradMatrix W F := rfl

/-- Entrywise evaluation of `piolaKirchhoff`. -/
@[simp, grind =] lemma piolaKirchhoff_apply {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    piolaKirchhoff W F i j = fderiv ℝ W F (Matrix.single i j 1) := rfl

/-- Rank-one pairing identity $\langle \mathbf{P}(\mathbf{F}), \mathbf{u} \otimes \mathbf{v}
\rangle_{\mathrm{F}} = \mathbf{P}(\mathbf{F})\mathbf{v} \cdot \mathbf{u}$. -/
lemma frobInner_piolaKirchhoff_vecMulVec {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) (u : Fin m → ℝ) (v : Fin d → ℝ) :
    Matrix.frobInner (piolaKirchhoff W F) (Matrix.vecMulVec u v) =
      dotProduct (piolaKirchhoff W F *ᵥ v) u := by
  rw [Matrix.frobInner_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Eshelby energy-momentum tensor
$\mathbf{P}^*(\mathbf{F}) = W(\mathbf{F})\mathbf{I}_d -
\mathbf{F}^{\mathsf{T}}\mathbf{P}(\mathbf{F})$ (`\eqref{Noether}`). -/
noncomputable def eshelbyTensor {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  W F • (1 : Matrix (Fin d) (Fin d) ℝ) - Fᵀ * piolaKirchhoff W F

/-- Definitional formula for `eshelbyTensor`. -/
lemma eshelbyTensor_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) :
    eshelbyTensor W F = W F • (1 : Matrix (Fin d) (Fin d) ℝ) - Fᵀ * piolaKirchhoff W F := rfl

/-- Entrywise evaluation of `eshelbyTensor`. -/
@[simp, grind =] lemma eshelbyTensor_apply {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) (i j : Fin d) :
    eshelbyTensor W F i j =
      W F * (1 : Matrix (Fin d) (Fin d) ℝ) i j - (Fᵀ * piolaKirchhoff W F) i j := rfl

/-- Trace identity for the Eshelby tensor:
$\mathrm{Tr}(\mathbf{P}^*(\mathbf{F})) = d\, W(\mathbf{F}) -
\langle \mathbf{P}(\mathbf{F}), \mathbf{F} \rangle_{\mathrm{F}}$. -/
theorem trace_eshelbyTensor {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) :
    (eshelbyTensor W F).trace = (d : ℝ) * W F - Matrix.frobInner (piolaKirchhoff W F) F := by
  rw [eshelbyTensor_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm (W F), Matrix.trace_mul_comm, Matrix.frobInner_def]

end Tensors

/-! ### 2. Stationary Configurations (Definition 3.1) and Nonlinear Clapeyron Theorem (Lemma 3.2) -/

section Clapeyron

/-- Gauss–Green divergence identity on `Ω ⊆ (Fin d → ℝ)` with boundary surface measure `σ` and
outward unit normal `n`, tested against globally Lipschitz vector fields `ξ`. -/
def SatisfiesGaussGreen {d : ℕ} (Ω : Set (Fin d → ℝ)) (σ : Measure (Fin d → ℝ))
    (n : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ ξ : (Fin d → ℝ) → (Fin d → ℝ), (∃ L : NNReal, LipschitzWith L ξ) →
    ∫ x in Ω, (jacobianMatrix ξ x).trace = ∫ x in frontier Ω, dotProduct (n x) (ξ x) ∂σ

/-- Testing Gauss–Green against the identity field `ξ(x) = x` gives
$d\,|\Omega| = \int_{\partial\Omega} (\mathbf{n}(\mathbf{x}) \cdot \mathbf{x})\, d\sigma$. -/
theorem volume_mul_dim_eq_integral_normal_dot_id {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    (hGG : SatisfiesGaussGreen Ω σ n) :
    (d : ℝ) * volume.real Ω = ∫ x in frontier Ω, dotProduct (n x) x ∂σ := by
  have h := hGG id ⟨1, LipschitzWith.id⟩
  simp only [jacobianMatrix_id, Matrix.trace_one, Fintype.card_fin, setIntegral_const,
    smul_eq_mul, id_eq] at h
  rw [mul_comm] at h
  exact h

/-- **Weak Euler–Lagrange equation (`\eqref{EL}`)** on `Ω` with boundary measure `σ` and outward
unit normal `n`, tested against globally Lipschitz variations `η`. -/
def SatisfiesWeakEulerLagrange {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (Ω : Set (Fin d → ℝ)) (σ : Measure (Fin d → ℝ)) (n : (Fin d → ℝ) → (Fin d → ℝ))
    (y : (Fin d → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ η : (Fin d → ℝ) → (Fin m → ℝ), (∃ L : NNReal, LipschitzWith L η) →
    ∫ x in Ω, Matrix.frobInner (piolaKirchhoff W (jacobianMatrix y x)) (jacobianMatrix η x) =
      ∫ x in frontier Ω, dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (η x) ∂σ

/-- Zero-boundary reduction of `SatisfiesWeakEulerLagrange` when `η|_{\partial\Omega} = 0`. -/
theorem SatisfiesWeakEulerLagrange.integral_eq_zero_of_eqOn_frontier {m d : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ → ℝ} {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)}
    {n : (Fin d → ℝ) → (Fin d → ℝ)} {y : (Fin d → ℝ) → (Fin m → ℝ)}
    (hEL : SatisfiesWeakEulerLagrange W Ω σ n y)
    {η : (Fin d → ℝ) → (Fin m → ℝ)} (hη_lip : ∃ L : NNReal, LipschitzWith L η)
    (hη_bdry : ∀ x ∈ frontier Ω, η x = 0) :
    ∫ x in Ω, Matrix.frobInner (piolaKirchhoff W (jacobianMatrix y x))
      (jacobianMatrix η x) = 0 := by
  rw [hEL η hη_lip]
  have hzero : EqOn (fun x ↦ dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (η x))
      (fun _ ↦ 0) (frontier Ω) := fun x hx ↦ by simp [hη_bdry x hx]
  rw [setIntegral_congr_fun measurableSet_frontier hzero, integral_zero]

/-- **Weak Noether / Eshelby conservation law (`\eqref{Noether}`)** on `Ω` with boundary measure
`σ` and outward unit normal `n`, tested against globally Lipschitz domain variations `ξ`. -/
def SatisfiesWeakNoether {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (Ω : Set (Fin d → ℝ)) (σ : Measure (Fin d → ℝ)) (n : (Fin d → ℝ) → (Fin d → ℝ))
    (y : (Fin d → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ ξ : (Fin d → ℝ) → (Fin d → ℝ), (∃ L : NNReal, LipschitzWith L ξ) →
    ∫ x in Ω, Matrix.frobInner (eshelbyTensor W (jacobianMatrix y x)) (jacobianMatrix ξ x) =
      ∫ x in frontier Ω, dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) (ξ x) ∂σ

/-- Zero-boundary reduction of `SatisfiesWeakNoether` when `ξ|_{\partial\Omega} = 0`. -/
theorem SatisfiesWeakNoether.integral_eq_zero_of_eqOn_frontier {m d : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ → ℝ} {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)}
    {n : (Fin d → ℝ) → (Fin d → ℝ)} {y : (Fin d → ℝ) → (Fin m → ℝ)}
    (hN : SatisfiesWeakNoether W Ω σ n y)
    {ξ : (Fin d → ℝ) → (Fin d → ℝ)} (hξ_lip : ∃ L : NNReal, LipschitzWith L ξ)
    (hξ_bdry : ∀ x ∈ frontier Ω, ξ x = 0) :
    ∫ x in Ω, Matrix.frobInner (eshelbyTensor W (jacobianMatrix y x)) (jacobianMatrix ξ x) = 0 := by
  rw [hN ξ hξ_lip]
  have hzero : EqOn (fun x ↦ dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) (ξ x))
      (fun _ ↦ 0) (frontier Ω) := fun x hx ↦ by simp [hξ_bdry x hx]
  rw [setIntegral_congr_fun measurableSet_frontier hzero, integral_zero]

/-- **Definition 3.1**: a Lipschitz configuration
$y : (\mathrm{Fin}\, d \to \mathbb{R}) \to (\mathrm{Fin}\, m \to \mathbb{R})$ is *stationary* on
$\Omega$ if it is Lipschitz and satisfies both the weak Euler–Lagrange equation (`\eqref{EL}`)
and the weak Noether equation (`\eqref{Noether}`). -/
structure IsStationary {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (Ω : Set (Fin d → ℝ)) (σ : Measure (Fin d → ℝ)) (n : (Fin d → ℝ) → (Fin d → ℝ))
    (y : (Fin d → ℝ) → (Fin m → ℝ)) : Prop where
  lipschitz : ∃ L : NNReal, LipschitzWith L y
  eulerLagrange : SatisfiesWeakEulerLagrange W Ω σ n y
  noether : SatisfiesWeakNoether W Ω σ n y

/-- Definitional conjunction characterization of `IsStationary`. -/
@[simp, grind =] lemma isStationary_iff {m d : ℕ} {W : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    {y : (Fin d → ℝ) → (Fin m → ℝ)} :
    IsStationary W Ω σ n y ↔
      (∃ L : NNReal, LipschitzWith L y) ∧
      SatisfiesWeakEulerLagrange W Ω σ n y ∧
      SatisfiesWeakNoether W Ω σ n y :=
  ⟨fun h ↦ ⟨h.lipschitz, h.eulerLagrange, h.noether⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- On any Gauss–Green domain, every affine deformation $y(x) = F x$ is stationary for every
energy density $W$. -/
theorem isStationary_mulVec_const {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    (hGG : SatisfiesGaussGreen Ω σ n) (F : Matrix (Fin m) (Fin d) ℝ) :
    IsStationary W Ω σ n (fun x ↦ F *ᵥ x) where
  lipschitz := ⟨‖(Matrix.mulVecLin F).toContinuousLinearMap‖₊,
    (Matrix.mulVecLin F).toContinuousLinearMap.lipschitzWith⟩
  eulerLagrange η hη := by
    rcases hη with ⟨L, hL⟩
    let M := piolaKirchhoff W F
    let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ Mᵀ *ᵥ η x
    have hψ_lip : ∃ L' : NNReal, LipschitzWith L' ψ :=
      ⟨‖(Matrix.mulVecLin Mᵀ).toContinuousLinearMap‖₊ * L,
        (Matrix.mulVecLin Mᵀ).toContinuousLinearMap.lipschitzWith.comp hL⟩
    have hae : ∀ᵐ x ∂volume,
        Matrix.frobInner (piolaKirchhoff W (jacobianMatrix (fun z ↦ F *ᵥ z) x))
          (jacobianMatrix η x) = (jacobianMatrix ψ x).trace := by
      filter_upwards [hL.ae_differentiableAt] with x hx
      rw [jacobianMatrix_mulVec_const]
      exact frobInner_const_mul_jacobianMatrix M hx
    rw [integral_congr_ae (ae_restrict_of_ae hae), hGG ψ hψ_lip]
    refine setIntegral_congr_fun measurableSet_frontier fun x _ ↦ ?_
    rw [jacobianMatrix_mulVec_const]
    simp only [M, ψ, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  noether ξ hξ := by
    rcases hξ with ⟨L, hL⟩
    let M := eshelbyTensor W F
    let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ Mᵀ *ᵥ ξ x
    have hψ_lip : ∃ L' : NNReal, LipschitzWith L' ψ :=
      ⟨‖(Matrix.mulVecLin Mᵀ).toContinuousLinearMap‖₊ * L,
        (Matrix.mulVecLin Mᵀ).toContinuousLinearMap.lipschitzWith.comp hL⟩
    have hae : ∀ᵐ x ∂volume,
        Matrix.frobInner (eshelbyTensor W (jacobianMatrix (fun z ↦ F *ᵥ z) x))
          (jacobianMatrix ξ x) = (jacobianMatrix ψ x).trace := by
      filter_upwards [hL.ae_differentiableAt] with x hx
      rw [jacobianMatrix_mulVec_const]
      exact frobInner_const_mul_jacobianMatrix M hx
    rw [integral_congr_ae (ae_restrict_of_ae hae), hGG ψ hψ_lip]
    refine setIntegral_congr_fun measurableSet_frontier fun x _ ↦ ?_
    rw [jacobianMatrix_mulVec_const]
    simp only [M, ψ, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **Lemma 3.2 (`\label{lem:Clapeyron}`, Nonlinear Clapeyron Theorem)**:
For every Lipschitz stationary configuration $y$ on $\Omega$,
$$d \int_{\Omega} W(\nabla y)\, dx = \int_{\partial\Omega}
  \big( \mathbf{P}(\nabla y)\mathbf{n} \cdot y + \mathbf{P}^*(\nabla y)\mathbf{n} \cdot x \big)\,
  d\sigma.$$ -/
theorem nonlinear_clapeyron {m d : ℕ} {W : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    {y : (Fin d → ℝ) → (Fin m → ℝ)}
    (hstat : IsStationary W Ω σ n y)
    (hW_int : IntegrableOn (fun x ↦ W (jacobianMatrix y x)) Ω)
    (hP_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (piolaKirchhoff W (jacobianMatrix y x)) (jacobianMatrix y x)) Ω)
    (hPb_int : IntegrableOn
      (fun x ↦ dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x)) (frontier Ω) σ)
    (hPsb_int : IntegrableOn
      (fun x ↦ dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) (frontier Ω) σ) :
    (d : ℝ) * ∫ x in Ω, W (jacobianMatrix y x) =
      ∫ x in frontier Ω,
        (dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x) +
          dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) ∂σ := by
  have hEL := hstat.eulerLagrange y hstat.lipschitz
  have hN := hstat.noether id ⟨1, LipschitzWith.id⟩
  simp only [frobInner_jacobianMatrix_id, id_eq] at hN
  have htr : ∫ x in Ω, (eshelbyTensor W (jacobianMatrix y x)).trace =
      (d : ℝ) * (∫ x in Ω, W (jacobianMatrix y x)) -
        ∫ x in Ω, Matrix.frobInner
          (piolaKirchhoff W (jacobianMatrix y x)) (jacobianMatrix y x) := by
    conv_lhs =>
      arg 2
      ext x
      rw [trace_eshelbyTensor]
    rw [integral_sub (hW_int.const_mul (d : ℝ)) hP_int, integral_const_mul]
  rw [integral_add hPb_int hPsb_int, ← hEL, ← hN, htr]
  ring

/-- Division form of **Lemma 3.2 (`\eqref{Clapeyron}`)** for positive dimension `0 < d`:
$$E[y] = \int_{\Omega} W(\nabla y)\, dx = \frac{1}{d}\int_{\partial\Omega}
  \big( \mathbf{P}(\nabla y)\mathbf{n} \cdot y + \mathbf{P}^*(\nabla y)\mathbf{n} \cdot x \big)\,
  d\sigma.$$ -/
theorem nonlinear_clapeyron_div {m d : ℕ} (hd : 0 < d) {W : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    {y : (Fin d → ℝ) → (Fin m → ℝ)}
    (hstat : IsStationary W Ω σ n y)
    (hW_int : IntegrableOn (fun x ↦ W (jacobianMatrix y x)) Ω)
    (hP_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (piolaKirchhoff W (jacobianMatrix y x)) (jacobianMatrix y x)) Ω)
    (hPb_int : IntegrableOn
      (fun x ↦ dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x)) (frontier Ω) σ)
    (hPsb_int : IntegrableOn
      (fun x ↦ dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) (frontier Ω) σ) :
    ∫ x in Ω, W (jacobianMatrix y x) =
      (d : ℝ)⁻¹ * ∫ x in frontier Ω,
        (dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x) +
          dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) ∂σ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← nonlinear_clapeyron hstat hW_int hP_int hPb_int hPsb_int, inv_mul_cancel_left₀ hd_ne]

end Clapeyron

/-! ### 3. Rank-One Supporting Hyperplane Inequality (Lemma 3.3) -/

section RankOneSupport

/-- **Lemma 3.3**: Let $V$ be a rank-one convex function with $V \le W$,
and let $O$ be an open set on which $W$ is differentiable. If $F \in O$ satisfies $W(F) = V(F)$,
then for every $u \in \mathbb{R}^m$ and $v \in \mathbb{R}^d$,
$$V(F + u \otimes v) \ge W(F) + \mathbf{P}(F)v \cdot u.$$ -/
theorem rankOneConvex_ge_add_vecMulVec_of_eq {m d : ℕ}
    {W V : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hV : Matrix.IsRankOneConvex V) (hV_le : ∀ G, V G ≤ W G)
    {O : Set (Matrix (Fin m) (Fin d) ℝ)} (hO : IsOpen O)
    (hW_diff : DifferentiableOn ℝ W O)
    {F : Matrix (Fin m) (Fin d) ℝ} (hF_mem : F ∈ O) (hF_eq : W F = V F)
    (u : Fin m → ℝ) (v : Fin d → ℝ) :
    V (F + Matrix.vecMulVec u v) ≥ W F + dotProduct (piolaKirchhoff W F *ᵥ v) u := by
  let X := Matrix.vecMulVec u v
  let g : ℝ → ℝ := fun s ↦ V (F + s • X)
  let h : ℝ → ℝ := fun s ↦ W (F + s • X)
  have hg_conv : ConvexOn ℝ Set.univ g := hV.convexOn_vecMulVec F u v
  have hW_at : DifferentiableAt ℝ W F := hW_diff.differentiableAt (hO.mem_nhds hF_mem)
  have hh_deriv : HasDerivAt h (dotProduct (piolaKirchhoff W F *ᵥ v) u) 0 := by
    rw [← frobInner_piolaKirchhoff_vecMulVec]
    exact hasDerivAt_add_smul_frobInner_gradMatrix hW_at X
  have hslope : Tendsto (fun t : ℝ ↦ (h 0 - h (-t)) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (dotProduct (piolaKirchhoff W F *ᵥ v) u)) := by
    have h1 := hh_deriv.tendsto_slope_zero
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_id.neg : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (-0))).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact neg_ne_zero.mpr ht.ne'
    refine (h1.comp hneg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, zero_add, smul_eq_mul]
    field_simp [ht.ne']
    ring
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      (h 0 - h (-t)) / t ≤ V (F + Matrix.vecMulVec u v) - W F := by
    intro t (ht : 0 < t)
    have h1t : 0 < 1 + t := by linarith
    have ha : 0 ≤ 1 / (1 + t) := by positivity
    have hb : 0 ≤ t / (1 + t) := by positivity
    have hab : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp [h1t.ne']
    have hcomb : (1 / (1 + t)) • (-t) + (t / (1 + t)) • (1 : ℝ) = 0 := by
      simp only [smul_eq_mul]; field_simp [h1t.ne']; ring
    have hsec := hg_conv.2 (Set.mem_univ (-t)) (Set.mem_univ (1 : ℝ)) ha hb hab
    rw [hcomb] at hsec
    have hg0 : g 0 = h 0 := by simp [g, h, hF_eq]
    have hg1 : g 1 = V (F + Matrix.vecMulVec u v) := by simp [g, X]
    have hgt : g (-t) ≤ h (-t) := hV_le _
    rw [hg0, hg1, smul_eq_mul, smul_eq_mul] at hsec
    have hmul : (1 + t) * h 0 ≤ g (-t) + t * V (F + Matrix.vecMulVec u v) := by
      have hmul' := mul_le_mul_of_nonneg_left hsec h1t.le
      have h1 : (1 + t) * (1 / (1 + t) * g (-t) + t / (1 + t) * V (F + Matrix.vecMulVec u v)) =
          g (-t) + t * V (F + Matrix.vecMulVec u v) := by
        field_simp [h1t.ne']
      linarith
    rw [div_le_iff₀ ht]
    have hh0 : h 0 = W F := by simp [h]
    nlinarith
  have hlim_le : dotProduct (piolaKirchhoff W F *ᵥ v) u ≤
      V (F + Matrix.vecMulVec u v) - W F :=
    le_of_tendsto hslope (eventually_mem_of_tendsto_nhdsWithin (s := Set.Ioi 0)
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        self_mem_nhdsWithin⟩) |>.mono fun t ht ↦ hbound t ht)
  linarith

/-- Dual form (`\eqref{QWineq}`) of **Lemma 3.3** evaluated at $F' = F + a \otimes n$ with
perturbation $-a \otimes n$:
$$W(F + a \otimes n) - \mathbf{P}(F + a \otimes n)n \cdot a \le V(F).$$ -/
theorem rankOneConvex_ge_sub_dotProduct_piolaKirchhoff {m d : ℕ}
    {W V : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hV : Matrix.IsRankOneConvex V) (hV_le : ∀ G, V G ≤ W G)
    {O : Set (Matrix (Fin m) (Fin d) ℝ)} (hO : IsOpen O)
    (hW_diff : DifferentiableOn ℝ W O)
    {F : Matrix (Fin m) (Fin d) ℝ} {a : Fin m → ℝ} {n : Fin d → ℝ}
    (hFn_mem : F + Matrix.vecMulVec a n ∈ O)
    (hFn_eq : W (F + Matrix.vecMulVec a n) = V (F + Matrix.vecMulVec a n)) :
    W (F + Matrix.vecMulVec a n) -
      dotProduct (piolaKirchhoff W (F + Matrix.vecMulVec a n) *ᵥ n) a ≤ V F := by
  have h := rankOneConvex_ge_add_vecMulVec_of_eq hV hV_le hO hW_diff hFn_mem hFn_eq (-a) n
  have hsub : (F + Matrix.vecMulVec a n) + Matrix.vecMulVec (-a) n = F := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hdot : dotProduct (piolaKirchhoff W (F + Matrix.vecMulVec a n) *ᵥ n) (-a) =
      -dotProduct (piolaKirchhoff W (F + Matrix.vecMulVec a n) *ᵥ n) a := by
    simp [dotProduct]
  rw [hsub, hdot] at h
  linarith

end RankOneSupport

/-! ### 4. Boundary Rank-One Jump Lemma and Global Minimizers in Star-Shaped Domains
    (Theorem 3.4) -/

section GlobalMinimizer

/-- A domain `Ω ⊆ (Fin d → ℝ)` with outward normal `n` is *star-shaped with respect to the origin*
if `n(x) · x ≥ 0` at every boundary point `x ∈ frontier Ω`. -/
def IsStarShapedAtZero {d : ℕ} (Ω : Set (Fin d → ℝ)) (n : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ x ∈ frontier Ω, 0 ≤ dotProduct (n x) x

/-- Geometric boundary tangent approximability at `x ∈ frontier Ω` with unit normal `n x`:
`n x` has Euclidean unit norm (`dotProduct (n x) (n x) = 1`) and every tangent vector
`τ ⊥ n x` is tangent to a curve `γ` visiting `frontier Ω` along a sequence `t k → 0` (`t k ≠ 0`). -/
def IsBoundaryTangentApproximable {d : ℕ} (Ω : Set (Fin d → ℝ))
    (n : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  dotProduct (n x) (n x) = 1 ∧
    ∀ τ : Fin d → ℝ, dotProduct (n x) τ = 0 →
      ∃ (γ : ℝ → (Fin d → ℝ)) (t : ℕ → ℝ),
        γ 0 = x ∧ HasDerivAt γ τ 0 ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ k, t k ≠ 0) ∧ (∀ k, γ (t k) ∈ frontier Ω)

/-- **Boundary Rank-One Jump Identity (`\eqref{th:ELA}` proof, line 1086)**:
If $y$ is differentiable at $x \in \partial\Omega$, agrees with the affine map $z \mapsto F z$ on
$\partial\Omega$, and $\partial\Omega$ has unit normal $n(x)$ with tangent curves at $x$, then
$$\nabla y(x) = F + a(x) \otimes n(x), \qquad a(x) = \nabla y(x) n(x) - F n(x).$$ -/
theorem jacobianMatrix_eq_add_vecMulVec_normal_of_eqOn_frontier {m d : ℕ}
    {Ω : Set (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    {y : (Fin d → ℝ) → (Fin m → ℝ)} {F : Matrix (Fin m) (Fin d) ℝ}
    {x : Fin d → ℝ} (hx : x ∈ frontier Ω)
    (hy_diff : DifferentiableAt ℝ y x)
    (hy_bdry : ∀ z ∈ frontier Ω, y z = F *ᵥ z)
    (htang : IsBoundaryTangentApproximable Ω n x) :
    jacobianMatrix y x =
      F + Matrix.vecMulVec (jacobianMatrix y x *ᵥ n x - F *ᵥ n x) (n x) := by
  rcases htang with ⟨hn_unit, hcurve⟩
  have htan_zero : ∀ τ : Fin d → ℝ, dotProduct (n x) τ = 0 →
      jacobianMatrix y x *ᵥ τ = F *ᵥ τ := by
    intro τ hτ
    obtain ⟨γ, t, hγ0, hγ_deriv, ht_lim, ht_ne, hγ_mem⟩ := hcurve τ hτ
    have hy_at : DifferentiableAt ℝ y (γ 0) := hγ0.symm ▸ hy_diff
    have hyγ : HasDerivAt (y ∘ γ) (fderiv ℝ y x τ) 0 := by
      simpa only [hγ0] using hy_at.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have hFγ : HasDerivAt (fun s : ℝ ↦ F *ᵥ γ s) (F *ᵥ τ) 0 :=
      (Matrix.mulVecLin F).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have hslope1 : Tendsto (fun k : ℕ ↦ (t k)⁻¹ • ((y ∘ γ) (t k) - (y ∘ γ) 0))
        atTop (𝓝 (fderiv ℝ y x τ)) := by
      have hs : Tendsto (fun s : ℝ ↦ s⁻¹ • ((y ∘ γ) s - (y ∘ γ) 0))
          (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ y x τ)) := by
        simpa only [zero_add] using hyγ.tendsto_slope_zero
      have ht_nhds : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_ne⟩
      exact hs.comp ht_nhds
    have hslope2 : Tendsto (fun k : ℕ ↦ (t k)⁻¹ • ((F *ᵥ γ (t k)) - (F *ᵥ γ 0)))
        atTop (𝓝 (F *ᵥ τ)) := by
      have hs : Tendsto (fun s : ℝ ↦ s⁻¹ • ((F *ᵥ γ s) - (F *ᵥ γ 0)))
          (𝓝[≠] (0 : ℝ)) (𝓝 (F *ᵥ τ)) := by
        simpa only [zero_add] using hFγ.tendsto_slope_zero
      have ht_nhds : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_ne⟩
      exact hs.comp ht_nhds
    have heq_seq : (fun k : ℕ ↦ (t k)⁻¹ • ((y ∘ γ) (t k) - (y ∘ γ) 0)) =
        (fun k : ℕ ↦ (t k)⁻¹ • ((F *ᵥ γ (t k)) - (F *ᵥ γ 0))) := by
      ext k
      simp only [Function.comp_apply, hγ0, hy_bdry _ (hγ_mem k), hy_bdry _ hx]
    rw [heq_seq] at hslope1
    rw [jacobianMatrix_mulVec]
    exact tendsto_nhds_unique hslope1 hslope2
  have hvec : ∀ v : Fin d → ℝ,
      jacobianMatrix y x *ᵥ v =
        (F + Matrix.vecMulVec (jacobianMatrix y x *ᵥ n x - F *ᵥ n x) (n x)) *ᵥ v := by
    intro v
    let c : ℝ := dotProduct (n x) v
    let τ : Fin d → ℝ := v - c • n x
    have hτ_orth : dotProduct (n x) τ = 0 := by
      have hfactor : ∑ i : Fin d, n x i * (c * n x i) = c * dotProduct (n x) (n x) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [τ, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
      rw [hfactor, hn_unit, mul_one]
      exact sub_self c
    have hv_decomp : v = τ + c • n x := by simp [τ]
    have hLHS : jacobianMatrix y x *ᵥ v = F *ᵥ τ + c • (jacobianMatrix y x *ᵥ n x) := by
      rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, htan_zero τ hτ_orth]
    have hRHS : (F + Matrix.vecMulVec (jacobianMatrix y x *ᵥ n x - F *ᵥ n x) (n x)) *ᵥ v =
        F *ᵥ τ + c • (jacobianMatrix y x *ᵥ n x) := by
      rw [Matrix.add_mulVec]
      have h1 : F *ᵥ v = F *ᵥ τ + c • (F *ᵥ n x) := by
        rw [hv_decomp, Matrix.mulVec_add, Matrix.mulVec_smul]
      have h2 : Matrix.vecMulVec (jacobianMatrix y x *ᵥ n x - F *ᵥ n x) (n x) *ᵥ v =
          c • (jacobianMatrix y x *ᵥ n x - F *ᵥ n x) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul, c]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hLHS, hRHS]
  ext i j
  have hcol := congr_fun (hvec (Pi.single j 1)) i
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcol

/-- Algebraic boundary Clapeyron integrand identity when $y(x) = F x$ and
$\nabla y(x) = F + a \otimes n$:
$$\mathbf{P}(\nabla y)\mathbf{n} \cdot y + \mathbf{P}^*(\nabla y)\mathbf{n} \cdot x =
  \big( W(F + a \otimes n) - \mathbf{P}(F + a \otimes n)\mathbf{n} \cdot a \big)
  (\mathbf{n} \cdot x).$$ -/
theorem boundary_clapeyron_integrand_eq {m d : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ → ℝ) (F : Matrix (Fin m) (Fin d) ℝ)
    (a : Fin m → ℝ) (n x : Fin d → ℝ) :
    dotProduct (piolaKirchhoff W (F + Matrix.vecMulVec a n) *ᵥ n) (F *ᵥ x) +
      dotProduct (eshelbyTensor W (F + Matrix.vecMulVec a n) *ᵥ n) x =
      (W (F + Matrix.vecMulVec a n) -
        dotProduct (piolaKirchhoff W (F + Matrix.vecMulVec a n) *ᵥ n) a) * dotProduct n x := by
  let G := F + Matrix.vecMulVec a n
  let P := piolaKirchhoff W G
  have h1 : dotProduct (P *ᵥ n) (F *ᵥ x) = dotProduct (Fᵀ *ᵥ (P *ᵥ n)) x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : dotProduct ((Matrix.vecMulVec a n)ᵀ *ᵥ (P *ᵥ n)) x =
      dotProduct (P *ᵥ n) a * dotProduct n x := by
    have hv : (Matrix.vecMulVec a n)ᵀ *ᵥ (P *ᵥ n) = fun k ↦ n k * dotProduct (P *ᵥ n) a := by
      ext k
      simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.vecMulVec_apply, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
    rw [hv]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  change dotProduct (P *ᵥ n) (F *ᵥ x) +
    dotProduct ((W G • (1 : Matrix (Fin d) (Fin d) ℝ) - Gᵀ * P) *ᵥ n) x =
    (W G - dotProduct (P *ᵥ n) a) * dotProduct n x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec]
  have hG : Gᵀ *ᵥ (P *ᵥ n) = Fᵀ *ᵥ (P *ᵥ n) + (Matrix.vecMulVec a n)ᵀ *ᵥ (P *ᵥ n) := by
    simp [G, Matrix.transpose_add, Matrix.add_mul, Matrix.add_mulVec]
  rw [hG, add_dotProduct, h1, h2]
  ring

/-- **Theorem 3.4 (`\label{th:ELA}`, Energy Upper Bound for Stationary Locally Stable
Configurations in Star-Shaped Domains)**:
Let $\Omega \subset \mathbb{R}^d$ (`0 < d`) be a Gauss–Green domain star-shaped with respect to $0$,
and let $V \le W$ be rank-one convex. If $y$ is stationary on $\Omega$, satisfies $y(x) = F x$ on
$\partial\Omega$, and has $\nabla y(x) \in \{G \in O : W(G) = V(G)\}$ with boundary tangent
regularity along $\partial\Omega$, then
$$\int_{\Omega} W(\nabla y)\, dx \le |\Omega|\, V(F).$$ -/
theorem globalMinimizer_of_stationary_starShaped {m d : ℕ} (hd : 0 < d)
    {W V : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hV : Matrix.IsRankOneConvex V) (hV_le : ∀ G, V G ≤ W G)
    {O : Set (Matrix (Fin m) (Fin d) ℝ)} (hO : IsOpen O)
    (hW_diff : DifferentiableOn ℝ W O)
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    (hGG : SatisfiesGaussGreen Ω σ n)
    (hstar : IsStarShapedAtZero Ω n)
    {y : (Fin d → ℝ) → (Fin m → ℝ)} {F : Matrix (Fin m) (Fin d) ℝ}
    (hstat : IsStationary W Ω σ n y)
    (hbc : ∀ x ∈ frontier Ω, y x = F *ᵥ x)
    (hreg : ∀ x ∈ frontier Ω, DifferentiableAt ℝ y x ∧ IsBoundaryTangentApproximable Ω n x)
    (hloc : ∀ x ∈ frontier Ω,
      jacobianMatrix y x ∈ O ∧ W (jacobianMatrix y x) = V (jacobianMatrix y x))
    (hW_int : IntegrableOn (fun x ↦ W (jacobianMatrix y x)) Ω)
    (hP_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (piolaKirchhoff W (jacobianMatrix y x)) (jacobianMatrix y x)) Ω)
    (hPb_int : IntegrableOn
      (fun x ↦ dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x)) (frontier Ω) σ)
    (hPsb_int : IntegrableOn
      (fun x ↦ dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) (frontier Ω) σ)
    (hndot_int : IntegrableOn (fun x ↦ dotProduct (n x) x) (frontier Ω) σ) :
    ∫ x in Ω, W (jacobianMatrix y x) ≤ volume.real Ω * V F := by
  have hclap := nonlinear_clapeyron hstat hW_int hP_int hPb_int hPsb_int
  have hpt : ∀ x ∈ frontier Ω,
      dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x) +
        dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x ≤
        V F * dotProduct (n x) x := by
    intro x hx
    obtain ⟨hy_diff, htang⟩ := hreg x hx
    obtain ⟨hmem_O, heq_WV⟩ := hloc x hx
    let a : Fin m → ℝ := jacobianMatrix y x *ᵥ n x - F *ᵥ n x
    have hJ : jacobianMatrix y x = F + Matrix.vecMulVec a (n x) :=
      jacobianMatrix_eq_add_vecMulVec_normal_of_eqOn_frontier hx hy_diff hbc htang
    rw [hbc x hx, hJ, boundary_clapeyron_integrand_eq]
    rw [hJ] at hmem_O heq_WV
    have hsupp := rankOneConvex_ge_sub_dotProduct_piolaKirchhoff hV hV_le hO hW_diff hmem_O heq_WV
    exact mul_le_mul_of_nonneg_right hsupp (hstar x hx)
  have hint_le : ∫ x in frontier Ω,
      (dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x) +
        dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) ∂σ ≤
      ∫ x in frontier Ω, (V F * dotProduct (n x) x) ∂σ :=
    setIntegral_mono_on (hPb_int.add hPsb_int) (hndot_int.const_mul (V F))
      measurableSet_frontier hpt
  rw [integral_const_mul, ← volume_mul_dim_eq_integral_normal_dot_id hGG] at hint_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul_le : (d : ℝ) * ∫ x in Ω, W (jacobianMatrix y x) ≤
      (d : ℝ) * (volume.real Ω * V F) := by
    linarith [hclap, hint_le]
  exact le_of_mul_le_mul_left hmul_le hd_pos

/-- **Global Minimality Equality (`\eqref{QW}`)**: When $V$ also satisfies the quasiconvex lower
bound $|\Omega|\, V(F) \le \int_{\Omega} W(\nabla z)\, dx$ on affine-boundary configurations
(in particular when $V = QW$), any configuration $y$ satisfying the hypotheses of
`globalMinimizer_of_stationary_starShaped` attains the infimum
$\int_{\Omega} W(\nabla y)\, dx = |\Omega|\, V(F)$ and is a global minimizer. -/
theorem globalMinimizer_eq_of_quasiconvexLowerBound {m d : ℕ} (hd : 0 < d)
    {W V : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hV : Matrix.IsRankOneConvex V) (hV_le : ∀ G, V G ≤ W G)
    {O : Set (Matrix (Fin m) (Fin d) ℝ)} (hO : IsOpen O)
    (hW_diff : DifferentiableOn ℝ W O)
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {n : (Fin d → ℝ) → (Fin d → ℝ)}
    (hGG : SatisfiesGaussGreen Ω σ n)
    (hstar : IsStarShapedAtZero Ω n)
    {y : (Fin d → ℝ) → (Fin m → ℝ)} {F : Matrix (Fin m) (Fin d) ℝ}
    (hstat : IsStationary W Ω σ n y)
    (hbc : ∀ x ∈ frontier Ω, y x = F *ᵥ x)
    (hreg : ∀ x ∈ frontier Ω, DifferentiableAt ℝ y x ∧ IsBoundaryTangentApproximable Ω n x)
    (hloc : ∀ x ∈ frontier Ω,
      jacobianMatrix y x ∈ O ∧ W (jacobianMatrix y x) = V (jacobianMatrix y x))
    (hW_int : IntegrableOn (fun x ↦ W (jacobianMatrix y x)) Ω)
    (hP_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (piolaKirchhoff W (jacobianMatrix y x)) (jacobianMatrix y x)) Ω)
    (hPb_int : IntegrableOn
      (fun x ↦ dotProduct (piolaKirchhoff W (jacobianMatrix y x) *ᵥ n x) (y x)) (frontier Ω) σ)
    (hPsb_int : IntegrableOn
      (fun x ↦ dotProduct (eshelbyTensor W (jacobianMatrix y x) *ᵥ n x) x) (frontier Ω) σ)
    (hndot_int : IntegrableOn (fun x ↦ dotProduct (n x) x) (frontier Ω) σ)
    (hqc_y : volume.real Ω * V F ≤ ∫ x in Ω, W (jacobianMatrix y x)) :
    ∫ x in Ω, W (jacobianMatrix y x) = volume.real Ω * V F ∧
      ∀ z : (Fin d → ℝ) → (Fin m → ℝ),
        volume.real Ω * V F ≤ ∫ x in Ω, W (jacobianMatrix z x) →
          ∫ x in Ω, W (jacobianMatrix y x) ≤ ∫ x in Ω, W (jacobianMatrix z x) := by
  have hub := globalMinimizer_of_stationary_starShaped hd hV hV_le hO hW_diff hGG hstar hstat
    hbc hreg hloc hW_int hP_int hPb_int hPsb_int hndot_int
  have heq : ∫ x in Ω, W (jacobianMatrix y x) = volume.real Ω * V F := le_antisymm hub hqc_y
  exact ⟨heq, fun z hz ↦ heq ▸ hz⟩

/-! ### 5. Intended-Domain Geometric Sanity Checks on the Euclidean Unit Ball -/

/-- Open Euclidean unit ball $\{x \in \mathbb{R}^d : \sum_i x_i^2 < 1\}$ in coordinate space. -/
def euclideanUnitBall (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∑ i : Fin d, x i ^ 2 < 1}

/-- The frontier of `euclideanUnitBall d` is the Euclidean unit sphere
$\{x \in \mathbb{R}^d : \sum_i x_i^2 = 1\}$. -/
theorem frontier_euclideanUnitBall (d : ℕ) :
    frontier (euclideanUnitBall d) = {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1} := by
  have hcont : Continuous (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2) := by
    fun_prop
  have hopen : IsOpen (euclideanUnitBall d) := isOpen_lt hcont continuous_const
  ext x
  rw [frontier_eq_closure_inter_closure, hopen.isClosed_compl.closure_eq]
  simp only [euclideanUnitBall, mem_inter_iff, Set.mem_ofPred_eq, not_lt, Set.compl_ofPred]
  constructor
  · rintro ⟨hx_le, hx_ge⟩
    have hx1 : ∑ i : Fin d, x i ^ 2 ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have hmem : x ∈ {y : Fin d → ℝ | 1 < ∑ i : Fin d, y i ^ 2} := hlt
      have hop : IsOpen {y : Fin d → ℝ | 1 < ∑ i : Fin d, y i ^ 2} :=
        isOpen_lt continuous_const hcont
      rw [_root_.mem_closure_iff] at hx_le
      obtain ⟨y, hy_op, hy_ball⟩ := hx_le _ hop hmem
      linarith [show 1 < ∑ i : Fin d, y i ^ 2 from hy_op,
        show ∑ i : Fin d, y i ^ 2 < 1 from hy_ball]
    linarith
  · intro heq
    refine ⟨?_, heq.ge⟩
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    rcases eq_or_ne d 0 with rfl | hd0
    · simp at heq
    · have hex : ∃ t : ℝ, t < 1 ∧ 0 < t ∧ t • x ∈ U := by
        have ht : Tendsto (fun t : ℝ ↦ t • x) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • x)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).smul_const x
        rw [one_smul] at ht
        have hev := (ht.eventually (hU.mem_nhds hxU)).and
          ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds zero_lt_one))
        obtain ⟨t, ⟨htU, ht0⟩, ht1⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ⟨t, ht1, ht0, htU⟩
      obtain ⟨t, ht1, ht0, htU⟩ := hex
      refine ⟨t • x, htU, ?_⟩
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin d, (t * x i) ^ 2
          = t ^ 2 * ∑ i : Fin d, x i ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = t ^ 2 := by rw [heq, mul_one]
        _ < 1 := by nlinarith

/-- The Euclidean unit ball with outward radial normal `n(x) = x` is star-shaped at the origin. -/
theorem isStarShapedAtZero_euclideanUnitBall (d : ℕ) :
    IsStarShapedAtZero (euclideanUnitBall d) id := by
  intro x hx
  rw [frontier_euclideanUnitBall] at hx
  have hx' : ∑ i : Fin d, x i ^ 2 = 1 := hx
  simp only [id_eq, dotProduct, ← sq]
  rw [hx']
  exact zero_le_one

/-- Every boundary point of `euclideanUnitBall d` satisfies `IsBoundaryTangentApproximable`
with outward radial normal `n(x) = x`, witnessed explicitly by great-circle curves
$\gamma(s) = \cos(\|\tau\| s) x + \frac{\sin(\|\tau\| s)}{\|\tau\|} \tau$. -/
theorem isBoundaryTangentApproximable_euclideanUnitBall (d : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ frontier (euclideanUnitBall d)) :
    IsBoundaryTangentApproximable (euclideanUnitBall d) id x := by
  rw [frontier_euclideanUnitBall] at hx
  have hx' : ∑ i : Fin d, x i ^ 2 = 1 := hx
  have hx_norm : dotProduct x x = 1 := by
    simpa only [dotProduct, ← sq] using hx'
  refine ⟨hx_norm, fun τ hτ ↦ ?_⟩
  by_cases hτ0 : ∑ i : Fin d, τ i ^ 2 = 0
  · have hτ_eq : τ = 0 := by
      ext i
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hτ0 i (Finset.mem_univ i))
    subst hτ_eq
    refine ⟨fun _ : ℝ ↦ x, fun k ↦ ((k : ℝ) + 1)⁻¹, rfl, hasDerivAt_const (0 : ℝ) x, ?_, ?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · intro k
      positivity
    · intro _
      rw [frontier_euclideanUnitBall]
      exact hx'
  · have hτ_pos : 0 < ∑ i : Fin d, τ i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hτ0)
    let r : ℝ := Real.sqrt (∑ i : Fin d, τ i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hτ_pos
    have hr_sq : r ^ 2 = ∑ i : Fin d, τ i ^ 2 := Real.sq_sqrt hτ_pos.le
    let γ : ℝ → (Fin d → ℝ) := fun s ↦ Real.cos (r * s) • x + (Real.sin (r * s) / r) • τ
    refine ⟨γ, fun k ↦ ((k : ℝ) + 1)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
    · simp [γ]
    · have hd1 : HasDerivAt (fun s : ℝ ↦ Real.cos (r * s))
          (-Real.sin (r * 0) * (r * 1)) 0 :=
        (Real.hasDerivAt_cos (r * 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul r)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (r * s) / r)
          (Real.cos (r * 0) * (r * 1) / r) 0 :=
        ((Real.hasDerivAt_sin (r * 0)).comp (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).const_mul r)).div_const r
      convert (hd1.smul_const x).add (hd2.smul_const τ) using 1
      simp [hr_pos.ne']
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · intro k
      positivity
    · intro k
      rw [frontier_euclideanUnitBall]
      simp only [γ, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have horth : ∑ i : Fin d, x i * τ i = 0 := hτ
      have hexp : ∑ i : Fin d, (Real.cos (r * ((k : ℝ) + 1)⁻¹) * x i +
          Real.sin (r * ((k : ℝ) + 1)⁻¹) / r * τ i) ^ 2 =
          Real.cos (r * ((k : ℝ) + 1)⁻¹) ^ 2 * (∑ i : Fin d, x i ^ 2) +
          2 * Real.cos (r * ((k : ℝ) + 1)⁻¹) * (Real.sin (r * ((k : ℝ) + 1)⁻¹) / r) *
            (∑ i : Fin d, x i * τ i) +
          (Real.sin (r * ((k : ℝ) + 1)⁻¹) / r) ^ 2 * (∑ i : Fin d, τ i ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, hx', horth, ← hr_sq]
      have htrig : Real.cos (r * ((k : ℝ) + 1)⁻¹) ^ 2 * 1 +
          2 * Real.cos (r * ((k : ℝ) + 1)⁻¹) * (Real.sin (r * ((k : ℝ) + 1)⁻¹) / r) * 0 +
          (Real.sin (r * ((k : ℝ) + 1)⁻¹) / r) ^ 2 * r ^ 2 =
          Real.cos (r * ((k : ℝ) + 1)⁻¹) ^ 2 + Real.sin (r * ((k : ℝ) + 1)⁻¹) ^ 2 := by
        field_simp [hr_pos.ne']
        ring
      rw [htrig, Real.cos_sq_add_sin_sq]

end GlobalMinimizer

end Papers.arxiv_2301_01870

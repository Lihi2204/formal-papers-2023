module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Thomas O'Leary-Roseberry,
   Peng Chen, Omar Ghattas, "Efficient PDE-Constrained optimization under high-dimensional
   uncertainty using derivative-informed neural operators", arXiv:2305.20053 (v1),
   https://arxiv.org/abs/2305.20053. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Random Fields, Matérn Neumann Covariance, and Parameter Karhunen–Loève Expansion

Formalizes Section 2 (`\label{section:ouu}`, `sections/ouu_background.tex`, lines 20--21: Gaussian
random field $\nu_m = \mathcal{N}(\bar{m}, \mathcal{C})$ with Matérn-class elliptic Neumann
covariance $\mathcal{C} = \mathcal{A}^{-\alpha}$, $\mathcal{A} = -\gamma\Delta + \delta I$) and
Section 3.3 (`\label{sec:reduced_basis_architecture}`, `sections/neural_operators.tex`, lines
288--299: parameter PCA / Karhunen--Loève expansion $\mathcal{C} \psi_i = \lambda_m^{(i)} \psi_i$,
$\Psi_{r_M} = [\psi_1, \dots, \psi_{r_M}]$) of `arXiv:2305.20053v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_20053

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### 1. Hilbert-Space Gaussian Random Field $\nu_m = \mathcal{N}(\bar{m}, \mathcal{C})$ -/

section GaussianRandomField
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Hilbert-space Gaussian random field measure `ν_m = N(mBar, C)` on `M`. -/
noncomputable def gaussianRandomField (mBar : M) (C : M →L[ℝ] M) : Measure M :=
  ProbabilityTheory.hilbertGaussian mBar C
/-- Unfolded definition of `gaussianRandomField`. -/
@[simp, grind =] theorem gaussianRandomField_def (mBar : M) (C : M →L[ℝ] M) :
    gaussianRandomField mBar C = ProbabilityTheory.hilbertGaussian mBar C := by rfl
/-- `gaussianRandomField mBar C` is a Gaussian Borel probability measure on `M`. -/
instance instIsGaussianGaussianRandomField (mBar : M) (C : M →L[ℝ] M) :
    ProbabilityTheory.IsGaussian (gaussianRandomField mBar C) := by
  rw [gaussianRandomField_def]; infer_instance
/-- The Bochner mean `∫ m, m ∂(gaussianRandomField mBar C)` equals `mBar`. -/
theorem integral_gaussianRandomField (mBar : M) (C : M →L[ℝ] M) :
    ∫ m, m ∂(gaussianRandomField mBar C) = mBar := by
  rw [gaussianRandomField_def, ProbabilityTheory.integral_hilbertGaussian]
/-- For positive trace-class `C`, the centered covariance operator of `gaussianRandomField mBar C`
equals `C`. -/
theorem centeredCovarianceOperator_gaussianRandomField (mBar : M) {C : M →L[ℝ] M}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    ProbabilityTheory.centeredCovarianceOperator (gaussianRandomField mBar C) = C := by
  rw [gaussianRandomField_def,
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian mBar hpos htc]
end GaussianRandomField

/-! ### 2. Matérn-Class Elliptic Neumann Covariance $\mathcal{C} =
  (-\gamma\Delta + \delta I)^{-\alpha}$ -/

section MaternCovariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Matérn-class elliptic Neumann covariance operator `C = (-γ Δ + δ I)^{-1}` (`α = 1`) on
`L²(Ω)`. -/
noncomputable def neumannMaternCovariance (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) :=
  γ⁻¹ • TauCeti.PDE.neumannResolventL2 Ω (div_pos hδ hγ)
/-- Evaluation formula for `neumannMaternCovariance`. -/
@[simp, grind =] theorem neumannMaternCovariance_apply (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))) :
    neumannMaternCovariance Ω γ δ hγ hδ f =
      γ⁻¹ • TauCeti.PDE.neumannResolventL2 Ω (div_pos hδ hγ) f := by rfl
/-- Squared Matérn-class elliptic Neumann covariance operator `C = (-γ Δ + δ I)^{-2}` (`α = 2`)
on `L²(Ω)`. -/
noncomputable def neumannMaternCovarianceSq (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) :=
  (neumannMaternCovariance Ω γ δ hγ hδ).comp (neumannMaternCovariance Ω γ δ hγ hδ)
/-- Evaluation formula for `neumannMaternCovarianceSq`. -/
@[simp, grind =] theorem neumannMaternCovarianceSq_apply (Ω : TopologicalSpace.Opens E)
    (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))) :
    neumannMaternCovarianceSq Ω γ δ hγ hδ f =
      neumannMaternCovariance Ω γ δ hγ hδ (neumannMaternCovariance Ω γ δ hγ hδ f) := by rfl
/-- Symmetry of `neumannMaternCovariance` on `L²(Ω)`. -/
theorem neumannMaternCovariance_symm (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ)
    (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))) :
    ⟪neumannMaternCovariance Ω γ δ hγ hδ f, g⟫_ℝ =
      ⟪f, neumannMaternCovariance Ω γ δ hγ hδ g⟫_ℝ := by
  simp only [neumannMaternCovariance_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, TauCeti.PDE.neumannResolventL2_symm]
/-- Positive semidefiniteness of `neumannMaternCovariance` on `L²(Ω)`. -/
theorem inner_neumannMaternCovariance_nonneg (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))) :
    0 ≤ ⟪neumannMaternCovariance Ω γ δ hγ hδ f, f⟫_ℝ := by
  let hlam := div_pos hδ hγ; let u := TauCeti.PDE.neumannResolventW1p Ω hlam f
  have hinner : ⟪TauCeti.PDE.neumannResolventL2 Ω hlam f, f⟫_ℝ =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient u⟫_ℝ +
        (δ / γ) * ⟪TauCeti.W1p.value u, TauCeti.W1p.value u⟫_ℝ := by
    rw [TauCeti.PDE.neumannResolventL2_apply, real_inner_comm,
      ← TauCeti.PDE.neumannForm_neumannResolventW1p Ω hlam f u, TauCeti.PDE.neumannForm_apply]
  rw [neumannMaternCovariance_apply, inner_smul_left, RCLike.conj_to_real, hinner]
  have hg : 0 ≤ ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient u⟫_ℝ := real_inner_self_nonneg
  have hv : 0 ≤ ⟪TauCeti.W1p.value u, TauCeti.W1p.value u⟫_ℝ := real_inner_self_nonneg
  positivity
/-- Positive semidefiniteness of `neumannMaternCovarianceSq` on `L²(Ω)`. -/
theorem inner_neumannMaternCovarianceSq_nonneg (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))) :
    0 ≤ ⟪neumannMaternCovarianceSq Ω γ δ hγ hδ f, f⟫_ℝ := by
  rw [neumannMaternCovarianceSq_apply, neumannMaternCovariance_symm Ω γ δ hγ hδ _ f]
  exact real_inner_self_nonneg
/-- Weak variational identity for `u = (-γ Δ + δ I)^{-1} f` in `W^{1,2}(Ω)`:
`γ ⟪∇u, ∇v⟫_{L²} + δ ⟪u, v⟫_{L²} = ⟪f, v⟫_{L²}` for all `v ∈ W^{1,2}(Ω)`. -/
theorem neumannMaternCovariance_weak_variational (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)))
    (v : TauCeti.W1p MeasureTheory.volume Ω 2) :
    γ * ⟪TauCeti.W1p.gradient (TauCeti.PDE.neumannResolventW1p Ω (div_pos hδ hγ) (γ⁻¹ • f)),
        TauCeti.W1p.gradient v⟫_ℝ +
      δ * ⟪TauCeti.W1p.value (TauCeti.PDE.neumannResolventW1p Ω (div_pos hδ hγ) (γ⁻¹ • f)),
        TauCeti.W1p.value v⟫_ℝ = ⟪f, TauCeti.W1p.value v⟫_ℝ := by
  have hform := congrArg (γ * ·)
    (TauCeti.PDE.neumannForm_neumannResolventW1p Ω (div_pos hδ hγ) (γ⁻¹ • f) v)
  rw [TauCeti.PDE.neumannForm_apply, inner_smul_left, RCLike.conj_to_real, mul_add,
    ← mul_assoc, mul_div_cancel₀ _ hγ.ne', ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hform
  exact hform

/-- General real-order Matérn-class elliptic Neumann covariance operator
`C = (-γ Δ + δ I)^{-α}` on `L²(Ω)`, defined via the continuous functional calculus `CFC.rpow`. -/
noncomputable def neumannMaternCovarianceRpow (Ω : TopologicalSpace.Opens E) (γ δ α : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) :=
  (neumannMaternCovariance Ω γ δ hγ hδ) ^ α
/-- Unfolded definition of `neumannMaternCovarianceRpow`. -/
@[simp, grind =] theorem neumannMaternCovarianceRpow_def (Ω : TopologicalSpace.Opens E)
    (γ δ α : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    neumannMaternCovarianceRpow Ω γ δ α hγ hδ =
      (neumannMaternCovariance Ω γ δ hγ hδ) ^ α := by rfl
private lemma neumannMaternCovariance_nonneg (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    0 ≤ neumannMaternCovariance Ω γ δ hγ hδ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  exact ⟨neumannMaternCovariance_symm Ω γ δ hγ hδ, fun f ↦ by
    simpa only [RCLike.re_to_real] using
      inner_neumannMaternCovariance_nonneg Ω γ δ hγ hδ f⟩
/-- At `α = 1`, `neumannMaternCovarianceRpow` reduces to `neumannMaternCovariance`. -/
theorem neumannMaternCovarianceRpow_one (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    neumannMaternCovarianceRpow Ω γ δ 1 hγ hδ = neumannMaternCovariance Ω γ δ hγ hδ := by
  rw [neumannMaternCovarianceRpow_def]
  exact CFC.rpow_one _ (neumannMaternCovariance_nonneg Ω γ δ hγ hδ)
/-- At `α = 2`, `neumannMaternCovarianceRpow` reduces to `neumannMaternCovarianceSq`. -/
theorem neumannMaternCovarianceRpow_two (Ω : TopologicalSpace.Opens E) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    neumannMaternCovarianceRpow Ω γ δ 2 hγ hδ = neumannMaternCovarianceSq Ω γ δ hγ hδ := by
  rw [neumannMaternCovarianceRpow_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    CFC.rpow_natCast _ 2 (neumannMaternCovariance_nonneg Ω γ δ hγ hδ), pow_two]
  ext f; rfl
/-- `neumannMaternCovarianceRpow` is self-adjoint on `L²(Ω)`. -/
theorem isSelfAdjoint_neumannMaternCovarianceRpow (Ω : TopologicalSpace.Opens E) (γ δ α : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    IsSelfAdjoint (neumannMaternCovarianceRpow Ω γ δ α hγ hδ) := by
  rw [neumannMaternCovarianceRpow_def]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
/-- Positive semidefiniteness of `neumannMaternCovarianceRpow` on `L²(Ω)` (in particular for
`0 ≤ α`). -/
theorem inner_neumannMaternCovarianceRpow_nonneg (Ω : TopologicalSpace.Opens E) (γ δ α : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))) :
    0 ≤ ⟪neumannMaternCovarianceRpow Ω γ δ α hγ hδ f, f⟫_ℝ := by
  rw [neumannMaternCovarianceRpow_def]
  have hpos : 0 ≤ (neumannMaternCovariance Ω γ δ hγ hδ) ^ α := CFC.rpow_nonneg
  simpa only [RCLike.re_to_real] using
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_left f
end MaternCovariance

/-! ### 3. Finite-Dimensional Parameter PCA / Karhunen--Loève Expansion -/

section ParameterKLE
private lemma euclidean_inner_eq_dot {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Parameter covariance matrix `C_m = E[(m - mBar)(m - mBar)ᵀ]` on `EuclideanSpace ℝ (Fin d_M)`. -/
noncomputable def paramCovMatrix {X : Type*} [MeasurableSpace X] {d_M : ℕ}
    (ν_x : MeasureTheory.Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M))
    (mBar : EuclideanSpace ℝ (Fin d_M)) : Matrix (Fin d_M) (Fin d_M) ℝ :=
  Matrix.of fun i j ↦ ∫ x, (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j ∂ν_x
/-- Entry formula for `paramCovMatrix`. -/
@[simp, grind =] theorem paramCovMatrix_apply {X : Type*} [MeasurableSpace X] {d_M : ℕ}
    (ν_x : MeasureTheory.Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M))
    (mBar : EuclideanSpace ℝ (Fin d_M)) (i j : Fin d_M) :
    paramCovMatrix ν_x m_rv mBar i j =
      ∫ x, (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j ∂ν_x := by rfl
/-- `paramCovMatrix` is positive semidefinite under componentwise product integrability. -/
theorem paramCovMatrix_posSemidef {X : Type*} [MeasurableSpace X] {d_M : ℕ}
    (ν_x : MeasureTheory.Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M))
    (mBar : EuclideanSpace ℝ (Fin d_M))
    (hint : ∀ i j : Fin d_M, MeasureTheory.Integrable
      (fun x ↦ (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j) ν_x) :
    (paramCovMatrix ν_x m_rv mBar).PosSemidef := by
  have hherm : (paramCovMatrix ν_x m_rv mBar).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, paramCovMatrix_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hherm, fun v ↦ ?_⟩
  have hint_ij : ∀ i j : Fin d_M, Integrable
      (fun x ↦ (v i * (m_rv x - mBar).ofLp i) * (v j * (m_rv x - mBar).ofLp j)) ν_x :=
    fun i j ↦ ((hint i j).const_mul (v i * v j)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hquad : star v ⬝ᵥ (paramCovMatrix ν_x m_rv mBar *ᵥ v) =
      ∫ x, (∑ i : Fin d_M, v i * (m_rv x - mBar).ofLp i) ^ 2 ∂ν_x := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, paramCovMatrix_apply]
    have hmul : ∀ i : Fin d_M, v i * ∑ j : Fin d_M,
          (∫ x, (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j ∂ν_x) * v j =
        ∑ j : Fin d_M,
          ∫ x, (v i * (m_rv x - mBar).ofLp i) * (v j * (m_rv x - mBar).ofLp j) ∂ν_x := fun i ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_mul_const, ← integral_const_mul]; congr 1; ext x; ring
    simp_rw [hmul, ← integral_finsetSum _ fun j _ ↦ hint_ij _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    congr 1; ext x; rw [sq, Finset.sum_mul_sum]
  rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Predicate asserting that `(ψ, lam)` solves `C_m ψ_i = λ_m^{(i)} ψ_i`. -/
def IsKLEEigenpair {d_M : ℕ} (C_m : Matrix (Fin d_M) (Fin d_M) ℝ)
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ) : Prop :=
  ∀ i : Fin d_M, C_m *ᵥ (ψ i).ofLp = lam i • (ψ i).ofLp
/-- Characterization of `IsKLEEigenpair`. -/
@[simp, grind =] theorem isKLEEigenpair_iff {d_M : ℕ} (C_m : Matrix (Fin d_M) (Fin d_M) ℝ)
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ) :
    IsKLEEigenpair C_m ψ lam ↔ ∀ i : Fin d_M, C_m *ᵥ (ψ i).ofLp = lam i • (ψ i).ofLp := by rfl
/-- Rank-`r_M` truncated KLE parameter basis `Ψ_{r_M} = [ψ_1, ..., ψ_{r_M}]`. -/
noncomputable def kleTruncBasis {d_M r_M : ℕ}
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (hr : r_M ≤ d_M) :
    Matrix (Fin d_M) (Fin r_M) ℝ :=
  Matrix.of fun i j ↦ (ψ (Fin.castLE hr j)).ofLp i
/-- Entry formula for `kleTruncBasis ψ hr`. -/
@[simp, grind =] theorem kleTruncBasis_apply {d_M r_M : ℕ}
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (hr : r_M ≤ d_M)
    (i : Fin d_M) (j : Fin r_M) :
    kleTruncBasis ψ hr i j = (ψ (Fin.castLE hr j)).ofLp i := by rfl
/-- The truncated KLE basis matrix `kleTruncBasis ψ hr` has orthonormal columns. -/
theorem transpose_mul_kleTruncBasis {d_M r_M : ℕ}
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (hr : r_M ≤ d_M) :
    (kleTruncBasis ψ hr)ᵀ * kleTruncBasis ψ hr = 1 := by
  ext j k
  have hentry : ((kleTruncBasis ψ hr)ᵀ * kleTruncBasis ψ hr) j k =
      ⟪ψ (Fin.castLE hr j), ψ (Fin.castLE hr k)⟫_ℝ := by
    rw [euclidean_inner_eq_dot, Matrix.mul_apply, dotProduct]; rfl
  rw [hentry, ψ.inner_eq_ite, Matrix.one_apply]; simp [(Fin.castLE_injective hr).eq_iff]

/-- Spectral existence of an orthonormal KLE eigenbasis with nonincreasing nonnegative eigenvalues
for any positive semidefinite parameter covariance matrix `C_m`. -/
theorem exists_ordered_kleEigenbasis {d_M : ℕ} (C_m : Matrix (Fin d_M) (Fin d_M) ℝ)
    (hC : C_m.PosSemidef) :
    ∃ (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ),
      Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧ IsKLEEigenpair C_m ψ lam := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d_M)) = d_M := finrank_euclideanSpace_fin
  let ψ := hT.eigenvectorBasis hdim; let lam := hT.eigenvalues hdim
  have heig : IsKLEEigenpair C_m ψ lam := fun i ↦ by
    have h' := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hdim i)
    change (Matrix.toLpLin 2 2 C_m (ψ i)).ofLp = (lam i • ψ i).ofLp at h'
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using h'
  refine ⟨ψ, lam, hT.eigenvalues_antitone hdim, fun i ↦ ?_, heig⟩
  have hnonneg : 0 ≤ (ψ i).ofLp ⬝ᵥ (C_m *ᵥ (ψ i).ofLp) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (ψ i).ofLp
  have hnorm : (ψ i).ofLp ⬝ᵥ (ψ i).ofLp = 1 := by
    rw [← euclidean_inner_eq_dot, real_inner_self_eq_norm_sq, ψ.orthonormal.1 i, one_pow]
  rw [heig i, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hnonneg; exact hnonneg

private lemma inner_mul_inner_eq_sum {d_M : ℕ} (v w y : EuclideanSpace ℝ (Fin d_M)) :
    ⟪v, y⟫_ℝ * ⟪w, y⟫_ℝ =
      ∑ i : Fin d_M, ∑ j : Fin d_M, (v.ofLp i * w.ofLp j) * (y.ofLp i * y.ofLp j) := by
  rw [euclidean_inner_eq_dot, euclidean_inner_eq_dot, dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma integrable_inner_mul_inner {X : Type*} [MeasurableSpace X] {d_M : ℕ}
    (ν_x : Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M)) (mBar : EuclideanSpace ℝ (Fin d_M))
    (hint : ∀ i j : Fin d_M,
      Integrable (fun x ↦ (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j) ν_x)
    (v w : EuclideanSpace ℝ (Fin d_M)) :
    Integrable (fun x ↦ ⟪v, m_rv x - mBar⟫_ℝ * ⟪w, m_rv x - mBar⟫_ℝ) ν_x := by
  simp_rw [inner_mul_inner_eq_sum v w]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _
private lemma integral_kle_proj_error_eq_sum {X : Type*} [MeasurableSpace X] {d_M r_M : ℕ}
    (ν_x : Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M)) (mBar : EuclideanSpace ℝ (Fin d_M))
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ)
    (hint : ∀ i j : Fin d_M,
      Integrable (fun x ↦ (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j) ν_x)
    (hkle : IsKLEEigenpair (paramCovMatrix ν_x m_rv mBar) ψ lam)
    (Ψ_m : Matrix (Fin d_M) (Fin r_M) ℝ) :
    ∫ x, ‖(m_rv x - mBar) -
        WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (m_rv x - mBar).ofLp)‖ ^ 2 ∂ν_x =
      ∑ i : Fin d_M, lam i *
        ‖ψ i - WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (ψ i).ofLp)‖ ^ 2 := by
  let Q : EuclideanSpace ℝ (Fin d_M) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_M) :=
    LinearMap.id - (WithLp.linearEquiv 2 ℝ (Fin d_M → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin (Matrix.qOrthProj 1 Ψ_m)).comp
        (WithLp.linearEquiv 2 ℝ (Fin d_M → ℝ)).toLinearMap)
  change ∫ x, ‖Q (m_rv x - mBar)‖ ^ 2 ∂ν_x = ∑ i : Fin d_M, lam i * ‖Q (ψ i)‖ ^ 2
  have hexpand : ∀ w : EuclideanSpace ℝ (Fin d_M), ‖Q w‖ ^ 2 =
      ∑ i : Fin d_M, ∑ k : Fin d_M, (⟪ψ i, w⟫_ℝ * ⟪ψ k, w⟫_ℝ) * ⟪Q (ψ i), Q (ψ k)⟫_ℝ := fun w ↦ by
    have hQw : Q w = ∑ i : Fin d_M, ⟪ψ i, w⟫_ℝ • Q (ψ i) := by
      conv_lhs => rw [← ψ.sum_repr' w]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul Q _ _
    rw [← real_inner_self_eq_norm_sq, hQw, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  conv_lhs => enter [2, x]; rw [hexpand]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_inner_mul_inner ν_x m_rv mBar hint (ψ i) (ψ k)).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_inner_mul_inner ν_x m_rv mBar hint (ψ i) (ψ k)).mul_const _]
  have hcov : ∀ k : Fin d_M,
      ∫ x, ⟪ψ i, m_rv x - mBar⟫_ℝ * ⟪ψ k, m_rv x - mBar⟫_ℝ ∂ν_x = if i = k then lam i else 0 :=
    fun k ↦ by
      have hicov : ∫ x, ⟪ψ i, m_rv x - mBar⟫_ℝ * ⟪ψ k, m_rv x - mBar⟫_ℝ ∂ν_x =
          (ψ i).ofLp ⬝ᵥ (paramCovMatrix ν_x m_rv mBar *ᵥ (ψ k).ofLp) := by
        simp_rw [inner_mul_inner_eq_sum (ψ i) (ψ k)]
        rw [integral_finsetSum _ fun a _ ↦
          integrable_finsetSum _ fun b _ ↦ (hint a b).const_mul ((ψ i).ofLp a * (ψ k).ofLp b)]
        simp_rw [integral_finsetSum _ fun b _ ↦ (hint _ b).const_mul _, integral_const_mul]
        simp only [dotProduct, Matrix.mulVec, paramCovMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hicov, hkle k, dotProduct_smul, smul_eq_mul, ← euclidean_inner_eq_dot, ψ.inner_eq_ite]
      split_ifs with hik <;> simp [hik]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [integral_mul_const, hcov k]; simp [hki.symm])
    (fun hmem ↦ absurd (Finset.mem_univ i) hmem), integral_mul_const]
  simp [hcov i]
private lemma sum_tail_le_sum_mul_of_antitone {d_M r_M : ℕ} (lam α : Fin d_M → ℝ)
    (hanti : Antitone lam) (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (hr : r_M ≤ d_M)
    (hsum : ∑ i : Fin d_M, α i = (d_M : ℝ) - (r_M : ℝ)) :
    ∑ i : Fin d_M with r_M ≤ i.1, lam i ≤ ∑ i : Fin d_M, lam i * α i := by
  by_cases hlt : r_M < d_M
  · set t := lam ⟨r_M, hlt⟩; let w : Fin d_M → ℝ := fun i ↦ if r_M ≤ i.1 then 1 else 0
    have hw_sum : ∑ i : Fin d_M, w i = (d_M : ℝ) - (r_M : ℝ) := by
      have heq : (Finset.univ.filter fun i : Fin d_M ↦ i.1 < r_M) =
          Finset.univ.image (Fin.castLE hr) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin d_M ↦ r_M ≤ i.1)
      simp only [not_le, Finset.card_fin, heq,
        Finset.card_image_of_injective _ (Fin.castLE_injective hr)] at htot
      simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [show (Finset.univ.filter fun i : Fin d_M ↦ r_M ≤ i.1).card = d_M - r_M by omega,
        Nat.cast_sub hr]
    have hdiff : 0 ≤ ∑ i : Fin d_M, (lam i - t) * (α i - w i) := Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : r_M ≤ i.1
      · simp only [w, hi, ↓reduceIte]
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hanti (show (⟨r_M, hlt⟩ : Fin d_M) ≤ i from hi))) (sub_nonpos.mpr (h1 i))
      · simp only [w, hi, ↓reduceIte, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr
          (hanti (show i ≤ (⟨r_M, hlt⟩ : Fin d_M) from Nat.le_of_lt (Nat.lt_of_not_ge hi)))) (h0 i)
    have hexp : ∑ i : Fin d_M, (lam i - t) * (α i - w i) =
        (∑ i : Fin d_M, lam i * α i - ∑ i : Fin d_M, lam i * w i) -
          t * (∑ i : Fin d_M, α i - ∑ i : Fin d_M, w i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, hsum, hw_sum, sub_self, mul_zero, sub_zero] at hdiff
    simp only [w, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hdiff; linarith
  · have heq : r_M = d_M := Nat.le_antisymm hr (Nat.le_of_not_lt hlt)
    have hα0 : ∀ i : Fin d_M, α i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h0 j).mp (by rw [hsum, heq, sub_self]) i
        (Finset.mem_univ i)
    have hempty : (Finset.univ.filter fun i : Fin d_M ↦ r_M ≤ i.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; rw [heq]; exact i.isLt
    simp [hempty, hα0]

/-- Expected squared KLE truncation error equals the trailing eigenvalue sum `∑_{r_M ≤ i} λ_i`. -/
theorem integral_kle_truncation_error_sq {X : Type*} [MeasurableSpace X] {d_M r_M : ℕ}
    (ν_x : MeasureTheory.Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M))
    (mBar : EuclideanSpace ℝ (Fin d_M))
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ)
    (hr : r_M ≤ d_M)
    (hint : ∀ i j : Fin d_M, MeasureTheory.Integrable
      (fun x ↦ (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j) ν_x)
    (hkle : IsKLEEigenpair (paramCovMatrix ν_x m_rv mBar) ψ lam) :
    ∫ x, ‖(m_rv x - mBar) -
        WithLp.toLp 2
          (Matrix.qOrthProj 1 (kleTruncBasis ψ hr) *ᵥ (m_rv x - mBar).ofLp)‖ ^ 2 ∂ν_x =
      ∑ i : Fin d_M with r_M ≤ i.1, lam i := by
  rw [integral_kle_proj_error_eq_sum ν_x m_rv mBar ψ lam hint hkle (kleTruncBasis ψ hr)]
  have hproj : ∀ i : Fin d_M,
      WithLp.toLp 2 (Matrix.qOrthProj 1 (kleTruncBasis ψ hr) *ᵥ (ψ i).ofLp) =
        ∑ j : Fin r_M, ⟪ψ (Fin.castLE hr j), ψ i⟫_ℝ • ψ (Fin.castLE hr j) := fun i ↦ by
    rw [Matrix.qOrthProj_def, Matrix.mul_one, ← Matrix.mulVec_mulVec]; ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kleTruncBasis_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
      euclidean_inner_eq_dot, dotProduct]; congr 1
  have hterm : ∀ i : Fin d_M,
      lam i * ‖ψ i - WithLp.toLp 2 (Matrix.qOrthProj 1 (kleTruncBasis ψ hr) *ᵥ (ψ i).ofLp)‖ ^ 2 =
        if r_M ≤ i.1 then lam i else 0 := fun i ↦ by
    rw [hproj i]; by_cases hi : r_M ≤ i.1
    · simp only [hi, ↓reduceIte]
      have hzero : ∑ j : Fin r_M, ⟪ψ (Fin.castLE hr j), ψ i⟫_ℝ • ψ (Fin.castLE hr j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : Fin.castLE hr j ≠ i := fun h ↦ by
            have : (Fin.castLE hr j).1 < r_M := j.isLt; rw [h] at this; omega
          simp [ψ.inner_eq_ite, hne]
      rw [hzero, sub_zero, ψ.orthonormal.1 i, one_pow, mul_one]
    · simp only [hi, ↓reduceIte]
      let j₀ : Fin r_M := ⟨i.1, Nat.lt_of_not_ge hi⟩; have hj₀ : Fin.castLE hr j₀ = i := Fin.ext rfl
      have heq : ∑ j : Fin r_M, ⟪ψ (Fin.castLE hr j), ψ i⟫_ℝ • ψ (Fin.castLE hr j) = ψ i := by
        rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ by
          have hne : Fin.castLE hr j ≠ i := fun h ↦
            hjne (Fin.castLE_injective hr (h.trans hj₀.symm))
          simp [ψ.inner_eq_ite, hne]) (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), hj₀]; simp
      rw [heq, sub_self, norm_zero, sq, mul_zero, mul_zero]
  simp_rw [hterm, Finset.sum_filter]

/-- Ky Fan / Hilbert--Schmidt optimality of KLE: for any column-orthonormal matrix
`Ψ_m : Matrix (Fin d_M) (Fin r_M) ℝ` (`Ψ_mᵀ * Ψ_m = 1`), the expected squared projection error
is at least the trailing KLE eigenvalue sum `∑_{r_M ≤ i} λ_i`. -/
theorem kle_truncation_error_optimal {X : Type*} [MeasurableSpace X] {d_M r_M : ℕ}
    (ν_x : MeasureTheory.Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M))
    (mBar : EuclideanSpace ℝ (Fin d_M))
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ)
    (hr : r_M ≤ d_M)
    (hint : ∀ i j : Fin d_M, MeasureTheory.Integrable
      (fun x ↦ (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j) ν_x)
    (hkle : IsKLEEigenpair (paramCovMatrix ν_x m_rv mBar) ψ lam)
    (hanti : Antitone lam)
    {Ψ_m : Matrix (Fin d_M) (Fin r_M) ℝ} (hΨ : Ψ_mᵀ * Ψ_m = 1) :
    ∑ i : Fin d_M with r_M ≤ i.1, lam i ≤
      ∫ x, ‖(m_rv x - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (m_rv x - mBar).ofLp)‖ ^ 2 ∂ν_x := by
  rw [integral_kle_proj_error_eq_sum ν_x m_rv mBar ψ lam hint hkle Ψ_m]
  have hQ : Matrix.IsQOrthonormal (1 : Matrix (Fin d_M) (Fin d_M) ℝ) Ψ_m :=
    (Matrix.isQOrthonormal_def 1 Ψ_m).mpr (by simpa only [Matrix.mul_one] using hΨ)
  have hpyth : ∀ i : Fin d_M,
      ‖ψ i - WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (ψ i).ofLp)‖ ^ 2 =
        1 - (Ψ_mᵀ *ᵥ (ψ i).ofLp) ⬝ᵥ (Ψ_mᵀ *ᵥ (ψ i).ofLp) := fun i ↦ by
    have h := hQ.qNormSq_pythagorean Matrix.isSymm_one (ψ i).ofLp 0
    rw [Matrix.mulVec_zero, sub_zero, sub_zero, Matrix.qOrthProj_def, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hQ.qNormSq_mulVec] at h
    have hv : Matrix.qNormSq 1 (ψ i).ofLp = 1 := by
      rw [Matrix.qNormSq_def, Matrix.qInner_one, ← euclidean_inner_eq_dot,
        real_inner_self_eq_norm_sq, ψ.orthonormal.1 i, one_pow]
    have hsub : Matrix.qNormSq 1 ((ψ i).ofLp - Ψ_m *ᵥ Ψ_mᵀ *ᵥ (ψ i).ofLp) =
        ‖ψ i - WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (ψ i).ofLp)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_dot, Matrix.qNormSq_def,
        Matrix.qInner_one]
      congr 1 <;> simp [Matrix.qOrthProj_def, Matrix.mulVec_mulVec]
    linarith
  refine sum_tail_le_sum_mul_of_antitone lam
    (fun i ↦ ‖ψ i - WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (ψ i).ofLp)‖ ^ 2)
    hanti (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hr ?_
  · rw [hpyth i, dotProduct]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
      mul_self_nonneg ((Ψ_mᵀ *ᵥ (ψ i).ofLp) j)]
  · simp_rw [hpyth, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    let col : Fin r_M → EuclideanSpace ℝ (Fin d_M) := fun j ↦ WithLp.toLp 2 fun k ↦ Ψ_m k j
    have hrow : ∀ i : Fin d_M,
        (Ψ_mᵀ *ᵥ (ψ i).ofLp) ⬝ᵥ (Ψ_mᵀ *ᵥ (ψ i).ofLp) = ∑ j : Fin r_M, ⟪ψ i, col j⟫_ℝ ^ 2 :=
      fun i ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [sq, euclidean_inner_eq_dot, Matrix.mulVec, dotProduct]
        congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by simp [col, mul_comm]
    simp_rw [hrow]; rw [Finset.sum_comm]
    have hcol : ∀ j : Fin r_M, ∑ i : Fin d_M, ⟪ψ i, col j⟫_ℝ ^ 2 = 1 := fun j ↦ by
      rw [ψ.sum_sq_inner_right, ← real_inner_self_eq_norm_sq, euclidean_inner_eq_dot, dotProduct]
      have h1jj : (Ψ_mᵀ * Ψ_m) j j = 1 := by rw [hΨ, Matrix.one_apply_eq]
      simpa [col, Matrix.mul_apply] using h1jj
    simp [hcol]

/-- Direct optimality comparison: the truncated KLE basis achieves expected squared projection error
less than or equal to any other column-orthonormal rank-`r_M` basis `Ψ_m`. -/
theorem integral_kle_truncation_error_le {X : Type*} [MeasurableSpace X] {d_M r_M : ℕ}
    (ν_x : MeasureTheory.Measure X) (m_rv : X → EuclideanSpace ℝ (Fin d_M))
    (mBar : EuclideanSpace ℝ (Fin d_M))
    (ψ : OrthonormalBasis (Fin d_M) ℝ (EuclideanSpace ℝ (Fin d_M))) (lam : Fin d_M → ℝ)
    (hr : r_M ≤ d_M)
    (hint : ∀ i j : Fin d_M, MeasureTheory.Integrable
      (fun x ↦ (m_rv x - mBar).ofLp i * (m_rv x - mBar).ofLp j) ν_x)
    (hkle : IsKLEEigenpair (paramCovMatrix ν_x m_rv mBar) ψ lam)
    (hanti : Antitone lam)
    {Ψ_m : Matrix (Fin d_M) (Fin r_M) ℝ} (hΨ : Ψ_mᵀ * Ψ_m = 1) :
    ∫ x, ‖(m_rv x - mBar) -
        WithLp.toLp 2
          (Matrix.qOrthProj 1 (kleTruncBasis ψ hr) *ᵥ (m_rv x - mBar).ofLp)‖ ^ 2 ∂ν_x ≤
      ∫ x, ‖(m_rv x - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_m *ᵥ (m_rv x - mBar).ofLp)‖ ^ 2 ∂ν_x := by
  rw [integral_kle_truncation_error_sq ν_x m_rv mBar ψ lam hr hint hkle]
  exact kle_truncation_error_optimal ν_x m_rv mBar ψ lam hr hint hkle hanti hΨ
end ParameterKLE

/-! ### 4. Infinite-Dimensional Hilbert-Space Gaussian KLE Modes & Non-Vacuity Witness -/

section GaussianKLEModes
/-- Normalized Karhunen--Loève coordinate functional `m ↦ (√λ)⁻¹ ⟪m - mBar, e⟫_ℝ`. -/
noncomputable def kleNormalizedCoord {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] (mBar e : M) (lam : ℝ) (m : M) : ℝ :=
  (Real.sqrt lam)⁻¹ * ⟪m - mBar, e⟫_ℝ
/-- Evaluation formula for `kleNormalizedCoord`. -/
@[simp, grind =] theorem kleNormalizedCoord_apply {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] (mBar e : M) (lam : ℝ) (m : M) :
    kleNormalizedCoord mBar e lam m = (Real.sqrt lam)⁻¹ * ⟪m - mBar, e⟫_ℝ := by rfl
/-- Each normalized KLE eigenvector coordinate of `gaussianRandomField mBar C` with `‖e‖ = 1` and
`0 < lam` follows a standard normal distribution `N(0, 1)`. -/
theorem hasLaw_kleNormalizedCoord_gaussianReal {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (mBar : M) {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {e : M} {lam : ℝ} (he : ‖e‖ = 1) (hlam : 0 < lam) (heig : C e = lam • e) :
    ProbabilityTheory.HasLaw (kleNormalizedCoord mBar e lam)
      (ProbabilityTheory.gaussianReal 0 1) (gaussianRandomField mBar C) := by
  have heig' :
      ProbabilityTheory.centeredCovarianceOperator (gaussianRandomField mBar C) e = lam • e := by
    rw [centeredCovarianceOperator_gaussianRandomField mBar hpos htc, heig]
  have hid : ∫ x : M, id x ∂(gaussianRandomField mBar C) = mBar :=
    integral_gaussianRandomField mBar C
  have hlaw := ProbabilityTheory.IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
    (μ := gaussianRandomField mBar C) he hlam heig'
  rwa [hid] at hlaw
/-- Pairwise orthogonal KLE eigenvector coordinates of `gaussianRandomField mBar C` are mutually
independent (`iIndepFun`). -/
theorem iIndepFun_kleNormalizedCoord {ι M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (mBar : M) {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {e : ι → M} {lam : ι → ℝ} (heig : ∀ i, C (e i) = lam i • e i)
    (horth : Pairwise fun i j ↦ ⟪e i, e j⟫_ℝ = 0) :
    ProbabilityTheory.iIndepFun (fun i ↦ kleNormalizedCoord mBar (e i) (lam i))
      (gaussianRandomField mBar C) := by
  have heig' : ∀ i,
      ProbabilityTheory.centeredCovarianceOperator (gaussianRandomField mBar C) (e i) =
        lam i • e i := fun i ↦ by
    rw [centeredCovarianceOperator_gaussianRandomField mBar hpos htc, heig i]
  have hid : ∫ x : M, id x ∂(gaussianRandomField mBar C) = mBar :=
    integral_gaussianRandomField mBar C
  have hind := ProbabilityTheory.IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho
    (μ := gaussianRandomField mBar C) heig' horth
  rw [hid] at hind
  exact hind.comp (fun i (u : ℝ) ↦ (Real.sqrt (lam i))⁻¹ * u) (fun _ ↦ by fun_prop)

/-- Hilbert-basis Parseval trace/variance identity for `gaussianRandomField mBar C`: for any
positive trace-class covariance `C` and any `HilbertBasis ι ℝ M`,
`∑' i, ⟪C (b i), b i⟫_ℝ = ∫ m, ‖m - mBar‖ ^ 2 ∂(gaussianRandomField mBar C)`. -/
theorem tsum_inner_gaussianRandomField_eq_integral_norm_sq {ι M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (mBar : M) {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (b : HilbertBasis ι ℝ M) :
    (∑' i, ⟪C (b i), b i⟫_ℝ) = ∫ m, ‖m - mBar‖ ^ 2 ∂(gaussianRandomField mBar C) := by
  have hLp : MemLp (id : M → M) 2 (gaussianRandomField mBar C) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have htsum := ProbabilityTheory.tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq hLp b
  simpa only [centeredCovarianceOperator_gaussianRandomField mBar hpos htc, id_eq,
    integral_gaussianRandomField mBar C] using htsum

/-- Concrete 2D non-degenerate Gaussian KLE witness: `mBar = (-1, 1)`, positive definite
covariance `diag(4, 1)`, strictly ordered eigenvalues `4 > 1 > 0`, rank-1 KLE truncation error `= 1`
(strictly optimal over `![![0], ![1]]`), and independent standard normal KLE modes. -/
theorem gaussianKLE_nonvacuity_witness :
    let mBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let ψ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    let lam : Fin 2 → ℝ := ![4, 1]
    let C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ProbabilityTheory.hilbertBasisDiagCLM ψ.toHilbertBasis lam
    let ν_m : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) := gaussianRandomField mBar C
    let C_m : Matrix (Fin 2) (Fin 2) ℝ := paramCovMatrix ν_m id mBar
    let Ψ_alt : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    C.IsPositive ∧
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).finiteSubmodule ∧
      ∫ m, m ∂ν_m = mBar ∧ ProbabilityTheory.centeredCovarianceOperator ν_m = C ∧
      C_m = Matrix.diagonal ![4, 1] ∧ C_m.PosDef ∧
      Antitone lam ∧ 0 < lam 1 ∧ lam 1 < lam 0 ∧ IsKLEEigenpair C_m ψ lam ∧
      (∫ m, ‖(m - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 (kleTruncBasis ψ (by decide : 1 ≤ 2)) *ᵥ
            (m - mBar).ofLp)‖ ^ 2 ∂ν_m = 1) ∧
      (Ψ_altᵀ * Ψ_alt = 1) ∧
      (∫ m, ‖(m - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 (kleTruncBasis ψ (by decide : 1 ≤ 2)) *ᵥ
            (m - mBar).ofLp)‖ ^ 2 ∂ν_m <
        ∫ m, ‖(m - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_alt *ᵥ (m - mBar).ofLp)‖ ^ 2 ∂ν_m) ∧
      (∀ i : Fin 2, ProbabilityTheory.HasLaw (kleNormalizedCoord mBar (ψ i) (lam i))
        (ProbabilityTheory.gaussianReal 0 1) ν_m) ∧
      ProbabilityTheory.iIndepFun (fun i ↦ kleNormalizedCoord mBar (ψ i) (lam i)) ν_m := by
  intro mBar ψ lam C ν_m C_m Ψ_alt
  have hpos : C.IsPositive := ProbabilityTheory.isPositive_hilbertBasisDiagCLM ψ.toHilbertBasis
    fun i ↦ by fin_cases i <;> norm_num [lam]
  have htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).finiteSubmodule :=
    ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass ψ.toHilbertBasis Summable.of_finite
  have hC_apply : ∀ i : Fin 2, C (ψ i) = lam i • ψ i := fun i ↦ by
    simpa [C] using ProbabilityTheory.hilbertBasisDiagCLM_apply_basis ψ.toHilbertBasis
      ⟨4, by rintro _ ⟨k, rfl⟩; fin_cases k <;> norm_num [lam]⟩ i
  have hmean : ∫ m, m ∂ν_m = mBar := integral_gaussianRandomField mBar C
  have hcov_op : ProbabilityTheory.centeredCovarianceOperator ν_m = C :=
    centeredCovarianceOperator_gaussianRandomField mBar hpos htc
  have hcoord_inner : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), v.ofLp i = ⟪v, ψ i⟫_ℝ :=
    fun v i ↦ by
      rw [euclidean_inner_eq_dot, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [ψ, EuclideanSpace.basisFun_apply]
  have hlin_mem : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), MemLp L 2 ν_m := fun L ↦
    (memLp_map_measure_iff aestronglyMeasurable_id L.continuous.aemeasurable).1 (by
      rw [ProbabilityTheory.IsGaussian.map_eq_gaussianReal L]
      simpa using ProbabilityTheory.memLp_id_gaussianReal (2 : NNReal))
  have hmem_id : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 ν_m := by
    rw [show (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun m ↦ ∑ k : Fin 2, (innerSL ℝ (ψ k) m) • ψ k from by funext m; exact (ψ.sum_repr' m).symm]
    exact memLp_finsetSum Finset.univ fun k _ ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ψ k)).comp_memLp' (hlin_mem (innerSL ℝ (ψ k)))
  have hint : ∀ i j : Fin 2,
      Integrable (fun m : EuclideanSpace ℝ (Fin 2) ↦ (m - mBar).ofLp i * (m - mBar).ofLp j) ν_m :=
    fun i j ↦ by
      have hcoord : ∀ k : Fin 2,
          MemLp (fun m : EuclideanSpace ℝ (Fin 2) ↦ (m - mBar).ofLp k) 2 ν_m := fun k ↦ by
        rw [show (fun m : EuclideanSpace ℝ (Fin 2) ↦ (m - mBar).ofLp k) =
          fun m ↦ innerSL ℝ (ψ k) m - ⟪mBar, ψ k⟫_ℝ from by
            ext m; rw [hcoord_inner, inner_sub_left, innerSL_apply_apply, real_inner_comm]]
        exact (hlin_mem (innerSL ℝ (ψ k))).sub (memLp_const _)
      exact (hcoord i).integrable_mul (hcoord j)
  have hCm : C_m = Matrix.diagonal ![4, 1] := by
    ext i j; change paramCovMatrix ν_m id mBar i j = Matrix.diagonal ![4, 1] i j
    rw [paramCovMatrix_apply]; simp_rw [hcoord_inner _ i, hcoord_inner _ j]
    have hicov := ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral hmem_id (ψ i) (ψ j)
    rw [show ∫ x : EuclideanSpace ℝ (Fin 2), id x ∂ν_m = mBar from hmean,
      hcov_op, hC_apply i, inner_smul_left, RCLike.conj_to_real, ψ.inner_eq_ite] at hicov
    dsimp only [id_eq]; rw [← hicov]; fin_cases i <;> fin_cases j <;> simp [lam]
  have hkle : IsKLEEigenpair C_m ψ lam := fun i ↦ by
    rw [hCm]; ext k; fin_cases i <;> fin_cases k <;>
      simp [ψ, EuclideanSpace.basisFun_apply, lam, Matrix.mulVec, dotProduct]
  have htrunc :
      ∫ m, ‖(m - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 (kleTruncBasis ψ (by decide : 1 ≤ 2)) *ᵥ
            (m - mBar).ofLp)‖ ^ 2 ∂ν_m = 1 := by
    change ∫ x, ‖(id x - mBar) - WithLp.toLp 2
      (Matrix.qOrthProj 1 (kleTruncBasis ψ (by decide : 1 ≤ 2)) *ᵥ (id x - mBar).ofLp)‖ ^ 2 ∂ν_m = 1
    rw [integral_kle_truncation_error_sq ν_m id mBar ψ lam (by decide : 1 ≤ 2) hint hkle,
      Finset.sum_filter, Fin.sum_univ_two]; norm_num [lam]
  have halt_err :
      ∫ m, ‖(m - mBar) -
          WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_alt *ᵥ (m - mBar).ofLp)‖ ^ 2 ∂ν_m = 4 := by
    change ∫ x, ‖(id x - mBar) -
        WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_alt *ᵥ (id x - mBar).ofLp)‖ ^ 2 ∂ν_m = 4
    rw [integral_kle_proj_error_eq_sum ν_m id mBar ψ lam hint hkle Ψ_alt, Fin.sum_univ_two]
    have hproj0 : Matrix.qOrthProj 1 Ψ_alt *ᵥ (ψ 0).ofLp = 0 := by
      ext k; fin_cases k <;> (simp only [Matrix.qOrthProj_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Ψ_alt, ψ, EuclideanSpace.basisFun_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]; norm_num)
    have hproj1 : WithLp.toLp 2 (Matrix.qOrthProj 1 Ψ_alt *ᵥ (ψ 1).ofLp) = ψ 1 := by
      ext k; fin_cases k <;> (simp only [Matrix.qOrthProj_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Ψ_alt, ψ, EuclideanSpace.basisFun_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num)
    rw [hproj0, WithLp.toLp_zero, sub_zero, ψ.orthonormal.1 0, hproj1, sub_self, norm_zero]
    norm_num [lam]
  refine ⟨hpos, htc, hmean, hcov_op, hCm,
    by rw [hCm]; exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam],
    by norm_num [lam], by norm_num [lam], hkle, htrunc,
    by ext i j; fin_cases i; fin_cases j; simp [Ψ_alt, Matrix.mul_apply, Fin.sum_univ_two],
    by rw [htrunc, halt_err]; norm_num,
    fun i ↦ hasLaw_kleNormalizedCoord_gaussianReal mBar hpos htc (ψ.orthonormal.1 i)
      (by fin_cases i <;> norm_num [lam]) (hC_apply i),
    iIndepFun_kleNormalizedCoord mBar hpos htc hC_apply (fun i j hij ↦ ψ.orthonormal.2 hij)⟩
end GaussianKLEModes

end Papers.arxiv_2305_20053

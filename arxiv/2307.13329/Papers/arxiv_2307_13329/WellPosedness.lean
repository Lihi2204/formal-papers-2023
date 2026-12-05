module

/- Source paper attribution (adapted work):
   Creators/Authors: Ryo Ikehata, Xiaoyan Li.
   Title: L^2-growth property for wave equations with higher derivative terms.
   Source: arXiv:2307.13329 (2023-07-25), https://arxiv.org/abs/2307.13329.
   Copyright (c) 2023 Ryo Ikehata and Xiaoyan Li (retained under the license).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted
   from the source preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Sobolev.FourierPlancherel
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2307_13329.Preliminaries
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semigroup Well-Posedness and Fourier Representation for Wave Equations with Higher Derivatives

This module establishes the semigroup well-posedness, energy conservation, and exact Fourier
representation for the Cauchy problem `u_tt - Δu - Δu_tt = 0` on `ℝⁿ` with initial data
`(u₀, u₁) ∈ H¹(ℝⁿ) × H¹(ℝⁿ)`.

## Main declarations

* `Papers.arxiv_2307_13329.gradPairingForm`, `Papers.arxiv_2307_13329.ellipticOpP`,
  `Papers.arxiv_2307_13329.ellipticOpP_inner`, `Papers.arxiv_2307_13329.ellipticOpP_unique`,
  `norm_ellipticOpP_le`, `opNorm_ellipticOpP_le_one`,
  `Papers.arxiv_2307_13329.ellipticOpP_fourier_ae`,
  `Papers.arxiv_2307_13329.ellipticOpP_fourier_dispersionSymbol_ae`.
* `Papers.arxiv_2307_13329.waveGeneratorA`, `Papers.arxiv_2307_13329.norm_waveGeneratorA_le`,
  `Papers.arxiv_2307_13329.inner_waveGeneratorA_self`,
  `Papers.arxiv_2307_13329.inner_waveGeneratorA_self_le`,
  `Papers.arxiv_2307_13329.dissipativeShiftB`,
  `Papers.arxiv_2307_13329.isDissipative_dissipativeShiftB`,
  `Papers.arxiv_2307_13329.laxMilgramForm`, `Papers.arxiv_2307_13329.isCoercive_laxMilgramForm`,
  `Papers.arxiv_2307_13329.surjective_id_sub_waveGeneratorA`,
  `Papers.arxiv_2307_13329.isMDissipative_dissipativeShiftB`.
* `Papers.arxiv_2307_13329.waveSemigroup`, `Papers.arxiv_2307_13329.waveSemigroup_generator`,
  `Papers.arxiv_2307_13329.waveSemigroup_eq_boundedPerturbation`,
  `Papers.arxiv_2307_13329.waveSemigroup_hasGrowthBound_half`.
* `Papers.arxiv_2307_13329.not_isDissipative_waveGeneratorA`,
  `Papers.arxiv_2307_13329.not_exists_contractionSemigroup_waveGeneratorA`,
  `Papers.arxiv_2307_13329.exists_time_norm_waveSemigroup_gt`.
* `Papers.arxiv_2307_13329.waveState`, `Papers.arxiv_2307_13329.waveSolution`,
  `Papers.arxiv_2307_13329.theorem_2_1_wellPosedness`,
  `Papers.arxiv_2307_13329.paperFourierL2_waveSolution_ae`,
  `Papers.arxiv_2307_13329.paperFourierL2_waveSolution_zero_ae`,
  `Papers.arxiv_2307_13329.norm_value_waveSolution_zero_sq_eq`.

## Source correspondence

`main.tex` (`arXiv:2307.13329`, 2023-07-25):
* `\eqref{c1222}`–`\eqref{c1228}`: `Papers.arxiv_2307_13329.ellipticOpP` and its Riesz and Fourier
  characterizations.
* `\eqref{ike-1001}`, `\eqref{c1229}`–`\eqref{c1236}`: `Papers.arxiv_2307_13329.waveGeneratorA`,
  `Papers.arxiv_2307_13329.dissipativeShiftB`, `Papers.arxiv_2307_13329.laxMilgramForm`, and
  m-dissipativity.
* Lemma 2.1 (`\label{c1235}`): `Papers.arxiv_2307_13329.waveSemigroup`,
  `Papers.arxiv_2307_13329.waveSemigroup_hasGrowthBound_half`, and the contraction counterexamples.
* Theorem 2.1 and `\eqref{i-1}`: `Papers.arxiv_2307_13329.theorem_2_1_wellPosedness`.
* `\eqref{5}`–`\eqref{7}`: `Papers.arxiv_2307_13329.paperFourierL2_waveSolution_ae`,
  `Papers.arxiv_2307_13329.paperFourierL2_waveSolution_zero_ae`, and
  `Papers.arxiv_2307_13329.norm_value_waveSolution_zero_sq_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_13329

open MeasureTheory Filter Topology Real TopologicalSpace
open scoped ENNReal NNReal FourierTransform InnerProductSpace SchwartzMap

/-- Shortcut normed group instance on `H1Space n`. -/
local instance instNormedAddCommGroupH1 (n : ℕ) :
    NormedAddCommGroup (H1Space n) := inferInstance

/-- Shortcut inner product space instance on `H1Space n`. -/
local instance instInnerProductSpaceH1 (n : ℕ) :
    InnerProductSpace ℝ (H1Space n) := inferInstance

/-- Shortcut complete space instance on `H1Space n`. -/
local instance instCompleteSpaceH1 (n : ℕ) :
    CompleteSpace (H1Space n) := inferInstance

/-- Shortcut normed group instance on `EnergySpace n`. -/
local instance instNormedAddCommGroupEnergy (n : ℕ) :
    NormedAddCommGroup (EnergySpace n) := inferInstance

/-- Shortcut normed space instance on `EnergySpace n`. -/
local instance instNormedSpaceEnergy (n : ℕ) :
    NormedSpace ℝ (EnergySpace n) := inferInstance

/-- Shortcut complete space instance on `EnergySpace n`. -/
local instance instCompleteSpaceEnergy (n : ℕ) :
    CompleteSpace (EnergySpace n) := inferInstance

/-! ### Elliptic Operator `P = (I - Δ)⁻¹(-Δ)` on `H1Space n` -/

section EllipticOperator

/-- The continuous bilinear Dirichlet pairing `(u, φ) ↦ ⟪∇u, ∇φ⟫_{L²}` on `H¹(ℝⁿ)`. -/
def gradPairingForm (n : ℕ) : H1Space n →L[ℝ] H1Space n →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ) TauCeti.W1p.gradientL TauCeti.W1p.gradientL

/-- Definitional unfolding of `gradPairingForm`. -/
theorem gradPairingForm_def (n : ℕ) :
    gradPairingForm n =
      ContinuousLinearMap.bilinearComp (innerSL ℝ) TauCeti.W1p.gradientL TauCeti.W1p.gradientL :=
  rfl

/-- Evaluation of `gradPairingForm`. -/
@[grind =]
theorem gradPairingForm_apply (n : ℕ) (u φ : H1Space n) :
    gradPairingForm n u φ = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ := by
  rw [gradPairingForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply, real_inner_comm]

/-- The elliptic operator `P = (I - Δ)⁻¹ (-Δ)` on `H¹(ℝⁿ)`, constructed via Riesz
representation from `gradPairingForm`. -/
def ellipticOpP (n : ℕ) : H1Space n →L[ℝ] H1Space n :=
  ((InnerProductSpace.toDual ℝ (H1Space n)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (gradPairingForm n)

/-- Definitional unfolding of `ellipticOpP`. -/
theorem ellipticOpP_def (n : ℕ) :
    ellipticOpP n =
      ((InnerProductSpace.toDual ℝ
        (H1Space n)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (gradPairingForm n) := rfl

/-- Variational characterization `\eqref{1227}`: `⟪P u, φ⟫_{H¹} = ⟪∇u, ∇φ⟫_{L²}`. -/
@[grind =]
theorem ellipticOpP_inner {n : ℕ} (u φ : H1Space n) :
    ⟪ellipticOpP n u, φ⟫_ℝ = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ := by
  rw [ellipticOpP_def]
  change ⟪InnerProductSpace.continuousLinearMapOfBilin (gradPairingForm n) u, φ⟫_ℝ = _
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply, gradPairingForm_apply]

private lemma setIntegral_top_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))), f x =
      ∫ x : EuclideanSpace ℝ (Fin n), f x := by
  simp only [Opens.coe_top, setIntegral_univ]

private lemma inner_h1_eq_inner_value_add_inner_gradient {n : ℕ} (y φ : H1Space n) :
    ⟪y, φ⟫_ℝ =
      ⟪TauCeti.W1p.value y, TauCeti.W1p.value φ⟫_ℝ +
        ⟪TauCeti.W1p.gradient y, TauCeti.W1p.gradient φ⟫_ℝ := by
  rw [TauCeti.W1p.inner_eq_integral, TauCeti.W1p.inner_value_eq_setIntegral, L2.inner_def,
    setIntegral_top_eq, setIntegral_top_eq]

/-- Expanded `L²` value-gradient pairing form of `\eqref{1227}`. -/
theorem ellipticOpP_inner_value_gradient {n : ℕ} (u φ : H1Space n) :
    ⟪TauCeti.W1p.value (ellipticOpP n u), TauCeti.W1p.value φ⟫_ℝ +
        ⟪TauCeti.W1p.gradient (ellipticOpP n u), TauCeti.W1p.gradient φ⟫_ℝ =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ := by
  rw [← inner_h1_eq_inner_value_add_inner_gradient, ellipticOpP_inner]

/-- Uniqueness `\eqref{c1223}`–`\eqref{c1224}` of solutions to the variational equation for `P`. -/
theorem ellipticOpP_unique {n : ℕ} (u y₁ y₂ : H1Space n)
    (h₁ : ∀ φ : H1Space n, ⟪y₁, φ⟫_ℝ = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ)
    (h₂ : ∀ φ : H1Space n, ⟪y₂, φ⟫_ℝ = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ) :
    y₁ = y₂ := by
  have hdiff : ⟪y₁ - y₂, y₁ - y₂⟫_ℝ = 0 := by
    rw [inner_sub_left, h₁ (y₁ - y₂), h₂ (y₁ - y₂), sub_self]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Any `y ∈ H¹(ℝⁿ)` solving `⟪y, φ⟫_{H¹} = ⟪∇u, ∇φ⟫_{L²}` for all `φ` equals `ellipticOpP n u`. -/
theorem eq_ellipticOpP_of_forall_inner_eq {n : ℕ} {u y : H1Space n}
    (h : ∀ φ : H1Space n, ⟪y, φ⟫_ℝ = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ) :
    y = ellipticOpP n u :=
  ellipticOpP_unique u y (ellipticOpP n u) h (ellipticOpP_inner u)

/-- Pointwise bound `‖P u‖_{H¹} ≤ ‖u‖_{H¹}`. -/
theorem norm_ellipticOpP_le {n : ℕ} (u : H1Space n) : ‖ellipticOpP n u‖ ≤ ‖u‖ := by
  by_cases hy : ellipticOpP n u = 0
  · simp [hy]
  · have hy_pos : 0 < ‖ellipticOpP n u‖ := norm_pos_iff.mpr hy
    have hsq : ‖ellipticOpP n u‖ * ‖ellipticOpP n u‖ ≤ ‖u‖ * ‖ellipticOpP n u‖ := by
      calc ‖ellipticOpP n u‖ * ‖ellipticOpP n u‖
          = ⟪ellipticOpP n u, ellipticOpP n u⟫_ℝ := (real_inner_self_eq_norm_mul_norm _).symm
        _ = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (ellipticOpP n u)⟫_ℝ :=
            ellipticOpP_inner u (ellipticOpP n u)
        _ ≤ ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient (ellipticOpP n u)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖ellipticOpP n u‖ :=
            mul_le_mul (TauCeti.W1p.norm_gradient_le u)
              (TauCeti.W1p.norm_gradient_le (ellipticOpP n u)) (norm_nonneg _) (norm_nonneg _)
    exact le_of_mul_le_mul_right hsq hy_pos

/-- Operator-norm bound `‖P‖ ≤ 1` on `H¹(ℝⁿ)`. -/
theorem opNorm_ellipticOpP_le_one (n : ℕ) : ‖ellipticOpP n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_ellipticOpP_le u

/-- Exact Fourier multiplier identity `\eqref{c1228}` for `ellipticOpP`:
`\hat{Pu}(ξ) = (‖ξ‖² / (1 + ‖ξ‖²)) \hat{u}(ξ)` almost everywhere. -/
theorem ellipticOpP_fourier_ae {n : ℕ} (u : H1Space n) :
    (⇑(paperFourierL2 n (TauCeti.W1p.toComplexLp (ellipticOpP n u))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        (paperFourierL2 n (TauCeti.W1p.toComplexLp u)) ξ := by
  let c : ℂ := (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
  have hboch := TauCeti.W1p.bochnerPlancherelEquiv_eq_mul_of_forall_inner_eq_gradient
    (ellipticOpP_inner u)
  have h1 := Lp.coeFn_smul c
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (TauCeti.W1p.toComplexLp (ellipticOpP n u)))
  have h2 := Lp.coeFn_smul c
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (TauCeti.W1p.toComplexLp u))
  filter_upwards [hboch, h1, h2] with ξ hξ hξ1 hξ2
  rw [paperFourierL2_apply, paperFourierL2_apply]
  change (⇑(c • Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (TauCeti.W1p.toComplexLp (ellipticOpP n u)))) ξ =
    ((‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      (⇑(c • Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
        (TauCeti.W1p.toComplexLp u))) ξ
  rw [hξ1, hξ2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hξ]
  ring

/-- Dispersion-symbol form of `\eqref{c1228}`: `\hat{Pu}(ξ) = f(‖ξ‖)² \hat{u}(ξ)` a.e. -/
theorem ellipticOpP_fourier_dispersionSymbol_ae {n : ℕ} (u : H1Space n) :
    (⇑(paperFourierL2 n (TauCeti.W1p.toComplexLp (ellipticOpP n u))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((dispersionSymbol ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (paperFourierL2 n (TauCeti.W1p.toComplexLp u)) ξ := by
  filter_upwards [ellipticOpP_fourier_ae u] with ξ hξ
  rw [hξ, dispersionSymbol_def, div_pow, Real.sq_sqrt (by positivity)]

end EllipticOperator

/-! ### First-Order Generator `𝒜` and m-Dissipativity of `ℬ = 𝒜 - (1/2) I` -/

section MatrixGenerator

private lemma norm_ofLp_fst_le {n : ℕ} (U : EnergySpace n) :
    ‖(WithLp.ofLp U).1‖ ≤ ‖U‖ := by
  have hsq : ‖(WithLp.ofLp U).1‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 U, WithLp.fst, WithLp.snd]
    linarith [sq_nonneg ‖(WithLp.ofLp U).2‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma norm_ofLp_snd_le {n : ℕ} (U : EnergySpace n) :
    ‖(WithLp.ofLp U).2‖ ≤ ‖U‖ := by
  have hsq : ‖(WithLp.ofLp U).2‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 U, WithLp.fst, WithLp.snd]
    linarith [sq_nonneg ‖(WithLp.ofLp U).1‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private def energyFstL (n : ℕ) : EnergySpace n →L[ℝ] H1Space n :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ (WithLp.ofLp U).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun U ↦ by
      change ‖(WithLp.ofLp U).1‖ ≤ 1 * ‖U‖
      rw [one_mul]
      exact norm_ofLp_fst_le U)

private def energySndL (n : ℕ) : EnergySpace n →L[ℝ] H1Space n :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ (WithLp.ofLp U).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun U ↦ by
      change ‖(WithLp.ofLp U).2‖ ≤ 1 * ‖U‖
      rw [one_mul]
      exact norm_ofLp_snd_le U)

private lemma energyFstL_apply (n : ℕ) (U : EnergySpace n) :
    energyFstL n U = (WithLp.ofLp U).1 := rfl

private lemma energySndL_apply (n : ℕ) (U : EnergySpace n) :
    energySndL n U = (WithLp.ofLp U).2 := rfl

private lemma norm_waveGeneratorA_apply_le (n : ℕ) (U : EnergySpace n) :
    ‖WithLp.toLp 2 ((WithLp.ofLp U).2, -ellipticOpP n (WithLp.ofLp U).1)‖ ≤ ‖U‖ := by
  have h1 : ‖WithLp.toLp 2 ((WithLp.ofLp U).2, -ellipticOpP n (WithLp.ofLp U).1)‖ ^ 2 =
      ‖(WithLp.ofLp U).2‖ ^ 2 + ‖ellipticOpP n (WithLp.ofLp U).1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (WithLp.toLp 2 ((WithLp.ofLp U).2,
        -ellipticOpP n (WithLp.ofLp U).1))).1‖ ^ 2 +
      ‖(WithLp.ofLp (WithLp.toLp 2 ((WithLp.ofLp U).2,
        -ellipticOpP n (WithLp.ofLp U).1))).2‖ ^ 2 = _
    rw [WithLp.ofLp_toLp, norm_neg]
  have h2 : ‖U‖ ^ 2 = ‖(WithLp.ofLp U).1‖ ^ 2 + ‖(WithLp.ofLp U).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 U]
    rfl
  have hp : ‖ellipticOpP n (WithLp.ofLp U).1‖ ^ 2 ≤ ‖(WithLp.ofLp U).1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_ellipticOpP_le (WithLp.ofLp U).1) 2
  have hsq : ‖WithLp.toLp 2 ((WithLp.ofLp U).2, -ellipticOpP n (WithLp.ofLp U).1)‖ ^ 2 ≤
      ‖U‖ ^ 2 := by
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- The first-order matrix operator `𝒜(u, v) = (v, -Pu)` on `EnergySpace n`. -/
def waveGeneratorA (n : ℕ) : EnergySpace n →L[ℝ] EnergySpace n :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ WithLp.toLp 2 ((WithLp.ofLp U).2, -ellipticOpP n (WithLp.ofLp U).1)
      map_add' := fun U V ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · simp [WithLp.ofLp_add]
        · simp only [WithLp.ofLp_add, Prod.snd_add, map_add, Prod.fst_add]
          abel
      map_smul' := fun c U ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [WithLp.ofLp_smul] }
    1 fun U ↦ by
      change ‖WithLp.toLp 2 ((WithLp.ofLp U).2, -ellipticOpP n (WithLp.ofLp U).1)‖ ≤ 1 * ‖U‖
      rw [one_mul]
      exact norm_waveGeneratorA_apply_le n U

/-- Definitional unfolding of `waveGeneratorA`. -/
theorem waveGeneratorA_def (n : ℕ) (U : EnergySpace n) :
    waveGeneratorA n U =
      WithLp.toLp 2 ((WithLp.ofLp U).2, -ellipticOpP n (WithLp.ofLp U).1) := rfl

/-- First component of `waveGeneratorA n U`. -/
@[grind =]
theorem waveGeneratorA_fst (n : ℕ) (U : EnergySpace n) :
    (WithLp.ofLp (waveGeneratorA n U)).1 = (WithLp.ofLp U).2 := rfl

/-- Second component of `waveGeneratorA n U`. -/
@[grind =]
theorem waveGeneratorA_snd (n : ℕ) (U : EnergySpace n) :
    (WithLp.ofLp (waveGeneratorA n U)).2 = -ellipticOpP n (WithLp.ofLp U).1 := rfl

/-- Operator-norm bound `‖𝒜‖ ≤ 1` on `EnergySpace n`. -/
theorem norm_waveGeneratorA_le (n : ℕ) : ‖waveGeneratorA n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Exact inner product `⟪𝒜 U, U⟫_{ℋ} = ⟪v, u⟫_{L²}` for `U = (u, v)`. -/
theorem inner_waveGeneratorA_self {n : ℕ} (U : EnergySpace n) :
    ⟪waveGeneratorA n U, U⟫_ℝ =
      ⟪TauCeti.W1p.value (WithLp.ofLp U).2, TauCeti.W1p.value (WithLp.ofLp U).1⟫_ℝ := by
  rw [WithLp.prod_inner_apply, waveGeneratorA_fst, waveGeneratorA_snd, inner_neg_left,
    ellipticOpP_inner, inner_h1_eq_inner_value_add_inner_gradient,
    real_inner_comm (TauCeti.W1p.gradient _)]
  ring

/-- Quadratic bound `\eqref{ike-1001}`: `⟪𝒜 U, U⟫_{ℋ} ≤ (1 / 2) ‖U‖_{ℋ}²`. -/
theorem inner_waveGeneratorA_self_le {n : ℕ} (U : EnergySpace n) :
    ⟪waveGeneratorA n U, U⟫_ℝ ≤ (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
  rw [inner_waveGeneratorA_self, WithLp.prod_norm_sq_eq_of_L2 U, WithLp.fst, WithLp.snd]
  have h1 : ⟪TauCeti.W1p.value (WithLp.ofLp U).2, TauCeti.W1p.value (WithLp.ofLp U).1⟫_ℝ ≤
      ‖TauCeti.W1p.value (WithLp.ofLp U).2‖ * ‖TauCeti.W1p.value (WithLp.ofLp U).1‖ :=
    real_inner_le_norm _ _
  have h2 : ‖TauCeti.W1p.value (WithLp.ofLp U).2‖ * ‖TauCeti.W1p.value (WithLp.ofLp U).1‖ ≤
      (1 / 2 : ℝ) *
        (‖TauCeti.W1p.value (WithLp.ofLp U).1‖ ^ 2 + ‖TauCeti.W1p.value (WithLp.ofLp U).2‖ ^ 2) :=
    by nlinarith [sq_nonneg (‖TauCeti.W1p.value (WithLp.ofLp U).1‖ -
      ‖TauCeti.W1p.value (WithLp.ofLp U).2‖)]
  have h3 : ‖TauCeti.W1p.value (WithLp.ofLp U).1‖ ^ 2 ≤ ‖(WithLp.ofLp U).1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le _) 2
  have h4 : ‖TauCeti.W1p.value (WithLp.ofLp U).2‖ ^ 2 ≤ ‖(WithLp.ofLp U).2‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le _) 2
  linarith

/-- The shifted dissipative operator `ℬ := 𝒜 - (1 / 2) ℐ` on `EnergySpace n`. -/
def dissipativeShiftB (n : ℕ) : EnergySpace n →L[ℝ] EnergySpace n :=
  waveGeneratorA n - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EnergySpace n)

/-- Definitional unfolding of `dissipativeShiftB`. -/
theorem dissipativeShiftB_def (n : ℕ) :
    dissipativeShiftB n =
      waveGeneratorA n - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EnergySpace n) := rfl

/-- Pointwise evaluation of `dissipativeShiftB`. -/
@[simp, grind =]
theorem dissipativeShiftB_apply (n : ℕ) (U : EnergySpace n) :
    dissipativeShiftB n U = waveGeneratorA n U - (1 / 2 : ℝ) • U := rfl

private lemma isDissipative_sub_half_id_of_inner_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →L[ℝ] X)
    (hA : ∀ x : X, ⟪A x, x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2) :
    TauCeti.Semigroups.IsDissipative
      ((A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X).toLinearMap.toPMap ⊤) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro x
  change ⟪(A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X) (x : X), (x : X)⟫_ℝ ≤ 0
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hA (x : X)]

/-- The shifted operator `ℬ = 𝒜 - (1 / 2) ℐ` is dissipative on `EnergySpace n`. -/
theorem isDissipative_dissipativeShiftB (n : ℕ) :
    TauCeti.Semigroups.IsDissipative ((dissipativeShiftB n).toLinearMap.toPMap ⊤) :=
  isDissipative_sub_half_id_of_inner_le (waveGeneratorA n) inner_waveGeneratorA_self_le

/-- The bilinear form `Λ(u, h) = 2 ⟪∇u, ∇h⟫_{L²} + ⟪u, h⟫_{L²}` from `\eqref{c1236}`. -/
def laxMilgramForm (n : ℕ) : H1Space n →L[ℝ] H1Space n →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u h ↦ 2 * ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient h⟫_ℝ +
        ⟪TauCeti.W1p.value u, TauCeti.W1p.value h⟫_ℝ)
      (fun u₁ u₂ h ↦ by
        simp only [TauCeti.W1p.gradient_add, inner_add_left, ← TauCeti.W1p.valueL_apply, map_add]
        ring)
      (fun c u h ↦ by
        have h1 : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
          simp only [← TauCeti.W1p.gradientL_apply, map_smul]
        have h2 : TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u := by
          simp only [← TauCeti.W1p.valueL_apply, map_smul]
        rw [h1, h2, real_inner_smul_left, real_inner_smul_left, smul_eq_mul]
        ring)
      (fun u h₁ h₂ ↦ by
        simp only [TauCeti.W1p.gradient_add, inner_add_right, ← TauCeti.W1p.valueL_apply, map_add]
        ring)
      (fun c u h ↦ by
        have h1 : TauCeti.W1p.gradient (c • h) = c • TauCeti.W1p.gradient h := by
          simp only [← TauCeti.W1p.gradientL_apply, map_smul]
        have h2 : TauCeti.W1p.value (c • h) = c • TauCeti.W1p.value h := by
          simp only [← TauCeti.W1p.valueL_apply, map_smul]
        rw [h1, h2, real_inner_smul_right, real_inner_smul_right, smul_eq_mul]
        ring))
    3 fun u h ↦ by
      dsimp only [LinearMap.mk₂_apply]
      have h1 : |⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient h⟫_ℝ| ≤ ‖u‖ * ‖h‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (TauCeti.W1p.norm_gradient_le u)
          (TauCeti.W1p.norm_gradient_le h) (norm_nonneg _) (norm_nonneg _))
      have h2 : |⟪TauCeti.W1p.value u, TauCeti.W1p.value h⟫_ℝ| ≤ ‖u‖ * ‖h‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (TauCeti.W1p.norm_value_le u)
          (TauCeti.W1p.norm_value_le h) (norm_nonneg _) (norm_nonneg _))
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)

/-- Evaluation of `laxMilgramForm`. -/
@[grind =]
theorem laxMilgramForm_apply (n : ℕ) (u h : H1Space n) :
    laxMilgramForm n u h =
      2 * ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient h⟫_ℝ +
        ⟪TauCeti.W1p.value u, TauCeti.W1p.value h⟫_ℝ := rfl

/-- Coercivity of `laxMilgramForm` with coercivity constant `1`. -/
theorem isCoercive_laxMilgramForm (n : ℕ) : IsCoercive (laxMilgramForm n) := by
  refine ⟨1, one_pos, fun u ↦ ?_⟩
  have hsq : 1 * ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := by ring
  have hnorm : ‖u‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  rw [hsq, laxMilgramForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [hnorm, sq_nonneg ‖TauCeti.W1p.gradient u‖]

private lemma surjective_id_sub_pair_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : H →L[ℝ] H) (Λ : H →L[ℝ] H →L[ℝ] ℝ)
    (A : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    (hAfst : ∀ u v : H, (WithLp.ofLp (A (WithLp.toLp 2 (u, v)))).1 = v)
    (hAsnd : ∀ u v : H, (WithLp.ofLp (A (WithLp.toLp 2 (u, v)))).2 = -P u)
    (hΛ : IsCoercive Λ) (hΛ_eq : ∀ u h, Λ u h = ⟪P u, h⟫_ℝ + ⟪u, h⟫_ℝ) :
    Function.Surjective (ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) - A) := by
  intro Y
  let f : H := (WithLp.ofLp Y).1
  let g : H := (WithLp.ofLp Y).2
  let L : H ≃L[ℝ] H := hΛ.continuousLinearEquivOfBilin
  let u : H := L.symm (f + g)
  let v : H := u - f
  have hPu : P u + u = f + g := by
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [inner_add_left, ← hΛ_eq, ← hΛ.continuousLinearEquivOfBilin_apply u h]
    change ⟪L u, h⟫_ℝ = ⟪f + g, h⟫_ℝ
    simp [u]
  refine ⟨WithLp.toLp 2 (u, v), ?_⟩
  apply WithLp.ofLp_injective 2
  rw [sub_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp]
  apply Prod.ext
  · change u - (WithLp.ofLp (A (WithLp.toLp 2 (u, v)))).1 = f
    rw [hAfst]
    dsimp only [v]
    abel
  · change v - (WithLp.ofLp (A (WithLp.toLp 2 (u, v)))).2 = g
    rw [hAsnd]
    have hvg : v + P u = g := by
      have h1 : u - f + P u = (P u + u) - f := by abel
      rw [show v = u - f from rfl, h1, hPu, add_sub_cancel_left]
    simpa [sub_neg_eq_add] using hvg

/-- Surjectivity `\eqref{c1229}`–`\eqref{c1236}` of `ℐ - 𝒜` on `EnergySpace n` via Lax–Milgram. -/
theorem surjective_id_sub_waveGeneratorA (n : ℕ) :
    Function.Surjective (ContinuousLinearMap.id ℝ (EnergySpace n) - waveGeneratorA n) := by
  refine surjective_id_sub_pair_of_coercive (ellipticOpP n) (laxMilgramForm n) (waveGeneratorA n)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (isCoercive_laxMilgramForm n) fun u h ↦ ?_
  rw [laxMilgramForm_apply, ellipticOpP_inner, inner_h1_eq_inner_value_add_inner_gradient]
  ring

private lemma isMDissipative_sub_half_id {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →L[ℝ] X)
    (hdis : TauCeti.Semigroups.IsDissipative
      ((A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X).toLinearMap.toPMap ⊤))
    (hsurj : Function.Surjective (ContinuousLinearMap.id ℝ X - A)) :
    TauCeti.Semigroups.IsMDissipative
      ((A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X).toLinearMap.toPMap ⊤) := by
  refine hdis.isMDissipative (lambda := 1 / 2) (by norm_num) ?_
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨⟨x, Submodule.mem_top⟩, ?_⟩
  change (1 / 2 : ℝ) • x - (A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X) x = y
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hid : (1 / 2 : ℝ) • x - (A x - (1 / 2 : ℝ) • x) =
      (ContinuousLinearMap.id ℝ X - A) x := by
    rw [sub_apply, ContinuousLinearMap.id_apply]
    module
  exact hid.trans hx

/-- The shifted operator `ℬ = 𝒜 - (1 / 2) ℐ` is m-dissipative on `EnergySpace n`. -/
theorem isMDissipative_dissipativeShiftB (n : ℕ) :
    TauCeti.Semigroups.IsMDissipative ((dissipativeShiftB n).toLinearMap.toPMap ⊤) :=
  isMDissipative_sub_half_id (waveGeneratorA n)
    (isDissipative_dissipativeShiftB n) (surjective_id_sub_waveGeneratorA n)

end MatrixGenerator

/-! ### Repaired Lemma 2.1 (`waveSemigroup`) and Contraction Counterexample -/

section SemigroupAndCounterexample

/-- The strongly continuous semigroup `T(t) = exp (t 𝒜)` generated by `waveGeneratorA n`. -/
def waveSemigroup (n : ℕ) : TauCeti.Semigroups.StronglyContinuousSemigroup (EnergySpace n) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (waveGeneratorA n)

/-- Definitional unfolding of `waveSemigroup`. -/
theorem waveSemigroup_def (n : ℕ) :
    waveSemigroup n =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (waveGeneratorA n) := rfl

/-- Evaluation of `waveSemigroup` at `t : ℝ≥0`. -/
@[simp, grind =]
theorem waveSemigroup_apply (n : ℕ) (t : ℝ≥0) :
    waveSemigroup n t = NormedSpace.exp ((t : ℝ) • waveGeneratorA n) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply (waveGeneratorA n) t

/-- Evaluation of `(waveSemigroup n).realOperator` at nonnegative real time `t ≥ 0`. -/
theorem waveSemigroup_realOperator_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (waveSemigroup n).realOperator t = NormedSpace.exp (t • waveGeneratorA n) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg
    (waveGeneratorA n) ht

/-- The generator of `waveSemigroup n` is `waveGeneratorA n` on the whole `EnergySpace n`. -/
theorem waveSemigroup_generator (n : ℕ) :
    (waveSemigroup n).generator = (waveGeneratorA n).toLinearMap.toPMap ⊤ := by
  rw [waveSemigroup_def, TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]

private lemma ofBounded_eq_boundedPerturbation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (A : X →L[ℝ] X)
    (hm : TauCeti.Semigroups.IsMDissipative
      ((A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X).toLinearMap.toPMap ⊤)) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup X,
      S.generator =
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ
          ((A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X).toLinearMap.toPMap ⊤) ∧
        S.HasGrowthBound ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X‖ 1 ∧
        S = TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A := by
  have hdense : Dense
      ((((A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X).toLinearMap.toPMap ⊤).domain :
        Submodule ℝ X) : Set X) := by
    simp [dense_univ]
  let P : X →L[ℝ] X := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X
  obtain ⟨S, hgen, hgb⟩ := hm.exists_stronglyContinuousSemigroup_generator_eq_vadd hdense P
  have hgenA : S.generator = A.toLinearMap.toPMap ⊤ := by
    rw [hgen]
    refine LinearPMap.ext (by simp) fun U _ _ ↦ ?_
    change P (U : X) + (A - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X) (U : X) = A (U : X)
    simp only [P, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  exact ⟨S, hgen, hgb, TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq
    A hgenA⟩

/-- Identification of `waveSemigroup n` with the semigroup produced by bounded perturbation
`ℬ + (1 / 2) ℐ` from `isMDissipative_dissipativeShiftB`. -/
theorem waveSemigroup_eq_boundedPerturbation (n : ℕ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (EnergySpace n),
      S.generator =
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EnergySpace n) :
            EnergySpace n →L[ℝ] EnergySpace n) : EnergySpace n →ₗ[ℝ] EnergySpace n) +ᵥ
          ((dissipativeShiftB n).toLinearMap.toPMap ⊤) ∧
        S.HasGrowthBound ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EnergySpace n)‖ 1 ∧
        S = waveSemigroup n :=
  ofBounded_eq_boundedPerturbation (waveGeneratorA n) (isMDissipative_dissipativeShiftB n)

/-- Repaired Lemma 2.1: `waveSemigroup n` satisfies the sharp exponential growth bound `(1 / 2, 1)`,
i.e. `‖waveSemigroup n t‖ ≤ exp (t / 2)` for all `t ≥ 0`. -/
theorem waveSemigroup_hasGrowthBound_half (n : ℕ) :
    (waveSemigroup n).HasGrowthBound (1 / 2) 1 := by
  obtain ⟨S, _, hgb, rfl⟩ := waveSemigroup_eq_boundedPerturbation n
  refine hgb.mono_omega ?_
  calc ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EnergySpace n)‖
      = |(1 / 2 : ℝ)| * ‖ContinuousLinearMap.id ℝ (EnergySpace n)‖ := norm_smul _ _
    _ ≤ (1 / 2 : ℝ) * 1 := by
        rw [abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
    _ = 1 / 2 := mul_one _

private def gaussianRealSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ))
    (by norm_num)).postcompCLM Complex.reCLM

private lemma gaussianRealSchwartz_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gaussianRealSchwartz n x = Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [gaussianRealSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  have heq : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]

private lemma value_realToW1p_gaussian_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.W1p.value (SchwartzMap.realToW1p (gaussianRealSchwartz n)) ≠ 0 := by
  intro hzero
  have hval0 :
      (⇑(TauCeti.W1p.value (SchwartzMap.realToW1p (gaussianRealSchwartz n))) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0 := by
    rw [hzero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2 / 2)) =ᵐ[volume] 0 := by
    filter_upwards [SchwartzMap.coeFn_value_realToW1p_ae (gaussianRealSchwartz n), hval0]
      with x hx1 hx2
    rw [← gaussianRealSchwartz_apply, ← hx1, hx2]
  have heq := (Continuous.ae_eq_iff_eq (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (by fun_prop) continuous_zero).mp hae
  have hpt := congrFun heq (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
  simp [Real.exp_ne_zero] at hpt

/-- Counterexample to Lemma 2.1's dissipativity/contraction claim: for `n ≥ 1`, `waveGeneratorA n`
is not dissipative on `EnergySpace n`. -/
theorem not_isDissipative_waveGeneratorA {n : ℕ} (hn : 1 ≤ n) :
    ¬ TauCeti.Semigroups.IsDissipative ((waveGeneratorA n).toLinearMap.toPMap ⊤) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  push Not
  let u₀ : H1Space n := SchwartzMap.realToW1p (gaussianRealSchwartz n)
  let U : EnergySpace n := WithLp.toLp 2 (u₀, u₀)
  refine ⟨⟨U, Submodule.mem_top⟩, ?_⟩
  change 0 < ⟪waveGeneratorA n U, U⟫_ℝ
  rw [inner_waveGeneratorA_self]
  change 0 < ⟪TauCeti.W1p.value u₀, TauCeti.W1p.value u₀⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (value_realToW1p_gaussian_ne_zero hn)) 2

/-- Counterexample to Lemma 2.1 (`\label{c1235}`): for `n ≥ 1`, `waveGeneratorA n` does not
generate a strongly continuous contraction semigroup on `EnergySpace n`. -/
theorem not_exists_contractionSemigroup_waveGeneratorA {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace n),
      S.toStronglyContinuousSemigroup.generator = (waveGeneratorA n).toLinearMap.toPMap ⊤ := by
  rintro ⟨S, hS⟩
  have hdis : TauCeti.Semigroups.IsDissipative S.toStronglyContinuousSemigroup.generator :=
    S.isDissipative_generator
  rw [hS] at hdis
  exact not_isDissipative_waveGeneratorA hn hdis

private lemma exists_time_norm_ofBounded_gt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (A : X →L[ℝ] X)
    (U : X) (hpos : 0 < ⟪A U, U⟫_ℝ) :
    ∃ t : ℝ, 0 < t ∧
      ‖U‖ < ‖TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A (Real.toNNReal t) U‖ := by
  have h0 := (hasDerivAt_exp_smul_const' A 0).clm_apply (hasDerivAt_const 0 U)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_zero,
    add_zero] at h0
  have hinner := h0.inner ℝ h0
  rw [zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, real_inner_comm (A U) U, ← two_mul] at hinner
  have htend := hinner.tendsto_slope_zero_right
  have hev := htend.eventually (lt_mem_nhds (by linarith : 0 < 2 * ⟪A U, U⟫_ℝ))
  obtain ⟨t, hslope, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [zero_add, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hslope
  have hinner_lt : ⟪U, U⟫_ℝ < ⟪NormedSpace.exp (t • A) U, NormedSpace.exp (t • A) U⟫_ℝ :=
    lt_of_sub_pos (pos_of_mul_pos_right hslope (inv_pos.mpr ht_pos).le)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner_lt
  have hlt : ‖U‖ < ‖NormedSpace.exp (t • A) U‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hinner_lt
  have heq : TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A (Real.toNNReal t) U =
      NormedSpace.exp (t • A) U := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply,
      Real.coe_toNNReal t ht_pos.le]
  exact ⟨t, ht_pos, heq ▸ hlt⟩

/-- Norm-expansion witness for Lemma 2.1: for `n ≥ 1`, there exist `U ∈ EnergySpace n` and `t > 0`
such that `‖U‖ < ‖waveSemigroup n (Real.toNNReal t) U‖`. -/
theorem exists_time_norm_waveSemigroup_gt {n : ℕ} (hn : 1 ≤ n) :
    ∃ (U : EnergySpace n) (t : ℝ), 0 < t ∧ ‖U‖ < ‖waveSemigroup n (Real.toNNReal t) U‖ := by
  have hnot := not_isDissipative_waveGeneratorA hn
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos] at hnot
  push Not at hnot
  obtain ⟨⟨U, _⟩, hpos⟩ := hnot
  change 0 < ⟪waveGeneratorA n U, U⟫_ℝ at hpos
  obtain ⟨t, ht_pos, hlt⟩ := exists_time_norm_ofBounded_gt (waveGeneratorA n) U hpos
  exact ⟨U, t, ht_pos, hlt⟩

end SemigroupAndCounterexample

/-! ### Theorem 2.1: Well-Posedness, `C¹` Regularity, Uniqueness, and Energy Conservation -/

section WellPosedness

/-- The mild/classical solution trajectory `t ↦ (waveSemigroup n).realOperator t (u₀, u₁)` in
`EnergySpace n`. -/
def waveState (n : ℕ) (u₀ u₁ : H1Space n) (t : ℝ) : EnergySpace n :=
  (waveSemigroup n).realOperator t (WithLp.toLp 2 (u₀, u₁))

/-- Definitional unfolding of `waveState`. -/
theorem waveState_def (n : ℕ) (u₀ u₁ : H1Space n) (t : ℝ) :
    waveState n u₀ u₁ t = (waveSemigroup n).realOperator t (WithLp.toLp 2 (u₀, u₁)) := rfl

/-- At `t = 0`, `waveState` equals `(u₀, u₁)`. -/
@[simp, grind =]
theorem waveState_zero (n : ℕ) (u₀ u₁ : H1Space n) :
    waveState n u₀ u₁ 0 = WithLp.toLp 2 (u₀, u₁) := by
  rw [waveState_def, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply]

/-- For `t ≥ 0`, `waveState n u₀ u₁ t = exp (t 𝒜)(u₀, u₁)`. -/
theorem waveState_of_nonneg (n : ℕ) (u₀ u₁ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    waveState n u₀ u₁ t = NormedSpace.exp (t • waveGeneratorA n) (WithLp.toLp 2 (u₀, u₁)) :=
  DFunLike.congr_fun (waveSemigroup_realOperator_of_nonneg n ht) (WithLp.toLp 2 (u₀, u₁))

/-- The displacement component `u(t) ∈ H¹(ℝⁿ)` of `waveState n u₀ u₁ t`. -/
def waveSolution (n : ℕ) (u₀ u₁ : H1Space n) (t : ℝ) : H1Space n :=
  (WithLp.ofLp (waveState n u₀ u₁ t)).1

/-- Definitional unfolding of `waveSolution`. -/
theorem waveSolution_def (n : ℕ) (u₀ u₁ : H1Space n) (t : ℝ) :
    waveSolution n u₀ u₁ t = (WithLp.ofLp (waveState n u₀ u₁ t)).1 := rfl

/-- Initial value `waveSolution n u₀ u₁ 0 = u₀`. -/
@[simp, grind =]
theorem waveSolution_zero (n : ℕ) (u₀ u₁ : H1Space n) :
    waveSolution n u₀ u₁ 0 = u₀ := by
  rw [waveSolution_def, waveState_zero]

private lemma hasDerivWithinAt_clm_ofBounded {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] X) (L : X →L[ℝ] Y) (U : X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ L ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).realOperator s U))
      (L (A ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).realOperator t U)))
      (Set.Ici 0) t := by
  have h0 := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t U)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_zero,
    add_zero] at h0
  have hexp := L.hasFDerivAt.comp_hasDerivWithinAt t (h0.hasDerivWithinAt (s := Set.Ici 0))
  have heq : ∀ s ∈ Set.Ici (0 : ℝ),
      L ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).realOperator s U) =
        L (NormedSpace.exp (s • A) U) :=
    fun s hs ↦ congrArg L (DFunLike.congr_fun
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A hs) U)
  have hderiv : L (A (NormedSpace.exp (t • A) U)) =
      L (A ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).realOperator t U)) :=
    congrArg (fun Z ↦ L (A Z)) (DFunLike.congr_fun
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht)
        U).symm
  rw [← hderiv]
  exact hexp.congr heq (heq t ht)

/-- For `t ≥ 0`, `waveSolution n u₀ u₁` is differentiable within `[0, ∞)` with derivative equal
to the velocity component `(WithLp.ofLp (waveState n u₀ u₁ t)).2`. -/
theorem waveSolution_hasDerivWithinAt {n : ℕ} (u₀ u₁ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (waveSolution n u₀ u₁) (WithLp.ofLp (waveState n u₀ u₁ t)).2
      (Set.Ici 0) t :=
  hasDerivWithinAt_clm_ofBounded (waveGeneratorA n) (energyFstL n) (WithLp.toLp 2 (u₀, u₁)) ht

private lemma waveVelocity_hasDerivWithinAt {n : ℕ} (u₀ u₁ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (WithLp.ofLp (waveState n u₀ u₁ s)).2)
      (-ellipticOpP n (waveSolution n u₀ u₁ t)) (Set.Ici 0) t :=
  hasDerivWithinAt_clm_ofBounded (waveGeneratorA n) (energySndL n) (WithLp.toLp 2 (u₀, u₁)) ht

/-- `waveSolution n u₀ u₁` belongs to `C¹([0, ∞); H¹(ℝⁿ))`. -/
theorem waveSolution_contDiffOn {n : ℕ} (u₀ u₁ : H1Space n) :
    ContDiffOn ℝ 1 (waveSolution n u₀ u₁) (Set.Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (waveSolution_hasDerivWithinAt u₀ u₁ ht).differentiableWithinAt, ?_⟩
  have hcont_snd : ContinuousOn (fun t ↦ (WithLp.ofLp (waveState n u₀ u₁ t)).2) (Set.Ici 0) :=
    (energySndL n).continuous.comp_continuousOn
      ((waveSemigroup n).realOperator_continuousOn_Ici _)
  refine hcont_snd.congr fun t ht ↦ ?_
  exact (waveSolution_hasDerivWithinAt u₀ u₁ ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma hasDerivWithinAt_half_sum_three_inner_zero
    {L₁ L₂ L₃ : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℝ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
    [NormedAddCommGroup L₃] [InnerProductSpace ℝ L₃]
    {f₁ : ℝ → L₁} {f₂ : ℝ → L₂} {f₃ : ℝ → L₃}
    {d₁ : L₁} {d₂ : L₂} {d₃ : L₃} {s : ℝ}
    (hf₁ : HasDerivWithinAt f₁ d₁ (Set.Ici 0) s)
    (hf₂ : HasDerivWithinAt f₂ d₂ (Set.Ici 0) s)
    (hf₃ : HasDerivWithinAt f₃ d₃ (Set.Ici 0) s)
    (hzero : ⟪f₁ s, d₁⟫_ℝ + ⟪f₂ s, d₂⟫_ℝ + ⟪f₃ s, d₃⟫_ℝ = 0) :
    HasDerivWithinAt
      (fun r ↦ (1 / 2 : ℝ) * (⟪f₁ r, f₁ r⟫_ℝ + ⟪f₂ r, f₂ r⟫_ℝ + ⟪f₃ r, f₃ r⟫_ℝ))
      0 (Set.Ici 0) s := by
  have hsum := (((hf₁.inner ℝ hf₁).add (hf₂.inner ℝ hf₂)).add
    (hf₃.inner ℝ hf₃)).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  have h1 : ⟪d₁, f₁ s⟫_ℝ = ⟪f₁ s, d₁⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪d₂, f₂ s⟫_ℝ = ⟪f₂ s, d₂⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪d₃, f₃ s⟫_ℝ = ⟪f₃ s, d₃⟫_ℝ := real_inner_comm _ _
  linarith

/-- Energy conservation `\eqref{i-1}`: `totalEnergy (waveState n u₀ u₁ t) = totalEnergy (u₀, u₁)`
for all `t ≥ 0`. -/
theorem totalEnergy_waveState_eq {n : ℕ} (u₀ u₁ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy (waveState n u₀ u₁ t) = totalEnergy (WithLp.toLp 2 (u₀, u₁)) := by
  let valV : ℝ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun s ↦ TauCeti.W1p.value (WithLp.ofLp (waveState n u₀ u₁ s)).2
  let gradV : ℝ → Lp (EuclideanSpace ℝ (Fin n)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun s ↦ TauCeti.W1p.gradient (WithLp.ofLp (waveState n u₀ u₁ s)).2
  let gradU : ℝ → Lp (EuclideanSpace ℝ (Fin n)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun s ↦ TauCeti.W1p.gradient (waveSolution n u₀ u₁ s)
  have he : ∀ s : ℝ, totalEnergy (waveState n u₀ u₁ s) =
      (1 / 2 : ℝ) * (⟪valV s, valV s⟫_ℝ + ⟪gradV s, gradV s⟫_ℝ + ⟪gradU s, gradU s⟫_ℝ) := by
    intro s
    rw [totalEnergy_def, ← waveSolution_def, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  let g : ℝ → ℝ := fun s ↦ totalEnergy (waveState n u₀ u₁ s)
  have hsnd_cont : ContinuousOn (fun s ↦ (WithLp.ofLp (waveState n u₀ u₁ s)).2) (Set.Icc 0 t) :=
    ((energySndL n).continuous.comp_continuousOn
      ((waveSemigroup n).realOperator_continuousOn_Ici _)).mono Set.Icc_subset_Ici_self
  have hsol_cont : ContinuousOn (waveSolution n u₀ u₁) (Set.Icc 0 t) :=
    ((energyFstL n).continuous.comp_continuousOn
      ((waveSemigroup n).realOperator_continuousOn_Ici _)).mono Set.Icc_subset_Ici_self
  have hvalV_cont : ContinuousOn valV (Set.Icc 0 t) := by
    simpa only [valV, Function.comp_def, TauCeti.W1p.valueL_apply] using
      TauCeti.W1p.valueL.continuous.comp_continuousOn hsnd_cont
  have hgradV_cont : ContinuousOn gradV (Set.Icc 0 t) := by
    simpa only [gradV, Function.comp_def, TauCeti.W1p.gradientL_apply] using
      TauCeti.W1p.gradientL.continuous.comp_continuousOn hsnd_cont
  have hgradU_cont : ContinuousOn gradU (Set.Icc 0 t) := by
    simpa only [gradU, Function.comp_def, TauCeti.W1p.gradientL_apply] using
      TauCeti.W1p.gradientL.continuous.comp_continuousOn hsol_cont
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    refine ContinuousOn.congr (f := fun s ↦ (1 / 2 : ℝ) *
        (⟪valV s, valV s⟫_ℝ + ⟪gradV s, gradV s⟫_ℝ + ⟪gradU s, gradU s⟫_ℝ)) ?_ fun s _ ↦ he s
    exact continuousOn_const.mul
      (((hvalV_cont.inner hvalV_cont).add (hgradV_cont.inner hgradV_cont)).add
        (hgradU_cont.inner hgradU_cont))
  have hg_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hv := waveVelocity_hasDerivWithinAt u₀ u₁ hs0
    have hu := waveSolution_hasDerivWithinAt u₀ u₁ hs0
    have hvalV_d : HasDerivWithinAt valV
        (-TauCeti.W1p.value (ellipticOpP n (waveSolution n u₀ u₁ s))) (Set.Ici 0) s := by
      simpa only [valV, Function.comp_def, TauCeti.W1p.valueL_apply, map_neg] using
        TauCeti.W1p.valueL.hasFDerivAt.comp_hasDerivWithinAt s hv
    have hgradV_d : HasDerivWithinAt gradV
        (-TauCeti.W1p.gradient (ellipticOpP n (waveSolution n u₀ u₁ s))) (Set.Ici 0) s := by
      simpa only [gradV, Function.comp_def, TauCeti.W1p.gradientL_apply, map_neg] using
        TauCeti.W1p.gradientL.hasFDerivAt.comp_hasDerivWithinAt s hv
    have hgradU_d : HasDerivWithinAt gradU
        (TauCeti.W1p.gradient (WithLp.ofLp (waveState n u₀ u₁ s)).2) (Set.Ici 0) s := by
      simpa only [gradU, Function.comp_def, TauCeti.W1p.gradientL_apply] using
        TauCeti.W1p.gradientL.hasFDerivAt.comp_hasDerivWithinAt s hu
    have hzero :
        ⟪valV s, -TauCeti.W1p.value (ellipticOpP n (waveSolution n u₀ u₁ s))⟫_ℝ +
          ⟪gradV s, -TauCeti.W1p.gradient (ellipticOpP n (waveSolution n u₀ u₁ s))⟫_ℝ +
          ⟪gradU s, TauCeti.W1p.gradient (WithLp.ofLp (waveState n u₀ u₁ s)).2⟫_ℝ = 0 := by
      have hv1 :
          ⟪valV s, -TauCeti.W1p.value (ellipticOpP n (waveSolution n u₀ u₁ s))⟫_ℝ =
            -⟪TauCeti.W1p.value (ellipticOpP n (waveSolution n u₀ u₁ s)), valV s⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm]
      have hv2 :
          ⟪gradV s, -TauCeti.W1p.gradient (ellipticOpP n (waveSolution n u₀ u₁ s))⟫_ℝ =
            -⟪TauCeti.W1p.gradient (ellipticOpP n (waveSolution n u₀ u₁ s)), gradV s⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm]
      have hpair := ellipticOpP_inner_value_gradient (waveSolution n u₀ u₁ s)
        (WithLp.ofLp (waveState n u₀ u₁ s)).2
      change _ = _ at hpair
      linarith
    have hsum := hasDerivWithinAt_half_sum_three_inner_zero hvalV_d hgradV_d hgradU_d hzero
    exact (hsum.congr (fun r _ ↦ he r) (he s)).mono (Set.Ici_subset_Ici.mpr hs0)
  have hconst := constant_of_has_deriv_right_zero hg_cont hg_deriv t (Set.right_mem_Icc.mpr ht)
  simpa only [g, waveState_zero] using hconst

/-- **Theorem 2.1**: well-posedness, uniqueness of mild solutions, `C¹([0, ∞); H¹(ℝⁿ))` regularity,
initial data, and energy conservation `\eqref{i-1}` for `u_tt - Δu - Δu_tt = 0`. -/
theorem theorem_2_1_wellPosedness {n : ℕ} (u₀ u₁ : H1Space n) :
    TauCeti.Semigroups.IsClassicalSolution (waveSemigroup n).generator
      (WithLp.toLp 2 (u₀, u₁)) (waveState n u₀ u₁) ∧
    TauCeti.Semigroups.IsMildSolution (waveSemigroup n).generator
      (WithLp.toLp 2 (u₀, u₁)) (waveState n u₀ u₁) ∧
    (∀ U : ℝ → EnergySpace n,
      TauCeti.Semigroups.IsMildSolution (waveSemigroup n).generator
        (WithLp.toLp 2 (u₀, u₁)) U →
      Set.EqOn U (waveState n u₀ u₁) (Set.Ici 0)) ∧
    ContDiffOn ℝ 1 (waveSolution n u₀ u₁) (Set.Ici 0) ∧
    waveSolution n u₀ u₁ 0 = u₀ ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (waveSolution n u₀ u₁)
        (WithLp.ofLp (waveState n u₀ u₁ t)).2 (Set.Ici 0) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      totalEnergy (waveState n u₀ u₁ t) = totalEnergy (WithLp.toLp 2 (u₀, u₁))) := by
  have hdom : WithLp.toLp 2 (u₀, u₁) ∈ (waveSemigroup n).domain := by
    rw [waveSemigroup_def, TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_domain_eq_top]
    exact Submodule.mem_top
  refine ⟨(waveSemigroup n).isClassicalSolution_realOperator ⟨WithLp.toLp 2 (u₀, u₁), hdom⟩,
    (waveSemigroup n).isMildSolution_realOperator (WithLp.toLp 2 (u₀, u₁)),
    fun U hU t ht ↦ hU.eq_realOperator ht,
    waveSolution_contDiffOn u₀ u₁,
    waveSolution_zero n u₀ u₁,
    fun t ht ↦ waveSolution_hasDerivWithinAt u₀ u₁ ht,
    fun t ht ↦ totalEnergy_waveState_eq u₀ u₁ ht⟩

end WellPosedness

/-! ### Exact Fourier Representation (`\eqref{5}`–`\eqref{7}`) -/

section FourierRepresentation

private abbrev L2C (n : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

private def mulL2 {n : ℕ} (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    L2C n →L[ℝ] L2C n :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure (EuclideanSpace ℝ (Fin n))) ∞ 2 2
    m).restrictScalars ℝ

private lemma mulL2_ae {n : ℕ} (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (g : L2C n) :
    (⇑(mulL2 m g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * g ξ :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) m g

private lemma mulL2_neg {n : ℕ} (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (g : L2C n) : mulL2 (-m) g = -mulL2 m g := by
  apply Lp.ext
  filter_upwards [mulL2_ae (-m) g, Lp.coeFn_neg (mulL2 m g), mulL2_ae m g,
    Lp.coeFn_neg m] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, h4, Pi.neg_apply, neg_mul]

private lemma mulL2_eq_of_ae {n : ℕ} {m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {a : EuclideanSpace ℝ (Fin n) → ℂ} (hm : (⇑m : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] a)
    (g : L2C n) :
    (⇑(mulL2 m g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ a ξ * g ξ := by
  filter_upwards [mulL2_ae m g, hm] with ξ h1 h2
  rw [h1, h2]

private def lpOfBddCont {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : Continuous a)
    (C : ℝ) (hbdd : ∀ ξ, |a ξ| ≤ C) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_top_of_bound (Complex.continuous_ofReal.comp ha).aestronglyMeasurable C
    (.of_forall fun ξ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hbdd ξ)).toLp
    (fun ξ ↦ (a ξ : ℂ))

private lemma coeFn_lpOfBddCont_ae {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : Continuous a) {C : ℝ} (hbdd : ∀ ξ, |a ξ| ≤ C) :
    (⇑(lpOfBddCont a ha C hbdd) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (a ξ : ℂ) :=
  MemLp.coeFn_toLp _

private lemma abs_dispersionSymbol_le_one (r : ℝ) : |dispersionSymbol r| ≤ 1 := by
  rw [abs_le]
  have h1 := dispersionSymbol_lt_one r
  have h2 := dispersionSymbol_lt_one (-r)
  have hneg : dispersionSymbol (-r) = -dispersionSymbol r := by
    rw [dispersionSymbol_def, dispersionSymbol_def]; simp [neg_div]
  rw [hneg] at h2
  exact ⟨by linarith, h1.le⟩

private def symP (n : ℕ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  lpOfBddCont (fun ξ ↦ dispersionSymbol ‖ξ‖ ^ 2)
    ((continuous_dispersionSymbol.comp continuous_norm).pow 2) 1 fun ξ ↦ by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_dispersionSymbol_le_one ‖ξ‖)

private lemma symP_ae (n : ℕ) :
    (⇑(symP n) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((dispersionSymbol ‖ξ‖ ^ 2 : ℝ) : ℂ) :=
  coeFn_lpOfBddCont_ae _ _

private def cosMult (n : ℕ) (t : ℝ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  lpOfBddCont (fun ξ ↦ Real.cos (t * dispersionSymbol ‖ξ‖))
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_dispersionSymbol.comp continuous_norm)))
    1 fun _ ↦ Real.abs_cos_le_one _

private lemma cosMult_ae (n : ℕ) (t : ℝ) :
    (⇑(cosMult n t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) :=
  coeFn_lpOfBddCont_ae _ _

private def sincMult (n : ℕ) (t : ℝ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  lpOfBddCont (fun ξ ↦ waveKernel t ‖ξ‖)
    ((continuous_waveKernel_snd t).comp continuous_norm) |t|
    fun ξ ↦ abs_waveKernel_le t ‖ξ‖

private lemma sincMult_ae (n : ℕ) (t : ℝ) :
    (⇑(sincMult n t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (waveKernel t ‖ξ‖ : ℂ) :=
  coeFn_lpOfBddCont_ae _ _

private def sinMult (n : ℕ) (t : ℝ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  lpOfBddCont (fun ξ ↦ dispersionSymbol ‖ξ‖ * Real.sin (t * dispersionSymbol ‖ξ‖))
    ((continuous_dispersionSymbol.comp continuous_norm).mul
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_dispersionSymbol.comp continuous_norm))))
    1 fun ξ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_dispersionSymbol_le_one ‖ξ‖) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma sinMult_ae (n : ℕ) (t : ℝ) :
    (⇑(sinMult n t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((dispersionSymbol ‖ξ‖ * Real.sin (t * dispersionSymbol ‖ξ‖) : ℝ) : ℂ) :=
  coeFn_lpOfBddCont_ae _ _

private lemma hasDerivAt_mulL2_of_real_deriv {n : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha_cont : ∀ s, Continuous (a s))
    (m : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hm : ∀ s, (⇑(m s) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ (a s ξ : ℂ))
    (da : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hda_cont : ∀ s, Continuous (da s))
    (hderiv : ∀ ξ s, HasDerivAt (fun r ↦ a r ξ) (da s ξ) s)
    (B : ℝ) (hB : ∀ ξ s, |da s ξ| ≤ B)
    (t : ℝ)
    (m' : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hm' : (⇑m' : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ (da t ξ : ℂ))
    (g : L2C n) :
    HasDerivAt (fun s ↦ mulL2 (m s) g) (mulL2 m' g) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (mulL2 m' g)).2 ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  let err : ℝ → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun s ξ ↦ (((s - t)⁻¹ * (a s ξ - a t ξ) - da t ξ : ℝ) : ℂ) * g ξ
  have herr_meas : ∀ᶠ s in nhdsWithin t {t}ᶜ, AEStronglyMeasurable (err s) volume := by
    refine .of_forall fun s ↦ ?_
    have hcont : Continuous fun ξ ↦ (((s - t)⁻¹ * (a s ξ - a t ξ) - da t ξ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul ((ha_cont s).sub (ha_cont t))).sub (hda_cont t))
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hbound : ∀ᶠ s in nhdsWithin t {t}ᶜ, ∀ᵐ ξ ∂volume,
      ‖err s ξ - (0 : ℂ)‖ₑ ≤ ((2 * B).toNNReal : ℝ≥0) * ‖g ξ‖ₑ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine .of_forall fun ξ ↦ ?_
    have hne : s ≠ t := hs
    have hmvt : |(s - t)⁻¹ * (a s ξ - a t ξ)| ≤ B := by
      rcases lt_or_gt_of_ne hne with hst | hts
      · obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope (fun r ↦ a r ξ) (da · ξ) hst
          (fun r _ ↦ (hderiv ξ r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hderiv ξ r)
        rw [show (s - t)⁻¹ * (a s ξ - a t ξ) = (a t ξ - a s ξ) / (t - s) by
          field_simp [sub_ne_zero.mpr hne.symm]; ring, ← hu]
        exact hB ξ u
      · obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope (fun r ↦ a r ξ) (da · ξ) hts
          (fun r _ ↦ (hderiv ξ r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hderiv ξ r)
        rw [show (s - t)⁻¹ * (a s ξ - a t ξ) = (a s ξ - a t ξ) / (s - t) by ring, ← hu]
        exact hB ξ u
    have hdiff : |(s - t)⁻¹ * (a s ξ - a t ξ) - da t ξ| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hB ξ t])
    dsimp only [err]
    rw [sub_zero, eNorm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ (by positivity), Complex.norm_real, Real.norm_eq_abs]
    exact hdiff
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun s ↦ err s ξ) (nhdsWithin t {t}ᶜ) (𝓝 0) := by
    refine .of_forall fun ξ ↦ ?_
    have hd := hasDerivAt_iff_tendsto_slope.mp (hderiv ξ t)
    change Tendsto (fun s ↦ (s - t)⁻¹ * (a s ξ - a t ξ)) (nhdsWithin t {t}ᶜ) (𝓝 (da t ξ)) at hd
    have hsub : Tendsto (fun s ↦ (s - t)⁻¹ * (a s ξ - a t ξ) - da t ξ)
        (nhdsWithin t {t}ᶜ) (nhds 0) := by
      simpa only [sub_self] using hd.sub_const (da t ξ)
    have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hsub).mul_const (g ξ)
    simpa only [err, Function.comp_def, Complex.ofReal_zero, zero_mul] using hcomp
  have htend := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) ENNReal.ofNat_ne_top
    herr_meas (Lp.memLp g) hbound hlim
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (s - t)⁻¹ (mulL2 (m s) g - mulL2 (m t) g),
    Lp.coeFn_sub (mulL2 (m s) g) (mulL2 (m t) g),
    mulL2_eq_of_ae (hm s) g, mulL2_eq_of_ae (hm t) g, mulL2_eq_of_ae hm' g]
    with ξ hsmul hsub2 hs ht hm'ξ
  simp only [Pi.sub_apply, sub_zero]
  rw [slope_def_module, hsmul, Pi.smul_apply, hsub2, Pi.sub_apply, hs, ht,
    hm'ξ, Complex.real_smul]
  dsimp only [err]
  push_cast
  ring

private lemma cosMult_hasDerivAt {n : ℕ} (t : ℝ) (g : L2C n) :
    HasDerivAt (fun s ↦ mulL2 (cosMult n s) g) (-mulL2 (sinMult n t) g) t := by
  let a : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s ξ ↦ Real.cos (s * dispersionSymbol ‖ξ‖)
  let da : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s ξ ↦ -(dispersionSymbol ‖ξ‖ * Real.sin (s * dispersionSymbol ‖ξ‖))
  have h := hasDerivAt_mulL2_of_real_deriv a
    (fun s ↦ Real.continuous_cos.comp
      (continuous_const.mul (continuous_dispersionSymbol.comp continuous_norm)))
    (cosMult n) (cosMult_ae n) da
    (fun s ↦ ((continuous_dispersionSymbol.comp continuous_norm).mul
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_dispersionSymbol.comp continuous_norm)))).neg)
    (fun ξ s ↦ by
      have hm : HasDerivAt (fun r ↦ r * dispersionSymbol ‖ξ‖) (dispersionSymbol ‖ξ‖) s := by
        simpa using (hasDerivAt_id s).mul_const (dispersionSymbol ‖ξ‖)
      have hcomp := (Real.hasDerivAt_cos (s * dispersionSymbol ‖ξ‖)).comp s hm
      simpa only [Function.comp_def, da, neg_mul, mul_comm (Real.sin _)] using hcomp)
    1
    (fun ξ s ↦ by
      dsimp only [da]
      rw [abs_neg, abs_mul]
      exact (mul_le_mul (abs_dispersionSymbol_le_one ‖ξ‖) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
    t (-sinMult n t)
    (by
      filter_upwards [Lp.coeFn_neg (sinMult n t), sinMult_ae n t] with ξ h1 h2
      rw [h1, Pi.neg_apply, h2]
      dsimp only [da]
      push_cast; rfl)
    g
  rwa [mulL2_neg] at h

private lemma sincMult_hasDerivAt {n : ℕ} (t : ℝ) (g : L2C n) :
    HasDerivAt (fun s ↦ mulL2 (sincMult n s) g) (mulL2 (cosMult n t) g) t := by
  let a : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s ξ ↦ waveKernel s ‖ξ‖
  let da : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s ξ ↦ Real.cos (s * dispersionSymbol ‖ξ‖)
  exact hasDerivAt_mulL2_of_real_deriv a
    (fun s ↦ (continuous_waveKernel_snd s).comp continuous_norm)
    (sincMult n) (sincMult_ae n) da
    (fun s ↦ Real.continuous_cos.comp
      (continuous_const.mul (continuous_dispersionSymbol.comp continuous_norm)))
    (fun ξ s ↦ hasDerivAt_waveKernel_fst s ‖ξ‖)
    1 (fun _ _ ↦ Real.abs_cos_le_one _) t (cosMult n t) (cosMult_ae n t) g

private lemma sinMult_hasDerivAt {n : ℕ} (t : ℝ) (g : L2C n) :
    HasDerivAt (fun s ↦ mulL2 (sinMult n s) g) (mulL2 (symP n) (mulL2 (cosMult n t) g)) t := by
  let a : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s ξ ↦ dispersionSymbol ‖ξ‖ * Real.sin (s * dispersionSymbol ‖ξ‖)
  let da : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s ξ ↦ dispersionSymbol ‖ξ‖ ^ 2 * Real.cos (s * dispersionSymbol ‖ξ‖)
  let m' : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) := symP n • cosMult n t
  have hm' : (⇑m' : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ (da t ξ : ℂ) := by
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) (symP n) (cosMult n t),
      symP_ae n, cosMult_ae n t] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul]
    dsimp only [da]
    push_cast; rfl
  have h := hasDerivAt_mulL2_of_real_deriv a
    (fun s ↦ (continuous_dispersionSymbol.comp continuous_norm).mul
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_dispersionSymbol.comp continuous_norm))))
    (sinMult n) (sinMult_ae n) da
    (fun s ↦ ((continuous_dispersionSymbol.comp continuous_norm).pow 2).mul
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_dispersionSymbol.comp continuous_norm))))
    (fun ξ s ↦ by
      have hm : HasDerivAt (fun r ↦ r * dispersionSymbol ‖ξ‖) (dispersionSymbol ‖ξ‖) s := by
        simpa using (hasDerivAt_id s).mul_const (dispersionSymbol ‖ξ‖)
      have hcomp := ((Real.hasDerivAt_sin (s * dispersionSymbol ‖ξ‖)).comp s hm).const_mul
        (dispersionSymbol ‖ξ‖)
      simpa only [Function.comp_def, da, sq, mul_assoc,
        mul_comm (Real.cos _)] using hcomp)
    1
    (fun ξ s ↦ by
      dsimp only [da]
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_dispersionSymbol_le_one ‖ξ‖))
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
    t m' hm' g
  have heq : mulL2 m' g = mulL2 (symP n) (mulL2 (cosMult n t) g) := by
    apply Lp.ext
    filter_upwards [mulL2_ae m' g, mulL2_ae (symP n) (mulL2 (cosMult n t) g),
      mulL2_ae (cosMult n t) g, Lp.coeFn_lpSMul (r := ∞) (symP n) (cosMult n t)]
      with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4, Pi.smul_apply', smul_eq_mul, mul_assoc]
  rwa [heq] at h

private lemma mulL2_symP_sincMult {n : ℕ} (s : ℝ) (g : L2C n) :
    mulL2 (symP n) (mulL2 (sincMult n s) g) = mulL2 (sinMult n s) g := by
  apply Lp.ext
  filter_upwards [mulL2_eq_of_ae (symP_ae n) (mulL2 (sincMult n s) g),
    mulL2_eq_of_ae (sincMult_ae n s) g,
    mulL2_eq_of_ae (sinMult_ae n s) g] with ξ h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  congr 1
  norm_cast
  by_cases hξ : ‖ξ‖ = 0
  · simp [hξ]
  · rw [waveKernel_eq_sin_div hξ]
    have hd : dispersionSymbol ‖ξ‖ ≠ 0 := by
      rw [dispersionSymbol_def]
      exact div_ne_zero hξ (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hd]

private lemma mulL2_cosMult_zero {n : ℕ} (g : L2C n) : mulL2 (cosMult n 0) g = g := by
  apply Lp.ext
  filter_upwards [mulL2_eq_of_ae (cosMult_ae n 0) g] with ξ hξ
  rw [hξ, zero_mul, Real.cos_zero, Complex.ofReal_one, one_mul]

private lemma mulL2_sincMult_zero {n : ℕ} (g : L2C n) : mulL2 (sincMult n 0) g = 0 := by
  apply Lp.ext
  filter_upwards [mulL2_eq_of_ae (sincMult_ae n 0) g,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with ξ h1 h2
  rw [h1, h2, waveKernel_def, zero_mul, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

private lemma mulL2_sinMult_zero {n : ℕ} (g : L2C n) : mulL2 (sinMult n 0) g = 0 := by
  apply Lp.ext
  filter_upwards [mulL2_eq_of_ae (sinMult_ae n 0) g,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with ξ h1 h2
  rw [h1, h2, zero_mul, Real.sin_zero, mul_zero, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

/-- Exact Fourier representation `\eqref{5}`–`\eqref{7}` for all initial data
`(u₀, u₁) ∈ H¹(ℝⁿ) × H¹(ℝⁿ)` and `t ≥ 0`. -/
theorem paperFourierL2_waveSolution_ae {n : ℕ} (u₀ u₁ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(paperFourierL2 n (TauCeti.W1p.toComplexLp (waveSolution n u₀ u₁ t))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.cos (t * dispersionSymbol ‖ξ‖) : ℂ) *
          (paperFourierL2 n (TauCeti.W1p.toComplexLp u₀)) ξ +
        waveFreqMultiplier n t ξ * (paperFourierL2 n (TauCeti.W1p.toComplexLp u₁)) ξ := by
  let Φ : H1Space n →L[ℝ] L2C n :=
    ((paperFourierL2 n).restrictScalars ℝ).comp TauCeti.W1p.toComplexLpL
  have hΦ_apply (w : H1Space n) : Φ w = paperFourierL2 n (TauCeti.W1p.toComplexLp w) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      TauCeti.W1p.toComplexLpL_apply]
  let U₀ : L2C n := Φ u₀
  let U₁ : L2C n := Φ u₁
  let M : (L2C n × L2C n) →L[ℝ] (L2C n × L2C n) :=
    (ContinuousLinearMap.snd ℝ (L2C n) (L2C n)).prod
      ((-(mulL2 (symP n))).comp (ContinuousLinearMap.fst ℝ (L2C n) (L2C n)))
  have hM_apply (X : L2C n × L2C n) : M X = (X.2, -mulL2 (symP n) X.1) := rfl
  let Y₁ : ℝ → L2C n × L2C n :=
    fun s ↦ (Φ (waveSolution n u₀ u₁ s), Φ (WithLp.ofLp (waveState n u₀ u₁ s)).2)
  let Y₂ : ℝ → L2C n × L2C n :=
    fun s ↦ (mulL2 (cosMult n s) U₀ + mulL2 (sincMult n s) U₁,
      -mulL2 (sinMult n s) U₀ + mulL2 (cosMult n s) U₁)
  have hY₁_cont : ContinuousOn Y₁ (Set.Ici 0) :=
    ((Φ.continuous.comp_continuousOn
        ((energyFstL n).continuous.comp_continuousOn
          ((waveSemigroup n).realOperator_continuousOn_Ici _))).prodMk
      (Φ.continuous.comp_continuousOn
        ((energySndL n).continuous.comp_continuousOn
          ((waveSemigroup n).realOperator_continuousOn_Ici _))))
  have hY₁_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt Y₁ (M (Y₁ s)) (Set.Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r ↦ Φ (waveSolution n u₀ u₁ r))
        (Φ (WithLp.ofLp (waveState n u₀ u₁ s)).2) (Set.Ici s) s :=
      (Φ.hasFDerivAt.comp_hasDerivWithinAt s (waveSolution_hasDerivWithinAt u₀ u₁ hs)).mono
        (Set.Ici_subset_Ici.mpr hs)
    have h2 : HasDerivWithinAt (fun r ↦ Φ (WithLp.ofLp (waveState n u₀ u₁ r)).2)
        (-mulL2 (symP n) (Φ (waveSolution n u₀ u₁ s))) (Set.Ici s) s := by
      have hraw := (Φ.hasFDerivAt.comp_hasDerivWithinAt s
        (waveVelocity_hasDerivWithinAt u₀ u₁ hs)).mono (Set.Ici_subset_Ici.mpr hs)
      have heq : Φ (-ellipticOpP n (waveSolution n u₀ u₁ s)) =
          -mulL2 (symP n) (Φ (waveSolution n u₀ u₁ s)) := by
        rw [map_neg]
        congr 1
        apply Lp.ext
        filter_upwards [ellipticOpP_fourier_dispersionSymbol_ae (waveSolution n u₀ u₁ s),
          mulL2_eq_of_ae (symP_ae n) (Φ (waveSolution n u₀ u₁ s))]
          with ξ hξ1 hξ2
        rw [hΦ_apply, hξ1, hξ2, hΦ_apply]
      rwa [heq] at hraw
    have hprod : HasDerivWithinAt Y₁
        (Φ (WithLp.ofLp (waveState n u₀ u₁ s)).2,
          -mulL2 (symP n) (Φ (waveSolution n u₀ u₁ s))) (Set.Ici s) s :=
      h1.prodMk h2
    rwa [← hM_apply (Y₁ s)] at hprod
  have hY₂_deriv_all : ∀ s : ℝ, HasDerivAt Y₂ (M (Y₂ s)) s := by
    intro s
    have h1 : HasDerivAt (fun r ↦ mulL2 (cosMult n r) U₀ + mulL2 (sincMult n r) U₁)
        (-mulL2 (sinMult n s) U₀ + mulL2 (cosMult n s) U₁) s :=
      (cosMult_hasDerivAt s U₀).add (sincMult_hasDerivAt s U₁)
    have h2 : HasDerivAt (fun r ↦ -mulL2 (sinMult n r) U₀ + mulL2 (cosMult n r) U₁)
        (-mulL2 (symP n) (mulL2 (cosMult n s) U₀ + mulL2 (sincMult n s) U₁)) s := by
      have hsub := (sinMult_hasDerivAt s U₀).neg.add (cosMult_hasDerivAt s U₁)
      have heq : -(mulL2 (symP n) (mulL2 (cosMult n s) U₀)) + -(mulL2 (sinMult n s) U₁) =
          -mulL2 (symP n) (mulL2 (cosMult n s) U₀ + mulL2 (sincMult n s) U₁) := by
        rw [map_add, neg_add_rev, add_comm, mulL2_symP_sincMult]
      rwa [heq] at hsub
    have hprod : HasDerivAt Y₂
        (-mulL2 (sinMult n s) U₀ + mulL2 (cosMult n s) U₁,
          -mulL2 (symP n) (mulL2 (cosMult n s) U₀ + mulL2 (sincMult n s) U₁)) s :=
      h1.prodMk h2
    rwa [← hM_apply (Y₂ s)] at hprod
  have hY₂_cont : ContinuousOn Y₂ (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hY₂_deriv_all s).continuousAt).continuousOn
  have hY₀ : Y₁ 0 = Y₂ 0 := by
    apply Prod.ext
    · simp [Y₁, Y₂, U₀, mulL2_cosMult_zero, mulL2_sincMult_zero, waveSolution_zero]
    · simp [Y₁, Y₂, U₁, mulL2_sinMult_zero, mulL2_cosMult_zero, waveState_zero]
  have h1 := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hY₁_cont hY₁_deriv ht
  have h2 := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hY₂_cont
    (fun s _ ↦ (hY₂_deriv_all s).hasDerivWithinAt) ht
  have heq_t : Y₁ t = Y₂ t := h1.trans (by rw [hY₀, ← h2])
  have hfst := congrArg Prod.fst heq_t
  dsimp only [Y₁, Y₂] at hfst
  have hcoe : (⇑(Φ (waveSolution n u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      ⇑(mulL2 (cosMult n t) U₀ + mulL2 (sincMult n t) U₁) := by
    rw [hfst]
  filter_upwards [hcoe, Lp.coeFn_add (mulL2 (cosMult n t) U₀) (mulL2 (sincMult n t) U₁),
    mulL2_eq_of_ae (cosMult_ae n t) U₀,
    mulL2_eq_of_ae (sincMult_ae n t) U₁] with ξ hc ha hcos hsinc
  rw [← hΦ_apply, hc, ha, Pi.add_apply, hcos, hsinc]
  dsimp only [U₀, U₁]
  rw [hΦ_apply, hΦ_apply, waveFreqMultiplier_def]

/-- Specialization of the exact Fourier representation `\eqref{7}` when `u₀ = 0` and
`u₁ ∈ L¹(ℝⁿ) ∩ H¹(ℝⁿ)`. -/
theorem paperFourierL2_waveSolution_zero_ae {n : ℕ} {u₁ : H1Space n}
    (hu₁ : Integrable (TauCeti.W1p.value u₁) volume) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(paperFourierL2 n (TauCeti.W1p.toComplexLp (waveSolution n 0 u₁ t))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ waveFreqMultiplier n t ξ *
        paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ := by
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.W1p.value u₁ x : ℂ))
      volume := hu₁.ofReal
  have hf_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.W1p.value u₁ x : ℂ))
      2 volume := by
    have hlp : MemLp (TauCeti.W1p.toComplexLp u₁) 2 volume := Lp.memLp _
    exact hlp.ae_eq (TauCeti.W1p.coeFn_toComplexLp_ae u₁)
  have htoLp : hf_mem.toLp (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) = TauCeti.W1p.toComplexLp u₁ := by
    apply Lp.ext
    filter_upwards [hf_mem.coeFn_toLp, TauCeti.W1p.coeFn_toComplexLp_ae u₁] with x h1 h2
    rw [h1, h2]
  have hfour := coeFn_paperFourierL2_toLp_ae hf_int hf_mem
  rw [htoLp] at hfour
  have h0 : paperFourierL2 n (TauCeti.W1p.toComplexLp (0 : H1Space n)) = 0 := by
    simp only [TauCeti.W1p.toComplexLp_zero, map_zero]
  filter_upwards [paperFourierL2_waveSolution_ae 0 u₁ ht, hfour,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with ξ hsol hf hz0
  rw [hsol, h0, hz0, Pi.zero_apply, mul_zero, zero_add, hf]

/-- Exact Plancherel representation for `‖u(t, ·)‖_{L²}²` when `u₀ = 0` and
`u₁ ∈ L¹(ℝⁿ) ∩ H¹(ℝⁿ)`:
`(2π)ⁿ ‖u(t, ·)‖_{L²}² = ∫ ξ, ‖waveFreqMultiplier n t ξ * \hat{u}_1(ξ)‖²`. -/
theorem norm_value_waveSolution_zero_sq_eq {n : ℕ} {u₁ : H1Space n}
    (hu₁ : Integrable (TauCeti.W1p.value u₁) volume) {t : ℝ} (ht : 0 ≤ t) :
    (2 * Real.pi) ^ n * ‖TauCeti.W1p.value (waveSolution n 0 u₁ t)‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖waveFreqMultiplier n t ξ *
          paperFourier (fun x ↦ (TauCeti.W1p.value u₁ x : ℂ)) ξ‖ ^ 2 := by
  rw [← TauCeti.W1p.norm_toComplexLp, ← paperFourierL2_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae
    ((paperFourierL2_waveSolution_zero_ae hu₁ ht).mono fun ξ hξ ↦ by dsimp only; rw [hξ])

end FourierRepresentation

end Papers.arxiv_2307_13329

end

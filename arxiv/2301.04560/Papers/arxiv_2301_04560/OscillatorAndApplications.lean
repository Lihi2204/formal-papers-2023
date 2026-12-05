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

public import Papers.arxiv_2301_04560.LinearizedDelayDynamics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Applications and Counterexamples for Delay-Embedded SSMs (`arXiv:2301.04560v1`)

This module formalizes the physical applications in Section 4 and counterexamples to source
discrepancies in Joar Axås and George Haller, *Model reduction for nonlinearizable dynamics via
delay-embedded spectral submanifolds* (`arXiv:2301.04560v1`):

1. **Two-degree-of-freedom nonlinear spring-damper oscillator (Section 4.1)**:
   - Linearized matrix `oscillatorMatrix`, exact slow and fast frequencies/eigenvalues/eigenvectors
     (`oscSlowFreq`, `oscFastFreq`, `oscSlowLam`, `oscFastLam`, `oscSlowEig`, `oscFastEig`), and
     distinctness of the slow delay multipliers `exp(λ_k τ)` at `τ = 15 Δt = 3/2`.
   - Generic scalar observables `oscObsX1` (`x₁`), `oscObsX2` (`x₂`), and `oscObsVelSum`
     (`ẋ₁ + ẋ₂`), non-generic observable `oscObsDiff` (`x₂ - x₁`, orthogonal to the slow mode),
     and vector observable `oscObsVec` (`[x₁, x₂]ᵀ`) with mode-shape Jacobian `[[1, 1], [1, 1]]`.
   - Smooth quadratic-softening and cubic-hardening nonlinear oscillator vector field
     `oscVectorField` (`IsAutonomousSystemVectorField`, `ContDiff ℝ ⊤`) and joint instantiation
     of `thm_tangent_of_vectorField`, `thm_diag_eigenvector`, `thm_diag`, `thm_noobs`, and
     `not_injective_fderiv_delaySamplingMap_comp_chart_of_orthogonal` on a curved 2D submanifold.
2. **Reflection symmetry obstruction (Section 4.2)**:
   - `midpoint_symmetry_obstruction` and `reflection_involution_decomposition`: any observable
     invariant under a linear reflection involution `R` vanishes on `R`-antisymmetric modes
     (`complexifyLin R e = -e`) and fails `IsGenericScalarObservable`.
3. **Tank sloshing dispersion relation and 1:2 internal resonance (Section 4.3)**:
   - `sloshingDispersionFreq`, positivity, strict monotonicity in mode number `k ≥ 1`, and the
     exact mode-4 to mode-1 frequency-squared ratio formula (`2 ω₁ < ω₄`, `ω₄ ≈ 2 ω₁`).
4. **Counterexamples for `README.md#formalization-notes`**:
   - Erratum 1 (`\label{thm:tangent}` / `\label{thm:noobs}` / `\label{sec:diagproof}`):
     `erratum1Matrix` with distinct eigenvalues `-1 ± i π` and generic observable `x ↦ x 0`, yet
     colliding multipliers `exp(λ_k) = -e⁻¹` and rank-1 delay Vandermonde/sampling differential.
   - Erratum 2 (`\label{eq:multidimeig}`, Eq. (17)): `erratum2Ehat` and `erratum2Lam` showing
     that Eq. (17) block-column indexing has a strictly different column space from
     `khatriRao erratum2Ehat erratum2V`.
   - Erratum 3 (`\label{eq:delaycost}`, Eq. (19)): `erratum3Lam` (`± i π/2`) where
     `delayOrthogonalityCost 2 erratum3Lam 1 1 = 0` (`V_normᴴ * V_norm = 1`) while transpose
     `V_normᵀ * V_norm = !![0, 1; 1, 0] ≠ 1`.

## Main declarations

* `Papers.arxiv_2301_04560.oscillatorMatrix`, `Papers.arxiv_2301_04560.oscSlowLam`,
  `Papers.arxiv_2301_04560.oscFastLam`, `Papers.arxiv_2301_04560.oscSlowEig`,
  `Papers.arxiv_2301_04560.oscFastEig`, `Papers.arxiv_2301_04560.oscVectorField`:
  2-DOF nonlinear spring-damper oscillator model and spectral decomposition.
* `Papers.arxiv_2301_04560.oscObsX1_generic`, `Papers.arxiv_2301_04560.oscObsX2_generic`,
  `Papers.arxiv_2301_04560.oscObsVelSum_generic`,
  `Papers.arxiv_2301_04560.oscObsDiff_not_generic`,
  `Papers.arxiv_2301_04560.oscObsVec_generic`,
  `Papers.arxiv_2301_04560.oscillator_joint_theorems_witness`:
  generic/non-generic observables and joint theorem instantiation on the 2-DOF oscillator.
* `Papers.arxiv_2301_04560.midpoint_symmetry_obstruction`,
  `Papers.arxiv_2301_04560.sloshingDispersionFreq`,
  `Papers.arxiv_2301_04560.sloshingDispersionFreq_strictMono`,
  `Papers.arxiv_2301_04560.sloshingDispersionFreq_mode4_div_mode1_sq`:
  Section 4.2 symmetry obstruction and Section 4.3 sloshing dispersion/resonance results.
* `Papers.arxiv_2301_04560.erratum1_fderiv_delaySamplingMap_not_injective`,
  `Papers.arxiv_2301_04560.erratum2_eq17_range_ne_khatriRao`,
  `Papers.arxiv_2301_04560.erratum3_transpose_gram_ne_one`:
  compiling counterexamples for `README.md#formalization-notes`.

## Source correspondence

* `delaypaper.tex`:
  - Section 4.1: `oscillatorMatrix`, `oscSlowLam`, `oscFastLam`,
    `oscSlowEig`, `oscFastEig`, `oscObsX1`, `oscObsX2`, `oscObsVelSum`, `oscObsDiff`,
    `oscObsVec`, `oscNonlinRem`, `oscVectorField`, `oscillator_joint_theorems_witness`.
  - Section 4.2: `midpoint_symmetry_obstruction`, `reflection_involution_decomposition`.
  - Section 4.3: `sloshingDispersionFreq`, `sloshingDispersionFreq_pos`,
    `sloshingDispersionFreq_strictMono`, `sloshingDispersionFreq_mode4_div_mode1_sq`,
    `sloshingDispersionFreq_two_mul_mode1_lt_mode4`.
  - Errata:
    `erratum1_fderiv_delaySamplingMap_not_injective`, `erratum2_eq17_range_ne_khatriRao`,
    `erratum3_transpose_gram_ne_one`.
-/

public section

namespace Papers.arxiv_2301_04560

open Asymptotics Filter Matrix Set Topology
open scoped ComplexOrder NNReal Matrix.Norms.Frobenius

/-! ### 1. Section 4.1: Two-Degree-of-Freedom Oscillator with Nonlinear Springs -/

section Oscillator2DOF

/-- Linearized state-space matrix `A` for the 2-DOF spring-damper chain
(`m₁ = m₂ = 1`, `k₁ = k₂ = 1`, `c = 0.03`) in state coordinates `x = ![x₁, x₂, v₁, v₂]`. -/
noncomputable def oscillatorMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-2, 1, -(3 / 50), 3 / 100],
    ![1, -2, 3 / 100, -(3 / 50)]]

/-- Entrywise evaluation of `oscillatorMatrix`. -/
@[simp, grind =]
lemma oscillatorMatrix_apply (i j : Fin 4) :
    oscillatorMatrix i j =
      (![![0, 0, 1, 0], ![0, 0, 0, 1], ![-2, 1, -(3 / 50), 3 / 100],
        ![1, -2, 3 / 100, -(3 / 50)]] : Fin 4 → Fin 4 → ℝ) i j := by
  rfl

/-- Damped natural frequency `ω_slow = √(1 - 0.015²)` of the slow in-phase oscillator mode. -/
noncomputable def oscSlowFreq : ℝ :=
  Real.sqrt (1 - (3 / 200 : ℝ) ^ 2)

/-- Definitional unfolding of `oscSlowFreq`. -/
lemma oscSlowFreq_def : oscSlowFreq = Real.sqrt (1 - (3 / 200 : ℝ) ^ 2) := by
  rfl

/-- Damped natural frequency `ω_fast = √(3 - 0.045²)` of the fast out-of-phase oscillator mode. -/
noncomputable def oscFastFreq : ℝ :=
  Real.sqrt (3 - (9 / 200 : ℝ) ^ 2)

/-- Definitional unfolding of `oscFastFreq`. -/
lemma oscFastFreq_def : oscFastFreq = Real.sqrt (3 - (9 / 200 : ℝ) ^ 2) := by
  rfl

/-- Positivity of `oscSlowFreq`. -/
lemma oscSlowFreq_pos : 0 < oscSlowFreq := by
  rw [oscSlowFreq_def]
  exact Real.sqrt_pos.mpr (by norm_num)

/-- Upper bound `oscSlowFreq < 1`. -/
lemma oscSlowFreq_lt_one : oscSlowFreq < 1 := by
  rw [oscSlowFreq_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Positivity of `oscFastFreq`. -/
lemma oscFastFreq_pos : 0 < oscFastFreq := by
  rw [oscFastFreq_def]
  exact Real.sqrt_pos.mpr (by norm_num)

/-- Complex conjugate pair of slow eigenvalues `-0.015 ± i √(1 - 0.015²)`. -/
noncomputable def oscSlowLam : Fin 2 → ℂ :=
  ![-(3 / 200 : ℂ) + Complex.I * (oscSlowFreq : ℂ),
    -(3 / 200 : ℂ) - Complex.I * (oscSlowFreq : ℂ)]

/-- Componentwise evaluation of `oscSlowLam`. -/
@[simp, grind =]
lemma oscSlowLam_apply (k : Fin 2) :
    oscSlowLam k =
      (![-(3 / 200 : ℂ) + Complex.I * (oscSlowFreq : ℂ),
        -(3 / 200 : ℂ) - Complex.I * (oscSlowFreq : ℂ)] : Fin 2 → ℂ) k := by
  rfl

/-- Complex conjugate pair of fast eigenvalues `-0.045 ± i √(3 - 0.045²)`. -/
noncomputable def oscFastLam : Fin 2 → ℂ :=
  ![-(9 / 200 : ℂ) + Complex.I * (oscFastFreq : ℂ),
    -(9 / 200 : ℂ) - Complex.I * (oscFastFreq : ℂ)]

/-- Componentwise evaluation of `oscFastLam`. -/
@[simp, grind =]
lemma oscFastLam_apply (k : Fin 2) :
    oscFastLam k =
      (![-(9 / 200 : ℂ) + Complex.I * (oscFastFreq : ℂ),
        -(9 / 200 : ℂ) - Complex.I * (oscFastFreq : ℂ)] : Fin 2 → ℂ) k := by
  rfl

/-- In-phase slow modal eigenvectors `e_k = ![1, 1, λ_k, λ_k]`. -/
noncomputable def oscSlowEig (k : Fin 2) : Fin 4 → ℂ :=
  ![1, 1, oscSlowLam k, oscSlowLam k]

/-- Componentwise evaluation of `oscSlowEig`. -/
@[simp, grind =]
lemma oscSlowEig_apply (k : Fin 2) (i : Fin 4) :
    oscSlowEig k i = (![1, 1, oscSlowLam k, oscSlowLam k] : Fin 4 → ℂ) i := by
  rfl

/-- Out-of-phase fast modal eigenvectors `e_k = ![1, -1, λ_k, -λ_k]`. -/
noncomputable def oscFastEig (k : Fin 2) : Fin 4 → ℂ :=
  ![1, -1, oscFastLam k, -oscFastLam k]

/-- Componentwise evaluation of `oscFastEig`. -/
@[simp, grind =]
lemma oscFastEig_apply (k : Fin 2) (i : Fin 4) :
    oscFastEig k i = (![1, -1, oscFastLam k, -oscFastLam k] : Fin 4 → ℂ) i := by
  rfl

private lemma oscSlowFreq_sq : (oscSlowFreq : ℂ) ^ 2 = (1 - (3 / 200 : ℝ) ^ 2 : ℝ) := by
  rw [oscSlowFreq_def, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]

private lemma oscFastFreq_sq : (oscFastFreq : ℂ) ^ 2 = (3 - (9 / 200 : ℝ) ^ 2 : ℝ) := by
  rw [oscFastFreq_def, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]

/-- Exact eigenvector equation `(A_ℂ) e_k = λ_k e_k` for the slow in-phase mode (`k = 0, 1`). -/
theorem oscSlow_eigenvector (k : Fin 2) :
    (oscillatorMatrix.map (algebraMap ℝ ℂ)) *ᵥ oscSlowEig k = oscSlowLam k • oscSlowEig k := by
  have hsq := oscSlowFreq_sq
  push_cast at hsq
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, oscSlowLam_apply, oscSlowEig_apply]
  · ring_nf; rw [Complex.I_sq]; linear_combination (1 : ℂ) * hsq
  · ring_nf; rw [Complex.I_sq]; linear_combination (1 : ℂ) * hsq
  · ring_nf; rw [Complex.I_sq]; linear_combination (1 : ℂ) * hsq
  · ring_nf; rw [Complex.I_sq]; linear_combination (1 : ℂ) * hsq

/-- Exact eigenvector equation `(A_ℂ) e_k = λ_k e_k` for the fast out-of-phase mode (`k = 0, 1`). -/
theorem oscFast_eigenvector (k : Fin 2) :
    (oscillatorMatrix.map (algebraMap ℝ ℂ)) *ᵥ oscFastEig k = oscFastLam k • oscFastEig k := by
  have hsq := oscFastFreq_sq
  push_cast at hsq
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, oscFastLam_apply, oscFastEig_apply]
  · ring_nf; rw [Complex.I_sq]; linear_combination (1 : ℂ) * hsq
  · ring_nf; rw [Complex.I_sq]; linear_combination (-(1 : ℂ)) * hsq
  · ring_nf; rw [Complex.I_sq]; linear_combination (1 : ℂ) * hsq
  · ring_nf; rw [Complex.I_sq]; linear_combination (-(1 : ℂ)) * hsq

/-- The two slow eigenvalues are distinct. -/
theorem oscSlowLam_injective : Function.Injective oscSlowLam := by
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exfalso
    have him := congrArg Complex.im hk
    simp [oscSlowLam_apply] at him
    linarith [oscSlowFreq_pos]
  · exfalso
    have him := congrArg Complex.im hk
    simp [oscSlowLam_apply] at him
    linarith [oscSlowFreq_pos]
  · rfl

/-- At timelag `τ = 15 * (1 / 10) = 3 / 2`, the slow delay multipliers `exp(λ_k τ)` are
pairwise distinct. -/
theorem oscSlow_multiplier_injective :
    Function.Injective (fun k : Fin 2 ↦ Complex.exp (oscSlowLam k * ((3 / 2 : ℝ) : ℂ))) := by
  intro k₁ k₂ hk
  have hpos : 0 < 3 * oscSlowFreq := by linarith [oscSlowFreq_pos]
  have hlt : 3 * oscSlowFreq < 2 * Real.pi := by
    have h1 : 3 * oscSlowFreq < 3 := by linarith [oscSlowFreq_lt_one]
    have h2 : 2 ≤ Real.pi := Real.two_le_pi
    linarith
  have hk0 : (oscSlowLam ⟨0, by decide⟩).im = oscSlowFreq := by simp [oscSlowLam_apply]
  have hk1 : (oscSlowLam ⟨1, by decide⟩).im = -oscSlowFreq := by simp [oscSlowLam_apply]
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exfalso
    rw [Complex.exp_eq_exp_iff_exists_int] at hk
    obtain ⟨n, hn⟩ := hk
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, hk0, hk1] at him
    ring_nf at him
    rcases le_or_gt n 0 with hn0 | hn1
    · have hn_le : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn0
      have hprod : 2 * Real.pi * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hn_le
      linarith
    · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hprod : 2 * Real.pi * 1 ≤ 2 * Real.pi * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_ge (by positivity)
      linarith
  · exfalso
    rw [Complex.exp_eq_exp_iff_exists_int] at hk
    obtain ⟨n, hn⟩ := hk
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, hk0, hk1] at him
    ring_nf at him
    rcases le_or_gt 0 n with hn0 | hn1
    · have hn_ge : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      have hprod : 0 ≤ 2 * Real.pi * (n : ℝ) :=
        mul_nonneg (by positivity) hn_ge
      linarith
    · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn1
      have hprod : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (-1) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
      linarith
  · rfl

/-- First-mass displacement observable `μ(x) = x₁`. -/
def oscObsX1 (x : Fin 4 → ℝ) : ℝ := x 0

/-- Evaluation of `oscObsX1`. -/
@[simp, grind =]
lemma oscObsX1_apply (x : Fin 4 → ℝ) : oscObsX1 x = x 0 := by rfl

/-- Second-mass displacement observable `μ(x) = x₂`. -/
def oscObsX2 (x : Fin 4 → ℝ) : ℝ := x 1

/-- Evaluation of `oscObsX2`. -/
@[simp, grind =]
lemma oscObsX2_apply (x : Fin 4 → ℝ) : oscObsX2 x = x 1 := by rfl

/-- Sum-of-velocities observable `μ(x) = ẋ₁ + ẋ₂`. -/
noncomputable def oscObsVelSum (x : Fin 4 → ℝ) : ℝ := x 2 + x 3

/-- Evaluation of `oscObsVelSum`. -/
@[simp, grind =]
lemma oscObsVelSum_apply (x : Fin 4 → ℝ) : oscObsVelSum x = x 2 + x 3 := by rfl

/-- Relative-displacement observable `μ(x) = x₂ - x₁` (non-generic for the slow mode). -/
noncomputable def oscObsDiff (x : Fin 4 → ℝ) : ℝ := x 1 - x 0

/-- Evaluation of `oscObsDiff`. -/
@[simp, grind =]
lemma oscObsDiff_apply (x : Fin 4 → ℝ) : oscObsDiff x = x 1 - x 0 := by rfl

/-- Two-dimensional displacement observable `μ_vec(x) = [x₁, x₂]ᵀ`. -/
def oscObsVec (x : Fin 4 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]

/-- Evaluation of `oscObsVec`. -/
@[simp, grind =]
lemma oscObsVec_apply (x : Fin 4 → ℝ) : oscObsVec x = ![x 0, x 1] := by rfl

private def oscObsX1CLM : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)
private def oscObsX2CLM : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 4)
private noncomputable def oscObsVelSumCLM : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ) +
    (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ)
private noncomputable def oscObsDiffCLM : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ)
private def oscObsVecCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0 : Fin 4),
    ContinuousLinearMap.proj (1 : Fin 4)]

private lemma oscObsX1_eq_clm : oscObsX1 = oscObsX1CLM := rfl
private lemma oscObsX2_eq_clm : oscObsX2 = oscObsX2CLM := rfl
private lemma oscObsVelSum_eq_clm : oscObsVelSum = oscObsVelSumCLM := by
  ext x; rfl
private lemma oscObsDiff_eq_clm : oscObsDiff = oscObsDiffCLM := by
  ext x; rfl
private lemma oscObsVec_eq_clm : oscObsVec = oscObsVecCLM := by
  ext x l
  fin_cases l <;> rfl

/-- `oscObsX1` (`x₁`) is a generic scalar observable for the slow oscillator mode. -/
theorem oscObsX1_generic : IsGenericScalarObservable oscObsX1 oscSlowEig := by
  rw [isGenericScalarObservable_iff, oscObsX1_eq_clm]
  refine ⟨oscObsX1CLM.differentiableAt, fun k ↦ ?_⟩
  rw [oscObsX1CLM.fderiv]
  have hev : complexifyFunctional oscObsX1CLM.toLinearMap (oscSlowEig k) = 1 := by
    rw [complexifyFunctional_apply]
    fin_cases k <;> simp [oscObsX1CLM, oscSlowEig_apply]
  rw [hev]
  exact one_ne_zero

/-- `oscObsX2` (`x₂`) is a generic scalar observable for the slow oscillator mode. -/
theorem oscObsX2_generic : IsGenericScalarObservable oscObsX2 oscSlowEig := by
  rw [isGenericScalarObservable_iff, oscObsX2_eq_clm]
  refine ⟨oscObsX2CLM.differentiableAt, fun k ↦ ?_⟩
  rw [oscObsX2CLM.fderiv]
  have hev : complexifyFunctional oscObsX2CLM.toLinearMap (oscSlowEig k) = 1 := by
    rw [complexifyFunctional_apply]
    fin_cases k <;> simp [oscObsX2CLM, oscSlowEig_apply]
  rw [hev]
  exact one_ne_zero

/-- `oscObsVelSum` (`ẋ₁ + ẋ₂`) is a generic scalar observable for the slow oscillator mode. -/
theorem oscObsVelSum_generic : IsGenericScalarObservable oscObsVelSum oscSlowEig := by
  rw [isGenericScalarObservable_iff, oscObsVelSum_eq_clm]
  refine ⟨oscObsVelSumCLM.differentiableAt, fun k ↦ ?_⟩
  rw [oscObsVelSumCLM.fderiv]
  have hev :
      complexifyFunctional oscObsVelSumCLM.toLinearMap (oscSlowEig k) = 2 * oscSlowLam k := by
    rw [complexifyFunctional_apply]
    fin_cases k <;>
      simp [oscObsVelSumCLM, oscSlowEig_apply, oscSlowLam_apply] <;> ring
  rw [hev]
  refine mul_ne_zero (by norm_num) ?_
  intro h0
  have hre := congrArg Complex.re h0
  fin_cases k <;> simp [oscSlowLam_apply] at hre

/-- `oscObsDiff` (`x₂ - x₁`) annihilates both slow eigenvectors at `0`. -/
theorem oscObsDiff_orthogonal (k : Fin 2) :
    complexifyFunctional (fderiv ℝ oscObsDiff 0).toLinearMap (oscSlowEig k) = 0 := by
  rw [oscObsDiff_eq_clm, oscObsDiffCLM.fderiv, complexifyFunctional_apply]
  fin_cases k <;> simp [oscObsDiffCLM, oscSlowEig_apply]

/-- `oscObsDiff` (`x₂ - x₁`) is NOT a generic scalar observable for the slow oscillator mode. -/
theorem oscObsDiff_not_generic : ¬ IsGenericScalarObservable oscObsDiff oscSlowEig := by
  rw [isGenericScalarObservable_iff]
  rintro ⟨_, hgen⟩
  exact hgen 0 (oscObsDiff_orthogonal 0)

/-- Exact modal observable Jacobian `modalObsJacobian oscObsVec oscSlowEig = !![1, 1; 1, 1]`. -/
theorem oscObsVec_modalObsJacobian :
    modalObsJacobian oscObsVec oscSlowEig = Matrix.of ![![1, 1], ![1, 1]] := by
  rw [oscObsVec_eq_clm]
  ext l k
  rw [modalObsJacobian_apply, oscObsVecCLM.fderiv, complexifyLin_apply]
  fin_cases l <;> fin_cases k <;> simp [oscObsVecCLM, oscSlowEig_apply]

/-- `oscObsVec` (`[x₁, x₂]ᵀ`) is a generic multidimensional observable for the slow oscillator
mode, and its Khatri–Rao matrix `khatriRao (modalObsJacobian oscObsVec oscSlowEig) V` has
injective `mulVec` for `p = 5` and `τ = 3 / 2`. -/
theorem oscObsVec_generic :
    IsGenericMultiObservable oscObsVec oscSlowEig ∧
      Function.Injective
        (khatriRao (modalObsJacobian oscObsVec oscSlowEig)
          (delayVandermonde 5 oscSlowLam (3 / 2))).mulVec := by
  have hgen : IsGenericMultiObservable oscObsVec oscSlowEig := by
    rw [isGenericMultiObservable_iff]
    refine ⟨by rw [oscObsVec_eq_clm]; exact oscObsVecCLM.differentiableAt, fun k ↦ ⟨0, ?_⟩⟩
    rw [oscObsVec_modalObsJacobian]
    fin_cases k <;> simp
  refine ⟨hgen, ?_⟩
  exact khatriRao_mulVec_injective_of_vandermonde (by decide)
    (modalObsJacobian oscObsVec oscSlowEig) oscSlowLam (3 / 2)
    oscSlow_multiplier_injective (isGenericMultiObservable_iff.mp hgen).2

/-- Nonlinear spring restoring forces `g(x) = ![0, 0, -2 x₁² + (x₂ - x₁)³, -(x₂ - x₁)³]`
for the 2-DOF oscillator (quadratic softening `-2` on mass 1, cubic hardening `1` between
masses 1 and 2). -/
noncomputable def oscNonlinRem (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, -2 * (x 0) ^ 2 + (x 1 - x 0) ^ 3, -(x 1 - x 0) ^ 3]

/-- Componentwise evaluation of `oscNonlinRem`. -/
@[simp, grind =]
lemma oscNonlinRem_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    oscNonlinRem x i =
      (![0, 0, -2 * (x 0) ^ 2 + (x 1 - x 0) ^ 3, -(x 1 - x 0) ^ 3] : Fin 4 → ℝ) i := by
  rfl

/-- Full nonlinear vector field `v(x) = A x + g(x)` of the 2-DOF spring-damper oscillator. -/
noncomputable def oscVectorField (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  oscillatorMatrix *ᵥ x + oscNonlinRem x

/-- Evaluation of `oscVectorField`. -/
@[simp, grind =]
lemma oscVectorField_apply (x : Fin 4 → ℝ) :
    oscVectorField x = oscillatorMatrix *ᵥ x + oscNonlinRem x := by
  rfl

/-- `oscNonlinRem` is a quadratic remainder (`g(0) = 0` and `g(x) = O(‖x‖²)`). -/
theorem oscNonlinRem_isQuadraticRemainder : IsQuadraticRemainder oscNonlinRem := by
  rw [isQuadraticRemainder_iff]
  refine ⟨by ext i; fin_cases i <;> simp [oscNonlinRem_apply], ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) zero_lt_one] with x hx
  rw [mem_ball_zero_iff] at hx
  have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have hdiff : |x 1 - x 0| ≤ 2 * ‖x‖ := by
    calc |x 1 - x 0| ≤ |x 1| + |x 0| := abs_sub _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add hx1 hx0
      _ = 2 * ‖x‖ := by ring
  have hcube : |x 1 - x 0| ^ 3 ≤ 8 * ‖x‖ ^ 2 := by
    calc |x 1 - x 0| ^ 3 ≤ (2 * ‖x‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdiff 3
      _ = (8 * ‖x‖) * ‖x‖ ^ 2 := by ring
      _ ≤ (8 * 1) * ‖x‖ ^ 2 := by gcongr
      _ = 8 * ‖x‖ ^ 2 := by ring
  have hsq0 : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx0 2
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simp [oscNonlinRem_apply]
  · simp [oscNonlinRem_apply]
  · simp only [Fin.reduceFinMk, oscNonlinRem_apply, Fin.isValue, neg_mul, Matrix.cons_val,
      Real.norm_eq_abs, norm_pow]
    rw [abs_of_nonneg (norm_nonneg x)]
    calc |-(2 * x 0 ^ 2) + (x 1 - x 0) ^ 3|
        ≤ |-(2 * x 0 ^ 2)| + |(x 1 - x 0) ^ 3| := abs_add_le _ _
      _ = 2 * |x 0| ^ 2 + |x 1 - x 0| ^ 3 := by rw [abs_neg, abs_mul, abs_pow, abs_pow]; norm_num
      _ ≤ 2 * ‖x‖ ^ 2 + 8 * ‖x‖ ^ 2 := add_le_add (by linarith) hcube
      _ = 10 * ‖x‖ ^ 2 := by ring
  · simp only [Fin.reduceFinMk, oscNonlinRem_apply, Fin.isValue, neg_mul, Matrix.cons_val,
      norm_neg, norm_pow, Real.norm_eq_abs]
    rw [abs_of_nonneg (norm_nonneg x)]
    calc |x 1 - x 0| ^ 3 ≤ 8 * ‖x‖ ^ 2 := hcube
      _ ≤ 10 * ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]

/-- `oscVectorField` satisfies `IsAutonomousSystemVectorField`. -/
theorem oscVectorField_isAutonomous :
    IsAutonomousSystemVectorField oscVectorField oscillatorMatrix oscNonlinRem := by
  rw [isAutonomousSystemVectorField_iff]
  exact ⟨fun _ ↦ rfl, oscNonlinRem_isQuadraticRemainder⟩

/-- `oscVectorField` is `C^∞` on `Fin 4 → ℝ`. -/
theorem oscVectorField_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) oscVectorField := by
  have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 4 → ℝ ↦ oscillatorMatrix *ᵥ x) :=
    oscillatorMatrix.mulVecLin.toContinuousLinearMap.contDiff
  have hrem : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) oscNonlinRem := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hc0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 4 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have hc1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 4 → ℝ ↦ x 1) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    fin_cases i
    · simpa [oscNonlinRem_apply] using (contDiff_const (c := (0 : ℝ)))
    · simpa [oscNonlinRem_apply] using (contDiff_const (c := (0 : ℝ)))
    · simpa [oscNonlinRem_apply] using
        ((contDiff_const (c := (-2 : ℝ))).mul (hc0.pow 2)).add ((hc1.sub hc0).pow 3)
    · simpa [oscNonlinRem_apply] using ((hc1.sub hc0).pow 3).neg
  have hsum : oscVectorField = (fun x : Fin 4 → ℝ ↦ oscillatorMatrix *ᵥ x) + oscNonlinRem := by
    ext x i
    rfl
  rw [hsum]
  exact hlin.add hrem

/-- Curved 2D parametrization `φ(u₀, u₁) = ![u₀, u₀ + u₀², u₁, u₁]` tangent at `0` to the slow
modal subspace `span ℝ { ![1, 1, 0, 0], ![0, 0, 1, 1] }`. -/
noncomputable def oscCurvedParam (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![u 0, u 0 + (u 0) ^ 2, u 1, u 1]

/-- Componentwise evaluation of `oscCurvedParam`. -/
@[simp, grind =]
lemma oscCurvedParam_apply (u : Fin 2 → ℝ) (i : Fin 4) :
    oscCurvedParam u i = (![u 0, u 0 + (u 0) ^ 2, u 1, u 1] : Fin 4 → ℝ) i := by
  rfl

/-- Global coordinate retraction `ψ(x) = ![x 0, x 2]` for `oscCurvedParam`. -/
def oscCurvedRetract (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 2]

/-- Componentwise evaluation of `oscCurvedRetract`. -/
@[simp, grind =]
lemma oscCurvedRetract_apply (x : Fin 4 → ℝ) (i : Fin 2) :
    oscCurvedRetract x i = (![x 0, x 2] : Fin 2 → ℝ) i := by
  rfl

/-- Global `C^∞` 2D submanifold chart for `Set.range oscCurvedParam` centered at `0`. -/
noncomputable def oscCurvedChart :
    Dynamics.SubmanifoldChart ⊤ Set.univ (Set.range oscCurvedParam) 2 0 where
  U := Set.univ
  W := Set.univ
  φ := oscCurvedParam
  ψ := oscCurvedRetract
  isOpen_U := isOpen_univ
  zero_mem_U := mem_univ 0
  isOpen_W := isOpen_univ
  center_mem_W := mem_univ 0
  W_subset := Subset.rfl
  contDiffOn_φ := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
    have hu0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : Fin 2 → ℝ ↦ u 0) :=
      (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    have hu1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : Fin 2 → ℝ ↦ u 1) :=
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    fin_cases i
    · simpa [oscCurvedParam_apply] using hu0
    · simpa [oscCurvedParam_apply] using hu0.add (hu0.pow 2)
    · simpa [oscCurvedParam_apply] using hu1
    · simpa [oscCurvedParam_apply] using hu1
  φ_zero := by ext i; fin_cases i <;> simp [oscCurvedParam_apply]
  contDiffOn_ψ := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
    have hx0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 4 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have hx2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin 4 → ℝ ↦ x 2) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    fin_cases i
    · simpa [oscCurvedRetract_apply] using hx0
    · simpa [oscCurvedRetract_apply] using hx2
  ψ_center := by ext i; fin_cases i <;> simp [oscCurvedRetract_apply]
  image_φ := by rw [Set.image_univ, Set.inter_univ]
  left_inv := fun u _ ↦ by
    ext i
    fin_cases i <;> simp [oscCurvedRetract_apply, oscCurvedParam_apply]
  right_inv := by
    rintro y ⟨⟨u, rfl⟩, _⟩
    ext i
    fin_cases i <;> simp [oscCurvedRetract_apply, oscCurvedParam_apply]

private noncomputable def oscSlowTangentCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (Matrix.of ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]).mulVecLin.toContinuousLinearMap

private lemma hasFDerivAt_oscCurvedParam_zero : HasFDerivAt oscCurvedParam oscSlowTangentCLM 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun u : Fin 2 → ℝ ↦ oscCurvedParam (0 + u) - oscCurvedParam 0 - oscSlowTangentCLM u)
      =O[𝓝 (0 : Fin 2 → ℝ)] fun u ↦ ‖u‖ ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with u
    have hu0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
    rw [Real.norm_of_nonneg (sq_nonneg ‖u‖), one_mul, pi_norm_le_iff_of_nonneg (sq_nonneg ‖u‖)]
    intro i
    fin_cases i
    · simp [oscCurvedParam_apply, oscSlowTangentCLM, dotProduct]
    · have h1 :
          (oscCurvedParam (0 + u) - oscCurvedParam 0 - oscSlowTangentCLM u) ⟨1, by decide⟩ =
            u 0 ^ 2 := by
        simp [oscCurvedParam_apply, oscSlowTangentCLM, dotProduct, Fin.sum_univ_two]
      rw [h1, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
    · simp [oscCurvedParam_apply, oscSlowTangentCLM, dotProduct]
    · simp [oscCurvedParam_apply, oscSlowTangentCLM, dotProduct]
  have ho : (fun u : Fin 2 → ℝ ↦ ‖u‖ ^ 2) =o[𝓝 (0 : Fin 2 → ℝ)] fun u ↦ u := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) hc] with u hu
    rw [mem_ball_zero_iff] at hu
    rw [Real.norm_of_nonneg (sq_nonneg ‖u‖), sq]
    exact mul_le_mul_of_nonneg_right hu.le (norm_nonneg u)
  exact hbig.trans_isLittleO ho

private lemma oscCurvedChart_geomTangent_cpx :
    complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (Set.range oscCurvedParam) 0) =
      Submodule.span ℂ (Set.range oscSlowEig) := by
  rw [oscCurvedChart.geomTangentSubspace_eq_range_fderiv_φ le_top]
  change complexifySubmodule (LinearMap.range (fderiv ℝ oscCurvedParam 0).toLinearMap) = _
  rw [hasFDerivAt_oscCurvedParam_zero.fderiv, complexifySubmodule_range]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have hdiff_eq : oscSlowLam 0 - oscSlowLam 1 = 2 * Complex.I * (oscSlowFreq : ℂ) := by
      simp [oscSlowLam_apply]
      ring
    have hfreq_ne : (oscSlowFreq : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr oscSlowFreq_pos.ne'
    let c₀ : ℂ := (z 1 - oscSlowLam 1 * z 0) / (oscSlowLam 0 - oscSlowLam 1)
    let c₁ : ℂ := (oscSlowLam 0 * z 0 - z 1) / (oscSlowLam 0 - oscSlowLam 1)
    have h0 : complexifyLin oscSlowTangentCLM.toLinearMap z 0 = z 0 := by
      rw [complexifyLin_apply]
      simp [oscSlowTangentCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm Complex.I,
        Complex.re_add_im]
    have h1 : complexifyLin oscSlowTangentCLM.toLinearMap z 1 = z 0 := by
      rw [complexifyLin_apply]
      simp [oscSlowTangentCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm Complex.I,
        Complex.re_add_im]
    have h2 : complexifyLin oscSlowTangentCLM.toLinearMap z 2 = z 1 := by
      rw [complexifyLin_apply]
      simp [oscSlowTangentCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm Complex.I,
        Complex.re_add_im]
    have h3 : complexifyLin oscSlowTangentCLM.toLinearMap z 3 = z 1 := by
      rw [complexifyLin_apply]
      simp [oscSlowTangentCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm Complex.I,
        Complex.re_add_im]
    have he0 : oscSlowEig 0 ⟨0, by decide⟩ = 1 ∧ oscSlowEig 0 ⟨1, by decide⟩ = 1 ∧
        oscSlowEig 0 ⟨2, by decide⟩ = oscSlowLam 0 ∧
        oscSlowEig 0 ⟨3, by decide⟩ = oscSlowLam 0 := by
      simp [oscSlowEig_apply]
    have he1 : oscSlowEig 1 ⟨0, by decide⟩ = 1 ∧ oscSlowEig 1 ⟨1, by decide⟩ = 1 ∧
        oscSlowEig 1 ⟨2, by decide⟩ = oscSlowLam 1 ∧
        oscSlowEig 1 ⟨3, by decide⟩ = oscSlowLam 1 := by
      simp [oscSlowEig_apply]
    have hcomb :
        complexifyLin oscSlowTangentCLM.toLinearMap z =
          c₀ • oscSlowEig 0 + c₁ • oscSlowEig 1 := by
      ext i
      fin_cases i
      · change complexifyLin oscSlowTangentCLM.toLinearMap z 0 = _
        rw [h0]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he0, he1, c₀, c₁]
        rw [hdiff_eq]
        field_simp [hfreq_ne]
        linear_combination -(z 0) * hdiff_eq
      · change complexifyLin oscSlowTangentCLM.toLinearMap z 1 = _
        rw [h1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he0, he1, c₀, c₁]
        rw [hdiff_eq]
        field_simp [hfreq_ne]
        linear_combination -(z 0) * hdiff_eq
      · change complexifyLin oscSlowTangentCLM.toLinearMap z 2 = _
        rw [h2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he0, he1, c₀, c₁]
        rw [hdiff_eq]
        field_simp [hfreq_ne]
        linear_combination -(z 1) * hdiff_eq
      · change complexifyLin oscSlowTangentCLM.toLinearMap z 3 = _
        rw [h3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he0, he1, c₀, c₁]
        rw [hdiff_eq]
        field_simp [hfreq_ne]
        linear_combination -(z 1) * hdiff_eq
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨![1, oscSlowLam k], ?_⟩
    ext i
    fin_cases i <;>
      simp [oscSlowTangentCLM, oscSlowEig_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Joint satisfiability witness on the 2-DOF nonlinear spring-damper oscillator (`oscVectorField`)
and a curved 2D submanifold `M_osc = Set.range oscCurvedParam` tangent to the slow modal plane:
1. `thm_tangent_of_vectorField` produces a local flow `Φ` and 2D `C^∞` delay-embedded chart
   `c_tilde₁` for `μ₁ = oscObsX1` (`p = 5, τ = 3/2`) with complexified tangent space
   `LinearMap.range (delayVandermonde 5 oscSlowLam (3/2)).mulVecLin`;
2. `thm_diag_eigenvector` and `thm_diag` hold on `c_tilde₁`;
3. `thm_noobs` shows that `μ₂ = oscObsX2` yields the exact same real and complexified delay
   tangent spaces and linearized dynamics as `μ₁ = oscObsX1`;
4. `not_injective_fderiv_delaySamplingMap_comp_chart_of_orthogonal` shows that `oscObsDiff`
   (`x₂ - x₁`) fails to embed `M_osc`. -/
theorem oscillator_joint_theorems_witness :
    ∃ (Φ : Flow ℝ (Fin 4 → ℝ)) (U₁ : Set (Fin 2 → ℝ))
      (c_tilde₁ : Dynamics.SubmanifoldChart ⊤ Set.univ
        (delaySamplingMap (p := 5) oscObsX1 Φ (3 / 2) ∘ oscCurvedChart.φ '' U₁) 2
        (delayFixedPoint 5 (oscObsX1 0)))
      (U₂ : Set (Fin 2 → ℝ)),
      Nonempty (Dynamics.SubmanifoldChart ⊤ Set.univ
        (delaySamplingMap (p := 5) oscObsX2 Φ (3 / 2) ∘ oscCurvedChart.φ '' U₂) 2
        (delayFixedPoint 5 (oscObsX2 0))) ∧
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (delaySamplingMap (p := 5) oscObsX1 Φ (3 / 2) ∘ oscCurvedChart.φ '' U₁)
          (delayFixedPoint 5 (oscObsX1 0))) =
        LinearMap.range (delayVandermonde 5 oscSlowLam (3 / 2)).mulVecLin ∧
      (∀ idx : Fin 2,
        complexifyLin
          (fderiv ℝ
            (delayEmbeddedVectorField oscCurvedChart c_tilde₁
              (delaySamplingMap (p := 5) oscObsX1 Φ (3 / 2)) oscVectorField)
            (delayFixedPoint 5 (oscObsX1 0))).toLinearMap
          ((delayVandermonde 5 oscSlowLam (3 / 2)).col idx) =
        oscSlowLam idx • (delayVandermonde 5 oscSlowLam (3 / 2)).col idx) ∧
      Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (delaySamplingMap (p := 5) oscObsX1 Φ (3 / 2) ∘ oscCurvedChart.φ '' U₁)
          (delayFixedPoint 5 (oscObsX1 0)) =
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (delaySamplingMap (p := 5) oscObsX2 Φ (3 / 2) ∘ oscCurvedChart.φ '' U₂)
          (delayFixedPoint 5 (oscObsX2 0)) ∧
      ¬ Function.Injective
        (fderiv ℝ (delaySamplingMap (p := 5) oscObsDiff Φ (3 / 2) ∘ oscCurvedChart.φ) 0) := by
  have hcd_x1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) oscObsX1 Set.univ := by
    rw [oscObsX1_eq_clm]
    exact oscObsX1CLM.contDiff.contDiffOn
  have hcd_x2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) oscObsX2 Set.univ := by
    rw [oscObsX2_eq_clm]
    exact oscObsX2CLM.contDiff.contDiffOn
  obtain ⟨Φ, hfix, _, hΦ_time, _, hΦ_var⟩ :=
    exists_local_flow_eq_exp_of_contDiffOn (r := ⊤) (le_top : (1 : ℕ∞) ≤ ⊤) isOpen_univ
      (mem_univ (0 : Fin 4 → ℝ)) oscVectorField_contDiff.contDiffOn
      oscVectorField_isAutonomous.apply_zero oscVectorField_isAutonomous.hasFDerivAt_zero
      ((5 : ℝ) * |(3 / 2 : ℝ)|)
  obtain ⟨U₁, _, c_tilde₁, _, _, _, _, _, _, _, _, hcφ₁, hTang₁⟩ :=
    thm_tangent (k := ⊤) (le_top : (1 : ℕ∞) ≤ ⊤) oscCurvedChart isOpen_univ (mem_univ 0) hcd_x1
      (fun j ↦ (hΦ_time _).contDiffOn) (by decide : (2 : ℕ) ≤ 5) oscSlow_multiplier_injective
      oscObsX1_generic hfix (fun j ↦ hΦ_var _) oscSlow_eigenvector oscCurvedChart_geomTangent_cpx
  obtain ⟨U₂, _, c_tilde₂, _, _, _, _, _, _, _, _, hcφ₂, _⟩ :=
    thm_tangent (k := ⊤) (le_top : (1 : ℕ∞) ≤ ⊤) oscCurvedChart isOpen_univ (mem_univ 0) hcd_x2
      (fun j ↦ (hΦ_time _).contDiffOn) (by decide : (2 : ℕ) ≤ 5) oscSlow_multiplier_injective
      oscObsX2_generic hfix (fun j ↦ hΦ_var _) oscSlow_eigenvector oscCurvedChart_geomTangent_cpx
  have hS1_cd : ContDiffAt ℝ 2 (delaySamplingMap (p := 5) oscObsX1 Φ (3 / 2)) 0 := by
    refine contDiffAt_pi.mpr fun j ↦ ?_
    have heq : (fun x ↦ oscObsX1 (Φ (((j : ℕ) : ℝ) * (3 / 2)) x)) =
        fun x ↦ delaySamplingMap (p := 5) oscObsX1 Φ (3 / 2) x j := by
      ext x; rw [delaySamplingMap_apply]
    rw [← heq]
    have hΦ2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (Φ (((j : ℕ) : ℝ) * (3 / 2))) 0 :=
      ((hΦ_time _).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
    have hμ2 : ContDiffAt ℝ (2 : WithTop ℕ∞) oscObsX1 (Φ (((j : ℕ) : ℝ) * (3 / 2)) 0) := by
      rw [oscObsX1_eq_clm]
      exact oscObsX1CLM.contDiff.contDiffAt
    exact hμ2.comp 0 hΦ2
  have hS2_cd : ContDiffAt ℝ 2 (delaySamplingMap (p := 5) oscObsX2 Φ (3 / 2)) 0 := by
    refine contDiffAt_pi.mpr fun j ↦ ?_
    have heq : (fun x ↦ oscObsX2 (Φ (((j : ℕ) : ℝ) * (3 / 2)) x)) =
        fun x ↦ delaySamplingMap (p := 5) oscObsX2 Φ (3 / 2) x j := by
      ext x; rw [delaySamplingMap_apply]
    rw [← heq]
    have hΦ2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (Φ (((j : ℕ) : ℝ) * (3 / 2))) 0 :=
      ((hΦ_time _).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
    have hμ2 : ContDiffAt ℝ (2 : WithTop ℕ∞) oscObsX2 (Φ (((j : ℕ) : ℝ) * (3 / 2)) 0) := by
      rw [oscObsX2_eq_clm]
      exact oscObsX2CLM.contDiff.contDiffAt
    exact hμ2.comp 0 hΦ2
  have hΦ_diff : ∀ j : Fin 5, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * (3 / 2))) 0 := by
    intro j
    have hΦ1 : ContDiff ℝ (1 : WithTop ℕ∞) (Φ (((j : ℕ) : ℝ) * (3 / 2))) :=
      (hΦ_time _).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    exact hΦ1.differentiable one_ne_zero 0
  have hnoobs := thm_noobs (k₁ := ⊤) (k₂ := ⊤) (le_top : (1 : ℕ∞) ≤ ⊤) (le_top : (1 : ℕ∞) ≤ ⊤)
    oscCurvedChart c_tilde₁ oscCurvedChart c_tilde₂ (by decide) oscSlow_multiplier_injective
    hS1_cd oscVectorField_isAutonomous oscObsX1_generic hfix hΦ_diff (fun j ↦ hΦ_var _)
    oscSlow_eigenvector oscCurvedChart_geomTangent_cpx (Eventually.of_forall (congrFun hcφ₁))
    hS2_cd oscVectorField_isAutonomous oscObsX2_generic hfix hΦ_diff (fun j ↦ hΦ_var _)
    oscSlow_eigenvector oscCurvedChart_geomTangent_cpx (Eventually.of_forall (congrFun hcφ₂))
  have he0_ne : oscSlowEig 0 ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [oscSlowEig_apply] at h00
  have he0_mem : oscSlowEig 0 ∈
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (Set.range oscCurvedParam) 0) := by
    rw [oscCurvedChart_geomTangent_cpx]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hdiff_diff : DifferentiableAt ℝ oscObsDiff 0 := by
    rw [oscObsDiff_eq_clm]
    exact oscObsDiffCLM.differentiableAt
  have hnot_inj := (not_injective_fderiv_delaySamplingMap_comp_chart_of_orthogonal
    (le_top : (1 : ℕ∞) ≤ ⊤) oscCurvedChart hdiff_diff hfix hΦ_diff (fun j ↦ hΦ_var _)
    he0_ne (oscSlow_eigenvector 0) he0_mem (oscObsDiff_orthogonal 0)).1
  exact ⟨Φ, U₁, c_tilde₁, U₂, ⟨c_tilde₂⟩, hTang₁, fun idx ↦ (hnoobs.2.2.2.1 idx).1,
    hnoobs.2.2.1, hnot_inj⟩

end Oscillator2DOF

/-! ### 2. Section 4.2: Reflection Symmetry Obstruction -/

section SymmetryObstruction

/-- **Midpoint / reflection symmetry obstruction (Section 4.2)**: If a real linear reflection
`R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` leaves a scalar observable `μ` invariant (`∀ x, μ (R x) = μ x`)
and acts as `-1` on a complex mode `e k₀` (`complexifyLin R (e k₀) = -(e k₀)`), then the
complexified observable differential annihilates `e k₀` and `μ` is not generic for `e`. -/
theorem midpoint_symmetry_obstruction {n d : ℕ} (R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (μ : (Fin n → ℝ) → ℝ) (hμ_symm : ∀ x, μ (R x) = μ x)
    (e : Fin d → (Fin n → ℂ)) (k₀ : Fin d)
    (he_anti : complexifyLin R (e k₀) = -(e k₀)) :
    complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀) = 0 ∧
      ¬ IsGenericScalarObservable μ e := by
  by_cases hμ_diff : DifferentiableAt ℝ μ 0
  · have hμ0 : DifferentiableAt ℝ μ (R.toContinuousLinearMap 0) := by simpa using hμ_diff
    have hcomp_eq : μ ∘ R.toContinuousLinearMap = μ := funext hμ_symm
    have hfd : (fderiv ℝ μ 0).comp R.toContinuousLinearMap = fderiv ℝ μ 0 := by
      have h1 := fderiv_comp 0 hμ0 R.toContinuousLinearMap.differentiableAt
      rw [hcomp_eq, map_zero, R.toContinuousLinearMap.fderiv] at h1
      exact h1.symm
    have hlin_comp : (fderiv ℝ μ 0).toLinearMap.comp R = (fderiv ℝ μ 0).toLinearMap :=
      LinearMap.ext fun x ↦ congrArg (fun L ↦ L x) hfd
    have heval_comp :
        complexifyFunctional ((fderiv ℝ μ 0).toLinearMap.comp R) (e k₀) =
          complexifyFunctional (fderiv ℝ μ 0).toLinearMap (complexifyLin R (e k₀)) := by
      rw [complexifyFunctional_apply, complexifyFunctional_apply]
      have hre : (fun i ↦ (complexifyLin R (e k₀) i).re) = R (fun i ↦ (e k₀ i).re) := by
        ext i; simp
      have him : (fun i ↦ (complexifyLin R (e k₀) i).im) = R (fun i ↦ (e k₀ i).im) := by
        ext i; simp
      rw [hre, him, LinearMap.comp_apply, LinearMap.comp_apply]
    have hneg :
        complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀) =
          -complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀) := by
      calc
        complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀)
            = complexifyFunctional ((fderiv ℝ μ 0).toLinearMap.comp R) (e k₀) := by
                rw [hlin_comp]
        _ = complexifyFunctional (fderiv ℝ μ 0).toLinearMap (complexifyLin R (e k₀)) := heval_comp
        _ = complexifyFunctional (fderiv ℝ μ 0).toLinearMap (-(e k₀)) := by rw [he_anti]
        _ = -complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀) := map_neg _ _
    have hzero : complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀) = 0 :=
      CharZero.eq_neg_self_iff.mp hneg
    refine ⟨hzero, ?_⟩
    rw [isGenericScalarObservable_iff]
    rintro ⟨_, hgen⟩
    exact hgen k₀ hzero
  · have hfd0 : fderiv ℝ μ 0 = 0 := fderiv_zero_of_not_differentiableAt hμ_diff
    have hzero : complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k₀) = 0 := by
      have hlin0 : (fderiv ℝ μ 0).toLinearMap = 0 := by
        rw [hfd0]
        rfl
      rw [hlin0, complexifyFunctional_apply]
      simp
    refine ⟨hzero, ?_⟩
    rw [isGenericScalarObservable_iff]
    rintro ⟨hdiff, _⟩
    exact hμ_diff hdiff

/-- Every linear involution `R` (`R ∘ₗ R = id`) splits any complex vector `z` into an
`R`-symmetric part and an `R`-antisymmetric part. -/
theorem reflection_involution_decomposition {n : ℕ} (R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hR_inv : R.comp R = LinearMap.id) (z : Fin n → ℂ) :
    ∃ z_symm z_anti : Fin n → ℂ,
      z = z_symm + z_anti ∧ complexifyLin R z_symm = z_symm ∧ complexifyLin R z_anti = -z_anti := by
  have hR2 : (complexifyLin R).comp (complexifyLin R) = LinearMap.id := by
    rw [← complexifyLin_comp, hR_inv, complexifyLin_id]
  have hRRz : complexifyLin R (complexifyLin R z) = z := by
    simpa using LinearMap.congr_fun hR2 z
  refine ⟨((2 : ℂ)⁻¹) • (z + complexifyLin R z), ((2 : ℂ)⁻¹) • (z - complexifyLin R z), ?_, ?_, ?_⟩
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [map_smul, map_add, hRRz, add_comm]
  · rw [map_smul, map_sub, hRRz, ← neg_sub, smul_neg]

end SymmetryObstruction

/-! ### 3. Section 4.3: Tank Sloshing Dispersion Relation and 1:2 Resonance -/

section TankSloshing

/-- Linear potential-theory tank sloshing eigenfrequency
`ω_k = √((g π / w) k tanh(π k h / w))` (Section 4.3). -/
noncomputable def sloshingDispersionFreq (g h w : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((g * Real.pi / w) * (k : ℝ) * Real.tanh (Real.pi * (k : ℝ) * (h / w)))

/-- Definitional unfolding of `sloshingDispersionFreq`. -/
lemma sloshingDispersionFreq_def (g h w : ℝ) (k : ℕ) :
    sloshingDispersionFreq g h w k =
      Real.sqrt ((g * Real.pi / w) * (k : ℝ) * Real.tanh (Real.pi * (k : ℝ) * (h / w))) := by
  rfl

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  rw [← sub_pos, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_sub_div _ _ (Real.cosh_pos y).ne' (Real.cosh_pos x).ne', ← Real.sinh_sub]
  exact div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hxy))
    (mul_pos (Real.cosh_pos y) (Real.cosh_pos x))

/-- Positivity of `sloshingDispersionFreq g h w k` for `g, h, w > 0` and `1 ≤ k`. -/
theorem sloshingDispersionFreq_pos {g h w : ℝ} (hg : 0 < g) (hh : 0 < h) (hw : 0 < w)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < sloshingDispersionFreq g h w k := by
  rw [sloshingDispersionFreq_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  have harg_pos : 0 < Real.pi * (k : ℝ) * (h / w) :=
    mul_pos (mul_pos Real.pi_pos hk_pos) (div_pos hh hw)
  exact Real.sqrt_pos.mpr
    (mul_pos (mul_pos (div_pos (mul_pos hg Real.pi_pos) hw) hk_pos) (tanh_pos_of_pos harg_pos))

/-- Strict monotonicity of `sloshingDispersionFreq g h w k` in the mode number `k ≥ 1`. -/
theorem sloshingDispersionFreq_strictMono {g h w : ℝ} (hg : 0 < g) (hh : 0 < h) (hw : 0 < w)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂) :
    sloshingDispersionFreq g h w k₁ < sloshingDispersionFreq g h w k₂ := by
  rw [sloshingDispersionFreq_def, sloshingDispersionFreq_def]
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk₁)
  have hk12 : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < g * Real.pi / w := div_pos (mul_pos hg Real.pi_pos) hw
  have hα_pos : 0 < Real.pi * (h / w) := mul_pos Real.pi_pos (div_pos hh hw)
  have harg1_pos : 0 < Real.pi * (k₁ : ℝ) * (h / w) := by
    have : Real.pi * (k₁ : ℝ) * (h / w) = (Real.pi * (h / w)) * (k₁ : ℝ) := by ring
    rw [this]
    exact mul_pos hα_pos hk1_pos
  have harg_lt : Real.pi * (k₁ : ℝ) * (h / w) < Real.pi * (k₂ : ℝ) * (h / w) := by
    have h1 : (Real.pi * (h / w)) * (k₁ : ℝ) < (Real.pi * (h / w)) * (k₂ : ℝ) :=
      mul_lt_mul_of_pos_left hk12 hα_pos
    linarith [show Real.pi * (k₁ : ℝ) * (h / w) = (Real.pi * (h / w)) * (k₁ : ℝ) by ring,
      show Real.pi * (k₂ : ℝ) * (h / w) = (Real.pi * (h / w)) * (k₂ : ℝ) by ring]
  have htanh1_pos : 0 < Real.tanh (Real.pi * (k₁ : ℝ) * (h / w)) := tanh_pos_of_pos harg1_pos
  have htanh_lt :
      Real.tanh (Real.pi * (k₁ : ℝ) * (h / w)) < Real.tanh (Real.pi * (k₂ : ℝ) * (h / w)) :=
    tanh_strictMono harg_lt
  have hprod_lt :
      (g * Real.pi / w) * (k₁ : ℝ) * Real.tanh (Real.pi * (k₁ : ℝ) * (h / w)) <
        (g * Real.pi / w) * (k₂ : ℝ) * Real.tanh (Real.pi * (k₂ : ℝ) * (h / w)) := by
    have h1 :
        (g * Real.pi / w) * (k₁ : ℝ) < (g * Real.pi / w) * (k₂ : ℝ) :=
      mul_lt_mul_of_pos_left hk12 hc_pos
    exact mul_lt_mul'' h1 htanh_lt (mul_nonneg hc_pos.le hk1_pos.le) htanh1_pos.le
  exact Real.sqrt_lt_sqrt
    (mul_nonneg (mul_nonneg hc_pos.le hk1_pos.le) htanh1_pos.le) hprod_lt

/-- Exact frequency-squared ratio `ω₄² / ω₁² = 4 tanh(4 π h / w) / tanh(π h / w)` governing the
1:2 internal resonance between sloshing modes 1 and 4. -/
theorem sloshingDispersionFreq_mode4_div_mode1_sq {g h w : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hw : 0 < w) :
    (sloshingDispersionFreq g h w 4) ^ 2 / (sloshingDispersionFreq g h w 1) ^ 2 =
      4 * Real.tanh (4 * Real.pi * (h / w)) / Real.tanh (Real.pi * (h / w)) := by
  have hc_pos : 0 < g * Real.pi / w := div_pos (mul_pos hg Real.pi_pos) hw
  have hα_pos : 0 < Real.pi * (h / w) := mul_pos Real.pi_pos (div_pos hh hw)
  have h1_nonneg : 0 ≤ (g * Real.pi / w) * ((1 : ℕ) : ℝ) *
      Real.tanh (Real.pi * ((1 : ℕ) : ℝ) * (h / w)) := by
    have : Real.pi * ((1 : ℕ) : ℝ) * (h / w) = Real.pi * (h / w) := by norm_num
    rw [this]
    exact mul_nonneg (mul_nonneg hc_pos.le (by norm_num)) (tanh_pos_of_pos hα_pos).le
  have h4_nonneg : 0 ≤ (g * Real.pi / w) * ((4 : ℕ) : ℝ) *
      Real.tanh (Real.pi * ((4 : ℕ) : ℝ) * (h / w)) := by
    have h4α : 0 < Real.pi * ((4 : ℕ) : ℝ) * (h / w) := by positivity
    exact mul_nonneg (mul_nonneg hc_pos.le (by norm_num)) (tanh_pos_of_pos h4α).le
  rw [sloshingDispersionFreq_def, sloshingDispersionFreq_def,
    Real.sq_sqrt h4_nonneg, Real.sq_sqrt h1_nonneg]
  have h1_eq : Real.pi * ((1 : ℕ) : ℝ) * (h / w) = Real.pi * (h / w) := by norm_num
  have h4_eq : Real.pi * ((4 : ℕ) : ℝ) * (h / w) = 4 * Real.pi * (h / w) := by
    push_cast; ring
  rw [h1_eq, h4_eq]
  have hc_ne : g * Real.pi / w ≠ 0 := hc_pos.ne'
  push_cast
  field_simp [hc_ne]

/-- Lower bound `2 ω₁ < ω₄` for tank sloshing modes 1 and 4 (matching `7.80` vs `15.7` rad/s). -/
theorem sloshingDispersionFreq_two_mul_mode1_lt_mode4 {g h w : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hw : 0 < w) :
    2 * sloshingDispersionFreq g h w 1 < sloshingDispersionFreq g h w 4 := by
  have hω1_pos : 0 < sloshingDispersionFreq g h w 1 :=
    sloshingDispersionFreq_pos hg hh hw le_rfl
  have hω4_pos : 0 < sloshingDispersionFreq g h w 4 :=
    sloshingDispersionFreq_pos hg hh hw (by decide)
  have hα_pos : 0 < Real.pi * (h / w) := mul_pos Real.pi_pos (div_pos hh hw)
  have ht1_pos : 0 < Real.tanh (Real.pi * (h / w)) := tanh_pos_of_pos hα_pos
  have ht_lt : Real.tanh (Real.pi * (h / w)) < Real.tanh (4 * Real.pi * (h / w)) :=
    tanh_strictMono (by linarith)
  have hratio := sloshingDispersionFreq_mode4_div_mode1_sq hg hh hw
  have hsq_lt :
      (2 * sloshingDispersionFreq g h w 1) ^ 2 < (sloshingDispersionFreq g h w 4) ^ 2 := by
    have h4 : 4 < 4 * Real.tanh (4 * Real.pi * (h / w)) / Real.tanh (Real.pi * (h / w)) := by
      rw [lt_div_iff₀ ht1_pos]
      linarith
    rw [← hratio, lt_div_iff₀ (sq_pos_of_pos hω1_pos)] at h4
    linarith [show (2 * sloshingDispersionFreq g h w 1) ^ 2 =
      4 * sloshingDispersionFreq g h w 1 ^ 2 by ring]
  nlinarith

end TankSloshing

/-! ### 4. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-! #### Erratum 1: Distinct eigenvalues vs. distinct delay multipliers `exp(λ_k τ)` -/

/-- `2 × 2` system matrix `A_err = ![[-1, π], [-π, -1]]` with distinct eigenvalues `-1 ± i π`
whose delay multipliers at `τ = 1` collide at `-e⁻¹`. -/
noncomputable def erratum1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), Real.pi], ![-Real.pi, -1]]

/-- Entrywise evaluation of `erratum1Matrix`. -/
@[simp, grind =]
lemma erratum1Matrix_apply (i j : Fin 2) :
    erratum1Matrix i j = (![![(-1 : ℝ), Real.pi], ![-Real.pi, -1]] : Fin 2 → Fin 2 → ℝ) i j := by
  rfl

/-- Distinct eigenvalues `-1 ± i π` of `erratum1Matrix`. -/
noncomputable def erratum1Lam : Fin 2 → ℂ :=
  ![-1 + Complex.I * Real.pi, -1 - Complex.I * Real.pi]

/-- Componentwise evaluation of `erratum1Lam`. -/
@[simp, grind =]
lemma erratum1Lam_apply (k : Fin 2) :
    erratum1Lam k = (![-1 + Complex.I * Real.pi, -1 - Complex.I * Real.pi] : Fin 2 → ℂ) k := by
  rfl

/-- Eigenvectors `![1, i]` and `![1, -i]` of `erratum1Matrix`. -/
noncomputable def erratum1Eig : Fin 2 → (Fin 2 → ℂ) :=
  ![![(1 : ℂ), Complex.I], ![1, -Complex.I]]

/-- Componentwise evaluation of `erratum1Eig`. -/
@[simp, grind =]
lemma erratum1Eig_apply (k i : Fin 2) :
    erratum1Eig k i = (![![(1 : ℂ), Complex.I], ![1, -Complex.I]] : Fin 2 → Fin 2 → ℂ) k i := by
  rfl

/-- Generic coordinate observable `μ(x) = x 0` for `erratum1Matrix`. -/
def erratum1Obs (x : Fin 2 → ℝ) : ℝ := x 0

/-- Evaluation of `erratum1Obs`. -/
@[simp, grind =]
lemma erratum1Obs_apply (x : Fin 2 → ℝ) : erratum1Obs x = x 0 := by rfl

/-- `erratum1Eig k` is an eigenvector of `erratum1Matrix` with eigenvalue `erratum1Lam k`. -/
theorem erratum1_eigenvector (k : Fin 2) :
    (erratum1Matrix.map (algebraMap ℝ ℂ)) *ᵥ erratum1Eig k = erratum1Lam k • erratum1Eig k := by
  fin_cases k <;> ext i <;> fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum1Lam_apply, erratum1Eig_apply]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum1Lam_apply, erratum1Eig_apply]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum1Lam_apply, erratum1Eig_apply]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, erratum1Lam_apply, erratum1Eig_apply]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The two eigenvalues `-1 + i π` and `-1 - i π` of `erratum1Matrix` are distinct. -/
theorem erratum1Lam_injective : Function.Injective erratum1Lam := by
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exfalso
    have him := congrArg Complex.im hk
    simp [erratum1Lam_apply] at him
    linarith [Real.pi_pos]
  · exfalso
    have him := congrArg Complex.im hk
    simp [erratum1Lam_apply] at him
    linarith [Real.pi_pos]
  · rfl

/-- `erratum1Obs` is a generic scalar observable for `erratum1Eig`. -/
theorem erratum1Obs_generic : IsGenericScalarObservable erratum1Obs erratum1Eig := by
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have hobs : erratum1Obs = π₀ := rfl
  rw [isGenericScalarObservable_iff, hobs]
  refine ⟨π₀.differentiableAt, fun k ↦ ?_⟩
  rw [π₀.fderiv, complexifyFunctional_apply]
  fin_cases k <;> simp [π₀, erratum1Eig_apply]

/-- Despite `erratum1Lam 0 ≠ erratum1Lam 1`, both delay multipliers at `τ = 1` equal
`-Real.exp (-1)`. -/
theorem erratum1_exp_eq :
    Complex.exp (erratum1Lam 0 * ((1 : ℝ) : ℂ)) = Complex.exp (erratum1Lam 1 * ((1 : ℝ) : ℂ)) := by
  have hexp_pos : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]
    simp
  have hexp_neg : Complex.exp ((-Real.pi : ℂ) * Complex.I) = -1 := by
    have heq : (-Real.pi : ℂ) * Complex.I = ((-Real.pi : ℝ) : ℂ) * Complex.I := by simp
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
    simp
  have h0 : erratum1Lam 0 * ((1 : ℝ) : ℂ) = -1 + (Real.pi : ℂ) * Complex.I := by
    simp [erratum1Lam_apply]
    ring
  have h1 : erratum1Lam 1 * ((1 : ℝ) : ℂ) = -1 + (-Real.pi : ℂ) * Complex.I := by
    simp [erratum1Lam_apply]
    ring
  rw [h0, h1, Complex.exp_add, Complex.exp_add, hexp_pos, hexp_neg]

/-- The two columns of `delayVandermonde 5 erratum1Lam 1` are identical, so its rank drops to
`1 < 2`. -/
theorem erratum1_vandermonde_col_eq_and_rank :
    (delayVandermonde 5 erratum1Lam 1).col 0 = (delayVandermonde 5 erratum1Lam 1).col 1 ∧
      (delayVandermonde 5 erratum1Lam 1).rank = 1 := by
  have hcol :
      (delayVandermonde 5 erratum1Lam 1).col 0 = (delayVandermonde 5 erratum1Lam 1).col 1 := by
    ext j
    simp only [Matrix.col_apply, delayVandermonde_apply]
    rw [erratum1_exp_eq]
  refine ⟨hcol, ?_⟩
  let V : Matrix (Fin 5) (Fin 2) ℂ := delayVandermonde 5 erratum1Lam 1
  change Module.finrank ℂ (LinearMap.range V.mulVecLin) = 1
  have hrange_eq :
      LinearMap.range V.mulVecLin = Submodule.span ℂ ({V.col 0} : Set (Fin 5 → ℂ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have hvec : V.mulVecLin z = (z 0 + z 1) • V.col 0 := by
        ext j
        have hcolj : V j 0 = V j 1 := congrFun hcol j
        change (V *ᵥ z) j = (z 0 + z 1) * V j 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hcolj]
        ring
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![1, 0], ?_⟩
      ext j
      change (V *ᵥ ![1, 0]) j = V j 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hrange_eq]
  refine finrank_span_singleton ?_
  intro h0
  have h00 := congrFun h0 0
  simp [V, Matrix.col_apply, delayVandermonde_apply] at h00

/-- For the linear system `ẋ = erratum1Matrix *ᵥ x` at `τ = 1`, `p = 5` with generic observable
`erratum1Obs`, the delay sampling map differential `fderiv ℝ (delaySamplingMap ...) 0` is NOT
injective and its range has real dimension `1 < 2`. -/
theorem erratum1_fderiv_delaySamplingMap_not_injective :
    let hv_lip := erratum1Matrix.mulVecLin.toContinuousLinearMap.lipschitzWith
    let Φ := TauCeti.flowOfLipschitz erratum1Matrix.mulVecLin hv_lip
    ¬ Function.Injective (fderiv ℝ (delaySamplingMap (p := 5) erratum1Obs Φ 1) 0) ∧
      Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (delaySamplingMap (p := 5) erratum1Obs Φ 1) 0).toLinearMap) =
        1 := by
  intro hv_lip Φ
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have hobs : erratum1Obs = π₀ := rfl
  have hμ_diff : DifferentiableAt ℝ erratum1Obs 0 := by rw [hobs]; exact π₀.differentiableAt
  have hfix : ∀ t, Φ t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hv_lip 0).mpr (map_zero _)
  have hΦ_diff : ∀ j : Fin 5, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * 1)) 0 := by
    intro j
    have hΦ2 : ContDiff ℝ ((1 : ℕ) + 1) (Φ (((j : ℕ) : ℝ) * 1)) :=
      TauCeti.contDiff_flowOfLipschitz_apply 1 erratum1Matrix.mulVecLin hv_lip
        erratum1Matrix.mulVecLin.toContinuousLinearMap.contDiff _
    have hΦ1 : ContDiff ℝ 1 (Φ (((j : ℕ) : ℝ) * 1)) :=
      hΦ2.of_le (by decide)
    exact hΦ1.differentiable one_ne_zero 0
  have hΦ_var : ∀ j : Fin 5, fderiv ℝ (Φ (((j : ℕ) : ℝ) * 1)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * 1) • erratum1Matrix.mulVecLin.toContinuousLinearMap) :=
    fun j ↦ fderiv_flowOfLipschitz_zero_eq_exp hv_lip
      erratum1Matrix.mulVecLin.toContinuousLinearMap.contDiff (map_zero _)
      erratum1Matrix.mulVecLin.toContinuousLinearMap.hasFDerivAt _
  let L := (fderiv ℝ (delaySamplingMap (p := 5) erratum1Obs Φ 1) 0).toLinearMap
  have hL0 : complexifyLin L (erratum1Eig 0) = (delayVandermonde 5 erratum1Lam 1).col 0 := by
    ext j
    rw [complexifyLin_fderiv_delaySamplingMap_eigenvector hμ_diff hfix hΦ_diff hΦ_var
      (erratum1_eigenvector 0) j]
    have hc0 : complexifyFunctional (fderiv ℝ erratum1Obs 0).toLinearMap (erratum1Eig 0) = 1 := by
      rw [hobs, π₀.fderiv, complexifyFunctional_apply]
      simp [π₀, erratum1Eig_apply]
    rw [hc0, one_mul, Matrix.col_apply, delayVandermonde_apply_eq_exp]
    congr 1
    push_cast
    ring
  have hL1 : complexifyLin L (erratum1Eig 1) = (delayVandermonde 5 erratum1Lam 1).col 1 := by
    ext j
    rw [complexifyLin_fderiv_delaySamplingMap_eigenvector hμ_diff hfix hΦ_diff hΦ_var
      (erratum1_eigenvector 1) j]
    have hc1 : complexifyFunctional (fderiv ℝ erratum1Obs 0).toLinearMap (erratum1Eig 1) = 1 := by
      rw [hobs, π₀.fderiv, complexifyFunctional_apply]
      simp [π₀, erratum1Eig_apply]
    rw [hc1, one_mul, Matrix.col_apply, delayVandermonde_apply_eq_exp]
    congr 1
    push_cast
    ring
  have hker_e2 : L ![0, 1] = 0 := by
    apply realToComplex_injective 5
    rw [map_zero, ← complexifyLin_realToComplex]
    have hv_eq : (2 * Complex.I) • realToComplex 2 ![0, 1] = erratum1Eig 0 - erratum1Eig 1 := by
      ext i
      fin_cases i
      · simp [erratum1Eig_apply]
      · simp [erratum1Eig_apply]
        ring
    have hsmul : (2 * Complex.I) • complexifyLin L (realToComplex 2 ![0, 1]) = 0 := by
      rw [← map_smul, hv_eq, map_sub, hL0, hL1, erratum1_vandermonde_col_eq_and_rank.1, sub_self]
    exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  have hnot_inj :
      ¬ Function.Injective (fderiv ℝ (delaySamplingMap (p := 5) erratum1Obs Φ 1) 0) := by
    intro hinj
    have h01 : (![0, 1] : Fin 2 → ℝ) = 0 := hinj (hker_e2.trans (map_zero L).symm)
    have h1 := congrFun h01 1
    simp at h1
  refine ⟨hnot_inj, ?_⟩
  have hne0 : L ![1, 0] ≠ 0 := by
    intro h0
    have hcpx := congrArg (realToComplex 5) h0
    rw [map_zero, ← complexifyLin_realToComplex] at hcpx
    have hu_eq : (2 : ℂ) • realToComplex 2 ![1, 0] = erratum1Eig 0 + erratum1Eig 1 := by
      ext i
      fin_cases i
      · simp [erratum1Eig_apply]
        ring
      · simp [erratum1Eig_apply]
    have hsum : (2 : ℂ) • complexifyLin L (realToComplex 2 ![1, 0]) =
        (2 : ℂ) • (delayVandermonde 5 erratum1Lam 1).col 0 := by
      rw [← map_smul, hu_eq, map_add, hL0, hL1, erratum1_vandermonde_col_eq_and_rank.1, two_smul]
    rw [hcpx, smul_zero] at hsum
    have hcol0 := congrFun hsum 0
    simp [Matrix.col_apply, delayVandermonde_apply] at hcol0
  set r : ℕ := Module.finrank ℝ (LinearMap.range L)
  set k : ℕ := Module.finrank ℝ (LinearMap.ker L)
  have hpos : 1 ≤ r := by
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hne0 ?_)
    have hbot : LinearMap.range L = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hmem : L ![1, 0] ∈ LinearMap.range L := ⟨![1, 0], rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hker_pos : 1 ≤ k := by
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    have hbot : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  have hsum_rk : r + k = 2 := by
    have hrk : r + k = Module.finrank ℝ (Fin 2 → ℝ) :=
      LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    exact hrk.trans hdom
  change r = 1
  omega

/-! #### Erratum 2: Eq. (17) block-column indexing vs. Khatri–Rao product -/

/-- Literal block-column stacking written in Eq. (17), stacking
`V * Matrix.diagonal (Ehat.col l)` instead of `V * Matrix.diagonal (Ehat.row l)`. -/
noncomputable def eq17WrongBlockStack {p d : ℕ} (Ehat : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix (Fin p) (Fin d) ℂ) : Matrix (Fin d × Fin p) (Fin d) ℂ :=
  Matrix.of fun lj k ↦ (V * Matrix.diagonal (Ehat.col lj.1)) lj.2 k

/-- Entrywise evaluation of `eq17WrongBlockStack`. -/
@[simp, grind =]
lemma eq17WrongBlockStack_apply {p d : ℕ} (Ehat : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix (Fin p) (Fin d) ℂ) (l : Fin d) (j : Fin p) (k : Fin d) :
    eq17WrongBlockStack Ehat V (l, j) k = (V * Matrix.diagonal (Ehat.col l)) j k := by
  rfl

/-- Concrete `2 × 2` mode-shape matrix `Ehat = !![1, 0; 1, 1]` for Erratum 2. -/
noncomputable def erratum2Ehat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Entrywise evaluation of `erratum2Ehat`. -/
@[simp, grind =]
lemma erratum2Ehat_apply (l k : Fin 2) :
    erratum2Ehat l k = (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℂ) l k := by
  rfl

/-- Concrete `2`-mode eigenvalue vector `![0, Complex.log 2]` for Erratum 2. -/
noncomputable def erratum2Lam : Fin 2 → ℂ :=
  ![0, Complex.log 2]

/-- Componentwise evaluation of `erratum2Lam`. -/
@[simp, grind =]
lemma erratum2Lam_apply (k : Fin 2) :
    erratum2Lam k = (![0, Complex.log 2] : Fin 2 → ℂ) k := by
  rfl

/-- Concrete `2 × 2` delay Vandermonde matrix `delayVandermonde 2 erratum2Lam 1`. -/
noncomputable def erratum2V : Matrix (Fin 2) (Fin 2) ℂ :=
  delayVandermonde 2 erratum2Lam 1

/-- Exact entries of `erratum2V`. -/
lemma erratum2V_apply (j k : Fin 2) :
    erratum2V j k = (![![(1 : ℂ), 1], ![1, 2]] : Fin 2 → Fin 2 → ℂ) j k := by
  have hexp : Complex.exp (Complex.log (2 : ℂ)) = 2 := Complex.exp_log (by norm_num)
  fin_cases j <;> fin_cases k <;>
    simp [erratum2V, delayVandermonde_apply, erratum2Lam_apply, hexp]

/-- Eq. (17) block-column indexing produces a strictly different column space from the true
Khatri–Rao product `khatriRao erratum2Ehat erratum2V`: the vector `![1, 1, 0, 0]` lies in the
range of Eq. (17) but not in `LinearMap.range (khatriRao erratum2Ehat erratum2V).mulVecLin`. -/
theorem erratum2_eq17_range_ne_khatriRao :
    LinearMap.range (eq17WrongBlockStack erratum2Ehat erratum2V).mulVecLin ≠
      LinearMap.range (khatriRao erratum2Ehat erratum2V).mulVecLin := by
  let w : Fin 2 × Fin 2 → ℂ := fun lj ↦ if lj.1 = 0 then 1 else 0
  have hw_eq17 : w ∈ LinearMap.range (eq17WrongBlockStack erratum2Ehat erratum2V).mulVecLin := by
    refine ⟨![1, 0], ?_⟩
    ext ⟨l, j⟩
    fin_cases l <;> fin_cases j <;>
      simp [w, eq17WrongBlockStack_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_diagonal, Matrix.col_apply, erratum2Ehat_apply, erratum2V_apply]
  have hw_not_kr : w ∉ LinearMap.range (khatriRao erratum2Ehat erratum2V).mulVecLin := by
    rintro ⟨z, hz⟩
    have h00 := congrFun hz (0, 0)
    have h10 := congrFun hz (1, 0)
    have h11 := congrFun hz (1, 1)
    have h1_ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [w, h1_ne, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      khatriRao_apply, erratum2Ehat_apply, erratum2V_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, mul_one] at h00 h10 h11
    have hcontra : (0 : ℂ) = 1 := by linear_combination h00 - 2 * h10 + h11
    exact zero_ne_one hcontra
  intro heq
  rw [heq] at hw_eq17
  exact hw_not_kr hw_eq17

/-! #### Erratum 3: Eq. (19) transpose `Vᵀ V` vs. Hermitian conjugate transpose `Vᴴ V` -/

/-- Purely imaginary conjugate eigenvalue pair `± i π/2` for Erratum 3. -/
noncomputable def erratum3Lam : Fin 2 → ℂ :=
  ![Complex.I * (Real.pi / 2), -Complex.I * (Real.pi / 2)]

/-- Componentwise evaluation of `erratum3Lam`. -/
@[simp, grind =]
lemma erratum3Lam_apply (k : Fin 2) :
    erratum3Lam k = (![Complex.I * (Real.pi / 2), -Complex.I * (Real.pi / 2)] : Fin 2 → ℂ) k := by
  rfl

private lemma erratum3V_apply (j k : Fin 2) :
    delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) j k =
      (![![(1 : ℂ), 1], ![Complex.I, -Complex.I]] : Fin 2 → Fin 2 → ℂ) j k := by
  have hexp0 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have heq : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have heq : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    simp
  fin_cases j <;> fin_cases k
  · simp [delayVandermonde_apply]
  · simp [delayVandermonde_apply]
  · simpa [delayVandermonde_apply, erratum3Lam_apply] using hexp0
  · simpa [delayVandermonde_apply, erratum3Lam_apply] using hexp1

/-- For `lam = ![i π/2, -i π/2]`, `τ = 1`, `p = 2`, the column-normalized delay Vandermonde
matrix `V_norm` is unitary (`V_normᴴ * V_norm = 1`, `delayOrthogonalityCost 2 erratum3Lam 1 1 = 0`),
whereas the ordinary transpose product `V_normᵀ * V_norm` equals `!![0, 1; 1, 0] ≠ 1`. -/
theorem erratum3_transpose_gram_ne_one :
    let V_norm := normalizeMatrixCols (delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)))
    delayOrthogonalityCost 2 erratum3Lam 1 1 = 0 ∧
      V_normᴴ * V_norm = 1 ∧
      V_normᵀ * V_norm = Matrix.of ![![0, 1], ![1, 0]] ∧
      V_normᵀ * V_norm ≠ 1 := by
  intro V_norm
  have hV_mat :
      delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) =
        Matrix.of ![![(1 : ℂ), 1], ![Complex.I, -Complex.I]] :=
    Matrix.ext erratum3V_apply
  have hcost : delayOrthogonalityCost 2 erratum3Lam 1 1 = 0 := by
    rw [delayOrthogonalityCost_eq_zero_iff_vandermonde_orthogonal (by decide), hV_mat]
    intro k l hkl
    fin_cases k <;> fin_cases l
    · exact False.elim (hkl rfl)
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
    · exact False.elim (hkl rfl)
  have hunit : V_normᴴ * V_norm = 1 :=
    (delayOrthogonalityCost_eq_zero_iff 2 erratum3Lam 1 1).mp hcost
  have hnrm : ∀ k : Fin 2,
      Real.sqrt (∑ i : Fin 2, ‖delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) i k‖ ^ 2) =
        Real.sqrt 2 := by
    intro k
    rw [hV_mat]
    congr 1
    fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, hsqrt_sq]
    norm_num
  have htrans : V_normᵀ * V_norm = Matrix.of ![![0, 1], ![1, 0]] := by
    ext a b
    have hmul_ab :
        (V_normᵀ * V_norm) a b =
          (delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) 0 a / (Real.sqrt 2 : ℂ)) *
            (delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) 0 b / (Real.sqrt 2 : ℂ)) +
          (delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) 1 a / (Real.sqrt 2 : ℂ)) *
            (delayVandermonde 2 erratum3Lam ((1 : ℕ) * (1 : ℝ)) 1 b / (Real.sqrt 2 : ℂ)) := by
      dsimp only [V_norm]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, normalizeMatrixCols_apply,
        hnrm, hsqrt_ne, ↓reduceIte]
      rw [Fin.sum_univ_two]
    rw [hmul_ab, hV_mat]
    fin_cases a <;> fin_cases b
    · simp only [Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        div_eq_mul_inv]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, div_eq_mul_inv]
      ring_nf
      rw [Complex.I_sq]
      ring_nf
      rw [hinv]
      norm_num
    · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, div_eq_mul_inv]
      ring_nf
      rw [Complex.I_sq]
      ring_nf
      rw [hinv]
      norm_num
    · simp only [Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        div_eq_mul_inv]
      ring_nf
      rw [Complex.I_sq]
      ring
  have hne : V_normᵀ * V_norm ≠ 1 := by
    intro h1
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (htrans.symm.trans h1)
    simp at h00
  exact ⟨hcost, hunit, htrans, hne⟩

end ErrataCounterexamples

end Papers.arxiv_2301_04560

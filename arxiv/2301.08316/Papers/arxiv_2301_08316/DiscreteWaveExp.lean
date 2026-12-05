module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.NormsAndCarriers
public import TauCeti.Analysis.Normed.Operator.Exponential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete First-Order Wave Matrix Exponential, Stability, and Duhamel Identities

First-order discrete wave system matrix $\tilde{L}_N$, constant-coefficient Fourier propagator
matrix exponential, exact discrete $C_N$-isometry for the free propagator, exponential
$C_N$-norm growth bound for constant-$p$ inhomogeneous systems, and 1-term and 2-term discrete
Duhamel identities linking $\exp(t \tilde{L}_N)$ and $\exp(t \tilde{L}_{N,0})$.

## Main declarations

* `discWaveSystem`, `freeDiscWaveSystem`, `fluctDiscWaveSystem`, `discWaveSystem_eq_add_fluct`:
  block first-order discrete wave matrices and decomposition into free plus fluctuation parts.
* `freeFourierMatrix`, `hasDerivAt_exp_smul_matrix_mulVec`, `exp_smul_freeDiscWaveSystem`,
  `cDiscNorm_exp_freeDiscWaveSystem`, `cDiscNorm_exp_discWaveSystem_le`: explicit Fourier block
  matrix exponential, time derivative, exact $C_N$-isometry for the free system, and exponential
  $C_N$-norm growth bound.
* `exp_smul_discWaveSystem_duhamel1`, `exp_smul_discWaveSystem_duhamel1_mulVec`,
  `exp_smul_discWaveSystem_duhamel2`, `exp_smul_discWaveSystem_duhamel2_mulVec`: 1-term and
  2-term Duhamel matrix and vector identities linking $\exp(t \tilde{L}_N)$ and
  $\exp(t \tilde{L}_{N,0})$.

## Source correspondence

Corresponds to Sections 2.2 and 3.2 (`eqpdesysall`, `P`, `thmconv`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* Positive definiteness of $C_N$ and non-vanishing eigenvalues $l_{2,\omega} > 0$ require strictly
  positive mean potential $0 < \bar{q}$ in addition to $q \ge 0$.
-/

public section

noncomputable section

open Complex Matrix Real MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosDiscreteWave : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Private Scalar KSS Propagator and Banach-Space CLM Duhamel Helpers -/

section PrivateHelpers

private lemma hasDerivAt_kssFun11' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun11 s lam) (kssFun21 t lam) t := by
  rw [show (fun s ↦ kssFun11 s lam) = fun s ↦ Real.cos (Real.sqrt lam * s) from
      funext fun _ ↦ kssFun11_of_nonneg hlam, kssFun21_of_nonneg hlam]
  exact ((Real.hasDerivAt_cos (Real.sqrt lam * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam))).congr_deriv (by ring)

private lemma hasDerivAt_kssFun12' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun12 s lam) (kssFun11 t lam) t := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simpa only [show (fun s ↦ kssFun12 s 0) = id from funext kssFun12_zero, kssFun11_zero]
      using hasDerivAt_id t
  · rw [show (fun s ↦ kssFun12 s lam) = fun s ↦ Real.sin (Real.sqrt lam * s) / Real.sqrt lam
        from funext fun _ ↦ kssFun12_of_pos hpos, kssFun11_of_nonneg hlam]
    exact (((Real.hasDerivAt_sin (Real.sqrt lam * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam))).div_const
      (Real.sqrt lam)).congr_deriv (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hpos).ne')

private lemma hasDerivAt_kssFun21' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun21 s lam) (-lam * kssFun11 t lam) t := by
  simpa only [kssFun21_def] using (hasDerivAt_kssFun12' hlam t).const_mul (-lam)

private lemma hasDerivAt_kssFun22' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun22 s lam) (kssFun21 t lam) t := by
  simpa only [kssFun22_def] using hasDerivAt_kssFun11' hlam t

private lemma clm_integral_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    L (∫ s in a..b, f s) = ∫ s in a..b, L (f s) :=
  ((L.restrictScalars ℝ).intervalIntegral_comp_comm hf).symm

private lemma continuous_clm_exp_mul_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L A M B R : E →L[ℂ] E) (t : ℝ) :
    Continuous fun s : ℝ ↦
      L * NormedSpace.exp ((t - s) • A) * M * NormedSpace.exp (s • B) * R :=
  (((continuous_const.mul ((differentiable_exp_smul_const ℝ A).continuous.comp
    (continuous_const.sub continuous_id))).mul continuous_const).mul
    (differentiable_exp_smul_const ℝ B).continuous).mul continuous_const

private lemma clm_exp_smul_add_duhamel1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A₀ B : E →L[ℂ] E) (dt : ℝ) :
    NormedSpace.exp (dt • (A₀ + B)) = NormedSpace.exp (dt • A₀) +
      ∫ s in (0 : ℝ)..dt,
        NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • (A₀ + B)) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let φ : ℝ → E →L[ℂ] E := fun s ↦
    NormedSpace.exp ((dt - s) • A₀) * NormedSpace.exp (s • (A₀ + B))
  let φ' : ℝ → E →L[ℂ] E := fun s ↦
    NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • (A₀ + B))
  have hderiv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ NormedSpace.exp ((dt - u) • A₀))
        (-(NormedSpace.exp ((dt - s) • A₀) * A₀)) s :=
      ((hasDerivAt_exp_smul_const A₀ (dt - s)).scomp s
        ((hasDerivAt_id s).const_sub dt)).congr_deriv (by simp)
    exact (h1.mul (hasDerivAt_exp_smul_const' (A₀ + B) s)).congr_deriv (by
      simp only [φ', neg_mul, mul_add, add_mul, mul_assoc]; abel)
  have hint_int : IntervalIntegrable φ' volume 0 dt := by
    simpa [φ'] using
      (continuous_clm_exp_mul_exp 1 A₀ B (A₀ + B) 1 dt).intervalIntegrable 0 dt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint_int
  have hφ : φ dt - φ 0 = NormedSpace.exp (dt • (A₀ + B)) - NormedSpace.exp (dt • A₀) := by
    simp [φ]
  rw [hφ] at hint
  exact (eq_add_of_sub_eq hint.symm).trans (add_comm _ _)

private lemma clm_duhamel2_integrand_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A₀ B : E →L[ℂ] E) (dt s : ℝ) :
    NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • (A₀ + B)) =
      NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • A₀) +
        NormedSpace.exp ((dt - s) • A₀) * ∫ u in (0 : ℝ)..s,
          (B * NormedSpace.exp ((s - u) • A₀) * B) * NormedSpace.exp (u • (A₀ + B)) := by
  let L₁ := ContinuousLinearMap.compL ℂ E E E (NormedSpace.exp ((dt - s) • A₀) * B)
  let L₀ := ContinuousLinearMap.compL ℂ E E E (NormedSpace.exp ((dt - s) • A₀))
  have hs := congrArg L₁ (clm_exp_smul_add_duhamel1 A₀ B s)
  have hints : IntervalIntegrable (fun u : ℝ ↦
      NormedSpace.exp ((s - u) • A₀) * B * NormedSpace.exp (u • (A₀ + B))) volume 0 s := by
    simpa using (continuous_clm_exp_mul_exp 1 A₀ B (A₀ + B) 1 s).intervalIntegrable 0 s
  have hintu : IntervalIntegrable (fun u : ℝ ↦
      (B * NormedSpace.exp ((s - u) • A₀) * B) * NormedSpace.exp (u • (A₀ + B))) volume 0 s := by
    simpa [mul_assoc] using
      (continuous_clm_exp_mul_exp B A₀ B (A₀ + B) 1 s).intervalIntegrable 0 s
  rw [map_add, clm_integral_comp L₁ hints] at hs
  have hL₀ := clm_integral_comp L₀ hintu
  simp only [L₁, L₀, ContinuousLinearMap.compL_apply, ← ContinuousLinearMap.mul_def,
    mul_assoc] at hs hL₀
  simpa only [mul_assoc, ← hL₀] using hs

private lemma clm_duhamel2_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A₀ B : E →L[ℂ] E) (dt : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀) * ∫ u in (0 : ℝ)..s,
      (B * NormedSpace.exp ((s - u) • A₀) * B) * NormedSpace.exp (u • (A₀ + B))) volume 0 dt := by
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀) * ∫ u in (0 : ℝ)..s,
        (B * NormedSpace.exp ((s - u) • A₀) * B) * NormedSpace.exp (u • (A₀ + B))) =
      fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • (A₀ + B)) -
        NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • A₀) :=
    funext fun s ↦ by rw [clm_duhamel2_integrand_eq, add_sub_cancel_left]
  have i1 : IntervalIntegrable (fun s : ℝ ↦
      NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • (A₀ + B))) volume 0 dt := by
    simpa using (continuous_clm_exp_mul_exp 1 A₀ B (A₀ + B) 1 dt).intervalIntegrable 0 dt
  have i2 : IntervalIntegrable (fun s : ℝ ↦
      NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • A₀)) volume 0 dt := by
    simpa using (continuous_clm_exp_mul_exp 1 A₀ B A₀ 1 dt).intervalIntegrable 0 dt
  rw [heq]; exact i1.sub i2

private lemma clm_exp_smul_add_duhamel2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A₀ B : E →L[ℂ] E) (dt : ℝ) :
    NormedSpace.exp (dt • (A₀ + B)) = NormedSpace.exp (dt • A₀) +
      (∫ s in (0 : ℝ)..dt, NormedSpace.exp ((dt - s) • A₀) * B * NormedSpace.exp (s • A₀)) +
      ∫ s in (0 : ℝ)..dt, NormedSpace.exp ((dt - s) • A₀) * ∫ u in (0 : ℝ)..s,
        (B * NormedSpace.exp ((s - u) • A₀) * B) * NormedSpace.exp (u • (A₀ + B)) := by
  rw [clm_exp_smul_add_duhamel1 A₀ B dt, add_assoc]; congr 1
  simp_rw [clm_duhamel2_integrand_eq A₀ B dt]
  exact intervalIntegral.integral_add
    (by simpa using (continuous_clm_exp_mul_exp 1 A₀ B A₀ 1 dt).intervalIntegrable 0 dt)
    (clm_duhamel2_intervalIntegrable A₀ B dt)

end PrivateHelpers

/-! ### 1. Discrete First-Order Wave Matrix, Exponential, and Duhamel Identities -/

section DiscreteWaveSemigroup

/-- First-order discrete wave system matrix
$\tilde{L}_N = \begin{bmatrix} 0 & I_N \\ -L_N & 0 \end{bmatrix}$. -/
def discWaveSystem (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
      (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks 0 1 (-discWaveOp p q M) 0

lemma discWaveSystem_def (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveSystem p q M = Matrix.fromBlocks 0 1 (-discWaveOp p q M) 0 := by rfl

/-- Constant-coefficient first-order discrete wave system matrix
$\tilde{L}_{N,0} = \begin{bmatrix} 0 & I_N \\ -C_N & 0 \end{bmatrix}$. -/
def freeDiscWaveSystem (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
      (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks 0 1 (-constWaveOp pbar qbar M) 0

lemma freeDiscWaveSystem_def (pbar qbar : ℝ) (M : ℕ) :
    freeDiscWaveSystem pbar qbar M = Matrix.fromBlocks 0 1 (-constWaveOp pbar qbar M) 0 := by rfl

/-- Fluctuation perturbation matrix
$\tilde{B}_N = \begin{bmatrix} 0 & 0 \\ -\tilde{Q}_N & 0 \end{bmatrix}$. -/
def fluctDiscWaveSystem (q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
      (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks 0 0 (-diagGridMatrix (fluctPart q) M) 0

lemma fluctDiscWaveSystem_def (q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    fluctDiscWaveSystem q M = Matrix.fromBlocks 0 0 (-diagGridMatrix (fluctPart q) M) 0 := by rfl

private lemma diagonal_const_eq_smul {n : Type*} [DecidableEq n] (c : ℂ) :
    diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma fourierDiag_mul_fourierDiag {M : ℕ} [NeZero M] (d₁ d₂ : Fin (gridSize M) → ℂ) :
    ((dftModeMatrix M)ᴴ * diagonal d₁ * dftModeMatrix M) *
        ((dftModeMatrix M)ᴴ * diagonal d₂ * dftModeMatrix M) =
      (dftModeMatrix M)ᴴ * diagonal (fun i ↦ d₁ i * d₂ i) * dftModeMatrix M := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (dftModeMatrix M), dftModeMatrix_mul_conjTranspose, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d₁), diagonal_mul_diagonal]

private lemma discWaveOp_constP_eq_add_fluct (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveOp (fun _ ↦ pbar) q M =
      constWaveOp pbar (meanCoeff q) M + diagGridMatrix (fluctPart q) M := by
  by_cases hM : M = 0
  · subst hM; ext i j; exact i.elim0
  · have : NeZero M := ⟨hM⟩
    have hP : diagGridMatrix (fun _ ↦ pbar) M = (pbar : ℂ) • (1 : Matrix _ _ ℂ) := by
      rw [diagGridMatrix_def]; exact diagonal_const_eq_smul _
    have hD2 : (derivMatrix M)ᴴ * diagGridMatrix (fun _ ↦ pbar) M * derivMatrix M =
        (dftModeMatrix M)ᴴ * diagonal (fun i ↦ ((pbar * (waveFreq M i : ℝ) ^ 2 : ℝ) : ℂ)) *
          dftModeMatrix M := by
      rw [derivMatrix_conjTranspose, Matrix.neg_mul, hP, Matrix.mul_smul, Matrix.mul_one,
        Matrix.neg_mul, Matrix.smul_mul, derivMatrix_def, fourierDiag_mul_fourierDiag,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        rw [show Complex.I * (waveFreq M i : ℂ) * (Complex.I * (waveFreq M i : ℂ)) =
            -((waveFreq M i : ℂ) ^ 2) by rw [mul_mul_mul_comm, Complex.I_mul_I]; ring]
        push_cast; ring
      · simp [hij]
    have hQ : diagGridMatrix q M =
        (dftModeMatrix M)ᴴ * diagonal (fun _ ↦ (meanCoeff q : ℂ)) * dftModeMatrix M +
          diagGridMatrix (fluctPart q) M := by
      have hc : (dftModeMatrix M)ᴴ * diagonal (fun _ ↦ (meanCoeff q : ℂ)) * dftModeMatrix M =
          diagonal (fun _ ↦ (meanCoeff q : ℂ)) := by
        rw [diagonal_const_eq_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          dftModeMatrix_conjTranspose_mul_self]
      rw [hc, diagGridMatrix_def, diagGridMatrix_def]
      ext i j; by_cases hij : i = j <;> simp [hij, fluctPart_apply]
    rw [discWaveOp_def, hD2, hQ, ← add_assoc, ← Matrix.add_mul, ← Matrix.mul_add,
      constWaveOp_def, constWaveDiag_def]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, kssNode_def]

/-- Constant-$p$ decomposition
$\tilde{L}_N = \tilde{L}_{N,0} + \tilde{B}_N$ for `discWaveSystem`. -/
lemma discWaveSystem_eq_add_fluct (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveSystem (fun _ ↦ pbar) q M =
      freeDiscWaveSystem pbar (meanCoeff q) M + fluctDiscWaveSystem q M := by
  rw [discWaveSystem_def, freeDiscWaveSystem_def, fluctDiscWaveSystem_def,
    Matrix.fromBlocks_add, discWaveOp_constP_eq_add_fluct]
  simp only [add_zero, zero_add, neg_add_rev, add_comm]

/-- Explicit Fourier-diagonal propagator matrix $\exp(t \tilde{L}_{N,0})$ with block multipliers
`kssFun11..22` at $l_{2,\omega_i} = \bar{p}\omega_i^2 + \bar{q}$. -/
def freeFourierMatrix (pbar qbar : ℝ) (M : ℕ) (t : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
      (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks
    ((dftModeMatrix M)ᴴ *
      diagonal (fun i ↦ (kssFun11 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M)
    ((dftModeMatrix M)ᴴ *
      diagonal (fun i ↦ (kssFun12 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M)
    ((dftModeMatrix M)ᴴ *
      diagonal (fun i ↦ (kssFun21 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M)
    ((dftModeMatrix M)ᴴ *
      diagonal (fun i ↦ (kssFun22 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M)

lemma freeFourierMatrix_def (pbar qbar : ℝ) (M : ℕ) (t : ℝ) :
    freeFourierMatrix pbar qbar M t = Matrix.fromBlocks
      ((dftModeMatrix M)ᴴ *
        diagonal (fun i ↦ (kssFun11 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
        dftModeMatrix M)
      ((dftModeMatrix M)ᴴ *
        diagonal (fun i ↦ (kssFun12 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
        dftModeMatrix M)
      ((dftModeMatrix M)ᴴ *
        diagonal (fun i ↦ (kssFun21 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
        dftModeMatrix M)
      ((dftModeMatrix M)ᴴ *
        diagonal (fun i ↦ (kssFun22 t (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
        dftModeMatrix M) := by rfl

private lemma toEuclideanCLM_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    .restrictScalars ℚ ℂ _
  have hsmul : (t : ℂ) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A =
      t • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [NormedSpace.map_exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
    Matrix.continuous_toEuclideanCLM, map_smul, hsmul]

private lemma toEuclideanCLM_exp_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (a b : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (((a : ℂ) - (b : ℂ)) • A)) =
      NormedSpace.exp ((a - b) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  rw [← Complex.ofReal_sub, toEuclideanCLM_exp_smul]

private lemma toEuclideanCLM_hasDerivAt_of_entrywise {n : Type*} [Fintype n] [DecidableEq n]
    {F F' : ℝ → Matrix n n ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (F s))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (F' t)) t := by
  let E : n → n → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := fun i j ↦
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0)
  have hexp : ∀ M : Matrix n n ℂ,
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M = ∑ i, ∑ j, M i j • E i j := fun M ↦ by
    have hM : M = ∑ i, ∑ j,
        M i j • Matrix.of (fun a b ↦ if a = i ∧ b = j then (1 : ℂ) else 0) := by
      ext a b; simp [Matrix.sum_apply, ite_and]
    conv_lhs => rw [hM]; simp only [map_sum, map_smul, E]
  have hsum : HasDerivAt (fun s ↦ ∑ i, ∑ j, F s i j • E i j) (∑ i, ∑ j, F' t i j • E i j) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((ContinuousLinearMap.toSpanSingleton ℂ (E i j)).restrictScalars
        ℝ).hasFDerivAt.comp_hasDerivAt t (hF i j)
  rw [← hexp (F' t)] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hexp (F s))

/-- Time derivative of `t ↦ exp ((t : ℂ) • A) *ᵥ v` in `EuclideanSpace ℂ n`. -/
lemma hasDerivAt_exp_smul_matrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • A) *ᵥ v.ofLp))
      (WithLp.toLp 2 (A *ᵥ (NormedSpace.exp ((t : ℂ) • A) *ᵥ v.ofLp))) t := by
  let Aop := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aop) v)
      (Aop (NormedSpace.exp (t • Aop) v)) t := by
    have ha := ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) v).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Aop t)
    exact ha.congr_deriv (by simp [ContinuousLinearMap.mul_def])
  have heq : ∀ s : ℝ, WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • A) *ᵥ v.ofLp) =
      NormedSpace.exp (s • Aop) v := fun s ↦ by rw [← toEuclideanCLM_exp_smul]; rfl
  simp_rw [heq]; convert h1 using 1
  rw [← toEuclideanCLM_exp_smul]; apply WithLp.ofLp_injective 2
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

private lemma eq_exp_smul_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {F : ℝ → Matrix n n ℂ} (hF0 : F 0 = 1)
    (hF : ∀ t i j, HasDerivAt (fun s ↦ F s i j) ((A * F t) i j) t) (t : ℝ) :
    F t = NormedSpace.exp ((t : ℂ) • A) := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    .restrictScalars ℚ ℂ _
  let Aop := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let E : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    fun s ↦ NormedSpace.exp ((-s) • Aop)
  let G : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    fun s ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (F s)
  have hE : ∀ s, HasDerivAt E (-(E s * Aop)) s := fun s ↦
    ((hasDerivAt_exp_smul_const Aop (-s)).scomp s (hasDerivAt_neg s)).congr_deriv
      (by rw [neg_one_smul])
  have hG : ∀ s, HasDerivAt G (Aop * G s) s := fun s ↦ by
    have h1 := toEuclideanCLM_hasDerivAt_of_entrywise (F := F) (F' := fun u ↦ A * F u) (hF s)
    rwa [map_mul] at h1
  have hprod : ∀ s, HasDerivAt (fun u ↦ E u * G u) 0 s := fun s ↦
    ((hE s).mul (hG s)).congr_deriv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt)
    (fun s ↦ (hprod s).deriv) t 0
  have hz : (0 : ℝ) • Aop = 0 := zero_smul ℝ Aop
  have h0 : E 0 * G 0 = 1 := by
    simp [E, G, hF0, hz, NormedSpace.exp_zero]
  rw [h0] at hconst
  have hmul := congr_arg (NormedSpace.exp (t • Aop) * ·) hconst
  have hinv : NormedSpace.exp (t • Aop) * E t = 1 := by
    have hcoe : ∀ r : ℝ, r • Aop = (r : ℂ) • Aop := fun r ↦
      ContinuousLinearMap.ext fun v ↦ by simp
    change NormedSpace.exp (t • Aop) * NormedSpace.exp ((-t) • Aop) = 1
    rw [hcoe t, hcoe (-t), ContinuousLinearMap.mul_def, ← ContinuousLinearMap.exp_add_smul,
      ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_smul,
      NormedSpace.exp_zero, ContinuousLinearMap.one_def]
  rw [← mul_assoc, hinv, one_mul, mul_one, ← toEuclideanCLM_exp_smul] at hmul
  exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective hmul

/-- Explicit Fourier block representation of $\exp(t \tilde{L}_{N,0})$ via `freeFourierMatrix`. -/
lemma exp_smul_freeDiscWaveSystem {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • freeDiscWaveSystem pbar qbar M) =
      freeFourierMatrix pbar qbar M t := by
  by_cases hM : M = 0
  · subst hM; ext i j; rcases i with i | i <;> exact i.elim0
  · have : NeZero M := ⟨hM⟩
    refine (eq_exp_smul_of_hasDerivAt (A := freeDiscWaveSystem pbar qbar M) ?_ ?_ t).symm
    · rw [freeFourierMatrix_def]
      have hd : ∀ (f : Fin (gridSize M) → ℝ) (c : ℂ), (∀ i, (f i : ℂ) = c) →
          diagonal (fun i ↦ (f i : ℂ)) = c • 1 := fun f c hc ↦ by
        rw [← diagonal_const_eq_smul c]; congr 1; exact funext hc
      rw [hd _ 1 fun i ↦ by simp [(kssNode_pos hp hq _).le],
        hd _ 0 fun i ↦ by simp [(kssNode_pos hp hq _).le],
        hd _ 0 fun i ↦ by simp [kssFun21_def, (kssNode_pos hp hq _).le],
        hd _ 1 fun i ↦ by simp [kssFun22_def, (kssNode_pos hp hq _).le]]
      simp [dftModeMatrix_conjTranspose_mul_self, Matrix.fromBlocks_one]
    · intro s r c
      set U := dftModeMatrix M
      set l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar qbar (waveFreq M i)
      have hl : ∀ i, 0 ≤ l i := fun i ↦ (kssNode_pos hp hq _).le
      have hmul : freeDiscWaveSystem pbar qbar M * freeFourierMatrix pbar qbar M s =
          Matrix.fromBlocks
            (Uᴴ * diagonal (fun i ↦ (kssFun21 s (l i) : ℂ)) * U)
            (Uᴴ * diagonal (fun i ↦ (kssFun22 s (l i) : ℂ)) * U)
            (Uᴴ * diagonal (fun i ↦ (-l i * kssFun11 s (l i) : ℂ)) * U)
            (Uᴴ * diagonal (fun i ↦ (-l i * kssFun12 s (l i) : ℂ)) * U) := by
        rw [freeDiscWaveSystem_def, freeFourierMatrix_def, Matrix.fromBlocks_multiply,
          constWaveOp_def, constWaveDiag_def]
        simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero]
        congr 1 <;>
        · rw [Matrix.neg_mul, fourierDiag_mul_fourierDiag, ← Matrix.neg_mul, ← Matrix.mul_neg]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, l]
      have hcd : ∀ (f f' : Fin (gridSize M) → ℝ → ℝ), (∀ i, HasDerivAt (f i) (f' i s) s) →
          ∀ a b, HasDerivAt (fun u ↦ (Uᴴ * diagonal (fun i ↦ (f i u : ℂ)) * U) a b)
            ((Uᴴ * diagonal (fun i ↦ (f' i s : ℂ)) * U) a b) s := fun f f' hf a b ↦ by
        have hform : ∀ d : Fin (gridSize M) → ℂ,
            (Uᴴ * diagonal d * U) a b = ∑ i, (Uᴴ a i * U i b) * d i := fun d ↦ by
          rw [Matrix.mul_assoc, Matrix.mul_apply]; simp only [Matrix.diagonal_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hform]
        exact HasDerivAt.fun_sum fun i _ ↦
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hf i)).const_mul _
      rw [hmul]; rcases r with a | a <;> rcases c with b | b
      · simpa only [freeFourierMatrix_def, Matrix.fromBlocks_apply₁₁] using
          hcd (fun i u ↦ kssFun11 u (l i)) (fun i u ↦ kssFun21 u (l i))
            (fun i ↦ hasDerivAt_kssFun11' (hl i) s) a b
      · simpa only [freeFourierMatrix_def, Matrix.fromBlocks_apply₁₂] using
          hcd (fun i u ↦ kssFun12 u (l i)) (fun i u ↦ kssFun22 u (l i))
            (fun i ↦ by simpa [kssFun22_def] using hasDerivAt_kssFun12' (hl i) s) a b
      · simpa only [freeFourierMatrix_def, Matrix.fromBlocks_apply₂₁, Complex.ofReal_mul,
          Complex.ofReal_neg] using hcd (fun i u ↦ kssFun21 u (l i))
            (fun i u ↦ -l i * kssFun11 u (l i)) (fun i ↦ hasDerivAt_kssFun21' (hl i) s) a b
      · simpa only [freeFourierMatrix_def, Matrix.fromBlocks_apply₂₂, Complex.ofReal_mul,
          Complex.ofReal_neg] using hcd (fun i u ↦ kssFun22 u (l i))
            (fun i u ↦ -l i * kssFun12 u (l i))
            (fun i ↦ by simpa [kssFun21_def] using hasDerivAt_kssFun22' (hl i) s) a b

private lemma exp_skewHermitian_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} (hJ : Jᴴ = -J) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • J) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hJ, smul_neg, ← neg_smul,
    ← Complex.ofReal_neg, ← Matrix.exp_add_of_commute (((-t : ℝ) : ℂ) • J) ((t : ℂ) • J)
      ((Commute.refl J).smul_left _ |>.smul_right _)]
  simp

private lemma blockSqrt_mul_invSqrt {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] :
    blockConstWaveOpSqrt pbar qbar M * blockConstWaveOpInvSqrt pbar qbar M = 1 := by
  rw [blockConstWaveOpSqrt_def, blockConstWaveOpInvSqrt_def, Matrix.fromBlocks_multiply]
  simp [constWaveOpSqrt_mul_invSqrt hp hq M, Matrix.fromBlocks_one]

private lemma blockInvSqrt_mul_sqrt {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] :
    blockConstWaveOpInvSqrt pbar qbar M * blockConstWaveOpSqrt pbar qbar M = 1 := by
  rw [blockConstWaveOpSqrt_def, blockConstWaveOpInvSqrt_def, Matrix.fromBlocks_multiply]
  simp [constWaveOpInvSqrt_mul_sqrt hp hq M, Matrix.fromBlocks_one]

private lemma blockConj_freeDiscWaveSystem_isHerm {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] :
    let J := blockConstWaveOpSqrt pbar qbar M * freeDiscWaveSystem pbar qbar M *
      blockConstWaveOpInvSqrt pbar qbar M
    Jᴴ = -J := by
  have hC : constWaveOp pbar qbar M * constWaveOpInvSqrt pbar qbar M =
      constWaveOpSqrt pbar qbar M := by
    rw [← constWaveOpSqrt_mul_self hp hq M, Matrix.mul_assoc,
      constWaveOpSqrt_mul_invSqrt hp hq M, Matrix.mul_one]
  have hJ : blockConstWaveOpSqrt pbar qbar M * freeDiscWaveSystem pbar qbar M *
      blockConstWaveOpInvSqrt pbar qbar M = Matrix.fromBlocks 0 (constWaveOpSqrt pbar qbar M)
      (-constWaveOpSqrt pbar qbar M) 0 := by
    rw [blockConstWaveOpSqrt_def, freeDiscWaveSystem_def, blockConstWaveOpInvSqrt_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hC]
  dsimp; rw [hJ, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_neg, (constWaveOpSqrt_isHermitian pbar qbar M).eq, Matrix.fromBlocks_neg,
    neg_zero, neg_neg]

private lemma blockConj_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {U Uinv E E' : Matrix n n ℂ} (hU : Uinv * U = 1) (hconj : U * E * Uinv = E')
    (w : EuclideanSpace ℂ n) :
    U.toEuclideanLin (WithLp.toLp 2 (E *ᵥ w.ofLp)) =
      WithLp.toLp 2 (E' *ᵥ (U.toEuclideanLin w).ofLp) := by
  apply WithLp.ofLp_injective 2
  change U *ᵥ (E *ᵥ w.ofLp) = E' *ᵥ (U *ᵥ w.ofLp)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
  calc U * E = U * E * (Uinv * U) := by rw [hU, Matrix.mul_one]
    _ = (U * E * Uinv) * U := by simp only [Matrix.mul_assoc]
    _ = E' * U := by rw [hconj]

/-- Exact discrete $C_N$-isometry of $\exp(t \tilde{L}_{N,0})$. -/
lemma cDiscNorm_exp_freeDiscWaveSystem {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) (t : ℝ) (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNorm pbar qbar M
        (WithLp.toLp 2 (NormedSpace.exp ((t : ℂ) • freeDiscWaveSystem pbar qbar M) *ᵥ w.ofLp)) =
      cDiscNorm pbar qbar M w := by
  by_cases hM : M = 0
  · subst hM; have hw : w = 0 := by ext i; rcases i with i | i <;> exact i.elim0
    subst hw; simp [cDiscNorm_def]
  · have : NeZero M := ⟨hM⟩
    set U := blockConstWaveOpSqrt pbar qbar M
    set Uinv := blockConstWaveOpInvSqrt pbar qbar M
    let u : (Matrix _ _ ℂ)ˣ :=
      ⟨U, Uinv, blockSqrt_mul_invSqrt hp hq M, blockInvSqrt_mul_sqrt hp hq M⟩
    have hconj : U * NormedSpace.exp ((t : ℂ) • freeDiscWaveSystem pbar qbar M) * Uinv =
        NormedSpace.exp ((t : ℂ) • (U * freeDiscWaveSystem pbar qbar M * Uinv)) := by
      simpa [u, Matrix.smul_mul, Matrix.mul_smul] using
        (Matrix.exp_units_conj u ((t : ℂ) • freeDiscWaveSystem pbar qbar M)).symm
    let V := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨_, exp_skewHermitian_mem_unitaryGroup (blockConj_freeDiscWaveSystem_isHerm hp hq M) t⟩
    have hV : WithLp.toLp 2 (NormedSpace.exp ((t : ℂ) •
        (U * freeDiscWaveSystem pbar qbar M * Uinv)) *ᵥ (U.toEuclideanLin w).ofLp) =
        V (U.toEuclideanLin w) := by
      apply WithLp.ofLp_injective 2
      simp only [V, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
    rw [cDiscNorm_def, cDiscNorm_def,
      blockConj_mulVec (blockInvSqrt_mul_sqrt hp hq M) hconj w, hV]
    exact V.norm_map (U.toEuclideanLin w)

private lemma norm_diagGridMatrix_le_sSup {g : AddCircle (2 * π) → ℝ} (hg : Continuous g)
    (M : ℕ) : ‖diagGridMatrix g M‖ ≤ sSup (Set.range fun x ↦ |g x|) := by
  rw [diagGridMatrix_def, Matrix.l2_opNorm_diagonal]
  have hnn : 0 ≤ sSup (Set.range fun x ↦ |g x|) :=
    Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  by_cases hM : M = 0
  · subst hM; rw [pi_norm_le_iff_of_nonneg hnn]; intro i; exact i.elim0
  · have : NeZero M := ⟨hM⟩
    refine (pi_norm_le_iff_of_nonneg hnn).2 fun j ↦ ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact le_csSup (isCompact_range (continuous_abs.comp hg)).bddAbove ⟨gridPoint M j, rfl⟩

private lemma norm_constWaveOpInvSqrt_le {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] : ‖constWaveOpInvSqrt pbar qbar M‖ ≤ (Real.sqrt qbar)⁻¹ := by
  rw [constWaveOpInvSqrt_def]
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨dftModeMatrix M, dftModeMatrix_mem_unitaryGroup M⟩
  have hnorm_U : ‖dftModeMatrix M‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hx : Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) (dftModeMatrix M) x = U x :=
      WithLp.ofLp_injective 2 (by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply])
    rw [hx, U.norm_map, one_mul]
  have hnorm_Uh : ‖(dftModeMatrix M)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hnorm_diag : ‖diagonal (fun i : Fin (gridSize M) ↦
      ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ))‖ ≤ (Real.sqrt qbar)⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    intro i; simp only [Complex.norm_real, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt ?_)
    rw [kssNode_def]; nlinarith [sq_nonneg (waveFreq M i : ℝ)]
  calc ‖(dftModeMatrix M)ᴴ * diagonal _ * dftModeMatrix M‖
      ≤ ‖(dftModeMatrix M)ᴴ‖ * ‖diagonal _‖ * ‖dftModeMatrix M‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * (Real.sqrt qbar)⁻¹ * 1 := by gcongr
    _ = (Real.sqrt qbar)⁻¹ := by ring

private lemma norm_exp_skew_add_pert_le {n : Type*} [Fintype n] [DecidableEq n]
    {J K : Matrix n n ℂ} (hJ : Jᴴ = -J) {R : ℝ} (hK : ‖K‖ ≤ R) (t : ℝ)
    (z : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (NormedSpace.exp ((t : ℂ) • (J + K)) *ᵥ z.ofLp)‖ ≤
      Real.exp (R * |t|) * ‖z‖ := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    .restrictScalars ℚ ℂ _
  suffices hnonneg : ∀ (J' K' : Matrix n n ℂ), J'ᴴ = -J' → ‖K'‖ ≤ R → ∀ s : ℝ, 0 ≤ s →
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((s : ℂ) • (J' + K'))) z‖ ≤
        Real.exp (R * s) * ‖z‖ by
    change ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) _ z‖ ≤ _
    rcases le_total 0 t with ht | ht
    · simpa [abs_of_nonneg ht] using hnonneg J K hJ hK t ht
    · have h := hnonneg (-J) (-K) (by rw [Matrix.conjTranspose_neg, hJ])
        (by rwa [norm_neg]) (-t) (neg_nonneg.mpr ht)
      rw [show ((-t : ℝ) : ℂ) • (-J + -K) = (t : ℂ) • (J + K) by
        push_cast; rw [← neg_add, smul_neg, neg_smul, neg_neg]] at h
      simpa [abs_of_nonpos ht] using h
  intro J' K' hJ' hK' s hs
  let Jop := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) J'
  let Kop := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) K'
  let restrLin : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℝ]
      (EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) :=
    { toFun := fun L ↦ L.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let restr := restrLin.mkContinuous 1 fun L ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ L.le_opNorm x
  let appZ := (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) z).restrictScalars ℝ
  let f : ℝ → EuclideanSpace ℂ n := fun u ↦
    NormedSpace.exp ((-u) • Jop) (NormedSpace.exp (u • (Jop + Kop)) z)
  let f' : ℝ → EuclideanSpace ℂ n := fun u ↦
    NormedSpace.exp ((-u) • Jop) (Kop (NormedSpace.exp (u • (Jop + Kop)) z))
  have hunit : ∀ u y, ‖NormedSpace.exp (u • Jop) y‖ = ‖y‖ := fun u y ↦ by
    let V := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨_, exp_skewHermitian_mem_unitaryGroup hJ' u⟩
    have hV : NormedSpace.exp (u • Jop) y = V y := by
      rw [← toEuclideanCLM_exp_smul]; exact WithLp.ofLp_injective 2 (by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply])
    rw [hV, V.norm_map]
  have hf_cont : Continuous f :=
    ((differentiable_exp_smul_const ℝ Jop).continuous.comp continuous_neg).clm_apply
      ((differentiable_exp_smul_const ℝ (Jop + Kop)).continuous.clm_apply continuous_const)
  have hf' : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have hg1 : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp ((-v) • Jop))
        (-(NormedSpace.exp ((-u) • Jop) * Jop)) u :=
      ((hasDerivAt_exp_smul_const Jop (-u)).scomp u (hasDerivAt_neg u)).congr_deriv
        (by rw [neg_one_smul])
    have hg2 : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (Jop + Kop)) z)
        ((Jop + Kop) (NormedSpace.exp (u • (Jop + Kop)) z)) u :=
      (appZ.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' (Jop + Kop) u)).congr_deriv
        (by simp [appZ, ContinuousLinearMap.mul_def])
    refine ((restr.hasFDerivAt.comp_hasDerivAt u hg1).clm_apply hg2).congr_deriv ?_
    change (-(NormedSpace.exp ((-u) • Jop) * Jop)) (NormedSpace.exp (u • (Jop + Kop)) z) +
        NormedSpace.exp ((-u) • Jop) ((Jop + Kop) (NormedSpace.exp (u • (Jop + Kop)) z)) =
      f' u
    simp only [f', neg_apply, add_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add, neg_add_cancel_left]
  have hbound : ∀ u ∈ Set.Ico 0 s, ‖f' u‖ ≤ R * ‖f u‖ + 0 := fun u _ ↦ by
    rw [add_zero, hunit (-u) _, hunit (-u) _]
    exact (Kop.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by rwa [← Matrix.cstar_norm_def]) (norm_nonneg _))
  have hf0 : ‖f 0‖ ≤ ‖z‖ := by
    have hzJ : (0 : ℝ) • Jop = 0 := zero_smul ℝ Jop
    have hzK : (0 : ℝ) • Kop = 0 := zero_smul ℝ Kop
    simp [f, hzJ, hzK, NormedSpace.exp_zero]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖z‖) (ε := 0)
    hf_cont.continuousOn (fun u _ ↦ (hf' u).hasDerivWithinAt) hf0 hbound s ⟨hs, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0, mul_comm ‖z‖] at hgr
  rw [toEuclideanCLM_exp_smul, map_add]; rwa [← hunit (-s) _]

/-- Exponential discrete $C_N$-norm growth bound for `discWaveSystem (fun _ ↦ pbar) q M`. -/
lemma cDiscNorm_exp_discWaveSystem_le {pbar : ℝ} (hp : 0 ≤ pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q) (hqbar : 0 < meanCoeff q)
    (M : ℕ) (t : ℝ) (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNorm pbar (meanCoeff q) M (WithLp.toLp 2
        (NormedSpace.exp ((t : ℂ) • discWaveSystem (fun _ ↦ pbar) q M) *ᵥ w.ofLp)) ≤
      Real.exp ((sSup (Set.range fun x ↦ |fluctPart q x|) / Real.sqrt (meanCoeff q)) * |t|) *
        cDiscNorm pbar (meanCoeff q) M w := by
  by_cases hM : M = 0
  · subst hM; have hw : w = 0 := by ext i; rcases i with i | i <;> exact i.elim0
    subst hw; simp [cDiscNorm_def]
  · have : NeZero M := ⟨hM⟩
    set qInf := sSup (Set.range fun x ↦ |fluctPart q x|)
    set U := blockConstWaveOpSqrt pbar (meanCoeff q) M
    set Uinv := blockConstWaveOpInvSqrt pbar (meanCoeff q) M
    set J := U * freeDiscWaveSystem pbar (meanCoeff q) M * Uinv
    set K := U * fluctDiscWaveSystem q M * Uinv
    let u : (Matrix _ _ ℂ)ˣ :=
      ⟨U, Uinv, blockSqrt_mul_invSqrt hp hqbar M, blockInvSqrt_mul_sqrt hp hqbar M⟩
    have hconj : U * NormedSpace.exp ((t : ℂ) • discWaveSystem (fun _ ↦ pbar) q M) * Uinv =
        NormedSpace.exp ((t : ℂ) • (J + K)) := by
      rw [discWaveSystem_eq_add_fluct, smul_add]
      have he := Matrix.exp_units_conj u
        ((t : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M + (t : ℂ) • fluctDiscWaveSystem q M)
      have hJK : (u : Matrix _ _ ℂ) * ((t : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M +
          (t : ℂ) • fluctDiscWaveSystem q M) * ((u⁻¹ : _ˣ) : Matrix _ _ ℂ) =
          (t : ℂ) • (J + K) := by simp [u, J, K, Matrix.mul_add, Matrix.add_mul, smul_add]
      rw [hJK] at he; simpa [u] using he.symm
    set Q := diagGridMatrix (fluctPart q) M
    set C := constWaveOpInvSqrt pbar (meanCoeff q) M
    have hK_eq : K = Matrix.fromBlocks 0 0 (-Q * C) 0 := by
      simp [K, U, Uinv, Q, C, blockConstWaveOpSqrt_def, fluctDiscWaveSystem_def,
        blockConstWaveOpInvSqrt_def, Matrix.fromBlocks_multiply]
    have hK_norm : ‖K‖ ≤ qInf / Real.sqrt (meanCoeff q) := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
        (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)) (Real.sqrt_nonneg _))
        fun z ↦ ?_
      set z₁ : EuclideanSpace ℂ (Fin (gridSize M)) := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
      have hKz : Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) K z =
          WithLp.toLp 2 (Sum.elim (0 : Fin (gridSize M) → ℂ) ((-Q * C) *ᵥ z₁.ofLp)) := by
        apply WithLp.ofLp_injective 2; rw [Matrix.ofLp_toEuclideanCLM, hK_eq]
        ext x; rcases x with i | i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z₁]
      have hnorm_Kz : ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) K z‖ =
          ‖Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) (-Q * C) z₁‖ := by
        rw [hKz, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
          Matrix.ofLp_toEuclideanCLM]
      have hz_inl : ‖z₁‖ ≤ ‖z‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [z₁, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hQ := norm_diagGridMatrix_le_sSup (g := fluctPart q) (hq_cont.sub continuous_const) M
      have hC := norm_constWaveOpInvSqrt_le hp hqbar M
      rw [hnorm_Kz]
      calc ‖Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) (-Q * C) z₁‖
          ≤ ‖-Q * C‖ * ‖z₁‖ := (ContinuousLinearMap.le_opNorm _ z₁).trans_eq
              (by rw [Matrix.l2_opNorm_toEuclideanCLM])
        _ ≤ (‖Q‖ * ‖C‖) * ‖z‖ := by
            rw [Matrix.neg_mul, norm_neg]
            exact mul_le_mul (Matrix.l2_opNorm_mul Q C) hz_inl (norm_nonneg _) (by positivity)
        _ ≤ (qInf / Real.sqrt (meanCoeff q)) * ‖z‖ := by
            rw [div_eq_mul_inv]; gcongr
            exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
    rw [cDiscNorm_def, cDiscNorm_def, blockConj_mulVec (blockInvSqrt_mul_sqrt hp hqbar M) hconj w]
    exact norm_exp_skew_add_pert_le (blockConj_freeDiscWaveSystem_isHerm hp hqbar M)
      hK_norm t (U.toEuclideanLin w)

private lemma toEuclideanCLM_duhamel1_integrable (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
        fluctDiscWaveSystem q M *
        NormedSpace.exp ((s : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) volume 0 dt := by
  let A₀op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (freeDiscWaveSystem pbar (meanCoeff q) M)
  let Bop := Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (fluctDiscWaveSystem q M)
  have heq : (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
        fluctDiscWaveSystem q M *
        NormedSpace.exp ((s : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) =
      fun s : ℝ ↦ 1 * NormedSpace.exp ((dt - s) • A₀op) * Bop *
        NormedSpace.exp (s • (A₀op + Bop)) * 1 := funext fun s ↦ by
    simp only [A₀op, Bop, map_mul, discWaveSystem_eq_add_fluct, map_add,
      toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul, one_mul, mul_one]
  rw [heq]
  exact (continuous_clm_exp_mul_exp 1 A₀op Bop (A₀op + Bop) 1 dt).intervalIntegrable 0 dt

private lemma toEuclideanCLM_duhamel2_mid_integrable (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
        fluctDiscWaveSystem q M *
        NormedSpace.exp ((s : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M))) volume 0 dt := by
  let A₀op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (freeDiscWaveSystem pbar (meanCoeff q) M)
  let Bop := Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (fluctDiscWaveSystem q M)
  have heq : (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
        fluctDiscWaveSystem q M *
        NormedSpace.exp ((s : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M))) =
      fun s : ℝ ↦ 1 * NormedSpace.exp ((dt - s) • A₀op) * Bop *
        NormedSpace.exp (s • A₀op) * 1 := funext fun s ↦ by
    simp only [A₀op, Bop, map_mul, toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul,
      one_mul, mul_one]
  rw [heq]
  exact (continuous_clm_exp_mul_exp 1 A₀op Bop A₀op 1 dt).intervalIntegrable 0 dt

private lemma toEuclideanCLM_duhamel2_inner_integrable (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (s : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      ((fluctDiscWaveSystem q M *
        NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
        fluctDiscWaveSystem q M) *
        NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) volume 0 s := by
  let A₀op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (freeDiscWaveSystem pbar (meanCoeff q) M)
  let Bop := Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (fluctDiscWaveSystem q M)
  have heq : (fun u : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      ((fluctDiscWaveSystem q M *
        NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
        fluctDiscWaveSystem q M) *
        NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) =
      fun u : ℝ ↦ Bop * NormedSpace.exp ((s - u) • A₀op) * Bop *
        NormedSpace.exp (u • (A₀op + Bop)) * 1 := funext fun u ↦ by
    simp only [A₀op, Bop, discWaveSystem_eq_add_fluct, map_mul, map_add,
      toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul, mul_one]
  rw [heq]
  exact (continuous_clm_exp_mul_exp Bop A₀op Bop (A₀op + Bop) 1 s).intervalIntegrable 0 s

private lemma toEuclideanCLM_duhamel2_outer_integrable (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
          (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)) *
        ∫ u in (0 : ℝ)..s, Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
          ((fluctDiscWaveSystem q M *
            NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
            fluctDiscWaveSystem q M) *
            NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) volume 0 dt := by
  let A₀op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (freeDiscWaveSystem pbar (meanCoeff q) M)
  let Bop := Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (fluctDiscWaveSystem q M)
  have heq : (fun s : ℝ ↦
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
          (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)) *
        ∫ u in (0 : ℝ)..s, Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
          ((fluctDiscWaveSystem q M *
            NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
            fluctDiscWaveSystem q M) *
            NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) =
      fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀op) * ∫ u in (0 : ℝ)..s,
        (Bop * NormedSpace.exp ((s - u) • A₀op) * Bop) * NormedSpace.exp (u • (A₀op + Bop)) :=
    funext fun s ↦ by
      rw [toEuclideanCLM_exp_sub_smul]; congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [A₀op, Bop, discWaveSystem_eq_add_fluct, map_mul, map_add,
        toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul]
  rw [heq]; exact clm_duhamel2_intervalIntegrable A₀op Bop dt

/-- First-order Duhamel matrix identity relating $\exp(dt \tilde{L}_N)$ and
$\exp(dt \tilde{L}_{N,0})$. -/
lemma exp_smul_discWaveSystem_duhamel1 (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) :
    Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
        (NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M)) =
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
        (NormedSpace.exp ((dt : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)) +
      ∫ s in (0 : ℝ)..dt, Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
        (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
          fluctDiscWaveSystem q M *
          NormedSpace.exp ((s : ℂ) • discWaveSystem (fun _ ↦ pbar) q M)) := by
  set A₀ := freeDiscWaveSystem pbar (meanCoeff q) M
  set B := fluctDiscWaveSystem q M
  have h := clm_exp_smul_add_duhamel1 (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) A₀)
    (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) B) dt
  rw [← map_add, ← discWaveSystem_eq_add_fluct, ← toEuclideanCLM_exp_smul,
    ← toEuclideanCLM_exp_smul] at h
  rw [h]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_mul, toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul,
    discWaveSystem_eq_add_fluct, map_add, A₀, B]

/-- Vector-applied first-order Duhamel identity for `discWaveSystem`. -/
lemma exp_smul_discWaveSystem_duhamel1_mulVec (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    WithLp.toLp 2 (NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M) *ᵥ w.ofLp) =
      WithLp.toLp 2
        (NormedSpace.exp ((dt : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *ᵥ w.ofLp) +
      ∫ s in (0 : ℝ)..dt, WithLp.toLp 2
        ((NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
          fluctDiscWaveSystem q M *
          NormedSpace.exp ((s : ℂ) • discWaveSystem (fun _ ↦ pbar) q M)) *ᵥ w.ofLp) := by
  have h1 := congrArg (fun T : EuclideanSpace ℂ _ →L[ℂ] EuclideanSpace ℂ _ ↦ T w)
    (exp_smul_discWaveSystem_duhamel1 pbar q M dt)
  simp only [add_apply] at h1
  have hi := clm_integral_comp (ContinuousLinearMap.apply ℂ _ w)
    (toEuclideanCLM_duhamel1_integrable pbar q M dt)
  simp only [ContinuousLinearMap.apply_apply] at hi; rw [hi] at h1
  exact h1

/-- Second-order Duhamel matrix identity for `discWaveSystem`. -/
lemma exp_smul_discWaveSystem_duhamel2 (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) :
    Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
        (NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M)) =
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
        (NormedSpace.exp ((dt : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)) +
      (∫ s in (0 : ℝ)..dt, Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
        (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
          fluctDiscWaveSystem q M *
          NormedSpace.exp ((s : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M))) +
      ∫ s in (0 : ℝ)..dt,
        Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
            (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)) *
          ∫ u in (0 : ℝ)..s, Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
            ((fluctDiscWaveSystem q M *
              NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
              fluctDiscWaveSystem q M) *
              NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M)) := by
  set A₀ := freeDiscWaveSystem pbar (meanCoeff q) M
  set B := fluctDiscWaveSystem q M
  set A₀op := Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) A₀
  set Bop := Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) B
  have h := clm_exp_smul_add_duhamel2 A₀op Bop dt
  rw [← map_add, ← discWaveSystem_eq_add_fluct, ← toEuclideanCLM_exp_smul,
    ← toEuclideanCLM_exp_smul] at h
  rw [h]; congr 1
  · congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [map_mul, toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul, A₀op, Bop]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [toEuclideanCLM_exp_sub_smul]; congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [map_mul, toEuclideanCLM_exp_smul, toEuclideanCLM_exp_sub_smul,
      discWaveSystem_eq_add_fluct, map_add, A₀op, Bop]

/-- Vector-applied second-order Duhamel identity for `discWaveSystem`. -/
lemma exp_smul_discWaveSystem_duhamel2_mulVec (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (dt : ℝ) (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    WithLp.toLp 2 (NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M) *ᵥ w.ofLp) =
      WithLp.toLp 2
        (NormedSpace.exp ((dt : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *ᵥ w.ofLp) +
      (∫ s in (0 : ℝ)..dt, WithLp.toLp 2
        ((NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
          fluctDiscWaveSystem q M *
          NormedSpace.exp ((s : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)) *ᵥ w.ofLp)) +
      ∫ s in (0 : ℝ)..dt,
        Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
            (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M))
          (∫ u in (0 : ℝ)..s, WithLp.toLp 2
            (((fluctDiscWaveSystem q M *
              NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
              fluctDiscWaveSystem q M) *
              NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M)) *ᵥ w.ofLp)) := by
  have h2 := congrArg (fun T : EuclideanSpace ℂ _ →L[ℂ] EuclideanSpace ℂ _ ↦ T w)
    (exp_smul_discWaveSystem_duhamel2 pbar q M dt)
  simp only [add_apply] at h2
  have hi1 := clm_integral_comp (ContinuousLinearMap.apply ℂ _ w)
    (toEuclideanCLM_duhamel2_mid_integrable pbar q M dt)
  have hi2 := clm_integral_comp (ContinuousLinearMap.apply ℂ _ w)
    (toEuclideanCLM_duhamel2_outer_integrable pbar q M dt)
  simp only [ContinuousLinearMap.apply_apply] at hi1 hi2
  change (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      (NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) w = _
  rw [h2, hi1, hi2]; congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hiu := clm_integral_comp (ContinuousLinearMap.apply ℂ _ w)
    (toEuclideanCLM_duhamel2_inner_integrable pbar q M s)
  simp only [ContinuousLinearMap.apply_apply] at hiu
  change (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
      (NormedSpace.exp (((dt - s) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M)))
      ((∫ u in (0 : ℝ)..s, Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
        ((fluctDiscWaveSystem q M *
          NormedSpace.exp (((s - u) : ℂ) • freeDiscWaveSystem pbar (meanCoeff q) M) *
          fluctDiscWaveSystem q M) *
          NormedSpace.exp ((u : ℂ) • discWaveSystem (fun _ ↦ pbar) q M))) w) = _
  rw [hiu]; rfl

end DiscreteWaveSemigroup

end Papers.arxiv_2301_08316

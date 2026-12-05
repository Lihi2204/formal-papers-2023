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

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Core Definitions for the 1-D Wave KSS Method

Canonical definitions for the uniform spatial grid, symmetric Nyquist frequency window, unitary
centered DFT matrix $U_N$ and paper-normalized DFT matrices $F_N, F_N^{-1}$, discrete spatial
differential operators $D_N$, $L_N = D_N^H P_N D_N + Q_N$, and $C_N = -\bar{p}D_N^2 + \bar{q}I_N$,
scalar propagator functions $f_{ij}$, and the two-node prescribed-node Krylov subspace spectral
(KSS) matrix $S_N(\Delta t)$.

## Main declarations

* `gridSize`, `gridStep`, `gridPoint`, `waveFreq`, `waveFreqEquiv`, `freqWindow`: spatial grid
  and symmetric Nyquist frequency set $\hat{I}_N = \{-M + 1, \ldots, M\}$ for $N = 2M$.
* `dftModeMatrix`, `dftModeMatrix_mem_unitaryGroup`, `coeffDftMatrix`, `invCoeffDftMatrix`:
  unitary DFT matrix $U_N$ and paper-normalized DFT pair $F_N, F_N^{-1}$.
* `derivMatrix`, `diagGridMatrix`, `discWaveOp`, `constWaveOp`, `constWaveOpSqrt`,
  `constWaveOpInvSqrt`, `blockConstWaveOpSqrt`, `blockConstWaveOpInvSqrt`: discrete differential
  operators $D_N$, $L_N = D_N^H P_N D_N + Q_N$, and $C_N = -\bar{p} D_N^2 + \bar{q} I_N$.
* `kssFun11`, `kssFun12`, `kssFun21`, `kssFun22`, `kssNode`, `kssSlope`, `kssBlockFourier`,
  `kssBlockMatrix`: scalar propagator functions and the two-node prescribed-node KSS matrix
  $S_N(\Delta t)$ in physical and Fourier space.

## Source correspondence

Corresponds to Sections 2.2 and 3 (`secconv`, `eqinterpw`, `eqzintro`--`eqz22`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* Line 417 writes `[\Lambda_N]_{jj} = -\omega_j^2` for $D_N$, whereas lines 506--511 apply $D_N$
  as the first-derivative DFT matrix $F_N^{-1}\mathrm{diag}(i\omega_j)F_N$ with
  $L_N = -D_N P_N D_N + Q_N = D_N^H P_N D_N + Q_N$; we formalize $D_N$ as the first-derivative
  operator matching lines 506--511.
* Positive definiteness of $L$ and $C_N$ requires strictly positive mean potential
  $0 < \bar{q}$ in addition to $q \ge 0$ (implicit in lines 264, 460, 693, 826, 895).
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Spatial Grid, Wave Numbers, and DFT Matrices -/

section GridAndDFT

/-- Number of spatial grid points $N = 2M$ (always positive and even when `[NeZero M]`). -/
abbrev gridSize (M : ℕ) : ℕ := 2 * M

lemma gridSize_eq (M : ℕ) : gridSize M = 2 * M := by rfl

lemma neZero_gridSize (M : ℕ) [NeZero M] : NeZero (gridSize M) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M)⟩

/-- Spatial grid spacing $\Delta x = 2\pi / (2M)$. -/
def gridStep (M : ℕ) : ℝ := 2 * π / (gridSize M : ℝ)

lemma gridStep_def (M : ℕ) : gridStep M = 2 * π / (gridSize M : ℝ) := by rfl

@[simp] lemma gridStep_pos (M : ℕ) [NeZero M] : 0 < gridStep M := by
  have hM : (0 : ℝ) < (gridSize M : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (neZero_gridSize M).ne
  exact div_pos (by positivity) hM

/-- The $j$-th uniform spatial grid point $x_j = j\Delta x \in \mathbb{R} / 2\pi\mathbb{Z}$. -/
def gridPoint (M : ℕ) (j : Fin (gridSize M)) : AddCircle (2 * π) :=
  (((j : ℝ) * gridStep M : ℝ) : AddCircle (2 * π))

lemma gridPoint_def (M : ℕ) (j : Fin (gridSize M)) :
    gridPoint M j = (((j : ℝ) * gridStep M : ℝ) : AddCircle (2 * π)) := by rfl

/-- Symmetric wave number $\omega_i = i - M + 1 \in \{-M+1, \ldots, M\}$. -/
def waveFreq (M : ℕ) (i : Fin (gridSize M)) : ℤ := (i : ℤ) - (M : ℤ) + 1

lemma waveFreq_def (M : ℕ) (i : Fin (gridSize M)) : waveFreq M i = (i : ℤ) - (M : ℤ) + 1 := by rfl

lemma waveFreq_inj (M : ℕ) : Function.Injective (waveFreq M) := fun a b h ↦ by
  dsimp [waveFreq] at h; exact Fin.ext (by omega)

lemma mem_Icc_waveFreq (M : ℕ) (i : Fin (gridSize M)) :
    waveFreq M i ∈ Finset.Icc (-(M : ℤ) + 1) M := by
  rw [Finset.mem_Icc, waveFreq_def]
  have hi : (i : ℕ) < 2 * M := i.2
  omega

lemma abs_waveFreq_le (M : ℕ) (i : Fin (gridSize M)) : |waveFreq M i| ≤ (M : ℤ) := by
  have hm := Finset.mem_Icc.mp (mem_Icc_waveFreq M i)
  exact abs_le.mpr ⟨by omega, hm.2⟩

/-- The symmetric wave-number window $\hat{I}_N = \{-M+1, \ldots, M\} \subset \mathbb{Z}$. -/
def freqWindow (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) M

lemma freqWindow_def (M : ℕ) : freqWindow M = Finset.Icc (-(M : ℤ) + 1) M := by rfl

lemma mem_freqWindow {M : ℕ} {ω : ℤ} :
    ω ∈ freqWindow M ↔ -(M : ℤ) + 1 ≤ ω ∧ ω ≤ M := Finset.mem_Icc

/-- Equivalence between `Fin (2 * M)` and the symmetric frequency window `freqWindow M`. -/
def waveFreqEquiv (M : ℕ) : Fin (gridSize M) ≃ freqWindow M where
  toFun i := ⟨waveFreq M i, mem_Icc_waveFreq M i⟩
  invFun k := ⟨(k.1 + M - 1).toNat, by
    have hk := mem_freqWindow.mp k.2
    rw [gridSize_eq]
    omega⟩
  left_inv i := Fin.ext (by dsimp [waveFreq]; omega)
  right_inv k := Subtype.ext (by
    have hk := mem_freqWindow.mp k.2
    dsimp [waveFreq]
    have hnn : 0 ≤ k.1 + (M : ℤ) - 1 := by omega
    omega)

@[simp] lemma waveFreqEquiv_apply (M : ℕ) (i : Fin (gridSize M)) :
    (waveFreqEquiv M i).1 = waveFreq M i := by rfl

@[simp] lemma waveFreq_waveFreqEquiv_symm (M : ℕ) (k : freqWindow M) :
    waveFreq M ((waveFreqEquiv M).symm k) = k.1 := by
  have hk := mem_freqWindow.mp k.2
  have hnn : 0 ≤ k.1 + (M : ℤ) - 1 := by omega
  change ((((k.1 + (M : ℤ) - 1).toNat : ℕ) : ℤ) - (M : ℤ) + 1) = k.1
  rw [Int.toNat_of_nonneg hnn]
  ring

/-- Phase shift factor aligning `Matrix.dftMatrix (2 * M)` to the symmetric window
`{-M + 1, ..., M}`. -/
def modePhase (M : ℕ) (j : Fin (gridSize M)) : ℂ :=
  Complex.exp (-2 * π * Complex.I * ((1 - (M : ℤ) : ℤ) : ℂ) * ((j : ℕ) : ℂ) / (gridSize M : ℂ))

/-- Unitary centered DFT matrix $U_N$ with entry $N^{-1/2} e^{-i \omega_i x_j}$. -/
def dftModeMatrix (M : ℕ) : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  Matrix.of fun i j ↦
    ((Real.sqrt (gridSize M) : ℂ)⁻¹) *
      Complex.exp
        (-2 * π * Complex.I * (waveFreq M i : ℂ) * ((j : ℕ) : ℂ) / (gridSize M : ℂ))

lemma dftModeMatrix_def (M : ℕ) : dftModeMatrix M = Matrix.of fun (i j : Fin (gridSize M)) ↦
    ((Real.sqrt (gridSize M) : ℂ)⁻¹) *
      Complex.exp
        (-2 * π * Complex.I * (waveFreq M i : ℂ) * ((j : ℕ) : ℂ) / (gridSize M : ℂ)) := by rfl

lemma dftModeMatrix_apply (M : ℕ) (i j : Fin (gridSize M)) :
    dftModeMatrix M i j = ((Real.sqrt (gridSize M) : ℂ)⁻¹) *
      Complex.exp
        (-2 * π * Complex.I * (waveFreq M i : ℂ) * ((j : ℕ) : ℂ) / (gridSize M : ℂ)) := by rfl

lemma dftModeMatrix_eq_dftMatrix_mul_diagonal (M : ℕ) :
    dftModeMatrix M = Matrix.dftMatrix (gridSize M) * diagonal (modePhase M) := by
  ext i j
  rw [dftModeMatrix_apply, Matrix.mul_diagonal, Matrix.dftMatrix_apply, modePhase,
    mul_assoc ((Real.sqrt (gridSize M) : ℂ)⁻¹), ← Complex.exp_add]
  have hfreq : (waveFreq M i : ℂ) = ((i : ℕ) : ℂ) + ((1 - (M : ℤ) : ℤ) : ℂ) := by
    dsimp [waveFreq]; push_cast; ring
  rw [hfreq]
  congr 2
  push_cast
  ring

private lemma norm_modePhase (M : ℕ) (j : Fin (gridSize M)) : ‖modePhase M j‖ = 1 := by
  rw [modePhase, show -2 * (π : ℂ) * Complex.I * ((1 - (M : ℤ) : ℤ) : ℂ) * ((j : ℕ) : ℂ) /
      (gridSize M : ℂ) =
      ((-2 * π * ((1 - (M : ℤ) : ℤ) : ℝ) * ((j : ℕ) : ℝ) / (gridSize M : ℝ) : ℝ) : ℂ) *
        Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma diagonal_modePhase_mem_unitaryGroup (M : ℕ) :
    diagonal (modePhase M) ∈ Matrix.unitaryGroup (Fin (gridSize M)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def]
    have hnorm : (starRingEnd ℂ) (modePhase M i) * modePhase M i =
        ((‖modePhase M i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, norm_modePhase, one_pow, Complex.ofReal_one]
  · simp [hij]

/-- Unitarity of the centered DFT matrix `dftModeMatrix M`. -/
lemma dftModeMatrix_mem_unitaryGroup (M : ℕ) [NeZero M] :
    dftModeMatrix M ∈ Matrix.unitaryGroup (Fin (gridSize M)) ℂ := by
  have := neZero_gridSize M
  rw [dftModeMatrix_eq_dftMatrix_mul_diagonal]
  exact Submonoid.mul_mem _ (Matrix.dftMatrix_mem_unitaryGroup (gridSize M))
    (diagonal_modePhase_mem_unitaryGroup M)

@[simp] lemma dftModeMatrix_conjTranspose_mul_self (M : ℕ) [NeZero M] :
    (dftModeMatrix M)ᴴ * dftModeMatrix M = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (dftModeMatrix_mem_unitaryGroup M))

@[simp] lemma dftModeMatrix_mul_conjTranspose (M : ℕ) [NeZero M] :
    dftModeMatrix M * (dftModeMatrix M)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (dftModeMatrix_mem_unitaryGroup M))

/-- Fourier mode value $e^{i\omega x_j}$ at grid point $j$, expressed via `AddCircle.fourier`. -/
lemma fourier_gridPoint (M : ℕ) (ω : ℤ) (j : Fin (gridSize M)) :
    fourier (T := 2 * π) ω (gridPoint M j) =
      Complex.exp (2 * π * Complex.I * (ω : ℂ) * ((j : ℕ) : ℂ) / (gridSize M : ℂ)) := by
  rw [gridPoint_def, fourier_coe_apply, gridStep_def]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * π := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp [hpi]

lemma dftModeMatrix_apply_eq_fourier (M : ℕ) (i j : Fin (gridSize M)) :
    dftModeMatrix M i j = ((Real.sqrt (gridSize M) : ℂ)⁻¹) *
      fourier (T := 2 * π) (-(waveFreq M i)) (gridPoint M j) := by
  rw [dftModeMatrix_apply, fourier_gridPoint]
  congr 2; push_cast; ring

/-- Paper-normalized DFT matrix $F_N$ with entry $N^{-1} e^{-i\omega_i x_j}$. -/
def coeffDftMatrix (M : ℕ) : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  ((Real.sqrt (gridSize M) : ℂ)⁻¹) • dftModeMatrix M

lemma coeffDftMatrix_def (M : ℕ) : coeffDftMatrix M =
    ((Real.sqrt (gridSize M) : ℂ)⁻¹) • dftModeMatrix M := by rfl

/-- Inverse DFT matrix $F_N^{-1}$ with entry $e^{i\omega_j x_i}$. -/
def invCoeffDftMatrix (M : ℕ) : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (Real.sqrt (gridSize M) : ℂ) • (dftModeMatrix M)ᴴ

lemma invCoeffDftMatrix_def (M : ℕ) : invCoeffDftMatrix M =
    (Real.sqrt (gridSize M) : ℂ) • (dftModeMatrix M)ᴴ := by rfl

lemma invCoeffDftMatrix_mul_coeffDftMatrix (M : ℕ) [NeZero M] :
    invCoeffDftMatrix M * coeffDftMatrix M = 1 := by
  have hN : (0 : ℝ) < gridSize M := by exact_mod_cast Nat.pos_of_ne_zero (neZero_gridSize M).ne
  have hs : (Real.sqrt (gridSize M) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hN).ne'
  rw [invCoeffDftMatrix, coeffDftMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hs, one_smul, dftModeMatrix_conjTranspose_mul_self]

lemma coeffDftMatrix_mul_invCoeffDftMatrix (M : ℕ) [NeZero M] :
    coeffDftMatrix M * invCoeffDftMatrix M = 1 := by
  have hN : (0 : ℝ) < gridSize M := by exact_mod_cast Nat.pos_of_ne_zero (neZero_gridSize M).ne
  have hs : (Real.sqrt (gridSize M) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hN).ne'
  rw [invCoeffDftMatrix, coeffDftMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hs, one_smul, dftModeMatrix_mul_conjTranspose]

end GridAndDFT

/-! ### 2. Discrete Differential Operators $D_N$, $L_N$, $C_N$ -/

section DiscreteOperators

/-- First-derivative spectral differentiation matrix
$D_N = U_N^H \mathrm{diag}(i\omega) U_N$. -/
def derivMatrix (M : ℕ) : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (dftModeMatrix M)ᴴ * diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) * dftModeMatrix M

lemma derivMatrix_def (M : ℕ) : derivMatrix M =
    (dftModeMatrix M)ᴴ * diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) * dftModeMatrix M := by
  rfl

lemma derivMatrix_conjTranspose (M : ℕ) : (derivMatrix M)ᴴ = -derivMatrix M := by
  rw [derivMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : (diagonal (star fun i : Fin (gridSize M) ↦
      Complex.I * (waveFreq M i : ℂ))) =
      -diagonal fun i : Fin (gridSize M) ↦ Complex.I * (waveFreq M i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd, Matrix.neg_mul, Matrix.mul_neg]

/-- Diagonal matrix sampling a periodic real function $g$ on the uniform grid $x_j$. -/
def diagGridMatrix (g : AddCircle (2 * π) → ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  diagonal fun j ↦ (g (gridPoint M j) : ℂ)

lemma diagGridMatrix_def (g : AddCircle (2 * π) → ℝ) (M : ℕ) :
    diagGridMatrix g M = diagonal fun j ↦ (g (gridPoint M j) : ℂ) := by rfl

lemma diagGridMatrix_isHermitian (g : AddCircle (2 * π) → ℝ) (M : ℕ) :
    (diagGridMatrix g M).IsHermitian := by
  rw [Matrix.IsHermitian, diagGridMatrix_def, diagonal_conjTranspose]
  ext i j; by_cases hij : i = j <;> simp [hij]

lemma diagGridMatrix_posSemidef {g : AddCircle (2 * π) → ℝ} (hg : ∀ x, 0 ≤ g x) (M : ℕ) :
    (diagGridMatrix g M).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  simpa using hg (gridPoint M j)

/-- Discrete spatial differential operator $L_N = D_N^H P_N D_N + Q_N = -D_N P_N D_N + Q_N$. -/
def discWaveOp (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (derivMatrix M)ᴴ * diagGridMatrix p M * derivMatrix M + diagGridMatrix q M

lemma discWaveOp_def (p q : AddCircle (2 * π) → ℝ) (M : ℕ) : discWaveOp p q M =
    (derivMatrix M)ᴴ * diagGridMatrix p M * derivMatrix M + diagGridMatrix q M := by rfl

lemma discWaveOp_eq_neg_mul (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveOp p q M =
      -(derivMatrix M * diagGridMatrix p M * derivMatrix M) + diagGridMatrix q M := by
  rw [discWaveOp_def, derivMatrix_conjTranspose, Matrix.neg_mul, Matrix.neg_mul]

lemma discWaveOp_isHermitian (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    (discWaveOp p q M).IsHermitian := by
  rw [discWaveOp_def]
  refine Matrix.IsHermitian.add ?_ (diagGridMatrix_isHermitian q M)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (diagGridMatrix_isHermitian p M).eq, Matrix.mul_assoc]

lemma discWaveOp_posSemidef {p q : AddCircle (2 * π) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (M : ℕ) : (discWaveOp p q M).PosSemidef := by
  rw [discWaveOp_def]
  refine Matrix.PosSemidef.add ?_ (diagGridMatrix_posSemidef hq M)
  simpa [Matrix.mul_assoc] using (diagGridMatrix_posSemidef hp M).conjTranspose_mul_mul_same
    (derivMatrix M)

/-- Discrete eigenvalue $l_{2,\omega} = \bar{p}\omega^2 + \bar{q}$. -/
def kssNode (pbar qbar : ℝ) (ω : ℤ) : ℝ := pbar * (ω : ℝ) ^ 2 + qbar

lemma kssNode_def (pbar qbar : ℝ) (ω : ℤ) :
    kssNode pbar qbar ω = pbar * (ω : ℝ) ^ 2 + qbar := by rfl

@[simp] lemma kssNode_zero (pbar qbar : ℝ) : kssNode pbar qbar 0 = qbar := by
  simp [kssNode_def]

lemma kssNode_pos {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar) (ω : ℤ) :
    0 < kssNode pbar qbar ω := by
  rw [kssNode_def]; positivity

/-- Fourier-diagonal constant-coefficient comparison matrix $\mathrm{diag}(l_{2,\omega_i})$. -/
def constWaveDiag (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  diagonal fun i ↦ (kssNode pbar qbar (waveFreq M i) : ℂ)

lemma constWaveDiag_def (pbar qbar : ℝ) (M : ℕ) : constWaveDiag pbar qbar M =
    diagonal fun i ↦ (kssNode pbar qbar (waveFreq M i) : ℂ) := by rfl

/-- Constant-coefficient reference operator $C_N = -\bar{p} D_N^2 + \bar{q} I_N$ in physical
space. -/
def constWaveOp (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (dftModeMatrix M)ᴴ * constWaveDiag pbar qbar M * dftModeMatrix M

lemma constWaveOp_def (pbar qbar : ℝ) (M : ℕ) : constWaveOp pbar qbar M =
    (dftModeMatrix M)ᴴ * constWaveDiag pbar qbar M * dftModeMatrix M := by rfl

lemma constWaveOp_isHermitian (pbar qbar : ℝ) (M : ℕ) : (constWaveOp pbar qbar M).IsHermitian := by
  rw [constWaveOp_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  rw [constWaveDiag, diagonal_conjTranspose]
  ext i j; by_cases hij : i = j <;> simp [hij]

lemma constWaveOp_posDef {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar) (M : ℕ) [NeZero M] :
    (constWaveOp pbar qbar M).PosDef := by
  rw [constWaveOp_def]
  have hdiag : (constWaveDiag pbar qbar M).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by simpa using kssNode_pos hp hq (waveFreq M i)
  have hunj : Function.Injective (dftModeMatrix M).mulVec := by
    have hmul : (dftModeMatrix M)ᴴ * dftModeMatrix M = 1 := dftModeMatrix_conjTranspose_mul_self M
    intro x y hxy
    have hx := congr_arg ((dftModeMatrix M)ᴴ).mulVec hxy
    simpa [Matrix.mulVec_mulVec, hmul] using hx
  exact hdiag.conjTranspose_mul_mul_same hunj

/-- Positive square root $C_N^{1/2}$ defined in the Fourier basis. -/
def constWaveOpSqrt (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (dftModeMatrix M)ᴴ * diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
    dftModeMatrix M

lemma constWaveOpSqrt_def (pbar qbar : ℝ) (M : ℕ) : constWaveOpSqrt pbar qbar M =
    (dftModeMatrix M)ᴴ * diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
      dftModeMatrix M := by rfl

/-- Inverse square root $C_N^{-1/2}$ defined in the Fourier basis. -/
def constWaveOpInvSqrt (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (dftModeMatrix M)ᴴ *
    diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) * dftModeMatrix M

lemma constWaveOpInvSqrt_def (pbar qbar : ℝ) (M : ℕ) : constWaveOpInvSqrt pbar qbar M =
    (dftModeMatrix M)ᴴ *
      diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) *
        dftModeMatrix M := by rfl

lemma constWaveOpSqrt_isHermitian (pbar qbar : ℝ) (M : ℕ) :
    (constWaveOpSqrt pbar qbar M).IsHermitian := by
  rw [constWaveOpSqrt, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; rw [diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]

lemma constWaveOpInvSqrt_isHermitian (pbar qbar : ℝ) (M : ℕ) :
    (constWaveOpInvSqrt pbar qbar M).IsHermitian := by
  rw [constWaveOpInvSqrt, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; rw [diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]

lemma constWaveOpSqrt_mul_self {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] :
    constWaveOpSqrt pbar qbar M * constWaveOpSqrt pbar qbar M = constWaveOp pbar qbar M := by
  simp only [constWaveOpSqrt, constWaveOp, constWaveDiag, Matrix.mul_assoc]
  have h1 : dftModeMatrix M * ((dftModeMatrix M)ᴴ * (diagonal (fun i ↦
      (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M)) =
      diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M := by
    rw [← Matrix.mul_assoc (dftModeMatrix M), dftModeMatrix_mul_conjTranspose, Matrix.one_mul]
  rw [h1, ← Matrix.mul_assoc _ _ (dftModeMatrix M), diagonal_mul_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (kssNode_pos hp hq _).le]
  · simp [hij]

lemma constWaveOpSqrt_mul_invSqrt {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] :
    constWaveOpSqrt pbar qbar M * constWaveOpInvSqrt pbar qbar M = 1 := by
  simp only [constWaveOpSqrt, constWaveOpInvSqrt, Matrix.mul_assoc]
  have h1 : dftModeMatrix M * ((dftModeMatrix M)ᴴ * (diagonal (fun i ↦
      ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) * dftModeMatrix M)) =
      diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) *
        dftModeMatrix M := by
    rw [← Matrix.mul_assoc (dftModeMatrix M), dftModeMatrix_mul_conjTranspose, Matrix.one_mul]
  rw [h1, ← Matrix.mul_assoc _ _ (dftModeMatrix M), diagonal_mul_diagonal]
  have hdiag : diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ) *
      ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      have hs : (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (kssNode_pos hp hq _)).ne'
      exact mul_inv_cancel₀ hs
    · simp [hij]
  rw [hdiag, Matrix.one_mul, dftModeMatrix_conjTranspose_mul_self]

lemma constWaveOpInvSqrt_mul_sqrt {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) [NeZero M] :
    constWaveOpInvSqrt pbar qbar M * constWaveOpSqrt pbar qbar M = 1 := by
  simp only [constWaveOpSqrt, constWaveOpInvSqrt, Matrix.mul_assoc]
  have h1 : dftModeMatrix M * ((dftModeMatrix M)ᴴ * (diagonal (fun i ↦
      (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M)) =
      diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) * dftModeMatrix M := by
    rw [← Matrix.mul_assoc (dftModeMatrix M), dftModeMatrix_mul_conjTranspose, Matrix.one_mul]
  rw [h1, ← Matrix.mul_assoc _ _ (dftModeMatrix M), diagonal_mul_diagonal]
  have hdiag : diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ) *
      (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      have hs : (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (kssNode_pos hp hq _)).ne'
      exact inv_mul_cancel₀ hs
    · simp [hij]
  rw [hdiag, Matrix.one_mul, dftModeMatrix_conjTranspose_mul_self]

/-- Block square root $\tilde{C}_N^{1/2} = \mathrm{diag}(C_N^{1/2}, I_N)$. -/
def blockConstWaveOpSqrt (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks (constWaveOpSqrt pbar qbar M) 0 0 1

lemma blockConstWaveOpSqrt_def (pbar qbar : ℝ) (M : ℕ) : blockConstWaveOpSqrt pbar qbar M =
    Matrix.fromBlocks (constWaveOpSqrt pbar qbar M) 0 0 1 := by rfl

/-- Block inverse square root $\tilde{C}_N^{-1/2} = \mathrm{diag}(C_N^{-1/2}, I_N)$. -/
def blockConstWaveOpInvSqrt (pbar qbar : ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks (constWaveOpInvSqrt pbar qbar M) 0 0 1

lemma blockConstWaveOpInvSqrt_def (pbar qbar : ℝ) (M : ℕ) : blockConstWaveOpInvSqrt pbar qbar M =
    Matrix.fromBlocks (constWaveOpInvSqrt pbar qbar M) 0 0 1 := by rfl

end DiscreteOperators

/-! ### 3. Propagator Functions, KSS Slopes, and Two-Node Block Operator $S_N(\Delta t)$ -/

section KssOperator

/-- Scalar propagator $f_{11}(\Delta t, \lambda) = \cos(\sqrt{\lambda_+} \Delta t)$
(extended smoothly for $\lambda < 0$ as $\cosh(\sqrt{-\lambda}\Delta t)$). -/
def kssFun11 (dt lam : ℝ) : ℝ :=
  if 0 ≤ lam then Real.cos (Real.sqrt lam * dt) else Real.cosh (Real.sqrt (-lam) * dt)

/-- Scalar propagator $f_{12}(\Delta t, \lambda) = \Delta t\,\mathrm{sinc}(\sqrt{\lambda_+}
\Delta t)$ (analytic series extension for $\lambda < 0$). -/
def kssFun12 (dt lam : ℝ) : ℝ :=
  if 0 ≤ lam then dt * Real.sinc (Real.sqrt lam * dt)
  else Real.sinh (Real.sqrt (-lam) * dt) / Real.sqrt (-lam)

/-- Scalar propagator $f_{21}(\Delta t, \lambda) = -\lambda f_{12}(\Delta t, \lambda)$. -/
def kssFun21 (dt lam : ℝ) : ℝ := -lam * kssFun12 dt lam

/-- Scalar propagator $f_{22}(\Delta t, \lambda) = f_{11}(\Delta t, \lambda)$. -/
def kssFun22 (dt lam : ℝ) : ℝ := kssFun11 dt lam

@[simp] lemma kssFun11_of_nonneg {dt lam : ℝ} (hlam : 0 ≤ lam) :
    kssFun11 dt lam = Real.cos (Real.sqrt lam * dt) := ite_eq_left_iff.mpr fun h ↦ (h hlam).elim

@[simp] lemma kssFun12_of_nonneg {dt lam : ℝ} (hlam : 0 ≤ lam) :
    kssFun12 dt lam = dt * Real.sinc (Real.sqrt lam * dt) :=
  ite_eq_left_iff.mpr fun h ↦ (h hlam).elim

lemma kssFun21_def (dt lam : ℝ) :
    kssFun21 dt lam = -lam * kssFun12 dt lam := by rfl

lemma kssFun22_def (dt lam : ℝ) : kssFun22 dt lam = kssFun11 dt lam := by rfl

lemma kssFun11_zero (dt : ℝ) : kssFun11 dt 0 = 1 := by simp
lemma kssFun12_zero (dt : ℝ) : kssFun12 dt 0 = dt := by simp
lemma kssFun21_zero (dt : ℝ) : kssFun21 dt 0 = 0 := by simp [kssFun21_def]

lemma kssFun12_of_pos {dt lam : ℝ} (hlam : 0 < lam) :
    kssFun12 dt lam = Real.sin (Real.sqrt lam * dt) / Real.sqrt lam := by
  rw [kssFun12_of_nonneg hlam.le]
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  by_cases hdt : dt = 0
  · simp [hdt]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hs hdt)]
    field_simp [hs, hdt]

lemma kssFun21_of_nonneg {dt lam : ℝ} (hlam : 0 ≤ lam) :
    kssFun21 dt lam = -(Real.sqrt lam * Real.sin (Real.sqrt lam * dt)) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [kssFun21_def]
  · rw [kssFun21_def, kssFun12_of_pos hpos]
    have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
    field_simp [hs]
    rw [hsq]

/-- Divided-difference slope $M_{ij,\omega} = (f(l_{2,\omega}) - f(0)) / l_{2,\omega}$. -/
def kssSlope (f : ℝ → ℝ) (l : ℝ) : ℝ := (f l - f 0) / l

lemma kssSlope_def (f : ℝ → ℝ) (l : ℝ) : kssSlope f l = (f l - f 0) / l := by rfl

/-- Fourier-space matrix $\hat{L}_N = U_N L_N U_N^H$. -/
def discWaveOpFourier (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  dftModeMatrix M * discWaveOp p q M * (dftModeMatrix M)ᴴ

lemma discWaveOpFourier_def (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveOpFourier p q M = dftModeMatrix M * discWaveOp p q M * (dftModeMatrix M)ᴴ := by rfl

/-- Fourier-space block matrix $\hat{S}_{N,ij}(\Delta t)$ from the linear interpolant of $f$ at
$l_{1,\omega}=0$ and $l_{2,\omega} = \bar{p}\omega^2 + \bar{q}$. -/
def kssSubBlockFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  diagonal (fun i ↦ (f (kssNode pbar qbar (waveFreq M i)) : ℂ)) +
    diagonal (fun i ↦ (kssSlope f (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
      (discWaveOpFourier p q M - constWaveDiag pbar qbar M)

lemma kssSubBlockFourier_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    kssSubBlockFourier p q pbar qbar M f =
      diagonal (fun i ↦ (f (kssNode pbar qbar (waveFreq M i)) : ℂ)) +
        diagonal (fun i ↦ (kssSlope f (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
          (discWaveOpFourier p q M - constWaveDiag pbar qbar M) := by rfl

/-- Physical-space KSS sub-block $S_{N,ij}(\Delta t) = U_N^H \hat{S}_{N,ij}(\Delta t) U_N$. -/
def kssSubBlock (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (dftModeMatrix M)ᴴ * kssSubBlockFourier p q pbar qbar M f * dftModeMatrix M

lemma kssSubBlock_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    kssSubBlock p q pbar qbar M f =
      (dftModeMatrix M)ᴴ * kssSubBlockFourier p q pbar qbar M f * dftModeMatrix M := by rfl

/-- Full $2N \times 2N$ KSS solution matrix $S_N(\Delta t)$ in physical space. -/
def kssBlockMatrix (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks
    (kssSubBlock p q pbar qbar M (kssFun11 dt))
    (kssSubBlock p q pbar qbar M (kssFun12 dt))
    (kssSubBlock p q pbar qbar M (kssFun21 dt))
    (kssSubBlock p q pbar qbar M (kssFun22 dt))

lemma kssBlockMatrix_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    kssBlockMatrix p q pbar qbar M dt = Matrix.fromBlocks
      (kssSubBlock p q pbar qbar M (kssFun11 dt))
      (kssSubBlock p q pbar qbar M (kssFun12 dt))
      (kssSubBlock p q pbar qbar M (kssFun21 dt))
      (kssSubBlock p q pbar qbar M (kssFun22 dt)) := by rfl

/-- Full $2N \times 2N$ KSS solution matrix $\hat{S}_N(\Delta t)$ in Fourier space. -/
def kssBlockFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks
    (kssSubBlockFourier p q pbar qbar M (kssFun11 dt))
    (kssSubBlockFourier p q pbar qbar M (kssFun12 dt))
    (kssSubBlockFourier p q pbar qbar M (kssFun21 dt))
    (kssSubBlockFourier p q pbar qbar M (kssFun22 dt))

lemma kssBlockFourier_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    kssBlockFourier p q pbar qbar M dt = Matrix.fromBlocks
      (kssSubBlockFourier p q pbar qbar M (kssFun11 dt))
      (kssSubBlockFourier p q pbar qbar M (kssFun12 dt))
      (kssSubBlockFourier p q pbar qbar M (kssFun21 dt))
      (kssSubBlockFourier p q pbar qbar M (kssFun22 dt)) := by rfl

end KssOperator

end Papers.arxiv_2301_08316

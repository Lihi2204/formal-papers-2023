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

public import Papers.arxiv_2301_08316.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative

/-!
# Discrete and Continuous Energy Norms, Gram Blocks, and Sobolev Carriers

Discrete $C_N$-norm, $C_N$-operator norm, similarity-transformed KSS matrices $B$ and $\hat{B}$,
Gram matrices $G$ and $\hat{G}$ with Fourier blocks $\hat{G}_{ij}$, bandlimited periodic
coefficients, and continuous periodic Sobolev state spaces `WaveState` on `TauCeti.CircleSobolev`.

## Main declarations

* `cDiscNormSq`, `cDiscNorm`, `cDiscOpNorm`, `kssConjMatrix`, `kssConjFourier`: discrete $C_N$
  energy norm and similarity-transformed KSS operators.
* `gramMatrix`, `gramFourier`, `gramFourier11`..`gramFourier22`, `blockDftModeMatrix`: Gram
  matrix $G = B^H B$ and Fourier-coordinate Gram blocks $\hat{G}_{ij}$.
* `cDiscOpNorm_eq_norm_kssConjFourier`, `cDiscOpNorm_sq_le_l1_inf`,
  `cDiscNorm_kssBlockMatrix_mulVec_le`: unitary equivalence and row-sum $\ell^1/\ell^\infty$
  operator norm reduction.
* `IsBandLimited`, `meanCoeff`, `fluctPart`, `WaveState`, `cContNormSq`, `cContNorm`,
  `cContNormSq_eq_tsum`, `toEnergyState`: bandlimitedness, mean/fluctuation decomposition, and
  continuous periodic Sobolev carriers with exact $C$-norm formula.

## Source correspondence

Corresponds to Sections 2.2 and 3 (`secconv`, `eqinterpw`, `G`, `cnormofP`, `lem31`, `lem32`,
`thm33`, `thmconsist`) of `Rester_Vasilyeva_Lambers_ETNA.tex`
(`arXiv:2301.08316v2`).

## Formalization notes

* Positive definiteness of $L$ and $C_N$ requires strictly positive mean potential $0 < \bar{q}$
  in addition to $q \ge 0$ (implicit in lines 264, 460, 693, 826, 895).
-/

@[expose] public section

noncomputable section

open Complex Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPos' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Discrete $C_N$ Norm, Gram Matrix $G$, and Fourier Gram Matrix $\hat{G}$ -/

section DiscreteNormAndGram

/-- Squared discrete $C_N$-norm $\|(u, v)\|_{C_N}^2 = \mathrm{Re}(u^H C_N u) + \|v\|_2^2$. -/
def cDiscNormSq (pbar qbar : ℝ) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) : ℝ :=
  ‖(blockConstWaveOpSqrt pbar qbar M).toEuclideanLin w‖ ^ 2

lemma cDiscNormSq_def (pbar qbar : ℝ) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNormSq pbar qbar M w = ‖(blockConstWaveOpSqrt pbar qbar M).toEuclideanLin w‖ ^ 2 := rfl

/-- Discrete $C_N$-norm $\|(u, v)\|_{C_N} = \|\tilde{C}_N^{1/2} w\|_2$. -/
def cDiscNorm (pbar qbar : ℝ) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) : ℝ :=
  ‖(blockConstWaveOpSqrt pbar qbar M).toEuclideanLin w‖

lemma cDiscNorm_def (pbar qbar : ℝ) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNorm pbar qbar M w = ‖(blockConstWaveOpSqrt pbar qbar M).toEuclideanLin w‖ := rfl

lemma cDiscNorm_nonneg (pbar qbar : ℝ) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) : 0 ≤ cDiscNorm pbar qbar M w :=
  norm_nonneg _

lemma cDiscNorm_sq (pbar qbar : ℝ) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    (cDiscNorm pbar qbar M w) ^ 2 = cDiscNormSq pbar qbar M w := rfl

/-- Similarity-transformed matrix $B = \tilde{C}_N^{1/2} S_N(\Delta t) \tilde{C}_N^{-1/2}$. -/
def kssConjMatrix (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  blockConstWaveOpSqrt pbar qbar M * kssBlockMatrix p q pbar qbar M dt *
    blockConstWaveOpInvSqrt pbar qbar M

lemma kssConjMatrix_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    kssConjMatrix p q pbar qbar M dt =
      blockConstWaveOpSqrt pbar qbar M * kssBlockMatrix p q pbar qbar M dt *
        blockConstWaveOpInvSqrt pbar qbar M := rfl

/-- Fourier-space similarity-transformed matrix
$\hat{B} = (U_N \oplus U_N) B (U_N \oplus U_N)^H$. -/
def kssConjFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks
    (diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
      kssSubBlockFourier p q pbar qbar M (kssFun11 dt) *
      diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)))
    (diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
      kssSubBlockFourier p q pbar qbar M (kssFun12 dt))
    (kssSubBlockFourier p q pbar qbar M (kssFun21 dt) *
      diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)))
    (kssSubBlockFourier p q pbar qbar M (kssFun22 dt))

lemma kssConjFourier_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    kssConjFourier p q pbar qbar M dt = Matrix.fromBlocks
      (diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
        kssSubBlockFourier p q pbar qbar M (kssFun11 dt) *
        diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)))
      (diagonal (fun i ↦ (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *
        kssSubBlockFourier p q pbar qbar M (kssFun12 dt))
      (kssSubBlockFourier p q pbar qbar M (kssFun21 dt) *
        diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)))
      (kssSubBlockFourier p q pbar qbar M (kssFun22 dt)) := rfl

/-- Operator $C_N$-norm $\|S_N(\Delta t)\|_{C_N} = \|B\|_2$. -/
def cDiscOpNorm (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) : ℝ :=
  ‖kssConjMatrix p q pbar qbar M dt‖

lemma cDiscOpNorm_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    cDiscOpNorm p q pbar qbar M dt = ‖kssConjMatrix p q pbar qbar M dt‖ := rfl

/-- Gram matrix $G = B^H B$. -/
def gramMatrix (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  (kssConjMatrix p q pbar qbar M dt)ᴴ * kssConjMatrix p q pbar qbar M dt

lemma gramMatrix_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    gramMatrix p q pbar qbar M dt =
      (kssConjMatrix p q pbar qbar M dt)ᴴ * kssConjMatrix p q pbar qbar M dt := rfl

/-- Fourier-basis Gram matrix $\hat{G} = \hat{B}^H \hat{B}$. -/
def gramFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  (kssConjFourier p q pbar qbar M dt)ᴴ * kssConjFourier p q pbar qbar M dt

lemma gramFourier_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    gramFourier p q pbar qbar M dt =
      (kssConjFourier p q pbar qbar M dt)ᴴ * kssConjFourier p q pbar qbar M dt := rfl

/-- Block $(1,1)$ of $\hat{G}$ in Fourier coordinates. -/
def gramFourier11 (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) *
    ((kssSubBlockFourier p q pbar qbar M (kssFun11 dt))ᴴ *
      constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun11 dt) +
      (kssSubBlockFourier p q pbar qbar M (kssFun21 dt))ᴴ *
        kssSubBlockFourier p q pbar qbar M (kssFun21 dt)) *
    diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ))

lemma gramFourier11_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    gramFourier11 p q pbar qbar M dt =
      diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) *
        ((kssSubBlockFourier p q pbar qbar M (kssFun11 dt))ᴴ *
          constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun11 dt) +
          (kssSubBlockFourier p q pbar qbar M (kssFun21 dt))ᴴ *
            kssSubBlockFourier p q pbar qbar M (kssFun21 dt)) *
        diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) := rfl

/-- Block $(1,2)$ of $\hat{G}$ in Fourier coordinates. -/
def gramFourier12 (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) *
    ((kssSubBlockFourier p q pbar qbar M (kssFun11 dt))ᴴ *
      constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun12 dt) +
      (kssSubBlockFourier p q pbar qbar M (kssFun21 dt))ᴴ *
        kssSubBlockFourier p q pbar qbar M (kssFun22 dt))

lemma gramFourier12_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    gramFourier12 p q pbar qbar M dt =
      diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) *
        ((kssSubBlockFourier p q pbar qbar M (kssFun11 dt))ᴴ *
          constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun12 dt) +
          (kssSubBlockFourier p q pbar qbar M (kssFun21 dt))ᴴ *
            kssSubBlockFourier p q pbar qbar M (kssFun22 dt)) := rfl

/-- Block $(2,1)$ of $\hat{G}$ in Fourier coordinates. -/
def gramFourier21 (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  ((kssSubBlockFourier p q pbar qbar M (kssFun12 dt))ᴴ *
      constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun11 dt) +
      (kssSubBlockFourier p q pbar qbar M (kssFun22 dt))ᴴ *
        kssSubBlockFourier p q pbar qbar M (kssFun21 dt)) *
    diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ))

lemma gramFourier21_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    gramFourier21 p q pbar qbar M dt =
      ((kssSubBlockFourier p q pbar qbar M (kssFun12 dt))ᴴ *
          constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun11 dt) +
          (kssSubBlockFourier p q pbar qbar M (kssFun22 dt))ᴴ *
            kssSubBlockFourier p q pbar qbar M (kssFun21 dt)) *
        diagonal (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) := rfl

/-- Block $(2,2)$ of $\hat{G}$ in Fourier coordinates. -/
def gramFourier22 (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  (kssSubBlockFourier p q pbar qbar M (kssFun12 dt))ᴴ *
    constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun12 dt) +
    (kssSubBlockFourier p q pbar qbar M (kssFun22 dt))ᴴ *
      kssSubBlockFourier p q pbar qbar M (kssFun22 dt)

lemma gramFourier22_def (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ) :
    gramFourier22 p q pbar qbar M dt =
      (kssSubBlockFourier p q pbar qbar M (kssFun12 dt))ᴴ *
        constWaveDiag pbar qbar M * kssSubBlockFourier p q pbar qbar M (kssFun12 dt) +
        (kssSubBlockFourier p q pbar qbar M (kssFun22 dt))ᴴ *
          kssSubBlockFourier p q pbar qbar M (kssFun22 dt) := rfl

private lemma diag_sqrt_mul_self_eq_constWaveDiag {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) :
    (diagonal (fun i : Fin (gridSize M) ↦
        (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)))ᴴ *
      diagonal (fun i : Fin (gridSize M) ↦
        (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) =
      constWaveDiag pbar qbar M := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, constWaveDiag_def]
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1; exact Real.mul_self_sqrt (kssNode_pos hp hq _).le
  · simp [hij]

private lemma diag_invSqrt_herm {pbar qbar : ℝ} (M : ℕ) :
    (diagonal (fun i : Fin (gridSize M) ↦
      ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)))ᴴ =
      diagonal (fun i : Fin (gridSize M) ↦
        ((Real.sqrt (kssNode pbar qbar (waveFreq M i)))⁻¹ : ℂ)) := by
  rw [diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]

lemma gramFourier_eq_fromBlocks (p q : AddCircle (2 * π) → ℝ) {pbar qbar : ℝ} (hp : 0 ≤ pbar)
    (hq : 0 < qbar) (M : ℕ) (dt : ℝ) :
    gramFourier p q pbar qbar M dt =
      Matrix.fromBlocks (gramFourier11 p q pbar qbar M dt) (gramFourier12 p q pbar qbar M dt)
        (gramFourier21 p q pbar qbar M dt) (gramFourier22 p q pbar qbar M dt) := by
  rw [gramFourier_def, kssConjFourier_def, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_mul]
  have hs := diag_sqrt_mul_self_eq_constWaveDiag hp hq M
  have hi := diag_invSqrt_herm (pbar := pbar) (qbar := qbar) M
  rw [hi]
  congr 1
  · rw [gramFourier11_def, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((diagonal _)ᴴ) (diagonal _), hs]
    · simp only [Matrix.mul_assoc]
  · rw [gramFourier12_def, Matrix.mul_add]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((diagonal _)ᴴ) (diagonal _), hs]
    · simp only [Matrix.mul_assoc]
  · rw [gramFourier21_def, Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((diagonal _)ᴴ) (diagonal _), hs]
    · simp only [Matrix.mul_assoc]
  · rw [gramFourier22_def]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((diagonal _)ᴴ) (diagonal _), hs]

/-- Unitary block DFT matrix `diag(U_N, U_N)`. -/
def blockDftModeMatrix (M : ℕ) :
    Matrix (Fin (gridSize M) ⊕ Fin (gridSize M)) (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
  Matrix.fromBlocks (dftModeMatrix M) 0 0 (dftModeMatrix M)

lemma blockDftModeMatrix_def (M : ℕ) : blockDftModeMatrix M =
    Matrix.fromBlocks (dftModeMatrix M) 0 0 (dftModeMatrix M) := rfl

lemma blockDftModeMatrix_mem_unitaryGroup (M : ℕ) [NeZero M] :
    blockDftModeMatrix M ∈ Matrix.unitaryGroup (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, blockDftModeMatrix_def,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp [dftModeMatrix_conjTranspose_mul_self, Matrix.fromBlocks_one]

lemma kssConjMatrix_eq_conj_kssConjFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ)
    (M : ℕ) [NeZero M] (dt : ℝ) :
    kssConjMatrix p q pbar qbar M dt =
      (blockDftModeMatrix M)ᴴ * kssConjFourier p q pbar qbar M dt * blockDftModeMatrix M := by
  rw [kssConjMatrix_def, blockConstWaveOpSqrt_def, blockConstWaveOpInvSqrt_def,
    kssBlockMatrix_def, blockDftModeMatrix_def, kssConjFourier_def]
  simp only [kssSubBlock_def, constWaveOpSqrt_def, constWaveOpInvSqrt_def,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hU := dftModeMatrix_mul_conjTranspose M
  have hU1 : ∀ A : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ,
      dftModeMatrix M * ((dftModeMatrix M)ᴴ * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hU1]

lemma gramMatrix_eq_conj_gramFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ)
    (M : ℕ) [NeZero M] (dt : ℝ) :
    gramMatrix p q pbar qbar M dt =
      (blockDftModeMatrix M)ᴴ * gramFourier p q pbar qbar M dt * blockDftModeMatrix M := by
  rw [gramMatrix_def, gramFourier_def, kssConjMatrix_eq_conj_kssConjFourier]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 1
  have hU := Matrix.mem_unitaryGroup_iff.mp (blockDftModeMatrix_mem_unitaryGroup M)
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [← Matrix.mul_assoc (blockDftModeMatrix M), hU, Matrix.one_mul]

/-- The $C_N$-operator norm of `S_N(Δt)` equals the $\ell^2$ operator norm of
`kssConjFourier`. -/
lemma cDiscOpNorm_eq_norm_kssConjFourier (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ)
    (M : ℕ) [NeZero M] (dt : ℝ) :
    cDiscOpNorm p q pbar qbar M dt = ‖kssConjFourier p q pbar qbar M dt‖ := by
  rw [cDiscOpNorm_def, kssConjMatrix_eq_conj_kssConjFourier]
  have hU_mem : blockDftModeMatrix M ∈
      Matrix.unitaryGroup (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
    blockDftModeMatrix_mem_unitaryGroup M
  have hUh_mem : (blockDftModeMatrix M)ᴴ ∈
      Matrix.unitaryGroup (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simpa [Matrix.star_eq_conjTranspose] using h
  let U : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨blockDftModeMatrix M, hU_mem⟩
  let Uh : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨(blockDftModeMatrix M)ᴴ, hUh_mem⟩
  let B := kssConjFourier p q pbar qbar M dt
  let Bconj := (blockDftModeMatrix M)ᴴ * B * blockDftModeMatrix M
  have heq : ∀ x, Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
      Bconj x = Uh (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) B (U x)) := fun x ↦ by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change Bconj *ᵥ x.ofLp = (blockDftModeMatrix M)ᴴ *ᵥ (B *ᵥ (blockDftModeMatrix M *ᵥ x.ofLp))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.cstar_norm_def (A := Bconj), Matrix.cstar_norm_def (A := B)]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [heq x, Uh.norm_map]
    exact ((Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) B).le_opNorm (U x)).trans_eq
      (by rw [U.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy : ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) B y‖ =
        ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) Bconj (U.symm y)‖ := by
      rw [heq (U.symm y), U.apply_symm_apply, Uh.norm_map]
    rw [hy]
    exact ((Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) Bconj).le_opNorm (U.symm y)).trans_eq
      (by rw [U.symm.norm_map])

private lemma isHermitian_l2_opNorm_le_of_row_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ j, ‖G i j‖ ≤ R) : ‖G‖ ≤ R := by
  by_cases hne : IsEmpty ι
  · rw [Matrix.cstar_norm_def (A := G)]
    refine ContinuousLinearMap.opNorm_le_bound _ hR fun x ↦ ?_
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  have : Nonempty ι := not_isEmpty_iff.mp hne
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hG]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun k ↦ ?_
  set v : EuclideanSpace ℂ ι := hG.eigenvectorBasis k
  have hv_ne : v ≠ 0 := hG.eigenvectorBasis.orthonormal.ne_zero k
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun r ↦ ‖v r‖) Finset.univ_nonempty
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    have h0 : ∀ r, v r = 0 := fun r ↦ norm_le_zero_iff.mp (by
      calc ‖v r‖ ≤ ‖v i‖ := hi r (Finset.mem_univ r)
        _ ≤ 0 := not_lt.mp hle)
    exact hv_ne (WithLp.ofLp_injective 2 (funext h0))
  have heig := congr_fun (hG.mulVec_eigenvectorBasis k) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
  have hmul : ‖hG.eigenvalues k‖ * ‖v i‖ ≤ (∑ j, ‖G i j‖) * ‖v i‖ := by
    calc ‖hG.eigenvalues k‖ * ‖v i‖
        = ‖((hG.eigenvalues k : ℂ) * v i)‖ := by rw [norm_mul, Complex.norm_real]
      _ = ‖hG.eigenvalues k • (hG.eigenvectorBasis k).ofLp i‖ := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]; rfl
      _ = ‖∑ j, G i j * v j‖ := by rw [← heig]
      _ ≤ ∑ j, ‖G i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖G i j‖ * ‖v i‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j, ‖G i j‖) * ‖v i‖ := by rw [← Finset.sum_mul]
  exact (le_of_mul_le_mul_right hmul hvi_pos).trans (hrow i)

lemma cDiscOpNorm_sq_le_l1_inf (p q : AddCircle (2 * π) → ℝ) {pbar qbar : ℝ}
    (hp : 0 ≤ pbar) (hq : 0 < qbar) (M : ℕ) [NeZero M] (dt : ℝ)
    {R₁₁ R₁₂ R₂₁ R₂₂ : ℝ}
    (h11 : ∀ i, ∑ j, ‖gramFourier11 p q pbar qbar M dt i j‖ ≤ R₁₁)
    (h12 : ∀ i, ∑ j, ‖gramFourier12 p q pbar qbar M dt i j‖ ≤ R₁₂)
    (h21 : ∀ i, ∑ j, ‖gramFourier21 p q pbar qbar M dt i j‖ ≤ R₂₁)
    (h22 : ∀ i, ∑ j, ‖gramFourier22 p q pbar qbar M dt i j‖ ≤ R₂₂) :
    (cDiscOpNorm p q pbar qbar M dt) ^ 2 ≤ max (R₁₁ + R₁₂) (R₂₁ + R₂₂) := by
  have hR : 0 ≤ max (R₁₁ + R₁₂) (R₂₁ + R₂₂) := by
    have h00 : 0 ≤ R₁₁ + R₁₂ := by
      have hi : Fin (gridSize M) := ⟨0, Nat.pos_of_ne_zero (neZero_gridSize M).ne⟩
      calc (0 : ℝ) ≤ ∑ j, ‖gramFourier11 p q pbar qbar M dt hi j‖ +
          ∑ j, ‖gramFourier12 p q pbar qbar M dt hi j‖ := by positivity
        _ ≤ R₁₁ + R₁₂ := add_le_add (h11 hi) (h12 hi)
    exact le_max_of_le_left h00
  have hGh : (gramFourier p q pbar qbar M dt).IsHermitian := by
    rw [gramFourier_def]; exact Matrix.isHermitian_conjTranspose_mul_self _
  have : Nonempty (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (neZero_gridSize M).ne⟩⟩
  have hB2 : ‖kssConjFourier p q pbar qbar M dt‖ ^ 2 = ‖gramFourier p q pbar qbar M dt‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self (A := kssConjFourier p q pbar qbar M dt),
      gramFourier_def]
  rw [cDiscOpNorm_eq_norm_kssConjFourier, hB2]
  refine isHermitian_l2_opNorm_le_of_row_sum_le hGh hR fun r ↦ ?_
  rw [gramFourier_eq_fromBlocks p q hp hq M dt, Fintype.sum_sum_type]
  rcases r with i | i
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    exact (add_le_add (h11 i) (h12 i)).trans (le_max_left _ _)
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    exact (add_le_add (h21 i) (h22 i)).trans (le_max_right _ _)

/-- The $C_N$-operator norm bounds the $C_N$-norm of `S_N(Δt) w` on any grid vector `w`. -/
lemma cDiscNorm_kssBlockMatrix_mulVec_le (p q : AddCircle (2 * π) → ℝ) {pbar qbar : ℝ}
    (hp : 0 ≤ pbar) (hq : 0 < qbar) (M : ℕ) [NeZero M] (dt : ℝ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNorm pbar qbar M (WithLp.toLp 2 ((kssBlockMatrix p q pbar qbar M dt) *ᵥ w.ofLp)) ≤
      cDiscOpNorm p q pbar qbar M dt * cDiscNorm pbar qbar M w := by
  have hmul2 : blockConstWaveOpInvSqrt pbar qbar M * blockConstWaveOpSqrt pbar qbar M = 1 := by
    rw [blockConstWaveOpSqrt_def, blockConstWaveOpInvSqrt_def, Matrix.fromBlocks_multiply]
    simp [constWaveOpInvSqrt_mul_sqrt hp hq M, Matrix.fromBlocks_one]
  set C12 := blockConstWaveOpSqrt pbar qbar M
  set C12i := blockConstWaveOpInvSqrt pbar qbar M
  set S := kssBlockMatrix p q pbar qbar M dt
  have hvec : C12.toEuclideanLin (WithLp.toLp 2 (S *ᵥ w.ofLp)) =
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (kssConjMatrix p q pbar qbar M dt)
        (C12.toEuclideanLin w) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, kssConjMatrix_def]
    change C12 *ᵥ (S *ᵥ w.ofLp) = (C12 * S * C12i) *ᵥ (C12 *ᵥ w.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (C12 * S), hmul2,
      Matrix.mul_one]
  rw [cDiscNorm_def, cDiscNorm_def, hvec]
  calc ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (kssConjMatrix p q pbar qbar M dt)
          (C12.toEuclideanLin w)‖
      ≤ ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (kssConjMatrix p q pbar qbar M dt)‖ *
          ‖C12.toEuclideanLin w‖ := ContinuousLinearMap.le_opNorm _ _
    _ = cDiscOpNorm p q pbar qbar M dt * ‖C12.toEuclideanLin w‖ := by
          rw [← Matrix.cstar_norm_def (A := kssConjMatrix p q pbar qbar M dt), cDiscOpNorm_def]

end DiscreteNormAndGram

/-! ### 2. Bandlimited Periodic Functions and Continuous Sobolev Spaces -/

section ContinuousCarriers

/-- Bandlimited periodic function: $\hat{f}(\omega) = 0$ for $|\omega| > \omega_{\max}$. -/
def IsBandLimited (ωmax : ℕ) (f : AddCircle (2 * π) → ℝ) : Prop :=
  ∀ ω : ℤ, (ωmax : ℤ) < |ω| → fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) ω = 0

lemma isBandLimited_def (ωmax : ℕ) (f : AddCircle (2 * π) → ℝ) :
    IsBandLimited ωmax f ↔
      ∀ ω : ℤ, (ωmax : ℤ) < |ω| → fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) ω = 0 :=
  Iff.rfl

/-- Mean value $\bar{f} = \frac{1}{2\pi} \int_0^{2\pi} f(x)\,dx$ on the circle. -/
def meanCoeff (f : AddCircle (2 * π) → ℝ) : ℝ :=
  (fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) 0).re

lemma meanCoeff_def (f : AddCircle (2 * π) → ℝ) :
    meanCoeff f = (fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) 0).re := rfl

lemma ofReal_meanCoeff_eq_fourierCoeff_zero (f : AddCircle (2 * π) → ℝ)
    (hf_int : MeasureTheory.Integrable f AddCircle.haarAddCircle) :
    (meanCoeff f : ℂ) = fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) 0 := by
  have h0 : fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) 0 =
      ∫ x : AddCircle (2 * π), (f x : ℂ) ∂AddCircle.haarAddCircle := by
    simp [fourierCoeff]
  have him : (fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) 0).im = 0 := by
    rw [h0]
    have hre : (∫ x : AddCircle (2 * π), (f x : ℂ) ∂AddCircle.haarAddCircle) =
        ((∫ x : AddCircle (2 * π), f x ∂AddCircle.haarAddCircle : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf_int
    rw [hre, Complex.ofReal_im]
  exact Complex.ext rfl him.symm

lemma meanCoeff_pos_of_nonneg {f : AddCircle (2 * π) → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) (hx0 : ∃ x, 0 < f x) : 0 < meanCoeff f := by
  have hint : MeasureTheory.Integrable f AddCircle.haarAddCircle :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) 0 =
      ((∫ x : AddCircle (2 * π), f x ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    simpa [fourierCoeff] using Complex.ofRealCLM.integral_comp_comm hint
  rw [meanCoeff_def, h1, Complex.ofReal_re]
  obtain ⟨x₀, hx₀⟩ := hx0
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hint).mpr ?_
  have hopen : IsOpen (Function.support f) := isOpen_ne_fun hf_cont continuous_const
  exact hopen.measure_pos AddCircle.haarAddCircle ⟨x₀, hx₀.ne'⟩

/-- Fluctuation part $\tilde{f}(x) = f(x) - \bar{f}$. -/
def fluctPart (f : AddCircle (2 * π) → ℝ) (x : AddCircle (2 * π)) : ℝ :=
  f x - meanCoeff f

lemma fluctPart_def (f : AddCircle (2 * π) → ℝ) :
    fluctPart f = fun x ↦ f x - meanCoeff f := rfl

@[simp] lemma fluctPart_apply (f : AddCircle (2 * π) → ℝ) (x : AddCircle (2 * π)) :
    fluctPart f x = f x - meanCoeff f := rfl

lemma fourierCoeff_fluctPart_zero (f : AddCircle (2 * π) → ℝ) (hf_cont : Continuous f) :
    fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart f x : ℂ)) 0 = 0 := by
  have hint : MeasureTheory.Integrable f AddCircle.haarAddCircle :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint1 : MeasureTheory.Integrable (fun x : AddCircle (2 * π) ↦ (f x : ℂ))
      AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp hf_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : MeasureTheory.Integrable (fun _ : AddCircle (2 * π) ↦ (meanCoeff f : ℂ))
      AddCircle.haarAddCircle :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (fun x : AddCircle (2 * π) ↦ (fluctPart f x : ℂ)) =
      (fun x ↦ (f x : ℂ)) + -(fun _ ↦ (meanCoeff f : ℂ)) := by ext x; simp [sub_eq_add_neg]
  rw [hsub, fourierCoeff.add hint1 hint2.neg]
  have hc : fourierCoeff (-(fun _ : AddCircle (2 * π) ↦ (meanCoeff f : ℂ))) 0 =
      -(meanCoeff f : ℂ) := by
    change fourierCoeff (fun _ : AddCircle (2 * π) ↦ -(meanCoeff f : ℂ)) 0 = -(meanCoeff f : ℂ)
    simp [fourierCoeff_const]
  rw [Pi.add_apply, hc, ← ofReal_meanCoeff_eq_fourierCoeff_zero f hint, add_neg_cancel]

lemma fourierCoeff_fluctPart_of_ne_zero (f : AddCircle (2 * π) → ℝ) (hf_cont : Continuous f)
    {ω : ℤ} (hω : ω ≠ 0) :
    fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart f x : ℂ)) ω =
      fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) ω := by
  have hint1 : MeasureTheory.Integrable (fun x : AddCircle (2 * π) ↦ (f x : ℂ))
      AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp hf_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : MeasureTheory.Integrable (fun _ : AddCircle (2 * π) ↦ (meanCoeff f : ℂ))
      AddCircle.haarAddCircle :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (fun x : AddCircle (2 * π) ↦ (fluctPart f x : ℂ)) =
      (fun x ↦ (f x : ℂ)) + -(fun _ ↦ (meanCoeff f : ℂ)) := by ext x; simp [sub_eq_add_neg]
  rw [hsub, fourierCoeff.add hint1 hint2.neg]
  have hc : fourierCoeff (-(fun _ : AddCircle (2 * π) ↦ (meanCoeff f : ℂ))) ω = 0 := by
    change fourierCoeff (fun _ : AddCircle (2 * π) ↦ -(meanCoeff f : ℂ)) ω = 0
    simp [fourierCoeff_const, hω.symm]
  rw [Pi.add_apply, hc, add_zero]

/-- Periodic Sobolev state space $H_p^{m+1}([0,2\pi]) \times H_p^m([0,2\pi])$ on
`TauCeti.CircleSobolev`. -/
abbrev WaveState (m : ℝ) : Type :=
  TauCeti.CircleSobolev (m + 1) ℂ × TauCeti.CircleSobolev m ℂ

/-- Squared continuous $C$-norm
$\| (u, v) \|_C^2 = 2\pi \sum_{k \in \mathbb{Z}} ((\bar{p} k^2 + \bar{q}) |\hat{u}_k|^2 +
|\hat{v}_k|^2)$. -/
def cContNormSq (pbar qbar : ℝ) (w : WaveState 0) : ℝ :=
  2 * π *
    (pbar * ‖TauCeti.CircleSobolev.derivative (2 * π)
        (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) w.1‖ ^ 2 +
      qbar * ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) w.1‖ ^ 2 +
        ‖w.2‖ ^ 2)

lemma cContNormSq_def (pbar qbar : ℝ) (w : WaveState 0) : cContNormSq pbar qbar w =
    2 * π *
      (pbar * ‖TauCeti.CircleSobolev.derivative (2 * π)
          (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) w.1‖ ^ 2 +
        qbar * ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) w.1‖ ^ 2 +
          ‖w.2‖ ^ 2) := rfl

/-- Continuous $C$-norm $\| (u, v) \|_C$ induced by $C = -\bar{p}\partial_{xx} + \bar{q}I$. -/
def cContNorm (pbar qbar : ℝ) (w : WaveState 0) : ℝ :=
  Real.sqrt (cContNormSq pbar qbar w)

lemma cContNorm_def (pbar qbar : ℝ) (w : WaveState 0) :
    cContNorm pbar qbar w = Real.sqrt (cContNormSq pbar qbar w) := rfl

lemma cContNorm_nonneg (pbar qbar : ℝ) (w : WaveState 0) : 0 ≤ cContNorm pbar qbar w :=
  Real.sqrt_nonneg _

lemma cContNormSq_nonneg {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar) (w : WaveState 0) :
    0 ≤ cContNormSq pbar qbar w := by
  rw [cContNormSq]
  have hpi : 0 ≤ 2 * π := by positivity
  have h1 : 0 ≤ pbar * ‖TauCeti.CircleSobolev.derivative (2 * π)
      (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) w.1‖ ^ 2 := mul_nonneg hp (sq_nonneg _)
  have h2 : 0 ≤ qbar * ‖TauCeti.CircleSobolev.inclusion
      (by norm_num : (0 : ℝ) ≤ 0 + 1) w.1‖ ^ 2 := mul_nonneg hq (sq_nonneg _)
  have h3 : 0 ≤ ‖w.2‖ ^ 2 := sq_nonneg _
  exact mul_nonneg hpi (add_nonneg (add_nonneg h1 h2) h3)

lemma cContNorm_sq {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 ≤ qbar) (w : WaveState 0) :
    cContNorm pbar qbar w ^ 2 = cContNormSq pbar qbar w :=
  Real.sq_sqrt (cContNormSq_nonneg hp hq w)

lemma cContNormSq_eq_tsum (pbar qbar : ℝ) (w : WaveState 0) :
    cContNormSq pbar qbar w =
      2 * π * ∑' k : ℤ, (kssNode pbar qbar k * ‖w.1.coeff k‖ ^ 2 + ‖w.2.coeff k‖ ^ 2) := by
  rw [cContNormSq]
  have h1 := (TauCeti.CircleSobolev.hasSum_norm_sq
    (TauCeti.CircleSobolev.derivative (2 * π)
      (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) w.1)).mul_left pbar
  have h2 := (TauCeti.CircleSobolev.hasSum_norm_sq
    (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) w.1)).mul_left qbar
  have h3 := TauCeti.CircleSobolev.hasSum_norm_sq w.2
  have hsum := (h1.add h2).add h3
  have hcongr : (fun k : ℤ ↦
      pbar * (TauCeti.CircleSobolev.weight (2 * 0) k *
        ‖(TauCeti.CircleSobolev.derivative (2 * π)
          (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1) w.1).coeff k‖ ^ 2) +
      qbar * (TauCeti.CircleSobolev.weight (2 * 0) k *
        ‖(TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) w.1).coeff k‖ ^ 2) +
      TauCeti.CircleSobolev.weight (2 * 0) k * ‖w.2.coeff k‖ ^ 2) =
      fun k : ℤ ↦ kssNode pbar qbar k * ‖w.1.coeff k‖ ^ 2 + ‖w.2.coeff k‖ ^ 2 := by
    ext k
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul,
      TauCeti.CircleSobolev.coeff_derivative, TauCeti.CircleSobolev.coeff_inclusion, smul_eq_mul,
      norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_intCast, kssNode_def]
    have hnorm : 2 * ‖π‖ * 1 * |(k : ℝ)| / (‖(2 : ℝ)‖ * ‖π‖) = |(k : ℝ)| := by
      have hpi_ne : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr Real.pi_ne_zero
      rw [Real.norm_ofNat, mul_one]
      field_simp [hpi_ne]
    calc pbar * (2 * ‖π‖ * 1 * |(k : ℝ)| / (‖(2 : ℝ)‖ * ‖π‖) * ‖w.1.coeff k‖) ^ 2 +
          qbar * ‖w.1.coeff k‖ ^ 2 + ‖w.2.coeff k‖ ^ 2
        = pbar * (|(k : ℝ)| * ‖w.1.coeff k‖) ^ 2 +
            qbar * ‖w.1.coeff k‖ ^ 2 + ‖w.2.coeff k‖ ^ 2 := by rw [hnorm]
      _ = (pbar * (k : ℝ) ^ 2 + qbar) * ‖w.1.coeff k‖ ^ 2 + ‖w.2.coeff k‖ ^ 2 := by
            rw [mul_pow, sq_abs]; ring
  rw [hcongr] at hsum
  rw [hsum.tsum_eq]

/-- Project a state in `WaveState m` (`m ≥ 0`) down to the $C$-norm energy space `WaveState 0`. -/
def toEnergyState {m : ℝ} (hm : 0 ≤ m) (w : WaveState m) : WaveState 0 :=
  (TauCeti.CircleSobolev.inclusion (by linarith : (0 : ℝ) + 1 ≤ m + 1) w.1,
    TauCeti.CircleSobolev.inclusion hm w.2)

@[simp] lemma toEnergyState_fst {m : ℝ} (hm : 0 ≤ m) (w : WaveState m) :
    (toEnergyState hm w).1 =
      TauCeti.CircleSobolev.inclusion (by linarith : (0 : ℝ) + 1 ≤ m + 1) w.1 := rfl

@[simp] lemma toEnergyState_snd {m : ℝ} (hm : 0 ≤ m) (w : WaveState m) :
    (toEnergyState hm w).2 = TauCeti.CircleSobolev.inclusion hm w.2 := rfl

end ContinuousCarriers

end Papers.arxiv_2301_08316

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v2),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2307_09232.ChannelModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# MUSIC Direction-of-Arrival Estimation and Vandermonde Identifiability

This module formalizes Section III.A of Meng Hua et al., *"Intelligent Reflecting Surface Assisted
Localization: Performance Analysis and Algorithm Design"* (`arXiv:2307.09232v2`), proving:
1. Stacked frame-sensor received signal matrix `Y(t)` (Eq. (24)) and sample autocorrelation
   matrix `R_Y = (1 / N_f) Y Y^H` (Eq. (25)), including Hermitian positive semidefiniteness and
   rank-1 noiseless eigenvalue characterization.
2. Spectral signal/noise subspace decomposition `R_Y = U_s Σ_s U_s^H + U_n Σ_n U_n^H` (Eq. (26)),
   projector completeness `U_s U_s^H + U_n U_n^H = I`, and exact noiseless subspace orthogonality
   `R_Y U_n = 0`.
3. MUSIC null-spectrum `b_s^H(μ) U_n U_n^H b_s(μ)` and spatial pseudospectrum (Eq. (27)),
Vandermonde linear independence of ULA steering vectors on
   `|μ_i - μ_j| < 2`, endfire sharpness at `|μ₁ - μ₂| = 2`, and exact noiseless DoA uniqueness.

## Main declarations

- `Papers.arxiv_2307_09232.stackedEchoMatrix`,
  `Papers.arxiv_2307_09232.noiselessStackedMatrix`,
  `Papers.arxiv_2307_09232.sampleAutocorr`,
  `Papers.arxiv_2307_09232.sampleAutocorr_noiseless_eigenvalues₀`: stacked echo matrix and
  sample autocorrelation spectrum.
- `Papers.arxiv_2307_09232.musicSignalMatrix`,
  `Papers.arxiv_2307_09232.musicNoiseSubspace`,
  `Papers.arxiv_2307_09232.sampleAutocorr_noiseless_spectral_decomp`,
  `Papers.arxiv_2307_09232.musicNullSpectrum`,
  `Papers.arxiv_2307_09232.musicSpectrum`: spectral subspaces and MUSIC spectra.
- `Papers.arxiv_2307_09232.linearIndependent_ulaSteering`,
  `Papers.arxiv_2307_09232.ulaSteering_one_eq_smul_neg_one`,
  `Papers.arxiv_2307_09232.musicNullSpectrum_noiseless_eq_zero_iff`,
  `Papers.arxiv_2307_09232.musicNullSpectrum_noiseless_eq_zero_iff_of_Ioo_Icc`: Vandermonde
  identifiability and exact MUSIC DoA uniqueness on `[-1, 1]`.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v2`),
  Section III.A (`\label{target_direction}`, lines 289–320).

## Formalization notes

No source discrepancies in this module; see `## Formalization Notes` in
`Papers/arxiv_2307_09232/README.md` for discrepancies in other sections.
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open scoped Matrix ComplexOrder

private lemma star_mul_self_eq_norm_sq_music (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_norm_sq_music (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq_music]

private lemma mulVec_vecMulVec_eq {m n : Type*} [Fintype n] (w : m → ℂ) (v u : n → ℂ) :
    Matrix.vecMulVec w v *ᵥ u = (v ⬝ᵥ u) • w := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_ulaSteering_self (M : ℕ) (μ : ℝ) :
    star (ulaSteering M μ) ⬝ᵥ ulaSteering M μ = (M : ℂ) := by
  rw [dotProduct]; exact ulaSteering_inner_self M μ

/-! ### 1. Stacked Signal Matrix and Sample Autocorrelation -/

/-- Stacked `N_s × N_f` received signal matrix whose `n`-th column is the frame-`n` echo vector
`y n` across `N_s` sensors. -/
def stackedEchoMatrix (Ns Nf : ℕ) (y : Fin Nf → Fin Ns → ℂ) : Matrix (Fin Ns) (Fin Nf) ℂ :=
  Matrix.of fun i n ↦ y n i

theorem stackedEchoMatrix_def (Ns Nf : ℕ) (y : Fin Nf → Fin Ns → ℂ) :
    stackedEchoMatrix Ns Nf y = Matrix.of fun i n ↦ y n i := rfl

@[simp] theorem stackedEchoMatrix_apply (Ns Nf : ℕ) (y : Fin Nf → Fin Ns → ℂ)
    (i : Fin Ns) (n : Fin Nf) : stackedEchoMatrix Ns Nf y i n = y n i := rfl

/-- Noiseless frame-by-frame scalar channel gain
`c(n) = β_target * (b_r^T(μ_I2U) Θ(n) b_r(μ_B2I^A)) * s(t - τ_tot)` across `N_f` frames. -/
noncomputable def noiselessFrameGain (Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : Fin Nf → ℂ :=
  fun n ↦ βtarget * irsCascadedGain Nr (θ n) μI2U μB2IA * sVal

theorem noiselessFrameGain_def (Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal =
      fun n ↦ βtarget * irsCascadedGain Nr (θ n) μI2U μB2IA * sVal := rfl

@[simp] theorem noiselessFrameGain_apply (Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) (n : Fin Nf) :
    noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal n =
      βtarget * irsCascadedGain Nr (θ n) μI2U μB2IA * sVal := rfl

/-- Noiseless stacked `N_s × N_f` received echo matrix `Ȳ(t)` formed from `noiselessEchoSignal`. -/
noncomputable def noiselessStackedMatrix (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) : Matrix (Fin Ns) (Fin Nf) ℂ :=
  stackedEchoMatrix Ns Nf fun n ↦ noiselessEchoSignal Ns Nr βtarget (θ n) μI2U μB2IA sVal

theorem noiselessStackedMatrix_def (Ns Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal =
      stackedEchoMatrix Ns Nf fun n ↦
        noiselessEchoSignal Ns Nr βtarget (θ n) μI2U μB2IA sVal := rfl

@[simp] theorem noiselessStackedMatrix_apply (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) (i : Fin Ns) (n : Fin Nf) :
    noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal i n =
      noiselessEchoSignal Ns Nr βtarget (θ n) μI2U μB2IA sVal i := rfl

/-- Rank-1 outer-product factorization of the noiseless stacked signal matrix (Eq. (24)):
`Ȳ(t) = b_s(μ_I2U) c^T`. -/
theorem noiselessStackedMatrix_eq_vecMulVec (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) :
    noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal =
      Matrix.vecMulVec (ulaSteering Ns μI2U)
        (noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal) := by
  ext i n; simp only [noiselessStackedMatrix_apply, noiselessEchoSignal_apply,
    Matrix.vecMulVec_apply, noiselessFrameGain_apply]; ring

/-- Additive-noise stacked signal model `Y(t) = b_s(μ_I2U) c^T + N(t)` (Eq. (24)). -/
theorem stackedEchoMatrix_add_noise (Ns Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) (N : Matrix (Fin Ns) (Fin Nf) ℂ) :
    stackedEchoMatrix Ns Nf
        (fun n i ↦ noiselessEchoSignal Ns Nr βtarget (θ n) μI2U μB2IA sVal i + N i n) =
      Matrix.vecMulVec (ulaSteering Ns μI2U)
        (noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal) + N := by
  ext i n; simp only [stackedEchoMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    noiselessEchoSignal_apply, noiselessFrameGain_apply]; ring

/-- Sample autocorrelation matrix `R_Y = (1 / N_f) Y Y^H` (Eq. (25)).
Totalized to `0` when `N_f = 0`. -/
noncomputable def sampleAutocorr (Ns Nf : ℕ) (Y : Matrix (Fin Ns) (Fin Nf) ℂ) :
    Matrix (Fin Ns) (Fin Ns) ℂ := (((1 / (Nf : ℝ)) : ℝ) : ℂ) • (Y * Yᴴ)

theorem sampleAutocorr_def (Ns Nf : ℕ) (Y : Matrix (Fin Ns) (Fin Nf) ℂ) :
    sampleAutocorr Ns Nf Y = (((1 / (Nf : ℝ)) : ℝ) : ℂ) • (Y * Yᴴ) := rfl

theorem sampleAutocorr_eq_one_div (Ns Nf : ℕ) (Y : Matrix (Fin Ns) (Fin Nf) ℂ) :
    sampleAutocorr Ns Nf Y = (1 / (Nf : ℂ)) • (Y * Yᴴ) := by
  rw [sampleAutocorr_def]; congr 1; push_cast; rfl

@[simp] theorem sampleAutocorr_apply (Ns Nf : ℕ) (Y : Matrix (Fin Ns) (Fin Nf) ℂ)
    (i j : Fin Ns) : sampleAutocorr Ns Nf Y i j = (((1 / (Nf : ℝ)) : ℝ) : ℂ) * (Y * Yᴴ) i j := rfl

/-- Total squared noiseless frame gain `∑ n, ‖c(n)‖^2`. -/
noncomputable def noiselessFramePower (Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : ℝ :=
  ∑ n : Fin Nf, ‖noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal n‖ ^ 2

theorem noiselessFramePower_def (Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal =
      ∑ n : Fin Nf, ‖noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal n‖ ^ 2 := rfl

theorem noiselessFramePower_nonneg (Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) : 0 ≤ noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `R_Y` is positive semidefinite for any received signal matrix `Y`. -/
theorem sampleAutocorr_posSemidef (Ns Nf : ℕ) (Y : Matrix (Fin Ns) (Fin Nf) ℂ) :
    (sampleAutocorr Ns Nf Y).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose Y).smul (by positivity)

/-- `R_Y` is Hermitian for any received signal matrix `Y`. -/
theorem sampleAutocorr_isHermitian (Ns Nf : ℕ) (Y : Matrix (Fin Ns) (Fin Nf) ℂ) :
    (sampleAutocorr Ns Nf Y).IsHermitian := (sampleAutocorr_posSemidef Ns Nf Y).isHermitian

/-- Rank-1 outer-product form of the noiseless sample autocorrelation matrix:
`R_Ȳ = ((∑ n, ‖c(n)‖^2) / N_f) • b_s(μ_I2U) b_s^H(μ_I2U)`. -/
theorem sampleAutocorr_noiseless_eq_smul_vecMulVec (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) :
    sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal) =
      (((noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal / (Nf : ℝ) : ℝ) : ℂ)) •
        Matrix.vecMulVec (ulaSteering Ns μI2U) (star (ulaSteering Ns μI2U)) := by
  ext i j
  simp only [sampleAutocorr_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    noiselessStackedMatrix_eq_vecMulVec, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply, star_mul]
  have hterm : ∀ n : Fin Nf, ulaSteering Ns μI2U i *
      noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal n *
      (star (noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal n) *
        star (ulaSteering Ns μI2U j)) =
      ((‖noiselessFrameGain Nr Nf βtarget θ μI2U μB2IA sVal n‖ ^ 2 : ℝ) : ℂ) *
        (ulaSteering Ns μI2U i * star (ulaSteering Ns μI2U j)) :=
    fun n ↦ by rw [← mul_star_self_eq_norm_sq_music]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, ← noiselessFramePower_def]; push_cast
  ring

/-- Action of the noiseless sample autocorrelation matrix on any vector `u : Fin Ns → ℂ`. -/
theorem sampleAutocorr_noiseless_mulVec_eq (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) (u : Fin Ns → ℂ) :
    sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal) *ᵥ u =
      (((noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal / (Nf : ℝ) : ℝ) : ℂ) *
          (star (ulaSteering Ns μI2U) ⬝ᵥ u)) • ulaSteering Ns μI2U := by
  rw [sampleAutocorr_noiseless_eq_smul_vecMulVec, Matrix.smul_mulVec, mulVec_vecMulVec_eq,
    smul_smul]

/-- `b_s(μ_I2U)` is an eigenvector of the noiseless autocorrelation matrix with eigenvalue
`N_s * ‖c‖^2 / N_f`. -/
theorem sampleAutocorr_noiseless_mulVec_steering (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) :
    sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal) *ᵥ
        ulaSteering Ns μI2U =
      (((Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal /
        (Nf : ℝ) : ℝ) : ℂ) • ulaSteering Ns μI2U := by
  rw [sampleAutocorr_noiseless_mulVec_eq, dotProduct_ulaSteering_self]; congr 1; push_cast; ring

/-- Every vector orthogonal to `b_s(μ_I2U)` lies in `ker R_Ȳ`. -/
theorem sampleAutocorr_noiseless_mulVec_orth {Ns Nr Nf : ℕ} (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) {u : Fin Ns → ℂ}
    (hu : star (ulaSteering Ns μI2U) ⬝ᵥ u = 0) :
    sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal) *ᵥ u = 0 := by
  rw [sampleAutocorr_noiseless_mulVec_eq, hu, mul_zero, zero_smul]

/-- The noiseless sample autocorrelation matrix has rank at most `1`. -/
theorem sampleAutocorr_noiseless_rank_le_one (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) :
    (sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)).rank ≤
      1 := by
  rw [Matrix.rank]
  have hrange : LinearMap.range (sampleAutocorr Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)).mulVecLin ≤
      Submodule.span ℂ {ulaSteering Ns μI2U} := by
    rintro y ⟨u, rfl⟩; rw [Matrix.mulVecLin_apply, sampleAutocorr_noiseless_mulVec_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hrange).trans
    (by simpa using finrank_span_le_card ({ulaSteering Ns μI2U} : Set (Fin Ns → ℂ)))

/-- When `0 < N_s`, `0 < N_f`, and the noiseless frame power is positive, `rank R_Ȳ = 1`. -/
theorem sampleAutocorr_noiseless_rank_eq_one {Ns Nr Nf : ℕ} (hNs : 0 < Ns) (hNf : 0 < Nf)
    (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ)
    (hpow : 0 < noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal) :
    (sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)).rank =
      1 := by
  refine le_antisymm (sampleAutocorr_noiseless_rank_le_one _ _ _ _ _ _ _ _) ?_
  rw [Matrix.rank, Nat.one_le_iff_ne_zero]
  set R₀ := sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)
  have hne : R₀ *ᵥ ulaSteering Ns μI2U ≠ 0 := by
    dsimp [R₀]; rw [sampleAutocorr_noiseless_mulVec_steering]
    have hlam : ((Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal / (Nf : ℝ) : ℝ) ≠
        0 := by positivity
    have hb0 : ulaSteering Ns μI2U ≠ 0 := fun h0 ↦ by
      have hnorm := norm_ulaSteering_apply Ns μI2U ⟨0, hNs⟩
      rw [h0, Pi.zero_apply, norm_zero] at hnorm; exact zero_ne_one hnorm
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) hb0
  exact (Module.finrank_pos_iff.mpr ⟨⟨⟨_, ⟨ulaSteering Ns μI2U, rfl⟩⟩, 0,
    fun h ↦ hne (congrArg Subtype.val h)⟩⟩).ne'

/-- Ordered eigenvalue structure (Eq. (26)) of the noiseless sample autocorrelation matrix:
`eigenvalues₀ 0 = N_s * ‖c‖^2 / N_f` and all remaining `N_s - 1` sorted eigenvalues vanish. -/
theorem sampleAutocorr_noiseless_eigenvalues₀ {Ns Nr Nf : ℕ} (hNs : 0 < Ns) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) :
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)
    hR₀.eigenvalues₀ ⟨0, by simp [hNs]⟩ =
        (Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal / (Nf : ℝ) ∧
      ∀ k : Fin (Fintype.card (Fin Ns)), 1 ≤ (k : ℕ) → hR₀.eigenvalues₀ k = 0 := by
  intro hR₀
  set R₀ := sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)
  have htail : ∀ k : Fin (Fintype.card (Fin Ns)), 1 ≤ (k : ℕ) → hR₀.eigenvalues₀ k = 0 :=
    fun k hk ↦ (sampleAutocorr_posSemidef _ _ _).eigenvalues₀_eq_zero_of_rank_le
      (sampleAutocorr_noiseless_rank_le_one _ _ _ _ _ _ _ _) k hk
  refine ⟨?_, htail⟩
  have htr : R₀.trace =
      (((Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal / (Nf : ℝ) : ℝ) : ℂ) := by
    dsimp only [R₀]; rw [Matrix.trace, sampleAutocorr_noiseless_eq_smul_vecMulVec]
    simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      ← Finset.mul_sum]
    have hsum : ∑ x : Fin Ns, ulaSteering Ns μI2U x * star (ulaSteering Ns μI2U) x = (Ns : ℂ) := by
      simp_rw [Pi.star_apply, mul_star_self_eq_norm_sq_music, norm_ulaSteering_apply]; simp
    rw [hsum]; push_cast; ring
  have htr_eig : R₀.trace = ∑ k : Fin (Fintype.card (Fin Ns)), (hR₀.eigenvalues₀ k : ℂ) := by
    rw [hR₀.trace_eq_sum_eigenvalues]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin Ns))))
      (fun k ↦ (hR₀.eigenvalues₀ k : ℂ)) (fun i ↦ (hR₀.eigenvalues i : ℂ))
      fun k ↦ by rw [hR₀.eigenvalues_apply_equivOfCardEq]).symm
  have hsum_eig : ∑ k : Fin (Fintype.card (Fin Ns)), (hR₀.eigenvalues₀ k : ℂ) =
      (hR₀.eigenvalues₀ ⟨0, by simp [hNs]⟩ : ℂ) := by
    refine Finset.sum_eq_single (⟨0, by simp [hNs]⟩ : Fin (Fintype.card (Fin Ns)))
      (fun k _ hk ↦ ?_) (by simp)
    rw [htail k (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0))),
      Complex.ofReal_zero]
  rw [htr_eig, hsum_eig] at htr; exact Complex.ofReal_inj.mp htr

/-! ### 2. Spectral Subspaces, MUSIC Spectrum, and Vandermonde Uniqueness -/

/-- Reindexing equivalence matching `Matrix.IsHermitian.eigenvalues₀` ordering on `Fin Ns`. -/
noncomputable def eigOrderEquiv (Ns : ℕ) : Fin Ns ≃ Fin Ns :=
  (finCongr (Fintype.card_fin Ns).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin Ns))))

private lemma eigOrderEquiv_eigenvalues {Ns : ℕ} {R : Matrix (Fin Ns) (Fin Ns) ℂ}
    (hR : R.IsHermitian) (k : Fin Ns) :
    hR.eigenvalues (eigOrderEquiv Ns k) =
      hR.eigenvalues₀ (finCongr (Fintype.card_fin Ns).symm k) :=
  hR.eigenvalues_apply_equivOfCardEq _

/-- Principal eigenvector column matrix `U_s ∈ ℂ^{N_s × 1}` from `hR.eigenvectorBasis` (Eq. (26)).
-/
noncomputable def musicSignalMatrix {Ns : ℕ} (hNs : 0 < Ns)
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) : Matrix (Fin Ns) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ (hR.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) i

theorem musicSignalMatrix_def {Ns : ℕ} (hNs : 0 < Ns) {R : Matrix (Fin Ns) (Fin Ns) ℂ}
    (hR : R.IsHermitian) : musicSignalMatrix hNs hR =
      Matrix.of fun i _ ↦ (hR.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) i := rfl

@[simp] theorem musicSignalMatrix_apply {Ns : ℕ} (hNs : 0 < Ns)
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) (i : Fin Ns) (j : Fin 1) :
    musicSignalMatrix hNs hR i j = (hR.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) i := rfl

/-- Noise-subspace eigenvector matrix `U_n ∈ ℂ^{N_s × (N_s - 1)}` formed by the trailing `N_s - 1`
orthonormal eigenvectors of `R` (Eq. (26)). -/
noncomputable def musicNoiseSubspace {Ns : ℕ} (hNs : 0 < Ns)
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) : Matrix (Fin Ns) (Fin (Ns - 1)) ℂ :=
  Matrix.of fun i j ↦
    (hR.eigenvectorBasis (eigOrderEquiv Ns (j.succ.cast (Nat.sub_add_cancel hNs)))) i

theorem musicNoiseSubspace_def {Ns : ℕ} (hNs : 0 < Ns) {R : Matrix (Fin Ns) (Fin Ns) ℂ}
    (hR : R.IsHermitian) : musicNoiseSubspace hNs hR = Matrix.of fun i j ↦
      (hR.eigenvectorBasis (eigOrderEquiv Ns (j.succ.cast (Nat.sub_add_cancel hNs)))) i := rfl

@[simp] theorem musicNoiseSubspace_apply {Ns : ℕ} (hNs : 0 < Ns)
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) (i : Fin Ns) (j : Fin (Ns - 1)) :
    musicNoiseSubspace hNs hR i j =
      (hR.eigenvectorBasis (eigOrderEquiv Ns (j.succ.cast (Nat.sub_add_cancel hNs)))) i := rfl

private noncomputable def orderedEigenUnitary {Ns : ℕ} {R : Matrix (Fin Ns) (Fin Ns) ℂ}
    (hR : R.IsHermitian) : Matrix (Fin Ns) (Fin Ns) ℂ :=
  Matrix.of fun i k ↦ (hR.eigenvectorBasis (eigOrderEquiv Ns k)) i

private lemma orderedEigenUnitary_conjTranspose_mul_self {Ns : ℕ}
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) :
    (orderedEigenUnitary hR)ᴴ * orderedEigenUnitary hR = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ i : Fin Ns, star ((hR.eigenvectorBasis (eigOrderEquiv Ns a)) i) *
        (hR.eigenvectorBasis (eigOrderEquiv Ns b)) i) =
      inner ℂ (hR.eigenvectorBasis (eigOrderEquiv Ns a))
        (hR.eigenvectorBasis (eigOrderEquiv Ns b)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  change (∑ i : Fin Ns, star ((hR.eigenvectorBasis (eigOrderEquiv Ns a)) i) *
      (hR.eigenvectorBasis (eigOrderEquiv Ns b)) i) = if a = b then 1 else 0
  rw [hinner, orthonormal_iff_ite.mp hR.eigenvectorBasis.orthonormal]; simp [eigOrderEquiv]

private lemma orderedEigenUnitary_mul_conjTranspose {Ns : ℕ}
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) :
    orderedEigenUnitary hR * (orderedEigenUnitary hR)ᴴ = 1 := by
  have hid := Unitary.coe_mul_star_self hR.eigenvectorUnitary
  ext i₁ i₂
  have h := congrFun (congrFun hid i₁) i₂
  rw [Matrix.mul_apply, Unitary.coe_star] at h
  simp only [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] at h
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (eigOrderEquiv Ns) _ _ fun k ↦ by
    simp only [orderedEigenUnitary, Matrix.of_apply, Matrix.conjTranspose_apply]).trans h

/-- Completeness of the signal and noise subspace projectors: `U_s U_s^H + U_n U_n^H = I`. -/
theorem musicSignalMatrix_add_musicNoiseSubspace_proj {Ns : ℕ} (hNs : 0 < Ns)
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) :
    musicSignalMatrix hNs hR * (musicSignalMatrix hNs hR)ᴴ +
        musicNoiseSubspace hNs hR * (musicNoiseSubspace hNs hR)ᴴ = 1 := by
  ext i₁ i₂
  have hid := congrFun (congrFun (orderedEigenUnitary_mul_conjTranspose hR) i₁) i₂
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [musicSignalMatrix_apply, musicNoiseSubspace_apply, Matrix.conjTranspose_apply]
  have hsum : (∑ k : Fin Ns, (hR.eigenvectorBasis (eigOrderEquiv Ns k)) i₁ *
        star ((hR.eigenvectorBasis (eigOrderEquiv Ns k)) i₂)) =
      ∑ m : Fin ((Ns - 1) + 1),
        (hR.eigenvectorBasis (eigOrderEquiv Ns (m.cast (Nat.sub_add_cancel hNs)))) i₁ *
          star ((hR.eigenvectorBasis
            (eigOrderEquiv Ns (m.cast (Nat.sub_add_cancel hNs)))) i₂) :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hNs).symm) _ _ (fun _ ↦ rfl)
  have hsplit : (∑ k : Fin Ns, (hR.eigenvectorBasis (eigOrderEquiv Ns k)) i₁ *
        star ((hR.eigenvectorBasis (eigOrderEquiv Ns k)) i₂)) =
      (hR.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) i₁ *
          star ((hR.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) i₂) +
        ∑ j : Fin (Ns - 1),
          (hR.eigenvectorBasis (eigOrderEquiv Ns (j.succ.cast (Nat.sub_add_cancel hNs)))) i₁ *
            star ((hR.eigenvectorBasis
              (eigOrderEquiv Ns (j.succ.cast (Nat.sub_add_cancel hNs)))) i₂) := by
    rw [hsum, Fin.sum_univ_succ]; rfl
  rw [← hsplit]; simpa [orderedEigenUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply] using hid

/-- Orthonormality of the signal and noise subspace matrices:
`U_s^H U_s = I`, `U_n^H U_n = I`, and `U_s^H U_n = 0`. -/
theorem musicSubspace_orthonormal {Ns : ℕ} (hNs : 0 < Ns)
    {R : Matrix (Fin Ns) (Fin Ns) ℂ} (hR : R.IsHermitian) :
    (musicSignalMatrix hNs hR)ᴴ * musicSignalMatrix hNs hR = 1 ∧
      (musicNoiseSubspace hNs hR)ᴴ * musicNoiseSubspace hNs hR = 1 ∧
      (musicSignalMatrix hNs hR)ᴴ * musicNoiseSubspace hNs hR = 0 := by
  have hunit := orderedEigenUnitary_conjTranspose_mul_self hR
  refine ⟨?_, ?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b
    simpa [orderedEigenUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hunit ⟨0, hNs⟩) ⟨0, hNs⟩
  · ext a b
    have hfin : (a.succ.cast (Nat.sub_add_cancel hNs) : Fin Ns) =
        b.succ.cast (Nat.sub_add_cancel hNs) ↔ a = b := by simp [Fin.ext_iff]
    simpa [orderedEigenUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      hfin] using congrFun (congrFun hunit (a.succ.cast (Nat.sub_add_cancel hNs)))
        (b.succ.cast (Nat.sub_add_cancel hNs))
  · ext a b; fin_cases a
    have hne : (⟨0, hNs⟩ : Fin Ns) ≠ b.succ.cast (Nat.sub_add_cancel hNs) := by simp [Fin.ext_iff]
    simpa [orderedEigenUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      hne] using congrFun (congrFun hunit ⟨0, hNs⟩) (b.succ.cast (Nat.sub_add_cancel hNs))

/-- Spectral decomposition of the noiseless sample autocorrelation matrix (Eq. (26)):
`R_Y = Σ_s U_s U_s^H` and `R_Y U_n = 0`, where `Σ_s = N_s ‖c‖^2 / N_f`. -/
theorem sampleAutocorr_noiseless_spectral_decomp {Ns Nr Nf : ℕ} (hNs : 0 < Ns)
    (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) :
    let R₀ := sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μI2U μB2IA sVal)
    let σ₀ : ℝ := (Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μI2U μB2IA sVal / (Nf : ℝ)
    R₀ = ((σ₀ : ℝ) : ℂ) • (musicSignalMatrix hNs hR₀ * (musicSignalMatrix hNs hR₀)ᴴ) ∧
      R₀ * musicNoiseSubspace hNs hR₀ = 0 := by
  intro R₀ hR₀ σ₀
  have heig := sampleAutocorr_noiseless_eigenvalues₀ hNs βtarget θ μI2U μB2IA sVal
  change hR₀.eigenvalues₀ ⟨0, by simp [hNs]⟩ = σ₀ ∧
    ∀ k : Fin (Fintype.card (Fin Ns)), 1 ≤ (k : ℕ) → hR₀.eigenvalues₀ k = 0 at heig
  have hmul : ∀ k : Fin Ns, R₀ *ᵥ ⇑(hR₀.eigenvectorBasis (eigOrderEquiv Ns k)) =
      (if k = ⟨0, hNs⟩ then ((σ₀ : ℝ) : ℂ) else 0) •
        ⇑(hR₀.eigenvectorBasis (eigOrderEquiv Ns k)) := by
    intro k; rw [hR₀.mulVec_eigenvectorBasis, eigOrderEquiv_eigenvalues]
    split_ifs with hk
    · subst hk; rw [show finCongr (Fintype.card_fin Ns).symm ⟨0, hNs⟩ = ⟨0, by simp [hNs]⟩ from
        by ext; rfl, heig.1, Complex.coe_smul]
    · rw [heig.2 _ (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0))),
        zero_smul, zero_smul]
  have hproj : R₀ = ((σ₀ : ℝ) : ℂ) •
      (musicSignalMatrix hNs hR₀ * (musicSignalMatrix hNs hR₀)ᴴ) := by
    have hmul_eq : ∀ v : Fin Ns → ℂ, R₀ *ᵥ v = (((σ₀ : ℝ) : ℂ) •
        (musicSignalMatrix hNs hR₀ * (musicSignalMatrix hNs hR₀)ᴴ)) *ᵥ v := fun v ↦ by
      have hv : v = (musicSignalMatrix hNs hR₀ * (musicSignalMatrix hNs hR₀)ᴴ +
          musicNoiseSubspace hNs hR₀ * (musicNoiseSubspace hNs hR₀)ᴴ) *ᵥ v := by
        rw [musicSignalMatrix_add_musicNoiseSubspace_proj hNs hR₀, Matrix.one_mulVec]
      have hUs_mul : R₀ *ᵥ ((musicSignalMatrix hNs hR₀ * (musicSignalMatrix hNs hR₀)ᴴ) *ᵥ v) =
          (((σ₀ : ℝ) : ℂ) • (musicSignalMatrix hNs hR₀ * (musicSignalMatrix hNs hR₀)ᴴ)) *ᵥ v := by
        have hcol : musicSignalMatrix hNs hR₀ *ᵥ ((musicSignalMatrix hNs hR₀)ᴴ *ᵥ v) =
            (((musicSignalMatrix hNs hR₀)ᴴ *ᵥ v) 0) •
              ⇑(hR₀.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) := by
          ext i; simp [Matrix.mulVec, dotProduct, musicSignalMatrix_apply, smul_eq_mul, mul_comm]
        rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_smul, hmul ⟨0, hNs⟩]; simp only [↓reduceIte]
        rw [Matrix.smul_mulVec, smul_smul, mul_comm, ← smul_smul, ← hcol, Matrix.mulVec_mulVec]
      have hUn_mul :
          R₀ *ᵥ ((musicNoiseSubspace hNs hR₀ * (musicNoiseSubspace hNs hR₀)ᴴ) *ᵥ v) = 0 := by
        have hcol_sum : musicNoiseSubspace hNs hR₀ *ᵥ ((musicNoiseSubspace hNs hR₀)ᴴ *ᵥ v) =
            ∑ j : Fin (Ns - 1), (((musicNoiseSubspace hNs hR₀)ᴴ *ᵥ v) j) •
              ⇑(hR₀.eigenvectorBasis
                (eigOrderEquiv Ns (j.succ.cast (Nat.sub_add_cancel hNs)))) := by
          ext i; simp only [Matrix.mulVec, dotProduct, musicNoiseSubspace_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [← Matrix.mulVec_mulVec, hcol_sum, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : j.succ.cast (Nat.sub_add_cancel hNs) ≠ ⟨0, hNs⟩ := by simp [Fin.ext_iff]
        rw [Matrix.mulVec_smul, hmul _]; simp only [hne, ↓reduceIte, zero_smul, smul_zero]
      conv_lhs => rw [hv]
      rw [Matrix.add_mulVec, Matrix.mulVec_add, hUs_mul, hUn_mul, add_zero]
    ext i j; simpa [Matrix.mulVec_single] using congrFun (hmul_eq (Pi.single j 1)) i
  refine ⟨hproj, ?_⟩
  ext i j; rw [hproj, Matrix.smul_mul, Matrix.mul_assoc, (musicSubspace_orthonormal hNs hR₀).2.2,
    Matrix.mul_zero, smul_zero, Matrix.zero_apply]

/-- MUSIC null-spectrum `b_s^H(μ) U_n U_n^H b_s(μ) = ‖U_n^H b_s(μ)‖_2^2`. -/
noncomputable def musicNullSpectrum {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) : ℝ :=
  ∑ j : Fin κ, ‖(Unᴴ *ᵥ ulaSteering Ns μ) j‖ ^ 2

theorem musicNullSpectrum_def {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) :
    musicNullSpectrum Un μ = ∑ j : Fin κ, ‖(Unᴴ *ᵥ ulaSteering Ns μ) j‖ ^ 2 := rfl

/-- MUSIC spatial pseudospectrum `1 / (b_s^H(μ) U_n U_n^H b_s(μ))`.
Totalized to `0` at poles where `musicNullSpectrum Un μ = 0`. -/
noncomputable def musicSpectrum {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) : ℝ :=
  (musicNullSpectrum Un μ)⁻¹

theorem musicSpectrum_def {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) :
    musicSpectrum Un μ = (musicNullSpectrum Un μ)⁻¹ := rfl

theorem musicNullSpectrum_nonneg {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) :
    0 ≤ musicNullSpectrum Un μ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Complex quadratic-form identity `musicNullSpectrum U_n μ = b_s^H(μ) U_n U_n^H b_s(μ)`. -/
theorem musicNullSpectrum_eq_dotProduct {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) :
    ((musicNullSpectrum Un μ : ℝ) : ℂ) =
      star (ulaSteering Ns μ) ⬝ᵥ ((Un * Unᴴ) *ᵥ ulaSteering Ns μ) := by
  calc ((musicNullSpectrum Un μ : ℝ) : ℂ)
      = ∑ j : Fin κ, ((‖(Unᴴ *ᵥ ulaSteering Ns μ) j‖ ^ 2 : ℝ) : ℂ) := by
          rw [musicNullSpectrum_def, Complex.ofReal_sum]
    _ = star (Unᴴ *ᵥ ulaSteering Ns μ) ⬝ᵥ (Unᴴ *ᵥ ulaSteering Ns μ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Pi.star_apply, star_mul_self_eq_norm_sq_music]
    _ = star (ulaSteering Ns μ) ⬝ᵥ ((Un * Unᴴ) *ᵥ ulaSteering Ns μ) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]

theorem musicNullSpectrum_eq_zero_iff {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) (μ : ℝ) :
    musicNullSpectrum Un μ = 0 ↔ Unᴴ *ᵥ ulaSteering Ns μ = 0 := by
  rw [musicNullSpectrum_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j))),
    fun h j _ ↦ by simp [h]⟩

/-- Exact MUSIC subspace orthogonality: if `U_n^H b_s(μ₀) = 0`, then
`musicNullSpectrum U_n μ₀ = 0`. -/
theorem musicNullSpectrum_eq_zero_of_orth {Ns κ : ℕ} (Un : Matrix (Fin Ns) (Fin κ) ℂ) {μ₀ : ℝ}
    (horth : Unᴴ *ᵥ ulaSteering Ns μ₀ = 0) : musicNullSpectrum Un μ₀ = 0 :=
  (musicNullSpectrum_eq_zero_iff Un μ₀).mpr horth

/-- In the noiseless regime (`0 < N_s`, `0 < N_f`, positive frame power), the true DoA `μ₀` is
an exact zero of the MUSIC null-spectrum for `U_n = musicNoiseSubspace`. -/
theorem musicNullSpectrum_noiseless_true_eq_zero {Ns Nr Nf : ℕ} (hNs : 0 < Ns) (hNf : 0 < Nf)
    (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) (μ₀ μB2IA : ℝ) (sVal : ℂ)
    (hpow : 0 < noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal) :
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal)
    musicNullSpectrum (musicNoiseSubspace hNs hR₀) μ₀ = 0 := by
  intro hR₀
  have hUn_mul : (musicNoiseSubspace hNs hR₀)ᴴ *ᵥ (sampleAutocorr Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal) *ᵥ ulaSteering Ns μ₀) = 0 := by
    rw [Matrix.mulVec_mulVec]
    have h0 := congrArg Matrix.conjTranspose
      (sampleAutocorr_noiseless_spectral_decomp hNs βtarget θ μ₀ μB2IA sVal).2
    rw [Matrix.conjTranspose_mul, hR₀.eq, Matrix.conjTranspose_zero] at h0
    rw [h0, Matrix.zero_mulVec]
  rw [sampleAutocorr_noiseless_mulVec_steering, Matrix.mulVec_smul] at hUn_mul
  have hlam : ((Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal / (Nf : ℝ) : ℝ) ≠
      0 := by positivity
  exact musicNullSpectrum_eq_zero_of_orth _
    ((smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hlam)).mp hUn_mul)

/-- Exact characterization of the noiseless noise-subspace kernel and closed-form MUSIC
null-spectrum: `U_n^H x = 0 ↔ ∃ α, x = α • b_s(μ₀)` and
`musicNullSpectrum U_n μ = N_s - ‖b_s^H(μ₀) b_s(μ)‖^2 / N_s`. -/
theorem musicNoiseSubspace_noiseless_ker_and_nullSpectrum {Ns Nr Nf : ℕ} (hNs : 0 < Ns)
    (hNf : 0 < Nf) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) (μ₀ μB2IA : ℝ) (sVal : ℂ)
    (hpow : 0 < noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal) :
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal)
    let Un := musicNoiseSubspace hNs hR₀
    (∀ x : Fin Ns → ℂ, Unᴴ *ᵥ x = 0 ↔ ∃ α : ℂ, x = α • ulaSteering Ns μ₀) ∧
      ∀ μ : ℝ, musicNullSpectrum Un μ =
        (Ns : ℝ) - ‖star (ulaSteering Ns μ₀) ⬝ᵥ ulaSteering Ns μ‖ ^ 2 / (Ns : ℝ) := by
  intro hR₀ Un
  set R₀ := sampleAutocorr Ns Nf (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal)
  set Us := musicSignalMatrix hNs hR₀
  set e₀ : Fin Ns → ℂ := ⇑(hR₀.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩))
  set σ₀ : ℝ := (Ns : ℝ) * noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal / (Nf : ℝ)
  have hσC : ((σ₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have heig0 : hR₀.eigenvalues (eigOrderEquiv Ns ⟨0, hNs⟩) = σ₀ := by
    rw [eigOrderEquiv_eigenvalues, show finCongr (Fintype.card_fin Ns).symm ⟨0, hNs⟩ =
      ⟨0, by simp [hNs]⟩ from by ext; rfl]
    exact (sampleAutocorr_noiseless_eigenvalues₀ hNs βtarget θ μ₀ μB2IA sVal).1
  have hRe0 : R₀ *ᵥ e₀ = ((σ₀ : ℝ) : ℂ) • e₀ := by
    change R₀ *ᵥ ⇑(hR₀.eigenvectorBasis (eigOrderEquiv Ns ⟨0, hNs⟩)) = _
    rw [hR₀.mulVec_eigenvectorBasis, heig0, Complex.coe_smul]
  have hRe0' := sampleAutocorr_noiseless_mulVec_eq Ns Nr Nf βtarget θ μ₀ μB2IA sVal e₀
  set c₀ : ℂ := (((noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal / (Nf : ℝ) : ℝ) : ℂ) *
      (star (ulaSteering Ns μ₀) ⬝ᵥ e₀)) / ((σ₀ : ℝ) : ℂ)
  have he0_eq : e₀ = c₀ • ulaSteering Ns μ₀ := by
    apply smul_right_injective (Fin Ns → ℂ) hσC
    dsimp only; rw [← hRe0, hRe0', smul_smul]; dsimp [c₀]; rw [mul_div_cancel₀ _ hσC]
  have he0_norm : star e₀ ⬝ᵥ e₀ = 1 := by
    have hnorm := (orthonormal_iff_ite.mp hR₀.eigenvectorBasis.orthonormal)
      (eigOrderEquiv Ns ⟨0, hNs⟩) (eigOrderEquiv Ns ⟨0, hNs⟩)
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at hnorm
    rwa [dotProduct_comm] at hnorm
  have hc0_norm : c₀ * star c₀ = ((Ns : ℝ)⁻¹ : ℂ) := by
    have h1 : (1 : ℂ) = (c₀ * star c₀) * ((Ns : ℝ) : ℂ) := by
      calc (1 : ℂ) = star e₀ ⬝ᵥ e₀ := he0_norm.symm
        _ = (star c₀ * c₀) * (star (ulaSteering Ns μ₀) ⬝ᵥ ulaSteering Ns μ₀) := by
              simp only [he0_eq, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
                Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (c₀ * star c₀) * ((Ns : ℝ) : ℂ) := by
              rw [dotProduct_ulaSteering_self, mul_comm c₀ (star c₀)]; push_cast; rfl
    exact eq_inv_of_mul_eq_one_left (by rw [← h1])
  have hc0_ne : c₀ ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_mul] at hc0_norm
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hNs.ne')) hc0_norm.symm
  have hUs_proj : Us * Usᴴ = (((Ns : ℝ)⁻¹ : ℝ) : ℂ) •
      Matrix.vecMulVec (ulaSteering Ns μ₀) (star (ulaSteering Ns μ₀)) := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    change e₀ i₁ * star (e₀ i₂) = (((Ns : ℝ)⁻¹ : ℝ) : ℂ) *
      (ulaSteering Ns μ₀ i₁ * star (ulaSteering Ns μ₀ i₂))
    rw [he0_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul]
    calc (c₀ * ulaSteering Ns μ₀ i₁) * (star (ulaSteering Ns μ₀ i₂) * star c₀)
        = (c₀ * star c₀) * (ulaSteering Ns μ₀ i₁ * star (ulaSteering Ns μ₀ i₂)) := by ring
      _ = _ := by rw [hc0_norm]; push_cast; rfl
  have hUn_proj : Un * Unᴴ = 1 - (((Ns : ℝ)⁻¹ : ℝ) : ℂ) •
      Matrix.vecMulVec (ulaSteering Ns μ₀) (star (ulaSteering Ns μ₀)) :=
    eq_sub_of_add_eq' (hUs_proj ▸ musicSignalMatrix_add_musicNoiseSubspace_proj hNs hR₀)
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩, fun μ ↦ ?_⟩
  · have hx_decomp : x = (Us * Usᴴ) *ᵥ x + (Un * Unᴴ) *ᵥ x := by
      rw [← Matrix.add_mulVec, musicSignalMatrix_add_musicNoiseSubspace_proj hNs hR₀,
        Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec x Us Usᴴ, ← Matrix.mulVec_mulVec x Un Unᴴ, hx,
      Matrix.mulVec_zero, add_zero] at hx_decomp
    have hUsx : Us *ᵥ (Usᴴ *ᵥ x) = ((Usᴴ *ᵥ x) 0) • e₀ := by
      ext i
      simp [Us, musicSignalMatrix_apply, Matrix.mulVec, dotProduct, e₀, smul_eq_mul, mul_comm]
    rw [hUsx, he0_eq, smul_smul] at hx_decomp; exact ⟨(Usᴴ *ᵥ x) 0 * c₀, hx_decomp⟩
  · have hUn_Us : Unᴴ * Us = 0 := by
      have h0 := congrArg Matrix.conjTranspose (musicSubspace_orthonormal hNs hR₀).2.2
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] at h0
    have hUne0 : Unᴴ *ᵥ e₀ = 0 := by
      have hUs_col : Us *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) = e₀ := by
        ext i; simp [Us, musicSignalMatrix_apply, Matrix.mulVec, dotProduct, e₀]
      rw [← hUs_col, Matrix.mulVec_mulVec, hUn_Us, Matrix.zero_mulVec]
    have hb_eq : ulaSteering Ns μ₀ = c₀⁻¹ • e₀ := by
      rw [he0_eq, smul_smul, inv_mul_cancel₀ hc0_ne, one_smul]
    rw [hα, hb_eq, smul_smul, Matrix.mulVec_smul, hUne0, smul_zero]
  · have hconj : star (ulaSteering Ns μ) ⬝ᵥ ulaSteering Ns μ₀ =
        star (star (ulaSteering Ns μ₀) ⬝ᵥ ulaSteering Ns μ) :=
      Matrix.star_dotProduct (ulaSteering Ns μ) (ulaSteering Ns μ₀)
    have hC : ((musicNullSpectrum Un μ : ℝ) : ℂ) =
        (((Ns : ℝ) - ‖star (ulaSteering Ns μ₀) ⬝ᵥ ulaSteering Ns μ‖ ^ 2 / (Ns : ℝ) : ℝ) :
          ℂ) := by
      rw [musicNullSpectrum_eq_dotProduct, hUn_proj, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, mulVec_vecMulVec_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_ulaSteering_self, hconj, smul_eq_mul, smul_eq_mul,
        mul_star_self_eq_norm_sq_music]
      push_cast; ring
    exact Complex.ofReal_inj.mp hC

/-- Vandermonde power factorization of the centered ULA steering vector:
`b_M(μ)_m = exp(-j π μ (M - 1) / 2) * (exp(j π μ))^m`. -/
theorem ulaSteering_eq_smul_zpow (M : ℕ) (μ : ℝ) (m : Fin M) :
    ulaSteering M μ m =
      Complex.exp (-Complex.I * Real.pi * (μ : ℂ) * (((M : ℂ) - 1) / 2)) *
        (Complex.exp (Complex.I * Real.pi * (μ : ℂ))) ^ (m : ℕ) := by
  rw [ulaSteering_apply, ulaIndexOffset_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- On distinct DoAs `μ : Fin K → ℝ` with pairwise separations `< 2`, the Vandermonde generators
`z_k = exp(j π μ_k)` are pairwise distinct. -/
theorem exp_I_pi_mul_injective_of_abs_sub_lt_two {K : ℕ} {μ : Fin K → ℝ}
    (hμ : Function.Injective μ) (hdist : ∀ i j : Fin K, |μ i - μ j| < 2) :
    Function.Injective fun k ↦ Complex.exp (Complex.I * Real.pi * (μ k : ℂ)) := by
  intro i j hij; by_contra hne
  rw [Complex.exp_eq_exp_iff_exists_int] at hij; obtain ⟨n, hn⟩ := hij
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hdiff : ((μ i - μ j : ℝ) : ℂ) = ((2 * (n : ℝ) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc ((Real.pi : ℂ) * Complex.I) * ((μ i - μ j : ℝ) : ℂ)
        = Complex.I * Real.pi * (μ i : ℂ) - Complex.I * Real.pi * (μ j : ℂ) := by push_cast; ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [hn]; ring
      _ = ((Real.pi : ℂ) * Complex.I) * ((2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hreal : μ i - μ j = 2 * (n : ℝ) := Complex.ofReal_inj.mp hdiff
  have hlt : |2 * (n : ℝ)| < 2 := hreal ▸ hdist i j
  have hn_lt : |(n : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt; linarith
  rcases abs_lt.mp (by exact_mod_cast hn_lt : |n| < 1) with ⟨h1, h2⟩
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, mul_zero] at hreal; exact hne (hμ (sub_eq_zero.mp hreal))

private lemma det_vandermonde_ulaSteering_ne_zero {K : ℕ} {μ : Fin K → ℝ}
    (hμ : Function.Injective μ) (hdist : ∀ i j : Fin K, |μ i - μ j| < 2) :
    (Matrix.vandermonde fun k ↦ Complex.exp (Complex.I * Real.pi * (μ k : ℂ))).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (exp_I_pi_mul_injective_of_abs_sub_lt_two hμ hdist)

/-- Vandermonde linear independence: any `K ≤ N_s` ULA steering vectors at distinct DoAs with
pairwise separations `< 2` are linearly independent over `ℂ`. -/
theorem linearIndependent_ulaSteering {K Ns : ℕ} (hKNs : K ≤ Ns) {μ : Fin K → ℝ}
    (hμ : Function.Injective μ) (hdist : ∀ i j : Fin K, |μ i - μ j| < 2) :
    LinearIndependent ℂ fun k : Fin K ↦ ulaSteering Ns (μ k) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  let α : Fin K → ℂ := fun j ↦
    Complex.exp (-Complex.I * Real.pi * (μ j : ℂ) * (((Ns : ℂ) - 1) / 2))
  let z : Fin K → ℂ := fun j ↦ Complex.exp (Complex.I * Real.pi * (μ j : ℂ))
  have hv_zero : ∀ i : Fin K, (∑ j : Fin K, (c j * α j) * z j ^ (i : ℕ)) = 0 := fun i ↦ by
    have hi := congrFun hc (Fin.castLE hKNs i)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    calc (∑ j : Fin K, (c j * α j) * z j ^ (i : ℕ))
        = ∑ j : Fin K, c j * ulaSteering Ns (μ j) (Fin.castLE hKNs i) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [ulaSteering_eq_smul_zpow]; simp only [Fin.val_castLE, α, z]; ring
      _ = 0 := hi
  have hcz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (exp_I_pi_mul_injective_of_abs_sub_lt_two hμ hdist) hv_zero
  exact (mul_eq_zero.mp (congrFun hcz k)).resolve_right (Complex.exp_ne_zero _)

/-- Pairwise Vandermonde linear independence for `2 ≤ N_s`, `μ₁ ≠ μ₂`, and `|μ₁ - μ₂| < 2`. -/
theorem linearIndependent_ulaSteering_pair {Ns : ℕ} (hNs : 2 ≤ Ns) {μ₁ μ₂ : ℝ}
    (hne : μ₁ ≠ μ₂) (hdist : |μ₁ - μ₂| < 2) :
    LinearIndependent ℂ ![ulaSteering Ns μ₁, ulaSteering Ns μ₂] := by
  have hμ : Function.Injective ![μ₁, μ₂] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hd : ∀ i j : Fin 2, |![μ₁, μ₂] i - ![μ₁, μ₂] j| < 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp
    · exact hdist
    · simpa [abs_sub_comm] using hdist
    · simp
  convert linearIndependent_ulaSteering hNs hμ hd using 1; ext i m; fin_cases i <;> rfl

/-- Endfire boundary ambiguity: at `|μ₁ - μ₂| = 2` (`μ₁ = 1`, `μ₂ = -1`), `b_s(1)` and
`b_s(-1)` are collinear (`b_s(1) = (-1)^(N_s - 1) b_s(-1)`), showing `|μ₁ - μ₂| < 2` is sharp. -/
theorem ulaSteering_one_eq_smul_neg_one {Ns : ℕ} (hNs : 1 ≤ Ns) :
    ulaSteering Ns 1 = ((-1 : ℂ) ^ (Ns - 1)) • ulaSteering Ns (-1) := by
  ext m; simp only [ulaSteering_apply, ulaIndexOffset_def, Pi.smul_apply, smul_eq_mul]
  have hcast : ((Ns - 1 : ℕ) : ℂ) = (Ns : ℂ) - 1 := by rw [Nat.cast_sub hNs, Nat.cast_one]
  have harg : Complex.I * Real.pi * ((1 : ℝ) : ℂ) * (((m : ℝ) - ((Ns : ℝ) - 1) / 2 : ℝ) : ℂ) =
      Complex.I * Real.pi * ((-1 : ℝ) : ℂ) * (((m : ℝ) - ((Ns : ℝ) - 1) / 2 : ℝ) : ℂ) +
        ((m : ℂ) * (2 * Real.pi * Complex.I) -
          ((Ns - 1 : ℕ) : ℂ) * (Real.pi * Complex.I)) := by rw [hcast]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
    one_pow, Complex.exp_nat_mul, Complex.exp_pi_mul_I, one_div,
    show (((-1 : ℂ) ^ (Ns - 1))⁻¹) = (-1 : ℂ) ^ (Ns - 1) from by rw [← inv_pow, inv_neg, inv_one]]
  ring

/-- General MUSIC uniqueness: if `2 ≤ N_s` and `ker U_n^H = span {b_s(μ₀)}`, then on
`|μ - μ₀| < 2`, `musicNullSpectrum U_n μ = 0 ↔ μ = μ₀`. -/
theorem musicNullSpectrum_eq_zero_iff_of_ker_eq_span {Ns κ : ℕ} (hNs : 2 ≤ Ns)
    (Un : Matrix (Fin Ns) (Fin κ) ℂ) {μ₀ μ : ℝ} (hdist : |μ - μ₀| < 2)
    (hker : ∀ x : Fin Ns → ℂ, Unᴴ *ᵥ x = 0 ↔ ∃ α : ℂ, x = α • ulaSteering Ns μ₀) :
    musicNullSpectrum Un μ = 0 ↔ μ = μ₀ := by
  rw [musicNullSpectrum_eq_zero_iff, hker]
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun h ↦ ⟨1, by rw [h, one_smul]⟩⟩; by_contra hne
  have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_ulaSteering_pair hNs hne hdist))
    ![1, -α] (by ext i; simp [Fin.sum_univ_two, hα]) 0
  simp at hli

/-- Exact noiseless MUSIC uniqueness: for `2 ≤ N_s`, `0 < N_f`, and
positive frame power, `musicNullSpectrum (musicNoiseSubspace ...) μ = 0 ↔ μ = μ₀` whenever
`|μ - μ₀| < 2`. -/
theorem musicNullSpectrum_noiseless_eq_zero_iff {Ns Nr Nf : ℕ} (hNs : 2 ≤ Ns) (hNf : 0 < Nf)
    (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) (μ₀ μB2IA : ℝ) (sVal : ℂ)
    (hpow : 0 < noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal)
    {μ : ℝ} (hdist : |μ - μ₀| < 2) :
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal)
    musicNullSpectrum (musicNoiseSubspace (lt_of_lt_of_le (by norm_num) hNs) hR₀) μ = 0 ↔
      μ = μ₀ :=
  musicNullSpectrum_eq_zero_iff_of_ker_eq_span hNs _ hdist
    (musicNoiseSubspace_noiseless_ker_and_nullSpectrum
      (lt_of_lt_of_le (by norm_num) hNs) hNf βtarget θ μ₀ μB2IA sVal hpow).1

/-- Interior MUSIC uniqueness over the search range `[-1, 1]` when `μ₀ ∈ (-1, 1)`. -/
theorem musicNullSpectrum_noiseless_eq_zero_iff_of_Ioo_Icc {Ns Nr Nf : ℕ} (hNs : 2 ≤ Ns)
    (hNf : 0 < Nf) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) {μ₀ μ : ℝ} (μB2IA : ℝ) (sVal : ℂ)
    (hpow : 0 < noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal)
    (hμ₀ : μ₀ ∈ Set.Ioo (-1) 1) (hμ : μ ∈ Set.Icc (-1) 1) :
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal)
    musicNullSpectrum (musicNoiseSubspace (lt_of_lt_of_le (by norm_num) hNs) hR₀) μ = 0 ↔
      μ = μ₀ :=
  musicNullSpectrum_noiseless_eq_zero_iff hNs hNf βtarget θ μ₀ μB2IA sVal hpow
    (abs_lt.mpr ⟨by linarith [hμ₀.2, hμ.1], by linarith [hμ₀.1, hμ.2]⟩)

/-- Away from `μ₀` (`μ ≠ μ₀` and `|μ - μ₀| < 2`), both the noiseless MUSIC null-spectrum and the
MUSIC pseudospectrum are strictly positive. -/
theorem musicSpectrum_noiseless_pos_of_ne {Ns Nr Nf : ℕ} (hNs : 2 ≤ Ns) (hNf : 0 < Nf)
    (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ) (μ₀ μB2IA : ℝ) (sVal : ℂ)
    (hpow : 0 < noiselessFramePower Nr Nf βtarget θ μ₀ μB2IA sVal)
    {μ : ℝ} (hne : μ ≠ μ₀) (hdist : |μ - μ₀| < 2) :
    let hR₀ := sampleAutocorr_isHermitian Ns Nf
      (noiselessStackedMatrix Ns Nr Nf βtarget θ μ₀ μB2IA sVal)
    let Un := musicNoiseSubspace (lt_of_lt_of_le (by norm_num) hNs) hR₀
    0 < musicNullSpectrum Un μ ∧ 0 < musicSpectrum Un μ := by
  intro hR₀ Un
  have hzero := (musicNullSpectrum_noiseless_eq_zero_iff hNs hNf βtarget θ μ₀ μB2IA sVal hpow
    hdist).not.mpr hne
  have hpos : 0 < musicNullSpectrum Un μ :=
    lt_of_le_of_ne (musicNullSpectrum_nonneg Un μ) (Ne.symm hzero)
  exact ⟨hpos, inv_pos.mpr hpos⟩

end Papers.arxiv_2307_09232

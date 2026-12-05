module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Cheng Jiang, Hui-Ming Wang, "Two-phase
   Unsourced Random Access in Massive MIMO: Performance Analysis and Approximate Message Passing
   Decoder", arXiv:2306.15193 (v1), https://arxiv.org/abs/2306.15193. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15193/README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Two-Phase Massive MIMO URA System Model and Equivalent Channel Reduction

Formalizes the massive MIMO unsourced random access (URA) signal models, orthogonal-codebook
despreading reduction, unitary AWGN invariance, channel normalization law, and spectral
efficiency and complexity scaling bounds from Sections II, III, and V.B of Jiang and Wang
(`arXiv:2306.15193v1`).

## Main declarations

- `Papers.arxiv_2306_15193.oneHotMatrix`, `Papers.arxiv_2306_15193.oneHotIndicator`:
  row-one-hot signal matrix $\mathbf{X}$ and column-one-hot indicator matrix
  $\underline{\mathbf{X}}_l$.
- `Papers.arxiv_2306_15193.receivedSignalSum`,
  `Papers.arxiv_2306_15193.receivedSignalCodebook`,
  `Papers.arxiv_2306_15193.equivalentChannelSignal`: single-cell massive MIMO URA received
  signal models before and after orthogonal codebook despreading.
- `Papers.arxiv_2306_15193.receivedSignalSum_eq_receivedSignalCodebook`,
  `Papers.arxiv_2306_15193.equivalentChannel_algebraic_reduction`: exact algebraic equivalences
  between the sum model, the codebook-matrix model, and the decoupled second-phase MMV model
  $\mathbf{Y} = \mathbf{S}\mathbf{X} + \boldsymbol{\Xi}$.
- `Papers.arxiv_2306_15193.map_conjTranspose_isometry_properComplexGaussianMeasure`,
  `Papers.arxiv_2306_15193.map_channel_normalization_properComplexGaussianMeasure`: preservation
  of circularly symmetric complex Gaussian noise under isometric codebook despreading and channel
  normalization to $\mathcal{N}_{\mathbb{C}}(0, M^{-1}\mathbf{I}_M)$.
- `Papers.arxiv_2306_15193.twoPhaseChannelUses`,
  `Papers.arxiv_2306_15193.twoPhaseSpectralEfficiency`,
  `Papers.arxiv_2306_15193.phaseOneComplexity_gt_phaseTwoComplexity`: channel-use count,
  spectral efficiency, and per-iteration complexity inequality between Phase 1 and Phase 2.
- `Papers.arxiv_2306_15193.hadamardTwoCodebook`,
  `Papers.arxiv_2306_15193.intendedDomain_systemModel_witness`: explicit $2 \times 2$ unitary
  Hadamard codebook and multi-user collision-supporting system witness.

## Source correspondence

From `a.tex` (`arXiv:2306.15193v1`):
- `\label{rec_mod}` (Eq. 1): `receivedSignalSum`.
- `\label{sysm1}` (Eq. 2): `receivedSignalCodebook`,
  `receivedSignalSum_eq_receivedSignalCodebook`.
- `\label{system}` (Eq. 3) and `\label{equi_mod}` (Eq. 4): `equivalentChannelSignal`,
  `equivalentChannel_algebraic_reduction`,
  `map_conjTranspose_isometry_properComplexGaussianMeasure`,
  `map_channel_normalization_properComplexGaussianMeasure`.
- `\label{def_Pe}` (Eq. 5), `\label{met}` (Eq. 6), `\label{pos}` (Eq. 7), and `\label{con_pri}`
  (Eq. 8): `empiricalPerUserErrorProb`, `empiricalMSE`, `bayesPosteriorWeight`.
- Section III.B and Section V.B complexity/spectral-efficiency formulas: `twoPhaseChannelUses`,
  `twoPhaseChannelUses_eq`, `twoPhaseSpectralEfficiency`,
  `phaseOneComplexity_gt_phaseTwoComplexity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2306_15193

section SignalModels

/-- Row-one-hot complex signal matrix $\mathbf{X} \in \mathbb{C}^{K \times N}$ whose $k$-th row
has entry $\rho_k$ at column $w_k$ and $0$ elsewhere. -/
def oneHotMatrix (K N : ℕ) (w : Fin K → Fin N) (ρ : Fin K → ℝ) : Matrix (Fin K) (Fin N) ℂ :=
  Matrix.of fun k j ↦ if j = w k then (ρ k : ℂ) else 0

/-- Definitional unfolding of `oneHotMatrix`. -/
theorem oneHotMatrix_def (K N : ℕ) (w : Fin K → Fin N) (ρ : Fin K → ℝ) :
    oneHotMatrix K N w ρ = Matrix.of fun k j ↦ if j = w k then (ρ k : ℂ) else 0 := by rfl

/-- Entry evaluation of `oneHotMatrix`. -/
@[simp, grind =]
theorem oneHotMatrix_apply (K N : ℕ) (w : Fin K → Fin N) (ρ : Fin K → ℝ)
    (k : Fin K) (j : Fin N) :
    oneHotMatrix K N w ρ k j = if j = w k then (ρ k : ℂ) else 0 := by rfl

/-- Column-one-hot binary indicator matrix $\underline{\mathbf{X}}_l \in \{0, 1\}^{N \times K}$
whose $k$-th column has entry $1$ at row $w_k$ and $0$ elsewhere. -/
def oneHotIndicator (N K : ℕ) (w : Fin K → Fin N) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun j k ↦ if j = w k then 1 else 0

/-- Definitional unfolding of `oneHotIndicator`. -/
theorem oneHotIndicator_def (N K : ℕ) (w : Fin K → Fin N) :
    oneHotIndicator N K w = Matrix.of fun j k ↦ if j = w k then 1 else 0 := by rfl

/-- Entry evaluation of `oneHotIndicator`. -/
@[simp, grind =]
theorem oneHotIndicator_apply (N K : ℕ) (w : Fin K → Fin N) (j : Fin N) (k : Fin K) :
    oneHotIndicator N K w j k = if j = w k then 1 else 0 := by rfl

/-- Each row of `oneHotMatrix` sums to the user amplitude $\rho_k$. -/
theorem sum_row_oneHotMatrix (K N : ℕ) (w : Fin K → Fin N) (ρ : Fin K → ℝ) (k : Fin K) :
    ∑ j : Fin N, oneHotMatrix K N w ρ k j = (ρ k : ℂ) := by
  simp

/-- Each row of `oneHotMatrix` has squared Euclidean norm $\rho_k^2$. -/
theorem sum_normSq_row_oneHotMatrix (K N : ℕ) (w : Fin K → Fin N) (ρ : Fin K → ℝ) (k : Fin K) :
    ∑ j : Fin N, Complex.normSq (oneHotMatrix K N w ρ k j) = ρ k ^ 2 := by
  simp [apply_ite Complex.normSq, sq]

/-- Base-station received signal $\tilde{\mathbf{Y}} = \sum_{i} \mathbf{b}_i \mathbf{h}_i^T +
\tilde{\boldsymbol{\Xi}}$ as a sum of rank-one outer products over active users. -/
def receivedSignalSum {K T M : ℕ} (b : Fin K → Fin T → ℂ) (h : Fin K → Fin M → ℂ)
    (Ξ : Matrix (Fin T) (Fin M) ℂ) : Matrix (Fin T) (Fin M) ℂ :=
  Matrix.of fun t m ↦ (∑ i : Fin K, b i t * h i m) + Ξ t m

/-- Definitional unfolding of `receivedSignalSum`. -/
theorem receivedSignalSum_def {K T M : ℕ} (b : Fin K → Fin T → ℂ) (h : Fin K → Fin M → ℂ)
    (Ξ : Matrix (Fin T) (Fin M) ℂ) :
    receivedSignalSum b h Ξ = Matrix.of fun t m ↦ (∑ i : Fin K, b i t * h i m) + Ξ t m := by rfl

/-- Entry evaluation of `receivedSignalSum`. -/
@[simp, grind =]
theorem receivedSignalSum_apply {K T M : ℕ} (b : Fin K → Fin T → ℂ) (h : Fin K → Fin M → ℂ)
    (Ξ : Matrix (Fin T) (Fin M) ℂ) (t : Fin T) (m : Fin M) :
    receivedSignalSum b h Ξ t m = (∑ i : Fin K, b i t * h i m) + Ξ t m := by rfl

/-- Codebook-matrix received signal model
$\tilde{\mathbf{Y}} = \tilde{\mathbf{C}}\tilde{\mathbf{X}}
\mathrm{diag}^{1/2}(\tilde{\boldsymbol{\rho}})\mathbf{H}^T + \tilde{\boldsymbol{\Xi}}$. -/
def receivedSignalCodebook {T N K M : ℕ} (C : Matrix (Fin T) (Fin N) ℂ)
    (Xind : Matrix (Fin N) (Fin K) ℂ) (ρ : Fin K → ℝ) (H : Matrix (Fin M) (Fin K) ℂ)
    (Ξ : Matrix (Fin T) (Fin M) ℂ) : Matrix (Fin T) (Fin M) ℂ :=
  C * Xind * Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ)) * Hᵀ + Ξ

/-- Definitional unfolding of `receivedSignalCodebook`. -/
theorem receivedSignalCodebook_def {T N K M : ℕ} (C : Matrix (Fin T) (Fin N) ℂ)
    (Xind : Matrix (Fin N) (Fin K) ℂ) (ρ : Fin K → ℝ) (H : Matrix (Fin M) (Fin K) ℂ)
    (Ξ : Matrix (Fin T) (Fin M) ℂ) :
    receivedSignalCodebook C Xind ρ H Ξ =
      C * Xind * Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ)) * Hᵀ + Ξ := by rfl

/-- Entry evaluation of `receivedSignalCodebook`. -/
@[simp, grind =]
theorem receivedSignalCodebook_apply {T N K M : ℕ} (C : Matrix (Fin T) (Fin N) ℂ)
    (Xind : Matrix (Fin N) (Fin K) ℂ) (ρ : Fin K → ℝ) (H : Matrix (Fin M) (Fin K) ℂ)
    (Ξ : Matrix (Fin T) (Fin M) ℂ) (t : Fin T) (m : Fin M) :
    receivedSignalCodebook C Xind ρ H Ξ t m =
      (C * Xind * Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ)) * Hᵀ) t m + Ξ t m := by rfl

/-- Equivalence between the user-sum received signal model and the common-codebook matrix signal
model when each user transmits $\mathbf{b}_k = \sqrt{\tilde{\rho}_k}\tilde{\mathbf{c}}_{w_k}$. -/
theorem receivedSignalSum_eq_receivedSignalCodebook {T N K M : ℕ}
    (C : Matrix (Fin T) (Fin N) ℂ) (w : Fin K → Fin N) (ρ : Fin K → ℝ)
    (h : Fin K → Fin M → ℂ) (Ξ : Matrix (Fin T) (Fin M) ℂ) :
    receivedSignalSum (fun k t ↦ (Real.sqrt (ρ k) : ℂ) * C t (w k)) h Ξ =
      receivedSignalCodebook C (oneHotIndicator N K w) ρ (Matrix.of fun m k ↦ h k m) Ξ := by
  ext t m
  simp only [receivedSignalSum_apply, receivedSignalCodebook_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, oneHotIndicator_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiag :
      (∑ k' : Fin K,
        (∑ j : Fin N, C t j * (if j = w k' then (1 : ℂ) else 0)) *
          (if k' = k then (Real.sqrt (ρ k') : ℂ) else 0)) =
        C t (w k) * (Real.sqrt (ρ k) : ℂ) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hdiag]
  ring

/-- Equivalent decoupled second-phase MMV compressed sensing signal model
$\mathbf{Y} = \mathbf{S}\mathbf{X} + \boldsymbol{\Xi} \in \mathbb{C}^{M \times N}$. -/
def equivalentChannelSignal {M K N : ℕ} (S : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) (Ξ : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  S * X + Ξ

/-- Definitional unfolding of `equivalentChannelSignal`. -/
theorem equivalentChannelSignal_def {M K N : ℕ} (S : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) (Ξ : Matrix (Fin M) (Fin N) ℂ) :
    equivalentChannelSignal S X Ξ = S * X + Ξ := by rfl

/-- Entry evaluation of `equivalentChannelSignal`. -/
@[simp, grind =]
theorem equivalentChannelSignal_apply {M K N : ℕ} (S : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) (Ξ : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) (j : Fin N) :
    equivalentChannelSignal S X Ξ m j = (S * X) m j + Ξ m j := by rfl

/-- Exact algebraic reduction of the second-phase sub-block signal model
$\underline{\mathbf{Y}}_l = \mathbf{C}\underline{\mathbf{X}}_l
\mathrm{diag}^{1/2}(\tilde{\boldsymbol{\rho}})\mathbf{H}^T + \underline{\boldsymbol{\Xi}}_l$
to $\mathbf{Y} = \mathbf{S}\mathbf{X} + \boldsymbol{\Xi}$ when the codebook $\mathbf{C}$ has
orthonormal columns ($\mathbf{C}^H \mathbf{C} = \mathbf{I}_N$) and user channels satisfy
$h_{k,m} = \sqrt{M\beta_k} s_{m,k}$ with effective amplitude
$\rho_k = \sqrt{M\tilde{\rho}_k\beta_k}$. -/
theorem equivalentChannel_algebraic_reduction {M K N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (hC : Cᴴ * C = 1) (w : Fin K → Fin N)
    (ρTilde β : Fin K → ℝ) (hρ : ∀ k, 0 ≤ ρTilde k) (hβ : ∀ k, 0 ≤ β k)
    (S : Matrix (Fin M) (Fin K) ℂ) (ΞUnder : Matrix (Fin N) (Fin M) ℂ) :
    let H : Matrix (Fin M) (Fin K) ℂ := Matrix.of fun m k ↦ (Real.sqrt (M * β k) : ℂ) * S m k
    let ρ : Fin K → ℝ := fun k ↦ Real.sqrt (M * ρTilde k * β k)
    let YUnder := receivedSignalCodebook C (oneHotIndicator N K w) ρTilde H ΞUnder
    (Cᴴ * YUnder)ᵀ = equivalentChannelSignal S (oneHotMatrix K N w ρ) (Cᴴ * ΞUnder)ᵀ := by
  intro H ρ YUnder
  have hYUnder :
      YUnder =
        C * oneHotIndicator N K w * Matrix.diagonal (fun k ↦ (Real.sqrt (ρTilde k) : ℂ)) *
          Hᵀ + ΞUnder :=
    receivedSignalCodebook_def C (oneHotIndicator N K w) ρTilde H ΞUnder
  have hmul :
      Cᴴ * YUnder =
        oneHotIndicator N K w * Matrix.diagonal (fun k ↦ (Real.sqrt (ρTilde k) : ℂ)) * Hᵀ +
          Cᴴ * ΞUnder := by
    rw [hYUnder, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC,
      Matrix.one_mul]
  rw [hmul, Matrix.transpose_add, equivalentChannelSignal_def]
  congr 1
  ext m j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    oneHotIndicator_apply, oneHotMatrix_apply, H, ρ]
  have hleft :
      (∑ k : Fin K,
        (∑ k' : Fin K,
          (if j = w k' then (1 : ℂ) else 0) *
            (if k' = k then (Real.sqrt (ρTilde k') : ℂ) else 0)) *
          ((Real.sqrt (M * β k) : ℂ) * S m k)) =
        ∑ k : Fin K,
          (if j = w k then (Real.sqrt (ρTilde k) : ℂ) else 0) *
            ((Real.sqrt (M * β k) : ℂ) * S m k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hleft]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hj : j = w k
  · simp only [hj, ↓reduceIte]
    have hsqrt :
        Real.sqrt (ρTilde k) * Real.sqrt (M * β k) = Real.sqrt (M * ρTilde k * β k) := by
      have hMb : 0 ≤ (M : ℝ) * β k := mul_nonneg (Nat.cast_nonneg M) (hβ k)
      rw [← Real.sqrt_mul (hρ k)]
      congr 1
      ring
    calc
      (Real.sqrt (ρTilde k) : ℂ) * ((Real.sqrt (M * β k) : ℂ) * S m k)
          = S m k * ((Real.sqrt (ρTilde k) * Real.sqrt (M * β k) : ℝ) : ℂ) := by
        push_cast
        ring
      _ = S m k * (Real.sqrt (M * ρTilde k * β k) : ℂ) := by rw [hsqrt]
  · simp [hj]

end SignalModels

section ProbabilisticInvariance

open TauCeti.Probability

/-- Unitary/isometric codebook despreading $z \mapsto \mathbf{C}^H z$ preserves an isotropic
proper complex Gaussian noise vector $\mathcal{N}_{\mathbb{C}}(0, \sigma^2 \mathbf{I}_N)$
whenever $\mathbf{C}^H \mathbf{C} = \mathbf{I}_N$. -/
theorem map_conjTranspose_isometry_properComplexGaussianMeasure {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (hC : Cᴴ * C = 1) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map (fun z ↦ Cᴴ *ᵥ z) =
      properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hpos : ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ)
  have hcov :
      Cᴴ * ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * (Cᴴ)ᴴ =
        (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hC]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hpos Cᴴ 0
  rw [hcov] at haff
  simpa only [Matrix.mulVec_zero, add_zero] using haff

/-- Rescaling an isotropic Rayleigh fading channel vector
$\mathbf{h}_k \sim \mathcal{N}_{\mathbb{C}}(0, \beta_k \mathbf{I}_M)$ by $(M\beta_k)^{-1/2}$
produces a normalized column $\mathbf{s}_k \sim \mathcal{N}_{\mathbb{C}}(0, M^{-1}\mathbf{I}_M)$. -/
theorem map_channel_normalization_properComplexGaussianMeasure {M : ℕ} (hM : 0 < M)
    {β : ℝ} (hβ : 0 < β) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) ((β : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
        (fun h ↦ (((Real.sqrt (M * β))⁻¹ : ℝ) : ℂ) • h) =
      properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  have hpos : ((β : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hβ.le)
  let c : ℝ := (Real.sqrt (M * β))⁻¹
  let L : Matrix (Fin M) (Fin M) ℂ := (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hL (h : Fin M → ℂ) : L *ᵥ h = (c : ℂ) • h := by
    ext m
    simp [L, Matrix.smul_mulVec]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcsq : c * (β * c) = (M : ℝ)⁻¹ := by
    dsimp [c]
    have hmul : (Real.sqrt (M * β))⁻¹ * (Real.sqrt (M * β))⁻¹ = (M * β)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc
      (Real.sqrt (M * β))⁻¹ * (β * (Real.sqrt (M * β))⁻¹)
          = β * ((Real.sqrt (M * β))⁻¹ * (Real.sqrt (M * β))⁻¹) := by ring
      _ = β * (M * β)⁻¹ := by rw [hmul]
      _ = (M : ℝ)⁻¹ := by field_simp
  have hcov :
      L * ((β : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Lᴴ =
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    have hcstar : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    simp only [L, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hcstar, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    congr 1
    exact_mod_cast hcsq
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) hpos L 0
  rw [hcov] at haff
  simpa only [hL, Matrix.mulVec_zero, add_zero, smul_zero] using haff

end ProbabilisticInvariance

section SpectralEfficiencyAndComplexity

/-- Overall channel uses $T_{\mathrm{tot}} = n + \frac{B - L_0}{L} 2^L$ of the two-phase scheme. -/
def twoPhaseChannelUses (n B L₀ L : ℕ) : ℝ :=
  (n : ℝ) + ((B : ℝ) - (L₀ : ℝ)) / (L : ℝ) * (2 : ℝ) ^ L

/-- Definitional unfolding of `twoPhaseChannelUses`. -/
theorem twoPhaseChannelUses_def (n B L₀ L : ℕ) :
    twoPhaseChannelUses n B L₀ L =
      (n : ℝ) + ((B : ℝ) - (L₀ : ℝ)) / (L : ℝ) * (2 : ℝ) ^ L := by rfl

/-- When $B - L_0 = (J - 1) L$ with $L > 0$, the overall channel uses equal
$n + (J - 1) 2^L$. -/
theorem twoPhaseChannelUses_eq {n B L₀ L J : ℕ} (hL : 0 < L)
    (hpart : B - L₀ = (J - 1) * L) (hBL : L₀ ≤ B) :
    twoPhaseChannelUses n B L₀ L = (n : ℝ) + ((J - 1 : ℕ) : ℝ) * (2 : ℝ) ^ L := by
  rw [twoPhaseChannelUses_def]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hsub : (B : ℝ) - (L₀ : ℝ) = ((J - 1 : ℕ) : ℝ) * (L : ℝ) := by
    have h1 : ((B - L₀ : ℕ) : ℝ) = (B : ℝ) - (L₀ : ℝ) := Nat.cast_sub hBL
    rw [← h1, hpart, Nat.cast_mul]
  rw [hsub, mul_div_cancel_right₀ _ hL_ne]

/-- Overall spectral efficiency $\mu_{\mathrm{tot}}^{(p)} = \frac{K B}{n + (B - L_0) 2^L / L}$. -/
def twoPhaseSpectralEfficiency (K n B L₀ L : ℕ) : ℝ :=
  ((K : ℝ) * (B : ℝ)) / twoPhaseChannelUses n B L₀ L

/-- Definitional unfolding of `twoPhaseSpectralEfficiency`. -/
theorem twoPhaseSpectralEfficiency_def (K n B L₀ L : ℕ) :
    twoPhaseSpectralEfficiency K n B L₀ L =
      ((K : ℝ) * (B : ℝ)) / twoPhaseChannelUses n B L₀ L := by rfl

private lemma two_pow_div_strictMono_from_two {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    (2 : ℝ) ^ k / (k : ℝ) < (2 : ℝ) ^ m / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : (2 : ℝ) ^ m / (m : ℝ) < (2 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_lt_div_iff₀ hm_pos hm1_pos, pow_succ]
      have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      nlinarith
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with rfl | hlt
    · exact hstep
    · exact lt_trans (ih hlt) hstep

/-- Complexity scaling inequality from Section V.B: for $1 \le L < L_0 < B$ with
$(L, L_0) \neq (1, 2)$ (where equality holds), the Phase 1 complexity factor
$(B L_0^{-1} - 1) 2^{L_0}$ strictly exceeds the Phase 2 complexity factor
$(B - L_0) L^{-1} 2^L$. -/
theorem phaseOneComplexity_gt_phaseTwoComplexity {B L₀ L : ℕ}
    (hL : 1 ≤ L) (hLL₀ : L < L₀) (hL₀B : L₀ < B) (h12 : ¬ (L = 1 ∧ L₀ = 2)) :
    ((B : ℝ) - (L₀ : ℝ)) / (L₀ : ℝ) * (2 : ℝ) ^ L₀ >
      ((B : ℝ) - (L₀ : ℝ)) / (L : ℝ) * (2 : ℝ) ^ L := by
  have hB_pos : (0 : ℝ) < (B : ℝ) - (L₀ : ℝ) := by
    have : (L₀ : ℝ) < (B : ℝ) := Nat.cast_lt.mpr hL₀B
    linarith
  have hmono : (2 : ℝ) ^ L / (L : ℝ) < (2 : ℝ) ^ L₀ / (L₀ : ℝ) := by
    rcases eq_or_lt_of_le hL with rfl | hL2
    · have hL₀_gt : 2 < L₀ := by omega
      have h1_eq : (2 : ℝ) ^ 1 / ((1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) := by norm_num
      rw [h1_eq]
      exact two_pow_div_strictMono_from_two (by decide) hL₀_gt
    · exact two_pow_div_strictMono_from_two hL2 hLL₀
  have h1 : ((B : ℝ) - (L₀ : ℝ)) / (L₀ : ℝ) * (2 : ℝ) ^ L₀ =
      ((B : ℝ) - (L₀ : ℝ)) * ((2 : ℝ) ^ L₀ / (L₀ : ℝ)) := by ring
  have h2 : ((B : ℝ) - (L₀ : ℝ)) / (L : ℝ) * (2 : ℝ) ^ L =
      ((B : ℝ) - (L₀ : ℝ)) * ((2 : ℝ) ^ L / (L : ℝ)) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left hmono hB_pos

/-- Equivalent rewritten form $((B / L_0) - 1) 2^{L_0} > (B - L_0) L^{-1} 2^L$ matching the
paper's display when $1 \le L < L_0 < B$ and $(L, L_0) \neq (1, 2)$. -/
theorem phaseOneComplexity_gt_phaseTwoComplexity' {B L₀ L : ℕ}
    (hL : 1 ≤ L) (hLL₀ : L < L₀) (hL₀B : L₀ < B) (h12 : ¬ (L = 1 ∧ L₀ = 2)) :
    ((B : ℝ) * (L₀ : ℝ)⁻¹ - 1) * (2 : ℝ) ^ L₀ >
      ((B : ℝ) - (L₀ : ℝ)) * (L : ℝ)⁻¹ * (2 : ℝ) ^ L := by
  have hL₀_ne : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrewrite : (B : ℝ) * (L₀ : ℝ)⁻¹ - 1 = ((B : ℝ) - (L₀ : ℝ)) / (L₀ : ℝ) := by
    field_simp
  rw [hrewrite, ← div_eq_mul_inv]
  exact phaseOneComplexity_gt_phaseTwoComplexity hL hLL₀ hL₀B h12

end SpectralEfficiencyAndComplexity

section PerformanceMetrics

/-- Empirical per-user error probability across $J_{\mathrm{sub}}$ second-phase sub-blocks:
$P_e = K^{-1}\sum_{k=1}^K \mathbb{I}(\exists l,\, \mathbf{x}_{l,k} \neq \bar{\mathbf{x}}_{l,k})$. -/
def empiricalPerUserErrorProb {Jsub K N : ℕ}
    (X XBar : Fin Jsub → Matrix (Fin K) (Fin N) ℂ) : ℝ := by
  classical
  exact (K : ℝ)⁻¹ * ∑ k : Fin K, if ∃ l : Fin Jsub, X l k ≠ XBar l k then (1 : ℝ) else 0

/-- Definitional unfolding of `empiricalPerUserErrorProb`. -/
theorem empiricalPerUserErrorProb_def {Jsub K N : ℕ}
    (X XBar : Fin Jsub → Matrix (Fin K) (Fin N) ℂ) :
    empiricalPerUserErrorProb X XBar =
      by
        classical
        exact (K : ℝ)⁻¹ * ∑ k : Fin K,
          if ∃ l : Fin Jsub, X l k ≠ XBar l k then (1 : ℝ) else 0 := by rfl

/-- `empiricalPerUserErrorProb` is nonnegative and bounded above by $1$ when $0 < K$. -/
theorem empiricalPerUserErrorProb_mem_Icc {Jsub K N : ℕ} (hK : 0 < K)
    (X XBar : Fin Jsub → Matrix (Fin K) (Fin N) ℂ) :
    empiricalPerUserErrorProb X XBar ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [empiricalPerUserErrorProb_def, Set.mem_Icc]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨mul_nonneg (inv_nonneg.mpr hK_pos.le)
    (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num), ?_⟩
  have hle :
      (∑ k : Fin K, if ∃ l : Fin Jsub, X l k ≠ XBar l k then (1 : ℝ) else 0) ≤
        ∑ _ : Fin K, (1 : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, (if ∃ l : Fin Jsub, X l k ≠ XBar l k then (1 : ℝ) else 0)
        ≤ (K : ℝ)⁻¹ * ∑ _ : Fin K, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hK_pos.le)
    _ = 1 := by simp [hK_pos.ne']

/-- Empirical mean-square error $\mathrm{MSE} = \frac{1}{K}\sum_{k=1}^K \|\mathbf{x}_k -
\hat{\mathbf{x}}_k\|^2$ of an estimator $\hat{\mathbf{X}} \in \mathbb{C}^{K \times N}$. -/
def empiricalMSE {K N : ℕ} (X XHat : Matrix (Fin K) (Fin N) ℂ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin N, Complex.normSq (X k j - XHat k j)

/-- Definitional unfolding of `empiricalMSE`. -/
theorem empiricalMSE_def {K N : ℕ} (X XHat : Matrix (Fin K) (Fin N) ℂ) :
    empiricalMSE X XHat =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin N, Complex.normSq (X k j - XHat k j) := by rfl

/-- Nonnegativity of `empiricalMSE`. -/
theorem empiricalMSE_nonneg {K N : ℕ} (X XHat : Matrix (Fin K) (Fin N) ℂ) :
    0 ≤ empiricalMSE X XHat := by
  rw [empiricalMSE_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)

/-- Exact trace representation connecting `empiricalMSE` to the empirical error covariance matrix
$K^{-1}(\mathbf{X} - \hat{\mathbf{X}})^H (\mathbf{X} - \hat{\mathbf{X}})$: its trace equals
`empiricalMSE X XHat`. -/
theorem empiricalMSE_eq_re_trace_errorCov {K N : ℕ} (X XHat : Matrix (Fin K) (Fin N) ℂ) :
    empiricalMSE X XHat =
      ((K : ℝ)⁻¹ * (((X - XHat)ᴴ * (X - XHat)).trace).re) := by
  rw [empiricalMSE_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- Finite-system Bayes posterior weight $p(\hat{\mathbf{X}}(w) \mid \mathbf{Y}, \mathbf{S})$ over
uniform one-hot codeword assignments $w : \mathrm{Fin}\,K \to \mathrm{Fin}\,N$ under AWGN variance
$\sigma^2$. -/
def bayesPosteriorWeight (M K N : ℕ) (σSq : ℝ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin K) ℂ) (w : Fin K → Fin N) : ℝ :=
  Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
      Complex.normSq ((Y - S * oneHotMatrix K N w (fun _ ↦ 1)) m j)) /
    ∑ w' : Fin K → Fin N,
      Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
        Complex.normSq ((Y - S * oneHotMatrix K N w' (fun _ ↦ 1)) m j))

/-- Definitional unfolding of `bayesPosteriorWeight`. -/
theorem bayesPosteriorWeight_def (M K N : ℕ) (σSq : ℝ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin K) ℂ) (w : Fin K → Fin N) :
    bayesPosteriorWeight M K N σSq Y S w =
      Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
          Complex.normSq ((Y - S * oneHotMatrix K N w (fun _ ↦ 1)) m j)) /
        ∑ w' : Fin K → Fin N,
          Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
            Complex.normSq ((Y - S * oneHotMatrix K N w' (fun _ ↦ 1)) m j)) := by rfl

/-- For $0 < N$ and $\sigma^2 > 0$, `bayesPosteriorWeight` is strictly positive, sums to $1$
over all $N^K$ assignments $w : \mathrm{Fin}\,K \to \mathrm{Fin}\,N$, and strictly decreases with
squared residual $\|\mathbf{Y} - \mathbf{S}\hat{\mathbf{X}}(w)\|_F^2$. -/
theorem sum_bayesPosteriorWeight_eq_one (M K N : ℕ) (hN : 0 < N) (σSq : ℝ) (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin N) ℂ) (S : Matrix (Fin M) (Fin K) ℂ) :
    (∀ w, 0 < bayesPosteriorWeight M K N σSq Y S w) ∧
      (∑ w : Fin K → Fin N, bayesPosteriorWeight M K N σSq Y S w) = 1 ∧
      (∀ w₁ w₂,
        (∑ m : Fin M, ∑ j : Fin N,
          Complex.normSq ((Y - S * oneHotMatrix K N w₁ (fun _ ↦ 1)) m j)) <
        (∑ m : Fin M, ∑ j : Fin N,
          Complex.normSq ((Y - S * oneHotMatrix K N w₂ (fun _ ↦ 1)) m j)) →
        bayesPosteriorWeight M K N σSq Y S w₂ < bayesPosteriorWeight M K N σSq Y S w₁) := by
  let g : (Fin K → Fin N) → ℝ := fun w ↦
    Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
      Complex.normSq ((Y - S * oneHotMatrix K N w (fun _ ↦ 1)) m j))
  have hsum : 0 < ∑ w : Fin K → Fin N, g w :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨fun w ↦ div_pos (Real.exp_pos _) hsum, ?_, ?_⟩
  · simp_rw [bayesPosteriorWeight_def]
    change (∑ w : Fin K → Fin N, g w / ∑ w' : Fin K → Fin N, g w') = 1
    rw [← Finset.sum_div, div_self hsum.ne']
  · intro w₁ w₂ hlt
    simp_rw [bayesPosteriorWeight_def]
    change g w₂ / ∑ w' : Fin K → Fin N, g w' < g w₁ / ∑ w' : Fin K → Fin N, g w'
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hsum
    exact mul_lt_mul_of_neg_left hlt (neg_lt_zero.mpr (inv_pos.mpr hσ))

end PerformanceMetrics

section IntendedDomainWitness

/-- Normalized $2 \times 2$ Hadamard unitary codebook $\mathbf{C} \in \mathbb{C}^{2 \times 2}$
for $L = 1$ bit per second-phase sub-block. -/
def hadamardTwoCodebook : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]

/-- Definitional unfolding of `hadamardTwoCodebook`. -/
theorem hadamardTwoCodebook_def :
    hadamardTwoCodebook = ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]] := by rfl

/-- The $2 \times 2$ Hadamard codebook has orthonormal columns:
$\mathbf{C}^H \mathbf{C} = \mathbf{I}_2$. -/
theorem hadamardTwoCodebook_conjTranspose_mul_self :
    hadamardTwoCodebookᴴ * hadamardTwoCodebook = 1 := by
  ext i j
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hr, Complex.ofReal_inv, Complex.ofReal_ofNat]
  fin_cases i <;> fin_cases j <;>
    simp [hadamardTwoCodebook_def, Matrix.mul_apply, Fin.sum_univ_two, hsq] <;> ring

/-- Non-degenerate intended-domain witness with $K = 4$ active users (with codeword collisions),
$M = 2$ receive antennas, $L = 1$ ($N = 2$ orthogonal codewords), $B = 100, L_0 = 16, n = 500$,
verifying simultaneous satisfaction of the orthogonal codebook reduction, unitary Gaussian noise
invariance, and channel-use formula. -/
theorem intendedDomain_systemModel_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 4 → Fin 2) (ρTilde β : Fin 4 → ℝ),
      Cᴴ * C = 1 ∧
      (∀ k, 0 < ρTilde k) ∧
      (∀ k, 0 < β k) ∧
      w 0 = w 2 ∧
      (∀ (S : Matrix (Fin 2) (Fin 4) ℂ) (ΞUnder : Matrix (Fin 2) (Fin 2) ℂ),
        let H : Matrix (Fin 2) (Fin 4) ℂ :=
          Matrix.of fun m k ↦ (Real.sqrt (2 * β k) : ℂ) * S m k
        let ρ : Fin 4 → ℝ := fun k ↦ Real.sqrt (2 * ρTilde k * β k)
        let YUnder := receivedSignalCodebook C (oneHotIndicator 2 4 w) ρTilde H ΞUnder
        (Cᴴ * YUnder)ᵀ =
          equivalentChannelSignal S (oneHotMatrix 4 2 w ρ) (Cᴴ * ΞUnder)ᵀ) ∧
      twoPhaseChannelUses 500 100 16 1 = 668 := by
  refine ⟨hadamardTwoCodebook, ![0, 1, 0, 1], ![1, 1, 1, 1], ![1, 2, 1 / 2, 3],
    hadamardTwoCodebook_conjTranspose_mul_self, ?_, ?_, rfl, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> norm_num
  · intro S ΞUnder
    exact equivalentChannel_algebraic_reduction hadamardTwoCodebook
      hadamardTwoCodebook_conjTranspose_mul_self ![0, 1, 0, 1]
      ![1, 1, 1, 1] ![1, 2, 1 / 2, 3]
      (fun k ↦ by fin_cases k <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num) S ΞUnder
  · norm_num [twoPhaseChannelUses_def]

end IntendedDomainWitness

end Papers.arxiv_2306_15193

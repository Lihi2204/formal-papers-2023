module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v3), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05352.StructuredCovariances
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Practical Channel Estimation: Fast LMMSE Simplification, Channel Models & Baselines

Formalizes Sections IV, IV-B, IV-C, and IV-D of `arXiv:2307.05352v3`.

## Main declarations

- `Papers.arxiv_2307_05352.lsObservation_eq_add_rotated_noise`,
  `Papers.arxiv_2307_05352.hasLaw_conjTranspose_mulVec_isotropic`: unitary pilot denoising
  reduction `Aᴴ y = h + Aᴴ n` preserving isotropic complex Gaussian noise law.
- `Papers.arxiv_2307_05352.unitary_mul_spectralCov_mul_conjTranspose_inv`,
  `Papers.arxiv_2307_05352.condLmmseGain_spectralCov_unitary`,
  `Papers.arxiv_2307_05352.condLmmse_spectralCov_unitary`,
  `Papers.arxiv_2307_05352.exists_counterexample_eq_lmmse_vae_simple`: fast diagonalized
  conditional LMMSE estimator (repaired `\label{eq:lmmse-vae-simple}`) and explicit `1 × 1`
  unitary-DFT counterexample showing the printed factor `1 + c_θ(z) ⊙ ς⁻² 1` disagrees with the
  exact filter `c_θ(z) ⊙ (c_θ(z) + ς² 1)⁻¹`.
- `Papers.arxiv_2307_05352.ulaSteeringVec_norm_sq`,
  `Papers.arxiv_2307_05352.isHermitian_spatialCovMatrix`,
  `Papers.arxiv_2307_05352.posSemidef_spatialCovMatrix`,
  `Papers.arxiv_2307_05352.posSemidef_kronecker_spatialCov`,
  `Papers.arxiv_2307_05352.multipathChannelMatrix_norm_le`: 3GPP ULA spatial channel covariance
  matrix properties (`eq:ccm-3gpp`), uncorrelated-scattering Kronecker covariance, and geometric
  multipath channel matrix bound (`subsec:channel-models`).
- `Papers.arxiv_2307_05352.isHermitian_sampleCovMatrix`,
  `Papers.arxiv_2307_05352.posSemidef_sampleCovMatrix`,
  `Papers.arxiv_2307_05352.genieCovEstimator_eq_condLmmse`,
  `Papers.arxiv_2307_05352.globalCovEstimator_eq_condLmmse`: baseline sample covariance
  properties and LMMSE equivalence of `genieCovEstimator` and `globalCovEstimator`
  (`eq:genie-cov`, `eq:global-cov`).

## Source correspondence

- `content/practical.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Kronecker Matrix.Norms.L2Operator

/-! ### 1. Unitary Pilot Denoising Reduction -/

section UnitaryDenoising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pre-multiplying a linear observation `y = A h + n` with unitary pilot matrix `A` by `Aᴴ`
yields the denoising model `Aᴴ y = h + Aᴴ n` (`content/practical.tex:22-24`). -/
theorem lsObservation_eq_add_rotated_noise {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (h n : EuclideanSpace ℂ ι) :
    lsEstimator A (linearObservation A h n) =
      h + WithLp.toLp 2 (Aᴴ *ᵥ n.ofLp) := by
  have hAHA : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  apply WithLp.ofLp_injective
  rw [lsEstimator_ofLp, linearObservation_ofLp, WithLp.ofLp_add, WithLp.ofLp_toLp,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, hAHA, Matrix.one_mulVec]

/-- Unitary rotation preserves an isotropic zero-mean complex Gaussian noise law
(`content/practical.tex:24-27`). -/
theorem hasLaw_conjTranspose_mulVec_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    {n : Ω → EuclideanSpace ℂ ι} {ς : ℝ}
    (hn : HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Aᴴ *ᵥ (n ω).ofLp))
      (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P := by
  have hn_ofLp : HasLaw (fun ω ↦ (n ω).ofLp)
      (properComplexGaussianMeasure 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P :=
    (hasLaw_complexGaussianEuclidean_iff_ofLp _ _).mp hn
  have hpsd : ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    have hsmul : (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) = (ς ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul (sq_nonneg ς)
  have haff := hn_ofLp.affine_properComplexGaussianMeasure hpsd Aᴴ 0
  have hmean : Aᴴ *ᵥ (0 : ι → ℂ) + 0 = (0 : EuclideanSpace ℂ ι).ofLp := by
    simp [Matrix.mulVec_zero]
  have hAH_A : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  have hcov : Aᴴ * ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) * (Aᴴ)ᴴ =
      (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hAH_A]
  rw [hmean, hcov] at haff
  simp only [add_zero] at haff
  exact (hasLaw_complexGaussianEuclidean_iff_ofLp _ _).mpr haff

end UnitaryDenoising

/-! ### 2. Fast Diagonalized LMMSE Simplification (`subsec:complexity`) & Erratum #2 -/

section FastLmmse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonalization of `(A * Qᴴ * diag(c) * Q * Aᴴ + ς² 1)⁻¹` when `A` and `Q` are unitary
and `∀ i, 0 ≤ c i`, `0 < ς` (`content/practical.tex:166-169`). -/
theorem unitary_mul_spectralCov_mul_conjTranspose_inv {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {ς : ℝ} (hς : 0 < ς) :
    (A * spectralCov Q c * Aᴴ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
      (Q * Aᴴ)ᴴ * Matrix.diagonal (fun i : ι ↦ (((c i + ς ^ 2)⁻¹ : ℝ) : ℂ)) * (Q * Aᴴ) := by
  have hQA_unit : Q * Aᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    have hAH : Aᴴ ∈ Matrix.unitaryGroup ι ℂ :=
      (Matrix.mem_unitaryGroup_iff).mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA)
    exact Submonoid.mul_mem (Matrix.unitaryGroup ι ℂ) hQ hAH
  have hcov : A * spectralCov Q c * Aᴴ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) =
      spectralCov (Q * Aᴴ) (fun i ↦ c i + ς ^ 2) := by
    simpa only [vaeRealObsCov_def] using vaeRealObsCov_spectralCov hQ hA c ς
  have hne : ∀ i : ι, c i + ς ^ 2 ≠ 0 :=
    fun i ↦ (add_pos_of_nonneg_of_pos (hc i) (sq_pos_of_pos hς)).ne'
  rw [hcov, spectralCov_inv hQA_unit hne, spectralCov_def]

/-- Fast diagonalized Wiener gain for `C = spectralCov Q c`, unitary `A`, unitary `Q`, `0 ≤ c`,
and `0 < ς`: `condLmmseGain (spectralCov Q c) A (ς² 1) = Qᴴ diag(c_i / (c_i + ς²)) Q Aᴴ`. -/
theorem condLmmseGain_spectralCov_unitary {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {ς : ℝ} (hς : 0 < ς) :
    condLmmseGain (spectralCov Q c) A ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      Qᴴ * Matrix.diagonal (fun i : ι ↦ ((c i * (c i + ς ^ 2)⁻¹ : ℝ) : ℂ)) * (Q * Aᴴ) := by
  have hQQH : Q * Qᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hQ
  have hAHA : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  have hQAH : (Q * Aᴴ)ᴴ = A * Qᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hmid : (Q * Aᴴ) * (A * Qᴴ) = 1 := by
    calc
      (Q * Aᴴ) * (A * Qᴴ) = Q * ((Aᴴ * A) * Qᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAHA, Matrix.one_mul, hQQH]
  have hinv := unitary_mul_spectralCov_mul_conjTranspose_inv hQ hA hc hς
  rw [condLmmseGain_def, hinv, spectralCov_def, hQAH]
  calc
    (Qᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) * Q) * Aᴴ *
        (A * Qᴴ * Matrix.diagonal (fun i ↦ (((c i + ς ^ 2)⁻¹ : ℝ) : ℂ)) * (Q * Aᴴ))
        = Qᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) * ((Q * Aᴴ) * (A * Qᴴ)) *
            Matrix.diagonal (fun i ↦ (((c i + ς ^ 2)⁻¹ : ℝ) : ℂ)) * (Q * Aᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = Qᴴ * (Matrix.diagonal (fun i ↦ (c i : ℂ)) *
            Matrix.diagonal (fun i ↦ (((c i + ς ^ 2)⁻¹ : ℝ) : ℂ))) * (Q * Aᴴ) := by
          rw [hmid, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Qᴴ * Matrix.diagonal (fun i : ι ↦ ((c i * (c i + ς ^ 2)⁻¹ : ℝ) : ℂ)) * (Q * Aᴴ) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]

/-- Repaired fast conditional LMMSE evaluation (`eq:lmmse-vae-simple`,
`content/practical.tex:171-174`) for `C_θ(z) = Qᴴ diag(c_θ(z)) Q`, unitary `Q` and `A`,
`0 ≤ c_θ z`, and `0 < ς`: the diagonal filter entries are `c_θ(z)_i / (c_θ(z)_i + ς²)`
(`= (1 + ς² c_θ(z)_i⁻¹)⁻¹` when `c_θ(z)_i ≠ 0`), rather than `1 + c_θ(z)_i / ς²`. -/
theorem condLmmse_spectralCov_unitary {κ : Type*} {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    (μ_θ : κ → EuclideanSpace ℂ ι) {c_θ : κ → ι → ℝ} (hc : ∀ z i, 0 ≤ c_θ z i)
    {ς : ℝ} (hς : 0 < ς) (z : κ) (y : EuclideanSpace ℂ ι) :
    condLmmse μ_θ (fun w ↦ spectralCov Q (c_θ w)) A ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) z y =
      μ_θ z + WithLp.toLp 2
        ((Qᴴ * Matrix.diagonal (fun i : ι ↦ ((c_θ z i * (c_θ z i + ς ^ 2)⁻¹ : ℝ) : ℂ)) * Q) *ᵥ
          (Aᴴ *ᵥ y.ofLp - (μ_θ z).ofLp)) := by
  have hAHA : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  have hvec : Aᴴ *ᵥ y.ofLp - (μ_θ z).ofLp = Aᴴ *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAHA, Matrix.one_mulVec]
  rw [condLmmse_def, condLmmseGain_spectralCov_unitary hQ hA (hc z) hς]
  congr 2
  rw [← Matrix.mul_assoc (Qᴴ * _), ← Matrix.mulVec_mulVec, ← hvec]

/-- Scalar identity connecting the zero-safe Wiener filter entry `c / (c + ς²)` to the inverse-form
expression `(1 + ς² c⁻¹)⁻¹` when `c ≠ 0` (`content/practical.tex:171-174`). -/
theorem wienerFilter_diag_eq {c ς : ℝ} (hc : c ≠ 0) (hς : 0 < ς) :
    c * (c + ς ^ 2)⁻¹ = (1 + ς ^ 2 * c⁻¹)⁻¹ := by
  have hς2 : ς ^ 2 ≠ 0 := (sq_pos_of_pos hς).ne'
  field_simp [hc, hς2]

/-- Counterexample witnessing Erratum #2 (`content/practical.tex:171-174`): for `N = 1`, `Q = A
= F₁ = 1` (unitary), `μ_θ = 0`, `c_θ = 1`,
`ς = 1`, and `y = ![1]`, the exact conditional LMMSE estimator evaluates to `![1 / 2]`, whereas the
printed expression replacing `c_θ / (c_θ + ς²)` with `1 + c_θ ς⁻²` evaluates to `![2]`. -/
theorem exists_counterexample_eq_lmmse_vae_simple :
    ∃ (Q A : Matrix (Fin 1) (Fin 1) ℂ) (μ_θ : Unit → EuclideanSpace ℂ (Fin 1))
      (c_θ : Unit → Fin 1 → ℝ) (ς : ℝ) (y : EuclideanSpace ℂ (Fin 1)),
      Q ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      A ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      (∀ i, 0 < c_θ () i) ∧ 0 < ς ∧
      condLmmse μ_θ (fun w ↦ spectralCov Q (c_θ w)) A ((ς ^ 2 : ℂ) • 1) () y ≠
        μ_θ () + WithLp.toLp 2
          ((Qᴴ * Matrix.diagonal (fun i ↦ ((1 + c_θ () i * (ς ^ 2)⁻¹ : ℝ) : ℂ)) * Q) *ᵥ
            (Aᴴ *ᵥ y.ofLp - (μ_θ ()).ofLp)) := by
  let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.dftMatrix 1
  let μ_θ : Unit → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
  let c_θ : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
  let y : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  refine ⟨Q, Q, μ_θ, c_θ, 1, y, Matrix.dftMatrix_mem_unitaryGroup 1,
    Matrix.dftMatrix_mem_unitaryGroup 1, fun _ ↦ zero_lt_one, zero_lt_one, ?_⟩
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v.ofLp 0) heq
  rw [condLmmse_spectralCov_unitary (Matrix.dftMatrix_mem_unitaryGroup 1)
    (Matrix.dftMatrix_mem_unitaryGroup 1) μ_θ (fun _ _ ↦ zero_le_one) zero_lt_one () y] at h0
  simp only [Q, μ_θ, c_θ, y, dftMatrix_one, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mulVec, WithLp.ofLp_zero, zero_add,
    WithLp.ofLp_toLp, sub_zero, Matrix.mulVec_diagonal] at h0
  norm_num at h0

end FastLmmse

/-! ### 3. 3GPP Spatial Covariance (`eq:ccm-3gpp`), Multipath Channels & Baselines -/

section ChannelModelsAndBaselines

/-- Squared Euclidean norm of the `N`-element half-wavelength ULA steering vector
`ulaSteeringVec N ϑ` equals `N` (`content/practical.tex:192`). -/
theorem ulaSteeringVec_norm_sq (N : ℕ) (ϑ : ℝ) :
    ‖WithLp.toLp 2 (ulaSteeringVec N ϑ)‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : Fin N, ‖ulaSteeringVec N ϑ k‖ ^ 2 = 1 := by
    intro k
    rw [ulaSteeringVec_apply, norm_star]
    have harg : Complex.I * Real.pi * Real.sin ϑ * ((k : ℕ) : ℂ) =
        ((Real.pi * Real.sin ϑ * (k : ℕ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp_rw [hterm]
  simp

private theorem continuous_ulaSteeringVec_apply (N : ℕ) (j : Fin N) :
    Continuous (fun ϑ : ℝ ↦ ulaSteeringVec N ϑ j) := by
  have heq : (fun ϑ : ℝ ↦ ulaSteeringVec N ϑ j) =
      fun ϑ : ℝ ↦ star (Complex.exp (Complex.I * Real.pi * Real.sin ϑ * ((j : ℕ) : ℂ))) :=
    funext fun ϑ ↦ ulaSteeringVec_apply N ϑ j
  rw [heq]
  exact continuous_star.comp (Complex.continuous_exp.comp
    (((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul
      continuous_const)))

private theorem intervalIntegrable_spatialEntry {N : ℕ} {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi) (j k : Fin N) :
    IntervalIntegrable
      (fun ϑ ↦ (g ϑ : ℂ) * ulaSteeringVec N ϑ j * star (ulaSteeringVec N ϑ k))
      volume (-Real.pi) Real.pi := by
  have hprod_cont : Continuous (fun ϑ ↦ ulaSteeringVec N ϑ j * star (ulaSteeringVec N ϑ k)) :=
    (continuous_ulaSteeringVec_apply N j).mul
      (continuous_star.comp (continuous_ulaSteeringVec_apply N k))
  have hg_c : IntervalIntegrable (fun ϑ ↦ (g ϑ : ℂ)) volume (-Real.pi) Real.pi :=
    ⟨hg_int.1.ofReal, hg_int.2.ofReal⟩
  have hmul : IntervalIntegrable
      (fun ϑ ↦ (g ϑ : ℂ) * (ulaSteeringVec N ϑ j * star (ulaSteeringVec N ϑ k)))
      volume (-Real.pi) Real.pi :=
    hg_c.mul_continuousOn hprod_cont.continuousOn
  simpa only [mul_assoc] using hmul

/-- The 3GPP ULA spatial covariance matrix `spatialCovMatrix N g` (`eq:ccm-3gpp`) is Hermitian. -/
theorem isHermitian_spatialCovMatrix (N : ℕ) {g : ℝ → ℝ} :
    (spatialCovMatrix N g).IsHermitian := by
  ext j k
  rw [Matrix.conjTranspose_apply, spatialCovMatrix_apply, spatialCovMatrix_apply]
  rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- The 3GPP ULA spatial covariance matrix `spatialCovMatrix N g` (`eq:ccm-3gpp`) is positive
semidefinite whenever `g` is integrable and nonnegative on `[-π, π]`. -/
theorem posSemidef_spatialCovMatrix (N : ℕ) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi)
    (hg_nn : ∀ ϑ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ϑ) :
    (spatialCovMatrix N g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_spatialCovMatrix N) ?_
  intro x
  have hsum_int : ∀ j k : Fin N, IntervalIntegrable
      (fun ϑ ↦ star (x j) * ((g ϑ : ℂ) * ulaSteeringVec N ϑ j *
        star (ulaSteeringVec N ϑ k)) * x k)
      volume (-Real.pi) Real.pi := fun j k ↦
    ((intervalIntegrable_spatialEntry hg_int j k).const_mul _).mul_const _
  have hquad_eq : star x ⬝ᵥ (spatialCovMatrix N g *ᵥ x) =
      ∫ ϑ in (-Real.pi)..Real.pi,
        (g ϑ : ℂ) * ((star x ⬝ᵥ ulaSteeringVec N ϑ) * star (star x ⬝ᵥ ulaSteeringVec N ϑ)) := by
    calc
      star x ⬝ᵥ (spatialCovMatrix N g *ᵥ x)
          = ∑ j : Fin N, ∑ k : Fin N,
              star (x j) * (spatialCovMatrix N g j k) * x k := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc]
      _ = ∑ j : Fin N, ∑ k : Fin N, ∫ ϑ in (-Real.pi)..Real.pi,
              star (x j) * ((g ϑ : ℂ) * ulaSteeringVec N ϑ j *
                star (ulaSteeringVec N ϑ k)) * x k := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [spatialCovMatrix_apply, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_mul_const]
      _ = ∑ j : Fin N, ∫ ϑ in (-Real.pi)..Real.pi,
              ∑ k : Fin N, star (x j) * ((g ϑ : ℂ) * ulaSteeringVec N ϑ j *
                star (ulaSteeringVec N ϑ k)) * x k := by
            refine Finset.sum_congr rfl fun j _ ↦
              (intervalIntegral.integral_finsetSum fun k _ ↦ hsum_int j k).symm
      _ = ∫ ϑ in (-Real.pi)..Real.pi,
              ∑ j : Fin N, ∑ k : Fin N, star (x j) * ((g ϑ : ℂ) * ulaSteeringVec N ϑ j *
                star (ulaSteeringVec N ϑ k)) * x k := by
            refine (intervalIntegral.integral_finsetSum fun j _ ↦ ?_).symm
            convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hsum_int j k using 1
            ext ϑ; simp
      _ = ∫ ϑ in (-Real.pi)..Real.pi,
              (g ϑ : ℂ) * ((star x ⬝ᵥ ulaSteeringVec N ϑ) *
                star (star x ⬝ᵥ ulaSteeringVec N ϑ)) := by
            refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
  have hreal_eq : star x ⬝ᵥ (spatialCovMatrix N g *ᵥ x) =
      ((∫ ϑ in (-Real.pi)..Real.pi, g ϑ * ‖star x ⬝ᵥ ulaSteeringVec N ϑ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hquad_eq, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
    have hmc : (star x ⬝ᵥ ulaSteeringVec N ϑ) * star (star x ⬝ᵥ ulaSteeringVec N ϑ) =
        ((‖star x ⬝ᵥ ulaSteeringVec N ϑ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hmc, Complex.ofReal_mul]
  rw [hreal_eq, Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun ϑ hϑ ↦ ?_
  exact mul_nonneg (hg_nn ϑ hϑ) (sq_nonneg _)

/-- Uncorrelated-scattering Kronecker spatial covariance `C_tx ⊗ C_rx` (`content/practical.tex:196`)
is positive semidefinite whenever both factor covariance matrices are positive semidefinite. -/
theorem posSemidef_kronecker_spatialCov {Ntx Nrx : ℕ}
    {Ctx : Matrix (Fin Ntx) (Fin Ntx) ℂ} {Crx : Matrix (Fin Nrx) (Fin Nrx) ℂ}
    (hCtx : Ctx.PosSemidef) (hCrx : Crx.PosSemidef) :
    (Ctx ⊗ₖ Crx).PosSemidef :=
  hCtx.kronecker hCrx

/-- Operator-norm triangle bound for the geometric multipath channel matrix
`H = ∑ ℓ, exp(-2 π j f_c τ_ℓ) • G_ℓ` (`content/practical.tex:204`):
`‖H‖ ≤ ∑ ℓ, ‖G_ℓ‖`. -/
theorem multipathChannelMatrix_norm_le {Nrx Ntx L : ℕ}
    (G : Fin L → Matrix (Fin Nrx) (Fin Ntx) ℂ) (f_c : ℝ) (τ : Fin L → ℝ) :
    ‖multipathChannelMatrix L G f_c τ‖ ≤ ∑ ℓ : Fin L, ‖G ℓ‖ := by
  rw [multipathChannelMatrix_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  have harg : (-2 * Real.pi * Complex.I * (f_c : ℂ) * (τ ℓ : ℂ)) =
      ((-2 * Real.pi * f_c * τ ℓ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_smul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The empirical sample covariance matrix `sampleCovMatrix Tr hTrain` (`content/practical.tex:233`)
is positive semidefinite. -/
theorem posSemidef_sampleCovMatrix {ι : Type*} [Finite ι]
    (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) :
    (sampleCovMatrix Tr hTrain).PosSemidef := by
  have hsum : (∑ i : Fin Tr, Matrix.vecMulVec (hTrain i) (star (hTrain i))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star (hTrain i)
  have hsmul : ((Tr : ℂ)⁻¹) • ∑ i : Fin Tr, Matrix.vecMulVec (hTrain i) (star (hTrain i)) =
      ((Tr : ℝ)⁻¹) • ∑ i : Fin Tr, Matrix.vecMulVec (hTrain i) (star (hTrain i)) := by
    ext j k
    simp [Complex.real_smul]
  rw [sampleCovMatrix_def, hsmul]
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg Tr))

/-- The empirical sample covariance matrix `sampleCovMatrix Tr hTrain` (`content/practical.tex:233`)
is Hermitian. -/
theorem isHermitian_sampleCovMatrix {ι : Type*} [Finite ι]
    (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) :
    (sampleCovMatrix Tr hTrain).IsHermitian :=
  (posSemidef_sampleCovMatrix Tr hTrain).isHermitian

/-- `genieCovEstimator C_δ A S_n y` equals the zero-mean conditional LMMSE estimator
`condLmmse (fun _ ↦ 0) (fun _ ↦ C_δ) A S_n () y` (`eq:genie-cov`). -/
theorem genieCovEstimator_eq_condLmmse {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (C_δ : Matrix ι ι ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    genieCovEstimator C_δ A S_n y =
      condLmmse (fun _ : Unit ↦ 0) (fun _ : Unit ↦ C_δ) A S_n () y := by
  apply WithLp.ofLp_injective
  simp [genieCovEstimator_ofLp, condLmmse_ofLp, Matrix.mulVec_zero, sub_zero]

/-- `globalCovEstimator Tr hTrain A S_n y` equals the zero-mean conditional LMMSE estimator with
empirical sample covariance `sampleCovMatrix Tr hTrain` (`eq:global-cov`). -/
theorem globalCovEstimator_eq_condLmmse {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (y : EuclideanSpace ℂ ν) :
    globalCovEstimator Tr hTrain A S_n y =
      condLmmse (fun _ : Unit ↦ 0) (fun _ : Unit ↦ sampleCovMatrix Tr hTrain) A S_n () y := by
  rw [globalCovEstimator_def, genieCovEstimator_eq_condLmmse]

end ChannelModelsAndBaselines

end Papers.arxiv_2307_05352

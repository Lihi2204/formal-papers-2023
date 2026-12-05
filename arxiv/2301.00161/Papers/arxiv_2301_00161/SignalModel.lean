module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.MonotonePushforward
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passive and Active RIS Signal Models and Noise Power Analysis

Formalization of the passive and active reconfigurable intelligent surface (RIS) signal models,
coherent $N^2$ passive array gain, active amplification matrix factorization, dynamic thermal
noise statistics under proper complex Gaussian laws, single-element reflection power law, and
MU-MISO received signal and SINR power decomposition from `arXiv:2301.00161v1`.

## Main declarations

* `Papers.arxiv_2301_00161.phaseShiftMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2301_00161.phaseShiftMatrix_mul_conjTranspose_self`,
  `Papers.arxiv_2301_00161.euclideanNormSq_passiveReflectedSignal`: unitarity of the passive
  phase-shift matrix $\mathbf{\Theta}$ and Euclidean power preservation of
  $\mathbf{\Theta}\mathbf{x}$.
* `Papers.arxiv_2301_00161.coherentPhaseShifts`,
  `Papers.arxiv_2301_00161.norm_dotProduct_conj_passiveReflectedSignal_le`,
  `Papers.arxiv_2301_00161.dotProduct_conj_passiveReflectedSignal_coherent`,
  `Papers.arxiv_2301_00161.norm_sq_passive_coherent_unit`: coherent phase alignment achieving
  the $N^2$ passive RIS array gain.
* `Papers.arxiv_2301_00161.frobeniusNormSq_amplificationMatrix_mul_phaseShiftMatrix`,
  `Papers.arxiv_2301_00161.exists_amplification_phase_eq_risBeamformingMatrix`,
  `Papers.arxiv_2301_00161.activeReflectedSignalNoStatic_eq_add`: Frobenius norm squared,
  polar factorization $\mathbf{P}\mathbf{\Theta} = \mathbf{\Psi}$, and additive signal/noise
  decomposition for active RISs.
* `Papers.arxiv_2301_00161.properComplexGaussianMeasure_zero_smul_one_eq_map`,
  `Papers.arxiv_2301_00161.integral_dynamicNoise_apply`,
  `Papers.arxiv_2301_00161.integral_euclideanNormSq_dynamicNoise`: zero expectation and expected
  squared Euclidean norm $\sigma_v^2 \sum_{n=1}^N p_n^2$ of amplified dynamic thermal noise under
  $\mathcal{CN}(\mathbf{0}_N, \sigma_v^2 \mathbf{I}_N)$.
* `Papers.arxiv_2301_00161.singleElementReflectionGain`,
  `Papers.arxiv_2301_00161.singleElementReflectedPower`,
  `Papers.arxiv_2301_00161.integral_norm_sq_singleElement_activeRIS`: single-element active RIS
  reflection power law $P_y = G P_x + G \sigma_v^2 + \sigma_s^2$.
* `Papers.arxiv_2301_00161.receivedSignal_split`,
  `Papers.arxiv_2301_00161.userSINR_eq_desired_div_interferencePlusNoise`,
  `Papers.arxiv_2301_00161.userSINR_pos`: MU-MISO received signal decomposition into desired
  signal, multi-user interference, active RIS dynamic noise, and AWGN, together with explicit
  SINR power ratios and positivity.

## Source correspondence

* Section II-A (`sec:model`, `subsec:model1`, `eqn:passive_model`):
  `phaseShiftMatrix_conjTranspose_mul_self`, `phaseShiftMatrix_mul_conjTranspose_self`,
  `euclideanNormSq_passiveReflectedSignal`, `coherentPhaseShifts`,
  `norm_dotProduct_conj_passiveReflectedSignal_le`,
  `dotProduct_conj_passiveReflectedSignal_coherent`, `norm_sq_passive_coherent_unit`.
* Section II-B (`subsec:model2`, `eqn:active_model`):
  `frobeniusNormSq_amplificationMatrix_mul_phaseShiftMatrix`,
  `exists_amplification_phase_eq_risBeamformingMatrix`, `activeReflectedSignalNoStatic_eq_add`,
  `properComplexGaussianMeasure_zero_smul_one_eq_map`, `integral_dynamicNoise_apply`,
  `integral_euclideanNormSq_dynamicNoise`.
* Section II-C (`subsec:model3`, `eqn:signal`) and Section IV (`sec:Precoding`):
  `receivedSignal_split`, `userSINR_eq_desired_div_interferencePlusNoise`, `userSINR_pos`.
* Section V-A (`sec:sim`, `sub:vr:sm`, `eqn:active_model_power`):
  `singleElementReflectionGain`, `singleElementReflectedPower`,
  `integral_norm_sq_singleElement_activeRIS`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

/-! ### Unitary and Power-Preserving Properties of Passive RIS -/

private lemma star_exp_ofReal_mul_I_mul_self (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [← Complex.exp_add]

private lemma exp_neg_arg_mul_I_mul_self (z : ℂ) :
    Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  simp

/-- Left-unitarity $\mathbf{\Theta}^{\mathrm{H}} \mathbf{\Theta} = \mathbf{I}_N$ of the passive
RIS diagonal phase-shift matrix. -/
@[simp]
theorem phaseShiftMatrix_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ = 1 := by
  rw [phaseShiftMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  exact star_exp_ofReal_mul_I_mul_self (θ i)

/-- Right-unitarity $\mathbf{\Theta} \mathbf{\Theta}^{\mathrm{H}} = \mathbf{I}_N$ of the passive
RIS diagonal phase-shift matrix. -/
@[simp]
theorem phaseShiftMatrix_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ * (phaseShiftMatrix θ)ᴴ = 1 := by
  rw [phaseShiftMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  rw [mul_comm]
  exact star_exp_ofReal_mul_I_mul_self (θ i)

/-- Passive RIS reflection preserves the squared Euclidean norm $\|\mathbf{\Theta}\mathbf{x}\|_2^2
= \|\mathbf{x}\|_2^2$ of any incident complex signal vector. -/
@[simp]
theorem euclideanNormSq_passiveReflectedSignal {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) :
    euclideanNormSq (passiveReflectedSignal θ x) = euclideanNormSq x := by
  rw [euclideanNormSq_def, euclideanNormSq_def]
  simp only [passiveReflectedSignal_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Coherent Phase Alignment and $N^2$ Passive Array Gain -/

/-- Coherent RIS phase shifts $\theta_n = -\arg(f_n^* g_n)$ aligning all $N$ reflected paths to
add constructively with zero phase at the receiver. -/
def coherentPhaseShifts {N : ℕ} (f g : Fin N → ℂ) : Fin N → ℝ :=
  fun n ↦ -Complex.arg (star (f n) * g n)

/-- Definitional unfolding of `coherentPhaseShifts`. -/
theorem coherentPhaseShifts_def {N : ℕ} (f g : Fin N → ℂ) :
    coherentPhaseShifts f g = fun n ↦ -Complex.arg (star (f n) * g n) :=
  rfl

/-- Elementwise evaluation of `coherentPhaseShifts`. -/
@[simp]
theorem coherentPhaseShifts_apply {N : ℕ} (f g : Fin N → ℂ) (n : Fin N) :
    coherentPhaseShifts f g n = -Complex.arg (star (f n) * g n) :=
  rfl

/-- Triangle inequality upper bound $|\mathbf{f}^{\mathrm{H}} \mathbf{\Theta} \mathbf{g}| \le
\sum_{n=1}^N |f_n|\,|g_n|$ on the cascaded passive RIS link amplitude for arbitrary phase shifts. -/
theorem norm_dotProduct_conj_passiveReflectedSignal_le {N : ℕ}
    (f g : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖dotProduct (star f) (passiveReflectedSignal θ g)‖ ≤ ∑ n : Fin N, ‖f n‖ * ‖g n‖ := by
  rw [dotProduct]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [Pi.star_apply, passiveReflectedSignal_apply, norm_mul, norm_star,
    Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]

/-- Under coherent phase shifts $\theta = \mathrm{coherentPhaseShifts}(f, g)$, the cascaded link
inner product equals the real nonnegative sum $\sum_{n=1}^N |f_n|\,|g_n|$. -/
theorem dotProduct_conj_passiveReflectedSignal_coherent {N : ℕ} (f g : Fin N → ℂ) :
    dotProduct (star f) (passiveReflectedSignal (coherentPhaseShifts f g) g) =
      ((∑ n : Fin N, ‖f n‖ * ‖g n‖ : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Pi.star_apply, passiveReflectedSignal_apply, coherentPhaseShifts_apply]
  rw [mul_left_comm, exp_neg_arg_mul_I_mul_self, norm_mul, norm_star, Complex.ofReal_mul]

/-- Coherent passive RIS reflection achieves the maximum cascaded amplitude
$|\mathbf{f}^{\mathrm{H}} \mathbf{\Theta} \mathbf{g}| = \sum_{n=1}^N |f_n|\,|g_n|$. -/
theorem norm_dotProduct_conj_passiveReflectedSignal_coherent {N : ℕ} (f g : Fin N → ℂ) :
    ‖dotProduct (star f) (passiveReflectedSignal (coherentPhaseShifts f g) g)‖ =
      ∑ n : Fin N, ‖f n‖ * ‖g n‖ := by
  rw [dotProduct_conj_passiveReflectedSignal_coherent, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg (f n)) (norm_nonneg (g n))

/-- Quadratic $N^2$ passive RIS array gain: when all $N$ channel coefficients have unit modulus,
coherent phase alignment yields $|\mathbf{f}^{\mathrm{H}} \mathbf{\Theta} \mathbf{g}|^2 = N^2$. -/
theorem norm_sq_passive_coherent_unit {N : ℕ} {f g : Fin N → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖g n‖ = 1) :
    ‖dotProduct (star f) (passiveReflectedSignal (coherentPhaseShifts f g) g)‖ ^ 2 =
      (N : ℝ) ^ 2 := by
  rw [norm_dotProduct_conj_passiveReflectedSignal_coherent]
  simp [hf, hg]

/-! ### Active RIS Amplification Matrix and Diagonal Factorization -/

/-- Squared Frobenius norm $\|\mathbf{P}\mathbf{\Theta}\|_F^2 = \sum_{n=1}^N p_n^2$ of the active
RIS beamforming matrix $\mathbf{P}\mathbf{\Theta}$. -/
theorem frobeniusNormSq_amplificationMatrix_mul_phaseShiftMatrix {N : ℕ}
    (p θ : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, ‖(amplificationMatrix p * phaseShiftMatrix θ) i j‖ ^ 2) =
      ∑ n : Fin N, p n ^ 2 := by
  rw [amplificationMatrix_mul_phaseShiftMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Complex.norm_exp_ofReal_mul_I]
  · intro j _ hij
    simp [hij.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Polar factorization of any merged complex RIS beamforming vector $\bm{\psi} \in \mathbb{C}^N$
into nonnegative amplification factors $p_n = |\psi_n^*| \ge 0$ and phase shifts
$\theta_n = \arg(\psi_n^*)$ satisfying $\mathbf{P}\mathbf{\Theta} = \mathbf{\Psi}$. -/
theorem exists_amplification_phase_eq_risBeamformingMatrix {N : ℕ} (ψ : Fin N → ℂ) :
    ∃ p θ : Fin N → ℝ, (∀ n, 0 ≤ p n) ∧
      amplificationMatrix p * phaseShiftMatrix θ = risBeamformingMatrix ψ := by
  refine ⟨fun n ↦ ‖star (ψ n)‖, fun n ↦ Complex.arg (star (ψ n)),
    fun n ↦ norm_nonneg _, ?_⟩
  rw [amplificationMatrix_mul_phaseShiftMatrix, risBeamformingMatrix_def]
  congr 1
  ext n
  exact Complex.norm_mul_exp_arg_mul_I (star (ψ n))

/-- Decomposition of the static-noise-free active RIS reflected signal into a passive phase-shifted
amplified incident signal plus amplified dynamic thermal noise:
$\mathbf{y} = \mathbf{\Theta}(\mathbf{P}\mathbf{x}) + \mathbf{P}\mathbf{\Theta}\mathbf{v}$. -/
theorem activeReflectedSignalNoStatic_eq_add {N : ℕ}
    (p θ : Fin N → ℝ) (x v : Fin N → ℂ) :
    activeReflectedSignalNoStatic p θ x v =
      passiveReflectedSignal θ (fun n ↦ (p n : ℂ) * x n) +
        (amplificationMatrix p * phaseShiftMatrix θ).mulVec v := by
  ext n
  rw [activeReflectedSignalNoStatic_apply, Pi.add_apply, passiveReflectedSignal_apply,
    amplificationMatrix_mul_phaseShiftMatrix, Matrix.mulVec_diagonal]
  ring

/-! ### Dynamic Thermal Noise under $\mathcal{CN}(\mathbf{0}_N, \sigma_v^2 \mathbf{I}_N)$ -/

private lemma posSemidef_ofReal_sq_smul_one (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  have hσSq : (0 : ℝ) ≤ σ ^ 2 := by
    rw [sq]
    exact mul_nonneg hσ hσ
  rw [← Complex.ofReal_pow, Complex.coe_smul]
  exact Matrix.PosSemidef.one.smul hσSq

private lemma integral_coord_properComplexGaussianMeasure_zero {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    ∫ z : Fin N → ℂ, z n ∂TauCeti.Probability.properComplexGaussianMeasure 0 C = 0 := by
  have hint : Integrable (fun z : Fin N → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  let projN : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) n
  have hproj := projN.integral_comp_comm hint
  simpa [projN] using hproj.trans
    (congrArg (fun f : Fin N → ℂ ↦ f n)
      (TauCeti.Probability.integral_id_properComplexGaussianMeasure (0 : Fin N → ℂ) C))

/-- Scaling a standard centered proper complex Gaussian vector $\mathbf{v}_0 \sim
\mathcal{CN}(\mathbf{0}_N, \mathbf{I}_N)$ by $\sigma_v \ge 0$ yields the isotropic law
$\mathcal{CN}(\mathbf{0}_N, \sigma_v^2 \mathbf{I}_N)$. -/
theorem properComplexGaussianMeasure_zero_smul_one_eq_map {N : ℕ}
    {σv : ℝ} (hσv : 0 ≤ σv) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σv ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        (1 : Matrix (Fin N) (Fin N) ℂ)).map (fun v ↦ (σv : ℂ) • v) := by
  let L : Matrix (Fin N) (Fin N) ℂ := (σv : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      (σv ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hmul : (σv : ℂ) * (σv : ℂ) = (σv ^ 2 : ℂ) := by
      nth_rw 2 [← Complex.conj_ofReal σv]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hσv, Complex.ofReal_pow]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [L] using hmul
    · simp [L, hij]
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin N → ℂ) (Matrix.PosSemidef.one : (1 : Matrix (Fin N) (Fin N) ℂ).PosSemidef) L 0
  rw [hcov] at hmap
  simpa [L, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, add_zero]
    using hmap.symm

/-- Each coordinate of the amplified dynamic thermal noise vector
$\mathbf{P}\mathbf{\Theta}\mathbf{v}$ has zero expectation under
$\mathbf{v} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_v^2 \mathbf{I}_N)$. -/
theorem integral_dynamicNoise_apply {N : ℕ} (p θ : Fin N → ℝ)
    {σv : ℝ} (hσv : 0 ≤ σv) (n : Fin N) :
    ∫ v : Fin N → ℂ, ((amplificationMatrix p * phaseShiftMatrix θ).mulVec v) n
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σv ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
  rw [properComplexGaussianMeasure_zero_smul_one_eq_map hσv,
    integral_map (by fun_prop) (by fun_prop)]
  let μ₁ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    (1 : Matrix (Fin N) (Fin N) ℂ)
  have hint : ∀ j : Fin N, Integrable
      (fun v : Fin N → ℂ ↦
        (amplificationMatrix p * phaseShiftMatrix θ) n j * ((σv : ℂ) * v j)) μ₁ :=
    fun j ↦ (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (0 : Fin N → ℂ) 1 j 1 (by simp)).integrable le_rfl).const_mul _).const_mul _
  simp_rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  simp [μ₁, integral_const_mul, integral_coord_properComplexGaussianMeasure_zero]

/-- Expected squared Euclidean norm (average power) of the amplified dynamic thermal noise:
$\mathbb{E}\!\left[\|\mathbf{P}\mathbf{\Theta}\mathbf{v}\|_2^2\right] =
\sigma_v^2 \sum_{n=1}^N p_n^2$ under
$\mathbf{v} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_v^2 \mathbf{I}_N)$. -/
theorem integral_euclideanNormSq_dynamicNoise {N : ℕ} (p θ : Fin N → ℝ)
    {σv : ℝ} (hσv : 0 ≤ σv) :
    ∫ v : Fin N → ℂ,
      euclideanNormSq ((amplificationMatrix p * phaseShiftMatrix θ).mulVec v)
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σv ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        σv ^ 2 * ∑ n : Fin N, p n ^ 2 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((σv ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
  have hC : ((σv ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    posSemidef_ofReal_sq_smul_one N hσv
  have hpoint : ∀ v : Fin N → ℂ,
      euclideanNormSq ((amplificationMatrix p * phaseShiftMatrix θ).mulVec v) =
        ∑ n : Fin N, p n ^ 2 * ‖v n‖ ^ 2 := by
    intro v
    rw [euclideanNormSq_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [amplificationMatrix_mul_phaseShiftMatrix, Matrix.mulVec_diagonal, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hpoint]
  have hint : ∀ n : Fin N, Integrable (fun v : Fin N → ℂ ↦ p n ^ 2 * ‖v n‖ ^ 2) μ := by
    intro n
    have hn : Integrable (fun v : Fin N → ℂ ↦ ‖v n‖ ^ 2) μ := by
      simpa using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin N → ℂ) ((σv ^ 2 : ℂ) • 1) n
    exact hn.const_mul (p n ^ 2)
  rw [integral_finsetSum Finset.univ fun n _ ↦ hint n]
  have hvar : ∀ n : Fin N, ∫ v : Fin N → ℂ, ‖v n‖ ^ 2 ∂μ = σv ^ 2 := by
    intro n
    have h := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin N → ℂ) hC n
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h
    have hre : ((σv : ℂ) ^ 2).re = σv ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact h.trans hre
  simp_rw [integral_const_mul, hvar, ← Finset.sum_mul, mul_comm]

/-! ### Single-Element Active RIS Reflection Power Law -/

/-- Reflection power gain $G := p^2$ of a single active RIS element with amplification factor
$p \in \mathbb{R}$. -/
def singleElementReflectionGain (p : ℝ) : ℝ :=
  p ^ 2

/-- Definitional unfolding of `singleElementReflectionGain`. -/
@[simp]
theorem singleElementReflectionGain_def (p : ℝ) :
    singleElementReflectionGain p = p ^ 2 :=
  rfl

/-- Total reflected signal-plus-noise power $P_y = G P_x + G \sigma_v^2 + \sigma_s^2$ of a single
active RIS element with reflection gain $G$, incident signal power $P_x$, dynamic noise variance
$\sigma_v^2$, and static noise variance $\sigma_s^2$. -/
def singleElementReflectedPower (G Px σvSq σsSq : ℝ) : ℝ :=
  G * Px + G * σvSq + σsSq

/-- Definitional unfolding of `singleElementReflectedPower`. -/
theorem singleElementReflectedPower_def (G Px σvSq σsSq : ℝ) :
    singleElementReflectedPower G Px σvSq σsSq = G * Px + G * σvSq + σsSq :=
  rfl

private lemma memLp_and_moments_of_hasLaw_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hv : HasLaw v
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) P) :
    MemLp v 2 P ∧ (∫ ω, v ω ∂P = 0) ∧ (∫ ω, ‖v ω‖ ^ 2 ∂P = σ ^ 2) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hm0 : Measurable (fun z : Fin 1 → ℂ ↦ z 0) := measurable_pi_apply 0
  have hmem_coord : MemLp (fun z : Fin 1 → ℂ ↦ z 0) 2 μ :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      0 ((σ ^ 2 : ℂ) • 1) 0 2 (by simp)
  have hmem_id : MemLp (id : ℂ → ℂ) 2 (P.map v) := by
    rw [hv.map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm0.aemeasurable).mpr hmem_coord
  have hmem_v : MemLp v 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hv.aemeasurable).mp hmem_id
  have hmean : ∫ ω, v ω ∂P = 0 := by
    have hid : AEStronglyMeasurable (id : ℂ → ℂ) (P.map v) := aestronglyMeasurable_id
    have h1 : ∫ ω, v ω ∂P = ∫ x : ℂ, x ∂(P.map v) :=
      (integral_map hv.aemeasurable hid).symm
    have h2 : ∫ x : ℂ, x ∂(μ.map (fun z : Fin 1 → ℂ ↦ z 0)) = ∫ z : Fin 1 → ℂ, z 0 ∂μ :=
      integral_map (f := fun x : ℂ ↦ x) hm0.aemeasurable aestronglyMeasurable_id
    rw [h1, hv.map_eq, h2]
    exact integral_coord_properComplexGaussianMeasure_zero ((σ ^ 2 : ℂ) • 1) 0
  have hpow : ∫ ω, ‖v ω‖ ^ 2 ∂P = σ ^ 2 := by
    have hcont : AEStronglyMeasurable (fun w : ℂ ↦ ‖w‖ ^ 2) (P.map v) :=
      (by fun_prop : Continuous (fun w : ℂ ↦ ‖w‖ ^ 2)).aestronglyMeasurable
    have h1 : ∫ ω, ‖v ω‖ ^ 2 ∂P = ∫ w : ℂ, ‖w‖ ^ 2 ∂(P.map v) :=
      (integral_map hv.aemeasurable hcont).symm
    rw [h1, hv.map_eq, integral_map hm0.aemeasurable (by fun_prop)]
    have h := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (posSemidef_ofReal_sq_smul_one 1 hσ) 0
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h
    have hre : ((σ : ℂ) ^ 2).re = σ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact h.trans hre
  exact ⟨hmem_v, hmean, hpow⟩

private lemma integral_two_mul_re_mul_star_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℂ) {f g : Ω → ℂ}
    (hind : IndepFun f g P) (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hg_mean : ∫ ω, g ω ∂P = 0) :
    Integrable (fun ω ↦ 2 * (c * (f ω * star (g ω))).re) P ∧
      ∫ ω, 2 * (c * (f ω * star (g ω))).re ∂P = 0 := by
  have hint_prod : Integrable (fun ω ↦ f ω * star (g ω)) P :=
    hf.integrable_mul hg.star
  have hint_re : Integrable (fun ω ↦ 2 * (c * (f ω * star (g ω))).re) P :=
    ((hint_prod.const_mul c).re).const_mul 2
  refine ⟨hint_re, ?_⟩
  have hind' : IndepFun f (fun ω ↦ star (g ω)) P :=
    hind.comp measurable_id continuous_star.measurable
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hg1_star : Integrable (fun ω ↦ star (g ω)) P := (hg.star).integrable one_le_two
  have hstar_mean : ∫ ω, star (g ω) ∂P = 0 := by
    have hcomm := Complex.conjCLE.integral_comp_comm (μ := P) g
    rw [hg_mean, map_zero] at hcomm
    simpa [Complex.star_def] using hcomm
  have hprod_zero : ∫ ω, f ω * star (g ω) ∂P = 0 := by
    rw [hind'.integral_fun_mul_eq_mul_integral hf1.aestronglyMeasurable
      hg1_star.aestronglyMeasurable, hstar_mean, mul_zero]
  rw [integral_const_mul, ← RCLike.re_eq_complex_re,
    integral_re (hint_prod.const_mul c),
    integral_const_mul, hprod_zero, mul_zero, RCLike.re_eq_complex_re,
    Complex.zero_re, mul_zero]

private lemma norm_sq_active_scalar_expand (a x v ns : ℂ) :
    ‖a * x + a * v + ns‖ ^ 2 =
      ‖a‖ ^ 2 * ‖x‖ ^ 2 + ‖a‖ ^ 2 * ‖v‖ ^ 2 + ‖ns‖ ^ 2 +
        2 * ((a * star a) * (x * star v)).re +
        2 * (a * (x * star ns)).re +
        2 * (a * (v * star ns)).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_add]
  simp only [norm_mul, mul_pow, Complex.normSq_eq_norm_sq, Complex.star_def]
  have h1 : ((a * x + a * v) * starRingEnd ℂ ns).re =
      (a * (x * starRingEnd ℂ ns)).re + (a * (v * starRingEnd ℂ ns)).re := by
    rw [add_mul, Complex.add_re]
    ring_nf
  have h2 : (a * x * starRingEnd ℂ (a * v)).re =
      (a * starRingEnd ℂ a * (x * starRingEnd ℂ v)).re := by
    rw [map_mul]
    ring_nf
  rw [h1, h2]
  ring

/-- Single-element active RIS reflection power law: for independent incident signal $x$,
centered dynamic noise $v \sim \mathcal{CN}(0, \sigma_v^2)$, and centered static noise
$n_{\mathrm{s}} \sim \mathcal{CN}(0, \sigma_s^2)$ on a probability space $(\Omega, P)$, the
reflected signal $y = p e^{j\theta} x + p e^{j\theta} v + n_{\mathrm{s}}$ has expected power
$\mathbb{E}[|y|^2] = G P_x + G \sigma_v^2 + \sigma_s^2$ with $G = p^2$. -/
theorem integral_norm_sq_singleElement_activeRIS
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x v ns : Ω → ℂ} (p θ : ℝ) {σv σs : ℝ} (hσv : 0 ≤ σv) (hσs : 0 ≤ σs)
    (hxv : IndepFun x v P) (hxns : IndepFun x ns P) (hvns : IndepFun v ns P)
    (hx : MemLp x 2 P)
    (hv : HasLaw v
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σv ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) P)
    (hns : HasLaw ns
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σs ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) P) :
    ∫ ω, ‖(p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * x ω +
        (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * v ω + ns ω‖ ^ 2 ∂P =
      singleElementReflectedPower (singleElementReflectionGain p)
        (∫ ω, ‖x ω‖ ^ 2 ∂P) (σv ^ 2) (σs ^ 2) := by
  obtain ⟨hv2, hv_mean, hv_pow⟩ := memLp_and_moments_of_hasLaw_complexGaussian hσv hv
  obtain ⟨hns2, hns_mean, hns_pow⟩ := memLp_and_moments_of_hasLaw_complexGaussian hσs hns
  let a : ℂ := (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have ha_sq : ‖a‖ ^ 2 = p ^ 2 := by
    simp only [a, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hint_sq : ∀ {f : Ω → ℂ}, MemLp f 2 P → Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
    intro f hf
    have h : Integrable (fun ω ↦ ‖f ω‖ * ‖f ω‖) P := hf.norm.integrable_mul hf.norm
    simpa only [← sq] using h
  have hint_x : Integrable (fun ω ↦ ‖a‖ ^ 2 * ‖x ω‖ ^ 2) P :=
    (hint_sq hx).const_mul (‖a‖ ^ 2)
  have hint_v : Integrable (fun ω ↦ ‖a‖ ^ 2 * ‖v ω‖ ^ 2) P :=
    (hint_sq hv2).const_mul (‖a‖ ^ 2)
  have hint_ns : Integrable (fun ω ↦ ‖ns ω‖ ^ 2) P := hint_sq hns2
  obtain ⟨hint_xv, hzero_xv⟩ :=
    integral_two_mul_re_mul_star_eq_zero (a * star a) hxv hx hv2 hv_mean
  obtain ⟨hint_xns, hzero_xns⟩ :=
    integral_two_mul_re_mul_star_eq_zero a hxns hx hns2 hns_mean
  obtain ⟨hint_vns, hzero_vns⟩ :=
    integral_two_mul_re_mul_star_eq_zero a hvns hv2 hns2 hns_mean
  have h12 : Integrable (fun ω ↦ ‖a‖ ^ 2 * ‖x ω‖ ^ 2 + ‖a‖ ^ 2 * ‖v ω‖ ^ 2) P :=
    hint_x.add hint_v
  have h123 : Integrable (fun ω ↦
      ‖a‖ ^ 2 * ‖x ω‖ ^ 2 + ‖a‖ ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2) P :=
    h12.add hint_ns
  have h1234 : Integrable (fun ω ↦
      ‖a‖ ^ 2 * ‖x ω‖ ^ 2 + ‖a‖ ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2 +
        2 * ((a * star a) * (x ω * star (v ω))).re) P :=
    h123.add hint_xv
  have h12345 : Integrable (fun ω ↦
      ‖a‖ ^ 2 * ‖x ω‖ ^ 2 + ‖a‖ ^ 2 * ‖v ω‖ ^ 2 + ‖ns ω‖ ^ 2 +
        2 * ((a * star a) * (x ω * star (v ω))).re +
        2 * (a * (x ω * star (ns ω))).re) P :=
    h1234.add hint_xns
  change ∫ ω, ‖a * x ω + a * v ω + ns ω‖ ^ 2 ∂P = _
  simp_rw [norm_sq_active_scalar_expand a]
  rw [integral_add h12345 hint_vns, integral_add h1234 hint_xns,
    integral_add h123 hint_xv, integral_add h12 hint_ns, integral_add hint_x hint_v,
    integral_const_mul, integral_const_mul,
    ha_sq, hv_pow, hns_pow, hzero_xv, hzero_xns, hzero_vns]
  rw [singleElementReflectedPower_def, singleElementReflectionGain_def]
  ring

/-- Single-element active RIS reflection power law under mutual independence
`iIndepFun ![x, v, ns] P`. -/
theorem integral_norm_sq_singleElement_activeRIS_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x v ns : Ω → ℂ} (p θ : ℝ) {σv σs : ℝ} (hσv : 0 ≤ σv) (hσs : 0 ≤ σs)
    (hind : iIndepFun ![x, v, ns] P)
    (hx : MemLp x 2 P)
    (hv : HasLaw v
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σv ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) P)
    (hns : HasLaw ns
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σs ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)) P) :
    ∫ ω, ‖(p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * x ω +
        (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * v ω + ns ω‖ ^ 2 ∂P =
      singleElementReflectedPower (singleElementReflectionGain p)
        (∫ ω, ‖x ω‖ ^ 2 ∂P) (σv ^ 2) (σs ^ 2) :=
  integral_norm_sq_singleElement_activeRIS p θ hσv hσs
    (hind.indepFun (by decide : (0 : Fin 3) ≠ 1))
    (hind.indepFun (by decide : (0 : Fin 3) ≠ 2))
    (hind.indepFun (by decide : (1 : Fin 3) ≠ 2))
    hx hv hns

/-! ### MU-MISO Received Signal and SINR Power Decomposition -/

/-- Decomposition of user $k$'s received baseband signal $r_k$ into desired signal
$\bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_k s_k$, multi-user interference
$\sum_{j \ne k} \bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_j s_j$, active RIS dynamic thermal
noise $(\mathbf{f}_k^{\mathrm{H}} \mathbf{P}\mathbf{\Theta}) \mathbf{v}$, and user AWGN $z_k$. -/
theorem receivedSignal_split {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) (s : Fin K → ℂ) (v : Fin N → ℂ)
    (z : Fin K → ℂ) (k : Fin K) :
    receivedSignal net bf s v z k =
      dotProduct
          (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
          (bf.w k) * s k +
        (∑ j ∈ Finset.univ.erase k,
          dotProduct
            (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
            (bf.w j) * s j) +
        dotProduct
          (fun n ↦ ∑ r : Fin N,
            star (net.f k r) * (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) r n)
          v +
        z k := by
  rw [receivedSignal_def, dotProduct_sum]
  have hsig :
      (∑ j : Fin K,
          dotProduct
            (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
            (s j • bf.w j)) =
        dotProduct
            (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
            (bf.w k) * s k +
          ∑ j ∈ Finset.univ.erase k,
            dotProduct
              (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
              (bf.w j) * s j := by
    simp only [dotProduct_smul, smul_eq_mul, mul_comm (s _)]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  have hnoise :
      dotProduct (fun n ↦ star (net.f k n))
          ((amplificationMatrix bf.p * phaseShiftMatrix bf.θ).mulVec v) =
        dotProduct
          (fun n ↦ ∑ r : Fin N,
            star (net.f k r) * (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) r n)
          v := by
    rw [Matrix.dotProduct_mulVec]
    rfl
  rw [hsig, hnoise]

/-- Explicit SINR power ratio $\gamma_k =
\frac{|\bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_k|^2}
{\sum_{j \ne k} |\bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_j|^2 +
\|\mathbf{f}_k^{\mathrm{H}} \mathbf{\Psi}\|_2^2 \sigma_v^2 + \sigma^2}$ at user $k$. -/
theorem userSINR_eq_desired_div_interferencePlusNoise {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (w : Fin K → Fin M → ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    userSINR net w Ψ k =
      ‖dotProduct (equivChannelConj net Ψ k) (w k)‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, ‖dotProduct (equivChannelConj net Ψ k) (w j)‖ ^ 2) +
          (∑ n : Fin N, ‖∑ r : Fin N, star (net.f k r) * Ψ r n‖ ^ 2) * net.σvSq +
          net.σSq) := by
  rw [userSINR_def, userInterferencePlusNoise_def, risNoiseGainSq_def]

/-- Strict positivity of user $k$'s SINR $\gamma_k > 0$ whenever the desired signal inner product
$\bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_k$ is nonzero. -/
theorem userSINR_pos {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K)
    (hk : dotProduct (equivChannelConj net Ψ k) (w k) ≠ 0) :
    0 < userSINR net w Ψ k := by
  rw [userSINR_def]
  exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk))
    (userInterferencePlusNoise_pos net w Ψ k)

/-- Explicit SINR power ratio for an original active RIS beamforming configuration
$(\mathbf{w}, \mathbf{p}, \bm{\theta})$. -/
theorem userSINR_active_eq {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) (k : Fin K) :
    userSINR net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k =
      ‖dotProduct
          (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
          (bf.w k)‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
            ‖dotProduct
                (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
                (bf.w j)‖ ^ 2) +
          (∑ n : Fin N, ‖net.f k n‖ ^ 2 * bf.p n ^ 2) * net.σvSq +
          net.σSq) := by
  rw [userSINR_def, userInterferencePlusNoise_def, amplificationMatrix_mul_phaseShiftMatrix,
    risNoiseGainSq_diagonal]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- Strict positivity of user $k$'s SINR for an original active RIS beamforming configuration
$(\mathbf{w}, \mathbf{p}, \bm{\theta})$ with nonzero desired signal inner product. -/
theorem userSINR_active_pos {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) (k : Fin K)
    (hk : dotProduct
      (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
      (bf.w k) ≠ 0) :
    0 < userSINR net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k :=
  userSINR_pos net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k hk

end Papers.arxiv_2301_00161

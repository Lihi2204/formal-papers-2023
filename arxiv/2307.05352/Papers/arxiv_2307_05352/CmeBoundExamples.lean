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

public import Papers.arxiv_2307_05352.CmeBound
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2307_05352.ConditionalGaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Non-Vacuity Witness and Counterexample to the Unaveraged MAP-VAE CME Bound

Provides a joint non-degenerate 2D witness for `cme_mapVae_expected_dist_le` and an explicit 1D
counterexample proving the unaveraged posterior-trace bounds `\label{eq:cme_bound_exp}` and
`\label{eq:bound_end2}` of `arXiv:2307.05352v3` fail on a positive-probability event.

## Main declarations

- `Papers.arxiv_2307_05352.exists_fin2_cme_mapVae_model`: joint 2D witness (`κ = ι = Fin 2`).
- `Papers.arxiv_2307_05352.exists_counterexample_unaveraged_cme_bound`: 1D counterexample.

## Source correspondence & errata

- `content/model.tex`,
  `content/app.tex`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped NNReal

/-! ### 1. Canonical Joint Probability Space -/

private def jointCgVaeMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ) (ς : ℝ) :
    Measure ((EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι) :=
  ((latentPriorMeasure κ) ⊗ₘ cgDecoderKernel f₁ f₂).prod
    (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)))

private lemma isProbabilityMeasure_latentPriorMeasure (κ : Type*) [Fintype κ] [DecidableEq κ] :
    IsProbabilityMeasure (latentPriorMeasure κ) := by rw [latentPriorMeasure_def]; infer_instance

private instance instIsProbabilityMeasureJointCgVaeMeasure {κ ι : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ) (ς : ℝ) :
    IsProbabilityMeasure (jointCgVaeMeasure f₁ f₂ ς) := by
  have := isProbabilityMeasure_latentPriorMeasure κ; dsimp [jointCgVaeMeasure]; infer_instance

private lemma jointCgVae_hasLaw_latent {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ) (ς : ℝ) :
    HasLaw (fun ω : (EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι ↦ ω.1.1)
      (latentPriorMeasure κ) (jointCgVaeMeasure f₁ f₂ ς) := by
  have := isProbabilityMeasure_latentPriorMeasure κ
  refine ⟨measurable_fst.fst.aemeasurable, ?_⟩
  change (jointCgVaeMeasure f₁ f₂ ς).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, show (jointCgVaeMeasure f₁ f₂ ς).map
    Prod.fst = (latentPriorMeasure κ) ⊗ₘ cgDecoderKernel f₁ f₂ from Measure.fst_prod]
  exact Measure.fst_compProd (latentPriorMeasure κ) (cgDecoderKernel f₁ f₂)

private lemma jointCgVae_memLp_latent {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ) (ς : ℝ) :
    MemLp (fun ω : (EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι ↦ ω.1.1)
      2 (jointCgVaeMeasure f₁ f₂ ς) := by
  have : IsGaussian (latentPriorMeasure κ) := by rw [latentPriorMeasure_def]; infer_instance
  exact (jointCgVae_hasLaw_latent f₁ f₂ ς).hasGaussianLaw.memLp_two

private lemma jointCgVae_condDistrib {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ) (ς : ℝ) :
    condDistrib (fun ω : (EuclideanSpace ℝ κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ι ↦ ω.1.2)
      (fun ω ↦ ω.1.1) (jointCgVaeMeasure f₁ f₂ ς) =ᵐ[(jointCgVaeMeasure f₁ f₂ ς).map
        (fun ω ↦ ω.1.1)] cgDecoderKernel f₁ f₂ := by
  have := isProbabilityMeasure_latentPriorMeasure κ
  have hz := jointCgVae_hasLaw_latent f₁ f₂ ς
  refine condDistrib_ae_eq_of_measure_eq_compProd hz.aemeasurable
    measurable_fst.snd.aemeasurable ?_
  change (jointCgVaeMeasure f₁ f₂ ς).map Prod.fst = _
  rw [show (jointCgVaeMeasure f₁ f₂ ς).map Prod.fst =
    (latentPriorMeasure κ) ⊗ₘ cgDecoderKernel f₁ f₂ from Measure.fst_prod, hz.map_eq]

/-! ### 2. Joint Non-Vacuity Witness on `Fin 2` -/

private def witnessMeanFin2 (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (z.ofLp i : ℂ)

private def witnessCovFin2 (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ ((1 + (i : ℝ) + |z.ofLp i| : ℝ) : ℂ)

private def witnessEncFin2 (y : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(y.ofLp 0).re, (y.ofLp 1).im]

private lemma witnessMeanFin2_lip (a b : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessMeanFin2 a - witnessMeanFin2 b‖ ≤ 1 * ‖a - b‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [witnessMeanFin2, WithLp.ofLp_sub, Pi.sub_apply, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact le_rfl

private lemma witnessCovFin2_psd (a : EuclideanSpace ℝ (Fin 2)) : (witnessCovFin2 a).PosSemidef :=
  (Matrix.PosDef.diagonal fun _ : Fin 2 ↦ Complex.zero_lt_real.mpr (by positivity)).posSemidef

private lemma witnessCovFin2_lip (a b : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessCovFin2 a - witnessCovFin2 b‖ ≤ 1 * ‖a - b‖ := by
  have hdiag : witnessCovFin2 a - witnessCovFin2 b =
      Matrix.diagonal fun i : Fin 2 ↦ ((|a.ofLp i| - |b.ofLp i| : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [witnessCovFin2, hij]
  rw [one_mul, hdiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i; rw [Complex.norm_real]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
    simpa [Real.norm_eq_abs, WithLp.ofLp_sub] using PiLp.norm_apply_le (a - b) i)

/-- Joint non-vacuity witness for `cme_mapVae_expected_dist_le` on genuine non-degenerate 2D
carriers (`κ = Fin 2`, `ι = Fin 2`), verifying all hypotheses simultaneously and deriving its
conclusion. -/
theorem exists_fin2_cme_mapVae_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z : Ω → EuclideanSpace ℝ (Fin 2)) (h n y : Ω → EuclideanSpace ℂ (Fin 2))
      (ς : ℝ) (f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (L₁ : ℝ)
      (f₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (L₂ : ℝ)
      (μ_φ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      HasLaw z (latentPriorMeasure (Fin 2)) P ∧ MemLp z 2 P ∧
      Measurable h ∧ Measurable n ∧ (∀ ω, y ω = h ω + n ω) ∧ 0 < ς ∧
      HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) P ∧
      IndepFun (fun ω ↦ (z ω, h ω)) n P ∧
      (∀ a b, ‖f₁ a - f₁ b‖ ≤ L₁ * ‖a - b‖) ∧ (∃ a b, f₁ a ≠ f₁ b) ∧
      (∀ a b, ‖f₂ a - f₂ b‖ ≤ L₂ * ‖a - b‖) ∧ (∃ a b, f₂ a ≠ f₂ b) ∧
      condDistrib h z P =ᵐ[P.map z] cgDecoderKernel f₁ f₂ ∧
      MemLp (fun ω ↦ μ_φ (y ω)) 2 P ∧ (∃ y₀, μ_φ y₀ ≠ 0) ∧
      ∃ hf₂_psd : ∀ a, (f₂ a).PosSemidef,
        ∫ ω, ‖P[h | MeasurableSpace.comap y inferInstance] ω -
            mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω)‖ ∂P ≤
          (snrFactorC1 P (fun ω ↦ smallestEigenvalue (f₂ (μ_φ (y ω)))
              (hf₂_psd (μ_φ (y ω))).isHermitian) ς * L₁ +
            snrFactorC2 (Fintype.card (Fin 2)) ς * L₂) *
          (Real.sqrt (∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P) +
            Real.sqrt (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P)) := by
  have := isProbabilityMeasure_latentPriorMeasure (Fin 2)
  let Ω := (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℂ (Fin 2)) × EuclideanSpace ℂ (Fin 2)
  let P : Measure Ω := jointCgVaeMeasure witnessMeanFin2 witnessCovFin2 1
  let z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.1
  let h : Ω → EuclideanSpace ℂ (Fin 2) := fun ω ↦ ω.1.2
  let n : Ω → EuclideanSpace ℂ (Fin 2) := fun ω ↦ ω.2
  let y : Ω → EuclideanSpace ℂ (Fin 2) := fun ω ↦ h ω + n ω
  have hP : IsProbabilityMeasure P := inferInstance
  have hz_law := jointCgVae_hasLaw_latent witnessMeanFin2 witnessCovFin2 1
  have hz_mem := jointCgVae_memLp_latent witnessMeanFin2 witnessCovFin2 1
  have hh_meas : Measurable h := measurable_fst.snd
  have hn_meas : Measurable n := measurable_snd
  have hn_law : HasLaw n (complexGaussianEuclidean 0 (((1 : ℝ) ^ 2 : ℂ) • 1)) P :=
    ⟨hn_meas.aemeasurable, Measure.snd_prod⟩
  have hind : IndepFun (fun ω ↦ (z ω, h ω)) n P := indepFun_prod measurable_id measurable_id
  have h_cg := jointCgVae_condDistrib witnessMeanFin2 witnessCovFin2 1
  have hy_mem : MemLp y 2 P := (memLp_two_signal_of_cgDecoderKernel hz_mem hh_meas
    witnessMeanFin2_lip witnessCovFin2_lip witnessCovFin2_psd h_cg).add
      (integral_norm_sq_complexGaussianEuclidean_isotropic hn_law).1
  have hμ_mem : MemLp (fun ω ↦ witnessEncFin2 (y ω)) 2 P := by
    have hcont : Continuous witnessEncFin2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    refine MemLp.of_le_mul (c := 1) hy_mem
      (hcont.measurable.comp (hh_meas.add hn_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessEncFin2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    exact add_le_add
      (by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ((y ω).ofLp 0).im])
      (by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ((y ω).ofLp 1).re])
  exact ⟨Ω, inferInstance, P, hP, z, h, n, y, 1, witnessMeanFin2, 1, witnessCovFin2, 1,
    witnessEncFin2, hz_law, hz_mem, hh_meas, hn_meas, fun _ ↦ rfl, zero_lt_one, hn_law, hind,
    witnessMeanFin2_lip, ⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
      norm_num [witnessMeanFin2] at this⟩,
    witnessCovFin2_lip, ⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h0 ↦ by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
      norm_num [witnessCovFin2] at this⟩,
    h_cg, hμ_mem, ⟨WithLp.toLp 2 fun _ ↦ 1, fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
      norm_num [witnessEncFin2] at this⟩,
    witnessCovFin2_psd, cme_mapVae_expected_dist_le hz_mem hh_meas hn_meas (fun _ ↦ rfl)
      zero_lt_one hn_law hind witnessMeanFin2_lip witnessCovFin2_lip witnessCovFin2_psd h_cg
      hμ_mem⟩

/-! ### 3. Explicit 1D Counterexample to the Unaveraged Bounds -/

private def ceMeanFin1 (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ ((3 * |z.ofLp 0| : ℝ) : ℂ)

private def ceCovFin1 (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℂ := 1

private def ceEncFin1 (_ : EuclideanSpace ℂ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := 0

private lemma ceMeanFin1_lip (a b : EuclideanSpace ℝ (Fin 1)) :
    ‖ceMeanFin1 a - ceMeanFin1 b‖ ≤ 3 * ‖a - b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [ceMeanFin1, WithLp.ofLp_sub, Pi.sub_apply, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : abs (3 * |a.ofLp 0| - 3 * |b.ofLp 0|) ≤ 3 * |a.ofLp 0 - b.ofLp 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)
  calc (3 * |a.ofLp 0| - 3 * |b.ofLp 0|) ^ 2
    _ = abs (3 * |a.ofLp 0| - 3 * |b.ofLp 0|) ^ 2 := (sq_abs _).symm
    _ ≤ (3 * |a.ofLp 0 - b.ofLp 0|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 3 ^ 2 * (a.ofLp 0 - b.ofLp 0) ^ 2 := by rw [mul_pow, sq_abs]

private lemma ceCovFin1_lip (a b : EuclideanSpace ℝ (Fin 1)) :
    ‖ceCovFin1 a - ceCovFin1 b‖ ≤ 0 * ‖a - b‖ := by simp [ceCovFin1]

private lemma ceCovFin1_psd (a : EuclideanSpace ℝ (Fin 1)) : (ceCovFin1 a).PosSemidef :=
  Matrix.PosSemidef.one

private lemma smallestEigenvalue_one_fin1 :
    smallestEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℂ) Matrix.PosSemidef.one.isHermitian = 1 := by
  have h := l2_opNorm_gamma_inv_eq (ι := Fin 1) Matrix.PosSemidef.one zero_lt_one
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + ((1 : ℝ) ^ 2 : ℂ) • 1)⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ ((2⁻¹ : ℝ) : ℂ) := by
    apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]; norm_num
  rw [hinv, Matrix.l2_opNorm_diagonal] at h
  have hnorm : ‖(fun _ : Fin 1 ↦ ((2⁻¹ : ℝ) : ℂ))‖ = (2⁻¹ : ℝ) := by
    refine le_antisymm (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun _ ↦ ?_) ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ ((2⁻¹ : ℝ) : ℂ)) 0
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h0
  rw [hnorm, one_pow] at h
  have : 0 < smallestEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℂ)
      Matrix.PosSemidef.one.isHermitian + 1 := by
    linarith [smallestEigenvalue_nonneg (ι := Fin 1) Matrix.PosSemidef.one]
  rw [one_div, inv_inj] at h; linarith

private lemma integral_abs_gaussianReal_zero_one :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = 2 / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp_rw [smul_eq_mul]
  let f : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * |x|
  have hf_int : Integrable f volume := by
    simpa [f, smul_eq_mul] using (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (v := 1) one_ne_zero).mp ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hneg : ∫ x in Set.Iio 0, f x = ∫ x in Set.Ioi 0, f x := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi 0)
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 from by ext x; simp] at hmp
    rw [← hmp]
    exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by simp [f, gaussianPDFReal_zero_neg]
  have hioi : ∫ x in Set.Ioi 0, f x = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have heq : Set.EqOn f (fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (x * Real.exp (-(x ^ 2 / 2)))) (Set.Ioi 0) := fun x hx ↦ by
      simp only [f, gaussianPDFReal_zero_one, abs_of_pos hx]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
    let G : ℝ → ℝ := fun x ↦ -Real.exp (-(x ^ 2 / 2))
    have hftc : ∫ x in Set.Ioi 0, x * Real.exp (-(x ^ 2 / 2)) = 0 - G 0 := by
      refine integral_Ioi_of_hasDerivAt_of_nonneg
        (Real.continuous_exp.comp (by fun_prop)).neg.continuousWithinAt (fun x _ ↦ ?_)
        (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) ?_
      · have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
          convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
        convert hd.exp.neg using 1; ring
      · have hl : Filter.Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            ((Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
        simpa [G] using (Real.tendsto_exp_atBot.comp hl).neg
    rw [hftc, show G 0 = -1 by simp [G]]; ring
  change ∫ x, f x = _
  rw [← integral_add_compl measurableSet_Iio hf_int, Set.compl_Iio, hneg,
    integral_Ici_eq_integral_Ioi, hioi]; ring

private def ceRealEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  ⟨⟨fun x ↦ WithLp.toLp 2 fun _ ↦ x, fun v ↦ v.ofLp 0, fun _ ↦ rfl,
    fun v ↦ by ext i; fin_cases i; rfl⟩,
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id),
    (continuous_apply 0).measurable.comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous.measurable⟩

private def ceComplexEquiv : ℂ ≃ᵐ EuclideanSpace ℂ (Fin 1) :=
  ⟨⟨fun w ↦ WithLp.toLp 2 fun _ ↦ w, fun v ↦ v.ofLp 0, fun _ ↦ rfl,
    fun v ↦ by ext i; fin_cases i; rfl⟩,
    (EuclideanSpace.equiv (Fin 1) ℂ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id),
    (continuous_apply 0).measurable.comp (EuclideanSpace.equiv (Fin 1) ℂ).continuous.measurable⟩

private def ceEvalComplex : (Fin 1 → ℂ) ≃ᵐ ℂ :=
  ⟨⟨fun v ↦ v 0, fun w _ ↦ w, fun v ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩,
    measurable_pi_apply 0, measurable_pi_iff.mpr fun _ ↦ measurable_id⟩

private lemma latentPriorMeasure_fin1_eq :
    latentPriorMeasure (Fin 1) = (gaussianReal 0 1).map ceRealEquiv := by
  rw [latentPriorMeasure_def, multivariateGaussian_one_eq_map_pi]
  have hpi : (Measure.pi fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1).map (Function.eval 0) =
      gaussianReal 0 1 := by
    rw [Measure.pi_map_eval (μ := fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) 0]; simp
  rw [← hpi, Measure.map_map ceRealEquiv.measurable (measurable_pi_apply 0)]
  congr 1; ext f i; fin_cases i; rfl

private abbrev ceVar10 : ℝ≥0 := ⟨1 / 10, by norm_num⟩
private abbrev cePostBase : Measure ℝ := gaussianReal 0 ceVar10
private def ceTiltWeight (w : ℂ) (x : ℝ) : ℝ := Real.exp (3 * w.re * |x|)

private lemma ceTiltWeight_def (w : ℂ) (x : ℝ) :
    ceTiltWeight w x = Real.exp (3 * w.re * |x|) := rfl

private lemma ceTiltWeight_pos (w : ℂ) (x : ℝ) : 0 < ceTiltWeight w x := Real.exp_pos _

private lemma ceTiltWeight_neg (w : ℂ) (x : ℝ) : ceTiltWeight w (-x) = ceTiltWeight w x := by
  simp [ceTiltWeight_def, abs_neg]

private def ceNormConst (w : ℂ) : ℝ := ∫ x, ceTiltWeight w x ∂cePostBase

private lemma integrable_exp_abs_mul_cePostBase (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) cePostBase := by
  refine Integrable.mono' ((integrable_exp_mul_gaussianReal (|c|)).add
    (integrable_exp_mul_gaussianReal (-|c|)))
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact (Real.exp_le_exp.mpr (by nlinarith [le_abs_self c])).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos hx]; exact (Real.exp_le_exp.mpr (by nlinarith [le_abs_self c])).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma ceTiltWeight_integrable (w : ℂ) : Integrable (ceTiltWeight w) cePostBase := by
  unfold ceTiltWeight
  exact integrable_exp_abs_mul_cePostBase (3 * w.re)

private lemma ceNormConst_pos (w : ℂ) : 0 < ceNormConst w := by
  unfold ceNormConst ceTiltWeight
  exact integral_exp_pos (ceTiltWeight_integrable w)

private lemma measurable_ceNormConst : Measurable ceNormConst := by
  have hm_joint : Measurable (fun p : ℂ × ℝ ↦ ENNReal.ofReal (ceTiltWeight p.1 p.2)) := by
    simp only [ceTiltWeight_def]
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_re.measurable.comp measurable_fst)).mul
        (continuous_abs.measurable.comp measurable_snd)))
  have heq : ceNormConst =
      fun w ↦ (∫⁻ x, ENNReal.ofReal (ceTiltWeight w x) ∂cePostBase).toReal := by
    ext w; change ∫ x, ceTiltWeight w x ∂cePostBase = _
    rw [← ofReal_integral_eq_lintegral_ofReal (ceTiltWeight_integrable w)
      (Filter.Eventually.of_forall fun x ↦ (ceTiltWeight_pos w x).le)]
    exact (ENNReal.toReal_ofReal (ceNormConst_pos w).le).symm
  rw [heq]; exact ENNReal.measurable_toReal.comp hm_joint.lintegral_prod_right'

private lemma measurable_cePostDensity (w : ℂ) :
    Measurable fun x ↦ ENNReal.ofReal (ceTiltWeight w x / ceNormConst w) := by
  simp only [ceTiltWeight_def]
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
    (measurable_const.mul continuous_abs.measurable)).div_const _)

private abbrev cePostReal (w : ℂ) : Measure ℝ :=
  cePostBase.withDensity fun x ↦ ENNReal.ofReal (ceTiltWeight w x / ceNormConst w)

private lemma isProbabilityMeasure_cePostReal (w : ℂ) : IsProbabilityMeasure (cePostReal w) :=
  ⟨by rw [cePostReal, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal ((ceTiltWeight_integrable w).div_const _)
          (Filter.Eventually.of_forall fun x ↦
            div_nonneg (ceTiltWeight_pos w x).le (ceNormConst_pos w).le), integral_div]
      change ENNReal.ofReal (ceNormConst w / ceNormConst w) = 1
      rw [div_self (ceNormConst_pos w).ne', ENNReal.ofReal_one]⟩

private def cePostKernel : Kernel (EuclideanSpace ℂ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) where
  toFun y₀ := (cePostReal (y₀.ofLp 0)).map ceRealEquiv
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    rw [show (fun y₀ : EuclideanSpace ℂ (Fin 1) ↦ ((cePostReal (y₀.ofLp 0)).map ceRealEquiv) s) =
        fun y₀ ↦ ∫⁻ x in ceRealEquiv ⁻¹' s,
          ENNReal.ofReal (ceTiltWeight (y₀.ofLp 0) x / ceNormConst (y₀.ofLp 0)) ∂cePostBase from
        funext fun y₀ ↦ by rw [Measure.map_apply ceRealEquiv.measurable hs,
          cePostReal, withDensity_apply _ (ceRealEquiv.measurable hs)]]
    have hm_y₀ : Measurable fun y₀ : EuclideanSpace ℂ (Fin 1) ↦ y₀.ofLp 0 :=
      (continuous_apply 0).measurable.comp (EuclideanSpace.equiv (Fin 1) ℂ).continuous.measurable
    simp only [ceTiltWeight_def]
    exact (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_re.measurable.comp
        (hm_y₀.comp measurable_fst))).mul (continuous_abs.measurable.comp measurable_snd))).div
      (measurable_ceNormConst.comp (hm_y₀.comp measurable_fst)))).lintegral_prod_right'

private lemma isMarkovKernel_cePostKernel : IsMarkovKernel cePostKernel :=
  ⟨fun y₀ ↦ by
    have : IsProbabilityMeasure (cePostReal (y₀.ofLp 0)) := isProbabilityMeasure_cePostReal _
    change IsProbabilityMeasure ((cePostReal (y₀.ofLp 0)).map ceRealEquiv)
    exact (Measure.isProbabilityMeasure_map_iff ceRealEquiv.measurable.aemeasurable).mpr
      inferInstance⟩

private abbrev ceObsFactor (w : ℂ) : ℝ :=
  Real.sqrt (1 / 10) * (2 * Real.pi)⁻¹ * Real.exp (-(w.re ^ 2 + w.im ^ 2) / 2) * ceNormConst w

private lemma ceTwoOnePosDef : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
  rw [show ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ((2 : ℝ) • 1) by
    ext i j; simp [Complex.real_smul]]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)

private lemma ceObsPDF_eq (x : ℝ) (w : ℂ) :
    properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ((2 : ℂ) • 1) (fun _ ↦ w) =
      (2 * Real.pi)⁻¹ * Real.exp (-(((w.re - 3 * |x|) ^ 2 + w.im ^ 2) / 2)) := by
  have hinv : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (2⁻¹ : ℂ) • 1 := by
    apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  have hquad : (star ((fun _ : Fin 1 ↦ w) - fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ⬝ᵥ
      (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
        ((fun _ : Fin 1 ↦ w) - fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)))).re =
      ((w.re - 3 * |x|) ^ 2 + w.im ^ 2) / 2 := by
    rw [hinv]; simp [dotProduct, Matrix.smul_mulVec, Complex.mul_re]; ring
  rw [properComplexGaussianPDFReal_of_posDef _ _ ceTwoOnePosDef,
    show (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det).re = 2 by simp, hquad,
    Fintype.card_fin, pow_one]; ring

private lemma ce_pdf_factor_eq (x : ℝ) (w : ℂ) :
    gaussianPDFReal 0 1 x * properComplexGaussianPDFReal
        (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ((2 : ℂ) • 1) (fun _ ↦ w) =
      ceObsFactor w * (ceTiltWeight w x / ceNormConst w) * gaussianPDFReal 0 ceVar10 x := by
  rw [ceObsPDF_eq, gaussianPDFReal_zero_one, gaussianPDFReal_def]
  have hv : (ceVar10 : ℝ) = 1 / 10 := rfl
  have hpi : Real.sqrt (2 * Real.pi * (ceVar10 : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (1 / 10) := by
    rw [← Real.sqrt_mul (by positivity), hv]
  have hsq : (w.re - 3 * |x|) ^ 2 = w.re ^ 2 - 6 * w.re * |x| + 9 * x ^ 2 := by
    rw [sub_sq, mul_pow, sq_abs]; ring
  have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(((w.re - 3 * |x|) ^ 2 + w.im ^ 2) / 2)) =
      Real.exp (-(w.re ^ 2 + w.im ^ 2) / 2) * ceTiltWeight w x *
        Real.exp (-(x - 0) ^ 2 / (2 * (ceVar10 : ℝ))) := by
    rw [ceTiltWeight_def, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hv, hsq]
    congr 1; ring
  have hs10 : Real.sqrt (1 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [ceObsFactor]
  rw [hpi]
  calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) *
        ((2 * Real.pi)⁻¹ * Real.exp (-(((w.re - 3 * |x|) ^ 2 + w.im ^ 2) / 2)))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi)⁻¹ *
          (Real.exp (-(x ^ 2 / 2)) *
            Real.exp (-(((w.re - 3 * |x|) ^ 2 + w.im ^ 2) / 2))) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi)⁻¹ *
          (Real.exp (-(w.re ^ 2 + w.im ^ 2) / 2) * ceTiltWeight w x *
            Real.exp (-(x - 0) ^ 2 / (2 * (ceVar10 : ℝ)))) := by rw [hexp]
    _ = (Real.sqrt (1 / 10) * (2 * Real.pi)⁻¹ * Real.exp (-(w.re ^ 2 + w.im ^ 2) / 2) *
          ceNormConst w) * (ceTiltWeight w x / ceNormConst w) *
          ((Real.sqrt (2 * Real.pi) * Real.sqrt (1 / 10))⁻¹ *
            Real.exp (-(x - 0) ^ 2 / (2 * (ceVar10 : ℝ)))) := by
        rw [mul_inv (Real.sqrt (2 * Real.pi)) (Real.sqrt (1 / 10))]
        field_simp [hs10, h2pi, (ceNormConst_pos w).ne']

private lemma ce_condDistrib_and_event_pos :
    condDistrib (fun ω ↦ ω.1.1)
      (fun ω : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℂ (Fin 1)) × EuclideanSpace ℂ (Fin 1) ↦
        ω.1.2 + ω.2) (jointCgVaeMeasure ceMeanFin1 ceCovFin1 1) =ᵐ[(jointCgVaeMeasure
        ceMeanFin1 ceCovFin1 1).map (fun ω ↦ ω.1.2 + ω.2)] cePostKernel ∧
      0 < jointCgVaeMeasure ceMeanFin1 ceCovFin1 1 {ω | ((ω.1.2 + ω.2).ofLp 0).re ≤ 0} := by
  let P := jointCgVaeMeasure ceMeanFin1 ceCovFin1 1
  let E1 := EuclideanSpace ℝ (Fin 1); let C1 := EuclideanSpace ℂ (Fin 1)
  let z : (E1 × C1) × C1 → E1 := fun ω ↦ ω.1.1
  let y : (E1 × C1) × C1 → C1 := fun ω ↦ ω.1.2 + ω.2
  have := isProbabilityMeasure_latentPriorMeasure (Fin 1)
  have := isMarkovKernel_cePostKernel
  have hy_meas : Measurable y := measurable_fst.snd.add measurable_snd
  have hz_meas : Measurable z := measurable_fst.fst
  have hm_cObs : Measurable ceObsFactor :=
    ((measurable_const.mul (Real.continuous_exp.measurable.comp
      ((((Complex.continuous_re.measurable.comp measurable_id).pow_const 2).add
        ((Complex.continuous_im.measurable.comp
          measurable_id).pow_const 2)).neg.div_const 2))).mul
      measurable_ceNormConst)
  let μY : Measure C1 :=
    (volume.withDensity fun w ↦ ENNReal.ofReal (ceObsFactor w)).map ceComplexEquiv
  have hcomp : P.map (fun ω ↦ (y ω, z ω)) = μY ⊗ₘ cePostKernel := by
    refine Measure.ext_prod fun {T S} hT hS ↦ ?_
    let B := ceComplexEquiv ⁻¹' T; let A := ceRealEquiv ⁻¹' S
    have hB : MeasurableSet B := ceComplexEquiv.measurable hT
    have hA : MeasurableSet A := ceRealEquiv.measurable hS
    let μZ := latentPriorMeasure (Fin 1)
    let μN := complexGaussianEuclidean (0 : C1) (((1 : ℝ) ^ 2 : ℂ) • 1)
    have hstep1 : P.map (fun ω ↦ (y ω, z ω)) (T ×ˢ S) =
        ∫⁻ z₀ in S, complexGaussianEuclidean (ceMeanFin1 z₀) ((2 : ℂ) • 1) T ∂μZ := by
      rw [Measure.map_apply (hy_meas.prodMk hz_meas) (hT.prod hS),
        ← lintegral_indicator_one ((hy_meas.prodMk hz_meas) (hT.prod hS))]
      trans ∫⁻ ω, (T ×ˢ S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1.2 + ω.2, ω.1.1) ∂P
      · refine lintegral_congr fun ω ↦ ?_
        by_cases hω : (ω.1.2 + ω.2, ω.1.1) ∈ T ×ˢ S <;>
          simp [y, z, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
      change ∫⁻ ω, (T ×ˢ S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1.2 + ω.2, ω.1.1)
          ∂((μZ ⊗ₘ cgDecoderKernel ceMeanFin1 ceCovFin1).prod μN) = _
      have hm_ind : Measurable (fun q : (E1 × C1) × C1 ↦ (T ×ˢ S).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (q.1.2 + q.2, q.1.1)) := (measurable_const.indicator (hT.prod hS)).comp
        ((measurable_fst.snd.add measurable_snd).prodMk measurable_fst.fst)
      rw [lintegral_prod _ hm_ind.aemeasurable,
        Measure.lintegral_compProd hm_ind.lintegral_prod_right', ← lintegral_indicator hS]
      refine lintegral_congr fun z₀ ↦ ?_
      by_cases hz₀ : z₀ ∈ S
      · rw [Set.indicator_of_mem hz₀, cgDecoderKernel_apply (continuous_of_norm_sub_le
          ceMeanFin1_lip).measurable (continuous_of_norm_sub_le ceCovFin1_lip).measurable,
          show (fun h₀ ↦ ∫⁻ n₀, (T ×ˢ S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (h₀ + n₀, z₀) ∂μN) =
            fun h₀ ↦ ∫⁻ n₀, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h₀ + n₀) ∂μN from funext fun h₀ ↦ by
              congr 1; ext n₀; by_cases hm : h₀ + n₀ ∈ T <;> simp [hz₀, hm]]
        have hlaw := vaeReal_obs_condLaw
          (P := (complexGaussianEuclidean (ceMeanFin1 z₀) (ceCovFin1 z₀)).prod μN)
          (H := Prod.fst) (N := Prod.snd)
          ceMeanFin1 ceCovFin1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (((1 : ℝ) ^ 2 : ℂ) • 1) z₀
          (ceCovFin1_psd z₀)
          (by simpa using Matrix.PosSemidef.one :
            (((1 : ℝ) ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef)
          ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
          ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
          (indepFun_prod measurable_id measurable_id)
        rw [show vaeRealObsMean (1 : Matrix (Fin 1) (Fin 1) ℂ) ceMeanFin1 z₀ = ceMeanFin1 z₀ by
            ext i; simp [vaeRealObsMean_ofLp],
          show vaeRealObsCov (1 : Matrix (Fin 1) (Fin 1) ℂ) ceCovFin1 (((1 : ℝ) ^ 2 : ℂ) • 1) z₀ =
            (2 : ℂ) • 1 by
              ext i j; by_cases hij : i = j
              · simp [vaeRealObsCov_def, ceCovFin1, hij]; norm_num
              · simp [vaeRealObsCov_def, ceCovFin1, hij]] at hlaw
        have hm_sum :
            Measurable fun hn : C1 × C1 ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hn.1 + hn.2) :=
          (measurable_const.indicator hT).comp (measurable_fst.add measurable_snd)
        rw [← lintegral_prod (fun hn : C1 × C1 ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (hn.1 + hn.2))
          hm_sum.aemeasurable]
        have hlin : ∀ h₀ n₀ : C1, h₀ + n₀ = linearObservation 1 h₀ n₀ := fun h₀ n₀ ↦ by
          ext i; simp [linearObservation_apply]; rfl
        have hm_lin : Measurable fun hn : C1 × C1 ↦ linearObservation 1 hn.1 hn.2 := by
          rw [show (fun hn : C1 × C1 ↦ linearObservation 1 hn.1 hn.2) = fun hn ↦ hn.1 + hn.2
            from funext fun hn ↦ (hlin hn.1 hn.2).symm]
          exact measurable_fst.add measurable_snd
        simp_rw [hlin]
        rw [← hlaw.map_eq, ← lintegral_indicator_one hT,
          show (T.indicator (1 : C1 → ℝ≥0∞)) = T.indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl]
        simpa [Function.comp_def] using
          (lintegral_map' (measurable_const.indicator hT).aemeasurable hm_lin.aemeasurable).symm
      · rw [Set.indicator_of_notMem hz₀]; simp [hz₀]
    rw [hstep1, show μZ = (gaussianReal 0 1).map ceRealEquiv from latentPriorMeasure_fin1_eq]
    have hm_cg : Measurable fun z₀ : E1 ↦
        complexGaussianEuclidean (ceMeanFin1 z₀) ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) T := by
      rw [show (fun z₀ : E1 ↦ complexGaussianEuclidean (ceMeanFin1 z₀)
          ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) T) = fun z₀ ↦ cgDecoderKernel ceMeanFin1
            (fun _ ↦ (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z₀ T from funext fun z₀ ↦ by
              rw [cgDecoderKernel_apply (continuous_of_norm_sub_le ceMeanFin1_lip).measurable
                measurable_const z₀]]
      exact Kernel.measurable_coe _ hT
    rw [← lintegral_indicator hS, lintegral_map (hm_cg.indicator hS) ceRealEquiv.measurable]
    simp_rw [show ∀ x : ℝ, S.indicator (fun z₀ ↦ complexGaussianEuclidean (ceMeanFin1 z₀)
        ((2 : ℂ) • 1) T) (ceRealEquiv x) = A.indicator (fun x' ↦
          (properComplexGaussianMeasure (fun _ : Fin 1 ↦ ((3 * |x'| : ℝ) : ℂ)) ((2 : ℂ) • 1))
            (ceEvalComplex ⁻¹' B)) x from fun x ↦ by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem (show ceRealEquiv x ∈ S from hx), Set.indicator_of_mem hx,
          complexGaussianEuclidean_def, Measure.map_apply (by fun_prop : Measurable
            (WithLp.toLp 2 : (Fin 1 → ℂ) → C1)) hT]
        congr 1; ext v
        rw [show (v ∈ (WithLp.toLp 2 ⁻¹' T)) = (WithLp.toLp 2 v ∈ T) from rfl,
          show (v ∈ (ceEvalComplex ⁻¹' B)) = (ceComplexEquiv (v 0) ∈ T) from rfl,
          show WithLp.toLp 2 v = ceComplexEquiv (v 0) from by
            ext i; fin_cases i; rfl]
      · rw [Set.indicator_of_notMem (show ceRealEquiv x ∉ S from hx), Set.indicator_of_notMem hx]]
    rw [lintegral_indicator hA]
    have hinner : ∀ x : ℝ, (properComplexGaussianMeasure (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ))
        ((2 : ℂ) • 1)) (ceEvalComplex ⁻¹' B) =
        ∫⁻ w in B, ENNReal.ofReal (properComplexGaussianPDFReal
          (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ((2 : ℂ) • 1) (fun _ ↦ w)) ∂volume := fun x ↦ by
      rw [properComplexGaussianMeasure_eq_withDensity _ ceTwoOnePosDef,
        withDensity_apply _ (ceEvalComplex.measurable hB),
        ← lintegral_indicator (ceEvalComplex.measurable hB)]
      have h_ind : (fun v : Fin 1 → ℂ ↦ (ceEvalComplex ⁻¹' B).indicator
          (properComplexGaussianPDF (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ((2 : ℂ) • 1)) v) =
          fun v ↦ B.indicator (fun w ↦ properComplexGaussianPDF
            (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ((2 : ℂ) • 1) (fun _ ↦ w))
            (ceEvalComplex v) := funext fun v ↦ by
        by_cases hv : ceEvalComplex v ∈ B
        · rw [Set.indicator_of_mem (show v ∈ ceEvalComplex ⁻¹' B from hv), Set.indicator_of_mem hv]
          congr 1; ext i; fin_cases i; rfl
        · rw [Set.indicator_of_notMem (show v ∉ ceEvalComplex ⁻¹' B from hv),
            Set.indicator_of_notMem hv]
      have hmp : MeasurePreserving ceEvalComplex (volume : Measure (Fin 1 → ℂ)) volume :=
        ⟨ceEvalComplex.measurable, by
          change (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℂ)).map (Function.eval 0) = volume
          rw [Measure.pi_map_eval (μ := fun _ : Fin 1 ↦ (volume : Measure ℂ)) 0]; simp⟩
      rw [h_ind, hmp.lintegral_comp_emb ceEvalComplex.measurableEmbedding _, lintegral_indicator hB]
      refine setLIntegral_congr_fun hB fun w _ ↦ ?_
      rw [properComplexGaussianPDF_eq_ofReal]
    simp_rw [hinner, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    have hm_inner : Measurable fun x : ℝ ↦ ∫⁻ w in B, ENNReal.ofReal
        (properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ((3 * |x| : ℝ) : ℂ)) ((2 : ℂ) • 1)
          (fun _ ↦ w)) ∂volume := by
      simp_rw [ceObsPDF_eq]
      have hcont : Continuous fun p : ℝ × ℂ ↦
          (2 * Real.pi)⁻¹ * Real.exp (-(((p.2.re - 3 * |p.1|) ^ 2 + p.2.im ^ 2) / 2)) := by
        fun_prop
      exact (ENNReal.measurable_ofReal.comp hcont.measurable).lintegral_prod_right'
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF 0 1)
      hm_inner hA]
    have hmul_eq : (fun x : ℝ ↦ (gaussianPDF 0 1 * fun x' ↦ ∫⁻ w in B, ENNReal.ofReal
        (properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ((3 * |x'| : ℝ) : ℂ)) ((2 : ℂ) • 1)
          (fun _ ↦ w)) ∂volume) x) = fun x : ℝ ↦ ∫⁻ w in B, ENNReal.ofReal (ceObsFactor w) *
        (ENNReal.ofReal (ceTiltWeight w x / ceNormConst w) *
          ENNReal.ofReal (gaussianPDFReal 0 ceVar10 x)) ∂volume := funext fun x ↦ by
      change ENNReal.ofReal (gaussianPDFReal 0 1 x) * ∫⁻ w in B, _ ∂volume = _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hB fun w _ ↦ ?_
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ce_pdf_factor_eq,
        ENNReal.ofReal_mul (by have := ceNormConst_pos w; have := ceTiltWeight_pos w x; positivity),
        ENNReal.ofReal_mul (by have := ceNormConst_pos w; have := ceTiltWeight_pos w x; positivity),
        mul_assoc]
    rw [hmul_eq]
    have hm_swap : Measurable fun p : ℝ × ℂ ↦ ENNReal.ofReal (ceObsFactor p.2) *
        (ENNReal.ofReal (ceTiltWeight p.2 p.1 / ceNormConst p.2) *
          ENNReal.ofReal (gaussianPDFReal 0 ceVar10 p.1)) := by
      simp only [ceTiltWeight_def]
      exact (ENNReal.measurable_ofReal.comp (hm_cObs.comp measurable_snd)).mul
        ((ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_re.measurable.comp measurable_snd)).mul
            (continuous_abs.measurable.comp measurable_fst))).div
          (measurable_ceNormConst.comp measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp ((measurable_gaussianPDFReal 0 ceVar10).comp
            measurable_fst)))
    have hswap : ∫⁻ x in A, (∫⁻ w in B, ENNReal.ofReal (ceObsFactor w) *
        (ENNReal.ofReal (ceTiltWeight w x / ceNormConst w) *
          ENNReal.ofReal (gaussianPDFReal 0 ceVar10 x)) ∂volume) ∂volume =
        ∫⁻ w in B, ENNReal.ofReal (ceObsFactor w) * cePostReal w A ∂volume := by
      rw [lintegral_lintegral_swap hm_swap.aemeasurable]
      refine setLIntegral_congr_fun hB fun w _ ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
      have hvar : ceVar10 ≠ 0 := by
        intro h0
        exact absurd (congrArg NNReal.toReal h0) (by change (1 / 10 : ℝ) ≠ 0; norm_num)
      rw [show (fun x ↦ ENNReal.ofReal (ceTiltWeight w x / ceNormConst w) *
          ENNReal.ofReal (gaussianPDFReal 0 ceVar10 x)) =
          (gaussianPDF 0 ceVar10 * fun x ↦ ENNReal.ofReal (ceTiltWeight w x / ceNormConst w)) from
            funext fun x ↦ by simp [gaussianPDF_def, mul_comm],
        ← setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF 0 ceVar10)
          (measurable_cePostDensity w) hA, ← gaussianReal_of_var_ne_zero 0 hvar,
        ← withDensity_apply _ hA]
    rw [hswap, Measure.compProd_apply_prod hT hS]
    have hm_post : Measurable fun y₀ ↦ cePostKernel y₀ S := Kernel.measurable_coe cePostKernel hS
    rw [← lintegral_indicator hT, lintegral_map (hm_post.indicator hT) ceComplexEquiv.measurable]
    have hce_eval : ∀ w : ℂ, cePostKernel (ceComplexEquiv w) S = cePostReal w A := fun w ↦ by
      dsimp [cePostKernel]; rw [Measure.map_apply ceRealEquiv.measurable hS]; rfl
    have h_ind_eq :
        (fun w : ℂ ↦ T.indicator (fun y₀ ↦ cePostKernel y₀ S) (ceComplexEquiv w)) =
          B.indicator (fun w' ↦ cePostReal w' A) := funext fun w ↦ by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem (show ceComplexEquiv w ∈ T from hw), Set.indicator_of_mem hw,
          hce_eval]
      · rw [Set.indicator_of_notMem (show ceComplexEquiv w ∉ T from hw),
          Set.indicator_of_notMem hw]
    rw [h_ind_eq, lintegral_indicator hB]
    have hm_A : Measurable fun w ↦ cePostReal w A := by
      simp_rw [← hce_eval]; exact hm_post.comp ceComplexEquiv.measurable
    exact (setLIntegral_withDensity_eq_setLIntegral_mul volume
      (ENNReal.measurable_ofReal.comp hm_cObs) hm_A hB).symm
  have hmap_y : P.map y = μY := Measure.ext fun T hT ↦ by
    have h1 : (P.map y) T = (P.map (fun ω ↦ (y ω, z ω))) (T ×ˢ Set.univ) := by
      rw [Measure.map_apply hy_meas hT, Measure.map_apply (hy_meas.prodMk hz_meas)
        (hT.prod MeasurableSet.univ)]
      congr 1; ext ω; simp
    rw [h1, hcomp, Measure.compProd_apply_prod hT MeasurableSet.univ]; simp [measure_univ]
  have hpos_event : 0 < P {ω | ((y ω).ofLp 0).re ≤ 0} := by
    let Sy : Set C1 := {y₀ | (y₀.ofLp 0).re ≤ 0}
    have hSy : MeasurableSet Sy := measurableSet_le (Complex.continuous_re.measurable.comp
      ((continuous_apply 0).measurable.comp (EuclideanSpace.equiv (Fin 1) ℂ).continuous.measurable))
      measurable_const
    have hB_eq : ceComplexEquiv ⁻¹' Sy = Set.Iic (0 : ℝ) ×ℂ Set.univ := by
      ext w; exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [show {ω | ((y ω).ofLp 0).re ≤ 0} = y ⁻¹' Sy from rfl, ← Measure.map_apply hy_meas hSy,
      hmap_y, Measure.map_apply ceComplexEquiv.measurable hSy, hB_eq,
      withDensity_apply _ (measurableSet_Iic.reProdIm MeasurableSet.univ), pos_iff_ne_zero]
    intro h0
    have hae := (setLIntegral_eq_zero_iff (measurableSet_Iic.reProdIm MeasurableSet.univ)
      (ENNReal.measurable_ofReal.comp hm_cObs)).mp h0
    have hnull : volume (Set.Iic (0 : ℝ) ×ℂ Set.univ) = 0 :=
      measure_mono_null (fun w (hw : w ∈ Set.Iic (0 : ℝ) ×ℂ Set.univ) ↦ by
        intro h; exact (ENNReal.ofReal_pos.mpr (by have := ceNormConst_pos w; positivity)).ne'
          (h hw)) (ae_iff.mp hae)
    have hvol : volume (Set.Iic (0 : ℝ) ×ℂ Set.univ) = ⊤ := by
      rw [← setLIntegral_one, Complex.setLIntegral_reProdIm_comp_re _ _ measurable_const]
      simp [Real.volume_Iic]
    rw [hnull] at hvol; exact ENNReal.zero_ne_top hvol
  exact ⟨condDistrib_ae_eq_of_measure_eq_compProd hy_meas.aemeasurable hz_meas.aemeasurable
    (hcomp.trans (congrArg (· ⊗ₘ cePostKernel) hmap_y.symm)), hpos_event⟩

private lemma cePostKernel_mean_eq_zero (y₀ : EuclideanSpace ℂ (Fin 1)) :
    ∫ z₀, z₀ ∂(cePostKernel y₀) = 0 := by
  let w := y₀.ofLp 0
  have : IsProbabilityMeasure (cePostReal w) := isProbabilityMeasure_cePostReal w
  have hint_x : Integrable (fun x : ℝ ↦ x) (cePostReal w) := by
    rw [cePostReal, integrable_withDensity_iff_integrable_smul' (measurable_cePostDensity w)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcont : Continuous fun x : ℝ ↦ x * (ceTiltWeight w x / ceNormConst w) := by
      unfold ceTiltWeight; fun_prop
    have hint_prod :
        Integrable (fun x : ℝ ↦ x * (ceTiltWeight w x / ceNormConst w)) cePostBase := by
      refine Integrable.mono' ((integrable_exp_abs_mul_cePostBase (3 * |w.re| + 1)).div_const
        (ceNormConst w)) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (ceTiltWeight_pos w x),
        abs_of_pos (ceNormConst_pos w), ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (ceNormConst_pos w).le
      rw [ceTiltWeight_def]
      have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
      have hw : Real.exp (3 * w.re * |x|) ≤ Real.exp (3 * |w.re| * |x|) :=
        Real.exp_le_exp.mpr (by nlinarith [le_abs_self w.re, abs_nonneg x])
      calc |x| * Real.exp (3 * w.re * |x|)
        _ ≤ Real.exp |x| * Real.exp (3 * |w.re| * |x|) :=
            mul_le_mul hx hw (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((3 * |w.re| + 1) * |x|) := by rw [← Real.exp_add]; ring_nf
    refine hint_prod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (ceTiltWeight_pos w x).le (ceNormConst_pos w).le),
      smul_eq_mul, mul_comm]
  let eCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
  have hmap : ∫ z₀, z₀ ∂(cePostKernel y₀) = ∫ x, eCLM x ∂(cePostReal w) :=
    integral_map ceRealEquiv.measurable.aemeasurable aestronglyMeasurable_id
  rw [hmap, eCLM.integral_comp_comm hint_x, cePostReal]
  have hx_real : ∫ x, x ∂(cePostBase.withDensity fun x ↦
      ENNReal.ofReal (ceTiltWeight w x / ceNormConst w)) = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_cePostDensity w)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) cePostBase cePostBase :=
      ⟨measurable_neg, by simp [cePostBase, gaussianReal_map_neg]⟩
    have hneg_eq := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x ↦ (ENNReal.ofReal (ceTiltWeight w x / ceNormConst w)).toReal • x)
    have hneg_pt : (fun x ↦ (ENNReal.ofReal (ceTiltWeight w (-x) / ceNormConst w)).toReal • (-x)) =
        fun x ↦ -((ENNReal.ofReal (ceTiltWeight w x / ceNormConst w)).toReal • x) := by
      ext x; rw [ceTiltWeight_neg, smul_neg]
    rw [hneg_pt, integral_neg] at hneg_eq; linarith
  change eCLM (∫ x, x ∂(cePostReal w)) = 0
  rw [hx_real, map_zero]

private lemma cePostKernel_trace_le_one_tenth {y₀ : EuclideanSpace ℂ (Fin 1)}
    (hy₀ : (y₀.ofLp 0).re ≤ 0) :
    (TauCeti.covMatrix (cePostKernel y₀)).trace ≤ 1 / 10 := by
  let w := y₀.ofLp 0
  have : IsProbabilityMeasure (cePostReal w) := isProbabilityMeasure_cePostReal w
  have : IsMarkovKernel cePostKernel := isMarkovKernel_cePostKernel
  have hw_le : ∀ x : ℝ, ceTiltWeight w x ≤ 1 := fun x ↦ by
    rw [ceTiltWeight_def]; exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
  have hsq_base : Integrable (fun x : ℝ ↦ x ^ 2) cePostBase := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := ceVar10) 2).integrable_norm_pow two_ne_zero
  have hcont_sq : Continuous fun x : ℝ ↦ x ^ 2 * (ceTiltWeight w x / ceNormConst w) := by
    unfold ceTiltWeight; fun_prop
  have hsq_tilt : Integrable (fun x : ℝ ↦ x ^ 2 * (ceTiltWeight w x / ceNormConst w)) cePostBase :=
    Integrable.mono' (hsq_base.const_mul (ceNormConst w)⁻¹) hcont_sq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x)
          (div_nonneg (ceTiltWeight_pos w x).le (ceNormConst_pos w).le)),
          mul_comm (ceNormConst w)⁻¹, div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg x) (hw_le x)) (inv_nonneg.mpr (ceNormConst_pos w).le))
  have hnorm_ce : ∀ x : ℝ, ‖ceRealEquiv x‖ ^ 2 = x ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    change ‖x‖ ^ 2 = x ^ 2; simp
  have hz_mem2 : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2
      (cePostKernel y₀) := by
    rw [memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable]
    change Integrable (fun z₀ : EuclideanSpace ℝ (Fin 1) ↦ ‖z₀‖ ^ 2)
      ((cePostReal w).map ceRealEquiv)
    rw [integrable_map_measure ((by fun_prop : Continuous fun z₀ : EuclideanSpace ℝ (Fin 1) ↦
        ‖z₀‖ ^ 2).aestronglyMeasurable) ceRealEquiv.measurable.aemeasurable]
    have hsq_post : Integrable (fun x : ℝ ↦ x ^ 2) (cePostReal w) := by
      rw [cePostReal, integrable_withDensity_iff_integrable_smul' (measurable_cePostDensity w)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hsq_tilt.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (div_nonneg (ceTiltWeight_pos w x).le (ceNormConst_pos w).le),
        smul_eq_mul, mul_comm]
    exact hsq_post.congr (Filter.Eventually.of_forall fun x ↦ (hnorm_ce x).symm)
  have hid := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (cePostKernel y₀) hz_mem2 0
  rw [cePostKernel_mean_eq_zero, sub_zero, norm_zero, sq, zero_mul, zero_add] at hid
  simp only [sub_zero] at hid
  have htr_eq : (TauCeti.covMatrix (cePostKernel y₀)).trace =
      ∫ x : ℝ, x ^ 2 * (ceTiltWeight w x / ceNormConst w) ∂cePostBase := by
    rw [← hid]
    change ∫ z₀ : EuclideanSpace ℝ (Fin 1), ‖z₀‖ ^ 2 ∂((cePostReal w).map ceRealEquiv) = _
    rw [integral_map ceRealEquiv.measurable.aemeasurable ((by fun_prop : Continuous fun
        z₀ : EuclideanSpace ℝ (Fin 1) ↦ ‖z₀‖ ^ 2).aestronglyMeasurable)]
    simp_rw [hnorm_ce]
    rw [cePostReal, integral_withDensity_eq_integral_toReal_smul (measurable_cePostDensity w)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (ceTiltWeight_pos w x).le (ceNormConst_pos w).le),
      smul_eq_mul, mul_comm]
  have hcheb : ∫ p : ℝ × ℝ, (p.1 ^ 2 - p.2 ^ 2) * (ceTiltWeight w p.1 - ceTiltWeight w p.2)
      ∂(cePostBase.prod cePostBase) ≤ 0 := by
    refine integral_nonpos fun p ↦ ?_
    simp only [ceTiltWeight_def]
    rcases le_total |p.1| |p.2| with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sq_le_sq.mpr h))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sq_le_sq.mpr h))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hw_int := ceTiltWeight_integrable w
  have hwt_sq : Integrable (fun x : ℝ ↦ x ^ 2 * ceTiltWeight w x) cePostBase :=
    (hsq_tilt.mul_const (ceNormConst w)).congr (ae_of_all _ fun x ↦ by
      simp [mul_assoc, div_mul_cancel₀ _ (ceNormConst_pos w).ne'])
  have hI1 := hwt_sq.comp_fst cePostBase; have hI2 := hsq_base.mul_prod hw_int
  have hI3 := hw_int.mul_prod hsq_base; have hI4 := hwt_sq.comp_snd cePostBase
  have hexp_int :
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.2 ^ 2) * (ceTiltWeight w p.1 - ceTiltWeight w p.2)) =
      fun p ↦ ((p.1 ^ 2 * ceTiltWeight w p.1 - p.1 ^ 2 * ceTiltWeight w p.2) -
        ceTiltWeight w p.1 * p.2 ^ 2) + p.2 ^ 2 * ceTiltWeight w p.2 := by ext p; ring
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ceTiltWeight w p.1 -
      p.1 ^ 2 * ceTiltWeight w p.2) (cePostBase.prod cePostBase) := hI1.sub hI2
  have h123 : Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * ceTiltWeight w p.1 -
      p.1 ^ 2 * ceTiltWeight w p.2) - ceTiltWeight w p.1 * p.2 ^ 2) (cePostBase.prod cePostBase) :=
    h12.sub hI3
  rw [hexp_int, integral_add h123 hI4, integral_sub h12 hI3, integral_sub hI1 hI2,
    show ∫ p : ℝ × ℝ, p.1 ^ 2 * ceTiltWeight w p.1 ∂(cePostBase.prod cePostBase) =
      ∫ x, x ^ 2 * ceTiltWeight w x ∂cePostBase by
      have h := integral_prod_mul (μ := cePostBase) (ν := cePostBase)
        (fun x ↦ x ^ 2 * ceTiltWeight w x) (fun _ : ℝ ↦ (1 : ℝ))
      simpa [probReal_univ] using h,
    show ∫ p : ℝ × ℝ, p.2 ^ 2 * ceTiltWeight w p.2 ∂(cePostBase.prod cePostBase) =
      ∫ x, x ^ 2 * ceTiltWeight w x ∂cePostBase by
      have h := integral_prod_mul (μ := cePostBase) (ν := cePostBase)
        (fun _ : ℝ ↦ (1 : ℝ)) (fun x ↦ x ^ 2 * ceTiltWeight w x)
      simpa [probReal_univ] using h,
    integral_prod_mul (fun x ↦ x ^ 2) (ceTiltWeight w),
    integral_prod_mul (ceTiltWeight w) (fun x ↦ x ^ 2)] at hcheb
  have hbase_sq : ∫ x : ℝ, x ^ 2 ∂cePostBase = 1 / 10 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := ceVar10)
    rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at hv
    exact hv.trans rfl
  have hmul_le : ∫ x : ℝ, x ^ 2 * ceTiltWeight w x ∂cePostBase ≤ (1 / 10 : ℝ) * ceNormConst w := by
    change _ ≤ _ * ∫ x, ceTiltWeight w x ∂cePostBase; rw [← hbase_sq]; linarith
  rw [htr_eq]
  simp_rw [← mul_div_assoc, integral_div]
  exact (div_le_iff₀ (ceNormConst_pos w)).mpr hmul_le

/-- Explicit 1D counterexample (`κ = Fin 1`, `ι = Fin 1`, `ς = 1`, `f₁(z) = 3 |z|`, `f₂ = 1`,
`μ_φ = 0`) satisfying all hypotheses of `cme_mapVae_expected_dist_le` while strictly violating
both unaveraged bounds `\label{eq:cme_bound_exp}` and `\label{eq:bound_end2}` everywhere on a
positive-probability measurable event `E`. -/
theorem exists_counterexample_unaveraged_cme_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z : Ω → EuclideanSpace ℝ (Fin 1)) (h n y : Ω → EuclideanSpace ℂ (Fin 1))
      (ς : ℝ) (f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℂ (Fin 1)) (L₁ : ℝ)
      (f₂ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℂ) (L₂ : ℝ)
      (μ_φ : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      HasLaw z (latentPriorMeasure (Fin 1)) P ∧ MemLp z 2 P ∧
      Measurable h ∧ Measurable n ∧ (∀ ω, y ω = h ω + n ω) ∧ 0 < ς ∧
      HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P ∧
      IndepFun (fun ω ↦ (z ω, h ω)) n P ∧
      (∀ a b, ‖f₁ a - f₁ b‖ ≤ L₁ * ‖a - b‖) ∧ (∀ a b, ‖f₂ a - f₂ b‖ ≤ L₂ * ‖a - b‖) ∧
      condDistrib h z P =ᵐ[P.map z] cgDecoderKernel f₁ f₂ ∧ MemLp (fun ω ↦ μ_φ (y ω)) 2 P ∧
      ∃ hf₂_psd : ∀ a, (f₂ a).PosSemidef,
        ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E,
          (snrFactorC1 P (fun ω' ↦ smallestEigenvalue (f₂ (μ_φ (y ω')))
              (hf₂_psd (μ_φ (y ω'))).isHermitian) ς * L₁ +
            snrFactorC2 (Fintype.card (Fin 1)) ς * L₂) *
            (Real.sqrt (posteriorLatentCov z y P (y ω)).trace +
              Real.sqrt (∫ ω', ‖posteriorLatentMean z y P (y ω') - μ_φ (y ω')‖ ^ 2 ∂P)) <
            ∫ ω', ‖P[h | MeasurableSpace.comap y inferInstance] ω' -
              mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) (y ω')‖ ∂P ∧
          Real.sqrt (posteriorLatentCov z y P (y ω)).trace +
            Real.sqrt (∫ ω', ‖posteriorLatentMean z y P (y ω') - μ_φ (y ω')‖ ^ 2 ∂P) <
            Real.sqrt (∫ ω', ‖z ω' - μ_φ (y ω')‖ ^ 2 ∂P) := by
  have := isProbabilityMeasure_latentPriorMeasure (Fin 1)
  let Ω := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℂ (Fin 1)) × EuclideanSpace ℂ (Fin 1)
  let P : Measure Ω := jointCgVaeMeasure ceMeanFin1 ceCovFin1 1
  let z : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ ω.1.1
  let h : Ω → EuclideanSpace ℂ (Fin 1) := fun ω ↦ ω.1.2
  let n : Ω → EuclideanSpace ℂ (Fin 1) := fun ω ↦ ω.2
  let y : Ω → EuclideanSpace ℂ (Fin 1) := fun ω ↦ h ω + n ω
  have hP : IsProbabilityMeasure P := inferInstance
  have hz_law := jointCgVae_hasLaw_latent ceMeanFin1 ceCovFin1 1
  have hz_mem := jointCgVae_memLp_latent ceMeanFin1 ceCovFin1 1
  have hz_meas : Measurable z := measurable_fst.fst
  have hh_meas : Measurable h := measurable_fst.snd
  have hn_meas : Measurable n := measurable_snd
  have hy_meas : Measurable y := hh_meas.add hn_meas
  have hn_law : HasLaw n (complexGaussianEuclidean 0 (((1 : ℝ) ^ 2 : ℂ) • 1)) P :=
    ⟨hn_meas.aemeasurable, Measure.snd_prod⟩
  have hind : IndepFun (fun ω ↦ (z ω, h ω)) n P := indepFun_prod measurable_id measurable_id
  have h_cg := jointCgVae_condDistrib ceMeanFin1 ceCovFin1 1
  have hμ_mem : MemLp (fun ω ↦ ceEncFin1 (y ω)) 2 P := by simp [ceEncFin1]
  obtain ⟨hcd, hpos_E0⟩ := ce_condDistrib_and_event_pos
  have hae_cd : ∀ᵐ ω ∂P, condDistrib z y P (y ω) = cePostKernel (y ω) :=
    ae_of_ae_map hy_meas.aemeasurable hcd
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_cd)
  let E0 : Set Ω := {ω | ((y ω).ofLp 0).re ≤ 0}
  have hE0_meas : MeasurableSet E0 := measurableSet_le
    (Complex.continuous_re.measurable.comp (((continuous_apply 0).measurable.comp
      (EuclideanSpace.equiv (Fin 1) ℂ).continuous.measurable).comp hy_meas)) measurable_const
  let E : Set Ω := E0 \ N
  have hE_meas : MeasurableSet E := hE0_meas.diff hN_meas
  have hE_pos : 0 < P E := by rwa [measure_sdiff_null hN_zero]
  have hmean_int_zero : ∫ ω', ‖posteriorLatentMean z y P (y ω') - ceEncFin1 (y ω')‖ ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_cd] with ω' hω'
    rw [posteriorLatentMean_def, hω', cePostKernel_mean_eq_zero]; simp [ceEncFin1]
  have hsnr : snrFactorC1 P (fun ω' ↦ smallestEigenvalue (ceCovFin1 (ceEncFin1 (y ω')))
      (ceCovFin1_psd (ceEncFin1 (y ω'))).isHermitian) 1 * 3 +
      snrFactorC2 (Fintype.card (Fin 1)) 1 * 0 = 3 / 2 := by
    simp only [mul_zero, add_zero, snrFactorC1_def, ceCovFin1, smallestEigenvalue_one_fin1]
    rw [show (1 : ℝ) ^ 4 / (1 + 1 ^ 2) ^ 2 = (2⁻¹ : ℝ) ^ 2 by norm_num]; simp; norm_num
  have hsqrt_le : Real.sqrt (1 / 10 : ℝ) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_gt : (1 / 2 : ℝ) < 2 / Real.sqrt (2 * Real.pi) := by
    have hs : Real.sqrt (2 * Real.pi) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
  have hh_mem2 : MemLp h 2 P := memLp_two_signal_of_cgDecoderKernel hz_mem hh_meas
    ceMeanFin1_lip ceCovFin1_lip ceCovFin1_psd h_cg
  have hy_mem2 : MemLp y 2 P :=
    hh_mem2.add (integral_norm_sq_complexGaussianEuclidean_isotropic hn_law).1
  have hlhs_ge : (3 / 2 : ℝ) * (2 / Real.sqrt (2 * Real.pi)) ≤
      ∫ ω', ‖P[h | MeasurableSpace.comap y inferInstance] ω' -
        mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1) (y ω')‖ ∂P := by
    have hce := condExp_signal_given_obs_eq_condExp_condLmmse
      (C_θ := ceCovFin1) (A := (1 : Matrix (Fin 1) (Fin 1) ℂ))
      hz_meas (hh_mem2.mono_exponent one_le_two) hh_meas hn_law hind
      (continuous_of_norm_sub_le ceMeanFin1_lip).measurable measurable_const ceCovFin1_psd
      (by simpa using Matrix.PosDef.one :
        (((1 : ℝ) ^ 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef)
      h_cg hy_meas (fun ω ↦ by ext i; simp [y, linearObservation_apply])
    let v₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    have hv₀_norm : ‖v₀‖ = 1 := by
      have hsq : ‖v₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [v₀]
      nlinarith [norm_nonneg v₀]
    have hgain : condLmmseGain (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = (2⁻¹ : ℂ) • 1 := by
      rw [condLmmseGain_def, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
      apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]; norm_num
    have hmap_eq : ∀ y₀, mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1
        (((1 : ℝ) ^ 2 : ℂ) • 1) y₀ = (2⁻¹ : ℂ) • y₀ := fun y₀ ↦ by
      ext i
      simp only [mapVaeEstimator_ofLp, ceEncFin1, ceMeanFin1, ceCovFin1, one_pow,
        Complex.ofReal_one, one_smul]
      rw [hgain]
      simp [Matrix.smul_mulVec]
    have hdiff_pt : ∀ ω', condLmmse ceMeanFin1 ceCovFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1) (z ω') (y ω') -
        mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1) (y ω') =
        ((3 / 2 : ℝ) * |(z ω').ofLp 0|) • v₀ := fun ω' ↦ by
      rw [hmap_eq]
      ext i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, condLmmse_ofLp, ceMeanFin1, ceCovFin1, one_pow,
        Complex.ofReal_one, one_smul, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
        v₀, Complex.real_smul, smul_eq_mul, mul_one]
      rw [hgain]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      push_cast; ring
    have hmap_int : Integrable (fun ω' ↦ mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1
        (((1 : ℝ) ^ 2 : ℂ) • 1) (y ω')) P := by
      simp_rw [hmap_eq]; exact (hy_mem2.integrable one_le_two).smul (2⁻¹ : ℂ)
    have hz_abs_int : Integrable (fun ω' ↦ (3 / 2 : ℝ) * |(z ω').ofLp 0|) P := by
      have heq : (fun ω' ↦ (3 / 2 : ℝ) * |(z ω').ofLp 0|) = fun ω' ↦ (3 / 2 : ℝ) * ‖z ω'‖ := by
        ext ω'
        have hsq : ‖z ω'‖ ^ 2 = |(z ω').ofLp 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        exact congrArg ((3 / 2 : ℝ) * ·) ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq.symm)
      rw [heq]
      exact (hz_mem.integrable one_le_two).norm.const_mul _
    have hcond_int : Integrable (fun ω' ↦ condLmmse ceMeanFin1 ceCovFin1 1
        (((1 : ℝ) ^ 2 : ℂ) • 1) (z ω') (y ω')) P := by
      rw [show (fun ω' ↦ condLmmse ceMeanFin1 ceCovFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1) (z ω') (y ω')) =
          fun ω' ↦ mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1)
            (y ω') + ((3 / 2 : ℝ) * |(z ω').ofLp 0|) • v₀ from funext fun ω' ↦ by
          rw [← hdiff_pt ω']; abel]
      exact hmap_int.add (hz_abs_int.smul_const v₀)
    have hint_eq : ∫ ω', (P[h | MeasurableSpace.comap y inferInstance] ω' -
        mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1) (y ω')) ∂P =
        (∫ ω', (3 / 2 : ℝ) * |(z ω').ofLp 0| ∂P) • v₀ := by
      rw [integral_sub integrable_condExp hmap_int, integral_congr_ae hce,
        integral_condExp hy_meas.comap_le, ← integral_sub hcond_int hmap_int]
      simp_rw [hdiff_pt, integral_smul_const]
    have hz_abs_eq : ∫ ω', (3 / 2 : ℝ) * |(z ω').ofLp 0| ∂P =
        (3 / 2 : ℝ) * (2 / Real.sqrt (2 * Real.pi)) := by
      rw [integral_const_mul]; congr 1
      have hm_abs : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ |v.ofLp 0|) :=
        continuous_abs.measurable.comp ((continuous_apply 0).measurable.comp
          (EuclideanSpace.equiv (Fin 1) ℝ).continuous.measurable)
      have hm := hz_law.integral_comp (f := fun v : EuclideanSpace ℝ (Fin 1) ↦ |v.ofLp 0|)
        hm_abs.aestronglyMeasurable
      dsimp [Function.comp_def] at hm
      rw [hm, latentPriorMeasure_fin1_eq, integral_map ceRealEquiv.measurable.aemeasurable
        hm_abs.aestronglyMeasurable]
      have hce_eq : (fun x : ℝ ↦ |(ceRealEquiv x).ofLp 0|) = fun x : ℝ ↦ |x| := funext fun _ ↦ rfl
      rw [hce_eq]
      exact integral_abs_gaussianReal_zero_one
    have hnorm_eq : ‖∫ ω', (P[h | MeasurableSpace.comap y inferInstance] ω' -
        mapVaeEstimator ceMeanFin1 ceCovFin1 ceEncFin1 1 (((1 : ℝ) ^ 2 : ℂ) • 1) (y ω')) ∂P‖ =
        (3 / 2 : ℝ) * (2 / Real.sqrt (2 * Real.pi)) := by
      rw [hint_eq, hz_abs_eq, norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    exact hnorm_eq ▸ norm_integral_le_integral_norm _
  have hz_sq_eq : ∫ ω', ‖z ω' - ceEncFin1 (y ω')‖ ^ 2 ∂P = 1 := by
    simp only [ceEncFin1, sub_zero]
    have hm := hz_law.integral_comp (f := fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2)
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2).aestronglyMeasurable
    dsimp [Function.comp_def] at hm
    rw [hm, latentPriorMeasure_fin1_eq, integral_map ceRealEquiv.measurable.aemeasurable
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦
        ‖v‖ ^ 2).aestronglyMeasurable]
    simp_rw [show ∀ x : ℝ, ‖ceRealEquiv x‖ ^ 2 = x ^ 2 from fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; change ‖x‖ ^ 2 = x ^ 2; simp]
    have hv := variance_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
    rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at hv; simpa using hv
  refine ⟨Ω, inferInstance, P, hP, z, h, n, y, 1, ceMeanFin1, 3, ceCovFin1, 0, ceEncFin1,
    hz_law, hz_mem, hh_meas, hn_meas, fun _ ↦ rfl, zero_lt_one, hn_law, hind, ceMeanFin1_lip,
    ceCovFin1_lip, h_cg, hμ_mem, ceCovFin1_psd, E, hE_meas, hE_pos, fun ω hω ↦ ?_⟩
  have hω_cd : condDistrib z y P (y ω) = cePostKernel (y ω) := by
    by_contra hne; exact hω.2 (hN_sub hne)
  have hsqrt_tr : Real.sqrt (posteriorLatentCov z y P (y ω)).trace < 1 / 2 :=
    (Real.sqrt_le_sqrt (by rw [posteriorLatentCov_def, hω_cd]
                           exact cePostKernel_trace_le_one_tenth hω.1)).trans_lt hsqrt_le
  rw [hsnr, hmean_int_zero, Real.sqrt_zero, add_zero, hz_sq_eq, Real.sqrt_one]
  exact ⟨(mul_lt_mul_of_pos_left (hsqrt_tr.trans hpi_gt) (by norm_num)).trans_le hlhs_ge,
    hsqrt_tr.trans (by norm_num)⟩

end Papers.arxiv_2307_05352

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v1), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05352.CmeBoundAlgebra
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Posterior Moment Identities and Conditional Residual Integration for MAP-VAE

Measure-theoretic prerequisites for `cme_mapVae_expected_dist_le`: isotropic complex Gaussian
noise energy, posterior latent mean and covariance trace identities, L² membership of the
conditionally Gaussian decoder signal, and joint-Gaussian residual vanishing on measurable events
in `arXiv:2307.05352v1`.

## Main declarations

- `Papers.arxiv_2307_05352.integral_norm_sq_complexGaussianEuclidean_isotropic`,
  `Papers.arxiv_2307_05352.posteriorLatentMean_ae_eq_condExp`,
  `Papers.arxiv_2307_05352.integral_trace_posteriorLatentCov_eq`,
  `Papers.arxiv_2307_05352.sqrt_integral_norm_sub_sq_le_posterior`: isotropic Gaussian
  noise energy and posterior moments (`eq:bound_end1`, `eq:bound_end2`).
- `Papers.arxiv_2307_05352.continuous_condLmmse_one`,
  `Papers.arxiv_2307_05352.memLp_two_signal_of_cgDecoderKernel`,
  `Papers.arxiv_2307_05352.setIntegral_wienerResidual_eq_zero_fixed`: continuity of
  `condLmmse`, L² decoder integrability, and Gaussian residual orthogonality.

## Source correspondence

- `content/app.tex`: noise norm identity, conditional posterior
  moments, and residual orthogonality.

## Formalization Notes

In `arXiv:2307.05352v1`, `\label{eq:bound_end2}` omits the outer expectation over `y` inside the
square-root posterior covariance trace; `sqrt_integral_norm_sub_sq_le_posterior` proves the
corrected form with `\sqrt{\int \mathrm{tr}(C_{p_\theta(z|y)}(y)) dP}`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Isotropic Complex Gaussian Noise Energy & Posterior Moment Identities -/

private theorem hasLaw_ofLp_complexGaussianEuclidean {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℂ ι}
    {m : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ}
    (hX : HasLaw X (complexGaussianEuclidean m C) P) :
    HasLaw (fun ω ↦ (X ω).ofLp) (properComplexGaussianMeasure m.ofLp C) P := by
  have hm_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℂ ι → ι → ℂ) :=
    (EuclideanSpace.equiv ι ℂ).continuous.measurable
  have hm_toLp : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
    (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
  refine ⟨hm_ofLp.comp_aemeasurable hX.aemeasurable, ?_⟩
  have hmap : (P.map X).map (WithLp.ofLp : EuclideanSpace ℂ ι → ι → ℂ) =
      P.map (fun ω ↦ (X ω).ofLp) :=
    AEMeasurable.map_map_of_aemeasurable (by rw [hX.map_eq]; exact hm_ofLp.aemeasurable)
      hX.aemeasurable
  rw [← hmap, hX.map_eq, complexGaussianEuclidean_def, Measure.map_map hm_ofLp hm_toLp]
  exact Measure.map_id

/-- An isotropic proper complex Gaussian vector `n ~ N_ℂ(0, ς² I)` on `EuclideanSpace ℂ ι` belongs
to `L²(P)` and has expected squared Euclidean norm `(Fintype.card ι : ℝ) * ς ^ 2`. -/
theorem integral_norm_sq_complexGaussianEuclidean_isotropic {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {n : Ω → EuclideanSpace ℂ ι} {ς : ℝ}
    (hn : HasLaw n (complexGaussianEuclidean 0 ((ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P) :
    MemLp n 2 P ∧ ∫ ω, ‖n ω‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * ς ^ 2 := by
  set C : Matrix ι ι ℂ := (ς ^ 2 : ℂ) • 1
  have hn_ofLp : HasLaw (fun ω ↦ (n ω).ofLp) (properComplexGaussianMeasure 0 C) P := by
    simpa using hasLaw_ofLp_complexGaussianEuclidean hn
  have hC_psd : C.PosSemidef := by
    have hsmul : C = (ς ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [C, Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul (sq_nonneg ς)
  have hnorm : ∀ ω, ‖n ω‖ ^ 2 = ∑ i : ι, ‖(n ω).ofLp i‖ ^ 2 := fun ω ↦
    EuclideanSpace.norm_sq_eq (n ω)
  have hint_coord : ∀ i : ι, Integrable (fun ω ↦ ‖(n ω).ofLp i‖ ^ 2) P := by
    intro i
    have hint := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) C i
    simp only [Pi.zero_apply, sub_zero] at hint
    rw [← hn_ofLp.map_eq] at hint
    exact hint.comp_aemeasurable hn_ofLp.aemeasurable
  have hint_norm_sq : Integrable (fun ω ↦ ‖n ω‖ ^ 2) P := by
    simp_rw [hnorm]
    exact integrable_finsetSum _ fun i _ ↦ hint_coord i
  refine ⟨(memLp_two_iff_integrable_sq_norm hn.aemeasurable.aestronglyMeasurable).mpr hint_norm_sq,
    ?_⟩
  simp_rw [hnorm]
  rw [integral_finsetSum _ fun i _ ↦ hint_coord i]
  have hterm : ∀ i : ι, ∫ ω, ‖(n ω).ofLp i‖ ^ 2 ∂P = ς ^ 2 := by
    intro i
    have hi := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) hC_psd i
    simp only [Pi.zero_apply, sub_zero] at hi
    have hmap := hn_ofLp.integral_comp
      (f := fun z : ι → ℂ ↦ ‖z i‖ ^ 2)
      (continuous_norm.pow 2 |>.comp (continuous_apply i)).aestronglyMeasurable
    dsimp [Function.comp_def] at hmap
    rw [hmap, hi]
    simp [C]
    norm_cast
  simp [hterm]

/-- The posterior latent mean `posteriorLatentMean z y P (y ω)` agrees `P`-almost everywhere with
the conditional expectation `P[z | MeasurableSpace.comap y inferInstance] ω`. -/
theorem posteriorLatentMean_ae_eq_condExp {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {y : Ω → EuclideanSpace ℂ ι} (hy : Measurable y) :
    (fun ω ↦ posteriorLatentMean z y P (y ω)) =ᵐ[P]
      P[z | MeasurableSpace.comap y inferInstance] := by
  have hce := condExp_ae_eq_integral_condDistrib hy hz.aemeasurable
    (f := fun x : EuclideanSpace ℝ κ ↦ x) stronglyMeasurable_id (hz.integrable one_le_two)
  filter_upwards [hce] with ω hω
  rw [posteriorLatentMean_def]
  exact hω.symm

/-- Expected trace of the posterior latent covariance equals the conditional MMSE
`∫ ω, ‖z ω - P[z | mY] ω‖ ^ 2 ∂P`. -/
theorem integral_trace_posteriorLatentCov_eq {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {y : Ω → EuclideanSpace ℂ ι} (hy : Measurable y) :
    Integrable (fun ω ↦ (posteriorLatentCov z y P (y ω)).trace) P ∧
      ∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P =
        ∫ ω, ‖z ω - P[z | MeasurableSpace.comap y inferInstance] ω‖ ^ 2 ∂P := by
  have hcomp : P.map (fun ω ↦ (y ω, z ω)) = (P.map y) ⊗ₘ condDistrib z y P :=
    (condDistrib_ae_eq_iff_measure_eq_compProd hy.aemeasurable hz.aemeasurable _).mp
      Filter.EventuallyEq.rfl
  have hz_sq_map : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ ‖p.2‖ ^ 2)
      ((P.map y) ⊗ₘ condDistrib z y P) := by
    rw [← hcomp]
    have hint : Integrable (fun ω ↦ ‖z ω‖ ^ 2) P := hz.integrable_norm_pow two_ne_zero
    exact (integrable_map_measure
      (continuous_norm.pow 2 |>.comp continuous_snd).aestronglyMeasurable
      (hy.aemeasurable.prodMk hz.aemeasurable)).mpr hint
  have hae_memLp : ∀ᵐ y₀ ∂P.map y, MemLp id 2 (condDistrib z y P y₀) := by
    have hfin := (Measure.integrable_compProd_iff
      (continuous_norm.pow 2 |>.comp continuous_snd).aestronglyMeasurable).mp hz_sq_map
    filter_upwards [hfin.1] with y₀ hy₀
    exact (memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable).mpr hy₀
  have htrace_ae : (fun y₀ ↦ (posteriorLatentCov z y P y₀).trace) =ᵐ[P.map y]
      fun y₀ ↦ ∫ z₀, ‖z₀ - posteriorLatentMean z y P y₀‖ ^ 2 ∂(condDistrib z y P y₀) := by
    filter_upwards [hae_memLp] with y₀ hy₀
    have hid := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (condDistrib z y P y₀) hy₀ (posteriorLatentMean z y P y₀)
    rw [posteriorLatentMean_def, sub_self, norm_zero, sq, zero_mul, zero_add,
      ← posteriorLatentMean_def, ← posteriorLatentCov_def] at hid
    exact hid.symm
  have hmean_ae := posteriorLatentMean_ae_eq_condExp hz hy
  have hz_ce : MemLp (P[z | MeasurableSpace.comap y inferInstance]) 2 P :=
    hz.condExp one_le_two
  have hmean_memLp : MemLp (fun ω ↦ posteriorLatentMean z y P (y ω)) 2 P :=
    hz_ce.ae_eq hmean_ae.symm
  let F : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ → ℝ :=
    fun p ↦ ‖p.2 - posteriorLatentMean z y P p.1‖ ^ 2
  have hF_meas : StronglyMeasurable F := by
    have hm_mean : StronglyMeasurable (posteriorLatentMean z y P) := by
      have hpm : posteriorLatentMean z y P = fun x ↦ ∫ z₀, z₀ ∂(condDistrib z y P x) :=
        funext (posteriorLatentMean_def z y P)
      rw [hpm]
      exact StronglyMeasurable.integral_condDistrib
        (f := fun p : EuclideanSpace ℂ ι × EuclideanSpace ℝ κ ↦ p.2)
        continuous_snd.stronglyMeasurable
    exact ((continuous_snd.stronglyMeasurable.sub
      (hm_mean.comp_measurable measurable_fst)).norm).pow 2
  have hF_int_P : Integrable (fun ω ↦ F (y ω, z ω)) P :=
    (hz.sub hmean_memLp).integrable_norm_pow two_ne_zero
  have hF_int_cp : Integrable F ((P.map y) ⊗ₘ condDistrib z y P) := by
    rw [← hcomp]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable
      (hy.aemeasurable.prodMk hz.aemeasurable)).mpr hF_int_P
  have hint_inner : Integrable (fun y₀ ↦ ∫ z₀, F (y₀, z₀) ∂(condDistrib z y P y₀)) (P.map y) :=
    hF_int_cp.integral_compProd
  have hint_trace_map : Integrable (fun y₀ ↦ (posteriorLatentCov z y P y₀).trace) (P.map y) :=
    hint_inner.congr htrace_ae.symm
  have hint_trace : Integrable (fun ω ↦ (posteriorLatentCov z y P (y ω)).trace) P := by
    simpa [Function.comp_def] using hint_trace_map.comp_measurable hy
  refine ⟨hint_trace, ?_⟩
  calc
    ∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P
      = ∫ y₀, (posteriorLatentCov z y P y₀).trace ∂(P.map y) :=
        (integral_map hy.aemeasurable hint_trace_map.aestronglyMeasurable).symm
    _ = ∫ y₀, ∫ z₀, F (y₀, z₀) ∂(condDistrib z y P y₀) ∂(P.map y) :=
        integral_congr_ae htrace_ae
    _ = ∫ p, F p ∂((P.map y) ⊗ₘ condDistrib z y P) := (Measure.integral_compProd hF_int_cp).symm
    _ = ∫ p, F p ∂(P.map (fun ω ↦ (y ω, z ω))) := by rw [← hcomp]
    _ = ∫ ω, F (y ω, z ω) ∂P :=
        integral_map (hy.aemeasurable.prodMk hz.aemeasurable) hF_meas.aestronglyMeasurable
    _ = ∫ ω, ‖z ω - P[z | MeasurableSpace.comap y inferInstance] ω‖ ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hmean_ae] with ω hω
        simp [F, hω]

/-- Repaired posterior first- and second-moment triangle inequality
(`eq:bound_end1`–`eq:bound_end2`):
`√(E[‖z - μ_φ(y)‖²]) ≤ √(E[tr(C_{p_θ(z|y)}(y))]) + √(E[‖μ_{p_θ(z|y)}(y) - μ_φ(y)‖²])`. -/
theorem sqrt_integral_norm_sub_sq_le_posterior {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {y : Ω → EuclideanSpace ℂ ι} (hy : Measurable y)
    {μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ} (hμ_φ : MemLp (fun ω ↦ μ_φ (y ω)) 2 P) :
    Real.sqrt (∫ ω, ‖z ω - μ_φ (y ω)‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, (posteriorLatentCov z y P (y ω)).trace ∂P) +
        Real.sqrt (∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P) := by
  have hz_ce : MemLp (P[z | MeasurableSpace.comap y inferInstance]) 2 P :=
    hz.condExp one_le_two
  have hu : MemLp (fun ω ↦ z ω - P[z | MeasurableSpace.comap y inferInstance] ω) 2 P :=
    hz.sub hz_ce
  have hv : MemLp (fun ω ↦ P[z | MeasurableSpace.comap y inferInstance] ω - μ_φ (y ω)) 2 P :=
    hz_ce.sub hμ_φ
  have hw : MemLp (fun ω ↦ z ω - μ_φ (y ω)) 2 P := hz.sub hμ_φ
  have hsum : (fun ω ↦ z ω - μ_φ (y ω)) =
      (fun ω ↦ z ω - P[z | MeasurableSpace.comap y inferInstance] ω) +
        (fun ω ↦ P[z | MeasurableSpace.comap y inferInstance] ω - μ_φ (y ω)) := by
    ext ω
    simp [Pi.add_apply]
  have htri_enn : eLpNorm (fun ω ↦ z ω - μ_φ (y ω)) 2 P ≤
      eLpNorm (fun ω ↦ z ω - P[z | MeasurableSpace.comap y inferInstance] ω) 2 P +
        eLpNorm (fun ω ↦ P[z | MeasurableSpace.comap y inferInstance] ω - μ_φ (y ω)) 2 P := by
    rw [hsum]
    exact eLpNorm_add_le one_le_two
  have htoReal : ∀ {g : Ω → EuclideanSpace ℝ κ} (hg : MemLp g 2 P),
      (eLpNorm g 2 P).toReal = Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
    intro g hg
    rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hg,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Real.sqrt_eq_rpow]
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    htri_enn
  rw [ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top,
    htoReal hw, htoReal hu, htoReal hv,
    ← (integral_trace_posteriorLatentCov_eq hz hy).2] at htri
  have hmean_eq :
      ∫ ω, ‖P[z | MeasurableSpace.comap y inferInstance] ω - μ_φ (y ω)‖ ^ 2 ∂P =
        ∫ ω, ‖posteriorLatentMean z y P (y ω) - μ_φ (y ω)‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [posteriorLatentMean_ae_eq_condExp hz hy] with ω hω
    rw [hω]
  rwa [hmean_eq] at htri

/-! ### 2. Decoder L² Integrability, Estimator Continuity & Residual Orthogonality -/

/-- Continuity from global difference Lipschitz bound `‖f a - f b‖ ≤ L * ‖a - b‖`. -/
theorem continuous_of_norm_sub_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : E → F} {L : ℝ} (hf : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖) :
    Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max L 0)) fun a b ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (le_max_right L 0), dist_eq_norm, dist_eq_norm]
  exact (hf a b).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))

/-- Joint continuity of the decorrelated conditional LMMSE estimator `(z, y) ↦ condLmmse ...`
when `f₁, f₂` are continuous, `f₂` is PSD, and `S_n = (ς ^ 2 : ℂ) • 1` with `0 < ς`. -/
theorem continuous_condLmmse_one {κ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι} (hf₁ : Continuous f₁)
    {f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ} (hf₂ : Continuous f₂)
    (hf₂_psd : ∀ a, (f₂ a).PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    Continuous (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
      condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) p.1 p.2) := by
  set S_n : Matrix ι ι ℂ := (ς ^ 2 : ℂ) • 1
  have hinv_cont : Continuous (fun a : EuclideanSpace ℝ κ ↦ (f₂ a + S_n)⁻¹) := by
    have hsum_cont : Continuous (fun a : EuclideanSpace ℝ κ ↦ f₂ a + S_n) :=
      hf₂.add continuous_const
    have hdet_ne : ∀ a, (f₂ a + S_n).det ≠ 0 := fun a ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_sq_smul_one (hf₂_psd a) hς).isUnit).ne_zero
    have heq : (fun a : EuclideanSpace ℝ κ ↦ (f₂ a + S_n)⁻¹) =
        fun a ↦ ((f₂ a + S_n).det)⁻¹ • (f₂ a + S_n).adjugate := by
      ext a i j
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hsum_cont.matrix_det.inv₀ hdet_ne).smul hsum_cont.matrix_adjugate
  have hgain_cont : Continuous (fun a : EuclideanSpace ℝ κ ↦ f₂ a * (f₂ a + S_n)⁻¹) :=
    hf₂.mul hinv_cont
  have hmv_cont : Continuous (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
      (f₂ p.1 * (f₂ p.1 + S_n)⁻¹) *ᵥ (p.2.ofLp - (f₁ p.1).ofLp)) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hentry : Continuous (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
        (f₂ p.1 * (f₂ p.1 + S_n)⁻¹) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (hgain_cont.comp continuous_fst))
    have hvec : Continuous (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
        p.2.ofLp j - (f₁ p.1).ofLp j) :=
      ((continuous_apply j).comp ((EuclideanSpace.equiv ι ℂ).continuous.comp continuous_snd)).sub
        ((continuous_apply j).comp ((EuclideanSpace.equiv ι ℂ).continuous.comp
          (hf₁.comp continuous_fst)))
    exact hentry.mul hvec
  have heq : (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
      condLmmse f₁ f₂ 1 S_n p.1 p.2) = fun p ↦
        f₁ p.1 + (EuclideanSpace.equiv ι ℂ).symm
          ((f₂ p.1 * (f₂ p.1 + S_n)⁻¹) *ᵥ (p.2.ofLp - (f₁ p.1).ofLp)) := by
    ext p i
    simp [condLmmse_def, condLmmseGain_def]
  rw [heq]
  exact (hf₁.comp continuous_fst).add ((EuclideanSpace.equiv ι ℂ).symm.continuous.comp hmv_cont)

/-- Under a conditionally Gaussian decoder `cgDecoderKernel f₁ f₂` with globally Lipschitz
moments `f₁, f₂` and `z ∈ L²(P)`, the signal `h` belongs to `L²(P)`. -/
theorem memLp_two_signal_of_cgDecoderKernel {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ κ} (hz : MemLp z 2 P)
    {h : Ω → EuclideanSpace ℂ ι} (hh_meas : Measurable h)
    {f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι} {L₁ : ℝ}
    (hL₁ : ∀ a b, ‖f₁ a - f₁ b‖ ≤ L₁ * ‖a - b‖)
    {f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ} {L₂ : ℝ}
    (hL₂ : ∀ a b, ‖f₂ a - f₂ b‖ ≤ L₂ * ‖a - b‖)
    (hf₂_psd : ∀ a, (f₂ a).PosSemidef)
    (h_cg : condDistrib h z P =ᵐ[P.map z] cgDecoderKernel f₁ f₂) :
    MemLp h 2 P := by
  have hf₁_cont : Continuous f₁ := continuous_of_norm_sub_le hL₁
  have hf₂_cont : Continuous f₂ := continuous_of_norm_sub_le hL₂
  have hcomp : P.map (fun ω ↦ (z ω, h ω)) = (P.map z) ⊗ₘ cgDecoderKernel f₁ f₂ :=
    (condDistrib_ae_eq_iff_measure_eq_compProd hz.aemeasurable hh_meas.aemeasurable _).mp h_cg
  rw [memLp_two_iff_integrable_sq_norm hh_meas.aestronglyMeasurable]
  refine ⟨((continuous_norm.pow 2).measurable.comp hh_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖h ω‖)]
  have hmap_li : ∫⁻ ω, ENNReal.ofReal (‖h ω‖ ^ 2) ∂P =
      ∫⁻ z₀, ∫⁻ h₀, ENNReal.ofReal (‖h₀‖ ^ 2) ∂(cgDecoderKernel f₁ f₂ z₀) ∂(P.map z) := by
    have hm_sq : Measurable (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℂ ι ↦
        ENNReal.ofReal (‖p.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.comp measurable_snd)
    calc
      ∫⁻ ω, ENNReal.ofReal (‖h ω‖ ^ 2) ∂P
        = ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(P.map (fun ω ↦ (z ω, h ω))) :=
          (lintegral_map' hm_sq.aemeasurable (hz.aemeasurable.prodMk hh_meas.aemeasurable)).symm
      _ = ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂((P.map z) ⊗ₘ cgDecoderKernel f₁ f₂) := by rw [hcomp]
      _ = ∫⁻ z₀, ∫⁻ h₀, ENNReal.ofReal (‖h₀‖ ^ 2) ∂(cgDecoderKernel f₁ f₂ z₀) ∂(P.map z) :=
          Measure.lintegral_compProd hm_sq
  rw [hmap_li]
  let K₁ : ℝ := max L₁ 0
  let K₂ : ℝ := max L₂ 0
  let B : EuclideanSpace ℝ κ → ℝ := fun z₀ ↦
    2 * (‖f₁ 0‖ + K₁ * ‖z₀‖) ^ 2 + 2 * (Fintype.card ι : ℝ) * (‖f₂ 0‖ + K₂ * ‖z₀‖)
  have hinner_le : ∀ z₀, ∫⁻ h₀, ENNReal.ofReal (‖h₀‖ ^ 2) ∂(cgDecoderKernel f₁ f₂ z₀) ≤
      ENNReal.ofReal (B z₀) := by
    intro z₀
    rw [cgDecoderKernel_apply hf₁_cont.measurable hf₂_cont.measurable z₀]
    set μz := complexGaussianEuclidean (f₁ z₀) (f₂ z₀)
    have hlaw_id : HasLaw (id : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι) μz μz :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hlaw_ofLp := hasLaw_ofLp_complexGaussianEuclidean hlaw_id
    have hp_pt : ∀ h₀ : EuclideanSpace ℂ ι,
        ‖h₀‖ ^ 2 ≤ 2 * ‖f₁ z₀‖ ^ 2 + 2 * ∑ i : ι, ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2 := by
      intro h₀
      have hsub_sq : ‖h₀ - f₁ z₀‖ ^ 2 = ∑ i : ι, ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2 := by
        simpa [WithLp.ofLp_sub] using EuclideanSpace.norm_sq_eq (h₀ - f₁ z₀)
      rw [← hsub_sq]
      have htri : ‖h₀‖ ≤ ‖f₁ z₀‖ + ‖h₀ - f₁ z₀‖ := by
        simpa using norm_add_le (f₁ z₀) (h₀ - f₁ z₀)
      have hsq : ‖h₀‖ ^ 2 ≤ (‖f₁ z₀‖ + ‖h₀ - f₁ z₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖f₁ z₀‖ - ‖h₀ - f₁ z₀‖)]
    have hint_i : ∀ i : ι, Integrable (fun h₀ : EuclideanSpace ℂ ι ↦
        ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2) μz := by
      intro i
      have hi := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (f₁ z₀).ofLp (f₂ z₀) i
      rw [← hlaw_ofLp.map_eq] at hi
      exact hi.comp_aemeasurable hlaw_ofLp.aemeasurable
    have hint_rhs : Integrable (fun h₀ : EuclideanSpace ℂ ι ↦
        2 * ‖f₁ z₀‖ ^ 2 + 2 * ∑ i : ι, ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2) μz :=
      (integrable_const _).add ((integrable_finsetSum _ fun i _ ↦ hint_i i).const_mul 2)
    have hli_le : ∫⁻ h₀, ENNReal.ofReal (‖h₀‖ ^ 2) ∂μz ≤
        ENNReal.ofReal (∫ h₀, (2 * ‖f₁ z₀‖ ^ 2 +
          2 * ∑ i : ι, ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2) ∂μz) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Filter.Eventually.of_forall fun h₀ ↦ by positivity)]
      exact lintegral_mono fun h₀ ↦ ENNReal.ofReal_le_ofReal (hp_pt h₀)
    refine hli_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_add (integrable_const _)
      ((integrable_finsetSum _ fun i _ ↦ hint_i i).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hint_i i]
    have hsum_le : ∑ i : ι, ∫ h₀ : EuclideanSpace ℂ ι, ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2 ∂μz ≤
        (Fintype.card ι : ℝ) * ‖f₂ z₀‖ := by
      calc
        ∑ i : ι, ∫ h₀ : EuclideanSpace ℂ ι, ‖h₀.ofLp i - (f₁ z₀).ofLp i‖ ^ 2 ∂μz
          = ∑ i : ι, (f₂ z₀ i i).re := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmap := hlaw_ofLp.integral_comp
              (f := fun u : ι → ℂ ↦ ‖u i - (f₁ z₀).ofLp i‖ ^ 2)
              (((continuous_apply i).sub continuous_const).norm.pow 2).aestronglyMeasurable
            dsimp [Function.comp_def] at hmap
            rw [hmap, integral_norm_sq_sub_eval_properComplexGaussianMeasure _ (hf₂_psd z₀) i]
        _ ≤ ∑ _i : ι, ‖f₂ z₀‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (Complex.re_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm (f₂ z₀) i i)
        _ = (Fintype.card ι : ℝ) * ‖f₂ z₀‖ := by simp
    have hf₁_lin : ‖f₁ z₀‖ ≤ ‖f₁ 0‖ + K₁ * ‖z₀‖ := by
      have h1 : ‖f₁ z₀‖ ≤ ‖f₁ 0‖ + ‖f₁ z₀ - f₁ 0‖ := by
        simpa using norm_add_le (f₁ 0) (f₁ z₀ - f₁ 0)
      have h2 : ‖f₁ z₀ - f₁ 0‖ ≤ K₁ * ‖z₀‖ := by
        simpa [sub_zero] using (hL₁ z₀ 0).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (norm_nonneg _))
      linarith
    have hf₂_lin : ‖f₂ z₀‖ ≤ ‖f₂ 0‖ + K₂ * ‖z₀‖ := by
      have h1 : ‖f₂ z₀‖ ≤ ‖f₂ 0‖ + ‖f₂ z₀ - f₂ 0‖ := by
        simpa using norm_add_le (f₂ 0) (f₂ z₀ - f₂ 0)
      have h2 : ‖f₂ z₀ - f₂ 0‖ ≤ K₂ * ‖z₀‖ := by
        simpa [sub_zero] using (hL₂ z₀ 0).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₂ 0) (norm_nonneg _))
      linarith
    have hf₁_sq : ‖f₁ z₀‖ ^ 2 ≤ (‖f₁ 0‖ + K₁ * ‖z₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hf₁_lin 2
    dsimp [B]
    nlinarith [(by positivity : (0 : ℝ) ≤ Fintype.card ι)]
  have hB_int : Integrable (fun ω ↦ B (z ω)) P := by
    have hz1 : Integrable (fun ω ↦ ‖z ω‖) P := (hz.integrable one_le_two).norm
    have hz2 : Integrable (fun ω ↦ ‖z ω‖ ^ 2) P := hz.integrable_norm_pow two_ne_zero
    have heq : (fun ω ↦ B (z ω)) = fun ω ↦
        (2 * ‖f₁ 0‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * ‖f₂ 0‖) +
          (4 * ‖f₁ 0‖ * K₁ + 2 * (Fintype.card ι : ℝ) * K₂) * ‖z ω‖ +
          (2 * K₁ ^ 2) * ‖z ω‖ ^ 2 := by
      ext ω
      dsimp [B]
      ring
    rw [heq]
    exact ((integrable_const _).add (hz1.const_mul _)).add (hz2.const_mul _)
  have hB_meas : Measurable (fun z₀ ↦ ENNReal.ofReal (B z₀)) :=
    ENNReal.measurable_ofReal.comp (by dsimp [B]; fun_prop)
  calc
    ∫⁻ z₀, ∫⁻ h₀, ENNReal.ofReal (‖h₀‖ ^ 2) ∂(cgDecoderKernel f₁ f₂ z₀) ∂(P.map z)
      ≤ ∫⁻ z₀, ENNReal.ofReal (B z₀) ∂(P.map z) := lintegral_mono hinner_le
    _ = ∫⁻ ω, ENNReal.ofReal (B (z ω)) ∂P :=
        lintegral_map' hB_meas.aemeasurable hz.aemeasurable
    _ < ⊤ := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [B]; have : 0 ≤ K₁ := le_max_right _ _; have : 0 ≤ K₂ := le_max_right _ _
        positivity)).mp hB_int.hasFiniteIntegral

/-- Orthogonality of the Wiener residual `(p.1 - μ) - T *ᵥ (p.1 + p.2 - μ)` against every
measurable event of `p.1 + p.2` under independent proper complex Gaussians `p.1 ~ N_ℂ(μ, C)` and
`p.2 ~ N_ℂ(0, ς² 1)`. -/
theorem setIntegral_wienerResidual_eq_zero_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ς : ℝ} (hς : 0 < ς)
    {B : Set (ι → ℂ)} (hB : MeasurableSet B) :
    let S_n : Matrix ι ι ℂ := (ς ^ 2 : ℂ) • 1
    let Q : Measure ((ι → ℂ) × (ι → ℂ)) :=
      (properComplexGaussianMeasure μ C).prod (properComplexGaussianMeasure 0 S_n)
    let T : Matrix ι ι ℂ := C * (C + S_n)⁻¹
    ∫ p in (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ⁻¹' B,
      ((p.1 - μ) - T *ᵥ ((p.1 + p.2) - μ)) ∂Q = 0 := by
  intro S_n Q T
  have hS_psd : S_n.PosSemidef := by
    have hsmul : S_n = (ς ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [S_n, Complex.real_smul]
    rw [hsmul]; exact Matrix.PosSemidef.one.smul (sq_nonneg ς)
  let H₀ : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) := fun p ↦ p.1 - μ
  let N₀ : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) := fun p ↦ p.2
  have hH₀_law : HasLaw H₀ (properComplexGaussianMeasure 0 C) Q := by
    have hfst : HasLaw Prod.fst (properComplexGaussianMeasure μ C) Q :=
      ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    have haff := hfst.affine_properComplexGaussianMeasure hC 1 (-μ)
    simpa [H₀, sub_eq_add_neg] using haff
  have hN₀_law : HasLaw N₀ (properComplexGaussianMeasure 0 S_n) Q :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hind_HN : IndepFun H₀ N₀ Q :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp
      (measurable_id.sub measurable_const) measurable_id
  have hgauss_HN : HasGaussianLaw (fun p ↦ (H₀ p, N₀ p)) Q :=
    hind_HN.hasGaussianLaw hH₀_law.hasGaussianLaw hN₀_law.hasGaussianLaw
  let mulVecCLM : Matrix ι ι ℂ → ((ι → ℂ) →L[ℝ] (ι → ℂ)) := fun M ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ M *ᵥ v
        map_add' := fun u v ↦ Matrix.mulVec_add M u v
        map_smul' := fun r v ↦ by
          ext i
          simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
  let L_R : ((ι → ℂ) × (ι → ℂ)) →L[ℝ] (ι ⊕ ι → ℝ) :=
    (complexToRealPi ι).toContinuousLinearMap.comp
      ((mulVecCLM (1 - T)).comp (ContinuousLinearMap.fst ℝ (ι → ℂ) (ι → ℂ)) -
        (mulVecCLM T).comp (ContinuousLinearMap.snd ℝ (ι → ℂ) (ι → ℂ)))
  let L_Y : ((ι → ℂ) × (ι → ℂ)) →L[ℝ] (ι ⊕ ι → ℝ) :=
    (complexToRealPi ι).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ (ι → ℂ) (ι → ℂ)) +
        (ContinuousLinearMap.snd ℝ (ι → ℂ) (ι → ℂ)))
  let R : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) := fun p ↦ (1 - T) *ᵥ H₀ p - T *ᵥ N₀ p
  let Y₀ : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) := fun p ↦ H₀ p + N₀ p
  have hgauss_RY : HasGaussianLaw
      (fun p ↦ (fun k ↦ complexToRealPi ι (R p) k, fun l ↦ complexToRealPi ι (Y₀ p) l)) Q :=
    hgauss_HN.map_fun (L_R.prod L_Y)
  have hmean_H₀ : ∀ a : ι, ∫ p, H₀ p a ∂Q = 0 := by
    intro a
    have hm := hH₀_law.integral_comp (f := fun z : ι → ℂ ↦ z a)
      (continuous_apply a).aestronglyMeasurable
    have hid := congr_fun (integral_id_properComplexGaussianMeasure (0 : ι → ℂ) C) a
    rw [eval_integral fun i ↦ (memLp_apply_properComplexGaussianMeasure
      0 C i 1 ENNReal.one_ne_top).integrable le_rfl] at hid
    simpa [Function.comp_def] using hm.trans hid
  have hmean_N₀ : ∀ a : ι, ∫ p, N₀ p a ∂Q = 0 := by
    intro a
    have hm := hN₀_law.integral_comp (f := fun z : ι → ℂ ↦ z a)
      (continuous_apply a).aestronglyMeasurable
    have hid := congr_fun (integral_id_properComplexGaussianMeasure (0 : ι → ℂ) S_n) a
    rw [eval_integral fun i ↦ (memLp_apply_properComplexGaussianMeasure
      0 S_n i 1 ENNReal.one_ne_top).integrable le_rfl] at hid
    simpa [Function.comp_def] using hm.trans hid
  have hH₀_mem2 : ∀ a : ι, MemLp (fun p ↦ H₀ p a) 2 Q := fun a ↦ by
    have hm := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C a 2 ENNReal.ofNat_ne_top
    rw [← hH₀_law.map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hH₀_law.aemeasurable).mp hm
  have hN₀_mem2 : ∀ a : ι, MemLp (fun p ↦ N₀ p a) 2 Q := fun a ↦ by
    have hm := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) S_n a 2 ENNReal.ofNat_ne_top
    rw [← hN₀_law.map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hN₀_law.aemeasurable).mp hm
  have hR_mem2 : ∀ i : ι, MemLp (fun p ↦ R p i) 2 Q := fun i ↦ by
    have heq : (fun p ↦ R p i) = fun p ↦
        (∑ a : ι, (1 - T) i a * H₀ p a) - ∑ a : ι, T i a * N₀ p a := by
      ext p; simp [R, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (memLp_finsetSum Finset.univ fun a _ ↦ (hH₀_mem2 a).const_mul _).sub
      (memLp_finsetSum Finset.univ fun a _ ↦ (hN₀_mem2 a).const_mul _)
  have hY₀_mem2 : ∀ j : ι, MemLp (fun p ↦ Y₀ p j) 2 Q := fun j ↦ (hH₀_mem2 j).add (hN₀_mem2 j)
  have hmean_R : ∀ i : ι, ∫ p, R p i ∂Q = 0 := by
    intro i
    have heq : (fun p ↦ R p i) = fun p ↦
        (∑ a : ι, (1 - T) i a * H₀ p a) - ∑ a : ι, T i a * N₀ p a := by
      ext p; simp [R, Matrix.mulVec, dotProduct]
    rw [heq, integral_sub
      (integrable_finsetSum Finset.univ fun a _ ↦ ((hH₀_mem2 a).integrable one_le_two).const_mul _)
      (integrable_finsetSum Finset.univ fun a _ ↦ ((hN₀_mem2 a).integrable one_le_two).const_mul _),
      integral_finsetSum Finset.univ fun a _ ↦ ((hH₀_mem2 a).integrable one_le_two).const_mul _,
      integral_finsetSum Finset.univ fun a _ ↦ ((hN₀_mem2 a).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hmean_H₀, hmean_N₀]
  have hmean_Y₀ : ∀ j : ι, ∫ p, Y₀ p j ∂Q = 0 := by
    intro j
    rw [show (fun p ↦ Y₀ p j) = (fun p ↦ H₀ p j + N₀ p j) from rfl,
      integral_add ((hH₀_mem2 j).integrable one_le_two) ((hN₀_mem2 j).integrable one_le_two),
      hmean_H₀, hmean_N₀, add_zero]
  have horth_conj : ∀ i j : ι, ∫ p, R p i * star (Y₀ p j) ∂Q = 0 := by
    intro i j
    have hHH : ∀ a : ι, ∫ p, H₀ p a * star (H₀ p j) ∂Q = C a j := by
      intro a
      have hm := hH₀_law.integral_comp (f := fun z : ι → ℂ ↦ z a * star (z j))
        ((continuous_apply a).mul (continuous_star.comp (continuous_apply j))).aestronglyMeasurable
      have hc := integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC a j
      simp only [Pi.zero_apply, sub_zero] at hc
      exact hm.trans hc
    have hNN : ∀ a : ι, ∫ p, N₀ p a * star (N₀ p j) ∂Q = S_n a j := by
      intro a
      have hm := hN₀_law.integral_comp (f := fun z : ι → ℂ ↦ z a * star (z j))
        ((continuous_apply a).mul (continuous_star.comp (continuous_apply j))).aestronglyMeasurable
      have hc := integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) hS_psd a j
      simp only [Pi.zero_apply, sub_zero] at hc
      exact hm.trans hc
    have hHN : ∀ a : ι, ∫ p, H₀ p a * star (N₀ p j) ∂Q = 0 := by
      intro a
      have hind := (hind_HN.comp (continuous_apply a).measurable
        (continuous_star.comp (continuous_apply j)).measurable).integral_fun_mul_eq_mul_integral
        (hH₀_mem2 a).aestronglyMeasurable (hN₀_mem2 j).aestronglyMeasurable.star
      change ∫ p, ((fun z : ι → ℂ ↦ z a) ∘ H₀) p * ((star ∘ fun z : ι → ℂ ↦ z j) ∘ N₀) p ∂Q = 0
      rw [hind]
      dsimp only [Function.comp_def]
      rw [hmean_H₀ a, zero_mul]
    have hNH : ∀ a : ι, ∫ p, N₀ p a * star (H₀ p j) ∂Q = 0 := by
      intro a
      have hind := (hind_HN.symm.comp (continuous_apply a).measurable
        (continuous_star.comp (continuous_apply j)).measurable).integral_fun_mul_eq_mul_integral
        (hN₀_mem2 a).aestronglyMeasurable (hH₀_mem2 j).aestronglyMeasurable.star
      change ∫ p, ((fun z : ι → ℂ ↦ z a) ∘ N₀) p * ((star ∘ fun z : ι → ℂ ↦ z j) ∘ H₀) p ∂Q = 0
      rw [hind]
      dsimp only [Function.comp_def]
      rw [hmean_N₀ a, zero_mul]
    have hexp : (fun p ↦ R p i * star (Y₀ p j)) = fun p ↦
        (∑ a : ι, (1 - T) i a * (H₀ p a * star (H₀ p j))) +
        (∑ a : ι, (1 - T) i a * (H₀ p a * star (N₀ p j))) -
        (∑ a : ι, T i a * (N₀ p a * star (H₀ p j))) -
        (∑ a : ι, T i a * (N₀ p a * star (N₀ p j))) := by
      ext p
      have hR : R p i = (∑ a : ι, (1 - T) i a * H₀ p a) - ∑ a : ι, T i a * N₀ p a := rfl
      have hY : star (Y₀ p j) = star (H₀ p j) + star (N₀ p j) := star_add _ _
      rw [hR, hY]
      simp only [sub_mul, mul_add, Finset.sum_mul, mul_assoc]
      ring
    have hint_pair : ∀ {U V : (ι → ℂ) × (ι → ℂ) → ℂ},
        MemLp U 2 Q → MemLp V 2 Q → Integrable (fun p ↦ U p * star (V p)) Q :=
      fun hU hV ↦ hU.integrable_mul hV.star
    rw [hexp, integral_sub, integral_sub, integral_add]
    · rw [integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _,
        integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _,
        integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hN₀_mem2 a) (hH₀_mem2 j)).const_mul _,
        integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hN₀_mem2 a) (hN₀_mem2 j)).const_mul _]
      simp only [integral_const_mul, hHH, hNN, hHN, hNH, mul_zero, Finset.sum_const_zero,
        add_zero, sub_zero]
      change ((1 - T) * C - T * S_n) i j = 0
      have hmat : (1 - T) * C - T * S_n = 0 := by
        have hCS : IsUnit (C + S_n).det :=
          (Matrix.isUnit_iff_isUnit_det (C + S_n)).mp (posDef_add_sq_smul_one hC hς).isUnit
        calc
          (1 - T) * C - T * S_n = C - T * (C + S_n) := by
            rw [sub_mul, one_mul, mul_add, sub_sub]
          _ = C - C * ((C + S_n)⁻¹ * (C + S_n)) := by simp [T, Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.nonsing_inv_mul _ hCS, Matrix.mul_one, sub_self]
      rw [hmat, Matrix.zero_apply]
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _
    · exact (integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _).add
        (integrable_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _)
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair (hN₀_mem2 a) (hH₀_mem2 j)).const_mul _
    · exact ((integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _).add
        (integrable_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _)).sub
        (integrable_finsetSum Finset.univ fun a _ ↦
          (hint_pair (hN₀_mem2 a) (hH₀_mem2 j)).const_mul _)
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair (hN₀_mem2 a) (hN₀_mem2 j)).const_mul _
  have horth_unconj : ∀ i j : ι, ∫ p, R p i * Y₀ p j ∂Q = 0 := by
    intro i j
    have hHH : ∀ a : ι, ∫ p, H₀ p a * H₀ p j ∂Q = 0 := by
      intro a
      have hm := hH₀_law.integral_comp (f := fun z : ι → ℂ ↦ z a * z j)
        ((continuous_apply a).mul (continuous_apply j)).aestronglyMeasurable
      have hc := integral_mul_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC a j
      simp only [Pi.zero_apply, sub_zero] at hc
      exact hm.trans hc
    have hNN : ∀ a : ι, ∫ p, N₀ p a * N₀ p j ∂Q = 0 := by
      intro a
      have hm := hN₀_law.integral_comp (f := fun z : ι → ℂ ↦ z a * z j)
        ((continuous_apply a).mul (continuous_apply j)).aestronglyMeasurable
      have hc := integral_mul_sub_properComplexGaussianMeasure (0 : ι → ℂ) hS_psd a j
      simp only [Pi.zero_apply, sub_zero] at hc
      exact hm.trans hc
    have hHN : ∀ a : ι, ∫ p, H₀ p a * N₀ p j ∂Q = 0 := by
      intro a
      have hind := (hind_HN.comp (continuous_apply a).measurable
        (continuous_apply j).measurable).integral_fun_mul_eq_mul_integral
        (hH₀_mem2 a).aestronglyMeasurable (hN₀_mem2 j).aestronglyMeasurable
      change ∫ p, ((fun z : ι → ℂ ↦ z a) ∘ H₀) p * ((fun z : ι → ℂ ↦ z j) ∘ N₀) p ∂Q = 0
      rw [hind]
      dsimp only [Function.comp_def]
      rw [hmean_H₀ a, zero_mul]
    have hNH : ∀ a : ι, ∫ p, N₀ p a * H₀ p j ∂Q = 0 := by
      intro a
      have hind := (hind_HN.symm.comp (continuous_apply a).measurable
        (continuous_apply j).measurable).integral_fun_mul_eq_mul_integral
        (hN₀_mem2 a).aestronglyMeasurable (hH₀_mem2 j).aestronglyMeasurable
      change ∫ p, ((fun z : ι → ℂ ↦ z a) ∘ N₀) p * ((fun z : ι → ℂ ↦ z j) ∘ H₀) p ∂Q = 0
      rw [hind]
      dsimp only [Function.comp_def]
      rw [hmean_N₀ a, zero_mul]
    have hexp : (fun p ↦ R p i * Y₀ p j) = fun p ↦
        (∑ a : ι, (1 - T) i a * (H₀ p a * H₀ p j)) +
        (∑ a : ι, (1 - T) i a * (H₀ p a * N₀ p j)) -
        (∑ a : ι, T i a * (N₀ p a * H₀ p j)) -
        (∑ a : ι, T i a * (N₀ p a * N₀ p j)) := by
      ext p
      have hR : R p i = (∑ a : ι, (1 - T) i a * H₀ p a) - ∑ a : ι, T i a * N₀ p a := rfl
      have hY : Y₀ p j = H₀ p j + N₀ p j := rfl
      rw [hR, hY]
      simp only [sub_mul, mul_add, Finset.sum_mul, mul_assoc]
      ring
    have hint_pair_u : ∀ {U V : (ι → ℂ) × (ι → ℂ) → ℂ},
        MemLp U 2 Q → MemLp V 2 Q → Integrable (fun p ↦ U p * V p) Q :=
      fun hU hV ↦ hU.integrable_mul hV
    rw [hexp, integral_sub, integral_sub, integral_add]
    · rw [integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _,
        integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _,
        integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hN₀_mem2 a) (hH₀_mem2 j)).const_mul _,
        integral_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hN₀_mem2 a) (hN₀_mem2 j)).const_mul _]
      simp [integral_const_mul, hHH, hNN, hHN, hNH]
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair_u (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair_u (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _
    · exact (integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair_u (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _).add
        (integrable_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _)
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair_u (hN₀_mem2 a) (hH₀_mem2 j)).const_mul _
    · exact ((integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair_u (hH₀_mem2 a) (hH₀_mem2 j)).const_mul _).add
        (integrable_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hH₀_mem2 a) (hN₀_mem2 j)).const_mul _)).sub
        (integrable_finsetSum Finset.univ fun a _ ↦
          (hint_pair_u (hN₀_mem2 a) (hH₀_mem2 j)).const_mul _)
    · exact integrable_finsetSum Finset.univ fun a _ ↦
        (hint_pair_u (hN₀_mem2 a) (hN₀_mem2 j)).const_mul _
  have hcov_zero : ∀ k l : ι ⊕ ι,
      cov[fun p ↦ complexToRealPi ι (R p) k, fun p ↦ complexToRealPi ι (Y₀ p) l; Q] = 0 := by
    intro k l
    have hmean_Rk : ∫ p, complexToRealPi ι (R p) k ∂Q = 0 := by
      cases k with
      | inl i =>
        have h := Complex.reCLM.integral_comp_comm ((hR_mem2 i).integrable one_le_two)
        have heq : (fun p ↦ complexToRealPi ι (R p) (Sum.inl i)) =
            fun p ↦ Complex.reCLM (R p i) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq, h, hmean_R i, map_zero]
      | inr i =>
        have h := Complex.imCLM.integral_comp_comm ((hR_mem2 i).integrable one_le_two)
        have heq : (fun p ↦ complexToRealPi ι (R p) (Sum.inr i)) =
            fun p ↦ Complex.imCLM (R p i) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq, h, hmean_R i, map_zero]
    have hmean_Yl : ∫ p, complexToRealPi ι (Y₀ p) l ∂Q = 0 := by
      cases l with
      | inl j =>
        have h := Complex.reCLM.integral_comp_comm ((hY₀_mem2 j).integrable one_le_two)
        have heq : (fun p ↦ complexToRealPi ι (Y₀ p) (Sum.inl j)) =
            fun p ↦ Complex.reCLM (Y₀ p j) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq, h, hmean_Y₀ j, map_zero]
      | inr j =>
        have h := Complex.imCLM.integral_comp_comm ((hY₀_mem2 j).integrable one_le_two)
        have heq : (fun p ↦ complexToRealPi ι (Y₀ p) (Sum.inr j)) =
            fun p ↦ Complex.imCLM (Y₀ p j) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq, h, hmean_Y₀ j, map_zero]
    have hRk_mem2 : MemLp (fun p ↦ complexToRealPi ι (R p) k) 2 Q := by
      cases k with
      | inl i =>
        have heq : (fun p ↦ complexToRealPi ι (R p) (Sum.inl i)) =
            (Complex.reCLM ∘ fun p ↦ R p i) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq]
        exact Complex.reCLM.comp_memLp' (hR_mem2 i)
      | inr i =>
        have heq : (fun p ↦ complexToRealPi ι (R p) (Sum.inr i)) =
            (Complex.imCLM ∘ fun p ↦ R p i) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq]
        exact Complex.imCLM.comp_memLp' (hR_mem2 i)
    have hYl_mem2 : MemLp (fun p ↦ complexToRealPi ι (Y₀ p) l) 2 Q := by
      cases l with
      | inl j =>
        have heq : (fun p ↦ complexToRealPi ι (Y₀ p) (Sum.inl j)) =
            (Complex.reCLM ∘ fun p ↦ Y₀ p j) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq]
        exact Complex.reCLM.comp_memLp' (hY₀_mem2 j)
      | inr j =>
        have heq : (fun p ↦ complexToRealPi ι (Y₀ p) (Sum.inr j)) =
            (Complex.imCLM ∘ fun p ↦ Y₀ p j) := by
          ext p; simp [complexToRealPi_apply]
        rw [heq]
        exact Complex.imCLM.comp_memLp' (hY₀_mem2 j)
    rw [covariance_eq_sub hRk_mem2 hYl_mem2, hmean_Rk, hmean_Yl, mul_zero, sub_zero]
    have hparts : ∀ i j : ι,
        (∫ p, (R p i).re * (Y₀ p j).re ∂Q = 0) ∧
        (∫ p, (R p i).re * (Y₀ p j).im ∂Q = 0) ∧
        (∫ p, (R p i).im * (Y₀ p j).re ∂Q = 0) ∧
        (∫ p, (R p i).im * (Y₀ p j).im ∂Q = 0) := by
      intro i j
      have hc_int : Integrable (fun p ↦ R p i * star (Y₀ p j)) Q :=
        (hR_mem2 i).integrable_mul (hY₀_mem2 j).star
      have hu_int : Integrable (fun p ↦ R p i * Y₀ p j) Q :=
        (hR_mem2 i).integrable_mul (hY₀_mem2 j)
      have hrr_int : Integrable (fun p ↦ (R p i).re * (Y₀ p j).re) Q :=
        (Complex.reCLM.comp_memLp' (hR_mem2 i)).integrable_mul
          (Complex.reCLM.comp_memLp' (hY₀_mem2 j))
      have hri_int : Integrable (fun p ↦ (R p i).re * (Y₀ p j).im) Q :=
        (Complex.reCLM.comp_memLp' (hR_mem2 i)).integrable_mul
          (Complex.imCLM.comp_memLp' (hY₀_mem2 j))
      have hir_int : Integrable (fun p ↦ (R p i).im * (Y₀ p j).re) Q :=
        (Complex.imCLM.comp_memLp' (hR_mem2 i)).integrable_mul
          (Complex.reCLM.comp_memLp' (hY₀_mem2 j))
      have hii_int : Integrable (fun p ↦ (R p i).im * (Y₀ p j).im) Q :=
        (Complex.imCLM.comp_memLp' (hR_mem2 i)).integrable_mul
          (Complex.imCLM.comp_memLp' (hY₀_mem2 j))
      have h1 : (∫ p, (R p i).re * (Y₀ p j).re ∂Q) + (∫ p, (R p i).im * (Y₀ p j).im ∂Q) = 0 := by
        rw [← integral_add hrr_int hii_int]
        have heq : (fun p ↦ (R p i).re * (Y₀ p j).re + (R p i).im * (Y₀ p j).im) =
            fun p ↦ Complex.reCLM (R p i * star (Y₀ p j)) := by
          ext p; simp [Complex.mul_re]
        rw [heq, Complex.reCLM.integral_comp_comm hc_int, horth_conj i j, map_zero]
      have h2 : (∫ p, (R p i).re * (Y₀ p j).re ∂Q) - (∫ p, (R p i).im * (Y₀ p j).im ∂Q) = 0 := by
        rw [← integral_sub hrr_int hii_int]
        have heq : (fun p ↦ (R p i).re * (Y₀ p j).re - (R p i).im * (Y₀ p j).im) =
            fun p ↦ Complex.reCLM (R p i * Y₀ p j) := by
          ext p; simp [Complex.mul_re]
        rw [heq, Complex.reCLM.integral_comp_comm hu_int, horth_unconj i j, map_zero]
      have h3 : (∫ p, (R p i).im * (Y₀ p j).re ∂Q) - (∫ p, (R p i).re * (Y₀ p j).im ∂Q) = 0 := by
        rw [← integral_sub hir_int hri_int]
        have heq : (fun p ↦ (R p i).im * (Y₀ p j).re - (R p i).re * (Y₀ p j).im) =
            fun p ↦ Complex.imCLM (R p i * star (Y₀ p j)) := by
          ext p; simp [Complex.mul_im]; ring
        rw [heq, Complex.imCLM.integral_comp_comm hc_int, horth_conj i j, map_zero]
      have h4 : (∫ p, (R p i).re * (Y₀ p j).im ∂Q) + (∫ p, (R p i).im * (Y₀ p j).re ∂Q) = 0 := by
        rw [← integral_add hri_int hir_int]
        have heq : (fun p ↦ (R p i).re * (Y₀ p j).im + (R p i).im * (Y₀ p j).re) =
            fun p ↦ Complex.imCLM (R p i * Y₀ p j) := by
          ext p; simp [Complex.mul_im]
        rw [heq, Complex.imCLM.integral_comp_comm hu_int, horth_unconj i j, map_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    cases k with
    | inl i =>
      cases l with
      | inl j => simpa [complexToRealPi_apply] using (hparts i j).1
      | inr j => simpa [complexToRealPi_apply] using (hparts i j).2.1
    | inr i =>
      cases l with
      | inl j => simpa [complexToRealPi_apply] using (hparts i j).2.2.1
      | inr j => simpa [complexToRealPi_apply] using (hparts i j).2.2.2
  have hind_real := hgauss_RY.indepFun_of_covariance_eval hcov_zero
  have hind_RY : IndepFun R (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) Q := by
    have hadd_m : Continuous (fun v : ι → ℂ ↦ v + μ) := continuous_id.add continuous_const
    have hcomp := hind_real.comp (complexToRealPi ι).symm.continuous.measurable
      (hadd_m.comp (complexToRealPi ι).symm.continuous).measurable
    refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (complexToRealPi ι).symm_apply_apply (R p)
    · dsimp [Function.comp_def, Y₀, H₀, N₀]
      rw [(complexToRealPi ι).symm_apply_apply]
      abel
  have hReq : ∀ p : (ι → ℂ) × (ι → ℂ), (p.1 - μ) - T *ᵥ ((p.1 + p.2) - μ) = R p := by
    intro p
    have hy0 : (p.1 + p.2) - μ = H₀ p + N₀ p := by dsimp [H₀, N₀]; abel
    rw [hy0, Matrix.mulVec_add]
    dsimp [R, H₀, N₀]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  simp_rw [hReq]
  have hR_int : Integrable R Q :=
    integrable_pi_iff.mpr fun i ↦ (hR_mem2 i).integrable one_le_two
  ext i
  rw [eval_integral fun j ↦ ((hR_mem2 j).integrable one_le_two).integrableOn]
  let indB : (ι → ℂ) → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  have hm_Y : Measurable (fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hm_ind : Measurable indB := measurable_const.indicator hB
  rw [← integral_indicator (hm_Y hB)]
  have hind_eq : (fun p : (ι → ℂ) × (ι → ℂ) ↦
      ((fun q : (ι → ℂ) × (ι → ℂ) ↦ q.1 + q.2) ⁻¹' B).indicator (fun q ↦ R q i) p) =
      fun p ↦ indB (p.1 + p.2) * R p i := by
    ext p
    by_cases hp : p.1 + p.2 ∈ B <;> simp [indB, Set.indicator_of_mem, Set.indicator_of_notMem, hp]
  rw [hind_eq]
  have hprod := (hind_RY.symm.comp hm_ind (continuous_apply i).measurable)
    |>.integral_fun_mul_eq_mul_integral
      (hm_ind.comp hm_Y).aestronglyMeasurable (hR_mem2 i).aestronglyMeasurable
  change ∫ p, (indB ∘ (fun q : (ι → ℂ) × (ι → ℂ) ↦ q.1 + q.2)) p *
      ((fun r : ι → ℂ ↦ r i) ∘ R) p ∂Q = (0 : ι → ℂ) i
  rw [hprod, show ∫ p, ((fun r : ι → ℂ ↦ r i) ∘ R) p ∂Q = 0 from hmean_R i, mul_zero,
    Pi.zero_apply]

end Papers.arxiv_2307_05352

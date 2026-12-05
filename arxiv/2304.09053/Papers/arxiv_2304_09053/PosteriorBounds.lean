module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Wynne, "Bayes Hilbert Spaces for
   Posterior Approximation", arXiv:2304.09053, https://arxiv.org/abs/2304.09053. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09053.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Discrepancy Bounds for Bayes Hilbert Spaces

Formalization of Section 3 (`Posterior_Bounds.tex`) and the Section 3 proofs in the Appendix
(`Appendix.tex:4–94`) of George Wynne's *"Bayes Hilbert Spaces for Posterior Approximation"*
(`arXiv:2304.09053`), including `normP2`, `partitionCLR`, `posterior_bounds` (`thm:bounds`),
`logisticCLR_ae_le` (`exp:log_reg_B`), `partitionCLR_post_eq`, and
`inv_evidence_le_exp_of_logLikelihood_nonpos`. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09053

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators

/-! ### 1. L²-Moment Size `normP2` and Finite-Moment Bridges -/

section MomentSize

/-- The $L^2$-moment size $\lVert \mu \rVert_{\mathcal{P}^2} =$
$\inf_{\theta_0} (\int d_\Theta(\theta, \theta_0)^2\,d\mu)^{1/2}$. -/
def normP2 {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] (μ : Measure Θ) : ℝ :=
  ⨅ θ₀ : Θ, Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ)

private lemma normP2_def_aux {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    (μ : Measure Θ) : normP2 μ = ⨅ θ₀ : Θ, Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) := rfl

/-- Definitional formula for `normP2`. -/
theorem normP2_def {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] (μ : Measure Θ) :
    normP2 μ = ⨅ θ₀ : Θ, Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) := normP2_def_aux μ

/-- `normP2 μ` is always nonnegative. -/
theorem normP2_nonneg {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] (μ : Measure Θ) :
    0 ≤ normP2 μ := normP2_def μ ▸ Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Upper bound on `normP2 μ` at any chosen basepoint `θ₀`. -/
theorem normP2_le_sqrt_integral_dist_sq {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    (μ : Measure Θ) (θ₀ : Θ) : normP2 μ ≤ Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) :=
  normP2_def μ ▸ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ Real.sqrt_nonneg _⟩ θ₀

/-- Lower bound characterization of `normP2 μ` on nonempty spaces. -/
theorem le_normP2 {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] [Nonempty Θ]
    {μ : Measure Θ} {c : ℝ} (hc : ∀ θ₀ : Θ, c ≤ Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ)) :
    c ≤ normP2 μ := normP2_def μ ▸ le_ciInf hc

/-- A finite measure with finite second moment has finite first moment. -/
theorem hasFiniteMoment_one_of_two {Θ : Type*} [PseudoEMetricSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    TauCeti.HasFiniteMoment 1 μ :=
  let ⟨θ₀, hθ₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ2
  TauCeti.hasFiniteMoment_def.mpr ⟨θ₀, hθ₀.mono_exponent one_le_two⟩

/-- Finite `p`-moment transfers from `μ` to `ν ≪ μ` when `ν.rnDeriv μ` is a.e. bounded. -/
theorem hasFiniteMoment_of_rnDeriv_le {Θ : Type*} [PseudoEMetricSpace Θ] [MeasurableSpace Θ]
    {μ ν : Measure Θ} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ≥0∞} {C : ℝ}
    (hνμ : ν ≪ μ) (hrn : ν.rnDeriv μ ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal C)
    (hμ : TauCeti.HasFiniteMoment p μ) : TauCeti.HasFiniteMoment p ν := by
  have hle : ν ≤ ENNReal.ofReal C • μ := Measure.le_iff.mpr fun s hs ↦ by
    rw [← Measure.withDensity_rnDeriv_eq ν μ hνμ, withDensity_apply _ hs, smul_apply, smul_eq_mul,
      ← setLIntegral_const s (ENNReal.ofReal C)]
    exact setLIntegral_mono_ae' hs (hrn.mono fun _ h _ ↦ h)
  obtain ⟨θ₀, hθ₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ
  exact TauCeti.hasFiniteMoment_def.mpr
    ⟨θ₀, (hθ₀.smul_measure ENNReal.ofReal_ne_top).mono_measure hle⟩

/-- Cauchy–Schwarz bound between the first and second distance moments around `θ₀`. -/
theorem integral_dist_le_sqrt_integral_dist_sq {Θ : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (θ₀ : Θ) :
    ∫ θ, dist θ θ₀ ∂μ ≤ Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) := by
  have hdist : MemLp (fun θ ↦ dist θ θ₀) 2 μ := memLp_dist_iff_memLp_edist.mpr (hμ2.memLp
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hdist
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ dist_nonneg)]; exact Real.sqrt_le_sqrt hcs

end MomentSize

/-! ### 2. CLR Normalizing Constant `partitionCLR`, Radon–Nikodym Recovery, and Jensen Bounds -/

section PartitionCLR

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Normalizing constant $Z_\eta = \mathbb{E}_\mu[\exp(\Psi_\mu(\eta))]$
(Eqs. `eq:post_RN`–`eq:apprx_RN`). -/
def partitionCLR (μ : Measure Θ) [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) : ℝ :=
  ∫ θ, Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) ∂μ

private lemma partitionCLR_def_aux (μ : Measure Θ) [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) :
    partitionCLR μ η = ∫ θ, Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) ∂μ := rfl

/-- Definitional formula for `partitionCLR`. -/
theorem partitionCLR_def (μ : Measure Θ) [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) :
    partitionCLR μ η = ∫ θ, Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) ∂μ :=
  partitionCLR_def_aux μ η

/-- Nonnegativity of `partitionCLR`. -/
theorem partitionCLR_nonneg (μ : Measure Θ) [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) :
    0 ≤ partitionCLR μ η := integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Integrability of $\exp(\Psi_\mu(\eta))$ when `η` is represented by `η₀ : BayesMeasure μ`. -/
theorem integrable_exp_clr_of_rep {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ} [IsProbabilityMeasure η₀.toMeasure]
    (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear) :
    Integrable (fun θ ↦ Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) μ :=
  (clrEquiv_rnDeriv_eq_exp hrep).1

/-- Radon–Nikodym identity $\frac{d\eta_0}{d\mu} = Z_\eta^{-1} \exp(\Psi_\mu(\eta))$
(Eqs. `eq:post_RN`–`eq:apprx_RN`). -/
theorem clr_rnDeriv_eq {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ} [IsProbabilityMeasure η₀.toMeasure]
    (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear) :
    η₀.toMeasure.rnDeriv μ =ᵐ[μ] fun θ ↦ ENNReal.ofReal ((partitionCLR μ η)⁻¹ *
      Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) :=
  (clrEquiv_rnDeriv_eq_exp hrep).2

/-- Real-valued Radon–Nikodym identity
$(d\eta_0/d\mu)(\theta) = Z_\eta^{-1} \exp(\Psi_\mu(\eta)(\theta))$ $\mu$-a.e. -/
theorem clr_toReal_rnDeriv_eq {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ} [IsProbabilityMeasure η₀.toMeasure]
    (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear) :
    (fun θ ↦ (η₀.toMeasure.rnDeriv μ θ).toReal) =ᵐ[μ] fun θ ↦
      (partitionCLR μ η)⁻¹ * Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) := by
  filter_upwards [clr_rnDeriv_eq hrep] with θ hθ
  rw [hθ, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (partitionCLR_nonneg μ η))
    (Real.exp_pos _).le)]

/-- Integrability of $\exp(\Psi_\mu(\eta))$ when $\Psi_\mu(\eta) \le B$ $\mu$-a.e. -/
theorem integrable_exp_clr_of_ae_le {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ} {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    Integrable (fun θ ↦ Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) μ := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ))) (Real.exp B) ?_
  filter_upwards [hηB] with θ hθ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hθ

/-- Jensen lower bound $\mu(\Theta) \le Z_\eta$ for finite `μ` (`Posterior_Bounds.tex:46`). -/
theorem measureReal_univ_le_partitionCLR {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ}
    (hint : Integrable (fun θ ↦ Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) μ) :
    μ.real Set.univ ≤ partitionCLR μ η := by
  let g : Θ → ℝ := ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ)
  have hg_int : Integrable g μ := (Lp.memLp _).integrable one_le_two
  have hadd_val : ∫ θ, (g θ + 1) ∂μ = μ.real Set.univ := by
    rw [integral_add hg_int (integrable_const 1), (mem_meanZeroLp_iff ℝ μ).mp (clrEquiv μ η).2,
      zero_add, integral_const, smul_eq_mul, mul_one]
  rw [← hadd_val, partitionCLR_def]
  exact integral_mono (hg_int.add (integrable_const 1)) hint fun θ ↦ Real.add_one_le_exp (g θ)

/-- Jensen lower bound $1 \le Z_\eta$ for probability measure `μ` (`Appendix.tex:12`). -/
theorem one_le_partitionCLR {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η : BayesHilbertSpace μ}
    (hint : Integrable (fun θ ↦ Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) μ) :
    1 ≤ partitionCLR μ η :=
  (probReal_univ (μ := μ)) ▸ measureReal_univ_le_partitionCLR hint

/-- Jensen lower bound $1 \le Z_\eta$ when `η` is represented by a `BayesMeasure μ`. -/
theorem one_le_partitionCLR_of_rep {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ} [IsProbabilityMeasure η₀.toMeasure]
    (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear) : 1 ≤ partitionCLR μ η :=
  one_le_partitionCLR (integrable_exp_clr_of_rep hrep)

/-- Jensen lower bound $1 \le Z_\eta$ under $\Psi_\mu(\eta) \le B$ $\mu$-a.e. -/
theorem one_le_partitionCLR_of_ae_le {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η : BayesHilbertSpace μ} {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    1 ≤ partitionCLR μ η := one_le_partitionCLR (integrable_exp_clr_of_ae_le hηB)

/-- Upper bound $Z_\eta \le \mu(\Theta) e^B$ when $\Psi_\mu(\eta) \le B$ $\mu$-a.e. -/
theorem partitionCLR_le_mul_exp {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ} {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    partitionCLR μ η ≤ μ.real Set.univ * Real.exp B := by
  rw [partitionCLR_def, ← (integral_const (Real.exp B) (μ := μ)).trans (smul_eq_mul _ _)]
  exact integral_mono_ae (integrable_exp_clr_of_ae_le hηB) (integrable_const _)
    (hηB.mono fun _ h ↦ Real.exp_le_exp.mpr h)

/-- Upper bound $Z_\eta \le e^B$ for probability measure `μ` under $\Psi_\mu(\eta) \le B$. -/
theorem partitionCLR_le_exp {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η : BayesHilbertSpace μ} {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    partitionCLR μ η ≤ Real.exp B :=
  (partitionCLR_le_mul_exp hηB).trans_eq (by rw [probReal_univ, one_mul])

end PartitionCLR

/-! ### 3. Main Discrepancy Bounds (`thm:bounds`) -/

section Helpers

private lemma abs_exp_sub_exp_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := by
  have hle (a b : ℝ) : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (a - b)] : 1 - Real.exp (a - b) ≤ b - a)
      (Real.exp_pos b).le
    rwa [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel] at h2
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy]; exact hle x y
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]; exact hle y x

private lemma abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ (min x y)⁻¹ * |x - y| := by
  have hle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Real.log b - Real.log a ≤ a⁻¹ * (b - a) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le ha hab) ha)
    rw [Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne'] at hlog
    exact hlog.trans_eq (by field_simp [ha.ne'])
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_left hxy]; exact hle hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx), min_eq_right hyx]; exact hle hy hyx

private lemma norm_sub_sq_eq_integral_clr_sub_sq {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] (η ν : BayesHilbertSpace μ) :
    ‖η - ν‖ ^ 2 = ∫ θ, (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ -
      ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) ^ 2 ∂μ := by
  let f : Lp ℝ 2 μ := (clrEquiv μ η : meanZeroLp ℝ μ)
  let g : Lp ℝ 2 μ := (clrEquiv μ ν : meanZeroLp ℝ μ)
  rw [← (clrEquiv μ).norm_map (η - ν)]
  change ‖((clrEquiv μ (η - ν) : meanZeroLp ℝ μ) : Lp ℝ 2 μ)‖ ^ 2 = _
  rw [map_sub, Submodule.coe_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with θ hθ
  rw [hθ, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma integrable_abs_clr_sub {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (η ν : BayesHilbertSpace μ) :
    Integrable (fun θ ↦ |((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ -
      ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ|) μ :=
  (((Lp.memLp ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ)).integrable one_le_two).sub
    ((Lp.memLp ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ)).integrable one_le_two)).abs

private lemma integral_abs_clr_sub_le_norm {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] (η ν : BayesHilbertSpace μ) :
    ∫ θ, |((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ -
      ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ| ∂μ ≤ ‖η - ν‖ := by
  let f : Lp ℝ 2 μ := (clrEquiv μ η : meanZeroLp ℝ μ)
  let g : Lp ℝ 2 μ := (clrEquiv μ ν : meanZeroLp ℝ μ)
  have hmem : MemLp (fun θ ↦ |f θ - g θ|) 2 μ := ((Lp.memLp f).sub (Lp.memLp g)).abs
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hmem
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [← norm_sub_sq_eq_integral_clr_sub_sq] at hcs
  nlinarith [integral_nonneg (μ := μ) fun θ ↦ abs_nonneg (f θ - g θ), norm_nonneg (η - ν)]

private lemma abs_partitionCLR_sub_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {η ν : BayesHilbertSpace μ} {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B)
    (hνB : ∀ᵐ θ ∂μ, ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    |partitionCLR μ η - partitionCLR μ ν| ≤ Real.exp B * ‖η - ν‖ := by
  let f : Lp ℝ 2 μ := (clrEquiv μ η : meanZeroLp ℝ μ)
  let g : Lp ℝ 2 μ := (clrEquiv μ ν : meanZeroLp ℝ μ)
  have hf := integrable_exp_clr_of_ae_le hηB
  have hg := integrable_exp_clr_of_ae_le hνB
  rw [partitionCLR_def, partitionCLR_def, ← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hf.sub hg).abs
    ((integrable_abs_clr_sub η ν).const_mul (Real.exp B)) ?_).trans ?_)
  · filter_upwards [hηB, hνB] with θ h1 h2
    exact (abs_exp_sub_exp_le (f θ) (g θ)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (max_le h1 h2)) (abs_nonneg _))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_clr_sub_le_norm η ν) (Real.exp_pos B).le

private lemma clr_toReal_rnDeriv_le_exp {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    {B : ℝ} (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    ∀ᵐ θ ∂μ, (η₀.toMeasure.rnDeriv μ θ).toReal ≤ Real.exp B := by
  have hinv := inv_le_one_of_one_le₀ (one_le_partitionCLR_of_rep hrep)
  filter_upwards [clr_toReal_rnDeriv_eq hrep, hηB] with θ hθ hBθ
  rw [hθ]
  exact (mul_le_mul hinv (Real.exp_le_exp.mpr hBθ) (Real.exp_pos _).le zero_le_one).trans_eq
    (one_mul _)

private lemma clr_rnDeriv_le_ofReal_exp {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    {B : ℝ} (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    η₀.toMeasure.rnDeriv μ ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (Real.exp B) := by
  filter_upwards [clr_toReal_rnDeriv_le_exp hrep hηB, Measure.rnDeriv_lt_top η₀.toMeasure μ]
    with θ hle htop
  simpa only [ENNReal.ofReal_toReal htop.ne] using ENNReal.ofReal_le_ofReal hle

private lemma integrable_clr_sub_of_bhs {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {η : BayesHilbertSpace μ} (ν : BayesHilbertSpace μ)
    {η₀ : BayesMeasure μ} [IsProbabilityMeasure η₀.toMeasure]
    (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    Integrable (fun θ ↦ ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ -
      ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) η₀.toMeasure := by
  rw [← integrable_toReal_rnDeriv_mul_iff η₀.ac_base]
  refine ((integrable_abs_clr_sub η ν).const_mul (Real.exp B)).mono'
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ)).sub
        (Lp.aestronglyMeasurable ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ)))) ?_
  filter_upwards [clr_toReal_rnDeriv_le_exp hrep hηB] with θ hrn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hrn (abs_nonneg _)

end Helpers

section MainBounds

/-- **Hellinger squared bound (`thm:bounds`)**: for probability measures $\eta_0, \nu_0$
representing $\eta, \nu \in B^2(\mu)$ with $\Psi_\mu(\eta), \Psi_\mu(\nu) \le B$ $\mu$-a.e.,
$\frac{1}{2}\mathrm{hellingerSq}(\eta_0, \nu_0) \le$
$\frac{1}{4}(e^B + e^{2B})\lVert \eta - \nu \rVert_{B^2(\mu)}^2$. -/
theorem hellingerSq_le_of_bhs {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B)
    (hνB : ∀ᵐ θ ∂μ, ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    InformationTheory.hellingerSq η₀.toMeasure ν₀.toMeasure / 2 ≤
      (1 / 4) * (Real.exp B + Real.exp (2 * B)) * ‖η - ν‖ ^ 2 := by
  let f : Lp ℝ 2 μ := (clrEquiv μ η : meanZeroLp ℝ μ)
  let g : Lp ℝ 2 μ := (clrEquiv μ ν : meanZeroLp ℝ μ)
  let Zη := partitionCLR μ η
  let Zν := partitionCLR μ ν
  have hZη_ge := one_le_partitionCLR_of_rep hηrep
  have hZν_ge := one_le_partitionCLR_of_rep hνrep
  have hZη_pos := zero_lt_one.trans_le hZη_ge
  have hZν_pos := zero_lt_one.trans_le hZν_ge
  have hZη_inv_le : Zη⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZη_ge
  have hhell : InformationTheory.hellingerSq η₀.toMeasure ν₀.toMeasure =
      ∫ θ, (Real.sqrt Zη⁻¹ * Real.exp (f θ / 2) -
        Real.sqrt Zν⁻¹ * Real.exp (g θ / 2)) ^ 2 ∂μ := by
    rw [InformationTheory.hellingerSq_eq_integral_of_ac η₀.ac_base ν₀.ac_base]
    refine integral_congr_ae ?_
    filter_upwards [clr_toReal_rnDeriv_eq hηrep, clr_toReal_rnDeriv_eq hνrep] with θ h1 h2
    have hsq : ∀ t : ℝ, Real.sqrt (Real.exp t) = Real.exp (t / 2) := fun t ↦ by
      rw [← Real.sqrt_sq (Real.exp_pos (t / 2)).le, sq, ← Real.exp_add, add_halves]
    rw [h1, h2, Real.sqrt_mul (inv_nonneg.mpr hZη_pos.le),
      Real.sqrt_mul (inv_nonneg.mpr hZν_pos.le), hsq (f θ), hsq (g θ)]
  let I₁f : Θ → ℝ := fun θ ↦ (Real.sqrt Zη⁻¹ * Real.exp (f θ / 2) -
    Real.sqrt Zη⁻¹ * Real.exp (g θ / 2)) ^ 2
  let I₂f : Θ → ℝ := fun θ ↦ (Real.sqrt Zη⁻¹ * Real.exp (g θ / 2) -
    Real.sqrt Zν⁻¹ * Real.exp (g θ / 2)) ^ 2
  have hexp_half : ∀ (c : ℝ) (u : Lp ℝ 2 μ),
      AEStronglyMeasurable (fun θ ↦ c * Real.exp (u θ / 2)) μ := fun c u ↦
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)).const_mul c
  have hmaj : Integrable (fun θ ↦ (1 / 2 : ℝ) * Real.exp B * (f θ - g θ) ^ 2) μ := by
    refine ((Lp.memLp (f - g)).integrable_sq.congr ?_).const_mul _
    filter_upwards [Lp.coeFn_sub f g] with θ hθ; rw [hθ, Pi.sub_apply]
  have hI₁_ae : ∀ᵐ θ ∂μ, 2 * I₁f θ ≤ (1 / 2 : ℝ) * Real.exp B * (f θ - g θ) ^ 2 := by
    filter_upwards [hηB, hνB] with θ h1 h2
    have hd : |Real.exp (f θ / 2) - Real.exp (g θ / 2)| ≤
        Real.exp (B / 2) * (|f θ - g θ| / 2) := by
      refine (abs_exp_sub_exp_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (max_le (by linarith) (by linarith))) (by positivity)
    have hexpB : Real.exp (B / 2) ^ 2 = Real.exp B := by rw [sq, ← Real.exp_add, add_halves]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, mul_pow, div_pow, sq_abs, hexpB] at hpow
    have hfact : I₁f θ = Zη⁻¹ * (Real.exp (f θ / 2) - Real.exp (g θ / 2)) ^ 2 := by
      dsimp [I₁f]; rw [← mul_sub, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hZη_pos.le)]
    have hmul := mul_le_mul hZη_inv_le hpow (sq_nonneg _) zero_le_one
    rw [← hfact, one_mul] at hmul; linarith
  have hI₁_int : Integrable (fun θ ↦ 2 * I₁f θ) μ :=
    hmaj.mono' (((hexp_half _ f).sub (hexp_half _ g)).pow 2 |>.const_mul 2)
      (hI₁_ae.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))])
  have hI₂_eq : (fun θ ↦ 2 * I₂f θ) =
      fun θ ↦ (2 * (Real.sqrt Zη⁻¹ - Real.sqrt Zν⁻¹) ^ 2) * Real.exp (g θ) := by
    ext θ; dsimp [I₂f]
    rw [← sub_mul, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (g θ / 2) = g θ by ring]; ring
  have hI₂_int : Integrable (fun θ ↦ 2 * I₂f θ) μ :=
    hI₂_eq ▸ (integrable_exp_clr_of_rep hνrep).const_mul _
  have hsplit : InformationTheory.hellingerSq η₀.toMeasure ν₀.toMeasure ≤
      ∫ θ, 2 * I₁f θ ∂μ + ∫ θ, 2 * I₂f θ ∂μ := by
    have hpt : ∀ θ, (Real.sqrt Zη⁻¹ * Real.exp (f θ / 2) -
          Real.sqrt Zν⁻¹ * Real.exp (g θ / 2)) ^ 2 ≤ 2 * I₁f θ + 2 * I₂f θ := fun θ ↦ by
      dsimp [I₁f, I₂f]
      nlinarith [sq_nonneg (Real.sqrt Zη⁻¹ * Real.exp (f θ / 2) -
        2 * (Real.sqrt Zη⁻¹ * Real.exp (g θ / 2)) + Real.sqrt Zν⁻¹ * Real.exp (g θ / 2))]
    rw [hhell, ← integral_add hI₁_int hI₂_int]
    refine integral_mono ((hI₁_int.add hI₂_int).mono' (((hexp_half _ f).sub
      (hexp_half _ g)).pow 2) (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt θ)) (hI₁_int.add hI₂_int) hpt
  have hI₁_bd : ∫ θ, 2 * I₁f θ ∂μ ≤ (1 / 2) * Real.exp B * ‖η - ν‖ ^ 2 :=
    (integral_mono_ae hI₁_int hmaj hI₁_ae).trans_eq
      (by rw [integral_const_mul, ← norm_sub_sq_eq_integral_clr_sub_sq])
  have hI₂_bd : ∫ θ, 2 * I₂f θ ∂μ ≤ (1 / 2) * Real.exp (2 * B) * ‖η - ν‖ ^ 2 := by
    rw [hI₂_eq, integral_const_mul]
    change 2 * (Real.sqrt Zη⁻¹ - Real.sqrt Zν⁻¹) ^ 2 * Zν ≤ _
    have hsqrt_id : (Real.sqrt Zη⁻¹ - Real.sqrt Zν⁻¹) ^ 2 * Zν =
        Zη⁻¹ * (Real.sqrt Zν - Real.sqrt Zη) ^ 2 := by
      have hsη : Real.sqrt Zη ≠ 0 := (Real.sqrt_pos.mpr hZη_pos).ne'
      have hsν : Real.sqrt Zν ≠ 0 := (Real.sqrt_pos.mpr hZν_pos).ne'
      have h1 : ((Real.sqrt Zη)⁻¹ - (Real.sqrt Zν)⁻¹) * Real.sqrt Zν =
          (Real.sqrt Zν - Real.sqrt Zη) * (Real.sqrt Zη)⁻¹ := by
        rw [sub_mul, inv_mul_cancel₀ hsν, sub_mul, mul_inv_cancel₀ hsη]; ring
      calc (Real.sqrt Zη⁻¹ - Real.sqrt Zν⁻¹) ^ 2 * Zν
          = (((Real.sqrt Zη)⁻¹ - (Real.sqrt Zν)⁻¹) * Real.sqrt Zν) ^ 2 := by
            rw [Real.sqrt_inv, Real.sqrt_inv, mul_pow, Real.sq_sqrt hZν_pos.le]
        _ = ((Real.sqrt Zν - Real.sqrt Zη) * (Real.sqrt Zη)⁻¹) ^ 2 := by rw [h1]
        _ = Zη⁻¹ * (Real.sqrt Zν - Real.sqrt Zη) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hZη_pos.le, mul_comm]
    have hdiff_sqrt : 4 * (Real.sqrt Zν - Real.sqrt Zη) ^ 2 ≤ (Zν - Zη) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt Zν := by simpa using Real.sqrt_le_sqrt hZν_ge
      have h2 : (1 : ℝ) ≤ Real.sqrt Zη := by simpa using Real.sqrt_le_sqrt hZη_ge
      have hmul : (Real.sqrt Zν + Real.sqrt Zη) * (Real.sqrt Zν - Real.sqrt Zη) = Zν - Zη := by
        rw [← sq_sub_sq, Real.sq_sqrt hZν_pos.le, Real.sq_sqrt hZη_pos.le]
      rw [← hmul, mul_pow]
      have h4 : (4 : ℝ) ≤ (Real.sqrt Zν + Real.sqrt Zη) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have hZ_sq : (Zν - Zη) ^ 2 ≤ Real.exp (2 * B) * ‖η - ν‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_comm Zη Zν ▸ abs_partitionCLR_sub_le hηB hνB) 2
      simpa [sq_abs, mul_pow, ← Real.exp_nat_mul] using hpow
    nlinarith [mul_le_mul_of_nonneg_right hZη_inv_le
      (sq_nonneg (Real.sqrt Zν - Real.sqrt Zη))]
  linarith

/-- **Hellinger distance bound (`thm:bounds`)**:
$\frac{1}{\sqrt{2}} d_{\mathrm{H}}(\eta_0, \nu_0) \le
\frac{1}{2}(e^B + e^{2B})^{1/2}\lVert \eta - \nu \rVert_{B^2(\mu)}$. -/
theorem hellinger_le_of_bhs {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B)
    (hνB : ∀ᵐ θ ∂μ, ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    InformationTheory.hellingerDist η₀.toMeasure ν₀.toMeasure / Real.sqrt 2 ≤
      (1 / 2) * Real.sqrt (Real.exp B + Real.exp (2 * B)) * ‖η - ν‖ := by
  have hrt := Real.sqrt_le_sqrt (hellingerSq_le_of_bhs hηrep hνrep hηB hνB)
  rw [Real.sqrt_div (InformationTheory.hellingerSq_nonneg _ _),
    Real.sqrt_mul (mul_nonneg (by norm_num) (by positivity)), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at hrt
  rwa [InformationTheory.hellingerDist_def]

private lemma llr_bhs_ae_eq {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) :
    MeasureTheory.llr η₀.toMeasure ν₀.toMeasure =ᵐ[μ] fun θ ↦
      Real.log (partitionCLR μ ν) - Real.log (partitionCLR μ η) +
        (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ -
          ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) := by
  have hZη_pos := zero_lt_one.trans_le (one_le_partitionCLR_of_rep hηrep)
  have hZν_pos := zero_lt_one.trans_le (one_le_partitionCLR_of_rep hνrep)
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) (η₀.ac_base.trans ν₀.base_ac),
    clr_toReal_rnDeriv_eq hηrep, clr_toReal_rnDeriv_eq hνrep,
    Measure.rnDeriv_pos' ν₀.base_ac, Measure.rnDeriv_lt_top ν₀.toMeasure μ]
    with θ hchain hηd hνd hν0 hνt
  have hmul : (η₀.toMeasure.rnDeriv ν₀.toMeasure θ).toReal *
      (ν₀.toMeasure.rnDeriv μ θ).toReal = (η₀.toMeasure.rnDeriv μ θ).toReal := by
    rw [← ENNReal.toReal_mul, ← Pi.mul_apply, hchain]
  have hrn_eq : (η₀.toMeasure.rnDeriv ν₀.toMeasure θ).toReal =
      (partitionCLR μ ν / partitionCLR μ η) *
        Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ -
          ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) := by
    rw [eq_div_of_mul_eq (ENNReal.toReal_pos hν0.ne' hνt.ne).ne' hmul, hηd, hνd, Real.exp_sub]
    field_simp [hZη_pos.ne', hZν_pos.ne', (Real.exp_pos _).ne']
  rw [MeasureTheory.llr_def]; dsimp only
  rw [hrn_eq, Real.log_mul (div_pos hZν_pos hZη_pos).ne' (Real.exp_pos _).ne',
    Real.log_div hZν_pos.ne' hZη_pos.ne', Real.log_exp]

/-- Finiteness of `InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure` under `thm:bounds`. -/
theorem klDiv_ne_top_of_bhs {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure ≠ ⊤ :=
  InformationTheory.klDiv_ne_top (η₀.ac_base.trans ν₀.base_ac)
    (((integrable_const (Real.log (partitionCLR μ ν) - Real.log (partitionCLR μ η))).add
      (integrable_clr_sub_of_bhs ν hηrep hηB)).congr
      (Filter.EventuallyEq.symm (η₀.ac_base (llr_bhs_ae_eq hηrep hνrep))))

/-- **Kullback–Leibler divergence bound (`thm:bounds`)**:
$\mathrm{KL}(\eta_0 \| \nu_0) \le 2 e^B \lVert \eta - \nu \rVert_{B^2(\mu)}$. -/
theorem toReal_klDiv_le_of_bhs {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ]
    {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B)
    (hνB : ∀ᵐ θ ∂μ, ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    (InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure).toReal ≤
      2 * Real.exp B * ‖η - ν‖ := by
  have hZη_ge := one_le_partitionCLR_of_rep hηrep
  have hZν_ge := one_le_partitionCLR_of_rep hνrep
  let f : Lp ℝ 2 μ := (clrEquiv μ η : meanZeroLp ℝ μ)
  let g : Lp ℝ 2 μ := (clrEquiv μ ν : meanZeroLp ℝ μ)
  have hdiff_int_η := integrable_clr_sub_of_bhs ν hηrep hηB
  have hkl_eq : (InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure).toReal =
      (Real.log (partitionCLR μ ν) - Real.log (partitionCLR μ η)) +
        ∫ θ, (f θ - g θ) ∂η₀.toMeasure := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq (η₀.ac_base.trans ν₀.base_ac) (by simp),
      integral_congr_ae (η₀.ac_base (llr_bhs_ae_eq hηrep hνrep)),
      integral_add (integrable_const _) hdiff_int_η, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hI₁ : |Real.log (partitionCLR μ ν) - Real.log (partitionCLR μ η)| ≤ Real.exp B * ‖η - ν‖ :=
    (abs_log_sub_log_le (zero_lt_one.trans_le hZν_ge) (zero_lt_one.trans_le hZη_ge)).trans
      ((mul_le_mul (inv_le_one_of_one_le₀ (le_min hZν_ge hZη_ge))
        (abs_sub_comm (partitionCLR μ η) (partitionCLR μ ν) ▸ abs_partitionCLR_sub_le hηB hνB)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hI₂ : |∫ θ, (f θ - g θ) ∂η₀.toMeasure| ≤ Real.exp B * ‖η - ν‖ := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_toReal_rnDeriv_mul η₀.ac_base]
    refine (integral_mono_ae ((integrable_toReal_rnDeriv_mul_iff η₀.ac_base).mpr
        hdiff_int_η.abs) ((integrable_abs_clr_sub η ν).const_mul (Real.exp B)) ?_).trans ?_
    · exact (clr_toReal_rnDeriv_le_exp hηrep hηB).mono fun _ h ↦
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_clr_sub_le_norm η ν) (Real.exp_pos B).le
  rw [hkl_eq]; linarith [le_abs_self (Real.log (partitionCLR μ ν) - Real.log (partitionCLR μ η)),
    le_abs_self (∫ θ, (f θ - g θ) ∂η₀.toMeasure)]

/-- **$1$-Wasserstein bound (`thm:bounds`)**: on a Polish metric space with
$\mu \in \mathcal{P}^2(\Theta)$, $\mathrm{W}_1(\eta_0, \nu_0) \le$
$(e^B + e^{2B}) \lVert \mu \rVert_{\mathcal{P}^2} \lVert \eta - \nu \rVert_{B^2(\mu)}$. -/
theorem wassersteinEDist_one_le_of_bhs {Θ : Type*} [MetricSpace Θ] [CompleteSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B)
    (hνB : ∀ᵐ θ ∂μ, ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure ≤
      ENNReal.ofReal ((Real.exp B + Real.exp (2 * B)) * normP2 μ * ‖η - ν‖) := by
  let fCLR : Lp ℝ 2 μ := (clrEquiv μ η : meanZeroLp ℝ μ)
  let gCLR : Lp ℝ 2 μ := (clrEquiv μ ν : meanZeroLp ℝ μ)
  let Zη := partitionCLR μ η
  let Zν := partitionCLR μ ν
  have hZη_ge := one_le_partitionCLR_of_rep hηrep
  have hZν_ge := one_le_partitionCLR_of_rep hνrep
  have hZη_pos := zero_lt_one.trans_le hZη_ge
  have hZν_pos := zero_lt_one.trans_le hZν_ge
  have hμ1 := hasFiniteMoment_one_of_two hμ2
  have hη1 := hasFiniteMoment_of_rnDeriv_le η₀.ac_base (clr_rnDeriv_le_ofReal_exp hηrep hηB) hμ1
  have hν1 := hasFiniteMoment_of_rnDeriv_le ν₀.ac_base (clr_rnDeriv_le_ofReal_exp hνrep hνB) hμ1
  have hW_ne_top : TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hη1).mp hν1
  have hinv_diff : |Zη⁻¹ - Zν⁻¹| ≤ Real.exp B * ‖η - ν‖ := by
    have hsub : Zη⁻¹ - Zν⁻¹ = (Zν - Zη) / (Zη * Zν) := by
      rw [eq_div_iff (mul_pos hZη_pos hZν_pos).ne', sub_mul, ← mul_assoc,
        inv_mul_cancel₀ hZη_pos.ne', one_mul, mul_left_comm, inv_mul_cancel₀ hZν_pos.ne',
        mul_one]
    rw [hsub, abs_div, abs_of_pos (mul_pos hZη_pos hZν_pos),
      div_le_iff₀ (mul_pos hZη_pos hZν_pos)]
    exact (abs_sub_comm Zη Zν ▸ abs_partitionCLR_sub_le hηB hνB).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hZη_ge hZν_ge))
  have h_base : ∀ θ₀ : Θ, TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure ≤
      ENNReal.ofReal ((Real.exp B + Real.exp (2 * B)) *
        Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) * ‖η - ν‖) := fun θ₀ ↦ by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hη1 hν1 θ₀]
    refine iSup₂_le fun φ hφ ↦ iSup_le fun hφ0 ↦ ENNReal.ofReal_le_ofReal ?_
    have hdist_mem2 : MemLp (fun θ ↦ dist θ θ₀) 2 μ :=
      (memLp_dist_iff_memLp_edist).mpr (hμ2.memLp
        (continuous_edist.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    have hdiff_mem2 : MemLp (fun θ ↦ |fCLR θ - gCLR θ|) 2 μ :=
      ((Lp.memLp fCLR).sub (Lp.memLp gCLR)).abs
    have hη_rn : Integrable (fun θ ↦ (η₀.toMeasure.rnDeriv μ θ).toReal * φ θ) μ :=
      (integrable_toReal_rnDeriv_mul_iff η₀.ac_base).mpr (hη1.integrable_of_lipschitzWith hφ)
    have hν_rn : Integrable (fun θ ↦ (ν₀.toMeasure.rnDeriv μ θ).toReal * φ θ) μ :=
      (integrable_toReal_rnDeriv_mul_iff ν₀.ac_base).mpr (hν1.integrable_of_lipschitzWith hφ)
    have hmaj1 : Integrable (fun θ ↦ |Zη⁻¹ - Zν⁻¹| * (Real.exp B * dist θ θ₀)) μ :=
      ((hdist_mem2.integrable one_le_two).const_mul _).const_mul _
    have hmaj2 : Integrable (fun θ ↦ Real.exp B * (dist θ θ₀ * |fCLR θ - gCLR θ|)) μ :=
      (hdist_mem2.integrable_mul hdiff_mem2).const_mul (Real.exp B)
    have hcs_sqrt : ∫ θ, dist θ θ₀ * |fCLR θ - gCLR θ| ∂μ ≤
        Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) * ‖η - ν‖ := by
      have hcs := Real.sqrt_le_sqrt
        (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hdist_mem2 hdiff_mem2)
      simp only [sq_abs] at hcs
      rwa [← norm_sub_sq_eq_integral_clr_sub_sq,
        Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg dist_nonneg (abs_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        at hcs
    have hdiff_eq : ∫ θ, φ θ ∂η₀.toMeasure - ∫ θ, φ θ ∂ν₀.toMeasure = ∫ θ,
        ((η₀.toMeasure.rnDeriv μ θ).toReal - (ν₀.toMeasure.rnDeriv μ θ).toReal) * φ θ ∂μ := by
      rw [← integral_toReal_rnDeriv_mul η₀.ac_base, ← integral_toReal_rnDeriv_mul ν₀.ac_base,
        ← integral_sub hη_rn hν_rn]; simp_rw [sub_mul]
    have hpt_ae : ∀ᵐ θ ∂μ,
        |((η₀.toMeasure.rnDeriv μ θ).toReal - (ν₀.toMeasure.rnDeriv μ θ).toReal) * φ θ| ≤
          |Zη⁻¹ - Zν⁻¹| * (Real.exp B * dist θ θ₀) +
            Real.exp B * (dist θ θ₀ * |fCLR θ - gCLR θ|) := by
      filter_upwards [clr_toReal_rnDeriv_eq hηrep, clr_toReal_rnDeriv_eq hνrep, hηB, hνB]
        with θ h1 h2 hB1 hB2
      rw [h1, h2, abs_mul, show Zη⁻¹ * Real.exp (fCLR θ) - Zν⁻¹ * Real.exp (gCLR θ) =
        (Zη⁻¹ - Zν⁻¹) * Real.exp (fCLR θ) +
          Zν⁻¹ * (Real.exp (fCLR θ) - Real.exp (gCLR θ)) by ring]
      have hA : |(Zη⁻¹ - Zν⁻¹) * Real.exp (fCLR θ)| ≤ |Zη⁻¹ - Zν⁻¹| * Real.exp B := by
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]; gcongr
      have hB : |Zν⁻¹ * (Real.exp (fCLR θ) - Real.exp (gCLR θ))| ≤
          Real.exp B * |fCLR θ - gCLR θ| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hZν_pos.le)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hZν_ge)).trans
          ((abs_exp_sub_exp_le _ _).trans (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (max_le hB1 hB2)) (abs_nonneg _)))
      exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hA hB))
        (by simpa [Real.dist_eq, hφ0] using hφ.dist_le_mul θ θ₀)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hdiff_eq]; refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    refine (integral_mono_ae ((hη_rn.sub hν_rn).congr (Filter.Eventually.of_forall fun _ ↦ by
      rw [Pi.sub_apply, sub_mul])).abs (hmaj1.add hmaj2) hpt_ae).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hmaj1 hmaj2, integral_const_mul, integral_const_mul, integral_const_mul,
      two_mul, Real.exp_add]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_right hinv_diff (Real.exp_pos B).le)
      (integral_dist_le_sqrt_integral_dist_sq hμ2 θ₀) (integral_nonneg fun _ ↦ dist_nonneg)
      (by positivity), mul_le_mul_of_nonneg_left hcs_sqrt (Real.exp_pos B).le]
  have hW_real : ∀ θ₀ : Θ, (TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure).toReal ≤
      (Real.exp B + Real.exp (2 * B)) * Real.sqrt (∫ θ, dist θ θ₀ ^ 2 ∂μ) * ‖η - ν‖ := by
    intro θ₀; have h1 := h_base θ₀; rw [← ENNReal.ofReal_toReal hW_ne_top] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have : Nonempty Θ := μ.nonempty_of_neZero
  rw [← ENNReal.ofReal_toReal hW_ne_top]; refine ENNReal.ofReal_le_ofReal ?_
  rcases (norm_nonneg (η - ν)).eq_or_lt with h0 | hpos
  · simpa [← h0] using hW_real (Classical.arbitrary Θ)
  · have hcpos : 0 < (Real.exp B + Real.exp (2 * B)) * ‖η - ν‖ := mul_pos (by positivity) hpos
    exact ((div_le_iff₀ hcpos).mp (le_normP2 fun θ₀ ↦
      (div_le_iff₀ hcpos).mpr ((hW_real θ₀).trans_eq (by ring)))).trans_eq (by ring)

/-- **Theorem `thm:bounds`** (`Posterior_Bounds.tex:33–45`):
On a complete separable metric space $\Theta$ with $\mu \in \mathcal{P}^2(\Theta)$, if
probability measures $\eta_0, \nu_0$ represent $\eta, \nu \in B^2(\mu)$ and satisfy
$\Psi_\mu(\eta), \Psi_\mu(\nu) \le B$ $\mu$-a.e., then $\lVert \eta - \nu \rVert_{B^2(\mu)}$
upper bounds Hellinger distance, KL divergence, and $1$-Wasserstein distance. -/
theorem posterior_bounds {Θ : Type*} [MetricSpace Θ] [CompleteSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    {η ν : BayesHilbertSpace μ} {η₀ ν₀ : BayesMeasure μ}
    [IsProbabilityMeasure η₀.toMeasure] [IsProbabilityMeasure ν₀.toMeasure]
    (hηrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear)
    (hνrep : Quotient.mk (bayesSetoid μ) ν₀ = ν.toLinear) {B : ℝ}
    (hηB : ∀ᵐ θ ∂μ, ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B)
    (hνB : ∀ᵐ θ ∂μ, ((clrEquiv μ ν : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ B) :
    InformationTheory.hellingerDist η₀.toMeasure ν₀.toMeasure / Real.sqrt 2 ≤
        (1 / 2) * Real.sqrt (Real.exp B + Real.exp (2 * B)) * ‖η - ν‖ ∧
      InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure ≠ ⊤ ∧
      (InformationTheory.klDiv η₀.toMeasure ν₀.toMeasure).toReal ≤ 2 * Real.exp B * ‖η - ν‖ ∧
      TauCeti.wassersteinEDist 1 η₀.toMeasure ν₀.toMeasure ≤
        ENNReal.ofReal ((Real.exp B + Real.exp (2 * B)) * normP2 μ * ‖η - ν‖) :=
  ⟨hellinger_le_of_bhs hηrep hνrep hηB hνB, klDiv_ne_top_of_bhs hηrep hνrep hηB,
    toReal_klDiv_le_of_bhs hηrep hνrep hηB hνB,
    wassersteinEDist_one_le_of_bhs hμ2 hηrep hνrep hηB hνB⟩

end MainBounds

/-! ### 4. Logistic Regression CLR Bound (`exp:log_reg_B`) and Evidence Comparison -/

section ExamplesAndEvidence

/-- Standard multivariate Gaussian prior $\pi_0 = \mathcal{N}(0, I_d)$ has finite 2nd moment. -/
theorem hasFiniteMoment_two_logisticPrior (d : ℕ) :
    TauCeti.HasFiniteMoment 2 (logisticPrior d) :=
  TauCeti.hasFiniteMoment_def.mpr ⟨0, by
    rw [← memLp_dist_iff_memLp_edist]
    exact (ProbabilityTheory.IsGaussian.memLp_two_id (μ := logisticPrior d)).norm.ae_eq
      (Filter.Eventually.of_forall fun θ ↦ by simp [dist_zero_right])⟩

/-- **Example `exp:log_reg_B`** (`Posterior_Bounds.tex:51–57`):
For Bayesian logistic regression under $\pi_0 = \mathcal{N}(0, I_d)$, since
$l_{(u_n, y_n)}(\theta) \le 1$, the CLR transform satisfies
$\Psi_{\pi_0}(\pi)(\theta) \le -\sum_{n=1}^N \mathbb{E}_{\pi_0}[\log l_{x_n}]$ $\pi_0$-a.e. -/
theorem logisticCLR_ae_le {d N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Bool) :
    ∀ᵐ θ ∂(logisticPrior d),
      ((clrEquiv (logisticPrior d) (postBHS 0
          (fun θ (p : EuclideanSpace ℝ (Fin d) × Bool) ↦ logisticLikelihood θ p.1 p.2)
          (fun n ↦ (u n, y n))
          (fun n ↦ (continuous_logisticLikelihood (u n) (y n)).aemeasurable)
          (fun n ↦ Filter.Eventually.of_forall fun θ ↦ logisticLikelihood_pos θ (u n) (y n))
          (fun n ↦ memLp_log_logisticLikelihood_stdGaussian (u n) (y n))) :
        meanZeroLp ℝ (logisticPrior d)) : Lp ℝ 2 (logisticPrior d)) θ ≤
        - ∑ n : Fin N, ∫ t, Real.log (logisticLikelihood t (u n) (y n)) ∂(logisticPrior d) := by
  let μ := logisticPrior d
  let l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Bool → ℝ :=
    fun θ p ↦ logisticLikelihood θ p.1 p.2
  let x : Fin N → EuclideanSpace ℝ (Fin d) × Bool := fun n ↦ (u n, y n)
  have hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ :=
    fun n ↦ (continuous_logisticLikelihood (u n) (y n)).aemeasurable
  have hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n) :=
    fun n ↦ Filter.Eventually.of_forall fun θ ↦ logisticLikelihood_pos θ (u n) (y n)
  have hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ :=
    fun n ↦ memLp_log_logisticLikelihood_stdGaussian (u n) (y n)
  have havg : ⨍ t, logLikelihood l x t ∂μ =
      ∑ n : Fin N, ∫ t, Real.log (logisticLikelihood t (u n) (y n)) ∂μ := by
    rw [average_eq_integral]
    exact integral_finsetSum Finset.univ fun n _ ↦ (hlL2 n).integrable one_le_two
  filter_upwards [clrEquiv_postBHS_self_ae l x hlm hlpos hlL2] with θ hθ
  change ((clrEquiv μ (postBHS 0 l x hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ ≤ _
  dsimp only [μ, l, x] at hθ havg ⊢
  rw [hθ, havg, logLikelihood_def]
  linarith [Finset.sum_nonpos fun n (_ : n ∈ Finset.univ) ↦
    log_logisticLikelihood_nonpos θ (u n) (y n)]

/-- Relationship between $Z_\pi$ and evidence $Z = \mathbb{E}_{\pi_0}[L]$
(`Posterior_Bounds.tex:61–70`): $Z_\pi = \exp(-\mathbb{E}_{\pi_0}[\mathcal{L}]) \cdot Z$. -/
theorem partitionCLR_post_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) π₀)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 π₀) :
    partitionCLR π₀ (postBHS 0 l x hlm hlpos hlL2) =
      Real.exp (- ∫ t, logLikelihood l x t ∂π₀) * evidence π₀ l x := by
  have hcongr : (fun θ ↦ Real.exp (((clrEquiv π₀ (postBHS 0 l x hlm hlpos hlL2) :
        meanZeroLp ℝ π₀) : Lp ℝ 2 π₀) θ)) =ᵐ[π₀]
      fun θ ↦ Real.exp (- ∫ t, logLikelihood l x t ∂π₀) * fullLikelihood l x θ := by
    filter_upwards [clrEquiv_postBHS_self_ae l x hlm hlpos hlL2,
      ae_all_iff.mpr hlpos] with θ hθ hlθ
    rw [hθ, average_eq_integral, sub_eq_add_neg, add_comm, Real.exp_add,
      ← log_fullLikelihood_eq hlθ, Real.exp_log (fullLikelihood_pos hlθ)]
  rw [partitionCLR_def, integral_congr_ae hcongr, integral_const_mul, evidence_def]

/-- Jensen lower-inverse bound on evidence $Z = \mathbb{E}_{\pi_0}[L]$:
$Z^{-1} \le \exp(-\mathbb{E}_{\pi_0}[\mathcal{L}])$ (`Posterior_Bounds.tex:72`). -/
theorem inv_evidence_le_exp_neg_integral {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀)
    (hlog_int : Integrable (logLikelihood l x) π₀) :
    (evidence π₀ l x)⁻¹ ≤ Real.exp (- ∫ θ, logLikelihood l x θ ∂π₀) := by
  have hexp_int : Integrable (fun θ ↦ Real.exp (logLikelihood l x θ)) π₀ := hLint.congr (by
    filter_upwards [ae_all_iff.mpr hlpos] with θ hθ
    rw [← log_fullLikelihood_eq hθ, Real.exp_log (fullLikelihood_pos hθ)])
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hlog_int hexp_int
  rw [← evidence_eq_integral_exp_logLikelihood hlpos] at hjensen
  exact (Real.exp_neg _).symm ▸ inv_anti₀ (Real.exp_pos _) hjensen

/-- **Evidence inverse bound under nonpositive log-likelihood** (`Posterior_Bounds.tex:72`):
when $\mathcal{L} \le 0$ $\pi_0$-a.e. and $-\mathbb{E}_{\pi_0}[\mathcal{L}] \le B$, Jensen's
inequality yields $Z^{-1} \le \exp(-\mathbb{E}_{\pi_0}[\mathcal{L}]) \le \exp B$. -/
theorem inv_evidence_le_exp_of_logLikelihood_nonpos {Θ 𝒳 : Type*} [MeasurableSpace Θ] {N : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳} {B : ℝ}
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hlog_int : Integrable (logLikelihood l x) π₀)
    (hlog_nonpos : ∀ᵐ θ ∂π₀, logLikelihood l x θ ≤ 0)
    (hB : - ∫ θ, logLikelihood l x θ ∂π₀ ≤ B) :
    (evidence π₀ l x)⁻¹ ≤ Real.exp (- ∫ θ, logLikelihood l x θ ∂π₀) ∧
      Real.exp (- ∫ θ, logLikelihood l x θ ∂π₀) ≤ Real.exp B := by
  have hLint : Integrable (fullLikelihood l x) π₀ :=
    Integrable.of_bound ((Real.continuous_exp.comp_aestronglyMeasurable
      hlog_int.aestronglyMeasurable).congr ((ae_all_iff.mpr hlpos).mono fun θ hθ ↦ by
        dsimp only; rw [← log_fullLikelihood_eq hθ, Real.exp_log (fullLikelihood_pos hθ)])) 1
      (((ae_all_iff.mpr hlpos).and hlog_nonpos).mono fun θ ⟨hθ, hle⟩ ↦ by
        rw [Real.norm_of_nonneg (fullLikelihood_pos hθ).le,
          ← Real.exp_log (fullLikelihood_pos hθ), log_fullLikelihood_eq hθ]
        exact Real.exp_le_one_iff.mpr hle)
  exact ⟨inv_evidence_le_exp_neg_integral hlpos hLint hlog_int, Real.exp_le_exp.mpr hB⟩

end ExamplesAndEvidence

end Papers.arxiv_2304_09053

end

end

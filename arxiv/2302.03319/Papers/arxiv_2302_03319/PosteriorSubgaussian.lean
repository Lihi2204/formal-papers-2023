module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v1), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Convex.LogConcave
import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Sub-Gaussianity of 1-Strongly Log-Concave Posteriors for Informed Thompson Sampling

Formalizes the Prékopa–Leindler sub-Gaussianity argument for $1$-strongly log-concave posterior
distributions and applies it to the marginalized informed Thompson sampling (iTS) posterior of
Botao Hao, Rahul Jain, Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging
Demonstrations to Improve Online Learning: Quality Matters"* (`arXiv:2302.03319v1`).

## Main declarations

- `Papers.«arxiv-2302.03319».hasSubgaussianMGF_inner_of_stronglyLogConcave`: every probability
  measure on $\mathbb{R}^K$ of density $\exp(-\|\theta\|^2/2) h(\theta)$ with log-concave $h$
  is $1$-sub-Gaussian along every vector $u$ with $\|u\| \le 1$.
- `Papers.«arxiv-2302.03319».hasSubgaussianMGF_coord_of_stronglyLogConcave`: specialization to
  coordinate projections $\theta \mapsto \theta_k - \mathbb{E}[\theta_k]$.
- `Papers.«arxiv-2302.03319».itsPosteriorLikelihoodFactor`: unnormalized marginalized likelihood
  factor combining the Gaussian latent-knowledge convolution of the softmax demonstration actions
  with offline and online Gaussian reward likelihoods.
- `Papers.«arxiv-2302.03319».measurable_itsPosteriorLikelihoodFactor`,
  `Papers.«arxiv-2302.03319».logConcave_itsPosteriorLikelihoodFactor`,
  `Papers.«arxiv-2302.03319».itsPosteriorLikelihoodFactor_le_const`,
  `Papers.«arxiv-2302.03319».itsPosterior_norm_pos_ne_top`: measurability, log-concavity via
  Prékopa–Leindler marginalization, uniform boundedness, and strict positivity and finiteness of
  the normalizing constant.
- `Papers.«arxiv-2302.03319».itsPosteriorMeasure`,
  `Papers.«arxiv-2302.03319».isProbabilityMeasure_itsPosteriorMeasure`,
  `Papers.«arxiv-2302.03319».hasSubgaussianMGF_itsPosteriorMeasure_inner`,
  `Papers.«arxiv-2302.03319».hasSubgaussianMGF_itsPosteriorMeasure_coord`: normalized iTS
  posterior probability measure and $1$-sub-Gaussianity along unit directions and coordinates.
- `Papers.«arxiv-2302.03319».hasSubgaussianMGF_add_gaussianReal_of_indepFun` and
  `Papers.«arxiv-2302.03319».hasSubgaussianMGF_itsPosterior_reward`: variance-proxy-$2$
  sub-Gaussianity of posterior rewards $R = \theta_a + \eta$ for independent
  $\eta \sim \mathcal{N}(0, 1)$.

## Source correspondence

- `algorithm.tex` (Section 3, Eq. `eqn:posterior_update`) and `setting.tex` (Section 2,
  Eq. `eq:softmaxactions`), providing the sub-Gaussian posterior reward bound needed in Section 4.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory

section StronglyLogConcaveSubgaussian

private lemma inner_midpoint_quad_le {K : ℕ} {u x y : EuclideanSpace ℝ (Fin K)}
    (hu : ‖u‖ ≤ 1) (a b : ℝ) :
    let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    let c := (a + b) / 2
    (a * inner ℝ u x - ‖x‖ ^ 2 / 2 + (b * inner ℝ u y - ‖y‖ ^ 2 / 2)) / 2 ≤
      (a - b) ^ 2 / 8 + c * inner ℝ u z - ‖z‖ ^ 2 / 2 := by
  intro z c
  have hnorm_sum :
      ‖z‖ ^ 2 + ‖x - y‖ ^ 2 / 4 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    have hadd := norm_add_sq_real x y
    have hsub := norm_sub_sq_real x y
    have hz : ‖z‖ ^ 2 = (1 / 4 : ℝ) * ‖x + y‖ ^ 2 := by
      have hz_eq : z = (1 / 2 : ℝ) • (x + y) := by simp [z, smul_add]
      rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow]
      norm_num
    linarith
  have hinner_z : inner ℝ u z = (inner ℝ u x + inner ℝ u y) / 2 := by
    simp only [z, inner_add_right, inner_smul_right]
    ring
  have hinner_diff : inner ℝ u (x - y) = inner ℝ u x - inner ℝ u y :=
    inner_sub_right u x y
  have hcs : |inner ℝ u (x - y)| ≤ ‖x - y‖ := by
    calc |inner ℝ u (x - y)|
        ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  have hprod : (a - b) * inner ℝ u (x - y) ≤ |a - b| * ‖x - y‖ := by
    calc (a - b) * inner ℝ u (x - y)
        ≤ |(a - b) * inner ℝ u (x - y)| := le_abs_self _
      _ = |a - b| * |inner ℝ u (x - y)| := abs_mul _ _
      _ ≤ |a - b| * ‖x - y‖ := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  have hsq : 2 * (|a - b| * ‖x - y‖) ≤ (a - b) ^ 2 + ‖x - y‖ ^ 2 := by
    have h0 : 0 ≤ (|a - b| - ‖x - y‖) ^ 2 := sq_nonneg _
    rw [← sq_abs (a - b)]
    linarith
  have hlin : (a * inner ℝ u x + b * inner ℝ u y) / 2 - c * inner ℝ u z =
      (a - b) * inner ℝ u (x - y) / 4 := by
    rw [hinner_z, hinner_diff]
    dsimp only [c]
    ring
  linarith

private lemma lintegral_exp_mul_inner_midpoint_le {K : ℕ}
    {h : EuclideanSpace ℝ (Fin K) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_lc : TauCeti.LogConcave h) (u : EuclideanSpace ℝ (Fin K)) (hu : ‖u‖ ≤ 1)
    (a b : ℝ) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)
    (∫⁻ θ, ENNReal.ofReal (Real.exp (a * inner ℝ u θ)) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ θ, ENNReal.ofReal (Real.exp (b * inner ℝ u θ)) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp ((a - b) ^ 2 / 8)) *
        ∫⁻ θ, ENNReal.ofReal (Real.exp ((a + b) / 2 * inner ℝ u θ)) ∂μ := by
  intro μ
  let c := (a + b) / 2
  let f : EuclideanSpace ℝ (Fin K) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (a * inner ℝ u x - ‖x‖ ^ 2 / 2)) * h x
  let g : EuclideanSpace ℝ (Fin K) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (Real.exp (b * inner ℝ u y - ‖y‖ ^ 2 / 2)) * h y
  let H : EuclideanSpace ℝ (Fin K) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (Real.exp ((a - b) ^ 2 / 8 + c * inner ℝ u z - ‖z‖ ^ 2 / 2)) * h z
  have hinner_meas : Measurable (fun x : EuclideanSpace ℝ (Fin K) ↦ inner ℝ u x) :=
    (continuous_const.inner continuous_id).measurable
  have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 2 / 2) :=
    ((continuous_norm.pow 2).div_const 2).measurable
  have hf_meas : Measurable f :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul hinner_meas).sub hnorm_meas))).mul hh_meas
  have hg_meas : Measurable g :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul hinner_meas).sub hnorm_meas))).mul hh_meas
  have hH_meas : Measurable H :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul hinner_meas)).sub hnorm_meas))).mul hh_meas
  have hpt : ∀ x y,
      (f x).rpow (1 - (1 / 2 : ℝ)) * (g y).rpow (1 / 2 : ℝ) ≤
        H ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) := by
    intro x y
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hrpow_f :
        (f x).rpow (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.exp ((a * inner ℝ u x - ‖x‖ ^ 2 / 2) * (1 / 2))) *
            (h x) ^ (1 / 2 : ℝ) := by
      simp only [f, ENNReal.rpow_eq_pow]
      rw [ENNReal.mul_rpow_of_nonneg _ _ h12,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h12, ← Real.exp_mul]
    have hrpow_g :
        (g y).rpow (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.exp ((b * inner ℝ u y - ‖y‖ ^ 2 / 2) * (1 / 2))) *
            (h y) ^ (1 / 2 : ℝ) := by
      simp only [g, ENNReal.rpow_eq_pow]
      rw [ENNReal.mul_rpow_of_nonneg _ _ h12,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le h12, ← Real.exp_mul]
    rw [hrpow_f, hrpow_g]
    have hprod_eq :
        ENNReal.ofReal (Real.exp ((a * inner ℝ u x - ‖x‖ ^ 2 / 2) * (1 / 2))) *
            (h x) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (Real.exp ((b * inner ℝ u y - ‖y‖ ^ 2 / 2) * (1 / 2))) *
            (h y) ^ (1 / 2 : ℝ)) =
        ENNReal.ofReal (Real.exp
            ((a * inner ℝ u x - ‖x‖ ^ 2 / 2 + (b * inner ℝ u y - ‖y‖ ^ 2 / 2)) / 2)) *
          ((h x) ^ (1 / 2 : ℝ) * (h y) ^ (1 / 2 : ℝ)) := by
      rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      ring
    rw [hprod_eq]
    refine mul_le_mul' ?_ (hh_lc.rpow_mul_rpow_le h12 h12 (by norm_num))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (inner_midpoint_quad_le hu a b))
  have hPL_prop := TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin K))
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [Measure.hasPrekopaLeindler_def] at hPL_prop
  have hPL := hPL_prop hf_meas hg_meas hH_meas hpt
  have hw_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.pow 2).neg).div_const 2).measurable)).mul hh_meas
  have h_eq (r : ℝ) :
      ∫⁻ θ, ENNReal.ofReal (Real.exp (r * inner ℝ u θ)) ∂μ =
        ∫⁻ θ, ENNReal.ofReal (Real.exp (r * inner ℝ u θ - ‖θ‖ ^ 2 / 2)) * h θ ∂volume := by
    have hmeas_exp : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (r * inner ℝ u θ))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hinner_meas))
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hmeas_exp]
    refine lintegral_congr fun θ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring_nf
  have hH_eq :
      ∫⁻ z, H z ∂volume =
        ENNReal.ofReal (Real.exp ((a - b) ^ 2 / 8)) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (c * inner ℝ u z)) ∂μ := by
    have hmeas_cz : Measurable (fun z : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (c * inner ℝ u z - ‖z‖ ^ 2 / 2)) * h z) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul hinner_meas).sub hnorm_meas))).mul hh_meas
    rw [h_eq c, ← lintegral_const_mul _ hmeas_cz]
    refine lintegral_congr fun z ↦ ?_
    simp only [H]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring_nf
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hPL
  dsimp only [f, g] at hPL
  rw [← h_eq a, ← h_eq b] at hPL
  simpa only [ENNReal.rpow_eq_pow, c] using hPL.trans_eq hH_eq

private lemma lintegral_exp_mul_inner_ne_top {K : ℕ}
    {h : EuclideanSpace ℝ (Fin K) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_lc : TauCeti.LogConcave h)
    (hprob : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)))
    (u : EuclideanSpace ℝ (Fin K)) (hu : ‖u‖ ≤ 1) (t : ℝ) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)
    ∫⁻ θ, ENNReal.ofReal (Real.exp (t * inner ℝ u θ)) ∂μ ≠ ⊤ := by
  intro μ
  have : IsProbabilityMeasure μ := hprob
  let Z : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ θ, ENNReal.ofReal (Real.exp (s * inner ℝ u θ)) ∂μ
  have hmid := lintegral_exp_mul_inner_midpoint_le hh_meas hh_lc u hu t (-t)
  have hZ0 : Z 0 = 1 := by
    simp [Z, measure_univ]
  have harg0 : (t + -t) / 2 = 0 := by ring
  have harg2 : (t - -t) ^ 2 / 8 = t ^ 2 / 2 := by ring
  have hbound : Z t ^ (1 / 2 : ℝ) * Z (-t) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
    have h1 : Z t ^ (1 / 2 : ℝ) * Z (-t) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.exp ((t - -t) ^ 2 / 8)) * Z ((t + -t) / 2) := hmid
    rw [harg0, harg2, hZ0, mul_one] at h1
    exact h1
  have hinner_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦ inner ℝ u θ) :=
    (continuous_const.inner continuous_id).measurable
  have hZneg_pos : 0 < Z (-t) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hmeas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-t * inner ℝ u θ))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hinner_meas))
    have hae := (lintegral_eq_zero_iff hmeas).mp hzero
    change ∀ᵐ θ ∂μ, ENNReal.ofReal (Real.exp (-t * inner ℝ u θ)) = 0 at hae
    rw [MeasureTheory.ae_iff] at hae
    have huniv : {θ : EuclideanSpace ℝ (Fin K) |
        ¬ENNReal.ofReal (Real.exp (-t * inner ℝ u θ)) = 0} = Set.univ := by
      ext θ
      simp [Real.exp_pos]
    rw [huniv, measure_univ] at hae
    exact one_ne_zero hae
  have hZneg_rpow_pos : Z (-t) ^ (1 / 2 : ℝ) ≠ 0 := by
    intro h0
    rcases (ENNReal.rpow_eq_zero_iff).mp h0 with ⟨hZ0', _⟩ | ⟨_, hneg⟩
    · exact hZneg_pos.ne' hZ0'
    · linarith
  intro htop
  change Z t = ⊤ at htop
  have hrpow_top : Z t ^ (1 / 2 : ℝ) = ⊤ := by
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
  rw [hrpow_top, ENNReal.top_mul hZneg_rpow_pos] at hbound
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)

/-- Every $1$-strongly log-concave probability measure on `EuclideanSpace ℝ (Fin K)` of the form
$\mu(d\theta) = \exp(-\|\theta\|^2 / 2) h(\theta) \, d\theta$ with $h$ measurable and log-concave
has $1$-sub-Gaussian moment-generating function along any vector $u$ with $\|u\| \le 1$. -/
theorem hasSubgaussianMGF_inner_of_stronglyLogConcave {K : ℕ}
    {h : EuclideanSpace ℝ (Fin K) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_lc : TauCeti.LogConcave h)
    (hprob : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)))
    (u : EuclideanSpace ℝ (Fin K)) (hu : ‖u‖ ≤ 1) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)
    HasSubgaussianMGF (fun θ ↦ inner ℝ u θ - ∫ x, inner ℝ u x ∂μ) 1 μ := by
  intro μ
  have : IsProbabilityMeasure μ := hprob
  let X : EuclideanSpace ℝ (Fin K) → ℝ := fun θ ↦ inner ℝ u θ
  have hX_cont : Continuous X := continuous_const.inner continuous_id
  have hint : ∀ t : ℝ, Integrable (fun θ ↦ Real.exp (t * X θ)) μ := fun t ↦ by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul hX_cont)).aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ θ, ‖Real.exp (t * X θ)‖ₑ ∂μ =
        ∫⁻ θ, ENNReal.ofReal (Real.exp (t * inner ℝ u θ)) ∂μ := by
      refine lintegral_congr fun θ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
    rw [HasFiniteIntegral, hfin]
    exact lt_top_iff_ne_top.mpr (lintegral_exp_mul_inner_ne_top hh_meas hh_lc hprob u hu t)
  have hmgf_eq : ∀ t : ℝ,
      ENNReal.ofReal (mgf X μ t) =
        ∫⁻ θ, ENNReal.ofReal (Real.exp (t * inner ℝ u θ)) ∂μ := fun t ↦ by
    rw [mgf, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)
      (hint t).aestronglyMeasurable]
    exact ENNReal.ofReal_toReal (lintegral_exp_mul_inner_ne_top hh_meas hh_lc hprob u hu t)
  have hcgf_mid : ∀ a b : ℝ,
      (cgf X μ a + cgf X μ b) / 2 ≤ cgf X μ ((a + b) / 2) + (a - b) ^ 2 / 8 := by
    intro a b
    have hPL := lintegral_exp_mul_inner_midpoint_le hh_meas hh_lc u hu a b
    change (∫⁻ θ, ENNReal.ofReal (Real.exp (a * inner ℝ u θ)) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ θ, ENNReal.ofReal (Real.exp (b * inner ℝ u θ)) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp ((a - b) ^ 2 / 8)) *
        ∫⁻ θ, ENNReal.ofReal (Real.exp ((a + b) / 2 * inner ℝ u θ)) ∂μ at hPL
    rw [← hmgf_eq a, ← hmgf_eq b, ← hmgf_eq ((a + b) / 2)] at hPL
    have ha_pos : 0 < mgf X μ a := mgf_pos (hint a)
    have hb_pos : 0 < mgf X μ b := mgf_pos (hint b)
    have hc_pos : 0 < mgf X μ ((a + b) / 2) := mgf_pos (hint ((a + b) / 2))
    rw [ENNReal.ofReal_rpow_of_nonneg ha_pos.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hb_pos.le (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hc_pos.le)] at hPL
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)) hPL
    rw [Real.log_mul (Real.rpow_pos_of_pos ha_pos _).ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.log_rpow ha_pos, Real.log_rpow hb_pos,
      Real.log_mul (Real.exp_pos _).ne' hc_pos.ne', Real.log_exp] at hlog
    change (1 / 2 * cgf X μ a + 1 / 2 * cgf X μ b ≤
      (a - b) ^ 2 / 8 + cgf X μ ((a + b) / 2)) at hlog
    linarith
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - cgf X μ t
  have hint_univ : integrableExpSet X μ = Set.univ := by
    ext t
    exact iff_of_true (hint t) trivial
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [hint_univ, interior_univ]
    trivial
  have hφ_cont : Continuous φ := by
    refine (by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2 / 2)).sub ?_
    exact continuous_iff_continuousAt.mpr fun t ↦
      (analyticAt_cgf (by rw [hint_univ, interior_univ]; trivial)).continuousAt
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine TauCeti.convexOn_of_midpoint convex_univ hφ_cont.continuousOn.upperSemicontinuousOn
      fun a _ b _ ↦ ?_
    have hmid_eq : midpoint ℝ a b = (a + b) / 2 := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
      ring
    rw [hmid_eq]
    have hmid := hcgf_mid a b
    dsimp only [φ]
    have hsq : ((a + b) / 2) ^ 2 / 2 = (a ^ 2 / 2 + b ^ 2 / 2) / 2 - (a - b) ^ 2 / 8 := by ring
    linarith
  have hderiv_cgf : HasDerivAt (cgf X μ) (∫ x, X x ∂μ) 0 := by
    have hd := (analyticAt_cgf h0_mem).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0_mem, Measure.real_def, measure_univ, ENNReal.toReal_one,
      div_one] at hd
  have hderiv_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
  have hderiv_φ : HasDerivAt φ (- ∫ x, X x ∂μ) 0 := by
    have hsub := hderiv_sq.fun_sub hderiv_cgf
    simpa only [zero_sub] using hsub
  have hφ0 : φ 0 = 0 := by
    simp [φ, cgf_zero]
  have hcgf_bound : ∀ t : ℝ, cgf X μ t - t * (∫ x, X x ∂μ) ≤ t ^ 2 / 2 := by
    intro t
    set m := ∫ x, X x ∂μ
    have hge : -(t * m) ≤ φ t := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hsl := hφ_conv.slope_le_of_hasDerivAt trivial trivial ht hderiv_φ
        rw [slope_def_field, hφ0, zero_sub, zero_sub, neg_div_neg_eq] at hsl
        have hmul := mul_le_mul_of_nonpos_right hsl ht.le
        rw [div_mul_cancel₀ _ ht.ne] at hmul
        linarith
      · simp [hφ0]
      · have hsl := hφ_conv.le_slope_of_hasDerivAt trivial trivial ht hderiv_φ
        rw [slope_def_field, hφ0, sub_zero, sub_zero] at hsl
        have hmul := mul_le_mul_of_nonneg_left hsl ht.le
        rw [mul_div_cancel₀ _ ht.ne'] at hmul
        linarith
    dsimp only [φ] at hge
    linarith
  set m := ∫ x, X x ∂μ
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hrew : (fun θ ↦ Real.exp (t * (X θ - m))) =
        fun θ ↦ Real.exp (-(t * m)) * Real.exp (t * X θ) := by
      ext θ
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew]
    exact (hint t).const_mul _
  · have hrew : (fun θ ↦ Real.exp (t * (X θ - m))) =
        fun θ ↦ Real.exp (-(t * m)) * Real.exp (t * X θ) := by
      ext θ
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mgf, hrew, integral_const_mul]
    change Real.exp (-(t * m)) * mgf X μ t ≤ Real.exp (((1 : ℝ≥0) : ℝ) * t ^ 2 / 2)
    rw [← exp_cgf (hint t), ← Real.exp_add]
    simp only [NNReal.coe_one, one_mul]
    exact Real.exp_le_exp.mpr (by linarith [hcgf_bound t])

/-- Coordinate specialization of `hasSubgaussianMGF_inner_of_stronglyLogConcave`: for any
coordinate `k : Fin K`, $\theta \mapsto \theta_k - \mathbb{E}_\mu[\theta_k]$ has
$1$-sub-Gaussian MGF under $\mu$. -/
theorem hasSubgaussianMGF_coord_of_stronglyLogConcave {K : ℕ}
    {h : EuclideanSpace ℝ (Fin K) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_lc : TauCeti.LogConcave h)
    (hprob : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)))
    (k : Fin K) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)
    HasSubgaussianMGF (fun θ ↦ θ.ofLp k - ∫ x, x.ofLp k ∂μ) 1 μ := by
  have hu : ‖stdBasisArm K k‖ ≤ 1 := by
    rw [stdBasisArm_def, EuclideanSpace.single,
      PiLp.norm_single 2 (fun _ : Fin K ↦ ℝ) k (1 : ℝ)]
    norm_num
  have hmain := hasSubgaussianMGF_inner_of_stronglyLogConcave hh_meas hh_lc hprob
    (stdBasisArm K k) hu
  have heq : (fun θ : EuclideanSpace ℝ (Fin K) ↦ inner ℝ (stdBasisArm K k) θ) =
      fun θ ↦ θ.ofLp k := by
    ext θ
    simp [stdBasisArm_def, EuclideanSpace.inner_single_left]
  simpa only [heq] using hmain

end StronglyLogConcaveSubgaussian

section InformedTSPosteriorSubgaussian

/-- Unnormalized marginalized informed Thompson sampling (iTS) likelihood factor combining the
Gaussian latent-knowledge marginalization of the offline softmax demonstration policy with
the offline and online Gaussian reward likelihoods. -/
noncomputable def itsPosteriorLikelihoodFactor {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ≥0∞ :=
  (∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
    ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))) *
  ENNReal.ofReal (∏ n : Fin N, Real.exp (-(demoRewards n - θ.ofLp (demoActions n)) ^ 2 / 2)) *
  ENNReal.ofReal (∏ τ : Fin t, Real.exp (-(onlineRewards τ - θ.ofLp (onlineActions τ)) ^ 2 / 2))

lemma itsPosteriorLikelihoodFactor_def {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions onlineRewards θ =
      (∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))) *
      ENNReal.ofReal
        (∏ n : Fin N, Real.exp (-(demoRewards n - θ.ofLp (demoActions n)) ^ 2 / 2)) *
      ENNReal.ofReal
        (∏ τ : Fin t, Real.exp (-(onlineRewards τ - θ.ofLp (onlineActions τ)) ^ 2 / 2)) := by
  rfl

private lemma measurable_euc_ofLp {K : ℕ} (k : Fin K) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦ θ.ofLp k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).measurable

private lemma measurable_softmax_prod {K N : ℕ} (β : ℝ) (demoActions : Fin N → Fin K) :
    Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))) := by
  refine ENNReal.continuous_ofReal.measurable.comp
    (Finset.measurable_prod Finset.univ fun n _ ↦ ?_)
  simp_rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
  refine (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_euc_ofLp (demoActions n)))).div ?_
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_euc_ofLp b))

private lemma measurable_reward_prod {K m : ℕ} (actions : Fin m → Fin K)
    (rewards : Fin m → ℝ) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ i : Fin m, Real.exp (-(rewards i - θ.ofLp (actions i)) ^ 2 / 2))) := by
  refine ENNReal.continuous_ofReal.measurable.comp
    (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
  exact Real.continuous_exp.measurable.comp
    ((((measurable_const.sub (measurable_euc_ofLp (actions i))).pow_const 2).neg).div_const 2)

private lemma volume_euclideanSpace_univ_ne_zero (K : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin K))) Set.univ ≠ 0 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin K)
  have hpre : (@WithLp.ofLp 2 (Fin K → ℝ)) ⁻¹' Set.univ = Set.univ := rfl
  rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  rw [MeasureTheory.volume_pi, Measure.pi_univ]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    simp

private lemma lintegral_pos_of_forall_pos {K : ℕ} {f : EuclideanSpace ℝ (Fin K) → ℝ≥0∞}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x) :
    0 < ∫⁻ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin K))) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hae := (lintegral_eq_zero_iff hf).mp hzero
  change ∀ᵐ x, f x = 0 at hae
  rw [MeasureTheory.ae_iff] at hae
  have huniv : {x : EuclideanSpace ℝ (Fin K) | ¬f x = 0} = Set.univ := by
    ext x
    simp [(hpos x).ne']
  rw [huniv] at hae
  exact volume_euclideanSpace_univ_ne_zero K hae

private lemma lintegral_exp_neg_mul_norm_sq_ne_top (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ θ : EuclideanSpace ℝ (Fin K),
      ENNReal.ofReal (Real.exp (-c * ‖θ‖ ^ 2)) ∂volume ≠ ⊤ := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin K)).symm
  let F : EuclideanSpace ℝ (Fin K) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.exp (-c * ‖θ‖ ^ 2))
  have hF_meas : Measurable F :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_norm.pow 2).measurable))
  have hcomp :
      ∫⁻ θ : EuclideanSpace ℝ (Fin K), F θ ∂volume =
        ∫⁻ x : Fin K → ℝ, F (MeasurableEquiv.toLp 2 (Fin K → ℝ) x) ∂volume :=
    (hmp.lintegral_comp hF_meas).symm
  have hrew : (fun x : Fin K → ℝ ↦ F (MeasurableEquiv.toLp 2 (Fin K → ℝ) x)) =
      fun x ↦ ∏ k : Fin K, ENNReal.ofReal (Real.exp (-c * x k ^ 2)) := by
    ext x
    simp only [F, MeasurableEquiv.coe_toLp]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (Real.exp_pos _).le)]
  change ∫⁻ θ : EuclideanSpace ℝ (Fin K), F θ ∂volume ≠ ⊤
  rw [hcomp, hrew, MeasureTheory.volume_pi]
  have hf_meas : ∀ k : Fin K, Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-c * y ^ 2))) :=
    fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ volume) hf_meas]
  refine ENNReal.prod_ne_top (fun k _ ↦ ?_)
  have hint := integrable_exp_neg_mul_sq hc
  have hfin := hint.hasFiniteIntegral
  have hfin_eq : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-c * y ^ 2)) ∂volume =
      ∫⁻ y : ℝ, ‖Real.exp (-c * y ^ 2)‖ₑ ∂volume := by
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
  rw [hfin_eq]
  exact hfin.ne

/-- The iTS posterior likelihood factor is measurable in $\theta$. -/
theorem measurable_itsPosteriorLikelihoodFactor {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    Measurable (itsPosteriorLikelihoodFactor β lam demoActions demoRewards
      onlineActions onlineRewards) := by
  have hker_meas : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (((continuous_const.mul
          ((continuous_snd.sub continuous_fst).norm.pow 2)).div_const 2)).measurable)
  have hmarg_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
        ∂volume) :=
    (hker_meas.mul
      ((measurable_softmax_prod β demoActions).comp measurable_snd)).lintegral_prod_right'
  change Measurable (fun θ ↦
    itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions onlineRewards θ)
  simp_rw [itsPosteriorLikelihoodFactor_def]
  exact (hmarg_meas.mul (measurable_reward_prod demoActions demoRewards)).mul
    (measurable_reward_prod onlineActions onlineRewards)

/-- The iTS posterior likelihood factor is strictly positive for every $\theta$. -/
theorem itsPosteriorLikelihoodFactor_pos {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    0 < itsPosteriorLikelihoodFactor β lam demoActions demoRewards
      onlineActions onlineRewards θ := by
  rw [itsPosteriorLikelihoodFactor_def]
  have hsoft_pos : ∀ ϑ : EuclideanSpace ℝ (Fin K),
      0 < ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n) := fun ϑ ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : Nonempty (Fin K) := ⟨demoActions ⟨0, hN⟩⟩
      exact Finset.prod_pos fun n _ ↦ softmaxExpertProb_pos β (stdBasisArm K) ϑ (demoActions n)
  have hmarg_pos : 0 < ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
      ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
      ∂volume := by
    refine lintegral_pos_of_forall_pos ?_ fun ϑ ↦ ?_
    · refine (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp ?_)).mul (measurable_softmax_prod β demoActions)
      exact (((continuous_const.mul
        ((continuous_id.sub continuous_const).norm.pow 2)).div_const 2)).measurable
    · exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        (ENNReal.ofReal_pos.mpr (hsoft_pos ϑ)).ne'
  refine ENNReal.mul_pos (ENNReal.mul_pos hmarg_pos.ne' ?_).ne' ?_
  · exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun n _ ↦ Real.exp_pos _)).ne'
  · exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun τ _ ↦ Real.exp_pos _)).ne'

private lemma logConcave_reward_prod {K m : ℕ} (actions : Fin m → Fin K) (rewards : Fin m → ℝ) :
    TauCeti.LogConcave (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ i : Fin m, Real.exp (-(rewards i - θ.ofLp (actions i)) ^ 2 / 2))) := by
  have hrew : (fun θ : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (∏ i : Fin m, Real.exp (-(rewards i - θ.ofLp (actions i)) ^ 2 / 2))) =
      fun θ ↦ ENNReal.ofReal
        (Real.exp (∑ i : Fin m, -(rewards i - θ.ofLp (actions i)) ^ 2 / 2)) := by
    ext θ
    rw [Real.exp_sum]
  rw [hrew, TauCeti.logConcave_ofReal_exp_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u := rewards i - x.ofLp (actions i)
  set v := rewards i - y.ofLp (actions i)
  have hcoord :
      (a • x + b • y).ofLp (actions i) = a * x.ofLp (actions i) + b * y.ofLp (actions i) :=
    rfl
  have hcomb : rewards i - (a • x + b • y).ofLp (actions i) = a * u + b * v := by
    rw [hcoord]
    calc rewards i - (a * x.ofLp (actions i) + b * y.ofLp (actions i))
        = (a + b) * rewards i - (a * x.ofLp (actions i) + b * y.ofLp (actions i)) := by
          rw [hab, one_mul]
      _ = a * u + b * v := by
          dsimp only [u, v]
          ring
  rw [hcomb]
  have hsq : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * (-(u ^ 2) / 2) + b * (-(v ^ 2) / 2) =
      -((a * u + b * v) ^ 2) / 2 - a * b * (u - v) ^ 2 / 2 := by
    have h1 : (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 =
        (a + b) * (a * u ^ 2 + b * v ^ 2) := by ring
    rw [hab, one_mul] at h1
    linarith
  linarith

private lemma logConcave_softmax_prod {K N : ℕ} (β : ℝ) (demoActions : Fin N → Fin K) :
    TauCeti.LogConcave (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [TauCeti.logConcave_const]
  · have : Nonempty (Fin K) := ⟨demoActions ⟨0, hN⟩⟩
    let s : Finset (Fin K) := Finset.univ
    have hs : s.Nonempty := Finset.univ_nonempty
    have hrew : (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))) =
        fun ϑ ↦ ENNReal.ofReal (Real.exp (∑ n : Fin N,
          (β * ϑ.ofLp (demoActions n) - s.logSumExp (fun b ↦ β * ϑ.ofLp b)))) := by
      ext ϑ
      congr 1
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hsoft_eq : softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n) =
          s.softmax (fun b ↦ β * ϑ.ofLp b) (demoActions n) := by
        simp [softmaxExpertProb_def, actionMeanReward_stdBasisArm, Finset.softmax_apply, s]
      rw [hsoft_eq, ← Real.exp_log (s.softmax_pos hs (fun b ↦ β * ϑ.ofLp b) (demoActions n)),
        s.log_softmax hs]
    rw [hrew, TauCeti.logConcave_ofReal_exp_iff]
    let L : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] (Fin K → ℝ) :=
      { toFun := fun ϑ b ↦ β * ϑ.ofLp b
        map_add' := fun x y ↦ by ext b; simp [mul_add]
        map_smul' := fun r x ↦ by ext b; simp; ring }
    have hlse_conv : ConvexOn ℝ Set.univ (fun ϑ : EuclideanSpace ℝ (Fin K) ↦ s.logSumExp (L ϑ)) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simpa only [map_add, map_smul] using
          (Finset.convexOn_univ_logSumExp hs).2 trivial trivial ha hb hab⟩
    have hlse_conc :
        ConcaveOn ℝ Set.univ (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
          -((N : ℝ) * s.logSumExp (L ϑ))) :=
      (hlse_conv.smul (Nat.cast_nonneg N)).neg
    let linSum : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] ℝ :=
      { toFun := fun ϑ ↦ ∑ n : Fin N, β * ϑ.ofLp (demoActions n)
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          change β * (r * x.ofLp (demoActions n)) = r * (β * x.ofLp (demoActions n))
          ring }
    have hlin_conc : ConcaveOn ℝ Set.univ (fun ϑ ↦ linSum ϑ) :=
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [map_add, map_smul, smul_eq_mul]⟩
    have hsum_eq : (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
          ∑ n : Fin N, (β * ϑ.ofLp (demoActions n) - s.logSumExp (fun b ↦ β * ϑ.ofLp b))) =
        fun ϑ ↦ linSum ϑ + -((N : ℝ) * s.logSumExp (L ϑ)) := by
      ext ϑ
      simp [linSum, L, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_eq]
    exact hlin_conc.add hlse_conc

/-- The iTS posterior likelihood factor is log-concave in $\theta$ via Prékopa–Leindler
marginalization over $\vartheta$ (`TauCeti.LogConcave.lintegral_prod_right`). -/
theorem logConcave_itsPosteriorLikelihoodFactor {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    TauCeti.LogConcave (itsPosteriorLikelihoodFactor β lam demoActions demoRewards
      onlineActions onlineRewards) := by
  have hsoft_lc := logConcave_softmax_prod β demoActions
  let Ldiff :
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearMap.snd ℝ (EuclideanSpace ℝ (Fin K)) (EuclideanSpace ℝ (Fin K)) -
      LinearMap.fst ℝ (EuclideanSpace ℝ (Fin K)) (EuclideanSpace ℝ (Fin K))
  have hker_lc : TauCeti.LogConcave
      (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) := by
    have h := (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := EuclideanSpace ℝ (Fin K))
      (c := lam ^ 2 / 2) (by positivity)).comp_linearMap Ldiff
    convert h using 3 with p
    simp [Ldiff]
    ring
  have hprod_lc : TauCeti.LogConcave
      (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (demoActions n))) :=
    hker_lc.mul (hsoft_lc.comp_linearMap
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin K)) (EuclideanSpace ℝ (Fin K))))
  have hker_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (((continuous_const.mul
          ((continuous_snd.sub continuous_fst).norm.pow 2)).div_const 2)).measurable)
  have hprod_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2)) *
          ENNReal.ofReal
            (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) p.2 (demoActions n))) :=
    hker_meas.mul ((measurable_softmax_prod β demoActions).comp measurable_snd)
  have hmarg_lc : TauCeti.LogConcave (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
        ∂volume) :=
    TauCeti.LogConcave.lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin K)) h0 h1)
      hprod_meas hprod_lc
  have hfun_eq : itsPosteriorLikelihoodFactor β lam demoActions demoRewards
      onlineActions onlineRewards = fun θ ↦
      (∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
        ∂volume) *
      ENNReal.ofReal
        (∏ n : Fin N, Real.exp (-(demoRewards n - θ.ofLp (demoActions n)) ^ 2 / 2)) *
      ENNReal.ofReal
        (∏ τ : Fin t, Real.exp (-(onlineRewards τ - θ.ofLp (onlineActions τ)) ^ 2 / 2)) :=
    funext fun θ ↦ itsPosteriorLikelihoodFactor_def β lam demoActions demoRewards
      onlineActions onlineRewards θ
  rw [hfun_eq]
  exact (hmarg_lc.mul (logConcave_reward_prod demoActions demoRewards)).mul
    (logConcave_reward_prod onlineActions onlineRewards)

/-- For $\lambda > 0$, the iTS posterior likelihood factor is uniformly bounded above by a finite
nonnegative constant $C \in \mathbb{R}_{\ge 0}$ independent of $\theta$. -/
theorem itsPosteriorLikelihoodFactor_le_const {K N t : ℕ}
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    ∃ C : ℝ≥0, ∀ θ : EuclideanSpace ℝ (Fin K),
      itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
        onlineRewards θ ≤ C := by
  have hc_pos : 0 < lam ^ 2 / 2 := by positivity
  let I : ℝ≥0∞ := ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
    ENNReal.ofReal (Real.exp (-(lam ^ 2 / 2) * ‖ϑ‖ ^ 2)) ∂volume
  have hI_ne_top : I ≠ ⊤ := lintegral_exp_neg_mul_norm_sq_ne_top K hc_pos
  refine ⟨I.toNNReal, fun θ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hI_ne_top, itsPosteriorLikelihoodFactor_def]
  have hsoft_le : ∀ ϑ : EuclideanSpace ℝ (Fin K),
      ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n)) ≤ 1 := by
    intro ϑ
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : Nonempty (Fin K) := ⟨demoActions ⟨0, hN⟩⟩
      exact ENNReal.ofReal_le_one.mpr
        (Finset.prod_le_one₀
          (fun n _ ↦ softmaxExpertProb_nonneg β (stdBasisArm K) ϑ (demoActions n))
          (fun n _ ↦ softmaxExpertProb_le_one β (stdBasisArm K) ϑ (demoActions n)))
  have hrew_le : ∀ {m : ℕ} (actions : Fin m → Fin K) (rewards : Fin m → ℝ),
      ENNReal.ofReal (∏ i : Fin m, Real.exp (-(rewards i - θ.ofLp (actions i)) ^ 2 / 2)) ≤ 1 := by
    intro m actions rewards
    refine ENNReal.ofReal_le_one.mpr (Finset.prod_le_one₀ (fun i _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ Real.exp_le_one_iff.mpr ?_)
    have hsq : 0 ≤ (rewards i - θ.ofLp (actions i)) ^ 2 := sq_nonneg _
    linarith
  have hmarg_le :
      ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
        ∂volume ≤ I := by
    calc ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
            ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
          ∂volume
        ≤ ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
            ENNReal.ofReal (Real.exp (-(lam ^ 2 / 2) * ‖ϑ - θ‖ ^ 2)) ∂volume := by
          refine lintegral_mono fun ϑ ↦ ?_
          rw [show -lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2 = -(lam ^ 2 / 2) * ‖ϑ - θ‖ ^ 2 by ring]
          exact mul_le_of_le_one_right' (hsoft_le ϑ)
      _ = I := by
          have hF_meas : Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
              ENNReal.ofReal (Real.exp (-(lam ^ 2 / 2) * ‖ϑ‖ ^ 2))) :=
            ENNReal.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul (continuous_norm.pow 2).measurable))
          exact (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin K)))
            θ).lintegral_comp hF_meas
  calc (∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
            ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (demoActions n))
          ∂volume) *
        ENNReal.ofReal
          (∏ n : Fin N, Real.exp (-(demoRewards n - θ.ofLp (demoActions n)) ^ 2 / 2)) *
        ENNReal.ofReal
          (∏ τ : Fin t, Real.exp (-(onlineRewards τ - θ.ofLp (onlineActions τ)) ^ 2 / 2))
      ≤ I * 1 * 1 := mul_le_mul' (mul_le_mul' hmarg_le (hrew_le demoActions demoRewards))
        (hrew_le onlineActions onlineRewards)
    _ = I := by simp

/-- The normalizing constant $Z$ of the iTS posterior density against the standard Gaussian prior
is strictly positive and finite whenever $\lambda > 0$. -/
theorem itsPosterior_norm_pos_ne_top {K N t : ℕ}
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    let Z := ∫⁻ θ : EuclideanSpace ℝ (Fin K),
      ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
          onlineRewards θ ∂volume
    0 < Z ∧ Z ≠ ⊤ := by
  intro Z
  have hprior_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((((continuous_norm.pow 2).neg).div_const 2)).measurable)
  have hlik_meas := measurable_itsPosteriorLikelihoodFactor β lam demoActions demoRewards
    onlineActions onlineRewards
  refine ⟨?_, ?_⟩
  · refine lintegral_pos_of_forall_pos (hprior_meas.mul hlik_meas) fun θ ↦ ?_
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (itsPosteriorLikelihoodFactor_pos β lam demoActions demoRewards
        onlineActions onlineRewards θ).ne'
  · obtain ⟨C, hC⟩ := itsPosteriorLikelihoodFactor_le_const β hlam demoActions demoRewards
      onlineActions onlineRewards
    have hZ_le : Z ≤ (∫⁻ θ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖θ‖ ^ 2)) ∂volume) * C := by
      calc Z
          ≤ ∫⁻ θ : EuclideanSpace ℝ (Fin K),
              ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖θ‖ ^ 2)) * (C : ℝ≥0∞) ∂volume := by
            refine lintegral_mono fun θ ↦ ?_
            rw [show -(1 / 2 : ℝ) * ‖θ‖ ^ 2 = -‖θ‖ ^ 2 / 2 by ring]
            exact mul_le_mul' le_rfl (hC θ)
        _ = (∫⁻ θ : EuclideanSpace ℝ (Fin K),
              ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖θ‖ ^ 2)) ∂volume) * C := by
            refine lintegral_mul_const _ ?_
            exact ENNReal.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul (continuous_norm.pow 2).measurable))
    refine ne_top_of_le_ne_top ?_ hZ_le
    exact ENNReal.mul_ne_top (lintegral_exp_neg_mul_norm_sq_ne_top K (c := 1 / 2) (by norm_num))
      ENNReal.coe_ne_top

/-- Normalized informed Thompson sampling (iTS) posterior measure on `EuclideanSpace ℝ (Fin K)`
combining the standard Gaussian prior $\mathcal{N}(0, I_K)$ with `itsPosteriorLikelihoodFactor`. -/
noncomputable def itsPosteriorMeasure {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    Measure (EuclideanSpace ℝ (Fin K)) :=
  (∫⁻ θ : EuclideanSpace ℝ (Fin K),
    ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
      itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
        onlineRewards θ ∂volume)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
          onlineRewards θ)

lemma itsPosteriorMeasure_def {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards =
      (∫⁻ θ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
          itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
            onlineRewards θ ∂volume)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
          (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
            itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
              onlineRewards θ) := by
  rfl

lemma itsPosteriorMeasure_eq_withDensity {K N t : ℕ}
    (β lam : ℝ)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    let Z := ∫⁻ θ : EuclideanSpace ℝ (Fin K),
      ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
          onlineRewards θ ∂volume
    itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards =
      (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
          (Z⁻¹ * itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
            onlineRewards θ)) := by
  intro Z
  have hw_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
          onlineRewards θ) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((((continuous_norm.pow 2).neg).div_const 2)).measurable)).mul
      (measurable_itsPosteriorLikelihoodFactor β lam demoActions demoRewards
        onlineActions onlineRewards)
  rw [itsPosteriorMeasure_def, ← withDensity_smul Z⁻¹ hw_meas]
  congr 1
  ext θ
  simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- For $\lambda > 0$, `itsPosteriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_itsPosteriorMeasure {K N t : ℕ}
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ) :
    IsProbabilityMeasure
      (itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards) := by
  obtain ⟨hZ_pos, hZ_ne_top⟩ := itsPosterior_norm_pos_ne_top β hlam demoActions demoRewards
    onlineActions onlineRewards
  refine ⟨?_⟩
  rw [itsPosteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_ne_top

/-- For $\lambda > 0$, the centered projection $\theta \mapsto \langle u, \theta \rangle -
\mathbb{E}[\langle u, \theta \rangle]$ is $1$-sub-Gaussian under `itsPosteriorMeasure` for
every $u$ with $\|u\| \le 1$. -/
theorem hasSubgaussianMGF_itsPosteriorMeasure_inner {K N t : ℕ}
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ)
    (u : EuclideanSpace ℝ (Fin K)) (hu : ‖u‖ ≤ 1) :
    let μ := itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards
    HasSubgaussianMGF (fun θ ↦ inner ℝ u θ - ∫ x, inner ℝ u x ∂μ) 1 μ := by
  intro μ
  set Z := ∫⁻ θ : EuclideanSpace ℝ (Fin K),
    ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
      itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions
        onlineRewards θ ∂volume
  let h : EuclideanSpace ℝ (Fin K) → ℝ≥0∞ := fun θ ↦
    Z⁻¹ * itsPosteriorLikelihoodFactor β lam demoActions demoRewards onlineActions onlineRewards θ
  have hh_meas : Measurable h :=
    measurable_const.mul (measurable_itsPosteriorLikelihoodFactor β lam demoActions demoRewards
      onlineActions onlineRewards)
  have hh_lc : TauCeti.LogConcave h :=
    (TauCeti.logConcave_const Z⁻¹).mul
      (logConcave_itsPosteriorLikelihoodFactor β lam demoActions demoRewards
        onlineActions onlineRewards)
  have hμ_eq : μ = (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ) :=
    itsPosteriorMeasure_eq_withDensity β lam demoActions demoRewards onlineActions onlineRewards
  have hprob : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) * h θ)) := by
    rw [← hμ_eq]
    exact isProbabilityMeasure_itsPosteriorMeasure β hlam demoActions demoRewards
      onlineActions onlineRewards
  have hres := hasSubgaussianMGF_inner_of_stronglyLogConcave hh_meas hh_lc hprob u hu
  simpa only [← hμ_eq] using hres

/-- For $\lambda > 0$ and any coordinate $k : \mathrm{Fin}\,K$, the centered coordinate
$\theta \mapsto \theta_k - \mathbb{E}[\theta_k]$ has $1$-sub-Gaussian MGF under
`itsPosteriorMeasure`. -/
theorem hasSubgaussianMGF_itsPosteriorMeasure_coord {K N t : ℕ}
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ)
    (k : Fin K) :
    let μ := itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards
    HasSubgaussianMGF (fun θ ↦ θ.ofLp k - ∫ x, x.ofLp k ∂μ) 1 μ := by
  have hu : ‖stdBasisArm K k‖ ≤ 1 := by
    rw [stdBasisArm_def, EuclideanSpace.single,
      PiLp.norm_single 2 (fun _ : Fin K ↦ ℝ) k (1 : ℝ)]
    norm_num
  have hmain := hasSubgaussianMGF_itsPosteriorMeasure_inner β hlam demoActions demoRewards
    onlineActions onlineRewards (stdBasisArm K k) hu
  have heq : (fun θ : EuclideanSpace ℝ (Fin K) ↦ inner ℝ (stdBasisArm K k) θ) =
      fun θ ↦ θ.ofLp k := by
    ext θ
    simp [stdBasisArm_def, EuclideanSpace.inner_single_left]
  simpa only [heq] using hmain

/-- Adding an independent zero-mean Gaussian $\eta \sim \mathcal{N}(0, v)$ to a $c$-sub-Gaussian
random variable $X$ centered at $m$ yields a $(c + v)$-sub-Gaussian random variable centered at
$m$. -/
theorem hasSubgaussianMGF_add_gaussianReal_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X η : Ω → ℝ} {m : ℝ} {c v : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - m) c P)
    (hη : HasLaw η (gaussianReal 0 v) P)
    (hindep : X ⟂ᵢ[P] η) :
    HasSubgaussianMGF (fun ω ↦ (X ω + η ω) - m) (c + v) P := by
  have hη_subG : HasSubgaussianMGF η v P := by
    refine (HasSubgaussianMGF.id_map_iff hη.aemeasurable).mp ?_
    rw [hη.map_eq]
    refine ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
      fun t ↦ ?_⟩
    have hmgf : mgf id (gaussianReal 0 v) t = Real.exp (↑v * t ^ 2 / 2) := by
      simpa using congrArg (fun f ↦ f t) (mgf_id_gaussianReal (μ := 0) (v := v))
    rw [hmgf]
  have hindep_sub : (fun ω ↦ X ω - m) ⟂ᵢ[P] η :=
    hindep.comp (measurable_id.sub_const m) measurable_id
  have hsum := hX.add_of_indepFun hη_subG hindep_sub
  convert hsum using 1
  ext ω
  ring

/-- Posterior reward sub-Gaussianity for iTS: if $\theta \sim \mathrm{itsPosteriorMeasure}$ and
$\eta \sim \mathcal{N}(0, 1)$ are independent (at coordinate $a$), then the realized reward
$R = \theta_a + \eta$ has variance-proxy-$2$ ($\sqrt{2}$-sub-Gaussian) MGF centered at the
posterior mean $\mathbb{E}[\theta_a]$. -/
theorem hasSubgaussianMGF_itsPosterior_reward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K N t : ℕ} (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (demoActions : Fin N → Fin K) (demoRewards : Fin N → ℝ)
    (onlineActions : Fin t → Fin K) (onlineRewards : Fin t → ℝ)
    (a : Fin K)
    {θ : Ω → EuclideanSpace ℝ (Fin K)} {η : Ω → ℝ}
    (hθ : HasLaw θ
      (itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards) P)
    (hη : HasLaw η (gaussianReal 0 1) P)
    (hindep : (fun ω ↦ (θ ω).ofLp a) ⟂ᵢ[P] η) :
    let μ := itsPosteriorMeasure β lam demoActions demoRewards onlineActions onlineRewards
    HasSubgaussianMGF (fun ω ↦ ((θ ω).ofLp a + η ω) - ∫ x, x.ofLp a ∂μ) 2 P := by
  intro μ
  set m := ∫ x, x.ofLp a ∂μ
  have hcoord : HasSubgaussianMGF (fun x : EuclideanSpace ℝ (Fin K) ↦ x.ofLp a - m) 1 μ :=
    hasSubgaussianMGF_itsPosteriorMeasure_coord β hlam demoActions demoRewards
      onlineActions onlineRewards a
  have hθa_subG : HasSubgaussianMGF (fun ω ↦ (θ ω).ofLp a - m) 1 P := by
    have hmap : HasSubgaussianMGF (fun x : EuclideanSpace ℝ (Fin K) ↦ x.ofLp a - m) 1
        (P.map θ) := by
      rwa [hθ.map_eq]
    simpa [Function.comp_def] using HasSubgaussianMGF.of_map hθ.aemeasurable hmap
  have hres := hasSubgaussianMGF_add_gaussianReal_of_indepFun hθa_subG hη hindep
  simpa only [one_add_one_eq_two] using hres

/-- Non-vacuity witness inhabiting all hypotheses of `hasSubgaussianMGF_itsPosterior_reward` on
the product probability space `itsPosteriorMeasure ×ₘ gaussianReal 0 1` ($K = 2, N = 1, t = 1$). -/
theorem itsPosterior_reward_nonvacuous_witness :
    let demoActions : Fin 1 → Fin 2 := fun _ ↦ 0
    let demoRewards : Fin 1 → ℝ := fun _ ↦ 1
    let onlineActions : Fin 1 → Fin 2 := fun _ ↦ 1
    let onlineRewards : Fin 1 → ℝ := fun _ ↦ 0
    let μ := itsPosteriorMeasure 1 1 demoActions demoRewards onlineActions onlineRewards
    let P := μ.prod (gaussianReal 0 1)
    IsProbabilityMeasure P ∧
      HasLaw Prod.fst μ P ∧
      HasLaw Prod.snd (gaussianReal 0 1) P ∧
      ((fun ω : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ω.1.ofLp 0) ⟂ᵢ[P] Prod.snd) ∧
      HasSubgaussianMGF
        (fun ω : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (ω.1.ofLp 0 + ω.2) - ∫ x, x.ofLp 0 ∂μ) 2 P := by
  intro demoActions demoRewards onlineActions onlineRewards μ P
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_itsPosteriorMeasure 1 zero_lt_one demoActions demoRewards
      onlineActions onlineRewards
  have hP : IsProbabilityMeasure P := inferInstance
  have hfst : HasLaw Prod.fst μ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : HasLaw Prod.snd (gaussianReal 0 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hindep : ((fun ω : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ω.1.ofLp 0) ⟂ᵢ[P] Prod.snd) := by
    have hprod : (Prod.fst ⟂ᵢ[P] Prod.snd) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      have hinter :
          (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = s ×ˢ t := by
        ext ⟨x, y⟩; simp
      have hfst_pre : (Prod.fst ⁻¹' s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = s ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp
      have hsnd_pre : (Prod.snd ⁻¹' t : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = Set.univ ×ˢ t := by
        ext ⟨x, y⟩; simp
      rw [hinter, hfst_pre, hsnd_pre]
      dsimp only [P]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp [measure_univ]
    exact hprod.comp (measurable_euc_ofLp 0) measurable_id
  refine ⟨hP, hfst, hsnd, hindep, ?_⟩
  exact hasSubgaussianMGF_itsPosterior_reward 1 zero_lt_one demoActions demoRewards
    onlineActions onlineRewards 0 hfst hsnd hindep

end InformedTSPosteriorSubgaussian

end Papers.arxiv_2302_03319

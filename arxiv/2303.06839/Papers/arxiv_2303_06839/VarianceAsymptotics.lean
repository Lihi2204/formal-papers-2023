module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06839.MomentAsymptotics
public import Papers.arxiv_2303_06839.SymmetricCase
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Behavior of Variance for General and Symmetric Truncated Distributions

This module formalizes the variance asymptotic corollaries (Corollary 2.9 and Proposition 2.12)
together with standard Gaussian instantiations from Sections 2.1 and 2.2 of Roberto Vila,
Narayanaswamy Balakrishnan, and Raul Matsushita, *"A closed-form expression for the variance of
truncated distribution and its uses"* (`arXiv:2303.06839v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06839.variance_add_sq_sub_div_sq_eq`,
  `Papers.arxiv_2303_06839.tendsto_variance_add_sq_div_sq_truncatedMeasure_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_variance_div_sq_truncatedMeasure_atTop`:
  asymptotic limits of $(\sigma^2 + (\mu - a)^2) / (b - a)^2 \to 1 / 3$ as $\ell \to 0^+$ and
  $\sigma^2 / (b - a)^2 \to 0$ as $\ell \to \infty$ (Corollary 2.9).
* `Papers.arxiv_2303_06839.IsSkewingFunction.tendsto_atBot_zero`,
  `Papers.arxiv_2303_06839.tendsto_symm_variance_div_sq_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_varianceRatioH_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_symm_variance_div_sq_atTop`,
  `Papers.arxiv_2303_06839.tendsto_varianceRatioH_atTop`:
  symmetric skewing-function limits $\lim_{\ell \to 0^+} H(\ell) =
  \lim_{\ell \to 0^+} \sigma^2 / \ell^2 = 1 / 3$ and $\lim_{\ell \to \infty} H(\ell) =
  \lim_{\ell \to \infty} \sigma^2 / \ell^2 = 0$ (Proposition 2.12).
* `Papers.arxiv_2303_06839.tendsto_varianceRatioH_gaussian_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_varianceRatioH_gaussian_atTop`,
  `Papers.arxiv_2303_06839.tendsto_integral_div_rpow_truncatedMeasure_gaussian_nhdsGT_zero`:
  instantiations on the standard Gaussian distribution.

## Source correspondence

* Corollary 2.9 (`\label{corollary-0}`, lines 589–602) ↔
  `variance_add_sq_sub_div_sq_eq`,
  `tendsto_variance_add_sq_div_sq_truncatedMeasure_nhdsGT_zero`,
  `tendsto_variance_div_sq_truncatedMeasure_atTop`
* Proposition 2.12 (`\label{prop-1}`, lines 723–735) ↔
  `tendsto_symm_variance_div_sq_nhdsGT_zero`,
  `tendsto_varianceRatioH_nhdsGT_zero`,
  `tendsto_symm_variance_div_sq_atTop`,
  `tendsto_varianceRatioH_atTop`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_06839

/-! ### Asymptotic behavior of variance (Corollary 2.9) -/

/-- Exact variance-mean decomposition for a truncated probability distribution:
$(\mathrm{Var}(X) + (\mathbb{E}[X] - a)^2) / (b - a)^2 = \mathbb{E}[((X - a) / (b - a))^2]$. -/
theorem variance_add_sq_sub_div_sq_eq (G : StieltjesFunction ℝ) {a b : ℝ}
    (hab : a < b) (hG : G a < G b) :
    (Var[id; truncatedMeasure G a b] + ((∫ x, x ∂truncatedMeasure G a b) - a) ^ 2) /
        (b - a) ^ 2 =
      ∫ x, ((x - a) / (b - a)) ^ (2 : ℕ) ∂truncatedMeasure G a b := by
  have hba2 : (b - a) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab.ne')
  have : IsProbabilityMeasure (truncatedMeasure G a b) :=
    isProbabilityMeasure_truncatedMeasure hG
  let μ_X : ℝ := ∫ x, x ∂truncatedMeasure G a b
  have hX_int : Integrable (fun x : ℝ ↦ x) (truncatedMeasure G a b) := by
    simpa using integrable_sub_pow_truncatedMeasure G a b 0 1
  have hX2_int : Integrable (fun x : ℝ ↦ (x - μ_X) ^ 2) (truncatedMeasure G a b) :=
    integrable_sub_pow_truncatedMeasure G a b μ_X 2
  have hsub_int : Integrable (fun x : ℝ ↦ x - μ_X) (truncatedMeasure G a b) :=
    hX_int.sub (integrable_const μ_X)
  have h_zero : ∫ x, (x - μ_X) ∂truncatedMeasure G a b = 0 := by
    rw [integral_sub hX_int (integrable_const μ_X), integral_const, probReal_univ, one_smul]
    exact sub_self μ_X
  have hint_eq : Var[id; truncatedMeasure G a b] + (μ_X - a) ^ 2 =
      ∫ x, (x - a) ^ 2 ∂truncatedMeasure G a b := by
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id]
    simp only [id_eq, μ_X]
    symm
    calc
      ∫ x, (x - a) ^ 2 ∂truncatedMeasure G a b =
          ∫ x, ((x - μ_X) ^ 2 + (2 * (μ_X - a) * (x - μ_X) + (μ_X - a) ^ 2))
            ∂truncatedMeasure G a b := by
        congr 1 with x
        ring
      _ = (∫ x, (x - μ_X) ^ 2 ∂truncatedMeasure G a b) +
          ∫ x, (2 * (μ_X - a) * (x - μ_X) + (μ_X - a) ^ 2) ∂truncatedMeasure G a b :=
        integral_add hX2_int ((hsub_int.const_mul _).add (integrable_const _))
      _ = (∫ x, (x - μ_X) ^ 2 ∂truncatedMeasure G a b) +
          ((2 * (μ_X - a)) * (∫ x, (x - μ_X) ∂truncatedMeasure G a b) + (μ_X - a) ^ 2) := by
        rw [integral_add (hsub_int.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      _ = (∫ x, (x - μ_X) ^ 2 ∂truncatedMeasure G a b) + (μ_X - a) ^ 2 := by
        rw [h_zero, mul_zero, zero_add]
  rw [div_eq_iff hba2, hint_eq, ← integral_mul_const]
  congr 1 with x
  rw [div_pow, div_mul_cancel₀ _ hba2]

/-- Small-interval asymptotic limit of the normalized second moment about $a$: as $\ell \to 0^+$,
$(\mathrm{Var}(X) + (\mathbb{E}[X] - (m - \ell))^2) / ((m + \ell) - (m - \ell))^2 \to 1 / 3$
(Corollary 2.9, first limit). -/
theorem tendsto_variance_add_sq_div_sq_truncatedMeasure_nhdsGT_zero (G : StieltjesFunction ℝ)
    {m g : ℝ} (hd : HasDerivAt G g m) (hg : 0 < g) :
    Tendsto
      (fun ℓ ↦ (Var[id; truncatedMeasure G (m - ℓ) (m + ℓ)] +
        ((∫ x, x ∂truncatedMeasure G (m - ℓ) (m + ℓ)) - (m - ℓ)) ^ 2) /
        ((m + ℓ) - (m - ℓ)) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h2 := tendsto_integral_div_pow_truncatedMeasure_nhdsGT_zero G hd hg 2
  have hval : (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 := by norm_num
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
  exact (variance_add_sq_sub_div_sq_eq G (by linarith : m - ℓ < m + ℓ) hG).symm

/-- Large-interval asymptotic limit of the normalized variance: as $\ell \to \infty$, if
$G(-\infty) = 0$ and $G(+\infty) = 1$, then
$\mathrm{Var}(X) / ((m + \ell) - (m - \ell))^2 \to 0$ (Corollary 2.9, second limit). -/
theorem tendsto_variance_div_sq_truncatedMeasure_atTop (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) :
    Tendsto
      (fun ℓ ↦ Var[id; truncatedMeasure G (m - ℓ) (m + ℓ)] / ((m + ℓ) - (m - ℓ)) ^ 2)
      atTop (𝓝 0) := by
  have h_p2 := tendsto_integral_div_pow_truncatedMeasure_atTop G m h0 h1 2
  have h_p1 := (tendsto_integral_div_pow_truncatedMeasure_atTop G m h0 h1 1).pow 2
  have hsub := h_p2.sub h_p1
  have hval : (1 : ℝ) / (2 : ℝ) ^ (2 : ℕ) - (1 / (2 : ℝ) ^ (1 : ℕ)) ^ 2 = 0 := by norm_num
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
  have : IsProbabilityMeasure (truncatedMeasure G (m - ℓ) (m + ℓ)) :=
    isProbabilityMeasure_truncatedMeasure hG
  have hX_int : Integrable (fun x : ℝ ↦ x) (truncatedMeasure G (m - ℓ) (m + ℓ)) := by
    simpa using integrable_sub_pow_truncatedMeasure G (m - ℓ) (m + ℓ) 0 1
  have hmean : (∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ (1 : ℕ)
      ∂truncatedMeasure G (m - ℓ) (m + ℓ)) =
      ((∫ x, x ∂truncatedMeasure G (m - ℓ) (m + ℓ)) - (m - ℓ)) /
        ((m + ℓ) - (m - ℓ)) := by
    simp only [pow_one]
    rw [integral_div, integral_sub hX_int (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [← variance_add_sq_sub_div_sq_eq G (by linarith : m - ℓ < m + ℓ) hG, hmean, div_pow]
  ring

/-! ### Asymptotics in the symmetric skewing-function case (Proposition 2.12) -/

/-- For a skewing function `G`, if `G(x) → 1` as `x → +∞`, then `G(x) → 0` as `x → -∞`. -/
theorem IsSkewingFunction.tendsto_atBot_zero {G : ℝ → ℝ} [IsSkewingFunction G]
    (h1 : Tendsto G atTop (𝓝 1)) : Tendsto G atBot (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ G (-x)) atBot (𝓝 1) :=
    h1.comp tendsto_neg_atBot_atTop
  have hcomp : Tendsto (fun x : ℝ ↦ 1 - G (-x)) atBot (𝓝 (1 - 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hneg
  rw [sub_self] at hcomp
  refine hcomp.congr fun x ↦ ?_
  rw [IsSkewingFunction.neg_eq (G := G) x, sub_sub_cancel]

/-- Small-interval asymptotic limit of the normalized symmetric variance: for a Stieltjes skewing
function `G` with derivative `g > 0` at `0`,
$\lim_{\ell \to 0^+} \mathrm{Var}(X) / \ell^2 = 1 / 3$ (Proposition 2.12). -/
theorem tendsto_symm_variance_div_sq_nhdsGT_zero (G : StieltjesFunction ℝ)
    [IsSkewingFunction G] {g : ℝ} (hd : HasDerivAt G g 0) (hg : 0 < g) :
    Tendsto (fun ℓ ↦ Var[id; truncatedMeasure G (-ℓ) ℓ] / ℓ ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hcor := tendsto_variance_add_sq_div_sq_truncatedMeasure_nhdsGT_zero G hd hg
  have hlin := (hcor.const_mul 4).sub_const 1
  have hval : 4 * (1 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [hval] at hlin
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
  simp only [zero_sub, zero_add]
  rw [integral_id_truncatedMeasure_symm_eq_zero G hℓ]
  have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓ_ne]
  ring

/-- Small-interval asymptotic limit of the variance ratio function $H(\ell)$: for a Stieltjes
skewing function `G` with derivative `g > 0` at `0`,
$\lim_{\ell \to 0^+} H(\ell) = 1 / 3$ (Proposition 2.12). -/
theorem tendsto_varianceRatioH_nhdsGT_zero (G : StieltjesFunction ℝ)
    [IsSkewingFunction G] {g : ℝ} (hd : HasDerivAt G g 0) (hg : 0 < g) :
    Tendsto (varianceRatioH G) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  refine (tendsto_symm_variance_div_sq_nhdsGT_zero G hd hg).congr' ?_
  have hlim := tendsto_div_sub_nhdsGT_zero hd 1
  have hpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < (G (0 + 1 * ℓ) - G 0) / ℓ :=
    hlim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hpos] with ℓ hℓ hquot
  have hGℓ : 1 / 2 < G ℓ := by
    have hmul := mul_pos hquot hℓ
    rw [div_mul_cancel₀ _ (ne_of_gt hℓ), zero_add, one_mul,
      IsSkewingFunction.apply_zero (G := G)] at hmul
    linarith
  rw [variance_truncatedMeasure_symm_eq G hℓ hGℓ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hℓ.ne')]

/-- Large-interval asymptotic limit of the normalized symmetric variance: for a Stieltjes skewing
function `G` with `G(x) → 1` as `x → +∞`,
$\lim_{\ell \to \infty} \mathrm{Var}(X) / \ell^2 = 0$ (Proposition 2.12). -/
theorem tendsto_symm_variance_div_sq_atTop (G : StieltjesFunction ℝ)
    [IsSkewingFunction G] (h1 : Tendsto G atTop (𝓝 1)) :
    Tendsto (fun ℓ ↦ Var[id; truncatedMeasure G (-ℓ) ℓ] / ℓ ^ 2) atTop (𝓝 0) := by
  have h0 : Tendsto G atBot (𝓝 0) := IsSkewingFunction.tendsto_atBot_zero h1
  have hcor := (tendsto_variance_div_sq_truncatedMeasure_atTop G 0 h0 h1).const_mul 4
  rw [mul_zero] at hcor
  refine hcor.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  simp only [zero_sub, zero_add]
  have hℓ2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ.ne'
  field_simp [hℓ2]
  ring

/-- Large-interval asymptotic limit of the variance ratio function $H(\ell)$: for a Stieltjes
skewing function `G` with `G(x) → 1` as `x → +∞`,
$\lim_{\ell \to \infty} H(\ell) = 0$ (Proposition 2.12). -/
theorem tendsto_varianceRatioH_atTop (G : StieltjesFunction ℝ)
    [IsSkewingFunction G] (h1 : Tendsto G atTop (𝓝 1)) :
    Tendsto (varianceRatioH G) atTop (𝓝 0) := by
  refine (tendsto_symm_variance_div_sq_atTop G h1).congr' ?_
  have hG_gt : ∀ᶠ ℓ in atTop, 1 / 2 < G ℓ :=
    h1.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hG_gt] with ℓ hℓ hGℓ
  rw [variance_truncatedMeasure_symm_eq G hℓ hGℓ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hℓ.ne')]

/-! ### Standard Gaussian non-vacuity and sharpness witnesses -/

/-- For the standard Gaussian cumulative distribution function
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$, the variance ratio $H(\ell)$ tends to $1 / 3$ as
$\ell \to 0^+$. -/
theorem tendsto_varianceRatioH_gaussian_nhdsGT_zero :
    Tendsto (varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)))
      (𝓝[>] 0) (𝓝 (1 / 3)) :=
  tendsto_varianceRatioH_nhdsGT_zero
    (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) 0)
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0))

/-- For the standard Gaussian cumulative distribution function
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$, the variance ratio $H(\ell)$ tends to $0$ as
$\ell \to \infty$. -/
theorem tendsto_varianceRatioH_gaussian_atTop :
    Tendsto (varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)))
      atTop (𝓝 0) :=
  tendsto_varianceRatioH_atTop
    (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
    (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1))

/-- For the standard Gaussian cumulative distribution function
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$, the normalized moment
$\mathbb{E}[((X - (m - \ell)) / ((m + \ell) - (m - \ell)))^p]$ tends to $1 / (p + 1)$ as
$\ell \to 0^+$ for every $m \in \mathbb{R}$ and every $p > -1$. -/
theorem tendsto_integral_div_rpow_truncatedMeasure_gaussian_nhdsGT_zero
    (m : ℝ) {p : ℝ} (hp : -1 < p) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p
        ∂truncatedMeasure (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
          (m - ℓ) (m + ℓ))
      (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
  refine tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero_of_gt_neg_one
    (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
    (g := ProbabilityTheory.gaussianPDFReal 0 1) ?_ ?_
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 m (one_ne_zero : (1 : ℝ≥0) ≠ 0)) hp
  · exact Filter.Eventually.of_forall fun x ↦
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) x
  · exact Filter.Eventually.of_forall fun x ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      fun_prop

end Papers.arxiv_2303_06839

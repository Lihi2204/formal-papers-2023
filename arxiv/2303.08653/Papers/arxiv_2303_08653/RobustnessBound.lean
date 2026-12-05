module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiafeng Chen,
   "On the robustness of posterior means", arXiv:2303.08653 (v2),
   https://arxiv.org/abs/2303.08653v2. Original paper copyright (c) 2023 Jiafeng Chen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2303_08653.Model
public import Papers.arxiv_2303_08653.TailHelpers

/-!
# Uniform Scale-Free Robustness Bound for Posterior Means

This module completes the formalization of Theorem 1 of Jiafeng Chen,
*On the robustness of posterior means* (`arXiv:2303.08653v2`), proving that the posterior-mean
second moment $\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2]$ and the Bayes risk under
prior disagreement $R(G_1, \sigma; G_0)$ are bounded uniformly over all centered bounded-variance
probability priors $(G_0, G_1)$ and all observation noise scales $\sigma \in \mathbb{R}$, provided
$G_1$ satisfies the two-sided polynomial tail condition `HasTwoSidedPowerTail G₁ C_G₁ k` for
some $k > 2$.

Following the proof of Theorem 1 in `paper.tex`, the module:
1. Expresses posterior upper-tail probabilities $(\mathrm{normalPosteriorKernel}\;G_1\;\sigma\;x)
   ((s, \infty))$ as ratios of truncated Gaussian-prior integrals to the marginal density
   `gaussianSmoothedPDF G₁ (σ ^ 2) x` and derives the pointwise exponential survival bounds
   (\eqref{eq:survival_bound} and the small-$x$ refinement in \eqref{eq:term2}).
2. Decomposes the posterior second moment via the polarized layer-cake identity and prior-negation
   symmetry into `upperTailSecondMomentTerm G₁ σ G₀` and its reflected counterpart
   `upperTailSecondMomentTerm (G₁.map Neg.neg) σ (G₀.map Neg.neg)`.
3. Uses Tonelli/Fubini interchange and the signal-to-noise partition $\{|\mu| > \sigma\} \sqcup
   \{|\mu| \le \sigma\}$ (\eqref{eq:small_sigma} and \eqref{eq:large_sigma}) together with the
   auxiliary splits $x > s/2$ vs. $x \le s/2$ (\eqref{eq:term3}, \eqref{eq:term2}), $s \le K(k)$ vs.
   $s > K(k)$ (\eqref{eq:large_sigma_bound}), and $|x| \le u$ vs. $|x| > u$
   (\eqref{eq:intermediate_large_sigma}, $u = 5\sigma\sqrt{\log s}$) to obtain the explicit
   noise-independent upper bound `robustPosteriorMeanBound C_G₁ k V`.
4. Instantiates the main theorem on the heavy-tailed Student-$t$ prior
   `TauCeti.Probability.studentTMeasure 4` ($\nu = 4$, $k = 4$, $C_{G_1} = 3$, $V = 2$), which has
   divergent fourth and exponential moments.

## Main declarations

- `normalPosteriorKernel_real_Ioi_eq`, `normalPosteriorKernel_real_Ioi_le_exp_mul`,
  `normalPosteriorKernel_real_Ioi_le_exp_mul_sub_sq`: exact posterior survival formula and
  pointwise exponential upper bounds for $\sigma \ge 1$.
- `upperTailSecondMomentTerm`, `upperTailHalfBound`: upper-tail layer-cake double expectation and
  its Tonelli/Fubini bound `upperTailSecondMomentTerm_le` in the large-noise regime $\sigma \ge 1$.
- `robustPosteriorMeanBound`: explicit scale-free constant $Q(C_{G_1}, k, V)$ depending solely on
  $(C_{G_1}, k, V)$.
- `posteriorMeanSecondMoment_le_robustPosteriorMeanBound`,
  `exists_uniform_bound_posteriorMeanSecondMoment`: explicit and existential forms of Theorem 1
  uniformly over all $(G_0, G_1)$ and $\sigma \in \mathbb{R}$.
- `exists_uniform_bound_posteriorMeanSecondMoment_of_moment`: moment-based specialization via
  Markov's inequality.
- `disagreementBayesRisk_le_two_mul_var_add_robustPosteriorMeanBound`,
  `exists_uniform_bound_disagreementBayesRisk`: uniform scale-free upper bounds on the Bayes risk
  under prior disagreement $R(G_1, \sigma; G_0)$.
- `isCenteredVarLe_studentTMeasure_four`, `posteriorMeanSecondMoment_studentTMeasure_four_le`,
  `disagreementBayesRisk_studentTMeasure_four_le`: concrete non-degenerate heavy-tailed
  intended-domain verification on `TauCeti.Probability.studentTMeasure 4`.

## Source correspondence

- `\label{thm:main}`: `normalPosteriorKernel_real_Ioi_eq`,
  `normalPosteriorKernel_real_Ioi_le_exp_mul`, `normalPosteriorKernel_real_Ioi_le_exp_mul_sub_sq`,
  `upperTailSecondMomentTerm`, `upperTailHalfBound`, `upperTailSecondMomentTerm_le`,
  `robustPosteriorMeanBound`, `posteriorMeanSecondMoment_le_robustPosteriorMeanBound`,
  `exists_uniform_bound_posteriorMeanSecondMoment`.
- `\label{eq:g1_cond}` (Markov moment sufficiency):
  `exists_uniform_bound_posteriorMeanSecondMoment_of_moment`.
- Bayes risk reduction (`paper.tex` lines 52–57) combined with `\label{thm:main}`:
  `disagreementBayesRisk_le_two_mul_var_add_robustPosteriorMeanBound`,
  `exists_uniform_bound_disagreementBayesRisk`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08653

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### 1. Posterior survival formula and pointwise exponential bounds -/

section PosteriorSurvivalBounds

private lemma gaussianPDFReal_eq_zero_mul_exp (θ σ x : ℝ) (hσ : 0 < σ) :
    gaussianPDFReal θ (σ ^ 2).toNNReal x =
      gaussianPDFReal 0 (σ ^ 2).toNNReal x *
        Real.exp ((x / σ ^ 2) * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [gaussianPDFReal_toNNReal_of_pos hσ2 θ x, gaussianPDFReal_toNNReal_of_pos hσ2 0 x, sub_zero,
    mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp [hσ.ne']
  ring

private lemma prob_measureReal_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (s : Set ℝ) :
    μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma measureReal_Ioi_eq_one_sub_cdf (G : Measure ℝ) [IsProbabilityMeasure G] (s : ℝ) :
    G.real (Set.Ioi s) = 1 - cdf G s := by
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]

/-- Exact formula for the posterior upper-tail probability
$(\mathrm{normalPosteriorKernel}\;G_1\;\sigma\;x)((s, \infty))$ when $\sigma > 0$ and $G_1$ is a
probability measure: it equals the ratio of the prior-weighted Gaussian likelihood integral over
$(s, \infty)$ to the smoothed marginal density `gaussianSmoothedPDF G₁ (σ ^ 2) x`. -/
theorem normalPosteriorKernel_real_Ioi_eq (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {σ : ℝ} (hσ : 0 < σ) (x s : ℝ) :
    (normalPosteriorKernel G₁ σ x).real (Set.Ioi s) =
      (∫ θ in Set.Ioi s, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G₁) /
        gaussianSmoothedPDF G₁ (σ ^ 2) x := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hσ2_inv : 0 < (σ ^ 2)⁻¹ := inv_pos.mpr hσ2
  set Z : ℝ := tiltedPartitionZ G₁ (σ ^ 2)⁻¹ (x / σ ^ 2)
  have hZ_pos : 0 < Z := tiltedPartitionZ_pos_of_pos G₁ hσ2_inv (x / σ ^ 2)
  have hφ0_pos : 0 < gaussianPDFReal 0 (σ ^ 2).toNNReal x :=
    gaussianPDFReal_pos 0 (σ ^ 2).toNNReal x (Real.toNNReal_pos.mpr hσ2).ne'
  set g : ℝ → ℝ := fun θ ↦ Real.exp ((x / σ ^ 2) * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2)
  have hg_int : Integrable (fun θ ↦ g θ / Z) G₁ :=
    (integrable_exp_tilted G₁ hσ2_inv (x / σ ^ 2)).div_const Z
  have h_lhs : (normalPosteriorKernel G₁ σ x).real (Set.Ioi s) =
      (∫ θ in Set.Ioi s, g θ ∂G₁) / Z := by
    have htilt : tiltedPosterior G₁ (σ ^ 2)⁻¹ (x / σ ^ 2) (Set.Ioi s) =
        ∫⁻ θ in Set.Ioi s, ENNReal.ofReal (g θ / Z) ∂G₁ := by
      rw [tiltedPosterior_def, MeasureTheory.tilted_apply' G₁ _ measurableSet_Ioi]
      rfl
    rw [normalPosteriorKernel_of_ne_zero G₁ hσ.ne' x, measureReal_def, htilt,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (ae_of_all _ fun θ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le),
      ENNReal.toReal_ofReal (integral_nonneg fun θ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le),
      integral_div]
  rw [h_lhs, gaussianSmoothedPDF_eq_mul_tiltedPartitionZ G₁ hσ2 x,
    ← mul_div_mul_left (∫ θ in Set.Ioi s, g θ ∂G₁) Z hφ0_pos.ne', ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
  exact (gaussianPDFReal_eq_zero_mul_exp θ σ x hσ).symm

/-- Joint measurability of $(s, x) \mapsto (\mathrm{normalPosteriorKernel}\;G_1\;\sigma\;x)
((s, \infty))$ for any probability prior $G_1$ and $\sigma > 0$. -/
lemma measurable_normalPosteriorKernel_real_Ioi (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {σ : ℝ} (hσ : 0 < σ) :
    Measurable (fun p : ℝ × ℝ ↦ (normalPosteriorKernel G₁ σ p.2).real (Set.Ioi p.1)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h_eq : (fun p : ℝ × ℝ ↦ (normalPosteriorKernel G₁ σ p.2).real (Set.Ioi p.1)) =
      fun p : ℝ × ℝ ↦
        (∫ θ, (Set.Ioi p.1).indicator (fun θ ↦ gaussianPDFReal θ (σ ^ 2).toNNReal p.2) θ ∂G₁) /
          gaussianSmoothedPDF G₁ (σ ^ 2) p.2 := by
    ext p
    rw [normalPosteriorKernel_real_Ioi_eq G₁ hσ p.2 p.1, integral_indicator measurableSet_Ioi]
  rw [h_eq]
  have hnum : Measurable (fun p : ℝ × ℝ ↦
      ∫ θ, (Set.Ioi p.1).indicator (fun θ ↦ gaussianPDFReal θ (σ ^ 2).toNNReal p.2) θ ∂G₁) := by
    have h_joint : Measurable (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) ↦
        (Set.Ioi p.1).indicator (fun θ ↦ gaussianPDFReal θ (σ ^ 2).toNNReal p.2) θ) := by
      have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.Ioi q.1.1} :=
        measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd
      have hpdf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          gaussianPDFReal q.2 (σ ^ 2).toNNReal q.1.2) := by
        simp only [gaussianPDFReal_def]
        fun_prop
      exact hpdf.indicator hset
    exact (StronglyMeasurable.integral_prod_right' (ν := G₁) h_joint.stronglyMeasurable).measurable
  have hden : Measurable (fun p : ℝ × ℝ ↦ gaussianSmoothedPDF G₁ (σ ^ 2) p.2) :=
    ((continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_gaussianSmoothedPDF G₁ hσ2 x).continuousAt).comp continuous_snd).measurable
  exact hnum.div hden

private lemma inv_sqrt_mul_inv_gaussianSmoothedPDF_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ1 : 1 ≤ σ) (x : ℝ) :
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹ ≤
      Real.exp (V / 2) * Real.exp (x ^ 2 / (2 * σ ^ 2)) := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  have hjensen := inv_gaussianSmoothedPDF_le_of_isCenteredVarLe G₁ hG₁ hσ x
  rw [one_div] at hjensen
  have hmul : (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹ ≤
      Real.exp ((x ^ 2 + V) / (2 * σ ^ 2)) := by
    calc
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹
          ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
              (Real.sqrt (2 * Real.pi) * σ * Real.exp ((x ^ 2 + V) / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = Real.exp ((x ^ 2 + V) / (2 * σ ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  refine hmul.trans ?_
  rw [add_div, add_comm (x ^ 2 / (2 * σ ^ 2)), Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have hV : 0 ≤ V := hG₁.nonneg
  have h1 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ1
  exact div_le_div_of_nonneg_left hV zero_lt_two (by linarith)

/-- Pointwise posterior survival bound (\eqref{eq:survival_bound}): for any probability prior $G_1$
satisfying `IsCenteredVarLe G₁ V`, any $\sigma \ge 1$, and all $s, x \in \mathbb{R}$,
$(\mathrm{normalPosteriorKernel}\;G_1\;\sigma\;x)((s, \infty)) \le
e^{V / 2}\,(1 - F_{G_1}(s))\,e^{x^2 / (2\sigma^2)}$. -/
theorem normalPosteriorKernel_real_Ioi_le_exp_mul (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ1 : 1 ≤ σ) (s x : ℝ) :
    (normalPosteriorKernel G₁ σ x).real (Set.Ioi s) ≤
      Real.exp (V / 2) * (1 - cdf G₁ s) * Real.exp (x ^ 2 / (2 * σ ^ 2)) := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hf_pos : 0 < gaussianSmoothedPDF G₁ (σ ^ 2) x := gaussianSmoothedPDF_pos G₁ hσ2 x
  rw [normalPosteriorKernel_real_Ioi_eq G₁ hσ x s, div_eq_mul_inv]
  have hnum : ∫ θ in Set.Ioi s, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G₁ ≤
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (1 - cdf G₁ s) := by
    have hpt : ∀ θ : ℝ, gaussianPDFReal θ (σ ^ 2).toNNReal x ≤
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
      intro θ
      rw [gaussianPDFReal_toNNReal_of_pos hσ2 θ x,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le, mul_inv]
      have hexp : Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * σ⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * σ⁻¹ * 1 := by gcongr
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * σ⁻¹ := by ring
    refine (setIntegral_mono_on (integrable_gaussianPDFReal_left G₁ hσ2 x).integrableOn
      (integrable_const _).integrableOn measurableSet_Ioi fun θ _ ↦ hpt θ).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_Ioi_eq_one_sub_cdf]
  calc
    (∫ θ in Set.Ioi s, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G₁) *
        (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹
        ≤ ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * (1 - cdf G₁ s)) *
            (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hf_pos.le)
    _ = (1 - cdf G₁ s) * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ *
          (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹) := by ring
    _ ≤ (1 - cdf G₁ s) * (Real.exp (V / 2) * Real.exp (x ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (inv_sqrt_mul_inv_gaussianSmoothedPDF_le G₁ hG₁ hσ1 x)
            (sub_nonneg.mpr (cdf_le_one G₁ s))
    _ = Real.exp (V / 2) * (1 - cdf G₁ s) * Real.exp (x ^ 2 / (2 * σ ^ 2)) := by ring

/-- Small-$x$ refinement of the posterior survival bound (\eqref{eq:term2}): when $\sigma \ge 1$,
$s > 0$, and $x \le s / 2$,
$(\mathrm{normalPosteriorKernel}\;G_1\;\sigma\;x)((s, \infty)) \le
e^{V / 2}\,(1 - F_{G_1}(s))\,e^{x^2 / (2\sigma^2)}\,e^{-(x - s)^2 / (2\sigma^2)}$. -/
theorem normalPosteriorKernel_real_Ioi_le_exp_mul_sub_sq (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ1 : 1 ≤ σ) {s x : ℝ} (hs : 0 < s)
    (hx : x ≤ s / 2) :
    (normalPosteriorKernel G₁ σ x).real (Set.Ioi s) ≤
      Real.exp (V / 2) * (1 - cdf G₁ s) *
        (Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2))) := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hf_pos : 0 < gaussianSmoothedPDF G₁ (σ ^ 2) x := gaussianSmoothedPDF_pos G₁ hσ2 x
  rw [normalPosteriorKernel_real_Ioi_eq G₁ hσ x s, div_eq_mul_inv]
  have hnum : ∫ θ in Set.Ioi s, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G₁ ≤
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
        (1 - cdf G₁ s) := by
    have hpt : ∀ θ ∈ Set.Ioi s, gaussianPDFReal θ (σ ^ 2).toNNReal x ≤
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) := by
      intro θ (hθ : s < θ)
      rw [gaussianPDFReal_toNNReal_of_pos hσ2 θ x,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
      have hsq : (x - s) ^ 2 ≤ (x - θ) ^ 2 := by
        have h1 : 0 ≤ s - x := by linarith [hs, hx]
        have h2 : s - x ≤ θ - x := by linarith
        have h3 : (s - x) ^ 2 ≤ (θ - x) ^ 2 := pow_le_pow_left₀ h1 h2 2
        linarith [show (x - s) ^ 2 = (s - x) ^ 2 by ring, show (x - θ) ^ 2 = (θ - x) ^ 2 by ring]
      have hexp : Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) ≤
          Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    refine (setIntegral_mono_on (integrable_gaussianPDFReal_left G₁ hσ2 x).integrableOn
      (integrable_const _).integrableOn measurableSet_Ioi hpt).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_Ioi_eq_one_sub_cdf]
  calc
    (∫ θ in Set.Ioi s, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G₁) *
        (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹
        ≤ ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
            (1 - cdf G₁ s)) * (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hf_pos.le)
    _ = (1 - cdf G₁ s) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * (gaussianSmoothedPDF G₁ (σ ^ 2) x)⁻¹) := by ring
    _ ≤ (1 - cdf G₁ s) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2)) *
          (Real.exp (V / 2) * Real.exp (x ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (inv_sqrt_mul_inv_gaussianSmoothedPDF_le G₁ hG₁ hσ1 x)
            (mul_nonneg (sub_nonneg.mpr (cdf_le_one G₁ s)) (Real.exp_pos _).le)
    _ = Real.exp (V / 2) * (1 - cdf G₁ s) *
          (Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2))) := by ring

end PosteriorSurvivalBounds

/-! ### 2. Layer-cake upper-tail decomposition and Tonelli/Fubini bound -/

section UpperTailDecomposition

/-- Upper-tail layer-cake contribution to the posterior-mean second moment:
$\mathbb{E}_{X \sim \mathrm{normalMarginalLaw}\;G_0\;\sigma}
[\int_0^\infty s\,\mathbb{P}_{G_1}(\theta > s \mid X)\,\mathrm{d}s]$. -/
noncomputable def upperTailSecondMomentTerm (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) : ℝ :=
  ∫ x, (∫ s in Set.Ioi (0 : ℝ), s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
    ∂normalMarginalLaw G₀ σ

/-- Unfolding equation for `upperTailSecondMomentTerm`. -/
lemma upperTailSecondMomentTerm_def (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    upperTailSecondMomentTerm G₁ σ G₀ =
      ∫ x, (∫ s in Set.Ioi (0 : ℝ), s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
        ∂normalMarginalLaw G₀ σ := by
  rfl

private noncomputable def upperTailENNReal (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ μ, (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
    ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
    ∂normalLocationKernel σ μ) ∂G₀

private lemma setLIntegral_ofReal_gaussianReal_eq_ofReal {μ σ : ℝ} (hσ : 0 < σ)
    {A : Set ℝ} (hA : MeasurableSet A) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ x ∈ A, 0 ≤ g x)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x * gaussianPDFReal μ (σ ^ 2).toNNReal x) A) :
    ∫⁻ x in A, ENNReal.ofReal (g x) ∂gaussianReal μ (σ ^ 2).toNNReal =
      ENNReal.ofReal (∫ x in A, g x * gaussianPDFReal μ (σ ^ 2).toNNReal x) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  rw [gaussianReal_of_var_ne_zero μ hv,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_gaussianPDF μ (σ ^ 2).toNNReal) hg_meas.ennreal_ofReal hA]
  have hcongr : ∫⁻ x in A, (gaussianPDF μ (σ ^ 2).toNNReal * fun x ↦ ENNReal.ofReal (g x)) x =
      ∫⁻ x in A, ENNReal.ofReal (g x * gaussianPDFReal μ (σ ^ 2).toNNReal x) := by
    refine setLIntegral_congr_fun hA fun x hx ↦ ?_
    rw [Pi.mul_apply, gaussianPDF_def, mul_comm, ← ENNReal.ofReal_mul (hg_nn x hx)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int]
  filter_upwards [ae_restrict_mem hA] with x hx
  exact mul_nonneg (hg_nn x hx) (gaussianPDFReal_nonneg _ _ x)

private lemma inner_x_lintegral_Ioi_half_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    (σ μ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (s / 2),
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤
        ENNReal.ofReal (s * (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Ioi (s / 2))) := by
  have hle : ∫⁻ x in Set.Ioi (s / 2),
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤
        ∫⁻ _ in Set.Ioi (s / 2), ENNReal.ofReal s ∂normalLocationKernel σ μ := by
    refine setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_right hs.le (prob_measureReal_le_one _)
  refine hle.trans_eq ?_
  rw [setLIntegral_const, normalLocationKernel_apply,
    ENNReal.ofReal_mul hs.le, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma inner_x_lintegral_Iic_half_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ1 : 1 ≤ σ) {μ : ℝ} (hμ : σ ≤ |μ|)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in Set.Iic (s / 2),
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤
        ENNReal.ofReal (Real.exp (V / 2) * μ ^ 2 * (1 - cdf G₁ s)) := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  set c : ℝ := s * Real.exp (V / 2) * (1 - cdf G₁ s)
  have hc_nn : 0 ≤ c :=
    mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) (sub_nonneg.mpr (cdf_le_one G₁ s))
  let g : ℝ → ℝ := fun x ↦
    Real.exp (x ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - s) ^ 2 / (2 * σ ^ 2))
  have hg_meas : Measurable g := Continuous.measurable (by dsimp [g]; fun_prop)
  have hpt : ∀ x ∈ Set.Iic (s / 2),
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)) ≤
        ENNReal.ofReal c * ENNReal.ofReal (g x) := by
    intro x (hx : x ≤ s / 2)
    rw [← ENNReal.ofReal_mul hc_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := normalPosteriorKernel_real_Ioi_le_exp_mul_sub_sq G₁ hG₁ hσ1 hs hx
    calc
      s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)
          ≤ s * (Real.exp (V / 2) * (1 - cdf G₁ s) * g x) :=
            mul_le_mul_of_nonneg_left h1 hs.le
      _ = c * g x := by dsimp only [c]; ring
  calc
    ∫⁻ x in Set.Iic (s / 2),
        ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
        ∂normalLocationKernel σ μ
        ≤ ∫⁻ x in Set.Iic (s / 2), ENNReal.ofReal c * ENNReal.ofReal (g x)
            ∂gaussianReal μ (σ ^ 2).toNNReal := by
          rw [normalLocationKernel_apply]
          exact setLIntegral_mono' measurableSet_Iic hpt
    _ = ENNReal.ofReal c * ∫⁻ x in Set.Iic (s / 2), ENNReal.ofReal (g x)
          ∂gaussianReal μ (σ ^ 2).toNNReal :=
          lintegral_const_mul _ hg_meas.ennreal_ofReal
    _ = ENNReal.ofReal c * ENNReal.ofReal
          (∫ x in Set.Iic (s / 2), g x * gaussianPDFReal μ (σ ^ 2).toNNReal x) := by
          rw [setLIntegral_ofReal_gaussianReal_eq_ofReal hσ measurableSet_Iic hg_meas
            (fun _ _ ↦ by dsimp [g]; positivity)
            (integrableOn_Iic_half_exp_mul_gaussianPDFReal hs hσ μ)]
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (μ ^ 2 / s) := by
          have hq := integral_Iic_half_exp_mul_gaussianPDFReal_le_sq_div hs hσ1 hμ
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hq) zero_le
    _ = ENNReal.ofReal (c * (μ ^ 2 / s)) := (ENNReal.ofReal_mul hc_nn).symm
    _ = ENNReal.ofReal (Real.exp (V / 2) * μ ^ 2 * (1 - cdf G₁ s)) := by
          dsimp only [c]
          congr 1
          field_simp [hs.ne']

private lemma inner_s_lintegral_large_signal_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ1 : 1 ≤ σ) {μ : ℝ} (hμ : σ < |μ|) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤
        ENNReal.ofReal ((4 + Real.exp (V / 2) * Real.sqrt V) * μ ^ 2) := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  let f₁ : ℝ → ℝ := fun s ↦ s * (gaussianReal μ (σ ^ 2).toNNReal).real (Set.Ioi (s / 2))
  let f₂ : ℝ → ℝ := fun s ↦ Real.exp (V / 2) * μ ^ 2 * (1 - cdf G₁ s)
  have hf₁_int : IntegrableOn f₁ (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_mul_measureReal_Ioi_half_gaussianReal μ σ
  have hf₂_int : IntegrableOn f₂ (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_one_sub_cdf hG₁.integrable_id).const_mul (Real.exp (V / 2) * μ ^ 2)
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫⁻ x, ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
        ∂normalLocationKernel σ μ) ≤
        ENNReal.ofReal (f₁ s + f₂ s) := by
    intro s (hs : 0 < s)
    rw [← lintegral_add_compl _ measurableSet_Ioi,
      show (Set.Ioi (s / 2))ᶜ = Set.Iic (s / 2) by exact Set.compl_Ioi,
      ENNReal.ofReal_add (mul_nonneg hs.le measureReal_nonneg)
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg μ))
          (sub_nonneg.mpr (cdf_le_one G₁ s)))]
    exact add_le_add (inner_x_lintegral_Ioi_half_le G₁ σ μ hs)
      (inner_x_lintegral_Iic_half_le G₁ hG₁ hσ1 hμ.le hs)
  have hint_sum : ∫ s in Set.Ioi (0 : ℝ), (f₁ s + f₂ s) ≤
      (4 + Real.exp (V / 2) * Real.sqrt V) * μ ^ 2 := by
    rw [integral_add hf₁_int hf₂_int]
    have hb₁ : ∫ s in Set.Ioi (0 : ℝ), f₁ s ≤ 4 * μ ^ 2 := by
      have h1 := integral_Ioi_mul_measureReal_Ioi_half_gaussianReal_le μ σ
      have hσ_le_μ : σ ^ 2 ≤ μ ^ 2 := by
        rw [← sq_abs μ]
        exact pow_le_pow_left₀ hσ.le hμ.le 2
      linarith
    have hb₂ : ∫ s in Set.Ioi (0 : ℝ), f₂ s ≤ Real.exp (V / 2) * Real.sqrt V * μ ^ 2 := by
      dsimp only [f₂]
      rw [integral_const_mul]
      have hc_nn : 0 ≤ Real.exp (V / 2) * μ ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg μ)
      have hsurv : ∫ s in Set.Ioi (0 : ℝ), (1 - cdf G₁ s) ≤ Real.sqrt V :=
        (integral_Ioi_one_sub_cdf_le_integral_abs hG₁.integrable_id).trans hG₁.integral_abs_le_sqrt
      calc
        Real.exp (V / 2) * μ ^ 2 * ∫ s in Set.Ioi (0 : ℝ), (1 - cdf G₁ s)
            ≤ Real.exp (V / 2) * μ ^ 2 * Real.sqrt V := mul_le_mul_of_nonneg_left hsurv hc_nn
        _ = Real.exp (V / 2) * Real.sqrt V * μ ^ 2 := by ring
    linarith
  calc
    ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
        ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
        ∂normalLocationKernel σ μ
        ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (f₁ s + f₂ s) :=
          setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), (f₁ s + f₂ s)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (f := fun s ↦ f₁ s + f₂ s)
            (hf₁_int.add hf₂_int)]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          exact add_nonneg (mul_nonneg hs.le measureReal_nonneg)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg μ))
              (sub_nonneg.mpr (cdf_le_one G₁ s)))
    _ ≤ ENNReal.ofReal ((4 + Real.exp (V / 2) * Real.sqrt V) * μ ^ 2) :=
          ENNReal.ofReal_le_ofReal hint_sum

private lemma outer_lintegral_large_signal_le (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₀ : IsCenteredVarLe G₀ V) (hG₁ : IsCenteredVarLe G₁ V)
    {σ : ℝ} (hσ1 : 1 ≤ σ) :
    ∫⁻ μ in {μ : ℝ | σ < |μ|}, (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ) ∂G₀ ≤
        ENNReal.ofReal ((4 + Real.exp (V / 2) * Real.sqrt V) * V) := by
  let A : ℝ := 4 + Real.exp (V / 2) * Real.sqrt V
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hmeas : MeasurableSet {μ : ℝ | σ < |μ|} := measurableSet_lt measurable_const measurable_norm
  have h1 : ∫⁻ μ in {μ : ℝ | σ < |μ|}, (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ) ∂G₀ ≤
        ∫⁻ μ in {μ : ℝ | σ < |μ|}, ENNReal.ofReal (A * μ ^ 2) ∂G₀ := by
    exact setLIntegral_mono' hmeas fun μ (hμ : σ < |μ|) ↦
      inner_s_lintegral_large_signal_le G₁ hG₁ hσ1 hμ
  refine (h1.trans (setLIntegral_le_lintegral _ _)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hG₀.integrable_sq.const_mul A)
    (ae_of_all G₀ fun μ ↦ mul_nonneg hA_nn (sq_nonneg μ)), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG₀.integral_sq_le hA_nn)

private lemma inner_s_lintegral_small_signal_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V C_G₁ k : ℝ} (hG₁ : IsCenteredVarLe G₁ V) (hk : 2 < k)
    (hTail : HasTwoSidedPowerTail G₁ C_G₁ k) {σ : ℝ} (hσ1 : 1 ≤ σ) {μ : ℝ} (hμ : |μ| ≤ σ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤
        ENNReal.ofReal ((tailCutoff k) ^ 2 / 2 +
          Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9) := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  let K : ℝ := tailCutoff k
  have hK_pos : 0 < K := tailCutoff_pos k
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 K ∪ Set.Ioi K :=
    (Set.Ioc_union_Ioi_eq_Ioi hK_pos.le).symm
  rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hb_low : ∫⁻ s in Set.Ioc 0 K, ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤ ENNReal.ofReal (K ^ 2 / 2) := by
    have hpt : ∀ s ∈ Set.Ioc 0 K,
        (∫⁻ x, ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ) ≤ ENNReal.ofReal s := by
      intro s hs
      calc
        ∫⁻ x, ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
            ∂normalLocationKernel σ μ
            ≤ ∫⁻ _, ENNReal.ofReal s ∂normalLocationKernel σ μ :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
                (mul_le_of_le_one_right hs.1.le (prob_measureReal_le_one _))
        _ = ENNReal.ofReal s := by simp
    calc
      ∫⁻ s in Set.Ioc 0 K, ∫⁻ x,
          ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ
          ≤ ∫⁻ s in Set.Ioc 0 K, ENNReal.ofReal s := setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (∫ s in Set.Ioc 0 K, s) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (f := fun s : ℝ ↦ s)
              continuous_id.integrableOn_Ioc]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact hs.1.le
      _ = ENNReal.ofReal (K ^ 2 / 2) := by
            rw [← intervalIntegral.integral_of_le hK_pos.le, integral_id]
            ring_nf
  let g₁ : ℝ → ℝ := fun s ↦
    Real.exp (V / 2) * C_G₁ * (s * s ^ (-k) * Real.exp (5 * Real.sqrt (Real.log s)))
  let g₂ : ℝ → ℝ := fun s ↦
    s * Real.exp (-((5 / 2) * Real.sqrt (Real.log s)) ^ 2 / 2)
  have hg₁_int : IntegrableOn g₁ (Set.Ioi K) :=
    (integrableOn_Ioi_tailCutoff_mul_rpow_neg_mul_exp hk).const_mul (Real.exp (V / 2) * C_G₁)
  have hg₂_int : IntegrableOn g₂ (Set.Ioi K) :=
    integrableOn_Ioi_tailCutoff_mul_exp_neg_sq k
  have hC_nn : 0 ≤ C_G₁ := hTail.nonneg_const
  have hg₁_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ g₁ s := by
    intro s hs_pos
    dsimp [g₁]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hC_nn)
      (mul_nonneg (mul_nonneg hs_pos.le (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le)
  have hb_high : ∫⁻ s in Set.Ioi K, ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ ≤
        ENNReal.ofReal (Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9) := by
    have hpt : ∀ s ∈ Set.Ioi K,
        (∫⁻ x, ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ) ≤ ENNReal.ofReal (g₁ s + g₂ s) := by
      intro s (hs : K < s)
      have hs_pos : 0 < s := hK_pos.trans hs
      let u : ℝ := 5 * σ * Real.sqrt (Real.log s)
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      have hu_ge : 2 * σ ≤ u := by
        have h2 := (two_lt_five_mul_sqrt_log_of_tailCutoff_lt hs).le
        dsimp [u]
        calc
          2 * σ ≤ (5 * Real.sqrt (Real.log s)) * σ := mul_le_mul_of_nonneg_right h2 hσ.le
          _ = 5 * σ * Real.sqrt (Real.log s) := by ring
      have hcc := lintegral_add_compl (μ := normalLocationKernel σ μ)
        (fun x ↦ ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)))
        (measurableSet_Icc (a := -u) (b := u))
      rw [← hcc]
      have h_in : ∫⁻ x in Set.Icc (-u) u,
          ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ ≤ ENNReal.ofReal (g₁ s) := by
        let q : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2 / (2 * σ ^ 2))
        have hq_meas : Measurable q := Continuous.measurable (by dsimp [q]; fun_prop)
        set a : ℝ := s * Real.exp (V / 2) * (1 - cdf G₁ s)
        have ha_nn : 0 ≤ a :=
          mul_nonneg (mul_nonneg hs_pos.le (Real.exp_pos _).le) (sub_nonneg.mpr (cdf_le_one G₁ s))
        calc
          ∫⁻ x in Set.Icc (-u) u,
              ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
              ∂normalLocationKernel σ μ
              ≤ ∫⁻ x in Set.Icc (-u) u, ENNReal.ofReal a * ENNReal.ofReal (q x)
                  ∂gaussianReal μ (σ ^ 2).toNNReal := by
                rw [normalLocationKernel_apply]
                refine setLIntegral_mono' measurableSet_Icc fun x _ ↦ ?_
                rw [← ENNReal.ofReal_mul ha_nn]
                refine ENNReal.ofReal_le_ofReal ?_
                have h1 := normalPosteriorKernel_real_Ioi_le_exp_mul G₁ hG₁ hσ1 s x
                calc
                  s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)
                      ≤ s * (Real.exp (V / 2) * (1 - cdf G₁ s) * q x) :=
                        mul_le_mul_of_nonneg_left h1 hs_pos.le
                  _ = a * q x := by dsimp only [a]; ring
          _ = ENNReal.ofReal a * ∫⁻ x in Set.Icc (-u) u, ENNReal.ofReal (q x)
                ∂gaussianReal μ (σ ^ 2).toNNReal :=
                lintegral_const_mul _ hq_meas.ennreal_ofReal
          _ = ENNReal.ofReal a * ENNReal.ofReal
                (∫ x in Set.Icc (-u) u, q x * gaussianPDFReal μ (σ ^ 2).toNNReal x) := by
                rw [setLIntegral_ofReal_gaussianReal_eq_ofReal hσ measurableSet_Icc hq_meas
                  (fun _ _ ↦ by dsimp [q]; positivity)
                  (integrableOn_Icc_exp_mul_gaussianPDFReal μ σ u)]
          _ ≤ ENNReal.ofReal (s * Real.exp (V / 2) * (C_G₁ * s ^ (-k)) * Real.exp (u / σ)) := by
                rw [← ENNReal.ofReal_mul ha_nn]
                refine ENNReal.ofReal_le_ofReal ?_
                have hIcc := integral_Icc_exp_mul_gaussianPDFReal_le_exp hσ hu_nn hμ
                have hcdf := hTail.one_sub_cdf_le hs_pos
                calc
                  a * ∫ x in Set.Icc (-u) u, q x * gaussianPDFReal μ (σ ^ 2).toNNReal x
                      ≤ a * Real.exp (u / σ) := mul_le_mul_of_nonneg_left hIcc ha_nn
                  _ ≤ s * Real.exp (V / 2) * (C_G₁ * s ^ (-k)) * Real.exp (u / σ) := by
                        dsimp only [a]
                        gcongr
          _ = ENNReal.ofReal (g₁ s) := by
                dsimp only [g₁, u]
                congr 1
                have hu_div : (5 * σ * Real.sqrt (Real.log s)) / σ =
                    5 * Real.sqrt (Real.log s) := by
                  field_simp [hσ.ne']
                rw [hu_div]
                ring
      have h_out : ∫⁻ x in (Set.Icc (-u) u)ᶜ,
          ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ ≤ ENNReal.ofReal (g₂ s) := by
        have hcompl : (Set.Icc (-u) u)ᶜ = {x : ℝ | u < |x|} := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred, not_and_or, not_le, lt_abs]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl,
            fun h ↦ h.elim Or.inr (fun h2 ↦ Or.inl (by linarith))⟩
        have hle : ∫⁻ x in (Set.Icc (-u) u)ᶜ,
            ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
            ∂normalLocationKernel σ μ ≤
              ∫⁻ _ in {x : ℝ | u < |x|}, ENNReal.ofReal s ∂gaussianReal μ (σ ^ 2).toNNReal := by
          rw [hcompl, normalLocationKernel_apply]
          refine setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm)
            fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
          exact mul_le_of_le_one_right hs_pos.le (prob_measureReal_le_one _)
        refine hle.trans ?_
        rw [setLIntegral_const, ENNReal.ofReal_mul hs_pos.le,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
        refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
        have htail := measureReal_abs_gt_gaussianReal_le_exp hσ hμ hu_ge
        have hu2 : u / (2 * σ) = (5 / 2) * Real.sqrt (Real.log s) := by
          dsimp only [u]
          field_simp [hσ.ne']
        rwa [hu2] at htail
      have hg₂_nn : 0 ≤ g₂ s := mul_nonneg hs_pos.le (Real.exp_pos _).le
      rw [ENNReal.ofReal_add (hg₁_nn hs_pos) hg₂_nn]
      exact add_le_add h_in h_out
    have hint_high : ∫ s in Set.Ioi K, (g₁ s + g₂ s) ≤
        Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9 := by
      rw [integral_add hg₁_int hg₂_int]
      have h1 : ∫ s in Set.Ioi K, g₁ s ≤ Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) := by
        dsimp only [g₁]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_Ioi_tailCutoff_mul_rpow_neg_mul_exp_le_div hk) (by positivity)
      have h2 : ∫ s in Set.Ioi K, g₂ s ≤ 8 / 9 :=
        integral_Ioi_tailCutoff_mul_exp_neg_sq_le k
      linarith
    calc
      ∫⁻ s in Set.Ioi K, ∫⁻ x,
          ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ
          ≤ ∫⁻ s in Set.Ioi K, ENNReal.ofReal (g₁ s + g₂ s) :=
            setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ s in Set.Ioi K, (g₁ s + g₂ s)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (f := fun s ↦ g₁ s + g₂ s)
              (hg₁_int.add hg₂_int)]
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : K < s)
            exact add_nonneg (hg₁_nn (hK_pos.trans hs))
              (mul_nonneg (hK_pos.trans hs).le (Real.exp_pos _).le)
      _ ≤ ENNReal.ofReal (Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9) :=
            ENNReal.ofReal_le_ofReal hint_high
  have hK_nn : 0 ≤ K ^ 2 / 2 := by positivity
  have hB_nn : 0 ≤ Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9 :=
    add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC_nn)
      (div_nonneg zero_le_two (sub_pos.mpr hk).le)) (by norm_num)
  have h_sum_eq : (tailCutoff k) ^ 2 / 2 + Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9 =
      K ^ 2 / 2 + (Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9) := by
    dsimp only [K]
    ring
  rw [h_sum_eq, ENNReal.ofReal_add hK_nn hB_nn]
  exact add_le_add hb_low hb_high

/-- Explicit upper-tail half-moment bound in the large-noise regime $\sigma \ge 1$. -/
def upperTailHalfBound (C_G₁ k V : ℝ) : ℝ :=
  (4 + Real.exp (V / 2) * Real.sqrt V) * V +
    ((tailCutoff k) ^ 2 / 2 + Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9)

/-- Defining formula for `upperTailHalfBound`. -/
lemma upperTailHalfBound_def (C_G₁ k V : ℝ) :
    upperTailHalfBound C_G₁ k V =
      (4 + Real.exp (V / 2) * Real.sqrt V) * V +
        ((tailCutoff k) ^ 2 / 2 + Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9) := by
  rfl

/-- Nonnegativity of `upperTailHalfBound C_G₁ k V` when $0 \le C_{G_1}$, $2 < k$, and $0 \le V$. -/
lemma upperTailHalfBound_nonneg {C_G₁ k V : ℝ} (hC : 0 ≤ C_G₁) (hk : 2 < k) (hV : 0 ≤ V) :
    0 ≤ upperTailHalfBound C_G₁ k V := by
  dsimp [upperTailHalfBound]
  have h1 : 0 ≤ (4 + Real.exp (V / 2) * Real.sqrt V) * V := by positivity
  have h2 : 0 ≤ (tailCutoff k) ^ 2 / 2 := by positivity
  have h3 : 0 ≤ Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hC) (div_nonneg zero_le_two (sub_pos.mpr hk).le)
  linarith

private lemma upperTailENNReal_le (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    [IsProbabilityMeasure G₀] {V C_G₁ k : ℝ} (hG₀ : IsCenteredVarLe G₀ V)
    (hG₁ : IsCenteredVarLe G₁ V) (hk : 2 < k) (hTail : HasTwoSidedPowerTail G₁ C_G₁ k)
    {σ : ℝ} (hσ1 : 1 ≤ σ) :
    upperTailENNReal G₁ σ G₀ ≤ ENNReal.ofReal (upperTailHalfBound C_G₁ k V) := by
  unfold upperTailENNReal
  have hmeas : MeasurableSet {μ : ℝ | σ < |μ|} := measurableSet_lt measurable_const measurable_norm
  rw [← lintegral_add_compl _ hmeas]
  have h_large := outer_lintegral_large_signal_le G₁ G₀ hG₀ hG₁ hσ1
  have h_small : ∫⁻ μ in {μ : ℝ | σ < |μ|}ᶜ, (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
      ∂normalLocationKernel σ μ) ∂G₀ ≤
        ENNReal.ofReal ((tailCutoff k) ^ 2 / 2 +
          Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9) := by
    set B : ℝ :=
      (tailCutoff k) ^ 2 / 2 + Real.exp (V / 2) * C_G₁ * (2 / (k - 2)) + 8 / 9
    have h1 : ∫⁻ μ in {μ : ℝ | σ < |μ|}ᶜ, (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
        ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
        ∂normalLocationKernel σ μ) ∂G₀ ≤
          ∫⁻ _ in {μ : ℝ | σ < |μ|}ᶜ, ENNReal.ofReal B ∂G₀ := by
      exact setLIntegral_mono' hmeas.compl fun μ (hμ : ¬ (σ < |μ|)) ↦
        inner_s_lintegral_small_signal_le G₁ hG₁ hk hTail hσ1 (not_lt.mp hμ)
    refine h1.trans ?_
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right zero_le prob_le_one
  rw [upperTailHalfBound_def, ENNReal.ofReal_add
    (mul_nonneg (by positivity) hG₀.nonneg)
    (add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le hTail.nonneg_const)
        (div_nonneg zero_le_two (sub_pos.mpr hk).le))) (by norm_num))]
  exact add_le_add h_large h_small

/-- Tonelli/Fubini upper-tail bound in the large-noise regime $\sigma \ge 1$: under `IsCenteredVarLe
G₀ V`, `IsCenteredVarLe G₁ V`, and `HasTwoSidedPowerTail G₁ C_G₁ k` ($k > 2$), the outer integrand
$x \mapsto \int_0^\infty s\,\mathbb{P}_{G_1}(\theta > s \mid X = x)\,\mathrm{d}s$ is integrable
under `normalMarginalLaw G₀ σ` and
`upperTailSecondMomentTerm G₁ σ G₀ ≤ upperTailHalfBound C_G₁ k V`. -/
theorem upperTailSecondMomentTerm_le (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    [IsProbabilityMeasure G₀] {V C_G₁ k : ℝ} (hG₀ : IsCenteredVarLe G₀ V)
    (hG₁ : IsCenteredVarLe G₁ V) (hk : 2 < k) (hTail : HasTwoSidedPowerTail G₁ C_G₁ k)
    {σ : ℝ} (hσ1 : 1 ≤ σ) :
    Integrable (fun x ↦ ∫ s in Set.Ioi (0 : ℝ),
        s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)) (normalMarginalLaw G₀ σ) ∧
      upperTailSecondMomentTerm G₁ σ G₀ ≤ upperTailHalfBound C_G₁ k V := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  let h : ℝ → ℝ := fun x ↦
    ∫ s in Set.Ioi (0 : ℝ), s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)
  have hh_nn : ∀ x : ℝ, 0 ≤ h x := fun x ↦
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ mul_nonneg hs.le measureReal_nonneg
  have hh_ofReal : ∀ x : ℝ, ENNReal.ofReal (h x) =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)) := by
    intro x
    have hint := integrableOn_Ioi_mul_measureReal_Ioi (integrable_sq_normalPosteriorKernel G₁ σ x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg hs.le measureReal_nonneg
  have hm_prod : Measurable (Function.uncurry fun (x s : ℝ) ↦
      ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦
        q.2 * (normalPosteriorKernel G₁ σ q.1).real (Set.Ioi q.2)) :=
      measurable_snd.mul
        ((measurable_normalPosteriorKernel_real_Ioi G₁ hσ).comp measurable_swap)
    exact h1.ennreal_ofReal
  have hh_meas : Measurable h := by
    have h_eq : h = fun x ↦ (ENNReal.ofReal (h x)).toReal := funext fun x ↦
      (ENNReal.toReal_ofReal (hh_nn x)).symm
    rw [h_eq]
    simp_rw [hh_ofReal]
    have hprod := hm_prod.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    exact hprod.ennreal_toReal
  have htonelli :
      ∫⁻ x, ENNReal.ofReal (h x) ∂normalMarginalLaw G₀ σ = upperTailENNReal G₁ σ G₀ := by
    unfold upperTailENNReal
    rw [normalMarginalLaw_eq_comp G₀ σ,
      Measure.lintegral_bind (normalLocationKernel σ).aemeasurable
        hh_meas.ennreal_ofReal.aemeasurable]
    have hinner : (fun μ : ℝ ↦ ∫⁻ x, ENNReal.ofReal (h x) ∂normalLocationKernel σ μ) =
        fun μ : ℝ ↦ ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x,
          ENNReal.ofReal (s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s))
          ∂normalLocationKernel σ μ := by
      ext μ
      simp_rw [hh_ofReal]
      exact lintegral_lintegral_swap (μ := normalLocationKernel σ μ)
        (ν := volume.restrict (Set.Ioi (0 : ℝ))) hm_prod.aemeasurable
    rw [hinner]
  have hfin : ∫⁻ x, ENNReal.ofReal (h x) ∂normalMarginalLaw G₀ σ ≤
      ENNReal.ofReal (upperTailHalfBound C_G₁ k V) :=
    htonelli.trans_le (upperTailENNReal_le G₁ G₀ hG₀ hG₁ hk hTail hσ1)
  have hh_int : Integrable h (normalMarginalLaw G₀ σ) := by
    refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have henorm : (fun x : ℝ ↦ ‖h x‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (h x) :=
      funext fun x ↦ Real.eNorm_of_nonneg (hh_nn x)
    rw [henorm]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hh_int, ?_⟩
  rw [upperTailSecondMomentTerm_def, ← ENNReal.ofReal_le_ofReal_iff
    (upperTailHalfBound_nonneg hTail.nonneg_const hk hG₀.nonneg),
    ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)]
  exact hfin

end UpperTailDecomposition

/-! ### 3. Main uniform robustness theorem and Bayes risk corollaries -/

section MainTheorem

private lemma posteriorMeanSecondMoment_le_two_mul_upperTail (G₁ G₀ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₀] {V C_G₁ k : ℝ}
    (hG₀ : IsCenteredVarLe G₀ V) (hG₁ : IsCenteredVarLe G₁ V) (hk : 2 < k)
    (hTail : HasTwoSidedPowerTail G₁ C_G₁ k) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    posteriorMeanSecondMoment G₁ σ G₀ ≤ 4 * upperTailHalfBound C_G₁ k V := by
  have : IsProbabilityMeasure (G₁.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (G₀.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hpos := upperTailSecondMomentTerm_le G₁ G₀ hG₀ hG₁ hk hTail hσ1
  have hneg := upperTailSecondMomentTerm_le (G₁.map Neg.neg) (G₀.map Neg.neg)
    hG₀.map_neg hG₁.map_neg hk hTail.map_neg hσ1
  have hmap : normalMarginalLaw (G₀.map Neg.neg) σ = (normalMarginalLaw G₀ σ).map Neg.neg :=
    normalMarginalLaw_map_neg G₀ σ
  have hneg_int_map : Integrable (fun y ↦ ∫ s in Set.Ioi (0 : ℝ),
      s * (normalPosteriorKernel (G₁.map Neg.neg) σ y).real (Set.Ioi s))
      ((normalMarginalLaw G₀ σ).map Neg.neg) :=
    hmap ▸ hneg.1
  let f₁ : ℝ → ℝ := fun x ↦
    ∫ s in Set.Ioi (0 : ℝ), s * (normalPosteriorKernel G₁ σ x).real (Set.Ioi s)
  let f₂ : ℝ → ℝ := fun x ↦
    ∫ s in Set.Ioi (0 : ℝ), s * (normalPosteriorKernel (G₁.map Neg.neg) σ (-x)).real (Set.Ioi s)
  have hf₂_eq : ∫ x, f₂ x ∂normalMarginalLaw G₀ σ =
      upperTailSecondMomentTerm (G₁.map Neg.neg) σ (G₀.map Neg.neg) := by
    rw [upperTailSecondMomentTerm_def, hmap,
      integral_map measurable_neg.aemeasurable hneg_int_map.aestronglyMeasurable]
  have hf₂_int : Integrable f₂ (normalMarginalLaw G₀ σ) :=
    (integrable_map_measure hneg_int_map.aestronglyMeasurable measurable_neg.aemeasurable).mp
      hneg_int_map
  have hpt : ∀ x : ℝ, (normalPosteriorMean G₁ σ x) ^ 2 ≤ 2 * (f₁ x + f₂ x) := by
    intro x
    set ν : Measure ℝ := normalPosteriorKernel G₁ σ x
    have hsq_int : Integrable (fun θ : ℝ ↦ θ ^ 2) ν := integrable_sq_normalPosteriorKernel G₁ σ x
    have hlp : MemLp id 2 ν :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hsq_int
    have hvar : 0 ≤ variance id ν := variance_nonneg id ν
    rw [variance_eq_sub hlp] at hvar
    simp only [Pi.pow_apply, id_eq] at hvar
    rw [integral_id_normalPosteriorKernel] at hvar
    have h_jensen : (normalPosteriorMean G₁ σ x) ^ 2 ≤ ∫ θ, θ ^ 2 ∂ν := by
      dsimp only [ν] at hvar
      linarith
    rw [integral_sq_eq_two_mul_add_upper_lower hsq_int] at h_jensen
    have h_low_eq : ∫ s in Set.Ioi (0 : ℝ), s * ν.real (Set.Iio (-s)) = f₂ x := by
      dsimp only [ν, f₂]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [normalPosteriorKernel_map_neg,
        map_measureReal_apply measurable_neg measurableSet_Ioi,
        show Neg.neg ⁻¹' Set.Ioi s = Set.Iio (-s) by ext θ; simp]
    rw [h_low_eq] at h_jensen
    exact h_jensen
  have h_int_sq : Integrable (fun x ↦ (normalPosteriorMean G₁ σ x) ^ 2) (normalMarginalLaw G₀ σ) :=
    integrable_sq_normalPosteriorMean G₁ G₀ hG₁ hG₀.memLp_two σ
  have hmono : posteriorMeanSecondMoment G₁ σ G₀ ≤
      ∫ x, 2 * (f₁ x + f₂ x) ∂normalMarginalLaw G₀ σ := by
    rw [posteriorMeanSecondMoment_def]
    exact integral_mono h_int_sq ((hpos.1.add hf₂_int).const_mul 2) hpt
  rw [integral_const_mul, integral_add hpos.1 hf₂_int, hf₂_eq] at hmono
  have hpos_le : ∫ x, f₁ x ∂normalMarginalLaw G₀ σ ≤ upperTailHalfBound C_G₁ k V := hpos.2
  have hneg_le : upperTailSecondMomentTerm (G₁.map Neg.neg) σ (G₀.map Neg.neg) ≤
      upperTailHalfBound C_G₁ k V := hneg.2
  linarith

/-- Explicit scale-free uniform upper bound $Q(C_{G_1}, k, V)$ on
$\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2]$, depending solely on $(C_{G_1}, k, V)$:
$$Q(C_{G_1}, k, V) = \max\bigl(6 V + 4,\; 4\,\mathrm{upperTailHalfBound}(C_{G_1}, k, V)\bigr).$$
-/
def robustPosteriorMeanBound (C_G₁ k V : ℝ) : ℝ :=
  max (6 * V + 4) (4 * upperTailHalfBound C_G₁ k V)

/-- Defining formula for `robustPosteriorMeanBound`. -/
lemma robustPosteriorMeanBound_def (C_G₁ k V : ℝ) :
    robustPosteriorMeanBound C_G₁ k V =
      max (6 * V + 4) (4 * upperTailHalfBound C_G₁ k V) := by
  rfl

/-- Nonnegativity of `robustPosteriorMeanBound C_G₁ k V` when $0 \le V$. -/
lemma robustPosteriorMeanBound_nonneg (C_G₁ k : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ robustPosteriorMeanBound C_G₁ k V := by
  rw [robustPosteriorMeanBound_def]
  exact le_max_of_le_left (by linarith)

/-- **Uniform robustness bound (explicit constant form of Theorem 1)**:
for any $k > 2$, any $C_{G_1}, V \in \mathbb{R}$, any probability priors $G_0, G_1$ on $\mathbb{R}$
having mean zero and variance bounded by $V$ (`IsCenteredVarLe G₀ V` and `IsCenteredVarLe G₁ V`),
any two-sided polynomial tail bound `HasTwoSidedPowerTail G₁ C_G₁ k`, and any noise scale
$\sigma \in \mathbb{R}$,
$$\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2] \le
\mathrm{robustPosteriorMeanBound}\;C_{G_1}\;k\;V.$$ -/
theorem posteriorMeanSecondMoment_le_robustPosteriorMeanBound (G₁ G₀ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₀] {V C_G₁ k : ℝ}
    (hG₀ : IsCenteredVarLe G₀ V) (hG₁ : IsCenteredVarLe G₁ V) (hk : 2 < k)
    (hTail : HasTwoSidedPowerTail G₁ C_G₁ k) (σ : ℝ) :
    posteriorMeanSecondMoment G₁ σ G₀ ≤ robustPosteriorMeanBound C_G₁ k V := by
  by_cases hσ_lt : σ ^ 2 < 1
  · have hsmall := posteriorMeanSecondMoment_le_six_mul_add_four_mul_sq G₁ G₀ hG₀ hG₁ σ
    exact le_max_of_le_left (by linarith)
  · have hσ_ge : 1 ≤ σ ^ 2 := not_lt.mp hσ_lt
    have habs_ge : 1 ≤ |σ| := by
      nlinarith [sq_abs σ, abs_nonneg σ]
    rcases le_total 0 σ with hσ_nn | hσ_np
    · rw [abs_of_nonneg hσ_nn] at habs_ge
      exact le_max_of_le_right
        (posteriorMeanSecondMoment_le_two_mul_upperTail G₁ G₀ hG₀ hG₁ hk hTail habs_ge)
    · rw [abs_of_nonpos hσ_np] at habs_ge
      rw [← posteriorMeanSecondMoment_neg_sigma]
      exact le_max_of_le_right
        (posteriorMeanSecondMoment_le_two_mul_upperTail G₁ G₀ hG₀ hG₁ hk hTail habs_ge)

/-- **Main Theorem**: suppose $k > 2$. There exists a finite constant $Q$
depending solely on $(C_{G_1}, k, V)$ such that, uniformly for all centered bounded-variance
probability priors $(G_0, G_1)$ with variances at most $V$ and all $\sigma \in \mathbb{R}$, whenever
$G_1$ satisfies the two-sided polynomial tail bound `HasTwoSidedPowerTail G₁ C_G₁ k`,
$$\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2] \le Q.$$ -/
theorem exists_uniform_bound_posteriorMeanSecondMoment {k : ℝ} (hk : 2 < k) (C_G₁ V : ℝ) :
    ∃ Q : ℝ, ∀ (G₀ G₁ : Measure ℝ) [IsProbabilityMeasure G₀] [IsProbabilityMeasure G₁] (σ : ℝ),
      IsCenteredVarLe G₀ V → IsCenteredVarLe G₁ V → HasTwoSidedPowerTail G₁ C_G₁ k →
        posteriorMeanSecondMoment G₁ σ G₀ ≤ Q :=
  ⟨robustPosteriorMeanBound C_G₁ k V, fun G₀ G₁ _ _ σ hG₀ hG₁ hTail ↦
    posteriorMeanSecondMoment_le_robustPosteriorMeanBound G₁ G₀ hG₀ hG₁ hk hTail σ⟩

/-- **Moment-based specialization of Theorem 1**: if $k > 2$ and $G_1$ has
finite absolute $k$-th moment $\int |\theta|^k\,\mathrm{d}G_1(\theta) < m$, then
$\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2] \le
\mathrm{robustPosteriorMeanBound}\;m\;k\;V$ uniformly over all $(G_0, G_1)$ and $\sigma \in
\mathbb{R}$. -/
theorem exists_uniform_bound_posteriorMeanSecondMoment_of_moment {k : ℝ} (hk : 2 < k) (m V : ℝ) :
    ∃ Q : ℝ, ∀ (G₀ G₁ : Measure ℝ) [IsProbabilityMeasure G₀] [IsProbabilityMeasure G₁] (σ : ℝ),
      IsCenteredVarLe G₀ V → IsCenteredVarLe G₁ V →
        Integrable (fun θ : ℝ ↦ |θ| ^ k) G₁ → (∫ θ, |θ| ^ k ∂G₁ < m) →
        posteriorMeanSecondMoment G₁ σ G₀ ≤ Q := by
  refine ⟨robustPosteriorMeanBound m k V, fun G₀ G₁ _ _ σ hG₀ hG₁ hint hm ↦ ?_⟩
  have hTail := hasTwoSidedPowerTail_of_integral_abs_rpow_lt (zero_lt_two.trans hk) hint hm
  exact posteriorMeanSecondMoment_le_robustPosteriorMeanBound G₁ G₀ hG₀ hG₁ hk hTail σ

/-- **Explicit scale-free Bayes risk bound under prior disagreement**: for any $k > 2$, any
centered bounded-variance probability priors $(G_0, G_1)$ with variances at most $V$, any
two-sided polynomial tail bound `HasTwoSidedPowerTail G₁ C_G₁ k`, and any noise scale
$\sigma \in \mathbb{R}$,
$$R(G_1, \sigma; G_0) \le 2 V + 2\,\mathrm{robustPosteriorMeanBound}\;C_{G_1}\;k\;V.$$ -/
theorem disagreementBayesRisk_le_two_mul_var_add_robustPosteriorMeanBound (G₁ G₀ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₀] {V C_G₁ k : ℝ}
    (hG₀ : IsCenteredVarLe G₀ V) (hG₁ : IsCenteredVarLe G₁ V) (hk : 2 < k)
    (hTail : HasTwoSidedPowerTail G₁ C_G₁ k) (σ : ℝ) :
    disagreementBayesRisk G₁ σ G₀ ≤ 2 * V + 2 * robustPosteriorMeanBound C_G₁ k V := by
  have hint := integrable_sq_normalPosteriorMean G₁ G₀ hG₁ hG₀.memLp_two σ
  have hrisk := disagreementBayesRisk_le_two_mul_var_add G₁ G₀ hG₀ σ hint
  have hsm := posteriorMeanSecondMoment_le_robustPosteriorMeanBound G₁ G₀ hG₀ hG₁ hk hTail σ
  linarith

/-- **Uniform Bayes risk robustness theorem**: for any $k > 2$ and $C_{G_1}, V \in \mathbb{R}$,
there exists a finite constant $R_{\max}$ depending solely on $(C_{G_1}, k, V)$ such that
$R(G_1, \sigma; G_0) \le R_{\max}$ uniformly over all $(G_0, G_1)$ and $\sigma \in \mathbb{R}$. -/
theorem exists_uniform_bound_disagreementBayesRisk {k : ℝ} (hk : 2 < k) (C_G₁ V : ℝ) :
    ∃ R_max : ℝ, ∀ (G₀ G₁ : Measure ℝ) [IsProbabilityMeasure G₀] [IsProbabilityMeasure G₁] (σ : ℝ),
      IsCenteredVarLe G₀ V → IsCenteredVarLe G₁ V → HasTwoSidedPowerTail G₁ C_G₁ k →
        disagreementBayesRisk G₁ σ G₀ ≤ R_max :=
  ⟨2 * V + 2 * robustPosteriorMeanBound C_G₁ k V, fun G₀ G₁ _ _ σ hG₀ hG₁ hTail ↦
    disagreementBayesRisk_le_two_mul_var_add_robustPosteriorMeanBound G₁ G₀ hG₀ hG₁ hk hTail σ⟩

/-- Version-invariant `condDistrib` formulation of Theorem 1 for nonzero
noise $\sigma \neq 0$: the uniform scale-free bound holds directly for the posterior mean
associated to any regular conditional distribution
`condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ)`. -/
theorem exists_uniform_bound_posteriorMeanSecondMoment_condDistrib {k : ℝ} (hk : 2 < k)
    (C_G₁ V : ℝ) :
    ∃ Q : ℝ, ∀ (G₀ G₁ : Measure ℝ) [IsProbabilityMeasure G₀] [IsProbabilityMeasure G₁]
      {σ : ℝ}, σ ≠ 0 → IsCenteredVarLe G₀ V → IsCenteredVarLe G₁ V →
        HasTwoSidedPowerTail G₁ C_G₁ k →
        (∫ x, (∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ) x) ^ 2
          ∂normalMarginalLaw G₀ σ) ≤ Q := by
  refine ⟨robustPosteriorMeanBound C_G₁ k V, fun G₀ G₁ _ _ σ hσ hG₀ hG₁ hTail ↦ ?_⟩
  rw [← posteriorMeanSecondMoment_eq_condDistrib G₁ G₀ hσ]
  exact posteriorMeanSecondMoment_le_robustPosteriorMeanBound G₁ G₀ hG₀ hG₁ hk hTail σ

/-- Version-invariant `condDistrib` formulation of the uniform scale-free Bayes risk bound for
nonzero noise $\sigma \neq 0$. -/
theorem exists_uniform_bound_disagreementBayesRisk_condDistrib {k : ℝ} (hk : 2 < k)
    (C_G₁ V : ℝ) :
    ∃ R_max : ℝ, ∀ (G₀ G₁ : Measure ℝ) [IsProbabilityMeasure G₀] [IsProbabilityMeasure G₁]
      {σ : ℝ}, σ ≠ 0 → IsCenteredVarLe G₀ V → IsCenteredVarLe G₁ V →
        HasTwoSidedPowerTail G₁ C_G₁ k →
        (∫ p, ((∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ) p.2) - p.1) ^ 2
          ∂(G₀ ⊗ₘ normalLocationKernel σ)) ≤ R_max := by
  refine ⟨2 * V + 2 * robustPosteriorMeanBound C_G₁ k V, fun G₀ G₁ _ _ σ hσ hG₀ hG₁ hTail ↦ ?_⟩
  rw [← disagreementBayesRisk_eq_condDistrib G₁ G₀ hσ]
  exact disagreementBayesRisk_le_two_mul_var_add_robustPosteriorMeanBound G₁ G₀ hG₀ hG₁ hk hTail σ

end MainTheorem

/-! ### 4. Heavy-tailed intended-domain verification on Student's t(4) -/

section HeavyTailedBenchmark

/-- Student's $t$ distribution with $\nu = 4$ degrees of freedom is a probability measure with mean
zero and variance $2$, hence satisfies `IsCenteredVarLe (studentTMeasure 4) 2` while having
infinite fourth moment (`not_integrable_pow_four_studentTMeasure_four`). -/
theorem isCenteredVarLe_studentTMeasure_four :
    IsCenteredVarLe (TauCeti.Probability.studentTMeasure 4) 2 := by
  have hν : (0 : ℝ) < 4 := by norm_num
  have h2 : (2 : ℝ) < 4 := by norm_num
  have hlp : MemLp id 2 (TauCeti.Probability.studentTMeasure 4) :=
    (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff hν 2).mpr h2
  have hm : ∫ θ, θ ∂TauCeti.Probability.studentTMeasure 4 = 0 :=
    TauCeti.Probability.integral_id_studentTMeasure 4
  have hv : variance id (TauCeti.Probability.studentTMeasure 4) ≤ 2 := by
    rw [TauCeti.Probability.variance_id_studentTMeasure h2]
    norm_num
  exact isCenteredVarLe_iff.mpr ⟨hlp, hm, hv⟩

private lemma gaussianReal_zero_one_ne_studentTMeasure_four :
    gaussianReal 0 1 ≠ TauCeti.Probability.studentTMeasure 4 := by
  intro h
  have h4 : Integrable (fun θ : ℝ ↦ θ ^ 4) (gaussianReal 0 1) := by
    have hmem : MemLp id 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
    have hnp : Integrable (fun θ : ℝ ↦ ‖θ‖ ^ 4) (gaussianReal 0 1) :=
      hmem.integrable_norm_pow (by norm_num)
    refine hnp.congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h] at h4
  exact not_integrable_pow_four_studentTMeasure_four h4

/-- Non-degenerate joint-hypothesis witness for Lemma 1 and Theorem 1: the distinct priors
$G_0 = \mathcal{N}(0, 1)$ and $G_1 = t_4$ (`TauCeti.Probability.studentTMeasure 4`) are both
centered probability measures with variance at most $2$, $G_1$ satisfies the polynomial tail
condition `HasTwoSidedPowerTail G₁ 3 4` with $k = 4 > 2$, and $G_1$ has infinite fourth moment
(confirming $G_0 \neq G_1$ and genuine heavy-tailed disagreement). -/
theorem exists_disagreeing_priors_satisfying_hypotheses :
    ∃ (G₀ G₁ : Measure ℝ), IsProbabilityMeasure G₀ ∧ IsProbabilityMeasure G₁ ∧ G₀ ≠ G₁ ∧
      IsCenteredVarLe G₀ 2 ∧ IsCenteredVarLe G₁ 2 ∧ HasTwoSidedPowerTail G₁ 3 4 ∧
      ¬ Integrable (fun θ : ℝ ↦ θ ^ 4) G₁ :=
  ⟨gaussianReal 0 1, TauCeti.Probability.studentTMeasure 4, inferInstance,
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num),
    gaussianReal_zero_one_ne_studentTMeasure_four, isCenteredVarLe_gaussianReal (by norm_num),
    isCenteredVarLe_studentTMeasure_four, hasTwoSidedPowerTail_studentTMeasure_four,
    not_integrable_pow_four_studentTMeasure_four⟩

/-- Non-degenerate joint-hypothesis witness for the moment specialization
`exists_uniform_bound_posteriorMeanSecondMoment_of_moment` at $k = 3 > 2$: $G_0 = \mathcal{N}(0, 1)$
and $G_1 = t_4$ satisfy all moment hypotheses with finite third absolute moment and divergent
fourth moment. -/
theorem exists_disagreeing_priors_satisfying_moment_hypotheses :
    ∃ (G₀ G₁ : Measure ℝ) (m : ℝ), IsProbabilityMeasure G₀ ∧ IsProbabilityMeasure G₁ ∧ G₀ ≠ G₁ ∧
      IsCenteredVarLe G₀ 2 ∧ IsCenteredVarLe G₁ 2 ∧
      Integrable (fun θ : ℝ ↦ |θ| ^ (3 : ℝ)) G₁ ∧ (∫ θ, |θ| ^ (3 : ℝ) ∂G₁ < m) :=
  ⟨gaussianReal 0 1, TauCeti.Probability.studentTMeasure 4,
    (∫ θ, |θ| ^ (3 : ℝ) ∂TauCeti.Probability.studentTMeasure 4) + 1,
    inferInstance, TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num),
    gaussianReal_zero_one_ne_studentTMeasure_four, isCenteredVarLe_gaussianReal (by norm_num),
    isCenteredVarLe_studentTMeasure_four, integrable_abs_rpow_three_studentTMeasure_four,
    lt_add_one _⟩

/-- Non-vacuous heavy-tailed instantiation of Theorem 1: when $G_0 = \mathcal{N}(0, 1)$ and
$G_1 = t_4$ (`TauCeti.Probability.studentTMeasure 4`), both priors satisfy `IsCenteredVarLe G 2`
and $G_1$ satisfies `HasTwoSidedPowerTail G₁ 3 4` (with infinite fourth and exponential moments),
yielding the scale-free bound `posteriorMeanSecondMoment (studentTMeasure 4) σ (gaussianReal 0 1) ≤
robustPosteriorMeanBound 3 4 2` for every $\sigma \in \mathbb{R}$. -/
theorem posteriorMeanSecondMoment_studentTMeasure_four_le (σ : ℝ) :
    posteriorMeanSecondMoment (TauCeti.Probability.studentTMeasure 4) σ (gaussianReal 0 1) ≤
      robustPosteriorMeanBound 3 4 2 := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 4) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  exact posteriorMeanSecondMoment_le_robustPosteriorMeanBound
    (TauCeti.Probability.studentTMeasure 4) (gaussianReal 0 1)
    (isCenteredVarLe_gaussianReal (by norm_num)) isCenteredVarLe_studentTMeasure_four
    (by norm_num) hasTwoSidedPowerTail_studentTMeasure_four σ

/-- Scale-free Bayes risk bound for $G_0 = \mathcal{N}(0, 1)$ and $G_1 = t_4$ uniformly over all
$\sigma \in \mathbb{R}$: $R(t_4, \sigma; \mathcal{N}(0, 1)) \le
4 + 2\,\mathrm{robustPosteriorMeanBound}\;3\;4\;2$. -/
theorem disagreementBayesRisk_studentTMeasure_four_le (σ : ℝ) :
    disagreementBayesRisk (TauCeti.Probability.studentTMeasure 4) σ (gaussianReal 0 1) ≤
      4 + 2 * robustPosteriorMeanBound 3 4 2 := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 4) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have h := disagreementBayesRisk_le_two_mul_var_add_robustPosteriorMeanBound
    (TauCeti.Probability.studentTMeasure 4) (gaussianReal 0 1)
    (isCenteredVarLe_gaussianReal (by norm_num)) isCenteredVarLe_studentTMeasure_four
    (by norm_num) hasTwoSidedPowerTail_studentTMeasure_four σ
  linarith

end HeavyTailedBenchmark

end Papers.arxiv_2303_08653

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.BlockGibbs
public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2308_11660.BayesianInference
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Metropolis–Hastings-within-Gibbs Algorithm, Burn-in, and Empirical HPD Credible Intervals

Formalizes Section 6.1 (*M-H Algorithm*) of K. K. Anakha and V. M. Chacko, *Type I-Type II
Mixture Censoring Scheme for Lifetime Data Analysis* (`arXiv:2308.11660v1`,
`mixture.tex:321-332`):

1. **Positive-supported truncated normal proposal (§6.1 Step 2, `mixture.tex:326`)**:
   - Normalized positive-half-line truncated normal proposal density `truncNormalProposal v σ ψ`
     ($N(\sigma, v)$ restricted to $\psi > 0$, specializing to $N(\gamma^{0}, 1)$ at $v = 1$),
     positivity of `(gaussianReal σ v).real (Ioi 0)`, joint measurability, unit integral, and
     Markov proposal kernel `truncNormalProposalKernel v`.
2. **Metropolis–Hastings acceptance ratio, uniform sampling, and 1D $\gamma$-kernel (§6.1 Step 3,
   `mixture.tex:327`)**:
   - Real-valued acceptance/rejection probabilities `mhAcceptanceProb` and `mhRejectionProb`,
     detailed-balance flux symmetry `mhAcceptanceProb_detailed_balance`, equivalence between the
     conditional Eq. (12) acceptance ratio and the joint Eq. (8) acceptance ratio for $\delta > 0$,
     and the 1D M–H Markov kernel `weibullGammaMHKernel` reversible and invariant with respect to
     `weibullCondPosteriorGammaMeasure`, plus exact pushforward equivalence of
     `ProbabilityTheory.acceptRejectStep` against `TauCeti.Probability.uniformMeasure 0 1`.
3. **2D Metropolis–Hastings-within-Gibbs kernel and $N$-step sweeps (§6.1 Steps 2–5,
   `mixture.tex:325-329`)**:
   - Coordinate-block M–H kernel `weibullGammaUpdateKernel` (`γ` update keeping `δ` fixed), proven
     Markov, `acceptRejectStep`-realizable, reversible, and invariant for
     `weibullJointPosteriorMeasure`.
   - Conditional Gamma Gibbs kernel `weibullDeltaUpdateKernel` (`δ` update drawn from
     `weibullCondPosteriorDeltaKernel` given `γ`), proven Markov and invariant for
     `weibullJointPosteriorMeasure`.
   - Full sequential sweep `weibullMHGibbsKernel` via `ProbabilityTheory.kernelScan` and $N$-sweep
     chain `weibullMHGibbsSweeps N`, both proven Markov and
     `weibullJointPosteriorMeasure`-invariant.
4. **Burn-in truncation and Chen–Shao shortest empirical HPD credible intervals
   (`mixture.tex:331`)**:
   - Post-burn-in chain extraction `postBurnInSample M N θ` ($i = M + 1, \dots, N$), ordered sample
     `postBurnInOrderStat` via `TauCeti.orderStatistic`, empirical measure
     `postBurnInEmpiricalMeasure` via `TauCeti.Probability.empiricalMeasureOfFintype`, shortest
     $(1 - \alpha)$-coverage interval `empiricalHPDInterval`, `ProbabilityTheory.IsCredibleSet`
     certification, and global minimum-width optimality across all closed intervals achieving
     coverage $\ge 1 - \alpha$.

## Main declarations

- `Papers.arxiv_2308_11660.truncNormalProposal`,
  `Papers.arxiv_2308_11660.truncNormalProposalKernel`,
  `Papers.arxiv_2308_11660.isMarkovKernel_truncNormalProposalKernel`
- `Papers.arxiv_2308_11660.mhAcceptanceProb`,
  `Papers.arxiv_2308_11660.mhRejectionProb`,
  `Papers.arxiv_2308_11660.mhAcceptanceProb_detailed_balance`,
  `Papers.arxiv_2308_11660.weibullGammaMHKernel`,
  `Papers.arxiv_2308_11660.invariant_weibullGammaMHKernel`
- `Papers.arxiv_2308_11660.weibullGammaUpdateKernel`,
  `Papers.arxiv_2308_11660.isReversible_weibullGammaUpdateKernel`,
  `Papers.arxiv_2308_11660.weibullDeltaUpdateKernel`,
  `Papers.arxiv_2308_11660.invariant_weibullDeltaUpdateKernel`,
  `Papers.arxiv_2308_11660.weibullMHGibbsKernel`,
  `Papers.arxiv_2308_11660.weibullMHGibbsSweeps`,
  `Papers.arxiv_2308_11660.invariant_weibullMHGibbsSweeps`
- `Papers.arxiv_2308_11660.postBurnInSample`,
  `Papers.arxiv_2308_11660.postBurnInOrderStat`,
  `Papers.arxiv_2308_11660.postBurnInEmpiricalMeasure`,
  `Papers.arxiv_2308_11660.empiricalHPDInterval`,
  `Papers.arxiv_2308_11660.isCredibleSet_empiricalHPDInterval`,
  `Papers.arxiv_2308_11660.empiricalHPDInterval_min_width`

## Source correspondence

- `mixture.tex:326` (§6.1 Step 2, positive truncated normal proposal $N(\gamma^0, 1)$,
  $\gamma > 0$):
  `truncNormalProposal`, `gaussianReal_Ioi_pos`, `lintegral_truncNormalProposal_eq_one`,
  `truncNormalProposalKernel`, `isMarkovKernel_truncNormalProposalKernel`.
- `mixture.tex:327` (§6.1 Step 3, Uniform$(0, 1)$ accept–reject rule and probabilities):
  `mhAcceptanceProb`, `mhRejectionProb`, `mhAcceptanceProb_eq_mhAcceptProb`,
  `mhAcceptanceProb_detailed_balance`, `mhAcceptanceProb_condGamma_eq_joint`,
  `weibullGammaMHKernel`, `isMarkovKernel_weibullGammaMHKernel`, `invariant_weibullGammaMHKernel`,
  `map_acceptRejectStep_weibullGammaMHKernel`.
- `mixture.tex:325-329` (§6.1 Steps 1–5, 2D M–H-within-Gibbs kernel and $N$-step chain):
  `gammaBlockProposal`, `gammaBlockAcceptProb`, `weibullGammaUpdateKernel`,
  `isReversible_weibullGammaUpdateKernel`, `invariant_weibullGammaUpdateKernel`,
  `weibullDeltaUpdateKernel`, `invariant_weibullDeltaUpdateKernel`, `weibullMHGibbsKernel`,
  `invariant_weibullMHGibbsKernel`, `weibullMHGibbsSweeps`, `invariant_weibullMHGibbsSweeps`.
- `mixture.tex:331` (burn-in exclusion of first $M$ samples and shortest empirical $100(1-\alpha)\%$
  HPD credible interval): `postBurnInSample`, `postBurnInOrderStat`,
  `monotone_postBurnInOrderStat`, `postBurnInEmpiricalMeasure`,
  `postBurnInEmpiricalMeasure_eq_orderStat`, `hpdWindowCount`, `empiricalHPDLower`,
  `empiricalHPDUpper`, `empiricalHPDInterval`, `empiricalMeasure_empiricalHPDInterval_ge`,
  `isCredibleSet_empiricalHPDInterval`, `empiricalHPDInterval_min_width`.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Positive-Supported Truncated Normal Proposal (§6.1 Step 2) -/

section TruncatedNormalProposal

/-- For any mean $\sigma \in \mathbb{R}$ and nonzero variance $v \ne 0$, the normal distribution
`gaussianReal σ v` assigns strictly positive probability to $(0, \infty)$. -/
theorem gaussianReal_Ioi_pos (σ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < gaussianReal σ v (Ioi (0 : ℝ)) := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hvol : (volume : Measure ℝ) (Ioi (0 : ℝ)) = 0 :=
    gaussianReal_absolutelyContinuous' σ hv h0
  rw [Real.volume_Ioi] at hvol
  exact ENNReal.top_ne_zero hvol

/-- Positive real-valued mass `(gaussianReal σ v).real (Ioi 0)` for nonzero variance $v \ne 0$. -/
private lemma gaussianReal_real_Ioi_pos (σ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < (gaussianReal σ v).real (Ioi (0 : ℝ)) :=
  ENNReal.toReal_pos (gaussianReal_Ioi_pos σ hv).ne' (measure_ne_top _ _)

/-- **Step 2 (`mixture.tex:326`)**: the positive-half-line truncated normal proposal density
$g(\psi \mid \sigma) = \phi_{N(\sigma, v)}(\psi) / \mathbb{P}_{N(\sigma, v)}(Z > 0)$ for
$\psi > 0$, vanishing for $\psi \le 0$ (the paper sets $v = 1$). -/
@[expose] noncomputable def truncNormalProposal (v : ℝ≥0) (σ ψ : ℝ) : ℝ :=
  if 0 < ψ then gaussianPDFReal σ v ψ / (gaussianReal σ v).real (Ioi 0) else 0

/-- Definitional expansion of `truncNormalProposal`. -/
theorem truncNormalProposal_def (v : ℝ≥0) (σ ψ : ℝ) :
    truncNormalProposal v σ ψ =
      if 0 < ψ then gaussianPDFReal σ v ψ / (gaussianReal σ v).real (Ioi 0) else 0 := rfl

/-- Evaluation of `truncNormalProposal` for $\psi > 0$. -/
theorem truncNormalProposal_of_pos (v : ℝ≥0) (σ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    truncNormalProposal v σ ψ = gaussianPDFReal σ v ψ / (gaussianReal σ v).real (Ioi 0) :=
  ite_eq_left hψ

/-- `truncNormalProposal` vanishes for $\psi \le 0$. -/
theorem truncNormalProposal_of_nonpos (v : ℝ≥0) (σ : ℝ) {ψ : ℝ} (hψ : ψ ≤ 0) :
    truncNormalProposal v σ ψ = 0 :=
  ite_eq_right (not_lt.mpr hψ)

/-- Nonnegativity of `truncNormalProposal`. -/
theorem truncNormalProposal_nonneg (v : ℝ≥0) (σ ψ : ℝ) : 0 ≤ truncNormalProposal v σ ψ := by
  rw [truncNormalProposal_def]
  split_ifs
  · exact div_nonneg (gaussianPDFReal_nonneg σ v ψ) measureReal_nonneg
  · exact le_rfl

/-- Strict positivity of `truncNormalProposal` for $\psi > 0$ and nonzero variance $v \ne 0$. -/
theorem truncNormalProposal_pos {v : ℝ≥0} (hv : v ≠ 0) (σ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    0 < truncNormalProposal v σ ψ := by
  rw [truncNormalProposal_of_pos v σ hψ]
  exact div_pos (gaussianPDFReal_pos σ v ψ hv) (gaussianReal_real_Ioi_pos σ hv)

/-- Joint measurability of `truncNormalProposal v` in
$(\sigma, \psi) \in \mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_truncNormalProposal (v : ℝ≥0) :
    Measurable (Function.uncurry (truncNormalProposal v)) := by
  have hcond : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hpdf : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 v p.2) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hnorm : Measurable (fun σ : ℝ ↦ (gaussianReal σ v).real (Ioi (0 : ℝ))) :=
    ((Measure.measurable_coe measurableSet_Ioi).comp
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))).ennreal_toReal
  refine Measurable.ite hcond (hpdf.div (hnorm.comp measurable_fst)) measurable_const

/-- The `ENNReal`-lifted truncated normal proposal density integrates to $1$ against Lebesgue
measure for every current state $\sigma \in \mathbb{R}$ and nonzero variance $v \ne 0$. -/
theorem lintegral_truncNormalProposal_eq_one {v : ℝ≥0} (hv : v ≠ 0) (σ : ℝ) :
    (∫⁻ ψ : ℝ, ENNReal.ofReal (truncNormalProposal v σ ψ)) = 1 := by
  set Z := (gaussianReal σ v).real (Ioi (0 : ℝ))
  have hZ_pos : 0 < Z := gaussianReal_real_Ioi_pos σ hv
  have hZ_enn : ENNReal.ofReal Z = gaussianReal σ v (Ioi (0 : ℝ)) := ofReal_measureReal
  have hfun : (fun ψ : ℝ ↦ ENNReal.ofReal (truncNormalProposal v σ ψ)) =
      (Ioi (0 : ℝ)).indicator (fun ψ ↦ ENNReal.ofReal Z⁻¹ * gaussianPDF σ v ψ) := by
    ext ψ
    by_cases hψ : 0 < ψ
    · rw [Set.indicator_of_mem hψ, truncNormalProposal_of_pos v σ hψ, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), gaussianPDF_def]
    · rw [Set.indicator_of_notMem hψ, truncNormalProposal_of_nonpos v σ (not_lt.mp hψ),
        ENNReal.ofReal_zero]
  rw [hfun, lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul _ (measurable_gaussianPDF _ _), ← gaussianReal_apply σ hv (Ioi 0),
    ← hZ_enn, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne',
    ENNReal.ofReal_one]

/-- Markov proposal kernel on $\mathbb{R}$ induced by `truncNormalProposal v` (`mixture.tex:326`).
-/
noncomputable def truncNormalProposalKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  proposalDensityKernel volume (fun σ ψ ↦ ENNReal.ofReal (truncNormalProposal v σ ψ))

/-- Pointwise evaluation of `truncNormalProposalKernel`. -/
@[simp]
theorem truncNormalProposalKernel_apply (v : ℝ≥0) (σ : ℝ) :
    truncNormalProposalKernel v σ =
      volume.withDensity (fun ψ ↦ ENNReal.ofReal (truncNormalProposal v σ ψ)) := by
  change proposalDensityKernel volume
    (fun σ ψ ↦ ENNReal.ofReal (truncNormalProposal v σ ψ)) σ = _
  rw [proposalDensityKernel_apply volume (measurable_truncNormalProposal v).ennreal_ofReal σ]

/-- For nonzero variance $v \ne 0$ (in particular $v = 1$ in Step 2 of `mixture.tex:326`),
`truncNormalProposalKernel v` is a Markov kernel. -/
theorem isMarkovKernel_truncNormalProposalKernel {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (truncNormalProposalKernel v) :=
  isMarkovKernel_proposalDensityKernel volume (measurable_truncNormalProposal v).ennreal_ofReal
    (lintegral_truncNormalProposal_eq_one hv)

end TruncatedNormalProposal

/-! ### 2. Acceptance/Rejection Probabilities and 1D $\gamma$-M–H Kernel (§6.1 Step 3) -/

section AcceptanceAndOneDimMH

/-- **Step 3 (`mixture.tex:327`)**: the real-valued Metropolis–Hastings acceptance probability
$\alpha(\sigma, \psi) = \min\{1, (\pi(\psi) g(\sigma \mid \psi)) /
(\pi(\sigma) g(\psi \mid \sigma))\}$ (defaulting to $1$ when the forward proposal flux
$\pi(\sigma) g(\psi \mid \sigma)$ vanishes). -/
@[expose] noncomputable def mhAcceptanceProb (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (σ ψ : ℝ) : ℝ :=
  if p σ * g σ ψ = 0 then 1 else min 1 ((p ψ * g ψ σ) / (p σ * g σ ψ))

/-- Definitional expansion of `mhAcceptanceProb`. -/
theorem mhAcceptanceProb_def (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (σ ψ : ℝ) :
    mhAcceptanceProb p g σ ψ =
      if p σ * g σ ψ = 0 then 1 else min 1 ((p ψ * g ψ σ) / (p σ * g σ ψ)) := rfl

/-- The Metropolis–Hastings rejection probability $1 - \alpha(\sigma, \psi)$ (`mixture.tex:327`). -/
@[expose] noncomputable def mhRejectionProb (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (σ ψ : ℝ) : ℝ :=
  1 - mhAcceptanceProb p g σ ψ

/-- Definitional expansion of `mhRejectionProb`. -/
theorem mhRejectionProb_def (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (σ ψ : ℝ) :
    mhRejectionProb p g σ ψ = 1 - mhAcceptanceProb p g σ ψ := rfl

/-- Compatibility between `mhAcceptanceProb` and `ProbabilityTheory.mhAcceptProb` lifted via
`ENNReal.ofReal`. -/
theorem mhAcceptanceProb_eq_mhAcceptProb {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {σ ψ : ℝ}
    (hpσ : 0 ≤ p σ) (hpψ : 0 ≤ p ψ) (hg₁ : 0 ≤ g σ ψ) (hg₂ : 0 ≤ g ψ σ) :
    mhAcceptanceProb p g σ ψ =
      (mhAcceptProb (fun x ↦ ENNReal.ofReal (p x))
        (fun x y ↦ ENNReal.ofReal (g x y)) σ ψ).toReal :=
  (mhAcceptProb_ofReal_toReal hpσ hpψ hg₁ hg₂).symm

/-- `mhAcceptanceProb` lies in $[0, 1]$ whenever target and proposal densities are nonnegative. -/
theorem mhAcceptanceProb_nonneg {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {σ ψ : ℝ}
    (hpσ : 0 ≤ p σ) (hpψ : 0 ≤ p ψ) (hg₁ : 0 ≤ g σ ψ) (hg₂ : 0 ≤ g ψ σ) :
    0 ≤ mhAcceptanceProb p g σ ψ := by
  rw [mhAcceptanceProb_def]
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg (mul_nonneg hpψ hg₂) (mul_nonneg hpσ hg₁))

/-- `mhAcceptanceProb` is bounded above by $1$. -/
theorem mhAcceptanceProb_le_one (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (σ ψ : ℝ) :
    mhAcceptanceProb p g σ ψ ≤ 1 := by
  rw [mhAcceptanceProb_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

/-- Sum of acceptance and rejection probabilities equals $1$ (`mixture.tex:327`). -/
theorem mhAcceptanceProb_add_mhRejectionProb (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (σ ψ : ℝ) :
    mhAcceptanceProb p g σ ψ + mhRejectionProb p g σ ψ = 1 := by
  rw [mhRejectionProb_def]
  ring

/-- Pointwise Metropolis–Hastings detailed-balance flux identity (`mixture.tex:327`):
$\pi(\sigma) g(\sigma, \psi) \alpha(\sigma, \psi) = \min(\pi(\sigma) g(\sigma, \psi),
\pi(\psi) g(\psi, \sigma)) = \pi(\psi) g(\psi, \sigma) \alpha(\psi, \sigma)$. -/
theorem mhAcceptanceProb_detailed_balance {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {σ ψ : ℝ}
    (hpσ : 0 ≤ p σ) (hpψ : 0 ≤ p ψ) (hg₁ : 0 ≤ g σ ψ) (hg₂ : 0 ≤ g ψ σ) :
    p σ * g σ ψ * mhAcceptanceProb p g σ ψ = p ψ * g ψ σ * mhAcceptanceProb p g ψ σ := by
  have hf₁ : 0 ≤ p σ * g σ ψ := mul_nonneg hpσ hg₁
  have hf₂ : 0 ≤ p ψ * g ψ σ := mul_nonneg hpψ hg₂
  have hmul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * (if a = 0 then 1 else min 1 (b / a)) = min a b := fun a b ha hb ↦ by
    rcases eq_or_lt_of_le ha with h0 | hpos
    · simp [← h0, min_eq_left hb]
    · rw [ite_eq_right hpos.ne', mul_min_of_nonneg _ _ ha, mul_one,
        mul_div_cancel₀ _ hpos.ne']
  rw [mhAcceptanceProb_def, mhAcceptanceProb_def, hmul _ _ hf₁ hf₂, hmul _ _ hf₂ hf₁, min_comm]

/-- For every $\delta > 0$, the Eq. (12) conditional posterior acceptance ratio equals the
joint Eq. (8) posterior acceptance ratio because the $\delta^{\alpha_2 + w - 1} e^{-\delta \beta_2}$
factor cancels between numerator and denominator. -/
theorem mhAcceptanceProb_condGamma_eq_joint (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    (g : ℝ → ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (σ ψ : ℝ) :
    mhAcceptanceProb (fun γ ↦ weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ) g σ ψ =
      mhAcceptanceProb (fun γ ↦ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ) g σ ψ := by
  set cδ := δ ^ (α₂ + (w : ℝ) - 1) * Real.exp (-δ * β₂)
  have hcδ_pos : 0 < cδ := mul_pos (Real.rpow_pos_of_pos hδ _) (Real.exp_pos _)
  have hfac : ∀ γ : ℝ,
      weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ =
        weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ * cδ :=
    fun γ ↦ weibullJointPosteriorKernel_eq_condGamma_mul n w x U α₁ β₁ α₂ β₂ γ hδ
  simp only [mhAcceptanceProb_def, hfac]
  by_cases h0 : weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * g σ ψ = 0
  · have h0' : weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * cδ * g σ ψ = 0 := by
      calc _ = (weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * g σ ψ) * cδ := by ring
        _ = 0 := by rw [h0, zero_mul]
    rw [ite_eq_left h0, ite_eq_left h0']
  · have h0' : weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * cδ * g σ ψ ≠ 0 := by
      intro heq
      apply h0
      have hmul : (weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * g σ ψ) * cδ = 0 := by
        calc _ = weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * cδ * g σ ψ := by ring
          _ = 0 := heq
      exact (mul_eq_zero.mp hmul).resolve_right hcδ_pos.ne'
    rw [ite_eq_right h0, ite_eq_right h0']
    refine congrArg (min 1) ?_
    symm
    calc (weibullCondPosteriorGammaKernel n w x U α₁ β₁ ψ δ * cδ * g ψ σ) /
          (weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * cδ * g σ ψ)
        = ((weibullCondPosteriorGammaKernel n w x U α₁ β₁ ψ δ * g ψ σ) * cδ) /
            ((weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * g σ ψ) * cδ) := by ring
      _ = (weibullCondPosteriorGammaKernel n w x U α₁ β₁ ψ δ * g ψ σ) /
            (weibullCondPosteriorGammaKernel n w x U α₁ β₁ σ δ * g σ ψ) :=
          mul_div_mul_right _ _ hcδ_pos.ne'

/-- **1D Metropolis–Hastings kernel targeting `weibullCondPosteriorGammaMeasure`**
(`mixture.tex:313, 326-327`) with positive truncated normal proposal `truncNormalProposal v`. -/
@[expose] noncomputable def weibullGammaMHKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ)
    (v : ℝ≥0) : Kernel ℝ ℝ :=
  mhKernel volume
    (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ))
    (fun σ ψ ↦ ENNReal.ofReal (truncNormalProposal v σ ψ))

/-- Definitional expansion of `weibullGammaMHKernel`. -/
theorem weibullGammaMHKernel_def (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ) (v : ℝ≥0) :
    weibullGammaMHKernel n w x U α₁ β₁ δ v =
      mhKernel volume
        (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ))
        (fun σ ψ ↦ ENNReal.ofReal (truncNormalProposal v σ ψ)) := rfl

/-- `weibullGammaMHKernel` is a Markov kernel for nonzero proposal variance $v \ne 0$. -/
theorem isMarkovKernel_weibullGammaMHKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (weibullGammaMHKernel n w x U α₁ β₁ δ v) := by
  have hπ : Measurable
      (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
    ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
      measurable_prodMk_left).ennreal_ofReal
  exact isMarkovKernel_mhKernel volume hπ (measurable_truncNormalProposal v).ennreal_ofReal
    (lintegral_truncNormalProposal_eq_one hv)

/-- **Uniform$(0, 1)$ accept–reject realization (§6.1 Step 3, `mixture.tex:327`)**: drawing
$\psi \sim \mathrm{truncNormalProposalKernel}\;v\;\sigma$ independently of
$u \sim \mathrm{Unif}(0, 1)$ and selecting $\psi$ iff $u \le \alpha(\sigma, \psi)$ realizes
`weibullGammaMHKernel` identically. -/
theorem map_acceptRejectStep_weibullGammaMHKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (σ : ℝ) :
    Measure.map
        (acceptRejectStep
          (mhAcceptProb
            (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ))
            (fun s t ↦ ENNReal.ofReal (truncNormalProposal v s t))) σ)
        ((truncNormalProposalKernel v σ).prod (uniformMeasure 0 1)) =
      weibullGammaMHKernel n w x U α₁ β₁ δ v σ := by
  have := isMarkovKernel_truncNormalProposalKernel hv
  have hπ : Measurable
      (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
    ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
      measurable_prodMk_left).ennreal_ofReal
  have hq : Measurable (Function.uncurry fun s t ↦ ENNReal.ofReal (truncNormalProposal v s t)) :=
    (measurable_truncNormalProposal v).ennreal_ofReal
  have hα := measurable_uncurry_mhAcceptProb hπ hq
  rw [weibullGammaMHKernel_def, mhKernel_def]
  exact map_acceptRejectStep_prod_eq_acceptRejectKernel (truncNormalProposalKernel v) hα
    (mhAcceptProb_le_one _ _) σ

/-- Detailed balance (`Kernel.IsReversible`) of `weibullGammaMHKernel` with respect to Eq. (12)'s
1D conditional posterior `weibullCondPosteriorGammaMeasure`. -/
theorem isReversible_weibullGammaMHKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ)
    (v : ℝ≥0) :
    (weibullGammaMHKernel n w x U α₁ β₁ δ v).IsReversible
      (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  have hπ : Measurable
      (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
    ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
      measurable_prodMk_left).ennreal_ofReal
  exact isReversible_mhKernel_normalizedDensityMeasure volume hπ
    (measurable_truncNormalProposal v).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`Kernel.Invariant`) of `weibullCondPosteriorGammaMeasure` under
`weibullGammaMHKernel`. -/
theorem invariant_weibullGammaMHKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (weibullGammaMHKernel n w x U α₁ β₁ δ v).Invariant
      (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  have hπ : Measurable
      (fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
    ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
      measurable_prodMk_left).ennreal_ofReal
  exact invariant_mhKernel_normalizedDensityMeasure volume hπ
    (measurable_truncNormalProposal v).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_truncNormalProposal_eq_one hv)

end AcceptanceAndOneDimMH

/-! ### 3. 2D Metropolis–Hastings-within-Gibbs Chain (§6.1 Steps 2–5) -/

section TwoDimMHGibbs

/-- Coordinate-block proposal kernel on $\mathbb{R} \times \mathbb{R}$ for updating $\gamma$ via
`truncNormalProposalKernel v` while holding $\delta$ fixed (`mixture.tex:326`). -/
@[expose] noncomputable def gammaBlockProposal (v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (truncNormalProposalKernel v).comap Prod.fst measurable_fst ×ₖ
    Kernel.deterministic Prod.snd measurable_snd

/-- Definitional expansion of `gammaBlockProposal`. -/
theorem gammaBlockProposal_def (v : ℝ≥0) :
    gammaBlockProposal v =
      (truncNormalProposalKernel v).comap Prod.fst measurable_fst ×ₖ
        Kernel.deterministic Prod.snd measurable_snd := rfl

/-- `gammaBlockProposal v` is a Markov kernel whenever $v \ne 0$. -/
theorem isMarkovKernel_gammaBlockProposal {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (gammaBlockProposal v) := by
  have := isMarkovKernel_truncNormalProposalKernel hv
  rw [gammaBlockProposal_def]
  infer_instance

/-- Joint-posterior Metropolis–Hastings acceptance probability for the $\gamma$-block update
$(\gamma, \delta) \to (\psi, \delta)$ (`mixture.tex:327`). -/
@[expose] noncomputable def gammaBlockAcceptProb (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    (v : ℝ≥0) : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ :=
  mhAcceptProb
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2))
    (fun p p' : ℝ × ℝ ↦ ENNReal.ofReal (truncNormalProposal v p.1 p'.1))

/-- Definitional expansion of `gammaBlockAcceptProb`. -/
theorem gammaBlockAcceptProb_def (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ) (v : ℝ≥0) :
    gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v =
      mhAcceptProb
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2))
        (fun p p' : ℝ × ℝ ↦ ENNReal.ofReal (truncNormalProposal v p.1 p'.1)) := rfl

/-- Joint measurability of `gammaBlockAcceptProb`. -/
theorem measurable_uncurry_gammaBlockAcceptProb (n w : ℕ) (x : Fin w → ℝ)
    (U α₁ β₁ α₂ β₂ : ℝ) (v : ℝ≥0) :
    Measurable (Function.uncurry (gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v)) := by
  have hπ : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)) :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  have hq : Measurable (Function.uncurry
      fun p p' : ℝ × ℝ ↦ ENNReal.ofReal (truncNormalProposal v p.1 p'.1)) :=
    ((measurable_truncNormalProposal v).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).ennreal_ofReal
  exact measurable_uncurry_mhAcceptProb hπ hq

/-- Upper bound `gammaBlockAcceptProb ≤ 1`. -/
theorem gammaBlockAcceptProb_le_one (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ) (v : ℝ≥0)
    (z z' : ℝ × ℝ) :
    gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v z z' ≤ 1 :=
  mhAcceptProb_le_one _ _ z z'

/-- On any move $(\sigma, \delta) \to (\psi, \delta)$ with $\delta > 0$ and $x_i > 0$,
`(gammaBlockAcceptProb ... (σ, δ) (ψ, δ)).toReal` equals Step 3's 1D acceptance probability
`mhAcceptanceProb` computed with the conditional Eq. (12) density
`weibullCondPosteriorGammaKernel`. -/
theorem gammaBlockAcceptProb_toReal_eq_condGamma (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    (U α₁ β₁ α₂ β₂ : ℝ) (v : ℝ≥0) (σ ψ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v (σ, δ) (ψ, δ)).toReal =
      mhAcceptanceProb (fun γ ↦ weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)
        (truncNormalProposal v) σ ψ := by
  rw [gammaBlockAcceptProb_def,
    @mhAcceptProb_ofReal_toReal (ℝ × ℝ)
      (fun p ↦ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)
      (fun p p' ↦ truncNormalProposal v p.1 p'.1) (σ, δ) (ψ, δ)
      (weibullJointPosteriorKernel_nonneg n w hx U α₁ β₁ α₂ β₂ σ δ)
      (weibullJointPosteriorKernel_nonneg n w hx U α₁ β₁ α₂ β₂ ψ δ)
      (truncNormalProposal_nonneg v σ ψ)
      (truncNormalProposal_nonneg v ψ σ)]
  dsimp only
  change mhAcceptanceProb (fun γ ↦ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ)
      (truncNormalProposal v) σ ψ = _
  rw [← mhAcceptanceProb_condGamma_eq_joint n w x U α₁ β₁ α₂ β₂ (truncNormalProposal v) hδ σ ψ]

/-- **2D $\gamma$-update Metropolis–Hastings kernel (§6.1 Steps 2–3, `mixture.tex:326-327`)**
on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def weibullGammaUpdateKernel (n w : ℕ) (x : Fin w → ℝ)
    (U α₁ β₁ α₂ β₂ : ℝ) (v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  acceptRejectKernel (gammaBlockProposal v) (gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v)

/-- Definitional expansion of `weibullGammaUpdateKernel`. -/
theorem weibullGammaUpdateKernel_def (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    (v : ℝ≥0) :
    weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v =
      acceptRejectKernel (gammaBlockProposal v) (gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v) :=
  rfl

/-- `weibullGammaUpdateKernel` is a Markov kernel whenever $v \ne 0$. -/
theorem isMarkovKernel_weibullGammaUpdateKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v) := by
  have := isMarkovKernel_gammaBlockProposal hv
  exact isMarkovKernel_acceptRejectKernel (gammaBlockProposal v)
    (measurable_uncurry_gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v)
    (gammaBlockAcceptProb_le_one n w x U α₁ β₁ α₂ β₂ v)

/-- **Uniform$(0, 1)$ accept–reject realization of `weibullGammaUpdateKernel` (§6.1 Steps 2–3)**. -/
theorem map_acceptRejectStep_weibullGammaUpdateKernel (n w : ℕ) (x : Fin w → ℝ)
    (U α₁ β₁ α₂ β₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Kernel.map
        (Kernel.id ×ₖ
          (gammaBlockProposal v ×ₖ Kernel.const (ℝ × ℝ) (uniformMeasure 0 1)))
        (fun q ↦ acceptRejectStep (gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v) q.1 q.2) =
      weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v := by
  have := isMarkovKernel_gammaBlockProposal hv
  exact map_acceptRejectStep_kernel_eq (gammaBlockProposal v)
    (measurable_uncurry_gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v)
    (gammaBlockAcceptProb_le_one n w x U α₁ β₁ α₂ β₂ v)

private lemma lintegral_gammaBlockAccept_eq (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {S T : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (∫⁻ z in S, ∫⁻ z' in T, gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v z z'
        ∂(gammaBlockProposal v z) ∂(weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂)) =
      (∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2))⁻¹ *
        ∫⁻ δ : ℝ, ∫⁻ γ : ℝ, ∫⁻ γ' : ℝ,
          (S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ, δ) * T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', δ)) *
            (ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ) *
              ENNReal.ofReal (truncNormalProposal v γ γ') *
              gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v (γ, δ) (γ', δ)) := by
  have := isMarkovKernel_truncNormalProposalKernel hv
  set K : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)
  set q : ℝ → ℝ → ℝ≥0∞ := fun s t ↦ ENNReal.ofReal (truncNormalProposal v s t)
  set α := gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v
  have hK_meas : Measurable K :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  have hq_meas : Measurable (Function.uncurry q) :=
    (measurable_truncNormalProposal v).ennreal_ofReal
  have hα_meas : Measurable (Function.uncurry α) :=
    measurable_uncurry_gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v
  have hinner_eq : ∀ z : ℝ × ℝ,
      (∫⁻ z' in T, α z z' ∂(gammaBlockProposal v z)) =
        ∫⁻ γ' : ℝ, T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', z.2) *
          (q z.1 γ' * α z (γ', z.2)) := by
    intro z
    have hT_ind : Measurable (fun z' : ℝ × ℝ ↦ T.indicator (α z) z') :=
      hα_meas.of_uncurry_left.indicator hT
    have hq_sec : Measurable (fun γ' : ℝ ↦ q z.1 γ') :=
      hq_meas.comp (measurable_const.prodMk measurable_id)
    have hT_sec : Measurable (fun γ' : ℝ ↦ T.indicator (α z) (γ', z.2)) :=
      hT_ind.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator hT, gammaBlockProposal_def,
      Kernel.lintegral_prod_deterministic measurable_snd _ z hT_ind,
      Kernel.comap_apply, truncNormalProposalKernel_apply]
    change (∫⁻ γ' : ℝ, T.indicator (α z) (γ', z.2)
        ∂volume.withDensity (fun γ' : ℝ ↦ q z.1 γ')) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume hq_sec hT_sec]
    refine lintegral_congr fun γ' ↦ ?_
    by_cases hmem : (γ', z.2) ∈ T <;> simp [hmem, mul_comm]
  simp_rw [hinner_eq]
  have hmeas_out : Measurable (fun z : ℝ × ℝ ↦ S.indicator (fun z : ℝ × ℝ ↦
      ∫⁻ γ' : ℝ, T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', z.2) *
        (q z.1 γ' * α z (γ', z.2))) z) := by
    have hfn : Measurable (fun q' : (ℝ × ℝ) × ℝ ↦
        T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q'.2, q'.1.2) *
          (q q'.1.1 q'.2 * α q'.1 (q'.2, q'.1.2))) :=
      ((measurable_one.indicator hT).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        ((hq_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hα_meas.comp
            (measurable_fst.prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
    exact hfn.lintegral_prod_right'.indicator hS
  rw [← lintegral_indicator hS, weibullJointPosteriorMeasure_def,
    lintegral_normalizedDensityMeasure volume hK_meas hmeas_out]
  congr 1
  have hfn2 : Measurable (fun z : ℝ × ℝ ↦ K z * S.indicator (fun z : ℝ × ℝ ↦
      ∫⁻ γ' : ℝ, T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', z.2) *
        (q z.1 γ' * α z (γ', z.2))) z) := by
    refine hK_meas.mul ?_
    have hfn : Measurable (fun q' : (ℝ × ℝ) × ℝ ↦
        T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q'.2, q'.1.2) *
          (q q'.1.1 q'.2 * α q'.1 (q'.2, q'.1.2))) :=
      ((measurable_one.indicator hT).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        ((hq_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hα_meas.comp
            (measurable_fst.prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
    exact hfn.lintegral_prod_right'.indicator hS
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hfn2.aemeasurable]
  refine lintegral_congr fun δ ↦ lintegral_congr fun γ ↦ ?_
  have hmeas_g : Measurable (fun γ' : ℝ ↦
      T.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', δ) * (q γ γ' * α (γ, δ) (γ', δ))) :=
    ((measurable_one.indicator hT).comp (measurable_id.prodMk measurable_const)).mul
      ((hq_meas.of_uncurry_left.comp measurable_id).mul
        (hα_meas.of_uncurry_left.comp (measurable_id.prodMk measurable_const)))
  by_cases hmem : (γ, δ) ∈ S
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    rw [← lintegral_const_mul (K (γ, δ)) hmeas_g]
    refine lintegral_congr fun γ' ↦ ?_
    ring
  · simp [hmem]

/-- **Detailed balance of `weibullGammaUpdateKernel`** with respect to
`weibullJointPosteriorMeasure`. -/
theorem isReversible_weibullGammaUpdateKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v).IsReversible
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  have := isMarkovKernel_gammaBlockProposal hv
  have hα_meas := measurable_uncurry_gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v
  rw [weibullGammaUpdateKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hα_meas fun A B hA hB ↦ ?_
  rw [lintegral_gammaBlockAccept_eq n w x U α₁ β₁ α₂ β₂ hv hA hB,
    lintegral_gammaBlockAccept_eq n w x U α₁ β₁ α₂ β₂ hv hB hA]
  congr 1
  refine lintegral_congr fun δ ↦ ?_
  set K : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)
  set q : ℝ → ℝ → ℝ≥0∞ := fun s t ↦ ENNReal.ofReal (truncNormalProposal v s t)
  have hK_meas : Measurable K :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  have hq_meas : Measurable (Function.uncurry q) :=
    (measurable_truncNormalProposal v).ennreal_ofReal
  have hflux : ∀ γ γ' : ℝ,
      (A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ, δ) * B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', δ)) *
          (K (γ, δ) * q γ γ' * gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v (γ, δ) (γ', δ)) =
        (B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ', δ) * A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (γ, δ)) *
          (K (γ', δ) * q γ' γ * gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v (γ', δ) (γ, δ)) := by
    intro γ γ'
    rw [mul_comm (A.indicator 1 (γ, δ)) (B.indicator 1 (γ', δ))]
    congr 1
    simp only [gammaBlockAcceptProb_def]
    exact @flux_balance_mhAcceptProb (ℝ × ℝ) K
      (fun p p' : ℝ × ℝ ↦ q p.1 p'.1) (γ, δ) (γ', δ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hswap_meas : Measurable (fun p : ℝ × ℝ ↦
      (B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.2, δ) * A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, δ)) *
        (K (p.2, δ) * q p.2 p.1 *
          gammaBlockAcceptProb n w x U α₁ β₁ α₂ β₂ v (p.2, δ) (p.1, δ))) :=
    (((measurable_one.indicator hB).comp (measurable_snd.prodMk measurable_const)).mul
        ((measurable_one.indicator hA).comp (measurable_fst.prodMk measurable_const))).mul
      (((hK_meas.comp (measurable_snd.prodMk measurable_const)).mul
          (hq_meas.comp measurable_swap)).mul
        (hα_meas.comp ((measurable_snd.prodMk measurable_const).prodMk
          (measurable_fst.prodMk measurable_const))))
  dsimp only [K, q] at hflux hswap_meas
  simp_rw [hflux]
  exact lintegral_lintegral_swap hswap_meas.aemeasurable

/-- **Stationarity of `weibullJointPosteriorMeasure` under `weibullGammaUpdateKernel`**. -/
theorem invariant_weibullGammaUpdateKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v).Invariant
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  have := isMarkovKernel_weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ hv
  exact (isReversible_weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ hv).invariant

/-- **2D $\delta$-update Gibbs kernel (§6.1 Step 4, `mixture.tex:328`)** on
$\mathbb{R} \times \mathbb{R}$, holding $\gamma$ fixed and resampling $\delta$ from the exact
conditional Gamma posterior `weibullCondPosteriorDeltaKernel`. -/
@[expose] noncomputable def weibullDeltaUpdateKernel (n w : ℕ) (x : Fin w → ℝ) (U α₂ β₂ : ℝ) :
    Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ
    (weibullCondPosteriorDeltaKernel n w x U α₂ β₂).comap Prod.fst measurable_fst

/-- Definitional expansion of `weibullDeltaUpdateKernel`. -/
theorem weibullDeltaUpdateKernel_def (n w : ℕ) (x : Fin w → ℝ) (U α₂ β₂ : ℝ) :
    weibullDeltaUpdateKernel n w x U α₂ β₂ =
      Kernel.deterministic Prod.fst measurable_fst ×ₖ
        (weibullCondPosteriorDeltaKernel n w x U α₂ β₂).comap Prod.fst measurable_fst := rfl

/-- `weibullDeltaUpdateKernel` is a Markov kernel for $\alpha_2, \beta_2, x_i > 0$ and $U \ge 0$. -/
theorem isMarkovKernel_weibullDeltaUpdateKernel (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    IsMarkovKernel (weibullDeltaUpdateKernel n w x U α₂ β₂) := by
  have := isMarkovKernel_weibullCondPosteriorDeltaKernel n w hx hU hα₂ hβ₂
  rw [weibullDeltaUpdateKernel_def]
  infer_instance

/-- **Stationarity of `weibullJointPosteriorMeasure` under `weibullDeltaUpdateKernel`
(§6.1 Step 4)**, proved directly from the exact conditional disintegration
`weibullJointPosteriorMeasure_compProd_condDelta`. -/
theorem invariant_weibullDeltaUpdateKernel (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (weibullDeltaUpdateKernel n w x U α₂ β₂).Invariant
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  have := isMarkovKernel_weibullDeltaUpdateKernel n w hx hU hα₂ hβ₂
  have := isMarkovKernel_weibullCondPosteriorDeltaKernel n w hx hU hα₂ hβ₂
  ext s hs
  set μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
  set κ := weibullCondPosteriorDeltaKernel n w x U α₂ β₂
  have hmeas_sec : Measurable (fun γ : ℝ ↦ κ γ (Prod.mk γ ⁻¹' s)) := by
    let E : Set (ℝ × ℝ) := s
    let f : ℝ → ℝ → ℝ≥0∞ := fun γ δ ↦ E.indicator 1 (γ, δ)
    have hf : Measurable (Function.uncurry f) := measurable_one.indicator hs
    have h_eq : (fun γ : ℝ ↦ κ γ (Prod.mk γ ⁻¹' s)) = fun γ ↦ ∫⁻ δ, f γ δ ∂(κ γ) := funext fun γ ↦
      (lintegral_indicator_one (measurable_prodMk_left hs)).symm
    rw [h_eq]
    exact hf.lintegral_kernel_prod_right
  rw [Measure.bind_apply hs (weibullDeltaUpdateKernel n w x U α₂ β₂).aemeasurable]
  have hpt : ∀ p : ℝ × ℝ,
      weibullDeltaUpdateKernel n w x U α₂ β₂ p s = κ p.1 (Prod.mk p.1 ⁻¹' s) := fun p ↦ by
    rw [weibullDeltaUpdateKernel_def, Kernel.deterministic_prod_apply' measurable_fst _ p hs,
      Kernel.comap_apply]
  simp_rw [hpt]
  rw [← lintegral_map hmeas_sec measurable_fst, ← Measure.fst, ← Measure.compProd_apply hs]
  exact congrArg (fun M : Measure (ℝ × ℝ) ↦ M s)
    (weibullJointPosteriorMeasure_compProd_condDelta n w hx hU hα₁ hβ₁ hα₂ hβ₂)

/-- **Full 2D Metropolis–Hastings-within-Gibbs transition sweep (§6.1 Steps 2–4,
`mixture.tex:326-328`)**: sequentially updates $\gamma$ via `weibullGammaUpdateKernel` followed by
$\delta$ via `weibullDeltaUpdateKernel`. -/
@[expose] noncomputable def weibullMHGibbsKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    (v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  kernelScan
    [weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v, weibullDeltaUpdateKernel n w x U α₂ β₂]

/-- Explicit kernel composition form of `weibullMHGibbsKernel`. -/
theorem weibullMHGibbsKernel_eq_comp (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ) (v : ℝ≥0) :
    weibullMHGibbsKernel n w x U α₁ β₁ α₂ β₂ v =
      weibullDeltaUpdateKernel n w x U α₂ β₂ ∘ₖ
        weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ v := by
  rw [weibullMHGibbsKernel, kernelScan_cons, kernelScan_singleton]

/-- `weibullMHGibbsKernel` is a Markov kernel. -/
theorem isMarkovKernel_weibullMHGibbsKernel (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (α₁ β₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (weibullMHGibbsKernel n w x U α₁ β₁ α₂ β₂ v) := by
  have := isMarkovKernel_weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ hv
  have := isMarkovKernel_weibullDeltaUpdateKernel n w hx hU hα₂ hβ₂
  rw [weibullMHGibbsKernel_eq_comp]
  infer_instance

/-- **Joint posterior stationarity of a single M–H-within-Gibbs sweep (§6.1 Steps 2–4)**. -/
theorem invariant_weibullMHGibbsKernel (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) {v : ℝ≥0} (hv : v ≠ 0) :
    (weibullMHGibbsKernel n w x U α₁ β₁ α₂ β₂ v).Invariant
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine invariant_kernelScan fun κ hκ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl
  · exact invariant_weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ hv
  · exact invariant_weibullDeltaUpdateKernel n w hx hU hα₁ hβ₁ hα₂ hβ₂

/-- **$N$-step iterated M–H-within-Gibbs kernel (§6.1 Step 5, `mixture.tex:329`)**: starting from
`Kernel.id` (corresponding to Step 1 $(\gamma^0, \delta^0)$), iterates `weibullMHGibbsKernel` $N$
times. -/
@[expose] noncomputable def weibullMHGibbsSweeps (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    (v : ℝ≥0) (N : ℕ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  ((fun K ↦ weibullMHGibbsKernel n w x U α₁ β₁ α₂ β₂ v ∘ₖ K)^[N]) Kernel.id

/-- Definitional expansion of `weibullMHGibbsSweeps`. -/
theorem weibullMHGibbsSweeps_def (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ α₂ β₂ : ℝ)
    (v : ℝ≥0) (N : ℕ) :
    weibullMHGibbsSweeps n w x U α₁ β₁ α₂ β₂ v N =
      ((fun K ↦ weibullMHGibbsKernel n w x U α₁ β₁ α₂ β₂ v ∘ₖ K)^[N]) Kernel.id := rfl

/-- `weibullMHGibbsSweeps N` is a Markov kernel for every $N \in \mathbb{N}$. -/
theorem isMarkovKernel_weibullMHGibbsSweeps (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (α₁ β₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (N : ℕ) :
    IsMarkovKernel (weibullMHGibbsSweeps n w x U α₁ β₁ α₂ β₂ v N) := by
  have := isMarkovKernel_weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ hv
  have := isMarkovKernel_weibullDeltaUpdateKernel n w hx hU hα₂ hβ₂
  refine isMarkovKernel_iterate_kernelScan (fun κ hκ ↦ ?_) N
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl <;> infer_instance

/-- **Exact joint posterior invariance of the $N$-step M–H-within-Gibbs chain (§6.1 Step 5,
`mixture.tex:329`)**: for every $N \in \mathbb{N}$, `weibullMHGibbsSweeps ... N` leaves
`weibullJointPosteriorMeasure` invariant. -/
theorem invariant_weibullMHGibbsSweeps (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) {v : ℝ≥0} (hv : v ≠ 0)
    (N : ℕ) :
    (weibullMHGibbsSweeps n w x U α₁ β₁ α₂ β₂ v N).Invariant
      (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂) := by
  refine invariant_iterate_kernelScan (fun κ hκ ↦ ?_) N
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl
  · exact invariant_weibullGammaUpdateKernel n w x U α₁ β₁ α₂ β₂ hv
  · exact invariant_weibullDeltaUpdateKernel n w hx hU hα₁ hβ₁ hα₂ hβ₂

end TwoDimMHGibbs

/-! ### 4. Burn-in Removal and Shortest Empirical HPD Credible Intervals (§6.1) -/

section BurnInAndHPD

/-- **Post-burn-in chain sample (`mixture.tex:331`)**: excluding the first $M$ iterates
$(\theta_1, \dots, \theta_M)$ of a chain $\theta : \mathbb{N} \to \mathbb{R}$, retains
$(\theta_{M+1}, \dots, \theta_N)$ indexed by `Fin (N - M)`. -/
@[expose] def postBurnInSample (M N : ℕ) (θ : ℕ → ℝ) : Fin (N - M) → ℝ :=
  fun i ↦ θ (M + 1 + i.1)

/-- Definitional expansion of `postBurnInSample`. -/
theorem postBurnInSample_def (M N : ℕ) (θ : ℕ → ℝ) (i : Fin (N - M)) :
    postBurnInSample M N θ i = θ (M + 1 + i.1) := rfl

/-- **Ordered post-burn-in estimates (`mixture.tex:331`)**: $(\theta_{(M+1)}, \dots, \theta_{(N)})$
defined on TauCeti's canonical `TauCeti.orderStatistic`. -/
@[expose] noncomputable def postBurnInOrderStat (M N : ℕ) (θ : ℕ → ℝ) (k : Fin (N - M)) : ℝ :=
  orderStatistic k (postBurnInSample M N θ)

/-- Monotonicity of the ordered post-burn-in sample. -/
theorem monotone_postBurnInOrderStat (M N : ℕ) (θ : ℕ → ℝ) :
    Monotone (postBurnInOrderStat M N θ) := by
  intro i j hij
  have hfun : postBurnInOrderStat M N θ =
      (postBurnInSample M N θ) ∘ Tuple.sort (postBurnInSample M N θ) :=
    funext fun k ↦ orderStatistic_def k (postBurnInSample M N θ)
  have hmono : Monotone ((postBurnInSample M N θ) ∘ Tuple.sort (postBurnInSample M N θ)) :=
    Tuple.monotone_sort (postBurnInSample M N θ)
  rw [hfun]
  exact hmono hij

/-- **Empirical posterior distribution of the post-burn-in MCMC sample (`mixture.tex:331`)**,
built on TauCeti's canonical `TauCeti.Probability.empiricalMeasureOfFintype`. -/
noncomputable def postBurnInEmpiricalMeasure (M N : ℕ) [NeZero (N - M)] (θ : ℕ → ℝ) :
    ProbabilityMeasure ℝ :=
  empiricalMeasureOfFintype (postBurnInSample M N θ)

/-- The empirical measure is invariant under ordering the post-burn-in sample. -/
theorem postBurnInEmpiricalMeasure_eq_orderStat (M N : ℕ) [NeZero (N - M)] (θ : ℕ → ℝ) :
    empiricalMeasureOfFintype (postBurnInOrderStat M N θ) = postBurnInEmpiricalMeasure M N θ := by
  have hfun : postBurnInOrderStat M N θ =
      (postBurnInSample M N θ) ∘ Tuple.sort (postBurnInSample M N θ) :=
    funext fun k ↦ orderStatistic_def k (postBurnInSample M N θ)
  rw [hfun, postBurnInEmpiricalMeasure]
  exact empiricalMeasureOfFintype_comp_equiv (Tuple.sort (postBurnInSample M N θ))
    (postBurnInSample M N θ)

/-- Real-valued empirical probability of a measurable set under `postBurnInEmpiricalMeasure`. -/
theorem postBurnInEmpiricalMeasure_real_apply (M N : ℕ) (hMN : M < N) (θ : ℕ → ℝ)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    let _ : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
    ((postBurnInEmpiricalMeasure M N θ : Measure ℝ).real s) =
      (#(Finset.univ.filter fun k : Fin (N - M) ↦ postBurnInOrderStat M N θ k ∈ s) : ℝ) /
        ((N - M : ℕ) : ℝ) := by
  dsimp only
  have : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
  rw [← postBurnInEmpiricalMeasure_eq_orderStat, Measure.real,
    empiricalMeasureOfFintype_apply hs, Fintype.card_fin]
  have hsum : (∑ k : Fin (N - M), s.indicator (1 : ℝ → ℝ≥0∞) (postBurnInOrderStat M N θ k)) =
      (#(Finset.univ.filter fun k : Fin (N - M) ↦ postBurnInOrderStat M N θ k ∈ s) : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : postBurnInOrderStat M N θ k ∈ s <;> simp [hk]
  have hne : ((N - M : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Number of ordered post-burn-in points $\lceil (1 - \alpha)(N - M)\rceil$ required for
empirical $(1 - \alpha)$ coverage (`mixture.tex:331`). -/
@[expose] noncomputable def hpdWindowCount (M N : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil ((1 - α) * ((N - M : ℕ) : ℝ))

/-- Lower and upper bounds $1 \le r \le N - M$ on `hpdWindowCount` for $M < N$ and
$0 \le \alpha < 1$. -/
theorem hpdWindowCount_bounds {M N : ℕ} (hMN : M < N) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    1 ≤ hpdWindowCount M N α ∧ hpdWindowCount M N α ≤ N - M := by
  have hL_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN)
  have hprod_pos : 0 < (1 - α) * ((N - M : ℕ) : ℝ) := mul_pos (sub_pos.mpr hα₁) hL_pos
  have hprod_le : (1 - α) * ((N - M : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
    nlinarith
  exact ⟨Nat.one_le_ceil_iff.mpr hprod_pos, Nat.ceil_le.mpr hprod_le⟩

private lemma exists_min_hpdStart (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (θ : ℕ → ℝ) :
    ∃ i0 : Fin (N - M - hpdWindowCount M N α + 1), ∀ j : Fin (N - M - hpdWindowCount M N α + 1),
      postBurnInOrderStat M N θ ⟨i0.1 + hpdWindowCount M N α - 1, by
        have ⟨_, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
        omega⟩ -
        postBurnInOrderStat M N θ ⟨i0.1, by
          have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
          omega⟩ ≤
      postBurnInOrderStat M N θ ⟨j.1 + hpdWindowCount M N α - 1, by
        have ⟨_, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
        omega⟩ -
        postBurnInOrderStat M N θ ⟨j.1, by
          have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
          omega⟩ := by
  have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
  simpa using Finset.exists_min_image Finset.univ
    (fun i : Fin (N - M - hpdWindowCount M N α + 1) ↦
      postBurnInOrderStat M N θ ⟨i.1 + hpdWindowCount M N α - 1, by omega⟩ -
        postBurnInOrderStat M N θ ⟨i.1, by omega⟩)
    Finset.univ_nonempty

private noncomputable def empiricalHPDStart (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) : Fin (N - M - hpdWindowCount M N α + 1) :=
  Classical.choose (exists_min_hpdStart M N hMN α hα₀ hα₁ θ)

/-- Lower endpoint of the shortest empirical $100(1 - \alpha)\%$ HPD credible interval
(`mixture.tex:331`). -/
noncomputable def empiricalHPDLower (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) : ℝ :=
  postBurnInOrderStat M N θ ⟨(empiricalHPDStart M N hMN α hα₀ hα₁ θ).1, by
    have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
    have hi := (empiricalHPDStart M N hMN α hα₀ hα₁ θ).2
    omega⟩

/-- Upper endpoint of the shortest empirical $100(1 - \alpha)\%$ HPD credible interval
(`mixture.tex:331`). -/
noncomputable def empiricalHPDUpper (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) : ℝ :=
  postBurnInOrderStat M N θ
    ⟨(empiricalHPDStart M N hMN α hα₀ hα₁ θ).1 + hpdWindowCount M N α - 1, by
      have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
      have hi := (empiricalHPDStart M N hMN α hα₀ hα₁ θ).2
      omega⟩

/-- **Chen–Shao shortest empirical $100(1 - \alpha)\%$ HPD credible interval (`mixture.tex:331`)**
from ordered post-burn-in MCMC iterates $(\theta_{(M+1)}, \dots, \theta_{(N)})$. -/
noncomputable def empiricalHPDInterval (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) : Set ℝ :=
  Icc (empiricalHPDLower M N hMN α hα₀ hα₁ θ) (empiricalHPDUpper M N hMN α hα₀ hα₁ θ)

/-- Nonemptiness ordering `empiricalHPDLower ≤ empiricalHPDUpper`. -/
theorem empiricalHPDLower_le_empiricalHPDUpper (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) :
    empiricalHPDLower M N hMN α hα₀ hα₁ θ ≤ empiricalHPDUpper M N hMN α hα₀ hα₁ θ := by
  have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
  refine monotone_postBurnInOrderStat M N θ ?_
  change (empiricalHPDStart M N hMN α hα₀ hα₁ θ).1 ≤
    (empiricalHPDStart M N hMN α hα₀ hα₁ θ).1 + hpdWindowCount M N α - 1
  omega

/-- **Empirical $(1 - \alpha)$ posterior coverage of `empiricalHPDInterval` (`mixture.tex:331`)**:
the interval contains at least $r = \lceil(1 - \alpha)(N - M)\rceil$ ordered draws and hence has
empirical probability at least $1 - \alpha$. -/
theorem empiricalMeasure_empiricalHPDInterval_ge (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) :
    let _ : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
    1 - α ≤ (postBurnInEmpiricalMeasure M N θ : Measure ℝ).real
      (empiricalHPDInterval M N hMN α hα₀ hα₁ θ) := by
  classical
  dsimp only
  have : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
  have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
  set r := hpdWindowCount M N α
  set i0 := empiricalHPDStart M N hMN α hα₀ hα₁ θ
  rw [postBurnInEmpiricalMeasure_real_apply M N hMN θ
    (s := empiricalHPDInterval M N hMN α hα₀ hα₁ θ) measurableSet_Icc]
  set S := Finset.univ.filter fun k : Fin (N - M) ↦
    postBurnInOrderStat M N θ k ∈ empiricalHPDInterval M N hMN α hα₀ hα₁ θ
  have hIcc_sub : Finset.Icc (⟨i0.1, by omega⟩ : Fin (N - M)) ⟨i0.1 + r - 1, by omega⟩ ⊆ S := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_, ?_⟩
    · exact monotone_postBurnInOrderStat M N θ hk.1
    · exact monotone_postBurnInOrderStat M N θ hk.2
  have hcard_Icc : (Finset.Icc (⟨i0.1, by omega⟩ : Fin (N - M))
      ⟨i0.1 + r - 1, by omega⟩).card = r := by
    rw [Fin.card_Icc]
    have hi0 := i0.2
    change (i0.1 + r - 1 + 1) - i0.1 = r
    omega
  have hr_le_card : r ≤ S.card := hcard_Icc ▸ Finset.card_le_card hIcc_sub
  have hr_ge : (1 - α) * ((N - M : ℕ) : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hL_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN)
  rw [le_div_iff₀ hL_pos]
  exact hr_ge.trans (Nat.cast_le.mpr hr_le_card)

/-- Bridge to `ProbabilityTheory.IsCredibleSet`
(`PaperLib.Statistics.Bayesian.CredibleConfidence`):
`empiricalHPDInterval` is a valid $(1 - \alpha)$-credible set for `postBurnInEmpiricalMeasure`. -/
theorem isCredibleSet_empiricalHPDInterval (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) :
    let _ : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
    IsCredibleSet (Measure.dirac ())
      (Kernel.const Unit (postBurnInEmpiricalMeasure M N θ : Measure ℝ)) (1 - α)
      (fun _ ↦ empiricalHPDInterval M N hMN α hα₀ hα₁ θ) := by
  refine ⟨fun _ ↦ measurableSet_Icc, ae_of_all _ fun _ ↦ ?_⟩
  rw [Kernel.const_apply]
  exact empiricalMeasure_empiricalHPDInterval_ge M N hMN α hα₀ hα₁ θ

/-- **Chen–Shao minimal-width optimality of `empiricalHPDInterval` (`mixture.tex:331`)**:
every closed interval $[a, b]$ achieving empirical posterior coverage at least $1 - \alpha$ on the
post-burn-in sample has width $b - a$ at least `empiricalHPDUpper - empiricalHPDLower`. -/
theorem empiricalHPDInterval_min_width (M N : ℕ) (hMN : M < N) (α : ℝ) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (θ : ℕ → ℝ) {a b : ℝ}
    (hcov : let _ : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
      1 - α ≤ (postBurnInEmpiricalMeasure M N θ : Measure ℝ).real (Icc a b)) :
    empiricalHPDUpper M N hMN α hα₀ hα₁ θ - empiricalHPDLower M N hMN α hα₀ hα₁ θ ≤ b - a := by
  dsimp only at hcov
  have : NeZero (N - M) := ⟨Nat.sub_ne_zero_of_lt hMN⟩
  have ⟨h1, hle⟩ := hpdWindowCount_bounds hMN hα₀ hα₁
  set r := hpdWindowCount M N α
  rw [postBurnInEmpiricalMeasure_real_apply M N hMN θ (s := Icc a b) measurableSet_Icc] at hcov
  set S := Finset.univ.filter fun k : Fin (N - M) ↦ postBurnInOrderStat M N θ k ∈ Icc a b
  have hL_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hMN)
  have hcard_real : (1 - α) * ((N - M : ℕ) : ℝ) ≤ (S.card : ℝ) :=
    (le_div_iff₀ hL_pos).mp hcov
  have hr_le : r ≤ S.card := Nat.ceil_le.mpr hcard_real
  have hS_ne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hr_le)
  set k₀ := S.min' hS_ne
  set k₁ := S.max' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
  have hk₁_mem : k₁ ∈ S := Finset.max'_mem S hS_ne
  have hS_sub : S ⊆ Finset.Icc k₀ k₁ := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
  have hk_span : r ≤ (k₁.1 + 1) - k₀.1 := by
    have hc := Finset.card_le_card hS_sub
    rw [Fin.card_Icc] at hc
    exact hr_le.trans hc
  have hk₀_lt : k₀.1 < N - M - r + 1 := by omega
  have hmin := (Classical.choose_spec (exists_min_hpdStart M N hMN α hα₀ hα₁ θ))
    ⟨k₀.1, hk₀_lt⟩
  change empiricalHPDUpper M N hMN α hα₀ hα₁ θ - empiricalHPDLower M N hMN α hα₀ hα₁ θ ≤
    postBurnInOrderStat M N θ ⟨k₀.1 + r - 1, by omega⟩ - postBurnInOrderStat M N θ k₀
    at hmin
  have hupper_le : postBurnInOrderStat M N θ ⟨k₀.1 + r - 1, by omega⟩ ≤
      postBurnInOrderStat M N θ k₁ :=
    monotone_postBurnInOrderStat M N θ (show (⟨k₀.1 + r - 1, by omega⟩ : Fin (N - M)) ≤ k₁ by
      change k₀.1 + r - 1 ≤ k₁.1; omega)
  have ha_le : a ≤ postBurnInOrderStat M N θ k₀ :=
    (Finset.mem_filter.mp hk₀_mem).2.1
  have hb_ge : postBurnInOrderStat M N θ k₁ ≤ b :=
    (Finset.mem_filter.mp hk₁_mem).2.2
  linarith

end BurnInAndHPD

end Papers.arxiv_2308_11660

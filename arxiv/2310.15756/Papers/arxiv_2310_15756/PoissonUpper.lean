module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2310_15756.ChannelModel
public import Papers.arxiv_2310_15756.PoissonAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Duality Upper Bound and Low-SNR Asymptotics for the Poisson Optical Channel

Formalizes the duality-based capacity upper bound and low-SNR capacity `limsup` for the
discrete-time Poisson optical intensity channel with dark current $\lambda > 0$ under an
average-intensity constraint $\mathcal{E} \ge 0$, following Section 3.2.1 of Longguang Li,
*On the Low-SNR Asymptotic Capacity of Two Types of Optical Wireless Channels under
Average-Intensity Constraints* (`arXiv:2310.15756v1`).

## Main declarations

- `Papers.arxiv_2310_15756.telescopingNatPMF`,
  `Papers.arxiv_2310_15756.telescopingNatMeasure`: heavy-tailed probability distribution
  $q(y) = \frac{1}{(y+1)(y+2)}$ on $\mathbb{N}$ used to prove finiteness and boundedness above of
  the Poisson channel mutual information (`bddAbove_poissonChannelCapacity`).
- `Papers.arxiv_2310_15756.poissonAuxPMF`,
  `Papers.arxiv_2310_15756.poissonAuxMeasure`: auxiliary Poisson-geometric output distribution
  $R(y)$ parameterized by dark current $\lambda > 0$, geometric ratio $p \in (0, 1)$, and
  threshold $\eta \in \mathbb{N}$.
- `Papers.arxiv_2310_15756.klDiv_poissonOpticalKernel_poissonAuxMeasure_le`,
  `Papers.arxiv_2310_15756.poissonChannelCapacity_le_of_aux`: pointwise linear-in-$x$ relative
  entropy bound and explicit capacity upper bound using the repaired Poisson slope and tail bounds.
- `Papers.arxiv_2310_15756.limsup_poissonChannelCapacity_div_le`: low-SNR upper bound
  $\limsup_{\mathcal{E} \to 0^+} \mathsf{C}_{\mathrm{P}}(\lambda, \mathcal{E}) /
  (\mathcal{E} \log\log(1/\mathcal{E})) \le 1$.

## Source correspondence

- `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):
  - Section 3.2.1, eqs. `eq:ry`–`eq:mm111`, using the repaired Poisson
    slope, linear, and supremum bounds from `PoissonAsymptotics.lean` in place of eqs.
    `eq:supachi1`–`eq:supachi2`, `eq:firref2`–`eq:firref`, and `eq:supachi`–`eq:sub12`:
    `poissonAuxPMF`, `poissonAuxMeasure`,
    `klDiv_poissonOpticalKernel_poissonAuxMeasure_le`, `poissonChannelCapacity_le_of_aux`.
  - Section 3.2, eq. `eq:111`: `limsup_poissonChannelCapacity_div_le`.

## Formalization Notes

See `README.md#formalization-notes` for details on the repaired Poisson bounds in Section 3.2.1
of `arXiv:2310.15756v1`.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2310_15756

/-! ### Countable KL divergence and duality capacity helpers -/

section DualityHelpers

private lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun y : ℕ ↦ μ.real {y}) 1 := by
  have htsum_enn : ∑' y : ℕ, μ {y} = 1 := by
    simpa [measure_univ] using (lintegral_countable' (μ := μ) (fun _ ↦ (1 : ℝ≥0∞))).symm
  have hsum_real := ENNReal.summable_toReal (htsum_enn ▸ ENNReal.one_ne_top)
  have htsum_real : ∑' y : ℕ, μ.real {y} = 1 := by
    simp_rw [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun y ↦ measure_ne_top μ {y}), htsum_enn, ENNReal.toReal_one]
  exact htsum_real ▸ hsum_real.hasSum

private lemma klDiv_nat_le_of_kl_term_le {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ y : ℕ, 0 < ν.real {y}) {u : ℕ → ℝ} (hu_sum : Summable u)
    (hu_le : ∀ y : ℕ,
      μ.real {y} * Real.log (μ.real {y} / ν.real {y}) + ν.real {y} - μ.real {y} ≤ u y)
    {B : ℝ} (hB : ∑' y : ℕ, u y ≤ B) : klDiv μ ν ≤ ENNReal.ofReal B := by
  have hν_ne : ∀ y : ℕ, ν {y} ≠ 0 := fun y h ↦ by have := hν y; simp [Measure.real, h] at this
  rw [klDiv_eq_lintegral_klFun_of_ac
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne), lintegral_countable']
  set g : ℕ → ℝ := fun y ↦
    μ.real {y} * Real.log (μ.real {y} / ν.real {y}) + ν.real {y} - μ.real {y}
  have hkl_eq : ∀ y : ℕ, klFun (μ.real {y} / ν.real {y}) * ν.real {y} = g y := fun y ↦ by
    rw [klFun_apply]
    rcases (measureReal_nonneg : 0 ≤ μ.real {y}).eq_or_lt with hp0 | _
    · simp [g, ← hp0]
    · dsimp only [g]; field_simp [(hν y).ne']
  have hg_nonneg : ∀ y : ℕ, 0 ≤ g y := fun y ↦
    (hkl_eq y).symm ▸ mul_nonneg (klFun_nonneg (div_nonneg measureReal_nonneg (hν y).le)) (hν y).le
  have hterm_eq : ∀ y : ℕ,
      ENNReal.ofReal (klFun (μ.rnDeriv ν y).toReal) * ν {y} = ENNReal.ofReal (g y) := fun y ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hν_ne y) (measure_ne_top ν {y}),
      ENNReal.toReal_div]
    change ENNReal.ofReal (klFun (μ.real {y} / ν.real {y})) * ν {y} = ENNReal.ofReal (g y)
    rw [(ENNReal.ofReal_toReal (measure_ne_top ν {y})).symm,
      ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg (hν y).le)),
      show klFun (μ.real {y} / ν.real {y}) * (ν {y}).toReal = g y from hkl_eq y]
  simp_rw [hterm_eq]
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hu_le hu_sum
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum]
  exact ENNReal.ofReal_le_ofReal ((hg_sum.tsum_le_tsum hu_le hu_sum).trans hB)

private lemma klDiv_nat_le_of_mul_log_le {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ y : ℕ, 0 < ν.real {y}) {u : ℕ → ℝ} (hu_sum : Summable u)
    (hu_le : ∀ y : ℕ, μ.real {y} * Real.log (μ.real {y} / ν.real {y}) ≤ u y)
    {B : ℝ} (hB : ∑' y : ℕ, u y ≤ B) :
    klDiv μ ν ≤ ENNReal.ofReal B := by
  have hμ_sum := hasSum_measureReal_singleton μ; have hν_sum := hasSum_measureReal_singleton ν
  let u' : ℕ → ℝ := fun y ↦ u y + ν.real {y} - μ.real {y}
  have hu'_sum : Summable u' := (hu_sum.add hν_sum.summable).sub hμ_sum.summable
  have hu'_tsum : ∑' y : ℕ, u' y ≤ B := by
    rw [(hu_sum.add hν_sum.summable).tsum_sub hμ_sum.summable,
      hu_sum.tsum_add hν_sum.summable, hν_sum.tsum_eq, hμ_sum.tsum_eq]; linarith
  exact klDiv_nat_le_of_kl_term_le hν hu'_sum
    (fun y ↦ by dsimp only [u']; linarith [hu_le y]) hu'_tsum

private lemma channelMutualInfo_poissonOpticalKernel_le_of_klDiv_le
    {lam E A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hkl : ∀ x : ℝ, 0 ≤ x → klDiv (poissonOpticalKernel lam x) ν ≤ ENNReal.ofReal (A + B * x))
    {μ : Measure ℝ} (hμ : IsAdmissibleInput E μ) :
    channelMutualInfo μ (poissonOpticalKernel lam) ≤ ENNReal.ofReal (A + B * E) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable
  have hint_fn : Integrable (fun x : ℝ ↦ A + B * x) μ :=
    (integrable_const A).add (hint_id.const_mul B)
  have hae_nonneg : ∀ᵐ x ∂μ, 0 ≤ A + B * x :=
    hμ.ae_nonneg.mono fun x hx ↦ add_nonneg hA (mul_nonneg hB hx)
  calc
    channelMutualInfo μ (poissonOpticalKernel lam)
      ≤ ∫⁻ x, klDiv (poissonOpticalKernel lam x) ν ∂μ :=
        channelMutualInfo_le_lintegral_klDiv μ (poissonOpticalKernel lam) ν
    _ ≤ ∫⁻ x, ENNReal.ofReal (A + B * x) ∂μ := lintegral_mono_ae (hμ.ae_nonneg.mono hkl)
    _ = ENNReal.ofReal (∫ x, (A + B * x) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_fn hae_nonneg).symm
    _ ≤ ENNReal.ofReal (A + B * E) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const A) (hint_id.const_mul B), integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        gcongr; exact hμ.integral_le

private lemma poissonChannelCapacity_le_of_klDiv_le
    {lam E A B : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hkl : ∀ x : ℝ, 0 ≤ x → klDiv (poissonOpticalKernel lam x) ν ≤ ENNReal.ofReal (A + B * x)) :
    poissonChannelCapacity lam E ≤ A + B * E :=
  poissonChannelCapacity_le hE fun _ hμ ↦ ENNReal.toReal_le_of_le_ofReal
    (add_nonneg hA (mul_nonneg hB hE))
    (channelMutualInfo_poissonOpticalKernel_le_of_klDiv_le hA hB ν hkl hμ)

end DualityHelpers

/-! ### Capacity finiteness via heavy-tailed reference distribution -/

section CapacityFiniteness

private lemma telescoping_partial_sum (n : ℕ) :
    ∑ y ∈ Finset.range n, (1 : ℝ) / (((y : ℝ) + 1) * ((y : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]; ring

private lemma hasSum_telescopingNat :
    HasSum (fun y : ℕ ↦ (1 : ℝ) / (((y : ℝ) + 1) * ((y : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  simp_rw [telescoping_partial_sum]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma hasSum_ofReal_one {f : ℕ → ℝ} (hf : ∀ y, 0 ≤ f y) (hsum : HasSum f 1) :
    HasSum (fun y : ℕ ↦ ENNReal.ofReal (f y)) 1 := by
  have h1 := (CompleteLattice.summable (f := fun y : ℕ ↦ ENNReal.ofReal (f y))).hasSum
  rwa [← ENNReal.ofReal_tsum_of_nonneg hf hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one] at h1

/-- Heavy-tailed probability mass function `q(y) = 1 / ((y + 1) * (y + 2))` on `ℕ`. -/
noncomputable def telescopingNatPMF : PMF ℕ :=
  ⟨fun y ↦ ENNReal.ofReal (1 / (((y : ℝ) + 1) * ((y : ℝ) + 2))), by
    exact hasSum_ofReal_one (fun _ ↦ by positivity) hasSum_telescopingNat⟩

/-- Definitional unfolding of `telescopingNatPMF`. -/
theorem telescopingNatPMF_def : telescopingNatPMF =
    ⟨fun y ↦ ENNReal.ofReal (1 / (((y : ℝ) + 1) * ((y : ℝ) + 2))), telescopingNatPMF.2⟩ := rfl

/-- Evaluation of `telescopingNatPMF` at `y : ℕ`. -/
@[simp, grind =]
theorem telescopingNatPMF_apply (y : ℕ) :
    telescopingNatPMF y = ENNReal.ofReal (1 / (((y : ℝ) + 1) * ((y : ℝ) + 2))) := rfl

/-- Heavy-tailed reference probability measure on `ℕ` with singleton mass `1 / ((y + 1)(y + 2))`. -/
noncomputable def telescopingNatMeasure : Measure ℕ := telescopingNatPMF.toMeasure

/-- Definitional unfolding of `telescopingNatMeasure`. -/
theorem telescopingNatMeasure_def : telescopingNatMeasure = telescopingNatPMF.toMeasure := rfl

/-- `telescopingNatMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureTelescopingNatMeasure :
    IsProbabilityMeasure telescopingNatMeasure :=
  PMF.toMeasure.isProbabilityMeasure telescopingNatPMF

/-- Real singleton mass of `telescopingNatMeasure` at `{y}`. -/
@[simp, grind =]
theorem telescopingNatMeasure_real_singleton (y : ℕ) :
    telescopingNatMeasure.real {y} = 1 / (((y : ℝ) + 1) * ((y : ℝ) + 2)) := by
  rw [telescopingNatMeasure_def, Measure.real,
    telescopingNatPMF.toMeasure_apply_singleton y (measurableSet_singleton y),
    telescopingNatPMF_apply, ENNReal.toReal_ofReal (by positivity)]

private lemma klDiv_poissonOpticalKernel_telescopingNatMeasure_le
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    klDiv (poissonOpticalKernel lam x) telescopingNatMeasure ≤
      ENNReal.ofReal (2 * lam + 1 + 2 * x) := by
  have : IsProbabilityMeasure (poissonOpticalKernel lam x) := inferInstance
  let μ := poissonOpticalKernel lam x; let ν := telescopingNatMeasure
  have hν_pos : ∀ y : ℕ, 0 < ν.real {y} := fun y ↦ by
    rw [telescopingNatMeasure_real_singleton]; positivity
  set r : ℝ≥0 := (lam + x).toNNReal
  have hr_coe : (r : ℝ) = lam + x := Real.coe_toNNReal (lam + x) (by linarith)
  have hμ_eq : μ = poissonMeasure r := poissonOpticalKernel_apply lam x
  have hmean : HasSum (fun y : ℕ ↦ μ.real {y} * (y : ℝ)) (lam + x) := by
    have h := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
    simpa [μ, hμ_eq, poissonMeasure_real_singleton, hr_coe] using h
  have hν_sum : HasSum (fun y : ℕ ↦ ν.real {y}) 1 := by
    simpa only [ν, telescopingNatMeasure_real_singleton] using hasSum_telescopingNat
  have hu_sum : Summable (fun y : ℕ ↦ 2 * (μ.real {y} * (y : ℝ)) + ν.real {y}) :=
    (hmean.summable.mul_left 2).add hν_sum.summable
  have hu_le : ∀ y : ℕ, μ.real {y} * Real.log (μ.real {y} / ν.real {y}) + ν.real {y} - μ.real {y} ≤
      2 * (μ.real {y} * (y : ℝ)) + ν.real {y} := fun y ↦ by
    have hp0 : 0 ≤ μ.real {y} := measureReal_nonneg
    have hlog_mul : μ.real {y} * Real.log (μ.real {y} / ν.real {y}) ≤
        μ.real {y} * (2 * (y : ℝ) + 1) := by
      rcases hp0.eq_or_lt with hp_zero | hp_pos
      · simp [← hp_zero]
      · rw [Real.log_div hp_pos.ne' (hν_pos y).ne']
        have hlog_p : Real.log (μ.real {y}) ≤ 0 := Real.log_nonpos hp0 measureReal_le_one
        have hneg_log_q : -Real.log (ν.real {y}) ≤ 2 * (y : ℝ) + 1 := by
          rw [telescopingNatMeasure_real_singleton, one_div, Real.log_inv, neg_neg,
            Real.log_mul (by positivity) (by positivity)]
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (y : ℝ) + 1),
            Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (y : ℝ) + 2)]
        exact mul_le_mul_of_nonneg_left (by linarith) hp0
    linarith
  have htsum_le : ∑' y : ℕ, (2 * (μ.real {y} * (y : ℝ)) + ν.real {y}) ≤ 2 * lam + 1 + 2 * x := by
    rw [(hmean.summable.mul_left 2).tsum_add hν_sum.summable, tsum_mul_left,
      hmean.tsum_eq, hν_sum.tsum_eq]; linarith
  exact klDiv_nat_le_of_kl_term_le hν_pos hu_sum hu_le htsum_le

/-- For `0 < lam`, every admissible input distribution has finite mutual information across
`poissonOpticalKernel lam`. -/
theorem channelMutualInfo_poissonOpticalKernel_ne_top {lam E : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} (hμ : IsAdmissibleInput E μ) :
    channelMutualInfo μ (poissonOpticalKernel lam) ≠ ⊤ :=
  (lt_of_le_of_lt (channelMutualInfo_poissonOpticalKernel_le_of_klDiv_le
    (by linarith : 0 ≤ 2 * lam + 1) (by norm_num) telescopingNatMeasure
    (fun _ hx ↦ klDiv_poissonOpticalKernel_telescopingNatMeasure_le hlam hx) hμ)
    ENNReal.ofReal_lt_top).ne

/-- For `0 < lam` and `0 ≤ E`, the set of achievable channel mutual informations for
`poissonOpticalKernel lam` over admissible input distributions under budget `E` is bounded above. -/
theorem bddAbove_poissonChannelCapacity {lam E : ℝ} (hlam : 0 < lam) (hE : 0 ≤ E) :
    BddAbove ((fun μ ↦ (channelMutualInfo μ (poissonOpticalKernel lam)).toReal) ''
      {μ : Measure ℝ | IsAdmissibleInput E μ}) := by
  refine ⟨2 * lam + 1 + 2 * E, ?_⟩; rintro _ ⟨μ, hμ, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal (by linarith)
    (channelMutualInfo_poissonOpticalKernel_le_of_klDiv_le
      (by linarith : 0 ≤ 2 * lam + 1) (by norm_num) telescopingNatMeasure
      (fun _ hx ↦ klDiv_poissonOpticalKernel_telescopingNatMeasure_le hlam hx) hμ)

end CapacityFiniteness

/-! ### Auxiliary Poisson-geometric output distribution -/

section AuxiliaryDistribution

/-- Tail-matching weight `β = exp (-((η : ℝ) - lam) * Real.log ((η : ℝ) / lam))` used in the
auxiliary Poisson-geometric output distribution. -/
noncomputable def poissonAuxBeta (lam : ℝ) (η : ℕ) : ℝ :=
  Real.exp (-((η : ℝ) - lam) * Real.log ((η : ℝ) / lam))

/-- Definitional unfolding of `poissonAuxBeta`. -/
theorem poissonAuxBeta_def (lam : ℝ) (η : ℕ) :
    poissonAuxBeta lam η = Real.exp (-((η : ℝ) - lam) * Real.log ((η : ℝ) / lam)) := rfl

/-- Prefix Poisson sum `T_η = ∑ y < η, exp (-lam) * lam ^ y / y!`. -/
noncomputable def poissonAuxPrefixSum (lam : ℝ) (η : ℕ) : ℝ :=
  ∑ y ∈ Finset.range η, Real.exp (-lam) * lam ^ y / (y ! : ℝ)

/-- Definitional unfolding of `poissonAuxPrefixSum`. -/
theorem poissonAuxPrefixSum_def (lam : ℝ) (η : ℕ) :
    poissonAuxPrefixSum lam η = ∑ y ∈ Finset.range η, Real.exp (-lam) * lam ^ y / (y ! : ℝ) := rfl

private lemma poissonAuxBeta_pos (lam : ℝ) (η : ℕ) : 0 < poissonAuxBeta lam η := Real.exp_pos _

private lemma poissonAuxBeta_lt_one {lam : ℝ} {η : ℕ} (hlam : 0 < lam) (hlam_lt : lam < η) :
    poissonAuxBeta lam η < 1 := by
  rw [poissonAuxBeta_def, Real.exp_lt_one_iff]
  nlinarith [Real.log_pos ((one_lt_div hlam).mpr hlam_lt)]

private lemma poissonAuxPrefixSum_pos {lam : ℝ} {η : ℕ} (hlam : 0 < lam) (hη : 1 ≤ η) :
    0 < poissonAuxPrefixSum lam η :=
  Finset.sum_pos (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hη⟩

private lemma poissonAuxPrefixSum_lt_one {lam : ℝ} (hlam : 0 < lam) (η : ℕ) :
    poissonAuxPrefixSum lam η < 1 := by
  set r : ℝ≥0 := lam.toNNReal; have hr_coe : (r : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  have hsum := hasSum_one_poissonMeasure r; simp_rw [hr_coe] at hsum
  have htail := (hasSum_nat_add_iff' η).mpr hsum; rw [← poissonAuxPrefixSum_def] at htail
  have htail_pos : 0 < ∑' k : ℕ, Real.exp (-lam) * lam ^ (k + η) / ((k + η)! : ℝ) :=
    Summable.tsum_pos htail.summable (fun _ ↦ by positivity) 0 (by positivity)
  linarith [htail.tsum_eq]

private lemma one_le_of_lt_natCast {lam : ℝ} {η : ℕ} (hlam : 0 < lam) (hlam_lt : lam < η) :
    1 ≤ η := by
  by_contra hlt; have h0 : η = 0 := by omega
  subst h0; simp at hlam_lt; linarith

private lemma hasSum_ofReal_poissonAux {lam p : ℝ} {η : ℕ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1) (hlam_lt : lam < η) :
    HasSum (fun y : ℕ ↦
      if y < η then
        ENNReal.ofReal ((1 - poissonAuxBeta lam η) / poissonAuxPrefixSum lam η *
          (Real.exp (-lam) * lam ^ y / (y ! : ℝ)))
      else
        ENNReal.ofReal (poissonAuxBeta lam η * (1 - p) * p ^ (y - η))) 1 := by
  have hη : 1 ≤ η := one_le_of_lt_natCast hlam hlam_lt
  set β : ℝ := poissonAuxBeta lam η; set T : ℝ := poissonAuxPrefixSum lam η
  have hβ0 : 0 < β := poissonAuxBeta_pos lam η
  have hβ1 : β < 1 := poissonAuxBeta_lt_one hlam hlam_lt
  have hT0 : 0 < T := poissonAuxPrefixSum_pos hlam hη
  let f : ℕ → ℝ := fun y ↦
    if y < η then (1 - β) / T * (Real.exp (-lam) * lam ^ y / (y ! : ℝ))
    else β * (1 - p) * p ^ (y - η)
  have hf_nonneg : ∀ y : ℕ, 0 ≤ f y := fun y ↦ by
    dsimp only [f]; split_ifs
    · have : 0 < 1 - β := sub_pos.mpr hβ1; positivity
    · have : 0 < 1 - p := sub_pos.mpr hp1; positivity
  have hf_sum : HasSum f 1 := by
    rw [← hasSum_nat_add_iff' η]
    have hpref : ∑ y ∈ Finset.range η, f y = 1 - β := by
      have hcongr : ∑ y ∈ Finset.range η, f y =
          (1 - β) / T * ∑ y ∈ Finset.range η, Real.exp (-lam) * lam ^ y / (y ! : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy ↦ by
          dsimp only [f]; rw [ite_eq_left (Finset.mem_range.mp hy)]
      rw [hcongr, ← poissonAuxPrefixSum_def]; change (1 - β) / T * T = 1 - β; field_simp [hT0.ne']
    rw [hpref, sub_sub_cancel]
    have hgeom := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (β * (1 - p))
    rw [show β * (1 - p) * (1 - p)⁻¹ = β from by field_simp [(sub_pos.mpr hp1).ne']] at hgeom
    exact hgeom.congr_fun fun k ↦ by
      dsimp only [f]; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  exact (show (fun y : ℕ ↦
      if y < η then
        ENNReal.ofReal ((1 - β) / T * (Real.exp (-lam) * lam ^ y / (y ! : ℝ)))
      else
        ENNReal.ofReal (β * (1 - p) * p ^ (y - η))) = fun y ↦ ENNReal.ofReal (f y) from by
    ext y; dsimp only [f]; split_ifs <;> rfl) ▸ hasSum_ofReal_one hf_nonneg hf_sum

/-- Auxiliary Poisson-geometric probability mass function on `ℕ` for dark current `lam`, geometric
parameter `p`, and threshold `η`. -/
noncomputable def poissonAuxPMF (lam p : ℝ) (η : ℕ) : PMF ℕ :=
  ⟨fun y ↦ if h : 0 < lam ∧ 0 < p ∧ p < 1 ∧ lam < η then
    if y < η then
      ENNReal.ofReal ((1 - poissonAuxBeta lam η) / poissonAuxPrefixSum lam η *
        (Real.exp (-lam) * lam ^ y / (y ! : ℝ)))
    else
      ENNReal.ofReal (poissonAuxBeta lam η * (1 - p) * p ^ (y - η))
  else
    if y = 0 then 1 else 0, by
    split_ifs with h
    · exact hasSum_ofReal_poissonAux h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact hasSum_ite_eq 0 1⟩

/-- Definitional unfolding of `poissonAuxPMF`. -/
theorem poissonAuxPMF_def (lam p : ℝ) (η : ℕ) :
    poissonAuxPMF lam p η =
      ⟨fun y ↦ if 0 < lam ∧ 0 < p ∧ p < 1 ∧ lam < η then
        if y < η then
          ENNReal.ofReal ((1 - poissonAuxBeta lam η) / poissonAuxPrefixSum lam η *
            (Real.exp (-lam) * lam ^ y / (y ! : ℝ)))
        else
          ENNReal.ofReal (poissonAuxBeta lam η * (1 - p) * p ^ (y - η))
      else
        if y = 0 then 1 else 0, (poissonAuxPMF lam p η).2⟩ :=
  rfl

/-- Evaluation of `poissonAuxPMF lam p η` below threshold `y < η`. -/
@[simp, grind =]
theorem poissonAuxPMF_apply_lt {lam p : ℝ} {η y : ℕ} (hlam : 0 < lam) (hp0 : 0 < p)
    (hp1 : p < 1) (hlam_lt : lam < η) (hy : y < η) :
    poissonAuxPMF lam p η y =
      ENNReal.ofReal ((1 - poissonAuxBeta lam η) / poissonAuxPrefixSum lam η *
        (Real.exp (-lam) * lam ^ y / (y ! : ℝ))) := by
  change (if 0 < lam ∧ 0 < p ∧ p < 1 ∧ lam < (η : ℝ) then _ else _) = _
  rw [ite_eq_left ⟨hlam, hp0, hp1, hlam_lt⟩, ite_eq_left hy]

/-- Evaluation of `poissonAuxPMF lam p η` at or above threshold `η ≤ y`. -/
@[simp, grind =]
theorem poissonAuxPMF_apply_ge {lam p : ℝ} {η y : ℕ} (hlam : 0 < lam) (hp0 : 0 < p)
    (hp1 : p < 1) (hlam_lt : lam < η) (hy : η ≤ y) :
    poissonAuxPMF lam p η y =
      ENNReal.ofReal (poissonAuxBeta lam η * (1 - p) * p ^ (y - η)) := by
  change (if 0 < lam ∧ 0 < p ∧ p < 1 ∧ lam < (η : ℝ) then _ else _) = _
  rw [ite_eq_left ⟨hlam, hp0, hp1, hlam_lt⟩, ite_eq_right (not_lt.mpr hy)]

/-- Auxiliary Poisson-geometric output distribution on `ℕ` induced by `poissonAuxPMF lam p η`. -/
noncomputable def poissonAuxMeasure (lam p : ℝ) (η : ℕ) : Measure ℕ :=
  (poissonAuxPMF lam p η).toMeasure

/-- Definitional unfolding of `poissonAuxMeasure`. -/
theorem poissonAuxMeasure_def (lam p : ℝ) (η : ℕ) :
    poissonAuxMeasure lam p η = (poissonAuxPMF lam p η).toMeasure := rfl

/-- `poissonAuxMeasure lam p η` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasurePoissonAuxMeasure (lam p : ℝ) (η : ℕ) :
    IsProbabilityMeasure (poissonAuxMeasure lam p η) :=
  PMF.toMeasure.isProbabilityMeasure (poissonAuxPMF lam p η)

/-- Real singleton mass of `poissonAuxMeasure lam p η` below threshold `y < η`. -/
@[simp, grind =]
theorem poissonAuxMeasure_real_singleton_lt {lam p : ℝ} {η y : ℕ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p < 1) (hlam_lt : lam < η) (hy : y < η) :
    (poissonAuxMeasure lam p η).real {y} =
      (1 - poissonAuxBeta lam η) / poissonAuxPrefixSum lam η *
        (Real.exp (-lam) * lam ^ y / (y ! : ℝ)) := by
  have hβ1 : 0 < 1 - poissonAuxBeta lam η := sub_pos.mpr (poissonAuxBeta_lt_one hlam hlam_lt)
  have hT0 : 0 < poissonAuxPrefixSum lam η :=
    poissonAuxPrefixSum_pos hlam (one_le_of_lt_natCast hlam hlam_lt)
  rw [poissonAuxMeasure_def, Measure.real,
    (poissonAuxPMF lam p η).toMeasure_apply_singleton y (measurableSet_singleton y),
    poissonAuxPMF_apply_lt hlam hp0 hp1 hlam_lt hy, ENNReal.toReal_ofReal (by positivity)]

/-- Real singleton mass of `poissonAuxMeasure lam p η` at or above threshold `η ≤ y`. -/
@[simp, grind =]
theorem poissonAuxMeasure_real_singleton_ge {lam p : ℝ} {η y : ℕ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p < 1) (hlam_lt : lam < η) (hy : η ≤ y) :
    (poissonAuxMeasure lam p η).real {y} =
      poissonAuxBeta lam η * (1 - p) * p ^ (y - η) := by
  have hβ0 : 0 < poissonAuxBeta lam η := poissonAuxBeta_pos lam η
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [poissonAuxMeasure_def, Measure.real,
    (poissonAuxPMF lam p η).toMeasure_apply_singleton y (measurableSet_singleton y),
    poissonAuxPMF_apply_ge hlam hp0 hp1 hlam_lt hy, ENNReal.toReal_ofReal (by positivity)]

private lemma poissonAuxMeasure_real_singleton_pos {lam p : ℝ} {η : ℕ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p < 1) (hlam_lt : lam < η) (y : ℕ) :
    0 < (poissonAuxMeasure lam p η).real {y} := by
  rcases lt_or_ge y η with hy | hy
  · rw [poissonAuxMeasure_real_singleton_lt hlam hp0 hp1 hlam_lt hy]
    have hβ1 : 0 < 1 - poissonAuxBeta lam η := sub_pos.mpr (poissonAuxBeta_lt_one hlam hlam_lt)
    have hT0 := poissonAuxPrefixSum_pos hlam (one_le_of_lt_natCast hlam hlam_lt); positivity
  · rw [poissonAuxMeasure_real_singleton_ge hlam hp0 hp1 hlam_lt hy]
    have hβ0 := poissonAuxBeta_pos lam η; have h1p : 0 < 1 - p := sub_pos.mpr hp1; positivity

end AuxiliaryDistribution

/-! ### Pointwise linear KL bound and explicit capacity upper bound -/

section DualityUpperBound

/-- Upper-tail supremum constant appearing in the pointwise linear KL bound. -/
noncomputable def poissonUpperTailConst (lam : ℝ) (η : ℕ) : ℝ :=
  (1 + Real.log (((η : ℝ) + 1) / lam)) *
    ((η : ℝ) / (Real.sqrt (2 * Real.pi * ((η : ℝ) - 1)) * Real.exp 1) *
      ((η : ℝ) / ((η : ℝ) - 1)) ^ (η - 1))

/-- Definitional unfolding of `poissonUpperTailConst`. -/
theorem poissonUpperTailConst_def (lam : ℝ) (η : ℕ) :
    poissonUpperTailConst lam η =
      (1 + Real.log (((η : ℝ) + 1) / lam)) *
        ((η : ℝ) / (Real.sqrt (2 * Real.pi * ((η : ℝ) - 1)) * Real.exp 1) *
          ((η : ℝ) / ((η : ℝ) - 1)) ^ (η - 1)) := rfl

/-- Constant term `A(lam, p, η)` in the linear duality upper bound on `poissonChannelCapacity`. -/
noncomputable def poissonUpperConstTerm (lam p : ℝ) (η : ℕ) : ℝ :=
  -Real.log (1 - poissonAuxBeta lam η) +
    lam * (1 + Real.log (1 / p)) * (Real.exp (-lam) * lam ^ (η - 1) / ((η - 1)! : ℝ)) +
    Real.log ((η : ℝ) / lam) * (Real.exp (-lam) * lam ^ η / ((η - 1)! : ℝ))

/-- Definitional unfolding of `poissonUpperConstTerm`. -/
theorem poissonUpperConstTerm_def (lam p : ℝ) (η : ℕ) :
    poissonUpperConstTerm lam p η =
      -Real.log (1 - poissonAuxBeta lam η) +
        lam * (1 + Real.log (1 / p)) * (Real.exp (-lam) * lam ^ (η - 1) / ((η - 1)! : ℝ)) +
        Real.log ((η : ℝ) / lam) * (Real.exp (-lam) * lam ^ η / ((η - 1)! : ℝ)) := rfl

/-- Linear slope `B(lam, p, η)` in the duality upper bound on `poissonChannelCapacity`. -/
noncomputable def poissonUpperSlopeTerm (lam p : ℝ) (η : ℕ) : ℝ :=
  1 + (1 + Real.log (1 / p)) * (1 + lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) +
    Real.log ((η : ℝ) / lam) + Real.log ((η : ℝ) / lam) / Real.sqrt η +
    poissonUpperTailConst lam η / ((η : ℝ) - lam)

/-- Definitional unfolding of `poissonUpperSlopeTerm`. -/
theorem poissonUpperSlopeTerm_def (lam p : ℝ) (η : ℕ) :
    poissonUpperSlopeTerm lam p η =
      1 + (1 + Real.log (1 / p)) * (1 + lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) +
        Real.log ((η : ℝ) / lam) + Real.log ((η : ℝ) / lam) / Real.sqrt η +
        poissonUpperTailConst lam η / ((η : ℝ) - lam) := rfl

private lemma poissonUpperTailConst_nonneg {lam : ℝ} {η : ℕ} (hlam : 0 < lam)
    (hη : 2 ≤ η) (hlam_lt : lam < (η : ℝ) + 1) : 0 ≤ poissonUpperTailConst lam η := by
  rw [poissonUpperTailConst_def]
  have hlog : 0 ≤ 1 + Real.log (((η : ℝ) + 1) / lam) := by
    linarith [Real.log_pos ((one_lt_div hlam).mpr hlam_lt)]
  have hη2 : (2 : ℝ) ≤ η := by exact_mod_cast hη
  have hsub : (0 : ℝ) < (η : ℝ) - 1 := by linarith
  positivity

private lemma poissonUpperConstTerm_nonneg {lam p : ℝ} {η : ℕ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p < 1) (hlam_lt : lam < η) : 0 ≤ poissonUpperConstTerm lam p η := by
  rw [poissonUpperConstTerm_def]
  have hβ0 := poissonAuxBeta_pos lam η; have hβ1 := poissonAuxBeta_lt_one hlam hlam_lt
  have hlogβ : 0 ≤ -Real.log (1 - poissonAuxBeta lam η) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hβ1).le (by linarith))
  have hlogp : 0 ≤ 1 + Real.log (1 / p) := by linarith [Real.log_pos ((one_lt_div hp0).mpr hp1)]
  have hlogη : 0 ≤ Real.log ((η : ℝ) / lam) := Real.log_nonneg ((one_le_div hlam).mpr hlam_lt.le)
  positivity

private lemma poissonUpperSlopeTerm_nonneg {lam p : ℝ} {η : ℕ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p < 1) (hη : 2 ≤ η) (hlam_lt : lam < η) :
    0 ≤ poissonUpperSlopeTerm lam p η := by
  rw [poissonUpperSlopeTerm_def]
  have hlogp : 0 ≤ 1 + Real.log (1 / p) := by linarith [Real.log_pos ((one_lt_div hp0).mpr hp1)]
  have hlogη : 0 ≤ Real.log ((η : ℝ) / lam) := Real.log_nonneg ((one_le_div hlam).mpr hlam_lt.le)
  have htail := poissonUpperTailConst_nonneg hlam hη (by linarith); have hsub := sub_pos.mpr hlam_lt
  positivity

private lemma hasSum_poissonPMF {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun y : ℕ ↦ Real.exp (-u) * u ^ y / (y ! : ℝ)) 1 := by
  simpa only [Real.coe_toNNReal u hu] using hasSum_one_poissonMeasure u.toNNReal

private lemma neg_log_poissonAuxBeta (lam : ℝ) (η : ℕ) :
    -Real.log (poissonAuxBeta lam η) = ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam) := by
  rw [poissonAuxBeta_def, Real.log_exp]; ring

private lemma natCast_mul_poissonPMF_succ (u : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (Real.exp (-u) * u ^ (k + 1) / ((k + 1)! : ℝ)) =
      u * (Real.exp (-u) * u ^ k / (k ! : ℝ)) := by
  rw [show ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) from by
    exact_mod_cast Nat.factorial_succ k, pow_succ]
  field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]

private lemma pow_mul_factorial_le_factorial_add (η k : ℕ) : η ^ k * η ! ≤ (η + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_assoc, Nat.mul_comm η (η !), ← Nat.mul_assoc, ← Nat.add_assoc,
      Nat.factorial_succ (η + k), Nat.mul_comm (η + k + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma klDiv_prefix_le {lam p : ℝ} {η : ℕ} (hlam : 0 < lam) (hp0 : 0 < p)
    (hp1 : p < 1) (hη : 1 ≤ η) (hlam_lt : lam < η) {x : ℝ} (hx : 0 ≤ x) :
    ∑ y ∈ Finset.range η,
        (Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)) *
          Real.log ((Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)) /
            (poissonAuxMeasure lam p η).real {y}) ≤
      -Real.log (1 - poissonAuxBeta lam η) +
        lam * Real.log (1 + x / lam) +
        x * Real.log (1 + x / lam) *
          ∑ y ∈ Finset.range η, Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ) := by
  set P : ℕ → ℝ := fun y ↦ Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)
  set R : ℕ → ℝ := fun y ↦ (poissonAuxMeasure lam p η).real {y}
  set β : ℝ := poissonAuxBeta lam η
  set T : ℝ := poissonAuxPrefixSum lam η
  have hβ1 : β < 1 := poissonAuxBeta_lt_one hlam hlam_lt
  have hT0 : 0 < T := poissonAuxPrefixSum_pos hlam hη
  have hT1 : T < 1 := poissonAuxPrefixSum_lt_one hlam η
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1x : 0 < 1 + x / lam := by positivity
  have hP_nonneg : ∀ y : ℕ, 0 ≤ P y := fun y ↦ by dsimp only [P]; positivity
  have hterm : ∀ y ∈ Finset.range η,
      P y * Real.log (P y / R y) ≤
        -Real.log (1 - β) * P y + Real.log (1 + x / lam) * ((y : ℝ) * P y) := by
    intro y hy
    have hdiv_eq : P y / R y = (T / (1 - β)) * Real.exp (-x) * (1 + x / lam) ^ y := by
      dsimp only [P, R]
      rw [poissonAuxMeasure_real_singleton_lt hlam hp0 hp1 hlam_lt (Finset.mem_range.mp hy),
        show Real.exp (-(lam + x)) = Real.exp (-lam) * Real.exp (-x) from by
          rw [← Real.exp_add]; congr 1; ring,
        show (lam + x) ^ y = lam ^ y * (1 + x / lam) ^ y from by
          rw [← mul_pow]; congr 1; field_simp [hlam.ne']]
      dsimp only [β, T]
      field_simp [hlam.ne', (by positivity : (y ! : ℝ) ≠ 0), h1β.ne', hT0.ne',
        Real.exp_ne_zero (-lam)]
    have hlog_eq : Real.log (P y / R y) =
        Real.log T - Real.log (1 - β) - x + (y : ℝ) * Real.log (1 + x / lam) := by
      rw [hdiv_eq, Real.log_mul (mul_pos (div_pos hT0 h1β) (Real.exp_pos (-x))).ne'
        (pow_pos h1x y).ne', Real.log_mul (div_pos hT0 h1β).ne' (Real.exp_pos (-x)).ne',
        Real.log_div hT0.ne' h1β.ne', Real.log_exp, Real.log_pow]; ring
    have hlogT : Real.log T ≤ 0 := Real.log_nonpos hT0.le hT1.le
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : Real.log (P y / R y) ≤ -Real.log (1 - β) + (y : ℝ) * Real.log (1 + x / lam))
      (hP_nonneg y)
    linarith
  have hsum_le : ∑ y ∈ Finset.range η, P y * Real.log (P y / R y) ≤
      -Real.log (1 - β) * (∑ y ∈ Finset.range η, P y) +
        Real.log (1 + x / lam) * (∑ y ∈ Finset.range η, (y : ℝ) * P y) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_le : ∑ y ∈ Finset.range η, P y ≤ 1 :=
    sum_le_hasSum (Finset.range η) (fun y _ ↦ hP_nonneg y) (hasSum_poissonPMF (by linarith))
  have hlogβ_nonneg : 0 ≤ -Real.log (1 - β) :=
    neg_nonneg.mpr (Real.log_nonpos h1β.le (by linarith [poissonAuxBeta_pos lam η]))
  have hterm1 : -Real.log (1 - β) * (∑ y ∈ Finset.range η, P y) ≤ -Real.log (1 - β) :=
    (mul_le_mul_of_nonneg_left hS_le hlogβ_nonneg).trans_eq (mul_one _)
  have hyP_le : ∑ y ∈ Finset.range η, (y : ℝ) * P y ≤
      (lam + x) * ∑ y ∈ Finset.range η, P y := by
    have hrew : ∑ y ∈ Finset.range η, (y : ℝ) * P y =
        (lam + x) * ∑ k ∈ Finset.range (η - 1), P k := by
      conv_lhs => rw [← Nat.sub_add_cancel hη, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      dsimp only [P]
      simp_rw [natCast_mul_poissonPMF_succ (lam + x)]
      rw [← Finset.mul_sum]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le η 1))
        (fun k _ _ ↦ hP_nonneg k)) (by linarith)
  have hlog1x_nonneg : 0 ≤ Real.log (1 + x / lam) :=
    Real.log_nonneg (by linarith [div_nonneg hx hlam.le])
  have h1 := mul_le_mul_of_nonneg_left hyP_le hlog1x_nonneg
  have h2 : Real.log (1 + x / lam) * ((lam + x) * ∑ y ∈ Finset.range η, P y) =
      lam * Real.log (1 + x / lam) * (∑ y ∈ Finset.range η, P y) +
        x * Real.log (1 + x / lam) * ∑ y ∈ Finset.range η, P y := by ring
  have h3 : lam * Real.log (1 + x / lam) * (∑ y ∈ Finset.range η, P y) ≤
      lam * Real.log (1 + x / lam) * 1 := by gcongr
  linarith

private lemma tail_integrand_le {lam p : ℝ} {η : ℕ} (hlam : 0 < lam) (hp0 : 0 < p)
    (hp1 : p < 1) (hη : 1 ≤ η) (hlam_lt : lam < η) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    let P : ℕ → ℝ := fun y ↦ Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)
    let R : ℕ → ℝ := fun y ↦ (poissonAuxMeasure lam p η).real {y}
    let C : ℝ := -Real.log (1 - p) - lam - (η : ℝ) * Real.log (1 / p) -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ))
    P (k + η) * Real.log (P (k + η) / R (k + η)) ≤
      (-Real.log (poissonAuxBeta lam η) + C) * P (k + η) +
        (1 + Real.log (1 / p)) * (lam + x) * P (k + η - 1) +
        (if lam + x < η then 0 else (lam + x) * P (k + η) - (lam + x) * P (k + η - 1)) := by
  intro P R C
  set y : ℕ := k + η
  have hy_ge : η ≤ y := Nat.le_add_left η k
  have hy_pos : 0 < y := lt_of_lt_of_le hη hy_ge
  have hy_real_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy_pos
  have hP_pos : 0 < P y := by dsimp only [P]; positivity
  set β : ℝ := poissonAuxBeta lam η
  have hβ0 : 0 < β := poissonAuxBeta_pos lam η
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hdiv_eq : P y / R y =
      (Real.exp (-(lam + x)) * ((lam + x) / p) ^ y) /
        (β * (1 - p) * (1 / p) ^ η * (y ! : ℝ)) := by
    dsimp only [P, R]
    rw [poissonAuxMeasure_real_singleton_ge hlam hp0 hp1 hlam_lt hy_ge,
      pow_sub₀ p hp0.ne' hy_ge, div_pow, one_div_pow]
    dsimp only [β]
    field_simp [hp0.ne', h1p.ne', hβ0.ne', (by positivity : (y ! : ℝ) ≠ 0)]
  have hlog_eq : Real.log (P y / R y) =
      -(lam + x) + (y : ℝ) * (Real.log (lam + x) + Real.log (1 / p)) -
        Real.log β - Real.log (1 - p) - (η : ℝ) * Real.log (1 / p) - Real.log (y ! : ℝ) := by
    have hfac_pos : (0 : ℝ) < y ! := Nat.cast_pos.mpr (Nat.factorial_pos y)
    rw [hdiv_eq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) y).ne', Real.log_exp,
      Real.log_pow, show (lam + x) / p = (lam + x) * (1 / p) from by ring,
      Real.log_mul (by linarith) (one_div_pos.mpr hp0).ne',
      Real.log_mul (mul_pos (mul_pos hβ0 h1p) (pow_pos (one_div_pos.mpr hp0) η)).ne' hfac_pos.ne',
      Real.log_mul (mul_pos hβ0 h1p).ne' (pow_pos (one_div_pos.mpr hp0) η).ne',
      Real.log_mul hβ0.ne' h1p.ne', Real.log_pow]; ring
  have hstirl_log :
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ)) + (y : ℝ) * Real.log y - (y : ℝ) ≤
        Real.log (y ! : ℝ) := by
    have hlog_st := Real.log_le_log (by positivity) (Stirling.le_factorial_stirling y)
    have hlog_low : Real.log (Real.sqrt (2 * Real.pi * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * (y : ℝ)) + (y : ℝ) * Real.log y - (y : ℝ) := by
      rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (pow_pos (by positivity) y).ne',
        Real.log_sqrt (by positivity), Real.log_pow,
        Real.log_div hy_real_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]; ring
    have hη_pos : (0 : ℝ) < η := Nat.cast_pos.mpr hη
    have hηy : (η : ℝ) ≤ y := by exact_mod_cast hy_ge
    have hlog_ηy := Real.log_le_log (by positivity : 0 < 2 * Real.pi * (η : ℝ))
      (by gcongr : 2 * Real.pi * (η : ℝ) ≤ 2 * Real.pi * (y : ℝ))
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left
    (by dsimp only [C]; linarith : Real.log (P y / R y) ≤
      (-Real.log β + C) + (1 + Real.log (1 / p)) * (y : ℝ) +
        (Real.log (lam + x) - Real.log y) * (y : ℝ)) hP_pos.le
  have hyP_eq : (y : ℝ) * P y = (lam + x) * P (y - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hy_pos).symm]
    exact natCast_mul_poissonPMF_succ (lam + x) (y - 1)
  have htail_diff :
      (Real.log (lam + x) - Real.log y) * ((y : ℝ) * P y) ≤
        if lam + x < η then 0 else (lam + x) * P y - (lam + x) * P (y - 1) := by
    split_ifs with hlt
    · have hy_ge_real : (η : ℝ) ≤ y := by exact_mod_cast hy_ge
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))) (by positivity)
    · have hlog_sub : Real.log (lam + x) - Real.log y ≤ (lam + x) / y - 1 := by
        rw [← Real.log_div (by linarith) hy_real_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hy_real_pos)
      have h1 := mul_le_mul_of_nonneg_right hlog_sub (by positivity : 0 ≤ (y : ℝ) * P y)
      have h2 : ((lam + x) / y - 1) * ((y : ℝ) * P y) =
          (lam + x) * P y - (lam + x) * P (y - 1) := by rw [← hyP_eq]; field_simp [hy_real_pos.ne']
      linarith
  have h1p_eq : (1 + Real.log (1 / p)) * ((y : ℝ) * P y) =
      (1 + Real.log (1 / p)) * (lam + x) * P (y - 1) := by rw [hyP_eq]; ring
  linarith

private lemma klDiv_tail_le {lam p : ℝ} {η : ℕ} (hlam : 0 < lam) (hp0 : 0 < p)
    (hp1 : p < 1) (hη : 3 ≤ η) (hlam_lt : lam < (η : ℝ) - 1)
    (hthresh : -Real.log (1 - p) - lam - (η : ℝ) * Real.log (1 / p) -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ)) + lam * (1 + Real.log (1 / p)) ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) :
    let P : ℕ → ℝ := fun y ↦ Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)
    let R : ℕ → ℝ := fun y ↦ (poissonAuxMeasure lam p η).real {y}
    Summable (fun k : ℕ ↦ P (k + η) * Real.log (P (k + η) / R (k + η))) ∧
      ∑' k : ℕ, P (k + η) * Real.log (P (k + η) / R (k + η)) ≤
        -Real.log (poissonAuxBeta lam η) * (∑' k : ℕ, P (k + η)) +
          lam * (1 + Real.log (1 / p)) * (Real.exp (-lam) * lam ^ (η - 1) / ((η - 1)! : ℝ)) +
          (1 + Real.log (1 / p)) *
            (1 + lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) * x := by
  intro P R
  have hη1 : 1 ≤ η := by omega
  have hlam_lt_η : lam < η := by linarith
  set β : ℝ := poissonAuxBeta lam η
  set C : ℝ := -Real.log (1 - p) - lam - (η : ℝ) * Real.log (1 / p) -
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ))
  have hP_hasSum : HasSum P 1 := hasSum_poissonPMF (by linarith)
  have hP_shift : Summable (fun k : ℕ ↦ P (k + η)) :=
    (summable_nat_add_iff η).mpr hP_hasSum.summable
  have hP_pred : Summable (fun k : ℕ ↦ P (k + η - 1)) :=
    ((summable_nat_add_iff (η - 1)).mpr hP_hasSum.summable).congr fun k ↦ by congr 1; omega
  have hR_sum : Summable (fun k : ℕ ↦ R (k + η)) :=
    (summable_nat_add_iff η).mpr (hasSum_measureReal_singleton (poissonAuxMeasure lam p η)).summable
  let f : ℕ → ℝ := fun k ↦ P (k + η) * Real.log (P (k + η) / R (k + η))
  let u1 : ℕ → ℝ := fun k ↦ (-Real.log β + C) * P (k + η)
  let u2 : ℕ → ℝ := fun k ↦ (1 + Real.log (1 / p)) * (lam + x) * P (k + η - 1)
  let u3 : ℕ → ℝ := fun k ↦
    if lam + x < η then 0 else (lam + x) * P (k + η) - (lam + x) * P (k + η - 1)
  have hu1 : Summable u1 := hP_shift.mul_left (-Real.log β + C)
  have hu2 : Summable u2 := hP_pred.mul_left ((1 + Real.log (1 / p)) * (lam + x))
  have hu3 : Summable u3 := by
    by_cases hlt : lam + x < η
    · simp only [u3, ite_eq_left hlt]; exact summable_zero
    · simp only [u3, ite_eq_right hlt]; exact (hP_shift.mul_left _).sub (hP_pred.mul_left _)
  have hu_sum : Summable (fun k ↦ u1 k + u2 k + u3 k) := (hu1.add hu2).add hu3
  have hf_le := tail_integrand_le hlam hp0 hp1 hη1 hlam_lt_η hx
  let g : ℕ → ℝ := fun k ↦ f k + R (k + η) - P (k + η)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    have hp : 0 ≤ P (k + η) := by dsimp only [P]; positivity
    have hq : 0 < R (k + η) := poissonAuxMeasure_real_singleton_pos hlam hp0 hp1 hlam_lt_η (k + η)
    have hkl : klFun (P (k + η) / R (k + η)) * R (k + η) = g k := by
      rw [klFun_apply]; dsimp only [g, f]; field_simp [hq.ne']
    exact hkl ▸ mul_nonneg (klFun_nonneg (div_nonneg hp hq.le)) hq.le
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg (fun k ↦ by
    have h1 : f k ≤ u1 k + u2 k + u3 k := hf_le k
    have hp : 0 ≤ P (k + η) := by dsimp only [P]; positivity
    dsimp only [g]; linarith) (hu_sum.add hR_sum)
  have hf_sum : Summable f :=
    ((hg_sum.sub hR_sum).add hP_shift).congr fun k ↦ by dsimp only [g]; ring
  refine ⟨hf_sum, ?_⟩
  have htsum_le : ∑' k : ℕ, f k ≤ (∑' k : ℕ, u1 k) + (∑' k : ℕ, u2 k) + ∑' k : ℕ, u3 k := by
    rw [← hu1.tsum_add hu2, ← (hu1.add hu2).tsum_add hu3]
    exact hf_sum.tsum_le_tsum hf_le hu_sum
  have hpred_eq : ∑' k : ℕ, P (k + η - 1) = P (η - 1) + ∑' k : ℕ, P (k + η) := by
    rw [hP_pred.tsum_eq_zero_add, zero_add]
    exact congrArg (P (η - 1) + ·) (tsum_congr fun k ↦ by congr 1; omega)
  have hpred_le_one : ∑' k : ℕ, P (k + η - 1) ≤ 1 := by
    rw [show (fun k : ℕ ↦ P (k + η - 1)) = fun k : ℕ ↦ P (k + (η - 1)) from by
        ext k; congr 1; omega, ((hasSum_nat_add_iff' (η - 1)).mpr hP_hasSum).tsum_eq]
    linarith [Finset.sum_nonneg fun y (_ : y ∈ Finset.range (η - 1)) ↦
      (by dsimp only [P]; positivity : 0 ≤ P y)]
  have hu3_le : ∑' k : ℕ, u3 k ≤ 0 := by
    by_cases hlt : lam + x < η
    · simp only [u3, ite_eq_left hlt, tsum_zero, le_rfl]
    · simp only [u3, ite_eq_right hlt]
      rw [(hP_shift.mul_left (lam + x)).tsum_sub (hP_pred.mul_left (lam + x)),
        tsum_mul_left, tsum_mul_left, hpred_eq]
      have : 0 ≤ P (η - 1) := by dsimp only [P]; positivity
      nlinarith
  have hu1_eq : ∑' k : ℕ, u1 k =
      -Real.log β * (∑' k : ℕ, P (k + η)) + C * (∑' k : ℕ, P (k + η)) := by
    dsimp only [u1]; rw [tsum_mul_left]; ring
  have h1p_pos : 0 ≤ 1 + Real.log (1 / p) := by linarith [Real.log_pos ((one_lt_div hp0).mpr hp1)]
  have hu2_le : ∑' k : ℕ, u2 k ≤
      lam * (1 + Real.log (1 / p)) * P (η - 1) +
        lam * (1 + Real.log (1 / p)) * (∑' k : ℕ, P (k + η)) + (1 + Real.log (1 / p)) * x := by
    dsimp only [u2]; rw [tsum_mul_left]
    have hx_part : (1 + Real.log (1 / p)) * x * (∑' k : ℕ, P (k + η - 1)) ≤
        (1 + Real.log (1 / p)) * x * 1 := by gcongr
    linarith [show (1 + Real.log (1 / p)) * (lam + x) * (∑' k : ℕ, P (k + η - 1)) =
      lam * (1 + Real.log (1 / p)) * P (η - 1) +
        lam * (1 + Real.log (1 / p)) * (∑' k : ℕ, P (k + η)) +
        (1 + Real.log (1 / p)) * x * (∑' k : ℕ, P (k + η - 1)) from by rw [hpred_eq]; ring]
  have hC_drop : (C + lam * (1 + Real.log (1 / p))) * (∑' k : ℕ, P (k + η)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hthresh (tsum_nonneg fun k ↦ by dsimp only [P]; positivity)
  have hslope := poissonPMF_pred_le_linear hlam hη hlam_lt hx
  change P (η - 1) ≤ Real.exp (-lam) * lam ^ (η - 1) / ((η - 1)! : ℝ) +
    x / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) at hslope
  have hmul_slope : lam * (1 + Real.log (1 / p)) * P (η - 1) ≤
      lam * (1 + Real.log (1 / p)) * (Real.exp (-lam) * lam ^ (η - 1) / ((η - 1)! : ℝ)) +
        (1 + Real.log (1 / p)) * (lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) * x := by
    have h1 := mul_le_mul_of_nonneg_left hslope (mul_nonneg hlam.le h1p_pos); rw [mul_add] at h1
    linarith [show lam * (1 + Real.log (1 / p)) * (x / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) =
      (1 + Real.log (1 / p)) * (lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) * x from by ring]
  rw [show (1 + Real.log (1 / p)) * (1 + lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) * x =
    (1 + Real.log (1 / p)) * x +
      (1 + Real.log (1 / p)) * (lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) * x from by ring]
  linarith

private lemma c3_pointwise_le {lam : ℝ} {η : ℕ} (hlam : 0 < lam)
    (h1 : 4 * lam ≤ η) (h2 : 16 ≤ η)
    (h3 : (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * Real.exp 1 * Real.sqrt (2 * Real.pi))
    {x : ℝ} (hx : 0 ≤ x) :
    let P : ℕ → ℝ := fun y ↦ Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)
    let S_head : ℝ := ∑ y ∈ Finset.range η, P y
    let S_tail : ℝ := ∑' k : ℕ, P (k + η)
    x * Real.log (1 + x / lam) * S_head + (-Real.log (poissonAuxBeta lam η)) * S_tail ≤
      Real.log ((η : ℝ) / lam) * (Real.exp (-lam) * lam ^ η / ((η - 1)! : ℝ)) +
        (Real.log ((η : ℝ) / lam) + Real.log ((η : ℝ) / lam) / Real.sqrt η +
          poissonUpperTailConst lam η / ((η : ℝ) - lam)) * x := by
  intro P S_head S_tail
  have hη1 : 1 ≤ η := by omega
  have hη2 : 2 ≤ η := by omega
  have hη_pos : (0 : ℝ) < η := Nat.cast_pos.mpr hη1
  have hlam_lt : lam < η := by linarith
  have hsub_pos : 0 < (η : ℝ) - lam := sub_pos.mpr hlam_lt
  have hlogη_pos : 0 < Real.log ((η : ℝ) / lam) := Real.log_pos ((one_lt_div hlam).mpr hlam_lt)
  rw [neg_log_poissonAuxBeta]
  have hP_hasSum : HasSum P 1 := hasSum_poissonPMF (by linarith)
  have hP_nonneg : ∀ y : ℕ, 0 ≤ P y := fun y ↦ by dsimp only [P]; positivity
  have hS_head_nn : 0 ≤ S_head := Finset.sum_nonneg fun y _ ↦ hP_nonneg y
  have hS_tail_nn : 0 ≤ S_tail := tsum_nonneg fun k ↦ hP_nonneg (k + η)
  have hS_sum : S_head + S_tail = 1 := by
    have hS_tail_eq : S_tail = 1 - S_head :=
      ((hasSum_nat_add_iff' η).mpr hP_hasSum).tsum_eq
    linarith
  have hconst_nn : 0 ≤ Real.log ((η : ℝ) / lam) *
      (Real.exp (-lam) * lam ^ η / ((η - 1)! : ℝ)) := by positivity
  have htail_const_nn := poissonUpperTailConst_nonneg hlam hη2 (by linarith)
  have hsqrt_nn : 0 ≤ (Real.log ((η : ℝ) / lam) / Real.sqrt η) * x := by positivity
  have hm_nn : 0 ≤ (poissonUpperTailConst lam η / ((η : ℝ) - lam)) * x := by positivity
  by_cases hx_le : x ≤ (η : ℝ) - lam
  · have hlog_le : Real.log (1 + x / lam) ≤ Real.log ((η : ℝ) / lam) := by
      refine Real.log_le_log (by positivity) ?_
      have hdiv : 1 + x / lam ≤ 1 + ((η : ℝ) - lam) / lam := by gcongr
      linarith [show 1 + ((η : ℝ) - lam) / lam = (η : ℝ) / lam from by field_simp [hlam.ne']; ring]
    have h1_le : x * Real.log (1 + x / lam) * S_head ≤
        x * Real.log ((η : ℝ) / lam) * S_head := by gcongr
    have hrew : x * Real.log ((η : ℝ) / lam) * S_head +
        ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam) * S_tail =
        Real.log ((η : ℝ) / lam) * x +
          Real.log ((η : ℝ) / lam) * (((η : ℝ) - (lam + x)) * S_tail) := by
      rw [show S_head = 1 - S_tail from by linarith]; ring
    have htail_bound : ((η : ℝ) - (lam + x)) * S_tail ≤
        Real.exp (-(lam + x)) * (lam + x) ^ η / ((η - 1)! : ℝ) := by
      rcases hx_le.eq_or_lt with rfl | hx_lt
      · rw [show (η : ℝ) - (lam + ((η : ℝ) - lam)) = 0 from by ring, zero_mul]; positivity
      · set u : ℝ := lam + x; have hu_pos : 0 < u := by linarith
        have hq_lt : u / η < 1 := (div_lt_one hη_pos).mpr (by linarith)
        let c : ℝ := Real.exp (-u) * u ^ η / (η ! : ℝ)
        have hterm_le : ∀ k : ℕ, P (k + η) ≤ c * (u / η) ^ k := fun k ↦ by
          dsimp only [P, c]; rw [add_comm k η, pow_add, div_pow]
          have hpow_fac : ((η ^ k * η ! : ℕ) : ℝ) ≤ ((η + k)! : ℝ) := by
            exact_mod_cast pow_mul_factorial_le_factorial_add η k
          push_cast at hpow_fac
          have hdiv_fac :=
            one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (η : ℝ) ^ k * (η ! : ℝ)) hpow_fac
          rw [show Real.exp (-(lam + x)) * ((lam + x) ^ η * (lam + x) ^ k) / ((η + k)! : ℝ) =
              Real.exp (-u) * u ^ η * u ^ k * (1 / ((η + k)! : ℝ)) from by dsimp only [u]; ring,
            show Real.exp (-u) * u ^ η / (η ! : ℝ) * (u ^ k / (η : ℝ) ^ k) =
              Real.exp (-u) * u ^ η * u ^ k * (1 / ((η : ℝ) ^ k * (η ! : ℝ))) from by ring]
          exact mul_le_mul_of_nonneg_left hdiv_fac (by positivity)
        have hgeom := (hasSum_geometric_of_lt_one (by positivity) hq_lt).mul_left c
        have hS_le : S_tail ≤ c * (1 - u / η)⁻¹ := by
          rw [← hgeom.tsum_eq]
          exact ((summable_nat_add_iff η).mpr hP_hasSum.summable).tsum_le_tsum
            hterm_le hgeom.summable
        refine (mul_le_mul_of_nonneg_left hS_le (by linarith : 0 ≤ (η : ℝ) - u)).trans_eq ?_
        dsimp only [c]
        rw [show (η ! : ℝ) = (η : ℝ) * ((η - 1)! : ℝ) from by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : η ≠ 0)).symm]
        have hηu_ne : (η : ℝ) - u ≠ 0 := by linarith
        field_simp [hη_pos.ne', (sub_pos.mpr hq_lt).ne', hηu_ne,
          (by positivity : ((η - 1)! : ℝ) ≠ 0)]
    have hlin := exp_neg_mul_pow_le_linear hlam h1 h2 h3 hx
    have hfac_pos : (0 : ℝ) < (η - 1)! := Nat.cast_pos.mpr (Nat.factorial_pos (η - 1))
    have hdiv_lin : Real.exp (-(lam + x)) * (lam + x) ^ η / ((η - 1)! : ℝ) ≤
        Real.exp (-lam) * lam ^ η / ((η - 1)! : ℝ) + x / Real.sqrt η :=
      (div_le_div_of_nonneg_right hlin hfac_pos.le).trans_eq (by field_simp [hfac_pos.ne'])
    have h1' := mul_le_mul_of_nonneg_left (htail_bound.trans hdiv_lin) hlogη_pos.le
    rw [mul_add] at h1'
    linarith [show Real.log ((η : ℝ) / lam) * (x / Real.sqrt η) =
      (Real.log ((η : ℝ) / lam) / Real.sqrt η) * x from by ring]
  · push Not at hx_le
    have hrew : x * Real.log (1 + x / lam) * S_head +
        ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam) * S_tail =
        ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam) +
          (x * Real.log (1 + x / lam) - ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam)) * S_head := by
      rw [show S_tail = 1 - S_head from by linarith]; ring
    have hfirst_le : ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam) ≤ Real.log ((η : ℝ) / lam) * x := by
      have h1' := mul_le_mul_of_nonneg_right hx_le.le hlogη_pos.le; linarith
    set g : ℝ → ℝ := fun ξ ↦ ξ * Real.log (1 + ξ / lam)
    set g' : ℝ → ℝ := fun ξ ↦ Real.log (1 + ξ / lam) + ξ / (lam + ξ)
    have hg_deriv : ∀ ξ : ℝ, (η : ℝ) - lam ≤ ξ → HasDerivAt g (g' ξ) ξ := fun ξ hξ ↦ by
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hsub_pos hξ
      have hmul := (hasDerivAt_id ξ).mul
        (((hasDerivAt_id ξ).div_const lam).const_add 1 |>.log
          (add_pos one_pos (div_pos hξ_pos hlam)).ne')
      exact (show g' ξ = 1 * Real.log (1 + ξ / lam) + ξ * ((1 / lam) / (1 + ξ / lam)) from by
        dsimp only [g']; field_simp [hlam.ne', (by linarith : lam + ξ ≠ 0)]) ▸ hmul
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_le
      (fun ξ hξ ↦ (hg_deriv ξ hξ.1).continuousAt.continuousWithinAt) (fun ξ hξ ↦ hg_deriv ξ hξ.1.le)
    have hc_pos : 0 < c := lt_trans hsub_pos hc_mem.1
    have hg'c : g' c ≤ 1 + Real.log (1 + x / lam) := by
      have hlog_c := Real.log_le_log (by positivity : 0 < 1 + c / lam)
        (by have := hc_mem.2.le; gcongr : 1 + c / lam ≤ 1 + x / lam)
      have hfrac_c : c / (lam + c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hmvt : x * Real.log (1 + x / lam) - ((η : ℝ) - lam) * Real.log ((η : ℝ) / lam) ≤
        (1 + Real.log (1 + x / lam)) * (x + lam - η) := by
      have hid_eta : 1 + ((η : ℝ) - lam) / lam = (η : ℝ) / lam := by field_simp [hlam.ne']; ring
      rw [hc_eq, div_le_iff₀ (sub_pos.mpr hx_le)] at hg'c
      change x * Real.log (1 + x / lam) - ((η : ℝ) - lam) * Real.log (1 + ((η : ℝ) - lam) / lam) ≤
        (1 + Real.log (1 + x / lam)) * (x - ((η : ℝ) - lam)) at hg'c
      rw [hid_eta] at hg'c; linarith
    have hlog1x_pos : 0 ≤ 1 + Real.log (1 + x / lam) := by
      linarith [Real.log_nonneg (by linarith [div_nonneg hx hlam.le] : 1 ≤ 1 + x / lam)]
    have hhead_bound : (x + lam - η) * S_head ≤
        Real.exp (-(lam + x)) * (lam + x) ^ η / ((η - 1)! : ℝ) := by
      have hrew_sum : (x + lam - η) * S_head =
          (∑ y ∈ Finset.range η, (lam + x) * P y) - (η : ℝ) * ∑ y ∈ Finset.range η, P y := by
        dsimp only [S_head]
        simp_rw [Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      have hsum_succ : ∑ y ∈ Finset.range η, (lam + x) * P y ≤
          (η : ℝ) * ∑ y ∈ Finset.range η, P (y + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [(natCast_mul_poissonPMF_succ (lam + x) y).symm]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.mem_range.mp hy) (hP_nonneg (y + 1))
      have htele : (∑ y ∈ Finset.range η, P (y + 1)) - (∑ y ∈ Finset.range η, P y) ≤ P η := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_sub P η]; linarith [hP_nonneg 0]
      have hη_P : (η : ℝ) * P η = Real.exp (-(lam + x)) * (lam + x) ^ η / ((η - 1)! : ℝ) := by
        dsimp only [P]
        rw [show (η ! : ℝ) = (η : ℝ) * ((η - 1)! : ℝ) from by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : η ≠ 0)).symm]
        field_simp [hη_pos.ne']
      have h2' := mul_le_mul_of_nonneg_left htele hη_pos.le; linarith
    have hsup := one_add_log_mul_exp_neg_mul_pow_le hlam hη2 (by linarith) hx_le
    rw [← poissonUpperTailConst_def] at hsup
    have h1' := mul_le_mul_of_nonneg_right hmvt hS_head_nn
    have h2' := (mul_le_mul_of_nonneg_left hhead_bound hlog1x_pos).trans hsup
    have h3' := mul_le_mul_of_nonneg_left ((one_le_div hsub_pos).mpr hx_le.le) htail_const_nn
    have ha1 : ((1 + Real.log (1 + x / lam)) * (x - ((η : ℝ) - lam))) * S_head =
        (1 + Real.log (1 + x / lam)) * ((x + lam - η) * S_head) := by ring
    have ha2 : poissonUpperTailConst lam η * (x / ((η : ℝ) - lam)) =
        (poissonUpperTailConst lam η / ((η : ℝ) - lam)) * x := by ring
    linarith

/-- Pointwise linear-in-`x` relative entropy bound between `poissonOpticalKernel lam x` and
`poissonAuxMeasure lam p η` for all `0 ≤ x` when `η` satisfies the threshold and slope
conditions. -/
theorem klDiv_poissonOpticalKernel_poissonAuxMeasure_le
    {lam p : ℝ} {η : ℕ} (hlam : 0 < lam) (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : 4 * lam ≤ η) (h2 : 16 ≤ η)
    (h3 : (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * Real.exp 1 * Real.sqrt (2 * Real.pi))
    (hthresh : -Real.log (1 - p) - lam - (η : ℝ) * Real.log (1 / p) -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ)) + lam * (1 + Real.log (1 / p)) ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) :
    klDiv (poissonOpticalKernel lam x) (poissonAuxMeasure lam p η) ≤
      ENNReal.ofReal (poissonUpperConstTerm lam p η + poissonUpperSlopeTerm lam p η * x) := by
  have : IsProbabilityMeasure (poissonOpticalKernel lam x) := inferInstance
  let μ := poissonOpticalKernel lam x
  let ν := poissonAuxMeasure lam p η
  have hη1 : 1 ≤ η := by omega
  have hη3 : 3 ≤ η := by omega
  have hlam_lt_η : lam < η := by linarith
  have hη16 : (16 : ℝ) ≤ η := by exact_mod_cast h2
  have hlam_lt_pred : lam < (η : ℝ) - 1 := by linarith
  have hν_pos := poissonAuxMeasure_real_singleton_pos hlam hp0 hp1 hlam_lt_η
  set P : ℕ → ℝ := fun y ↦ Real.exp (-(lam + x)) * (lam + x) ^ y / (y ! : ℝ)
  have hμ_eq : ∀ y : ℕ, μ.real {y} = P y := fun y ↦
    poissonOpticalKernel_real_singleton (by linarith) y
  let f : ℕ → ℝ := fun y ↦ μ.real {y} * Real.log (μ.real {y} / ν.real {y})
  obtain ⟨hf_tail_sum, hf_tail_le⟩ := klDiv_tail_le hlam hp0 hp1 hη3 hlam_lt_pred hthresh hx
  have hf_sum : Summable f :=
    (summable_nat_add_iff η).mp (hf_tail_sum.congr fun k ↦ by dsimp only [f]; rw [hμ_eq (k + η)])
  refine klDiv_nat_le_of_mul_log_le hν_pos hf_sum (fun _ ↦ le_rfl) ?_
  have htsum_eq : ∑' y : ℕ, f y = (∑ y ∈ Finset.range η, f y) + ∑' k : ℕ, f (k + η) := by
    linarith [((hasSum_nat_add_iff' η).mpr hf_sum.hasSum).tsum_eq]
  have hsum1 :
      ∑ y ∈ Finset.range η, f y = ∑ y ∈ Finset.range η, P y * Real.log (P y / ν.real {y}) :=
    Finset.sum_congr rfl fun y _ ↦ by dsimp only [f]; rw [hμ_eq y]
  have hsum2 :
      ∑' k : ℕ, f (k + η) = ∑' k : ℕ, P (k + η) * Real.log (P (k + η) / ν.real {k + η}) :=
    tsum_congr fun k ↦ by dsimp only [f]; rw [hμ_eq (k + η)]
  rw [htsum_eq, hsum1, hsum2]
  have hpref_le := klDiv_prefix_le hlam hp0 hp1 hη1 hlam_lt_η hx
  have hc3_le := c3_pointwise_le hlam h1 h2 h3 hx
  have hlam_log_le : lam * Real.log (1 + x / lam) ≤ x := by
    have h1' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / lam)
    have h3' := mul_le_mul_of_nonneg_left (by linarith : Real.log (1 + x / lam) ≤ x / lam) hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at h3'
  dsimp only [P, ν] at hpref_le hf_tail_le hc3_le
  rw [poissonUpperConstTerm_def, poissonUpperSlopeTerm_def]; linarith

/-- Explicit upper bound on `poissonChannelCapacity lam E` for `0 ≤ E` when `η` satisfies the
threshold and slope conditions. -/
theorem poissonChannelCapacity_le_of_aux
    {lam p E : ℝ} {η : ℕ} (hlam : 0 < lam) (hE : 0 ≤ E) (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : 4 * lam ≤ η) (h2 : 16 ≤ η)
    (h3 : (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * Real.exp 1 * Real.sqrt (2 * Real.pi))
    (hthresh : -Real.log (1 - p) - lam - (η : ℝ) * Real.log (1 / p) -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ)) + lam * (1 + Real.log (1 / p)) ≤ 0) :
    poissonChannelCapacity lam E ≤
      poissonUpperConstTerm lam p η + poissonUpperSlopeTerm lam p η * E :=
  poissonChannelCapacity_le_of_klDiv_le hE
    (poissonUpperConstTerm_nonneg hlam hp0 hp1 (by linarith))
    (poissonUpperSlopeTerm_nonneg hlam hp0 hp1 (by omega) (by linarith))
    (poissonAuxMeasure lam p η)
    (fun _ hx ↦ klDiv_poissonOpticalKernel_poissonAuxMeasure_le hlam hp0 hp1 h1 h2 h3 hthresh hx)

end DualityUpperBound

/-! ### Low-SNR capacity `limsup` upper bound -/

section LowSNRAsymptotics

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun E : ℝ ↦ (1 : ℝ) / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop)
  exact Real.tendsto_log_atTop.comp hinv

private lemma tendsto_log_log_inv_nhdsGT_zero :
    Tendsto (fun E : ℝ ↦ Real.log (Real.log (1 / E))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_inv_nhdsGT_zero

private lemma log_le_two_sqrt {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← hsq, Real.log_pow]; norm_num
  linarith

private lemma eventually_stirling_factor_le :
    ∀ᶠ η : ℕ in atTop,
      (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
        2 * Real.exp 1 * Real.sqrt (2 * Real.pi) := by
  set r : ℝ := 3 * Real.exp (1 / 4) / 4
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    have hpow4 : Real.exp (1 / 4) ^ (4 : ℕ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    have h1 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4; dsimp only [r]; linarith
  have hb_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  have htend : Tendsto
      (fun η : ℕ ↦ r⁻¹ * ((η : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(-Real.log r) * (η : ℝ))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (-Real.log r) hb_pos).comp
      tendsto_natCast_atTop_atTop).const_mul r⁻¹
  filter_upwards [eventually_ge_atTop 1,
    htend.eventually_le_const (by positivity : 0 < 2 * Real.exp 1 * Real.sqrt (2 * Real.pi))]
    with η hη hbound
  have hr_pow : r ^ (η - 1) = r⁻¹ * Real.exp (-(-Real.log r) * (η : ℝ)) := by
    have h1 : r ^ (η - 1) = r⁻¹ * r ^ η := by
      conv_rhs => rw [← Nat.sub_add_cancel hη, pow_succ']; field_simp [hr_pos.ne']
    rw [h1, show r ^ η = Real.exp (-(-Real.log r) * (η : ℝ)) from by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr_pos]]
  exact (show r ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) =
    r⁻¹ * ((η : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(-Real.log r) * (η : ℝ))) from by
      rw [hr_pow]; ring) ▸ hbound

private lemma eventually_poisson_thresh_le {lam p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ η : ℕ in atTop,
      -Real.log (1 - p) - lam - (η : ℝ) * Real.log (1 / p) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ)) + lam * (1 + Real.log (1 / p)) ≤ 0 := by
  have hlogp : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr hp1)
  set C : ℝ := -Real.log (1 - p) - lam + lam * (1 + Real.log (1 / p))
  refine eventually_atTop.mpr ⟨max 1 (Nat.ceil (C / Real.log (1 / p))), fun η hη ↦ ?_⟩
  have hη1 : (1 : ℝ) ≤ η := Nat.one_le_cast.mpr ((le_max_left _ _).trans hη)
  have h1 := (div_le_iff₀ hlogp).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hη)))
  have hlog_pi : 0 ≤ Real.log (2 * Real.pi * (η : ℝ)) :=
    Real.log_nonneg (by have := Real.two_le_pi; nlinarith)
  linarith

private lemma eventually_poissonUpperSlopeTerm_sub_log_le {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ᶠ η : ℕ in atTop,
      poissonUpperSlopeTerm lam (1 / 2) η - Real.log ((η : ℝ) / lam) ≤ C := by
  refine ⟨1 + (1 + Real.log 2) * (1 + lam) + (2 + |Real.log lam|) + 2 * (1 + |Real.log lam| + 4),
    eventually_atTop.mpr ⟨max 4 (Nat.ceil (2 * lam) + 1), fun η hη ↦ ?_⟩⟩
  have hη4 : (4 : ℝ) ≤ η := by exact_mod_cast (le_max_left 4 (Nat.ceil (2 * lam) + 1)).trans hη
  have hη_pos : (0 : ℝ) < η := by linarith
  have h2lam : 2 * lam ≤ η := (Nat.le_ceil (2 * lam)).trans (Nat.cast_le.mpr (by omega))
  have hsub_ge : (η : ℝ) / 2 ≤ (η : ℝ) - lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt η := Real.one_le_sqrt.mpr (by linarith)
  have hsqrt_pred : 1 ≤ Real.sqrt (2 * Real.pi * ((η : ℝ) - 2)) :=
    Real.one_le_sqrt.mpr (by have := Real.two_le_pi; nlinarith)
  have hterm1 : (1 + Real.log (1 / (1 / 2 : ℝ))) *
      (1 + lam / Real.sqrt (2 * Real.pi * ((η : ℝ) - 2))) ≤ (1 + Real.log 2) * (1 + lam) := by
    rw [one_div_one_div]; have hlog2 : 0 ≤ 1 + Real.log 2 := by positivity
    have hdiv := div_le_self hlam.le hsqrt_pred; gcongr
  have hterm2 : Real.log ((η : ℝ) / lam) / Real.sqrt η ≤ 2 + |Real.log lam| := by
    rw [Real.log_div hη_pos.ne' hlam.ne']
    have hlogη := log_le_two_sqrt (by linarith : (1 : ℝ) ≤ η)
    have hneg : -Real.log lam ≤ |Real.log lam| := neg_le_abs _
    have hmul_abs := le_mul_of_one_le_right (abs_nonneg (Real.log lam)) hsqrt_ge1
    exact (div_le_iff₀ hsqrt_pos).mpr (by linarith)
  have htail_const : poissonUpperTailConst lam η ≤
      (1 + 4 * Real.sqrt η + |Real.log lam|) * Real.sqrt η := by
    rw [poissonUpperTailConst_def]; have hsub1 : (0 : ℝ) < (η : ℝ) - 1 := by linarith
    have hlog_num : 1 + Real.log (((η : ℝ) + 1) / lam) ≤ 1 + 4 * Real.sqrt η + |Real.log lam| := by
      rw [Real.log_div (by linarith) hlam.ne']
      have h1 := log_le_two_sqrt (by linarith : (1 : ℝ) ≤ (η : ℝ) + 1)
      have h2 : Real.sqrt ((η : ℝ) + 1) ≤ 2 * Real.sqrt η := by
        rw [show 2 * Real.sqrt η = Real.sqrt (4 * (η : ℝ)) from by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 from by norm_num,
              Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [neg_le_abs (Real.log lam)]
    have hexp_pow : ((η : ℝ) / ((η : ℝ) - 1)) ^ (η - 1) ≤ Real.exp 1 := by
      rw [show (η : ℝ) / ((η : ℝ) - 1) = 1 / ((η : ℝ) - 1) + 1 from by field_simp [hsub1.ne']; ring]
      refine (pow_le_pow_left₀ (by positivity)
        (Real.add_one_le_exp (1 / ((η : ℝ) - 1))) (η - 1)).trans_eq ?_
      rw [← Real.exp_nat_mul, Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ η)),
        Nat.cast_one]
      congr 1; field_simp [hsub1.ne']
    have hsqrt_le := Real.sqrt_le_sqrt
      (by have := Real.two_le_pi; nlinarith : η ≤ 2 * Real.pi * ((η : ℝ) - 1))
    have h1 := div_le_div_of_nonneg_left hη_pos.le (mul_pos hsqrt_pos (Real.exp_pos 1))
      (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos 1).le)
    have h2 : (η : ℝ) / (Real.sqrt η * Real.exp 1) * Real.exp 1 = Real.sqrt η := by
      field_simp [hsqrt_pos.ne', Real.exp_ne_zero 1]; exact (Real.sq_sqrt hη_pos.le).symm
    exact mul_le_mul hlog_num
      ((mul_le_mul h1 hexp_pow (by positivity) (div_nonneg hη_pos.le (by positivity))).trans_eq h2)
      (by positivity) (by positivity)
  have hterm3 : poissonUpperTailConst lam η / ((η : ℝ) - lam) ≤ 2 * (1 + |Real.log lam| + 4) := by
    have h1 := div_le_div₀ (by positivity) htail_const (by positivity : 0 < (η : ℝ) / 2) hsub_ge
    have h2 : ((1 + 4 * Real.sqrt η + |Real.log lam|) * Real.sqrt η) / ((η : ℝ) / 2) =
        2 * ((1 + |Real.log lam|) / Real.sqrt η + 4) := by
      field_simp [hsqrt_pos.ne', hη_pos.ne']; rw [Real.sq_sqrt hη_pos.le]; ring
    have h3 := div_le_self (by positivity : 0 ≤ 1 + |Real.log lam|) hsqrt_ge1; linarith
  rw [poissonUpperSlopeTerm_def]; linarith

private lemma tendsto_neg_log_one_sub_beta_div {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun E : ℝ ↦
      -Real.log (1 - poissonAuxBeta lam (poissonEta lam 2 E)) /
        (E * Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 0) := by
  have haP : (1 : ℝ) < 2 := by norm_num
  have haP_pos : (0 : ℝ) < 2 := by norm_num
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
      0 ≤ -Real.log (1 - poissonAuxBeta lam (poissonEta lam 2 E)) /
        (E * Real.log (Real.log (1 / E))) ∧
      -Real.log (1 - poissonAuxBeta lam (poissonEta lam 2 E)) /
        (E * Real.log (Real.log (1 / E))) ≤ 2 * E ^ (1 / 8 : ℝ) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
      tendsto_log_log_inv_nhdsGT_zero.eventually_ge_atTop 1,
      (tendsto_poissonEtaReal_atTop hlam haP).eventually_ge_atTop (max (4 * lam + 4) (16 * lam)),
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_poissonEta_atTop hlam haP)).eventually_gt_atTop lam]
      with E hE0 hE256 hlog2 h_u h_eta_gt
    have hE_pos : 0 < E := hE0; have hE1 : E < 1 := lt_trans hE256 (by norm_num)
    have hlog2_pos : 0 < Real.log (Real.log (1 / E)) := by linarith
    set n : ℕ := poissonEta lam 2 E; set u : ℝ := poissonEtaReal lam 2 E
    have hn_le_u := poissonEta_le_poissonEtaReal hlam haP_pos hE_pos hE1
    have hu_lt_n1 := poissonEtaReal_lt_poissonEta_add_one lam 2 E
    have hu_eq := (poissonEtaReal_spec hlam haP_pos hE_pos hE1).2
    have hu_4 : 4 * lam + 4 ≤ u := le_trans (le_max_left _ _) h_u
    have hu_16 : 16 * lam ≤ u := le_trans (le_max_right _ _) h_u
    have hu_pos : 0 < u := by linarith
    have hsub_ge : (3 / 4 : ℝ) * (u - lam) ≤ (n : ℝ) - lam := by linarith
    have hlog_u_nn : 0 ≤ Real.log (u / lam) := Real.log_nonneg ((one_le_div hlam).mpr (by linarith))
    have hlog_ge : (3 / 4 : ℝ) * Real.log (u / lam) ≤ Real.log ((n : ℝ) / lam) := by
      have hdiv2 : (u / lam) / 2 ≤ (n : ℝ) / lam := by
        rw [div_div, mul_comm lam 2, ← div_div]
        exact div_le_div_of_nonneg_right (by linarith) hlam.le
      have hlog_u : 4 * Real.log 2 ≤ Real.log (u / lam) := by
        have h16 := Real.log_le_log (by positivity)
          ((le_div_iff₀ hlam).mpr (by linarith : (2 : ℝ) ^ (4 : ℕ) * lam ≤ u))
        rwa [Real.log_pow] at h16
      have hlog_half := Real.log_le_log (div_pos (div_pos hu_pos hlam) (by norm_num)) hdiv2
      rw [Real.log_div (div_pos hu_pos hlam).ne' (by norm_num)] at hlog_half; linarith
    have hmul_ge : (9 / 8 : ℝ) * Real.log (1 / E) ≤ ((n : ℝ) - lam) * Real.log ((n : ℝ) / lam) := by
      have hprod := mul_le_mul hsub_ge hlog_ge (mul_nonneg (by norm_num) hlog_u_nn) (by linarith)
      linarith
    set β : ℝ := poissonAuxBeta lam n
    have hβ_lt1 : β < 1 := poissonAuxBeta_lt_one hlam h_eta_gt
    have hβ_le_rpow : β ≤ E * E ^ (1 / 8 : ℝ) := by
      dsimp only [β]; rw [poissonAuxBeta_def]
      refine (Real.exp_le_exp.mpr (by linarith :
        -((n : ℝ) - lam) * Real.log ((n : ℝ) / lam) ≤ -(9 / 8 : ℝ) * Real.log (1 / E))).trans_eq ?_
      rw [one_div E, Real.log_inv, neg_mul, mul_neg, neg_neg, mul_comm (9 / 8 : ℝ),
        ← Real.rpow_def_of_pos hE_pos, show (9 / 8 : ℝ) = 1 + 1 / 8 from by norm_num,
        Real.rpow_add hE_pos, Real.rpow_one]
    have hE8_le : E ^ (1 / 8 : ℝ) ≤ 1 / 2 := by
      have h1 := Real.rpow_le_rpow hE_pos.le hE256.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have h2 : (1 / 256 : ℝ) ^ (1 / 8 : ℝ) = 1 / 2 := by
        rw [show (1 / 256 : ℝ) = (1 / 2 : ℝ) ^ (8 : ℕ) from by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hβ_half : β ≤ 1 / 2 := by nlinarith [poissonAuxBeta_pos lam n]
    have hneg_log_le : -Real.log (1 - β) ≤ 2 * E * E ^ (1 / 8 : ℝ) := by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt1
      have hinv : -Real.log (1 - β) = Real.log (1 / (1 - β)) := by rw [one_div, Real.log_inv]
      have hlog_sub := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1β)
      have hfrac : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp [h1β.ne']; ring
      have h2β : β / (1 - β) ≤ 2 * β :=
        (div_le_iff₀ h1β).mpr (by nlinarith [poissonAuxBeta_pos lam n])
      linarith
    refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith)
        (by linarith [poissonAuxBeta_pos lam n]))) (by positivity), ?_⟩
    refine (div_le_div₀ (by positivity) hneg_log_le (by positivity)
      (mul_le_mul_of_nonneg_left hlog2 hE_pos.le)).trans_eq ?_
    field_simp [hE_pos.ne']
  have htend_rhs : Tendsto (fun E : ℝ ↦ 2 * E ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun E : ℝ ↦ (2 : ℝ) * E ^ (1 / 8 : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 / 8) (Or.inr (by norm_num)))
    exact ((show (2 : ℝ) * (0 : ℝ) ^ (1 / 8 : ℝ) = 0 from by
      rw [Real.zero_rpow (by norm_num), mul_zero]) ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

private lemma tendsto_aux_factorial_terms_div {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun E : ℝ ↦
      (lam * (1 + Real.log 2) *
        (Real.exp (-lam) * lam ^ (poissonEta lam 2 E - 1) / ((poissonEta lam 2 E - 1)! : ℝ)) +
       Real.log ((poissonEta lam 2 E : ℝ) / lam) *
        (Real.exp (-lam) * lam ^ (poissonEta lam 2 E) / ((poissonEta lam 2 E - 1)! : ℝ))) /
        (E * Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 0) := by
  have haP : (1 : ℝ) < 2 := by norm_num
  set k : ℕ := Nat.ceil (max (3 - lam) 0)
  set C₀ : ℝ := (2 + 1 / lam) * Real.exp (-lam) *
    (2 * Real.exp 1 / (min lam 1 * lam ^ (-lam))) * Real.exp lam * (4 : ℝ) ^ k
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
      0 ≤ (lam * (1 + Real.log 2) *
          (Real.exp (-lam) * lam ^ (poissonEta lam 2 E - 1) / ((poissonEta lam 2 E - 1)! : ℝ)) +
         Real.log ((poissonEta lam 2 E : ℝ) / lam) *
          (Real.exp (-lam) * lam ^ (poissonEta lam 2 E) / ((poissonEta lam 2 E - 1)! : ℝ))) /
          (E * Real.log (Real.log (1 / E))) ∧
      (lam * (1 + Real.log 2) *
          (Real.exp (-lam) * lam ^ (poissonEta lam 2 E - 1) / ((poissonEta lam 2 E - 1)! : ℝ)) +
         Real.log ((poissonEta lam 2 E : ℝ) / lam) *
          (Real.exp (-lam) * lam ^ (poissonEta lam 2 E) / ((poissonEta lam 2 E - 1)! : ℝ))) /
          (E * Real.log (Real.log (1 / E))) ≤
        C₀ * ((Real.log (1 / E)) ^ k * Real.exp (-(1 / 2 : ℝ) * Real.log (1 / E))) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / Real.exp 1)),
      tendsto_log_log_inv_nhdsGT_zero.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.comp (tendsto_poissonEta_atTop hlam haP)).eventually_ge_atTop
        (max (max 4 lam) (lam * Real.exp 4)),
      eventually_poissonEta_pow_self_ge hlam haP,
      exp_poissonEta_le hlam haP,
      (tendsto_poissonEta_div hlam haP).eventually_le_const haP]
      with E hE0 hEexp hlog2 h_n hpow_ge hexp_le hdiv_le
    have hE_pos : 0 < E := hE0
    have hE1 : E < 1 :=
      lt_trans hEexp ((div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr one_pos))
    have hlog2_pos : 0 < Real.log (Real.log (1 / E)) := by linarith
    have hlog_inv_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE_pos).mpr hE1)
    set n : ℕ := poissonEta lam 2 E
    have hn4 : (4 : ℝ) ≤ n := le_trans (le_max_left 4 lam) (le_trans (le_max_left _ _) h_n)
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn_lam : lam ≤ n := le_trans (le_max_right 4 lam) (le_trans (le_max_left _ _) h_n)
    have hn_exp4 : lam * Real.exp 4 ≤ n := le_trans (le_max_right _ _) h_n
    have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
    have hlog2_le : 1 + Real.log 2 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_n_le : Real.log ((n : ℝ) / lam) ≤ (n : ℝ) / lam := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hlam); linarith
    have hlog_n_nn : 0 ≤ Real.log ((n : ℝ) / lam) := Real.log_nonneg ((one_le_div hlam).mpr hn_lam)
    refine ⟨by positivity, ?_⟩
    have hsum_num :
        lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) +
          Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
          (2 + 1 / lam) * Real.exp (-lam) * (n : ℝ) * (lam ^ n / ((n - 1)! : ℝ)) := by
      have hpow_n : lam * lam ^ (n - 1) = lam ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      have hterm1 : lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) ≤
          2 * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) := by
        rw [show lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) =
          (1 + Real.log 2) * (Real.exp (-lam) * (lam * lam ^ (n - 1)) / ((n - 1)! : ℝ)) from by
            ring, hpow_n]; gcongr
      have hterm2 : Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
          ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) := by gcongr
      have h2n : 2 + (n : ℝ) / lam ≤ (2 + 1 / lam) * (n : ℝ) := by
        linarith [show (2 + 1 / lam) * (n : ℝ) = 2 * (n : ℝ) + (n : ℝ) / lam from by ring]
      exact (by linarith :
          lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) +
            Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
            (2 + (n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ))).trans
        ((mul_le_mul_of_nonneg_right h2n (by positivity)).trans_eq (by ring))
    have hstirl :
        lam ^ n / ((n - 1)! : ℝ) ≤ (n : ℝ) * (lam ^ n / (n : ℝ) ^ n) * Real.exp (n : ℝ) := by
      have hsqrt_ge :=
        Real.one_le_sqrt.mpr (by have := Real.two_le_pi; nlinarith : (1 : ℝ) ≤ 2 * Real.pi * n)
      have hfac_low : (n : ℝ) ^ n * Real.exp (-(n : ℝ)) ≤ (n ! : ℝ) := by
        have h1 :=
          mul_le_mul_of_nonneg_right hsqrt_ge (by positivity : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n)
        rw [one_mul] at h1; have hst := h1.trans (Stirling.le_factorial_stirling n)
        rwa [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg] at hst
      have hfac_pred : ((n - 1)! : ℝ)⁻¹ = (n : ℝ) / (n ! : ℝ) := by
        rw [show (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) from by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm]
        field_simp [hn_pos.ne', (by positivity : ((n - 1)! : ℝ) ≠ 0)]
      have hinv_le := hfac_pred ▸ div_le_div_of_nonneg_left hn_pos.le (by positivity) hfac_low
      rw [div_eq_mul_inv]; refine (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq ?_
      rw [Real.exp_neg]; field_simp [(by positivity : (n : ℝ) ^ n ≠ 0), Real.exp_ne_zero (n : ℝ)]
    have hpow_ratio : lam ^ n / (n : ℝ) ^ n ≤
        (2 * Real.exp 1 / (min lam 1 * lam ^ (-lam))) * E ^ 2 * (n : ℝ) ^ (1 - lam) := by
      rw [sub_eq_add_neg (n : ℝ) lam, Real.rpow_add hlam, Real.rpow_natCast] at hpow_ge
      have hmin_pos : 0 < min lam 1 * lam ^ (-lam) := by positivity
      have hrpow_neg : ((n : ℝ) ^ (lam - 1))⁻¹ = (n : ℝ) ^ (1 - lam) := by
        rw [← Real.rpow_neg hn_pos.le]; congr 1; ring
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hpow_ge (by
        positivity : 0 ≤ 2 * Real.exp 1 / (min lam 1 * lam ^ (-lam)) * E ^ 2 * (n : ℝ) ^ (1 - lam))
      have hid : 2 * Real.exp 1 / (min lam 1 * lam ^ (-lam)) * E ^ 2 * (n : ℝ) ^ (1 - lam) *
          (1 / 2 * (1 / E ^ (2 : ℝ) * (n : ℝ) ^ (lam - 1) * (lam ^ n * lam ^ (-lam)) *
            (min lam 1 / Real.exp 1))) = lam ^ n := by
        have hn_rpow_ne : (n : ℝ) ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        rw [← hrpow_neg, Real.rpow_two E]
        field_simp [hE_pos.ne', hmin_pos.ne', Real.exp_ne_zero 1, hn_rpow_ne,
          (Real.rpow_pos_of_pos hlam (-lam)).ne', (lt_min hlam one_pos).ne']
      exact hid.symm.trans_le hmul
    have hexp_bound : Real.exp (n : ℝ) ≤ Real.exp lam * E ^ (-(1 / 2 : ℝ)) := by
      have hlog4 : 4 ≤ Real.log ((n : ℝ) / lam) := by
        have h1 := Real.log_le_log (Real.exp_pos 4)
          ((le_div_iff₀ hlam).mpr (by linarith : Real.exp 4 * lam ≤ n))
        rwa [Real.log_exp] at h1
      have hexp_ge := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hlog4
      exact hexp_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hE_pos hE1.le (by linarith)) (Real.exp_pos lam).le)
    have hn_rpow_le : (n : ℝ) ^ 2 * (n : ℝ) ^ (1 - lam) ≤ (4 : ℝ) ^ k * (Real.log (1 / E)) ^ k := by
      have hrpow_k : (n : ℝ) ^ 2 * (n : ℝ) ^ (1 - lam) ≤ (n : ℝ) ^ k := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_).trans_eq
          (Real.rpow_natCast (n : ℝ) k)
        have hceil : 3 - lam ≤ (k : ℝ) := (le_max_left (3 - lam) 0).trans (Nat.le_ceil _)
        norm_num; linarith
      have hn_le_log : (n : ℝ) ≤ 4 * Real.log (1 / E) := by
        rw [div_le_iff₀ (div_pos (mul_pos (by norm_num) hlog_inv_pos) hlog2_pos)] at hdiv_le
        have h1 : 2 * (2 * Real.log (1 / E) / Real.log (Real.log (1 / E))) ≤
            2 * (2 * Real.log (1 / E) / 1) := by gcongr
        linarith
      exact hrpow_k.trans ((pow_le_pow_left₀ hn_pos.le hn_le_log k).trans_eq (mul_pow _ _ _))
    have hE_rpow : E ^ 2 * E ^ (-(1 / 2 : ℝ)) / E = Real.exp (-(1 / 2 : ℝ) * Real.log (1 / E)) := by
      rw [← Real.rpow_natCast E 2, ← Real.rpow_add hE_pos, div_eq_mul_inv, ← Real.rpow_neg_one E,
        ← Real.rpow_add hE_pos, show ((2 : ℕ) : ℝ) + -(1 / 2 : ℝ) + -1 = 1 / 2 from by norm_num,
        one_div E, Real.log_inv, neg_mul, mul_neg, neg_neg, mul_comm (1 / 2 : ℝ),
        ← Real.rpow_def_of_pos hE_pos]
    have hfull_num :
        lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) +
          Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
          C₀ * ((Real.log (1 / E)) ^ k * (E ^ 2 * E ^ (-(1 / 2 : ℝ)))) := by
      have h1 : lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) +
          Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
          (2 + 1 / lam) * Real.exp (-lam) *
            ((n : ℝ) ^ 2 * (lam ^ n / (n : ℝ) ^ n) * Real.exp (n : ℝ)) :=
        hsum_num.trans ((mul_le_mul_of_nonneg_left hstirl (by positivity)).trans_eq (by ring))
      have h2 : (2 + 1 / lam) * Real.exp (-lam) *
          ((n : ℝ) ^ 2 * (lam ^ n / (n : ℝ) ^ n) * Real.exp (n : ℝ)) ≤
          (2 + 1 / lam) * Real.exp (-lam) * (2 * Real.exp 1 / (min lam 1 * lam ^ (-lam))) *
            Real.exp lam * ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 - lam)) * (E ^ 2 * E ^ (-(1 / 2 : ℝ))) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow_ratio
          (by positivity)) hexp_bound (by positivity) (by positivity)) (by positivity)).trans_eq
          (by ring)
      have h3 : (2 + 1 / lam) * Real.exp (-lam) * (2 * Real.exp 1 / (min lam 1 * lam ^ (-lam))) *
          Real.exp lam * ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 - lam)) * (E ^ 2 * E ^ (-(1 / 2 : ℝ))) ≤
          C₀ * ((Real.log (1 / E)) ^ k * (E ^ 2 * E ^ (-(1 / 2 : ℝ)))) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_rpow_le (by positivity))
          (by positivity)).trans_eq (by dsimp only [C₀]; ring)
      exact h1.trans (h2.trans h3)
    refine (div_le_div₀ (mul_nonneg hC₀_nn (by positivity)) hfull_num (mul_pos hE_pos one_pos)
      (mul_le_mul_of_nonneg_left hlog2 hE_pos.le)).trans_eq ?_
    rw [← hE_rpow]; field_simp [hE_pos.ne']
  have htend_rhs : Tendsto
      (fun E : ℝ ↦ C₀ * ((Real.log (1 / E)) ^ k * Real.exp (-(1 / 2 : ℝ) * Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (1 / 2) (by norm_num)
    simpa using (h0.comp tendsto_log_inv_nhdsGT_zero).const_mul C₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- Low-SNR capacity upper bound for the discrete-time Poisson optical channel:
`limsup_{E → 0⁺} poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))) ≤ 1`. -/
theorem limsup_poissonChannelCapacity_div_le {lam : ℝ} (hlam : 0 < lam) :
    Filter.limsup
      (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) ≤ 1 := by
  have haP : (1 : ℝ) < 2 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h_eta_top := tendsto_poissonEta_atTop hlam haP
  obtain ⟨C_slope, hC_slope⟩ := eventually_poissonUpperSlopeTerm_sub_log_le hlam
  let f : ℝ → ℝ := fun E ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E)))
  let term1 : ℝ → ℝ := fun E ↦
    (Real.log (poissonEta lam 2 E) - Real.log lam) / Real.log (Real.log (1 / E))
  let term2 : ℝ → ℝ := fun E ↦ C_slope / Real.log (Real.log (1 / E))
  let term3 : ℝ → ℝ := fun E ↦
    -Real.log (1 - poissonAuxBeta lam (poissonEta lam 2 E)) / (E * Real.log (Real.log (1 / E)))
  let term4 : ℝ → ℝ := fun E ↦
    (lam * (1 + Real.log 2) *
      (Real.exp (-lam) * lam ^ (poissonEta lam 2 E - 1) / ((poissonEta lam 2 E - 1)! : ℝ)) +
     Real.log ((poissonEta lam 2 E : ℝ) / lam) *
      (Real.exp (-lam) * lam ^ (poissonEta lam 2 E) / ((poissonEta lam 2 E - 1)! : ℝ))) /
      (E * Real.log (Real.log (1 / E)))
  let U : ℝ → ℝ := fun E ↦ term1 E + term2 E + term3 E + term4 E
  have hf_nonneg : ∀ᶠ E : ℝ in 𝓝[>] 0, 0 ≤ f E := by
    filter_upwards [eventually_mem_nhdsWithin,
      tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0] with E hE0 _
    have hE_pos : 0 < E := hE0; have hcap_nn := poissonChannelCapacity_nonneg lam E
    dsimp only [f]; positivity
  have hf_le_U : ∀ᶠ E : ℝ in 𝓝[>] 0, f E ≤ U E := by
    filter_upwards [eventually_mem_nhdsWithin,
      tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0,
      h_eta_top.eventually_ge_atTop (max 16 (Nat.ceil (4 * lam))),
      h_eta_top.eventually eventually_stirling_factor_le,
      h_eta_top.eventually (eventually_poisson_thresh_le hp0 hp1),
      h_eta_top.eventually hC_slope]
      with E hE0 hlog2 h_eta_ge h_stirl h_thresh h_slope
    have hE_pos : 0 < E := hE0; set n : ℕ := poissonEta lam 2 E
    have h2 : 16 ≤ n := le_trans (le_max_left _ _) h_eta_ge
    have h1 : 4 * lam ≤ n :=
      (Nat.le_ceil (4 * lam)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) h_eta_ge))
    have hcap :=
      poissonChannelCapacity_le_of_aux (p := 1 / 2) hlam hE_pos.le hp0 hp1 h1 h2 h_stirl h_thresh
    have hn_pos : (0 : ℝ) < n := by linarith [(by exact_mod_cast h2 : (16 : ℝ) ≤ n)]
    have hslope_le : poissonUpperSlopeTerm lam (1 / 2) n ≤
        Real.log (n : ℝ) - Real.log lam + C_slope := by
      rw [Real.log_div hn_pos.ne' hlam.ne'] at h_slope; linarith
    have hnum_le : poissonChannelCapacity lam E ≤
        -Real.log (1 - poissonAuxBeta lam n) +
          (lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) +
            Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ))) +
          (Real.log (n : ℝ) - Real.log lam + C_slope) * E := by
      rw [poissonUpperConstTerm_def, one_div_one_div] at hcap
      have h1' := mul_le_mul_of_nonneg_right hslope_le hE_pos.le; linarith
    refine (div_le_div_of_nonneg_right hnum_le
      (by positivity : 0 ≤ E * Real.log (Real.log (1 / E)))).trans_eq ?_
    dsimp only [U, term1, term2, term3, term4]; field_simp [hE_pos.ne', hlog2.ne']; ring
  have htend1 : Tendsto term1 (𝓝[>] 0) (𝓝 1) := by
    have hsub := (tendsto_log_poissonEta_div_log_log hlam haP).sub
      ((tendsto_const_nhds (x := Real.log lam)).div_atTop tendsto_log_log_inv_nhdsGT_zero)
    rw [sub_zero] at hsub; exact hsub.congr fun E ↦ by dsimp only [term1]; rw [sub_div]
  have htendU : Tendsto U (𝓝[>] 0) (𝓝 1) := by
    have htend2 : Tendsto term2 (𝓝[>] 0) (𝓝 0) :=
      (tendsto_const_nhds (x := C_slope)).div_atTop tendsto_log_log_inv_nhdsGT_zero
    simpa only [add_zero] using
      ((htend1.add htend2).add (tendsto_neg_log_one_sub_beta_div hlam)).add
        (tendsto_aux_factorial_terms_div hlam)
  exact (Filter.limsup_le_limsup hf_le_U
    (Filter.IsCoboundedUnder.of_frequently_ge hf_nonneg.frequently)
    htendU.isBoundedUnder_le).trans_eq htendU.limsup_eq

end LowSNRAsymptotics

end Papers.arxiv_2310_15756

end

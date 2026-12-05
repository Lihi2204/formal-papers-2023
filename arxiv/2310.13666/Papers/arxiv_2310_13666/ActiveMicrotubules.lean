module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Exponential.Quantile
public import TauCeti.Probability.Distributions.Weibull.Scaling

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Active Microtubule Proportion and Weibull Survival Framework

This module formalizes the active-microtubule proportion framework from Section 3.1 of
Anna C Nelson, Melissa M Rolls, Maria-Veronica Ciocanel, and Scott A McKinley,
*"Minimal Mechanisms of Microtubule Length Regulation in Living Cells"* (`arXiv:2310.13666v3`).

In the reduced compartmental model of microtubule polymerization and depolymerization, shrinking
microtubules lose tubulin at constant mean speed until hitting zero length, where shrinking speed
drops to zero while the microtubule awaits Markovian rescue. To translate individual-based
stochastic zero-hitting events into the mean-field ordinary differential equation system, the
authors introduce an active microtubule proportion function `ψ` on `[0, ∞)` together with a
critical near-zero length `Lcrit` equal to the median of an exponential plus-end shrinking run,
and realize `ψ` explicitly as the upper-tail survival probability of a mean-`L` Weibull length
distribution evaluated at `Lcrit`.

## Main declarations

- `Papers.arxiv_2310_13666.IsActiveMTProp`: qualitative admissibility conditions on an active
  microtubule proportion function `ψ : ℝ → ℝ` (`C¹` on `[0, ∞)`, strictly increasing on `[0, ∞)`,
  `ψ 0 = 0`, and `ψ x → 1` as `x → ∞`), together with positivity, unit-interval range bounds, and
  compact-interval Lipschitz continuity (`IsActiveMTProp.exists_lipschitzOnWith_Icc`).
- `Papers.arxiv_2310_13666.criticalLength`, `Papers.arxiv_2310_13666.shrinkingRunMeasure`:
  critical near-zero length `vsPlus * log 2 / lamSgPlus` and the pushforward law of a plus-end
  shrinking run, with `Papers.arxiv_2310_13666.shrinkingRunMeasure_eq_expMeasure`,
  `Papers.arxiv_2310_13666.integral_id_shrinkingRunMeasure`,
  `Papers.arxiv_2310_13666.quantile_one_half_shrinkingRunMeasure`,
  `Papers.arxiv_2310_13666.shrinkingRunMeasure_real_Ioi`, and
  `Papers.arxiv_2310_13666.shrinkingRunMeasure_real_Iic`.
- `Papers.arxiv_2310_13666.scaledLengthMeasure`: mean-`L` rescaling of any positive-mean
  unit-scale probability law `μ`, together with
  `Papers.arxiv_2310_13666.isProbabilityMeasure_scaledLengthMeasure`,
  `Papers.arxiv_2310_13666.integral_id_scaledLengthMeasure`,
  `Papers.arxiv_2310_13666.scaledLengthMeasure_real_Ioi`, and
  `Papers.arxiv_2310_13666.scaledLengthMeasure_real_Ioi_div`.
- `Papers.arxiv_2310_13666.weibullActiveMT`: the Weibull active microtubule proportion function
  `x ↦ exp (-((Gamma (1 + 1 / α) / x) ^ α))` on `(0, ∞)` extended by `0` on `(-∞, 0]`,
  Euler-Gamma bounds `Papers.arxiv_2310_13666.Gamma_one_add_inv_pos` and
  `Papers.arxiv_2310_13666.Gamma_one_add_inv_le_one`, exact Weibull measure survival identities
  `Papers.arxiv_2310_13666.integral_id_weibull_scaled`,
  `Papers.arxiv_2310_13666.weibullMeasure_real_Ioi_eq_weibullActiveMT`, and
  `Papers.arxiv_2310_13666.scaledLengthMeasure_unit_weibull_eq`, global `C¹` regularity across
  the boundary `x = 0` (`Papers.arxiv_2310_13666.hasDerivAt_weibullActiveMT_zero`,
  `Papers.arxiv_2310_13666.hasDerivAt_weibullActiveMT_of_pos`,
  `Papers.arxiv_2310_13666.tendsto_deriv_weibullActiveMT_nhdsGT_zero`,
  `Papers.arxiv_2310_13666.contDiff_one_weibullActiveMT`), and admissibility
  `Papers.arxiv_2310_13666.isActiveMTProp_weibullActiveMT` and
  `Papers.arxiv_2310_13666.isActiveMTProp_weibullActiveMT_of_one_le`.

## Source correspondence

- `defn:mtzero`, `eq:defn-mtzero` (`arXiv:2310.13666v3`, Section 3.1): `IsActiveMTProp`.
- `eq:defn-Lcrit` (`arXiv:2310.13666v3`, Section 3.1): `criticalLength`, `shrinkingRunMeasure`,
  `quantile_one_half_shrinkingRunMeasure`, `shrinkingRunMeasure_real_Ioi`,
  `shrinkingRunMeasure_real_Iic`.
- `eq:psi-alpha` and unnumbered shape-and-scale survival equations (`arXiv:2310.13666v3`,
  Section 3.1, lines 448–460): `scaledLengthMeasure`, `integral_id_scaledLengthMeasure`,
  `scaledLengthMeasure_real_Ioi`, `scaledLengthMeasure_real_Ioi_div`.
- `eq:mtzero-weibull` (`arXiv:2310.13666v3`, Section 3.1): `weibullActiveMT`,
  `weibullMeasure_real_Ioi_eq_weibullActiveMT`, `scaledLengthMeasure_unit_weibull_eq`,
  `contDiff_one_weibullActiveMT`, `isActiveMTProp_weibullActiveMT`,
  `isActiveMTProp_weibullActiveMT_of_one_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2310_13666

/-! ### Qualitative active microtubule proportion functions -/

/-- Qualitative admissibility predicate for an active microtubule proportion function `ψ : ℝ → ℝ`:
`ψ` is continuously differentiable and strictly increasing on `[0, ∞)`, vanishes at `0`, and tends
to `1` at `+∞`. -/
def IsActiveMTProp (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Ici 0) ∧ StrictMonoOn ψ (Ici 0) ∧ ψ 0 = 0 ∧ Tendsto ψ atTop (𝓝 1)

/-- Definitional unfolding of `IsActiveMTProp`. -/
theorem isActiveMTProp_def (ψ : ℝ → ℝ) :
    IsActiveMTProp ψ =
      (ContDiffOn ℝ 1 ψ (Ici 0) ∧ StrictMonoOn ψ (Ici 0) ∧ ψ 0 = 0 ∧ Tendsto ψ atTop (𝓝 1)) := by
  rfl

@[simp, grind =]
theorem isActiveMTProp_iff {ψ : ℝ → ℝ} :
    IsActiveMTProp ψ ↔
      ContDiffOn ℝ 1 ψ (Ici 0) ∧ StrictMonoOn ψ (Ici 0) ∧ ψ 0 = 0 ∧ Tendsto ψ atTop (𝓝 1) := by
  rfl

section ActiveMTPropAPI

variable {ψ : ℝ → ℝ}

/-- An active microtubule proportion function is `C¹` on `[0, ∞)`. -/
theorem IsActiveMTProp.contDiffOn (hψ : IsActiveMTProp ψ) : ContDiffOn ℝ 1 ψ (Ici 0) :=
  hψ.1

/-- An active microtubule proportion function is strictly increasing on `[0, ∞)`. -/
theorem IsActiveMTProp.strictMonoOn (hψ : IsActiveMTProp ψ) : StrictMonoOn ψ (Ici 0) :=
  hψ.2.1

/-- An active microtubule proportion function is monotone nondecreasing on `[0, ∞)`. -/
theorem IsActiveMTProp.monotoneOn (hψ : IsActiveMTProp ψ) : MonotoneOn ψ (Ici 0) :=
  hψ.strictMonoOn.monotoneOn

/-- An active microtubule proportion function vanishes at `0`. -/
theorem IsActiveMTProp.eval_zero (hψ : IsActiveMTProp ψ) : ψ 0 = 0 :=
  hψ.2.2.1

/-- An active microtubule proportion function converges to `1` as its argument tends to `+∞`. -/
theorem IsActiveMTProp.tendsto_atTop (hψ : IsActiveMTProp ψ) : Tendsto ψ atTop (𝓝 1) :=
  hψ.2.2.2

/-- An active microtubule proportion function is continuous on `[0, ∞)`. -/
theorem IsActiveMTProp.continuousOn (hψ : IsActiveMTProp ψ) : ContinuousOn ψ (Ici 0) :=
  hψ.contDiffOn.continuousOn

/-- An active microtubule proportion function is strictly positive on `(0, ∞)`. -/
theorem IsActiveMTProp.pos (hψ : IsActiveMTProp ψ) {x : ℝ} (hx : 0 < x) : 0 < ψ x := by
  rw [← hψ.eval_zero]
  exact hψ.strictMonoOn (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

/-- An active microtubule proportion function is nonnegative on `[0, ∞)`. -/
theorem IsActiveMTProp.nonneg (hψ : IsActiveMTProp ψ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ x := by
  rw [← hψ.eval_zero]
  exact hψ.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

/-- An active microtubule proportion function is strictly bounded above by `1` on `[0, ∞)`. -/
theorem IsActiveMTProp.lt_one (hψ : IsActiveMTProp ψ) {x : ℝ} (hx : 0 ≤ x) : ψ x < 1 := by
  have hx1 : ψ x < ψ (x + 1) :=
    hψ.strictMonoOn hx (by linarith : 0 ≤ x + 1) (lt_add_one x)
  have hle : ψ (x + 1) ≤ 1 := by
    refine ge_of_tendsto hψ.tendsto_atTop ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hψ.monotoneOn (by linarith : 0 ≤ x + 1) (by linarith : 0 ≤ y) hy
  exact hx1.trans_le hle

/-- An active microtubule proportion function maps `(0, ∞)` into `(0, 1)`. -/
theorem IsActiveMTProp.mem_Ioo (hψ : IsActiveMTProp ψ) {x : ℝ} (hx : 0 < x) :
    ψ x ∈ Ioo 0 1 :=
  ⟨hψ.pos hx, hψ.lt_one hx.le⟩

/-- On every compact interval `[0, b]` with `0 ≤ b`, an active microtubule proportion function is
Lipschitz continuous. -/
theorem IsActiveMTProp.exists_lipschitzOnWith_Icc (hψ : IsActiveMTProp ψ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K ψ (Icc 0 b) := by
  have hcont : ContinuousOn (fun x ↦ ‖derivWithin ψ (Ici 0) x‖₊) (Icc 0 b) :=
    ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      Icc_subset_Ici_self).nnNorm
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hcont
  refine ⟨‖derivWithin ψ (Ici 0) x₀‖₊, ?_⟩
  refine (convex_Icc 0 b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun x hx ↦ ?_)
    (fun x hx ↦ hx₀ hx)
  exact ((hψ.contDiffOn.differentiableOn one_ne_zero x
    (Icc_subset_Ici_self hx)).hasDerivWithinAt).mono Icc_subset_Ici_self

end ActiveMTPropAPI

/-! ### Critical near-zero length and exponential plus-end shrinking runs -/

/-- The critical near-zero microtubule length `vsPlus * log 2 / lamSgPlus`, defined as the length at
which an uninterrupted exponential plus-end shrinking run has a `50%` chance of reaching zero. -/
def criticalLength (vsPlus lamSgPlus : ℝ) : ℝ :=
  vsPlus * Real.log 2 / lamSgPlus

/-- Definitional unfolding of `criticalLength`. -/
theorem criticalLength_def (vsPlus lamSgPlus : ℝ) :
    criticalLength vsPlus lamSgPlus = vsPlus * Real.log 2 / lamSgPlus := by
  rfl

/-- For positive shrinking speed `vsPlus` and positive rescue rate `lamSgPlus`, the critical length
is strictly positive. -/
theorem criticalLength_pos {vsPlus lamSgPlus : ℝ} (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    0 < criticalLength vsPlus lamSgPlus := by
  rw [criticalLength_def]
  exact div_pos (mul_pos hvs (Real.log_pos one_lt_two)) hlam

/-- Probability law of the distance shrunk during a single plus-end shrinking run of speed `vsPlus`
and exponential duration of rate `lamSgPlus`, defined as the pushforward of `expMeasure lamSgPlus`
under `t ↦ vsPlus * t`. -/
def shrinkingRunMeasure (vsPlus lamSgPlus : ℝ) : Measure ℝ :=
  Measure.map (fun t ↦ vsPlus * t) (expMeasure lamSgPlus)

/-- Definitional unfolding of `shrinkingRunMeasure`. -/
theorem shrinkingRunMeasure_def (vsPlus lamSgPlus : ℝ) :
    shrinkingRunMeasure vsPlus lamSgPlus =
      Measure.map (fun t ↦ vsPlus * t) (expMeasure lamSgPlus) := by
  rfl

/-- Rescaling an exponential shrinking duration of rate `lamSgPlus` by a positive speed `vsPlus`
produces the exponential run-length law with rate `lamSgPlus / vsPlus`. -/
theorem shrinkingRunMeasure_eq_expMeasure {vsPlus lamSgPlus : ℝ} (hvs : 0 < vsPlus) :
    shrinkingRunMeasure vsPlus lamSgPlus = expMeasure (lamSgPlus / vsPlus) := by
  rw [shrinkingRunMeasure_def, TauCeti.Probability.expMeasure_map_const_mul hvs]

section ShrinkingRunPos

variable {vsPlus lamSgPlus : ℝ}

/-- For positive shrinking speed and positive rescue rate, `shrinkingRunMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_shrinkingRunMeasure (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    IsProbabilityMeasure (shrinkingRunMeasure vsPlus lamSgPlus) := by
  rw [shrinkingRunMeasure_eq_expMeasure hvs]
  exact isProbabilityMeasure_expMeasure (div_pos hlam hvs)

/-- For positive shrinking speed and positive rescue rate, the identity function is integrable
under `shrinkingRunMeasure`. -/
theorem integrable_id_shrinkingRunMeasure (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    Integrable id (shrinkingRunMeasure vsPlus lamSgPlus) := by
  rw [shrinkingRunMeasure_eq_expMeasure hvs]
  exact (TauCeti.Probability.integrable_pow_expMeasure (div_pos hlam hvs) 1).congr
    (Eventually.of_forall fun y ↦ pow_one y)

/-- The mean length of a plus-end shrinking run with positive speed `vsPlus` and positive rescue
rate `lamSgPlus` is `vsPlus / lamSgPlus`. -/
theorem integral_id_shrinkingRunMeasure (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    ∫ y, y ∂(shrinkingRunMeasure vsPlus lamSgPlus) = vsPlus / lamSgPlus := by
  rw [shrinkingRunMeasure_eq_expMeasure hvs,
    TauCeti.Probability.integral_id_expMeasure (div_pos hlam hvs), inv_div]

/-- The median (`1 / 2`-quantile) of the plus-end shrinking-run length distribution is exactly
`criticalLength vsPlus lamSgPlus`. -/
theorem quantile_one_half_shrinkingRunMeasure (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    (shrinkingRunMeasure vsPlus lamSgPlus).quantile (1 / 2) =
      criticalLength vsPlus lamSgPlus := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  rw [shrinkingRunMeasure_eq_expMeasure hvs,
    TauCeti.Probability.quantile_expMeasure (div_pos hlam hvs) hu, criticalLength_def]
  have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [hhalf, Real.log_inv, neg_neg, div_div_eq_mul_div, mul_comm]

/-- A plus-end shrinking run exceeds `criticalLength vsPlus lamSgPlus` (and therefore drives a
microtubule of initial length `criticalLength vsPlus lamSgPlus` to zero length before rescue) with
exact probability `1 / 2`. -/
theorem shrinkingRunMeasure_real_Ioi (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    (shrinkingRunMeasure vsPlus lamSgPlus).real (Ioi (criticalLength vsPlus lamSgPlus)) =
      1 / 2 := by
  rw [shrinkingRunMeasure_eq_expMeasure hvs,
    TauCeti.Probability.measureReal_Ioi_expMeasure (div_pos hlam hvs),
    ite_eq_left (criticalLength_pos hvs hlam).le, criticalLength_def]
  have hexp : -(lamSgPlus / vsPlus * (vsPlus * Real.log 2 / lamSgPlus)) = -Real.log 2 := by
    have hvs' : vsPlus ≠ 0 := hvs.ne'
    have hlam' : lamSgPlus ≠ 0 := hlam.ne'
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- A plus-end shrinking run has length at most `criticalLength vsPlus lamSgPlus` with exact
probability `1 / 2`. -/
theorem shrinkingRunMeasure_real_Iic (hvs : 0 < vsPlus) (hlam : 0 < lamSgPlus) :
    (shrinkingRunMeasure vsPlus lamSgPlus).real (Iic (criticalLength vsPlus lamSgPlus)) =
      1 / 2 := by
  have _ : IsProbabilityMeasure (shrinkingRunMeasure vsPlus lamSgPlus) :=
    isProbabilityMeasure_shrinkingRunMeasure hvs hlam
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    shrinkingRunMeasure_real_Ioi hvs hlam]
  norm_num

end ShrinkingRunPos

/-! ### General shape-and-scale survival reduction -/

/-- Mean-`L` rescaling of a unit-scale real measure `μ`, defined as the pushforward of `μ` under
multiplication by `L / ∫ t, t ∂μ`. -/
def scaledLengthMeasure (μ : Measure ℝ) (L : ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ (L / ∫ t, t ∂μ) * x) μ

/-- Definitional unfolding of `scaledLengthMeasure`. -/
theorem scaledLengthMeasure_def (μ : Measure ℝ) (L : ℝ) :
    scaledLengthMeasure μ L = Measure.map (fun x ↦ (L / ∫ t, t ∂μ) * x) μ := by
  rfl

/-- Rescaling a probability measure `μ` to target mean `L` yields a probability measure. -/
instance isProbabilityMeasure_scaledLengthMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) : IsProbabilityMeasure (scaledLengthMeasure μ L) := by
  rw [scaledLengthMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr
    inferInstance

/-- If `μ` has an integrable first moment, then so does `scaledLengthMeasure μ L`. -/
theorem integrable_id_scaledLengthMeasure {μ : Measure ℝ} (hint : Integrable id μ) (L : ℝ) :
    Integrable id (scaledLengthMeasure μ L) := by
  rw [scaledLengthMeasure_def,
    integrable_map_measure measurable_id.aestronglyMeasurable (measurable_const_mul _).aemeasurable]
  exact hint.const_mul (L / ∫ t, t ∂μ)

/-- For any measure `μ` with strictly positive mean `∫ t, t ∂μ`, the rescaled law
`scaledLengthMeasure μ L` has mean `L`. -/
theorem integral_id_scaledLengthMeasure {μ : Measure ℝ} (hμ : 0 < ∫ t, t ∂μ) (L : ℝ) :
    ∫ y, y ∂(scaledLengthMeasure μ L) = L := by
  rw [scaledLengthMeasure_def,
    integral_map (f := fun y : ℝ ↦ y) (measurable_const_mul _).aemeasurable
      aestronglyMeasurable_id,
    integral_const_mul, div_mul_cancel₀ _ hμ.ne']

/-- For any unit-scale probability law `μ` with positive mean and any positive target mean `L`,
the survival probability above `Lcrit` under `scaledLengthMeasure μ L` reduces to
`1 - cdf μ (Lcrit * (∫ t, t ∂μ) / L)`. -/
theorem scaledLengthMeasure_real_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : 0 < ∫ t, t ∂μ) {L : ℝ} (hL : 0 < L) (Lcrit : ℝ) :
    (scaledLengthMeasure μ L).real (Ioi Lcrit) =
      1 - cdf μ (Lcrit * (∫ t, t ∂μ) / L) := by
  have hc : 0 < L / ∫ t, t ∂μ := div_pos hL hμ
  have hpre : (fun x ↦ (L / ∫ t, t ∂μ) * x) ⁻¹' Ioi Lcrit = Ioi (Lcrit * (∫ t, t ∂μ) / L) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    rw [← div_lt_iff₀' hc, div_div_eq_mul_div]
  rw [scaledLengthMeasure_def, map_measureReal_apply (measurable_const_mul _) measurableSet_Ioi,
    hpre, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]

/-- Dimensionless ratio form of `scaledLengthMeasure_real_Ioi`: for positive `L` and `Lcrit`, the
survival probability above `Lcrit` depends on `L` and `Lcrit` purely through `L / Lcrit`. -/
theorem scaledLengthMeasure_real_Ioi_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : 0 < ∫ t, t ∂μ) {L Lcrit : ℝ} (hL : 0 < L) (hLcrit : 0 < Lcrit) :
    (scaledLengthMeasure μ L).real (Ioi Lcrit) =
      1 - cdf μ ((∫ t, t ∂μ) / (L / Lcrit)) := by
  rw [scaledLengthMeasure_real_Ioi hμ hL Lcrit]
  congr 2
  have hL' : L ≠ 0 := hL.ne'
  have hLc' : Lcrit ≠ 0 := hLcrit.ne'
  field_simp

/-! ### Weibull active microtubule proportion function and Euler-Gamma bounds -/

/-- The Weibull active microtubule proportion function
`ψ_α(x) = exp (-((Gamma (1 + 1 / α) / x) ^ α))` for `0 < x`, extended continuously by `0` on
`(-∞, 0]`. -/
def weibullActiveMT (α x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α)) else 0

/-- Definitional unfolding of `weibullActiveMT`. -/
theorem weibullActiveMT_def (α x : ℝ) :
    weibullActiveMT α x =
      if 0 < x then Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α)) else 0 := by
  rfl

@[simp, grind =]
theorem weibullActiveMT_zero (α : ℝ) : weibullActiveMT α 0 = 0 := by
  simp [weibullActiveMT_def]

/-- `weibullActiveMT α` vanishes on `(-∞, 0]`. -/
theorem weibullActiveMT_of_nonpos {α x : ℝ} (hx : x ≤ 0) : weibullActiveMT α x = 0 := by
  rw [weibullActiveMT_def, ite_eq_right (not_lt.mpr hx)]

/-- On `(0, ∞)`, `weibullActiveMT α x` is given by `exp (-((Gamma (1 + 1 / α) / x) ^ α))`. -/
theorem weibullActiveMT_of_pos {α x : ℝ} (hx : 0 < x) :
    weibullActiveMT α x = Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α)) := by
  rw [weibullActiveMT_def, ite_eq_left hx]

/-- At unit shape `α = 1` (the exponential length-distribution case), `weibullActiveMT 1 x`
simplifies to `exp (-(1 / x))` for `0 < x`. -/
theorem weibullActiveMT_one_of_pos {x : ℝ} (hx : 0 < x) :
    weibullActiveMT 1 x = Real.exp (-(1 / x)) := by
  rw [weibullActiveMT_of_pos hx]
  norm_num [Real.Gamma_two]

/-- For every positive shape parameter `α`, the unit-scale Weibull mean `Gamma (1 + 1 / α)` is
strictly positive. -/
theorem Gamma_one_add_inv_pos {α : ℝ} (hα : 0 < α) : 0 < Real.Gamma (1 + 1 / α) := by
  have hpos : 0 < 1 + 1 / α := by positivity
  exact Real.Gamma_pos_of_pos hpos

/-- For every shape parameter `α ≥ 1`, convexity of `Real.Gamma` on `[1, 2]` between
`Gamma 1 = 1` and `Gamma 2 = 1` yields `Gamma (1 + 1 / α) ≤ 1`. -/
theorem Gamma_one_add_inv_le_one {α : ℝ} (hα : 1 ≤ α) : Real.Gamma (1 + 1 / α) ≤ 1 := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have ht0 : 0 ≤ 1 / α := by positivity
  have ht1 : 1 / α ≤ 1 := div_le_one_of_le₀ hα hα0.le
  have hcomb : (1 - 1 / α) • (1 : ℝ) + (1 / α) • (2 : ℝ) = 1 + 1 / α := by
    simp only [smul_eq_mul]
    ring
  have hconv := Real.convexOn_Gamma.2 (by simp : (1 : ℝ) ∈ Ioi 0) (by simp : (2 : ℝ) ∈ Ioi 0)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 (1 / α))
  rw [hcomb, Real.Gamma_one, Real.Gamma_two] at hconv
  simpa only [smul_eq_mul, mul_one, sub_add_cancel] using hconv

/-! ### Exact Weibull law mean, scaling, and survival identities -/

/-- The identity function is integrable under the mean-`L` Weibull law for all parameters. -/
theorem integrable_id_weibull_scaled (α L : ℝ) :
    Integrable id (TauCeti.Probability.weibullMeasure α (L / Real.Gamma (1 + 1 / α))) :=
  (TauCeti.Probability.integrable_pow_weibullMeasure α (L / Real.Gamma (1 + 1 / α)) 1).congr
    (Eventually.of_forall fun y ↦ pow_one y)

/-- The Weibull law with shape `α > 0` and scale `L / Gamma (1 + 1 / α)` (`L > 0`) has exact
mean `L`. -/
theorem integral_id_weibull_scaled {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    ∫ y, y ∂(TauCeti.Probability.weibullMeasure α (L / Real.Gamma (1 + 1 / α))) = L := by
  have hΓ : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  rw [TauCeti.Probability.integral_id_weibullMeasure hα (div_pos hL hΓ),
    div_mul_cancel₀ _ hΓ.ne']

/-- The survival probability above `Lcrit > 0` of the mean-`L` Weibull law with shape `α > 0` and
`L > 0` equals `weibullActiveMT α (L / Lcrit)`. -/
theorem weibullMeasure_real_Ioi_eq_weibullActiveMT {α L Lcrit : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLcrit : 0 < Lcrit) :
    (TauCeti.Probability.weibullMeasure α (L / Real.Gamma (1 + 1 / α))).real (Ioi Lcrit) =
      weibullActiveMT α (L / Lcrit) := by
  have hΓ : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  rw [TauCeti.Probability.measureReal_Ioi_weibullMeasure hα (div_pos hL hΓ) hLcrit,
    weibullActiveMT_of_pos (div_pos hL hLcrit)]
  congr 3
  have hL' : L ≠ 0 := hL.ne'
  have hLc' : Lcrit ≠ 0 := hLcrit.ne'
  have hΓ' : Real.Gamma (1 + 1 / α) ≠ 0 := hΓ.ne'
  field_simp

/-- Rescaling the unit-scale Weibull law `weibullMeasure α 1` (`α > 0`) to target mean `L > 0`
via `scaledLengthMeasure` yields `weibullMeasure α (L / Gamma (1 + 1 / α))`. -/
theorem scaledLengthMeasure_unit_weibull_eq {α L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    scaledLengthMeasure (TauCeti.Probability.weibullMeasure α 1) L =
      TauCeti.Probability.weibullMeasure α (L / Real.Gamma (1 + 1 / α)) := by
  have hΓ : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  rw [scaledLengthMeasure_def, TauCeti.Probability.integral_id_weibullMeasure hα one_pos,
    one_mul, TauCeti.Probability.weibullMeasure_map_const_mul (div_pos hL hΓ), mul_one]

/-! ### Monotonicity, asymptotic behavior, and global `C¹` regularity of `weibullActiveMT` -/

/-- For every `α > 0`, `weibullActiveMT α` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_weibullActiveMT {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (weibullActiveMT α) (Ici 0) := by
  intro x hx y hy hxy
  have hg : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  have hy0 : 0 < y := lt_of_le_of_lt hx hxy
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [weibullActiveMT_zero, weibullActiveMT_of_pos hy0]
    exact Real.exp_pos _
  · rw [weibullActiveMT_of_pos hx0, weibullActiveMT_of_pos hy0]
    refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
    exact Real.rpow_lt_rpow (div_pos hg hy0).le (div_lt_div_of_pos_left hg hx0 hxy) hα

/-- For every `α > 0`, `weibullActiveMT α x` tends to `1` as `x → +∞`. -/
theorem tendsto_weibullActiveMT_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (weibullActiveMT α) atTop (𝓝 1) := by
  have hpow : Tendsto (fun x : ℝ ↦ (Real.Gamma (1 + 1 / α) / x) ^ α) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
      (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
  have hexp :
      Tendsto (fun x : ℝ ↦ Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hpow.neg
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (weibullActiveMT_of_pos hx).symm

/-- Helper limit: as `x → 0⁺`, `(Gamma (1 + 1 / α) / x) ^ α → +∞` for `α > 0`. -/
private lemma tendsto_gamma_div_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ (Real.Gamma (1 + 1 / α) / x) ^ α) (𝓝[>] 0) atTop := by
  have hg : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  have hdiv : Tendsto (fun x : ℝ ↦ Real.Gamma (1 + 1 / α) / x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hg tendsto_inv_nhdsGT_zero
  exact (tendsto_rpow_atTop hα).comp hdiv

/-- Helper limit: for any exponent `s : ℝ` and `α > 0`,
`((Gamma (1 + 1 / α) / x) ^ α) ^ s * exp (-((Gamma (1 + 1 / α) / x) ^ α)) → 0` as `x → 0⁺`. -/
private lemma tendsto_rpow_weibull_arg_mul_exp_nhdsGT_zero {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Tendsto
      (fun x : ℝ ↦
        ((Real.Gamma (1 + 1 / α) / x) ^ α) ^ s *
          Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α)))
      (𝓝[>] 0) (𝓝 0) := by
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos
  simpa only [Function.comp_def, neg_one_mul] using
    hbase.comp (tendsto_gamma_div_rpow_nhdsGT_zero hα)

/-- On `(-∞, 0)`, `weibullActiveMT α` has derivative `0`. -/
theorem hasDerivAt_weibullActiveMT_of_neg {α x : ℝ} (hx : x < 0) :
    HasDerivAt (weibullActiveMT α) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact weibullActiveMT_of_nonpos hy.le

/-- At the boundary `x = 0`, `weibullActiveMT α` (`α > 0`) is differentiable with derivative `0`,
because `exp (-((Gamma (1 + 1 / α) / x) ^ α)) / x` vanishes to all algebraic orders as `x → 0⁺`. -/
theorem hasDerivAt_weibullActiveMT_zero {α : ℝ} (hα : 0 < α) :
    HasDerivAt (weibullActiveMT α) 0 0 := by
  have hg : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  have hleft : HasDerivWithinAt (weibullActiveMT α) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_ (weibullActiveMT_zero α)
    intro y hy
    exact weibullActiveMT_of_nonpos hy
  have hright : HasDerivWithinAt (weibullActiveMT α) 0 (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim :
        Tendsto
          (fun x : ℝ ↦
            (Real.Gamma (1 + 1 / α))⁻¹ *
              (((Real.Gamma (1 + 1 / α) / x) ^ α) ^ (1 / α) *
                Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α))))
          (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_weibull_arg_mul_exp_nhdsGT_zero hα (1 / α)).const_mul
        (Real.Gamma (1 + 1 / α))⁻¹
    have hnhds : 𝓝[Ioi (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
      congr 1
      ext y
      simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_gt
    rw [hnhds]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    rw [slope_def_field, weibullActiveMT_of_pos hx0, weibullActiveMT_zero, sub_zero, sub_zero,
      ← Real.rpow_mul (div_pos hg hx0).le, mul_one_div_cancel hα.ne', Real.rpow_one]
    have hg' : Real.Gamma (1 + 1 / α) ≠ 0 := hg.ne'
    have hx' : x ≠ 0 := hx0.ne'
    field_simp
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  simpa only [hunion, hasDerivWithinAt_univ] using hleft.union hright

/-- At every `x > 0` and for `α > 0`, `weibullActiveMT α` has derivative
`α / x * (Gamma (1 + 1 / α) / x) ^ α * exp (-((Gamma (1 + 1 / α) / x) ^ α))`. -/
theorem hasDerivAt_weibullActiveMT_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (weibullActiveMT α)
      (α / x * (Real.Gamma (1 + 1 / α) / x) ^ α *
        Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α)))
      x := by
  have hg : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  have hdiv : HasDerivAt (fun z : ℝ ↦ Real.Gamma (1 + 1 / α) / z)
      (-Real.Gamma (1 + 1 / α) / x ^ 2) x := by
    have hinv := ((hasDerivAt_id' x).inv hx.ne').const_mul (Real.Gamma (1 + 1 / α))
    refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ div_eq_mul_inv _ _)
      |>.congr_deriv ?_
    ring
  have hpow : HasDerivAt (fun z : ℝ ↦ (Real.Gamma (1 + 1 / α) / z) ^ α)
      (α * (Real.Gamma (1 + 1 / α) / x) ^ (α - 1) * (-Real.Gamma (1 + 1 / α) / x ^ 2)) x := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (div_pos hg hx).ne')).comp x hdiv
    simpa only [Function.comp_def, mul_assoc] using hcomp
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-((Real.Gamma (1 + 1 / α) / z) ^ α)))
      (α / x * (Real.Gamma (1 + 1 / α) / x) ^ α *
        Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α)))
      x := by
    have hneg : HasDerivAt (fun z : ℝ ↦ -((Real.Gamma (1 + 1 / α) / z) ^ α))
        (-(α * (Real.Gamma (1 + 1 / α) / x) ^ (α - 1) * (-Real.Gamma (1 + 1 / α) / x ^ 2))) x :=
      hpow.neg
    refine hneg.exp.congr_deriv ?_
    rw [Real.rpow_sub_one (div_pos hg hx).ne']
    have hg' : Real.Gamma (1 + 1 / α) ≠ 0 := hg.ne'
    have hx' : x ≠ 0 := hx.ne'
    field_simp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact weibullActiveMT_of_pos hz

/-- The derivative of `weibullActiveMT α` (`α > 0`) tends to `0` as `x → 0⁺`. -/
theorem tendsto_deriv_weibullActiveMT_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (deriv (weibullActiveMT α)) (𝓝[>] 0) (𝓝 0) := by
  have hg : 0 < Real.Gamma (1 + 1 / α) := Gamma_one_add_inv_pos hα
  have hlim :
      Tendsto
        (fun x : ℝ ↦
          (α / Real.Gamma (1 + 1 / α)) *
            (((Real.Gamma (1 + 1 / α) / x) ^ α) ^ (1 + 1 / α) *
              Real.exp (-((Real.Gamma (1 + 1 / α) / x) ^ α))))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_weibull_arg_mul_exp_nhdsGT_zero hα (1 + 1 / α)).const_mul
      (α / Real.Gamma (1 + 1 / α))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  rw [(hasDerivAt_weibullActiveMT_of_pos hα hx0).deriv,
    Real.rpow_add (Real.rpow_pos_of_pos (div_pos hg hx0) α),
    Real.rpow_one, ← Real.rpow_mul (div_pos hg hx0).le, mul_one_div_cancel hα.ne', Real.rpow_one]
  have hg' : Real.Gamma (1 + 1 / α) ≠ 0 := hg.ne'
  have hx' : x ≠ 0 := hx0.ne'
  field_simp

/-- For every `α > 0`, `weibullActiveMT α` is globally continuously differentiable (`C¹`) on `ℝ`,
including across the boundary `x = 0`. -/
theorem contDiff_one_weibullActiveMT {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 1 (weibullActiveMT α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hasDerivAt_weibullActiveMT_of_neg hx).differentiableAt
    · exact (hasDerivAt_weibullActiveMT_zero hα).differentiableAt
    · exact (hasDerivAt_weibullActiveMT_of_pos hα hx).differentiableAt
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact ((hasDerivAt_weibullActiveMT_of_neg hy).deriv).symm
    · have hd0 : deriv (weibullActiveMT α) 0 = 0 :=
        (hasDerivAt_weibullActiveMT_zero hα).deriv
      have hleft : ContinuousWithinAt (deriv (weibullActiveMT α)) (Iic 0) 0 := by
        rw [ContinuousWithinAt, hd0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rcases eq_or_lt_of_le hy with rfl | hyneg
        · exact hd0.symm
        · exact ((hasDerivAt_weibullActiveMT_of_neg hyneg).deriv).symm
      have hright : ContinuousWithinAt (deriv (weibullActiveMT α)) (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hd0]
        exact tendsto_deriv_weibullActiveMT_nhdsGT_zero hα
      have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
      simpa only [hunion, continuousWithinAt_univ] using hleft.union hright
    · have hdiv_cont : ContinuousAt (fun y : ℝ ↦ Real.Gamma (1 + 1 / α) / y) x :=
        continuousAt_const.div continuousAt_id hx.ne'
      have hpow_cont : ContinuousAt (fun y : ℝ ↦ (Real.Gamma (1 + 1 / α) / y) ^ α) x :=
        (Real.continuous_rpow_const hα.le).continuousAt.comp hdiv_cont
      have hform_cont :
          ContinuousAt
            (fun y : ℝ ↦
              α / y * (Real.Gamma (1 + 1 / α) / y) ^ α *
                Real.exp (-((Real.Gamma (1 + 1 / α) / y) ^ α)))
            x :=
        ((continuousAt_const.div continuousAt_id hx.ne').mul hpow_cont).mul
          (Real.continuous_exp.continuousAt.comp hpow_cont.neg)
      refine hform_cont.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ((hasDerivAt_weibullActiveMT_of_pos hα hy).deriv).symm

/-- For every positive shape parameter `α > 0`, `weibullActiveMT α` satisfies all conditions of an
active microtubule proportion function (`IsActiveMTProp`). -/
theorem isActiveMTProp_weibullActiveMT {α : ℝ} (hα : 0 < α) :
    IsActiveMTProp (weibullActiveMT α) :=
  ⟨(contDiff_one_weibullActiveMT hα).contDiffOn,
    strictMonoOn_weibullActiveMT hα,
    weibullActiveMT_zero α,
    tendsto_weibullActiveMT_atTop hα⟩

/-- Specialization of `isActiveMTProp_weibullActiveMT` to shape parameters `α ≥ 1`. -/
theorem isActiveMTProp_weibullActiveMT_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    IsActiveMTProp (weibullActiveMT α) :=
  isActiveMTProp_weibullActiveMT (zero_lt_one.trans_le hα)

end Papers.arxiv_2310_13666

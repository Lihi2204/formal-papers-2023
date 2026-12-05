module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13722.EntropyRates

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Szegő Logarithmic Integrability, Radon–Nikodym Entropy Rates, and Candidate Sharpness Weights

Formalizes three mathematical components of Roman Bessonov's paper
*"On rate of convergence for universality limits"* (`arXiv:2306.13722v1`), proved under standard
Lean axioms:

1. **Szegő logarithmic-integral equivalence** (`RatesArxiv.tex`, Section 1, lines 80–83):
   for a finite Borel measure `μ` on `Circle` whose Radon–Nikodym derivative `w = dμ/dm` against
   normalized Haar measure `circleLebesgueMeasure` is almost everywhere strictly positive,
   `log w ∈ L¹(m)` is equivalent to finiteness of the negative-part lower Lebesgue integral
   `∫⁻ ξ, ENNReal.ofReal (-log (w ξ)) dm < ⊤` (`∫_𝕋 log w dm > -∞`), since `log x ≤ x` for all
   `x > 0` bounds `(log w)⁺ ≤ w`.
2. **Literal Radon–Nikodym formulation of Theorem 2** (`RatesArxiv.tex`, Section 1,
   lines 108–119): two-sided radial asymptotics `szegoEntropy μ (ρ * ζ)` comparable to
   `holderEntropyRate s ρ` for any absolutely continuous Szegő probability measure
   `μ ≪ circleLebesgueMeasure` and any almost-everywhere density representative `w =ᵐ dμ/dm` that
   is continuous, positive at `ζ`, and locally `s`-Hölder comparable on a neighborhood `I ∈ 𝓝 ζ`,
   without requiring global Borel measurability or global nonnegativity of `w`.
3. **Candidate sharpness weight family `w_s(e^{iθ}) = c_s e^{|θ|^s}`** (`RatesArxiv.tex`,
   Section 1, lines 138–141 and Section 5, lines 728–732): global continuity via
   `|arg ξ| = arccos(Re ξ)`, strict positivity, unit-mass normalization, probability and Szegő
   class membership, explicit two-sided `s`-Hölder bounds at `ζ = 1`, radial Szegő entropy
   asymptotics `szegoEntropy (sharpnessCandidateMeasure s) ρ asymp holderEntropyRate s ρ`, and
   discrete sequence rates `szegoEntropy (sharpnessCandidateMeasure s) (1 - 1/n) asymp n^{-2s}`
   for `0 < s < 1/2` together with the critical (`s = 1/2`, rate `n⁻¹ log n`) and supercritical
   (`s > 1/2`, rate `n⁻¹`) companion witnesses. (The numerical MATLAB experiments in Section 5 for
   the reproducing-kernel lower bound are explicitly noted in `RatesArxiv.tex` line 150 and line
   724 as an open mathematical problem.)

## Main declarations

* Logarithmic-integral equivalence:
  `Papers.arxiv_2306_13722.integrable_posPart_log_of_integrable`,
  `Papers.arxiv_2306_13722.integrable_log_iff_lintegral_negPart_lt_top`,
  `Papers.arxiv_2306_13722.integral_log_eq_posPart_sub_lintegral_negPart`,
  `Papers.arxiv_2306_13722.lintegral_negPart_log_eq_top_of_not_integrable`,
  `Papers.arxiv_2306_13722.integrable_log_rnDeriv_iff_lintegral_negPart_lt_top`,
  `Papers.arxiv_2306_13722.lintegral_negPart_log_rnDeriv_eq_top_of_not_integrable`,
  `Papers.arxiv_2306_13722.isSzegoMeasure_iff_lintegral_negPart_lt_top`.
* Radon–Nikodym locally Hölder entropy asymptotics:
  `Papers.arxiv_2306_13722.szegoEntropy_radial_asymp_of_ac_holder`,
  `Papers.arxiv_2306_13722.szegoEntropy_radial_asymp_of_ac_half_lt`,
  `Papers.arxiv_2306_13722.szegoEntropy_radial_asymp_of_ac_half`,
  `Papers.arxiv_2306_13722.szegoEntropy_radial_asymp_of_ac_lt_half`.
* Candidate sharpness family `w_s(e^{iθ}) = c_s e^{|θ|^s}`:
  `Papers.arxiv_2306_13722.sharpnessUnnormWeight`,
  `Papers.arxiv_2306_13722.sharpnessNormConst`,
  `Papers.arxiv_2306_13722.sharpnessCandidateWeight`,
  `Papers.arxiv_2306_13722.sharpnessCandidateMeasure`,
  `Papers.arxiv_2306_13722.abs_arg_circle_eq_arccos_re`,
  `Papers.arxiv_2306_13722.sharpnessCandidateWeight_circleExp`,
  `Papers.arxiv_2306_13722.continuous_sharpnessCandidateWeight`,
  `Papers.arxiv_2306_13722.sharpnessCandidateWeight_pos`,
  `Papers.arxiv_2306_13722.isProbabilityMeasure_sharpnessCandidateMeasure`,
  `Papers.arxiv_2306_13722.isSzegoMeasure_sharpnessCandidateMeasure`,
  `Papers.arxiv_2306_13722.sharpnessCandidateWeight_sub_one_bounds`,
  `Papers.arxiv_2306_13722.sharpnessCandidateWeight_holder_at_one`,
  `Papers.arxiv_2306_13722.szegoEntropy_sharpnessCandidateMeasure_asymp`,
  `Papers.arxiv_2306_13722.szegoEntropy_sharpnessCandidateMeasure_nat_asymp_of_lt_half`,
  `Papers.arxiv_2306_13722.szegoEntropy_sharpnessCandidateMeasure_nat_asymp_half`,
  `Papers.arxiv_2306_13722.szegoEntropy_sharpnessCandidateMeasure_nat_asymp_of_half_lt`.

## Source correspondence

* `RatesArxiv.tex` (`arXiv:2306.13722v1`), Section 1, lines 80–83:
  `integrable_log_rnDeriv_iff_lintegral_negPart_lt_top` and
  `isSzegoMeasure_iff_lintegral_negPart_lt_top`, proved under standard Lean axioms.
* `RatesArxiv.tex` (`arXiv:2306.13722v1`), Section 1, Theorem 2 (`\label{t2}`, lines 108–119):
  `szegoEntropy_radial_asymp_of_ac_holder`, proved under standard Lean axioms.
* `RatesArxiv.tex` (`arXiv:2306.13722v1`), Section 1, lines 138–141 and Section 5 (`\label{s5}`,
  lines 728–732): `sharpnessCandidateWeight`, `sharpnessCandidateMeasure`, and
  `szegoEntropy_sharpnessCandidateMeasure_nat_asymp_of_lt_half`, proved under standard Lean
  axioms.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_13722

/-! ### Szegő Logarithmic Integrability Equivalence -/

/-- For every positive real `x`, `Real.log x ≤ x`. -/
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

/-- For every positive real `x`, `max (Real.log x) 0 ≤ x`. -/
private lemma max_log_zero_le_self {x : ℝ} (hx : 0 < x) : max (Real.log x) 0 ≤ x :=
  max_le (log_le_self_of_pos hx) hx.le

/-- Pointwise `ℝ≥0∞` norm domination of `Real.log x` by `x` and `(-Real.log x)` for `x > 0`. -/
private lemma enorm_log_le_add_ofReal_neg {x : ℝ} (hx : 0 < x) :
    ‖Real.log x‖ₑ ≤ ‖x‖ₑ + ENNReal.ofReal (-Real.log x) := by
  rcases le_or_gt 0 (Real.log x) with hlog | hlog
  · have hle : ‖Real.log x‖ₑ ≤ ‖x‖ₑ := by
      rw [eNorm_eq_ofReal hlog, eNorm_eq_ofReal hx.le]
      exact ENNReal.ofReal_le_ofReal (log_le_self_of_pos hx)
    exact hle.trans le_self_add
  · have hneg : ‖Real.log x‖ₑ = ENNReal.ofReal (-Real.log x) := by
      rw [← eNorm_neg, eNorm_eq_ofReal (neg_pos.mpr hlog).le]
    rw [hneg]
    exact le_add_self

/-- For a finite Borel measure `μ` on `Circle`, `(μ.rnDeriv circleLebesgueMeasure ·).toReal` is
`circleLebesgueMeasure`-integrable. -/
private lemma integrable_toReal_rnDeriv_circle (μ : Measure Circle) [IsFiniteMeasure μ] :
    Integrable (fun ξ : Circle ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
      circleLebesgueMeasure :=
  integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv μ circleLebesgueMeasure).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ circleLebesgueMeasure).ne

/-- If `w : Circle → ℝ` is `circleLebesgueMeasure`-integrable and almost everywhere strictly
positive, then the positive part `fun ξ ↦ max (Real.log (w ξ)) 0` is integrable and its integral
is at most `∫ ξ, w ξ ∂circleLebesgueMeasure`. -/
theorem integrable_posPart_log_of_integrable {w : Circle → ℝ}
    (hw_int : Integrable w circleLebesgueMeasure)
    (hw_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < w ξ) :
    Integrable (fun ξ : Circle ↦ max (Real.log (w ξ)) 0) circleLebesgueMeasure ∧
      (∫ ξ : Circle, max (Real.log (w ξ)) 0 ∂circleLebesgueMeasure) ≤
        ∫ ξ : Circle, w ξ ∂circleLebesgueMeasure := by
  have hae_meas : AEStronglyMeasurable (fun ξ : Circle ↦ max (Real.log (w ξ)) 0)
      circleLebesgueMeasure :=
    ((Real.measurable_log.comp_aemeasurable hw_int.aemeasurable).max
      aemeasurable_const).aestronglyMeasurable
  have hint : Integrable (fun ξ : Circle ↦ max (Real.log (w ξ)) 0) circleLebesgueMeasure :=
    hw_int.mono' hae_meas (hw_pos.mono fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_log_zero_le_self hξ)
  exact ⟨hint, integral_mono_ae hint hw_int (hw_pos.mono fun _ hξ ↦ max_log_zero_le_self hξ)⟩

/-- For an integrable almost-everywhere positive function `w : Circle → ℝ`, `Real.log ∘ w` is
`circleLebesgueMeasure`-integrable if and only if the negative-part lower Lebesgue integral
`∫⁻ ξ, ENNReal.ofReal (-Real.log (w ξ)) ∂circleLebesgueMeasure` is finite. -/
theorem integrable_log_iff_lintegral_negPart_lt_top {w : Circle → ℝ}
    (hw_int : Integrable w circleLebesgueMeasure)
    (hw_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < w ξ) :
    Integrable (fun ξ : Circle ↦ Real.log (w ξ)) circleLebesgueMeasure ↔
      (∫⁻ ξ : Circle, ENNReal.ofReal (-Real.log (w ξ)) ∂circleLebesgueMeasure) < ⊤ := by
  constructor
  · intro hlog
    refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hlog.hasFiniteIntegral
    calc
      ENNReal.ofReal (-Real.log (w ξ)) ≤ ENNReal.ofReal |Real.log (w ξ)| :=
        ENNReal.ofReal_le_ofReal (neg_le_abs _)
      _ = ‖Real.log (w ξ)‖ₑ := (eNorm_eq_ofReal_abs _).symm
  · intro hneg
    refine ⟨(Real.measurable_log.comp_aemeasurable hw_int.aemeasurable).aestronglyMeasurable, ?_⟩
    have hbound :
        (∫⁻ ξ : Circle, ‖Real.log (w ξ)‖ₑ ∂circleLebesgueMeasure) ≤
          (∫⁻ ξ : Circle, (‖w ξ‖ₑ + ENNReal.ofReal (-Real.log (w ξ)))
            ∂circleLebesgueMeasure) :=
      lintegral_mono_ae (hw_pos.mono fun _ hξ ↦ enorm_log_le_add_ofReal_neg hξ)
    rw [lintegral_add_left' hw_int.aestronglyMeasurable.eNorm] at hbound
    exact lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨hw_int.hasFiniteIntegral, hneg⟩)

/-- Real Bochner integral decomposition of `Real.log ∘ w` into its positive-part integral minus
the finite negative-part lower Lebesgue integral. -/
theorem integral_log_eq_posPart_sub_lintegral_negPart {w : Circle → ℝ}
    (hlog : Integrable (fun ξ : Circle ↦ Real.log (w ξ)) circleLebesgueMeasure) :
    (∫ ξ : Circle, Real.log (w ξ) ∂circleLebesgueMeasure) =
      (∫ ξ : Circle, max (Real.log (w ξ)) 0 ∂circleLebesgueMeasure) -
        (∫⁻ ξ : Circle, ENNReal.ofReal (-Real.log (w ξ)) ∂circleLebesgueMeasure).toReal := by
  have hpos_int : Integrable (fun ξ : Circle ↦ max (Real.log (w ξ)) 0) circleLebesgueMeasure :=
    hlog.pos_part
  have hneg_int : Integrable (fun ξ : Circle ↦ max (-Real.log (w ξ)) 0) circleLebesgueMeasure :=
    hlog.neg_part
  have hsplit : (fun ξ : Circle ↦ Real.log (w ξ)) =
      fun ξ ↦ max (Real.log (w ξ)) 0 - max (-Real.log (w ξ)) 0 := by
    ext ξ
    rcases le_total 0 (Real.log (w ξ)) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hl_eq : (∫⁻ ξ : Circle, ENNReal.ofReal (-Real.log (w ξ)) ∂circleLebesgueMeasure) =
      ENNReal.ofReal (∫ ξ : Circle, max (-Real.log (w ξ)) 0 ∂circleLebesgueMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hneg_int
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)]
    refine lintegral_congr fun ξ ↦ ?_
    rcases le_total 0 (-Real.log (w ξ)) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]
  have hnn : 0 ≤ ∫ ξ : Circle, max (-Real.log (w ξ)) 0 ∂circleLebesgueMeasure :=
    integral_nonneg fun _ ↦ le_max_right _ _
  rw [hl_eq, ENNReal.toReal_ofReal hnn, ← integral_sub hpos_int hneg_int, ← hsplit]

/-- When `w : Circle → ℝ` is integrable and almost everywhere strictly positive, failure of
`Integrable (fun ξ ↦ Real.log (w ξ)) circleLebesgueMeasure` forces the negative-part lower
Lebesgue integral `∫⁻ ξ, ENNReal.ofReal (-Real.log (w ξ)) ∂circleLebesgueMeasure` to be `⊤`,
while the positive part `max (Real.log (w ·)) 0` remains integrable. -/
theorem lintegral_negPart_log_eq_top_of_not_integrable {w : Circle → ℝ}
    (hw_int : Integrable w circleLebesgueMeasure)
    (hw_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < w ξ)
    (hnot : ¬ Integrable (fun ξ : Circle ↦ Real.log (w ξ)) circleLebesgueMeasure) :
    Integrable (fun ξ : Circle ↦ max (Real.log (w ξ)) 0) circleLebesgueMeasure ∧
      (∫⁻ ξ : Circle, ENNReal.ofReal (-Real.log (w ξ)) ∂circleLebesgueMeasure) = ⊤ := by
  refine ⟨(integrable_posPart_log_of_integrable hw_int hw_pos).1, ?_⟩
  rw [← not_lt_top_iff]
  exact fun hlt ↦ hnot ((integrable_log_iff_lintegral_negPart_lt_top hw_int hw_pos).mpr hlt)

/-- For a finite Borel measure `μ` on `Circle` whose Radon–Nikodym derivative against
`circleLebesgueMeasure` is almost everywhere positive, `log (dμ/dm)` is integrable if and only if
the lower Lebesgue integral of its negative part is finite. -/
theorem integrable_log_rnDeriv_iff_lintegral_negPart_lt_top (μ : Measure Circle)
    [IsFiniteMeasure μ]
    (hw_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
      0 < (μ.rnDeriv circleLebesgueMeasure ξ).toReal) :
    Integrable (fun ξ : Circle ↦ Real.log ((μ.rnDeriv circleLebesgueMeasure ξ).toReal))
      circleLebesgueMeasure ↔
    (∫⁻ ξ : Circle, ENNReal.ofReal (-(Real.log ((μ.rnDeriv circleLebesgueMeasure ξ).toReal)))
      ∂circleLebesgueMeasure) < ⊤ :=
  integrable_log_iff_lintegral_negPart_lt_top (integrable_toReal_rnDeriv_circle μ) hw_pos

/-- For a finite Borel measure `μ` on `Circle` with almost everywhere positive Radon–Nikodym
derivative against `circleLebesgueMeasure`, non-integrability of `log (dμ/dm)` is equivalent to
divergence of the negative-part lower Lebesgue integral to `⊤`. -/
theorem lintegral_negPart_log_rnDeriv_eq_top_of_not_integrable (μ : Measure Circle)
    [IsFiniteMeasure μ]
    (hw_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
      0 < (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
    (hnot : ¬ Integrable (fun ξ : Circle ↦ Real.log ((μ.rnDeriv circleLebesgueMeasure ξ).toReal))
      circleLebesgueMeasure) :
    (∫⁻ ξ : Circle, ENNReal.ofReal (-(Real.log ((μ.rnDeriv circleLebesgueMeasure ξ).toReal)))
      ∂circleLebesgueMeasure) = ⊤ :=
  (lintegral_negPart_log_eq_top_of_not_integrable (integrable_toReal_rnDeriv_circle μ)
    hw_pos hnot).2

/-- Characterization of Szegő class membership for finite Borel measures on `Circle` via
almost-everywhere positivity of `dμ/dm` and finiteness of the negative-part log integral. -/
theorem isSzegoMeasure_iff_lintegral_negPart_lt_top (μ : Measure Circle) [IsFiniteMeasure μ] :
    IsSzegoMeasure μ ↔
      (∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
        0 < (μ.rnDeriv circleLebesgueMeasure ξ).toReal) ∧
      (∫⁻ ξ : Circle, ENNReal.ofReal (-(Real.log ((μ.rnDeriv circleLebesgueMeasure ξ).toReal)))
        ∂circleLebesgueMeasure) < ⊤ := by
  rw [isSzegoMeasure_iff]
  exact and_congr_right fun hw_pos ↦
    integrable_log_rnDeriv_iff_lintegral_negPart_lt_top μ hw_pos

/-! ### Literal Radon–Nikodym Formulation of Locally Hölder Entropy Asymptotics -/

/-- A function `w : Circle → ℝ` continuous on a closed set `K` spliced with a globally measurable
fallback `g : Circle → ℝ` on `Kᶜ` is Borel measurable on `Circle`. -/
private lemma measurable_piecewise_of_isClosed_continuousOn {K : Set Circle}
    (hK_closed : IsClosed K) {w g : Circle → ℝ} [DecidablePred (· ∈ K)]
    (hw_cont : ContinuousOn w K) (hg_meas : Measurable g) :
    Measurable (K.piecewise w g) := by
  refine measurable_of_Iio fun a ↦ ?_
  obtain ⟨V, hV_open, hVK⟩ := continuousOn_iff'.mp hw_cont (Iio a) isOpen_Iio
  have hpre : K.piecewise w g ⁻¹' Iio a = (V ∩ K) ∪ (g ⁻¹' Iio a ∩ Kᶜ) := by
    ext ξ; simp only [Set.piecewise, mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
    split_ifs with hξ
    · have hmem : ξ ∈ w ⁻¹' Iio a ∩ K ↔ ξ ∈ V ∩ K := by rw [hVK]
      simpa [hξ] using hmem
    · simp [hξ]
  rw [hpre]
  exact (hV_open.measurableSet.inter hK_closed.measurableSet).union
    ((hg_meas measurableSet_Iio).inter hK_closed.measurableSet.compl)

/-- Radial asymptotics of Szegő relative entropy for absolutely continuous probability measures
`μ ≪ circleLebesgueMeasure` in the Szegő class: if `w` is any almost-everywhere density
representative of `dμ/dm` that is continuous on a neighborhood `I ∈ 𝓝 ζ`, positive at `ζ`, and
satisfies `k₁ ‖ξ - ζ‖ ^ s ≤ |w ξ - w ζ| ≤ k₂ ‖ξ - ζ‖ ^ s` on `I` for `s, k₁, k₂ > 0`, then
`szegoEntropy μ (ρ * ζ)` is comparable to `holderEntropyRate s ρ` on `[ρ₀, 1)` for some
`ρ₀ ∈ (0, 1)`. -/
theorem szegoEntropy_radial_asymp_of_ac_holder {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) (hac : μ ≪ circleLebesgueMeasure) {w : Circle → ℝ}
    (hw_ae : w =ᵐ[circleLebesgueMeasure] fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {s k₁ k₂ : ℝ} (hs : 0 < s) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ico ρ₀ 1,
      c₁ * holderEntropyRate s ρ ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * holderEntropyRate s ρ := by
  classical
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨r₂, hr₂, hr₂_pos⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt hI)
    (w ζ / 2) (half_pos hwζ)
  let r₀ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr₁) (half_pos hr₂)
  let K : Set Circle := Metric.closedBall ζ r₀
  have hK_sub_I : K ⊆ I :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (r₁ / 2) (r₂ / 2)])).trans hr₁_sub
  have hw_pos_K : ∀ ξ ∈ K, 0 < w ξ := fun ξ hξ ↦ by
    have hd : dist ξ ζ < r₂ := by
      have hle : dist ξ ζ ≤ r₀ := hξ
      linarith [min_le_right (r₁ / 2) (r₂ / 2)]
    have hlt : |w ξ - w ζ| < w ζ / 2 := by simpa [Real.dist_eq] using hr₂_pos hd
    linarith [(abs_lt.mp hlt).1]
  let w_rn : Circle → ℝ := fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal
  let w' : Circle → ℝ := K.piecewise w w_rn
  have hw'_meas : Measurable w' :=
    measurable_piecewise_of_isClosed_continuousOn Metric.isClosed_closedBall
      (hw_cont.mono hK_sub_I) (Measure.measurable_rnDeriv μ circleLebesgueMeasure).ennreal_toReal
  have hw'_nn : ∀ ξ : Circle, 0 ≤ w' ξ := fun ξ ↦ by
    dsimp [w', Set.piecewise]
    split_ifs with hξ <;> [exact (hw_pos_K ξ hξ).le; exact ENNReal.toReal_nonneg]
  have hw'_eq_K : ∀ ξ ∈ K, w' ξ = w ξ := fun ξ hξ ↦ Set.piecewise_eq_of_mem _ _ _ hξ
  have hw'_ae_rn : (fun ξ : Circle ↦ ENNReal.ofReal (w' ξ)) =ᵐ[circleLebesgueMeasure]
      μ.rnDeriv circleLebesgueMeasure := by
    filter_upwards [hw_ae, Measure.rnDeriv_lt_top μ circleLebesgueMeasure] with ξ hξ hlt
    have hw'_val : w' ξ = w_rn ξ := by
      dsimp [w', Set.piecewise]; split_ifs with hmem <;> [exact hξ; rfl]
    rw [hw'_val]; exact ENNReal.ofReal_toReal hlt.ne
  have hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w' ξ)) := by
    rw [withDensity_congr_ae hw'_ae_rn,
      Measure.withDensity_rnDeriv_eq μ circleLebesgueMeasure hac]
  have hw'_ζ : 0 < w' ζ := by rw [hw'_eq_K ζ (Metric.mem_closedBall_self hr₀.le)]; exact hwζ
  have hw'_cont : ContinuousOn w' K := (hw_cont.mono hK_sub_I).congr hw'_eq_K
  have hw'_sim : ∀ ξ ∈ K, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w' ξ - w' ζ| ∧
      |w' ξ - w' ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s := fun ξ hξ ↦ by
    rw [hw'_eq_K ξ hξ, hw'_eq_K ζ (Metric.mem_closedBall_self hr₀.le)]
    exact hsim ξ (hK_sub_I hξ)
  obtain ⟨c₁, c₂, ρ₀, hc₁, hc₂, hρ₀_lt, hbounds⟩ :=
    szegoEntropy_radial_asymp_of_holder hμ hw'_meas hw'_nn hμ_eq
      (Metric.closedBall_mem_nhds ζ hr₀) hw'_cont hw'_ζ hs hk₁ hk₂ hw'_sim
  refine ⟨c₁, c₂, hc₁, hc₂, max ρ₀ (1 / 2), ⟨?_, max_lt hρ₀_lt (by norm_num)⟩,
    fun ρ hρ ↦ hbounds ρ ((le_max_left _ _).trans hρ.1) hρ.2⟩
  linarith [le_max_right ρ₀ (1 / 2)]

/-- Supercritical regime `1 / 2 < s` of `szegoEntropy_radial_asymp_of_ac_holder` (linear rate
`1 - ρ`). -/
theorem szegoEntropy_radial_asymp_of_ac_half_lt {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) (hac : μ ≪ circleLebesgueMeasure) {w : Circle → ℝ}
    (hw_ae : w =ᵐ[circleLebesgueMeasure] fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {s k₁ k₂ : ℝ} (hs : 1 / 2 < s) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ico ρ₀ 1,
      c₁ * (1 - ρ) ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * (1 - ρ) := by
  simpa only [holderEntropyRate_of_half_lt hs] using szegoEntropy_radial_asymp_of_ac_holder
    hμ hac hw_ae hI hw_cont hwζ (by linarith) hk₁ hk₂ hsim

/-- Critical regime `s = 1 / 2` of `szegoEntropy_radial_asymp_of_ac_holder` (rate
`(1 - ρ) * |Real.log (1 - ρ)|`). -/
theorem szegoEntropy_radial_asymp_of_ac_half {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) (hac : μ ≪ circleLebesgueMeasure) {w : Circle → ℝ}
    (hw_ae : w =ᵐ[circleLebesgueMeasure] fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (1 / 2 : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ico ρ₀ 1,
      c₁ * ((1 - ρ) * |Real.log (1 - ρ)|) ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * ((1 - ρ) * |Real.log (1 - ρ)|) := by
  simpa only [holderEntropyRate_half] using szegoEntropy_radial_asymp_of_ac_holder
    hμ hac hw_ae hI hw_cont hwζ (by norm_num) hk₁ hk₂ hsim

/-- Subcritical regime `0 < s < 1 / 2` of `szegoEntropy_radial_asymp_of_ac_holder` (rate
`(1 - ρ) ^ (2 * s)`). -/
theorem szegoEntropy_radial_asymp_of_ac_lt_half {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) (hac : μ ≪ circleLebesgueMeasure) {w : Circle → ℝ}
    (hw_ae : w =ᵐ[circleLebesgueMeasure] fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {s k₁ k₂ : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ico ρ₀ 1,
      c₁ * (1 - ρ) ^ (2 * s) ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * (1 - ρ) ^ (2 * s) := by
  simpa only [holderEntropyRate_of_lt_half hs] using szegoEntropy_radial_asymp_of_ac_holder
    hμ hac hw_ae hI hw_cont hwζ hs0 hk₁ hk₂ hsim

/-! ### Candidate Sharpness Family `w_s(e^{iθ}) = c_s e^{|θ|^s}` -/

/-- Unnormalized Hölder sharpness weight `ξ ↦ exp(|arg ξ|^s)` on `Circle`. -/
def sharpnessUnnormWeight (s : ℝ) (ξ : Circle) : ℝ :=
  Real.exp (|Complex.arg (ξ : ℂ)| ^ s)

/-- Unapplied definitional equality for `sharpnessUnnormWeight`. -/
theorem sharpnessUnnormWeight_def (s : ℝ) :
    sharpnessUnnormWeight s = fun ξ : Circle ↦ Real.exp (|Complex.arg (ξ : ℂ)| ^ s) := by rfl

/-- Evaluation of `sharpnessUnnormWeight` at a point of `Circle`. -/
@[simp, grind =]
theorem sharpnessUnnormWeight_apply (s : ℝ) (ξ : Circle) :
    sharpnessUnnormWeight s ξ = Real.exp (|Complex.arg (ξ : ℂ)| ^ s) := by rfl

/-- Normalizing constant `c_s = (∫_𝕋 exp(|arg ξ|^s) dm(ξ))⁻¹` making `sharpnessCandidateWeight s`
a probability density with respect to `circleLebesgueMeasure`. -/
def sharpnessNormConst (s : ℝ) : ℝ :=
  (∫ ξ : Circle, sharpnessUnnormWeight s ξ ∂circleLebesgueMeasure)⁻¹

/-- Definitional unfolding of `sharpnessNormConst`. -/
theorem sharpnessNormConst_def (s : ℝ) :
    sharpnessNormConst s =
      (∫ ξ : Circle, sharpnessUnnormWeight s ξ ∂circleLebesgueMeasure)⁻¹ := by rfl

/-- Normalized candidate sharpness weight `w_s(ξ) = c_s exp(|arg ξ|^s)` on `Circle`. -/
def sharpnessCandidateWeight (s : ℝ) (ξ : Circle) : ℝ :=
  sharpnessNormConst s * sharpnessUnnormWeight s ξ

/-- Unapplied definitional equality for `sharpnessCandidateWeight`. -/
theorem sharpnessCandidateWeight_def (s : ℝ) :
    sharpnessCandidateWeight s =
      fun ξ : Circle ↦ sharpnessNormConst s * sharpnessUnnormWeight s ξ := by rfl

/-- Evaluation of `sharpnessCandidateWeight` at a point of `Circle`. -/
@[simp, grind =]
theorem sharpnessCandidateWeight_apply (s : ℝ) (ξ : Circle) :
    sharpnessCandidateWeight s ξ = sharpnessNormConst s * sharpnessUnnormWeight s ξ := by rfl

/-- Absolutely continuous Borel measure `w_s dm` on `Circle` associated with
`sharpnessCandidateWeight s`. -/
def sharpnessCandidateMeasure (s : ℝ) : Measure Circle :=
  circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (sharpnessCandidateWeight s ξ))

/-- Definitional unfolding of `sharpnessCandidateMeasure`. -/
theorem sharpnessCandidateMeasure_def (s : ℝ) :
    sharpnessCandidateMeasure s =
      circleLebesgueMeasure.withDensity
        (fun ξ ↦ ENNReal.ofReal (sharpnessCandidateWeight s ξ)) := by rfl

/-- For every `ξ : Circle`, the absolute principal argument `|Complex.arg (ξ : ℂ)|` equals
`Real.arccos (ξ : ℂ).re`, exhibiting global continuity across the branch cut at `-1`. -/
theorem abs_arg_circle_eq_arccos_re (ξ : Circle) :
    |Complex.arg (ξ : ℂ)| = Real.arccos (ξ : ℂ).re := by
  have hcos : Real.cos |Complex.arg (ξ : ℂ)| = (ξ : ℂ).re := by
    rw [Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero ξ), Circle.norm_coe, div_one]
  rw [← hcos]
  exact (Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)).symm

/-- For every `θ ∈ [-π, π]`, `|Complex.arg (Circle.exp θ : ℂ)| = |θ|`, including both endpoints
`θ = -π` and `θ = π`. -/
private lemma abs_arg_circleExp {θ : ℝ} (hθ : θ ∈ Icc (-π) π) :
    |Complex.arg (Circle.exp θ : ℂ)| = |θ| := by
  have habs : |θ| ∈ Icc 0 π := ⟨abs_nonneg θ, abs_le.mpr hθ⟩
  rw [abs_arg_circle_eq_arccos_re]
  have hre : (Circle.exp θ : ℂ).re = Real.cos |θ| := by
    rw [Real.cos_abs, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [hre, Real.arccos_cos habs.1 habs.2]

/-- Angular parameterization formula `w_s(e^{iθ}) = c_s exp(|θ|^s)` valid on the entire closed
interval `θ ∈ [-π, π]`. -/
theorem sharpnessCandidateWeight_circleExp {s θ : ℝ} (hθ : θ ∈ Icc (-π) π) :
    sharpnessCandidateWeight s (Circle.exp θ) = sharpnessNormConst s * Real.exp (|θ| ^ s) := by
  rw [sharpnessCandidateWeight_apply, sharpnessUnnormWeight_apply, abs_arg_circleExp hθ]

/-- Global continuity of `sharpnessUnnormWeight s` on `Circle` for `s > 0`. -/
theorem continuous_sharpnessUnnormWeight {s : ℝ} (hs : 0 < s) :
    Continuous (sharpnessUnnormWeight s) := by
  have heq : sharpnessUnnormWeight s =
      fun ξ : Circle ↦ Real.exp ((Real.arccos (ξ : ℂ).re) ^ s) := by
    ext ξ; simp [abs_arg_circle_eq_arccos_re]
  rw [heq]
  have hre_cont : Continuous (fun ξ : Circle ↦ (ξ : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have harc_cont : Continuous (fun ξ : Circle ↦ Real.arccos (ξ : ℂ).re) :=
    Real.continuous_arccos.comp hre_cont
  exact Real.continuous_exp.comp (harc_cont.rpow_const fun _ ↦ Or.inr hs.le)

/-- Pointwise lower bound `1 ≤ sharpnessUnnormWeight s ξ` on `Circle`. -/
private lemma one_le_sharpnessUnnormWeight (s : ℝ) (ξ : Circle) :
    1 ≤ sharpnessUnnormWeight s ξ := by
  rw [sharpnessUnnormWeight_apply]
  exact Real.one_le_exp (Real.rpow_nonneg (abs_nonneg _) s)

/-- Strict positivity of the normalizing constant `sharpnessNormConst s` for `s > 0`, together
with `1 ≤ ∫ ξ, sharpnessUnnormWeight s ξ ∂circleLebesgueMeasure`. -/
theorem sharpnessNormConst_pos {s : ℝ} (hs : 0 < s) : 0 < sharpnessNormConst s := by
  have hint : Integrable (sharpnessUnnormWeight s) circleLebesgueMeasure :=
    (continuous_sharpnessUnnormWeight hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hge_one : 1 ≤ ∫ ξ : Circle, sharpnessUnnormWeight s ξ ∂circleLebesgueMeasure := by
    have hconst : (∫ _ : Circle, (1 : ℝ) ∂circleLebesgueMeasure) = 1 := by simp
    rw [← hconst]
    exact integral_mono (integrable_const 1) hint (one_le_sharpnessUnnormWeight s)
  rw [sharpnessNormConst_def]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hge_one)

/-- Global continuity of `sharpnessCandidateWeight s` on `Circle` for `s > 0`. -/
theorem continuous_sharpnessCandidateWeight {s : ℝ} (hs : 0 < s) :
    Continuous (sharpnessCandidateWeight s) := by
  rw [sharpnessCandidateWeight_def]
  exact continuous_const.mul (continuous_sharpnessUnnormWeight hs)

/-- Strict positivity of `sharpnessCandidateWeight s` at every point of `Circle` for `s > 0`. -/
theorem sharpnessCandidateWeight_pos {s : ℝ} (hs : 0 < s) (ξ : Circle) :
    0 < sharpnessCandidateWeight s ξ := by
  rw [sharpnessCandidateWeight_apply, sharpnessUnnormWeight_apply]
  exact mul_pos (sharpnessNormConst_pos hs) (Real.exp_pos _)

/-- Unit-mass normalization `∫_𝕋 w_s dm = 1` for `s > 0`. -/
theorem integral_sharpnessCandidateWeight_eq_one {s : ℝ} (hs : 0 < s) :
    (∫ ξ : Circle, sharpnessCandidateWeight s ξ ∂circleLebesgueMeasure) = 1 := by
  have hpos_int : 0 < ∫ ξ : Circle, sharpnessUnnormWeight s ξ ∂circleLebesgueMeasure :=
    inv_pos.mp (sharpnessNormConst_pos hs)
  simp only [sharpnessCandidateWeight_apply, integral_const_mul, sharpnessNormConst_def]
  exact inv_mul_cancel₀ hpos_int.ne'

/-- Almost-everywhere identification of the Radon–Nikodym derivative of
`sharpnessCandidateMeasure s` with `sharpnessCandidateWeight s` for `s > 0`. -/
theorem rnDeriv_sharpnessCandidateMeasure {s : ℝ} (hs : 0 < s) :
    (fun ξ : Circle ↦ ((sharpnessCandidateMeasure s).rnDeriv circleLebesgueMeasure ξ).toReal)
      =ᵐ[circleLebesgueMeasure] sharpnessCandidateWeight s := by
  rw [sharpnessCandidateMeasure_def]
  have hmeas : Measurable (sharpnessCandidateWeight s) :=
    (continuous_sharpnessCandidateWeight hs).measurable
  filter_upwards [Measure.rnDeriv_withDensity circleLebesgueMeasure hmeas.ennreal_ofReal]
    with ξ hξ
  rw [hξ, ENNReal.toReal_ofReal (sharpnessCandidateWeight_pos hs ξ).le]

/-- For every `s > 0`, `sharpnessCandidateMeasure s` is a probability measure on `Circle`. -/
theorem isProbabilityMeasure_sharpnessCandidateMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (sharpnessCandidateMeasure s) := by
  have hcont := continuous_sharpnessCandidateWeight hs
  have hint : Integrable (sharpnessCandidateWeight s) circleLebesgueMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [sharpnessCandidateMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ξ ↦ (sharpnessCandidateWeight_pos hs ξ).le),
    integral_sharpnessCandidateWeight_eq_one hs, ENNReal.ofReal_one]

/-- For every `s > 0`, `sharpnessCandidateMeasure s` belongs to the Szegő class
`IsSzegoMeasure`. -/
theorem isSzegoMeasure_sharpnessCandidateMeasure {s : ℝ} (hs : 0 < s) :
    IsSzegoMeasure (sharpnessCandidateMeasure s) := by
  have hrn := rnDeriv_sharpnessCandidateMeasure hs
  have hlog_cont : Continuous (fun ξ : Circle ↦ Real.log (sharpnessCandidateWeight s ξ)) :=
    (continuous_sharpnessCandidateWeight hs).log fun ξ ↦ (sharpnessCandidateWeight_pos hs ξ).ne'
  have hlog_int : Integrable (fun ξ : Circle ↦ Real.log (sharpnessCandidateWeight s ξ))
      circleLebesgueMeasure :=
    hlog_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [isSzegoMeasure_iff]
  refine ⟨hrn.mono fun ξ hξ ↦ ?_,
    hlog_int.congr (hrn.symm.mono fun ξ hξ ↦ congrArg Real.log hξ)⟩
  dsimp only at hξ; rw [hξ]; exact sharpnessCandidateWeight_pos hs ξ

/-! ### Explicit Hölder Bounds at `1` and Radial / Discrete Entropy Asymptotics -/

/-- Elementary upper bound `exp x - 1 ≤ x * exp x` valid for all `x : ℝ`. -/
private lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- Chord-arc comparison on `Circle`: for every `ξ : Circle`,
`‖(ξ : ℂ) - 1‖ ≤ |Complex.arg (ξ : ℂ)|` and `|Complex.arg (ξ : ℂ)| ≤ (π / 2) * ‖(ξ : ℂ) - 1‖`. -/
private lemma norm_sub_one_and_abs_arg_bounds (ξ : Circle) :
    ‖(ξ : ℂ) - 1‖ ≤ |Complex.arg (ξ : ℂ)| ∧
      |Complex.arg (ξ : ℂ)| ≤ (π / 2) * ‖(ξ : ℂ) - 1‖ := by
  let φ : ℝ := Complex.arg (ξ : ℂ)
  have hξ_exp : (ξ : ℂ) = (Circle.exp φ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (ξ : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [Circle.coe_exp]; exact h.symm
  have hnorm_sin : ‖(ξ : ℂ) - 1‖ = 2 * Real.sin (|φ| / 2) := by
    rw [hξ_exp, Complex.norm_circleExp_sub_one]
    have habs_div : |φ| / 2 = |φ / 2| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hhalf_le : |φ / 2| ≤ π / 2 := by
      rw [← habs_div]; exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) two_pos.le
    rw [habs_div, ← Real.abs_sin_eq_sin_abs_of_abs_le_pi
      (hhalf_le.trans (by linarith [Real.pi_pos]))]
  have hhalf_nn : 0 ≤ |φ| / 2 := div_nonneg (abs_nonneg φ) two_pos.le
  have hhalf_le : |φ| / 2 ≤ π / 2 :=
    div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) two_pos.le
  constructor
  · rw [hnorm_sin]; linarith [Real.sin_le hhalf_nn]
  · have hjordan : 2 / π * (|φ| / 2) ≤ Real.sin (|φ| / 2) := Real.mul_le_sin hhalf_nn hhalf_le
    have hmul : |φ| ≤ π * Real.sin (|φ| / 2) := by
      have hπ := Real.pi_pos
      have h' := mul_le_mul_of_nonneg_left hjordan hπ.le
      have lhs_eq : π * (2 / π * (|φ| / 2)) = |φ| := by field_simp [hπ.ne']
      linarith
    rw [hnorm_sin]; linarith

/-- Evaluation of `sharpnessCandidateWeight s` at `1 : Circle` for `s > 0`. -/
private lemma sharpnessCandidateWeight_one {s : ℝ} (hs : 0 < s) :
    sharpnessCandidateWeight s 1 = sharpnessNormConst s := by
  simp [Complex.arg_one, Real.zero_rpow hs.ne']

/-- Global explicit two-sided `s`-Hölder bounds around `1 : Circle` for
`sharpnessCandidateWeight s` (`s > 0`), valid at every `ξ : Circle`. -/
theorem sharpnessCandidateWeight_sub_one_bounds {s : ℝ} (hs : 0 < s) (ξ : Circle) :
    sharpnessNormConst s * ‖(ξ : ℂ) - 1‖ ^ s ≤
      |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| ∧
    |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| ≤
      (sharpnessNormConst s * Real.exp (π ^ s) * (π / 2) ^ s) * ‖(ξ : ℂ) - 1‖ ^ s := by
  let θ : ℝ := |Complex.arg (ξ : ℂ)|
  have hθ_nn : 0 ≤ θ := abs_nonneg _
  have hθ_le : θ ≤ π := Complex.abs_arg_le_pi _
  have hc_pos : 0 < sharpnessNormConst s := sharpnessNormConst_pos hs
  have hdiff : |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| =
      sharpnessNormConst s * (Real.exp (θ ^ s) - 1) := by
    rw [sharpnessCandidateWeight_one hs, sharpnessCandidateWeight_apply,
      sharpnessUnnormWeight_apply]
    have hsub : sharpnessNormConst s * Real.exp (θ ^ s) - sharpnessNormConst s =
        sharpnessNormConst s * (Real.exp (θ ^ s) - 1) := by ring
    rw [hsub, abs_of_nonneg (mul_nonneg hc_pos.le
      (sub_nonneg.mpr (Real.one_le_exp (Real.rpow_nonneg hθ_nn s))))]
  obtain ⟨hchord_le, harg_le⟩ := norm_sub_one_and_abs_arg_bounds ξ
  rw [hdiff]; constructor
  · have h1 : ‖(ξ : ℂ) - 1‖ ^ s ≤ θ ^ s := Real.rpow_le_rpow (norm_nonneg _) hchord_le hs.le
    have h2 : θ ^ s ≤ Real.exp (θ ^ s) - 1 := by linarith [Real.add_one_le_exp (θ ^ s)]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hc_pos.le
  · have hexp_le : Real.exp (θ ^ s) ≤ Real.exp (π ^ s) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow hθ_nn hθ_le hs.le)
    have h1 : Real.exp (θ ^ s) - 1 ≤ Real.exp (π ^ s) * θ ^ s := by
      calc
        Real.exp (θ ^ s) - 1 ≤ θ ^ s * Real.exp (θ ^ s) := exp_sub_one_le_mul_exp (θ ^ s)
        _ ≤ θ ^ s * Real.exp (π ^ s) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hθ_nn s)
        _ = Real.exp (π ^ s) * θ ^ s := mul_comm _ _
    have h2 : θ ^ s ≤ (π / 2) ^ s * ‖(ξ : ℂ) - 1‖ ^ s := by
      calc
        θ ^ s ≤ ((π / 2) * ‖(ξ : ℂ) - 1‖) ^ s := Real.rpow_le_rpow hθ_nn harg_le hs.le
        _ = (π / 2) ^ s * ‖(ξ : ℂ) - 1‖ ^ s := Real.mul_rpow (by positivity) (norm_nonneg _)
    calc
      sharpnessNormConst s * (Real.exp (θ ^ s) - 1) ≤
          sharpnessNormConst s * (Real.exp (π ^ s) * ((π / 2) ^ s * ‖(ξ : ℂ) - 1‖ ^ s)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)))
          hc_pos.le
      _ = (sharpnessNormConst s * Real.exp (π ^ s) * (π / 2) ^ s) * ‖(ξ : ℂ) - 1‖ ^ s := by ring

/-- Two-sided `s`-Hölder regularity of `sharpnessCandidateWeight s` at `1 : Circle` on
`Metric.closedBall (1 : Circle) 1` for every `s > 0`. -/
theorem sharpnessCandidateWeight_holder_at_one {s : ℝ} (hs : 0 < s) :
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ ∀ ξ ∈ Metric.closedBall (1 : Circle) 1,
      k₁ * ‖(ξ : ℂ) - 1‖ ^ s ≤
        |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| ∧
      |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| ≤
        k₂ * ‖(ξ : ℂ) - 1‖ ^ s := by
  have hc_pos : 0 < sharpnessNormConst s := sharpnessNormConst_pos hs
  refine ⟨sharpnessNormConst s, sharpnessNormConst s * Real.exp (π ^ s) * (π / 2) ^ s,
    hc_pos, mul_pos (mul_pos hc_pos (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) s),
    fun ξ _ ↦ sharpnessCandidateWeight_sub_one_bounds hs ξ⟩

/-- Two-sided radial asymptotics of Szegő relative entropy for `sharpnessCandidateMeasure s` along
the positive real radius `ρ → 1⁻` for every `s > 0`. -/
theorem szegoEntropy_sharpnessCandidateMeasure_asymp {s : ℝ} (hs : 0 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ico ρ₀ 1,
      c₁ * holderEntropyRate s ρ ≤ szegoEntropy (sharpnessCandidateMeasure s) (ρ : ℂ) ∧
      szegoEntropy (sharpnessCandidateMeasure s) (ρ : ℂ) ≤ c₂ * holderEntropyRate s ρ := by
  let _ : IsProbabilityMeasure (sharpnessCandidateMeasure s) :=
    isProbabilityMeasure_sharpnessCandidateMeasure hs
  have hac : sharpnessCandidateMeasure s ≪ circleLebesgueMeasure := by
    rw [sharpnessCandidateMeasure_def]; exact withDensity_absolutelyContinuous _ _
  obtain ⟨k₁, k₂, hk₁, hk₂, hholder⟩ := sharpnessCandidateWeight_holder_at_one hs
  have hsim : ∀ ξ ∈ Metric.closedBall (1 : Circle) 1,
      k₁ * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ s ≤
        |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| ∧
      |sharpnessCandidateWeight s ξ - sharpnessCandidateWeight s 1| ≤
        k₂ * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ s := by
    simpa only [Circle.coe_one] using hholder
  obtain ⟨c₁, c₂, hc₁, hc₂, ρ₀, hρ₀, hbounds⟩ :=
    szegoEntropy_radial_asymp_of_ac_holder (isSzegoMeasure_sharpnessCandidateMeasure hs) hac
      (rnDeriv_sharpnessCandidateMeasure hs).symm (Metric.closedBall_mem_nhds 1 zero_lt_one)
      (continuous_sharpnessCandidateWeight hs).continuousOn (sharpnessCandidateWeight_pos hs 1)
      hs hk₁ hk₂ hsim
  refine ⟨c₁, c₂, hc₁, hc₂, ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
  simpa only [Circle.coe_one, mul_one] using hbounds ρ hρ

/-- Helper converting radial bounds on `[ρ₀, 1)` into discrete bounds at `1 - 1 / n` for `n ≥ N₀`,
with `N₀ ≥ 2`. -/
private lemma nat_inv_mem_Ico_of_Ioo {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → (1 - (n : ℝ)⁻¹) ∈ Ico ρ₀ 1 ∧
      ((1 - (n : ℝ)⁻¹ : ℝ) : ℂ) = 1 - 1 / (n : ℂ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - ρ₀))
  refine ⟨max m 2, le_max_right m 2, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right m 2).trans hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left m 2).trans hn
  have hinv_lt : (n : ℝ)⁻¹ < 1 - ρ₀ := by
    rw [inv_lt_comm₀ hn_pos (sub_pos.mpr hρ₀.2), ← one_div]; exact hm.trans_le hm_le
  refine ⟨⟨by linarith, sub_lt_self 1 (inv_pos.mpr hn_pos)⟩, ?_⟩
  push_cast; rw [one_div]

/-- Discrete radial asymptotics of `szegoEntropy (sharpnessCandidateMeasure s) (1 - 1/n)` at rate
`n ^ (-(2 * s))` in the subcritical regime `0 < s < 1 / 2`. -/
theorem szegoEntropy_sharpnessCandidateMeasure_nat_asymp_of_lt_half {s : ℝ}
    (hs0 : 0 < s) (hs : s < 1 / 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ * (n : ℝ) ^ (-(2 * s)) ≤
        szegoEntropy (sharpnessCandidateMeasure s) (1 - 1 / (n : ℂ)) ∧
      szegoEntropy (sharpnessCandidateMeasure s) (1 - 1 / (n : ℂ)) ≤
        c₂ * (n : ℝ) ^ (-(2 * s)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, ρ₀, hρ₀, hbounds⟩ := szegoEntropy_sharpnessCandidateMeasure_asymp hs0
  obtain ⟨N₀, _, hN₀⟩ := nat_inv_mem_Ico_of_Ioo hρ₀
  refine ⟨c₁, c₂, hc₁, hc₂, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hmem, hcoe⟩ := hN₀ n hn
  have hrate : holderEntropyRate s (1 - (n : ℝ)⁻¹) = (n : ℝ) ^ (-(2 * s)) := by
    rw [holderEntropyRate_of_lt_half hs, sub_sub_cancel, Real.inv_rpow (Nat.cast_nonneg n),
      Real.rpow_neg (Nat.cast_nonneg n)]
  have hb := hbounds (1 - (n : ℝ)⁻¹) hmem; rwa [hrate, hcoe] at hb

/-- Discrete radial asymptotics
`szegoEntropy (sharpnessCandidateMeasure (1 / 2)) (1 - 1/n) asymp n⁻¹ * log n` in the critical
regime `s = 1 / 2`. -/
theorem szegoEntropy_sharpnessCandidateMeasure_nat_asymp_half :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) ≤
        szegoEntropy (sharpnessCandidateMeasure (1 / 2)) (1 - 1 / (n : ℂ)) ∧
      szegoEntropy (sharpnessCandidateMeasure (1 / 2)) (1 - 1 / (n : ℂ)) ≤
        c₂ * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, ρ₀, hρ₀, hbounds⟩ :=
    szegoEntropy_sharpnessCandidateMeasure_asymp (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := nat_inv_mem_Ico_of_Ioo hρ₀
  refine ⟨c₁, c₂, hc₁, hc₂, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hmem, hcoe⟩ := hN₀ n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀_ge.trans hn
  have hrate : holderEntropyRate (1 / 2) (1 - (n : ℝ)⁻¹) = (n : ℝ)⁻¹ * Real.log (n : ℝ) := by
    rw [holderEntropyRate_half, sub_sub_cancel, Real.log_inv, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hb := hbounds (1 - (n : ℝ)⁻¹) hmem; rwa [hrate, hcoe] at hb

/-- Discrete radial asymptotics `szegoEntropy (sharpnessCandidateMeasure s) (1 - 1/n) asymp n⁻¹`
in the supercritical regime `1 / 2 < s`. -/
theorem szegoEntropy_sharpnessCandidateMeasure_nat_asymp_of_half_lt {s : ℝ} (hs : 1 / 2 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ * (n : ℝ)⁻¹ ≤
        szegoEntropy (sharpnessCandidateMeasure s) (1 - 1 / (n : ℂ)) ∧
      szegoEntropy (sharpnessCandidateMeasure s) (1 - 1 / (n : ℂ)) ≤
        c₂ * (n : ℝ)⁻¹ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, ρ₀, hρ₀, hbounds⟩ :=
    szegoEntropy_sharpnessCandidateMeasure_asymp (by linarith : 0 < s)
  obtain ⟨N₀, _, hN₀⟩ := nat_inv_mem_Ico_of_Ioo hρ₀
  refine ⟨c₁, c₂, hc₁, hc₂, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hmem, hcoe⟩ := hN₀ n hn
  have hrate : holderEntropyRate s (1 - (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    rw [holderEntropyRate_of_half_lt hs, sub_sub_cancel]
  have hb := hbounds (1 - (n : ℝ)⁻¹) hmem; rwa [hrate, hcoe] at hb

end Papers.arxiv_2306_13722

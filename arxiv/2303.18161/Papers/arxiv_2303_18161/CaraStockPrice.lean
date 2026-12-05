module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18161.CaraSensitivity

/-!
# Equilibrium Stock Drift, Stock-Price Ordering, and CARA Sensitivity Witnesses

Formalizes the equilibrium stock-price comparative statics and concrete glued-Wiener benchmark
witnesses in Section 3.2 (`\label{subsec:alpha}`, `\label{fig:pi_CARA}`) of `arXiv:2303.18161v2`:

1. **Equilibrium drift and stock-price ordering**: repaired equilibrium drift identity
   `caraEquilibriumDrift_eq`, excess-drift identity `caraEquilibriumDrift_sub_drift`, drift
   comparison with `M.drift`, piecewise strict monotonicity on `(-∞, α₀)` and `(α₀, α_max)`, and
   the four-point stock-price ordering `S_t*(α₃) < S_t*(α₁) < S_t*(0) < S_t*(α₂)` for `α₁ < 0`,
   `α₂ ∈ (0, α₀)`, `α₃ ∈ (α₀, α_max)`.
2. **Benchmark Figure 1 localization and errata witnesses**: localization of `caraCriticalAlpha`
   on `figure1Params` (`δ₁ ∈ {1, 4}`), joint non-vacuity witness
   `exists_nontrivial_caraSensitivity_witness`, excess-drift counterexample
   `caraEquilibriumDrift_ne_printed_excess`, and single-agent boundary witness
   `gluedWiener_cara_oneAgent_hatS_le_one`.

## Main declarations

* `Papers.«arxiv-2303.18161».caraEquilibriumDrift_eq`,
  `Papers.«arxiv-2303.18161».caraEquilibriumDrift_sub_drift`
* `Papers.«arxiv-2303.18161».caraEquilibriumDrift_gt_drift_iff`
* `Papers.«arxiv-2303.18161».caraEquilibriumDrift_lt_drift_iff`
* `Papers.«arxiv-2303.18161».caraEquilibriumDrift_strictMonoOn_Iio`
* `Papers.«arxiv-2303.18161».caraEquilibriumDrift_strictMonoOn_Ioo`
* `Papers.«arxiv-2303.18161».stockPrice_caraOptimal_eq`
* `Papers.«arxiv-2303.18161».stockPrice_caraOptimal_strictMonoOn_Iio`
* `Papers.«arxiv-2303.18161».stockPrice_caraOptimal_strictMonoOn_Ioo`
* `Papers.«arxiv-2303.18161».stockPrice_caraOptimal_ordering`
* `Papers.«arxiv-2303.18161».figure1Params_caraCriticalAlpha_mem_Ioo_four`
* `Papers.«arxiv-2303.18161».figure1Params_caraCriticalAlpha_mem_Ioo_one`
* `Papers.«arxiv-2303.18161».exists_nontrivial_caraSensitivity_witness`
* `Papers.«arxiv-2303.18161».caraEquilibriumDrift_ne_printed_excess`
* `Papers.«arxiv-2303.18161».gluedWiener_cara_oneAgent_hatS_le_one`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 3.2
  (`\label{subsec:alpha}`, lines 408–437) and Figure 1 (`\label{fig:pi_CARA}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 4. Equilibrium Drift Comparison and Stock Price Ordering -/

section DriftAndStockPriceOrdering

private lemma sum_caraOptimalStrategy_eq {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0)
    (hs : caraHatS M.numAgents M.volatility Prm M.impact ≠ 1) :
    ∑ j : Fin M.numAgents, caraOptimalStrategy M Prm j =
      caraASum M Prm M.impact / (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
  have hterm : ∀ j : Fin M.numAgents, caraOptimalStrategy M Prm j =
      (caraA M Prm M.impact j * (1 - caraHatTheta Prm) +
        (Prm.concernWeight j / ((M.numAgents : ℝ) + Prm.concernWeight j)) *
          caraASum M Prm M.impact) /
        (1 - caraHatS M.numAgents M.volatility Prm M.impact) :=
    fun j ↦ caraOptimalStrategy_eq_div M Prm j hden hs
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← caraASum_def, ← caraHatTheta_def]
  ring

private lemma impact_div_numAgents_mul_caraASum {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (α : ℝ) :
    (α / M.numAgents) * caraASum M Prm α =
      M.drift * (caraHatS M.numAgents M.volatility Prm α - caraHatTheta Prm) := by
  rw [caraASum_def, caraHatS_def, add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [caraA_def]
  have hn : (M.numAgents : ℝ) ≠ 0 := M.numAgents_coe_ne_zero
  field_simp [hn]

/-- Exact closed-form equilibrium stock drift
`caraEquilibriumDrift M Prm = M.drift * (1 - caraHatTheta Prm) / (1 - caraHatS ...)`. -/
theorem caraEquilibriumDrift_eq {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0)
    (hcond : caraEquilibriumExistsCond M Prm) :
    caraEquilibriumDrift M Prm =
      M.drift * (1 - caraHatTheta Prm) / (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
  have hs : caraHatS M.numAgents M.volatility Prm M.impact ≠ 1 :=
    (caraEquilibriumExistsCond_iff_hatS_ne_one M Prm).mp hcond
  have h1ms : 1 - caraHatS M.numAgents M.volatility Prm M.impact ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [caraEquilibriumDrift_def, sum_caraOptimalStrategy_eq M Prm hden hs]
  have hmid :
      M.impact * (caraASum M Prm M.impact / (1 - caraHatS M.numAgents M.volatility Prm M.impact) /
          M.numAgents) =
        ((M.impact / M.numAgents) * caraASum M Prm M.impact) /
          (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
    ring
  rw [hmid, impact_div_numAgents_mul_caraASum M Prm M.impact]
  field_simp [h1ms]
  ring

/-- Excess equilibrium drift `caraEquilibriumDrift M Prm - M.drift` over the baseline drift. -/
theorem caraEquilibriumDrift_sub_drift {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0)
    (hcond : caraEquilibriumExistsCond M Prm) :
    caraEquilibriumDrift M Prm - M.drift =
      M.drift * (caraHatS M.numAgents M.volatility Prm M.impact - caraHatTheta Prm) /
        (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
  have hs : caraHatS M.numAgents M.volatility Prm M.impact ≠ 1 :=
    (caraEquilibriumExistsCond_iff_hatS_ne_one M Prm).mp hcond
  have h1ms : 1 - caraHatS M.numAgents M.volatility Prm M.impact ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [caraEquilibriumDrift_eq M Prm hden hcond]
  field_simp [h1ms]
  ring

/-- Equilibrium drift at `M.impact = 0` equals the baseline drift `M.drift`. -/
@[simp]
theorem caraEquilibriumDrift_zero {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) :
    caraEquilibriumDrift { M with impact := 0 } Prm = M.drift := by
  rw [caraEquilibriumDrift_def]
  simp

private lemma caraHatS_sub_theta_pos_iff {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    0 < caraHatS n σ Prm α - caraHatTheta Prm ↔ 0 < α := by
  rw [sub_pos, ← caraHatS_zero n σ Prm]
  exact (caraHatS_strictMonoOn n hn hσ Prm).lt_iff_lt (caraAlphaMax_pos n hn hσ Prm).le hα

private lemma caraHatS_sub_theta_neg_iff {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) {α : ℝ} (hα : α ≤ caraAlphaMax n hn σ Prm) :
    caraHatS n σ Prm α - caraHatTheta Prm < 0 ↔ α < 0 := by
  rw [sub_neg, ← caraHatS_zero n σ Prm]
  exact (caraHatS_strictMonoOn n hn hσ Prm).lt_iff_lt hα (caraAlphaMax_pos n hn hσ Prm).le

/-- Under `2 ≤ M.numAgents`, `M.impact < α_max`, and `M.impact ≠ α₀`, the equilibrium drift
exceeds `M.drift` if and only if `M.impact ∈ (0, α₀)`. -/
theorem caraEquilibriumDrift_gt_drift_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : M.impact ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm) :
    M.drift < caraEquilibriumDrift M Prm ↔
      M.impact ∈
        Set.Ioo 0 (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm) := by
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα.le j).ne'
  have hcond := (caraEquilibriumExistsCond_iff_ne_criticalAlpha M hn Prm hα).mpr hne
  rw [← sub_pos, caraEquilibriumDrift_sub_drift M Prm hden hcond, mul_div_assoc,
    mul_pos_iff_of_pos_left M.drift_pos, div_pos_iff]
  have hs_pos := caraHatS_sub_theta_pos_iff M.numAgents_pos M.volatility_ne_zero Prm hα.le
  have hs_neg := caraHatS_sub_theta_neg_iff M.numAgents_pos M.volatility_ne_zero Prm hα.le
  have h1_pos := caraHatS_lt_one_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le
  have h1_neg := one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le
  have hα0 := caraCriticalAlpha_pos M.numAgents hn M.volatility M.volatility_ne_zero Prm
  constructor
  · rintro (⟨hp1, hp2⟩ | ⟨hn1, hn2⟩)
    · exact ⟨hs_pos.mp hp1, h1_pos.mp (sub_pos.mp hp2)⟩
    · have h1 := hs_neg.mp hn1
      have h2 := h1_neg.mp (sub_neg.mp hn2)
      linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨hs_pos.mpr h1, sub_pos.mpr (h1_pos.mpr h2)⟩

/-- Under `2 ≤ M.numAgents`, `M.impact < α_max`, and `M.impact ≠ α₀`, the equilibrium drift is
strictly smaller than `M.drift` if and only if `M.impact < 0` or `α₀ < M.impact`. -/
theorem caraEquilibriumDrift_lt_drift_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : M.impact ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm) :
    caraEquilibriumDrift M Prm < M.drift ↔
      M.impact < 0 ∨
        caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm < M.impact := by
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα.le j).ne'
  have hcond := (caraEquilibriumExistsCond_iff_ne_criticalAlpha M hn Prm hα).mpr hne
  rw [← sub_neg, caraEquilibriumDrift_sub_drift M Prm hden hcond, mul_div_assoc, mul_neg_iff]
  have hs_pos := caraHatS_sub_theta_pos_iff M.numAgents_pos M.volatility_ne_zero Prm hα.le
  have hs_neg := caraHatS_sub_theta_neg_iff M.numAgents_pos M.volatility_ne_zero Prm hα.le
  have h1_pos := caraHatS_lt_one_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le
  have h1_neg := one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le
  have hα0 := caraCriticalAlpha_pos M.numAgents hn M.volatility M.volatility_ne_zero Prm
  constructor
  · rintro (⟨_, hdiv_neg⟩ | ⟨hμ_neg, _⟩)
    · rcases div_neg_iff.mp hdiv_neg with ⟨_, hn2⟩ | ⟨hn1, _⟩
      · exact Or.inr (h1_neg.mp (sub_neg.mp hn2))
      · exact Or.inl (hs_neg.mp hn1)
    · linarith [M.drift_pos]
  · intro h
    refine Or.inl ⟨M.drift_pos, div_neg_iff.mpr ?_⟩
    rcases h with hlt0 | hgtα0
    · exact Or.inr ⟨hs_neg.mpr hlt0, sub_pos.mpr (h1_pos.mpr (lt_trans hlt0 hα0))⟩
    · exact Or.inl ⟨hs_pos.mpr (lt_trans hα0 hgtα0), sub_neg.mpr (h1_neg.mpr hgtα0)⟩

private lemma caraEquilibriumDrift_eq_of_ne {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    {α : ℝ} (hα : α < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hne : α ≠ caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm) :
    caraEquilibriumDrift { M with impact := α } Prm =
      M.drift * (1 - caraHatTheta Prm) / (1 - caraHatS M.numAgents M.volatility Prm α) := by
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * α ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα.le j).ne'
  have hcond := (caraEquilibriumExistsCond_iff_ne_criticalAlpha
    { M with impact := α } hn Prm hα).mpr hne
  exact caraEquilibriumDrift_eq { M with impact := α } Prm hden hcond

private lemma caraEquilibriumDrift_neg_of_gt_criticalAlpha {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hα : M.impact ≤ caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)
    (hgt : caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm < M.impact) :
    caraEquilibriumDrift M Prm < 0 := by
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα j).ne'
  have hs_gt :=
    (one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα).mpr hgt
  have hcond := (caraEquilibriumExistsCond_iff_hatS_ne_one M Prm).mpr hs_gt.ne'
  rw [caraEquilibriumDrift_eq M Prm hden hcond]
  exact div_neg_of_pos_of_neg
    (mul_pos M.drift_pos (sub_pos.mpr (caraHatTheta_lt_one M.numAgents_pos Prm)))
    (sub_neg.mpr hs_gt)

private lemma caraEquilibriumDrift_pos_of_lt_criticalAlpha {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents)
    (hlt : M.impact < caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm) :
    0 < caraEquilibriumDrift M Prm := by
  have hα0 := caraCriticalAlpha_lt_alphaMax M.numAgents hn M.volatility M.volatility_ne_zero Prm
  have hα := lt_trans hlt hα0
  have hden : ∀ j, (M.numAgents : ℝ) * M.volatility ^ 2 - Prm.riskTolerance j * M.impact ≠ 0 :=
    fun j ↦ (sub_riskTolerance_mul_pos M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
      hα.le j).ne'
  have hs_lt :=
    (caraHatS_lt_one_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.le).mpr hlt
  have hcond := (caraEquilibriumExistsCond_iff_hatS_ne_one M Prm).mpr hs_lt.ne
  rw [caraEquilibriumDrift_eq M Prm hden hcond]
  exact div_pos (mul_pos M.drift_pos (sub_pos.mpr (caraHatTheta_lt_one M.numAgents_pos Prm)))
    (sub_pos.mpr hs_lt)

/-- For `2 ≤ M.numAgents`, `α ↦ caraEquilibriumDrift { M with impact := α } Prm` is strictly
increasing on `(-∞, α₀)`. -/
theorem caraEquilibriumDrift_strictMonoOn_Iio {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents) :
    StrictMonoOn (fun α ↦ caraEquilibriumDrift { M with impact := α } Prm)
      (Set.Iio (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)) := by
  intro α hα β hβ hlt
  dsimp only
  have hα0 := caraCriticalAlpha_lt_alphaMax M.numAgents hn M.volatility M.volatility_ne_zero Prm
  rw [caraEquilibriumDrift_eq_of_ne M hn Prm (lt_trans hα hα0) hα.ne,
    caraEquilibriumDrift_eq_of_ne M hn Prm (lt_trans hβ hα0) hβ.ne]
  have hnum := mul_pos M.drift_pos (sub_pos.mpr (caraHatTheta_lt_one M.numAgents_pos Prm))
  have hs_lt := caraHatS_strictMonoOn M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
    (lt_trans hα hα0).le (lt_trans hβ hα0).le hlt
  have h1mβ : 0 < 1 - caraHatS M.numAgents M.volatility Prm β := sub_pos.mpr
    ((caraHatS_lt_one_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm
      (lt_trans hβ hα0).le).mpr hβ)
  exact div_lt_div_of_pos_left hnum h1mβ (by linarith)

/-- For `2 ≤ M.numAgents`, `α ↦ caraEquilibriumDrift { M with impact := α } Prm` is strictly
increasing on `(α₀, α_max)`. -/
theorem caraEquilibriumDrift_strictMonoOn_Ioo {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents) :
    StrictMonoOn (fun α ↦ caraEquilibriumDrift { M with impact := α } Prm)
      (Set.Ioo (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
        (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)) := by
  intro α hα β hβ hlt
  dsimp only
  rw [caraEquilibriumDrift_eq_of_ne M hn Prm hα.2 hα.1.ne',
    caraEquilibriumDrift_eq_of_ne M hn Prm hβ.2 hβ.1.ne']
  have hnum := mul_pos M.drift_pos (sub_pos.mpr (caraHatTheta_lt_one M.numAgents_pos Prm))
  have hs_lt := caraHatS_strictMonoOn M.numAgents M.numAgents_pos M.volatility_ne_zero Prm
    hα.2.le hβ.2.le hlt
  have h1mα : 1 - caraHatS M.numAgents M.volatility Prm α < 0 := sub_neg.mpr
    ((one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hα.2.le).mpr hα.1)
  have h1mβ : 1 - caraHatS M.numAgents M.volatility Prm β < 0 := sub_neg.mpr
    ((one_lt_caraHatS_iff M.numAgents hn M.volatility M.volatility_ne_zero Prm hβ.2.le).mpr hβ.1)
  have hinv_lt : (1 - caraHatS M.numAgents M.volatility Prm α)⁻¹ <
      (1 - caraHatS M.numAgents M.volatility Prm β)⁻¹ := by
    rw [← neg_lt_neg_iff, ← inv_neg, ← inv_neg]
    exact (inv_lt_inv₀ (neg_pos.mpr h1mβ) (neg_pos.mpr h1mα)).mpr (by linarith)
  simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv_lt hnum

/-- Exact closed-form evaluation of the equilibrium stock price under `caraOptimalProfile`. -/
theorem stockPrice_caraOptimal_eq {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (t : ℝ≥0) (ω : Ω) :
    stockPrice M (caraOptimalProfile M Prm) t ω =
      Real.exp ((t : ℝ) * caraEquilibriumDrift M Prm) *
        M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω := by
  rw [stockPrice_apply]
  congr 2
  have hint :
      (fun s : ℝ≥0 ↦ M.drift + M.impact * meanStrategy (caraOptimalProfile M Prm) s ω) =
        fun _ ↦ caraEquilibriumDrift M Prm := by
    ext s
    rw [meanStrategy_apply, caraEquilibriumDrift_def]
    simp only [caraOptimalProfile_apply]
  rw [hint, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal]

private lemma stockPrice_caraOptimal_lt_iff {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {α β : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (ω : Ω) :
    stockPrice { M with impact := α } (caraOptimalProfile { M with impact := α } Prm) t ω <
        stockPrice { M with impact := β } (caraOptimalProfile { M with impact := β } Prm) t ω ↔
      caraEquilibriumDrift { M with impact := α } Prm <
        caraEquilibriumDrift { M with impact := β } Prm := by
  rw [stockPrice_caraOptimal_eq, stockPrice_caraOptimal_eq]
  have hstoch : 0 < M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω :=
    M.isFilteredPreBrownian.stochasticExp_pos _ t ω
  change Real.exp ((t : ℝ) * caraEquilibriumDrift { M with impact := α } Prm) *
        M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω <
      Real.exp ((t : ℝ) * caraEquilibriumDrift { M with impact := β } Prm) *
        M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω ↔ _
  rw [mul_lt_mul_iff_left₀ hstoch, Real.exp_lt_exp, mul_lt_mul_iff_right₀ (NNReal.coe_pos.mpr ht)]

/-- For `2 ≤ M.numAgents` and `0 < t`, the equilibrium stock price is strictly increasing in `α`
on `(-∞, α₀)`. -/
theorem stockPrice_caraOptimal_strictMonoOn_Iio {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    StrictMonoOn
      (fun α ↦ stockPrice { M with impact := α }
        (caraOptimalProfile { M with impact := α } Prm) t ω)
      (Set.Iio (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)) :=
  fun _ hα _ hβ hlt ↦ (stockPrice_caraOptimal_lt_iff M Prm ht ω).mpr
    (caraEquilibriumDrift_strictMonoOn_Iio M hn Prm hα hβ hlt)

/-- For `2 ≤ M.numAgents` and `0 < t`, the equilibrium stock price is strictly increasing in `α`
on `(α₀, α_max)`. -/
theorem stockPrice_caraOptimal_strictMonoOn_Ioo {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (hn : 2 ≤ M.numAgents)
    (Prm : RelativeInvestorParams M.numAgents) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    StrictMonoOn
      (fun α ↦ stockPrice { M with impact := α }
        (caraOptimalProfile { M with impact := α } Prm) t ω)
      (Set.Ioo (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
        (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm)) :=
  fun _ hα _ hβ hlt ↦ (stockPrice_caraOptimal_lt_iff M Prm ht ω).mpr
    (caraEquilibriumDrift_strictMonoOn_Ioo M hn Prm hα hβ hlt)

/-- Four-point equilibrium stock-price ordering: for `2 ≤ M.numAgents`, `α₁ < 0`,
`α₂ ∈ (0, α₀)`, `α₃ ∈ (α₀, α_max)`, `0 < t`, and every `ω : Ω`,
`S_t*(α₃) < S_t*(α₁) < S_t*(0) < S_t*(α₂)`. -/
theorem stockPrice_caraOptimal_ordering {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (hn : 2 ≤ M.numAgents) (Prm : RelativeInvestorParams M.numAgents) {α₁ α₂ α₃ : ℝ}
    (hα₁ : α₁ < 0)
    (hα₂ : α₂ ∈ Set.Ioo 0 (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm))
    (hα₃ : α₃ ∈ Set.Ioo (caraCriticalAlpha M.numAgents hn M.volatility M.volatility_ne_zero Prm)
      (caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm))
    {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    stockPrice { M with impact := α₃ } (caraOptimalProfile { M with impact := α₃ } Prm) t ω <
        stockPrice { M with impact := α₁ } (caraOptimalProfile { M with impact := α₁ } Prm) t ω ∧
      stockPrice { M with impact := α₁ } (caraOptimalProfile { M with impact := α₁ } Prm) t ω <
        stockPrice { M with impact := 0 } (caraOptimalProfile { M with impact := 0 } Prm) t ω ∧
      stockPrice { M with impact := 0 } (caraOptimalProfile { M with impact := 0 } Prm) t ω <
        stockPrice { M with impact := α₂ }
          (caraOptimalProfile { M with impact := α₂ } Prm) t ω := by
  have hα0_pos := caraCriticalAlpha_pos M.numAgents hn M.volatility M.volatility_ne_zero Prm
  have hα0_lt := caraCriticalAlpha_lt_alphaMax M.numAgents hn M.volatility M.volatility_ne_zero Prm
  have h3_neg : caraEquilibriumDrift { M with impact := α₃ } Prm < 0 :=
    caraEquilibriumDrift_neg_of_gt_criticalAlpha { M with impact := α₃ } hn Prm hα₃.2.le hα₃.1
  have h1_pos : 0 < caraEquilibriumDrift { M with impact := α₁ } Prm :=
    caraEquilibriumDrift_pos_of_lt_criticalAlpha { M with impact := α₁ } hn Prm
      (lt_trans hα₁ hα0_pos)
  have h1_lt : caraEquilibriumDrift { M with impact := α₁ } Prm < M.drift :=
    (caraEquilibriumDrift_lt_drift_iff { M with impact := α₁ } hn Prm
      (lt_trans (lt_trans hα₁ hα0_pos) hα0_lt) (ne_of_lt (lt_trans hα₁ hα0_pos))).mpr
      (Or.inl hα₁)
  have h2_gt : M.drift < caraEquilibriumDrift { M with impact := α₂ } Prm :=
    (caraEquilibriumDrift_gt_drift_iff { M with impact := α₂ } hn Prm
      (lt_trans hα₂.2 hα0_lt) (ne_of_lt hα₂.2)).mpr hα₂
  refine ⟨?_, ?_, ?_⟩
  · exact (stockPrice_caraOptimal_lt_iff M Prm ht ω).mpr (lt_trans h3_neg h1_pos)
  · rw [stockPrice_caraOptimal_lt_iff M Prm ht ω, caraEquilibriumDrift_zero]
    exact h1_lt
  · rw [stockPrice_caraOptimal_lt_iff M Prm ht ω, caraEquilibriumDrift_zero]
    exact h2_gt

end DriftAndStockPriceOrdering

/-! ### 5. Concrete Figure 1 Benchmark and Non-Vacuity Witnesses -/

section Figure1Benchmark

/-- Localization of `caraCriticalAlpha` on `figure1Params 4`: `α₀ ∈ (0.01, 0.02)`. -/
theorem figure1Params_caraCriticalAlpha_mem_Ioo_four :
    caraCriticalAlpha 12 (by norm_num) (1 / 5) (by norm_num) (figure1Params 4 (by norm_num)) ∈
      Set.Ioo (1 / 100) (1 / 50) := by
  have hlo : caraHatS 12 (1 / 5) (figure1Params 4 (by norm_num)) (1 / 100) < 1 := by
    rw [caraHatS_def, caraHatTheta_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
      figure1Params_riskTolerance, figure1Params_concernWeight]
    norm_num
  have hhi : 1 < caraHatS 12 (1 / 5) (figure1Params 4 (by norm_num)) (1 / 50) := by
    rw [caraHatS_def, caraHatTheta_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
      figure1Params_riskTolerance, figure1Params_concernWeight]
    norm_num
  exact ⟨(caraHatS_lt_one_iff 12 (by norm_num) (1 / 5) (by norm_num)
      (figure1Params 4 (by norm_num)) (by rw [figure1Params_alphaMax_four]; norm_num)).mp hlo,
    (one_lt_caraHatS_iff 12 (by norm_num) (1 / 5) (by norm_num)
      (figure1Params 4 (by norm_num)) (by rw [figure1Params_alphaMax_four]; norm_num)).mp hhi⟩

/-- Localization of `caraCriticalAlpha` on `figure1Params 1`: `α₀ ∈ (0.01, 0.02)`. -/
theorem figure1Params_caraCriticalAlpha_mem_Ioo_one :
    caraCriticalAlpha 12 (by norm_num) (1 / 5) (by norm_num) (figure1Params 1 (by norm_num)) ∈
      Set.Ioo (1 / 100) (1 / 50) := by
  have hlo : caraHatS 12 (1 / 5) (figure1Params 1 (by norm_num)) (1 / 100) < 1 := by
    rw [caraHatS_def, caraHatTheta_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
      figure1Params_riskTolerance, figure1Params_concernWeight]
    norm_num
  have hhi : 1 < caraHatS 12 (1 / 5) (figure1Params 1 (by norm_num)) (1 / 50) := by
    rw [caraHatS_def, caraHatTheta_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
      figure1Params_riskTolerance, figure1Params_concernWeight]
    norm_num
  exact ⟨(caraHatS_lt_one_iff 12 (by norm_num) (1 / 5) (by norm_num)
      (figure1Params 1 (by norm_num)) (by rw [figure1Params_alphaMax_one]; norm_num)).mp hlo,
    (one_lt_caraHatS_iff 12 (by norm_num) (1 / 5) (by norm_num)
      (figure1Params 1 (by norm_num)) (by rw [figure1Params_alphaMax_one]; norm_num)).mp hhi⟩

/-- Joint non-vacuity witness on the benchmark 12-investor glued Wiener market (`n = 12`,
`μ = 0.03`, `σ = 0.2`, `δ₁ = 4`), simultaneously realizing `α₁ = -0.01 < 0`, `α₂ = 0.01 ∈ (0, α₀)`,
`α₃ = 0.02 ∈ (α₀, α_max)`, strategy sign flips, drift comparison, and the four-point equilibrium
stock-price ordering for every sample path `ω`. -/
theorem exists_nontrivial_caraSensitivity_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) (1 / 100)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm := figure1Params 4 (by norm_num)
    let α₀ := caraCriticalAlpha M.numAgents
      (by simp only [M, gluedWienerMarket_numAgents]; norm_num)
      M.volatility M.volatility_ne_zero Prm
    let αmax := caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm
    (2 ≤ M.numAgents) ∧ (caraEquilibriumExistsCond M Prm) ∧ (M.impact ∈ Set.Ioo 0 α₀) ∧
    (M.drift < caraEquilibriumDrift M Prm) ∧ (∀ i, 0 < caraOptimalStrategy M Prm i) ∧
    (∀ i, caraOptimalStrategy { M with impact := 1 / 50 } Prm i < 0) ∧
    (∀ ω,
      stockPrice { M with impact := 1 / 50 }
          (caraOptimalProfile { M with impact := 1 / 50 } Prm) 1 ω <
        stockPrice { M with impact := -(1 / 100) }
          (caraOptimalProfile { M with impact := -(1 / 100) } Prm) 1 ω ∧
      stockPrice { M with impact := -(1 / 100) }
          (caraOptimalProfile { M with impact := -(1 / 100) } Prm) 1 ω <
        stockPrice { M with impact := 0 }
          (caraOptimalProfile { M with impact := 0 } Prm) 1 ω ∧
      stockPrice { M with impact := 0 }
          (caraOptimalProfile { M with impact := 0 } Prm) 1 ω <
        stockPrice { M with impact := 1 / 100 }
          (caraOptimalProfile { M with impact := 1 / 100 } Prm) 1 ω) ∧
    (1 / 50 ∈ Set.Ioo α₀ αmax) := by
  refine ⟨inferInstance, ?_⟩
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) (1 / 100)
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm := figure1Params 4 (by norm_num)
  have h2 : 2 ≤ M.numAgents := by simp only [M, gluedWienerMarket_numAgents]; norm_num
  have hmem_M : (1 : ℝ) / 100 <
      caraCriticalAlpha M.numAgents h2 M.volatility M.volatility_ne_zero Prm ∧
      caraCriticalAlpha M.numAgents h2 M.volatility M.volatility_ne_zero Prm < 1 / 50 := by
    simpa only [M, Prm, gluedWienerMarket_numAgents, gluedWienerMarket_volatility, Set.mem_Ioo]
      using figure1Params_caraCriticalAlpha_mem_Ioo_four
  have hmax_M : caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm = 3 / 50 := by
    simpa only [M, Prm, gluedWienerMarket_numAgents, gluedWienerMarket_volatility]
      using figure1Params_alphaMax_four
  have hlt_max : M.impact < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm := by
    rw [hmax_M]
    simp only [M, gluedWienerMarket_impact]
    norm_num
  have himp_eq : M.impact = 1 / 100 := by simp only [M, gluedWienerMarket_impact]
  have hne : M.impact ≠ caraCriticalAlpha M.numAgents h2 M.volatility M.volatility_ne_zero Prm :=
    by rw [himp_eq]; exact hmem_M.1.ne
  have hcond := (caraEquilibriumExistsCond_iff_ne_criticalAlpha M h2 Prm hlt_max).mpr hne
  have himp_mem : M.impact ∈
      Set.Ioo 0 (caraCriticalAlpha M.numAgents h2 M.volatility M.volatility_ne_zero Prm) :=
    ⟨by rw [himp_eq]; norm_num, by rw [himp_eq]; exact hmem_M.1⟩
  have hdrift := (caraEquilibriumDrift_gt_drift_iff M h2 Prm hlt_max hne).mpr himp_mem
  have hpos_i : ∀ i, 0 < caraOptimalStrategy M Prm i :=
    fun i ↦ (caraOptimalStrategy_pos_iff M h2 Prm hlt_max hne i).mpr himp_mem.2
  have hneg_i : ∀ i, caraOptimalStrategy { M with impact := 1 / 50 } Prm i < 0 := by
    intro i
    have hlt3 : (1 : ℝ) / 50 < caraAlphaMax ({ M with impact := 1 / 50 }).numAgents
        ({ M with impact := 1 / 50 }).numAgents_pos
        ({ M with impact := 1 / 50 }).volatility Prm := by
      change (1 : ℝ) / 50 < caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm
      rw [hmax_M]; norm_num
    have hgt3 : caraCriticalAlpha ({ M with impact := 1 / 50 }).numAgents h2
        ({ M with impact := 1 / 50 }).volatility
        ({ M with impact := 1 / 50 }).volatility_ne_zero Prm < 1 / 50 := hmem_M.2
    exact (caraOptimalStrategy_neg_iff { M with impact := 1 / 50 } h2 Prm hlt3 hgt3.ne' i).mpr hgt3
  have hord := fun ω ↦ stockPrice_caraOptimal_ordering M h2 Prm (by norm_num : -(1 / 100 : ℝ) < 0)
    ⟨by norm_num, hmem_M.1⟩ ⟨hmem_M.2, by rw [hmax_M]; norm_num⟩ zero_lt_one ω
  exact ⟨h2, hcond, himp_mem, hdrift, hpos_i, hneg_i, hord,
    ⟨hmem_M.2, by rw [hmax_M]; norm_num⟩⟩

/-- Concrete witness on the benchmark 12-investor glued Wiener market at `α = 0` illustrating that
the equilibrium drift `caraEquilibriumDrift M Prm` (`μ > 0`) differs from the excess-drift
expression `μ * (ŝ(α) - θ̂) / (1 - ŝ(α))` (`0`). -/
theorem caraEquilibriumDrift_ne_printed_excess :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) 0
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm : RelativeInvestorParams M.numAgents := figure1Params 4 (by norm_num)
    caraEquilibriumDrift M Prm ≠
      M.drift * (caraHatS M.numAgents M.volatility Prm M.impact - caraHatTheta Prm) /
        (1 - caraHatS M.numAgents M.volatility Prm M.impact) := by
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) 0
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm : RelativeInvestorParams M.numAgents := figure1Params 4 (by norm_num)
  have hdrift : caraEquilibriumDrift M Prm = 3 / 100 := by
    rw [caraEquilibriumDrift_def M Prm]
    simp [M]
  have hrhs :
      M.drift * (caraHatS M.numAgents M.volatility Prm M.impact - caraHatTheta Prm) /
        (1 - caraHatS M.numAgents M.volatility Prm M.impact) = 0 := by
    simp only [M, gluedWienerMarket_impact, caraHatS_zero, sub_self, mul_zero, zero_div]
  change caraEquilibriumDrift M Prm ≠
    M.drift * (caraHatS M.numAgents M.volatility Prm M.impact - caraHatTheta Prm) /
      (1 - caraHatS M.numAgents M.volatility Prm M.impact)
  rw [hdrift, hrhs]
  norm_num

/-- Concrete single-agent (`n = 1`) witness on canonical glued Wiener space (`μ = 0.03`, `σ = 0.2`,
`δ = 1`, `θ = 1/2`), showing that `caraHatS` equals `1` at `α_max`, stays strictly below `1` on
`(-∞, α_max)`, and admits no root `α₀ ∈ (0, α_max)`. -/
theorem gluedWiener_cara_oneAgent_hatS_le_one :
    let M := gluedWienerMarket 1 zero_lt_one 1 zero_lt_one (3 / 100) (1 / 5) 0
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm : RelativeInvestorParams 1 :=
      { riskTolerance := fun _ ↦ 1, riskTolerance_pos := fun _ ↦ zero_lt_one
        concernWeight := fun _ ↦ 1 / 2, concernWeight_nonneg := fun _ ↦ by norm_num
        concernWeight_le_one := fun _ ↦ by norm_num }
    let αmax := caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      caraHatS M.numAgents M.volatility Prm αmax = 1 ∧
      (∀ α < αmax, caraHatS M.numAgents M.volatility Prm α < 1) ∧
      ¬ ∃ α₀ ∈ Set.Ioo 0 αmax, caraHatS M.numAgents M.volatility Prm α₀ = 1 := by
  let M := gluedWienerMarket 1 zero_lt_one 1 zero_lt_one (3 / 100) (1 / 5) 0
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm : RelativeInvestorParams 1 :=
    { riskTolerance := fun _ ↦ 1, riskTolerance_pos := fun _ ↦ zero_lt_one
      concernWeight := fun _ ↦ 1 / 2, concernWeight_nonneg := fun _ ↦ by norm_num
      concernWeight_le_one := fun _ ↦ by norm_num }
  let αmax := caraAlphaMax M.numAgents M.numAgents_pos M.volatility Prm
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simpa only [M, αmax, gluedWienerMarket_numAgents, gluedWienerMarket_volatility] using
      caraHatS_alphaMax_of_one (by norm_num : (1 / 5 : ℝ) ≠ 0) Prm
  · intro α hα
    exact caraHatS_lt_one_of_one (by simp) M.volatility_ne_zero Prm hα
  · rintro ⟨α₀, hmem, heq⟩
    exact (caraHatS_lt_one_of_one (by simp) M.volatility_ne_zero Prm hmem.2).ne heq

end Figure1Benchmark

end Papers.arxiv_2303_18161

end

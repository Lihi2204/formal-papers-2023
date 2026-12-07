module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v3), https://arxiv.org/abs/2306.13677v3,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13677.BatteryStorage

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Myopic BESS Operation and Seven-Zone Generalized D-NEM Pricing Policy

This module formalizes Section V-B–C and Appendix D (`DNEM2_v2.tex` lines 62–98;
`AppendixGenDNEM.tex` lines 1–17) of Ahmed S. Alahmed and Lang
Tong, *Dynamic Net Metering for Energy Communities* (`arXiv:2306.13677v3`), under standard Lean
axioms:

1. **Effective BESS Limits and Six Generalized D-NEM Thresholds (`DNEM2_v2.tex` line 87;
   `AppendixGenDNEM.tex` line 10)**: `effDischargeLimit`, `effChargeLimit`, the six thresholds
   `\Delta_{\mathcal{N}t}^+ \le \sigma_{\mathcal{N}t}^+ \le \sigma_{\mathcal{N}t}^{+z} \le
   \sigma_{\mathcal{N}t}^{-z} \le \sigma_{\mathcal{N}t}^- \le \Delta_{\mathcal{N}t}^-`,
   threshold ordering chain `genThresholds_chain`, and expansion of the generalized net-zero
   zone `[f_{\mathcal{N}t}(\pi^+), f_{\mathcal{N}t}(\pi^-)] \subseteq [\Delta^+, \Delta^-]`.
2. **Five-Zone Myopic BESS Scheduling Policy (`DNEM2_v2.tex` lines 80–91)**:
   `myopicBESSOutput`, zone-by-zone evaluations, closed-form clamping decomposition
   `myopicBESSOutput_eq_min_add_max`, global monotonicity `monotone_myopicBESSOutput`, Borel
   measurability `measurable_myopicBESSOutput`, action bounds `myopicBESSOutput_mem_Icc`, and SoC
   capacity invariance `bessNextSoC_myopicBESSOutput_mem_Icc` and `projectedMyopicSoC_mem_Icc`.
3. **Seven-Zone Generalized D-NEM Pricing and Member Responses (`AppendixGenDNEM.tex`
   `\label{alloc:GeneralizeddDNEM}`, `DNEM2_v2.tex` lines 96–98)**: `genDnemPrice`, all seven
   zone evaluations including `\pi^{z_1}`, `\pi^{z_2}`, and `\pi^{z_3}`, bounds in
   `[\pi_t^-, \pi_t^+]`, global antitonicity `antitone_genDnemPrice`, Borel measurability
   `measurable_genDnemPrice` / `measurable_genDnemOptimalDemand`, generalized net-zero energy
   balance `coalitionThreshold_genDnemPrice_of_mem_netZeroZone`, `effectiveMemberGeneration`,
   `genDnemPayment`, `genDnemOptimalDemand`, lower-level member optimality
   `isOptimalMemberBundle_genDnemOptimalDemand`, and exact reduction to Section IV-B D-NEM at
   `\hat{g}_i = g_i - \xi_i b^*` (`genDnemPrice_eq_dnemPrice_sub_myopicBESSOutput`,
   `genDnemOptimalDemand_eq_dnemOptimalDemand_effectiveGeneration`).

## Main declarations

* `Papers.arxiv_2306_13677.effDischargeLimit`, `Papers.arxiv_2306_13677.effChargeLimit`
* `Papers.arxiv_2306_13677.genThresholdDeltaPlus` through
  `Papers.arxiv_2306_13677.genThresholds_chain`
* `Papers.arxiv_2306_13677.myopicBESSOutput`,
  `Papers.arxiv_2306_13677.myopicBESSOutput_eq_min_add_max`,
  `Papers.arxiv_2306_13677.monotone_myopicBESSOutput`,
  `Papers.arxiv_2306_13677.measurable_myopicBESSOutput`,
  `Papers.arxiv_2306_13677.bessNextSoC_myopicBESSOutput_mem_Icc`,
  `Papers.arxiv_2306_13677.projectedMyopicSoC_mem_Icc`
* `Papers.arxiv_2306_13677.genDnemPrice`, `Papers.arxiv_2306_13677.genDnemPrice_mem_Icc`,
  `Papers.arxiv_2306_13677.antitone_genDnemPrice`,
  `Papers.arxiv_2306_13677.measurable_genDnemPrice`,
  `Papers.arxiv_2306_13677.coalitionThreshold_genDnemPrice_of_mem_netZeroZone`,
  `Papers.arxiv_2306_13677.genDnemPrice_eq_dnemPrice_sub_myopicBESSOutput`
* `Papers.arxiv_2306_13677.effectiveMemberGeneration`,
  `Papers.arxiv_2306_13677.genDnemPayment`, `Papers.arxiv_2306_13677.genDnemOptimalDemand`,
  `Papers.arxiv_2306_13677.measurable_genDnemOptimalDemand`,
  `Papers.arxiv_2306_13677.isOptimalMemberBundle_genDnemOptimalDemand`,
  `Papers.arxiv_2306_13677.genDnemOptimalDemand_eq_dnemOptimalDemand_effectiveGeneration`

## Source correspondence

* Section V-B–C & Appendix D (`DNEM2_v2.tex` lines 62–98; `AppendixGenDNEM.tex` lines 1–17): all
  declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13677

variable {ι κ : Type*}

/-! ### Section V-B & Appendix D: Effective BESS limits and generalized thresholds -/

/-- Effective stage-`t` maximum discharging limit
`\underline{\mathcal{B}}_{\mathcal{N}t} := \min(\underline{b}_{\mathcal{N}}, \rho x_t)`. -/
def effDischargeLimit (bMin ρ x_t : ℝ) : ℝ := min bMin (ρ * x_t)

theorem effDischargeLimit_def (bMin ρ x_t : ℝ) :
    effDischargeLimit bMin ρ x_t = min bMin (ρ * x_t) := by rfl

/-- Effective stage-`t` maximum charging limit
`\overline{\mathcal{B}}_{\mathcal{N}t} := \min(\overline{b}_{\mathcal{N}}, (E - x_t) / \tau)`. -/
noncomputable def effChargeLimit (bMax τ E x_t : ℝ) : ℝ := min bMax ((E - x_t) / τ)

theorem effChargeLimit_def (bMax τ E x_t : ℝ) :
    effChargeLimit bMax τ E x_t = min bMax ((E - x_t) / τ) := by rfl

theorem effDischargeLimit_nonneg {bMin ρ x_t : ℝ} (hb : 0 ≤ bMin) (hρ : 0 ≤ ρ) (hx : 0 ≤ x_t) :
    0 ≤ effDischargeLimit bMin ρ x_t := le_min hb (mul_nonneg hρ hx)

theorem effChargeLimit_nonneg {bMax τ E x_t : ℝ} (hb : 0 ≤ bMax) (hτ : 0 < τ) (hx : x_t ≤ E) :
    0 ≤ effChargeLimit bMax τ E x_t := le_min hb (div_nonneg (sub_nonneg.mpr hx) hτ.le)

/-- Threshold `\Delta_{\mathcal{N}t}^+ := f_{\mathcal{N}t}(\pi_t^+) -
\underline{\mathcal{B}}_{\mathcal{N}t}`. -/
def genThresholdDeltaPlus (fS : ℝ → ℝ) (πPlus bEffMin : ℝ) : ℝ := fS πPlus - bEffMin

theorem genThresholdDeltaPlus_def (fS : ℝ → ℝ) (πPlus bEffMin : ℝ) :
    genThresholdDeltaPlus fS πPlus bEffMin = fS πPlus - bEffMin := by rfl

/-- Threshold `\sigma_{\mathcal{N}t}^+ := f_{\mathcal{N}t}(\gamma / \rho) -
\underline{\mathcal{B}}_{\mathcal{N}t}`. -/
noncomputable def genThresholdSigmaPlus (fS : ℝ → ℝ) (γ ρ bEffMin : ℝ) : ℝ :=
  fS (γ / ρ) - bEffMin

theorem genThresholdSigmaPlus_def (fS : ℝ → ℝ) (γ ρ bEffMin : ℝ) :
    genThresholdSigmaPlus fS γ ρ bEffMin = fS (γ / ρ) - bEffMin := by rfl

/-- Threshold `\sigma_{\mathcal{N}t}^{+z} := f_{\mathcal{N}t}(\gamma / \rho)`. -/
noncomputable def genThresholdSigmaPlusZ (fS : ℝ → ℝ) (γ ρ : ℝ) : ℝ := fS (γ / ρ)

theorem genThresholdSigmaPlusZ_def (fS : ℝ → ℝ) (γ ρ : ℝ) :
    genThresholdSigmaPlusZ fS γ ρ = fS (γ / ρ) := by rfl

/-- Threshold `\sigma_{\mathcal{N}t}^{-z} := f_{\mathcal{N}t}(\tau \gamma)`. -/
def genThresholdSigmaMinusZ (fS : ℝ → ℝ) (γ τ : ℝ) : ℝ := fS (γ * τ)

theorem genThresholdSigmaMinusZ_def (fS : ℝ → ℝ) (γ τ : ℝ) :
    genThresholdSigmaMinusZ fS γ τ = fS (γ * τ) := by rfl

/-- Threshold `\sigma_{\mathcal{N}t}^- := f_{\mathcal{N}t}(\tau \gamma) +
\overline{\mathcal{B}}_{\mathcal{N}t}`. -/
def genThresholdSigmaMinus (fS : ℝ → ℝ) (γ τ bEffMax : ℝ) : ℝ := fS (γ * τ) + bEffMax

theorem genThresholdSigmaMinus_def (fS : ℝ → ℝ) (γ τ bEffMax : ℝ) :
    genThresholdSigmaMinus fS γ τ bEffMax = fS (γ * τ) + bEffMax := by rfl

/-- Threshold `\Delta_{\mathcal{N}t}^- := f_{\mathcal{N}t}(\pi_t^-) +
\overline{\mathcal{B}}_{\mathcal{N}t}`. -/
def genThresholdDeltaMinus (fS : ℝ → ℝ) (πMinus bEffMax : ℝ) : ℝ := fS πMinus + bEffMax

theorem genThresholdDeltaMinus_def (fS : ℝ → ℝ) (πMinus bEffMax : ℝ) :
    genThresholdDeltaMinus fS πMinus bEffMax = fS πMinus + bEffMax := by rfl

/-- Ordering of the six Generalized D-NEM thresholds
`\Delta^+ \le \sigma^+ \le \sigma^{+z} \le \sigma^{-z} \le \sigma^- \le \Delta^-`. -/
theorem genThresholds_chain {fS : ℝ → ℝ} {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ}
    (hfS : AntitoneOn fS (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) :
    genThresholdDeltaPlus fS πPlus bEffMin ≤ genThresholdSigmaPlus fS γ ρ bEffMin ∧
    genThresholdSigmaPlus fS γ ρ bEffMin ≤ genThresholdSigmaPlusZ fS γ ρ ∧
    genThresholdSigmaPlusZ fS γ ρ ≤ genThresholdSigmaMinusZ fS γ τ ∧
    genThresholdSigmaMinusZ fS γ τ ≤ genThresholdSigmaMinus fS γ τ bEffMax ∧
    genThresholdSigmaMinus fS γ τ bEffMax ≤ genThresholdDeltaMinus fS πMinus bEffMax := by
  obtain ⟨h1, h2, h3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  have hπ : πMinus ≤ πPlus := h1.trans (h2.trans h3)
  have hf1 := hfS ⟨h1.trans h2, h3⟩ ⟨hπ, le_rfl⟩ h3
  have hf2 := hfS ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have hf3 := hfS ⟨le_rfl, hπ⟩ ⟨h1, h2.trans h3⟩ h1
  unfold genThresholdDeltaPlus genThresholdSigmaPlus genThresholdSigmaPlusZ
    genThresholdSigmaMinusZ genThresholdSigmaMinus genThresholdDeltaMinus
  exact ⟨by linarith, by linarith, hf2, by linarith, by linarith⟩

/-- With BESS (`0 \le bEffMin, bEffMax`), the Generalized D-NEM net-zero zone
`[\Delta^+, \Delta^-]` expands the no-storage net-zero zone `[f_S(\pi^+), f_S(\pi^-)]`. -/
theorem Icc_coalitionThreshold_subset_genNetZeroZone (fS : ℝ → ℝ) (πPlus πMinus : ℝ)
    {bEffMin bEffMax : ℝ} (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) :
    Set.Icc (fS πPlus) (fS πMinus) ⊆
      Set.Icc (genThresholdDeltaPlus fS πPlus bEffMin) (genThresholdDeltaMinus fS πMinus bEffMax) :=
  Set.Icc_subset_Icc (by unfold genThresholdDeltaPlus; linarith)
    (by unfold genThresholdDeltaMinus; linarith)

/-! ### Section V-B: Five-zone myopic BESS scheduling policy -/

/-- Five-zone myopic BESS scheduling policy `b_{\mathcal{N}t}^*(g_{\mathcal{N}t})`. -/
noncomputable def myopicBESSOutput (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax gS : ℝ) : ℝ :=
  if gS ≤ genThresholdSigmaPlus fS γ ρ bEffMin then
    -bEffMin
  else if gS < genThresholdSigmaPlusZ fS γ ρ then
    gS - genThresholdSigmaPlusZ fS γ ρ
  else if gS ≤ genThresholdSigmaMinusZ fS γ τ then
    0
  else if gS < genThresholdSigmaMinus fS γ τ bEffMax then
    gS - genThresholdSigmaMinusZ fS γ τ
  else
    bEffMax

theorem myopicBESSOutput_of_le_sigmaPlus (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax : ℝ) {gS : ℝ}
    (hg : gS ≤ genThresholdSigmaPlus fS γ ρ bEffMin) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS = -bEffMin := by
  unfold myopicBESSOutput; simp only [hg, ↓reduceIte]

theorem myopicBESSOutput_of_mem_Ioo_sigmaPlus (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax : ℝ) {gS : ℝ}
    (hg1 : genThresholdSigmaPlus fS γ ρ bEffMin < gS)
    (hg2 : gS < genThresholdSigmaPlusZ fS γ ρ) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS = gS - genThresholdSigmaPlusZ fS γ ρ := by
  unfold myopicBESSOutput; simp only [not_le.mpr hg1, hg2, ↓reduceIte]

theorem myopicBESSOutput_of_mem_Icc_sigmaZ (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax : ℝ) {gS : ℝ}
    (hg1 : genThresholdSigmaPlus fS γ ρ bEffMin < gS)
    (hg2 : genThresholdSigmaPlusZ fS γ ρ ≤ gS)
    (hg3 : gS ≤ genThresholdSigmaMinusZ fS γ τ) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS = 0 := by
  unfold myopicBESSOutput; simp only [not_le.mpr hg1, not_lt.mpr hg2, hg3, ↓reduceIte]

theorem myopicBESSOutput_of_mem_Ioo_sigmaMinus (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax : ℝ) {gS : ℝ}
    (hg1 : genThresholdSigmaPlus fS γ ρ bEffMin < gS)
    (hg2 : genThresholdSigmaPlusZ fS γ ρ ≤ gS)
    (hg3 : genThresholdSigmaMinusZ fS γ τ < gS)
    (hg4 : gS < genThresholdSigmaMinus fS γ τ bEffMax) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS = gS - genThresholdSigmaMinusZ fS γ τ := by
  unfold myopicBESSOutput
  simp only [not_le.mpr hg1, not_lt.mpr hg2, not_le.mpr hg3, hg4, ↓reduceIte]

theorem myopicBESSOutput_of_ge_sigmaMinus (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax : ℝ)
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    (hzz : genThresholdSigmaPlusZ fS γ ρ ≤ genThresholdSigmaMinusZ fS γ τ) {gS : ℝ}
    (hg : genThresholdSigmaMinus fS γ τ bEffMax ≤ gS) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS = bEffMax := by
  unfold myopicBESSOutput genThresholdSigmaPlus genThresholdSigmaPlusZ genThresholdSigmaMinusZ
    genThresholdSigmaMinus at *
  split_ifs <;> linarith

/-- `myopicBESSOutput` always lies in `[-bEffMin, bEffMax]` when `0 \le bEffMin` and
`0 \le bEffMax`. -/
theorem myopicBESSOutput_mem_Icc (fS : ℝ → ℝ) (γ τ ρ : ℝ) {bEffMin bEffMax : ℝ}
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (gS : ℝ) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS ∈ Set.Icc (-bEffMin) bEffMax := by
  unfold myopicBESSOutput genThresholdSigmaPlus genThresholdSigmaPlusZ
    genThresholdSigmaMinusZ genThresholdSigmaMinus
  split_ifs <;> refine ⟨by linarith, by linarith⟩

/-- Any battery action `b \in [-\underline{\mathcal{B}}_{\mathcal{N}t},
\overline{\mathcal{B}}_{\mathcal{N}t}]` keeps the next-stage SoC `x_{t+1}` within `[0, E]` whenever
`x_t \in [0, E]`, `0 < \tau`, and `0 < \rho`. -/
theorem bessNextSoC_mem_Icc_of_mem_effLimits {bMin bMax τ ρ E x_t b : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) (hx : x_t ∈ Set.Icc 0 E)
    (hb : b ∈ Set.Icc (-effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t)) :
    bessNextSoC τ ρ x_t b ∈ Set.Icc 0 E := by
  rcases le_total 0 b with hb0 | hb0
  · rw [bessNextSoC_of_nonneg τ ρ x_t hb0]
    have hb_le : b ≤ (E - x_t) / τ := hb.2.trans (min_le_right bMax ((E - x_t) / τ))
    have hmul : τ * b ≤ E - x_t := by
      have := (le_div_iff₀ hτ).mp hb_le
      linarith
    exact ⟨by linarith [hx.1, mul_nonneg hτ.le hb0], by linarith⟩
  · rw [bessNextSoC_of_nonpos τ ρ x_t hb0]
    have hb_ge : -(ρ * x_t) ≤ b :=
      (neg_le_neg (min_le_right bMin (ρ * x_t))).trans hb.1
    have hdiv : -x_t ≤ b / ρ := by
      rw [le_div_iff₀ hρ]
      linarith
    have hdiv_le : b / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb0 hρ.le
    exact ⟨by linarith, by linarith [hx.2]⟩

/-- Under projected effective limits, `myopicBESSOutput` preserves `x_{t+1} \in [0, E]`. -/
theorem bessNextSoC_myopicBESSOutput_mem_Icc (fS : ℝ → ℝ) (γ : ℝ) {bMin bMax τ ρ E x_t : ℝ}
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax) (hτ : 0 < τ) (hρ : 0 < ρ) (hx : x_t ∈ Set.Icc 0 E)
    (gS : ℝ) :
    bessNextSoC τ ρ x_t
      (myopicBESSOutput fS γ τ ρ (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) gS) ∈
      Set.Icc 0 E :=
  bessNextSoC_mem_Icc_of_mem_effLimits hτ hρ hx
    (myopicBESSOutput_mem_Icc fS γ τ ρ (effDischargeLimit_nonneg hbMin hρ.le hx.1)
      (effChargeLimit_nonneg hbMax hτ hx.2) gS)

/-- Recursive projected-myopic BESS SoC trajectory stays inside `[0, E]` at every stage `t` when
`x_0 \in [0, E]`. -/
noncomputable def projectedMyopicSoC (fS : ℕ → ℝ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ) (gS : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => x0
  | t + 1 =>
    let x_t := projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t
    bessNextSoC τ ρ x_t
      (myopicBESSOutput (fS t) γ τ ρ
        (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) (gS t))

@[simp]
theorem projectedMyopicSoC_zero (fS : ℕ → ℝ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ) (gS : ℕ → ℝ) :
    projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS 0 = x0 := by rfl

@[simp]
theorem projectedMyopicSoC_succ (fS : ℕ → ℝ → ℝ) (γ τ ρ bMin bMax E x0 : ℝ)
    (gS : ℕ → ℝ) (t : ℕ) :
    projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS (t + 1) =
      let x_t := projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t
      bessNextSoC τ ρ x_t
        (myopicBESSOutput (fS t) γ τ ρ
          (effDischargeLimit bMin ρ x_t) (effChargeLimit bMax τ E x_t) (gS t)) := by rfl

theorem projectedMyopicSoC_mem_Icc (fS : ℕ → ℝ → ℝ) (γ : ℝ) {τ ρ bMin bMax E x0 : ℝ}
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax) (hτ : 0 < τ) (hρ : 0 < ρ) (hx0 : x0 ∈ Set.Icc 0 E)
    (gS : ℕ → ℝ) (t : ℕ) :
    projectedMyopicSoC fS γ τ ρ bMin bMax E x0 gS t ∈ Set.Icc 0 E := by
  induction t with
  | zero => exact hx0
  | succ t ih =>
    exact bessNextSoC_myopicBESSOutput_mem_Icc (fS t) γ hbMin hbMax hτ hρ ih (gS t)

/-! ### Section V-C & Appendix D: Seven-zone Generalized D-NEM pricing and demand -/

/-- Seven-zone Generalized D-NEM community price `\pi_t^*(g_{\mathcal{N}t})`. -/
noncomputable def genDnemPrice (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) : ℝ :=
  let fS := coalitionThreshold S K dMin dMax f
  if gS < genThresholdDeltaPlus fS πPlus bEffMin then
    πPlus
  else if gS ≤ genThresholdSigmaPlus fS γ ρ bEffMin then
    netZeroPrice S K πPlus (γ / ρ) dMin dMax f (gS + bEffMin)
  else if gS < genThresholdSigmaPlusZ fS γ ρ then
    γ / ρ
  else if gS ≤ genThresholdSigmaMinusZ fS γ τ then
    netZeroPrice S K (γ / ρ) (γ * τ) dMin dMax f gS
  else if gS < genThresholdSigmaMinus fS γ τ bEffMax then
    γ * τ
  else if gS ≤ genThresholdDeltaMinus fS πMinus bEffMax then
    netZeroPrice S K (γ * τ) πMinus dMin dMax f (gS - bEffMax)
  else
    πMinus

theorem genDnemPrice_of_lt_deltaPlus (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) {gS : ℝ}
    (hg : gS < genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS = πPlus := by
  unfold genDnemPrice; dsimp only; simp only [hg, ↓reduceIte]

theorem genDnemPrice_of_mem_Icc_z1 (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) {gS : ℝ}
    (hg1 : genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin ≤ gS)
    (hg2 : gS ≤ genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      netZeroPrice S K πPlus (γ / ρ) dMin dMax f (gS + bEffMin) := by
  unfold genDnemPrice; dsimp only; simp only [not_lt.mpr hg1, hg2, ↓reduceIte]

theorem genDnemPrice_of_mem_Ioo_sigmaPlus (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) {gS : ℝ}
    (hg0 : genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin ≤ gS)
    (hg1 : genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin < gS)
    (hg2 : gS < genThresholdSigmaPlusZ (coalitionThreshold S K dMin dMax f) γ ρ) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS = γ / ρ := by
  unfold genDnemPrice; dsimp only
  simp only [not_lt.mpr hg0, not_le.mpr hg1, hg2, ↓reduceIte]

theorem genDnemPrice_of_mem_Icc_z2 (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) {gS : ℝ}
    (hg0 : genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin ≤ gS)
    (hg1 : genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin < gS)
    (hg2 : genThresholdSigmaPlusZ (coalitionThreshold S K dMin dMax f) γ ρ ≤ gS)
    (hg3 : gS ≤ genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      netZeroPrice S K (γ / ρ) (γ * τ) dMin dMax f gS := by
  unfold genDnemPrice; dsimp only
  simp only [not_lt.mpr hg0, not_le.mpr hg1, not_lt.mpr hg2, hg3, ↓reduceIte]

theorem genDnemPrice_of_mem_Ioo_sigmaMinus (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) {gS : ℝ}
    (hg0 : genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin ≤ gS)
    (hg1 : genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin < gS)
    (hg2 : genThresholdSigmaPlusZ (coalitionThreshold S K dMin dMax f) γ ρ ≤ gS)
    (hg3 : genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ < gS)
    (hg4 : gS < genThresholdSigmaMinus (coalitionThreshold S K dMin dMax f) γ τ bEffMax) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS = γ * τ := by
  unfold genDnemPrice; dsimp only
  simp only [not_lt.mpr hg0, not_le.mpr hg1, not_lt.mpr hg2, not_le.mpr hg3, hg4, ↓reduceIte]

theorem genDnemPrice_of_mem_Icc_z3 (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) {gS : ℝ}
    (hg0 : genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin ≤ gS)
    (hg1 : genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin < gS)
    (hg2 : genThresholdSigmaPlusZ (coalitionThreshold S K dMin dMax f) γ ρ ≤ gS)
    (hg3 : genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ < gS)
    (hg4 : genThresholdSigmaMinus (coalitionThreshold S K dMin dMax f) γ τ bEffMax ≤ gS)
    (hg5 : gS ≤ genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      netZeroPrice S K (γ * τ) πMinus dMin dMax f (gS - bEffMax) := by
  unfold genDnemPrice; dsimp only
  simp only [not_lt.mpr hg0, not_le.mpr hg1, not_lt.mpr hg2, not_le.mpr hg3,
    not_lt.mpr hg4, hg5, ↓reduceIte]

theorem genDnemPrice_of_gt_deltaMinus (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ)
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    (hΔσ : genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin ≤
      genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin)
    (hzz : genThresholdSigmaPlusZ (coalitionThreshold S K dMin dMax f) γ ρ ≤
      genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ)
    (hσΔ : genThresholdSigmaMinus (coalitionThreshold S K dMin dMax f) γ τ bEffMax ≤
      genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax) {gS : ℝ}
    (hg : genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax < gS) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS = πMinus := by
  unfold genDnemPrice genThresholdDeltaPlus genThresholdSigmaPlus genThresholdSigmaPlusZ
    genThresholdSigmaMinusZ genThresholdSigmaMinus genThresholdDeltaMinus at *
  dsimp only
  split_ifs <;> linarith

/-- `genDnemPrice` always lies in `[\pi_t^-, \pi_t^+]`. -/
theorem genDnemPrice_mem_Icc (S : Finset ι) (K : Finset κ)
    {πPlus πMinus γ τ ρ : ℝ} (bEffMin bEffMax : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS ∈
      Set.Icc πMinus πPlus := by
  obtain ⟨h1, h2, h3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  have hπ : πMinus ≤ πPlus := h1.trans (h2.trans h3)
  have hz1 := netZeroPrice_mem_Icc (S := S) (K := K) h3 dMin dMax f (gS + bEffMin)
  have hz2 := netZeroPrice_mem_Icc (S := S) (K := K) h2 dMin dMax f gS
  have hz3 := netZeroPrice_mem_Icc (S := S) (K := K) h1 dMin dMax f (gS - bEffMax)
  unfold genDnemPrice; dsimp only
  split_ifs
  · exact ⟨hπ, le_rfl⟩
  · exact ⟨(h1.trans h2).trans hz1.1, hz1.2⟩
  · exact ⟨h1.trans h2, h3⟩
  · exact ⟨h1.trans hz2.1, hz2.2.trans h3⟩
  · exact ⟨h1, h2.trans h3⟩
  · exact ⟨hz3.1, hz3.2.trans (h2.trans h3)⟩
  · exact ⟨le_rfl, hπ⟩

/-- Generalized net-zero zone balance: for every `g_S \in [\Delta^+, \Delta^-]`, aggregate demand
plus myopic BESS output equals `g_S`. -/
theorem coalitionThreshold_genDnemPrice_of_mem_netZeroZone {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) {gS : ℝ}
    (hg : gS ∈ Set.Icc
      (genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin)
      (genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax)) :
    coalitionThreshold S K dMin dMax f
        (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) +
      myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax gS = gS := by
  obtain ⟨hπ1, hπ2, hπ3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  have hπ : πMinus ≤ πPlus := hπ1.trans (hπ2.trans hπ3)
  have hfS_anti : AntitoneOn (coalitionThreshold S K dMin dMax f) (Set.Icc πMinus πPlus) :=
    antitoneOn_coalitionThreshold hf_anti
  have hf1 := hfS_anti ⟨hπ1.trans hπ2, hπ3⟩ ⟨hπ, le_rfl⟩ hπ3
  have hf2 := hfS_anti ⟨hπ1, hπ2.trans hπ3⟩ ⟨hπ1.trans hπ2, hπ3⟩ hπ2
  have hf3 := hfS_anti ⟨le_rfl, hπ⟩ ⟨hπ1, hπ2.trans hπ3⟩ hπ1
  have hc1 : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc (γ / ρ) πPlus) :=
    fun i hi k hk ↦ (hf_cont i hi k hk).mono (Set.Icc_subset_Icc (hπ1.trans hπ2) le_rfl)
  have hc2 : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc (γ * τ) (γ / ρ)) :=
    fun i hi k hk ↦ (hf_cont i hi k hk).mono (Set.Icc_subset_Icc hπ1 hπ3)
  have hc3 : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus (γ * τ)) :=
    fun i hi k hk ↦ (hf_cont i hi k hk).mono (Set.Icc_subset_Icc le_rfl (hπ2.trans hπ3))
  have hg1 := hg.1
  have hg2 := hg.2
  unfold genDnemPrice myopicBESSOutput genThresholdDeltaPlus genThresholdSigmaPlus
    genThresholdSigmaPlusZ genThresholdSigmaMinusZ genThresholdSigmaMinus
    genThresholdDeltaMinus at *
  dsimp only
  split_ifs <;> try linarith
  · rw [coalitionThreshold_netZeroPrice hπ3 hc1 ⟨by linarith, by linarith⟩]; ring
  · rw [coalitionThreshold_netZeroPrice hπ2 hc2 ⟨by linarith, by linarith⟩, add_zero]
  · rw [coalitionThreshold_netZeroPrice hπ1 hc3 ⟨by linarith, by linarith⟩]; ring

/-- For `g_S \le \sigma^+`, `genDnemPrice` is at least `\gamma / \rho`. -/
theorem genDnemPrice_ge_gamma_div_rho_of_le {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) {gS : ℝ}
    (hg : gS ≤ genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin) :
    γ / ρ ≤ genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS := by
  obtain ⟨_, _, h3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  have hz1 := netZeroPrice_mem_Icc (S := S) (K := K) h3 dMin dMax f (gS + bEffMin)
  unfold genDnemPrice; dsimp only
  split_ifs
  · exact h3
  · exact hz1.1

/-- For `\sigma^+ < g_S`, `genDnemPrice` is at most `\gamma / \rho`. -/
theorem genDnemPrice_le_gamma_div_rho_of_gt {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    {gS : ℝ}
    (hg : genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin < gS) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS ≤ γ / ρ := by
  obtain ⟨h1, h2, _⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  obtain ⟨hΔσ, _, _, _, _⟩ := genThresholds_chain (antitoneOn_coalitionThreshold hf_anti)
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  have hz2 := netZeroPrice_mem_Icc (S := S) (K := K) h2 dMin dMax f gS
  have hz3 := netZeroPrice_mem_Icc (S := S) (K := K) h1 dMin dMax f (gS - bEffMax)
  unfold genDnemPrice; dsimp only
  split_ifs <;> linarith [hz2.2, hz3.2]

/-- For `g_S \le \sigma^{-z}`, `genDnemPrice` is at least `\gamma \tau`. -/
theorem genDnemPrice_ge_gamma_mul_tau_of_le {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) {gS : ℝ}
    (hg : gS ≤ genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ) :
    γ * τ ≤ genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS := by
  obtain ⟨_, h2, h3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  have hz1 := netZeroPrice_mem_Icc (S := S) (K := K) h3 dMin dMax f (gS + bEffMin)
  have hz2 := netZeroPrice_mem_Icc (S := S) (K := K) h2 dMin dMax f gS
  unfold genDnemPrice; dsimp only
  split_ifs
  · exact h2.trans h3
  · exact h2.trans hz1.1
  · exact h2
  · exact hz2.1

/-- For `\sigma^{-z} < g_S`, `genDnemPrice` is at most `\gamma \tau`. -/
theorem genDnemPrice_le_gamma_mul_tau_of_gt {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    {gS : ℝ}
    (hg : genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ < gS) :
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS ≤ γ * τ := by
  obtain ⟨h1, _, _⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  obtain ⟨hΔσ, hσz, hzz, _, _⟩ := genThresholds_chain (antitoneOn_coalitionThreshold hf_anti)
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  have hz3 := netZeroPrice_mem_Icc (S := S) (K := K) h1 dMin dMax f (gS - bEffMax)
  unfold genDnemPrice; dsimp only
  split_ifs <;> linarith [hz3.2]

/-- The seven-zone Generalized D-NEM community price `\pi_t^*(g_{\mathcal{N}t})` is monotonically
non-increasing (`Antitone`) in `g_{\mathcal{N}t}` across all of `\mathbb{R}`. -/
theorem antitone_genDnemPrice {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) :
    Antitone (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f) := by
  intro g₁ g₂ hle
  obtain ⟨hπ1, hπ2, hπ3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  obtain ⟨hΔσ, hσz, hzz, hminus, hσΔ⟩ := genThresholds_chain (antitoneOn_coalitionThreshold hf_anti)
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  rcases lt_or_ge g₁
      (genThresholdDeltaPlus (coalitionThreshold S K dMin dMax f) πPlus bEffMin) with h1 | h1
  · rw [genDnemPrice_of_lt_deltaPlus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f h1]
    exact (genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f g₂).2
  rcases le_or_gt g₁
      (genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin) with h2 | h2
  · rcases le_or_gt g₂
        (genThresholdSigmaPlus (coalitionThreshold S K dMin dMax f) γ ρ bEffMin) with h2' | h2'
    · have hc1 : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc (γ / ρ) πPlus) :=
        fun i hi k hk ↦ (hf_cont i hi k hk).mono (Set.Icc_subset_Icc (hπ1.trans hπ2) le_rfl)
      have ha1 : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc (γ / ρ) πPlus) :=
        fun i hi k hk ↦ (hf_anti i hi k hk).mono (Set.Icc_subset_Icc (hπ1.trans hπ2) le_rfl)
      rw [genDnemPrice_of_mem_Icc_z1 S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f h1 h2,
        genDnemPrice_of_mem_Icc_z1 S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
          (h1.trans hle) h2']
      exact antitoneOn_netZeroPrice hπ3 hc1 ha1
        ⟨by unfold genThresholdDeltaPlus at h1; linarith,
          by unfold genThresholdSigmaPlus at h2; linarith⟩
        ⟨by unfold genThresholdDeltaPlus at h1; linarith,
          by unfold genThresholdSigmaPlus at h2'; linarith⟩
        (by linarith)
    · exact (genDnemPrice_le_gamma_div_rho_of_gt hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax h2'
        ).trans (genDnemPrice_ge_gamma_div_rho_of_le hτ0 hτ1 hρ0 hρ1 hγ0 hγ h2)
  rcases lt_or_ge g₁
      (genThresholdSigmaPlusZ (coalitionThreshold S K dMin dMax f) γ ρ) with h3 | h3
  · rw [genDnemPrice_of_mem_Ioo_sigmaPlus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
      h1 h2 h3]
    exact genDnemPrice_le_gamma_div_rho_of_gt hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
      (h2.trans_le hle)
  rcases le_or_gt g₁
      (genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ) with h4 | h4
  · rcases le_or_gt g₂
        (genThresholdSigmaMinusZ (coalitionThreshold S K dMin dMax f) γ τ) with h4' | h4'
    · have hc2 : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc (γ * τ) (γ / ρ)) :=
        fun i hi k hk ↦ (hf_cont i hi k hk).mono (Set.Icc_subset_Icc hπ1 hπ3)
      have ha2 : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc (γ * τ) (γ / ρ)) :=
        fun i hi k hk ↦ (hf_anti i hi k hk).mono (Set.Icc_subset_Icc hπ1 hπ3)
      rw [genDnemPrice_of_mem_Icc_z2 S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f h1 h2 h3 h4,
        genDnemPrice_of_mem_Icc_z2 S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
          (h1.trans hle) (h2.trans_le hle) (h3.trans hle) h4']
      exact antitoneOn_netZeroPrice hπ2 hc2 ha2 ⟨h3, h4⟩ ⟨h3.trans hle, h4'⟩ hle
    · exact (genDnemPrice_le_gamma_mul_tau_of_gt hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax h4'
        ).trans (genDnemPrice_ge_gamma_mul_tau_of_le hτ0 hτ1 hρ0 hρ1 hγ0 hγ h4)
  rcases lt_or_ge g₁
      (genThresholdSigmaMinus (coalitionThreshold S K dMin dMax f) γ τ bEffMax) with h5 | h5
  · rw [genDnemPrice_of_mem_Ioo_sigmaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
      h1 h2 h3 h4 h5]
    exact genDnemPrice_le_gamma_mul_tau_of_gt hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
      (h4.trans_le hle)
  rcases le_or_gt g₁
      (genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax) with h6 | h6
  · rcases le_or_gt g₂
        (genThresholdDeltaMinus (coalitionThreshold S K dMin dMax f) πMinus bEffMax) with h6' | h6'
    · have hc3 : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus (γ * τ)) :=
        fun i hi k hk ↦ (hf_cont i hi k hk).mono (Set.Icc_subset_Icc le_rfl (hπ2.trans hπ3))
      have ha3 : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus (γ * τ)) :=
        fun i hi k hk ↦ (hf_anti i hi k hk).mono (Set.Icc_subset_Icc le_rfl (hπ2.trans hπ3))
      rw [genDnemPrice_of_mem_Icc_z3 S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
          h1 h2 h3 h4 h5 h6,
        genDnemPrice_of_mem_Icc_z3 S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
          (h1.trans hle) (h2.trans_le hle) (h3.trans hle) (h4.trans_le hle) (h5.trans hle) h6']
      exact antitoneOn_netZeroPrice hπ1 hc3 ha3
        ⟨by unfold genThresholdSigmaMinus at h5; linarith,
          by unfold genThresholdDeltaMinus at h6; linarith⟩
        ⟨by unfold genThresholdSigmaMinus at h5; linarith,
          by unfold genThresholdDeltaMinus at h6'; linarith⟩
        (by linarith)
    · rw [genDnemPrice_of_gt_deltaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
        hbMin hbMax hΔσ hzz hσΔ h6']
      exact (genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f g₁).1
  · rw [genDnemPrice_of_gt_deltaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
      hbMin hbMax hΔσ hzz hσΔ h6,
      genDnemPrice_of_gt_deltaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
      hbMin hbMax hΔσ hzz hσΔ (h6.trans_le hle)]

/-- Member `i`'s modified effective generation `\hat{g}_{it} := g_{it} - \xi_i b_{\mathcal{N}t}^*`
under centralized BESS operation. -/
def effectiveMemberGeneration (g_i ξ_i bStar : ℝ) : ℝ := g_i - ξ_i * bStar

theorem effectiveMemberGeneration_def (g_i ξ_i bStar : ℝ) :
    effectiveMemberGeneration g_i ξ_i bStar = g_i - ξ_i * bStar := by rfl

/-- Generalized D-NEM linear payment rule `P_t^{\chi^*}(z) := \pi_t^*(g_{\mathcal{N}t}) \cdot z`.
-/
noncomputable def genDnemPayment (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS z : ℝ) : ℝ :=
  genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS * z

theorem genDnemPayment_def (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS z : ℝ) :
    genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS z =
      genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS * z := by rfl

/-- Optimal device consumption profile `d_{ik}^*(g_{\mathcal{N}t})` under Generalized D-NEM. -/
noncomputable def genDnemOptimalDemand (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) (i : ι) (k : κ) : ℝ :=
  optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
    (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)

theorem genDnemOptimalDemand_def (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) (i : ι) (k : κ) :
    genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i k =
      optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
        (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) := by rfl

theorem coalitionConsumption_genDnemOptimalDemand (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    coalitionConsumption S K
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) =
      coalitionThreshold S K dMin dMax f
        (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) := by
  rw [coalitionConsumption_def, coalitionThreshold_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [memberConsumption_def]; rfl

/-- Closed-form clamping decomposition of the five-zone myopic BESS scheduling policy. -/
theorem myopicBESSOutput_eq_min_add_max (fS : ℝ → ℝ) (γ τ ρ : ℝ) {bEffMin bEffMax : ℝ}
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    (hzz : genThresholdSigmaPlusZ fS γ ρ ≤ genThresholdSigmaMinusZ fS γ τ) (gS : ℝ) :
    myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS =
      max (-bEffMin) (min 0 (gS - genThresholdSigmaPlusZ fS γ ρ)) +
        min bEffMax (max 0 (gS - genThresholdSigmaMinusZ fS γ τ)) := by
  unfold myopicBESSOutput genThresholdSigmaPlus genThresholdSigmaPlusZ genThresholdSigmaMinusZ
    genThresholdSigmaMinus at *
  split_ifs with h1 h2 h3 h4
  · have ha : gS - fS (γ / ρ) ≤ -bEffMin := by linarith
    have hb : gS - fS (γ * τ) ≤ 0 := by linarith
    rw [min_eq_right (by linarith : gS - fS (γ / ρ) ≤ 0), max_eq_left ha, max_eq_left hb,
      min_eq_right hbMax, add_zero]
  · have ha1 : -bEffMin < gS - fS (γ / ρ) := by linarith
    have ha2 : gS - fS (γ / ρ) < 0 := by linarith
    have hb : gS - fS (γ * τ) ≤ 0 := by linarith
    rw [min_eq_right ha2.le, max_eq_right ha1.le, max_eq_left hb, min_eq_right hbMax, add_zero]
  · have ha : 0 ≤ gS - fS (γ / ρ) := by linarith
    have hb : gS - fS (γ * τ) ≤ 0 := by linarith
    rw [min_eq_left ha, max_eq_right (by linarith : -bEffMin ≤ 0),
      max_eq_left hb, min_eq_right hbMax, zero_add]
  · have ha : 0 ≤ gS - fS (γ / ρ) := by linarith
    have hb1 : 0 < gS - fS (γ * τ) := by linarith
    have hb2 : gS - fS (γ * τ) < bEffMax := by linarith
    rw [min_eq_left ha, max_eq_right (by linarith : -bEffMin ≤ 0),
      max_eq_right hb1.le, min_eq_right hb2.le, zero_add]
  · have ha : 0 ≤ gS - fS (γ / ρ) := by linarith
    have hb : bEffMax ≤ gS - fS (γ * τ) := by linarith
    rw [min_eq_left ha, max_eq_right (by linarith : -bEffMin ≤ 0),
      max_eq_right (hbMax.trans hb), min_eq_left hb, zero_add]

/-- The five-zone myopic BESS scheduling policy is monotonically non-decreasing (`Monotone`)
in `g_{\mathcal{N}t}` across all of `\mathbb{R}`. -/
theorem monotone_myopicBESSOutput (fS : ℝ → ℝ) (γ τ ρ : ℝ) {bEffMin bEffMax : ℝ}
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    (hzz : genThresholdSigmaPlusZ fS γ ρ ≤ genThresholdSigmaMinusZ fS γ τ) :
    Monotone (myopicBESSOutput fS γ τ ρ bEffMin bEffMax) := by
  intro g₁ g₂ hle
  rw [myopicBESSOutput_eq_min_add_max fS γ τ ρ hbMin hbMax hzz g₁,
    myopicBESSOutput_eq_min_add_max fS γ τ ρ hbMin hbMax hzz g₂]
  refine add_le_add (max_le_max_left _ (min_le_min_left _ (sub_le_sub_right hle _)))
    (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right hle _)))

/-- The five-zone myopic BESS scheduling policy is globally continuous on `\mathbb{R}`. -/
theorem continuous_myopicBESSOutput (fS : ℝ → ℝ) (γ τ ρ : ℝ) {bEffMin bEffMax : ℝ}
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    (hzz : genThresholdSigmaPlusZ fS γ ρ ≤ genThresholdSigmaMinusZ fS γ τ) :
    Continuous (myopicBESSOutput fS γ τ ρ bEffMin bEffMax) := by
  have hfun : myopicBESSOutput fS γ τ ρ bEffMin bEffMax =
      fun gS ↦ max (-bEffMin) (min 0 (gS - genThresholdSigmaPlusZ fS γ ρ)) +
        min bEffMax (max 0 (gS - genThresholdSigmaMinusZ fS γ τ)) :=
    funext (myopicBESSOutput_eq_min_add_max fS γ τ ρ hbMin hbMax hzz)
  rw [hfun]
  exact (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).add
    (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const)))

/-- The five-zone myopic BESS scheduling policy is Borel measurable on `\mathbb{R}`. -/
theorem measurable_myopicBESSOutput (fS : ℝ → ℝ) (γ τ ρ bEffMin bEffMax : ℝ) :
    Measurable (myopicBESSOutput fS γ τ ρ bEffMin bEffMax) := by
  unfold myopicBESSOutput
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.sub_const _) ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.sub_const _) measurable_const

/-- The seven-zone Generalized D-NEM community price `\pi_t^*(g_{\mathcal{N}t})` is Borel
measurable on `\mathbb{R}`. -/
theorem measurable_genDnemPrice {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) :
    Measurable (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f) :=
  (antitone_genDnemPrice hf_cont hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax).measurable

/-- Generalized D-NEM member demand equals `priceResponsiveDemand` evaluated at `genDnemPrice`
(`DNEM2_v2.tex` lines 96–98). -/
theorem genDnemOptimalDemand_eq_priceResponsiveDemand (S : Finset ι) (K : Finset κ)
    (πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      priceResponsiveDemand dMin dMax f
        (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) := by
  ext i k
  rw [genDnemOptimalDemand_def, priceResponsiveDemand_def]

/-- `genDnemOptimalDemand` forms a feasible device bundle for member `i`. -/
theorem isFeasibleBundle_genDnemOptimalDemand {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    {i : ι} (hd : ∀ k ∈ K, dMin i k ≤ dMax i k) (gS : ℝ) :
    IsFeasibleBundle K (dMin i) (dMax i)
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i) := by
  rw [genDnemOptimalDemand_eq_priceResponsiveDemand]
  exact isFeasibleBundle_priceResponsiveDemand hd _

/-- `genDnemOptimalDemand` forms a feasible coalition consumption profile. -/
theorem isFeasibleProfile_genDnemOptimalDemand {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f) (gS : ℝ) :
    IsFeasibleProfile S K dMin dMax
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS) := by
  rw [genDnemOptimalDemand_eq_priceResponsiveDemand]
  exact isFeasibleProfile_priceResponsiveDemand
    (fun _ hi _ hk ↦ (hreg.device hi hk).dMin_le_dMax) _

/-- For every community device `(i, k) \in S \times K`, `genDnemOptimalDemand` is Borel measurable
in aggregate generation `g_{\mathcal{N}t}`. -/
theorem measurable_genDnemOptimalDemand {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax)
    {i : ι} (hi : i ∈ S) {k : κ} (hk : k ∈ K) :
    Measurable (fun gS ↦
      genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i k) := by
  have hπ : πMinus ≤ πPlus := by
    obtain ⟨h1, h2, h3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
    exact h1.trans (h2.trans h3)
  have hclamp : ∀ y : ℝ, max πMinus (min y πPlus) ∈ Set.Icc πMinus πPlus := fun y ↦
    ⟨le_max_left _ _, max_le hπ (min_le_right _ _)⟩
  have hcont : Continuous fun y : ℝ ↦
      optimalDeviceDemand (dMin i k) (dMax i k) (f i k) (max πMinus (min y πPlus)) :=
    (continuousOn_optimalDeviceDemand (hf_cont i hi k hk)).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hclamp
  have hfun : (fun gS ↦
        genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i k) =
      fun gS ↦ optimalDeviceDemand (dMin i k) (dMax i k) (f i k)
        (max πMinus (min (genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
          πPlus)) := by
    ext gS
    have hmem := genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
    rw [genDnemOptimalDemand_def, min_eq_left hmem.2, max_eq_right hmem.1]
  rw [hfun]
  exact hcont.measurable.comp
    (measurable_genDnemPrice hf_cont hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax)

/-- Under Generalized D-NEM, `genDnemOptimalDemand` maximizes every member `i \in S`'s
lower-level surplus facing any modified effective generation `\hat{g}_i`
(`DNEM2_v2.tex` lines 96–98). -/
theorem isOptimalMemberBundle_genDnemOptimalDemand {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ : ℝ} (bEffMin bEffMax : ℝ)
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    {i : ι} (hi : i ∈ S) (gS gHat_i : ℝ) :
    IsOptimalMemberBundle K (dMin i) (dMax i) (U i)
      (genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS)
      gHat_i
      (genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS i) := by
  have hpay : genDnemPayment S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      fun z ↦ genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS * z :=
    funext fun z ↦ genDnemPayment_def S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS z
  rw [hpay, genDnemOptimalDemand_eq_priceResponsiveDemand]
  exact isOptimalMemberBundle_priceResponsiveDemand (fun _ hk ↦ hreg.device hi hk)
    (genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS) gHat_i

/-- Exact price reduction to Section IV-B D-NEM (`DNEM2_v2.tex` lines 96–98): when the coalition
threshold `f_{\mathcal{N}t}` is strictly decreasing on `[\pi^-, \pi^+]`, Generalized D-NEM at
aggregate generation `g_S` equals no-BESS D-NEM evaluated at the BESS-adjusted net generation
`g_S - b_{\mathcal{N}t}^*(g_S)`. -/
theorem genDnemPrice_eq_dnemPrice_sub_myopicBESSOutput {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hf_santi : StrictAntiOn (coalitionThreshold S K dMin dMax f) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) (gS : ℝ) :
    let fS := coalitionThreshold S K dMin dMax f
    genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      dnemPrice S K πPlus πMinus dMin dMax f
        (gS - myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS) := by
  intro fS
  obtain ⟨hπ1, hπ2, hπ3⟩ := salvagePrice_chain hτ0 hτ1 hρ0 hρ1 hγ0 hγ
  have hπ : πMinus ≤ πPlus := hπ1.trans (hπ2.trans hπ3)
  have hfS_anti : AntitoneOn fS (Set.Icc πMinus πPlus) :=
    antitoneOn_coalitionThreshold hf_anti
  obtain ⟨hΔσ, _, hzz, _, hσΔ⟩ :=
    genThresholds_chain hfS_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax
  rcases lt_or_ge gS (genThresholdDeltaPlus fS πPlus bEffMin) with hlt | hge
  · rw [genDnemPrice_of_lt_deltaPlus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f hlt,
      myopicBESSOutput_of_le_sigmaPlus fS γ τ ρ bEffMin bEffMax (hlt.le.trans hΔσ)]
    have hsub : gS - -bEffMin < fS πPlus := by
      rw [genThresholdDeltaPlus_def] at hlt; linarith
    exact (dnemPrice_of_lt hsub).symm
  · rcases le_or_gt gS (genThresholdDeltaMinus fS πMinus bEffMax) with hle | hgt
    · set p := genDnemPrice S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS
      set bStar := myopicBESSOutput fS γ τ ρ bEffMin bEffMax gS
      have hp_mem : p ∈ Set.Icc πMinus πPlus :=
        genDnemPrice_mem_Icc S K bEffMin bEffMax hτ0 hτ1 hρ0 hρ1 hγ0 hγ dMin dMax f gS
      have hbal : fS p + bStar = gS :=
        coalitionThreshold_genDnemPrice_of_mem_netZeroZone
          hf_cont hf_anti hτ0 hτ1 hρ0 hρ1 hγ0 hγ ⟨hge, hle⟩
      have hfp_eq : gS - bStar = fS p := by linarith
      have hfp_mem : fS p ∈ Set.Icc (fS πPlus) (fS πMinus) :=
        ⟨hfS_anti hp_mem ⟨hπ, le_rfl⟩ hp_mem.2, hfS_anti ⟨le_rfl, hπ⟩ hp_mem hp_mem.1⟩
      rw [hfp_eq, dnemPrice_of_mem_Icc hfp_mem]
      set q := netZeroPrice S K πPlus πMinus dMin dMax f (fS p)
      have hq_mem : q ∈ Set.Icc πMinus πPlus := netZeroPrice_mem_Icc hπ dMin dMax f (fS p)
      have hfq : fS q = fS p := coalitionThreshold_netZeroPrice hπ hf_cont hfp_mem
      exact (hf_santi.injOn hp_mem hq_mem hfq.symm)
    · rw [genDnemPrice_of_gt_deltaMinus S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f
          hbMin hbMax hΔσ hzz hσΔ hgt,
        myopicBESSOutput_of_ge_sigmaMinus fS γ τ ρ bEffMin bEffMax hbMin hbMax hzz
          (hσΔ.trans hgt.le)]
      have hsub : fS πMinus < gS - bEffMax := by
        rw [genThresholdDeltaMinus_def] at hgt; linarith
      exact (dnemPrice_of_gt (coalitionThreshold_le_of_le hπ hf_anti) hsub).symm

/-- Exact optimal consumption equivalence with Section IV-B D-NEM under modified effective
generation `\hat{g}_i = g_i - \xi_i b_{\mathcal{N}t}^*` (`DNEM2_v2.tex` lines 96–98). -/
theorem genDnemOptimalDemand_eq_dnemOptimalDemand_effectiveGeneration
    {S : Finset ι} {K : Finset κ}
    {πPlus πMinus γ τ ρ bEffMin bEffMax : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf_cont : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus))
    (hf_anti : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus))
    (hf_santi : StrictAntiOn (coalitionThreshold S K dMin dMax f) (Set.Icc πMinus πPlus))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus))
    (hbMin : 0 ≤ bEffMin) (hbMax : 0 ≤ bEffMax) {ξ : ι → ℝ} (hξ : ∑ i ∈ S, ξ i = 1)
    (g : ι → ℝ) :
    let gS := coalitionGeneration S g
    let bStar := myopicBESSOutput (coalitionThreshold S K dMin dMax f) γ τ ρ bEffMin bEffMax gS
    let gHat := fun i ↦ effectiveMemberGeneration (g i) (ξ i) bStar
    genDnemOptimalDemand S K πPlus πMinus γ τ ρ bEffMin bEffMax dMin dMax f gS =
      dnemOptimalDemand S K πPlus πMinus dMin dMax f (coalitionGeneration S gHat) := by
  intro gS bStar gHat
  have hgen : coalitionGeneration S gHat = gS - bStar := by
    rw [coalitionGeneration_def]
    have hsum : ∑ i ∈ S, effectiveMemberGeneration (g i) (ξ i) bStar =
        ∑ i ∈ S, (g i - ξ i * bStar) :=
      Finset.sum_congr rfl fun i _ ↦ effectiveMemberGeneration_def (g i) (ξ i) bStar
    rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ, one_mul,
      ← coalitionGeneration_def S g]
  rw [genDnemOptimalDemand_eq_priceResponsiveDemand, dnemOptimalDemand_eq_priceResponsiveDemand,
    hgen, genDnemPrice_eq_dnemPrice_sub_myopicBESSOutput hf_cont hf_anti hf_santi hτ0 hτ1 hρ0 hρ1
      hγ0 hγ hbMin hbMax gS]

end Papers.arxiv_2306_13677

end

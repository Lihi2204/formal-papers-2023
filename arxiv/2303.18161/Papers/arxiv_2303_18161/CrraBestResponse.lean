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

public import Papers.arxiv_2303_18161.Defs

import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2303_18161.DoublingTools
import Papers.arxiv_2303_18161.MomentTools
import Papers.arxiv_2303_18161.StochasticTools
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# CRRA Single-Agent Best-Response Verification and Doubling Separation

Develops the constant-strategy evaluation, single-agent verification theorems, and Girsanov
doubling-strategy separation results for Section 5 (`\label{sec:power}`) of `arXiv:2303.18161v2`:
1. **Closed-form constant evaluation**: evaluates `crraRelativePerformance`, `crraBochnerObjective`,
   and `crraObjective` at constant strategies (`crraRelativePerformance_const`,
   `crraObjective_const_one`, `crraObjective_const_ne_one`).
2. **Logarithmic and power best-response verification**: proves optimality and `P × dt`-a.e.
   uniqueness of `crraBestResponseConst`:
   - unconditionally over `IsAdmissibleStrategy` when `δ_i = 1` (`crraBestResponse_log_optimal`,
     `crraBestResponse_log_unique`) or whenever `1 ≤ δ_i ∨ 2 * α < n * σ²`
     (`crraBestResponse_optimal_of_admissible`, `crraBestResponse_unique_of_admissible`);
   - across all `δ_i > 0` over `IsExpQuadVarAdmissible`
     (`crraBestResponse_optimal_of_expQuadVarAdmissible`,
     `crraBestResponse_unique_of_expQuadVarAdmissible`).
3. **Girsanov doubling-strategy counterexample**: constructs an admissible strategy driven by
   `doublingStrategyProc WQ M.horizon K 1` strictly beating any constant strategy whenever
   `δ_i < 1` and `n * σ² ≤ 2 * α` (`crraBestResponse_not_optimal_of_admissible`).

## Main declarations

* `Papers.«arxiv-2303.18161».crraRelativePerformance_const`,
  `Papers.«arxiv-2303.18161».crraObjective_const_one`,
  `Papers.«arxiv-2303.18161».crraObjective_const_ne_one`
* `Papers.«arxiv-2303.18161».crraLogUtility_pos_lintegral_lt_top`,
  `Papers.«arxiv-2303.18161».crraBestResponse_log_optimal`,
  `Papers.«arxiv-2303.18161».crraBestResponse_log_unique`
* `Papers.«arxiv-2303.18161».crraBestResponse_optimal_of_expQuadVarAdmissible`,
  `Papers.«arxiv-2303.18161».crraBestResponse_unique_of_expQuadVarAdmissible`,
  `Papers.«arxiv-2303.18161».crraBestResponse_optimal_of_admissible`,
  `Papers.«arxiv-2303.18161».crraBestResponse_unique_of_admissible`,
  `Papers.«arxiv-2303.18161».crraBestResponse_not_optimal_of_admissible`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 5
  (`\label{sec:power}`): `\label{eq:dynamic_X_price_impact_fraction}`,
  `\label{eq:problem price impact power}`, and the best-response verification step of
  `\label{thm:price impact power constant}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Measurability and Constant-Strategy Evaluation -/

section ConstantEvaluation

private lemma aestronglyMeasurable_crraRelativePerformance {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    (hπ : ∀ j, IsAdmissibleStrategy M (π j)) (i : Fin M.numAgents) :
    AEStronglyMeasurable (crraRelativePerformance M Prm π i) M.prob := by
  have hi := aestronglyMeasurable_crraWealth M hπ i
  have hprod : AEStronglyMeasurable
      (fun ω ↦ ∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) M.prob :=
    Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦ aestronglyMeasurable_crraWealth M hπ j
  have hrpow : AEStronglyMeasurable
      (fun ω ↦ (∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) ^
        (-(Prm.concernWeight i / M.numAgents))) M.prob :=
    (Real.continuous_exp.measurable.comp
      (Real.measurable_log.mul_const (-(Prm.concernWeight i / M.numAgents)))).comp_aemeasurable
      hprod.aemeasurable |>.aestronglyMeasurable.congr (.of_forall fun ω ↦
      (Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ crraWealth_pos (hx j) π M.horizon ω)
        _).symm)
  exact show AEStronglyMeasurable (fun ω ↦ crraWealth M π i M.horizon ω *
      (∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) ^
        (-(Prm.concernWeight i / M.numAgents))) M.prob from hi.mul hrpow

private lemma aestronglyMeasurable_crraUtility_relPerf {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    (hπ : ∀ j, IsAdmissibleStrategy M (π j)) (i : Fin M.numAgents) :
    AEStronglyMeasurable (fun ω ↦
      crraUtility (Prm.riskTolerance i) (crraRelativePerformance M Prm π i ω)) M.prob := by
  have hrel := aestronglyMeasurable_crraRelativePerformance M Prm hx hπ i
  by_cases hδ : Prm.riskTolerance i = 1
  · simp only [crraUtility_def, hδ, ↓reduceIte]
    exact (Real.measurable_log.comp_aemeasurable hrel.aemeasurable).aestronglyMeasurable
  · simp only [crraUtility_def, hδ, ↓reduceIte]
    have hrpow : AEStronglyMeasurable (fun ω ↦
        (crraRelativePerformance M Prm π i ω) ^ ((Prm.riskTolerance i - 1) /
          Prm.riskTolerance i)) M.prob :=
      (Real.continuous_exp.measurable.comp
        (Real.measurable_log.mul_const _)).comp_aemeasurable
        hrel.aemeasurable |>.aestronglyMeasurable.congr (.of_forall fun ω ↦
        (Real.rpow_def_of_pos (crraRelativePerformance_pos hx Prm π i ω) _).symm)
    exact hrpow.const_mul _

private abbrev crraOtherSum {n : ℕ} (i : Fin n) (cOther : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, cOther j

private abbrev crraRelR0 {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) : ℝ :=
  M.initCapital i *
    (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / M.numAgents))

private abbrev crraRelQ {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω) : ℝ :=
  M.impact / M.numAgents - M.volatility ^ 2 / 2

private abbrev crraRelB {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) (otherSum : ℝ) : ℝ :=
  M.drift + (M.impact / M.numAgents) * (1 - Prm.concernWeight i / M.numAgents) * otherSum

private abbrev crraRelC0 {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (cOther : Fin M.numAgents → ℝ) : ℝ :=
  -(Prm.concernWeight i / M.numAgents) *
    (crraOtherSum i cOther * (M.drift + (M.impact / M.numAgents) * crraOtherSum i cOther) -
      (1 / 2) * M.volatility ^ 2 * ∑ j ∈ Finset.univ.erase i, cOther j ^ 2)

private lemma crraRelativePerformance_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    crraRelativePerformance M Prm (Function.update other i π_i) i =ᵐ[M.prob] fun ω ↦
      crraRelR0 M Prm i * Real.exp (crraRelC0 M Prm i cOther * (M.horizon : ℝ) +
        crraRelB M Prm i (crraOtherSum i cOther) *
          (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
        crraRelQ M * itoQuadVar π_i M.horizon ω +
        M.volatility * M.isFilteredPreBrownian.localItoIntegral π_i M.horizon ω -
        M.volatility * (Prm.concernWeight i / M.numAgents) * crraOtherSum i cOther *
          M.brownian M.horizon ω) := by
  let otherSum := crraOtherSum i cOther
  have := M.isProbabilityMeasure
  let π := Function.update other i π_i
  have h1_loc : LocallyBrownianIntegrable M.filtration M.prob (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  have hStoch_j (j : Fin M.numAgents) :
      M.isFilteredPreBrownian.stochasticExp
        (fun _ _ ↦ M.volatility * cOther j) M.horizon =ᵐ[M.prob] fun ω ↦
        Real.exp (M.volatility * cOther j * M.brownian M.horizon ω -
          (1 / 2) * (M.volatility * cOther j) ^ 2 * (M.horizon : ℝ)) := by
    filter_upwards [(M.isFilteredPreBrownian.stochasticExp_const_indist M.ae_continuous_brownian
      (M.volatility * cOther j)).ae_eq_eval M.horizon] with ω hse
    rw [hse, exponentialMartingale_def]; congr 1; ring
  filter_upwards [ae_all_iff.mpr hStoch_j,
    (M.isFilteredPreBrownian.localItoIntegral_const_mul_indist M.ae_continuous_brownian
      M.volatility hπ_i).ae_eq_eval M.horizon,
    hπ_i.ae_integrableOn_sq, hπ_i.ae_integrableOn_mul h1_loc]
    with ω hSj hI_i hsq_i h1_i
  have hπ_int : IntegrableOn (fun s ↦ π_i s ω) (Set.Ioc 0 M.horizon) nnvolume := by
    simpa only [mul_one] using h1_i M.horizon
  have hmean (s : ℝ≥0) : meanStrategy π s ω = (π_i s ω + otherSum) / M.numAgents := by
    rw [meanStrategy_apply,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ π j s ω) (Finset.mem_univ i)]
    have hsum : ∑ j ∈ Finset.univ.erase i, π j s ω = otherSum :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [π, Function.update_of_ne (Finset.ne_of_mem_erase hj),
          hOther j (Finset.ne_of_mem_erase hj)]
    simp only [π, Function.update_self, hsum]
  have hwealth_j {j : Fin M.numAgents} (hj : j ∈ Finset.univ.erase i) :
      crraWealth M π j M.horizon ω = M.initCapital j * Real.exp
        (cOther j * (M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
          cOther j * (M.impact / M.numAgents) * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
          M.volatility * cOther j * M.brownian M.horizon ω -
          (1 / 2) * (M.volatility * cOther j) ^ 2 * (M.horizon : ℝ)) := by
    have hjne := Finset.ne_of_mem_erase hj
    have hπj : π j = fun _ _ ↦ cOther j := by
      simpa only [π, Function.update_of_ne hjne] using hOther j hjne
    let a0 := cOther j * (M.drift + (M.impact / M.numAgents) * otherSum)
    let a1 := cOther j * (M.impact / M.numAgents)
    have hdr_pt (s : ℝ≥0) : π j s ω * (M.drift + M.impact * meanStrategy π s ω) =
        a0 + a1 * π_i s ω := by simp only [hπj, hmean, a0, a1]; ring
    have ha0_int : IntegrableOn (fun _ ↦ a0) (Set.Ioc 0 M.horizon) nnvolume :=
      integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hdr_int : ∫ s in Set.Ioc 0 M.horizon,
        π j s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume =
        a0 * (M.horizon : ℝ) + a1 * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) := by
      simp_rw [hdr_pt]
      rw [integral_add ha0_int (hπ_int.const_mul a1), setIntegral_const, smul_eq_mul,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, integral_const_mul]
      ring
    rw [crraWealth_apply, hdr_int, show (fun s ω' ↦ M.volatility * π j s ω') =
      fun _ _ ↦ M.volatility * cOther j from by ext s ω'; simp [hπj], hSj j, mul_assoc,
      ← Real.exp_add]
    congr 2; dsimp only [a0, a1]; ring
  have hprod_j :
      (∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) ^
        (-(Prm.concernWeight i / M.numAgents)) =
      (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / M.numAgents)) *
        Real.exp (-(Prm.concernWeight i / M.numAgents) *
          (otherSum * (M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
            otherSum * (M.impact / M.numAgents) * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
            M.volatility * otherSum * M.brownian M.horizon ω -
            (1 / 2) * M.volatility ^ 2 * (∑ j ∈ Finset.univ.erase i, cOther j ^ 2) *
              (M.horizon : ℝ))) := by
    have hprod_eq : ∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω =
        (∏ j ∈ Finset.univ.erase i, M.initCapital j) *
          Real.exp (∑ j ∈ Finset.univ.erase i,
            (cOther j * (M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
              cOther j * (M.impact / M.numAgents) *
                (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
              M.volatility * cOther j * M.brownian M.horizon ω -
              (1 / 2) * (M.volatility * cOther j) ^ 2 * (M.horizon : ℝ))) := by
      rw [Finset.prod_congr rfl fun j hj ↦ hwealth_j hj, Finset.prod_mul_distrib, Real.exp_sum]
    have hsum_eq : (∑ j ∈ Finset.univ.erase i,
        (cOther j * (M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
          cOther j * (M.impact / M.numAgents) * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
          M.volatility * cOther j * M.brownian M.horizon ω -
          (1 / 2) * (M.volatility * cOther j) ^ 2 * (M.horizon : ℝ))) =
        otherSum * (M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
          otherSum * (M.impact / M.numAgents) * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
          M.volatility * otherSum * M.brownian M.horizon ω -
          (1 / 2) * M.volatility ^ 2 * (∑ j ∈ Finset.univ.erase i, cOther j ^ 2) *
            (M.horizon : ℝ) := by
      have hterm (j : Fin M.numAgents) :
          cOther j * (M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
            cOther j * (M.impact / M.numAgents) * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
            M.volatility * cOther j * M.brownian M.horizon ω -
            (1 / 2) * (M.volatility * cOther j) ^ 2 * (M.horizon : ℝ) =
          cOther j * ((M.drift + (M.impact / M.numAgents) * otherSum) * (M.horizon : ℝ) +
            (M.impact / M.numAgents) * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
            M.volatility * M.brownian M.horizon ω) +
            (-(1 / 2) * M.volatility ^ 2 * (M.horizon : ℝ)) * cOther j ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [otherSum]; ring
    rw [hprod_eq, Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ (hx j).le) (Real.exp_pos _).le,
      ← Real.exp_mul, hsum_eq, mul_comm _ (-(Prm.concernWeight i / M.numAgents))]
  have hwealth_i : crraWealth M π i M.horizon ω = M.initCapital i * Real.exp
      ((M.drift + (M.impact / M.numAgents) * otherSum) *
        (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
        (M.impact / M.numAgents - M.volatility ^ 2 / 2) * itoQuadVar π_i M.horizon ω +
        M.volatility * M.isFilteredPreBrownian.localItoIntegral π_i M.horizon ω) := by
    let b1 := M.drift + (M.impact / M.numAgents) * otherSum
    let b2 := M.impact / M.numAgents
    have hdr_pt (s : ℝ≥0) : π i s ω * (M.drift + M.impact * meanStrategy π s ω) =
        b1 * π_i s ω + b2 * (π_i s ω) ^ 2 := by
      simp only [hmean, π, Function.update_self, b1, b2]; ring
    have hdr_int : ∫ s in Set.Ioc 0 M.horizon,
        π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume =
        b1 * (∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume) +
          b2 * itoQuadVar π_i M.horizon ω := by
      simp_rw [hdr_pt]
      rw [integral_add (hπ_int.const_mul b1) ((hsq_i M.horizon).const_mul b2),
        integral_const_mul, integral_const_mul, itoQuadVar_apply]
    have hse_i : M.isFilteredPreBrownian.stochasticExp (fun s ω' ↦ M.volatility * π i s ω')
        M.horizon ω = Real.exp
          (M.volatility * M.isFilteredPreBrownian.localItoIntegral π_i M.horizon ω -
            (1 / 2) * M.volatility ^ 2 * itoQuadVar π_i M.horizon ω) := by
      rw [show (fun s ω' ↦ M.volatility * π i s ω') = fun s ω' ↦ M.volatility * π_i s ω' from by
          ext s ω'; simp [π],
        M.isFilteredPreBrownian.stochasticExp_apply, hI_i, itoQuadVar_const_mul]
      congr 1; ring
    rw [crraWealth_apply, hdr_int, hse_i, mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [b1, b2]; ring
  rw [crraRelativePerformance_apply, hwealth_i, hprod_j, mul_mul_mul_comm, ← Real.exp_add]
  congr 2; dsimp only [otherSum, crraRelR0, crraRelB, crraRelC0, crraRelQ, crraOtherSum]; ring

/-- Closed-form a.e. evaluation of `crraRelativePerformance` when player `i` plays a constant
fraction `a` and all other investors play constants `cOther j`. -/
theorem crraRelativePerformance_const {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (a : ℝ) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let r₀ := M.initCapital i *
      (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / M.numAgents))
    let Qcoeff := M.impact / M.numAgents - M.volatility ^ 2 / 2
    let B := M.drift + (M.impact / M.numAgents) * (1 - Prm.concernWeight i / M.numAgents) *
      otherSum
    let C₀ := -(Prm.concernWeight i / M.numAgents) *
      (otherSum * (M.drift + (M.impact / M.numAgents) * otherSum) -
        (1 / 2) * M.volatility ^ 2 * ∑ j ∈ Finset.univ.erase i, cOther j ^ 2)
    crraRelativePerformance M Prm (Function.update other i (fun _ _ ↦ a)) i =ᵐ[M.prob] fun ω ↦
      r₀ * Real.exp ((Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ) +
        M.volatility * (a - (Prm.concernWeight i / M.numAgents) * otherSum) *
          M.brownian M.horizon ω) := by
  intro otherSum r₀ Qcoeff B C₀
  filter_upwards [crraRelativePerformance_admissible M Prm hx hOther
      (isAdmissibleStrategy_const M a),
    (M.isFilteredPreBrownian.localItoIntegral_const_indist M.ae_continuous_brownian
      (ξ := fun _ ↦ a) stronglyMeasurable_const).ae_eq_eval M.horizon,
    M.isFilteredPreBrownian.eval_zero_ae_eq_zero] with ω hrel hI hW0
  have ha_int : ∫ _ in Set.Ioc 0 M.horizon, a ∂nnvolume = a * (M.horizon : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm]
  have hqv : itoQuadVar (fun _ (_ : Ω) ↦ a) M.horizon ω = a ^ 2 * (M.horizon : ℝ) := by
    rw [itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, mul_comm]
  rw [hrel, ha_int, hqv, hI, hW0, sub_zero]
  congr 2; dsimp only [Qcoeff, B, C₀]; ring

/-- Integrability and exact evaluation of `crraBochnerObjective` and `crraObjective` at a constant
strategy `a` in the logarithmic case `Prm.riskTolerance i = 1`. -/
theorem crraObjective_const_one {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i = 1) (a : ℝ) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let logR₀ := Real.log (M.initCapital i *
    (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / M.numAgents)))
  let Qcoeff := M.impact / M.numAgents - M.volatility ^ 2 / 2
  let B := M.drift + (M.impact / M.numAgents) * (1 - Prm.concernWeight i / M.numAgents) * otherSum
  let C₀ := -(Prm.concernWeight i / M.numAgents) *
    (otherSum * (M.drift + (M.impact / M.numAgents) * otherSum) -
      (1 / 2) * M.volatility ^ 2 * ∑ j ∈ Finset.univ.erase i, cOther j ^ 2)
  let val := logR₀ + (Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ)
  Integrable (fun ω ↦ crraUtility (Prm.riskTolerance i)
      (crraRelativePerformance M Prm (Function.update other i (fun _ _ ↦ a)) i ω)) M.prob ∧
    crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) = val ∧
    crraObjective M Prm i (Function.update other i (fun _ _ ↦ a)) = (val : EReal) := by
  intro otherSum logR₀ Qcoeff B C₀ val
  have hr₀_pos : 0 < crraRelR0 M Prm i := mul_pos (hx i)
    (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hx j) _)
  let A_lin := logR₀ + (Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ)
  let B_lin := M.volatility * (a - (Prm.concernWeight i / M.numAgents) * otherSum)
  have hAe : (fun ω ↦ crraUtility (Prm.riskTolerance i)
      (crraRelativePerformance M Prm (Function.update other i (fun _ _ ↦ a)) i ω)) =ᵐ[M.prob]
      fun ω ↦ A_lin + B_lin * M.brownian M.horizon ω := by
    filter_upwards [crraRelativePerformance_const M Prm hx hOther a] with ω hω
    rw [hω, crraUtility_apply, ite_eq_left hδ, Real.log_mul hr₀_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    dsimp only [A_lin, B_lin, logR₀]; ring
  have hint := (integrable_linear_brownian M.isFilteredPreBrownian M.horizon A_lin B_lin).congr
    hAe.symm
  have hboch : crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) = val := by
    rw [crraBochnerObjective_def, integral_congr_ae hAe,
      integral_linear_brownian M.isFilteredPreBrownian M.horizon A_lin B_lin]
  exact ⟨hint, hboch, (crraObjective_eq_of_integrable _ _ _ _ hint).trans (by rw [hboch])⟩

/-- Integrability and exact evaluation of `crraBochnerObjective` and `crraObjective` at a constant
strategy `a` in the power case `Prm.riskTolerance i ≠ 1`. -/
theorem crraObjective_const_ne_one {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i ≠ 1) (a : ℝ) :
    let δ := Prm.riskTolerance i
    let p := (δ - 1) / δ
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let r₀ := M.initCapital i *
      (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / M.numAgents))
    let Qcoeff := M.impact / M.numAgents - M.volatility ^ 2 / 2
    let B := M.drift + (M.impact / M.numAgents) * (1 - Prm.concernWeight i / M.numAgents) *
      otherSum
    let C₀ := -(Prm.concernWeight i / M.numAgents) *
      (otherSum * (M.drift + (M.impact / M.numAgents) * otherSum) -
        (1 / 2) * M.volatility ^ 2 * ∑ j ∈ Finset.univ.erase i, cOther j ^ 2)
    let val := (δ / (δ - 1)) * r₀ ^ p *
      Real.exp (p * (Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ) +
        (p * M.volatility * (a - (Prm.concernWeight i / M.numAgents) * otherSum)) ^ 2 *
          (M.horizon : ℝ) / 2)
    Integrable (fun ω ↦ crraUtility (Prm.riskTolerance i)
        (crraRelativePerformance M Prm (Function.update other i (fun _ _ ↦ a)) i ω)) M.prob ∧
      crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) = val ∧
      crraObjective M Prm i (Function.update other i (fun _ _ ↦ a)) = (val : EReal) := by
  intro δ p otherSum r₀ Qcoeff B C₀ val
  have hr₀_pos : 0 < r₀ := mul_pos (hx i)
    (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hx j) _)
  let A_exp := p * (Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ)
  let B_exp := p * M.volatility * (a - (Prm.concernWeight i / M.numAgents) * otherSum)
  have hAe : (fun ω ↦ crraUtility (Prm.riskTolerance i)
      (crraRelativePerformance M Prm (Function.update other i (fun _ _ ↦ a)) i ω)) =ᵐ[M.prob]
      fun ω ↦ ((δ / (δ - 1)) * r₀ ^ p) * Real.exp (A_exp + B_exp * M.brownian M.horizon ω) := by
    filter_upwards [crraRelativePerformance_const M Prm hx hOther a] with ω hω
    rw [hω, crraUtility_apply, ite_eq_right hδ, Real.mul_rpow hr₀_pos.le (Real.exp_pos _).le,
      ← Real.exp_mul, mul_assoc ((δ / (δ - 1)))]
    refine congrArg (fun x ↦ (δ / (δ - 1)) * (r₀ ^ p * Real.exp x)) ?_
    dsimp only [δ, p, A_exp, B_exp, Qcoeff, B, C₀, otherSum]; ring
  have hint := ((integrable_exp_linear_brownian M.isFilteredPreBrownian M.horizon A_exp
    B_exp).const_mul ((δ / (δ - 1)) * r₀ ^ p)).congr hAe.symm
  have hboch : crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) = val := by
    rw [crraBochnerObjective_def, integral_congr_ae hAe, integral_const_mul,
      integral_exp_linear_brownian M.isFilteredPreBrownian M.horizon A_exp B_exp]
  exact ⟨hint, hboch, (crraObjective_eq_of_integrable _ _ _ _ hint).trans (by rw [hboch])⟩

end ConstantEvaluation

/-! ### 2. Best-Response Verification and Doubling-Strategy Separation -/

section BestResponseVerification

private lemma crraRelativePerformance_shift {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (a : ℝ) {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ π_i t ω - a
    crraRelativePerformance M Prm (Function.update other i π_i) i =ᵐ[M.prob] fun ω ↦
      crraRelR0 M Prm i * Real.exp ((crraRelQ M * a ^ 2 +
          crraRelB M Prm i (crraOtherSum i cOther) * a + crraRelC0 M Prm i cOther) *
          (M.horizon : ℝ) +
        (2 * crraRelQ M * a + crraRelB M Prm i (crraOtherSum i cOther)) *
          (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) +
        crraRelQ M * itoQuadVar ψ M.horizon ω +
        M.volatility * M.isFilteredPreBrownian.localItoIntegral ψ M.horizon ω +
        M.volatility * (a - (Prm.concernWeight i / M.numAgents) * crraOtherSum i cOther) *
          M.brownian M.horizon ω) := by
  intro ψ
  have := M.isProbabilityMeasure
  have hconst_loc (x : ℝ) : LocallyBrownianIntegrable M.filtration M.prob (fun _ _ ↦ x) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  have hψ_loc : LocallyBrownianIntegrable M.filtration M.prob ψ := hπ_i.sub (hconst_loc a)
  filter_upwards [crraRelativePerformance_admissible M Prm hx hOther hπ_i,
    (M.isFilteredPreBrownian.localItoIntegral_add_indist M.ae_continuous_brownian
      (hconst_loc a) hψ_loc).ae_eq_eval M.horizon,
    (M.isFilteredPreBrownian.localItoIntegral_const_indist M.ae_continuous_brownian
      (ξ := fun _ ↦ a) stronglyMeasurable_const).ae_eq_eval M.horizon,
    M.isFilteredPreBrownian.eval_zero_ae_eq_zero,
    hψ_loc.ae_integrableOn_sq, hψ_loc.ae_integrableOn_mul (hconst_loc 1)]
    with ω hrel hadd hconst hW0 hψsq hψ1
  have hψ_int : IntegrableOn (fun s ↦ ψ s ω) (Set.Ioc 0 M.horizon) nnvolume := by
    simpa only [mul_one] using hψ1 M.horizon
  have ha_int : IntegrableOn (fun _ ↦ a) (Set.Ioc 0 M.horizon) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have ha2_int : IntegrableOn (fun _ ↦ a ^ 2) (Set.Ioc 0 M.horizon) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hπ_eq (s : ℝ≥0) : π_i s ω = a + ψ s ω := by simp [ψ]
  have hπ_int_eq : ∫ s in Set.Ioc 0 M.horizon, π_i s ω ∂nnvolume =
      a * (M.horizon : ℝ) + ∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume := by
    simp_rw [hπ_eq]
    rw [integral_add ha_int hψ_int, setIntegral_const, smul_eq_mul, Measure.real_def,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]
  have hsq_eq (s : ℝ≥0) : (π_i s ω) ^ 2 = (a ^ 2 + (2 * a) * ψ s ω) + (ψ s ω) ^ 2 := by
    simp only [ψ]; ring
  have hqv_eq : itoQuadVar π_i M.horizon ω =
      a ^ 2 * (M.horizon : ℝ) + 2 * a * (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) +
        itoQuadVar ψ M.horizon ω := by
    have h12 : IntegrableOn (fun s ↦ a ^ 2 + 2 * a * ψ s ω) (Set.Ioc 0 M.horizon) nnvolume :=
      ha2_int.add (hψ_int.const_mul (2 * a))
    rw [itoQuadVar_apply]; simp_rw [hsq_eq]
    rw [integral_add h12 (hψsq M.horizon), integral_add ha2_int (hψ_int.const_mul (2 * a)),
      setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, integral_const_mul, itoQuadVar_apply]; ring
  have hito_eq : M.isFilteredPreBrownian.localItoIntegral π_i M.horizon ω =
      a * M.brownian M.horizon ω + M.isFilteredPreBrownian.localItoIntegral ψ M.horizon ω := by
    have heq : π_i = (fun _ _ ↦ a) + ψ := by ext t ω'; simp [ψ]
    conv_lhs => rw [heq]; rw [hadd]
    dsimp only [Pi.add_apply]; rw [hconst, hW0, sub_zero]
  rw [hrel, hπ_int_eq, hqv_eq, hito_eq]; congr 2; ring

private lemma crraBestResponse_log_core {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i = 1)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let cOpt := crraBestResponseConst M Prm i otherSum
    (crraObjective M Prm i (Function.update other i π_i) ≤
        crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt))) ∧
      (crraObjective M Prm i (Function.update other i π_i) =
          crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt)) →
        ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)), π_i s ω = cOpt) ∧
      (∫⁻ ω, ENNReal.ofReal (crraUtility (Prm.riskTolerance i)
          (crraRelativePerformance M Prm (Function.update other i π_i) i ω)) ∂M.prob < ⊤) := by
  intro otherSum cOpt
  have := M.isProbabilityMeasure
  let n : ℝ := M.numAgents
  let Qcoeff := M.impact / n - M.volatility ^ 2 / 2
  let B := M.drift + (M.impact / n) * (1 - Prm.concernWeight i / n) * otherSum
  let cLog := (n * M.volatility ^ 2 - 2 * M.impact) / (n * M.volatility ^ 2)
  have hcLog_pos : 0 < cLog := div_pos (by simpa only [hδ, one_mul, mul_one] using hBound)
    (mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos))
  have hcLogσ_ne : cLog * M.volatility ≠ 0 := mul_ne_zero hcLog_pos.ne' M.volatility_ne_zero
  let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ π_i t ω - cOpt
  have hconst_loc (a : ℝ) : LocallyBrownianIntegrable M.filtration M.prob (fun _ _ ↦ a) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  have hψ_loc : LocallyBrownianIntegrable M.filtration M.prob ψ := hπ_i.sub (hconst_loc cOpt)
  have hψ_mul_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun t ω ↦ (cLog * M.volatility) * ψ t ω) := hψ_loc.const_mul (cLog * M.volatility)
  let Z := M.isFilteredPreBrownian.stochasticExp (fun t ω ↦ (cLog * M.volatility) * ψ t ω)
    M.horizon
  have hZ_int : Integrable Z M.prob :=
    (M.isFilteredPreBrownian.supermartingale_stochasticExp M.ae_continuous_brownian
      hψ_mul_loc).integrable M.horizon
  have hZ_pos : ∀ᵐ ω ∂M.prob, 0 < Z ω :=
    .of_forall fun ω ↦ M.isFilteredPreBrownian.stochasticExp_pos _ M.horizon ω
  have hZ_le : ∫ ω, Z ω ∂M.prob ≤ 1 :=
    M.isFilteredPreBrownian.integral_stochasticExp_le_one M.ae_continuous_brownian hψ_mul_loc
      M.horizon
  let g : Ω → ℝ := fun ω ↦ crraUtility (Prm.riskTolerance i)
    (crraRelativePerformance M Prm (Function.update other i (fun _ _ ↦ cOpt)) i ω)
  let fg : Ω → ℝ := fun ω ↦ crraUtility (Prm.riskTolerance i)
    (crraRelativePerformance M Prm (Function.update other i π_i) i ω)
  let f : Ω → ℝ := fun ω ↦ fg ω - g ω
  have hg_int : Integrable g M.prob := (crraObjective_const_one M Prm hx hOther hδ cOpt).1
  have hupd_adm : ∀ j, IsAdmissibleStrategy M (Function.update other i π_i j) := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simpa only [Function.update_self] using hπ_i
    · rw [Function.update_of_ne hij, hOther j hij]; exact isAdmissibleStrategy_const M _
  have hf_asm : AEStronglyMeasurable f M.prob :=
    (aestronglyMeasurable_crraUtility_relPerf M Prm hx hupd_adm i).sub hg_int.aestronglyMeasurable
  have hlin0 : 2 * Qcoeff * cOpt + B = 0 := by
    have hD_ne : (M.numAgents : ℝ) * M.volatility ^ 2 - 2 * M.impact ≠ 0 := by
      simpa only [hδ, one_mul, mul_one] using hBound.ne'
    dsimp only [Qcoeff, B, cOpt, n]; rw [crraBestResponseConst_def]
    rw [hδ, mul_one, mul_one, sub_self, mul_zero, sub_zero]
    field_simp [M.numAgents_coe_ne_zero, hD_ne]; ring
  have hrel : ∀ᵐ ω ∂M.prob, cLog * f ω = Real.log (Z ω) := by
    filter_upwards [crraRelativePerformance_shift M Prm hx hOther cOpt hπ_i,
      crraRelativePerformance_const M Prm hx hOther cOpt,
      (M.isFilteredPreBrownian.localItoIntegral_const_mul_indist M.ae_continuous_brownian
        (cLog * M.volatility) hψ_loc).ae_eq_eval M.horizon] with ω hrel_π hrel_c hcmul
    have hr₀_pos : 0 < M.initCapital i *
        (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / M.numAgents)) :=
      mul_pos (hx i) (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hx j) _)
    have hf_eq : f ω = M.volatility * M.isFilteredPreBrownian.localItoIntegral ψ M.horizon ω +
        Qcoeff * itoQuadVar ψ M.horizon ω := by
      simp only [f, fg, g, crraUtility_apply, hδ, ↓reduceIte]
      rw [hrel_π, hrel_c, Real.log_mul hr₀_pos.ne' (Real.exp_pos _).ne',
        Real.log_mul hr₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      rw [show (fun t ω' ↦ π_i t ω' - cOpt) = ψ from rfl]
      dsimp only [Qcoeff, B, n, otherSum] at hlin0 ⊢
      linear_combination (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) * hlin0
    have hZ_eq : Real.log (Z ω) = cLog * M.volatility *
        M.isFilteredPreBrownian.localItoIntegral ψ M.horizon ω -
        (1 / 2) * (cLog * M.volatility) ^ 2 * itoQuadVar ψ M.horizon ω := by
      dsimp only [Z]; rw [M.isFilteredPreBrownian.stochasticExp_apply, Real.log_exp, hcmul,
        itoQuadVar_const_mul]; ring
    have hqc : -(1 / 2) * (cLog * M.volatility) ^ 2 = cLog * Qcoeff := by
      dsimp only [cLog, Qcoeff, n]
      field_simp [M.numAgents_coe_ne_zero, M.volatility_ne_zero]; ring
    rw [hf_eq, hZ_eq]; linear_combination -itoQuadVar ψ M.horizon ω * hqc
  have hf_bound := erealIntegral_le_zero_of_mul_eq_log hcLog_pos hZ_int hZ_pos hZ_le hf_asm hrel
  have hf_pos : ∫⁻ ω, ENNReal.ofReal (f ω) ∂M.prob < ⊤ := by
    have hmax_int : Integrable (fun ω ↦ cLog⁻¹ * max 0 (Z ω - 1)) M.prob := by
      refine ((hZ_int.abs.add (integrable_const 1)).const_mul cLog⁻¹).mono' ?_ ?_
      · exact ((measurable_const.sup
            (continuous_id.sub continuous_const).measurable).comp_aemeasurable
          hZ_int.aemeasurable).aestronglyMeasurable.const_mul cLog⁻¹
      · refine .of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_pos.mpr hcLog_pos).le
          (le_max_left _ _))]
        simp only [Pi.add_apply]
        exact mul_le_mul_of_nonneg_left (max_le (by positivity)
          (by linarith [le_abs_self (Z ω)])) (inv_pos.mpr hcLog_pos).le
    have hle : ∫⁻ ω, ENNReal.ofReal (f ω) ∂M.prob ≤
        ∫⁻ ω, ENNReal.ofReal (cLog⁻¹ * max 0 (Z ω - 1)) ∂M.prob := by
      refine lintegral_mono_ae ?_
      filter_upwards [hZ_pos, hrel] with ω hpos heq
      refine ENNReal.ofReal_le_ofReal ?_
      calc f ω = cLog⁻¹ * Real.log (Z ω) := by rw [← heq, inv_mul_cancel_left₀ hcLog_pos.ne']
        _ ≤ cLog⁻¹ * (Z ω - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos)
          (inv_pos.mpr hcLog_pos).le
        _ ≤ cLog⁻¹ * max 0 (Z ω - 1) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.mpr hcLog_pos).le
    refine hle.trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hmax_int
      (.of_forall fun _ ↦ mul_nonneg (inv_pos.mpr hcLog_pos).le (le_max_left _ _))]
    exact ENNReal.ofReal_lt_top
  have hadd_eq : crraObjective M Prm i (Function.update other i π_i) =
      erealIntegral M.prob f +
        crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt)) := by
    rw [crraObjective_def, show (fun ω ↦ crraUtility (Prm.riskTolerance i)
          (crraRelativePerformance M Prm (Function.update other i π_i) i ω)) = f + g from
        funext fun ω ↦ by simp [f, fg, g],
      erealIntegral_add_integrable_of_lintegral_pos_lt_top hf_asm hf_pos hg_int,
      crraObjective_def, erealIntegral_eq_integral hg_int]
  rw [hadd_eq]
  have hc_val : crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt)) =
      ((∫ ω, g ω ∂M.prob : ℝ) : EReal) := erealIntegral_eq_integral hg_int
  have hfg_pos : ∫⁻ ω, ENNReal.ofReal (fg ω) ∂M.prob < ⊤ := by
    have hg_pos : ∫⁻ ω, ENNReal.ofReal (g ω) ∂M.prob < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self (g ω)).trans_eq (Real.norm_eq_abs _).symm))
        ((hasFiniteIntegral_iff_norm g).mp hg_int.hasFiniteIntegral)
    have hle : ∫⁻ ω, ENNReal.ofReal (fg ω) ∂M.prob ≤
        ∫⁻ ω, (ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) ∂M.prob :=
      lintegral_mono fun ω ↦ by
        have hpt : fg ω ≤ max 0 (f ω) + max 0 (g ω) := by
          dsimp [f]; linarith [le_max_right 0 (fg ω - g ω), le_max_right 0 (g ω)]
        calc ENNReal.ofReal (fg ω)
            ≤ ENNReal.ofReal (max 0 (f ω) + max 0 (g ω)) := ENNReal.ofReal_le_ofReal hpt
          _ = ENNReal.ofReal (max 0 (f ω)) + ENNReal.ofReal (max 0 (g ω)) :=
              ENNReal.ofReal_add (le_max_left 0 _) (le_max_left 0 _)
          _ = ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω) := by
              simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, sup_of_le_right]
    exact hle.trans_lt ((lintegral_add_left'
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_asm.aemeasurable) _) ▸
      ENNReal.add_lt_top.mpr ⟨hf_pos, hg_pos⟩)
  refine ⟨by simpa only [zero_add] using add_le_add hf_bound.1 le_rfl, fun heq ↦ ?_, hfg_pos⟩
  rw [hc_val] at heq
  have hf0 : erealIntegral M.prob f = 0 := by
    by_cases hbot : erealIntegral M.prob f = ⊥
    · rw [hbot, EReal.bot_add] at heq; exact absurd heq (EReal.bot_ne_coe _)
    by_cases htop : erealIntegral M.prob f = ⊤
    · exact absurd (htop ▸ hf_bound.1) (by simp)
    have hcoe : erealIntegral M.prob f = ((erealIntegral M.prob f).toReal : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    rw [hcoe, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    rw [hcoe, show (erealIntegral M.prob f).toReal = 0 by linarith, EReal.coe_zero]
  exact (stochasticExp_const_mul_eq_one_ae_zero M.isFilteredPreBrownian M.ae_continuous_brownian
    hψ_loc hcLogσ_ne (hf_bound.2 hf0)).mono fun ω hω ↦ hω.mono fun s hs ↦ sub_eq_zero.mp hs

/-- **Logarithmic best-response optimality (`δ_i = 1`)**: when `0 < n * σ² - 2 * α` and all
initial capitals are positive, `crraBestResponseConst` maximizes `crraObjective` over ALL
`IsAdmissibleStrategy` (`LocallyBrownianIntegrable`). -/
theorem crraBestResponse_log_optimal {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i = 1)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    crraObjective M Prm i (Function.update other i π_i) ≤
      crraObjective M Prm i
        (Function.update other i (fun _ _ ↦ crraBestResponseConst M Prm i otherSum)) :=
  (crraBestResponse_log_core M Prm hx hOther hδ hBound hπ_i).1

/-- **Logarithmic best-response uniqueness (`δ_i = 1`)**: any admissible strategy attaining the
optimal logarithmic objective agrees with `crraBestResponseConst` `P × dt`-a.e. on `(0, T]`. -/
theorem crraBestResponse_log_unique {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i = 1)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i)
    (hopt : crraObjective M Prm i (Function.update other i π_i) = crraObjective M Prm i
      (Function.update other i (fun _ _ ↦
        crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, cOther j)))) :
    ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)),
      π_i s ω = crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, cOther j) :=
  (crraBestResponse_log_core M Prm hx hOther hδ hBound hπ_i).2.1 hopt

/-- Under logarithmic CRRA utility (`δ_i = 1`) and `0 < n * σ² - 2 * δ_i * α`, the positive
part of terminal logarithmic relative utility has finite Lebesgue integral for every
`π_i ∈ IsAdmissibleStrategy M` (ensuring `crraObjective` never encounters `⊤ - ⊤`). -/
theorem crraLogUtility_pos_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i = 1)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    ∫⁻ ω, ENNReal.ofReal (crraUtility (Prm.riskTolerance i)
      (crraRelativePerformance M Prm (Function.update other i π_i) i ω)) ∂M.prob < ⊤ :=
  (crraBestResponse_log_core M Prm hx hOther hδ hBound hπ_i).2.2

private lemma crraBestResponse_power_core {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i ≠ 1)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i)
    (hEq : M.numAgents * M.volatility ^ 2 = 2 * M.impact → IsExpQuadVarAdmissible M π_i)
    (hGt : M.numAgents * M.volatility ^ 2 < 2 * M.impact → IsExpQuadVarAdmissible M π_i) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let cOpt := crraBestResponseConst M Prm i otherSum
    (crraObjective M Prm i (Function.update other i π_i) ≤
        crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt))) ∧
      (crraObjective M Prm i (Function.update other i π_i) =
          crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt)) →
        ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)), π_i s ω = cOpt) := by
  intro otherSum cOpt
  have := M.isProbabilityMeasure
  let n : ℝ := M.numAgents; let δ := Prm.riskTolerance i; let p := (δ - 1) / δ
  let Qcoeff := M.impact / n - M.volatility ^ 2 / 2
  let B := M.drift + (M.impact / n) * (1 - Prm.concernWeight i / n) * otherSum
  let C₀ := -(Prm.concernWeight i / n) *
    (otherSum * (M.drift + (M.impact / n) * otherSum) -
      (1 / 2) * M.volatility ^ 2 * ∑ j ∈ Finset.univ.erase i, cOther j ^ 2)
  let r₀ := M.initCapital i *
    (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / n))
  have hr₀_pos : 0 < r₀ := mul_pos (hx i)
    (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hx j) _)
  have hp_ne : p ≠ 0 := div_ne_zero (sub_ne_zero.mpr hδ) (Prm.riskTolerance_pos i).ne'
  have hBound' : 0 < n * M.volatility ^ 2 - 2 * δ * M.impact := by
    simpa only [n, δ] using hBound
  have hBound'' :
      (M.numAgents : ℝ) * M.volatility ^ 2 - 2 * M.impact * Prm.riskTolerance i ≠ 0 := by
    rw [mul_right_comm 2 M.impact (Prm.riskTolerance i)]; exact hBound.ne'
  let cG := p * M.volatility * (cOpt - (Prm.concernWeight i / n) * otherSum)
  let Cstar := r₀ ^ p * Real.exp (p * (Qcoeff * cOpt ^ 2 + B * cOpt + C₀) * (M.horizon : ℝ) +
    (1 / 2) * cG ^ 2 * (M.horizon : ℝ))
  have hCstar_pos : 0 < Cstar := mul_pos (Real.rpow_pos_of_pos hr₀_pos _) (Real.exp_pos _)
  have hconst_loc (a : ℝ) : LocallyBrownianIntegrable M.filtration M.prob (fun _ _ ↦ a) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨_, hQP, hPQ, hWQ, hBQ⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian (hconst_loc cG) (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  have hcQ := hBQ.cont
  let ZG := M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG) M.horizon
  let Q := girsanovMeasure M.prob (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
  let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ π_i t ω - cOpt
  have hψ_P : LocallyBrownianIntegrable M.filtration M.prob ψ := hπ_i.sub (hconst_loc cOpt)
  have hψ_Q : LocallyBrownianIntegrable M.filtration Q ψ :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp hψ_P
  let g : Ω → ℝ := fun ω ↦ Real.exp (p * M.volatility * hWQ.localItoIntegral ψ M.horizon ω +
    p * Qcoeff * itoQuadVar ψ M.horizon ω)
  have hlin0 : 2 * Qcoeff * cOpt + B + M.volatility * cG = 0 := by
    dsimp only [cG, Qcoeff, B, p, cOpt, n, δ]; rw [crraBestResponseConst_def]
    field_simp [M.numAgents_coe_ne_zero, (Prm.riskTolerance_pos i).ne', hBound'']; ring
  have hmaster : (fun ω ↦
      (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) =ᵐ[M.prob]
      fun ω ↦ Cstar * ZG ω * g ω := by
    filter_upwards [crraRelativePerformance_shift M Prm hx hOther cOpt hπ_i,
      (M.isFilteredPreBrownian.stochasticExp_const_indist M.ae_continuous_brownian cG).ae_eq_eval
        M.horizon,
      girsanov_const_localItoIntegral_eq M.isFilteredPreBrownian M.ae_continuous_brownian cG
        M.horizon hWQ hψ_P] with ω hrel hZG hgir
    have hZG_eq : ZG ω =
        Real.exp (cG * M.brownian M.horizon ω - (1 / 2) * cG ^ 2 * (M.horizon : ℝ)) := by
      dsimp only [ZG]; rw [hZG, exponentialMartingale_def]; congr 1; ring
    have hito_eq : M.isFilteredPreBrownian.localItoIntegral ψ M.horizon ω =
        hWQ.localItoIntegral ψ M.horizon ω + cG * ∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume := by
      linarith [hgir M.horizon le_rfl]
    rw [hrel, Real.mul_rpow hr₀_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
    simp only [Cstar, g, hZG_eq, mul_assoc, ← Real.exp_add]
    congr 2; rw [hito_eq]
    dsimp only [cG, Qcoeff, B, C₀, n, otherSum, crraRelR0, crraRelQ, crraRelB, crraRelC0,
      crraOtherSum] at hlin0 ⊢
    linear_combination p * (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) * hlin0
  have hlint_master :
      ∫⁻ ω, ENNReal.ofReal
          ((crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) ∂M.prob =
        ENNReal.ofReal Cstar * ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q := by
    have hZG_sm := (M.isFilteredPreBrownian.stronglyAdapted_stochasticExp
      (hconst_loc cG).isStronglyPredictable M.horizon).mono (M.filtration.le M.horizon)
    have hI := ((hWQ.isStronglyPredictable_localItoIntegral ψ).stronglyAdapted M.horizon).mono
      (M.filtration.le M.horizon)
    have hqv := ((isStronglyPredictable_itoQuadVar hψ_P.isStronglyPredictable).stronglyAdapted
      M.horizon).mono (M.filtration.le M.horizon)
    calc ∫⁻ ω, ENNReal.ofReal
          ((crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) ∂M.prob
        = ∫⁻ ω, ENNReal.ofReal (Cstar * ZG ω * g ω) ∂M.prob :=
          lintegral_congr_ae (hmaster.mono fun ω hω ↦ congrArg ENNReal.ofReal hω)
      _ = ∫⁻ ω, ENNReal.ofReal Cstar * (ENNReal.ofReal (ZG ω) * ENNReal.ofReal (g ω)) ∂M.prob :=
          lintegral_congr fun ω ↦ by
            have hZG_nn : 0 ≤ ZG ω := M.isFilteredPreBrownian.stochasticExp_nonneg _ _ _
            rw [ENNReal.ofReal_mul (mul_nonneg hCstar_pos.le hZG_nn),
              ENNReal.ofReal_mul hCstar_pos.le, mul_assoc]
      _ = ENNReal.ofReal Cstar * ∫⁻ ω, ENNReal.ofReal (ZG ω) * ENNReal.ofReal (g ω) ∂M.prob :=
          lintegral_const_mul' _ _ (by simp)
      _ = ENNReal.ofReal Cstar * ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q := by
          congr 1; dsimp only [Q, ZG]; rw [girsanovMeasure_def]
          exact (lintegral_withDensity_eq_lintegral_mul₀
            (ENNReal.measurable_ofReal.comp_aemeasurable hZG_sm.aemeasurable)
            (ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_exp.measurable.comp
              ((hI.measurable.const_mul (p * M.volatility)).add
                (hqv.measurable.const_mul (p * Qcoeff)))).aemeasurable)).symm
  have hconst_cOpt :
      crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt)) =
        (((δ / (δ - 1)) * Cstar : ℝ) : EReal) := by
    rw [(crraObjective_const_ne_one M Prm hx hOther hδ cOpt).2.2]
    dsimp only [Cstar, cG, δ, p, otherSum, r₀, Qcoeff, B, C₀, n]
    rw [mul_assoc]
    refine congrArg (fun x ↦ (((δ / (δ - 1)) * (r₀ ^ p * Real.exp x) : ℝ) : EReal)) ?_
    ring
  let kCoeff := (n * M.volatility ^ 2 - 2 * M.impact) / (n * M.volatility)
  let q := ((δ - 1) * n * M.volatility ^ 2) / (δ * (n * M.volatility ^ 2 - 2 * M.impact))
  have hcore_ne (hD2 : n * M.volatility ^ 2 - 2 * M.impact ≠ 0) :
      g =ᵐ[Q] fun ω ↦ (hWQ.stochasticExp (fun t ω' ↦ kCoeff * ψ t ω') M.horizon ω) ^ q := by
    have hn0 : n ≠ 0 := M.numAgents_coe_ne_zero
    have hδ0 : δ ≠ 0 := (Prm.riskTolerance_pos i).ne'
    have hD2' : M.volatility ^ 2 * n - M.impact * 2 ≠ 0 := by
      rw [mul_comm (M.volatility ^ 2) n, mul_comm M.impact 2]; exact hD2
    filter_upwards [(hWQ.localItoIntegral_const_mul_indist hcQ kCoeff hψ_Q).ae_eq_eval M.horizon]
      with ω hmul
    dsimp only [g]; rw [hWQ.stochasticExp_apply, ← Real.exp_mul]; congr 1
    rw [hmul, itoQuadVar_const_mul]
    dsimp only [q, kCoeff, Qcoeff, p]
    field_simp [hn0, hδ0, M.volatility_ne_zero, hD2, hD2']; ring
  rcases lt_or_gt_of_ne hδ with hδ_lt | hδ_gt
  · have hcoeff_pos : 0 < -(δ / (δ - 1)) :=
      neg_pos.mpr (div_neg_of_pos_of_neg (Prm.riskTolerance_pos i) (sub_neg.mpr hδ_lt))
    have hobj_neg (f_π : ℝ≥0 → Ω → ℝ) :
        crraObjective M Prm i (Function.update other i f_π) =
          -((ENNReal.ofReal (-(δ / (δ - 1))) *
              ∫⁻ ω, ENNReal.ofReal ((crraRelativePerformance M Prm
                (Function.update other i f_π) i ω) ^ p) ∂M.prob : ℝ≥0∞) : EReal) := by
      rw [crraObjective_def, erealIntegral_eq_neg_lintegral_of_nonpos]
      · congr 2
        calc ∫⁻ ω, ENNReal.ofReal (-crraUtility (Prm.riskTolerance i)
              (crraRelativePerformance M Prm (Function.update other i f_π) i ω)) ∂M.prob
            = ∫⁻ ω, ENNReal.ofReal (-(δ / (δ - 1))) * ENNReal.ofReal ((crraRelativePerformance M
                Prm (Function.update other i f_π) i ω) ^ p) ∂M.prob := lintegral_congr fun ω ↦ by
                  rw [crraUtility_apply, ite_eq_right hδ, ← neg_mul,
                    ENNReal.ofReal_mul hcoeff_pos.le]
          _ = ENNReal.ofReal (-(δ / (δ - 1))) * _ := lintegral_const_mul' _ _ (by simp)
      · intro ω; rw [crraUtility_apply, ite_eq_right hδ]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_pos.mp hcoeff_pos).le
          (Real.rpow_pos_of_pos (crraRelativePerformance_pos hx _ _ _ _) p).le
    have hfinish_neg : ∀ {I : ℝ≥0∞},
        ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q = I → 1 ≤ I →
        (I = 1 → ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)), π_i s ω = cOpt) →
        (crraObjective M Prm i (Function.update other i π_i) ≤
            crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt))) ∧
          (crraObjective M Prm i (Function.update other i π_i) =
              crraObjective M Prm i (Function.update other i (fun _ _ ↦ cOpt)) →
            ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)), π_i s ω = cOpt) := by
      intro I hI hge huniq
      let K_c := -(δ / (δ - 1)) * Cstar
      have hK_pos : 0 < K_c := mul_pos hcoeff_pos hCstar_pos
      have hK_coe : ((-K_c : ℝ) : EReal) = -((ENNReal.ofReal K_c : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_neg, EReal.coe_ennreal_ofReal, max_eq_left hK_pos.le]
      have hLHS : crraObjective M Prm i (Function.update other i π_i) =
          -((ENNReal.ofReal K_c * I : ℝ≥0∞) : EReal) := by
        rw [hobj_neg, hlint_master, hI, ← mul_assoc, ← ENNReal.ofReal_mul hcoeff_pos.le]
      rw [hLHS, hconst_cOpt, show (δ / (δ - 1)) * Cstar = -K_c by dsimp only [K_c]; ring, hK_coe]
      refine ⟨EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (by
          simpa only [mul_one] using (by gcongr : ENNReal.ofReal K_c * 1 ≤
            ENNReal.ofReal K_c * I))),
        fun heq ↦ ?_⟩
      have hmul_eq : ENNReal.ofReal K_c * I = ENNReal.ofReal K_c * 1 := by
        simpa only [mul_one] using EReal.coe_ennreal_injective (neg_inj.mp heq)
      exact huniq ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hK_pos).ne'
        ENNReal.ofReal_ne_top).mp hmul_eq)
    rcases lt_trichotomy (M.numAgents * M.volatility ^ 2) (2 * M.impact) with hlt | heq | hgt
    · have hD2_neg : n * M.volatility ^ 2 - 2 * M.impact < 0 := by
        simpa only [n] using sub_neg.mpr hlt
      have hk_ne : kCoeff ≠ 0 := div_ne_zero hD2_neg.ne
        (mul_ne_zero M.numAgents_coe_ne_zero M.volatility_ne_zero)
      have hq_gt : 1 < q := by
        have hden_neg : δ * (n * M.volatility ^ 2 - 2 * M.impact) < 0 :=
          mul_neg_of_pos_of_neg (Prm.riskTolerance_pos i) hD2_neg
        have hnum_lt : (δ - 1) * n * M.volatility ^ 2 <
            δ * (n * M.volatility ^ 2 - 2 * M.impact) := by
          have : ((δ - 1) * n * M.volatility ^ 2) - δ * (n * M.volatility ^ 2 - 2 * M.impact) =
              -(n * M.volatility ^ 2 - 2 * δ * M.impact) := by ring
          linarith
        exact (one_lt_div_of_neg hden_neg).mpr hnum_lt
      let Z := hWQ.stochasticExp (fun t ω ↦ kCoeff * ψ t ω) M.horizon
      have hZ_int := (hWQ.supermartingale_stochasticExp hcQ (hψ_Q.const_mul kCoeff)).integrable
        M.horizon
      have hZ_nn : ∀ᵐ ω ∂Q, 0 ≤ Z ω :=
        .of_forall fun ω ↦ hWQ.stochasticExp_nonneg _ M.horizon ω
      have hZ_eq : ∫ ω, Z ω ∂Q = 1 :=
        (hGt hlt).integral_stochasticExp_eq_one_girsanov_const cG kCoeff cOpt hWQ
      have hsharp := lintegral_rpow_ge_one_of_gt_one hq_gt hZ_int hZ_nn hZ_eq
      have hI_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q = ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂Q :=
        lintegral_congr_ae ((hcore_ne hD2_neg.ne).mono fun ω hω ↦ congrArg ENNReal.ofReal hω)
      exact hfinish_neg hI_eq hsharp.1 fun h1 ↦ Filter.Eventually.mono
        (hPQ.ae_le (stochasticExp_const_mul_eq_one_ae_zero hWQ hcQ hψ_Q hk_ne (hsharp.2 h1)))
        fun ω hω ↦ hω.mono fun s hs ↦ sub_eq_zero.mp hs
    · have hzero := girsanov_const_localItoIntegral_itoIntegral_eq_zero cG cOpt hπ_i hWQ
        ((hEq heq).brownianIntegrable_ite_Ioc_girsanov_const cG cOpt)
      have hQ0 : Qcoeff = 0 := by
        dsimp only [Qcoeff, n]
        have := congrArg (fun x : ℝ ↦ x / (2 * M.numAgents)) heq
        field_simp [M.numAgents_coe_ne_zero] at this ⊢; linarith
      have hg_eq : g = fun ω ↦
          Real.exp (p * M.volatility * hWQ.localItoIntegral ψ M.horizon ω) :=
        funext fun ω ↦ by simp [g, hQ0]
      have hsharp := lintegral_exp_ge_one_of_integral_eq_zero
        (hzero.2.1.const_mul (p * M.volatility))
        (by rw [integral_const_mul, hzero.2.2.1, mul_zero])
      have hI_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (p * M.volatility *
            hWQ.localItoIntegral ψ M.horizon ω)) ∂Q := by rw [hg_eq]
      exact hfinish_neg hI_eq hsharp.1 fun h1 ↦ hzero.2.2.2 ((hsharp.2 h1).mono fun ω hω ↦
        (mul_eq_zero.mp hω).resolve_left (mul_ne_zero hp_ne M.volatility_ne_zero))
    · have hD2_pos : 0 < n * M.volatility ^ 2 - 2 * M.impact := by
        simpa only [n] using sub_pos.mpr hgt
      have hk_ne : kCoeff ≠ 0 := div_ne_zero hD2_pos.ne'
        (mul_ne_zero M.numAgents_coe_ne_zero M.volatility_ne_zero)
      have hq_neg : q < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hδ_lt) M.numAgents_coe_pos)
        (sq_pos_of_pos M.volatility_pos)) (mul_pos (Prm.riskTolerance_pos i) hD2_pos)
      let Z := hWQ.stochasticExp (fun t ω ↦ kCoeff * ψ t ω) M.horizon
      have hZ_int := (hWQ.supermartingale_stochasticExp hcQ (hψ_Q.const_mul kCoeff)).integrable
        M.horizon
      have hZ_pos : ∀ᵐ ω ∂Q, 0 < Z ω :=
        .of_forall fun ω ↦ hWQ.stochasticExp_pos _ M.horizon ω
      have hZ_le := hπ_i.integral_stochasticExp_le_one_girsanov_const cG kCoeff cOpt hWQ
      have hsharp := lintegral_rpow_ge_one_of_neg hq_neg hZ_int hZ_pos hZ_le
      have hI_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q = ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂Q :=
        lintegral_congr_ae ((hcore_ne hD2_pos.ne').mono fun ω hω ↦ congrArg ENNReal.ofReal hω)
      exact hfinish_neg hI_eq hsharp.1 fun h1 ↦ Filter.Eventually.mono
        (hPQ.ae_le (stochasticExp_const_mul_eq_one_ae_zero hWQ hcQ hψ_Q hk_ne (hsharp.2 h1)))
        fun ω hω ↦ hω.mono fun s hs ↦ sub_eq_zero.mp hs
  · have hcoeff_pos : 0 < δ / (δ - 1) := div_pos (Prm.riskTolerance_pos i) (sub_pos.mpr hδ_gt)
    have hD2_pos : 0 < n * M.volatility ^ 2 - 2 * M.impact := by
      rcases le_or_gt M.impact 0 with hα0 | hαpos
      · have : 0 < n * M.volatility ^ 2 :=
          mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos)
        linarith
      · have h2 : 2 * M.impact < 2 * δ * M.impact := by nlinarith
        linarith
    have hk_ne : kCoeff ≠ 0 := div_ne_zero hD2_pos.ne'
      (mul_ne_zero M.numAgents_coe_ne_zero M.volatility_ne_zero)
    have hq0 : 0 < q := div_pos (mul_pos (mul_pos (sub_pos.mpr hδ_gt) M.numAgents_coe_pos)
      (sq_pos_of_pos M.volatility_pos)) (mul_pos (Prm.riskTolerance_pos i) hD2_pos)
    have hq1 : q < 1 := by
      rw [div_lt_one (mul_pos (Prm.riskTolerance_pos i) hD2_pos)]
      have : δ * (n * M.volatility ^ 2 - 2 * M.impact) - (δ - 1) * n * M.volatility ^ 2 =
          n * M.volatility ^ 2 - 2 * δ * M.impact := by ring
      linarith
    let Z := hWQ.stochasticExp (fun t ω ↦ kCoeff * ψ t ω) M.horizon
    have hZ_int := (hWQ.supermartingale_stochasticExp hcQ (hψ_Q.const_mul kCoeff)).integrable
      M.horizon
    have hZ_nn : ∀ᵐ ω ∂Q, 0 ≤ Z ω := .of_forall fun ω ↦ hWQ.stochasticExp_nonneg _ M.horizon ω
    have hZ_le := hπ_i.integral_stochasticExp_le_one_girsanov_const cG kCoeff cOpt hWQ
    have hsharp := lintegral_rpow_le_one_of_integral_le_one hq0 hq1 hZ_int hZ_nn hZ_le
    let K_c := (δ / (δ - 1)) * Cstar
    have hK_pos : 0 < K_c := mul_pos hcoeff_pos hCstar_pos
    have hI_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q = ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂Q :=
      lintegral_congr_ae ((hcore_ne hD2_pos.ne').mono fun ω hω ↦ congrArg ENNReal.ofReal hω)
    have hobj_pos : crraObjective M Prm i (Function.update other i π_i) =
        ((ENNReal.ofReal K_c * ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂Q : ℝ≥0∞) : EReal) := by
      rw [crraObjective_def, erealIntegral_eq_lintegral_of_nonneg]
      · congr 1
        calc ∫⁻ ω, ENNReal.ofReal (crraUtility (Prm.riskTolerance i)
              (crraRelativePerformance M Prm (Function.update other i π_i) i ω)) ∂M.prob
            = ∫⁻ ω, ENNReal.ofReal (δ / (δ - 1)) * ENNReal.ofReal ((crraRelativePerformance M Prm
                (Function.update other i π_i) i ω) ^ p) ∂M.prob := lintegral_congr fun ω ↦ by
                  rw [crraUtility_apply, ite_eq_right hδ, ENNReal.ofReal_mul hcoeff_pos.le]
          _ = ENNReal.ofReal (δ / (δ - 1)) * _ := lintegral_const_mul' _ _ (by simp)
          _ = ENNReal.ofReal K_c * ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂Q := by
                rw [hlint_master, hI_eq, ← mul_assoc, ← ENNReal.ofReal_mul hcoeff_pos.le]
      · intro ω; rw [crraUtility_apply, ite_eq_right hδ]
        exact mul_nonneg hcoeff_pos.le
          (Real.rpow_pos_of_pos (crraRelativePerformance_pos hx _ _ _ _) p).le
    rw [hobj_pos, hconst_cOpt, show (δ / (δ - 1)) * Cstar = K_c from rfl,
      show (K_c : EReal) = ((ENNReal.ofReal K_c : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hK_pos.le]]
    refine ⟨EReal.coe_ennreal_le_coe_ennreal_iff.mpr (by
        simpa only [mul_one] using mul_le_mul_right hsharp.1 (ENNReal.ofReal K_c)),
      fun heq ↦ ?_⟩
    have hmul_eq : ENNReal.ofReal K_c * ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂Q =
        ENNReal.ofReal K_c * 1 := by simpa only [mul_one] using EReal.coe_ennreal_injective heq
    have h1 := hsharp.2 ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hK_pos).ne'
      ENNReal.ofReal_ne_top).mp hmul_eq)
    exact Filter.Eventually.mono
      (hPQ.ae_le (stochasticExp_const_mul_eq_one_ae_zero hWQ hcQ hψ_Q hk_ne h1))
      fun ω hω ↦ hω.mono fun s hs ↦ sub_eq_zero.mp hs

/-- **Unified `IsExpQuadVarAdmissible` best-response optimality**: for all `δ_i > 0` satisfying
`0 < n * σ² - 2 * δ_i * α`, `crraBestResponseConst` maximizes `crraObjective` over all
`IsExpQuadVarAdmissible` strategies. -/
theorem crraBestResponse_optimal_of_expQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsExpQuadVarAdmissible M π_i) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    crraObjective M Prm i (Function.update other i π_i) ≤
      crraObjective M Prm i
        (Function.update other i (fun _ _ ↦ crraBestResponseConst M Prm i otherSum)) := by
  by_cases hδ1 : Prm.riskTolerance i = 1
  · exact crraBestResponse_log_optimal M Prm hx hOther hδ1 hBound hπ_i.1
  · exact (crraBestResponse_power_core M Prm hx hOther hδ1 hBound hπ_i.1
      (fun _ ↦ hπ_i) (fun _ ↦ hπ_i)).1

/-- **Unified `IsExpQuadVarAdmissible` best-response uniqueness**: for all `δ_i > 0` satisfying
`0 < n * σ² - 2 * δ_i * α`, any `IsExpQuadVarAdmissible` strategy attaining the optimal CRRA
objective agrees with `crraBestResponseConst` `P × dt`-a.e. on `(0, T]`. -/
theorem crraBestResponse_unique_of_expQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsExpQuadVarAdmissible M π_i)
    (hopt : crraObjective M Prm i (Function.update other i π_i) = crraObjective M Prm i
      (Function.update other i (fun _ _ ↦
        crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, cOther j)))) :
    ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)),
      π_i s ω = crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, cOther j) := by
  by_cases hδ1 : Prm.riskTolerance i = 1
  · exact crraBestResponse_log_unique M Prm hx hOther hδ1 hBound hπ_i.1 hopt
  · exact (crraBestResponse_power_core M Prm hx hOther hδ1 hBound hπ_i.1
      (fun _ ↦ hπ_i) (fun _ ↦ hπ_i)).2 hopt

/-- **Unconditional best-response optimality over `IsAdmissibleStrategy`**: holds over ALL
`IsAdmissibleStrategy M` whenever `1 ≤ δ_i ∨ 2 * α < n * σ²`. -/
theorem crraBestResponse_optimal_of_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    (hRegime : 1 ≤ Prm.riskTolerance i ∨ 2 * M.impact < M.numAgents * M.volatility ^ 2)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    crraObjective M Prm i (Function.update other i π_i) ≤
      crraObjective M Prm i
        (Function.update other i (fun _ _ ↦ crraBestResponseConst M Prm i otherSum)) := by
  by_cases hδ1 : Prm.riskTolerance i = 1
  · exact crraBestResponse_log_optimal M Prm hx hOther hδ1 hBound hπ_i
  · have hno : ¬ M.numAgents * M.volatility ^ 2 ≤ 2 * M.impact := by
      rcases hRegime with h1 | h2
      · have hδgt : 1 < Prm.riskTolerance i := lt_of_le_of_ne h1 (Ne.symm hδ1)
        rcases le_or_gt M.impact 0 with hα0 | hαpos
        · have : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 :=
            mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos)
          linarith
        · have : 2 * M.impact < 2 * Prm.riskTolerance i * M.impact := by nlinarith
          linarith
      · linarith
    exact (crraBestResponse_power_core M Prm hx hOther hδ1 hBound hπ_i
      (fun h ↦ absurd h.le hno) (fun h ↦ absurd h.le hno)).1

/-- **Unconditional best-response uniqueness over `IsAdmissibleStrategy`**: whenever
`1 ≤ δ_i ∨ 2 * α < n * σ²`, any admissible strategy attaining the optimal CRRA objective agrees
with `crraBestResponseConst` `P × dt`-a.e. on `(0, T]`. -/
theorem crraBestResponse_unique_of_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    (hRegime : 1 ≤ Prm.riskTolerance i ∨ 2 * M.impact < M.numAgents * M.volatility ^ 2)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i)
    (hopt : crraObjective M Prm i (Function.update other i π_i) = crraObjective M Prm i
      (Function.update other i (fun _ _ ↦
        crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, cOther j)))) :
    ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)),
      π_i s ω = crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, cOther j) := by
  by_cases hδ1 : Prm.riskTolerance i = 1
  · exact crraBestResponse_log_unique M Prm hx hOther hδ1 hBound hπ_i hopt
  · have hno : ¬ M.numAgents * M.volatility ^ 2 ≤ 2 * M.impact := by
      rcases hRegime with h1 | h2
      · have hδgt : 1 < Prm.riskTolerance i := lt_of_le_of_ne h1 (Ne.symm hδ1)
        rcases le_or_gt M.impact 0 with hα0 | hαpos
        · have : 0 < (M.numAgents : ℝ) * M.volatility ^ 2 :=
            mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos)
          linarith
        · have : 2 * M.impact < 2 * Prm.riskTolerance i * M.impact := by nlinarith
          linarith
      · linarith
    exact (crraBestResponse_power_core M Prm hx hOther hδ1 hBound hπ_i
      (fun h ↦ absurd h.le hno) (fun h ↦ absurd h.le hno)).2 hopt

/-- **Girsanov doubling-strategy counterexample when `δ_i < 1` and `n * σ² ≤ 2 * α`**: over
unrestricted `IsAdmissibleStrategy M`, there exists `π_i ∈ IsAdmissibleStrategy M` whose
`crraObjective` strictly exceeds that of any constant strategy `fun _ _ ↦ a` (including
`crraBestResponseConst`). -/
theorem crraBestResponse_not_optimal_of_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hδ : Prm.riskTolerance i < 1)
    (hImpact : M.numAgents * M.volatility ^ 2 ≤ 2 * M.impact) (a : ℝ) :
    ∃ π_i : ℝ≥0 → Ω → ℝ, IsAdmissibleStrategy M π_i ∧
      crraObjective M Prm i (Function.update other i (fun _ _ ↦ a)) <
        crraObjective M Prm i (Function.update other i π_i) := by
  have := M.isProbabilityMeasure
  let n : ℝ := M.numAgents; let δ := Prm.riskTolerance i; let p := (δ - 1) / δ
  let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
  let Qcoeff := M.impact / n - M.volatility ^ 2 / 2
  let B := M.drift + (M.impact / n) * (1 - Prm.concernWeight i / n) * otherSum
  let C₀ := -(Prm.concernWeight i / n) *
    (otherSum * (M.drift + (M.impact / n) * otherSum) -
      (1 / 2) * M.volatility ^ 2 * ∑ j ∈ Finset.univ.erase i, cOther j ^ 2)
  let r₀ := M.initCapital i *
    (∏ j ∈ Finset.univ.erase i, M.initCapital j) ^ (-(Prm.concernWeight i / n))
  have hr₀_pos : 0 < r₀ := mul_pos (hx i)
    (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hx j) _)
  have hδne : δ ≠ 1 := hδ.ne
  have hp_neg : p < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hδ) (Prm.riskTolerance_pos i)
  have hpσ_neg : p * M.volatility < 0 := mul_neg_of_neg_of_pos hp_neg M.volatility_pos
  have hQcoeff_nn : 0 ≤ Qcoeff := by
    have h0 : 0 ≤ 2 * M.impact - n * M.volatility ^ 2 := by
      simpa only [n] using sub_nonneg.mpr hImpact
    have h1 : 0 ≤ (2 * M.impact - n * M.volatility ^ 2) / (2 * n) :=
      div_nonneg h0 (mul_pos two_pos M.numAgents_coe_pos).le
    have hQcoeff_nn' : Qcoeff = (2 * M.impact - n * M.volatility ^ 2) / (2 * n) := by
      have hn0 : n ≠ 0 := M.numAgents_coe_ne_zero
      dsimp only [Qcoeff]; field_simp [hn0]
    rw [hQcoeff_nn']; exact h1
  have hpQ_np : p * Qcoeff ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp_neg.le hQcoeff_nn
  have hcoeff_pos : 0 < -(δ / (δ - 1)) :=
    neg_pos.mpr (div_neg_of_pos_of_neg (Prm.riskTolerance_pos i) (sub_neg.mpr hδ))
  let cG := -(2 * Qcoeff * a + B) / M.volatility
  have hconst_loc (x : ℝ) : LocallyBrownianIntegrable M.filtration M.prob (fun _ _ ↦ x) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨hQ_prob, hQP, hPQ, hWQ, hBQ⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian (hconst_loc cG) (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  let Q := girsanovMeasure M.prob (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
  let WQ := girsanovDrift M.brownian (fun _ _ ↦ cG) M.horizon
  let ZG := M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG) M.horizon
  let A_b := Real.log (-(δ / (δ - 1)) * r₀ ^ p) +
    (p * (Qcoeff * a ^ 2 + B * a + C₀) +
      p * M.volatility * (a - (Prm.concernWeight i / n) * otherSum) * cG - (1 / 2) * cG ^ 2) *
      (M.horizon : ℝ)
  let B_b := p * M.volatility * (a - (Prm.concernWeight i / n) * otherSum) - cG
  have hval_neg : crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) < 0 := by
    rw [show crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) =
      (δ / (δ - 1)) * r₀ ^ p * Real.exp (p * (Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ) +
        (p * M.volatility * (a - (Prm.concernWeight i / n) * otherSum)) ^ 2 *
          (M.horizon : ℝ) / 2) from (crraObjective_const_ne_one M Prm hx hOther hδne a).2.1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_pos.mp hcoeff_pos)
      (Real.rpow_pos_of_pos hr₀_pos _)) (Real.exp_pos _)
  let M_bd := Real.exp (A_b + B_b ^ 2 * (M.horizon : ℝ) / 2)
  have hM_pos : 0 < M_bd := Real.exp_pos _
  let K := max 1 ((Real.log ((-crraBochnerObjective M Prm i
    (Function.update other i (fun _ _ ↦ a))) / M_bd) - 1) / (p * M.volatility))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  obtain ⟨hψ_Q, hito_ge, _⟩ := doublingStrategyProc_locallyBrownianIntegrable_and_ito_ge
    hWQ hBQ.cont M.horizon_pos hK (by norm_num : (1 : ℝ) ^ 2 = 1)
  let ψ := doublingStrategyProc WQ M.horizon K 1
  have hψ_P : LocallyBrownianIntegrable M.filtration M.prob ψ :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mpr hψ_Q
  let π_i : ℝ≥0 → Ω → ℝ := fun t ω ↦ a + ψ t ω
  have hπ_adm : IsAdmissibleStrategy M π_i := (hconst_loc a).add hψ_P
  have hmaster : (fun ω ↦ -(δ / (δ - 1)) *
      (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) =ᵐ[M.prob]
      fun ω ↦ ZG ω * Real.exp (A_b + B_b * WQ M.horizon ω) *
        Real.exp (p * M.volatility * hWQ.localItoIntegral ψ M.horizon ω +
          p * Qcoeff * itoQuadVar ψ M.horizon ω) := by
    have hlin0 : 2 * Qcoeff * a + B + M.volatility * cG = 0 := by
      dsimp only [cG]; field_simp [M.volatility_ne_zero]; ring
    filter_upwards [crraRelativePerformance_shift M Prm hx hOther a hπ_adm,
      (M.isFilteredPreBrownian.stochasticExp_const_indist M.ae_continuous_brownian cG).ae_eq_eval
        M.horizon,
      girsanov_const_localItoIntegral_eq M.isFilteredPreBrownian M.ae_continuous_brownian cG
        M.horizon hWQ hψ_P] with ω hrel hZG hgir
    have hito_eq : M.isFilteredPreBrownian.localItoIntegral (fun t ω' ↦ π_i t ω' - a) M.horizon ω =
        hWQ.localItoIntegral ψ M.horizon ω + cG * ∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume := by
      have h1 : (fun t ω' ↦ π_i t ω' - a) = ψ := funext fun t ↦ funext fun ω' ↦ by simp [π_i]
      rw [h1]; linarith [hgir M.horizon le_rfl]
    have hWQ_eq : M.brownian M.horizon ω = WQ M.horizon ω + cG * (M.horizon : ℝ) := by
      dsimp only [WQ]; rw [girsanovDrift_apply, min_eq_left le_rfl, setIntegral_const, smul_eq_mul,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]; ring
    have hZG_eq : ZG ω =
        Real.exp (cG * M.brownian M.horizon ω - (1 / 2) * cG ^ 2 * (M.horizon : ℝ)) := by
      dsimp only [ZG]; rw [hZG, exponentialMartingale_def]; congr 1; ring
    have hlog_c : -(δ / (δ - 1)) * r₀ ^ p = Real.exp (Real.log (-(δ / (δ - 1)) * r₀ ^ p)) :=
      (Real.exp_log (mul_pos hcoeff_pos (Real.rpow_pos_of_pos hr₀_pos _))).symm
    have hψ_s : (∫ s in Set.Ioc 0 M.horizon, (π_i s ω - a) ∂nnvolume) =
        ∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume :=
      integral_congr_ae (.of_forall fun s ↦ by simp [π_i])
    have hqv_s : itoQuadVar (fun t ω' ↦ π_i t ω' - a) M.horizon ω = itoQuadVar ψ M.horizon ω := by
      simp only [itoQuadVar_apply, π_i, add_sub_cancel_left]
    rw [hrel, Real.mul_rpow hr₀_pos.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc, hlog_c]
    simp only [A_b, B_b, hZG_eq, hito_eq, hWQ_eq, hψ_s, hqv_s, mul_assoc, ← Real.exp_add]
    congr 1; dsimp only [Qcoeff, B, C₀, n, otherSum] at hlin0 ⊢
    linear_combination p * (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) * hlin0
  have hupd_adm : ∀ j, IsAdmissibleStrategy M (Function.update other i π_i j) := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simpa only [Function.update_self] using hπ_adm
    · rw [Function.update_of_ne hij, hOther j hij]; exact isAdmissibleStrategy_const M _
  have hdis_asm : AEStronglyMeasurable (fun ω ↦ -(δ / (δ - 1)) *
      (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) M.prob :=
    (aestronglyMeasurable_crraUtility_relPerf M Prm hx hupd_adm i).neg.congr (.of_forall fun ω ↦ by
      simp only [Pi.neg_apply, crraUtility_apply]
      dsimp only [δ, p]; rw [ite_eq_right hδne]; ring)
  have hZG_sm := (M.isFilteredPreBrownian.stronglyAdapted_stochasticExp
    (hconst_loc cG).isStronglyPredictable M.horizon).mono (M.filtration.le M.horizon)
  have hdis_ae_Q : ∀ᵐ ω ∂Q, (ZG ω)⁻¹ * (-(δ / (δ - 1)) *
      (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) ≤
      Real.exp (A_b + B_b * WQ M.horizon ω) * Real.exp (p * M.volatility * K) := by
    filter_upwards [hQP.ae_le hmaster, hito_ge] with ω hω hKω
    have hZG_pos := M.isFilteredPreBrownian.stochasticExp_pos (fun _ _ ↦ cG) M.horizon ω
    rw [hω, mul_assoc, inv_mul_cancel_left₀ hZG_pos.ne']
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have h1 : p * M.volatility * hWQ.localItoIntegral ψ M.horizon ω ≤ p * M.volatility * K :=
      mul_le_mul_of_nonpos_left hKω hpσ_neg.le
    have h2 : p * Qcoeff * itoQuadVar ψ M.horizon ω ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hpQ_np (itoQuadVar_nonneg _ _ _)
    linarith
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (-(δ / (δ - 1)) *
      (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) ∂M.prob ≤
      ENNReal.ofReal (M_bd * Real.exp (p * M.volatility * K)) := by
    calc ∫⁻ ω, ENNReal.ofReal (-(δ / (δ - 1)) *
          (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) ∂M.prob
        = ∫⁻ ω, ENNReal.ofReal (ZG ω) * ((ENNReal.ofReal (ZG ω))⁻¹ * ENNReal.ofReal
            (-(δ / (δ - 1)) *
              (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p)) ∂M.prob :=
          lintegral_congr fun ω ↦ by
            have hZG_pos := M.isFilteredPreBrownian.stochasticExp_pos (fun _ _ ↦ cG) M.horizon ω
            rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZG_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
      _ = ∫⁻ ω, (ENNReal.ofReal (ZG ω))⁻¹ * ENNReal.ofReal (-(δ / (δ - 1)) *
            (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) ∂Q := by
          dsimp only [Q, ZG]; rw [girsanovMeasure_def]
          exact (lintegral_withDensity_eq_lintegral_mul₀
            (ENNReal.measurable_ofReal.comp_aemeasurable hZG_sm.aemeasurable)
            ((ENNReal.measurable_ofReal.comp_aemeasurable hZG_sm.aemeasurable).inv.mul
              (ENNReal.measurable_ofReal.comp_aemeasurable hdis_asm.aemeasurable))).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (A_b + B_b * WQ M.horizon ω) *
            Real.exp (p * M.volatility * K)) ∂Q :=
          lintegral_mono_ae (hdis_ae_Q.mono fun ω hω ↦ by
            have hZG_pos := M.isFilteredPreBrownian.stochasticExp_pos (fun _ _ ↦ cG) M.horizon ω
            rw [← ENNReal.ofReal_inv_of_pos hZG_pos,
              ← ENNReal.ofReal_mul (inv_pos.mpr hZG_pos).le]
            exact ENNReal.ofReal_le_ofReal hω)
      _ = ENNReal.ofReal (M_bd * Real.exp (p * M.volatility * K)) := by
          have hint_Q := (integrable_exp_linear_brownian hWQ M.horizon A_b B_b).mul_const
            (Real.exp (p * M.volatility * K))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Q
            (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
            integral_mul_const, integral_exp_linear_brownian hWQ M.horizon A_b B_b]
  have hexp_lt : M_bd * Real.exp (p * M.volatility * K) <
      -crraBochnerObjective M Prm i (Function.update other i (fun _ _ ↦ a)) := by
    have hK_le := le_max_right 1 ((Real.log ((-crraBochnerObjective M Prm i
      (Function.update other i (fun _ _ ↦ a))) / M_bd) - 1) / (p * M.volatility))
    have hmul_lt : p * M.volatility * K < Real.log ((-crraBochnerObjective M Prm i
        (Function.update other i (fun _ _ ↦ a))) / M_bd) := by
      have h1 : p * M.volatility * K ≤ Real.log ((-crraBochnerObjective M Prm i
          (Function.update other i (fun _ _ ↦ a))) / M_bd) - 1 := by
        calc p * M.volatility * K
            ≤ p * M.volatility * ((Real.log ((-crraBochnerObjective M Prm i
                (Function.update other i (fun _ _ ↦ a))) / M_bd) - 1) / (p * M.volatility)) :=
              mul_le_mul_of_nonpos_left hK_le hpσ_neg.le
          _ = _ := mul_div_cancel₀ _ hpσ_neg.ne
      linarith
    have hdiv_pos : 0 < (-crraBochnerObjective M Prm i
        (Function.update other i (fun _ _ ↦ a))) / M_bd :=
      div_pos (neg_pos.mpr hval_neg) hM_pos
    calc M_bd * Real.exp (p * M.volatility * K)
        < M_bd * Real.exp (Real.log ((-crraBochnerObjective M Prm i
            (Function.update other i (fun _ _ ↦ a))) / M_bd)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hmul_lt) hM_pos
      _ = _ := by rw [Real.exp_log hdiv_pos, mul_div_cancel₀ _ hM_pos.ne']
  refine ⟨π_i, hπ_adm, ?_⟩
  rw [(crraObjective_const_ne_one M Prm hx hOther hδne a).2.2, crraObjective_def,
    erealIntegral_eq_neg_lintegral_of_nonpos M.prob (fun ω ↦ by
      rw [crraUtility_apply, ite_eq_right hδne]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_pos.mp hcoeff_pos).le
        (Real.rpow_pos_of_pos (crraRelativePerformance_pos hx _ _ _ _) p).le)]
  have h1 : ((-(M_bd * Real.exp (p * M.volatility * K)) : ℝ) : EReal) ≤
      -((∫⁻ ω, ENNReal.ofReal (-crraUtility (Prm.riskTolerance i)
        (crraRelativePerformance M Prm (Function.update other i π_i) i ω)) ∂M.prob : ℝ≥0∞) :
          EReal) := by
    have heq_neg : (fun ω ↦ ENNReal.ofReal (-crraUtility (Prm.riskTolerance i)
        (crraRelativePerformance M Prm (Function.update other i π_i) i ω))) =
        fun ω ↦ ENNReal.ofReal (-(δ / (δ - 1)) *
          (crraRelativePerformance M Prm (Function.update other i π_i) i ω) ^ p) :=
      funext fun ω ↦ by rw [crraUtility_apply, ite_eq_right hδne, neg_mul]
    have hcoe : ((ENNReal.ofReal (M_bd * Real.exp (p * M.volatility * K)) : ℝ≥0∞) : EReal) =
        ((M_bd * Real.exp (p * M.volatility * K) : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hM_pos.le (Real.exp_pos _).le)]
    rw [heq_neg, EReal.coe_neg, ← hcoe]
    exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_le)
  have hexp_lt' : M_bd * Real.exp (p * M.volatility * K) <
      -((δ / (δ - 1)) * r₀ ^ p * Real.exp (p * (Qcoeff * a ^ 2 + B * a + C₀) * (M.horizon : ℝ) +
        (p * M.volatility * (a - (Prm.concernWeight i / n) * otherSum)) ^ 2 *
          (M.horizon : ℝ) / 2)) := by
    rw [← (crraObjective_const_ne_one M Prm hx hOther hδne a).2.1]; exact hexp_lt
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h1

end BestResponseVerification

end Papers.arxiv_2303_18161

end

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
import Papers.arxiv_2303_18161.CaraLinear
import Papers.arxiv_2303_18161.DoublingTools
import Papers.arxiv_2303_18161.MomentTools
import Papers.arxiv_2303_18161.StochasticTools
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# CARA Portfolio Games with Nonlinear Price Impact

Formalizes the main theorems of Section 4 (`\label{sec:nonlinear}`) of `arXiv:2303.18161v2`:
1. **Constant-strategy objective and superlinear nonexistence (`Proposition 4.1`)**: closed-form
   evaluation `nonlinearCaraObjective_const`, pathwise drift-integrability helpers for bounded and
   constant strategies (`isNonlinearCaraDriftIntegrable_of_bounded`), divergence of
   `nonlinearCaraAuxObj` under one-sided or two-sided superlinear growth, strict negativity of
   `nonlinearCaraObjective` for drift-integrable admissible strategies, nonexistence of optimal
   best responses (`nonlinearCara_no_optimal_of_superlinear`,
   `nonlinearCara_no_optimal_of_bounded_superlinear`), and nonexistence of constant Nash equilibria
   (`nonlinearCara_no_constant_nash_of_superlinear`).
2. **Sublinear best-response optimality (`Proposition 4.2`)**: existence of a finite global
   maximizer `a*` of `nonlinearCaraAuxObj` under continuous sublinear growth
   (`nonlinearCaraAuxObj_exists_max`), Girsanov optimality over `IsExpQuadVarAdmissible` and
   bounded admissible strategies (`nonlinearCara_optimal_of_sublinear_expQuadVarAdmissible`,
   `nonlinearCara_optimal_of_sublinear_bounded`), and a doubling-strategy separation showing that
   optimality fails over unrestricted `IsAdmissibleStrategy` for every continuous monotone `g`
   (`nonlinearCara_not_optimal_of_sublinear_admissible`).

## Main declarations

* `Papers.«arxiv-2303.18161».isNonlinearCaraDriftIntegrable_of_bounded`,
  `Papers.«arxiv-2303.18161».isNonlinearCaraDriftIntegrable_of_sublinear`
* `Papers.«arxiv-2303.18161».nonlinearCaraObjective_const`
* `Papers.«arxiv-2303.18161».nonlinearCaraObjective_lt_zero`
* `Papers.«arxiv-2303.18161».tendsto_nonlinearCaraAuxObj_atTop_of_superlinear`
* `Papers.«arxiv-2303.18161».tendsto_nonlinearCaraAuxObj_atBot_of_superlinear`
* `Papers.«arxiv-2303.18161».nonlinearCara_no_optimal_of_superlinear`
* `Papers.«arxiv-2303.18161».nonlinearCara_no_optimal_of_bounded_superlinear`
* `Papers.«arxiv-2303.18161».nonlinearCara_not_optimal_in_class_of_superlinear`
* `Papers.«arxiv-2303.18161».nonlinearCara_no_constant_nash_of_superlinear`
* `Papers.«arxiv-2303.18161».nonlinearCaraAuxObj_exists_max`
* `Papers.«arxiv-2303.18161».nonlinearCara_optimal_of_sublinear_expQuadVarAdmissible`
* `Papers.«arxiv-2303.18161».nonlinearCara_optimal_of_sublinear_bounded`
* `Papers.«arxiv-2303.18161».nonlinearCara_not_optimal_of_sublinear_admissible`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 4:
  `\label{eq:problem_g}`, `\label{prop:nonlinear_price_impact}` (`Proposition 4.1`),
  `\label{eq:optprobsublinear}`, and `\label{prop:sublinear}` (`Proposition 4.2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Reduction Helpers and Constant-Strategy Evaluation -/

section NonlinearHelpers

private lemma update_admissible {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) {π_i : ℝ≥0 → Ω → ℝ}
    (hπ_i : IsAdmissibleStrategy M π_i) (j : Fin M.numAgents) :
    IsAdmissibleStrategy M (Function.update other i π_i j) := by
  by_cases hij : j = i
  · subst hij; simpa only [Function.update_self] using hπ_i
  · rw [Function.update_of_ne hij, hOther j hij]; exact isAdmissibleStrategy_const M (cOther j)

private lemma meanStrategy_update_const {Ω : Type*} {n : ℕ}
    {other : Fin n → ℝ≥0 → Ω → ℝ} {cOther : Fin n → ℝ} {i : Fin n}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (π_i : ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (ω : Ω) :
    meanStrategy (Function.update other i π_i) s ω =
      π_i s ω / n + (∑ j ∈ Finset.univ.erase i, cOther j) / n := by
  rw [meanStrategy_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  have hsum : ∑ j ∈ Finset.univ.erase i, Function.update other i π_i j s ω =
      ∑ j ∈ Finset.univ.erase i, cOther j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hOther j (Finset.ne_of_mem_erase hj)]
  rw [hsum, add_div]

private lemma isNonlinearCaraDriftIntegrable_of_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) {π_i : ℝ≥0 → Ω → ℝ}
    (hπ_i : IsAdmissibleStrategy M π_i)
    (hbdd : ∀ᵐ ω ∂M.prob, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Ioc 0 M.horizon, |π_i s ω| ≤ B) :
    IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i) := by
  intro j
  let π := Function.update other i π_i
  let otherSum := ∑ k ∈ Finset.univ.erase i, cOther k
  have hπ_all := update_admissible M hOther hπ_i
  have hmean := meanStrategy_isAdmissibleStrategy hπ_all
  have hint_pred : IsStronglyPredictable M.filtration
      (fun s ω ↦ π j s ω * (M.drift + g (meanStrategy π s ω))) :=
    (hπ_all j).isStronglyPredictable.mul
      (stronglyMeasurable_const.add (hg_cont.comp_stronglyMeasurable hmean.isStronglyPredictable))
  filter_upwards [hbdd] with ω ⟨B, hB0, hB_le⟩
  have haesm : AEStronglyMeasurable
      (fun s ↦ π j s ω * (M.drift + g (meanStrategy π s ω)))
      (nnvolume.restrict (Set.Ioc 0 M.horizon)) :=
    (((hint_pred.mono M.filtration.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  let R := (B + |otherSum|) / M.numAgents
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  let Cπ := max B |cOther j|
  have hCπ0 : 0 ≤ Cπ := le_trans hB0 (le_max_left _ _)
  have hdom : IntegrableOn (fun _ ↦ Cπ * (|M.drift| + Mg)) (Set.Ioc 0 M.horizon) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  refine hdom.mono' haesm ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have hπj_le : |π j s ω| ≤ Cπ := by
    by_cases hij : j = i
    · subst hij; simp only [π, Function.update_self]
      exact (hB_le s hs).trans (le_max_left _ _)
    · simp only [π, Function.update_of_ne hij, hOther j hij]; exact le_max_right _ _
  have hmean_mem : meanStrategy π s ω ∈ Set.Icc (-R) R := by
    dsimp only [π]
    rw [meanStrategy_update_const hOther]
    have h1 : |π_i s ω / M.numAgents + otherSum / M.numAgents| ≤ R := by
      calc |π_i s ω / M.numAgents + otherSum / M.numAgents|
          ≤ |π_i s ω / M.numAgents| + |otherSum / M.numAgents| := abs_add_le _ _
        _ = |π_i s ω| / M.numAgents + |otherSum| / M.numAgents := by
          rw [abs_div, abs_div, _root_.abs_of_nonneg M.numAgents_coe_pos.le]
        _ ≤ B / M.numAgents + |otherSum| / M.numAgents := by gcongr; exact hB_le s hs
        _ = R := by dsimp only [R]; ring
    exact abs_le.mp h1
  have hmg_le : |g (meanStrategy π s ω)| ≤ Mg := by
    simpa only [Real.norm_eq_abs] using hMg _ hmean_mem
  have hdr_le : |M.drift + g (meanStrategy π s ω)| ≤ |M.drift| + Mg :=
    (abs_add_le _ _).trans (add_le_add le_rfl hmg_le)
  exact mul_le_mul hπj_le hdr_le (abs_nonneg _) hCπ0

/-- Bounded admissible strategies have a.s. integrable nonlinear CARA drift whenever `g` is
continuous and other investors play constants `cOther`. -/
theorem isNonlinearCaraDriftIntegrable_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) {π_i : ℝ≥0 → Ω → ℝ}
    (hπ_i : IsAdmissibleStrategy M π_i) (hbdd : IsBoundedStrategy M π_i) :
    IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i) :=
  isNonlinearCaraDriftIntegrable_of_ae_bound M hg_cont hOther hπ_i
    (let ⟨K, hK0, hK⟩ := hbdd.2; .of_forall fun ω ↦ ⟨K, hK0, fun s hs ↦ hK s hs ω⟩)

private lemma nonlinearCaraRelativeTerminalWealth_eq_reduced_of_integrableOn {Ω : Type*}
    [MeasurableSpace Ω] (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (g : ℝ → ℝ) {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    (hπ : ∀ j, IsAdmissibleStrategy M (π j)) (hInt : IsNonlinearCaraDriftIntegrable M g π)
    (i : Fin M.numAgents) :
    let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦
      π i t ω - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, π j t ω
    nonlinearCaraRelativeTerminalWealth M Prm g π i =ᵐ[M.prob]
      fun ω ↦ caraAuxInitialCapital M Prm i +
        (∫ s in Set.Ioc 0 M.horizon, φ s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume) +
        M.volatility * M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω := by
  intro φ
  have := M.isProbabilityMeasure
  have hS_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun t ω ↦ ∑ j ∈ Finset.univ.erase i, π j t ω) :=
    ⟨Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hπ j).isStronglyPredictable,
      (ae_all_iff.mpr fun j ↦ (hπ j).ae_memLp).mono fun ω hω T ↦
        memLp_finsetSum _ fun j _ ↦ hω j T⟩
  have hφ_eq : φ = π i - fun t ω ↦
      (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, π j t ω := rfl
  filter_upwards [ae_all_iff.mpr hInt,
    (localItoIntegral_finset_sum_indist M.isFilteredPreBrownian M.ae_continuous_brownian
      (Finset.univ.erase i) fun j _ ↦ hπ j).ae_eq_eval M.horizon,
    (M.isFilteredPreBrownian.localItoIntegral_const_mul_indist M.ae_continuous_brownian
      (Prm.concernWeight i / M.numAgents) hS_loc).ae_eq_eval M.horizon,
    (M.isFilteredPreBrownian.localItoIntegral_sub_indist M.ae_continuous_brownian (hπ i)
      (hS_loc.const_mul (Prm.concernWeight i / M.numAgents))).ae_eq_eval M.horizon]
    with ω hprod hsum hmul hsub
  have hdrift_eq : (∫ s in Set.Ioc 0 M.horizon, π i s ω *
        (M.drift + g (meanStrategy π s ω)) ∂nnvolume) -
      (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i,
        (∫ s in Set.Ioc 0 M.horizon, π j s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume) =
      ∫ s in Set.Ioc 0 M.horizon, φ s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume := by
    rw [← integral_finsetSum _ fun j _ ↦ hprod j, ← integral_const_mul,
      ← integral_sub (hprod i) ((integrable_finsetSum _ fun j _ ↦ hprod j).const_mul _)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [φ]; simp only [← Finset.sum_mul]; ring
  have hito_eq : M.isFilteredPreBrownian.localItoIntegral (π i) M.horizon ω -
      (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i,
        M.isFilteredPreBrownian.localItoIntegral (π j) M.horizon ω =
      M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω := by
    rw [hφ_eq, hsub]; dsimp only [Pi.sub_apply]; rw [hmul, hsum]
  simp only [nonlinearCaraRelativeTerminalWealth_apply, nonlinearCaraWealth_apply,
    caraAuxInitialCapital_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hdrift_eq, ← hito_eq]; ring

private lemma nonlinearCaraRelativeTerminalWealth_eq_of_integrableOn {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) {π_i : ℝ≥0 → Ω → ℝ}
    (hπ_i : IsAdmissibleStrategy M π_i)
    (hInt : IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i)) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let c := (Prm.concernWeight i / M.numAgents) * otherSum
    let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦ π_i t ω - c
    nonlinearCaraRelativeTerminalWealth M Prm g (Function.update other i π_i) i =ᵐ[M.prob]
      fun ω ↦ caraAuxInitialCapital M Prm i +
        (∫ s in Set.Ioc 0 M.horizon, φ s ω *
          (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume) +
        M.volatility * M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω := by
  intro otherSum c φ
  have := M.isProbabilityMeasure
  let π := Function.update other i π_i
  have hπ_adm : ∀ j, IsAdmissibleStrategy M (π j) := update_admissible M hOther hπ_i
  have hred := nonlinearCaraRelativeTerminalWealth_eq_reduced_of_integrableOn M Prm g hπ_adm hInt i
  have hφ_eq : (fun t ω ↦ π i t ω - (Prm.concernWeight i / M.numAgents) *
      ∑ j ∈ Finset.univ.erase i, π j t ω) = φ := by
    ext t ω
    have hsum : (∑ j ∈ Finset.univ.erase i, π j t ω) = otherSum :=
      Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [π]
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hOther j (Finset.ne_of_mem_erase hj)]
    have hi : π i t ω = π_i t ω := by simp only [π, Function.update_self]
    rw [hi, hsum]
  filter_upwards [hred] with ω hω
  have hg_eq (s : ℝ≥0) : g (meanStrategy π s ω) =
      nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω) := by
    rw [nonlinearEffectiveImpact_apply, meanStrategy_update_const hOther]
  have hφ_pt (s : ℝ≥0) :
      π i s ω - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, π j s ω =
        φ s ω := congrFun (congrFun hφ_eq s) ω
  rw [hω, hφ_eq]
  simp_rw [hg_eq, hφ_pt]

/-- Closed-form evaluation of `nonlinearCaraObjective` and `nonlinearCaraBochnerObjective` at any
constant strategy `fun _ _ ↦ a` when the other investors play constants `cOther`. -/
theorem nonlinearCaraObjective_const {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (a : ℝ) :
    let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
    let aux := nonlinearCaraAuxObj M Prm g i otherSum a
    let val := -Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
      (1 / Prm.riskTolerance i) * aux * (M.horizon : ℝ))
    Integrable (nonlinearCaraDisutility M Prm g (Function.update other i (fun _ _ ↦ a)) i)
        M.prob ∧
      nonlinearCaraBochnerObjective M Prm g i (Function.update other i (fun _ _ ↦ a)) = val ∧
      nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a)) = (val : EReal) := by
  intro otherSum aux val
  have := M.isProbabilityMeasure
  let π := Function.update other i (fun _ _ ↦ a)
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  have hInt : IsNonlinearCaraDriftIntegrable M g π := fun j ↦ .of_forall fun ω ↦ by
    have hmean_const : ∀ s, g (meanStrategy π s ω) = g ((a + otherSum) / M.numAgents) := fun s ↦ by
      dsimp only [π]
      rw [meanStrategy_update_const hOther, ← add_div]
    have hconst : (fun s ↦ π j s ω * (M.drift + g (meanStrategy π s ω))) =
        fun _ ↦ π j 0 ω * (M.drift + g ((a + otherSum) / M.numAgents)) := by
      ext s; rw [hmean_const s]
      by_cases hij : j = i
      · subst hij; simp [π]
      · simp [π, Function.update_of_ne hij, hOther j hij]
    rw [hconst]
    exact integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hrel := nonlinearCaraRelativeTerminalWealth_eq_of_integrableOn M Prm g hOther
    (isAdmissibleStrategy_const M a) hInt
  let A : ℝ := -(1 / Prm.riskTolerance i) * (caraAuxInitialCapital M Prm i +
    (a - c) * (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum a) * (M.horizon : ℝ))
  let B : ℝ := -(1 / Prm.riskTolerance i) * (M.volatility * (a - c))
  have hAe : nonlinearCaraDisutility M Prm g π i =ᵐ[M.prob]
      fun ω ↦ Real.exp (A + B * M.brownian M.horizon ω) := by
    filter_upwards [hrel,
      (M.isFilteredPreBrownian.localItoIntegral_const_indist M.ae_continuous_brownian
        (ξ := fun _ ↦ a - c) stronglyMeasurable_const).ae_eq_eval M.horizon,
      M.isFilteredPreBrownian.eval_zero_ae_eq_zero] with ω hω hI hW0
    have hint : ∫ s in Set.Ioc 0 M.horizon,
        (a - c) * (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum a) ∂nnvolume =
        (a - c) * (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum a) *
          (M.horizon : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
    rw [nonlinearCaraDisutility_apply, hω, hint, hI, hW0, sub_zero]
    congr 1; dsimp only [A, B]; ring
  have hint_dis := (integrable_exp_linear_brownian M.isFilteredPreBrownian M.horizon A B).congr
    hAe.symm
  have hboch : nonlinearCaraBochnerObjective M Prm g i π = val := by
    rw [nonlinearCaraBochnerObjective_def]
    simp_rw [nonlinearCaraUtility_apply]
    rw [integral_neg, integral_congr_ae hAe,
      integral_exp_linear_brownian M.isFilteredPreBrownian M.horizon A B]
    dsimp only [A, B, val, aux, nonlinearCaraAuxObj_apply, c, otherSum]
    congr 2; ring
  have hut_int : Integrable (nonlinearCaraUtility M Prm g π i) M.prob :=
    hint_dis.neg.congr (.of_forall fun _ ↦ rfl)
  exact ⟨hint_dis, hboch, (nonlinearCaraObjective_eq_of_integrable M Prm g i π hut_int).trans
    (by rw [hboch])⟩

/-- For continuous `g` and drift-integrable admissible strategies `π`, `nonlinearCaraObjective` is
strictly negative. -/
theorem nonlinearCaraObjective_lt_zero {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ} (hg : Continuous g)
    {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (hπ : ∀ j, IsAdmissibleStrategy M (π j))
    (hInt : IsNonlinearCaraDriftIntegrable M g π) (i : Fin M.numAgents) :
    nonlinearCaraObjective M Prm g i π < (0 : EReal) := by
  have := M.isProbabilityMeasure
  let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    π i t ω - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, π j t ω
  let relRed : Ω → ℝ := fun ω ↦ caraAuxInitialCapital M Prm i +
    (∫ s in Set.Ioc 0 M.horizon, φ s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume) +
    M.volatility * M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω
  have hred := nonlinearCaraRelativeTerminalWealth_eq_reduced_of_integrableOn M Prm g hπ hInt i
  have hrel_asm :
      AEStronglyMeasurable (nonlinearCaraRelativeTerminalWealth M Prm g π i) M.prob := by
    have hw := fun j ↦ aestronglyMeasurable_nonlinearCaraWealth M hg hπ j
    refine (hw i).sub ((Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hw j).const_mul _)
  have hred_asm : AEStronglyMeasurable relRed M.prob := hrel_asm.congr hred
  have hdis_asm : AEStronglyMeasurable
      (fun ω ↦ Real.exp (-(1 / Prm.riskTolerance i) * relRed ω)) M.prob :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (hred_asm.const_mul (-(1 / Prm.riskTolerance i)))
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (nonlinearCaraDisutility M Prm g π i ω) ∂M.prob =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * relRed ω)) ∂M.prob :=
    lintegral_congr_ae (hred.mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [nonlinearCaraDisutility_apply, hω])
  have hlint_pos : 0 < ∫⁻ ω, ENNReal.ofReal (nonlinearCaraDisutility M Prm g π i ω) ∂M.prob := by
    rw [hlint_eq]
    change 0 < ∫⁻ ω,
      (ENNReal.ofReal ∘ fun ω ↦ Real.exp (-(1 / Prm.riskTolerance i) * relRed ω)) ω ∂M.prob
    rw [pos_iff_ne_zero]
    intro hzero
    rw [lintegral_eq_zero_iff'
      (ENNReal.measurable_ofReal.comp_aemeasurable hdis_asm.aemeasurable)] at hzero
    obtain ⟨ω, hω⟩ := hzero.exists
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hω
  rw [nonlinearCaraObjective_def]
  simpa only [neg_zero] using EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_pos.mpr hlint_pos)

end NonlinearHelpers

/-! ### 2. Proposition 4.1: Superlinear Price Impact Nonexistence -/

section SuperlinearNonexistence

/-- Under superlinear growth at `+∞` (`g x / x → +∞` as `x → +∞`), `nonlinearCaraAuxObj` diverges
to `+∞` as `a → +∞`. -/
theorem tendsto_nonlinearCaraAuxObj_atTop_of_superlinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (i : Fin M.numAgents) (otherSum : ℝ)
    (hg_top : Tendsto (fun x ↦ g x / x) atTop atTop) :
    Tendsto (nonlinearCaraAuxObj M Prm g i otherSum) atTop atTop := by
  have hn := M.numAgents_coe_pos
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  let κ := M.volatility ^ 2 / (2 * Prm.riskTolerance i)
  let K : ℝ := M.numAgents * (κ + 1)
  have hx_tend : Tendsto (fun a : ℝ ↦ (a + otherSum) / M.numAgents) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hn
  have hgx_ev : ∀ᶠ a in atTop,
      K ≤ g ((a + otherSum) / M.numAgents) / ((a + otherSum) / M.numAgents) :=
    (hg_top.comp hx_tend).eventually_ge_atTop K
  have hlin_ev : ∀ᶠ a in atTop,
      a ^ 2 / 2 ≤ (a - c) * (M.drift + K * ((a + otherSum) / M.numAgents)) - κ * (a - c) ^ 2 := by
    have hquad_eq : ∀ a : ℝ,
        ((a - c) * (M.drift + K * ((a + otherSum) / M.numAgents)) - κ * (a - c) ^ 2) - a ^ 2 / 2 =
          a ^ 2 / 2 + a * (M.drift + (κ + 1) * (otherSum - c) + 2 * κ * c) -
            (c * M.drift + (κ + 1) * c * otherSum + κ * c ^ 2) := fun a ↦ by
      dsimp only [K]; field_simp [hn.ne']; ring
    have ht : Tendsto (fun a : ℝ ↦
        a ^ 2 / 2 + a * (M.drift + (κ + 1) * (otherSum - c) + 2 * κ * c) -
          (c * M.drift + (κ + 1) * c * otherSum + κ * c ^ 2)) atTop atTop := by
      have h1 : Tendsto (fun a : ℝ ↦
          a * (a / 2 + (M.drift + (κ + 1) * (otherSum - c) + 2 * κ * c))) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀
          ((Tendsto.atTop_div_const two_pos tendsto_id).atTop_add tendsto_const_nhds)
      exact (Tendsto.atTop_add h1
        (tendsto_const_nhds (x := -(c * M.drift + (κ + 1) * c * otherSum + κ * c ^ 2)))).congr
        fun a ↦ by ring
    filter_upwards [ht.eventually_ge_atTop 0] with a ha
    linarith [hquad_eq a]
  have hsq_atTop : Tendsto (fun a : ℝ ↦ a ^ 2 / 2) atTop atTop :=
    (Tendsto.atTop_div_const two_pos (tendsto_id.atTop_mul_atTop₀ tendsto_id)).congr fun a ↦ by
      dsimp only [id_eq]; ring
  refine tendsto_atTop_mono' atTop ?_ hsq_atTop
  filter_upwards [hgx_ev, hx_tend.eventually_gt_atTop 0, eventually_gt_atTop c, hlin_ev]
    with a hgx hxpos hac hlb
  have hg_ge : K * ((a + otherSum) / M.numAgents) ≤ g ((a + otherSum) / M.numAgents) :=
    (le_div_iff₀ hxpos).mp hgx
  have h1 : (a - c) * (M.drift + K * ((a + otherSum) / M.numAgents)) ≤
      (a - c) * (M.drift + g ((a + otherSum) / M.numAgents)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hac).le
  rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply, ← add_div]
  dsimp only [c, κ] at hlb h1 ⊢
  linarith

/-- Under superlinear growth at `-∞` (`g x / x → +∞` as `x → -∞`), `nonlinearCaraAuxObj` diverges
to `+∞` as `a → -∞`. -/
theorem tendsto_nonlinearCaraAuxObj_atBot_of_superlinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (i : Fin M.numAgents) (otherSum : ℝ)
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot atTop) :
    Tendsto (nonlinearCaraAuxObj M Prm g i otherSum) atBot atTop := by
  have hn := M.numAgents_coe_pos
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  let κ := M.volatility ^ 2 / (2 * Prm.riskTolerance i)
  let K : ℝ := M.numAgents * (κ + 1)
  have hx_tend : Tendsto (fun a : ℝ ↦ (a + otherSum) / M.numAgents) atBot atBot :=
    Tendsto.atBot_div_const hn (tendsto_id.atBot_add tendsto_const_nhds)
  have hgx_ev : ∀ᶠ a in atBot,
      K ≤ g ((a + otherSum) / M.numAgents) / ((a + otherSum) / M.numAgents) :=
    (hg_bot.comp hx_tend).eventually_ge_atTop K
  have hlin_ev : ∀ᶠ a in atBot,
      a ^ 2 / 2 ≤ (a - c) * (M.drift + K * ((a + otherSum) / M.numAgents)) - κ * (a - c) ^ 2 := by
    have hquad_eq : ∀ a : ℝ,
        ((a - c) * (M.drift + K * ((a + otherSum) / M.numAgents)) - κ * (a - c) ^ 2) - a ^ 2 / 2 =
          (-a) * ((-a) / 2 - (M.drift + (κ + 1) * (otherSum - c) + 2 * κ * c)) -
            (c * M.drift + (κ + 1) * c * otherSum + κ * c ^ 2) := fun a ↦ by
      dsimp only [K]; field_simp [hn.ne']; ring
    have ht : Tendsto (fun a : ℝ ↦
        (-a) * ((-a) / 2 - (M.drift + (κ + 1) * (otherSum - c) + 2 * κ * c)) -
          (c * M.drift + (κ + 1) * c * otherSum + κ * c ^ 2)) atBot atTop :=
      (Tendsto.atTop_add (tendsto_neg_atBot_atTop.atTop_mul_atTop₀
        (Tendsto.atTop_add (Tendsto.atTop_div_const two_pos tendsto_neg_atBot_atTop)
          (tendsto_const_nhds (x := -(M.drift + (κ + 1) * (otherSum - c) + 2 * κ * c)))))
        (tendsto_const_nhds (x := -(c * M.drift + (κ + 1) * c * otherSum + κ * c ^ 2)))).congr
        fun a ↦ by ring
    filter_upwards [ht.eventually_ge_atTop 0] with a ha
    linarith [hquad_eq a]
  have hsq_atBot : Tendsto (fun a : ℝ ↦ a ^ 2 / 2) atBot atTop :=
    (Tendsto.atTop_div_const two_pos
      (tendsto_neg_atBot_atTop.atTop_mul_atTop₀ tendsto_neg_atBot_atTop)).congr fun a ↦ by ring
  refine tendsto_atTop_mono' atBot ?_ hsq_atBot
  filter_upwards [hgx_ev, hx_tend.eventually_lt_atBot 0, eventually_lt_atBot c, hlin_ev]
    with a hgx hxneg hac hlb
  have hg_le : g ((a + otherSum) / M.numAgents) ≤ K * ((a + otherSum) / M.numAgents) :=
    (le_div_iff_of_neg hxneg).mp hgx
  have h1 : (a - c) * (M.drift + K * ((a + otherSum) / M.numAgents)) ≤
      (a - c) * (M.drift + g ((a + otherSum) / M.numAgents)) :=
    mul_le_mul_of_nonpos_left (by linarith) (sub_neg.mpr hac).le
  rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply, ← add_div]
  dsimp only [c, κ] at hlb h1 ⊢
  linarith

private lemma nonlinearCara_const_strictly_improves {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (hg_sup : Tendsto (fun x ↦ g x / x) atTop atTop ∨ Tendsto (fun x ↦ g x / x) atBot atTop)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (r : ℝ) (hr : r < 0) :
    ∃ a : ℝ,
      (r : EReal) < nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a)) := by
  let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
  have hex_aux (M_target : ℝ) : ∃ a : ℝ, M_target ≤ nonlinearCaraAuxObj M Prm g i otherSum a := by
    rcases hg_sup with htop | hbot
    · exact ((tendsto_nonlinearCaraAuxObj_atTop_of_superlinear M Prm g i otherSum htop).eventually
        (eventually_ge_atTop M_target)).exists
    · exact ((tendsto_nonlinearCaraAuxObj_atBot_of_superlinear M Prm g i otherSum hbot).eventually
        (eventually_ge_atTop M_target)).exists
  have hδ := Prm.riskTolerance_pos i
  have hT := M.horizon_coe_pos
  let M_target : ℝ := (-(Prm.riskTolerance i * Real.log (-r)) -
    caraAuxInitialCapital M Prm i) / (M.horizon : ℝ) + 1
  obtain ⟨a, ha⟩ := hex_aux M_target
  refine ⟨a, ?_⟩
  rw [(nonlinearCaraObjective_const M Prm g hOther a).2.2, EReal.coe_lt_coe_iff]
  have hexp_lt : Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
      (1 / Prm.riskTolerance i) * nonlinearCaraAuxObj M Prm g i otherSum a * (M.horizon : ℝ)) <
      -r := by
    rw [← Real.exp_log (neg_pos.mpr hr)]
    refine Real.exp_lt_exp.mpr ?_
    have hMT : (M_target - 1) * (M.horizon : ℝ) =
        -(Prm.riskTolerance i * Real.log (-r)) - caraAuxInitialCapital M Prm i := by
      dsimp only [M_target]; field_simp [hT.ne']; ring
    have hmul : M_target * (M.horizon : ℝ) ≤
        nonlinearCaraAuxObj M Prm g i otherSum a * (M.horizon : ℝ) :=
      mul_le_mul_of_nonneg_right ha hT.le
    have hlt_aux : -(Prm.riskTolerance i * Real.log (-r)) - caraAuxInitialCapital M Prm i <
        nonlinearCaraAuxObj M Prm g i otherSum a * (M.horizon : ℝ) := by linarith
    have hmul2 := mul_lt_mul_of_pos_left hlt_aux (one_div_pos.mpr hδ)
    have hlog_eq : (1 / Prm.riskTolerance i) *
        (-(Prm.riskTolerance i * Real.log (-r)) - caraAuxInitialCapital M Prm i) =
        -Real.log (-r) - (1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i := by
      field_simp [hδ.ne']
    linarith
  linarith

/-- Whenever `g` is continuous and superlinear at either `+∞` or `-∞`, every drift-integrable
admissible strategy `π_i ∈ IsAdmissibleStrategy M` is strictly outperformed in
`nonlinearCaraObjective` by some constant strategy `fun _ _ ↦ a` (given constant strategies
`cOther` for the remaining investors). -/
theorem nonlinearCara_no_optimal_of_superlinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_sup : Tendsto (fun x ↦ g x / x) atTop atTop ∨ Tendsto (fun x ↦ g x / x) atBot atTop)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i)
    (hInt : IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i)) :
    ∃ a : ℝ, nonlinearCaraObjective M Prm g i (Function.update other i π_i) <
      nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a)) := by
  have hlt0 :=
    nonlinearCaraObjective_lt_zero M Prm hg_cont (update_admissible M hOther hπ_i) hInt i
  cases hobj : nonlinearCaraObjective M Prm g i (Function.update other i π_i) with
  | bot =>
    refine ⟨0, ?_⟩
    rw [(nonlinearCaraObjective_const M Prm g hOther 0).2.2]
    exact EReal.bot_lt_coe _
  | top =>
    exfalso; rw [hobj] at hlt0; exact not_lt_of_ge (le_top : (0 : EReal) ≤ ⊤) hlt0
  | coe r =>
    rw [hobj] at hlt0
    exact nonlinearCara_const_strictly_improves M Prm g hg_sup other hOther r
      (by simpa only [← EReal.coe_zero, EReal.coe_lt_coe_iff] using hlt0)

/-- Whenever `g` is continuous and superlinear at either `+∞` or `-∞`, every bounded admissible
strategy `π_i` (satisfying `IsAdmissibleStrategy M π_i ∧ IsBoundedStrategy M π_i` or
`IsGlobalBoundedStrategy M π_i`) is strictly outperformed in `nonlinearCaraObjective` by some
constant strategy `fun _ _ ↦ a`. -/
theorem nonlinearCara_no_optimal_of_bounded_superlinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_sup : Tendsto (fun x ↦ g x / x) atTop atTop ∨ Tendsto (fun x ↦ g x / x) atBot atTop)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) :
    (∀ π_i, IsAdmissibleStrategy M π_i → IsBoundedStrategy M π_i →
      ∃ a : ℝ, nonlinearCaraObjective M Prm g i (Function.update other i π_i) <
        nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a))) ∧
    (∀ π_i, IsGlobalBoundedStrategy M π_i →
      ∃ a : ℝ, nonlinearCaraObjective M Prm g i (Function.update other i π_i) <
        nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a))) :=
  ⟨fun _ hadm hbdd ↦ nonlinearCara_no_optimal_of_superlinear M Prm hg_cont hg_sup other hOther hadm
      (isNonlinearCaraDriftIntegrable_of_bounded M hg_cont hOther hadm hbdd),
    fun _ hgbdd ↦ nonlinearCara_no_optimal_of_superlinear M Prm hg_cont hg_sup other hOther
      hgbdd.isAdmissibleStrategy (isNonlinearCaraDriftIntegrable_of_bounded M hg_cont hOther
        hgbdd.isAdmissibleStrategy hgbdd.isBoundedStrategy)⟩

/-- Nonexistence of an optimal strategy in any drift-integrable admissible strategy class `adm`
containing all constants under superlinear growth of `g`. -/
theorem nonlinearCara_not_optimal_in_class_of_superlinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_sup : Tendsto (fun x ↦ g x / x) atTop atTop ∨ Tendsto (fun x ↦ g x / x) atBot atTop)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {adm : Set (ℝ≥0 → Ω → ℝ)} (hadm_const : ∀ a : ℝ, (fun _ _ ↦ a) ∈ adm)
    (hadm_sub : ∀ π ∈ adm, IsAdmissibleStrategy M π)
    (hadm_int : ∀ π_i ∈ adm, IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i))
    (π_i : ℝ≥0 → Ω → ℝ) (hπ_mem : π_i ∈ adm) :
    ∃ σ ∈ adm, nonlinearCaraObjective M Prm g i (Function.update other i π_i) <
      nonlinearCaraObjective M Prm g i (Function.update other i σ) := by
  obtain ⟨a, ha⟩ := nonlinearCara_no_optimal_of_superlinear M Prm hg_cont hg_sup other hOther
    (hadm_sub π_i hπ_mem) (hadm_int π_i hπ_mem)
  exact ⟨fun _ _ ↦ a, hadm_const a, ha⟩

/-- Under superlinear growth of `g`, no constant strategy profile `fun j _ _ ↦ c j` is a Nash
equilibrium over any strategy class `adm` containing all constant strategies. -/
theorem nonlinearCara_no_constant_nash_of_superlinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ}
    (hg_sup : Tendsto (fun x ↦ g x / x) atTop atTop ∨ Tendsto (fun x ↦ g x / x) atBot atTop)
    {adm : Set (ℝ≥0 → Ω → ℝ)} (hadm_const : ∀ a : ℝ, (fun _ _ ↦ a) ∈ adm)
    (c : Fin M.numAgents → ℝ) :
    ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ adm) (nonlinearCaraObjective M Prm g)
      (fun j _ _ ↦ c j) := by
  intro hNash
  let i : Fin M.numAgents := M.agentZero
  let π : Fin M.numAgents → ℝ≥0 → Ω → ℝ := fun j _ _ ↦ c j
  have hπ_upd : Function.update π i (fun _ _ ↦ c i) = π := Function.update_eq_self i π
  obtain ⟨_, _, hval_eq⟩ := nonlinearCaraObjective_const M Prm g (other := π) (cOther := c)
    (fun _ _ ↦ rfl) (c i)
  rw [hπ_upd] at hval_eq
  set val : ℝ := -Real.exp
    (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
      (1 / Prm.riskTolerance i) *
        nonlinearCaraAuxObj M Prm g i (∑ j ∈ Finset.univ.erase i, c j) (c i) * (M.horizon : ℝ))
  have hval_lt : val < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  obtain ⟨a, ha⟩ :=
    nonlinearCara_const_strictly_improves M Prm g hg_sup π (fun _ _ ↦ rfl) val hval_lt
  rw [← hval_eq] at ha
  exact not_lt_of_ge (hNash.2 i (fun _ _ ↦ a) (hadm_const a)) ha

end SuperlinearNonexistence

/-! ### 3. Proposition 4.2: Sublinear Price Impact Optimality & Admissibility Separation -/

section SublinearOptimality

private lemma nonlinearCaraAuxObj_tendsto_atBot {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ}
    (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0))
    (i : Fin M.numAgents) (otherSum : ℝ) :
    Tendsto (nonlinearCaraAuxObj M Prm g i otherSum) (cocompact ℝ) atBot := by
  have hn := M.numAgents_coe_pos
  have hδ := Prm.riskTolerance_pos i
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  let κ := M.volatility ^ 2 / (2 * Prm.riskTolerance i)
  have hκ_pos : 0 < κ := div_pos (sq_pos_of_pos M.volatility_pos) (mul_pos two_pos hδ)
  let ε : ℝ := M.numAgents * (κ / 4)
  have hε_pos : 0 < ε := mul_pos hn (div_pos hκ_pos (by norm_num))
  have hx_top : Tendsto (fun a : ℝ ↦ (a + otherSum) / M.numAgents) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hn
  have hx_bot : Tendsto (fun a : ℝ ↦ (a + otherSum) / M.numAgents) atBot atBot :=
    Tendsto.atBot_div_const hn (tendsto_id.atBot_add tendsto_const_nhds)
  have hquad_bot (F : Filter ℝ) (hF : Tendsto (fun a : ℝ ↦ |a|) F atTop) :
      Tendsto (fun a : ℝ ↦
        (a - c) * (M.drift + (κ / 4) * (a + otherSum)) - κ * (a - c) ^ 2) F atBot := by
    have heq : ∀ a : ℝ,
        (a - c) * (M.drift + (κ / 4) * (a + otherSum)) - κ * (a - c) ^ 2 =
          (-3 / 4 * κ) * a ^ 2 + (M.drift + (κ / 4) * (otherSum - c) + 2 * κ * c) * a -
            (c * M.drift + (κ / 4) * c * otherSum + κ * c ^ 2) := fun a ↦ by ring
    simp_rw [heq]
    let B := M.drift + (κ / 4) * (otherSum - c) + 2 * κ * c
    let C := c * M.drift + (κ / 4) * c * otherSum + κ * c ^ 2
    have hupper : ∀ᶠ a in F, (-3 / 4 * κ) * a ^ 2 + B * a - C ≤ (-κ / 2) * |a| := by
      have h1 : ∀ᶠ a in F, (|B| + |C| + κ / 2) / (3 / 4 * κ) + 1 ≤ |a| :=
        hF.eventually_ge_atTop _
      filter_upwards [h1] with a ha
      have hmin : (1 : ℝ) ≤ (|B| + |C| + κ / 2) / (3 / 4 * κ) + 1 := by
        have hdiv0 : 0 ≤ (|B| + |C| + κ / 2) / (3 / 4 * κ) :=
          div_nonneg (by positivity) (by positivity)
        linarith
      have ha1 : 1 ≤ |a| := hmin.trans ha
      have hBa : B * a ≤ |B| * |a| := (le_abs_self _).trans_eq (abs_mul B a)
      have hC : -C ≤ |C| * |a| := by
        calc -C ≤ |C| := neg_le_abs C
          _ = |C| * 1 := (mul_one _).symm
          _ ≤ |C| * |a| := mul_le_mul_of_nonneg_left ha1 (abs_nonneg C)
      have hmul := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (3 / 4 * κ) * |a|)
      have hdiv_eq : (3 / 4 * κ) * |a| * ((|B| + |C| + κ / 2) / (3 / 4 * κ) + 1) =
          (|B| + |C| + κ / 2) * |a| + (3 / 4 * κ) * |a| := by
        field_simp [hκ_pos.ne']
      rw [hdiv_eq] at hmul
      have hsq : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    have ht_bot : Tendsto (fun a : ℝ ↦ (-κ / 2) * |a|) F atBot :=
      (tendsto_neg_atTop_atBot.comp (hF.const_mul_atTop (div_pos hκ_pos two_pos))).congr
        fun a ↦ by dsimp only [Function.comp_apply]; ring
    exact tendsto_atBot_mono' F hupper ht_bot
  have htop_lim : Tendsto (nonlinearCaraAuxObj M Prm g i otherSum) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ (hquad_bot atTop tendsto_abs_atTop_atTop)
    filter_upwards [(hg_top.comp hx_top).eventually (Metric.ball_mem_nhds (0 : ℝ) hε_pos),
      hx_top.eventually_gt_atTop 0, eventually_gt_atTop c] with a hball hxpos hac
    have hle : g ((a + otherSum) / M.numAgents) / ((a + otherSum) / M.numAgents) ≤ ε := by
      have habs : |g ((a + otherSum) / M.numAgents) / ((a + otherSum) / M.numAgents)| < ε := by
        dsimp only [Function.comp_apply] at hball
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
      exact (le_abs_self _).trans habs.le
    have hg_le : g ((a + otherSum) / M.numAgents) ≤ (κ / 4) * (a + otherSum) := by
      have h1 := (div_le_iff₀ hxpos).mp hle
      have h2 : ε * ((a + otherSum) / M.numAgents) = (κ / 4) * (a + otherSum) := by
        dsimp only [ε]; field_simp [hn.ne']
      linarith
    rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply, ← add_div]
    have hmul : (a - c) * (M.drift + g ((a + otherSum) / M.numAgents)) ≤
        (a - c) * (M.drift + (κ / 4) * (a + otherSum)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hac).le
    dsimp only [c, κ] at hmul ⊢
    linarith
  have hbot_lim : Tendsto (nonlinearCaraAuxObj M Prm g i otherSum) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (hquad_bot atBot tendsto_abs_atBot_atTop)
    filter_upwards [(hg_bot.comp hx_bot).eventually (Metric.ball_mem_nhds (0 : ℝ) hε_pos),
      hx_bot.eventually_lt_atBot 0, eventually_lt_atBot c] with a hball hxneg hac
    have hle : g ((a + otherSum) / M.numAgents) / ((a + otherSum) / M.numAgents) ≤ ε := by
      have habs : |g ((a + otherSum) / M.numAgents) / ((a + otherSum) / M.numAgents)| < ε := by
        dsimp only [Function.comp_apply] at hball
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
      exact (le_abs_self _).trans habs.le
    have hg_ge : (κ / 4) * (a + otherSum) ≤ g ((a + otherSum) / M.numAgents) := by
      have h1 : ε * ((a + otherSum) / M.numAgents) ≤ g ((a + otherSum) / M.numAgents) :=
        (div_le_iff_of_neg hxneg).mp hle
      have h2 : ε * ((a + otherSum) / M.numAgents) = (κ / 4) * (a + otherSum) := by
        dsimp only [ε]; field_simp [hn.ne']
      linarith
    rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply, ← add_div]
    have hmul : (a - c) * (M.drift + g ((a + otherSum) / M.numAgents)) ≤
        (a - c) * (M.drift + (κ / 4) * (a + otherSum)) :=
      mul_le_mul_of_nonpos_left (by linarith) (sub_neg.mpr hac).le
    dsimp only [c, κ] at hmul ⊢
    linarith
  rw [cocompact_eq_atBot_atTop]
  exact hbot_lim.sup htop_lim

/-- If `g` is continuous and sublinear (`g x / x → 0` as `x → ±∞`), then
`nonlinearCaraAuxObj M Prm g i otherSum` attains a finite global maximum on `ℝ`. -/
theorem nonlinearCaraAuxObj_exists_max {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0))
    (i : Fin M.numAgents) (otherSum : ℝ) :
    ∃ aStar : ℝ, ∀ a : ℝ,
      nonlinearCaraAuxObj M Prm g i otherSum a ≤ nonlinearCaraAuxObj M Prm g i otherSum aStar := by
  have hcont : Continuous (nonlinearCaraAuxObj M Prm g i otherSum) := by
    have hg_comp : Continuous (fun a ↦ nonlinearEffectiveImpact M.numAgents g otherSum a) := by
      simp_rw [nonlinearEffectiveImpact_apply]
      exact hg_cont.comp ((continuous_id.div_const _).add continuous_const)
    exact ((continuous_id.sub continuous_const).mul (continuous_const.add hg_comp)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  exact hcont.exists_forall_ge (nonlinearCaraAuxObj_tendsto_atBot M Prm hg_top hg_bot i otherSum)

private lemma linear_growth_of_sublinear {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C + |x| := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hg_top.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hg_bot.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R : ℝ := max 1 (max R₁ (-R₂))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine ⟨max 0 M₀, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-R) R
  · exact (le_trans (by simpa [Real.norm_eq_abs] using hM₀ x hx) (le_max_right 0 M₀)).trans
      (le_add_of_nonneg_right (abs_nonneg x))
  · have hlt : R < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx1 | hx2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact hx2
    have hdiv : |g x / x| < 1 := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · have hxR₂ : x ≤ R₂ := by
          have : -x = |x| := (abs_of_neg hx0).symm
          linarith [le_max_right R₁ (-R₂), le_max_right (1 : ℝ) (max R₁ (-R₂))]
        simpa only [Real.dist_eq, sub_zero] using hR₂ x hxR₂
      · have hxR₁ : R₁ ≤ x := by
          have : x = |x| := (abs_of_nonneg hx0).symm
          linarith [le_max_left R₁ (-R₂), le_max_right (1 : ℝ) (max R₁ (-R₂))]
        simpa only [Real.dist_eq, sub_zero] using hR₁ x hxR₁
    have hgx : |g x| ≤ |x| := by
      have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlt; linarith
      rw [abs_div] at hdiv
      exact (div_lt_one (abs_pos.mpr hx_ne)).mp hdiv |>.le
    exact hgx.trans (le_add_of_nonneg_left (le_max_left 0 M₀))

private lemma nonlinearCara_ae_integrableOn_of_sublinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0))
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) (j : Fin M.numAgents) :
    ∀ᵐ ω ∂M.prob, IntegrableOn (fun s ↦ Function.update other i π_i j s ω *
      (M.drift + g (meanStrategy (Function.update other i π_i) s ω)))
      (Set.Ioc 0 M.horizon) nnvolume := by
  have := M.isProbabilityMeasure
  obtain ⟨C, hC0, hCg⟩ := linear_growth_of_sublinear hg_cont hg_top hg_bot
  let π := Function.update other i π_i
  have hπ_adm : ∀ k, IsAdmissibleStrategy M (π k) := update_admissible M hOther hπ_i
  have hmean := meanStrategy_isAdmissibleStrategy hπ_adm
  have hint_pred : IsStronglyPredictable M.filtration
      (fun s ω ↦ π j s ω * (M.drift + g (meanStrategy π s ω))) :=
    (hπ_adm j).isStronglyPredictable.mul
      (stronglyMeasurable_const.add (hg_cont.comp_stronglyMeasurable hmean.isStronglyPredictable))
  filter_upwards [(hπ_adm j).ae_integrableOn_sq, hmean.ae_integrableOn_sq] with ω hj hm
  have haesm : AEStronglyMeasurable
      (fun s ↦ π j s ω * (M.drift + g (meanStrategy π s ω)))
      (nnvolume.restrict (Set.Ioc 0 M.horizon)) :=
    (((hint_pred.mono M.filtration.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hdom : IntegrableOn (fun s ↦ (|M.drift| + C + 1) * ((π j s ω) ^ 2 + 1) +
      ((π j s ω) ^ 2 + (meanStrategy π s ω) ^ 2)) (Set.Ioc 0 M.horizon) nnvolume :=
    (((hj M.horizon).add
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))).const_mul _).add
      ((hj M.horizon).add (hm M.horizon))
  refine hdom.mono' haesm (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |M.drift + g (meanStrategy π s ω)| ≤ |M.drift| + C + |meanStrategy π s ω| := by
    calc |M.drift + g (meanStrategy π s ω)|
        ≤ |M.drift| + |g (meanStrategy π s ω)| := abs_add_le _ _
      _ ≤ |M.drift| + (C + |meanStrategy π s ω|) := add_le_add le_rfl (hCg _)
      _ = _ := by ring
  have hsq1 : |π j s ω| ≤ (π j s ω) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|π j s ω| - 1), sq_abs (π j s ω)]
  have hsq2 : |π j s ω| * |meanStrategy π s ω| ≤ (π j s ω) ^ 2 + (meanStrategy π s ω) ^ 2 := by
    nlinarith [sq_nonneg (|π j s ω| - |meanStrategy π s ω|), sq_abs (π j s ω),
      sq_abs (meanStrategy π s ω)]
  have hmul1 : |π j s ω| * (|M.drift| + C) ≤ (|M.drift| + C + 1) * ((π j s ω) ^ 2 + 1) := by
    have hdc : 0 ≤ |M.drift| + C := add_nonneg (abs_nonneg _) hC0
    nlinarith
  exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (by linarith)

/-- Under continuous sublinear price impact (`g x / x → 0` as `x → ±∞`), every admissible
unilateral strategy `π_i ∈ IsAdmissibleStrategy M` against constant opponent strategies satisfies
`IsNonlinearCaraDriftIntegrable`. -/
theorem isNonlinearCaraDriftIntegrable_of_sublinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0))
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i) :=
  fun j ↦ nonlinearCara_ae_integrableOn_of_sublinear M hg_cont hg_top hg_bot hOther hπ_i j

private lemma nonlinearCaraAuxObj_integrableOn_of_sublinear {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0)) (i : Fin M.numAgents) (otherSum : ℝ)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsAdmissibleStrategy M π_i) :
    ∀ᵐ ω ∂M.prob, IntegrableOn
      (fun s ↦ nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω))
      (Set.Ioc 0 M.horizon) nnvolume := by
  obtain ⟨Cg, hCg0, hCg_bd⟩ := linear_growth_of_sublinear hg_cont hg_top hg_bot
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  have haux_pred : IsStronglyPredictable M.filtration
      (fun s ω ↦ nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω)) := by
    have hconst : IsStronglyPredictable M.filtration
        (fun (_ : ℝ≥0) (_ : Ω) ↦ otherSum / M.numAgents) := stronglyMeasurable_const
    have harg : IsStronglyPredictable M.filtration
        (fun t ω ↦ π_i t ω / M.numAgents + otherSum / M.numAgents) := by
      rw [show (fun t ω ↦ π_i t ω / M.numAgents + otherSum / M.numAgents) =
          fun t ω ↦ (M.numAgents : ℝ)⁻¹ * π_i t ω + otherSum / M.numAgents from
        funext fun t ↦ funext fun ω ↦ by ring]
      exact (hπ_i.isStronglyPredictable.const_mul ((M.numAgents : ℝ)⁻¹)).add hconst
    simp_rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply]
    exact ((hπ_i.isStronglyPredictable.sub stronglyMeasurable_const).mul
        (stronglyMeasurable_const.add (hg_cont.comp_stronglyMeasurable harg))).sub
      (((hπ_i.isStronglyPredictable.sub stronglyMeasurable_const).pow 2).const_mul _)
  filter_upwards [hπ_i.ae_integrableOn_sq] with ω hπsq
  have haesm : AEStronglyMeasurable
      (fun s ↦ nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω))
      (nnvolume.restrict (Set.Ioc 0 M.horizon)) :=
    (((haux_pred.mono M.filtration.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  let κ := M.volatility ^ 2 / (2 * Prm.riskTolerance i)
  let C₁ := |M.drift| + Cg + |otherSum| / M.numAgents
  let K_sq : ℝ := C₁ + |c| + 1 + 2 * κ
  let K_const : ℝ := (C₁ + |c|) + C₁ * |c| + 2 * κ * c ^ 2
  have hdom : IntegrableOn (fun s ↦ K_sq * (π_i s ω) ^ 2 + K_const)
      (Set.Ioc 0 M.horizon) nnvolume :=
    ((hπsq M.horizon).const_mul K_sq).add
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
  refine hdom.mono' haesm (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply]
  have hC1 : 0 ≤ C₁ := add_nonneg (add_nonneg (abs_nonneg _) hCg0)
    (div_nonneg (abs_nonneg _) M.numAgents_coe_pos.le)
  have hκ0 : 0 ≤ κ := div_nonneg (sq_nonneg _) (mul_pos two_pos (Prm.riskTolerance_pos i)).le
  have hn1 : (1 : ℝ) / M.numAgents ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast M.numAgents_pos)
    M.numAgents_coe_pos.le
  have hbd_g : |g (π_i s ω / M.numAgents + otherSum / M.numAgents)| ≤
      Cg + |π_i s ω| / M.numAgents + |otherSum| / M.numAgents := by
    have h1 := hCg_bd (π_i s ω / M.numAgents + otherSum / M.numAgents)
    have h2 : |π_i s ω / M.numAgents + otherSum / M.numAgents| ≤
        |π_i s ω| / M.numAgents + |otherSum| / M.numAgents := by
      calc |π_i s ω / M.numAgents + otherSum / M.numAgents|
          ≤ |π_i s ω / M.numAgents| + |otherSum / M.numAgents| := abs_add_le _ _
        _ = |π_i s ω| / M.numAgents + |otherSum| / M.numAgents := by
          rw [abs_div, abs_div, _root_.abs_of_nonneg M.numAgents_coe_pos.le]
    linarith
  have hbd_dr : |M.drift + g (π_i s ω / M.numAgents + otherSum / M.numAgents)| ≤
      C₁ + |π_i s ω| := by
    have h3 := abs_add_le M.drift (g (π_i s ω / M.numAgents + otherSum / M.numAgents))
    have h4 : |π_i s ω| / M.numAgents ≤ |π_i s ω| := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using hn1)
    dsimp only [C₁]; linarith
  have hbd_φ : |π_i s ω - c| ≤ |π_i s ω| + |c| := abs_sub _ _
  have h1 : |π_i s ω| ≤ (π_i s ω) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|π_i s ω| - 1), sq_abs (π_i s ω)]
  have h2 : (π_i s ω - c) ^ 2 ≤ 2 * (π_i s ω) ^ 2 + 2 * c ^ 2 := by
    nlinarith [sq_nonneg (π_i s ω + c)]
  have hmul : |(π_i s ω - c) * (M.drift + g (π_i s ω / M.numAgents + otherSum / M.numAgents)) -
      κ * (π_i s ω - c) ^ 2| ≤
      (|π_i s ω| + |c|) * (C₁ + |π_i s ω|) + κ * (2 * (π_i s ω) ^ 2 + 2 * c ^ 2) := by
    calc |(π_i s ω - c) * _ - κ * (π_i s ω - c) ^ 2|
        ≤ |(π_i s ω - c) * _| + |κ * (π_i s ω - c) ^ 2| := abs_sub _ _
      _ = |π_i s ω - c| * |M.drift + _| + κ * (π_i s ω - c) ^ 2 := by
        rw [abs_mul, abs_mul, _root_.abs_of_nonneg hκ0,
          _root_.abs_of_nonneg (sq_nonneg (π_i s ω - c))]
      _ ≤ (|π_i s ω| + |c|) * (C₁ + |π_i s ω|) + κ * (2 * (π_i s ω) ^ 2 + 2 * c ^ 2) :=
        add_le_add
          (mul_le_mul hbd_φ hbd_dr (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h2 hκ0)
  have hsq_p : |π_i s ω| ^ 2 = (π_i s ω) ^ 2 := sq_abs (π_i s ω)
  have hlin_bd : (|π_i s ω| + |c|) * (C₁ + |π_i s ω|) ≤
      (C₁ + |c| + 1) * (π_i s ω) ^ 2 + (C₁ + |c| + C₁ * |c|) := by
    have hsum : (|π_i s ω| + |c|) * (C₁ + |π_i s ω|) =
        |π_i s ω| ^ 2 + (C₁ + |c|) * |π_i s ω| + C₁ * |c| := by ring
    have hmul_c : (C₁ + |c|) * |π_i s ω| ≤ (C₁ + |c|) * ((π_i s ω) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left h1 (add_nonneg hC1 (abs_nonneg _))
    linarith
  exact hmul.trans (by dsimp only [K_sq, K_const]; linarith)

/-- When `g` is continuous and sublinear (`g x / x → 0` as `x → ±∞`) and `aStar` maximizes
`nonlinearCaraAuxObj`, the constant strategy `fun _ _ ↦ aStar` maximizes `nonlinearCaraObjective`
over all `IsExpQuadVarAdmissible M` strategies. -/
theorem nonlinearCara_optimal_of_sublinear_expQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0))
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {aStar : ℝ} (haStar : ∀ a : ℝ,
      nonlinearCaraAuxObj M Prm g i (∑ j ∈ Finset.univ.erase i, cOther j) a ≤
        nonlinearCaraAuxObj M Prm g i (∑ j ∈ Finset.univ.erase i, cOther j) aStar)
    {π_i : ℝ≥0 → Ω → ℝ} (hπ_i : IsExpQuadVarAdmissible M π_i) :
    nonlinearCaraObjective M Prm g i (Function.update other i π_i) ≤
      nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ aStar)) := by
  have := M.isProbabilityMeasure
  let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦ π_i t ω - c
  let kG : ℝ := -(M.volatility / Prm.riskTolerance i)
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ kG * φ t ω
  have hφ_exp : IsExpQuadVarAdmissible M φ := hπ_i.shift c
  have hH_exp : IsExpQuadVarAdmissible M H := hφ_exp.const_mul kG
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H M.horizon ω)) M.prob :=
    hH_exp.2 (1 / 2)
  have hZ_one : ∫ ω, M.isFilteredPreBrownian.stochasticExp H M.horizon ω ∂M.prob = 1 :=
    M.isFilteredPreBrownian.integral_stochasticExp_eq_one_of_novikov M.ae_continuous_brownian
      hH_exp.1 hNov
  have hZ_lint : ∫⁻ ω, ENNReal.ofReal (M.isFilteredPreBrownian.stochasticExp H M.horizon ω)
      ∂M.prob = 1 := by
    have hZ_int := (M.isFilteredPreBrownian.martingale_stochasticExp_min_of_novikov
      M.ae_continuous_brownian hH_exp.1 hNov).integrable M.horizon
    simp only [min_self] at hZ_int
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int
      (.of_forall fun ω ↦ M.isFilteredPreBrownian.stochasticExp_nonneg _ _ _), hZ_one,
      ENNReal.ofReal_one]
  have hInt := fun j ↦ nonlinearCara_ae_integrableOn_of_sublinear M hg_cont hg_top hg_bot hOther
    hπ_i.1 j
  have hrel := nonlinearCaraRelativeTerminalWealth_eq_of_integrableOn M Prm g hOther hπ_i.1 hInt
  let CStar := Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
    (1 / Prm.riskTolerance i) * nonlinearCaraAuxObj M Prm g i otherSum aStar * (M.horizon : ℝ))
  have hdis_ge : ∀ᵐ ω ∂M.prob, CStar * M.isFilteredPreBrownian.stochasticExp H M.horizon ω ≤
      nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω := by
    filter_upwards [hrel, nonlinearCaraAuxObj_integrableOn_of_sublinear M Prm hg_cont hg_top hg_bot
      i otherSum hπ_i.1, hφ_exp.1.ae_integrableOn_sq,
      (M.isFilteredPreBrownian.localItoIntegral_const_mul_indist M.ae_continuous_brownian kG
        hφ_exp.1).ae_eq_eval M.horizon] with ω hω haux_int hφsq hito_mul
    have hdrift_sub :
        (∫ s in Set.Ioc 0 M.horizon, φ s ω *
            (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume) -
          (M.volatility ^ 2 / (2 * Prm.riskTolerance i)) * itoQuadVar φ M.horizon ω =
          ∫ s in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω)
            ∂nnvolume := by
      have hφ_int : IntegrableOn (fun s ↦ φ s ω *
          (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)))
          (Set.Ioc 0 M.horizon) nnvolume := by
        have h1 : (fun s ↦ φ s ω *
              (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω))) =
            fun s ↦ nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω) +
              (M.volatility ^ 2 / (2 * Prm.riskTolerance i)) * (φ s ω) ^ 2 := by
          ext s; rw [nonlinearCaraAuxObj_apply]; dsimp only [φ, c, otherSum]; ring
        rw [h1]
        exact haux_int.add ((hφsq M.horizon).const_mul _)
      rw [itoQuadVar_apply, ← integral_const_mul,
        ← integral_sub hφ_int ((hφsq M.horizon).const_mul _)]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      dsimp only; rw [nonlinearCaraAuxObj_apply]
    have hint_le : ∫ s in Set.Ioc 0 M.horizon,
        nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω) ∂nnvolume ≤
        nonlinearCaraAuxObj M Prm g i otherSum aStar * (M.horizon : ℝ) := by
      calc ∫ s in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω) ∂nnvolume
          ≤ ∫ _ in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum aStar ∂nnvolume :=
            setIntegral_mono_on haux_int
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun s _ ↦ haStar (π_i s ω)
        _ = nonlinearCaraAuxObj M Prm g i otherSum aStar * (M.horizon : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_comm]
    have hexp_eq : CStar * M.isFilteredPreBrownian.stochasticExp H M.horizon ω *
        Real.exp ((1 / Prm.riskTolerance i) *
          (nonlinearCaraAuxObj M Prm g i otherSum aStar * (M.horizon : ℝ) -
            ∫ s in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω)
              ∂nnvolume)) =
        nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω := by
      rw [nonlinearCaraDisutility_apply, hω, M.isFilteredPreBrownian.stochasticExp_apply]
      dsimp only [CStar, H]
      rw [hito_mul, itoQuadVar_const_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hδ := (Prm.riskTolerance_pos i).ne'
      dsimp only [kG]
      have hdrift_sub' :
          ∫ s in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω) ∂nnvolume =
            (∫ s in Set.Ioc 0 M.horizon, (π_i s ω - c) *
              (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume) -
              (M.volatility ^ 2 / (2 * Prm.riskTolerance i)) * itoQuadVar φ M.horizon ω :=
        hdrift_sub.symm
      rw [hdrift_sub']
      change -(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
          1 / Prm.riskTolerance i * nonlinearCaraAuxObj M Prm g i otherSum aStar * ↑M.horizon +
          (-(M.volatility / Prm.riskTolerance i) *
            M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω -
          1 / 2 * ((-(M.volatility / Prm.riskTolerance i)) ^ 2 * itoQuadVar φ M.horizon ω)) +
          1 / Prm.riskTolerance i *
            (nonlinearCaraAuxObj M Prm g i otherSum aStar * ↑M.horizon -
            ((∫ s in Set.Ioc 0 M.horizon, (π_i s ω - c) *
              (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume) -
              M.volatility ^ 2 / (2 * Prm.riskTolerance i) * itoQuadVar φ M.horizon ω)) =
        -(1 / Prm.riskTolerance i) * (caraAuxInitialCapital M Prm i +
          (∫ s in Set.Ioc 0 M.horizon, (π_i s ω - c) *
            (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume) +
          M.volatility * M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω)
      generalize M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω = J_ito
      generalize ∫ s in Set.Ioc 0 M.horizon, (π_i s ω - c) *
        (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume = J_drift
      generalize itoQuadVar φ M.horizon ω = J_qv
      field_simp [hδ]; ring
    have hge1 : 1 ≤ Real.exp ((1 / Prm.riskTolerance i) *
        (nonlinearCaraAuxObj M Prm g i otherSum aStar * (M.horizon : ℝ) -
          ∫ s in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω)
            ∂nnvolume)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (one_div_nonneg.mpr (Prm.riskTolerance_pos i).le)
        (sub_nonneg.mpr hint_le))
    calc CStar * M.isFilteredPreBrownian.stochasticExp H M.horizon ω
        ≤ CStar * M.isFilteredPreBrownian.stochasticExp H M.horizon ω *
            Real.exp ((1 / Prm.riskTolerance i) *
              (nonlinearCaraAuxObj M Prm g i otherSum aStar * (M.horizon : ℝ) -
                ∫ s in Set.Ioc 0 M.horizon, nonlinearCaraAuxObj M Prm g i otherSum (π_i s ω)
                  ∂nnvolume)) :=
          le_mul_of_one_le_right
            (mul_nonneg (Real.exp_pos _).le (M.isFilteredPreBrownian.stochasticExp_nonneg _ _ _))
            hge1
      _ = nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω := hexp_eq
  have hlint_ge : ENNReal.ofReal CStar ≤
      ∫⁻ ω, ENNReal.ofReal (nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω)
        ∂M.prob := by
    calc ENNReal.ofReal CStar
        = ENNReal.ofReal CStar *
            ∫⁻ ω, ENNReal.ofReal (M.isFilteredPreBrownian.stochasticExp H M.horizon ω) ∂M.prob := by
          rw [hZ_lint, mul_one]
      _ = ∫⁻ ω, ENNReal.ofReal CStar *
            ENNReal.ofReal (M.isFilteredPreBrownian.stochasticExp H M.horizon ω) ∂M.prob := by
          symm
          exact lintegral_const_mul' _ _ (by simp)
      _ = ∫⁻ ω, ENNReal.ofReal (CStar * M.isFilteredPreBrownian.stochasticExp H M.horizon ω)
            ∂M.prob := lintegral_congr fun ω ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω)
            ∂M.prob := lintegral_mono_ae (hdis_ge.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)
  rw [nonlinearCaraObjective_def, (nonlinearCaraObjective_const M Prm g hOther aStar).2.2]
  have hC_coe : ((-CStar : ℝ) : EReal) = -((ENNReal.ofReal CStar : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_neg, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
  change -((∫⁻ ω, ENNReal.ofReal (nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω)
    ∂M.prob : ℝ≥0∞) : EReal) ≤ ((-CStar : ℝ) : EReal)
  rw [hC_coe]
  exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_ge)

/-- When `g` is continuous and sublinear (`g x / x → 0` as `x → ±∞`) and `aStar` maximizes
`nonlinearCaraAuxObj`, optimality of `fun _ _ ↦ aStar` holds over all
`IsAdmissibleStrategy M π_i ∧ IsBoundedStrategy M π_i` and all `IsGlobalBoundedStrategy M π_i`. -/
theorem nonlinearCara_optimal_of_sublinear_bounded {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_top : Tendsto (fun x ↦ g x / x) atTop (𝓝 0))
    (hg_bot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0))
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    {aStar : ℝ} (haStar : ∀ a : ℝ,
      nonlinearCaraAuxObj M Prm g i (∑ j ∈ Finset.univ.erase i, cOther j) a ≤
        nonlinearCaraAuxObj M Prm g i (∑ j ∈ Finset.univ.erase i, cOther j) aStar) :
    (∀ π_i, IsAdmissibleStrategy M π_i → IsBoundedStrategy M π_i →
        nonlinearCaraObjective M Prm g i (Function.update other i π_i) ≤
          nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ aStar))) ∧
      (∀ π_i, IsGlobalBoundedStrategy M π_i →
        nonlinearCaraObjective M Prm g i (Function.update other i π_i) ≤
          nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ aStar))) :=
  ⟨fun _ hadm hbdd ↦ nonlinearCara_optimal_of_sublinear_expQuadVarAdmissible M Prm hg_cont hg_top
      hg_bot other hOther haStar (hadm.isExpQuadVarAdmissible_of_bounded hbdd),
    fun _ hgbdd ↦ nonlinearCara_optimal_of_sublinear_expQuadVarAdmissible M Prm hg_cont hg_top
      hg_bot other hOther haStar hgbdd.isExpQuadVarAdmissible⟩

/-- For every continuous monotone `g` and every constant strategy `a : ℝ`, there exists an
unbounded admissible strategy `π_i ∈ IsAdmissibleStrategy M` strictly outperforming `fun _ _ ↦ a` in
`nonlinearCaraObjective`. -/
theorem nonlinearCara_not_optimal_of_sublinear_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (a : ℝ) :
    ∃ π_i : ℝ≥0 → Ω → ℝ, IsAdmissibleStrategy M π_i ∧
      nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a)) <
        nonlinearCaraObjective M Prm g i (Function.update other i π_i) := by
  have := M.isProbabilityMeasure
  let otherSum := ∑ j ∈ Finset.univ.erase i, cOther j
  let c := (Prm.concernWeight i / M.numAgents) * otherSum
  let val := -Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
    (1 / Prm.riskTolerance i) * nonlinearCaraAuxObj M Prm g i otherSum a * (M.horizon : ℝ))
  let target : ℝ := -Prm.riskTolerance i * Real.log (-val) - caraAuxInitialCapital M Prm i
  let K : ℝ := max 1 ((target + 1) / M.volatility)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let μ₀ := M.drift + nonlinearEffectiveImpact M.numAgents g otherSum c
  let sgn : ℝ := if 0 ≤ μ₀ then 1 else -1
  have hsgn : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  obtain ⟨hφ_adm, hito_ge, hφ_bdd⟩ :=
    doublingStrategyProc_locallyBrownianIntegrable_and_ito_ge M.isFilteredPreBrownian
      M.ae_continuous_brownian M.horizon_pos hK hsgn
  let φ := doublingStrategyProc M.brownian M.horizon K sgn
  let π_i : ℝ≥0 → Ω → ℝ := fun t ω ↦ φ t ω + c
  have hπ_adm : IsAdmissibleStrategy M π_i := hφ_adm.add (isAdmissibleStrategy_const M c)
  have hInt : IsNonlinearCaraDriftIntegrable M g (Function.update other i π_i) :=
    isNonlinearCaraDriftIntegrable_of_ae_bound M hg_cont hOther hπ_adm
      (hφ_bdd.mono fun ω ⟨B, hB0, hB⟩ ↦ ⟨B + |c|, add_nonneg hB0 (abs_nonneg _),
        fun s _ ↦ (abs_add_le _ _).trans (add_le_add (hB s) le_rfl)⟩)
  have hrel := nonlinearCaraRelativeTerminalWealth_eq_of_integrableOn M Prm g hOther hπ_adm hInt
  have hdrift_nonneg (s : ℝ≥0) (ω : Ω) : 0 ≤ (π_i s ω - c) *
      (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) := by
    have heq : π_i s ω - c = φ s ω := by simp [π_i]
    rw [heq, nonlinearEffectiveImpact_apply]
    have hprod_nn : 0 ≤ sgn * φ s ω :=
      doublingStrategyProc_nonneg_mul M.brownian M.horizon_pos hsgn s ω
    have hfac : φ s ω * (M.drift + g (π_i s ω / M.numAgents + otherSum / M.numAgents)) =
        (sgn * φ s ω) *
          (sgn * (M.drift + g ((φ s ω + c) / M.numAgents + otherSum / M.numAgents))) := by
      calc φ s ω * _ = (sgn ^ 2) * (φ s ω * _) := by rw [hsgn, one_mul]
        _ = _ := by ring
    rw [hfac]
    refine mul_nonneg hprod_nn ?_
    dsimp only [sgn]; split_ifs with hμ
    · rw [one_mul]
      have hle_x : (c + otherSum) / M.numAgents ≤
          (φ s ω + c) / M.numAgents + otherSum / M.numAgents := by
        have hφ0 : 0 ≤ φ s ω := by simpa [sgn, hμ] using hprod_nn
        have hn := M.numAgents_coe_pos.le
        linarith [div_nonneg hφ0 hn, show (c + otherSum) / M.numAgents =
          c / M.numAgents + otherSum / M.numAgents by ring,
          show (φ s ω + c) / M.numAgents = φ s ω / M.numAgents + c / M.numAgents by ring]
      have hg_ge := hg_mono hle_x
      dsimp only [μ₀, nonlinearEffectiveImpact_apply] at hμ
      rw [show c / M.numAgents + otherSum / M.numAgents = (c + otherSum) / M.numAgents by ring]
        at hμ
      linarith
    · push Not at hμ
      have hle_x : (φ s ω + c) / M.numAgents + otherSum / M.numAgents ≤
          (c + otherSum) / M.numAgents := by
        have hφ0 : φ s ω ≤ 0 := by
          have h1 : 0 ≤ (-1 : ℝ) * φ s ω := by simpa [sgn, hμ.not_ge] using hprod_nn
          linarith
        have hn := M.numAgents_coe_pos.le
        linarith [div_nonpos_of_nonpos_of_nonneg hφ0 hn, show (c + otherSum) / M.numAgents =
          c / M.numAgents + otherSum / M.numAgents by ring,
          show (φ s ω + c) / M.numAgents = φ s ω / M.numAgents + c / M.numAgents by ring]
      have hg_le := hg_mono hle_x
      dsimp only [μ₀, nonlinearEffectiveImpact_apply] at hμ
      rw [show c / M.numAgents + otherSum / M.numAgents = (c + otherSum) / M.numAgents by ring]
        at hμ
      linarith
  let B := caraAuxInitialCapital M Prm i + M.volatility * K
  have hlint_le : ∫⁻ ω, ENNReal.ofReal
      (nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω) ∂M.prob ≤
      ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) := by
    calc ∫⁻ ω, ENNReal.ofReal
          (nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω) ∂M.prob
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) ∂M.prob := by
          refine lintegral_mono_ae ?_
          filter_upwards [hrel, hito_ge] with ω hω hito
          rw [nonlinearCaraDisutility_apply]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_
            (neg_nonpos.mpr (one_div_nonneg.mpr (Prm.riskTolerance_pos i).le))))
          have hint0 : 0 ≤ ∫ s in Set.Ioc 0 M.horizon, (π_i s ω - c) *
              (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum (π_i s ω)) ∂nnvolume :=
            setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hdrift_nonneg s ω
          have hvw := mul_le_mul_of_nonneg_left hito M.volatility_pos.le
          have hφ_shift : (fun t ω ↦ π_i t ω - c) = φ := by ext t ω'; simp [π_i]
          rw [hω, hφ_shift]
          dsimp only [B]
          linarith
      _ = ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hexp_lt : Real.exp (-(1 / Prm.riskTolerance i) * B) < -val := by
    have hδ := Prm.riskTolerance_pos i
    rw [← Real.exp_log (neg_pos.mpr (neg_lt_zero.mpr (Real.exp_pos _)))]
    refine Real.exp_lt_exp.mpr ?_
    have hσK := (div_le_iff₀ M.volatility_pos).mp (le_max_right 1 ((target + 1) / M.volatility))
    have h3 : -(1 / Prm.riskTolerance i) * (caraAuxInitialCapital M Prm i + target) =
        Real.log (-val) := by
      dsimp only [target]; field_simp [hδ.ne']; ring
    linarith [mul_lt_mul_of_neg_left (by dsimp only [B]; linarith :
      caraAuxInitialCapital M Prm i + target < B) (neg_neg_iff_pos.mpr (one_div_pos.mpr hδ))]
  refine ⟨π_i, hπ_adm, ?_⟩
  rw [(nonlinearCaraObjective_const M Prm g hOther a).2.2, nonlinearCaraObjective_def]
  have h1 : ((-Real.exp (-(1 / Prm.riskTolerance i) * B) : ℝ) : EReal) ≤
      -((∫⁻ ω, ENNReal.ofReal
        (nonlinearCaraDisutility M Prm g (Function.update other i π_i) i ω) ∂M.prob :
        ℝ≥0∞) : EReal) := by
    have hcoe : (Real.exp (-(1 / Prm.riskTolerance i) * B) : EReal) =
        ((ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
    rw [EReal.coe_neg, hcoe]
    exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_le)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h1

end SublinearOptimality

end Papers.arxiv_2303_18161

end

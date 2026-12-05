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
public import Papers.arxiv_2303_18161.WienerMarket

import PaperLib.Probability.StochasticIntegration.Elementary
import Papers.arxiv_2303_18161.DoublingTools
import Papers.arxiv_2303_18161.MomentTools
import Papers.arxiv_2303_18161.StochasticTools
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# CARA Portfolio Games with Linear Price Impact

Formalizes Section 3.1 of `arXiv:2303.18161v2` (linear price-impact portfolio games under relative
CARA utility):
1. Auxiliary single-agent reduction (`caraRelativeTerminalWealth_eq_caraAuxWealth`,
   `caraObjective_eq_caraAuxObjective`): identifies `X_T^i - (θ_i / n) ∑_{j ≠ i} X_T^j` with
   `Y_T^{i, φ^i}` under `φ^i = π^i - (θ_i / n) ∑_{j ≠ i} π^j`.
2. Auxiliary problem (`Lemma 3.2`): proves optimality and `P × dt`-a.e. uniqueness of
   `caraAuxOptStrategy` unconditionally over `IsAdmissibleStrategy` when `α < 0`, over
   `IsExpQuadVarAdmissible` (and bounded admissible strategies) when `0 < n σ² - 2 δ_i α`, and
   exhibits a doubling-strategy counterexample over `IsAdmissibleStrategy` when `0 ≤ α`.
3. Constant CARA Nash equilibrium (`Theorem 3.3` and `Remark 3.4`): proves existence, uniqueness,
   nonexistence off `caraEquilibriumExistsCond`, the `α = 0` and `θ = 0` formulas, and canonical
   glued-Wiener instantiations on `gluedWienerMarket` with `figure1Params 4`.

## Main declarations

* `Papers.«arxiv-2303.18161».localItoIntegral_finset_sum_indist`,
  `Papers.«arxiv-2303.18161».caraRelativeTerminalWealth_eq_caraAuxWealth`,
  `Papers.«arxiv-2303.18161».caraObjective_eq_caraAuxObjective`,
  `Papers.«arxiv-2303.18161».caraAuxObjective_const`
* `Papers.«arxiv-2303.18161».caraAux_optimal_of_impact_neg`,
  `Papers.«arxiv-2303.18161».caraAux_unique_of_impact_neg`,
  `Papers.«arxiv-2303.18161».caraAux_optimal_of_expQuadVarAdmissible`,
  `Papers.«arxiv-2303.18161».caraAux_unique_of_expQuadVarAdmissible`,
  `Papers.«arxiv-2303.18161».caraAux_not_optimal_of_impact_nonneg`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_fixedPoint`,
  `Papers.«arxiv-2303.18161».caraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible`,
  `Papers.«arxiv-2303.18161».caraOptimalProfile_isNashEquilibrium_of_bounded`,
  `Papers.«arxiv-2303.18161».caraOptimalProfile_isNashEquilibrium_of_impact_neg`
* `Papers.«arxiv-2303.18161».caraOptimalProfile_unique_constant_nash`,
  `Papers.«arxiv-2303.18161».no_constant_nash_of_not_caraEquilibriumExistsCond`,
  `Papers.«arxiv-2303.18161».caraOptimalProfile_not_isNashEquilibrium_of_impact_nonneg`
* `Papers.«arxiv-2303.18161».caraOptimalStrategy_impact_zero`,
  `Papers.«arxiv-2303.18161».caraOptimalStrategy_concernWeight_zero`,
  `Papers.«arxiv-2303.18161».gluedWiener_cara_nash_neg_impact`,
  `Papers.«arxiv-2303.18161».gluedWiener_cara_nash_pos_impact`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 3.1:
  `\label{eq: price impact nash}`, `\label{eq: def Y_i}`, `\label{eq: def strategy Y_i}`,
  `\label{eq: price impact classic}`, `\label{lemma:loesung_hilfsproblem}` (`Lemma 3.2`),
  `\label{thm:solution}` (`Theorem 3.3`), `\label{remark:special_exp}` (`Remark 3.4`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Finset Linearity and CARA Auxiliary Reduction -/

section AuxReduction

/-- Finite-sum linearity of `localItoIntegral` up to `P`-indistinguishability. -/
theorem localItoIntegral_finset_sum_indist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 ‹_›} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j ∈ s, LocallyBrownianIntegrable ℱ P (H j)) :
    hW.localItoIntegral (fun t ω ↦ ∑ j ∈ s, H j t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ j ∈ s, hW.localItoIntegral (H j) t ω := by
  classical
  suffices hmain : LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ j ∈ s, H j t ω) ∧
      hW.localItoIntegral (fun t ω ↦ ∑ j ∈ s, H j t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ j ∈ s, hW.localItoIntegral (H j) t ω from hmain.2
  induction s using Finset.induction_on with
  | empty =>
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    exact ⟨(locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
      (hW.localItoIntegral_zero_indist hc).trans (.of_forall fun _ _ ↦ by simp)⟩
  | @insert a s ha ih =>
    have hHa := hH a (mem_insert_self a s)
    obtain ⟨hHs, hih⟩ := ih fun j hj ↦ hH j (mem_insert_of_mem hj)
    have hsum : (fun t ω ↦ ∑ j ∈ insert a s, H j t ω) = H a + fun t ω ↦ ∑ j ∈ s, H j t ω :=
      funext fun _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, Finset.sum_insert ha]
    refine ⟨hsum ▸ hHa.add hHs, ?_⟩; rw [hsum]
    filter_upwards [hW.localItoIntegral_add_indist hc hHa hHs, hih] with ω hadd hrest t
    simpa only [Finset.sum_insert ha, Pi.add_apply] using
      (hadd t).trans (congrArg (hW.localItoIntegral (H a) t ω + ·) (hrest t))

/-- Updating investor `i`'s strategy does not affect `caraAuxOtherMean`. -/
@[simp] theorem caraAuxOtherMean_update {Ω : Type*} {n : ℕ}
    (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (ψ : ℝ≥0 → Ω → ℝ) :
    caraAuxOtherMean (Function.update π i ψ) i = caraAuxOtherMean π i := by
  ext s ω; simp only [caraAuxOtherMean_apply]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Updating investor `i`'s strategy does not affect `caraAuxDrift`. -/
@[simp] theorem caraAuxDrift_update {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ψ : ℝ≥0 → Ω → ℝ) :
    caraAuxDrift M Prm (Function.update π i ψ) i = caraAuxDrift M Prm π i := by
  ext s ω; simp only [caraAuxDrift_apply, caraAuxOtherMean_update]

/-- Updating `other` at index `i` does not affect `caraAuxWealth`. -/
@[simp] theorem caraAuxWealth_update {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ψ φ : ℝ≥0 → Ω → ℝ) :
    caraAuxWealth M Prm (Function.update other i ψ) i φ = caraAuxWealth M Prm other i φ := by
  ext t ω; simp only [caraAuxWealth_apply, caraAuxDrift_update]

/-- Updating `other` at index `i` does not affect `caraAuxObjective`. -/
@[simp] theorem caraAuxObjective_update {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ψ φ : ℝ≥0 → Ω → ℝ) :
    caraAuxObjective M Prm (Function.update other i ψ) i φ = caraAuxObjective M Prm other i φ := by
  simp only [caraAuxObjective_def, caraAuxDisutility_apply, caraAuxWealth_update]

/-- Evaluation of `caraAuxStrategy` after updating component `i`. -/
theorem caraAuxStrategy_update {Ω : Type*} {n : ℕ} (Prm : RelativeInvestorParams n)
    (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (σ : ℝ≥0 → Ω → ℝ) :
    caraAuxStrategy Prm (Function.update π i σ) i =
      fun t ω ↦ σ t ω - (Prm.concernWeight i / n) * otherStrategySum π i t ω := by
  ext t ω; simp only [caraAuxStrategy_apply, Function.update_self, otherStrategySum_apply]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Inverting `caraAuxStrategy`: substituting `σ = φ + (θ_i / n) ∑_{j ≠ i} π^j` recovers `φ`. -/
theorem caraAuxStrategy_add_cancel {Ω : Type*} {n : ℕ} (Prm : RelativeInvestorParams n)
    (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (φ : ℝ≥0 → Ω → ℝ) :
    caraAuxStrategy Prm (Function.update π i
      (fun t ω ↦ φ t ω + (Prm.concernWeight i / n) * otherStrategySum π i t ω)) i = φ := by
  ext t ω; rw [caraAuxStrategy_update]; ring

private lemma caraAuxStrategy_const_drift {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (s : ℝ≥0) (ω : Ω) :
    caraAuxDrift M Prm other i s ω =
      M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
        ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents) := by
  simp only [caraAuxDrift_apply, caraAuxOtherMean_apply]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hOther j (Finset.ne_of_mem_erase hj)]]

/-- Reduction of relative CARA terminal wealth to the single-agent auxiliary wealth process
`Y_T^{i, φ^i}`. -/
theorem caraRelativeTerminalWealth_eq_caraAuxWealth {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (hπ : ∀ j, IsAdmissibleStrategy M (π j))
    (i : Fin M.numAgents) :
    caraRelativeTerminalWealth M Prm π i =ᵐ[M.prob]
      caraAuxWealth M Prm π i (caraAuxStrategy Prm π i) M.horizon := by
  have := M.isProbabilityMeasure
  let c : ℝ := Prm.concernWeight i / M.numAgents
  let μbar : ℝ≥0 → Ω → ℝ := fun s ω ↦ M.drift + M.impact * meanStrategy π s ω
  have hμbar : LocallyBrownianIntegrable M.filtration M.prob μbar :=
    ((locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const).add
      ((meanStrategy_isAdmissibleStrategy hπ).const_mul M.impact)
  have hint_prod (j : Fin M.numAgents) : ∀ᵐ ω ∂M.prob,
      IntegrableOn (fun s ↦ π j s ω * μbar s ω) (Set.Ioc 0 M.horizon) nnvolume :=
    ((hπ j).ae_integrableOn_mul hμbar).mono fun ω hω ↦ hω M.horizon
  let S_proc : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ j ∈ Finset.univ.erase i, π j t ω
  have hS_loc : LocallyBrownianIntegrable M.filtration M.prob S_proc :=
    ⟨Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hπ j).isStronglyPredictable,
      (ae_all_iff.mpr fun j ↦ (hπ j).ae_memLp).mono fun ω hω T ↦
        memLp_finsetSum _ fun j _ ↦ hω j T⟩
  have haux_eq : caraAuxStrategy Prm π i = π i - fun t ω ↦ c * S_proc t ω := by
    ext t ω; simp only [caraAuxStrategy_apply, Pi.sub_apply, c, S_proc]
  filter_upwards [ae_all_iff.mpr hint_prod,
    (localItoIntegral_finset_sum_indist M.isFilteredPreBrownian M.ae_continuous_brownian
      (Finset.univ.erase i) fun j _ ↦ hπ j).ae_eq_eval M.horizon,
    (M.isFilteredPreBrownian.localItoIntegral_const_mul_indist M.ae_continuous_brownian c
      hS_loc).ae_eq_eval M.horizon,
    (M.isFilteredPreBrownian.localItoIntegral_sub_indist M.ae_continuous_brownian (hπ i)
      (hS_loc.const_mul c)).ae_eq_eval M.horizon] with ω hprod hsum hmul hsub
  have hdrift_eq : (∫ s in Set.Ioc 0 M.horizon, π i s ω * μbar s ω ∂nnvolume) -
      c * ∑ j ∈ Finset.univ.erase i, (∫ s in Set.Ioc 0 M.horizon, π j s ω * μbar s ω ∂nnvolume) =
      ∫ s in Set.Ioc 0 M.horizon, caraAuxStrategy Prm π i s ω * (caraAuxDrift M Prm π i s ω +
        (M.impact / M.numAgents) * caraAuxStrategy Prm π i s ω) ∂nnvolume := by
    rw [← integral_finsetSum _ fun j _ ↦ hprod j, ← integral_const_mul,
      ← integral_sub (hprod i) ((integrable_finsetSum _ fun j _ ↦ hprod j).const_mul c)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hμ_eq : μbar s ω = caraAuxDrift M Prm π i s ω +
        (M.impact / M.numAgents) * caraAuxStrategy Prm π i s ω := by
      simp only [μbar, meanStrategy_apply, caraAuxDrift_apply, caraAuxOtherMean_apply,
        caraAuxStrategy_apply]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ π j s ω) (Finset.mem_univ i)]
      field_simp [M.numAgents_coe_ne_zero]; ring
    dsimp only; rw [hμ_eq, caraAuxStrategy_apply]; simp only [c, ← Finset.sum_mul]; ring
  have hito_eq : M.isFilteredPreBrownian.localItoIntegral (π i) M.horizon ω -
      c * ∑ j ∈ Finset.univ.erase i, M.isFilteredPreBrownian.localItoIntegral (π j) M.horizon ω =
      M.isFilteredPreBrownian.localItoIntegral (caraAuxStrategy Prm π i) M.horizon ω := by
    rw [haux_eq, hsub]; dsimp only [Pi.sub_apply]; rw [hmul, hsum]
  simp only [caraRelativeTerminalWealth_apply, caraWealth_apply, caraAuxWealth_apply,
    caraAuxInitialCapital_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hdrift_eq, ← hito_eq]; ring

/-- Reduction of the CARA game objective `caraObjective` to `caraAuxObjective`. -/
theorem caraObjective_eq_caraAuxObjective {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (hπ : ∀ j, IsAdmissibleStrategy M (π j))
    (i : Fin M.numAgents) :
    caraObjective M Prm i π = caraAuxObjective M Prm π i (caraAuxStrategy Prm π i) := by
  rw [caraObjective_def, caraAuxObjective_def]; congr 2
  exact lintegral_congr_ae ((caraRelativeTerminalWealth_eq_caraAuxWealth M Prm hπ i).mono
    fun ω hω ↦ by simp only [caraDisutility_apply, caraAuxDisutility_apply, hω])

/-- Reduction of a player `i` unilateral deviation `Function.update π i σ` in `caraObjective` to
`caraAuxObjective` at `caraAuxStrategy Prm (Function.update π i σ) i`. -/
theorem caraObjective_update_eq_caraAuxObjective {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (hπ : ∀ j, IsAdmissibleStrategy M (π j))
    (i : Fin M.numAgents) {σ : ℝ≥0 → Ω → ℝ} (hσ : IsAdmissibleStrategy M σ) :
    caraObjective M Prm i (Function.update π i σ) =
      caraAuxObjective M Prm π i (caraAuxStrategy Prm (Function.update π i σ) i) := by
  have hupd : ∀ j, IsAdmissibleStrategy M (Function.update π i σ j) := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simpa only [Function.update_self] using hσ
    · simpa only [Function.update_of_ne hij] using hπ j
  rw [caraObjective_eq_caraAuxObjective M Prm hupd i, caraAuxObjective_update]

end AuxReduction

/-! ### 2. Lemma 3.2: Solution of the Auxiliary Single-Agent Problem -/

section AuxProblemSolution

private lemma caraImpactBound_of_impact_neg {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (hImpact : M.impact < 0)
    (j : Fin M.numAgents) :
    0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact := by
  have hnσ := mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos)
  have hδα := mul_neg_of_pos_of_neg (mul_pos two_pos (Prm.riskTolerance_pos j)) hImpact
  linarith

/-- Exact closed-form evaluation of `caraAuxBochnerObjective` and `caraAuxObjective` at any
constant auxiliary strategy `fun _ _ ↦ a` when other players use constants `cOther`. -/
theorem caraAuxObjective_const {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    {cOther : Fin M.numAgents → ℝ} {i : Fin M.numAgents}
    (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) (a : ℝ) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    let val := -Real.exp
      (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
        ((1 / Prm.riskTolerance i) * a * (muTilde + (M.impact / M.numAgents) * a) -
          (1 / 2) * ((M.volatility / Prm.riskTolerance i) * a) ^ 2) * (M.horizon : ℝ))
    Integrable (caraAuxDisutility M Prm other i (fun _ _ ↦ a)) M.prob ∧
      caraAuxBochnerObjective M Prm other i (fun _ _ ↦ a) = val ∧
      caraAuxObjective M Prm other i (fun _ _ ↦ a) = (val : EReal) := by
  intro muTilde val
  let A : ℝ := -(1 / Prm.riskTolerance i) * (caraAuxInitialCapital M Prm i +
    a * (muTilde + (M.impact / M.numAgents) * a) * (M.horizon : ℝ))
  let B : ℝ := -(1 / Prm.riskTolerance i) * (M.volatility * a)
  have hAe : caraAuxDisutility M Prm other i (fun _ _ ↦ a) =ᵐ[M.prob]
      fun ω ↦ Real.exp (A + B * M.brownian M.horizon ω) := by
    filter_upwards [(M.isFilteredPreBrownian.localItoIntegral_const_indist
      M.ae_continuous_brownian (ξ := fun _ ↦ a) stronglyMeasurable_const).ae_eq_eval M.horizon,
      M.isFilteredPreBrownian.eval_zero_ae_eq_zero] with ω hI hW0
    have hint : ∫ s in Set.Ioc 0 M.horizon, a * (caraAuxDrift M Prm other i s ω +
        (M.impact / M.numAgents) * a) ∂nnvolume =
        a * (muTilde + (M.impact / M.numAgents) * a) * (M.horizon : ℝ) := by
      simp_rw [fun s ↦ congrArg (fun x ↦ a * (x + (M.impact / M.numAgents) * a))
        (caraAuxStrategy_const_drift M Prm hOther s ω)]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
    rw [caraAuxDisutility_apply, caraAuxWealth_apply, hint, hI, hW0, sub_zero]
    congr 1; dsimp only [A, B]; ring
  have hint_dis := (integrable_exp_linear_brownian M.isFilteredPreBrownian M.horizon A B).congr
    hAe.symm
  have hboch : caraAuxBochnerObjective M Prm other i (fun _ _ ↦ a) = val := by
    rw [caraAuxBochnerObjective_def, integral_neg, integral_congr_ae hAe,
      integral_exp_linear_brownian M.isFilteredPreBrownian M.horizon A B]
    dsimp only [A, B, val]; congr 2; ring
  exact ⟨hint_dis, hboch, (caraAuxObjective_eq_of_integrable _ _ _ _ _ hint_dis).trans
    (by rw [hboch])⟩

private lemma caraAux_quad_id (n δ σ α μ a : ℝ) (hn : n ≠ 0) (hδ : δ ≠ 0)
    (hD : n * σ ^ 2 - 2 * δ * α ≠ 0) :
    (1 / δ) * a * (μ + (α / n) * a) - (1 / 2) * ((σ / δ) * a) ^ 2 =
      (n * μ ^ 2) / (2 * (n * σ ^ 2 - 2 * δ * α)) -
        ((n * σ ^ 2 - 2 * δ * α) / (2 * n * δ ^ 2)) *
          (a - n * δ * μ / (n * σ ^ 2 - 2 * δ * α)) ^ 2 := by
  set D := n * σ ^ 2 - 2 * δ * α
  have hD_ne : D ≠ 0 := hD
  have hσ2 : n * σ ^ 2 = D + 2 * δ * α := by dsimp only [D]; ring
  have hlhs : (1 / δ) * a * (μ + (α / n) * a) - (1 / 2) * ((σ / δ) * a) ^ 2 =
      (2 * n * δ * μ * a + 2 * δ * α * a ^ 2 - n * σ ^ 2 * a ^ 2) / (2 * n * δ ^ 2) := by
    field_simp [hn, hδ]
  rw [hlhs, hσ2]; field_simp [hn, hδ, hD_ne]; ring

private lemma caraAuxObjective_const_opt_eq {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact ≠ 0) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    let CStar := Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
      ((M.numAgents * muTilde ^ 2) /
        (2 * (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact))) *
        (M.horizon : ℝ))
    caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i) =
      ((-CStar : ℝ) : EReal) := by
  intro muTilde CStar
  rw [(caraAuxObjective_const M Prm hOther (caraAuxOptStrategy M Prm muTilde i)).2.2]
  congr 2; dsimp only [CStar]; congr 2
  have hq := caraAux_quad_id M.numAgents (Prm.riskTolerance i) M.volatility M.impact muTilde
    (caraAuxOptStrategy M Prm muTilde i) M.numAgents_coe_ne_zero (Prm.riskTolerance_pos i).ne'
    hBound
  rw [caraAuxOptStrategy_def, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hq
  rw [← caraAuxOptStrategy_def] at hq; dsimp only [muTilde] at hq ⊢; rw [hq]

private lemma caraAuxObjective_const_le_opt {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact) (a : ℝ) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    (caraAuxObjective M Prm other i (fun _ _ ↦ a) ≤
        caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i)) ∧
      (caraAuxObjective M Prm other i (fun _ _ ↦ a) =
          caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i) →
        a = caraAuxOptStrategy M Prm muTilde i) := by
  intro muTilde
  have hn := M.numAgents_coe_pos; have hδ := Prm.riskTolerance_pos i
  let φStar := caraAuxOptStrategy M Prm muTilde i
  have hquad : (1 / Prm.riskTolerance i) * a * (muTilde + (M.impact / M.numAgents) * a) -
      (1 / 2) * ((M.volatility / Prm.riskTolerance i) * a) ^ 2 =
      (M.numAgents * muTilde ^ 2) /
        (2 * (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)) -
      ((M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact) /
        (2 * M.numAgents * Prm.riskTolerance i ^ 2)) * (a - φStar) ^ 2 := by
    simpa only [φStar, caraAuxOptStrategy_def] using caraAux_quad_id M.numAgents
      (Prm.riskTolerance i) M.volatility M.impact muTilde a hn.ne' hδ.ne' hBound.ne'
  have hcoeff : 0 < (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact) /
      (2 * M.numAgents * Prm.riskTolerance i ^ 2) := by positivity
  rw [(caraAuxObjective_const M Prm hOther a).2.2,
    caraAuxObjective_const_opt_eq M Prm hOther hBound.ne', EReal.coe_le_coe_iff,
    EReal.coe_eq_coe_iff]
  dsimp only [muTilde]
  dsimp only [muTilde] at hquad ⊢
  refine ⟨neg_le_neg (Real.exp_le_exp.mpr (by
      have hh := mul_nonneg (mul_nonneg hcoeff.le (sq_nonneg (a - φStar))) M.horizon.coe_nonneg
      rw [hquad]; linarith)),
    fun heq ↦ ?_⟩
  have harg := Real.exp_injective (neg_inj.mp heq); rw [hquad] at harg
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (((mul_eq_zero.mp ((mul_eq_zero.mp (by
    linarith : ((M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact) /
      (2 * M.numAgents * Prm.riskTolerance i ^ 2)) * (a - φStar) ^ 2 * (M.horizon : ℝ) =
        0)).resolve_right M.horizon_coe_pos.ne')).resolve_left hcoeff.ne')))

private lemma caraAux_optimal_and_unique_core {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy M φ)
    (hZero : M.impact = 0 → IsExpQuadVarAdmissible M φ)
    (hPos : 0 < M.impact → IsExpQuadVarAdmissible M φ) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    (caraAuxObjective M Prm other i φ ≤
        caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i)) ∧
      (caraAuxObjective M Prm other i φ =
          caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i) →
        ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)),
          φ s ω = caraAuxOptStrategy M Prm muTilde i) := by
  intro muTilde; have := M.isProbabilityMeasure
  let φStar := caraAuxOptStrategy M Prm muTilde i
  let cG := -(M.volatility / Prm.riskTolerance i) * φStar
  let CStar := Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
    ((M.numAgents * muTilde ^ 2) /
      (2 * (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact))) *
      (M.horizon : ℝ))
  have hconst_loc (a : ℝ) : LocallyBrownianIntegrable M.filtration M.prob (fun _ _ ↦ a) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨_, hQP, hPQ, hWQ, hBQ⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian (hconst_loc cG) (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  have hcQ := hBQ.cont
  let ZG := M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG) M.horizon
  let Q := girsanovMeasure M.prob (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
  let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ φ t ω - φStar
  have hψ_P : LocallyBrownianIntegrable M.filtration M.prob ψ := hφ.sub (hconst_loc φStar)
  have hψ_Q : LocallyBrownianIntegrable M.filtration Q ψ :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp hψ_P
  let g : Ω → ℝ := fun ω ↦ Real.exp (-(M.volatility / Prm.riskTolerance i) *
    hWQ.localItoIntegral ψ M.horizon ω -
    (M.impact / (Prm.riskTolerance i * M.numAgents)) * itoQuadVar ψ M.horizon ω)
  have hmaster : caraAuxDisutility M Prm other i φ =ᵐ[M.prob] fun ω ↦ CStar * ZG ω * g ω := by
    have hφ_eq : φ = (fun _ _ ↦ φStar) + ψ := by ext t ω; simp [ψ]
    have hquad0 : (1 / Prm.riskTolerance i) * φStar * (muTilde + (M.impact / M.numAgents) * φStar) -
        (1 / 2) * ((M.volatility / Prm.riskTolerance i) * φStar) ^ 2 =
        (M.numAgents * muTilde ^ 2) /
          (2 * (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)) := by
      have hq := caraAux_quad_id M.numAgents (Prm.riskTolerance i) M.volatility M.impact muTilde
        φStar M.numAgents_coe_ne_zero (Prm.riskTolerance_pos i).ne' hBound.ne'
      dsimp only [φStar] at hq ⊢
      rwa [caraAuxOptStrategy_def, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hq
    have hlin0 : (1 / Prm.riskTolerance i) * (muTilde + 2 * (M.impact / M.numAgents) * φStar) +
        M.volatility / Prm.riskTolerance i * cG = 0 := by
      set D := (M.numAgents : ℝ) * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact
      have hσ2 : (M.numAgents : ℝ) * M.volatility ^ 2 = D + 2 * Prm.riskTolerance i * M.impact := by
        dsimp only [D]; ring
      have h1 : (1 / Prm.riskTolerance i) * (muTilde + 2 * (M.impact / M.numAgents) * φStar) +
          M.volatility / Prm.riskTolerance i * cG = (muTilde * (D + 2 * Prm.riskTolerance i *
            M.impact - M.numAgents * M.volatility ^ 2)) / (Prm.riskTolerance i * D) := by
        dsimp only [cG, φStar]; rw [caraAuxOptStrategy_def,
          show (M.numAgents : ℝ) * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact = D from
            rfl]
        field_simp [M.numAgents_coe_ne_zero, (Prm.riskTolerance_pos i).ne', hBound.ne']; ring
      rw [h1, hσ2]; ring
    filter_upwards [(M.isFilteredPreBrownian.localItoIntegral_add_indist
        M.ae_continuous_brownian (hconst_loc φStar) hψ_P).ae_eq_eval M.horizon,
      (M.isFilteredPreBrownian.localItoIntegral_const_indist M.ae_continuous_brownian
        (ξ := fun _ ↦ φStar) stronglyMeasurable_const).ae_eq_eval M.horizon,
      (M.isFilteredPreBrownian.stochasticExp_const_indist
        M.ae_continuous_brownian cG).ae_eq_eval M.horizon,
      girsanov_const_localItoIntegral_eq M.isFilteredPreBrownian M.ae_continuous_brownian
        cG M.horizon hWQ hψ_P, M.isFilteredPreBrownian.eval_zero_ae_eq_zero,
      hψ_P.ae_integrableOn_sq, hψ_P.ae_integrableOn_mul (hconst_loc 1)]
      with ω hadd hconst hZG hgirω hW0 hψsq hψ1
    have hψ_int : IntegrableOn (fun s ↦ ψ s ω) (Set.Ioc 0 M.horizon) nnvolume := by
      simpa only [mul_one] using hψ1 M.horizon
    have hdrift_pt (s : ℝ≥0) : φ s ω * (caraAuxDrift M Prm other i s ω +
        (M.impact / M.numAgents) * φ s ω) =
        (φStar * (muTilde + (M.impact / M.numAgents) * φStar) +
        (muTilde + 2 * (M.impact / M.numAgents) * φStar) * ψ s ω) +
        (M.impact / M.numAgents) * (ψ s ω) ^ 2 := by
      rw [caraAuxStrategy_const_drift M Prm hOther s ω]
      have hφs : φ s ω = φStar + ψ s ω := by simp [ψ]
      rw [hφs]; dsimp only [muTilde]; ring
    have hdrift_int : ∫ s in Set.Ioc 0 M.horizon, φ s ω * (caraAuxDrift M Prm other i s ω +
        (M.impact / M.numAgents) * φ s ω) ∂nnvolume =
        φStar * (muTilde + (M.impact / M.numAgents) * φStar) * (M.horizon : ℝ) +
        (muTilde + 2 * (M.impact / M.numAgents) * φStar) *
          (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) +
        (M.impact / M.numAgents) * itoQuadVar ψ M.horizon ω := by
      simp_rw [hdrift_pt]
      have hc_int : IntegrableOn (fun _ ↦ φStar * (muTilde + (M.impact / M.numAgents) * φStar))
          (Set.Ioc 0 M.horizon) nnvolume :=
        integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      have h1_int : IntegrableOn (fun s ↦ φStar * (muTilde + (M.impact / M.numAgents) * φStar) +
          (muTilde + 2 * (M.impact / M.numAgents) * φStar) * ψ s ω)
          (Set.Ioc 0 M.horizon) nnvolume := hc_int.add (hψ_int.const_mul _)
      rw [integral_add h1_int ((hψsq M.horizon).const_mul _),
        integral_add hc_int (hψ_int.const_mul _), setIntegral_const, smul_eq_mul,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, integral_const_mul,
        integral_const_mul, itoQuadVar_apply]; ring
    have hito_φ : M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω =
        φStar * M.brownian M.horizon ω + hWQ.localItoIntegral ψ M.horizon ω +
        cG * ∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume := by
      have h1 : M.isFilteredPreBrownian.localItoIntegral φ M.horizon ω =
          φStar * M.brownian M.horizon ω +
            M.isFilteredPreBrownian.localItoIntegral ψ M.horizon ω := by
        conv_lhs => rw [hφ_eq]; rw [hadd]
        dsimp only [Pi.add_apply]; rw [hconst, hW0, sub_zero]
      linarith [hgirω M.horizon le_rfl]
    have hZG_eq : ZG ω = Real.exp (cG * M.brownian M.horizon ω - (1 / 2) * cG ^ 2 * M.horizon) := by
      dsimp only [ZG]; rw [hZG, exponentialMartingale_def]; congr 1; ring
    rw [caraAuxDisutility_apply, caraAuxWealth_apply, hdrift_int, hito_φ, hZG_eq]
    dsimp only [CStar, g]; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1
    have hlin0' : (1 / Prm.riskTolerance i) * (muTilde + 2 * (M.impact / M.numAgents) * φStar) +
        M.volatility / Prm.riskTolerance i * (-(M.volatility / Prm.riskTolerance i) * φStar) =
        0 := hlin0
    dsimp only [cG]
    linear_combination (-(M.horizon : ℝ)) * hquad0 -
      (∫ s in Set.Ioc 0 M.horizon, ψ s ω ∂nnvolume) * hlin0'
  have hlint_master : ∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob =
      ENNReal.ofReal CStar * ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q := by
    have hZG_sm := (M.isFilteredPreBrownian.stronglyAdapted_stochasticExp
      (hconst_loc cG).isStronglyPredictable M.horizon).mono (M.filtration.le M.horizon)
    have hI := ((hWQ.isStronglyPredictable_localItoIntegral ψ).stronglyAdapted M.horizon).mono
      (M.filtration.le M.horizon)
    have hqv := ((isStronglyPredictable_itoQuadVar hψ_P.isStronglyPredictable).stronglyAdapted
      M.horizon).mono (M.filtration.le M.horizon)
    calc ∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob
        = ∫⁻ ω, ENNReal.ofReal (CStar * ZG ω * g ω) ∂M.prob :=
          lintegral_congr_ae (hmaster.mono fun ω hω ↦ congrArg ENNReal.ofReal hω)
      _ = ∫⁻ ω, ENNReal.ofReal CStar * (ENNReal.ofReal (ZG ω) * ENNReal.ofReal (g ω)) ∂M.prob :=
          lintegral_congr fun ω ↦ by
            have hC_nn : 0 ≤ CStar := (Real.exp_pos _).le
            have hZG_nn : 0 ≤ ZG ω := M.isFilteredPreBrownian.stochasticExp_nonneg _ _ _
            have hg_nn : 0 ≤ g ω := (Real.exp_pos _).le
            rw [ENNReal.ofReal_mul (mul_nonneg hC_nn hZG_nn), ENNReal.ofReal_mul hC_nn, mul_assoc]
      _ = ENNReal.ofReal CStar * ∫⁻ ω, ENNReal.ofReal (ZG ω) * ENNReal.ofReal (g ω) ∂M.prob :=
          lintegral_const_mul' _ _ (by simp)
      _ = ENNReal.ofReal CStar * ∫⁻ ω, ENNReal.ofReal (g ω) ∂Q := by
          congr 1; dsimp only [Q, ZG]; rw [girsanovMeasure_def]
          exact (lintegral_withDensity_eq_lintegral_mul₀
            (ENNReal.measurable_ofReal.comp_aemeasurable hZG_sm.aemeasurable)
            (ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_exp.measurable.comp
              ((hI.measurable.const_mul (-(M.volatility / Prm.riskTolerance i))).sub
                (hqv.measurable.const_mul (M.impact / (Prm.riskTolerance i * M.numAgents))))
              ).aemeasurable)).symm
  have hfinish : ∀ {I : ℝ≥0∞},
      ∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob =
        ENNReal.ofReal CStar * I → 1 ≤ I →
      (I = 1 → ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)), φ s ω = φStar) →
      (caraAuxObjective M Prm other i φ ≤ caraAuxObjective M Prm other i (fun _ _ ↦ φStar)) ∧
        (caraAuxObjective M Prm other i φ = caraAuxObjective M Prm other i (fun _ _ ↦ φStar) →
          ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)), φ s ω = φStar) := by
    intro I hlint hge huniq
    have hC_coe : ((ENNReal.ofReal CStar : ℝ≥0∞) : EReal) = (CStar : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
    have hneg : ((-CStar : ℝ) : EReal) = -((ENNReal.ofReal CStar : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_neg, hC_coe]
    rw [caraAuxObjective_def, hlint, caraAuxObjective_const_opt_eq M Prm hOther hBound.ne']
    refine ⟨?_, fun heq ↦ ?_⟩
    · change -((ENNReal.ofReal CStar * I : ℝ≥0∞) : EReal) ≤ ((-CStar : ℝ) : EReal)
      rw [hneg]; exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (by simpa only [mul_one] using (by gcongr : ENNReal.ofReal CStar * 1 ≤
          ENNReal.ofReal CStar * I)))
    · change -((ENNReal.ofReal CStar * I : ℝ≥0∞) : EReal) = ((-CStar : ℝ) : EReal) at heq
      rw [hneg] at heq
      have hmul_eq : ENNReal.ofReal CStar * I = ENNReal.ofReal CStar * 1 := by
        simpa only [mul_one] using EReal.coe_ennreal_injective (neg_inj.mp heq)
      exact huniq ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).mp hmul_eq)
  by_cases hα : M.impact = 0
  · have hzero := girsanov_const_localItoIntegral_itoIntegral_eq_zero cG φStar hφ hWQ
      ((hZero hα).brownianIntegrable_ite_Ioc_girsanov_const cG φStar)
    have hsharp := lintegral_exp_ge_one_of_integral_eq_zero
      (hzero.2.1.const_mul (-(M.volatility / Prm.riskTolerance i)))
      (by rw [integral_const_mul, hzero.2.2.1, mul_zero])
    simp only [g, hα, zero_div, zero_mul, sub_zero] at hlint_master
    refine hfinish hlint_master hsharp.1 fun h1 ↦ hzero.2.2.2 ((hsharp.2 h1).mono fun ω hω ↦
      (mul_eq_zero.mp hω).resolve_left (neg_ne_zero.mpr (div_ne_zero M.volatility_ne_zero
        (Prm.riskTolerance_pos i).ne')))
  · let kCoeff := -(2 * M.impact) / (M.numAgents * M.volatility)
    let q := (M.numAgents * M.volatility ^ 2) / (2 * Prm.riskTolerance i * M.impact)
    let H' : ℝ≥0 → Ω → ℝ := fun t ω ↦ kCoeff * ψ t ω
    let Z := hWQ.stochasticExp H' M.horizon
    have hZ_int := (hWQ.supermartingale_stochasticExp hcQ (hψ_Q.const_mul kCoeff)).integrable
      M.horizon
    have hZ_pos : ∀ᵐ ω ∂Q, 0 < Z ω := .of_forall fun ω ↦ hWQ.stochasticExp_pos H' M.horizon ω
    have hk_ne : kCoeff ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hα))
      (mul_ne_zero M.numAgents_coe_ne_zero M.volatility_ne_zero)
    have hpow_ae : g =ᵐ[Q] fun ω ↦ (Z ω) ^ q := by
      filter_upwards [(hWQ.localItoIntegral_const_mul_indist hcQ kCoeff hψ_Q).ae_eq_eval M.horizon]
        with ω hmul
      dsimp only [g]; change _ = (hWQ.stochasticExp H' M.horizon ω) ^ q
      rw [hWQ.stochasticExp_apply, ← Real.exp_mul]; congr 1
      rw [show H' = fun t ω ↦ kCoeff * ψ t ω from rfl, hmul, itoQuadVar_const_mul]
      dsimp only [q, kCoeff]
      have h2δα := mul_ne_zero (mul_ne_zero two_ne_zero (Prm.riskTolerance_pos i).ne') hα
      field_simp [M.numAgents_coe_ne_zero, (Prm.riskTolerance_pos i).ne', M.volatility_ne_zero,
        hα, h2δα]
    rw [lintegral_congr_ae (hpow_ae.mono fun ω hω ↦ by rw [hω])] at hlint_master
    have hsharp : (1 ≤ ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂Q) ∧
        (∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂Q = 1 → Z =ᵐ[Q] 1) := by
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · exact lintegral_rpow_ge_one_of_neg (div_neg_of_pos_of_neg
            (mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos))
            (mul_neg_of_pos_of_neg (mul_pos two_pos (Prm.riskTolerance_pos i)) hneg))
          hZ_int hZ_pos (hφ.integral_stochasticExp_le_one_girsanov_const cG kCoeff φStar hWQ)
      · exact lintegral_rpow_ge_one_of_gt_one (by
            dsimp only [q]; rw [one_lt_div (mul_pos (mul_pos two_pos (Prm.riskTolerance_pos i))
              hpos)]; linarith) hZ_int (hZ_pos.mono fun _ h ↦ h.le)
          ((hPos hpos).integral_stochasticExp_eq_one_girsanov_const cG kCoeff φStar hWQ)
    refine hfinish hlint_master hsharp.1 fun h1 ↦ Filter.Eventually.mono (hPQ.ae_le
      (stochasticExp_const_mul_eq_one_ae_zero hWQ hcQ hψ_Q hk_ne (hsharp.2 h1))) fun ω hω ↦
      hω.mono fun s hs ↦ sub_eq_zero.mp hs

/-- When `M.impact < 0`, optimality of `caraAuxOptStrategy` holds unconditionally across all
admissible strategies `φ ∈ IsAdmissibleStrategy M` (`LocallyBrownianIntegrable`), with no
boundedness or exponential quadratic-variation condition. -/
theorem caraAux_optimal_of_impact_neg {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hImpact : M.impact < 0) {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy M φ) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    caraAuxObjective M Prm other i φ ≤
      caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i) :=
  (caraAux_optimal_and_unique_core M Prm hOther (caraImpactBound_of_impact_neg M Prm hImpact i) hφ
    (fun h0 ↦ absurd h0 hImpact.ne) (fun hp ↦ absurd hp hImpact.not_gt)).1

/-- When `M.impact < 0`, any `φ ∈ IsAdmissibleStrategy M` achieving the optimal auxiliary objective
agrees with `caraAuxOptStrategy` a.e. on `(0, M.horizon]`. -/
theorem caraAux_unique_of_impact_neg {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hImpact : M.impact < 0) {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy M φ)
    (hopt : caraAuxObjective M Prm other i φ = caraAuxObjective M Prm other i (fun _ _ ↦
      caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
        M.numAgents) * ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)) i)) :
    ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)),
      φ s ω = caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
        M.numAgents) * ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)) i :=
  (caraAux_optimal_and_unique_core M Prm hOther (caraImpactBound_of_impact_neg M Prm hImpact i) hφ
    (fun h0 ↦ absurd h0 hImpact.ne) (fun hp ↦ absurd hp hImpact.not_gt)).2 hopt

/-- Whenever `0 < n σ² - 2 δ_i α`, `caraAuxOptStrategy` maximizes `caraAuxObjective` over all
`IsExpQuadVarAdmissible M` strategies. -/
theorem caraAux_optimal_of_expQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsExpQuadVarAdmissible M φ) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    caraAuxObjective M Prm other i φ ≤
      caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i) :=
  (caraAux_optimal_and_unique_core M Prm hOther hBound hφ.1 (fun _ ↦ hφ) (fun _ ↦ hφ)).1

/-- Whenever `0 < n σ² - 2 δ_i α`, any `IsExpQuadVarAdmissible M` strategy achieving the optimal
auxiliary objective agrees with `caraAuxOptStrategy` a.e. on `(0, M.horizon]`. -/
theorem caraAux_unique_of_expQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsExpQuadVarAdmissible M φ)
    (hopt : caraAuxObjective M Prm other i φ = caraAuxObjective M Prm other i (fun _ _ ↦
      caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
        M.numAgents) * ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)) i)) :
    ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 M.horizon)),
      φ s ω = caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
        M.numAgents) * ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)) i :=
  (caraAux_optimal_and_unique_core M Prm hOther hBound hφ.1 (fun _ ↦ hφ) (fun _ ↦ hφ)).2 hopt

/-- Whenever `0 < n σ² - 2 δ_i α`, optimality of `caraAuxOptStrategy` holds over all bounded
admissible strategies `IsAdmissibleStrategy M φ ∧ IsBoundedStrategy M φ`. -/
theorem caraAux_optimal_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hBound : 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)
    {φ : ℝ≥0 → Ω → ℝ} (hadm : IsAdmissibleStrategy M φ) (hbdd : IsBoundedStrategy M φ) :
    let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
      ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
    caraAuxObjective M Prm other i φ ≤
      caraAuxObjective M Prm other i (fun _ _ ↦ caraAuxOptStrategy M Prm muTilde i) :=
  caraAux_optimal_of_expQuadVarAdmissible M Prm hOther hBound
    (hadm.isExpQuadVarAdmissible_of_bounded hbdd)

end AuxProblemSolution

/-! ### 3. Doubling-Strategy Separation for Nonnegative Impact `0 ≤ α` -/

section DoublingCounterexample

/-- When `0 ≤ M.impact`, over unrestricted `IsAdmissibleStrategy M` there exists
`φ ∈ IsAdmissibleStrategy M` whose `caraAuxObjective` strictly exceeds that of any constant strategy
(and in particular `caraAuxOptStrategy`). -/
theorem caraAux_not_optimal_of_impact_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) {cOther : Fin M.numAgents → ℝ}
    {i : Fin M.numAgents} (hOther : ∀ j, j ≠ i → other j = fun _ _ ↦ cOther j)
    (hImpact : 0 ≤ M.impact) (a : ℝ) :
    ∃ φ : ℝ≥0 → Ω → ℝ, IsAdmissibleStrategy M φ ∧
      caraAuxObjective M Prm other i (fun _ _ ↦ a) < caraAuxObjective M Prm other i φ := by
  have := M.isProbabilityMeasure
  let muTilde := M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
    ((∑ j ∈ Finset.univ.erase i, cOther j) / M.numAgents)
  let val := -Real.exp (-(1 / Prm.riskTolerance i) * caraAuxInitialCapital M Prm i -
    ((1 / Prm.riskTolerance i) * a * (muTilde + (M.impact / M.numAgents) * a) -
      (1 / 2) * ((M.volatility / Prm.riskTolerance i) * a) ^ 2) * (M.horizon : ℝ))
  let C_drift : ℝ := if M.impact = 0 then 0
    else (muTilde ^ 2 / (4 * (M.impact / M.numAgents))) * (M.horizon : ℝ)
  let target : ℝ := -Prm.riskTolerance i * Real.log (-val) - caraAuxInitialCapital M Prm i +
    C_drift
  let K : ℝ := max 1 ((target + 1) / M.volatility)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let sgn : ℝ := if 0 ≤ muTilde then 1 else -1
  have hsgn : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  obtain ⟨hadm, hito_ge, hφ_bdd⟩ :=
    doublingStrategyProc_locallyBrownianIntegrable_and_ito_ge M.isFilteredPreBrownian
      M.ae_continuous_brownian M.horizon_pos hK hsgn
  let φ := doublingStrategyProc M.brownian M.horizon K sgn
  have hdrift_ge : ∀ᵐ ω ∂M.prob, -C_drift ≤ ∫ s in Set.Ioc 0 M.horizon, φ s ω *
      (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω) ∂nnvolume := by
    filter_upwards [hφ_bdd] with ω ⟨B, hB0, hB_le⟩
    have haesm : AEStronglyMeasurable
        (fun s ↦ φ s ω * (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω))
        (nnvolume.restrict (Set.Ioc 0 M.horizon)) := by
      have hsp : IsStronglyPredictable M.filtration
          (fun s ω' ↦ φ s ω' * (muTilde + (M.impact / M.numAgents) * φ s ω')) :=
        hadm.isStronglyPredictable.mul
          (stronglyMeasurable_const.add (hadm.isStronglyPredictable.const_mul _))
      have hm : AEStronglyMeasurable
          (fun s ↦ φ s ω * (muTilde + (M.impact / M.numAgents) * φ s ω))
          (nnvolume.restrict (Set.Ioc 0 M.horizon)) :=
        (((hsp.mono M.filtration.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      refine hm.congr (.of_forall fun s ↦ ?_)
      dsimp only; rw [caraAuxStrategy_const_drift M Prm hOther s ω]
    have hInt : IntegrableOn (fun s ↦ φ s ω * (caraAuxDrift M Prm other i s ω +
        (M.impact / M.numAgents) * φ s ω)) (Set.Ioc 0 M.horizon) nnvolume := by
      have hdom : IntegrableOn (fun _ ↦ B * (|muTilde| + (M.impact / M.numAgents) * B))
          (Set.Ioc 0 M.horizon) nnvolume :=
        integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      refine hdom.mono' haesm (.of_forall fun s ↦ ?_)
      rw [caraAuxStrategy_const_drift M Prm hOther s ω, Real.norm_eq_abs, abs_mul]
      have h1 : |muTilde + (M.impact / M.numAgents) * φ s ω| ≤
          |muTilde| + (M.impact / M.numAgents) * B := by
        calc |muTilde + (M.impact / M.numAgents) * φ s ω|
            ≤ |muTilde| + |(M.impact / M.numAgents) * φ s ω| := abs_add_le _ _
          _ = |muTilde| + (M.impact / M.numAgents) * |φ s ω| := by
              rw [abs_mul, _root_.abs_of_nonneg (div_nonneg hImpact M.numAgents_coe_pos.le)]
          _ ≤ |muTilde| + (M.impact / M.numAgents) * B :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB_le s)
                (div_nonneg hImpact M.numAgents_coe_pos.le))
      exact mul_le_mul (hB_le s) h1 (abs_nonneg _) hB0
    have hpt (s : ℝ≥0) : -(C_drift / (M.horizon : ℝ)) ≤
        φ s ω * (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω) := by
      rw [caraAuxStrategy_const_drift M Prm hOther s ω]
      change -(C_drift / (M.horizon : ℝ)) ≤ φ s ω * (muTilde + (M.impact / M.numAgents) * φ s ω)
      by_cases h0 : M.impact = 0
      · dsimp only [C_drift]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, zero_div, neg_zero, h0, zero_div, zero_mul,
          add_zero, show φ s ω * muTilde = (sgn * φ s ω) * (sgn * muTilde) by
            calc φ s ω * muTilde = (sgn ^ 2) * (φ s ω * muTilde) := by rw [hsgn, one_mul]
              _ = _ := by ring]
        exact mul_nonneg (doublingStrategyProc_nonneg_mul M.brownian M.horizon_pos hsgn s ω)
          (by dsimp only [sgn]; split_ifs with hmu <;> linarith)
      · have ha_pos := div_pos (lt_of_le_of_ne hImpact (Ne.symm h0)) M.numAgents_coe_pos
        have hC_eq : C_drift / (M.horizon : ℝ) = muTilde ^ 2 / (4 * (M.impact / M.numAgents)) :=
          by dsimp only [C_drift]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
            mul_div_cancel_right₀ _ M.horizon_coe_pos.ne']
        have hsq := mul_nonneg ha_pos.le
          (sq_nonneg (φ s ω + muTilde / (2 * (M.impact / M.numAgents))))
        have hid : φ s ω * (muTilde + (M.impact / M.numAgents) * φ s ω) =
            (M.impact / M.numAgents) * (φ s ω + muTilde / (2 * (M.impact / M.numAgents))) ^ 2 -
              muTilde ^ 2 / (4 * (M.impact / M.numAgents)) := by
          field_simp [ha_pos.ne', M.numAgents_coe_ne_zero]; ring
        linarith
    calc -C_drift = ∫ _ in Set.Ioc 0 M.horizon, -(C_drift / (M.horizon : ℝ)) ∂nnvolume := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_neg, mul_div_cancel₀ _ M.horizon_coe_pos.ne']
      _ ≤ _ := setIntegral_mono_on (integrableOn_const
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)) hInt measurableSet_Ioc fun s _ ↦ hpt s
  let B : ℝ := caraAuxInitialCapital M Prm i - C_drift + M.volatility * K
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob ≤
      ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) := by
    calc ∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) ∂M.prob := by
          refine lintegral_mono_ae ?_
          filter_upwards [hito_ge, hdrift_ge] with ω hω hdg
          rw [caraAuxDisutility_apply]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_
            (neg_nonpos.mpr (one_div_nonneg.mpr (Prm.riskTolerance_pos i).le))))
          have hvw := mul_le_mul_of_nonneg_left hω M.volatility_pos.le
          rw [caraAuxWealth_apply]; linarith
      _ = ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hexp_lt : Real.exp (-(1 / Prm.riskTolerance i) * B) < -val := by
    have hδ := Prm.riskTolerance_pos i
    rw [← Real.exp_log (neg_pos.mpr (neg_lt_zero.mpr (Real.exp_pos _)))]
    refine Real.exp_lt_exp.mpr ?_
    have hσK := (div_le_iff₀ M.volatility_pos).mp (le_max_right 1 ((target + 1) / M.volatility))
    have h3 : -(1 / Prm.riskTolerance i) * (caraAuxInitialCapital M Prm i - C_drift + target) =
        Real.log (-val) := by dsimp only [target]; field_simp [hδ.ne']; ring
    linarith [mul_lt_mul_of_neg_left (by dsimp only [B]; linarith :
      caraAuxInitialCapital M Prm i - C_drift + target < B)
      (neg_neg_iff_pos.mpr (one_div_pos.mpr hδ))]
  refine ⟨φ, hadm, ?_⟩; rw [(caraAuxObjective_const M Prm hOther a).2.2, caraAuxObjective_def]
  have h1 : ((-Real.exp (-(1 / Prm.riskTolerance i) * B) : ℝ) : EReal) ≤
      -((∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob : ℝ≥0∞) : EReal) := by
    have hcoe : (Real.exp (-(1 / Prm.riskTolerance i) * B) : EReal) =
        ((ENNReal.ofReal (Real.exp (-(1 / Prm.riskTolerance i) * B)) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
    rw [EReal.coe_neg, hcoe]
    exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_le)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h1

end DoublingCounterexample

/-! ### 4. Theorem 3.3 and Remark 3.4: Constant CARA Nash Equilibria -/

section EquilibriumCharacterization

private lemma caraHatTheta_lt_one_aux {n : ℕ} (hn : 0 < n) (Prm : RelativeInvestorParams n) :
    caraHatTheta Prm < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm (j : Fin n) : Prm.concernWeight j / (n + Prm.concernWeight j) < 1 / (n : ℝ) := by
    have hden := add_pos_of_pos_of_nonneg hn_pos (Prm.concernWeight_nonneg j)
    rw [div_lt_div_iff₀ hden hn_pos, one_mul]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Prm.concernWeight_le_one j, Prm.concernWeight_nonneg j]
  rw [caraHatTheta_def]
  calc ∑ j : Fin n, Prm.concernWeight j / (n + Prm.concernWeight j)
      < ∑ _j : Fin n, (1 / (n : ℝ)) :=
        Finset.sum_lt_sum (fun j _ ↦ (hterm j).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hterm ⟨0, hn⟩⟩
    _ = 1 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hn_pos.ne']

private lemma caraDenom_pos_of_impactBound {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (j : Fin M.numAgents) :
    0 < M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact := by
  have h1 := mul_pos M.numAgents_coe_pos (sq_pos_of_pos M.volatility_pos); linarith [hBound j]

/-- Closed-form sum of `caraOptimalStrategy` across all investors under
`caraEquilibriumExistsCond`. -/
theorem caraOptimalStrategy_sum {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (hCond : caraEquilibriumExistsCond M Prm) :
    ∑ j : Fin M.numAgents, caraOptimalStrategy M Prm j =
      (∑ j : Fin M.numAgents, (M.numAgents / (M.numAgents + Prm.concernWeight j)) *
        ((M.numAgents * Prm.riskTolerance j) /
          (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) * M.drift) /
      (1 - caraHatTheta Prm - ∑ j : Fin M.numAgents,
        (M.numAgents * M.impact * Prm.riskTolerance j) / ((M.numAgents + Prm.concernWeight j) *
          (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))) := by
  let n : ℝ := M.numAgents
  let denom : ℝ := 1 - caraHatTheta Prm - ∑ j : Fin M.numAgents,
    (n * M.impact * Prm.riskTolerance j) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))
  let sumFirst : ℝ := ∑ j : Fin M.numAgents, (n / (n + Prm.concernWeight j)) *
    ((n * Prm.riskTolerance j) / (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) * M.drift
  have hdenom : denom ≠ 0 := by
    dsimp only [denom, n]; exact sub_ne_zero.mpr ((caraEquilibriumExistsCond_iff M Prm).mp hCond)
  calc ∑ j : Fin M.numAgents, caraOptimalStrategy M Prm j
      = ∑ j : Fin M.numAgents, ((n / (n + Prm.concernWeight j)) *
          ((n * Prm.riskTolerance j * M.drift) / (n * M.volatility ^ 2 -
            Prm.riskTolerance j * M.impact)) + (Prm.concernWeight j / (n + Prm.concernWeight j) +
            (n * M.impact * Prm.riskTolerance j) / ((n + Prm.concernWeight j) *
              (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))) * (sumFirst / denom)) :=
        Finset.sum_congr rfl fun j _ ↦ caraOptimalStrategy_def M Prm j
    _ = sumFirst + (1 - denom) * (sumFirst / denom) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · congr 1; rw [Finset.sum_add_distrib, ← caraHatTheta_def]; dsimp only [denom]; ring
    _ = sumFirst / denom := by field_simp [hdenom]; ring

private lemma caraLinearRow_iff (n σ α δ μ θ S ci : ℝ) (hn : n ≠ 0)
    (hnt : n + θ ≠ 0) (hden1 : n * σ ^ 2 - δ * α ≠ 0) (hden2 : n * σ ^ 2 - 2 * δ * α ≠ 0) :
    ci - (θ / n) * (S - ci) =
      n * δ * (μ + α * ((n + θ) / n) * ((S - ci) / n)) / (n * σ ^ 2 - 2 * δ * α) ↔
    ci = (n / (n + θ)) * ((n * δ * μ) / (n * σ ^ 2 - δ * α)) +
      (θ / (n + θ) + (n * α * δ) / ((n + θ) * (n * σ ^ 2 - δ * α))) * S := by
  have hL : ci - (θ / n) * (S - ci) = (n * ci - θ * (S - ci)) / n := by field_simp [hn]
  have hR : n * δ * (μ + α * ((n + θ) / n) * ((S - ci) / n)) / (n * σ ^ 2 - 2 * δ * α) =
      δ * (n ^ 2 * μ + α * (n + θ) * (S - ci)) / (n * (n * σ ^ 2 - 2 * δ * α)) := by
    field_simp [hn, hden2]
  have hG : (n / (n + θ)) * ((n * δ * μ) / (n * σ ^ 2 - δ * α)) +
      (θ / (n + θ) + (n * α * δ) / ((n + θ) * (n * σ ^ 2 - δ * α))) * S =
      (n ^ 2 * δ * μ + (θ * (n * σ ^ 2 - δ * α) + n * α * δ) * S) /
        ((n + θ) * (n * σ ^ 2 - δ * α)) := by field_simp [hnt, hden1]
  rw [hL, hR, div_eq_div_iff hn (mul_ne_zero hn hden2), hG, eq_div_iff (mul_ne_zero hnt hden1)]
  exact ⟨fun h ↦ by
      have h' := mul_right_cancel₀ hn (by linear_combination h :
        ((n * ci - θ * (S - ci)) * (n * σ ^ 2 - 2 * δ * α)) * n =
          (δ * (n ^ 2 * μ + α * (n + θ) * (S - ci))) * n)
      linear_combination h',
    fun h ↦ by linear_combination n * h⟩

private lemma caraLinearSystem_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (c : Fin M.numAgents → ℝ) :
    (∀ i, c i - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, c j =
      caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
        M.numAgents) * ((∑ j ∈ Finset.univ.erase i, c j) / M.numAgents)) i) ↔
    (caraEquilibriumExistsCond M Prm ∧ c = caraOptimalStrategy M Prm) := by
  have hn_pos := M.numAgents_coe_pos; let n : ℝ := M.numAgents
  let denom : ℝ := 1 - caraHatTheta Prm - ∑ j : Fin M.numAgents,
    (n * M.impact * Prm.riskTolerance j) / ((n + Prm.concernWeight j) *
      (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))
  let sumFirst : ℝ := ∑ j : Fin M.numAgents, (n / (n + Prm.concernWeight j)) *
    ((n * Prm.riskTolerance j) / (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) * M.drift
  have hsumFirst_pos : 0 < sumFirst := Finset.sum_pos (fun j _ ↦ mul_pos (mul_pos
    (div_pos hn_pos (add_pos_of_pos_of_nonneg hn_pos (Prm.concernWeight_nonneg j)))
    (div_pos (mul_pos hn_pos (Prm.riskTolerance_pos j))
      (caraDenom_pos_of_impactBound M Prm hBound j))) M.drift_pos)
    ⟨⟨0, M.numAgents_pos⟩, Finset.mem_univ _⟩
  have hrow_iff (i : Fin M.numAgents) :
      (c i - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, c j =
        caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
          M.numAgents) * ((∑ j ∈ Finset.univ.erase i, c j) / M.numAgents)) i) ↔
      (c i = (n / (n + Prm.concernWeight i)) * ((n * Prm.riskTolerance i * M.drift) /
          (n * M.volatility ^ 2 - Prm.riskTolerance i * M.impact)) + (Prm.concernWeight i / (n +
          Prm.concernWeight i) + (n * M.impact * Prm.riskTolerance i) / ((n + Prm.concernWeight i) *
          (n * M.volatility ^ 2 - Prm.riskTolerance i * M.impact))) *
          (∑ j : Fin M.numAgents, c j)) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), caraAuxOptStrategy_def]
    simpa only [n] using caraLinearRow_iff M.numAgents M.volatility M.impact
      (Prm.riskTolerance i) M.drift (Prm.concernWeight i) (∑ j : Fin M.numAgents, c j) (c i)
      hn_pos.ne' (add_pos_of_pos_of_nonneg hn_pos (Prm.concernWeight_nonneg i)).ne'
      (caraDenom_pos_of_impactBound M Prm hBound i).ne' (hBound i).ne'
  constructor
  · intro hsys; have hrow := fun i ↦ (hrow_iff i).mp (hsys i)
    have hsum_eq : denom * (∑ j : Fin M.numAgents, c j) = sumFirst := by
      have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hrow i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
      have hcoeff : (∑ i : Fin M.numAgents, (Prm.concernWeight i / (n + Prm.concernWeight i) +
          (n * M.impact * Prm.riskTolerance i) / ((n + Prm.concernWeight i) *
            (n * M.volatility ^ 2 - Prm.riskTolerance i * M.impact)))) = 1 - denom := by
        rw [Finset.sum_add_distrib, ← caraHatTheta_def]; dsimp only [denom]; ring
      have hsf : (∑ i : Fin M.numAgents, (n / (n + Prm.concernWeight i)) *
          ((n * Prm.riskTolerance i * M.drift) /
            (n * M.volatility ^ 2 - Prm.riskTolerance i * M.impact))) = sumFirst :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsf, hcoeff] at htot; linarith
    have hdenom_ne : denom ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsum_eq; linarith
    refine ⟨(caraEquilibriumExistsCond_iff M Prm).mpr (sub_ne_zero.mp hdenom_ne), funext fun i ↦ ?_⟩
    rw [hrow i, show (∑ j : Fin M.numAgents, c j) = sumFirst / denom from by
      rw [eq_div_iff hdenom_ne, mul_comm]; exact hsum_eq, caraOptimalStrategy_def]
  · rintro ⟨hCond, rfl⟩ i
    rw [hrow_iff i, caraOptimalStrategy_sum M Prm hCond, caraOptimalStrategy_def]

/-- Fixed-point optimality identity satisfied by `caraOptimalStrategy`. -/
theorem caraOptimalStrategy_fixedPoint {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (hCond : caraEquilibriumExistsCond M Prm) (i : Fin M.numAgents) :
    let c := caraOptimalStrategy M Prm
    c i - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, c j =
      caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
        M.numAgents) * ((∑ j ∈ Finset.univ.erase i, c j) / M.numAgents)) i :=
  (caraLinearSystem_iff M Prm hBound (caraOptimalStrategy M Prm)).mpr ⟨hCond, rfl⟩ i

private lemma caraOptimalProfile_aux_eq {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (hCond : caraEquilibriumExistsCond M Prm) (i : Fin M.numAgents) :
    caraAuxStrategy Prm (caraOptimalProfile M Prm) i = fun _ _ ↦ caraAuxOptStrategy M Prm
      (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
        ((∑ j ∈ Finset.univ.erase i, caraOptimalStrategy M Prm j) / M.numAgents)) i :=
  funext fun _ ↦ funext fun _ ↦ (by
    simp only [caraAuxStrategy_apply, caraOptimalProfile_apply]
    exact caraOptimalStrategy_fixedPoint M Prm hBound hCond i)

/-- When `0 < n σ² - 2 δ_j α` for all `j` and `caraEquilibriumExistsCond M Prm` holds,
`caraOptimalProfile M Prm` is a Nash equilibrium over `IsExpQuadVarAdmissible M`. -/
theorem caraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible {Ω : Type*}
    [MeasurableSpace Ω] (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (hCond : caraEquilibriumExistsCond M Prm) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsExpQuadVarAdmissible M π})
      (caraObjective M Prm) (caraOptimalProfile M Prm) := by
  refine ⟨fun _ ↦ isExpQuadVarAdmissible_const M _, fun i σ hσ ↦ ?_⟩
  have hprof : ∀ j, IsAdmissibleStrategy M (caraOptimalProfile M Prm j) :=
    fun _ ↦ isAdmissibleStrategy_const M _
  rw [caraObjective_eq_caraAuxObjective M Prm hprof i,
    caraObjective_update_eq_caraAuxObjective M Prm hprof i hσ.1,
    caraOptimalProfile_aux_eq M Prm hBound hCond i]
  have hσ_eq : caraAuxStrategy Prm (Function.update (caraOptimalProfile M Prm) i σ) i =
      fun t ω ↦ σ t ω - (Prm.concernWeight i / M.numAgents) *
        ∑ j ∈ Finset.univ.erase i, caraOptimalStrategy M Prm j := by
    rw [caraAuxStrategy_update]; ext t ω
    simp only [otherStrategySum_apply, caraOptimalProfile_apply]
  exact caraAux_optimal_of_expQuadVarAdmissible M Prm (fun _ _ ↦ rfl) (hBound i)
    (hσ_eq ▸ hσ.shift _)

/-- When `0 < n σ² - 2 δ_j α` for all `j` and `caraEquilibriumExistsCond M Prm` holds,
`caraOptimalProfile M Prm` is a Nash equilibrium over
`{π | IsAdmissibleStrategy M π ∧ IsBoundedStrategy M π}` and over
`{π | IsGlobalBoundedStrategy M π}`. -/
theorem caraOptimalProfile_isNashEquilibrium_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (hCond : caraEquilibriumExistsCond M Prm) :
    GameTheory.IsNashEquilibriumOn
        (fun _ ↦ {π | IsAdmissibleStrategy M π ∧ IsBoundedStrategy M π})
        (caraObjective M Prm) (caraOptimalProfile M Prm) ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsGlobalBoundedStrategy M π})
        (caraObjective M Prm) (caraOptimalProfile M Prm) :=
  have h := caraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible M Prm hBound hCond
  ⟨⟨fun _ ↦ ⟨isAdmissibleStrategy_const M _, isBoundedStrategy_const M _⟩,
      fun i σ hσ ↦ h.2 i σ (hσ.1.isExpQuadVarAdmissible_of_bounded hσ.2)⟩,
    ⟨fun _ ↦ isGlobalBoundedStrategy_const M _, fun i σ hσ ↦ h.2 i σ hσ.isExpQuadVarAdmissible⟩⟩

/-- When `M.impact < 0` and `caraEquilibriumExistsCond M Prm` holds, `caraOptimalProfile M Prm` is
a Nash equilibrium over all `IsAdmissibleStrategy M` (`LocallyBrownianIntegrable`). -/
theorem caraOptimalProfile_isNashEquilibrium_of_impact_neg {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hImpact : M.impact < 0) (hCond : caraEquilibriumExistsCond M Prm) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
      (caraObjective M Prm) (caraOptimalProfile M Prm) := by
  refine ⟨fun _ ↦ isAdmissibleStrategy_const M _, fun i σ hσ ↦ ?_⟩
  have hprof : ∀ j, IsAdmissibleStrategy M (caraOptimalProfile M Prm j) :=
    fun _ ↦ isAdmissibleStrategy_const M _
  rw [caraObjective_eq_caraAuxObjective M Prm hprof i,
    caraObjective_update_eq_caraAuxObjective M Prm hprof i hσ,
    caraOptimalProfile_aux_eq M Prm (caraImpactBound_of_impact_neg M Prm hImpact) hCond i]
  exact caraAux_optimal_of_impact_neg M Prm (fun _ _ ↦ rfl) hImpact
    (caraAuxStrategy_isAdmissibleStrategy Prm (fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa only [Function.update_self] using (show IsAdmissibleStrategy M σ from hσ)
      · simpa only [Function.update_of_ne hij] using hprof j) i)

/-- Over any admissible strategy class `adm` containing all constant strategies, when
`0 < n σ² - 2 δ_j α` for all `j`, any constant Nash equilibrium `fun j _ _ ↦ c j` forces
`caraEquilibriumExistsCond M Prm` and `c = caraOptimalStrategy M Prm`. -/
theorem caraOptimalProfile_unique_constant_nash {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    {adm : Set (ℝ≥0 → Ω → ℝ)} (hadm_const : ∀ a : ℝ, (fun _ _ ↦ a) ∈ adm)
    (c : Fin M.numAgents → ℝ)
    (hNash : GameTheory.IsNashEquilibriumOn (fun _ ↦ adm) (caraObjective M Prm)
      (fun j _ _ ↦ c j)) :
    caraEquilibriumExistsCond M Prm ∧ c = caraOptimalStrategy M Prm := by
  refine (caraLinearSystem_iff M Prm hBound c).mp fun i ↦ ?_
  let π : Fin M.numAgents → ℝ≥0 → Ω → ℝ := fun j _ _ ↦ c j
  have hπ : ∀ j, IsAdmissibleStrategy M (π j) := fun j ↦ isAdmissibleStrategy_const M (c j)
  let φStar := caraAuxOptStrategy M Prm (M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) /
    M.numAgents) * ((∑ j ∈ Finset.univ.erase i, c j) / M.numAgents)) i
  let σStar : ℝ≥0 → Ω → ℝ := fun _ _ ↦
    φStar + (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, c j
  have hopt_obj := hNash.2 i σStar (hadm_const _)
  rw [caraObjective_eq_caraAuxObjective M Prm hπ i,
    caraObjective_update_eq_caraAuxObjective M Prm hπ i (isAdmissibleStrategy_const M _),
    show caraAuxStrategy Prm (Function.update π i σStar) i = fun _ _ ↦ φStar by
      ext t ω; rw [caraAuxStrategy_update]; simp only [otherStrategySum_apply, π, σStar]; ring,
    show caraAuxStrategy Prm π i = fun _ _ ↦ c i - (Prm.concernWeight i / M.numAgents) *
      ∑ j ∈ Finset.univ.erase i, c j by ext t ω; simp only [caraAuxStrategy_apply, π]] at hopt_obj
  exact (caraAuxObjective_const_le_opt M Prm (fun _ _ ↦ rfl) (hBound i)
    (c i - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, c j)).2
    (le_antisymm (caraAuxObjective_const_le_opt M Prm (fun _ _ ↦ rfl) (hBound i) _).1 hopt_obj)

/-- When `0 < n σ² - 2 δ_j α` for all `j` and `caraEquilibriumExistsCond M Prm` fails, no constant
strategy profile `fun j _ _ ↦ c j` is a Nash equilibrium over any admissible class containing all
constant strategies. -/
theorem no_constant_nash_of_not_caraEquilibriumExistsCond {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact)
    (hNot : ¬ caraEquilibriumExistsCond M Prm)
    {adm : Set (ℝ≥0 → Ω → ℝ)} (hadm_const : ∀ a : ℝ, (fun _ _ ↦ a) ∈ adm)
    (c : Fin M.numAgents → ℝ) :
    ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ adm) (caraObjective M Prm) (fun j _ _ ↦ c j) :=
  fun hNash ↦ hNot (caraOptimalProfile_unique_constant_nash M Prm hBound hadm_const c hNash).1

/-- Over unrestricted `IsAdmissibleStrategy M`, when `0 ≤ M.impact`, `caraOptimalProfile M Prm`
fails to be a Nash equilibrium. -/
theorem caraOptimalProfile_not_isNashEquilibrium_of_impact_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hImpact : 0 ≤ M.impact) :
    ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
      (caraObjective M Prm) (caraOptimalProfile M Prm) := by
  intro hNash; let i : Fin M.numAgents := ⟨0, M.numAgents_pos⟩
  let a := caraOptimalStrategy M Prm i -
    (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, caraOptimalStrategy M Prm j
  obtain ⟨φ, hφ_adm, hφ_gt⟩ := caraAux_not_optimal_of_impact_nonneg M Prm
    (caraOptimalProfile M Prm) (i := i) (fun _ _ ↦ rfl) hImpact a
  let σ : ℝ≥0 → Ω → ℝ := fun t ω ↦ φ t ω +
    (Prm.concernWeight i / M.numAgents) * otherStrategySum (caraOptimalProfile M Prm) i t ω
  have hσ_adm : IsAdmissibleStrategy M σ := hφ_adm.add (by
    rw [show (fun t ω ↦ (Prm.concernWeight i / M.numAgents) *
        otherStrategySum (caraOptimalProfile M Prm) i t ω) = fun _ _ ↦
        (Prm.concernWeight i / M.numAgents) *
          ∑ j ∈ Finset.univ.erase i, caraOptimalStrategy M Prm j by
      ext t ω; simp [otherStrategySum_apply, caraOptimalProfile_apply]]
    exact isAdmissibleStrategy_const M _)
  have hprof : ∀ j, IsAdmissibleStrategy M (caraOptimalProfile M Prm j) :=
    fun _ ↦ isAdmissibleStrategy_const M _
  have hle := hNash.2 i σ hσ_adm
  rw [caraObjective_eq_caraAuxObjective M Prm hprof i,
    caraObjective_update_eq_caraAuxObjective M Prm hprof i hσ_adm,
    show caraAuxStrategy Prm (caraOptimalProfile M Prm) i = fun _ _ ↦ a by
      ext t ω; simp [caraAuxStrategy_apply, a],
    caraAuxStrategy_add_cancel Prm (caraOptimalProfile M Prm) i φ] at hle
  exact not_lt_of_ge hle hφ_gt

/-- Zero price-impact specialization (`M.impact = 0`): `caraEquilibriumExistsCond` holds
automatically, every `caraOptimalStrategy M Prm i` is strictly positive, and it takes the closed
zero-impact form. -/
theorem caraOptimalStrategy_impact_zero {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (hα : M.impact = 0) :
    caraEquilibriumExistsCond M Prm ∧ (∀ i, 0 < caraOptimalStrategy M Prm i) ∧
      ∀ i, caraOptimalStrategy M Prm i =
        ((M.numAgents * Prm.riskTolerance i) / (M.numAgents + Prm.concernWeight i) +
          (Prm.concernWeight i / ((1 - caraHatTheta Prm) * (M.numAgents + Prm.concernWeight i))) *
            ∑ j : Fin M.numAgents,
              (M.numAgents * Prm.riskTolerance j) / (M.numAgents + Prm.concernWeight j)) *
          (M.drift / M.volatility ^ 2) := by
  have hn := M.numAgents_coe_pos; have hσ := M.volatility_ne_zero
  have h1θ := sub_pos.mpr (caraHatTheta_lt_one_aux M.numAgents_pos Prm)
  have hCond : caraEquilibriumExistsCond M Prm := (caraEquilibriumExistsCond_iff M Prm).mpr (by
    simp only [hα, mul_zero, zero_mul, zero_div, Finset.sum_const_zero, sub_zero]; exact h1θ.ne')
  have hformula (i : Fin M.numAgents) : caraOptimalStrategy M Prm i =
      ((M.numAgents * Prm.riskTolerance i) / (M.numAgents + Prm.concernWeight i) +
        (Prm.concernWeight i / ((1 - caraHatTheta Prm) * (M.numAgents + Prm.concernWeight i))) *
          ∑ j : Fin M.numAgents,
            (M.numAgents * Prm.riskTolerance j) / (M.numAgents + Prm.concernWeight j)) *
        (M.drift / M.volatility ^ 2) := by
    rw [caraOptimalStrategy_def]
    simp only [hα, mul_zero, zero_mul, sub_zero, zero_div, Finset.sum_const_zero, add_zero]
    have hnt_i := (add_pos_of_pos_of_nonneg hn (Prm.concernWeight_nonneg i)).ne'
    have hsum_eq : (∑ j : Fin M.numAgents, ((M.numAgents : ℝ) /
        (M.numAgents + Prm.concernWeight j)) * ((M.numAgents * Prm.riskTolerance j) /
          (M.numAgents * M.volatility ^ 2)) * M.drift) =
        (∑ j : Fin M.numAgents, (M.numAgents * Prm.riskTolerance j) /
          (M.numAgents + Prm.concernWeight j)) * (M.drift / M.volatility ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnt_j := (add_pos_of_pos_of_nonneg hn (Prm.concernWeight_nonneg j)).ne'
      field_simp [hn.ne', hnt_j, hσ]
    rw [hsum_eq]; field_simp [hn.ne', hnt_i, hσ, h1θ.ne']
  refine ⟨hCond, fun i ↦ ?_, hformula⟩; rw [hformula i]
  have hnt_i := add_pos_of_pos_of_nonneg hn (Prm.concernWeight_nonneg i)
  exact mul_pos (add_pos_of_pos_of_nonneg (div_pos (mul_pos hn (Prm.riskTolerance_pos i)) hnt_i)
    (mul_nonneg (div_nonneg (Prm.concernWeight_nonneg i) (mul_pos h1θ hnt_i).le)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_pos hn (Prm.riskTolerance_pos j)).le
        (add_pos_of_pos_of_nonneg hn (Prm.concernWeight_nonneg j)).le)))
    (div_pos M.drift_pos (sq_pos_of_pos M.volatility_pos))

/-- Zero competition-concern specialization (`∀ j, θ_j = 0`): `caraHatTheta Prm = 0` and
`caraOptimalStrategy M Prm i` takes the closed no-competition form. -/
theorem caraOptimalStrategy_concernWeight_zero {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hθ : ∀ j, Prm.concernWeight j = 0) :
    caraHatTheta Prm = 0 ∧
      ∀ i, caraOptimalStrategy M Prm i =
        (M.numAgents * Prm.riskTolerance i * M.drift) /
            (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) +
          ((M.impact * Prm.riskTolerance i) /
              (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact)) *
            ((M.numAgents * ∑ j : Fin M.numAgents, Prm.riskTolerance j /
                (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) /
              (1 - M.impact * ∑ j : Fin M.numAgents, Prm.riskTolerance j /
                (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))) *
            M.drift := by
  have hn := M.numAgents_coe_ne_zero
  have hθhat : caraHatTheta Prm = 0 :=
    (caraHatTheta_def Prm).trans (Finset.sum_eq_zero fun j _ ↦ by simp [hθ j])
  refine ⟨hθhat, fun i ↦ ?_⟩; rw [caraOptimalStrategy_def, hθhat]; dsimp only
  have hden_eq : (1 - 0 - ∑ j : Fin M.numAgents, ((M.numAgents : ℝ) * M.impact *
      Prm.riskTolerance j) / ((M.numAgents + Prm.concernWeight j) *
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))) =
      1 - M.impact * ∑ j : Fin M.numAgents, Prm.riskTolerance j /
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) := by
    rw [sub_zero, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hθ j, add_zero]; field_simp [hn]
  have hsum_eq : (∑ j : Fin M.numAgents, ((M.numAgents : ℝ) / (M.numAgents + Prm.concernWeight j)) *
      ((M.numAgents * Prm.riskTolerance j) / (M.numAgents * M.volatility ^ 2 -
        Prm.riskTolerance j * M.impact)) * M.drift) = (M.numAgents * ∑ j : Fin M.numAgents,
      Prm.riskTolerance j / (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) *
      M.drift := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hθ j, add_zero, div_self hn, one_mul]; ring
  rw [hden_eq, hsum_eq, hθ i, add_zero, div_self hn, one_mul, zero_div, zero_add, show ((
      M.numAgents : ℝ) * M.impact * Prm.riskTolerance i) / (M.numAgents * (M.numAgents *
      M.volatility ^ 2 - Prm.riskTolerance i * M.impact)) = (M.impact * Prm.riskTolerance i) /
      (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) by field_simp [hn]]; ring

end EquilibriumCharacterization

/-! ### 5. Canonical Non-Degenerate Glued-Wiener Instantiations -/

section ConcreteWienerWitnesses

private lemma figure1Params_four_riskTolerance_le (j : Fin 12) :
    (figure1Params 4 (by norm_num)).riskTolerance j ≤ 4 := by
  fin_cases j <;> simp only [figure1Params_riskTolerance] <;> norm_num

/-- **Concrete negative-impact CARA Nash equilibrium on canonical glued Wiener space**:
for `n = 12`, `T = 1`, `μ = 0.03`, `σ = 0.2`, `α = -0.01 < 0`, and `figure1Params 4`,
`caraOptimalProfile` is a genuine Nash equilibrium over all `IsAdmissibleStrategy M` on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`. -/
theorem gluedWiener_cara_nash_neg_impact :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (-1 / 100)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm := figure1Params 4 (by norm_num)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧ caraEquilibriumExistsCond M Prm ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
        (caraObjective M Prm) (caraOptimalProfile M Prm) := by
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (-1 / 100)
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm := figure1Params 4 (by norm_num)
  have hCond : caraEquilibriumExistsCond M Prm := (caraEquilibriumExistsCond_iff M Prm).mpr
    (lt_of_le_of_lt (Finset.sum_nonpos fun j _ ↦ div_nonpos_of_nonpos_of_nonneg
      (by have hδ := (Prm.riskTolerance_pos j).le; simp only [M, gluedWienerMarket_numAgents,
        gluedWienerMarket_impact, Nat.cast_ofNat]; nlinarith)
      (by have := Prm.concernWeight_nonneg j; have hδ := (Prm.riskTolerance_pos j).le
          simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
            gluedWienerMarket_impact, Nat.cast_ofNat]; nlinarith))
      (sub_pos.mpr (caraHatTheta_lt_one_aux M.numAgents_pos Prm))).ne'
  exact ⟨inferInstance, hCond, caraOptimalProfile_isNashEquilibrium_of_impact_neg M Prm
    (by dsimp only [M]; simp only [gluedWienerMarket_impact]; norm_num) hCond⟩

/-- **Concrete positive-impact CARA Nash equilibrium & doubling-strategy separation on canonical
glued Wiener space**: for `n = 12`, `T = 1`, `μ = 0.03`, `σ = 0.2`, `α = 0.002 ∈ (0, 0.06)`,
and `figure1Params 4`, `caraOptimalProfile` is a Nash equilibrium over `IsExpQuadVarAdmissible M`
(and over bounded strategies), while failing over unrestricted `IsAdmissibleStrategy M`. -/
theorem gluedWiener_cara_nash_pos_impact :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 500)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm := figure1Params 4 (by norm_num)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact) ∧
      caraEquilibriumExistsCond M Prm ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsExpQuadVarAdmissible M π})
        (caraObjective M Prm) (caraOptimalProfile M Prm) ∧
      ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
        (caraObjective M Prm) (caraOptimalProfile M Prm) := by
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 500)
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm := figure1Params 4 (by norm_num)
  have hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact := by
    intro j; have hδ := figure1Params_four_riskTolerance_le j
    simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
      gluedWienerMarket_impact, Nat.cast_ofNat]; nlinarith
  have hθ_le : caraHatTheta Prm ≤ 1 / 2 := by
    calc caraHatTheta Prm
        = ∑ j : Fin 12, Prm.concernWeight j / ((12 : ℝ) + Prm.concernWeight j) := by
          simpa only [Nat.cast_ofNat] using caraHatTheta_def Prm
      _ ≤ ∑ j : Fin 12, Prm.concernWeight j / 12 := Finset.sum_le_sum fun j _ ↦
          div_le_div_of_nonneg_left (Prm.concernWeight_nonneg j) (by norm_num)
            (by linarith [Prm.concernWeight_nonneg j])
      _ ≤ 1 / 2 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Prm, figure1Params_concernWeight]
          norm_num
  have hsum_le : ∑ j : Fin M.numAgents, (M.numAgents * M.impact * Prm.riskTolerance j) /
      ((M.numAgents + Prm.concernWeight j) *
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) ≤ 1 / 4 := by
    have hpt (j : Fin M.numAgents) : (M.numAgents * M.impact * Prm.riskTolerance j) /
        ((M.numAgents + Prm.concernWeight j) *
          (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) ≤ (1 : ℝ) / 48 := by
      have hδ := figure1Params_four_riskTolerance_le j; have hθj := Prm.concernWeight_nonneg j
      have hδ0 := (Prm.riskTolerance_pos j).le
      simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
        gluedWienerMarket_impact, Nat.cast_ofNat] at *
      have hden_ge : 12 * (12 * (2 / 10) ^ 2 - 4 * (1 / 500)) ≤
          (12 + Prm.concernWeight j) * (12 * (2 / 10) ^ 2 - Prm.riskTolerance j * (1 / 500)) :=
        mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by positivity)
      rw [div_le_iff₀ (by linarith)]; linarith
    refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [M, gluedWienerMarket_numAgents]; norm_num
  have hCond : caraEquilibriumExistsCond M Prm := (caraEquilibriumExistsCond_iff M Prm).mpr
    (lt_of_le_of_lt hsum_le ((by norm_num : (1 : ℝ) / 4 < 1 - 1 / 2).trans_le
      (sub_le_sub_left hθ_le 1))).ne'
  exact ⟨inferInstance, hBound, hCond,
    caraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible M Prm hBound hCond,
    caraOptimalProfile_not_isNashEquilibrium_of_impact_nonneg M Prm
      (by dsimp only [M]; simp only [gluedWienerMarket_impact]; norm_num)⟩

end ConcreteWienerWitnesses

end Papers.arxiv_2303_18161

end

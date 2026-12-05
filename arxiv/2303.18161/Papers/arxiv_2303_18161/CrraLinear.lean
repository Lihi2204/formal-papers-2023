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

public import Papers.arxiv_2303_18161.CrraBestResponse
public import Papers.arxiv_2303_18161.WienerMarket

import Papers.arxiv_2303_18161.StochasticTools

/-!
# CRRA Portfolio Games with Linear Price Impact

Formalizes Theorem 5.1 (`\label{thm:price impact power constant}`), Remark 5.2
(`\label{remark:special_pow}`), and Figure 3 of Section 5 (`\label{sec:power}`) of
`arXiv:2303.18161v2`:
1. **Linear fixed-point system and Theorem 5.1**: proves the fixed-point best-response identity
   (`crraOptimalStrategy_fixedPoint`), Nash equilibrium existence over `IsExpQuadVarAdmissible`
   (`crraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible`), bounded strategies
   (`crraOptimalProfile_isNashEquilibrium_of_bounded`), and unrestricted `IsAdmissibleStrategy`
   when `∀ i, 1 ≤ δ_i ∨ 2 * α < n * σ²` (`crraOptimalProfile_isNashEquilibrium_of_admissible`),
   uniqueness of constant Nash equilibria (`crraOptimalProfile_unique_constant_nash`), and
   non-optimality over unrestricted `IsAdmissibleStrategy` when some investor satisfies
   `δ_i < 1 ∧ n * σ² ≤ 2 * α` (`crraOptimalProfile_not_isNashEquilibrium_of_admissible`).
2. **Remark 5.2 special cases**: proves the unnumbered zero-impact (`α = 0`) display
   (`lines 733–735`, `crraOptimalStrategy_impact_zero`), the unnumbered zero-competition
   (`∀ j, θ_j = 0`) display (`lines 737–739`, `crraOptimalStrategy_concernWeight_zero`), and the
   exact coincidence with the CARA equilibrium
   (`crraOptimalStrategy_eq_caraOptimalStrategy_of_concernWeight_zero`).
3. **Concrete glued-Wiener instantiations**: verifies all hypotheses of Theorem 5.1 on
   `gluedWienerMarket` for Figure 3 (`gluedWiener_crra_nash_figure3`) and exhibits a concrete
   regime separating `IsExpQuadVarAdmissible` from `IsAdmissibleStrategy`
   (`gluedWiener_crra_separation`).

## Main declarations

* `Papers.«arxiv-2303.18161».crraOptimalStrategy_fixedPoint`
* `Papers.«arxiv-2303.18161».crraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible`
* `Papers.«arxiv-2303.18161».crraOptimalProfile_isNashEquilibrium_of_bounded`
* `Papers.«arxiv-2303.18161».crraOptimalProfile_isNashEquilibrium_of_admissible`
* `Papers.«arxiv-2303.18161».crraOptimalProfile_unique_constant_nash`
* `Papers.«arxiv-2303.18161».crraOptimalProfile_not_isNashEquilibrium_of_admissible`
* `Papers.«arxiv-2303.18161».crraOptimalStrategy_impact_zero`
* `Papers.«arxiv-2303.18161».crraOptimalStrategy_concernWeight_zero`
* `Papers.«arxiv-2303.18161».crraOptimalStrategy_eq_caraOptimalStrategy_of_concernWeight_zero`
* `Papers.«arxiv-2303.18161».gluedWiener_crra_nash_figure3`
* `Papers.«arxiv-2303.18161».gluedWiener_crra_separation`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 5
  (`\label{sec:power}`): `\label{thm:price impact power constant}`,
  `\label{remark:special_pow}`, and Figure 3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Theorem 5.1: Constant CRRA Nash Equilibria -/

section EquilibriumCharacterization

private lemma crraOptimalStrategy_sum {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (hDet : crraMatrixDetCond M Prm) :
    let n : ℝ := M.numAgents
    let denom (j : Fin M.numAgents) : ℝ :=
      (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2
    let det := 1 - ∑ j : Fin M.numAgents,
      ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
        n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) / denom j
    let totalFirst := ∑ j : Fin M.numAgents, (n ^ 2 * Prm.riskTolerance j * M.drift) / denom j
    ∑ j : Fin M.numAgents, crraOptimalStrategy M Prm j = det⁻¹ * totalFirst := by
  intro n denom det totalFirst
  have hdet_ne : det ≠ 0 := by
    dsimp only [det, denom, n]
    simpa only [mul_comm M.impact (Prm.riskTolerance _)] using (crraMatrixDetCond_iff M Prm).mp hDet
  calc ∑ j : Fin M.numAgents, crraOptimalStrategy M Prm j
      = ∑ j : Fin M.numAgents, ((n ^ 2 * Prm.riskTolerance j * M.drift) / denom j +
          (((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
            n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) / denom j) *
            (det⁻¹ * totalFirst)) :=
        Finset.sum_congr rfl fun j _ ↦ crraOptimalStrategy_def M Prm j
    _ = totalFirst + (1 - det) * (det⁻¹ * totalFirst) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
        congr 1; dsimp only [det]; ring
    _ = det⁻¹ * totalFirst := by field_simp [hdet_ne]; ring

private lemma crraLinearRow_iff (n σ α δ μ θ S ci : ℝ) (hn : n ≠ 0)
    (hden1 : (n + θ) * (n * σ ^ 2 - δ * α) - n * θ * δ * σ ^ 2 ≠ 0)
    (hden2 : n * σ ^ 2 - 2 * α * δ ≠ 0) :
    ci = (n * δ * μ + (α * δ * (1 - θ / n) - σ ^ 2 * θ * (δ - 1)) * (S - ci)) /
        (n * σ ^ 2 - 2 * α * δ) ↔
      ci = (n ^ 2 * δ * μ) / ((n + θ) * (n * σ ^ 2 - δ * α) - n * θ * δ * σ ^ 2) +
        (((n - θ) * α * δ - n * θ * (δ - 1) * σ ^ 2) /
          ((n + θ) * (n * σ ^ 2 - δ * α) - n * θ * δ * σ ^ 2)) * S := by
  have hR : (n * δ * μ + (α * δ * (1 - θ / n) - σ ^ 2 * θ * (δ - 1)) * (S - ci)) /
      (n * σ ^ 2 - 2 * α * δ) =
      (n ^ 2 * δ * μ + ((n - θ) * α * δ - n * θ * (δ - 1) * σ ^ 2) * (S - ci)) /
        (n * (n * σ ^ 2 - 2 * α * δ)) := by
    field_simp [hn, hden2]
  have hG : (n ^ 2 * δ * μ) / ((n + θ) * (n * σ ^ 2 - δ * α) - n * θ * δ * σ ^ 2) +
      (((n - θ) * α * δ - n * θ * (δ - 1) * σ ^ 2) /
        ((n + θ) * (n * σ ^ 2 - δ * α) - n * θ * δ * σ ^ 2)) * S =
      (n ^ 2 * δ * μ + ((n - θ) * α * δ - n * θ * (δ - 1) * σ ^ 2) * S) /
        ((n + θ) * (n * σ ^ 2 - δ * α) - n * θ * δ * σ ^ 2) := by
    field_simp [hden1]
  rw [hR, eq_div_iff (mul_ne_zero hn hden2), hG, eq_div_iff hden1]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma crraLinearSystem_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (hDenom : crraDenomCond M Prm)
    (hBound : crraImpactBoundCond M Prm) (hDet : crraMatrixDetCond M Prm)
    (c : Fin M.numAgents → ℝ) :
    (∀ i, c i = crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, c j)) ↔
      c = crraOptimalStrategy M Prm := by
  let n : ℝ := M.numAgents
  let denom (j : Fin M.numAgents) : ℝ :=
    (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
      n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2
  let det := 1 - ∑ j : Fin M.numAgents,
    ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
      n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) / denom j
  let totalFirst := ∑ j : Fin M.numAgents, (n ^ 2 * Prm.riskTolerance j * M.drift) / denom j
  have hdet_ne : det ≠ 0 := by
    dsimp only [det, denom, n]
    simpa only [mul_comm M.impact (Prm.riskTolerance _)] using (crraMatrixDetCond_iff M Prm).mp hDet
  have hrow_iff (i : Fin M.numAgents) :
      c i = crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, c j) ↔
        c i = (n ^ 2 * Prm.riskTolerance i * M.drift) / denom i +
          (((n - Prm.concernWeight i) * M.impact * Prm.riskTolerance i -
            n * Prm.concernWeight i * (Prm.riskTolerance i - 1) * M.volatility ^ 2) / denom i) *
            (∑ j : Fin M.numAgents, c j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), crraBestResponseConst_def]
    exact crraLinearRow_iff M.numAgents M.volatility M.impact (Prm.riskTolerance i) M.drift
      (Prm.concernWeight i) (∑ j : Fin M.numAgents, c j) (c i) M.numAgents_coe_ne_zero
      (hDenom i) (by rw [mul_right_comm 2 M.impact (Prm.riskTolerance i)]; exact (hBound i).ne')
  constructor
  · intro hsys
    have hrow := fun i ↦ (hrow_iff i).mp (hsys i)
    have hsum_eq : det * (∑ j : Fin M.numAgents, c j) = totalFirst := by
      have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hrow i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
      have hcoeff : ∑ i : Fin M.numAgents,
          ((n - Prm.concernWeight i) * M.impact * Prm.riskTolerance i -
            n * Prm.concernWeight i * (Prm.riskTolerance i - 1) * M.volatility ^ 2) / denom i =
          1 - det := by dsimp only [det]; ring
      rw [hcoeff] at htot; linarith
    refine funext fun i ↦ ?_
    rw [hrow i, show ∑ j : Fin M.numAgents, c j = det⁻¹ * totalFirst from by
      rw [← hsum_eq, inv_mul_cancel_left₀ hdet_ne], crraOptimalStrategy_def]
  · rintro rfl i
    rw [hrow_iff i, crraOptimalStrategy_sum M Prm hDet, crraOptimalStrategy_def]

/-- Fixed-point best-response identity for `crraOptimalStrategy`. -/
theorem crraOptimalStrategy_fixedPoint {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (hDenom : crraDenomCond M Prm)
    (hBound : crraImpactBoundCond M Prm) (hDet : crraMatrixDetCond M Prm) (i : Fin M.numAgents) :
    let c := crraOptimalStrategy M Prm
    c i = crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, c j) :=
  (crraLinearSystem_iff M Prm hDenom hBound hDet (crraOptimalStrategy M Prm)).mpr rfl i

/-- Constant CRRA Nash equilibrium over `IsExpQuadVarAdmissible`: under positive initial wealth and
the CRRA determinant and impact-bound conditions, `crraOptimalProfile M Prm` is a Nash equilibrium
over `IsExpQuadVarAdmissible M` for all `δ_i > 0`. -/
theorem crraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible {Ω : Type*}
    [MeasurableSpace Ω] (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) (hDenom : crraDenomCond M Prm)
    (hBound : crraImpactBoundCond M Prm) (hDet : crraMatrixDetCond M Prm) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsExpQuadVarAdmissible M π})
      (crraObjective M Prm) (crraOptimalProfile M Prm) := by
  refine ⟨fun _ ↦ isExpQuadVarAdmissible_const M _, fun i σ hσ ↦ ?_⟩
  have hopt_eq : crraOptimalProfile M Prm =
      Function.update (crraOptimalProfile M Prm) i
        (fun _ _ ↦ crraBestResponseConst M Prm i
          (∑ j ∈ Finset.univ.erase i, crraOptimalStrategy M Prm j)) := by
    ext j t ω
    by_cases hij : j = i
    · subst hij
      simpa only [Function.update_self, crraOptimalProfile_apply] using
        crraOptimalStrategy_fixedPoint M Prm hDenom hBound hDet j
    · simp [Function.update_of_ne hij]
  conv_rhs => rw [hopt_eq]
  exact crraBestResponse_optimal_of_expQuadVarAdmissible M Prm hx (fun _ _ ↦ rfl) (hBound i) hσ

/-- Constant CRRA Nash equilibrium over bounded strategies: `crraOptimalProfile` is a Nash
equilibrium over `{π | IsAdmissibleStrategy M π ∧ IsBoundedStrategy M π}` and over
`{π | IsGlobalBoundedStrategy M π}`. -/
theorem crraOptimalProfile_isNashEquilibrium_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) (hDenom : crraDenomCond M Prm)
    (hBound : crraImpactBoundCond M Prm) (hDet : crraMatrixDetCond M Prm) :
    GameTheory.IsNashEquilibriumOn
        (fun _ ↦ {π | IsAdmissibleStrategy M π ∧ IsBoundedStrategy M π})
        (crraObjective M Prm) (crraOptimalProfile M Prm) ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsGlobalBoundedStrategy M π})
        (crraObjective M Prm) (crraOptimalProfile M Prm) :=
  have h := crraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible M Prm hx hDenom hBound hDet
  ⟨⟨fun _ ↦ ⟨isAdmissibleStrategy_const M _, isBoundedStrategy_const M _⟩,
      fun i σ hσ ↦ h.2 i σ (hσ.1.isExpQuadVarAdmissible_of_bounded hσ.2)⟩,
    ⟨fun _ ↦ isGlobalBoundedStrategy_const M _, fun i σ hσ ↦ h.2 i σ hσ.isExpQuadVarAdmissible⟩⟩

/-- Unconditional CRRA Nash equilibrium over `IsAdmissibleStrategy`: when every investor satisfies
`1 ≤ δ_i ∨ 2 * α < n * σ²`, `crraOptimalProfile` is a Nash equilibrium over all
`IsAdmissibleStrategy M` (`LocallyBrownianIntegrable`). -/
theorem crraOptimalProfile_isNashEquilibrium_of_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) (hDenom : crraDenomCond M Prm)
    (hBound : crraImpactBoundCond M Prm) (hDet : crraMatrixDetCond M Prm)
    (hRegime : ∀ i, 1 ≤ Prm.riskTolerance i ∨ 2 * M.impact < M.numAgents * M.volatility ^ 2) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
      (crraObjective M Prm) (crraOptimalProfile M Prm) := by
  refine ⟨fun _ ↦ isAdmissibleStrategy_const M _, fun i σ hσ ↦ ?_⟩
  have hopt_eq : crraOptimalProfile M Prm =
      Function.update (crraOptimalProfile M Prm) i
        (fun _ _ ↦ crraBestResponseConst M Prm i
          (∑ j ∈ Finset.univ.erase i, crraOptimalStrategy M Prm j)) := by
    ext j t ω
    by_cases hij : j = i
    · subst hij
      simpa only [Function.update_self, crraOptimalProfile_apply] using
        crraOptimalStrategy_fixedPoint M Prm hDenom hBound hDet j
    · simp [Function.update_of_ne hij]
  conv_rhs => rw [hopt_eq]
  exact crraBestResponse_optimal_of_admissible M Prm hx (fun _ _ ↦ rfl) (hBound i) (hRegime i) hσ

/-- Uniqueness of constant CRRA Nash equilibria: over any admissible strategy class `adm`
containing all constant strategies, any constant Nash equilibrium `fun j _ _ ↦ c j` equals
`crraOptimalStrategy M Prm`. -/
theorem crraOptimalProfile_unique_constant_nash {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j) (hDenom : crraDenomCond M Prm)
    (hBound : crraImpactBoundCond M Prm) (hDet : crraMatrixDetCond M Prm)
    {adm : Set (ℝ≥0 → Ω → ℝ)} (hadm_const : ∀ a : ℝ, (fun _ _ ↦ a) ∈ adm)
    (c : Fin M.numAgents → ℝ)
    (hNash : GameTheory.IsNashEquilibriumOn (fun _ ↦ adm) (crraObjective M Prm)
      (fun j _ _ ↦ c j)) :
    c = crraOptimalStrategy M Prm := by
  have := M.isProbabilityMeasure
  refine (crraLinearSystem_iff M Prm hDenom hBound hDet c).mp fun i ↦ ?_
  let π : Fin M.numAgents → ℝ≥0 → Ω → ℝ := fun j _ _ ↦ c j
  let cOpt := crraBestResponseConst M Prm i (∑ j ∈ Finset.univ.erase i, c j)
  have hle1 : crraObjective M Prm i (Function.update π i (fun _ _ ↦ cOpt)) ≤
      crraObjective M Prm i (Function.update π i (fun _ _ ↦ c i)) := by
    simpa only [π, Function.update_eq_self] using hNash.2 i (fun _ _ ↦ cOpt) (hadm_const cOpt)
  have hle2 : crraObjective M Prm i (Function.update π i (fun _ _ ↦ c i)) ≤
      crraObjective M Prm i (Function.update π i (fun _ _ ↦ cOpt)) :=
    crraBestResponse_optimal_of_expQuadVarAdmissible M Prm hx (fun _ _ ↦ rfl) (hBound i)
      (isExpQuadVarAdmissible_const M (c i))
  have hae := crraBestResponse_unique_of_expQuadVarAdmissible M Prm hx (fun _ _ ↦ rfl) (hBound i)
    (isExpQuadVarAdmissible_const M (c i)) (le_antisymm hle2 hle1)
  have hmeas_ne : nnvolume.restrict (Set.Ioc 0 M.horizon) ≠ 0 := by
    intro h0
    have hval := congrArg (fun μ : Measure ℝ≥0 ↦ μ Set.univ) h0
    simp only [Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, FunLike.coe_zero,
      Pi.zero_apply] at hval
    have hpos : (0 : ℝ≥0∞) < M.horizon := ENNReal.coe_pos.mpr M.horizon_pos
    rw [hval] at hpos; exact (lt_irrefl _) hpos
  have : NeZero (nnvolume.restrict (Set.Ioc 0 M.horizon)) := ⟨hmeas_ne⟩
  obtain ⟨_, hs⟩ := hae.exists
  obtain ⟨_, heq⟩ := hs.exists
  exact heq

/-- Doubling-strategy counterexample over unrestricted `IsAdmissibleStrategy`: whenever some
investor satisfies `δ_i < 1` and `n * σ² ≤ 2 * α`, `crraOptimalProfile` fails to be a Nash
equilibrium over `{π | IsAdmissibleStrategy M π}`. -/
theorem crraOptimalProfile_not_isNashEquilibrium_of_admissible {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hx : ∀ j, 0 < M.initCapital j)
    (hBad : ∃ i, Prm.riskTolerance i < 1 ∧ M.numAgents * M.volatility ^ 2 ≤ 2 * M.impact) :
    ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
      (crraObjective M Prm) (crraOptimalProfile M Prm) := by
  obtain ⟨i, hδ, hImpact⟩ := hBad
  intro hNash
  obtain ⟨π_i, hπ_adm, hlt⟩ := crraBestResponse_not_optimal_of_admissible M Prm hx
    (other := crraOptimalProfile M Prm) (cOther := crraOptimalStrategy M Prm)
    (fun _ _ ↦ rfl) hδ hImpact (crraOptimalStrategy M Prm i)
  have hle := hNash.2 i π_i hπ_adm
  rw [show Function.update (crraOptimalProfile M Prm) i (fun _ _ ↦ crraOptimalStrategy M Prm i) =
      crraOptimalProfile M Prm by
    ext j t ω; by_cases hij : j = i <;> simp [hij]] at hlt
  exact not_lt_of_ge hle hlt

end EquilibriumCharacterization

/-! ### 2. Remark 5.2: Special Cases (`α = 0` and `∀ j, θ_j = 0`) -/

section RemarkSpecialCases

/-- Zero price-impact specialization (`α = 0`) of `crraOptimalStrategy M Prm i`. -/
theorem crraOptimalStrategy_impact_zero {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) (hα : M.impact = 0)
    (i : Fin M.numAgents) :
    crraOptimalStrategy M Prm i =
      ((M.numAgents * Prm.riskTolerance i) /
          (M.numAgents + Prm.concernWeight i * (1 - Prm.riskTolerance i)) +
        (Prm.concernWeight i * (1 - Prm.riskTolerance i) /
            (M.numAgents + Prm.concernWeight i * (1 - Prm.riskTolerance i))) *
          ((∑ j : Fin M.numAgents, (M.numAgents * Prm.riskTolerance j) /
              (M.numAgents + Prm.concernWeight j * (1 - Prm.riskTolerance j))) /
            (1 - ∑ j : Fin M.numAgents, Prm.concernWeight j * (1 - Prm.riskTolerance j) /
              (M.numAgents + Prm.concernWeight j * (1 - Prm.riskTolerance j))))) *
        (M.drift / M.volatility ^ 2) := by
  have hnσ : (M.numAgents : ℝ) * M.volatility ^ 2 ≠ 0 :=
    mul_ne_zero M.numAgents_coe_ne_zero (pow_ne_zero 2 M.volatility_ne_zero)
  have hσ2 : M.volatility ^ 2 ≠ 0 := pow_ne_zero 2 M.volatility_ne_zero
  let n : ℝ := M.numAgents
  have hden_eq (j : Fin M.numAgents) :
      (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2 =
        (n * M.volatility ^ 2) * (n + Prm.concernWeight j * (1 - Prm.riskTolerance j)) := by
    rw [hα, mul_zero, sub_zero]; ring
  have hden_eq' (j : Fin M.numAgents) :
      (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2 =
        (n * M.volatility ^ 2) * (n + Prm.concernWeight j * (1 - Prm.riskTolerance j)) := by
    rw [hα, zero_mul, sub_zero]; ring
  have hcoeff_eq (j : Fin M.numAgents) :
      ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
        n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
          ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) -
            n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        Prm.concernWeight j * (1 - Prm.riskTolerance j) /
          (n + Prm.concernWeight j * (1 - Prm.riskTolerance j)) := by
    rw [hden_eq', hα, mul_zero, zero_mul, zero_sub,
      show -(n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) =
        (n * M.volatility ^ 2) * (Prm.concernWeight j * (1 - Prm.riskTolerance j)) by ring]
    exact mul_div_mul_left _ _ hnσ
  have hfirst_eq (j : Fin M.numAgents) :
      (n ^ 2 * Prm.riskTolerance j * M.drift) /
          ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
            n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        ((n * Prm.riskTolerance j) / (n + Prm.concernWeight j * (1 - Prm.riskTolerance j))) *
          (M.drift / M.volatility ^ 2) := by
    have hσ := M.volatility_ne_zero
    rw [hden_eq, show n ^ 2 * Prm.riskTolerance j * M.drift =
      (n * M.volatility ^ 2) * ((n * Prm.riskTolerance j) * (M.drift / M.volatility ^ 2)) by
      field_simp [hσ], mul_div_mul_left _ _ hnσ, mul_div_right_comm]
  rw [crraOptimalStrategy_def]; dsimp only
  have h1 : (1 - ∑ j : Fin M.numAgents,
      ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
        n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2)) =
      1 - ∑ j : Fin M.numAgents, Prm.concernWeight j * (1 - Prm.riskTolerance j) /
        (n + Prm.concernWeight j * (1 - Prm.riskTolerance j)) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm (Prm.riskTolerance j) M.impact]; exact hcoeff_eq j
  have h2 : (∑ j : Fin M.numAgents, (n ^ 2 * Prm.riskTolerance j * M.drift) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2)) =
      (∑ j : Fin M.numAgents, (n * Prm.riskTolerance j) /
        (n + Prm.concernWeight j * (1 - Prm.riskTolerance j))) * (M.drift / M.volatility ^ 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ hfirst_eq j
  rw [hfirst_eq i, show ((n - Prm.concernWeight i) * M.impact * Prm.riskTolerance i -
      n * Prm.concernWeight i * (Prm.riskTolerance i - 1) * M.volatility ^ 2) /
      ((n + Prm.concernWeight i) * (n * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) -
        n * Prm.concernWeight i * Prm.riskTolerance i * M.volatility ^ 2) =
      Prm.concernWeight i * (1 - Prm.riskTolerance i) /
        (n + Prm.concernWeight i * (1 - Prm.riskTolerance i)) from by
      rw [mul_comm (Prm.riskTolerance i) M.impact]; exact hcoeff_eq i,
    h1, h2]
  ring

/-- Zero competition-concern specialization (`∀ j, θ_j = 0`) of `crraOptimalStrategy M Prm i`. -/
theorem crraOptimalStrategy_concernWeight_zero {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hθ : ∀ j, Prm.concernWeight j = 0) (i : Fin M.numAgents) :
    crraOptimalStrategy M Prm i =
      (M.numAgents * Prm.riskTolerance i * M.drift) /
          (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) +
        ((M.impact * Prm.riskTolerance i) /
            (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact)) *
          ((∑ j : Fin M.numAgents, (M.numAgents * Prm.riskTolerance j * M.drift) /
              (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j)) /
            (1 - ∑ j : Fin M.numAgents, (M.impact * Prm.riskTolerance j) /
              (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j))) := by
  have hn := M.numAgents_coe_ne_zero
  let n : ℝ := M.numAgents
  have hden (j : Fin M.numAgents) :
      (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2 =
        n * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) := by
    rw [hθ j, add_zero, mul_zero, zero_mul, zero_mul, sub_zero]
  have h1 (j : Fin M.numAgents) :
      ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
        n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
          ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
            n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        (M.impact * Prm.riskTolerance j) /
          (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) := by
    rw [hden j, hθ j, sub_zero, mul_zero, zero_mul, zero_mul, sub_zero, mul_assoc n,
      mul_div_mul_left _ _ hn]
  have h2 (j : Fin M.numAgents) :
      (n ^ 2 * Prm.riskTolerance j * M.drift) /
          ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
            n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        (n * Prm.riskTolerance j * M.drift) /
          (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) := by
    rw [hden j, show n ^ 2 * Prm.riskTolerance j * M.drift =
      n * (n * Prm.riskTolerance j * M.drift) by ring, mul_div_mul_left _ _ hn]
  rw [crraOptimalStrategy_def]; dsimp only
  rw [h2 i, h1 i]
  have hsum1 : (1 - ∑ j : Fin M.numAgents,
      ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
        n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2)) =
      1 - ∑ j : Fin M.numAgents, (M.impact * Prm.riskTolerance j) /
        (n * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      simpa only [mul_comm (Prm.riskTolerance j) M.impact] using h1 j
  have hsum2 : (∑ j : Fin M.numAgents, (n ^ 2 * Prm.riskTolerance j * M.drift) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
        n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2)) =
      ∑ j : Fin M.numAgents, (n * Prm.riskTolerance j * M.drift) /
        (n * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm M.impact (Prm.riskTolerance j)]; exact h2 j
  rw [hsum1, hsum2, div_eq_inv_mul]; dsimp only [n]; ring

/-- Equivalence with the CARA equilibrium when `∀ j, θ_j = 0`: without relative performance
concerns, the CRRA optimal invested fraction equals the CARA optimal invested dollar amount
`caraOptimalStrategy`. -/
theorem crraOptimalStrategy_eq_caraOptimalStrategy_of_concernWeight_zero {Ω : Type*}
    [MeasurableSpace Ω] (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (hθ : ∀ j, Prm.concernWeight j = 0) (i : Fin M.numAgents) :
    crraOptimalStrategy M Prm i = caraOptimalStrategy M Prm i := by
  have hn := M.numAgents_coe_ne_zero
  have hθhat : caraHatTheta Prm = 0 :=
    (caraHatTheta_def Prm).trans (Finset.sum_eq_zero fun j _ ↦ by simp [hθ j])
  rw [crraOptimalStrategy_concernWeight_zero M Prm hθ i, caraOptimalStrategy_def, hθhat]
  dsimp only
  have hden : (1 - 0 - ∑ j : Fin M.numAgents, ((M.numAgents : ℝ) * M.impact * Prm.riskTolerance j) /
      ((M.numAgents + Prm.concernWeight j) *
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))) =
      1 - ∑ j : Fin M.numAgents, (M.impact * Prm.riskTolerance j) /
        (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) := by
    rw [sub_zero]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hθ j, add_zero, mul_assoc (M.numAgents : ℝ), mul_div_mul_left _ _ hn,
        mul_comm M.impact (Prm.riskTolerance j)]
  have hnum : (∑ j : Fin M.numAgents, ((M.numAgents : ℝ) / (M.numAgents + Prm.concernWeight j)) *
      ((M.numAgents * Prm.riskTolerance j) /
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) * M.drift) =
      ∑ j : Fin M.numAgents, (M.numAgents * Prm.riskTolerance j * M.drift) /
        (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hθ j, add_zero, div_self hn, one_mul, mul_comm M.impact (Prm.riskTolerance j)]; ring
  rw [hden, hnum, hθ i, add_zero, div_self hn, one_mul, zero_div, zero_add,
    show ((M.numAgents : ℝ) * M.impact * Prm.riskTolerance i) /
      (M.numAgents * (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact)) =
      (M.impact * Prm.riskTolerance i) /
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) by
      rw [mul_assoc (M.numAgents : ℝ), mul_div_mul_left _ _ hn]]

end RemarkSpecialCases

/-! ### 3. Concrete Non-Degenerate Glued-Wiener Instantiations -/

section ConcreteWienerWitnesses

private lemma figure1Params_four_riskTolerance_le (j : Fin 12) :
    (figure1Params 4 (by norm_num)).riskTolerance j ≤ 4 := by
  fin_cases j <;> simp only [figure1Params_riskTolerance] <;> norm_num

/-- **Concrete CRRA Nash equilibrium on canonical glued Wiener space**: for `n = 12`, `T = 1`,
`μ = 0.03`, `σ = 0.2`, `α = 0.01`, and `figure1Params 4`, the CRRA denominator, impact-bound,
and determinant conditions together with `2 * α < n * σ²` hold, so `crraOptimalProfile` is a
genuine Nash equilibrium over all `IsAdmissibleStrategy M` on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`. -/
theorem gluedWiener_crra_nash_figure3 :
    let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 100)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm := figure1Params 4 (by norm_num)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      crraDenomCond M Prm ∧ crraImpactBoundCond M Prm ∧ crraMatrixDetCond M Prm ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
        (crraObjective M Prm) (crraOptimalProfile M Prm) := by
  let M := gluedWienerMarket 12 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 100)
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm := figure1Params 4 (by norm_num)
  have hBound : crraImpactBoundCond M Prm := (crraImpactBoundCond_iff M Prm).mpr fun j ↦ by
    have hδ := figure1Params_four_riskTolerance_le j
    simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
      gluedWienerMarket_impact, Nat.cast_ofNat]; nlinarith
  have hDen_ge (j : Fin 12) : 4 ≤ ((12 : ℝ) + Prm.concernWeight j) *
      (12 * (2 / 10 : ℝ) ^ 2 - Prm.riskTolerance j * (1 / 100)) -
      12 * Prm.concernWeight j * Prm.riskTolerance j * (2 / 10) ^ 2 := by
    have hθ0 := Prm.concernWeight_nonneg j; have hθ1 := Prm.concernWeight_le_one j
    by_cases hj : (j : ℕ) = 0
    · simp only [Prm, figure1Params_riskTolerance, figure1Params_concernWeight, hj, ↓reduceIte]
      norm_num
    · have hj_le : (j : ℕ) ≤ 11 := Nat.lt_succ_iff.mp j.isLt
      have hδ1 : Prm.riskTolerance j ≤ 27 / 10 := by
        simp only [Prm, figure1Params_riskTolerance, hj, ↓reduceIte]
        have : ((j : ℕ) : ℝ) ≤ 11 := by exact_mod_cast hj_le
        linarith
      have hδ0 := (Prm.riskTolerance_pos j).le
      have h_ineq : 12 * (48 / 100 - 27 / 1000) - 12 * 1 * (27 / 10) * (4 / 100) ≤
          (12 + Prm.concernWeight j) *
            (12 * (2 / 10 : ℝ) ^ 2 - Prm.riskTolerance j * (1 / 100)) -
          12 * Prm.concernWeight j * Prm.riskTolerance j * (2 / 10) ^ 2 := by nlinarith
      linarith
  have hDenom : crraDenomCond M Prm := (crraDenomCond_iff M Prm).mpr fun j ↦ by
    have h := hDen_ge j
    simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
      gluedWienerMarket_impact, Nat.cast_ofNat]; linarith
  have hNum_le (j : Fin 12) : ((12 : ℝ) - Prm.concernWeight j) * (1 / 100) * Prm.riskTolerance j -
      12 * Prm.concernWeight j * (Prm.riskTolerance j - 1) * (2 / 10) ^ 2 ≤ 33 / 100 := by
    fin_cases j <;> simp only [Prm, figure1Params_riskTolerance, figure1Params_concernWeight] <;>
      norm_num
  have hDet : crraMatrixDetCond M Prm := (crraMatrixDetCond_iff M Prm).mpr (by
    have hsum : ∑ j : Fin M.numAgents,
        ((M.numAgents - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
          M.numAgents * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
        ((M.numAgents + Prm.concernWeight j) *
            (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) -
          M.numAgents * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) ≤
        99 / 100 := by
      calc _ ≤ ∑ _j : Fin M.numAgents, ((33 : ℝ) / 400) := Finset.sum_le_sum fun j _ ↦ by
            have hd := hDen_ge j; have hn := hNum_le j
            simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
              gluedWienerMarket_impact, Nat.cast_ofNat, mul_comm (1 / 100 : ℝ)]
            rw [div_le_iff₀ (by linarith)]; linarith
        _ = 99 / 100 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [M, gluedWienerMarket_numAgents]; norm_num
    linarith)
  have hReg : ∀ i, 1 ≤ Prm.riskTolerance i ∨ 2 * M.impact < M.numAgents * M.volatility ^ 2 :=
    fun _ ↦ Or.inr (by
      simp only [M, gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
        gluedWienerMarket_impact, Nat.cast_ofNat]; norm_num)
  exact ⟨inferInstance, hDenom, hBound, hDet,
    crraOptimalProfile_isNashEquilibrium_of_admissible M Prm (fun _ ↦ zero_lt_one)
      hDenom hBound hDet hReg⟩

/-- **Concrete CRRA admissibility-separation witness on canonical glued Wiener space**:
for `n = 2`, `T = 1`, `μ = 0.03`, `σ = 0.2`, `α = 0.05`, `δ_j = 1/2`, `θ_j = 1/2`, conditions
(a)–(c) hold so `crraOptimalProfile` is a Nash equilibrium over `IsExpQuadVarAdmissible M`, while
`2 * α = 0.1 > 0.08 = n * σ²` triggers a Girsanov doubling deviation violating Nash equilibrium
over unrestricted `IsAdmissibleStrategy M`. -/
theorem gluedWiener_crra_separation :
    let M := gluedWienerMarket 2 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 20)
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm : RelativeInvestorParams 2 :=
      { riskTolerance := fun _ ↦ 1 / 2, riskTolerance_pos := fun _ ↦ by norm_num
        concernWeight := fun _ ↦ 1 / 2, concernWeight_nonneg := fun _ ↦ by norm_num
        concernWeight_le_one := fun _ ↦ by norm_num }
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      crraDenomCond M Prm ∧ crraImpactBoundCond M Prm ∧ crraMatrixDetCond M Prm ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsExpQuadVarAdmissible M π})
        (crraObjective M Prm) (crraOptimalProfile M Prm) ∧
      ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
        (crraObjective M Prm) (crraOptimalProfile M Prm) := by
  let M := gluedWienerMarket 2 (by norm_num) 1 zero_lt_one (3 / 100) (2 / 10) (1 / 20)
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm : RelativeInvestorParams 2 :=
    { riskTolerance := fun _ ↦ 1 / 2, riskTolerance_pos := fun _ ↦ by norm_num
      concernWeight := fun _ ↦ 1 / 2, concernWeight_nonneg := fun _ ↦ by norm_num
      concernWeight_le_one := fun _ ↦ by norm_num }
  have hDenom : crraDenomCond M Prm := (crraDenomCond_iff M Prm).mpr fun j ↦ by
    dsimp only [M, Prm]; simp [gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
      gluedWienerMarket_impact]; norm_num
  have hBound : crraImpactBoundCond M Prm := (crraImpactBoundCond_iff M Prm).mpr fun j ↦ by
    dsimp only [M, Prm]; simp [gluedWienerMarket_numAgents, gluedWienerMarket_volatility,
      gluedWienerMarket_impact]; norm_num
  have hDet : crraMatrixDetCond M Prm := (crraMatrixDetCond_iff M Prm).mpr (by
    have hsum : ∑ j : Fin M.numAgents,
        ((M.numAgents - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
          M.numAgents * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
        ((M.numAgents + Prm.concernWeight j) *
            (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) -
          M.numAgents * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) =
        (46 : ℝ) / 47 := by
      calc _ = ∑ _j : Fin M.numAgents, ((23 : ℝ) / 47) := Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [M, Prm]; simp [gluedWienerMarket_numAgents,
              gluedWienerMarket_volatility, gluedWienerMarket_impact]; norm_num
        _ = (46 : ℝ) / 47 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [M, gluedWienerMarket_numAgents]; norm_num
    linarith)
  exact ⟨inferInstance, hDenom, hBound, hDet,
    crraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible M Prm (fun _ ↦ zero_lt_one)
      hDenom hBound hDet,
    crraOptimalProfile_not_isNashEquilibrium_of_admissible M Prm (fun _ ↦ zero_lt_one)
      ⟨⟨0, M.numAgents_pos⟩, by dsimp only [M, Prm]; simp [gluedWienerMarket_numAgents,
        gluedWienerMarket_volatility, gluedWienerMarket_impact]; norm_num⟩⟩

end ConcreteWienerWitnesses

end Papers.arxiv_2303_18161

end

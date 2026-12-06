module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_12644.BayesianOpt
public import Papers.arxiv_2306_12644.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_12644.BilevelKKT
import Papers.arxiv_2306_12644.RiskChance

/-!
# Formalization Notes Counterexamples and Sharp Repairs for `arXiv:2306.12644`

Formal Lean 4 counterexamples on genuine well-posed `MarketSpec` instances (`IsWellPosedMarket`)
and canonical game-theoretic and statistical spaces, paired with the sharp repaired theorems
established in `RiskChance`, `BilevelKKT`, and `BayesianOpt` under standard Lean axioms.

## Main declarations

- **Erratum 1 (`convex_constraint_4`)**: `erratum1_cvar_as_written_counterexample`,
  `erratum1_cvar_repaired_sound`.
- **Erratum 2 (Bonferroni `0..N_MG` sum and marginal vs joint DRCC)**:
  `erratum2_zero_indexed_bonferroni_exceeds`, `erratum2_marginal_drcc_not_joint_counterexample`,
  `erratum2_bonferroni_repaired`.
- **Erratum 3 (`objective2` and `lower_0`–`lower_4`)**:
  `erratum3_dro_as_written_counterexample`, `erratum3_dro_nonzero_samples_erasure`,
  `erratum3_objective2_missing_sum`, `erratum3_linear_dro_repaired`.
- **Erratum 4 (`(M3)` KKT, `bigm`, and `objective3`)**:
  `erratum4_kkt_as_written_fails_at_opt`, `erratum4_kkt_as_written_holds_at_subopt`,
  `erratum4_kkt_repaired_exact`, `erratum4_bigM_as_written_counterexample`,
  `erratum4_bigM_exact_repaired`, `erratum4_mpec_objective_as_written_counterexample`,
  `erratum4_mpec_objective_nT2_dro_replication`.
- **Erratum 5 (`empirical_violation` and `out_of_sample`)**: `empiricalViolationAsWritten`,
  `empiricalViolationAsWritten_def`, `empiricalViolationAsWritten_apply`,
  `erratum5_empirical_violation_gt_one_general`, `erratum5_empirical_violation_gt_one_150`,
  `expectedImprovementAsWritten`, `expectedImprovementAsWritten_def`,
  `expectedImprovementAsWritten_eq`, `expectedImprovementAsWritten_lt_boExpectedImprovement`,
  `erratum5_expected_improvement_at_incumbent`.
- **Erratum 6 (Appendix A variational inequality and integrability potential)**:
  `appendixAJacobian`, `appendixAJacobian_def`, `appendixAJacobian_apply`,
  `appendixAGameMap`, `appendixAGameMap_def`, `appendixAGameMap_apply`,
  `appendixAPotential`, `appendixAPotential_def`, `appendixAPotential_apply`,
  `appendixASymBox`, `appendixASymBox_def`, `mem_appendixASymBox_iff`,
  `appendixABox`, `appendixABox_def`, `mem_appendixABox_iff`,
  `erratum6_jacobian_symm_not_posSemidef`,
  `erratum6_gameMap_not_monotone_and_potential_nonconvex`,
  `erratum6_vi_nonuniqueness_on_compact_convex_box`,
  `erratum6_line_integral_zero_one`, `erratum6_line_integral_one_zero_neg`,
  `erratum6_line_integral_linear_factor_error`,
  `erratum6_appendix_potential_discrepancy`.

## Source correspondence

Counterexamples and repairs correspond to the compiled source
`root.tex`:
- Section III-B (`convex_constraint_4`, `range`, Remark 1, `DRJCC`, `DRCC`).
- Section III-C (`objective2`, `lower_0`–`lower_4`).
- Section III-D (`ps`, `pex`, `csc7`, `csc8`, `bigm`, `objective3`).
- Section IV-B and IV-C (`empirical_violation`, `out_of_sample`).
- Section VIII / Appendix A (`upper`–`objective3`, eqs. `(47)–(51)`).
-/

public section

namespace Papers.arxiv_2306_12644

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

/-! ### Shared well-posed market instances for counterexamples -/

section MarketWitnesses

private noncomputable abbrev mkTable1Market (nMG nT nS : ℕ) (nu : ℝ)
    (samples : Fin nS → PiLp 1 (fun _ : Fin nT ↦ ℝ)) : MarketSpec where
  nB := 2
  nLN := 1
  nK := 1
  nJ := 1
  nMG := nMG
  nT := nT
  nS := nS
  Bbus := 1
  Bline := Matrix.of fun _ _ ↦ 1
  Cg := Matrix.of fun _ _ ↦ 1
  Cl := Matrix.of fun _ _ ↦ 1
  Cmg := Matrix.of fun _ _ ↦ 1
  mgCostquad := fun _ ↦ 1
  mgCostRes := fun _ ↦ 5
  genCostQuad := fun _ ↦ 1
  genCostRes := fun _ ↦ 15
  voll := fun _ ↦ 1
  genCap := fun _ _ ↦ 10
  netLoad := fun _ _ ↦ 2
  mgNetLoad := fun _ _ ↦ 2
  resReq := fun _ ↦ 1
  lineLimit := fun _ ↦ 200
  psMin := 0
  psMax := 3
  gamma := 0.5
  rFupMax := 1.5
  dt := 0.5
  nu := nu
  epsJot := 0.2
  samples := samples

private lemma mkTable1Market_wellPosed {nMG nT nS : ℕ} (hMG : 0 < nMG) (hT : 0 < nT)
    (hS : 0 < nS) {nu : ℝ} (hnu : 0 ≤ nu)
    (samples : Fin nS → PiLp 1 (fun _ : Fin nT ↦ ℝ)) :
    IsWellPosedMarket (mkTable1Market nMG nT nS nu samples) := by
  rw [isWellPosedMarket_iff]
  refine ⟨by norm_num, hMG, hT, hS, by norm_num, hnu, ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, isUnit_one⟩

private noncomputable abbrev table1Market : MarketSpec :=
  mkTable1Market 1 1 1 0.035 (fun _ ↦ WithLp.toLp 1 (fun _ ↦ 0))

private noncomputable abbrev table1PosSampleMarket : MarketSpec :=
  mkTable1Market 1 1 1 0.035 (fun _ ↦ WithLp.toLp 1 (fun _ ↦ 2))

private noncomputable abbrev bonferroniMarket : MarketSpec :=
  mkTable1Market 2 2 5 0 fun s ↦
    if s.1 = 0 then WithLp.toLp 1 ![4, 0]
    else if s.1 = 1 then WithLp.toLp 1 ![0, 4]
    else WithLp.toLp 1 ![0, 0]

private noncomputable abbrev twoStepMarket : MarketSpec :=
  mkTable1Market 1 2 1 0.035 (fun _ ↦ WithLp.toLp 1 (fun _ ↦ 0))

private lemma table1Market_wellPosed : IsWellPosedMarket table1Market :=
  mkTable1Market_wellPosed (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

private lemma table1PosSampleMarket_wellPosed : IsWellPosedMarket table1PosSampleMarket :=
  mkTable1Market_wellPosed (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

private lemma bonferroniMarket_wellPosed : IsWellPosedMarket bonferroniMarket :=
  mkTable1Market_wellPosed (by norm_num) (by norm_num) (by norm_num) le_rfl _

private lemma twoStepMarket_wellPosed : IsWellPosedMarket twoStepMarket :=
  mkTable1Market_wellPosed (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

end MarketWitnesses

/-! ### Erratum 1: Sample-norm CVaR constraint vs dual-norm DRCC compliance -/

section Erratum1

private lemma empMeasure_table1Market_eq_dirac_zero :
    (TauCeti.Probability.empiricalFiniteMeasure table1Market.samples :
        Measure (PiLp 1 (fun _ : Fin table1Market.nT ↦ ℝ))) =
      Measure.dirac (WithLp.toLp 1 (fun _ : Fin table1Market.nT ↦ (0 : ℝ))) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
    Fin.sum_univ_one]
  simp

/-- **Erratum 1 counterexample (`convex_constraint_4`)**: on a well-posed `MarketSpec` matching the
source's numerical parameters (`nu = 0.035`, `dt = 0.5`, `rFupMax = 1.5`, `epsJot = 0.2`) with zero
historical samples, an ISO-feasible schedule `(x, c)` satisfies `IsCVaRAsWritten` while failing
`IsDRCCCompliant`, `IsDRJCCCompliant`, and satisfiability of `IsCVaRRepaired`. -/
theorem erratum1_cvar_as_written_counterexample :
    ∃ (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) (epsInd : Fin M.nMG → ℝ)
      (c : CVaRAux M.nMG M.nS),
      IsWellPosedMarket M ∧
      M.nu = 0.035 ∧ M.dt = 0.5 ∧ M.rFupMax = 1.5 ∧ M.epsJot = 0.2 ∧
      (∀ i, epsInd i ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsISODeterministicFeasible M x ∧
      IsCVaRAsWritten M x.Rup epsInd c ∧
      ¬ (∀ i, IsDRCCCompliant M i (x.Rup i) (epsInd i)) ∧
      ¬ IsDRJCCCompliant M x.Rup ∧
      ¬ (∃ c' : CVaRAux M.nMG M.nS, IsCVaRRepaired M x.Rup epsInd c') := by
  let x : ISODecision table1Market.nK table1Market.nMG table1Market.nT :=
    ⟨fun _ _ ↦ 2, fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 100, fun _ ↦ 0, fun _ _ ↦ 0⟩
  let epsInd : Fin table1Market.nMG → ℝ := fun _ ↦ 0.2
  let c : CVaRAux table1Market.nMG table1Market.nS :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩
  have heps : ∀ i, epsInd i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hDet : IsISODeterministicFeasible table1Market x := by
    rw [isISODeterministicFeasible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t k ↦ ?_, ⟨fun t k ↦ ?_, fun t k ↦ ?_⟩, fun t l ↦ ?_⟩
    · simp [x]
    · simp [x]
    · simp [x]; norm_num
    · simp [x]
    · simp [x]
    · simp [lineFlow_def, mgInjection_def, Matrix.mulVec, dotProduct, x]
      norm_num
  have hWritten : IsCVaRAsWritten table1Market x.Rup epsInd c := by
    rw [isCVaRAsWritten_def]
    intro i
    have hnorm0 :
        ‖WithLp.toLp 2 (fun s : Fin table1Market.nS ↦
          table1Market.dt * ∑ t : Fin table1Market.nT, table1Market.samples s t * x.Rup i t)‖ =
          0 := by
      have hvec :
          WithLp.toLp 2 (fun s : Fin table1Market.nS ↦
            table1Market.dt * ∑ t : Fin table1Market.nT, table1Market.samples s t * x.Rup i t) =
            0 := by
        ext s; simp
      rw [hvec, norm_zero]
    refine ⟨by simp [c], fun s ↦ ?_, fun s ↦ by simp [c], ?_⟩
    · simp [c]; norm_num
    · rw [hnorm0]
  let ζ₀ : PiLp 1 (fun _ : Fin table1Market.nT ↦ ℝ) :=
    WithLp.toLp 1 (fun _ : Fin table1Market.nT ↦ (0.035 : ℝ))
  let P : Measure (PiLp 1 (fun _ : Fin table1Market.nT ↦ ℝ)) := Measure.dirac ζ₀
  have hP_mem : P ∈ ambiguitySet table1Market := by
    rw [mem_ambiguitySet_iff, ChanceConstrained.mem_empiricalWassersteinBall_iff]
    refine ⟨inferInstance, by simp, ?_⟩
    rw [empMeasure_table1Market_eq_dirac_zero]
    change TauCeti.wassersteinEDist 1 (Measure.dirac ζ₀)
        (Measure.dirac (WithLp.toLp 1 (fun _ : Fin table1Market.nT ↦ (0 : ℝ)))) ≤
      ENNReal.ofReal table1Market.nu
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_eq_norm]
    have hnorm : ‖ζ₀ - WithLp.toLp 1 (fun _ : Fin table1Market.nT ↦ (0 : ℝ))‖ = 0.035 := by
      rw [PiLp.norm_eq_of_L1]
      simp [ζ₀]
      norm_num
    rw [hnorm]
  have hUnder : table1Market.rFupMax < underDeliveredReserve table1Market (x.Rup 0) ζ₀ := by
    simp [underDeliveredReserve_apply, ζ₀, x]
    norm_num
  have hNoDRCC : ¬ (∀ i, IsDRCCCompliant table1Market i (x.Rup i) (epsInd i)) := by
    intro hAll
    have h0 := (isDRCCCompliant_iff table1Market 0 (x.Rup 0) (epsInd 0)).mp (hAll 0) P hP_mem
    have hMeas0 : MeasurableSet {ζ | underDeliveredReserve table1Market (x.Rup 0) ζ ≤
        table1Market.rFupMax} :=
      measurableSet_le (continuous_finsetSum _ fun t _ ↦
        (continuous_const.mul (PiLp.continuous_apply 1 _ t)).mul continuous_const).measurable
        measurable_const
    have hP0 : P.real {ζ | underDeliveredReserve table1Market (x.Rup 0) ζ ≤
        table1Market.rFupMax} = 0 := by
      dsimp only [P]
      rw [Measure.real, Measure.dirac_apply' _ hMeas0,
        Set.indicator_of_notMem (not_le.mpr hUnder)]
      simp
    rw [hP0] at h0
    norm_num [epsInd] at h0
  have hNoDRJCC : ¬ IsDRJCCCompliant table1Market x.Rup := fun hJ ↦
    hNoDRCC (isDRCCCompliant_of_isDRJCCCompliant hJ)
  have hNoRepaired : ¬ (∃ c' : CVaRAux table1Market.nMG table1Market.nS,
      IsCVaRRepaired table1Market x.Rup epsInd c') := by
    rintro ⟨c', hc'⟩
    exact hNoDRCC (isDRCCCompliant_of_isCVaRRepaired (by norm_num) (by norm_num) heps hc')
  refine ⟨table1Market, x, epsInd, c, table1Market_wellPosed, rfl, rfl, rfl, rfl,
    heps, hDet, hWritten, hNoDRCC, hNoDRJCC, hNoRepaired⟩

/-- **Erratum 1 sharp repair**: `IsCVaRRepaired` using the conjugate `ℓ∞` dual norm
`‖WithLp.toLp ⊤ (fun t ↦ M.dt * Rup i t)‖ ≤ c.lU i` restores individual DRCC compliance for every
microgrid and (under Bonferroni summation) joint DRJCC compliance. -/
theorem erratum1_cvar_repaired_sound {M : MarketSpec} (hM : IsWellPosedMarket M)
    {Rup : Fin M.nMG → Fin M.nT → ℝ} {epsInd : Fin M.nMG → ℝ} {c : CVaRAux M.nMG M.nS}
    (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin M.nMG, epsInd i ≤ M.epsJot)
    (hc : IsCVaRRepaired M Rup epsInd c) :
    (∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) (epsInd i)) ∧ IsDRJCCCompliant M Rup := by
  rcases (isWellPosedMarket_iff M).mp hM with ⟨_, _, _, hS, _, hnu, _⟩
  exact ⟨isDRCCCompliant_of_isCVaRRepaired hS hnu heps hc,
    isDRJCCCompliant_of_isCVaRRepaired_bonferroni hS hnu heps hsum hc⟩

end Erratum1

/-! ### Erratum 2: Off-by-one Bonferroni indexing and marginal vs joint DRCC -/

section Erratum2

/-- **Erratum 2a (Remark 1 index-0 off-by-one)**: the 0-indexed `(nMG + 1)`-term sum of the uniform
risk budget `epsJot / nMG` equals `((nMG : ℝ) + 1) / nMG * epsJot` and strictly exceeds `epsJot`
whenever `0 < nMG` and `0 < epsJot`, whereas the `nMG`-term sum equals `epsJot`. -/
theorem erratum2_zero_indexed_bonferroni_exceeds {nMG : ℕ} (hMG : 0 < nMG) {epsJot : ℝ}
    (heps : 0 < epsJot) :
    epsJot < ∑ _i : Fin (nMG + 1), epsJot / (nMG : ℝ) ∧
      ∑ _i : Fin nMG, epsJot / (nMG : ℝ) = epsJot := by
  have hMG_pos : (0 : ℝ) < nMG := Nat.cast_pos.mpr hMG
  have hSum1 : ∑ _i : Fin nMG, epsJot / (nMG : ℝ) = epsJot := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hMG_pos.ne']
  have hSum2 : ∑ _i : Fin (nMG + 1), epsJot / (nMG : ℝ) =
      epsJot + epsJot / (nMG : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, mul_div_cancel₀ _ hMG_pos.ne']
  exact ⟨by rw [hSum2]; linarith [div_pos heps hMG_pos], hSum1⟩

private lemma empMeasure_bonferroni_real {S : Set (PiLp 1 (fun _ : Fin bonferroniMarket.nT ↦ ℝ))}
    (hS : MeasurableSet S) :
    (TauCeti.Probability.empiricalFiniteMeasure bonferroniMarket.samples :
        Measure (PiLp 1 (fun _ : Fin bonferroniMarket.nT ↦ ℝ))).real S =
      (5 : ℝ)⁻¹ * ∑ s : Fin bonferroniMarket.nS,
        S.indicator (1 : (PiLp 1 (fun _ : Fin bonferroniMarket.nT ↦ ℝ)) → ℝ)
          (bonferroniMarket.samples s) := by
  rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hS, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun s _ ↦ by
      by_cases hmem : bonferroniMarket.samples s ∈ S
      · rw [Set.indicator_of_mem hmem]; simp
      · rw [Set.indicator_of_notMem hmem]; simp]
  refine congrArg ((5 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  by_cases hmem : bonferroniMarket.samples s ∈ S
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; simp
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp

/-- **Erratum 2b counterexample (`range`, `DRCC`, `DRJCC`)**: on a well-posed 2-microgrid market
(`nu = 0`, `epsJot = 0.2`, `rFupMax = 1.5`, `dt = 0.5`) with 5 empirical samples splitting
violations across the two microgrids, setting individual risk budgets to the upper endpoint
`epsJot = 0.2 ∈ epsIndRange M.epsJot M.nMG` makes every microgrid individually `IsDRCCCompliant`
(probability `4/5 = 0.8`), yet joint compliance fails (`3/5 = 0.6 < 0.8`). -/
theorem erratum2_marginal_drcc_not_joint_counterexample :
    ∃ (M : MarketSpec) (Rup : Fin M.nMG → Fin M.nT → ℝ),
      IsWellPosedMarket M ∧
      M.nMG = 2 ∧ M.nu = 0 ∧ M.epsJot = 0.2 ∧
      M.epsJot ∈ epsIndRange M.epsJot M.nMG ∧
      (∀ i t, 0 ≤ Rup i t ∧ Rup i t ≤ M.gamma * M.psMax) ∧
      (∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) M.epsJot) ∧
      ¬ IsDRJCCCompliant M Rup := by
  let Rup : Fin bonferroniMarket.nMG → Fin bonferroniMarket.nT → ℝ :=
    fun i t ↦ if i.1 = t.1 then 1 else 0
  have hBounds : ∀ i t, 0 ≤ Rup i t ∧ Rup i t ≤ bonferroniMarket.gamma * bonferroniMarket.psMax :=
    fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [Rup] <;> norm_num
  have hSing : ambiguitySet bonferroniMarket =
      {(TauCeti.Probability.empiricalFiniteMeasure bonferroniMarket.samples :
        Measure (PiLp 1 (fun _ : Fin bonferroniMarket.nT ↦ ℝ)))} :=
    ambiguitySet_zero_eq_singleton (by norm_num) rfl
  have hMeasInd : ∀ i : Fin bonferroniMarket.nMG,
      MeasurableSet {ζ | underDeliveredReserve bonferroniMarket (Rup i) ζ ≤
        bonferroniMarket.rFupMax} := fun i ↦
    measurableSet_le (continuous_finsetSum _ fun t _ ↦
      (continuous_const.mul (PiLp.continuous_apply 1 _ t)).mul continuous_const).measurable
      measurable_const
  have hInd_zero : ∀ (i : Fin bonferroniMarket.nMG) (s : Fin bonferroniMarket.nS), 2 ≤ s.1 →
      bonferroniMarket.samples s ∈
        {ζ | underDeliveredReserve bonferroniMarket (Rup i) ζ ≤ bonferroniMarket.rFupMax} := by
    intro i s hs
    have hsam : bonferroniMarket.samples s = WithLp.toLp 1 ![0, 0] := by
      rcases s with ⟨_ | _ | n, hs5⟩
      · contradiction
      · contradiction
      · simp [bonferroniMarket, mkTable1Market]
    rw [hsam]
    simp [Rup, underDeliveredReserve_apply, Fin.sum_univ_two]
    norm_num
  have hDRCC : ∀ i : Fin bonferroniMarket.nMG,
      IsDRCCCompliant bonferroniMarket i (Rup i) bonferroniMarket.epsJot := by
    intro i
    rw [isDRCCCompliant_iff]
    intro P hP
    rw [hSing, Set.mem_singleton_iff] at hP
    subst hP
    rw [empMeasure_bonferroni_real (hMeasInd i), Fin.sum_univ_five]
    rcases i with ⟨_ | _ | n, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin bonferroniMarket.nMG) = 0 := Fin.ext rfl
      rw [hi0]
      have h0 : bonferroniMarket.samples 0 ∉
          {ζ | underDeliveredReserve bonferroniMarket (Rup 0) ζ ≤ bonferroniMarket.rFupMax} := by
        simp [Rup, underDeliveredReserve_apply, Fin.sum_univ_two]; norm_num
      have h1 : bonferroniMarket.samples 1 ∈
          {ζ | underDeliveredReserve bonferroniMarket (Rup 0) ζ ≤ bonferroniMarket.rFupMax} := by
        simp [Rup, underDeliveredReserve_apply, Fin.sum_univ_two]; norm_num
      rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
        Set.indicator_of_mem (hInd_zero 0 2 (by decide)),
        Set.indicator_of_mem (hInd_zero 0 3 (by decide)),
        Set.indicator_of_mem (hInd_zero 0 4 (by decide))]
      norm_num
    · have hi1 : (⟨1, hi⟩ : Fin bonferroniMarket.nMG) = 1 := Fin.ext rfl
      rw [hi1]
      have h0 : bonferroniMarket.samples 0 ∈
          {ζ | underDeliveredReserve bonferroniMarket (Rup 1) ζ ≤ bonferroniMarket.rFupMax} := by
        simp [Rup, underDeliveredReserve_apply, Fin.sum_univ_two]; norm_num
      have h1 : bonferroniMarket.samples 1 ∉
          {ζ | underDeliveredReserve bonferroniMarket (Rup 1) ζ ≤ bonferroniMarket.rFupMax} := by
        simp [Rup, underDeliveredReserve_apply, Fin.sum_univ_two]; norm_num
      rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_mem (hInd_zero 1 2 (by decide)),
        Set.indicator_of_mem (hInd_zero 1 3 (by decide)),
        Set.indicator_of_mem (hInd_zero 1 4 (by decide))]
      norm_num
    · exact absurd hi (by norm_num)
  have hNoDRJCC : ¬ IsDRJCCCompliant bonferroniMarket Rup := by
    intro hJ
    have hEmpMem := empiricalMeasure_mem_ambiguitySet (M := bonferroniMarket) (by norm_num)
    rw [isDRJCCCompliant_def, ChanceConstrained.isDRJCCFeasible_iff] at hJ
    have hProb := (ChanceConstrained.isMeasureJCCFeasible_iff).mp (hJ _ hEmpMem)
    have hMeasJoint : MeasurableSet (ChanceConstrained.jointSatisfiedEvent
        (contractViolationFun bonferroniMarket) Rup) := by
      rw [ChanceConstrained.jointSatisfiedEvent_eq_iInter]
      refine MeasurableSet.iInter fun i ↦ ?_
      simpa only [contractViolationFun_apply, sub_nonpos] using hMeasInd i
    rw [empMeasure_bonferroni_real hMeasJoint, Fin.sum_univ_five] at hProb
    have h0 : bonferroniMarket.samples 0 ∉
        ChanceConstrained.jointSatisfiedEvent (contractViolationFun bonferroniMarket) Rup := by
      intro hmem
      have hi0 := hmem 0
      simp [Rup, contractViolationFun_apply, underDeliveredReserve_apply,
        Fin.sum_univ_two] at hi0
      norm_num at hi0
    have h1 : bonferroniMarket.samples 1 ∉
        ChanceConstrained.jointSatisfiedEvent (contractViolationFun bonferroniMarket) Rup := by
      intro hmem
      have hi1 := hmem 1
      simp [Rup, contractViolationFun_apply, underDeliveredReserve_apply,
        Fin.sum_univ_two] at hi1
      norm_num at hi1
    have h24 : ∀ s : Fin bonferroniMarket.nS, 2 ≤ s.1 →
        bonferroniMarket.samples s ∈
          ChanceConstrained.jointSatisfiedEvent (contractViolationFun bonferroniMarket) Rup := by
      intro s hs i
      simpa only [contractViolationFun_apply, sub_nonpos, Set.mem_ofPred_eq] using
        hInd_zero i s hs
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
      Set.indicator_of_mem (h24 2 (by decide)), Set.indicator_of_mem (h24 3 (by decide)),
      Set.indicator_of_mem (h24 4 (by decide))] at hProb
    norm_num at hProb
  exact ⟨bonferroniMarket, Rup, bonferroniMarket_wellPosed, rfl, rfl, rfl,
    epsJot_mem_epsIndRange bonferroniMarket (by norm_num) (by norm_num),
    hBounds, hDRCC, hNoDRJCC⟩

/-- **Erratum 2 sharp repair**: over `Fin M.nMG`, any budget profile `epsInd` satisfying
`∑ i : Fin M.nMG, epsInd i ≤ M.epsJot` restores `IsDRJCCCompliant M Rup` from individual
compliance `∀ i, IsDRCCCompliant M i (Rup i) (epsInd i)`. -/
theorem erratum2_bonferroni_repaired {M : MarketSpec} {Rup : Fin M.nMG → Fin M.nT → ℝ}
    {epsInd : Fin M.nMG → ℝ} (hsum : ∑ i : Fin M.nMG, epsInd i ≤ M.epsJot)
    (hicc : ∀ i : Fin M.nMG, IsDRCCCompliant M i (Rup i) (epsInd i)) :
    IsDRJCCCompliant M Rup :=
  isDRJCCCompliant_of_bonferroni hsum hicc

end Erratum2

/-! ### Erratum 3: Lower-level DRO reformulation `lower_0`–`lower_4` and `objective2` -/

section Erratum3

/-- **Erratum 3a counterexample (`lower_0`–`lower_4` at zero samples)**: on a well-posed market
(`nu = 0.035`, `dt = 0.5`, `voll = 1`, `samples = 0`), a lower-level feasible microgrid dispatch
with positive reserve `Rup_i = 1` admits `d` satisfying `IsM2ReformAsWritten` with `d.lL = 0` and
`d.WL = 0`, collapsing `mgM2ReformObj` strictly below the true worst-case DRO objective
`mgObjComponents`. -/
theorem erratum3_dro_as_written_counterexample :
    ∃ (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ)
      (d : DROAux M.nMG M.nS),
      IsWellPosedMarket M ∧
      M.nu = 0.035 ∧ M.dt = 0.5 ∧
      IsMGLowerFeasible M i Ps_i Pex_i Rup_i ∧
      IsM2ReformAsWritten M i Rup_i d ∧
      d.lL i = 0 ∧ (∀ s, d.WL i s = 0) ∧
      mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i (d.lL i) (d.WL i) <
        mgObjComponents M i piR_i piE_i Ps_i Pex_i Rup_i := by
  let Ps_i : Fin table1Market.nT → ℝ := fun _ ↦ 2
  let Pex_i : Fin table1Market.nT → ℝ := fun _ ↦ 0
  let Rup_i : Fin table1Market.nT → ℝ := fun _ ↦ 1
  obtain ⟨d, hdWL, _, hdRef, _⟩ :=
    exists_isM2ReformAsWritten_zero_WL (M := table1Market) (by norm_num) 0 5 1 Ps_i Pex_i Rup_i
  have hLower : IsMGLowerFeasible table1Market 0 Ps_i Pex_i Rup_i := by
    rw [isMGLowerFeasible_iff]
    refine ⟨fun _ ↦ by simp [Ps_i, Pex_i],
      fun _ ↦ ⟨by norm_num [Ps_i], by norm_num [Ps_i]⟩,
      fun _ ↦ ⟨by norm_num [Rup_i], by norm_num [Rup_i, Ps_i]⟩⟩
  have hM2_zero : IsM2ReformAsWritten table1Market 0 Rup_i ⟨fun _ ↦ 0, d.etaL, d.WL⟩ := by
    rw [isM2ReformAsWritten_def] at hdRef ⊢
    rcases hdRef with ⟨h1, h2, _, _⟩
    refine ⟨h1, h2, fun s ↦ by simp, fun s ↦ by simp⟩
  have hDrop : mgDROPenalty table1Market 0 Rup_i = 0.0175 := by
    rw [mgDROPenalty_eq_lin_dual (by norm_num) (by norm_num) 0 Rup_i]
    have hnorm : ‖WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
        table1Market.dt * Rup_i t * table1Market.voll 0)‖ = 0.5 := by
      rw [PiLp.norm_toLp, Pi.norm_def]
      simp [Rup_i]
      norm_num
    rw [hnorm]
    simp [underDeliveredReserve_apply]
    norm_num
  have hObjLt :
      mgM2ReformObj table1Market 0 5 1 Ps_i Pex_i Rup_i 0 (d.WL 0) <
        mgObjComponents table1Market 0 5 1 Ps_i Pex_i Rup_i := by
    rw [mgM2ReformObj_def, mgObjComponents_def, hDrop]
    have hsum0 : (∑ s : Fin table1Market.nS, d.WL 0 s) / (table1Market.nS : ℝ) = 0 := by
      simp [hdWL]
    rw [hsum0, mul_zero, add_zero, add_zero]
    linarith
  exact ⟨table1Market, 0, 5, 1, Ps_i, Pex_i, Rup_i, ⟨fun _ ↦ 0, d.etaL, d.WL⟩,
    table1Market_wellPosed, rfl, rfl, hLower, hM2_zero, rfl, hdWL, hObjLt⟩

/-- **Erratum 3b counterexample (`lower_1` free `etaL` at positive samples)**: even when a sample
is nonzero, `etaL` is unconstrained in `IsM2ReformAsWritten`, allowing `WL = 0` at every sample
(and shifting `etaL` upward preserves feasibility) so `mgM2ReformObj` drops the empirical
expectation term completely and strictly underestimates `mgObjComponents`. -/
theorem erratum3_dro_nonzero_samples_erasure :
    ∃ (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ)
      (d : DROAux M.nMG M.nS),
      IsWellPosedMarket M ∧
      (∃ s : Fin M.nS, M.samples s ≠ 0) ∧
      IsMGLowerFeasible M i Ps_i Pex_i Rup_i ∧
      IsM2ReformAsWritten M i Rup_i d ∧
      (∀ s, d.WL i s = 0) ∧
      (∀ eta' : ℝ, d.etaL i ≤ eta' →
        IsM2ReformAsWritten M i Rup_i ⟨d.lL, Function.update d.etaL i eta', d.WL⟩) ∧
      mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i (d.lL i) (d.WL i) <
        mgObjComponents M i piR_i piE_i Ps_i Pex_i Rup_i := by
  let Ps_i : Fin table1PosSampleMarket.nT → ℝ := fun _ ↦ 2
  let Pex_i : Fin table1PosSampleMarket.nT → ℝ := fun _ ↦ 0
  let Rup_i : Fin table1PosSampleMarket.nT → ℝ := fun _ ↦ 1
  obtain ⟨d, hdWL, hdlL, hdRef, hdObj⟩ :=
    exists_isM2ReformAsWritten_zero_WL (M := table1PosSampleMarket)
      (by norm_num) 0 5 1 Ps_i Pex_i Rup_i
  have hSamNe : ∃ s : Fin table1PosSampleMarket.nS, table1PosSampleMarket.samples s ≠ 0 := by
    refine ⟨0, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin table1PosSampleMarket.nT ↦ ℝ) ↦ v 0) h
    norm_num at h0
  have hLower : IsMGLowerFeasible table1PosSampleMarket 0 Ps_i Pex_i Rup_i := by
    rw [isMGLowerFeasible_iff]
    refine ⟨fun _ ↦ by simp [Ps_i, Pex_i],
      fun _ ↦ ⟨by norm_num [Ps_i], by norm_num [Ps_i]⟩,
      fun _ ↦ ⟨by norm_num [Rup_i], by norm_num [Rup_i, Ps_i]⟩⟩
  have hdlL_eq : d.lL 0 = 1 := by
    rw [hdlL]
    simp [Rup_i]
    norm_num
  have hDrop : mgDROPenalty table1PosSampleMarket 0 Rup_i = 0.035 * 0.5 + 1 := by
    rw [mgDROPenalty_eq_lin_dual (by norm_num) (by norm_num) 0 Rup_i]
    have hnorm : ‖WithLp.toLp ⊤ (fun t : Fin table1PosSampleMarket.nT ↦
        table1PosSampleMarket.dt * Rup_i t * table1PosSampleMarket.voll 0)‖ = 0.5 := by
      rw [PiLp.norm_toLp, Pi.norm_def]
      simp [Rup_i]
      norm_num
    rw [hnorm]
    simp [underDeliveredReserve_apply, Rup_i]
    norm_num
  have hObjLt :
      mgM2ReformObj table1PosSampleMarket 0 5 1 Ps_i Pex_i Rup_i (d.lL 0) (d.WL 0) <
        mgObjComponents table1PosSampleMarket 0 5 1 Ps_i Pex_i Rup_i := by
    rw [hdObj, hdlL_eq, mgObjComponents_def, hDrop]
    norm_num
  exact ⟨table1PosSampleMarket, 0, 5, 1, Ps_i, Pex_i, Rup_i, d, table1PosSampleMarket_wellPosed,
    hSamNe, hLower, hdRef, hdWL, fun _ heta ↦ isM2ReformAsWritten_mono_etaL hdRef heta, hObjLt⟩

/-- **Erratum 3c (`objective2` missing horizon sum)**: across `nT = 2` periods, the horizon
under-delivered reserve penalty `M.voll i * underDeliveredReserve M Rup_i ζ` differs from a
single-period term `M.dt * ζ t₀ * Rup_i t₀ * M.voll i`. -/
theorem erratum3_objective2_missing_sum :
    ∃ (M : MarketSpec) (i : Fin M.nMG) (t₀ : Fin M.nT) (Rup_i : Fin M.nT → ℝ)
      (ζ : PiLp 1 (fun _ : Fin M.nT ↦ ℝ)),
      IsWellPosedMarket M ∧ M.nT = 2 ∧
      M.voll i * underDeliveredReserve M Rup_i ζ ≠ M.dt * ζ t₀ * Rup_i t₀ * M.voll i := by
  refine ⟨twoStepMarket, 0, 0, fun _ ↦ 1, WithLp.toLp 1 ![1, 1],
    twoStepMarket_wellPosed, rfl, ?_⟩
  simp [underDeliveredReserve_apply, Fin.sum_univ_two]
  norm_num

/-- **Erratum 3 sharp repair**: `mgLinearDROObj` with `IsM2LinearDRO` recovers `mgObjComponents`
as its exact minimum over `lL_i` and characterizes global optimality of `(M2)` via
`IsMPECLinearDROKKT`. -/
theorem erratum3_linear_dro_repaired {M : MarketSpec} (hM : IsWellPosedMarket M)
    (y : MGDecision M.nMG M.nT) (lL : Fin M.nMG → ℝ) :
    (∀ i : Fin M.nMG, IsLeast
      ((fun lL_i ↦ mgLinearDROObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) lL_i) ''
        {lL_i : ℝ | IsM2LinearDRO M i (y.Rup i) lL_i})
      (mgObjComponents M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i))) ∧
    ((∀ i : Fin M.nMG,
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧ IsM2LinearDRO M i (y.Rup i) (lL i) ∧
        ∀ Ps' Pex' Rup' lL', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2LinearDRO M i Rup' lL' →
          mgLinearDROObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (lL i) ≤
            mgLinearDROObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' lL') ↔
      ∃ mu : LinearDRODuals M.nMG M.nT, IsMPECLinearDROKKT M y lL mu) := by
  rcases (isWellPosedMarket_iff M).mp hM with ⟨_, _, hnT, hS, _, hnu, _, _, _, hquad, _⟩
  exact ⟨fun i ↦ isLeast_mgLinearDROObj hS hnu i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i),
    isLinearDROPrimalOpt_iff_exists_isMPECLinearDROKKT M hnT
      (fun i ↦ (hquad i).le) y lL⟩

end Erratum3

/-! ### Erratum 4: `(M3)` KKT conditions, Big-M, and linearized MPEC objective -/

section Erratum4

private noncomputable def table1OptY : MGDecision table1Market.nMG table1Market.nT :=
  ⟨fun _ _ ↦ 3, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 10, fun _ _ ↦ -1⟩

private noncomputable def table1OptD : DROAux table1Market.nMG table1Market.nS :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩

private noncomputable def table1OptMu :
    MPECDuals table1Market.nMG table1Market.nT table1Market.nS :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 0.035, fun _ _ ↦ 0,
   fun _ _ ↦ -5, fun _ _ ↦ 0, fun _ _ ↦ 3.5, fun _ _ ↦ 2.5, fun _ _ ↦ 0⟩

private lemma table1Opt_kktRepaired :
    IsMPECKKTRepaired table1Market table1OptY table1OptD table1OptMu := by
  rw [isMPECKKTRepaired_def]; intro i; obtain rfl := Fin.eq_zero i
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, fun s ↦ ?_, ?_, fun t ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp [table1OptY, table1OptMu]; norm_num
  · simp [table1OptY, table1OptMu]; norm_num
  · simp [table1OptY, table1OptMu]; norm_num
  · simp [table1OptMu]
  · simp [table1OptMu]
  · simp [table1OptMu]
  · simp [table1OptY]; norm_num
  · rw [isCompPair_iff]; simp [table1OptD, table1OptY, table1OptMu]
  · rw [isCompPair_iff]; simp [table1OptD, table1OptMu]
  · rw [isCompPair_iff]; simp [table1OptD, table1OptMu]; norm_num
  · rw [isCompPair_iff]; simp [table1OptD, table1OptMu]
  · rw [isCompPair_iff]; simp [table1OptY, table1OptMu]; norm_num
  · rw [isCompPair_iff]; simp [table1OptY, table1OptMu]
  · rw [isCompPair_iff]; simp [table1OptY, table1OptMu]; norm_num
  · rw [isCompPair_iff]; simp [table1OptY, table1OptMu]; norm_num

/-- **Erratum 4a part 1 (primal optimum fails `IsMPECKKTAsWritten`)**: on a well-posed market with
`dt = 0.5`, the unique lower-level primal optimum `(y.Ps = 3, y.Pex = -1, y.Rup = 0)` at
`(piR = 0, piE = 10)` satisfies `IsMGPrimalOpt`, `IsMPECLinearDROKKT`, and `IsMPECKKTRepaired`,
while failing `IsMPECKKTAsWritten` (on `ps`, `pex`, and `csc8`). -/
theorem erratum4_kkt_as_written_fails_at_opt :
    ∃ (M : MarketSpec) (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS)
      (mu : MPECDuals M.nMG M.nT M.nS) (lL : Fin M.nMG → ℝ) (muLin : LinearDRODuals M.nMG M.nT),
      IsWellPosedMarket M ∧ M.dt = 0.5 ∧
      (∀ i : Fin M.nMG, IsMGPrimalOpt M i y) ∧
      IsMPECLinearDROKKT M y lL muLin ∧
      IsMPECKKTRepaired M y d mu ∧
      ¬ IsMPECKKTAsWritten M y d mu := by
  let lL : Fin table1Market.nMG → ℝ := fun _ ↦ 0
  let muLin : LinearDRODuals table1Market.nMG table1Market.nT :=
    ⟨fun _ _ ↦ 0.035, fun _ _ ↦ 0, fun _ _ ↦ -5, fun _ _ ↦ 0,
     fun _ _ ↦ 3.5, fun _ _ ↦ 2.4825, fun _ _ ↦ 0⟩
  have hLinKKT : IsMPECLinearDROKKT table1Market table1OptY lL muLin := by
    rw [isMPECLinearDROKKT_def]; intro i; obtain rfl := Fin.eq_zero i
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, fun t ↦ ?_, le_rfl,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp [table1OptY, muLin]; norm_num
    · simp [table1OptY, muLin]; norm_num
    · simp [table1OptY, muLin]; norm_num
    · simp [muLin]
    · simp [table1OptY]; norm_num
    · rw [isCompPair_iff]; simp [table1OptY, lL, muLin]; norm_num
    · rw [isCompPair_iff]; simp [table1OptY, lL, muLin]
    · rw [isCompPair_iff]; simp [table1OptY, muLin]; norm_num
    · rw [isCompPair_iff]; simp [table1OptY, muLin]
    · rw [isCompPair_iff]; simp [table1OptY, muLin]; norm_num
    · rw [isCompPair_iff]; simp [table1OptY, muLin]; norm_num
  have hPrimalOpt : ∀ i : Fin table1Market.nMG, IsMGPrimalOpt table1Market i table1OptY := by
    intro i; obtain rfl := Fin.eq_zero i
    have hLinOpt := isLinearDROPrimalOpt_of_isMPECLinearDROKKT table1Market
      (fun _ ↦ by norm_num) hLinKKT 0
    rw [isMGPrimalOpt_def]
    refine ⟨hLinOpt.1, fun Ps' Pex' Rup' hFeas' ↦ ?_⟩
    let lL' : ℝ := ‖WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
      table1Market.dt * Rup' t * table1Market.voll 0)‖
    have hNorm0 : ‖WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
        table1Market.dt * table1OptY.Rup 0 t * table1Market.voll 0)‖ = 0 := by
      have h0 : WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
          table1Market.dt * table1OptY.Rup 0 t * table1Market.voll 0) = 0 := by
        ext t; simp [table1OptY]
      rw [h0, norm_zero]
    have hEqL : mgObjectiveRepaired table1Market 0 table1OptY =
        mgLinearDROObj table1Market 0 (table1OptY.piR 0) (table1OptY.piE 0)
          (table1OptY.Ps 0) (table1OptY.Pex 0) (table1OptY.Rup 0) (lL 0) := by
      change mgObjComponents table1Market 0 (table1OptY.piR 0) (table1OptY.piE 0)
        (table1OptY.Ps 0) (table1OptY.Pex 0) (table1OptY.Rup 0) = _
      rw [← mgLinearDROObj_eq_mgObjComponents (by norm_num) (by norm_num) 0
        (table1OptY.piR 0) (table1OptY.piE 0) (table1OptY.Ps 0)
        (table1OptY.Pex 0) (table1OptY.Rup 0), hNorm0]
    have hEqR : mgObjComponents table1Market 0 (table1OptY.piR 0) (table1OptY.piE 0)
          Ps' Pex' Rup' =
        mgLinearDROObj table1Market 0 (table1OptY.piR 0) (table1OptY.piE 0) Ps' Pex' Rup' lL' :=
      (mgLinearDROObj_eq_mgObjComponents (by norm_num) (by norm_num) 0
        (table1OptY.piR 0) (table1OptY.piE 0) Ps' Pex' Rup').symm
    rw [hEqL, hEqR]
    exact hLinOpt.2.2 Ps' Pex' Rup' lL' hFeas' (by rw [isM2LinearDRO_iff])
  have hNotWritten : ¬ IsMPECKKTAsWritten table1Market table1OptY table1OptD table1OptMu := by
    intro hw
    rw [isMPECKKTAsWritten_def] at hw
    have hPex0 := (hw 0).2.1 0
    norm_num [table1OptY, table1OptMu] at hPex0
  exact ⟨table1Market, table1OptY, table1OptD, table1OptMu, lL, muLin, table1Market_wellPosed,
    rfl, hPrimalOpt, hLinKKT, table1Opt_kktRepaired, hNotWritten⟩

/-- **Erratum 4a part 2 (strictly suboptimal dispatch satisfies `IsMPECKKTAsWritten`)**: on the same
well-posed market at `(piR = 0, piE = 0)`, a feasible dispatch with positive reserve
`(yBad.Ps = 2, yBad.Pex = 0, yBad.Rup = 1)` satisfies `IsMPECKKTAsWritten` with nonnegative
multipliers, while failing `IsMGPrimalOpt` and admitting no multipliers for `IsMPECKKTRepaired`. -/
theorem erratum4_kkt_as_written_holds_at_subopt :
    ∃ (M : MarketSpec) (i : Fin M.nMG) (yBad : MGDecision M.nMG M.nT) (dBad : DROAux M.nMG M.nS)
      (muBad : MPECDuals M.nMG M.nT M.nS),
      IsWellPosedMarket M ∧
      IsMGLowerFeasible M i (yBad.Ps i) (yBad.Pex i) (yBad.Rup i) ∧
      IsMPECKKTAsWritten M yBad dBad muBad ∧
      ¬ IsMGPrimalOpt M i yBad ∧
      ¬ (∃ d' mu', IsMPECKKTRepaired M yBad d' mu') := by
  let yBad : MGDecision table1Market.nMG table1Market.nT :=
    ⟨fun _ _ ↦ 2, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0⟩
  let dBad : DROAux table1Market.nMG table1Market.nS := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩
  let muBad : MPECDuals table1Market.nMG table1Market.nT table1Market.nS :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 0.035, fun _ _ ↦ 0,
     fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 6.5, fun _ _ ↦ 4⟩
  have hFeas : IsMGLowerFeasible table1Market 0 (yBad.Ps 0) (yBad.Pex 0) (yBad.Rup 0) := by
    rw [isMGLowerFeasible_iff]
    refine ⟨fun _ ↦ by simp [yBad],
      fun _ ↦ ⟨by norm_num [yBad], by norm_num [yBad]⟩,
      fun _ ↦ ⟨by norm_num [yBad], by norm_num [yBad]⟩⟩
  have hWritten : IsMPECKKTAsWritten table1Market yBad dBad muBad := by
    rw [isMPECKKTAsWritten_def]; intro i; obtain rfl := Fin.eq_zero i
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, fun s ↦ ?_, ?_, fun t ↦ ?_,
      fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp [yBad, muBad]; norm_num
    · simp [yBad, muBad]
    · simp [yBad, muBad]; norm_num
    · simp [muBad]
    · simp [muBad]
    · simp [muBad]
    · simp [yBad]
    · rw [isCompPair_iff]; simp [dBad, yBad, muBad]
    · rw [isCompPair_iff]; simp [dBad, muBad]
    · rw [isCompPair_iff]; simp [dBad, muBad]; norm_num
    · rw [isCompPair_iff]; simp [dBad, muBad]
    · rw [isCompPair_iff]; simp [yBad, muBad]; norm_num
    · rw [isCompPair_iff]; simp [yBad, muBad]
    · rw [isCompPair_iff]; simp [yBad, muBad]
    · rw [isCompPair_iff]; simp [yBad, muBad]; norm_num
  have hFeas0 : IsMGLowerFeasible table1Market 0 (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0) := by
    rw [isMGLowerFeasible_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hNoOpt : ¬ IsMGPrimalOpt table1Market 0 yBad := by
    intro hOpt
    have hle := (isMGPrimalOpt_def _ _ _).mp hOpt |>.2 (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0) hFeas0
    have hL : mgObjectiveRepaired table1Market 0 yBad = 3.5 + 0.0175 := by
      rw [mgObjectiveRepaired_def, mgPrimalPart_def,
        mgDROPenalty_eq_lin_dual (by norm_num) (by norm_num) 0 (yBad.Rup 0)]
      have hnorm : ‖WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
          table1Market.dt * yBad.Rup 0 t * table1Market.voll 0)‖ = 0.5 := by
        rw [PiLp.norm_toLp, Pi.norm_def]; simp [yBad]; norm_num
      rw [hnorm]
      simp [mgPrimalComponents_def, underDeliveredReserve_apply, yBad]
      norm_num
    have hR : mgObjComponents table1Market 0 (yBad.piR 0) (yBad.piE 0)
        (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0) = 0 := by
      rw [mgObjComponents_def, mgDROPenalty_eq_lin_dual (by norm_num) (by norm_num) 0]
      have hnorm : ‖WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
          table1Market.dt * (0 : ℝ) * table1Market.voll 0)‖ = 0 := by
        have h0 : WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦
            table1Market.dt * (0 : ℝ) * table1Market.voll 0) = 0 := by ext t; simp
        rw [h0, norm_zero]
      rw [hnorm]
      simp [mgPrimalComponents_def, underDeliveredReserve_apply, yBad]
    linarith
  have hNoRep : ¬ (∃ d' mu', IsMPECKKTRepaired table1Market yBad d' mu') := by
    rintro ⟨d', mu', hkkt⟩
    have hOpt := isM2ReformPrimalOpt_of_isMPECKKTRepaired table1Market
      (fun _ ↦ by norm_num) hkkt 0
    have hRef0 : IsM2ReformAsWritten table1Market 0 (fun _ ↦ 0)
        ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩ := by
      rw [isM2ReformAsWritten_def]
      refine ⟨fun _ ↦ by simp, fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩
    have hle := hOpt.2.2 (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩ hFeas0 hRef0
    rw [mgM2ReformObj_def, mgM2ReformObj_def, mgPrimalComponents_def,
      mgPrimalComponents_def] at hle
    have hL : (∑ t : Fin table1Market.nT, (table1Market.mgCostquad 0 *
          (table1Market.dt * yBad.Ps 0 t) ^ 2 +
        table1Market.dt * table1Market.mgCostRes 0 * yBad.Rup 0 t +
        table1Market.dt * yBad.piE 0 * yBad.Pex 0 t -
        table1Market.dt * yBad.piR 0 * yBad.Rup 0 t)) = 3.5 := by
      simp [yBad]; norm_num
    have hR : (∑ t : Fin table1Market.nT, (table1Market.mgCostquad 0 *
          (table1Market.dt * (0 : ℝ)) ^ 2 +
        table1Market.dt * table1Market.mgCostRes 0 * (0 : ℝ) +
        table1Market.dt * yBad.piE 0 * 2 - table1Market.dt * yBad.piR 0 * 0)) = 0 := by
      simp [yBad]
    have hdlL : 0 ≤ d'.lL 0 := by
      have h3 := (isM2ReformAsWritten_def table1Market 0 (yBad.Rup 0) d').mp hOpt.2.1 |>.2.2.1 0
      dsimp [yBad] at h3
      linarith
    have hdWL : 0 ≤ (∑ s : Fin table1Market.nS, d'.WL 0 s) / (table1Market.nS : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun s _ ↦
        ((isM2ReformAsWritten_def table1Market 0 (yBad.Rup 0) d').mp hOpt.2.1).2.1 s)
        (Nat.cast_nonneg _)
    rw [hL, hR] at hle
    simp only [mul_zero] at hle
    have hnu_nn : 0 ≤ table1Market.nu * d'.lL 0 := mul_nonneg (by norm_num) hdlL
    linarith
  exact ⟨table1Market, 0, yBad, dBad, muBad, table1Market_wellPosed, hFeas, hWritten,
    hNoOpt, hNoRep⟩

/-- **Erratum 4a sharp repair**: `IsMPECKKTRepaired` guarantees global `(M2)` reformulation
optimality across every microgrid (`isM2ReformPrimalOpt_of_isMPECKKTRepaired`). -/
theorem erratum4_kkt_repaired_exact {M : MarketSpec} (hM : IsWellPosedMarket M)
    {y : MGDecision M.nMG M.nT} {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hkkt : IsMPECKKTRepaired M y d mu) :
    ∀ i : Fin M.nMG,
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧
        IsM2ReformAsWritten M i (y.Rup i) d ∧
        ∀ Ps' Pex' Rup' d', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2ReformAsWritten M i Rup' d' →
          mgM2ReformObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (d.lL i) (d.WL i) ≤
            mgM2ReformObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' (d'.lL i) (d'.WL i) := by
  rcases (isWellPosedMarket_iff M).mp hM with ⟨_, _, _, _, _, _, _, _, _, hquad, _⟩
  exact isM2ReformPrimalOpt_of_isMPECKKTRepaired M (fun i ↦ (hquad i).le) hkkt

/-- **Erratum 4b counterexample (`bigm`)**: omitting binary integrality in `bigMAsWritten` allows
a fractional scalar `u = 1 / 2` to satisfy `bigMAsWritten 1 1 2 (1 / 2)` while `IsCompPair 1 1`
fails. -/
theorem erratum4_bigM_as_written_counterexample :
    bigMAsWritten 1 1 2 (1 / 2) ∧ ¬ IsCompPair 1 1 := by
  refine ⟨?_, ?_⟩
  · rw [bigMAsWritten_iff]; norm_num
  · rw [isCompPair_iff]; norm_num

/-- **Erratum 4b sharp repair**: adding `Optimization.IsBinary u` in `bigMExact` unconditionally
implies `IsCompPair a b`, and is equivalent to `IsCompPair a b` whenever `a ≤ bigM` and
`b ≤ bigM`. -/
theorem erratum4_bigM_exact_repaired {a b bigM : ℝ} (ha : a ≤ bigM) (hb : b ≤ bigM) :
    (∀ u : ℝ, bigMExact a b bigM u → IsCompPair a b) ∧
      (IsCompPair a b ↔ ∃ u : ℝ, bigMExact a b bigM u) :=
  ⟨fun _ h ↦ isCompPair_of_bigMExact h, isCompPair_iff_exists_bigMExact ha hb⟩

/-- **Erratum 4c counterexample (`objective3`)**: at a concrete `IsMPECFeasibleRepaired` point on
a well-posed market (`dt = 0.5`), `mpecObjectiveRepaired` equals `isoObjective` identically
(`14.75`), whereas `mpecObjectiveAsWritten` disagrees (`22.25 ≠ 14.75`). -/
theorem erratum4_mpec_objective_as_written_counterexample :
    ∃ (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) (x : ISODecision M.nK M.nMG M.nT)
      (y : MGDecision M.nMG M.nT) (c : CVaRAux M.nMG M.nS) (d : DROAux M.nMG M.nS)
      (mu : MPECDuals M.nMG M.nT M.nS),
      IsWellPosedMarket M ∧
      IsMPECFeasibleRepaired M epsInd x y c d mu ∧
      isoObjective M x = mpecObjectiveRepaired M x y d mu ∧
      mpecObjectiveAsWritten M x y d mu ≠ isoObjective M x := by
  let epsInd : Fin table1Market.nMG → ℝ := fun _ ↦ 0.2
  let x : ISODecision table1Market.nK table1Market.nMG table1Market.nT :=
    ⟨fun _ _ ↦ 3, fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 10, fun _ _ ↦ -1⟩
  let c : CVaRAux table1Market.nMG table1Market.nS := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩
  have hDet : IsISODeterministicFeasible table1Market x := by
    rw [isISODeterministicFeasible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t k ↦ ?_, ⟨fun t k ↦ ?_, fun t k ↦ ?_⟩, fun t l ↦ ?_⟩
    · simp [x]; norm_num
    · simp [x]
    · simp [x]; norm_num
    · simp [x]
    · simp [x]
    · simp [lineFlow_def, mgInjection_def, Matrix.mulVec, dotProduct, x]
      norm_num
  have hCVaR : IsCVaRRepaired table1Market x.Rup epsInd c := by
    rw [isCVaRRepaired_def]; intro i
    have hnorm0 : ‖WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦ table1Market.dt * x.Rup i t)‖ =
        0 := by
      have h0 : WithLp.toLp ⊤ (fun t : Fin table1Market.nT ↦ table1Market.dt * x.Rup i t) = 0 := by
        ext t; simp [x]
      rw [h0, norm_zero]
    refine ⟨by simp [c], fun s ↦ by simp [c, x]; norm_num, fun s ↦ by simp [c],
      by rw [hnorm0]⟩
  have hFeas : IsMPECFeasibleRepaired table1Market epsInd x table1OptY c table1OptD table1OptMu :=
    ⟨hDet, hCVaR, rfl, rfl, rfl, rfl, table1Opt_kktRepaired⟩
  have hEq : isoObjective table1Market x =
      mpecObjectiveRepaired table1Market x table1OptY table1OptD table1OptMu :=
    isoObjective_eq_mpecObjectiveRepaired_of_isMPECFeasibleRepaired table1Market hFeas
  have hNe : mpecObjectiveAsWritten table1Market x table1OptY table1OptD table1OptMu ≠
      isoObjective table1Market x := by
    rw [hEq, mpecObjectiveAsWritten_def, mpecObjectiveRepaired_def]
    simp [x, table1OptY, table1OptD, table1OptMu]
    norm_num
  exact ⟨table1Market, epsInd, x, table1OptY, c, table1OptD, table1OptMu,
    table1Market_wellPosed, hFeas, hEq, hNe⟩

/-- **Erratum 4c (`objective3` `N_T`-fold DRO replication)**: on a 2-period well-posed market
(`nT = 2`, `nu = 0.035`), `mpecObjectiveAsWritten` sums the time-independent DRO term
`M.nu * d.lL i + (∑ s, d.WL i s) / M.nS` inside `∑ t : Fin 2`, repeating it twice rather than
once (`2 * (M.nu * ∑ i, d.lL i) ≠ M.nu * ∑ i, d.lL i`). -/
theorem erratum4_mpec_objective_nT2_dro_replication :
    ∃ (M : MarketSpec) (x : ISODecision M.nK M.nMG M.nT) (y : MGDecision M.nMG M.nT)
      (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS),
      IsWellPosedMarket M ∧ M.nT = 2 ∧ 0 < M.nu * ∑ i : Fin M.nMG, d.lL i ∧
      mpecObjectiveAsWritten M x y d mu ≠ mpecObjectiveRepaired M x y d mu ∧
      mpecObjectiveAsWritten M x y d mu - mpecObjectiveRepaired M x y d mu =
        M.nu * ∑ i : Fin M.nMG, d.lL i := by
  let x : ISODecision twoStepMarket.nK twoStepMarket.nMG twoStepMarket.nT :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩
  let y : MGDecision twoStepMarket.nMG twoStepMarket.nT :=
    ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩
  let d : DROAux twoStepMarket.nMG twoStepMarket.nS := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0⟩
  let mu : MPECDuals twoStepMarket.nMG twoStepMarket.nT twoStepMarket.nS :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
     fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  have hPos : 0 < twoStepMarket.nu * ∑ i : Fin twoStepMarket.nMG, d.lL i := by
    simp [d]; norm_num
  have hDiff : mpecObjectiveAsWritten twoStepMarket x y d mu -
      mpecObjectiveRepaired twoStepMarket x y d mu =
      twoStepMarket.nu * ∑ i : Fin twoStepMarket.nMG, d.lL i := by
    rw [mpecObjectiveAsWritten_def, mpecObjectiveRepaired_def]
    simp [x, y, d, mu]
    norm_num
  have hNe : mpecObjectiveAsWritten twoStepMarket x y d mu ≠
      mpecObjectiveRepaired twoStepMarket x y d mu := by
    intro heq
    rw [heq, sub_self] at hDiff
    linarith
  exact ⟨twoStepMarket, x, y, d, mu, twoStepMarket_wellPosed, rfl, hPos, hNe, hDiff⟩

end Erratum4

/-! ### Erratum 5: Out-of-sample `0..N_OS` index count and Jensen inequality in EI -/

section Erratum5

/-- As-written empirical joint violation expression summing `nOS + 1` indicator terms (`0..nOS`)
and dividing by `nOS`. -/
@[expose] noncomputable def empiricalViolationAsWritten (M : MarketSpec) (nOS : ℕ)
    (osSamples : Fin (nOS + 1) → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) : ℝ :=
  (∑ s : Fin (nOS + 1),
    if ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s)
    then (1 : ℝ) else 0) / (nOS : ℝ)

/-- Definitional unfolding of `empiricalViolationAsWritten`. -/
theorem empiricalViolationAsWritten_def (M : MarketSpec) (nOS : ℕ)
    (osSamples : Fin (nOS + 1) → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalViolationAsWritten M nOS osSamples Rup =
      (∑ s : Fin (nOS + 1),
        if ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s)
        then (1 : ℝ) else 0) / (nOS : ℝ) :=
  rfl

/-- Pointwise evaluation of `empiricalViolationAsWritten`. -/
@[simp, grind =]
theorem empiricalViolationAsWritten_apply (M : MarketSpec) (nOS : ℕ)
    (osSamples : Fin (nOS + 1) → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalViolationAsWritten M nOS osSamples Rup =
      (∑ s : Fin (nOS + 1),
        if ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s)
        then (1 : ℝ) else 0) / (nOS : ℝ) :=
  rfl

/-- **Erratum 5a (general `0..N_OS` off-by-one exceedance)**: for every `0 < nOS`, if all
`nOS + 1` trials violate `M.rFupMax`, `empiricalViolationAsWritten` equals `(nOS + 1) / nOS > 1`,
whereas `empiricalJointViolationRate` over `Fin nOS` never exceeds `1`. -/
theorem erratum5_empirical_violation_gt_one_general (M : MarketSpec) {nOS : ℕ} (hnOS : 0 < nOS)
    (osSamples : Fin (nOS + 1) → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (osSamplesExact : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ)
    (hviol : ∀ s : Fin (nOS + 1),
      ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s)) :
    empiricalViolationAsWritten M nOS osSamples Rup = ((nOS : ℝ) + 1) / (nOS : ℝ) ∧
      1 < empiricalViolationAsWritten M nOS osSamples Rup ∧
      empiricalJointViolationRate M osSamplesExact Rup ≤ 1 := by
  have hnOS_pos : (0 : ℝ) < nOS := Nat.cast_pos.mpr hnOS
  have hsum : ∑ s : Fin (nOS + 1),
      (if ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s)
        then (1 : ℝ) else 0) = (nOS : ℝ) + 1 := by
    have hterm : ∀ s : Fin (nOS + 1),
        (if ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s)
          then (1 : ℝ) else 0) = 1 := fun s ↦ ite_eq_left_iff.mpr fun h ↦ (h (hviol s)).elim
    simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  have hEq : empiricalViolationAsWritten M nOS osSamples Rup = ((nOS : ℝ) + 1) / (nOS : ℝ) := by
    rw [empiricalViolationAsWritten_apply, hsum]
  have hGt : 1 < empiricalViolationAsWritten M nOS osSamples Rup := by
    rw [hEq, one_lt_div hnOS_pos]
    linarith
  exact ⟨hEq, hGt, empiricalJointViolationRate_le_one M osSamplesExact Rup⟩

/-- **Erratum 5a concrete witness (`N_OS = 150`)**: on a well-posed `MarketSpec` matching the
source's `N_OS = 150`, all 151 violating trials yield `empiricalViolationAsWritten = 151 / 150 > 1`,
whereas `empiricalJointViolationRate` over 150 trials satisfies `≤ 1`. -/
theorem erratum5_empirical_violation_gt_one_150 :
    ∃ (M : MarketSpec) (osSamples : Fin 151 → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
      (osSamplesExact : Fin 150 → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
      (Rup : Fin M.nMG → Fin M.nT → ℝ),
      IsWellPosedMarket M ∧
      empiricalViolationAsWritten M 150 osSamples Rup = (151 : ℝ) / 150 ∧
      1 < empiricalViolationAsWritten M 150 osSamples Rup ∧
      empiricalJointViolationRate M osSamplesExact Rup ≤ 1 := by
  let osSamples : Fin 151 → PiLp 1 (fun _ : Fin table1Market.nT ↦ ℝ) :=
    fun _ ↦ WithLp.toLp 1 (fun _ ↦ 2)
  let osSamplesExact : Fin 150 → PiLp 1 (fun _ : Fin table1Market.nT ↦ ℝ) :=
    fun _ ↦ WithLp.toLp 1 (fun _ ↦ 2)
  let Rup : Fin table1Market.nMG → Fin table1Market.nT → ℝ := fun _ _ ↦ 2
  have hviol : ∀ s : Fin 151,
      ∃ i : Fin table1Market.nMG,
        table1Market.rFupMax < underDeliveredReserve table1Market (Rup i) (osSamples s) := by
    intro _; refine ⟨0, ?_⟩
    simp [osSamples, Rup, underDeliveredReserve_apply]
    norm_num
  obtain ⟨hEq, hGt, hLe⟩ :=
    erratum5_empirical_violation_gt_one_general table1Market (by norm_num) osSamples
      osSamplesExact Rup hviol
  have hEq151 : empiricalViolationAsWritten table1Market 150 osSamples Rup = (151 : ℝ) / 150 := by
    rw [hEq]; norm_num
  exact ⟨table1Market, osSamples, osSamplesExact, Rup, table1Market_wellPosed, hEq151, hGt, hLe⟩

/-- As-written Bayesian optimization acquisition functional putting `[·]^+` outside the Gaussian
expectation: `max (∫ z, (hBest - (mean + std * z)) * φ(z) dz) 0` for `H ∼ N(mean, std^2)`. -/
@[expose] noncomputable def expectedImprovementAsWritten (hBest mean std : ℝ) : ℝ :=
  max (∫ z : ℝ, (hBest - (mean + std * z)) * ProbabilityTheory.gaussianPDFReal 0 1 z) 0

/-- Definitional unfolding of `expectedImprovementAsWritten`. -/
theorem expectedImprovementAsWritten_def (hBest mean std : ℝ) :
    expectedImprovementAsWritten hBest mean std =
      max (∫ z : ℝ, (hBest - (mean + std * z)) * ProbabilityTheory.gaussianPDFReal 0 1 z) 0 :=
  rfl

private lemma integrable_mul_gaussianPDFReal_std :
    Integrable (fun z : ℝ ↦ z * ProbabilityTheory.gaussianPDFReal 0 1 z) := by
  have hint := ProbabilityTheory.integrable_improvement_mul_gaussianPDFReal 0 0 (-1)
  have hfun : (fun z : ℝ ↦ z * ProbabilityTheory.gaussianPDFReal 0 1 z) =
      fun z ↦ max (0 - (0 + (-1 : ℝ) * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z -
        max (0 - (0 + (1 : ℝ) * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z := by
    ext z
    rcases le_total z 0 with hz | hz
    · have h1 : max z 0 = 0 := max_eq_right hz
      have h2 : max (-z) 0 = -z := max_eq_left (neg_nonneg.mpr hz)
      have h4 : max (0 - (0 + (-1 : ℝ) * z)) 0 = 0 := by
        rw [show (0 - (0 + (-1 : ℝ) * z) : ℝ) = z by ring]; exact h1
      have h5 : max (0 - (0 + (1 : ℝ) * z)) 0 = -z := by
        rw [show (0 - (0 + (1 : ℝ) * z) : ℝ) = -z by ring]; exact h2
      rw [h4, h5]; ring
    · have h1 : max z 0 = z := max_eq_left hz
      have h2 : max (-z) 0 = 0 := max_eq_right (neg_nonpos.mpr hz)
      have h4 : max (0 - (0 + (-1 : ℝ) * z)) 0 = z := by
        rw [show (0 - (0 + (-1 : ℝ) * z) : ℝ) = z by ring]; exact h1
      have h5 : max (0 - (0 + (1 : ℝ) * z)) 0 = 0 := by
        rw [show (0 - (0 + (1 : ℝ) * z) : ℝ) = -z by ring]; exact h2
      rw [h4, h5]; ring
  rw [hfun]
  exact hint.sub (ProbabilityTheory.integrable_improvement_mul_gaussianPDFReal 0 0 1)

private lemma integral_mul_gaussianPDFReal_std_eq_zero :
    ∫ z : ℝ, z * ProbabilityTheory.gaussianPDFReal 0 1 z = 0 := by
  have hneg : ∫ z : ℝ, (-z) * ProbabilityTheory.gaussianPDFReal 0 1 (-z) =
      ∫ z : ℝ, z * ProbabilityTheory.gaussianPDFReal 0 1 z :=
    integral_neg_eq_self (fun z : ℝ ↦ z * ProbabilityTheory.gaussianPDFReal 0 1 z) volume
  have hsymm : ∀ z : ℝ,
      (-z) * ProbabilityTheory.gaussianPDFReal 0 1 (-z) =
        -(z * ProbabilityTheory.gaussianPDFReal 0 1 z) := fun z ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, neg_sq]
    ring
  simp_rw [hsymm, integral_neg] at hneg
  linarith

/-- Exact closed form of the as-written acquisition function: for all `hBest, mean, std : ℝ`,
`expectedImprovementAsWritten hBest mean std = max (hBest - mean) 0`. -/
theorem expectedImprovementAsWritten_eq (hBest mean std : ℝ) :
    expectedImprovementAsWritten hBest mean std = max (hBest - mean) 0 := by
  rw [expectedImprovementAsWritten_def]
  have hsplit : (fun z : ℝ ↦ (hBest - (mean + std * z)) * ProbabilityTheory.gaussianPDFReal 0 1 z) =
      fun z ↦ (hBest - mean) * ProbabilityTheory.gaussianPDFReal 0 1 z -
        std * (z * ProbabilityTheory.gaussianPDFReal 0 1 z) := by
    ext z; ring
  have h1 : Integrable (fun z : ℝ ↦ (hBest - mean) * ProbabilityTheory.gaussianPDFReal 0 1 z) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul (hBest - mean)
  have h2 : Integrable (fun z : ℝ ↦ std * (z * ProbabilityTheory.gaussianPDFReal 0 1 z)) :=
    integrable_mul_gaussianPDFReal_std.const_mul std
  rw [hsplit, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    integral_mul_gaussianPDFReal_std_eq_zero]
  ring_nf

/-- **Erratum 5b (strict Jensen inequality gap)**: for any `hBest, mean : ℝ` and `0 < std`,
putting `[·]^+` outside the expectation strictly underestimates the true Expected Improvement
`boExpectedImprovement hBest mean std`. -/
theorem expectedImprovementAsWritten_lt_boExpectedImprovement (hBest mean : ℝ) {std : ℝ}
    (hstd : 0 < std) :
    expectedImprovementAsWritten hBest mean std < boExpectedImprovement hBest mean std := by
  rw [expectedImprovementAsWritten_eq, boExpectedImprovement_def,
    ProbabilityTheory.expectedImprovement_eq_mul_unitExpectedImprovement hstd,
    ProbabilityTheory.standardizedImprovement_def]
  have hlt := ProbabilityTheory.max_zero_lt_unitExpectedImprovement ((hBest - mean) / std)
  have hmul : std * max ((hBest - mean) / std) 0 <
      std * ProbabilityTheory.unitExpectedImprovement ((hBest - mean) / std) :=
    mul_lt_mul_of_pos_left hlt hstd
  have hmax : std * max ((hBest - mean) / std) 0 = max (hBest - mean) 0 := by
    rw [mul_max_of_nonneg _ _ hstd.le, mul_zero, mul_div_cancel₀ _ hstd.ne']
  linarith

/-- **Erratum 5b counterexample at incumbent mean**: when `mean = hBest` and `0 < std`, the
as-written expression vanishes (`0`), contradicting the paper's claim that it is strictly positive,
whereas the true Expected Improvement equals `std / √(2π) > 0`. -/
theorem erratum5_expected_improvement_at_incumbent (hBest : ℝ) {std : ℝ} (hstd : 0 < std) :
    expectedImprovementAsWritten hBest hBest std = 0 ∧
      boExpectedImprovement hBest hBest std = std / Real.sqrt (2 * Real.pi) ∧
      0 < boExpectedImprovement hBest hBest std := by
  refine ⟨by rw [expectedImprovementAsWritten_eq, sub_self, max_self], ?_,
    boExpectedImprovement_pos_of_pos hBest hBest hstd⟩
  rw [boExpectedImprovement_def,
    ProbabilityTheory.expectedImprovement_eq_mul_unitExpectedImprovement hstd,
    ProbabilityTheory.standardizedImprovement_self,
    ProbabilityTheory.unitExpectedImprovement_zero, div_eq_mul_inv]

end Erratum5

/-! ### Erratum 6: Appendix A game Jacobian, VI non-uniqueness, and potential integral -/

section Erratum6

/-- Symmetric `6 × 6` Jacobian block `∇F` matching Appendix A over the ISO/microgrid variables
`(P^g, R^g, π^r, R^{up}, π^e, P^{ex})`, with quadratic diagonal `qG` on `P^g`, `0` on `R^g`,
off-diagonal `+tau` on `(π^r, R^{up})`, and off-diagonal `-tau` on `(π^e, P^{ex})`. -/
@[expose] def appendixAJacobian (qG tau : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then qG
    else if (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) then tau
    else if (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) then -tau
    else 0

/-- Definitional unfolding of `appendixAJacobian`. -/
theorem appendixAJacobian_def (qG tau : ℝ) :
    appendixAJacobian qG tau =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then qG
        else if (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) then tau
        else if (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) then -tau
        else 0 :=
  rfl

/-- Entrywise evaluation of `appendixAJacobian`. -/
@[simp, grind =]
theorem appendixAJacobian_apply (qG tau : ℝ) (i j : Fin 6) :
    appendixAJacobian qG tau i j =
      if i.1 = 0 ∧ j.1 = 0 then qG
      else if (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) then tau
      else if (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) then -tau
      else 0 :=
  rfl

/-- Affine game gradient map `F(x) = J *ᵥ x + c` on `EuclideanSpace ℝ (Fin 6)`. -/
@[expose] noncomputable def appendixAGameMap (qG tau : ℝ) (c : Fin 6 → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (appendixAJacobian qG tau *ᵥ x.ofLp + c)

/-- Definitional unfolding of `appendixAGameMap`. -/
theorem appendixAGameMap_def (qG tau : ℝ) (c : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    appendixAGameMap qG tau c x = WithLp.toLp 2 (appendixAJacobian qG tau *ᵥ x.ofLp + c) :=
  rfl

/-- Coordinatewise evaluation of `appendixAGameMap`. -/
@[simp, grind =]
theorem appendixAGameMap_apply (qG tau : ℝ) (c : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (i : Fin 6) :
    appendixAGameMap qG tau c x i = (appendixAJacobian qG tau *ᵥ x.ofLp) i + c i :=
  rfl

/-- Line-integral potential `θ(x) = (1/2) xᵀ J x + cᵀ x` for `appendixAGameMap`. -/
@[expose] noncomputable def appendixAPotential (qG tau : ℝ) (c : Fin 6 → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (appendixAJacobian qG tau *ᵥ x.ofLp)) + c ⬝ᵥ x.ofLp

/-- Definitional unfolding of `appendixAPotential`. -/
theorem appendixAPotential_def (qG tau : ℝ) (c : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    appendixAPotential qG tau c x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (appendixAJacobian qG tau *ᵥ x.ofLp)) + c ⬝ᵥ x.ofLp :=
  rfl

/-- Pointwise evaluation of `appendixAPotential`. -/
@[simp, grind =]
theorem appendixAPotential_apply (qG tau : ℝ) (c : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    appendixAPotential qG tau c x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (appendixAJacobian qG tau *ᵥ x.ofLp)) + c ⬝ᵥ x.ofLp :=
  rfl

/-- Symmetric unit hypercube `[-1, 1]^6` in `EuclideanSpace ℝ (Fin 6)`. -/
@[expose] def appendixASymBox : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | ∀ i : Fin 6, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `appendixASymBox`. -/
theorem appendixASymBox_def :
    appendixASymBox = {x : EuclideanSpace ℝ (Fin 6) | ∀ i : Fin 6, x i ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl

/-- Membership characterization for `appendixASymBox`. -/
@[grind =]
theorem mem_appendixASymBox_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ appendixASymBox ↔ ∀ i : Fin 6, x i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Compact convex nonnegative strategy box
`[0, 2] × [0, 2] × [0, 10] × [0, 2] × [0, 10] × [0, 1]` in `EuclideanSpace ℝ (Fin 6)`. -/
@[expose] def appendixABox : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2 ∧ x 2 ∈ Set.Icc (0 : ℝ) 10 ∧
    x 3 ∈ Set.Icc (0 : ℝ) 2 ∧ x 4 ∈ Set.Icc (0 : ℝ) 10 ∧ x 5 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `appendixABox`. -/
theorem appendixABox_def :
    appendixABox =
      {x : EuclideanSpace ℝ (Fin 6) |
        x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2 ∧ x 2 ∈ Set.Icc (0 : ℝ) 10 ∧
          x 3 ∈ Set.Icc (0 : ℝ) 2 ∧ x 4 ∈ Set.Icc (0 : ℝ) 10 ∧ x 5 ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `appendixABox`. -/
@[grind =]
theorem mem_appendixABox_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ appendixABox ↔
      x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2 ∧ x 2 ∈ Set.Icc (0 : ℝ) 10 ∧
        x 3 ∈ Set.Icc (0 : ℝ) 2 ∧ x 4 ∈ Set.Icc (0 : ℝ) 10 ∧ x 5 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

private lemma appendixAJacobian_isSymm (qG tau : ℝ) : (appendixAJacobian qG tau).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma appendixAJacobian_quadForm (qG tau : ℝ) (u : Fin 6 → ℝ) :
    u ⬝ᵥ (appendixAJacobian qG tau *ᵥ u) =
      qG * u 0 ^ 2 + 2 * tau * (u 2 * u 3 - u 4 * u 5) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, appendixAJacobian_apply]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod]
  norm_num
  ring

private lemma inner_appendixAGameMap_sub (qG tau : ℝ) (c : Fin 6 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (appendixAGameMap qG tau c x - appendixAGameMap qG tau c y) (x - y) =
      qG * (x 0 - y 0) ^ 2 +
        2 * tau * ((x 2 - y 2) * (x 3 - y 3) - (x 4 - y 4) * (x 5 - y 5)) := by
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply, appendixAGameMap_apply, RCLike.inner_apply, conj_trivial]
  simp only [Matrix.mulVec, dotProduct, appendixAJacobian_apply, Fin.sum_univ_six,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod]
  norm_num
  ring

/-- **Erratum 6a part 1 (`∇F` symmetric yet indefinite)**: `appendixAJacobian qG tau` is symmetric
for all `qG, tau : ℝ`, yet is not positive semidefinite whenever `0 < tau`, attaining `-2 * tau < 0`
at `v = ![0, 0, 1, -1, 0, 0]`. -/
theorem erratum6_jacobian_symm_not_posSemidef (qG : ℝ) {tau : ℝ} (htau : 0 < tau) :
    (appendixAJacobian qG tau).IsSymm ∧ ¬ (appendixAJacobian qG tau).PosSemidef := by
  refine ⟨appendixAJacobian_isSymm qG tau, fun hpsd ↦ ?_⟩
  let v : Fin 6 → ℝ := ![0, 0, 1, -1, 0, 0]
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hnonneg
  rw [appendixAJacobian_quadForm] at hnonneg
  simp [v] at hnonneg
  linarith

/-- **Erratum 6a part 2 (failure of operator monotonicity and potential convexity)**: on the
nonempty compact convex box `appendixASymBox` whenever `0 < tau`, `appendixAGameMap qG tau c` is
neither monotone nor strictly monotone, and `appendixAPotential qG tau c` fails `ConvexOn`
(`-tau < 0` at midpoint `0`). -/
theorem erratum6_gameMap_not_monotone_and_potential_nonconvex (qG : ℝ) {tau : ℝ} (htau : 0 < tau)
    (c : Fin 6 → ℝ) :
    ¬ GameTheory.IsMonotoneOperatorOn appendixASymBox (appendixAGameMap qG tau c) ∧
      ¬ GameTheory.IsStrictlyMonotoneOperatorOn appendixASymBox (appendixAGameMap qG tau c) ∧
      ¬ ConvexOn ℝ appendixASymBox (appendixAPotential qG tau c) := by
  let v : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 1, -1, 0, 0]
  have hvMem : v ∈ appendixASymBox := fun i ↦ by fin_cases i <;> simp [v]
  have hnvMem : (-v) ∈ appendixASymBox := fun i ↦ by fin_cases i <;> simp [v]
  have h0Mem : (0 : EuclideanSpace ℝ (Fin 6)) ∈ appendixASymBox := fun i ↦ by
    simp only [PiLp.zero_apply]; exact ⟨by norm_num, by norm_num⟩
  have hNotMono :
      ¬ GameTheory.IsMonotoneOperatorOn appendixASymBox (appendixAGameMap qG tau c) := by
    intro hm
    have hge := hm v hvMem 0 h0Mem
    rw [inner_appendixAGameMap_sub] at hge
    simp [v] at hge
    linarith
  have hNotStrict :
      ¬ GameTheory.IsStrictlyMonotoneOperatorOn
          appendixASymBox (appendixAGameMap qG tau c) :=
    fun hs ↦ hNotMono hs.isMonotoneOperatorOn
  have hNotConv : ¬ ConvexOn ℝ appendixASymBox (appendixAPotential qG tau c) := by
    intro hconv
    have hineq := hconv.2 hvMem hnvMem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by ext i; simp
    have h0 : appendixAPotential qG tau c 0 = 0 := by simp [appendixAPotential_apply]
    have hvVal : appendixAPotential qG tau c v = -tau + c ⬝ᵥ v.ofLp := by
      rw [appendixAPotential_apply, appendixAJacobian_quadForm]
      simp [v]
    have hnvVal : appendixAPotential qG tau c (-v) = -tau - c ⬝ᵥ v.ofLp := by
      rw [appendixAPotential_apply, appendixAJacobian_quadForm]
      simp [v, dotProduct]; ring
    rw [hmid, h0, hvVal, hnvVal] at hineq
    simp only [smul_eq_mul] at hineq
    linarith
  exact ⟨hNotMono, hNotStrict, hNotConv⟩

private lemma mem_Icc_convex {a b u v lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u ∈ Set.Icc lo hi) (hv : v ∈ Set.Icc lo hi) : a * u + b * v ∈ Set.Icc lo hi := by
  have h1 := mul_le_mul_of_nonneg_left hu.1 ha
  have h2 := mul_le_mul_of_nonneg_left hv.1 hb
  have h3 := mul_le_mul_of_nonneg_left hu.2 ha
  have h4 := mul_le_mul_of_nonneg_left hv.2 hb
  have hlo : a * lo + b * lo = lo := by rw [← add_mul, hab, one_mul]
  have hhi : a * hi + b * hi = hi := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith, by linarith⟩

/-- **Erratum 6b (non-uniqueness of `VI(K, F)` on a compact convex box)**: on the compact convex
box `appendixABox`, for ANY well-posed market `M` and unit/microgrid indices `(k, i)` with
`qG = 2 * M.genCostQuad k * M.dt`, `tau = M.dt`, and nonnegative marginal costs
`c = ![0, M.dt * M.genCostRes k, 0, M.dt * M.mgCostRes i, 0, 0]`, the variational inequality
`VI(appendixABox, appendixAGameMap qG tau c)` has distinct solutions `x₁ ≠ x₂`. -/
theorem erratum6_vi_nonuniqueness_on_compact_convex_box {M : MarketSpec} (hM : IsWellPosedMarket M)
    (k : Fin M.nK) (i : Fin M.nMG) :
    let qG : ℝ := 2 * M.genCostQuad k * M.dt
    let tau : ℝ := M.dt
    let c : Fin 6 → ℝ := ![0, M.dt * M.genCostRes k, 0, M.dt * M.mgCostRes i, 0, 0]
    IsCompact appendixABox ∧ Convex ℝ appendixABox ∧ appendixABox.Nonempty ∧
      ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 6), x₁ ≠ x₂ ∧
        GameTheory.IsVariationalInequalitySol appendixABox (appendixAGameMap qG tau c) x₁ ∧
        GameTheory.IsVariationalInequalitySol appendixABox (appendixAGameMap qG tau c) x₂ := by
  intro qG tau c
  rcases (isWellPosedMarket_iff M).mp hM with
    ⟨_, _, _, _, hdt, _, _, _, hGenRes, _, hMgRes, _⟩
  have hdt_nn : 0 ≤ M.dt := hdt.le
  let B : Fin 6 → Set ℝ := ![Set.Icc 0 2, Set.Icc 0 2, Set.Icc 0 10,
    Set.Icc 0 2, Set.Icc 0 10, Set.Icc 0 1]
  have hBoxEq : appendixABox = WithLp.toLp 2 '' Set.pi Set.univ B := by
    ext y
    constructor
    · intro hy
      refine ⟨y.ofLp, fun j _ ↦ ?_, rfl⟩
      fin_cases j
      · exact hy.1
      · exact hy.2.1
      · exact hy.2.2.1
      · exact hy.2.2.2.1
      · exact hy.2.2.2.2.1
      · exact hy.2.2.2.2.2
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu 0 trivial, hu 1 trivial, hu 2 trivial, hu 3 trivial, hu 4 trivial, hu 5 trivial⟩
  have hComp : IsCompact appendixABox := by
    rw [hBoxEq]
    refine (isCompact_univ_pi fun j ↦ ?_).image (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ))
    fin_cases j <;> exact isCompact_Icc
  have hConv : Convex ℝ appendixABox := fun x hx y hy a b ha hb hab ↦
    ⟨mem_Icc_convex ha hb hab hx.1 hy.1, mem_Icc_convex ha hb hab hx.2.1 hy.2.1,
     mem_Icc_convex ha hb hab hx.2.2.1 hy.2.2.1, mem_Icc_convex ha hb hab hx.2.2.2.1 hy.2.2.2.1,
     mem_Icc_convex ha hb hab hx.2.2.2.2.1 hy.2.2.2.2.1,
     mem_Icc_convex ha hb hab hx.2.2.2.2.2 hy.2.2.2.2.2⟩
  let x₁ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 0, 0, 0]
  let x₂ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 1, 0, 10, 1]
  have hx₁ : x₁ ∈ appendixABox := by simp [appendixABox, x₁]
  have hx₂ : x₂ ∈ appendixABox := by simp [appendixABox, x₂]
  have hne : x₁ ≠ x₂ := by
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 2) h
    norm_num [x₁, x₂] at h2
  have hVI₁ :
      GameTheory.IsVariationalInequalitySol appendixABox (appendixAGameMap qG tau c) x₁ := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨hx₁, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, appendixAGameMap_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, appendixAJacobian_apply, Fin.sum_univ_six,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod, x₁, c]
    norm_num
    have hProd1 : 0 ≤ M.dt * M.genCostRes k * y 1 :=
      mul_nonneg (mul_nonneg hdt_nn (hGenRes k)) hy.2.1.1
    have hProd3 : 0 ≤ M.dt * M.mgCostRes i * y 3 :=
      mul_nonneg (mul_nonneg hdt_nn (hMgRes i)) hy.2.2.2.1.1
    linarith
  have hVI₂ :
      GameTheory.IsVariationalInequalitySol appendixABox (appendixAGameMap qG tau c) x₂ := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨hx₂, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, appendixAGameMap_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, appendixAJacobian_apply, Fin.sum_univ_six,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod, x₂, c]
    norm_num
    have hProd1 : 0 ≤ M.dt * M.genCostRes k * y 1 :=
      mul_nonneg (mul_nonneg hdt_nn (hGenRes k)) hy.2.1.1
    have hProd3 : 0 ≤ (M.dt + M.dt * M.mgCostRes i) * y 3 :=
      mul_nonneg (add_nonneg hdt_nn (mul_nonneg hdt_nn (hMgRes i))) hy.2.2.2.1.1
    have hProd4 : 0 ≤ M.dt * (10 - y 4) :=
      mul_nonneg hdt_nn (sub_nonneg.mpr hy.2.2.2.2.1.2)
    have hProd5 : 0 ≤ 10 * M.dt * (1 - y 5) :=
      mul_nonneg (mul_nonneg (by norm_num) hdt_nn) (sub_nonneg.mpr hy.2.2.2.2.2.2)
    dsimp only [tau] at *
    linarith
  exact ⟨hComp, hConv, ⟨x₁, hx₁⟩, x₁, x₂, hne, hVI₁, hVI₂⟩

/-- **Erratum 6c line integral over `[0, 1]`**: integrating
`inner (appendixAGameMap qG tau c (γ • x)) x` from `0` to `1` yields
`appendixAPotential qG tau c x` identically. -/
theorem erratum6_line_integral_zero_one (qG tau : ℝ) (c : Fin 6 → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    (∫ γ in (0 : ℝ)..1, inner ℝ (appendixAGameMap qG tau c (γ • x)) x) =
      appendixAPotential qG tau c x := by
  let A : ℝ := qG * x 0 ^ 2 + 2 * tau * (x 2 * x 3 - x 4 * x 5)
  let B : ℝ := c ⬝ᵥ x.ofLp
  have hFun : (fun γ : ℝ ↦ inner ℝ (appendixAGameMap qG tau c (γ • x)) x) =
      fun γ ↦ A * γ + B := by
    ext γ
    rw [PiLp.inner_apply]
    simp only [appendixAGameMap_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct, appendixAJacobian_apply, Fin.sum_univ_six,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod, A, B]
    norm_num
    ring
  rw [hFun]
  have hInt1 : IntervalIntegrable (fun γ : ℝ ↦ A * γ) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun _ : ℝ ↦ B) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, appendixAPotential_apply,
    appendixAJacobian_quadForm]
  dsimp only [A, B]
  norm_num
  ring

/-- **Erratum 6c reversed limits (`∫_1^0`)**: the literal `∫_1^0` limit written in Appendix A
(`objective3`) negates the potential: `∫_1^0 = -(appendixAPotential qG tau c x)`. -/
theorem erratum6_line_integral_one_zero_neg (qG tau : ℝ) (c : Fin 6 → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    (∫ γ in (1 : ℝ)..0, inner ℝ (appendixAGameMap qG tau c (γ • x)) x) =
      -appendixAPotential qG tau c x := by
  rw [intervalIntegral.integral_symm 0 1, erratum6_line_integral_zero_one]

/-- **Erratum 6c linear-term coefficient error**: integrating an affine radial density
`γ ↦ a * γ + b` over `[0, 1]` yields `(1 / 2) * a + b` with coefficient `1` (not `1 / 2`) on the
constant gradient `b`, strictly disagreeing with `(1 / 2) * a + (1 / 2) * b` whenever `b ≠ 0`. -/
theorem erratum6_line_integral_linear_factor_error (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (∫ γ in (0 : ℝ)..1, (a * γ + b)) = (1 / 2 : ℝ) * a + b ∧
      (∫ γ in (0 : ℝ)..1, (a * γ + b)) ≠ (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by
  have hInt1 : IntervalIntegrable (fun γ : ℝ ↦ a * γ) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun _ : ℝ ↦ b) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hVal : (∫ γ in (0 : ℝ)..1, (a * γ + b)) = (1 / 2 : ℝ) * a + b := by
    rw [intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const]
    norm_num
    ring
  refine ⟨hVal, ?_⟩
  rw [hVal]
  intro heq
  apply hb
  linarith

/-- **Erratum 6c combined concrete discrepancy (`objective3`)**: on a well-posed market matching
Table I parameters (`genCostQuad = 1`, `genCostRes = 15`, `mgCostRes = 5`, `dt = 0.5`) at
`x = ![1, 1, 0, 1, 0, 0]`, the literal `∫_1^0` integral is strictly negative (`-10.25`), the
repaired `∫_0^1` integral is `10.25`, and both differ from the paper's `1/2`-scaled linear formula
(`5.25`); moreover at `xBilin = ![0, 0, 1, 1, 0, 0]` the bilinear term `tau * π^r * R^{up}`
survives in the line integral rather than vanishing. -/
theorem erratum6_appendix_potential_discrepancy :
    ∃ (M : MarketSpec) (k : Fin M.nK) (i : Fin M.nMG),
      IsWellPosedMarket M ∧
      let qG : ℝ := 2 * M.genCostQuad k * M.dt ^ 2
      let tau : ℝ := M.dt
      let c : Fin 6 → ℝ :=
        ![0, M.dt * M.genCostRes k, 0, M.dt * M.mgCostRes i, 0, 0]
      let x : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 1, 0, 1, 0, 0]
      let xBilin : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 1, 1, 0, 0]
      let paperHalfLinear : ℝ := M.genCostQuad k * (M.dt * x 0) ^ 2 +
        (1 / 2 : ℝ) * M.dt * M.genCostRes k * x 1 +
        (1 / 2 : ℝ) * M.dt * M.mgCostRes i * x 3
      (∫ γ in (1 : ℝ)..0, inner ℝ (appendixAGameMap qG tau c (γ • x)) x) < 0 ∧
        (∫ γ in (0 : ℝ)..1, inner ℝ (appendixAGameMap qG tau c (γ • x)) x) ≠ paperHalfLinear ∧
        (∫ γ in (0 : ℝ)..1, inner ℝ (appendixAGameMap qG tau c (γ • xBilin)) xBilin) =
          c 3 + tau := by
  refine ⟨table1Market, 0, 0, table1Market_wellPosed, ?_⟩
  dsimp only
  rw [erratum6_line_integral_one_zero_neg, erratum6_line_integral_zero_one,
    erratum6_line_integral_zero_one, appendixAPotential_apply, appendixAPotential_apply,
    appendixAJacobian_quadForm, appendixAJacobian_quadForm]
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_six]; norm_num
  · simp [dotProduct, Fin.sum_univ_six]; norm_num
  · simp [dotProduct, Fin.sum_univ_six]; ring

end Erratum6

end Papers.arxiv_2306_12644

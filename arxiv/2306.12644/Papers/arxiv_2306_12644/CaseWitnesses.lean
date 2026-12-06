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

public import PaperLib.Optimization.GameTheory.PotentialGame
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_12644.BayesianOpt
public import Papers.arxiv_2306_12644.BilevelKKT
public import Papers.arxiv_2306_12644.Defs
public import Papers.arxiv_2306_12644.PotentialGame
public import Papers.arxiv_2306_12644.VariationalGame

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_12644.RiskChance

/-!
# Non-Degenerate Three-Bus Market Case Witnesses for `arXiv:2306.12644`

Constructs a concrete, non-degenerate 3-bus, 2-line, 2-generator, 2-load, 2-microgrid, 2-period,
2-sample market (`threeBusMarket`) with a non-diagonal invertible reduced bus susceptance matrix
`threeBusBbus` and heterogeneous cost, VoLL, and forecast-error parameters, jointly verifying every
main predicate and theorem family under standard Lean axioms:

1. **Market well-posedness (`IsWellPosedMarket`)**: invertible non-diagonal `threeBusBbus`,
   heterogeneous parameters, and distinct nonzero empirical forecast error vectors.
2. **Solution 1 — Linear-DRO KKT, strong duality, CVaR/DRJCC, `ParamProgram`, and Big-$M$**:
   `threeBusISO`, `threeBusMG`, `threeBusCVaR`, `threeBusLinLL`, `threeBusLinDuals` satisfy
   `IsISOFeasible`, `IsCVaRRepaired`, `IsDRCCCompliant`, `IsDRJCCCompliant`,
   `IsMPECLinearDROKKT`, `IsMGPrimalOpt`, `isoObjective = mpecLinearDROObjective`, all five
   `mgLinearDROParamProgram` projections (`mpccProj`, `wdpProj`, `mdpProj`, `emdpProj`,
   `ldrProj`), and `bigMExact` at both active (`u = 0`) and interior slack (`u = 1`) pairs.
3. **Solution 2 — Repaired MPEC feasibility and objective linearization**: `threeBusISOAlt`,
   `threeBusMGAlt`, `threeBusDROAlt`, `threeBusMPECDualsAlt` satisfy `IsMPECKKTRepaired`,
   `IsCVaRRepaired`, `IsMPECFeasibleRepaired`, and `isoObjective = mpecObjectiveRepaired`.
4. **Variational inequality, QP, coupled-constraint GNE, and potential-game equilibria**: joint
   inhabitation of `dispatchQuadFeasibleSet`, `coupledGameBoxFeasibleSet`,
   `dispatchBoxFeasibleSet`, `dispatchCVaRBoxFeasibleSet`, `coupledGameCVaRBoxFeasibleSet`,
   `existsUnique_isVariationalInequalitySol_dispatchQuad`,
   `existsUnique_isQPPrimalOpt_dispatchQuad`, `exists_isVariationalInequalitySol_coupledGameBox`,
   `exists_isVariationalInequalitySol_coupledGameCVaRBox`,
   `exists_isNashEquilibriumOn_dispatch_of_compact`,
   `exists_isGeneralizedNashEquilibriumOn_coupledDispatchCVaRBox`,
   `exists_isGeneralizedNashEquilibriumOn_coupledGameCVaRBox`, and exact evaluation of
   `thetaIntegralRepaired_eq_thetaRepaired` and `coupledGameIntegral_eq_thetaRepaired`.
5. **Bayesian optimization surrogate, loop, and grid search**: `threeBusBOState` with nonempty
   history and nonzero out-of-sample errors, `IsWellPosedGaussianSurrogate`, training-site
   interpolation, unseen-site `0 < boPredVar` and `0 < boExpectedImprovement`,
   `IsBOAcquisitionMaximizer`, `boRecordSample` loss decrease, and grid-search endpoints.
-/

public section

namespace Papers.arxiv_2306_12644

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Non-degenerate three-bus market specification -/

section ThreeBusMarket

/-- Non-diagonal invertible `2 × 2` reduced bus susceptance matrix for the 3-bus network. -/
@[expose] def threeBusBbus : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a = b then (2 : ℝ) else -1

/-- Definitional unfolding of `threeBusBbus`. -/
theorem threeBusBbus_def :
    threeBusBbus = Matrix.of fun a b : Fin 2 ↦ if a = b then (2 : ℝ) else -1 := rfl

/-- Explicit inverse of `threeBusBbus`. -/
@[expose] noncomputable def threeBusBbusInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a = b then (2 / 3 : ℝ) else 1 / 3

/-- Definitional unfolding of `threeBusBbusInv`. -/
theorem threeBusBbusInv_def :
    threeBusBbusInv = Matrix.of fun a b ↦ if a = b then (2 / 3 : ℝ) else 1 / 3 := rfl

/-- Left-inverse identity `threeBusBbusInv * threeBusBbus = 1`. -/
theorem threeBusBbusInv_mul_threeBusBbus : threeBusBbusInv * threeBusBbus = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [threeBusBbusInv_def, threeBusBbus_def] <;> norm_num

/-- Right-inverse identity `threeBusBbus * threeBusBbusInv = 1`. -/
theorem threeBusBbus_mul_threeBusBbusInv : threeBusBbus * threeBusBbusInv = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [threeBusBbusInv_def, threeBusBbus_def] <;> norm_num

/-- Nonsingularity `IsUnit threeBusBbus`. -/
theorem isUnit_threeBusBbus : IsUnit threeBusBbus :=
  ⟨⟨threeBusBbus, threeBusBbusInv, threeBusBbus_mul_threeBusBbusInv,
    threeBusBbusInv_mul_threeBusBbus⟩, rfl⟩

/-- Exact inverse formula `threeBusBbus⁻¹ = threeBusBbusInv`. -/
theorem threeBusBbus_inv_eq : threeBusBbus⁻¹ = threeBusBbusInv :=
  Matrix.inv_eq_left_inv threeBusBbusInv_mul_threeBusBbus

/-- Concrete 3-bus, 2-line, 2-generator, 2-load, 2-microgrid, 2-period, 2-sample market
specification with heterogeneous cost, VoLL, and forecast-error parameters. -/
@[expose, reducible] noncomputable def threeBusMarket : MarketSpec where
  nB := 3
  nLN := 2
  nK := 2
  nJ := 2
  nMG := 2
  nT := 2
  nS := 2
  Bbus := threeBusBbus
  Bline := Matrix.of fun l b ↦
    if l.1 = 0 then (if b.1 = 0 then 1 else 0) else (if b.1 = 0 then 1 else -1)
  Cg := Matrix.of fun b k ↦ if b.1 = k.1 then 1 else 0
  Cl := Matrix.of fun b j ↦ if b.1 = j.1 then 1 else 0
  Cmg := Matrix.of fun b i ↦ if b.1 = i.1 + 1 then 1 else 0
  mgCostquad := fun i ↦ if i = 0 then 1 else 2
  mgCostRes := fun i ↦ if i = 0 then 5 else 6
  genCostQuad := fun k ↦ if k = 0 then 1 else 2
  genCostRes := fun k ↦ if k = 0 then 15 else 16
  voll := fun i ↦ if i = 0 then 1 else 2
  genCap := fun _ _ ↦ 10
  netLoad := fun _ _ ↦ 5
  mgNetLoad := fun _ _ ↦ 3
  resReq := fun _ ↦ 3
  lineLimit := fun _ ↦ 20
  psMin := 0
  psMax := 3
  gamma := 1 / 2
  rFupMax := 3 / 2
  dt := 1 / 2
  nu := 1 / 10
  epsJot := 1 / 5
  samples s :=
    if s = 0 then WithLp.toLp 1 (fun t ↦ if t = 0 then (-4 / 5 : ℝ) else 1 / 5)
    else WithLp.toLp 1 (fun t ↦ if t = 0 then (-1 / 5 : ℝ) else 3 / 5)

/-- `threeBusMarket` satisfies every standing condition in `IsWellPosedMarket`. -/
theorem isWellPosedMarket_threeBusMarket : IsWellPosedMarket threeBusMarket := by
  rw [isWellPosedMarket_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun i ↦ ?_, fun l ↦ by norm_num, isUnit_threeBusBbus⟩
  · fin_cases k <;> norm_num [threeBusMarket]
  · fin_cases k <;> norm_num [threeBusMarket]
  · fin_cases i <;> norm_num [threeBusMarket]
  · fin_cases i <;> norm_num [threeBusMarket]
  · fin_cases i <;> norm_num [threeBusMarket]

/-- Non-degeneracy checks confirming `threeBusMarket` has `nB = 3`, off-diagonal `Bbus`,
heterogeneous costs and VoLLs, and distinct nonzero empirical samples. -/
theorem threeBusMarket_nondegenerate :
    threeBusMarket.nB = 3 ∧ threeBusMarket.nMG = 2 ∧ threeBusMarket.nT = 2 ∧
      threeBusMarket.nS = 2 ∧
      threeBusMarket.Bbus (Fin.cast rfl (0 : Fin 2)) (Fin.cast rfl (1 : Fin 2)) ≠ 0 ∧
      threeBusMarket.mgCostquad 0 ≠ threeBusMarket.mgCostquad 1 ∧
      threeBusMarket.voll 0 ≠ threeBusMarket.voll 1 ∧
      threeBusMarket.samples 0 ≠ threeBusMarket.samples 1 ∧
      threeBusMarket.samples 0 ≠ 0 ∧ threeBusMarket.samples 1 ≠ 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [threeBusBbus_def]
  · norm_num [threeBusMarket]
  · norm_num [threeBusMarket]
  · intro h
    have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
    norm_num [threeBusMarket] at h0
  · intro h
    have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
    norm_num [threeBusMarket] at h0
  · intro h
    have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
    norm_num [threeBusMarket] at h0

end ThreeBusMarket

/-! ### 2. Solution 1: Linear-DRO KKT, DRJCC/CVaR, `ParamProgram`, and Big-$M$ -/

section SolutionOne

/-- Upper-level ISO schedule for Solution 1 on `threeBusMarket`. -/
@[expose]
noncomputable def threeBusISO : ISODecision threeBusMarket.nK threeBusMarket.nMG threeBusMarket.nT
    where
  Pg t _ := if t = 0 then (22 / 5 : ℝ) else 4
  Rg _ _ := 1
  piR i := if i = 0 then (27 / 5 : ℝ) else 34 / 5
  Rup _ t := if t = 0 then (6 / 5 : ℝ) else 1 / 2
  piE i := if i = 0 then (2 : ℝ) else 4
  Pex _ t := if t = 0 then (3 / 5 : ℝ) else 1

/-- Lower-level microgrid dispatch and bidding schedule for Solution 1 on `threeBusMarket`. -/
@[expose] noncomputable def threeBusMG : MGDecision threeBusMarket.nMG threeBusMarket.nT where
  Ps _ t := if t = 0 then (12 / 5 : ℝ) else 2
  piR := threeBusISO.piR
  Rup := threeBusISO.Rup
  piE := threeBusISO.piE
  Pex := threeBusISO.Pex

/-- Uniform Bonferroni individual risk budget `0.1 = epsJot / 2`. -/
@[expose] noncomputable def threeBusEpsInd : Fin threeBusMarket.nMG → ℝ := fun _ ↦ 1 / 10

/-- CVaR auxiliary certificate for `threeBusISO.Rup` under `threeBusEpsInd`. -/
@[expose] noncomputable def threeBusCVaR : CVaRAux threeBusMarket.nMG threeBusMarket.nS where
  etaU _ := -1
  lU _ := 3 / 5
  Wu _ _ := 0

/-- Exact linear-DRO dual-norm epigraph values `‖Δt R^{up}_i V_i‖_∞` for Solution 1. -/
@[expose] noncomputable def threeBusLinLL : Fin threeBusMarket.nMG → ℝ :=
  fun i ↦ (3 / 5 : ℝ) * threeBusMarket.voll i

/-- Linear-DRO KKT multipliers for Solution 1 on `threeBusMarket`. -/
@[expose]
noncomputable def threeBusLinDuals : LinearDRODuals threeBusMarket.nMG threeBusMarket.nT where
  muDroPos _ _ := 0
  muDroNeg _ t := if t = 0 then (1 / 10 : ℝ) else 0
  muPb i _ := -((1 / 2 : ℝ) * threeBusISO.piE i)
  muDnpl _ _ := 0
  muUppl _ _ := 0
  muDnrl _ _ := 0
  muUprl i t := if t = 0 then (2 / 5 : ℝ) * threeBusMarket.voll i else 0

private lemma lineFlow_threeBus_bound {pg rg : Fin 2 → Fin 2 → ℝ} {pex rup : Fin 2 → Fin 2 → ℝ}
    (hflow : ∀ t l,
      |((threeBusMarket.Bline * threeBusBbusInv).mulVec (dropSlack (mgInjection threeBusMarket
        ⟨pg, rg, 0, rup, 0, pex⟩ t))) l| ≤ threeBusMarket.lineLimit l)
    (t : Fin 2) (l : Fin 2) :
    |lineFlow threeBusMarket ⟨pg, rg, 0, rup, 0, pex⟩ t l| ≤ threeBusMarket.lineLimit l := by
  rw [lineFlow_def]
  change |((threeBusMarket.Bline * threeBusBbus⁻¹).mulVec
    (dropSlack (mgInjection threeBusMarket ⟨pg, rg, 0, rup, 0, pex⟩ t))) l| ≤ _
  rw [threeBusBbus_inv_eq]
  exact hflow t l

/-- Deterministic upper-level ISO feasibility of `threeBusISO` on `threeBusMarket`. -/
theorem isISODeterministicFeasible_threeBusISO :
    IsISODeterministicFeasible threeBusMarket threeBusISO := by
  rw [isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
    isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t k ↦ ?_, ⟨fun t k ↦ ?_, fun t k ↦ ?_⟩, fun t l ↦ ?_⟩
  · fin_cases t <;> simp [threeBusISO] <;> norm_num
  · fin_cases t <;> simp [threeBusISO] <;> norm_num
  · fin_cases t <;> fin_cases k <;> simp [threeBusISO] <;> norm_num
  · fin_cases t <;> fin_cases k <;> simp [threeBusISO] <;> norm_num
  · fin_cases t <;> fin_cases k <;> simp [threeBusISO]
  · rw [lineFlow_def]
    change |((threeBusMarket.Bline * threeBusBbus⁻¹).mulVec
      (dropSlack (mgInjection threeBusMarket threeBusISO t))) l| ≤ _
    rw [threeBusBbus_inv_eq]
    fin_cases t <;> fin_cases l <;>
      simp [mgInjection_def, dropSlack_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_two, threeBusISO, threeBusBbusInv_def] <;>
      norm_num

/-- Repaired CVaR feasibility of `threeBusISO.Rup` under `threeBusEpsInd` and `threeBusCVaR`. -/
theorem isCVaRRepaired_threeBusISO :
    IsCVaRRepaired threeBusMarket threeBusISO.Rup threeBusEpsInd threeBusCVaR := by
  rw [isCVaRRepaired_def]
  intro i
  have hnorm :
      ‖WithLp.toLp ⊤ (fun t : Fin threeBusMarket.nT ↦ threeBusMarket.dt * threeBusISO.Rup i t)‖ =
        3 / 5 := by
    rw [PiLp.norm_toLp]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun t ↦ by
        fin_cases t <;> simp [threeBusISO] <;> norm_num) ?_
    have h0 : (3 / 5 : ℝ) = ‖threeBusMarket.dt * threeBusISO.Rup i 0‖ := by
      simp [threeBusISO]; norm_num
    rw [h0]
    exact norm_le_pi_norm
      (fun t : Fin threeBusMarket.nT ↦ threeBusMarket.dt * threeBusISO.Rup i t) 0
  refine ⟨?_, fun s ↦ ?_, fun s ↦ by simp [threeBusCVaR], ?_⟩
  · fin_cases i <;> simp [threeBusCVaR, threeBusEpsInd] <;> norm_num
  · fin_cases i <;> fin_cases s <;>
      simp [threeBusCVaR, threeBusISO, Fin.sum_univ_two] <;> norm_num
  · rw [hnorm]; simp [threeBusCVaR]

/-- Individual DRCC, joint DRJCC, and full upper-level ISO feasibility of `threeBusISO`. -/
theorem isISOFeasible_and_drjcc_threeBusISO :
    (∀ i : Fin threeBusMarket.nMG,
        IsDRCCCompliant threeBusMarket i (threeBusISO.Rup i) (threeBusEpsInd i)) ∧
      IsDRJCCCompliant threeBusMarket threeBusISO.Rup ∧
      IsISOFeasible threeBusMarket threeBusISO := by
  have heps : ∀ i : Fin threeBusMarket.nMG, threeBusEpsInd i ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ↦ ⟨by norm_num [threeBusEpsInd], by norm_num [threeBusEpsInd]⟩
  have hsum : ∑ i : Fin threeBusMarket.nMG, threeBusEpsInd i ≤ threeBusMarket.epsJot := by
    simp [threeBusEpsInd]
    norm_num
  have hDRCC := isDRCCCompliant_of_isCVaRRepaired (by norm_num) (by norm_num) heps
    isCVaRRepaired_threeBusISO
  have hDRJCC := isDRJCCCompliant_of_isCVaRRepaired_bonferroni (by norm_num) (by norm_num)
    heps hsum isCVaRRepaired_threeBusISO
  exact ⟨hDRCC, hDRJCC,
    (isISOFeasible_iff _ _).mpr ⟨isISODeterministicFeasible_threeBusISO, hDRJCC⟩⟩

/-- Exact linear-DRO KKT verification for Solution 1 (`threeBusMG`, `threeBusLinLL`,
`threeBusLinDuals`). -/
theorem isMPECLinearDROKKT_threeBusMG :
    IsMPECLinearDROKKT threeBusMarket threeBusMG threeBusLinLL threeBusLinDuals := by
  rw [isMPECLinearDROKKT_def]
  intro i
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, fun t ↦ ?_, ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i <;> fin_cases t <;>
      simp [threeBusMG, threeBusLinDuals, threeBusISO] <;> norm_num
  · fin_cases i <;> fin_cases t <;>
      simp [threeBusMG, threeBusLinDuals, threeBusISO]
  · fin_cases i <;> fin_cases t <;>
      simp [threeBusMG, threeBusLinDuals, threeBusISO, Fin.sum_univ_two] <;> norm_num
  · fin_cases i <;> simp [threeBusLinDuals]
  · fin_cases i <;> fin_cases t <;> simp [threeBusMG, threeBusISO] <;> norm_num
  · exact mul_nonneg (by norm_num) (by fin_cases i <;> norm_num [threeBusMarket])
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;>
      simp [threeBusLinLL, threeBusMG, threeBusISO, threeBusLinDuals] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;>
      simp [threeBusLinLL, threeBusMG, threeBusISO, threeBusLinDuals] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;> simp [threeBusMG, threeBusLinDuals] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;> simp [threeBusMG, threeBusLinDuals] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;> simp [threeBusMG, threeBusISO, threeBusLinDuals] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;>
      simp [threeBusMG, threeBusISO, threeBusLinDuals] <;> norm_num

/-- Global two-stage DRO optimality `IsMGPrimalOpt`, objective linearization, and all five
`mgLinearDROParamProgram` strong-duality bilevel projections for Solution 1. -/
theorem isMGPrimalOpt_and_paramProgram_threeBusMG :
    (∀ i : Fin threeBusMarket.nMG, IsMGPrimalOpt threeBusMarket i threeBusMG) ∧
      isoObjective threeBusMarket threeBusISO =
        mpecLinearDROObjective threeBusMarket threeBusISO threeBusMG threeBusLinLL
          threeBusLinDuals ∧
      ∀ i : Fin threeBusMarket.nMG,
        let P := mgLinearDROParamProgram threeBusMarket i (threeBusMG.piR i) (threeBusMG.piE i)
        let y0 : EuclideanSpace ℝ (MGQPVar threeBusMarket.nT) :=
          WithLp.toLp 2 (mgQPVec (threeBusMG.Ps i) (threeBusMG.Pex i) (threeBusMG.Rup i)
            (threeBusLinLL i))
        () ∈ P.strongDualSet ∧ y0 ∈ P.followerResponse () ∧ ((), y0) ∈ P.mpccProj ∧
          ((), y0) ∈ P.wdpProj ∧ ((), y0) ∈ P.mdpProj ∧ ((), y0) ∈ P.emdpProj ∧
          ((), y0) ∈ P.ldrProj := by
  have hquad : ∀ i : Fin threeBusMarket.nMG, 0 ≤ threeBusMarket.mgCostquad i := fun i ↦ by
    fin_cases i <;> norm_num [threeBusMarket]
  have hLinOpt := isLinearDROPrimalOpt_of_isMPECLinearDROKKT threeBusMarket hquad
    isMPECLinearDROKKT_threeBusMG
  have hPrimal : ∀ i : Fin threeBusMarket.nMG, IsMGPrimalOpt threeBusMarket i threeBusMG := by
    intro i
    rw [isMGPrimalOpt_def]
    refine ⟨(hLinOpt i).1, fun Ps' Pex' Rup' hFeas' ↦ ?_⟩
    let lL' : ℝ := ‖WithLp.toLp ⊤ (fun t : Fin threeBusMarket.nT ↦
      threeBusMarket.dt * Rup' t * threeBusMarket.voll i)‖
    have hNorm :
        ‖WithLp.toLp ⊤ (fun t : Fin threeBusMarket.nT ↦
          threeBusMarket.dt * threeBusMG.Rup i t * threeBusMarket.voll i)‖ = threeBusLinLL i := by
      rw [PiLp.norm_toLp]
      refine le_antisymm
        ((pi_norm_le_iff_of_nonneg
          (mul_nonneg (by norm_num) (by fin_cases i <;> norm_num [threeBusMarket]))).mpr
            fun t ↦ by
          fin_cases i <;> fin_cases t <;>
            simp [threeBusMG, threeBusISO] <;> norm_num) ?_
      have h0 : threeBusLinLL i =
          ‖threeBusMarket.dt * threeBusMG.Rup i 0 * threeBusMarket.voll i‖ := by
        fin_cases i <;> simp [threeBusMG, threeBusISO, threeBusLinLL] <;> norm_num
      rw [h0]
      exact norm_le_pi_norm
        (fun t : Fin threeBusMarket.nT ↦
          threeBusMarket.dt * threeBusMG.Rup i t * threeBusMarket.voll i) 0
    have hEqL :
        mgObjectiveRepaired threeBusMarket i threeBusMG =
          mgLinearDROObj threeBusMarket i (threeBusMG.piR i) (threeBusMG.piE i)
            (threeBusMG.Ps i) (threeBusMG.Pex i) (threeBusMG.Rup i) (threeBusLinLL i) := by
      change mgObjComponents threeBusMarket i (threeBusMG.piR i) (threeBusMG.piE i)
        (threeBusMG.Ps i) (threeBusMG.Pex i) (threeBusMG.Rup i) = _
      rw [← mgLinearDROObj_eq_mgObjComponents (by norm_num) (by norm_num) i
        (threeBusMG.piR i) (threeBusMG.piE i) (threeBusMG.Ps i) (threeBusMG.Pex i)
        (threeBusMG.Rup i), hNorm]
    have hEqR :
        mgObjComponents threeBusMarket i (threeBusMG.piR i) (threeBusMG.piE i) Ps' Pex' Rup' =
          mgLinearDROObj threeBusMarket i (threeBusMG.piR i) (threeBusMG.piE i)
            Ps' Pex' Rup' lL' :=
      (mgLinearDROObj_eq_mgObjComponents (by norm_num) (by norm_num) i
        (threeBusMG.piR i) (threeBusMG.piE i) Ps' Pex' Rup').symm
    rw [hEqL, hEqR]
    exact (hLinOpt i).2.2 Ps' Pex' Rup' lL' hFeas' (by rw [isM2LinearDRO_iff])
  exact ⟨hPrimal,
    isoObjective_eq_mpecLinearDROObjective_of_isMPECLinearDROKKT threeBusMarket
      rfl rfl rfl rfl isMPECLinearDROKKT_threeBusMG,
    fun i ↦ isStrongDual_mgLinearDROParamProgram_of_isMPECLinearDROKKT threeBusMarket hquad
      isMPECLinearDROKKT_threeBusMG i⟩

/-- Exact Big-$M$ complementarity verification at both active (`u = 0`) and strictly slack (`u = 1`)
constraints of Solution 1 (`bigM = 1`). -/
theorem threeBus_bigMExact_active_and_slack :
    (∀ i : Fin threeBusMarket.nMG,
        bigMExact (threeBusLinLL i - threeBusMarket.dt * threeBusMG.Rup i 0 *
          threeBusMarket.voll i) (threeBusLinDuals.muDroNeg i 0) 1 0) ∧
      (∀ i : Fin threeBusMarket.nMG,
        bigMExact (threeBusMarket.gamma * threeBusMG.Ps i 1 - threeBusMG.Rup i 1)
          (threeBusLinDuals.muUprl i 1) 1 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [bigMExact_iff]
    fin_cases i <;> refine ⟨Optimization.isBinary_zero, ?_⟩ <;>
      simp [threeBusLinLL, threeBusMG, threeBusISO, threeBusLinDuals] <;> norm_num
  · rw [bigMExact_iff]
    fin_cases i <;> refine ⟨Optimization.isBinary_one, ?_⟩ <;>
      simp [threeBusMG, threeBusISO, threeBusLinDuals] <;> norm_num

end SolutionOne

/-! ### 3. Solution 2: Repaired single-level MPEC KKT and objective linearization -/

section SolutionTwo

/-- Upper-level ISO schedule for Solution 2 on `threeBusMarket`. -/
@[expose] noncomputable def threeBusISOAlt :
    ISODecision threeBusMarket.nK threeBusMarket.nMG threeBusMarket.nT where
  Pg t _ := if t = 0 then (79 / 20 : ℝ) else 4
  Rg _ _ := 1
  piR i := threeBusMarket.mgCostRes i + (3 / 25 : ℝ) * threeBusMarket.voll i
  Rup _ t := if t = 0 then (39 / 40 : ℝ) else 1
  piE i := 2 * threeBusMarket.mgCostquad i - (7 / 100 : ℝ) * threeBusMarket.voll i
  Pex _ t := if t = 0 then (21 / 20 : ℝ) else 1

/-- Lower-level microgrid dispatch and bidding schedule for Solution 2 on `threeBusMarket`. -/
@[expose] noncomputable def threeBusMGAlt : MGDecision threeBusMarket.nMG threeBusMarket.nT where
  Ps _ t := if t = 0 then (39 / 20 : ℝ) else 2
  piR := threeBusISOAlt.piR
  Rup := threeBusISOAlt.Rup
  piE := threeBusISOAlt.piE
  Pex := threeBusISOAlt.Pex

/-- Lower-level DRO auxiliary witness for Solution 2 (`etaL i = voll i`). -/
@[expose] noncomputable def threeBusDROAlt : DROAux threeBusMarket.nMG threeBusMarket.nS where
  lL i := (29 / 100 : ℝ) * threeBusMarket.voll i
  etaL i := threeBusMarket.voll i
  WL _ _ := 0

/-- Single-level MPEC dual multipliers for Solution 2 on `threeBusMarket`. -/
@[expose] noncomputable def threeBusMPECDualsAlt :
    MPECDuals threeBusMarket.nMG threeBusMarket.nT threeBusMarket.nS where
  muDro1 _ _ := 0
  muDro2 _ _ := 1 / 2
  muDro3 _ s := if s = 0 then (1 / 10 : ℝ) else 0
  muDro4 _ _ := 0
  muPb i _ := -((1 / 2 : ℝ) * threeBusISOAlt.piE i)
  muDnpl _ _ := 0
  muUppl _ _ := 0
  muDnrl _ _ := 0
  muUprl i t := (if t = 0 then (1 / 50 : ℝ) else 7 / 100) * threeBusMarket.voll i

/-- Deterministic upper-level ISO feasibility of `threeBusISOAlt` on `threeBusMarket`. -/
theorem isISODeterministicFeasible_threeBusISOAlt :
    IsISODeterministicFeasible threeBusMarket threeBusISOAlt := by
  rw [isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
    isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t k ↦ ?_, ⟨fun t k ↦ ?_, fun t k ↦ ?_⟩, fun t l ↦ ?_⟩
  · fin_cases t <;> simp [threeBusISOAlt] <;> norm_num
  · fin_cases t <;> simp [threeBusISOAlt] <;> norm_num
  · fin_cases t <;> fin_cases k <;> simp [threeBusISOAlt] <;> norm_num
  · fin_cases t <;> fin_cases k <;> simp [threeBusISOAlt] <;> norm_num
  · fin_cases t <;> fin_cases k <;> simp [threeBusISOAlt]
  · rw [lineFlow_def]
    change |((threeBusMarket.Bline * threeBusBbus⁻¹).mulVec
      (dropSlack (mgInjection threeBusMarket threeBusISOAlt t))) l| ≤ _
    rw [threeBusBbus_inv_eq]
    fin_cases t <;> fin_cases l <;>
      simp [mgInjection_def, dropSlack_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_two, threeBusISOAlt, threeBusBbusInv_def] <;>
      norm_num

/-- Repaired CVaR feasibility of `threeBusISOAlt.Rup` under `threeBusEpsInd` and `threeBusCVaR`. -/
theorem isCVaRRepaired_threeBusISOAlt :
    IsCVaRRepaired threeBusMarket threeBusISOAlt.Rup threeBusEpsInd threeBusCVaR := by
  rw [isCVaRRepaired_def]
  intro i
  have hnorm :
      ‖WithLp.toLp ⊤
          (fun t : Fin threeBusMarket.nT ↦ threeBusMarket.dt * threeBusISOAlt.Rup i t)‖ =
        1 / 2 := by
    rw [PiLp.norm_toLp]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun t ↦ by
        fin_cases t <;> norm_num [threeBusISOAlt]) ?_
    have h1 : (1 / 2 : ℝ) = ‖threeBusMarket.dt * threeBusISOAlt.Rup i 1‖ := by
      simp [threeBusISOAlt]
    rw [h1]
    exact norm_le_pi_norm
      (fun t : Fin threeBusMarket.nT ↦ threeBusMarket.dt * threeBusISOAlt.Rup i t) 1
  refine ⟨?_, fun s ↦ ?_, fun s ↦ by simp [threeBusCVaR], ?_⟩
  · fin_cases i <;> simp [threeBusCVaR, threeBusEpsInd] <;> norm_num
  · fin_cases i <;> fin_cases s <;>
      simp [threeBusCVaR, threeBusISOAlt, Fin.sum_univ_two] <;> norm_num
  · rw [hnorm]; simp [threeBusCVaR]; norm_num

/-- Exact repaired MPEC KKT verification for Solution 2 (`threeBusMGAlt`, `threeBusDROAlt`,
`threeBusMPECDualsAlt`). -/
theorem isMPECKKTRepaired_threeBusMGAlt :
    IsMPECKKTRepaired threeBusMarket threeBusMGAlt threeBusDROAlt threeBusMPECDualsAlt := by
  rw [isMPECKKTRepaired_def]
  intro i
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, fun s ↦ ?_, ?_, fun t ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i <;> fin_cases t <;>
      simp [threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt] <;> norm_num
  · fin_cases i <;> fin_cases t <;>
      simp [threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt]
  · fin_cases i <;> fin_cases t <;>
      simp [threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt] <;> norm_num
  · fin_cases i <;> simp [threeBusMPECDualsAlt]
  · fin_cases i <;> fin_cases s <;> simp [threeBusMPECDualsAlt]
  · fin_cases i <;> simp [threeBusMPECDualsAlt]
  · fin_cases i <;> fin_cases t <;> simp [threeBusMGAlt, threeBusISOAlt] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases s <;>
      simp [threeBusDROAlt, threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt,
        Fin.sum_univ_two] <;>
      norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases s <;> norm_num [threeBusDROAlt, threeBusMPECDualsAlt]
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases s <;>
      simp [threeBusDROAlt, threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt,
        Fin.sum_univ_two] <;>
      norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases s <;>
      simp [threeBusDROAlt, threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt,
        Fin.sum_univ_two] <;>
      norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;> simp [threeBusMGAlt, threeBusMPECDualsAlt] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;> simp [threeBusMGAlt, threeBusMPECDualsAlt] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;>
      simp [threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt] <;> norm_num
  · rw [isCompPair_iff]
    fin_cases i <;> fin_cases t <;>
      simp [threeBusMGAlt, threeBusISOAlt, threeBusMPECDualsAlt] <;> norm_num

/-- Combined repaired MPEC feasibility and exact objective linearization for Solution 2. -/
theorem isMPECFeasibleRepaired_and_obj_threeBusAlt :
    IsMPECFeasibleRepaired threeBusMarket threeBusEpsInd threeBusISOAlt threeBusMGAlt
        threeBusCVaR threeBusDROAlt threeBusMPECDualsAlt ∧
      isoObjective threeBusMarket threeBusISOAlt =
        mpecObjectiveRepaired threeBusMarket threeBusISOAlt threeBusMGAlt threeBusDROAlt
          threeBusMPECDualsAlt := by
  have hFeas :
      IsMPECFeasibleRepaired threeBusMarket threeBusEpsInd threeBusISOAlt threeBusMGAlt
        threeBusCVaR threeBusDROAlt threeBusMPECDualsAlt :=
    (isMPECFeasibleRepaired_def _ _ _ _ _ _ _).mpr
      ⟨isISODeterministicFeasible_threeBusISOAlt, isCVaRRepaired_threeBusISOAlt,
        rfl, rfl, rfl, rfl, isMPECKKTRepaired_threeBusMGAlt⟩
  exact ⟨hFeas, isoObjective_eq_mpecObjectiveRepaired_of_isMPECFeasibleRepaired _ hFeas⟩

end SolutionTwo

/-! ### 4. Variational inequality, QP, and potential-game witnesses on `threeBusMarket` -/

section GameWitnesses

/-- Physical dispatch vector `(P^g, P^s)` from Solution 1 on `threeBusMarket`. -/
@[expose] noncomputable def threeBusDispatchQuadPt :
    EuclideanSpace ℝ (DispatchQuadVar threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG) :=
  dispatchQuadVec threeBusISO.Pg threeBusMG.Ps

/-- Full primal dispatch-and-DRO vector `(P^g, R^g, P^{ex}, R^{up}, P^s, l^l)` from
Solution 1. -/
@[expose] noncomputable def threeBusDispatchPt :
    EuclideanSpace ℝ (DispatchVar threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG) :=
  dispatchVec threeBusISO.Pg threeBusISO.Rg threeBusISO.Pex threeBusISO.Rup threeBusMG.Ps
    threeBusLinLL

/-- Full coupled Stackelberg game vector `(P^g, R^g, P^{ex}, R^{up}, P^s, l^l, π^r, π^e)` from
Solution 1. -/
@[expose] noncomputable def threeBusCoupledPt :
    EuclideanSpace ℝ (CoupledGameVar threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG) :=
  coupledVec threeBusISO.Pg threeBusISO.Rg threeBusISO.piR threeBusISO.Rup threeBusISO.piE
    threeBusISO.Pex threeBusMG.Ps threeBusLinLL

/-- Membership of `threeBusDispatchQuadPt` in `dispatchQuadFeasibleSet`. -/
theorem mem_dispatchQuadFeasibleSet_threeBus :
    threeBusDispatchQuadPt ∈
      dispatchQuadFeasibleSet threeBusMarket threeBusISO.Rg threeBusISO.Rup := by
  have hres : IsReserveAdequate threeBusMarket ⟨0, threeBusISO.Rg, 0, threeBusISO.Rup, 0, 0⟩ := by
    rw [isReserveAdequate_iff]
    intro t
    fin_cases t <;> norm_num [threeBusISO]
  have hrg : ∀ t k, 0 ≤ threeBusISO.Rg t k := fun _ _ ↦ by simp [threeBusISO]
  have hrup : ∀ i t, 0 ≤ threeBusISO.Rup i t := fun i t ↦ by
    fin_cases t <;> norm_num [threeBusISO]
  rw [mem_dispatchQuadFeasibleSet_iff threeBusMarket threeBusISO.Rg threeBusISO.Rup hres hrg hrup]
  have hPexEq :
      (fun i t ↦ threeBusMarket.mgNetLoad t i - dispatchQuadPs threeBusDispatchQuadPt i t) =
        threeBusISO.Pex := by
    ext i t
    dsimp [threeBusDispatchQuadPt]
    fin_cases t <;> simp [threeBusMG, threeBusISO] <;> norm_num
  have hPexAt : ∀ i t,
      threeBusMarket.mgNetLoad t i - dispatchQuadPs threeBusDispatchQuadPt i t =
        threeBusISO.Pex i t := fun i t ↦ congrFun (congrFun hPexEq i) t
  have hPgEq : dispatchQuadPg threeBusDispatchQuadPt = threeBusISO.Pg := by
    ext t k
    exact dispatchQuadPg_vec _ _ t k
  have hPgAt : ∀ t k, dispatchQuadPg threeBusDispatchQuadPt t k = threeBusISO.Pg t k :=
    fun t k ↦ congrFun (congrFun hPgEq t) k
  have hDet := isISODeterministicFeasible_threeBusISO
  rw [isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
    isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff] at hDet
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
      isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff]
    refine ⟨fun t ↦ ?_, hDet.2.1, fun t k ↦ ?_, ⟨fun t k ↦ ?_, hDet.2.2.2.1.2⟩, fun t l ↦ ?_⟩
    · simp_rw [hPgAt, hPexAt]; exact hDet.1 t
    · simp_rw [hPgAt]; exact hDet.2.2.1 t k
    · simp_rw [hPgAt]; exact hDet.2.2.2.1.1 t k
    · rw [hPgEq, hPexEq]
      exact lineFlow_threeBus_bound (fun t' l' ↦ by
        fin_cases t' <;> fin_cases l' <;>
          simp [mgInjection_def, dropSlack_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
            Fin.sum_univ_two, threeBusISO, threeBusBbusInv_def] <;>
          norm_num) t l
  · rw [isMGLowerFeasible_iff]
    refine ⟨fun _ ↦ by ring, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp [threeBusDispatchQuadPt]
      fin_cases t <;> simp [threeBusMG] <;> norm_num
    · dsimp [threeBusDispatchQuadPt]
      fin_cases t <;> simp [threeBusMG, threeBusISO] <;> norm_num

/-- Physical dispatch VI equilibrium uniqueness, QP minimizer uniqueness, and positive strong
monotonicity modulus on `threeBusMarket`. -/
theorem dispatchQuad_unique_vi_and_qp_threeBus :
    0 < dispatchQuadModulus threeBusMarket ∧
      (∃! vStar, GameTheory.IsVariationalInequalitySol
        (dispatchQuadFeasibleSet threeBusMarket threeBusISO.Rg threeBusISO.Rup)
        (dispatchQuadMap threeBusMarket 0) vStar) ∧
      ∃! p, Optimization.IsQPPrimalOpt (dispatchQuadHessian threeBusMarket) 0
        (dispatchQuadMat threeBusMarket)
        (dispatchQuadRHS threeBusMarket threeBusISO.Rg threeBusISO.Rup) p := by
  have hgen : ∀ k : Fin threeBusMarket.nK, 0 < threeBusMarket.genCostQuad k := fun k ↦ by
    fin_cases k <;> norm_num [threeBusMarket]
  have hmg : ∀ i : Fin threeBusMarket.nMG, 0 < threeBusMarket.mgCostquad i := fun i ↦ by
    fin_cases i <;> norm_num [threeBusMarket]
  have hne : (dispatchQuadFeasibleSet threeBusMarket threeBusISO.Rg threeBusISO.Rup).Nonempty :=
    ⟨threeBusDispatchQuadPt, mem_dispatchQuadFeasibleSet_threeBus⟩
  exact ⟨dispatchQuadModulus_pos threeBusMarket (by norm_num) hgen hmg,
    existsUnique_isVariationalInequalitySol_dispatchQuad threeBusMarket (by norm_num) hgen hmg
      threeBusISO.Rg threeBusISO.Rup 0 hne,
    existsUnique_isQPPrimalOpt_dispatchQuad threeBusMarket (by norm_num) hgen hmg
      threeBusISO.Rg threeBusISO.Rup 0 hne⟩

/-- Membership of `threeBusDispatchPt` in `dispatchBoxFeasibleSet threeBusMarket 2` and of
`threeBusCoupledPt` in `coupledGameBoxFeasibleSet threeBusMarket 2 0 10 0 10`. -/
theorem mem_dispatchBox_and_coupledGameBox_threeBus :
    threeBusDispatchPt ∈ dispatchBoxFeasibleSet threeBusMarket 2 ∧
      threeBusCoupledPt ∈ coupledGameBoxFeasibleSet threeBusMarket 2 0 10 0 10 := by
  have hiso : IsISODeterministicFeasible threeBusMarket
      ⟨threeBusISO.Pg, threeBusISO.Rg, 0, threeBusISO.Rup, 0, threeBusISO.Pex⟩ := by
    have hDet := isISODeterministicFeasible_threeBusISO
    rw [isISODeterministicFeasible_iff] at hDet ⊢
    exact ⟨hDet.1, hDet.2.1, hDet.2.2.1, hDet.2.2.2.1, fun t l ↦
      lineFlow_threeBus_bound (fun t' l' ↦ by
        fin_cases t' <;> fin_cases l' <;>
          simp [mgInjection_def, dropSlack_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
            Fin.sum_univ_two, threeBusISO, threeBusBbusInv_def] <;>
          norm_num) t l⟩
  have hdisp : threeBusDispatchPt ∈ dispatchFeasibleSet threeBusMarket := by
    rw [mem_dispatchFeasibleSet_iff, isDispatchFeasible_iff]
    simp only [threeBusDispatchPt, dispatchVec_apply_pg, dispatchVec_apply_rg,
      dispatchVec_apply_pex, dispatchVec_apply_rup, dispatchVec_apply_ps, dispatchVec_apply_lL]
    refine ⟨hiso, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [isMGLowerFeasible_iff]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · fin_cases t <;> simp [threeBusISO, threeBusMG] <;> norm_num
      · fin_cases t <;> simp [threeBusMG] <;> norm_num
      · fin_cases t <;> simp [threeBusISO, threeBusMG] <;> norm_num
    · rw [isM2LinearDRO_iff, PiLp.norm_toLp]
      refine (pi_norm_le_iff_of_nonneg (by fin_cases i <;> norm_num [threeBusLinLL])).mpr
        fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i <;> fin_cases t <;> simp [threeBusLinLL, threeBusISO] <;> norm_num
  have hboxD : threeBusDispatchPt ∈ dispatchBoxFeasibleSet threeBusMarket 2 := by
    rw [mem_dispatchBoxFeasibleSet_iff]
    refine ⟨hdisp, fun i ↦ ?_⟩
    fin_cases i <;> simp [threeBusDispatchPt, threeBusLinLL] <;> norm_num
  have hcoupled : threeBusCoupledPt ∈ coupledGameFeasibleSet threeBusMarket := by
    rw [mem_coupledGameFeasibleSet_iff]
    have heq : coupledToDispatchLM threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG
        threeBusCoupledPt = threeBusDispatchPt := by
      ext d
      simp only [coupledToDispatchLM_apply, threeBusCoupledPt, coupledVec_apply_dispatch,
        threeBusDispatchPt]
    rwa [heq]
  have hboxC : threeBusCoupledPt ∈ coupledGameBoxFeasibleSet threeBusMarket 2 0 10 0 10 := by
    rw [mem_coupledGameBoxFeasibleSet_iff]
    refine ⟨hcoupled, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [threeBusCoupledPt, threeBusLinLL] <;> norm_num
    · fin_cases i <;> simp [threeBusCoupledPt, threeBusISO] <;> norm_num
    · fin_cases i <;> simp [threeBusCoupledPt, threeBusISO] <;> norm_num
  exact ⟨hboxD, hboxC⟩

/-- Coupled-game monotonicity, Hartman–Stampacchia VI equilibrium existence on `threeBusMarket`,
exact potential-game Nash equilibrium on bounded dispatch boxes, and line-integral identity
`coupledGameIntegral = thetaIntegralRepaired = thetaRepaired`. -/
theorem coupledGame_potential_and_integral_threeBus :
    GameTheory.IsMonotoneOperatorOn
        (coupledGameBoxFeasibleSet threeBusMarket 2 0 10 0 10)
        (coupledGameMap threeBusMarket) ∧
      (∃ xStar, GameTheory.IsVariationalInequalitySol
        (coupledGameBoxFeasibleSet threeBusMarket 2 0 10 0 10)
        (coupledGameMap threeBusMarket) xStar) ∧
      thetaIntegralRepaired threeBusMarket threeBusDispatchPt =
        thetaRepaired threeBusMarket threeBusDispatchPt ∧
      coupledGameIntegral threeBusMarket threeBusCoupledPt =
        thetaRepaired threeBusMarket threeBusDispatchPt ∧
      (let S : ∀ p : DispatchPlayer threeBusMarket.nMG,
          Set (DispatchStrategy threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG p) :=
        fun p ↦ match p with
          | Sum.inl () => {pg | ∀ t k, pg t k ∈ Set.Icc (0 : ℝ) 10}
          | Sum.inr _ => {ps | ∀ t, ps t ∈ Set.Icc (0 : ℝ) 3}
        ∃ eqPt, GameTheory.IsNashEquilibriumOn S (dispatchPayoff threeBusMarket threeBusISO.piE)
          eqPt) := by
  have hgen : ∀ k : Fin threeBusMarket.nK, 0 ≤ threeBusMarket.genCostQuad k := fun k ↦ by
    fin_cases k <;> norm_num [threeBusMarket]
  have hmg : ∀ i : Fin threeBusMarket.nMG, 0 ≤ threeBusMarket.mgCostquad i := fun i ↦ by
    fin_cases i <;> norm_num [threeBusMarket]
  have hMono := isMonotoneOperatorOn_coupledGameMap threeBusMarket hgen hmg
    (coupledGameBoxFeasibleSet threeBusMarket 2 0 10 0 10)
  have hVI := exists_isVariationalInequalitySol_coupledGameBox threeBusMarket (by norm_num)
    2 0 10 0 10 ⟨threeBusCoupledPt, mem_dispatchBox_and_coupledGameBox_threeBus.2⟩
  have hProj :
      coupledToDispatchLM threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG
        threeBusCoupledPt = threeBusDispatchPt := by
    ext d
    simp only [coupledToDispatchLM_apply, threeBusCoupledPt, coupledVec_apply_dispatch,
      threeBusDispatchPt]
  have hCoupInt :
      coupledGameIntegral threeBusMarket threeBusCoupledPt =
        thetaRepaired threeBusMarket threeBusDispatchPt := by
    rw [coupledGameIntegral_eq_thetaRepaired, hProj]
  refine ⟨hMono, hVI, thetaIntegralRepaired_eq_thetaRepaired threeBusMarket threeBusDispatchPt,
    hCoupInt, ?_⟩
  intro S
  let topInst : ∀ p : DispatchPlayer threeBusMarket.nMG,
      TopologicalSpace
        (DispatchStrategy threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG p) :=
    fun p ↦ match p with
      | Sum.inl () => Pi.topologicalSpace
      | Sum.inr _ => Pi.topologicalSpace
  have hNash := @exists_isNashEquilibriumOn_dispatch_of_compact threeBusMarket threeBusISO.piE S
    topInst
    (fun p ↦ by
      rcases p with ⟨⟩ | i
      · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
      · exact ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩)
    (fun p ↦ by
      rcases p with ⟨⟩ | i
      · change IsCompact {pg : Fin 2 → Fin 2 → ℝ | ∀ t k, pg t k ∈ Set.Icc (0 : ℝ) 10}
        rw [show {pg : Fin 2 → Fin 2 → ℝ | ∀ t k, pg t k ∈ Set.Icc (0 : ℝ) 10} =
            (Equiv.curry (Fin 2) (Fin 2) ℝ) '' Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 10) by
          ext pg
          constructor
          · intro hpg
            exact ⟨fun p ↦ pg p.1 p.2, fun p _ ↦ hpg p.1 p.2, rfl⟩
          · rintro ⟨f, hf, rfl⟩ t k
            exact hf (t, k) trivial]
        refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).image ?_
        change Continuous (fun f : (Fin 2 × Fin 2) → ℝ ↦ fun t k ↦ f (t, k))
        exact continuous_pi fun t ↦ continuous_pi fun k ↦ continuous_apply (t, k)
      · change IsCompact {ps : Fin 2 → ℝ | ∀ t, ps t ∈ Set.Icc (0 : ℝ) 3}
        rw [show {ps : Fin 2 → ℝ | ∀ t, ps t ∈ Set.Icc (0 : ℝ) 3} =
            Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 3) by
          ext ps
          simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]]
        exact isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (by
      rw [show dispatchPotential threeBusMarket threeBusISO.piE =
          fun x : ∀ q, DispatchStrategy threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG q ↦
            -(∑ t, ∑ k, threeBusMarket.genCostQuad k *
                (threeBusMarket.dt * x (Sum.inl ()) t k) ^ 2) -
              ∑ i, ∑ t, (threeBusMarket.mgCostquad i * (threeBusMarket.dt * x (Sum.inr i) t) ^ 2 -
                threeBusMarket.dt * threeBusISO.piE i * x (Sum.inr i) t) from
          funext (dispatchPotential_def threeBusMarket threeBusISO.piE)]
      have hInl : Continuous fun x : ∀ q,
          DispatchStrategy threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG q ↦
          (x (Sum.inl ()) : Fin 2 → Fin 2 → ℝ) := continuous_apply (Sum.inl ())
      have hInr : ∀ i : Fin threeBusMarket.nMG, Continuous fun x : ∀ q,
          DispatchStrategy threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG q ↦
          (x (Sum.inr i) : Fin 2 → ℝ) := fun i ↦ continuous_apply (Sum.inr i)
      refine Continuous.continuousOn ?_
      refine Continuous.sub
        (Continuous.neg (continuous_finsetSum _ fun t _ ↦ continuous_finsetSum _ fun k _ ↦
          continuous_const.mul ((continuous_const.mul
            ((continuous_apply k).comp ((continuous_apply t).comp hInl))).pow 2)))
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun t _ ↦
          (continuous_const.mul ((continuous_const.mul
            ((continuous_apply t).comp (hInr i))).pow 2)).sub
            (continuous_const.mul ((continuous_apply t).comp (hInr i)))))
  exact ⟨hNash.choose, hNash.choose_spec.1⟩

/-- Exact evaluation of the coupled game map `coupledGameMap` at `threeBusCoupledPt` in
price-reserve, price-energy, and thermal-generation coordinates. -/
theorem coupledGameMap_eval_threeBusCoupledPt :
    coupledGameMap threeBusMarket threeBusCoupledPt (Sum.inr (Sum.inl 0)) = 17 / 20 ∧
      coupledGameMap threeBusMarket threeBusCoupledPt (Sum.inr (Sum.inr 0)) = -(4 / 5) ∧
      coupledGameMap threeBusMarket threeBusCoupledPt (Sum.inl (.pg 0 1)) = 22 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coupledGameMap_apply_piR, Fin.sum_univ_two]
    simp only [threeBusCoupledPt, coupledVec_apply_dispatch, dispatchVec_apply_rup]
    dsimp [threeBusMarket, threeBusISO]
    norm_num
  · rw [coupledGameMap_apply_piE, Fin.sum_univ_two]
    simp only [threeBusCoupledPt, coupledVec_apply_dispatch, dispatchVec_apply_pex]
    dsimp [threeBusMarket, threeBusISO]
    norm_num
  · rw [coupledGameMap_apply_pg]
    simp only [threeBusCoupledPt, coupledVec_apply_dispatch, dispatchVec_apply_pg]
    dsimp [threeBusMarket, threeBusISO]
    norm_num

/-- Membership of `threeBusDispatchPt` and `threeBusCoupledPt` in the Appendix A CVaR-constrained
feasible boxes `dispatchCVaRBoxFeasibleSet` and `coupledGameCVaRBoxFeasibleSet`, together with
coupled-game VI existence (`IsISOFeasible` + `IsDRCCCompliant`), primal coupled-constraint GNE
existence, and full coupled Stackelberg/GNEP equilibrium existence on `threeBusMarket`. -/
theorem cvarBox_and_coupledGNE_threeBus :
    threeBusDispatchPt ∈ dispatchCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2 ∧
      threeBusCoupledPt ∈
        coupledGameCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2 0 10 0 10 ∧
      (∃ xStar, GameTheory.IsVariationalInequalitySol
          (coupledGameCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2 0 10 0 10)
          (coupledGameMap threeBusMarket) xStar ∧
        IsISOFeasible threeBusMarket
          ⟨fun t k ↦ xStar (Sum.inl (.pg t k)), fun t k ↦ xStar (Sum.inl (.rg t k)),
           fun i ↦ xStar (Sum.inr (Sum.inl i)), fun i t ↦ xStar (Sum.inl (.rup i t)),
           fun i ↦ xStar (Sum.inr (Sum.inr i)), fun i t ↦ xStar (Sum.inl (.pex i t))⟩ ∧
        ∀ i : Fin threeBusMarket.nMG,
          IsDRCCCompliant threeBusMarket i (fun t ↦ xStar (Sum.inl (.rup i t)))
            (threeBusEpsInd i)) ∧
      (∃ xGNE, IsGeneralizedNashEquilibriumOn
        (coupledDispatchVec ⁻¹' dispatchCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2)
        (coupledDispatchPayoff threeBusMarket) xGNE) ∧
      (∃ xFullGNE, IsGeneralizedNashEquilibriumOn
        (fullGameToCoupledVec ⁻¹'
          coupledGameCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2 0 10 0 10)
        (coupledGamePayoff threeBusMarket) xFullGNE) := by
  have hBase := mem_dispatchBox_and_coupledGameBox_threeBus
  have hMemD : threeBusDispatchPt ∈ dispatchCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2 := by
    rw [mem_dispatchCVaRBoxFeasibleSet_iff, mem_dispatchCVaRFeasibleSet_iff,
      isDispatchCVaRFeasible_iff]
    have hB := (mem_dispatchBoxFeasibleSet_iff threeBusMarket 2).mp hBase.1
    refine ⟨⟨(mem_dispatchFeasibleSet_iff threeBusMarket).mp hB.1, threeBusCVaR, ?_⟩, hB.2⟩
    simpa [threeBusDispatchPt] using isCVaRRepaired_threeBusISO
  have hMemC :
      threeBusCoupledPt ∈
        coupledGameCVaRBoxFeasibleSet threeBusMarket threeBusEpsInd 2 0 10 0 10 := by
    rw [mem_coupledGameCVaRBoxFeasibleSet_iff, mem_coupledGameCVaRFeasibleSet_iff]
    have hB := (mem_coupledGameBoxFeasibleSet_iff threeBusMarket 2 0 10 0 10).mp hBase.2
    have heq : coupledToDispatchLM threeBusMarket.nT threeBusMarket.nK threeBusMarket.nMG
        threeBusCoupledPt = threeBusDispatchPt := by
      ext d
      simp only [coupledToDispatchLM_apply, threeBusCoupledPt, coupledVec_apply_dispatch,
        threeBusDispatchPt]
    rw [heq]
    exact ⟨hMemD.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩
  have hepsIoc : ∀ i : Fin threeBusMarket.nMG, threeBusEpsInd i ∈ Set.Ioc (0 : ℝ) 1 :=
    fun _ ↦ ⟨by norm_num [threeBusEpsInd], by norm_num [threeBusEpsInd]⟩
  have hepsIoo : ∀ i : Fin threeBusMarket.nMG, threeBusEpsInd i ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ↦ ⟨by norm_num [threeBusEpsInd], by norm_num [threeBusEpsInd]⟩
  have hsum : ∑ i : Fin threeBusMarket.nMG, threeBusEpsInd i ≤ threeBusMarket.epsJot := by
    simp [threeBusEpsInd]
    norm_num
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_coupledGameCVaRBox threeBusMarket
    (by norm_num) (by norm_num) hepsIoc (by norm_num) 2 0 10 0 10 ⟨threeBusCoupledPt, hMemC⟩
  have hxIso := isISOFeasible_of_mem_coupledGameCVaRFeasibleSet threeBusMarket (by norm_num)
    (by norm_num) hepsIoo hsum
    ((mem_coupledGameCVaRBoxFeasibleSet_iff threeBusMarket threeBusEpsInd 2 0 10 0 10).mp
      hxStar.1).1
  have hgen : ∀ k : Fin threeBusMarket.nK, 0 ≤ threeBusMarket.genCostQuad k := fun k ↦ by
    fin_cases k <;> norm_num [threeBusMarket]
  have hmg : ∀ i : Fin threeBusMarket.nMG, 0 ≤ threeBusMarket.mgCostquad i := fun i ↦ by
    fin_cases i <;> norm_num [threeBusMarket]
  have hGNE := exists_isGeneralizedNashEquilibriumOn_coupledDispatchCVaRBox threeBusMarket
    (by norm_num) (by norm_num) hepsIoc (by norm_num) 2 ⟨threeBusDispatchPt, hMemD⟩
  have hFullGNE := exists_isGeneralizedNashEquilibriumOn_coupledGameCVaRBox threeBusMarket
    (by norm_num) (by norm_num) hepsIoc (by norm_num) hgen hmg 2 0 10 0 10
    ⟨threeBusCoupledPt, hMemC⟩
  exact ⟨hMemD, hMemC, ⟨xStar, hxStar, hxIso⟩, hGNE, hFullGNE⟩

end GameWitnesses

/-! ### 5. Bayesian optimization state, GP surrogate, EI, and grid search on `threeBusMarket` -/

section BayesianOptWitness

/-- Concrete `BayesianOptState` on `threeBusMarket` with nonempty exploration history, 5 nonzero
out-of-sample forecast-error vectors, `nIT = 20`, and `nSch = 20`. -/
@[expose] noncomputable def threeBusBOState :
    BayesianOptState threeBusMarket.nMG threeBusMarket.nT 5 where
  history :=
    [(fun i ↦ if i = 0 then (3 / 20 : ℝ) else 3 / 25, (1 / 5 : ℝ)),
      (fun _ ↦ (1 / 10 : ℝ), (1 / 2 : ℝ))]
  osSamples s :=
    if s = 0 then WithLp.toLp 1 (fun t ↦ if t = 0 then (3 : ℝ) else 0)
    else if s = 1 then WithLp.toLp 1 (fun _ ↦ (1 : ℝ))
    else if s = 2 then WithLp.toLp 1 (fun t ↦ if t = 0 then (-1 : ℝ) else 1)
    else if s = 3 then WithLp.toLp 1 (fun _ ↦ (1 / 2 : ℝ))
    else WithLp.toLp 1 (fun t ↦ if t = 0 then (0 : ℝ) else -1)
  nIT := 20
  nSch := 20

private noncomputable def threeBusInnerKernel (x y : Fin threeBusMarket.nMG → ℝ) : ℝ :=
  ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ

private lemma threeBusInnerGram_posDef :
    (boGramMatrix threeBusInnerKernel ![
      (fun _ ↦ (1 / 10 : ℝ) : Fin 2 → ℝ),
      (fun i ↦ if i = 0 then (3 / 20 : ℝ) else 3 / 25)]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun i j ↦ by
      simp [boGramMatrix_apply, threeBusInnerKernel, real_inner_comm])
    fun v hv ↦ ?_
  have hQuad :
      star v ⬝ᵥ (boGramMatrix threeBusInnerKernel ![
          (fun _ ↦ (1 / 10 : ℝ) : Fin 2 → ℝ),
          (fun i ↦ if i = 0 then (3 / 20 : ℝ) else 3 / 25)] *ᵥ v) =
        (v 0 * (1 / 10 : ℝ) + v 1 * (3 / 20 : ℝ)) ^ 2 +
          (v 0 * (1 / 10 : ℝ) + v 1 * (3 / 25 : ℝ)) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, boGramMatrix_apply,
      threeBusInnerKernel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  have hvNe : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hZero
    push Not at hZero
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hZero.1; exact hZero.2])
  rw [hQuad]
  by_contra hLe
  push Not at hLe
  have hA0 : v 0 * (1 / 10 : ℝ) + v 1 * (3 / 20 : ℝ) = 0 := by
    nlinarith [sq_nonneg (v 0 * (1 / 10 : ℝ) + v 1 * (3 / 20 : ℝ)),
      sq_nonneg (v 0 * (1 / 10 : ℝ) + v 1 * (3 / 25 : ℝ))]
  have hB0 : v 0 * (1 / 10 : ℝ) + v 1 * (3 / 25 : ℝ) = 0 := by
    nlinarith [sq_nonneg (v 0 * (1 / 10 : ℝ) + v 1 * (3 / 20 : ℝ)),
      sq_nonneg (v 0 * (1 / 10 : ℝ) + v 1 * (3 / 25 : ℝ))]
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  rcases hvNe with h | h <;> exact h (by assumption)

/-- Joint Bayesian optimization witness on `threeBusMarket` and `threeBusBOState`: exact target
out-of-sample violation rate (`1/5 = 0.2`, `boEvalFun = 0`, `IsSampleJCCFeasible`), nonempty
history and `boRecordSample` loss decrease, well-posed GP surrogates with training-site
interpolation and strictly positive unseen variance and Expected Improvement, attainment of
`IsBOAcquisitionMaximizer`, and `nSch = 20` grid-search endpoints. -/
theorem threeBusBOState_joint_witness :
    threeBusBOState.history ≠ [] ∧
      (∀ s : Fin 5, threeBusBOState.osSamples s ≠ 0) ∧
      threeBusBOState.nIT = 20 ∧ threeBusBOState.nSch = 20 ∧
      empiricalJointViolationRate threeBusMarket threeBusBOState.osSamples threeBusISO.Rup =
          1 / 5 ∧
      boEvalFun
          (empiricalJointViolationRate threeBusMarket threeBusBOState.osSamples threeBusISO.Rup)
        threeBusMarket.epsJot = 0 ∧
      ChanceConstrained.IsSampleJCCFeasible (contractViolationFun threeBusMarket)
        threeBusBOState.osSamples threeBusMarket.epsJot threeBusISO.Rup ∧
      boBestLoss threeBusMarket.epsJot
          (boRecordSample threeBusBOState (fun _ ↦ (1 / 5 : ℝ)) (1 / 5 : ℝ)).history ≤
        boBestLoss threeBusMarket.epsJot threeBusBOState.history ∧
      boBestLoss threeBusMarket.epsJot threeBusBOState.history <
        boBestLoss threeBusMarket.epsJot
          [(fun _ : Fin threeBusMarket.nMG ↦ (1 / 10 : ℝ), (1 / 2 : ℝ))] ∧
      ∃ (xs : Fin 2 → (Fin threeBusMarket.nMG → ℝ))
        (K₀ K : (Fin threeBusMarket.nMG → ℝ) → (Fin threeBusMarket.nMG → ℝ) → ℝ)
        (y : Fin 2 → ℝ) (μ : (Fin threeBusMarket.nMG → ℝ) → ℝ)
        (xNew : Fin threeBusMarket.nMG → ℝ),
        IsWellPosedGaussianSurrogate K₀ xs ∧
        (xs 0 ∈ boExplorationBox threeBusMarket ∧ xs 1 ∈ boExplorationBox threeBusMarket) ∧
        boPredMean μ K₀ xs y (fun _ : Fin 1 ↦ xs 0) 0 = y 0 ∧
        boPredVar K₀ xs (xs 0) = 0 ∧
        IsWellPosedGaussianSurrogate K xs ∧
        0 < boPredVar K xs xNew ∧
        0 < boExpectedImprovement (boBestLoss threeBusMarket.epsJot threeBusBOState.history)
          (boPredMean μ K xs y (fun _ : Fin 1 ↦ xNew) 0) (boPredStd K xs xNew) ∧
        (∃ epsStar, IsBOAcquisitionMaximizer threeBusMarket
          (boBestLoss threeBusMarket.epsJot threeBusBOState.history)
          (fun eps ↦ boPredMean μ K₀ xs y (fun _ : Fin 1 ↦ eps) 0)
          (boPredStd K₀ xs) epsStar) ∧
        boGridPoint threeBusMarket.epsJot threeBusMarket.nMG threeBusBOState.nSch 0 = 1 / 10 ∧
        boGridPoint threeBusMarket.epsJot threeBusMarket.nMG threeBusBOState.nSch 19 = 1 / 5 ∧
        boGridPoint threeBusMarket.epsJot threeBusMarket.nMG threeBusBOState.nSch 10 ∈
          epsIndRange threeBusMarket.epsJot threeBusMarket.nMG := by
  classical
  have hNonempty : threeBusBOState.history ≠ [] := by simp [threeBusBOState]
  have hOSNe : ∀ s : Fin 5, threeBusBOState.osSamples s ≠ 0 := fun s h ↦ by
    fin_cases s
    · have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
      norm_num [threeBusBOState] at h0
    · have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
      norm_num [threeBusBOState] at h0
    · have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
      norm_num [threeBusBOState] at h0
    · have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h
      norm_num [threeBusBOState] at h0
    · have h1 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 1) h
      norm_num [threeBusBOState] at h1
  have hRate :
      empiricalJointViolationRate threeBusMarket threeBusBOState.osSamples threeBusISO.Rup =
        1 / 5 := by
    rw [empiricalJointViolationRate_eq_sum_indicator, Fin.sum_univ_five]
    have h0 : ∃ i : Fin 2, threeBusMarket.rFupMax <
        underDeliveredReserve threeBusMarket (threeBusISO.Rup i) (threeBusBOState.osSamples 0) :=
      ⟨0, by simp [underDeliveredReserve_apply, Fin.sum_univ_two, threeBusISO,
        threeBusBOState]; norm_num⟩
    have h1 : ¬ ∃ i : Fin 2, threeBusMarket.rFupMax <
        underDeliveredReserve threeBusMarket (threeBusISO.Rup i) (threeBusBOState.osSamples 1) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [underDeliveredReserve_apply, Fin.sum_univ_two, threeBusISO,
        threeBusBOState] at hi <;> norm_num at hi
    have h2 : ¬ ∃ i : Fin 2, threeBusMarket.rFupMax <
        underDeliveredReserve threeBusMarket (threeBusISO.Rup i) (threeBusBOState.osSamples 2) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [underDeliveredReserve_apply, Fin.sum_univ_two, threeBusISO,
        threeBusBOState] at hi <;> norm_num at hi
    have h3 : ¬ ∃ i : Fin 2, threeBusMarket.rFupMax <
        underDeliveredReserve threeBusMarket (threeBusISO.Rup i) (threeBusBOState.osSamples 3) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [underDeliveredReserve_apply, Fin.sum_univ_two, threeBusISO,
        threeBusBOState] at hi <;> norm_num at hi
    have h4 : ¬ ∃ i : Fin 2, threeBusMarket.rFupMax <
        underDeliveredReserve threeBusMarket (threeBusISO.Rup i) (threeBusBOState.osSamples 4) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [underDeliveredReserve_apply, Fin.sum_univ_two, threeBusISO,
        threeBusBOState] at hi <;> norm_num at hi
    simp only [h0, h1, h2, h3, h4, ↓reduceIte]
    norm_num
  have hEval0 :
      boEvalFun (empiricalJointViolationRate threeBusMarket threeBusBOState.osSamples
        threeBusISO.Rup) threeBusMarket.epsJot = 0 := by
    rw [hRate, boEvalFun_eq_zero_iff]
  have hSampleFeas :
      ChanceConstrained.IsSampleJCCFeasible (contractViolationFun threeBusMarket)
        threeBusBOState.osSamples threeBusMarket.epsJot threeBusISO.Rup := by
    rw [← empiricalJointViolationRate_le_epsJot_iff threeBusMarket (by norm_num)
      threeBusBOState.osSamples threeBusISO.Rup, hRate]
  have hRecLe := boRecordSample_bestLoss_le threeBusMarket.epsJot threeBusBOState hNonempty
    (fun _ ↦ (1 / 5 : ℝ)) (1 / 5 : ℝ)
  have hBestLt :
      boBestLoss threeBusMarket.epsJot threeBusBOState.history <
        boBestLoss threeBusMarket.epsJot
          [(fun _ : Fin threeBusMarket.nMG ↦ (1 / 10 : ℝ), (1 / 2 : ℝ))] := by
    dsimp only [threeBusBOState]
    rw [boBestLoss_cons_ne_nil threeBusMarket.epsJot _ (List.cons_ne_nil _ _),
      boBestLoss_singleton]
    simp only [boEvalFun_apply]
    norm_num
  let xs : Fin 2 → (Fin threeBusMarket.nMG → ℝ) :=
    ![fun _ ↦ (1 / 10 : ℝ), fun i ↦ if i = 0 then (3 / 20 : ℝ) else 3 / 25]
  let K : (Fin threeBusMarket.nMG → ℝ) → (Fin threeBusMarket.nMG → ℝ) → ℝ :=
    fun x y ↦ threeBusInnerKernel x y + if x = y then 1 / 100 else 0
  let y : Fin 2 → ℝ := ![3 / 10, 0]
  let μ : (Fin threeBusMarket.nMG → ℝ) → ℝ := fun _ ↦ 3 / 10
  let xNew : Fin threeBusMarket.nMG → ℝ := fun _ ↦ 3 / 20
  have hCovBase : ProbabilityTheory.IsCovarianceKernel threeBusInnerKernel :=
    ProbabilityTheory.isCovarianceKernel_inner (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 x)
  have hSurrBase : IsWellPosedGaussianSurrogate threeBusInnerKernel xs :=
    ⟨hCovBase, threeBusInnerGram_posDef⟩
  have hKdiagCov :
      ProbabilityTheory.IsCovarianceKernel
        (fun a b : Fin 2 → ℝ ↦ if a = b then (1 / 100 : ℝ) else 0) := by
    intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by by_cases hij : (i : Fin 2 → ℝ) = j <;> simp [eq_comm])
      fun v ↦ ?_
    have hSum :
        star v ⬝ᵥ
            ((Matrix.of fun i j : I ↦ if (i : Fin 2 → ℝ) = j then (1 / 100 : ℝ) else 0) *ᵥ v) =
          (1 / 100 : ℝ) * ∑ i : I, v i ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        have hVal : (i : Fin 2 → ℝ) ≠ (j : Fin 2 → ℝ) := fun h ↦ hji (Subtype.ext h).symm
        simp [hVal]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hSum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hKCov : ProbabilityTheory.IsCovarianceKernel K := hCovBase.add hKdiagCov
  have hKAugEq :
      boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xNew)) =
        ProbabilityTheory.nuggetMatrix
          (boGramMatrix threeBusInnerKernel (Sum.elim xs (fun _ : Fin 1 ↦ xNew)))
          ((1 / 10 : ℝ) ^ 2) := by
    have hNe01 : xs 0 ≠ xs 1 := fun h ↦ by have h0 := congrFun h 0; norm_num [xs] at h0
    have hNe0P : xs 0 ≠ xNew := fun h ↦ by have h0 := congrFun h 0; norm_num [xs, xNew] at h0
    have hNe1P : xs 1 ≠ xNew := fun h ↦ by have h1 := congrFun h 1; norm_num [xs, xNew] at h1
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · fin_cases a <;> fin_cases b <;>
        simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K, hNe01, hNe01.symm] <;>
        norm_num
    · obtain rfl := Fin.eq_zero b
      fin_cases a <;>
        simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K, hNe0P, hNe1P]
    · obtain rfl := Fin.eq_zero a
      fin_cases b <;>
        simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K, hNe0P.symm, hNe1P.symm]
    · obtain rfl := Fin.eq_zero a
      obtain rfl := Fin.eq_zero b
      simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K]
      norm_num
  have hKAugPd : (boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xNew))).PosDef := by
    rw [hKAugEq]
    exact posDef_nuggetGramMatrix hCovBase (by norm_num)
  have hSurrK : IsWellPosedGaussianSurrogate K xs :=
    ⟨hKCov, posDef_gramMatrix_of_aug_posDef hKAugPd⟩
  have hDiagCont : Continuous fun x : Fin 2 → ℝ ↦ threeBusInnerKernel x x := by
    have hEq : (fun x : Fin 2 → ℝ ↦ threeBusInnerKernel x x) =
        fun x ↦ x 0 * x 0 + x 1 * x 1 := funext fun x ↦ by
      simp only [threeBusInnerKernel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two]
    rw [hEq]; fun_prop
  have hSliceCont : ∀ j : Fin 2, Continuous fun x : Fin 2 → ℝ ↦ threeBusInnerKernel x (xs j) :=
    fun j ↦ by
    have hEq : (fun x : Fin 2 → ℝ ↦ threeBusInnerKernel x (xs j)) =
        fun x ↦ xs j 0 * x 0 + xs j 1 * x 1 := funext fun x ↦ by
      simp only [threeBusInnerKernel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two]
    rw [hEq]; fun_prop
  have hMax := exists_gpSurrogate_boAcquisitionMaximizer isWellPosedMarket_threeBusMarket
    (boBestLoss threeBusMarket.epsJot threeBusBOState.history) (μ := μ)
    y hSurrBase continuous_const hDiagCont hSliceCont
  refine ⟨hNonempty, hOSNe, rfl, rfl, hRate, hEval0, hSampleFeas, hRecLe, hBestLt,
    xs, threeBusInnerKernel, K, y, μ, xNew, hSurrBase, ⟨?_, ?_⟩,
    boPredMean_single_obs_eq hSurrBase y 0, boPredVar_obs_eq_zero hSurrBase 0,
    hSurrK, boPredVar_pos_of_posDef hKAugPd,
    boExpectedImprovement_pos_of_pos _ _ (boPredStd_pos_of_posDef hKAugPd),
    ⟨hMax.choose, hMax.choose_spec.1⟩, ?_, ?_, ?_⟩
  · rw [mem_boExplorationBox_iff]; intro i; rw [mem_epsIndRange_iff]
    fin_cases i <;> simp [xs] <;> norm_num
  · rw [mem_boExplorationBox_iff]; intro i; rw [mem_epsIndRange_iff]
    fin_cases i <;> simp [xs] <;> norm_num
  · rw [boGridPoint_zero]; norm_num
  · dsimp [threeBusBOState]
    rw [show (19 : ℕ) = 20 - 1 from rfl, boGridPoint_last (1 / 5) (by norm_num) (by norm_num)]
  · dsimp [threeBusBOState]
    exact boGridPoint_mem_epsIndRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BayesianOptWitness

end Papers.arxiv_2306_12644

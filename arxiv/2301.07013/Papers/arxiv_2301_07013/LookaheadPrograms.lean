module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Thul and Warren B. Powell,
   "An Information-Collecting Drone Management Problem for Wildfire Mitigation",
   arXiv:2301.07013 (v1), https://arxiv.org/abs/2301.07013v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_07013.AgentPolicies
public import Papers.arxiv_2301_07013.Environment
import Mathlib.Probability.Moments.Variance

/-!
# Multi-Stage Direct Lookahead Integer and Quadratic Programs

Formalization of the multi-stage lookahead trajectory polytope, the Thompson-sampling direct
lookahead integer linear program (`TS-DLA`), the interval-estimation direct lookahead quadratic
integer program (`IE-DLA`), global optimum attainment, compiled-source discrepancy counterexamples,
and a joint non-degenerate witness on `GridZone 2 2` from Lawrence Thul and Warren B. Powell,
*An Information-Collecting Drone Management Problem for Wildfire Mitigation*
(`WF_Belief.tex`, `arXiv:2301.07013v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_07013`.

- **Lookahead trajectories and linear feasibility**: `lookaheadPos`, `flattenLookahead`,
  `card_lookahead_vars`, `IsLookaheadFeasible`, `isLookaheadFeasible_iff_stepwise`,
  `isLookaheadFeasible_iff_path`, `isLookaheadFeasible_const`, `exists_lookahead_maximizer`,
  `IsLookaheadFeasiblePaperLiteral`, `lookaheadConstraints_paperLiteral_counterexample`.
- **Thompson sampling lookahead ILP (`TS-DLA`)**: `tsSinglePeriodContrib`, `tsDlaObjective`,
  `tsDlaObjective_eq_split`, `tsAvgZoneReward`, `batteryFailVec`,
  `batteryFailVec_dotProduct_oneHot`, `tsIlpCostVec`, `tsDlaObjective_eq_sum_linear`,
  `tsDlaObjective_eq_ilp_dotProduct`, `tsDlaObjective_eq_paper_form_of_no_fail`, `IsTsDlaOptimal`,
  `exists_isTsDlaOptimal`, `tsSinglePeriodPaperLiteral`,
  `tsSinglePeriod_paperLiteral_counterexample`.
- **Interval estimation lookahead QIP (`IE-DLA`)**: `ieLookaheadMean`, `ieLookaheadStd`,
  `ieLookaheadStdPaperLiteral`, `ieLookaheadMean_eq_mul_integral`,
  `ieLookaheadStd_eq_sqrt_variance_mul`, `ieMaskedSinglePeriodContrib`,
  `ieHadamardSinglePeriodContrib`, `ieQuadSinglePeriodContrib`,
  `ieMaskedSinglePeriodContrib_eq_hadamard`, `ieHadamardSinglePeriodContrib_eq_quad`,
  `ieQuadSinglePeriodContrib_eq_bilinear`, `ieDlaObjective`, `ieQipLinVec`, `ieQipQuadMat`,
  `ieDlaObjective_eq_boundary_add_sum`, `ieDlaObjective_eq_stacked_qip`, `IsIeDlaOptimal`,
  `exists_isIeDlaOptimal`, `ieQuadPaperLiteral`, `ieDla_paperLiteral_counterexample`,
  `ieLookaheadStd_paperLiteral_counterexample`.
- **Joint witness**: `lookahead_two_two_joint_witness`.

## Source correspondence

Formalizes `WF_Belief.tex` (`arXiv:2301.07013v1`):
- Section 5.2.2 (, ,
  , –,
  lines 1020–1075, and Appendix A.3 lines 1777–1798): `IsLookaheadFeasible`,
  `tsSinglePeriodContrib`, `tsDlaObjective`, `tsDlaObjective_eq_ilp_dotProduct`,
  `exists_isTsDlaOptimal`.
- Section 5.2.3 (, ,
  , –,
  lines 1077–1133, and Appendix A.3 lines 1801–1827): `ieLookaheadMean`, `ieLookaheadStd`,
  `ieLookaheadMean_eq_mul_integral`, `ieLookaheadStd_eq_sqrt_variance_mul`,
  `ieMaskedSinglePeriodContrib`, `ieHadamardSinglePeriodContrib`, `ieQuadSinglePeriodContrib`,
  `ieDlaObjective`, `ieDlaObjective_eq_boundary_add_sum`, `ieDlaObjective_eq_stacked_qip`,
  `exists_isIeDlaOptimal`.

## Formalization notes

In `WF_Belief.tex` (`arXiv:2301.07013v1`):
1. Reachability constraint indexing in –
   (lines 1064–1066) and –
   (lines 1122–1124) constrains `\tilde{x}_{t,t+1}` against `\tilde{R}_{tt}` and omits the initial
   reachability constraint `V \tilde{R}_{tt} - \tilde{x}_{tt} ≥ 0` and step-0 link
   `V \tilde{x}_{tt} - \tilde{x}_{t,t+1} ≥ 0`, leaving `\tilde{x}_{tt}` unconstrained (witnessed
   by `lookaheadConstraints_paperLiteral_counterexample`). Moreover, indexing `t' ∈ {t,...,t+H}`
   gives `(H + 1) |Z|` binary variables (`card_lookahead_vars`), rather than `H |Z|` stated on
   lines 1070, 1128, 1797, and 1826.
2. In  (line 1057 and Appendix line 1783–1785), subtracting the scalar penalty
   `c^{fail} I_{tt'}` entrywise from `\tilde{c}_{tt'}` and forming `\tilde{c}_{tt'}^T M \tilde{x}`
   multiplies the penalty by `|Z_{tt'}^{obs}(\tilde{x})|` instead of `1` (witnessed by
   `tsSinglePeriod_paperLiteral_counterexample`); placing the penalty directly on `\tilde{x}` via
   `batteryFailVec` restores the exact ILP equivalence (`tsDlaObjective_eq_ilp_dotProduct`).
3. In  (, line 1118), the objective writes `\arg\min`
   instead of `\arg\max` (contrary to  line 1109 and Appendix
   lines 1805–1819), and both lines 1109 and 1118 omit the coefficient `\theta^{IE}` on the
   quadratic overlap-deduction term derived in Appendix lines 1809–1819 (witnessed by
   `ieDla_paperLiteral_counterexample`). Line 1118 also indexes `x_{t,t'-1}` at `t' = t` where
   `\tilde{R}_{tt}` is intended (as in Appendix line 1819), and Appendix line 1826 copy-pastes the
   ILP concluding paragraph from .
4. Line 1101 defines `\tilde{\sigma}_{tt'z} = r_z \sqrt{\tilde{E}[\Delta Q^2] - \tilde{\mu}^2}`
   using the cost-scaled mean `\tilde{\mu} = \tilde{E}[r_z \Delta Q]` inside the radical alongside
   the unscaled second moment `\tilde{E}[\Delta Q^2]` (repaired via `ieLookaheadStd` and
   `ieLookaheadStd_eq_sqrt_variance_mul`, and witnessed on `fuelMultinomialMeasure` by
   `ieLookaheadStd_paperLiteral_counterexample`).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace Papers.arxiv_2301_07013

/-! ### 1. Multi-stage lookahead trajectories and feasibility polytope -/

section LookaheadFeasibility

/-- Lookahead drone position vector `\tilde{R}_{t,t+k}^{drone}` at stage `k : Fin (H + 1)`:
equals initial position `R₀` at `k = 0` and previous decision `x k'` at `k = k' + 1`. -/
def lookaheadPos {Z : Type*} {H : ℕ} (R₀ : Z → ℝ) (x : Fin (H + 1) → Z → ℝ) :
    Fin (H + 1) → Z → ℝ :=
  Fin.cases R₀ (fun k ↦ x k.castSucc)

/-- At stage `0`, `lookaheadPos` equals the initial position `R₀`. -/
@[simp, grind =]
theorem lookaheadPos_zero {Z : Type*} {H : ℕ} (R₀ : Z → ℝ) (x : Fin (H + 1) → Z → ℝ) :
    lookaheadPos R₀ x 0 = R₀ := by
  rfl

/-- At stage `k.succ`, `lookaheadPos` equals the previous decision `x k.castSucc`. -/
@[simp, grind =]
theorem lookaheadPos_succ {Z : Type*} {H : ℕ} (R₀ : Z → ℝ) (x : Fin (H + 1) → Z → ℝ)
    (k : Fin H) :
    lookaheadPos R₀ x k.succ = x k.castSucc := by
  rfl

/-- Flatten a multi-stage decision sequence `x : Fin (H + 1) → Z → ℝ` into a single stacked
decision vector indexed by `Fin (H + 1) × Z`. -/
def flattenLookahead {Z : Type*} {H : ℕ} (x : Fin (H + 1) → Z → ℝ) : Fin (H + 1) × Z → ℝ :=
  Function.uncurry x

/-- Evaluation of `flattenLookahead` at `(k, z)`. -/
@[simp, grind =]
theorem flattenLookahead_apply {Z : Type*} {H : ℕ} (x : Fin (H + 1) → Z → ℝ)
    (k : Fin (H + 1)) (z : Z) :
    flattenLookahead x (k, z) = x k z := by
  rfl

/-- Total binary variable count across stages `t, t+1, ..., t+H` is `(H + 1) * |Z|`. -/
theorem card_lookahead_vars {Z : Type*} [Fintype Z] (H : ℕ) :
    Fintype.card (Fin (H + 1) × Z) = (H + 1) * Fintype.card Z := by
  rw [Fintype.card_prod, Fintype.card_fin]

/-- Repaired multi-stage lookahead feasibility predicate over `H + 1` stages: each stage selects
a one-hot binary vector, the initial decision `x 0` is reachable from `R₀`, and every subsequent
decision `x k.succ` is reachable in one step from `x k.castSucc`. -/
def IsLookaheadFeasible {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (dMax : ℝ) (R₀ : Z → ℝ) (x : Fin (H + 1) → Z → ℝ) : Prop :=
  (∀ k : Fin (H + 1), IsOneHotDecision (x k)) ∧
    (∀ z, x 0 z ≤ (reachMask dMax *ᵥ R₀) z) ∧
    (∀ (k : Fin H) (z : Z), x k.succ z ≤ (reachMask dMax *ᵥ x k.castSucc) z)

/-- Definitional unfolding of `IsLookaheadFeasible`. -/
theorem isLookaheadFeasible_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (dMax : ℝ) (R₀ : Z → ℝ) (x : Fin (H + 1) → Z → ℝ) :
    IsLookaheadFeasible dMax R₀ x ↔
      (∀ k : Fin (H + 1), IsOneHotDecision (x k)) ∧
        (∀ z, x 0 z ≤ (reachMask dMax *ᵥ R₀) z) ∧
        (∀ (k : Fin H) (z : Z), x k.succ z ≤ (reachMask dMax *ᵥ x k.castSucc) z) := by
  rfl

/-- Equivalence between `IsLookaheadFeasible` and the stage-by-stage feasible decision sets
`\tilde{\mathcal{X}}_{t,t+k}^{drone}` defined by `V x_k - R_k ≥ 0`. -/
theorem isLookaheadFeasible_iff_stepwise {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (dMax : ℝ) {R₀ : Z → ℝ} (hR₀ : IsOneHotDecision R₀) (x : Fin (H + 1) → Z → ℝ) :
    IsLookaheadFeasible dMax R₀ x ↔
      ∀ k : Fin (H + 1), IsFeasibleDroneDecision dMax (lookaheadPos R₀ x k) (x k) := by
  obtain ⟨z₀, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision R₀).mp hR₀
  constructor
  · rintro ⟨hone, h0, hstep⟩ k
    obtain ⟨zk, hxk⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision (x k)).mp (hone k)
    refine Fin.cases ?_ ?_ k
    · obtain ⟨zFirst, hx0⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision (x 0)).mp (hone 0)
      rw [lookaheadPos_zero, hx0, isFeasibleDroneDecision_oneHot_iff]
      rw [hx0] at h0
      exact (reachMask_mulVec_oneHot_le_iff dMax z₀ zFirst).mp h0
    · intro j
      obtain ⟨zPrev, hxPrev⟩ :=
        (isOneHotDecision_iff_exists_eq_oneHotDecision (x j.castSucc)).mp (hone j.castSucc)
      obtain ⟨zNext, hxNext⟩ :=
        (isOneHotDecision_iff_exists_eq_oneHotDecision (x j.succ)).mp (hone j.succ)
      rw [lookaheadPos_succ, hxPrev, hxNext, isFeasibleDroneDecision_oneHot_iff]
      have hstepj := hstep j
      rw [hxPrev, hxNext] at hstepj
      exact (reachMask_mulVec_oneHot_le_iff dMax zPrev zNext).mp hstepj
  · intro h
    have hone : ∀ k : Fin (H + 1), IsOneHotDecision (x k) :=
      fun k ↦ ((isFeasibleDroneDecision_def _ _ _).mp (h k)).1
    refine ⟨hone, ?_, ?_⟩
    · obtain ⟨zFirst, hx0⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision (x 0)).mp (hone 0)
      have hfeas0 := h 0
      rw [lookaheadPos_zero, hx0, isFeasibleDroneDecision_oneHot_iff] at hfeas0
      rw [hx0]
      exact (reachMask_mulVec_oneHot_le_iff dMax z₀ zFirst).mpr hfeas0
    · intro j
      obtain ⟨zPrev, hxPrev⟩ :=
        (isOneHotDecision_iff_exists_eq_oneHotDecision (x j.castSucc)).mp (hone j.castSucc)
      obtain ⟨zNext, hxNext⟩ :=
        (isOneHotDecision_iff_exists_eq_oneHotDecision (x j.succ)).mp (hone j.succ)
      have hfeasj := h j.succ
      rw [lookaheadPos_succ, hxPrev, hxNext, isFeasibleDroneDecision_oneHot_iff] at hfeasj
      rw [hxPrev, hxNext]
      exact (reachMask_mulVec_oneHot_le_iff dMax zPrev zNext).mpr hfeasj

/-- Path characterization of `IsLookaheadFeasible` from an initial zone `z₀`: feasible trajectories
correspond bijectively to zone paths whose consecutive steps have distance at most `dMax`. -/
theorem isLookaheadFeasible_iff_path {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (dMax : ℝ) (z₀ : Z) (x : Fin (H + 1) → Z → ℝ) :
    IsLookaheadFeasible dMax (oneHotDecision z₀) x ↔
      ∃ path : Fin (H + 1) → Z,
        (∀ k, x k = oneHotDecision (path k)) ∧
          dist z₀ (path 0) ≤ dMax ∧
          ∀ k : Fin H, dist (path k.castSucc) (path k.succ) ≤ dMax := by
  rw [isLookaheadFeasible_iff_stepwise dMax (isOneHotDecision_oneHotDecision z₀)]
  constructor
  · intro h
    have hex : ∀ k : Fin (H + 1), ∃ z : Z, x k = oneHotDecision z := fun k ↦
      (isOneHotDecision_iff_exists_eq_oneHotDecision (x k)).mp
        ((isFeasibleDroneDecision_def _ _ _).mp (h k)).1
    choose path hpath using hex
    refine ⟨path, hpath, ?_, ?_⟩
    · have h0 := h 0
      rw [lookaheadPos_zero, hpath 0, isFeasibleDroneDecision_oneHot_iff] at h0
      exact h0
    · intro k
      have hk := h k.succ
      rw [lookaheadPos_succ, hpath k.castSucc, hpath k.succ,
        isFeasibleDroneDecision_oneHot_iff] at hk
      exact hk
  · rintro ⟨path, hpath, h0, hstep⟩ k
    refine Fin.cases ?_ ?_ k
    · rw [lookaheadPos_zero, hpath 0, isFeasibleDroneDecision_oneHot_iff]
      exact h0
    · intro j
      rw [lookaheadPos_succ, hpath j.castSucc, hpath j.succ, isFeasibleDroneDecision_oneHot_iff]
      exact hstep j

/-- For `0 ≤ dMax` and any one-hot initial position `R₀`, the stationary trajectory remaining at
`R₀` for all `H + 1` stages is feasible. -/
theorem isLookaheadFeasible_const {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    {dMax : ℝ} (hd : 0 ≤ dMax) {R₀ : Z → ℝ} (hR₀ : IsOneHotDecision R₀) :
    IsLookaheadFeasible dMax R₀ (fun _ : Fin (H + 1) ↦ R₀) := by
  obtain ⟨z₀, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision R₀).mp hR₀
  rw [isLookaheadFeasible_iff_path]
  refine ⟨fun _ ↦ z₀, fun _ ↦ rfl, by simpa using hd, fun _ ↦ by simpa using hd⟩

/-- General global-optimum attainment over `IsLookaheadFeasible`: whenever `0 ≤ dMax` and `R₀` is
a one-hot position vector on a finite zone space, every real-valued objective over lookahead
trajectories attains its maximum on the feasible set. -/
theorem exists_lookahead_maximizer {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    {dMax : ℝ} (hd : 0 ≤ dMax) {R₀ : Z → ℝ} (hR₀ : IsOneHotDecision R₀)
    (obj : (Fin (H + 1) → Z → ℝ) → ℝ) :
    ∃ xStar, IsLookaheadFeasible dMax R₀ xStar ∧
      ∀ x, IsLookaheadFeasible dMax R₀ x → obj x ≤ obj xStar := by
  classical
  obtain ⟨z₀, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision R₀).mp hR₀
  let s : Finset (Fin (H + 1) → Z) :=
    Finset.univ.filter fun path ↦
      dist z₀ (path 0) ≤ dMax ∧ ∀ k : Fin H, dist (path k.castSucc) (path k.succ) ≤ dMax
  have hconst : (fun _ : Fin (H + 1) ↦ z₀) ∈ s :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using hd, fun _ ↦ by simpa using hd⟩
  obtain ⟨pathStar, hpathStar, hmax⟩ :=
    Finset.exists_max_image s (fun path ↦ obj (fun k ↦ oneHotDecision (path k))) ⟨_, hconst⟩
  obtain ⟨_, h0Star, hstepStar⟩ := Finset.mem_filter.mp hpathStar
  refine ⟨fun k ↦ oneHotDecision (pathStar k), ?_, ?_⟩
  · exact (isLookaheadFeasible_iff_path dMax z₀ _).mpr ⟨pathStar, fun _ ↦ rfl, h0Star, hstepStar⟩
  · intro x hx
    obtain ⟨path, hpath, h0, hstep⟩ := (isLookaheadFeasible_iff_path dMax z₀ x).mp hx
    have hmem : path ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ path, h0, hstep⟩
    have hxEq : x = fun k ↦ oneHotDecision (path k) := funext hpath
    rw [hxEq]
    exact hmax path hmem

/-- Literal source lookahead constraints
(– and
–) on `H + 2` stages, which check
`V R₀ ≥ x 1` and `V x (k + 1) ≥ x (k + 2)` while leaving `x 0` unconstrained in distance. -/
def IsLookaheadFeasiblePaperLiteral {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (dMax : ℝ) (R₀ : Z → ℝ) (x : Fin (H + 2) → Z → ℝ) : Prop :=
  (∀ k : Fin (H + 2), IsOneHotDecision (x k)) ∧
    (∀ z, x 1 z ≤ (reachMask dMax *ᵥ R₀) z) ∧
    (∀ (k : Fin H) (z : Z), x k.succ.succ z ≤ (reachMask dMax *ᵥ x k.succ.castSucc) z)

/-- Concrete counterexample on the `54 × 54` Siskiyou grid (`dMax = 360 m`) showing that the
literal constraints in – admit an
infeasible jump `⟨0, 0⟩ → ⟨0, 50⟩` of distance `1500 m > 360 m` at the first stage `t' = t`. -/
theorem lookaheadConstraints_paperLiteral_counterexample :
    let R₀ : GridZone 54 54 → ℝ := oneHotDecision ⟨0, 0⟩
    let x : Fin 3 → GridZone 54 54 → ℝ :=
      ![oneHotDecision ⟨0, 50⟩, oneHotDecision ⟨0, 0⟩, oneHotDecision ⟨0, 0⟩]
    IsLookaheadFeasiblePaperLiteral (H := 1) 360 R₀ x ∧
      ¬ IsLookaheadFeasible (H := 2) 360 R₀ x ∧
      360 < dist (⟨0, 0⟩ : GridZone 54 54) ⟨0, 50⟩ := by
  intro R₀ x
  have hdist : dist (⟨0, 0⟩ : GridZone 54 54) ⟨0, 50⟩ = 1500 := by
    rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hlit : IsLookaheadFeasiblePaperLiteral (H := 1) 360 R₀ x := by
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k <;> exact isOneHotDecision_oneHotDecision _
    · exact (reachMask_mulVec_oneHot_le_iff 360 (⟨0, 0⟩ : GridZone 54 54) ⟨0, 0⟩).mpr
        (by simp)
    · fin_cases k
      exact (reachMask_mulVec_oneHot_le_iff 360 (⟨0, 0⟩ : GridZone 54 54) ⟨0, 0⟩).mpr
        (by simp)
  have hnot : ¬ IsLookaheadFeasible (H := 2) 360 R₀ x := by
    intro hfeas
    have h0 := hfeas.2.1
    change ∀ z, oneHotDecision (⟨0, 50⟩ : GridZone 54 54) z ≤
      (reachMask 360 *ᵥ oneHotDecision ⟨0, 0⟩) z at h0
    have hle := (reachMask_mulVec_oneHot_le_iff 360 (⟨0, 0⟩ : GridZone 54 54) ⟨0, 50⟩).mp h0
    linarith
  exact ⟨hlit, hnot, by linarith⟩

end LookaheadFeasibility

/-! ### 2. Multi-stage Thompson sampling lookahead ILP (`TS-DLA`) -/

section ThompsonSamplingLookahead

/-- Single-period sampled drone lookahead contribution
`∑_{z ∈ Z^{obs}(x)} r_z ΔQ_z - c^{fail} I_t(x)`. -/
def tsSinglePeriodContrib {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (r qDiff : Z → ℝ) (cFail : ℝ) (z₀ : Z) (batt : ℝ) (x : Z → ℝ) : ℝ :=
  (∑ z ∈ droneObsSet ρObs x, r z * qDiff z) - cFail * batteryFailIndicator z₀ batt x

/-- Definitional unfolding of `tsSinglePeriodContrib`. -/
theorem tsSinglePeriodContrib_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (r qDiff : Z → ℝ) (cFail : ℝ) (z₀ : Z) (batt : ℝ) (x : Z → ℝ) :
    tsSinglePeriodContrib ρObs r qDiff cFail z₀ batt x =
      (∑ z ∈ droneObsSet ρObs x, r z * qDiff z) - cFail * batteryFailIndicator z₀ batt x := by
  rfl

/-- Sample-averaged multi-stage Thompson-sampling lookahead objective across `m` scenarios and
`H + 1` lookahead stages `t, t+1, ..., t+H`. -/
def tsDlaObjective {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ} (ρObs : ℝ)
    (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ) (z₀ : Z)
    (batt : Fin (H + 1) → ℝ) (x : Fin (H + 1) → Z → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ k : Fin (H + 1),
    tsSinglePeriodContrib ρObs r (qDiff i k) cFail z₀ (batt k) (x k)

/-- Definitional unfolding of `tsDlaObjective`. -/
theorem tsDlaObjective_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ} (ρObs : ℝ)
    (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ) (z₀ : Z)
    (batt : Fin (H + 1) → ℝ) (x : Fin (H + 1) → Z → ℝ) :
    tsDlaObjective ρObs r qDiff cFail z₀ batt x =
      (1 / (m : ℝ)) * ∑ i : Fin m, ∑ k : Fin (H + 1),
        tsSinglePeriodContrib ρObs r (qDiff i k) cFail z₀ (batt k) (x k) := by
  rfl

/-- When the initial lookahead stage `k = 0` is deterministic across scenarios
(`qDiff i 0 = qDiff₀`) and `0 < m`, `tsDlaObjective` splits into the deterministic stage-`0`
contribution plus the sample-averaged future contributions. -/
theorem tsDlaObjective_eq_split {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ}
    (hm : 0 < m) (ρObs : ℝ) (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (qDiff₀ : Z → ℝ)
    (hq0 : ∀ i, qDiff i 0 = qDiff₀) (cFail : ℝ) (z₀ : Z) (batt : Fin (H + 1) → ℝ)
    (x : Fin (H + 1) → Z → ℝ) :
    tsDlaObjective ρObs r qDiff cFail z₀ batt x =
      tsSinglePeriodContrib ρObs r qDiff₀ cFail z₀ (batt 0) (x 0) +
        (1 / (m : ℝ)) * ∑ i : Fin m, ∑ k : Fin H,
          tsSinglePeriodContrib ρObs r (qDiff i k.succ) cFail z₀ (batt k.succ) (x k.succ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [tsDlaObjective_def]
  simp_rw [Fin.sum_univ_succ, hq0]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ hm0, one_mul]

/-- Scenario-averaged marginal observation reward `(1 / m) ∑_i r_z ΔQ_z(ω^i)` for zone `z`. -/
def tsAvgZoneReward {Z : Type*} {m : ℕ} (r : Z → ℝ) (qDiff : Fin m → Z → ℝ) (z : Z) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, r z * qDiff i z

/-- Definitional unfolding of `tsAvgZoneReward`. -/
theorem tsAvgZoneReward_def {Z : Type*} {m : ℕ} (r : Z → ℝ) (qDiff : Fin m → Z → ℝ) (z : Z) :
    tsAvgZoneReward r qDiff z = (1 / (m : ℝ)) * ∑ i : Fin m, r z * qDiff i z := by
  rfl

/-- Indicator vector over zones marking non-home zones when remaining battery `batt = 0`. -/
def batteryFailVec {Z : Type*} (z₀ : Z) (batt : ℝ) (z : Z) : ℝ :=
  let _ := Classical.propDecidable
  if batt = 0 ∧ z ≠ z₀ then 1 else 0

/-- Definitional unfolding of `batteryFailVec`. -/
theorem batteryFailVec_def {Z : Type*} (z₀ : Z) (batt : ℝ) (z : Z) :
    batteryFailVec z₀ batt z =
      (let _ := Classical.propDecidable; if batt = 0 ∧ z ≠ z₀ then 1 else 0) := by
  rfl

/-- For any one-hot drone position vector `x`, `batteryFailVec z₀ batt ⬝ᵥ x` equals the scalar
battery failure penalty indicator `batteryFailIndicator z₀ batt x`. -/
theorem batteryFailVec_dotProduct_oneHot {Z : Type*} [Fintype Z] (z₀ : Z) (batt : ℝ) {x : Z → ℝ}
    (hx : IsOneHotDecision x) :
    batteryFailVec z₀ batt ⬝ᵥ x = batteryFailIndicator z₀ batt x := by
  classical
  obtain ⟨zStar, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision x).mp hx
  rw [dotProduct, sum_mul_oneHotDecision_right, batteryFailVec_def]
  by_cases hb : batt = 0
  · subst hb
    by_cases hz : zStar = z₀
    · subst hz
      simp
    · simp [hz, batteryFailIndicator_oneHotDecision_of_ne hz]
  · simp [hb]

/-- Stacked linear objective coefficient vector for the Thompson-sampling lookahead integer linear
program over `Fin (H + 1) × Z`. -/
def tsIlpCostVec {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ} (ρObs : ℝ)
    (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ) (z₀ : Z)
    (batt : Fin (H + 1) → ℝ) : Fin (H + 1) × Z → ℝ :=
  fun p ↦
    ((fovMask ρObs)ᵀ *ᵥ tsAvgZoneReward r (fun i ↦ qDiff i p.1)) p.2 -
      cFail * batteryFailVec z₀ (batt p.1) p.2

/-- Definitional unfolding of `tsIlpCostVec`. -/
theorem tsIlpCostVec_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ} (ρObs : ℝ)
    (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ) (z₀ : Z)
    (batt : Fin (H + 1) → ℝ) (k : Fin (H + 1)) (z : Z) :
    tsIlpCostVec ρObs r qDiff cFail z₀ batt (k, z) =
      ((fovMask ρObs)ᵀ *ᵥ tsAvgZoneReward r (fun i ↦ qDiff i k)) z -
        cFail * batteryFailVec z₀ (batt k) z := by
  rfl

/-- Stage-wise linear reduction of `tsDlaObjective` (repaired ): for `0 < m`
and one-hot decisions `x k`, `tsDlaObjective` equals the sum over stages `k` of the linear
observation reward minus the linear battery-failure penalty. -/
theorem tsDlaObjective_eq_sum_linear {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ}
    (hm : 0 < m) (ρObs : ℝ) (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ)
    (z₀ : Z) (batt : Fin (H + 1) → ℝ) {x : Fin (H + 1) → Z → ℝ}
    (hx : ∀ k, IsOneHotDecision (x k)) :
    tsDlaObjective ρObs r qDiff cFail z₀ batt x =
      ∑ k : Fin (H + 1),
        (tsAvgZoneReward r (fun i ↦ qDiff i k) ⬝ᵥ (fovMask ρObs *ᵥ x k) -
          cFail * (batteryFailVec z₀ (batt k) ⬝ᵥ x k)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [tsDlaObjective_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨zk, hxk⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision (x k)).mp (hx k)
  simp_rw [tsSinglePeriodContrib_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hm0, one_mul,
    batteryFailVec_dotProduct_oneHot z₀ (batt k) (hx k)]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum, hxk, ← droneCfaScore_oneHot_eq_dotProduct,
    droneCfaScore_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tsAvgZoneReward_def, one_div]

/-- Stacked integer linear program (ILP) reduction for `TS-DLA`:
`tsDlaObjective` equals the exact inner product `tsIlpCostVec ⬝ᵥ flattenLookahead x` on the
`(H + 1) |Z|`-dimensional stacked binary decision vector. -/
theorem tsDlaObjective_eq_ilp_dotProduct {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ}
    (hm : 0 < m) (ρObs : ℝ) (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ)
    (z₀ : Z) (batt : Fin (H + 1) → ℝ) {x : Fin (H + 1) → Z → ℝ}
    (hx : ∀ k, IsOneHotDecision (x k)) :
    tsDlaObjective ρObs r qDiff cFail z₀ batt x =
      tsIlpCostVec ρObs r qDiff cFail z₀ batt ⬝ᵥ flattenLookahead x := by
  rw [tsDlaObjective_eq_sum_linear hm ρObs r qDiff cFail z₀ batt hx]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin :
      tsAvgZoneReward r (fun i ↦ qDiff i k) ⬝ᵥ (fovMask ρObs *ᵥ x k) =
        ((fovMask ρObs)ᵀ *ᵥ tsAvgZoneReward r (fun i ↦ qDiff i k)) ⬝ᵥ x k := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hlin, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tsIlpCostVec_def, flattenLookahead_apply]
  ring

/-- When no battery-failure penalty is triggered across the lookahead horizon, `tsDlaObjective`
matches the exact matrix form `∑_k \tilde{c}_{t,t+k}^T M \tilde{x}_{t,t+k}` of
. -/
theorem tsDlaObjective_eq_paper_form_of_no_fail {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    {m H : ℕ} (hm : 0 < m) (ρObs : ℝ) (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ)
    (cFail : ℝ) (z₀ : Z) (batt : Fin (H + 1) → ℝ) {x : Fin (H + 1) → Z → ℝ}
    (hx : ∀ k, IsOneHotDecision (x k))
    (hNoFail : ∀ k, cFail * batteryFailIndicator z₀ (batt k) (x k) = 0) :
    tsDlaObjective ρObs r qDiff cFail z₀ batt x =
      ∑ k : Fin (H + 1), tsAvgZoneReward r (fun i ↦ qDiff i k) ⬝ᵥ (fovMask ρObs *ᵥ x k) := by
  rw [tsDlaObjective_eq_sum_linear hm ρObs r qDiff cFail z₀ batt hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [batteryFailVec_dotProduct_oneHot z₀ (batt k) (hx k), hNoFail k, sub_zero]

/-- Optimality predicate for the multi-stage Thompson-sampling lookahead ILP. -/
def IsTsDlaOptimal {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ} (ρObs dMax : ℝ)
    (r : Z → ℝ) (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ) (z₀ : Z)
    (batt : Fin (H + 1) → ℝ) (R₀ : Z → ℝ) (xStar : Fin (H + 1) → Z → ℝ) : Prop :=
  IsLookaheadFeasible dMax R₀ xStar ∧
    ∀ x, IsLookaheadFeasible dMax R₀ x →
      tsDlaObjective ρObs r qDiff cFail z₀ batt x ≤
        tsDlaObjective ρObs r qDiff cFail z₀ batt xStar

/-- Whenever `0 ≤ dMax`, `0 < m`, and `R₀` is a one-hot position vector, the `TS-DLA` ILP attains
a global maximum over `IsLookaheadFeasible`, and its optimal trajectory simultaneously maximizes
`tsIlpCostVec ⬝ᵥ flattenLookahead x`. -/
theorem exists_isTsDlaOptimal {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {m H : ℕ}
    (hm : 0 < m) (ρObs : ℝ) {dMax : ℝ} (hd : 0 ≤ dMax) (r : Z → ℝ)
    (qDiff : Fin m → Fin (H + 1) → Z → ℝ) (cFail : ℝ) (z₀ : Z) (batt : Fin (H + 1) → ℝ)
    {R₀ : Z → ℝ} (hR₀ : IsOneHotDecision R₀) :
    ∃ xStar, IsTsDlaOptimal ρObs dMax r qDiff cFail z₀ batt R₀ xStar ∧
      ∀ x, IsLookaheadFeasible dMax R₀ x →
        tsIlpCostVec ρObs r qDiff cFail z₀ batt ⬝ᵥ flattenLookahead x ≤
          tsIlpCostVec ρObs r qDiff cFail z₀ batt ⬝ᵥ flattenLookahead xStar := by
  obtain ⟨xStar, hfeas, hmax⟩ :=
    exists_lookahead_maximizer hd hR₀ (tsDlaObjective ρObs r qDiff cFail z₀ batt)
  refine ⟨xStar, ⟨hfeas, hmax⟩, fun x hx ↦ ?_⟩
  rw [← tsDlaObjective_eq_ilp_dotProduct hm ρObs r qDiff cFail z₀ batt hx.1,
    ← tsDlaObjective_eq_ilp_dotProduct hm ρObs r qDiff cFail z₀ batt hfeas.1]
  exact hmax x hx

/-- Literal source vectorization in  (lines 1057 and 1783–1785), subtracting
the scalar penalty `cFail * failInd` entrywise before multiplying by `fovMask ρObs *ᵥ x`. -/
def tsSinglePeriodPaperLiteral {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (cZone : Z → ℝ) (cFail failInd : ℝ) (x : Z → ℝ) : ℝ :=
  (fun z ↦ cZone z - cFail * failInd) ⬝ᵥ (fovMask ρObs *ᵥ x)

/-- Concrete counterexample on `GridZone 2 2` (`ρObs = 180 m`, observing all `4` zones) showing
that entrywise subtraction of `c^{fail} I_t` in  deducts `4 c^{fail}`
instead of `c^{fail}` when the drone runs out of battery away from home (`-360 ≠ -60`). -/
theorem tsSinglePeriod_paperLiteral_counterexample :
    let z₀ : GridZone 2 2 := ⟨0, 0⟩
    let x : GridZone 2 2 → ℝ := oneHotDecision ⟨0, 1⟩
    let failInd := batteryFailIndicator z₀ 0 x
    tsSinglePeriodPaperLiteral 180 (fun _ ↦ 10) 100 failInd x = -360 ∧
      tsSinglePeriodContrib 180 (fun _ ↦ 1) (fun _ ↦ 10) 100 z₀ 0 x = -60 ∧
      tsSinglePeriodPaperLiteral 180 (fun _ ↦ 10) 100 failInd x ≠
        tsSinglePeriodContrib 180 (fun _ ↦ 1) (fun _ ↦ 10) 100 z₀ 0 x := by
  intro z₀ x failInd
  have hne : (⟨0, 1⟩ : GridZone 2 2) ≠ z₀ := by simp [z₀, GridZone.ext_iff]
  have hfail : failInd = 1 := batteryFailIndicator_oneHotDecision_of_ne hne
  have hdist : ∀ z : GridZone 2 2, dist z ⟨0, 1⟩ ≤ 180 := by
    intro z
    rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
    have hr : (z.row : ℝ) = 0 ∨ (z.row : ℝ) = 1 := by
      rcases z with ⟨⟨r, hr⟩, c⟩
      interval_cases r <;> simp
    have hc : (z.col : ℝ) = 0 ∨ (z.col : ℝ) = 1 := by
      rcases z with ⟨r, ⟨c, hc⟩⟩
      interval_cases c <;> simp
    simp only [Fin.sum_univ_two, PiLp.sub_apply, gridEmbed_apply_zero, gridEmbed_apply_one,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero,
      Real.norm_eq_abs, sq_abs]
    have hsq : (30 * (z.row : ℝ)) ^ 2 + (30 * (z.col : ℝ) - 30) ^ 2 ≤ 180 ^ 2 := by
      rcases hr with hr | hr <;> rcases hc with hc | hc <;> rw [hr, hc] <;> norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
  have hobs : droneObsSet 180 x = Finset.univ := by
    ext z
    simp [x, hdist z]
  have hmask : ∀ z : GridZone 2 2, (fovMask 180 *ᵥ x) z = 1 := by
    intro z
    classical
    rw [fovMask_mulVec_oneHotDecision_eq_ite_dist]
    simp [hdist z]
  have hlit : tsSinglePeriodPaperLiteral 180 (fun _ ↦ 10) 100 failInd x = -360 := by
    rw [tsSinglePeriodPaperLiteral, dotProduct, hfail]
    simp_rw [hmask]
    simp [card_gridZone]
    norm_num
  have htrue : tsSinglePeriodContrib 180 (fun _ ↦ 1) (fun _ ↦ 10) 100 z₀ 0 x = -60 := by
    rw [tsSinglePeriodContrib_def, hobs]
    change (∑ _ : GridZone 2 2, (1 : ℝ) * 10) - 100 * failInd = -60
    rw [hfail]
    simp [card_gridZone]
    norm_num
  exact ⟨hlit, htrue, by linarith⟩

end ThompsonSamplingLookahead

/-! ### 3. Multi-stage interval estimation lookahead QIP (`IE-DLA`) -/

section IntervalEstimationLookahead

/-- Single-period interval-estimation lookahead contribution zeroing out the standard deviation
`σ z` on zones already observed from the previous lookahead position `rPrev`. -/
def ieMaskedSinglePeriodContrib {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  ∑ z ∈ droneObsSet ρObs x, (μ z + if z ∈ droneObsSet ρObs rPrev then 0 else θIE * σ z)

/-- Definitional unfolding of `ieMaskedSinglePeriodContrib`. -/
theorem ieMaskedSinglePeriodContrib_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) :
    ieMaskedSinglePeriodContrib ρObs μ σ θIE rPrev x =
      (let _ := Classical.propDecidable
       ∑ z ∈ droneObsSet ρObs x, (μ z + if z ∈ droneObsSet ρObs rPrev then 0 else θIE * σ z)) := by
  rfl

/-- Appendix Hadamard-product form
`(μ + θ^{IE} σ ⊙ ((1 1^T - M) rPrev))^T (M x)` of the single-period IE lookahead contribution. -/
def ieHadamardSinglePeriodContrib {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) : ℝ :=
  (fun z ↦ μ z + θIE * σ z * (((Matrix.of fun _ _ : Z ↦ (1 : ℝ)) - fovMask ρObs) *ᵥ rPrev) z) ⬝ᵥ
    (fovMask ρObs *ᵥ x)

/-- Definitional unfolding of `ieHadamardSinglePeriodContrib`. -/
theorem ieHadamardSinglePeriodContrib_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) :
    ieHadamardSinglePeriodContrib ρObs μ σ θIE rPrev x =
      (fun z ↦
        μ z + θIE * σ z * (((Matrix.of fun _ _ : Z ↦ (1 : ℝ)) - fovMask ρObs) *ᵥ rPrev) z) ⬝ᵥ
        (fovMask ρObs *ᵥ x) := by
  rfl

/-- Diagonal matrix `diag(σ)` placing `σ z` along the diagonal without requiring a `DecidableEq`
binder. -/
def diagVec {Z : Type*} (σ : Z → ℝ) : Matrix Z Z ℝ :=
  let _ := Classical.decEq Z
  Matrix.diagonal σ

/-- Equality with `Matrix.diagonal σ` whenever `DecidableEq Z` is available. -/
theorem diagVec_eq_diagonal {Z : Type*} [DecidableEq Z] (σ : Z → ℝ) :
    diagVec σ = Matrix.diagonal σ := by
  ext z z'
  rw [diagVec]
  by_cases h : z = z'
  · subst h; simp
  · simp [h]

/-- Action of `diagVec σ` on a vector `v` multiplies entrywise by `σ`. -/
@[simp, grind =]
theorem diagVec_mulVec {Z : Type*} [Fintype Z] (σ v : Z → ℝ) (z : Z) :
    (diagVec σ *ᵥ v) z = σ z * v z := by
  classical
  rw [diagVec_eq_diagonal, Matrix.mulVec_diagonal]

/-- Quadratic matrix form
`(μ + θ^{IE} σ)^T (M x) - θ^{IE} (M rPrev)^T diag(σ) (M x)` of the single-period IE lookahead
contribution. -/
def ieQuadSinglePeriodContrib {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) : ℝ :=
  (fun z ↦ μ z + θIE * σ z) ⬝ᵥ (fovMask ρObs *ᵥ x) -
    θIE * ((fovMask ρObs *ᵥ rPrev) ⬝ᵥ (diagVec σ *ᵥ (fovMask ρObs *ᵥ x)))

/-- Definitional unfolding of `ieQuadSinglePeriodContrib`. -/
theorem ieQuadSinglePeriodContrib_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) :
    ieQuadSinglePeriodContrib ρObs μ σ θIE rPrev x =
      (fun z ↦ μ z + θIE * σ z) ⬝ᵥ (fovMask ρObs *ᵥ x) -
        θIE * ((fovMask ρObs *ᵥ rPrev) ⬝ᵥ (diagVec σ *ᵥ (fovMask ρObs *ᵥ x))) := by
  rfl

private lemma ones_mulVec_oneHot {Z : Type*} [Fintype Z] (zPrev z : Z) :
    ((Matrix.of fun _ _ : Z ↦ (1 : ℝ)) *ᵥ oneHotDecision zPrev) z = 1 := by
  dsimp only [Matrix.mulVec, dotProduct]
  simpa using ((isOneHotDecision_def _).mp (isOneHotDecision_oneHotDecision zPrev)).2

private lemma ones_sub_fovMask_mulVec_oneHot {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (zPrev z : Z) :
    (((Matrix.of fun _ _ : Z ↦ (1 : ℝ)) - fovMask ρObs) *ᵥ oneHotDecision zPrev) z =
      (let _ := Classical.propDecidable
       if z ∈ droneObsSet ρObs (oneHotDecision zPrev) then 0 else 1) := by
  classical
  rw [Matrix.sub_mulVec, Pi.sub_apply, ones_mulVec_oneHot, fovMask_mulVec_oneHotDecision]
  split_ifs <;> norm_num

/-- Step 1 of the  proof: for one-hot `rPrev` and `x`, zeroing out `σ z` on
previously observed zones equals the Hadamard-product matrix expression
`ieHadamardSinglePeriodContrib`. -/
theorem ieMaskedSinglePeriodContrib_eq_hadamard {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (μ σ : Z → ℝ) (θIE : ℝ) {rPrev x : Z → ℝ} (hr : IsOneHotDecision rPrev)
    (hx : IsOneHotDecision x) :
    ieMaskedSinglePeriodContrib ρObs μ σ θIE rPrev x =
      ieHadamardSinglePeriodContrib ρObs μ σ θIE rPrev x := by
  classical
  obtain ⟨zPrev, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision rPrev).mp hr
  obtain ⟨zNext, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision x).mp hx
  rw [ieMaskedSinglePeriodContrib_def, ieHadamardSinglePeriodContrib_def, dotProduct]
  have hsum :
      ∑ z : Z, (μ z + θIE * σ z *
            (((Matrix.of fun _ _ : Z ↦ (1 : ℝ)) - fovMask ρObs) *ᵥ oneHotDecision zPrev) z) *
          (fovMask ρObs *ᵥ oneHotDecision zNext) z =
        ∑ z : Z, if z ∈ droneObsSet ρObs (oneHotDecision zNext) then
          μ z + if z ∈ droneObsSet ρObs (oneHotDecision zPrev) then 0 else θIE * σ z else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ones_sub_fovMask_mulVec_oneHot, fovMask_mulVec_oneHotDecision]
    by_cases hnext : z ∈ droneObsSet ρObs (oneHotDecision zNext) <;>
      by_cases hprev : z ∈ droneObsSet ρObs (oneHotDecision zPrev) <;>
      simp [hnext, hprev]
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hprev : z ∈ droneObsSet ρObs (oneHotDecision zPrev) <;> simp [hprev]

/-- Step 2 of the  proof: expanding `(1 1^T - M) rPrev = 1 - M rPrev` for any
one-hot vector `rPrev` transforms `ieHadamardSinglePeriodContrib` into the quadratic form
`ieQuadSinglePeriodContrib`. -/
theorem ieHadamardSinglePeriodContrib_eq_quad {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (μ σ : Z → ℝ) (θIE : ℝ) {rPrev : Z → ℝ} (hr : IsOneHotDecision rPrev)
    (x : Z → ℝ) :
    ieHadamardSinglePeriodContrib ρObs μ σ θIE rPrev x =
      ieQuadSinglePeriodContrib ρObs μ σ θIE rPrev x := by
  obtain ⟨zPrev, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision rPrev).mp hr
  rw [ieHadamardSinglePeriodContrib_def, ieQuadSinglePeriodContrib_def, dotProduct, dotProduct,
    dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.sub_mulVec, Pi.sub_apply, ones_mulVec_oneHot, diagVec_mulVec]
  ring

/-- Bilinear matrix rewrite of `ieQuadSinglePeriodContrib` separating the linear cost vector
`M^T (μ + θ^{IE} σ)` and the bilinear interaction matrix `M^T diag(σ) M`. -/
theorem ieQuadSinglePeriodContrib_eq_bilinear {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) :
    ieQuadSinglePeriodContrib ρObs μ σ θIE rPrev x =
      ((fovMask ρObs)ᵀ *ᵥ (fun z ↦ μ z + θIE * σ z)) ⬝ᵥ x -
        θIE * (rPrev ⬝ᵥ (((fovMask ρObs)ᵀ * diagVec σ * fovMask ρObs) *ᵥ x)) := by
  rw [ieQuadSinglePeriodContrib_def]
  have h1 :
      (fun z ↦ μ z + θIE * σ z) ⬝ᵥ (fovMask ρObs *ᵥ x) =
        ((fovMask ρObs)ᵀ *ᵥ (fun z ↦ μ z + θIE * σ z)) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 :
      (fovMask ρObs *ᵥ rPrev) ⬝ᵥ (diagVec σ *ᵥ (fovMask ρObs *ᵥ x)) =
        rPrev ⬝ᵥ (((fovMask ρObs)ᵀ * diagVec σ * fovMask ρObs) *ᵥ x) := by
    rw [dotProduct_comm (fovMask ρObs *ᵥ rPrev), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [h1, h2]

/-- Multi-stage interval-estimation lookahead objective summing `ieMaskedSinglePeriodContrib` over
stages `k : Fin (H + 1)` with stage-indexed parameters `θIE k`. -/
def ieDlaObjective {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ} (ρObs : ℝ)
    (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) (R₀ : Z → ℝ)
    (x : Fin (H + 1) → Z → ℝ) : ℝ :=
  ∑ k : Fin (H + 1),
    ieMaskedSinglePeriodContrib ρObs (μ k) (σ k) (θIE k) (lookaheadPos R₀ x k) (x k)

/-- Definitional unfolding of `ieDlaObjective`. -/
theorem ieDlaObjective_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ} (ρObs : ℝ)
    (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) (R₀ : Z → ℝ)
    (x : Fin (H + 1) → Z → ℝ) :
    ieDlaObjective ρObs μ σ θIE R₀ x =
      ∑ k : Fin (H + 1),
        ieMaskedSinglePeriodContrib ρObs (μ k) (σ k) (θIE k) (lookaheadPos R₀ x k) (x k) := by
  rfl

/-- Boundary-plus-sum quadratic decomposition of `ieDlaObjective` matching Appendix A.3 line 1819:
stage `0` uses the fixed initial position `R₀` while stages `k + 1` pair consecutive decisions
`x k.castSucc` and `x k.succ`. -/
theorem ieDlaObjective_eq_boundary_add_sum {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (ρObs : ℝ) (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) {R₀ : Z → ℝ}
    (hR₀ : IsOneHotDecision R₀) {x : Fin (H + 1) → Z → ℝ} (hx : ∀ k, IsOneHotDecision (x k)) :
    ieDlaObjective ρObs μ σ θIE R₀ x =
      ieQuadSinglePeriodContrib ρObs (μ 0) (σ 0) (θIE 0) R₀ (x 0) +
        ∑ k : Fin H,
          ieQuadSinglePeriodContrib ρObs (μ k.succ) (σ k.succ) (θIE k.succ)
            (x k.castSucc) (x k.succ) := by
  rw [ieDlaObjective_def, Fin.sum_univ_succ, lookaheadPos_zero,
    ieMaskedSinglePeriodContrib_eq_hadamard ρObs (μ 0) (σ 0) (θIE 0) hR₀ (hx 0),
    ieHadamardSinglePeriodContrib_eq_quad ρObs (μ 0) (σ 0) (θIE 0) hR₀ (x 0)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lookaheadPos_succ,
    ieMaskedSinglePeriodContrib_eq_hadamard ρObs (μ k.succ) (σ k.succ) (θIE k.succ)
      (hx k.castSucc) (hx k.succ),
    ieHadamardSinglePeriodContrib_eq_quad ρObs (μ k.succ) (σ k.succ) (θIE k.succ)
      (hx k.castSucc) (x k.succ)]

/-- Stacked linear vector of the `IE-DLA` quadratic integer program on `Fin (H + 1) × Z`, absorbing
the fixed stage-`0` overlap deduction against `R₀` into the linear coefficient at `k = 0`. -/
def ieQipLinVec {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ} (ρObs : ℝ)
    (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) (R₀ : Z → ℝ) :
    Fin (H + 1) × Z → ℝ :=
  fun p ↦
    let lin := ((fovMask ρObs)ᵀ *ᵥ (fun z ↦ μ p.1 z + θIE p.1 * σ p.1 z)) p.2
    if p.1 = 0 then
      lin - θIE 0 * (((fovMask ρObs)ᵀ * diagVec (σ 0) * fovMask ρObs) *ᵥ R₀) p.2
    else lin

/-- Stacked quadratic interaction matrix of the `IE-DLA` quadratic integer program on
`Fin (H + 1) × Z`, placing `-θIE k₂ * (Mᵀ diag(σ k₂) M)` on consecutive stage blocks
`k₁ + 1 = k₂`. -/
def ieQipQuadMat {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ} (ρObs : ℝ)
    (σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) :
    Matrix (Fin (H + 1) × Z) (Fin (H + 1) × Z) ℝ :=
  Matrix.of fun p q ↦
    if p.1.1 + 1 = q.1.1 then
      -θIE q.1 * (((fovMask ρObs)ᵀ * diagVec (σ q.1) * fovMask ρObs : Matrix Z Z ℝ) p.2 q.2)
    else 0

private lemma isSymm_fov_diag_fov {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (σ : Z → ℝ) :
    ((fovMask ρObs)ᵀ * diagVec σ * fovMask ρObs).IsSymm := by
  classical
  rw [diagVec_eq_diagonal]
  ext z₁ z₂
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Stacked quadratic integer program (QIP) reduction for `IE-DLA` (repaired ):
for one-hot `R₀` and one-hot trajectory `x`, `ieDlaObjective` equals
`ieQipLinVec ⬝ᵥ flattenLookahead x + flattenLookahead x ⬝ᵥ (ieQipQuadMat *ᵥ flattenLookahead x)`.
-/
theorem ieDlaObjective_eq_stacked_qip {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ}
    (ρObs : ℝ) (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) {R₀ : Z → ℝ}
    (hR₀ : IsOneHotDecision R₀) {x : Fin (H + 1) → Z → ℝ} (hx : ∀ k, IsOneHotDecision (x k)) :
    ieDlaObjective ρObs μ σ θIE R₀ x =
      ieQipLinVec ρObs μ σ θIE R₀ ⬝ᵥ flattenLookahead x +
        flattenLookahead x ⬝ᵥ (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead x) := by
  rw [ieDlaObjective_eq_boundary_add_sum ρObs μ σ θIE hR₀ hx]
  have hlinSplit :
      ieQipLinVec ρObs μ σ θIE R₀ ⬝ᵥ flattenLookahead x =
        (((fovMask ρObs)ᵀ *ᵥ (fun z ↦ μ 0 z + θIE 0 * σ 0 z)) ⬝ᵥ x 0 -
          θIE 0 * (R₀ ⬝ᵥ (((fovMask ρObs)ᵀ * diagVec (σ 0) * fovMask ρObs) *ᵥ x 0))) +
        ∑ k : Fin H, ((fovMask ρObs)ᵀ *ᵥ (fun z ↦ μ k.succ z + θIE k.succ * σ k.succ z)) ⬝ᵥ
          x k.succ := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hA : ((fovMask ρObs)ᵀ * diagVec (σ 0) * fovMask ρObs).IsSymm :=
        isSymm_fov_diag_fov ρObs (σ 0)
      have hsym :
          R₀ ⬝ᵥ (((fovMask ρObs)ᵀ * diagVec (σ 0) * fovMask ρObs) *ᵥ x 0) =
            (((fovMask ρObs)ᵀ * diagVec (σ 0) * fovMask ρObs) *ᵥ R₀) ⬝ᵥ x 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
      rw [hsym, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [ieQipLinVec, flattenLookahead_apply, sub_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [ieQipLinVec, Fin.succ_ne_zero]
  have hquadSplit :
      flattenLookahead x ⬝ᵥ (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead x) =
        ∑ k : Fin H, -θIE k.succ *
          (x k.castSucc ⬝ᵥ
            (((fovMask ρObs)ᵀ * diagVec (σ k.succ) * fovMask ρObs) *ᵥ x k.succ)) := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast :
        ∑ z : Z, flattenLookahead x (Fin.last H, z) *
            (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead x) (Fin.last H, z) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hm0 : (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead x) (Fin.last H, z) = 0 := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun z' _ ↦ ?_
        have hne : H + 1 ≠ k'.1 := by omega
        simp [ieQipQuadMat, hne]
      rw [hm0, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hrow :
        (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead x) (k.castSucc, z) =
          -θIE k.succ *
            (((fovMask ρObs)ᵀ * diagVec (σ k.succ) * fovMask ρObs) *ᵥ x k.succ) z := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k.succ]
      · rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ ↦ ?_
        simp only [ieQipQuadMat, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, ↓reduceIte,
          flattenLookahead_apply]
        ring
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        have hne : k.1 + 1 ≠ k'.1 := by
          intro heq
          apply hk'
          exact Fin.ext (by simpa [Fin.val_succ] using heq.symm)
        simp [ieQipQuadMat, hne]
      · intro hnot
        exact (hnot (Finset.mem_univ k.succ)).elim
    rw [hrow, flattenLookahead_apply]
    ring
  rw [hlinSplit, hquadSplit, ieQuadSinglePeriodContrib_eq_bilinear]
  simp_rw [ieQuadSinglePeriodContrib_eq_bilinear, sub_eq_add_neg, Finset.sum_add_distrib,
    neg_mul]
  ring

/-- Optimality predicate for the multi-stage interval-estimation lookahead QIP (maximizing
`ieDlaObjective` over `IsLookaheadFeasible`). -/
def IsIeDlaOptimal {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ} (ρObs dMax : ℝ)
    (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ) (R₀ : Z → ℝ)
    (xStar : Fin (H + 1) → Z → ℝ) : Prop :=
  IsLookaheadFeasible dMax R₀ xStar ∧
    ∀ x, IsLookaheadFeasible dMax R₀ x →
      ieDlaObjective ρObs μ σ θIE R₀ x ≤ ieDlaObjective ρObs μ σ θIE R₀ xStar

/-- Whenever `0 ≤ dMax` and `R₀` is a one-hot position vector, the `IE-DLA` QIP attains a global
maximum over `IsLookaheadFeasible`, simultaneously maximizing the stacked QIP objective. -/
theorem exists_isIeDlaOptimal {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] {H : ℕ} (ρObs : ℝ)
    {dMax : ℝ} (hd : 0 ≤ dMax) (μ σ : Fin (H + 1) → Z → ℝ) (θIE : Fin (H + 1) → ℝ)
    {R₀ : Z → ℝ} (hR₀ : IsOneHotDecision R₀) :
    ∃ xStar, IsIeDlaOptimal ρObs dMax μ σ θIE R₀ xStar ∧
      ∀ x, IsLookaheadFeasible dMax R₀ x →
        ieQipLinVec ρObs μ σ θIE R₀ ⬝ᵥ flattenLookahead x +
            flattenLookahead x ⬝ᵥ (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead x) ≤
          ieQipLinVec ρObs μ σ θIE R₀ ⬝ᵥ flattenLookahead xStar +
            flattenLookahead xStar ⬝ᵥ (ieQipQuadMat ρObs σ θIE *ᵥ flattenLookahead xStar) := by
  obtain ⟨xStar, hfeas, hmax⟩ :=
    exists_lookahead_maximizer hd hR₀ (ieDlaObjective ρObs μ σ θIE R₀)
  refine ⟨xStar, ⟨hfeas, hmax⟩, fun x hx ↦ ?_⟩
  rw [← ieDlaObjective_eq_stacked_qip ρObs μ σ θIE hR₀ hx.1,
    ← ieDlaObjective_eq_stacked_qip ρObs μ σ θIE hR₀ hfeas.1]
  exact hmax x hx

/-- Literal quadratic objective expression from  (line 1109) and
 (line 1118) omitting the coefficient `\theta^{IE}` on the quadratic overlap
deduction term. -/
def ieQuadPaperLiteral {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (μ σ : Z → ℝ) (θIE : ℝ) (rPrev x : Z → ℝ) : ℝ :=
  (fun z ↦ μ z + θIE * σ z) ⬝ᵥ (fovMask ρObs *ᵥ x) -
    (fovMask ρObs *ᵥ rPrev) ⬝ᵥ (diagVec σ *ᵥ (fovMask ρObs *ᵥ x))

/-- Concrete counterexample on `GridZone 2 2` (`ρObs = 30 m`, `dMax = 30 m`, `θIE = 1 / 2`) showing
both discrepancies in : (1) omitting `θIE` from the quadratic overlap term in
/ disagrees strictly with the variance-zeroed
contribution (`-3 ≠ 3`), and (2) taking `arg min` selects a strictly worse
decision (`stay` at `⟨0, 0⟩`, objective `3`) than taking `arg max` (`move` to `⟨0, 1⟩`, objective
`9`). -/
theorem ieDla_paperLiteral_counterexample :
    let R₀ : GridZone 2 2 → ℝ := oneHotDecision ⟨0, 0⟩
    let xStay : Fin 1 → GridZone 2 2 → ℝ := fun _ ↦ oneHotDecision ⟨0, 0⟩
    let xMove : Fin 1 → GridZone 2 2 → ℝ := fun _ ↦ oneHotDecision ⟨0, 1⟩
    let μ : Fin 1 → GridZone 2 2 → ℝ := fun _ z ↦ if z = ⟨1, 1⟩ then 5 else 1
    let σ : Fin 1 → GridZone 2 2 → ℝ := fun _ _ ↦ 4
    let θIE : Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsLookaheadFeasible 30 R₀ xStay ∧ IsLookaheadFeasible 30 R₀ xMove ∧
      ieQuadPaperLiteral 30 (μ 0) (σ 0) (θIE 0) R₀ (xStay 0) ≠
        ieMaskedSinglePeriodContrib 30 (μ 0) (σ 0) (θIE 0) R₀ (xStay 0) ∧
      ieDlaObjective 30 μ σ θIE R₀ xStay < ieDlaObjective 30 μ σ θIE R₀ xMove := by
  intro R₀ xStay xMove μ σ θIE
  have hdist00 : dist (⟨0, 0⟩ : GridZone 2 2) ⟨0, 0⟩ = 0 := dist_self _
  have hdist01 : dist (⟨0, 0⟩ : GridZone 2 2) ⟨0, 1⟩ = 30 := dist_gridZone_adjacent
  have hdist10 : dist (⟨0, 0⟩ : GridZone 2 2) ⟨1, 0⟩ = 30 := by
    rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hdist11 : dist (⟨1, 1⟩ : GridZone 2 2) ⟨0, 0⟩ = Real.sqrt 1800 := by
    rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hdist11_gt : 30 < dist (⟨1, 1⟩ : GridZone 2 2) ⟨0, 0⟩ := by
    rw [hdist11, Real.lt_sqrt (by norm_num)]
    norm_num
  have hdist11_01 : dist (⟨1, 1⟩ : GridZone 2 2) ⟨0, 1⟩ = 30 := by
    rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hdist10_01 : dist (⟨1, 0⟩ : GridZone 2 2) ⟨0, 1⟩ = Real.sqrt 1800 := by
    rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hdist10_01_gt : 30 < dist (⟨1, 0⟩ : GridZone 2 2) ⟨0, 1⟩ := by
    rw [hdist10_01, Real.lt_sqrt (by norm_num)]
    norm_num
  have hfeasStay : IsLookaheadFeasible 30 R₀ xStay :=
    isLookaheadFeasible_const (by norm_num)
      (isOneHotDecision_oneHotDecision (⟨0, 0⟩ : GridZone 2 2))
  have hfeasMove : IsLookaheadFeasible 30 R₀ xMove := by
    rw [isLookaheadFeasible_iff_path]
    exact ⟨fun _ ↦ (⟨0, 1⟩ : GridZone 2 2), fun _ ↦ rfl, by linarith, fun k ↦ Fin.elim0 k⟩
  have hsumGrid : ∀ f : GridZone 2 2 → ℝ,
      ∑ z : GridZone 2 2, f z = f ⟨0, 0⟩ + f ⟨0, 1⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
    intro f
    rw [Fintype.sum_equiv (gridZoneEquivProd 2 2) f
      (fun p ↦ f ((gridZoneEquivProd 2 2).symm p)) (fun _ ↦ by simp),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [gridZoneEquivProd_symm_apply]
    ring
  have hM0 : ∀ z, (fovMask 30 *ᵥ R₀) z = if z = ⟨1, 1⟩ then 0 else 1 := by
    intro z
    classical
    rw [fovMask_mulVec_oneHotDecision_eq_ite_dist]
    rcases z with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    interval_cases r <;> interval_cases c
    · simp
    · change (if dist (⟨0, 1⟩ : GridZone 2 2) ⟨0, 0⟩ ≤ 30 then (1 : ℝ) else 0) =
        if (⟨0, 1⟩ : GridZone 2 2) = ⟨1, 1⟩ then 0 else 1
      rw [dist_comm, hdist01]
      simp [GridZone.ext_iff]
    · change (if dist (⟨1, 0⟩ : GridZone 2 2) ⟨0, 0⟩ ≤ 30 then (1 : ℝ) else 0) =
        if (⟨1, 0⟩ : GridZone 2 2) = ⟨1, 1⟩ then 0 else 1
      rw [dist_comm, hdist10]
      simp [GridZone.ext_iff]
    · simp [hdist11_gt.not_ge]
  have hM1 : ∀ z, (fovMask 30 *ᵥ xMove 0) z = if z = ⟨1, 0⟩ then 0 else 1 := by
    intro z
    classical
    rw [fovMask_mulVec_oneHotDecision_eq_ite_dist]
    rcases z with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    interval_cases r <;> interval_cases c
    · simp [hdist01]
    · simp [dist_self]
    · simp [hdist10_01_gt.not_ge]
    · simp [hdist11_01]
  have hstayQuad : ieQuadSinglePeriodContrib 30 (μ 0) (σ 0) (θIE 0) R₀ (xStay 0) = 3 := by
    rw [ieQuadSinglePeriodContrib_def, dotProduct, dotProduct]
    simp_rw [diagVec_mulVec, hsumGrid, show xStay 0 = R₀ from rfl, hM0]
    norm_num [μ, σ, θIE, GridZone.ext_iff]
  have hstayLit : ieQuadPaperLiteral 30 (μ 0) (σ 0) (θIE 0) R₀ (xStay 0) = -3 := by
    rw [ieQuadPaperLiteral, dotProduct, dotProduct]
    simp_rw [diagVec_mulVec, hsumGrid, show xStay 0 = R₀ from rfl, hM0]
    norm_num [μ, σ, θIE, GridZone.ext_iff]
  have hmoveQuad : ieQuadSinglePeriodContrib 30 (μ 0) (σ 0) (θIE 0) R₀ (xMove 0) = 9 := by
    rw [ieQuadSinglePeriodContrib_def, dotProduct, dotProduct]
    simp_rw [diagVec_mulVec, hsumGrid, hM0, hM1]
    norm_num [μ, σ, θIE, GridZone.ext_iff]
  have hstayMask : ieMaskedSinglePeriodContrib 30 (μ 0) (σ 0) (θIE 0) R₀ (xStay 0) = 3 := by
    rw [ieMaskedSinglePeriodContrib_eq_hadamard _ _ _ _ (isOneHotDecision_oneHotDecision _)
      (isOneHotDecision_oneHotDecision _),
      ieHadamardSinglePeriodContrib_eq_quad _ _ _ _ (isOneHotDecision_oneHotDecision _)]
    exact hstayQuad
  have hstayObj : ieDlaObjective 30 μ σ θIE R₀ xStay = 3 := by
    rw [ieDlaObjective_eq_boundary_add_sum _ _ _ _ (isOneHotDecision_oneHotDecision _)
      (fun _ ↦ isOneHotDecision_oneHotDecision _),
      Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), add_zero]
    exact hstayQuad
  have hmoveObj : ieDlaObjective 30 μ σ θIE R₀ xMove = 9 := by
    rw [ieDlaObjective_eq_boundary_add_sum _ _ _ _ (isOneHotDecision_oneHotDecision _)
      (fun _ ↦ isOneHotDecision_oneHotDecision _),
      Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), add_zero]
    exact hmoveQuad
  exact ⟨hfeasStay, hfeasMove, by linarith, by linarith⟩

/-- Lookahead marginal burning-cost mean `\tilde{\mu}_{tt'z} = \tilde{E}[r_z \Delta Q]` for zone
cost `r` and burning-fuel increment `ΔQ` under probability measure `P`. -/
def ieLookaheadMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) (ΔQ : Ω → ℝ) : ℝ :=
  ∫ ω, r * ΔQ ω ∂P

/-- Definitional unfolding of `ieLookaheadMean`. -/
theorem ieLookaheadMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (ΔQ : Ω → ℝ) : ieLookaheadMean P r ΔQ = ∫ ω, r * ΔQ ω ∂P := by
  rfl

/-- Linearity of `ieLookaheadMean` with respect to the zone cost `r`. -/
theorem ieLookaheadMean_eq_mul_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (ΔQ : Ω → ℝ) : ieLookaheadMean P r ΔQ = r * ∫ ω, ΔQ ω ∂P := by
  rw [ieLookaheadMean_def, integral_const_mul]

/-- Repaired scale-consistent lookahead standard deviation
`\tilde{\sigma}_{tt'z} = r_z \sqrt{\tilde{E}[(\Delta Q)^2] - (\tilde{E}[\Delta Q])^2}` of the
cost-weighted burning-fuel increment `r_z \Delta Q` under `P`. -/
def ieLookaheadStd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) (ΔQ : Ω → ℝ) : ℝ :=
  r * Real.sqrt ((∫ ω, (ΔQ ω) ^ 2 ∂P) - (∫ ω, ΔQ ω ∂P) ^ 2)

/-- Definitional unfolding of `ieLookaheadStd`. -/
theorem ieLookaheadStd_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (ΔQ : Ω → ℝ) :
    ieLookaheadStd P r ΔQ = r * Real.sqrt ((∫ ω, (ΔQ ω) ^ 2 ∂P) - (∫ ω, ΔQ ω ∂P) ^ 2) := by
  rfl

/-- Literal source expression for the lookahead standard deviation (`WF_Belief.tex`, line 1101),
inserting the cost-scaled mean `\tilde{\mu}_{tt'z} = \tilde{E}[r_z \Delta Q]` inside the unscaled
second-moment radical `r_z \sqrt{\tilde{E}[(\Delta Q)^2] - \tilde{\mu}_{tt'z}^2}`. -/
def ieLookaheadStdPaperLiteral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (ΔQ : Ω → ℝ) : ℝ :=
  r * Real.sqrt ((∫ ω, (ΔQ ω) ^ 2 ∂P) - (ieLookaheadMean P r ΔQ) ^ 2)

/-- Definitional unfolding of `ieLookaheadStdPaperLiteral`. -/
theorem ieLookaheadStdPaperLiteral_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (ΔQ : Ω → ℝ) :
    ieLookaheadStdPaperLiteral P r ΔQ =
      r * Real.sqrt ((∫ ω, (ΔQ ω) ^ 2 ∂P) - (ieLookaheadMean P r ΔQ) ^ 2) := by
  rfl

/-- For nonnegative zone cost `r` and square-integrable burning-fuel increment `ΔQ` on a
probability space, `ieLookaheadStd P r ΔQ` equals the standard deviation
`√(Var[r * ΔQ; P])` of the cost-weighted increment. -/
theorem ieLookaheadStd_eq_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r : ℝ} (hr : 0 ≤ r) {ΔQ : Ω → ℝ}
    (hΔQ : MemLp ΔQ 2 P) :
    ieLookaheadStd P r ΔQ = Real.sqrt (variance (fun ω ↦ r * ΔQ ω) P) := by
  have hvar := variance_eq_sub hΔQ
  simp only [Pi.pow_apply] at hvar
  rw [ieLookaheadStd_def, ← hvar, variance_const_mul, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr]

/-- Non-degenerate counterexample on the `10`-particulate multinomial fuel probability space
`fuelMultinomialMeasure 10 p` (`p = (1 / 2, 1 / 2, 0)`, zone cost `r = 2`, burning increment
`ΔQ k = k .burning`) showing that the literal line-1101 radicand
`E[ΔQ²] - (E[r ΔQ])² = -145 / 2` is strictly negative and `ieLookaheadStdPaperLiteral` disagrees
with the strictly positive true standard deviation `ieLookaheadStd = √(Var[r * ΔQ]) > 0`. -/
theorem ieLookaheadStd_paperLiteral_counterexample :
    let p := mkFuelSimplex (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let P := fuelMultinomialMeasure 10 p
    let ΔQ : (FuelCompartment → ℕ) → ℝ := fun k ↦ (k .burning : ℝ)
    let r : ℝ := 2
    (∫ k, (ΔQ k) ^ 2 ∂P) - (ieLookaheadMean P r ΔQ) ^ 2 < 0 ∧
      ieLookaheadStdPaperLiteral P r ΔQ ≠ ieLookaheadStd P r ΔQ ∧
      0 < ieLookaheadStd P r ΔQ ∧
      ieLookaheadStd P r ΔQ = Real.sqrt (variance (fun k ↦ r * ΔQ k) P) := by
  intro p P ΔQ r
  have hb : (p.weights .burning : ℝ) = 1 / 2 := by rw [mkFuelSimplex_weights_burning]; rfl
  have hmQ : Measurable ΔQ :=
    measurable_from_nat.comp (measurable_pi_apply FuelCompartment.burning)
  have hMem : MemLp ΔQ 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hmQ.aestronglyMeasurable).2 ?_
    dsimp only [P]
    rw [fuelMultinomialMeasure_def]
    exact TauCeti.Probability.integrable_multinomialMeasure _ 10 p
  have hmeanQ : ∫ k, ΔQ k ∂P = 5 := by
    dsimp only [ΔQ, P]
    rw [integral_burning_fuelMultinomialMeasure, hb]
    norm_num
  have hmeanLit : ieLookaheadMean P r ΔQ = 10 := by
    rw [ieLookaheadMean_eq_mul_integral, hmeanQ]
    norm_num [r]
  have hvarQ : variance ΔQ P = 5 / 2 := by
    dsimp only [ΔQ, P]
    rw [variance_burning_fuelMultinomialMeasure, hb]
    norm_num
  have hvarSub := variance_eq_sub hMem
  simp only [Pi.pow_apply] at hvarSub
  have hmom2 : ∫ k, (ΔQ k) ^ 2 ∂P = 55 / 2 := by
    have hsub := hvarSub
    rw [hvarQ, hmeanQ] at hsub
    linarith
  have hradNeg : (∫ k, (ΔQ k) ^ 2 ∂P) - (ieLookaheadMean P r ΔQ) ^ 2 < 0 := by
    rw [hmom2, hmeanLit]
    norm_num
  have hlitZero : ieLookaheadStdPaperLiteral P r ΔQ = 0 := by
    rw [ieLookaheadStdPaperLiteral_def, Real.sqrt_eq_zero_of_nonpos (le_of_lt hradNeg), mul_zero]
  have hrepVal : ieLookaheadStd P r ΔQ = 2 * Real.sqrt (5 / 2) := by
    rw [ieLookaheadStd_def, ← hvarSub, hvarQ]
  have hrepPos : 0 < ieLookaheadStd P r ΔQ := by
    rw [hrepVal]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hscale : ieLookaheadStd P r ΔQ = Real.sqrt (variance (fun k ↦ r * ΔQ k) P) :=
    ieLookaheadStd_eq_sqrt_variance_mul P (by norm_num : (0 : ℝ) ≤ r) hMem
  exact ⟨hradNeg, by linarith [hlitZero, hrepPos], hrepPos, hscale⟩

end IntervalEstimationLookahead

/-! ### 4. Joint intended-domain witness across all policies on `GridZone 2 2` -/

section JointPolicyWitness

/-- Non-degenerate joint intended-domain witness on `GridZone 2 2` (with Euclidean `30 m × 30 m`
metric) simultaneously instantiating `IsHeliDla1Decision`, `IsHeliCfaDlaDecision`,
`IsDroneHybridDecision`, `IsTsDlaOptimal` (ILP), and `IsIeDlaOptimal` (QIP) together with exact
ILP/QIP objective identities and strictly positive optimal values. -/
theorem lookahead_two_two_joint_witness :
    ∃ (r fK pK pQNext fStart : GridZone 2 2 → ℝ)
      (η : GridZone 2 2 → ℕ)
      (qDiff : Fin 2 → Fin 2 → GridZone 2 2 → ℝ)
      (μ σ : Fin 2 → GridZone 2 2 → ℝ)
      (θIE : Fin 2 → ℝ) (batt : Fin 2 → ℝ)
      (xHeliDla1 xHeliCfaDla xHybrid : GridZone 2 2 → ℝ)
      (xTs xIe : Fin 2 → GridZone 2 2 → ℝ),
      let z₀ : GridZone 2 2 := ⟨0, 0⟩
      let R₀ : GridZone 2 2 → ℝ := oneHotDecision z₀
      IsHeliDla1Decision 30 r fK pK xHeliDla1 ∧
      IsHeliCfaDlaDecision 30 r η pQNext fStart 5 xHeliCfaDla ∧
      IsDroneHybridDecision z₀ z₀ 30 30 120 10 0 (fun z ↦ ieMetric (r z) (η z) (pQNext z) 0.75)
        xHybrid ∧
      IsTsDlaOptimal 30 30 r qDiff 100 z₀ batt R₀ xTs ∧
      tsDlaObjective 30 r qDiff 100 z₀ batt xTs =
        tsIlpCostVec 30 r qDiff 100 z₀ batt ⬝ᵥ flattenLookahead xTs ∧
      0 < tsDlaObjective 30 r qDiff 100 z₀ batt xTs ∧
      IsIeDlaOptimal 30 30 μ σ θIE R₀ xIe ∧
      ieDlaObjective 30 μ σ θIE R₀ xIe =
        ieQipLinVec 30 μ σ θIE R₀ ⬝ᵥ flattenLookahead xIe +
          flattenLookahead xIe ⬝ᵥ (ieQipQuadMat 30 σ θIE *ᵥ flattenLookahead xIe) ∧
      0 < ieDlaObjective 30 μ σ θIE R₀ xIe := by
  let z₀ : GridZone 2 2 := ⟨0, 0⟩
  let R₀ : GridZone 2 2 → ℝ := oneHotDecision z₀
  let r : GridZone 2 2 → ℝ := fun _ ↦ 2
  let fK : GridZone 2 2 → ℝ := fun _ ↦ 3 / 5
  let pK : GridZone 2 2 → ℝ := fun _ ↦ 1 / 5
  let pQNext : GridZone 2 2 → ℝ := fun _ ↦ 1 / 5
  let fStart : GridZone 2 2 → ℝ := fun z ↦ priorStartProb (fK z) (pK z)
  let η : GridZone 2 2 → ℕ := fun _ ↦ 10
  let qDiff : Fin 2 → Fin 2 → GridZone 2 2 → ℝ := fun _ _ _ ↦ 1
  let μ : Fin 2 → GridZone 2 2 → ℝ := fun _ _ ↦ 2
  let σ : Fin 2 → GridZone 2 2 → ℝ := fun _ _ ↦ 1
  let θIE : Fin 2 → ℝ := fun _ ↦ 3 / 4
  let batt : Fin 2 → ℝ := fun _ ↦ 100
  obtain ⟨xHeliDla1, hDla1⟩ := exists_isHeliDla1Decision (Z := GridZone 2 2) 30 r fK pK
  obtain ⟨xHeliCfaDla, hCfaDla⟩ :=
    exists_isHeliCfaDlaDecision (Z := GridZone 2 2) 30 r η pQNext fStart 5
  obtain ⟨xHybrid, hHybrid⟩ :=
    exists_isDroneHybridDecision z₀ z₀ 30 (by norm_num : (0 : ℝ) ≤ 30) 120 10 0
      (fun z ↦ ieMetric (r z) (η z) (pQNext z) 0.75)
  obtain ⟨xTs, hTs, _⟩ :=
    exists_isTsDlaOptimal (m := 2) (H := 1) (by norm_num) 30 (by norm_num : (0 : ℝ) ≤ 30)
      r qDiff 100 z₀ batt (isOneHotDecision_oneHotDecision z₀)
  obtain ⟨xIe, hIe, _⟩ :=
    exists_isIeDlaOptimal (H := 1) 30 (by norm_num : (0 : ℝ) ≤ 30) μ σ θIE
      (isOneHotDecision_oneHotDecision z₀)
  have hconstFeas : IsLookaheadFeasible (H := 1) 30 R₀ (fun _ ↦ R₀) :=
    isLookaheadFeasible_const (by norm_num) (isOneHotDecision_oneHotDecision z₀)
  have hTsPos : 0 < tsDlaObjective 30 r qDiff 100 z₀ batt xTs := by
    have hle := hTs.2 (fun _ ↦ R₀) hconstFeas
    have hconstPos : 0 < tsDlaObjective 30 r qDiff 100 z₀ batt (fun _ ↦ R₀) := by
      rw [tsDlaObjective_def]
      have hterm : ∀ k : Fin 2, 0 < tsSinglePeriodContrib 30 r (fun _ ↦ 1) 100 z₀ 100 R₀ := by
        intro _
        rw [tsSinglePeriodContrib_def, batteryFailIndicator_of_ne_zero z₀ (by norm_num), mul_zero,
          sub_zero]
        have hmem : z₀ ∈ droneObsSet 30 R₀ := by
          simp [R₀, dist_self]
        have hsingle : r z₀ * 1 ≤ ∑ z ∈ droneObsSet 30 R₀, r z * (1 : ℝ) :=
          Finset.single_le_sum (f := fun z ↦ r z * (1 : ℝ)) (fun _ _ ↦ by norm_num [r]) hmem
        have hr0 : (0 : ℝ) < r z₀ * 1 := by norm_num [r]
        linarith
      have hinner : ∀ i : Fin 2,
          0 < ∑ k : Fin 2, tsSinglePeriodContrib 30 r (qDiff i k) 100 z₀ (batt k) R₀ := fun _ ↦
        Finset.sum_pos (fun k _ ↦ hterm k) Finset.univ_nonempty
      exact mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ hinner i) Finset.univ_nonempty)
    exact lt_of_lt_of_le hconstPos hle
  have hIePos : 0 < ieDlaObjective 30 μ σ θIE R₀ xIe := by
    have hle := hIe.2 (fun _ ↦ R₀) hconstFeas
    have hconstPos : 0 < ieDlaObjective 30 μ σ θIE R₀ (fun _ ↦ R₀) := by
      rw [ieDlaObjective_def]
      have hterm : ∀ k : Fin 2,
          0 < ieMaskedSinglePeriodContrib 30 (μ k) (σ k) (θIE k)
            (lookaheadPos R₀ (fun _ ↦ R₀) k) R₀ := by
        intro k
        classical
        rw [ieMaskedSinglePeriodContrib_def]
        have hmem : z₀ ∈ droneObsSet 30 R₀ := by simp [R₀, dist_self]
        refine Finset.sum_pos (fun z _ ↦ ?_) ⟨z₀, hmem⟩
        split_ifs <;> norm_num [μ, σ, θIE]
      exact Finset.sum_pos (fun k _ ↦ hterm k) Finset.univ_nonempty
    exact lt_of_lt_of_le hconstPos hle
  exact ⟨r, fK, pK, pQNext, fStart, η, qDiff, μ, σ, θIE, batt,
    xHeliDla1, xHeliCfaDla, xHybrid, xTs, xIe,
    hDla1, hCfaDla, hHybrid, hTs,
    tsDlaObjective_eq_ilp_dotProduct (by norm_num) 30 r qDiff 100 z₀ batt hTs.1.1,
    hTsPos, hIe,
    ieDlaObjective_eq_stacked_qip 30 μ σ θIE (isOneHotDecision_oneHotDecision z₀) hIe.1.1,
    hIePos⟩

end JointPolicyWitness

end Papers.arxiv_2301_07013

end

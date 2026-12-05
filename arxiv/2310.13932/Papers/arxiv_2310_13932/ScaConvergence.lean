module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Jiacheng Jiang, Imran
   Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial
   Multi-User Covert Communications", arXiv:2310.13932 (v1), https://arxiv.org/abs/2310.13932v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2310_13932.SystemModel
public import Papers.arxiv_2310_13932.SingleAntennaDetection
public import Papers.arxiv_2310_13932.MultiAntennaDetection
public import Papers.arxiv_2310_13932.ScaSubproblems
public import Papers.arxiv_2310_13932.ComplexityAndBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive Convex Approximation Convergence, Surrogate Tangency, and KKT Stationarity

Outer-loop successive convex approximation (SCA) iterate sequences, distance-slack tightening,
monotone objective ascent, convergence to the common limit of epigraph and true minimum user
average covert rate, finite-step stopping under tolerance $\hat{\xi} > 0$, exact first-order
derivative and Fréchet-derivative tangency of all SCA Taylor surrogates, the Marks–Wright
stationarity theorem for inner-approximation limit points, and positive-power benchmark sequence
witnesses for `arXiv:2310.13932v1`.

## Main definitions
- Iterates & self-anchoring: `ScaIterate`, `ScaIterate.toAnchor`, `tightAnchor`, `tightSlacks`,
  `tightIterate`, `maxCovertRate`.
- SCA sequences & stopping: `IsSingleAntennaScaSeq`, `IsMultiAntennaScaSeq`,
  `IsTightSingleAntennaScaSeq`, `IsTightMultiAntennaScaSeq`, `Alg1Terminates`, `constScaSeq`.
- KKT stationarity: `IsKktPoint`, `IsSubproblemKktPoint`.

## Main results
- Tight self-anchoring & feasibility preservation: `tight_reanchor_feasibleP1_2`,
  `tight_reanchor_feasibleP1_4`, `scaSeq_feasibleP1_1`, `scaSeq_feasibleExactDepP1_singleAntenna`,
  `scaSeq_feasibleP1_3`, `scaSeq_feasiblePinskerP1`.
- Monotone ascent, convergence & finite termination: `monotone_scaSeq_eta`,
  `monotone_multiAntennaScaSeq_eta`, `bddAbove_scaSeq_eta`, `bddAbove_multiAntennaScaSeq_eta`,
  `tendsto_scaSeq_eta`, `tendsto_multiAntennaScaSeq_eta`,
  `monotone_tightScaSeq_minAvgCovertRate`, `monotone_tightMultiAntennaScaSeq_minAvgCovertRate`,
  `tendsto_tightScaSeq_minAvgCovertRate_eq_eta`,
  `tendsto_tightMultiAntennaScaSeq_minAvgCovertRate_eq_eta`, `exists_alg1_finite_termination`,
  `exists_alg1_multiAntenna_finite_termination`.
- First-order surrogate tangency: `hasDerivAt_rateTaylorLower`, `hasDerivAt_slotRate_of_dist`,
  `hasDerivAt_logPowerTaylorUpper`, `hasDerivAt_invSlackTaylorLower`,
  `hasFDerivAt_distSqTaylorLower`, `hasFDerivAt_norm_sq_sub`, `fderiv_distSqTaylorLower_self`.
- Marks & Wright (1978) KKT limit theorem: `tendsto_subseq_next_of_asymptotic_reg`,
  `marks_wright_kkt_limit`, `marks_wright_kkt_limit_of_asymptotic_reg`.
- Table I benchmark witnesses: `isSingleAntennaScaSeq_constScaSeq`,
  `isMultiAntennaScaSeq_constScaSeq`, `isTightSingleAntennaScaSeq_constScaSeq`,
  `isTightMultiAntennaScaSeq_constScaSeq`, `exists_tightSingleAntennaScaSeq_table1Scenario1`,
  `exists_tightMultiAntennaScaSeq_table1Scenario1`,
  `exists_tightSingleAntennaScaSeq_table1Scenario2`,
  `exists_tightMultiAntennaScaSeq_table1Scenario2`.

## Source correspondence
Anchored to `arXiv:2310.13932v1`:
- Section III-B, Algorithm 1: `ScaIterate`, `ScaIterate.toAnchor`,
  `tightAnchor`, `tightSlacks`, `tight_reanchor_feasibleP1_2`, `IsSingleAntennaScaSeq`,
  `IsTightSingleAntennaScaSeq`, `Alg1Terminates`, `exists_alg1_finite_termination`.
- Section III-C (, KKT convergence):
  `hasDerivAt_rateTaylorLower`, `hasDerivAt_logPowerTaylorUpper`, `hasDerivAt_invSlackTaylorLower`,
  `hasFDerivAt_distSqTaylorLower`, `IsKktPoint`, `IsSubproblemKktPoint`, `marks_wright_kkt_limit`,
  `tendsto_subseq_next_of_asymptotic_reg`.
- Section IV (, Algorithm 1 extension to
  multi-antenna wardens, ): `tight_reanchor_feasibleP1_4`, `IsMultiAntennaScaSeq`,
  `IsTightMultiAntennaScaSeq`, `scaSeq_feasibleP1_3`, `scaSeq_feasiblePinskerP1`,
  `monotone_tightMultiAntennaScaSeq_minAvgCovertRate`,
  `tendsto_tightMultiAntennaScaSeq_minAvgCovertRate_eq_eta`,
  `exists_alg1_multiAntenna_finite_termination`.
- Section V, Table I: positive-power stationary SCA sequence witnesses for
  Scenarios 1 and 2 (`exists_tightSingleAntennaScaSeq_table1Scenario1`,
  `exists_tightMultiAntennaScaSeq_table1Scenario1`,
  `exists_tightSingleAntennaScaSeq_table1Scenario2`,
  `exists_tightMultiAntennaScaSeq_table1Scenario2`).

## Formalization Notes
None.
-/

@[expose] public section

open scoped BigOperators MatrixOrder Topology

namespace Papers.arxiv_2310_13932

/-! ### 1. SCA Iterates, Tight Self-Anchoring, and Feasibility Preservation -/
section ScaIterates

/-- Pure-data iterate `(plan, sl)` generated at one outer step of the iterative successive
convex approximation procedure. -/
@[ext]
structure ScaIterate (p : AerialCovertParams) where
  /-- Primal UAV transmit power and trajectory control plan at the current iteration. -/
  plan : UavControlPlan p
  /-- Auxiliary slack and epigraph variables at the current iteration. -/
  sl : ScaSlackVars p

/-- Extracts the SCA expansion anchor `(PSl, qSl, cl, dl)` directly from an iterate's primal
plan and distance-slack variables. -/
def ScaIterate.toAnchor {p : AerialCovertParams} (it : ScaIterate p) : ScaAnchor p where
  PSl := it.plan.PS; qSl := it.plan.qS; cl := it.sl.c; dl := it.sl.d
lemma ScaIterate.toAnchor_def {p : AerialCovertParams} (it : ScaIterate p) :
    it.toAnchor = { PSl := it.plan.PS, qSl := it.plan.qS, cl := it.sl.c, dl := it.sl.d } := rfl
@[simp, grind =] lemma ScaIterate.toAnchor_PSl {p : AerialCovertParams} (it : ScaIterate p) :
    it.toAnchor.PSl = it.plan.PS := rfl
@[simp, grind =] lemma ScaIterate.toAnchor_qSl {p : AerialCovertParams} (it : ScaIterate p) :
    it.toAnchor.qSl = it.plan.qS := rfl
@[simp, grind =] lemma ScaIterate.toAnchor_cl {p : AerialCovertParams} (it : ScaIterate p) :
    it.toAnchor.cl = it.sl.c := rfl
@[simp, grind =] lemma ScaIterate.toAnchor_dl {p : AerialCovertParams} (it : ScaIterate p) :
    it.toAnchor.dl = it.sl.d := rfl

/-- Distance-tightened SCA expansion anchor at `(plan, sl)`, setting user distance anchors
`dl k n` to the exact squared distances `‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2`. -/
noncomputable def tightAnchor (p : AerialCovertParams) (plan : UavControlPlan p)
    (sl : ScaSlackVars p) : ScaAnchor p where
  PSl := plan.PS; qSl := plan.qS; cl := sl.c
  dl := fun k n ↦ ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2
lemma tightAnchor_def (p : AerialCovertParams) (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    tightAnchor p plan sl =
      { PSl := plan.PS, qSl := plan.qS, cl := sl.c,
        dl := fun k n ↦ ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 } := rfl
@[simp, grind =] lemma tightAnchor_PSl (p : AerialCovertParams) (plan : UavControlPlan p)
    (sl : ScaSlackVars p) : (tightAnchor p plan sl).PSl = plan.PS := rfl
@[simp, grind =] lemma tightAnchor_qSl (p : AerialCovertParams) (plan : UavControlPlan p)
    (sl : ScaSlackVars p) : (tightAnchor p plan sl).qSl = plan.qS := rfl
@[simp, grind =] lemma tightAnchor_cl (p : AerialCovertParams) (plan : UavControlPlan p)
    (sl : ScaSlackVars p) : (tightAnchor p plan sl).cl = sl.c := rfl
@[simp, grind =] lemma tightAnchor_dl (p : AerialCovertParams) (plan : UavControlPlan p)
    (sl : ScaSlackVars p) (k : Fin p.NU) (n : Fin p.Nt) :
    (tightAnchor p plan sl).dl k n = ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 := rfl

/-- Distance- and epigraph-tightened SCA slack variables at `(plan, sl)`, setting user distance
slacks `d k n` to `‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2` and `eta` to
`minAvgCovertRate p hNU plan`. -/
noncomputable def tightSlacks (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : ScaSlackVars p where
  b := sl.b; c := sl.c; v := sl.v; theta := sl.theta
  d := fun k n ↦ ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2
  eta := minAvgCovertRate p hNU plan
lemma tightSlacks_def (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    tightSlacks p hNU plan sl =
      { b := sl.b, c := sl.c, v := sl.v, theta := sl.theta,
        d := fun k n ↦ ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2,
        eta := minAvgCovertRate p hNU plan } := rfl
@[simp, grind =] lemma tightSlacks_b (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : (tightSlacks p hNU plan sl).b = sl.b := rfl
@[simp, grind =] lemma tightSlacks_c (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : (tightSlacks p hNU plan sl).c = sl.c := rfl
@[simp, grind =] lemma tightSlacks_v (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : (tightSlacks p hNU plan sl).v = sl.v := rfl
@[simp, grind =] lemma tightSlacks_theta (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    (tightSlacks p hNU plan sl).theta = sl.theta := rfl
@[simp, grind =] lemma tightSlacks_d (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) (k : Fin p.NU) (n : Fin p.Nt) :
    (tightSlacks p hNU plan sl).d k n = ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 := rfl
@[simp, grind =] lemma tightSlacks_eta (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    (tightSlacks p hNU plan sl).eta = minAvgCovertRate p hNU plan := rfl

/-- Physical Shannon-capacity upper bound
$\log_2(1 + (P_{\max}/\sigma^2)(\rho_0 / H_S^2))$ on the achievable covert rate. -/
noncomputable def maxCovertRate (p : AerialCovertParams) : ℝ :=
  Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2))
lemma maxCovertRate_def (p : AerialCovertParams) :
    maxCovertRate p = Real.logb 2 (1 + (p.Pmax / p.sigmaSq) * (p.rho0 / p.HS ^ 2)) := rfl

private def FeasibleScaSub (p : AerialCovertParams) (gammaMax Kfac : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) : Prop :=
  TrajectoryAndPowerValid p plan ∧ sl.Positive p ∧
  (∀ k n, ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 ≤ sl.d k n) ∧
  (∀ k, sl.eta ≤ (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
    rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n) (sl.d k n) (anc.dl k n)) ∧
  (∀ m n, Real.log Kfac + logPowerTaylorUpper p.rho0 (plan.PS n) (anc.PSl n) ≤
    Real.log (gammaMax * sl.b m n) + Real.log (sl.v m n)) ∧
  (∀ m n, sl.b m n ≤
    Kfac * p.rho0 * p.PJ * invSlackTaylorLower (sl.c m n) (anc.cl m n) + p.sigmaSq) ∧
  (∀ m n, (‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2 ≤ sl.c m n) ∧
  (∀ m n, 0 ≤ sl.theta m n) ∧
  (∀ m n, 0 ≤ wardenDiskSProcedureLinearMatrix (plan.qS n) (p.qWHat m) p.HS (p.rW m)
    (sl.v m n) (sl.theta m n) (distSqTaylorLower (plan.qS n) (anc.qSl n) (p.qWHat m)))

private lemma feasibleP1_2_iff_sub (p : AerialCovertParams) (gammaMax : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    FeasibleP1_2 p gammaMax anc plan sl ↔ FeasibleScaSub p gammaMax 1 anc plan sl := by
  rw [feasibleP1_2_def]; simp [FeasibleScaSub]

private lemma feasibleP1_4_iff_sub (p : AerialCovertParams) (gammaMax : ℝ) (anc : ScaAnchor p)
    (plan : UavControlPlan p) (sl : ScaSlackVars p) :
    FeasibleP1_4 p gammaMax anc plan sl ↔ FeasibleScaSub p gammaMax (p.K : ℝ) anc plan sl := by
  rw [feasibleP1_4_def]; simp [FeasibleScaSub]

private lemma minAvgCovertRate_le_tight_surrogate {p : AerialCovertParams} (hp : p.Admissible)
    (plan : UavControlPlan p) (hPS : ∀ n, 0 ≤ plan.PS n) (k : Fin p.NU) :
    minAvgCovertRate p hp.nu_pos plan ≤
      (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt,
        rateTaylorLower (p.rho0 / p.sigmaSq) (plan.PS n)
          (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) := by
  refine (minAvgCovertRate_le p hp.nu_pos plan k).trans ?_
  rw [avgCovertRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
  have hd_pos : 0 < ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 := by
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg ‖plan.qS n - p.qU k‖]
  have hnum_pos : 0 < (p.rho0 / p.sigmaSq) * plan.PS n +
      (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) := by
    linarith [mul_nonneg (div_nonneg hp.rho0_pos.le hp.sigmaSq_pos.le) (hPS n)]
  rw [rateTaylorLower_self hd_pos hnum_pos, slotCovertRate_def, userSnr_def,
    hSU_sq hp, losChannelPower_def,
    show (p.rho0 / p.sigmaSq) * plan.PS n / (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2) =
      plan.PS n / p.sigmaSq * (p.rho0 / (‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2)) by ring]

private lemma tight_reanchor_sub {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax Kfac : ℝ} (hKfac : 0 ≤ Kfac) {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleScaSub p gammaMax Kfac anc plan sl) (hPS : ∀ n, 0 < plan.PS n) :
    (tightAnchor p plan sl).Positive p ∧
    (tightSlacks p hp.nu_pos plan sl).eta = minAvgCovertRate p hp.nu_pos plan ∧
    FeasibleScaSub p gammaMax Kfac (tightAnchor p plan sl) plan
      (tightSlacks p hp.nu_pos plan sl) := by
  rcases h with ⟨hValid, hsl, _, _, hlog, hb, hc, htheta, hLMI⟩
  have hd_pos : ∀ k n, 0 < ‖plan.qS n - p.qU k‖ ^ 2 + p.HS ^ 2 := fun k n ↦ by
    linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg ‖plan.qS n - p.qU k‖]
  rw [scaAnchor_positive_def]
  refine ⟨⟨hPS, hsl.2.1, hd_pos⟩, rfl, hValid, ⟨hsl.1, hsl.2.1, hsl.2.2.1, hd_pos⟩,
    fun _ _ ↦ le_rfl, fun k ↦ minAvgCovertRate_le_tight_surrogate hp plan (fun n ↦ (hPS n).le) k,
    ?_, ?_, hc, htheta, fun m n ↦ ?_⟩
  · intro m n
    simp only [tightAnchor_PSl, tightSlacks_b, tightSlacks_v, logPowerTaylorUpper_self]
    linarith [log_le_logPowerTaylorUpper hp.rho0_pos (hPS n) (hAnc.1 n), hlog m n]
  · intro m n
    simp only [tightSlacks_b, tightSlacks_c, tightAnchor_cl, invSlackTaylorLower_self]
    have hinv := invSlackTaylorLower_le_inv (hsl.2.1 m n) (hAnc.2.1 m n)
    have hKPJ : 0 ≤ Kfac * p.rho0 * p.PJ :=
      mul_nonneg (mul_nonneg hKfac hp.rho0_pos.le) hp.pj_nonneg
    exact (hb m n).trans (by linarith [mul_le_mul_of_nonneg_left hinv hKPJ])
  · simp only [tightSlacks_v, tightSlacks_theta, tightAnchor_qSl, distSqTaylorLower_self,
      wardenDiskSProcedureLinearMatrix_norm_sq]
    exact le_trans (hLMI m n)
      (wardenDiskSProcedureLinearMatrix_le_wardenDiskSProcedureMatrix _ _ _ _ _ _
        (distSqTaylorLower_le_norm_sq _ _ _))

/-- **Tight distance-slack self-anchoring for single-antenna subproblems**: if `(plan, sl)` is
feasible at `anc` with strictly positive transmit power, re-anchoring at `tightAnchor p plan sl`
with `tightSlacks p hp.nu_pos plan sl` preserves anchor positivity and feasibility while achieving
`eta = minAvgCovertRate p hp.nu_pos plan`. -/
theorem tight_reanchor_feasibleP1_2 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleP1_2 p gammaMax anc plan sl) (hPS : ∀ n, 0 < plan.PS n) :
    (tightAnchor p plan sl).Positive p ∧
    (tightSlacks p hp.nu_pos plan sl).eta = minAvgCovertRate p hp.nu_pos plan ∧
    FeasibleP1_2 p gammaMax (tightAnchor p plan sl) plan (tightSlacks p hp.nu_pos plan sl) := by
  have hr := tight_reanchor_sub hp zero_le_one hAnc
    ((feasibleP1_2_iff_sub p gammaMax anc plan sl).mp h) hPS
  exact ⟨hr.1, hr.2.1, (feasibleP1_2_iff_sub _ _ _ _ _).mpr hr.2.2⟩

/-- **Tight distance-slack self-anchoring for multi-antenna subproblems**: if `(plan, sl)` is
feasible at `anc` with strictly positive transmit power, re-anchoring at `tightAnchor p plan sl`
with `tightSlacks p hp.nu_pos plan sl` preserves anchor positivity and feasibility while achieving
`eta = minAvgCovertRate p hp.nu_pos plan`. -/
theorem tight_reanchor_feasibleP1_4 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p)
    {plan : UavControlPlan p} {sl : ScaSlackVars p}
    (h : FeasibleP1_4 p gammaMax anc plan sl) (hPS : ∀ n, 0 < plan.PS n) :
    (tightAnchor p plan sl).Positive p ∧
    (tightSlacks p hp.nu_pos plan sl).eta = minAvgCovertRate p hp.nu_pos plan ∧
    FeasibleP1_4 p gammaMax (tightAnchor p plan sl) plan (tightSlacks p hp.nu_pos plan sl) := by
  have hr := tight_reanchor_sub hp (Nat.cast_nonneg _) hAnc
    ((feasibleP1_4_iff_sub p gammaMax anc plan sl).mp h) hPS
  exact ⟨hr.1, hr.2.1, (feasibleP1_4_iff_sub _ _ _ _ _).mpr hr.2.2⟩

/-! ### 2. SCA Iterate Sequences, Monotone Ascent, Convergence, and Finite Termination -/

/-- Valid outer-loop SCA iterate sequence for single-antenna wardens: every iterate has
strictly positive transmit power, `(seq 0)` is self-feasible, and each `(seq (l + 1))` is
feasible around `(seq l).toAnchor` with nondecreasing epigraph objective `eta`. -/
def IsSingleAntennaScaSeq (p : AerialCovertParams) (gammaMax : ℝ)
    (seq : ℕ → ScaIterate p) : Prop :=
  (∀ l n, 0 < (seq l).plan.PS n) ∧
  FeasibleP1_2 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
  ∀ l : ℕ, FeasibleP1_2 p gammaMax (seq l).toAnchor (seq (l + 1)).plan (seq (l + 1)).sl ∧
    (seq l).sl.eta ≤ (seq (l + 1)).sl.eta
lemma isSingleAntennaScaSeq_def (p : AerialCovertParams) (gammaMax : ℝ) (seq : ℕ → ScaIterate p) :
    IsSingleAntennaScaSeq p gammaMax seq ↔
      (∀ l n, 0 < (seq l).plan.PS n) ∧
      FeasibleP1_2 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
      ∀ l : ℕ, FeasibleP1_2 p gammaMax (seq l).toAnchor (seq (l + 1)).plan (seq (l + 1)).sl ∧
        (seq l).sl.eta ≤ (seq (l + 1)).sl.eta := Iff.rfl

/-- Valid outer-loop SCA iterate sequence for multi-antenna wardens: every iterate has
strictly positive transmit power, `(seq 0)` is self-feasible, and each `(seq (l + 1))` is
feasible around `(seq l).toAnchor` with nondecreasing epigraph objective `eta`. -/
def IsMultiAntennaScaSeq (p : AerialCovertParams) (gammaMax : ℝ)
    (seq : ℕ → ScaIterate p) : Prop :=
  (∀ l n, 0 < (seq l).plan.PS n) ∧
  FeasibleP1_4 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
  ∀ l : ℕ, FeasibleP1_4 p gammaMax (seq l).toAnchor (seq (l + 1)).plan (seq (l + 1)).sl ∧
    (seq l).sl.eta ≤ (seq (l + 1)).sl.eta
lemma isMultiAntennaScaSeq_def (p : AerialCovertParams) (gammaMax : ℝ) (seq : ℕ → ScaIterate p) :
    IsMultiAntennaScaSeq p gammaMax seq ↔
      (∀ l n, 0 < (seq l).plan.PS n) ∧
      FeasibleP1_4 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
      ∀ l : ℕ, FeasibleP1_4 p gammaMax (seq l).toAnchor (seq (l + 1)).plan (seq (l + 1)).sl ∧
        (seq l).sl.eta ≤ (seq (l + 1)).sl.eta := Iff.rfl

/-- Distance-tightened outer-loop SCA iterate sequence for single-antenna wardens, where step
`l + 1` is feasible around `tightAnchor p (seq l).plan (seq l).sl` and achieves at least the
true minimum average covert rate `minAvgCovertRate p hNU (seq l).plan`. -/
def IsTightSingleAntennaScaSeq (p : AerialCovertParams) (hNU : 0 < p.NU)
    (gammaMax : ℝ) (seq : ℕ → ScaIterate p) : Prop :=
  (∀ l n, 0 < (seq l).plan.PS n) ∧
  FeasibleP1_2 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
  ∀ l : ℕ, FeasibleP1_2 p gammaMax (tightAnchor p (seq l).plan (seq l).sl)
      (seq (l + 1)).plan (seq (l + 1)).sl ∧
    minAvgCovertRate p hNU (seq l).plan ≤ (seq (l + 1)).sl.eta
lemma isTightSingleAntennaScaSeq_def (p : AerialCovertParams) (hNU : 0 < p.NU)
    (gammaMax : ℝ) (seq : ℕ → ScaIterate p) :
    IsTightSingleAntennaScaSeq p hNU gammaMax seq ↔
      (∀ l n, 0 < (seq l).plan.PS n) ∧
      FeasibleP1_2 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
      ∀ l : ℕ, FeasibleP1_2 p gammaMax (tightAnchor p (seq l).plan (seq l).sl)
          (seq (l + 1)).plan (seq (l + 1)).sl ∧
        minAvgCovertRate p hNU (seq l).plan ≤ (seq (l + 1)).sl.eta := Iff.rfl

/-- Distance-tightened outer-loop SCA iterate sequence for multi-antenna wardens, where step
`l + 1` is feasible around `tightAnchor p (seq l).plan (seq l).sl` and achieves at least the
true minimum average covert rate `minAvgCovertRate p hNU (seq l).plan`. -/
def IsTightMultiAntennaScaSeq (p : AerialCovertParams) (hNU : 0 < p.NU)
    (gammaMax : ℝ) (seq : ℕ → ScaIterate p) : Prop :=
  (∀ l n, 0 < (seq l).plan.PS n) ∧
  FeasibleP1_4 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
  ∀ l : ℕ, FeasibleP1_4 p gammaMax (tightAnchor p (seq l).plan (seq l).sl)
      (seq (l + 1)).plan (seq (l + 1)).sl ∧
    minAvgCovertRate p hNU (seq l).plan ≤ (seq (l + 1)).sl.eta
lemma isTightMultiAntennaScaSeq_def (p : AerialCovertParams) (hNU : 0 < p.NU)
    (gammaMax : ℝ) (seq : ℕ → ScaIterate p) :
    IsTightMultiAntennaScaSeq p hNU gammaMax seq ↔
      (∀ l n, 0 < (seq l).plan.PS n) ∧
      FeasibleP1_4 p gammaMax (seq 0).toAnchor (seq 0).plan (seq 0).sl ∧
      ∀ l : ℕ, FeasibleP1_4 p gammaMax (tightAnchor p (seq l).plan (seq l).sl)
          (seq (l + 1)).plan (seq (l + 1)).sl ∧
        minAvgCovertRate p hNU (seq l).plan ≤ (seq (l + 1)).sl.eta := Iff.rfl

/-- Stopping criterion of the outer SCA loop at iteration `L` with tolerance `ξHat`: the
increment of the minimum user average covert rate from step `L` to `L + 1` is at most `ξHat`. -/
def Alg1Terminates (p : AerialCovertParams) (hNU : 0 < p.NU)
    (seq : ℕ → ScaIterate p) (ξHat : ℝ) (L : ℕ) : Prop :=
  minAvgCovertRate p hNU (seq (L + 1)).plan - minAvgCovertRate p hNU (seq L).plan ≤ ξHat
lemma alg1Terminates_def (p : AerialCovertParams) (hNU : 0 < p.NU)
    (seq : ℕ → ScaIterate p) (ξHat : ℝ) (L : ℕ) :
    Alg1Terminates p hNU seq ξHat L ↔
      minAvgCovertRate p hNU (seq (L + 1)).plan -
        minAvgCovertRate p hNU (seq L).plan ≤ ξHat := Iff.rfl

private lemma scaSeq_anchor_positive_of_sl_pos {p : AerialCovertParams}
    {seq : ℕ → ScaIterate p} (hPS : ∀ l n, 0 < (seq l).plan.PS n)
    (hsl : ∀ l, (seq l).sl.Positive p) (l : ℕ) : (seq l).toAnchor.Positive p := by
  rw [scaAnchor_positive_def]
  have hpos := hsl l
  rw [scaSlackVars_positive_def] at hpos
  exact ⟨hPS l, hpos.2.1, hpos.2.2.2⟩

private lemma tightAnchor_positive_of_sl_pos {p : AerialCovertParams} (hp : p.Admissible)
    {seq : ℕ → ScaIterate p} (hPS : ∀ l n, 0 < (seq l).plan.PS n)
    (hsl : ∀ l, (seq l).sl.Positive p) (l : ℕ) :
    (tightAnchor p (seq l).plan (seq l).sl).Positive p := by
  rw [scaAnchor_positive_def]
  have hpos := hsl l
  rw [scaSlackVars_positive_def] at hpos
  refine ⟨hPS l, hpos.2.1, fun k n ↦ ?_⟩
  simp only [tightAnchor_dl]
  linarith [sq_pos_of_pos hp.hs_pos, sq_nonneg ‖(seq l).plan.qS n - p.qU k‖]

private lemma sl_pos_of_steps_P1_2 {p : AerialCovertParams} {gammaMax : ℝ}
    {anc₀ : ScaAnchor p} {ancStep : ℕ → ScaAnchor p} {seq : ℕ → ScaIterate p}
    (h0 : FeasibleP1_2 p gammaMax anc₀ (seq 0).plan (seq 0).sl)
    (hStep : ∀ l, FeasibleP1_2 p gammaMax (ancStep l) (seq (l + 1)).plan (seq (l + 1)).sl)
    (l : ℕ) : (seq l).sl.Positive p := by
  cases l with
  | zero => rw [feasibleP1_2_def] at h0; exact h0.2.1
  | succ l' => have hl := hStep l'; rw [feasibleP1_2_def] at hl; exact hl.2.1

private lemma sl_pos_of_steps_P1_4 {p : AerialCovertParams} {gammaMax : ℝ}
    {anc₀ : ScaAnchor p} {ancStep : ℕ → ScaAnchor p} {seq : ℕ → ScaIterate p}
    (h0 : FeasibleP1_4 p gammaMax anc₀ (seq 0).plan (seq 0).sl)
    (hStep : ∀ l, FeasibleP1_4 p gammaMax (ancStep l) (seq (l + 1)).plan (seq (l + 1)).sl)
    (l : ℕ) : (seq l).sl.Positive p := by
  cases l with
  | zero => rw [feasibleP1_4_def] at h0; exact h0.2.1
  | succ l' => have hl := hStep l'; rw [feasibleP1_4_def] at hl; exact hl.2.1

/-- Every iterate of a single-antenna SCA sequence is feasible for $\mathcal{P}_{1.1}$. -/
theorem scaSeq_feasibleP1_1 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsSingleAntennaScaSeq p gammaMax seq) (l : ℕ) :
    FeasibleP1_1 p gammaMax (seq l).plan (seq l).sl.eta := by
  have hAnc := scaSeq_anchor_positive_of_sl_pos hSeq.1
    (sl_pos_of_steps_P1_2 hSeq.2.1 fun k ↦ (hSeq.2.2 k).1)
  cases l with
  | zero => exact feasibleP1_1_of_feasibleP1_2 hp hGamma (hAnc 0) hSeq.2.1
  | succ l' => exact feasibleP1_1_of_feasibleP1_2 hp hGamma (hAnc l') (hSeq.2.2 l').1
/-- Every iterate of a single-antenna SCA sequence at `gammaMax1 p.I p.eps` satisfies
`FeasibleExactDepP1`. -/
theorem scaSeq_feasibleExactDepP1_singleAntenna {p : AerialCovertParams} (hp : p.Admissible)
    (heps0 : 0 < p.eps) (heps1 : p.eps < 1) {seq : ℕ → ScaIterate p}
    (hSeq : IsSingleAntennaScaSeq p (gammaMax1 p.I p.eps) seq) (l : ℕ) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ singleAntennaDep p.I
        (singleAntennaNoiseVar0 p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)
        (singleAntennaNoiseVar1 (pl.PS n) ((hSW p qW (pl.qS n)) ^ 2)
          p.PJ ((hJW p qW (pl.qJ n)) ^ 2) p.sigmaSq)) (seq l).plan :=
  feasibleExactDepP1_singleAntenna_of_feasibleP1_1 hp heps0 heps1
    (scaSeq_feasibleP1_1 hp (gammaMax1_pos hp.one_le_i heps0 heps1) hSeq l)

/-- Every iterate of a multi-antenna SCA sequence is feasible for $\mathcal{P}_{1.3}$. -/
theorem scaSeq_feasibleP1_3 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsMultiAntennaScaSeq p gammaMax seq) (l : ℕ) :
    FeasibleP1_3 p gammaMax (seq l).plan (seq l).sl.eta := by
  have hAnc := scaSeq_anchor_positive_of_sl_pos hSeq.1
    (sl_pos_of_steps_P1_4 hSeq.2.1 fun k ↦ (hSeq.2.2 k).1)
  cases l with
  | zero => exact feasibleP1_3_of_feasibleP1_4 hp hGamma (hAnc 0) hSeq.2.1
  | succ l' => exact feasibleP1_3_of_feasibleP1_4 hp hGamma (hAnc l') (hSeq.2.2 l').1
/-- Every iterate of a multi-antenna SCA sequence at `gammaMax2 p.I p.eps` satisfies
`FeasiblePinskerP1`. -/
theorem scaSeq_feasiblePinskerP1 {p : AerialCovertParams} (hp : p.Admissible)
    (heps0 : 0 < p.eps) {seq : ℕ → ScaIterate p}
    (hSeq : IsMultiAntennaScaSeq p (gammaMax2 p.I p.eps) seq) (l : ℕ) :
    FeasiblePinskerP1 p (seq l).plan :=
  feasiblePinskerP1_of_feasibleP1_3 hp heps0
    (scaSeq_feasibleP1_3 hp (gammaMax2_pos hp.one_le_i heps0) hSeq l)
/-- Every iterate of a multi-antenna SCA sequence at `gammaMax2 p.I p.eps` satisfies
`FeasibleExactDepP1`. -/
theorem scaSeq_feasibleExactDepP1_multiAntenna {p : AerialCovertParams} (hp : p.Admissible)
    (heps0 : 0 < p.eps) {seq : ℕ → ScaIterate p}
    (hSeq : IsMultiAntennaScaSeq p (gammaMax2 p.I p.eps) seq) (l : ℕ) :
    FeasibleExactDepP1 p
      (fun pl qW n ↦ multiAntennaDep p.I p.K p.sigmaSq
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2)
        (p.PJ * (hJW p qW (pl.qJ n)) ^ 2 + pl.PS n * (hSW p qW (pl.qS n)) ^ 2)) (seq l).plan :=
  feasibleExactDepP1_multiAntenna_of_feasiblePinskerP1 hp (scaSeq_feasiblePinskerP1 hp heps0 hSeq l)

/-- Every iterate of a tight single-antenna SCA sequence is feasible for $\mathcal{P}_{1.1}$. -/
theorem tightScaSeq_feasibleP1_1 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax seq) (l : ℕ) :
    FeasibleP1_1 p gammaMax (seq l).plan (seq l).sl.eta := by
  have hsl := sl_pos_of_steps_P1_2 hSeq.2.1 fun k ↦ (hSeq.2.2 k).1
  cases l with
  | zero =>
      exact feasibleP1_1_of_feasibleP1_2 hp hGamma
        (scaSeq_anchor_positive_of_sl_pos hSeq.1 hsl 0) hSeq.2.1
  | succ l' =>
      exact feasibleP1_1_of_feasibleP1_2 hp hGamma
        (tightAnchor_positive_of_sl_pos hp hSeq.1 hsl l') (hSeq.2.2 l').1

/-- Every iterate of a tight multi-antenna SCA sequence is feasible for $\mathcal{P}_{1.3}$. -/
theorem tightScaSeq_feasibleP1_3 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax seq) (l : ℕ) :
    FeasibleP1_3 p gammaMax (seq l).plan (seq l).sl.eta := by
  have hsl := sl_pos_of_steps_P1_4 hSeq.2.1 fun k ↦ (hSeq.2.2 k).1
  cases l with
  | zero =>
      exact feasibleP1_3_of_feasibleP1_4 hp hGamma
        (scaSeq_anchor_positive_of_sl_pos hSeq.1 hsl 0) hSeq.2.1
  | succ l' =>
      exact feasibleP1_3_of_feasibleP1_4 hp hGamma
        (tightAnchor_positive_of_sl_pos hp hSeq.1 hsl l') (hSeq.2.2 l').1

/-- Monotone ascent of `eta` along any single-antenna SCA sequence. -/
theorem monotone_scaSeq_eta {p : AerialCovertParams} {gammaMax : ℝ}
    {seq : ℕ → ScaIterate p} (hSeq : IsSingleAntennaScaSeq p gammaMax seq) :
    Monotone (fun l ↦ (seq l).sl.eta) :=
  monotone_nat_of_le_succ fun l ↦ (hSeq.2.2 l).2
/-- Monotone ascent of `eta` along any multi-antenna SCA sequence. -/
theorem monotone_multiAntennaScaSeq_eta {p : AerialCovertParams} {gammaMax : ℝ}
    {seq : ℕ → ScaIterate p} (hSeq : IsMultiAntennaScaSeq p gammaMax seq) :
    Monotone (fun l ↦ (seq l).sl.eta) :=
  monotone_nat_of_le_succ fun l ↦ (hSeq.2.2 l).2

private lemma eta_le_maxCovertRate_of_feasibleP1_1 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {plan : UavControlPlan p} {eta : ℝ}
    (h : FeasibleP1_1 p gammaMax plan eta) : eta ≤ maxCovertRate p := by
  have hiff := (feasibleP1_1_iff hp gammaMax plan eta).mp h
  rw [maxCovertRate_def]
  exact hiff.2.trans (minAvgCovertRate_le_maxRate hp hiff.1.1.1)

private lemma eta_le_maxCovertRate_of_feasibleP1_3 {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {plan : UavControlPlan p} {eta : ℝ}
    (h : FeasibleP1_3 p gammaMax plan eta) : eta ≤ maxCovertRate p := by
  have hiff := (feasibleP1_3_iff hp gammaMax plan eta).mp h
  rw [maxCovertRate_def]
  exact hiff.2.trans (minAvgCovertRate_le_maxRate hp hiff.1.1.1)

/-- Uniform upper bound `maxCovertRate p` on `(seq l).sl.eta` along a single-antenna SCA
sequence. -/
theorem scaSeq_eta_le_maxCovertRate {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsSingleAntennaScaSeq p gammaMax seq) (l : ℕ) : (seq l).sl.eta ≤ maxCovertRate p :=
  eta_le_maxCovertRate_of_feasibleP1_1 hp (scaSeq_feasibleP1_1 hp hGamma hSeq l)
/-- Uniform upper bound `maxCovertRate p` on `(seq l).sl.eta` along a multi-antenna SCA
sequence. -/
theorem multiAntennaScaSeq_eta_le_maxCovertRate {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsMultiAntennaScaSeq p gammaMax seq) (l : ℕ) : (seq l).sl.eta ≤ maxCovertRate p :=
  eta_le_maxCovertRate_of_feasibleP1_3 hp (scaSeq_feasibleP1_3 hp hGamma hSeq l)

/-- Boundedness above of `l ↦ (seq l).sl.eta` by `maxCovertRate p` for single-antenna SCA
sequences. -/
theorem bddAbove_scaSeq_eta {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsSingleAntennaScaSeq p gammaMax seq) : BddAbove (Set.range fun l ↦ (seq l).sl.eta) :=
  ⟨maxCovertRate p, by rintro _ ⟨l, rfl⟩; exact scaSeq_eta_le_maxCovertRate hp hGamma hSeq l⟩
/-- Boundedness above of `l ↦ (seq l).sl.eta` by `maxCovertRate p` for multi-antenna SCA
sequences. -/
theorem bddAbove_multiAntennaScaSeq_eta {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsMultiAntennaScaSeq p gammaMax seq) : BddAbove (Set.range fun l ↦ (seq l).sl.eta) :=
  ⟨maxCovertRate p,
    by rintro _ ⟨l, rfl⟩; exact multiAntennaScaSeq_eta_le_maxCovertRate hp hGamma hSeq l⟩

/-- Convergence of `l ↦ (seq l).sl.eta` to a finite limit `ηStar` along any single-antenna SCA
sequence. -/
theorem tendsto_scaSeq_eta {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsSingleAntennaScaSeq p gammaMax seq) :
    ∃ ηStar : ℝ, Filter.Tendsto (fun l ↦ (seq l).sl.eta) Filter.atTop (nhds ηStar) :=
  ⟨⨆ l, (seq l).sl.eta,
    tendsto_atTop_ciSup (monotone_scaSeq_eta hSeq) (bddAbove_scaSeq_eta hp hGamma hSeq)⟩
/-- Convergence of `l ↦ (seq l).sl.eta` to a finite limit `ηStar` along any multi-antenna SCA
sequence. -/
theorem tendsto_multiAntennaScaSeq_eta {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsMultiAntennaScaSeq p gammaMax seq) :
    ∃ ηStar : ℝ, Filter.Tendsto (fun l ↦ (seq l).sl.eta) Filter.atTop (nhds ηStar) :=
  ⟨⨆ l, (seq l).sl.eta,
    tendsto_atTop_ciSup (monotone_multiAntennaScaSeq_eta hSeq)
      (bddAbove_multiAntennaScaSeq_eta hp hGamma hSeq)⟩

private abbrev ScaSandwich (p : AerialCovertParams) (hNU : 0 < p.NU)
    (seq : ℕ → ScaIterate p) : Prop :=
  Monotone (fun l ↦ (seq l).sl.eta) ∧ Monotone (fun l ↦ minAvgCovertRate p hNU (seq l).plan) ∧
  ∀ l, (seq l).sl.eta ≤ minAvgCovertRate p hNU (seq l).plan ∧
    minAvgCovertRate p hNU (seq l).plan ≤ (seq (l + 1)).sl.eta

private lemma tight_sandwich_of_le {p : AerialCovertParams} (hp : p.Admissible)
    {seq : ℕ → ScaIterate p}
    (hEtaLe : ∀ l, (seq l).sl.eta ≤ minAvgCovertRate p hp.nu_pos (seq l).plan)
    (hRateLe : ∀ l, minAvgCovertRate p hp.nu_pos (seq l).plan ≤ (seq (l + 1)).sl.eta) :
    ScaSandwich p hp.nu_pos seq :=
  ⟨monotone_nat_of_le_succ fun l ↦ (hEtaLe l).trans (hRateLe l),
   monotone_nat_of_le_succ fun l ↦ (hRateLe l).trans (hEtaLe (l + 1)),
   fun l ↦ ⟨hEtaLe l, hRateLe l⟩⟩

private lemma tightSingleAntennaScaSeq_sandwich {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax seq) : ScaSandwich p hp.nu_pos seq :=
  tight_sandwich_of_le hp
    (fun l ↦ ((feasibleP1_1_iff hp gammaMax (seq l).plan (seq l).sl.eta).mp
      (tightScaSeq_feasibleP1_1 hp hGamma hSeq l)).2) (fun l ↦ (hSeq.2.2 l).2)

private lemma tightMultiAntennaScaSeq_sandwich {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax seq) : ScaSandwich p hp.nu_pos seq :=
  tight_sandwich_of_le hp
    (fun l ↦ ((feasibleP1_3_iff hp gammaMax (seq l).plan (seq l).sl.eta).mp
      (tightScaSeq_feasibleP1_3 hp hGamma hSeq l)).2) (fun l ↦ (hSeq.2.2 l).2)

private lemma tendsto_tight_eq_eta_of_sandwich {p : AerialCovertParams} (hp : p.Admissible)
    {seq : ℕ → ScaIterate p} (hBdd : ∀ l, (seq l).sl.eta ≤ maxCovertRate p)
    (hs : ScaSandwich p hp.nu_pos seq) :
    ∃ ηStar : ℝ,
      Filter.Tendsto (fun l ↦ (seq l).sl.eta) Filter.atTop (nhds ηStar) ∧
      Filter.Tendsto (fun l ↦ minAvgCovertRate p hp.nu_pos (seq l).plan) Filter.atTop
        (nhds ηStar) := by
  let ηStar : ℝ := ⨆ l, (seq l).sl.eta
  have hEta : Filter.Tendsto (fun l ↦ (seq l).sl.eta) Filter.atTop (nhds ηStar) :=
    tendsto_atTop_ciSup hs.1 ⟨maxCovertRate p, by rintro _ ⟨l, rfl⟩; exact hBdd l⟩
  have hEtaShift : Filter.Tendsto (fun l ↦ (seq (l + 1)).sl.eta) Filter.atTop (nhds ηStar) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hEta
  exact ⟨ηStar, hEta, tendsto_of_tendsto_of_tendsto_of_le_of_le hEta hEtaShift
    (fun l ↦ (hs.2.2 l).1) (fun l ↦ (hs.2.2 l).2)⟩

/-- Monotone nondecreasing ascent of the true minimum user average covert rate
$l \mapsto \min_k \bar{R}_k((\mathrm{seq}\,l).\mathrm{plan})$ along any tight single-antenna SCA
sequence. -/
theorem monotone_tightScaSeq_minAvgCovertRate {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax seq) :
    Monotone (fun l ↦ minAvgCovertRate p hp.nu_pos (seq l).plan) :=
  (tightSingleAntennaScaSeq_sandwich hp hGamma hSeq).2.1
/-- Monotone nondecreasing ascent of the true minimum user average covert rate
$l \mapsto \min_k \bar{R}_k((\mathrm{seq}\,l).\mathrm{plan})$ along any tight multi-antenna SCA
sequence. -/
theorem monotone_tightMultiAntennaScaSeq_minAvgCovertRate {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax seq) :
    Monotone (fun l ↦ minAvgCovertRate p hp.nu_pos (seq l).plan) :=
  (tightMultiAntennaScaSeq_sandwich hp hGamma hSeq).2.1

/-- Convergence of the true minimum user average covert rate to the exact same limit `ηStar` as
`l ↦ (seq l).sl.eta` along any tight single-antenna SCA sequence. -/
theorem tendsto_tightScaSeq_minAvgCovertRate_eq_eta {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax seq) :
    ∃ ηStar : ℝ,
      Filter.Tendsto (fun l ↦ (seq l).sl.eta) Filter.atTop (nhds ηStar) ∧
      Filter.Tendsto (fun l ↦ minAvgCovertRate p hp.nu_pos (seq l).plan) Filter.atTop
        (nhds ηStar) :=
  tendsto_tight_eq_eta_of_sandwich hp
    (fun l ↦ eta_le_maxCovertRate_of_feasibleP1_1 hp (tightScaSeq_feasibleP1_1 hp hGamma hSeq l))
    (tightSingleAntennaScaSeq_sandwich hp hGamma hSeq)
/-- Convergence of the true minimum user average covert rate to the exact same limit `ηStar` as
`l ↦ (seq l).sl.eta` along any tight multi-antenna SCA sequence. -/
theorem tendsto_tightMultiAntennaScaSeq_minAvgCovertRate_eq_eta {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax seq) :
    ∃ ηStar : ℝ,
      Filter.Tendsto (fun l ↦ (seq l).sl.eta) Filter.atTop (nhds ηStar) ∧
      Filter.Tendsto (fun l ↦ minAvgCovertRate p hp.nu_pos (seq l).plan) Filter.atTop
        (nhds ηStar) :=
  tendsto_tight_eq_eta_of_sandwich hp
    (fun l ↦ eta_le_maxCovertRate_of_feasibleP1_3 hp (tightScaSeq_feasibleP1_3 hp hGamma hSeq l))
    (tightMultiAntennaScaSeq_sandwich hp hGamma hSeq)

private lemma exists_step_diff_le_of_tendsto {r : ℕ → ℝ} {ηStar ξHat : ℝ}
    (hLim : Filter.Tendsto r Filter.atTop (nhds ηStar)) (hXi : 0 < ξHat) :
    ∃ L : ℕ, r (L + 1) - r L ≤ ξHat := by
  obtain ⟨L, hL⟩ := Metric.cauchySeq_iff.mp hLim.cauchySeq ξHat hXi
  refine ⟨L, ?_⟩
  have hdist := hL (L + 1) (Nat.le_succ L) L le_rfl
  rw [Real.dist_eq] at hdist
  exact (le_abs_self _).trans hdist.le

/-- **Finite-step termination of the single-antenna SCA algorithm**: for every stopping
tolerance `ξHat > 0`, there exists an iteration `L : ℕ` where the minimum average covert rate
increment is at most `ξHat`. -/
theorem exists_alg1_finite_termination {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax seq) {ξHat : ℝ} (hXi : 0 < ξHat) :
    ∃ L : ℕ, minAvgCovertRate p hp.nu_pos (seq (L + 1)).plan -
      minAvgCovertRate p hp.nu_pos (seq L).plan ≤ ξHat := by
  obtain ⟨_, _, hLim⟩ := tendsto_tightScaSeq_minAvgCovertRate_eq_eta hp hGamma hSeq
  exact exists_step_diff_le_of_tendsto hLim hXi
/-- **Finite-step termination of the multi-antenna SCA algorithm**: for every stopping
tolerance `ξHat > 0`, there exists an iteration `L : ℕ` where the minimum average covert rate
increment is at most `ξHat`. -/
theorem exists_alg1_multiAntenna_finite_termination {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} (hGamma : 0 < gammaMax) {seq : ℕ → ScaIterate p}
    (hSeq : IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax seq) {ξHat : ℝ} (hXi : 0 < ξHat) :
    ∃ L : ℕ, minAvgCovertRate p hp.nu_pos (seq (L + 1)).plan -
      minAvgCovertRate p hp.nu_pos (seq L).plan ≤ ξHat := by
  obtain ⟨_, _, hLim⟩ := tendsto_tightMultiAntennaScaSeq_minAvgCovertRate_eq_eta hp hGamma hSeq
  exact exists_step_diff_le_of_tendsto hLim hXi

end ScaIterates

/-! ### 3. Exact First-Order Derivative and Fréchet-Derivative Tangency of SCA Surrogates -/

section SurrogateTangency

/-- Exact derivative of the concave rate lower-bound surrogate `rateTaylorLower gamma0 PS d dl`
with respect to `d` at the expansion anchor `d = dl`. -/
theorem hasDerivAt_rateTaylorLower {gamma0 PS dl : ℝ} (hnum : 0 ≤ gamma0 * PS) (hdl : 0 < dl) :
    HasDerivAt (fun d ↦ rateTaylorLower gamma0 PS d dl)
      (-(gamma0 * PS) / (dl * (gamma0 * PS + dl) * Real.log 2)) dl := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 < gamma0 * PS + dl := by linarith
  have h1 : HasDerivAt (fun d ↦ Real.log (gamma0 * PS + d) / Real.log 2)
      ((1 / (gamma0 * PS + dl)) / Real.log 2) dl := by
    have ha : HasDerivAt (fun d ↦ gamma0 * PS + d) 1 dl := by
      simpa using (hasDerivAt_id dl).const_add (gamma0 * PS)
    simpa [one_div] using (ha.log hsum.ne').div_const (Real.log 2)
  have h2 : HasDerivAt (fun _ : ℝ ↦ Real.logb 2 dl) 0 dl := hasDerivAt_const dl _
  have h3 : HasDerivAt (fun d ↦ (d - dl) / (dl * Real.log 2)) (1 / (dl * Real.log 2)) dl := by
    simpa using ((hasDerivAt_id dl).sub_const dl).div_const (dl * Real.log 2)
  convert (h1.sub h2).sub h3 using 1
  · ext d; rw [rateTaylorLower_def, ← Real.log_div_log]; rfl
  · field_simp [hdl.ne', hsum.ne', hlog2.ne']; ring

/-- Exact derivative of the slot covert rate $\log_2(1 + \gamma_0 P_S / d)$ with respect to `d`
at `d = dl`, matching `hasDerivAt_rateTaylorLower`. -/
theorem hasDerivAt_slotRate_of_dist {gamma0 PS dl : ℝ} (hnum : 0 ≤ gamma0 * PS) (hdl : 0 < dl) :
    HasDerivAt (fun d ↦ Real.logb 2 (1 + gamma0 * PS / d))
      (-(gamma0 * PS) / (dl * (gamma0 * PS + dl) * Real.log 2)) dl := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 < gamma0 * PS + dl := by linarith
  have harg_pos : 0 < 1 + gamma0 * PS / dl := by
    have hdiv : 0 ≤ gamma0 * PS / dl := div_nonneg hnum hdl.le; linarith
  have hmul : HasDerivAt (fun d ↦ (gamma0 * PS) * d⁻¹) ((gamma0 * PS) * -(dl ^ 2)⁻¹) dl :=
    (hasDerivAt_inv hdl.ne').const_mul (gamma0 * PS)
  have hadd : HasDerivAt (fun d ↦ 1 + (gamma0 * PS) * d⁻¹) ((gamma0 * PS) * -(dl ^ 2)⁻¹) dl := by
    simpa using hmul.const_add 1
  have hlog := (hadd.log (by simpa [div_eq_mul_inv] using harg_pos.ne')).div_const (Real.log 2)
  convert hlog using 1
  · ext d; simp only [← Real.log_div_log, div_eq_mul_inv]
  · have harg_ne : 1 + gamma0 * PS * dl⁻¹ ≠ 0 := by
      simpa [div_eq_mul_inv] using harg_pos.ne'
    field_simp [hdl.ne', hsum.ne', hlog2.ne', harg_ne]; ring

/-- Exact derivative of `logPowerTaylorUpper rho0 PS PSl` with respect to `PS` at `PS = PSl`. -/
theorem hasDerivAt_logPowerTaylorUpper (rho0 PSl : ℝ) :
    HasDerivAt (fun PS ↦ logPowerTaylorUpper rho0 PS PSl) (1 / PSl) PSl := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ Real.log (rho0 * PSl)) 0 PSl := hasDerivAt_const PSl _
  have h2 : HasDerivAt (fun PS ↦ (PS - PSl) / PSl) (1 / PSl) PSl := by
    simpa using ((hasDerivAt_id PSl).sub_const PSl).div_const PSl
  convert h1.add h2 using 1
  · ext PS; rw [logPowerTaylorUpper_def]; rfl
  · ring
/-- Exact derivative of $\ln(\rho_0 P_S)$ at `PS = PSl`, matching
`hasDerivAt_logPowerTaylorUpper`. -/
theorem hasDerivAt_log_mul_const {rho0 PSl : ℝ} (hrho : 0 < rho0) (hPSl : 0 < PSl) :
    HasDerivAt (fun PS ↦ Real.log (rho0 * PS)) (1 / PSl) PSl := by
  have hmul : HasDerivAt (fun PS ↦ rho0 * PS) rho0 PSl := by
    simpa using (hasDerivAt_id PSl).const_mul rho0
  have hlog := hmul.log (mul_pos hrho hPSl).ne'
  have hval : rho0 / (rho0 * PSl) = 1 / PSl := by field_simp [hrho.ne', hPSl.ne']
  rwa [hval] at hlog

/-- Exact derivative of `invSlackTaylorLower c cl` with respect to `c` at `c = cl`. -/
theorem hasDerivAt_invSlackTaylorLower (cl : ℝ) :
    HasDerivAt (fun c ↦ invSlackTaylorLower c cl) (-1 / cl ^ 2) cl := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ 1 / cl) 0 cl := hasDerivAt_const cl _
  have h2 : HasDerivAt (fun c ↦ (c - cl) / cl ^ 2) (1 / cl ^ 2) cl := by
    simpa using ((hasDerivAt_id cl).sub_const cl).div_const (cl ^ 2)
  convert h1.sub h2 using 1
  · ext c; rw [invSlackTaylorLower_def]; rfl
  · ring
/-- Exact derivative of $1 / c$ at `c = cl`, matching `hasDerivAt_invSlackTaylorLower`. -/
theorem hasDerivAt_one_div_of_pos {cl : ℝ} (hcl : 0 < cl) :
    HasDerivAt (fun c : ℝ ↦ 1 / c) (-1 / cl ^ 2) cl := by
  convert hasDerivAt_inv hcl.ne' using 1
  · ext c; rw [one_div]
  · ring

/-- Exact Fréchet derivative of `distSqTaylorLower qS qSl qHat` with respect to `qS` at `qSl`. -/
theorem hasFDerivAt_distSqTaylorLower (qSl qHat : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun qS ↦ distSqTaylorLower qS qSl qHat)
      ((2 : ℝ) • innerSL ℝ (qSl - qHat)) qSl := by
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ‖qSl - qHat‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) qSl :=
    hasFDerivAt_const (𝕜 := ℝ) (‖qSl - qHat‖ ^ 2) qSl
  have hsub : HasFDerivAt (fun qS : EuclideanSpace ℝ (Fin 2) ↦ qS - qSl)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) qSl :=
    (hasFDerivAt_id qSl).sub_const qSl
  have hinn : HasFDerivAt (fun qS : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (qSl - qHat) (qS - qSl))
      (innerSL ℝ (qSl - qHat)) qSl := by
    have hcomp := (innerSL ℝ (qSl - qHat)).hasFDerivAt.comp qSl hsub
    rwa [ContinuousLinearMap.comp_id] at hcomp
  have h2 : HasFDerivAt (fun qS : EuclideanSpace ℝ (Fin 2) ↦ 2 * inner ℝ (qSl - qHat) (qS - qSl))
      ((2 : ℝ) • innerSL ℝ (qSl - qHat)) qSl := hinn.const_smul (2 : ℝ)
  convert h1.add h2 using 1
  · ext qS; rw [distSqTaylorLower_def]; rfl
  · simp
/-- Exact Fréchet derivative of $q_S \mapsto \|q_S - \hat{q}\|^2$ at $q_S = q_S^l$, matching
`hasFDerivAt_distSqTaylorLower`. -/
theorem hasFDerivAt_norm_sq_sub (qSl qHat : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun qS ↦ ‖qS - qHat‖ ^ 2) ((2 : ℝ) • innerSL ℝ (qSl - qHat)) qSl := by
  have hsub : HasFDerivAt (fun qS : EuclideanSpace ℝ (Fin 2) ↦ qS - qHat)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) qSl :=
    (hasFDerivAt_id qSl).sub_const qHat
  convert hsub.norm_sq using 1
  ext v; simp [two_smul]

@[simp, grind =] lemma two_smul_innerSL_apply (qSl qHat h : EuclideanSpace ℝ (Fin 2)) :
    ((2 : ℝ) • innerSL ℝ (qSl - qHat)) h = 2 * inner ℝ (qSl - qHat) h := rfl

/-- Exact equality of `fderiv` between `distSqTaylorLower` and squared Euclidean distance at
`qSl`. -/
theorem fderiv_distSqTaylorLower_self (qSl qHat : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun qS ↦ distSqTaylorLower qS qSl qHat) qSl =
      fderiv ℝ (fun qS ↦ ‖qS - qHat‖ ^ 2) qSl :=
  (hasFDerivAt_distSqTaylorLower qSl qHat).fderiv.trans
    (hasFDerivAt_norm_sq_sub qSl qHat).fderiv.symm

end SurrogateTangency

/-! ### 4. Marks and Wright (1978) KKT Stationarity Theorem -/

section MarksWrightKkt

/-- Primal-dual Karush–Kuhn–Tucker (KKT) stationarity point `(x, lam)` for maximizing `f₀ : E → ℝ`
subject to smooth inequality constraints `g i x ≤ 0` (`i : Fin m`). -/
def IsKktPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f₀ : E → ℝ) (g : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ) : Prop :=
  (∀ i, g i x ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
  fderiv ℝ f₀ x - ∑ i, lam i • fderiv ℝ (g i) x = 0
lemma isKktPoint_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f₀ : E → ℝ) (g : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ) :
    IsKktPoint f₀ g x lam ↔
      (∀ i, g i x ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
      fderiv ℝ f₀ x - ∑ i, lam i • fderiv ℝ (g i) x = 0 := Iff.rfl

/-- Primal-dual KKT stationarity point `(xNext, lamNext)` of an inner-approximation subproblem
anchored at `xAnc`, with surrogate constraints `gTil i y xAnc ≤ 0`. -/
def IsSubproblemKktPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f₀ : E → ℝ) (gTil : Fin m → E → E → ℝ) (xAnc xNext : E) (lamNext : Fin m → ℝ) : Prop :=
  (∀ i, gTil i xNext xAnc ≤ 0) ∧ (∀ i, 0 ≤ lamNext i) ∧
  (∀ i, lamNext i * gTil i xNext xAnc = 0) ∧
  fderiv ℝ f₀ xNext - ∑ i, lamNext i • fderiv ℝ (fun y ↦ gTil i y xAnc) xNext = 0
lemma isSubproblemKktPoint_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f₀ : E → ℝ) (gTil : Fin m → E → E → ℝ) (xAnc xNext : E) (lamNext : Fin m → ℝ) :
    IsSubproblemKktPoint f₀ gTil xAnc xNext lamNext ↔
      (∀ i, gTil i xNext xAnc ≤ 0) ∧ (∀ i, 0 ≤ lamNext i) ∧
      (∀ i, lamNext i * gTil i xNext xAnc = 0) ∧
      fderiv ℝ f₀ xNext - ∑ i, lamNext i • fderiv ℝ (fun y ↦ gTil i y xAnc) xNext = 0 := Iff.rfl

/-- Asymptotic regularity (`dist (xSeq (l + 1)) (xSeq l) → 0`) transfers subsequence convergence
of `xSeq (φ j)` to the shifted subsequence `xSeq (φ j + 1)`. -/
theorem tendsto_subseq_next_of_asymptotic_reg {E : Type*} [PseudoMetricSpace E]
    {xSeq : ℕ → E} {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hReg : Filter.Tendsto (fun l ↦ dist (xSeq (l + 1)) (xSeq l)) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (fun j ↦ xSeq (φ j)) Filter.atTop (nhds xStar)) :
    Filter.Tendsto (fun j ↦ xSeq (φ j + 1)) Filter.atTop (nhds xStar) := by
  have hDist : Filter.Tendsto (fun j ↦ dist (xSeq (φ j + 1)) (xSeq (φ j)))
      Filter.atTop (nhds 0) := hReg.comp hφ.tendsto_atTop
  have hxDist : Filter.Tendsto (fun j ↦ dist (xSeq (φ j)) xStar) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  have hSum : Filter.Tendsto
      (fun j ↦ dist (xSeq (φ j + 1)) (xSeq (φ j)) + dist (xSeq (φ j)) xStar)
      Filter.atTop (nhds 0) := by
    simpa only [zero_add] using hDist.add hxDist
  exact tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ ↦ dist_nonneg) (fun _ ↦ dist_triangle _ _ _))

private lemma tendsto_finset_sum_nhds {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {a : ι → M} {l : Filter α}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Marks and Wright stationarity theorem**: if `xSeq` and multipliers `lamSeq` satisfy the
subproblem KKT conditions at every step with continuously differentiable objective `f₀`, jointly
continuous surrogates `gTil` and gradients `∇₁ gTil`, and exact value and gradient tangency at
the diagonal, then every convergent primal-dual subsequence limit `(xStar, lamStar)` with
`xSeq (φ j) → xStar` and `xSeq (φ j + 1) → xStar` is a KKT point of the original problem. -/
theorem marks_wright_kkt_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f₀ : E → ℝ} {g : Fin m → E → ℝ} {gTil : Fin m → E → E → ℝ}
    (hf₀ : Continuous (fderiv ℝ f₀))
    (hgTil : ∀ i, Continuous (fun p : E × E ↦ gTil i p.1 p.2))
    (hgTilGrad : ∀ i, Continuous (fun p : E × E ↦ fderiv ℝ (fun y ↦ gTil i y p.2) p.1))
    (hVal : ∀ i x, gTil i x x = g i x)
    (hGrad : ∀ i x, fderiv ℝ (fun y ↦ gTil i y x) x = fderiv ℝ (g i) x)
    {xSeq : ℕ → E} {lamSeq : ℕ → Fin m → ℝ} {φ : ℕ → ℕ} {xStar : E} {lamStar : Fin m → ℝ}
    (hKkt : ∀ l, IsSubproblemKktPoint f₀ gTil (xSeq l) (xSeq (l + 1)) (lamSeq (l + 1)))
    (hx : Filter.Tendsto (fun j ↦ xSeq (φ j)) Filter.atTop (nhds xStar))
    (hxNext : Filter.Tendsto (fun j ↦ xSeq (φ j + 1)) Filter.atTop (nhds xStar))
    (hlam : Filter.Tendsto (fun j ↦ lamSeq (φ j + 1)) Filter.atTop (nhds lamStar)) :
    IsKktPoint f₀ g xStar lamStar := by
  have hPair : Filter.Tendsto (fun j ↦ (xSeq (φ j + 1), xSeq (φ j)))
      Filter.atTop (nhds (xStar, xStar)) := hxNext.prodMk_nhds hx
  have hgLim : ∀ i : Fin m,
      Filter.Tendsto (fun j ↦ gTil i (xSeq (φ j + 1)) (xSeq (φ j)))
        Filter.atTop (nhds (g i xStar)) := fun i ↦ by
    simpa only [Function.comp_def, hVal i xStar] using ((hgTil i).tendsto (xStar, xStar)).comp hPair
  have hlamLim : ∀ i : Fin m,
      Filter.Tendsto (fun j ↦ lamSeq (φ j + 1) i) Filter.atTop (nhds (lamStar i)) :=
    tendsto_pi_nhds.mp hlam
  rw [isKktPoint_def]
  refine ⟨fun i ↦ le_of_tendsto' (hgLim i) fun j ↦ (hKkt (φ j)).1 i,
    fun i ↦ ge_of_tendsto' (hlamLim i) fun j ↦ (hKkt (φ j)).2.1 i,
    fun i ↦ ?_, ?_⟩
  · have hprod := (hlamLim i).mul (hgLim i)
    have hzero : Filter.Tendsto
        (fun j ↦ lamSeq (φ j + 1) i * gTil i (xSeq (φ j + 1)) (xSeq (φ j)))
        Filter.atTop (nhds 0) := by
      simpa only [fun j ↦ (hKkt (φ j)).2.2.1 i] using tendsto_const_nhds
    exact tendsto_nhds_unique hprod hzero
  · have hf₀Lim : Filter.Tendsto (fun j ↦ fderiv ℝ f₀ (xSeq (φ j + 1)))
        Filter.atTop (nhds (fderiv ℝ f₀ xStar)) := (hf₀.tendsto xStar).comp hxNext
    have hGradLim : ∀ i : Fin m,
        Filter.Tendsto (fun j ↦ fderiv ℝ (fun y ↦ gTil i y (xSeq (φ j))) (xSeq (φ j + 1)))
          Filter.atTop (nhds (fderiv ℝ (g i) xStar)) := fun i ↦ by
      simpa only [Function.comp_def, hGrad i xStar] using
        ((hgTilGrad i).tendsto (xStar, xStar)).comp hPair
    have hSumLim := tendsto_finset_sum_nhds Finset.univ
      fun i _ ↦ (hlamLim i).smul (hGradLim i)
    have hStatZero : Filter.Tendsto
        (fun j ↦ fderiv ℝ f₀ (xSeq (φ j + 1)) -
          ∑ i, lamSeq (φ j + 1) i • fderiv ℝ (fun y ↦ gTil i y (xSeq (φ j))) (xSeq (φ j + 1)))
        Filter.atTop (nhds 0) := by
      simpa only [fun j ↦ (hKkt (φ j)).2.2.2] using tendsto_const_nhds
    exact tendsto_nhds_unique (hf₀Lim.sub hSumLim) hStatZero

/-- Corollary combining asymptotic regularity with the Marks–Wright KKT limit theorem along a
strictly monotone subsequence `φ`. -/
theorem marks_wright_kkt_limit_of_asymptotic_reg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {f₀ : E → ℝ} {g : Fin m → E → ℝ} {gTil : Fin m → E → E → ℝ}
    (hf₀ : Continuous (fderiv ℝ f₀))
    (hgTil : ∀ i, Continuous (fun p : E × E ↦ gTil i p.1 p.2))
    (hgTilGrad : ∀ i, Continuous (fun p : E × E ↦ fderiv ℝ (fun y ↦ gTil i y p.2) p.1))
    (hVal : ∀ i x, gTil i x x = g i x)
    (hGrad : ∀ i x, fderiv ℝ (fun y ↦ gTil i y x) x = fderiv ℝ (g i) x)
    {xSeq : ℕ → E} {lamSeq : ℕ → Fin m → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xStar : E} {lamStar : Fin m → ℝ}
    (hReg : Filter.Tendsto (fun l ↦ dist (xSeq (l + 1)) (xSeq l)) Filter.atTop (nhds 0))
    (hKkt : ∀ l, IsSubproblemKktPoint f₀ gTil (xSeq l) (xSeq (l + 1)) (lamSeq (l + 1)))
    (hx : Filter.Tendsto (fun j ↦ xSeq (φ j)) Filter.atTop (nhds xStar))
    (hlam : Filter.Tendsto (fun j ↦ lamSeq (φ j + 1)) Filter.atTop (nhds lamStar)) :
    IsKktPoint f₀ g xStar lamStar :=
  marks_wright_kkt_limit hf₀ hgTil hgTilGrad hVal hGrad hKkt hx
    (tendsto_subseq_next_of_asymptotic_reg hφ hReg hx) hlam

end MarksWrightKkt

/-! ### 5. Stationary SCA Sequences and Positive-Power Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Stationary SCA iterate sequence repeating a fixed iterate `it` at every outer step. -/
def constScaSeq {p : AerialCovertParams} (it : ScaIterate p) : ℕ → ScaIterate p := fun _ ↦ it
lemma constScaSeq_def {p : AerialCovertParams} (it : ScaIterate p) :
    constScaSeq it = fun _ ↦ it := rfl
@[simp, grind =] lemma constScaSeq_apply {p : AerialCovertParams} (it : ScaIterate p) (l : ℕ) :
    constScaSeq it l = it := rfl

/-- Distance- and epigraph-tightened SCA iterate at `it`. -/
noncomputable def tightIterate (p : AerialCovertParams) (hNU : 0 < p.NU)
    (it : ScaIterate p) : ScaIterate p where
  plan := it.plan; sl := tightSlacks p hNU it.plan it.sl
lemma tightIterate_def (p : AerialCovertParams) (hNU : 0 < p.NU) (it : ScaIterate p) :
    tightIterate p hNU it = { plan := it.plan, sl := tightSlacks p hNU it.plan it.sl } := rfl
@[simp, grind =] lemma tightIterate_plan (p : AerialCovertParams) (hNU : 0 < p.NU)
    (it : ScaIterate p) : (tightIterate p hNU it).plan = it.plan := rfl
@[simp, grind =] lemma tightIterate_sl (p : AerialCovertParams) (hNU : 0 < p.NU)
    (it : ScaIterate p) : (tightIterate p hNU it).sl = tightSlacks p hNU it.plan it.sl := rfl

/-- Any feasible single-antenna subproblem iterate with strictly positive transmit power
generates a valid stationary single-antenna SCA sequence via anchor re-feasibility. -/
theorem isSingleAntennaScaSeq_constScaSeq {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p) (it : ScaIterate p)
    (h : FeasibleP1_2 p gammaMax anc it.plan it.sl) (hPS : ∀ n, 0 < it.plan.PS n) :
    IsSingleAntennaScaSeq p gammaMax (constScaSeq it) := by
  have hRe := (reanchor_feasibleP1_2 hp hAnc h hPS).2
  rw [isSingleAntennaScaSeq_def]
  exact ⟨fun _ ↦ hPS, hRe, fun _ ↦ ⟨hRe, le_rfl⟩⟩
/-- Any feasible multi-antenna subproblem iterate with strictly positive transmit power
generates a valid stationary multi-antenna SCA sequence via anchor re-feasibility. -/
theorem isMultiAntennaScaSeq_constScaSeq {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p) (it : ScaIterate p)
    (h : FeasibleP1_4 p gammaMax anc it.plan it.sl) (hPS : ∀ n, 0 < it.plan.PS n) :
    IsMultiAntennaScaSeq p gammaMax (constScaSeq it) := by
  have hRe := (reanchor_feasibleP1_4 hp hAnc h hPS).2
  rw [isMultiAntennaScaSeq_def]
  exact ⟨fun _ ↦ hPS, hRe, fun _ ↦ ⟨hRe, le_rfl⟩⟩
/-- Any feasible single-antenna subproblem iterate with strictly positive transmit power
generates a valid stationary tight single-antenna SCA sequence at `tightIterate`. -/
theorem isTightSingleAntennaScaSeq_constScaSeq {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p) (it : ScaIterate p)
    (h : FeasibleP1_2 p gammaMax anc it.plan it.sl) (hPS : ∀ n, 0 < it.plan.PS n) :
    IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax
      (constScaSeq (tightIterate p hp.nu_pos it)) := by
  have hRe := (tight_reanchor_feasibleP1_2 hp hAnc h hPS).2.2
  rw [isTightSingleAntennaScaSeq_def]
  exact ⟨fun _ ↦ hPS, hRe, fun _ ↦ ⟨hRe, le_rfl⟩⟩
/-- Any feasible multi-antenna subproblem iterate with strictly positive transmit power
generates a valid stationary tight multi-antenna SCA sequence at `tightIterate`. -/
theorem isTightMultiAntennaScaSeq_constScaSeq {p : AerialCovertParams} (hp : p.Admissible)
    {gammaMax : ℝ} {anc : ScaAnchor p} (hAnc : anc.Positive p) (it : ScaIterate p)
    (h : FeasibleP1_4 p gammaMax anc it.plan it.sl) (hPS : ∀ n, 0 < it.plan.PS n) :
    IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax
      (constScaSeq (tightIterate p hp.nu_pos it)) := by
  have hRe := (tight_reanchor_feasibleP1_4 hp hAnc h hPS).2.2
  rw [isTightMultiAntennaScaSeq_def]
  exact ⟨fun _ ↦ hPS, hRe, fun _ ↦ ⟨hRe, le_rfl⟩⟩

private lemma exists_tightSingleAntennaScaSeq_of_witness {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma : 0 < gammaMax)
    (hWit : ∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧ FeasibleP1_2 p gammaMax anc plan sl) :
    ∃ seq : ℕ → ScaIterate p,
      (∀ l n, 0 < (seq l).plan.PS n) ∧ (∀ l, 0 < (seq l).sl.eta) ∧
      (∀ l, 0 < minAvgCovertRate p hp.nu_pos (seq l).plan) ∧
      IsTightSingleAntennaScaSeq p hp.nu_pos gammaMax seq := by
  obtain ⟨anc, plan, sl, hAnc, hPS, heta, hFeas⟩ := hWit
  have hRatePos : 0 < minAvgCovertRate p hp.nu_pos plan :=
    lt_of_lt_of_le heta ((feasibleP1_1_iff hp gammaMax plan sl.eta).mp
      (feasibleP1_1_of_feasibleP1_2 hp hGamma hAnc hFeas)).2
  exact ⟨constScaSeq (tightIterate p hp.nu_pos ⟨plan, sl⟩), fun _ ↦ hPS,
    fun _ ↦ hRatePos, fun _ ↦ hRatePos,
    isTightSingleAntennaScaSeq_constScaSeq hp hAnc ⟨plan, sl⟩ hFeas hPS⟩

private lemma exists_tightMultiAntennaScaSeq_of_witness {p : AerialCovertParams}
    (hp : p.Admissible) {gammaMax : ℝ} (hGamma : 0 < gammaMax)
    (hWit : ∃ (anc : ScaAnchor p) (plan : UavControlPlan p) (sl : ScaSlackVars p),
      anc.Positive p ∧ (∀ n, 0 < plan.PS n) ∧ 0 < sl.eta ∧ FeasibleP1_4 p gammaMax anc plan sl) :
    ∃ seq : ℕ → ScaIterate p,
      (∀ l n, 0 < (seq l).plan.PS n) ∧ (∀ l, 0 < (seq l).sl.eta) ∧
      (∀ l, 0 < minAvgCovertRate p hp.nu_pos (seq l).plan) ∧
      IsTightMultiAntennaScaSeq p hp.nu_pos gammaMax seq := by
  obtain ⟨anc, plan, sl, hAnc, hPS, heta, hFeas⟩ := hWit
  have hRatePos : 0 < minAvgCovertRate p hp.nu_pos plan :=
    lt_of_lt_of_le heta ((feasibleP1_3_iff hp gammaMax plan sl.eta).mp
      (feasibleP1_3_of_feasibleP1_4 hp hGamma hAnc hFeas)).2
  exact ⟨constScaSeq (tightIterate p hp.nu_pos ⟨plan, sl⟩), fun _ ↦ hPS,
    fun _ ↦ hRatePos, fun _ ↦ hRatePos,
    isTightMultiAntennaScaSeq_constScaSeq hp hAnc ⟨plan, sl⟩ hFeas hPS⟩

private lemma table1Scenario1Params_eps_eq (K : ℕ) (qJI qJF : EuclideanSpace ℝ (Fin 2)) :
    (table1Scenario1Params K qJI qJF).eps = 0.05 := rfl
private lemma table1Scenario2Params_eps_eq (K : ℕ) (qJI qJF : EuclideanSpace ℝ (Fin 2)) :
    (table1Scenario2Params K qJI qJF).eps = 0.05 := rfl

/-- Non-vacuous tight single-antenna SCA sequence witness on benchmark Scenario 1 (`1 ≤ K`). -/
theorem exists_tightSingleAntennaScaSeq_table1Scenario1 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario1Params K (euclideanTwo_vec2 (-100) 50) (euclideanTwo_vec2 700 50)
    let hp := table1Scenario1Params_admissible hK (euclideanTwo_vec2 (-100) 50)
      (euclideanTwo_vec2 700 50)
    ∃ seq : ℕ → ScaIterate p,
      (∀ l n, 0 < (seq l).plan.PS n) ∧ (∀ l, 0 < (seq l).sl.eta) ∧
      (∀ l, 0 < minAvgCovertRate p hp.nu_pos (seq l).plan) ∧
      IsTightSingleAntennaScaSeq p hp.nu_pos (gammaMax1 p.I p.eps) seq := by
  intro p hp
  have heps : p.eps = 0.05 := table1Scenario1Params_eps_eq K _ _
  exact exists_tightSingleAntennaScaSeq_of_witness hp (gammaMax1_pos hp.one_le_i
    (by rw [heps]; norm_num) (by rw [heps]; norm_num))
    (exists_strictPosPower_feasibleP1_2_table1Scenario1 hK)
/-- Non-vacuous tight multi-antenna SCA sequence witness on benchmark Scenario 1 (`1 ≤ K`). -/
theorem exists_tightMultiAntennaScaSeq_table1Scenario1 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario1Params K (euclideanTwo_vec2 (-100) 50) (euclideanTwo_vec2 700 50)
    let hp := table1Scenario1Params_admissible hK (euclideanTwo_vec2 (-100) 50)
      (euclideanTwo_vec2 700 50)
    ∃ seq : ℕ → ScaIterate p,
      (∀ l n, 0 < (seq l).plan.PS n) ∧ (∀ l, 0 < (seq l).sl.eta) ∧
      (∀ l, 0 < minAvgCovertRate p hp.nu_pos (seq l).plan) ∧
      IsTightMultiAntennaScaSeq p hp.nu_pos (gammaMax2 p.I p.eps) seq := by
  intro p hp
  exact exists_tightMultiAntennaScaSeq_of_witness hp
    (gammaMax2_pos hp.one_le_i (by rw [table1Scenario1Params_eps_eq K _ _]; norm_num))
    (exists_strictPosPower_feasibleP1_4_table1Scenario1 hK)
/-- Non-vacuous tight single-antenna SCA sequence witness on benchmark Scenario 2 (`1 ≤ K`). -/
theorem exists_tightSingleAntennaScaSeq_table1Scenario2 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario2Params K (euclideanTwo_vec2 (-100) (-50)) (euclideanTwo_vec2 700 (-50))
    let hp := table1Scenario2Params_admissible hK (euclideanTwo_vec2 (-100) (-50))
      (euclideanTwo_vec2 700 (-50))
    ∃ seq : ℕ → ScaIterate p,
      (∀ l n, 0 < (seq l).plan.PS n) ∧ (∀ l, 0 < (seq l).sl.eta) ∧
      (∀ l, 0 < minAvgCovertRate p hp.nu_pos (seq l).plan) ∧
      IsTightSingleAntennaScaSeq p hp.nu_pos (gammaMax1 p.I p.eps) seq := by
  intro p hp
  have heps : p.eps = 0.05 := table1Scenario2Params_eps_eq K _ _
  exact exists_tightSingleAntennaScaSeq_of_witness hp (gammaMax1_pos hp.one_le_i
    (by rw [heps]; norm_num) (by rw [heps]; norm_num))
    (exists_strictPosPower_feasibleP1_2_table1Scenario2 hK)
/-- Non-vacuous tight multi-antenna SCA sequence witness on benchmark Scenario 2 (`1 ≤ K`). -/
theorem exists_tightMultiAntennaScaSeq_table1Scenario2 {K : ℕ} (hK : 1 ≤ K) :
    let p := table1Scenario2Params K (euclideanTwo_vec2 (-100) (-50)) (euclideanTwo_vec2 700 (-50))
    let hp := table1Scenario2Params_admissible hK (euclideanTwo_vec2 (-100) (-50))
      (euclideanTwo_vec2 700 (-50))
    ∃ seq : ℕ → ScaIterate p,
      (∀ l n, 0 < (seq l).plan.PS n) ∧ (∀ l, 0 < (seq l).sl.eta) ∧
      (∀ l, 0 < minAvgCovertRate p hp.nu_pos (seq l).plan) ∧
      IsTightMultiAntennaScaSeq p hp.nu_pos (gammaMax2 p.I p.eps) seq := by
  intro p hp
  exact exists_tightMultiAntennaScaSeq_of_witness hp
    (gammaMax2_pos hp.one_le_i (by rw [table1Scenario2Params_eps_eq K _ _]; norm_num))
    (exists_strictPosPower_feasibleP1_4_table1Scenario2 hK)

end BenchmarkWitnesses
end Papers.arxiv_2310_13932

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai
   Hoang, "Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications",
   arXiv:2304.10095 (v1), https://arxiv.org/abs/2304.10095v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2304_10095.CoupledPhaseShift
public import Papers.arxiv_2304_10095.BroadcastOptimization
public import Papers.arxiv_2304_10095.UnicastActiveBeamforming
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Broadcast BCD-PDD-SCA Algorithm, Joint Non-Vacuity, and Appendix A Erratum

Formalizes Algorithm 1, joint non-vacuity and SDP optimality for the
broadcasting model, and the Appendix A (`\textbf{P.A}`) printed inequality-direction
counterexample of `arXiv:2304.10095v1` under standard Lean axioms.

## Source correspondence & errata

* Section III.C–D & Algorithm 1, `arxiv.tex` lines 483–536
  (`arXiv:2304.10095v1`): `algEtaInit`, `algCBar`, `algRhoInit`, `broadcastAlgInit`,
  `broadcastPddUpdateStep`, `tendsto_pddPenaltyUpdate_algCBar`,
  `isBroadcastP34RelaxedFeasible_zero_self`, `broadcastP34Objective_step_le`,
  `broadcast_alg1_feasibility_and_power_convergence`, `broadcast_joint_nonvacuity`, and
  `broadcast_alg1_joint_nonvacuity`.
* Appendix A (, `\textbf{P.A}`), `arxiv.tex` lines 881–900: constraints
  `A.3` and `A.4` (lines 895, 897) print $\mathrm{Tr}(\bm{B}_{u,k}\bm{W}) \ge b_{u,k}$ and
  $\mathrm{Tr}(\overline{\bm{B}}_{u,q,k}\bm{W}) \ge \overline{b}_{u,q,k}$ for all
  $u \in \{1, 2, 3\}$; `errata_appendixPA_printed_direction` constructs a non-degenerate PSD
  witness with nonnegative slacks satisfying printed `P.A` while failing `P5.1`.
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace ComplexOrder Matrix
open Complex Matrix Filter

/-! ### Algorithm 1 Initialization, Outer Step, SCA Seed Feasibility, and Convergence -/

/-- Initial maximum violation tolerance $\eta = 10$ for the broadcasting PDD outer loop. -/
def algEtaInit : ℝ := 10
/-- Definitional equality `algEtaInit = 10`. -/
theorem algEtaInit_def : algEtaInit = 10 := by rfl

/-- Geometric PDD penalty contraction factor $\overline{c} = 0.1$ for the broadcasting PDD outer
loop. -/
noncomputable def algCBar : ℝ := 1 / 10
/-- Definitional equality `algCBar = 1 / 10`. -/
theorem algCBar_def : algCBar = 1 / 10 := by rfl

/-- Initial PDD penalty parameter $\rho = 1$ for the broadcasting PDD outer loop. -/
def algRhoInit : ℝ := 1
/-- Definitional equality `algRhoInit = 1`. -/
theorem algRhoInit_def : algRhoInit = 1 := by rfl

/-- Initial broadcasting BCD-PDD-SCA state tuple
$(v_{r,0}, v_{t,0}, \lambda_{r,0}, \lambda_{t,0}, \rho_0, \eta_0, \overline{c})$. -/
noncomputable def broadcastAlgInit {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) ×
      EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × ℝ × ℝ × ℝ :=
  (vR₀, vT₀, 0, 0, algRhoInit, algEtaInit, algCBar)

/-- Definitional expansion of `broadcastAlgInit`. -/
theorem broadcastAlgInit_def {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    broadcastAlgInit vR₀ vT₀ = (vR₀, vT₀, 0, 0, algRhoInit, algEtaInit, algCBar) := by rfl

/-- Initial reflection vector component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_vR {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).1 = vR₀ := by rfl
/-- Initial transmission vector component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_vT {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).2.1 = vT₀ := by rfl
/-- Initial reflection dual multiplier component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_lamR {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).2.2.1 = 0 := by rfl
/-- Initial transmission dual multiplier component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_lamT {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).2.2.2.1 = 0 := by rfl
/-- Initial penalty factor component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_rho {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).2.2.2.2.1 = 1 := by rfl
/-- Initial violation threshold component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_eta {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).2.2.2.2.2.1 = 10 := by rfl
/-- Penalty contraction factor component of `broadcastAlgInit`. -/
@[simp, grind =] theorem broadcastAlgInit_cBar {M : ℕ} (vR₀ vT₀ : EuclideanSpace ℂ (Fin M)) :
    (broadcastAlgInit vR₀ vT₀).2.2.2.2.2.2 = 1 / 10 := by rfl

/-- Broadcasting outer PDD update step with contraction factor $\overline{c} = 1/10$. -/
noncomputable def broadcastPddUpdateStep {M : ℕ}
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ) :
    EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × ℝ × ℝ :=
  pddOuterStep algCBar vR vT vRTilde vTTilde lamR lamT ρ η

/-- Definitional expansion of `broadcastPddUpdateStep`. -/
theorem broadcastPddUpdateStep_def {M : ℕ}
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ) :
    broadcastPddUpdateStep vR vT vRTilde vTTilde lamR lamT ρ η =
      pddOuterStep algCBar vR vT vRTilde vTTilde lamR lamT ρ η := by rfl

/-- Outer PDD dual update branch when constraint violation $\delta \le \eta$. -/
theorem broadcastPddUpdateStep_of_le {M : ℕ}
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ)
    (h : pddConstraintViolation vR vT vRTilde vTTilde ≤ η) :
    broadcastPddUpdateStep vR vT vRTilde vTTilde lamR lamT ρ η =
      (pddDualUpdate ρ lamR vR vRTilde, pddDualUpdate ρ lamT vT vTTilde, ρ,
        (9 / 10 : ℝ) * pddConstraintViolation vR vT vRTilde vTTilde) := by
  rw [broadcastPddUpdateStep_def]
  exact pddOuterStep_of_le algCBar vR vT vRTilde vTTilde lamR lamT ρ η h

/-- Outer PDD penalty reduction branch when constraint violation $\delta > \eta$. -/
theorem broadcastPddUpdateStep_of_gt {M : ℕ}
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ η : ℝ)
    (h : η < pddConstraintViolation vR vT vRTilde vTTilde) :
    broadcastPddUpdateStep vR vT vRTilde vTTilde lamR lamT ρ η =
      (lamR, lamT, pddPenaltyUpdate algCBar ρ,
        (9 / 10 : ℝ) * pddConstraintViolation vR vT vRTilde vTTilde) := by
  rw [broadcastPddUpdateStep_def]
  exact pddOuterStep_of_gt algCBar vR vT vRTilde vTTilde lamR lamT ρ η h

/-- Positivity of the updated penalty factor under `broadcastPddUpdateStep`. -/
theorem broadcastPddUpdateStep_rho_pos {M : ℕ}
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) :
    0 < (broadcastPddUpdateStep vR vT vRTilde vTTilde lamR lamT ρ η).2.2.1 := by
  rw [broadcastPddUpdateStep_def, algCBar_def]
  exact pddOuterStep_rho_pos (by norm_num) vR vT vRTilde vTTilde lamR lamT hρ η

/-- When consensus violation vanishes and $0 \le \eta$, `broadcastPddUpdateStep` preserves dual
and penalty parameters and resets $\eta' = 0$. -/
theorem broadcastPddUpdateStep_of_zero_violation {M : ℕ}
    (vR vT vRTilde vTTilde lamR lamT : EuclideanSpace ℂ (Fin M)) (ρ : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hz : pddConstraintViolation vR vT vRTilde vTTilde = 0) :
    broadcastPddUpdateStep vR vT vRTilde vTTilde lamR lamT ρ η = (lamR, lamT, ρ, 0) := by
  have hle : pddConstraintViolation vR vT vRTilde vTTilde ≤ η := hz.symm ▸ hη
  rw [broadcastPddUpdateStep_of_le vR vT vRTilde vTTilde lamR lamT ρ η hle, hz, mul_zero]
  rcases (pddConstraintViolation_eq_zero_iff vR vT vRTilde vTTilde).mp hz with ⟨rfl, rfl⟩
  simp only [pddDualUpdate_self]

/-- Under $\overline{c} = 1/10$ and $\rho_0 = 1$, iterated PDD penalty updates remain strictly
positive and converge geometrically to $0$. -/
theorem tendsto_pddPenaltyUpdate_algCBar :
    (∀ t : ℕ, 0 < (pddPenaltyUpdate algCBar)^[t] algRhoInit) ∧
      Filter.Tendsto (fun t : ℕ ↦ (pddPenaltyUpdate algCBar)^[t] algRhoInit)
        Filter.atTop (nhds 0) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [pddPenaltyUpdate_iterate, algCBar_def, algRhoInit_def]; positivity
  · rw [algCBar_def]; exact (tendsto_pddPenaltyUpdate_iterate (by norm_num) (by norm_num) _).1

/-- Any QoS-feasible point $(v_r, v_t)$ satisfying elementwise unit-power conservation is feasible
with zero residual $\alpha = 0$ for the convexified SCA subproblem `\textbf{P3.4}` around
$(v_r, v_t)$. -/
theorem isBroadcastP34RelaxedFeasible_zero_self {K Q M N : ℕ} {L : ℕ} {μ rMin γMin : ℝ}
    {hPk : Fin K → EuclideanSpace ℂ (Fin N)} {gPk : Fin K → EuclideanSpace ℂ (Fin M)}
    {hSq : Fin Q → EuclideanSpace ℂ (Fin N)} {gSq : Fin Q → EuclideanSpace ℂ (Fin M)}
    {F : Matrix (Fin M) (Fin N) ℂ} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ}
    {vR vT : EuclideanSpace ℂ (Fin M)} {w : EuclideanSpace ℂ (Fin N)}
    (hQoS : IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT w)
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) (hUnit : IsUnitModulusSum vR vT) :
    IsBroadcastP34RelaxedFeasible L μ rMin γMin hPk gPk hSq gSq F w σPkSq σSqSq vR vT vR vT 0 := by
  rw [isBroadcastQoSFeasible_iff] at hQoS; rw [isBroadcastP34RelaxedFeasible_iff]
  rw [isUnitModulusSum_iff] at hUnit
  refine ⟨fun k ↦ ⟨?_, ?_, ?_⟩, fun q ↦ ⟨?_, ?_, ?_⟩, fun q ↦ ?_, ?_⟩
  · rw [scaQuadBranchPlus_self]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hσP k).le)
  · rw [scaQuadBranchMinus_self]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hσP k).le)
  · rw [Pi.zero_apply, add_zero, broadcastRateSca_self_eq_primary]; exact hQoS.1 k
  · rw [scaQuadBranchPlus_self]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hσS q).le)
  · rw [scaQuadBranchMinus_self]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hσS q).le)
  · rw [Pi.zero_apply, add_zero, broadcastRateSca_self_eq_secondary]; exact hQoS.2.1 q
  · rw [Pi.zero_apply, add_zero, broadcastSecondarySinrSca_self]; exact hQoS.2.2 q
  · rw [isUnitModulusLe_iff]; exact fun m ↦ (hUnit m).le

/-- Evaluating `broadcastP34Objective` at $\alpha = 0$ recovers `pddPenaltyTerm`. -/
@[simp, grind =] theorem broadcastP34Objective_zero {K Q M : ℕ} (ρ : ℝ)
    (lamR lamT vRT vTT vR vT : EuclideanSpace ℂ (Fin M)) :
    broadcastP34Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT 0 =
      pddPenaltyTerm ρ lamR lamT vRT vTT vR vT := by
  rw [broadcastP34Objective_def]; simp

/-- Any minimizer $(v_r, v_t, \alpha)$ of `broadcastP34Objective` over
`IsBroadcastP34RelaxedFeasible` achieves objective at most the zero-residual value at any feasible
reference $(v_{\mathrm{ref},r}, v_{\mathrm{ref},t})$. -/
theorem broadcastP34Objective_step_le {K Q M N : ℕ} {L : ℕ} {μ rMin γMin : ℝ}
    {hPk : Fin K → EuclideanSpace ℂ (Fin N)} {gPk : Fin K → EuclideanSpace ℂ (Fin M)}
    {hSq : Fin Q → EuclideanSpace ℂ (Fin N)} {gSq : Fin Q → EuclideanSpace ℂ (Fin M)}
    {F : Matrix (Fin M) (Fin N) ℂ} {w : EuclideanSpace ℂ (Fin N)}
    {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ} {ρ : ℝ}
    {lamR lamT vRT vTT vRefR vRefT vR vT : EuclideanSpace ℂ (Fin M)}
    {α : Fin (K + Q + Q) → ℝ}
    (hQoS : IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vRefR vRefT w)
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) (hUnit : IsUnitModulusSum vRefR vRefT)
    (hMin : ∀ vR' vT' α',
      IsBroadcastP34RelaxedFeasible L μ rMin γMin hPk gPk hSq gSq F w σPkSq σSqSq
        vRefR vRefT vR' vT' α' →
      broadcastP34Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT α ≤
        broadcastP34Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR' vT' α') :
    broadcastP34Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT α ≤
        broadcastP34Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vRefR vRefT 0 ∧
      broadcastP34Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT α ≤
        pddPenaltyTerm ρ lamR lamT vRT vTT vRefR vRefT := by
  have hle := hMin vRefR vRefT 0 (isBroadcastP34RelaxedFeasible_zero_self hQoS hσP hσS hUnit)
  exact ⟨hle, by simpa only [broadcastP34Objective_zero] using hle⟩

/-- End-to-end feasibility and monotone transmit-power convergence of the broadcasting BCD-PDD-SCA
iteration under rank-one `P2.1` active beamforming extraction, `P3.4` passive SCA with nonnegative
residuals, coupled alternating phase/amplitude updates, and exact PDD consensus. -/
theorem broadcast_alg1_feasibility_and_power_convergence {K Q M N : ℕ} {L : ℕ}
    {μ rMin γMin : ℝ} {hPk : Fin K → EuclideanSpace ℂ (Fin N)}
    {gPk : Fin K → EuclideanSpace ℂ (Fin M)} {hSq : Fin Q → EuclideanSpace ℂ (Fin N)}
    {gSq : Fin Q → EuclideanSpace ℂ (Fin M)} {F : Matrix (Fin M) (Fin N) ℂ}
    {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ} (hμ : 0 ≤ μ)
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q)
    {w : ℕ → EuclideanSpace ℂ (Fin N)} {W : ℕ → Matrix (Fin N) (Fin N) ℂ}
    {vR vT : ℕ → EuclideanSpace ℂ (Fin M)} {α : ℕ → Fin (K + Q + Q) → ℝ}
    {βR βT θR θT : ℕ → Fin M → ℝ} {lamR lamT : ℕ → EuclideanSpace ℂ (Fin M)}
    {ρ η : ℕ → ℝ}
    (hInit : IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR 0) (vT 0) (w 0))
    (hInitEta : 0 ≤ η 0)
    (hP21Feas : ∀ t, IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) (W t))
    (hP21Min : ∀ t W', IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) W' → ((W t).trace).re ≤ (W'.trace).re)
    (hWFactor : ∀ t, W t = vecOuter (w (t + 1)).ofLp)
    (hP34Feas : ∀ t, IsBroadcastP34RelaxedFeasible L μ rMin γMin hPk gPk hSq gSq F
      (w (t + 1)) σPkSq σSqSq (vR t) (vT t) (vR (t + 1)) (vT (t + 1)) (α t))
    (hAlphaNonneg : ∀ t i, 0 ≤ α t i)
    (hCoupled : ∀ t, (βR (t + 1), βT (t + 1), θR (t + 1), θT (t + 1)) =
      alternatingCoupledStep
        (pddShiftedDual (ρ t) (lamR t) (vR (t + 1)))
        (pddShiftedDual (ρ t) (lamT t) (vT (t + 1)))
        (βR t, βT t, θR t, θT t))
    (hOuter : ∀ t, (lamR (t + 1), lamT (t + 1), ρ (t + 1), η (t + 1)) =
      broadcastPddUpdateStep (vR (t + 1)) (vT (t + 1))
        (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
        (starRisCoeffVec (βT (t + 1)) (θT (t + 1)))
        (lamR t) (lamT t) (ρ t) (η t))
    (hZero : ∀ t, pddConstraintViolation (vR (t + 1)) (vT (t + 1))
      (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
      (starRisCoeffVec (βT (t + 1)) (θT (t + 1))) = 0) :
    (∀ t, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
        (vR t) (vT t) (w (t + 1))) ∧
      (∀ t, IsBroadcastFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
        (βR (t + 1)) (βT (t + 1)) (θR (t + 1)) (θT (t + 1)) (w (t + 1))) ∧
      (∀ t, lamR (t + 1) = lamR t ∧ lamT (t + 1) = lamT t ∧ ρ (t + 1) = ρ t ∧ η (t + 1) = 0) ∧
      Antitone (fun t ↦ ‖w t‖ ^ 2) ∧
      ∃ pLim : ℝ, 0 ≤ pLim ∧
        Filter.Tendsto (fun t ↦ ‖w t‖ ^ 2) Filter.atTop (nhds pLim) ∧ ∀ t, pLim ≤ ‖w t‖ ^ 2 := by
  have hActiveQoS : ∀ t, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) (w (t + 1)) := fun t ↦
    (isBroadcastSdpFeasible_vecOuter_iff L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) (w (t + 1))).mp (by rw [← hWFactor t]; exact hP21Feas t)
  have hQoSSucc : ∀ t, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR (t + 1)) (vT (t + 1)) (w (t + 1)) := fun t ↦
    isBroadcastQoSFeasible_of_p34_nonneg_residual hμ hσP hσS (hAlphaNonneg t) (hP34Feas t)
  have hFeasSucc : ∀ t, IsBroadcastFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (βR (t + 1)) (βT (t + 1)) (θR (t + 1)) (θT (t + 1)) (w (t + 1)) := by
    intro t
    have hSR := isStarRisFeasible_alternatingCoupledStep
      (pddShiftedDual (ρ t) (lamR t) (vR (t + 1)))
      (pddShiftedDual (ρ t) (lamT t) (vT (t + 1))) (βR t, βT t, θR t, θT t)
    rw [← hCoupled t] at hSR
    rcases (pddConstraintViolation_eq_zero_iff _ _ _ _).mp (hZero t) with ⟨hEqR, hEqT⟩
    rw [isBroadcastFeasible_iff]
    exact ⟨by rw [hEqR, hEqT]; exact hQoSSucc t, hSR⟩
  have hEtaNN : ∀ t, 0 ≤ η t := by
    intro t; induction t with
    | zero => exact hInitEta
    | succ t ih =>
      have hupd := hOuter t
      rw [broadcastPddUpdateStep_of_zero_violation _ _ _ _ _ _ _ ih (hZero t)] at hupd
      have h4 := congr_arg (fun q ↦ q.2.2.2) hupd; dsimp only at h4; linarith
  have hOuterId : ∀ t, lamR (t + 1) = lamR t ∧ lamT (t + 1) = lamT t ∧
      ρ (t + 1) = ρ t ∧ η (t + 1) = 0 := by
    intro t; have hupd := hOuter t
    rw [broadcastPddUpdateStep_of_zero_violation _ _ _ _ _ _ _ (hEtaNN t) (hZero t)] at hupd
    exact ⟨congr_arg (fun q ↦ q.1) hupd, congr_arg (fun q ↦ q.2.1) hupd,
      congr_arg (fun q ↦ q.2.2.1) hupd, congr_arg (fun q ↦ q.2.2.2) hupd⟩
  have hPassive : ∀ t, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) (w t) := fun t ↦ match t with | 0 => hInit | t + 1 => hQoSSucc t
  have hActiveMin : ∀ t w', IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) w' → ‖w (t + 1)‖ ^ 2 ≤ ‖w'‖ ^ 2 := by
    intro t w' hw'
    have hrel := broadcast_p21_relaxation_le hw'
    have hmin := hP21Min t (vecOuter w'.ofLp) hrel.1
    rw [hWFactor t, re_trace_vecOuter, hrel.2.2] at hmin; exact hmin
  exact ⟨hActiveQoS, hFeasSucc, hOuterId, bcd_power_antitone hPassive hActiveMin,
    bcd_power_tendsto hPassive hActiveMin⟩

/-! ### Broadcast Joint Non-Vacuity and SDP Optimality -/

private noncomputable def bcnF : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ) : ℂ) • 1
private noncomputable def bcnVR : EuclideanSpace ℂ (Fin 2) :=
  starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ 0)
private noncomputable def bcnVT : EuclideanSpace ℂ (Fin 2) :=
  starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ Real.pi / 2)
private noncomputable def bcnHPk : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
private noncomputable def bcnHSq : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![10, 10]]
private noncomputable def bcnW : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

private theorem bcn_cascaded (g : EuclideanSpace ℂ (Fin 2)) :
    cascadedVec g bcnF bcnVR = g ∧ cascadedVec g bcnF bcnVT = (-I) • g := by
  have hscR : starRisCoeff 2⁻¹ 0 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [starRisCoeff_def]; simp
  have hscT : starRisCoeff 2⁻¹ (Real.pi / 2) * ((Real.sqrt 2 : ℝ) : ℂ) = I := by
    rw [starRisCoeff_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, mul_right_comm]; simp
  have hvR_F : passiveMatrix bcnVR * bcnF = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bcnVR, bcnF, passiveMatrix_def, starRisCoeffVec_apply, hscR]
  have hvT_F : passiveMatrix bcnVT * bcnF = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bcnVT, bcnF, passiveMatrix_def, starRisCoeffVec_apply, hscT]
  exact ⟨by ext i; rw [cascadedVec_def, hvR_F, conjTranspose_one]; simp,
    by ext i; rw [cascadedVec_def, hvT_F, conjTranspose_smul, conjTranspose_one]; simp⟩

private theorem bcn_starRisFeasible :
    IsStarRisFeasible (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) := by
  rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff,
    isEnergySplitting_iff, isPhaseCorrelated_iff]
  have hpi := Real.pi_pos
  exact ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨le_rfl, by linarith, by positivity, by linarith⟩,
    fun _ ↦ by norm_num, fun _ ↦ by simp⟩

private theorem bcn_qosFeasible :
    IsBroadcastQoSFeasible 50 (1 / 100) (1 / 2) 1 bcnHPk bcnHPk bcnHSq bcnHSq bcnF
      (fun _ ↦ 1) (fun _ ↦ 1) bcnVR bcnVT bcnW := by
  rw [isBroadcastQoSFeasible_iff]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hinS : ⟪bcnHSq 0, bcnW⟫_ℂ = (10 : ℂ) := by
    apply Complex.ext <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, bcnHSq, bcnW]
    norm_num
  refine ⟨fun k ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [broadcastPrimaryRate_eq, (bcn_cascaded _).1]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    · have hin : ⟪bcnHPk 0, bcnW⟫_ℂ = (1 / 2 : ℂ) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, bcnHPk, bcnW]
      rw [hin]; norm_num [hlog2]
    · have hin : ⟪bcnHPk 1, bcnW⟫_ℂ = (1 / 2 : ℂ) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, bcnHPk, bcnW]
      rw [hin]; norm_num [hlog2]
  · obtain rfl : q = 0 := Subsingleton.elim q 0
    rw [broadcastSecondaryDecodeRate_eq, (bcn_cascaded _).2, inner_smul_left, hinS,
      map_neg, Complex.conj_I, neg_neg]
    have hn1 : ‖(10 : ℂ) + I * 10‖ ^ 2 = 200 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hn2 : ‖(10 : ℂ) - I * 10‖ ^ 2 = 200 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [hn1, hn2]
    have hle : (1 : ℝ) ≤ Real.logb 2 (1 + 200 / 1) := by
      rw [← hlog2]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  · obtain rfl : q = 0 := Subsingleton.elim q 0
    rw [broadcastSecondarySinr_def, (bcn_cascaded _).2, inner_smul_left, hinS,
      map_neg, Complex.conj_I, neg_neg, norm_mul, norm_I, one_mul]
    norm_num

private theorem bcn_sdp_opt {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : IsBroadcastSdpFeasible 50 (1 / 100) (1 / 2) 1 bcnHPk bcnHPk bcnHSq bcnHSq bcnF
      (fun _ ↦ 1) (fun _ ↦ 1) bcnVR bcnVT W) :
    ((vecOuter bcnW.ofLp).trace).re ≤ (W.trace).re := by
  rcases (isBroadcastSdpFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hW with ⟨hpsd, hc1, _, _⟩
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hdiag : ∀ i : Fin 2, 1 / 4 ≤ (W i i).re := by
    intro i
    let e : Fin 2 → ℂ := fun j ↦ if j = i then 1 else 0
    have hdp := hpsd.dotProduct_mulVec_nonneg e
    have heq : star e ⬝ᵥ (W *ᵥ e) = W i i := by
      simp only [dotProduct, Matrix.mulVec, e]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    have hnn : 0 ≤ (W i i).re := by rw [heq] at hdp; exact (Complex.nonneg_iff.mp hdp).1
    have hi := hc1 i
    have hv2 : (broadcastAuxVec2 (bcnHPk i) (bcnHPk i) bcnF bcnVR).ofLp = 0 := by
      rw [broadcastAuxVec2_def, (bcn_cascaded _).1, sub_self]; rfl
    have htr2 : ((broadcastAuxMat2 (bcnHPk i) (bcnHPk i) bcnF bcnVR * W).trace).re = 0 := by
      rw [broadcastAuxMat2_def, hv2, vecOuter_def, Matrix.zero_vecMulVec, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
    have htr1 : ((broadcastAuxMat1 (bcnHPk i) (bcnHPk i) bcnF bcnVR * W).trace).re =
        4 * (W i i).re := by
      rw [broadcastAuxMat1_def, broadcastAuxVec1_def, (bcn_cascaded _).1]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      · simp only [bcnHPk, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          vecOuter_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          add_zero, zero_mul, Complex.add_re, Complex.mul_re, Complex.star_def]
        norm_num
      · simp only [bcnHPk, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          vecOuter_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_add, add_zero, zero_mul, Complex.add_re, Complex.mul_re, Complex.star_def]
        norm_num
    rw [htr1, htr2, zero_div, add_zero, Real.logb_one, add_zero, div_one] at hi
    have hle : Real.logb 2 2 ≤ Real.logb 2 (1 + 4 * (W i i).re) := by linarith
    have h2 : 2 ≤ 1 + 4 * (W i i).re :=
      (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mp hle
    linarith
  have hw_tr : ((vecOuter bcnW.ofLp).trace).re = 1 / 2 := by
    rw [re_trace_vecOuter, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [bcnW]; norm_num
  have hW_tr : (W.trace).re = (W 0 0).re + (W 1 1).re := by
    simp [Matrix.trace, Fin.sum_univ_two]
  linarith [hdiag 0, hdiag 1]

/-- Joint non-vacuity and global SDP optimality witness for the coupled STAR-RIS broadcasting
system (`P1`, `P2.1`, and `P3.4`) on a non-degenerate instance with $K = 2$, $Q = 1$, $M = N = 2$,
$L = 50$, $\mu = 1/100$, $r_{\min} = 1/2$, and $\gamma_{\min} = 1$. -/
theorem broadcast_joint_nonvacuity :
    ∃ (hPk gPk : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hSq gSq : Fin 1 → EuclideanSpace ℂ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℂ) (βR βT θR θT : Fin 2 → ℝ) (w : EuclideanSpace ℂ (Fin 2)),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧ w ≠ 0 ∧
      IsStarRisFeasible βR βT θR θT ∧
      IsBroadcastFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        βR βT θR θT w ∧
      IsBroadcastSdpFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) (vecOuter w.ofLp) ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℂ,
        IsBroadcastSdpFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) W →
        ((vecOuter w.ofLp).trace).re ≤ (W.trace).re) ∧
      IsBroadcastP34RelaxedFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F w
        (fun _ ↦ 1) (fun _ ↦ 1) (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) 0 := by
  refine ⟨bcnHPk, bcnHPk, bcnHSq, bcnHSq, bcnF,
    fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ Real.pi / 2, bcnW, ?_, ?_, ?_, ?_,
    bcn_starRisFeasible, ?_, ?_, fun _ ↦ bcn_sdp_opt, ?_⟩
  · intro k; obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    · exact ⟨fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
        fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h,
        fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [bcnHSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
      fun h ↦ by simpa [bcnHSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [bcnF] at h0
  · intro h; have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp [bcnW] at h0
  · exact (isBroadcastFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨bcn_qosFeasible, bcn_starRisFeasible⟩
  · exact (isBroadcastSdpFeasible_vecOuter_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr bcn_qosFeasible
  · refine isBroadcastP34RelaxedFeasible_zero_self bcn_qosFeasible (fun _ ↦ one_pos)
      (fun _ ↦ one_pos) ?_
    exact isUnitModulusSum_starRisCoeffVec _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      ((isStarRisFeasible_iff _ _ _ _).mp bcn_starRisFeasible).2.2.1

/-- Fixed-point verification that $(\beta_r, \beta_t, \theta_r, \theta_t) = (1/2, 1/2, 0, \pi/2)$
is invariant under `alternatingCoupledStep` at $\rho = 1$, $\lambda = 0$, $v_\iota =
\mathrm{starRisCoeffVec}\,\beta_\iota\,\theta_\iota$. -/
theorem half_pi_alternatingCoupledStep_fixed :
    let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let θR : Fin 2 → ℝ := fun _ ↦ 0
    let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    let vR := starRisCoeffVec βR θR
    let vT := starRisCoeffVec βT θT
    alternatingCoupledStep (pddShiftedDual 1 0 vR) (pddShiftedDual 1 0 vT) (βR, βT, θR, θT) =
      (βR, βT, θR, θT) := by
  dsimp only
  set βR : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set θR : Fin 2 → ℝ := fun _ ↦ 0
  set θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  set φR := pddShiftedDual 1 0 (starRisCoeffVec βR θR)
  set φT := pddShiftedDual 1 0 (starRisCoeffVec βT θT)
  have hφR (m : Fin 2) : φR m = -((Real.sqrt (1 / 2) : ℝ) : ℂ) := by
    simp [φR, pddShiftedDual_apply, starRisCoeffVec_apply, starRisCoeff_def, θR, βR]
  have hφT (m : Fin 2) : φT m = -((Real.sqrt (1 / 2) : ℝ) : ℂ) * I := by
    simp [φT, pddShiftedDual_apply, starRisCoeffVec_apply, starRisCoeff_def, θT, βT]
  have hsq12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hψR (m : Fin 2) : coupledPhaseAux βR φR m = -(1 / 2 : ℂ) := by
    rw [coupledPhaseAux_apply, hφR, star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg,
      ← Complex.ofReal_mul, show βR m = 1 / 2 from rfl, hsq12]; norm_num
  have hψT (m : Fin 2) : coupledPhaseAux βT φT m = (1 / 2 : ℂ) * I := by
    have h1 : star (-((Real.sqrt (1 / 2) : ℝ) : ℂ) * I) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) * I := by
      simp
    rw [coupledPhaseAux_apply, hφT, h1, ← mul_assoc, ← Complex.ofReal_mul,
      show βT m = 1 / 2 from rfl, hsq12]
    norm_num
  have hz1 : -(1 / 2 : ℂ) + I * ((1 / 2 : ℂ) * I) = -1 := by
    calc -(1 / 2 : ℂ) + I * ((1 / 2 : ℂ) * I)
      _ = -(1 / 2 : ℂ) + (1 / 2 : ℂ) * (I * I) := by ring
      _ = -(1 / 2 : ℂ) + (1 / 2 : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = -1 := by ring
  have hz2 : -(1 / 2 : ℂ) - I * ((1 / 2 : ℂ) * I) = 0 := by
    calc -(1 / 2 : ℂ) - I * ((1 / 2 : ℂ) * I)
      _ = -(1 / 2 : ℂ) - (1 / 2 : ℂ) * (I * I) := by ring
      _ = -(1 / 2 : ℂ) - (1 / 2 : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = 0 := by ring
  have hraw : optCoupledPhases φR φT βR βT = (θR, θT) := by
    rw [optCoupledPhases_def]; dsimp only; congr 1 <;> ext m
    · rw [hψR, hψT, hz1, hz2, norm_zero, norm_neg, norm_one]; split_ifs
      · simp [Complex.arg_neg_one, θR]
      · norm_num at *
    · rw [hψR, hψT, hz1, hz2, norm_zero, norm_neg, norm_one]; split_ifs
      · simp [Complex.arg_neg_one, θT]
      · norm_num at *
  have hpi := Real.pi_pos
  have hwrapR : wrapAngleTwoPi ∘ θR = θR := funext fun m ↦ by
    simp [wrapAngleTwoPi_def, θR]
  have hwrapT : wrapAngleTwoPi ∘ θT = θT := funext fun m ↦ by
    have hfl : ⌊(Real.pi / 2) / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
      exact ⟨div_nonneg (by positivity) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith)⟩
    simp [wrapAngleTwoPi_def, θT, hfl]
  have hsq2 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hamps : optCoupledAmplitudes φR φT θR θT = (βR, βT) := by
    have haR (m : Fin 2) : (coupledAmpAux θR φR m).re = -Real.sqrt (1 / 2) := by
      rw [coupledAmpAux_apply, hφR]
      simp only [θR, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.star_def,
        star_neg, Complex.conj_ofReal, Complex.neg_re, Complex.ofReal_re]
    have haT (m : Fin 2) : (coupledAmpAux θT φT m).re = -Real.sqrt (1 / 2) := by
      have hcos : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      have h1 : star (-((Real.sqrt (1 / 2) : ℝ) : ℂ) * I) =
          ((Real.sqrt (1 / 2) : ℝ) : ℂ) * I := by simp
      rw [coupledAmpAux_apply, hφT, hcos, h1, show I * (((Real.sqrt (1 / 2) : ℝ) : ℂ) * I) =
          ((Real.sqrt (1 / 2) : ℝ) : ℂ) * (I * I) by ring, Complex.I_mul_I]
      simp only [mul_neg_one, Complex.neg_re, Complex.ofReal_re]
    have hsq : (-Real.sqrt (1 / 2)) ^ 2 + (-Real.sqrt (1 / 2)) ^ 2 = 1 := by
      rw [neg_sq, hsq2]; norm_num
    have hcos3 : Real.cos (3 * Real.pi / 4) = -Real.sqrt (1 / 2) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; linarith
    have hxi : coupledPolarXi (-Real.sqrt (1 / 2)) (-Real.sqrt (1 / 2)) = -(3 * Real.pi / 4) := by
      rw [coupledPolarXi_def, polarSign_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))),
        hsq, Real.sqrt_one, div_one, neg_one_mul]
      congr 1; rw [← hcos3]
      exact Real.arccos_cos (by positivity) (by linarith)
    have hω : optAmplitudeAngle (coupledPolarXi (-Real.sqrt (1 / 2)) (-Real.sqrt (1 / 2))) =
        Real.pi / 4 := by
      rw [hxi, optAmplitudeAngle_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h]; ring
    have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [optCoupledAmplitudes_def]; dsimp only; congr 1 <;> ext m
    · rw [haR, haT, hω, hsin_sq]
    · rw [haR, haT, hω, hcos_sq]
  rw [alternatingCoupledStep_def, hraw]
  dsimp only
  rw [hwrapR, hwrapT, hamps]

/-- Joint non-vacuity of all hypotheses of `broadcast_alg1_feasibility_and_power_convergence` on
a non-degenerate $K = 2, Q = 1, M = N = 2$ system (`L = 50`, `μ = 1/100`, `rMin = 1/2`,
`γMin = 1`) with nonzero channels and beamformer. -/
theorem broadcast_alg1_joint_nonvacuity :
    ∃ (hPk gPk : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hSq gSq : Fin 1 → EuclideanSpace ℂ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℂ) (w : ℕ → EuclideanSpace ℂ (Fin 2))
      (W : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (vR vT : ℕ → EuclideanSpace ℂ (Fin 2))
      (α : ℕ → Fin (2 + 1 + 1) → ℝ) (βR βT θR θT : ℕ → Fin 2 → ℝ)
      (lamR lamT : ℕ → EuclideanSpace ℂ (Fin 2)) (ρ η : ℕ → ℝ),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      (∀ t, w t ≠ 0) ∧
      IsBroadcastQoSFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (vR 0) (vT 0) (w 0) ∧
      0 ≤ η 0 ∧
      (∀ t, IsBroadcastSdpFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1)
        (fun _ ↦ 1) (vR t) (vT t) (W t)) ∧
      (∀ t W', IsBroadcastSdpFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1)
        (fun _ ↦ 1) (vR t) (vT t) W' → ((W t).trace).re ≤ (W'.trace).re) ∧
      (∀ t, W t = vecOuter (w (t + 1)).ofLp) ∧
      (∀ t, IsBroadcastP34RelaxedFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (w (t + 1))
        (fun _ ↦ 1) (fun _ ↦ 1) (vR t) (vT t) (vR (t + 1)) (vT (t + 1)) (α t)) ∧
      (∀ t i, 0 ≤ α t i) ∧
      (∀ t, (βR (t + 1), βT (t + 1), θR (t + 1), θT (t + 1)) =
        alternatingCoupledStep
          (pddShiftedDual (ρ t) (lamR t) (vR (t + 1)))
          (pddShiftedDual (ρ t) (lamT t) (vT (t + 1)))
          (βR t, βT t, θR t, θT t)) ∧
      (∀ t, (lamR (t + 1), lamT (t + 1), ρ (t + 1), η (t + 1)) =
        broadcastPddUpdateStep (vR (t + 1)) (vT (t + 1))
          (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
          (starRisCoeffVec (βT (t + 1)) (θT (t + 1)))
          (lamR t) (lamT t) (ρ t) (η t)) ∧
      (∀ t, pddConstraintViolation (vR (t + 1)) (vT (t + 1))
        (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
        (starRisCoeffVec (βT (t + 1)) (θT (t + 1))) = 0) := by
  let βR₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let βT₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR₀ : Fin 2 → ℝ := fun _ ↦ 0
  let θT₀ : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  have hSdp : IsBroadcastSdpFeasible 50 (1 / 100) (1 / 2) 1 bcnHPk bcnHPk bcnHSq bcnHSq bcnF
      (fun _ ↦ 1) (fun _ ↦ 1) bcnVR bcnVT (vecOuter bcnW.ofLp) :=
    (isBroadcastSdpFeasible_vecOuter_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr bcn_qosFeasible
  have hUM : IsUnitModulusSum bcnVR bcnVT :=
    isUnitModulusSum_starRisCoeffVec θR₀ θT₀ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      ((isStarRisFeasible_iff _ _ _ _).mp bcn_starRisFeasible).2.2.1
  have hP34 : IsBroadcastP34RelaxedFeasible 50 (1 / 100) (1 / 2) 1 bcnHPk bcnHPk bcnHSq bcnHSq
      bcnF bcnW (fun _ ↦ 1) (fun _ ↦ 1) bcnVR bcnVT bcnVR bcnVT 0 :=
    isBroadcastP34RelaxedFeasible_zero_self bcn_qosFeasible (fun _ ↦ one_pos)
      (fun _ ↦ one_pos) hUM
  refine ⟨bcnHPk, bcnHPk, bcnHSq, bcnHSq, bcnF, fun _ ↦ bcnW, fun _ ↦ vecOuter bcnW.ofLp,
    fun _ ↦ bcnVR, fun _ ↦ bcnVT, fun _ _ ↦ 0,
    fun _ ↦ βR₀, fun _ ↦ βT₀, fun _ ↦ θR₀, fun _ ↦ θT₀,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0,
    ?_, ?_, ?_, fun _ ↦ ?_, bcn_qosFeasible, le_rfl,
    fun _ ↦ hSdp, fun _ _ hW ↦ bcn_sdp_opt hW, fun _ ↦ rfl, fun _ ↦ hP34, fun _ _ ↦ le_rfl,
    fun _ ↦ half_pi_alternatingCoupledStep_fixed.symm, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · intro k; obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    · exact ⟨fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
        fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h,
        fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [bcnHSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
      fun h ↦ by simpa [bcnHSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [bcnF] at h0
  · intro h; have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp [bcnW] at h0
  · exact (broadcastPddUpdateStep_of_zero_violation bcnVR bcnVT bcnVR bcnVT 0 0 1 le_rfl
      (by rw [pddConstraintViolation_eq_zero_iff]; exact ⟨rfl, rfl⟩)).symm
  · rw [pddConstraintViolation_eq_zero_iff]; exact ⟨rfl, rfl⟩

/-! ### Appendix A (`P.A`) Printed Direction Counterexample -/

/-- Literal printed epigraph feasibility (`\textbf{P.A}`) where both `A.3` and `A.4` write the
$\ge$ direction $\mathrm{Tr}(\bm{B}_{u,k}\bm{W}) \ge b_{u,k}$ and
$\mathrm{Tr}(\overline{\bm{B}}_{u,q,k}\bm{W}) \ge \overline{b}_{u,q,k}$ for all
$u \in \{1, 2, 3\}$. -/
def IsAppendixPAPrintedFeasible {K Q M N : ℕ} (L : ℕ) (μ : Fin K → ℝ)
    (hPk : Fin K → EuclideanSpace ℂ (Fin N)) (gPk : Fin K → EuclideanSpace ℂ (Fin M))
    (hSq : Fin Q → EuclideanSpace ℂ (Fin N)) (gSq : Fin Q → EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ)
    (rMin γMin : ℝ) (vR vT : EuclideanSpace ℂ (Fin M))
    (WRef W : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ)
    (b1 b2 b3 : Fin K → ℝ) (bBar1 bBar2 bBar3 : Fin Q → Fin K → ℝ) : Prop :=
  W.PosSemidef ∧
    (∀ k, 0 < b1 k + σPkSq k ∧ 0 < b2 k + σPkSq k ∧
      rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (b1 k + σPkSq k) +
        (1 / 2 : ℝ) * Real.logb 2 (b2 k + σPkSq k) -
        Real.logb 2 (((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) -
        (b3 k - ((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re) /
          ((((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) * Real.log 2)) ∧
    (∀ q k, 0 < bBar1 q k + σSqSq q ∧ 0 < bBar2 q k + σSqSq q ∧
      rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (bBar1 q k + σSqSq q) +
        (1 / 2 : ℝ) * Real.logb 2 (bBar2 q k + σSqSq q) -
        Real.logb 2 (((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) -
        (bBar3 q k - ((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re) /
          ((((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) *
            Real.log 2)) ∧
    (∀ k, b1 k ≤ ((unicastB1 (hPk k) (gPk k) F vR k * W).trace).re ∧
      b2 k ≤ ((unicastB2 (hPk k) (gPk k) F vR k * W).trace).re ∧
      b3 k ≤ ((unicastB3 (hPk k) (gPk k) F vR k * W).trace).re) ∧
    (∀ q k, bBar1 q k ≤ ((unicastB1Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
      bBar2 q k ≤ ((unicastB2Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
      bBar3 q k ≤ ((unicastB3Bar μ (hSq q) (gSq q) F vT k * W).trace).re) ∧
    (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re)

/-- Equivalent expansion of `IsAppendixPAPrintedFeasible`. -/
@[simp, grind =] theorem isAppendixPAPrintedFeasible_iff {K Q M N : ℕ} (L : ℕ) (μ : Fin K → ℝ)
    (hPk : Fin K → EuclideanSpace ℂ (Fin N)) (gPk : Fin K → EuclideanSpace ℂ (Fin M))
    (hSq : Fin Q → EuclideanSpace ℂ (Fin N)) (gSq : Fin Q → EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ)
    (rMin γMin : ℝ) (vR vT : EuclideanSpace ℂ (Fin M))
    (WRef W : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ)
    (b1 b2 b3 : Fin K → ℝ) (bBar1 bBar2 bBar3 : Fin Q → Fin K → ℝ) :
    IsAppendixPAPrintedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W
        b1 b2 b3 bBar1 bBar2 bBar3 ↔
      W.PosSemidef ∧
        (∀ k, 0 < b1 k + σPkSq k ∧ 0 < b2 k + σPkSq k ∧
          rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (b1 k + σPkSq k) +
            (1 / 2 : ℝ) * Real.logb 2 (b2 k + σPkSq k) -
            Real.logb 2 (((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) -
            (b3 k - ((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re) /
              ((((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) *
                Real.log 2)) ∧
        (∀ q k, 0 < bBar1 q k + σSqSq q ∧ 0 < bBar2 q k + σSqSq q ∧
          rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (bBar1 q k + σSqSq q) +
            (1 / 2 : ℝ) * Real.logb 2 (bBar2 q k + σSqSq q) -
            Real.logb 2 (((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) -
            (bBar3 q k - ((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re) /
              ((((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) *
                Real.log 2)) ∧
        (∀ k, b1 k ≤ ((unicastB1 (hPk k) (gPk k) F vR k * W).trace).re ∧
          b2 k ≤ ((unicastB2 (hPk k) (gPk k) F vR k * W).trace).re ∧
          b3 k ≤ ((unicastB3 (hPk k) (gPk k) F vR k * W).trace).re) ∧
        (∀ q k, bBar1 q k ≤ ((unicastB1Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
          bBar2 q k ≤ ((unicastB2Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
          bBar3 q k ≤ ((unicastB3Bar μ (hSq q) (gSq q) F vT k * W).trace).re) ∧
        (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re) :=
  Iff.rfl

private noncomputable def paWVec : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![0, WithLp.toLp 2 ![2, 2]]
private noncomputable def paW : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  unicastLift paWVec
private noncomputable def paHSq : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0]]

private theorem pa_b3_trace (k : Fin 2) :
    ((unicastB3 (bcnHPk k) (bcnHPk k) bcnF bcnVR k * paW).trace).re =
      if k = 0 then 8 else 0 := by
  have hdr (u : EuclideanSpace ℂ (Fin 2)) :
      (((Matrix.blockDiagonal (fun _ : Fin 2 ↦ vecOuter u.ofLp) -
          vecOuter (blockEmbedVec k u)) * paW).trace).re =
        ∑ i ∈ Finset.univ.erase k, ‖⟪u, paWVec i⟫_ℂ‖ ^ 2 := by
    rw [erase_blockDiagonal_vecOuter, paW, unicastLift_def,
      trace_blockDiagonal_mul_eq_sum_blockDiag, Complex.re_sum,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp only [Matrix.blockDiag_blockDiagonal, ↓reduceIte, zero_mul, Matrix.trace_zero,
      Complex.zero_re, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [Finset.ne_of_mem_erase hi, re_trace_vecOuter_mul_vecOuter]
  rw [unicastB3_def, add_mul, Matrix.trace_add, Complex.add_re, unicastD_def, dpVec_def,
    unicastR_def, rpVec_def, (bcn_cascaded _).1, hdr]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  · simp [Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, bcnHPk, paWVec]
    norm_num
  · simp [Fin.sum_univ_two, paWVec]

private theorem pa_b12_trace (k : Fin 2) :
    ((unicastB1 (bcnHPk k) (bcnHPk k) bcnF bcnVR k * paW).trace).re =
        (if k = 0 then 8 else 16) ∧
      ((unicastB2 (bcnHPk k) (bcnHPk k) bcnF bcnVR k * paW).trace).re =
        (if k = 0 then 8 else 0) := by
  have hbe (u : EuclideanSpace ℂ (Fin 2)) :
      ((vecOuter (blockEmbedVec k u) * paW).trace).re = ‖⟪u, paWVec k⟫_ℂ‖ ^ 2 := by
    rw [paW, re_trace_vecOuter_blockEmbedVec_mul, blockDiag_unicastLift,
      re_trace_vecOuter_mul_vecOuter]
  rw [unicastB1_def, unicastB2_def, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, unicastH1_def, unicastH2_def, dpVec_def, rpVec_def,
    (bcn_cascaded _).1, blockEmbedVec_add, blockEmbedVec_sub, hbe, hbe, pa_b3_trace]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  · simp [paWVec]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, bcnHPk, paWVec]
    norm_num

private theorem pa_b3Bar_trace (k : Fin 2) :
    ((unicastB3Bar (fun _ ↦ 1 / 100) (paHSq 0) (paHSq 0) bcnF bcnVT k * paW).trace).re =
      if k = 0 then 8 else 0 := by
  have hbe (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
      ((vecOuter (blockEmbedVec i u) * paW).trace).re = ‖⟪u, paWVec i⟫_ℂ‖ ^ 2 := by
    rw [paW, re_trace_vecOuter_blockEmbedVec_mul, blockDiag_unicastLift,
      re_trace_vecOuter_mul_vecOuter]
  rw [unicastB3Bar_def, add_mul, Matrix.trace_add, Complex.add_re, unicastDBar_def,
    unicastRBar_def, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum,
    Complex.re_sum, Complex.re_sum]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  · rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton,
      Finset.sum_singleton, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, dqBarVec_def, rqBarVec_def, hbe, hbe, (bcn_cascaded _).2,
      inner_smul_left, norm_mul]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, paHSq, paWVec]
    norm_num
  · rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
      Finset.sum_singleton, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, dqBarVec_def, rqBarVec_def, hbe, hbe]
    simp [paWVec]

private theorem pa_b12Bar_trace (k : Fin 2) :
    ((unicastB1Bar (fun _ ↦ 1 / 100) (paHSq 0) (paHSq 0) bcnF bcnVT k * paW).trace).re = 8 ∧
      ((unicastB2Bar (fun _ ↦ 1 / 100) (paHSq 0) (paHSq 0) bcnF bcnVT k * paW).trace).re = 8 := by
  have hbe (u : EuclideanSpace ℂ (Fin 2)) :
      ((vecOuter (blockEmbedVec k u) * paW).trace).re = ‖⟪u, paWVec k⟫_ℂ‖ ^ 2 := by
    rw [paW, re_trace_vecOuter_blockEmbedVec_mul, blockDiag_unicastLift,
      re_trace_vecOuter_mul_vecOuter]
  rw [unicastB1Bar_def, unicastB2Bar_def, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, unicastH1Bar_def, unicastH2Bar_def, dqBarVec_def,
    rqBarVec_def, (bcn_cascaded _).2, blockEmbedVec_add, blockEmbedVec_sub, hbe, hbe,
    pa_b3Bar_trace]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  · simp [paWVec]
  · have hin : ⟪paHSq 0, paWVec 1⟫_ℂ = (2 : ℂ) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, paHSq, paWVec]
    rw [inner_add_left, inner_sub_left, inner_smul_left, hin, map_neg, Complex.conj_I, neg_neg]
    have hn1 : ‖(2 : ℂ) + I * 2‖ ^ 2 = 8 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hn2 : ‖(2 : ℂ) - I * 2‖ ^ 2 = 8 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [hn1, hn2]; norm_num

/-- Counterexample showing that the literal printed `A.3`/`A.4` inequality direction ($\ge$ for
all $u \in \{1, 2, 3\}$) in epigraph form `\textbf{P.A}` allows non-degenerate PSD matrices with
nonnegative slacks to satisfy `IsAppendixPAPrintedFeasible` while failing `IsUnicastP51Feasible`. -/
theorem errata_appendixPA_printed_direction :
    ∃ (hPk gPk : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hSq gSq : Fin 1 → EuclideanSpace ℂ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℂ) (βR βT θR θT : Fin 2 → ℝ)
      (WRef W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (b1 b2 b3 : Fin 2 → ℝ) (bBar1 bBar2 bBar3 : Fin 1 → Fin 2 → ℝ),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      IsStarRisFeasible βR βT θR θT ∧ WRef.PosSemidef ∧ W.PosSemidef ∧ W ≠ 0 ∧
      (∀ k, 0 ≤ b1 k ∧ 0 ≤ b2 k ∧ 0 ≤ b3 k) ∧
      (∀ q k, 0 ≤ bBar1 q k ∧ 0 ≤ bBar2 q k ∧ 0 ≤ bBar3 q k) ∧
      IsAppendixPAPrintedFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F
        (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        WRef W b1 b2 b3 bBar1 bBar2 bBar3 ∧
      ¬ IsUnicastP51Feasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F
        (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        WRef W := by
  have hlog2_lt : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h89 : (1 / 2 : ℝ) ≤ 8 / (9 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlogb2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨bcnHPk, bcnHPk, paHSq, paHSq, bcnF,
    fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ Real.pi / 2, paW, paW,
    ![8, 16], ![8, 0], ![0, 0], fun _ ↦ ![8, 8], fun _ ↦ ![8, 8], fun _ _ ↦ 0,
    ?_, ?_, ?_, bcn_starRisFeasible, posSemidef_unicastLift paWVec,
    posSemidef_unicastLift paWVec, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    · exact ⟨fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
        fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h,
        fun h ↦ by simpa [bcnHPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [paHSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
      fun h ↦ by simpa [paHSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [bcnF] at h0
  · intro h; have h0 := congr_fun (congr_fun h (0, 1)) (0, 1)
    simp [paW, unicastLift_def, Matrix.blockDiagonal_apply, vecOuter_apply, paWVec] at h0
  · intro k; fin_cases k <;> norm_num
  · intro q k; fin_cases q; fin_cases k <;> norm_num
  · change IsAppendixPAPrintedFeasible 50 (fun _ ↦ 1 / 100) bcnHPk bcnHPk paHSq paHSq bcnF
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 bcnVR bcnVT paW paW
      ![8, 16] ![8, 0] ![0, 0] (fun _ ↦ ![8, 8]) (fun _ ↦ ![8, 8]) (fun _ _ ↦ 0)
    rw [isAppendixPAPrintedFeasible_iff]
    refine ⟨posSemidef_unicastLift paWVec, fun k ↦ ?_, fun q k ↦ ?_, fun k ↦ ?_,
      fun q k ↦ ?_, fun q ↦ ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      · rw [pa_b3_trace]; refine ⟨by norm_num, by norm_num, ?_⟩
        simp only [Matrix.cons_val_zero, ↓reduceIte]
        have heq : (1 / 2 : ℝ) * Real.logb 2 (8 + 1) + (1 / 2 : ℝ) * Real.logb 2 (8 + 1) -
            Real.logb 2 (8 + 1) - (0 - 8) / ((8 + 1) * Real.log 2) = 8 / (9 * Real.log 2) := by
          ring
        linarith
      · rw [pa_b3_trace]; refine ⟨by norm_num, by norm_num, ?_⟩
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte, zero_add,
          sub_self, zero_div, sub_zero, Real.logb_one, mul_zero, add_zero]
        have hle : (1 : ℝ) ≤ Real.logb 2 (16 + 1) := by
          rw [← hlogb2]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        exact (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2 * 1).trans
          (mul_le_mul_of_nonneg_left hle (by norm_num))
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      · rw [pa_b3Bar_trace]; refine ⟨by norm_num, by norm_num, ?_⟩
        simp only [Matrix.cons_val_zero, ↓reduceIte]
        have heq : (1 / 2 : ℝ) * Real.logb 2 (8 + 1) + (1 / 2 : ℝ) * Real.logb 2 (8 + 1) -
            Real.logb 2 (8 + 1) - (0 - 8) / ((8 + 1) * Real.log 2) = 8 / (9 * Real.log 2) := by
          ring
        linarith
      · rw [pa_b3Bar_trace]; refine ⟨by norm_num, by norm_num, ?_⟩
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte, zero_add,
          sub_self, zero_div, sub_zero, Real.logb_one]
        have hle : (1 : ℝ) ≤ Real.logb 2 (8 + 1) := by
          rw [← hlogb2]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        have hhalf := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2 * 1 + 1 / 2 * 1).trans (add_le_add hhalf hhalf)
    · rw [(pa_b12_trace k).1, (pa_b12_trace k).2, pa_b3_trace]
      (obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide) <;> norm_num
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [(pa_b12Bar_trace k).1, (pa_b12Bar_trace k).2, pa_b3Bar_trace]
      (obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide) <;> norm_num
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [paW, unicastC15Bar_unicastLift_iff (μ := fun _ ↦ 1 / 100) (σSq := (1 : ℝ)) 50
        (fun _ ↦ by norm_num) (paHSq 0) (paHSq 0) bcnF bcnVT paWVec (by norm_num) 1,
        unicastSecondarySinr_def, (bcn_cascaded _).2]
      simp [Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, paHSq, paWVec]
      norm_num
  · change ¬ IsUnicastP51Feasible 50 (fun _ ↦ 1 / 100) bcnHPk bcnHPk paHSq paHSq bcnF
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 bcnVR bcnVT paW paW
    intro hFeas
    have hnz := blockDiag_ne_zero_of_isUnicastP51Feasible (by norm_num)
      (posSemidef_unicastLift paWVec) hFeas 0 (by norm_num)
    apply hnz; rw [paW, blockDiag_unicastLift]
    ext r s; simp [paWVec, vecOuter_apply]

end Papers.arxiv_2304_10095

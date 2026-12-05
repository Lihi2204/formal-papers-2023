module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charbel Bou Chaaya, Mohamad Assaad, Tijani
   Chahed, "Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks",
   arXiv:2301.09096 (v1), https://arxiv.org/abs/2301.09096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09096.AlternatingOptimization
import Mathlib.Tactic

/-!
# Numerical Benchmarks, Intended-Domain Instantiations, and Literal (P2) Counterexample

This module formalizes the Section IV simulation benchmark parameters and constructs concrete
multi-antenna ($N_a = 2$), multi-element RIS ($M = 2$), multi-beam ($N = 2$), multi-zone ($Q = 2$)
line-of-sight (LoS) wireless network instantiations under standard Lean axioms establishing:
1. joint intended-domain non-vacuity across Problems (P1), repaired (P2), (P3), (P4), Algorithm 3,
   and Algorithm 4,
2. a concrete LoS counterexample showing that the literal lifted formulation (P2)
   (`main.tex:156-166`) is not equivalent to the fixed-$\bm{\theta}$ sub-problem of (P1) due to
   the omitted active-beam constraint $\sum_{n=1}^N y_n \ge 1$, while the repaired formulation
   `IsP2RepairedOptimal` restores exact equivalence, and
3. a non-constant, strictly improving alternating optimization trajectory in which optimizing the
   RIS phase shifts via Problem (P4) increases residual SNR from $8$ to $72$ and strictly raises
   the initial access objective from $0$ to $2$.

## Main declarations

* `Papers.«arxiv-2301.09096».simNumUsers`, `Papers.«arxiv-2301.09096».simNumZones`,
  `Papers.«arxiv-2301.09096».simCellRadiusMeters`, `Papers.«arxiv-2301.09096».simNumAntennas`,
  `Papers.«arxiv-2301.09096».simNumBeams`, `Papers.«arxiv-2301.09096».simNumRISElements`,
  `Papers.«arxiv-2301.09096».simTransmitPower`, `Papers.«arxiv-2301.09096».simDecayExponent`,
  `Papers.«arxiv-2301.09096».conventionalSweepTimeslots`,
  `Papers.«arxiv-2301.09096».simConventionalSweepTimeslots_eq`:
  Section IV simulation setup constants and conventional exhaustive beam-sweeping baseline.
* `Papers.«arxiv-2301.09096».losBenchmarkHR`, `Papers.«arxiv-2301.09096».losBenchmarkG`,
  `Papers.«arxiv-2301.09096».losBenchmarkHD`, `Papers.«arxiv-2301.09096».losBenchmarkB`,
  `Papers.«arxiv-2301.09096».losBenchmark_zoneSNR_eq`,
  `Papers.«arxiv-2301.09096».losBenchmark_joint_nonvacuity`:
  Concrete $2$-antenna, $2$-element RIS, $2$-beam, $2$-zone LoS wireless system and joint
  non-vacuity verification across all sub-problems and algorithms.
* `Papers.«arxiv-2301.09096».p2_literal_not_equiv_p1_counterexample`:
  Concrete LoS counterexample proving the repairable source erratum in literal Problem (P2)
  (`main.tex:156-166`, `arXiv:2301.09096v1`) and verifying the sharp repair
  `IsP2RepairedOptimal`.
* `Papers.«arxiv-2301.09096».losBenchmark_strict_improvement_trajectory`:
  Concrete non-constant alternating optimization trajectory showing strict objective improvement
  $0 < 2$ unlocked by updating RIS phases from destructive ($\bm{\theta}^0 = [\pi, \pi]^T$) to
  constructive ($\bm{\theta}^1 = [0, 0]^T$) reflection via Problem (P4).

## Source correspondence

* Section III-A (`\label{P2}`, lines 156–166): `p2_literal_not_equiv_p1_counterexample`.
* Section III-C (`\label{alg: alt}`, lines 299–327): `losBenchmark_strict_improvement_trajectory`.
* Section IV (`\label{sec:4}`, lines 349–360): `simNumUsers`, `simNumZones`,
  `simCellRadiusMeters`, `simNumAntennas`, `simNumBeams`, `simNumRISElements`,
  `simTransmitPower`, `simDecayExponent`, `conventionalSweepTimeslots`,
  `simConventionalSweepTimeslots_eq`, `losBenchmark_zoneSNR_eq`, `losBenchmark_joint_nonvacuity`.
-/

public section

open Matrix Complex
open scoped BigOperators Matrix

namespace Papers.arxiv_2301_09096

/-! ### Numerical Simulation Parameters -/

/-- Number of users in the circular cell simulation setup ($100$ users). -/
def simNumUsers : ℕ := 100
/-- Number of spatial regions/zones in the circular cell simulation setup ($Q = 40$). -/
def simNumZones : ℕ := 40
/-- Cell radius in meters ($1000\text{ m} = 1\text{ km}$). -/
def simCellRadiusMeters : ℝ := 1000
/-- Number of base-station transmit antennas in the simulation setup ($N_a = 64$). -/
def simNumAntennas : ℕ := 64
/-- Number of base-station transmit beams in the simulation setup ($N = 64$). -/
def simNumBeams : ℕ := 64
/-- Number of RIS reflecting elements in the simulation setup ($M = 64$). -/
def simNumRISElements : ℕ := 64
/-- Base-station transmit power in Watts ($P_t = 1\text{ W}$). -/
def simTransmitPower : ℝ := 1
/-- Path-loss decay exponent ($\alpha = 2.75$). -/
noncomputable def simDecayExponent : ℝ := 2.75

/-- Number of timeslots required by conventional exhaustive beam sweeping without an RIS, equal to
the number of base-station beams $N$. -/
def conventionalSweepTimeslots (N : ℕ) : ℕ := N

theorem conventionalSweepTimeslots_def (N : ℕ) :
    conventionalSweepTimeslots N = N := by rfl

/-- For the $64$-beam base-station configuration, conventional exhaustive beam sweeping requires
$64$ timeslots, whereas the multi-timeslot initial access algorithm with $Q = 40$ zones terminates
in at most $40 < 64$ timeslots whenever each active timeslot covers at least one remaining zone. -/
theorem simConventionalSweepTimeslots_eq :
    conventionalSweepTimeslots simNumBeams = 64 ∧
      simNumZones < conventionalSweepTimeslots simNumBeams := by decide

/-! ### Concrete Multi-Element Line-of-Sight (LoS) Wireless System -/

/-- Concrete $2$-zone, $2$-element RIS, $2$-antenna BS line-of-sight (LoS) RIS-to-zone channel
family $\bm{h}_{r,q} \in \mathbb{C}^2$ built from `losRISZoneChannel` at reference distance
$d_{r,q} = D_0 = 1$, reference path loss $C_0 = 1$, decay exponent $\alpha = 2$, half-wavelength
spacing $d_m = 1/2, \lambda = 1$, and broadside angle $\phi_{r,q} = \pi / 2$. -/
noncomputable def losBenchmarkHR (_q : Fin 2) : Fin 2 → ℂ :=
  losRISZoneChannel 1 1 2 1 (1 / 2) 1 (Real.pi / 2) 2

/-- Concrete $2 \times 2$ LoS BS-to-RIS channel matrix $\bm{G} \in \mathbb{C}^{2 \times 2}$ built
from `losBSRISMatrix` at reference distance $d_0 = D_0 = 1$, $C_0 = 1$, $\alpha = 2$,
$d_m = d_a = 1/2$, $\lambda = 1$, and broadside angles $\phi_i = \vartheta_0 = \pi / 2$. -/
noncomputable def losBenchmarkG : Matrix (Fin 2) (Fin 2) ℂ :=
  losBSRISMatrix 1 1 2 1 (1 / 2) (1 / 2) 1 (Real.pi / 2) (Real.pi / 2) 2 2

/-- Concrete $2$-zone, $2$-antenna LoS direct BS-to-zone channel family $\bm{h}_{d,q} \in
\mathbb{C}^2$ built from `losDirectChannel` at reference distance $d_q = D_0 = 1$, $C_0 = 1$,
$\alpha = 2$, $d_a = 1/2$, $\lambda = 1$, and broadside angle $\vartheta_q = \pi / 2$. -/
noncomputable def losBenchmarkHD (_q : Fin 2) : Fin 2 → ℂ :=
  losDirectChannel 1 1 2 1 (1 / 2) 1 (Real.pi / 2) 2

/-- Concrete $2$-beam, $2$-antenna LoS BS transmit beam codebook $\bm{b}_n \in \mathbb{C}^2$ built
from `losBeam` with unit transmit power $P_t = 1$, half-wavelength spacing $d_a = 1/2, \lambda = 1$,
and broadside angle $\varphi_n = \pi / 2$. -/
noncomputable def losBenchmarkB (_n : Fin 2) : Fin 2 → ℂ :=
  losBeam 1 (1 / 2) 1 (Real.pi / 2) 2

private theorem steeringVec_zero_two (k : Fin 2) :
    steeringVec 0 2 k = 1 / (Real.sqrt 2 : ℂ) := by
  rw [steeringVec_apply]; simp

private theorem losBenchmarkHR_apply (q m : Fin 2) :
    losBenchmarkHR q m = 1 := by
  rw [losBenchmarkHR, losRISZoneChannel_apply, Real.cos_pi_div_two, mul_zero,
    steeringVec_zero_two, pathLoss_at_ref 1 zero_lt_one 2, mul_one]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  exact mul_one_div_cancel hne

private theorem losBenchmarkHD_apply (q k : Fin 2) :
    losBenchmarkHD q k = 1 := by
  rw [losBenchmarkHD, losDirectChannel_apply, Real.cos_pi_div_two, mul_zero,
    steeringVec_zero_two, pathLoss_at_ref 1 zero_lt_one 2, mul_one]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  exact mul_one_div_cancel hne

private theorem losBenchmarkG_apply (m k : Fin 2) :
    losBenchmarkG m k = 1 := by
  rw [losBenchmarkG, losBSRISMatrix_apply, Real.cos_pi_div_two, mul_zero,
    steeringVec_zero_two, steeringVec_zero_two, pathLoss_at_ref 1 zero_lt_one 2, mul_one]
  have hsqrt4 : Real.sqrt ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 := by
    norm_num
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hsqrt4]
  simp only [Complex.ofReal_ofNat, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  rw [div_mul_div_comm, one_mul, hsq2]
  norm_num

private theorem losBenchmarkB_apply (n k : Fin 2) :
    losBenchmarkB n k = 1 / (Real.sqrt 2 : ℂ) := by
  rw [losBenchmarkB, losBeam_apply, Real.cos_pi_div_two, mul_zero, steeringVec_zero_two,
    Real.sqrt_one, Complex.ofReal_one, one_mul]

private theorem losBenchmark_channelBeamResponse (q n : Fin 2) :
    channelBeamResponse (losBenchmarkHR q) (0 : Fin 2 → ℝ) losBenchmarkG
      (losBenchmarkHD q) (losBenchmarkB n) = 6 / (Real.sqrt 2 : ℂ) := by
  rw [channelBeamResponse_def, dotProduct, Fin.sum_univ_two]
  have heff : ∀ k : Fin 2,
      effectiveChannelConj (losBenchmarkHR q) (0 : Fin 2 → ℝ) losBenchmarkG
        (losBenchmarkHD q) k = 3 := by
    intro k
    rw [effectiveChannelConj_apply, risMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simp [losBenchmarkHR_apply, losBenchmarkG_apply, losBenchmarkHD_apply, Matrix.diagonal]
    norm_num
  rw [heff 0, heff 1, losBenchmarkB_apply, losBenchmarkB_apply]
  ring

private theorem losBenchmark_norm_sq_channelBeamResponse (q n : Fin 2) :
    ‖channelBeamResponse (losBenchmarkHR q) (0 : Fin 2 → ℝ) losBenchmarkG
      (losBenchmarkHD q) (losBenchmarkB n)‖ ^ 2 = 18 := by
  rw [losBenchmark_channelBeamResponse, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem losBenchmark_channelBeamResponse_pi (q n : Fin 2) :
    channelBeamResponse (losBenchmarkHR q) (fun _ => Real.pi) losBenchmarkG
      (losBenchmarkHD q) (losBenchmarkB n) = -2 / (Real.sqrt 2 : ℂ) := by
  rw [channelBeamResponse_def, dotProduct, Fin.sum_univ_two]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have heff : ∀ k : Fin 2,
      effectiveChannelConj (losBenchmarkHR q) (fun _ => Real.pi) losBenchmarkG
        (losBenchmarkHD q) k = -1 := by
    intro k
    rw [effectiveChannelConj_apply, risMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simp [losBenchmarkHR_apply, losBenchmarkG_apply, losBenchmarkHD_apply, Matrix.diagonal, hexp]
  rw [heff 0, heff 1, losBenchmarkB_apply, losBenchmarkB_apply]
  ring

private theorem losBenchmark_norm_sq_channelBeamResponse_pi (q n : Fin 2) :
    ‖channelBeamResponse (losBenchmarkHR q) (fun _ => Real.pi) losBenchmarkG
      (losBenchmarkHD q) (losBenchmarkB n)‖ ^ 2 = 2 := by
  rw [losBenchmark_channelBeamResponse_pi, norm_div, norm_neg, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem losBenchmark_zoneSNR_eq_of_sum_pos (q : Fin 2) {y : Fin 2 → ℝ}
    (hy_pos : 0 < ∑ n : Fin 2, y n) :
    zoneSNR (losBenchmarkHR q) (0 : Fin 2 → ℝ) losBenchmarkG (losBenchmarkHD q)
      losBenchmarkB 1 y = 18 := by
  rw [zoneSNR_def]
  have hnum :
      (∑ n : Fin 2, ‖channelBeamResponse (losBenchmarkHR q) (0 : Fin 2 → ℝ) losBenchmarkG
        (losBenchmarkHD q) (losBenchmarkB n)‖ ^ 2 * y n) =
        18 * ∑ n : Fin 2, y n := by
    simp only [losBenchmark_norm_sq_channelBeamResponse, ← Finset.mul_sum]
  rw [hnum, one_pow, one_mul, mul_div_cancel_right₀ _ (ne_of_gt hy_pos)]

private theorem losBenchmark_zoneSNR_pi_eq_of_sum_pos (q : Fin 2) {y : Fin 2 → ℝ}
    (hy_pos : 0 < ∑ n : Fin 2, y n) :
    zoneSNR (losBenchmarkHR q) (fun _ => Real.pi) losBenchmarkG (losBenchmarkHD q)
      losBenchmarkB 1 y = 2 := by
  rw [zoneSNR_def]
  have hnum :
      (∑ n : Fin 2, ‖channelBeamResponse (losBenchmarkHR q) (fun _ => Real.pi) losBenchmarkG
        (losBenchmarkHD q) (losBenchmarkB n)‖ ^ 2 * y n) =
        2 * ∑ n : Fin 2, y n := by
    simp only [losBenchmark_norm_sq_channelBeamResponse_pi, ← Finset.mul_sum]
  rw [hnum, one_pow, one_mul, mul_div_cancel_right₀ _ (ne_of_gt hy_pos)]

/-- In the $2$-antenna, $2$-element RIS, $2$-beam, $2$-zone LoS benchmark system with unit noise
variance $\sigma = 1$, all beams active ($\bm{y} = [1, 1]^T$), and zero RIS phase shifts
$\bm{\theta} = [0, 0]^T$, every zone achieves an exact received SNR of $18$. -/
theorem losBenchmark_zoneSNR_eq (q : Fin 2) :
    zoneSNR (losBenchmarkHR q) (0 : Fin 2 → ℝ) losBenchmarkG (losBenchmarkHD q)
      losBenchmarkB 1 (1 : Fin 2 → ℝ) = 18 :=
  losBenchmark_zoneSNR_eq_of_sum_pos q (by rw [Fin.sum_univ_two]; norm_num)

/-! ### Joint Intended-Domain Non-Vacuity -/

/-- Joint intended-domain non-vacuity theorem: on the concrete $2$-antenna, $2$-element RIS,
$2$-beam, $2$-zone LoS wireless system with positive noise $\sigma = 1$, positive SNR threshold
$\tau = 1$, and positive user weights $w_q = 1$, the full-coverage state
$(\bm{y} = \bm{1}, \bm{r} = \bm{1}, \bm{\theta} = \bm{0})$ simultaneously satisfies:
1. global optimality for the single-timeslot initial access problem with objective value $2 > 0$,
2. rank-one feasibility and optimality for the repaired lifted first sub-problem,
3. rank-one feasibility for both formulations of the second sub-problem,
4. the alternating optimization trajectory conditions and convergence, and
5. single-timeslot termination of the multi-timeslot initial access procedure with
   $\mathrm{tr}(\bm{F}^+) = 0$. -/
theorem losBenchmark_joint_nonvacuity :
    let y : Fin 2 → ℝ := 1
    let r : Fin 2 → ℝ := 1
    let θ : Fin 2 → ℝ := 0
    let w : Fin 2 → ℝ := 1
    let V := p2RankOneMatrix (p2StackedVec y r)
    let T := p3RankOneMatrix (augmentedPhaseVec (phaseConjVec θ))
    IsP1Optimal losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w y r θ ∧
      p1Objective w r = 2 ∧
      IsP2RepairedOptimal losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w V ∧
      IsP3Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y r T ∧
      IsP4Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y r T
        (optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB y T) ∧
      IsAlternatingOptSeq losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w
        (fun _ => y) (fun _ => r) (fun _ => θ) ∧
      remainingZones (updateZoneWeights w r) = ∅ ∧
      (p2MatrixF (updateZoneWeights w r) : Matrix (P2Index 2 2) (P2Index 2 2) ℝ).trace = 0 := by
  intro y r θ w V T
  have hy_bin : IsBinaryVec y := isBinaryVec_one
  have hr_bin : IsBinaryVec r := isBinaryVec_one
  have hθ_val : IsValidPhaseShift θ := isValidPhaseShift_zero
  have hy_pos : 0 < ∑ n : Fin 2, y n := by
    rw [Fin.sum_univ_two]; norm_num [y]
  have hP1Feas :
      IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y r θ := by
    rw [isP1Feasible_iff]
    refine ⟨fun q => ?_, hθ_val, hr_bin, hy_bin, hy_pos⟩
    rw [isZoneActivated_iff, losBenchmark_zoneSNR_eq]
    norm_num [r]
  have hObj : p1Objective w r = 2 := by
    rw [p1Objective_def, Fin.sum_univ_two]; norm_num [w, r]
  have hOpt :
      ∀ (y' : Fin 2 → ℝ) (r' : Fin 2 → ℝ) (θ' : Fin 2 → ℝ),
        IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y' r' θ' →
          p1Objective w r' ≤ p1Objective w r := by
    intro y' r' θ' hfeas'
    have hr' : IsBinaryVec r' :=
      ((isP1Feasible_iff losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1
        y' r' θ').mp hfeas').2.2.1
    calc
      p1Objective w r' ≤ ∑ q : Fin 2, w q :=
        p1Objective_le_sum_of_isBinaryVec (fun _ => by norm_num [w]) hr'
      _ = p1Objective w r := by rw [hObj, Fin.sum_univ_two]; norm_num [w]
  have hP1Opt :
      IsP1Optimal losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w y r θ :=
    (isP1Optimal_iff losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w y r θ).mpr
      ⟨hP1Feas, hOpt⟩
  have hP2RepOpt :
      IsP2RepairedOptimal losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w V :=
    (isP2RepairedOptimal_p2RankOneMatrix_stacked_iff losBenchmarkHR hθ_val losBenchmarkG
      losBenchmarkHD losBenchmarkB one_ne_zero 1 w y r).mpr
      ((isP1FixedThetaOptimal_iff ..).mpr ⟨hP1Feas, fun y' r' hfeas' => hOpt y' r' θ hfeas'⟩)
  have hP3Feas :
      IsP3Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y r T :=
    (isP3Feasible_p3RankOneMatrix_phaseConjVec_iff losBenchmarkHR losBenchmarkG losBenchmarkHD
      losBenchmarkB one_ne_zero 1 hy_bin hy_pos hr_bin hθ_val).mpr hP1Feas
  rcases (isP3Feasible_iff losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1
    y r T).mp hP3Feas with ⟨hP3SDR, hTRank⟩
  have hP4Feas :
      IsP4Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y r T
        (optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB y T) :=
    (isP4Feasible_iff losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 y r T _).mpr
      ⟨isP4SDRFeasible_optimalResidualSNR_of_isP3SDRFeasible hr_bin hP3SDR, hTRank⟩
  have hAltSeq :
      IsAlternatingOptSeq losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 1 w
        (fun _ => y) (fun _ => r) (fun _ => θ) :=
    (isAlternatingOptSeq_iff ..).mpr fun _ =>
      (isAlternatingOptStep_iff ..).mpr ⟨hP1Feas, hP1Feas, hP1Feas,
        fun y' r' hfeas' => hOpt y' r' θ hfeas'⟩
  have hUpdZero : updateZoneWeights w r = 0 := by
    ext q
    exact updateZoneWeights_of_activated w rfl
  have hRemEmpty : remainingZones (updateZoneWeights w r) = ∅ := by
    rw [hUpdZero, Finset.eq_empty_iff_forall_notMem]
    intro q
    rw [mem_remainingZones_iff]
    exact lt_irrefl 0
  have hTraceZero :
      (p2MatrixF (updateZoneWeights w r) : Matrix (P2Index 2 2) (P2Index 2 2) ℝ).trace = 0 := by
    rw [trace_p2MatrixF_updateZoneWeights_eq_sub w hr_bin, trace_p2MatrixF, hObj,
      Fin.sum_univ_two]
    norm_num [w]
  exact ⟨hP1Opt, hObj, hP2RepOpt, hP3Feas, hP4Feas, hAltSeq, hRemEmpty, hTraceZero⟩

/-! ### Concrete LoS Counterexample to Literal (P2) Equivalence and Sharp Repair -/

/-- Concrete counterexample to the literal equivalence claim for Problem (P2)
(`main.tex:156-166`, `arXiv:2301.09096v1`): on the $2$-antenna, $2$-element RIS, $2$-beam, $2$-zone
LoS system with $\sigma = 1$, SNR threshold $\tau = 20$ (exceeding the achievable SNR of $18$),
positive zone weights $w_q = 1$, and fixed valid RIS phase shifts $\bm{\theta} = [0, 0]^T$:
1. Every binary pair $(\bm{y}, \bm{r}) \in \{0, 1\}^2 \times \{0, 1\}^2$ satisfying the activation
   constraints `IsZoneActivated` (whether or not $\sum_n y_n > 0$ is imposed) has $\bm{r} = \bm{0}$
   and objective $0$.
2. The optimal value of the fixed-$\bm{\theta}$ sub-problem of (P1) is $0$, attained at
   $(\bm{y} = \bm{1}, \bm{r} = \bm{0})$.
3. Yet the spurious zero-beam matrix $\bm{V}_0 = \bm{v}_0 \bm{v}_0^T$ with
   $\bm{v}_0 = [\bm{0}_2^T, \bm{1}_2^T, 1]^T$ is feasible and globally optimal for literal (P2)
   with strictly larger objective $2 > 0$.
4. Adding the linear active-beam constraint $\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$ excludes $\bm{V}_0$
   and restores exact equivalence with fixed-$\bm{\theta}$ (P1), with optimal value $0$. -/
theorem p2_literal_not_equiv_p1_counterexample :
    let θ : Fin 2 → ℝ := 0
    let w : Fin 2 → ℝ := 1
    let V₀ := p2RankOneMatrix (p2StackedVec (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
    let V_rep := p2RankOneMatrix (p2StackedVec (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ))
    (∀ (y : Fin 2 → ℝ) (r : Fin 2 → ℝ), IsBinaryVec y → IsBinaryVec r →
        (∀ q : Fin 2, IsZoneActivated (losBenchmarkHR q) θ losBenchmarkG (losBenchmarkHD q)
          losBenchmarkB 1 20 y (r q)) →
        r = 0 ∧ p1Objective w r = 0) ∧
      IsP1FixedThetaOptimal losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 w
        (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) θ ∧
      IsP2Optimal losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 w V₀ ∧
      p2Objective w V₀ = 2 ∧
      ¬ IsP2RepairedFeasible losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 V₀ ∧
      IsP2RepairedOptimal losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 w
        V_rep ∧
      p2Objective w V_rep = 0 := by
  intro θ w V₀ V_rep
  have hθ_val : IsValidPhaseShift θ := isValidPhaseShift_zero
  have hall_zero :
      ∀ (y : Fin 2 → ℝ) (r : Fin 2 → ℝ), IsBinaryVec y → IsBinaryVec r →
        (∀ q : Fin 2, IsZoneActivated (losBenchmarkHR q) θ losBenchmarkG (losBenchmarkHD q)
          losBenchmarkB 1 20 y (r q)) →
        r = 0 ∧ p1Objective w r = 0 := by
    intro y r hy hr hact
    have hsnr_le : ∀ q : Fin 2,
        zoneSNR (losBenchmarkHR q) θ losBenchmarkG (losBenchmarkHD q) losBenchmarkB 1 y ≤ 18 := by
      intro q
      have hsum_nonneg : 0 ≤ ∑ n : Fin 2, y n :=
        Finset.sum_nonneg fun n _ => nonneg_of_isBinaryVec hy n
      rcases eq_or_lt_of_le hsum_nonneg with h0 | hpos
      · rw [zoneSNR_def, ← h0, mul_zero, div_zero]
        norm_num
      · rw [losBenchmark_zoneSNR_eq_of_sum_pos q hpos]
    have hr0 : r = 0 := by
      ext q
      rcases (isBinaryVec_iff r).mp hr q with hq0 | hq1
      · exact hq0
      · have hq := (isZoneActivated_iff ..).mp (hact q)
        have hle := hsnr_le q
        rw [hq1, mul_one] at hq
        linarith
    refine ⟨hr0, ?_⟩
    rw [hr0, p1Objective_def]
    simp
  have hP1Feas :
      IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 20
        (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) θ :=
    isP1Feasible_all_beams_zero_zones (by norm_num) losBenchmarkHR losBenchmarkG losBenchmarkHD
      losBenchmarkB 1 20 hθ_val
  have hP1Opt :
      IsP1FixedThetaOptimal losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 w
        (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) θ := by
    rw [isP1FixedThetaOptimal_iff]
    refine ⟨hP1Feas, fun y' r' hfeas' => ?_⟩
    have ⟨hact', _, hr', hy', _⟩ := (isP1Feasible_iff ..).mp hfeas'
    have hobj' := (hall_zero y' r' hy' hr' hact').2
    rw [hobj', p1Objective_def]
    simp
  have hP2LitOpt :
      IsP2Optimal losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 w V₀ :=
    isP2Optimal_zero_beams_all_zones losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB
      1 20 (fun _ => by norm_num [w])
  have hV₀_obj : p2Objective w V₀ = 2 := by
    rw [p2Objective_stacked_of_isBinaryVec w 0 isBinaryVec_one, p1Objective_def, Fin.sum_univ_two]
    norm_num [w]
  have hV₀_not_rep :
      ¬ IsP2RepairedFeasible losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 V₀ :=
    by
      intro hrep
      have hbeam : 1 ≤ (p2MatrixD * V₀).trace :=
        ((isP2RepairedSDRFeasible_iff ..).mp ((isP2RepairedFeasible_iff ..).mp hrep).1).2
      rw [trace_p2MatrixD_mul_stacked_of_isBinaryVec isBinaryVec_zero (1 : Fin 2 → ℝ)] at hbeam
      norm_num at hbeam
  have hP2RepOpt :
      IsP2RepairedOptimal losBenchmarkHR θ losBenchmarkG losBenchmarkHD losBenchmarkB 1 20 w
        V_rep :=
    (isP2RepairedOptimal_p2RankOneMatrix_stacked_iff losBenchmarkHR hθ_val losBenchmarkG
      losBenchmarkHD losBenchmarkB one_ne_zero 20 w (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ)).mpr hP1Opt
  have hVrep_obj : p2Objective w V_rep = 0 := by
    rw [p2Objective_stacked_of_isBinaryVec w 1 isBinaryVec_zero, p1Objective_def]
    simp
  exact ⟨hall_zero, hP1Opt, hP2LitOpt, hV₀_obj, hV₀_not_rep, hP2RepOpt, hVrep_obj⟩

/-! ### Strictly Improving Alternating Optimization Trajectory -/

/-- Non-constant, strictly improving alternating optimization trajectory on the $2$-antenna,
$2$-element RIS, $2$-beam, $2$-zone LoS wireless system with $\sigma = 1$, SNR threshold
$\tau = 10$, and unit weights $w_q = 1$:
- At iteration $k = 0$, destructive RIS reflection $\bm{\theta}^0 = [\pi, \pi]^T$ yields
  $\mathrm{SNR}_q = 2 < 10$, so optimal coverage is $\bm{r}^0 = \bm{0}$ with objective $0$.
- Updating the RIS phase shifts to constructive reflection $\bm{\theta}^1 = [0, 0]^T$ via Problem
  (P4) keeps $(\bm{y}^0, \bm{r}^0)$ feasible while raising the weighted residual SNR objective
  from $8$ to $72$ ($\mathrm{SNR}_q$ increases from $2$ to $18 \ge 10$).
- Solving the repaired first sub-problem at $\bm{\theta}^1$ then yields full coverage
  $\bm{r}^1 = \bm{1}$ with strictly larger objective $2 > 0$, after which the trajectory remains
  at the global optimum. -/
theorem losBenchmark_strict_improvement_trajectory :
    let w : Fin 2 → ℝ := 1
    let ySeq : ℕ → Fin 2 → ℝ := fun _ => 1
    let rSeq : ℕ → Fin 2 → ℝ := fun k => if k = 0 then 0 else 1
    let θSeq : ℕ → Fin 2 → ℝ := fun k => if k = 0 then (fun _ => Real.pi) else 0
    let T₀ := p3RankOneMatrix (augmentedPhaseVec (phaseConjVec (θSeq 0)))
    let T₁ := p3RankOneMatrix (augmentedPhaseVec (phaseConjVec (θSeq 1)))
    IsAlternatingOptSeq losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 10 w
        ySeq rSeq θSeq ∧
      altObjective w (p2StackedVec (ySeq 0) (rSeq 0)) (θSeq 0) = 0 ∧
      altObjective w (p2StackedVec (ySeq 1) (rSeq 1)) (θSeq 1) = 2 ∧
      p4Objective (rSeq 0) w
        (optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB (ySeq 0) T₀) =
        8 ∧
      p4Objective (rSeq 0) w
        (optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB (ySeq 0) T₁) =
        72 := by
  intro w ySeq rSeq θSeq T₀ T₁
  have hθ₀_val : IsValidPhaseShift (fun _ : Fin 2 => Real.pi) := by
    rw [isValidPhaseShift_iff]
    intro _
    exact ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hθ₁_val : IsValidPhaseShift (0 : Fin 2 → ℝ) := isValidPhaseShift_zero
  have hy_bin : IsBinaryVec (1 : Fin 2 → ℝ) := isBinaryVec_one
  have hy_pos : 0 < ∑ n : Fin 2, (1 : Fin 2 → ℝ) n := by
    rw [Fin.sum_univ_two]; norm_num
  have hP1_0_at_0 :
      IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 10
        (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) (fun _ => Real.pi) :=
    isP1Feasible_all_beams_zero_zones (by norm_num) losBenchmarkHR losBenchmarkG losBenchmarkHD
      losBenchmarkB 1 10 hθ₀_val
  have hP1_0_at_1 :
      IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 10
        (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) :=
    isP1Feasible_all_beams_zero_zones (by norm_num) losBenchmarkHR losBenchmarkG losBenchmarkHD
      losBenchmarkB 1 10 hθ₁_val
  have hP1_1_at_1 :
      IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 10
        (1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) := by
    rw [isP1Feasible_iff]
    refine ⟨fun q => ?_, hθ₁_val, isBinaryVec_one, hy_bin, hy_pos⟩
    rw [isZoneActivated_iff, losBenchmark_zoneSNR_eq]
    norm_num
  have hOpt_1_at_1 :
      ∀ (y' : Fin 2 → ℝ) (r' : Fin 2 → ℝ),
        IsP1Feasible losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 10
          y' r' (0 : Fin 2 → ℝ) →
          p1Objective w r' ≤ p1Objective w (1 : Fin 2 → ℝ) := by
    intro y' r' hfeas'
    have hr' : IsBinaryVec r' := ((isP1Feasible_iff ..).mp hfeas').2.2.1
    calc
      p1Objective w r' ≤ ∑ q : Fin 2, w q :=
        p1Objective_le_sum_of_isBinaryVec (fun _ => by norm_num [w]) hr'
      _ = p1Objective w (1 : Fin 2 → ℝ) := by simp [p1Objective_def]
  have hSeq :
      IsAlternatingOptSeq losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB 1 10 w
        ySeq rSeq θSeq := by
    rw [isAlternatingOptSeq_iff]
    intro k
    rw [isAlternatingOptStep_iff]
    cases k with
    | zero =>
      simp only [ySeq, rSeq, θSeq, ↓reduceIte]
      exact ⟨hP1_0_at_0, hP1_0_at_1, hP1_1_at_1, hOpt_1_at_1⟩
    | succ k' =>
      simp only [ySeq, rSeq, θSeq, Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨hP1_1_at_1, hP1_1_at_1, hP1_1_at_1, hOpt_1_at_1⟩
  have hObj0 : altObjective w (p2StackedVec (ySeq 0) (rSeq 0)) (θSeq 0) = 0 := by
    simp [altObjective_p2StackedVec, p1Objective_def, rSeq]
  have hObj1 : altObjective w (p2StackedVec (ySeq 1) (rSeq 1)) (θSeq 1) = 2 := by
    rw [altObjective_p2StackedVec, p1Objective_def, Fin.sum_univ_two]
    norm_num [w, rSeq]
  have hRes0 :
      p4Objective (rSeq 0) w
        (optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB (ySeq 0) T₀) =
        8 := by
    rw [p4Objective_def, Fin.sum_univ_two]
    have hγ : ∀ q : Fin 2,
        optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB (ySeq 0) T₀ q =
          4 := by
      intro q
      rw [optimalResidualSNR_def, Fin.sum_univ_two]
      simp only [ySeq, Pi.one_apply, one_mul, T₀, θSeq, ↓reduceIte,
        ← channelBeamResponse_norm_sq_eq_re_trace_matrixZ,
        losBenchmark_norm_sq_channelBeamResponse_pi]
      norm_num
    simp [rSeq, w, hγ]
    norm_num
  have hRes1 :
      p4Objective (rSeq 0) w
        (optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB (ySeq 0) T₁) =
        72 := by
    rw [p4Objective_def, Fin.sum_univ_two]
    have hγ : ∀ q : Fin 2,
        optimalResidualSNR losBenchmarkHR losBenchmarkG losBenchmarkHD losBenchmarkB (ySeq 0) T₁ q =
          36 := by
      intro q
      rw [optimalResidualSNR_def, Fin.sum_univ_two]
      simp only [ySeq, Pi.one_apply, one_mul, T₁, θSeq, Nat.one_ne_zero, ↓reduceIte,
        ← channelBeamResponse_norm_sq_eq_re_trace_matrixZ,
        losBenchmark_norm_sq_channelBeamResponse]
      norm_num
    simp [rSeq, w, hγ]
    norm_num
  exact ⟨hSeq, hObj0, hObj1, hRes0, hRes1⟩

end Papers.arxiv_2301_09096

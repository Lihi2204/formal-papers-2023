module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Yunfei Peng, Xianxin Song,
   Yuan Fang, Ling Qiu, Liang Liu, Derrick Wing Kwan Ng, Jie Xu, "Fundamental CRB-Rate Tradeoff
   in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing",
   arXiv:2307.11337 (v1), https://arxiv.org/abs/2307.11337. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11337.SystemModel

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.Optimization.Conic.HermitianSemidefinite
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Instances.Matrix

/-!
# Joint Information and Sensing Beamforming Design and SCA Convergence

This module formalizes Section V (`arXiv:2307.11337v1`, `MulticastISACDraftarxiv.tex`) of Ren et
al., *Fundamental CRB-Rate Tradeoff in Multi-Antenna ISAC Systems with Information Multicasting and
Multi-Target Sensing*. It models joint transmit beamforming with a single communication beam and
dedicated sensing covariance (`S_x = S_sen + w w^H`) under sensing interference cancellation, the
problem formulations `(P3)`, `(P4)`, `(P3.1)`, and `(P3.2)` via Schur complement LMIs, the
successive convex approximation (SCA) subproblems `(P3.3-i)` with minimizer attainment, monotonic
CRB descent, and unconditional sequence convergence, statement-discrepancy counterexamples for the
two typographical issues in `(P3.3-i)`, and concrete intended-domain `Fin 2` non-vacuity witnesses
covering both Scenarios I and II.

## Main declarations

- `Papers.arxiv_2307_11337.jointCov`, `Papers.arxiv_2307_11337.jointPowerBudget`,
  `Papers.arxiv_2307_11337.beamformingSNR`, `Papers.arxiv_2307_11337.beamformingRate`:
  joint covariance, total power budget, per-user SNR, and achievable multicast rate under sensing
  interference cancellation.
- `Papers.arxiv_2307_11337.p3Feasible`, `Papers.arxiv_2307_11337.p4Feasible`,
  `Papers.arxiv_2307_11337.p31Feasible`, `Papers.arxiv_2307_11337.p32Feasible`:
  feasible sets for `(P3)`, `(P4)`, `(P3.1)`, and `(P3.2)`.
- `Papers.arxiv_2307_11337.jointCovLMI`,
  `Papers.arxiv_2307_11337.jointCovLMI_posSemidef_iff`,
  `Papers.arxiv_2307_11337.isMinOn_p3_iff_isMinOn_p31`,
  `Papers.arxiv_2307_11337.isMinOn_p31_iff_isMinOn_p32`:
  Schur complement LMI characterization and optimization equivalences `(P3) ↔ (P3.1) ↔ (P3.2)`.
- `Papers.arxiv_2307_11337.scaTaylorLB`, `Papers.arxiv_2307_11337.scaTaylorLB_le_chanQuad`,
  `Papers.arxiv_2307_11337.p33Feasible`, `Papers.arxiv_2307_11337.convex_p33Feasible`,
  `Papers.arxiv_2307_11337.exists_minimizer_p33Feasible`,
  `Papers.arxiv_2307_11337.sca_antitone`, `Papers.arxiv_2307_11337.sca_tendsto`,
  `Papers.arxiv_2307_11337.exists_sca_seq_tendsto`:
  convex SCA lower-bound linearization, subproblem convexity and minimizer attainment, monotonic
  CRB descent, lower bound via isotropic transmission, and unconditional sequence convergence.
- `Papers.arxiv_2307_11337.p33Feasible_not_bddAbove_invTraceC`,
  `Papers.arxiv_2307_11337.scaTaylorLBMissingTwo_self`,
  `Papers.arxiv_2307_11337.jointBeamforming_nonvacuity_witness_fin_two`:
  counterexamples for the maximization typo and dropped factor of `2` in `(P3.3-i)` and concrete
  intended-domain `Fin 2` non-vacuity witness.

## Source correspondence

- `MulticastISACDraftarxiv.tex` (`arXiv:2307.11337v1`):
  - Section V-A, Eqs. `(35)`–`(44)` (`(P3)` is `(41)`–`(42)`, `(P4)` is `(43)`–`(44)`):
    `jointCov`, `jointPowerBudget`, `jointCov_trace_re`, `beamformingSNR`, `beamformingUserRate`,
    `beamformingRate`, `p3Feasible`, `p4Feasible`.
  - Section V-B, `(P3.1)` Eqs. `(45a)`–`(45c)` (`\label{eq:SINR constraintCancel}`–
    `\label{eq:23-2}`) and `(P3.2)` Eq. `(46a)` (`\label{eq:23-2-1}`): `p31Feasible`,
    `jointCovLMI`, `jointCovLMI_posSemidef_iff`, `p32Feasible`, `isMinOn_p3_iff_isMinOn_p31`,
    `isMinOn_p31_iff_isMinOn_p32`.
  - Section V-B & V-C, Eqs. `(47)`–`(48)` (`\label{eq:first order expansion-1}`) and `(P3.3-i)`:
    `scaTaylorLB`, `scaTaylorLB_le_chanQuad`, `p33Feasible`, `convex_p33Feasible`,
    `exists_minimizer_p33Feasible`, `p33Feasible_subset_p32Feasible`,
    `mem_p33Feasible_next_of_mem_p33Feasible`, `sca_antitone`, `sca_tendsto`,
    `exists_sca_seq_tendsto`.

## Formalization notes

- Section V-B, `MulticastISACDraftarxiv.tex` L1396 (`arXiv:2307.11337v1`): the inline text omits
  the factor of `2` in `Re(wᴴ h_k h_kᴴ w^{(i)}) - w^{(i)H} h_k h_kᴴ w^{(i)}` (immediately after
  correctly stating factor `2` in Eq. `(47)` at L1393 and in Eq. `(48)` at L1400). At
  `w = w^{(i)}`, the expression without factor `2` vanishes (`scaTaylorLBMissingTwo_self`).
- Section V-B, `MulticastISACDraftarxiv.tex` L1405 (`arXiv:2307.11337v1`): subproblem `(P3.3-i)`
  is written with `\max_{w, S_x} tr(S_x⁻¹)` rather than `\min_{w, S_x} tr(S_x⁻¹)`. Because
  `tr(S_x⁻¹)` is unbounded above on the feasible set of `(P3.3-i)` whenever `N_t ≥ 2`
  (`p33Feasible_not_bddAbove_invTraceC`), the subproblem must minimize `tr(S_x⁻¹)`, matching the
  CRB minimization objective of `(P3)`–`(P3.2)` and the monotonic descent proved in Section V-C.
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2307_11337

/-! ### Section V-A: Joint Transmit Beamforming Model -/

section JointBeamformingModel

/-- Joint transmit covariance `S_x = S_sen + w w^H` formed from dedicated sensing covariance
`S_sen` and rank-one information beam `w`. -/
def jointCov {Nt : Type*} (S_sen : Matrix Nt Nt ℂ) (w : Nt → ℂ) : Matrix Nt Nt ℂ :=
  S_sen + Matrix.vecMulVec w (star w)

/-- Definitional expansion of `jointCov`. -/
lemma jointCov_def {Nt : Type*} (S_sen : Matrix Nt Nt ℂ) (w : Nt → ℂ) :
    jointCov S_sen w = S_sen + Matrix.vecMulVec w (star w) := by rfl

/-- Total transmit power `Re(tr(S_sen)) + Re(w^H w)` of a joint beamforming design. -/
def jointPowerBudget {Nt : Type*} [Fintype Nt] (S_sen : Matrix Nt Nt ℂ) (w : Nt → ℂ) : ℝ :=
  S_sen.trace.re + (star w ⬝ᵥ w).re

/-- Definitional expansion of `jointPowerBudget`. -/
lemma jointPowerBudget_def {Nt : Type*} [Fintype Nt] (S_sen : Matrix Nt Nt ℂ) (w : Nt → ℂ) :
    jointPowerBudget S_sen w = S_sen.trace.re + (star w ⬝ᵥ w).re := by rfl

private theorem isHermitian_vecMulVec_star {Nt : Type*} (w : Nt → ℂ) :
    (Matrix.vecMulVec w (star w)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private theorem posSemidef_vecMulVec_star {Nt : Type*} [Finite Nt] (w : Nt → ℂ) :
    (Matrix.vecMulVec w (star w)).PosSemidef := by
  have := Fintype.ofFinite Nt
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_star w) fun x ↦ ?_
  have hprod : star x ⬝ᵥ Matrix.vecMulVec w (star w) *ᵥ x =
      (star w ⬝ᵥ x) * star (star w ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

private theorem trace_re_vecMulVec_star {Nt : Type*} [Fintype Nt] (w : Nt → ℂ) :
    (Matrix.vecMulVec w (star w)).trace.re = (star w ⬝ᵥ w).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Total transmit power identity `Re(tr(S_sen + w w^H)) = Re(tr(S_sen)) + Re(w^H w)`. -/
theorem jointCov_trace_re {Nt : Type*} [Fintype Nt] (S_sen : Matrix Nt Nt ℂ) (w : Nt → ℂ) :
    (jointCov S_sen w).trace.re = jointPowerBudget S_sen w := by
  rw [jointCov_def, jointPowerBudget_def, Matrix.trace_add, Complex.add_re,
    trace_re_vecMulVec_star]

/-- If `S_sen` is positive semidefinite, then `jointCov S_sen w` is positive semidefinite. -/
theorem jointCov_posSemidef {Nt : Type*} [Finite Nt] {S_sen : Matrix Nt Nt ℂ}
    (hS : S_sen.PosSemidef) (w : Nt → ℂ) :
    (jointCov S_sen w).PosSemidef :=
  hS.add (posSemidef_vecMulVec_star w)

section WithFintype

variable {Nt K : Type*} [Fintype Nt]

/-- Quadratic channel gain `h_k^H (w w^H) h_k` equals `‖h_k^H w‖^2`. -/
theorem chanQuad_vecMulVec_star_eq (h : K → Nt → ℂ) (w : Nt → ℂ) (k : K) :
    chanQuad h (Matrix.vecMulVec w (star w)) k = ‖star (h k) ⬝ᵥ w‖ ^ 2 := by
  rw [chanQuad_def]
  have hprod : star (h k) ⬝ᵥ Matrix.vecMulVec w (star w) *ᵥ h k =
      (star (h k) ⬝ᵥ w) * star (star (h k) ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Symmetry `h_k^H (w w^H) h_k = w^H (h_k h_k^H) w`. -/
theorem chanQuad_vecMulVec_star_eq_dual (h : K → Nt → ℂ) (w : Nt → ℂ) (k : K) :
    chanQuad h (Matrix.vecMulVec w (star w)) k =
      (star w ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w).re := by
  rw [chanQuad_vecMulVec_star_eq]
  have hprod : star w ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w =
      (star (h k) ⬝ᵥ w) * star (star (h k) ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Received SNR `γ̂_k(w) = h_k^H (w w^H) h_k / σ²` at communication user `k` after sensing
interference cancellation. -/
def beamformingSNR (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) : ℝ :=
  chanQuad h (Matrix.vecMulVec w (star w)) k / σSq

/-- Definitional expansion of `beamformingSNR`. -/
lemma beamformingSNR_def (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) :
    beamformingSNR h σSq w k = chanQuad h (Matrix.vecMulVec w (star w)) k / σSq := by rfl

/-- `beamformingSNR` equals `‖h_k^H w‖^2 / σ²`. -/
theorem beamformingSNR_eq_norm_sq (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) :
    beamformingSNR h σSq w k = ‖star (h k) ⬝ᵥ w‖ ^ 2 / σSq := by
  rw [beamformingSNR_def, chanQuad_vecMulVec_star_eq]

/-- `beamformingSNR` matches `multicastSNR` evaluated at rank-one covariance `w w^H`. -/
theorem beamformingSNR_eq_multicastSNR (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) :
    beamformingSNR h σSq w k = multicastSNR h σSq (Matrix.vecMulVec w (star w)) k := by
  rw [beamformingSNR_def, multicastSNR_def]

@[simp]
theorem beamformingSNR_nonneg (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (w : Nt → ℂ) (k : K) :
    0 ≤ beamformingSNR h σSq w k :=
  div_nonneg (chanQuad_nonneg h (posSemidef_vecMulVec_star w) k) hσ.le

/-- Per-user achievable rate `log₂(1 + γ̂_k(w))` under joint beamforming with sensing interference
cancellation. -/
def beamformingUserRate (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) : ℝ :=
  Real.logb 2 (1 + beamformingSNR h σSq w k)

/-- Definitional expansion of `beamformingUserRate`. -/
lemma beamformingUserRate_def (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) :
    beamformingUserRate h σSq w k = Real.logb 2 (1 + beamformingSNR h σSq w k) := by rfl

/-- `beamformingUserRate` matches `userRate` at covariance `w w^H`. -/
theorem beamformingUserRate_eq_userRate (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) (k : K) :
    beamformingUserRate h σSq w k = userRate h σSq (Matrix.vecMulVec w (star w)) k := by
  rw [beamformingUserRate_def, userRate_def, beamformingSNR_eq_multicastSNR]

/-- Achievable multicast rate `R̂(w) = min_{k ∈ K} log₂(1 + γ̂_k(w))` under joint beamforming with
sensing interference cancellation. -/
def beamformingRate (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) : ℝ :=
  sInf (Set.range (beamformingUserRate h σSq w))

/-- Definitional expansion of `beamformingRate`. -/
lemma beamformingRate_def (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) :
    beamformingRate h σSq w = sInf (Set.range (beamformingUserRate h σSq w)) := by rfl

/-- `beamformingRate` matches `multicastRate` at rank-one covariance `w w^H`. -/
theorem beamformingRate_eq_multicastRate (h : K → Nt → ℂ) (σSq : ℝ) (w : Nt → ℂ) :
    beamformingRate h σSq w = multicastRate h σSq (Matrix.vecMulVec w (star w)) := by
  rw [beamformingRate_def, multicastRate_def]
  congr 1
  ext r
  simp only [Set.mem_range, beamformingUserRate_eq_userRate]

/-- `R̄ ≤ beamformingRate h σSq w` holds iff every user achieves rate at least `R̄`. -/
theorem le_beamformingRate_iff [Finite K] [Nonempty K] (h : K → Nt → ℂ) (σSq : ℝ)
    (w : Nt → ℂ) (Rbar : ℝ) :
    Rbar ≤ beamformingRate h σSq w ↔ ∀ k : K, Rbar ≤ beamformingUserRate h σSq w k := by
  rw [beamformingRate_eq_multicastRate, le_multicastRate_iff]
  exact forall_congr' fun k ↦ by rw [beamformingUserRate_eq_userRate]

/-- Equivalent SNR threshold characterization of the multicast rate constraint under joint
beamforming: `R̄ ≤ R̂(w)` iff `∀ k, σ² (2^{R̄} - 1) ≤ h_k^H (w w^H) h_k`. -/
theorem beamformingRate_ge_iff [Finite K] [Nonempty K] (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (w : Nt → ℂ) (Rbar : ℝ) :
    Rbar ≤ beamformingRate h σSq w ↔
      ∀ k : K, rateToSNRThreshold σSq Rbar ≤ chanQuad h (Matrix.vecMulVec w (star w)) k := by
  rw [beamformingRate_eq_multicastRate]
  exact multicastRate_ge_iff h hσ (posSemidef_vecMulVec_star w) Rbar

end WithFintype

end JointBeamformingModel

/-! ### Section V-A & V-B: Formulations `(P3)`, `(P4)`, `(P3.1)`, and `(P3.2)` -/

section JointBeamformingProblems

/-- Change-of-variables bijection `(w, S_sen) ↦ (w, S_sen + w w^H)` between dedicated-sensing
and total-covariance joint beamforming variables. -/
def jointCovEquiv {Nt : Type*} :
    ((Nt → ℂ) × Matrix Nt Nt ℂ) ≃ ((Nt → ℂ) × Matrix Nt Nt ℂ) where
  toFun p := (p.1, jointCov p.2 p.1)
  invFun p := (p.1, p.2 - Matrix.vecMulVec p.1 (star p.1))
  left_inv p := by
    ext <;> simp [jointCov_def]
  right_inv p := by
    ext <;> simp [jointCov_def]

@[simp, grind =]
theorem jointCovEquiv_apply {Nt : Type*} (p : (Nt → ℂ) × Matrix Nt Nt ℂ) :
    jointCovEquiv p = (p.1, jointCov p.2 p.1) := by rfl

@[simp, grind =]
theorem jointCovEquiv_symm_apply {Nt : Type*} (p : (Nt → ℂ) × Matrix Nt Nt ℂ) :
    jointCovEquiv.symm p = (p.1, p.2 - Matrix.vecMulVec p.1 (star p.1)) := by rfl

section

variable {Nt K : Type*} [Fintype Nt]

/-- Feasible set of joint information and sensing beamforming for Scenario I: pairs
`(w, S_sen)` with `S_sen ⪰ 0`, `S_sen + w w^H ≻ 0`, `Re(tr(S_sen + w w^H)) ≤ P`, and
`R̄ ≤ R̂(w)`. -/
def p3Feasible (h : K → Nt → ℂ) (σSq P Rbar : ℝ) :
    Set ((Nt → ℂ) × Matrix Nt Nt ℂ) :=
  {p | p.2.PosSemidef ∧ (jointCov p.2 p.1).PosDef ∧
    (jointCov p.2 p.1).trace.re ≤ P ∧ Rbar ≤ beamformingRate h σSq p.1}

/-- Definitional expansion of `p3Feasible`. -/
lemma p3Feasible_def (h : K → Nt → ℂ) (σSq P Rbar : ℝ) :
    p3Feasible h σSq P Rbar =
      {p : (Nt → ℂ) × Matrix Nt Nt ℂ | p.2.PosSemidef ∧ (jointCov p.2 p.1).PosDef ∧
        (jointCov p.2 p.1).trace.re ≤ P ∧ Rbar ≤ beamformingRate h σSq p.1} := by rfl

@[simp, grind =]
theorem mem_p3Feasible_iff {h : K → Nt → ℂ} {σSq P Rbar : ℝ}
    {p : (Nt → ℂ) × Matrix Nt Nt ℂ} :
    p ∈ p3Feasible h σSq P Rbar ↔
      p.2.PosSemidef ∧ (jointCov p.2 p.1).PosDef ∧
        (jointCov p.2 p.1).trace.re ≤ P ∧ Rbar ≤ beamformingRate h σSq p.1 := by rfl

/-- Feasible set of joint information and sensing beamforming for Scenario II: pairs
`(w, S_sen)` with `S_sen ⪰ 0`, `F_ξ(S_sen + w w^H) ≻ 0`, `Re(tr(S_sen + w w^H)) ≤ P`, and
`R̄ ≤ R̂(w)`. -/
def p4Feasible {M Nr : Type*} [Fintype M] [DecidableEq M] [Fintype Nr]
    (h : K → Nt → ℂ) (σSq P Rbar σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    Set ((Nt → ℂ) × Matrix Nt Nt ℂ) :=
  {p | p.2.PosSemidef ∧
    (scenarioIIFIM σrSq L Ar dAr At dAt β (jointCov p.2 p.1)).PosDef ∧
    (jointCov p.2 p.1).trace.re ≤ P ∧ Rbar ≤ beamformingRate h σSq p.1}

/-- Definitional expansion of `p4Feasible`. -/
lemma p4Feasible_def {M Nr : Type*} [Fintype M] [DecidableEq M] [Fintype Nr]
    (h : K → Nt → ℂ) (σSq P Rbar σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    p4Feasible h σSq P Rbar σrSq L Ar dAr At dAt β =
      {p : (Nt → ℂ) × Matrix Nt Nt ℂ | p.2.PosSemidef ∧
        (scenarioIIFIM σrSq L Ar dAr At dAt β (jointCov p.2 p.1)).PosDef ∧
        (jointCov p.2 p.1).trace.re ≤ P ∧ Rbar ≤ beamformingRate h σSq p.1} := by rfl

@[simp, grind =]
theorem mem_p4Feasible_iff {M Nr : Type*} [Fintype M] [DecidableEq M] [Fintype Nr]
    {h : K → Nt → ℂ} {σSq P Rbar σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    {p : (Nt → ℂ) × Matrix Nt Nt ℂ} :
    p ∈ p4Feasible h σSq P Rbar σrSq L Ar dAr At dAt β ↔
      p.2.PosSemidef ∧
        (scenarioIIFIM σrSq L Ar dAr At dAt β (jointCov p.2 p.1)).PosDef ∧
        (jointCov p.2 p.1).trace.re ≤ P ∧ Rbar ≤ beamformingRate h σSq p.1 := by rfl

/-- Covariance-eliminated joint beamforming feasible set: pairs `(w, S_x)` with `S_x ≻ 0`,
`Re(tr(S_x)) ≤ P`, `S_x - w w^H ⪰ 0`, and `∀ k, h_k^H (w w^H) h_k ≥ Γ`. -/
def p31Feasible (h : K → Nt → ℂ) (P Γ : ℝ) :
    Set ((Nt → ℂ) × Matrix Nt Nt ℂ) :=
  {p | p.2.PosDef ∧ p.2.trace.re ≤ P ∧
    (p.2 - Matrix.vecMulVec p.1 (star p.1)).PosSemidef ∧
    ∀ k : K, Γ ≤ chanQuad h (Matrix.vecMulVec p.1 (star p.1)) k}

/-- Definitional expansion of `p31Feasible`. -/
lemma p31Feasible_def (h : K → Nt → ℂ) (P Γ : ℝ) :
    p31Feasible h P Γ =
      {p : (Nt → ℂ) × Matrix Nt Nt ℂ | p.2.PosDef ∧ p.2.trace.re ≤ P ∧
        (p.2 - Matrix.vecMulVec p.1 (star p.1)).PosSemidef ∧
        ∀ k : K, Γ ≤ chanQuad h (Matrix.vecMulVec p.1 (star p.1)) k} := by rfl

@[simp, grind =]
theorem mem_p31Feasible_iff {h : K → Nt → ℂ} {P Γ : ℝ}
    {p : (Nt → ℂ) × Matrix Nt Nt ℂ} :
    p ∈ p31Feasible h P Γ ↔
      p.2.PosDef ∧ p.2.trace.re ≤ P ∧
        (p.2 - Matrix.vecMulVec p.1 (star p.1)).PosSemidef ∧
        ∀ k : K, Γ ≤ chanQuad h (Matrix.vecMulVec p.1 (star p.1)) k := by rfl

/-- Feasibility equivalence between `p3Feasible` and `p31Feasible` under `jointCovEquiv`. -/
theorem jointCovEquiv_mem_p31Feasible_iff [Finite K] [Nonempty K]
    (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (P Rbar : ℝ)
    (p : (Nt → ℂ) × Matrix Nt Nt ℂ) :
    jointCovEquiv p ∈ p31Feasible h P (rateToSNRThreshold σSq Rbar) ↔
      p ∈ p3Feasible h σSq P Rbar := by
  simp only [mem_p31Feasible_iff, mem_p3Feasible_iff, jointCovEquiv_apply, jointCov_def,
    add_sub_cancel_right, beamformingRate_ge_iff h hσ]
  tauto

/-- Inverse-direction feasibility equivalence between `p31Feasible` and `p3Feasible` under
`jointCovEquiv.symm`. -/
theorem mem_p31Feasible_iff_symm_mem_p3Feasible [Finite K] [Nonempty K]
    (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (P Rbar : ℝ)
    (p : (Nt → ℂ) × Matrix Nt Nt ℂ) :
    p ∈ p31Feasible h P (rateToSNRThreshold σSq Rbar) ↔
      jointCovEquiv.symm p ∈ p3Feasible h σSq P Rbar := by
  have h1 := jointCovEquiv_mem_p31Feasible_iff h hσ P Rbar (jointCovEquiv.symm p)
  rwa [Equiv.apply_symm_apply] at h1

/-- Global optimality equivalence between `scenarioICRB` on `p3Feasible` and `invTraceC` on
`p31Feasible` when `0 < N_r σ_r² / L` and `0 < σSq`. -/
theorem isMinOn_p3_iff_isMinOn_p31 [DecidableEq Nt] [Finite K] [Nonempty K]
    (h : K → Nt → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (P Rbar : ℝ) (Nr : ℕ) (σrSq : ℝ) (L : ℕ)
    (hcoeff : 0 < (Nr : ℝ) * σrSq / (L : ℝ)) (p : (Nt → ℂ) × Matrix Nt Nt ℂ) :
    IsMinOn (fun q ↦ scenarioICRB Nr σrSq L (jointCov q.2 q.1)) (p3Feasible h σSq P Rbar) p ↔
      IsMinOn (fun q ↦ invTraceC q.2)
        (p31Feasible h P (rateToSNRThreshold σSq Rbar)) (jointCovEquiv p) := by
  constructor
  · intro hmin q hq
    have hq' : jointCovEquiv.symm q ∈ p3Feasible h σSq P Rbar :=
      (mem_p31Feasible_iff_symm_mem_p3Feasible h hσ P Rbar q).mp hq
    have hle : scenarioICRB Nr σrSq L (jointCov p.2 p.1) ≤
        scenarioICRB Nr σrSq L (jointCov (jointCovEquiv.symm q).2 (jointCovEquiv.symm q).1) :=
      hmin hq'
    have hcov : jointCov (jointCovEquiv.symm q).2 (jointCovEquiv.symm q).1 = q.2 := by
      simp [jointCov_def]
    rw [hcov, scenarioICRB_def, scenarioICRB_def] at hle
    exact (mul_le_mul_iff_right₀ hcoeff).mp hle
  · intro hmin q hq
    have hq' := (jointCovEquiv_mem_p31Feasible_iff h hσ P Rbar q).mpr hq
    have hle : invTraceC (jointCovEquiv p).2 ≤ invTraceC (jointCovEquiv q).2 := hmin hq'
    change scenarioICRB Nr σrSq L (jointCov p.2 p.1) ≤
      scenarioICRB Nr σrSq L (jointCov q.2 q.1)
    rw [scenarioICRB_def, scenarioICRB_def]
    exact mul_le_mul_of_nonneg_left hle hcoeff.le

end

/-- Schur-complement LMI matrix `[[S_x, w], [w^H, 1]]` over `Nt ⊕ Unit`. -/
def jointCovLMI {Nt : Type*} (Sx : Matrix Nt Nt ℂ) (w : Nt → ℂ) :
    Matrix (Nt ⊕ Unit) (Nt ⊕ Unit) ℂ :=
  Matrix.fromBlocks Sx (Matrix.replicateCol Unit w) (Matrix.replicateCol Unit w)ᴴ 1

/-- Definitional expansion of `jointCovLMI`. -/
lemma jointCovLMI_def {Nt : Type*} (Sx : Matrix Nt Nt ℂ) (w : Nt → ℂ) :
    jointCovLMI Sx w =
      Matrix.fromBlocks Sx (Matrix.replicateCol Unit w) (Matrix.replicateCol Unit w)ᴴ 1 := by
  rfl

private lemma replicateCol_mul_conjTranspose {Nt : Type*} (w : Nt → ℂ) :
    Matrix.replicateCol Unit w * (Matrix.replicateCol Unit w)ᴴ = Matrix.vecMulVec w (star w) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.vecMulVec_apply]

/-- Schur-complement equivalence: `[[S_x, w], [w^H, 1]] ⪰ 0 ↔ S_x - w w^H ⪰ 0`. -/
theorem jointCovLMI_posSemidef_iff {Nt : Type*} [Finite Nt] (Sx : Matrix Nt Nt ℂ) (w : Nt → ℂ) :
    (jointCovLMI Sx w).PosSemidef ↔ (Sx - Matrix.vecMulVec w (star w)).PosSemidef := by
  rw [jointCovLMI_def]
  let _ : Invertible (1 : Matrix Unit Unit ℂ) := invertibleOne
  have hone : (1 : Matrix Unit Unit ℂ).PosDef := Matrix.PosDef.one
  rw [hone.fromBlocks₂₂ Sx (Matrix.replicateCol Unit w)]
  simp only [inv_one, Matrix.mul_one, replicateCol_mul_conjTranspose]

/-- Schur-complement LMI feasible set: pairs `(w, S_x)` with `S_x ≻ 0`, `Re(tr(S_x)) ≤ P`,
`[[S_x, w], [w^H, 1]] ⪰ 0`, and `∀ k, h_k^H (w w^H) h_k ≥ Γ`. -/
def p32Feasible {Nt K : Type*} [Fintype Nt] (h : K → Nt → ℂ) (P Γ : ℝ) :
    Set ((Nt → ℂ) × Matrix Nt Nt ℂ) :=
  {p | p.2.PosDef ∧ p.2.trace.re ≤ P ∧ (jointCovLMI p.2 p.1).PosSemidef ∧
    ∀ k : K, Γ ≤ chanQuad h (Matrix.vecMulVec p.1 (star p.1)) k}

/-- Definitional expansion of `p32Feasible`. -/
lemma p32Feasible_def {Nt K : Type*} [Fintype Nt] (h : K → Nt → ℂ) (P Γ : ℝ) :
    p32Feasible h P Γ =
      {p : (Nt → ℂ) × Matrix Nt Nt ℂ | p.2.PosDef ∧ p.2.trace.re ≤ P ∧
        (jointCovLMI p.2 p.1).PosSemidef ∧
        ∀ k : K, Γ ≤ chanQuad h (Matrix.vecMulVec p.1 (star p.1)) k} := by rfl

@[simp, grind =]
theorem mem_p32Feasible_iff {Nt K : Type*} [Fintype Nt]
    {h : K → Nt → ℂ} {P Γ : ℝ} {p : (Nt → ℂ) × Matrix Nt Nt ℂ} :
    p ∈ p32Feasible h P Γ ↔
      p.2.PosDef ∧ p.2.trace.re ≤ P ∧ (jointCovLMI p.2 p.1).PosSemidef ∧
        ∀ k : K, Γ ≤ chanQuad h (Matrix.vecMulVec p.1 (star p.1)) k := by rfl

/-- Exact equality between `p31Feasible` and `p32Feasible`. -/
theorem p31Feasible_eq_p32Feasible {Nt K : Type*} [Fintype Nt]
    (h : K → Nt → ℂ) (P Γ : ℝ) :
    p31Feasible h P Γ = p32Feasible h P Γ := by
  ext p
  simp only [mem_p31Feasible_iff, mem_p32Feasible_iff, jointCovLMI_posSemidef_iff]

/-- Global optimality equivalence between `p31Feasible` and `p32Feasible`. -/
theorem isMinOn_p31_iff_isMinOn_p32 {Nt K : Type*} [Fintype Nt] [DecidableEq Nt]
    (h : K → Nt → ℂ) (P Γ : ℝ) (p : (Nt → ℂ) × Matrix Nt Nt ℂ) :
    IsMinOn (fun q ↦ invTraceC q.2) (p31Feasible h P Γ) p ↔
      IsMinOn (fun q ↦ invTraceC q.2) (p32Feasible h P Γ) p := by
  rw [p31Feasible_eq_p32Feasible]

/-- Affine linearity of `jointCovLMI` on convex combinations (`a + b = 1`). -/
theorem jointCovLMI_affine {Nt : Type*} (S₁ S₂ : Matrix Nt Nt ℂ) (w₁ w₂ : Nt → ℂ)
    {a b : ℝ} (hab : a + b = 1) :
    jointCovLMI (a • S₁ + b • S₂) (a • w₁ + b • w₂) =
      a • jointCovLMI S₁ w₁ + b • jointCovLMI S₂ w₂ := by
  ext (i | _) (j | _) <;> simp [jointCovLMI_def, Complex.real_smul]
  · have hc : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
    simp [hc]

/-- Convexity of the LMI constraint `{ (w, S_x) | [[S_x, w], [w^H, 1]] ⪰ 0 }`. -/
theorem convex_jointCovLMI_set {Nt : Type*} :
    Convex ℝ {p : (Nt → ℂ) × Matrix Nt Nt ℂ | (jointCovLMI p.2 p.1).PosSemidef} := by
  rintro ⟨w₁, S₁⟩ h₁ ⟨w₂, S₂⟩ h₂ a b ha hb hab
  change (jointCovLMI (a • S₁ + b • S₂) (a • w₁ + b • w₂)).PosSemidef
  rw [jointCovLMI_affine S₁ S₂ w₁ w₂ hab]
  exact (h₁.smul ha).add (h₂.smul hb)

end JointBeamformingProblems

/-! ### Section V-B & V-C: SCA Linearization, Subproblem `(P3.3-i)`, and Convergence -/

section SCAConvergence

variable {Nt K : Type*} [Fintype Nt]

/-- First-order Taylor linearization lower bound of `w ↦ h_k^H (w w^H) h_k` around `w₀`:
`2 Re(w^H h_k h_k^H w₀) - w₀^H h_k h_k^H w₀`. -/
def scaTaylorLB (h : K → Nt → ℂ) (w₀ w : Nt → ℂ) (k : K) : ℝ :=
  2 * (star w ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w₀).re -
    (star w₀ ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w₀).re

/-- Definitional expansion of `scaTaylorLB`. -/
lemma scaTaylorLB_def (h : K → Nt → ℂ) (w₀ w : Nt → ℂ) (k : K) :
    scaTaylorLB h w₀ w k =
      2 * (star w ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w₀).re -
        (star w₀ ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w₀).re := by rfl

/-- First-order Taylor lower bound inequality:
`2 Re(w^H h_k h_k^H w₀) - w₀^H h_k h_k^H w₀ ≤ h_k^H (w w^H) h_k`. -/
theorem scaTaylorLB_le_chanQuad (h : K → Nt → ℂ) (w₀ w : Nt → ℂ) (k : K) :
    scaTaylorLB h w₀ w k ≤ chanQuad h (Matrix.vecMulVec w (star w)) k := by
  let Hk := Matrix.vecMulVec (h k) (star (h k))
  have hpsd : Hk.PosSemidef := posSemidef_vecMulVec_star (h k)
  have hnonneg : 0 ≤ (star (w - w₀) ⬝ᵥ Hk *ᵥ (w - w₀)).re := by
    simpa only [RCLike.re_eq_complex_re] using hpsd.re_dotProduct_nonneg (w - w₀)
  have hsymm : (star w₀ ⬝ᵥ Hk *ᵥ w).re = (star w ⬝ᵥ Hk *ᵥ w₀).re := by
    have heq : star w₀ ⬝ᵥ Hk *ᵥ w = star (star w ⬝ᵥ Hk *ᵥ w₀) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Hk, Pi.star_apply, star_sum,
        star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact Complex.conj_re _
  have hexpand : (star (w - w₀) ⬝ᵥ Hk *ᵥ (w - w₀)).re =
      (star w ⬝ᵥ Hk *ᵥ w).re - 2 * (star w ⬝ᵥ Hk *ᵥ w₀).re + (star w₀ ⬝ᵥ Hk *ᵥ w₀).re := by
    simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
    rw [hsymm]
    ring
  rw [scaTaylorLB_def, chanQuad_vecMulVec_star_eq_dual]
  linarith [hnonneg, hexpand]

/-- Exact tangent equality at the expansion point `w = w₀`. -/
@[simp]
theorem scaTaylorLB_self (h : K → Nt → ℂ) (w₀ : Nt → ℂ) (k : K) :
    scaTaylorLB h w₀ w₀ k = chanQuad h (Matrix.vecMulVec w₀ (star w₀)) k := by
  rw [scaTaylorLB_def, chanQuad_vecMulVec_star_eq_dual]
  ring

/-- `scaTaylorLB` is affine in `w` for convex combinations `a + b = 1`. -/
theorem scaTaylorLB_affine (h : K → Nt → ℂ) (w₀ w₁ w₂ : Nt → ℂ)
    {a b : ℝ} (hab : a + b = 1) (k : K) :
    scaTaylorLB h w₀ (a • w₁ + b • w₂) k =
      a * scaTaylorLB h w₀ w₁ k + b * scaTaylorLB h w₀ w₂ k := by
  let Hk := Matrix.vecMulVec (h k) (star (h k))
  have hlin : (star (a • w₁ + b • w₂) ⬝ᵥ Hk *ᵥ w₀).re =
      a * (star w₁ ⬝ᵥ Hk *ᵥ w₀).re + b * (star w₂ ⬝ᵥ Hk *ᵥ w₀).re := by
    simp only [star_add, star_smul, star_trivial, add_dotProduct, smul_dotProduct,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rw [scaTaylorLB_def, scaTaylorLB_def, scaTaylorLB_def]
  change 2 * (star (a • w₁ + b • w₂) ⬝ᵥ Hk *ᵥ w₀).re - (star w₀ ⬝ᵥ Hk *ᵥ w₀).re =
    a * (2 * (star w₁ ⬝ᵥ Hk *ᵥ w₀).re - (star w₀ ⬝ᵥ Hk *ᵥ w₀).re) +
      b * (2 * (star w₂ ⬝ᵥ Hk *ᵥ w₀).re - (star w₀ ⬝ᵥ Hk *ᵥ w₀).re)
  rw [hlin]
  have hconst : (star w₀ ⬝ᵥ Hk *ᵥ w₀).re =
      a * (star w₀ ⬝ᵥ Hk *ᵥ w₀).re + b * (star w₀ ⬝ᵥ Hk *ᵥ w₀).re := by
    linear_combination (star w₀ ⬝ᵥ Hk *ᵥ w₀).re * hab.symm
  linarith [hconst]

/-- Feasible set of the convex successive convex approximation subproblem linearized at `w₀`. -/
def p33Feasible (h : K → Nt → ℂ) (P Γ : ℝ) (w₀ : Nt → ℂ) :
    Set ((Nt → ℂ) × Matrix Nt Nt ℂ) :=
  {p | p.2.PosDef ∧ p.2.trace.re ≤ P ∧ (jointCovLMI p.2 p.1).PosSemidef ∧
    ∀ k : K, Γ ≤ scaTaylorLB h w₀ p.1 k}

/-- Definitional expansion of `p33Feasible`. -/
lemma p33Feasible_def (h : K → Nt → ℂ) (P Γ : ℝ) (w₀ : Nt → ℂ) :
    p33Feasible h P Γ w₀ =
      {p : (Nt → ℂ) × Matrix Nt Nt ℂ | p.2.PosDef ∧ p.2.trace.re ≤ P ∧
        (jointCovLMI p.2 p.1).PosSemidef ∧ ∀ k : K, Γ ≤ scaTaylorLB h w₀ p.1 k} := by rfl

@[simp, grind =]
theorem mem_p33Feasible_iff {h : K → Nt → ℂ} {P Γ : ℝ} {w₀ : Nt → ℂ}
    {p : (Nt → ℂ) × Matrix Nt Nt ℂ} :
    p ∈ p33Feasible h P Γ w₀ ↔
      p.2.PosDef ∧ p.2.trace.re ≤ P ∧ (jointCovLMI p.2 p.1).PosSemidef ∧
        ∀ k : K, Γ ≤ scaTaylorLB h w₀ p.1 k := by rfl

/-- Convexity of the SCA subproblem feasible set `p33Feasible`. -/
theorem convex_p33Feasible (h : K → Nt → ℂ) (P Γ : ℝ) (w₀ : Nt → ℂ) :
    Convex ℝ (p33Feasible h P Γ w₀) := by
  rintro ⟨w₁, S₁⟩ h₁ ⟨w₂, S₂⟩ h₂ a b ha hb hab
  obtain ⟨hpd₁, htr₁, hlmi₁, hsca₁⟩ := mem_p33Feasible_iff.mp h₁
  obtain ⟨hpd₂, htr₂, hlmi₂, hsca₂⟩ := mem_p33Feasible_iff.mp h₂
  dsimp only at hpd₁ htr₁ hlmi₁ hsca₁ hpd₂ htr₂ hlmi₂ hsca₂
  refine mem_p33Feasible_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact TauCeti.convex_setOfPred_posDef hpd₁ hpd₂ ha hb hab
  · change (a • S₁ + b • S₂).trace.re ≤ P
    simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    have hP : P = a * P + b * P := by linear_combination P * hab.symm
    linarith [mul_le_mul_of_nonneg_left htr₁ ha, mul_le_mul_of_nonneg_left htr₂ hb]
  · exact convex_jointCovLMI_set hlmi₁ hlmi₂ ha hb hab
  · intro k
    change Γ ≤ scaTaylorLB h w₀ (a • w₁ + b • w₂) k
    rw [scaTaylorLB_affine h w₀ w₁ w₂ hab k]
    have hΓ : Γ = a * Γ + b * Γ := by linear_combination Γ * hab.symm
    linarith [mul_le_mul_of_nonneg_left (hsca₁ k) ha, mul_le_mul_of_nonneg_left (hsca₂ k) hb]

/-- Convexity of the CRB objective `(w, S_x) ↦ Re(tr(S_x⁻¹))` on `p33Feasible`. -/
theorem convexOn_invTraceC_p33Feasible [DecidableEq Nt] (h : K → Nt → ℂ) (P Γ : ℝ)
    (w₀ : Nt → ℂ) :
    ConvexOn ℝ (p33Feasible h P Γ w₀) (fun p ↦ invTraceC p.2) := by
  refine ⟨convex_p33Feasible h P Γ w₀, ?_⟩
  rintro ⟨w₁, S₁⟩ h₁ ⟨w₂, S₂⟩ h₂ a b ha hb hab
  exact convexOn_invTraceC.2 (mem_p33Feasible_iff.mp h₁).1 (mem_p33Feasible_iff.mp h₂).1 ha hb hab

private lemma invTraceC_eq_sum_eigenvalues [DecidableEq Nt] {B₀ : Matrix Nt Nt ℂ}
    (hB : B₀.PosDef) : invTraceC B₀ = ∑ j : Nt, (hB.isHermitian.eigenvalues j)⁻¹ := by
  let U : unitaryGroup Nt ℂ := hB.isHermitian.eigenvectorUnitary
  have hU : (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1
  have hevd : B₀ = (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : ℂ)) *
      (U : Matrix Nt Nt ℂ)ᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hB.isHermitian.spectral_theorem
  have hdiag : (U : Matrix Nt Nt ℂ)ᴴ * B₀ * (U : Matrix Nt Nt ℂ) =
      Matrix.diagonal fun j ↦ (hB.isHermitian.eigenvalues j : ℂ) := by
    conv_lhs => rw [hevd]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix Nt Nt ℂ)ᴴ (U : Matrix Nt Nt ℂ),
      hU, Matrix.one_mul, Matrix.mul_one]
  rw [← invTraceC_conj_unitary U B₀, hdiag, invTraceC_diagonal hB.eigenvalues_pos]

private lemma posSemidef_sub_smul_one_of_invTraceC_le [DecidableEq Nt] [Nonempty Nt]
    {S : Matrix Nt Nt ℂ} (hS : S.PosDef) {M : ℝ} (hM : invTraceC S ≤ M) :
    0 < M ∧ (S - (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ)).PosSemidef := by
  have hM_pos : 0 < M :=
    (invTraceC_eq_sum_eigenvalues hS ▸ Finset.sum_pos
      (fun i _ ↦ inv_pos.mpr (hS.eigenvalues_pos i)) Finset.univ_nonempty).trans_le hM
  refine ⟨hM_pos, ?_⟩
  let U : unitaryGroup Nt ℂ := hS.isHermitian.eigenvectorUnitary
  let lam := hS.isHermitian.eigenvalues
  have hU2 : (U : Matrix Nt Nt ℂ) * (U : Matrix Nt Nt ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).2
  have hdiagM : Matrix.diagonal (fun _ : Nt ↦ (M⁻¹ : ℂ)) =
      (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hevd : S = (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hS.isHermitian.spectral_theorem
  have hsub_evd : S - (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i - M⁻¹ : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
    conv_lhs => rw [hevd,
      show (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) =
        (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun _ ↦ (M⁻¹ : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ by
        rw [hdiagM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2]]
    change (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ -
        (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun _ ↦ (M⁻¹ : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_inv]
  rw [hsub_evd]
  refine (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U
    (fun i ↦ lam i - M⁻¹)).mpr fun i ↦ ?_
  have hle : (lam i)⁻¹ ≤ M :=
    (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hS.eigenvalues_pos j).le)
      (Finset.mem_univ i)).trans ((invTraceC_eq_sum_eigenvalues hS).symm.trans_le hM)
  exact sub_nonneg.mpr ((inv_le_comm₀ (hS.eigenvalues_pos i) hM_pos).mp hle)

private lemma norm_le_trace_re_of_posDef {X : Matrix.HermFrobenius Nt} (hX : X.toMatrix.PosDef) :
    ‖X‖ ≤ X.toMatrix.trace.re := by
  classical
  let U : unitaryGroup Nt ℂ := hX.isHermitian.eigenvectorUnitary
  let lam := hX.isHermitian.eigenvalues
  have hU : (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1
  have hevd : X.toMatrix = (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hX.isHermitian.spectral_theorem
  have hsq : X.toMatrix * X.toMatrix =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
    conv_lhs => rw [hevd]
    calc ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ) *
          ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ)
        = (U : Matrix Nt Nt ℂ) * (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            ((U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ)) *
            Matrix.diagonal (fun i ↦ (lam i : ℂ))) * (U : Matrix Nt Nt ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [sq]
  have hnorm_sq : ‖X‖ ^ 2 = ∑ i : Nt, lam i ^ 2 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq, hsq, Matrix.trace_mul_cycle,
      hU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have htr : X.toMatrix.trace.re = ∑ i : Nt, lam i := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hX.eigenvalues_pos i).le
  have hsum_mul : ∑ i : Nt, lam i * (∑ j : Nt, lam j) = (∑ i : Nt, lam i) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  have hsq_le : ∑ i : Nt, lam i ^ 2 ≤ (∑ i : Nt, lam i) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)) (hlam_nn i)).trans_eq
      hsum_mul
  have htr_nn : 0 ≤ X.toMatrix.trace.re := htr ▸ Finset.sum_nonneg fun i _ ↦ hlam_nn i
  rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_sq htr_nn]
  exact Real.sqrt_le_sqrt (by rw [hnorm_sq, htr]; exact hsq_le)

/-- Existence of a globally optimal solution `pOpt ∈ p33Feasible h P Γ w₀` minimizing `invTraceC`
whenever `Nt` is nonempty and `p33Feasible h P Γ w₀` is nonempty. -/
theorem exists_minimizer_p33Feasible [DecidableEq Nt] [Nonempty Nt]
    (h : K → Nt → ℂ) (P Γ : ℝ) (w₀ : Nt → ℂ)
    (hne : (p33Feasible h P Γ w₀).Nonempty) :
    ∃ pOpt ∈ p33Feasible h P Γ w₀,
      IsMinOn (fun p ↦ invTraceC p.2) (p33Feasible h P Γ w₀) pOpt := by
  obtain ⟨⟨w_init, S_init⟩, hp₀⟩ := hne
  obtain ⟨hS₀_pd, hS₀_tr, hS₀_lmi, hS₀_sca⟩ := mem_p33Feasible_iff.mp hp₀
  let M : ℝ := invTraceC S_init
  obtain ⟨hM_pos, hS₀_lo⟩ :=
    posSemidef_sub_smul_one_of_invTraceC_le hS₀_pd (le_rfl : invTraceC S_init ≤ M)
  let MInvH : Matrix.HermFrobenius Nt :=
    (M⁻¹ : ℝ) • Matrix.HermFrobenius.ofIsHermitian (1 : Matrix Nt Nt ℂ) Matrix.isHermitian_one
  have hMInvH_mat : MInvH.toMatrix = (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) := by
    ext i j; simp [MInvH, Complex.real_smul]
  let C_sub : Set ((Nt → ℂ) × Matrix.HermFrobenius Nt) :=
    {q | q.2 - MInvH ∈ ProperCone.hermPsdCone Nt ∧
      q.2.toMatrix.trace.re ≤ P ∧
      (q.2.toMatrix - Matrix.vecMulVec q.1 (star q.1)).PosSemidef ∧
      ∀ k : K, Γ ≤ scaTaylorLB h w₀ q.1 k}
  have hC_posDef : ∀ q ∈ C_sub, q.2.toMatrix.PosDef := fun q hq ↦ by
    have hpsd : (q.2.toMatrix - (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ)).PosSemidef := by
      simpa only [ProperCone.mem_hermPsdCone_iff, map_sub, hMInvH_mat] using hq.1
    have hone : ((M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ)).PosDef := by
      rw [show (M⁻¹ : ℂ) • (1 : Matrix Nt Nt ℂ) = M⁻¹ • (1 : Matrix Nt Nt ℂ) by
        ext i j; simp [Complex.real_smul]]
      exact Matrix.PosDef.one.smul (inv_pos.mpr hM_pos)
    have hsum := Matrix.PosDef.posSemidef_add hpsd hone; rwa [sub_add_cancel] at hsum
  have hC_closed : IsClosed C_sub := by
    have h1 : IsClosed {q : (Nt → ℂ) × Matrix.HermFrobenius Nt |
        q.2 - MInvH ∈ ProperCone.hermPsdCone Nt} :=
      (ProperCone.hermPsdCone Nt).isClosed.preimage (continuous_snd.sub continuous_const)
    have h2 : IsClosed {q : (Nt → ℂ) × Matrix.HermFrobenius Nt |
        q.2.toMatrix.trace.re ≤ P} :=
      isClosed_le (Complex.continuous_re.comp
        ((Matrix.HermFrobenius.continuous_toMatrix.comp continuous_snd).matrix_trace))
        continuous_const
    have h3 : IsClosed {q : (Nt → ℂ) × Matrix.HermFrobenius Nt |
        (q.2.toMatrix - Matrix.vecMulVec q.1 (star q.1)).PosSemidef} := by
      have hcont_diff : Continuous (fun q : (Nt → ℂ) × Matrix.HermFrobenius Nt ↦
          q.2.toMatrix - Matrix.vecMulVec q.1 (star q.1)) :=
        (Matrix.HermFrobenius.continuous_toMatrix.comp continuous_snd).sub
          (continuous_pi fun i ↦ continuous_pi fun j ↦
            (((continuous_apply i).comp continuous_fst).mul
              (continuous_star.comp ((continuous_apply j).comp continuous_fst))))
      exact isClosed_setOfPred_posSemidef.preimage hcont_diff
    have h4 : IsClosed {q : (Nt → ℂ) × Matrix.HermFrobenius Nt |
        ∀ k : K, Γ ≤ scaTaylorLB h w₀ q.1 k} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le continuous_const ?_
      simp_rw [scaTaylorLB_def]
      exact (continuous_const.mul (Complex.continuous_re.comp
        ((continuous_star.comp continuous_fst).dotProduct continuous_const))).sub continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hC_compact : IsCompact C_sub := by
    have hbox : IsCompact (Metric.closedBall (0 : Nt → ℂ) (Real.sqrt P) ×ˢ
        Metric.closedBall (0 : Matrix.HermFrobenius Nt) P) :=
      (isCompact_closedBall 0 (Real.sqrt P)).prod (isCompact_closedBall 0 P)
    refine hbox.of_isClosed_subset hC_closed fun q hq ↦ ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P) |>.mpr fun i ↦ ?_
      have hD_tr : 0 ≤ (q.2.toMatrix - Matrix.vecMulVec q.1 (star q.1)).trace.re :=
        (RCLike.nonneg_iff.mp hq.2.2.1.trace_nonneg).1
      have hsub_tr : (q.2.toMatrix - Matrix.vecMulVec q.1 (star q.1)).trace.re =
          q.2.toMatrix.trace.re - (star q.1 ⬝ᵥ q.1).re := by
        rw [Matrix.trace_sub, Complex.sub_re, trace_re_vecMulVec_star]
      have hww : (star q.1 ⬝ᵥ q.1).re = ∑ j : Nt, ‖q.1 j‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      have hwi_sq : ‖q.1 i‖ ^ 2 ≤ P :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖q.1 j‖) (Finset.mem_univ i)).trans
          (by linarith [hq.2.1])
      rw [← Real.sqrt_sq (norm_nonneg (q.1 i))]
      exact Real.sqrt_le_sqrt hwi_sq
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_trace_re_of_posDef (hC_posDef q hq)).trans hq.2.1
  let X₀ : Matrix.HermFrobenius Nt :=
    Matrix.HermFrobenius.ofIsHermitian S_init hS₀_pd.isHermitian
  have hq₀_mem : (w_init, X₀) ∈ C_sub := by
    refine ⟨?_, hS₀_tr, (jointCovLMI_posSemidef_iff S_init w_init).mp hS₀_lmi, hS₀_sca⟩
    rw [ProperCone.mem_hermPsdCone_iff, map_sub, hMInvH_mat]
    exact hS₀_lo
  have hcont : ContinuousOn
      (fun q : (Nt → ℂ) × Matrix.HermFrobenius Nt ↦ invTraceC q.2.toMatrix) C_sub :=
    fun q hq ↦ by
      have hdet : q.2.toMatrix.det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hC_posDef q hq).isUnit)
      simp_rw [invTraceC_def]
      exact ((Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.comp
        (ContinuousAt.matrix_inv
          (Matrix.HermFrobenius.continuous_toMatrix.comp continuous_snd).continuousAt
          hdet)).continuousWithinAt
  obtain ⟨qOpt, hqOpt_mem, hqOpt_min⟩ :=
    hC_compact.exists_isMinOn ⟨(w_init, X₀), hq₀_mem⟩ hcont
  have hpOpt_feas : (qOpt.1, qOpt.2.toMatrix) ∈ p33Feasible h P Γ w₀ :=
    mem_p33Feasible_iff.mpr ⟨hC_posDef qOpt hqOpt_mem, hqOpt_mem.2.1,
      (jointCovLMI_posSemidef_iff qOpt.2.toMatrix qOpt.1).mpr hqOpt_mem.2.2.1, hqOpt_mem.2.2.2⟩
  refine ⟨(qOpt.1, qOpt.2.toMatrix), hpOpt_feas, fun p hp ↦ ?_⟩
  change invTraceC qOpt.2.toMatrix ≤ invTraceC p.2
  by_cases hMle : invTraceC p.2 ≤ M
  · obtain ⟨hp_pd, hp_tr, hp_lmi, hp_sca⟩ := mem_p33Feasible_iff.mp hp
    let Xp : Matrix.HermFrobenius Nt := Matrix.HermFrobenius.ofIsHermitian p.2 hp_pd.isHermitian
    have hXp_mem : (p.1, Xp) ∈ C_sub := by
      refine ⟨?_, hp_tr, (jointCovLMI_posSemidef_iff p.2 p.1).mp hp_lmi, hp_sca⟩
      rw [ProperCone.mem_hermPsdCone_iff, map_sub, hMInvH_mat]
      exact (posSemidef_sub_smul_one_of_invTraceC_le hp_pd hMle).2
    exact hqOpt_min hXp_mem
  · push Not at hMle
    exact (hqOpt_min hq₀_mem).trans hMle.le

/-- Feasibility soundness: every point in `p33Feasible h P Γ w₀` belongs to `p32Feasible h P Γ`. -/
theorem p33Feasible_subset_p32Feasible (h : K → Nt → ℂ) (P Γ : ℝ)
    (w₀ : Nt → ℂ) :
    p33Feasible h P Γ w₀ ⊆ p32Feasible h P Γ := by
  intro p hp
  obtain ⟨hpd, htr, hlmi, hsca⟩ := mem_p33Feasible_iff.mp hp
  exact mem_p32Feasible_iff.mpr
    ⟨hpd, htr, hlmi, fun k ↦ (hsca k).trans (scaTaylorLB_le_chanQuad h w₀ p.1 k)⟩

/-- Any point in `p32Feasible h P Γ` belongs to the SCA subproblem feasible set linearized at
itself. -/
theorem mem_p33Feasible_self_of_mem_p32Feasible (h : K → Nt → ℂ) (P Γ : ℝ)
    {p : (Nt → ℂ) × Matrix Nt Nt ℂ} (hp : p ∈ p32Feasible h P Γ) :
    p ∈ p33Feasible h P Γ p.1 := by
  obtain ⟨hpd, htr, hlmi, hrate⟩ := mem_p32Feasible_iff.mp hp
  refine mem_p33Feasible_iff.mpr ⟨hpd, htr, hlmi, fun k ↦ ?_⟩
  rw [scaTaylorLB_self]
  exact hrate k

/-- Next-iteration feasibility: any point feasible at iteration `i` (linearized at `w₀`) remains
feasible at iteration `i + 1` (linearized at `p.1`). -/
theorem mem_p33Feasible_next_of_mem_p33Feasible (h : K → Nt → ℂ) (P Γ : ℝ)
    {w₀ : Nt → ℂ} {p : (Nt → ℂ) × Matrix Nt Nt ℂ} (hp : p ∈ p33Feasible h P Γ w₀) :
    p ∈ p33Feasible h P Γ p.1 :=
  mem_p33Feasible_self_of_mem_p32Feasible h P Γ (p33Feasible_subset_p32Feasible h P Γ w₀ hp)

/-- Any sequence of optimal SCA subproblem solutions starting from an initial point in `p32Feasible`
remains in `p32Feasible` at every step and yields a monotonically non-increasing sequence of
`invTraceC` values. -/
theorem sca_antitone [DecidableEq Nt] (h : K → Nt → ℂ) (P Γ : ℝ)
    {seq : ℕ → (Nt → ℂ) × Matrix Nt Nt ℂ} (h0 : seq 0 ∈ p32Feasible h P Γ)
    (hstep : ∀ i : ℕ, seq (i + 1) ∈ p33Feasible h P Γ (seq i).1 ∧
      IsMinOn (fun p ↦ invTraceC p.2) (p33Feasible h P Γ (seq i).1) (seq (i + 1))) :
    (∀ i : ℕ, seq i ∈ p32Feasible h P Γ) ∧ Antitone (fun i ↦ invTraceC (seq i).2) := by
  have hfeas : ∀ i : ℕ, seq i ∈ p32Feasible h P Γ := by
    intro i
    induction i with
    | zero => exact h0
    | succ i _ => exact p33Feasible_subset_p32Feasible h P Γ (seq i).1 (hstep i).1
  refine ⟨hfeas, antitone_nat_of_succ_le fun i ↦ ?_⟩
  have hself : seq i ∈ p33Feasible h P Γ (seq i).1 :=
    mem_p33Feasible_self_of_mem_p32Feasible h P Γ (hfeas i)
  exact (hstep i).2 hself

/-- Uniform lower bound `(card Nt)^2 / P ≤ invTraceC Sx` on every point in `p32Feasible`,
obtained from the unconstrained Scenario I isotropic lower bound (`isotropicCov_optimal_scenarioI`).
-/
theorem invTraceC_ge_of_mem_p32Feasible [DecidableEq Nt] [Nonempty Nt] (h : K → Nt → ℂ)
    {P : ℝ} (hP : 0 < P) (Γ : ℝ) {p : (Nt → ℂ) × Matrix Nt Nt ℂ}
    (hp : p ∈ p32Feasible h P Γ) :
    (Fintype.card Nt : ℝ) ^ 2 / P ≤ invTraceC p.2 := by
  obtain ⟨hpd, htr, -, -⟩ := mem_p32Feasible_iff.mp hp
  have hiso := isotropicCov_optimal_scenarioI hP 1 zero_le_one 1 hpd htr
  simp only [scenarioICRB_def, Nat.cast_one, one_mul, div_one] at hiso
  have hcard : (0 : ℝ) < (Fintype.card Nt : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hiso_val : invTraceC (isotropicCov Nt P) = (Fintype.card Nt : ℝ) ^ 2 / P := by
    have heq : isotropicCov Nt P =
        Matrix.diagonal fun _ : Nt ↦ ((P / (Fintype.card Nt : ℝ) : ℝ) : ℂ) := by
      ext i j; simp [isotropicCov_def, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    rw [heq, invTraceC_diagonal fun _ ↦ div_pos hP hcard, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, inv_div]
    field_simp [hP.ne', hcard.ne']
  exact hiso_val ▸ hiso

/-- Convergence of the SCA objective sequence: for any nonempty antenna array and positive power
budget `P > 0`, the monotonically decreasing CRB sequence along any optimal SCA iterates converges
to a finite limit bounded below by `(card Nt)^2 / P`. -/
theorem sca_tendsto [DecidableEq Nt] [Nonempty Nt] (h : K → Nt → ℂ) {P : ℝ} (hP : 0 < P)
    (Γ : ℝ) {seq : ℕ → (Nt → ℂ) × Matrix Nt Nt ℂ} (h0 : seq 0 ∈ p32Feasible h P Γ)
    (hstep : ∀ i : ℕ, seq (i + 1) ∈ p33Feasible h P Γ (seq i).1 ∧
      IsMinOn (fun p ↦ invTraceC p.2) (p33Feasible h P Γ (seq i).1) (seq (i + 1))) :
    ∃ L_lim : ℝ, (Fintype.card Nt : ℝ) ^ 2 / P ≤ L_lim ∧
      Filter.Tendsto (fun i ↦ invTraceC (seq i).2) Filter.atTop (nhds L_lim) := by
  obtain ⟨hfeas, hanti⟩ := sca_antitone h P Γ h0 hstep
  have hbdd : BddBelow (Set.range fun i ↦ invTraceC (seq i).2) := by
    refine ⟨(Fintype.card Nt : ℝ) ^ 2 / P, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact invTraceC_ge_of_mem_p32Feasible h hP Γ (hfeas i)
  refine ⟨⨅ i, invTraceC (seq i).2, ?_, tendsto_atTop_ciInf hanti hbdd⟩
  exact le_ciInf fun i ↦ invTraceC_ge_of_mem_p32Feasible h hP Γ (hfeas i)

/-- Unconditional existence and convergence of an optimal SCA iterate sequence starting from any
initial feasible point `p₀ ∈ p32Feasible h P Γ` when `Nt` is nonempty and `0 < P`. -/
theorem exists_sca_seq_tendsto [DecidableEq Nt] [Nonempty Nt] (h : K → Nt → ℂ) {P : ℝ}
    (hP : 0 < P) (Γ : ℝ) {p₀ : (Nt → ℂ) × Matrix Nt Nt ℂ} (hp₀ : p₀ ∈ p32Feasible h P Γ) :
    ∃ seq : ℕ → (Nt → ℂ) × Matrix Nt Nt ℂ,
      seq 0 = p₀ ∧
      (∀ i : ℕ, seq (i + 1) ∈ p33Feasible h P Γ (seq i).1 ∧
        IsMinOn (fun p ↦ invTraceC p.2) (p33Feasible h P Γ (seq i).1) (seq (i + 1))) ∧
      (∀ i : ℕ, seq i ∈ p32Feasible h P Γ) ∧
      Antitone (fun i ↦ invTraceC (seq i).2) ∧
      ∃ L_lim : ℝ, (Fintype.card Nt : ℝ) ^ 2 / P ≤ L_lim ∧
        Filter.Tendsto (fun i ↦ invTraceC (seq i).2) Filter.atTop (nhds L_lim) := by
  have hnext : ∀ q : {q // q ∈ p32Feasible h P Γ},
      ∃ q' ∈ p33Feasible h P Γ q.1.1,
        IsMinOn (fun p ↦ invTraceC p.2) (p33Feasible h P Γ q.1.1) q' := fun q ↦
    exists_minimizer_p33Feasible h P Γ q.1.1
      ⟨q.1, mem_p33Feasible_self_of_mem_p32Feasible h P Γ q.2⟩
  let stepSub : {q // q ∈ p32Feasible h P Γ} → {q // q ∈ p32Feasible h P Γ} := fun q ↦
    ⟨Classical.choose (hnext q),
      p33Feasible_subset_p32Feasible h P Γ q.1.1 (Classical.choose_spec (hnext q)).1⟩
  let seqSub : ℕ → {q // q ∈ p32Feasible h P Γ} := fun n ↦ Nat.rec ⟨p₀, hp₀⟩ (fun _ ↦ stepSub) n
  let seq : ℕ → (Nt → ℂ) × Matrix Nt Nt ℂ := fun n ↦ (seqSub n).1
  have hstep : ∀ i : ℕ, seq (i + 1) ∈ p33Feasible h P Γ (seq i).1 ∧
      IsMinOn (fun p ↦ invTraceC p.2) (p33Feasible h P Γ (seq i).1) (seq (i + 1)) :=
    fun i ↦ Classical.choose_spec (hnext (seqSub i))
  obtain ⟨hfeas, hanti⟩ := sca_antitone h P Γ hp₀ hstep
  exact ⟨seq, rfl, hstep, hfeas, hanti, sca_tendsto h hP Γ hp₀ hstep⟩

end SCAConvergence

/-! ### Source Discrepancy Disproofs for `(P3.3-i)` -/

section ErrataDisproofs

/-- The expression `Re(w^H h_k h_k^H w₀) - w₀^H h_k h_k^H w₀` omitting the factor of `2` on the
linear cross term. -/
def scaTaylorLBMissingTwo {Nt K : Type*} [Fintype Nt] (h : K → Nt → ℂ) (w₀ w : Nt → ℂ)
    (k : K) : ℝ :=
  (star w ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w₀).re -
    (star w₀ ⬝ᵥ Matrix.vecMulVec (h k) (star (h k)) *ᵥ w₀).re

/-- At `w = w₀`, the expression without factor `2` evaluates identically to `0`, violating tangent
equality and making `0 < Γ` infeasible for `w₀` itself. -/
theorem scaTaylorLBMissingTwo_self {Nt K : Type*} [Fintype Nt] (h : K → Nt → ℂ) (w₀ : Nt → ℂ)
    (k : K) :
    scaTaylorLBMissingTwo h w₀ w₀ k = 0 := by
  simp [scaTaylorLBMissingTwo]

/-- Concrete `Fin 2` counterexample showing that the missing-factor-2 expression rejects a valid
feasible beamformer `w₀` when `Γ = 1`. -/
theorem scaTaylorLBMissingTwo_counterexample :
    let e₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    let h : Fin 1 → Fin 2 → ℂ := fun _ ↦ e₀
    let Sx : Matrix (Fin 2) (Fin 2) ℂ := 1
    (e₀, Sx) ∈ p32Feasible h 2 1 ∧ scaTaylorLBMissingTwo h e₀ e₀ 0 < 1 := by
  intro e₀ h Sx
  let e₁ : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨⟨Matrix.PosDef.one, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [Sx]
  · rw [jointCovLMI_posSemidef_iff]
    have hdiff : Sx - Matrix.vecMulVec e₀ (star e₀) = Matrix.vecMulVec e₁ (star e₁) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sx, e₀, e₁, Matrix.vecMulVec_apply]
    rw [hdiff]
    exact posSemidef_vecMulVec_star e₁
  · intro k
    fin_cases k
    rw [chanQuad_vecMulVec_star_eq]
    have hd : star (h 0) ⬝ᵥ e₀ = 1 := by simp [h, e₀, dotProduct]
    rw [hd]
    norm_num
  · rw [scaTaylorLBMissingTwo_self]
    norm_num

/-- Unboundedness above of `invTraceC` on `p33Feasible`: on a concrete `Fin 2` feasible instance
(`P = 2`, `Γ = 1`), `invTraceC` is not bounded above on `p33Feasible`, whereas minimization is
bounded below and convex. -/
theorem p33Feasible_not_bddAbove_invTraceC :
    let e₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    let h : Fin 1 → Fin 2 → ℂ := fun _ ↦ e₀
    ¬ BddAbove ((fun p : (Fin 2 → ℂ) × Matrix (Fin 2) (Fin 2) ℂ ↦ invTraceC p.2) ''
        p33Feasible h 2 1 e₀) := by
  intro e₀ h hbdd
  obtain ⟨B, hB⟩ := hbdd
  let e₁ : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  let M : ℝ := max B 1 + 1
  let eps : ℝ := M⁻¹
  have hM : 1 < M := by dsimp only [M]; linarith [le_max_right B 1]
  have heps_pos : 0 < eps := inv_pos.mpr (by linarith)
  have heps_le : eps ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hM.le)
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else eps
  let Sx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ (d i : ℂ)
  have hdiag_pos : ∀ i : Fin 2, 0 < d i := by
    intro i; fin_cases i <;> simp [d, heps_pos]
  have hSx_pd : Sx.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    exact Complex.zero_lt_real.mpr (hdiag_pos i)
  have hSx_tr : Sx.trace.re ≤ 2 := by
    have hre : Sx.trace.re = 1 + eps := by
      simp [Sx, d, Fin.sum_univ_two]
    linarith
  have hSx_lmi : (jointCovLMI Sx e₀).PosSemidef := by
    rw [jointCovLMI_posSemidef_iff]
    have hdiff : Sx - Matrix.vecMulVec e₀ (star e₀) =
        eps • Matrix.vecMulVec e₁ (star e₁) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Sx, d, e₀, e₁, Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul]
    rw [hdiff]
    exact (posSemidef_vecMulVec_star e₁).smul heps_pos.le
  have hsca : ∀ k : Fin 1, (1 : ℝ) ≤ scaTaylorLB h e₀ e₀ k := by
    intro k
    fin_cases k
    rw [scaTaylorLB_self, chanQuad_vecMulVec_star_eq]
    have hd : star (h 0) ⬝ᵥ e₀ = 1 := by simp [h, e₀, dotProduct]
    rw [hd]
    norm_num
  have hmem : (e₀, Sx) ∈ p33Feasible h 2 1 e₀ :=
    mem_p33Feasible_iff.mpr ⟨hSx_pd, hSx_tr, hSx_lmi, hsca⟩
  have hinv_eq : invTraceC Sx = 1 + M := by
    rw [show Sx = Matrix.diagonal fun i : Fin 2 ↦ (d i : ℂ) from rfl,
      invTraceC_diagonal hdiag_pos, Fin.sum_univ_two]
    simp [d, eps]
  have hle_B : 1 + M ≤ B := hinv_eq ▸ hB ⟨(e₀, Sx), hmem, rfl⟩
  have hM_def : M = max B 1 + 1 := rfl
  linarith [le_max_left B 1, hM_def]

end ErrataDisproofs

/-! ### Concrete `Fin 2` Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma rateToSNRThreshold_one_half_lt_one : rateToSNRThreshold 1 (1 / 2) < 1 := by
  rw [rateToSNRThreshold_def]
  have hpow : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
  linarith

private lemma jointBeamforming_nonvacuity_aux
    (h : Fin 2 → Fin 2 → ℂ) (w : Fin 2 → ℂ) (S_sen : Matrix (Fin 2) (Fin 2) ℂ) (Γ : ℝ)
    (hh : h = fun k i ↦ if k = i then 1 else 0)
    (hw : w = fun _ ↦ 1)
    (hS : S_sen = 1)
    (hΓ : Γ = rateToSNRThreshold 1 (1 / 2))
    (hΓ_lt : Γ < 1) :
    w ≠ 0 ∧ S_sen ≠ 0 ∧ S_sen.PosDef ∧
      (w, S_sen) ∈ p3Feasible h 1 5 (1 / 2) ∧
      (w, jointCov S_sen w) ∈ p31Feasible h 5 Γ ∧
      (w, jointCov S_sen w) ∈ p32Feasible h 5 Γ ∧
      (w, jointCov S_sen w) ∈ p33Feasible h 5 Γ w ∧
      (jointCov S_sen w).trace.re < 5 ∧
      (∀ k : Fin 2, Γ < chanQuad h (Matrix.vecMulVec w (star w)) k) := by
  have hw_ne : w ≠ 0 := by
    intro hw0
    have := congrFun hw0 0
    rw [hw] at this
    simp at this
  have hSsen_ne : S_sen ≠ 0 := hS ▸ one_ne_zero
  have hSsen_pd : S_sen.PosDef := hS ▸ Matrix.PosDef.one
  have hSx_pd : (jointCov S_sen w).PosDef := by
    rw [jointCov_def]
    exact hSsen_pd.add_posSemidef (posSemidef_vecMulVec_star w)
  have hSx_tr : (jointCov S_sen w).trace.re = 4 := by
    have htrS : S_sen.trace.re = 2 := by rw [hS]; simp
    have htrW : (star w ⬝ᵥ w).re = 2 := by rw [hw]; simp [dotProduct]
    rw [jointCov_trace_re, jointPowerBudget_def, htrS, htrW]
    norm_num
  have hquad : ∀ k : Fin 2, chanQuad h (Matrix.vecMulVec w (star w)) k = 1 := by
    intro k
    rw [chanQuad_vecMulVec_star_eq]
    have hd : star (h k) ⬝ᵥ w = 1 := by
      rw [hh, hw]
      fin_cases k <;> simp [dotProduct]
    rw [hd]
    norm_num
  have hP3_lmi : ((jointCov S_sen w) - Matrix.vecMulVec w (star w)).PosSemidef := by
    rw [jointCov_def, add_sub_cancel_right]
    exact hSsen_pd.posSemidef
  have hP31 : (w, jointCov S_sen w) ∈ p31Feasible h 5 Γ :=
    mem_p31Feasible_iff.mpr ⟨hSx_pd, by rw [hSx_tr]; norm_num, hP3_lmi,
      fun k ↦ by rw [hquad k]; exact hΓ_lt.le⟩
  have hP3 : (w, S_sen) ∈ p3Feasible h 1 5 (1 / 2) := by
    rw [← jointCovEquiv_mem_p31Feasible_iff h zero_lt_one 5 (1 / 2) (w, S_sen),
      jointCovEquiv_apply, ← hΓ]
    exact hP31
  have hLMI : (jointCovLMI (jointCov S_sen w) w).PosSemidef :=
    (jointCovLMI_posSemidef_iff (jointCov S_sen w) w).mpr hP3_lmi
  have hP32 : (w, jointCov S_sen w) ∈ p32Feasible h 5 Γ :=
    mem_p32Feasible_iff.mpr ⟨hSx_pd, by rw [hSx_tr]; norm_num, hLMI,
      fun k ↦ by rw [hquad k]; exact hΓ_lt.le⟩
  have hP33 : (w, jointCov S_sen w) ∈ p33Feasible h 5 Γ w :=
    mem_p33Feasible_iff.mpr ⟨hSx_pd, by rw [hSx_tr]; norm_num, hLMI,
      fun k ↦ by rw [scaTaylorLB_self, hquad k]; exact hΓ_lt.le⟩
  have hP_lt : (jointCov S_sen w).trace.re < 5 := by
    rw [hSx_tr]
    norm_num
  refine ⟨hw_ne, hSsen_ne, hSsen_pd, hP3, hP31, hP32, hP33, hP_lt, fun k ↦ ?_⟩
  rw [hquad k]
  exact hΓ_lt

/-- Concrete nontrivial `Fin 2` intended-domain witness inhabiting `p3Feasible`, `p4Feasible`,
`p31Feasible`, `p32Feasible`, and `p33Feasible` with `K = Fin 2` orthogonal users, nonzero
beamformer `w = (1, 1)`, positive-definite sensing covariance `S_sen = 1`, power budget `P = 5`,
strict interiority, and a convergent optimal SCA iterate sequence via `exists_sca_seq_tendsto`. -/
theorem jointBeamforming_nonvacuity_witness_fin_two :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (w : Fin 2 → ℂ) (S_sen : Matrix (Fin 2) (Fin 2) ℂ)
      (Ar dAr At dAt : Matrix (Fin 2) (Fin 1) ℂ) (β : Fin 1 → ℂ),
      w ≠ 0 ∧ S_sen ≠ 0 ∧ S_sen.PosDef ∧
        (w, S_sen) ∈ p3Feasible h 1 5 (1 / 2) ∧
        (w, S_sen) ∈ p4Feasible h 1 5 (1 / 2) 2 1 Ar dAr At dAt β ∧
        (w, jointCov S_sen w) ∈ p31Feasible h 5 (rateToSNRThreshold 1 (1 / 2)) ∧
        (w, jointCov S_sen w) ∈ p32Feasible h 5 (rateToSNRThreshold 1 (1 / 2)) ∧
        (w, jointCov S_sen w) ∈ p33Feasible h 5 (rateToSNRThreshold 1 (1 / 2)) w ∧
        (jointCov S_sen w).trace.re < 5 ∧
        (∀ k : Fin 2,
          rateToSNRThreshold 1 (1 / 2) < chanQuad h (Matrix.vecMulVec w (star w)) k) ∧
        ∃ seq : ℕ → (Fin 2 → ℂ) × Matrix (Fin 2) (Fin 2) ℂ,
          seq 0 = (w, jointCov S_sen w) ∧
          (∀ i : ℕ, seq (i + 1) ∈ p33Feasible h 5 (rateToSNRThreshold 1 (1 / 2)) (seq i).1 ∧
            IsMinOn (fun p ↦ invTraceC p.2)
              (p33Feasible h 5 (rateToSNRThreshold 1 (1 / 2)) (seq i).1) (seq (i + 1))) ∧
          Antitone (fun i ↦ invTraceC (seq i).2) ∧
          ∃ L_lim : ℝ, 4 / 5 ≤ L_lim ∧
            Filter.Tendsto (fun i ↦ invTraceC (seq i).2) Filter.atTop (nhds L_lim) := by
  let h : Fin 2 → Fin 2 → ℂ := fun k i ↦ if k = i then 1 else 0
  let w : Fin 2 → ℂ := fun _ ↦ 1
  let S_sen : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Ar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let dAr : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun r _ ↦ if r = 1 then 1 else 0
  let At : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun t _ ↦ if t = 0 then 1 else 0
  let dAt : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun t _ ↦ if t = 1 then 1 else 0
  let β : Fin 1 → ℂ := fun _ ↦ 1
  obtain ⟨hw_ne, hSsen_ne, hSsen_pd, hP3, hP31, hP32, hP33, hP_lt, hstrict⟩ :=
    jointBeamforming_nonvacuity_aux h w S_sen (rateToSNRThreshold 1 (1 / 2))
      rfl rfl rfl rfl rateToSNRThreshold_one_half_lt_one
  let F_tgt : Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ 4)
      (Matrix.fromCols (Matrix.of fun _ _ ↦ 1) 0)
      (Matrix.fromRows (Matrix.of fun _ _ ↦ 1) 0)
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ 2) 0 0 (Matrix.of fun _ _ ↦ 2))
  have hFIM_eq : scenarioIIFIM 2 1 Ar dAr At dAt β (jointCov S_sen w) = F_tgt := by
    ext (i | i | i) (j | j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [F_tgt, scenarioIIFIM_def, fimBlock11_def, fimBlock12_def, fimBlock22_def,
        jointCov_def, Ar, dAr, At, dAt, β, S_sen, w, Matrix.mul_apply, Matrix.hadamard_apply,
        Matrix.map_apply, Matrix.vecMulVec_apply, Function.swap] <;>
      norm_num
  have hFIM_pd : (scenarioIIFIM 2 1 Ar dAr At dAt β (jointCov S_sen w)).PosDef := by
    rw [hFIM_eq]
    have hsymm : F_tgt.IsHermitian := by
      ext (i | i | i) (j | j | j) <;> fin_cases i <;> fin_cases j <;> simp [F_tgt]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    let a := v (Sum.inl 0)
    let b := v (Sum.inr (Sum.inl 0))
    let c := v (Sum.inr (Sum.inr 0))
    have hq : v ⬝ᵥ F_tgt *ᵥ v = 3 * a ^ 2 + (a + b) ^ 2 + b ^ 2 + 2 * c ^ 2 := by
      simp only [F_tgt, a, b, c, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.isValue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.of_apply, Matrix.zero_apply]
      ring
    rw [star_trivial, hq]
    by_contra hle
    push Not at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (a + b), sq_nonneg b, sq_nonneg c]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg (a + b), sq_nonneg b, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg (a + b), sq_nonneg b, sq_nonneg c]
    exact hv (by ext (i | i | i) <;> fin_cases i <;> assumption)
  have hP4 : (w, S_sen) ∈ p4Feasible h 1 5 (1 / 2) 2 1 Ar dAr At dAt β :=
    ⟨hSsen_pd.posSemidef, hFIM_pd, hP3.2.2.1, hP3.2.2.2⟩
  obtain ⟨seq, hseq0, hstep, -, hanti, L_lim, hL_ge, htend⟩ :=
    exists_sca_seq_tendsto h (by norm_num : (0 : ℝ) < 5) (rateToSNRThreshold 1 (1 / 2)) hP32
  have hL_ge' : 4 / 5 ≤ L_lim := by simp only [Fintype.card_fin] at hL_ge; linarith
  exact ⟨h, w, S_sen, Ar, dAr, At, dAt, β, hw_ne, hSsen_ne, hSsen_pd, hP3, hP4, hP31, hP32, hP33,
    hP_lt, hstrict, seq, hseq0, hstep, hanti, L_lim, hL_ge', htend⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_11337

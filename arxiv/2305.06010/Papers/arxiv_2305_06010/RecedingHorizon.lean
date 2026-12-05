/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On
   receding-horizon approximation in time-varying optimal control", arXiv:2305.06010 (v1),
   https://arxiv.org/abs/2305.06010. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2305_06010.InfiniteHorizonRiccati

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Infinite-Horizon Optimal Policy, Equivalence, and Receding-Horizon Scheme

Develops the lifted trajectories, finite- and infinite-horizon costs, the infinite-horizon optimal
linear state-feedback policy and optimality proof, the exact equivalence with the unlifted
infinite-horizon LQR problem and optimal control recovery, and the finite-horizon receding-horizon
scheme with terminal penalty matrices, its one-step Riccati feedback equivalence, sampled-data
unlifted implementation, and infinite-horizon performance loss.
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open Filter Matrix
open scoped Matrix MatrixOrder Topology

section PrivateHelpers

private lemma posSemidef_quad_nonneg' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma dotProduct_le_of_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {C : ℝ} (hM : M ≤ C • (1 : Matrix ι ι ℝ)) (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
  have h := posSemidef_quad_nonneg' (Matrix.le_iff.mp hM) v
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at h
  exact h

private lemma dotProduct_le_of_le {ι : Type*} [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ}
    (h : M₁ ≤ M₂) (v : ι → ℝ) : v ⬝ᵥ (M₁ *ᵥ v) ≤ v ⬝ᵥ (M₂ *ᵥ v) := by
  have hnn := posSemidef_quad_nonneg' (Matrix.le_iff.mp h) v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  exact hnn

private lemma dotProduct_self_nonneg'' {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma sq_le_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    (v i) ^ 2 ≤ v ⬝ᵥ v := by
  rw [sq, dotProduct]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

private def blockIndexEquiv {d : ℕ} (hd : 0 < d) : ℕ × Fin d ≃ ℕ where
  toFun p := d * p.1 + p.2.val
  invFun k := (k / d, ⟨k % d, Nat.mod_lt k hd⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := Nat.div_add_mod k d

private lemma ennreal_tsum_block {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑' k : ℕ, ENNReal.ofReal (f k)) =
      ∑' t : ℕ, ENNReal.ofReal (∑ r : Fin d, f (d * t + r.val)) := by
  rw [← (blockIndexEquiv hd).tsum_eq (fun k ↦ ENNReal.ofReal (f k)), tsum_prod']
  refine tsum_congr fun t ↦ ?_
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hf _]
  rfl

private lemma continuous_quad_form {n : Type*} [Fintype n] (χ : n → ℝ) :
    Continuous (fun M : Matrix n n ℝ ↦ χ ⬝ᵥ (M *ᵥ χ)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

end PrivateHelpers

/-! ### Part 1: Lifted Trajectories, Finite-Horizon and Infinite-Horizon Costs -/

section LiftedTrajectoriesAndCosts

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Lifted discrete-time state trajectory starting at time `t` from initial state `χ` under
lifted control sequence `u`. -/
def liftedTrajectory (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) : ℕ → n → ℝ :=
  Matrix.ltvTrajectory (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k)) χ u

/-- Definitional unfolding of `liftedTrajectory`. -/
theorem liftedTrajectory_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedTrajectory sys d t χ u =
      Matrix.ltvTrajectory (fun k ↦ liftedA sys d (t + k))
        (fun k ↦ liftedB sys d (t + k)) χ u := by
  rfl

/-- Initial condition of `liftedTrajectory` at step `0`. -/
@[simp] theorem liftedTrajectory_zero (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedTrajectory sys d t χ u 0 = χ := by
  rfl

/-- One-step evolution equation for `liftedTrajectory`. -/
@[simp] theorem liftedTrajectory_succ (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (k : ℕ) :
    liftedTrajectory sys d t χ u (k + 1) =
      liftedA sys d (t + k) *ᵥ liftedTrajectory sys d t χ u k +
        liftedB sys d (t + k) *ᵥ u k := by
  rfl

/-- Stage cost at offset `k` for the lifted LQR problem starting at time `t`. -/
def liftedStageCost (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (k : ℕ) : ℝ :=
  let z := liftedTrajectory sys d t χ u
  z k ⬝ᵥ (liftedQ sys d (t + k) *ᵥ z k) + u k ⬝ᵥ (liftedR sys d (t + k) *ᵥ u k)

/-- Definitional formula for `liftedStageCost`. -/
theorem liftedStageCost_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (k : ℕ) :
    liftedStageCost sys d t χ u k =
      liftedTrajectory sys d t χ u k ⬝ᵥ
          (liftedQ sys d (t + k) *ᵥ liftedTrajectory sys d t χ u k) +
        u k ⬝ᵥ (liftedR sys d (t + k) *ᵥ u k) := by
  rfl

/-- Nonnegativity of every lifted stage cost. -/
theorem liftedStageCost_nonneg (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (k : ℕ) :
    0 ≤ liftedStageCost sys d t χ u k :=
  add_nonneg
    (posSemidef_quad_nonneg' (posSemidef_liftedQ sys d (t + k)) _)
    (posSemidef_quad_nonneg' (posDef_liftedR sys d (t + k)).posSemidef _)

/-- Finite-horizon lifted cost `J_T(t, χ, u)` over `T` steps starting from time `t`. -/
def liftedFiniteCost (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) : ℝ :=
  ∑ k ∈ Finset.range T, liftedStageCost sys d t χ u k

/-- Definitional formula for `liftedFiniteCost`. -/
theorem liftedFiniteCost_def (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedFiniteCost sys d t T χ u =
      ∑ k ∈ Finset.range T, liftedStageCost sys d t χ u k := by
  rfl

/-- Zero-horizon lifted finite cost vanishes. -/
@[simp] theorem liftedFiniteCost_zero (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedFiniteCost sys d t 0 χ u = 0 := by
  simp [liftedFiniteCost_def]

/-- One-step recurrence for `liftedFiniteCost`. -/
theorem liftedFiniteCost_succ (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedFiniteCost sys d t (T + 1) χ u =
      liftedFiniteCost sys d t T χ u + liftedStageCost sys d t χ u T := by
  rw [liftedFiniteCost_def, liftedFiniteCost_def, Finset.sum_range_succ]

/-- Nonnegativity of the finite-horizon lifted cost. -/
theorem liftedFiniteCost_nonneg (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    0 ≤ liftedFiniteCost sys d t T χ u :=
  Finset.sum_nonneg fun k _ ↦ liftedStageCost_nonneg sys d t χ u k

/-- Infinite-horizon lifted cost `J(t, χ, u)` valued in `ENNReal`. -/
def liftedInfCost (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (liftedStageCost sys d t χ u k)

/-- Definitional formula for `liftedInfCost`. -/
theorem liftedInfCost_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedInfCost sys d t χ u =
      ∑' k : ℕ, ENNReal.ofReal (liftedStageCost sys d t χ u k) := by
  rfl

/-- For summable stage costs, `liftedInfCost` equals `ENNReal.ofReal` of the real series sum. -/
theorem liftedInfCost_eq_ofReal_tsum (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (hsum : Summable (liftedStageCost sys d t χ u)) :
    liftedInfCost sys d t χ u = ENNReal.ofReal (∑' k : ℕ, liftedStageCost sys d t χ u k) := by
  rw [liftedInfCost_def, ENNReal.ofReal_tsum_of_nonneg (liftedStageCost_nonneg sys d t χ u) hsum]

/-- Every finite-horizon partial sum is bounded above by the infinite-horizon lifted cost. -/
theorem ofReal_liftedFiniteCost_le_liftedInfCost (sys : LtvSystemData n m) (d t T : ℕ)
    (χ : n → ℝ) (u : ℕ → Fin d × m → ℝ) :
    ENNReal.ofReal (liftedFiniteCost sys d t T χ u) ≤ liftedInfCost sys d t χ u := by
  rw [liftedFiniteCost_def, liftedInfCost_def,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ liftedStageCost_nonneg sys d t χ u k]
  exact sum_le_tsum (Finset.range T)

/-- Optimal infinite-horizon lifted cost-to-go `V_∞(t, χ)` valued in `ENNReal`. -/
def liftedInfValue (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) : ENNReal :=
  ⨅ u : ℕ → Fin d × m → ℝ, liftedInfCost sys d t χ u

/-- Definitional formula for `liftedInfValue`. -/
theorem liftedInfValue_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    liftedInfValue sys d t χ = ⨅ u : ℕ → Fin d × m → ℝ, liftedInfCost sys d t χ u := by
  rfl

/-- The optimal infinite-horizon value bounds the infinite-horizon cost of any control sequence. -/
theorem liftedInfValue_le (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    liftedInfValue sys d t χ ≤ liftedInfCost sys d t χ u :=
  iInf_le (fun w ↦ liftedInfCost sys d t χ w) u

end LiftedTrajectoriesAndCosts

/-! ### Part 2: Feedback Policies, Optimal Infinite-Horizon Policy, and Equivalence -/

section FeedbackAndOptimalPolicy

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Closed-loop lifted state trajectory under time-varying linear state-feedback gains `K`. -/
def liftedFeedbackTrajectory (sys : LtvSystemData n m) (d t : ℕ)
    (K : ℕ → Matrix (Fin d × m) n ℝ) (χ : n → ℝ) : ℕ → n → ℝ
  | 0 => χ
  | k + 1 =>
      let xk := liftedFeedbackTrajectory sys d t K χ k
      liftedA sys d (t + k) *ᵥ xk + liftedB sys d (t + k) *ᵥ (-(K (t + k) *ᵥ xk))

/-- Initial state of `liftedFeedbackTrajectory`. -/
@[simp] theorem liftedFeedbackTrajectory_zero (sys : LtvSystemData n m) (d t : ℕ)
    (K : ℕ → Matrix (Fin d × m) n ℝ) (χ : n → ℝ) :
    liftedFeedbackTrajectory sys d t K χ 0 = χ := by
  rfl

/-- One-step evolution of `liftedFeedbackTrajectory`. -/
@[simp] theorem liftedFeedbackTrajectory_succ (sys : LtvSystemData n m) (d t : ℕ)
    (K : ℕ → Matrix (Fin d × m) n ℝ) (χ : n → ℝ) (k : ℕ) :
    liftedFeedbackTrajectory sys d t K χ (k + 1) =
      liftedA sys d (t + k) *ᵥ liftedFeedbackTrajectory sys d t K χ k +
        liftedB sys d (t + k) *ᵥ (-(K (t + k) *ᵥ liftedFeedbackTrajectory sys d t K χ k)) := by
  rfl

/-- Control sequence generated by linear state-feedback gains `K`. -/
def liftedFeedbackControl (sys : LtvSystemData n m) (d t : ℕ)
    (K : ℕ → Matrix (Fin d × m) n ℝ) (χ : n → ℝ) (k : ℕ) : Fin d × m → ℝ :=
  -(K (t + k) *ᵥ liftedFeedbackTrajectory sys d t K χ k)

/-- Definitional formula for `liftedFeedbackControl`. -/
theorem liftedFeedbackControl_def (sys : LtvSystemData n m) (d t : ℕ)
    (K : ℕ → Matrix (Fin d × m) n ℝ) (χ : n → ℝ) (k : ℕ) :
    liftedFeedbackControl sys d t K χ k =
      -(K (t + k) *ᵥ liftedFeedbackTrajectory sys d t K χ k) := by
  rfl

/-- The open-loop lifted trajectory under `liftedFeedbackControl` equals
`liftedFeedbackTrajectory`. -/
theorem liftedTrajectory_liftedFeedbackControl (sys : LtvSystemData n m) (d t : ℕ)
    (K : ℕ → Matrix (Fin d × m) n ℝ) (χ : n → ℝ) :
    liftedTrajectory sys d t χ (liftedFeedbackControl sys d t K χ) =
      liftedFeedbackTrajectory sys d t K χ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftedTrajectory_succ, ih, liftedFeedbackControl_def, liftedFeedbackTrajectory_succ]

/-- Optimal infinite-horizon lifted LQR feedback gain at time `t`. -/
def liftedOptGain (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin d × m) n ℝ :=
  Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t)
    (liftedInfRiccati sys d (t + 1))

/-- Definitional formula for `liftedOptGain`. -/
theorem liftedOptGain_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedOptGain sys d t =
      Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t)
        (liftedInfRiccati sys d (t + 1)) := by
  rfl

/-- Optimal infinite-horizon linear state-feedback policy `μ^*(t, χ)`. -/
def liftedOptPolicy (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) : Fin d × m → ℝ :=
  -(liftedOptGain sys d t *ᵥ χ)

/-- Definitional formula for `liftedOptPolicy`. -/
theorem liftedOptPolicy_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    liftedOptPolicy sys d t χ = -(liftedOptGain sys d t *ᵥ χ) := by
  rfl

/-- Optimal infinite-horizon closed-loop lifted state trajectory starting at time `t`. -/
def liftedOptTrajectory (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) : ℕ → n → ℝ :=
  liftedFeedbackTrajectory sys d t (liftedOptGain sys d) χ

/-- Definitional formula for `liftedOptTrajectory`. -/
theorem liftedOptTrajectory_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    liftedOptTrajectory sys d t χ = liftedFeedbackTrajectory sys d t (liftedOptGain sys d) χ := by
  rfl

/-- Initial state of `liftedOptTrajectory`. -/
@[simp] theorem liftedOptTrajectory_zero (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    liftedOptTrajectory sys d t χ 0 = χ := by
  rfl

/-- One-step evolution of `liftedOptTrajectory`. -/
@[simp] theorem liftedOptTrajectory_succ (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) (k : ℕ) :
    liftedOptTrajectory sys d t χ (k + 1) =
      liftedA sys d (t + k) *ᵥ liftedOptTrajectory sys d t χ k +
        liftedB sys d (t + k) *ᵥ
          liftedOptPolicy sys d (t + k) (liftedOptTrajectory sys d t χ k) := by
  rw [liftedOptTrajectory_def, liftedFeedbackTrajectory_succ, liftedOptPolicy_def]

/-- Optimal infinite-horizon lifted control sequence starting at time `t`. -/
def liftedOptControl (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    ℕ → Fin d × m → ℝ :=
  liftedFeedbackControl sys d t (liftedOptGain sys d) χ

/-- Definitional formula for `liftedOptControl`. -/
theorem liftedOptControl_def (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    liftedOptControl sys d t χ = liftedFeedbackControl sys d t (liftedOptGain sys d) χ := by
  rfl

/-- Evaluation of `liftedOptControl` in terms of `liftedOptPolicy`. -/
theorem liftedOptControl_apply (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) (k : ℕ) :
    liftedOptControl sys d t χ k =
      liftedOptPolicy sys d (t + k) (liftedOptTrajectory sys d t χ k) := by
  rfl

/-- The open-loop lifted trajectory driven by `liftedOptControl` equals `liftedOptTrajectory`. -/
theorem liftedTrajectory_liftedOptControl (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ) :
    liftedTrajectory sys d t χ (liftedOptControl sys d t χ) = liftedOptTrajectory sys d t χ :=
  liftedTrajectory_liftedFeedbackControl sys d t (liftedOptGain sys d) χ

private lemma liftedOpt_step_balance [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) (k : ℕ) :
    let x := liftedOptTrajectory sys d t χ
    let u := liftedOptControl sys d t χ
    liftedStageCost sys d t χ u k +
        x (k + 1) ⬝ᵥ (liftedInfRiccati sys d (t + (k + 1)) *ᵥ x (k + 1)) =
      x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k) := by
  intro x u
  have hcomp := Matrix.lqr_step_completion_of_squares
    (liftedA sys d (t + k)) (liftedB sys d (t + k)) (liftedQ sys d (t + k))
    (posDef_liftedR sys d (t + k)) (posSemidef_liftedInfRiccati sys d hb hu (t + k + 1))
    (x k) (u k)
  have hzero : u k + Matrix.lqrGain (liftedA sys d (t + k)) (liftedB sys d (t + k))
      (liftedR sys d (t + k)) (liftedInfRiccati sys d (t + k + 1)) *ᵥ x k = 0 := by
    change -(liftedOptGain sys d (t + k) *ᵥ x k) + liftedOptGain sys d (t + k) *ᵥ x k = 0
    exact neg_add_cancel _
  rw [hzero, zero_dotProduct, add_zero] at hcomp
  have hric : Matrix.riccatiStep (liftedA sys d (t + k)) (liftedB sys d (t + k))
      (liftedQ sys d (t + k)) (liftedR sys d (t + k)) (liftedInfRiccati sys d (t + k + 1)) =
      liftedInfRiccati sys d (t + k) := by
    rw [← liftedRiccati_def, ← liftedInfRiccati_eq_riccati sys d hb hu (t + k)]
  rw [hric] at hcomp
  have htraj : liftedTrajectory sys d t χ u = x := liftedTrajectory_liftedOptControl sys d t χ
  have hstep : liftedA sys d (t + k) *ᵥ x k + liftedB sys d (t + k) *ᵥ u k = x (k + 1) := by
    rw [← htraj, ← liftedTrajectory_succ]
  rw [liftedStageCost_def, htraj, ← hstep, show t + (k + 1) = t + k + 1 by omega]
  exact hcomp

private lemma liftedOpt_lyapunov_decay [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k,
      liftedOptTrajectory sys d t χ k ⬝ᵥ
          (liftedInfRiccati sys d (t + k) *ᵥ liftedOptTrajectory sys d t χ k) ≤
        r ^ k * (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) := by
  obtain ⟨_, ⟨qMin, hqMin, hQ_lb⟩, _, _⟩ := (hasUniformLiftedCtrlObs_iff sys d).mp hu
  obtain ⟨pBar, hpBar, hP_ub⟩ := l2_opNorm_liftedInfRiccati_le sys d hb hu
  have hq_le_p : qMin ≤ pBar := by
    let i₀ : n := Classical.arbitrary n
    let e : n → ℝ := Pi.single i₀ 1
    have hee : e ⬝ᵥ e = 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have h1 : qMin * (e ⬝ᵥ e) ≤ e ⬝ᵥ (liftedQ sys d 0 *ᵥ e) := hQ_lb 0 e
    have h2 : e ⬝ᵥ (liftedQ sys d 0 *ᵥ e) ≤ e ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ e) :=
      dotProduct_le_of_le (liftedQ_le_liftedInfRiccati sys d hb hu 0) e
    have h3 : e ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ e) ≤ pBar * (e ⬝ᵥ e) :=
      dotProduct_le_of_le_smul_one (hP_ub 0).2 e
    rw [hee, mul_one] at h1 h3
    linarith
  let r : ℝ := 1 - qMin / pBar
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have : qMin / pBar ≤ 1 := (div_le_one hpBar).mpr hq_le_p
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]
    have : 0 < qMin / pBar := div_pos hqMin hpBar
    linarith
  refine ⟨r, hr_nn, hr_lt, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    set x := liftedOptTrajectory sys d t χ
    set u := liftedOptControl sys d t χ
    have hbal := liftedOpt_step_balance sys d hb hu t χ k
    have hstage_ge : (qMin / pBar) * (x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k)) ≤
        liftedStageCost sys d t χ u k := by
      have hR_nn : 0 ≤ u k ⬝ᵥ (liftedR sys d (t + k) *ᵥ u k) :=
        posSemidef_quad_nonneg' (posDef_liftedR sys d (t + k)).posSemidef (u k)
      have htraj : liftedTrajectory sys d t χ u = x := liftedTrajectory_liftedOptControl sys d t χ
      have hst : x k ⬝ᵥ (liftedQ sys d (t + k) *ᵥ x k) ≤ liftedStageCost sys d t χ u k := by
        rw [liftedStageCost_def, htraj]; linarith
      have hlo : qMin * (x k ⬝ᵥ x k) ≤ x k ⬝ᵥ (liftedQ sys d (t + k) *ᵥ x k) := hQ_lb (t + k) (x k)
      have hhi : x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k) ≤ pBar * (x k ⬝ᵥ x k) :=
        dotProduct_le_of_le_smul_one (hP_ub (t + k)).2 (x k)
      have hmul : (qMin / pBar) * (x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k)) ≤
          qMin * (x k ⬝ᵥ x k) := by
        calc (qMin / pBar) * (x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k))
            ≤ (qMin / pBar) * (pBar * (x k ⬝ᵥ x k)) :=
              mul_le_mul_of_nonneg_left hhi (div_nonneg hqMin.le hpBar.le)
          _ = qMin * (x k ⬝ᵥ x k) := by field_simp [hpBar.ne']
      exact hmul.trans (hlo.trans hst)
    have hstep : x (k + 1) ⬝ᵥ (liftedInfRiccati sys d (t + (k + 1)) *ᵥ x (k + 1)) ≤
        r * (x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k)) := by
      dsimp only [r]
      nlinarith
    calc x (k + 1) ⬝ᵥ (liftedInfRiccati sys d (t + (k + 1)) *ᵥ x (k + 1))
        ≤ r * (x k ⬝ᵥ (liftedInfRiccati sys d (t + k) *ᵥ x k)) := hstep
      _ ≤ r * (r ^ k * (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ))) :=
          mul_le_mul_of_nonneg_left ih hr_nn
      _ = r ^ (k + 1) * (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) := by
          rw [pow_succ', mul_assoc]

/-- The optimal infinite-horizon closed-loop lifted state trajectory converges to `0`. -/
theorem liftedOptTrajectory_tendsto_zero [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    Tendsto (liftedOptTrajectory sys d t χ) atTop (𝓝 0) := by
  obtain ⟨_, ⟨qMin, hqMin, hQ_lb⟩, _, _⟩ := (hasUniformLiftedCtrlObs_iff sys d).mp hu
  obtain ⟨r, hr_nn, hr_lt, hdecay⟩ := liftedOpt_lyapunov_decay sys d hb hu t χ
  have hdot_tendsto : Tendsto (fun k ↦ liftedOptTrajectory sys d t χ k ⬝ᵥ
      liftedOptTrajectory sys d t χ k) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦ r ^ k * (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) / qMin)
      (fun k ↦ dotProduct_self_nonneg'' _) (fun k ↦ ?_) ?_
    · rw [le_div_iff₀ hqMin, mul_comm]
      calc qMin * (liftedOptTrajectory sys d t χ k ⬝ᵥ liftedOptTrajectory sys d t χ k)
          ≤ liftedOptTrajectory sys d t χ k ⬝ᵥ
              (liftedQ sys d (t + k) *ᵥ liftedOptTrajectory sys d t χ k) := hQ_lb (t + k) _
        _ ≤ liftedOptTrajectory sys d t χ k ⬝ᵥ
              (liftedInfRiccati sys d (t + k) *ᵥ liftedOptTrajectory sys d t χ k) :=
            dotProduct_le_of_le (liftedQ_le_liftedInfRiccati sys d hb hu (t + k)) _
        _ ≤ r ^ k * (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) := hdecay k
    · simpa only [zero_mul, zero_div] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const
          (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ))).div_const qMin
  rw [tendsto_pi_nhds]
  intro i
  have hsq : Tendsto (fun k ↦ (liftedOptTrajectory sys d t χ k i) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ sq_le_dotProduct_self _ i) hdot_tendsto
  have habs : Tendsto (fun k ↦ |liftedOptTrajectory sys d t χ k i|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

private lemma hasSum_liftedStageCost_liftedOptControl [Nonempty n] (sys : LtvSystemData n m)
    (d : ℕ) (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    HasSum (liftedStageCost sys d t χ (liftedOptControl sys d t χ))
      (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (liftedStageCost_nonneg sys d t χ _)]
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, liftedStageCost sys d t χ (liftedOptControl sys d t χ) k) =
        χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ) -
          liftedOptTrajectory sys d t χ N ⬝ᵥ
            (liftedInfRiccati sys d (t + N) *ᵥ liftedOptTrajectory sys d t χ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hbal := liftedOpt_step_balance sys d hb hu t χ N
      dsimp only at hbal
      linarith
  simp_rw [htele]
  obtain ⟨r, hr_nn, hr_lt, hdecay⟩ := liftedOpt_lyapunov_decay sys d hb hu t χ
  have hV_tendsto : Tendsto (fun N ↦ liftedOptTrajectory sys d t χ N ⬝ᵥ
      (liftedInfRiccati sys d (t + N) *ᵥ liftedOptTrajectory sys d t χ N)) atTop (𝓝 0) :=
    squeeze_zero
      (fun N ↦ posSemidef_quad_nonneg' (posSemidef_liftedInfRiccati sys d hb hu (t + N)) _)
      hdecay
      (by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const
            (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)))
  simpa only [sub_zero] using tendsto_const_nhds.sub hV_tendsto

/-- Summability of stage costs under the optimal infinite-horizon control policy. -/
theorem summable_liftedStageCost_liftedOptControl [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    Summable (liftedStageCost sys d t χ (liftedOptControl sys d t χ)) :=
  (hasSum_liftedStageCost_liftedOptControl sys d hb hu t χ).summable

/-- Exact infinite-horizon real series cost of `liftedOptControl`. -/
theorem tsum_liftedStageCost_liftedOptControl [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    (∑' k : ℕ, liftedStageCost sys d t χ (liftedOptControl sys d t χ) k) =
      χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ) :=
  (hasSum_liftedStageCost_liftedOptControl sys d hb hu t χ).tsum_eq

/-- Exact infinite-horizon `ENNReal` cost achieved by `liftedOptControl`. -/
theorem liftedInfCost_liftedOptControl [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    liftedInfCost sys d t χ (liftedOptControl sys d t χ) =
      ENNReal.ofReal (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) := by
  rw [liftedInfCost_eq_ofReal_tsum sys d t χ _
      (summable_liftedStageCost_liftedOptControl sys d hb hu t χ),
    tsum_liftedStageCost_liftedOptControl sys d hb hu t χ]

/-- Quadratic lower bound: every control sequence incurs infinite-horizon cost at least
`χᵀ P_t χ`. -/
theorem ofReal_quad_liftedInfRiccati_le_liftedInfCost [Nonempty n] (sys : LtvSystemData n m)
    (d : ℕ) (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    ENNReal.ofReal (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) ≤ liftedInfCost sys d t χ u := by
  have hN : ∀ N : ℕ,
      ENNReal.ofReal (χ ⬝ᵥ (liftedRiccatiIter sys d t N 0 *ᵥ χ)) ≤
        liftedInfCost sys d t χ u := fun N ↦ by
    have hfin : χ ⬝ᵥ (liftedRiccatiIter sys d t N 0 *ᵥ χ) ≤ liftedFiniteCost sys d t N χ u := by
      have hopt := Matrix.ltvLqrCost_ltvLqrOptimalControl
        (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k))
        (fun k _ ↦ posSemidef_liftedQ sys d (t + k))
        (fun k _ ↦ posDef_liftedR sys d (t + k))
        (Matrix.PosSemidef.zero (n := n) (R := ℝ)) (H := N) χ
      have hle := Matrix.ltvLqrCost_ltvLqrOptimalControl_le
        (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k))
        (fun k _ ↦ posSemidef_liftedQ sys d (t + k))
        (fun k _ ↦ posDef_liftedR sys d (t + k))
        (Matrix.PosSemidef.zero (n := n) (R := ℝ)) (H := N) χ u
      rw [hopt, ← liftedRiccatiIter_eq_ltvRiccatiValue] at hle
      simpa only [Matrix.ltvLqrCost_def, Matrix.zero_mulVec, dotProduct_zero, add_zero,
        liftedFiniteCost_def, liftedStageCost_def, liftedTrajectory_def] using hle
    exact (ENNReal.ofReal_le_ofReal hfin).trans
      (ofReal_liftedFiniteCost_le_liftedInfCost sys d t N χ u)
  have htend : Tendsto (fun N ↦ ENNReal.ofReal (χ ⬝ᵥ (liftedRiccatiIter sys d t N 0 *ᵥ χ)))
      atTop (𝓝 (ENNReal.ofReal (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)))) :=
    (ENNReal.continuous_ofReal.comp (continuous_quad_form χ)).continuousAt.tendsto.comp
      (tendsto_liftedRiccatiIter_zero sys d hb hu t)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hN)

/-- Optimal infinite-horizon cost-to-go identity: `V_∞(t, χ) = χᵀ P_t χ`. -/
theorem liftedInfValue_eq_quad [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) (χ : n → ℝ) :
    liftedInfValue sys d t χ = ENNReal.ofReal (χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ)) :=
  le_antisymm
    ((liftedInfValue_le sys d t χ (liftedOptControl sys d t χ)).trans_eq
      (liftedInfCost_liftedOptControl sys d hb hu t χ))
    (le_iInf (ofReal_quad_liftedInfRiccati_le_liftedInfCost sys d hb hu t χ))

end FeedbackAndOptimalPolicy

/-! ### Unlifted Infinite-Horizon Problem and Equivalence -/

section UnliftedEquivalence

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Stage cost at time `k` for the original unlifted infinite-horizon LQR problem. -/
def unliftedStageCost (sys : LtvSystemData n m) (ξ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) : ℝ :=
  let x := Matrix.ltvTrajectory sys.A sys.B ξ u
  x k ⬝ᵥ (sys.Q k *ᵥ x k) + u k ⬝ᵥ (sys.R k *ᵥ u k)

/-- Definitional formula for `unliftedStageCost`. -/
theorem unliftedStageCost_def (sys : LtvSystemData n m) (ξ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    unliftedStageCost sys ξ u k =
      Matrix.ltvTrajectory sys.A sys.B ξ u k ⬝ᵥ
          (sys.Q k *ᵥ Matrix.ltvTrajectory sys.A sys.B ξ u k) +
        u k ⬝ᵥ (sys.R k *ᵥ u k) := by
  rfl

/-- Nonnegativity of every unlifted stage cost. -/
theorem unliftedStageCost_nonneg (sys : LtvSystemData n m) (ξ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    0 ≤ unliftedStageCost sys ξ u k :=
  add_nonneg
    (posSemidef_quad_nonneg' (sys.posSemidef_Q k) _)
    (posSemidef_quad_nonneg' (sys.posDef_R k).posSemidef _)

/-- Infinite-horizon cost of the original unlifted LQR problem, valued in `ENNReal`. -/
def unliftedInfCost (sys : LtvSystemData n m) (ξ : n → ℝ) (u : ℕ → m → ℝ) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (unliftedStageCost sys ξ u k)

/-- Definitional formula for `unliftedInfCost`. -/
theorem unliftedInfCost_def (sys : LtvSystemData n m) (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    unliftedInfCost sys ξ u = ∑' k : ℕ, ENNReal.ofReal (unliftedStageCost sys ξ u k) := by
  rfl

/-- Optimal infinite-horizon value of the original unlifted LQR problem. -/
def unliftedInfValue (sys : LtvSystemData n m) (ξ : n → ℝ) : ENNReal :=
  ⨅ u : ℕ → m → ℝ, unliftedInfCost sys ξ u

/-- Definitional formula for `unliftedInfValue`. -/
theorem unliftedInfValue_def (sys : LtvSystemData n m) (ξ : n → ℝ) :
    unliftedInfValue sys ξ = ⨅ u : ℕ → m → ℝ, unliftedInfCost sys ξ u := by
  rfl

/-- Unlifted control sequence recovered from a lifted control sequence `w` by inverting the
per-block input shift `u_{[dt:d(t+1)-1]} = w_t - R̃_t⁻¹ Δ_tᵀ Ξ_t x̃_t`. -/
def unliftedOfLiftedControl (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ)
    (w : ℕ → Fin d × m → ℝ) (k : ℕ) : m → ℝ :=
  if hd : 0 < d then
    let t := k / d
    let r : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
    let xt := liftedTrajectory sys d 0 ξ w t
    fun j ↦ (w t - (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ xt)))
      (r, j)
  else 0

/-- Block evaluation of `unliftedOfLiftedControl` at `k = d * t + r`. -/
theorem unliftedOfLiftedControl_block (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (w : ℕ → Fin d × m → ℝ) (t : ℕ) (r : Fin d) :
    unliftedOfLiftedControl sys d ξ w (d * t + r.val) =
      fun j ↦ (w t - (liftedR sys d t)⁻¹ *ᵥ
        ((liftedDelta sys d t)ᵀ *ᵥ
          (liftedXi sys d t *ᵥ liftedTrajectory sys d 0 ξ w t))) (r, j) := by
  have hdiv : (d * t + r.val) / d = t := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (d * t + r.val) % d = r.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  dsimp only [unliftedOfLiftedControl]
  simp only [hd, ↓reduceDIte, hdiv, hmod, Fin.eta]

/-- Lifted control sequence obtained from an unlifted control sequence `u` via the per-block
shift `w_t = u_{[dt:d(t+1)-1]} + R̃_t⁻¹ Δ_tᵀ Ξ_t x_{dt}`. -/
def liftedOfUnliftedControl (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ)
    (u : ℕ → m → ℝ) (t : ℕ) : Fin d × m → ℝ :=
  fun p ↦ u (d * t + p.1.val) p.2 +
    ((liftedR sys d t)⁻¹ *ᵥ
      ((liftedDelta sys d t)ᵀ *ᵥ
        (liftedXi sys d t *ᵥ Matrix.ltvTrajectory sys.A sys.B ξ u (d * t)))) p

/-- Evaluation of `liftedOfUnliftedControl` at block `t` and entry `(r, j)`. -/
@[simp] theorem liftedOfUnliftedControl_apply (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ)
    (u : ℕ → m → ℝ) (t : ℕ) (p : Fin d × m) :
    liftedOfUnliftedControl sys d ξ u t p =
      u (d * t + p.1.val) p.2 +
        ((liftedR sys d t)⁻¹ *ᵥ
          ((liftedDelta sys d t)ᵀ *ᵥ
            (liftedXi sys d t *ᵥ Matrix.ltvTrajectory sys.A sys.B ξ u (d * t)))) p := by
  rfl

/-- Sampled-state agreement: the unlifted trajectory under `unliftedOfLiftedControl` agrees with
the lifted trajectory at every block boundary `d * t`. -/
theorem unliftedTrajectory_of_liftedControl (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (w : ℕ → Fin d × m → ℝ) (t : ℕ) :
    Matrix.ltvTrajectory sys.A sys.B ξ (unliftedOfLiftedControl sys d ξ w) (d * t) =
      liftedTrajectory sys d 0 ξ w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Matrix.ltvTrajectory_add_time, ih, liftedTrajectory_succ, Nat.zero_add]
    exact shiftedInput_ltvTrajectory_eq_lifted sys d t (liftedTrajectory sys d 0 ξ w t) (w t)
      (fun r ↦ unliftedOfLiftedControl sys d ξ w (d * t + r))
      (fun r ↦ unliftedOfLiftedControl_block sys d hd ξ w t r)

/-- Exact infinite-horizon cost equality for `unliftedOfLiftedControl`. -/
theorem unliftedInfCost_of_liftedControl (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (w : ℕ → Fin d × m → ℝ) :
    unliftedInfCost sys ξ (unliftedOfLiftedControl sys d ξ w) = liftedInfCost sys d 0 ξ w := by
  rw [unliftedInfCost_def, liftedInfCost_def,
    ennreal_tsum_block hd _ (unliftedStageCost_nonneg sys ξ _)]
  refine tsum_congr fun t ↦ congrArg ENNReal.ofReal ?_
  have hblk := shiftedInput_unlifted_blockCost_eq_lifted sys d t
    (liftedTrajectory sys d 0 ξ w t) (w t)
    (fun r ↦ unliftedOfLiftedControl sys d ξ w (d * t + r))
    (fun r ↦ unliftedOfLiftedControl_block sys d hd ξ w t r)
  dsimp only at hblk
  rw [liftedStageCost_def, Nat.zero_add, ← hblk]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [unliftedStageCost_def, Matrix.ltvTrajectory_add_time,
    unliftedTrajectory_of_liftedControl sys d hd ξ w t]

/-- Sampled-state agreement in the reverse direction: the lifted trajectory under
`liftedOfUnliftedControl` matches the unlifted trajectory at every block boundary `d * t`. -/
theorem liftedTrajectory_of_unliftedControl (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ)
    (u : ℕ → m → ℝ) (t : ℕ) :
    liftedTrajectory sys d 0 ξ (liftedOfUnliftedControl sys d ξ u) t =
      Matrix.ltvTrajectory sys.A sys.B ξ u (d * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [liftedTrajectory_succ, Nat.zero_add, ih, Nat.mul_succ, Matrix.ltvTrajectory_add_time]
    refine (shiftedInput_ltvTrajectory_eq_lifted sys d t
      (Matrix.ltvTrajectory sys.A sys.B ξ u (d * t)) (liftedOfUnliftedControl sys d ξ u t)
      (fun r ↦ u (d * t + r)) (fun r ↦ ?_)).symm
    ext j
    simp [liftedOfUnliftedControl_apply]

/-- Exact infinite-horizon cost equality for `liftedOfUnliftedControl`. -/
theorem liftedInfCost_of_unliftedControl (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    liftedInfCost sys d 0 ξ (liftedOfUnliftedControl sys d ξ u) = unliftedInfCost sys ξ u := by
  rw [unliftedInfCost_def, liftedInfCost_def,
    ennreal_tsum_block hd _ (unliftedStageCost_nonneg sys ξ u)]
  refine tsum_congr fun t ↦ congrArg ENNReal.ofReal ?_
  have hblk := shiftedInput_unlifted_blockCost_eq_lifted sys d t
    (Matrix.ltvTrajectory sys.A sys.B ξ u (d * t)) (liftedOfUnliftedControl sys d ξ u t)
    (fun r ↦ u (d * t + r)) (fun r ↦ by ext j; simp [liftedOfUnliftedControl_apply])
  dsimp only at hblk
  rw [liftedStageCost_def, Nat.zero_add, liftedTrajectory_of_unliftedControl sys d ξ u t, ← hblk]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [unliftedStageCost_def, Matrix.ltvTrajectory_add_time]

/-- Exact equivalence of the original unlifted and $d$-step lifted infinite-horizon optimal
control values. -/
theorem unliftedInfValue_eq_liftedInfValue (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) :
    unliftedInfValue sys ξ = liftedInfValue sys d 0 ξ :=
  le_antisymm
    (le_iInf fun w ↦ (iInf_le (fun u ↦ unliftedInfCost sys ξ u)
      (unliftedOfLiftedControl sys d ξ w)).trans_eq
      (unliftedInfCost_of_liftedControl sys d hd ξ w))
    (le_iInf fun u ↦ (iInf_le (fun w ↦ liftedInfCost sys d 0 ξ w)
      (liftedOfUnliftedControl sys d ξ u)).trans_eq
      (liftedInfCost_of_unliftedControl sys d hd ξ u))

/-- Quadratic value representation for the original unlifted infinite-horizon LQR problem:
`V_orig(ξ) = ξᵀ P_0 ξ`. -/
theorem unliftedInfValue_eq_quad [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (ξ : n → ℝ) :
    unliftedInfValue sys ξ = ENNReal.ofReal (ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ)) := by
  rw [unliftedInfValue_eq_liftedInfValue sys d ((hasUniformLiftedCtrlObs_iff sys d).mp hu).1 ξ,
    liftedInfValue_eq_quad sys d hb hu 0 ξ]

/-- Optimal control sequence for the original unlifted infinite-horizon LQR problem, recovered
from the lifted optimal policy `liftedOptControl`. -/
def unliftedOptControl (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ) : ℕ → m → ℝ :=
  unliftedOfLiftedControl sys d ξ (liftedOptControl sys d 0 ξ)

/-- Definitional formula for `unliftedOptControl`. -/
theorem unliftedOptControl_def (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ) :
    unliftedOptControl sys d ξ = unliftedOfLiftedControl sys d ξ (liftedOptControl sys d 0 ξ) := by
  rfl

/-- Sampled-state identity for `unliftedOptControl`: `x^*(dt) = x̃^*(t)`. -/
theorem unliftedTrajectory_unliftedOptControl (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (t : ℕ) :
    Matrix.ltvTrajectory sys.A sys.B ξ (unliftedOptControl sys d ξ) (d * t) =
      liftedOptTrajectory sys d 0 ξ t := by
  rw [unliftedOptControl_def, unliftedTrajectory_of_liftedControl sys d hd ξ _,
    liftedTrajectory_liftedOptControl]

/-- Explicit block recovery formula for the unlifted optimal control:
`u^*_{dt + r} = (μ^*(t, x̃_t) - R̃_t⁻¹ Δ_tᵀ Ξ_t x̃_t)_r`. -/
theorem unliftedOptControl_block (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d) (ξ : n → ℝ)
    (t : ℕ) (r : Fin d) (j : m) :
    unliftedOptControl sys d ξ (d * t + r.val) j =
      (liftedOptPolicy sys d t (liftedOptTrajectory sys d 0 ξ t) -
        (liftedR sys d t)⁻¹ *ᵥ
          ((liftedDelta sys d t)ᵀ *ᵥ
            (liftedXi sys d t *ᵥ liftedOptTrajectory sys d 0 ξ t))) (r, j) := by
  rw [unliftedOptControl_def, unliftedOfLiftedControl_block sys d hd ξ _ t r,
    liftedTrajectory_liftedOptControl, liftedOptControl_apply, Nat.zero_add]

/-- The recovered unlifted control `unliftedOptControl` achieves the optimal infinite-horizon
cost `ξᵀ P_0 ξ`. -/
theorem unliftedInfCost_unliftedOptControl [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (ξ : n → ℝ) :
    unliftedInfCost sys ξ (unliftedOptControl sys d ξ) =
      ENNReal.ofReal (ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ)) := by
  rw [unliftedOptControl_def,
    unliftedInfCost_of_liftedControl sys d ((hasUniformLiftedCtrlObs_iff sys d).mp hu).1 ξ _,
    liftedInfCost_liftedOptControl sys d hb hu 0 ξ]

end UnliftedEquivalence

/-! ### Part 3: Receding-Horizon Scheme, One-Step Equivalence, and Performance Loss -/

section RecedingHorizonScheme

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Finite-horizon lifted cost with terminal penalty `X`, denoted `L_T(t, χ, w, X)`. -/
def liftedTerminalCost (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (w : ℕ → Fin d × m → ℝ) (X : Matrix n n ℝ) : ℝ :=
  liftedFiniteCost sys d t T χ w +
    liftedTrajectory sys d t χ w T ⬝ᵥ (X *ᵥ liftedTrajectory sys d t χ w T)

/-- Definitional formula for `liftedTerminalCost`. -/
theorem liftedTerminalCost_def (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (w : ℕ → Fin d × m → ℝ) (X : Matrix n n ℝ) :
    liftedTerminalCost sys d t T χ w X =
      liftedFiniteCost sys d t T χ w +
        liftedTrajectory sys d t χ w T ⬝ᵥ (X *ᵥ liftedTrajectory sys d t χ w T) := by
  rfl

/-- Identification of `liftedTerminalCost` with `Matrix.ltvLqrCost`. -/
theorem liftedTerminalCost_eq_ltvLqrCost (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    (w : ℕ → Fin d × m → ℝ) (X : Matrix n n ℝ) :
    liftedTerminalCost sys d t T χ w X =
      Matrix.ltvLqrCost (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k))
        (fun k ↦ liftedQ sys d (t + k)) (fun k ↦ liftedR sys d (t + k)) X T χ w := by
  rfl

/-- Optimal finite-horizon value function `W_T(t, χ, X)` with terminal penalty `X`. -/
def liftedValue (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ) (X : Matrix n n ℝ) : ℝ :=
  sInf (Set.range fun w : ℕ → Fin d × m → ℝ ↦ liftedTerminalCost sys d t T χ w X)

/-- Definitional formula for `liftedValue`. -/
theorem liftedValue_def (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ) (X : Matrix n n ℝ) :
    liftedValue sys d t T χ X =
      sInf (Set.range fun w : ℕ → Fin d × m → ℝ ↦ liftedTerminalCost sys d t T χ w X) := by
  rfl

/-- Optimal finite-horizon control plan minimizing `L_T(t, χ, ·, X)`. -/
def rhOptimalPlan (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ) (X : Matrix n n ℝ) :
    ℕ → Fin d × m → ℝ :=
  Matrix.ltvLqrOptimalControl (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k))
    (fun k ↦ liftedQ sys d (t + k)) (fun k ↦ liftedR sys d (t + k)) X T χ

/-- Definitional formula for `rhOptimalPlan`. -/
theorem rhOptimalPlan_def (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ) (X : Matrix n n ℝ) :
    rhOptimalPlan sys d t T χ X =
      Matrix.ltvLqrOptimalControl (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k))
        (fun k ↦ liftedQ sys d (t + k)) (fun k ↦ liftedR sys d (t + k)) X T χ := by
  rfl

/-- The optimal finite-horizon plan attains the Riccati quadratic cost
`χᵀ (ℛ_t ∘ ⋯ ∘ ℛ_{t + T - 1}(X)) χ`. -/
theorem liftedTerminalCost_rhOptimalPlan (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    liftedTerminalCost sys d t T χ (rhOptimalPlan sys d t T χ X) X =
      χ ⬝ᵥ (liftedRiccatiIter sys d t T X *ᵥ χ) := by
  rw [liftedTerminalCost_eq_ltvLqrCost, rhOptimalPlan_def,
    Matrix.ltvLqrCost_ltvLqrOptimalControl _ _
      (fun k _ ↦ posSemidef_liftedQ sys d (t + k))
      (fun k _ ↦ posDef_liftedR sys d (t + k)) hX χ,
    ← liftedRiccatiIter_eq_ltvRiccatiValue]

/-- Every finite-horizon control plan incurs terminal cost at least
`χᵀ (ℛ_t ∘ ⋯ ∘ ℛ_{t + T - 1}(X)) χ`. -/
theorem quad_liftedRiccatiIter_le_liftedTerminalCost (sys : LtvSystemData n m) (d t T : ℕ)
    (χ : n → ℝ) {X : Matrix n n ℝ} (hX : X.PosSemidef) (w : ℕ → Fin d × m → ℝ) :
    χ ⬝ᵥ (liftedRiccatiIter sys d t T X *ᵥ χ) ≤ liftedTerminalCost sys d t T χ w X := by
  rw [← liftedTerminalCost_rhOptimalPlan sys d t T χ hX, liftedTerminalCost_eq_ltvLqrCost,
    liftedTerminalCost_eq_ltvLqrCost, rhOptimalPlan_def]
  exact Matrix.ltvLqrCost_ltvLqrOptimalControl_le _ _
    (fun k _ ↦ posSemidef_liftedQ sys d (t + k))
    (fun k _ ↦ posDef_liftedR sys d (t + k)) hX χ w

/-- Quadratic form of the finite-horizon value function `W_T(t, χ, X)`. -/
theorem liftedValue_eq_quad (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    liftedValue sys d t T χ X = χ ⬝ᵥ (liftedRiccatiIter sys d t T X *ᵥ χ) := by
  rw [liftedValue_def]
  refine IsLeast.csInf_eq ⟨⟨rhOptimalPlan sys d t T χ X,
    liftedTerminalCost_rhOptimalPlan sys d t T χ hX⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact quad_liftedRiccatiIter_le_liftedTerminalCost sys d t T χ hX w

/-- Uniqueness of the finite-horizon optimal control plan on `0 ≤ k < T`. -/
theorem rhOptimalPlan_unique (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) {w : ℕ → Fin d × m → ℝ}
    (hw : liftedTerminalCost sys d t T χ w X = liftedValue sys d t T χ X) :
    ∀ k < T, w k = rhOptimalPlan sys d t T χ X k := by
  rw [liftedValue_eq_quad sys d t T χ hX,
    ← liftedTerminalCost_rhOptimalPlan sys d t T χ hX,
    liftedTerminalCost_eq_ltvLqrCost, liftedTerminalCost_eq_ltvLqrCost, rhOptimalPlan_def] at hw
  exact (Matrix.ltvLqrCost_eq_optimal_iff _ _
    (fun k _ ↦ posSemidef_liftedQ sys d (t + k))
    (fun k _ ↦ posDef_liftedR sys d (t + k)) hX χ w).mp hw

/-- Exact recovery of the infinite-horizon value when the terminal penalty equals `P_{t + T}`:
`W_T(t, χ, P_{t + T}) = χᵀ P_t χ`. -/
theorem liftedValue_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t T : ℕ) (χ : n → ℝ) :
    liftedValue sys d t T χ (liftedInfRiccati sys d (t + T)) =
      χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ) := by
  rw [liftedValue_eq_quad sys d t T χ (posSemidef_liftedInfRiccati sys d hb hu (t + T)),
    ← liftedInfRiccati_eq_riccatiIter sys d hb hu t T]

/-- `ENNReal`-valued recovery identity: `ENNReal.ofReal (W_T(t, χ, P_{t + T})) = V_∞(t, χ)`. -/
theorem ofReal_liftedValue_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t T : ℕ) (χ : n → ℝ) :
    ENNReal.ofReal (liftedValue sys d t T χ (liftedInfRiccati sys d (t + T))) =
      liftedInfValue sys d t χ := by
  rw [liftedValue_liftedInfRiccati sys d hb hu t T χ, liftedInfValue_eq_quad sys d hb hu t χ]

/-- First-step receding-horizon state-feedback policy `μ^{RH}_0(t, χ)`. -/
def rhPolicy0 (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ) (X : Matrix n n ℝ) :
    Fin d × m → ℝ :=
  rhOptimalPlan sys d t T χ X 0

/-- Definitional formula for `rhPolicy0`. -/
theorem rhPolicy0_def (sys : LtvSystemData n m) (d t T : ℕ) (χ : n → ℝ) (X : Matrix n n ℝ) :
    rhPolicy0 sys d t T χ X = rhOptimalPlan sys d t T χ X 0 := by
  rfl

/-- One-step lookahead LQR feedback gain determined by next-step cost-to-go matrix `Xnext`. -/
def oneStepGain (sys : LtvSystemData n m) (d t : ℕ) (Xnext : Matrix n n ℝ) :
    Matrix (Fin d × m) n ℝ :=
  Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t) Xnext

/-- Definitional formula for `oneStepGain`. -/
theorem oneStepGain_def (sys : LtvSystemData n m) (d t : ℕ) (Xnext : Matrix n n ℝ) :
    oneStepGain sys d t Xnext =
      Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t) Xnext := by
  rfl

/-- One-step lookahead linear state-feedback policy `-(K_t(Xnext) *ᵥ χ)`. -/
def oneStepPolicy (sys : LtvSystemData n m) (d t : ℕ) (Xnext : Matrix n n ℝ) (χ : n → ℝ) :
    Fin d × m → ℝ :=
  -(oneStepGain sys d t Xnext *ᵥ χ)

/-- Definitional formula for `oneStepPolicy`. -/
theorem oneStepPolicy_def (sys : LtvSystemData n m) (d t : ℕ) (Xnext : Matrix n n ℝ)
    (χ : n → ℝ) :
    oneStepPolicy sys d t Xnext χ = -(oneStepGain sys d t Xnext *ᵥ χ) := by
  rfl

private lemma ltvRiccatiValue_succ_one_eq_liftedRiccatiIter (sys : LtvSystemData n m)
    (d t T' : ℕ) (X : Matrix n n ℝ) :
    Matrix.ltvRiccatiValue (fun k ↦ liftedA sys d (t + k)) (fun k ↦ liftedB sys d (t + k))
        (fun k ↦ liftedQ sys d (t + k)) (fun k ↦ liftedR sys d (t + k)) X (T' + 1) 1 =
      liftedRiccatiIter sys d (t + 1) T' X := by
  rw [liftedRiccatiIter_eq_ltvRiccatiValue]
  let A₁ := fun k ↦ liftedA sys d (t + 1 + k)
  let B₁ := fun k ↦ liftedB sys d (t + 1 + k)
  let Q₁ := fun k ↦ liftedQ sys d (t + 1 + k)
  let R₁ := fun k ↦ liftedR sys d (t + 1 + k)
  let A₂ := fun k ↦ liftedA sys d (t + k)
  let B₂ := fun k ↦ liftedB sys d (t + k)
  let Q₂ := fun k ↦ liftedQ sys d (t + k)
  let R₂ := fun k ↦ liftedR sys d (t + k)
  have hshift : ∀ M : ℕ, M ≤ T' →
      Matrix.ltvRiccatiValue A₂ B₂ Q₂ R₂ X (T' + 1) (T' + 1 - M) =
        Matrix.ltvRiccatiValue A₁ B₁ Q₁ R₁ X T' (T' - M) := by
    intro M hMT
    induction M with
    | zero => simp
    | succ M ih =>
      have hk₁ : T' - (M + 1) < T' := by omega
      have hk₂ : T' + 1 - (M + 1) < T' + 1 := by omega
      rw [Matrix.ltvRiccatiValue_lt _ _ _ _ _ hk₁, Matrix.ltvRiccatiValue_lt _ _ _ _ _ hk₂]
      have hstep1 : T' - (M + 1) + 1 = T' - M := by omega
      have hstep2 : T' + 1 - (M + 1) + 1 = T' + 1 - M := by omega
      rw [hstep1, hstep2, ih (Nat.le_of_lt (Nat.lt_of_succ_le hMT))]
      have hidx : t + (T' + 1 - (M + 1)) = t + 1 + (T' - (M + 1)) := by omega
      simp only [A₁, B₁, Q₁, R₁, A₂, B₂, Q₂, R₂, hidx]
  simpa only [Nat.sub_self, show T' + 1 - T' = 1 by omega] using hshift T' le_rfl

/-- One-step policy equivalence: for `0 < T`, the receding-horizon first-step policy equals the
one-step lookahead policy with `(T - 1)`-step Riccati terminal matrix. -/
theorem rhPolicy0_eq_oneStepPolicy (sys : LtvSystemData n m) (d t : ℕ) {T : ℕ} (hT : 0 < T)
    (χ : n → ℝ) (X : Matrix n n ℝ) :
    rhPolicy0 sys d t T χ X =
      oneStepPolicy sys d t (liftedRiccatiIter sys d (t + 1) (T - 1) X) χ := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [rhPolicy0_def, rhOptimalPlan_def,
    Matrix.ltvLqrOptimalControl_of_lt _ _ _ _ _ _ _ (Nat.succ_pos T'),
    Matrix.ltvLqrOptimalTrajectory_zero, Matrix.ltvLqrGain_def, oneStepPolicy_def,
    oneStepGain_def, Nat.add_zero, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.zero_add,
    ltvRiccatiValue_succ_one_eq_liftedRiccatiIter]

/-- Closed-loop lifted trajectory generated by the `T`-step receding-horizon policy with terminal
penalty sequence `X`. -/
def rhClosedLoopTrajectory (sys : LtvSystemData n m) (d T : ℕ) (X : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) : ℕ → n → ℝ
  | 0 => ξ
  | t + 1 =>
      let xt := rhClosedLoopTrajectory sys d T X ξ t
      liftedA sys d t *ᵥ xt + liftedB sys d t *ᵥ rhPolicy0 sys d t T xt (X (t + T))

/-- Initial state of `rhClosedLoopTrajectory`. -/
@[simp] theorem rhClosedLoopTrajectory_zero (sys : LtvSystemData n m) (d T : ℕ)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    rhClosedLoopTrajectory sys d T X ξ 0 = ξ := by
  rfl

/-- One-step evolution of `rhClosedLoopTrajectory`. -/
@[simp] theorem rhClosedLoopTrajectory_succ (sys : LtvSystemData n m) (d T : ℕ)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) (t : ℕ) :
    rhClosedLoopTrajectory sys d T X ξ (t + 1) =
      liftedA sys d t *ᵥ rhClosedLoopTrajectory sys d T X ξ t +
        liftedB sys d t *ᵥ
          rhPolicy0 sys d t T (rhClosedLoopTrajectory sys d T X ξ t) (X (t + T)) := by
  rfl

/-- Closed-loop lifted control sequence generated by the `T`-step receding-horizon scheme. -/
def rhClosedLoopControl (sys : LtvSystemData n m) (d T : ℕ) (X : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) (t : ℕ) : Fin d × m → ℝ :=
  rhPolicy0 sys d t T (rhClosedLoopTrajectory sys d T X ξ t) (X (t + T))

/-- Definitional formula for `rhClosedLoopControl`. -/
theorem rhClosedLoopControl_def (sys : LtvSystemData n m) (d T : ℕ) (X : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) (t : ℕ) :
    rhClosedLoopControl sys d T X ξ t =
      rhPolicy0 sys d t T (rhClosedLoopTrajectory sys d T X ξ t) (X (t + T)) := by
  rfl

/-- The open-loop lifted trajectory under `rhClosedLoopControl` equals
`rhClosedLoopTrajectory`. -/
theorem liftedTrajectory_rhClosedLoopControl (sys : LtvSystemData n m) (d T : ℕ)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    liftedTrajectory sys d 0 ξ (rhClosedLoopControl sys d T X ξ) =
      rhClosedLoopTrajectory sys d T X ξ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [liftedTrajectory_succ, Nat.zero_add, ih, rhClosedLoopControl_def,
      rhClosedLoopTrajectory_succ]

/-- Closed-loop lifted state trajectory under the one-step lookahead scheme with sequence `Xhat`. -/
def oneStepClosedLoopTrajectory (sys : LtvSystemData n m) (d : ℕ) (Xhat : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) : ℕ → n → ℝ :=
  liftedFeedbackTrajectory sys d 0 (fun t ↦ oneStepGain sys d t (Xhat (t + 1))) ξ

/-- Definitional formula for `oneStepClosedLoopTrajectory`. -/
theorem oneStepClosedLoopTrajectory_def (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    oneStepClosedLoopTrajectory sys d Xhat ξ =
      liftedFeedbackTrajectory sys d 0 (fun t ↦ oneStepGain sys d t (Xhat (t + 1))) ξ := by
  rfl

/-- Initial state of `oneStepClosedLoopTrajectory`. -/
@[simp] theorem oneStepClosedLoopTrajectory_zero (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    oneStepClosedLoopTrajectory sys d Xhat ξ 0 = ξ := by
  rfl

/-- One-step evolution of `oneStepClosedLoopTrajectory`. -/
@[simp] theorem oneStepClosedLoopTrajectory_succ (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (ξ : n → ℝ) (t : ℕ) :
    oneStepClosedLoopTrajectory sys d Xhat ξ (t + 1) =
      liftedA sys d t *ᵥ oneStepClosedLoopTrajectory sys d Xhat ξ t +
        liftedB sys d t *ᵥ
          oneStepPolicy sys d t (Xhat (t + 1)) (oneStepClosedLoopTrajectory sys d Xhat ξ t) := by
  rw [oneStepClosedLoopTrajectory_def, liftedFeedbackTrajectory_succ, Nat.zero_add,
    oneStepPolicy_def]

/-- Closed-loop lifted control sequence under the one-step lookahead scheme with sequence `Xhat`. -/
def oneStepClosedLoopControl (sys : LtvSystemData n m) (d : ℕ) (Xhat : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) : ℕ → Fin d × m → ℝ :=
  liftedFeedbackControl sys d 0 (fun t ↦ oneStepGain sys d t (Xhat (t + 1))) ξ

/-- Definitional formula for `oneStepClosedLoopControl`. -/
theorem oneStepClosedLoopControl_def (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    oneStepClosedLoopControl sys d Xhat ξ =
      liftedFeedbackControl sys d 0 (fun t ↦ oneStepGain sys d t (Xhat (t + 1))) ξ := by
  rfl

/-- Evaluation of `oneStepClosedLoopControl` via `oneStepPolicy`. -/
theorem oneStepClosedLoopControl_apply (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (ξ : n → ℝ) (t : ℕ) :
    oneStepClosedLoopControl sys d Xhat ξ t =
      oneStepPolicy sys d t (Xhat (t + 1)) (oneStepClosedLoopTrajectory sys d Xhat ξ t) := by
  rw [oneStepClosedLoopControl_def, liftedFeedbackControl_def, Nat.zero_add, oneStepPolicy_def,
    oneStepClosedLoopTrajectory_def]

/-- Closed-loop trajectory equivalence between the `T`-step receding-horizon scheme and the
one-step lookahead scheme with `Xhat_s = ℛ_s ∘ ⋯ ∘ ℛ_{s + T - 2}(X_{s + T - 1})`. -/
theorem rhClosedLoopTrajectory_eq_oneStep (sys : LtvSystemData n m) (d : ℕ) {T : ℕ} (hT : 0 < T)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    let Xhat : ℕ → Matrix n n ℝ :=
      fun s ↦ liftedRiccatiIter sys d s (T - 1) (X (s + (T - 1)))
    rhClosedLoopTrajectory sys d T X ξ = oneStepClosedLoopTrajectory sys d Xhat ξ := by
  intro Xhat
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rhClosedLoopTrajectory_succ, oneStepClosedLoopTrajectory_succ, ih,
      rhPolicy0_eq_oneStepPolicy sys d t hT]
    have hidx : t + 1 + (T - 1) = t + T := by omega
    simp only [Xhat, hidx]

/-- Closed-loop control equivalence between the `T`-step receding-horizon scheme and the
one-step lookahead scheme. -/
theorem rhClosedLoopControl_eq_oneStep (sys : LtvSystemData n m) (d : ℕ) {T : ℕ} (hT : 0 < T)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    let Xhat : ℕ → Matrix n n ℝ :=
      fun s ↦ liftedRiccatiIter sys d s (T - 1) (X (s + (T - 1)))
    rhClosedLoopControl sys d T X ξ = oneStepClosedLoopControl sys d Xhat ξ := by
  intro Xhat
  funext t
  rw [rhClosedLoopControl_def, oneStepClosedLoopControl_apply,
    rhClosedLoopTrajectory_eq_oneStep sys d hT X ξ, rhPolicy0_eq_oneStepPolicy sys d t hT]
  have hidx : t + 1 + (T - 1) = t + T := by omega
  simp only [Xhat, hidx]

/-- Sampled-data unlifted control sequence corresponding to the `T`-step receding-horizon
scheme. -/
def rhUnliftedControl (sys : LtvSystemData n m) (d T : ℕ) (X : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) : ℕ → m → ℝ :=
  unliftedOfLiftedControl sys d ξ (rhClosedLoopControl sys d T X ξ)

/-- Definitional formula for `rhUnliftedControl`. -/
theorem rhUnliftedControl_def (sys : LtvSystemData n m) (d T : ℕ) (X : ℕ → Matrix n n ℝ)
    (ξ : n → ℝ) :
    rhUnliftedControl sys d T X ξ =
      unliftedOfLiftedControl sys d ξ (rhClosedLoopControl sys d T X ξ) := by
  rfl

/-- Sampled-state identity for the unlifted receding-horizon implementation:
`x_{d t} = x̃^{RH}_t`. -/
theorem rhUnliftedTrajectory_eq (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d) (T : ℕ)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) (t : ℕ) :
    Matrix.ltvTrajectory sys.A sys.B ξ (rhUnliftedControl sys d T X ξ) (d * t) =
      rhClosedLoopTrajectory sys d T X ξ t := by
  rw [rhUnliftedControl_def, unliftedTrajectory_of_liftedControl sys d hd ξ _,
    liftedTrajectory_rhClosedLoopControl]

/-- Explicit block formula for the sampled-data unlifted receding-horizon control:
`u_{dt + r} = (μ^{RH}_0(t, x_{dt}) - R̃_t⁻¹ Δ_tᵀ Ξ_t x_{dt})_r`. -/
theorem rhUnliftedControl_block (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d) (T : ℕ)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) (t : ℕ) (r : Fin d) (j : m) :
    let x := Matrix.ltvTrajectory sys.A sys.B ξ (rhUnliftedControl sys d T X ξ)
    rhUnliftedControl sys d T X ξ (d * t + r.val) j =
      (rhPolicy0 sys d t T (x (d * t)) (X (t + T)) -
        (liftedR sys d t)⁻¹ *ᵥ
          ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ x (d * t)))) (r, j) := by
  intro x
  rw [rhUnliftedControl_def, unliftedOfLiftedControl_block sys d hd ξ _ t r,
    liftedTrajectory_rhClosedLoopControl, rhClosedLoopControl_def]
  have hx : x (d * t) = rhClosedLoopTrajectory sys d T X ξ t :=
    rhUnliftedTrajectory_eq sys d hd T X ξ t
  rw [hx]

/-- Exact infinite-horizon cost equality between the sampled-data unlifted receding-horizon
control and the lifted receding-horizon control. -/
theorem unliftedInfCost_rhUnliftedControl (sys : LtvSystemData n m) (d : ℕ) (hd : 0 < d) (T : ℕ)
    (X : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    unliftedInfCost sys ξ (rhUnliftedControl sys d T X ξ) =
      liftedInfCost sys d 0 ξ (rhClosedLoopControl sys d T X ξ) :=
  unliftedInfCost_of_liftedControl sys d hd ξ (rhClosedLoopControl sys d T X ξ)

/-- Infinite-horizon performance loss `β(ξ) = J(0, ξ, u) - V_∞(0, ξ)` valued in `ENNReal`. -/
def perfLoss (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ) (u : ℕ → Fin d × m → ℝ) : ENNReal :=
  liftedInfCost sys d 0 ξ u - liftedInfValue sys d 0 ξ

/-- Definitional formula for `perfLoss`. -/
theorem perfLoss_def (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ) (u : ℕ → Fin d × m → ℝ) :
    perfLoss sys d ξ u = liftedInfCost sys d 0 ξ u - liftedInfValue sys d 0 ξ := by
  rfl

/-- Real-valued infinite-horizon performance loss `β(ξ) = ∑' k, c_k - ξᵀ P_0 ξ`. -/
def perfLossReal (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ) (u : ℕ → Fin d × m → ℝ) : ℝ :=
  (∑' k : ℕ, liftedStageCost sys d 0 ξ u k) - ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ)

/-- Definitional formula for `perfLossReal`. -/
theorem perfLossReal_def (sys : LtvSystemData n m) (d : ℕ) (ξ : n → ℝ) (u : ℕ → Fin d × m → ℝ) :
    perfLossReal sys d ξ u =
      (∑' k : ℕ, liftedStageCost sys d 0 ξ u k) - ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ) := by
  rfl

/-- Characterization of `perfLoss` as the excess cost over `liftedOptControl`. -/
theorem perfLoss_eq_sub_liftedOptControl [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (ξ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) :
    perfLoss sys d ξ u =
      liftedInfCost sys d 0 ξ u - liftedInfCost sys d 0 ξ (liftedOptControl sys d 0 ξ) := by
  rw [perfLoss_def, liftedInfValue_eq_quad sys d hb hu 0 ξ,
    liftedInfCost_liftedOptControl sys d hb hu 0 ξ]

/-- Nonnegativity of `perfLossReal` for every control sequence with summable stage costs. -/
theorem perfLossReal_nonneg [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (ξ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (hsum : Summable (liftedStageCost sys d 0 ξ u)) :
    0 ≤ perfLossReal sys d ξ u := by
  have hle := ofReal_quad_liftedInfRiccati_le_liftedInfCost sys d hb hu 0 ξ u
  rw [liftedInfCost_eq_ofReal_tsum sys d 0 ξ u hsum,
    ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (liftedStageCost_nonneg sys d 0 ξ u))] at hle
  rw [perfLossReal_def]
  linarith

/-- Identification of `perfLoss` with `ENNReal.ofReal (perfLossReal ...)` when stage costs are
summable. -/
theorem perfLoss_eq_ofReal_perfLossReal [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (ξ : n → ℝ)
    (u : ℕ → Fin d × m → ℝ) (hsum : Summable (liftedStageCost sys d 0 ξ u)) :
    perfLoss sys d ξ u = ENNReal.ofReal (perfLossReal sys d ξ u) := by
  rw [perfLoss_def, perfLossReal_def, liftedInfCost_eq_ofReal_tsum sys d 0 ξ u hsum,
    liftedInfValue_eq_quad sys d hb hu 0 ξ,
    ENNReal.ofReal_sub _ (posSemidef_quad_nonneg' (posSemidef_liftedInfRiccati sys d hb hu 0) ξ)]

end RecedingHorizonScheme

end

end Papers.arxiv_2305_06010

end

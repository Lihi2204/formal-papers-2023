module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v1), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2303_08540.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Causal Trajectory Rollout, Uniqueness, Smoothness, and Horizon Cost

This module formalizes Section 2.2, Section 2.3.1, and the finite-horizon BIBO boundedness
property from Section 3.5 of Zagorowska et al. (`arXiv:2303.08540v1`) under standard Lean axioms:
causal closed-loop state and control trajectory rollout, uniqueness of trajectories satisfying the
initial condition, dynamics, and feedback policy, memoryless state-rollout equivalence, $C^1$
smoothness, finite-horizon boundedness, and $C^1$ regularity of the horizon cost.

## Main declarations

- Causal rollout and uniqueness: `RobustControlProblem.rolloutStateHist`,
  `RobustControlProblem.trajectorySet`, `RobustControlProblem.trajectorySet_def`,
  `RobustControlProblem.mem_trajectorySet_iff`, `RobustControlProblem.rolloutStates`,
  `RobustControlProblem.rolloutControls`, `RobustControlProblem.rollout`,
  `RobustControlProblem.rollout_def`, `RobustControlProblem.rollout_x_zero`,
  `RobustControlProblem.rollout_u_apply`, `RobustControlProblem.rollout_x_succ`,
  `RobustControlProblem.rollout_mem_trajectorySet`,
  `RobustControlProblem.mem_trajectorySet_iff_eq_rollout`,
  `RobustControlProblem.trajectorySet_eq_singleton`,
  `RobustControlProblem.rollout_x_eq_stateRollout_of_memoryless`.
- Regularity and finite-horizon boundedness:
  `RobustControlProblem.IsC1Problem.contDiff_rollout`,
  `RobustControlProblem.IsC1Problem.continuous_rollout`,
  `RobustControlProblem.HasBoundedTrajectories`,
  `RobustControlProblem.HasUniformBoundedTrajectories`, `RobustControlProblem.IsBIBOBounded`,
  `RobustControlProblem.HasUniformBoundedTrajectories.hasBoundedTrajectories`,
  `RobustControlProblem.IsC1Problem.hasUniformBoundedTrajectories`,
  `RobustControlProblem.IsC1Problem.hasBoundedTrajectories`,
  `RobustControlProblem.IsC1Problem.isBIBOBounded`.
- Horizon objective and stage constraints: `RobustControlProblem.horizonCost`,
  `RobustControlProblem.horizonCost_def`, `RobustControlProblem.AllStageConstraintsNonpos`,
  `RobustControlProblem.allStageConstraintsNonpos_def`,
  `RobustControlProblem.allStageConstraintsNonpos_iff`,
  `RobustControlProblem.IsC1Problem.contDiff_horizonCost`,
  `RobustControlProblem.IsC1Problem.contDiff_evalHorizonCost`.
-/

public section

namespace Papers.arxiv_2303_08540

open PaperLib Set
open scoped BigOperators Topology

namespace RobustControlProblem

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-! ### 1. Causal Trajectory Rollout and Uniqueness -/

/-- Causal stage-by-stage state history $(x_0, \dots, x_m)$ rolled out up to stage $m \le N$. -/
def rolloutStateHist (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    ∀ m : ℕ, m ≤ N → StateHistory m n_x
  | 0, _ => WithLp.toLp 2 fun _ : Fin 1 ↦ P.initState
  | m + 1, hm1 =>
    let hist := P.rolloutStateHist qr sc m (Nat.le_of_succ_le hm1)
    let k : Fin N := ⟨m, hm1⟩
    let u_m := P.policy k hist (policyPrefix qr.q k) qr.r
    let x_next := P.dynamics k (hist (Fin.last m)) u_m (sc.w k) sc.d
    WithLp.toLp 2 fun i : Fin (m + 2) ↦
      if hi : i.1 < m + 1 then hist ⟨i.1, hi⟩ else x_next

section Rollout

variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Set-builder trajectory set $\mathbf{z}(\mathbf{q}, r, \mathbf{w}, d)$ of all $(\mathbf{x},
\mathbf{u})$ satisfying the initial condition, dynamics, and causal feedback policy. -/
def trajectorySet (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    Set (SystemTraj N n_x n_u) :=
  {z | z.x 0 = P.initState ∧
    (∀ k : Fin N, z.x k.succ = P.dynamics k (z.x k.castSucc) (z.u k) (sc.w k) sc.d) ∧
    (∀ k : Fin N, z.u k = P.policy k (statePrefix z.x k) (policyPrefix qr.q k) qr.r)}

/-- Definitional unfolding of `RobustControlProblem.trajectorySet`. -/
theorem trajectorySet_def (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    P.trajectorySet qr sc =
      {z | z.x 0 = P.initState ∧
        (∀ k : Fin N, z.x k.succ = P.dynamics k (z.x k.castSucc) (z.u k) (sc.w k) sc.d) ∧
        (∀ k : Fin N, z.u k = P.policy k (statePrefix z.x k) (policyPrefix qr.q k) qr.r)} := by
  unfold trajectorySet; rfl

/-- Membership characterization for `RobustControlProblem.trajectorySet`. -/
theorem mem_trajectorySet_iff {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
    {qr : PolicyParam N n_q n_r} {sc : Scenario N n_w n_d} {z : SystemTraj N n_x n_u} :
    z ∈ P.trajectorySet qr sc ↔
      z.x 0 = P.initState ∧
        (∀ k : Fin N, z.x k.succ = P.dynamics k (z.x k.castSucc) (z.u k) (sc.w k) sc.d) ∧
        (∀ k : Fin N, z.u k = P.policy k (statePrefix z.x k) (policyPrefix qr.q k) qr.r) := by
  rw [trajectorySet_def]; exact Iff.rfl

private lemma rolloutStateHist_apply_le (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ N) (hm₂ : m₂ ≤ N) (hle : m₁ ≤ m₂) (i : Fin (m₁ + 1)) :
    P.rolloutStateHist qr sc m₂ hm₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hle)⟩ =
      P.rolloutStateHist qr sc m₁ hm₁ i := by
  induction m₂ with
  | zero =>
    have hm₁0 : m₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hm₁0; rfl
  | succ m₂ ih =>
    rcases Nat.of_le_succ hle with hle' | rfl
    · have hi_lt : i.1 < m₂ + 1 := Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hle')
      simp only [rolloutStateHist, hi_lt, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm₂) hle'
    · rfl

/-- Causal state trajectory $\mathbf{x} = (x_0, \dots, x_N)$ generated by `qr` and `sc`. -/
def rolloutStates (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) : StateTraj N n_x :=
  P.rolloutStateHist qr sc N le_rfl

private lemma statePrefix_rolloutStates (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d)
    (k : Fin N) :
    statePrefix (P.rolloutStates qr sc) k = P.rolloutStateHist qr sc k.1 k.2.le :=
  PiLp.ext fun i ↦ P.rolloutStateHist_apply_le qr sc k.2.le le_rfl k.2.le i

/-- Causal control trajectory $\mathbf{u} = (u_0, \dots, u_{N-1})$ generated along `rolloutStates`.
-/
def rolloutControls (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) : ControlTraj N n_u :=
  WithLp.toLp 2 fun k : Fin N ↦
    P.policy k (statePrefix (P.rolloutStates qr sc) k) (policyPrefix qr.q k) qr.r

/-- Unique causal system trajectory $\mathbf{z}(\mathbf{q}, r, \mathbf{w}, d) = (\mathbf{x},
\mathbf{u})$. -/
def rollout (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) : SystemTraj N n_x n_u :=
  SystemTraj.mk' (P.rolloutStates qr sc) (P.rolloutControls qr sc)

/-- Definitional unfolding of `RobustControlProblem.rollout`. -/
theorem rollout_def (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    P.rollout qr sc = SystemTraj.mk' (P.rolloutStates qr sc) (P.rolloutControls qr sc) := by
  unfold rollout; rfl

/-- Initial state identity $(P.\mathrm{rollout}\ qr\ sc).\mathrm{x}\ 0 = P.\mathrm{initState}$. -/
@[simp, grind =]
theorem rollout_x_zero (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    (P.rollout qr sc).x 0 = P.initState := by
  have h := P.rolloutStateHist_apply_le qr sc (Nat.zero_le N) le_rfl (Nat.zero_le N) 0
  simpa [rollout, rolloutStates, rolloutStateHist] using h

/-- Stagewise control evaluation along `P.rollout qr sc`. -/
@[simp, grind =]
theorem rollout_u_apply (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) (k : Fin N) :
    (P.rollout qr sc).u k =
      P.policy k (statePrefix (P.rollout qr sc).x k) (policyPrefix qr.q k) qr.r := by
  unfold rollout rolloutControls rolloutStates; rfl

/-- Stagewise state transition identity along `P.rollout qr sc`. -/
@[simp, grind =]
theorem rollout_x_succ (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) (k : Fin N) :
    (P.rollout qr sc).x k.succ =
      P.dynamics k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k) (sc.w k) sc.d := by
  have h1 := P.rolloutStateHist_apply_le qr sc k.2 le_rfl k.2 (Fin.last (k.1 + 1))
  have h2 := P.rolloutStateHist_apply_le qr sc k.2.le le_rfl k.2.le (Fin.last k.1)
  have hpref := P.statePrefix_rolloutStates qr sc k
  change P.rolloutStateHist qr sc N le_rfl k.succ =
    P.dynamics k (P.rolloutStateHist qr sc N le_rfl k.castSucc)
      (P.policy k (statePrefix (P.rolloutStates qr sc) k) (policyPrefix qr.q k) qr.r)
      (sc.w k) sc.d
  have hs : k.succ = ⟨(Fin.last (k.1 + 1)).1,
      Nat.lt_of_lt_of_le (Fin.last (k.1 + 1)).2 (Nat.succ_le_succ k.2)⟩ := rfl
  have hc : k.castSucc = ⟨(Fin.last k.1).1,
      Nat.lt_of_lt_of_le (Fin.last k.1).2 (Nat.succ_le_succ k.2.le)⟩ := rfl
  rw [hs, hc, h1, h2, hpref]
  simp [rolloutStateHist]

/-- `P.rollout qr sc` belongs to `P.trajectorySet qr sc`. -/
theorem rollout_mem_trajectorySet (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    P.rollout qr sc ∈ P.trajectorySet qr sc :=
  ⟨P.rollout_x_zero qr sc, P.rollout_x_succ qr sc, P.rollout_u_apply qr sc⟩

/-- Causal uniqueness: $\mathbf{z} \in P.\mathrm{trajectorySet}\ qr\ sc \leftrightarrow
\mathbf{z} = P.\mathrm{rollout}\ qr\ sc$. -/
theorem mem_trajectorySet_iff_eq_rollout (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d)
    (z : SystemTraj N n_x n_u) :
    z ∈ P.trajectorySet qr sc ↔ z = P.rollout qr sc := by
  refine ⟨fun ⟨hx0, hdyn, hpol⟩ ↦ ?_, fun h ↦ h ▸ P.rollout_mem_trajectorySet qr sc⟩
  have hx_eq : ∀ m : ℕ, ∀ hm : m ≤ N,
      z.x ⟨m, Nat.lt_succ_of_le hm⟩ = (P.rollout qr sc).x ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | m
      · exact hx0.trans (P.rollout_x_zero qr sc).symm
      · let k : Fin N := ⟨m, hm⟩
        have hpref : statePrefix z.x k = statePrefix (P.rollout qr sc).x k :=
          PiLp.ext fun i ↦ ih i.1 i.2 (Nat.le_trans (Nat.le_of_lt_succ i.2) k.2.le)
        have hu_k : z.u k = (P.rollout qr sc).u k := by rw [hpol k, rollout_u_apply, hpref]
        have hx_k : z.x k.castSucc = (P.rollout qr sc).x k.castSucc :=
          ih m (Nat.lt_succ_self m) k.2.le
        change z.x k.succ = (P.rollout qr sc).x k.succ
        rw [hdyn k, rollout_x_succ, hx_k, hu_k]
  have hx_all : z.x = (P.rollout qr sc).x :=
    PiLp.ext fun k ↦ hx_eq k.1 (Nat.le_of_lt_succ k.2)
  have hu_all : z.u = (P.rollout qr sc).u :=
    PiLp.ext fun k ↦ by rw [hpol k, rollout_u_apply, hx_all]
  exact SystemTraj.ext hx_all hu_all

/-- The set-builder trajectory set $\mathbf{z}(\mathbf{q}, r, \mathbf{w}, d)$ equals the singleton
`{P.rollout qr sc}`. -/
@[simp]
theorem trajectorySet_eq_singleton (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) :
    P.trajectorySet qr sc = {P.rollout qr sc} := by
  ext z; simp [P.mem_trajectorySet_iff_eq_rollout qr sc z]

/-- Closed-loop bridge to `Dynamics.stateRollout` for memoryless policies
$u_k = \pi_{0,k}(x_k, q_k, r)$ over $0 \le k \le N$. -/
theorem rollout_x_eq_stateRollout_of_memoryless
    (π₀ : Fin N → Vec n_x → Vec n_q → Vec n_r → Vec n_u)
    (hmem : ∀ (k : Fin N) (xh : StateHistory k.1 n_x) (qh : PolicyHistory k.1 n_q) (r : Vec n_r),
      P.policy k xh qh r = π₀ k (xh (Fin.last k.1)) (qh (Fin.last k.1)) r)
    (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d) {k : ℕ} (hk : k ≤ N) :
    (P.rollout qr sc).x ⟨k, Nat.lt_succ_of_le hk⟩ =
      Dynamics.stateRollout
        (fun t x w ↦ if ht : t < N then
            P.dynamics ⟨t, ht⟩ x (π₀ ⟨t, ht⟩ x (qr.q ⟨t, ht⟩) qr.r) w sc.d else x)
        P.initState (fun t ↦ if ht : t < N then sc.w ⟨t, ht⟩ else 0) k := by
  let xSeq : ℕ → Vec n_x := fun t ↦
    if ht : t ≤ N then (P.rollout qr sc).x ⟨t, Nat.lt_succ_of_le ht⟩ else 0
  have h := Dynamics.eq_stateRollout_of_lt
    (f := fun t x w ↦ if ht : t < N then
        P.dynamics ⟨t, ht⟩ x (π₀ ⟨t, ht⟩ x (qr.q ⟨t, ht⟩) qr.r) w sc.d else x)
    (x₀ := P.initState) (u := fun t ↦ if ht : t < N then sc.w ⟨t, ht⟩ else 0)
    (x := xSeq) (T := N) (by simp [xSeq])
    (fun t ht ↦ by
      let kt : Fin N := ⟨t, ht⟩
      have ht1 : t + 1 ≤ N := ht; have ht_le : t ≤ N := ht.le
      simp only [xSeq, ht1, ht_le, ht, ↓reduceDIte]
      have hpol := P.rollout_u_apply qr sc kt
      rw [hmem] at hpol
      simpa [kt, hpol] using P.rollout_x_succ qr sc kt) hk
  simpa [xSeq, hk] using h

end Rollout

/-! ### 2. $C^1$ Smoothness and Finite-Horizon Boundedness -/

namespace IsC1Problem

section RolloutSmooth
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

private lemma contDiff_rolloutStateHist (hC1 : P.IsC1Problem) :
    ∀ (m : ℕ) (hm : m ≤ N),
      ContDiff ℝ 1 (fun p : WithLp 2 (PolicyParam N n_q n_r × Scenario N n_w n_d) ↦
        P.rolloutStateHist p.ofLp.1 p.ofLp.2 m hm) := by
  intro m
  induction m with
  | zero => exact fun _ ↦ contDiff_const
  | succ m ih =>
    intro hm1
    let k : Fin N := ⟨m, hm1⟩
    let E := WithLp 2 (PolicyParam N n_q n_r × Scenario N n_w n_d)
    have hhist := ih (Nat.le_of_succ_le hm1)
    have hqr : ContDiff ℝ 1 (fun p : E ↦ p.ofLp.1) := contDiff_withLp_fst
    have hsc : ContDiff ℝ 1 (fun p : E ↦ p.ofLp.2) := contDiff_withLp_snd
    have hqh : ContDiff ℝ 1 (fun p : E ↦ policyPrefix p.ofLp.1.q k) :=
      (contDiff_policyPrefix k).comp (PolicyParam.contDiff_q.comp hqr)
    have hr : ContDiff ℝ 1 (fun p : E ↦ p.ofLp.1.r) := PolicyParam.contDiff_r.comp hqr
    have hu := hC1.contDiff_policy_comp k hhist hqh hr
    have hxm := (contDiff_piLp_apply 2 (i := Fin.last m)).comp hhist
    have hwk := (contDiff_piLp_apply 2 (i := k)).comp (Scenario.contDiff_w.comp hsc)
    have hd := Scenario.contDiff_d.comp hsc
    have hxnext := hC1.contDiff_dynamics_comp k hxm hu hwk hd
    refine contDiff_piLp' 2 fun i ↦ ?_
    by_cases hi : i.1 < m + 1
    · have hfun : (fun p : E ↦ P.rolloutStateHist p.ofLp.1 p.ofLp.2 (m + 1) hm1 i) =
          fun p : E ↦ P.rolloutStateHist p.ofLp.1 p.ofLp.2 m (Nat.le_of_succ_le hm1) ⟨i.1, hi⟩ :=
        funext fun p ↦ by simp only [rolloutStateHist, hi, ↓reduceDIte]
      rw [hfun]
      exact (contDiff_piLp_apply 2 (i := (⟨i.1, hi⟩ : Fin (m + 1)))).comp hhist
    · have hfun : (fun p : E ↦ P.rolloutStateHist p.ofLp.1 p.ofLp.2 (m + 1) hm1 i) =
          fun p : E ↦ P.dynamics k
            (P.rolloutStateHist p.ofLp.1 p.ofLp.2 m (Nat.le_of_succ_le hm1) (Fin.last m))
            (P.policy k (P.rolloutStateHist p.ofLp.1 p.ofLp.2 m (Nat.le_of_succ_le hm1))
              (policyPrefix p.ofLp.1.q k) p.ofLp.1.r) (p.ofLp.2.w k) p.ofLp.2.d :=
        funext fun p ↦ by simp only [rolloutStateHist, hi, ↓reduceDIte]; rfl
      rw [hfun]
      exact hxnext

/-- Under `P.IsC1Problem`, `(qr, sc) ↦ P.rollout qr sc` is jointly $C^1$ on `WithLp 2`. -/
theorem contDiff_rollout (hC1 : P.IsC1Problem) :
    ContDiff ℝ 1 (fun p : WithLp 2 (PolicyParam N n_q n_r × Scenario N n_w n_d) ↦
      P.rollout p.ofLp.1 p.ofLp.2) := by
  have hx := hC1.contDiff_rolloutStateHist N le_rfl
  have hqr : ContDiff ℝ 1
      (fun p : WithLp 2 (PolicyParam N n_q n_r × Scenario N n_w n_d) ↦ p.ofLp.1) :=
    contDiff_withLp_fst
  have hu : ContDiff ℝ 1
      (fun p : WithLp 2 (PolicyParam N n_q n_r × Scenario N n_w n_d) ↦
        P.rolloutControls p.ofLp.1 p.ofLp.2) :=
    contDiff_piLp' 2 fun k ↦
      hC1.contDiff_policy_comp k ((contDiff_statePrefix k).comp hx)
        ((contDiff_policyPrefix k).comp (PolicyParam.contDiff_q.comp hqr))
        (PolicyParam.contDiff_r.comp hqr)
  exact contDiff_withLp_prodMk hx hu

/-- Under `P.IsC1Problem`, `(qr, sc) ↦ P.rollout qr sc` is jointly continuous. -/
theorem continuous_rollout (hC1 : P.IsC1Problem) :
    Continuous (fun p : PolicyParam N n_q n_r × Scenario N n_w n_d ↦ P.rollout p.1 p.2) :=
  hC1.contDiff_rollout.continuous.comp (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

end RolloutSmooth
end IsC1Problem

section Boundedness
variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Pointwise finite-horizon trajectory boundedness over $\mathbb{W}^N \times \mathbb{D}$. -/
def HasBoundedTrajectories : Prop :=
  ∀ (qr : PolicyParam N n_q n_r) (sc : Scenario N n_w n_d),
    sc ∈ P.uncertaintySet → ∃ ς_z : ℝ, ‖P.rollout qr sc‖ ≤ ς_z

/-- Uniform finite-horizon trajectory boundedness over $\mathbb{W}^N \times \mathbb{D}$. -/
def HasUniformBoundedTrajectories : Prop :=
  ∀ qr : PolicyParam N n_q n_r, ∃ ς_z ≥ 0, ∀ sc ∈ P.uncertaintySet, ‖P.rollout qr sc‖ ≤ ς_z

/-- Finite-horizon Euclidean BIBO boundedness over $\|(\mathbf{w}, d)\|_2 \le \varsigma_w$. -/
def IsBIBOBounded (qr : PolicyParam N n_q n_r) : Prop :=
  ∀ ς_w > 0, ∃ ς_z > 0, ∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z

end Boundedness

/-- `HasUniformBoundedTrajectories` implies `HasBoundedTrajectories`. -/
theorem HasUniformBoundedTrajectories.hasBoundedTrajectories
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
    (h : P.HasUniformBoundedTrajectories) : P.HasBoundedTrajectories := by
  intro qr sc hsc; obtain ⟨ς_z, _, hbound⟩ := h qr; exact ⟨ς_z, hbound sc hsc⟩

/-- Under $C^1$ problem data and compact nonempty uncertainty sets, rolled-out trajectories are
uniformly bounded over $\mathbb{W}^N \times \mathbb{D}$ for every policy parameter `qr`. -/
theorem IsC1Problem.hasUniformBoundedTrajectories
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
    (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty) : P.HasUniformBoundedTrajectories := by
  intro qr
  have hcont : Continuous (fun sc : Scenario N n_w n_d ↦ ‖P.rollout qr sc‖) :=
    continuous_norm.comp (hC1.continuous_rollout.comp (continuous_const.prodMk continuous_id))
  obtain ⟨sc₀, _, hmax⟩ :=
    hU.isCompact_uncertaintySet.exists_isMaxOn hU.nonempty_uncertaintySet hcont.continuousOn
  exact ⟨‖P.rollout qr sc₀‖, norm_nonneg _, fun sc hsc ↦ isMaxOn_iff.1 hmax sc hsc⟩

/-- Under $C^1$ data and compact nonempty uncertainty, `P.HasBoundedTrajectories` holds. -/
theorem IsC1Problem.hasBoundedTrajectories
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
    (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty) : P.HasBoundedTrajectories :=
  (hC1.hasUniformBoundedTrajectories hU).hasBoundedTrajectories

/-- Under $C^1$ problem data, every `qr` satisfies finite-horizon BIBO boundedness. -/
theorem IsC1Problem.isBIBOBounded {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
    (hC1 : P.IsC1Problem) (qr : PolicyParam N n_q n_r) : P.IsBIBOBounded qr := by
  intro ς_w hς_w
  let B : Set (Scenario N n_w n_d) := Metric.closedBall 0 ς_w
  have hcont : Continuous (fun sc : Scenario N n_w n_d ↦ ‖P.rollout qr sc‖) :=
    continuous_norm.comp (hC1.continuous_rollout.comp (continuous_const.prodMk continuous_id))
  obtain ⟨sc₀, _, hmax⟩ := (isCompact_closedBall (0 : Scenario N n_w n_d) ς_w).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hς_w.le⟩ hcont.continuousOn
  refine ⟨max 1 ‖P.rollout qr sc₀‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun sc hsc ↦ ?_⟩
  exact (isMaxOn_iff.1 hmax sc (by simpa [B, dist_zero_right] using hsc)).trans (le_max_right _ _)

/-! ### 3. Horizon Cost and Stage Constraint Regularity -/

section ObjectiveDefs
variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Horizon cost $J_N(\mathbf{x}, \mathbf{u}, \mathbf{w}, d) = J_f(x_N, \mathbf{w}, d) +
\sum_{k=0}^{N-1} \ell_k(x_k, u_k, w_k, d)$. -/
def horizonCost (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) : ℝ :=
  P.terminalCost (z.x (Fin.last N)) sc.w sc.d +
    ∑ k : Fin N, P.stageCost k (z.x k.castSucc) (z.u k) (sc.w k) sc.d

/-- Definitional unfolding of `RobustControlProblem.horizonCost`. -/
theorem horizonCost_def (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) :
    P.horizonCost z sc = P.terminalCost (z.x (Fin.last N)) sc.w sc.d +
      ∑ k : Fin N, P.stageCost k (z.x k.castSucc) (z.u k) (sc.w k) sc.d := by
  unfold horizonCost; rfl

/-- Componentwise stage constraint satisfaction $g_k(x_k, u_k, w_k, d)_h \le 0$ for all $k, h$. -/
def AllStageConstraintsNonpos (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) : Prop :=
  ∀ (k : Fin N) (h : Fin n_g), P.stageConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d h ≤ 0

/-- Definitional unfolding of `RobustControlProblem.AllStageConstraintsNonpos`. -/
theorem allStageConstraintsNonpos_def (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) :
    P.AllStageConstraintsNonpos z sc = ∀ (k : Fin N) (h : Fin n_g),
      P.stageConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d h ≤ 0 := by
  unfold AllStageConstraintsNonpos; rfl

end ObjectiveDefs

section ObjectiveSmooth
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

/-- Characterization of `RobustControlProblem.AllStageConstraintsNonpos`. -/
@[simp, grind =]
theorem allStageConstraintsNonpos_iff {z : SystemTraj N n_x n_u}
    {sc : Scenario N n_w n_d} : P.AllStageConstraintsNonpos z sc ↔ ∀ (k : Fin N) (h : Fin n_g),
      P.stageConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d h ≤ 0 := by
  rw [allStageConstraintsNonpos_def]

/-- Under `P.IsC1Problem`, `(z, sc) ↦ P.horizonCost z sc` is jointly $C^1$ on `WithLp 2`. -/
theorem IsC1Problem.contDiff_horizonCost (hC1 : P.IsC1Problem) :
    ContDiff ℝ 1 (fun p : WithLp 2 (SystemTraj N n_x n_u × Scenario N n_w n_d) ↦
      P.horizonCost p.ofLp.1 p.ofLp.2) := by
  let E := WithLp 2 (SystemTraj N n_x n_u × Scenario N n_w n_d)
  have hz : ContDiff ℝ 1 (fun p : E ↦ p.ofLp.1) := contDiff_withLp_fst
  have hsc : ContDiff ℝ 1 (fun p : E ↦ p.ofLp.2) := contDiff_withLp_snd
  have hterm := hC1.contDiff_terminalCost_comp
    ((contDiff_piLp_apply 2 (i := Fin.last N)).comp (SystemTraj.contDiff_x.comp hz))
    (Scenario.contDiff_w.comp hsc) (Scenario.contDiff_d.comp hsc)
  exact hterm.add <| ContDiff.sum fun k _ ↦ hC1.contDiff_stageCost_comp k
    ((contDiff_piLp_apply 2 (i := k.castSucc)).comp (SystemTraj.contDiff_x.comp hz))
    ((contDiff_piLp_apply 2 (i := k)).comp (SystemTraj.contDiff_u.comp hz))
    ((contDiff_piLp_apply 2 (i := k)).comp (Scenario.contDiff_w.comp hsc))
    (Scenario.contDiff_d.comp hsc)

/-- Under `P.IsC1Problem`, `(qr, sc) ↦ P.horizonCost (P.rollout qr sc) sc` is jointly $C^1$. -/
theorem IsC1Problem.contDiff_evalHorizonCost (hC1 : P.IsC1Problem) :
    ContDiff ℝ 1 (fun p : WithLp 2 (PolicyParam N n_q n_r × Scenario N n_w n_d) ↦
      P.horizonCost (P.rollout p.ofLp.1 p.ofLp.2) p.ofLp.2) :=
  hC1.contDiff_horizonCost.comp (contDiff_withLp_prodMk hC1.contDiff_rollout contDiff_withLp_snd)

end ObjectiveSmooth

end RobustControlProblem

end Papers.arxiv_2303_08540

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Meggendorfer, "Correct Approximation
   of Stationary Distributions", arXiv:2301.08137 (v1), https://arxiv.org/abs/2301.08137v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08137.StationaryDecomposition

/-!
# Dynamic Partial-Exploration Stationary Distribution Framework

This module formalizes Section 4.1 (`4_sampling.tex`, lines 21–108) and Appendices B.1–B.2
(`9_appendix.tex`, lines 108–207) of Tobias Meggendorfer, *Correct Approximation of Stationary
Distributions* (`arXiv:2301.08137v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08137.FrameworkState`, `frameworkInit`, `bsccDistErr`, `reachErr`,
  `frameworkLoopGap`, `FrameworkCallbacks`, `frameworkStep`, `frameworkRun`, `frameworkRunUntil`:
  state, error quantities, and step/loop semantics of Algorithm 3 (`alg:framework`).
* `Papers.arxiv_2301_08137.frameworkOutputLiteral`, `frameworkOutput`,
  `frameworkOutputNoUpperReach`: literal printed output rule, repaired partial-exploration output
  rule (`u(s) = 1 - L` outside `B_n`), and upper-bound-free variant (`4_sampling.tex` Remark).
* `Papers.arxiv_2301_08137.errata1Kernel`, `frameworkOutputLiteral_not_sound`: counterexample
  for every `ε > 0` showing that setting `u(s) = 0` on `S \ B_n` violates `π^∞(s) ≤ u(s)` when an
  unexplored BSCC has positive reachability `≤ ε`.
* `Papers.arxiv_2301_08137.framework_correct`, `frameworkLiteral_correct_of_all_bsccs`,
  `frameworkNoUpperReach_correct`: Theorem 3 (`stm:framework_correct`), full-BSCC specialization,
  and upper-bound-free remark.
* `Papers.arxiv_2301_08137.classicalCallbacks`, `isSoundFrameworkCallbacks_classical`,
  `classicalCallbacks_terminates_in_one_step`: exact linear-algebra classical instantiation.
* `Papers.arxiv_2301_08137.framework_termination`, `framework_termination_ae`: Theorem 4
  (`stm:framework_termination`) in deterministic and almost-sure forms.

## Source correspondence & errata

* `4_sampling.tex` lines 21–108 (`alg:framework`, `stm:framework_correct`, Remark).
* `9_appendix.tex` lines 108–207 (`app:proof:framework_correct`, `stm:framework_termination`).
* In `4_sampling.tex` line 62 (`line:framework:result_zero_states`) and `9_appendix.tex`
  lines 136–138, Algorithm 3 assigns `u(s) ← 0` to all `s ∈ S \ B_n`. When `B_n` omits a BSCC `R`
  with `0 < Pr_{M, s₀}[◇R] ≤ ε`, the stopping condition holds yet `π^∞(s) > 0 = u(s)` for `s ∈ R`
  (`frameworkOutputLiteral_not_sound`). Assigning `u(s) ← 1 - L` on `S \ B_n` (`frameworkOutput`)
  restores soundness and `ε`-precision (`framework_correct`).
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Algorithm 3 (`alg:framework`): State, Errors, Steps, and Outputs -/

section FrameworkDefs

/-- Mutable state of Algorithm 3 (`alg:framework`) at a given iteration: explored BSCCs `B_n`,
reachability lower/upper bounds `(lReach, uReach)`, and intra-BSCC stationary distribution bounds
`(lDist, uDist)`. -/
structure FrameworkState (S : Type*) where
  /-- Currently discovered BSCCs $\mathcal{B}_n$. -/
  exploredBsccs : Finset (Finset S)
  /-- Lower bounds $l^{\Diamond R}_n(s)$ on reaching BSCC `R` from `s`. -/
  lReach : Finset S → S → ℝ
  /-- Upper bounds $u^{\Diamond R}_n(s)$ on reaching BSCC `R` from `s`. -/
  uReach : Finset S → S → ℝ
  /-- Lower bounds $l^R_n(s)$ on the stationary distribution $\pi^\infty_R(s)$. -/
  lDist : Finset S → S → ℝ
  /-- Upper bounds $u^R_n(s)$ on the stationary distribution $\pi^\infty_R(s)$. -/
  uDist : Finset S → S → ℝ

/-- Initial state of Algorithm 3 (`line:framework:init`): empty $\mathcal{B}_1 = \emptyset$ and
trivial `[0, 1]` bounds everywhere. -/
def frameworkInit (S : Type*) : FrameworkState S where
  exploredBsccs := ∅
  lReach := fun _ _ ↦ 0
  uReach := fun _ _ ↦ 1
  lDist := fun _ _ ↦ 0
  uDist := fun _ _ ↦ 1

@[simp, grind =] theorem frameworkInit_exploredBsccs (S : Type*) :
    (frameworkInit S).exploredBsccs = ∅ := by rfl
@[simp, grind =] theorem frameworkInit_lReach (S : Type*) (R : Finset S) (s : S) :
    (frameworkInit S).lReach R s = 0 := by rfl
@[simp, grind =] theorem frameworkInit_uReach (S : Type*) (R : Finset S) (s : S) :
    (frameworkInit S).uReach R s = 1 := by rfl
@[simp, grind =] theorem frameworkInit_lDist (S : Type*) (R : Finset S) (s : S) :
    (frameworkInit S).lDist R s = 0 := by rfl
@[simp, grind =] theorem frameworkInit_uDist (S : Type*) (R : Finset S) (s : S) :
    (frameworkInit S).uDist R s = 1 := by rfl

/-- Intra-BSCC stationary distribution error $\mathsf{err}^R_n = \max_{s \in R} (u^R_n(s) -
l^R_n(s))$ (`4_sampling.tex` line 139, `9_appendix.tex` lines 151 & 166). -/
noncomputable def bsccDistErr {S : Type*} (st : FrameworkState S) (R : Finset S) : ℝ :=
  if hR : R.Nonempty then R.sup' hR (fun s ↦ st.uDist R s - st.lDist R s) else 0

theorem bsccDistErr_def {S : Type*} (st : FrameworkState S) (R : Finset S) :
    bsccDistErr st R =
      if hR : R.Nonempty then R.sup' hR (fun s ↦ st.uDist R s - st.lDist R s) else 0 := by rfl

theorem bsccDistErr_of_nonempty {S : Type*} (st : FrameworkState S) {R : Finset S}
    (hR : R.Nonempty) :
    bsccDistErr st R = R.sup' hR (fun s ↦ st.uDist R s - st.lDist R s) := by simp [bsccDistErr, hR]

theorem bsccDistErr_of_not_nonempty {S : Type*} (st : FrameworkState S) {R : Finset S}
    (hR : ¬ R.Nonempty) : bsccDistErr st R = 0 := by simp [bsccDistErr, hR]

theorem sub_le_bsccDistErr {S : Type*} (st : FrameworkState S) {R : Finset S} {s : S}
    (hs : s ∈ R) : st.uDist R s - st.lDist R s ≤ bsccDistErr st R := by
  rw [bsccDistErr_of_nonempty st ⟨s, hs⟩]
  exact Finset.le_sup' (fun x ↦ st.uDist R x - st.lDist R x) hs

theorem bsccDistErr_nonneg {S : Type*} (st : FrameworkState S) {R : Finset S}
    (hle : ∀ s ∈ R, st.lDist R s ≤ st.uDist R s) : 0 ≤ bsccDistErr st R := by
  by_cases hR : R.Nonempty
  · obtain ⟨s, hs⟩ := hR; exact (sub_nonneg.mpr (hle s hs)).trans (sub_le_bsccDistErr st hs)
  · simp [bsccDistErr, hR]

/-- Full-state-space maximum $\max_{s \in S} (u^R_n(s) - l^R_n(s))$ printed in `4_sampling.tex`
line 39. -/
noncomputable def fullSpaceDistErr {S : Type*} [Fintype S] [Nonempty S]
    (st : FrameworkState S) (R : Finset S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ st.uDist R s - st.lDist R s)

theorem bsccDistErr_le_fullSpaceDistErr {S : Type*} [Fintype S] [Nonempty S]
    (st : FrameworkState S) {R : Finset S} (hR : R.Nonempty) :
    bsccDistErr st R ≤ fullSpaceDistErr st R := by
  rw [bsccDistErr_of_nonempty st hR]
  exact Finset.sup'_le hR _ fun s _ ↦
    Finset.le_sup' (fun x ↦ st.uDist R x - st.lDist R x) (Finset.mem_univ s)

theorem fullSpaceDistErr_eq_bsccDistErr_of_zero_outside {S : Type*} [Fintype S] [Nonempty S]
    (st : FrameworkState S) {R : Finset S} (hR : R.Nonempty)
    (hle : ∀ s ∈ R, st.lDist R s ≤ st.uDist R s)
    (hzero : ∀ s ∉ R, st.lDist R s = 0 ∧ st.uDist R s = 0) :
    fullSpaceDistErr st R = bsccDistErr st R := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_)
    (bsccDistErr_le_fullSpaceDistErr st hR)
  by_cases hs : s ∈ R
  · exact sub_le_bsccDistErr st hs
  · rw [(hzero s hs).1, (hzero s hs).2, sub_self]; exact bsccDistErr_nonneg st hle

/-- Reachability error bound $\mathsf{err}^{\Diamond R}_n(s) = u^{\Diamond R}_n(s) -
l^{\Diamond R}_n(s)$ (`4_sampling.tex` line 139). -/
def reachErr {S : Type*} (st : FrameworkState S) (R : Finset S) (s : S) : ℝ :=
  st.uReach R s - st.lReach R s

@[simp, grind =] theorem reachErr_apply {S : Type*} (st : FrameworkState S) (R : Finset S)
    (s : S) : reachErr st R s = st.uReach R s - st.lReach R s := by rfl

/-- Loop gap expression of Algorithm 3 (`line:framework:loop`):
$(1 - \sum_{R \in \mathcal{B}_n} l^{\Diamond R}_n(s_0)) + \sum_{R \in \mathcal{B}_n}
l^{\Diamond R}_n(s_0) \cdot \mathsf{err}^R_n$. The loop continues while `frameworkLoopGap > ε`. -/
noncomputable def frameworkLoopGap {S : Type*} (st : FrameworkState S) (s₀ : S) : ℝ :=
  (1 - ∑ R ∈ st.exploredBsccs, st.lReach R s₀) +
    ∑ R ∈ st.exploredBsccs, st.lReach R s₀ * bsccDistErr st R

theorem frameworkLoopGap_def {S : Type*} (st : FrameworkState S) (s₀ : S) :
    frameworkLoopGap st s₀ = (1 - ∑ R ∈ st.exploredBsccs, st.lReach R s₀) +
      ∑ R ∈ st.exploredBsccs, st.lReach R s₀ * bsccDistErr st R := by rfl

/-- Template callbacks parametrizing Algorithm 3 (`alg:framework`): `UpdateBSCCs`,
`SelectDistributionUpdates`, `RefineDistribution`, `SelectReachUpdates`, and `RefineReach`. -/
structure FrameworkCallbacks (S : Type*) where
  /-- Discovers explored BSCCs $\mathcal{B}_{n+1}$ (`line:framework:bscc_explore`). -/
  updateBsccs : ℕ → FrameworkState S → Finset (Finset S)
  /-- Selects explored BSCCs whose stationary distribution bounds are refined. -/
  selectDistUpdates : ℕ → FrameworkState S → Finset (Finset S) → Finset (Finset S)
  /-- Refines stationary distribution bounds `(l^R, u^R)` for BSCC `R`. -/
  refineDist : ℕ → FrameworkState S → Finset S → (S → ℝ) × (S → ℝ)
  /-- Selects explored BSCCs whose reachability bounds are refined. -/
  selectReachUpdates : ℕ → FrameworkState S → Finset (Finset S) → Finset (Finset S)
  /-- Refines reachability bounds `(l^{◇R}, u^{◇R})` for BSCC `R`. -/
  refineReach : ℕ → FrameworkState S → Finset S → (S → ℝ) × (S → ℝ)

/-- BSCC discovery sub-step of Algorithm 3 (`lines 42–47`): updates `exploredBsccs` to `B_next`
and sets trivial reachability bounds `l^{◇R}(s) = 1` and `u^{◇∘}(s) = 0` (`∘ ≠ R`) on newly
discovered BSCCs `R ∈ B_next \ st.exploredBsccs`. -/
noncomputable def frameworkExploreStep {S : Type*} (B_next : Finset (Finset S))
    (st : FrameworkState S) : FrameworkState S := by
  classical
  exact
    { exploredBsccs := B_next
      lReach := fun R s ↦ if (R ∈ B_next ∧ R ∉ st.exploredBsccs) ∧ s ∈ R then 1 else st.lReach R s
      uReach := fun R s ↦
        if ∃ R' ∈ B_next, R' ∉ st.exploredBsccs ∧ R' ≠ R ∧ s ∈ R' then 0 else st.uReach R s
      lDist := st.lDist
      uDist := st.uDist }

@[simp] theorem frameworkExploreStep_exploredBsccs {S : Type*} (B_next : Finset (Finset S))
    (st : FrameworkState S) : (frameworkExploreStep B_next st).exploredBsccs = B_next := by rfl

@[simp] theorem frameworkExploreStep_lDist {S : Type*} (B_next : Finset (Finset S))
    (st : FrameworkState S) : (frameworkExploreStep B_next st).lDist = st.lDist := by rfl

@[simp] theorem frameworkExploreStep_uDist {S : Type*} (B_next : Finset (Finset S))
    (st : FrameworkState S) : (frameworkExploreStep B_next st).uDist = st.uDist := by rfl

theorem frameworkExploreStep_lReach_def {S : Type*} (B_next : Finset (Finset S))
    (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable ((R ∈ B_next ∧ R ∉ st.exploredBsccs) ∧ s ∈ R)] :
    (frameworkExploreStep B_next st).lReach R s =
      if (R ∈ B_next ∧ R ∉ st.exploredBsccs) ∧ s ∈ R then 1 else st.lReach R s := by
  unfold frameworkExploreStep; dsimp only; congr

theorem frameworkExploreStep_uReach_def {S : Type*} (B_next : Finset (Finset S))
    (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (∃ R' ∈ B_next, R' ∉ st.exploredBsccs ∧ R' ≠ R ∧ s ∈ R')] :
    (frameworkExploreStep B_next st).uReach R s =
      if ∃ R' ∈ B_next, R' ∉ st.exploredBsccs ∧ R' ≠ R ∧ s ∈ R' then 0 else st.uReach R s := by
  unfold frameworkExploreStep; dsimp only; congr

/-- Distribution-refinement sub-step of Algorithm 3 (`lines 48–50`). -/
noncomputable def frameworkDistStep {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : FrameworkState S := by
  classical
  exact { st with
    lDist := fun R s ↦ if R ∈ cb.selectDistUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs then
      (cb.refineDist n st R).1 s else st.lDist R s
    uDist := fun R s ↦ if R ∈ cb.selectDistUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs then
      (cb.refineDist n st R).2 s else st.uDist R s }

@[simp] theorem frameworkDistStep_exploredBsccs {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkDistStep cb n st).exploredBsccs = st.exploredBsccs := by rfl
@[simp] theorem frameworkDistStep_lReach {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkDistStep cb n st).lReach = st.lReach := by rfl
@[simp] theorem frameworkDistStep_uReach {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkDistStep cb n st).uReach = st.uReach := by rfl

theorem frameworkDistStep_lDist_def {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (R ∈ cb.selectDistUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs)] :
    (frameworkDistStep cb n st).lDist R s =
      if R ∈ cb.selectDistUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs then
        (cb.refineDist n st R).1 s else st.lDist R s := by
  unfold frameworkDistStep; dsimp only; congr

theorem frameworkDistStep_uDist_def {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (R ∈ cb.selectDistUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs)] :
    (frameworkDistStep cb n st).uDist R s =
      if R ∈ cb.selectDistUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs then
        (cb.refineDist n st R).2 s else st.uDist R s := by
  unfold frameworkDistStep; dsimp only; congr

/-- Reachability-refinement sub-step of Algorithm 3 (`lines 51–53`). -/
noncomputable def frameworkReachStep {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : FrameworkState S := by
  classical
  exact { st with
    lReach := fun R s ↦ if R ∈ cb.selectReachUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs
      then (cb.refineReach n st R).1 s else st.lReach R s
    uReach := fun R s ↦ if R ∈ cb.selectReachUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs
      then (cb.refineReach n st R).2 s else st.uReach R s }

@[simp] theorem frameworkReachStep_exploredBsccs {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkReachStep cb n st).exploredBsccs = st.exploredBsccs := by
  rfl
@[simp] theorem frameworkReachStep_lDist {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkReachStep cb n st).lDist = st.lDist := by rfl
@[simp] theorem frameworkReachStep_uDist {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkReachStep cb n st).uDist = st.uDist := by rfl

theorem frameworkReachStep_lReach_def {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (R ∈ cb.selectReachUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs)] :
    (frameworkReachStep cb n st).lReach R s =
      if R ∈ cb.selectReachUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs then
        (cb.refineReach n st R).1 s else st.lReach R s := by
  unfold frameworkReachStep; dsimp only; congr

theorem frameworkReachStep_uReach_def {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) (R : Finset S) (s : S)
    [Decidable (R ∈ cb.selectReachUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs)] :
    (frameworkReachStep cb n st).uReach R s =
      if R ∈ cb.selectReachUpdates n st st.exploredBsccs ∧ R ∈ st.exploredBsccs then
        (cb.refineReach n st R).2 s else st.uReach R s := by
  unfold frameworkReachStep; dsimp only; congr

/-- Full body of one iteration of Algorithm 3 (`lines 42–55`). -/
noncomputable def frameworkStep {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : FrameworkState S :=
  frameworkReachStep cb n (frameworkDistStep cb n (frameworkExploreStep (cb.updateBsccs n st) st))

theorem frameworkStep_def {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : frameworkStep cb n st =
      frameworkReachStep cb n
        (frameworkDistStep cb n (frameworkExploreStep (cb.updateBsccs n st) st)) := by rfl

@[simp] theorem frameworkStep_exploredBsccs {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ)
    (st : FrameworkState S) : (frameworkStep cb n st).exploredBsccs = cb.updateBsccs n st := by rfl

/-- Unstopped execution stream of Algorithm 3 starting from `frameworkInit S`. -/
noncomputable def frameworkRun {S : Type*} (cb : FrameworkCallbacks S) : ℕ → FrameworkState S
  | 0 => frameworkInit S
  | n + 1 => frameworkStep cb n (frameworkRun cb n)

@[simp, grind =] theorem frameworkRun_zero {S : Type*} (cb : FrameworkCallbacks S) :
    frameworkRun cb 0 = frameworkInit S := by rfl
@[simp, grind =] theorem frameworkRun_succ {S : Type*} (cb : FrameworkCallbacks S) (n : ℕ) :
    frameworkRun cb (n + 1) = frameworkStep cb n (frameworkRun cb n) := by rfl

/-- Stopped while-loop execution of Algorithm 3 (`line:framework:loop`): advances while
`frameworkLoopGap st s₀ > ε` and freezes as soon as `frameworkLoopGap st s₀ ≤ ε`. -/
noncomputable def frameworkRunUntil {S : Type*} (cb : FrameworkCallbacks S) (s₀ : S) (ε : ℝ) :
    ℕ → FrameworkState S
  | 0 => frameworkInit S
  | n + 1 =>
      let st := frameworkRunUntil cb s₀ ε n
      if frameworkLoopGap st s₀ > ε then frameworkStep cb n st else st

@[simp] theorem frameworkRunUntil_zero {S : Type*} (cb : FrameworkCallbacks S) (s₀ : S) (ε : ℝ) :
    frameworkRunUntil cb s₀ ε 0 = frameworkInit S := by rfl

theorem frameworkRunUntil_succ {S : Type*} (cb : FrameworkCallbacks S) (s₀ : S) (ε : ℝ) (n : ℕ) :
    frameworkRunUntil cb s₀ ε (n + 1) =
      if frameworkLoopGap (frameworkRunUntil cb s₀ ε n) s₀ > ε then
        frameworkStep cb n (frameworkRunUntil cb s₀ ε n)
      else frameworkRunUntil cb s₀ ε n := by rfl

theorem frameworkRunUntil_eq_frameworkRun_of_gt {S : Type*} (cb : FrameworkCallbacks S) (s₀ : S)
    (ε : ℝ) {n : ℕ} (hgt : ∀ k < n, frameworkLoopGap (frameworkRun cb k) s₀ > ε) :
    frameworkRunUntil cb s₀ ε n = frameworkRun cb n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih fun k hk ↦ hgt k (Nat.lt_succ_of_lt hk)
    rw [frameworkRunUntil_succ, hprev]
    simp only [hgt n (Nat.lt_succ_self n), ↓reduceIte, frameworkRun_succ]

theorem frameworkRunUntil_eq_at_stop {S : Type*} (cb : FrameworkCallbacks S) (s₀ : S) (ε : ℝ)
    {n₀ : ℕ} (hgt : ∀ k < n₀, frameworkLoopGap (frameworkRun cb k) s₀ > ε)
    (hle : frameworkLoopGap (frameworkRun cb n₀) s₀ ≤ ε) :
    ∀ m ≥ n₀, frameworkRunUntil cb s₀ ε m = frameworkRun cb n₀ := by
  intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => simp [frameworkRunUntil_eq_frameworkRun_of_gt cb s₀ ε hgt]
  | succ d ih =>
    rw [Nat.add_succ, frameworkRunUntil_succ, ih]
    simp only [not_lt.mpr hle, ↓reduceIte]

/-- Literal output computation printed in Algorithm 3 (`lines 57–64`), which assigns `l(s) = 0` and
`u(s) = 0` on `s ∈ S \ B_n`. -/
noncomputable def frameworkOutputLiteral {S : Type*} (st : FrameworkState S) (s₀ : S) :
    (S → ℝ) × (S → ℝ) := by
  classical
  let L := ∑ R ∈ st.exploredBsccs, st.lReach R s₀
  exact
    ( fun s ↦
        if h : ∃ R ∈ st.exploredBsccs, s ∈ R then
          let R := Classical.choose h
          st.lReach R s₀ * st.lDist R s
        else 0,
      fun s ↦
        if h : ∃ R ∈ st.exploredBsccs, s ∈ R then
          let R := Classical.choose h
          min (st.uReach R s₀) (1 - L + st.lReach R s₀) * st.uDist R s
        else 0 )

/-- Repaired output computation of Algorithm 3 (`lines 57–64`), assigning `l(s) = 0` and
`u(s) = 1 - L` on `s ∈ S \ B_n` so unexplored BSCCs with reachability `≤ 1 - L ≤ ε` remain
soundly enclosed. -/
noncomputable def frameworkOutput {S : Type*} (st : FrameworkState S) (s₀ : S) :
    (S → ℝ) × (S → ℝ) := by
  classical
  let L := ∑ R ∈ st.exploredBsccs, st.lReach R s₀
  exact
    ( fun s ↦
        if h : ∃ R ∈ st.exploredBsccs, s ∈ R then
          let R := Classical.choose h
          st.lReach R s₀ * st.lDist R s
        else 0,
      fun s ↦
        if h : ∃ R ∈ st.exploredBsccs, s ∈ R then
          let R := Classical.choose h
          min (st.uReach R s₀) (1 - L + st.lReach R s₀) * st.uDist R s
        else 1 - L )

/-- Upper-bound-free output computation (`4_sampling.tex` Remark, lines 90–94), replacing
`min(u^{◇R}(s₀), 1 - L + l^{◇R}(s₀))` by `1 - L + l^{◇R}(s₀)` without reading `uReach`. -/
noncomputable def frameworkOutputNoUpperReach {S : Type*} (st : FrameworkState S) (s₀ : S) :
    (S → ℝ) × (S → ℝ) := by
  classical
  let L := ∑ R ∈ st.exploredBsccs, st.lReach R s₀
  exact
    ( fun s ↦
        if h : ∃ R ∈ st.exploredBsccs, s ∈ R then
          let R := Classical.choose h
          st.lReach R s₀ * st.lDist R s
        else 0,
      fun s ↦
        if h : ∃ R ∈ st.exploredBsccs, s ∈ R then
          let R := Classical.choose h
          (1 - L + st.lReach R s₀) * st.uDist R s
        else 1 - L )

theorem frameworkOutput_of_notMem {S : Type*} (st : FrameworkState S) (s₀ : S) {s : S}
    (hs : ¬ ∃ R ∈ st.exploredBsccs, s ∈ R) :
    (frameworkOutput st s₀).1 s = 0 ∧
      (frameworkOutput st s₀).2 s = 1 - ∑ R ∈ st.exploredBsccs, st.lReach R s₀ := by
  classical simp [frameworkOutput, hs]

theorem frameworkOutputLiteral_of_notMem {S : Type*} (st : FrameworkState S) (s₀ : S) {s : S}
    (hs : ¬ ∃ R ∈ st.exploredBsccs, s ∈ R) :
    (frameworkOutputLiteral st s₀).1 s = 0 ∧ (frameworkOutputLiteral st s₀).2 s = 0 := by
  classical simp [frameworkOutputLiteral, hs]

theorem frameworkOutputNoUpperReach_of_notMem {S : Type*} (st : FrameworkState S) (s₀ : S) {s : S}
    (hs : ¬ ∃ R ∈ st.exploredBsccs, s ∈ R) :
    (frameworkOutputNoUpperReach st s₀).1 s = 0 ∧
      (frameworkOutputNoUpperReach st s₀).2 s = 1 - ∑ R ∈ st.exploredBsccs, st.lReach R s₀ := by
  classical simp [frameworkOutputNoUpperReach, hs]

private theorem choose_exploredBscc_eq {S : Type*} [MeasurableSpace S] [Fintype S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {st : FrameworkState S} (hsub : st.exploredBsccs ⊆ bsccs κ)
    {R : Finset S} (hR : R ∈ st.exploredBsccs) {s : S} (hs : s ∈ R)
    (hex : ∃ R' ∈ st.exploredBsccs, s ∈ R') : Classical.choose hex = R := by
  by_contra hne
  exact Set.disjoint_left.mp
    (bsccs_pairwiseDisjoint κ (hsub (Classical.choose_spec hex).1) (hsub hR) hne)
    (Classical.choose_spec hex).2 hs

theorem frameworkOutput_of_mem {S : Type*} [MeasurableSpace S] [Fintype S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {st : FrameworkState S} (hsub : st.exploredBsccs ⊆ bsccs κ) (s₀ : S)
    {R : Finset S} (hR : R ∈ st.exploredBsccs) {s : S} (hs : s ∈ R) :
    (frameworkOutput st s₀).1 s = st.lReach R s₀ * st.lDist R s ∧
      (frameworkOutput st s₀).2 s = min (st.uReach R s₀)
        (1 - (∑ R' ∈ st.exploredBsccs, st.lReach R' s₀) + st.lReach R s₀) * st.uDist R s := by
  classical
  have hex : ∃ R' ∈ st.exploredBsccs, s ∈ R' := ⟨R, hR, hs⟩
  simp [frameworkOutput, hex, choose_exploredBscc_eq hsub hR hs hex]

theorem frameworkOutputLiteral_of_mem {S : Type*} [MeasurableSpace S] [Fintype S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {st : FrameworkState S} (hsub : st.exploredBsccs ⊆ bsccs κ) (s₀ : S)
    {R : Finset S} (hR : R ∈ st.exploredBsccs) {s : S} (hs : s ∈ R) :
    (frameworkOutputLiteral st s₀).1 s = st.lReach R s₀ * st.lDist R s ∧
      (frameworkOutputLiteral st s₀).2 s = min (st.uReach R s₀)
        (1 - (∑ R' ∈ st.exploredBsccs, st.lReach R' s₀) + st.lReach R s₀) * st.uDist R s := by
  classical
  have hex : ∃ R' ∈ st.exploredBsccs, s ∈ R' := ⟨R, hR, hs⟩
  simp [frameworkOutputLiteral, hex, choose_exploredBscc_eq hsub hR hs hex]

theorem frameworkOutputNoUpperReach_of_mem {S : Type*} [MeasurableSpace S] [Fintype S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {st : FrameworkState S} (hsub : st.exploredBsccs ⊆ bsccs κ) (s₀ : S)
    {R : Finset S} (hR : R ∈ st.exploredBsccs) {s : S} (hs : s ∈ R) :
    (frameworkOutputNoUpperReach st s₀).1 s = st.lReach R s₀ * st.lDist R s ∧
      (frameworkOutputNoUpperReach st s₀).2 s =
        (1 - (∑ R' ∈ st.exploredBsccs, st.lReach R' s₀) + st.lReach R s₀) * st.uDist R s := by
  classical
  have hex : ∃ R' ∈ st.exploredBsccs, s ∈ R' := ⟨R, hR, hs⟩
  simp [frameworkOutputNoUpperReach, hex, choose_exploredBscc_eq hsub hR hs hex]

end FrameworkDefs

/-! ### 2. Soundness Invariant, Theorem 3 (`stm:framework_correct`), and Remark -/

section FrameworkCorrectness
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- State invariant corresponding to Claims (I) and (II) in Appendix B.1 (`9_appendix.tex`,
lines 113–115). -/
def IsSoundFrameworkState (κ : Kernel S S) [IsMarkovKernel κ] (st : FrameworkState S) : Prop :=
  st.exploredBsccs ⊆ bsccs κ ∧
  (∀ R ∈ bsccs κ, ∀ s : S,
    0 ≤ st.lReach R s ∧ st.lReach R s ≤ reachProb κ (R : Set S) s ∧
      reachProb κ (R : Set S) s ≤ st.uReach R s ∧ st.uReach R s ≤ 1) ∧
  (∀ (R : Finset S) (hR : R ∈ bsccs κ), R ∈ st.exploredBsccs → ∀ s ∈ R,
    0 ≤ st.lDist R s ∧ st.lDist R s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
      bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ st.uDist R s ∧ st.uDist R s ≤ 1) ∧
  (∀ R ∉ st.exploredBsccs, ∀ s : S, st.lDist R s = 0 ∧ st.uDist R s = 1)

omit [DiscreteMeasurableSpace S] in
theorem isSoundFrameworkState_iff (κ : Kernel S S) [IsMarkovKernel κ] (st : FrameworkState S) :
    IsSoundFrameworkState κ st ↔
      st.exploredBsccs ⊆ bsccs κ ∧
      (∀ R ∈ bsccs κ, ∀ s : S,
        0 ≤ st.lReach R s ∧ st.lReach R s ≤ reachProb κ (R : Set S) s ∧
          reachProb κ (R : Set S) s ≤ st.uReach R s ∧ st.uReach R s ≤ 1) ∧
      (∀ (R : Finset S) (hR : R ∈ bsccs κ), R ∈ st.exploredBsccs → ∀ s ∈ R,
        0 ≤ st.lDist R s ∧ st.lDist R s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
          bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ st.uDist R s ∧ st.uDist R s ≤ 1) ∧
      (∀ R ∉ st.exploredBsccs, ∀ s : S, st.lDist R s = 0 ∧ st.uDist R s = 1) := by rfl

omit [DiscreteMeasurableSpace S] in
theorem isSoundFrameworkState_init (κ : Kernel S S) [IsMarkovKernel κ] :
    IsSoundFrameworkState κ (frameworkInit S) :=
  ⟨Finset.empty_subset _,
    fun _ _ s ↦ ⟨le_rfl, reachProb_nonneg κ _ s, reachProb_le_one κ _ s, le_rfl⟩,
    fun _ _ hmem ↦ absurd hmem (Finset.notMem_empty _),
    fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Assumptions (i) and (ii) of Theorem 3 (`stm:framework_correct`): `UpdateBSCCs` grows
monotonically inside `bsccs κ`, and `RefineDistribution` / `RefineReach` return monotone sound
bounds along the execution. -/
def IsSoundFrameworkCallbacks (κ : Kernel S S) [IsMarkovKernel κ]
    (cb : FrameworkCallbacks S) : Prop :=
  ∀ n : ℕ,
    let st := frameworkRun cb n
    let st₁ := frameworkExploreStep (cb.updateBsccs n st) st
    let st₂ := frameworkDistStep cb n st₁
    st.exploredBsccs ⊆ cb.updateBsccs n st ∧
    cb.updateBsccs n st ⊆ bsccs κ ∧
    (IsSoundFrameworkState κ st₁ →
      ∀ (R : Finset S) (hR : R ∈ bsccs κ),
        R ∈ cb.selectDistUpdates n st₁ st₁.exploredBsccs → R ∈ st₁.exploredBsccs → ∀ s ∈ R,
          st₁.lDist R s ≤ (cb.refineDist n st₁ R).1 s ∧
          (cb.refineDist n st₁ R).1 s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
          bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ (cb.refineDist n st₁ R).2 s ∧
          (cb.refineDist n st₁ R).2 s ≤ st₁.uDist R s) ∧
    (IsSoundFrameworkState κ st₂ →
      ∀ R ∈ bsccs κ,
        R ∈ cb.selectReachUpdates n st₂ st₂.exploredBsccs → R ∈ st₂.exploredBsccs → ∀ s : S,
          st₂.lReach R s ≤ (cb.refineReach n st₂ R).1 s ∧
          (cb.refineReach n st₂ R).1 s ≤ reachProb κ (R : Set S) s ∧
          reachProb κ (R : Set S) s ≤ (cb.refineReach n st₂ R).2 s ∧
          (cb.refineReach n st₂ R).2 s ≤ st₂.uReach R s)

omit [DiscreteMeasurableSpace S] in
theorem isSoundFrameworkCallbacks_iff (κ : Kernel S S) [IsMarkovKernel κ]
    (cb : FrameworkCallbacks S) :
    IsSoundFrameworkCallbacks κ cb ↔
      ∀ n : ℕ,
        let st := frameworkRun cb n
        let st₁ := frameworkExploreStep (cb.updateBsccs n st) st
        let st₂ := frameworkDistStep cb n st₁
        st.exploredBsccs ⊆ cb.updateBsccs n st ∧ cb.updateBsccs n st ⊆ bsccs κ ∧
        (IsSoundFrameworkState κ st₁ →
          ∀ (R : Finset S) (hR : R ∈ bsccs κ),
            R ∈ cb.selectDistUpdates n st₁ st₁.exploredBsccs → R ∈ st₁.exploredBsccs → ∀ s ∈ R,
              st₁.lDist R s ≤ (cb.refineDist n st₁ R).1 s ∧
              (cb.refineDist n st₁ R).1 s ≤ bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ∧
              bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ (cb.refineDist n st₁ R).2 s ∧
              (cb.refineDist n st₁ R).2 s ≤ st₁.uDist R s) ∧
        (IsSoundFrameworkState κ st₂ →
          ∀ R ∈ bsccs κ,
            R ∈ cb.selectReachUpdates n st₂ st₂.exploredBsccs → R ∈ st₂.exploredBsccs → ∀ s : S,
              st₂.lReach R s ≤ (cb.refineReach n st₂ R).1 s ∧
              (cb.refineReach n st₂ R).1 s ≤ reachProb κ (R : Set S) s ∧
              reachProb κ (R : Set S) s ≤ (cb.refineReach n st₂ R).2 s ∧
              (cb.refineReach n st₂ R).2 s ≤ st₂.uReach R s) := by rfl

theorem frameworkExploreStep_sound (κ : Kernel S S) [IsMarkovKernel κ]
    {st : FrameworkState S} {B_next : Finset (Finset S)}
    (hst : IsSoundFrameworkState κ st) (hmono : st.exploredBsccs ⊆ B_next)
    (hsub : B_next ⊆ bsccs κ) :
    IsSoundFrameworkState κ (frameworkExploreStep B_next st) ∧
      (∀ R ∈ bsccs κ, ∀ s : S,
        st.lReach R s ≤ (frameworkExploreStep B_next st).lReach R s ∧
          (frameworkExploreStep B_next st).uReach R s ≤ st.uReach R s) := by
  classical
  obtain ⟨_, hreach, hdist, hunexp⟩ := hst
  refine ⟨⟨hsub, ?_, ?_, ?_⟩, ?_⟩
  · intro R hR s
    rw [frameworkExploreStep_lReach_def, frameworkExploreStep_uReach_def]
    split_ifs with h1 h2 h2
    · obtain ⟨R', hR'B, _, hne, hsR'⟩ := h2
      have hR' : R' ∈ bsccs κ := hsub hR'B
      exact absurd hsR'
        (Set.disjoint_left.mp (bsccs_pairwiseDisjoint κ hR hR' (Ne.symm hne)) h1.2)
    · rw [reachProb_of_mem κ (Finset.mem_coe.mpr h1.2)]
      exact ⟨zero_le_one, le_rfl, (hreach R hR s).2.2.1.trans_eq' (reachProb_of_mem κ
        (Finset.mem_coe.mpr h1.2)), (hreach R hR s).2.2.2⟩
    · obtain ⟨R', hR'B, _, hne, hsR'⟩ := h2
      have hR' : R' ∈ bsccs κ := hsub hR'B
      have h0 : reachProb κ (R : Set S) s = 0 :=
        reachProb_bscc_eq_zero_of_mem_other κ ((mem_bsccs_iff κ R').mp hR')
          ((mem_bsccs_iff κ R).mp hR) (fun h ↦ hne (Finset.coe_inj.mp h)) hsR'
      exact ⟨(hreach R hR s).1, (hreach R hR s).2.1, h0.le, zero_le_one⟩
    · exact hreach R hR s
  · intro R hR hRB s hs
    rw [frameworkExploreStep_lDist, frameworkExploreStep_uDist]
    by_cases hold : R ∈ st.exploredBsccs
    · exact hdist R hR hold s hs
    · rw [(hunexp R hold s).1, (hunexp R hold s).2]
      have hprob := isProbDist_bsccStationary κ ((mem_bsccs_iff κ R).mp hR)
      exact ⟨le_rfl, hprob.nonneg s,
        (Finset.single_le_sum (fun y _ ↦ hprob.nonneg y) (Finset.mem_univ s)).trans_eq
          hprob.sum_eq_one, le_rfl⟩
  · intro R hnot s
    rw [frameworkExploreStep_exploredBsccs] at hnot
    rw [frameworkExploreStep_lDist, frameworkExploreStep_uDist]
    exact hunexp R (fun hold ↦ hnot (hmono hold)) s
  · intro R hR s
    rw [frameworkExploreStep_lReach_def, frameworkExploreStep_uReach_def]
    refine ⟨?_, ?_⟩
    · split_ifs
      exacts [(hreach R hR s).2.1.trans (reachProb_le_one κ _ s), le_rfl]
    · split_ifs
      exacts [(reachProb_nonneg κ _ s).trans (hreach R hR s).2.2.1, le_rfl]

theorem frameworkRun_sound_and_step_mono (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) (n : ℕ) :
    IsSoundFrameworkState κ (frameworkRun cb n) ∧
      (frameworkRun cb n).exploredBsccs ⊆ (frameworkRun cb (n + 1)).exploredBsccs ∧
      (∀ R ∈ bsccs κ, ∀ s : S,
        (frameworkRun cb n).lReach R s ≤ (frameworkRun cb (n + 1)).lReach R s ∧
          (frameworkRun cb (n + 1)).uReach R s ≤ (frameworkRun cb n).uReach R s) ∧
      (∀ R ∈ (frameworkRun cb n).exploredBsccs, ∀ s ∈ R,
        (frameworkRun cb n).lDist R s ≤ (frameworkRun cb (n + 1)).lDist R s ∧
          (frameworkRun cb (n + 1)).uDist R s ≤ (frameworkRun cb n).uDist R s) := by
  classical
  have hdist_sound (m : ℕ) (hm : IsSoundFrameworkState κ (frameworkRun cb m)) :
      let st₁ := frameworkExploreStep (cb.updateBsccs m (frameworkRun cb m)) (frameworkRun cb m)
      IsSoundFrameworkState κ st₁ ∧ IsSoundFrameworkState κ (frameworkDistStep cb m st₁) ∧
        (∀ R ∈ bsccs κ, ∀ s : S,
          (frameworkRun cb m).lReach R s ≤ st₁.lReach R s ∧
            st₁.uReach R s ≤ (frameworkRun cb m).uReach R s) := by
    obtain ⟨hmono, hsub, hd_cb, _⟩ := hcb m
    let st₁ := frameworkExploreStep (cb.updateBsccs m (frameworkRun cb m)) (frameworkRun cb m)
    have hexp := frameworkExploreStep_sound κ hm hmono hsub
    refine ⟨hexp.1, ⟨hexp.1.1, hexp.1.2.1, fun R hR hRB s hs ↦ ?_, fun R hnot s ↦ ?_⟩, hexp.2⟩
    · rw [frameworkDistStep_lDist_def, frameworkDistStep_uDist_def]
      split_ifs with hsel
      · have hd := hd_cb hexp.1 R hR hsel.1 hsel.2 s hs
        have hprev := hexp.1.2.2.1 R hR hRB s hs
        exact ⟨hprev.1.trans hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.trans hprev.2.2.2⟩
      · exact hexp.1.2.2.1 R hR hRB s hs
    · rw [frameworkDistStep_exploredBsccs] at hnot
      rw [frameworkDistStep_lDist_def, frameworkDistStep_uDist_def]
      split_ifs with hsel
      · exact absurd hsel.2 hnot
      · exact hexp.1.2.2.2 R hnot s
  have hsound : ∀ m : ℕ, IsSoundFrameworkState κ (frameworkRun cb m) := by
    intro m; induction m with
    | zero => exact isSoundFrameworkState_init κ
    | succ m ih =>
      obtain ⟨_, _, _, hr_cb⟩ := hcb m
      obtain ⟨_, h2, _⟩ := hdist_sound m ih
      rw [frameworkRun_succ, frameworkStep_def]
      refine ⟨h2.1, fun R hR s ↦ ?_, h2.2.2.1, h2.2.2.2⟩
      rw [frameworkReachStep_lReach_def, frameworkReachStep_uReach_def]
      split_ifs with hsel
      · have hr := hr_cb h2 R hR hsel.1 hsel.2 s
        have hprev := h2.2.1 R hR s
        exact ⟨hprev.1.trans hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.trans hprev.2.2.2⟩
      · exact h2.2.1 R hR s
  have hn := hsound n
  obtain ⟨hmono, _, hd_cb, hr_cb⟩ := hcb n
  obtain ⟨h1, h2, hexp2⟩ := hdist_sound n hn
  refine ⟨hn, hmono, fun R hR s ↦ ?_, fun R hRB s hs ↦ ?_⟩
  · rw [frameworkRun_succ, frameworkStep_def]
    have hstep1 := hexp2 R hR s
    rw [frameworkReachStep_lReach_def, frameworkReachStep_uReach_def]
    split_ifs with hsel
    · have hr := hr_cb h2 R hR hsel.1 hsel.2 s
      exact ⟨hstep1.1.trans hr.1, hr.2.2.2.trans hstep1.2⟩
    · exact hstep1
  · rw [frameworkRun_succ, frameworkStep_def]
    have hR : R ∈ bsccs κ := hn.1 hRB
    rw [frameworkReachStep_lDist, frameworkReachStep_uDist,
      frameworkDistStep_lDist_def, frameworkDistStep_uDist_def]
    split_ifs with hsel
    · have hd := hd_cb h1 R hR hsel.1 hsel.2 s hs
      exact ⟨hd.1, hd.2.2.2⟩
    · exact ⟨le_rfl, le_rfl⟩

theorem frameworkRun_mono_of_le (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) {m n : ℕ} (hmn : m ≤ n) :
    (frameworkRun cb m).exploredBsccs ⊆ (frameworkRun cb n).exploredBsccs ∧
      (∀ R ∈ bsccs κ, ∀ s : S,
        (frameworkRun cb m).lReach R s ≤ (frameworkRun cb n).lReach R s ∧
          (frameworkRun cb n).uReach R s ≤ (frameworkRun cb m).uReach R s) ∧
      (∀ R ∈ (frameworkRun cb m).exploredBsccs, ∀ s ∈ R,
        (frameworkRun cb m).lDist R s ≤ (frameworkRun cb n).lDist R s ∧
          (frameworkRun cb n).uDist R s ≤ (frameworkRun cb m).uDist R s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact ⟨Finset.Subset.refl _, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  | succ d ih =>
    have hstep := frameworkRun_sound_and_step_mono κ hcb (m + d)
    refine ⟨ih.1.trans hstep.2.1, fun R hR s ↦ ⟨(ih.2.1 R hR s).1.trans (hstep.2.2.1 R hR s).1,
      (hstep.2.2.1 R hR s).2.trans (ih.2.1 R hR s).2⟩,
      fun R hRm s hs ↦ ⟨(ih.2.2 R hRm s hs).1.trans (hstep.2.2.2 R (ih.1 hRm) s hs).1,
        (hstep.2.2.2 R (ih.1 hRm) s hs).2.trans (ih.2.2 R hRm s hs).2⟩⟩

theorem bsccDistErr_antitone_of_le (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) {m n : ℕ} (hmn : m ≤ n)
    {R : Finset S} (hRm : R ∈ (frameworkRun cb m).exploredBsccs) :
    bsccDistErr (frameworkRun cb n) R ≤ bsccDistErr (frameworkRun cb m) R := by
  by_cases hne : R.Nonempty
  · rw [bsccDistErr_of_nonempty _ hne, bsccDistErr_of_nonempty _ hne]
    refine Finset.sup'_le hne _ fun s hs ↦ ?_
    have hd := (frameworkRun_mono_of_le κ hcb hmn).2.2 R hRm s hs
    exact (sub_le_sub hd.2 hd.1).trans
      (Finset.le_sup' (fun x ↦ (frameworkRun cb m).uDist R x - (frameworkRun cb m).lDist R x) hs)
  · simp [bsccDistErr, hne]

/-- Core static soundness and `ε`-precision lemma (Claim (III), `9_appendix.tex` lines 132–155):
any sound state `st` satisfying `frameworkLoopGap st s₀ ≤ ε` produces `[0, 1]` bounds enclosing
`stationaryDist κ s₀` up to `ε`. -/
theorem frameworkOutput_sound_of_loopGap_le (κ : Kernel S S) [IsMarkovKernel κ]
    {st : FrameworkState S} (hst : IsSoundFrameworkState κ st) (s₀ : S) {ε : ℝ}
    (hgap : frameworkLoopGap st s₀ ≤ ε) (s : S) :
    let res := frameworkOutput st s₀
    0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
      stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  classical
  obtain ⟨hsub, hreach, hdist, _⟩ := hst
  set L : ℝ := ∑ R' ∈ st.exploredBsccs, st.lReach R' s₀
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun R' hR' ↦ (hreach R' (hsub hR') s₀).1
  have hsum_dist_nonneg : 0 ≤ ∑ R' ∈ st.exploredBsccs, st.lReach R' s₀ * bsccDistErr st R' :=
    Finset.sum_nonneg fun R' hR' ↦ mul_nonneg (hreach R' (hsub hR') s₀).1
      (bsccDistErr_nonneg st fun x hx ↦
        (hdist R' (hsub hR') hR' x hx).2.1.trans (hdist R' (hsub hR') hR' x hx).2.2.1)
  have hL_le_sum : L ≤ ∑ R' ∈ st.exploredBsccs, reachProb κ (R' : Set S) s₀ :=
    Finset.sum_le_sum fun R' hR' ↦ (hreach R' (hsub hR') s₀).2.1
  have hsum_compl : ∑ R' ∈ bsccs κ \ st.exploredBsccs, reachProb κ (R' : Set S) s₀ ≤ 1 - L := by
    have hsplit := Finset.sum_sdiff (f := fun R' : Finset S ↦ reachProb κ (R' : Set S) s₀) hsub
    rw [sum_bsccs_reachProb_eq_one κ s₀] at hsplit
    linarith
  have hone_sub_L_nonneg : 0 ≤ 1 - L :=
    (Finset.sum_nonneg fun R' _ ↦ reachProb_nonneg κ _ s₀).trans hsum_compl
  have hone_sub_L_le_eps : 1 - L ≤ ε := by
    rw [frameworkLoopGap_def] at hgap; linarith
  by_cases hex : ∃ R ∈ st.exploredBsccs, s ∈ R
  · obtain ⟨R, hR_exp, hsR⟩ := hex
    have hR : R ∈ bsccs κ := hsub hR_exp
    have hout := frameworkOutput_of_mem hsub s₀ hR_exp hsR
    have hr := hreach R hR s₀
    have hd := hdist R hR hR_exp s hsR
    have hstat_eq : stationaryDist κ s₀ s =
        reachProb κ (R : Set S) s₀ * bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s := by
      rw [stationaryDist_eq_sum_bsccs κ s₀ s,
        Finset.sum_eq_single ⟨R, hR⟩ (fun R' _ hne ↦ ?_)
          (fun hnot ↦ absurd (Finset.mem_attach _ ⟨R, hR⟩) hnot)]
      have hs_not : s ∉ (R'.1 : Set S) := fun hs' ↦
        Set.disjoint_left.mp (bsccs_pairwiseDisjoint κ R'.2 hR (Subtype.coe_ne_coe.mpr hne))
          hs' hsR
      rw [bsccStationary_eq_zero_of_notMem κ _ hs_not, mul_zero]
    have hreach_up : reachProb κ (R : Set S) s₀ ≤ 1 - L + st.lReach R s₀ := by
      have herase_L : L - st.lReach R s₀ =
          ∑ R' ∈ st.exploredBsccs.erase R, st.lReach R' s₀ := by
        linarith [Finset.add_sum_erase st.exploredBsccs (fun R' ↦ st.lReach R' s₀) hR_exp]
      have herase_P : ∑ R' ∈ st.exploredBsccs.erase R, st.lReach R' s₀ ≤
          1 - reachProb κ (R : Set S) s₀ := by
        have h1 : ∑ R' ∈ st.exploredBsccs.erase R, st.lReach R' s₀ ≤
            ∑ R' ∈ (bsccs κ).erase R, reachProb κ (R' : Set S) s₀ :=
          (Finset.sum_le_sum fun R' hR' ↦
            (hreach R' (hsub (Finset.mem_of_mem_erase hR')) s₀).2.1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase R hsub)
              fun R' _ _ ↦ reachProb_nonneg κ _ s₀)
        linarith [Finset.add_sum_erase (bsccs κ) (fun R' ↦ reachProb κ (R' : Set S) s₀) hR,
          sum_bsccs_reachProb_eq_one κ s₀]
      linarith
    have hmin_ge : reachProb κ (R : Set S) s₀ ≤ min (st.uReach R s₀) (1 - L + st.lReach R s₀) :=
      le_min hr.2.2.1 hreach_up
    have hmin_nn : 0 ≤ min (st.uReach R s₀) (1 - L + st.lReach R s₀) :=
      (reachProb_nonneg κ _ s₀).trans hmin_ge
    have hsingle : st.lReach R s₀ * bsccDistErr st R ≤
        ∑ R' ∈ st.exploredBsccs, st.lReach R' s₀ * bsccDistErr st R' :=
      Finset.single_le_sum (fun R' hR' ↦ mul_nonneg (hreach R' (hsub hR') s₀).1
        (bsccDistErr_nonneg st fun x hx ↦
          (hdist R' (hsub hR') hR' x hx).2.1.trans (hdist R' (hsub hR') hR' x hx).2.2.1)) hR_exp
    dsimp only; rw [hout.1, hout.2, hstat_eq]
    refine ⟨mul_nonneg hr.1 hd.1,
      mul_le_mul hr.2.1 hd.2.1 hd.1 (reachProb_nonneg κ _ s₀),
      mul_le_mul hmin_ge hd.2.2.1
        ((isProbDist_bsccStationary κ ((mem_bsccs_iff κ R).mp hR)).nonneg s) hmin_nn,
      by nlinarith [min_le_left (st.uReach R s₀) (1 - L + st.lReach R s₀),
        hr.2.2.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hmin_nn],
      ?_⟩
    · calc min (st.uReach R s₀) (1 - L + st.lReach R s₀) * st.uDist R s -
            st.lReach R s₀ * st.lDist R s
          ≤ (1 - L + st.lReach R s₀) * st.uDist R s - st.lReach R s₀ * st.lDist R s :=
            sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
              (hd.1.trans (hd.2.1.trans hd.2.2.1))) _
        _ = st.lReach R s₀ * (st.uDist R s - st.lDist R s) + (1 - L) * st.uDist R s := by ring
        _ ≤ st.lReach R s₀ * bsccDistErr st R + (1 - L) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (sub_le_bsccDistErr st hsR) hr.1)
              (mul_le_mul_of_nonneg_left hd.2.2.2 hone_sub_L_nonneg)
        _ ≤ ε := by rw [frameworkLoopGap_def] at hgap; linarith
  · have hout := frameworkOutput_of_notMem st s₀ hex
    dsimp only; rw [hout.1, hout.2]
    have hstat_le : stationaryDist κ s₀ s ≤ 1 - L := by
      by_cases hexB : ∃ R ∈ bsccs κ, s ∈ R
      · obtain ⟨R, hR, hsR⟩ := hexB
        have hR_not : R ∉ st.exploredBsccs := fun hR_exp ↦ hex ⟨R, hR_exp, hsR⟩
        have hstat_eq : stationaryDist κ s₀ s =
            reachProb κ (R : Set S) s₀ * bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s := by
          rw [stationaryDist_eq_sum_bsccs κ s₀ s,
            Finset.sum_eq_single ⟨R, hR⟩ (fun R' _ hne ↦ ?_)
              (fun hnot ↦ absurd (Finset.mem_attach _ ⟨R, hR⟩) hnot)]
          have hs_not : s ∉ (R'.1 : Set S) := fun hs' ↦
            Set.disjoint_left.mp (bsccs_pairwiseDisjoint κ R'.2 hR (Subtype.coe_ne_coe.mpr hne))
              hs' hsR
          rw [bsccStationary_eq_zero_of_notMem κ _ hs_not, mul_zero]
        have hbscc_le1 : bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s ≤ 1 := by
          have hp := isProbDist_bsccStationary κ ((mem_bsccs_iff κ R).mp hR)
          exact (Finset.single_le_sum (fun y _ ↦ hp.nonneg y) (Finset.mem_univ s)).trans_eq
            hp.sum_eq_one
        have hr_le : reachProb κ (R : Set S) s₀ ≤
            ∑ R' ∈ bsccs κ \ st.exploredBsccs, reachProb κ (R' : Set S) s₀ :=
          Finset.single_le_sum (fun R' _ ↦ reachProb_nonneg κ _ s₀)
            (Finset.mem_sdiff.mpr ⟨hR, hR_not⟩)
        rw [hstat_eq]
        exact (mul_le_of_le_one_right (reachProb_nonneg κ _ s₀) hbscc_le1).trans
          (hr_le.trans hsum_compl)
      · push Not at hexB
        rw [stationaryDist_eq_zero_of_forall_bsccs_notMem κ s₀ hexB]
        exact hone_sub_L_nonneg
    exact ⟨le_rfl, stationaryDist_nonneg κ s₀ s, hstat_le, by linarith, by linarith⟩

/-- **Theorem 3** (`stm:framework_correct`): Under `IsSoundFrameworkCallbacks`, whenever the loop
termination condition `frameworkLoopGap (frameworkRun cb n) s₀ ≤ ε` is satisfied, `frameworkOutput`
returns `[0, 1]`-valued `ε`-precise lower and upper bounds on `stationaryDist κ s₀`. -/
theorem framework_correct (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) (s₀ : S) {ε : ℝ}
    {n : ℕ} (hstop : frameworkLoopGap (frameworkRun cb n) s₀ ≤ ε) (s : S) :
    let res := frameworkOutput (frameworkRun cb n) s₀
    0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
      stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε :=
  frameworkOutput_sound_of_loopGap_le κ (frameworkRun_sound_and_step_mono κ hcb n).1 s₀ hstop s

/-- When all BSCCs have been discovered (`exploredBsccs = bsccs κ`), the literal output rule
`frameworkOutputLiteral` (`u(s) = 0` on `S \ B_n`) is also sound and `ε`-precise. -/
theorem frameworkLiteral_correct_of_all_bsccs (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) (s₀ : S) {ε : ℝ}
    (hε : 0 ≤ ε) {n : ℕ} (hall : (frameworkRun cb n).exploredBsccs = bsccs κ)
    (hstop : frameworkLoopGap (frameworkRun cb n) s₀ ≤ ε) (s : S) :
    let res := frameworkOutputLiteral (frameworkRun cb n) s₀
    0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
      stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  have hrep := framework_correct κ hcb s₀ hstop s
  have hst := (frameworkRun_sound_and_step_mono κ hcb n).1
  by_cases hex : ∃ R ∈ (frameworkRun cb n).exploredBsccs, s ∈ R
  · obtain ⟨R, hR, hs⟩ := hex
    have hm1 := frameworkOutput_of_mem hst.1 s₀ hR hs
    have hm2 := frameworkOutputLiteral_of_mem hst.1 s₀ hR hs
    dsimp only at hrep ⊢
    rwa [hm2.1, hm2.2, ← hm1.1, ← hm1.2]
  · have hm := frameworkOutputLiteral_of_notMem (frameworkRun cb n) s₀ hex
    have hnotB : ∀ R ∈ bsccs κ, s ∉ R := fun R hR hs ↦ hex ⟨R, hall ▸ hR, hs⟩
    dsimp only
    rw [hm.1, hm.2, stationaryDist_eq_zero_of_forall_bsccs_notMem κ s₀ hnotB]
    exact ⟨le_rfl, le_rfl, le_rfl, zero_le_one, by linarith⟩

/-- **Remark** (`4_sampling.tex` lines 90–94): `frameworkOutputNoUpperReach` is sound and
`ε`-precise without reading explicit upper reachability bounds `uReach`. -/
theorem frameworkNoUpperReach_correct (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) (s₀ : S) {ε : ℝ}
    {n : ℕ} (hstop : frameworkLoopGap (frameworkRun cb n) s₀ ≤ ε) (s : S) :
    let res := frameworkOutputNoUpperReach (frameworkRun cb n) s₀
    0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
      stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  classical
  have hst := (frameworkRun_sound_and_step_mono κ hcb n).1
  let st := frameworkRun cb n
  let st' : FrameworkState S := { st with uReach := fun _ _ ↦ 1 }
  have hst' : IsSoundFrameworkState κ st' :=
    ⟨hst.1, fun R hR x ↦ ⟨(hst.2.1 R hR x).1, (hst.2.1 R hR x).2.1, reachProb_le_one κ _ x,
      le_rfl⟩, hst.2.2.1, hst.2.2.2⟩
  have hgap' : frameworkLoopGap st' s₀ ≤ ε := hstop
  have hcorr := frameworkOutput_sound_of_loopGap_le κ hst' s₀ hgap' s
  by_cases hex : ∃ R ∈ st.exploredBsccs, s ∈ R
  · obtain ⟨R, hR_exp, hs⟩ := hex
    have hm1 := frameworkOutput_of_mem hst'.1 s₀ hR_exp hs
    have hm2 := frameworkOutputNoUpperReach_of_mem hst.1 s₀ hR_exp hs
    have hle1 : 1 - (∑ R' ∈ st.exploredBsccs, st.lReach R' s₀) + st.lReach R s₀ ≤ 1 := by
      have herase : 0 ≤ ∑ R' ∈ st.exploredBsccs.erase R, st.lReach R' s₀ :=
        Finset.sum_nonneg fun R' hR' ↦
          (hst.2.1 R' (hst.1 (Finset.mem_of_mem_erase hR')) s₀).1
      linarith [Finset.add_sum_erase st.exploredBsccs (fun R' ↦ st.lReach R' s₀) hR_exp]
    have hmin_eq : min (1 : ℝ)
        (1 - (∑ R' ∈ st.exploredBsccs, st.lReach R' s₀) + st.lReach R s₀) =
        1 - (∑ R' ∈ st.exploredBsccs, st.lReach R' s₀) + st.lReach R s₀ := min_eq_right hle1
    dsimp only at hcorr ⊢
    rw [hm2.1, hm2.2]
    rw [hm1.1, hm1.2] at hcorr
    dsimp [st'] at hcorr
    rwa [hmin_eq] at hcorr
  · have hm1 := frameworkOutput_of_notMem st' s₀ hex
    have hm2 := frameworkOutputNoUpperReach_of_notMem st s₀ hex
    dsimp only at hcorr ⊢
    rw [hm2.1, hm2.2]
    rwa [hm1.1, hm1.2] at hcorr

end FrameworkCorrectness

/-! ### 3. Erratum 1 Counterexample (`u(s) = 0` on `S \ B_n`) -/

section Errata1Counterexample

/-- Parameterized 3-state Markov transition rows: state `0` goes to `1` w.p. `1 - p` and `2`
w.p. `p`; states `1` and `2` are absorbing. -/
noncomputable def errata1Row (p : ℝ) (s t : Fin 3) : ℝ :=
  if s = 0 then (if t = 0 then 0 else if t = 1 then 1 - p else p)
  else if t = s then 1 else 0

theorem isProbDist_errata1Row {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (s : Fin 3) :
    IsProbDist (errata1Row p s) := by
  rw [isProbDist_iff]
  refine ⟨fun t ↦ ?_, ?_⟩
  · fin_cases s <;> fin_cases t <;> simp [errata1Row] <;> linarith
  · fin_cases s <;> simp [errata1Row, Fin.sum_univ_three]

/-- Parameterized 3-state Markov kernel for Erratum 1. -/
noncomputable def errata1Kernel (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofPMF fun s ↦ (isProbDist_errata1Row hp₀ hp₁ s).toPMF

instance instIsMarkovKernelErrata1Kernel (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsMarkovKernel (errata1Kernel p hp₀ hp₁) := by
  unfold errata1Kernel; infer_instance

theorem transProb_errata1Kernel {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (s t : Fin 3) :
    transProb (errata1Kernel p hp₀ hp₁) s t = errata1Row p s t := by
  rw [errata1Kernel, transProb_ofPMF, IsProbDist.toReal_toPMF_apply]

private theorem errata1Kernel_isClosedSet_of_ne_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {a : Fin 3} (ha : a ≠ 0) : (errata1Kernel p hp₀ hp₁).IsClosedSet ({a} : Set (Fin 3)) := by
  rw [Kernel.isClosedSet_def]; intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  have hcompl : ({x}ᶜ : Set (Fin 3)) = ⋃ y ∈ (Finset.univ.erase x : Set (Fin 3)), {y} := by
    ext z; simp
  rw [hcompl, measure_biUnion_null_iff (Finset.countable_toSet _)]
  intro y hy
  simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
  rw [errata1Kernel, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply, errata1Row]
  simp [ha, hy]

theorem isBSCC_errata1Kernel_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsBSCC (errata1Kernel p hp₀ hp₁) ({(1 : Fin 3)} : Set (Fin 3)) := by
  have hcl := errata1Kernel_isClosedSet_of_ne_zero hp₀ hp₁ (by decide : (1 : Fin 3) ≠ 0)
  rw [isBSCC_iff, isSCC_iff, isStronglyConnectedSet_iff]
  refine ⟨⟨⟨⟨1, rfl⟩, fun s hs s' hs' ↦ ?_⟩, fun C' hC' hsub ↦
    Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩, hcl⟩
  · rw [Set.mem_singleton_iff] at hs hs'; subst hs hs'
    rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, errata1Kernel, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply, errata1Row]
    simp
  · exact hcl.mem_of_reaches (measurableSet_singleton _) rfl
      ((isStronglyConnectedSet_iff _ C').mp hC' |>.2 1 (hsub rfl) z hz).reaches

theorem isBSCC_errata1Kernel_two {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsBSCC (errata1Kernel p hp₀ hp₁) ({(2 : Fin 3)} : Set (Fin 3)) := by
  have hcl := errata1Kernel_isClosedSet_of_ne_zero hp₀ hp₁ (by decide : (2 : Fin 3) ≠ 0)
  rw [isBSCC_iff, isSCC_iff, isStronglyConnectedSet_iff]
  refine ⟨⟨⟨⟨2, rfl⟩, fun s hs s' hs' ↦ ?_⟩, fun C' hC' hsub ↦
    Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩, hcl⟩
  · rw [Set.mem_singleton_iff] at hs hs'; subst hs hs'
    rw [posReaches_iff]; refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, errata1Kernel, Kernel.ofPMF_apply_singleton, IsProbDist.toPMF_apply, errata1Row]
    simp
  · exact hcl.mem_of_reaches (measurableSet_singleton _) rfl
      ((isStronglyConnectedSet_iff _ C').mp hC' |>.2 2 (hsub rfl) z hz).reaches

theorem reachProb_errata1Kernel_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (s : Fin 3) :
    reachProb (errata1Kernel p hp₀ hp₁) ({(1 : Fin 3)} : Set (Fin 3)) s =
      if s = 0 then 1 - p else if s = 1 then 1 else 0 := by
  have h1 := isBSCC_errata1Kernel_one hp₀ hp₁
  have h2 := isBSCC_errata1Kernel_two hp₀ hp₁
  have h2_ne_1 : ({(2 : Fin 3)} : Set (Fin 3)) ≠ {(1 : Fin 3)} := fun h ↦ by
    have hmem : (2 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := h ▸ Set.mem_singleton 2
    simp at hmem
  have hr1 : reachProb (errata1Kernel p hp₀ hp₁) ({(1 : Fin 3)} : Set (Fin 3)) 1 = 1 :=
    reachProb_of_mem _ (Set.mem_singleton 1)
  have hr2 : reachProb (errata1Kernel p hp₀ hp₁) ({(1 : Fin 3)} : Set (Fin 3)) 2 = 0 :=
    reachProb_bscc_eq_zero_of_mem_other _ h2 h1 h2_ne_1 (Set.mem_singleton 2)
  fin_cases s
  · change reachProb (errata1Kernel p hp₀ hp₁) ({(1 : Fin 3)} : Set (Fin 3)) 0 =
      if (0 : Fin 3) = 0 then 1 - p else if (0 : Fin 3) = 1 then 1 else 0
    rw [reachProb_eq_expectedStep_of_notMem _ (by simp : (0 : Fin 3) ∉ ({1} : Set (Fin 3))),
      expectedStep_apply, Fin.sum_univ_three]
    simp only [transProb_errata1Kernel, errata1Row]
    rw [hr1, hr2]; simp
  · simpa using hr1
  · simpa using hr2

theorem stationaryDist_errata1Kernel_two {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    stationaryDist (errata1Kernel p hp₀ hp₁) 0 2 = p := by
  have h1 := isBSCC_errata1Kernel_one hp₀ hp₁
  have h2 := isBSCC_errata1Kernel_two hp₀ hp₁
  have h1_ne_2 : ({(1 : Fin 3)} : Set (Fin 3)) ≠ {(2 : Fin 3)} := fun h ↦ by
    have hmem : (1 : Fin 3) ∈ ({(2 : Fin 3)} : Set (Fin 3)) := h ▸ Set.mem_singleton 1
    simp at hmem
  have hr2 : reachProb (errata1Kernel p hp₀ hp₁) ({(2 : Fin 3)} : Set (Fin 3)) 0 = p := by
    rw [reachProb_eq_expectedStep_of_notMem _ (by simp : (0 : Fin 3) ∉ ({2} : Set (Fin 3))),
      expectedStep_apply, Fin.sum_univ_three]
    have h22 : reachProb (errata1Kernel p hp₀ hp₁) ({(2 : Fin 3)} : Set (Fin 3)) 2 = 1 :=
      reachProb_of_mem _ (Set.mem_singleton 2)
    have h21 : reachProb (errata1Kernel p hp₀ hp₁) ({(2 : Fin 3)} : Set (Fin 3)) 1 = 0 :=
      reachProb_bscc_eq_zero_of_mem_other _ h1 h2 h1_ne_2 (Set.mem_singleton 1)
    simp only [transProb_errata1Kernel, errata1Row]
    rw [h21, h22]; simp
  have hbscc2 : bsccStationary (errata1Kernel p hp₀ hp₁) h2 2 = 1 := by
    have hprob := isProbDist_bsccStationary (errata1Kernel p hp₀ hp₁) h2
    have h0 := bsccStationary_eq_zero_of_notMem (errata1Kernel p hp₀ hp₁) h2
      (by simp : (0 : Fin 3) ∉ ({2} : Set (Fin 3)))
    have h1' := bsccStationary_eq_zero_of_notMem (errata1Kernel p hp₀ hp₁) h2
      (by simp : (1 : Fin 3) ∉ ({2} : Set (Fin 3)))
    have hsum := hprob.sum_eq_one
    rw [Fin.sum_univ_three, h0, h1'] at hsum; linarith
  rw [stationaryDist_eq_sum_bsccs, Finset.sum_eq_single ⟨{2}, (mem_bsccs_iff _ _).mpr
    (by simpa using h2)⟩]
  · simp [hr2, hbscc2]
  · intro R _ hne
    have hs_not : (2 : Fin 3) ∉ (R.1 : Set (Fin 3)) := fun hs' ↦
      Set.disjoint_left.mp (bsccs_pairwiseDisjoint _ R.2 ((mem_bsccs_iff _ _).mpr
        (by simpa using h2)) (Subtype.coe_ne_coe.mpr hne)) hs' (by simp)
    rw [bsccStationary_eq_zero_of_notMem _ _ hs_not, mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot

/-- **Erratum 1 Counterexample**: For every precision `ε > 0`, there exist a 3-state Markov chain
and valid callbacks satisfying all hypotheses of Theorem 3 (`IsSoundFrameworkCallbacks`) such that
Algorithm 3 stops strictly below `ε` at step `1`, yet `frameworkOutputLiteral` (`u(s) = 0` on
`S \ B_n`) fails to bound `stationaryDist` from above. -/
theorem frameworkOutputLiteral_not_sound {ε : ℝ} (hε : 0 < ε) :
    let p : ℝ := min (ε / 2) (1 / 2)
    let hp₀ : 0 < p := lt_min (by linarith) (by norm_num)
    let hp₁ : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let κ := errata1Kernel p hp₀ hp₁
    ∃ cb : FrameworkCallbacks (Fin 3),
      IsSoundFrameworkCallbacks κ cb ∧
      frameworkLoopGap (frameworkRun cb 1) 0 < ε ∧
      ¬ (∀ s : Fin 3,
          (frameworkOutputLiteral (frameworkRun cb 1) 0).1 s ≤ stationaryDist κ 0 s ∧
            stationaryDist κ 0 s ≤ (frameworkOutputLiteral (frameworkRun cb 1) 0).2 s) := by
  intro p hp₀ hp₁ κ
  let B₁ : Finset (Finset (Fin 3)) := {{(1 : Fin 3)}}
  let cb : FrameworkCallbacks (Fin 3) :=
    { updateBsccs := fun _ _ ↦ B₁
      selectDistUpdates := fun _ _ B ↦ B
      refineDist := fun _ _ _ ↦ (fun s ↦ if s = 1 then 1 else 0, fun s ↦ if s = 1 then 1 else 0)
      selectReachUpdates := fun _ _ B ↦ B
      refineReach := fun _ _ R ↦ (reachProb κ (R : Set (Fin 3)), reachProb κ (R : Set (Fin 3))) }
  have h1_bscc : ({(1 : Fin 3)} : Finset (Fin 3)) ∈ bsccs κ :=
    (mem_bsccs_iff κ _).mpr (by simpa using isBSCC_errata1Kernel_one hp₀ hp₁)
  have hB₁_sub : B₁ ⊆ bsccs κ := Finset.singleton_subset_iff.mpr h1_bscc
  have hbscc1_val : bsccStationary κ ((mem_bsccs_iff κ {1}).mp h1_bscc) 1 = 1 := by
    have hprob := isProbDist_bsccStationary κ ((mem_bsccs_iff κ {1}).mp h1_bscc)
    have hz0 := bsccStationary_eq_zero_of_notMem κ ((mem_bsccs_iff κ {1}).mp h1_bscc)
      (by simp : (0 : Fin 3) ∉ (({(1 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)))
    have hz2 := bsccStationary_eq_zero_of_notMem κ ((mem_bsccs_iff κ {1}).mp h1_bscc)
      (by simp : (2 : Fin 3) ∉ (({(1 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)))
    have hsum := hprob.sum_eq_one
    rw [Fin.sum_univ_three, hz0, hz2] at hsum; linarith
  refine ⟨cb, fun n ↦ ?_, ?_, ?_⟩
  · refine ⟨?_, hB₁_sub, fun hst₁ R hR _ hRB s hs ↦ ?_, fun hst₂ R hR _ _ s ↦ ?_⟩
    · cases n <;> simp [frameworkRun, cb]
    · have hR1 : R = {1} := Finset.mem_singleton.mp hRB
      subst hR1
      have hs1 : s = 1 := Finset.mem_singleton.mp hs
      subst hs1
      have hd := hst₁.2.2.1 {1} hR hRB 1 (Finset.mem_singleton_self 1)
      rw [hbscc1_val] at hd ⊢
      simp only [cb, ↓reduceIte]
      exact ⟨hd.2.1, le_rfl, le_rfl, hd.2.2.1⟩
    · have hr := hst₂.2.1 R hR s
      exact ⟨hr.2.1, le_rfl, le_rfl, hr.2.2.1⟩
  · have hexp : (frameworkRun cb 1).exploredBsccs = B₁ := rfl
    have hmem1 : ({(1 : Fin 3)} : Finset (Fin 3)) ∈ B₁ := Finset.mem_singleton_self _
    have hlR : (frameworkRun cb 1).lReach {1} 0 = 1 - p := by
      classical
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def]
      simp only [frameworkDistStep_exploredBsccs, frameworkExploreStep_exploredBsccs, cb, hmem1,
        and_self, ↓reduceIte]
      rw [Finset.coe_singleton, reachProb_errata1Kernel_one hp₀ hp₁ 0]
      simp
    have herr0 : bsccDistErr (frameworkRun cb 1) {1} = 0 := by
      classical
      rw [bsccDistErr_of_nonempty _ ⟨1, Finset.mem_singleton_self 1⟩, Finset.sup'_singleton,
        frameworkRun_succ, frameworkStep_def, frameworkReachStep_lDist, frameworkReachStep_uDist,
        frameworkDistStep_lDist_def, frameworkDistStep_uDist_def]
      simp [cb, hmem1]
    rw [frameworkLoopGap_def, hexp, Finset.sum_singleton, Finset.sum_singleton, hlR, herr0]
    have hp_le : p ≤ ε / 2 := min_le_left _ _
    linarith
  · intro hall
    have h2 := (hall 2).2
    have hnot : ¬ ∃ R ∈ (frameworkRun cb 1).exploredBsccs, (2 : Fin 3) ∈ R := by
      change ¬ ∃ R ∈ B₁, (2 : Fin 3) ∈ R; simp [B₁]
    rw [(frameworkOutputLiteral_of_notMem _ 0 hnot).2,
      stationaryDist_errata1Kernel_two hp₀ hp₁] at h2
    linarith

end Errata1Counterexample

/-! ### 4. Classical Exact Linear-Algebra Instantiation (`4_sampling.tex`, lines 69–76) -/

section ClassicalInstantiation
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Exact BSCC stationary distribution callback used in `classicalCallbacks`. -/
noncomputable def classicalRefineDist (κ : Kernel S S) (R : Finset S) :
    (S → ℝ) × (S → ℝ) := by
  classical
  exact if hR : R ∈ bsccs κ then
    (bsccStationary κ ((mem_bsccs_iff κ R).mp hR),
     bsccStationary κ ((mem_bsccs_iff κ R).mp hR))
  else (fun _ ↦ 0, fun _ ↦ 1)

omit [DiscreteMeasurableSpace S] in
theorem classicalRefineDist_of_mem (κ : Kernel S S) {R : Finset S}
    (hR : R ∈ bsccs κ) :
    classicalRefineDist κ R =
      (bsccStationary κ ((mem_bsccs_iff κ R).mp hR),
       bsccStationary κ ((mem_bsccs_iff κ R).mp hR)) := by
  classical
  unfold classicalRefineDist
  exact dite_eq_left_of_eq_true (eq_true hR)

/-- Classical instantiation of Algorithm 3 (`4_sampling.tex`, lines 69–76): discovers all BSCCs
at once and solves stationary distributions and reachability probabilities exactly. -/
noncomputable def classicalCallbacks (κ : Kernel S S) [IsMarkovKernel κ] : FrameworkCallbacks S :=
  { updateBsccs := fun _ _ ↦ bsccs κ
    selectDistUpdates := fun _ _ B ↦ B
    refineDist := fun _ _ R ↦ classicalRefineDist κ R
    selectReachUpdates := fun _ _ B ↦ B
    refineReach := fun _ _ R ↦ (reachProb κ (R : Set S), reachProb κ (R : Set S)) }

omit [DiscreteMeasurableSpace S] in
/-- Producer theorem: `classicalCallbacks κ` satisfies `IsSoundFrameworkCallbacks`. -/
theorem isSoundFrameworkCallbacks_classical (κ : Kernel S S) [IsMarkovKernel κ] :
    IsSoundFrameworkCallbacks κ (classicalCallbacks κ) := by
  intro n
  refine ⟨?_, Finset.Subset.refl _, fun hst₁ R hR _ hRB s hs ↦ ?_, fun hst₂ R hR _ _ s ↦ ?_⟩
  · cases n
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _
  · have hd := hst₁.2.2.1 R hR hRB s hs
    dsimp [classicalCallbacks]; rw [classicalRefineDist_of_mem κ hR]
    exact ⟨hd.2.1, le_rfl, le_rfl, hd.2.2.1⟩
  · have hr := hst₂.2.1 R hR s
    dsimp [classicalCallbacks]
    exact ⟨hr.2.1, le_rfl, le_rfl, hr.2.2.1⟩

/-- In the classical instantiation, Algorithm 3 achieves `frameworkLoopGap = 0` in a single step
and returns `(stationaryDist κ s₀, stationaryDist κ s₀)` exactly. -/
theorem classicalCallbacks_terminates_in_one_step (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) :
    let st := frameworkRun (classicalCallbacks κ) 1
    frameworkLoopGap st s₀ = 0 ∧
      frameworkOutput st s₀ = (stationaryDist κ s₀, stationaryDist κ s₀) ∧
      frameworkOutputLiteral st s₀ = (stationaryDist κ s₀, stationaryDist κ s₀) := by
  classical
  let st := frameworkRun (classicalCallbacks κ) 1
  have hB : st.exploredBsccs = bsccs κ := rfl
  have hlR (R : Finset S) (hR : R ∈ bsccs κ) (s : S) :
      st.lReach R s = reachProb κ (R : Set S) s := by
    dsimp only [st]
    rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def]
    simp only [frameworkDistStep_exploredBsccs, frameworkExploreStep_exploredBsccs,
      classicalCallbacks, hR, and_self, ↓reduceIte]
  have hlD (R : Finset S) (hR : R ∈ bsccs κ) (s : S) :
      st.lDist R s = bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s := by
    dsimp only [st]
    rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lDist,
      frameworkDistStep_lDist_def]
    simp only [frameworkExploreStep_exploredBsccs, classicalCallbacks, hR, and_self, ↓reduceIte]
    rw [classicalRefineDist_of_mem κ hR]
  have huD (R : Finset S) (hR : R ∈ bsccs κ) (s : S) :
      st.uDist R s = bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s := by
    dsimp only [st]
    rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_uDist,
      frameworkDistStep_uDist_def]
    simp only [frameworkExploreStep_exploredBsccs, classicalCallbacks, hR, and_self, ↓reduceIte]
    rw [classicalRefineDist_of_mem κ hR]
  have herr0 (R : Finset S) (hR : R ∈ bsccs κ) : bsccDistErr st R = 0 := by
    have hne : R.Nonempty := by
      obtain ⟨x, hx⟩ := ((mem_bsccs_iff κ R).mp hR).nonempty
      exact ⟨x, Finset.mem_coe.mp hx⟩
    rw [bsccDistErr_of_nonempty st hne]
    simp_rw [huD R hR, hlD R hR, sub_self]
    exact le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ ↦ (0 : ℝ)) hne.choose_spec)
  have hgap0 : frameworkLoopGap st s₀ = 0 := by
    rw [frameworkLoopGap_def, hB]
    have h1 : ∑ R ∈ bsccs κ, st.lReach R s₀ = 1 :=
      (Finset.sum_congr rfl fun R hR ↦ hlR R hR s₀).trans (sum_bsccs_reachProb_eq_one κ s₀)
    have h2 : ∑ R ∈ bsccs κ, st.lReach R s₀ * bsccDistErr st R = 0 :=
      Finset.sum_eq_zero fun R hR ↦ by rw [herr0 R hR, mul_zero]
    rw [h1, h2, sub_self, add_zero]
  have hout1 : frameworkOutput st s₀ = (stationaryDist κ s₀, stationaryDist κ s₀) := by
    ext s <;>
      · have hc := frameworkOutput_sound_of_loopGap_le κ
          (frameworkRun_sound_and_step_mono κ (isSoundFrameworkCallbacks_classical κ) 1).1
          s₀ hgap0.le s
        dsimp only at hc; linarith
  have hout2 : frameworkOutputLiteral st s₀ = (stationaryDist κ s₀, stationaryDist κ s₀) := by
    ext s <;>
      · have hc := frameworkLiteral_correct_of_all_bsccs κ
          (isSoundFrameworkCallbacks_classical κ) s₀ le_rfl hB hgap0.le s
        dsimp only at hc; linarith
  exact ⟨hgap0, hout1, hout2⟩

end ClassicalInstantiation

/-! ### 5. Appendix B.2: General Termination Criterion (`stm:framework_termination`) -/

section FrameworkTermination
variable {S : Type*} [MeasurableSpace S] [Fintype S] [DiscreteMeasurableSpace S]

/-- Conditions `(T.i)`–`(T.v)` of Theorem 4 (`stm:framework_termination`, `9_appendix.tex`,
lines 160–175). -/
def IsTerminatingFrameworkCallbacks (κ : Kernel S S) [IsMarkovKernel κ]
    (s₀ : S) (ε : ℝ) (cb : FrameworkCallbacks S) : Prop :=
  let st := frameworkRun cb
  let st₁ (n : ℕ) := frameworkExploreStep (cb.updateBsccs n (st n)) (st n)
  let st₂ (n : ℕ) := frameworkDistStep cb n (st₁ n)
  (∃ N : ℕ, 1 - ε / 4 ≤ ∑ R ∈ (st N).exploredBsccs, reachProb κ (R : Set S) s₀) ∧
  (∀ R : Finset S,
    (∃ N : ℕ, ∀ n ≥ N, R ∈ (st₁ n).exploredBsccs ∧
      ε / (4 * (((st₁ n).exploredBsccs.card : ℝ) + 1)) ≤
        (st₁ n).uReach R s₀ * bsccDistErr (st₁ n) R) →
    ∀ N : ℕ, ∃ n ≥ N,
      R ∈ cb.selectDistUpdates n (st₁ n) (st₁ n).exploredBsccs ∧ R ∈ (st₁ n).exploredBsccs) ∧
  (∀ R : Finset S,
    (∀ N : ℕ, ∃ n ≥ N,
      R ∈ cb.selectDistUpdates n (st₁ n) (st₁ n).exploredBsccs ∧ R ∈ (st₁ n).exploredBsccs) →
    Tendsto (fun n : ℕ ↦ bsccDistErr (st n) R) atTop (𝓝 0)) ∧
  (∀ R : Finset S,
    (∃ N : ℕ, ∀ n ≥ N, R ∈ (st₂ n).exploredBsccs ∧
      ε / (4 * (((st₂ n).exploredBsccs.card : ℝ) + 1)) ≤ reachErr (st₂ n) R s₀) →
    ∀ N : ℕ, ∃ n ≥ N,
      R ∈ cb.selectReachUpdates n (st₂ n) (st₂ n).exploredBsccs ∧ R ∈ (st₂ n).exploredBsccs) ∧
  (∀ R : Finset S,
    (∀ N : ℕ, ∃ n ≥ N,
      R ∈ cb.selectReachUpdates n (st₂ n) (st₂ n).exploredBsccs ∧ R ∈ (st₂ n).exploredBsccs) →
    Tendsto (fun n : ℕ ↦ reachErr (st n) R s₀) atTop (𝓝 0))

/-- Producer theorem: `classicalCallbacks κ` satisfies `IsTerminatingFrameworkCallbacks` for every
`ε > 0`. -/
theorem isTerminatingFrameworkCallbacks_classical (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S)
    {ε : ℝ} (hε : 0 < ε) :
    IsTerminatingFrameworkCallbacks κ s₀ ε (classicalCallbacks κ) := by
  classical
  have herr0 (m : ℕ) (R : Finset S) (hR : R ∈ bsccs κ) :
      bsccDistErr (frameworkRun (classicalCallbacks κ) (m + 1)) R = 0 ∧
        reachErr (frameworkRun (classicalCallbacks κ) (m + 1)) R s₀ = 0 := by
    have hne : R.Nonempty := by
      obtain ⟨x, hx⟩ := ((mem_bsccs_iff κ R).mp hR).nonempty
      exact ⟨x, Finset.mem_coe.mp hx⟩
    have hlD (s : S) : (frameworkRun (classicalCallbacks κ) (m + 1)).lDist R s =
        bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s := by
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lDist,
        frameworkDistStep_lDist_def]
      simp only [frameworkExploreStep_exploredBsccs, classicalCallbacks, hR, and_self, ↓reduceIte]
      rw [classicalRefineDist_of_mem κ hR]
    have huD (s : S) : (frameworkRun (classicalCallbacks κ) (m + 1)).uDist R s =
        bsccStationary κ ((mem_bsccs_iff κ R).mp hR) s := by
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_uDist,
        frameworkDistStep_uDist_def]
      simp only [frameworkExploreStep_exploredBsccs, classicalCallbacks, hR, and_self, ↓reduceIte]
      rw [classicalRefineDist_of_mem κ hR]
    have hlR : (frameworkRun (classicalCallbacks κ) (m + 1)).lReach R s₀ =
        reachProb κ (R : Set S) s₀ := by
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_lReach_def]
      simp only [frameworkDistStep_exploredBsccs, frameworkExploreStep_exploredBsccs,
        classicalCallbacks, hR, and_self, ↓reduceIte]
    have huR : (frameworkRun (classicalCallbacks κ) (m + 1)).uReach R s₀ =
        reachProb κ (R : Set S) s₀ := by
      rw [frameworkRun_succ, frameworkStep_def, frameworkReachStep_uReach_def]
      simp only [frameworkDistStep_exploredBsccs, frameworkExploreStep_exploredBsccs,
        classicalCallbacks, hR, and_self, ↓reduceIte]
    refine ⟨?_, by rw [reachErr_apply, huR, hlR, sub_self]⟩
    rw [bsccDistErr_of_nonempty _ hne]
    simp_rw [huD, hlD, sub_self]
    exact le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ ↦ (0 : ℝ)) hne.choose_spec)
  refine ⟨⟨1, ?_⟩, fun R h N ↦ ?_, fun R hsel ↦ ?_, fun R h N ↦ ?_, fun R hsel ↦ ?_⟩
  · change 1 - ε / 4 ≤ ∑ R ∈ bsccs κ, reachProb κ (R : Set S) s₀
    rw [sum_bsccs_reachProb_eq_one]; linarith
  · obtain ⟨N₀, hN₀⟩ := h
    have hR : R ∈ bsccs κ := (hN₀ N₀ le_rfl).1
    exact ⟨N, le_rfl, hR, hR⟩
  · obtain ⟨n, _, _, hR⟩ := hsel 0
    have hR' : R ∈ bsccs κ := hR
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp_rw [fun m ↦ (herr0 m R hR').1]; exact tendsto_const_nhds
  · obtain ⟨N₀, hN₀⟩ := h
    have hR : R ∈ bsccs κ := (hN₀ N₀ le_rfl).1
    exact ⟨N, le_rfl, hR, hR⟩
  · obtain ⟨n, _, _, hR⟩ := hsel 0
    have hR' : R ∈ bsccs κ := hR
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp_rw [fun m ↦ (herr0 m R hR').2]; exact tendsto_const_nhds

private theorem exists_eventually_const_finset {α : Type*} [Finite α]
    (f : ℕ → Finset α) (hmono : Monotone f) : ∃ B : Finset α, ∃ n₀ : ℕ, ∀ n ≥ n₀, f n = B := by
  classical
  cases nonempty_fintype α
  have hbdd : BddAbove (Set.range fun n ↦ (f n).card) :=
    ⟨Fintype.card α, Set.forall_mem_range.mpr fun n ↦ Finset.card_le_univ (f n)⟩
  have hne : (Set.range fun n ↦ (f n).card).Nonempty := ⟨(f 0).card, 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.sSup_mem hne hbdd
  dsimp only at hn₀
  refine ⟨f n₀, n₀, fun n hn ↦ (Finset.eq_of_subset_of_card_le (hmono hn) ?_).symm⟩
  rw [hn₀]; exact le_csSup hbdd ⟨n, rfl⟩

/-- **Theorem 4** (`stm:framework_termination`, deterministic version): Under
`IsSoundFrameworkCallbacks` and `IsTerminatingFrameworkCallbacks`, Algorithm 3 terminates at a
finite step `n` with `frameworkLoopGap < 3 * ε / 4 ≤ ε` and produces sound `ε`-precise bounds on
`stationaryDist κ s₀`. -/
theorem framework_termination (κ : Kernel S S) [IsMarkovKernel κ]
    {cb : FrameworkCallbacks S} (hcb : IsSoundFrameworkCallbacks κ cb) (s₀ : S) {ε : ℝ}
    (hε : 0 < ε) (hterm : IsTerminatingFrameworkCallbacks κ s₀ ε cb) :
    ∃ n : ℕ, frameworkLoopGap (frameworkRun cb n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap (frameworkRun cb k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun cb n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  classical
  suffices hex : ∃ n : ℕ, frameworkLoopGap (frameworkRun cb n) s₀ ≤ ε by
    let n₀ := Nat.find hex
    exact ⟨n₀, Nat.find_spec hex, fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk),
      framework_correct κ hcb s₀ (Nat.find_spec hex)⟩
  obtain ⟨⟨N_bscc, hN_bscc⟩, hT2, hT3, hT4, hT5⟩ := hterm
  have hmono_B : Monotone (fun n ↦ (frameworkRun cb n).exploredBsccs) :=
    monotone_nat_of_le_succ fun n ↦ (frameworkRun_sound_and_step_mono κ hcb n).2.1
  obtain ⟨B, n_stab, hn_stab⟩ :=
    exists_eventually_const_finset (fun n ↦ (frameworkRun cb n).exploredBsccs) hmono_B
  let n₀ := max n_stab N_bscc
  have hB_eq (n : ℕ) (hn : n ≥ n₀) : (frameworkRun cb n).exploredBsccs = B :=
    hn_stab n ((le_max_left _ _).trans hn)
  have hB_sub : B ⊆ bsccs κ := by
    rw [← hB_eq n₀ le_rfl]; exact (frameworkRun_sound_and_step_mono κ hcb n₀).1.1
  have hB_reach : 1 - ε / 4 ≤ ∑ R ∈ B, reachProb κ (R : Set S) s₀ := by
    refine hN_bscc.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun R _ _ ↦ reachProb_nonneg κ _ s₀)
    rw [← hB_eq n₀ le_rfl]; exact hmono_B (le_max_right _ _)
  let τ : ℝ := ε / (4 * ((B.card : ℝ) + 1))
  have hden_pos : 0 < 4 * ((B.card : ℝ) + 1) := by positivity
  have hτ_pos : 0 < τ := div_pos hε hden_pos
  have hreach_conv (R : Finset S) (hRB : R ∈ B) :
      ∃ Nr ≥ n₀, ∀ n ≥ Nr, reachErr (frameworkRun cb n) R s₀ < τ := by
    by_contra! hge
    have hall (n : ℕ) (hn : n ≥ n₀) : τ ≤ reachErr (frameworkRun cb n) R s₀ := by
      obtain ⟨m, hm, hτm⟩ := hge n hn
      have hrm := (frameworkRun_mono_of_le κ hcb hm).2.1 R (hB_sub hRB) s₀
      rw [reachErr_apply] at hτm ⊢
      linarith [hrm.1, hrm.2]
    have hinf_sel : ∀ N : ℕ, ∃ n ≥ N,
        R ∈ cb.selectReachUpdates n
          (frameworkDistStep cb n
            (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n)) (frameworkRun cb n)))
          (frameworkDistStep cb n
            (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
              (frameworkRun cb n))).exploredBsccs ∧
        R ∈ (frameworkDistStep cb n
          (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
            (frameworkRun cb n))).exploredBsccs := by
      refine hT4 R ⟨n₀, fun n hn ↦ ?_⟩
      have hB1 : (cb.updateBsccs n (frameworkRun cb n)) = B := by
        simpa [frameworkRun_succ] using hB_eq (n + 1) (by omega)
      have hB0 : (frameworkRun cb n).exploredBsccs = B := hB_eq n hn
      have hreach_eq : reachErr (frameworkDistStep cb n
          (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n)) (frameworkRun cb n)))
          R s₀ = reachErr (frameworkRun cb n) R s₀ := by
        have hnot_ex : ¬ ∃ R' ∈ B, R' ∉ B ∧ R' ≠ R ∧ s₀ ∈ R' := fun ⟨x, hx, hnx, _⟩ ↦ hnx hx
        rw [reachErr_apply, reachErr_apply, frameworkDistStep_lReach, frameworkDistStep_uReach,
          frameworkExploreStep_lReach_def, frameworkExploreStep_uReach_def, hB1, hB0]
        simp [hnot_ex]
      have hcard_eq : (frameworkDistStep cb n
          (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
            (frameworkRun cb n))).exploredBsccs = B := hB1
      rw [hcard_eq, hreach_eq]
      exact ⟨hRB, hall n hn⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hT5 R hinf_sel) τ hτ_pos
    have hm_ge := hall (max n₀ M) (le_max_left _ _)
    have hm_lt := abs_lt.mp (by simpa [Real.dist_eq] using hM (max n₀ M) (le_max_right _ _))
    rw [reachErr_apply] at hm_ge
    linarith
  have hdist_conv (R : Finset S) (hRB : R ∈ B) :
      ∃ Nd ≥ n₀, ∀ n ≥ Nd, (frameworkRun cb n).uReach R s₀ *
        bsccDistErr (frameworkRun cb n) R < τ := by
    by_contra! hge
    have hall (n : ℕ) (hn : n ≥ n₀) :
        τ ≤ (frameworkRun cb n).uReach R s₀ * bsccDistErr (frameworkRun cb n) R := by
      obtain ⟨m, hm, hτm⟩ := hge n hn
      have hRn : R ∈ (frameworkRun cb n).exploredBsccs := by rw [hB_eq n hn]; exact hRB
      have hRm : R ∈ (frameworkRun cb m).exploredBsccs := by rw [hB_eq m (hn.trans hm)]; exact hRB
      have hu_anti := ((frameworkRun_mono_of_le κ hcb hm).2.1 R (hB_sub hRB) s₀).2
      have hd_anti := bsccDistErr_antitone_of_le κ hcb hm hRn
      have hst_m := (frameworkRun_sound_and_step_mono κ hcb m).1
      have hu_nn : 0 ≤ (frameworkRun cb m).uReach R s₀ :=
        (reachProb_nonneg κ _ s₀).trans (hst_m.2.1 R (hB_sub hRB) s₀).2.2.1
      exact hτm.trans (mul_le_mul hu_anti hd_anti
        (bsccDistErr_nonneg _ fun x hx ↦
          (hst_m.2.2.1 R (hB_sub hRB) hRm x hx).2.1.trans
            (hst_m.2.2.1 R (hB_sub hRB) hRm x hx).2.2.1)
        (hu_nn.trans hu_anti))
    have hinf_sel : ∀ N : ℕ, ∃ n ≥ N,
        R ∈ cb.selectDistUpdates n
          (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n)) (frameworkRun cb n))
          (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
            (frameworkRun cb n)).exploredBsccs ∧
        R ∈ (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
          (frameworkRun cb n)).exploredBsccs := by
      refine hT2 R ⟨n₀, fun n hn ↦ ?_⟩
      have hB1 : cb.updateBsccs n (frameworkRun cb n) = B := by
        simpa [frameworkRun_succ] using hB_eq (n + 1) (by omega)
      have hB0 : (frameworkRun cb n).exploredBsccs = B := hB_eq n hn
      have hu_eq : (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
          (frameworkRun cb n)).uReach R s₀ = (frameworkRun cb n).uReach R s₀ := by
        have hnot_ex : ¬ ∃ R' ∈ B, R' ∉ B ∧ R' ≠ R ∧ s₀ ∈ R' := fun ⟨x, hx, hnx, _⟩ ↦ hnx hx
        rw [frameworkExploreStep_uReach_def, hB1, hB0]; simp [hnot_ex]
      have hd_eq : bsccDistErr (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
          (frameworkRun cb n)) R = bsccDistErr (frameworkRun cb n) R := rfl
      have hcard_eq : (frameworkExploreStep (cb.updateBsccs n (frameworkRun cb n))
          (frameworkRun cb n)).exploredBsccs = B := hB1
      rw [hcard_eq, hu_eq, hd_eq]
      exact ⟨hRB, hall n hn⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hT3 R hinf_sel) τ hτ_pos
    let m := max n₀ M
    have hm_ge := hall m (le_max_left _ _)
    have hm_lt := (abs_lt.mp (by simpa [Real.dist_eq] using hM m (le_max_right _ _))).2
    have hst_m := (frameworkRun_sound_and_step_mono κ hcb m).1
    have hRm : R ∈ (frameworkRun cb m).exploredBsccs := by
      rw [hB_eq m (le_max_left _ _)]; exact hRB
    have hu1 : (frameworkRun cb m).uReach R s₀ ≤ 1 := (hst_m.2.1 R (hB_sub hRB) s₀).2.2.2
    have hd_nn : 0 ≤ bsccDistErr (frameworkRun cb m) R :=
      bsccDistErr_nonneg _ fun x hx ↦
        (hst_m.2.2.1 R (hB_sub hRB) hRm x hx).2.1.trans
          (hst_m.2.2.1 R (hB_sub hRB) hRm x hx).2.2.1
    have hprod_le : (frameworkRun cb m).uReach R s₀ * bsccDistErr (frameworkRun cb m) R ≤
        bsccDistErr (frameworkRun cb m) R := mul_le_of_le_one_left hd_nn hu1
    linarith
  choose Nr hNr using fun R : {x // x ∈ B} ↦ hreach_conv R.1 R.2
  choose Nd hNd using fun R : {x // x ∈ B} ↦ hdist_conv R.1 R.2
  let N_all := max n₀ (max (B.attach.sup Nr) (B.attach.sup Nd))
  refine ⟨N_all, ?_⟩
  have hN_ge : N_all ≥ n₀ := le_max_left _ _
  have hst := (frameworkRun_sound_and_step_mono κ hcb N_all).1
  rw [frameworkLoopGap_def, hB_eq N_all hN_ge]
  have hcard_tau : (B.card : ℝ) * τ < ε / 4 := by
    dsimp [τ]
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    nlinarith
  have hpart1 : 1 - ∑ R ∈ B, (frameworkRun cb N_all).lReach R s₀ ≤ ε / 2 := by
    have hsub_le : ∑ R ∈ B, (reachProb κ (R : Set S) s₀ -
        (frameworkRun cb N_all).lReach R s₀) ≤ (B.card : ℝ) * τ := by
      rw [← Finset.sum_attach B]
      calc ∑ R ∈ B.attach, (reachProb κ (R.1 : Set S) s₀ -
              (frameworkRun cb N_all).lReach R.1 s₀)
          ≤ ∑ R ∈ B.attach, reachErr (frameworkRun cb N_all) R.1 s₀ :=
            Finset.sum_le_sum fun R _ ↦ by
              rw [reachErr_apply]; linarith [(hst.2.1 R.1 (hB_sub R.2) s₀).2.2.1]
        _ ≤ ∑ _R ∈ B.attach, τ := Finset.sum_le_sum fun R _ ↦
            ((hNr R).2 N_all ((Finset.le_sup (Finset.mem_attach B R)).trans
              ((le_max_left _ _).trans (le_max_right _ _)))).le
        _ = (B.card : ℝ) * τ := by simp [Finset.card_attach, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib] at hsub_le
    linarith
  have hpart2 : ∑ R ∈ B, (frameworkRun cb N_all).lReach R s₀ *
      bsccDistErr (frameworkRun cb N_all) R ≤ ε / 4 := by
    rw [← Finset.sum_attach B]
    calc ∑ R ∈ B.attach, (frameworkRun cb N_all).lReach R.1 s₀ *
            bsccDistErr (frameworkRun cb N_all) R.1
        ≤ ∑ R ∈ B.attach, (frameworkRun cb N_all).uReach R.1 s₀ *
            bsccDistErr (frameworkRun cb N_all) R.1 :=
          Finset.sum_le_sum fun R _ ↦ by
            have hR_exp : R.1 ∈ (frameworkRun cb N_all).exploredBsccs := by
              rw [hB_eq N_all hN_ge]; exact R.2
            exact mul_le_mul_of_nonneg_right
              ((hst.2.1 R.1 (hB_sub R.2) s₀).2.1.trans (hst.2.1 R.1 (hB_sub R.2) s₀).2.2.1)
              (bsccDistErr_nonneg _ fun x hx ↦
                (hst.2.2.1 R.1 (hB_sub R.2) hR_exp x hx).2.1.trans
                  (hst.2.2.1 R.1 (hB_sub R.2) hR_exp x hx).2.2.1)
      _ ≤ ∑ _R ∈ B.attach, τ := Finset.sum_le_sum fun R _ ↦
          ((hNd R).2 N_all ((Finset.le_sup (Finset.mem_attach B R)).trans
            ((le_max_right _ _).trans (le_max_right _ _)))).le
      _ = (B.card : ℝ) * τ := by simp [Finset.card_attach, nsmul_eq_mul]
      _ ≤ ε / 4 := hcard_tau.le
  linarith

/-- **Theorem 4** (`stm:framework_termination`, almost-sure version, `9_appendix.tex` line 174):
If `IsSoundFrameworkCallbacks` and `IsTerminatingFrameworkCallbacks` hold almost surely on a
probability space `(Ω, μ)`, then Algorithm 3 terminates almost surely with sound `ε`-precise
bounds on `stationaryDist κ s₀`. -/
theorem framework_termination_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (κ : Kernel S S) [IsMarkovKernel κ]
    (cb : Ω → FrameworkCallbacks S) (s₀ : S) {ε : ℝ} (hε : 0 < ε)
    (hsound : ∀ᵐ ω ∂μ, IsSoundFrameworkCallbacks κ (cb ω))
    (hterm : ∀ᵐ ω ∂μ, IsTerminatingFrameworkCallbacks κ s₀ ε (cb ω)) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, frameworkLoopGap (frameworkRun (cb ω) n) s₀ ≤ ε ∧
      (∀ k < n, frameworkLoopGap (frameworkRun (cb ω) k) s₀ > ε) ∧
      let res := frameworkOutput (frameworkRun (cb ω) n) s₀
      ∀ s : S, 0 ≤ res.1 s ∧ res.1 s ≤ stationaryDist κ s₀ s ∧
        stationaryDist κ s₀ s ≤ res.2 s ∧ res.2 s ≤ 1 ∧ res.2 s - res.1 s ≤ ε := by
  filter_upwards [hsound, hterm] with ω hs ht
  exact framework_termination κ hs s₀ hε ht

end FrameworkTermination

end Papers.arxiv_2301_08137

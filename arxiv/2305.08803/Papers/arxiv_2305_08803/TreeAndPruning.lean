module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08803.Defs

/-!
# TSA Tree Structure, Dynamic Programming Optimality, and Pruning Techniques

This module formalizes the Tree Structure Algorithm (TSA) properties, discrete Bellman dynamic
programming optimality, and the geometric, statistical, and monotone-control pruning techniques from
Sections 2.1, 3.3.4, and 5.1–5.3 of Gerhard Kirsten and Luca Saluzzi, *A multilinear HJB-POD method
for the optimal control of PDEs* (`arXiv:2305.08803v1`). Bilinear semi-implicit control and
sum-based pruning (Sections 5.4 and 7.1) are formalized in
`Papers.«arxiv-2305.08803».BilinearPruning`.

## Main declarations

- `tsaTrajectory_eq_sum`, `tsaTrajectory_branch_succ`, `tsaBranchNodeIndex_self`,
  `tsaBranchNodeIndex_zero_of_lt`, `tsaParentIndex_tsaBranchNodeIndex_succ`, `tsaBranchEquiv`,
  `mem_treeLevel_iff_exists_rollout`, `card_treeLevel_le`, `card_fullTree_le`,
  `discreteHJB_le_discreteRolloutCost`, `optimalDiscreteControl`,
  `discreteHJB_eq_discreteRolloutCost_optimal`: Section 2.1 and 3.3.4 TSA trajectory formula,
  branch recurrence, base-`M` tree branch bijection, cardinality bounds, and discrete Bellman
  optimality.
- `IsGeometricallyClose`, `geomPruningThreshold`, `frobeniusNorm_hoPodLift_sub`: Section 5.1
  geometric pruning and isometric HO-POD lifting.
- `IsLowestValueRetention`, `InStatisticalBox`, `constrainedDiscreteHJB`,
  `constrainedDiscreteHJB_antitone_step`, `exists_rollout_eq_constrainedDiscreteHJB`,
  `constrainedDiscreteHJB_succ_le`, `constrainedDiscreteHJB_antitone`,
  `constrainedDiscreteHJB_lt_neg_T_Mf`, `discreteHJB_lower_bound`,
  `tendsto_statPruning_valueSeq`, `tendsto_constrainedDiscreteHJB_statPruning`,
  `statPruning_joint_hypotheses_witness`: Section 5.2 statistical pruning, Algorithm 1
  monotonicity, sharp lower bound, stopping-criterion convergence, and joint-hypotheses witness.
- `monotoneAdmissibleControls`, `MonotoneTreeBranch`, `monotoneStateTree`,
  `monotoneTreeBranch_eq_last_of_first_eq_last`, `card_monotoneTreeBranch_topSubtree`,
  `card_monotoneTreeBranch_succ_right`, `card_monotoneTreeBranch_succ_succ`,
  `card_monotoneTreeBranch_eq_choose`, `card_monotoneTreeBranch_eq_div_factorial`,
  `card_monotoneStateTree_le`: Section 5.3 monotone control tree, Figure 2 subtree property, and
  exact binomial cardinality.

## Source correspondence

- `KS_JSC.tex` lines 375–436, 672–700 (Sections 2.1 & 3.3.4:
  `\eqref{SL}`, `\eqref{def:ddyn}`, `\eqref{HJBt2}`, `\eqref{HJB-2S}`).
- `KS_JSC.tex` lines 762–931 (Sections 5.1–5.3:
  `\eqref{statistical}`, Algorithm `\label{alg_1}`, Figure `\label{fig:tree}`, Proposition 1
  `\eqref{mon_card}`).

## Formalization notes

- In `KS_JSC.tex` line 407, the TeX writes `\floor*{\cdot}` while calling it "the ceiling
  function" in prose (`1`-based `1..M^k` parent indexing uses `⌈i_{k+1} / M⌉`, whereas `0`-based
  `0..M^k-1` indexing uses the integer floor `⌊i_{k+1} / M⌋` via `tsaParentIndex`; see
  `tsaParentIndex_floor_vs_ceil_witness`).
- In `KS_JSC.tex` line 799, the statistical-pruning lower bound writes `V_k^n(x) ≥ -T M_f - M_g`
  citing `\eqref{Mf}`; since running cost is bounded by `M_L` on `[t, T]`, `discreteHJB_lt_neg_T_Mf`
  refutes `-T M_f - M_g` on genuine carriers (`M_f = 0, M_L = 1`) and `discreteHJB_lower_bound`
  proves the sharp bound `-(T - t_n) M_L - M_g` (and `-T M_L - M_g` when `0 ≤ t`).
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory PaperLib Set
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### 1. TSA Tree Structure, Base-`M` Indexing, and Discrete Bellman Optimality -/

section TSATreeAndBellman

/-- Explicit cumulative Euler sum formula for the discrete TSA trajectory
`ζ^n = x + ∑_{k=0}^{n-1} Δt • f(ζ^k, u_k, t_k)` (`KS_JSC.tex` line 406). -/
theorem tsaTrajectory_eq_sum {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (x : E) (u : ℕ → U_sp) (n : ℕ) :
    tsaTrajectory t T N_t f x u n =
      x + ∑ k ∈ Finset.range n,
        Dynamics.timeGridStep t T N_t •
          f (tsaTrajectory t T N_t f x u k) (u k) (Dynamics.timeGridNode t T N_t k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tsaTrajectory_succ, eulerStep_apply, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- At the terminal branch level `k = n`, `tsaBranchNodeIndex M n idx n = idx` (`KS_JSC.tex`
line 406). -/
@[grind =]
theorem tsaBranchNodeIndex_self (M n idx : ℕ) :
    tsaBranchNodeIndex M n idx n = idx := by
  simp [tsaBranchNodeIndex_apply]

/-- At the root level `k = 0`, any branch index `idx < M ^ n` has ancestor index `0`
(`KS_JSC.tex` line 407). -/
theorem tsaBranchNodeIndex_zero_of_lt {M n idx : ℕ} (hidx : idx < M ^ n) :
    tsaBranchNodeIndex M n idx 0 = 0 := by
  rw [tsaBranchNodeIndex_apply, Nat.sub_zero]
  exact Nat.div_eq_of_lt hidx

/-- Applying `tsaParentIndex M` (`⌊· / M⌋`) to the ancestor at level `k + 1` yields the ancestor
at level `k` for `k < n` (`KS_JSC.tex` line 407). -/
theorem tsaParentIndex_tsaBranchNodeIndex_succ (M : ℕ) {n : ℕ} (idx : ℕ) {k : ℕ} (hk : k < n) :
    tsaParentIndex M (tsaBranchNodeIndex M n idx (k + 1)) = tsaBranchNodeIndex M n idx k := by
  have hsub : n - k = n - (k + 1) + 1 := by omega
  rw [tsaParentIndex_apply, tsaBranchNodeIndex_apply, tsaBranchNodeIndex_apply, hsub, pow_succ,
    Nat.div_div_eq_div_mul]

private def tsaDigitsToNat (M : ℕ) : ∀ n, (Fin n → Fin M) → ℕ
  | 0, _ => 0
  | n + 1, d => tsaDigitsToNat M n (Fin.init d) * M + (d (Fin.last n)).1

private lemma tsaDigitsToNat_lt (M : ℕ) [NeZero M] :
    ∀ (n : ℕ) (d : Fin n → Fin M), tsaDigitsToNat M n d < M ^ n
  | 0, _ => by simp [tsaDigitsToNat]
  | n + 1, d => by
    have ih := tsaDigitsToNat_lt M n (Fin.init d)
    have hlast := (d (Fin.last n)).2
    calc
      tsaDigitsToNat M (n + 1) d < tsaDigitsToNat M n (Fin.init d) * M + M :=
        Nat.add_lt_add_left hlast _
      _ = (tsaDigitsToNat M n (Fin.init d) + 1) * M := by ring
      _ ≤ M ^ n * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt ih)
      _ = M ^ (n + 1) := (pow_succ M n).symm

private lemma tsaDigitsToNat_branchControl (M : ℕ) [NeZero M] :
    ∀ (n idx : ℕ), idx < M ^ n →
      tsaDigitsToNat M n (fun k ↦ tsaBranchControlFin (M := M) n idx k.1) = idx
  | 0, idx, hidx => by simp only [pow_zero, Nat.lt_one_iff] at hidx; simp [tsaDigitsToNat, hidx]
  | n + 1, idx, hidx => by
    have hdiv : idx / M < M ^ n := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos M), ← pow_succ]; exact hidx
    have hinit :
        (Fin.init fun k : Fin (n + 1) ↦ tsaBranchControlFin (M := M) (n + 1) idx k.1) =
          fun j : Fin n ↦ tsaBranchControlFin (M := M) n (idx / M) j.1 := by
      ext j
      simp only [Fin.init, Fin.val_castSucc, val_tsaBranchControlFin, tsaControlDigit_apply,
        tsaBranchNodeIndex_apply, show (n + 1) - (j.1 + 1) = 1 + (n - (j.1 + 1)) by omega,
        pow_add, pow_one, Nat.div_div_eq_div_mul]
    rw [tsaDigitsToNat, hinit, tsaDigitsToNat_branchControl M n (idx / M) hdiv]
    simp only [val_tsaBranchControlFin, tsaControlDigit_apply, tsaBranchNodeIndex_apply,
      Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one]
    exact Nat.div_add_mod' idx M

private lemma branchControl_tsaDigitsToNat (M : ℕ) [NeZero M] :
    ∀ (n : ℕ) (d : Fin n → Fin M) (k : Fin n),
      tsaBranchControlFin (M := M) n (tsaDigitsToNat M n d) k.1 = d k
  | 0, _, k => Fin.elim0 k
  | n + 1, d, k => by
    have hM : 0 < M := NeZero.pos M
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · apply Fin.ext
      simp only [Fin.val_last, val_tsaBranchControlFin, tsaControlDigit_apply,
        tsaBranchNodeIndex_apply, Nat.sub_self, pow_zero, Nat.div_one, tsaDigitsToNat]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (d (Fin.last n)).2]
    · have hdiv : tsaDigitsToNat M (n + 1) d / M = tsaDigitsToNat M n (Fin.init d) := by
        simp only [tsaDigitsToNat]
        rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (d (Fin.last n)).2, add_zero]
      have hval :
          tsaBranchControlFin (M := M) (n + 1) (tsaDigitsToNat M (n + 1) d) j.castSucc.1 =
            tsaBranchControlFin (M := M) n (tsaDigitsToNat M n (Fin.init d)) j.1 := by
        apply Fin.ext
        simp only [Fin.val_castSucc, val_tsaBranchControlFin, tsaControlDigit_apply,
          tsaBranchNodeIndex_apply, show (n + 1) - (j.1 + 1) = 1 + (n - (j.1 + 1)) by omega,
          pow_add, pow_one, ← Nat.div_div_eq_div_mul, hdiv]
      rw [hval, branchControl_tsaDigitsToNat M n (Fin.init d) j]; rfl

/-- Base-`M` branch bijection between level-`n` node indices `Fin (M ^ n)` and length-`n` discrete
control histories `Fin n → Fin M`, sending `idx` to `fun k ↦ tsaBranchControlFin n idx.1 k.1`
(`KS_JSC.tex` lines 406–407). -/
def tsaBranchEquiv (M n : ℕ) [NeZero M] : Fin (M ^ n) ≃ (Fin n → Fin M) where
  toFun idx k := tsaBranchControlFin (M := M) n idx.1 k.1
  invFun d := ⟨tsaDigitsToNat M n d, tsaDigitsToNat_lt M n d⟩
  left_inv idx := Fin.ext (tsaDigitsToNat_branchControl M n idx.1 idx.2)
  right_inv d := funext (branchControl_tsaDigitsToNat M n d)

@[simp, grind =]
theorem tsaBranchEquiv_apply (M n : ℕ) [NeZero M] (idx : Fin (M ^ n)) (k : Fin n) :
    tsaBranchEquiv M n idx k = tsaBranchControlFin (M := M) n idx.1 k.1 := by rfl

/-- Witness for the indexing/prose discrepancy at `KS_JSC.tex` line 407, which writes
`\floor*{\cdot}` while calling it "the ceiling function" in prose (`1`-based `1..M^k` parent
indexing uses `⌈i_{k+1} / M⌉`, whereas `0`-based `0..M^k-1` indexing uses `⌊i_{k+1} / M⌋`). For
`M = 2` and child `idx = 1 < 2 ^ 1`, `⌊1 / 2⌋ = 0 ∈ Fin (2 ^ 0)` while `⌈1 / 2⌉ = 1 ∉ Fin (2 ^ 0)`.
-/
theorem tsaParentIndex_floor_vs_ceil_witness :
    tsaParentIndex 2 1 = 0 ∧ 0 < 2 ^ 0 ∧ Int.ceil ((1 : ℚ) / 2) = 1 ∧ ¬ (1 < 2 ^ 0) :=
  ⟨by simp [tsaParentIndex_apply], by norm_num, by norm_num, by norm_num⟩

/-- Membership in `treeLevel step x U_fin n` holds if and only if the state is reached at step `n`
by `Dynamics.stateRollout` under a control sequence taking values in `U_fin` on `0, …, n - 1`
(`KS_JSC.tex` lines 402–406). -/
theorem mem_treeLevel_iff_exists_rollout {E U_sp : Type*} [DecidableEq E] [Nonempty U_sp]
    (step : ℕ → E → U_sp → E) (x : E) (U_fin : Finset U_sp) (n : ℕ) (z : E) :
    z ∈ treeLevel step x U_fin n ↔
      ∃ u : ℕ → U_sp, (∀ k < n, u k ∈ U_fin) ∧ Dynamics.stateRollout step x u n = z := by
  induction n generalizing z with
  | zero =>
    simp only [treeLevel_zero, Finset.mem_singleton, not_lt_zero, IsEmpty.forall_iff,
      implies_true, true_and, Dynamics.stateRollout_zero]
    exact ⟨fun h ↦ ⟨fun _ ↦ Classical.arbitrary U_sp, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  | succ n ih =>
    simp only [treeLevel_succ, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, a, ha, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (ih w).mp hw
      classical
      refine ⟨Function.update u n a, fun k hk ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · simpa using ha
        · simpa [ne_of_lt hlt] using hu k hlt
      · rw [Dynamics.stateRollout_succ, Function.update_self]
        have hcongr : Dynamics.stateRollout step x (Function.update u n a) n =
            Dynamics.stateRollout step x u n :=
          Dynamics.stateRollout_congr_control fun k hk ↦ by simp [ne_of_lt hk]
        rw [hcongr]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Dynamics.stateRollout step x u n,
        (ih _).mpr ⟨u, fun k hk ↦ hu k (Nat.lt_succ_of_lt hk), rfl⟩,
        u n, hu n (Nat.lt_succ_self n), Dynamics.stateRollout_succ step x u n⟩

/-- Level-`n` cardinality bound `|𝒯^n| ≤ |U_fin|^n` (`KS_JSC.tex` line 402). -/
theorem card_treeLevel_le {E U_sp : Type*} [DecidableEq E]
    (step : ℕ → E → U_sp → E) (x : E) (U_fin : Finset U_sp) (n : ℕ) :
    (treeLevel step x U_fin n).card ≤ U_fin.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [treeLevel_succ, pow_succ]
    calc ((treeLevel step x U_fin n).biUnion fun z ↦ U_fin.image fun u ↦ step n z u).card
        ≤ ∑ _z ∈ treeLevel step x U_fin n, U_fin.card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      _ ≤ U_fin.card ^ n * U_fin.card := by simpa using Nat.mul_le_mul_right _ ih

/-- Full-tree cardinality bound `|𝒯| ≤ ∑_{n=0}^{N_t} |U_fin|^n` (`KS_JSC.tex` lines 404, 409). -/
theorem card_fullTree_le {E U_sp : Type*} [DecidableEq E]
    (step : ℕ → E → U_sp → E) (x : E) (U_fin : Finset U_sp) (N_t : ℕ) :
    (fullTree step x U_fin N_t).card ≤ ∑ n ∈ Finset.range (N_t + 1), U_fin.card ^ n := by
  rw [fullTree_def]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ ↦ card_treeLevel_le step x U_fin n)

private lemma discreteRolloutCost_of_ge {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) {n : ℕ} (hn : N_t ≤ n)
    (z : E) (u : ℕ → U_sp) :
    discreteRolloutCost t T N_t step L g n z u = g z := by
  simp [discreteRolloutCost_def, Nat.sub_eq_zero_of_le hn]

private lemma discreteRolloutCost_of_lt {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) {n : ℕ} (hn : n < N_t)
    (z : E) (u : ℕ → U_sp) :
    discreteRolloutCost t T N_t step L g n z u =
      discreteRolloutCost t T N_t step L g (n + 1) (step n z (u n)) u +
        Dynamics.timeGridStep t T N_t * L z (u n) (Dynamics.timeGridNode t T N_t n) := by
  have hsub : N_t - n = (N_t - (n + 1)) + 1 := by omega
  have hroll : ∀ k,
      Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) (k + 1) =
        Dynamics.stateRollout (fun j ↦ step (n + 1 + j)) (step n z (u n))
          (fun j ↦ u (n + 1 + j)) k := fun k ↦ by
    have h := Dynamics.stateRollout_add (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) 1 k
    rw [Nat.add_comm 1 k] at h; simpa [Nat.add_assoc, Nat.add_comm 1] using h
  rw [discreteRolloutCost_def, discreteRolloutCost_def, hsub, Finset.sum_range_succ']
  have hsum :
      (∑ k ∈ Finset.range (N_t - (n + 1)), Dynamics.timeGridStep t T N_t *
        L (Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) (k + 1))
          (u (n + (k + 1))) (Dynamics.timeGridNode t T N_t (n + (k + 1)))) =
      ∑ k ∈ Finset.range (N_t - (n + 1)), Dynamics.timeGridStep t T N_t *
        L (Dynamics.stateRollout (fun j ↦ step (n + 1 + j)) (step n z (u n))
            (fun j ↦ u (n + 1 + j)) k)
          (u (n + 1 + k)) (Dynamics.timeGridNode t T N_t (n + 1 + k)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hroll k, show n + (k + 1) = n + 1 + k by omega]
  rw [hsum]; simp only [Nat.add_zero, Dynamics.stateRollout_zero, hroll (N_t - (n + 1))]; ring

/-- Discrete Bellman optimality lower bound: `discreteHJB` is less than or equal to the discrete
rollout cost of any admissible discrete control sequence (`KS_JSC.tex` lines 426–433, 676–683). -/
theorem discreteHJB_le_discreteRolloutCost {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) :
    ∀ (z : E) {u : ℕ → U_sp}, (∀ k, u (n + k) ∈ U_fin) →
      discreteHJB t T N_t step L g U_fin hU n z ≤ discreteRolloutCost t T N_t step L g n z u := by
  induction hrem : N_t - n generalizing n with
  | zero =>
    intro z u _; have hn : N_t ≤ n := Nat.le_of_sub_eq_zero hrem
    rw [discreteHJB_of_ge t T N_t step L g U_fin hU hn,
      discreteRolloutCost_of_ge t T N_t step L g hn]
  | succ m ih =>
    intro z u hu
    have hn : n < N_t := by omega
    have hrem' : N_t - (n + 1) = m := by omega
    rw [discreteHJB_of_lt t T N_t step L g U_fin hU hn,
      discreteRolloutCost_of_lt t T N_t step L g hn]
    refine (Finset.inf'_le _ (by simpa using hu 0)).trans ?_
    have hnext := ih (n + 1) hrem' (step n z (u n)) (u := u) fun k ↦ by
      simpa [Nat.add_right_comm, Nat.add_assoc] using hu (k + 1)
    linarith

/-- Greedy minimizing control action in `U_fin` at time level `n` and state `z` achieving the
minimum in `\eqref{HJBt2}` / `\eqref{HJB-2S}` (`KS_JSC.tex` lines 694–697). -/
noncomputable def optimalDiscreteStep {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) : U_sp :=
  (Finset.exists_mem_eq_inf' hU fun u ↦
    discreteHJB t T N_t step L g U_fin hU (n + 1) (step n z u) +
      Dynamics.timeGridStep t T N_t * L z u (Dynamics.timeGridNode t T N_t n)).choose

private lemma optimalDiscreteStep_mem {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) :
    optimalDiscreteStep t T N_t step L g U_fin hU n z ∈ U_fin :=
  (Finset.exists_mem_eq_inf' hU _).choose_spec.1

private lemma optimalDiscreteStep_eq_inf {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) :
    U_fin.inf' hU (fun u ↦
      discreteHJB t T N_t step L g U_fin hU (n + 1) (step n z u) +
        Dynamics.timeGridStep t T N_t * L z u (Dynamics.timeGridNode t T N_t n)) =
      discreteHJB t T N_t step L g U_fin hU (n + 1)
        (step n z (optimalDiscreteStep t T N_t step L g U_fin hU n z)) +
        Dynamics.timeGridStep t T N_t *
          L z (optimalDiscreteStep t T N_t step L g U_fin hU n z)
            (Dynamics.timeGridNode t T N_t n) :=
  (Finset.exists_mem_eq_inf' hU _).choose_spec.2

private noncomputable def optimalBranchPair {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) : ℕ → E × U_sp
  | 0 => (z, optimalDiscreteStep t T N_t step L g U_fin hU n z)
  | k + 1 =>
    let prev := optimalBranchPair t T N_t step L g U_fin hU n z k
    let z' := step (n + k) prev.1 prev.2
    (z', optimalDiscreteStep t T N_t step L g U_fin hU (n + k + 1) z')

/-- Optimal discrete tree-branch control sequence starting from `(n, z)`, obtained by following the
stored minimizing branch actions across levels (`KS_JSC.tex` lines 694–697). -/
noncomputable def optimalDiscreteControl {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) (m : ℕ) : U_sp :=
  (optimalBranchPair t T N_t step L g U_fin hU n z (m - n)).2

/-- Every action of `optimalDiscreteControl` belongs to the finite control set `U_fin`. -/
theorem optimalDiscreteControl_mem {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) (m : ℕ) :
    optimalDiscreteControl t T N_t step L g U_fin hU n z m ∈ U_fin := by
  rw [optimalDiscreteControl]
  cases m - n with
  | zero => exact optimalDiscreteStep_mem t T N_t step L g U_fin hU n z
  | succ k => exact optimalDiscreteStep_mem t T N_t step L g U_fin hU (n + k + 1) _

private lemma optimalDiscreteControl_shift_eq {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) (z : E) :
    ∀ k, optimalDiscreteControl t T N_t step L g U_fin hU n z (n + 1 + k) =
      optimalDiscreteControl t T N_t step L g U_fin hU (n + 1)
        (step n z (optimalDiscreteStep t T N_t step L g U_fin hU n z)) (n + 1 + k) := by
  intro k
  suffices hpair : ∀ j, optimalBranchPair t T N_t step L g U_fin hU n z (j + 1) =
      optimalBranchPair t T N_t step L g U_fin hU (n + 1)
        (step n z (optimalDiscreteStep t T N_t step L g U_fin hU n z)) j by
    rw [optimalDiscreteControl, optimalDiscreteControl, show n + 1 + k - n = k + 1 by omega,
      show n + 1 + k - (n + 1) = k by omega, hpair k]
  intro j
  induction j with
  | zero => simp [optimalBranchPair]
  | succ j ih =>
    conv_lhs => rw [optimalBranchPair]
    conv_rhs => rw [optimalBranchPair]
    rw [ih, show n + (j + 1) = n + 1 + j by omega]

/-- Exact Bellman optimality: `discreteHJB` equals the discrete rollout cost of
`optimalDiscreteControl` (`KS_JSC.tex` lines 426–433, 676–697). -/
theorem discreteHJB_eq_discreteRolloutCost_optimal {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (n : ℕ) :
    ∀ z : E, discreteHJB t T N_t step L g U_fin hU n z =
      discreteRolloutCost t T N_t step L g n z
        (optimalDiscreteControl t T N_t step L g U_fin hU n z) := by
  induction hrem : N_t - n generalizing n with
  | zero =>
    intro z; have hn : N_t ≤ n := Nat.le_of_sub_eq_zero hrem
    rw [discreteHJB_of_ge t T N_t step L g U_fin hU hn,
      discreteRolloutCost_of_ge t T N_t step L g hn]
  | succ m ih =>
    intro z
    have hn : n < N_t := by omega
    have hrem' : N_t - (n + 1) = m := by omega
    set u_opt := optimalDiscreteControl t T N_t step L g U_fin hU n z
    have hu0 : u_opt n = optimalDiscreteStep t T N_t step L g U_fin hU n z := by
      simp [u_opt, optimalDiscreteControl, optimalBranchPair]
    rw [discreteHJB_of_lt t T N_t step L g U_fin hU hn,
      optimalDiscreteStep_eq_inf t T N_t step L g U_fin hU n z,
      discreteRolloutCost_of_lt t T N_t step L g hn, hu0]
    set z₁ := step n z (optimalDiscreteStep t T N_t step L g U_fin hU n z)
    set u₁ := optimalDiscreteControl t T N_t step L g U_fin hU (n + 1) z₁
    have hcost_eq : discreteRolloutCost t T N_t step L g (n + 1) z₁ u_opt =
        discreteRolloutCost t T N_t step L g (n + 1) z₁ u₁ := by
      have hshift : ∀ k, u_opt (n + 1 + k) = u₁ (n + 1 + k) :=
        optimalDiscreteControl_shift_eq t T N_t step L g U_fin hU n z
      simp only [discreteRolloutCost_def, hshift]
    rw [hcost_eq, ← ih (n + 1) hrem' z₁]

/-- One-step branch recurrence along the base-`M` TSA tree (`KS_JSC.tex` lines 406–407): rolling
out `n + 1` steps along the control history of child `idx : Fin (M ^ (n + 1))` equals one Euler
step with `u_grid digit` from the `n`-step rollout along `parent = ⌊idx / M⌋`. -/
theorem tsaTrajectory_branch_succ {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (x : E) {M : ℕ} [NeZero M]
    (u_grid : Fin M → U_sp) (n : ℕ) (idx : Fin (M ^ (n + 1))) :
    let parent : Fin (M ^ n) :=
      ⟨tsaParentIndex M idx.1,
        by rw [tsaParentIndex_def]; exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact idx.2)⟩
    let digit : Fin M :=
      ⟨tsaControlDigit M idx.1, by rw [tsaControlDigit_def]; exact Nat.mod_lt _ (NeZero.pos M)⟩
    tsaTrajectory t T N_t f x
        (fun k ↦ if k < n + 1 then u_grid (tsaBranchControlFin (n + 1) idx.1 k) else u_grid digit)
        (n + 1) =
      eulerStep (Dynamics.timeGridStep t T N_t) f (Dynamics.timeGridNode t T N_t n)
        (tsaTrajectory t T N_t f x
          (fun k ↦ if k < n then u_grid (tsaBranchControlFin n parent.1 k) else u_grid digit) n)
        (u_grid digit) := by
  intro parent digit
  rw [tsaTrajectory_succ]
  have hlast :
      (if n < n + 1 then u_grid (tsaBranchControlFin (n + 1) idx.1 n) else u_grid digit) =
        u_grid digit := by
    simp only [Nat.lt_succ_self, ↓reduceIte]
    congr 1
    apply Fin.ext
    simp [digit, val_tsaBranchControlFin, tsaControlDigit_apply, tsaBranchNodeIndex_apply]
  have hcongr :
      tsaTrajectory t T N_t f x
          (fun k ↦ if k < n + 1 then u_grid (tsaBranchControlFin (n + 1) idx.1 k) else u_grid digit)
          n =
        tsaTrajectory t T N_t f x
          (fun k ↦ if k < n then u_grid (tsaBranchControlFin n parent.1 k) else u_grid digit)
          n := by
    rw [tsaTrajectory_def, tsaTrajectory_def]
    refine Dynamics.stateRollout_congr_control fun k hk ↦ ?_
    simp only [hk, Nat.lt_succ_of_lt hk, ↓reduceIte]
    congr 1
    apply Fin.ext
    simp only [parent, tsaParentIndex_apply, val_tsaBranchControlFin, tsaControlDigit_apply,
      tsaBranchNodeIndex_apply, show (n + 1) - (k + 1) = 1 + (n - (k + 1)) by omega,
      pow_add, pow_one, Nat.div_div_eq_div_mul]
  rw [hlast, hcongr]

end TSATreeAndBellman

/-! ### 2. Geometric Pruning and Isometric HO-POD Lifting (Section 5.1) -/

section GeometricPruning

/-- Geometric tree-pruning merge criterion `‖z₁ - z₂‖ ≤ ε` (`KS_JSC.tex` lines 770–772). -/
def IsGeometricallyClose {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (z₁ z₂ : E) : Prop :=
  ‖z₁ - z₂‖ ≤ ε

/-- Definitional expansion of `IsGeometricallyClose`. -/
theorem isGeometricallyClose_def {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (z₁ z₂ : E) :
    IsGeometricallyClose ε z₁ z₂ = (‖z₁ - z₂‖ ≤ ε) := by rfl

@[simp, grind =]
theorem isGeometricallyClose_iff {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ} {z₁ z₂ : E} :
    IsGeometricallyClose ε z₁ z₂ ↔ ‖z₁ - z₂‖ ≤ ε := by rfl

/-- Symmetry of the geometric pruning relation `IsGeometricallyClose`. -/
theorem IsGeometricallyClose.symm {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ} {z₁ z₂ : E}
    (h : IsGeometricallyClose ε z₁ z₂) : IsGeometricallyClose ε z₂ z₁ := by
  rw [isGeometricallyClose_iff, norm_sub_rev]; exact h

/-- First-order geometric pruning threshold `ε = C * Δt^2` (`KS_JSC.tex` line 773). -/
def geomPruningThreshold (C dt : ℝ) : ℝ := C * dt ^ 2

/-- Definitional expansion of `geomPruningThreshold`. -/
theorem geomPruningThreshold_def (C dt : ℝ) : geomPruningThreshold C dt = C * dt ^ 2 := by rfl

@[simp, grind =]
theorem geomPruningThreshold_apply (C dt : ℝ) : geomPruningThreshold C dt = C * dt ^ 2 := by rfl

/-- When all mode basis matrices `V m` have orthonormal columns, `hoPodLift V` preserves Frobenius
distances isometrically (`KS_JSC.tex` lines 774–776). -/
theorem frobeniusNorm_hoPodLift_sub {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols) (Z₁ Z₂ : TensorIdx d k → ℝ) :
    Matrix.frobeniusNorm (hoPodLift V Z₁ - hoPodLift V Z₂) =
      Matrix.frobeniusNorm (Z₁ - Z₂) := by
  rw [hoPodLift_def, hoPodLift_def, ← Matrix.multilinearContract_sub,
    Matrix.frobeniusNorm_multilinearContract_of_isOrthonormalCols hV]

/-- Geometric pruning in the reduced array space coincides with exact Frobenius-norm geometric
pruning of the lifted full-order states whenever each `V m` has orthonormal columns. -/
theorem frobeniusNorm_hoPodLift_sub_le_iff {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols) (Z₁ Z₂ : TensorIdx d k → ℝ) (ε : ℝ) :
    Matrix.frobeniusNorm (hoPodLift V Z₁ - hoPodLift V Z₂) ≤ ε ↔
      Matrix.frobeniusNorm (Z₁ - Z₂) ≤ ε := by
  rw [frobeniusNorm_hoPodLift_sub hV]

end GeometricPruning

/-! ### 3. Statistical Pruning, Algorithm 1 Monotonicity, and Sharp Lower Bound (Section 5.2) -/

section StatisticalPruning

/-- Lowest-value node retention property (`KS_JSC.tex` line 782): at each time level `n ≤ N_t`,
`T_ret n ⊆ T_lvl n` and every node `z ∈ T_lvl n` is dominated in value by some retained node
`z_tilde ∈ T_ret n`. -/
def IsLowestValueRetention {E : Type*} (V_lvl : ℕ → E → ℝ) (N_t : ℕ)
    (T_lvl T_ret : ℕ → Finset E) : Prop :=
  ∀ n ≤ N_t, T_ret n ⊆ T_lvl n ∧
    ∀ z ∈ T_lvl n, ∃ z_tilde ∈ T_ret n, V_lvl n z_tilde ≤ V_lvl n z

/-- Definitional expansion of `IsLowestValueRetention`. -/
theorem isLowestValueRetention_def {E : Type*} (V_lvl : ℕ → E → ℝ) (N_t : ℕ)
    (T_lvl T_ret : ℕ → Finset E) :
    IsLowestValueRetention V_lvl N_t T_lvl T_ret =
      (∀ n ≤ N_t, T_ret n ⊆ T_lvl n ∧
        ∀ z ∈ T_lvl n, ∃ z_tilde ∈ T_ret n, V_lvl n z_tilde ≤ V_lvl n z) := by rfl

@[simp, grind =]
theorem isLowestValueRetention_iff {E : Type*} {V_lvl : ℕ → E → ℝ} {N_t : ℕ}
    {T_lvl T_ret : ℕ → Finset E} :
    IsLowestValueRetention V_lvl N_t T_lvl T_ret ↔
      ∀ n ≤ N_t, T_ret n ⊆ T_lvl n ∧
        ∀ z ∈ T_lvl n, ∃ z_tilde ∈ T_ret n, V_lvl n z_tilde ≤ V_lvl n z := by rfl

/-- Retaining sublevel sets `{z ∈ T_lvl n | V_lvl n z ≤ θ n}` for any threshold `θ n` at least the
level minimum satisfies `IsLowestValueRetention` (`KS_JSC.tex` line 782). -/
theorem isLowestValueRetention_filter_le {E : Type*} (V_lvl : ℕ → E → ℝ) (N_t : ℕ)
    (T_lvl : ℕ → Finset E) (hT : ∀ n ≤ N_t, (T_lvl n).Nonempty) (θ : ℕ → ℝ)
    (hθ : ∀ n (hn : n ≤ N_t), (T_lvl n).inf' (hT n hn) (V_lvl n) ≤ θ n) :
    IsLowestValueRetention V_lvl N_t T_lvl
      (fun n ↦ (T_lvl n).filter fun z ↦ V_lvl n z ≤ θ n) := by
  intro n hn
  refine ⟨Finset.filter_subset _ _, fun z hz ↦ ?_⟩
  obtain ⟨z_min, hz_mem, hz_eq⟩ := Finset.exists_mem_eq_inf' (hT n hn) (V_lvl n)
  exact ⟨z_min, Finset.mem_filter.mpr ⟨hz_mem, by linarith [hθ n hn]⟩,
    hz_eq ▸ Finset.inf'_le (V_lvl n) hz⟩

/-- Componentwise lower corner `i ↦ min_{z ∈ S} z_i` of a retained node set `S`
(`\eqref{statistical}`, `KS_JSC.tex` line 789). -/
def statisticalBoxLower {ι : Type*} (S : Finset (ι → ℝ)) (hS : S.Nonempty) (i : ι) : ℝ :=
  S.inf' hS fun z ↦ z i

/-- Componentwise upper corner `i ↦ max_{z ∈ S} z_i` of a retained node set `S`
(`\eqref{statistical}`, `KS_JSC.tex` line 789). -/
def statisticalBoxUpper {ι : Type*} (S : Finset (ι → ℝ)) (hS : S.Nonempty) (i : ι) : ℝ :=
  S.sup' hS fun z ↦ z i

/-- Componentwise statistical bounding-box constraint
`min_{z̃ ∈ S} z̃_i ≤ z_i ≤ max_{z̃ ∈ S} z̃_i` (`\eqref{statistical}`, `KS_JSC.tex`
lines 788–791). -/
def InStatisticalBox {ι : Type*} (S : Finset (ι → ℝ)) (hS : S.Nonempty) (z : ι → ℝ) : Prop :=
  ∀ i : ι, statisticalBoxLower S hS i ≤ z i ∧ z i ≤ statisticalBoxUpper S hS i

/-- Definitional expansion of `InStatisticalBox`. -/
theorem inStatisticalBox_def {ι : Type*} (S : Finset (ι → ℝ)) (hS : S.Nonempty) (z : ι → ℝ) :
    InStatisticalBox S hS z =
      (∀ i : ι, statisticalBoxLower S hS i ≤ z i ∧ z i ≤ statisticalBoxUpper S hS i) := by rfl

@[simp, grind =]
theorem inStatisticalBox_iff {ι : Type*} {S : Finset (ι → ℝ)} {hS : S.Nonempty} {z : ι → ℝ} :
    InStatisticalBox S hS z ↔
      ∀ i : ι, statisticalBoxLower S hS i ≤ z i ∧ z i ≤ statisticalBoxUpper S hS i := by rfl

/-- Every retained node `z ∈ S` lies inside `InStatisticalBox S hS`. -/
theorem mem_implies_inStatisticalBox {ι : Type*} {S : Finset (ι → ℝ)} (hS : S.Nonempty)
    {z : ι → ℝ} (hz : z ∈ S) : InStatisticalBox S hS z := fun i ↦
  ⟨Finset.inf'_le (fun w : ι → ℝ ↦ w i) hz, Finset.le_sup' (fun w : ι → ℝ ↦ w i) hz⟩

/-- Backward dynamic programming value function `V^n(z) ∈ ℝ ∪ {+∞}` under levelwise state
constraints `Ω n` active for `N_start ≤ n ≤ N_t`, assigning `⊤` to state-infeasible branches
(`KS_JSC.tex` lines 788–793). -/
noncomputable def constrainedDiscreteHJB {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (N_start : ℕ) (Ω : ℕ → Set E) : ℕ → E → WithTop ℝ
  | n, z => by
      classical
      exact if (N_start ≤ n ∧ n ≤ N_t) → z ∈ Ω n then
        if _h : n < N_t then U_fin.inf fun u ↦
          constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω (n + 1) (step n z u) +
            ((Dynamics.timeGridStep t T N_t *
              L z u (Dynamics.timeGridNode t T N_t n) : ℝ) : WithTop ℝ)
        else (g z : WithTop ℝ)
      else ⊤
termination_by n _ => N_t - n

private lemma constrainedDiscreteHJB_of_ge {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (N_start : ℕ) (Ω : ℕ → Set E) {n : ℕ} (hn : N_t ≤ n) {z : E}
    (hz : (N_start ≤ n ∧ n ≤ N_t) → z ∈ Ω n) :
    constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z = (g z : WithTop ℝ) := by
  rw [constrainedDiscreteHJB]
  split_ifs with hlt <;> [exact absurd hlt (not_lt_of_ge hn); rfl]

private lemma constrainedDiscreteHJB_of_lt {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (N_start : ℕ) (Ω : ℕ → Set E) {n : ℕ} (hn : n < N_t) {z : E}
    (hz : (N_start ≤ n ∧ n ≤ N_t) → z ∈ Ω n) :
    constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z =
      U_fin.inf fun u ↦
        constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω (n + 1) (step n z u) +
          ((Dynamics.timeGridStep t T N_t *
              L z u (Dynamics.timeGridNode t T N_t n) : ℝ) : WithTop ℝ) := by
  rw [constrainedDiscreteHJB]; split_ifs; rfl

/-- On the unconstrained state family `fun _ ↦ Set.univ`, `constrainedDiscreteHJB` agrees with
`discreteHJB` at every `(n, z)`. -/
theorem constrainedDiscreteHJB_univ_eq_discreteHJB {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (hU : U_fin.Nonempty) (N_start n : ℕ) :
    ∀ z : E, constrainedDiscreteHJB t T N_t step L g U_fin N_start (fun _ ↦ Set.univ) n z =
      (discreteHJB t T N_t step L g U_fin hU n z : WithTop ℝ) := by
  induction hrem : N_t - n generalizing n with
  | zero =>
    intro z; have hn : N_t ≤ n := Nat.le_of_sub_eq_zero hrem
    rw [constrainedDiscreteHJB_of_ge t T N_t step L g U_fin N_start _ hn (fun _ ↦ trivial),
      discreteHJB_of_ge t T N_t step L g U_fin hU hn]
  | succ m ih =>
    intro z
    have hn : n < N_t := by omega
    have hrem' : N_t - (n + 1) = m := by omega
    rw [constrainedDiscreteHJB_of_lt t T N_t step L g U_fin N_start _ hn (fun _ ↦ trivial),
      discreteHJB_of_lt t T N_t step L g U_fin hU hn, ← Finset.inf'_eq_inf hU]
    have hcongr :
        (fun u ↦ constrainedDiscreteHJB t T N_t step L g U_fin N_start (fun _ ↦ Set.univ)
            (n + 1) (step n z u) + ((Dynamics.timeGridStep t T N_t *
            L z u (Dynamics.timeGridNode t T N_t n) : ℝ) : WithTop ℝ)) =
        fun u ↦ ((discreteHJB t T N_t step L g U_fin hU (n + 1) (step n z u) +
            Dynamics.timeGridStep t T N_t * L z u (Dynamics.timeGridNode t T N_t n) : ℝ) :
            WithTop ℝ) := by ext u; rw [ih (n + 1) hrem' (step n z u), WithTop.coe_add]
    rw [hcongr]
    refine le_antisymm ?_ (Finset.le_inf' hU _ fun u hu ↦
      WithTop.coe_le_coe.mpr (Finset.inf'_le _ hu))
    obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf' hU fun u ↦
      discreteHJB t T N_t step L g U_fin hU (n + 1) (step n z u) +
        Dynamics.timeGridStep t T N_t * L z u (Dynamics.timeGridNode t T N_t n)
    rw [hmin]; exact Finset.inf'_le _ hu₀

/-- Any discrete rollout using controls in `U_fin` whose states satisfy `Ω` on `[N_start, N_t]`
upper-bounds `constrainedDiscreteHJB` (`KS_JSC.tex` lines 788–796). -/
theorem constrainedDiscreteHJB_le_rolloutCost {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (N_start : ℕ) (Ω : ℕ → Set E) (n : ℕ) :
    ∀ (z : E) {u : ℕ → U_sp},
      (∀ k < N_t - n, u (n + k) ∈ U_fin) →
      (∀ k ≤ N_t - n, (N_start ≤ n + k ∧ n + k ≤ N_t) →
        Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) k ∈ Ω (n + k)) →
      constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z ≤
        (discreteRolloutCost t T N_t step L g n z u : WithTop ℝ) := by
  induction hrem : N_t - n generalizing n with
  | zero =>
    intro z u _ hfeas; have hn : N_t ≤ n := Nat.le_of_sub_eq_zero hrem
    rw [constrainedDiscreteHJB_of_ge t T N_t step L g U_fin N_start Ω hn
        (by simpa using hfeas 0 (Nat.zero_le _)), discreteRolloutCost_of_ge t T N_t step L g hn]
  | succ m ih =>
    intro z u hu hfeas
    have hn : n < N_t := by omega
    have hrem' : N_t - (n + 1) = m := by omega
    rw [constrainedDiscreteHJB_of_lt t T N_t step L g U_fin N_start Ω hn
        (by simpa using hfeas 0 (Nat.zero_le _)),
      discreteRolloutCost_of_lt t T N_t step L g hn, WithTop.coe_add]
    refine (Finset.inf_le (by simpa using hu 0 (by omega))).trans (add_le_add ?_ le_rfl)
    have hroll : ∀ k,
        Dynamics.stateRollout (fun j ↦ step (n + 1 + j)) (step n z (u n))
          (fun j ↦ u (n + 1 + j)) k =
          Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) (k + 1) := by
      intro k; have h := Dynamics.stateRollout_add (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) 1 k
      rw [Nat.add_comm 1 k] at h; simpa [Nat.add_assoc, Nat.add_comm 1] using h.symm
    exact ih (n + 1) hrem' (step n z (u n)) (u := u)
      (fun k hk ↦ by simpa [Nat.add_right_comm, Nat.add_assoc] using hu (k + 1) (by omega))
      (fun k hk hcond ↦ by
        rw [hroll k]; have hidx : n + (k + 1) = n + 1 + k := by omega
        rw [← hidx] at hcond ⊢; exact hfeas (k + 1) (by omega) hcond)

/-- Statistical-pruning monotonicity step (`KS_JSC.tex` lines 793–796): when the control grid is
refined (`U_k ⊆ U_next`) and an optimal trajectory `u_k` of iteration `k` (with initial cost
`V_k = discreteRolloutCost ... 0 x₀ u_k`) stays inside the retained statistical box `T_ret` for
`N_start ≤ n ≤ N_t`, the iteration-`(k + 1)` constrained value at `(0, x₀)` is finite and satisfies
`V_{k+1}^0(x₀) ≤ V_k^0(x₀)`. -/
theorem constrainedDiscreteHJB_antitone_step {ι U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → (ι → ℝ) → U_sp → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ)
    (g : (ι → ℝ) → ℝ) {U_k U_next : Finset U_sp} (hU_sub : U_k ⊆ U_next)
    (N_start : ℕ) (T_ret : ℕ → Finset (ι → ℝ))
    (hT_ret : ∀ n, N_start ≤ n → n ≤ N_t → (T_ret n).Nonempty)
    (x₀ : ι → ℝ) {u_k : ℕ → U_sp} (hu_k : ∀ m < N_t, u_k m ∈ U_k)
    (hbox : ∀ n (hn₁ : N_start ≤ n) (hn₂ : n ≤ N_t),
      InStatisticalBox (T_ret n) (hT_ret n hn₁ hn₂) (Dynamics.stateRollout step x₀ u_k n)) :
    ∃ v_next : ℝ,
      constrainedDiscreteHJB t T N_t step L g U_next N_start
          (fun n ↦ {z | ∀ (hn₁ : N_start ≤ n) (hn₂ : n ≤ N_t),
            InStatisticalBox (T_ret n) (hT_ret n hn₁ hn₂) z}) 0 x₀ = (v_next : WithTop ℝ) ∧
        v_next ≤ discreteRolloutCost t T N_t step L g 0 x₀ u_k := by
  have hle := constrainedDiscreteHJB_le_rolloutCost t T N_t step L g U_next N_start
    (fun n ↦ {z | ∀ (hn₁ : N_start ≤ n) (hn₂ : n ≤ N_t),
      InStatisticalBox (T_ret n) (hT_ret n hn₁ hn₂) z}) 0 x₀ (u := u_k)
    (fun m hm ↦ by rw [Nat.zero_add]; exact hU_sub (hu_k m (by simpa using hm)))
    (fun n _ _ hn₁ hn₂ ↦ by simpa only [Nat.zero_add] using hbox n (by omega) (by omega))
  obtain ⟨v_next, hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  exact ⟨v_next, hv.symm, WithTop.coe_le_coe.mp (hv ▸ hle)⟩

private lemma feasible_of_constrainedDiscreteHJB_ne_top {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ) (U_fin : Finset U_sp)
    (N_start : ℕ) (Ω : ℕ → Set E) {n : ℕ} {z : E}
    (hne : constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z ≠ ⊤) :
    (N_start ≤ n ∧ n ≤ N_t) → z ∈ Ω n := by
  by_contra hnot; apply hne; rw [constrainedDiscreteHJB]; split_ifs; rfl

/-- Whenever `constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z ≠ ⊤`, there exists an
admissible control sequence starting from `(n, z)` whose states satisfy `Ω` on `[N_start, N_t]` and
whose rollout cost realizes `constrainedDiscreteHJB`. -/
theorem exists_rollout_eq_constrainedDiscreteHJB {E U_sp : Type*} [Nonempty U_sp]
    (t T : ℝ) (N_t : ℕ) (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U_fin : Finset U_sp) (N_start : ℕ) (Ω : ℕ → Set E) (n : ℕ) :
    ∀ z : E, constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z ≠ ⊤ →
      ∃ u : ℕ → U_sp, (∀ k < N_t - n, u (n + k) ∈ U_fin) ∧
        (∀ k ≤ N_t - n, (N_start ≤ n + k ∧ n + k ≤ N_t) →
          Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) k ∈ Ω (n + k)) ∧
        constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω n z =
          (discreteRolloutCost t T N_t step L g n z u : WithTop ℝ) := by
  induction hrem : N_t - n generalizing n with
  | zero =>
    intro z hne; have hn : N_t ≤ n := Nat.le_of_sub_eq_zero hrem
    have hz := feasible_of_constrainedDiscreteHJB_ne_top t T N_t step L g U_fin N_start Ω hne
    refine ⟨fun _ ↦ Classical.arbitrary U_sp, fun k hk ↦ by omega, fun k hk hc ↦ ?_, ?_⟩
    · obtain rfl : k = 0 := by omega
      simpa using hz hc
    · rw [constrainedDiscreteHJB_of_ge t T N_t step L g U_fin N_start Ω hn hz,
        discreteRolloutCost_of_ge t T N_t step L g hn]
  | succ m ih =>
    intro z hne
    have hn : n < N_t := by omega
    have hrem' : N_t - (n + 1) = m := by omega
    have hz := feasible_of_constrainedDiscreteHJB_ne_top t T N_t step L g U_fin N_start Ω hne
    rw [constrainedDiscreteHJB_of_lt t T N_t step L g U_fin N_start Ω hn hz] at hne ⊢
    have hU : U_fin.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (by simp [h0])
    rw [← Finset.inf'_eq_inf hU] at hne ⊢
    obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf' hU fun u ↦
      constrainedDiscreteHJB t T N_t step L g U_fin N_start Ω (n + 1) (step n z u) +
        ((Dynamics.timeGridStep t T N_t * L z u (Dynamics.timeGridNode t T N_t n) : ℝ) :
          WithTop ℝ)
    rw [hmin] at hne ⊢
    obtain ⟨u₁, hu₁, hfeas₁, hcost₁⟩ :=
      ih (n + 1) hrem' (step n z u₀) (fun h ↦ hne (by simp [h]))
    classical
    let u : ℕ → U_sp := fun j ↦ if j = n then u₀ else u₁ j
    have hu_shift : ∀ j, u (n + 1 + j) = u₁ (n + 1 + j) := fun j ↦ by
      have hne_j : n + 1 + j ≠ n := by omega
      simp [u, hne_j]
    have hu_zero : u n = u₀ := by simp [u]
    refine ⟨u, fun k hk ↦ ?_, fun k hk hc ↦ ?_, ?_⟩
    · cases k with
      | zero => simpa [hu_zero] using hu₀
      | succ k' =>
        rw [show n + (k' + 1) = n + 1 + k' by omega, hu_shift]; exact hu₁ k' (by omega)
    · cases k with
      | zero => simpa using hz hc
      | succ k' =>
        have hadd := Dynamics.stateRollout_add (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) 1 k'
        rw [Nat.add_comm 1 k'] at hadd
        have hstep_eq : (fun j ↦ step (n + (1 + j))) = fun j ↦ step (n + 1 + j) :=
          funext fun j ↦ by rw [Nat.add_assoc]
        have hu_eq : (fun j ↦ u (n + (1 + j))) = fun j ↦ u₁ (n + 1 + j) :=
          funext fun j ↦ by rw [← Nat.add_assoc, hu_shift]
        have hbase : Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) 1 =
            step n z u₀ := by simp [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, hu_zero]
        rw [hstep_eq, hu_eq, hbase] at hadd
        have hidx : n + (k' + 1) = n + 1 + k' := by omega
        rw [hadd, hidx]; exact hfeas₁ k' (by omega) (hidx ▸ hc)
    · have hcost_eq : discreteRolloutCost t T N_t step L g (n + 1) (step n z u₀) u =
          discreteRolloutCost t T N_t step L g (n + 1) (step n z u₀) u₁ := by
        simp only [discreteRolloutCost_def, hu_shift]
      rw [discreteRolloutCost_of_lt t T N_t step L g hn, hu_zero, hcost_eq, WithTop.coe_add, hcost₁]

/-- Direct `WithTop ℝ` monotonicity step on `constrainedDiscreteHJB` across statistical-pruning
iterations (`KS_JSC.tex` lines 793–796): if `U_k ⊆ U_next` and a trajectory `u_k` bounded by
`V_k^0(x₀)` stays in `T_ret` for `N_start ≤ n ≤ N_t`, then `V_{k+1}^0(x₀) ≤ V_k^0(x₀)`. -/
theorem constrainedDiscreteHJB_succ_le {ι U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → (ι → ℝ) → U_sp → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    {U_k U_next : Finset U_sp} (hU_sub : U_k ⊆ U_next) (N_start : ℕ)
    (Ω_k : ℕ → Set (ι → ℝ)) (T_ret : ℕ → Finset (ι → ℝ))
    (hT_ret : ∀ n, N_start ≤ n → n ≤ N_t → (T_ret n).Nonempty) (x₀ : ι → ℝ)
    {u_k : ℕ → U_sp} (hu_k : ∀ m < N_t, u_k m ∈ U_k)
    (hopt : (discreteRolloutCost t T N_t step L g 0 x₀ u_k : WithTop ℝ) ≤
      constrainedDiscreteHJB t T N_t step L g U_k N_start Ω_k 0 x₀)
    (hret : ∀ n, N_start ≤ n → n ≤ N_t → Dynamics.stateRollout step x₀ u_k n ∈ T_ret n) :
    constrainedDiscreteHJB t T N_t step L g U_next N_start
        (fun n ↦ {z | ∀ (hn₁ : N_start ≤ n) (hn₂ : n ≤ N_t),
          InStatisticalBox (T_ret n) (hT_ret n hn₁ hn₂) z}) 0 x₀ ≤
      constrainedDiscreteHJB t T N_t step L g U_k N_start Ω_k 0 x₀ := by
  obtain ⟨v_next, hv_eq, hv_le⟩ := constrainedDiscreteHJB_antitone_step t T N_t step L g hU_sub
    N_start T_ret hT_ret x₀ hu_k fun n hn₁ hn₂ ↦
      mem_implies_inStatisticalBox (hT_ret n hn₁ hn₂) (hret n hn₁ hn₂)
  rw [hv_eq]; exact (WithTop.coe_le_coe.mpr hv_le).trans hopt

/-- Direct `Antitone` theorem on `constrainedDiscreteHJB` across iterations `k ↦ k + 1`
(`KS_JSC.tex` lines 793–796): when `U_seq` is monotone, `Ω_seq (k + 1)` is the statistical
bounding-box constraint from `T_ret k`, and each finite iteration admits a minimizing trajectory
staying in `T_ret k`, `constrainedDiscreteHJB` is antitone (and finite when step `0` is). -/
theorem constrainedDiscreteHJB_antitone {ι U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step : ℕ → (ι → ℝ) → U_sp → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_seq : ℕ → Finset U_sp) (hU_mono : Monotone U_seq) (N_start : ℕ)
    (T_ret : ℕ → ℕ → Finset (ι → ℝ))
    (hT_ret : ∀ k n, N_start ≤ n → n ≤ N_t → (T_ret k n).Nonempty)
    (Ω_seq : ℕ → ℕ → Set (ι → ℝ))
    (hΩ_succ : ∀ k n, Ω_seq (k + 1) n = {z | ∀ (hn₁ : N_start ≤ n) (hn₂ : n ≤ N_t),
      InStatisticalBox (T_ret k n) (hT_ret k n hn₁ hn₂) z})
    (x₀ : ι → ℝ)
    (hstep : ∀ k,
      constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ ≠ ⊤ →
      ∃ u_k : ℕ → U_sp, (∀ m < N_t, u_k m ∈ U_seq k) ∧
        (discreteRolloutCost t T N_t step L g 0 x₀ u_k : WithTop ℝ) ≤
          constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ ∧
        (∀ n, N_start ≤ n → n ≤ N_t → Dynamics.stateRollout step x₀ u_k n ∈ T_ret k n)) :
    Antitone (fun k ↦ constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀) ∧
      (constrainedDiscreteHJB t T N_t step L g (U_seq 0) N_start (Ω_seq 0) 0 x₀ ≠ ⊤ →
        Antitone (fun k ↦
          (constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀).untopD 0) ∧
          ∀ k, constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ ≠ ⊤) := by
  have hsucc : ∀ k,
      constrainedDiscreteHJB t T N_t step L g (U_seq (k + 1)) N_start (Ω_seq (k + 1)) 0 x₀ ≤
        constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ := by
    intro k
    by_cases hk : constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ = ⊤
    · simp [hk]
    · obtain ⟨u_k, hu_k, hopt, hret⟩ := hstep k hk
      rw [funext (hΩ_succ k)]
      exact constrainedDiscreteHJB_succ_le t T N_t step L g (hU_mono (Nat.le_succ k)) N_start
        (Ω_seq k) (T_ret k) (hT_ret k) x₀ hu_k hopt hret
  have hanti : Antitone (fun k ↦
      constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀) :=
    antitone_nat_of_succ_le hsucc
  refine ⟨hanti, fun h0 ↦ ?_⟩
  have hfin : ∀ k, constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ ≠ ⊤ :=
    fun k ↦ ne_top_of_le_ne_top h0 (hanti (Nat.zero_le k))
  refine ⟨antitone_nat_of_succ_le fun k ↦ ?_, hfin⟩
  obtain ⟨v₁, hv₁⟩ := WithTop.ne_top_iff_exists.mp (hfin (k + 1))
  obtain ⟨v₀, hv₀⟩ := WithTop.ne_top_iff_exists.mp (hfin k)
  have hle := hsucc k; rw [← hv₁, ← hv₀] at hle ⊢
  simpa using WithTop.coe_le_coe.mp hle

/-- Genuine-carrier counterexample to the unamended lower bound `V_k^n(x) ≥ -T M_f - M_g` in
`KS_JSC.tex` line 799: on `[t, T] = [0, 1]` with `N_t = 1`, `f = 0` (`M_f = 0`), `L = -1`
(`M_L = 1`), and `g = 0` (`M_g = 0`), both `IsBoundedControlProblem` and
`IsStateLipschitzControlProblem` hold while `discreteHJB = -1 < 0 = -T * M_f - M_g`. -/
theorem discreteHJB_lt_neg_T_Mf :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let L : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ -1
    let g : ℝ → ℝ := fun _ ↦ 0
    let U_fin : Finset ℝ := {0}
    IsBoundedControlProblem f L g (↑U_fin : Set ℝ) 0 1 0 1 0 ∧
      IsStateLipschitzControlProblem f L g (↑U_fin : Set ℝ) 0 1 0 0 0 ∧
      discreteHJB 0 1 1 (fun k z u ↦ eulerStep (Dynamics.timeGridStep 0 1 1) f
          (Dynamics.timeGridNode 0 1 1 k) z u)
        L g U_fin (Finset.singleton_nonempty 0) 0 (0 : ℝ) = -1 ∧
      (-1 : ℝ) < -(1 : ℝ) * 0 - 0 := by
  refine ⟨by simp [isBoundedControlProblem_iff], by simp [isStateLipschitzControlProblem_iff],
    ?_, by norm_num⟩
  rw [discreteHJB_of_lt _ _ _ _ _ _ _ _ (by omega : 0 < 1)]
  simp [discreteHJB_of_ge, Dynamics.timeGridStep_apply]

/-- Constrained-HJB counterpart of `discreteHJB_lt_neg_T_Mf` on the trivial state constraint
`fun _ ↦ Set.univ`, showing `constrainedDiscreteHJB ... 0 0 = (-1 : WithTop ℝ) < 0`
(`KS_JSC.tex` line 799). -/
theorem constrainedDiscreteHJB_lt_neg_T_Mf :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let L : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ -1
    let g : ℝ → ℝ := fun _ ↦ 0
    let U_fin : Finset ℝ := {0}
    IsBoundedControlProblem f L g (↑U_fin : Set ℝ) 0 1 0 1 0 ∧
      IsStateLipschitzControlProblem f L g (↑U_fin : Set ℝ) 0 1 0 0 0 ∧
      constrainedDiscreteHJB 0 1 1 (fun k z u ↦ eulerStep (Dynamics.timeGridStep 0 1 1) f
          (Dynamics.timeGridNode 0 1 1 k) z u)
        L g U_fin 0 (fun _ ↦ Set.univ) 0 (0 : ℝ) = (-1 : WithTop ℝ) ∧
      (-1 : WithTop ℝ) < ((-(1 : ℝ) * 0 - 0 : ℝ) : WithTop ℝ) := by
  obtain ⟨hbdd, hlip, hval, hlt⟩ := discreteHJB_lt_neg_T_Mf
  refine ⟨hbdd, hlip, ?_, ?_⟩
  · rw [constrainedDiscreteHJB_univ_eq_discreteHJB _ _ _ _ _ _ _ (Finset.singleton_nonempty 0),
    hval]
    rfl
  · exact WithTop.coe_lt_coe.mpr hlt

/-- Under `IsBoundedControlProblem`, every discrete rollout cost from level `n ≤ N_t` (`0 < N_t`,
`t ≤ T`) is bounded below by `-(T - t_n) * M_L - M_g`. -/
theorem discreteRolloutCost_lower_bound {E U_sp : Type*} [NormedAddCommGroup E]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (htT : t ≤ T) {N_t : ℕ} (hN : 0 < N_t) (step : ℕ → E → U_sp → E)
    {n : ℕ} (hn : n ≤ N_t) (z : E) {u : ℕ → U_sp}
    (hu : ∀ k < N_t - n, u (n + k) ∈ U) :
    -(T - Dynamics.timeGridNode t T N_t n) * M_L - M_g ≤
      discreteRolloutCost t T N_t step L g n z u := by
  obtain ⟨_, _, _, _, hL, hg⟩ := isBoundedControlProblem_iff.mp hbdd
  have hdt := Dynamics.timeGridStep_nonneg htT N_t
  rw [discreteRolloutCost_def]
  have hsum :
      (∑ _k ∈ Finset.range (N_t - n), Dynamics.timeGridStep t T N_t * (-M_L)) ≤
        ∑ k ∈ Finset.range (N_t - n), Dynamics.timeGridStep t T N_t *
          L (Dynamics.stateRollout (fun j ↦ step (n + j)) z (fun j ↦ u (n + j)) k) (u (n + k))
            (Dynamics.timeGridNode t T N_t (n + k)) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hk_lt : k < N_t - n := Finset.mem_range.mp hk
      exact mul_le_mul_of_nonneg_left
        (neg_le_of_abs_le (hL _ (u (n + k)) (hu k hk_lt) _
          (Dynamics.timeGridNode_mem_Icc htT (by omega)))) hdt
  have hspan : ((N_t - n : ℕ) : ℝ) * Dynamics.timeGridStep t T N_t =
      T - Dynamics.timeGridNode t T N_t n := by
    rw [Nat.cast_sub hn, sub_mul, Dynamics.nat_mul_timeGridStep t T (Nat.ne_of_gt hN),
      Dynamics.timeGridNode_apply]; ring
  have hsum_eq : (∑ _k ∈ Finset.range (N_t - n), Dynamics.timeGridStep t T N_t * (-M_L)) =
      -(T - Dynamics.timeGridNode t T N_t n) * M_L := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hspan]; ring
  have hg_le := neg_le_of_abs_le (hg (Dynamics.stateRollout (fun j ↦ step (n + j)) z
    (fun j ↦ u (n + j)) (N_t - n)))
  linarith

/-- Repaired uniform lower bound for `discreteHJB` (`KS_JSC.tex` line 799): for `t ≤ T`,
`0 < N_t`, and `n ≤ N_t`, `-(T - t_n) * M_L - M_g ≤ discreteHJB t T N_t step L g U_fin hU n z`. -/
theorem discreteHJB_lower_bound {E U_sp : Type*} [NormedAddCommGroup E]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (htT : t ≤ T) {N_t : ℕ} (hN : 0 < N_t) (step : ℕ → E → U_sp → E)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (hU_sub : (↑U_fin : Set U_sp) ⊆ U)
    {n : ℕ} (hn : n ≤ N_t) (z : E) :
    -(T - Dynamics.timeGridNode t T N_t n) * M_L - M_g ≤
      discreteHJB t T N_t step L g U_fin hU n z := by
  rw [discreteHJB_eq_discreteRolloutCost_optimal]
  exact discreteRolloutCost_lower_bound hbdd htT hN step hn z fun k _ ↦
    hU_sub (optimalDiscreteControl_mem t T N_t step L g U_fin hU n z (n + k))

/-- When `0 ≤ t ≤ T` and `0 < N_t`, `discreteHJB` is uniformly bounded below on all levels
`n ≤ N_t` by `-T * M_L - M_g` (`KS_JSC.tex` line 799, with `M_L` in place of `M_f`). -/
theorem discreteHJB_ge_neg_T_ML {E U_sp : Type*} [NormedAddCommGroup E]
    {f : E → U_sp → ℝ → E} {L : E → U_sp → ℝ → ℝ} {g : E → ℝ} {U : Set U_sp}
    {t T M_f M_L M_g : ℝ} (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (ht0 : 0 ≤ t) (htT : t ≤ T) {N_t : ℕ} (hN : 0 < N_t) (step : ℕ → E → U_sp → E)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (hU_sub : (↑U_fin : Set U_sp) ⊆ U)
    {n : ℕ} (hn : n ≤ N_t) (z : E) :
    -T * M_L - M_g ≤ discreteHJB t T N_t step L g U_fin hU n z := by
  have hML : 0 ≤ M_L := (isBoundedControlProblem_iff.mp hbdd).2.1
  have htn : 0 ≤ Dynamics.timeGridNode t T N_t n :=
    ht0.trans (Dynamics.timeGridNode_mem_Icc htT hn).1
  exact (by nlinarith : -T * M_L - M_g ≤ -(T - Dynamics.timeGridNode t T N_t n) * M_L - M_g).trans
    (discreteHJB_lower_bound hbdd htT hN step U_fin hU hU_sub hn z)

/-- Control-grid cardinality update `M ↦ 2 * M - 1` of Algorithm 1 (`KS_JSC.tex` line 811). -/
def statPruningNextControlCount (M : ℕ) : ℕ := 2 * M - 1

/-- Definitional expansion of `statPruningNextControlCount`. -/
theorem statPruningNextControlCount_def (M : ℕ) :
    statPruningNextControlCount M = 2 * M - 1 := by rfl

@[simp, grind =]
theorem statPruningNextControlCount_apply (M : ℕ) :
    statPruningNextControlCount M = 2 * M - 1 := by rfl

/-- Closed-form iterate of `M ↦ 2 * M - 1` after `k` statistical-pruning refinements (`1 ≤ M₀`):
`(statPruningNextControlCount^[k]) M₀ = 2 ^ k * (M₀ - 1) + 1` (`KS_JSC.tex` lines 811, 833). -/
theorem iterate_statPruningNextControlCount {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (k : ℕ) :
    statPruningNextControlCount^[k] M₀ = 2 ^ k * (M₀ - 1) + 1 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, statPruningNextControlCount_apply]
    have hmul : 2 * (2 ^ k * (M₀ - 1) + 1) = 2 ^ (k + 1) * (M₀ - 1) + 2 := by rw [pow_succ']; ring
    omega

/-- Stopping-criterion residual `res_k = |V_k^0(x_0) - V_{k+1}^0(x_0)|` of Algorithm 1
(`KS_JSC.tex` line 815). -/
def statPruningResidual (V_seq : ℕ → ℝ) (k : ℕ) : ℝ := |V_seq k - V_seq (k + 1)|

/-- Definitional expansion of `statPruningResidual`. -/
theorem statPruningResidual_def (V_seq : ℕ → ℝ) (k : ℕ) :
    statPruningResidual V_seq k = |V_seq k - V_seq (k + 1)| := by rfl

@[simp, grind =]
theorem statPruningResidual_apply (V_seq : ℕ → ℝ) (k : ℕ) :
    statPruningResidual V_seq k = |V_seq k - V_seq (k + 1)| := by rfl

/-- Convergence of the statistical-pruning initial value sequence (`KS_JSC.tex` lines 794–802): any
nonincreasing sequence `V_seq` bounded below by `-T * M_L - M_g` converges to a finite limit
`v_lim ≥ -T * M_L - M_g`. -/
theorem tendsto_statPruning_valueSeq {V_seq : ℕ → ℝ} (hanti : Antitone V_seq)
    {T M_L M_g : ℝ} (hbdd : ∀ k, -T * M_L - M_g ≤ V_seq k) :
    ∃ v_lim : ℝ, -T * M_L - M_g ≤ v_lim ∧ Tendsto V_seq atTop (nhds v_lim) :=
  ⟨⨅ k, V_seq k, le_ciInf hbdd,
    tendsto_atTop_ciInf hanti ⟨-T * M_L - M_g, by rintro _ ⟨k, rfl⟩; exact hbdd k⟩⟩

/-- Consecutive Algorithm 1 residuals `|V_seq k - V_seq (k + 1)|` converge to `0` (`KS_JSC.tex`
lines 802, 815). -/
theorem tendsto_statPruningResidual_zero {V_seq : ℕ → ℝ} (hanti : Antitone V_seq)
    {T M_L M_g : ℝ} (hbdd : ∀ k, -T * M_L - M_g ≤ V_seq k) :
    Tendsto (statPruningResidual V_seq) atTop (nhds 0) := by
  obtain ⟨v_lim, _, hv⟩ := tendsto_statPruning_valueSeq hanti hbdd
  have hsub := hv.sub (hv.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hsub
  rw [show statPruningResidual V_seq = fun k ↦ |V_seq k - V_seq (k + 1)| from
    funext (statPruningResidual_def V_seq), ← abs_zero]
  exact hsub.abs

/-- Algorithm 1 stopping-criterion termination (`KS_JSC.tex` lines 810, 815): for every positive
tolerance `tol > 0`, there exists an iteration `k` with `statPruningResidual V_seq k ≤ tol`. -/
theorem exists_statPruningResidual_le {V_seq : ℕ → ℝ} (hanti : Antitone V_seq)
    {T M_L M_g : ℝ} (hbdd : ∀ k, -T * M_L - M_g ≤ V_seq k) {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ, statPruningResidual V_seq k ≤ tol := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_statPruningResidual_zero hanti hbdd)) tol htol
  have hdist := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [statPruningResidual_apply]; exact abs_nonneg _)]
    at hdist
  exact ⟨N, le_of_lt hdist⟩

/-- Direct convergence of the statistical-pruning `constrainedDiscreteHJB` initial values
(`KS_JSC.tex` lines 793–802): combining `constrainedDiscreteHJB_antitone`,
`discreteRolloutCost_lower_bound`, and `tendsto_statPruning_valueSeq`, the finite initial values
`V_seq k = V_k^0(x₀)` converge to `v_lim ≥ -T * M_L - M_g` and residuals vanish. -/
theorem tendsto_constrainedDiscreteHJB_statPruning {ι U_sp : Type*} [Fintype ι] [Nonempty U_sp]
    {f : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {L : (ι → ℝ) → U_sp → ℝ → ℝ} {g : (ι → ℝ) → ℝ}
    {U : Set U_sp} {t T M_f M_L M_g : ℝ}
    (hbdd : IsBoundedControlProblem f L g U t T M_f M_L M_g)
    (ht0 : 0 ≤ t) (htT : t ≤ T) {N_t : ℕ} (hN : 0 < N_t)
    (step : ℕ → (ι → ℝ) → U_sp → (ι → ℝ))
    (U_seq : ℕ → Finset U_sp) (hU_mono : Monotone U_seq)
    (hU_sub : ∀ k, (↑(U_seq k) : Set U_sp) ⊆ U) (N_start : ℕ)
    (T_ret : ℕ → ℕ → Finset (ι → ℝ))
    (hT_ret : ∀ k n, N_start ≤ n → n ≤ N_t → (T_ret k n).Nonempty)
    (Ω_seq : ℕ → ℕ → Set (ι → ℝ))
    (hΩ_succ : ∀ k n, Ω_seq (k + 1) n = {z | ∀ (hn₁ : N_start ≤ n) (hn₂ : n ≤ N_t),
      InStatisticalBox (T_ret k n) (hT_ret k n hn₁ hn₂) z})
    (x₀ : ι → ℝ)
    (h0 : constrainedDiscreteHJB t T N_t step L g (U_seq 0) N_start (Ω_seq 0) 0 x₀ ≠ ⊤)
    (hstep : ∀ k,
      constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ ≠ ⊤ →
      ∃ u_k : ℕ → U_sp, (∀ m < N_t, u_k m ∈ U_seq k) ∧
        (discreteRolloutCost t T N_t step L g 0 x₀ u_k : WithTop ℝ) ≤
          constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ ∧
        (∀ n, N_start ≤ n → n ≤ N_t → Dynamics.stateRollout step x₀ u_k n ∈ T_ret k n)) :
    let V_seq := fun k ↦
      (constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀).untopD 0
    Antitone V_seq ∧
      (∀ k, (V_seq k : WithTop ℝ) =
        constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀) ∧
      (∃ v_lim : ℝ, -T * M_L - M_g ≤ v_lim ∧ Tendsto V_seq atTop (nhds v_lim)) ∧
      Tendsto (statPruningResidual V_seq) atTop (nhds 0) := by
  intro V_seq
  obtain ⟨hanti_real, hfin⟩ := (constrainedDiscreteHJB_antitone t T N_t step L g U_seq hU_mono
    N_start T_ret hT_ret Ω_seq hΩ_succ x₀ hstep).2 h0
  have hcoe : ∀ k, (V_seq k : WithTop ℝ) =
      constrainedDiscreteHJB t T N_t step L g (U_seq k) N_start (Ω_seq k) 0 x₀ := fun k ↦ by
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (hfin k); simp [V_seq, ← hv]
  have hlower : ∀ k, -T * M_L - M_g ≤ V_seq k := fun k ↦ by
    obtain ⟨u, hu, _, hcost⟩ := exists_rollout_eq_constrainedDiscreteHJB t T N_t step L g
      (U_seq k) N_start (Ω_seq k) 0 x₀ (hfin k)
    have hML : 0 ≤ M_L := (isBoundedControlProblem_iff.mp hbdd).2.1
    rw [WithTop.coe_injective ((hcoe k).trans hcost)]
    exact (by simp [Dynamics.timeGridNode_apply]; nlinarith : -T * M_L - M_g ≤
      -(T - Dynamics.timeGridNode t T N_t 0) * M_L - M_g).trans
      (discreteRolloutCost_lower_bound hbdd htT hN step (Nat.zero_le N_t) x₀
        fun m hm ↦ hU_sub k (hu m (by simpa using hm)))
  exact ⟨hanti_real, hcoe, tendsto_statPruning_valueSeq hanti_real hlower,
    tendsto_statPruningResidual_zero hanti_real hlower⟩

/-- Non-degenerate 2D joint-hypotheses witness inhabiting all hypotheses of
`tendsto_constrainedDiscreteHJB_statPruning` on `ι = Fin 2`, `N_t = 2`, `N_start = 1`,
`0 = t < T = 1`, with diagonal operator `L_mat = Matrix.diagonal ![-1, -2] ≠ 0`, `L ≠ 0`,
`g ≠ 0`, and strictly refining control sets `U_seq`. -/
theorem statPruning_joint_hypotheses_witness :
    let L_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let f : (Fin 2 → ℝ) → ℝ → ℝ → (Fin 2 → ℝ) :=
      fun x u _ ↦ fun i ↦ Real.sin ((L_mat *ᵥ x) i) + u
    let L : (Fin 2 → ℝ) → ℝ → ℝ → ℝ := fun x u _ ↦ Real.sin (x 0) ^ 2 + u
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.sin (x 0) ^ 2 + 1
    let U : Set ℝ := Set.Icc 0 1
    let step : ℕ → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) :=
      fun k z u ↦
        eulerStep (Dynamics.timeGridStep 0 1 2) f (Dynamics.timeGridNode 0 1 2 k) z u
    let U_seq : ℕ → Finset ℝ :=
      fun k ↦ insert 0 ((Finset.range k).image fun j : ℕ ↦ (1 : ℝ) / (j + 2))
    let T_ret : ℕ → ℕ → Finset (Fin 2 → ℝ) := fun _ _ ↦ {0}
    let hT_ret : ∀ k n, 1 ≤ n → n ≤ 2 → (T_ret k n).Nonempty :=
      fun _ _ _ _ ↦ Finset.singleton_nonempty 0
    let Ω_seq : ℕ → ℕ → Set (Fin 2 → ℝ) :=
      fun k n ↦ if k = 0 then Set.univ else
        {z | ∀ (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2),
          InStatisticalBox (T_ret (k - 1) n) (hT_ret (k - 1) n hn₁ hn₂) z}
    let x₀ : Fin 2 → ℝ := 0
    L_mat ≠ 0 ∧ f ≠ 0 ∧ L ≠ 0 ∧ g ≠ 0 ∧ (0 : ℝ) < 1 ∧
      IsBoundedControlProblem f L g U 0 1 2 2 2 ∧
      StrictMono U_seq ∧ Monotone U_seq ∧ (∀ k, (↑(U_seq k) : Set ℝ) ⊆ U) ∧
      (∀ k n, Ω_seq (k + 1) n = {z | ∀ (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2),
        InStatisticalBox (T_ret k n) (hT_ret k n hn₁ hn₂) z}) ∧
      constrainedDiscreteHJB 0 1 2 step L g (U_seq 0) 1 (Ω_seq 0) 0 x₀ ≠ ⊤ ∧
      (∀ k,
        constrainedDiscreteHJB 0 1 2 step L g (U_seq k) 1 (Ω_seq k) 0 x₀ ≠ ⊤ →
        ∃ u_k : ℕ → ℝ, (∀ m < 2, u_k m ∈ U_seq k) ∧
          (discreteRolloutCost 0 1 2 step L g 0 x₀ u_k : WithTop ℝ) ≤
            constrainedDiscreteHJB 0 1 2 step L g (U_seq k) 1 (Ω_seq k) 0 x₀ ∧
          (∀ n, 1 ≤ n → n ≤ 2 → Dynamics.stateRollout step x₀ u_k n ∈ T_ret k n)) := by
  intro L_mat f L g U step U_seq T_ret hT_ret Ω_seq x₀
  have hLmat : L_mat ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [L_mat] at h0
  have hf0 : f ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun (congr_fun (congr_fun h 0) 1) 0) 0
    simp [f] at h0
  have hL0 : L ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun (congr_fun h 0) 1) 0
    simp [L] at h0
  have hg0 : g ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [g] at h0
  have hbdd : IsBoundedControlProblem f L g U 0 1 2 2 2 := by
    rw [isBoundedControlProblem_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro x u hu s _
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have hsin : |Real.sin ((L_mat *ᵥ x) i)| ≤ 1 := Real.abs_sin_le_one _
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u ≤ 1 := hu.2
      have habs : |Real.sin ((L_mat *ᵥ x) i) + u| ≤
          |Real.sin ((L_mat *ᵥ x) i)| + |u| := abs_add_le _ _
      rw [abs_of_nonneg hu0] at habs
      dsimp only [f]
      rw [Real.norm_eq_abs]
      linarith
    · intro x u hu s _
      have hsin0 : 0 ≤ Real.sin (x 0) ^ 2 := sq_nonneg _
      have hsin1 : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u ≤ 1 := hu.2
      rw [abs_of_nonneg (by dsimp only [L]; linarith)]
      dsimp only [L]
      linarith
    · intro x
      have hsin0 : 0 ≤ Real.sin (x 0) ^ 2 := sq_nonneg _
      have hsin1 : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      rw [abs_of_nonneg (by dsimp only [g]; linarith)]
      dsimp only [g]
      linarith
  have hU_strict : StrictMono U_seq := by
    intro a b hab
    refine ⟨Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_mono (le_of_lt hab))), ?_⟩
    intro hsub
    have ha_in_b : (1 : ℝ) / ((a : ℝ) + 2) ∈ U_seq b :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hab))
    have hmem : (1 : ℝ) / ((a : ℝ) + 2) ∈ U_seq a := hsub ha_in_b
    simp only [U_seq, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with heq | ⟨j, hja, heq⟩
    · have hpos : (0 : ℝ) < 1 / ((a : ℝ) + 2) := by positivity
      linarith
    · have hj_eq : (j : ℝ) + 2 = (a : ℝ) + 2 := by
        have h1 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        have h2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        field_simp at heq
        linarith
      have hcast : ((j + 2 : ℕ) : ℝ) = ((a + 2 : ℕ) : ℝ) := by push_cast; exact hj_eq
      have : j + 2 = a + 2 := Nat.cast_injective hcast
      omega
  have hU_sub : ∀ k, (↑(U_seq k) : Set ℝ) ⊆ U := by
    intro k u hu
    simp only [Finset.mem_coe, U_seq, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hu
    rcases hu with rfl | ⟨j, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hΩ_succ : ∀ k n, Ω_seq (k + 1) n = {z | ∀ (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2),
      InStatisticalBox (T_ret k n) (hT_ret k n hn₁ hn₂) z} := by
    intro k n
    simp [Ω_seq]
  have hroll_zero : ∀ m, Dynamics.stateRollout step x₀ (fun _ ↦ 0) m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Dynamics.stateRollout_succ, ih]
      ext i
      simp [step, eulerStep_apply, f]
  have h0 : constrainedDiscreteHJB 0 1 2 step L g (U_seq 0) 1 (Ω_seq 0) 0 x₀ ≠ ⊤ := by
    have hΩ0 : Ω_seq 0 = fun _ ↦ Set.univ := by ext n z; simp [Ω_seq]
    rw [hΩ0, constrainedDiscreteHJB_univ_eq_discreteHJB _ _ _ _ _ _ _ (Finset.insert_nonempty _ _)]
    exact WithTop.coe_ne_top
  refine ⟨hLmat, hf0, hL0, hg0, by norm_num, hbdd, hU_strict, hU_strict.monotone, hU_sub,
    hΩ_succ, h0, fun k hk ↦ ?_⟩
  refine ⟨fun _ ↦ 0, fun m _ ↦ Finset.mem_insert_self _ _, ?_, ?_⟩
  · have hzero_cost : discreteRolloutCost 0 1 2 step L g 0 x₀ (fun _ ↦ 0) = 1 := by
      simp only [discreteRolloutCost_def, Nat.zero_add, hroll_zero, L, g]
      norm_num
    obtain ⟨u, hu, _, hcost⟩ := exists_rollout_eq_constrainedDiscreteHJB 0 1 2 step L g
      (U_seq k) 1 (Ω_seq k) 0 x₀ hk
    rw [hcost, hzero_cost, WithTop.coe_le_coe]
    have hu0 : 0 ≤ u 0 := (hU_sub k (hu 0 (by omega))).1
    have hu1 : 0 ≤ u 1 := (hU_sub k (hu 1 (by omega))).1
    have hdt : Dynamics.timeGridStep 0 1 2 = (1 : ℝ) / 2 := by
      simp [Dynamics.timeGridStep_apply]
    simp only [discreteRolloutCost_def, Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, hdt]
    have hL0' : 0 ≤ L (Dynamics.stateRollout (fun j ↦ step j) x₀ (fun j ↦ u j) 0)
        (u 0) (Dynamics.timeGridNode 0 1 2 0) := by
      simp only [L]
      have hsq := sq_nonneg (Real.sin (Dynamics.stateRollout (fun j ↦ step j) x₀ (fun j ↦ u j) 0 0))
      linarith
    have hL1' : 0 ≤ L (Dynamics.stateRollout (fun j ↦ step j) x₀ (fun j ↦ u j) 1)
        (u 1) (Dynamics.timeGridNode 0 1 2 1) := by
      simp only [L]
      have hsq := sq_nonneg (Real.sin (Dynamics.stateRollout (fun j ↦ step j) x₀ (fun j ↦ u j) 1 0))
      linarith
    have hg1' : 1 ≤ g (Dynamics.stateRollout (fun j ↦ step j) x₀ (fun j ↦ u j) 2) := by
      simp only [g]
      have hsq := sq_nonneg (Real.sin (Dynamics.stateRollout (fun j ↦ step j) x₀ (fun j ↦ u j) 2 0))
      linarith
    linarith
  · intro n _ _
    simp [T_ret, hroll_zero]

end StatisticalPruning

/-! ### 4. Monotone Control Pruning and Binomial Tree Cardinality (Section 5.3) -/

section MonotoneControl

/-- Admissible nondecreasing controls `\overline{\mathcal{U}}` on `[t, T]` (`KS_JSC.tex`
line 846). -/
def monotoneAdmissibleControls {U_sp : Type*} [MeasurableSpace U_sp] [Preorder U_sp]
    (t T : ℝ) (U : Set U_sp) : Set (ℝ → U_sp) :=
  {u ∈ admissibleControls t T U | MonotoneOn u (Icc t T)}

/-- Definitional expansion of `monotoneAdmissibleControls`. -/
theorem monotoneAdmissibleControls_def {U_sp : Type*} [MeasurableSpace U_sp] [Preorder U_sp]
    (t T : ℝ) (U : Set U_sp) :
    monotoneAdmissibleControls t T U =
      {u ∈ admissibleControls t T U | MonotoneOn u (Icc t T)} := by rfl

@[simp, grind =]
theorem mem_monotoneAdmissibleControls_iff {U_sp : Type*} [MeasurableSpace U_sp] [Preorder U_sp]
    {t T : ℝ} {U : Set U_sp} {u : ℝ → U_sp} :
    u ∈ monotoneAdmissibleControls t T U ↔
      u ∈ admissibleControls t T U ∧ MonotoneOn u (Icc t T) := by rfl

/-- Every monotone admissible control is an admissible control. -/
theorem monotoneAdmissibleControls_subset {U_sp : Type*} [MeasurableSpace U_sp] [Preorder U_sp]
    (t T : ℝ) (U : Set U_sp) :
    monotoneAdmissibleControls t T U ⊆ admissibleControls t T U :=
  fun _ hu ↦ hu.1

/-- Monotone discrete control branches `\overline{\mathcal{T}}_{M,N}` across levels `0 ≤ n ≤ N`
with `M` ordered discrete controls (`KS_JSC.tex` lines 853, 873). -/
abbrev MonotoneTreeBranch (M N : ℕ) : Type :=
  Σ n : Fin (N + 1), {u : Fin n.1 → Fin M // Monotone u}

/-- Finite-horizon state rollout along a length-`m` control vector `v : Fin m → U_sp`. -/
def finControlRollout {E U_sp : Type*} (step : ℕ → E → U_sp → E) (x : E) :
    ∀ {m : ℕ}, (Fin m → U_sp) → E
  | 0, _ => x
  | m + 1, v => step m (finControlRollout step x (Fin.init v)) (v (Fin.last m))

/-- State-space monotone tree `\overline{\mathcal{T}}_{M,N}` generated by rolling out `step` from
`x` along all monotone discrete control branches (`KS_JSC.tex` line 853). -/
def monotoneStateTree {E U_sp : Type*} [DecidableEq E] (step : ℕ → E → U_sp → E) (x : E)
    (M N : ℕ) (u_grid : Fin M → U_sp) : Finset E :=
  Finset.univ.image fun b : MonotoneTreeBranch M N ↦
    finControlRollout step x (fun k ↦ u_grid (b.2.1 k))

/-- Verification of Figure 2 (`\label{fig:tree}`, `KS_JSC.tex` lines 853–866): for `M = 2` discrete
controls `u₁ < u₂`, levels `n = 0, 1, 2` have `1, 2, 3` monotone branches and the 2-step monotone
tree has `1 + 2 + 3 = 6` branches. -/
theorem monotoneTree_figure2_cards :
    Fintype.card {u : Fin 0 → Fin 2 // Monotone u} = 1 ∧
      Fintype.card {u : Fin 1 → Fin 2 // Monotone u} = 2 ∧
      Fintype.card {u : Fin 2 → Fin 2 // Monotone u} = 3 ∧
      Fintype.card (MonotoneTreeBranch 2 2) = 6 := by
  decide

/-- Along any monotone discrete control branch starting at the largest control `Fin.last M`, all
subsequent controls remain fixed at `Fin.last M` (Figure 2 `\ref{fig:tree}`, `KS_JSC.tex`
lines 853–866). -/
theorem monotoneTreeBranch_eq_last_of_first_eq_last {M N : ℕ}
    (b : MonotoneTreeBranch (M + 1) (N + 1)) (hb_pos : 0 < b.1.1)
    (hfirst : b.2.1 ⟨0, hb_pos⟩ = Fin.last M) (i : Fin b.1.1) :
    b.2.1 i = Fin.last M := by
  have hle : Fin.last M ≤ b.2.1 i := by
    rw [← hfirst]
    exact b.2.2 (Nat.zero_le i.1)
  exact le_antisymm (Fin.le_last _) hle

/-- Exact subtree cardinality at level `n > 0` below the `Fin.last M` branch in Figure 2
(`\ref{fig:tree}`, `KS_JSC.tex` lines 853–866): only the single constant branch `i ↦ Fin.last M`
starts with `Fin.last M`. -/
theorem card_monotoneTreeBranch_topSubtree (M N : ℕ) (n : Fin (N + 1)) (hn : 0 < n.1) :
    Fintype.card {u : Fin n.1 → Fin (M + 1) // Monotone u ∧ u ⟨0, hn⟩ = Fin.last M} = 1 := by
  let _ : Unique {u : Fin n.1 → Fin (M + 1) // Monotone u ∧ u ⟨0, hn⟩ = Fin.last M} :=
    { default := ⟨fun _ ↦ Fin.last M, fun _ _ _ ↦ le_rfl, rfl⟩
      uniq := fun ⟨u, hu_mono, hu_first⟩ ↦ by
        apply Subtype.ext
        funext i
        have hle : Fin.last M ≤ u i := by
          rw [← hu_first]
          exact hu_mono (Nat.zero_le i.1)
        exact le_antisymm (Fin.le_last _) hle }
  exact Fintype.card_unique

private lemma card_monotoneTreeBranch_zero_left (N : ℕ) :
    Fintype.card (MonotoneTreeBranch 0 N) = 1 := by
  let _ : Unique (MonotoneTreeBranch 0 N) :=
    { default := ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩⟩
      uniq := fun ⟨⟨n, _⟩, u, _⟩ ↦ match n with
        | 0 => Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ Fin.elim0 i)))
        | _ + 1 => Fin.elim0 (u 0) }
  exact Fintype.card_unique

private lemma card_monotoneTreeBranch_zero_right (M : ℕ) :
    Fintype.card (MonotoneTreeBranch M 0) = 1 := by
  let _ : Unique (MonotoneTreeBranch M 0) :=
    { default := ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩⟩
      uniq := fun ⟨⟨n, hn⟩, _, _⟩ ↦ by
        obtain rfl : n = 0 := by omega
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ Fin.elim0 i))) }
  exact Fintype.card_unique

private def monotoneBranchUsesTop {M N : ℕ} (b : MonotoneTreeBranch (M + 1) (N + 1)) : Prop :=
  ∃ i : Fin b.1.1, b.2.1 i = Fin.last M

private noncomputable def monotoneBranchSplitEquiv (M N : ℕ) :
    MonotoneTreeBranch (M + 1) (N + 1) ≃
      MonotoneTreeBranch (M + 1) N ⊕ MonotoneTreeBranch M (N + 1) := by
  classical
  refine (Equiv.sumCompl (@monotoneBranchUsesTop M N)).symm.trans (Equiv.sumCongr ?_ ?_)
  · refine
      { toFun := fun ⟨⟨⟨n, _⟩, u, hu⟩, _⟩ ↦
          ⟨⟨n - 1, by omega⟩,
            ⟨fun k ↦ u ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩, fun _ _ h ↦ hu h⟩⟩
        invFun := fun ⟨⟨j, hj⟩, v, hv⟩ ↦
          ⟨⟨⟨j + 1, by omega⟩, ⟨Fin.snoc v (Fin.last M), fun a b ↦ by
              refine Fin.lastCases (fun _ ↦ by rw [Fin.snoc_last]; exact Fin.le_last _)
                (fun b' hab ↦ ?_) b
              have ha : a ≠ Fin.last j := by rintro rfl; exact Nat.not_lt_of_ge hab b'.2
              obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last ha
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hv (Fin.castSucc_le_castSucc_iff.mp hab)⟩⟩,
            ⟨Fin.last j, by simp⟩⟩
        left_inv := by
          rintro ⟨⟨⟨n, hn⟩, u, hu⟩, ⟨i₀, hi₀⟩⟩
          cases n with
          | zero => exact Fin.elim0 i₀
          | succ j =>
            apply Subtype.ext
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k ↦ ?_)))
            refine Fin.lastCases ?_ (fun _ ↦ by dsimp only; rw [Fin.snoc_castSucc]; rfl) k
            dsimp only; rw [Fin.snoc_last]
            exact (le_antisymm (Fin.le_last _) (hi₀ ▸ hu (Fin.le_last i₀))).symm
        right_inv := fun ⟨⟨j, hj⟩, v, hv⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext
          fun k : Fin (↑(⟨j, hj⟩ : Fin (N + 1))) ↦
            Fin.snoc_castSucc (α := fun _ ↦ Fin (M + 1)) (Fin.last M) v k))) }
  · refine
      { toFun := fun ⟨⟨n, u, hu⟩, hnot⟩ ↦
          ⟨n, ⟨fun i ↦ ⟨(u i).1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (u i).2) fun heq ↦
              hnot ⟨i, Fin.ext heq⟩⟩, fun _ _ h ↦ hu h⟩⟩
        invFun := fun ⟨n, v, hv⟩ ↦
          ⟨⟨n, ⟨fun i ↦ (v i).castSucc, fun _ _ h ↦ hv h⟩⟩,
            fun ⟨i, hi⟩ ↦ Nat.ne_of_lt (v i).2 (congr_arg Fin.val hi)⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Second inductive recurrence from the proof of Proposition 1 (`KS_JSC.tex` line 897):
`|\overline{\mathcal{T}}_{M+1, N+1}| = |\overline{\mathcal{T}}_{M, N+1}| +
|\overline{\mathcal{T}}_{M+1, N}|`. -/
theorem card_monotoneTreeBranch_succ_succ (M N : ℕ) :
    Fintype.card (MonotoneTreeBranch (M + 1) (N + 1)) =
      Fintype.card (MonotoneTreeBranch M (N + 1)) +
        Fintype.card (MonotoneTreeBranch (M + 1) N) := by
  rw [Fintype.card_congr (monotoneBranchSplitEquiv M N), Fintype.card_sum, add_comm]

/-- First inductive recurrence from the proof of Proposition 1 (`KS_JSC.tex` line 890):
`|\overline{\mathcal{T}}_{M, N+1}| = (∑_{k=1}^M |\overline{\mathcal{T}}_{k, N}|) + 1`. -/
theorem card_monotoneTreeBranch_succ_right (M N : ℕ) :
    Fintype.card (MonotoneTreeBranch M (N + 1)) =
      (∑ k ∈ Finset.Icc 1 M, Fintype.card (MonotoneTreeBranch k N)) + 1 := by
  induction M with
  | zero => rw [card_monotoneTreeBranch_zero_left]; simp
  | succ M ih =>
    rw [card_monotoneTreeBranch_succ_succ, ih]
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]; omega

/-- Binomial-coefficient cardinality of the monotone-control tree (`\eqref{mon_card}`,
`KS_JSC.tex` line 875): `|\overline{\mathcal{T}}_{M, N}| = (M + N).choose M`. -/
theorem card_monotoneTreeBranch_eq_choose (M N : ℕ) :
    Fintype.card (MonotoneTreeBranch M N) = (M + N).choose M := by
  induction M generalizing N with
  | zero => rw [card_monotoneTreeBranch_zero_left]; simp
  | succ M ih =>
    induction N with
    | zero => rw [card_monotoneTreeBranch_zero_right]; simp
    | succ N ihN =>
      rw [card_monotoneTreeBranch_succ_succ, ih (N + 1), ihN,
        show M + (N + 1) = M + N + 1 by omega, show M + 1 + N = M + N + 1 by omega,
        show M + 1 + (N + 1) = M + N + 1 + 1 by omega, ← Nat.choose_succ_succ (M + N + 1) M]

/-- Base cases `|\overline{\mathcal{T}}_{1, N}| = N + 1` and
`|\overline{\mathcal{T}}_{M, 1}| = M + 1` from the proof of Proposition 1 (`KS_JSC.tex`
line 887). -/
theorem card_monotoneTreeBranch_one_cases (M N : ℕ) :
    Fintype.card (MonotoneTreeBranch 1 N) = N + 1 ∧
      Fintype.card (MonotoneTreeBranch M 1) = M + 1 := by
  rw [card_monotoneTreeBranch_eq_choose, card_monotoneTreeBranch_eq_choose]
  exact ⟨by rw [Nat.add_comm 1 N, Nat.choose_one_right], by rw [Nat.choose_succ_self_right]⟩

/-- Multiplicative factorial form of Proposition 1 (`\eqref{mon_card}`, `KS_JSC.tex` line 875):
`(M! * N!) * |\overline{\mathcal{T}}_{M, N}| = (M + N)!`. -/
theorem mul_card_monotoneTreeBranch_eq_factorial (M N : ℕ) :
    (M.factorial * N.factorial) * Fintype.card (MonotoneTreeBranch M N) = (M + N).factorial := by
  rw [card_monotoneTreeBranch_eq_choose]
  have h := Nat.add_choose_mul_factorial_mul_factorial N M
  rw [Nat.add_comm N M] at h; linarith

/-- Exact factorial ratio formula of Proposition 1 (`\eqref{mon_card}`, `KS_JSC.tex` line 875):
`|\overline{\mathcal{T}}_{M, N}| = (M + N)! / (M! * N!)`. -/
theorem card_monotoneTreeBranch_eq_div_factorial (M N : ℕ) :
    Fintype.card (MonotoneTreeBranch M N) =
      (M + N).factorial / (M.factorial * N.factorial) := by
  rw [← mul_card_monotoneTreeBranch_eq_factorial M N,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.factorial_pos M) (Nat.factorial_pos N))]

/-- Upper bound on the state-space monotone tree cardinality (`\eqref{mon_card}`, `KS_JSC.tex`
line 875): `|monotoneStateTree step x M N u_grid| ≤ (M + N)! / (M! * N!)`. -/
theorem card_monotoneStateTree_le {E U_sp : Type*} [DecidableEq E]
    (step : ℕ → E → U_sp → E) (x : E) (M N : ℕ) (u_grid : Fin M → U_sp) :
    (monotoneStateTree step x M N u_grid).card ≤
      (M + N).factorial / (M.factorial * N.factorial) := by
  rw [monotoneStateTree, ← card_monotoneTreeBranch_eq_div_factorial]
  exact Finset.card_image_le.trans (by simp)

/-- Exact state-space monotone tree cardinality `(M + N)! / (M! * N!)` when distinct monotone
control branches reach distinct states (`\eqref{mon_card}`, `KS_JSC.tex` line 875). -/
theorem card_monotoneStateTree_eq_of_injective {E U_sp : Type*} [DecidableEq E]
    (step : ℕ → E → U_sp → E) (x : E) (M N : ℕ) (u_grid : Fin M → U_sp)
    (hinj : Function.Injective fun b : MonotoneTreeBranch M N ↦
      finControlRollout step x (fun k ↦ u_grid (b.2.1 k))) :
    (monotoneStateTree step x M N u_grid).card =
      (M + N).factorial / (M.factorial * N.factorial) := by
  rw [monotoneStateTree, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    card_monotoneTreeBranch_eq_div_factorial]

end MonotoneControl

end Papers.arxiv_2305_08803

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2306_00196.CycleConditions
public import Papers.arxiv_2306_00196.DiscreteCounterexample

/-!
# Unichain MDP Counterexamples for Literal Propositions 6 and 7

This module formalizes finite unichain Markov decision process counterexamples demonstrating under
standard Lean axioms that the literal statements of Propositions 6 and 7 in `arXiv:2306.00196v1`
(`sufficient-conditions-neurips23f.tex:181-201`) fail without
action-consistent transition probabilities along the leader cycle (`0 < P C[i] 1 C[(i + 1) % L]`):

1. **Four-state counterexample to literal Proposition 7 (`prop7Kernel`, `prop7Policy`,
   `prop7Cycle = [2, 3]`)**: `prop7Kernel` is an all-policy unichain MDP
   (`isUnichainMDP_prop7Kernel`) whose single-armed policy `prop7Policy` has active rate
   `singleArmActiveRate = 1 / 3 ∈ (0, 1)` (`singleArmActiveRate_prop7Policy`) and full recurrent
   class `S_π = Set.univ`, while `allOnePolicy (Fin 4)` is primitive (`isPrimitive_prop7AllOne`),
   hence irreducible (`uniqueClosedClass_prop7AllOne_eq_univ`) and globally aperiodic
   (`isAperiodic_prop7AllOne`). Although `prop7Cycle = [2, 3]` is a simple cycle under
   `prop7Policy` in `S_π ∩ S_1` with `0 < prop7Policy s 1` for every `s ∈ prop7Cycle`, the closed
   off-diagonal set `prop7InvSet = {(0, 1), (1, 0), (2, 3), (3, 2)}` traps `(2, 0, 3, 0)` forever,
   yielding `stateMeanSyncTime = ⊤`, `meanSyncTime = ⊤`, and `¬ HasFiniteSyncTime`
   (`prop7_syncTime_eq_top`, `literal_prop7_counterexample`).
2. **Eight-state counterexample to literal Proposition 6 (`prop6Kernel`, `prop6Policy`,
   `prop6CycleA = [4, 5]`, `prop6CycleB = [3, 6, 7]`)**: `prop6Kernel` is an all-policy unichain MDP
   (`isUnichainMDP_prop6Kernel`), `prop6Policy` has `S_π = Set.univ` and active rate
   `singleArmActiveRate ∈ (0, 1)` (`singleArmActiveRate_prop6Policy_mem_Ioo`),
   `prop6CycleA = [4, 5]` is a simple cycle under `prop6Policy` in `S_π` with `0 < prop6Policy s 1`
   for all `s ∈ prop6CycleA`, `prop6CycleB = [3, 6, 7]` is a simple all-policy cycle in `S_π ∩ S_1`
   (`mem_uniqueClosedClass_prop6AllOne_of_mem_prop6CycleB`), and `Nat.Coprime 2 3` holds.
   Nonetheless, the 18-pair closed off-diagonal set `prop6InvSet` traps `(0, 0, 2, 0)` forever,
   yielding `stateMeanSyncTime = ⊤`, `meanSyncTime = ⊤`, and `¬ HasFiniteSyncTime`
   (`prop6_syncTime_eq_top`, `literal_prop6_counterexample`).

## Main declarations

* `Papers.arxiv_2306_00196.prop7Kernel`, `Papers.arxiv_2306_00196.isUnichainMDP_prop7Kernel`,
  `Papers.arxiv_2306_00196.prop7Policy`, `Papers.arxiv_2306_00196.prop7Stationary`,
  `Papers.arxiv_2306_00196.singleArmActiveRate_prop7Policy`,
  `Papers.arxiv_2306_00196.isPrimitive_prop7AllOne`,
  `Papers.arxiv_2306_00196.isAperiodic_prop7AllOne`,
  `Papers.arxiv_2306_00196.prop7Cycle`, `Papers.arxiv_2306_00196.prop7Cycle_spec`,
  `Papers.arxiv_2306_00196.prop7InvSet`, `Papers.arxiv_2306_00196.prop7InvSet_closed_lfStep`,
  `Papers.arxiv_2306_00196.prop7_syncTime_eq_top`,
  `Papers.arxiv_2306_00196.literal_prop7_counterexample`
* `Papers.arxiv_2306_00196.prop6Kernel`, `Papers.arxiv_2306_00196.isUnichainMDP_prop6Kernel`,
  `Papers.arxiv_2306_00196.prop6Policy`,
  `Papers.arxiv_2306_00196.singleArmActiveRate_prop6Policy_mem_Ioo`,
  `Papers.arxiv_2306_00196.prop6CycleA`, `Papers.arxiv_2306_00196.prop6CycleB`,
  `Papers.arxiv_2306_00196.prop6Cycles_spec`, `Papers.arxiv_2306_00196.prop6InvSet`,
  `Papers.arxiv_2306_00196.prop6InvSet_closed_lfStep`,
  `Papers.arxiv_2306_00196.prop6_syncTime_eq_top`,
  `Papers.arxiv_2306_00196.literal_prop6_counterexample`

## Source correspondence

* `sufficient-conditions-neurips23f.tex`: Appendix C.3.
* `unichain-neurips23f.tex`: Appendix D (unichain-relaxed
  counterparts).

## Formalization notes

See `CycleConditions.lean` for the sharp repaired theorems requiring action-consistent positive
transition probabilities (`0 < P C[i] a₀ C[(i + 1) % C.length]`) along the leader cycle.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Finite Reachability and Closed-Invariant Non-Synchronization Helpers -/

section Helpers

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin_four_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  fin_cases s <;> simp

private lemma fin_eight_cases (s : Fin 8) :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by
  fin_cases s <;> simp

private lemma pow_add_pos_of_pow_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : Matrix Ω Ω ℝ} (hM : IsStochasticMatrix M) {x y z : Ω} {m n : ℕ}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < (M ^ n) y z) : 0 < (M ^ (m + n)) x z := by
  have hpow_nn (k : ℕ) (a b : Ω) : 0 ≤ (M ^ k) a b :=
    (IsStochasticMatrix.coe_toRowStochastic_pow_apply hM k a b) ▸ NNReal.coe_nonneg _
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hxy hyz)
    (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hpow_nn m x w) (hpow_nn n w z))
      (Finset.mem_univ y))

private lemma mem_uniqueClosedClass_of_forall_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P.IsUnichain) {x : S}
    (hreach : ∀ z : S, ∃ n : ℕ, 0 < (P ^ n) z x) : x ∈ hP.uniqueClosedClass := by
  obtain ⟨⟨y, hy_eq⟩, _⟩ := hP.uniqueClosedClass_spec
  have hy_mem : y ∈ hP.uniqueClosedClass := by
    rw [hy_eq]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hpow_mem : ∀ (m : ℕ) {u v : S}, u ∈ hP.uniqueClosedClass → 0 < (P ^ m) u v →
      v ∈ hP.uniqueClosedClass := by
    intro m
    induction m with
    | zero =>
      intro u v hu hpos
      rw [pow_zero, Matrix.one_apply] at hpos
      by_cases huv : u = v
      · exact huv ▸ hu
      · simp [huv] at hpos
    | succ m ih =>
      intro u v hu hpos
      obtain ⟨w, hmw, hwv⟩ := exists_mid_of_pow_succ_pos hP.isStochasticMatrix hpos
      have hw : w ∈ hP.uniqueClosedClass := ih hu hmw
      by_contra hv
      linarith [hP.eq_zero_of_mem_of_notMem hw hv]
  obtain ⟨n, hn⟩ := hreach y
  exact hpow_mem n hy_mem hn

private lemma stateMeanSyncTime_and_meanSyncTime_eq_top_of_closedSet {S : Type*}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P)
    (hπ : IsStochasticMatrix π) (E : Set (S × S)) (hE_off : ∀ p ∈ E, p.1 ≠ p.2)
    (hE_closed : ∀ p ∈ E, ∀ q : S × S, LFStep P π p q → q ∈ E) (x₀ : LFState S)
    (hx₀_E : (x₀.1, x₀.2.2.1) ∈ E) (hx₀_act : x₀.2.1 = x₀.2.2.2)
    (hx₀_pos : 0 < π x₀.2.2.1 x₀.2.2.2) :
    stateMeanSyncTime hP hπ x₀ = ⊤ ∧ meanSyncTime hP hπ x₀ = ⊤ ∧ ¬ HasFiniteSyncTime hP hπ := by
  classical
  let M := leaderFollowerMatrix P π
  have hM : IsStochasticMatrix M := isStochasticMatrix_leaderFollowerMatrix hP hπ
  have hinv : ∀ (m : ℕ) (y : LFState S), 0 < (M ^ m) x₀ y →
      (y.1, y.2.2.1) ∈ E ∧ y.2.1 = y.2.2.2 ∧ 0 < π y.2.2.1 y.2.2.2 := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [pow_zero, Matrix.one_apply] at hy
      by_cases hxy : x₀ = y
      · subst hxy
        exact ⟨hx₀_E, hx₀_act, hx₀_pos⟩
      · simp [hxy] at hy
    | succ m ih =>
      intro y hy
      obtain ⟨w, hmw, hwy⟩ := exists_mid_of_pow_succ_pos hM hy
      obtain ⟨hwE, hw_act, hw_pos⟩ := ih w hmw
      have hw_ne : w.1 ≠ w.2.2.1 := hE_off _ hwE
      have hnot_sync : ¬(w.1 = w.2.2.1 ∧ w.2.1 = w.2.2.2) := fun h ↦ hw_ne h.1
      dsimp only [M] at hwy
      rw [leaderFollowerMatrix_apply, coupledArmStep_apply] at hwy
      simp only [hnot_sync, ↓reduceIte] at hwy
      have hA_nn : 0 ≤ P w.1 w.2.1 y.1 * P w.2.2.1 w.2.2.2 y.2.2.1 :=
        mul_nonneg (hP.nonneg _ _ _) (hP.nonneg _ _ _)
      have hB_nn : 0 ≤ (if y.2.1 = y.2.2.2 then π y.2.2.1 y.2.2.2 else 0) := by
        split_ifs
        · exact hπ.nonneg _ _
        · exact le_rfl
      have hA_pos : 0 < P w.1 w.2.1 y.1 * P w.2.2.1 w.2.2.2 y.2.2.1 :=
        pos_of_mul_pos_left hwy hB_nn
      have hB_pos : 0 < (if y.2.1 = y.2.2.2 then π y.2.2.1 y.2.2.2 else 0) :=
        pos_of_mul_pos_right hwy hA_nn
      have hp1 : 0 < P w.1 w.2.1 y.1 := pos_of_mul_pos_left hA_pos (hP.nonneg _ _ _)
      have hp2 : 0 < P w.2.2.1 w.2.2.2 y.2.2.1 := pos_of_mul_pos_right hA_pos (hP.nonneg _ _ _)
      have hy_act : y.2.1 = y.2.2.2 := by
        by_contra hne
        simp [hne] at hB_pos
      have hy_pos : 0 < π y.2.2.1 y.2.2.2 := by simpa only [hy_act, ↓reduceIte] using hB_pos
      have hstep : LFStep P π (w.1, w.2.2.1) (y.1, y.2.2.1) :=
        (lfStep_iff _ _ _ _).mpr ⟨w.2.2.2, hw_pos, hw_act ▸ hp1, hp2⟩
      exact ⟨hE_closed (w.1, w.2.2.1) hwE (y.1, y.2.2.1) hstep, hy_act, hy_pos⟩
  let κ := leaderFollowerKernel hP hπ
  have hzero (m : ℕ) (y : LFState S) (hy : y ∈ stateSyncSet S) :
      κ.markovChainKernel x₀ {ω | ω m = y} = 0 := by
    rw [markovChainKernel_eval_eq_singleton hP hπ m x₀ y, ENNReal.ofReal_eq_zero]
    by_contra hpos
    push Not at hpos
    have hyE := (hinv m y hpos).1
    rw [mem_stateSyncSet_iff] at hy
    exact hE_off _ hyE hy
  have hstep_zero (m : ℕ) : κ.markovChainKernel x₀ {ω | ω m ∈ stateSyncSet S} = 0 := by
    have hsub : {ω : ℕ → LFState S | ω m ∈ stateSyncSet S} ⊆
        ⋃ y ∈ (Finset.univ.filter fun y : LFState S ↦ y ∈ stateSyncSet S), {ω | ω m = y} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      exact ⟨ω m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_))
      bot_le
    exact Finset.sum_eq_zero fun y hy ↦ hzero m y (Finset.mem_filter.mp hy).2
  have hall_notMem : ∀ᵐ ω ∂κ.markovChainKernel x₀, ∀ m : ℕ, ω m ∉ stateSyncSet S := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    have hset : {ω : ℕ → LFState S | ¬ ω m ∉ stateSyncSet S} = {ω | ω m ∈ stateSyncSet S} := by
      ext ω
      exact not_not
    rw [hset]
    exact hstep_zero m
  have hae_top : ∀ᵐ ω ∂κ.markovChainKernel x₀,
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (stateSyncSet S) 0 ω) = ⊤ := by
    filter_upwards [hall_notMem] with ω hω
    rw [MeasureTheory.hittingAfter_eq_top_iff.mpr fun j _ ↦ hω j]
    exact ENat.toENNReal_top
  have hstate_top : stateMeanSyncTime hP hπ x₀ = ⊤ := by
    rw [stateMeanSyncTime_apply, Kernel.meanSetHittingTime_def, ← Kernel.markovChainKernel_apply,
      lintegral_congr_ae hae_top, MeasureTheory.lintegral_const, measure_univ, mul_one]
  have hsync_top : meanSyncTime hP hπ x₀ = ⊤ := by
    rw [meanSyncTime_apply, ← top_le_iff, ← hstate_top, stateMeanSyncTime_apply]
    exact Kernel.meanSetHittingTime_anti κ x₀ (syncSet_subset_stateSyncSet S)
  refine ⟨hstate_top, hsync_top, fun hSA ↦ (hSA.meanSyncTime_ne_top x₀) hsync_top⟩

end Helpers

/-! ### Part 2: Four-State Counterexample to Literal Proposition 7 -/

section Prop7Counterexample

/-- Four-state MDP transition kernel on `Fin 4` refuting literal Proposition 7 without
action-consistent leader-cycle transitions: action `0` implements the 2-cycles `0 ↔ 3` and
`1 ↔ 2`, while action `1` maps `0 ↦ {1, 3}` (uniform), `1 ↦ {2, 3}` (uniform), `2 ↦ 0`, and
`3 ↦ 1`. -/
@[expose] noncomputable def prop7Kernel (s : Fin 4) (a : Fin 2) (s' : Fin 4) : ℝ :=
  match s, a with
  | 0, 0 => if s' = 3 then 1 else 0
  | 0, 1 => if s' = 1 ∨ s' = 3 then 1 / 2 else 0
  | 1, 0 => if s' = 2 then 1 else 0
  | 1, 1 => if s' = 2 ∨ s' = 3 then 1 / 2 else 0
  | 2, 0 => if s' = 3 then 1 else 0
  | 2, 1 => if s' = 0 then 1 else 0
  | 3, 0 => if s' = 2 then 1 else 0
  | 3, 1 => if s' = 1 then 1 else 0

lemma prop7Kernel_def : prop7Kernel = fun s a s' ↦
    match s, a with
    | 0, 0 => if s' = 3 then 1 else 0
    | 0, 1 => if s' = 1 ∨ s' = 3 then 1 / 2 else 0
    | 1, 0 => if s' = 2 then 1 else 0
    | 1, 1 => if s' = 2 ∨ s' = 3 then 1 / 2 else 0
    | 2, 0 => if s' = 3 then 1 else 0
    | 2, 1 => if s' = 0 then 1 else 0
    | 3, 0 => if s' = 2 then 1 else 0
    | 3, 1 => if s' = 1 then 1 else 0 := rfl

@[simp, grind =]
lemma prop7Kernel_apply (s : Fin 4) (a : Fin 2) (s' : Fin 4) :
    prop7Kernel s a s' =
      match s, a with
      | 0, 0 => if s' = 3 then 1 else 0
      | 0, 1 => if s' = 1 ∨ s' = 3 then 1 / 2 else 0
      | 1, 0 => if s' = 2 then 1 else 0
      | 1, 1 => if s' = 2 ∨ s' = 3 then 1 / 2 else 0
      | 2, 0 => if s' = 3 then 1 else 0
      | 2, 1 => if s' = 0 then 1 else 0
      | 3, 0 => if s' = 2 then 1 else 0
      | 3, 1 => if s' = 1 then 1 else 0 := rfl

/-- `prop7Kernel` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_prop7Kernel : IsMDPTransitionKernel prop7Kernel := by
  intro a
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rcases fin_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      dsimp only [prop7Kernel, Matrix.of_apply] <;> split_ifs <;> norm_num
  · rcases fin_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      simp [prop7Kernel, Fin.sum_univ_four] <;> norm_num

/-- `prop7Kernel` satisfies the all-policy unichain condition `IsUnichainMDP`. -/
theorem isUnichainMDP_prop7Kernel : IsUnichainMDP prop7Kernel := by
  rw [isUnichainMDP_iff_forall_deterministic_matrix]
  refine ⟨isMDPTransitionKernel_prop7Kernel, fun d ↦ ?_⟩
  let Md : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun s s' ↦ prop7Kernel s (d s) s'
  have hMd : IsStochasticMatrix Md := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun s s' ↦ isMDPTransitionKernel_prop7Kernel.nonneg s (d s) s',
      fun s ↦ isMDPTransitionKernel_prop7Kernel.sum_eq_one s (d s)⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hMd]
  have h0_3 : 0 < Md 0 3 := by
    rcases fin_two_cases (d 0) with hd0 | hd0 <;> simp [Md, hd0]
  have h2_3 : ∃ n : ℕ, 0 < (Md ^ n) 2 3 := by
    rcases fin_two_cases (d 2) with hd2 | hd2
    · exact ⟨1, by simp [Md, hd2]⟩
    · have h20d : 0 < Md 2 0 := by simp [Md, hd2]
      exact ⟨2, pow_succ_pos_of_pos_of_pow_pos hMd h20d (by simpa only [pow_one] using h0_3)⟩
  refine ⟨3, fun x ↦ ?_⟩
  rcases fin_four_cases x with rfl | rfl | rfl | rfl
  · exact ⟨1, by simpa only [pow_one] using h0_3⟩
  · rcases fin_two_cases (d 1) with hd1 | hd1
    · obtain ⟨n, hn⟩ := h2_3
      have h12d : 0 < Md 1 2 := by simp [Md, hd1]
      exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd h12d hn⟩
    · exact ⟨1, by simp [Md, hd1]⟩
  · exact h2_3
  · exact ⟨0, by simp⟩

/-- Single-armed policy on `Fin 4` choosing action `0` deterministically at `{0, 1}` and
mixing `(1/2, 1/2)` at `{2, 3}`. -/
@[expose] noncomputable def prop7Policy : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun s a ↦
    match s with
    | 0 | 1 => if a = 0 then 1 else 0
    | 2 | 3 => 1 / 2

lemma prop7Policy_def : prop7Policy = Matrix.of fun s a ↦
    match s with
    | 0 | 1 => if a = 0 then 1 else 0
    | 2 | 3 => 1 / 2 := rfl

@[simp, grind =]
lemma prop7Policy_apply (s : Fin 4) (a : Fin 2) :
    prop7Policy s a =
      match s with
      | 0 | 1 => if a = 0 then 1 else 0
      | 2 | 3 => 1 / 2 := rfl

/-- `prop7Policy` is row-stochastic. -/
theorem isStochasticMatrix_prop7Policy : IsStochasticMatrix prop7Policy := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rcases fin_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      dsimp only [prop7Policy, Matrix.of_apply] <;> (try split_ifs) <;> norm_num
  · rcases fin_four_cases s with rfl | rfl | rfl | rfl <;> simp [prop7Policy]

/-- Stationary distribution `(1/6, 1/6, 1/3, 1/3)` of `prop7Policy` under `prop7Kernel`. -/
@[expose] noncomputable def prop7Stationary : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]

lemma prop7Stationary_def : prop7Stationary = ![1 / 6, 1 / 6, 1 / 3, 1 / 3] := rfl

@[simp, grind =]
lemma prop7Stationary_apply (s : Fin 4) :
    prop7Stationary s = (![1 / 6, 1 / 6, 1 / 3, 1 / 3] : Fin 4 → ℝ) s := rfl

/-- `prop7Stationary` is a probability distribution on `Fin 4`. -/
theorem isProbDist_prop7Stationary : IsProbDist prop7Stationary := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, by norm_num [prop7Stationary, Fin.sum_univ_four]⟩
  rcases fin_four_cases s with rfl | rfl | rfl | rfl <;> norm_num [prop7Stationary]

/-- The unique stationary distribution of `prop7Policy` under `prop7Kernel` is
`prop7Stationary`. -/
theorem policyStationary_prop7Policy :
    policyStationary
        (isUnichainMDP_prop7Kernel.isUnichain_stochastic isStochasticMatrix_prop7Policy) =
      prop7Stationary := by
  have hU_π := isUnichainMDP_prop7Kernel.isUnichain_stochastic isStochasticMatrix_prop7Policy
  have hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix prop7Kernel prop7Policy)
      prop7Stationary := by
    rw [isStationaryMeasure_iff]
    ext s
    rw [Matrix.vecMul, dotProduct]
    rcases fin_four_cases s with rfl | rfl | rfl | rfl <;>
      simp [prop7Stationary, mdpPolicyTransitionMatrix_apply, Fin.sum_univ_four,
        Fin.sum_univ_two] <;>
      norm_num
  exact (eq_policyStationary hU_π isProbDist_prop7Stationary hstat).symm

/-- The active-action rate of `prop7Policy` under `prop7Kernel` equals `1 / 3`. -/
theorem singleArmActiveRate_prop7Policy :
    singleArmActiveRate
        (isUnichainMDP_prop7Kernel.isUnichain_stochastic isStochasticMatrix_prop7Policy) =
      1 / 3 := by
  rw [singleArmActiveRate_eq_sum_stationary, policyStationary_prop7Policy]
  simp [prop7Stationary, Fin.sum_univ_four]
  norm_num

/-- The active-action rate of `prop7Policy` lies strictly in `(0, 1)`. -/
theorem singleArmActiveRate_prop7Policy_mem_Ioo :
    0 < singleArmActiveRate
        (isUnichainMDP_prop7Kernel.isUnichain_stochastic isStochasticMatrix_prop7Policy) ∧
      singleArmActiveRate
        (isUnichainMDP_prop7Kernel.isUnichain_stochastic isStochasticMatrix_prop7Policy) < 1 := by
  rw [singleArmActiveRate_prop7Policy]
  norm_num

/-- Every state in `Fin 4` belongs to the unique recurrent class of `prop7Policy`. -/
theorem uniqueClosedClass_prop7Policy_eq_univ :
    (isUnichainMDP_prop7Kernel.isUnichain_stochastic
        isStochasticMatrix_prop7Policy).uniqueClosedClass =
      Set.univ := by
  have hU_π := isUnichainMDP_prop7Kernel.isUnichain_stochastic isStochasticMatrix_prop7Policy
  refine Set.eq_univ_iff_forall.mpr fun s ↦ ?_
  rw [← hU_π.stationary_pos_iff_mem_uniqueClosedClass]
  have hs : hU_π.stationary s = prop7Stationary s := congrFun policyStationary_prop7Policy s
  rw [hs]
  rcases fin_four_cases s with rfl | rfl | rfl | rfl <;> norm_num [prop7Stationary]

/-- The all-one transition matrix of `prop7Kernel` is primitive (all entries of its `5`-th power
are strictly positive). -/
theorem isPrimitive_prop7AllOne :
    (mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4))).IsPrimitive := by
  let M := mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4))
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_prop7Kernel
      (isStochasticMatrix_allOnePolicy (Fin 4))
  have step5 : ∀ {a b c d e f : Fin 4},
      0 < M a b → 0 < M b c → 0 < M c d → 0 < M d e → 0 < M e f → 0 < (M ^ 5) a f := by
    intro a b c d e f hab hbc hcd hde hef
    have h1 : 0 < (M ^ 1) e f := by simpa only [pow_one] using hef
    exact pow_succ_pos_of_pos_of_pow_pos hM hab
      (pow_succ_pos_of_pos_of_pow_pos hM hbc
        (pow_succ_pos_of_pos_of_pow_pos hM hcd (pow_succ_pos_of_pos_of_pow_pos hM hde h1)))
  have h01 : 0 < M 0 1 := by simp [M]
  have h03 : 0 < M 0 3 := by simp [M]
  have h12 : 0 < M 1 2 := by simp [M]
  have h13 : 0 < M 1 3 := by simp [M]
  have h20 : 0 < M 2 0 := by simp [M]
  have h31 : 0 < M 3 1 := by simp [M]
  refine ⟨hM.nonneg, 5, by norm_num, fun i j ↦ ?_⟩
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl
  · exact step5 h01 h13 h31 h12 h20
  · exact step5 h01 h12 h20 h03 h31
  · exact step5 h01 h12 h20 h01 h12
  · exact step5 h01 h12 h20 h01 h13
  · exact step5 h12 h20 h01 h12 h20
  · exact step5 h12 h20 h01 h13 h31
  · exact step5 h12 h20 h03 h31 h12
  · exact step5 h12 h20 h03 h31 h13
  · exact step5 h20 h03 h31 h12 h20
  · exact step5 h20 h01 h12 h20 h01
  · exact step5 h20 h01 h13 h31 h12
  · exact step5 h20 h01 h12 h20 h03
  · exact step5 h31 h13 h31 h12 h20
  · exact step5 h31 h12 h20 h03 h31
  · exact step5 h31 h12 h20 h01 h12
  · exact step5 h31 h12 h20 h01 h13

/-- The unique recurrent class of `allOnePolicy (Fin 4)` under `prop7Kernel` is `Set.univ`. -/
theorem uniqueClosedClass_prop7AllOne_eq_univ :
    (isUnichainMDP_prop7Kernel.isUnichain_stochastic
        (isStochasticMatrix_allOnePolicy (Fin 4))).uniqueClosedClass =
      Set.univ := by
  have hIrr : (mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4))).IsIrreducible :=
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp isPrimitive_prop7AllOne).1
  exact hIrr.uniqueClosedClass_eq_univ
    (isUnichainMDP_prop7Kernel.isUnichain_stochastic (isStochasticMatrix_allOnePolicy (Fin 4)))

/-- The transition matrix of `allOnePolicy (Fin 4)` under `prop7Kernel` is globally aperiodic. -/
theorem isAperiodic_prop7AllOne :
    (mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4))).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp isPrimitive_prop7AllOne).2

/-- The transition matrix of `allOnePolicy (Fin 4)` under `prop7Kernel` is aperiodic on its
unique recurrent class. -/
theorem aperiodic_on_closedClass_prop7AllOne :
    ∀ x ∈ (isUnichainMDP_prop7Kernel.isUnichain_stochastic
        (isStochasticMatrix_allOnePolicy (Fin 4))).uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        0 < (mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4)) ^ k) x x :=
  fun x _ ↦ (Matrix.isAperiodic_iff _).mp isAperiodic_prop7AllOne x

/-- Candidate cycle `C* = [2, 3]` for literal Proposition 7 on `prop7Kernel`. -/
@[expose] def prop7Cycle : List (Fin 4) := [2, 3]

lemma prop7Cycle_def : prop7Cycle = [2, 3] := rfl

/-- `prop7Cycle = [2, 3]` satisfies every literal Proposition 7 hypothesis under `prop7Kernel` and
`prop7Policy` (it is a simple cycle under `prop7Policy` inside `S_π ∩ S_1` with `0 < π s 1`
for every `s ∈ prop7Cycle`). -/
theorem prop7Cycle_spec :
    IsCycleUnderPolicy prop7Kernel prop7Policy prop7Cycle ∧ prop7Cycle.Nodup ∧
      ∀ s ∈ prop7Cycle,
        s ∈ (isUnichainMDP_prop7Kernel.isUnichain_stochastic
            isStochasticMatrix_prop7Policy).uniqueClosedClass ∩
          (isUnichainMDP_prop7Kernel.isUnichain_stochastic
            (isStochasticMatrix_allOnePolicy (Fin 4))).uniqueClosedClass ∧
          0 < prop7Policy s 1 := by
  refine ⟨⟨by decide, fun i ↦ ?_⟩, by decide, fun s hs ↦ ?_⟩
  · rcases fin_two_cases i with rfl | rfl <;>
      simp [prop7Cycle, mdpPolicyTransitionMatrix_apply]
  · rw [uniqueClosedClass_prop7Policy_eq_univ, uniqueClosedClass_prop7AllOne_eq_univ,
      Set.inter_self]
    simp only [prop7Cycle, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨Set.mem_univ _, by simp⟩

/-- Off-diagonal closed pair invariant `E = {(0, 1), (1, 0), (2, 3), (3, 2)}` for `prop7Kernel`
and `prop7Policy`. -/
@[expose] def prop7InvSet : Set (Fin 4 × Fin 4) := {(0, 1), (1, 0), (2, 3), (3, 2)}

lemma prop7InvSet_def : prop7InvSet = {(0, 1), (1, 0), (2, 3), (3, 2)} := rfl

@[simp, grind =]
lemma mem_prop7InvSet_iff (p : Fin 4 × Fin 4) :
    p ∈ prop7InvSet ↔ p = (0, 1) ∨ p = (1, 0) ∨ p = (2, 3) ∨ p = (3, 2) := Iff.rfl

/-- `prop7InvSet` is closed under `LFStep prop7Kernel prop7Policy`. -/
theorem prop7InvSet_closed_lfStep :
    ∀ p ∈ prop7InvSet, ∀ q : Fin 4 × Fin 4, LFStep prop7Kernel prop7Policy p q →
      q ∈ prop7InvSet := by
  intro p hp q hstep
  rw [lfStep_iff] at hstep
  obtain ⟨a, ha, hp1, hp2⟩ := hstep
  rcases q with ⟨q1, q2⟩
  dsimp only at ha hp1 hp2
  rw [mem_prop7InvSet_iff] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl
  · have ha0 : a = 0 := by
      rcases fin_two_cases a with rfl | rfl
      · exact rfl
      · simp at ha
    subst ha0
    have hq1 : q1 = 3 := by dsimp only [prop7Kernel] at hp1; by_contra h; simp [h] at hp1
    have hq2 : q2 = 2 := by dsimp only [prop7Kernel] at hp2; by_contra h; simp [h] at hp2
    subst hq1 hq2
    exact Or.inr (Or.inr (Or.inr rfl))
  · have ha0 : a = 0 := by
      rcases fin_two_cases a with rfl | rfl
      · exact rfl
      · simp at ha
    subst ha0
    have hq1 : q1 = 2 := by dsimp only [prop7Kernel] at hp1; by_contra h; simp [h] at hp1
    have hq2 : q2 = 3 := by dsimp only [prop7Kernel] at hp2; by_contra h; simp [h] at hp2
    subst hq1 hq2
    exact Or.inr (Or.inr (Or.inl rfl))
  · rcases fin_two_cases a with rfl | rfl
    · have hq1 : q1 = 3 := by dsimp only [prop7Kernel] at hp1; by_contra h; simp [h] at hp1
      have hq2 : q2 = 2 := by dsimp only [prop7Kernel] at hp2; by_contra h; simp [h] at hp2
      subst hq1 hq2
      exact Or.inr (Or.inr (Or.inr rfl))
    · have hq1 : q1 = 0 := by dsimp only [prop7Kernel] at hp1; by_contra h; simp [h] at hp1
      have hq2 : q2 = 1 := by dsimp only [prop7Kernel] at hp2; by_contra h; simp [h] at hp2
      subst hq1 hq2
      exact Or.inl rfl
  · rcases fin_two_cases a with rfl | rfl
    · have hq1 : q1 = 2 := by dsimp only [prop7Kernel] at hp1; by_contra h; simp [h] at hp1
      have hq2 : q2 = 3 := by dsimp only [prop7Kernel] at hp2; by_contra h; simp [h] at hp2
      subst hq1 hq2
      exact Or.inr (Or.inr (Or.inl rfl))
    · have hq1 : q1 = 1 := by dsimp only [prop7Kernel] at hp1; by_contra h; simp [h] at hp1
      have hq2 : q2 = 0 := by dsimp only [prop7Kernel] at hp2; by_contra h; simp [h] at hp2
      subst hq1 hq2
      exact Or.inr (Or.inl rfl)

/-- Starting from `(2, 0, 3, 0)`, both `stateMeanSyncTime` and `meanSyncTime` equal `⊤` under
`prop7Kernel` and `prop7Policy`, so `HasFiniteSyncTime` fails. -/
theorem prop7_syncTime_eq_top :
    stateMeanSyncTime isMDPTransitionKernel_prop7Kernel isStochasticMatrix_prop7Policy
        (2, 0, 3, 0) = ⊤ ∧
      meanSyncTime isMDPTransitionKernel_prop7Kernel isStochasticMatrix_prop7Policy
        (2, 0, 3, 0) = ⊤ ∧
      ¬ HasFiniteSyncTime isMDPTransitionKernel_prop7Kernel isStochasticMatrix_prop7Policy :=
  stateMeanSyncTime_and_meanSyncTime_eq_top_of_closedSet isMDPTransitionKernel_prop7Kernel
    isStochasticMatrix_prop7Policy prop7InvSet
    (fun p hp ↦ by rw [mem_prop7InvSet_iff] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
    prop7InvSet_closed_lfStep (2, 0, 3, 0) (by simp) rfl (by simp)

/-- Refutation of literal Proposition 7 (`\label{prop:one-cycle-imply-synchronization}` without
action-consistent leader-cycle transitions): `(prop7Kernel, prop7Policy, prop7Cycle)` satisfies
every standing and local hypothesis of literal Proposition 7, yet `HasFiniteSyncTime` fails with
infinite state-only and joint mean synchronization time from `(2, 0, 3, 0)`. -/
theorem literal_prop7_counterexample :
    let hU := isUnichainMDP_prop7Kernel
    let hπ := isStochasticMatrix_prop7Policy
    let hU_π := hU.isUnichain_stochastic hπ
    let hU_1 := hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy (Fin 4))
    (0 < singleArmActiveRate hU_π ∧ singleArmActiveRate hU_π < 1) ∧
      (mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4))).IsAperiodic ∧
      (∀ x ∈ hU_1.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        0 < (mdpPolicyTransitionMatrix prop7Kernel (allOnePolicy (Fin 4)) ^ k) x x) ∧
      IsCycleUnderPolicy prop7Kernel prop7Policy prop7Cycle ∧
      prop7Cycle.Nodup ∧
      (∀ s ∈ prop7Cycle, s ∈ hU_π.uniqueClosedClass ∩ hU_1.uniqueClosedClass ∧
        0 < prop7Policy s 1) ∧
      stateMeanSyncTime hU.isMDPTransitionKernel hπ (2, 0, 3, 0) = ⊤ ∧
      meanSyncTime hU.isMDPTransitionKernel hπ (2, 0, 3, 0) = ⊤ ∧
      ¬ HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  ⟨singleArmActiveRate_prop7Policy_mem_Ioo, isAperiodic_prop7AllOne,
    aperiodic_on_closedClass_prop7AllOne, prop7Cycle_spec.1, prop7Cycle_spec.2.1,
    prop7Cycle_spec.2.2, prop7_syncTime_eq_top.1, prop7_syncTime_eq_top.2.1,
    prop7_syncTime_eq_top.2.2⟩

end Prop7Counterexample

/-! ### Part 3: Eight-State Counterexample to Literal Proposition 6 -/

section Prop6Counterexample

/-- Eight-state MDP transition kernel on `Fin 8` refuting literal Proposition 6 without
action-consistent leader-cycle transitions: `Ca = [4, 5]` is a 2-cycle under `prop6Policy`
using action `0` at `4 → 5 → 4`, `Cb = [3, 6, 7]` is a 3-cycle under every policy, and states
`{0, 1, 2}` interact to trap the follower outside `Cb`. -/
@[expose] noncomputable def prop6Kernel (s : Fin 8) (a : Fin 2) (s' : Fin 8) : ℝ :=
  match s, a with
  | 0, _ => if s' = 2 then 1 else 0
  | 1, 0 => if s' = 0 then 1 else 0
  | 1, 1 => if s' = 0 ∨ s' = 3 then 1 / 2 else 0
  | 2, 0 => if s' = 0 then 1 else 0
  | 2, 1 => if s' = 1 then 1 else 0
  | 3, _ => if s' = 6 then 1 else 0
  | 4, 0 => if s' = 1 ∨ s' = 5 then 1 / 2 else 0
  | 4, 1 => if s' = 0 then 1 else 0
  | 5, 0 => if s' = 4 then 1 else 0
  | 5, 1 => if s' = 0 then 1 else 0
  | 6, _ => if s' = 7 then 1 else 0
  | 7, _ => if s' = 3 ∨ s' = 4 then 1 / 2 else 0

lemma prop6Kernel_def : prop6Kernel = fun s a s' ↦
    match s, a with
    | 0, _ => if s' = 2 then 1 else 0
    | 1, 0 => if s' = 0 then 1 else 0
    | 1, 1 => if s' = 0 ∨ s' = 3 then 1 / 2 else 0
    | 2, 0 => if s' = 0 then 1 else 0
    | 2, 1 => if s' = 1 then 1 else 0
    | 3, _ => if s' = 6 then 1 else 0
    | 4, 0 => if s' = 1 ∨ s' = 5 then 1 / 2 else 0
    | 4, 1 => if s' = 0 then 1 else 0
    | 5, 0 => if s' = 4 then 1 else 0
    | 5, 1 => if s' = 0 then 1 else 0
    | 6, _ => if s' = 7 then 1 else 0
    | 7, _ => if s' = 3 ∨ s' = 4 then 1 / 2 else 0 := rfl

@[simp, grind =]
lemma prop6Kernel_apply (s : Fin 8) (a : Fin 2) (s' : Fin 8) :
    prop6Kernel s a s' =
      match s, a with
      | 0, _ => if s' = 2 then 1 else 0
      | 1, 0 => if s' = 0 then 1 else 0
      | 1, 1 => if s' = 0 ∨ s' = 3 then 1 / 2 else 0
      | 2, 0 => if s' = 0 then 1 else 0
      | 2, 1 => if s' = 1 then 1 else 0
      | 3, _ => if s' = 6 then 1 else 0
      | 4, 0 => if s' = 1 ∨ s' = 5 then 1 / 2 else 0
      | 4, 1 => if s' = 0 then 1 else 0
      | 5, 0 => if s' = 4 then 1 else 0
      | 5, 1 => if s' = 0 then 1 else 0
      | 6, _ => if s' = 7 then 1 else 0
      | 7, _ => if s' = 3 ∨ s' = 4 then 1 / 2 else 0 := rfl

/-- `prop6Kernel` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_prop6Kernel : IsMDPTransitionKernel prop6Kernel := by
  intro a
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rcases fin_eight_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      dsimp only [prop6Kernel, Matrix.of_apply] <;> split_ifs <;> norm_num
  · rcases fin_eight_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      simp [prop6Kernel, Fin.sum_univ_eight] <;> norm_num

/-- `prop6Kernel` satisfies the all-policy unichain condition `IsUnichainMDP`. -/
theorem isUnichainMDP_prop6Kernel : IsUnichainMDP prop6Kernel := by
  rw [isUnichainMDP_iff_forall_deterministic_matrix]
  refine ⟨isMDPTransitionKernel_prop6Kernel, fun d ↦ ?_⟩
  let Md : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun s s' ↦ prop6Kernel s (d s) s'
  have hMd : IsStochasticMatrix Md := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun s s' ↦ isMDPTransitionKernel_prop6Kernel.nonneg s (d s) s',
      fun s ↦ isMDPTransitionKernel_prop6Kernel.sum_eq_one s (d s)⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hMd]
  have h0 : 0 < (Md ^ 0) 0 0 := by simp
  have h1 : ∃ n : ℕ, 0 < (Md ^ n) 1 0 := by
    rcases fin_two_cases (d 1) with hd | hd <;> exact ⟨1, by simp [Md, hd]⟩
  have h2 : ∃ n : ℕ, 0 < (Md ^ n) 2 0 := by
    rcases fin_two_cases (d 2) with hd | hd
    · exact ⟨1, by simp [Md, hd]⟩
    · obtain ⟨n, hn⟩ := h1
      exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd (by simp [Md, hd]) hn⟩
  have h4 : ∃ n : ℕ, 0 < (Md ^ n) 4 0 := by
    rcases fin_two_cases (d 4) with hd | hd
    · obtain ⟨n, hn⟩ := h1
      exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd (by simp [Md, hd]) hn⟩
    · exact ⟨1, by simp [Md, hd]⟩
  have h7 : ∃ n : ℕ, 0 < (Md ^ n) 7 0 := by
    obtain ⟨n, hn⟩ := h4
    have h74 : 0 < Md 7 4 := by rcases fin_two_cases (d 7) with hd | hd <;> simp [Md]
    exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd h74 hn⟩
  have h6 : ∃ n : ℕ, 0 < (Md ^ n) 6 0 := by
    obtain ⟨n, hn⟩ := h7
    have h67 : 0 < Md 6 7 := by rcases fin_two_cases (d 6) with hd | hd <;> simp [Md]
    exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd h67 hn⟩
  have h3 : ∃ n : ℕ, 0 < (Md ^ n) 3 0 := by
    obtain ⟨n, hn⟩ := h6
    have h36 : 0 < Md 3 6 := by rcases fin_two_cases (d 3) with hd | hd <;> simp [Md]
    exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd h36 hn⟩
  have h5 : ∃ n : ℕ, 0 < (Md ^ n) 5 0 := by
    rcases fin_two_cases (d 5) with hd | hd
    · obtain ⟨n, hn⟩ := h4
      exact ⟨n + 1, pow_succ_pos_of_pos_of_pow_pos hMd (by simp [Md, hd]) hn⟩
    · exact ⟨1, by simp [Md, hd]⟩
  refine ⟨0, fun x ↦ ?_⟩
  rcases fin_eight_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, h0⟩, h1, h2, h3, h4, h5, h6, h7]

/-- Single-armed policy on `Fin 8` playing action `0` at `{0, 3, 6, 7}`, action `1` at `1`, and
mixing `(1/2, 1/2)` at `{2, 4, 5}`. -/
@[expose] noncomputable def prop6Policy : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun s a ↦
    match s with
    | 0 | 3 | 6 | 7 => if a = 0 then 1 else 0
    | 1 => if a = 1 then 1 else 0
    | 2 | 4 | 5 => 1 / 2

lemma prop6Policy_def : prop6Policy = Matrix.of fun s a ↦
    match s with
    | 0 | 3 | 6 | 7 => if a = 0 then 1 else 0
    | 1 => if a = 1 then 1 else 0
    | 2 | 4 | 5 => 1 / 2 := rfl

@[simp, grind =]
lemma prop6Policy_apply (s : Fin 8) (a : Fin 2) :
    prop6Policy s a =
      match s with
      | 0 | 3 | 6 | 7 => if a = 0 then 1 else 0
      | 1 => if a = 1 then 1 else 0
      | 2 | 4 | 5 => 1 / 2 := rfl

/-- `prop6Policy` is row-stochastic. -/
theorem isStochasticMatrix_prop6Policy : IsStochasticMatrix prop6Policy := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rcases fin_eight_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      dsimp only [prop6Policy, Matrix.of_apply] <;> (try split_ifs) <;> norm_num
  · rcases fin_eight_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [prop6Policy]

/-- Every state in `Fin 8` belongs to the unique recurrent class of `prop6Policy` under
`prop6Kernel`. -/
theorem uniqueClosedClass_prop6Policy_eq_univ :
    (isUnichainMDP_prop6Kernel.isUnichain_stochastic
        isStochasticMatrix_prop6Policy).uniqueClosedClass =
      Set.univ := by
  have hU_π := isUnichainMDP_prop6Kernel.isUnichain_stochastic isStochasticMatrix_prop6Policy
  let M := mdpPolicyTransitionMatrix prop6Kernel prop6Policy
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_prop6Kernel
      isStochasticMatrix_prop6Policy
  have h02 : 0 < M 0 2 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h21 : 0 < M 2 1 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h13 : 0 < M 1 3 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h36 : 0 < M 3 6 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h67 : 0 < M 6 7 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h74 : 0 < M 7 4 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h45 : 0 < M 4 5 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h10 : 0 < M 1 0 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h20 : 0 < M 2 0 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h40 : 0 < M 4 0 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have h50 : 0 < M 5 0 := by simp [M, mdpPolicyTransitionMatrix_apply]
  have hfrom0 : ∀ y : Fin 8, ∃ k : ℕ, 0 < (M ^ k) 0 y := by
    have k0 : 0 < (M ^ 0) 0 0 := by simp
    have k2 : 0 < (M ^ 1) 0 2 := (pow_one M).symm ▸ h02
    have k1 : 0 < (M ^ 2) 0 1 := pow_add_pos_of_pow_pos hM k2 ((pow_one M).symm ▸ h21)
    have k3 : 0 < (M ^ 3) 0 3 := pow_add_pos_of_pow_pos hM k1 ((pow_one M).symm ▸ h13)
    have k6 : 0 < (M ^ 4) 0 6 := pow_add_pos_of_pow_pos hM k3 ((pow_one M).symm ▸ h36)
    have k7 : 0 < (M ^ 5) 0 7 := pow_add_pos_of_pow_pos hM k6 ((pow_one M).symm ▸ h67)
    have k4 : 0 < (M ^ 6) 0 4 := pow_add_pos_of_pow_pos hM k7 ((pow_one M).symm ▸ h74)
    have k5 : 0 < (M ^ 7) 0 5 := pow_add_pos_of_pow_pos hM k4 ((pow_one M).symm ▸ h45)
    intro y
    rcases fin_eight_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, k0⟩, ⟨2, k1⟩, ⟨1, k2⟩, ⟨3, k3⟩, ⟨6, k4⟩, ⟨7, k5⟩, ⟨4, k6⟩, ⟨5, k7⟩]
  have hto0 : ∀ x : Fin 8, ∃ m : ℕ, 0 < (M ^ m) x 0 := by
    have m7 : 0 < (M ^ 2) 7 0 :=
      pow_succ_pos_of_pos_of_pow_pos hM h74 (by simpa only [pow_one] using h40)
    have m6 : 0 < (M ^ 3) 6 0 := pow_succ_pos_of_pos_of_pow_pos hM h67 m7
    have m3 : 0 < (M ^ 4) 3 0 := pow_succ_pos_of_pos_of_pow_pos hM h36 m6
    intro x
    rcases fin_eight_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa only [pow_one] using h10⟩
    · exact ⟨1, by simpa only [pow_one] using h20⟩
    · exact ⟨4, m3⟩
    · exact ⟨1, by simpa only [pow_one] using h40⟩
    · exact ⟨1, by simpa only [pow_one] using h50⟩
    · exact ⟨3, m6⟩
    · exact ⟨2, m7⟩
  refine Set.eq_univ_iff_forall.mpr fun y ↦ mem_uniqueClosedClass_of_forall_pow_pos hU_π fun x ↦ ?_
  obtain ⟨m, hm⟩ := hto0 x
  obtain ⟨k, hk⟩ := hfrom0 y
  exact ⟨m + k, pow_add_pos_of_pow_pos hM hm hk⟩

/-- The active-action rate of `prop6Policy` under `prop6Kernel` lies strictly in `(0, 1)`. -/
theorem singleArmActiveRate_prop6Policy_mem_Ioo :
    0 < singleArmActiveRate
        (isUnichainMDP_prop6Kernel.isUnichain_stochastic isStochasticMatrix_prop6Policy) ∧
      singleArmActiveRate
        (isUnichainMDP_prop6Kernel.isUnichain_stochastic isStochasticMatrix_prop6Policy) < 1 := by
  have hU_π := isUnichainMDP_prop6Kernel.isUnichain_stochastic isStochasticMatrix_prop6Policy
  have hstat_nn (s : Fin 8) : 0 ≤ policyStationary hU_π s :=
    (isProbDist_policyStationary hU_π).nonneg s
  have hstat_sum : ∑ s : Fin 8, policyStationary hU_π s = 1 :=
    (isProbDist_policyStationary hU_π).sum_eq_one
  have hs0_pos : 0 < policyStationary hU_π 0 := by
    rw [policyStationary_apply, hU_π.stationary_pos_iff_mem_uniqueClosedClass,
      uniqueClosedClass_prop6Policy_eq_univ]
    trivial
  have hs1_pos : 0 < policyStationary hU_π 1 := by
    rw [policyStationary_apply, hU_π.stationary_pos_iff_mem_uniqueClosedClass,
      uniqueClosedClass_prop6Policy_eq_univ]
    trivial
  rw [singleArmActiveRate_eq_sum_stationary]
  refine ⟨?_, ?_⟩
  · have hπ1 : (0 : ℝ) < prop6Policy 1 1 := by simp
    exact lt_of_lt_of_le (mul_pos hs1_pos hπ1)
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hstat_nn s)
          (isStochasticMatrix_prop6Policy.nonneg s 1))
        (Finset.mem_univ 1))
  · rw [← hstat_sum]
    have hle1 (s : Fin 8) : prop6Policy s 1 ≤ 1 := by
      have hrow := isStochasticMatrix_prop6Policy.row_sum s
      rw [Fin.sum_univ_two] at hrow
      linarith [isStochasticMatrix_prop6Policy.nonneg s 0]
    refine Finset.sum_lt_sum (fun s _ ↦ mul_le_of_le_one_right (hstat_nn s) (hle1 s))
      ⟨0, Finset.mem_univ 0, ?_⟩
    have hπ0 : prop6Policy 0 1 < 1 := by simp
    exact mul_lt_of_lt_one_right hs0_pos hπ0

/-- First cycle `Ca = [4, 5]` (length 2) for literal Proposition 6 on `prop6Kernel`. -/
@[expose] def prop6CycleA : List (Fin 8) := [4, 5]

lemma prop6CycleA_def : prop6CycleA = [4, 5] := rfl

/-- Second all-policy cycle `Cb = [3, 6, 7]` (length 3) for literal Proposition 6 on
`prop6Kernel`. -/
@[expose] def prop6CycleB : List (Fin 8) := [3, 6, 7]

lemma prop6CycleB_def : prop6CycleB = [3, 6, 7] := rfl

/-- Every state in `prop6CycleB = [3, 6, 7]` lies in the unique recurrent class of
`allOnePolicy (Fin 8)` under `prop6Kernel`. -/
theorem mem_uniqueClosedClass_prop6AllOne_of_mem_prop6CycleB {s : Fin 8} (hs : s ∈ prop6CycleB) :
    s ∈ (isUnichainMDP_prop6Kernel.isUnichain_stochastic
      (isStochasticMatrix_allOnePolicy (Fin 8))).uniqueClosedClass := by
  have hU_1 := isUnichainMDP_prop6Kernel.isUnichain_stochastic
    (isStochasticMatrix_allOnePolicy (Fin 8))
  let M1 := mdpPolicyTransitionMatrix prop6Kernel (allOnePolicy (Fin 8))
  have hM1 : IsStochasticMatrix M1 :=
    isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_prop6Kernel
      (isStochasticMatrix_allOnePolicy (Fin 8))
  have h02 : 0 < M1 0 2 := by simp [M1]
  have h13 : 0 < M1 1 3 := by simp [M1]
  have h21 : 0 < M1 2 1 := by simp [M1]
  have h36 : 0 < M1 3 6 := by simp [M1]
  have h40 : 0 < M1 4 0 := by simp [M1]
  have h50 : 0 < M1 5 0 := by simp [M1]
  have h67 : 0 < M1 6 7 := by simp [M1]
  have h73 : 0 < M1 7 3 := by simp [M1]
  have hto3 : ∀ x : Fin 8, ∃ m : ℕ, 0 < (M1 ^ m) x 3 := by
    have m2 : 0 < (M1 ^ 2) 2 3 :=
      pow_succ_pos_of_pos_of_pow_pos hM1 h21 (by simpa only [pow_one] using h13)
    have m0 : 0 < (M1 ^ 3) 0 3 := pow_succ_pos_of_pos_of_pow_pos hM1 h02 m2
    have m4 : 0 < (M1 ^ 4) 4 3 := pow_succ_pos_of_pos_of_pow_pos hM1 h40 m0
    have m5 : 0 < (M1 ^ 4) 5 3 := pow_succ_pos_of_pos_of_pow_pos hM1 h50 m0
    have m6 : 0 < (M1 ^ 2) 6 3 :=
      pow_succ_pos_of_pos_of_pow_pos hM1 h67 (by simpa only [pow_one] using h73)
    intro x
    rcases fin_eight_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, m0⟩
    · exact ⟨1, by simpa only [pow_one] using h13⟩
    · exact ⟨2, m2⟩
    · exact ⟨0, by simp⟩
    · exact ⟨4, m4⟩
    · exact ⟨4, m5⟩
    · exact ⟨2, m6⟩
    · exact ⟨1, by simpa only [pow_one] using h73⟩
  have hfrom3 : ∃ k : ℕ, 0 < (M1 ^ k) 3 s := by
    simp only [prop6CycleB, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa only [pow_one] using h36⟩
    · exact ⟨2, pow_succ_pos_of_pos_of_pow_pos hM1 h36 (by simpa only [pow_one] using h67)⟩
  refine mem_uniqueClosedClass_of_forall_pow_pos hU_1 fun x ↦ ?_
  obtain ⟨m, hm⟩ := hto3 x
  obtain ⟨k, hk⟩ := hfrom3
  exact ⟨m + k, pow_add_pos_of_pow_pos hM1 hm hk⟩

/-- `prop6CycleA = [4, 5]` and `prop6CycleB = [3, 6, 7]` satisfy all literal Proposition 6
cycle hypotheses under `prop6Kernel` and `prop6Policy`. -/
theorem prop6Cycles_spec :
    IsCycleUnderPolicy prop6Kernel prop6Policy prop6CycleA ∧ prop6CycleA.Nodup ∧
      (∀ s ∈ prop6CycleA, s ∈ (isUnichainMDP_prop6Kernel.isUnichain_stochastic
          isStochasticMatrix_prop6Policy).uniqueClosedClass ∧ 0 < prop6Policy s 1) ∧
      IsCycleUnderAnyPolicy prop6Kernel prop6CycleB ∧ prop6CycleB.Nodup ∧
      (∀ s ∈ prop6CycleB,
        s ∈ (isUnichainMDP_prop6Kernel.isUnichain_stochastic
            isStochasticMatrix_prop6Policy).uniqueClosedClass ∩
          (isUnichainMDP_prop6Kernel.isUnichain_stochastic
            (isStochasticMatrix_allOnePolicy (Fin 8))).uniqueClosedClass) ∧
      Nat.Coprime prop6CycleA.length prop6CycleB.length := by
  refine ⟨⟨by decide, fun i ↦ ?_⟩, by decide, fun s hs ↦ ?_,
    ⟨by decide, fun a i ↦ ?_⟩, by decide, fun s hs ↦ ?_, by decide⟩
  · rcases fin_two_cases i with rfl | rfl <;>
      simp [prop6CycleA, mdpPolicyTransitionMatrix_apply]
  · rw [uniqueClosedClass_prop6Policy_eq_univ]
    simp only [prop6CycleA, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨Set.mem_univ _, by simp⟩
  · rcases fin_two_cases a with rfl | rfl <;>
      rcases fin_three_cases i with rfl | rfl | rfl <;>
      simp [prop6CycleB]
  · rw [uniqueClosedClass_prop6Policy_eq_univ]
    exact ⟨Set.mem_univ _, mem_uniqueClosedClass_prop6AllOne_of_mem_prop6CycleB hs⟩

/-- Off-diagonal 18-pair closed invariant set `R' ⊆ Fin 8 × Fin 8` trapping the follower inside
`{0, 1, 2}` and away from the leader under `LFStep prop6Kernel prop6Policy`. -/
@[expose] def prop6InvSet : Set (Fin 8 × Fin 8) :=
  {p | (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ p.1 ≠ p.2 ∧
    (p.2 = 1 ∨ p.2 = 4 ∨ p.2 = 5 → p.1 ≠ 1) ∧ (p.2 = 2 → p.1 = 0)}

lemma prop6InvSet_def : prop6InvSet =
    {p : Fin 8 × Fin 8 | (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ p.1 ≠ p.2 ∧
      (p.2 = 1 ∨ p.2 = 4 ∨ p.2 = 5 → p.1 ≠ 1) ∧ (p.2 = 2 → p.1 = 0)} := rfl

@[simp, grind =]
lemma mem_prop6InvSet_iff (p : Fin 8 × Fin 8) :
    p ∈ prop6InvSet ↔ (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ p.1 ≠ p.2 ∧
      (p.2 = 1 ∨ p.2 = 4 ∨ p.2 = 5 → p.1 ≠ 1) ∧ (p.2 = 2 → p.1 = 0) := Iff.rfl

/-- `prop6InvSet` is closed under `LFStep prop6Kernel prop6Policy`. -/
theorem prop6InvSet_closed_lfStep :
    ∀ p ∈ prop6InvSet, ∀ q : Fin 8 × Fin 8, LFStep prop6Kernel prop6Policy p q →
      q ∈ prop6InvSet := by
  intro p hp q hstep
  rw [lfStep_iff] at hstep
  obtain ⟨a, ha, hp1, hp2⟩ := hstep
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rw [mem_prop6InvSet_iff] at hp ⊢
  dsimp only at hp ha hp1 hp2 ⊢
  rcases hp with ⟨hp1_set, hne, h145, h20⟩
  rcases hp1_set with rfl | rfl | rfl
  · have hq1 : q1 = 2 := by
      rcases fin_two_cases a with rfl | rfl <;> dsimp only [prop6Kernel] at hp1 <;>
        (by_contra h; simp [h] at hp1)
    subst hq1
    have hq2 : q2 ≠ 2 := by
      intro hq2_eq
      subst hq2_eq
      rcases fin_eight_cases p2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hne rfl
      all_goals
        rcases fin_two_cases a with rfl | rfl <;> simp at hp2
    exact ⟨Or.inr (Or.inr rfl), fun h ↦ hq2 h.symm, fun _ h1 ↦ by simp at h1,
      fun h2 ↦ absurd h2 hq2⟩
  · have hp2_set : p2 = 0 ∨ p2 = 3 ∨ p2 = 6 ∨ p2 = 7 := by
      rcases fin_eight_cases p2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact absurd (h20 rfl) (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact absurd (h145 (Or.inr (Or.inl rfl))) (by decide)
      · exact absurd (h145 (Or.inr (Or.inr rfl))) (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have ha0 : a = 0 := by
      rcases hp2_set with rfl | rfl | rfl | rfl <;>
        · rcases fin_two_cases a with rfl | rfl
          · exact rfl
          · simp at ha
    subst ha0
    have hq1 : q1 = 0 := by dsimp only [prop6Kernel] at hp1; by_contra h; simp [h] at hp1
    subst hq1
    have hq2 : q2 ≠ 0 := by
      intro hq2_eq
      subst hq2_eq
      rcases hp2_set with rfl | rfl | rfl | rfl <;> simp at hp2
    exact ⟨Or.inl rfl, fun h ↦ hq2 h.symm, fun _ h1 ↦ by simp at h1, fun _ ↦ rfl⟩
  · rcases fin_two_cases a with rfl | rfl
    · have hq1 : q1 = 0 := by dsimp only [prop6Kernel] at hp1; by_contra h; simp [h] at hp1
      subst hq1
      have hp2_ne1 : p2 ≠ 1 := by intro h; subst h; simp at ha
      have hq2 : q2 ≠ 0 := by
        intro hq2_eq
        subst hq2_eq
        rcases fin_eight_cases p2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hp2
        · exact hp2_ne1 rfl
        · exact hne rfl
        · simp at hp2
        · simp at hp2
        · simp at hp2
        · simp at hp2
        · simp at hp2
      exact ⟨Or.inl rfl, fun h ↦ hq2 h.symm, fun _ h1 ↦ by simp at h1, fun _ ↦ rfl⟩
    · have hq1 : q1 = 1 := by dsimp only [prop6Kernel] at hp1; by_contra h; simp [h] at hp1
      subst hq1
      have hp2_set : p2 = 1 ∨ p2 = 4 ∨ p2 = 5 := by
        rcases fin_eight_cases p2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at ha
        · exact Or.inl rfl
        · exact absurd rfl hne
        · simp at ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · simp at ha
        · simp at ha
      have hq2 : q2 = 0 ∨ q2 = 3 := by
        rcases hp2_set with rfl | rfl | rfl <;> dsimp only [prop6Kernel] at hp2
        · by_contra h; push Not at h; simp [h.1, h.2] at hp2
        · by_contra h; push Not at h; simp [h.1] at hp2
        · by_contra h; push Not at h; simp [h.1] at hp2
      rcases hq2 with rfl | rfl <;> exact ⟨Or.inr (Or.inl rfl), by decide, by simp, by simp⟩

/-- Starting from `(0, 0, 2, 0)`, both `stateMeanSyncTime` and `meanSyncTime` equal `⊤` under
`prop6Kernel` and `prop6Policy`, so `HasFiniteSyncTime` fails. -/
theorem prop6_syncTime_eq_top :
    stateMeanSyncTime isMDPTransitionKernel_prop6Kernel isStochasticMatrix_prop6Policy
        (0, 0, 2, 0) = ⊤ ∧
      meanSyncTime isMDPTransitionKernel_prop6Kernel isStochasticMatrix_prop6Policy
        (0, 0, 2, 0) = ⊤ ∧
      ¬ HasFiniteSyncTime isMDPTransitionKernel_prop6Kernel isStochasticMatrix_prop6Policy :=
  stateMeanSyncTime_and_meanSyncTime_eq_top_of_closedSet isMDPTransitionKernel_prop6Kernel
    isStochasticMatrix_prop6Policy prop6InvSet
    (fun p hp ↦ (mem_prop6InvSet_iff p).mp hp |>.2.1)
    prop6InvSet_closed_lfStep (0, 0, 2, 0) (by simp) rfl (by simp)

/-- Refutation of literal Proposition 6 (`\label{prop:two-cycles-imply-synchronization}` without
action-consistent leader-cycle transitions): `(prop6Kernel, prop6Policy, prop6CycleA, prop6CycleB)`
satisfies every standing and local hypothesis of literal Proposition 6, yet `HasFiniteSyncTime`
fails with infinite state-only and joint mean synchronization time from `(0, 0, 2, 0)`. -/
theorem literal_prop6_counterexample :
    let hU := isUnichainMDP_prop6Kernel
    let hπ := isStochasticMatrix_prop6Policy
    let hU_π := hU.isUnichain_stochastic hπ
    let hU_1 := hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy (Fin 8))
    (0 < singleArmActiveRate hU_π ∧ singleArmActiveRate hU_π < 1) ∧
      IsCycleUnderPolicy prop6Kernel prop6Policy prop6CycleA ∧
      prop6CycleA.Nodup ∧
      (∀ s ∈ prop6CycleA, s ∈ hU_π.uniqueClosedClass ∧ 0 < prop6Policy s 1) ∧
      IsCycleUnderAnyPolicy prop6Kernel prop6CycleB ∧
      prop6CycleB.Nodup ∧
      (∀ s ∈ prop6CycleB, s ∈ hU_π.uniqueClosedClass ∩ hU_1.uniqueClosedClass) ∧
      Nat.Coprime prop6CycleA.length prop6CycleB.length ∧
      stateMeanSyncTime hU.isMDPTransitionKernel hπ (0, 0, 2, 0) = ⊤ ∧
      meanSyncTime hU.isMDPTransitionKernel hπ (0, 0, 2, 0) = ⊤ ∧
      ¬ HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  ⟨singleArmActiveRate_prop6Policy_mem_Ioo, prop6Cycles_spec.1, prop6Cycles_spec.2.1,
    prop6Cycles_spec.2.2.1, prop6Cycles_spec.2.2.2.1, prop6Cycles_spec.2.2.2.2.1,
    prop6Cycles_spec.2.2.2.2.2.1, prop6Cycles_spec.2.2.2.2.2.2, prop6_syncTime_eq_top.1,
    prop6_syncTime_eq_top.2.1, prop6_syncTime_eq_top.2.2⟩

end Prop6Counterexample

end Papers.arxiv_2306_00196

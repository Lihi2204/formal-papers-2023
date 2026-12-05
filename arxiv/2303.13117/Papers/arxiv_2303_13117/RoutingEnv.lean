module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching Pui Wan, Tung Li, and Jason Min Wang,
   "RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research",
   arXiv:2303.13117 (v1), https://arxiv.org/abs/2303.13117v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Routing Environments, Mask Adapters, and Bi-Level Vectorization in RLOR

Constructive reinforcement learning environments, observation-mask adapters, and bi-level
vectorized rollout semantics for planar Euclidean vehicle routing problems in RLOR
(`arXiv:2303.13117v1`):

1. **Action-mask polarity involution (`maskBoolOfIndicator`, `indicatorOfMaskBool`)**:
   round-trip conversion between CleanRL `{0, 1}` indicators (`0` = forbidden, `1` = permitted)
   and Attention Model Boolean masks (`true` = forbidden, `false` = permitted) via `1 - m j ≠ 0`.
2. **Euclidean TSP environment (`TSPState`, `tspStep`, `tspTourLength`, `tspOptLength`)**:
   rollout over `EuclideanSpace ℝ (Fin 2)` via `Dynamics.stateRollout`, visited-prefix and mask
   invariants, exact step-cost / step-reward decomposition, triangle-inequality lower bounds,
   cyclic-rotation and node-relabeling symmetries, and attainment of `tspOptLength` from every
   fixed starting city (Multi-Greedy / POMO decoding).
3. **Euclidean CVRP environment (`CVRPInstance`, `CVRPState`, `cvrpStep`, `cvrpPotential`)**:
   `stateWrapper` remaining-capacity identity `0 - (-load) = load`, capacity/demand feasibility
   preservation, deadlock-freedom on admissible instances, and strict decrease of the Lyapunov
   potential `2 * card {i | 0 < remDemand i} + [currentNode ≠ 0]` bounding episodes by `2 * n`.
4. **`GymEnv` to `RequiredEnv` stateful adapter and `M × N` bi-level vectorization
   (`CachedEnvState`, `biLevelStep`, `flatVectorStep`, `biLevelStaticSavingFraction`)**:
   agreement of cached `(obs, done)` readouts with `Dynamics.stateRollout`, commutativity of
   `M × N` chunked rollouts with flattened `Fin (M * N)` rollouts via `finProdFinEquiv`, and
   static-feature sharing savings `1 - 1 / N` across `TrajEnv_m` (`49 / 50` at `M = 1024, N = 50`).
5. **Planar Euclidean benchmark witnesses (`benchmarkTSP4`, `benchmarkCVRP3`)**: exact optimal vs
   crossing-diagonal tour lengths (`14` vs `16`, gap `1 / 7`) on a `3 × 4` rectangle and a
   forced-refill multi-trip rollout on a 3-customer CVRP instance.

## Main declarations

- `Papers.arxiv_2303_13117.maskBoolOfIndicator`, `Papers.arxiv_2303_13117.indicatorOfMaskBool`,
  `Papers.arxiv_2303_13117.maskBoolOfIndicator_indicatorOfMaskBool`,
  `Papers.arxiv_2303_13117.indicatorOfMaskBool_maskBoolOfIndicator`,
  `Papers.arxiv_2303_13117.actionMaskEquiv`.
- `Papers.arxiv_2303_13117.TSPState`, `Papers.arxiv_2303_13117.tspInitState`,
  `Papers.arxiv_2303_13117.tspMask`,
  `Papers.arxiv_2303_13117.tspAllFinished`, `Papers.arxiv_2303_13117.tspStepCost`,
  `Papers.arxiv_2303_13117.tspNextState`,
  `Papers.arxiv_2303_13117.tspStep`, `Papers.arxiv_2303_13117.tspRolloutState`,
  `Papers.arxiv_2303_13117.tspCycleRot`,
  `Papers.arxiv_2303_13117.tspTourLength`,
  `Papers.arxiv_2303_13117.sum_tspStepCost_eq_tspTourLength`,
  `Papers.arxiv_2303_13117.sum_tspStep_snd_eq_neg_tspTourLength`,
  `Papers.arxiv_2303_13117.two_mul_dist_le_tspTourLength`,
  `Papers.arxiv_2303_13117.tspOptLength`,
  `Papers.arxiv_2303_13117.tspOptLength_comp`,
  `Papers.arxiv_2303_13117.exists_tspTour_start_eq_tspOptLength`,
  `Papers.arxiv_2303_13117.inf'_tspStartTours_eq_tspOptLength`.
- `Papers.arxiv_2303_13117.CVRPInstance`, `Papers.arxiv_2303_13117.CVRPInstance.IsAdmissible`,
  `Papers.arxiv_2303_13117.cvrpWrapperVehicleCapacity`,
  `Papers.arxiv_2303_13117.cvrpWrapperUsedCapacity`,
  `Papers.arxiv_2303_13117.cvrpWrapperRemainingCapacity_eq`,
  `Papers.arxiv_2303_13117.CVRPState`,
  `Papers.arxiv_2303_13117.cvrpInitState`, `Papers.arxiv_2303_13117.cvrpNodeCoord`,
  `Papers.arxiv_2303_13117.cvrpAllFinished`,
  `Papers.arxiv_2303_13117.cvrpMask`, `Papers.arxiv_2303_13117.cvrpNextState`,
  `Papers.arxiv_2303_13117.cvrpStepCost`,
  `Papers.arxiv_2303_13117.cvrpStep`, `Papers.arxiv_2303_13117.cvrpRolloutState`,
  `Papers.arxiv_2303_13117.cvrpPotential`,
  `Papers.arxiv_2303_13117.exists_unmasked_of_cvrpAllFinished_eq_false`,
  `Papers.arxiv_2303_13117.cvrpPotential_cvrpNextState_lt`,
  `Papers.arxiv_2303_13117.cvrpAllFinished_cvrpRolloutState`.
- `Papers.arxiv_2303_13117.CachedEnvState`, `Papers.arxiv_2303_13117.cachedEnvReset`,
  `Papers.arxiv_2303_13117.cachedEnvStep`,
  `Papers.arxiv_2303_13117.cachedEnvRollout`, `Papers.arxiv_2303_13117.cachedEnvRollout_eq`,
  `Papers.arxiv_2303_13117.biLevelStep`, `Papers.arxiv_2303_13117.flatVectorStep`,
  `Papers.arxiv_2303_13117.flattenBiLevel`,
  `Papers.arxiv_2303_13117.unflattenBiLevel`, `Papers.arxiv_2303_13117.biLevelEquiv`,
  `Papers.arxiv_2303_13117.flattenBiLevel_biLevelRollout`,
  `Papers.arxiv_2303_13117.biLevelStaticSavingFraction`,
  `Papers.arxiv_2303_13117.biLevelStaticSavingFraction_eq`,
  `Papers.arxiv_2303_13117.biLevelStaticSavingFraction_rlor50`.
- `Papers.arxiv_2303_13117.benchmarkTSP4`,
  `Papers.arxiv_2303_13117.tspTourLength_benchmarkTSP4_refl`,
  `Papers.arxiv_2303_13117.tspTourLength_benchmarkTSP4_swap23`,
  `Papers.arxiv_2303_13117.tspOptLength_benchmarkTSP4`,
  `Papers.arxiv_2303_13117.optimalityGap_benchmarkTSP4_swap23`,
  `Papers.arxiv_2303_13117.benchmarkCVRP3`,
  `Papers.arxiv_2303_13117.isAdmissible_benchmarkCVRP3`,
  `Papers.arxiv_2303_13117.cvrpMask_benchmarkCVRP3_step2_iff`,
  `Papers.arxiv_2303_13117.cvrpAllFinished_benchmarkCVRP3_four`,
  `Papers.arxiv_2303_13117.sum_cvrpStepCost_benchmarkCVRP3`.

## Source correspondence

In `main.tex` (`arXiv:2303.13117v1`):
- Section 1, Section 6, and Section 8:
  `tspOptLength_comp`, `exists_tspTour_start_eq_tspOptLength`,
  `inf'_tspStartTours_eq_tspOptLength`, `optimalityGap_benchmarkTSP4_swap23`.
- Section 3 and Section 5.2: `maskBoolOfIndicator`,
  `indicatorOfMaskBool`, `TSPState`, `tspStep`, `tspTourLength`, `CVRPInstance`,
  `cvrpWrapperRemainingCapacity_eq`, `CVRPState`, `cvrpMask`, `cvrpStep`, `cvrpPotential`.
- Section 5.1: `CachedEnvState`, `cachedEnvRollout`, `cachedEnvRollout_eq`.
- Section 7.5 and Appendix C:
  `biLevelStep`, `flatVectorStep`, `biLevelEquiv`, `flattenBiLevel_biLevelRollout`,
  `biLevelStaticSavingFraction`, `biLevelStaticSavingFraction_rlor50`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13117

open PaperLib

/-! ### 1. Action-mask polarity involution (`Section 5.2`) -/

section ActionMask

variable {n : ℕ}

/-- Convert a CleanRL real action-mask indicator `m : Fin n → ℝ` (`0` = forbidden, `1` = permitted)
to the Attention Model Boolean mask (`true` = forbidden, `false` = permitted) via `1 - m j ≠ 0`. -/
noncomputable def maskBoolOfIndicator (m : Fin n → ℝ) : Fin n → Bool := by
  classical exact fun j ↦ decide (1 - m j ≠ 0)

theorem maskBoolOfIndicator_def (m : Fin n → ℝ) :
    maskBoolOfIndicator m = (by classical exact fun j ↦ decide (1 - m j ≠ 0)) := rfl

@[simp, grind =] theorem maskBoolOfIndicator_apply_eq_false_iff (m : Fin n → ℝ) (j : Fin n) :
    maskBoolOfIndicator m j = false ↔ m j = 1 := by
  classical rw [maskBoolOfIndicator_def]
  simp only [ne_eq, decide_eq_false_iff_not, not_not, sub_eq_zero]; exact eq_comm

@[simp, grind =] theorem maskBoolOfIndicator_apply_eq_true_iff (m : Fin n → ℝ) (j : Fin n) :
    maskBoolOfIndicator m j = true ↔ m j ≠ 1 := by
  classical rw [maskBoolOfIndicator_def]
  simp only [ne_eq, decide_eq_true_eq, sub_eq_zero]; exact ne_comm

/-- Convert an Attention Model Boolean mask `b : Fin n → Bool` (`true` = forbidden,
`false` = permitted) into CleanRL's `{0, 1}` indicator mask (`0` = forbidden, `1` = permitted). -/
def indicatorOfMaskBool (b : Fin n → Bool) : Fin n → ℝ := fun j ↦ if b j then 0 else 1

theorem indicatorOfMaskBool_def (b : Fin n → Bool) :
    indicatorOfMaskBool b = fun j ↦ if b j then 0 else 1 := rfl
@[simp, grind =] theorem indicatorOfMaskBool_apply (b : Fin n → Bool) (j : Fin n) :
    indicatorOfMaskBool b j = if b j then 0 else 1 := rfl

/-- Every coordinate of `indicatorOfMaskBool b` lies in `{0, 1}` and hence in `[0, 1]`. -/
theorem indicatorOfMaskBool_eq_zero_or_one (b : Fin n → Bool) (j : Fin n) :
    indicatorOfMaskBool b j = 0 ∨ indicatorOfMaskBool b j = 1 := by
  rw [indicatorOfMaskBool_apply]; cases b j <;> simp

theorem indicatorOfMaskBool_nonneg (b : Fin n → Bool) (j : Fin n) :
    0 ≤ indicatorOfMaskBool b j := by rw [indicatorOfMaskBool_apply]; cases b j <;> norm_num

theorem indicatorOfMaskBool_le_one (b : Fin n → Bool) (j : Fin n) :
    indicatorOfMaskBool b j ≤ 1 := by rw [indicatorOfMaskBool_apply]; cases b j <;> norm_num

theorem indicatorOfMaskBool_apply_eq_one_iff (b : Fin n → Bool) (j : Fin n) :
    indicatorOfMaskBool b j = 1 ↔ b j = false := by
  rw [indicatorOfMaskBool_apply]; cases b j <;> simp

theorem indicatorOfMaskBool_apply_eq_zero_iff (b : Fin n → Bool) (j : Fin n) :
    indicatorOfMaskBool b j = 0 ↔ b j = true := by
  rw [indicatorOfMaskBool_apply]; cases b j <;> simp

/-- Left-inverse round-trip: `maskBoolOfIndicator (indicatorOfMaskBool b) = b`. -/
@[simp, grind =] theorem maskBoolOfIndicator_indicatorOfMaskBool (b : Fin n → Bool) :
    maskBoolOfIndicator (indicatorOfMaskBool b) = b := by funext j; cases h : b j <;> simp [h]

/-- Right-inverse round-trip on `{0, 1}`-valued CleanRL indicator masks. -/
theorem indicatorOfMaskBool_maskBoolOfIndicator {m : Fin n → ℝ}
    (hm : ∀ j : Fin n, m j = 0 ∨ m j = 1) :
    indicatorOfMaskBool (maskBoolOfIndicator m) = m := by
  funext j; rcases hm j with h0 | h1
  · have htrue : maskBoolOfIndicator m j = true := by
      rw [maskBoolOfIndicator_apply_eq_true_iff, h0]; exact zero_ne_one
    simp [htrue, h0]
  · simp [(maskBoolOfIndicator_apply_eq_false_iff m j).mpr h1, h1]

/-- Bundled equivalence between `{0, 1}`-valued CleanRL masks and Attention Model Boolean masks. -/
noncomputable def actionMaskEquiv (n : ℕ) :
    {m : Fin n → ℝ // ∀ j : Fin n, m j = 0 ∨ m j = 1} ≃ (Fin n → Bool) where
  toFun m := maskBoolOfIndicator m.1
  invFun b := ⟨indicatorOfMaskBool b, indicatorOfMaskBool_eq_zero_or_one b⟩
  left_inv m := Subtype.ext (indicatorOfMaskBool_maskBoolOfIndicator m.2)
  right_inv := maskBoolOfIndicator_indicatorOfMaskBool

@[simp, grind =] theorem actionMaskEquiv_apply
    (m : {m : Fin n → ℝ // ∀ j : Fin n, m j = 0 ∨ m j = 1}) :
    actionMaskEquiv n m = maskBoolOfIndicator m.1 := rfl
@[simp, grind =] theorem actionMaskEquiv_symm_apply (b : Fin n → Bool) :
    ((actionMaskEquiv n).symm b).1 = indicatorOfMaskBool b := rfl

end ActionMask

/-! ### 2. Euclidean Traveling Salesman Problem constructive RL environment (`Section 5.2`) -/

section TSPEnv

/-- Constructive RL environment state for `n`-city Euclidean TSP (`next_obs` / `stateWrapper` in
Section 5.2): visited city set, first city, most recently visited city, and initial-step flag. -/
@[ext]
structure TSPState (n : ℕ) where
  /-- Subset of cities visited so far in the episode. -/
  visited : Finset (Fin n)
  /-- Index of the first city visited (`first_node_idx` / `first_a`). -/
  firstNode : Fin n
  /-- Index of the most recently visited city (`last_node_idx` / `get_current_node()`). -/
  lastNode : Fin n
  /-- Whether no city has been visited yet (`is_initial_action`). -/
  isInitial : Bool
  deriving DecidableEq

/-- Initial TSP state (`visited = ∅`, `firstNode = 0`, `lastNode = 0`, `isInitial = true`). -/
@[simps] def tspInitState (n : ℕ) [NeZero n] : TSPState n := ⟨∅, 0, 0, true⟩
theorem tspInitState_def (n : ℕ) [NeZero n] : tspInitState n = ⟨∅, 0, 0, true⟩ := rfl

section TSPTransitions

variable {n : ℕ}

/-- Attention Model Boolean mask for TSP (`true` = visited / forbidden, `false` = unvisited). -/
def tspMask (st : TSPState n) : Fin n → Bool := fun j ↦ decide (j ∈ st.visited)
theorem tspMask_def (st : TSPState n) : tspMask st = fun j ↦ decide (j ∈ st.visited) := rfl
@[simp, grind =] theorem tspMask_apply (st : TSPState n) (j : Fin n) :
    tspMask st j = decide (j ∈ st.visited) := rfl
theorem tspMask_eq_true_iff (st : TSPState n) (j : Fin n) :
    tspMask st j = true ↔ j ∈ st.visited := by simp
theorem tspMask_eq_false_iff (st : TSPState n) (j : Fin n) :
    tspMask st j = false ↔ j ∉ st.visited := by simp

/-- Episode completion check for TSP (`true` iff `st.visited = Finset.univ`). -/
def tspAllFinished (st : TSPState n) : Bool := decide (st.visited = Finset.univ)
theorem tspAllFinished_def (st : TSPState n) :
    tspAllFinished st = decide (st.visited = Finset.univ) := rfl
@[simp, grind =] theorem tspAllFinished_eq_true_iff (st : TSPState n) :
    tspAllFinished st = true ↔ st.visited = Finset.univ := by simp [tspAllFinished_def]
@[simp, grind =] theorem tspAllFinished_eq_false_iff (st : TSPState n) :
    tspAllFinished st = false ↔ st.visited ≠ Finset.univ := by simp [tspAllFinished_def]

/-- Incremental Euclidean edge cost when selecting city `a` from state `st`: `0` on the initial
step, and otherwise `dist (loc st.lastNode) (loc a)` plus the closing edge `dist (loc a)
(loc st.firstNode)` upon completing `insert a st.visited = Finset.univ`. -/
noncomputable def tspStepCost (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (st : TSPState n) (a : Fin n) : ℝ :=
  if st.isInitial then 0 else dist (loc st.lastNode) (loc a) +
    if insert a st.visited = Finset.univ then dist (loc a) (loc st.firstNode) else 0

theorem tspStepCost_def (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (st : TSPState n) (a : Fin n) :
    tspStepCost loc st a = if st.isInitial then 0 else dist (loc st.lastNode) (loc a) +
      if insert a st.visited = Finset.univ then dist (loc a) (loc st.firstNode) else 0 := rfl

@[simp, grind =] theorem tspStepCost_of_isInitial (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    {st : TSPState n} (h : st.isInitial = true) (a : Fin n) : tspStepCost loc st a = 0 := by
  simp [tspStepCost_def, h]

@[simp, grind =] theorem tspStepCost_of_isInitial_eq_false
    (loc : Fin n → EuclideanSpace ℝ (Fin 2)) {st : TSPState n} (h : st.isInitial = false)
    (a : Fin n) : tspStepCost loc st a = dist (loc st.lastNode) (loc a) +
      if insert a st.visited = Finset.univ then dist (loc a) (loc st.firstNode) else 0 := by
  simp [tspStepCost_def, h]

/-- Nonnegativity of `tspStepCost`. -/
theorem tspStepCost_nonneg (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (st : TSPState n)
    (a : Fin n) : 0 ≤ tspStepCost loc st a := by
  rw [tspStepCost_def]; split_ifs
  · exact le_rfl
  · exact add_nonneg dist_nonneg dist_nonneg
  · simp

/-- TSP state transition when visiting city `a`. -/
@[simps] def tspNextState (st : TSPState n) (a : Fin n) : TSPState n :=
  ⟨insert a st.visited, if st.isInitial then a else st.firstNode, a, false⟩
theorem tspNextState_def (st : TSPState n) (a : Fin n) :
    tspNextState st a = ⟨insert a st.visited, if st.isInitial then a else st.firstNode, a, false⟩ :=
  rfl

/-- One-step TSP environment transition `(tspNextState st a, -tspStepCost loc st a)`. -/
@[simps] noncomputable def tspStep (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (st : TSPState n)
    (a : Fin n) : TSPState n × ℝ := (tspNextState st a, -tspStepCost loc st a)
theorem tspStep_def (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (st : TSPState n) (a : Fin n) :
    tspStep loc st a = (tspNextState st a, -tspStepCost loc st a) := rfl

end TSPTransitions

/-- Multi-step TSP rollout state trajectory from `tspInitState n` via `Dynamics.stateRollout`. -/
def tspRolloutState (n : ℕ) [NeZero n] (u : ℕ → Fin n) : ℕ → TSPState n :=
  Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) (tspInitState n) u

theorem tspRolloutState_def (n : ℕ) [NeZero n] (u : ℕ → Fin n) :
    tspRolloutState n u =
      Dynamics.stateRollout (fun _ st a ↦ tspNextState st a) (tspInitState n) u := rfl
@[simp, grind =] theorem tspRolloutState_zero (n : ℕ) [NeZero n] (u : ℕ → Fin n) :
    tspRolloutState n u 0 = tspInitState n := Dynamics.stateRollout_zero _ _ _
@[simp, grind =] theorem tspRolloutState_succ (n : ℕ) [NeZero n] (u : ℕ → Fin n) (k : ℕ) :
    tspRolloutState n u (k + 1) = tspNextState (tspRolloutState n u k) (u k) :=
  Dynamics.stateRollout_succ _ _ _ _
@[simp, grind =] theorem tspRolloutState_isInitial (n : ℕ) [NeZero n] (u : ℕ → Fin n) (k : ℕ) :
    (tspRolloutState n u k).isInitial = decide (k = 0) := by cases k <;> simp
theorem tspRolloutState_lastNode_succ (n : ℕ) [NeZero n] (u : ℕ → Fin n) (k : ℕ) :
    (tspRolloutState n u (k + 1)).lastNode = u k := by simp

/-- Along any TSP rollout, `firstNode` equals `u 0` at every step `k ≥ 1`. -/
theorem tspRolloutState_firstNode_of_pos (n : ℕ) [NeZero n] (u : ℕ → Fin n)
    {k : ℕ} (hk : 0 < k) : (tspRolloutState n u k).firstNode = u 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [tspRolloutState_succ, tspNextState_firstNode, tspRolloutState_isInitial]
      exact ih (Nat.succ_pos m)

/-- Monotonicity of `visited` along any TSP rollout. -/
theorem tspRolloutState_visited_mono (n : ℕ) [NeZero n] (u : ℕ → Fin n) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) : (tspRolloutState n u k₁).visited ⊆ (tspRolloutState n u k₂).visited := by
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact ih.trans (by simp [Finset.subset_insert])

private def tspPrefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).map π.toEmbedding

private lemma mem_tspPrefixSet_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) :
    j ∈ tspPrefixSet π k ↔ (π.symm j).val < k := by
  simp only [tspPrefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, hij⟩ ↦ by simpa [← hij] using hi,
    fun hj ↦ ⟨π.symm j, hj, π.apply_symm_apply j⟩⟩

private lemma tspPrefixSet_succ_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    tspPrefixSet π (k + 1) = insert (π ⟨k, hk⟩) (tspPrefixSet π k) := by
  ext j; simp only [mem_tspPrefixSet_iff, Finset.mem_insert]
  refine ⟨fun hj ↦ ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl ((π.eq_symm_apply.mp (Fin.ext heq).symm).symm)
  · rintro (rfl | hj); exacts [by simp, Nat.lt_succ_of_lt hj]

private lemma card_tspPrefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (tspPrefixSet π k).card = k := by
  induction k with
  | zero =>
    have h0 : tspPrefixSet π 0 = ∅ := by ext j; simp [mem_tspPrefixSet_iff]
    simp [h0]
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le hk
    rw [tspPrefixSet_succ_of_lt π hm, Finset.card_insert_of_notMem, ih hm.le]
    simp [mem_tspPrefixSet_iff]

/-- Cyclic unit-shift permutation `t ↦ (t + 1) mod n` on `Fin n`. -/
def tspCycleRot (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun t := ⟨(t.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  invFun t := ⟨(t.val + (n - 1)) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  left_inv t := by
    have hn : 0 < n := NeZero.pos n
    ext; dsimp only; rw [Nat.mod_add_mod, show t.val + 1 + (n - 1) = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  right_inv t := by
    have hn : 0 < n := NeZero.pos n
    ext; dsimp only; rw [Nat.mod_add_mod, show t.val + (n - 1) + 1 = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

theorem tspCycleRot_def (n : ℕ) [NeZero n] (t : Fin n) :
    tspCycleRot n t = ⟨(t.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl
@[simp, grind =] theorem tspCycleRot_apply (n : ℕ) [NeZero n] (t : Fin n) :
    tspCycleRot n t = ⟨(t.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl

private lemma tspCycleRot_pow_apply (n : ℕ) [NeZero n] (m : ℕ) (t : Fin n) :
    ((tspCycleRot n) ^ m) t = ⟨(t.val + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction m generalizing t with
  | zero => ext; simp [Nat.mod_eq_of_lt t.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, tspCycleRot_apply, ih]
    ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]

section TSPTours

variable {n : ℕ} [NeZero n]

/-- Exact visited city set at step `k ≤ n` when `u` follows `π : Equiv.Perm (Fin n)`. -/
theorem tspRolloutState_visited_eq_of_perm {u : ℕ → Fin n} {π : Equiv.Perm (Fin n)}
    (hu : ∀ t : Fin n, u t.val = π t) {k : ℕ} (hk : k ≤ n) :
    (tspRolloutState n u k).visited =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).map π.toEmbedding := by
  change (tspRolloutState n u k).visited = tspPrefixSet π k
  induction k with
  | zero => ext j; simp [mem_tspPrefixSet_iff]
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le hk
    rw [tspRolloutState_succ, tspNextState_visited, ih hm.le, hu ⟨m, hm⟩,
      tspPrefixSet_succ_of_lt π hm]

/-- Along a permutation tour `π`, `visited` at step `k ≤ n` has exact cardinality `k`. -/
theorem card_tspRolloutState_visited_of_perm {u : ℕ → Fin n} {π : Equiv.Perm (Fin n)}
    (hu : ∀ t : Fin n, u t.val = π t) {k : ℕ} (hk : k ≤ n) :
    (tspRolloutState n u k).visited.card = k := by
  rw [tspRolloutState_visited_eq_of_perm hu hk]; exact card_tspPrefixSet π hk

/-- Along a permutation tour `π`, at step `k ≤ n` `tspMask` forbids (`true`) iff
`(π.symm j).val < k`. -/
theorem tspMask_tspRolloutState_eq_true_iff_of_perm {u : ℕ → Fin n} {π : Equiv.Perm (Fin n)}
    (hu : ∀ t : Fin n, u t.val = π t) {k : ℕ} (hk : k ≤ n) (j : Fin n) :
    tspMask (tspRolloutState n u k) j = true ↔ (π.symm j).val < k := by
  rw [tspMask_eq_true_iff, tspRolloutState_visited_eq_of_perm hu hk]
  exact mem_tspPrefixSet_iff π k j

/-- Along a permutation tour `π`, `π k` is unmasked at step `k.val` for every `k : Fin n`. -/
theorem tspMask_tspRolloutState_perm_eq_false {u : ℕ → Fin n} {π : Equiv.Perm (Fin n)}
    (hu : ∀ t : Fin n, u t.val = π t) (k : Fin n) :
    tspMask (tspRolloutState n u k.val) (π k) = false := by
  rw [Bool.eq_false_iff, ne_eq, tspMask_tspRolloutState_eq_true_iff_of_perm hu k.isLt.le]; simp

/-- Along a permutation tour `π`, `tspAllFinished` holds at step `k` iff `n ≤ k`. -/
theorem tspAllFinished_tspRolloutState_iff_of_perm {u : ℕ → Fin n} {π : Equiv.Perm (Fin n)}
    (hu : ∀ t : Fin n, u t.val = π t) (k : ℕ) :
    tspAllFinished (tspRolloutState n u k) = true ↔ n ≤ k := by
  rw [tspAllFinished_eq_true_iff]
  refine ⟨fun huniv ↦ ?_, fun hnk ↦ ?_⟩
  · by_contra hlt
    have hcard := card_tspRolloutState_visited_of_perm hu (Nat.lt_of_not_ge hlt).le
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
  · have hn : (tspRolloutState n u n).visited = Finset.univ :=
      Finset.eq_univ_of_card _ ((card_tspRolloutState_visited_of_perm hu le_rfl).trans
        (Fintype.card_fin n).symm)
    exact Finset.eq_univ_of_forall fun x ↦
      tspRolloutState_visited_mono n u hnk (hn ▸ Finset.mem_univ x)

/-- Cyclic Hamiltonian tour length for city coordinates `loc : Fin n → EuclideanSpace ℝ (Fin 2)`
and permutation `π : Equiv.Perm (Fin n)`. -/
noncomputable def tspTourLength (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ t : Fin n, dist (loc (π t)) (loc (π ⟨(t.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩))

theorem tspTourLength_def (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin n)) :
    tspTourLength loc π =
      ∑ t : Fin n, dist (loc (π t)) (loc (π ⟨(t.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)) :=
  rfl

/-- Exact step-cost decomposition: for every `n ≥ 1` and `u` agreeing with `π : Equiv.Perm (Fin n)`,
the `n` incremental TSP step costs sum to `tspTourLength loc π`. -/
theorem sum_tspStepCost_eq_tspTourLength (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin n)) {u : ℕ → Fin n} (hu : ∀ t : Fin n, u t.val = π t) :
    ∑ k : Fin n, tspStepCost loc (tspRolloutState n u k.val) (π k) = tspTourLength loc π := by
  have hn : 0 < n := NeZero.pos n
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
  · subst h1; simp [tspTourLength_def]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hstep : ∀ k : Fin (m + 2),
        tspStepCost loc (tspRolloutState (m + 2) u k.val) (π k) =
          (if hk : 0 < k.val then dist (loc (π ⟨k.val - 1, by omega⟩)) (loc (π k)) else 0) +
          (if k.val + 1 = m + 2 then dist (loc (π k)) (loc (π 0)) else 0) := fun k ↦ by
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · have hk_eq : k = 0 := Fin.ext hk0
        subst hk_eq; simp
      · obtain ⟨r, hr⟩ : ∃ r, k.val = r + 1 := ⟨k.val - 1, by omega⟩
        have hinit : (tspRolloutState (m + 2) u k.val).isInitial = false := by simp [hr]
        have hlast : (tspRolloutState (m + 2) u k.val).lastNode = π ⟨r, by omega⟩ := by
          rw [hr, tspRolloutState_lastNode_succ, hu ⟨r, by omega⟩]
        have hfirst : (tspRolloutState (m + 2) u k.val).firstNode = π 0 :=
          (tspRolloutState_firstNode_of_pos (m + 2) u hkpos).trans (hu 0)
        have huniv : (insert (π k) (tspRolloutState (m + 2) u k.val).visited = Finset.univ) ↔
            k.val + 1 = m + 2 := by
          have hvis : insert (π k) (tspRolloutState (m + 2) u k.val).visited =
              tspPrefixSet π (k.val + 1) := by
            rw [tspRolloutState_visited_eq_of_perm hu k.isLt.le]
            exact (tspPrefixSet_succ_of_lt π k.isLt).symm
          rw [hvis]; refine ⟨fun heq ↦ ?_, fun hlen ↦ Finset.eq_univ_of_card _ ?_⟩
          · have hcard := card_tspPrefixSet π (Nat.succ_le_of_lt k.isLt)
            rw [heq, Finset.card_univ, Fintype.card_fin] at hcard; omega
          · rw [card_tspPrefixSet π (Nat.succ_le_of_lt k.isLt), Fintype.card_fin]; omega
        rw [tspStepCost_of_isInitial_eq_false loc hinit, hlast, hfirst]
        simp only [hkpos, ↓reduceDIte, huniv]
        rw [show (⟨k.val - 1, by omega⟩ : Fin (m + 2)) = ⟨r, by omega⟩ from
          Fin.ext (by dsimp only; omega)]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsum1 : (∑ k : Fin (m + 2),
        if hk : 0 < k.val then dist (loc (π ⟨k.val - 1, by omega⟩)) (loc (π k)) else 0) =
        ∑ i : Fin (m + 1), dist (loc (π i.castSucc)) (loc (π i.succ)) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
        Fin.val_succ, Nat.succ_pos', Nat.add_sub_cancel]; rfl
    have hsum2 : (∑ k : Fin (m + 2), if k.val + 1 = m + 2 then dist (loc (π k)) (loc (π 0))
        else 0) = dist (loc (π (Fin.last (m + 1)))) (loc (π 0)) := by
      have hcond : ∀ k : Fin (m + 2), (k.val + 1 = m + 2) ↔ k = Fin.last (m + 1) := fun k ↦ by
        rw [Fin.ext_iff, Fin.val_last]; omega
      simp_rw [hcond]; simp
    have htour : tspTourLength loc π =
        (∑ i : Fin (m + 1), dist (loc (π i.castSucc)) (loc (π i.succ))) +
          dist (loc (π (Fin.last (m + 1)))) (loc (π 0)) := by
      rw [tspTourLength_def, Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfin : (⟨(i.castSucc.val + 1) % (m + 2), hn.trans_le le_rfl |> Nat.mod_lt _⟩ :
            Fin (m + 2)) = i.succ := Fin.ext (by
          dsimp only; rw [Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)])
        rw [hfin]
      · have hfin : (⟨((Fin.last (m + 1)).val + 1) % (m + 2),
            hn.trans_le le_rfl |> Nat.mod_lt _⟩ : Fin (m + 2)) = 0 := Fin.ext (by
          dsimp only; rw [Fin.val_last, Nat.mod_self, Fin.val_zero])
        rw [hfin]
    rw [hsum1, hsum2, htour]

/-- Step-reward decomposition: along a permutation rollout `π`, the `n` environment step rewards
`(tspStep ...).2` sum to `-tspTourLength loc π`. -/
theorem sum_tspStep_snd_eq_neg_tspTourLength (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin n)) {u : ℕ → Fin n} (hu : ∀ t : Fin n, u t.val = π t) :
    ∑ k : Fin n, (tspStep loc (tspRolloutState n u k.val) (π k)).2 = -tspTourLength loc π := by
  simp_rw [tspStep_snd, Finset.sum_neg_distrib, sum_tspStepCost_eq_tspTourLength loc π hu]

/-- Nonnegativity of `tspTourLength`. -/
theorem tspTourLength_nonneg (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin n)) :
    0 ≤ tspTourLength loc π := Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Cyclic rotation invariance of `tspTourLength` under `tspCycleRot n`. -/
theorem tspTourLength_cycleRot_trans (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin n)) :
    tspTourLength loc ((tspCycleRot n).trans π) = tspTourLength loc π := by
  simp only [tspTourLength_def, ← tspCycleRot_apply, Equiv.trans_apply]
  exact Equiv.sum_comp (tspCycleRot n) (fun s ↦ dist (loc (π s)) (loc (π (tspCycleRot n s))))

/-- Iterated cyclic rotation invariance along `(tspCycleRot n) ^ m`. -/
theorem tspTourLength_cycleRot_pow_trans (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin n)) (m : ℕ) :
    tspTourLength loc (((tspCycleRot n) ^ m).trans π) = tspTourLength loc π := by
  induction m generalizing π with
  | zero => rw [show ((tspCycleRot n ^ 0).trans π) = π by ext; rfl]
  | succ m ih =>
    rw [show ((tspCycleRot n) ^ (m + 1)).trans π =
        (tspCycleRot n).trans (((tspCycleRot n) ^ m).trans π) by ext t; simp [pow_succ],
      tspTourLength_cycleRot_trans, ih]

/-- Node-relabeling equivariance: `tspTourLength (loc ∘ σ) π = tspTourLength loc (π.trans σ)`. -/
theorem tspTourLength_comp (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (σ π : Equiv.Perm (Fin n)) :
    tspTourLength (loc ∘ σ) π = tspTourLength loc (π.trans σ) := rfl

private lemma dist_le_sum_range_dist {α : Type*} [PseudoMetricSpace α] (g : ℕ → α) :
    ∀ k : ℕ, dist (g 0) (g k) ≤ ∑ r ∈ Finset.range k, dist (g r) (g (r + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    exact (dist_triangle (g 0) (g k) (g (k + 1))).trans
      (add_le_add (dist_le_sum_range_dist g k) le_rfl)

/-- Metric triangle-inequality lower bound: `2 * dist (loc i) (loc j) ≤ tspTourLength loc π` for
any cities `i, j : Fin n`. -/
theorem two_mul_dist_le_tspTourLength (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    2 * dist (loc i) (loc j) ≤ tspTourLength loc π := by
  have hn : 0 < n := NeZero.pos n
  let a := π.symm i
  let π' : Equiv.Perm (Fin n) := ((tspCycleRot n) ^ a.val).trans π
  have hlen : tspTourLength loc π' = tspTourLength loc π :=
    tspTourLength_cycleRot_pow_trans loc π a.val
  have hπ'0 : π' 0 = i := by
    simp only [π', Equiv.trans_apply, tspCycleRot_pow_apply]
    rw [show (⟨((0 : Fin n).val + a.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = a by
      ext; simp [Nat.mod_eq_of_lt a.isLt]]
    exact π.apply_symm_apply i
  let b := π'.symm j
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ loc (π' ⟨r % n, Nat.mod_lt _ hn⟩)
  have hg0 : g 0 = loc i := by
    dsimp only [g]; rw [show (⟨0 % n, Nat.mod_lt _ hn⟩ : Fin n) = 0 by ext; simp, hπ'0]
  have hgb : g b.val = loc j := by
    dsimp only [g]
    rw [show (⟨b.val % n, Nat.mod_lt _ hn⟩ : Fin n) = b from Fin.ext (Nat.mod_eq_of_lt b.isLt)]
    exact congrArg loc (π'.apply_symm_apply j)
  have hgn : g n = loc i := by
    dsimp only [g]; rw [show (⟨n % n, Nat.mod_lt _ hn⟩ : Fin n) = 0 by ext; simp, hπ'0]
  have hsum_eq : tspTourLength loc π' = ∑ r ∈ Finset.range n, dist (g r) (g (r + 1)) := by
    rw [tspTourLength_def]
    have hcongr : (∑ t : Fin n,
        dist (loc (π' t)) (loc (π' ⟨(t.val + 1) % n, Nat.mod_lt _ hn⟩))) =
        ∑ t : Fin n, dist (g t.val) (g (t.val + 1)) := Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [g]
      rw [show (⟨t.val % n, Nat.mod_lt _ hn⟩ : Fin n) = t from Fin.ext (Nat.mod_eq_of_lt t.isLt)]
    rw [hcongr]; exact Fin.sum_univ_eq_sum_range (fun r ↦ dist (g r) (g (r + 1))) n
  have hsplit : n = b.val + (n - b.val) := (Nat.add_sub_of_le b.isLt.le).symm
  have h1 : dist (loc i) (loc j) ≤ ∑ r ∈ Finset.range b.val, dist (g r) (g (r + 1)) := by
    rw [← hg0, ← hgb]; exact dist_le_sum_range_dist g b.val
  have h2 : dist (loc j) (loc i) ≤
      ∑ r ∈ Finset.range (n - b.val), dist (g (b.val + r)) (g (b.val + r + 1)) := by
    have h2' := dist_le_sum_range_dist (fun r ↦ g (b.val + r)) (n - b.val)
    simpa only [Nat.add_zero, ← hsplit, hgn, hgb, ← Nat.add_assoc] using h2'
  have hrange_split : ∑ r ∈ Finset.range n, dist (g r) (g (r + 1)) =
      (∑ r ∈ Finset.range b.val, dist (g r) (g (r + 1))) +
        ∑ r ∈ Finset.range (n - b.val), dist (g (b.val + r)) (g (b.val + r + 1)) := by
    conv_lhs => rw [hsplit]
    exact Finset.sum_range_add (fun r ↦ dist (g r) (g (r + 1))) b.val (n - b.val)
  rw [← hlen, hsum_eq, hrange_split]; linarith [dist_comm (loc i) (loc j)]

/-- Minimum Hamiltonian tour length over `Equiv.Perm (Fin n)`. -/
noncomputable def tspOptLength (loc : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (tspTourLength loc)

theorem tspOptLength_def (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    tspOptLength loc = Finset.univ.inf' Finset.univ_nonempty (tspTourLength loc) := rfl
theorem tspOptLength_le (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (π : Equiv.Perm (Fin n)) :
    tspOptLength loc ≤ tspTourLength loc π := Finset.inf'_le _ (Finset.mem_univ π)
theorem le_tspOptLength_iff (loc : Fin n → EuclideanSpace ℝ (Fin 2)) {c : ℝ} :
    c ≤ tspOptLength loc ↔ ∀ π : Equiv.Perm (Fin n), c ≤ tspTourLength loc π := by
  simp [tspOptLength_def]

/-- Attainment of `tspOptLength loc` by a global optimal permutation `π`. -/
theorem exists_tspTourLength_eq_tspOptLength (loc : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ π : Equiv.Perm (Fin n), tspTourLength loc π = tspOptLength loc := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (tspTourLength loc)
  exact ⟨π, hπ.symm⟩

/-- Nonnegativity of `tspOptLength loc`. -/
theorem tspOptLength_nonneg (loc : Fin n → EuclideanSpace ℝ (Fin 2)) : 0 ≤ tspOptLength loc :=
  (le_tspOptLength_iff loc).mpr (tspTourLength_nonneg loc)

/-- Triangle-inequality lower bound `2 * dist (loc i) (loc j) ≤ tspOptLength loc`. -/
theorem two_mul_dist_le_tspOptLength (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (i j : Fin n) :
    2 * dist (loc i) (loc j) ≤ tspOptLength loc :=
  (le_tspOptLength_iff loc).mpr fun π ↦ two_mul_dist_le_tspTourLength loc π i j

/-- Input-set permutation invariance of `tspOptLength` (Section 1). -/
@[simp, grind =] theorem tspOptLength_comp (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin n)) : tspOptLength (loc ∘ σ) = tspOptLength loc := by
  have hle : ∀ (loc' : Fin n → EuclideanSpace ℝ (Fin 2)) (τ : Equiv.Perm (Fin n)),
      tspOptLength (loc' ∘ τ) ≤ tspOptLength loc' := fun loc' τ ↦
    (le_tspOptLength_iff loc').mpr fun π ↦ by
      have hcancel : (π.trans τ.symm).trans τ = π := by ext x; simp
      calc tspOptLength (loc' ∘ τ)
          ≤ tspTourLength (loc' ∘ τ) (π.trans τ.symm) := tspOptLength_le _ _
        _ = tspTourLength loc' ((π.trans τ.symm).trans τ) := tspTourLength_comp _ _ _
        _ = tspTourLength loc' π := by rw [hcancel]
  refine le_antisymm (hle loc σ) ?_
  have hinv : (loc ∘ σ) ∘ σ.symm = loc := by ext x; simp
  simpa [hinv] using hle (loc ∘ σ) σ.symm

/-- Subset of Hamiltonian tours starting at city `v₀ : Fin n` (`π 0 = v₀`). -/
def tspStartTours (v₀ : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π 0 = v₀)

theorem tspStartTours_def (v₀ : Fin n) :
    tspStartTours v₀ = Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π 0 = v₀) := rfl
@[simp, grind =] theorem mem_tspStartTours_iff {v₀ : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ tspStartTours v₀ ↔ π 0 = v₀ := by simp [tspStartTours_def]
theorem tspStartTours_nonempty (v₀ : Fin n) : (tspStartTours v₀).Nonempty :=
  ⟨Equiv.swap 0 v₀, by simp⟩

/-- Every fixed starting city `v₀ : Fin n` attains `tspOptLength loc` (Sections 6 and 8). -/
theorem exists_tspTour_start_eq_tspOptLength (loc : Fin n → EuclideanSpace ℝ (Fin 2))
    (v₀ : Fin n) : ∃ π : Equiv.Perm (Fin n), π 0 = v₀ ∧ tspTourLength loc π = tspOptLength loc := by
  obtain ⟨π₀, hπ₀⟩ := exists_tspTourLength_eq_tspOptLength loc
  let m := (π₀.symm v₀).val
  refine ⟨((tspCycleRot n) ^ m).trans π₀, ?_, ?_⟩
  · simp only [Equiv.trans_apply, tspCycleRot_pow_apply]
    rw [show (⟨((0 : Fin n).val + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = π₀.symm v₀ by
      ext; simp [m, Nat.mod_eq_of_lt (π₀.symm v₀).isLt], π₀.apply_symm_apply]
  · rw [tspTourLength_cycleRot_pow_trans, hπ₀]

/-- Restricting minimization to `tspStartTours v₀` yields `tspOptLength loc`. -/
theorem inf'_tspStartTours_eq_tspOptLength (loc : Fin n → EuclideanSpace ℝ (Fin 2)) (v₀ : Fin n) :
    (tspStartTours v₀).inf' (tspStartTours_nonempty v₀) (tspTourLength loc) = tspOptLength loc := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hstart, hlen⟩ := exists_tspTour_start_eq_tspOptLength loc v₀
    exact (Finset.inf'_le (tspTourLength loc) (mem_tspStartTours_iff.mpr hstart)).trans hlen.le
  · rw [Finset.le_inf'_iff]; intro π _; exact tspOptLength_le loc π

end TSPTours

end TSPEnv

/-! ### 3. Euclidean Capacitated Vehicle Routing Problem environment (`Sections 3 & 5.2`) -/

section CVRPEnv

/-- Planar Euclidean CVRP instance on `n` customers with a single depot (Sections 3 and 5.2). -/
@[ext]
structure CVRPInstance (n : ℕ) where
  /-- Planar coordinates of the depot in `EuclideanSpace ℝ (Fin 2)`. -/
  depot : EuclideanSpace ℝ (Fin 2)
  /-- Planar coordinates of each customer `i : Fin n`. -/
  loc : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- Demand of each customer `i : Fin n`. -/
  demand : Fin n → ℝ
  /-- Maximum vehicle load capacity per trip. -/
  capacity : ℝ

/-- Admissibility of a CVRP instance: `0 < capacity` and `demand i ∈ (0, capacity]` for all `i`. -/
def CVRPInstance.IsAdmissible {n : ℕ} (inst : CVRPInstance n) : Prop :=
  0 < inst.capacity ∧ ∀ i : Fin n, 0 < inst.demand i ∧ inst.demand i ≤ inst.capacity

theorem CVRPInstance.isAdmissible_def {n : ℕ} (inst : CVRPInstance n) :
    inst.IsAdmissible =
      (0 < inst.capacity ∧ ∀ i : Fin n, 0 < inst.demand i ∧ inst.demand i ≤ inst.capacity) := rfl
@[simp, grind =] theorem CVRPInstance.isAdmissible_iff {n : ℕ} {inst : CVRPInstance n} :
    inst.IsAdmissible ↔
      0 < inst.capacity ∧ ∀ i : Fin n, 0 < inst.demand i ∧ inst.demand i ≤ inst.capacity :=
  Iff.rfl

/-- `VEHICLE_CAPACITY = 0` convention in `stateWrapper` (`Section 5.2`, line 280). -/
def cvrpWrapperVehicleCapacity : ℝ := 0
theorem cvrpWrapperVehicleCapacity_def : cvrpWrapperVehicleCapacity = 0 := rfl

/-- `used_capacity = -current_load` convention in `stateWrapper` (`Section 5.2`, line 281). -/
def cvrpWrapperUsedCapacity (load : ℝ) : ℝ := -load
theorem cvrpWrapperUsedCapacity_def (load : ℝ) : cvrpWrapperUsedCapacity load = -load := rfl
@[simp, grind =] theorem cvrpWrapperUsedCapacity_apply (load : ℝ) :
    cvrpWrapperUsedCapacity load = -load := rfl

/-- Remaining capacity `VEHICLE_CAPACITY - used_capacity` seen through `stateWrapper`. -/
def cvrpWrapperRemainingCapacity (load : ℝ) : ℝ :=
  cvrpWrapperVehicleCapacity - cvrpWrapperUsedCapacity load
theorem cvrpWrapperRemainingCapacity_def (load : ℝ) :
    cvrpWrapperRemainingCapacity load =
      cvrpWrapperVehicleCapacity - cvrpWrapperUsedCapacity load := rfl

/-- Exact `stateWrapper` remaining-capacity identity `0 - (-load) = load` (`Section 5.2`). -/
@[simp, grind =] theorem cvrpWrapperRemainingCapacity_eq (load : ℝ) :
    cvrpWrapperRemainingCapacity load = load := by
  rw [cvrpWrapperRemainingCapacity_def, cvrpWrapperVehicleCapacity_def,
    cvrpWrapperUsedCapacity_apply, zero_sub, neg_neg]

/-- Constructive RL environment state for `n`-customer CVRP (`0` = depot, `i.succ` = customer). -/
@[ext]
structure CVRPState (n : ℕ) where
  /-- Current vehicle location (`0` = depot, `i.succ` = customer `i`). -/
  currentNode : Fin (n + 1)
  /-- Remaining vehicle load capacity prior to refilling at the depot. -/
  currentLoad : ℝ
  /-- Remaining unserved demand at each customer `i : Fin n`. -/
  remDemand : Fin n → ℝ

section CVRPMechanics

variable {n : ℕ}

/-- Initial CVRP state at depot `0` with load `inst.capacity` and demands `inst.demand`. -/
@[simps] def cvrpInitState (inst : CVRPInstance n) : CVRPState n := ⟨0, inst.capacity, inst.demand⟩
theorem cvrpInitState_def (inst : CVRPInstance n) :
    cvrpInitState inst = ⟨0, inst.capacity, inst.demand⟩ := rfl

/-- Planar coordinate of node `v : Fin (n + 1)` (`inst.depot` at `0`, `inst.loc i` at `i.succ`). -/
def cvrpNodeCoord (inst : CVRPInstance n) (v : Fin (n + 1)) : EuclideanSpace ℝ (Fin 2) :=
  Fin.cases inst.depot inst.loc v
theorem cvrpNodeCoord_def (inst : CVRPInstance n) (v : Fin (n + 1)) :
    cvrpNodeCoord inst v = Fin.cases inst.depot inst.loc v := rfl
@[simp, grind =] theorem cvrpNodeCoord_zero (inst : CVRPInstance n) :
    cvrpNodeCoord inst 0 = inst.depot := rfl
@[simp, grind =] theorem cvrpNodeCoord_succ (inst : CVRPInstance n) (i : Fin n) :
    cvrpNodeCoord inst i.succ = inst.loc i := rfl

/-- Episode completion check for CVRP (`true` iff `∀ i, st.remDemand i ≤ 0`). -/
noncomputable def cvrpAllFinished (st : CVRPState n) : Bool := by
  classical exact decide (∀ i : Fin n, st.remDemand i ≤ 0)
theorem cvrpAllFinished_def (st : CVRPState n) :
    cvrpAllFinished st = (by classical exact decide (∀ i : Fin n, st.remDemand i ≤ 0)) := rfl
@[simp, grind =] theorem cvrpAllFinished_eq_true_iff (st : CVRPState n) :
    cvrpAllFinished st = true ↔ ∀ i : Fin n, st.remDemand i ≤ 0 := by
  classical simp [cvrpAllFinished_def]
@[simp, grind =] theorem cvrpAllFinished_eq_false_iff (st : CVRPState n) :
    cvrpAllFinished st = false ↔ ∃ i : Fin n, 0 < st.remDemand i := by
  classical rw [Bool.eq_false_iff, ne_eq, cvrpAllFinished_eq_true_iff]; push Not; rfl

/-- Attention Model Boolean mask for CVRP (`true` = forbidden, `false` = permitted): depot `0` is
forbidden when at `0` and unfinished; customer `i.succ` is forbidden when `remDemand i ≤ 0` or
`currentLoad < remDemand i`. -/
noncomputable def cvrpMask (st : CVRPState n) (v : Fin (n + 1)) : Bool :=
  Fin.cases (decide (st.currentNode = 0) && !cvrpAllFinished st)
    (fun i ↦ by classical exact decide (st.remDemand i ≤ 0 ∨ st.currentLoad < st.remDemand i)) v

theorem cvrpMask_def (st : CVRPState n) (v : Fin (n + 1)) :
    cvrpMask st v = Fin.cases (decide (st.currentNode = 0) && !cvrpAllFinished st)
      (fun i ↦ by classical exact decide (st.remDemand i ≤ 0 ∨ st.currentLoad < st.remDemand i))
      v := rfl
@[simp, grind =] theorem cvrpMask_zero (st : CVRPState n) :
    cvrpMask st 0 = (decide (st.currentNode = 0) && !cvrpAllFinished st) := rfl
@[simp, grind =] theorem cvrpMask_succ_eq_true_iff (st : CVRPState n) (i : Fin n) :
    cvrpMask st i.succ = true ↔ st.remDemand i ≤ 0 ∨ st.currentLoad < st.remDemand i := by
  classical simp [cvrpMask_def]
@[simp, grind =] theorem cvrpMask_succ_eq_false_iff (st : CVRPState n) (i : Fin n) :
    cvrpMask st i.succ = false ↔ 0 < st.remDemand i ∧ st.remDemand i ≤ st.currentLoad := by
  rw [Bool.eq_false_iff, ne_eq, cvrpMask_succ_eq_true_iff]; push Not; rfl

/-- CVRP state transition: depot `0` refills `currentLoad := inst.capacity`; customer `i.succ`
deducts `st.remDemand i` and clears `remDemand i := 0`. -/
def cvrpNextState (inst : CVRPInstance n) (st : CVRPState n) (a : Fin (n + 1)) : CVRPState n :=
  Fin.cases ⟨0, inst.capacity, st.remDemand⟩
    (fun i ↦ ⟨i.succ, st.currentLoad - st.remDemand i, Function.update st.remDemand i 0⟩) a

theorem cvrpNextState_def (inst : CVRPInstance n) (st : CVRPState n) (a : Fin (n + 1)) :
    cvrpNextState inst st a = Fin.cases ⟨0, inst.capacity, st.remDemand⟩
      (fun i ↦ ⟨i.succ, st.currentLoad - st.remDemand i, Function.update st.remDemand i 0⟩) a := rfl
@[simp, grind =] theorem cvrpNextState_zero (inst : CVRPInstance n) (st : CVRPState n) :
    cvrpNextState inst st 0 = ⟨0, inst.capacity, st.remDemand⟩ := rfl
@[simp, grind =] theorem cvrpNextState_succ (inst : CVRPInstance n) (st : CVRPState n)
    (i : Fin n) : cvrpNextState inst st i.succ =
      ⟨i.succ, st.currentLoad - st.remDemand i, Function.update st.remDemand i 0⟩ := rfl

/-- Euclidean travel distance for one CVRP transition from `st.currentNode` to `a`. -/
noncomputable def cvrpStepCost (inst : CVRPInstance n) (st : CVRPState n) (a : Fin (n + 1)) : ℝ :=
  dist (cvrpNodeCoord inst st.currentNode) (cvrpNodeCoord inst a)
theorem cvrpStepCost_def (inst : CVRPInstance n) (st : CVRPState n) (a : Fin (n + 1)) :
    cvrpStepCost inst st a = dist (cvrpNodeCoord inst st.currentNode) (cvrpNodeCoord inst a) := rfl
theorem cvrpStepCost_nonneg (inst : CVRPInstance n) (st : CVRPState n) (a : Fin (n + 1)) :
    0 ≤ cvrpStepCost inst st a := dist_nonneg

/-- One-step CVRP transition `(cvrpNextState inst st a, -cvrpStepCost inst st a)`. -/
@[simps] noncomputable def cvrpStep (inst : CVRPInstance n) (st : CVRPState n)
    (a : Fin (n + 1)) : CVRPState n × ℝ := (cvrpNextState inst st a, -cvrpStepCost inst st a)
theorem cvrpStep_def (inst : CVRPInstance n) (st : CVRPState n) (a : Fin (n + 1)) :
    cvrpStep inst st a = (cvrpNextState inst st a, -cvrpStepCost inst st a) := rfl

/-- Multi-step CVRP rollout from `cvrpInitState inst` via `Dynamics.stateRollout`. -/
def cvrpRolloutState (inst : CVRPInstance n) (u : ℕ → Fin (n + 1)) : ℕ → CVRPState n :=
  Dynamics.stateRollout (fun _ st a ↦ cvrpNextState inst st a) (cvrpInitState inst) u
theorem cvrpRolloutState_def (inst : CVRPInstance n) (u : ℕ → Fin (n + 1)) :
    cvrpRolloutState inst u =
      Dynamics.stateRollout (fun _ st a ↦ cvrpNextState inst st a) (cvrpInitState inst) u := rfl
@[simp, grind =] theorem cvrpRolloutState_zero (inst : CVRPInstance n) (u : ℕ → Fin (n + 1)) :
    cvrpRolloutState inst u 0 = cvrpInitState inst := Dynamics.stateRollout_zero _ _ _
@[simp, grind =] theorem cvrpRolloutState_succ (inst : CVRPInstance n) (u : ℕ → Fin (n + 1))
    (k : ℕ) :
    cvrpRolloutState inst u (k + 1) = cvrpNextState inst (cvrpRolloutState inst u k) (u k) :=
  Dynamics.stateRollout_succ _ _ _ _

/-- Reachable capacity-and-demand feasibility invariant for `CVRPState`. -/
def CVRPInstance.IsFeasibleState (inst : CVRPInstance n) (st : CVRPState n) : Prop :=
  (0 ≤ st.currentLoad ∧ st.currentLoad ≤ inst.capacity) ∧
    (∀ i : Fin n, 0 ≤ st.remDemand i ∧ st.remDemand i ≤ inst.demand i) ∧
    (st.currentNode = 0 → st.currentLoad = inst.capacity)

theorem CVRPInstance.isFeasibleState_def (inst : CVRPInstance n) (st : CVRPState n) :
    inst.IsFeasibleState st = ((0 ≤ st.currentLoad ∧ st.currentLoad ≤ inst.capacity) ∧
      (∀ i : Fin n, 0 ≤ st.remDemand i ∧ st.remDemand i ≤ inst.demand i) ∧
      (st.currentNode = 0 → st.currentLoad = inst.capacity)) := rfl
@[simp, grind =] theorem CVRPInstance.isFeasibleState_iff {inst : CVRPInstance n}
    {st : CVRPState n} : inst.IsFeasibleState st ↔
      (0 ≤ st.currentLoad ∧ st.currentLoad ≤ inst.capacity) ∧
        (∀ i : Fin n, 0 ≤ st.remDemand i ∧ st.remDemand i ≤ inst.demand i) ∧
        (st.currentNode = 0 → st.currentLoad = inst.capacity) := Iff.rfl

/-- `cvrpInitState inst` satisfies `inst.IsFeasibleState` on admissible instances. -/
theorem isFeasibleState_cvrpInitState {inst : CVRPInstance n} (hAdm : inst.IsAdmissible) :
    inst.IsFeasibleState (cvrpInitState inst) :=
  ⟨⟨hAdm.1.le, le_rfl⟩, fun i ↦ ⟨(hAdm.2 i).1.le, le_rfl⟩, fun _ ↦ rfl⟩

/-- Every unmasked action `cvrpMask st a = false` preserves `inst.IsFeasibleState`. -/
theorem isFeasibleState_cvrpNextState {inst : CVRPInstance n} {st : CVRPState n}
    {a : Fin (n + 1)} (hAdm : inst.IsAdmissible) (hFeas : inst.IsFeasibleState st)
    (hMask : cvrpMask st a = false) :
    inst.IsFeasibleState (cvrpNextState inst st a) := by
  refine Fin.cases (fun _ ↦ ⟨⟨hAdm.1.le, le_rfl⟩, hFeas.2.1, fun _ ↦ rfl⟩) (fun i hMask_i ↦ ?_)
    a hMask
  obtain ⟨hpos, hfit⟩ := (cvrpMask_succ_eq_false_iff st i).mp hMask_i
  refine ⟨⟨sub_nonneg.mpr hfit, (sub_le_self _ hpos.le).trans hFeas.1.2⟩, fun j ↦ ?_,
    fun h0 ↦ absurd h0 (Fin.succ_ne_zero i)⟩
  by_cases hji : j = i
  · subst hji; simp [(hAdm.2 j).1.le]
  · simpa [Function.update_of_ne hji] using hFeas.2.1 j

/-- Deadlock-freedom prior to completion: on an admissible CVRP instance, every feasible unfinished
state admits an unmasked action `cvrpMask st a = false`. -/
theorem exists_unmasked_of_cvrpAllFinished_eq_false {inst : CVRPInstance n} {st : CVRPState n}
    (hAdm : inst.IsAdmissible) (hFeas : inst.IsFeasibleState st)
    (hNotFin : cvrpAllFinished st = false) : ∃ a : Fin (n + 1), cvrpMask st a = false := by
  by_cases hNode : st.currentNode = 0
  · obtain ⟨i, hi⟩ := (cvrpAllFinished_eq_false_iff st).mp hNotFin
    refine ⟨i.succ, (cvrpMask_succ_eq_false_iff st i).mpr ⟨hi, ?_⟩⟩
    rw [hFeas.2.2 hNode]; exact (hFeas.2.1 i).2.trans (hAdm.2 i).2
  · exact ⟨0, by simp [hNode]⟩

/-- Unconditional existence of an unmasked action on feasible states of admissible instances. -/
theorem exists_unmasked_cvrpAction {inst : CVRPInstance n} {st : CVRPState n}
    (hAdm : inst.IsAdmissible) (hFeas : inst.IsFeasibleState st) :
    ∃ a : Fin (n + 1), cvrpMask st a = false := by
  cases hFin : cvrpAllFinished st
  · exact exists_unmasked_of_cvrpAllFinished_eq_false hAdm hFeas hFin
  · exact ⟨0, by simp [hFin]⟩

/-- Completion persistence across `cvrpNextState`. -/
theorem cvrpAllFinished_cvrpNextState_of_finished (inst : CVRPInstance n) {st : CVRPState n}
    (hFin : cvrpAllFinished st = true) (a : Fin (n + 1)) :
    cvrpAllFinished (cvrpNextState inst st a) = true := by
  have hall := (cvrpAllFinished_eq_true_iff st).mp hFin
  rw [cvrpAllFinished_eq_true_iff]; refine Fin.cases (fun j ↦ hall j) (fun i j ↦ ?_) a
  by_cases hji : j = i
  · subst hji; simp
  · simpa [Function.update_of_ne hji] using hall j

/-- Customers with strictly positive remaining demand in `st`. -/
noncomputable def cvrpUnservedSet (st : CVRPState n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i : Fin n ↦ 0 < st.remDemand i)
theorem cvrpUnservedSet_def (st : CVRPState n) : cvrpUnservedSet st =
    (by classical exact Finset.univ.filter (fun i : Fin n ↦ 0 < st.remDemand i)) := rfl
@[simp, grind =] theorem mem_cvrpUnservedSet_iff (st : CVRPState n) (i : Fin n) :
    i ∈ cvrpUnservedSet st ↔ 0 < st.remDemand i := by classical simp [cvrpUnservedSet_def]

/-- Discrete Lyapunov potential `2 * card {i | 0 < remDemand i} + (if currentNode = 0 then 0 else
1)` bounding CVRP episode length. -/
noncomputable def cvrpPotential (st : CVRPState n) : ℕ :=
  2 * (cvrpUnservedSet st).card + if st.currentNode = 0 then 0 else 1
theorem cvrpPotential_def (st : CVRPState n) :
    cvrpPotential st = 2 * (cvrpUnservedSet st).card + if st.currentNode = 0 then 0 else 1 := rfl

theorem cvrpPotential_cvrpInitState_le (inst : CVRPInstance n) :
    cvrpPotential (cvrpInitState inst) ≤ 2 * n := by
  rw [cvrpPotential_def, cvrpInitState_currentNode]; simp only [↓reduceIte, add_zero]
  exact Nat.mul_le_mul_left 2 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

theorem cvrpPotential_cvrpInitState_eq {inst : CVRPInstance n} (hAdm : inst.IsAdmissible) :
    cvrpPotential (cvrpInitState inst) = 2 * n := by
  have huniv : cvrpUnservedSet (cvrpInitState inst) = Finset.univ := by ext i; simp [(hAdm.2 i).1]
  rw [cvrpPotential_def, huniv, cvrpInitState_currentNode]; simp

theorem cvrpPotential_pos_of_cvrpAllFinished_eq_false {st : CVRPState n}
    (hNotFin : cvrpAllFinished st = false) : 0 < cvrpPotential st := by
  obtain ⟨i, hi⟩ := (cvrpAllFinished_eq_false_iff st).mp hNotFin
  have hcard : 0 < (cvrpUnservedSet st).card :=
    Finset.card_pos.mpr ⟨i, (mem_cvrpUnservedSet_iff st i).mpr hi⟩
  rw [cvrpPotential_def]; omega

/-- Strict Lyapunov decrease across every unmasked step prior to completion. -/
theorem cvrpPotential_cvrpNextState_lt (inst : CVRPInstance n) {st : CVRPState n}
    {a : Fin (n + 1)} (hNotFin : cvrpAllFinished st = false) (hMask : cvrpMask st a = false) :
    cvrpPotential (cvrpNextState inst st a) < cvrpPotential st := by
  refine Fin.cases ?_ (fun i hMask_i ↦ ?_) a hMask
  · intro hMask0
    have hNode : st.currentNode ≠ 0 := fun h0 ↦ by simp [h0, hNotFin] at hMask0
    have hSet : cvrpUnservedSet (cvrpNextState inst st 0) = cvrpUnservedSet st := by ext j; simp
    rw [cvrpPotential_def, cvrpPotential_def, hSet]; simp [hNode]
  · obtain ⟨hpos, _⟩ := (cvrpMask_succ_eq_false_iff st i).mp hMask_i
    have hi_mem : i ∈ cvrpUnservedSet st := (mem_cvrpUnservedSet_iff st i).mpr hpos
    have hSet : cvrpUnservedSet (cvrpNextState inst st i.succ) = (cvrpUnservedSet st).erase i := by
      ext j; simp only [mem_cvrpUnservedSet_iff, cvrpNextState_succ, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hcard : (cvrpUnservedSet (cvrpNextState inst st i.succ)).card + 1 =
        (cvrpUnservedSet st).card := hSet ▸ Finset.card_erase_add_one hi_mem
    have hsucc_node : (cvrpNextState inst st i.succ).currentNode ≠ 0 := Fin.succ_ne_zero i
    rw [cvrpPotential_def, cvrpPotential_def]; simp only [hsucc_node, ↓reduceIte]
    split_ifs <;> omega

/-- Finite-horizon termination bound: along any CVRP rollout choosing unmasked actions prior to
completion, all customers are served within `2 * n` steps (`cvrpAllFinished = true` for `2 * n ≤
k`). -/
theorem cvrpAllFinished_cvrpRolloutState (inst : CVRPInstance n) {u : ℕ → Fin (n + 1)}
    (hu : ∀ t < 2 * n, cvrpAllFinished (cvrpRolloutState inst u t) = false →
      cvrpMask (cvrpRolloutState inst u t) (u t) = false)
    {k : ℕ} (hk : 2 * n ≤ k) : cvrpAllFinished (cvrpRolloutState inst u k) = true := by
  have hmono_fin : ∀ {a b : ℕ}, a ≤ b → cvrpAllFinished (cvrpRolloutState inst u a) = true →
      cvrpAllFinished (cvrpRolloutState inst u b) = true := by
    intro a b hab hfa; induction hab with
    | refl => exact hfa
    | @step m _ ih =>
      rw [cvrpRolloutState_succ]; exact cvrpAllFinished_cvrpNextState_of_finished inst ih (u m)
  refine hmono_fin hk ?_; by_contra hnot
  have hfalse : ∀ t ≤ 2 * n, cvrpAllFinished (cvrpRolloutState inst u t) = false := fun t ht ↦ by
    cases h : cvrpAllFinished (cvrpRolloutState inst u t)
    · rfl
    · exact absurd (hmono_fin ht h) hnot
  have hpot : ∀ t ≤ 2 * n,
      cvrpPotential (cvrpRolloutState inst u t) + t ≤ cvrpPotential (cvrpInitState inst) := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < 2 * n := Nat.lt_of_succ_le ht
      have htf := hfalse t ht_lt.le
      have hlt := cvrpPotential_cvrpNextState_lt inst htf (hu t ht_lt htf)
      have hih := ih ht_lt.le
      rw [cvrpRolloutState_succ]; omega
  have hpos := cvrpPotential_pos_of_cvrpAllFinished_eq_false (hfalse (2 * n) le_rfl)
  have htop := (hpot (2 * n) le_rfl).trans (cvrpPotential_cvrpInitState_le inst)
  omega

end CVRPMechanics

end CVRPEnv

/-! ### 4. `GymEnv` to `RequiredEnv` adapter & `M × N` bi-level vectorization
(`Sections 5.1, 7.5 & Appendix C`) -/

section AdapterAndVectorization

/-- Stateful adapter configuration caching `(state, obs, done)` (`GymEnv` to `RequiredEnv` in
Section 5.1). -/
@[ext]
structure CachedEnvState (S Obs : Type*) where
  /-- Underlying Markov environment state. -/
  state : S
  /-- Cached observation from the latest `reset` or `step` call. -/
  obs : Obs
  /-- Cached completion flag from the latest `reset` or `step` call. -/
  done : Bool

section CachedAdapter

variable {S A Obs : Type*}

/-- Initialize `CachedEnvState` at `s₀ : S` by caching `observe s₀` and `isDone s₀`. -/
@[simps] def cachedEnvReset (observe : S → Obs) (isDone : S → Bool) (s₀ : S) :
    CachedEnvState S Obs := ⟨s₀, observe s₀, isDone s₀⟩
theorem cachedEnvReset_def (observe : S → Obs) (isDone : S → Bool) (s₀ : S) :
    cachedEnvReset observe isDone s₀ = ⟨s₀, observe s₀, isDone s₀⟩ := rfl

/-- Advance `CachedEnvState` by one Gym step `nextState cs.state a`, refreshing `(obs, done)`. -/
@[simps] def cachedEnvStep (nextState : S → A → S) (observe : S → Obs) (isDone : S → Bool)
    (cs : CachedEnvState S Obs) (a : A) : CachedEnvState S Obs :=
  let s' := nextState cs.state a; ⟨s', observe s', isDone s'⟩
theorem cachedEnvStep_def (nextState : S → A → S) (observe : S → Obs) (isDone : S → Bool)
    (cs : CachedEnvState S Obs) (a : A) : cachedEnvStep nextState observe isDone cs a =
      ⟨nextState cs.state a, observe (nextState cs.state a), isDone (nextState cs.state a)⟩ := rfl

/-- Multi-step trajectory of the stateful `GymEnv` to `RequiredEnv` adapter. -/
def cachedEnvRollout (nextState : S → A → S) (observe : S → Obs) (isDone : S → Bool)
    (s₀ : S) (u : ℕ → A) : ℕ → CachedEnvState S Obs :=
  Dynamics.stateRollout (fun _ cs a ↦ cachedEnvStep nextState observe isDone cs a)
    (cachedEnvReset observe isDone s₀) u
theorem cachedEnvRollout_def (nextState : S → A → S) (observe : S → Obs) (isDone : S → Bool)
    (s₀ : S) (u : ℕ → A) : cachedEnvRollout nextState observe isDone s₀ u =
      Dynamics.stateRollout (fun _ cs a ↦ cachedEnvStep nextState observe isDone cs a)
        (cachedEnvReset observe isDone s₀) u := rfl

/-- Stateful-adapter rollout equivalence (Section 5.1): at every step `k`, cached `(obs, done)`
agrees with `Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k`. -/
theorem cachedEnvRollout_eq (nextState : S → A → S) (observe : S → Obs) (isDone : S → Bool)
    (s₀ : S) (u : ℕ → A) (k : ℕ) :
    cachedEnvRollout nextState observe isDone s₀ u k =
      ⟨Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k,
        observe (Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k),
        isDone (Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k)⟩ := by
  induction k with
  | zero => rw [cachedEnvRollout_def, Dynamics.stateRollout_zero, Dynamics.stateRollout_zero]; rfl
  | succ k ih =>
    rw [cachedEnvRollout_def] at ih ⊢
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, ih, cachedEnvStep_def]

@[simp, grind =] theorem cachedEnvRollout_state (nextState : S → A → S) (observe : S → Obs)
    (isDone : S → Bool) (s₀ : S) (u : ℕ → A) (k : ℕ) :
    (cachedEnvRollout nextState observe isDone s₀ u k).state =
      Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k := by rw [cachedEnvRollout_eq]
@[simp, grind =] theorem cachedEnvRollout_obs (nextState : S → A → S) (observe : S → Obs)
    (isDone : S → Bool) (s₀ : S) (u : ℕ → A) (k : ℕ) :
    (cachedEnvRollout nextState observe isDone s₀ u k).obs =
      observe (Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k) := by rw [cachedEnvRollout_eq]
@[simp, grind =] theorem cachedEnvRollout_done (nextState : S → A → S) (observe : S → Obs)
    (isDone : S → Bool) (s₀ : S) (u : ℕ → A) (k : ℕ) :
    (cachedEnvRollout nextState observe isDone s₀ u k).done =
      isDone (Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k) := by rw [cachedEnvRollout_eq]

/-- Any `RequiredEnv.get_xxxx` readout `extract : Obs → α` on cached `obs` matches direct rollout
evaluation. -/
theorem extract_cachedEnvRollout_obs {α : Type*} (extract : Obs → α) (nextState : S → A → S)
    (observe : S → Obs) (isDone : S → Bool) (s₀ : S) (u : ℕ → A) (k : ℕ) :
    extract (cachedEnvRollout nextState observe isDone s₀ u k).obs =
      extract (observe (Dynamics.stateRollout (fun _ ↦ nextState) s₀ u k)) := by
  rw [cachedEnvRollout_obs]

end CachedAdapter

/-- Concrete specialization of `cachedEnvRollout` to TSP (`tspMask`, `tspAllFinished`). -/
theorem cachedEnvRollout_tsp (n : ℕ) [NeZero n] (u : ℕ → Fin n) (k : ℕ) :
    cachedEnvRollout tspNextState tspMask tspAllFinished (tspInitState n) u k =
      ⟨tspRolloutState n u k, tspMask (tspRolloutState n u k),
        tspAllFinished (tspRolloutState n u k)⟩ :=
  cachedEnvRollout_eq tspNextState tspMask tspAllFinished (tspInitState n) u k

/-- Concrete specialization of `cachedEnvRollout` to CVRP (`cvrpMask`, `cvrpAllFinished`). -/
theorem cachedEnvRollout_cvrp {n : ℕ} (inst : CVRPInstance n) (u : ℕ → Fin (n + 1)) (k : ℕ) :
    cachedEnvRollout (cvrpNextState inst) cvrpMask cvrpAllFinished (cvrpInitState inst) u k =
      ⟨cvrpRolloutState inst u k, cvrpMask (cvrpRolloutState inst u k),
        cvrpAllFinished (cvrpRolloutState inst u k)⟩ :=
  cachedEnvRollout_eq (cvrpNextState inst) cvrpMask cvrpAllFinished (cvrpInitState inst) u k

section BiLevelVectorEnv

variable {M N B : ℕ} {S A R α : Type*}

/-- One-step transition of an `M × N` bi-level chunked vectorized environment (`ProblemEnv` over
`TrajEnv_m`; Section 7.5 and Appendix C.1). -/
@[simps] def biLevelStep (f : S → A → S × R) (st : Fin M → Fin N → S) (act : Fin M → Fin N → A) :
    (Fin M → Fin N → S) × (Fin M → Fin N → R) :=
  (fun m j ↦ (f (st m j) (act m j)).1, fun m j ↦ (f (st m j) (act m j)).2)
theorem biLevelStep_def (f : S → A → S × R) (st : Fin M → Fin N → S) (act : Fin M → Fin N → A) :
    biLevelStep f st act =
      (fun m j ↦ (f (st m j) (act m j)).1, fun m j ↦ (f (st m j) (act m j)).2) := rfl

/-- One-step transition of a flattened vectorized environment over `Fin B`. -/
@[simps] def flatVectorStep (f : S → A → S × R) (st : Fin B → S) (act : Fin B → A) :
    (Fin B → S) × (Fin B → R) :=
  (fun idx ↦ (f (st idx) (act idx)).1, fun idx ↦ (f (st idx) (act idx)).2)
theorem flatVectorStep_def (f : S → A → S × R) (st : Fin B → S) (act : Fin B → A) :
    flatVectorStep f st act =
      (fun idx ↦ (f (st idx) (act idx)).1, fun idx ↦ (f (st idx) (act idx)).2) := rfl

/-- Flatten `Fin M → Fin N → α` to `Fin (M * N) → α` via `finProdFinEquiv`. -/
def flattenBiLevel (x : Fin M → Fin N → α) : Fin (M * N) → α :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; x p.1 p.2
theorem flattenBiLevel_def (x : Fin M → Fin N → α) :
    flattenBiLevel x = fun idx ↦ (let p := finProdFinEquiv.symm idx; x p.1 p.2) := rfl
@[simp, grind =] theorem flattenBiLevel_apply (x : Fin M → Fin N → α) (idx : Fin (M * N)) :
    flattenBiLevel x idx = x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

/-- Unflatten `Fin (M * N) → α` to `Fin M → Fin N → α` via `finProdFinEquiv`. -/
def unflattenBiLevel (y : Fin (M * N) → α) : Fin M → Fin N → α :=
  fun m j ↦ y (finProdFinEquiv (m, j))
theorem unflattenBiLevel_def (y : Fin (M * N) → α) :
    unflattenBiLevel y = fun m j ↦ y (finProdFinEquiv (m, j)) := rfl
@[simp, grind =] theorem unflattenBiLevel_apply (y : Fin (M * N) → α) (m : Fin M) (j : Fin N) :
    unflattenBiLevel y m j = y (finProdFinEquiv (m, j)) := rfl
@[simp, grind =] theorem unflattenBiLevel_flattenBiLevel (x : Fin M → Fin N → α) :
    unflattenBiLevel (flattenBiLevel x) = x := by ext m j; simp
@[simp, grind =] theorem flattenBiLevel_unflattenBiLevel (y : Fin (M * N) → α) :
    flattenBiLevel (unflattenBiLevel y) = y := by
  ext idx
  rw [flattenBiLevel_apply, unflattenBiLevel_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Bundled equivalence `(Fin M → Fin N → α) ≃ (Fin (M * N) → α)` induced by `finProdFinEquiv`. -/
@[simps] def biLevelEquiv (M N : ℕ) (α : Type*) : (Fin M → Fin N → α) ≃ (Fin (M * N) → α) where
  toFun := flattenBiLevel
  invFun := unflattenBiLevel
  left_inv := unflattenBiLevel_flattenBiLevel
  right_inv := flattenBiLevel_unflattenBiLevel

@[simp, grind =] theorem flattenBiLevel_biLevelStep_fst (f : S → A → S × R)
    (st : Fin M → Fin N → S) (act : Fin M → Fin N → A) :
    flattenBiLevel (biLevelStep f st act).1 =
      (flatVectorStep f (flattenBiLevel st) (flattenBiLevel act)).1 := by ext idx; simp
@[simp, grind =] theorem flattenBiLevel_biLevelStep_snd (f : S → A → S × R)
    (st : Fin M → Fin N → S) (act : Fin M → Fin N → A) :
    flattenBiLevel (biLevelStep f st act).2 =
      (flatVectorStep f (flattenBiLevel st) (flattenBiLevel act)).2 := by ext idx; simp

/-- Multi-step rollout of an `M × N` bi-level vectorized environment via `Dynamics.stateRollout`. -/
def biLevelRollout (f : S → A → S × R) (st₀ : Fin M → Fin N → S)
    (act : ℕ → Fin M → Fin N → A) : ℕ → Fin M → Fin N → S :=
  Dynamics.stateRollout (fun _ st a ↦ (biLevelStep f st a).1) st₀ act
theorem biLevelRollout_def (f : S → A → S × R) (st₀ : Fin M → Fin N → S)
    (act : ℕ → Fin M → Fin N → A) :
    biLevelRollout f st₀ act =
      Dynamics.stateRollout (fun _ st a ↦ (biLevelStep f st a).1) st₀ act := rfl

/-- Multi-step rollout of a flattened `Fin B` vectorized environment via `Dynamics.stateRollout`. -/
def flatVectorRollout (f : S → A → S × R) (st₀ : Fin B → S) (act : ℕ → Fin B → A) :
    ℕ → Fin B → S :=
  Dynamics.stateRollout (fun _ st a ↦ (flatVectorStep f st a).1) st₀ act
theorem flatVectorRollout_def (f : S → A → S × R) (st₀ : Fin B → S) (act : ℕ → Fin B → A) :
    flatVectorRollout f st₀ act =
      Dynamics.stateRollout (fun _ st a ↦ (flatVectorStep f st a).1) st₀ act := rfl

/-- Sub-trajectory decomposition of `biLevelRollout` at `(m, j)`. -/
theorem biLevelRollout_apply (f : S → A → S × R) (st₀ : Fin M → Fin N → S)
    (act : ℕ → Fin M → Fin N → A) (k : ℕ) (m : Fin M) (j : Fin N) :
    biLevelRollout f st₀ act k m j =
      Dynamics.stateRollout (fun _ s a ↦ (f s a).1) (st₀ m j) (fun t ↦ act t m j) k := by
  induction k with
  | zero => rw [biLevelRollout_def, Dynamics.stateRollout_zero, Dynamics.stateRollout_zero]
  | succ k ih =>
    rw [biLevelRollout_def] at ih ⊢
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, biLevelStep_fst, ih]

/-- Multi-step natural commutativity (`Section 7.5` & `Appendix C.1`): flattening `biLevelRollout`
at any horizon `k` equals `flatVectorRollout` under flattened actions. -/
theorem flattenBiLevel_biLevelRollout (f : S → A → S × R) (st₀ : Fin M → Fin N → S)
    (act : ℕ → Fin M → Fin N → A) (k : ℕ) :
    flattenBiLevel (biLevelRollout f st₀ act k) =
      flatVectorRollout f (flattenBiLevel st₀) (fun t ↦ flattenBiLevel (act t)) k := by
  induction k with
  | zero =>
    rw [biLevelRollout_def, flatVectorRollout_def, Dynamics.stateRollout_zero,
      Dynamics.stateRollout_zero]
  | succ k ih =>
    rw [biLevelRollout_def, flatVectorRollout_def] at ih ⊢
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, flattenBiLevel_biLevelStep_fst, ih]

/-- Multi-step reward commutativity along `biLevelRollout` and `flatVectorRollout`. -/
theorem flattenBiLevel_biLevelRollout_reward (f : S → A → S × R) (st₀ : Fin M → Fin N → S)
    (act : ℕ → Fin M → Fin N → A) (k : ℕ) :
    flattenBiLevel (biLevelStep f (biLevelRollout f st₀ act k) (act k)).2 =
      (flatVectorStep f
        (flatVectorRollout f (flattenBiLevel st₀) (fun t ↦ flattenBiLevel (act t)) k)
        (flattenBiLevel (act k))).2 := by
  rw [flattenBiLevel_biLevelStep_snd, flattenBiLevel_biLevelRollout]

end BiLevelVectorEnv

/-- Shared problem-instance assignment across `TrajEnv_m` (Appendix C.1). -/
def biLevelSharedInstances {M N : ℕ} {Inst : Type*} (inst : Fin M → Inst) :
    Fin M → Fin N → Inst := fun m _ ↦ inst m
theorem biLevelSharedInstances_def {M N : ℕ} {Inst : Type*} (inst : Fin M → Inst) :
    biLevelSharedInstances (N := N) inst = fun m _ ↦ inst m := rfl

/-- Shared static-feature broadcast computing `enc (inst m)` once per `TrajEnv_m`. -/
def biLevelSharedEncoder {M N : ℕ} {Inst Emb : Type*} (enc : Inst → Emb)
    (inst : Fin M → Inst) : Fin M → Fin N → Emb :=
  let cached : Fin M → Emb := fun m ↦ enc (inst m); fun m _ ↦ cached m
theorem biLevelSharedEncoder_def {M N : ℕ} {Inst Emb : Type*} (enc : Inst → Emb)
    (inst : Fin M → Inst) : biLevelSharedEncoder (N := N) enc inst = fun m _ ↦ enc (inst m) := rfl

/-- Broadcasting `M` static embeddings agrees identically with `M × N` unshared evaluations. -/
@[simp, grind =] theorem biLevelSharedEncoder_eq_unshared {M N : ℕ} {Inst Emb : Type*}
    (enc : Inst → Emb) (inst : Fin M → Inst) (m : Fin M) (j : Fin N) :
    biLevelSharedEncoder (N := N) enc inst m j =
      enc (biLevelSharedInstances (N := N) inst m j) := rfl

/-- Fraction of static-feature evaluations saved by sharing across `TrajEnv_m`. -/
noncomputable def biLevelStaticSavingFraction (M N : ℕ) : ℝ :=
  ((M * N : ℝ) - (M : ℝ)) / (M * N : ℝ)
theorem biLevelStaticSavingFraction_def (M N : ℕ) :
    biLevelStaticSavingFraction M N = ((M * N : ℝ) - (M : ℝ)) / (M * N : ℝ) := rfl

/-- Exact static-evaluation saving fraction `1 - 1 / N` for `0 < M` and `0 < N`. -/
theorem biLevelStaticSavingFraction_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    biLevelStaticSavingFraction M N = 1 - 1 / (N : ℝ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [biLevelStaticSavingFraction_def]; field_simp

/-- Guarded `ℕ`-subtraction bridge for `biLevelStaticSavingFraction` when `0 < M`, `0 < N`. -/
theorem nat_sub_div_eq_biLevelStaticSavingFraction {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    ((M * N - M : ℕ) : ℝ) / ((M * N : ℕ) : ℝ) = 1 - 1 / (N : ℝ) := by
  rw [Nat.cast_sub (Nat.le_mul_of_pos_right M hN), Nat.cast_mul, ← biLevelStaticSavingFraction_def,
    biLevelStaticSavingFraction_eq hM hN]

/-- Bounds `0 ≤ biLevelStaticSavingFraction M N < 1` for `0 < M`, `0 < N`. -/
theorem biLevelStaticSavingFraction_bounds {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    0 ≤ biLevelStaticSavingFraction M N ∧ biLevelStaticSavingFraction M N < 1 := by
  rw [biLevelStaticSavingFraction_eq hM hN]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hN1 hNpos.le), sub_lt_self 1 (div_pos one_pos hNpos)⟩

/-- RLOR benchmark instantiation (`Section 7.5`, line 312: `M = 1024, N = 50`), saving `49 / 50`
(`50176` of `51200` static evaluations). -/
theorem biLevelStaticSavingFraction_rlor50 :
    biLevelStaticSavingFraction 1024 50 = 49 / 50 ∧ 1024 * 50 - 1024 = 50176 := by
  refine ⟨?_, by decide⟩
  rw [biLevelStaticSavingFraction_eq (by decide) (by decide)]; norm_num

end AdapterAndVectorization

/-! ### 5. Concrete non-degenerate planar Euclidean benchmark witnesses -/

section PlanarBenchmarks

private lemma dist_toLp_fin2_eq {x₁ y₁ x₂ y₂ d : ℝ} (hd : 0 ≤ d)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) = d := by
  rw [← sq_eq_sq₀ dist_nonneg hd, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs]
  exact hsq

/-- Four-city planar Euclidean TSP benchmark at `(0, 0), (3, 0), (3, 4), (0, 4)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchmarkTSP4 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![3, 0]
  | 2 => WithLp.toLp 2 ![3, 4] | 3 => WithLp.toLp 2 ![0, 4]

theorem benchmarkTSP4_zero : benchmarkTSP4 0 = WithLp.toLp 2 ![0, 0] := rfl

private lemma dist_benchmarkTSP4_pair :
    dist (benchmarkTSP4 0) (benchmarkTSP4 1) = 3 ∧ dist (benchmarkTSP4 1) (benchmarkTSP4 0) = 3 ∧
    dist (benchmarkTSP4 1) (benchmarkTSP4 2) = 4 ∧ dist (benchmarkTSP4 2) (benchmarkTSP4 1) = 4 ∧
    dist (benchmarkTSP4 2) (benchmarkTSP4 3) = 3 ∧ dist (benchmarkTSP4 3) (benchmarkTSP4 2) = 3 ∧
    dist (benchmarkTSP4 3) (benchmarkTSP4 0) = 4 ∧ dist (benchmarkTSP4 0) (benchmarkTSP4 3) = 4 ∧
    dist (benchmarkTSP4 0) (benchmarkTSP4 2) = 5 ∧ dist (benchmarkTSP4 2) (benchmarkTSP4 0) = 5 ∧
    dist (benchmarkTSP4 1) (benchmarkTSP4 3) = 5 ∧
      dist (benchmarkTSP4 3) (benchmarkTSP4 1) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dist_toLp_fin2_eq (by norm_num) (by norm_num)

private lemma tspTourLength_fin4_expand (loc : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin 4)) : tspTourLength loc π =
      dist (loc (π 0)) (loc (π 1)) + dist (loc (π 1)) (loc (π 2)) +
        dist (loc (π 2)) (loc (π 3)) + dist (loc (π 3)) (loc (π 0)) := by
  rw [tspTourLength_def, Fin.sum_univ_four]; rfl

/-- Perimeter tour `(0, 1, 2, 3)` on `benchmarkTSP4` has Euclidean length `14`. -/
theorem tspTourLength_benchmarkTSP4_refl :
    tspTourLength benchmarkTSP4 (1 : Equiv.Perm (Fin 4)) = 14 := by
  obtain ⟨d01, _, d12, _, d23, _, d30, _⟩ := dist_benchmarkTSP4_pair
  rw [tspTourLength_fin4_expand]; simp only [Equiv.Perm.coe_one, id_eq, d01, d12, d23, d30]
  norm_num

/-- Diagonal-crossing tour `(0, 1, 3, 2)` on `benchmarkTSP4` has Euclidean length `16`. -/
theorem tspTourLength_benchmarkTSP4_swap23 :
    tspTourLength benchmarkTSP4 (Equiv.swap 2 3) = 16 := by
  obtain ⟨d01, _, _, _, _, d32, _, _, _, d20, d13, _⟩ := dist_benchmarkTSP4_pair
  have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
  have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  rw [tspTourLength_fin4_expand, h0, h1, h2, h3, d01, d13, d32, d20]; norm_num

/-- Optimal TSP tour length on `benchmarkTSP4` equals `14`. -/
theorem tspOptLength_benchmarkTSP4 : tspOptLength benchmarkTSP4 = 14 := by
  obtain ⟨d01, d10, d12, d21, d23, d32, d30, d03, d02, d20, d13, d31⟩ := dist_benchmarkTSP4_pair
  refine le_antisymm ((tspOptLength_le benchmarkTSP4 1).trans_eq tspTourLength_benchmarkTSP4_refl)
    ?_
  rw [← inf'_tspStartTours_eq_tspOptLength benchmarkTSP4 0, Finset.le_inf'_iff]; intro π hπ
  have h0 : π 0 = 0 := mem_tspStartTours_iff.mp hπ
  obtain ⟨a, ha⟩ : ∃ a, π 1 = a := ⟨π 1, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, π 2 = b := ⟨π 2, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, π 3 = c := ⟨π 3, rfl⟩
  rw [tspTourLength_fin4_expand, h0, ha, hb, hc]
  have ha0 : a ≠ 0 := fun h ↦ absurd (π.injective (ha.trans (h.trans h0.symm))) (by decide)
  have hb0 : b ≠ 0 := fun h ↦ absurd (π.injective (hb.trans (h.trans h0.symm))) (by decide)
  have hc0 : c ≠ 0 := fun h ↦ absurd (π.injective (hc.trans (h.trans h0.symm))) (by decide)
  have hab : a ≠ b := fun h ↦ absurd (π.injective (ha.trans (h.trans hb.symm))) (by decide)
  have hac : a ≠ c := fun h ↦ absurd (π.injective (ha.trans (h.trans hc.symm))) (by decide)
  have hbc : b ≠ c := fun h ↦ absurd (π.injective (hb.trans (h.trans hc.symm))) (by decide)
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals dsimp only; try (exfalso; revert ha0 hb0 hc0 hab hac hbc; decide)
  · erw [d01, d12, d23, d30]; norm_num
  · erw [d01, d13, d32, d20]; norm_num
  · erw [d02, d21, d13, d30]; norm_num
  · erw [d02, d23, d31, d10]; norm_num
  · erw [d03, d31, d12, d20]; norm_num
  · erw [d03, d32, d21, d10]; norm_num

/-- Relative optimality gap of `Equiv.swap 2 3` (`16`) vs `tspOptLength benchmarkTSP4` (`14`) is
`1 / 7`. -/
theorem optimalityGap_benchmarkTSP4_swap23 :
    Optimization.optimalityGap (tspTourLength benchmarkTSP4 (Equiv.swap 2 3))
        (tspOptLength benchmarkTSP4) = 1 / 7 ∧
      Optimization.optimalityGap 16 14 = 1 / 7 := by
  rw [tspTourLength_benchmarkTSP4_swap23, tspOptLength_benchmarkTSP4,
    Optimization.optimalityGap_def]; norm_num

/-- Three-customer planar Euclidean CVRP benchmark at depot `(0, 0)` and customers `(3, 0), (3, 4),
(0, 4)` with demands `(4, 5, 6)` and capacity `10`. -/
noncomputable def benchmarkCVRP3 : CVRPInstance 3 where
  depot := WithLp.toLp 2 ![0, 0]
  loc := ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![3, 4], WithLp.toLp 2 ![0, 4]]
  demand := ![4, 5, 6]
  capacity := 10

theorem benchmarkCVRP3_capacity : benchmarkCVRP3.capacity = 10 := rfl

/-- `benchmarkCVRP3` is an admissible CVRP instance. -/
theorem isAdmissible_benchmarkCVRP3 : benchmarkCVRP3.IsAdmissible := by
  rw [CVRPInstance.isAdmissible_iff]
  refine ⟨by norm_num [benchmarkCVRP3], fun i ↦ ?_⟩; fin_cases i <;> norm_num [benchmarkCVRP3]

/-- Multi-trip depot-refill policy `(1, 2, 0, 3, 0, ...)` for `benchmarkCVRP3`. -/
def benchmarkCVRP3Policy : ℕ → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | _ => 0

theorem benchmarkCVRP3Policy_zero : benchmarkCVRP3Policy 0 = 1 := rfl

private lemma benchmarkCVRP3_states :
    cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 1 = ⟨1, 6, ![0, 5, 6]⟩ ∧
    cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 2 = ⟨2, 1, ![0, 0, 6]⟩ ∧
    cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 3 = ⟨0, 10, ![0, 0, 6]⟩ ∧
    cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 4 = ⟨3, 4, ![0, 0, 0]⟩ ∧
    cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 5 = ⟨0, 10, ![0, 0, 0]⟩ := by
  have s1 : cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 1 = ⟨1, 6, ![0, 5, 6]⟩ := by
    rw [cvrpRolloutState_succ, cvrpRolloutState_zero]
    change cvrpNextState benchmarkCVRP3 (cvrpInitState benchmarkCVRP3) (0 : Fin 3).succ = _
    rw [cvrpNextState_succ]; ext : 1; · rfl
    · norm_num [cvrpInitState, benchmarkCVRP3]
    · ext j; fin_cases j <;> simp [cvrpInitState, benchmarkCVRP3]
  have s2 : cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 2 = ⟨2, 1, ![0, 0, 6]⟩ := by
    rw [cvrpRolloutState_succ, s1]; ext : 1; · rfl
    · change (6 : ℝ) - (![0, 5, 6] : Fin 3 → ℝ) 1 = 1; norm_num
    · ext j; change Function.update (![0, 5, 6] : Fin 3 → ℝ) 1 0 j = (![0, 0, 6] : Fin 3 → ℝ) j
      fin_cases j <;> simp
  have s3 : cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 3 = ⟨0, 10, ![0, 0, 6]⟩ := by
    rw [cvrpRolloutState_succ, s2]; rfl
  have s4 : cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 4 = ⟨3, 4, ![0, 0, 0]⟩ := by
    rw [cvrpRolloutState_succ, s3]; ext : 1; · rfl
    · change (10 : ℝ) - (![0, 0, 6] : Fin 3 → ℝ) 2 = 4; norm_num
    · ext j; change Function.update (![0, 0, 6] : Fin 3 → ℝ) 2 0 j = (![0, 0, 0] : Fin 3 → ℝ) j
      fin_cases j <;> simp
  exact ⟨s1, s2, s3, s4, by rw [cvrpRolloutState_succ, s4]; rfl⟩

/-- At step `2` of `benchmarkCVRP3Policy` (load `1 < 6`), depot `0` is the unique unmasked
action. -/
theorem cvrpMask_benchmarkCVRP3_step2_iff (a : Fin 4) :
    cvrpMask (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 2) a = false ↔ a = 0 := by
  rw [benchmarkCVRP3_states.2.1]; fin_cases a
  · simp
  · change cvrpMask _ (0 : Fin 3).succ = false ↔ (1 : Fin 4) = 0
    rw [cvrpMask_succ_eq_false_iff]; norm_num
  · change cvrpMask _ (1 : Fin 3).succ = false ↔ (2 : Fin 4) = 0
    rw [cvrpMask_succ_eq_false_iff]; norm_num
  · change cvrpMask _ (2 : Fin 3).succ = false ↔ (3 : Fin 4) = 0
    rw [cvrpMask_succ_eq_false_iff]; norm_num

/-- Multi-trip rollout verification on `benchmarkCVRP3`: all actions are unmasked, step `2` refills
to `10`, step `4` finishes all demands, and step `5` returns to depot `0`. -/
theorem cvrpAllFinished_benchmarkCVRP3_four :
    (∀ t < 5, cvrpMask (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy t)
      (benchmarkCVRP3Policy t) = false) ∧
    cvrpAllFinished (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 2) = false ∧
    (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 3).currentLoad = 10 ∧
    cvrpAllFinished (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 4) = true ∧
    (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy 5).currentNode = 0 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := benchmarkCVRP3_states
  refine ⟨fun t ht ↦ ?_, ?_, ?_, ?_, ?_⟩
  · interval_cases t
    · rw [cvrpRolloutState_zero]; change cvrpMask _ (0 : Fin 3).succ = false
      rw [cvrpMask_succ_eq_false_iff]; norm_num [cvrpInitState, benchmarkCVRP3]
    · rw [s1]; change cvrpMask _ (1 : Fin 3).succ = false; rw [cvrpMask_succ_eq_false_iff]; norm_num
    · exact (cvrpMask_benchmarkCVRP3_step2_iff 0).mpr rfl
    · rw [s3]; change cvrpMask _ (2 : Fin 3).succ = false; rw [cvrpMask_succ_eq_false_iff]; norm_num
    · rw [s4]
      have hfin : cvrpAllFinished ⟨3, 4, (![0, 0, 0] : Fin 3 → ℝ)⟩ = true := by
        rw [cvrpAllFinished_eq_true_iff]; intro i; fin_cases i <;> norm_num
      change cvrpMask _ 0 = false; simp [hfin]
  · rw [s2, cvrpAllFinished_eq_false_iff]; exact ⟨2, by norm_num⟩
  · rw [s3]
  · rw [s4, cvrpAllFinished_eq_true_iff]; intro i; fin_cases i <;> norm_num
  · rw [s5]

/-- Total Euclidean route length of the two-trip `benchmarkCVRP3Policy` rollout equals `20`. -/
theorem sum_cvrpStepCost_benchmarkCVRP3 :
    (∑ t ∈ Finset.range 5,
      cvrpStepCost benchmarkCVRP3 (cvrpRolloutState benchmarkCVRP3 benchmarkCVRP3Policy t)
        (benchmarkCVRP3Policy t)) = 20 := by
  obtain ⟨s1, s2, s3, s4, _⟩ := benchmarkCVRP3_states
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [cvrpRolloutState_zero, s1, s2, s3, s4]; simp only [benchmarkCVRP3Policy]
  have hc0 : cvrpStepCost benchmarkCVRP3 (cvrpInitState benchmarkCVRP3) 1 = 3 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hc1 : cvrpStepCost benchmarkCVRP3 ⟨1, 6, ![0, 5, 6]⟩ 2 = 4 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hc2 : cvrpStepCost benchmarkCVRP3 ⟨2, 1, ![0, 0, 6]⟩ 0 = 5 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hc3 : cvrpStepCost benchmarkCVRP3 ⟨0, 10, ![0, 0, 6]⟩ 3 = 4 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  have hc4 : cvrpStepCost benchmarkCVRP3 ⟨3, 4, ![0, 0, 0]⟩ 0 = 4 :=
    dist_toLp_fin2_eq (by norm_num) (by norm_num)
  rw [hc0, hc1, hc2, hc3, hc4]; norm_num

end PlanarBenchmarks

end Papers.arxiv_2303_13117

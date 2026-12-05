module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Wu, "Learning Deterministic Finite
   Automata from Confidence Oracles", arXiv:2311.10963, https://arxiv.org/abs/2311.10963.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10963.GeometricLemmas

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List

/-!
# The ε-Closure Algorithm and Source-Threshold Counterexamples

Formalizes Definition 2.1 (`main.tex:412-419`), the concrete BFS `ε`-closure algorithm
(`main.tex:432-443`), optimal per-state acceptance labeling (`main.tex:398-399, 1037-1039`), and
counterexamples to the literal threshold schedule of Proposition 1 (`main.tex:458-470, 986`) from
Wilson Wu, "Learning Deterministic Finite Automata from Confidence Oracles" (`arXiv:2311.10963`).

## Main definitions

- `IsEpsClosedLiteral`, `IsEpsClosed`, `IsAdaptiveEpsClosed`: the literal Definition 2.1 formula
  and the repaired one-step transition-closure predicate matching the algorithm.
- `EpsClosureState`, `epsClosureStep`, `epsClosureRun`, `epsClosureFinalState`,
  `EpsClosureState.toDFA`: the BFS queue `ε`-closure algorithm and its learned DFA.
- `literalThreshold`, `offByOneThreshold`, `repairedThreshold`: threshold schedules
  `2 (λ |α|)^{|v|}`, `2 (λ |α|)^{|v|} η`, and `2 (λ |α|)^{|v|+1} η`.

## Main results

- `isEpsClosedLiteral_trivial`: the literal formula of Definition 2.1 holds vacuously for every
  subset `S ⊆ α*` whenever `0 ≤ ε`.
- `langDist_toDFA_le_toDFAWithAccept`: majority-weight per-state labeling is optimal on any fixed
  learned transition topology.
- `prop_one_missing_eta_counterexample`, `prop_one_off_by_one_length_counterexample`: concrete
  disproofs showing that both the missing `η` factor (`main.tex:462`) and the off-by-one exponent
  `|v|` (`main.tex:462, 986`) break Proposition 1.
-/

public section

namespace Papers.arxiv_2311_10963

section DefinitionTwoOne

variable {α : Type*}

/-- Literal formula of Definition 2.1 (`main.tex:412-419`):
`∀ u ∈ S, ∃ v ∈ S, d_Q(u⁻¹ L_Q, v⁻¹ L_Q) ≤ ε`. -/
@[expose]
def IsEpsClosedLiteral (Q : ConfidenceOracle α) (ε : ℝ) (S : Set (List α)) : Prop :=
  ∀ u ∈ S, ∃ v ∈ S,
    langDist Q ((oracleLanguage Q).leftQuotient u) ((oracleLanguage Q).leftQuotient v) ≤ ε

/-- The literal formula of Definition 2.1 is satisfied vacuously by every subset `S ⊆ α*` whenever
`0 ≤ ε` (taking `v = u`). -/
theorem isEpsClosedLiteral_trivial (Q : ConfidenceOracle α) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Set (List α)) : IsEpsClosedLiteral Q ε S := fun u hu ↦
  ⟨u, hu, by rw [langDist_self]; exact hε⟩

/-- Repaired Definition 2.1 (one-step transition `ε`-closure, matching `main.tex:432-443`):
for every `u ∈ S` and symbol `a ∈ α`, there exists `v ∈ S` with
`d_Q((u · a)⁻¹ L_Q, v⁻¹ L_Q) ≤ ε`. -/
@[expose]
def IsEpsClosed (Q : ConfidenceOracle α) (ε : ℝ) (S : Set (List α)) : Prop :=
  ∀ u ∈ S, ∀ a : α, ∃ v ∈ S,
    langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a]))
      ((oracleLanguage Q).leftQuotient v) ≤ ε

/-- Adaptive-threshold transition closure where the tolerance depends on the explored state `u`. -/
@[expose]
def IsAdaptiveEpsClosed (Q : ConfidenceOracle α) (εFn : List α → ℝ) (S : Set (List α)) : Prop :=
  ∀ u ∈ S, ∀ a : α, ∃ v ∈ S,
    langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a]))
      ((oracleLanguage Q).leftQuotient v) ≤ εFn u

/-- Any adaptively `εFn`-closed set whose thresholds on `S` are uniformly bounded by `ε` is
`ε`-closed (`IsEpsClosed`). -/
theorem IsAdaptiveEpsClosed.isEpsClosed {Q : ConfidenceOracle α} {εFn : List α → ℝ} {ε : ℝ}
    {S : Set (List α)} (h : IsAdaptiveEpsClosed Q εFn S) (hle : ∀ u ∈ S, εFn u ≤ ε) :
    IsEpsClosed Q ε S := fun u hu a ↦
  let ⟨v, hv, hd⟩ := h u hu a
  ⟨v, hv, hd.trans (hle u hu)⟩

end DefinitionTwoOne

section AlgorithmDefs

variable {α : Type*}

/-- State of the BFS `ε`-closure algorithm (`main.tex:432-443`). -/
@[ext]
structure EpsClosureState (α : Type*) where
  /-- FIFO queue `S` of discovered access strings. -/
  states : List (List α)
  /-- Number of states from the front of `states` already explored. -/
  explored : ℕ
  /-- Transition function `δ(u, a)` assigned during exploration. -/
  trans : List α → α → List α

/-- Initial state of the `ε`-closure algorithm: `S = [[]]`, `explored = 0`. -/
@[expose, simps]
def EpsClosureState.init : EpsClosureState α where
  states := [[]]
  explored := 0
  trans := fun _ _ ↦ []

/-- Termination predicate: every string in `states` has been explored. -/
@[expose]
def EpsClosureState.isDone (st : EpsClosureState α) : Prop :=
  st.states.length ≤ st.explored

/-- Transition-closure property enabling a finished `EpsClosureState` to define a DFA. -/
@[expose]
def EpsClosureState.IsTransitionClosed (st : EpsClosureState α) : Prop :=
  [] ∈ st.states ∧ ∀ u ∈ st.states, ∀ a : α, st.trans u a ∈ st.states

/-- Minimum-cost element of a list of words under a real-valued objective `f`. -/
noncomputable def argminList (f : List α → ℝ) : List (List α) → List α
  | [] => []
  | [v] => v
  | v :: v' :: vs =>
    by classical
    let best := argminList f (v' :: vs)
    exact if f v ≤ f best then v else best

/-- `argminList f S` belongs to `S` whenever `S` is nonempty. -/
theorem argminList_mem (f : List α → ℝ) {S : List (List α)} (hS : S ≠ []) :
    argminList f S ∈ S := by
  induction S with
  | nil => exact False.elim (hS rfl)
  | cons v rest ih =>
    cases rest with
    | nil => simp [argminList]
    | cons v' vs =>
      have hmem := ih (List.cons_ne_nil v' vs)
      classical
      simp only [argminList]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v hmem

/-- `argminList f S` achieves the minimum of `f` over `S`. -/
theorem argminList_le (f : List α → ℝ) {S : List (List α)} {v : List α} (hv : v ∈ S) :
    f (argminList f S) ≤ f v := by
  induction S with
  | nil => cases hv
  | cons w rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst hv
      simp [argminList]
    | cons w' ws =>
      classical
      simp only [argminList]
      rcases List.mem_cons.mp hv with rfl | hv'
      · split_ifs with hle
        · exact le_rfl
        · exact le_of_not_ge hle
      · have hih := ih hv'
        split_ifs with hle
        · exact hle.trans hih
        · exact hih

/-- One `(u, a)` transition update of the `ε`-closure algorithm (`main.tex:434-441`). -/
@[expose]
noncomputable def epsClosureProcessSymbol (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) : EpsClosureState α :=
  by classical
  let w := u ++ [a]
  let dist : List α → ℝ := fun v ↦
    langDist Q ((oracleLanguage Q).leftQuotient w) ((oracleLanguage Q).leftQuotient v)
  let vStar := argminList dist st.states
  exact if dist vStar ≤ εFn u then
    { st with trans := fun u' a' ↦ if u' = u ∧ a' = a then vStar else st.trans u' a' }
  else
    { st with
      states := st.states ++ [w]
      trans := fun u' a' ↦ if u' = u ∧ a' = a then w else st.trans u' a' }

/-- `epsClosureProcessSymbol` leaves `explored` unchanged. -/
theorem epsClosureProcessSymbol_explored (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) :
    (epsClosureProcessSymbol Q εFn u st a).explored = st.explored := by
  classical
  dsimp only [epsClosureProcessSymbol]
  split_ifs <;> rfl

/-- `epsClosureProcessSymbol` never shrinks the state queue `states`. -/
theorem epsClosureProcessSymbol_states_length_ge (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) :
    st.states.length ≤ (epsClosureProcessSymbol Q εFn u st a).states.length := by
  classical
  dsimp only [epsClosureProcessSymbol]
  split_ifs <;> simp

/-- Existing queue entries at indices `< st.states.length` are preserved by
`epsClosureProcessSymbol`. -/
theorem epsClosureProcessSymbol_getElem_of_lt (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) {j : ℕ} (hj : j < st.states.length) :
    (epsClosureProcessSymbol Q εFn u st a).states[j]'(lt_of_lt_of_le hj
      (epsClosureProcessSymbol_states_length_ge Q εFn u st a)) = st.states[j] := by
  classical
  dsimp only [epsClosureProcessSymbol]
  split_ifs
  · rfl
  · exact List.getElem_append_left hj

/-- State list of `epsClosureProcessSymbol` when the minimum distance is within `εFn u`. -/
theorem epsClosureProcessSymbol_states_of_le (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α)
    (hle :
      let dist : List α → ℝ := fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v)
      dist (argminList dist st.states) ≤ εFn u) :
    (epsClosureProcessSymbol Q εFn u st a).states = st.states := by
  classical
  dsimp only [epsClosureProcessSymbol]
  simp only [hle, ↓reduceIte]

/-- Transition at `(u, a)` of `epsClosureProcessSymbol` when the minimum distance is within
`εFn u`. -/
theorem epsClosureProcessSymbol_trans_of_le_self (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α)
    (hle :
      let dist : List α → ℝ := fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v)
      dist (argminList dist st.states) ≤ εFn u) :
    (epsClosureProcessSymbol Q εFn u st a).trans u a =
      argminList (fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v))
        st.states := by
  classical
  dsimp only [epsClosureProcessSymbol]
  simp only [hle, ↓reduceIte, and_self]

/-- Transitions away from `(u, a)` of `epsClosureProcessSymbol` are unchanged when the minimum
distance is within `εFn u`. -/
theorem epsClosureProcessSymbol_trans_of_le_ne (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) {u' : List α} {a' : α}
    (hne : ¬ (u' = u ∧ a' = a))
    (hle :
      let dist : List α → ℝ := fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v)
      dist (argminList dist st.states) ≤ εFn u) :
    (epsClosureProcessSymbol Q εFn u st a).trans u' a' = st.trans u' a' := by
  classical
  dsimp only [epsClosureProcessSymbol]
  simp only [hle, hne, ↓reduceIte]

/-- State list of `epsClosureProcessSymbol` when the minimum distance exceeds `εFn u`. -/
theorem epsClosureProcessSymbol_states_of_gt (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α)
    (hgt :
      let dist : List α → ℝ := fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v)
      ¬ dist (argminList dist st.states) ≤ εFn u) :
    (epsClosureProcessSymbol Q εFn u st a).states = st.states ++ [u ++ [a]] := by
  classical
  dsimp only [epsClosureProcessSymbol]
  simp only [hgt, ↓reduceIte]

/-- Transition at `(u, a)` of `epsClosureProcessSymbol` when the minimum distance exceeds
`εFn u`. -/
theorem epsClosureProcessSymbol_trans_of_gt_self (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α)
    (hgt :
      let dist : List α → ℝ := fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v)
      ¬ dist (argminList dist st.states) ≤ εFn u) :
    (epsClosureProcessSymbol Q εFn u st a).trans u a = u ++ [a] := by
  classical
  dsimp only [epsClosureProcessSymbol]
  simp only [hgt, ↓reduceIte, and_self]

/-- Transitions away from `(u, a)` of `epsClosureProcessSymbol` are unchanged when the minimum
distance exceeds `εFn u`. -/
theorem epsClosureProcessSymbol_trans_of_gt_ne (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) {u' : List α} {a' : α}
    (hne : ¬ (u' = u ∧ a' = a))
    (hgt :
      let dist : List α → ℝ := fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient (u ++ [a])) ((oracleLanguage Q).leftQuotient v)
      ¬ dist (argminList dist st.states) ≤ εFn u) :
    (epsClosureProcessSymbol Q εFn u st a).trans u' a' = st.trans u' a' := by
  classical
  dsimp only [epsClosureProcessSymbol]
  simp only [hgt, hne, ↓reduceIte]

/-- Process all symbols in `syms` from a single access string `u`. -/
@[expose]
noncomputable def epsClosureProcessSymbols (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (syms : List α) : EpsClosureState α :=
  syms.foldl (epsClosureProcessSymbol Q εFn u) st

/-- Processing an empty symbol list leaves the state unchanged. -/
@[simp]
theorem epsClosureProcessSymbols_nil (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) :
    epsClosureProcessSymbols Q εFn u st [] = st :=
  rfl

/-- Processing `a :: rest` processes `a` and then folds over `rest`. -/
@[simp]
theorem epsClosureProcessSymbols_cons (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (u : List α) (st : EpsClosureState α) (a : α) (rest : List α) :
    epsClosureProcessSymbols Q εFn u st (a :: rest) =
      epsClosureProcessSymbols Q εFn u (epsClosureProcessSymbol Q εFn u st a) rest :=
  rfl

/-- One BFS queue step: pop the next unexplored string `u`, process all symbols in `alphabet`,
and increment `explored`. Acts as the identity once `isDone` holds. -/
@[expose]
noncomputable def epsClosureStep (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) (st : EpsClosureState α) : EpsClosureState α :=
  if h : st.explored < st.states.length then
    let u := st.states[st.explored]
    let st' := epsClosureProcessSymbols Q εFn u st alphabet
    { st' with explored := st.explored + 1 }
  else
    st

/-- Step equation when `st.explored < st.states.length`. -/
theorem epsClosureStep_of_lt (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) {st : EpsClosureState α} (hlt : st.explored < st.states.length) :
    epsClosureStep Q εFn alphabet st =
      { epsClosureProcessSymbols Q εFn st.states[st.explored] st alphabet with
        explored := st.explored + 1 } := by
  simp [epsClosureStep, hlt]

/-- Run `k` iterations of the `ε`-closure BFS loop starting from `S = [[]]`. -/
@[expose]
noncomputable def epsClosureRun (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) (k : ℕ) : EpsClosureState α :=
  (epsClosureStep Q εFn alphabet)^[k] EpsClosureState.init

/-- Existence of a step count `k` at which the `ε`-closure algorithm terminates. -/
@[expose]
def epsClosureTerminates (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) : Prop :=
  ∃ k : ℕ, (epsClosureRun Q εFn alphabet k).isDone

/-- Final state output by the `ε`-closure algorithm upon termination (constructed solely from
`Q`, `εFn`, and `alphabet`). -/
noncomputable def epsClosureFinalState (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) : EpsClosureState α :=
  by classical
  exact if h : epsClosureTerminates Q εFn alphabet then
    epsClosureRun Q εFn alphabet (Nat.find h)
  else
    EpsClosureState.init

/-- Once `isDone` holds, `epsClosureStep` acts as the identity. -/
theorem epsClosureStep_of_isDone (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) {st : EpsClosureState α} (hdone : st.isDone) :
    epsClosureStep Q εFn alphabet st = st := by
  have hnot : ¬ st.explored < st.states.length := not_lt.mpr hdone
  simp [epsClosureStep, hnot]

private lemma epsClosureRun_add_of_isDone (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) {k₁ : ℕ} (hdone : (epsClosureRun Q εFn alphabet k₁).isDone) (d : ℕ) :
    epsClosureRun Q εFn alphabet (k₁ + d) = epsClosureRun Q εFn alphabet k₁ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : epsClosureRun Q εFn alphabet (k₁ + (d + 1)) =
        epsClosureStep Q εFn alphabet (epsClosureRun Q εFn alphabet (k₁ + d)) := by
      simp only [epsClosureRun, ← Nat.add_assoc, Function.iterate_succ_apply']
    rw [hstep, ih, epsClosureStep_of_isDone Q εFn alphabet hdone]

/-- Whenever the `ε`-closure algorithm has terminated by step `k`, `epsClosureFinalState` equals
the state at step `k`. -/
theorem epsClosureFinalState_eq_of_isDone (Q : ConfidenceOracle α) (εFn : List α → ℝ)
    (alphabet : List α) {k : ℕ} (hdone : (epsClosureRun Q εFn alphabet k).isDone) :
    epsClosureFinalState Q εFn alphabet = epsClosureRun Q εFn alphabet k := by
  classical
  have hterm : epsClosureTerminates Q εFn alphabet := ⟨k, hdone⟩
  simp only [epsClosureFinalState, hterm, ↓reduceDIte]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hterm hdone)
  rw [hd, epsClosureRun_add_of_isDone Q εFn alphabet (Nat.find_spec hterm) d]

/-- Word evaluation along the transition function of an `EpsClosureState` starting from `[]`. -/
def stateEval (st : EpsClosureState α) (x : List α) : List α :=
  x.foldl st.trans []

/-- Optimal per-state majority-weight acceptance predicate (`main.tex:398-399, 1037-1039`):
state `u` accepts iff the `π_Q`-mass of positive strings routed to `u` is at least that of
negative strings routed to `u`. -/
@[expose]
def optimalAcceptPred (Q : ConfidenceOracle α) (st : EpsClosureState α) (u : List α) : Prop :=
  oracleMeasure Q ({x : List α | stateEval st x = u} \ langSet (oracleLanguage Q)) ≤
    oracleMeasure Q ({x : List α | stateEval st x = u} ∩ langSet (oracleLanguage Q))

/-- Hypothesis DFA built from a transition-closed `EpsClosureState` with a given acceptance set. -/
@[expose, simps]
def EpsClosureState.toDFAWithAccept (st : EpsClosureState α)
    (hClosed : st.IsTransitionClosed) (acc : Set {w : List α // w ∈ st.states}) :
    DFA α {w : List α // w ∈ st.states} where
  step s a := ⟨st.trans s.1 a, hClosed.2 s.1 s.2 a⟩
  start := ⟨[], hClosed.1⟩
  accept := acc

/-- Hypothesis DFA built from a transition-closed `EpsClosureState` using the optimal oracle-only
majority-weight acceptance labeling `optimalAcceptPred`. -/
@[expose]
def EpsClosureState.toDFA (Q : ConfidenceOracle α) (st : EpsClosureState α)
    (hClosed : st.IsTransitionClosed) : DFA α {w : List α // w ∈ st.states} :=
  st.toDFAWithAccept hClosed {s | optimalAcceptPred Q st s.1}

private lemma toDFAWithAccept_eval_val (st : EpsClosureState α)
    (hClosed : st.IsTransitionClosed) (acc : Set {w : List α // w ∈ st.states}) (x : List α) :
    ((st.toDFAWithAccept hClosed acc).eval x).1 = stateEval st x := by
  have hfrom : ∀ (s : {w : List α // w ∈ st.states}) (y : List α),
      ((st.toDFAWithAccept hClosed acc).evalFrom s y).1 = y.foldl st.trans s.1 := by
    intro s y
    induction y generalizing s with
    | nil => rfl
    | cons a ys ih => exact ih ⟨st.trans s.1 a, hClosed.2 s.1 s.2 a⟩
  exact hfrom ⟨[], hClosed.1⟩ x

private lemma oracleMeasure_iUnion_fintype {ι : Type*} [Fintype ι] {Q : ConfidenceOracle α}
    (hQ : Q.IsSummable) (F : ι → Set (List α))
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    oracleMeasure Q (⋃ i, F i) = ∑ i : ι, oracleMeasure Q (F i) := by
  classical
  have hfin : ∀ s : Finset ι,
      oracleMeasure Q (⋃ i ∈ s, F i) = ∑ i ∈ s, oracleMeasure Q (F i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hunion : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
        ext x; simp
      rw [hunion, oracleMeasure_union_of_disjoint hQ, ih]
      rw [Set.disjoint_left]
      intro x hxa hxU
      simp only [Set.mem_iUnion] at hxU
      rcases hxU with ⟨b, hbs, hxb⟩
      have hab : a ≠ b := fun h ↦ ha (h ▸ hbs)
      exact Set.disjoint_left.mp (hdisj hab) hxa hxb
  have hall : (⋃ i, F i) = ⋃ i ∈ (Finset.univ : Finset ι), F i := by
    ext x; simp
  rw [hall, hfin Finset.univ]

/-- Optimal majority-weight acceptance labeling achieves distance at most that of any other
acceptance set on the same transition topology (`main.tex:398-399, 1037-1039`). -/
theorem langDist_toDFA_le_toDFAWithAccept {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (st : EpsClosureState α) (hClosed : st.IsTransitionClosed)
    (acc : Set {w : List α // w ∈ st.states}) :
    langDist Q (oracleLanguage Q) (st.toDFA Q hClosed).accepts ≤
      langDist Q (oracleLanguage Q) (st.toDFAWithAccept hClosed acc).accepts := by
  classical
  have hM_dist : ∀ (acc' : Set {w : List α // w ∈ st.states}),
      langDist Q (oracleLanguage Q) (st.toDFAWithAccept hClosed acc').accepts =
        ∑ s : {w : List α // w ∈ st.states},
          if s ∈ acc' then
            oracleMeasure Q ({x : List α | stateEval st x = s.1} \ langSet (oracleLanguage Q))
          else
            oracleMeasure Q ({x : List α | stateEval st x = s.1} ∩ langSet (oracleLanguage Q)) := by
    intro acc'
    let M := st.toDFAWithAccept hClosed acc'
    let F : {w : List α // w ∈ st.states} → Set (List α) := fun s ↦
      if s ∈ acc' then
        {x : List α | stateEval st x = s.1} \ langSet (oracleLanguage Q)
      else
        {x : List α | stateEval st x = s.1} ∩ langSet (oracleLanguage Q)
    have hdisj : Pairwise fun s₁ s₂ ↦ Disjoint (F s₁) (F s₂) := by
      intro s₁ s₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 : stateEval st x = s₁.1 := by
        dsimp [F] at hx₁
        split_ifs at hx₁ <;> exact hx₁.1
      have h2 : stateEval st x = s₂.1 := by
        dsimp [F] at hx₂
        split_ifs at hx₂ <;> exact hx₂.1
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hunion : symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts) = ⋃ s, F s := by
      ext x
      have heval : (M.eval x).1 = stateEval st x := toDFAWithAccept_eval_val st hClosed acc' x
      simp only [Set.mem_symmDiff, mem_langSet, DFA.mem_accepts, Set.mem_iUnion]
      constructor
      · intro hx
        refine ⟨M.eval x, ?_⟩
        dsimp only [F]
        split_ifs with hacc
        · rcases hx with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact False.elim (hnot hacc)
          · exact ⟨heval.symm, hnot⟩
        · rcases hx with ⟨hQmem, _⟩ | ⟨hmem, _⟩
          · exact ⟨heval.symm, hQmem⟩
          · exact False.elim (hacc hmem)
      · rintro ⟨s, hs⟩
        dsimp only [F] at hs
        split_ifs at hs with hacc
        · have heq : M.eval x = s := Subtype.ext (heval.trans hs.1)
          exact Or.inr ⟨heq ▸ hacc, hs.2⟩
        · have heq : M.eval x = s := Subtype.ext (heval.trans hs.1)
          exact Or.inl ⟨hs.2, heq ▸ hacc⟩
    rw [langDist_eq_oracleMeasure, hunion, oracleMeasure_iUnion_fintype hQ F hdisj]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [F]
    split_ifs <;> rfl
  rw [EpsClosureState.toDFA, hM_dist, hM_dist]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hopt : optimalAcceptPred Q st s.1
  · by_cases hacc : s ∈ acc
    · simp [hopt, hacc]
    · simp only [Set.mem_ofPred_eq, hopt, ↓reduceIte, hacc]
      exact hopt
  · by_cases hacc : s ∈ acc
    · simp only [Set.mem_ofPred_eq, hopt, ↓reduceIte, hacc]
      exact le_of_not_ge hopt
    · simp [hopt, hacc]

/-- Literal threshold formula from Proposition 1 (`main.tex:462`, missing `η` and with `|v|`). -/
@[expose]
def literalThreshold [Fintype α] (lam : ℝ) (u : List α) : ℝ :=
  2 * (lam * (Fintype.card α : ℝ)) ^ u.length

/-- Threshold formula with `η` restored but off-by-one exponent `|v|` (`main.tex:986`). -/
@[expose]
def offByOneThreshold [Fintype α] (lam η : ℝ) (u : List α) : ℝ :=
  2 * (lam * (Fintype.card α : ℝ)) ^ u.length * η

/-- Repaired threshold formula matching Lemma 1 on the candidate string `u · a` of length `|u| + 1`:
`ε(u) = 2 (λ |α|)^{|u| + 1} η`. -/
@[expose]
def repairedThreshold [Fintype α] (lam η : ℝ) (u : List α) : ℝ :=
  2 * (lam * (Fintype.card α : ℝ)) ^ (u.length + 1) * η

/-- Expression for `repairedThreshold` in terms of the length of the extended string `u ++ [a]`. -/
theorem repairedThreshold_eq_append [Fintype α] (lam η : ℝ) (u : List α) (a : α) :
    repairedThreshold lam η u = 2 * (lam * (Fintype.card α : ℝ)) ^ (u ++ [a]).length * η := by
  simp [repairedThreshold]

/-- Nonnegativity of `repairedThreshold` when `0 ≤ λ` and `0 ≤ η`. -/
theorem repairedThreshold_nonneg [Fintype α] {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η)
    (u : List α) : 0 ≤ repairedThreshold lam η u := by
  dsimp only [repairedThreshold]
  have hcard : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg hlam hcard) _)) hη

/-- Monotonicity of `repairedThreshold` in the length bound `|u| + 1 ≤ n`. -/
theorem repairedThreshold_le_of_len_le [Fintype α] [Nonempty α] {lam η : ℝ}
    (hlam : 1 ≤ lam) (hη : 0 ≤ η) {u : List α} {n : ℕ} (hlen : u.length + 1 ≤ n) :
    repairedThreshold lam η u ≤ 2 * (lam * (Fintype.card α : ℝ)) ^ n * η := by
  dsimp only [repairedThreshold]
  have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hbase : 1 ≤ lam * (Fintype.card α : ℝ) := by nlinarith
  have hpow : (lam * (Fintype.card α : ℝ)) ^ (u.length + 1) ≤
      (lam * (Fintype.card α : ℝ)) ^ n :=
    pow_le_pow_right₀ hbase hlen
  nlinarith

end AlgorithmDefs

section PropositionOneCounterexamples

/-- **Counterexample 1 to Proposition 1 (`main.tex:458-470`, missing `η` factor)**:
with literal `ε = 2 (λ |α|)^{|v|}`, `λ = 3 > 1`, `α = Fin 1`, `η = 0`, and the 2-state
even-length parity language `L_Q`, we have `d_Q(A*, L_Q) = 0 = η`, yet the algorithm halts at a
1-state DFA whose distance from `L_Q` is strictly positive, violating `d_Q(Â, L_Q) ≤ C · η` for
every real constant `C`. -/
theorem prop_one_missing_eta_counterexample :
    ∃ (Q : ConfidenceOracle (Fin 1)) (Astar : DFA (Fin 1) (Fin 2)),
      IsGeometricOracle Q 3 ∧
      langDist Q (oracleLanguage Q) Astar.accepts ≤ 0 ∧
      ∃ (hClosed : (epsClosureFinalState Q (literalThreshold 3) [0]).IsTransitionClosed),
        (epsClosureFinalState Q (literalThreshold 3) [0]).states.length = 1 ∧
        ∀ C : ℝ, ¬ (langDist Q (oracleLanguage Q)
          ((epsClosureFinalState Q (literalThreshold 3) [0]).toDFA Q hClosed).accepts ≤ C * 0) := by
  let Leven : Language (Fin 1) := {x : List (Fin 1) | Even x.length}
  let Q : ConfidenceOracle (Fin 1) := mkGeometricOracle Leven 3 (by norm_num)
  have hgeom : IsGeometricOracle Q 3 := mkGeometricOracle_isGeometric Leven (by norm_num)
  have hQ : Q.IsSummable := hgeom.isSummable (by norm_num)
  have hLQ : oracleLanguage Q = Leven := oracleLanguage_mkGeometricOracle Leven (by norm_num)
  let Astar : DFA (Fin 1) (Fin 2) :=
    { step := fun q _ ↦ if q = 0 then (1 : Fin 2) else (0 : Fin 2)
      start := 0
      accept := {(0 : Fin 2)} }
  have hAstar_acc : Astar.accepts = Leven := by
    have heval : ∀ x : List (Fin 1), Astar.eval x = 0 ↔ Even x.length := by
      intro x
      induction x using List.reverseRecOn with
      | nil => simp [DFA.eval_nil, Astar]
      | append_singleton xs c ih =>
        rw [DFA.eval_append_singleton, List.length_append, List.length_singleton]
        by_cases hx : Astar.eval xs = 0
        · have hev : Even xs.length := ih.mp hx
          have hnot : ¬ Even (xs.length + 1) := by
            rcases hev with ⟨k, hk⟩
            intro ⟨m, hm⟩
            omega
          simp [Astar, hx, hnot]
        · have h1 : Astar.eval xs = 1 := by omega
          have hodd : ¬ Even xs.length := fun h ↦ hx (ih.mpr h)
          have hev : Even (xs.length + 1) := by
            rw [Nat.not_even_iff_odd] at hodd
            rcases hodd with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
          simp [Astar, h1, hev]
    ext x
    change x ∈ Astar.accepts ↔ Even x.length
    simp [DFA.mem_accepts, Astar, heval]
  have hstep1 : epsClosureRun Q (literalThreshold 3) [0] 1 =
      { states := [[]], explored := 1, trans := fun _ _ ↦ [] } := by
    have hd_le : langDist Q ((oracleLanguage Q).leftQuotient [0]) (oracleLanguage Q) ≤
        literalThreshold 3 ([] : List (Fin 1)) := by
      have htot := langDist_le_oracleMeasure_univ hQ
        ((oracleLanguage Q).leftQuotient [0]) (oracleLanguage Q)
      rw [geom_oracleMeasure_univ hgeom (by norm_num)] at htot
      have hthr : literalThreshold (α := Fin 1) 3 ([] : List (Fin 1)) = 2 := by
        simp [literalThreshold]
      linarith
    simp [epsClosureRun, epsClosureStep, epsClosureProcessSymbols, epsClosureProcessSymbol,
      EpsClosureState.init, argminList, hd_le]
  have hdone1 : (epsClosureRun Q (literalThreshold 3) [0] 1).isDone := by
    rw [hstep1]; simp [EpsClosureState.isDone]
  have hfinal : epsClosureFinalState Q (literalThreshold 3) [0] =
      epsClosureRun Q (literalThreshold 3) [0] 1 :=
    epsClosureFinalState_eq_of_isDone Q (literalThreshold 3) [0] hdone1
  have hstates : (epsClosureFinalState Q (literalThreshold 3) [0]).states = [[]] := by
    rw [hfinal, hstep1]
  have hClosed : (epsClosureFinalState Q (literalThreshold 3) [0]).IsTransitionClosed := by
    rw [hfinal, hstep1]
    refine ⟨by simp, ?_⟩
    intro u hu a
    simp
  refine ⟨Q, Astar, hgeom, by rw [hLQ, hAstar_acc, langDist_self], hClosed, ?_, ?_⟩
  · rw [hstates]; rfl
  · intro C hle
    rw [mul_zero] at hle
    let Mhat := (epsClosureFinalState Q (literalThreshold 3) [0]).toDFA Q hClosed
    have hconst : ∀ x : List (Fin 1), Mhat.eval x = Mhat.start := by
      intro x
      apply Subtype.ext
      have hmem : (Mhat.eval x).1 ∈ [[]] := hstates ▸ (Mhat.eval x).2
      simp only [List.mem_singleton] at hmem
      exact hmem
    have hpos : 0 < langDist Q (oracleLanguage Q) Mhat.accepts := by
      by_cases hacc : Mhat.start ∈ Mhat.accept
      · have hmem : ([0] : List (Fin 1)) ∈
            symmDiff (langSet (oracleLanguage Q)) (langSet Mhat.accepts) := by
          refine Or.inr ⟨?_, ?_⟩
          · rw [mem_langSet, DFA.mem_accepts, hconst [0]]
            exact hacc
          · rw [mem_langSet, hLQ]
            change ¬ Even ([0] : List (Fin 1)).length
            decide
        have h1 : |Q.score [0]| ≤ langDist Q (oracleLanguage Q) Mhat.accepts :=
          abs_score_le_oracleMeasure hQ hmem
        have h2 : |Q.score [0]| = 3⁻¹ := by simp [hgeom [0]]
        linarith
      · have hmem : ([] : List (Fin 1)) ∈
            symmDiff (langSet (oracleLanguage Q)) (langSet Mhat.accepts) := by
          refine Or.inl ⟨?_, ?_⟩
          · rw [mem_langSet, hLQ]
            change Even ([] : List (Fin 1)).length
            decide
          · rw [mem_langSet, DFA.mem_accepts, hconst []]
            exact hacc
        have h1 : |Q.score []| ≤ langDist Q (oracleLanguage Q) Mhat.accepts :=
          abs_score_le_oracleMeasure hQ hmem
        have h2 : |Q.score []| = 1 := by simp [hgeom []]
        linarith
    linarith

/-- **Counterexample 2 to Proposition 1 (`main.tex:458-470, 986`, off-by-one exponent `|v|`)**:
even after restoring `η`, setting `ε = 2 (λ |α|)^{|v|} η` with `λ = 3`, `α = Fin 1`, `η = 1/3`,
1-state DFA `A*` accepting `α*`, and `L_Q = α* \ {[0]}` (`d_Q(L_Q, A*) = 1/3 = η`), exploring
`v = []` gives `d_Q([0]⁻¹ L_Q, []⁻¹ L_Q) = 4/3 > 2/3 = ε`, so the algorithm adds `[0]` and learns
a 2-state DFA violating `|Â| ≤ |A*| = 1`. -/
theorem prop_one_off_by_one_length_counterexample :
    ∃ (Q : ConfidenceOracle (Fin 1)) (Astar : DFA (Fin 1) (Fin 1)),
      IsGeometricOracle Q 3 ∧
      langDist Q (oracleLanguage Q) Astar.accepts ≤ (1 / 3 : ℝ) ∧
      Fintype.card (Fin 1) <
        (epsClosureFinalState Q (offByOneThreshold 3 (1 / 3)) [0]).states.length := by
  let Lq : Language (Fin 1) := {x : List (Fin 1) | x ≠ [0]}
  let Q : ConfidenceOracle (Fin 1) := mkGeometricOracle Lq 3 (by norm_num)
  have hgeom : IsGeometricOracle Q 3 := mkGeometricOracle_isGeometric Lq (by norm_num)
  have hLQ : oracleLanguage Q = Lq := oracleLanguage_mkGeometricOracle Lq (by norm_num)
  have hmem_Lq : ∀ x : List (Fin 1), x ∈ Lq ↔ x ≠ [0] := fun _ ↦ Iff.rfl
  let Astar : DFA (Fin 1) (Fin 1) :=
    { step := fun _ _ ↦ 0
      start := 0
      accept := Set.univ }
  have hAstar_dist : langDist Q (oracleLanguage Q) Astar.accepts ≤ (1 / 3 : ℝ) := by
    have hset : symmDiff (langSet (oracleLanguage Q)) (langSet Astar.accepts) =
        {([0] : List (Fin 1))} := by
      ext x
      have hA : x ∈ Astar.accepts := by simp [DFA.mem_accepts, Astar]
      simp [Set.mem_symmDiff, hLQ, hmem_Lq, hA]
    rw [langDist_eq_oracleMeasure, hset]
    have hfin : ({([0] : List (Fin 1))} : Set (List (Fin 1))) =
        (({[0]} : Finset (List (Fin 1))) : Set (List (Fin 1))) := by simp
    rw [hfin, oracleMeasure_finset]
    simp [hgeom [0]]
  have hd0 : langDist Q ((oracleLanguage Q).leftQuotient [0])
      ((oracleLanguage Q).leftQuotient []) = 4 / 3 := by
    have hset : symmDiff (langSet ((oracleLanguage Q).leftQuotient [0]))
        (langSet ((oracleLanguage Q).leftQuotient [])) =
        (({[], [0]} : Finset (List (Fin 1))) : Set (List (Fin 1))) := by
      ext x
      rw [Set.mem_symmDiff, mem_langSet, mem_langSet, Language.mem_leftQuotient,
        Language.mem_leftQuotient, hLQ, hmem_Lq, hmem_Lq, List.nil_append]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · right; exact Classical.not_not.mp h2
        · left
          have h0 : [0] ++ x = [0] := Classical.not_not.mp h2
          simpa using h0
      · rintro (rfl | rfl)
        · right; exact ⟨by simp, by simp⟩
        · left; exact ⟨by simp, by simp⟩
    rw [langDist_eq_oracleMeasure, hset, oracleMeasure_finset, Finset.sum_pair (by decide)]
    simp [hgeom [], hgeom [0]]
    norm_num
  have hnot_le0 : ¬ (langDist Q ((oracleLanguage Q).leftQuotient [0]) (oracleLanguage Q) ≤
      offByOneThreshold 3 (3⁻¹ : ℝ) ([] : List (Fin 1))) := by
    rw [Language.leftQuotient_nil] at hd0
    rw [hd0]
    simp only [offByOneThreshold, List.length_nil, pow_zero, mul_one]
    norm_num
  have hd1 : langDist Q ((oracleLanguage Q).leftQuotient [0, 0])
      ((oracleLanguage Q).leftQuotient []) = 1 / 3 := by
    have hset : symmDiff (langSet ((oracleLanguage Q).leftQuotient [0, 0]))
        (langSet ((oracleLanguage Q).leftQuotient [])) =
        (({[0]} : Finset (List (Fin 1))) : Set (List (Fin 1))) := by
      ext x
      rw [Set.mem_symmDiff, mem_langSet, mem_langSet, Language.mem_leftQuotient,
        Language.mem_leftQuotient, hLQ, hmem_Lq, hmem_Lq, List.nil_append]
      simp only [Finset.mem_coe, Finset.mem_singleton]
      constructor
      · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact Classical.not_not.mp h2
        · exfalso
          have hlen := congrArg List.length (Classical.not_not.mp h2)
          simp at hlen
      · rintro rfl
        left
        exact ⟨by decide, by simp⟩
    rw [langDist_eq_oracleMeasure, hset, oracleMeasure_finset]
    simp [hgeom [0]]
  have hstep1 : epsClosureRun Q (offByOneThreshold 3 (1 / 3)) [0] 1 =
      { states := [[], [0]]
        explored := 1
        trans := fun u a ↦ if u = [] ∧ a = 0 then [0] else [] } := by
    simp [epsClosureRun, epsClosureStep, epsClosureProcessSymbols, epsClosureProcessSymbol,
      EpsClosureState.init, argminList, hnot_le0]
  have hmin_le : langDist Q ((oracleLanguage Q).leftQuotient ([0, 0] : List (Fin 1)))
      ((oracleLanguage Q).leftQuotient (argminList (fun v ↦
        langDist Q ((oracleLanguage Q).leftQuotient ([0, 0] : List (Fin 1)))
          ((oracleLanguage Q).leftQuotient v)) [[], [0]])) ≤
      offByOneThreshold (α := Fin 1) 3 (3⁻¹ : ℝ) ([0] : List (Fin 1)) := by
    have h1 := argminList_le (fun v ↦ langDist Q ((oracleLanguage Q).leftQuotient [0, 0])
      ((oracleLanguage Q).leftQuotient v)) (S := [[], [0]]) (v := []) (by simp)
    have hthr : offByOneThreshold (α := Fin 1) 3 (3⁻¹ : ℝ) ([0] : List (Fin 1)) = 2 := by
      simp [offByOneThreshold]
    linarith
  have hstep2_states : (epsClosureRun Q (offByOneThreshold 3 (1 / 3)) [0] 2).states = [[], [0]] ∧
      (epsClosureRun Q (offByOneThreshold 3 (1 / 3)) [0] 2).explored = 2 := by
    have h2 : epsClosureRun Q (offByOneThreshold 3 (1 / 3)) [0] 2 =
        epsClosureStep Q (offByOneThreshold 3 (1 / 3)) [0]
          (epsClosureRun Q (offByOneThreshold 3 (1 / 3)) [0] 1) := rfl
    rw [h2, hstep1]
    simp only [epsClosureStep, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.one_lt_ofNat, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      epsClosureProcessSymbols, List.foldl_cons, List.foldl_nil, epsClosureProcessSymbol,
      List.cons_append, List.nil_append, one_div]
    simp [hmin_le]
  have hdone2 : (epsClosureRun Q (offByOneThreshold 3 (1 / 3)) [0] 2).isDone := by
    rw [EpsClosureState.isDone, hstep2_states.1, hstep2_states.2]
    simp
  have hfinal := epsClosureFinalState_eq_of_isDone Q (offByOneThreshold 3 (1 / 3)) [0] hdone2
  refine ⟨Q, Astar, hgeom, hAstar_dist, ?_⟩
  rw [hfinal, hstep2_states.1]
  simp

end PropositionOneCounterexamples

end Papers.arxiv_2311_10963

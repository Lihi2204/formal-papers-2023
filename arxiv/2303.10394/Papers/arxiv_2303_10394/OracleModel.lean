module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.Characterization

import Mathlib.Data.Fintype.Card

/-!
# Oracle-Assisted Mobile-Agent Execution Model (`arXiv:2303.10394`, Section 3)

Shared oracle-assisted mobile-agent semantics used by both the positive yes/no oracle result
(Theorem 3.1 in `UniversalOracle.lean`) and the negative algorithmic-input impossibility results
(Theorem 3.2 and Section 4 in `Impossibility.lean`) of Andrzej Pelc,
*"Explorable families of graphs"* (`arXiv:2303.10394`):

* **Observation histories & actions**: `OracleEvent`, `OracleHistory`, `OracleAction`, `OracleAlg`.
* **Execution semantics**: `OracleExecState`, `runOracleStep`, `runOracle`, `ExploresGraphOracle`.
* **View-and-oracle indistinguishability (`runOracle_eq_of_view_and_oracle_agree`)**: two runs
  with identical depth-`(k + 1)` truncated views and agreeing oracle answers on all queries issued
  during the first `t` steps (with walk length `≤ k`) produce identical histories, halting status,
  walks, and query lists.
* **Stateful oracle machines**: `OracleMachine` with `stateOf`, `toAlg`, and step lemmas.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-- Events recorded in an oracle-assisted mobile agent's observation history. -/
inductive OracleEvent (A : Type*) where
  /-- The agent traversed an edge, entering the destination vertex of degree `newDeg` via port
  `entryPort`. -/
  | moved (entryPort newDeg : ℕ) : OracleEvent A
  /-- The agent received answer `ans` from its oracle. -/
  | answered (ans : A) : OracleEvent A
  deriving DecidableEq

/-- Chronological observation history of an oracle-assisted mobile agent. -/
structure OracleHistory (A : Type*) where
  /-- Degree of the starting vertex. -/
  initDeg : ℕ
  /-- Chronological list of graph-move and oracle-answer events. -/
  events : List (OracleEvent A)
  deriving DecidableEq

namespace OracleHistory

/-- Degree of the vertex currently occupied according to `h`. -/
@[expose] def currentDeg {A : Type*} (h : OracleHistory A) : ℕ :=
  h.events.foldl (fun d ev => match ev with | .moved _ d' => d' | .answered _ => d) h.initDeg

/-- Append a graph-move observation to `h`. -/
@[expose] def pushMove {A : Type*} (h : OracleHistory A) (entryPort newDeg : ℕ) :
    OracleHistory A :=
  ⟨h.initDeg, h.events ++ [.moved entryPort newDeg]⟩

/-- Append an oracle-answer observation to `h`. -/
@[expose] def pushAnswer {A : Type*} (h : OracleHistory A) (ans : A) : OracleHistory A :=
  ⟨h.initDeg, h.events ++ [.answered ans]⟩

/-- Current degree after a graph move equals the arrived vertex's degree. -/
@[simp]
theorem currentDeg_pushMove {A : Type*} (h : OracleHistory A) (q d : ℕ) :
    (h.pushMove q d).currentDeg = d := by
  simp [currentDeg, pushMove, List.foldl_append]

/-- Current degree is unchanged by receiving an oracle answer. -/
@[simp]
theorem currentDeg_pushAnswer {A : Type*} (h : OracleHistory A) (ans : A) :
    (h.pushAnswer ans).currentDeg = h.currentDeg := by
  simp [currentDeg, pushAnswer, List.foldl_append]

end OracleHistory

/-- Action chosen by an oracle-assisted mobile agent at a node of degree `d`. -/
inductive OracleAction (Q : Type*) (d : ℕ) where
  /-- Terminate exploration. -/
  | halt : OracleAction Q d
  /-- Traverse outgoing port `p`. -/
  | move (p : Fin d) : OracleAction Q d
  /-- Query the oracle with `q`. -/
  | ask (q : Q) : OracleAction Q d

/-- Deterministic oracle-assisted exploration algorithm: maps each observation history to an
action (`halt`, `move`, or `ask`). -/
@[expose] def OracleAlg (Q A : Type*) : Type _ :=
  (h : OracleHistory A) → OracleAction Q h.currentDeg

/-- Execution state of an oracle-assisted mobile agent on a graph with vertex type `V`. -/
structure OracleExecState (V Q A : Type*) where
  /-- Current vertex. -/
  pos : V
  /-- Observation history accumulated so far. -/
  history : OracleHistory A
  /-- Whether the agent has halted. -/
  halted : Bool
  /-- Vertices visited so far (head is `pos`). -/
  visited : List V
  /-- Port-coded walk from the starting vertex to `pos`. -/
  walk : List (ℕ × ℕ)
  /-- Chronological list of oracle queries issued so far. -/
  queries : List Q

section OracleExecution

variable {V Q A : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Single execution step of an oracle-assisted mobile agent. -/
def runOracleStep (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    (st : OracleExecState V Q A) : OracleExecState V Q A :=
  if st.halted then st
  else
    match alg st.history with
    | .halt => { st with halted := true }
    | .move p =>
      if hp : p.val < G.degree st.pos then
        let w := stepVertex N st.pos ⟨p.val, hp⟩
        let q := (entryPort N st.pos ⟨p.val, hp⟩).val
        { pos := w
          history := st.history.pushMove q (G.degree w)
          halted := false
          visited := w :: st.visited
          walk := st.walk ++ [(p.val, q)]
          queries := st.queries }
      else { st with halted := true }
    | .ask query =>
      { st with
        history := st.history.pushAnswer (oracle query)
        queries := st.queries ++ [query] }

/-- `runOracleStep` is a no-op once halted. -/
theorem runOracleStep_of_halted (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    {st : OracleExecState V Q A} (hh : st.halted = true) :
    runOracleStep N oracle alg st = st := by
  dsimp only [runOracleStep]
  simp [hh]

/-- `runOracleStep` halts on action `.halt`. -/
theorem runOracleStep_of_halt (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    {st : OracleExecState V Q A} (hh : st.halted = false) (ha : alg st.history = .halt) :
    runOracleStep N oracle alg st = { st with halted := true } := by
  dsimp only [runOracleStep]
  simp [hh, ha]

/-- `runOracleStep` traverses port `p` on action `.move p`. -/
theorem runOracleStep_of_move (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    {st : OracleExecState V Q A} (hh : st.halted = false)
    {p : Fin st.history.currentDeg} (ha : alg st.history = .move p)
    (hp : p.val < G.degree st.pos) :
    runOracleStep N oracle alg st =
      let w := stepVertex N st.pos ⟨p.val, hp⟩
      let q := (entryPort N st.pos ⟨p.val, hp⟩).val
      { pos := w
        history := st.history.pushMove q (G.degree w)
        halted := false
        visited := w :: st.visited
        walk := st.walk ++ [(p.val, q)]
        queries := st.queries } := by
  dsimp only [runOracleStep]
  simp [hh, ha, hp]

/-- `runOracleStep` queries `oracle` on action `.ask query`. -/
theorem runOracleStep_of_ask (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    {st : OracleExecState V Q A} (hh : st.halted = false)
    {query : Q} (ha : alg st.history = .ask query) :
    runOracleStep N oracle alg st =
      { st with
        history := st.history.pushAnswer (oracle query)
        queries := st.queries ++ [query] } := by
  dsimp only [runOracleStep]
  simp [hh, ha]

/-- State of an oracle-assisted mobile agent after `t` steps starting from `v`. -/
def runOracle (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A) (v : V) :
    ℕ → OracleExecState V Q A
  | 0 =>
    { pos := v
      history := ⟨G.degree v, []⟩
      halted := false
      visited := [v]
      walk := []
      queries := [] }
  | t + 1 => runOracleStep N oracle alg (runOracle N oracle alg v t)

/-- Execution state at step `0`. -/
@[simp]
theorem runOracle_zero (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A) (v : V) :
    runOracle N oracle alg v 0 =
      { pos := v
        history := ⟨G.degree v, []⟩
        halted := false
        visited := [v]
        walk := []
        queries := [] } := by
  rfl

/-- Execution state recurrence for step `t + 1`. -/
theorem runOracle_succ (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A) (v : V)
    (t : ℕ) :
    runOracle N oracle alg v (t + 1) = runOracleStep N oracle alg (runOracle N oracle alg v t) := by
  rfl

/-- Key invariants of `runOracle` at every step `t`. -/
theorem runOracle_invariants (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    (v : V) (t : ℕ) :
    let st := runOracle N oracle alg v t
    st.history.currentDeg = G.degree st.pos ∧
    followWalk N v st.walk = some st.pos ∧
    st.visited.length = st.walk.length + 1 ∧
    st.pos ∈ st.visited := by
  induction t with
  | zero =>
    have hpos : (runOracle N oracle alg v 0).pos = v := by simp [runOracle_zero]
    refine ⟨?_, ?_, by simp [runOracle_zero], by simp [runOracle_zero]⟩
    · change G.degree v = G.degree (runOracle N oracle alg v 0).pos
      exact congrArg (fun x => G.degree x) hpos.symm
    · rw [runOracle_zero]
      exact followWalk_nil N v
  | succ t ih =>
    rcases ih with ⟨hdeg, hfw, hvisLen, hposMem⟩
    rw [runOracle_succ]
    cases hh : (runOracle N oracle alg v t).halted
    · cases ha : alg (runOracle N oracle alg v t).history with
      | halt =>
        rw [runOracleStep_of_halt N oracle alg hh ha]
        exact ⟨hdeg, hfw, hvisLen, hposMem⟩
      | move p =>
        have hp : p.val < G.degree (runOracle N oracle alg v t).pos := hdeg ▸ p.isLt
        rw [runOracleStep_of_move N oracle alg hh ha hp]
        refine ⟨by simp, ?_, by simp [hvisLen], List.mem_cons_self⟩
        rw [followWalk_concat_iff]
        exact ⟨_, hfw, hp, rfl, rfl⟩
      | ask query =>
        rw [runOracleStep_of_ask N oracle alg hh ha]
        exact ⟨by simp [hdeg], hfw, hvisLen, hposMem⟩
    · rw [runOracleStep_of_halted N oracle alg hh]
      exact ⟨hdeg, hfw, hvisLen, hposMem⟩

/-- Current recorded degree matches the actual graph degree of `pos`. -/
theorem runOracle_currentDeg (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    (v : V) (t : ℕ) :
    (runOracle N oracle alg v t).history.currentDeg =
      G.degree (runOracle N oracle alg v t).pos :=
  (runOracle_invariants N oracle alg v t).1

/-- Current vertex is always in `visited`. -/
theorem runOracle_pos_mem_visited (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    (v : V) (t : ℕ) :
    (runOracle N oracle alg v t).pos ∈ (runOracle N oracle alg v t).visited :=
  (runOracle_invariants N oracle alg v t).2.2.2

/-- Once halted, `runOracle` stays unchanged at all later steps. -/
theorem runOracle_eq_of_halted (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    (v : V) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hh : (runOracle N oracle alg v t₁).halted = true) :
    runOracle N oracle alg v t₂ = runOracle N oracle alg v t₁ := by
  induction hle with
  | refl => rfl
  | @step m _ ih =>
    rw [runOracle_succ, ih, runOracleStep_of_halted N oracle alg hh]

/-- Visited vertices, walk length, and issued queries are monotone in the step index. -/
theorem runOracle_mono (N : PortNumbering G) (oracle : Q → A) (alg : OracleAlg Q A)
    (v : V) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (∀ w ∈ (runOracle N oracle alg v t₁).visited, w ∈ (runOracle N oracle alg v t₂).visited) ∧
    (runOracle N oracle alg v t₁).walk.length ≤ (runOracle N oracle alg v t₂).walk.length ∧
    (∀ q ∈ (runOracle N oracle alg v t₁).queries, q ∈ (runOracle N oracle alg v t₂).queries) := by
  induction hle with
  | refl => exact ⟨fun _ h => h, le_rfl, fun _ h => h⟩
  | @step m _ ih =>
    rcases ih with ⟨hvis, hwalk, hq⟩
    rw [runOracle_succ]
    cases hh : (runOracle N oracle alg v m).halted
    · cases ha : alg (runOracle N oracle alg v m).history with
      | halt =>
        rw [runOracleStep_of_halt N oracle alg hh ha]
        exact ⟨hvis, hwalk, hq⟩
      | move p =>
        have hp : p.val < G.degree (runOracle N oracle alg v m).pos :=
          runOracle_currentDeg N oracle alg v m ▸ p.isLt
        rw [runOracleStep_of_move N oracle alg hh ha hp]
        exact ⟨fun w hw => List.mem_cons_of_mem _ (hvis w hw),
          by simp only [List.length_append, List.length_singleton]; omega, hq⟩
      | ask query =>
        rw [runOracleStep_of_ask N oracle alg hh ha]
        exact ⟨hvis, hwalk, fun x hx => List.mem_append_left _ (hq x hx)⟩
    · rw [runOracleStep_of_halted N oracle alg hh]
      exact ⟨hvis, hwalk, hq⟩

/-- If an oracle agent visits all vertices of a finite graph by step `t`, then
`Fintype.card V ≤ (runOracle ... t).walk.length + 1`. -/
theorem card_le_of_oracle_visited_all [Fintype V] (N : PortNumbering G) (oracle : Q → A)
    (alg : OracleAlg Q A) (v : V) (t : ℕ)
    (hall : ∀ w : V, w ∈ (runOracle N oracle alg v t).visited) :
    Fintype.card V ≤ (runOracle N oracle alg v t).walk.length + 1 := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆ (runOracle N oracle alg v t).visited.toFinset :=
    fun w _ => List.mem_toFinset.2 (hall w)
  have hlen := (runOracle_invariants N oracle alg v t).2.2.1
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ (runOracle N oracle alg v t).visited.toFinset.card := Finset.card_le_card hsub
    _ ≤ (runOracle N oracle alg v t).visited.length := List.toFinset_card_le _
    _ = (runOracle N oracle alg v t).walk.length + 1 := hlen

/-- **View-and-oracle indistinguishability lemma**: if `(N₁, v₁)` and `(N₂, v₂)` have the same
depth-`(k + 1)` truncated view, the agent traverses at most `k` edges during the first `t` steps
in `(N₁, O₁)`, and `O₁` agrees with `O₂` on all queries issued during those `t` steps, then the
agent's history, halting status, walk, and queries coincide through step `t`. -/
theorem runOracle_eq_of_view_and_oracle_agree {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {O₁ O₂ : Q → A} (alg : OracleAlg Q A) {v₁ : V₁} {v₂ : V₂} {k t : ℕ}
    (htv : truncatedView N₁ v₁ (k + 1) = truncatedView N₂ v₂ (k + 1))
    (hwalkLe : (runOracle N₁ O₁ alg v₁ t).walk.length ≤ k)
    (hOracle : ∀ q ∈ (runOracle N₁ O₁ alg v₁ t).queries, O₁ q = O₂ q) :
    (runOracle N₁ O₁ alg v₁ t).history = (runOracle N₂ O₂ alg v₂ t).history ∧
    (runOracle N₁ O₁ alg v₁ t).halted = (runOracle N₂ O₂ alg v₂ t).halted ∧
    (runOracle N₁ O₁ alg v₁ t).walk = (runOracle N₂ O₂ alg v₂ t).walk ∧
    (runOracle N₁ O₁ alg v₁ t).queries = (runOracle N₂ O₂ alg v₂ t).queries := by
  have hstrong : ∀ s ≤ t,
      (runOracle N₁ O₁ alg v₁ s).history = (runOracle N₂ O₂ alg v₂ s).history ∧
      (runOracle N₁ O₁ alg v₁ s).halted = (runOracle N₂ O₂ alg v₂ s).halted ∧
      (runOracle N₁ O₁ alg v₁ s).walk = (runOracle N₂ O₂ alg v₂ s).walk ∧
      (runOracle N₁ O₁ alg v₁ s).queries = (runOracle N₂ O₂ alg v₂ s).queries := by
    intro s
    induction s with
    | zero =>
      intro _
      have hdeg : G₁.degree v₁ = G₂.degree v₂ :=
        (degree_and_entryPort_eq_of_truncatedView_eq htv (w := []) (by simp)
          (followWalk_nil _ _) (followWalk_nil _ _)).1
      simp only [runOracle_zero, hdeg, and_self]
    | succ s ih =>
      intro hs
      obtain ⟨hhist, hhalt, hwalk_eq, hq_eq⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨hdeg₁, hfw₁, _, _⟩ := runOracle_invariants N₁ O₁ alg v₁ s
      obtain ⟨hdeg₂, hfw₂, _, _⟩ := runOracle_invariants N₂ O₂ alg v₂ s
      rw [runOracle_succ, runOracle_succ]
      cases hh₁ : (runOracle N₁ O₁ alg v₁ s).halted
      · have hh₂ : (runOracle N₂ O₂ alg v₂ s).halted = false := hhalt.symm.trans hh₁
        cases ha₁ : alg (runOracle N₁ O₁ alg v₁ s).history with
        | halt =>
          have ha₂ : alg (runOracle N₂ O₂ alg v₂ s).history = .halt := by
            have hcast : ∀ (h₁ h₂ : OracleHistory A), h₁ = h₂ →
                alg h₁ = .halt → alg h₂ = .halt := by
              rintro _ _ rfl h; exact h
            exact hcast _ _ hhist ha₁
          rw [runOracleStep_of_halt N₁ O₁ alg hh₁ ha₁, runOracleStep_of_halt N₂ O₂ alg hh₂ ha₂]
          exact ⟨hhist, rfl, hwalk_eq, hq_eq⟩
        | move p₁ =>
          have ha₂ : ∃ p₂ : Fin (runOracle N₂ O₂ alg v₂ s).history.currentDeg,
              alg (runOracle N₂ O₂ alg v₂ s).history = .move p₂ ∧ p₂.val = p₁.val := by
            have hcast : ∀ (h₁ h₂ : OracleHistory A) (_ : h₁ = h₂) (q₁ : Fin h₁.currentDeg),
                alg h₁ = .move q₁ →
                  ∃ q₂ : Fin h₂.currentDeg, alg h₂ = .move q₂ ∧ q₂.val = q₁.val := by
              rintro _ _ rfl q₁ h; exact ⟨q₁, h, rfl⟩
            exact hcast _ _ hhist p₁ ha₁
          obtain ⟨p₂, ha₂_eq, hp_val⟩ := ha₂
          have hp₁ : p₁.val < G₁.degree (runOracle N₁ O₁ alg v₁ s).pos := hdeg₁ ▸ p₁.isLt
          have hp₂ : p₂.val < G₂.degree (runOracle N₂ O₂ alg v₂ s).pos := hdeg₂ ▸ p₂.isLt
          rw [runOracleStep_of_move N₁ O₁ alg hh₁ ha₁ hp₁,
              runOracleStep_of_move N₂ O₂ alg hh₂ ha₂_eq hp₂]
          have hwalk_succ_le : (runOracle N₁ O₁ alg v₁ (s + 1)).walk.length ≤ k :=
            (runOracle_mono N₁ O₁ alg v₁ hs).2.1.trans hwalkLe
          have hwalk_len_lt : (runOracle N₁ O₁ alg v₁ s).walk.length + 1 ≤ k := by
            rw [runOracle_succ, runOracleStep_of_move N₁ O₁ alg hh₁ ha₁ hp₁] at hwalk_succ_le
            simpa only [List.length_append, List.length_singleton] using hwalk_succ_le
          have hstep_info := degree_and_entryPort_eq_of_truncatedView_eq htv
            (w := (runOracle N₁ O₁ alg v₁ s).walk) (by omega) hfw₁ (hwalk_eq ▸ hfw₂)
          have hq : (entryPort N₁ (runOracle N₁ O₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩).val =
              (entryPort N₂ (runOracle N₂ O₂ alg v₂ s).pos ⟨p₂.val, hp₂⟩).val := by
            have := hstep_info.2 p₁.val hp₁ (hp_val ▸ hp₂)
            have hfin : (⟨p₁.val, hp_val ▸ hp₂⟩ : Fin (G₂.degree (runOracle N₂ O₂ alg v₂ s).pos)) =
                ⟨p₂.val, hp₂⟩ := Fin.ext hp_val.symm
            rwa [hfin] at this
          have hfw₁' : followWalk N₁ v₁ ((runOracle N₁ O₁ alg v₁ s).walk ++
              [(p₁.val, (entryPort N₁ (runOracle N₁ O₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩).val)]) =
              some (stepVertex N₁ (runOracle N₁ O₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩) := by
            rw [followWalk_concat_iff]
            exact ⟨_, hfw₁, hp₁, rfl, rfl⟩
          have hfw₂' : followWalk N₂ v₂ ((runOracle N₁ O₁ alg v₁ s).walk ++
              [(p₁.val, (entryPort N₁ (runOracle N₁ O₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩).val)]) =
              some (stepVertex N₂ (runOracle N₂ O₂ alg v₂ s).pos ⟨p₂.val, hp₂⟩) := by
            rw [followWalk_concat_iff]
            refine ⟨_, hwalk_eq ▸ hfw₂, hp_val ▸ hp₂, ?_, ?_⟩
            · have hfin : (⟨p₁.val, hp_val ▸ hp₂⟩ :
                  Fin (G₂.degree (runOracle N₂ O₂ alg v₂ s).pos)) = ⟨p₂.val, hp₂⟩ :=
                Fin.ext hp_val.symm
              rw [hfin, hq]
            · have hfin : (⟨p₁.val, hp_val ▸ hp₂⟩ :
                  Fin (G₂.degree (runOracle N₂ O₂ alg v₂ s).pos)) = ⟨p₂.val, hp₂⟩ :=
                Fin.ext hp_val.symm
              rw [hfin]
          have hnext_deg : G₁.degree (stepVertex N₁ (runOracle N₁ O₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩) =
              G₂.degree (stepVertex N₂ (runOracle N₂ O₂ alg v₂ s).pos ⟨p₂.val, hp₂⟩) :=
            (degree_and_entryPort_eq_of_truncatedView_eq htv
              (by simp; omega) hfw₁' hfw₂').1
          refine ⟨congr (congrArg₂ OracleHistory.pushMove hhist hq) hnext_deg, rfl, ?_, hq_eq⟩
          exact congrArg₂ List.append hwalk_eq (congrArg List.singleton (Prod.ext hp_val.symm hq))
        | ask query =>
          have ha₂ : alg (runOracle N₂ O₂ alg v₂ s).history = .ask query := by
            have hcast : ∀ (h₁ h₂ : OracleHistory A), h₁ = h₂ →
                alg h₁ = .ask query → alg h₂ = .ask query := by
              rintro _ _ rfl h; exact h
            exact hcast _ _ hhist ha₁
          have hqMem : query ∈ (runOracle N₁ O₁ alg v₁ t).queries := by
            apply (runOracle_mono N₁ O₁ alg v₁ hs).2.2
            rw [runOracle_succ, runOracleStep_of_ask N₁ O₁ alg hh₁ ha₁]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          have hOeq : O₁ query = O₂ query := hOracle query hqMem
          rw [runOracleStep_of_ask N₁ O₁ alg hh₁ ha₁, runOracleStep_of_ask N₂ O₂ alg hh₂ ha₂]
          exact ⟨congrArg₂ OracleHistory.pushAnswer hhist hOeq, hhalt, hwalk_eq,
            congrArg (· ++ [query]) hq_eq⟩
      · have hh₂ : (runOracle N₂ O₂ alg v₂ s).halted = true := hhalt.symm.trans hh₁
        rw [runOracleStep_of_halted N₁ O₁ alg hh₁, runOracleStep_of_halted N₂ O₂ alg hh₂]
        exact ⟨hhist, hhalt, hwalk_eq, hq_eq⟩
  exact hstrong t le_rfl

/-- `ExploresGraphOracle alg oracle N v` holds if `alg` with oracle `oracle` halts after finitely
many steps having visited every vertex of `(G, N)` starting from `v`. -/
@[expose] def ExploresGraphOracle (alg : OracleAlg Q A) (oracle : Q → A)
    (N : PortNumbering G) (v : V) : Prop :=
  ∃ t : ℕ, (runOracle N oracle alg v t).halted = true ∧
    ∀ w : V, w ∈ (runOracle N oracle alg v t).visited

end OracleExecution

/-- Stateful oracle-assisted mobile-agent machine, compiled to an `OracleAlg Q A` by folding over
`OracleHistory A`. -/
structure OracleMachine (Q A S : Type*) where
  /-- Initial state from the starting vertex's degree. -/
  init : ℕ → S
  /-- Action at current degree `d` and state `s`. -/
  step : (d : ℕ) → S → OracleAction Q d
  /-- State update upon arriving via `entryPort` at a vertex of degree `newDeg`. -/
  onMove : S → ℕ → ℕ → S
  /-- State update upon receiving answer `ans` from the oracle. -/
  onAnswer : S → A → S

namespace OracleMachine

/-- Internal state of `M` determined by observation history `h`. -/
def stateOf {Q A S : Type*} (M : OracleMachine Q A S) (h : OracleHistory A) : S :=
  h.events.foldl
    (fun s ev => match ev with | .moved q d => M.onMove s q d | .answered a => M.onAnswer s a)
    (M.init h.initDeg)

/-- State at an empty observation history. -/
@[simp]
theorem stateOf_init {Q A S : Type*} (M : OracleMachine Q A S) (d : ℕ) :
    M.stateOf ⟨d, []⟩ = M.init d := by
  rfl

/-- State update equation for `OracleHistory.pushMove`. -/
@[simp]
theorem stateOf_pushMove {Q A S : Type*} (M : OracleMachine Q A S) (h : OracleHistory A)
    (q d : ℕ) :
    M.stateOf (h.pushMove q d) = M.onMove (M.stateOf h) q d := by
  simp [stateOf, OracleHistory.pushMove, List.foldl_append]

/-- State update equation for `OracleHistory.pushAnswer`. -/
@[simp]
theorem stateOf_pushAnswer {Q A S : Type*} (M : OracleMachine Q A S) (h : OracleHistory A)
    (ans : A) :
    M.stateOf (h.pushAnswer ans) = M.onAnswer (M.stateOf h) ans := by
  simp [stateOf, OracleHistory.pushAnswer, List.foldl_append]

/-- Compile a stateful `OracleMachine` into a history-based `OracleAlg`. -/
def toAlg {Q A S : Type*} (M : OracleMachine Q A S) : OracleAlg Q A :=
  fun h => M.step h.currentDeg (M.stateOf h)

/-- Evaluation of `M.toAlg` on history `h`. -/
theorem toAlg_apply {Q A S : Type*} (M : OracleMachine Q A S) (h : OracleHistory A) :
    M.toAlg h = M.step h.currentDeg (M.stateOf h) := by
  rfl

/-- One-step transition of `M.toAlg` on `.move p`. -/
theorem runOracle_succ_of_move {Q A S V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (oracle : Q → A) (M : OracleMachine Q A S) (v : V) (t : ℕ)
    (hh : (runOracle N oracle M.toAlg v t).halted = false)
    {p : Fin (G.degree (runOracle N oracle M.toAlg v t).pos)}
    (hact : M.step (G.degree (runOracle N oracle M.toAlg v t).pos)
      (M.stateOf (runOracle N oracle M.toAlg v t).history) = .move p) :
    let st := runOracle N oracle M.toAlg v t
    let st' := runOracle N oracle M.toAlg v (t + 1)
    let w := stepVertex N st.pos p
    let q := (entryPort N st.pos p).val
    st'.pos = w ∧
    st'.halted = false ∧
    M.stateOf st'.history = M.onMove (M.stateOf st.history) q (G.degree w) ∧
    st'.visited = w :: st.visited := by
  have hdeg := runOracle_currentDeg N oracle M.toAlg v t
  have hact' : M.toAlg (runOracle N oracle M.toAlg v t).history =
      .move ⟨p.val, hdeg.symm ▸ p.isLt⟩ := by
    rw [toAlg_apply]
    have hcast : ∀ (d : ℕ) (hd : d = G.degree (runOracle N oracle M.toAlg v t).pos),
        M.step d (M.stateOf (runOracle N oracle M.toAlg v t).history) =
          .move ⟨p.val, hd.symm ▸ p.isLt⟩ := by
      rintro _ rfl; exact hact
    exact hcast _ hdeg
  rw [runOracle_succ, runOracleStep_of_move N oracle M.toAlg hh hact' p.isLt]
  refine ⟨rfl, rfl, ?_, rfl⟩
  dsimp only
  rw [stateOf_pushMove]

/-- One-step transition of `M.toAlg` on `.ask query`. -/
theorem runOracle_succ_of_ask {Q A S V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (oracle : Q → A) (M : OracleMachine Q A S) (v : V) (t : ℕ)
    (hh : (runOracle N oracle M.toAlg v t).halted = false)
    {query : Q}
    (hact : M.step (G.degree (runOracle N oracle M.toAlg v t).pos)
      (M.stateOf (runOracle N oracle M.toAlg v t).history) = .ask query) :
    let st := runOracle N oracle M.toAlg v t
    let st' := runOracle N oracle M.toAlg v (t + 1)
    st'.pos = st.pos ∧
    st'.halted = false ∧
    M.stateOf st'.history = M.onAnswer (M.stateOf st.history) (oracle query) ∧
    st'.visited = st.visited := by
  have hdeg := runOracle_currentDeg N oracle M.toAlg v t
  have hact' : M.toAlg (runOracle N oracle M.toAlg v t).history = .ask query := by
    rw [toAlg_apply]
    have hcast : ∀ (d : ℕ) (hd : d = G.degree (runOracle N oracle M.toAlg v t).pos),
        M.step d (M.stateOf (runOracle N oracle M.toAlg v t).history) = .ask query := by
      rintro _ rfl; exact hact
    exact hcast _ hdeg
  rw [runOracle_succ, runOracleStep_of_ask N oracle M.toAlg hh hact']
  refine ⟨rfl, hh, ?_, rfl⟩
  dsimp only
  rw [stateOf_pushAnswer]

/-- One-step transition of `M.toAlg` on `.halt`. -/
theorem runOracle_succ_of_halt {Q A S V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (oracle : Q → A) (M : OracleMachine Q A S) (v : V) (t : ℕ)
    (hh : (runOracle N oracle M.toAlg v t).halted = false)
    (hact : M.step (G.degree (runOracle N oracle M.toAlg v t).pos)
      (M.stateOf (runOracle N oracle M.toAlg v t).history) = .halt) :
    let st := runOracle N oracle M.toAlg v t
    let st' := runOracle N oracle M.toAlg v (t + 1)
    st'.pos = st.pos ∧
    st'.halted = true ∧
    M.stateOf st'.history = M.stateOf st.history ∧
    st'.visited = st.visited := by
  have hdeg := runOracle_currentDeg N oracle M.toAlg v t
  have hact' : M.toAlg (runOracle N oracle M.toAlg v t).history = .halt := by
    rw [toAlg_apply]
    have hcast : ∀ (d : ℕ) (hd : d = G.degree (runOracle N oracle M.toAlg v t).pos),
        M.step d (M.stateOf (runOracle N oracle M.toAlg v t).history) = .halt := by
      rintro _ rfl; exact hact
    exact hcast _ hdeg
  rw [runOracle_succ, runOracleStep_of_halt N oracle M.toAlg hh hact']
  exact ⟨rfl, rfl, rfl, rfl⟩

end OracleMachine

end Papers.arxiv_2303_10394

end

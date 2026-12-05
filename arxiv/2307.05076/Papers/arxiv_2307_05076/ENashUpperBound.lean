module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.PunishmentGame
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find

/-!
# Joint Product-Graph Lasso Characterization of `E-Nash`

Formalizes the finite product-graph lasso characterization (`HasENashLasso`) of cost-free Nash
equilibrium existence subject to an LTL objective (`ENashProblem`), following
Gutierrez–Najib–Perelli–Wooldridge (2020) as cited in `main.tex:343-346, 398-406`.

## Main definitions

* `Papers.arxiv_2307_05076.ProdVert`: vertex `(s, q_Υ, (q_i)_i)` of the joint product graph.
* `Papers.arxiv_2307_05076.safeAction`, `Papers.arxiv_2307_05076.prodEdge`: deviation-safe
  transitions using the punishment parity game regions.
* `Papers.arxiv_2307_05076.HasENashLasso`: finite product-graph lasso characterization.

## Main results

* `Papers.arxiv_2307_05076.eNashProblem_iff_hasENashLasso`: exact equivalence
  `(G, Υ) ∈ ENashProblem ↔ HasENashLasso G Υ`.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Joint Product Graph and GNPW Lasso Characterization -/

/-- A vertex `(s, q_Υ, (q_i)_i)` in the joint product graph of `G`, `gameDPW G Υ`, and
`(gameDPW G γ_i)_i`. -/
@[ext]
structure ProdVert (G : FinGame) (Υ : LTL ℕ) where
  /-- Current arena state of `G`. -/
  s : Fin (G.statesMinusOne + 1)
  /-- Current state of the principal-goal automaton `gameDPW G Υ`. -/
  qGoal : Fin (gameDPW G Υ).numStates
  /-- Current state of each agent's automaton `gameDPW G (gameAgentGoal G i)`. -/
  qAgent : ∀ i : Fin G.actionCounts.length, Fin (gameDPW G (gameAgentGoal G i)).numStates

/-- Initial product vertex `(0, D_Υ.init, (D_i.init)_i)`. -/
def prodInit (G : FinGame) (Υ : LTL ℕ) : ProdVert G Υ where
  s := 0
  qGoal := (gameDPW G Υ).init
  qAgent i := (gameDPW G (gameAgentGoal G i)).init

@[simp] theorem prodInit_s (G : FinGame) (Υ : LTL ℕ) : (prodInit G Υ).s = 0 := by rfl
@[simp] theorem prodInit_qGoal (G : FinGame) (Υ : LTL ℕ) :
    (prodInit G Υ).qGoal = (gameDPW G Υ).init := by rfl
@[simp] theorem prodInit_qAgent (G : FinGame) (Υ : LTL ℕ) (i : Fin G.actionCounts.length) :
    (prodInit G Υ).qAgent i = (gameDPW G (gameAgentGoal G i)).init := by rfl

/-- Deterministic product transition under action profile index `α`. -/
def prodStep (G : FinGame) (Υ : LTL ℕ) (v : ProdVert G Υ)
    (α : Fin (profileCount G.actionCounts)) : ProdVert G Υ where
  s := ⟨G.transRaw v.s.val α.val, G.transRaw_lt _ _⟩
  qGoal := (gameDPW G Υ).step v.qGoal v.s
  qAgent i := (gameDPW G (gameAgentGoal G i)).step (v.qAgent i) v.s

@[simp] theorem prodStep_s (G : FinGame) (Υ : LTL ℕ) (v : ProdVert G Υ)
    (α : Fin (profileCount G.actionCounts)) :
    (prodStep G Υ v α).s = ⟨G.transRaw v.s.val α.val, G.transRaw_lt _ _⟩ := by rfl
@[simp] theorem prodStep_qGoal (G : FinGame) (Υ : LTL ℕ) (v : ProdVert G Υ)
    (α : Fin (profileCount G.actionCounts)) :
    (prodStep G Υ v α).qGoal = (gameDPW G Υ).step v.qGoal v.s := by rfl
@[simp] theorem prodStep_qAgent (G : FinGame) (Υ : LTL ℕ) (v : ProdVert G Υ)
    (α : Fin (profileCount G.actionCounts)) (i : Fin G.actionCounts.length) :
    (prodStep G Υ v α).qAgent i = (gameDPW G (gameAgentGoal G i)).step (v.qAgent i) v.s := by rfl

/-- Action profile `α` at product vertex `v` is deviation-safe for winner set `W` when every
unilateral deviation by every losing agent `j` (`W j = false`) lands in `j`'s punishing region. -/
def safeAction (G : FinGame) (Υ : LTL ℕ) (W : Fin G.actionCounts.length → Bool)
    (v : ProdVert G Υ) (α : Fin (profileCount G.actionCounts)) : Bool :=
  (List.finRange G.actionCounts.length).all fun j =>
    W j ||
      (List.finRange (G.actionCounts[j] + 1)).all fun a =>
        let D := gameDPW G (gameAgentGoal G j)
        let s' : Fin (G.statesMinusOne + 1) :=
          ⟨G.transRaw v.s.val (setActionIdx G.actionCounts α.val j.val a.val), G.transRaw_lt _ _⟩
        isPunished G D j (pitermanNumStates_pos _) s' (D.step (v.qAgent j) v.s)

theorem safeAction_eq_true_iff (G : FinGame) (Υ : LTL ℕ)
    (W : Fin G.actionCounts.length → Bool) (v : ProdVert G Υ)
    (α : Fin (profileCount G.actionCounts)) :
    safeAction G Υ W v α = true ↔
      ∀ (j : Fin G.actionCounts.length), W j = false →
        ∀ (a : Fin (G.actionCounts[j] + 1)),
          let D := gameDPW G (gameAgentGoal G j)
          let s' : Fin (G.statesMinusOne + 1) :=
            ⟨G.transRaw v.s.val (setActionIdx G.actionCounts α.val j.val a.val), G.transRaw_lt _ _⟩
          isPunished G D j (pitermanNumStates_pos _) s' (D.step (v.qAgent j) v.s) = true := by
  unfold safeAction
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true]
  constructor
  · intro h j hWj a
    rcases h j with h1 | h2
    · rw [hWj] at h1; cases h1
    · exact h2 a
  · intro h j
    cases hWj : W j
    · right; exact h j hWj
    · left; rfl

/-- Directed edge relation on `ProdVert G Υ` induced by deviation-safe action profiles for `W`. -/
@[expose]
def prodEdge (G : FinGame) (Υ : LTL ℕ) (W : Fin G.actionCounts.length → Bool)
    (u v : ProdVert G Υ) : Prop :=
  ∃ α : Fin (profileCount G.actionCounts),
    safeAction G Υ W u α = true ∧ prodStep G Υ u α = v

theorem prodEdge_iff (G : FinGame) (Υ : LTL ℕ) (W : Fin G.actionCounts.length → Bool)
    (u v : ProdVert G Υ) :
    prodEdge G Υ W u v ↔
      ∃ α : Fin (profileCount G.actionCounts),
        safeAction G Υ W u α = true ∧ prodStep G Υ u α = v :=
  Iff.rfl

/-- Inductive reachability in a directed graph `E` staying inside vertex subset `P`. -/
inductive ReachIn {α : Type*} (E : α → α → Prop) (P : α → Prop) : α → α → Prop
  | refl {u : α} (hu : P u) : ReachIn E P u u
  | step {u v w : α} (hu : P u) (he : E u v) (hrest : ReachIn E P v w) : ReachIn E P u w

theorem ReachIn.trans {α : Type*} {E : α → α → Prop} {P : α → Prop} {u v w : α}
    (h1 : ReachIn E P u v) (h2 : ReachIn E P v w) : ReachIn E P u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu he _ ih => exact ReachIn.step hu he (ih h2)

theorem ReachIn.head_mem {α : Type*} {E : α → α → Prop} {P : α → Prop} {u v : α}
    (h : ReachIn E P u v) : P u := by
  cases h with
  | refl hu => exact hu
  | step hu _ _ => exact hu

theorem ReachIn.end_mem {α : Type*} {E : α → α → Prop} {P : α → Prop} {u v : α}
    (h : ReachIn E P u v) : P v := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

/-- Threshold-safe predicate on product vertices: priorities of `D_Υ` and every winning agent
`i ∈ W` stay at or above `(eGoal, eAgent i)`. -/
@[expose]
def prodSafe (G : FinGame) (Υ : LTL ℕ) (W : Fin G.actionCounts.length → Bool)
    (eGoal : ℕ) (eAgent : Fin G.actionCounts.length → ℕ) (v : ProdVert G Υ) : Prop :=
  eGoal ≤ (gameDPW G Υ).prio v.qGoal ∧
    ∀ i, W i = true → eAgent i ≤ (gameDPW G (gameAgentGoal G i)).prio (v.qAgent i)

theorem prodSafe_iff (G : FinGame) (Υ : LTL ℕ) (W : Fin G.actionCounts.length → Bool)
    (eGoal : ℕ) (eAgent : Fin G.actionCounts.length → ℕ) (v : ProdVert G Υ) :
    prodSafe G Υ W eGoal eAgent v ↔
      eGoal ≤ (gameDPW G Υ).prio v.qGoal ∧
        ∀ i, W i = true → eAgent i ≤ (gameDPW G (gameAgentGoal G i)).prio (v.qAgent i) :=
  Iff.rfl

/-- GNPW (2020) finite product-graph lasso characterization of `(G, Υ) ∈ ENashProblem`. -/
@[expose]
def HasENashLasso (G : FinGame) (Υ : LTL ℕ) : Prop :=
  ∃ (W : Fin G.actionCounts.length → Bool)
    (eGoal : ℕ) (eAgent : Fin G.actionCounts.length → ℕ) (vStar : ProdVert G Υ),
    Even eGoal ∧ eGoal < 2 * (gameNBW G Υ).numStates + 2 ∧
    (∀ i, W i = true →
      Even (eAgent i) ∧ eAgent i < 2 * (gameNBW G (gameAgentGoal G i)).numStates + 2) ∧
    ReachIn (prodEdge G Υ W) (fun _ => True) (prodInit G Υ) vStar ∧
    prodSafe G Υ W eGoal eAgent vStar ∧
    (∃ u, prodSafe G Υ W eGoal eAgent u ∧
      prodEdge G Υ W vStar u ∧
      ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) u vStar) ∧
    (∃ w, prodSafe G Υ W eGoal eAgent w ∧
      (gameDPW G Υ).prio w.qGoal = eGoal ∧
      ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) vStar w ∧
      ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) w vStar) ∧
    (∀ i, W i = true →
      ∃ w, prodSafe G Υ W eGoal eAgent w ∧
        (gameDPW G (gameAgentGoal G i)).prio (w.qAgent i) = eAgent i ∧
        ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) vStar w ∧
        ReachIn (prodEdge G Υ W) (prodSafe G Υ W eGoal eAgent) w vStar)

/-! ### Path Execution Helpers for Backward Construction -/

private def execPath (G : FinGame) (Υ : LTL ℕ) :
    ProdVert G Υ → List (Fin (profileCount G.actionCounts)) → ProdVert G Υ
  | v, [] => v
  | v, α :: rest => execPath G Υ (prodStep G Υ v α) rest

private theorem execPath_append (G : FinGame) (Υ : LTL ℕ) (v : ProdVert G Υ)
    (l₁ l₂ : List (Fin (profileCount G.actionCounts))) :
    execPath G Υ v (l₁ ++ l₂) = execPath G Υ (execPath G Υ v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => rfl
  | cons α rest ih => exact ih (prodStep G Υ v α)

/-- A valid action path from `u` to `v` staying in `P` along `safeAction W` edges. -/
private def IsValidPath (G : FinGame) (Υ : LTL ℕ) (W : Fin G.actionCounts.length → Bool)
    (P : ProdVert G Υ → Prop) :
    ProdVert G Υ → List (Fin (profileCount G.actionCounts)) → ProdVert G Υ → Prop
  | u, [], v => P u ∧ u = v
  | u, α :: rest, v =>
    P u ∧ safeAction G Υ W u α = true ∧ IsValidPath G Υ W P (prodStep G Υ u α) rest v

private theorem isValidPath_append {G : FinGame} {Υ : LTL ℕ}
    {W : Fin G.actionCounts.length → Bool} {P : ProdVert G Υ → Prop}
    {u v w : ProdVert G Υ} {l₁ l₂ : List (Fin (profileCount G.actionCounts))}
    (h1 : IsValidPath G Υ W P u l₁ v) (h2 : IsValidPath G Υ W P v l₂ w) :
    IsValidPath G Υ W P u (l₁ ++ l₂) w := by
  induction l₁ generalizing u with
  | nil =>
    obtain ⟨_, rfl⟩ := h1
    exact h2
  | cons α rest ih =>
    obtain ⟨hP, hsafe, hrest⟩ := h1
    exact ⟨hP, hsafe, ih hrest⟩

private theorem isValidPath_of_reachIn {G : FinGame} {Υ : LTL ℕ}
    {W : Fin G.actionCounts.length → Bool} {P : ProdVert G Υ → Prop}
    {u v : ProdVert G Υ} (h : ReachIn (prodEdge G Υ W) P u v) :
    ∃ l, IsValidPath G Υ W P u l v := by
  induction h with
  | refl hu => exact ⟨[], hu, rfl⟩
  | step hu he _ ih =>
    obtain ⟨α, hsafe, rfl⟩ := he
    obtain ⟨l, hl⟩ := ih
    exact ⟨α :: l, hu, hsafe, hl⟩

private theorem isValidPath_execPath {G : FinGame} {Υ : LTL ℕ}
    {W : Fin G.actionCounts.length → Bool} {P : ProdVert G Υ → Prop}
    {u v : ProdVert G Υ} {l : List (Fin (profileCount G.actionCounts))}
    (h : IsValidPath G Υ W P u l v) :
    execPath G Υ u l = v := by
  induction l generalizing u with
  | nil => exact h.2
  | cons α rest ih => exact ih h.2.2

private theorem isValidPath_step_at {G : FinGame} {Υ : LTL ℕ}
    {W : Fin G.actionCounts.length → Bool} {P : ProdVert G Υ → Prop}
    {u v : ProdVert G Υ} {l : List (Fin (profileCount G.actionCounts))}
    (h : IsValidPath G Υ W P u l v) :
    ∀ k (hk : k < l.length),
      let cur := execPath G Υ u (l.take k)
      P cur ∧ safeAction G Υ W cur (l[k]'hk) = true ∧
      execPath G Υ u (l.take (k + 1)) = prodStep G Υ cur (l[k]'hk) := by
  induction l generalizing u with
  | nil => intro k hk; cases hk
  | cons α rest ih =>
    obtain ⟨hP, hsafe, hrest⟩ := h
    intro k hk
    cases k with
    | zero =>
      exact ⟨hP, hsafe, rfl⟩
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      simpa [List.take_succ_cons, execPath] using ih hrest k hk'

private theorem isValidPath_mem_prefix_start {G : FinGame} {Υ : LTL ℕ}
    {W : Fin G.actionCounts.length → Bool} {P : ProdVert G Υ → Prop}
    {u v w : ProdVert G Υ} {l₁ l₂ : List (Fin (profileCount G.actionCounts))}
    (h1 : IsValidPath G Υ W P u l₁ v) (_h2 : IsValidPath G Υ W P v l₂ w) :
    execPath G Υ u ((l₁ ++ l₂).take l₁.length) = v := by
  rw [List.take_left]
  exact isValidPath_execPath h1

/-- Finite-state pigeonhole: any sequence in a finite type visits some element infinitely often. -/
private theorem exists_inf_often_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ x : α, ∀ t, ∃ t' ≥ t, f t' = x := by
  classical
  let _ := Fintype.ofFinite α
  by_contra h
  push Not at h
  choose T hT using h
  let M := (Finset.univ : Finset α).sup T
  have hle : T (f M) ≤ M := Finset.le_sup (f := T) (Finset.mem_univ (f M))
  exact hT (f M) M hle rfl

/-- **Main Characterization Theorem (GNPW 2020)**:
`(G, Υ) ∈ ENashProblem` iff `HasENashLasso G Υ`. -/
theorem eNashProblem_iff_hasENashLasso (G : FinGame) (Υ : LTL ℕ) :
    (G, Υ) ∈ ENashProblem ↔ HasENashLasso G Υ := by
  classical
  let DΥ := gameDPW G Υ
  let Da : ∀ i : Fin G.actionCounts.length, DPW (G.statesMinusOne + 1) :=
    fun i => gameDPW G (gameAgentGoal G i)
  rw [mem_ENashProblem_iff]
  constructor
  · -- Forward direction: Nash equilibrium `σ` induces a finite deviation-safe lasso.
    rintro ⟨σ, hσ⟩
    obtain ⟨hNE, hGoal⟩ := (G.toConcurrentGame.mem_nashEqCostFreeGoal_iff _ σ).mp hσ
    let ρ := runOf G.toConcurrentGame.toArenaStructure σ
    let W : Fin G.actionCounts.length → Bool :=
      fun i => decide (ρ.Satisfies (G.toConcurrentGame.goal i))
    let vSeq : ℕ → ProdVert G Υ := fun t =>
      ⟨ρ.states t, DΥ.run ρ.states t, fun i => (Da i).run ρ.states t⟩
    let αSeq : ℕ → Fin (profileCount G.actionCounts) := fun t =>
      ⟨encodeProfile G.actionCounts (ρ.actions t), encodeProfile_lt _ _⟩
    have hv0 : vSeq 0 = prodInit G Υ := by
      ext
      · simp [vSeq, prodInit, ρ, runOf_states_zero]
      · rfl
      · rfl
    have hvSucc : ∀ t, prodStep G Υ (vSeq t) (αSeq t) = vSeq (t + 1) := by
      intro t
      ext
      · change G.transRaw (ρ.states t).val (encodeProfile G.actionCounts (ρ.actions t)) =
          (ρ.states (t + 1)).val
        rw [ρ.state_succ t]
      · rfl
      · rfl
    have hSafeSeq : ∀ t, safeAction G Υ W (vSeq t) (αSeq t) = true := by
      intro t
      rw [safeAction_eq_true_iff]
      intro j hWj a
      by_contra hNotPun
      have hFalse : isPunished G (Da j) j (pitermanNumStates_pos _)
          ⟨G.transRaw (ρ.states t).val (setActionIdx G.actionCounts (αSeq t).val j.val a.val),
            G.transRaw_lt _ _⟩
          ((Da j).step ((Da j).run ρ.states t) (ρ.states t)) = false :=
        Bool.eq_false_iff.mpr hNotPun
      have hStateEq :
          (⟨G.transRaw (ρ.states t).val (setActionIdx G.actionCounts (αSeq t).val j.val a.val),
            G.transRaw_lt _ _⟩ : Fin (G.statesMinusOne + 1)) =
          G.toConcurrentGame.trans (ρ.states t) (Function.update (ρ.actions t) j a) := by
        apply Fin.ext
        change G.transRaw (ρ.states t).val _ =
          G.transRaw (ρ.states t).val
            (encodeProfile G.actionCounts (Function.update (ρ.actions t) j a))
        congr 1
        have hdec :
            decodeProfile G.actionCounts
              (setActionIdx G.actionCounts (αSeq t).val j.val a.val) =
            Function.update (ρ.actions t) j a := by
          rw [decodeProfile_setActionIdx, decodeProfile_encodeProfile]
        rw [← hdec, encodeProfile_decodeProfile G.actionCounts
          (setActionIdx_lt G.actionCounts (αSeq t).isLt _ _)]
      rw [hStateEq] at hFalse
      obtain ⟨σj', hsat'⟩ := exists_escape_of_not_punished G j σ t a hFalse
      have hNotSat : ¬ ρ.Satisfies (G.toConcurrentGame.goal j) := by
        simpa [W] using hWj
      exact hNotSat ((G.toConcurrentGame.mem_nashEqCostFree_iff σ).mp hNE j σj' hsat')
    -- Extract even minimum infinitely-often priorities for `DΥ` and every winner `i`.
    have hAccΥ : DΥ.Accepts ρ.states := (gameDPW_accepts_iff_satisfies G Υ ρ).mpr hGoal
    obtain ⟨eGoal, heGoalEven, heGoalInf, TGoal, hTGoal⟩ := hAccΥ
    have heGoalLt : eGoal < 2 * (gameNBW G Υ).numStates + 2 := by
      obtain ⟨t', _, ht'⟩ := heGoalInf 0
      rw [← ht']; exact gameDPW_prio_lt G Υ _
    have hWinData : ∀ i : Fin G.actionCounts.length,
        ∃ e T, W i = true →
          Even e ∧ e < 2 * (gameNBW G (gameAgentGoal G i)).numStates + 2 ∧
          (∀ t, ∃ t' ≥ t, (Da i).prio ((Da i).run ρ.states t') = e) ∧
          (∀ t ≥ T, e ≤ (Da i).prio ((Da i).run ρ.states t)) := by
      intro i
      by_cases hWi : W i = true
      · have hsat : ρ.Satisfies (G.toConcurrentGame.goal i) := by simpa [W] using hWi
        obtain ⟨e, hev, hinf, T, hT⟩ :=
          (gameDPW_accepts_iff_satisfies G (gameAgentGoal G i) ρ).mpr hsat
        have hlt : e < 2 * (gameNBW G (gameAgentGoal G i)).numStates + 2 := by
          obtain ⟨t', _, ht'⟩ := hinf 0
          rw [← ht']; exact gameDPW_prio_lt G (gameAgentGoal G i) _
        exact ⟨e, T, fun _ => ⟨hev, hlt, hinf, hT⟩⟩
      · exact ⟨0, 0, fun h => (hWi h).elim⟩
    choose eAgent TAgent hAgentData using hWinData
    let T0 := max TGoal ((Finset.univ : Finset (Fin G.actionCounts.length)).sup TAgent)
    have hSafeAfter : ∀ t ≥ T0, prodSafe G Υ W eGoal eAgent (vSeq t) := by
      intro t ht
      refine ⟨hTGoal t (le_trans (le_max_left _ _) ht), fun i hWi => ?_⟩
      have hTi : TAgent i ≤ T0 :=
        le_trans (Finset.le_sup (f := TAgent) (Finset.mem_univ i)) (le_max_right _ _)
      exact (hAgentData i hWi).2.2.2 t (hTi.trans ht)
    -- Helper: path along `vSeq` from `t₁` to `t₂` (`t₁ ≤ t₂`) staying in `P`.
    have hReachSeq : ∀ (P : ProdVert G Υ → Prop) (t₁ t₂ : ℕ), t₁ ≤ t₂ →
        (∀ k, t₁ ≤ k → k ≤ t₂ → P (vSeq k)) →
        ReachIn (prodEdge G Υ W) P (vSeq t₁) (vSeq t₂) := by
      intro P t₁ t₂ hle hP
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing t₁ with
      | zero => exact ReachIn.refl (hP t₁ le_rfl (by omega))
      | succ d ih =>
        refine ReachIn.step (hP t₁ le_rfl (by omega))
          ⟨αSeq t₁, hSafeSeq t₁, hvSucc t₁⟩ ?_
        rw [show t₁ + (d + 1) = (t₁ + 1) + d by omega]
        exact ih (t₁ + 1) (by omega) fun k hk1 hk2 => hP k (by omega) (by omega)
    -- Fintype instance on `ProdVert G Υ` via equivalence with a sigma/product type:
    let _ : Fintype (ProdVert G Υ) := Fintype.ofEquiv
      (Fin (G.statesMinusOne + 1) × Fin DΥ.numStates ×
        (∀ i : Fin G.actionCounts.length, Fin (Da i).numStates))
      { toFun := fun ⟨s, qg, qa⟩ => ⟨s, qg, qa⟩
        invFun := fun ⟨s, qg, qa⟩ => ⟨s, qg, qa⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    obtain ⟨vStar, hvStarInf⟩ := exists_inf_often_of_finite vSeq
    obtain ⟨tStar, htStarGe, htStarEq⟩ := hvStarInf T0
    refine ⟨W, eGoal, eAgent, vStar, heGoalEven, heGoalLt,
      fun i hWi => ⟨(hAgentData i hWi).1, (hAgentData i hWi).2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hv0, ← htStarEq]
      exact hReachSeq (fun _ => True) 0 tStar (Nat.zero_le _) fun _ _ _ => trivial
    · rw [← htStarEq]; exact hSafeAfter tStar htStarGe
    · obtain ⟨tNext, htNextGe, htNextEq⟩ := hvStarInf (tStar + 1)
      refine ⟨vSeq (tStar + 1), hSafeAfter _ (by omega),
        ⟨αSeq tStar, htStarEq ▸ hSafeSeq tStar, by rw [← htStarEq]; exact hvSucc tStar⟩, ?_⟩
      rw [← htNextEq]
      exact hReachSeq _ (tStar + 1) tNext htNextGe fun k hk1 _ => hSafeAfter k (by omega)
    · obtain ⟨tG, htGGe, htGEq⟩ := heGoalInf tStar
      obtain ⟨tBack, htBackGe, htBackEq⟩ := hvStarInf tG
      refine ⟨vSeq tG, hSafeAfter tG (htStarGe.trans htGGe), htGEq, ?_, ?_⟩
      · rw [← htStarEq]
        exact hReachSeq _ tStar tG htGGe fun k hk1 _ => hSafeAfter k (htStarGe.trans hk1)
      · rw [← htBackEq]
        exact hReachSeq _ tG tBack htBackGe fun k hk1 _ =>
          hSafeAfter k (htStarGe.trans (htGGe.trans hk1))
    · intro i hWi
      obtain ⟨tI, htIGe, htIEq⟩ := (hAgentData i hWi).2.2.1 tStar
      obtain ⟨tBack, htBackGe, htBackEq⟩ := hvStarInf tI
      refine ⟨vSeq tI, hSafeAfter tI (htStarGe.trans htIGe), htIEq, ?_, ?_⟩
      · rw [← htStarEq]
        exact hReachSeq _ tStar tI htIGe fun k hk1 _ => hSafeAfter k (htStarGe.trans hk1)
      · rw [← htBackEq]
        exact hReachSeq _ tI tBack htBackGe fun k hk1 _ =>
          hSafeAfter k (htStarGe.trans (htIGe.trans hk1))
  · -- Backward direction: stitch lasso into a finite-state Nash equilibrium with punishment.
    rintro ⟨W, eGoal, eAgent, vStar, heGoalEven, -, hAgentEven, hStemReach, hvStarSafe,
      ⟨uCyc, huCycSafe, ⟨αBase, hαBaseSafe, hαBaseStep⟩, hBaseBack⟩,
      ⟨wGoal, -, hwGoalPrio, hGoalTo, hGoalBack⟩, hAgentVisits⟩
    obtain ⟨stem, hStemPath⟩ := isValidPath_of_reachIn hStemReach
    obtain ⟨baseBack, hBaseBackPath⟩ := isValidPath_of_reachIn hBaseBack
    have hBaseCycle : IsValidPath G Υ W (prodSafe G Υ W eGoal eAgent) vStar
        (αBase :: baseBack) vStar := ⟨hvStarSafe, hαBaseSafe, hαBaseStep ▸ hBaseBackPath⟩
    obtain ⟨gTo, hgToPath⟩ := isValidPath_of_reachIn hGoalTo
    obtain ⟨gBack, hgBackPath⟩ := isValidPath_of_reachIn hGoalBack
    have hGoalCycle : IsValidPath G Υ W (prodSafe G Υ W eGoal eAgent) vStar
        (gTo ++ gBack) vStar := isValidPath_append hgToPath hgBackPath
    have hAgCycleEx : ∀ i : Fin G.actionCounts.length,
        ∃ (pTo pBack : List (Fin (profileCount G.actionCounts))),
          IsValidPath G Υ W (prodSafe G Υ W eGoal eAgent) vStar (pTo ++ pBack) vStar ∧
          (W i = true →
            (Da i).prio ((execPath G Υ vStar pTo).qAgent i) = eAgent i) := by
      intro i
      by_cases hWi : W i = true
      · obtain ⟨w, _, hwPrio, hTo, hBack⟩ := hAgentVisits i hWi
        obtain ⟨pTo, hpTo⟩ := isValidPath_of_reachIn hTo
        obtain ⟨pBack, hpBack⟩ := isValidPath_of_reachIn hBack
        refine ⟨pTo, pBack, isValidPath_append hpTo hpBack, fun _ => ?_⟩
        rw [isValidPath_execPath hpTo]; exact hwPrio
      · exact ⟨[], [], ⟨hvStarSafe, rfl⟩, fun h => (hWi h).elim⟩
    choose agTo agBack hAgCycle hAgPrio using hAgCycleEx
    -- Concatenate all agent loops together:
    let agLoops : List (Fin G.actionCounts.length) →
        List (Fin (profileCount G.actionCounts)) :=
      fun is => is.flatMap fun i => agTo i ++ agBack i
    have hAgLoopsPath : ∀ is : List (Fin G.actionCounts.length),
        IsValidPath G Υ W (prodSafe G Υ W eGoal eAgent) vStar (agLoops is) vStar := by
      intro is
      induction is with
      | nil => exact ⟨hvStarSafe, rfl⟩
      | cons j rest ih =>
        exact isValidPath_append (hAgCycle j) ih
    have hAgLoopsVisit : ∀ (is : List (Fin G.actionCounts.length))
        (i : Fin G.actionCounts.length), i ∈ is →
        ∃ pos < (agLoops is).length + 1,
          execPath G Υ vStar ((agLoops is).take pos) = execPath G Υ vStar (agTo i) := by
      intro is i hi
      induction is with
      | nil => cases hi
      | cons j rest ih =>
        rcases List.mem_cons.mp hi with rfl | hmem
        · refine ⟨(agTo i).length, ?_, ?_⟩
          · simp only [agLoops, List.flatMap_cons, List.length_append]; omega
          · simp only [agLoops, List.flatMap_cons, List.append_assoc, List.take_left]
        · obtain ⟨pos, hpos, hposEq⟩ := ih hmem
          refine ⟨(agTo j ++ agBack j).length + pos, ?_, ?_⟩
          · simp only [agLoops, List.flatMap_cons, List.length_append] at hpos ⊢; omega
          · have htk : (agLoops (j :: rest)).take ((agTo j ++ agBack j).length + pos) =
                (agTo j ++ agBack j) ++ (agLoops rest).take pos := by
              change ((agTo j ++ agBack j) ++ agLoops rest).take
                  ((agTo j ++ agBack j).length + pos) = _
              rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left]
            rw [htk, execPath_append, isValidPath_execPath (hAgCycle j), hposEq]
    -- Full nonempty cycle:
    let cyc :=
      (αBase :: baseBack) ++ (gTo ++ gBack) ++ agLoops (List.finRange G.actionCounts.length)
    have hCycPos : 0 < cyc.length := by simp [cyc]
    have hCycPath : IsValidPath G Υ W (prodSafe G Υ W eGoal eAgent) vStar cyc vStar :=
      isValidPath_append (isValidPath_append hBaseCycle hGoalCycle)
        (hAgLoopsPath (List.finRange G.actionCounts.length))
    have hGoalPos : ∃ pos < cyc.length,
        (DΥ).prio (execPath G Υ vStar (cyc.take pos)).qGoal = eGoal := by
      let p := (αBase :: baseBack).length + gTo.length
      have hcycSplit : cyc = ((αBase :: baseBack) ++ gTo) ++
          (gBack ++ agLoops (List.finRange G.actionCounts.length)) := by
        simp [cyc, List.append_assoc]
      have hpLen : p = ((αBase :: baseBack) ++ gTo).length := by simp [p]; omega
      by_cases hlt : p < cyc.length
      · refine ⟨p, hlt, ?_⟩
        have htk : cyc.take p = (αBase :: baseBack) ++ gTo := by
          rw [hcycSplit, hpLen, List.take_left]
        rw [htk, execPath_append, isValidPath_execPath hBaseCycle, isValidPath_execPath hgToPath]
        exact hwGoalPrio
      · -- Only possible if `p = cyc.length`, i.e., `gBack = []` and `agLoops = []`,
        -- so `wGoal = vStar`!
        have hpEq : p = cyc.length := by
          simp only [cyc, p, List.length_append, List.length_cons] at hlt ⊢; omega
        refine ⟨0, hCycPos, ?_⟩
        have htk : cyc.take cyc.length = (αBase :: baseBack) ++ gTo := by
          rw [← hpEq, hcycSplit, hpLen, List.take_left]
        have hvEq : vStar = wGoal := by
          have h1 := isValidPath_execPath hCycPath
          rw [← List.take_length (l := cyc), htk, execPath_append,
            isValidPath_execPath hBaseCycle, isValidPath_execPath hgToPath] at h1
          exact h1.symm
        simpa [execPath, hvEq] using hwGoalPrio
    have hAgPos : ∀ i : Fin G.actionCounts.length, W i = true →
        ∃ pos < cyc.length,
          (Da i).prio ((execPath G Υ vStar (cyc.take pos)).qAgent i) = eAgent i := by
      intro i hWi
      obtain ⟨pos0, hpos0Le, hpos0Eq⟩ :=
        hAgLoopsVisit (List.finRange G.actionCounts.length) i (List.mem_finRange i)
      let pref := (αBase :: baseBack) ++ (gTo ++ gBack)
      let p := pref.length + pos0
      have htkP :
          cyc.take p = pref ++ (agLoops (List.finRange G.actionCounts.length)).take pos0 := by
        change (pref ++ agLoops (List.finRange G.actionCounts.length)).take (pref.length + pos0) = _
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
      by_cases hlt : p < cyc.length
      · refine ⟨p, hlt, ?_⟩
        rw [htkP, execPath_append, isValidPath_execPath (isValidPath_append hBaseCycle hGoalCycle),
          hpos0Eq]
        exact hAgPrio i hWi
      · have hpEq : p = cyc.length := by
          simp only [cyc, pref, p, List.length_append] at hlt ⊢; omega
        refine ⟨0, hCycPos, ?_⟩
        have hvEq : vStar = execPath G Υ vStar (agTo i) := by
          have h1 := isValidPath_execPath hCycPath
          rw [← List.take_length (l := cyc), ← hpEq, htkP, execPath_append,
            isValidPath_execPath (isValidPath_append hBaseCycle hGoalCycle), hpos0Eq] at h1
          exact h1.symm
        have h0 : execPath G Υ vStar (cyc.take 0) = execPath G Υ vStar (agTo i) := by
          change vStar = _; exact hvEq
        rw [h0]
        exact hAgPrio i hWi
    -- Extract coalition punishing selectors for every agent `d`.
    choose punAct hpunAct using fun d : Fin G.actionCounts.length => exists_punishing_selector G d
    -- Build finite-state strategy profile `σ` on state space `QMode`:
    -- `Sum.inl idx` (`idx < stem.length + cyc.length`) = on-path lasso mode;
    -- `Sum.inr ⟨d, s, q⟩` = punishing agent `d` from `(s, q)`.
    let K := stem.length
    let L := cyc.length
    have hKLPos : 0 < K + L := by omega
    let onPathVert : Fin (K + L) → ProdVert G Υ := fun idx =>
      if idx.val < K then
        execPath G Υ (prodInit G Υ) (stem.take idx.val)
      else
        execPath G Υ vStar (cyc.take (idx.val - K))
    let onPathAct : Fin (K + L) → Fin (profileCount G.actionCounts) := fun idx =>
      if h : idx.val < K then
        stem[idx.val]'h
      else
        cyc[idx.val - K]'(by omega)
    let nextIdx : Fin (K + L) → Fin (K + L) := fun idx =>
      if h : idx.val + 1 < K + L then ⟨idx.val + 1, h⟩
      else ⟨K, by omega⟩
    have hOnPathStep : ∀ idx : Fin (K + L),
        safeAction G Υ W (onPathVert idx) (onPathAct idx) = true ∧
        prodStep G Υ (onPathVert idx) (onPathAct idx) = onPathVert (nextIdx idx) := by
      intro idx
      by_cases hlt : idx.val < K
      · have hst := isValidPath_step_at hStemPath idx.val hlt
        refine ⟨by
          simpa only [onPathVert, onPathAct, hlt, ↓reduceDIte, ↓reduceIte] using hst.2.1, ?_⟩
        simp only [onPathVert, onPathAct, hlt, ↓reduceDIte, ↓reduceIte]
        rw [← hst.2.2]
        by_cases hnext : idx.val + 1 < K
        · have hne2 : idx.val + 1 < K + L := by omega
          simp only [nextIdx, hne2, ↓reduceDIte, hnext, ↓reduceIte]
        · have heqK : idx.val + 1 = K := by omega
          have hne2 : idx.val + 1 < K + L := by omega
          have hnextEq : nextIdx idx = ⟨idx.val + 1, hne2⟩ := by
            simp only [nextIdx, hne2, ↓reduceDIte]
          rw [hnextEq]
          change execPath G Υ (prodInit G Υ) (stem.take (idx.val + 1)) =
            if idx.val + 1 < K then execPath G Υ (prodInit G Υ) (stem.take (idx.val + 1))
            else execPath G Υ vStar (cyc.take (idx.val + 1 - K))
          rw [heqK]
          simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.take_zero, execPath,
            show stem.take K = stem from List.take_length]
          exact isValidPath_execPath hStemPath
      · have hltC : idx.val - K < L := by omega
        have hst := isValidPath_step_at hCycPath (idx.val - K) hltC
        refine ⟨by
          simpa only [onPathVert, onPathAct, hlt, ↓reduceDIte, ↓reduceIte] using hst.2.1, ?_⟩
        simp only [onPathVert, onPathAct, hlt, ↓reduceDIte, ↓reduceIte]
        rw [← hst.2.2]
        by_cases hne2 : idx.val + 1 < K + L
        · have hge : ¬ (idx.val + 1 < K) := by omega
          have hsub : idx.val + 1 - K = idx.val - K + 1 := by omega
          simp only [nextIdx, hne2, ↓reduceDIte, hge, ↓reduceIte, hsub]
        · have hfull : idx.val - K + 1 = L := by omega
          simp only [nextIdx, hne2, ↓reduceDIte, show ¬ (K < K) by omega, ↓reduceIte, Nat.sub_self,
            List.take_zero, execPath, hfull]
          rw [show cyc.take L = cyc from List.take_length]
          exact isValidPath_execPath hCycPath
    let QMode := Fin (K + L) ⊕ (d : Fin G.actionCounts.length) ×
      (Fin (G.statesMinusOne + 1) × Fin (Da d).numStates)
    let initMode : QMode := Sum.inl ⟨0, hKLPos⟩
    let nextMode : QMode → G.toConcurrentGame.toArenaStructure.ActionProfile → QMode :=
      fun st α =>
        match st with
        | Sum.inl idx =>
          let exp := decodeProfile G.actionCounts (onPathAct idx).val
          match (List.finRange G.actionCounts.length).find? (fun d => decide (α d ≠ exp d)) with
          | none => Sum.inl (nextIdx idx)
          | some d =>
            if W d = false then
              let v := onPathVert idx
              Sum.inr ⟨d, G.toConcurrentGame.trans v.s α, (Da d).step (v.qAgent d) v.s⟩
            else
              Sum.inl (nextIdx idx)
        | Sum.inr ⟨d, s, q⟩ =>
          Sum.inr ⟨d, G.toConcurrentGame.trans s α, (Da d).step q s⟩
    let actMode : ∀ j : Fin G.actionCounts.length, QMode → Fin (G.actionCounts[j] + 1) :=
      fun j st =>
        match st with
        | Sum.inl idx => decodeProfile G.actionCounts (onPathAct idx).val j
        | Sum.inr ⟨d, s, q⟩ => decodeProfile G.actionCounts (punAct d s q).val j
    have : Nonempty QMode := ⟨initMode⟩
    let σ : StrategyProfile G.toConcurrentGame.toArenaStructure :=
      fun j => Strategy.ofFintype nextMode (actMode j) initMode
    let ρ := runOf G.toConcurrentGame.toArenaStructure σ
    -- Compute the on-path index sequence `idxSeq t`:
    let idxSeq : ℕ → Fin (K + L) := fun t => Nat.rec ⟨0, hKLPos⟩ (fun _ x => nextIdx x) t
    have hIdxSeq_lt : ∀ t, t < K → (idxSeq t).val = t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have h1 : (idxSeq t).val = t := ih (by omega)
        have hlt2 : (idxSeq t).val + 1 < K + L := by omega
        change (nextIdx (idxSeq t)).val = t + 1
        simp only [nextIdx, hlt2, ↓reduceDIte]
        omega
    have hIdxSeq_ge : ∀ m, (idxSeq (K + m)).val = K + m % L := by
      intro m
      induction m with
      | zero =>
        by_cases hK : K = 0
        · simp [hK, idxSeq]
        · let k := K - 1
          have hkEq : K = k + 1 := by omega
          have h1 : (idxSeq k).val = k := hIdxSeq_lt k (by omega)
          have hlt2 : (idxSeq k).val + 1 < K + L := by omega
          have hstep : idxSeq K = nextIdx (idxSeq k) := by
            conv_lhs => rw [hkEq]
          rw [Nat.add_zero, Nat.zero_mod, Nat.add_zero, hstep]
          simp only [nextIdx, hlt2, ↓reduceDIte]
          omega
      | succ m ih =>
        rw [show K + (m + 1) = (K + m) + 1 by omega]
        change (nextIdx (idxSeq (K + m))).val = K + (m + 1) % L
        by_cases hwrap : m % L + 1 < L
        · have hlt2 : (idxSeq (K + m)).val + 1 < K + L := by omega
          simp only [nextIdx, hlt2, ↓reduceDIte]
          have hmod : (m + 1) % L = m % L + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega),
              Nat.mod_eq_of_lt hwrap]
          omega
        · have hmodEq : m % L + 1 = L := by
            have := Nat.mod_lt m hCycPos; omega
          have hnotlt : ¬ ((idxSeq (K + m)).val + 1 < K + L) := by omega
          simp only [nextIdx, hnotlt, ↓reduceDIte]
          have hmod0 : (m + 1) % L = 0 := by
            rw [Nat.add_mod, show (m % L + 1 % L) % L = (m % L + 1) % L by
              by_cases hL1 : L = 1
              · rw [hL1]; simp
              · rw [Nat.mod_eq_of_lt (by omega : 1 < L)], hmodEq, Nat.mod_self]
          omega
    -- Along `ρ = runOf _ σ`, the shared mode follows `Sum.inl (idxSeq t)` and the product state
    -- equals `onPathVert (idxSeq t)`:
    let modeOf : (ℕ → G.toConcurrentGame.toArenaStructure.ActionProfile) → ℕ → QMode :=
      fun acts k => Nat.rec initMode (fun r x => nextMode x (acts r)) k
    have hOnPathRun : ∀ t,
        modeOf (profileAction σ) t = Sum.inl (idxSeq t) ∧
        profileAction σ t = decodeProfile G.actionCounts (onPathAct (idxSeq t)).val ∧
        (⟨ρ.states t, DΥ.run ρ.states t, fun i => (Da i).run ρ.states t⟩ : ProdVert G Υ) =
          onPathVert (idxSeq t) := by
      intro t
      induction t with
      | zero =>
        have hact0 : profileAction σ 0 =
            decodeProfile G.actionCounts (onPathAct (idxSeq 0)).val := by
          funext j
          rw [profileAction_eq_runStateAt]
          exact Strategy.ofFintype_act_runStateAt nextMode (actMode j) initMode
            (profileAction σ) 0
        have hv0 : (⟨ρ.states 0, DΥ.run ρ.states 0, fun i => (Da i).run ρ.states 0⟩ :
            ProdVert G Υ) = onPathVert (idxSeq 0) := by
          have hInit : (⟨ρ.states 0, DΥ.run ρ.states 0, fun i => (Da i).run ρ.states 0⟩ :
              ProdVert G Υ) = prodInit G Υ := by
            ext
            · simp [ρ, runOf_states_zero, prodInit]
            · rfl
            · rfl
          rw [hInit]
          change prodInit G Υ = onPathVert ⟨0, hKLPos⟩
          unfold onPathVert
          by_cases hK0 : 0 < K
          · simp [hK0, execPath]
          · have hKz : K = 0 := by omega
            have hvEq : prodInit G Υ = vStar := by
              have h1 := isValidPath_execPath hStemPath
              have hnil : stem = [] := List.eq_nil_of_length_eq_zero hKz
              simpa [hnil, execPath] using h1
            simp [hKz, execPath, hvEq]
        exact ⟨rfl, hact0, hv0⟩
      | succ t ih =>
        obtain ⟨hm, hact, hv⟩ := ih
        have hm' : modeOf (profileAction σ) (t + 1) = Sum.inl (idxSeq (t + 1)) := by
          change nextMode (modeOf (profileAction σ) t) (profileAction σ t) = _
          rw [hm, hact]
          dsimp only [nextMode]
          have hnone : (List.finRange G.actionCounts.length).find?
              (fun d => decide (decodeProfile G.actionCounts (onPathAct (idxSeq t)).val d ≠
                decodeProfile G.actionCounts (onPathAct (idxSeq t)).val d)) = none := by
            rw [List.find?_eq_none]
            intro d _; simp
          rw [hnone]
        have hact' : profileAction σ (t + 1) =
            decodeProfile G.actionCounts (onPathAct (idxSeq (t + 1))).val := by
          funext j
          rw [profileAction_eq_runStateAt,
            Strategy.ofFintype_act_runStateAt nextMode (actMode j) initMode
              (profileAction σ) (t + 1)]
          change actMode j (modeOf (profileAction σ) (t + 1)) = _
          rw [hm']
        have hv' : (⟨ρ.states (t + 1), DΥ.run ρ.states (t + 1),
            fun i => (Da i).run ρ.states (t + 1)⟩ : ProdVert G Υ) =
            onPathVert (idxSeq (t + 1)) := by
          have hstep := (hOnPathStep (idxSeq t)).2
          rw [← hstep]
          have hsEq : ρ.states (t + 1) =
              (prodStep G Υ (onPathVert (idxSeq t)) (onPathAct (idxSeq t))).s := by
            have hs0 : ρ.states t = (onPathVert (idxSeq t)).s := congrArg ProdVert.s hv
            apply Fin.ext
            rw [ρ.state_succ t, runOf_actions]
            change G.transRaw (ρ.states t).val
              (encodeProfile G.actionCounts (profileAction σ t)) = _
            rw [hs0, hact, encodeProfile_decodeProfile G.actionCounts (onPathAct _).isLt]
            rfl
          have hqGEq : DΥ.run ρ.states (t + 1) =
              (prodStep G Υ (onPathVert (idxSeq t)) (onPathAct (idxSeq t))).qGoal := by
            have hs0 : ρ.states t = (onPathVert (idxSeq t)).s := congrArg ProdVert.s hv
            have hq0 : DΥ.run ρ.states t = (onPathVert (idxSeq t)).qGoal :=
              congrArg ProdVert.qGoal hv
            change DΥ.step (DΥ.run ρ.states t) (ρ.states t) = _
            rw [hs0, hq0]; rfl
          have hqAEq : (fun i => (Da i).run ρ.states (t + 1)) =
              (prodStep G Υ (onPathVert (idxSeq t)) (onPathAct (idxSeq t))).qAgent := by
            funext i
            have hs0 : ρ.states t = (onPathVert (idxSeq t)).s := congrArg ProdVert.s hv
            have hq0 : (Da i).run ρ.states t = (onPathVert (idxSeq t)).qAgent i :=
              congrFun (congrArg ProdVert.qAgent hv) i
            change (Da i).step ((Da i).run ρ.states t) (ρ.states t) = _
            rw [hs0, hq0]; rfl
          exact ProdVert.ext hsEq hqGEq hqAEq
        exact ⟨hm', hact', hv'⟩
    -- Prove `ρ` satisfies `Υ` and `γ_i` for every `i` with `W i = true`:
    have hOnCycSafe : ∀ t ≥ K, prodSafe G Υ W eGoal eAgent (onPathVert (idxSeq t)) := by
      intro t ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hidx := hIdxSeq_ge m
      have hnotlt : ¬ ((idxSeq (K + m)).val < K) := by omega
      simp only [onPathVert, hnotlt, ↓reduceIte]
      rw [hidx, Nat.add_sub_cancel_left]
      exact (isValidPath_step_at hCycPath (m % L) (Nat.mod_lt m hCycPos)).1
    have hSatΥ : ρ.Satisfies (G.interpretLTL Υ) := by
      rw [← gameDPW_accepts_iff_satisfies]
      obtain ⟨pos, hposLt, hposPrio⟩ := hGoalPos
      refine ⟨eGoal, heGoalEven, fun t => ?_, K, fun t ht => ?_⟩
      · let t' := K + (t + 1) * L + pos
        refine ⟨t', by
          have : t + 1 ≤ (t + 1) * L := Nat.le_mul_of_pos_right _ hCycPos
          omega, ?_⟩
        have hqEq : DΥ.run ρ.states t' = (onPathVert (idxSeq t')).qGoal :=
          congrArg ProdVert.qGoal (hOnPathRun t').2.2
        rw [hqEq]
        have hidx : (idxSeq t').val = K + pos := by
          rw [show t' = K + ((t + 1) * L + pos) by omega, hIdxSeq_ge,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hposLt]
        have hnotlt : ¬ ((idxSeq t').val < K) := by omega
        simp only [onPathVert, hnotlt, ↓reduceIte]
        rw [hidx, Nat.add_sub_cancel_left]
        exact hposPrio
      · have hqEq : DΥ.run ρ.states t = (onPathVert (idxSeq t)).qGoal :=
          congrArg ProdVert.qGoal (hOnPathRun t).2.2
        rw [hqEq]
        exact (hOnCycSafe t ht).1
    have hSatWin : ∀ i : Fin G.actionCounts.length, W i = true →
        ρ.Satisfies (G.toConcurrentGame.goal i) := by
      intro i hWi
      rw [← gameDPW_accepts_iff_satisfies]
      obtain ⟨pos, hposLt, hposPrio⟩ := hAgPos i hWi
      refine ⟨eAgent i, (hAgentEven i hWi).1, fun t => ?_, K, fun t ht => ?_⟩
      · let t' := K + (t + 1) * L + pos
        refine ⟨t', by
          have : t + 1 ≤ (t + 1) * L := Nat.le_mul_of_pos_right _ hCycPos
          omega, ?_⟩
        have hqEq : (Da i).run ρ.states t' = (onPathVert (idxSeq t')).qAgent i :=
          congrFun (congrArg ProdVert.qAgent (hOnPathRun t').2.2) i
        rw [hqEq]
        have hidx : (idxSeq t').val = K + pos := by
          rw [show t' = K + ((t + 1) * L + pos) by omega, hIdxSeq_ge,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hposLt]
        have hnotlt : ¬ ((idxSeq t').val < K) := by omega
        simp only [onPathVert, hnotlt, ↓reduceIte]
        rw [hidx, Nat.add_sub_cancel_left]
        exact hposPrio
      · have hqEq : (Da i).run ρ.states t = (onPathVert (idxSeq t)).qAgent i :=
          congrFun (congrArg ProdVert.qAgent (hOnPathRun t).2.2) i
        rw [hqEq]
        exact (hOnCycSafe t ht).2 i hWi
    -- Prove `σ ∈ NashEqCostFree`:
    refine ⟨σ, (G.toConcurrentGame.mem_nashEqCostFreeGoal_iff _ σ).mpr ⟨?_, hSatΥ⟩⟩
    rw [G.toConcurrentGame.mem_nashEqCostFree_iff]
    intro i σi' hSatDev
    by_contra hNotSat
    have hWiFalse : W i = false := by
      cases hWi : W i
      · rfl
      · exact (hNotSat (hSatWin i hWi)).elim
    let σ' := updateProfile σ i σi'
    let ρ' := runOf G.toConcurrentGame.toArenaStructure σ'
    have hDiffEx : ∃ t, profileAction σ' t ≠ profileAction σ t := by
      by_contra hSame
      push Not at hSame
      have hStatesEq : ρ'.states = ρ.states := by
        funext t
        induction t with
        | zero => simp only [ρ', ρ, runOf_states_zero]
        | succ t ih => simp only [ρ', ρ, runOf_states_succ, ih, hSame t]
      have hTraceEq : ρ'.trace = ρ.trace := funext fun t => by simp [Run.trace_apply, hStatesEq]
      have hEqSat : ρ'.Satisfies (G.toConcurrentGame.goal i) ↔
          ρ.Satisfies (G.toConcurrentGame.goal i) := by
        rw [Run.satisfies_iff, Run.satisfies_iff, hTraceEq]
      exact hNotSat (hEqSat.mp hSatDev)
    let t₀ := Nat.find hDiffEx
    have ht₀Diff : profileAction σ' t₀ ≠ profileAction σ t₀ := Nat.find_spec hDiffEx
    have ht₀Min : ∀ t < t₀, profileAction σ' t = profileAction σ t := fun t ht => by
      by_contra hne; exact Nat.find_min hDiffEx ht hne
    -- Up to `t₀`, `modeOf (profileAction σ') t = Sum.inl (idxSeq t)` and states match `ρ`:
    have hPreDev : ∀ t ≤ t₀,
        modeOf (profileAction σ') t = Sum.inl (idxSeq t) ∧
        ρ'.states t = ρ.states t ∧
        (Da i).run ρ'.states t = (Da i).run ρ.states t := by
      intro t ht
      induction t with
      | zero => exact ⟨rfl, by simp only [ρ', ρ, runOf_states_zero], rfl⟩
      | succ t ih =>
        obtain ⟨hm, hs, hq⟩ := ih (by omega)
        have hactt := ht₀Min t (by omega)
        refine ⟨?_, ?_, ?_⟩
        · change nextMode (modeOf (profileAction σ') t) (profileAction σ' t) = _
          rw [hm, hactt]
          have h0 := (hOnPathRun (t + 1)).1
          change nextMode (modeOf (profileAction σ) t) (profileAction σ t) = _ at h0
          rwa [(hOnPathRun t).1] at h0
        · simp only [ρ', ρ, runOf_states_succ, hs, hactt]
        · change (Da i).step ((Da i).run ρ'.states t) (ρ'.states t) =
            (Da i).step ((Da i).run ρ.states t) (ρ.states t)
          rw [hq, hs]
    obtain ⟨hmT0, hsT0, hqT0⟩ := hPreDev t₀ le_rfl
    -- At step `t₀`, every `j ≠ i` plays the on-path action
    -- `decodeProfile (onPathAct (idxSeq t₀)) j`:
    have hOthersT0 : ∀ j : Fin G.actionCounts.length, j ≠ i →
        profileAction σ' t₀ j = decodeProfile G.actionCounts (onPathAct (idxSeq t₀)).val j := by
      intro j hji
      rw [updateProfile_action_ne σ hji σi' t₀,
        Strategy.ofFintype_act_runStateAt nextMode (actMode j) initMode (profileAction σ') t₀]
      change actMode j (modeOf (profileAction σ') t₀) = _
      rw [hmT0]
    have hIDiffT0 : profileAction σ' t₀ i ≠
        decodeProfile G.actionCounts (onPathAct (idxSeq t₀)).val i := by
      intro heq
      apply ht₀Diff
      rw [(hOnPathRun t₀).2.1]
      funext j
      by_cases hji : j = i
      · subst hji; exact heq
      · exact hOthersT0 j hji
    -- Hence `find?` at step `t₀` returns `some i`, switching to punishment mode for `i`:
    have hFindI : (List.finRange G.actionCounts.length).find?
        (fun d => decide (profileAction σ' t₀ d ≠
          decodeProfile G.actionCounts (onPathAct (idxSeq t₀)).val d)) = some i := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp only [decide_eq_true_eq]; exact hIDiffT0,
        (List.finRange G.actionCounts.length).take i.val,
        (List.finRange G.actionCounts.length).drop (i.val + 1), ?_, ?_⟩
      · have hmem : (List.finRange G.actionCounts.length)[i.val]'(by simp) = i := by simp
        conv_lhs => rw [← List.take_append_drop i.val (List.finRange G.actionCounts.length)]
        congr 1
        rw [List.drop_eq_getElem_cons (by simp), hmem]
      · intro d hd
        have hlt : d.val < i.val := by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
          simp only [List.length_take, List.length_finRange] at hk
          simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
          omega
        have hne : d ≠ i := fun h => by subst h; omega
        rw [hOthersT0 d hne]
        simp
    -- Show `modeOf (profileAction σ') (t₀ + 1 + m) = Sum.inr ⟨i, ρ'.states ..., (Da i).run ...⟩`:
    have hPostDev : ∀ m,
        modeOf (profileAction σ') (t₀ + 1 + m) =
          Sum.inr ⟨i, ρ'.states (t₀ + 1 + m), (Da i).run ρ'.states (t₀ + 1 + m)⟩ := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.add_zero]
        change nextMode (modeOf (profileAction σ') t₀) (profileAction σ' t₀) = _
        rw [hmT0]
        dsimp only [nextMode]
        simp only [hFindI, hWiFalse, ↓reduceIte]
        have hs0 : (onPathVert (idxSeq t₀)).s = ρ'.states t₀ := by
          rw [hsT0]; exact (congrArg ProdVert.s (hOnPathRun t₀).2.2).symm
        have hq0 : (onPathVert (idxSeq t₀)).qAgent i = (Da i).run ρ'.states t₀ := by
          rw [hqT0]; exact (congrFun (congrArg ProdVert.qAgent (hOnPathRun t₀).2.2) i).symm
        rw [hs0, hq0, show ρ'.states (t₀ + 1) =
          G.toConcurrentGame.trans (ρ'.states t₀) (profileAction σ' t₀) from
            runOf_states_succ _ _ _]
        rfl
      | succ m ih =>
        rw [show t₀ + 1 + (m + 1) = (t₀ + 1 + m) + 1 by omega]
        change nextMode (modeOf (profileAction σ') (t₀ + 1 + m))
          (profileAction σ' (t₀ + 1 + m)) = _
        rw [ih]
        dsimp only [nextMode]
        rw [show ρ'.states (t₀ + 1 + m + 1) =
          G.toConcurrentGame.trans (ρ'.states (t₀ + 1 + m)) (profileAction σ' (t₀ + 1 + m)) from
            runOf_states_succ _ _ _]
        rfl
    -- Check post-deviation `(ρ'.states (t₀ + 1), (Da i).run ρ'.states (t₀ + 1))` is punished:
    have hPunT1 : isPunished G (Da i) i (pitermanNumStates_pos _)
        (ρ'.states (t₀ + 1)) ((Da i).run ρ'.states (t₀ + 1)) = true := by
      have hSafe := (safeAction_eq_true_iff G Υ W _ _).mp (hOnPathStep (idxSeq t₀)).1 i hWiFalse
        (profileAction σ' t₀ i)
      have hs0 : (onPathVert (idxSeq t₀)).s = ρ'.states t₀ := by
        rw [hsT0]; exact (congrArg ProdVert.s (hOnPathRun t₀).2.2).symm
      have hq0 : (onPathVert (idxSeq t₀)).qAgent i = (Da i).run ρ'.states t₀ := by
        rw [hqT0]; exact (congrFun (congrArg ProdVert.qAgent (hOnPathRun t₀).2.2) i).symm
      have hActUpd : profileAction σ' t₀ =
          decodeProfile G.actionCounts
            (setActionIdx G.actionCounts (onPathAct (idxSeq t₀)).val i.val
              (profileAction σ' t₀ i).val) := by
        rw [decodeProfile_setActionIdx]
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact hOthersT0 j hji
      have hs1 : (⟨G.transRaw (onPathVert (idxSeq t₀)).s.val
            (setActionIdx G.actionCounts (onPathAct (idxSeq t₀)).val i.val
              (profileAction σ' t₀ i).val), G.transRaw_lt _ _⟩ : Fin (G.statesMinusOne + 1)) =
          ρ'.states (t₀ + 1) := by
        apply Fin.ext
        rw [ρ'.state_succ t₀, runOf_actions]
        have hEnc : encodeProfile G.actionCounts (profileAction σ' t₀) =
            setActionIdx G.actionCounts (onPathAct (idxSeq t₀)).val i.val
              (profileAction σ' t₀ i).val := by
          conv_lhs => rw [hActUpd]
          exact encodeProfile_decodeProfile G.actionCounts
            (setActionIdx_lt G.actionCounts (onPathAct _).isLt _ _)
        change G.transRaw _ _ =
          G.transRaw (ρ'.states t₀).val (encodeProfile G.actionCounts (profileAction σ' t₀))
        rw [hs0, hEnc]
      have hq1 : (gameDPW G (gameAgentGoal G i)).step ((onPathVert (idxSeq t₀)).qAgent i)
            (onPathVert (idxSeq t₀)).s =
          (gameDPW G (gameAgentGoal G i)).run ρ'.states (t₀ + 1) := by
        rw [hs0, hq0]; rfl
      dsimp only at hSafe
      rw [hs1, hq1] at hSafe
      exact hSafe
    -- Apply punishing selector to conclude `¬ ρ'.Satisfies (goal i)`, contradicting `hSatDev`:
    refine hpunAct i ρ' (t₀ + 1) hPunT1 ?_ hSatDev
    intro m j hji
    rw [runOf_actions, updateProfile_action_ne σ hji σi' (t₀ + 1 + m),
      Strategy.ofFintype_act_runStateAt nextMode (actMode j) initMode
        (profileAction σ') (t₀ + 1 + m)]
    change actMode j (modeOf (profileAction σ') (t₀ + 1 + m)) = _
    rw [hPostDev m]

end

end Papers.arxiv_2307_05076

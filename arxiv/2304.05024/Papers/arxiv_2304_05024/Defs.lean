module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Kehagias, "On the Nash
   Equilibria of a Simple Discounted Duel", arXiv:2304.05024 (v1),
   https://arxiv.org/abs/2304.05024. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Static Duel States, Transitions, Histories, Stage Payoffs, and Strategies (Section 2)

This module formalizes the foundational objects of Section 2 ("The Game") of Athanasios Kehagias,
*On the Nash Equilibria of a Simple Discounted Duel* (`arXiv:2304.05024v1`):

- Players $P_1, P_2$ (`Player`) with opponent involution $P_{-n}$ (`Player.other`).
- Individual player states $\{1, 0, \tau\}$ (`PlayerState`) and the five game states
  $S = \{(1,1), (1,0), (0,1), (0,0), (\tau,\tau)\}$ (`DuelState`).
- Binary shooting actions $f_n(t) \in \{0, 1\}$ (`Bool`), action admissibility
  (`IsAdmissibleAction`, `IsAdmissibleJointAction`), and the conditional state transition
  probabilities $\Pr(s(t) \mid s(t-1), f(t))$ (`transitionProb`) from Section 2 and Figure 1.
- Finite and infinite histories (`FiniteHistory`, `InfiniteHistory`), admissibility predicates $H$
  (`IsAdmissibleFiniteHistory`) and $H^\infty$ (`IsAdmissibleInfiniteHistory`), stage payoff
  function $q_n : S \to \mathbb{R}$ (`stagePayoff`), and discounted total history payoff
  $Q_n(h) = \sum_{t=0}^\infty \gamma^t q_n(s(t))$ (`historyPayoff`).
- General and stationary strategies (`Strategy`, `StationaryStrategy`) and admissible strategy sets
  $\Sigma$ (`AdmissibleStrategies`) and $\overline{\Sigma}$ (`AdmissibleStationaryStrategies`).
-/

@[expose] public section

namespace Papers.arxiv_2304_05024

open Finset GameTheory

/-- The two players $P_1$ and $P_2$ in the static duel game. -/
inductive Player : Type
  | P1 : Player
  | P2 : Player
  deriving DecidableEq, Repr

instance instFintypePlayer : Fintype Player where
  elems := {.P1, .P2}
  complete := fun p ↦ by cases p <;> simp

/-- Standard game-theoretic opponent notation $-n$: $\mathrm{other}(P_1) = P_2$ and
$\mathrm{other}(P_2) = P_1$ (Footnote 2). -/
def Player.other : Player → Player
  | .P1 => .P2
  | .P2 => .P1

@[simp]
theorem Player.other_P1 : Player.P1.other = .P2 := rfl

@[simp]
theorem Player.other_P2 : Player.P2.other = .P1 := rfl

@[simp]
theorem Player.other_other (n : Player) : n.other.other = n := by
  cases n <;> rfl

theorem Player.other_ne (n : Player) : n.other ≠ n := by
  cases n <;> decide

@[simp]
theorem Player.forall {P : Player → Prop} : (∀ p : Player, P p) ↔ P .P1 ∧ P .P2 :=
  ⟨fun h ↦ ⟨h .P1, h .P2⟩, fun ⟨h1, h2⟩ p ↦ by cases p <;> assumption⟩

/-- Individual state $s_n(t) \in \{1, 0, \tau\}$ of player $P_n$ at round $t$:
- `alive` ($1$): $P_n$ is alive,
- `diedNow` ($0$): $P_n$ dies in the current round,
- `terminal` ($\tau$): one or both players have died in a previous round. -/
inductive PlayerState : Type
  | alive : PlayerState
  | diedNow : PlayerState
  | terminal : PlayerState
  deriving DecidableEq, Repr

/-- The state space $S = \{(1,1), (1,0), (0,1), (0,0), (\tau,\tau)\}$ of the static duel game. -/
inductive DuelState : Type
  | s11 : DuelState
  | s10 : DuelState
  | s01 : DuelState
  | s00 : DuelState
  | sTau : DuelState
  deriving DecidableEq, Repr

instance instFintypeDuelState : Fintype DuelState where
  elems := {.s11, .s10, .s01, .s00, .sTau}
  complete := fun s ↦ by cases s <;> simp

/-- Component state $s_n$ of player $P_n$ in game state $s = (s_1, s_2) \in S$. -/
def DuelState.playerState : DuelState → Player → PlayerState
  | .s11, _ => .alive
  | .s10, .P1 => .alive
  | .s10, .P2 => .diedNow
  | .s01, .P1 => .diedNow
  | .s01, .P2 => .alive
  | .s00, _ => .diedNow
  | .sTau, _ => .terminal

/-- Player-swap involution on $S$, exchanging $(1,0)$ and $(0,1)$. -/
def DuelState.swap : DuelState → DuelState
  | .s11 => .s11
  | .s10 => .s01
  | .s01 => .s10
  | .s00 => .s00
  | .sTau => .sTau

@[simp]
theorem DuelState.swap_swap (s : DuelState) : s.swap.swap = s := by
  cases s <;> rfl

@[simp]
theorem DuelState.playerState_swap (s : DuelState) (n : Player) :
    s.swap.playerState n.other = s.playerState n := by
  cases s <;> cases n <;> rfl

theorem DuelState.eq_s11_iff_forall_alive (s : DuelState) :
    s = .s11 ↔ ∀ n, s.playerState n = .alive := by
  cases s <;> simp [DuelState.playerState, Player.forall]

/-- Hit probability $p_n$ of player $P_n$. -/
def hitProb (p₁ p₂ : ℝ) : Player → ℝ
  | .P1 => p₁
  | .P2 => p₂

theorem hitProb_def (p₁ p₂ : ℝ) (n : Player) :
    hitProb p₁ p₂ n = match n with | .P1 => p₁ | .P2 => p₂ := rfl

@[simp]
theorem hitProb_P1 (p₁ p₂ : ℝ) : hitProb p₁ p₂ .P1 = p₁ := rfl

@[simp]
theorem hitProb_P2 (p₁ p₂ : ℝ) : hitProb p₁ p₂ .P2 = p₂ := rfl

@[simp]
theorem hitProb_other (p₁ p₂ : ℝ) (n : Player) :
    hitProb p₂ p₁ n.other = hitProb p₁ p₂ n := by
  cases n <;> rfl

/-- An action $a \in \{0, 1\}$ (`false` = not shooting, `true` = shooting) is admissible for
player $P_n$ in state $s$ if $s \neq (1,1)$ forces $a = 0$ (Section 2, Figure 1). -/
def IsAdmissibleAction (s : DuelState) (a : Bool) : Prop :=
  s ≠ .s11 → a = false

theorem isAdmissibleAction_def (s : DuelState) (a : Bool) :
    IsAdmissibleAction s a = (s ≠ .s11 → a = false) := rfl

theorem isAdmissibleAction_iff (s : DuelState) (a : Bool) :
    IsAdmissibleAction s a ↔ (s ≠ .s11 → a = false) := Iff.rfl

/-- A joint action $f = (f_1, f_2)$ is admissible in state $s$ if neither player shoots once the
game has left $(1,1)$. -/
def IsAdmissibleJointAction (s : DuelState) (f : Player → Bool) : Prop :=
  s ≠ .s11 → ∀ n, f n = false

theorem isAdmissibleJointAction_def (s : DuelState) (f : Player → Bool) :
    IsAdmissibleJointAction s f = (s ≠ .s11 → ∀ n, f n = false) := rfl

theorem isAdmissibleJointAction_iff (s : DuelState) (f : Player → Bool) :
    IsAdmissibleJointAction s f ↔ (s ≠ .s11 → ∀ n, f n = false) := Iff.rfl

theorem isAdmissibleJointAction_iff_forall_isAdmissibleAction (s : DuelState) (f : Player → Bool) :
    IsAdmissibleJointAction s f ↔ ∀ n, IsAdmissibleAction s (f n) :=
  ⟨fun h n hs ↦ h hs n, fun h hs n ↦ h n hs⟩

theorem isAdmissibleJointAction_iff_playerState (s : DuelState) (f : Player → Bool) :
    IsAdmissibleJointAction s f ↔ ((∃ n, s.playerState n ≠ .alive) → ∀ n, f n = false) := by
  rw [isAdmissibleJointAction_iff, ne_eq, s.eq_s11_iff_forall_alive, not_forall]

@[simp]
theorem isAdmissibleJointAction_swap (s : DuelState) (f : Player → Bool) :
    IsAdmissibleJointAction s.swap (fun n ↦ f n.other) ↔ IsAdmissibleJointAction s f := by
  simp only [isAdmissibleJointAction_iff]
  have hs : s.swap ≠ .s11 ↔ s ≠ .s11 := by cases s <;> simp [DuelState.swap]
  rw [hs]
  constructor <;> intro h hne n
  · simpa using h hne n.other
  · exact h hne n.other

/-- Conditional state transition probability $\Pr(s(t) = s' \mid s(t-1) = s, f(t) = f)$ from
Section 2 and Figure 1 (`grf01a.pdf`). -/
def transitionProb (p₁ p₂ : ℝ) (s : DuelState) (f : Player → Bool) (s' : DuelState) : ℝ :=
  match s with
  | .s11 =>
    let q₁ : ℝ := if f .P1 then p₁ else 0
    let q₂ : ℝ := if f .P2 then p₂ else 0
    match s' with
    | .s11 => (1 - q₁) * (1 - q₂)
    | .s10 => q₁ * (1 - q₂)
    | .s01 => (1 - q₁) * q₂
    | .s00 => q₁ * q₂
    | .sTau => 0
  | _ => if s' = .sTau then 1 else 0

theorem transitionProb_def (p₁ p₂ : ℝ) (s : DuelState) (f : Player → Bool) (s' : DuelState) :
    transitionProb p₁ p₂ s f s' =
      match s with
      | .s11 =>
        let q₁ : ℝ := if f .P1 then p₁ else 0
        let q₂ : ℝ := if f .P2 then p₂ else 0
        match s' with
        | .s11 => (1 - q₁) * (1 - q₂)
        | .s10 => q₁ * (1 - q₂)
        | .s01 => (1 - q₁) * q₂
        | .s00 => q₁ * q₂
        | .sTau => 0
      | _ => if s' = .sTau then 1 else 0 := rfl

@[simp]
theorem transitionProb_of_ne_s11 {p₁ p₂ : ℝ} {s : DuelState} (hs : s ≠ .s11)
    (f : Player → Bool) (s' : DuelState) :
    transitionProb p₁ p₂ s f s' = if s' = .sTau then 1 else 0 := by
  cases s <;> first | contradiction | rfl

@[simp]
theorem transitionProb_s11_sTau (p₁ p₂ : ℝ) (f : Player → Bool) :
    transitionProb p₁ p₂ .s11 f .sTau = 0 := rfl

@[simp]
theorem transitionProb_swap (p₁ p₂ : ℝ) (s : DuelState) (f : Player → Bool) (s' : DuelState) :
    transitionProb p₂ p₁ s.swap (fun n ↦ f n.other) s'.swap = transitionProb p₁ p₂ s f s' := by
  cases s <;> cases s' <;> cases h1 : f .P1 <;> cases h2 : f .P2 <;>
    simp [transitionProb, DuelState.swap, Player.other_P1, Player.other_P2, h1, h2] <;> ring

/-- All conditional state transition probabilities are nonnegative when $p_1, p_2 \in [0, 1]$. -/
theorem transitionProb_nonneg {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s : DuelState) (f : Player → Bool) (s' : DuelState) :
    0 ≤ transitionProb p₁ p₂ s f s' := by
  cases s with
  | s11 =>
    have hq₁₀ : 0 ≤ (if f .P1 then p₁ else 0) := by split_ifs <;> linarith
    have hq₁₁ : (if f .P1 then p₁ else 0) ≤ 1 := by split_ifs <;> linarith
    have hq₂₀ : 0 ≤ (if f .P2 then p₂ else 0) := by split_ifs <;> linarith
    have hq₂₁ : (if f .P2 then p₂ else 0) ≤ 1 := by split_ifs <;> linarith
    cases s' <;> dsimp [transitionProb] <;> nlinarith
  | _ =>
    dsimp [transitionProb]
    split_ifs <;> norm_num

/-- For every state $s \in S$ and joint action $f$, the conditional transition probabilities sum
to $1$ over $s' \in S$. -/
theorem sum_transitionProb_eq_one (p₁ p₂ : ℝ) (s : DuelState) (f : Player → Bool) :
    ∑ s' : DuelState, transitionProb p₁ p₂ s f s' = 1 := by
  have huniv : (univ : Finset DuelState) = {.s11, .s10, .s01, .s00, .sTau} := rfl
  rw [huniv]
  cases s <;>
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, transitionProb, ↓reduceIte] <;>
    ring

/-- Bernoulli action probability $\Pr(f_n = a \mid x_n)$ when player $P_n$ shoots with probability
$x_n \in [0, 1]$. -/
def actionProb (x : ℝ) (a : Bool) : ℝ :=
  if a then x else 1 - x

theorem actionProb_def (x : ℝ) (a : Bool) :
    actionProb x a = if a then x else 1 - x := rfl

/-- Independent joint action probability $\Pr(f = (a_1, a_2) \mid x_1, x_2)$ when players shoot
independently with probabilities $x_1, x_2$. -/
def jointActionProb (x₁ x₂ : ℝ) (f : Player → Bool) : ℝ :=
  actionProb x₁ (f .P1) * actionProb x₂ (f .P2)

theorem jointActionProb_def (x₁ x₂ : ℝ) (f : Player → Bool) :
    jointActionProb x₁ x₂ f = actionProb x₁ (f .P1) * actionProb x₂ (f .P2) := rfl

@[simp]
theorem jointActionProb_swap (x₁ x₂ : ℝ) (f : Player → Bool) :
    jointActionProb x₂ x₁ (fun n ↦ f n.other) = jointActionProb x₁ x₂ f := by
  simp only [jointActionProb_def, Player.other_P1, Player.other_P2]
  ring

theorem actionProb_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (a : Bool) :
    0 ≤ actionProb x a := by
  cases a <;> dsimp [actionProb] <;> linarith

theorem jointActionProb_nonneg {x₁ x₂ : ℝ} (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1)
    (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) (f : Player → Bool) :
    0 ≤ jointActionProb x₁ x₂ f :=
  mul_nonneg (actionProb_nonneg hx₁₀ hx₁₁ _) (actionProb_nonneg hx₂₀ hx₂₁ _)

theorem sum_jointActionProb_eq_one (x₁ x₂ : ℝ) :
    ∑ f : Player → Bool, jointActionProb x₁ x₂ f = 1 := by
  have huniv : (univ : Finset (Player → Bool)) =
      {fun _ ↦ false,
       fun p ↦ match p with | .P1 => true | .P2 => false,
       fun p ↦ match p with | .P1 => false | .P2 => true,
       fun _ ↦ true} := by
    ext f
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases hf1 : f .P1 <;> rcases hf2 : f .P2
    · left; ext p; cases p <;> simp [hf1, hf2]
    · right; right; left; ext p; cases p <;> simp [hf1, hf2]
    · right; left; ext p; cases p <;> simp [hf1, hf2]
    · right; right; right; ext p; cases p <;> simp [hf1, hf2]
  rw [huniv]
  rw [sum_insert, sum_insert, sum_insert, sum_singleton]
  · dsimp [jointActionProb, actionProb]; ring
  · simp only [mem_singleton, funext_iff, Player.forall]; decide
  · simp only [mem_insert, mem_singleton, funext_iff, Player.forall]; decide
  · simp only [mem_insert, mem_singleton, funext_iff, Player.forall]; decide

/-- Expected state transition probability from $(1,1)$ to $s'$ under mixed shooting probabilities
$(x_1, x_2)$. -/
theorem sum_jointActionProb_mul_transitionProb_s11 (p₁ p₂ x₁ x₂ : ℝ) (s' : DuelState) :
    ∑ f : Player → Bool, jointActionProb x₁ x₂ f * transitionProb p₁ p₂ .s11 f s' =
      match s' with
      | .s11 => (1 - p₁ * x₁) * (1 - p₂ * x₂)
      | .s10 => p₁ * x₁ * (1 - p₂ * x₂)
      | .s01 => (1 - p₁ * x₁) * (p₂ * x₂)
      | .s00 => (p₁ * x₁) * (p₂ * x₂)
      | .sTau => 0 := by
  have huniv : (univ : Finset (Player → Bool)) =
      {fun _ ↦ false,
       fun p ↦ match p with | .P1 => true | .P2 => false,
       fun p ↦ match p with | .P1 => false | .P2 => true,
       fun _ ↦ true} := by
    ext f
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases hf1 : f .P1 <;> rcases hf2 : f .P2
    · left; ext p; cases p <;> simp [hf1, hf2]
    · right; right; left; ext p; cases p <;> simp [hf1, hf2]
    · right; left; ext p; cases p <;> simp [hf1, hf2]
    · right; right; right; ext p; cases p <;> simp [hf1, hf2]
  rw [huniv, sum_insert, sum_insert, sum_insert, sum_singleton]
  · cases s' <;> dsimp [jointActionProb, actionProb, transitionProb] <;> ring
  · simp only [mem_singleton, funext_iff, Player.forall]; decide
  · simp only [mem_insert, mem_singleton, funext_iff, Player.forall]; decide
  · simp only [mem_insert, mem_singleton, funext_iff, Player.forall]; decide

/-- A finite history $h = s(0) f(1) s(1) \dots f(T) s(T)$ in the static duel game. -/
structure FiniteHistory where
  /-- Initial state $s(0) \in S$. -/
  s₀ : DuelState
  /-- Sequence of action-state transitions $((f(1), s(1)), \dots, (f(T), s(T)))$. -/
  steps : List ((Player → Bool) × DuelState)

/-- The initial history of length $0$ at state $s_0$. -/
def FiniteHistory.initial (s₀ : DuelState) : FiniteHistory :=
  ⟨s₀, []⟩

/-- The number of elapsed rounds $T$ in a finite history $h$. -/
def FiniteHistory.round (h : FiniteHistory) : ℕ :=
  h.steps.length

/-- The current state $s(T)$ at the end of a finite history $h$. -/
def FiniteHistory.currentState (h : FiniteHistory) : DuelState :=
  match h.steps.getLast? with
  | none => h.s₀
  | some (_, s) => s

@[simp]
theorem FiniteHistory.currentState_initial (s₀ : DuelState) :
    (FiniteHistory.initial s₀).currentState = s₀ := rfl

/-- Prepend an initial state $s_0$ and first transition $(f_1, h'.s_0)$ to a finite history $h'$. -/
def FiniteHistory.prependStep (s₀ : DuelState) (f₁ : Player → Bool) (h' : FiniteHistory) :
    FiniteHistory :=
  ⟨s₀, (f₁, h'.s₀) :: h'.steps⟩

@[simp]
theorem FiniteHistory.currentState_prependStep (s₀ : DuelState) (f₁ : Player → Bool)
    (h' : FiniteHistory) :
    (h'.prependStep s₀ f₁).currentState = h'.currentState := by
  rcases h' with ⟨s₁, _ | ⟨x, xs⟩⟩
  · rfl
  · dsimp [FiniteHistory.currentState, FiniteHistory.prependStep]
    rw [List.getLast?_cons_cons]
    rcases h : (x :: xs).getLast? with _ | ⟨_, s⟩
    · exact False.elim (List.cons_ne_nil x xs (List.getLast?_eq_none_iff.mp h))
    · rfl

@[simp]
theorem FiniteHistory.round_prependStep (s₀ : DuelState) (f₁ : Player → Bool)
    (h' : FiniteHistory) :
    (h'.prependStep s₀ f₁).round = h'.round + 1 := rfl

/-- A single transition $(s, f, s')$ is admissible if the joint action $f$ is admissible in $s$ and
$(s, f, s')$ is a positive-probability edge in Figure 1 (`grf01a.pdf`). -/
def IsAdmissibleTransition (s : DuelState) (f : Player → Bool) (s' : DuelState) : Prop :=
  IsAdmissibleJointAction s f ∧
    match s with
    | .s11 =>
      match s' with
      | .s11 => True
      | .s10 => f .P1 = true
      | .s01 => f .P2 = true
      | .s00 => f .P1 = true ∧ f .P2 = true
      | .sTau => False
    | _ => s' = .sTau

theorem isAdmissibleTransition_def (s : DuelState) (f : Player → Bool) (s' : DuelState) :
    IsAdmissibleTransition s f s' =
      (IsAdmissibleJointAction s f ∧
        match s with
        | .s11 =>
          match s' with
          | .s11 => True
          | .s10 => f .P1 = true
          | .s01 => f .P2 = true
          | .s00 => f .P1 = true ∧ f .P2 = true
          | .sTau => False
        | _ => s' = .sTau) := rfl

theorem isAdmissibleTransition_ne_sTau {s : DuelState} {f : Player → Bool} {s' : DuelState}
    (h : IsAdmissibleTransition s f s') (hs : s = .s11) : s' ≠ .sTau := by
  subst hs
  cases s' with
  | sTau => exact False.elim h.2
  | s11 | s10 | s01 | s00 => decide

theorem isAdmissibleTransition_eq_sTau_of_ne_s11 {s : DuelState} {f : Player → Bool}
    {s' : DuelState} (h : IsAdmissibleTransition s f s') (hs : s ≠ .s11) : s' = .sTau := by
  cases s with
  | s11 => exact False.elim (hs rfl)
  | s10 | s01 | s00 | sTau => exact h.2

theorem transitionProb_eq_zero_of_not_isAdmissibleTransition {p₁ p₂ : ℝ}
    {s : DuelState} {f : Player → Bool} {s' : DuelState}
    (hf : IsAdmissibleJointAction s f) (hnot : ¬ IsAdmissibleTransition s f s') :
    transitionProb p₁ p₂ s f s' = 0 := by
  cases s with
  | s11 =>
    cases s' with
    | s11 => exact False.elim (hnot ⟨hf, trivial⟩)
    | s10 =>
      cases h1 : f .P1 with
      | false => simp [transitionProb, h1]
      | true => exact False.elim (hnot ⟨hf, h1⟩)
    | s01 =>
      cases h2 : f .P2 with
      | false => simp [transitionProb, h2]
      | true => exact False.elim (hnot ⟨hf, h2⟩)
    | s00 =>
      cases h1 : f .P1 <;> cases h2 : f .P2
      · simp [transitionProb, h1, h2]
      · simp [transitionProb, h1, h2]
      · simp [transitionProb, h1, h2]
      · exact False.elim (hnot ⟨hf, h1, h2⟩)
    | sTau => rfl
  | s10 | s01 | s00 | sTau =>
    have hne : s' ≠ .sTau := fun h ↦ hnot ⟨hf, h⟩
    simp [transitionProb, hne]

/-- Under $p_1, p_2 \in (0, 1)$, a transition $(s, f, s')$ is admissible if and only if $f$ is an
admissible joint action in $s$ and $\Pr(s' \mid s, f) > 0$ (Section 2, Figure 1). -/
theorem isAdmissibleTransition_iff_pos_transitionProb {p₁ p₂ : ℝ}
    (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    (s : DuelState) (f : Player → Bool) (s' : DuelState) :
    IsAdmissibleTransition s f s' ↔
      IsAdmissibleJointAction s f ∧ 0 < transitionProb p₁ p₂ s f s' := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    cases s with
    | s11 =>
      have h1 : 0 < 1 - p₁ := sub_pos.mpr hp₁₁
      have h2 : 0 < 1 - p₂ := sub_pos.mpr hp₂₁
      cases s' with
      | s11 =>
        cases h1b : f .P1 <;> cases h2b : f .P2 <;>
          dsimp [transitionProb] <;> rw [h1b, h2b] <;> norm_num <;>
            (try assumption); positivity
      | s10 =>
        have hf1 : f .P1 = true := h.2
        cases h2b : f .P2 <;>
          dsimp [transitionProb] <;> rw [hf1, h2b] <;> norm_num <;> positivity
      | s01 =>
        have hf2 : f .P2 = true := h.2
        cases h1b : f .P1 <;>
          dsimp [transitionProb] <;> rw [h1b, hf2] <;> norm_num <;> positivity
      | s00 =>
        have hf1 : f .P1 = true := h.2.1
        have hf2 : f .P2 = true := h.2.2
        dsimp [transitionProb]
        rw [hf1, hf2]
        norm_num
        positivity
      | sTau => exact False.elim h.2
    | s10 | s01 | s00 | sTau =>
      have hs' : s' = .sTau := h.2
      subst hs'
      simp [transitionProb]
  · rintro ⟨hf, hpos⟩
    by_contra hnot
    have hz : transitionProb p₁ p₂ s f s' = 0 :=
      transitionProb_eq_zero_of_not_isAdmissibleTransition hf hnot
    linarith

/-- Inductive admissibility of a sequence of transitions starting from state $s$: every joint
action is admissible in the current state and every transition has positive probability under
$p_1, p_2 \in (0, 1)$. -/
def IsAdmissibleStepList : DuelState → List ((Player → Bool) × DuelState) → Prop
  | _, [] => True
  | s, (f, s') :: rest =>
    IsAdmissibleTransition s f s' ∧ IsAdmissibleStepList s' rest

/-- A finite history $h \in H$ is admissible if all actions and state transitions along $h$
conform to the duel game rules (Section 2). -/
def IsAdmissibleFiniteHistory (h : FiniteHistory) : Prop :=
  IsAdmissibleStepList h.s₀ h.steps

/-- An infinite history $h = s(0) f(1) s(1) f(2) s(2) \dots$ of the static duel game. -/
structure InfiniteHistory where
  /-- State trajectory $t \mapsto s(t)$ for $t \in \mathbb{N}$. -/
  state : ℕ → DuelState
  /-- Action trajectory $t \mapsto f(t+1)$ for $t \in \mathbb{N}$. -/
  action : ℕ → Player → Bool

/-- An infinite history $h \in H^\infty$ is admissible if every step conforms to the game rules. -/
def IsAdmissibleInfiniteHistory (h : InfiniteHistory) : Prop :=
  ∀ t : ℕ, IsAdmissibleTransition (h.state t) (h.action t) (h.state (t + 1))

/-- Path dichotomy for admissible infinite histories starting at $(1,1)$ (Section 2, items 1–2):
either the game remains in $(1,1)$ forever, or there is a last $(1,1)$ round $t'$ after which one
or both players die in round $t' + 1$ and the game remains in $(\tau, \tau)$ from round $t' + 2$
onward. -/
theorem IsAdmissibleInfiniteHistory.dichotomy {h : InfiniteHistory}
    (hadm : IsAdmissibleInfiniteHistory h) (h0 : h.state 0 = .s11) :
    (∀ t : ℕ, h.state t = .s11) ∨
      ∃ t' : ℕ, (∀ t ≤ t', h.state t = .s11) ∧
        (h.state (t' + 1) = .s10 ∨ h.state (t' + 1) = .s01 ∨ h.state (t' + 1) = .s00) ∧
        ∀ t ≥ t' + 2, h.state t = .sTau := by
  classical
  by_cases hall : ∀ t : ℕ, h.state t = .s11
  · exact Or.inl hall
  · push Not at hall
    let t₁ : ℕ := Nat.find hall
    have ht₁_ne : h.state t₁ ≠ .s11 := Nat.find_spec hall
    have ht₁_min : ∀ t < t₁, h.state t = .s11 := fun t ht ↦ by
      by_contra hne
      exact Nat.find_min hall ht hne
    have ht₁_pos : 0 < t₁ := by
      rcases Nat.eq_zero_or_pos t₁ with hz | hp
      · exfalso
        rw [hz] at ht₁_ne
        exact ht₁_ne h0
      · exact hp
    let t' : ℕ := t₁ - 1
    have ht₁_eq : t₁ = t' + 1 := (Nat.sub_add_cancel ht₁_pos).symm
    have hpre : ∀ t ≤ t', h.state t = .s11 := fun t ht ↦
      ht₁_min t (by omega)
    have hkill_ne11 : h.state (t' + 1) ≠ .s11 := ht₁_eq ▸ ht₁_ne
    have hkill_neTau : h.state (t' + 1) ≠ .sTau :=
      isAdmissibleTransition_ne_sTau (hadm t') (hpre t' le_rfl)
    have hkill :
        h.state (t' + 1) = .s10 ∨ h.state (t' + 1) = .s01 ∨ h.state (t' + 1) = .s00 := by
      cases hs : h.state (t' + 1) with
      | s11 => exact False.elim (hkill_ne11 hs)
      | s10 => exact Or.inl rfl
      | s01 => exact Or.inr (Or.inl rfl)
      | s00 => exact Or.inr (Or.inr rfl)
      | sTau => exact False.elim (hkill_neTau hs)
    have htau_step : ∀ k : ℕ, h.state (t' + 2 + k) = .sTau := by
      intro k
      induction k with
      | zero =>
        simpa [Nat.add_assoc] using
          isAdmissibleTransition_eq_sTau_of_ne_s11 (hadm (t' + 1)) hkill_ne11
      | succ k ih =>
        have hne : h.state (t' + 2 + k) ≠ .s11 := by
          rw [ih]
          decide
        simpa [Nat.add_assoc] using
          isAdmissibleTransition_eq_sTau_of_ne_s11 (hadm (t' + 2 + k)) hne
    have htau : ∀ t ≥ t' + 2, h.state t = .sTau := by
      intro t ht
      have heq : t = t' + 2 + (t - (t' + 2)) := (Nat.add_sub_cancel' ht).symm
      rw [heq]
      exact htau_step (t - (t' + 2))
    exact Or.inr ⟨t', hpre, hkill, htau⟩

/-- Stage payoff function $q_n : S \to \mathbb{R}$ for player $P_n$ (Section 2):
$q_n(1,1) = 1$, $q_1(1,0) = q_2(0,1) = \frac{1}{1-\gamma}$, and $0$ in all other states. -/
noncomputable def stagePayoff (γ : ℝ) (n : Player) (s : DuelState) : ℝ :=
  match s, n with
  | .s11, _ => 1
  | .s10, .P1 => 1 / (1 - γ)
  | .s10, .P2 => 0
  | .s01, .P1 => 0
  | .s01, .P2 => 1 / (1 - γ)
  | .s00, _ => 0
  | .sTau, _ => 0

@[simp]
theorem stagePayoff_s11 (γ : ℝ) (n : Player) : stagePayoff γ n .s11 = 1 := by
  cases n <;> rfl

@[simp]
theorem stagePayoff_s10_P1 (γ : ℝ) : stagePayoff γ .P1 .s10 = 1 / (1 - γ) := rfl

@[simp]
theorem stagePayoff_s10_P2 (γ : ℝ) : stagePayoff γ .P2 .s10 = 0 := rfl

@[simp]
theorem stagePayoff_s01_P1 (γ : ℝ) : stagePayoff γ .P1 .s01 = 0 := rfl

@[simp]
theorem stagePayoff_s01_P2 (γ : ℝ) : stagePayoff γ .P2 .s01 = 1 / (1 - γ) := rfl

@[simp]
theorem stagePayoff_s00 (γ : ℝ) (n : Player) : stagePayoff γ n .s00 = 0 := by
  cases n <;> rfl

@[simp]
theorem stagePayoff_sTau (γ : ℝ) (n : Player) : stagePayoff γ n .sTau = 0 := by
  cases n <;> rfl

@[simp]
theorem stagePayoff_swap (γ : ℝ) (n : Player) (s : DuelState) :
    stagePayoff γ n.other s.swap = stagePayoff γ n s := by
  cases s <;> cases n <;> rfl

theorem stagePayoff_nonneg {γ : ℝ} (hγ₁ : γ < 1) (n : Player) (s : DuelState) :
    0 ≤ stagePayoff γ n s := by
  have h1 : 0 < 1 / (1 - γ) := div_pos one_pos (sub_pos.mpr hγ₁)
  cases s <;> cases n <;> dsimp [stagePayoff] <;> linarith

theorem stagePayoff_le_inv_one_sub {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (n : Player) (s : DuelState) :
    stagePayoff γ n s ≤ 1 / (1 - γ) := by
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1 : 1 ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ hsub]
    linarith
  have h0 : 0 ≤ 1 / (1 - γ) := le_trans zero_le_one h1
  cases s <;> cases n <;> dsimp [stagePayoff] <;> linarith

/-- Total discounted payoff $Q_n(h) = \sum_{t=0}^\infty \gamma^t q_n(s(t))$ of an infinite
history $h$ for player $P_n$ (Section 2). -/
noncomputable def historyPayoff (γ : ℝ) (n : Player) (h : InfiniteHistory) : ℝ :=
  ∑' t : ℕ, γ ^ t * stagePayoff γ n (h.state t)

theorem historyPayoff_def (γ : ℝ) (n : Player) (h : InfiniteHistory) :
    historyPayoff γ n h = ∑' t : ℕ, γ ^ t * stagePayoff γ n (h.state t) := rfl

/-- The discounted history payoff series $\sum_{t=0}^\infty \gamma^t q_n(s(t))$ is summable for
every infinite history $h$ when $\gamma \in [0, 1)$. -/
theorem summable_historyPayoff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (n : Player) (h : InfiniteHistory) :
    Summable (fun t : ℕ ↦ γ ^ t * stagePayoff γ n (h.state t)) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
    (stagePayoff_nonneg hγ₁ n (h.state t))) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (1 / (1 - γ)))
  exact mul_le_mul_of_nonneg_left (stagePayoff_le_inv_one_sub hγ₀ hγ₁ n (h.state t))
    (pow_nonneg hγ₀ t)

/-- A strategy for player $P_n$ is a function $\sigma_n : H \to [0, 1]$ assigning to every finite
history $h$ the probability $\sigma_n(h)$ that $P_n$ shoots at $P_{-n}$. -/
abbrev Strategy : Type := FiniteHistory → ℝ

/-- A strategy $\sigma_n \in \Sigma$ is admissible if $\sigma_n(h) \in [0, 1]$ for all $h$ and
$\sigma_n(h) = 0$ whenever the current state of $h$ is not $(1,1)$. -/
def IsAdmissibleStrategy (σ : Strategy) : Prop :=
  (∀ h, 0 ≤ σ h ∧ σ h ≤ 1) ∧ ∀ h, h.currentState ≠ .s11 → σ h = 0

/-- The set $\Sigma$ of all admissible strategies. -/
def AdmissibleStrategies : Set Strategy :=
  {σ | IsAdmissibleStrategy σ}

theorem AdmissibleStrategies_def :
    AdmissibleStrategies = {σ | IsAdmissibleStrategy σ} := rfl

/-- Shift a strategy $\sigma$ by one observed initial transition $(s_0, f_1)$. -/
def shiftStrategy (σ : Strategy) (s₀ : DuelState) (f₁ : Player → Bool) : Strategy :=
  fun h' ↦ σ (h'.prependStep s₀ f₁)

theorem shiftStrategy_def (σ : Strategy) (s₀ : DuelState) (f₁ : Player → Bool) :
    shiftStrategy σ s₀ f₁ = fun h' ↦ σ (h'.prependStep s₀ f₁) := rfl

theorem IsAdmissibleStrategy.shift {σ : Strategy} (hσ : IsAdmissibleStrategy σ)
    (s₀ : DuelState) (f₁ : Player → Bool) :
    IsAdmissibleStrategy (shiftStrategy σ s₀ f₁) := by
  refine ⟨fun h' ↦ hσ.1 (h'.prependStep s₀ f₁), fun h' hh' ↦ ?_⟩
  apply hσ.2 (h'.prependStep s₀ f₁)
  simpa using hh'

/-- A stationary strategy $\sigma_n : S \to [0, 1]$ depends only on the current state $s \in S$. -/
abbrev StationaryStrategy : Type := DuelState → ℝ

/-- Embed a stationary strategy $\sigma_n : S \to \mathbb{R}$ as a history strategy via
$h \mapsto \sigma_n(h.\mathrm{currentState})$. -/
def StationaryStrategy.toStrategy (σ : StationaryStrategy) : Strategy :=
  fun h ↦ σ h.currentState

theorem StationaryStrategy.toStrategy_def (σ : StationaryStrategy) :
    σ.toStrategy = fun h ↦ σ h.currentState := rfl

@[simp]
theorem StationaryStrategy.shift_toStrategy (σ : StationaryStrategy)
    (s₀ : DuelState) (f₁ : Player → Bool) :
    shiftStrategy σ.toStrategy s₀ f₁ = σ.toStrategy := by
  ext h'
  simp [shiftStrategy, StationaryStrategy.toStrategy]

/-- A stationary strategy $\sigma_n \in \overline{\Sigma}$ is admissible if
$\sigma_n(1,1) \in [0, 1]$ and $\sigma_n(s) = 0$ for all $s \neq (1,1)$ (Section 3.1). -/
def IsAdmissibleStationaryStrategy (σ : StationaryStrategy) : Prop :=
  (0 ≤ σ .s11 ∧ σ .s11 ≤ 1) ∧ ∀ s, s ≠ .s11 → σ s = 0

/-- The set $\overline{\Sigma}$ of all admissible stationary strategies. -/
def AdmissibleStationaryStrategies : Set StationaryStrategy :=
  {σ | IsAdmissibleStationaryStrategy σ}

theorem AdmissibleStationaryStrategies_def :
    AdmissibleStationaryStrategies = {σ | IsAdmissibleStationaryStrategy σ} := rfl

theorem IsAdmissibleStationaryStrategy.toStrategy {σ : StationaryStrategy}
    (hσ : IsAdmissibleStationaryStrategy σ) :
    IsAdmissibleStrategy σ.toStrategy := by
  refine ⟨fun h ↦ ?_, fun h hh ↦ hσ.2 h.currentState hh⟩
  by_cases hs : h.currentState = .s11
  · simpa [StationaryStrategy.toStrategy, hs] using hσ.1
  · simp [StationaryStrategy.toStrategy, hσ.2 h.currentState hs]

theorem isAdmissibleStrategy_toStrategy_iff (σ : StationaryStrategy) :
    IsAdmissibleStrategy σ.toStrategy ↔ IsAdmissibleStationaryStrategy σ := by
  refine ⟨fun h ↦ ⟨?_, fun s hs ↦ ?_⟩, fun h ↦ h.toStrategy⟩
  · simpa [StationaryStrategy.toStrategy] using h.1 (FiniteHistory.initial .s11)
  · simpa [StationaryStrategy.toStrategy] using h.2 (FiniteHistory.initial s) hs

end Papers.arxiv_2304_05024

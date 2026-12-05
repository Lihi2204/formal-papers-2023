module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryl R. DeFord, Stewart N. Ethier, "Does
   the first-serving team have a structural advantage in pickleball?", arXiv:2303.02942,
   https://arxiv.org/abs/2303.02942v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02942.Common

/-!
# Side-Out Scoring State Space and Transition Matrices (`arXiv:2303.02942`)

State space and one-step Markov transition matrices for pickleball doubles under conventional
side-out scoring to `n ≥ 1` points (`pickleball_math_2.tex`,
Section 3), proved under standard Lean axioms:

1. **State space**: `SideOutState n := GameScore n × DoublesServer` (`4n² + 8` transient states
   and `4n² + 10` total states with the two absorbing outcomes, plus the `14`-state deuce subspace
   `Fin 3 × DoublesServer ⊕ Outcome`), `SideOutState.swap`, `sideOutInitA`, and `sideOutInitB`.
2. **Transition rules and block matrices**: `DoublesServer.next`, `DoublesServer.serveProb`,
   `sideOutWinScoreA`, `sideOutWinScoreB`, `sideOutWinTarget`, `sideOutLoseTarget`, `sideOutQ`,
   `sideOutS`, polynomial lifts `sideOutQPoly` and `sideOutSPoly`, `sideOut_submatrix_swap`, and
   explicit entry formulas across all score regimes.

## Formalization notes

None.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2303_02942

@[expose] public section

/-- Transient state space `(i, j, k)` for conventional side-out scoring to `n` points. -/
def SideOutState (n : ℕ) : Type := GameScore n × DoublesServer

/-- `DecidableEq` instance for `SideOutState n`. -/
instance instDecidableEqSideOutState (n : ℕ) : DecidableEq (SideOutState n) :=
  inferInstanceAs (DecidableEq (GameScore n × DoublesServer))

/-- `Fintype` instance for `SideOutState n`. -/
instance instFintypeSideOutState (n : ℕ) : Fintype (SideOutState n) :=
  inferInstanceAs (Fintype (GameScore n × DoublesServer))

/-- Discrete `MeasurableSpace` instance for `SideOutState n`. -/
instance instMeasurableSpaceSideOutState (n : ℕ) : MeasurableSpace (SideOutState n) := ⊤

/-- `MeasurableSingletonClass` instance for `SideOutState n`. -/
instance instMeasurableSingletonClassSideOutState (n : ℕ) :
    MeasurableSingletonClass (SideOutState n) := ⟨fun _ ↦ trivial⟩

/-- Team-swap involution `(i, j, k) ↦ (j, i, swap k)` on `SideOutState n`. -/
def SideOutState.swap (n : ℕ) : SideOutState n ≃ SideOutState n :=
  Equiv.prodCongr (GameScore.swap n) DoublesServer.swap

/-- Initial state `(0, 0, 2)` when Team A serves first under conventional side-out scoring. -/
def sideOutInitA {n : ℕ} (hn : 1 ≤ n) : SideOutState n := (GameScore.zero hn, .a2)

/-- Initial state `(0, 0, 4)` when Team B serves first under conventional side-out scoring. -/
def sideOutInitB {n : ℕ} (hn : 1 ≤ n) : SideOutState n := (GameScore.zero hn, .b2)

/-- Cyclic rotation of the doubles server after the serving team loses a rally:
`1 → 2 → 3 → 4 → 1`. -/
def DoublesServer.next : DoublesServer → DoublesServer
  | .a1 => .a2
  | .a2 => .b1
  | .b1 => .b2
  | .b2 => .a1

/-- Rally win probability of the currently serving team (`pA` for `a1`/`a2`, `pB` for
`b1`/`b2`). -/
def DoublesServer.serveProb {R : Type*} (pA pB : R) : DoublesServer → R
  | .a1 | .a2 => pA
  | .b1 | .b2 => pB

/-- Score update when Team A is serving and wins a rally in side-out scoring to `n` points. -/
def sideOutWinScoreA {n : ℕ} (s : GameScore n) : GameScore n ⊕ Outcome :=
  if hA : s.ptsA + 1 < n then
    have hB : s.ptsB < n := by rcases s.spec with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    Sum.inl (GameScore.box (s.ptsA + 1) s.ptsB hA hB)
  else if hAe : s.ptsA = n - 1 then
    if hB1 : s.ptsB + 1 < n then Sum.inr .teamA
    else if hB2 : s.ptsB = n - 1 then Sum.inl (GameScore.advA n)
    else
      have hn : n - 1 < n := by rcases s.spec with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      Sum.inl (GameScore.box (n - 1) (n - 1) hn hn)
  else Sum.inr .teamA

/-- Score update when Team B is serving and wins a rally in side-out scoring to `n` points. -/
def sideOutWinScoreB {n : ℕ} (s : GameScore n) : GameScore n ⊕ Outcome :=
  if hB : s.ptsB + 1 < n then
    have hA : s.ptsA < n := by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    Sum.inl (GameScore.box s.ptsA (s.ptsB + 1) hA hB)
  else if hBe : s.ptsB = n - 1 then
    if hA1 : s.ptsA + 1 < n then Sum.inr .teamB
    else if hA2 : s.ptsA = n - 1 then Sum.inl (GameScore.advB n)
    else
      have hn : n - 1 < n := by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      Sum.inl (GameScore.box (n - 1) (n - 1) hn hn)
  else Sum.inr .teamB

/-- One-step target state when the serving team wins a rally under side-out scoring. -/
def sideOutWinTarget (n : ℕ) (x : SideOutState n) : SideOutState n ⊕ Outcome :=
  match x.2 with
  | .a1 | .a2 => Sum.map (·, x.2) id (sideOutWinScoreA x.1)
  | .b1 | .b2 => Sum.map (·, x.2) id (sideOutWinScoreB x.1)

/-- One-step target state when the serving team loses a rally under side-out scoring. -/
def sideOutLoseTarget (n : ℕ) (x : SideOutState n) : SideOutState n ⊕ Outcome :=
  Sum.inl (x.1, x.2.next)

/-- Serving-team rally win probability at state `x : SideOutState n`. -/
def sideOutServeProb {R : Type*} (n : ℕ) (pA pB : R) (x : SideOutState n) : R :=
  x.2.serveProb pA pB

/-- Transient-to-transient block matrix `Q` for side-out scoring to `n` points over
`[CommRing R]`. -/
def sideOutQ {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    Matrix (SideOutState n) (SideOutState n) R :=
  twoBranchQ (sideOutServeProb n pA pB) (sideOutWinTarget n) (sideOutLoseTarget n)

/-- Transient-to-absorbing block matrix `S` for side-out scoring to `n` points over
`[CommRing R]`. -/
def sideOutS {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    Matrix (SideOutState n) Outcome R :=
  twoBranchS (sideOutServeProb n pA pB) (sideOutWinTarget n) (sideOutLoseTarget n)

end

public section

section StateSpace

/-- Definitional equality for `SideOutState`. -/
theorem sideOutState_def (n : ℕ) : SideOutState n = (GameScore n × DoublesServer) := rfl

/-- Extensionality for `SideOutState n`. -/
@[ext] theorem SideOutState.ext {n : ℕ} {x y : SideOutState n}
    (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

/-- Cardinality of the transient state space for side-out scoring to `n ≥ 1`: `4 * n ^ 2 + 8`. -/
theorem card_sideOutState {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SideOutState n) = 4 * n ^ 2 + 8 := by
  change Fintype.card (GameScore n × DoublesServer) = 4 * n ^ 2 + 8
  rw [Fintype.card_prod, card_gameScore hn, card_doublesServer]; ring

/-- Total state count (transient plus absorbing outcomes) for side-out scoring to `n ≥ 1`:
`4 * n ^ 2 + 10`. -/
theorem card_sideOutTotalState {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SideOutState n ⊕ Outcome) = 4 * n ^ 2 + 10 := by
  rw [Fintype.card_sum, card_sideOutState hn, card_outcome]

/-- Cardinality of the deuce/advantage Markov subspace (`3` score states × `4` servers plus `2`
absorbing outcomes = `14`). -/
theorem card_sideOutDeuceSubspace : Fintype.card (Fin 3 × DoublesServer ⊕ Outcome) = 14 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_doublesServer, card_outcome]

/-- Entrywise evaluation of `SideOutState.swap`. -/
@[simp, grind =] theorem sideOutState_swap_apply (n : ℕ) (s : GameScore n) (k : DoublesServer) :
    SideOutState.swap n (s, k) = (GameScore.swap n s, DoublesServer.swap k) := rfl

/-- Involution property of `SideOutState.swap`. -/
@[simp, grind =] theorem sideOutState_swap_swap (n : ℕ) (x : SideOutState n) :
    SideOutState.swap n (SideOutState.swap n x) = x := by
  rcases x with ⟨s, k⟩
  apply SideOutState.ext <;> [apply GameScore.ext <;> rfl; cases k <;> rfl]

/-- Definitional equality for `sideOutInitA`. -/
theorem sideOutInitA_def {n : ℕ} (hn : 1 ≤ n) : sideOutInitA hn = (GameScore.zero hn, .a2) := rfl

/-- Definitional equality for `sideOutInitB`. -/
theorem sideOutInitB_def {n : ℕ} (hn : 1 ≤ n) : sideOutInitB hn = (GameScore.zero hn, .b2) := rfl

/-- Swapping teams sends `sideOutInitA` to `sideOutInitB`. -/
@[simp, grind =] theorem sideOutState_swap_initA {n : ℕ} (hn : 1 ≤ n) :
    SideOutState.swap n (sideOutInitA hn) = sideOutInitB hn := by
  apply SideOutState.ext <;> simp [sideOutInitA, sideOutInitB]

/-- Swapping teams sends `sideOutInitB` to `sideOutInitA`. -/
@[simp, grind =] theorem sideOutState_swap_initB {n : ℕ} (hn : 1 ≤ n) :
    SideOutState.swap n (sideOutInitB hn) = sideOutInitA hn := by
  apply SideOutState.ext <;> simp [sideOutInitA, sideOutInitB]

end StateSpace

section TransitionMaps

/-- Server rotation from `.a1` to `.a2`. -/
@[simp, grind =] theorem doublesServer_next_a1 : DoublesServer.next .a1 = .a2 := rfl
/-- Server rotation from `.a2` to `.b1`. -/
@[simp, grind =] theorem doublesServer_next_a2 : DoublesServer.next .a2 = .b1 := rfl
/-- Server rotation from `.b1` to `.b2`. -/
@[simp, grind =] theorem doublesServer_next_b1 : DoublesServer.next .b1 = .b2 := rfl
/-- Server rotation from `.b2` to `.a1`. -/
@[simp, grind =] theorem doublesServer_next_b2 : DoublesServer.next .b2 = .a1 := rfl

/-- `DoublesServer.next` has no fixed points. -/
theorem doublesServer_next_ne (k : DoublesServer) : k.next ≠ k := by cases k <;> decide

/-- Team-swap equivariance of `DoublesServer.next`. -/
@[simp, grind =] theorem doublesServer_next_swap (k : DoublesServer) :
    DoublesServer.swap k.next = (DoublesServer.swap k).next := by cases k <;> rfl

/-- Serving win probability at `.a1`. -/
@[simp, grind =] theorem doublesServer_serveProb_a1 {R : Type*} (pA pB : R) :
    DoublesServer.serveProb pA pB .a1 = pA := rfl
/-- Serving win probability at `.a2`. -/
@[simp, grind =] theorem doublesServer_serveProb_a2 {R : Type*} (pA pB : R) :
    DoublesServer.serveProb pA pB .a2 = pA := rfl
/-- Serving win probability at `.b1`. -/
@[simp, grind =] theorem doublesServer_serveProb_b1 {R : Type*} (pA pB : R) :
    DoublesServer.serveProb pA pB .b1 = pB := rfl
/-- Serving win probability at `.b2`. -/
@[simp, grind =] theorem doublesServer_serveProb_b2 {R : Type*} (pA pB : R) :
    DoublesServer.serveProb pA pB .b2 = pB := rfl

/-- Team-swap equivariance of `DoublesServer.serveProb`. -/
@[simp, grind =] theorem doublesServer_serveProb_swap {R : Type*} (pA pB : R)
    (k : DoublesServer) :
    DoublesServer.serveProb pA pB (DoublesServer.swap k) = DoublesServer.serveProb pB pA k := by
  cases k <;> rfl

/-- Team-swap equivariance between `sideOutWinScoreB` and `sideOutWinScoreA`. -/
theorem sideOutWinScoreB_swap {n : ℕ} (s : GameScore n) :
    sideOutWinScoreB (GameScore.swap n s) =
      Sum.map (GameScore.swap n) Outcome.swap (sideOutWinScoreA s) := by
  dsimp only [sideOutWinScoreB, sideOutWinScoreA]
  simp only [GameScore.swap_ptsA, GameScore.swap_ptsB]
  by_cases hA1 : s.ptsA + 1 < n
  · simp only [hA1, ↓reduceDIte, Sum.map_inl]; rfl
  · simp only [hA1, ↓reduceDIte]
    by_cases hA2 : s.ptsA = n - 1
    · simp only [hA2, ↓reduceDIte]
      by_cases hB1 : s.ptsB + 1 < n
      · simp only [hB1, ↓reduceDIte, Sum.map_inr]; rfl
      · simp only [hB1, ↓reduceDIte]
        by_cases hB2 : s.ptsB = n - 1 <;> simp only [hB2, ↓reduceDIte, Sum.map_inl] <;> rfl
    · simp only [hA2, ↓reduceDIte, Sum.map_inr]; rfl

/-- Team-swap equivariance between `sideOutWinScoreA` and `sideOutWinScoreB`. -/
theorem sideOutWinScoreA_swap {n : ℕ} (s : GameScore n) :
    sideOutWinScoreA (GameScore.swap n s) =
      Sum.map (GameScore.swap n) Outcome.swap (sideOutWinScoreB s) := by
  have h := sideOutWinScoreB_swap (GameScore.swap n s)
  have hswap : GameScore.swap n (GameScore.swap n s) = s := by apply GameScore.ext <;> rfl
  rw [hswap] at h
  refine Eq.trans ?_ (congrArg (Sum.map (GameScore.swap n) Outcome.swap) h.symm)
  cases sideOutWinScoreA (GameScore.swap n s) with
  | inl _ => exact congrArg Sum.inl (by apply GameScore.ext <;> rfl)
  | inr a => exact congrArg Sum.inr (by cases a <;> rfl)

section WinScoreCases

/-- Score transition for Team A winning a rally when `s.ptsA + 1 < n`. -/
theorem sideOutWinScoreA_lt {n : ℕ} (s : GameScore n) (hA : s.ptsA + 1 < n) :
    ∃ (hB : s.ptsB < n),
      sideOutWinScoreA s = Sum.inl (GameScore.box (s.ptsA + 1) s.ptsB hA hB) :=
  ⟨by rcases s.spec with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega,
    by dsimp only [sideOutWinScoreA]; rw [dite_eq_left_of_eq_true (eq_true hA)]⟩

/-- Score transition for Team A winning a rally at `(n - 1, j)` with `j + 1 < n`. -/
theorem sideOutWinScoreA_pred_lt {n : ℕ} (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB + 1 < n) : sideOutWinScoreA s = Sum.inr .teamA := by
  dsimp only [sideOutWinScoreA]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hA), dite_eq_left_of_eq_true (eq_true hB)]

/-- Score transition for Team A winning a rally at deuce `(n - 1, n - 1)`. -/
theorem sideOutWinScoreA_deuce {n : ℕ} (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB = n - 1) :
    sideOutWinScoreA s = Sum.inl (GameScore.advA n) := by
  dsimp only [sideOutWinScoreA]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hA), dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hB)]

/-- Score transition for Team A winning a rally from advantage Team B `(n - 1, n)`. -/
theorem sideOutWinScoreA_advB {n : ℕ} (hn : 1 ≤ n) :
    sideOutWinScoreA (GameScore.advB n) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
        (Nat.sub_lt hn Nat.zero_lt_one)) := by
  have hA : (GameScore.advB n).ptsA = n - 1 := rfl
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [sideOutWinScoreA]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hA), dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Score transition for Team A winning a rally from advantage Team A `(n, n - 1)`. -/
theorem sideOutWinScoreA_advA {n : ℕ} (hn : 1 ≤ n) :
    sideOutWinScoreA (GameScore.advA n) = Sum.inr .teamA := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  dsimp only [sideOutWinScoreA]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Score transition for Team B winning a rally when `s.ptsB + 1 < n`. -/
theorem sideOutWinScoreB_lt {n : ℕ} (s : GameScore n) (hB : s.ptsB + 1 < n) :
    ∃ (hA : s.ptsA < n),
      sideOutWinScoreB s = Sum.inl (GameScore.box s.ptsA (s.ptsB + 1) hA hB) :=
  ⟨by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega,
    by dsimp only [sideOutWinScoreB]; rw [dite_eq_left_of_eq_true (eq_true hB)]⟩

/-- Score transition for Team B winning a rally at `(i, n - 1)` with `i + 1 < n`. -/
theorem sideOutWinScoreB_pred_lt {n : ℕ} (s : GameScore n)
    (hA : s.ptsA + 1 < n) (hB : s.ptsB = n - 1) : sideOutWinScoreB s = Sum.inr .teamB := by
  dsimp only [sideOutWinScoreB]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hB), dite_eq_left_of_eq_true (eq_true hA)]

/-- Score transition for Team B winning a rally at deuce `(n - 1, n - 1)`. -/
theorem sideOutWinScoreB_deuce {n : ℕ} (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB = n - 1) :
    sideOutWinScoreB s = Sum.inl (GameScore.advB n) := by
  dsimp only [sideOutWinScoreB]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hB), dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hA)]

/-- Score transition for Team B winning a rally from advantage Team B `(n - 1, n)`. -/
theorem sideOutWinScoreB_advB {n : ℕ} (hn : 1 ≤ n) :
    sideOutWinScoreB (GameScore.advB n) = Sum.inr .teamB := by
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [sideOutWinScoreB]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Score transition for Team B winning a rally from advantage Team A `(n, n - 1)`. -/
theorem sideOutWinScoreB_advA {n : ℕ} (hn : 1 ≤ n) :
    sideOutWinScoreB (GameScore.advA n) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
        (Nat.sub_lt hn Nat.zero_lt_one)) := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  have hB : (GameScore.advA n).ptsB = n - 1 := rfl
  dsimp only [sideOutWinScoreB]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hB), dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

end WinScoreCases

/-- Winning and losing a rally always lead to distinct target states in side-out scoring. -/
theorem sideOutWinTarget_ne_loseTarget (n : ℕ) (x : SideOutState n) :
    sideOutWinTarget n x ≠ sideOutLoseTarget n x := by
  rcases x with ⟨s, k⟩
  dsimp only [sideOutWinTarget, sideOutLoseTarget]
  cases k with
  | a1 | a2 =>
    cases sideOutWinScoreA s with
    | inl _ => intro h; exact (doublesServer_next_ne _).symm (congrArg Prod.snd (Sum.inl.inj h))
    | inr _ => simp [Sum.map]
  | b1 | b2 =>
    cases sideOutWinScoreB s with
    | inl _ => intro h; exact (doublesServer_next_ne _).symm (congrArg Prod.snd (Sum.inl.inj h))
    | inr _ => simp [Sum.map]

/-- Team-swap equivariance of `sideOutWinTarget`. -/
theorem sideOutWinTarget_swap (n : ℕ) (x : SideOutState n) :
    sideOutWinTarget n (SideOutState.swap n x) =
      Sum.map (SideOutState.swap n) Outcome.swap (sideOutWinTarget n x) := by
  rcases x with ⟨s, k⟩
  cases k <;> simp only [sideOutState_swap_apply, doublesServer_swap_a1, doublesServer_swap_a2,
    doublesServer_swap_b1, doublesServer_swap_b2, sideOutWinTarget, sideOutWinScoreB_swap,
    sideOutWinScoreA_swap]
  all_goals first | (cases sideOutWinScoreA s <;> rfl) | (cases sideOutWinScoreB s <;> rfl)

/-- Team-swap equivariance of `sideOutLoseTarget`. -/
theorem sideOutLoseTarget_swap (n : ℕ) (x : SideOutState n) :
    sideOutLoseTarget n (SideOutState.swap n x) =
      Sum.map (SideOutState.swap n) Outcome.swap (sideOutLoseTarget n x) := by
  rcases x with ⟨s, k⟩; cases k <;> rfl

/-- Entrywise evaluation of `sideOutLoseTarget`. -/
@[simp, grind =] theorem sideOutLoseTarget_apply (n : ℕ) (x : SideOutState n) :
    sideOutLoseTarget n x = Sum.inl (x.1, x.2.next) := rfl

/-- Entrywise evaluation of `sideOutServeProb`. -/
@[simp, grind =] theorem sideOutServeProb_apply {R : Type*} (n : ℕ) (pA pB : R)
    (x : SideOutState n) : sideOutServeProb n pA pB x = x.2.serveProb pA pB := rfl

/-- Team-swap equivariance of `sideOutServeProb`. -/
theorem sideOutServeProb_swap {R : Type*} (n : ℕ) (pA pB : R) (x : SideOutState n) :
    sideOutServeProb n pA pB (SideOutState.swap n x) = sideOutServeProb n pB pA x := by
  rcases x with ⟨s, k⟩; exact doublesServer_serveProb_swap pA pB k

/-- Definitional equality for `sideOutQ`. -/
theorem sideOutQ_def {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    sideOutQ n pA pB =
      twoBranchQ (sideOutServeProb n pA pB) (sideOutWinTarget n) (sideOutLoseTarget n) := rfl

/-- Definitional equality for `sideOutS`. -/
theorem sideOutS_def {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    sideOutS n pA pB =
      twoBranchS (sideOutServeProb n pA pB) (sideOutWinTarget n) (sideOutLoseTarget n) := rfl

/-- Polynomial-entry transient block matrix `Q(pA, pB)` over `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def sideOutQPoly (n : ℕ) :
    Matrix (SideOutState n) (SideOutState n) (MvPolynomial (Fin 2) ℝ) :=
  sideOutQ n polyPA polyPB

/-- Definitional equality for `sideOutQPoly`. -/
theorem sideOutQPoly_def (n : ℕ) : sideOutQPoly n = sideOutQ n polyPA polyPB := by
  unfold sideOutQPoly; rfl

/-- Polynomial-entry absorbing block matrix `S(pA, pB)` over `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def sideOutSPoly (n : ℕ) :
    Matrix (SideOutState n) Outcome (MvPolynomial (Fin 2) ℝ) :=
  sideOutS n polyPA polyPB

/-- Definitional equality for `sideOutSPoly`. -/
theorem sideOutSPoly_def (n : ℕ) : sideOutSPoly n = sideOutS n polyPA polyPB := by
  unfold sideOutSPoly; rfl

/-- Entrywise evaluation of `sideOutQ`. -/
@[simp, grind =] theorem sideOutQ_apply {R : Type*} [CommRing R] (n : ℕ) (pA pB : R)
    (x y : SideOutState n) :
    sideOutQ n pA pB x y =
      if Sum.inl y = sideOutWinTarget n x then sideOutServeProb n pA pB x
      else if Sum.inl y = sideOutLoseTarget n x then 1 - sideOutServeProb n pA pB x
      else 0 := rfl

/-- Entrywise evaluation of `sideOutS`. -/
@[simp, grind =] theorem sideOutS_apply {R : Type*} [CommRing R] (n : ℕ) (pA pB : R)
    (x : SideOutState n) (a : Outcome) :
    sideOutS n pA pB x a =
      if Sum.inr a = sideOutWinTarget n x then sideOutServeProb n pA pB x
      else if Sum.inr a = sideOutLoseTarget n x then 1 - sideOutServeProb n pA pB x
      else 0 := rfl

/-- Specialization of `sideOutQPoly` at `(pA, pB) : ℝ × ℝ`. -/
theorem sideOutQPoly_map (n : ℕ) (pA pB : ℝ) :
    (sideOutQPoly n).map (MvPolynomial.eval ![pA, pB]) = sideOutQ n pA pB := by
  dsimp only [sideOutQPoly, sideOutQ]; rw [twoBranchQ_map]
  congr 1; ext ⟨s, k⟩; cases k <;> simp [sideOutServeProb]

/-- Specialization of `sideOutSPoly` at `(pA, pB) : ℝ × ℝ`. -/
theorem sideOutSPoly_map (n : ℕ) (pA pB : ℝ) :
    (sideOutSPoly n).map (MvPolynomial.eval ![pA, pB]) = sideOutS n pA pB := by
  dsimp only [sideOutSPoly, sideOutS]; rw [twoBranchS_map]
  congr 1; ext ⟨s, k⟩; cases k <;> simp [sideOutServeProb]

/-- Team-swap equivariance for `sideOutQ`. -/
theorem sideOutQ_submatrix_swap {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    (sideOutQ n pA pB).submatrix (SideOutState.swap n) (SideOutState.swap n) =
      sideOutQ n pB pA :=
  twoBranchQ_submatrix (SideOutState.swap n) Outcome.swap (sideOutServeProb n pA pB)
    (sideOutServeProb n pB pA) (sideOutWinTarget n) (sideOutLoseTarget n)
    (sideOutWinTarget_swap n) (sideOutLoseTarget_swap n)
    (fun x ↦ (sideOutServeProb_swap n pA pB x).symm)

/-- Team-swap equivariance for `sideOutS`. -/
theorem sideOutS_submatrix_swap {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    (sideOutS n pA pB).submatrix (SideOutState.swap n) Outcome.swap = sideOutS n pB pA :=
  twoBranchS_submatrix (SideOutState.swap n) Outcome.swap (sideOutServeProb n pA pB)
    (sideOutServeProb n pB pA) (sideOutWinTarget n) (sideOutLoseTarget n)
    (sideOutWinTarget_swap n) (sideOutLoseTarget_swap n)
    (fun x ↦ (sideOutServeProb_swap n pA pB x).symm)

/-- Simultaneous team-swap equivariance for `(sideOutQ, sideOutS)`. -/
theorem sideOut_submatrix_swap {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    (sideOutQ n pA pB).submatrix (SideOutState.swap n) (SideOutState.swap n) =
        sideOutQ n pB pA ∧
      (sideOutS n pA pB).submatrix (SideOutState.swap n) Outcome.swap = sideOutS n pB pA :=
  ⟨sideOutQ_submatrix_swap n pA pB, sideOutS_submatrix_swap n pA pB⟩

section MatrixBlockCases

private lemma sideOutQ_lose_entry {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    (s : GameScore n) (k : DoublesServer) :
    sideOutQ n pA pB (s, k) (s, k.next) = 1 - k.serveProb pA pB :=
  twoBranchQ_of_loseTarget rfl (sideOutWinTarget_ne_loseTarget n _)

private lemma sideOutQ_win_entry {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {s : GameScore n} {y : SideOutState n} (k : DoublesServer)
    (h : sideOutWinTarget n (s, k) = Sum.inl y) :
    sideOutQ n pA pB (s, k) y = k.serveProb pA pB :=
  twoBranchQ_of_winTarget h

private lemma sideOutS_win_entry {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {s : GameScore n} {a : Outcome} (k : DoublesServer)
    (h : sideOutWinTarget n (s, k) = Sum.inr a) :
    sideOutS n pA pB (s, k) a = k.serveProb pA pB :=
  twoBranchS_of_winTarget h

private lemma soMatrix_qq {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {s sA sB : GameScore n}
    (hwA : sideOutWinScoreA s = Sum.inl sA) (hwB : sideOutWinScoreB s = Sum.inl sB) :
    sideOutQ n pA pB (s, .a1) (sA, .a1) = pA ∧ sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutQ n pA pB (s, .a2) (sA, .a2) = pA ∧ sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutQ n pA pB (s, .b1) (sB, .b1) = pB ∧ sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutQ n pA pB (s, .b2) (sB, .b2) = pB ∧ sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  ⟨sideOutQ_win_entry pA pB .a1 (by dsimp [sideOutWinTarget]; rw [hwA]; rfl),
    sideOutQ_lose_entry pA pB s .a1,
    sideOutQ_win_entry pA pB .a2 (by dsimp [sideOutWinTarget]; rw [hwA]; rfl),
    sideOutQ_lose_entry pA pB s .a2,
    sideOutQ_win_entry pA pB .b1 (by dsimp [sideOutWinTarget]; rw [hwB]; rfl),
    sideOutQ_lose_entry pA pB s .b1,
    sideOutQ_win_entry pA pB .b2 (by dsimp [sideOutWinTarget]; rw [hwB]; rfl),
    sideOutQ_lose_entry pA pB s .b2⟩

private lemma soMatrix_qs {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {s sA : GameScore n} {aB : Outcome}
    (hwA : sideOutWinScoreA s = Sum.inl sA) (hwB : sideOutWinScoreB s = Sum.inr aB) :
    sideOutQ n pA pB (s, .a1) (sA, .a1) = pA ∧ sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutQ n pA pB (s, .a2) (sA, .a2) = pA ∧ sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutS n pA pB (s, .b1) aB = pB ∧ sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutS n pA pB (s, .b2) aB = pB ∧ sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  ⟨sideOutQ_win_entry pA pB .a1 (by dsimp [sideOutWinTarget]; rw [hwA]; rfl),
    sideOutQ_lose_entry pA pB s .a1,
    sideOutQ_win_entry pA pB .a2 (by dsimp [sideOutWinTarget]; rw [hwA]; rfl),
    sideOutQ_lose_entry pA pB s .a2,
    sideOutS_win_entry pA pB .b1 (by dsimp [sideOutWinTarget]; rw [hwB]; rfl),
    sideOutQ_lose_entry pA pB s .b1,
    sideOutS_win_entry pA pB .b2 (by dsimp [sideOutWinTarget]; rw [hwB]; rfl),
    sideOutQ_lose_entry pA pB s .b2⟩

private lemma soMatrix_sq {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {s sB : GameScore n} {aA : Outcome}
    (hwA : sideOutWinScoreA s = Sum.inr aA) (hwB : sideOutWinScoreB s = Sum.inl sB) :
    sideOutS n pA pB (s, .a1) aA = pA ∧ sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutS n pA pB (s, .a2) aA = pA ∧ sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutQ n pA pB (s, .b1) (sB, .b1) = pB ∧ sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutQ n pA pB (s, .b2) (sB, .b2) = pB ∧ sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  ⟨sideOutS_win_entry pA pB .a1 (by dsimp [sideOutWinTarget]; rw [hwA]; rfl),
    sideOutQ_lose_entry pA pB s .a1,
    sideOutS_win_entry pA pB .a2 (by dsimp [sideOutWinTarget]; rw [hwA]; rfl),
    sideOutQ_lose_entry pA pB s .a2,
    sideOutQ_win_entry pA pB .b1 (by dsimp [sideOutWinTarget]; rw [hwB]; rfl),
    sideOutQ_lose_entry pA pB s .b1,
    sideOutQ_win_entry pA pB .b2 (by dsimp [sideOutWinTarget]; rw [hwB]; rfl),
    sideOutQ_lose_entry pA pB s .b2⟩

/-- Exact `Q` entries for `i, j ∈ {0, ..., n - 2}` in conventional side-out scoring. -/
theorem sideOutMatrix_lt_lt {R : Type*} [CommRing R] {n i j : ℕ} (pA pB : R)
    (hi : i + 1 < n) (hj : j + 1 < n) :
    let s := GameScore.box (n := n) i j (by omega) (by omega)
    let sA := GameScore.box (n := n) (i + 1) j hi (by omega)
    let sB := GameScore.box (n := n) i (j + 1) (by omega) hj
    sideOutQ n pA pB (s, .a1) (sA, .a1) = pA ∧ sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutQ n pA pB (s, .a2) (sA, .a2) = pA ∧ sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutQ n pA pB (s, .b1) (sB, .b1) = pB ∧ sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutQ n pA pB (s, .b2) (sB, .b2) = pB ∧ sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  soMatrix_qq pA pB (sideOutWinScoreA_lt _ hi).2 (sideOutWinScoreB_lt _ hj).2

/-- Exact `Q` and `S` entries for `i ∈ {0, ..., n - 2}` and `j = n - 1` in conventional side-out
scoring. -/
theorem sideOutMatrix_lt_pred {R : Type*} [CommRing R] {n i : ℕ} (pA pB : R)
    (hi : i + 1 < n) :
    let s := GameScore.box (n := n) i (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (i + 1) (n - 1) hi (by omega)
    sideOutQ n pA pB (s, .a1) (sNext, .a1) = pA ∧
      sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutQ n pA pB (s, .a2) (sNext, .a2) = pA ∧
      sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutS n pA pB (s, .b1) .teamB = pB ∧ sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutS n pA pB (s, .b2) .teamB = pB ∧ sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  soMatrix_qs pA pB (sideOutWinScoreA_lt _ hi).2 (sideOutWinScoreB_pred_lt _ hi rfl)

/-- Exact `Q` and `S` entries for `i = n - 1` and `j ∈ {0, ..., n - 2}` in conventional side-out
scoring. -/
theorem sideOutMatrix_pred_lt {R : Type*} [CommRing R] {n j : ℕ} (pA pB : R)
    (hj : j + 1 < n) :
    let s := GameScore.box (n := n) (n - 1) j (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (j + 1) (by omega) hj
    sideOutS n pA pB (s, .a1) .teamA = pA ∧ sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutS n pA pB (s, .a2) .teamA = pA ∧ sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutQ n pA pB (s, .b1) (sNext, .b1) = pB ∧
      sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutQ n pA pB (s, .b2) (sNext, .b2) = pB ∧
      sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  soMatrix_sq pA pB (sideOutWinScoreA_pred_lt _ rfl hj) (sideOutWinScoreB_lt _ hj).2

/-- Exact `Q` entries at deuce `(n - 1, n - 1)` in conventional side-out scoring (`1 ≤ n`). -/
theorem sideOutMatrix_deuce {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    sideOutQ n pA pB (s, .a1) (GameScore.advA n, .a1) = pA ∧
      sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutQ n pA pB (s, .a2) (GameScore.advA n, .a2) = pA ∧
      sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutQ n pA pB (s, .b1) (GameScore.advB n, .b1) = pB ∧
      sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutQ n pA pB (s, .b2) (GameScore.advB n, .b2) = pB ∧
      sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  soMatrix_qq pA pB (sideOutWinScoreA_deuce _ rfl rfl) (sideOutWinScoreB_deuce _ rfl rfl)

/-- Exact `Q` and `S` entries at advantage Team B `(n - 1, n)` in conventional side-out scoring
(`1 ≤ n`). -/
theorem sideOutMatrix_advB {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.advB n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    sideOutQ n pA pB (s, .a1) (deuce, .a1) = pA ∧
      sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutQ n pA pB (s, .a2) (deuce, .a2) = pA ∧
      sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutS n pA pB (s, .b1) .teamB = pB ∧ sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutS n pA pB (s, .b2) .teamB = pB ∧ sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  soMatrix_qs pA pB (sideOutWinScoreA_advB hn) (sideOutWinScoreB_advB hn)

/-- Exact `Q` and `S` entries at advantage Team A `(n, n - 1)` in conventional side-out scoring
(`1 ≤ n`). -/
theorem sideOutMatrix_advA {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.advA n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    sideOutS n pA pB (s, .a1) .teamA = pA ∧ sideOutQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      sideOutS n pA pB (s, .a2) .teamA = pA ∧ sideOutQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      sideOutQ n pA pB (s, .b1) (deuce, .b1) = pB ∧
      sideOutQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      sideOutQ n pA pB (s, .b2) (deuce, .b2) = pB ∧
      sideOutQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  soMatrix_sq pA pB (sideOutWinScoreA_advA hn) (sideOutWinScoreB_advA hn)

end MatrixBlockCases

end TransitionMaps

end

end Papers.arxiv_2303_02942

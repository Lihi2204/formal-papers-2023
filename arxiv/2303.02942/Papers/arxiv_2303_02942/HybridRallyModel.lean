module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryl R. DeFord, Stewart N. Ethier, "Does
   the first-serving team have a structural advantage in pickleball?", arXiv:2303.02942,
   https://arxiv.org/abs/2303.02942v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02942.Common

/-! # Hybrid Rally Scoring State Space and Transition Matrices (`arXiv:2303.02942`, Section 5)
State space `HybridRallyState n`, team-swap involution, one-step score/target transitions, and
block transition matrices `hrQ`, `hrS`, `hrQPoly`, `hrSPoly` for hybrid rally scoring to `n`
points. Formalization notes: None. -/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2303_02942

section StateSpace

@[expose] public section

/-- Transient state space `(i, j, k)` for hybrid rally scoring to `n` points. -/
def HybridRallyState (n : ℕ) : Type := GameScore n × DoublesServer

/-- `DecidableEq` instance for `HybridRallyState n`. -/
instance instDecidableEqHybridRallyState (n : ℕ) : DecidableEq (HybridRallyState n) :=
  inferInstanceAs (DecidableEq (GameScore n × DoublesServer))

/-- `Fintype` instance for `HybridRallyState n`. -/
instance instFintypeHybridRallyState (n : ℕ) : Fintype (HybridRallyState n) :=
  inferInstanceAs (Fintype (GameScore n × DoublesServer))

/-- Discrete `MeasurableSpace` instance for `HybridRallyState n`. -/
instance instMeasurableSpaceHybridRallyState (n : ℕ) : MeasurableSpace (HybridRallyState n) := ⊤

/-- `MeasurableSingletonClass` instance for `HybridRallyState n`. -/
instance instMeasurableSingletonClassHybridRallyState (n : ℕ) :
    MeasurableSingletonClass (HybridRallyState n) := ⟨fun _ ↦ trivial⟩

/-- Team-swap involution `(i, j, k) ↦ (j, i, swap k)` on `HybridRallyState n`. -/
def HybridRallyState.swap (n : ℕ) : HybridRallyState n ≃ HybridRallyState n :=
  Equiv.prodCongr (GameScore.swap n) DoublesServer.swap

/-- Initial state `(0, 0, 2)` when Team A serves first under hybrid rally scoring. -/
def hrInitA {n : ℕ} (hn : 1 ≤ n) : HybridRallyState n := (GameScore.zero hn, .a2)

/-- Initial state `(0, 0, 4)` when Team B serves first under hybrid rally scoring. -/
def hrInitB {n : ℕ} (hn : 1 ≤ n) : HybridRallyState n := (GameScore.zero hn, .b2)

end

public section

/-- Definitional equality for `HybridRallyState`. -/
theorem hybridRallyState_def (n : ℕ) : HybridRallyState n = (GameScore n × DoublesServer) := rfl

/-- Extensionality for `HybridRallyState n`. -/
@[ext] theorem HybridRallyState.ext {n : ℕ} {x y : HybridRallyState n}
    (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

/-- Cardinality of the transient state space for hybrid rally scoring to `n ≥ 1`:
`4 * n ^ 2 + 8`. -/
theorem card_hybridRallyState {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (HybridRallyState n) = 4 * n ^ 2 + 8 := by
  change Fintype.card (GameScore n × DoublesServer) = 4 * n ^ 2 + 8
  rw [Fintype.card_prod, card_gameScore hn, card_doublesServer]; ring

/-- Total state-space cardinality for hybrid rally scoring to `n ≥ 1`: `4 * n ^ 2 + 10`. -/
theorem card_hrTotalState {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (HybridRallyState n ⊕ Outcome) = 4 * n ^ 2 + 10 := by
  rw [Fintype.card_sum, card_hybridRallyState hn, card_outcome]

/-- Entrywise evaluation of `HybridRallyState.swap`. -/
@[simp, grind =] theorem hybridRallyState_swap_apply (n : ℕ) (s : GameScore n) (k : DoublesServer) :
    HybridRallyState.swap n (s, k) = (GameScore.swap n s, DoublesServer.swap k) := rfl

/-- Involution property of `HybridRallyState.swap`. -/
@[simp, grind =] theorem hybridRallyState_swap_swap (n : ℕ) (x : HybridRallyState n) :
    HybridRallyState.swap n (HybridRallyState.swap n x) = x := by
  rcases x with ⟨s, k⟩
  exact HybridRallyState.ext (GameScore.ext rfl rfl) (by cases k <;> rfl)

/-- Definitional equality for `hrInitA`. -/
theorem hrInitA_def {n : ℕ} (hn : 1 ≤ n) : hrInitA hn = (GameScore.zero hn, .a2) := rfl

/-- Definitional equality for `hrInitB`. -/
theorem hrInitB_def {n : ℕ} (hn : 1 ≤ n) : hrInitB hn = (GameScore.zero hn, .b2) := rfl

/-- Swapping teams sends `hrInitA` to `hrInitB`. -/
@[simp, grind =] theorem hybridRallyState_swap_initA {n : ℕ} (hn : 1 ≤ n) :
    HybridRallyState.swap n (hrInitA hn) = hrInitB hn := by
  apply HybridRallyState.ext <;> simp [hrInitA, hrInitB]

/-- Swapping teams sends `hrInitB` to `hrInitA`. -/
@[simp, grind =] theorem hybridRallyState_swap_initB {n : ℕ} (hn : 1 ≤ n) :
    HybridRallyState.swap n (hrInitB hn) = hrInitA hn := by
  apply HybridRallyState.ext <;> simp [hrInitA, hrInitB]

end

end StateSpace

section TransitionMaps

@[expose] public section

/-- Cyclic rotation of the doubles server after the serving team loses a rally:
`1 → 2 → 3 → 4 → 1`. -/
def hrNextServer : DoublesServer → DoublesServer
  | .a1 => .a2
  | .a2 => .b1
  | .b1 => .b2
  | .b2 => .a1

/-- Rally win probability of the currently serving team at state `x : HybridRallyState n`
(`pA` for Team A servers `1, 2`; `pB` for Team B servers `3, 4`). -/
def hrServeProb {R : Type*} (n : ℕ) (pA pB : R) (x : HybridRallyState n) : R :=
  match x.2 with
  | .a1 | .a2 => pA
  | .b1 | .b2 => pB

/-- Score update when Team A serves and wins a rally under hybrid rally scoring to `n` points. -/
def hrWinScoreA {n : ℕ} (s : GameScore n) : GameScore n ⊕ Outcome :=
  if hA : s.ptsA + 1 < n then
    have hB : s.ptsB < n := by rcases s.spec with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    Sum.inl (GameScore.box (s.ptsA + 1) s.ptsB hA hB)
  else if s.ptsA = n - 1 then
    if s.ptsB + 1 < n then Sum.inr .teamA
    else if hBe : s.ptsB = n - 1 then Sum.inl (GameScore.advA n)
    else
      have hn : n - 1 < n := by rcases s.spec with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      Sum.inl (GameScore.box (n - 1) (n - 1) hn hn)
  else Sum.inr .teamA

/-- Score update when Team B serves and wins a rally under hybrid rally scoring to `n` points. -/
def hrWinScoreB {n : ℕ} (s : GameScore n) : GameScore n ⊕ Outcome :=
  if hB : s.ptsB + 1 < n then
    have hA : s.ptsA < n := by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    Sum.inl (GameScore.box s.ptsA (s.ptsB + 1) hA hB)
  else if s.ptsB = n - 1 then
    if s.ptsA + 1 < n then Sum.inr .teamB
    else if hAe : s.ptsA = n - 1 then Sum.inl (GameScore.advB n)
    else
      have hn : n - 1 < n := by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      Sum.inl (GameScore.box (n - 1) (n - 1) hn hn)
  else Sum.inr .teamB

/-- Score update when Team A serves and loses a rally under hybrid rally scoring to `n` points. -/
def hrLoseScoreA {n : ℕ} (s : GameScore n) : GameScore n :=
  if h : s.ptsB + 1 < n ∧ (s.ptsA + 1 < n ∨ s.ptsB + 3 < n) then
    have hA : s.ptsA < n := by rcases s.spec with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩ <;> omega
    GameScore.box s.ptsA (s.ptsB + 1) hA h.1
  else s

/-- Score update when Team B serves and loses a rally under hybrid rally scoring to `n` points. -/
def hrLoseScoreB {n : ℕ} (s : GameScore n) : GameScore n :=
  if h : s.ptsA + 1 < n ∧ (s.ptsB + 1 < n ∨ s.ptsA + 3 < n) then
    have hB : s.ptsB < n := by rcases s.spec with ⟨_, hB⟩ | ⟨hA, _⟩ | ⟨_, hB⟩ <;> omega
    GameScore.box (s.ptsA + 1) s.ptsB h.1 hB
  else s

/-- One-step target state when the serving team wins a rally under hybrid rally scoring. -/
def hrWinTarget (n : ℕ) (x : HybridRallyState n) : HybridRallyState n ⊕ Outcome :=
  match x.2 with
  | .a1 | .a2 => Sum.map (·, x.2) id (hrWinScoreA x.1)
  | .b1 | .b2 => Sum.map (·, x.2) id (hrWinScoreB x.1)

/-- One-step target state when the serving team loses a rally under hybrid rally scoring. -/
def hrLoseTarget (n : ℕ) (x : HybridRallyState n) : HybridRallyState n ⊕ Outcome :=
  match x.2 with
  | .a1 | .a2 => Sum.inl (hrLoseScoreA x.1, hrNextServer x.2)
  | .b1 | .b2 => Sum.inl (hrLoseScoreB x.1, hrNextServer x.2)

end

public section

@[simp, grind =] theorem hrNextServer_a1 : hrNextServer .a1 = .a2 := rfl
@[simp, grind =] theorem hrNextServer_a2 : hrNextServer .a2 = .b1 := rfl
@[simp, grind =] theorem hrNextServer_b1 : hrNextServer .b1 = .b2 := rfl
@[simp, grind =] theorem hrNextServer_b2 : hrNextServer .b2 = .a1 := rfl

/-- `hrNextServer` has no fixed points. -/
theorem hrNextServer_ne (k : DoublesServer) : hrNextServer k ≠ k := by cases k <;> decide

/-- Team-swap equivariance of `hrNextServer`. -/
@[simp, grind =] theorem hrNextServer_swap (k : DoublesServer) :
    DoublesServer.swap (hrNextServer k) = hrNextServer (DoublesServer.swap k) := by
  cases k <;> rfl

@[simp, grind =] theorem hrServeProb_a1 {R : Type*} (n : ℕ) (pA pB : R) (s : GameScore n) :
    hrServeProb n pA pB (s, .a1) = pA := rfl
@[simp, grind =] theorem hrServeProb_a2 {R : Type*} (n : ℕ) (pA pB : R) (s : GameScore n) :
    hrServeProb n pA pB (s, .a2) = pA := rfl
@[simp, grind =] theorem hrServeProb_b1 {R : Type*} (n : ℕ) (pA pB : R) (s : GameScore n) :
    hrServeProb n pA pB (s, .b1) = pB := rfl
@[simp, grind =] theorem hrServeProb_b2 {R : Type*} (n : ℕ) (pA pB : R) (s : GameScore n) :
    hrServeProb n pA pB (s, .b2) = pB := rfl

/-- Team-swap equivariance of `hrServeProb`. -/
@[simp, grind =] theorem hrServeProb_swap {R : Type*} (n : ℕ) (pA pB : R)
    (x : HybridRallyState n) :
    hrServeProb n pA pB (HybridRallyState.swap n x) = hrServeProb n pB pA x := by
  rcases x with ⟨s, k⟩; cases k <;> rfl

section ScoreCases

theorem hrWinScoreA_lt {n : ℕ} (s : GameScore n) (hA : s.ptsA + 1 < n) :
    ∃ (hB : s.ptsB < n), hrWinScoreA s = Sum.inl (GameScore.box (s.ptsA + 1) s.ptsB hA hB) :=
  ⟨by rcases s.spec with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega,
    by dsimp only [hrWinScoreA]; split_ifs; rfl⟩

theorem hrWinScoreA_pred_lt {n : ℕ} (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB + 1 < n) :
    hrWinScoreA s = Sum.inr .teamA := by
  dsimp only [hrWinScoreA]; split_ifs <;> first | rfl | omega

theorem hrWinScoreA_deuce {n : ℕ} (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB = n - 1) :
    hrWinScoreA s = Sum.inl (GameScore.advA n) := by
  dsimp only [hrWinScoreA]; split_ifs <;> first | rfl | omega

theorem hrWinScoreA_advB {n : ℕ} (hn : 1 ≤ n) :
    hrWinScoreA (GameScore.advB n) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
        (Nat.sub_lt hn Nat.zero_lt_one)) := by
  have hA : (GameScore.advB n).ptsA = n - 1 := rfl
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [hrWinScoreA]; split_ifs <;> first | rfl | omega

theorem hrWinScoreA_advA {n : ℕ} (hn : 1 ≤ n) :
    hrWinScoreA (GameScore.advA n) = Sum.inr .teamA := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  dsimp only [hrWinScoreA]; split_ifs <;> first | rfl | omega

theorem hrWinScoreB_lt {n : ℕ} (s : GameScore n) (hB : s.ptsB + 1 < n) :
    ∃ (hA : s.ptsA < n), hrWinScoreB s = Sum.inl (GameScore.box s.ptsA (s.ptsB + 1) hA hB) :=
  ⟨by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega,
    by dsimp only [hrWinScoreB]; split_ifs; rfl⟩

theorem hrWinScoreB_pred_lt {n : ℕ} (s : GameScore n)
    (hA : s.ptsA + 1 < n) (hB : s.ptsB = n - 1) :
    hrWinScoreB s = Sum.inr .teamB := by
  dsimp only [hrWinScoreB]; split_ifs <;> first | rfl | omega

theorem hrWinScoreB_deuce {n : ℕ} (s : GameScore n)
    (hA : s.ptsA = n - 1) (hB : s.ptsB = n - 1) :
    hrWinScoreB s = Sum.inl (GameScore.advB n) := by
  dsimp only [hrWinScoreB]; split_ifs <;> first | rfl | omega

theorem hrWinScoreB_advB {n : ℕ} (hn : 1 ≤ n) :
    hrWinScoreB (GameScore.advB n) = Sum.inr .teamB := by
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [hrWinScoreB]; split_ifs <;> first | rfl | omega

theorem hrWinScoreB_advA {n : ℕ} (hn : 1 ≤ n) :
    hrWinScoreB (GameScore.advA n) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
        (Nat.sub_lt hn Nat.zero_lt_one)) := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  have hB : (GameScore.advA n).ptsB = n - 1 := rfl
  dsimp only [hrWinScoreB]; split_ifs <;> first | rfl | omega

theorem hrLoseScoreA_lt_lt {n : ℕ} (s : GameScore n)
    (hA : s.ptsA + 1 < n) (hB : s.ptsB + 1 < n) :
    hrLoseScoreA s = GameScore.box s.ptsA (s.ptsB + 1) (by omega) hB := by
  dsimp only [hrLoseScoreA]; split_ifs with h <;> first | rfl | exact absurd ⟨hB, Or.inl hA⟩ h

theorem hrLoseScoreA_pred_far {n : ℕ} (s : GameScore n) (hB3 : s.ptsB + 3 < n) :
    ∃ (hA : s.ptsA < n) (hB : s.ptsB + 1 < n),
      hrLoseScoreA s = GameScore.box s.ptsA (s.ptsB + 1) hA hB := by
  refine ⟨by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega, by omega, ?_⟩
  dsimp only [hrLoseScoreA]
  split_ifs with h
  · rfl
  · exact absurd ⟨by omega, Or.inr hB3⟩ h

theorem hrLoseScoreA_stay {n : ℕ} (s : GameScore n)
    (h : ¬ (s.ptsB + 1 < n ∧ (s.ptsA + 1 < n ∨ s.ptsB + 3 < n))) :
    hrLoseScoreA s = s := by
  dsimp only [hrLoseScoreA]; split_ifs; rfl

theorem hrLoseScoreB_lt_lt {n : ℕ} (s : GameScore n)
    (hA : s.ptsA + 1 < n) (hB : s.ptsB + 1 < n) :
    hrLoseScoreB s = GameScore.box (s.ptsA + 1) s.ptsB hA (by omega) := by
  dsimp only [hrLoseScoreB]; split_ifs with h <;> first | rfl | exact absurd ⟨hA, Or.inl hB⟩ h

theorem hrLoseScoreB_pred_far {n : ℕ} (s : GameScore n) (hA3 : s.ptsA + 3 < n) :
    ∃ (hA : s.ptsA + 1 < n) (hB : s.ptsB < n),
      hrLoseScoreB s = GameScore.box (s.ptsA + 1) s.ptsB hA hB := by
  refine ⟨by omega, by rcases s.spec with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega, ?_⟩
  dsimp only [hrLoseScoreB]
  split_ifs with h
  · rfl
  · exact absurd ⟨by omega, Or.inr hA3⟩ h

theorem hrLoseScoreB_stay {n : ℕ} (s : GameScore n)
    (h : ¬ (s.ptsA + 1 < n ∧ (s.ptsB + 1 < n ∨ s.ptsA + 3 < n))) :
    hrLoseScoreB s = s := by
  dsimp only [hrLoseScoreB]; split_ifs; rfl

end ScoreCases

/-- Team-swap equivariance between `hrWinScoreB` and `hrWinScoreA`. -/
theorem hrWinScoreB_swap {n : ℕ} (s : GameScore n) :
    hrWinScoreB (GameScore.swap n s) =
      Sum.map (GameScore.swap n) Outcome.swap (hrWinScoreA s) := by
  by_cases hA : s.ptsA + 1 < n
  · obtain ⟨_, hwA⟩ := hrWinScoreA_lt s hA
    obtain ⟨_, hwB⟩ := hrWinScoreB_lt (GameScore.swap n s) hA
    rw [hwA, hwB]; simp only [Sum.map_inl]; congr 1
  · by_cases hAe : s.ptsA = n - 1
    · by_cases hB1 : s.ptsB + 1 < n
      · rw [hrWinScoreA_pred_lt s hAe hB1, hrWinScoreB_pred_lt (GameScore.swap n s) hB1 hAe]; rfl
      · by_cases hBe : s.ptsB = n - 1
        · rw [hrWinScoreA_deuce s hAe hBe, hrWinScoreB_deuce (GameScore.swap n s) hBe hAe]
          simp only [Sum.map_inl]; congr 1
        · have hn : 1 ≤ n := by rcases s.spec with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hs : s = GameScore.advB n := by
            rcases s.spec with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ <;>
              first | exact GameScore.ext h1 h2 | omega
          have hsw : GameScore.swap n (GameScore.advB n) = GameScore.advA n :=
            GameScore.ext rfl rfl
          rw [hs, hsw, hrWinScoreA_advB hn, hrWinScoreB_advA hn]
          simp only [Sum.map_inl]; congr 1
    · have hn : 1 ≤ n := by rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hs : s = GameScore.advA n := by
        rcases s.spec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩ <;>
          first | exact GameScore.ext h1 h2 | omega
      have hsw : GameScore.swap n (GameScore.advA n) = GameScore.advB n := GameScore.ext rfl rfl
      rw [hs, hsw, hrWinScoreA_advA hn, hrWinScoreB_advB hn]; rfl

private lemma sum_map_swap_involutive {n : ℕ} (w : GameScore n ⊕ Outcome) :
    Sum.map (GameScore.swap n) Outcome.swap (Sum.map (GameScore.swap n) Outcome.swap w) = w := by
  cases w with
  | inl t => simp only [Sum.map_inl]; congr 1
  | inr a => simp

/-- Team-swap equivariance between `hrWinScoreA` and `hrWinScoreB`. -/
theorem hrWinScoreA_swap {n : ℕ} (s : GameScore n) :
    hrWinScoreA (GameScore.swap n s) =
      Sum.map (GameScore.swap n) Outcome.swap (hrWinScoreB s) := by
  have h := hrWinScoreB_swap (GameScore.swap n s)
  have hsw : GameScore.swap n (GameScore.swap n s) = s := GameScore.ext rfl rfl
  rw [hsw] at h
  have hinv := congrArg (Sum.map (GameScore.swap n) Outcome.swap) h
  rw [sum_map_swap_involutive] at hinv
  exact hinv.symm

/-- Team-swap equivariance between `hrLoseScoreB` and `hrLoseScoreA`. -/
theorem hrLoseScoreB_swap {n : ℕ} (s : GameScore n) :
    hrLoseScoreB (GameScore.swap n s) = GameScore.swap n (hrLoseScoreA s) := by
  by_cases h : s.ptsB + 1 < n ∧ (s.ptsA + 1 < n ∨ s.ptsB + 3 < n)
  · rcases h.2 with hA | hB3
    · rw [hrLoseScoreA_lt_lt s hA h.1, hrLoseScoreB_lt_lt (GameScore.swap n s) h.1 hA]
      exact GameScore.ext rfl rfl
    · obtain ⟨_, _, hA⟩ := hrLoseScoreA_pred_far s hB3
      obtain ⟨_, _, hB⟩ := hrLoseScoreB_pred_far (GameScore.swap n s) hB3
      rw [hA, hB]; exact GameScore.ext rfl rfl
  · rw [hrLoseScoreA_stay s h, hrLoseScoreB_stay (GameScore.swap n s) h]

/-- Team-swap equivariance between `hrLoseScoreA` and `hrLoseScoreB`. -/
theorem hrLoseScoreA_swap {n : ℕ} (s : GameScore n) :
    hrLoseScoreA (GameScore.swap n s) = GameScore.swap n (hrLoseScoreB s) := by
  have h := hrLoseScoreB_swap (GameScore.swap n s)
  have hsw : GameScore.swap n (GameScore.swap n s) = s := GameScore.ext rfl rfl
  rw [hsw] at h
  have hinv := congrArg (GameScore.swap n) h
  have hsw2 : GameScore.swap n (GameScore.swap n (hrLoseScoreA (GameScore.swap n s))) =
      hrLoseScoreA (GameScore.swap n s) := GameScore.ext rfl rfl
  rw [hsw2] at hinv
  exact hinv.symm

/-- Winning and losing a rally always lead to distinct target states in hybrid rally scoring. -/
theorem hrWinTarget_ne_loseTarget (n : ℕ) (x : HybridRallyState n) :
    hrWinTarget n x ≠ hrLoseTarget n x := by
  rcases x with ⟨s, k⟩; dsimp only [hrWinTarget, hrLoseTarget]
  cases k <;> [cases hrWinScoreA s; cases hrWinScoreA s; cases hrWinScoreB s;
    cases hrWinScoreB s] <;>
    intro h <;> cases h

/-- Team-swap equivariance of `hrWinTarget`. -/
theorem hrWinTarget_swap (n : ℕ) (x : HybridRallyState n) :
    hrWinTarget n (HybridRallyState.swap n x) =
      Sum.map (HybridRallyState.swap n) Outcome.swap (hrWinTarget n x) := by
  rcases x with ⟨s, k⟩
  cases k with
  | a1 | a2 =>
    rw [hybridRallyState_swap_apply]; simp only [doublesServer_swap_a1, doublesServer_swap_a2]
    dsimp only [hrWinTarget]; rw [hrWinScoreB_swap]
    cases hrWinScoreA s with | inl _ => rfl | inr a => cases a <;> rfl
  | b1 | b2 =>
    rw [hybridRallyState_swap_apply]; simp only [doublesServer_swap_b1, doublesServer_swap_b2]
    dsimp only [hrWinTarget]; rw [hrWinScoreA_swap]
    cases hrWinScoreB s with | inl _ => rfl | inr a => cases a <;> rfl

/-- Team-swap equivariance of `hrLoseTarget`. -/
theorem hrLoseTarget_swap (n : ℕ) (x : HybridRallyState n) :
    hrLoseTarget n (HybridRallyState.swap n x) =
      Sum.map (HybridRallyState.swap n) Outcome.swap (hrLoseTarget n x) := by
  rcases x with ⟨s, k⟩
  cases k with
  | a1 | a2 =>
    change Sum.inl (hrLoseScoreB (GameScore.swap n s), hrNextServer (DoublesServer.swap _)) =
      Sum.inl (GameScore.swap n (hrLoseScoreA s), DoublesServer.swap (hrNextServer _))
    rw [hrLoseScoreB_swap, hrNextServer_swap]
  | b1 | b2 =>
    change Sum.inl (hrLoseScoreA (GameScore.swap n s), hrNextServer (DoublesServer.swap _)) =
      Sum.inl (GameScore.swap n (hrLoseScoreB s), DoublesServer.swap (hrNextServer _))
    rw [hrLoseScoreA_swap, hrNextServer_swap]

section TargetBlockCases

private lemma hrTargets_of_scores {n : ℕ} (s : GameScore n)
    {wA wB : GameScore n ⊕ Outcome} {lA lB : GameScore n}
    (hwA : hrWinScoreA s = wA) (hwB : hrWinScoreB s = wB)
    (hlA : hrLoseScoreA s = lA) (hlB : hrLoseScoreB s = lB) :
    hrWinTarget n (s, .a1) = Sum.map (·, .a1) id wA ∧
      hrLoseTarget n (s, .a1) = Sum.inl (lA, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.map (·, .a2) id wA ∧
      hrLoseTarget n (s, .a2) = Sum.inl (lA, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.map (·, .b1) id wB ∧
      hrLoseTarget n (s, .b1) = Sum.inl (lB, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.map (·, .b2) id wB ∧
      hrLoseTarget n (s, .b2) = Sum.inl (lB, .a1) := by
  simp only [hrWinTarget, hrLoseTarget, hwA, hwB, hlA, hlB]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma hrTargets_swap {n : ℕ} {s : GameScore n}
    {wA1 wA2 wB1 wB2 : HybridRallyState n ⊕ Outcome} {lA lB : GameScore n}
    (h : hrWinTarget n (s, .a1) = wA1 ∧ hrLoseTarget n (s, .a1) = Sum.inl (lA, .a2) ∧
      hrWinTarget n (s, .a2) = wA2 ∧ hrLoseTarget n (s, .a2) = Sum.inl (lA, .b1) ∧
      hrWinTarget n (s, .b1) = wB1 ∧ hrLoseTarget n (s, .b1) = Sum.inl (lB, .b2) ∧
      hrWinTarget n (s, .b2) = wB2 ∧ hrLoseTarget n (s, .b2) = Sum.inl (lB, .a1)) :
    hrWinTarget n (GameScore.swap n s, .a1) =
        Sum.map (HybridRallyState.swap n) Outcome.swap wB1 ∧
      hrLoseTarget n (GameScore.swap n s, .a1) = Sum.inl (GameScore.swap n lB, .a2) ∧
      hrWinTarget n (GameScore.swap n s, .a2) =
        Sum.map (HybridRallyState.swap n) Outcome.swap wB2 ∧
      hrLoseTarget n (GameScore.swap n s, .a2) = Sum.inl (GameScore.swap n lB, .b1) ∧
      hrWinTarget n (GameScore.swap n s, .b1) =
        Sum.map (HybridRallyState.swap n) Outcome.swap wA1 ∧
      hrLoseTarget n (GameScore.swap n s, .b1) = Sum.inl (GameScore.swap n lA, .b2) ∧
      hrWinTarget n (GameScore.swap n s, .b2) =
        Sum.map (HybridRallyState.swap n) Outcome.swap wA2 ∧
      hrLoseTarget n (GameScore.swap n s, .b2) = Sum.inl (GameScore.swap n lA, .a1) := by
  let xA1 : HybridRallyState n := (s, .a1)
  let xA2 : HybridRallyState n := (s, .a2)
  let xB1 : HybridRallyState n := (s, .b1)
  let xB2 : HybridRallyState n := (s, .b2)
  have hwA1 : hrWinTarget n xA1 = wA1 := h.1
  have hlA1 : hrLoseTarget n xA1 = Sum.inl (lA, .a2) := h.2.1
  have hwA2 : hrWinTarget n xA2 = wA2 := h.2.2.1
  have hlA2 : hrLoseTarget n xA2 = Sum.inl (lA, .b1) := h.2.2.2.1
  have hwB1 : hrWinTarget n xB1 = wB1 := h.2.2.2.2.1
  have hlB1 : hrLoseTarget n xB1 = Sum.inl (lB, .b2) := h.2.2.2.2.2.1
  have hwB2 : hrWinTarget n xB2 = wB2 := h.2.2.2.2.2.2.1
  have hlB2 : hrLoseTarget n xB2 = Sum.inl (lB, .a1) := h.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hrWinTarget_swap n xB1).trans (congrArg _ hwB1)
  · exact (hrLoseTarget_swap n xB1).trans (congrArg _ hlB1)
  · exact (hrWinTarget_swap n xB2).trans (congrArg _ hwB2)
  · exact (hrLoseTarget_swap n xB2).trans (congrArg _ hlB2)
  · exact (hrWinTarget_swap n xA1).trans (congrArg _ hwA1)
  · exact (hrLoseTarget_swap n xA1).trans (congrArg _ hlA1)
  · exact (hrWinTarget_swap n xA2).trans (congrArg _ hwA2)
  · exact (hrLoseTarget_swap n xA2).trans (congrArg _ hlA2)

/-- Exact win and lose targets in the interior block `i, j ∈ {0, ..., n - 2}`. -/
theorem hrTargets_lt_lt {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) :
    let s := GameScore.box (n := n) i j (by omega) (by omega)
    let sA := GameScore.box (n := n) (i + 1) j hi (by omega)
    let sB := GameScore.box (n := n) i (j + 1) (by omega) hj
    hrWinTarget n (s, .a1) = Sum.inl (sA, .a1) ∧ hrLoseTarget n (s, .a1) = Sum.inl (sB, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inl (sA, .a2) ∧ hrLoseTarget n (s, .a2) = Sum.inl (sB, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inl (sB, .b1) ∧ hrLoseTarget n (s, .b1) = Sum.inl (sA, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inl (sB, .b2) ∧ hrLoseTarget n (s, .b2) = Sum.inl (sA, .a1) :=
  by
  intro s _ _
  obtain ⟨_, hwA⟩ := hrWinScoreA_lt s hi; obtain ⟨_, hwB⟩ := hrWinScoreB_lt s hj
  exact hrTargets_of_scores s hwA hwB (hrLoseScoreA_lt_lt s hi hj) (hrLoseScoreB_lt_lt s hi hj)

/-- Exact win and lose targets for `i ∈ {0, ..., n - 4}` (`i + 3 < n`) and `j = n - 1`. -/
theorem hrTargets_lt_pred_far {n i : ℕ} (hi : i + 3 < n) :
    let s := GameScore.box (n := n) i (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (i + 1) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inl (sNext, .a1) ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inl (sNext, .a2) ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b1) = Sum.inl (sNext, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inr .teamB ∧
        hrLoseTarget n (s, .b2) = Sum.inl (sNext, .a1) := by
  intro s _
  have hA1 : s.ptsA + 1 < n := by change i + 1 < n; omega
  obtain ⟨_, hwA⟩ := hrWinScoreA_lt s hA1
  obtain ⟨_, _, hlB⟩ := hrLoseScoreB_pred_far s (by change i + 3 < n; omega)
  exact hrTargets_of_scores s hwA (hrWinScoreB_pred_lt s hA1 rfl)
    (hrLoseScoreA_stay s (by change ¬ (n - 1 + 1 < n ∧ _); omega)) hlB

/-- Exact win and lose targets for `(n - 3, n - 1)` when `3 ≤ n`. -/
theorem hrTargets_sub3_pred {n : ℕ} (hn : 3 ≤ n) :
    let s := GameScore.box (n := n) (n - 3) (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inl (sNext, .a1) ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inl (sNext, .a2) ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) := by
  intro s sNext
  have hA1 : s.ptsA + 1 < n := by change n - 3 + 1 < n; omega
  obtain ⟨_, hwA⟩ := hrWinScoreA_lt s hA1
  have hwA' : hrWinScoreA s = Sum.inl sNext :=
    hwA.trans (congrArg Sum.inl (GameScore.ext (by change (n - 3) + 1 = n - 2; omega) rfl))
  exact hrTargets_of_scores s hwA' (hrWinScoreB_pred_lt s hA1 rfl)
    (hrLoseScoreA_stay s (by change ¬ (n - 1 + 1 < n ∧ _); omega))
    (hrLoseScoreB_stay s (by change ¬ (_ ∧ (n - 1 + 1 < n ∨ n - 3 + 3 < n)); omega))

/-- Exact win and lose targets for `(n - 2, n - 1)` when `3 ≤ n`. -/
theorem hrTargets_sub2_pred {n : ℕ} (hn : 3 ≤ n) :
    let s := GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inl (sNext, .a1) ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inl (sNext, .a2) ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) := by
  intro s sNext
  have hA1 : s.ptsA + 1 < n := by change n - 2 + 1 < n; omega
  obtain ⟨_, hwA⟩ := hrWinScoreA_lt s hA1
  have hwA' : hrWinScoreA s = Sum.inl sNext :=
    hwA.trans (congrArg Sum.inl (GameScore.ext (by change (n - 2) + 1 = n - 1; omega) rfl))
  exact hrTargets_of_scores s hwA' (hrWinScoreB_pred_lt s hA1 rfl)
    (hrLoseScoreA_stay s (by change ¬ (n - 1 + 1 < n ∧ _); omega))
    (hrLoseScoreB_stay s (by change ¬ (_ ∧ (n - 1 + 1 < n ∨ n - 2 + 3 < n)); omega))

/-- Exact win and lose targets for `i = n - 1` and `j ∈ {0, ..., n - 4}` (`j + 3 < n`). -/
theorem hrTargets_pred_lt_far {n j : ℕ} (hj : j + 3 < n) :
    let s := GameScore.box (n := n) (n - 1) j (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (j + 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a1) = Sum.inl (sNext, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a2) = Sum.inl (sNext, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inl (sNext, .b1) ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inl (sNext, .b2) ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) :=
  hrTargets_swap (hrTargets_lt_pred_far hj)

/-- Exact win and lose targets for `(n - 1, n - 3)` when `3 ≤ n`. -/
theorem hrTargets_pred_sub3 {n : ℕ} (hn : 3 ≤ n) :
    let s := GameScore.box (n := n) (n - 1) (n - 3) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inl (sNext, .b1) ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inl (sNext, .b2) ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) :=
  hrTargets_swap (hrTargets_sub3_pred hn)

/-- Exact win and lose targets for `(n - 1, n - 2)` when `3 ≤ n`. -/
theorem hrTargets_pred_sub2 {n : ℕ} (hn : 3 ≤ n) :
    let s := GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inl (sNext, .b1) ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inl (sNext, .b2) ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) :=
  hrTargets_swap (hrTargets_sub2_pred hn)

/-- Exact win and lose targets at deuce `(n - 1, n - 1)` when `1 ≤ n`. -/
theorem hrTargets_deuce {n : ℕ} (hn : 1 ≤ n) :
    let s := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inl (GameScore.advA n, .a1) ∧
      hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inl (GameScore.advA n, .a2) ∧
      hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inl (GameScore.advB n, .b1) ∧
      hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inl (GameScore.advB n, .b2) ∧
      hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) := by
  intro s
  exact hrTargets_of_scores s (hrWinScoreA_deuce s rfl rfl) (hrWinScoreB_deuce s rfl rfl)
    (hrLoseScoreA_stay s (by change ¬ (n - 1 + 1 < n ∧ _); omega))
    (hrLoseScoreB_stay s (by change ¬ (n - 1 + 1 < n ∧ _); omega))

/-- Exact win and lose targets at advantage Team B `(n - 1, n)` when `1 ≤ n`. -/
theorem hrTargets_advB {n : ℕ} (hn : 1 ≤ n) :
    let s := GameScore.advB n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inl (deuce, .a1) ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inl (deuce, .a2) ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inr .teamB ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) := by
  intro s _
  exact hrTargets_of_scores s (hrWinScoreA_advB hn) (hrWinScoreB_advB hn)
    (hrLoseScoreA_stay s (by change ¬ (n + 1 < n ∧ _); omega))
    (hrLoseScoreB_stay s (by change ¬ (_ ∧ (n + 1 < n ∨ n - 1 + 3 < n)); omega))

/-- Exact win and lose targets at advantage Team A `(n, n - 1)` when `1 ≤ n`. -/
theorem hrTargets_advA {n : ℕ} (hn : 1 ≤ n) :
    let s := GameScore.advA n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrWinTarget n (s, .a1) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a1) = Sum.inl (s, .a2) ∧
      hrWinTarget n (s, .a2) = Sum.inr .teamA ∧ hrLoseTarget n (s, .a2) = Sum.inl (s, .b1) ∧
      hrWinTarget n (s, .b1) = Sum.inl (deuce, .b1) ∧ hrLoseTarget n (s, .b1) = Sum.inl (s, .b2) ∧
      hrWinTarget n (s, .b2) = Sum.inl (deuce, .b2) ∧ hrLoseTarget n (s, .b2) = Sum.inl (s, .a1) :=
  hrTargets_swap (hrTargets_advB hn)

end TargetBlockCases

end

end TransitionMaps

section TransitionMatrices

@[expose] public section

/-- Transient-to-transient block matrix `Q` for hybrid rally scoring to `n` points over
`[CommRing R]`. -/
def hrQ {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    Matrix (HybridRallyState n) (HybridRallyState n) R :=
  twoBranchQ (hrServeProb n pA pB) (hrWinTarget n) (hrLoseTarget n)

/-- Transient-to-absorbing block matrix `S` for hybrid rally scoring to `n` points over
`[CommRing R]`. -/
def hrS {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    Matrix (HybridRallyState n) Outcome R :=
  twoBranchS (hrServeProb n pA pB) (hrWinTarget n) (hrLoseTarget n)

end

public section

/-- Polynomial-entry transient block matrix `Q(pA, pB)` over `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def hrQPoly (n : ℕ) :
    Matrix (HybridRallyState n) (HybridRallyState n) (MvPolynomial (Fin 2) ℝ) :=
  hrQ n polyPA polyPB

/-- Polynomial-entry absorbing block matrix `S(pA, pB)` over `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def hrSPoly (n : ℕ) :
    Matrix (HybridRallyState n) Outcome (MvPolynomial (Fin 2) ℝ) :=
  hrS n polyPA polyPB

/-- Entrywise evaluation of `hrQ`. -/
@[simp, grind =] theorem hrQ_apply {R : Type*} [CommRing R] (n : ℕ) (pA pB : R)
    (x y : HybridRallyState n) :
    hrQ n pA pB x y =
      if Sum.inl y = hrWinTarget n x then hrServeProb n pA pB x
      else if Sum.inl y = hrLoseTarget n x then 1 - hrServeProb n pA pB x else 0 := rfl

/-- Entrywise evaluation of `hrS`. -/
@[simp, grind =] theorem hrS_apply {R : Type*} [CommRing R] (n : ℕ) (pA pB : R)
    (x : HybridRallyState n) (a : Outcome) :
    hrS n pA pB x a =
      if Sum.inr a = hrWinTarget n x then hrServeProb n pA pB x
      else if Sum.inr a = hrLoseTarget n x then 1 - hrServeProb n pA pB x else 0 := rfl

/-- Specialization of `hrQPoly` at `(pA, pB) : ℝ × ℝ`. -/
theorem hrQPoly_map (n : ℕ) (pA pB : ℝ) :
    (hrQPoly n).map (MvPolynomial.eval ![pA, pB]) = hrQ n pA pB := by
  dsimp only [hrQPoly, hrQ]; rw [twoBranchQ_map]; congr 1
  ext ⟨s, k⟩; cases k <;> simp [hrServeProb]

/-- Specialization of `hrSPoly` at `(pA, pB) : ℝ × ℝ`. -/
theorem hrSPoly_map (n : ℕ) (pA pB : ℝ) :
    (hrSPoly n).map (MvPolynomial.eval ![pA, pB]) = hrS n pA pB := by
  dsimp only [hrSPoly, hrS]; rw [twoBranchS_map]; congr 1
  ext ⟨s, k⟩; cases k <;> simp [hrServeProb]

/-- Team-swap equivariance for `hrQ`. -/
theorem hrQ_submatrix_swap {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    (hrQ n pA pB).submatrix (HybridRallyState.swap n) (HybridRallyState.swap n) = hrQ n pB pA :=
  twoBranchQ_submatrix (HybridRallyState.swap n) Outcome.swap
    (hrServeProb n pA pB) (hrServeProb n pB pA) (hrWinTarget n) (hrLoseTarget n)
    (hrWinTarget_swap n) (hrLoseTarget_swap n) (fun x ↦ (hrServeProb_swap n pA pB x).symm)

/-- Team-swap equivariance for `hrS`. -/
theorem hrS_submatrix_swap {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    (hrS n pA pB).submatrix (HybridRallyState.swap n) Outcome.swap = hrS n pB pA :=
  twoBranchS_submatrix (HybridRallyState.swap n) Outcome.swap
    (hrServeProb n pA pB) (hrServeProb n pB pA) (hrWinTarget n) (hrLoseTarget n)
    (hrWinTarget_swap n) (hrLoseTarget_swap n) (fun x ↦ (hrServeProb_swap n pA pB x).symm)

/-- Simultaneous team-swap equivariance for `(hrQ, hrS)`. -/
theorem hr_submatrix_swap {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    (hrQ n pA pB).submatrix (HybridRallyState.swap n) (HybridRallyState.swap n) = hrQ n pB pA ∧
      (hrS n pA pB).submatrix (HybridRallyState.swap n) Outcome.swap = hrS n pB pA :=
  ⟨hrQ_submatrix_swap n pA pB, hrS_submatrix_swap n pA pB⟩

/-- Entry of `hrQ` along a transient winning-rally transition. -/
theorem hrQ_of_winTarget {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {x y : HybridRallyState n} (h : hrWinTarget n x = Sum.inl y) :
    hrQ n pA pB x y = hrServeProb n pA pB x :=
  twoBranchQ_of_winTarget h

/-- Entry of `hrS` along an absorbing winning-rally transition. -/
theorem hrS_of_winTarget {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {x : HybridRallyState n} {a : Outcome} (h : hrWinTarget n x = Sum.inr a) :
    hrS n pA pB x a = hrServeProb n pA pB x :=
  twoBranchS_of_winTarget h

/-- Entry of `hrQ` along a transient losing-rally transition. -/
theorem hrQ_of_loseTarget {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {x y : HybridRallyState n} (h : hrLoseTarget n x = Sum.inl y) :
    hrQ n pA pB x y = 1 - hrServeProb n pA pB x :=
  twoBranchQ_of_loseTarget h (hrWinTarget_ne_loseTarget n x)

/-- Row-stochasticity of `Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB) 0 1` on
`validParamDomain pA pB`. -/
theorem isStochasticMatrix_fromBlocks_hr {n : ℕ} {pA pB : ℝ}
    (hp : validParamDomain pA pB) :
    IsStochasticMatrix
      (Matrix.fromBlocks (hrQ n pA pB) (hrS n pA pB)
        (0 : Matrix Outcome (HybridRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) := by
  refine isStochasticMatrix_fromBlocks_twoBranch (hrServeProb n pA pB)
    (hrWinTarget n) (hrLoseTarget n) ?_ ?_ (hrWinTarget_ne_loseTarget n)
  · intro ⟨s, k⟩
    cases k <;> simp [hrServeProb, hp.1, hp.2.2.1]
  · intro ⟨s, k⟩
    cases k <;> simp [hrServeProb, hp.2.1, hp.2.2.2.1]

section MatrixBlockCases

private lemma hrMatrix_qq {R : Type*} [CommRing R] {n : ℕ} (pA pB : R) (s : GameScore n)
    {y1 z1 y2 z2 y3 z3 y4 z4 : HybridRallyState n}
    (h : hrWinTarget n (s, .a1) = Sum.inl y1 ∧ hrLoseTarget n (s, .a1) = Sum.inl z1 ∧
      hrWinTarget n (s, .a2) = Sum.inl y2 ∧ hrLoseTarget n (s, .a2) = Sum.inl z2 ∧
      hrWinTarget n (s, .b1) = Sum.inl y3 ∧ hrLoseTarget n (s, .b1) = Sum.inl z3 ∧
      hrWinTarget n (s, .b2) = Sum.inl y4 ∧ hrLoseTarget n (s, .b2) = Sum.inl z4) :
    hrQ n pA pB (s, .a1) y1 = pA ∧ hrQ n pA pB (s, .a1) z1 = 1 - pA ∧
      hrQ n pA pB (s, .a2) y2 = pA ∧ hrQ n pA pB (s, .a2) z2 = 1 - pA ∧
      hrQ n pA pB (s, .b1) y3 = pB ∧ hrQ n pA pB (s, .b1) z3 = 1 - pB ∧
      hrQ n pA pB (s, .b2) y4 = pB ∧ hrQ n pA pB (s, .b2) z4 = 1 - pB :=
  ⟨hrQ_of_winTarget pA pB h.1, hrQ_of_loseTarget pA pB h.2.1,
    hrQ_of_winTarget pA pB h.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.1,
    hrQ_of_winTarget pA pB h.2.2.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.2.2.1,
    hrQ_of_winTarget pA pB h.2.2.2.2.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.2.2.2.2⟩

private lemma hrMatrix_qs {R : Type*} [CommRing R] {n : ℕ} (pA pB : R) (s : GameScore n)
    {y1 z1 y2 z2 z3 z4 : HybridRallyState n} {a3 a4 : Outcome}
    (h : hrWinTarget n (s, .a1) = Sum.inl y1 ∧ hrLoseTarget n (s, .a1) = Sum.inl z1 ∧
      hrWinTarget n (s, .a2) = Sum.inl y2 ∧ hrLoseTarget n (s, .a2) = Sum.inl z2 ∧
      hrWinTarget n (s, .b1) = Sum.inr a3 ∧ hrLoseTarget n (s, .b1) = Sum.inl z3 ∧
      hrWinTarget n (s, .b2) = Sum.inr a4 ∧ hrLoseTarget n (s, .b2) = Sum.inl z4) :
    hrQ n pA pB (s, .a1) y1 = pA ∧ hrQ n pA pB (s, .a1) z1 = 1 - pA ∧
      hrQ n pA pB (s, .a2) y2 = pA ∧ hrQ n pA pB (s, .a2) z2 = 1 - pA ∧
      hrS n pA pB (s, .b1) a3 = pB ∧ hrQ n pA pB (s, .b1) z3 = 1 - pB ∧
      hrS n pA pB (s, .b2) a4 = pB ∧ hrQ n pA pB (s, .b2) z4 = 1 - pB :=
  ⟨hrQ_of_winTarget pA pB h.1, hrQ_of_loseTarget pA pB h.2.1,
    hrQ_of_winTarget pA pB h.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.1,
    hrS_of_winTarget pA pB h.2.2.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.2.2.1,
    hrS_of_winTarget pA pB h.2.2.2.2.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.2.2.2.2⟩

private lemma hrMatrix_sq {R : Type*} [CommRing R] {n : ℕ} (pA pB : R) (s : GameScore n)
    {z1 z2 y3 z3 y4 z4 : HybridRallyState n} {a1 a2 : Outcome}
    (h : hrWinTarget n (s, .a1) = Sum.inr a1 ∧ hrLoseTarget n (s, .a1) = Sum.inl z1 ∧
      hrWinTarget n (s, .a2) = Sum.inr a2 ∧ hrLoseTarget n (s, .a2) = Sum.inl z2 ∧
      hrWinTarget n (s, .b1) = Sum.inl y3 ∧ hrLoseTarget n (s, .b1) = Sum.inl z3 ∧
      hrWinTarget n (s, .b2) = Sum.inl y4 ∧ hrLoseTarget n (s, .b2) = Sum.inl z4) :
    hrS n pA pB (s, .a1) a1 = pA ∧ hrQ n pA pB (s, .a1) z1 = 1 - pA ∧
      hrS n pA pB (s, .a2) a2 = pA ∧ hrQ n pA pB (s, .a2) z2 = 1 - pA ∧
      hrQ n pA pB (s, .b1) y3 = pB ∧ hrQ n pA pB (s, .b1) z3 = 1 - pB ∧
      hrQ n pA pB (s, .b2) y4 = pB ∧ hrQ n pA pB (s, .b2) z4 = 1 - pB :=
  ⟨hrS_of_winTarget pA pB h.1, hrQ_of_loseTarget pA pB h.2.1,
    hrS_of_winTarget pA pB h.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.1,
    hrQ_of_winTarget pA pB h.2.2.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.2.2.1,
    hrQ_of_winTarget pA pB h.2.2.2.2.2.2.1, hrQ_of_loseTarget pA pB h.2.2.2.2.2.2.2⟩

/-- Exact `Q` entries for `i, j ∈ {0, ..., n - 2}`. -/
theorem hrMatrix_lt_lt {R : Type*} [CommRing R] {n i j : ℕ} (pA pB : R)
    (hi : i + 1 < n) (hj : j + 1 < n) :
    let s := GameScore.box (n := n) i j (by omega) (by omega)
    let sA := GameScore.box (n := n) (i + 1) j hi (by omega)
    let sB := GameScore.box (n := n) i (j + 1) (by omega) hj
    hrQ n pA pB (s, .a1) (sA, .a1) = pA ∧ hrQ n pA pB (s, .a1) (sB, .a2) = 1 - pA ∧
      hrQ n pA pB (s, .a2) (sA, .a2) = pA ∧ hrQ n pA pB (s, .a2) (sB, .b1) = 1 - pA ∧
      hrQ n pA pB (s, .b1) (sB, .b1) = pB ∧ hrQ n pA pB (s, .b1) (sA, .b2) = 1 - pB ∧
      hrQ n pA pB (s, .b2) (sB, .b2) = pB ∧ hrQ n pA pB (s, .b2) (sA, .a1) = 1 - pB :=
  hrMatrix_qq pA pB _ (hrTargets_lt_lt hi hj)

/-- Exact `Q` and `S` entries for `i ∈ {0, ..., n - 4}` and `j = n - 1`. -/
theorem hrMatrix_lt_pred_far {R : Type*} [CommRing R] {n i : ℕ} (pA pB : R)
    (hi : i + 3 < n) :
    let s := GameScore.box (n := n) i (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (i + 1) (n - 1) (by omega) (by omega)
    hrQ n pA pB (s, .a1) (sNext, .a1) = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrQ n pA pB (s, .a2) (sNext, .a2) = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrS n pA pB (s, .b1) .teamB = pB ∧ hrQ n pA pB (s, .b1) (sNext, .b2) = 1 - pB ∧
      hrS n pA pB (s, .b2) .teamB = pB ∧ hrQ n pA pB (s, .b2) (sNext, .a1) = 1 - pB :=
  hrMatrix_qs pA pB _ (hrTargets_lt_pred_far hi)

/-- Exact `Q` and `S` entries at `(n - 3, n - 1)` when `3 ≤ n`. -/
theorem hrMatrix_sub3_pred {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 3) (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega)
    hrQ n pA pB (s, .a1) (sNext, .a1) = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrQ n pA pB (s, .a2) (sNext, .a2) = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrS n pA pB (s, .b1) .teamB = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrS n pA pB (s, .b2) .teamB = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_qs pA pB _ (hrTargets_sub3_pred hn)

/-- Exact `Q` and `S` entries at `(n - 2, n - 1)` when `3 ≤ n`. -/
theorem hrMatrix_sub2_pred {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrQ n pA pB (s, .a1) (sNext, .a1) = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrQ n pA pB (s, .a2) (sNext, .a2) = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrS n pA pB (s, .b1) .teamB = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrS n pA pB (s, .b2) .teamB = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_qs pA pB _ (hrTargets_sub2_pred hn)

/-- Exact `Q` and `S` entries for `i = n - 1` and `j ∈ {0, ..., n - 4}`. -/
theorem hrMatrix_pred_lt_far {R : Type*} [CommRing R] {n j : ℕ} (pA pB : R)
    (hj : j + 3 < n) :
    let s := GameScore.box (n := n) (n - 1) j (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (j + 1) (by omega) (by omega)
    hrS n pA pB (s, .a1) .teamA = pA ∧ hrQ n pA pB (s, .a1) (sNext, .a2) = 1 - pA ∧
      hrS n pA pB (s, .a2) .teamA = pA ∧ hrQ n pA pB (s, .a2) (sNext, .b1) = 1 - pA ∧
      hrQ n pA pB (s, .b1) (sNext, .b1) = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrQ n pA pB (s, .b2) (sNext, .b2) = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_sq pA pB _ (hrTargets_pred_lt_far hj)

/-- Exact `Q` and `S` entries at `(n - 1, n - 3)` when `3 ≤ n`. -/
theorem hrMatrix_pred_sub3 {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 3) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega)
    hrS n pA pB (s, .a1) .teamA = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrS n pA pB (s, .a2) .teamA = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrQ n pA pB (s, .b1) (sNext, .b1) = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrQ n pA pB (s, .b2) (sNext, .b2) = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_sq pA pB _ (hrTargets_pred_sub3 hn)

/-- Exact `Q` and `S` entries at `(n - 1, n - 2)` when `3 ≤ n`. -/
theorem hrMatrix_pred_sub2 {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrS n pA pB (s, .a1) .teamA = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrS n pA pB (s, .a2) .teamA = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrQ n pA pB (s, .b1) (sNext, .b1) = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrQ n pA pB (s, .b2) (sNext, .b2) = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_sq pA pB _ (hrTargets_pred_sub2 hn)

/-- Exact `Q` entries at deuce `(n - 1, n - 1)` when `1 ≤ n`. -/
theorem hrMatrix_deuce {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrQ n pA pB (s, .a1) (GameScore.advA n, .a1) = pA ∧
      hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrQ n pA pB (s, .a2) (GameScore.advA n, .a2) = pA ∧
      hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrQ n pA pB (s, .b1) (GameScore.advB n, .b1) = pB ∧
      hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrQ n pA pB (s, .b2) (GameScore.advB n, .b2) = pB ∧
      hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_qq pA pB _ (hrTargets_deuce hn)

/-- Exact `Q` and `S` entries at advantage Team B `(n - 1, n)` when `1 ≤ n`. -/
theorem hrMatrix_advB {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.advB n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrQ n pA pB (s, .a1) (deuce, .a1) = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrQ n pA pB (s, .a2) (deuce, .a2) = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrS n pA pB (s, .b1) .teamB = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrS n pA pB (s, .b2) .teamB = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_qs pA pB _ (hrTargets_advB hn)

/-- Exact `Q` and `S` entries at advantage Team A `(n, n - 1)` when `1 ≤ n`. -/
theorem hrMatrix_advA {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.advA n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    hrS n pA pB (s, .a1) .teamA = pA ∧ hrQ n pA pB (s, .a1) (s, .a2) = 1 - pA ∧
      hrS n pA pB (s, .a2) .teamA = pA ∧ hrQ n pA pB (s, .a2) (s, .b1) = 1 - pA ∧
      hrQ n pA pB (s, .b1) (deuce, .b1) = pB ∧ hrQ n pA pB (s, .b1) (s, .b2) = 1 - pB ∧
      hrQ n pA pB (s, .b2) (deuce, .b2) = pB ∧ hrQ n pA pB (s, .b2) (s, .a1) = 1 - pB :=
  hrMatrix_sq pA pB _ (hrTargets_advA hn)

end MatrixBlockCases

end

end TransitionMatrices

end Papers.arxiv_2303_02942

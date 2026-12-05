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
# Modified Rally Scoring State Space and Transition Matrices (`arXiv:2303.02942`, Section 4)

Formalization of the transient state space and one-step transition block matrices for modified
rally scoring to $n$ points from DeFord and Ethier, *"Does the first-serving team have a
structural advantage in pickleball?"* (`arXiv:2303.02942`, Section 4):

1. **Transient state space (`ModifiedRallyState`, `card_modifiedRallyState`,
   `card_mrTotalState`)**: `ModifiedRallyState n := GameScore n × TeamServer` of cardinality
   $2n^2 + 4$ (and total state space `ModifiedRallyState n ⊕ Outcome` of cardinality $2n^2 + 6$)
   for $n \ge 1$, together with `ModifiedRallyState.swap`, `mrInitA`, and `mrInitB`.
2. **One-step transition maps (`mrWinTarget`, `mrLoseTarget`)**: binary-branch transitions across
   all score regimes (rally scoring up to $n - 1$, freeze at $n - 3$ and $n - 2$ when the opponent
   has $n - 1$, deuce, and advantage), team-swap equivariance, and target distinctness.
3. **Transition block matrices (`mrQ`, `mrS`, `mrQPoly`, `mrSPoly`)**: generalized over any
   `[CommRing R]` and lifted to `MvPolynomial (Fin 2) ℝ`, with entrywise block verification across
   all 10 Section 4 regimes (`MatrixBlockCases`), team-swap equivariance, and row-stochasticity on
   $[0, 1]^2$.

## Source correspondence

* `pickleball_math_2.tex` (`arXiv:2303.02942v1`, Section 4).

## Formalization notes

None.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2303_02942

@[expose] public section

/-- Transient state `(i, j, k)` for modified rally scoring to `n` points: Team A has `i` points,
Team B has `j` points, and `k ∈ {1, 2}` indicates which team is serving. -/
def ModifiedRallyState (n : ℕ) : Type :=
  GameScore n × TeamServer

/-- Decidable equality on `ModifiedRallyState n`. -/
instance instDecidableEqModifiedRallyState (n : ℕ) : DecidableEq (ModifiedRallyState n) :=
  inferInstanceAs (DecidableEq (GameScore n × TeamServer))

/-- Finiteness instance on `ModifiedRallyState n`. -/
instance instFintypeModifiedRallyState (n : ℕ) : Fintype (ModifiedRallyState n) :=
  inferInstanceAs (Fintype (GameScore n × TeamServer))

/-- Discrete measurable space on `ModifiedRallyState n`. -/
instance instMeasurableSpaceModifiedRallyState (n : ℕ) :
    MeasurableSpace (ModifiedRallyState n) := ⊤

/-- Singleton measurability on `ModifiedRallyState n`. -/
instance instMeasurableSingletonClassModifiedRallyState (n : ℕ) :
    MeasurableSingletonClass (ModifiedRallyState n) :=
  ⟨fun _ ↦ trivial⟩

/-- Team-swap involution `((i, j), k) ↦ ((j, i), swap k)` on `ModifiedRallyState n`. -/
def ModifiedRallyState.swap (n : ℕ) : ModifiedRallyState n ≃ ModifiedRallyState n :=
  Equiv.prodCongr (GameScore.swap n) TeamServer.swap

/-- Initial state `(0, 0, 1)` when Team A serves first. -/
def mrInitA {n : ℕ} (hn : 1 ≤ n) : ModifiedRallyState n :=
  (GameScore.zero hn, .a)

/-- Initial state `(0, 0, 2)` when Team B serves first. -/
def mrInitB {n : ℕ} (hn : 1 ≤ n) : ModifiedRallyState n :=
  (GameScore.zero hn, .b)

/-- Target state (transient or absorbing) when the serving team wins the rally under modified
rally scoring to `n` points. -/
def mrWinTarget (n : ℕ) (x : ModifiedRallyState n) : ModifiedRallyState n ⊕ Outcome :=
  match x.2 with
  | .a =>
    if x.1.ptsA = n then Sum.inr .teamA
    else if x.1.ptsA = n - 1 then
      if x.1.ptsB = n then
        if h : n - 1 < n then Sum.inl (GameScore.box (n - 1) (n - 1) h h, .a)
        else Sum.inl x
      else if x.1.ptsB = n - 1 then Sum.inl (GameScore.advA n, .a)
      else Sum.inr .teamA
    else if h : x.1.ptsA + 1 < n ∧ x.1.ptsB < n then
      Sum.inl (GameScore.box (x.1.ptsA + 1) x.1.ptsB h.1 h.2, .a)
    else Sum.inl x
  | .b =>
    if x.1.ptsB = n then Sum.inr .teamB
    else if x.1.ptsB = n - 1 then
      if x.1.ptsA = n then
        if h : n - 1 < n then Sum.inl (GameScore.box (n - 1) (n - 1) h h, .b)
        else Sum.inl x
      else if x.1.ptsA = n - 1 then Sum.inl (GameScore.advB n, .b)
      else Sum.inr .teamB
    else if h : x.1.ptsA < n ∧ x.1.ptsB + 1 < n then
      Sum.inl (GameScore.box x.1.ptsA (x.1.ptsB + 1) h.1 h.2, .b)
    else Sum.inl x

/-- Target state when the serving team loses the rally under modified rally scoring to `n` points.
Serve always switches to the receiving team; the receiving team scores a point unless one team has
already reached `n - 1` and the receiving team has at least `n - 3` points. -/
def mrLoseTarget (n : ℕ) (x : ModifiedRallyState n) : ModifiedRallyState n ⊕ Outcome :=
  match x.2 with
  | .a =>
    if h : (x.1.ptsA < n - 1 ∧ x.1.ptsB < n - 1) ∨ (x.1.ptsA = n - 1 ∧ x.1.ptsB + 3 < n) then
      Sum.inl (GameScore.box x.1.ptsA (x.1.ptsB + 1) (by omega) (by omega), .b)
    else Sum.inl (x.1, .b)
  | .b =>
    if h : (x.1.ptsA < n - 1 ∧ x.1.ptsB < n - 1) ∨ (x.1.ptsB = n - 1 ∧ x.1.ptsA + 3 < n) then
      Sum.inl (GameScore.box (x.1.ptsA + 1) x.1.ptsB (by omega) (by omega), .a)
    else Sum.inl (x.1, .a)

/-- Serving-team rally-win probability at transient state `x`. -/
def mrServeProb {n : ℕ} {R : Type*} (pA pB : R) (x : ModifiedRallyState n) : R :=
  match x.2 with
  | .a => pA
  | .b => pB

/-- Transient-to-transient transition block matrix `Q` for modified rally scoring to `n` over
`[CommRing R]`. -/
def mrQ {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    Matrix (ModifiedRallyState n) (ModifiedRallyState n) R :=
  twoBranchQ (mrServeProb pA pB) (mrWinTarget n) (mrLoseTarget n)

/-- Transient-to-absorbing transition block matrix `S` for modified rally scoring to `n` over
`[CommRing R]`. -/
def mrS {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) :
    Matrix (ModifiedRallyState n) Outcome R :=
  twoBranchS (mrServeProb pA pB) (mrWinTarget n) (mrLoseTarget n)

end

public section

section StateSpace

/-- Extensionality for `ModifiedRallyState n`. -/
@[ext]
theorem ModifiedRallyState.ext {n : ℕ} {x y : ModifiedRallyState n}
    (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

/-- Cardinality of the transient state space `ModifiedRallyState n` is `2 * n ^ 2 + 4` for
`1 ≤ n`. -/
theorem card_modifiedRallyState {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ModifiedRallyState n) = 2 * n ^ 2 + 4 := by
  change Fintype.card (GameScore n × TeamServer) = 2 * n ^ 2 + 4
  rw [Fintype.card_prod, card_gameScore hn, card_teamServer]
  ring

/-- Cardinality of the total state space `ModifiedRallyState n ⊕ Outcome` is `2 * n ^ 2 + 6` for
`1 ≤ n`. -/
theorem card_mrTotalState {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ModifiedRallyState n ⊕ Outcome) = 2 * n ^ 2 + 6 := by
  rw [Fintype.card_sum, card_modifiedRallyState hn, card_outcome]

/-- Entrywise evaluation of `ModifiedRallyState.swap`. -/
@[simp, grind =]
theorem modifiedRallyState_swap_apply (n : ℕ) (s : GameScore n) (k : TeamServer) :
    ModifiedRallyState.swap n (s, k) = (GameScore.swap n s, TeamServer.swap k) := rfl

/-- First coordinate after `ModifiedRallyState.swap`. -/
@[simp, grind =]
theorem modifiedRallyState_swap_fst {n : ℕ} (x : ModifiedRallyState n) :
    (ModifiedRallyState.swap n x).1 = GameScore.swap n x.1 := rfl

/-- Second coordinate after `ModifiedRallyState.swap`. -/
@[simp, grind =]
theorem modifiedRallyState_swap_snd {n : ℕ} (x : ModifiedRallyState n) :
    (ModifiedRallyState.swap n x).2 = TeamServer.swap x.2 := rfl

/-- Involution property of `ModifiedRallyState.swap`. -/
@[simp, grind =]
theorem modifiedRallyState_swap_swap {n : ℕ} (x : ModifiedRallyState n) :
    ModifiedRallyState.swap n (ModifiedRallyState.swap n x) = x :=
  (ModifiedRallyState.swap n).left_inv x

/-- Team-swap sends `mrInitA` to `mrInitB`. -/
@[simp, grind =]
theorem modifiedRallyState_swap_mrInitA {n : ℕ} (hn : 1 ≤ n) :
    ModifiedRallyState.swap n (mrInitA hn) = mrInitB hn := by
  apply ModifiedRallyState.ext
  · exact GameScore.swap_zero hn
  · rfl

/-- Team-swap sends `mrInitB` to `mrInitA`. -/
@[simp, grind =]
theorem modifiedRallyState_swap_mrInitB {n : ℕ} (hn : 1 ≤ n) :
    ModifiedRallyState.swap n (mrInitB hn) = mrInitA hn := by
  apply ModifiedRallyState.ext
  · exact GameScore.swap_zero hn
  · rfl

end StateSpace

section Transitions

private lemma ptsA_box {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (GameScore.box i j hi hj).ptsA = i := rfl

private lemma ptsB_box {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (GameScore.box i j hi hj).ptsB = j := rfl

private lemma ptsA_advA (n : ℕ) : (GameScore.advA n).ptsA = n := rfl
private lemma ptsB_advA (n : ℕ) : (GameScore.advA n).ptsB = n - 1 := rfl
private lemma ptsA_advB (n : ℕ) : (GameScore.advB n).ptsA = n - 1 := rfl
private lemma ptsB_advB (n : ℕ) : (GameScore.advB n).ptsB = n := rfl

private lemma mrWinTarget_snd_of_inl {n : ℕ} {x y : ModifiedRallyState n}
    (hy : mrWinTarget n x = Sum.inl y) : y.2 = x.2 := by
  rcases x with ⟨s, k⟩
  cases k <;> dsimp only [mrWinTarget] at hy <;> split_ifs at hy <;> cases hy <;> rfl

/-- Losing-rally target is always transient with the opposite team serving. -/
theorem mrLoseTarget_inl {n : ℕ} (x : ModifiedRallyState n) :
    ∃ y : ModifiedRallyState n, mrLoseTarget n x = Sum.inl y ∧ y.2 = TeamServer.swap x.2 := by
  rcases x with ⟨s, k⟩
  cases k <;> dsimp only [mrLoseTarget] <;> split_ifs <;> exact ⟨_, rfl, rfl⟩

/-- The winning-rally and losing-rally targets are always distinct. -/
theorem mrWinTarget_ne_loseTarget (n : ℕ) (x : ModifiedRallyState n) :
    mrWinTarget n x ≠ mrLoseTarget n x := by
  obtain ⟨y, hy, hysnd⟩ := mrLoseTarget_inl x
  intro heq
  rw [hy] at heq
  have hxsnd := mrWinTarget_snd_of_inl heq
  rw [hysnd] at hxsnd
  cases x2 : x.2 <;> simp [x2] at hxsnd

private lemma mrWinTarget_swap_aux {n : ℕ} (hn : 1 ≤ n) (s : GameScore n) :
    mrWinTarget n (GameScore.swap n s, .b) =
      Sum.map (ModifiedRallyState.swap n) Outcome.swap (mrWinTarget n (s, .a)) := by
  have hnlt : n - 1 < n := by omega
  rcases s.spec with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    dsimp only [mrWinTarget] <;>
    split_ifs <;> simp only [GameScore.swap_ptsA, GameScore.swap_ptsB] at * <;>
    first | omega | rfl

/-- `mrWinTarget` commutes with team-swap. -/
theorem mrWinTarget_swap {n : ℕ} (hn : 1 ≤ n) (x : ModifiedRallyState n) :
    mrWinTarget n (ModifiedRallyState.swap n x) =
      Sum.map (ModifiedRallyState.swap n) Outcome.swap (mrWinTarget n x) := by
  rcases x with ⟨s, k⟩
  cases k
  · exact mrWinTarget_swap_aux hn s
  · have h := mrWinTarget_swap_aux hn (GameScore.swap n s)
    have hsw : GameScore.swap n (GameScore.swap n s) = s := by apply GameScore.ext <;> rfl
    have haux := congrArg (Sum.map (ModifiedRallyState.swap n) Outcome.swap) h
    rw [hsw] at haux
    have hinvol : ∀ z : ModifiedRallyState n ⊕ Outcome,
        Sum.map (ModifiedRallyState.swap n) Outcome.swap
          (Sum.map (ModifiedRallyState.swap n) Outcome.swap z) = z := by
      intro z; cases z <;> simp
    change Sum.map (ModifiedRallyState.swap n) Outcome.swap (mrWinTarget n (s, .b)) = _ at haux
    rw [hinvol] at haux
    exact haux.symm

/-- `mrLoseTarget` commutes with team-swap. -/
theorem mrLoseTarget_swap {n : ℕ} (x : ModifiedRallyState n) :
    mrLoseTarget n (ModifiedRallyState.swap n x) =
      Sum.map (ModifiedRallyState.swap n) Outcome.swap (mrLoseTarget n x) := by
  rcases x with ⟨s, k⟩
  cases k
  · change mrLoseTarget n (GameScore.swap n s, .b) =
      Sum.map (ModifiedRallyState.swap n) Outcome.swap (mrLoseTarget n (s, .a))
    have hiff :
        ((GameScore.swap n s).ptsA < n - 1 ∧ (GameScore.swap n s).ptsB < n - 1) ∨
          ((GameScore.swap n s).ptsB = n - 1 ∧ (GameScore.swap n s).ptsA + 3 < n) ↔
        (s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsA = n - 1 ∧ s.ptsB + 3 < n) := by
      simp only [GameScore.swap_ptsA, GameScore.swap_ptsB, and_comm]
    dsimp only [mrLoseTarget]
    by_cases h1 : (s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsA = n - 1 ∧ s.ptsB + 3 < n)
    · have h2 := hiff.mpr h1
      split_ifs; rfl
    · have h2 : ¬ (((GameScore.swap n s).ptsA < n - 1 ∧ (GameScore.swap n s).ptsB < n - 1) ∨
          ((GameScore.swap n s).ptsB = n - 1 ∧ (GameScore.swap n s).ptsA + 3 < n)) :=
        fun h ↦ h1 (hiff.mp h)
      split_ifs; rfl
  · change mrLoseTarget n (GameScore.swap n s, .a) =
      Sum.map (ModifiedRallyState.swap n) Outcome.swap (mrLoseTarget n (s, .b))
    have hiff :
        ((GameScore.swap n s).ptsA < n - 1 ∧ (GameScore.swap n s).ptsB < n - 1) ∨
          ((GameScore.swap n s).ptsA = n - 1 ∧ (GameScore.swap n s).ptsB + 3 < n) ↔
        (s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsB = n - 1 ∧ s.ptsA + 3 < n) := by
      simp only [GameScore.swap_ptsA, GameScore.swap_ptsB, and_comm]
    dsimp only [mrLoseTarget]
    by_cases h1 : (s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsB = n - 1 ∧ s.ptsA + 3 < n)
    · have h2 := hiff.mpr h1
      split_ifs; rfl
    · have h2 : ¬ (((GameScore.swap n s).ptsA < n - 1 ∧ (GameScore.swap n s).ptsB < n - 1) ∨
          ((GameScore.swap n s).ptsA = n - 1 ∧ (GameScore.swap n s).ptsB + 3 < n)) :=
        fun h ↦ h1 (hiff.mp h)
      split_ifs; rfl

private lemma mrWinTarget_a_lt {n : ℕ} (s : GameScore n) (hA : s.ptsA + 1 < n) (hB : s.ptsB < n) :
    mrWinTarget n (s, .a) = Sum.inl (GameScore.box (s.ptsA + 1) s.ptsB hA hB, .a) := by
  dsimp only [mrWinTarget]; split_ifs <;> first | rfl | omega

private lemma mrWinTarget_b_lt {n : ℕ} (s : GameScore n) (hA : s.ptsA < n) (hB : s.ptsB + 1 < n) :
    mrWinTarget n (s, .b) = Sum.inl (GameScore.box s.ptsA (s.ptsB + 1) hA hB, .b) := by
  dsimp only [mrWinTarget]; split_ifs <;> first | rfl | omega

private lemma mrLoseTarget_a_move {n : ℕ} (s : GameScore n)
    (hA : s.ptsA < n) (hB : s.ptsB + 1 < n)
    (h : (s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsA = n - 1 ∧ s.ptsB + 3 < n)) :
    mrLoseTarget n (s, .a) = Sum.inl (GameScore.box s.ptsA (s.ptsB + 1) hA hB, .b) := by
  dsimp only [mrLoseTarget]; split_ifs; rfl

private lemma mrLoseTarget_a_stay {n : ℕ} (s : GameScore n)
    (h : ¬ ((s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsA = n - 1 ∧ s.ptsB + 3 < n))) :
    mrLoseTarget n (s, .a) = Sum.inl (s, .b) := by
  dsimp only [mrLoseTarget]; split_ifs; rfl

private lemma mrLoseTarget_b_move {n : ℕ} (s : GameScore n)
    (hA : s.ptsA + 1 < n) (hB : s.ptsB < n)
    (h : (s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsB = n - 1 ∧ s.ptsA + 3 < n)) :
    mrLoseTarget n (s, .b) = Sum.inl (GameScore.box (s.ptsA + 1) s.ptsB hA hB, .a) := by
  dsimp only [mrLoseTarget]; split_ifs; rfl

private lemma mrLoseTarget_b_stay {n : ℕ} (s : GameScore n)
    (h : ¬ ((s.ptsA < n - 1 ∧ s.ptsB < n - 1) ∨ (s.ptsB = n - 1 ∧ s.ptsA + 3 < n))) :
    mrLoseTarget n (s, .b) = Sum.inl (s, .a) := by
  dsimp only [mrLoseTarget]; split_ifs; rfl

section CaseSpecifications

variable {n : ℕ} (hn : 3 ≤ n)
include hn

/-- Specification for `mrWinTarget` on `0 ≤ i, j ≤ n - 2` with Team A serving. -/
@[simp]
theorem mrWinTarget_box_a {i j : ℕ} (hi : i ≤ n - 2) (hj : j ≤ n - 2) :
    mrWinTarget n (GameScore.box i j (by omega) (by omega), .a) =
      Sum.inl (GameScore.box (i + 1) j (by omega) (by omega), .a) := by
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | (simp only [ptsA_box, ptsB_box] at *; omega)

/-- Specification for `mrLoseTarget` on `0 ≤ i, j ≤ n - 2` with Team A serving. -/
@[simp]
theorem mrLoseTarget_box_a {i j : ℕ} (hi : i ≤ n - 2) (hj : j ≤ n - 2) :
    mrLoseTarget n (GameScore.box i j (by omega) (by omega), .a) =
      Sum.inl (GameScore.box i (j + 1) (by omega) (by omega), .b) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · rfl
  · simp only [ptsA_box, ptsB_box] at h
    omega

/-- Specification for `mrWinTarget` on `0 ≤ i, j ≤ n - 2` with Team B serving. -/
@[simp]
theorem mrWinTarget_box_b {i j : ℕ} (hi : i ≤ n - 2) (hj : j ≤ n - 2) :
    mrWinTarget n (GameScore.box i j (by omega) (by omega), .b) =
      Sum.inl (GameScore.box i (j + 1) (by omega) (by omega), .b) := by
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | (simp only [ptsA_box, ptsB_box] at *; omega)

/-- Specification for `mrLoseTarget` on `0 ≤ i, j ≤ n - 2` with Team B serving. -/
@[simp]
theorem mrLoseTarget_box_b {i j : ℕ} (hi : i ≤ n - 2) (hj : j ≤ n - 2) :
    mrLoseTarget n (GameScore.box i j (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (i + 1) j (by omega) (by omega), .a) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · rfl
  · simp only [ptsA_box, ptsB_box] at h
    omega

/-- Specification for `mrWinTarget` on `(i, n - 1, 1)` for any `i ≤ n - 2`. -/
@[simp]
theorem mrWinTarget_sub_one_right_a {i : ℕ} (hi : i ≤ n - 2) :
    mrWinTarget n (GameScore.box i (n - 1) (by omega) (by omega), .a) =
      Sum.inl (GameScore.box (i + 1) (n - 1) (by omega) (by omega), .a) := by
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | (simp only [ptsA_box, ptsB_box] at *; omega)

/-- Specification for `mrLoseTarget` on `(i, n - 1, 1)` for any `i ≤ n - 2`. -/
@[simp]
theorem mrLoseTarget_sub_one_right_a {i : ℕ} (hi : i ≤ n - 2) :
    mrLoseTarget n (GameScore.box i (n - 1) (by omega) (by omega), .a) =
      Sum.inl (GameScore.box i (n - 1) (by omega) (by omega), .b) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrWinTarget` on `(i, n - 1, 2)` for any `i ≤ n - 2`. -/
@[simp]
theorem mrWinTarget_sub_one_right_b {i : ℕ} (hi : i ≤ n - 2) :
    mrWinTarget n (GameScore.box i (n - 1) (by omega) (by omega), .b) = Sum.inr .teamB := by
  have hA : (GameScore.box (n := n) i (n - 1) (by omega) (by omega)).ptsA = i := rfl
  have hB : (GameScore.box (n := n) i (n - 1) (by omega) (by omega)).ptsB = n - 1 := rfl
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrLoseTarget` on `(i, n - 1, 2)` when `i + 4 ≤ n` (`i ≤ n - 4`). -/
@[simp]
theorem mrLoseTarget_sub_four_right_b {i : ℕ} (hi : i + 4 ≤ n) :
    mrLoseTarget n (GameScore.box i (n - 1) (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (i + 1) (n - 1) (by omega) (by omega), .a) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · rfl
  · simp only [ptsA_box, ptsB_box, true_and] at h
    omega

/-- Specification for `mrLoseTarget` freeze at `(n - 3, n - 1, 2)`. -/
@[simp]
theorem mrLoseTarget_sub_three_right_b :
    mrLoseTarget n (GameScore.box (n - 3) (n - 1) (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (n - 3) (n - 1) (by omega) (by omega), .a) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrLoseTarget` freeze at `(n - 2, n - 1, 2)`. -/
@[simp]
theorem mrLoseTarget_sub_two_right_b :
    mrLoseTarget n (GameScore.box (n - 2) (n - 1) (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (n - 2) (n - 1) (by omega) (by omega), .a) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrWinTarget` on `(n - 1, j, 1)` for any `j ≤ n - 2`. -/
@[simp]
theorem mrWinTarget_sub_one_left_a {j : ℕ} (hj : j ≤ n - 2) :
    mrWinTarget n (GameScore.box (n - 1) j (by omega) (by omega), .a) = Sum.inr .teamA := by
  have hA : (GameScore.box (n := n) (n - 1) j (by omega) (by omega)).ptsA = n - 1 := rfl
  have hB : (GameScore.box (n := n) (n - 1) j (by omega) (by omega)).ptsB = j := rfl
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrLoseTarget` on `(n - 1, j, 1)` when `j + 4 ≤ n` (`j ≤ n - 4`). -/
@[simp]
theorem mrLoseTarget_sub_four_left_a {j : ℕ} (hj : j + 4 ≤ n) :
    mrLoseTarget n (GameScore.box (n - 1) j (by omega) (by omega), .a) =
      Sum.inl (GameScore.box (n - 1) (j + 1) (by omega) (by omega), .b) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · rfl
  · simp only [ptsA_box, ptsB_box, true_and] at h
    omega

/-- Specification for `mrLoseTarget` freeze at `(n - 1, n - 3, 1)`. -/
@[simp]
theorem mrLoseTarget_sub_three_left_a :
    mrLoseTarget n (GameScore.box (n - 1) (n - 3) (by omega) (by omega), .a) =
      Sum.inl (GameScore.box (n - 1) (n - 3) (by omega) (by omega), .b) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrLoseTarget` freeze at `(n - 1, n - 2, 1)`. -/
@[simp]
theorem mrLoseTarget_sub_two_left_a :
    mrLoseTarget n (GameScore.box (n - 1) (n - 2) (by omega) (by omega), .a) =
      Sum.inl (GameScore.box (n - 1) (n - 2) (by omega) (by omega), .b) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrWinTarget` on `(n - 1, j, 2)` for any `j ≤ n - 2`. -/
@[simp]
theorem mrWinTarget_sub_one_left_b {j : ℕ} (hj : j ≤ n - 2) :
    mrWinTarget n (GameScore.box (n - 1) j (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (n - 1) (j + 1) (by omega) (by omega), .b) := by
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | (simp only [ptsA_box, ptsB_box] at *; omega)

/-- Specification for `mrLoseTarget` on `(n - 1, j, 2)` for any `j ≤ n - 2`. -/
@[simp]
theorem mrLoseTarget_sub_one_left_b {j : ℕ} (hj : j ≤ n - 2) :
    mrLoseTarget n (GameScore.box (n - 1) j (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (n - 1) j (by omega) (by omega), .a) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrWinTarget` at deuce `(n - 1, n - 1, 1)`. -/
@[simp]
theorem mrWinTarget_deuce_a :
    mrWinTarget n (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .a) =
      Sum.inl (GameScore.advA n, .a) := by
  have hA : (GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)).ptsA = n - 1 := rfl
  have hB : (GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)).ptsB = n - 1 := rfl
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrLoseTarget` at deuce `(n - 1, n - 1, 1)`. -/
@[simp]
theorem mrLoseTarget_deuce_a :
    mrLoseTarget n (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .a) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .b) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

/-- Specification for `mrWinTarget` at deuce `(n - 1, n - 1, 2)`. -/
@[simp]
theorem mrWinTarget_deuce_b :
    mrWinTarget n (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .b) =
      Sum.inl (GameScore.advB n, .b) := by
  have hA : (GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)).ptsA = n - 1 := rfl
  have hB : (GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)).ptsB = n - 1 := rfl
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrLoseTarget` at deuce `(n - 1, n - 1, 2)`. -/
@[simp]
theorem mrLoseTarget_deuce_b :
    mrLoseTarget n (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .b) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .a) := by
  dsimp only [mrLoseTarget]
  split_ifs with h
  · simp only [ptsA_box, ptsB_box] at h
    omega
  · rfl

end CaseSpecifications

section AdvSpecifications

/-- Specification for `mrWinTarget` at advantage Team B `(n - 1, n, 1)`. -/
@[simp]
theorem mrWinTarget_advB_a {n : ℕ} (hn : 3 ≤ n) :
    mrWinTarget n (GameScore.advB n, .a) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .a) := by
  have hA : (GameScore.advB n).ptsA = n - 1 := rfl
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrLoseTarget` at advantage Team B `(n - 1, n, 1)`. -/
@[simp]
theorem mrLoseTarget_advB_a {n : ℕ} :
    mrLoseTarget n (GameScore.advB n, .a) = Sum.inl (GameScore.advB n, .b) := by
  have hA : (GameScore.advB n).ptsA = n - 1 := rfl
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [mrLoseTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrWinTarget` at advantage Team B `(n - 1, n, 2)`. -/
@[simp]
theorem mrWinTarget_advB_b {n : ℕ} :
    mrWinTarget n (GameScore.advB n, .b) = Sum.inr .teamB := by
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [mrWinTarget]
  split_ifs; rfl

/-- Specification for `mrLoseTarget` at advantage Team B `(n - 1, n, 2)`. -/
@[simp]
theorem mrLoseTarget_advB_b {n : ℕ} :
    mrLoseTarget n (GameScore.advB n, .b) = Sum.inl (GameScore.advB n, .a) := by
  have hA : (GameScore.advB n).ptsA = n - 1 := rfl
  have hB : (GameScore.advB n).ptsB = n := rfl
  dsimp only [mrLoseTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrWinTarget` at advantage Team A `(n, n - 1, 1)`. -/
@[simp]
theorem mrWinTarget_advA_a {n : ℕ} :
    mrWinTarget n (GameScore.advA n, .a) = Sum.inr .teamA := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  dsimp only [mrWinTarget]
  split_ifs; rfl

/-- Specification for `mrLoseTarget` at advantage Team A `(n, n - 1, 1)`. -/
@[simp]
theorem mrLoseTarget_advA_a {n : ℕ} :
    mrLoseTarget n (GameScore.advA n, .a) = Sum.inl (GameScore.advA n, .b) := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  have hB : (GameScore.advA n).ptsB = n - 1 := rfl
  dsimp only [mrLoseTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrWinTarget` at advantage Team A `(n, n - 1, 2)`. -/
@[simp]
theorem mrWinTarget_advA_b {n : ℕ} (hn : 3 ≤ n) :
    mrWinTarget n (GameScore.advA n, .b) =
      Sum.inl (GameScore.box (n - 1) (n - 1) (by omega) (by omega), .b) := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  have hB : (GameScore.advA n).ptsB = n - 1 := rfl
  dsimp only [mrWinTarget]
  split_ifs <;> first | rfl | omega

/-- Specification for `mrLoseTarget` at advantage Team A `(n, n - 1, 2)`. -/
@[simp]
theorem mrLoseTarget_advA_b {n : ℕ} :
    mrLoseTarget n (GameScore.advA n, .b) = Sum.inl (GameScore.advA n, .a) := by
  have hA : (GameScore.advA n).ptsA = n := rfl
  have hB : (GameScore.advA n).ptsB = n - 1 := rfl
  dsimp only [mrLoseTarget]
  split_ifs <;> first | rfl | omega

end AdvSpecifications

end Transitions

section TransitionMatrices

/-- Evaluation of `mrServeProb` when Team A serves. -/
@[simp, grind =]
theorem mrServeProb_a {n : ℕ} {R : Type*} (pA pB : R) (s : GameScore n) :
    mrServeProb pA pB (s, .a) = pA := rfl

/-- Evaluation of `mrServeProb` when Team B serves. -/
@[simp, grind =]
theorem mrServeProb_b {n : ℕ} {R : Type*} (pA pB : R) (s : GameScore n) :
    mrServeProb pA pB (s, .b) = pB := rfl

/-- Evaluation of `mrServeProb` after team swap. -/
@[simp, grind =]
theorem mrServeProb_swap {n : ℕ} {R : Type*} (pA pB : R) (x : ModifiedRallyState n) :
    mrServeProb pA pB (ModifiedRallyState.swap n x) = mrServeProb pB pA x := by
  rcases x with ⟨s, k⟩
  cases k <;> rfl

/-- Polynomial transient-to-transient transition block matrix over `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def mrQPoly (n : ℕ) :
    Matrix (ModifiedRallyState n) (ModifiedRallyState n) (MvPolynomial (Fin 2) ℝ) :=
  mrQ n polyPA polyPB

/-- Polynomial transient-to-absorbing transition block matrix over `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def mrSPoly (n : ℕ) :
    Matrix (ModifiedRallyState n) Outcome (MvPolynomial (Fin 2) ℝ) :=
  mrS n polyPA polyPB

/-- Entrywise evaluation of `mrQ`. -/
@[simp, grind =]
theorem mrQ_apply {R : Type*} [CommRing R] (n : ℕ) (pA pB : R) (x y : ModifiedRallyState n) :
    mrQ n pA pB x y =
      if Sum.inl y = mrWinTarget n x then mrServeProb pA pB x
      else if Sum.inl y = mrLoseTarget n x then 1 - mrServeProb pA pB x
      else 0 := rfl

/-- Entrywise evaluation of `mrS`. -/
@[simp, grind =]
theorem mrS_apply {R : Type*} [CommRing R] (n : ℕ) (pA pB : R)
    (x : ModifiedRallyState n) (a : Outcome) :
    mrS n pA pB x a =
      if Sum.inr a = mrWinTarget n x then mrServeProb pA pB x
      else if Sum.inr a = mrLoseTarget n x then 1 - mrServeProb pA pB x
      else 0 := rfl

/-- Evaluating `mrQ` along a transient winning-rally transition yields `mrServeProb pA pB x`. -/
theorem mrQ_of_winTarget {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {x y : ModifiedRallyState n} (hy : mrWinTarget n x = Sum.inl y) :
    mrQ n pA pB x y = mrServeProb pA pB x := by
  simp [mrQ_apply, hy]

/-- Evaluating `mrQ` along a transient losing-rally transition yields `1 - mrServeProb pA pB x`. -/
theorem mrQ_of_loseTarget {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {x y : ModifiedRallyState n} (hy : mrLoseTarget n x = Sum.inl y) :
    mrQ n pA pB x y = 1 - mrServeProb pA pB x := by
  have hne : Sum.inl y ≠ mrWinTarget n x :=
    fun heq ↦ mrWinTarget_ne_loseTarget n x (heq.symm.trans hy.symm)
  simp [mrQ_apply, hne, hy]

/-- Evaluating `mrS` along an absorbing winning-rally transition yields `mrServeProb pA pB x`. -/
theorem mrS_of_winTarget {R : Type*} [CommRing R] {n : ℕ} (pA pB : R)
    {x : ModifiedRallyState n} {a : Outcome} (ha : mrWinTarget n x = Sum.inr a) :
    mrS n pA pB x a = mrServeProb pA pB x := by
  simp [mrS_apply, ha]

/-- Specialization of `mrQPoly` at `(pA, pB)` via polynomial evaluation equals `mrQ n pA pB`. -/
theorem mrQPoly_map (n : ℕ) (pA pB : ℝ) :
    (mrQPoly n).map (MvPolynomial.eval ![pA, pB]) = mrQ n pA pB := by
  dsimp only [mrQPoly, mrQ]
  rw [twoBranchQ_map]
  refine congrArg (fun f ↦ twoBranchQ f (mrWinTarget n) (mrLoseTarget n)) ?_
  ext ⟨s, k⟩
  cases k <;> simp

/-- Specialization of `mrSPoly` at `(pA, pB)` via polynomial evaluation equals `mrS n pA pB`. -/
theorem mrSPoly_map (n : ℕ) (pA pB : ℝ) :
    (mrSPoly n).map (MvPolynomial.eval ![pA, pB]) = mrS n pA pB := by
  dsimp only [mrSPoly, mrS]
  rw [twoBranchS_map]
  refine congrArg (fun f ↦ twoBranchS f (mrWinTarget n) (mrLoseTarget n)) ?_
  ext ⟨s, k⟩
  cases k <;> simp

/-- Specialization of `mrQPoly` at `(pA, pB)` via `MvPolynomial.eval₂Hom` equals `mrQ n pA pB`.
-/
theorem mrQPoly_map_eval (n : ℕ) (pA pB : ℝ) :
    (mrQPoly n).map (MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB]) = mrQ n pA pB :=
  mrQPoly_map n pA pB

/-- Specialization of `mrSPoly` at `(pA, pB)` via `MvPolynomial.eval₂Hom` equals `mrS n pA pB`.
-/
theorem mrSPoly_map_eval (n : ℕ) (pA pB : ℝ) :
    (mrSPoly n).map (MvPolynomial.eval₂Hom (RingHom.id ℝ) ![pA, pB]) = mrS n pA pB :=
  mrSPoly_map n pA pB

/-- Team-swap equivariance of `mrQ`. -/
theorem mrQ_submatrix_swap {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    (mrQ n pA pB).submatrix (ModifiedRallyState.swap n) (ModifiedRallyState.swap n) =
      mrQ n pB pA :=
  twoBranchQ_submatrix (ModifiedRallyState.swap n) Outcome.swap
    (mrServeProb pA pB) (mrServeProb pB pA) (mrWinTarget n) (mrLoseTarget n)
    (mrWinTarget_swap hn) mrLoseTarget_swap (fun x ↦ (mrServeProb_swap pA pB x).symm)

/-- Team-swap equivariance of `mrS`. -/
theorem mrS_submatrix_swap {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    (mrS n pA pB).submatrix (ModifiedRallyState.swap n) Outcome.swap = mrS n pB pA :=
  twoBranchS_submatrix (ModifiedRallyState.swap n) Outcome.swap
    (mrServeProb pA pB) (mrServeProb pB pA) (mrWinTarget n) (mrLoseTarget n)
    (mrWinTarget_swap hn) mrLoseTarget_swap (fun x ↦ (mrServeProb_swap pA pB x).symm)

/-- Simultaneous team-swap equivariance for `(mrQ, mrS)`. -/
theorem mr_submatrix_swap {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    (mrQ n pA pB).submatrix (ModifiedRallyState.swap n) (ModifiedRallyState.swap n) =
        mrQ n pB pA ∧
      (mrS n pA pB).submatrix (ModifiedRallyState.swap n) Outcome.swap = mrS n pB pA :=
  ⟨mrQ_submatrix_swap hn pA pB, mrS_submatrix_swap hn pA pB⟩

/-- Row-stochasticity of the modified rally scoring transition block matrix for all
`(pA, pB) ∈ [0, 1]^2`. -/
theorem isStochasticMatrix_fromBlocks_mr (n : ℕ) {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    IsStochasticMatrix
      (Matrix.fromBlocks (mrQ n pA pB) (mrS n pA pB)
        (0 : Matrix Outcome (ModifiedRallyState n) ℝ) (1 : Matrix Outcome Outcome ℝ)) := by
  refine isStochasticMatrix_fromBlocks_twoBranch (mrServeProb pA pB)
    (mrWinTarget n) (mrLoseTarget n) ?_ ?_ (mrWinTarget_ne_loseTarget n) <;>
    · intro ⟨s, k⟩; cases k <;> assumption

section MatrixBlockCases

/-- Exact `Q` entries for `i, j ∈ {0, ..., n - 2}` in Section 4 (`pickleball_math_2.tex`). -/
theorem mrMatrix_lt_lt {R : Type*} [CommRing R] {n i j : ℕ} (pA pB : R)
    (hi : i + 1 < n) (hj : j + 1 < n) :
    let s := GameScore.box (n := n) i j (by omega) (by omega)
    let sA := GameScore.box (n := n) (i + 1) j hi (by omega)
    let sB := GameScore.box (n := n) i (j + 1) (by omega) hj
    mrQ n pA pB (s, .a) (sA, .a) = pA ∧ mrQ n pA pB (s, .a) (sB, .b) = 1 - pA ∧
      mrQ n pA pB (s, .b) (sB, .b) = pB ∧ mrQ n pA pB (s, .b) (sA, .a) = 1 - pB := by
  intro s sA sB
  have hlt : 3 ≤ n ∨ n = 2 := by omega
  have hwA : mrWinTarget n (s, .a) = Sum.inl (sA, .a) := by
    dsimp only [mrWinTarget, s, sA]
    split_ifs <;> first | rfl | (simp only [ptsA_box, ptsB_box] at *; omega)
  have hlA : mrLoseTarget n (s, .a) = Sum.inl (sB, .b) := by
    dsimp only [mrLoseTarget, s, sB]
    split_ifs with h
    · rfl
    · simp only [ptsA_box, ptsB_box] at h; omega
  have hwB : mrWinTarget n (s, .b) = Sum.inl (sB, .b) := by
    dsimp only [mrWinTarget, s, sB]
    split_ifs <;> first | rfl | (simp only [ptsA_box, ptsB_box] at *; omega)
  have hlB : mrLoseTarget n (s, .b) = Sum.inl (sA, .a) := by
    dsimp only [mrLoseTarget, s, sA]
    split_ifs with h
    · rfl
    · simp only [ptsA_box, ptsB_box] at h; omega
  exact ⟨mrQ_of_winTarget pA pB hwA, mrQ_of_loseTarget pA pB hlA,
    mrQ_of_winTarget pA pB hwB, mrQ_of_loseTarget pA pB hlB⟩

/-- Exact `Q` and `S` entries for `i ∈ {0, ..., n - 4}` (`i + 3 < n`) and `j = n - 1` in Section 4.
-/
theorem mrMatrix_lt_pred_far {R : Type*} [CommRing R] {n i : ℕ} (pA pB : R)
    (hi : i + 3 < n) :
    let s := GameScore.box (n := n) i (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (i + 1) (n - 1) (by omega) (by omega)
    mrQ n pA pB (s, .a) (sNext, .a) = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrS n pA pB (s, .b) .teamB = pB ∧ mrQ n pA pB (s, .b) (sNext, .a) = 1 - pB :=
  ⟨mrQ_of_winTarget pA pB (mrWinTarget_sub_one_right_a (by omega) (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_one_right_a (by omega) (by omega)),
    mrS_of_winTarget pA pB (mrWinTarget_sub_one_right_b (by omega) (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_four_right_b (by omega) (by omega))⟩

/-- Exact `Q` and `S` entries at `(n - 3, n - 1)` when `3 ≤ n` in Section 4. -/
theorem mrMatrix_sub3_pred {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 3) (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega)
    mrQ n pA pB (s, .a) (sNext, .a) = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrS n pA pB (s, .b) .teamB = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  have hwA := mrWinTarget_sub_one_right_a hn (i := n - 3) (by omega)
  have hbox : GameScore.box (n := n) (n - 3 + 1) (n - 1) (by omega) (by omega) =
      GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega) := by
    apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]; omega
  rw [hbox] at hwA
  exact ⟨mrQ_of_winTarget pA pB hwA,
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_one_right_a hn (by omega)),
    mrS_of_winTarget pA pB (mrWinTarget_sub_one_right_b hn (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_three_right_b hn)⟩

/-- Exact `Q` and `S` entries at `(n - 2, n - 1)` when `3 ≤ n` in Section 4. -/
theorem mrMatrix_sub2_pred {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 2) (n - 1) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    mrQ n pA pB (s, .a) (sNext, .a) = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrS n pA pB (s, .b) .teamB = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  have hwA := mrWinTarget_sub_one_right_a hn (i := n - 2) (by omega)
  have hbox : GameScore.box (n := n) (n - 2 + 1) (n - 1) (by omega) (by omega) =
      GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega) := by
    apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]; omega
  rw [hbox] at hwA
  exact ⟨mrQ_of_winTarget pA pB hwA,
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_one_right_a hn (by omega)),
    mrS_of_winTarget pA pB (mrWinTarget_sub_one_right_b hn (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_two_right_b hn)⟩

/-- Exact `Q` and `S` entries for `i = n - 1` and `j ∈ {0, ..., n - 4}` (`j + 3 < n`) in Section 4.
-/
theorem mrMatrix_pred_lt_far {R : Type*} [CommRing R] {n j : ℕ} (pA pB : R)
    (hj : j + 3 < n) :
    let s := GameScore.box (n := n) (n - 1) j (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (j + 1) (by omega) (by omega)
    mrS n pA pB (s, .a) .teamA = pA ∧ mrQ n pA pB (s, .a) (sNext, .b) = 1 - pA ∧
      mrQ n pA pB (s, .b) (sNext, .b) = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB :=
  ⟨mrS_of_winTarget pA pB (mrWinTarget_sub_one_left_a (by omega) (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_four_left_a (by omega) (by omega)),
    mrQ_of_winTarget pA pB (mrWinTarget_sub_one_left_b (by omega) (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_one_left_b (by omega) (by omega))⟩

/-- Exact `Q` and `S` entries at `(n - 1, n - 3)` when `3 ≤ n` in Section 4. -/
theorem mrMatrix_pred_sub3 {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 3) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega)
    mrS n pA pB (s, .a) .teamA = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrQ n pA pB (s, .b) (sNext, .b) = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  have hwB := mrWinTarget_sub_one_left_b hn (j := n - 3) (by omega)
  have hbox : GameScore.box (n := n) (n - 1) (n - 3 + 1) (by omega) (by omega) =
      GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega) := by
    apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]; omega
  rw [hbox] at hwB
  exact ⟨mrS_of_winTarget pA pB (mrWinTarget_sub_one_left_a hn (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_three_left_a hn),
    mrQ_of_winTarget pA pB hwB,
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_one_left_b hn (by omega))⟩

/-- Exact `Q` and `S` entries at `(n - 1, n - 2)` when `3 ≤ n` in Section 4. -/
theorem mrMatrix_pred_sub2 {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 2) (by omega) (by omega)
    let sNext := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    mrS n pA pB (s, .a) .teamA = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrQ n pA pB (s, .b) (sNext, .b) = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  have hwB := mrWinTarget_sub_one_left_b hn (j := n - 2) (by omega)
  have hbox : GameScore.box (n := n) (n - 1) (n - 2 + 1) (by omega) (by omega) =
      GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega) := by
    apply GameScore.ext <;> simp only [GameScore.ptsA_box, GameScore.ptsB_box]; omega
  rw [hbox] at hwB
  exact ⟨mrS_of_winTarget pA pB (mrWinTarget_sub_one_left_a hn (by omega)),
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_two_left_a hn),
    mrQ_of_winTarget pA pB hwB,
    mrQ_of_loseTarget pA pB (mrLoseTarget_sub_one_left_b hn (by omega))⟩

/-- Exact `Q` entries at deuce `(n - 1, n - 1)` when `1 ≤ n` in Section 4. -/
theorem mrMatrix_deuce {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    mrQ n pA pB (s, .a) (GameScore.advA n, .a) = pA ∧
      mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrQ n pA pB (s, .b) (GameScore.advB n, .b) = pB ∧
      mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  intro s
  have hwA : mrWinTarget n (s, .a) = Sum.inl (GameScore.advA n, .a) := by
    dsimp only [mrWinTarget, s]; simp only [ptsA_box, ptsB_box]; split_ifs <;> first | rfl | omega
  have hlA : mrLoseTarget n (s, .a) = Sum.inl (s, .b) :=
    mrLoseTarget_a_stay _ (by simp only [s, ptsA_box, ptsB_box]; omega)
  have hwB : mrWinTarget n (s, .b) = Sum.inl (GameScore.advB n, .b) := by
    dsimp only [mrWinTarget, s]; simp only [ptsA_box, ptsB_box]; split_ifs <;> first | rfl | omega
  have hlB : mrLoseTarget n (s, .b) = Sum.inl (s, .a) :=
    mrLoseTarget_b_stay _ (by simp only [s, ptsA_box, ptsB_box]; omega)
  exact ⟨mrQ_of_winTarget pA pB hwA, mrQ_of_loseTarget pA pB hlA,
    mrQ_of_winTarget pA pB hwB, mrQ_of_loseTarget pA pB hlB⟩

/-- Exact `Q` and `S` entries at advantage Team B `(n - 1, n)` when `1 ≤ n` in Section 4. -/
theorem mrMatrix_advB {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.advB n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    mrQ n pA pB (s, .a) (deuce, .a) = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrS n pA pB (s, .b) .teamB = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  intro s deuce
  have hwA : mrWinTarget n (s, .a) = Sum.inl (deuce, .a) := by
    dsimp only [mrWinTarget, s]
    simp only [ptsA_advB, ptsB_advB]
    split_ifs <;> first | rfl | omega
  have hlA : mrLoseTarget n (s, .a) = Sum.inl (s, .b) := mrLoseTarget_advB_a
  have hwB : mrWinTarget n (s, .b) = Sum.inr .teamB := mrWinTarget_advB_b
  have hlB : mrLoseTarget n (s, .b) = Sum.inl (s, .a) := mrLoseTarget_advB_b
  exact ⟨mrQ_of_winTarget pA pB hwA, mrQ_of_loseTarget pA pB hlA,
    mrS_of_winTarget pA pB hwB, mrQ_of_loseTarget pA pB hlB⟩

/-- Exact `Q` and `S` entries at advantage Team A `(n, n - 1)` when `1 ≤ n` in Section 4. -/
theorem mrMatrix_advA {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (pA pB : R) :
    let s := GameScore.advA n
    let deuce := GameScore.box (n := n) (n - 1) (n - 1) (by omega) (by omega)
    mrS n pA pB (s, .a) .teamA = pA ∧ mrQ n pA pB (s, .a) (s, .b) = 1 - pA ∧
      mrQ n pA pB (s, .b) (deuce, .b) = pB ∧ mrQ n pA pB (s, .b) (s, .a) = 1 - pB := by
  intro s deuce
  have hwA : mrWinTarget n (s, .a) = Sum.inr .teamA := mrWinTarget_advA_a
  have hlA : mrLoseTarget n (s, .a) = Sum.inl (s, .b) := mrLoseTarget_advA_a
  have hwB : mrWinTarget n (s, .b) = Sum.inl (deuce, .b) := by
    dsimp only [mrWinTarget, s]
    simp only [ptsA_advA, ptsB_advA]
    split_ifs <;> first | rfl | omega
  have hlB : mrLoseTarget n (s, .b) = Sum.inl (s, .a) := mrLoseTarget_advA_b
  exact ⟨mrS_of_winTarget pA pB hwA, mrQ_of_loseTarget pA pB hlA,
    mrQ_of_winTarget pA pB hwB, mrQ_of_loseTarget pA pB hlB⟩

end MatrixBlockCases

end TransitionMatrices

end

end Papers.arxiv_2303_02942

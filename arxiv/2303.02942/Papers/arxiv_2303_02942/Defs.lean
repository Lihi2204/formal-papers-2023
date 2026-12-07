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

public import PaperLib.Probability.MarkovChain.AbsorbingMoments
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Shared Carriers and Basic Definitions (`arXiv:2303.02942`)
Core kernel-reducible carriers and basic API for DeFord and Ethier (`arXiv:2303.02942v2`),
Sections 2–6. Formalization notes: None. -/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2303_02942

@[expose] public section

/-- The two absorbing outcomes of a pickleball game: Team A wins or Team B wins. -/
inductive Outcome : Type | teamA | teamB deriving DecidableEq, Repr

/-- Equivalence between `Outcome` and `Bool`. -/
def outcomeEquivBool : Outcome ≃ Bool :=
  ⟨fun | .teamA => false | .teamB => true, fun | false => .teamA | true => .teamB,
    fun x ↦ by cases x <;> rfl, fun b ↦ by cases b <;> rfl⟩

/-- `Fintype` instance for `Outcome`. -/
instance instFintypeOutcome : Fintype Outcome := Fintype.ofEquiv Bool outcomeEquivBool.symm
/-- Discrete `MeasurableSpace` instance for `Outcome`. -/
instance instMeasurableSpaceOutcome : MeasurableSpace Outcome := ⊤
/-- `MeasurableSingletonClass` instance for `Outcome`. -/
instance instMeasurableSingletonClassOutcome : MeasurableSingletonClass Outcome :=
  ⟨fun _ ↦ trivial⟩

/-- Equivalence between `Outcome` and `Fin 2`. -/
def outcomeEquivFin2 : Outcome ≃ Fin 2 :=
  ⟨fun | .teamA => 0 | .teamB => 1, fun i ↦ if i = 0 then .teamA else .teamB,
    fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Swapping Team A and Team B on `Outcome`. -/
def Outcome.swap : Outcome ≃ Outcome :=
  ⟨fun | .teamA => .teamB | .teamB => .teamA, fun | .teamA => .teamB | .teamB => .teamA,
    fun x ↦ by cases x <;> rfl, fun x ↦ by cases x <;> rfl⟩

/-- Doubles server position `k ∈ {1, 2, 3, 4}` (`a1`, `a2`, `b1`, `b2`). -/
inductive DoublesServer : Type | a1 | a2 | b1 | b2 deriving DecidableEq, Repr

/-- Equivalence between `DoublesServer` and `Fin 4`. -/
def doublesServerEquivFin4 : DoublesServer ≃ Fin 4 :=
  ⟨fun | .a1 => 0 | .a2 => 1 | .b1 => 2 | .b2 => 3,
    fun | ⟨0, _⟩ => .a1 | ⟨1, _⟩ => .a2 | ⟨2, _⟩ => .b1 | ⟨3, _⟩ => .b2,
    fun k ↦ by cases k <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩

/-- `Fintype` instance for `DoublesServer`. -/
instance instFintypeDoublesServer : Fintype DoublesServer :=
  Fintype.ofEquiv (Fin 4) doublesServerEquivFin4.symm

/-- Swapping Team A and Team B on `DoublesServer`: `1 ↔ 3` and `2 ↔ 4`. -/
def DoublesServer.swap : DoublesServer ≃ DoublesServer :=
  ⟨fun | .a1 => .b1 | .a2 => .b2 | .b1 => .a1 | .b2 => .a2,
    fun | .a1 => .b1 | .a2 => .b2 | .b1 => .a1 | .b2 => .a2,
    fun k ↦ by cases k <;> rfl, fun k ↦ by cases k <;> rfl⟩

/-- Single server indicator `k ∈ {1, 2}`: Team A serves (`a`) or Team B serves (`b`). -/
inductive TeamServer : Type | a | b deriving DecidableEq, Repr

/-- Equivalence between `TeamServer` and `Bool`. -/
def teamServerEquivBool : TeamServer ≃ Bool :=
  ⟨fun | .a => false | .b => true, fun | false => .a | true => .b,
    fun k ↦ by cases k <;> rfl, fun b ↦ by cases b <;> rfl⟩

/-- `Fintype` instance for `TeamServer`. -/
instance instFintypeTeamServer : Fintype TeamServer := Fintype.ofEquiv Bool teamServerEquivBool.symm

/-- Swapping Team A and Team B on `TeamServer`. -/
def TeamServer.swap : TeamServer ≃ TeamServer :=
  ⟨fun | .a => .b | .b => .a, fun | .a => .b | .b => .a,
    fun k ↦ by cases k <;> rfl, fun k ↦ by cases k <;> rfl⟩

/-- Valid transient score pairs `(i, j) ∈ {0, ..., n - 1}^2 ∪ {(n - 1, n), (n, n - 1)}`. -/
def ValidScorePair (n : ℕ) (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  (p.1.1 < n ∧ p.2.1 < n) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n) ∨ (p.1.1 = n ∧ p.2.1 = n - 1)

/-- Decidable predicate instance for `ValidScorePair`. -/
instance instDecidablePredValidScorePair (n : ℕ) : DecidablePred (ValidScorePair n) :=
  fun p ↦ inferInstanceAs (Decidable
    ((p.1.1 < n ∧ p.2.1 < n) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n) ∨ (p.1.1 = n ∧ p.2.1 = n - 1)))

/-- Finite type of transient score pairs `(i, j)` in a win-by-two game to `n` points. -/
def GameScore (n : ℕ) : Type := { p : Fin (n + 1) × Fin (n + 1) // ValidScorePair n p }

/-- `DecidableEq` instance for `GameScore n`. -/
instance instDecidableEqGameScore (n : ℕ) : DecidableEq (GameScore n) := Subtype.instDecidableEq
/-- `Fintype` instance for `GameScore n`. -/
instance instFintypeGameScore (n : ℕ) : Fintype (GameScore n) :=
  Subtype.fintype (ValidScorePair n)

/-- Construct a `GameScore n` from natural numbers `i, j < n`. -/
def GameScore.box {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) : GameScore n :=
  ⟨(⟨i, Nat.lt_succ_of_lt hi⟩, ⟨j, Nat.lt_succ_of_lt hj⟩), Or.inl ⟨hi, hj⟩⟩
/-- The initial `(0, 0)` score in a game to `n ≥ 1`. -/
def GameScore.zero {n : ℕ} (hn : 1 ≤ n) : GameScore n := GameScore.box 0 0 hn hn
/-- Advantage Team B score `(n - 1, n)`. -/
def GameScore.advB (n : ℕ) : GameScore n :=
  ⟨(⟨n - 1, by omega⟩, ⟨n, Nat.lt_succ_self n⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
/-- Advantage Team A score `(n, n - 1)`. -/
def GameScore.advA (n : ℕ) : GameScore n :=
  ⟨(⟨n, Nat.lt_succ_self n⟩, ⟨n - 1, by omega⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Team A's point count `i` at score `s`. -/
@[simp, grind =] def GameScore.ptsA {n : ℕ} (s : GameScore n) : ℕ := s.1.1.1
/-- Team B's point count `j` at score `s`. -/
@[simp, grind =] def GameScore.ptsB {n : ℕ} (s : GameScore n) : ℕ := s.1.2.1

/-- Team-swap involution `(i, j) ↦ (j, i)` on `GameScore n`. -/
def GameScore.swap (n : ℕ) : GameScore n ≃ GameScore n :=
  ⟨fun s ↦ ⟨(s.1.2, s.1.1), by rcases s.2 with h | h | h <;> simp [ValidScorePair, h]⟩,
    fun s ↦ ⟨(s.1.2, s.1.1), by rcases s.2 with h | h | h <;> simp [ValidScorePair, h]⟩,
    fun _ ↦ by apply Subtype.ext; ext <;> rfl, fun _ ↦ by apply Subtype.ext; ext <;> rfl⟩

/-- Valid parameter domain `[0, 1]^2 \ {(0, 0)}` for serving win probabilities `(pA, pB)`. -/
def validParamDomain (pA pB : ℝ) : Prop :=
  0 ≤ pA ∧ pA ≤ 1 ∧ 0 ≤ pB ∧ pB ≤ 1 ∧ 0 < pA + pB

/-- Rationality on `validParamDomain` via `MvPolynomial (Fin 2) ℝ`. -/
def IsRationalOnValidDomain (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ num den : MvPolynomial (Fin 2) ℝ,
    ∀ pA pB : ℝ, validParamDomain pA pB →
      MvPolynomial.eval ![pA, pB] den ≠ 0 ∧
        f pA pB = MvPolynomial.eval ![pA, pB] num / MvPolynomial.eval ![pA, pB] den

/-- Symmetric rationality on `validParamDomain`. -/
def IsSymmetricRationalOn (f : ℝ → ℝ → ℝ) : Prop :=
  IsRationalOnValidDomain f ∧ ∀ pA pB : ℝ, validParamDomain pA pB → f pA pB = f pB pA

/-- Transient-to-transient block matrix `Q` for a binary-branch rally chain. -/
def twoBranchQ {τ R : Type*} [DecidableEq τ] [CommRing R]
    (serveProb : τ → R) (stepWin stepLose : τ → τ ⊕ Outcome) : Matrix τ τ R :=
  Matrix.of fun x y ↦ if Sum.inl y = stepWin x then serveProb x
    else if Sum.inl y = stepLose x then 1 - serveProb x else 0

/-- Transient-to-absorbing block matrix `S` for a binary-branch rally chain. -/
def twoBranchS {τ R : Type*} [DecidableEq τ] [CommRing R]
    (serveProb : τ → R) (stepWin stepLose : τ → τ ⊕ Outcome) : Matrix τ Outcome R :=
  Matrix.of fun x a ↦ if Sum.inr a = stepWin x then serveProb x
    else if Sum.inr a = stepLose x then 1 - serveProb x else 0

end

public section

/-- Cardinality of `Outcome`. -/
@[simp, grind =] theorem card_outcome : Fintype.card Outcome = 2 :=
  Fintype.card_congr outcomeEquivBool
/-- Evaluation of `Outcome.swap` on `.teamA`. -/
@[simp, grind =] theorem outcome_swap_teamA : Outcome.swap .teamA = .teamB := rfl
/-- Evaluation of `Outcome.swap` on `.teamB`. -/
@[simp, grind =] theorem outcome_swap_teamB : Outcome.swap .teamB = .teamA := rfl
/-- Involution property of `Outcome.swap`. -/
@[simp, grind =] theorem outcome_swap_swap (a : Outcome) :
    Outcome.swap (Outcome.swap a) = a := by cases a <;> rfl
/-- Cardinality of `DoublesServer`. -/
@[simp, grind =] theorem card_doublesServer : Fintype.card DoublesServer = 4 :=
  Fintype.card_congr doublesServerEquivFin4
/-- Evaluation of `DoublesServer.swap` on `.a1`. -/
@[simp, grind =] theorem doublesServer_swap_a1 : DoublesServer.swap .a1 = .b1 := rfl
/-- Evaluation of `DoublesServer.swap` on `.a2`. -/
@[simp, grind =] theorem doublesServer_swap_a2 : DoublesServer.swap .a2 = .b2 := rfl
/-- Evaluation of `DoublesServer.swap` on `.b1`. -/
@[simp, grind =] theorem doublesServer_swap_b1 : DoublesServer.swap .b1 = .a1 := rfl
/-- Evaluation of `DoublesServer.swap` on `.b2`. -/
@[simp, grind =] theorem doublesServer_swap_b2 : DoublesServer.swap .b2 = .a2 := rfl
/-- Cardinality of `TeamServer`. -/
@[simp, grind =] theorem card_teamServer : Fintype.card TeamServer = 2 :=
  Fintype.card_congr teamServerEquivBool
/-- Evaluation of `TeamServer.swap` on `.a`. -/
@[simp, grind =] theorem teamServer_swap_a : TeamServer.swap .a = .b := rfl
/-- Evaluation of `TeamServer.swap` on `.b`. -/
@[simp, grind =] theorem teamServer_swap_b : TeamServer.swap .b = .a := rfl

/-- Extensionality for `GameScore n`. -/
@[ext] theorem GameScore.ext {n : ℕ} {s t : GameScore n} (hA : s.ptsA = t.ptsA)
    (hB : s.ptsB = t.ptsB) : s = t := by apply Subtype.ext; ext <;> simp_all
/-- Coordinate characterization of `GameScore n`. -/
theorem GameScore.spec {n : ℕ} (s : GameScore n) : (s.ptsA < n ∧ s.ptsB < n) ∨
    (s.ptsA = n - 1 ∧ s.ptsB = n) ∨ (s.ptsA = n ∧ s.ptsB = n - 1) := s.2
/-- Evaluation of `ptsA` after `GameScore.swap`. -/
@[simp, grind =]
theorem GameScore.swap_ptsA {n : ℕ} (s : GameScore n) : (GameScore.swap n s).ptsA = s.ptsB := rfl
/-- Evaluation of `ptsB` after `GameScore.swap`. -/
@[simp, grind =]
theorem GameScore.swap_ptsB {n : ℕ} (s : GameScore n) : (GameScore.swap n s).ptsB = s.ptsA := rfl
/-- `GameScore.swap` fixes `GameScore.zero`. -/
@[simp, grind =] theorem GameScore.swap_zero {n : ℕ} (hn : 1 ≤ n) :
    GameScore.swap n (GameScore.zero hn) = GameScore.zero hn := by apply GameScore.ext <;> rfl

/-- Definitional equality for `GameScore.box`. -/
theorem GameScore.box_def {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) :
    GameScore.box i j hi hj =
      ⟨(⟨i, Nat.lt_succ_of_lt hi⟩, ⟨j, Nat.lt_succ_of_lt hj⟩), Or.inl ⟨hi, hj⟩⟩ := rfl
/-- Definitional equality for `GameScore.zero`. -/
theorem GameScore.zero_def {n : ℕ} (hn : 1 ≤ n) :
    GameScore.zero hn = GameScore.box 0 0 hn hn := rfl
/-- Definitional equality for `GameScore.advB`. -/
theorem GameScore.advB_def (n : ℕ) :
    GameScore.advB n =
      ⟨(⟨n - 1, by omega⟩, ⟨n, Nat.lt_succ_self n⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ := rfl
/-- Definitional equality for `GameScore.advA`. -/
theorem GameScore.advA_def (n : ℕ) :
    GameScore.advA n =
      ⟨(⟨n, Nat.lt_succ_self n⟩, ⟨n - 1, by omega⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ := rfl

@[simp, grind =] theorem GameScore.ptsA_box {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (GameScore.box i j hi hj).ptsA = i := rfl
@[simp, grind =] theorem GameScore.ptsB_box {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (GameScore.box i j hi hj).ptsB = j := rfl
@[simp, grind =] theorem GameScore.ptsA_zero {n : ℕ} (hn : 1 ≤ n) :
    (GameScore.zero hn).ptsA = 0 := rfl
@[simp, grind =] theorem GameScore.ptsB_zero {n : ℕ} (hn : 1 ≤ n) :
    (GameScore.zero hn).ptsB = 0 := rfl
@[simp, grind =] theorem GameScore.ptsA_advB (n : ℕ) :
    (GameScore.advB n).ptsA = n - 1 := rfl
@[simp, grind =] theorem GameScore.ptsB_advB (n : ℕ) :
    (GameScore.advB n).ptsB = n := rfl
@[simp, grind =] theorem GameScore.ptsA_advA (n : ℕ) :
    (GameScore.advA n).ptsA = n := rfl
@[simp, grind =] theorem GameScore.ptsB_advA (n : ℕ) :
    (GameScore.advA n).ptsB = n - 1 := rfl

/-- `GameScore.swap` maps `advB` to `advA`. -/
@[simp, grind =] theorem GameScore.swap_advB (n : ℕ) :
    GameScore.swap n (GameScore.advB n) = GameScore.advA n := by
  apply GameScore.ext <;> rfl
/-- `GameScore.swap` maps `advA` to `advB`. -/
@[simp, grind =] theorem GameScore.swap_advA (n : ℕ) :
    GameScore.swap n (GameScore.advA n) = GameScore.advB n := by
  apply GameScore.ext <;> rfl

/-- Definitional equality for `validParamDomain`. -/
theorem validParamDomain_def (pA pB : ℝ) :
    validParamDomain pA pB ↔ 0 ≤ pA ∧ pA ≤ 1 ∧ 0 ≤ pB ∧ pB ≤ 1 ∧ 0 < pA + pB := Iff.rfl

/-- Swapping `(pA, pB)` preserves `validParamDomain`. -/
theorem validParamDomain.swap {pA pB : ℝ} (h : validParamDomain pA pB) :
    validParamDomain pB pA := ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, by linarith [h.2.2.2.2]⟩
/-- Equal-skill points `(x, x)` with `0 < x ≤ 1` lie in `validParamDomain`. -/
theorem validParamDomain_diag {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    validParamDomain x x := ⟨hx0.le, hx1, hx0.le, hx1, by linarith⟩

/-- First coordinate polynomial `pA := X 0` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def polyPA : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
/-- Second coordinate polynomial `pB := X 1` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def polyPB : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
/-- Evaluation of `polyPA` at `![pA, pB]`. -/
@[simp, grind =]
theorem eval_polyPA (pA pB : ℝ) : MvPolynomial.eval ![pA, pB] polyPA = pA := by simp [polyPA]
/-- Evaluation of `polyPB` at `![pA, pB]`. -/
@[simp, grind =]
theorem eval_polyPB (pA pB : ℝ) : MvPolynomial.eval ![pA, pB] polyPB = pB := by simp [polyPB]

/-- Entrywise evaluation of `twoBranchQ`. -/
@[simp, grind =] theorem twoBranchQ_apply {τ R : Type*} [DecidableEq τ] [CommRing R]
    (serveProb : τ → R) (stepWin stepLose : τ → τ ⊕ Outcome) (x y : τ) :
    twoBranchQ serveProb stepWin stepLose x y = if Sum.inl y = stepWin x then serveProb x
      else if Sum.inl y = stepLose x then 1 - serveProb x else 0 := rfl
/-- Entrywise evaluation of `twoBranchS`. -/
@[simp, grind =] theorem twoBranchS_apply {τ R : Type*} [DecidableEq τ] [CommRing R]
    (serveProb : τ → R) (stepWin stepLose : τ → τ ⊕ Outcome) (x : τ) (a : Outcome) :
    twoBranchS serveProb stepWin stepLose x a = if Sum.inr a = stepWin x then serveProb x
      else if Sum.inr a = stepLose x then 1 - serveProb x else 0 := rfl

/-- Fair coin-toss probability distribution `(1/2, 1/2)` between two starting transient states. -/
noncomputable def coinTossInit {τ : Type*} [DecidableEq τ] (iA iB : τ) : τ → ℝ :=
  fun x ↦ (if x = iA then 1 / 2 else 0) + (if x = iB then 1 / 2 else 0)
/-- Pointwise evaluation of `coinTossInit`. -/
@[simp, grind =] theorem coinTossInit_apply {τ : Type*} [DecidableEq τ] (iA iB x : τ) :
    coinTossInit iA iB x = (if x = iA then (1 / 2 : ℝ) else 0) +
      (if x = iB then (1 / 2 : ℝ) else 0) := by simp [coinTossInit]

end

end Papers.arxiv_2303_02942

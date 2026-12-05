module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Protocol
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2302_11476.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Three-Party Shared-Blackboard Communication Protocols

This module defines the three-party deterministic and public-coin randomized shared-blackboard
communication models for `arXiv:2302.11476` (`math.tex:42-100`):

- `BlackboardProtocol`: three-party deterministic shared-blackboard communication trees with
  unanimous local acceptance at leaves, their worst-case bit complexity (`depth`), transcript count
  (`leafCount`), leaf acceptance cubes (`leafAcceptSet`), and combinators (`sendBitsA`,
  `sendBitsB`, `seqAnd`, `comap`).
- `commComplexity` and `asympCommComplexity`: deterministic and asymptotic communication complexity
  of a promise problem, with existence of the asymptotic limit via Fekete's lemma
  (`tendsto_asympCommComplexity`, `asympCommComplexity_le_div`).
- `ofCslibNOFProtocol`: exact depth- and semantics-preserving bridge from
  `Cslib.Communication.NOF.Protocol` into `BlackboardProtocol`.
- `PublicCoinBlackboard`: public-coin randomized protocols over `PMF`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter Topology

/-! ### Three-Party Shared-Blackboard Communication Protocols -/

/-- A three-party deterministic shared-blackboard communication protocol (`math.tex:42`): at each
internal node one of the three players appends a bit computed from their private input and the
transcript so far; at a leaf each player locally decides whether to accept, and the instance is
accepted iff all three players accept. -/
inductive BlackboardProtocol (A B C : Type*) : Type _ where
  /-- Leaf node: each player locally decides whether to accept based on their private input. -/
  | leaf (accA : A → Bool) (accB : B → Bool) (accC : C → Bool)
  /-- Player 1 writes a bit computed from their input `a : A`. -/
  | speakA (send : A → Bool) (ifFalse ifTrue : BlackboardProtocol A B C)
  /-- Player 2 writes a bit computed from their input `b : B`. -/
  | speakB (send : B → Bool) (ifFalse ifTrue : BlackboardProtocol A B C)
  /-- Player 3 writes a bit computed from their input `c : C`. -/
  | speakC (send : C → Bool) (ifFalse ifTrue : BlackboardProtocol A B C)

namespace BlackboardProtocol

variable {A B C A₁ B₁ C₁ A₂ B₂ C₂ : Type*}

/-- Worst-case communication cost (tree depth, in bits written to the blackboard). -/
@[expose] def depth : BlackboardProtocol A B C → ℕ
  | leaf _ _ _ => 0
  | speakA _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | speakB _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | speakC _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of leaves (distinct transcripts) in the protocol tree. -/
@[expose] def leafCount : BlackboardProtocol A B C → ℕ
  | leaf _ _ _ => 1
  | speakA _ p₀ p₁ => p₀.leafCount + p₁.leafCount
  | speakB _ p₀ p₁ => p₀.leafCount + p₁.leafCount
  | speakC _ p₀ p₁ => p₀.leafCount + p₁.leafCount

theorem leafCount_pos : (p : BlackboardProtocol A B C) → 0 < p.leafCount
  | leaf _ _ _ => Nat.one_pos
  | speakA _ p₀ _ => Nat.add_pos_left (leafCount_pos p₀) _
  | speakB _ p₀ _ => Nat.add_pos_left (leafCount_pos p₀) _
  | speakC _ p₀ _ => Nat.add_pos_left (leafCount_pos p₀) _

theorem leafCount_le_two_pow_depth : (p : BlackboardProtocol A B C) → p.leafCount ≤ 2 ^ p.depth
  | leaf _ _ _ => le_rfl
  | speakA _ p₀ p₁ => by
      have h₀ : p₀.leafCount ≤ 2 ^ max p₀.depth p₁.depth :=
        (leafCount_le_two_pow_depth p₀).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_left p₀.depth p₁.depth))
      have h₁ : p₁.leafCount ≤ 2 ^ max p₀.depth p₁.depth :=
        (leafCount_le_two_pow_depth p₁).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_right p₀.depth p₁.depth))
      simp only [leafCount, depth, Nat.pow_succ]; omega
  | speakB _ p₀ p₁ => by
      have h₀ : p₀.leafCount ≤ 2 ^ max p₀.depth p₁.depth :=
        (leafCount_le_two_pow_depth p₀).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_left p₀.depth p₁.depth))
      have h₁ : p₁.leafCount ≤ 2 ^ max p₀.depth p₁.depth :=
        (leafCount_le_two_pow_depth p₁).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_right p₀.depth p₁.depth))
      simp only [leafCount, depth, Nat.pow_succ]; omega
  | speakC _ p₀ p₁ => by
      have h₀ : p₀.leafCount ≤ 2 ^ max p₀.depth p₁.depth :=
        (leafCount_le_two_pow_depth p₀).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_left p₀.depth p₁.depth))
      have h₁ : p₁.leafCount ≤ 2 ^ max p₀.depth p₁.depth :=
        (leafCount_le_two_pow_depth p₁).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_right p₀.depth p₁.depth))
      simp only [leafCount, depth, Nat.pow_succ]; omega

/-- The leaf (transcript index) reached on input `(a, b, c)`. -/
def leafIdx : (p : BlackboardProtocol A B C) → A × B × C → Fin p.leafCount
  | leaf _ _ _, _ => ⟨0, Nat.one_pos⟩
  | speakA s p₀ p₁, t =>
      cond (s t.1) (Fin.natAdd p₀.leafCount (p₁.leafIdx t))
        (Fin.castAdd p₁.leafCount (p₀.leafIdx t))
  | speakB s p₀ p₁, t =>
      cond (s t.2.1) (Fin.natAdd p₀.leafCount (p₁.leafIdx t))
        (Fin.castAdd p₁.leafCount (p₀.leafIdx t))
  | speakC s p₀ p₁, t =>
      cond (s t.2.2) (Fin.natAdd p₀.leafCount (p₁.leafIdx t))
        (Fin.castAdd p₁.leafCount (p₀.leafIdx t))

/-- Whether the protocol accepts input `(a, b, c)` (all three players accept at the reached
leaf). -/
@[expose] def accepts : BlackboardProtocol A B C → A × B × C → Bool
  | leaf accA accB accC, t => accA t.1 && accB t.2.1 && accC t.2.2
  | speakA s p₀ p₁, t => cond (s t.1) (p₁.accepts t) (p₀.accepts t)
  | speakB s p₀ p₁, t => cond (s t.2.1) (p₁.accepts t) (p₀.accepts t)
  | speakC s p₀ p₁, t => cond (s t.2.2) (p₁.accepts t) (p₀.accepts t)

/-- Leaf acceptance equals the conjunction of the three players' local decisions. -/
@[simp] theorem accepts_leaf (accA : A → Bool) (accB : B → Bool) (accC : C → Bool)
    (t : A × B × C) :
    (leaf accA accB accC).accepts t = (accA t.1 && accB t.2.1 && accC t.2.2) := rfl

/-- Acceptance when Player 1 speaks branches on `send t.1`. -/
@[simp] theorem accepts_speakA (send : A → Bool) (p₀ p₁ : BlackboardProtocol A B C)
    (t : A × B × C) :
    (speakA send p₀ p₁).accepts t = cond (send t.1) (p₁.accepts t) (p₀.accepts t) := rfl

/-- Acceptance when Player 2 speaks branches on `send t.2.1`. -/
@[simp] theorem accepts_speakB (send : B → Bool) (p₀ p₁ : BlackboardProtocol A B C)
    (t : A × B × C) :
    (speakB send p₀ p₁).accepts t = cond (send t.2.1) (p₁.accepts t) (p₀.accepts t) := rfl

/-- Acceptance when Player 3 speaks branches on `send t.2.2`. -/
@[simp] theorem accepts_speakC (send : C → Bool) (p₀ p₁ : BlackboardProtocol A B C)
    (t : A × B × C) :
    (speakC send p₀ p₁).accepts t = cond (send t.2.2) (p₁.accepts t) (p₀.accepts t) := rfl

/-- The set of inputs accepted at a given leaf `l` is a combinatorial cube `A_l × B_l × C_l`
(`math.tex:481`). -/
def leafAcceptSet : (p : BlackboardProtocol A B C) → Fin p.leafCount →
    Set A × Set B × Set C
  | leaf accA accB accC, _ => ({a | accA a = true}, {b | accB b = true}, {c | accC c = true})
  | speakA s p₀ p₁, l =>
      if h : l.val < p₀.leafCount then
        let cube := p₀.leafAcceptSet ⟨l.val, h⟩
        ({a | s a = false ∧ a ∈ cube.1}, cube.2.1, cube.2.2)
      else
        let cube := p₁.leafAcceptSet ⟨l.val - p₀.leafCount, by
          have hl := l.isLt; simp only [leafCount] at hl; omega⟩
        ({a | s a = true ∧ a ∈ cube.1}, cube.2.1, cube.2.2)
  | speakB s p₀ p₁, l =>
      if h : l.val < p₀.leafCount then
        let cube := p₀.leafAcceptSet ⟨l.val, h⟩
        (cube.1, {b | s b = false ∧ b ∈ cube.2.1}, cube.2.2)
      else
        let cube := p₁.leafAcceptSet ⟨l.val - p₀.leafCount, by
          have hl := l.isLt; simp only [leafCount] at hl; omega⟩
        (cube.1, {b | s b = true ∧ b ∈ cube.2.1}, cube.2.2)
  | speakC s p₀ p₁, l =>
      if h : l.val < p₀.leafCount then
        let cube := p₀.leafAcceptSet ⟨l.val, h⟩
        (cube.1, cube.2.1, {c | s c = false ∧ c ∈ cube.2.2})
      else
        let cube := p₁.leafAcceptSet ⟨l.val - p₀.leafCount, by
          have hl := l.isLt; simp only [leafCount] at hl; omega⟩
        (cube.1, cube.2.1, {c | s c = true ∧ c ∈ cube.2.2})

private theorem castAdd_ne_natAdd {m n : ℕ} (a : Fin m) (b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd m b := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- An input `(a, b, c)` lies in `leafAcceptSet p l` iff it reaches leaf `l` and is accepted. -/
theorem mem_leafAcceptSet_iff (p : BlackboardProtocol A B C) (l : Fin p.leafCount)
    (t : A × B × C) :
    (t.1 ∈ (p.leafAcceptSet l).1 ∧ t.2.1 ∈ (p.leafAcceptSet l).2.1 ∧
      t.2.2 ∈ (p.leafAcceptSet l).2.2) ↔
      p.leafIdx t = l ∧ p.accepts t = true := by
  induction p with
  | leaf accA accB accC =>
    have hl : l = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp l.isLt)
    subst hl
    simp [leafAcceptSet, leafIdx, accepts, and_assoc]
  | speakA s p₀ p₁ ih₀ ih₁ =>
    dsimp only [leafCount] at l
    refine Fin.addCases (fun l₀ => ?_) (fun l₁ => ?_) l
    · simp only [leafAcceptSet, Fin.val_castAdd, l₀.isLt, dite_true, Fin.eta, Set.mem_ofPred_eq,
        leafIdx, accepts]
      cases hs : s t.1
      · simp only [true_and, ih₀ l₀]
        dsimp only [cond]
        exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg (Fin.castAdd p₁.leafCount) h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Fin.castAdd_injective _ _ h1, h2⟩⟩
      · simp only [Bool.true_eq_false, false_and, false_iff, not_and]
        dsimp only [cond]
        intro hEq
        exact absurd hEq.symm (castAdd_ne_natAdd _ _)
    · have hnot : ¬ (Fin.natAdd p₀.leafCount l₁).val < p₀.leafCount := by
        simp only [Fin.val_natAdd]; omega
      have hsub : (⟨(Fin.natAdd p₀.leafCount l₁).val - p₀.leafCount, by
          simp only [Fin.val_natAdd]; omega⟩ : Fin p₁.leafCount) = l₁ := by
        apply Fin.ext; simp
      simp only [leafAcceptSet, hnot, dite_false, hsub, Set.mem_ofPred_eq, leafIdx, accepts]
      cases hs : s t.1
      · simp only [Bool.false_eq_true, false_and, false_iff, not_and]
        dsimp only [cond]
        intro hEq
        exact absurd hEq (castAdd_ne_natAdd _ _)
      · simp only [true_and, ih₁ l₁]
        dsimp only [cond]
        exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg (Fin.natAdd p₀.leafCount) h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Fin.natAdd_injective _ _ h1, h2⟩⟩
  | speakB s p₀ p₁ ih₀ ih₁ =>
    dsimp only [leafCount] at l
    refine Fin.addCases (fun l₀ => ?_) (fun l₁ => ?_) l
    · simp only [leafAcceptSet, Fin.val_castAdd, l₀.isLt, dite_true, Fin.eta, Set.mem_ofPred_eq,
        leafIdx, accepts]
      cases hs : s t.2.1
      · simp only [true_and, ih₀ l₀]
        dsimp only [cond]
        exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg (Fin.castAdd p₁.leafCount) h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Fin.castAdd_injective _ _ h1, h2⟩⟩
      · simp only [Bool.true_eq_false, false_and, and_false, false_iff, not_and]
        dsimp only [cond]
        intro hEq
        exact absurd hEq.symm (castAdd_ne_natAdd _ _)
    · have hnot : ¬ (Fin.natAdd p₀.leafCount l₁).val < p₀.leafCount := by
        simp only [Fin.val_natAdd]; omega
      have hsub : (⟨(Fin.natAdd p₀.leafCount l₁).val - p₀.leafCount, by
          simp only [Fin.val_natAdd]; omega⟩ : Fin p₁.leafCount) = l₁ := by
        apply Fin.ext; simp
      simp only [leafAcceptSet, hnot, dite_false, hsub, Set.mem_ofPred_eq, leafIdx, accepts]
      cases hs : s t.2.1
      · simp only [Bool.false_eq_true, false_and, and_false, false_iff, not_and]
        dsimp only [cond]
        intro hEq
        exact absurd hEq (castAdd_ne_natAdd _ _)
      · simp only [true_and, ih₁ l₁]
        dsimp only [cond]
        exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg (Fin.natAdd p₀.leafCount) h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Fin.natAdd_injective _ _ h1, h2⟩⟩
  | speakC s p₀ p₁ ih₀ ih₁ =>
    dsimp only [leafCount] at l
    refine Fin.addCases (fun l₀ => ?_) (fun l₁ => ?_) l
    · simp only [leafAcceptSet, Fin.val_castAdd, l₀.isLt, dite_true, Fin.eta, Set.mem_ofPred_eq,
        leafIdx, accepts]
      cases hs : s t.2.2
      · simp only [true_and, ih₀ l₀]
        dsimp only [cond]
        exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg (Fin.castAdd p₁.leafCount) h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Fin.castAdd_injective _ _ h1, h2⟩⟩
      · simp only [Bool.true_eq_false, false_and, and_false, false_iff, not_and]
        dsimp only [cond]
        intro hEq
        exact absurd hEq.symm (castAdd_ne_natAdd _ _)
    · have hnot : ¬ (Fin.natAdd p₀.leafCount l₁).val < p₀.leafCount := by
        simp only [Fin.val_natAdd]; omega
      have hsub : (⟨(Fin.natAdd p₀.leafCount l₁).val - p₀.leafCount, by
          simp only [Fin.val_natAdd]; omega⟩ : Fin p₁.leafCount) = l₁ := by
        apply Fin.ext; simp
      simp only [leafAcceptSet, hnot, dite_false, hsub, Set.mem_ofPred_eq, leafIdx, accepts]
      cases hs : s t.2.2
      · simp only [Bool.false_eq_true, false_and, and_false, false_iff, not_and]
        dsimp only [cond]
        intro hEq
        exact absurd hEq (castAdd_ne_natAdd _ _)
      · simp only [true_and, ih₁ l₁]
        dsimp only [cond]
        exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg (Fin.natAdd p₀.leafCount) h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Fin.natAdd_injective _ _ h1, h2⟩⟩

/-- A deterministic protocol *solves* a promise problem `(I, P)` if it accepts every input in `I`
and rejects every input in `P \ I` (`math.tex:42`). -/
@[expose] def Solves (p : BlackboardProtocol A B C) (T : PromiseProblem A B C) : Prop :=
  ∀ t ∈ T.promise, p.accepts t = true ↔ t ∈ T.accept

/-- Player 1 writes `n` bits computed from `msg a`, then continues with `cont`. -/
def sendBitsA : (n : ℕ) → (A → Fin n → Bool) → ((Fin n → Bool) → BlackboardProtocol A B C) →
    BlackboardProtocol A B C
  | 0, _, cont => cont Fin.elim0
  | n + 1, msg, cont =>
      speakA (fun a => msg a 0)
        (sendBitsA n (fun a => Fin.tail (msg a)) fun m => cont (Fin.cons false m))
        (sendBitsA n (fun a => Fin.tail (msg a)) fun m => cont (Fin.cons true m))

theorem accepts_sendBitsA (n : ℕ) (msg : A → Fin n → Bool)
    (cont : (Fin n → Bool) → BlackboardProtocol A B C) (t : A × B × C) :
    (sendBitsA n msg cont).accepts t = (cont (msg t.1)).accepts t := by
  induction n with
  | zero => rw [sendBitsA, Subsingleton.elim (msg t.1) Fin.elim0]
  | succ n ih =>
    simp only [sendBitsA, accepts, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg t.1)]
    cases msg t.1 0 <;> rfl

theorem depth_sendBitsA_le {n d : ℕ} {msg : A → Fin n → Bool}
    {cont : (Fin n → Bool) → BlackboardProtocol A B C} (h : ∀ m, (cont m).depth ≤ d) :
    (sendBitsA n msg cont).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [sendBitsA] using h _
  | succ n ih =>
    have h₀ := ih (msg := fun a => Fin.tail (msg a))
      (cont := fun m => cont (Fin.cons false m)) fun _ => h _
    have h₁ := ih (msg := fun a => Fin.tail (msg a))
      (cont := fun m => cont (Fin.cons true m)) fun _ => h _
    simp only [sendBitsA, depth]; omega

/-- Player 2 writes `n` bits computed from `msg b`, then continues with `cont`. -/
def sendBitsB : (n : ℕ) → (B → Fin n → Bool) → ((Fin n → Bool) → BlackboardProtocol A B C) →
    BlackboardProtocol A B C
  | 0, _, cont => cont Fin.elim0
  | n + 1, msg, cont =>
      speakB (fun b => msg b 0)
        (sendBitsB n (fun b => Fin.tail (msg b)) fun m => cont (Fin.cons false m))
        (sendBitsB n (fun b => Fin.tail (msg b)) fun m => cont (Fin.cons true m))

theorem accepts_sendBitsB (n : ℕ) (msg : B → Fin n → Bool)
    (cont : (Fin n → Bool) → BlackboardProtocol A B C) (t : A × B × C) :
    (sendBitsB n msg cont).accepts t = (cont (msg t.2.1)).accepts t := by
  induction n with
  | zero => rw [sendBitsB, Subsingleton.elim (msg t.2.1) Fin.elim0]
  | succ n ih =>
    simp only [sendBitsB, accepts, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg t.2.1)]
    cases msg t.2.1 0 <;> rfl

theorem depth_sendBitsB_le {n d : ℕ} {msg : B → Fin n → Bool}
    {cont : (Fin n → Bool) → BlackboardProtocol A B C} (h : ∀ m, (cont m).depth ≤ d) :
    (sendBitsB n msg cont).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [sendBitsB] using h _
  | succ n ih =>
    have h₀ := ih (msg := fun b => Fin.tail (msg b))
      (cont := fun m => cont (Fin.cons false m)) fun _ => h _
    have h₁ := ih (msg := fun b => Fin.tail (msg b))
      (cont := fun m => cont (Fin.cons true m)) fun _ => h _
    simp only [sendBitsB, depth]; omega

/-- Sequential conjunction of two protocols: run `p`, then run `q`, and each player accepts iff
they accepted in both protocols. -/
def seqAnd : BlackboardProtocol A B C → BlackboardProtocol A B C → BlackboardProtocol A B C
  | leaf a₁ b₁ c₁, q =>
      let rec mapLeaf : BlackboardProtocol A B C → BlackboardProtocol A B C
        | leaf a₂ b₂ c₂ =>
            leaf (fun a => a₁ a && a₂ a) (fun b => b₁ b && b₂ b) (fun c => c₁ c && c₂ c)
        | speakA s q₀ q₁ => speakA s (mapLeaf q₀) (mapLeaf q₁)
        | speakB s q₀ q₁ => speakB s (mapLeaf q₀) (mapLeaf q₁)
        | speakC s q₀ q₁ => speakC s (mapLeaf q₀) (mapLeaf q₁)
      mapLeaf q
  | speakA s p₀ p₁, q => speakA s (seqAnd p₀ q) (seqAnd p₁ q)
  | speakB s p₀ p₁, q => speakB s (seqAnd p₀ q) (seqAnd p₁ q)
  | speakC s p₀ p₁, q => speakC s (seqAnd p₀ q) (seqAnd p₁ q)

private theorem accepts_seqAnd_leaf (a₁ : A → Bool) (b₁ : B → Bool) (c₁ : C → Bool)
    (q : BlackboardProtocol A B C) (t : A × B × C) :
    (seqAnd (leaf a₁ b₁ c₁) q).accepts t =
      ((a₁ t.1 && b₁ t.2.1 && c₁ t.2.2) && q.accepts t) := by
  induction q with
  | leaf a₂ b₂ c₂ =>
    simp only [seqAnd, seqAnd.mapLeaf, accepts]
    cases a₁ t.1 <;> cases b₁ t.2.1 <;> cases c₁ t.2.2 <;>
      cases a₂ t.1 <;> cases b₂ t.2.1 <;> cases c₂ t.2.2 <;> rfl
  | speakA s q₀ q₁ ih₀ ih₁ =>
    simp only [seqAnd, seqAnd.mapLeaf, accepts] at ih₀ ih₁ ⊢
    cases s t.1 <;> simp [ih₀, ih₁]
  | speakB s q₀ q₁ ih₀ ih₁ =>
    simp only [seqAnd, seqAnd.mapLeaf, accepts] at ih₀ ih₁ ⊢
    cases s t.2.1 <;> simp [ih₀, ih₁]
  | speakC s q₀ q₁ ih₀ ih₁ =>
    simp only [seqAnd, seqAnd.mapLeaf, accepts] at ih₀ ih₁ ⊢
    cases s t.2.2 <;> simp [ih₀, ih₁]

theorem accepts_seqAnd (p q : BlackboardProtocol A B C) (t : A × B × C) :
    (p.seqAnd q).accepts t = (p.accepts t && q.accepts t) := by
  induction p with
  | leaf a₁ b₁ c₁ => exact accepts_seqAnd_leaf a₁ b₁ c₁ q t
  | speakA s p₀ p₁ ih₀ ih₁ =>
    simp only [seqAnd, accepts]
    cases s t.1 <;> simp [ih₀, ih₁]
  | speakB s p₀ p₁ ih₀ ih₁ =>
    simp only [seqAnd, accepts]
    cases s t.2.1 <;> simp [ih₀, ih₁]
  | speakC s p₀ p₁ ih₀ ih₁ =>
    simp only [seqAnd, accepts]
    cases s t.2.2 <;> simp [ih₀, ih₁]

private theorem depth_seqAnd_leaf (a₁ : A → Bool) (b₁ : B → Bool) (c₁ : C → Bool)
    (q : BlackboardProtocol A B C) : (seqAnd (leaf a₁ b₁ c₁) q).depth = q.depth := by
  induction q with
  | leaf _ _ _ => rfl
  | speakA _ _ _ ih₀ ih₁ => simp only [seqAnd, seqAnd.mapLeaf, depth] at ih₀ ih₁ ⊢; omega
  | speakB _ _ _ ih₀ ih₁ => simp only [seqAnd, seqAnd.mapLeaf, depth] at ih₀ ih₁ ⊢; omega
  | speakC _ _ _ ih₀ ih₁ => simp only [seqAnd, seqAnd.mapLeaf, depth] at ih₀ ih₁ ⊢; omega

theorem depth_seqAnd (p q : BlackboardProtocol A B C) :
    (p.seqAnd q).depth = p.depth + q.depth := by
  induction p with
  | leaf a₁ b₁ c₁ => simpa [depth] using depth_seqAnd_leaf a₁ b₁ c₁ q
  | speakA _ _ _ ih₀ ih₁ => simp only [seqAnd, depth, ih₀, ih₁]; omega
  | speakB _ _ _ ih₀ ih₁ => simp only [seqAnd, depth, ih₀, ih₁]; omega
  | speakC _ _ _ ih₀ ih₁ => simp only [seqAnd, depth, ih₀, ih₁]; omega

/-- Precompose a protocol along input maps `fA`, `fB`, `fC`. -/
def comap (fA : A₁ → A₂) (fB : B₁ → B₂) (fC : C₁ → C₂) :
    BlackboardProtocol A₂ B₂ C₂ → BlackboardProtocol A₁ B₁ C₁
  | leaf accA accB accC => leaf (accA ∘ fA) (accB ∘ fB) (accC ∘ fC)
  | speakA s p₀ p₁ => speakA (s ∘ fA) (p₀.comap fA fB fC) (p₁.comap fA fB fC)
  | speakB s p₀ p₁ => speakB (s ∘ fB) (p₀.comap fA fB fC) (p₁.comap fA fB fC)
  | speakC s p₀ p₁ => speakC (s ∘ fC) (p₀.comap fA fB fC) (p₁.comap fA fB fC)

@[simp] theorem accepts_comap (fA : A₁ → A₂) (fB : B₁ → B₂) (fC : C₁ → C₂)
    (p : BlackboardProtocol A₂ B₂ C₂) (t : A₁ × B₁ × C₁) :
    (p.comap fA fB fC).accepts t = p.accepts (fA t.1, fB t.2.1, fC t.2.2) := by
  induction p with
  | leaf _ _ _ => rfl
  | speakA s _ _ ih₀ ih₁ =>
    simp only [comap, accepts, Function.comp_apply]; cases s (fA t.1) <;> simp [ih₀, ih₁]
  | speakB s _ _ ih₀ ih₁ =>
    simp only [comap, accepts, Function.comp_apply]; cases s (fB t.2.1) <;> simp [ih₀, ih₁]
  | speakC s _ _ ih₀ ih₁ =>
    simp only [comap, accepts, Function.comp_apply]; cases s (fC t.2.2) <;> simp [ih₀, ih₁]

@[simp] theorem depth_comap (fA : A₁ → A₂) (fB : B₁ → B₂) (fC : C₁ → C₂)
    (p : BlackboardProtocol A₂ B₂ C₂) : (p.comap fA fB fC).depth = p.depth := by
  induction p <;> simp [comap, depth, *]

/-- Binary encoding of `Fin m` into `Fin (Nat.clog 2 m) → Bool`. -/
def encodeFin (m : ℕ) (x : Fin m) : Fin (Nat.clog 2 m) → Bool :=
  fun i => Nat.testBit x.val i.val

theorem encodeFin_injective (m : ℕ) : Function.Injective (encodeFin m) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < Nat.clog 2 m
  · exact congrFun h ⟨i, hi⟩
  · have hle : m ≤ 2 ^ i :=
      (Nat.le_pow_clog (by decide) m).trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hle),
      Nat.testBit_lt_two_pow (y.isLt.trans_le hle)]

/-- Every promise problem on finite alphabets has a deterministic protocol of depth at most
`⌈log₂ |A|⌉ + ⌈log₂ |B|⌉` (Players 1 and 2 send their inputs; Player 3 decides locally). -/
theorem exists_solves_trivial [Fintype A] [Fintype B] (T : PromiseProblem A B C) :
    ∃ p : BlackboardProtocol A B C,
      p.Solves T ∧ p.depth ≤ Nat.clog 2 (Fintype.card A) + Nat.clog 2 (Fintype.card B) := by
  classical
  let eA := Fintype.equivFin A
  let eB := Fintype.equivFin B
  let nA := Nat.clog 2 (Fintype.card A)
  let nB := Nat.clog 2 (Fintype.card B)
  let msgA : A → Fin nA → Bool := fun a => encodeFin _ (eA a)
  let msgB : B → Fin nB → Bool := fun b => encodeFin _ (eB b)
  let p : BlackboardProtocol A B C :=
    sendBitsA nA msgA fun mA =>
      sendBitsB nB msgB fun mB =>
        leaf (fun _ => true) (fun _ => true)
          (fun c => decide (∃ a b, msgA a = mA ∧ msgB b = mB ∧ (a, b, c) ∈ T.accept))
  refine ⟨p, ?_, ?_⟩
  · intro ⟨a, b, c⟩ _
    simp only [p, accepts_sendBitsA, accepts_sendBitsB, accepts, Bool.true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨a', b', ha', hb', hmem⟩
      have ha : a' = a := eA.injective (encodeFin_injective _ ha')
      have hb : b' = b := eB.injective (encodeFin_injective _ hb')
      exact ha ▸ hb ▸ hmem
    · intro hmem
      exact ⟨a, b, rfl, rfl, hmem⟩
  · exact depth_sendBitsA_le (d := nB) fun _ =>
      (depth_sendBitsB_le (d := 0) fun _ => le_rfl).trans (by omega)

end BlackboardProtocol

section CommComplexity

variable {A B C A₁ B₁ C₁ A₂ B₂ C₂ : Type*}

/-- The deterministic communication complexity `CC(I, P)` of a promise problem (`math.tex:42`). -/
noncomputable def commComplexity (T : PromiseProblem A B C) : ℕ :=
  sInf {d : ℕ | ∃ p : BlackboardProtocol A B C, p.Solves T ∧ p.depth ≤ d}

theorem exists_protocol_depth_le_commComplexity [Finite A] [Finite B]
    (T : PromiseProblem A B C) :
    ∃ p : BlackboardProtocol A B C, p.Solves T ∧ p.depth ≤ commComplexity T := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨p, hp, hd⟩ := BlackboardProtocol.exists_solves_trivial T
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ p : BlackboardProtocol A B C, p.Solves T ∧ p.depth ≤ d}) ⟨_, p, hp, hd⟩

theorem commComplexity_le_of_solves {T : PromiseProblem A B C}
    {p : BlackboardProtocol A B C} (hp : p.Solves T) : commComplexity T ≤ p.depth :=
  Nat.sInf_le ⟨p, hp, le_rfl⟩

theorem commComplexity_le_iff [Finite A] [Finite B] {T : PromiseProblem A B C} {d : ℕ} :
    commComplexity T ≤ d ↔ ∃ p : BlackboardProtocol A B C, p.Solves T ∧ p.depth ≤ d := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := exists_protocol_depth_le_commComplexity T
    exact ⟨p, hp, hd.trans h⟩
  · rintro ⟨p, hp, hd⟩
    exact (commComplexity_le_of_solves hp).trans hd

/-- Reindexing preserves deterministic communication complexity. -/
theorem commComplexity_reindex [Finite A₁] [Finite B₁]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) (eC : C₁ ≃ C₂) (T : PromiseProblem A₁ B₁ C₁) :
    commComplexity (T.reindex eA eB eC) = commComplexity T := by
  have : Finite A₂ := Finite.of_equiv A₁ eA
  have : Finite B₂ := Finite.of_equiv B₁ eB
  apply le_antisymm
  · obtain ⟨p, hp, hd⟩ := exists_protocol_depth_le_commComplexity T
    refine (commComplexity_le_of_solves (p := p.comap eA.symm eB.symm eC.symm) ?_).trans
      (by simpa using hd)
    intro ⟨a, b, c⟩ hP
    rw [BlackboardProtocol.accepts_comap, PromiseProblem.mem_reindex_accept]
    exact hp _ ((PromiseProblem.mem_reindex_promise eA eB eC T a b c).mp hP)
  · obtain ⟨p, hp, hd⟩ := exists_protocol_depth_le_commComplexity (T.reindex eA eB eC)
    refine (commComplexity_le_of_solves (p := p.comap eA eB eC) ?_).trans
      (by simpa using hd)
    intro ⟨a, b, c⟩ hP
    rw [BlackboardProtocol.accepts_comap]
    have hP' : (eA a, eB b, eC c) ∈ (T.reindex eA eB eC).promise := by
      rw [PromiseProblem.mem_reindex_promise]; simpa using hP
    have := hp _ hP'
    rw [PromiseProblem.mem_reindex_accept] at this
    simpa using this

/-- Subadditivity of communication complexity under Kronecker products. -/
theorem commComplexity_kronecker_le [Finite A₁] [Finite B₁] [Finite A₂] [Finite B₂]
    (T₁ : PromiseProblem A₁ B₁ C₁) (T₂ : PromiseProblem A₂ B₂ C₂) :
    commComplexity (T₁.kronecker T₂) ≤ commComplexity T₁ + commComplexity T₂ := by
  obtain ⟨p₁, hp₁, hd₁⟩ := exists_protocol_depth_le_commComplexity T₁
  obtain ⟨p₂, hp₂, hd₂⟩ := exists_protocol_depth_le_commComplexity T₂
  let q := (p₁.comap Prod.fst Prod.fst Prod.fst).seqAnd (p₂.comap Prod.snd Prod.snd Prod.snd)
  refine (commComplexity_le_of_solves (p := q) ?_).trans ?_
  · rintro ⟨a, b, c⟩ hP
    rw [PromiseProblem.kronecker_promise, PromiseProblem.mem_kroneckerFinset] at hP
    rw [PromiseProblem.kronecker_accept, PromiseProblem.mem_kroneckerFinset]
    simp only [q, BlackboardProtocol.accepts_seqAnd, BlackboardProtocol.accepts_comap,
      Bool.and_eq_true, hp₁ _ hP.1, hp₂ _ hP.2]
  · simp only [q, BlackboardProtocol.depth_seqAnd, BlackboardProtocol.depth_comap]
    exact Nat.add_le_add hd₁ hd₂

private def finAddArrowEquiv (m n : ℕ) (X : Type*) :
    (Fin m → X) × (Fin n → X) ≃ (Fin (m + n) → X) where
  toFun p k := Fin.addCases p.1 p.2 k
  invFun f := (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))
  left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [Fin.addCases_left])
    (funext fun j => by simp [Fin.addCases_right])
  right_inv f := funext fun k =>
    Fin.addCases (fun i => by simp [Fin.addCases_left])
      (fun j => by simp [Fin.addCases_right]) k

/-- Subadditivity of `n ↦ CC(T^{\otimes n})` (`math.tex:58-61`). -/
theorem subadditive_commComplexity_kroneckerPow [Fintype A] [Fintype B] [Fintype C]
    (T : PromiseProblem A B C) :
    Subadditive (fun n : ℕ => (commComplexity (T.kroneckerPow n) : ℝ)) := by
  intro m n
  have hEq : T.kroneckerPow (m + n) =
      ((T.kroneckerPow m).kronecker (T.kroneckerPow n)).reindex
        (finAddArrowEquiv m n A) (finAddArrowEquiv m n B) (finAddArrowEquiv m n C) := by
    ext ⟨a, b, c⟩
    · simp only [PromiseProblem.kroneckerPow_accept, PromiseProblem.mem_kroneckerPowFinset,
        PromiseProblem.mem_reindex_accept, PromiseProblem.kronecker_accept,
        PromiseProblem.mem_kroneckerFinset, finAddArrowEquiv, Equiv.coe_fn_symm_mk]
      exact ⟨fun h => ⟨fun i => h _, fun j => h _⟩,
        fun ⟨h₁, h₂⟩ k => Fin.addCases h₁ h₂ k⟩
    · simp only [PromiseProblem.kroneckerPow_promise, PromiseProblem.mem_kroneckerPowFinset,
        PromiseProblem.mem_reindex_promise, PromiseProblem.kronecker_promise,
        PromiseProblem.mem_kroneckerFinset, finAddArrowEquiv, Equiv.coe_fn_symm_mk]
      exact ⟨fun h => ⟨fun i => h _, fun j => h _⟩,
        fun ⟨h₁, h₂⟩ k => Fin.addCases h₁ h₂ k⟩
  have hle : commComplexity (T.kroneckerPow (m + n)) ≤
      commComplexity (T.kroneckerPow m) + commComplexity (T.kroneckerPow n) := by
    rw [hEq, commComplexity_reindex]
    exact commComplexity_kronecker_le _ _
  dsimp only
  exact_mod_cast hle

/-- The asymptotic communication complexity `CC_(I, P) = lim_{n → ∞} CC((I, P)^{⊗ n}) / n`
(`math.tex:60`), defined via Fekete's subadditive limit. -/
noncomputable def asympCommComplexity [Fintype A] [Fintype B] [Fintype C]
    (T : PromiseProblem A B C) : ℝ :=
  (subadditive_commComplexity_kroneckerPow T).lim

theorem tendsto_asympCommComplexity [Fintype A] [Fintype B] [Fintype C]
    (T : PromiseProblem A B C) :
    Tendsto (fun n : ℕ => (commComplexity (T.kroneckerPow n) : ℝ) / n)
      atTop (𝓝 (asympCommComplexity T)) :=
  (subadditive_commComplexity_kroneckerPow T).tendsto_lim
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

theorem asympCommComplexity_le_div [Fintype A] [Fintype B] [Fintype C]
    (T : PromiseProblem A B C) {n : ℕ} (hn : n ≠ 0) :
    asympCommComplexity T ≤ (commComplexity (T.kroneckerPow n) : ℝ) / n :=
  (subadditive_commComplexity_kroneckerPow T).lim_le_div
    ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩ hn

/-! ### Bridge to `Cslib.Communication.NOF.Protocol` -/

/-- Convert a 3-player `Cslib.Communication.NOF.Protocol` (with public output) into a
`BlackboardProtocol` over `(α × α)³` of the same depth. -/
def ofCslibNOFProtocol {α : Type*} :
    Cslib.Communication.NOF.Protocol (fun _ : Fin 3 => α) Bool →
      BlackboardProtocol (α × α) (α × α) (α × α)
  | .output b => .leaf (fun _ => b) (fun _ => b) (fun _ => b)
  | .speak i send p₀ p₁ =>
      match i with
      | ⟨0, _⟩ =>
          .speakB (fun p => send fun j => if j.1.val = 1 then p.1 else p.2)
            (ofCslibNOFProtocol p₀) (ofCslibNOFProtocol p₁)
      | ⟨1, _⟩ =>
          .speakC (fun p => send fun j => if j.1.val = 0 then p.2 else p.1)
            (ofCslibNOFProtocol p₀) (ofCslibNOFProtocol p₁)
      | ⟨2, _⟩ =>
          .speakA (fun p => send fun j => if j.1.val = 0 then p.1 else p.2)
            (ofCslibNOFProtocol p₀) (ofCslibNOFProtocol p₁)

theorem depth_ofCslibNOFProtocol {α : Type*}
    (p : Cslib.Communication.NOF.Protocol (fun _ : Fin 3 => α) Bool) :
    (ofCslibNOFProtocol p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | speak i _ _ _ ih₀ ih₁ =>
    fin_cases i <;> simp [ofCslibNOFProtocol, BlackboardProtocol.depth, ih₀, ih₁]

theorem accepts_ofCslibNOFProtocol {α : Type*}
    (p : Cslib.Communication.NOF.Protocol (fun _ : Fin 3 => α) Bool) (x y z : α) :
    (ofCslibNOFProtocol p).accepts ((x, y), (y, z), (z, x)) = p.run ![x, y, z] := by
  induction p with
  | output b => cases b <;> rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    fin_cases i
    · simp only [ofCslibNOFProtocol, BlackboardProtocol.accepts,
        Cslib.Communication.NOF.Protocol.run_speak]
      have hv : (fun j : {j : Fin 3 // j ≠ ⟨0, by decide⟩} => if j.1.val = 1 then y else z) =
          Cslib.Communication.NOF.view ⟨0, by decide⟩ ![x, y, z] := by
        funext ⟨j, hj⟩; fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl
      rw [hv]; cases send (Cslib.Communication.NOF.view ⟨0, by decide⟩ ![x, y, z]) <;>
        simp [ih₀, ih₁]
    · simp only [ofCslibNOFProtocol, BlackboardProtocol.accepts,
        Cslib.Communication.NOF.Protocol.run_speak]
      have hv : (fun j : {j : Fin 3 // j ≠ ⟨1, by decide⟩} => if j.1.val = 0 then x else z) =
          Cslib.Communication.NOF.view ⟨1, by decide⟩ ![x, y, z] := by
        funext ⟨j, hj⟩; fin_cases j
        · rfl
        · exact absurd rfl hj
        · rfl
      rw [hv]; cases send (Cslib.Communication.NOF.view ⟨1, by decide⟩ ![x, y, z]) <;>
        simp [ih₀, ih₁]
    · simp only [ofCslibNOFProtocol, BlackboardProtocol.accepts,
        Cslib.Communication.NOF.Protocol.run_speak]
      have hv : (fun j : {j : Fin 3 // j ≠ ⟨2, by decide⟩} => if j.1.val = 0 then x else y) =
          Cslib.Communication.NOF.view ⟨2, by decide⟩ ![x, y, z] := by
        funext ⟨j, hj⟩; fin_cases j
        · rfl
        · rfl
        · exact absurd rfl hj
      rw [hv]; cases send (Cslib.Communication.NOF.view ⟨2, by decide⟩ ![x, y, z]) <;>
        simp [ih₀, ih₁]

end CommComplexity

/-! ### Public-Coin Randomized Protocols -/

/-- A three-party public-coin randomized blackboard protocol: a probability distribution over
deterministic blackboard protocols (`math.tex:95-100`). -/
abbrev PublicCoinBlackboard (A B C : Type*) := PMF (BlackboardProtocol A B C)

namespace PublicCoinBlackboard

variable {A B C : Type*}

/-- Worst-case communication depth of a public-coin protocol is bounded by `d`. -/
@[expose] def DepthLe (μ : PublicCoinBlackboard A B C) (d : ℕ) : Prop :=
  ∀ p ∈ μ.support, p.depth ≤ d

/-- Probability that a protocol drawn from `μ` disagrees with membership in `T.accept` on input
`t`. -/
@[expose] noncomputable def errorProb (μ : PublicCoinBlackboard A B C) (T : PromiseProblem A B C)
    (t : A × B × C) : ℝ := by
  classical
  exact (μ.toOuterMeasure {p | p.accepts t ≠ decide (t ∈ T.accept)}).toReal

/-- `μ` solves `T` with worst-case error at most `ε` on all promise inputs. -/
@[expose] def Solves (μ : PublicCoinBlackboard A B C) (ε : ℝ) (T : PromiseProblem A B C) : Prop :=
  ∀ t ∈ T.promise, μ.errorProb T t ≤ ε

/-- Error probability of a mapped uniform public-coin protocol is bounded by `|bad| / |H|`
whenever every erring seed lies in `bad`. -/
theorem errorProb_map_uniform_le {H : Type*} [Fintype H] [Nonempty H]
    (proto : H → BlackboardProtocol A B C) (T : PromiseProblem A B C) (t : A × B × C)
    (bad : Finset H) [Decidable (t ∈ T.accept)]
    (hsub : {r : H | (proto r).accepts t ≠ decide (t ∈ T.accept)} ⊆ (bad : Set H)) :
    errorProb (PMF.map proto (Cslib.Probability.PMF.uniformOfFintype H)) T t ≤
      (bad.card : ℝ) / Fintype.card H := by
  unfold errorProb
  rw [PMF.toOuterMeasure_map_apply]
  have heval : (Cslib.Probability.PMF.uniformOfFintype H).toOuterMeasure (bad : Set H) =
      (bad.card : ENNReal) * (Fintype.card H : ENNReal)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_finset]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
  have hne_top : ((bad.card : ENNReal) * (Fintype.card H : ENNReal)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Fintype.card_pos (α := H)).ne'))
  refine le_trans (ENNReal.toReal_mono (heval ▸ hne_top)
    ((Cslib.Probability.PMF.uniformOfFintype H).toOuterMeasure.mono fun r hr => ?_)) ?_
  · apply hsub
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
    by_cases hmem : t ∈ T.accept <;>
      simp only [hmem, decide_true, decide_false] at hr ⊢ <;> exact hr
  · change ((Cslib.Probability.PMF.uniformOfFintype H).toOuterMeasure (bad : Set H)).toReal ≤ _
    rw [heval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_mul_inv]

end PublicCoinBlackboard

end Papers.arxiv_2302_11476

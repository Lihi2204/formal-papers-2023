module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict
public import Papers.arxiv_2309_08719.Defs

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Cyclic-Queue Grammar Simulation of Finite-State Turing Machines (Completeness)

This module constructs the left-extended queue grammar `queueOfTM0` simulating an arbitrary
finite-state `Turing.TM0.Machine Γ Λ` on linearly encoded input tapes
`initHead :: (initPrefix ++ (w.map blockOf).flatten)`, and proves completeness
(`queueOfTM0_complete`). Soundness and Lemma 1 (`lemma:1`, `main.tex:318-327`) are completed in
`Papers.arxiv_2309_08719.QueueFromRE`.

## Main definitions

* `Papers.arxiv_2309_08719.QNT`, `QState`, `queueOfTM0`: left-extended queue grammar
  simulating a finite-state `Turing.TM0.Machine`.

## Main results

* `Papers.arxiv_2309_08719.queueOfTM0_complete`: every word on which `M` halts belongs to
  `(queueOfTM0 M initHead initPrefix blockOf).language`.
-/

public section

namespace Papers.arxiv_2309_08719

open Turing StateTransition Relation

/-! ### Cyclic-queue simulation of an arbitrary finite-state `TM0.Machine` -/

section QueueOfTM0

/-- Nonterminal alphabet of the cyclic-queue grammar simulating a `TM0.Machine Γ Λ`. -/
inductive QNT (T Γ Λ : Type) : Type
  /-- Initial single queue seed symbol. -/
  | initSym
  /-- Saved copy of an input terminal `t : T`. -/
  | saved (t : T)
  /-- Left tape boundary marker. -/
  | lb
  /-- Right tape boundary marker. -/
  | rb
  /-- Ordinary tape cell holding symbol `a : Γ`. -/
  | sym (a : Γ)
  /-- Turing machine head cell holding state `q : Λ` and scanned symbol `a : Γ`. -/
  | cell (q : Λ) (a : Γ)
  /-- Temporary marker left behind during a left-move sweep. -/
  | goLeft (q : Λ) (a : Γ)
  /-- Marker placed at the halting head position to trigger tape cleanup and output. -/
  | haltMark
deriving DecidableEq

/-- Control states of the cyclic-queue grammar simulating a `TM0.Machine Γ Λ`. -/
inductive QState (T Γ Λ : Type) : Type
  /-- Initial state seeding the empty-input tape and markers. -/
  | start
  /-- Guessing phase: rotates tape symbols and appends guessed inputs or begins simulation. -/
  | guess
  /-- Inserts `saved t` immediately before `lb` after appending `blockOf t` before `rb`. -/
  | insSaved (t : T)
  /-- Main deterministic simulation state. -/
  | sim
  /-- Completes a right move into state `q'`. -/
  | moveRight (q' : Λ)
  /-- Sweeps past `R`, `rb`, and `saved_w` to `lb` during a left move. -/
  | scanLeft
  /-- Immediately after `lb` during a left move (no buffered tape symbol yet). -/
  | holdEmpty
  /-- Buffering symbol `c : Γ` while scanning `L.reverse` toward `goLeft`. -/
  | holdSym (c : Γ)
  /-- After halting, erases remaining right-tape symbols and `rb`. -/
  | cleanR
  /-- After erasing `rb`, emits each `saved t` as `.terminal t` and erases `lb`. -/
  | emitSaved
  /-- After erasing `lb`, erases left-tape symbols and `haltMark` to enter `accept`. -/
  | cleanL
  /-- Unique final accepting state (no outgoing rules). -/
  | accept
deriving DecidableEq

variable {T Γ Λ : Type}

/-- Outgoing queue rules of `queueOfTM0` indexed by their source state `s`. -/
noncomputable def queueOfTM0RulesAt [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ) :
    QState T Γ Λ → Finset (QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) := by
  classical
  let nt : QNT T Γ Λ → Symbol T (QNT T Γ Λ) := Symbol.nonterminal
  exact fun s => match s with
  | .start =>
    { ⟨nt .initSym, .start,
        List.map nt ([QNT.cell default initHead] ++ initPrefix.map QNT.sym ++ [QNT.rb, QNT.lb]),
        .guess⟩ }
  | .guess =>
    { ⟨nt (.cell default initHead), .guess, [nt (.cell default initHead)], .guess⟩,
      ⟨nt .rb, .guess, [nt .rb], .sim⟩ } ∪
    (Finset.univ.image fun a : Γ => ⟨nt (.sym a), .guess, [nt (.sym a)], .guess⟩) ∪
    (Finset.univ.image fun t : T =>
      ⟨nt .rb, .guess, List.map nt ((blockOf t).map QNT.sym ++ [QNT.rb]), .insSaved t⟩)
  | .insSaved t =>
    insert ⟨nt .lb, .insSaved t, [nt (.saved t), nt .lb], .guess⟩
      (Finset.univ.image fun u : T => ⟨nt (.saved u), .insSaved t, [nt (.saved u)], .insSaved t⟩)
  | .sim =>
    { ⟨nt .lb, .sim, [nt .lb], .sim⟩, ⟨nt .rb, .sim, [nt .rb], .sim⟩ } ∪
    (Finset.univ.image fun t : T => ⟨nt (.saved t), .sim, [nt (.saved t)], .sim⟩) ∪
    (Finset.univ.image fun a : Γ => ⟨nt (.sym a), .sim, [nt (.sym a)], .sim⟩) ∪
    (Finset.univ.biUnion fun q : Λ =>
      Finset.univ.image fun a : Γ =>
        match M q a with
        | none => ⟨nt (.cell q a), .sim, [nt .haltMark], .cleanR⟩
        | some (q', TM0.Stmt.write b) => ⟨nt (.cell q a), .sim, [nt (.cell q' b)], .sim⟩
        | some (q', TM0.Stmt.move .right) => ⟨nt (.cell q a), .sim, [nt (.sym a)], .moveRight q'⟩
        | some (q', TM0.Stmt.move .left) => ⟨nt (.cell q a), .sim, [nt (.goLeft q' a)], .scanLeft⟩)
  | .moveRight q' =>
    insert ⟨nt .rb, .moveRight q', [nt (.cell q' default), nt .rb], .sim⟩
      (Finset.univ.image fun b : Γ => ⟨nt (.sym b), .moveRight q', [nt (.cell q' b)], .sim⟩)
  | .scanLeft =>
    { ⟨nt .rb, .scanLeft, [nt .rb], .scanLeft⟩, ⟨nt .lb, .scanLeft, [nt .lb], .holdEmpty⟩ } ∪
    (Finset.univ.image fun a : Γ => ⟨nt (.sym a), .scanLeft, [nt (.sym a)], .scanLeft⟩) ∪
    (Finset.univ.image fun t : T => ⟨nt (.saved t), .scanLeft, [nt (.saved t)], .scanLeft⟩)
  | .holdEmpty =>
    (Finset.univ.image fun x : Γ => ⟨nt (.sym x), .holdEmpty, [], .holdSym x⟩) ∪
    (Finset.univ.biUnion fun q' : Λ =>
      Finset.univ.image fun a : Γ =>
        ⟨nt (.goLeft q' a), .holdEmpty, [nt (.cell q' default), nt (.sym a)], .sim⟩)
  | .holdSym c =>
    (Finset.univ.image fun x : Γ => ⟨nt (.sym x), .holdSym c, [nt (.sym c)], .holdSym x⟩) ∪
    (Finset.univ.biUnion fun q' : Λ =>
      Finset.univ.image fun a : Γ =>
        ⟨nt (.goLeft q' a), .holdSym c, [nt (.cell q' c), nt (.sym a)], .sim⟩)
  | .cleanR =>
    insert ⟨nt .rb, .cleanR, [], .emitSaved⟩
      (Finset.univ.image fun a : Γ => ⟨nt (.sym a), .cleanR, [], .cleanR⟩)
  | .emitSaved =>
    insert ⟨nt .lb, .emitSaved, [], .cleanL⟩
      (Finset.univ.image fun t : T => ⟨nt (.saved t), .emitSaved, [.terminal t], .emitSaved⟩)
  | .cleanL =>
    insert ⟨nt .haltMark, .cleanL, [], .accept⟩
      (Finset.univ.image fun a : Γ => ⟨nt (.sym a), .cleanL, [], .cleanL⟩)
  | .accept => ∅

theorem mem_queueOfTM0RulesAt_start
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .start ↔
      r = ⟨.nonterminal .initSym, .start,
        ([QNT.cell default initHead] ++ initPrefix.map QNT.sym ++ [QNT.rb, QNT.lb]).map
          Symbol.nonterminal, .guess⟩ := by
  classical
  dsimp only [queueOfTM0RulesAt]
  exact Finset.mem_singleton

theorem mem_queueOfTM0RulesAt_guess
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .guess ↔
      r = ⟨.nonterminal (.cell default initHead), .guess,
          [.nonterminal (.cell default initHead)], .guess⟩ ∨
      r = ⟨.nonterminal .rb, .guess, [.nonterminal .rb], .sim⟩ ∨
      (∃ a : Γ, r = ⟨.nonterminal (.sym a), .guess, [.nonterminal (.sym a)], .guess⟩) ∨
      (∃ t : T, r = ⟨.nonterminal .rb, .guess,
        ((blockOf t).map QNT.sym ++ [QNT.rb]).map Symbol.nonterminal, .insSaved t⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, eq_comm (b := r), or_assoc]

theorem mem_queueOfTM0RulesAt_insSaved
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (t : T) (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf (.insSaved t) ↔
      r = ⟨.nonterminal .lb, .insSaved t, [.nonterminal (.saved t), .nonterminal .lb], .guess⟩ ∨
      (∃ u : T, r = ⟨.nonterminal (.saved u), .insSaved t, [.nonterminal (.saved u)],
        .insSaved t⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_sim
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .sim ↔
      r = ⟨.nonterminal .lb, .sim, [.nonterminal .lb], .sim⟩ ∨
      r = ⟨.nonterminal .rb, .sim, [.nonterminal .rb], .sim⟩ ∨
      (∃ t : T, r = ⟨.nonterminal (.saved t), .sim, [.nonterminal (.saved t)], .sim⟩) ∨
      (∃ a : Γ, r = ⟨.nonterminal (.sym a), .sim, [.nonterminal (.sym a)], .sim⟩) ∨
      (∃ (q : Λ) (a : Γ), r = match M q a with
        | none => ⟨.nonterminal (.cell q a), .sim, [.nonterminal .haltMark], .cleanR⟩
        | some (q', TM0.Stmt.write b) => ⟨.nonterminal (.cell q a), .sim,
            [.nonterminal (.cell q' b)], .sim⟩
        | some (q', TM0.Stmt.move .right) => ⟨.nonterminal (.cell q a), .sim,
            [.nonterminal (.sym a)], .moveRight q'⟩
        | some (q', TM0.Stmt.move .left) => ⟨.nonterminal (.cell q a), .sim,
            [.nonterminal (.goLeft q' a)], .scanLeft⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_biUnion, Finset.mem_univ, true_and, eq_comm (b := r), or_assoc]
  rfl

theorem mem_queueOfTM0RulesAt_moveRight
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (q' : Λ) (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf (.moveRight q') ↔
      r = ⟨.nonterminal .rb, .moveRight q',
        [.nonterminal (.cell q' default), .nonterminal .rb], .sim⟩ ∨
      (∃ b : Γ, r = ⟨.nonterminal (.sym b), .moveRight q', [.nonterminal (.cell q' b)], .sim⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_scanLeft
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .scanLeft ↔
      r = ⟨.nonterminal .rb, .scanLeft, [.nonterminal .rb], .scanLeft⟩ ∨
      r = ⟨.nonterminal .lb, .scanLeft, [.nonterminal .lb], .holdEmpty⟩ ∨
      (∃ a : Γ, r = ⟨.nonterminal (.sym a), .scanLeft, [.nonterminal (.sym a)], .scanLeft⟩) ∨
      (∃ t : T, r = ⟨.nonterminal (.saved t), .scanLeft,
        [.nonterminal (.saved t)], .scanLeft⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, eq_comm (b := r), or_assoc]

theorem mem_queueOfTM0RulesAt_holdEmpty
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .holdEmpty ↔
      (∃ x : Γ, r = ⟨.nonterminal (.sym x), .holdEmpty, [], .holdSym x⟩) ∨
      (∃ (q' : Λ) (a : Γ), r = ⟨.nonterminal (.goLeft q' a), .holdEmpty,
        [.nonterminal (.cell q' default), .nonterminal (.sym a)], .sim⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_holdSym
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (c : Γ) (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf (.holdSym c) ↔
      (∃ x : Γ, r = ⟨.nonterminal (.sym x), .holdSym c, [.nonterminal (.sym c)], .holdSym x⟩) ∨
      (∃ (q' : Λ) (a : Γ), r = ⟨.nonterminal (.goLeft q' a), .holdSym c,
        [.nonterminal (.cell q' c), .nonterminal (.sym a)], .sim⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_cleanR
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .cleanR ↔
      r = ⟨.nonterminal .rb, .cleanR, [], .emitSaved⟩ ∨
      (∃ a : Γ, r = ⟨.nonterminal (.sym a), .cleanR, [], .cleanR⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_emitSaved
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .emitSaved ↔
      r = ⟨.nonterminal .lb, .emitSaved, [], .cleanL⟩ ∨
      (∃ t : T, r = ⟨.nonterminal (.saved t), .emitSaved, [.terminal t], .emitSaved⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_cleanL
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .cleanL ↔
      r = ⟨.nonterminal .haltMark, .cleanL, [], .accept⟩ ∨
      (∃ a : Γ, r = ⟨.nonterminal (.sym a), .cleanL, [], .cleanL⟩) := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm (b := r)]

theorem mem_queueOfTM0RulesAt_accept
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf .accept ↔ False := by
  classical
  dsimp only [queueOfTM0RulesAt]
  simp

private theorem queueOfTM0RulesAt_fromState
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (s : QState T Γ Λ) {r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)}
    (hr : r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf s) :
    r.fromState = s := by
  cases s with
  | start => rw [mem_queueOfTM0RulesAt_start] at hr; subst hr; rfl
  | guess =>
    rcases (mem_queueOfTM0RulesAt_guess _ _ _ _ _).mp hr with
      rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  | insSaved t =>
    rcases (mem_queueOfTM0RulesAt_insSaved _ _ _ _ _ _).mp hr with rfl | ⟨_, rfl⟩ <;> rfl
  | sim =>
    rcases (mem_queueOfTM0RulesAt_sim _ _ _ _ _).mp hr with
      rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨q, a, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · cases M q a with
      | none => rfl
      | some p =>
        rcases p with ⟨q', stmt⟩
        cases stmt with
        | write _ => rfl
        | move d => cases d <;> rfl
  | moveRight q' =>
    rcases (mem_queueOfTM0RulesAt_moveRight _ _ _ _ _ _).mp hr with rfl | ⟨_, rfl⟩ <;> rfl
  | scanLeft =>
    rcases (mem_queueOfTM0RulesAt_scanLeft _ _ _ _ _).mp hr with
      rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  | holdEmpty =>
    rcases (mem_queueOfTM0RulesAt_holdEmpty _ _ _ _ _).mp hr with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | holdSym c =>
    rcases (mem_queueOfTM0RulesAt_holdSym _ _ _ _ _ _).mp hr with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | cleanR =>
    rcases (mem_queueOfTM0RulesAt_cleanR _ _ _ _ _).mp hr with rfl | ⟨_, rfl⟩ <;> rfl
  | emitSaved =>
    rcases (mem_queueOfTM0RulesAt_emitSaved _ _ _ _ _).mp hr with rfl | ⟨_, rfl⟩ <;> rfl
  | cleanL =>
    rcases (mem_queueOfTM0RulesAt_cleanL _ _ _ _ _).mp hr with rfl | ⟨_, rfl⟩ <;> rfl
  | accept => exact absurd ((mem_queueOfTM0RulesAt_accept _ _ _ _ _).mp hr) False.elim

/-- Full rule set of `queueOfTM0`, formed as the finite union of `queueOfTM0RulesAt`. -/
noncomputable def queueOfTM0Rules [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ) :
    Finset (QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) := by
  classical
  let f := queueOfTM0RulesAt M initHead initPrefix blockOf
  exact f .start ∪ f .guess ∪ (Finset.univ.biUnion fun t => f (.insSaved t)) ∪ f .sim ∪
    (Finset.univ.biUnion fun q' => f (.moveRight q')) ∪ f .scanLeft ∪ f .holdEmpty ∪
    (Finset.univ.biUnion fun c => f (.holdSym c)) ∪ f .cleanR ∪ f .emitSaved ∪ f .cleanL

theorem mem_queueOfTM0Rules_iff
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) :
    r ∈ queueOfTM0Rules M initHead initPrefix blockOf ↔
      r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf r.fromState := by
  classical
  dsimp only [queueOfTM0Rules]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hr
    rcases hr with (((((((((hr | hr) | ⟨_, hr⟩) | hr) | ⟨_, hr⟩) | hr) | hr) | ⟨_, hr⟩) |
      hr) | hr) | hr
    all_goals rw [queueOfTM0RulesAt_fromState M initHead initPrefix blockOf _ hr]; exact hr
  · intro hr
    cases hs : r.fromState <;> rw [hs] at hr
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl hr)))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr hr)))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, hr⟩))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hr⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hr⟩)))
    · exact Or.inl (Or.inl (Or.inr hr))
    · exact Or.inl (Or.inr hr)
    · exact Or.inr hr
    · dsimp only [queueOfTM0RulesAt] at hr; exact absurd hr (Finset.notMem_empty _)

/-- No rule of `queueOfTM0` originates from the final state `QState.accept`. -/
theorem queueOfTM0Rules_from_ne_accept
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    {r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)}
    (hr : r ∈ queueOfTM0Rules M initHead initPrefix blockOf) :
    r.fromState ∉ ({QState.accept} : Set (QState T Γ Λ)) := by
  rw [mem_queueOfTM0Rules_iff] at hr
  intro hacc
  rw [Set.mem_singleton_iff.mp hacc] at hr
  dsimp only [queueOfTM0RulesAt] at hr
  exact Finset.notMem_empty r hr

/-- Left-extended queue grammar simulating a finite-state `TM0.Machine Γ Λ` whose initial tape on
input `w : List T` is `initHead :: (initPrefix ++ (w.map blockOf).flatten)`. -/
noncomputable abbrev queueOfTM0 [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ) :
    LeftExtendedQueueGrammar T :=
  { NT := QNT T Γ Λ
    State := QState T Γ Λ
    initSym := .initSym
    initState := .start
    finalStates := {.accept}
    initState_notMem := by simp
    rules := queueOfTM0Rules M initHead initPrefix blockOf
    rules_from_notMem := fun _ hr =>
      queueOfTM0Rules_from_ne_accept M initHead initPrefix blockOf hr }

/-- Canonical cyclic tape ring for saved input `w` and TM0 configuration `(q, a, L, R)`. -/
abbrev simRing (w : List T) (q : Λ) (a : Γ) (L R : List Γ) : List (QNT T Γ Λ) :=
  w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb]

/-- Initial tape list of `M` corresponding to input word `w`. -/
abbrev inputTape (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ) (w : List T) :
    List Γ :=
  initHead :: (initPrefix ++ (w.map blockOf).flatten)

private theorem no_cell_saved_lb_sym (w : List T) (L : List Γ) (q₀ : Λ) (a₀ : Γ) :
    QNT.cell q₀ a₀ ∉ w.map QNT.saved ++ [.lb] ++ L.reverse.map .sym := by
  simp

private theorem no_cell_sym_rb (R : List Γ) (q₀ : Λ) (a₀ : Γ) :
    QNT.cell q₀ a₀ ∉ R.map (QNT.sym (T := T) (Λ := Λ)) ++ [.rb] := by
  simp

/-- Uniqueness of `.cell` in a cyclic rotation of `simRing w q a L R`. -/
theorem simRing_rot_cell {w : List T} {q q₀ : Λ} {a a₀ : Γ} {L R : List Γ}
    {p s rest : List (QNT T Γ Λ)}
    (hps : p ++ s = simRing w q a L R)
    (hsp : s ++ p = .cell q₀ a₀ :: rest) :
    q₀ = q ∧ a₀ = a ∧
      rest = R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym := by
  let A : List (QNT T Γ Λ) := w.map .saved ++ [.lb] ++ L.reverse.map .sym
  let B : List (QNT T Γ Λ) := R.map .sym ++ [.rb]
  have hring : simRing w q a L R = A ++ [.cell q a] ++ B := by
    simp [simRing, A, B, List.append_assoc]
  rw [hring] at hps
  have hnotA : QNT.cell q₀ a₀ ∉ A := no_cell_saved_lb_sym w L q₀ a₀
  have hnotB : QNT.cell q₀ a₀ ∉ B := no_cell_sym_rb R q₀ a₀
  have hmem_sp : QNT.cell q₀ a₀ ∈ p ++ s := by
    rw [List.mem_append, or_comm, ← List.mem_append, hsp]
    exact List.mem_cons_self
  rw [hps] at hmem_sp
  have hqa : q₀ = q ∧ a₀ = a := by
    simp only [List.mem_append, List.mem_singleton] at hmem_sp
    rcases hmem_sp with (hA | hC) | hB
    · exact absurd hA hnotA
    · exact QNT.cell.inj hC
    · exact absurd hB hnotB
  rcases hqa with ⟨rfl, rfl⟩
  cases s with
  | nil =>
    simp only [List.nil_append] at hsp
    simp only [List.append_nil] at hps
    have hAne : A ≠ [] := by
      intro h0
      have hlb : QNT.lb ∈ A := by simp [A]
      rw [h0] at hlb
      simp at hlb
    have : QNT.cell q₀ a₀ ∈ A := by
      cases hA : A with
      | nil => exact absurd hA hAne
      | cons x xs =>
        have hhd := congrArg List.head? (hps.symm.trans hsp)
        simp only [hA, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
        rw [hhd]
        exact List.mem_cons_self
    exact absurd this hnotA
  | cons x s' =>
    simp only [List.cons_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    have hsplit : p = A ∧ s' = B := by
      have hlen : p.length = A.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : QNT.cell q₀ a₀ ∈ A := by
            have hidx := congrArg (fun l => l[p.length]?) hps
            have hL : (p ++ QNT.cell q₀ a₀ :: s')[p.length]? = some (QNT.cell q₀ a₀) := by
              rw [List.getElem?_append_right (le_refl _)]
              simp
            have hR : (A ++ [QNT.cell q₀ a₀] ++ B)[p.length]? = some (A[p.length]'hlt) := by
              rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
            rw [hL, hR, Option.some.injEq] at hidx
            rw [hidx]
            exact List.getElem_mem hlt
          exact hnotA hmem
        · have hmem : QNT.cell q₀ a₀ ∈ B := by
            have hidx := congrArg (fun l => l[p.length]?) hps
            have hL : (p ++ QNT.cell q₀ a₀ :: s')[p.length]? = some (QNT.cell q₀ a₀) := by
              rw [List.getElem?_append_right (le_refl _)]
              simp
            have hge : (A ++ [QNT.cell q₀ a₀]).length ≤ p.length := by simp; omega
            have hltB : p.length - (A ++ [QNT.cell q₀ a₀]).length < B.length := by
              have hl := congrArg List.length hps
              simp only [List.length_append, List.length_cons, List.length_nil] at hl
              simp only [List.length_append, List.length_singleton]
              omega
            have hR : (A ++ [QNT.cell q₀ a₀] ++ B)[p.length]? =
                some (B[p.length - (A ++ [QNT.cell q₀ a₀]).length]'hltB) := by
              rw [List.getElem?_append_right hge, List.getElem?_eq_getElem hltB]
            rw [hL, hR, Option.some.injEq] at hidx
            rw [hidx]
            exact List.getElem_mem hltB
          exact hnotB hmem
      have hpA : p = A := by
        have ht := congrArg (List.take p.length) hps
        rw [List.take_left, List.append_assoc, List.take_append_of_le_length (by omega),
          hlen, List.take_length] at ht
        exact ht
      subst hpA
      have hrem : QNT.cell q₀ a₀ :: s' = QNT.cell q₀ a₀ :: B := by
        have hps' : A ++ (QNT.cell q₀ a₀ :: s') = A ++ (QNT.cell q₀ a₀ :: B) := by
          simpa [List.append_assoc] using hps
        exact List.append_cancel_left hps'
      exact ⟨rfl, (List.cons.inj hrem).2⟩
    rcases hsplit with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, by simp [A, B, List.append_assoc]⟩

/-- Helper: running a chain of copy/erase steps through a list of nonterminals in `queueOfTM0`. -/
private theorem derives_map_loop {Q : LeftExtendedQueueGrammar T} {α : Type}
    {q : Q.State} {f : α → Q.NT} {g : α → List (Symbol T Q.NT)}
    (hr : ∀ x : α, (⟨.nonterminal (f x), q, g x, q⟩ : QueueRule T Q.NT Q.State) ∈ Q.rules)
    (xs : List α) (hist tail : List (Symbol T Q.NT)) :
    ∃ hist', Q.Derives
      ⟨hist, xs.map (fun x => Symbol.nonterminal (f x)) ++ tail, q⟩
      ⟨hist', tail ++ (xs.map g).flatten, q⟩ := by
  induction xs generalizing hist tail with
  | nil =>
    exact ⟨hist, by simpa using LeftExtendedQueueGrammar.Derives.refl _⟩
  | cons x xs ih =>
    have hstep : Q.Step
        ⟨hist, Symbol.nonterminal (f x) :: (xs.map (fun y => Symbol.nonterminal (f y)) ++ tail), q⟩
        ⟨hist ++ [.nonterminal (f x)],
          xs.map (fun y => Symbol.nonterminal (f y)) ++ (tail ++ g x), q⟩ := by
      rw [LeftExtendedQueueGrammar.step_iff]
      exact ⟨⟨.nonterminal (f x), q, g x, q⟩, hr x,
        xs.map (fun y => Symbol.nonterminal (f y)) ++ tail, rfl, rfl, by simp [List.append_assoc]⟩
    obtain ⟨hist', hrest⟩ := ih (hist ++ [.nonterminal (f x)]) (tail ++ g x)
    refine ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans ?_⟩
    simpa [List.append_assoc] using hrest

/-- Completeness of `queueOfTM0`: if `M` halts on `inputTape initHead initPrefix blockOf w`,
then `w ∈ (queueOfTM0 M initHead initPrefix blockOf).language`. -/
theorem queueOfTM0_complete
    [Fintype T] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (initHead : Γ) (initPrefix : List Γ) (blockOf : T → List Γ)
    (w : List T) (hHalt : TM0.Halts M (inputTape initHead initPrefix blockOf w)) :
    w ∈ (queueOfTM0 M initHead initPrefix blockOf).language := by
  classical
  let Q := queueOfTM0 M initHead initPrefix blockOf
  let nt : QNT T Γ Λ → Symbol T (QNT T Γ Λ) := Symbol.nonterminal
  have hmem_at : ∀ r : QueueRule T (QNT T Γ Λ) (QState T Γ Λ),
      r ∈ queueOfTM0RulesAt M initHead initPrefix blockOf r.fromState → r ∈ Q.rules :=
    fun r hr => (mem_queueOfTM0Rules_iff M initHead initPrefix blockOf r).mpr hr
  have hrStart : (⟨nt .initSym, .start,
      List.map nt ([QNT.cell default initHead] ++ initPrefix.map QNT.sym ++ [QNT.rb, QNT.lb]),
      .guess⟩ : QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_start _ _ _ _ _).mpr rfl)
  have hrGuessCell : (⟨nt (.cell default initHead), .guess,
      [nt (.cell default initHead)], .guess⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_guess _ _ _ _ _).mpr (Or.inl rfl))
  have hrGuessSym : ∀ a : Γ, (⟨nt (.sym a), .guess, [nt (.sym a)], .guess⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun a => hmem_at _ ((mem_queueOfTM0RulesAt_guess _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
  have hrGuessSim : (⟨nt .rb, .guess, [nt .rb], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_guess _ _ _ _ _).mpr (Or.inr (Or.inl rfl)))
  have hrGuessAppend : ∀ t : T, (⟨nt .rb, .guess,
      List.map nt ((blockOf t).map QNT.sym ++ [QNT.rb]), .insSaved t⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun t => hmem_at _ ((mem_queueOfTM0RulesAt_guess _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))))
  have hrInsSavedCopy : ∀ t u : T, (⟨nt (.saved u), .insSaved t, [nt (.saved u)], .insSaved t⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun t u => hmem_at _ ((mem_queueOfTM0RulesAt_insSaved _ _ _ _ t _).mpr (Or.inr ⟨u, rfl⟩))
  have hrInsSavedLB : ∀ t : T, (⟨nt .lb, .insSaved t, [nt (.saved t), nt .lb], .guess⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun t => hmem_at _ ((mem_queueOfTM0RulesAt_insSaved _ _ _ _ t _).mpr (Or.inl rfl))
  have hrSimLB : (⟨nt .lb, .sim, [nt .lb], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_sim _ _ _ _ _).mpr (Or.inl rfl))
  have hrSimRB : (⟨nt .rb, .sim, [nt .rb], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_sim _ _ _ _ _).mpr (Or.inr (Or.inl rfl)))
  have hrSimSaved : ∀ t : T, (⟨nt (.saved t), .sim, [nt (.saved t)], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun t => hmem_at _ ((mem_queueOfTM0RulesAt_sim _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))))
  have hrSimSym : ∀ a : Γ, (⟨nt (.sym a), .sim, [nt (.sym a)], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun a => hmem_at _ ((mem_queueOfTM0RulesAt_sim _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))
  have hrSimHead : ∀ q a,
      (match M q a with
        | none => ⟨nt (.cell q a), .sim, [nt .haltMark], .cleanR⟩
        | some (q', TM0.Stmt.write b) => ⟨nt (.cell q a), .sim, [nt (.cell q' b)], .sim⟩
        | some (q', TM0.Stmt.move .right) => ⟨nt (.cell q a), .sim, [nt (.sym a)], .moveRight q'⟩
        | some (q', TM0.Stmt.move .left) => ⟨nt (.cell q a), .sim, [nt (.goLeft q' a)], .scanLeft⟩ :
        QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules := by
    intro q a
    have hfrom : (match M q a with
        | none => ⟨nt (.cell q a), .sim, [nt .haltMark], .cleanR⟩
        | some (q', TM0.Stmt.write b) => ⟨nt (.cell q a), .sim, [nt (.cell q' b)], .sim⟩
        | some (q', TM0.Stmt.move .right) => ⟨nt (.cell q a), .sim, [nt (.sym a)], .moveRight q'⟩
        | some (q', TM0.Stmt.move .left) =>
            ⟨nt (.cell q a), .sim, [nt (.goLeft q' a)], .scanLeft⟩ :
        QueueRule T (QNT T Γ Λ) (QState T Γ Λ)).fromState = .sim := by
      cases M q a with
      | none => rfl
      | some p =>
        rcases p with ⟨q', stmt⟩
        cases stmt with
        | write _ => rfl
        | move d => cases d <;> rfl
    refine hmem_at _ ?_
    rw [hfrom]
    exact (mem_queueOfTM0RulesAt_sim _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, a, rfl⟩))))
  have hrMoveRightSym : ∀ q' b, (⟨nt (.sym b), .moveRight q', [nt (.cell q' b)], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun q' b => hmem_at _ ((mem_queueOfTM0RulesAt_moveRight _ _ _ _ q' _).mpr (Or.inr ⟨b, rfl⟩))
  have hrMoveRightRB : ∀ q', (⟨nt .rb, .moveRight q', [nt (.cell q' default), nt .rb], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun q' => hmem_at _ ((mem_queueOfTM0RulesAt_moveRight _ _ _ _ q' _).mpr (Or.inl rfl))
  have hrScanLeftSym : ∀ a, (⟨nt (.sym a), .scanLeft, [nt (.sym a)], .scanLeft⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun a => hmem_at _ ((mem_queueOfTM0RulesAt_scanLeft _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
  have hrScanLeftRB : (⟨nt .rb, .scanLeft, [nt .rb], .scanLeft⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_scanLeft _ _ _ _ _).mpr (Or.inl rfl))
  have hrScanLeftSaved : ∀ t, (⟨nt (.saved t), .scanLeft, [nt (.saved t)], .scanLeft⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun t => hmem_at _ ((mem_queueOfTM0RulesAt_scanLeft _ _ _ _ _).mpr
      (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))))
  have hrScanLeftLB : (⟨nt .lb, .scanLeft, [nt .lb], .holdEmpty⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_scanLeft _ _ _ _ _).mpr (Or.inr (Or.inl rfl)))
  have hrHoldEmptySym : ∀ x, (⟨nt (.sym x), .holdEmpty, [], .holdSym x⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun x => hmem_at _ ((mem_queueOfTM0RulesAt_holdEmpty _ _ _ _ _).mpr (Or.inl ⟨x, rfl⟩))
  have hrHoldEmptyGo : ∀ q' a, (⟨nt (.goLeft q' a), .holdEmpty,
      [nt (.cell q' default), nt (.sym a)], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun q' a => hmem_at _ ((mem_queueOfTM0RulesAt_holdEmpty _ _ _ _ _).mpr (Or.inr ⟨q', a, rfl⟩))
  have hrHoldSymSym : ∀ c x, (⟨nt (.sym x), .holdSym c, [nt (.sym c)], .holdSym x⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun c x => hmem_at _ ((mem_queueOfTM0RulesAt_holdSym _ _ _ _ c _).mpr (Or.inl ⟨x, rfl⟩))
  have hrHoldSymGo : ∀ c q' a, (⟨nt (.goLeft q' a), .holdSym c,
      [nt (.cell q' c), nt (.sym a)], .sim⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun c q' a => hmem_at _ ((mem_queueOfTM0RulesAt_holdSym _ _ _ _ c _).mpr (Or.inr ⟨q', a, rfl⟩))
  have hrCleanRSym : ∀ a, (⟨nt (.sym a), .cleanR, [], .cleanR⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun a => hmem_at _ ((mem_queueOfTM0RulesAt_cleanR _ _ _ _ _).mpr (Or.inr ⟨a, rfl⟩))
  have hrCleanRRB : (⟨nt .rb, .cleanR, [], .emitSaved⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_cleanR _ _ _ _ _).mpr (Or.inl rfl))
  have hrEmitSaved : ∀ t, (⟨nt (.saved t), .emitSaved, [.terminal t], .emitSaved⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun t => hmem_at _ ((mem_queueOfTM0RulesAt_emitSaved _ _ _ _ _).mpr (Or.inr ⟨t, rfl⟩))
  have hrEmitLB : (⟨nt .lb, .emitSaved, [], .cleanL⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_emitSaved _ _ _ _ _).mpr (Or.inl rfl))
  have hrCleanLSym : ∀ a, (⟨nt (.sym a), .cleanL, [], .cleanL⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    fun a => hmem_at _ ((mem_queueOfTM0RulesAt_cleanL _ _ _ _ _).mpr (Or.inr ⟨a, rfl⟩))
  have hrCleanLHalt : (⟨nt .haltMark, .cleanL, [], .accept⟩ :
      QueueRule T (QNT T Γ Λ) (QState T Γ Λ)) ∈ Q.rules :=
    hmem_at _ ((mem_queueOfTM0RulesAt_cleanL _ _ _ _ _).mpr (Or.inl rfl))
  have hflatten_nil : ∀ {α β : Type} (xs : List α),
      (xs.map fun _ => ([] : List β)).flatten = [] := by
    intro α β xs; simp
  have hflatten_single : ∀ {α β : Type} (f : α → β) (xs : List α),
      (xs.map fun x => [f x]).flatten = xs.map f := by
    intro α β f xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  -- Phase 1: Reach `guess` with `[rb]` at front for any word `u : List T`.
  have hguess : ∀ u : List T, ∃ hist, Q.Derives Q.initCfg
      ⟨hist, List.map nt ([.rb] ++ u.map .saved ++ [.lb, .cell default initHead] ++
        (initPrefix ++ (u.map blockOf).flatten).map .sym), .guess⟩ := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      have h0 : Q.Step Q.initCfg
          ⟨[nt .initSym],
            List.map nt ([QNT.cell default initHead] ++ initPrefix.map QNT.sym ++ [QNT.rb, QNT.lb]),
            .guess⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrStart, [], LeftExtendedQueueGrammar.initCfg_queue _,
          LeftExtendedQueueGrammar.initCfg_state _,
          by simp [LeftExtendedQueueGrammar.initCfg_history, nt]⟩
      have h1 : Q.Step
          ⟨[nt .initSym],
            List.map nt ([QNT.cell default initHead] ++ initPrefix.map QNT.sym ++ [QNT.rb, QNT.lb]),
            .guess⟩
          ⟨[nt .initSym, nt (.cell default initHead)],
            List.map nt (initPrefix.map .sym ++ [.rb, .lb, .cell default initHead]), .guess⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrGuessCell, List.map nt (initPrefix.map .sym ++ [.rb, .lb]),
          by simp [nt], rfl, by simp [nt, List.append_assoc]⟩
      obtain ⟨hist₂, h2⟩ := derives_map_loop (Q := Q) (f := QNT.sym) (g := fun a => [nt (.sym a)])
        hrGuessSym initPrefix [nt .initSym, nt (.cell default initHead)]
        ([.rb, .lb, .cell default initHead].map nt)
      have h2' : Q.Derives
          ⟨[nt .initSym, nt (.cell default initHead)],
            List.map nt (initPrefix.map .sym ++ [.rb, .lb, .cell default initHead]), .guess⟩
          ⟨hist₂, List.map nt ([.rb, .lb, .cell default initHead] ++ initPrefix.map .sym),
            .guess⟩ := by
        simpa [nt, List.map_map, Function.comp_def, hflatten_single] using h2
      exact ⟨hist₂, (LeftExtendedQueueGrammar.Derives.single h0).trans
        ((LeftExtendedQueueGrammar.Derives.single h1).trans (by simpa using h2'))⟩
    | append_singleton u t ih =>
      obtain ⟨hist₀, h0⟩ := ih
      let tailU := initPrefix ++ (u.map blockOf).flatten
      let tailUt := initPrefix ++ ((u ++ [t]).map blockOf).flatten
      have htail_eq : tailUt = tailU ++ blockOf t := by simp [tailU, tailUt, List.append_assoc]
      have h1 : Q.Step
          ⟨hist₀,
            List.map nt ([.rb] ++ u.map .saved ++ [.lb, .cell default initHead] ++ tailU.map .sym),
            .guess⟩
          ⟨hist₀ ++ [nt .rb],
            List.map nt (u.map .saved ++ [.lb, .cell default initHead] ++ tailUt.map .sym ++ [.rb]),
            .insSaved t⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrGuessAppend t,
          List.map nt (u.map .saved ++ [.lb, .cell default initHead] ++ tailU.map .sym),
          by simp [nt, List.append_assoc], rfl,
          by simp [nt, htail_eq, List.append_assoc]⟩
      obtain ⟨hist₂, h2⟩ := derives_map_loop (Q := Q) (f := QNT.saved)
        (g := fun s => [nt (.saved s)]) (hrInsSavedCopy t) u (hist₀ ++ [nt .rb])
        (List.map nt ([.lb, .cell default initHead] ++ tailUt.map .sym ++ [.rb]))
      have h2' : Q.Derives
          ⟨hist₀ ++ [nt .rb],
            List.map nt (u.map .saved ++ [.lb, .cell default initHead] ++ tailUt.map .sym ++ [.rb]),
            .insSaved t⟩
          ⟨hist₂, List.map nt ([.lb, .cell default initHead] ++ tailUt.map .sym ++ [.rb] ++
            u.map .saved), .insSaved t⟩ := by
        simpa [nt, List.map_map, Function.comp_def, hflatten_single,
          List.append_assoc] using h2
      have h3 : Q.Step
          ⟨hist₂, List.map nt ([.lb, .cell default initHead] ++ tailUt.map .sym ++ [.rb] ++
            u.map .saved), .insSaved t⟩
          ⟨hist₂ ++ [nt .lb],
            List.map nt ([.cell default initHead] ++ tailUt.map .sym ++ [.rb] ++
              (u ++ [t]).map .saved ++ [.lb]), .guess⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrInsSavedLB t,
          List.map nt ([.cell default initHead] ++ tailUt.map .sym ++ [.rb] ++ u.map .saved),
          by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
      have h4 : Q.Step
          ⟨hist₂ ++ [nt .lb],
            List.map nt ([.cell default initHead] ++ tailUt.map .sym ++ [.rb] ++
              (u ++ [t]).map .saved ++ [.lb]), .guess⟩
          ⟨hist₂ ++ [nt .lb, nt (.cell default initHead)],
            List.map nt (tailUt.map .sym ++ [.rb] ++ (u ++ [t]).map .saved ++
              [.lb, .cell default initHead]), .guess⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrGuessCell,
          List.map nt (tailUt.map .sym ++ [.rb] ++ (u ++ [t]).map .saved ++ [.lb]),
          by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
      obtain ⟨hist₅, h5⟩ := derives_map_loop (Q := Q) (f := QNT.sym)
        (g := fun a => [nt (.sym a)]) hrGuessSym tailUt
        (hist₂ ++ [nt .lb, nt (.cell default initHead)])
        (List.map nt ([.rb] ++ (u ++ [t]).map .saved ++ [.lb, .cell default initHead]))
      have h5' : Q.Derives
          ⟨hist₂ ++ [nt .lb, nt (.cell default initHead)],
            List.map nt (tailUt.map .sym ++ [.rb] ++ (u ++ [t]).map .saved ++
              [.lb, .cell default initHead]), .guess⟩
          ⟨hist₅, List.map nt ([.rb] ++ (u ++ [t]).map .saved ++ [.lb, .cell default initHead] ++
            tailUt.map .sym), .guess⟩ := by
        simpa [nt, List.map_map, Function.comp_def, hflatten_single,
          List.append_assoc] using h5
      exact ⟨hist₅, h0.trans ((LeftExtendedQueueGrammar.Derives.single h1).trans
        (h2'.trans ((LeftExtendedQueueGrammar.Derives.single h3).trans
          ((LeftExtendedQueueGrammar.Derives.single h4).trans h5'))))⟩
  -- Rotate in `sim` from `simRing w q a L R` to `.cell q a`.
  have hrotToCell : ∀ (q : Λ) (a : Γ) (L R : List Γ) (hist : List (Symbol T (QNT T Γ Λ))),
      ∃ hist', Q.Derives
        ⟨hist, List.map nt (simRing w q a L R), .sim⟩
        ⟨hist', List.map nt ([.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
          L.reverse.map .sym), .sim⟩ := by
    intro q a L R hist
    obtain ⟨hist₁, h1⟩ := derives_map_loop (Q := Q) (f := QNT.saved)
      (g := fun t => [nt (.saved t)]) hrSimSaved w hist
      (List.map nt ([.lb] ++ L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb]))
    have h1' : Q.Derives
        ⟨hist, List.map nt (simRing w q a L R), .sim⟩
        ⟨hist₁, List.map nt ([.lb] ++ L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb] ++
          w.map .saved), .sim⟩ := by
      simpa [simRing, nt, List.map_map, Function.comp_def, hflatten_single,
        List.append_assoc] using h1
    have h2 : Q.Step
        ⟨hist₁, List.map nt ([.lb] ++ L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb] ++
          w.map .saved), .sim⟩
        ⟨hist₁ ++ [nt .lb],
          List.map nt (L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb] ++
            w.map .saved ++ [.lb]), .sim⟩ := by
      rw [LeftExtendedQueueGrammar.step_iff]
      exact ⟨_, hrSimLB,
        List.map nt (L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved),
        by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
    obtain ⟨hist₃, h3⟩ := derives_map_loop (Q := Q) (f := QNT.sym)
      (g := fun x => [nt (.sym x)]) hrSimSym L.reverse (hist₁ ++ [nt .lb])
      (List.map nt ([.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]))
    have h3' : Q.Derives
        ⟨hist₁ ++ [nt .lb],
          List.map nt (L.reverse.map .sym ++ [.cell q a] ++ R.map .sym ++ [.rb] ++
            w.map .saved ++ [.lb]), .sim⟩
        ⟨hist₃, List.map nt ([.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
          L.reverse.map .sym), .sim⟩ := by
      rw [hflatten_single] at h3
      simpa [nt, List.map_map, Function.comp_def, List.append_assoc] using h3
    exact ⟨hist₃, h1'.trans ((LeftExtendedQueueGrammar.Derives.single h2).trans h3')⟩
  -- Rotate in `sim` back to `simRing`.
  have hrotBack : ∀ (q : Λ) (a : Γ) (L R : List Γ) (hist : List (Symbol T (QNT T Γ Λ))),
      ∃ hist', Q.Derives
        ⟨hist, List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
          L.reverse.map .sym ++ [.cell q a]), .sim⟩
        ⟨hist', List.map nt (simRing w q a L R), .sim⟩ := by
    intro q a L R hist
    obtain ⟨hist₁, h1⟩ := derives_map_loop (Q := Q) (f := QNT.sym)
      (g := fun x => [nt (.sym x)]) hrSimSym R hist
      (List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.cell q a]))
    have h1' : Q.Derives
        ⟨hist, List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
          L.reverse.map .sym ++ [.cell q a]), .sim⟩
        ⟨hist₁, List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.cell q a] ++
          R.map .sym), .sim⟩ := by
      simpa [nt, List.map_map, Function.comp_def, hflatten_single,
        List.append_assoc] using h1
    have h2 : Q.Step
        ⟨hist₁, List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.cell q a] ++
          R.map .sym), .sim⟩
        ⟨hist₁ ++ [nt .rb], List.map nt (simRing w q a L R), .sim⟩ := by
      rw [LeftExtendedQueueGrammar.step_iff]
      exact ⟨_, hrSimRB,
        List.map nt (w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.cell q a] ++ R.map .sym),
        by simp [nt, List.append_assoc], rfl, by simp [simRing, nt, List.append_assoc]⟩
    exact ⟨hist₁ ++ [nt .rb], h1'.trans (LeftExtendedQueueGrammar.Derives.single h2)⟩
  -- Buffered sweep `holdSym c` over `rem` followed by `goLeft q' a`.
  have hholdSymSweep : ∀ (rem emitted : List Γ) (c : Γ) (q' : Λ) (a : Γ)
      (tail : List (Symbol T (QNT T Γ Λ))) (hist : List (Symbol T (QNT T Γ Λ))),
      ∃ hist', Q.Derives
        ⟨hist, List.map nt (rem.map .sym ++ [.goLeft q' a]) ++ tail ++
          emitted.map (fun x => nt (.sym x)), .holdSym c⟩
        ⟨hist', tail ++ (emitted ++ (c :: rem).dropLast).map (fun x => nt (.sym x)) ++
          [nt (.cell q' ((c :: rem).getLast (List.cons_ne_nil c rem))), nt (.sym a)], .sim⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro emitted c q' a tail hist
      have hstep : Q.Step
          ⟨hist, [nt (.goLeft q' a)] ++ tail ++ emitted.map (fun x => nt (.sym x)), .holdSym c⟩
          ⟨hist ++ [nt (.goLeft q' a)],
            tail ++ emitted.map (fun x => nt (.sym x)) ++ [nt (.cell q' c), nt (.sym a)],
            .sim⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrHoldSymGo c q' a, tail ++ emitted.map (fun x => nt (.sym x)),
          by simp, rfl, by simp [List.append_assoc]⟩
      exact ⟨hist ++ [nt (.goLeft q' a)],
        by simpa using LeftExtendedQueueGrammar.Derives.single hstep⟩
    | cons x rem ih =>
      intro emitted c q' a tail hist
      have hstep : Q.Step
          ⟨hist, List.map nt ((x :: rem).map .sym ++ [.goLeft q' a]) ++ tail ++
            emitted.map (fun y => nt (.sym y)), .holdSym c⟩
          ⟨hist ++ [nt (.sym x)],
            List.map nt (rem.map .sym ++ [.goLeft q' a]) ++ tail ++
              (emitted ++ [c]).map (fun y => nt (.sym y)), .holdSym x⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        exact ⟨_, hrHoldSymSym c x,
          List.map nt (rem.map .sym ++ [.goLeft q' a]) ++ tail ++
            emitted.map (fun y => nt (.sym y)),
          by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
      obtain ⟨hist', hrest⟩ := ih (emitted ++ [c]) x q' a tail (hist ++ [nt (.sym x)])
      refine ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans ?_⟩
      simpa [List.append_assoc] using hrest
  -- Single TM0 step simulation.
  have hsimStep : ∀ (q : Λ) (a : Γ) (L R : List Γ) (c' : TM0.Cfg Γ Λ)
      (hist : List (Symbol T (QNT T Γ Λ))),
      TM0.step M (TM0.cfgOf q a L R) = some c' →
      ∃ q' a' L' R' hist', c' = TM0.cfgOf q' a' L' R' ∧
        Q.Derives ⟨hist, List.map nt (simRing w q a L R), .sim⟩
          ⟨hist', List.map nt (simRing w q' a' L' R'), .sim⟩ := by
    intro q a L R c' hist hst
    obtain ⟨hist₁, hrot₁⟩ := hrotToCell q a L R hist
    cases hM : M q a with
    | none =>
      rw [TM0.step_of_eq_none hM] at hst
      cases hst
    | some p =>
      rcases p with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        rw [TM0.step_of_eq_write hM] at hst
        injection hst with hc'
        have hrule := hrSimHead q a
        simp only [hM] at hrule
        have hstep : Q.Step
            ⟨hist₁, List.map nt ([.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
              L.reverse.map .sym), .sim⟩
            ⟨hist₁ ++ [nt (.cell q a)],
              List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++
                [.cell q' b]), .sim⟩ := by
          rw [LeftExtendedQueueGrammar.step_iff]
          exact ⟨_, hrule,
            List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym),
            by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
        obtain ⟨hist₂, hrot₂⟩ := hrotBack q' b L R (hist₁ ++ [nt (.cell q a)])
        exact ⟨q', b, L, R, hist₂, hc'.symm,
          hrot₁.trans ((LeftExtendedQueueGrammar.Derives.single hstep).trans hrot₂)⟩
      | move d =>
        cases d with
        | right =>
          rw [TM0.step_of_eq_right hM] at hst
          injection hst with hc'
          have hrule := hrSimHead q a
          simp only [hM] at hrule
          have hstep : Q.Step
              ⟨hist₁, List.map nt ([.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                L.reverse.map .sym), .sim⟩
              ⟨hist₁ ++ [nt (.cell q a)],
                List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                  (a :: L).reverse.map .sym), .moveRight q'⟩ := by
            rw [LeftExtendedQueueGrammar.step_iff]
            exact ⟨_, hrule,
              List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym),
              by simp [nt, List.append_assoc], rfl,
              by simp [nt, List.reverse_cons, List.append_assoc]⟩
          cases R with
          | nil =>
            have hstep₂ : Q.Step
                ⟨hist₁ ++ [nt (.cell q a)],
                  List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ (a :: L).reverse.map .sym),
                  .moveRight q'⟩
                ⟨hist₁ ++ [nt (.cell q a), nt .rb],
                  List.map nt (simRing w q' default (a :: L) []), .sim⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨_, hrMoveRightRB q',
                List.map nt (w.map .saved ++ [.lb] ++ (a :: L).reverse.map .sym),
                by simp [nt, List.append_assoc], rfl, by simp [simRing, nt, List.append_assoc]⟩
            exact ⟨q', default, a :: L, [], hist₁ ++ [nt (.cell q a), nt .rb],
              by simpa using hc'.symm,
              hrot₁.trans ((LeftExtendedQueueGrammar.Derives.single hstep).trans
                (LeftExtendedQueueGrammar.Derives.single hstep₂))⟩
          | cons b R' =>
            have hstep₂ : Q.Step
                ⟨hist₁ ++ [nt (.cell q a)],
                  List.map nt ((b :: R').map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                    (a :: L).reverse.map .sym), .moveRight q'⟩
                ⟨hist₁ ++ [nt (.cell q a), nt (.sym b)],
                  List.map nt (R'.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                    (a :: L).reverse.map .sym ++ [.cell q' b]), .sim⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨_, hrMoveRightSym q' b,
                List.map nt (R'.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                  (a :: L).reverse.map .sym),
                by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
            obtain ⟨hist₂, hrot₂⟩ := hrotBack q' b (a :: L) R'
              (hist₁ ++ [nt (.cell q a), nt (.sym b)])
            exact ⟨q', b, a :: L, R', hist₂, by simpa using hc'.symm,
              hrot₁.trans ((LeftExtendedQueueGrammar.Derives.single hstep).trans
                ((LeftExtendedQueueGrammar.Derives.single hstep₂).trans hrot₂))⟩
        | left =>
          rw [TM0.step_of_eq_left hM] at hst
          injection hst with hc'
          have hrule := hrSimHead q a
          simp only [hM] at hrule
          have hstep : Q.Step
              ⟨hist₁, List.map nt ([.cell q a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                L.reverse.map .sym), .sim⟩
              ⟨hist₁ ++ [nt (.cell q a)],
                List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++
                  [.goLeft q' a]), .scanLeft⟩ := by
            rw [LeftExtendedQueueGrammar.step_iff]
            exact ⟨_, hrule,
              List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym),
              by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
          obtain ⟨hist₂, hscanR⟩ := derives_map_loop (Q := Q) (f := QNT.sym)
            (g := fun x => [nt (.sym x)]) hrScanLeftSym R (hist₁ ++ [nt (.cell q a)])
            (List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.goLeft q' a]))
          have hscanR' : Q.Derives
              ⟨hist₁ ++ [nt (.cell q a)],
                List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++
                  [.goLeft q' a]), .scanLeft⟩
              ⟨hist₂,
                List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++
                  [.goLeft q' a] ++ R.map .sym), .scanLeft⟩ := by
            simpa [nt, List.map_map, Function.comp_def, hflatten_single,
              List.append_assoc] using hscanR
          have hscanRB : Q.Step
              ⟨hist₂,
                List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.reverse.map .sym ++
                  [.goLeft q' a] ++ R.map .sym), .scanLeft⟩
              ⟨hist₂ ++ [nt .rb],
                List.map nt (w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.goLeft q' a] ++
                  R.map .sym ++ [.rb]), .scanLeft⟩ := by
            rw [LeftExtendedQueueGrammar.step_iff]
            exact ⟨_, hrScanLeftRB,
              List.map nt (w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.goLeft q' a] ++
                R.map .sym),
              by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
          obtain ⟨hist₃, hscanW⟩ := derives_map_loop (Q := Q) (f := QNT.saved)
            (g := fun t => [nt (.saved t)]) hrScanLeftSaved w (hist₂ ++ [nt .rb])
            (List.map nt ([.lb] ++ L.reverse.map .sym ++ [.goLeft q' a] ++ R.map .sym ++ [.rb]))
          have hscanW' : Q.Derives
              ⟨hist₂ ++ [nt .rb],
                List.map nt (w.map .saved ++ [.lb] ++ L.reverse.map .sym ++ [.goLeft q' a] ++
                  R.map .sym ++ [.rb]), .scanLeft⟩
              ⟨hist₃,
                List.map nt ([.lb] ++ L.reverse.map .sym ++ [.goLeft q' a] ++ R.map .sym ++
                  [.rb] ++ w.map .saved), .scanLeft⟩ := by
            simpa [nt, List.map_map, Function.comp_def, hflatten_single,
              List.append_assoc] using hscanW
          have hscanLB : Q.Step
              ⟨hist₃,
                List.map nt ([.lb] ++ L.reverse.map .sym ++ [.goLeft q' a] ++ R.map .sym ++
                  [.rb] ++ w.map .saved), .scanLeft⟩
              ⟨hist₃ ++ [nt .lb],
                List.map nt (L.reverse.map .sym ++ [.goLeft q' a] ++ R.map .sym ++ [.rb] ++
                  w.map .saved ++ [.lb]), .holdEmpty⟩ := by
            rw [LeftExtendedQueueGrammar.step_iff]
            exact ⟨_, hrScanLeftLB,
              List.map nt (L.reverse.map .sym ++ [.goLeft q' a] ++ R.map .sym ++ [.rb] ++
                w.map .saved),
              by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
          have htoHoldEmpty := hrot₁.trans ((LeftExtendedQueueGrammar.Derives.single hstep).trans
            (hscanR'.trans ((LeftExtendedQueueGrammar.Derives.single hscanRB).trans
              (hscanW'.trans (LeftExtendedQueueGrammar.Derives.single hscanLB)))))
          cases hLrev : L.reverse with
          | nil =>
            have hLnil : L = [] := List.reverse_eq_nil_iff.mp hLrev
            subst hLnil
            have hgo : Q.Step
                ⟨hist₃ ++ [nt .lb],
                  List.map nt ([.goLeft q' a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]),
                  .holdEmpty⟩
                ⟨hist₃ ++ [nt .lb, nt (.goLeft q' a)],
                  List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++
                    [.lb, .cell q' default, .sym a]), .sim⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨_, hrHoldEmptyGo q' a,
                List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]),
                by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
            obtain ⟨hist₄, hrotR⟩ := derives_map_loop (Q := Q) (f := QNT.sym)
              (g := fun x => [nt (.sym x)]) hrSimSym R (hist₃ ++ [nt .lb, nt (.goLeft q' a)])
              (List.map nt ([.rb] ++ w.map .saved ++ [.lb, .cell q' default, .sym a]))
            have hrotR' : Q.Derives
                ⟨hist₃ ++ [nt .lb, nt (.goLeft q' a)],
                  List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++
                    [.lb, .cell q' default, .sym a]), .sim⟩
                ⟨hist₄, List.map nt ([.rb] ++ w.map .saved ++ [.lb, .cell q' default, .sym a] ++
                  R.map .sym), .sim⟩ := by
              simpa [nt, List.map_map, Function.comp_def, hflatten_single,
                List.append_assoc] using hrotR
            have hrotRB : Q.Step
                ⟨hist₄, List.map nt ([.rb] ++ w.map .saved ++ [.lb, .cell q' default, .sym a] ++
                  R.map .sym), .sim⟩
                ⟨hist₄ ++ [nt .rb], List.map nt (simRing w q' default [] (a :: R)), .sim⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨_, hrSimRB,
                List.map nt (w.map .saved ++ [.lb, .cell q' default, .sym a] ++ R.map .sym),
                by simp [nt, List.append_assoc], rfl, by simp [simRing, nt, List.append_assoc]⟩
            have hto' : Q.Derives ⟨hist, List.map nt (simRing w q a [] R), .sim⟩
                ⟨hist₃ ++ [nt .lb],
                  List.map nt ([.goLeft q' a] ++ R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]),
                  .holdEmpty⟩ := by simpa [hLrev] using htoHoldEmpty
            exact ⟨q', default, [], a :: R, hist₄ ++ [nt .rb], by simpa using hc'.symm,
              hto'.trans ((LeftExtendedQueueGrammar.Derives.single hgo).trans
                (hrotR'.trans (LeftExtendedQueueGrammar.Derives.single hrotRB)))⟩
          | cons c₀ rem =>
            have hpop : Q.Step
                ⟨hist₃ ++ [nt .lb],
                  List.map nt ((c₀ :: rem).map .sym ++ [.goLeft q' a] ++ R.map .sym ++ [.rb] ++
                    w.map .saved ++ [.lb]), .holdEmpty⟩
                ⟨hist₃ ++ [nt .lb, nt (.sym c₀)],
                  List.map nt (rem.map .sym ++ [.goLeft q' a]) ++
                    List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]) ++ [],
                  .holdSym c₀⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨_, hrHoldEmptySym c₀,
                List.map nt (rem.map .sym ++ [.goLeft q' a] ++ R.map .sym ++ [.rb] ++
                  w.map .saved ++ [.lb]),
                by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
            obtain ⟨hist₄, hsweep⟩ := hholdSymSweep rem [] c₀ q' a
              (List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]))
              (hist₃ ++ [nt .lb, nt (.sym c₀)])
            have hLcons : L = (c₀ :: rem).getLast (List.cons_ne_nil c₀ rem) ::
                (c₀ :: rem).dropLast.reverse := by
              simp [← hLrev]
            have hLhead : L.headI = (c₀ :: rem).getLast (List.cons_ne_nil c₀ rem) := by
              rw [hLcons]; rfl
            have hLtail : L.tail = (c₀ :: rem).dropLast.reverse := by
              rw [hLcons]; rfl
            have htail_rev : L.tail.reverse = (c₀ :: rem).dropLast := by
              rw [hLtail, List.reverse_reverse]
            have hsweep' : Q.Derives
                ⟨hist₃ ++ [nt .lb, nt (.sym c₀)],
                  List.map nt (rem.map .sym ++ [.goLeft q' a]) ++
                    List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb]) ++ [],
                  .holdSym c₀⟩
                ⟨hist₄, List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                  L.tail.reverse.map .sym ++ [.cell q' L.headI, .sym a]), .sim⟩ := by
              simpa [hLhead, htail_rev, nt, List.map_map, Function.comp_def,
                List.append_assoc] using hsweep
            obtain ⟨hist₅, hrotR⟩ := derives_map_loop (Q := Q) (f := QNT.sym)
              (g := fun x => [nt (.sym x)]) hrSimSym R hist₄
              (List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.tail.reverse.map .sym ++
                [.cell q' L.headI, .sym a]))
            have hrotR' : Q.Derives
                ⟨hist₄, List.map nt (R.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
                  L.tail.reverse.map .sym ++ [.cell q' L.headI, .sym a]), .sim⟩
                ⟨hist₅, List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.tail.reverse.map .sym ++
                  [.cell q' L.headI, .sym a] ++ R.map .sym), .sim⟩ := by
              simpa [nt, List.map_map, Function.comp_def, hflatten_single,
                List.append_assoc] using hrotR
            have hrotRB : Q.Step
                ⟨hist₅, List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ L.tail.reverse.map .sym ++
                  [.cell q' L.headI, .sym a] ++ R.map .sym), .sim⟩
                ⟨hist₅ ++ [nt .rb], List.map nt (simRing w q' L.headI L.tail (a :: R)), .sim⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨_, hrSimRB,
                List.map nt (w.map .saved ++ [.lb] ++ L.tail.reverse.map .sym ++
                  [.cell q' L.headI, .sym a] ++ R.map .sym),
                by simp [nt, List.append_assoc], rfl, by simp [simRing, nt, List.append_assoc]⟩
            have hto' : Q.Derives ⟨hist, List.map nt (simRing w q a L R), .sim⟩
                ⟨hist₃ ++ [nt .lb],
                  List.map nt ((c₀ :: rem).map .sym ++ [.goLeft q' a] ++ R.map .sym ++ [.rb] ++
                    w.map .saved ++ [.lb]), .holdEmpty⟩ := by simpa [hLrev] using htoHoldEmpty
            exact ⟨q', L.headI, L.tail, a :: R, hist₅ ++ [nt .rb], hc'.symm,
              hto'.trans ((LeftExtendedQueueGrammar.Derives.single hpop).trans
                (hsweep'.trans (hrotR'.trans (LeftExtendedQueueGrammar.Derives.single hrotRB))))⟩
  rcases hHalt with ⟨cHalt, hReach, hNone⟩
  obtain ⟨histG, hG⟩ := hguess w
  have hEnterSim : Q.Step
      ⟨histG, List.map nt ([.rb] ++ w.map .saved ++ [.lb, .cell default initHead] ++
        (initPrefix ++ (w.map blockOf).flatten).map .sym), .guess⟩
      ⟨histG ++ [nt .rb],
        List.map nt (simRing w default initHead [] (initPrefix ++ (w.map blockOf).flatten)),
        .sim⟩ := by
    rw [LeftExtendedQueueGrammar.step_iff]
    exact ⟨_, hrGuessSim,
      List.map nt (w.map .saved ++ [.lb, .cell default initHead] ++
        (initPrefix ++ (w.map blockOf).flatten).map .sym),
      by simp [nt, List.append_assoc], rfl, by simp [simRing, nt, List.append_assoc]⟩
  have hReachSim : ∀ c, StateTransition.Reaches (TM0.step M)
      (TM0.init (inputTape initHead initPrefix blockOf w)) c →
      ∃ q a L R hist, c = TM0.cfgOf q a L R ∧
        Q.Derives Q.initCfg ⟨hist, List.map nt (simRing w q a L R), .sim⟩ := by
    intro c hr
    induction hr with
    | refl =>
      exact ⟨default, initHead, [], initPrefix ++ (w.map blockOf).flatten, histG ++ [nt .rb],
        by simp [TM0.init_eq, inputTape],
        hG.trans (LeftExtendedQueueGrammar.Derives.single hEnterSim)⟩
    | tail _ hstep ih =>
      obtain ⟨q, a, L, R, hist, rfl, hder⟩ := ih
      obtain ⟨q', a', L', R', hist', rfl, hstep'⟩ := hsimStep q a L R _ hist hstep
      exact ⟨q', a', L', R', hist', rfl, hder.trans hstep'⟩
  obtain ⟨qH, aH, LH, RH, histH, rfl, hDerH⟩ := hReachSim cHalt hReach
  have hMNone : M qH aH = none := by
    cases hM : M qH aH with
    | none => rfl
    | some p =>
      rcases p with ⟨q', stmt⟩
      cases stmt with
      | write b => rw [TM0.step_of_eq_write hM] at hNone; cases hNone
      | move d =>
        cases d
        · rw [TM0.step_of_eq_left hM] at hNone; cases hNone
        · rw [TM0.step_of_eq_right hM] at hNone; cases hNone
  obtain ⟨histR, hRotH⟩ := hrotToCell qH aH LH RH histH
  have hruleH := hrSimHead qH aH
  simp only [hMNone] at hruleH
  have hToCleanR : Q.Step
      ⟨histR, List.map nt ([.cell qH aH] ++ RH.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++
        LH.reverse.map .sym), .sim⟩
      ⟨histR ++ [nt (.cell qH aH)],
        List.map nt (RH.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++
          [.haltMark]), .cleanR⟩ := by
    rw [LeftExtendedQueueGrammar.step_iff]
    exact ⟨_, hruleH,
      List.map nt (RH.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ LH.reverse.map .sym),
      by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
  obtain ⟨histCR, hCR⟩ := derives_map_loop (Q := Q) (f := QNT.sym) (g := fun _ => [])
    hrCleanRSym RH (histR ++ [nt (.cell qH aH)])
    (List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++ [.haltMark]))
  have hCR' : Q.Derives
      ⟨histR ++ [nt (.cell qH aH)],
        List.map nt (RH.map .sym ++ [.rb] ++ w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++
          [.haltMark]), .cleanR⟩
      ⟨histCR, List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++ [.haltMark]),
        .cleanR⟩ := by
    simpa [nt, List.map_map, Function.comp_def, hflatten_nil, List.append_assoc] using hCR
  have hToEmit : Q.Step
      ⟨histCR, List.map nt ([.rb] ++ w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++ [.haltMark]),
        .cleanR⟩
      ⟨histCR ++ [nt .rb],
        List.map nt (w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++ [.haltMark]), .emitSaved⟩ := by
    rw [LeftExtendedQueueGrammar.step_iff]
    exact ⟨_, hrCleanRRB,
      List.map nt (w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++ [.haltMark]),
      by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
  obtain ⟨histEm, hEm⟩ := derives_map_loop (Q := Q) (f := QNT.saved)
    (g := fun t => [.terminal t]) hrEmitSaved w (histCR ++ [nt .rb])
    (List.map nt ([.lb] ++ LH.reverse.map .sym ++ [.haltMark]))
  have hEm' : Q.Derives
      ⟨histCR ++ [nt .rb],
        List.map nt (w.map .saved ++ [.lb] ++ LH.reverse.map .sym ++ [.haltMark]), .emitSaved⟩
      ⟨histEm, List.map nt ([.lb] ++ LH.reverse.map .sym ++ [.haltMark]) ++ w.map Symbol.terminal,
        .emitSaved⟩ := by
    simpa [nt, List.map_map, Function.comp_def, hflatten_single,
      List.append_assoc] using hEm
  have hToCleanL : Q.Step
      ⟨histEm, List.map nt ([.lb] ++ LH.reverse.map .sym ++ [.haltMark]) ++ w.map Symbol.terminal,
        .emitSaved⟩
      ⟨histEm ++ [nt .lb],
        List.map nt (LH.reverse.map .sym ++ [.haltMark]) ++ w.map Symbol.terminal, .cleanL⟩ := by
    rw [LeftExtendedQueueGrammar.step_iff]
    exact ⟨_, hrEmitLB,
      List.map nt (LH.reverse.map .sym ++ [.haltMark]) ++ w.map Symbol.terminal,
      by simp [nt, List.append_assoc], rfl, by simp [nt, List.append_assoc]⟩
  obtain ⟨histCL, hCL⟩ := derives_map_loop (Q := Q) (f := QNT.sym) (g := fun _ => [])
    hrCleanLSym LH.reverse (histEm ++ [nt .lb])
    ([nt .haltMark] ++ w.map Symbol.terminal)
  have hCL' : Q.Derives
      ⟨histEm ++ [nt .lb],
        List.map nt (LH.reverse.map .sym ++ [.haltMark]) ++ w.map Symbol.terminal, .cleanL⟩
      ⟨histCL, [nt .haltMark] ++ w.map Symbol.terminal, .cleanL⟩ := by
    simpa [nt, List.map_map, Function.comp_def, hflatten_nil, List.append_assoc] using hCL
  have hAccept : Q.Step
      ⟨histCL, [nt .haltMark] ++ w.map Symbol.terminal, .cleanL⟩
      ⟨histCL ++ [nt .haltMark], w.map Symbol.terminal, .accept⟩ := by
    rw [LeftExtendedQueueGrammar.step_iff]
    exact ⟨_, hrCleanLHalt, w.map Symbol.terminal, by simp, rfl, by simp⟩
  rw [LeftExtendedQueueGrammar.mem_language_iff]
  exact ⟨histCL ++ [nt .haltMark], .accept, by simp,
    hDerH.trans (hRotH.trans ((LeftExtendedQueueGrammar.Derives.single hToCleanR).trans
      (hCR'.trans ((LeftExtendedQueueGrammar.Derives.single hToEmit).trans
        (hEm'.trans ((LeftExtendedQueueGrammar.Derives.single hToCleanL).trans
          (hCL'.trans (LeftExtendedQueueGrammar.Derives.single hAccept))))))))⟩


end QueueOfTM0

end Papers.arxiv_2309_08719

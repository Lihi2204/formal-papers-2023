/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.MoveItem
public import Papers.arxiv_2310_04471.MoveTwoToOne
public import Papers.arxiv_2310_04471.SwapAndMoveSearch

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Canonical Swap-Items, Shake Subroutines, VND, and VNS Algorithm

Formalization of Sections 6.2.2 and 6.3–6.5 (`sn-article.tex:343, 374-397, 464-518`) of da Silva,
Borges, and Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem*
(`arXiv:2310.04471v2`), verified under standard Lean axioms: canonical `bestSwapItemPacking`,
Shake Subroutines 1–2 (`shakeSub1Run`, `ShakeSub1Reachable`, `shakeSub2`, `shakeAlg`), VND with
canonical `vnsNeighborhoods`, outer `vnsLoop`/`vnsAlg` (`alg:VNS`), and `vnsAlg_fin3_optimal`.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Helpers

/-- Monotonicity of bin count under non-strict inequality in the objective `objH`. -/
theorem length_le_of_objH_le {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    {S₁ S₂ : CBPPPacking inst} (h : objH inst S₁ ≤ objH inst S₂) :
    S₁.bins.length ≤ S₂.bins.length :=
  (lt_or_eq_of_le h).elim length_le_of_objH_lt fun heq ↦
    le_of_eq (by simpa [objH_def] using congrArg (fun x : ℕ ×ₗ List ℝ ↦ (ofLex x).1) heq)

private noncomputable def pickBest {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (S inc : CBPPPacking inst) : CBPPPacking inst := by
  classical exact if objH inst S < objH inst inc then S else inc

private lemma pickBest_le {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (S inc : CBPPPacking inst) :
    objH inst (pickBest inst S inc) ≤ objH inst S ∧
    objH inst (pickBest inst S inc) ≤ objH inst inc := by
  classical rw [pickBest]; split_ifs with h <;>
    [exact ⟨le_rfl, le_of_lt h⟩; exact ⟨le_of_not_gt h, le_rfl⟩]

private lemma pickBest_self {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : pickBest inst S S = S := by
  classical rw [pickBest]; split_ifs <;> rfl

private lemma pickBest_eq_left {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    {S inc : CBPPPacking inst} (h : objH inst S < objH inst inc) : pickBest inst S inc = S := by
  classical rw [pickBest]; split_ifs; rfl

end Helpers

section CanonicalSwapItem

variable {ι κ : Type*} [Fintype ι]

/-- Canonical Swap-Items order: non-decreasing weight, ties by non-decreasing residual capacity. -/
noncomputable def swapItemCanonicalOrder (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    List ι := by
  classical
  exact (Finset.univ : Finset ι).toList.mergeSort fun a b ↦
    decide (inst.weight a < inst.weight b ∨
      (inst.weight a = inst.weight b ∧ inst.resCap (binOf S a) ≤ inst.resCap (binOf S b)))

/-- Definitional formula for `swapItemCanonicalOrder`. -/
theorem swapItemCanonicalOrder_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    swapItemCanonicalOrder inst S = (by
      classical
      exact (Finset.univ : Finset ι).toList.mergeSort fun a b ↦
        decide (inst.weight a < inst.weight b ∨ (inst.weight a = inst.weight b ∧
          inst.resCap (binOf S a) ≤ inst.resCap (binOf S b)))) := by rw [swapItemCanonicalOrder]

/-- `swapItemCanonicalOrder` is a permutation of `Finset.univ.toList`. -/
theorem swapItemCanonicalOrder_perm (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (swapItemCanonicalOrder inst S).Perm (Finset.univ : Finset ι).toList := by
  classical rw [swapItemCanonicalOrder_def]; exact List.mergeSort_perm _ _

/-- `swapItemCanonicalOrder` is sorted by weight, breaking ties by non-decreasing residual cap. -/
theorem swapItemCanonicalOrder_pairwise (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (swapItemCanonicalOrder inst S).Pairwise fun a b ↦ inst.weight a < inst.weight b ∨
      (inst.weight a = inst.weight b ∧ inst.resCap (binOf S a) ≤ inst.resCap (binOf S b)) := by
  classical rw [swapItemCanonicalOrder_def]
  refine (List.pairwise_mergeSort ?_ ?_ _).imp fun h ↦ decide_eq_true_eq.mp h
  · intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨e1, r1⟩ <;> rcases hbc with h2 | ⟨e2, r2⟩ <;>
      [exact Or.inl (lt_trans h1 h2); exact Or.inl (e2 ▸ h1);
       exact Or.inl (e1 ▸ h2); exact Or.inr ⟨e1.trans e2, le_trans r1 r2⟩]
  · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (inst.weight a) (inst.weight b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total (inst.resCap (binOf S a)) (inst.resCap (binOf S b))).elim
        (fun hle ↦ Or.inl (Or.inr ⟨heq, hle⟩)) fun hge ↦ Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Best-improvement Swap-Items operator using `swapItemRun` on `swapItemCanonicalOrder`. -/
noncomputable def bestSwapItemPacking [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : CBPPPacking inst := by
  classical exact match swapItemRun inst S (swapItemCanonicalOrder inst S) with
    | none => S
    | some p => if h : IsValidSwap inst S p.1 p.2 then
        if objH inst (applySwap inst S p.1 p.2 h) < objH inst S then
          applySwap inst S p.1 p.2 h else S else S

/-- Definitional formula for `bestSwapItemPacking`. -/
theorem bestSwapItemPacking_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    bestSwapItemPacking inst S = (by
      classical exact match swapItemRun inst S (swapItemCanonicalOrder inst S) with
        | none => S
        | some p => if h : IsValidSwap inst S p.1 p.2 then
            if objH inst (applySwap inst S p.1 p.2 h) < objH inst S then
              applySwap inst S p.1 p.2 h else S else S) := by
  classical rw [bestSwapItemPacking]
  cases swapItemRun inst S (swapItemCanonicalOrder inst S) <;> simp only

/-- `bestSwapItemPacking` never worsens the objective `objH`. -/
theorem bestSwapItemPacking_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : objH inst (bestSwapItemPacking inst S) ≤ objH inst S := by
  classical rw [bestSwapItemPacking_def]
  cases swapItemRun inst S (swapItemCanonicalOrder inst S) with
  | none => exact le_rfl
  | some p => dsimp only; split_ifs with _ hlt <;> [exact le_of_lt hlt; exact le_rfl; exact le_rfl]

/-- Global neighborhood optimality of `bestSwapItemPacking` over all valid directed swaps. -/
theorem bestSwapItemPacking_localOpt [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : ∀ i j (h : IsValidSwap inst S i j),
      objH inst (bestSwapItemPacking inst S) ≤ objH inst (applySwap inst S i j h) := by
  classical intro i j h
  have hc := lemma_swap_correct (swapItemCanonicalOrder_perm inst S)
    (swapItemCanonicalOrder_pairwise inst S)
  rw [bestSwapItemPacking_def]
  cases hrun : swapItemRun inst S (swapItemCanonicalOrder inst S) with
  | none => exact le_of_not_gt fun hlt ↦
      hc.1.mp hrun i j ((isImprovingSwap_iff inst S i j).mpr ⟨h, hlt⟩)
  | some p => rcases p with ⟨i₀, j₀⟩; obtain ⟨_, _, hmin⟩ := hc.2 i₀ j₀ hrun
              dsimp only; split_ifs; exact hmin i j h

/-- `bestSwapItemPacking` strictly improves `objH` iff some valid directed swap improves `objH`. -/
theorem bestSwapItemPacking_improving [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    objH inst (bestSwapItemPacking inst S) < objH inst S ↔ ∃ i j, IsImprovingSwap inst S i j := by
  classical refine ⟨fun hlt ↦ ?_, fun ⟨i, j, himp⟩ ↦ ?_⟩
  · rw [bestSwapItemPacking_def] at hlt
    cases hrun : swapItemRun inst S (swapItemCanonicalOrder inst S) with
    | none => simp [hrun] at hlt
    | some p =>
      rcases p with ⟨i₀, j₀⟩
      obtain ⟨h₀, hlt₀, _⟩ := (lemma_swap_correct (swapItemCanonicalOrder_perm inst S)
        (swapItemCanonicalOrder_pairwise inst S)).2 i₀ j₀ hrun
      exact ⟨i₀, j₀, (isImprovingSwap_iff inst S i₀ j₀).mpr ⟨h₀, hlt₀⟩⟩
  · obtain ⟨h, hlt⟩ := (isImprovingSwap_iff inst S i j).mp himp
    exact lt_of_le_of_lt (bestSwapItemPacking_localOpt inst S i j h) hlt

end CanonicalSwapItem

section ShakeSubroutines

/-- Perturbation move in Shake Subroutine 1: move item `i` to bin `B`, or swap `i` and `j`. -/
inductive ShakeMove (ι : Type*)
  | move (i : ι) (B : Finset ι) | swap (i j : ι) deriving DecidableEq

/-- Items involved in a `ShakeMove` (removed from the candidate set `L`). -/
def shakeMoveItems {ι : Type*} [DecidableEq ι] : ShakeMove ι → Finset ι
  | .move i _ => {i} | .swap i j => {i, j}

@[simp] theorem shakeMoveItems_move {ι : Type*} [DecidableEq ι] (i : ι) (B : Finset ι) :
    shakeMoveItems (.move i B) = {i} := by rw [shakeMoveItems]

@[simp] theorem shakeMoveItems_swap {ι : Type*} [DecidableEq ι] (i j : ι) :
    shakeMoveItems (.swap i j) = {i, j} := by rw [shakeMoveItems]

variable {ι κ : Type*} [Fintype ι]

/-- Validity predicate for a Shake Subroutine 1 move in packing `S`. -/
def IsValidShakeMove [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    ShakeMove ι → Prop
  | .move i B => IsValidMoveItem inst S i B | .swap i j => IsValidSwapSym inst S i j

@[simp] theorem isValidShakeMove_move [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) (B : Finset ι) :
    IsValidShakeMove inst S (.move i B) ↔ IsValidMoveItem inst S i B := Iff.rfl

@[simp] theorem isValidShakeMove_swap [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j : ι) :
    IsValidShakeMove inst S (.swap i j) ↔ IsValidSwapSym inst S i j := Iff.rfl

/-- Execute a valid Shake Subroutine 1 move on `S`, returning a valid `CBPPPacking inst`. -/
noncomputable def applyShakeMove [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : (mv : ShakeMove ι) → IsValidShakeMove inst S mv → CBPPPacking inst
  | .move i B, h => applyMoveItem inst S i B h | .swap i j, h => applySwapSym inst S i j h

/-- Candidate list `M` of all valid Shake Subroutine 1 moves involving item `i`. -/
noncomputable def shakeSub1Candidates [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) : List (ShakeMove ι) :=
  (S.bins.filterMap fun B ↦ by
    classical exact if IsValidMoveItem inst S i B then some (.move i B) else none) ++
  ((Finset.univ : Finset ι).toList.filterMap fun j ↦ by
    classical exact if IsValidSwapSym inst S i j then some (.swap i j) else none)

/-- Exact membership characterization of `shakeSub1Candidates inst S i`. -/
theorem shakeSub1Candidates_mem_iff [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) (mv : ShakeMove ι) :
    mv ∈ shakeSub1Candidates inst S i ↔
      (∃ B, mv = .move i B ∧ IsValidMoveItem inst S i B) ∨
      (∃ j, mv = .swap i j ∧ IsValidSwapSym inst S i j) := by
  classical rw [shakeSub1Candidates, List.mem_append, List.mem_filterMap, List.mem_filterMap]
  refine ⟨?_, ?_⟩
  · rintro (⟨B, _, hmv⟩ | ⟨j, _, hmv⟩)
    · split_ifs at hmv with hv; exact Or.inl ⟨B, (Option.some.inj hmv).symm, hv⟩
    · split_ifs at hmv with hv; exact Or.inr ⟨j, (Option.some.inj hmv).symm, hv⟩
  · rintro (⟨B, rfl, hv⟩ | ⟨j, rfl, hv⟩) <;>
      [exact Or.inl ⟨B, ((isValidMoveItem_iff inst S i B).mp hv).1, by simp [hv]⟩;
       exact Or.inr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [hv]⟩]

/-- Every move in `shakeSub1Candidates inst S i` is valid. -/
theorem shakeSub1Candidates_valid [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {mv : ShakeMove ι}
    (hmv : mv ∈ shakeSub1Candidates inst S i) : IsValidShakeMove inst S mv := by
  rcases (shakeSub1Candidates_mem_iff inst S i mv).mp hmv with ⟨_, rfl, hv⟩ | ⟨_, rfl, hv⟩ <;>
    exact hv

private lemma mem_shakeMoveItems_of_mem_candidates [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {mv : ShakeMove ι}
    (hmv : mv ∈ shakeSub1Candidates inst S i) : i ∈ shakeMoveItems mv := by
  rcases (shakeSub1Candidates_mem_iff inst S i mv).mp hmv with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp

private lemma card_sdiff_lt_of_mem {α : Type*} [DecidableEq α] {L s : Finset α} {i : α}
    (hi : i ∈ L) (his : i ∈ s) : (L \ s).card < L.card :=
  lt_of_le_of_lt (Finset.card_le_card fun _ hx ↦ Finset.mem_erase.mpr
    ⟨fun e ↦ (Finset.mem_sdiff.mp hx).2 (e ▸ his), (Finset.mem_sdiff.mp hx).1⟩)
    (Finset.card_erase_lt_of_mem hi)

/-- Relational one-step transition of Shake Subroutine 1. -/
inductive ShakeSub1Step [DecidableEq ι] (inst : CBPPInstance ι κ) :
    (CBPPPacking inst × Finset ι × ℕ) → (CBPPPacking inst × Finset ι × ℕ) → Prop
  | move {S : CBPPPacking inst} {L : Finset ι} {moves : ℕ} {i : ι} {mv : ShakeMove ι}
      (hi : i ∈ L) (hm : moves < 20) (hmv : mv ∈ shakeSub1Candidates inst S i) :
      ShakeSub1Step inst (S, L, moves)
        (applyShakeMove inst S mv (shakeSub1Candidates_valid hmv),
          L \ shakeMoveItems mv, moves + 1)
  | skip {S : CBPPPacking inst} {L : Finset ι} {moves : ℕ} {i : ι}
      (hi : i ∈ L) (hm : moves < 20) (hempty : shakeSub1Candidates inst S i = []) :
      ShakeSub1Step inst (S, L, moves) (S, L.erase i, moves)

/-- Multi-step reachability relation for Shake Subroutine 1. -/
def ShakeSub1Reachable [DecidableEq ι] (inst : CBPPInstance ι κ)
    (p q : CBPPPacking inst × Finset ι × ℕ) : Prop := Relation.ReflTransGen (ShakeSub1Step inst) p q

/-- Every `ShakeSub1Step` strictly reduces `L.card`. -/
theorem shakeSub1Step_card_lt_of_rel [DecidableEq ι] {inst : CBPPInstance ι κ}
    {p q : CBPPPacking inst × Finset ι × ℕ} (h : ShakeSub1Step inst p q) :
    q.2.1.card < p.2.1.card := by
  cases h with
  | move hi _ hmv => exact card_sdiff_lt_of_mem hi (mem_shakeMoveItems_of_mem_candidates hmv)
  | skip hi _ _ => exact Finset.card_erase_lt_of_mem hi

/-- Every `ShakeSub1Reachable` trajectory preserves `moves ≤ 20`. -/
theorem shakeSub1Reachable_moves_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    {p q : CBPPPacking inst × Finset ι × ℕ} (h : ShakeSub1Reachable inst p q) :
    p.2.2 ≤ 20 → q.2.2 ≤ 20 := by
  induction h with
  | refl => exact id
  | tail _ hstep ih =>
    intro hp; have := ih hp; cases hstep with | move _ hm _ => exact hm | skip => exact this

section ShakeSub1Loop

variable [DecidableEq ι] (inst : CBPPInstance ι κ)
  (pickItem : CBPPPacking inst → Finset ι → Option ι)
  (pickMove : CBPPPacking inst → ι → List (ShakeMove ι) → Option (ShakeMove ι))

/-- Single step of Shake Subroutine 1 for item `i`, given selector `pickMove`. -/
noncomputable def shakeSub1Step (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) (i : ι) :
    CBPPPacking inst × Finset ι × ℕ :=
  let M := shakeSub1Candidates inst S i
  match pickMove S i M with
  | some mv => if hmv : mv ∈ M then
      (applyShakeMove inst S mv (shakeSub1Candidates_valid hmv), L \ shakeMoveItems mv, moves + 1)
    else (S, L.erase i, moves)
  | none => (S, L.erase i, moves)

/-- Definitional formula for `shakeSub1Step`. -/
theorem shakeSub1Step_def (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) (i : ι) :
    shakeSub1Step inst pickMove S L moves i =
      let M := shakeSub1Candidates inst S i
      match pickMove S i M with
      | some mv => if hmv : mv ∈ M then
          (applyShakeMove inst S mv (shakeSub1Candidates_valid hmv),
            L \ shakeMoveItems mv, moves + 1)
        else (S, L.erase i, moves)
      | none => (S, L.erase i, moves) := by
  rw [shakeSub1Step]; dsimp only; cases pickMove S i (shakeSub1Candidates inst S i) <;> simp only

/-- Every step of `shakeSub1Step` on `i ∈ L` strictly shrinks `L.card`. -/
theorem shakeSub1Step_card_lt (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) (i : ι)
    (hi : i ∈ L) : (shakeSub1Step inst pickMove S L moves i).2.1.card < L.card := by
  rw [shakeSub1Step_def]; dsimp only
  cases pickMove S i (shakeSub1Candidates inst S i) with
  | none => exact Finset.card_erase_lt_of_mem hi
  | some mv => dsimp only; split_ifs with hmv <;>
      [exact card_sdiff_lt_of_mem hi (mem_shakeMoveItems_of_mem_candidates hmv);
       exact Finset.card_erase_lt_of_mem hi]

/-- Bounded Shake Subroutine 1 loop with `20`-move cap and shrinking candidate set `L`. -/
noncomputable def shakeSub1Run (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) :
    CBPPPacking inst × Finset ι × ℕ :=
  if _h : moves < 20 ∧ L.Nonempty then
    match pickItem S L with
    | none => (S, L, moves)
    | some i => if _hi : i ∈ L then
        let next := shakeSub1Step inst pickMove S L moves i
        shakeSub1Run next.1 next.2.1 next.2.2
      else (S, L, moves)
  else (S, L, moves)
termination_by L.card
decreasing_by exact shakeSub1Step_card_lt inst pickMove S L moves i ‹_›

private lemma shakeSub1Run_aux : ∀ c (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ), L.card = c →
    (shakeSub1Run inst pickItem pickMove S L moves).2.1.card ≤ L.card ∧
    (moves ≤ 20 → (shakeSub1Run inst pickItem pickMove S L moves).2.2 ≤ 20) := by
  intro c; induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro S L moves hc; rw [shakeSub1Run]; split_ifs with hcond
    · cases pickItem S L with
      | none => exact ⟨le_rfl, id⟩
      | some i =>
        dsimp only; split_ifs with hi
        · let next := shakeSub1Step inst pickMove S L moves i
          have hlt := shakeSub1Step_card_lt inst pickMove S L moves i hi
          have hstep : next.2.2 ≤ moves + 1 := by
            dsimp only [next]; rw [shakeSub1Step_def]; dsimp only
            cases pickMove S i _ <;> [simp; (dsimp only; split_ifs <;> simp)]
          have hrec := ih _ (hc ▸ hlt) next.1 next.2.1 next.2.2 rfl
          exact ⟨hrec.1.trans (le_of_lt hlt), fun hm ↦ hrec.2 (by omega)⟩
        · exact ⟨le_rfl, id⟩
    · exact ⟨le_rfl, id⟩

/-- `shakeSub1Run` executes at most `20` moves whenever initially `moves ≤ 20`. -/
theorem shakeSub1Run_moves_le (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) (hm : moves ≤ 20) :
    (shakeSub1Run inst pickItem pickMove S L moves).2.2 ≤ 20 :=
  (shakeSub1Run_aux inst pickItem pickMove L.card S L moves rfl).2 hm

/-- `shakeSub1Run` never increases `L.card`. -/
theorem shakeSub1Run_card_le (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) :
    (shakeSub1Run inst pickItem pickMove S L moves).2.1.card ≤ L.card :=
  (shakeSub1Run_aux inst pickItem pickMove L.card S L moves rfl).1

/-- `shakeSub1Run` strictly decreases `L.card` when selecting `i ∈ L` below the `20`-move cap. -/
theorem shakeSub1Run_card_dec {S : CBPPPacking inst} {L : Finset ι} {moves : ℕ} {i : ι}
    (hm : moves < 20) (hne : L.Nonempty) (hpick : pickItem S L = some i) (hi : i ∈ L) :
    (shakeSub1Run inst pickItem pickMove S L moves).2.1.card < L.card := by
  rw [shakeSub1Run]; split_ifs with h1
  · rw [hpick]; dsimp only; split_ifs
    exact lt_of_le_of_lt (shakeSub1Run_card_le inst pickItem pickMove _ _ _)
      (shakeSub1Step_card_lt inst pickMove S L moves i hi)
  · exact False.elim (h1 ⟨hm, hne⟩)

/-- Soundness of `shakeSub1Run` relative to `ShakeSub1Reachable`. -/
theorem shakeSub1Run_reachable
    (hpick : ∀ (S : CBPPPacking inst) (i : ι), shakeSub1Candidates inst S i ≠ [] →
      ∃ mv ∈ shakeSub1Candidates inst S i, pickMove S i (shakeSub1Candidates inst S i) = some mv)
    (S : CBPPPacking inst) (L : Finset ι) (moves : ℕ) :
    ShakeSub1Reachable inst (S, L, moves) (shakeSub1Run inst pickItem pickMove S L moves) := by
  induction hcard : L.card using Nat.strong_induction_on generalizing S L moves with
  | _ c ih =>
    rw [shakeSub1Run]; split_ifs with hcond
    · cases pickItem S L with
      | none => exact Relation.ReflTransGen.refl
      | some i =>
        dsimp only; split_ifs with hi
        · have hstep : ShakeSub1Step inst (S, L, moves)
              (shakeSub1Step inst pickMove S L moves i) := by
            rw [shakeSub1Step_def]; dsimp only
            by_cases hem : shakeSub1Candidates inst S i = []
            · cases pickMove S i (shakeSub1Candidates inst S i) with
              | none => exact ShakeSub1Step.skip hi hcond.1 hem
              | some mv => dsimp only; split_ifs with hmem <;>
                  [exact absurd hmem (by simp [hem]); exact ShakeSub1Step.skip hi hcond.1 hem]
            · obtain ⟨mv, hmv, hpm⟩ := hpick S i hem
              rw [hpm]; dsimp only; split_ifs; exact ShakeSub1Step.move hi hcond.1 hmv
          exact Relation.ReflTransGen.head hstep
            (ih _ (hcard ▸ shakeSub1Step_card_lt inst pickMove S L moves i hi) _ _ _ rfl)
        · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.refl

end ShakeSub1Loop

private lemma bestFitFoldl_packInv_diff [DecidableEq ι] {inst : CBPPInstance ι κ} :
    ∀ (L : List ι) (bins : List (Finset ι)) (rem : Finset ι),
      L.Nodup → L.toFinset ⊆ rem → PackInv inst bins rem →
      PackInv inst (L.foldl (bestFitStep inst) bins) (rem \ L.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | a :: t, bins, rem, hnd, hsub, h => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ rem := hsub (List.mem_toFinset.mpr List.mem_cons_self)
    have ht : t.toFinset ⊆ rem.erase a := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun e ↦ hnd.1 (List.mem_toFinset.mp (e ▸ hx)),
        hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hx)))⟩
    have hrem : (rem.erase a) \ t.toFinset = rem \ (a :: t).toFinset := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons,
        not_or]; tauto
    simpa [List.foldl_cons, hrem] using bestFitFoldl_packInv_diff t (bestFitStep inst bins a)
      (rem.erase a) hnd.2 ht (bestFitStep_packInv h ha)

private lemma shakeSub2_packInv [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (B₁ B₂ : Finset ι) (ord : List ι) (h1 : B₁ ∈ S.bins) (h2 : B₂ ∈ S.bins)
    (hperm : ord.Perm (B₁ ∪ B₂).toList) :
    PackInv inst ((S.bins.erase B₁).erase B₂ ++ ord.foldl (bestFitStep inst) []) ∅ := by
  have hset : ord.toFinset = B₁ ∪ B₂ := by ext x; simp [hperm.mem_iff]
  have hrep : PackInv inst (ord.foldl (bestFitStep inst) []) (Finset.univ \ (B₁ ∪ B₂)) :=
    hset ▸ bestFitFoldl_packInv_diff ord [] Finset.univ
      (hperm.nodup_iff.mpr (Finset.nodup_toList _)) (Finset.subset_univ _) (packInv_empty inst)
  have hsub : ∀ C ∈ ord.foldl (bestFitStep inst) [], C ⊆ B₁ ∪ B₂ := fun C hC x hx ↦
    Classical.byContradiction fun hn ↦ Finset.disjoint_left.mp (hrep.2.2.1 C hC) hx
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hn⟩)
  have hother : ∀ B ∈ (S.bins.erase B₁).erase B₂, B ∈ S.bins ∧ B ≠ B₁ ∧ B ≠ B₂ := fun B hB ↦
    ⟨List.mem_of_mem_erase (List.mem_of_mem_erase hB),
      fun e ↦ S.nodup.not_mem_erase (e ▸ List.mem_of_mem_erase hB),
      fun e ↦ (S.nodup.erase B₁).not_mem_erase (e ▸ hB)⟩
  refine ⟨fun B hB ↦ (List.mem_append.mp hB).elim (fun o ↦ S.nonempty B (hother B o).1) (hrep.1 B),
    ?_, by simp, fun x _ ↦ ?_,
    fun B hB ↦ (List.mem_append.mp hB).elim (fun o ↦ S.valid B (hother B o).1) (hrep.2.2.2.2 B)⟩
  · rw [List.pairwise_append]
    refine ⟨S.pairwiseDisjoint.sublist (List.erase_sublist.trans List.erase_sublist),
      hrep.2.1, fun A hA C hC ↦ ?_⟩
    obtain ⟨hAm, hA1, hA2⟩ := hother A hA
    exact Finset.disjoint_of_subset_right (hsub C hC) (Finset.disjoint_union_right.mpr
      ⟨S.pairwiseDisjoint.forall hAm h1 hA1, S.pairwiseDisjoint.forall hAm h2 hA2⟩)
  · by_cases hx : x ∈ B₁ ∪ B₂
    · obtain ⟨B, hB, hxB⟩ := hrep.2.2.2.1 x (by simp [hx])
      exact ⟨B, List.mem_append.mpr (Or.inr hB), hxB⟩
    · obtain ⟨B, hB, hxB⟩ := S.cover x
      have hB1 : B ≠ B₁ := fun e ↦ hx (Finset.mem_union_left B₂ (e ▸ hxB))
      have hB2 : B ≠ B₂ := fun e ↦ hx (Finset.mem_union_right B₁ (e ▸ hxB))
      exact ⟨B, List.mem_append.mpr (Or.inl ((List.mem_erase_of_ne hB2).mpr
        ((List.mem_erase_of_ne hB1).mpr hB))), hxB⟩

/-- Shake Subroutine 2: removes distinct bins `B₁, B₂` and repacks `ord` via `bestFitStep`. -/
noncomputable def shakeSub2 [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (B₁ B₂ : Finset ι) (ord : List ι) : CBPPPacking inst := by
  classical exact if h : B₁ ∈ S.bins ∧ B₂ ∈ S.bins ∧ B₁ ≠ B₂ ∧ ord.Perm (B₁ ∪ B₂).toList then
    packInvToPacking (shakeSub2_packInv inst S B₁ B₂ ord h.1 h.2.1 h.2.2.2) else S

/-- Bin list formula for `shakeSub2` when its preconditions hold. -/
theorem shakeSub2_bins_eq [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {B₁ B₂ : Finset ι} {ord : List ι} (h1 : B₁ ∈ S.bins) (h2 : B₂ ∈ S.bins) (hne : B₁ ≠ B₂)
    (hperm : ord.Perm (B₁ ∪ B₂).toList) : (shakeSub2 inst S B₁ B₂ ord).bins =
      (S.bins.erase B₁).erase B₂ ++ ord.foldl (bestFitStep inst) [] := by
  classical rw [shakeSub2]; split_ifs with h <;> [rfl; exact False.elim (h ⟨h1, h2, hne, hperm⟩)]

/-- Bin-count bound for `shakeSub2` when its preconditions hold. -/
theorem shakeSub2_bins_length_le [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {B₁ B₂ : Finset ι} {ord : List ι} (h1 : B₁ ∈ S.bins) (h2 : B₂ ∈ S.bins) (hne : B₁ ≠ B₂)
    (hperm : ord.Perm (B₁ ∪ B₂).toList) :
    (shakeSub2 inst S B₁ B₂ ord).bins.length ≤ S.bins.length - 2 + (B₁ ∪ B₂).card := by
  have hfold : ∀ (L : List ι) (bins : List (Finset ι)),
      (L.foldl (bestFitStep inst) bins).length ≤ bins.length + L.length := fun L ↦ by
    induction L with
    | nil => intro bins; simp
    | cons a _ ih =>
      intro bins; have hstep : (bestFitStep inst bins a).length ≤ bins.length + 1 := by
        rw [bestFitStep_def]; cases bestFitBin inst bins a <;> simp [replaceBin_length]
      exact (ih _).trans (by simp; omega)
  have hlen_er : ((S.bins.erase B₁).erase B₂).length = S.bins.length - 2 := by
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne hne.symm).mpr h2),
      List.length_erase_of_mem h1]; omega
  have hord := hfold ord []; rw [List.length_nil, Nat.zero_add, hperm.length_eq,
    Finset.length_toList] at hord
  rw [shakeSub2_bins_eq inst S h1 h2 hne hperm, List.length_append, hlen_er]; omega

/-- Relational transition for Shake Subroutine 2. -/
def ShakeSub2Step [DecidableEq ι] (inst : CBPPInstance ι κ) (S S' : CBPPPacking inst) : Prop :=
  ∃ B₁ ∈ S.bins, ∃ B₂ ∈ S.bins, B₁ ≠ B₂ ∧
    ∃ ord : List ι, ord.Perm (B₁ ∪ B₂).toList ∧ S' = shakeSub2 inst S B₁ B₂ ord

/-- Relational reachability predicate characterizing valid outputs of `shakeAlg`. -/
def IsShakeReachable [DecidableEq ι] (inst : CBPPInstance ι κ) (S S' : CBPPPacking inst) : Prop :=
  (∃ L' moves', moves' ≤ 20 ∧ ShakeSub1Reachable inst (S, Finset.univ, 0) (S', L', moves')) ∨
  ShakeSub2Step inst S S'

section ShakeCombined
variable [DecidableEq ι] (inst : CBPPInstance ι κ)
  (pickItem : CBPPPacking inst → Finset ι → Option ι)
  (pickMove : CBPPPacking inst → ι → List (ShakeMove ι) → Option (ShakeMove ι))
  (pickBins : CBPPPacking inst → Finset ι × Finset ι × List ι)
  (useSub1 : CBPPPacking inst → Bool)

/-- Combined Shake Algorithm dispatching between Subroutine 1 and Subroutine 2. -/
noncomputable def shakeAlg (S : CBPPPacking inst) : CBPPPacking inst :=
  if useSub1 S then (shakeSub1Run inst pickItem pickMove S Finset.univ 0).1
  else let p := pickBins S; shakeSub2 inst S p.1 p.2.1 p.2.2

/-- Soundness of `shakeAlg` relative to `IsShakeReachable`. -/
theorem shakeAlg_reachable
    (hpick : ∀ (S : CBPPPacking inst) (i : ι), shakeSub1Candidates inst S i ≠ [] →
      ∃ mv ∈ shakeSub1Candidates inst S i, pickMove S i (shakeSub1Candidates inst S i) = some mv)
    (S : CBPPPacking inst) :
    IsShakeReachable inst S (shakeAlg inst pickItem pickMove pickBins useSub1 S) := by
  classical rw [shakeAlg]; split_ifs
  · exact Or.inl ⟨_, _, shakeSub1Run_moves_le inst pickItem pickMove S Finset.univ 0 (by omega),
      shakeSub1Run_reachable inst pickItem pickMove hpick S Finset.univ 0⟩
  · dsimp only; by_cases hp : (pickBins S).1 ∈ S.bins ∧ (pickBins S).2.1 ∈ S.bins ∧
        (pickBins S).1 ≠ (pickBins S).2.1 ∧
        (pickBins S).2.2.Perm ((pickBins S).1 ∪ (pickBins S).2.1).toList
    · exact Or.inr ⟨_, hp.1, _, hp.2.1, hp.2.2.1, _, hp.2.2.2, rfl⟩
    · rw [shakeSub2]; split_ifs; exact Or.inl ⟨Finset.univ, 0, by omega, Relation.ReflTransGen.refl⟩

end ShakeCombined

end ShakeSubroutines

section VndAndVns

variable {ι κ : Type*} [Fintype ι]

/-- Best-improvement neighborhood operator on feasible CBPP packings that never worsens `objH`. -/
structure NeighborhoodOp (inst : CBPPInstance ι κ) where
  /-- Apply one best-improvement pass to a feasible packing `S`. -/
  apply : CBPPPacking inst → CBPPPacking inst
  /-- Applying the operator never increases `objH`. -/
  noninc : ∀ S, objH inst (apply S) ≤ objH inst S

/-- All items of `ι` sorted in non-decreasing order of weight (for Swap-and-Move). -/
noncomputable def swapAndMoveWeightOrder (inst : CBPPInstance ι κ) : List ι := by
  classical
  exact (Finset.univ : Finset ι).toList.mergeSort fun a b ↦ decide (inst.weight a ≤ inst.weight b)

/-- `swapAndMoveWeightOrder inst` is a permutation of `Finset.univ.toList`. -/
theorem swapAndMoveWeightOrder_perm (inst : CBPPInstance ι κ) :
    (swapAndMoveWeightOrder inst).Perm (Finset.univ : Finset ι).toList := by
  classical rw [swapAndMoveWeightOrder]; exact List.mergeSort_perm _ _

/-- `swapAndMoveWeightOrder inst` is pairwise non-decreasing in weight. -/
theorem swapAndMoveWeightOrder_pairwise (inst : CBPPInstance ι κ) :
    (swapAndMoveWeightOrder inst).Pairwise fun a b ↦ inst.weight a ≤ inst.weight b := by
  classical rw [swapAndMoveWeightOrder]
  refine (List.pairwise_mergeSort ?_ ?_ _).imp fun h ↦ decide_eq_true_eq.mp h
  · intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
  · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

/-- Move-Item best-improvement neighborhood operator. -/
@[expose] noncomputable def moveItemOp [DecidableEq ι] (inst : CBPPInstance ι κ) :
    NeighborhoodOp inst := ⟨bestMoveItemPacking inst, bestMoveItemPacking_objH_le inst⟩

/-- Swap-Items best-improvement neighborhood operator. -/
@[expose] noncomputable def swapItemOp [DecidableEq ι] (inst : CBPPInstance ι κ) :
    NeighborhoodOp inst := ⟨bestSwapItemPacking inst, bestSwapItemPacking_objH_le inst⟩

/-- Swap-and-Move best-improvement neighborhood operator using `bestSwapAndMovePackingByColor`. -/
@[expose] noncomputable def swapAndMoveOp [DecidableEq ι] (inst : CBPPInstance ι κ) :
    NeighborhoodOp inst :=
  ⟨fun S ↦ bestSwapAndMovePackingByColor inst S (swapAndMoveWeightOrder inst),
   fun S ↦ bestSwapAndMovePackingByColor_objH_le inst S (swapAndMoveWeightOrder inst)⟩

/-- Move-Two-to-One best-improvement neighborhood operator. -/
@[expose] noncomputable def moveTwoToOneOp [DecidableEq ι] (inst : CBPPInstance ι κ) :
    NeighborhoodOp inst := ⟨bestMoveTwoToOnePacking inst, bestMoveTwoToOnePacking_objH_le inst⟩

/-- Canonical VNS ordering (`sn-article.tex:400-463, 517`): presentation and increasing-cost
order `[moveItemOp, swapItemOp, moveTwoToOneOp, swapAndMoveOp]` (note that the Section 6.2
overview sentence at `sn-article.tex:306` lists `Swap-and-Move` before `Move-Two-to-One`). -/
@[expose] noncomputable def vnsNeighborhoods [DecidableEq ι] (inst : CBPPInstance ι κ) :
    List (NeighborhoodOp inst) :=
  [moveItemOp inst, swapItemOp inst, moveTwoToOneOp inst, swapAndMoveOp inst]

/-- The canonical VNS neighborhood list has length `4`. -/
@[simp] theorem vnsNeighborhoods_length [DecidableEq ι] (inst : CBPPInstance ι κ) :
    (vnsNeighborhoods inst).length = 4 := rfl

/-- Characterization of the four neighborhood operators in `vnsNeighborhoods inst`. -/
theorem vnsNeighborhoods_order [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (vnsNeighborhoods inst)[0].apply S = bestMoveItemPacking inst S ∧
    (vnsNeighborhoods inst)[1].apply S = bestSwapItemPacking inst S ∧
    (vnsNeighborhoods inst)[2].apply S = bestMoveTwoToOnePacking inst S ∧
    (vnsNeighborhoods inst)[3].apply S =
      bestSwapAndMovePackingByColor inst S (swapAndMoveWeightOrder inst) := ⟨rfl, rfl, rfl, rfl⟩

/-- Outcome of running the inner Variable Neighborhood Descent loop (`vndLoop`). -/
structure VndOutcome (inst : CBPPInstance ι κ) where
  /-- Current packing upon exit. -/
  current : CBPPPacking inst
  /-- Best incumbent packing observed. -/
  incumbent : CBPPPacking inst
  /-- Neighborhood index `k` upon exit (`ops.length` when locally optimal over all of `ops`). -/
  finalIdx : ℕ
  /-- `true` iff stopped by step budget `fuel = 0` before `l1Bound` or exhausting `ops`. -/
  hitLimit : Bool

/-- Prefix local-optimality invariant: `S` is a local optimum over `{ops[0], …, ops[k - 1]}`. -/
def IsLocalOptPrefix (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))
    (k : ℕ) (S : CBPPPacking inst) : Prop :=
  ∀ (j : ℕ) (_hj : j < k) (hjo : j < ops.length), objH inst ((ops[j]'hjo).apply S) = objH inst S

@[simp] theorem isLocalOptPrefix_zero (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))
    (S : CBPPPacking inst) : IsLocalOptPrefix inst ops 0 S :=
  fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _)

section VndVnsLoops

variable (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))

/-- Inner Variable Neighborhood Descent (VND) loop. -/
noncomputable def vndLoop : ℕ → ℕ → CBPPPacking inst → CBPPPacking inst → VndOutcome inst
  | 0, k, S, inc => by
    classical
    exact ⟨S, pickBest inst S inc, k, ¬(S.bins.length = inst.l1Bound ∨ ops.length ≤ k)⟩
  | fuel + 1, k, S, inc => by
    classical
    exact if hstop : S.bins.length = inst.l1Bound ∨ ops.length ≤ k then
      ⟨S, pickBest inst S inc, k, false⟩
    else
      let S' := (ops[k]'(Nat.lt_of_not_ge fun h ↦ hstop (Or.inr h))).apply S
      if objH inst S' < objH inst S then
        vndLoop fuel 0 S' (pickBest inst S' (pickBest inst S inc))
      else vndLoop fuel (k + 1) S (pickBest inst S inc)

/-- Monotonicity of `vndLoop`: `out.current` and `out.incumbent` never worsen `objH`. -/
theorem vndLoop_objH_le : ∀ fuel k S inc, let out := vndLoop inst ops fuel k S inc
    objH inst out.current ≤ objH inst S ∧ objH inst out.incumbent ≤ objH inst inc ∧
    objH inst out.incumbent ≤ objH inst out.current
  | 0, k, S, inc => by
    classical
    rw [vndLoop]
    exact ⟨le_rfl, (pickBest_le inst S inc).2, (pickBest_le inst S inc).1⟩
  | fuel + 1, k, S, inc => by
    classical
    rw [vndLoop]; split_ifs with hstop
    · exact ⟨le_rfl, (pickBest_le inst S inc).2, (pickBest_le inst S inc).1⟩
    · dsimp only; split_ifs with hlt
      · have ih := vndLoop_objH_le fuel 0 ((ops[k]'(by omega)).apply S)
          (pickBest inst ((ops[k]'(by omega)).apply S) (pickBest inst S inc))
        exact ⟨le_trans ih.1 (le_of_lt hlt),
          le_trans ih.2.1 (le_trans (pickBest_le _ _ _).2 (pickBest_le _ _ _).2), ih.2.2⟩
      · have ih := vndLoop_objH_le fuel (k + 1) S (pickBest inst S inc)
        exact ⟨ih.1, le_trans ih.2.1 (pickBest_le inst S inc).2, ih.2.2⟩

/-- VND invariant: `IsLocalOptPrefix` holds on exit and clean exit gives `ops.length ≤ finalIdx`. -/
theorem vndLoop_invariant : ∀ fuel k S inc, IsLocalOptPrefix inst ops k S →
    let out := vndLoop inst ops fuel k S inc
    IsLocalOptPrefix inst ops out.finalIdx out.current ∧
    (out.hitLimit = false → out.current.bins.length ≠ inst.l1Bound → ops.length ≤ out.finalIdx)
  | 0, k, S, inc, hpre => by
    classical
    rw [vndLoop]; exact ⟨hpre, fun hlim hne ↦ by
      simp only [decide_eq_false_iff_not, not_not] at hlim; exact hlim.resolve_left hne⟩
  | fuel + 1, k, S, inc, hpre => by
    classical
    rw [vndLoop]; split_ifs with hstop
    · exact ⟨hpre, fun _ hne ↦ hstop.resolve_left hne⟩
    · dsimp only; split_ifs with hlt
      · exact vndLoop_invariant fuel 0 _ _ (isLocalOptPrefix_zero inst ops _)
      · refine vndLoop_invariant fuel (k + 1) S _ fun j hj hjo ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        exacts [hpre j hjk hjo, le_antisymm (ops[j].noninc S) (le_of_not_gt hlt)]

/-- Clean-termination local optimality of `vndLoop` over all operators in `ops`. -/
theorem vndLoop_localOpt (fuel : ℕ) (S inc : CBPPPacking inst) :
    let out := vndLoop inst ops fuel 0 S inc
    out.hitLimit = false → out.current.bins.length ≠ inst.l1Bound →
      ∀ op ∈ ops, objH inst (op.apply out.current) = objH inst out.current := by
  intro out hlim hne op hop
  obtain ⟨hpre, hlen⟩ := vndLoop_invariant inst ops fuel 0 S inc (isLocalOptPrefix_zero inst ops S)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hop
  exact hpre j (lt_of_lt_of_le hj (hlen hlim hne)) hj

/-- If `vndLoop` stops with `current.bins.length = l1Bound`, `incumbent` also hits `l1Bound`. -/
theorem vndLoop_incumbent_eq_l1Bound (fuel k : ℕ) (S inc : CBPPPacking inst)
    (hl1 : (vndLoop inst ops fuel k S inc).current.bins.length = inst.l1Bound) :
    (vndLoop inst ops fuel k S inc).incumbent.bins.length = inst.l1Bound := by
  have hle := length_le_of_objH_le (vndLoop_objH_le inst ops fuel k S inc).2.2
  have hge := inst.l1Bound_le_length (vndLoop inst ops fuel k S inc).incumbent; omega

/-- Outer VNS algorithm (`alg:VNS`): alternates VND and `shake`, returning the best incumbent. -/
noncomputable def vnsLoop (shake : CBPPPacking inst → CBPPPacking inst) :
    ℕ → ℕ → CBPPPacking inst → CBPPPacking inst → CBPPPacking inst
  | 0, _, S, inc => pickBest inst S inc
  | outerFuel + 1, innerFuel, S, inc =>
    let best := pickBest inst S inc
    if S.bins.length = inst.l1Bound then best
    else
      let res := vndLoop inst ops innerFuel 0 S best
      if res.hitLimit ∨ res.current.bins.length = inst.l1Bound then res.incumbent
      else vnsLoop shake outerFuel innerFuel (shake res.current) res.incumbent

/-- Objective monotonicity of `vnsLoop` relative to both `inc` and `S`. -/
theorem vnsLoop_objH_le (shake : CBPPPacking inst → CBPPPacking inst) :
    ∀ outerFuel innerFuel S inc,
      objH inst (vnsLoop inst ops shake outerFuel innerFuel S inc) ≤ objH inst inc ∧
      objH inst (vnsLoop inst ops shake outerFuel innerFuel S inc) ≤ objH inst S
  | 0, _, S, inc => ⟨(pickBest_le inst S inc).2, (pickBest_le inst S inc).1⟩
  | outerFuel + 1, innerFuel, S, inc => by
    rw [vnsLoop]; dsimp only
    have hvnd := (vndLoop_objH_le inst ops innerFuel 0 S (pickBest inst S inc)).2.1
    split_ifs with hl1 hstop
    · exact ⟨(pickBest_le inst S inc).2, (pickBest_le inst S inc).1⟩
    · exact ⟨le_trans hvnd (pickBest_le inst S inc).2,
        le_trans hvnd (pickBest_le inst S inc).1⟩
    · have ih := (vnsLoop_objH_le shake outerFuel innerFuel
        (shake (vndLoop inst ops innerFuel 0 S (pickBest inst S inc)).current)
        (vndLoop inst ops innerFuel 0 S (pickBest inst S inc)).incumbent).1
      exact ⟨le_trans ih (le_trans hvnd (pickBest_le inst S inc).2),
        le_trans ih (le_trans hvnd (pickBest_le inst S inc).1)⟩

/-- `vnsLoop` never increases the number of bins relative to `inc` or `S`. -/
theorem vnsLoop_bins_length_le (shake : CBPPPacking inst → CBPPPacking inst)
    (outerFuel innerFuel : ℕ) (S inc : CBPPPacking inst) :
    (vnsLoop inst ops shake outerFuel innerFuel S inc).bins.length ≤ inc.bins.length ∧
    (vnsLoop inst ops shake outerFuel innerFuel S inc).bins.length ≤ S.bins.length :=
  ⟨length_le_of_objH_le (vnsLoop_objH_le inst ops shake outerFuel innerFuel S inc).1,
   length_le_of_objH_le (vnsLoop_objH_le inst ops shake outerFuel innerFuel S inc).2⟩

end VndVnsLoops

/-- Full neighborhood optimality corollary for `vnsNeighborhoods inst` upon clean VND exit. -/
theorem vndLoop_vnsNeighborhoods_localOpt [DecidableEq ι] (inst : CBPPInstance ι κ)
    (fuel : ℕ) (S inc : CBPPPacking inst)
    (hlim : (vndLoop inst (vnsNeighborhoods inst) fuel 0 S inc).hitLimit = false)
    (hne : (vndLoop inst (vnsNeighborhoods inst) fuel 0 S inc).current.bins.length ≠
      inst.l1Bound) :
    let S' := (vndLoop inst (vnsNeighborhoods inst) fuel 0 S inc).current
    (∀ i B (h : IsValidMoveItem inst S' i B),
      objH inst S' ≤ objH inst (applyMoveItem inst S' i B h)) ∧
    (∀ i j (h : IsValidSwap inst S' i j), objH inst S' ≤ objH inst (applySwap inst S' i j h)) ∧
    ¬ (objH inst (bestSwapAndMovePackingByColor inst S' (swapAndMoveWeightOrder inst)) <
      objH inst S') ∧
    (∀ i j B (h : IsValidMoveTwoToOne inst S' i j B),
      objH inst S' ≤ objH inst (applyMoveTwoToOne inst S' i j B h)) := by
  have hall := vndLoop_localOpt inst (vnsNeighborhoods inst) fuel S inc hlim hne
  have hm0 : objH inst (bestMoveItemPacking inst _) = objH inst _ :=
    hall (moveItemOp inst) (by rw [vnsNeighborhoods]; simp)
  have hm1 : objH inst (bestSwapItemPacking inst _) = objH inst _ :=
    hall (swapItemOp inst) (by rw [vnsNeighborhoods]; simp)
  have hm2 : objH inst (bestSwapAndMovePackingByColor inst _ (swapAndMoveWeightOrder inst)) =
      objH inst _ := hall (swapAndMoveOp inst) (by rw [vnsNeighborhoods]; simp)
  have hm3 : objH inst (bestMoveTwoToOnePacking inst _) = objH inst _ :=
    hall (moveTwoToOneOp inst) (by rw [vnsNeighborhoods]; simp)
  exact ⟨fun i B h ↦ hm0 ▸ bestMoveItemPacking_localOpt inst _ i B h,
    fun i j h ↦ hm1 ▸ bestSwapItemPacking_localOpt inst _ i j h,
    fun hlt ↦ lt_irrefl _ (hm2 ▸ hlt), fun i j B h ↦ le_of_not_gt fun hlt ↦
      lt_irrefl _ (hm3 ▸ (moveTwoToOneFast_correct inst _).2.2.2.mpr ⟨i, j, B, h, hlt⟩)⟩

/-- Continuous lower bound `L₁` global optimality stopping theorem. -/
theorem packing_optimal_of_eq_l1Bound {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    (hl1 : S.bins.length = inst.l1Bound) : ∀ T : CBPPPacking inst, S.bins.length ≤ T.bins.length :=
  fun T ↦ hl1 ▸ inst.l1Bound_le_length T

/-- Convenience entry point for `alg:VNS` using `vnsNeighborhoods inst` starting from `init`. -/
noncomputable def vnsAlg [DecidableEq ι] (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (outerFuel innerFuel : ℕ) (init : CBPPPacking inst) : CBPPPacking inst :=
  vnsLoop inst (vnsNeighborhoods inst) shake outerFuel innerFuel init init

/-- `vnsAlg` never worsens the objective `objH` of the initial feasible packing. -/
theorem vnsAlg_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst) (outerFuel innerFuel : ℕ)
    (init : CBPPPacking inst) :
    objH inst (vnsAlg inst shake outerFuel innerFuel init) ≤ objH inst init :=
  (vnsLoop_objH_le inst (vnsNeighborhoods inst) shake outerFuel innerFuel init init).1

/-- `vnsAlg` never increases the number of bins relative to `init`. -/
theorem vnsAlg_bins_length_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst) (outerFuel innerFuel : ℕ)
    (init : CBPPPacking inst) :
    (vnsAlg inst shake outerFuel innerFuel init).bins.length ≤ init.bins.length :=
  (vnsLoop_bins_length_le inst (vnsNeighborhoods inst) shake outerFuel innerFuel init init).1

/-- Global optimality upon reaching `inst.l1Bound` in `vnsLoop`. -/
theorem vnsLoop_optimal_of_eq_l1Bound (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))
    (shake : CBPPPacking inst → CBPPPacking inst) (outerFuel innerFuel : ℕ)
    (S inc : CBPPPacking inst)
    (hl1 : (vnsLoop inst ops shake outerFuel innerFuel S inc).bins.length = inst.l1Bound) :
    ∀ T : CBPPPacking inst,
      (vnsLoop inst ops shake outerFuel innerFuel S inc).bins.length ≤ T.bins.length :=
  packing_optimal_of_eq_l1Bound hl1

end VndAndVns

section NonVacuityWitness

private def fin3Weights : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2

/-- Concrete 3-item CBPP instance (`W = 2`, distinct colors, weights `[1, 1, 2]`, `L₁ = 2`). -/
noncomputable def fin3Inst : CBPPInstance (Fin 3) ℕ where
  capacity := 2
  hcap := by norm_num
  weight := fin3Weights
  hweight_pos := fun i ↦ by fin_cases i <;> simp [fin3Weights]
  hweight_le := fun i ↦ by fin_cases i <;> simp [fin3Weights]
  color := fun i ↦ i.1

private lemma fin3_hasNonAdj (B : Finset (Fin 3)) : B.HasNonAdjColorPerm fin3Inst.color := by
  rw [Finset.hasNonAdjColorPerm_iff]; intro g
  have hle1 : (B.filter fun i ↦ fin3Inst.color i = g).card ≤ 1 := Finset.card_le_one.mpr
    fun a ha b hb ↦ Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hsub := Finset.card_le_card (Finset.filter_subset (fun i ↦ fin3Inst.color i = g) B)
  omega

/-- Initial 3-bin singleton packing `[{0}, {1}, {2}]` on `fin3Inst`. -/
noncomputable def fin3InitPacking : CBPPPacking fin3Inst where
  bins := [{(0 : Fin 3)}, {1}, {2}]
  nonempty := fun B hB ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> exact Finset.singleton_nonempty _
  pairwiseDisjoint := by decide
  cover := fun i ↦ by
    fin_cases i <;> [exact ⟨{0}, by simp, by simp⟩; exact ⟨{1}, by simp, by simp⟩;
      exact ⟨{2}, by simp, by simp⟩]
  valid := fun B hB ↦ by
    rw [CBPPInstance.isPattern_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;>
      exact ⟨by rw [Finset.sum_singleton]; norm_num [fin3Inst, fin3Weights], fin3_hasNonAdj _⟩

private lemma vndLoop_of_eq_l1Bound {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (ops : List (NeighborhoodOp inst)) (fuel k : ℕ) {S inc : CBPPPacking inst}
    (hl1 : S.bins.length = inst.l1Bound) :
    vndLoop inst ops fuel k S inc = ⟨S, pickBest inst S inc, k, false⟩ := by
  classical
  cases fuel with
  | zero => rw [vndLoop]; simp [hl1]
  | succ _ => rw [vndLoop]; split_ifs with h <;> [rfl; exact absurd (Or.inl hl1) h]

/-- Non-vacuity witness: on `fin3Inst` from `fin3InitPacking`, VNS reaches an optimal 2-bin
packing attaining `fin3Inst.l1Bound = 2` for any `outerFuel ≥ 1` and `innerFuel ≥ 1`. -/
theorem vnsAlg_fin3_optimal (shake : CBPPPacking fin3Inst → CBPPPacking fin3Inst)
    {outerFuel innerFuel : ℕ} (ho : 1 ≤ outerFuel) (hi : 1 ≤ innerFuel) :
    fin3Inst.l1Bound = 2 ∧
    (vnsAlg fin3Inst shake outerFuel innerFuel fin3InitPacking).bins.length = 2 ∧
    ∀ T : CBPPPacking fin3Inst,
      (vnsAlg fin3Inst shake outerFuel innerFuel fin3InitPacking).bins.length ≤ T.bins.length := by
  obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le' ho; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hl1 : fin3Inst.l1Bound = 2 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [CBPPInstance.l1Bound_def, hu, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h42 : (fin3Inst.weight 0 + (fin3Inst.weight 1 + fin3Inst.weight 2)) / fin3Inst.capacity =
        (2 : ℕ) := by norm_num [fin3Inst, fin3Weights]
    rw [h42, Nat.ceil_natCast]
  have hb : fin3InitPacking.bins = [{(0 : Fin 3)}, {1}, {2}] := rfl
  have hb0 : binOf fin3InitPacking 0 = {0} :=
    (eq_binOf_of_mem (by rw [hb]; simp) (by simp)).symm
  have hv : IsValidMoveItem fin3Inst fin3InitPacking 0 {1} := by
    rw [isValidMoveItem_iff]
    refine ⟨by rw [hb]; simp, by rw [hb0]; decide, ?_,
      (Finset.hasNonAdjColorPerm_insert_iff (fin3_hasNonAdj {1}) (by decide)).mp
        (fin3_hasNonAdj _), fin3_hasNonAdj _⟩
    rw [CBPPInstance.resCap_apply, Finset.sum_singleton]; norm_num [fin3Inst, fin3Weights]
  let S₁ := bestMoveItemPacking fin3Inst fin3InitPacking
  have hlen1 : S₁.bins.length = 2 := by
    have hle : S₁.bins.length ≤
        (applyMoveItem fin3Inst fin3InitPacking 0 {1} hv).bins.length :=
      length_le_of_objH_le (bestMoveItemPacking_localOpt fin3Inst fin3InitPacking 0 {1} hv)
    rw [applyMoveItem_bins_length, hb0] at hle; have hge := fin3Inst.l1Bound_le_length S₁
    simp only [Finset.card_singleton, ↓reduceIte, hb, List.length_cons, List.length_nil] at hle
    omega
  have hlt1 : objH fin3Inst S₁ < objH fin3Inst fin3InitPacking :=
    objH_lt_of_length_lt (by rw [hlen1, hb]; decide)
  have hvnd : vndLoop fin3Inst (vnsNeighborhoods fin3Inst) (n + 1) 0
      fin3InitPacking fin3InitPacking = ⟨S₁, S₁, 0, false⟩ := by
    classical
    rw [vndLoop]; split_ifs with hstop
    · rcases hstop with h | h <;> [rw [hl1, hb] at h; simp at h]; simp at h
    · dsimp only; split_ifs with hlt
      · change vndLoop fin3Inst (vnsNeighborhoods fin3Inst) n 0 S₁
          (pickBest fin3Inst S₁ (pickBest fin3Inst fin3InitPacking fin3InitPacking)) = _
        rw [pickBest_self, pickBest_eq_left hlt1,
          vndLoop_of_eq_l1Bound fin3Inst _ n 0 (hlen1.trans hl1.symm), pickBest_self]
      · exact False.elim (hlt hlt1)
  have hvns : vnsAlg fin3Inst shake (o + 1) (n + 1) fin3InitPacking = S₁ := by
    rw [vnsAlg, vnsLoop]; dsimp only; rw [pickBest_self]; split_ifs with h1 h2
    · rw [hl1, hb] at h1; simp at h1
    · rw [hvnd]
    · exact False.elim (h2 (Or.inr (by rw [hvnd]; exact hlen1.trans hl1.symm)))
  rw [hvns]; exact ⟨hl1, hlen1, packing_optimal_of_eq_l1Bound (hlen1.trans hl1.symm)⟩

end NonVacuityWitness

end Papers.arxiv_2310_04471

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarPSpace
public import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Hardness
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `PSPACE`-Hardness Reduction Gadget and DAG Combinators (Theorem 3)

Defines the constant `(q + 2)`-state DTMC gadget `hardDTMC`, the implication-free DAG chain
combinators (`pushNode`, `pushChain`, `PrefixOK`), and the polynomial-size `PCTL*(◇,□)` / `rPCTL*`
reduction `hardDAG`, `hwordToPCTLStar`, and `hwordToRPCTLStar` from fixed-alphabet digraph word
reconfiguration (`HWord`), together with base-node validity and satisfaction lemmas.

## Main definitions

* `Papers.arxiv_2306_05806.hardDTMC`
* `Papers.arxiv_2306_05806.hardDAGNonempty`, `Papers.arxiv_2306_05806.hardDAG`
* `Papers.arxiv_2306_05806.hwordToPCTLStar`, `Papers.arxiv_2306_05806.hwordToRPCTLStar`

## Main results

* `Papers.arxiv_2306_05806.hardDTMC_valid`
* `Papers.arxiv_2306_05806.hardDTMC_prob_pos_iff`
* `Papers.arxiv_2306_05806.hardBaseNodes_ok`, `Papers.arxiv_2306_05806.hardBaseNodes_sat`
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Cslib.Complexity.NCL
open scoped Papers.arxiv_2306_05806

/-! ### Constant `(q + 2)`-State DTMC Gadget with Absorbing `DONE` State -/

/-- Constant `(q + 2)`-state DTMC: states `0, ..., q - 1` represent alphabet symbols, state `q`
is the block delimiter `#` (initial state), and state `q + 1` is an absorbing sink `DONE`.
Every non-`DONE` state transitions uniformly with probability `1 / (q + 2)` to all states; `DONE`
self-loops with probability `1`. State `i` carries uniquely atomic proposition `i`. -/
@[expose] def hardDTMC (q : ℕ) : RatDTMC where
  numStates := q + 2
  init := q
  trans :=
    List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
      [List.replicate (q + 1) 0 ++ [1]]
  numAP := q + 2
  label := (List.range (q + 2)).map fun i => (List.range (q + 2)).map fun p => decide (p = i)

@[simp] theorem hardDTMC_numStates (q : ℕ) : (hardDTMC q).numStates = q + 2 := rfl
@[simp] theorem hardDTMC_init (q : ℕ) : (hardDTMC q).init = q := rfl
@[simp] theorem hardDTMC_numAP (q : ℕ) : (hardDTMC q).numAP = q + 2 := rfl

theorem hardDTMC_valid (q : ℕ) : (hardDTMC q).Valid := by
  have hq2 : (0 : ℚ) < (q + 2 : ℚ) := by positivity
  refine ⟨by simp [hardDTMC], by simp [hardDTMC], by simp [hardDTMC], ?_, ?_, ?_,
    by simp [hardDTMC], ?_⟩
  · intro r hr
    simp only [hardDTMC, List.mem_append, List.mem_replicate, List.mem_singleton] at hr
    rcases hr with ⟨_, rfl⟩ | rfl <;> simp [hardDTMC]
  · intro i hi j hj
    rw [RatDTMC.transEntry_eq_getD]
    simp only [hardDTMC] at hi hj ⊢
    by_cases hi1 : i < q + 1
    · have hrow : (List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
          [List.replicate (q + 1) 0 ++ [1]]).getD i [] =
          List.replicate (q + 2) (1 / (q + 2 : ℚ)) := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
      rw [hrow, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
      positivity
    · have hieq : i = q + 1 := by omega
      subst hieq
      have hrow : (List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
          [List.replicate (q + 1) 0 ++ [1]]).getD (q + 1) [] =
          List.replicate (q + 1) 0 ++ [1] := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
        simp
      rw [hrow]
      by_cases hj1 : j < q + 1
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
      · have hjeq : j = q + 1 := by omega
        subst hjeq
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
        simp
  · intro i hi
    simp only [hardDTMC] at hi ⊢
    by_cases hi1 : i < q + 1
    · have hentry : ∀ j : Fin (q + 2), (hardDTMC q).transEntry i j.1 = 1 / (q + 2 : ℚ) := by
        intro j
        have hj2 := j.2
        rw [RatDTMC.transEntry_eq_getD]
        unfold hardDTMC
        dsimp only
        have hrow : (List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
            [List.replicate (q + 1) 0 ++ [1]]).getD i [] =
            List.replicate (q + 2) (1 / (q + 2 : ℚ)) := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
        rw [hrow, List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
      have hsum : ∑ j : Fin (q + 2), (hardDTMC q).transEntry i j.1 =
          ∑ _j : Fin (q + 2), (1 / (q + 2 : ℚ)) :=
        Finset.sum_congr rfl fun j _ => hentry j
      change ∑ j : Fin (q + 2), (hardDTMC q).transEntry i j.1 = 1
      rw [hsum]
      simp [hq2.ne']
    · have hieq : i = q + 1 := by omega
      subst hieq
      have hentry : ∀ j : Fin (q + 2),
          (hardDTMC q).transEntry (q + 1) j.1 = if j.1 = q + 1 then 1 else 0 := by
        intro j
        have hj2 := j.2
        rw [RatDTMC.transEntry_eq_getD]
        unfold hardDTMC
        dsimp only
        have hrow : (List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
            [List.replicate (q + 1) 0 ++ [1]]).getD (q + 1) [] =
            List.replicate (q + 1) 0 ++ [1] := by
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
          simp
        rw [hrow]
        by_cases hj1 : j.1 < q + 1
        · have hne : j.1 ≠ q + 1 := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
          simp [hne]
        · have hjeq : j.1 = q + 1 := by omega
          rw [hjeq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
          simp
      have hsum : ∑ j : Fin (q + 2), (hardDTMC q).transEntry (q + 1) j.1 =
          ∑ j : Fin (q + 2), if j = Fin.last (q + 1) then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [hentry j]; simp [Fin.ext_iff]
      change ∑ j : Fin (q + 2), (hardDTMC q).transEntry (q + 1) j.1 = 1
      rw [hsum]
      simp
  · intro r hr
    simp only [hardDTMC, List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [hardDTMC]

theorem hardDTMC_trans_of_lt (q : ℕ) (s t : Fin (q + 2)) (hs : s.1 < q + 1) :
    ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).trans s t = 1 / ((q + 2 : ℕ) : ℝ) := by
  have hs2 := s.2
  have ht2 := t.2
  rw [RatDTMC.toNatDTMC_trans (hardDTMC q) (hardDTMC_valid q) s t, RatDTMC.transEntry_eq_getD]
  simp only [hardDTMC]
  have hrow : (List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
      [List.replicate (q + 1) 0 ++ [1]]).getD s.1 [] =
      List.replicate (q + 2) (1 / (q + 2 : ℚ)) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
  rw [hrow, List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
  push_cast; rfl

theorem hardDTMC_trans_done (q : ℕ) (t : Fin (q + 2)) :
    ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).trans (⟨q + 1, by omega⟩ : Fin (q + 2)) t =
      if t.1 = q + 1 then 1 else 0 := by
  have ht2 := t.2
  have hd : ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).trans
      (⟨q + 1, by omega⟩ : Fin (q + 2)) t = ((hardDTMC q).transEntry (q + 1) t.1 : ℝ) :=
    RatDTMC.toNatDTMC_trans (hardDTMC q) (hardDTMC_valid q) ⟨q + 1, by simp⟩ t
  rw [hd, RatDTMC.transEntry_eq_getD]
  simp only [hardDTMC]
  have hrow : (List.replicate (q + 1) (List.replicate (q + 2) (1 / (q + 2 : ℚ))) ++
      [List.replicate (q + 1) 0 ++ [1]]).getD (q + 1) [] =
      List.replicate (q + 1) 0 ++ [1] := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp
  rw [hrow]
  by_cases ht : t.1 < q + 1
  · have hne : t.1 ≠ q + 1 := by omega
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
    simp [hne]
  · have hteq : t.1 = q + 1 := by omega
    rw [hteq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp

theorem hardDTMC_label_iff (q : ℕ) (s : Fin (q + 2)) (p : ℕ) :
    p ∈ ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).label s ↔ p = s.1 := by
  rw [RatDTMC.toNatDTMC_label (hardDTMC q) (hardDTMC_valid q) s]
  simp only [RatDTMC.labelAt_eq_getD, hardDTMC, Set.mem_ofPred_eq]
  have hrow : ((List.range (q + 2)).map fun i =>
      (List.range (q + 2)).map fun p => decide (p = i)).getD s.1 [] =
      (List.range (q + 2)).map fun p => decide (p = s.1) := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hrow]
  constructor
  · rintro ⟨hp, hget⟩
    rw [List.getD_eq_getElem _ _ (by simp [hp])] at hget
    simpa using hget
  · rintro rfl
    refine ⟨s.2, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp

theorem hardDTMC_valid_done_absorbing (q : ℕ) {s₀ : Fin (q + 2)} {π : ℕ → Fin (q + 2)}
    (hval : π ∈ ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).ValidPaths s₀) {T : ℕ}
    (hT : π T = (⟨q + 1, by omega⟩ : Fin (q + 2))) :
    ∀ t ≥ T, π t = (⟨q + 1, by omega⟩ : Fin (q + 2)) := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => exact hT
  | succ d ih =>
    have hstep := hval.2 (T + d)
    have htr := hardDTMC_trans_done q (π (T + d + 1))
    rw [ih (by omega)] at hstep
    rw [htr] at hstep
    rw [show T + (d + 1) = T + d + 1 by omega]
    split_ifs at hstep with h
    · exact Fin.ext h
    · exact False.elim (lt_irrefl 0 hstep)

/-- **Positive Probability = Terminating Path Existence**: on `hardDTMC q`, any path formula `Φ`
that forces eventual arrival at `DONE` holds with positive probability from `#` iff there exists a
valid path from `#` satisfying `Φ`. -/
theorem hardDTMC_prob_pos_iff (q : ℕ) (Φ : PCTLStarPath ℕ)
    (hterm : ∀ π, Φ.Sat ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π →
      ∃ T : ℕ, π T = (⟨q + 1, by omega⟩ : Fin (q + 2))) :
    0 < ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).prob (⟨q, by omega⟩ : Fin (q + 2))
      {π | Φ.Sat ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π} ↔
    ∃ π ∈ ((hardDTMC q).toNatDTMC (hardDTMC_valid q)).ValidPaths (⟨q, by omega⟩ : Fin (q + 2)),
      Φ.Sat ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π := by
  let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
  let s_init : Fin (hardDTMC q).numStates := ⟨q, by simp [hardDTMC]⟩
  change 0 < M.prob s_init {π | Φ.Sat M π} ↔ ∃ π ∈ M.ValidPaths s_init, Φ.Sat M π
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hempty : {π | Φ.Sat M π} ∩ M.ValidPaths s_init = ∅ := by
      ext π
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hsat hval => hno π hval hsat
    rw [← M.prob_inter_validPaths, hempty, M.prob_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨π₀, hval₀, hsat₀⟩
    obtain ⟨T, hT⟩ := hterm π₀ hsat₀
    let σ : Fin (T + 1) → Fin (hardDTMC q).numStates := fun i => π₀ i.1
    have hsub : DTMC.Cylinder σ ∩ M.ValidPaths s_init ⊆ {π | Φ.Sat M π} := by
      intro π ⟨hcyl, hval⟩
      have heq : π = π₀ := by
        funext t
        by_cases ht : t ≤ T
        · exact hcyl ⟨t, by omega⟩
        · have h1 := hardDTMC_valid_done_absorbing q hval
            ((hcyl ⟨T, by omega⟩).trans hT) t (by omega)
          have h2 := hardDTMC_valid_done_absorbing q hval₀ hT t (by omega)
          exact h1.trans h2.symm
      rw [Set.mem_ofPred_eq, heq]
      exact hsat₀
    have hcyl_pos : 0 < M.prob s_init (DTMC.Cylinder σ) := by
      rw [M.prob_cylinder s_init σ]
      have hσ0 : σ 0 = s_init := hval₀.1
      rw [hσ0]
      simp only [↓reduceIte]
      exact Finset.prod_pos fun i _ => hval₀.2 i.1
    have hle : M.prob s_init (DTMC.Cylinder σ) ≤ M.prob s_init {π | Φ.Sat M π} := by
      rw [← M.prob_inter_validPaths s_init (DTMC.Cylinder σ)]
      exact M.prob_mono s_init hsub
    exact lt_of_lt_of_le hcyl_pos hle

/-! ### Implication-Free DAG Chain Combinators -/

/-- Whether a DAG node is implication-free (no `stateImp` or `pathImp`). -/
@[expose] def StarDAGNode.ImpFree : StarDAGNode → Prop
  | .stateImp _ _ | .pathImp _ _ => False
  | _ => True

theorem unfold_impFree_of_all {nodes : List StarDAGNode}
    (himp : ∀ nd ∈ nodes, nd.ImpFree) :
    ∀ k, (PCTLStarDAG.unfoldState nodes k).ImplicationFree ∧
         (PCTLStarDAG.unfoldPath nodes k).ImplicationFree := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hnd_imp : (nodes.getD k (.stateAtom 0)).ImpFree := by
      by_cases hk : k < nodes.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact himp _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)]
        trivial
    constructor
    · rw [PCTLStarDAG.unfoldState]
      cases hnd : nodes.getD k (.stateAtom 0) with
      | stateAtom _ => dsimp only; trivial
      | stateNeg i =>
        dsimp only; split_ifs with h
        · exact (ih i h).1
        · trivial
      | stateAnd i j | stateOr i j =>
        dsimp only; split_ifs with h
        · exact ⟨(ih i h.1).1, (ih j h.2).1⟩
        · trivial
      | stateImp _ _ => rw [hnd] at hnd_imp; exact False.elim hnd_imp
      | stateProb _ _ i =>
        dsimp only; split_ifs with h
        · exact (ih i h).2
        · trivial
      | _ => dsimp only; trivial
    · rw [PCTLStarDAG.unfoldPath]
      cases hnd : nodes.getD k (.stateAtom 0) with
      | pathOfState i =>
        dsimp only; split_ifs with h
        · exact (ih i h).1
        · trivial
      | pathNeg i | pathNext i | pathEventually i | pathAlways i =>
        dsimp only; split_ifs with h
        · exact (ih i h).2
        · trivial
      | pathAnd i j | pathOr i j =>
        dsimp only; split_ifs with h
        · exact ⟨(ih i h.1).2, (ih j h.2).2⟩
        · trivial
      | pathImp _ _ => rw [hnd] at hnd_imp; exact False.elim hnd_imp
      | _ => dsimp only; trivial

/-- Linear chain of binary DAG nodes (`pathAnd` or `pathOr`) starting at index `base` with initial
accumulator `init` and operands `xs`. -/
@[expose] def chainFrom (op : ℕ → ℕ → StarDAGNode) (base init : ℕ) (xs : List ℕ) :
    List StarDAGNode :=
  (List.range xs.length).map fun i => op (if i = 0 then init else base + i - 1) (xs.getD i 0)

/-- Root index of the chain produced by `chainFrom op base init xs`. -/
@[expose] def chainRoot (base init : ℕ) (xs : List ℕ) : ℕ :=
  if xs.length = 0 then init else base + xs.length - 1

/-- Append a single node to a `(nodes, _)` DAG builder state, returning
`(nodes ++ [nd], nodes.length)`. -/
@[expose] def pushNode (nodes : List StarDAGNode) (nd : StarDAGNode) : List StarDAGNode × ℕ :=
  (nodes ++ [nd], nodes.length)

/-- Append a `chainFrom` block to `nodes`, returning `(nodes ++ chain, chainRoot)`. -/
@[expose] def pushChain (nodes : List StarDAGNode) (op : ℕ → ℕ → StarDAGNode) (init : ℕ)
    (xs : List ℕ) : List StarDAGNode × ℕ :=
  (nodes ++ chainFrom op nodes.length init xs, chainRoot nodes.length init xs)

theorem chainFrom_eq (op : ℕ → ℕ → StarDAGNode) (base init : ℕ) (xs : List ℕ) :
    chainFrom op base init xs =
      (List.range xs.length).map fun i => op (if i = 0 then init else base + i - 1) (xs.getD i 0) :=
  rfl

theorem chainRoot_eq (base init : ℕ) (xs : List ℕ) :
    chainRoot base init xs = if xs.length = 0 then init else base + xs.length - 1 := rfl

@[simp] theorem pushNode_fst (nodes : List StarDAGNode) (nd : StarDAGNode) :
    (pushNode nodes nd).1 = nodes ++ [nd] := rfl

@[simp] theorem pushNode_snd (nodes : List StarDAGNode) (nd : StarDAGNode) :
    (pushNode nodes nd).2 = nodes.length := rfl

@[simp] theorem pushChain_fst (nodes : List StarDAGNode) (op : ℕ → ℕ → StarDAGNode) (init : ℕ)
    (xs : List ℕ) :
    (pushChain nodes op init xs).1 = nodes ++ chainFrom op nodes.length init xs := rfl

@[simp] theorem pushChain_snd (nodes : List StarDAGNode) (op : ℕ → ℕ → StarDAGNode) (init : ℕ)
    (xs : List ℕ) :
    (pushChain nodes op init xs).2 = chainRoot nodes.length init xs := rfl

theorem unfold_prefix_eq {nodes ext : List StarDAGNode} :
    ∀ k < nodes.length,
      PCTLStarDAG.unfoldState (nodes ++ ext) k = PCTLStarDAG.unfoldState nodes k ∧
      PCTLStarDAG.unfoldPath (nodes ++ ext) k = PCTLStarDAG.unfoldPath nodes k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hget : (nodes ++ ext).getD k (.stateAtom 0) = nodes.getD k (.stateAtom 0) := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
        List.getD_eq_getElem _ _ hk]
    constructor
    · rw [PCTLStarDAG.unfoldState, PCTLStarDAG.unfoldState, hget]
      cases nodes.getD k (.stateAtom 0) with
      | stateNeg i =>
        dsimp only; split_ifs with h <;> [exact congrArg _ (ih i h (lt_trans h hk)).1; rfl]
      | stateAnd i j | stateOr i j | stateImp i j =>
        dsimp only; split_ifs with h
        · rw [(ih i h.1 (lt_trans h.1 hk)).1, (ih j h.2 (lt_trans h.2 hk)).1]
        · rfl
      | stateProb _ _ i =>
        dsimp only; split_ifs with h <;> [exact congrArg _ (ih i h (lt_trans h hk)).2; rfl]
      | _ => rfl
    · rw [PCTLStarDAG.unfoldPath, PCTLStarDAG.unfoldPath, hget]
      cases nodes.getD k (.stateAtom 0) with
      | pathOfState i =>
        dsimp only; split_ifs with h <;> [exact congrArg _ (ih i h (lt_trans h hk)).1; rfl]
      | pathNeg i | pathNext i | pathEventually i | pathAlways i =>
        dsimp only; split_ifs with h <;> [exact congrArg _ (ih i h (lt_trans h hk)).2; rfl]
      | pathAnd i j | pathOr i j | pathImp i j =>
        dsimp only; split_ifs with h
        · rw [(ih i h.1 (lt_trans h.1 hk)).2, (ih j h.2 (lt_trans h.2 hk)).2]
        · rfl
      | _ => rfl

/-- Well-formedness invariant on a DAG prefix `nodes`: every node is valid and implication-free. -/
@[expose] def PrefixOK (numAP : ℕ) (nodes : List StarDAGNode) : Prop :=
  (∀ k (hk : k < nodes.length), (nodes[k]).ValidAt nodes numAP k) ∧
  (∀ nd ∈ nodes, nd.ImpFree)

theorem validAt_append_right {nodes ext : List StarDAGNode} {numAP k : ℕ}
    {nd : StarDAGNode} (hk : k < nodes.length) (hv : nd.ValidAt nodes numAP k) :
    nd.ValidAt (nodes ++ ext) numAP k := by
  have hget : ∀ i < k, (nodes ++ ext).getD i (.stateAtom 0) = nodes.getD i (.stateAtom 0) :=
    fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (lt_trans hi hk),
        List.getD_eq_getElem _ _ (lt_trans hi hk)]
  cases nd with
  | stateAtom _ => exact hv
  | stateNeg i | pathOfState i | pathNeg i | pathNext i | pathEventually i | pathAlways i =>
    exact ⟨hv.1, by rw [hget i hv.1]; exact hv.2⟩
  | stateAnd i j | stateOr i j | stateImp i j | pathAnd i j | pathOr i j | pathImp i j =>
    exact ⟨hv.1, hv.2.1, by rw [hget i hv.1]; exact hv.2.2.1, by rw [hget j hv.2.1]; exact hv.2.2.2⟩
  | stateProb _ _ i =>
    exact ⟨hv.1, hv.2.1, hv.2.2.1, by rw [hget i hv.2.2.1]; exact hv.2.2.2⟩

theorem prefixOK_pushNode {numAP : ℕ} {nodes : List StarDAGNode} (h : PrefixOK numAP nodes)
    {nd : StarDAGNode} (hv : nd.ValidAt nodes numAP nodes.length) (himp : nd.ImpFree) :
    PrefixOK numAP (pushNode nodes nd).1 := by
  refine ⟨fun k hk => ?_, fun x hx => ?_⟩
  · simp only [pushNode, List.length_append, List.length_singleton] at hk ⊢
    by_cases hkn : k < nodes.length
    · rw [List.getElem_append_left hkn]
      exact validAt_append_right hkn (h.1 k hkn)
    · have hkeq : k = nodes.length := by omega
      subst hkeq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hget : ∀ i < nodes.length,
          (nodes ++ [nd]).getD i (.stateAtom 0) = nodes.getD i (.stateAtom 0) := fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
          List.getD_eq_getElem _ _ hi]
      cases nd with
      | stateAtom _ => exact hv
      | stateNeg i | pathOfState i | pathNeg i | pathNext i | pathEventually i | pathAlways i =>
        exact ⟨hv.1, by rw [hget i hv.1]; exact hv.2⟩
      | stateAnd i j | stateOr i j | stateImp i j | pathAnd i j | pathOr i j | pathImp i j =>
        exact ⟨hv.1, hv.2.1, by rw [hget i hv.1]; exact hv.2.2.1,
          by rw [hget j hv.2.1]; exact hv.2.2.2⟩
      | stateProb _ _ i =>
        exact ⟨hv.1, hv.2.1, hv.2.2.1, by rw [hget i hv.2.2.1]; exact hv.2.2.2⟩
  · simp only [pushNode, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.2 x hx
    · exact himp

theorem prefixOK_pushChain_and {numAP : ℕ} {nodes : List StarDAGNode}
    (h : PrefixOK numAP nodes) {init : ℕ} (hinit_lt : init < nodes.length)
    (hinit_path : (nodes.getD init (.stateAtom 0)).isState = false)
    {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x < nodes.length ∧ (nodes.getD x (.stateAtom 0)).isState = false) :
    PrefixOK numAP (pushChain nodes StarDAGNode.pathAnd init xs).1 ∧
    (pushChain nodes StarDAGNode.pathAnd init xs).2 <
      (pushChain nodes StarDAGNode.pathAnd init xs).1.length ∧
    ((pushChain nodes StarDAGNode.pathAnd init xs).1.getD
      (pushChain nodes StarDAGNode.pathAnd init xs).2 (.stateAtom 0)).isState = false := by
  set base := nodes.length
  set ch := chainFrom StarDAGNode.pathAnd base init xs
  have hch_len : ch.length = xs.length := by simp [ch, chainFrom]
  have hget_old : ∀ i < base, (nodes ++ ch).getD i (.stateAtom 0) = nodes.getD i (.stateAtom 0) :=
    fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
  have hget_ch : ∀ i (hi : i < xs.length),
      (nodes ++ ch).getD (base + i) (.stateAtom 0) =
        .pathAnd (if i = 0 then init else base + i - 1) (xs.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [hch_len]; omega),
      List.getElem_append_right (by omega)]
    simp [ch, chainFrom, base, hi]
  refine ⟨⟨fun k hk => ?_, fun nd hnd => ?_⟩, ?_, ?_⟩
  · change ((nodes ++ ch)[k]'(by simpa [pushChain] using hk)).ValidAt (nodes ++ ch) numAP k
    simp only [pushChain, List.length_append,
      show chainFrom StarDAGNode.pathAnd nodes.length init xs = ch from rfl, hch_len] at hk
    by_cases hkb : k < base
    · rw [List.getElem_append_left hkb]
      exact validAt_append_right hkb (h.1 k hkb)
    · let i := k - base
      have hi : i < xs.length := by omega
      rw [List.getElem_append_right (by omega)]
      have helem : ch[k - nodes.length]'(by omega) =
          .pathAnd (if i = 0 then init else base + i - 1) (xs.getD i 0) := by
        have hidx : k - nodes.length = i := rfl
        simp [hidx, ch, chainFrom, hi]
      rw [helem]
      rw [StarDAGNode.validAt_pathAnd]
      have hxi : xs.getD i 0 ∈ xs := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨hxi_lt, hxi_p⟩ := hxs _ hxi
      refine ⟨by split_ifs <;> omega, by omega, ?_, by rw [hget_old _ hxi_lt]; exact hxi_p⟩
      split_ifs with hi0
      · rw [hget_old init hinit_lt]; exact hinit_path
      · have hprev_eq : base + i - 1 = base + (i - 1) := by omega
        rw [hprev_eq, hget_ch (i - 1) (by omega)]
        rfl
  · simp only [pushChain, List.mem_append, chainFrom, List.mem_map, List.mem_range] at hnd
    rcases hnd with hnd | ⟨_, _, rfl⟩
    · exact h.2 nd hnd
    · trivial
  · simp only [pushChain, chainRoot, List.length_append,
      show chainFrom StarDAGNode.pathAnd nodes.length init xs = ch from rfl, hch_len]
    split_ifs <;> omega
  · simp only [pushChain, chainRoot,
      show chainFrom StarDAGNode.pathAnd nodes.length init xs = ch from rfl]
    split_ifs with h0
    · rw [hget_old init hinit_lt]; exact hinit_path
    · have : base + xs.length - 1 = base + (xs.length - 1) := by omega
      rw [this, hget_ch (xs.length - 1) (by omega)]
      rfl

theorem prefixOK_pushChain_or {numAP : ℕ} {nodes : List StarDAGNode}
    (h : PrefixOK numAP nodes) {init : ℕ} (hinit_lt : init < nodes.length)
    (hinit_path : (nodes.getD init (.stateAtom 0)).isState = false)
    {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x < nodes.length ∧ (nodes.getD x (.stateAtom 0)).isState = false) :
    PrefixOK numAP (pushChain nodes StarDAGNode.pathOr init xs).1 ∧
    (pushChain nodes StarDAGNode.pathOr init xs).2 <
      (pushChain nodes StarDAGNode.pathOr init xs).1.length ∧
    ((pushChain nodes StarDAGNode.pathOr init xs).1.getD
      (pushChain nodes StarDAGNode.pathOr init xs).2 (.stateAtom 0)).isState = false := by
  set base := nodes.length
  set ch := chainFrom StarDAGNode.pathOr base init xs
  have hch_len : ch.length = xs.length := by simp [ch, chainFrom]
  have hget_old : ∀ i < base, (nodes ++ ch).getD i (.stateAtom 0) = nodes.getD i (.stateAtom 0) :=
    fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
  have hget_ch : ∀ i (hi : i < xs.length),
      (nodes ++ ch).getD (base + i) (.stateAtom 0) =
        .pathOr (if i = 0 then init else base + i - 1) (xs.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [hch_len]; omega),
      List.getElem_append_right (by omega)]
    simp [ch, chainFrom, base, hi]
  refine ⟨⟨fun k hk => ?_, fun nd hnd => ?_⟩, ?_, ?_⟩
  · change ((nodes ++ ch)[k]'(by simpa [pushChain] using hk)).ValidAt (nodes ++ ch) numAP k
    simp only [pushChain, List.length_append,
      show chainFrom StarDAGNode.pathOr nodes.length init xs = ch from rfl, hch_len] at hk
    by_cases hkb : k < base
    · rw [List.getElem_append_left hkb]
      exact validAt_append_right hkb (h.1 k hkb)
    · let i := k - base
      have hi : i < xs.length := by omega
      rw [List.getElem_append_right (by omega)]
      have helem : ch[k - nodes.length]'(by omega) =
          .pathOr (if i = 0 then init else base + i - 1) (xs.getD i 0) := by
        have hidx : k - nodes.length = i := rfl
        simp [hidx, ch, chainFrom, hi]
      rw [helem]
      rw [StarDAGNode.validAt_pathOr]
      have hxi : xs.getD i 0 ∈ xs := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨hxi_lt, hxi_p⟩ := hxs _ hxi
      refine ⟨by split_ifs <;> omega, by omega, ?_, by rw [hget_old _ hxi_lt]; exact hxi_p⟩
      split_ifs with hi0
      · rw [hget_old init hinit_lt]; exact hinit_path
      · have hprev_eq : base + i - 1 = base + (i - 1) := by omega
        rw [hprev_eq, hget_ch (i - 1) (by omega)]
        rfl
  · simp only [pushChain, List.mem_append, chainFrom, List.mem_map, List.mem_range] at hnd
    rcases hnd with hnd | ⟨_, _, rfl⟩
    · exact h.2 nd hnd
    · trivial
  · simp only [pushChain, chainRoot, List.length_append,
      show chainFrom StarDAGNode.pathOr nodes.length init xs = ch from rfl, hch_len]
    split_ifs <;> omega
  · simp only [pushChain, chainRoot,
      show chainFrom StarDAGNode.pathOr nodes.length init xs = ch from rfl]
    split_ifs with h0
    · rw [hget_old init hinit_lt]; exact hinit_path
    · have : base + xs.length - 1 = base + (xs.length - 1) := by omega
      rw [this, hget_ch (xs.length - 1) (by omega)]
      rfl

theorem sat_pushChain_and {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (M : DTMC S ℕ) (π : ℕ → S)
    {nodes : List StarDAGNode} {init : ℕ} (hinit : init < nodes.length)
    {xs : List ℕ} (hxs : ∀ x ∈ xs, x < nodes.length) :
    let out := pushChain nodes StarDAGNode.pathAnd init xs
    (PCTLStarDAG.unfoldPath out.1 out.2).Sat M π ↔
      (PCTLStarDAG.unfoldPath nodes init).Sat M π ∧
      ∀ x ∈ xs, (PCTLStarDAG.unfoldPath nodes x).Sat M π := by
  set base := nodes.length
  set ch := chainFrom StarDAGNode.pathAnd base init xs
  have hch_len : ch.length = xs.length := by simp [ch, chainFrom]
  have hpref : ∀ idx < base, PCTLStarDAG.unfoldPath (nodes ++ ch) idx =
      PCTLStarDAG.unfoldPath nodes idx := fun idx hi => (unfold_prefix_eq idx hi).2
  have hget_ch : ∀ i (hi : i < xs.length),
      (nodes ++ ch).getD (base + i) (.stateAtom 0) =
        .pathAnd (if i = 0 then init else base + i - 1) (xs.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [hch_len]; omega),
      List.getElem_append_right (by omega)]
    simp [ch, chainFrom, base, hi]
  have hstep : ∀ i (hi : i < xs.length),
      (PCTLStarDAG.unfoldPath (nodes ++ ch) (base + i)).Sat M π ↔
        (PCTLStarDAG.unfoldPath nodes init).Sat M π ∧
        ∀ j (hj : j ≤ i), (PCTLStarDAG.unfoldPath nodes (xs[j]'(by omega))).Sat M π := by
    intro i hi
    induction i with
    | zero =>
      rw [PCTLStarDAG.unfoldPath, hget_ch 0 hi, List.getD_eq_getElem _ _ hi]
      dsimp only
      have h0_lt : xs[0] < base := hxs _ (List.getElem_mem hi)
      have hcond : init < base + 0 ∧ xs[0] < base + 0 := by omega
      simp only [↓reduceIte, hcond, and_self, ↓reduceDIte, PCTLStarPath.Sat, hpref init hinit,
        hpref _ h0_lt]
      refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h => h 0 le_rfl⟩
      have : j = 0 := by omega
      subst this; exact h
    | succ i ih =>
      rw [PCTLStarDAG.unfoldPath, hget_ch (i + 1) hi, List.getD_eq_getElem _ _ hi]
      dsimp only
      have hxi_lt : xs[i + 1] < base := hxs _ (List.getElem_mem hi)
      have hne0 : i + 1 ≠ 0 := by omega
      have hprev : base + (i + 1) - 1 = base + i := by omega
      have hcond : base + i < base + (i + 1) ∧ xs[i + 1] < base + (i + 1) := by omega
      simp only [hne0, ↓reduceIte, hprev, hcond, and_self, ↓reduceDIte, PCTLStarPath.Sat,
        hpref _ hxi_lt]
      rw [ih (by omega)]
      constructor
      · rintro ⟨⟨hi0, hall⟩, hlast⟩
        refine ⟨hi0, fun j hj => ?_⟩
        by_cases hji : j ≤ i
        · exact hall j hji
        · have : j = i + 1 := by omega
          subst this; exact hlast
      · rintro ⟨hi0, hall⟩
        exact ⟨⟨hi0, fun j hj => hall j (by omega)⟩, hall (i + 1) le_rfl⟩
  dsimp only [pushChain, chainRoot]
  split_ifs with h0
  · have hnil : xs = [] := List.length_eq_zero_iff.mp h0
    subst hnil
    simp [chainFrom]
  · have hpos : 0 < xs.length := Nat.pos_of_ne_zero h0
    have hrew : base + xs.length - 1 = base + (xs.length - 1) := by omega
    rw [hrew, hstep (xs.length - 1) (by omega)]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact h j (by omega)
    · intro h j hj
      exact h _ (List.getElem_mem (by omega))

theorem sat_pushChain_or {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (M : DTMC S ℕ) (π : ℕ → S)
    {nodes : List StarDAGNode} {init : ℕ} (hinit : init < nodes.length)
    {xs : List ℕ} (hxs : ∀ x ∈ xs, x < nodes.length) :
    let out := pushChain nodes StarDAGNode.pathOr init xs
    (PCTLStarDAG.unfoldPath out.1 out.2).Sat M π ↔
      (PCTLStarDAG.unfoldPath nodes init).Sat M π ∨
      ∃ x ∈ xs, (PCTLStarDAG.unfoldPath nodes x).Sat M π := by
  set base := nodes.length
  set ch := chainFrom StarDAGNode.pathOr base init xs
  have hch_len : ch.length = xs.length := by simp [ch, chainFrom]
  have hpref : ∀ idx < base, PCTLStarDAG.unfoldPath (nodes ++ ch) idx =
      PCTLStarDAG.unfoldPath nodes idx := fun idx hi => (unfold_prefix_eq idx hi).2
  have hget_ch : ∀ i (hi : i < xs.length),
      (nodes ++ ch).getD (base + i) (.stateAtom 0) =
        .pathOr (if i = 0 then init else base + i - 1) (xs.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [hch_len]; omega),
      List.getElem_append_right (by omega)]
    simp [ch, chainFrom, base, hi]
  have hstep : ∀ i (hi : i < xs.length),
      (PCTLStarDAG.unfoldPath (nodes ++ ch) (base + i)).Sat M π ↔
        (PCTLStarDAG.unfoldPath nodes init).Sat M π ∨
        ∃ j, ∃ (hj : j ≤ i), (PCTLStarDAG.unfoldPath nodes (xs[j]'(by omega))).Sat M π := by
    intro i hi
    induction i with
    | zero =>
      rw [PCTLStarDAG.unfoldPath, hget_ch 0 hi, List.getD_eq_getElem _ _ hi]
      dsimp only
      have h0_lt : xs[0] < base := hxs _ (List.getElem_mem hi)
      have hcond : init < base + 0 ∧ xs[0] < base + 0 := by omega
      simp only [↓reduceIte, hcond, and_self, ↓reduceDIte, PCTLStarPath.Sat, hpref init hinit,
        hpref _ h0_lt]
      refine or_congr_right ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨j, hj, h⟩ => ?_⟩
      have : j = 0 := by omega
      subst this; exact h
    | succ i ih =>
      rw [PCTLStarDAG.unfoldPath, hget_ch (i + 1) hi, List.getD_eq_getElem _ _ hi]
      dsimp only
      have hxi_lt : xs[i + 1] < base := hxs _ (List.getElem_mem hi)
      have hne0 : i + 1 ≠ 0 := by omega
      have hprev : base + (i + 1) - 1 = base + i := by omega
      have hcond : base + i < base + (i + 1) ∧ xs[i + 1] < base + (i + 1) := by omega
      simp only [hne0, ↓reduceIte, hprev, hcond, and_self, ↓reduceDIte, PCTLStarPath.Sat,
        hpref _ hxi_lt]
      rw [ih (by omega)]
      constructor
      · rintro ((hi0 | ⟨j, hj, hsat⟩) | hlast)
        · exact Or.inl hi0
        · exact Or.inr ⟨j, by omega, hsat⟩
        · exact Or.inr ⟨i + 1, le_rfl, hlast⟩
      · rintro (hi0 | ⟨j, hj, hsat⟩)
        · exact Or.inl (Or.inl hi0)
        · by_cases hji : j ≤ i
          · exact Or.inl (Or.inr ⟨j, hji, hsat⟩)
          · have : j = i + 1 := by omega
            subst this; exact Or.inr hsat
  dsimp only [pushChain, chainRoot]
  split_ifs with h0
  · have hnil : xs = [] := List.length_eq_zero_iff.mp h0
    subst hnil
    simp [chainFrom]
  · have hpos : 0 < xs.length := Nat.pos_of_ne_zero h0
    have hrew : base + xs.length - 1 = base + (xs.length - 1) := by omega
    rw [hrew, hstep (xs.length - 1) (by omega)]
    refine or_congr_right ?_
    constructor
    · rintro ⟨j, hj, hsat⟩
      exact ⟨_, List.getElem_mem (by omega), hsat⟩
    · rintro ⟨x, hx, hsat⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact ⟨j, by omega, hsat⟩

/-! ### Polynomial-Size Implication-Free `PCTL*(◇,□)` DAG for `HWord` -/

/-- Index of `X^r(atom a)` inside the base prefix of `hardDAG`. -/
@[expose] def hardIdxAt (q r a : ℕ) : ℕ :=
  6 + (q + 2) + r * (q + 2) + a

/-- Base prefix nodes: `⊤_path` (idx 4), `⊥_path` (idx 5), state atoms `0..q+1`, and shifted path
atoms `At(r, a) = X^r(a)` for `0 ≤ r ≤ 2 * (m + 1)`, `0 ≤ a < q + 2`. -/
@[expose] def hardBaseNodes (q m : ℕ) : List StarDAGNode :=
  let A := q + 2
  let B := m + 1
  [.stateAtom 0, .stateNeg 0, .stateOr 0 1, .stateAnd 0 1, .pathOfState 2, .pathOfState 3] ++
  (List.range A).map StarDAGNode.stateAtom ++
  (List.range ((2 * B + 1) * A)).map fun idx =>
    let r := idx / A
    let a := idx % A
    if r = 0 then .pathOfState (6 + a) else .pathNext (hardIdxAt q (r - 1) a)

/-- Stage 1–2 of `hardDAGNonempty`: base nodes, `¬At(0, #)`, clause C1, and clause C2. -/
@[expose] def hardStage12 (q : ℕ) (s : List ℕ) : List StarDAGNode × ℕ × ℕ × ℕ :=
  let m := s.length
  let B := m + 1
  let n0 := hardBaseNodes q m
  let p1 := pushNode n0 (.pathNeg (hardIdxAt q 0 q))
  let p2 := pushNode p1.1 (.pathEventually (hardIdxAt q 0 (q + 1)))
  let startList := [hardIdxAt q 0 q, hardIdxAt q B q] ++
    (List.range m).map fun j => hardIdxAt q (j + 1) (s.getD j 0)
  let p3 := pushChain p2.1 StarDAGNode.pathAnd 4 startList
  (p3.1, p1.2, p2.2, p3.2)

/-- Stage 3 of `hardDAGNonempty`: clause C3 (block framing & letter alphabet). -/
@[expose] def hardStage3 (q m : ℕ) (n3 : List StarDAGNode) (idxNotHash : ℕ) :
    List StarDAGNode × ℕ :=
  let B := m + 1
  let p4 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
    let p := pushChain acc.1 StarDAGNode.pathOr 5
      ((List.range q).map fun a => hardIdxAt q (j + 1) a)
    (p.1, acc.2 ++ [p.2])) (n3, [])
  let p5 := pushChain p4.1 StarDAGNode.pathAnd 4 (hardIdxAt q B q :: p4.2)
  let p6 := pushNode p5.1 (.pathOr (hardIdxAt q 1 (q + 1)) p5.2)
  let p7 := pushNode p6.1 (.pathOr idxNotHash p6.2)
  pushNode p7.1 (.pathAlways p7.2)

/-- Stage 4 of `hardDAGNonempty`: clause C4 (adjacent-letter edge legality). -/
@[expose] def hardStage4 (q m : ℕ) (adj : ℕ → ℕ → Bool) (n8 : List StarDAGNode)
    (idxNotHash : ℕ) : List StarDAGNode × ℕ :=
  let edgePairs : List (ℕ × ℕ) :=
    ((List.range q).flatMap fun a => (List.range q).map fun b => (a, b)).filter
      fun p => adj p.1 p.2
  let p9 := (List.range (m - 1)).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
    let q1 := edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (j + 1) p.1) (hardIdxAt q (j + 2) p.2))
      (r.1, acc2.2 ++ [r.2])) (acc.1, [])
    let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
    (q2.1, acc.2 ++ [q2.2])) (n8, [])
  let p10 := pushChain p9.1 StarDAGNode.pathAnd 4 p9.2
  let p11 := pushNode p10.1 (.pathOr (hardIdxAt q 1 (q + 1)) p10.2)
  let p12 := pushNode p11.1 (.pathOr idxNotHash p11.2)
  pushNode p12.1 (.pathAlways p12.2)

/-- Stage 5 of `hardDAGNonempty`: clause C5 (single-position reconfiguration step). -/
@[expose] def hardStage5 (q m : ℕ) (n13 : List StarDAGNode) (idxNotHash : ℕ) :
    List StarDAGNode × ℕ :=
  let B := m + 1
  let p14 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
    let q1 := (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (j + 1) a) (hardIdxAt q (B + j + 1) a))
      (r.1, acc2.2 ++ [r.2])) (acc.1, [])
    let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
    (q2.1, acc.2 ++ [q2.2])) (n13, [])
  let p15 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) i =>
    let others := ((List.range m).filter fun j => decide (j ≠ i)).map fun j => p14.2.getD j 4
    let r := pushChain acc.1 StarDAGNode.pathAnd 4 others
    (r.1, acc.2 ++ [r.2])) (p14.1, [])
  let p16 := pushChain p15.1 StarDAGNode.pathOr 5 p15.2
  let p17 := pushNode p16.1 (.pathOr (hardIdxAt q (B + 1) (q + 1)) p16.2)
  let p18 := pushNode p17.1 (.pathOr (hardIdxAt q 1 (q + 1)) p17.2)
  let p19 := pushNode p18.1 (.pathOr idxNotHash p18.2)
  pushNode p19.1 (.pathAlways p19.2)

/-- Stage 6 of `hardDAGNonempty`: clause C6 (target word before `# DONE`). -/
@[expose] def hardStage6 (q m : ℕ) (t : List ℕ) (n20 : List StarDAGNode) :
    List StarDAGNode × ℕ :=
  let B := m + 1
  let targetList := [hardIdxAt q 0 q, hardIdxAt q B q, hardIdxAt q (B + 1) (q + 1)] ++
    (List.range m).map fun j => hardIdxAt q (j + 1) (t.getD j 0)
  let p21 := pushChain n20 StarDAGNode.pathAnd 4 targetList
  pushNode p21.1 (.pathEventually p21.2)

/-- Nonempty equal-length case (`m = x.source.length ≥ 1`): build the implication-free `O(m²)`
formula DAG encoding `HWord` reconfiguration from `s` to `t`. -/
@[expose] def hardDAGNonempty (q : ℕ) (adj : ℕ → ℕ → Bool) (s t : List ℕ) : PCTLStarDAG :=
  let m := s.length
  let r12 := hardStage12 q s
  let r3 := hardStage3 q m r12.1 r12.2.1
  let r4 := hardStage4 q m adj r3.1 r12.2.1
  let r5 := hardStage5 q m r4.1 r12.2.1
  let r6 := hardStage6 q m t r5.1
  let p23 := pushChain r6.1 StarDAGNode.pathAnd 4 [r12.2.2.1, r12.2.2.2, r3.2, r4.2, r5.2, r6.2]
  let p24 := pushNode p23.1 (.stateProb .gt 0 p23.2)
  ⟨p24.1, p24.2⟩

/-- Full `HWord → PCTL*(◇,□)` DAG reduction (handles mismatched lengths and empty words). -/
@[expose] def hardDAG (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) : PCTLStarDAG :=
  if x.source.length ≠ x.target.length then
    ⟨[.stateAtom 0, .stateNeg 0, .stateAnd 0 1], 2⟩
  else if x.source.length = 0 then
    ⟨[.stateAtom 0, .stateNeg 0, .stateOr 0 1], 2⟩
  else
    hardDAGNonempty q adj (x.source.map Fin.val) (x.target.map Fin.val)

/-- Full reduction to `PCTL*(◇,□)` model checking. -/
@[expose] def hwordToPCTLStar (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    PCTLStarMCInstance :=
  ⟨hardDTMC q, hardDAG q adj x⟩

/-- Full reduction to `rPCTL*` model checking (at threshold `TruthVal.v1111`). -/
@[expose] def hwordToRPCTLStar (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    RPCTLStarMCInstance :=
  ⟨hardDTMC q, hardDAG q adj x, TruthVal.v1111⟩

theorem hardIdxAt_eq (q r a : ℕ) : hardIdxAt q r a = 6 + (q + 2) + r * (q + 2) + a := rfl

theorem hardBaseNodes_eq (q m : ℕ) :
    hardBaseNodes q m =
      [.stateAtom 0, .stateNeg 0, .stateOr 0 1, .stateAnd 0 1, .pathOfState 2, .pathOfState 3] ++
      (List.range (q + 2)).map StarDAGNode.stateAtom ++
      (List.range ((2 * (m + 1) + 1) * (q + 2))).map fun idx =>
        let r := idx / (q + 2)
        let a := idx % (q + 2)
        if r = 0 then .pathOfState (6 + a) else .pathNext (hardIdxAt q (r - 1) a) := rfl

theorem hardStage12_eq (q : ℕ) (s : List ℕ) :
    hardStage12 q s =
      let m := s.length
      let B := m + 1
      let n0 := hardBaseNodes q m
      let p1 := pushNode n0 (.pathNeg (hardIdxAt q 0 q))
      let p2 := pushNode p1.1 (.pathEventually (hardIdxAt q 0 (q + 1)))
      let startList := [hardIdxAt q 0 q, hardIdxAt q B q] ++
        (List.range m).map fun j => hardIdxAt q (j + 1) (s.getD j 0)
      let p3 := pushChain p2.1 StarDAGNode.pathAnd 4 startList
      (p3.1, p1.2, p2.2, p3.2) := rfl

theorem hardStage3_eq (q m : ℕ) (n3 : List StarDAGNode) (idxNotHash : ℕ) :
    hardStage3 q m n3 idxNotHash =
      let B := m + 1
      let p4 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
        let p := pushChain acc.1 StarDAGNode.pathOr 5
          ((List.range q).map fun a => hardIdxAt q (j + 1) a)
        (p.1, acc.2 ++ [p.2])) (n3, [])
      let p5 := pushChain p4.1 StarDAGNode.pathAnd 4 (hardIdxAt q B q :: p4.2)
      let p6 := pushNode p5.1 (.pathOr (hardIdxAt q 1 (q + 1)) p5.2)
      let p7 := pushNode p6.1 (.pathOr idxNotHash p6.2)
      pushNode p7.1 (.pathAlways p7.2) := rfl

theorem hardStage4_eq (q m : ℕ) (adj : ℕ → ℕ → Bool) (n8 : List StarDAGNode) (idxNotHash : ℕ) :
    hardStage4 q m adj n8 idxNotHash =
      let edgePairs : List (ℕ × ℕ) :=
        ((List.range q).flatMap fun a => (List.range q).map fun b => (a, b)).filter
          fun p => adj p.1 p.2
      let p9 := (List.range (m - 1)).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
        let q1 := edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
          let r := pushNode acc2.1
            (.pathAnd (hardIdxAt q (j + 1) p.1) (hardIdxAt q (j + 2) p.2))
          (r.1, acc2.2 ++ [r.2])) (acc.1, [])
        let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
        (q2.1, acc.2 ++ [q2.2])) (n8, [])
      let p10 := pushChain p9.1 StarDAGNode.pathAnd 4 p9.2
      let p11 := pushNode p10.1 (.pathOr (hardIdxAt q 1 (q + 1)) p10.2)
      let p12 := pushNode p11.1 (.pathOr idxNotHash p11.2)
      pushNode p12.1 (.pathAlways p12.2) := rfl

theorem hardStage5_eq (q m : ℕ) (n13 : List StarDAGNode) (idxNotHash : ℕ) :
    hardStage5 q m n13 idxNotHash =
      let B := m + 1
      let p14 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
        let q1 := (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
          let r := pushNode acc2.1
            (.pathAnd (hardIdxAt q (j + 1) a) (hardIdxAt q (B + j + 1) a))
          (r.1, acc2.2 ++ [r.2])) (acc.1, [])
        let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
        (q2.1, acc.2 ++ [q2.2])) (n13, [])
      let p15 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) i =>
        let others := ((List.range m).filter fun j => decide (j ≠ i)).map fun j =>
          p14.2.getD j 4
        let r := pushChain acc.1 StarDAGNode.pathAnd 4 others
        (r.1, acc.2 ++ [r.2])) (p14.1, [])
      let p16 := pushChain p15.1 StarDAGNode.pathOr 5 p15.2
      let p17 := pushNode p16.1 (.pathOr (hardIdxAt q (B + 1) (q + 1)) p16.2)
      let p18 := pushNode p17.1 (.pathOr (hardIdxAt q 1 (q + 1)) p17.2)
      let p19 := pushNode p18.1 (.pathOr idxNotHash p18.2)
      pushNode p19.1 (.pathAlways p19.2) := rfl

theorem hardStage6_eq (q m : ℕ) (t : List ℕ) (n20 : List StarDAGNode) :
    hardStage6 q m t n20 =
      let B := m + 1
      let targetList := [hardIdxAt q 0 q, hardIdxAt q B q, hardIdxAt q (B + 1) (q + 1)] ++
        (List.range m).map fun j => hardIdxAt q (j + 1) (t.getD j 0)
      let p21 := pushChain n20 StarDAGNode.pathAnd 4 targetList
      pushNode p21.1 (.pathEventually p21.2) := rfl

theorem hardDAGNonempty_eq (q : ℕ) (adj : ℕ → ℕ → Bool) (s t : List ℕ) :
    hardDAGNonempty q adj s t =
      let m := s.length
      let r12 := hardStage12 q s
      let r3 := hardStage3 q m r12.1 r12.2.1
      let r4 := hardStage4 q m adj r3.1 r12.2.1
      let r5 := hardStage5 q m r4.1 r12.2.1
      let r6 := hardStage6 q m t r5.1
      let p23 := pushChain r6.1 StarDAGNode.pathAnd 4
        [r12.2.2.1, r12.2.2.2, r3.2, r4.2, r5.2, r6.2]
      let p24 := pushNode p23.1 (.stateProb .gt 0 p23.2)
      ⟨p24.1, p24.2⟩ := rfl

theorem hardDAG_of_length_ne (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q)
    (h : x.source.length ≠ x.target.length) :
    hardDAG q adj x = ⟨[.stateAtom 0, .stateNeg 0, .stateAnd 0 1], 2⟩ := by
  simp [hardDAG, h]

theorem hardDAG_of_length_zero (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q)
    (hlen : x.source.length = x.target.length) (h0 : x.source.length = 0) :
    hardDAG q adj x = ⟨[.stateAtom 0, .stateNeg 0, .stateOr 0 1], 2⟩ := by
  simp [hardDAG, h0, ← hlen]

theorem hardDAG_of_length_pos (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q)
    (hlen : x.source.length = x.target.length) (h0 : x.source.length ≠ 0) :
    hardDAG q adj x = hardDAGNonempty q adj (x.source.map Fin.val) (x.target.map Fin.val) := by
  simp [hardDAG, h0, ← hlen]

@[simp] theorem hwordToPCTLStar_dtmc (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    (hwordToPCTLStar q adj x).dtmc = hardDTMC q := rfl

@[simp] theorem hwordToPCTLStar_dag (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    (hwordToPCTLStar q adj x).dag = hardDAG q adj x := rfl

@[simp] theorem hwordToRPCTLStar_dtmc (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    (hwordToRPCTLStar q adj x).dtmc = hardDTMC q := rfl

@[simp] theorem hwordToRPCTLStar_dag (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    (hwordToRPCTLStar q adj x).dag = hardDAG q adj x := rfl

@[simp] theorem hwordToRPCTLStar_threshold (q : ℕ) (adj : ℕ → ℕ → Bool) (x : HWord.Instance q) :
    (hwordToRPCTLStar q adj x).threshold = TruthVal.v1111 := rfl

/-! ### Validity, Implication-Freeness, and Semantics of `hardDAG` -/

theorem hardBaseNodes_ok (q m : ℕ) :
    PrefixOK (q + 2) (hardBaseNodes q m) ∧
    (hardBaseNodes q m).length = 6 + (q + 2) + (2 * (m + 1) + 1) * (q + 2) ∧
    ((hardBaseNodes q m).getD 4 (.stateAtom 0)).isState = false ∧
    ((hardBaseNodes q m).getD 5 (.stateAtom 0)).isState = false ∧
    (∀ r ≤ 2 * (m + 1), ∀ a < q + 2,
      hardIdxAt q r a < (hardBaseNodes q m).length ∧
      ((hardBaseNodes q m).getD (hardIdxAt q r a) (.stateAtom 0)).isState = false) := by
  let A := q + 2
  let B := m + 1
  have hlen : (hardBaseNodes q m).length = 6 + A + (2 * B + 1) * A := by
    simp [hardBaseNodes, A, B]; omega
  have hidx_lt : ∀ r ≤ 2 * B, ∀ a < A, hardIdxAt q r a < 6 + A + (2 * B + 1) * A := by
    intro r hr a ha
    unfold hardIdxAt
    have hmul : r * A + a < (2 * B + 1) * A := by nlinarith
    dsimp only [A, B] at hmul ⊢
    omega
  have hget_at : ∀ r ≤ 2 * B, ∀ a < A,
      (hardBaseNodes q m).getD (hardIdxAt q r a) (.stateAtom 0) =
        if r = 0 then .pathOfState (6 + a) else .pathNext (hardIdxAt q (r - 1) a) := by
    intro r hr a ha
    have hlt := hidx_lt r hr a ha
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
    simp only [hardBaseNodes]
    rw [List.getElem_append_right (by unfold hardIdxAt; simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.getElem_map, List.getElem_range]
    have hsub : hardIdxAt q r a - (6 + (q + 2)) = (q + 2) * r + a := by
      unfold hardIdxAt; rw [Nat.mul_comm]; omega
    have ha' : a < q + 2 := ha
    rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha', Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
  have hget_st : ∀ a < A, (hardBaseNodes q m).getD (6 + a) (.stateAtom 0) = .stateAtom a := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp only [hardBaseNodes]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hget_small : ∀ k < 6,
      (hardBaseNodes q m).getD k (.stateAtom 0) =
        ([.stateAtom 0, .stateNeg 0, .stateOr 0 1, .stateAnd 0 1,
          .pathOfState 2, .pathOfState 3] : List StarDAGNode).getD k (.stateAtom 0) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [hardBaseNodes]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  refine ⟨⟨fun k hk => ?_, fun nd hnd => ?_⟩, hlen, ?_, ?_, fun r hr a ha => ?_⟩
  · rw [← List.getD_eq_getElem _ (.stateAtom 0) hk]
    by_cases hk6 : k < 6
    · rw [hget_small k hk6]
      interval_cases k
      · simp
      · simp only [List.getD_cons_succ, List.getD_cons_zero, StarDAGNode.validAt_stateNeg]
        rw [hget_small 0 (by omega)]; exact ⟨by omega, rfl⟩
      · simp only [List.getD_cons_succ, List.getD_cons_zero, StarDAGNode.validAt_stateOr]
        rw [hget_small 0 (by omega), hget_small 1 (by omega)]; exact ⟨by omega, by omega, rfl, rfl⟩
      · simp only [List.getD_cons_succ, List.getD_cons_zero, StarDAGNode.validAt_stateAnd]
        rw [hget_small 0 (by omega), hget_small 1 (by omega)]; exact ⟨by omega, by omega, rfl, rfl⟩
      · simp only [List.getD_cons_succ, List.getD_cons_zero, StarDAGNode.validAt_pathOfState]
        rw [hget_small 2 (by omega)]; exact ⟨by omega, rfl⟩
      · simp only [List.getD_cons_succ, List.getD_cons_zero, StarDAGNode.validAt_pathOfState]
        rw [hget_small 3 (by omega)]; exact ⟨by omega, rfl⟩
    · by_cases hkA : k < 6 + A
      · have heq : k = 6 + (k - 6) := by omega
        rw [heq, hget_st (k - 6) (by omega)]
        simp; omega
      · let idx := k - (6 + A)
        let r := idx / A
        let a := idx % A
        have ha : a < A := Nat.mod_lt _ (by omega)
        have hr : r ≤ 2 * B := by
          have : idx < (2 * B + 1) * A := by omega
          have : idx / A < 2 * B + 1 := Nat.div_lt_of_lt_mul (mul_comm (2 * B + 1) A ▸ this)
          omega
        have hk_eq : k = hardIdxAt q r a := by
          unfold hardIdxAt
          have hdm := Nat.div_add_mod idx A
          rw [mul_comm] at hdm
          dsimp only [r, a, idx, A] at hdm ⊢
          omega
        rw [hk_eq, hget_at r hr a ha]
        split_ifs with hr0
        · rw [StarDAGNode.validAt_pathOfState]
          refine ⟨by unfold hardIdxAt; omega, ?_⟩
          rw [hget_st a ha]; rfl
        · rw [StarDAGNode.validAt_pathNext]
          refine ⟨by
            unfold hardIdxAt
            have h1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
            have hmul : (r - 1) * (q + 2) < r * (q + 2) := by
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            omega, ?_⟩
          rw [hget_at (r - 1) (by omega) a ha]
          split_ifs <;> rfl
  · simp only [hardBaseNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hnd
    rcases hnd with ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    all_goals try trivial
    split_ifs <;> trivial
  · rw [hget_small 4 (by omega)]; rfl
  · rw [hget_small 5 (by omega)]; rfl
  · refine ⟨by rw [hlen]; exact hidx_lt r hr a ha, ?_⟩
    rw [hget_at r hr a ha]
    split_ifs <;> rfl

theorem hardBaseNodes_sat (q m : ℕ) (π : ℕ → Fin (q + 2)) :
    let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
    let nds := hardBaseNodes q m
    ((PCTLStarDAG.unfoldPath nds 4).Sat M π ↔ True) ∧
    ((PCTLStarDAG.unfoldPath nds 5).Sat M π ↔ False) ∧
    (∀ r ≤ 2 * (m + 1), ∀ a < q + 2,
      (PCTLStarDAG.unfoldPath nds (hardIdxAt q r a)).Sat M π ↔ (π r).1 = a) := by
  let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
  let A := q + 2
  let B := m + 1
  have hlen : (hardBaseNodes q m).length = 6 + A + (2 * B + 1) * A := (hardBaseNodes_ok q m).2.1
  have hget_small : ∀ k < 6,
      (hardBaseNodes q m).getD k (.stateAtom 0) =
        ([.stateAtom 0, .stateNeg 0, .stateOr 0 1, .stateAnd 0 1,
          .pathOfState 2, .pathOfState 3] : List StarDAGNode).getD k (.stateAtom 0) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [hardBaseNodes]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  have hget_st : ∀ a < A, (hardBaseNodes q m).getD (6 + a) (.stateAtom 0) = .stateAtom a := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp only [hardBaseNodes]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hget_at : ∀ r ≤ 2 * B, ∀ a < A,
      (hardBaseNodes q m).getD (hardIdxAt q r a) (.stateAtom 0) =
        if r = 0 then .pathOfState (6 + a) else .pathNext (hardIdxAt q (r - 1) a) := by
    intro r hr a ha
    have hlt := ((hardBaseNodes_ok q m).2.2.2.2 r hr a ha).1
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [hardBaseNodes]
    rw [List.getElem_append_right (by unfold hardIdxAt; simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.getElem_map, List.getElem_range]
    have hsub : hardIdxAt q r a - (6 + (q + 2)) = (q + 2) * r + a := by
      unfold hardIdxAt; rw [Nat.mul_comm]; omega
    have ha' : a < q + 2 := ha
    rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha', Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
  have h4 : PCTLStarDAG.unfoldPath (hardBaseNodes q m) 4 =
    .state (.or (.atom 0) (.neg (.atom 0))) := by
    rw [PCTLStarDAG.unfoldPath, hget_small 4 (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (2 : ℕ) < 4 by omega, ↓reduceDIte]
    rw [PCTLStarDAG.unfoldState, hget_small 2 (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 2 ∧ 1 < 2 by omega]
    rw [PCTLStarDAG.unfoldState, hget_small 0 (by omega),
      PCTLStarDAG.unfoldState, hget_small 1 (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 1 by omega, ↓reduceDIte]
    rw [PCTLStarDAG.unfoldState, hget_small 0 (by omega)]
    rfl
  have h5 : PCTLStarDAG.unfoldPath (hardBaseNodes q m) 5 =
    .state (.and (.atom 0) (.neg (.atom 0))) := by
    rw [PCTLStarDAG.unfoldPath, hget_small 5 (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (3 : ℕ) < 5 by omega, ↓reduceDIte]
    rw [PCTLStarDAG.unfoldState, hget_small 3 (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 3 ∧ 1 < 3 by omega]
    rw [PCTLStarDAG.unfoldState, hget_small 0 (by omega),
      PCTLStarDAG.unfoldState, hget_small 1 (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 1 by omega, ↓reduceDIte]
    rw [PCTLStarDAG.unfoldState, hget_small 0 (by omega)]
    rfl
  refine ⟨by rw [h4]; simp [PCTLStarPath.Sat, PCTLStarState.Sat, em],
          by rw [h5]; simp [PCTLStarPath.Sat, PCTLStarState.Sat], ?_⟩
  intro r hr a ha
  induction r generalizing π with
  | zero =>
    rw [PCTLStarDAG.unfoldPath, hget_at 0 hr a ha]
    simp only [↓reduceIte, show 6 + a < hardIdxAt q 0 a by unfold hardIdxAt; omega, ↓reduceDIte]
    rw [PCTLStarDAG.unfoldState, hget_st a ha]
    simp only [PCTLStarPath.Sat, PCTLStarState.Sat, hardDTMC_label_iff]
    exact eq_comm
  | succ r ih =>
    rw [PCTLStarDAG.unfoldPath, hget_at (r + 1) hr a ha]
    have hlt : hardIdxAt q r a < hardIdxAt q (r + 1) a := by unfold hardIdxAt; nlinarith
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      hlt, ↓reduceDIte, PCTLStarPath.Sat]
    have hih := ih (fun k => π (k + 1)) (by omega)
    exact hih

/-- Helper preserving a PrefixOK + prefix inclusion across a fold appending path chains/nodes. -/
theorem foldl_prefix_grow {α : Type*} {numAP : ℕ} (xs : List α)
    (step : List StarDAGNode × List ℕ → α → List StarDAGNode × List ℕ)
    (hstep : ∀ nds idxs a, a ∈ xs → PrefixOK numAP nds →
      (∀ i ∈ idxs, i < nds.length ∧ (nds.getD i (.stateAtom 0)).isState = false) →
      ∃ ext r, (step (nds, idxs) a) = (nds ++ ext, idxs ++ [r]) ∧
        PrefixOK numAP (nds ++ ext) ∧ r < (nds ++ ext).length ∧
        ((nds ++ ext).getD r (.stateAtom 0)).isState = false)
    {nds₀ : List StarDAGNode} {idxs₀ : List ℕ}
    (hok₀ : PrefixOK numAP nds₀)
    (hidxs₀ : ∀ i ∈ idxs₀, i < nds₀.length ∧ (nds₀.getD i (.stateAtom 0)).isState = false) :
    ∃ ext, (xs.foldl step (nds₀, idxs₀)).1 = nds₀ ++ ext ∧
      (xs.foldl step (nds₀, idxs₀)).2.length = idxs₀.length + xs.length ∧
      PrefixOK numAP (xs.foldl step (nds₀, idxs₀)).1 ∧
      (∀ i ∈ (xs.foldl step (nds₀, idxs₀)).2,
        i < (xs.foldl step (nds₀, idxs₀)).1.length ∧
        ((xs.foldl step (nds₀, idxs₀)).1.getD i (.stateAtom 0)).isState = false) := by
  induction xs generalizing nds₀ idxs₀ with
  | nil =>
    exact ⟨[], by simp, by simp, hok₀, hidxs₀⟩
  | cons a xs ih =>
    obtain ⟨ext1, r, hst1, hok1, hr_lt, hr_p⟩ := hstep nds₀ idxs₀ a (by simp) hok₀ hidxs₀
    have hidxs1 : ∀ i ∈ idxs₀ ++ [r],
        i < (nds₀ ++ ext1).length ∧ ((nds₀ ++ ext1).getD i (.stateAtom 0)).isState = false := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · obtain ⟨hilt, hip⟩ := hidxs₀ i hi
        refine ⟨by simp; omega, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hilt,
          ← List.getD_eq_getElem _ _ hilt]
        exact hip
      · exact ⟨hr_lt, hr_p⟩
    simp only [List.foldl_cons, hst1]
    obtain ⟨ext2, heq2, hlen2, hok2, hidxs2⟩ :=
      ih (fun n idxs b hb => hstep n idxs b (by simp [hb])) hok1 hidxs1
    refine ⟨ext1 ++ ext2, by rw [heq2, List.append_assoc], by simp [hlen2]; omega, hok2, hidxs2⟩


end Papers.arxiv_2306_05806

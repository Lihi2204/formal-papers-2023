module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mircea Marin, Temur Kutsia, Cleo Pau,
   Mikheil Rukhaia, "Enumerating All Maximal Clique-Partitions of an Undirected Graph",
   arXiv:2309.13800, https://arxiv.org/abs/2309.13800, DOI: https://doi.org/10.4204/EPTCS.389.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13800.Pruning

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Incremental Enumeration Algorithm and Soundness Analysis

This module formalizes Section 6 (`sect:algo`) of Marin, Kutsia, Pau, and Rukhaia,
*Enumerating All Maximal Clique-Partitions of an Undirected Graph* (`arXiv:2309.13800`), building
on the `T1`/`T2` pruning theory in `Pruning`:

1. **Computable helpers and combined `T1`/`T2` check**: decidable versions
   `cliquesOfVertexExec`, `cliquesOfSetExec`, `rigidCliquesExec`, and `algoIsT1OrT2Exec`, proved
   equivalent to `IsIncrementalT1OrT2` and `IsT1Node ∨ IsT2Node` along the search tree.
2. **Repaired recursive and stack-based DFS enumerators**: `enumerateConfigs` / `enumerateMCP`
   and the explicit stack machine `RepairedSearchState` (`repairedInitSearch`, `repairedHasNext`,
   `repairedNext`, `repairedFindNextClique`, `runRepairedSearch`), proved identical in output to
   `enumerateConfigs` / `enumerateMCP`, sound, complete, and duplicate-free (`Nodup`) for
   `IsMaximalCliquePartition G`, and characterizing `IsLeafT12Tree` and `inPiMCPBang`.
3. **Literal §6 pseudocode state machine and discrepancy counterexamples**: `PaperSearchState`
   modeling lines 554–610 of `FROM_Marin.tex`, together with concrete `decide`-verified
   counterexamples on `K_3` (`s = 0` premature null termination) and `P_3` (in-place mutation of
   `cfg[ℓ]` emitting a non-cover `{{0}, {2}}` and omitting `{{0}, {1, 2}}`).

## Main declarations

- `cliquesOfVertexExec`, `cliquesOfSetExec`, `rigidCliquesExec`
- `algoIsT1OrT2Exec`, `algoIsT1OrT2Exec_eq_true_iff_isIncrementalT1OrT2`,
  `algoIsT1OrT2Exec_iff_isT1_or_isT2`
- `candidateCliques`, `enumerateConfigs`, `enumerateMCP`
- `enumerateConfigs_iff_isLeafT12Tree`, `enumerateConfigs_iff_inPiMCPBang`,
  `enumerateMCP_sound`, `enumerateMCP_complete`, `enumerateMCP_nodup`,
  `enumerateMCP_iff_isMaximalCliquePartition`, `enumerateMCP_length_eq_card`
- `SearchFrame`, `RepairedSearchState`, `repairedInitSearch`, `repairedHasNext`,
  `repairedNext`, `repairedFindNextClique`, `runRepairedSearch`,
  `runRepairedSearch_eq_enumerateMCP`
- `PaperSearchState`, `paperInitSearch`, `paperHasNext`, `paperNext`,
  `paperFindNextClique`, `paperRunSearch`,
  `paper_s_zero_counterexample`, `paper_inplace_mutation_counterexample`

## Source correspondence

- `FROM_Marin.tex`, Section 6 (`sect:algo`, lines 537–610), connected to `IsLeafT12Tree`,
  `inPiMCPBang`, `lemma5_existsUnique_inPiMCPBang`, `lemma6_leafT12Tree_eq_inPiMCPBang`, and
  `isIncrementalT1OrT2_iff_isT1_or_isT2_of_valid` from Sections 3–5.

## Formalization Notes

- In `FROM_Marin.tex` Section 6 (`findNextClique`), the guard `if s > 0` falls through to
  `cfg[1] := null` when `S = []` (`s = 0`), returning no clique-partitions on graphs with no
  shared vertices such as `K_3` (`paper_s_zero_counterexample`).
- In `FROM_Marin.tex` Section 6 (`findNextClique`), `cfg[ℓ]` is overwritten in place before
  testing `isT1OrT2` and before backtracking to subsequent choices in `V_ℓ`; on `P_3` (`S = [1]`),
  the second branch erases `1` from an already-mutated configuration, emitting the non-cover
  `{{0}, {2}}` and omitting `{{0}, {1, 2}}` (`paper_inplace_mutation_counterexample`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2309_13800

section ComputableHelpersAndPruning

variable {V : Type*}

/-- Computable set of maximal clique indices containing vertex `v`. -/
def cliquesOfVertexExec [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (v : V) :
    Finset (Fin m) :=
  Finset.univ.filter fun i ↦ v ∈ clq i

/-- Definitional expansion of `cliquesOfVertexExec`. -/
lemma cliquesOfVertexExec_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (v : V) :
    cliquesOfVertexExec clq v = Finset.univ.filter fun i ↦ v ∈ clq i := rfl

/-- `cliquesOfVertexExec` agrees with `cliquesOfVertex`. -/
@[simp, grind =]
theorem cliquesOfVertexExec_eq [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (v : V) :
    cliquesOfVertexExec clq v = cliquesOfVertex clq v := by
  rw [cliquesOfVertexExec_def, cliquesOfVertex_def]

/-- Membership characterization for `cliquesOfVertexExec`. -/
theorem mem_cliquesOfVertexExec_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {v : V}
    {i : Fin m} : i ∈ cliquesOfVertexExec clq v ↔ v ∈ clq i := by
  simp

/-- Computable set of maximal clique indices containing vertex subset `C`. -/
def cliquesOfSetExec [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (C : Finset V) :
    Finset (Fin m) :=
  Finset.univ.filter fun i ↦ C ⊆ clq i

/-- Definitional expansion of `cliquesOfSetExec`. -/
lemma cliquesOfSetExec_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (C : Finset V) :
    cliquesOfSetExec clq C = Finset.univ.filter fun i ↦ C ⊆ clq i := rfl

/-- `cliquesOfSetExec` agrees with `cliquesOfSet`. -/
@[simp, grind =]
theorem cliquesOfSetExec_eq [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (C : Finset V) :
    cliquesOfSetExec clq C = cliquesOfSet clq C := by
  rw [cliquesOfSetExec_def, cliquesOfSet_def]

/-- Membership characterization for `cliquesOfSetExec`. -/
theorem mem_cliquesOfSetExec_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {C : Finset V}
    {i : Fin m} : i ∈ cliquesOfSetExec clq C ↔ C ⊆ clq i := by
  simp

/-- Computable set of rigid maximal clique indices (those having a vertex unique to `clq k`). -/
def rigidCliquesExec [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) :
    Finset (Fin m) :=
  Finset.univ.filter fun k ↦ ∃ v : V, cliquesOfVertexExec clq v = {k}

/-- Definitional expansion of `rigidCliquesExec`. -/
lemma rigidCliquesExec_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) :
    rigidCliquesExec clq = Finset.univ.filter fun k ↦ ∃ v : V, cliquesOfVertexExec clq v = {k} :=
  rfl

/-- `rigidCliquesExec` agrees with `rigidCliques`. -/
@[simp, grind =]
theorem rigidCliquesExec_eq [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) :
    rigidCliquesExec clq = rigidCliques clq := by
  classical
  ext k
  simp only [rigidCliquesExec_def, mem_rigidCliques_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, cliquesOfVertexExec_eq]

/-- Membership characterization for `rigidCliquesExec`. -/
theorem mem_rigidCliquesExec_iff [Fintype V] [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {k : Fin m} : k ∈ rigidCliquesExec clq ↔ ∃ v : V, cliquesOfVertexExec clq v = {k} := by
  rw [rigidCliquesExec_def, Finset.mem_filter]
  simp

/-- Incremental combined `T1`/`T2` pruning check performed after assigning vertex `v` in
configuration `cfg` with cumulative decision list `decs`. -/
def algoIsT1OrT2Exec [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (v : V) (cfg : Fin m → Finset V) (decs : List (Fin m)) : Bool :=
  let I : Finset (Fin m) := decs.toFinset \ rgd
  let J : Finset (Fin m) := I ∩ cliquesOfVertexExec clq v
  decide <| ∃ j ∈ J,
    (cliquesOfSetExec clq (cfg j) ∩ rgd).Nonempty ∨
      (∃ i : Fin m, j < i ∧ i ∈ cliquesOfSetExec clq (cfg j)) ∨
      (∃ i ∈ I, if i ∈ J then
        j < i ∧ (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty
      else (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty)

/-- Definitional expansion of `algoIsT1OrT2Exec`. -/
lemma algoIsT1OrT2Exec_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (v : V) (cfg : Fin m → Finset V) (decs : List (Fin m)) :
    algoIsT1OrT2Exec clq rgd v cfg decs =
      let I : Finset (Fin m) := decs.toFinset \ rgd
      let J : Finset (Fin m) := I ∩ cliquesOfVertexExec clq v
      decide (∃ j ∈ J,
        (cliquesOfSetExec clq (cfg j) ∩ rgd).Nonempty ∨
          (∃ i : Fin m, j < i ∧ i ∈ cliquesOfSetExec clq (cfg j)) ∨
          (∃ i ∈ I, if i ∈ J then
            j < i ∧ (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty
          else (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty)) := rfl

/-- Symmetric characterization of when `algoIsT1OrT2Exec` returns `true`. -/
theorem algoIsT1OrT2Exec_eq_true_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {rgd : Finset (Fin m)} {v : V} {cfg : Fin m → Finset V} {decs : List (Fin m)} :
    algoIsT1OrT2Exec clq rgd v cfg decs = true ↔
      let I : Finset (Fin m) := decs.toFinset \ rgd
      let J : Finset (Fin m) := I ∩ cliquesOfVertex clq v
      ∃ j ∈ J,
        (cliquesOfSet clq (cfg j) ∩ rgd).Nonempty ∨
          (∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j)) ∨
          (∃ i ∈ I, i ≠ j ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty) := by
  rw [algoIsT1OrT2Exec_def, decide_eq_true_eq]
  simp only [cliquesOfVertexExec_eq, cliquesOfSetExec_eq]
  set I : Finset (Fin m) := decs.toFinset \ rgd
  set J : Finset (Fin m) := I ∩ cliquesOfVertex clq v
  constructor
  · rintro ⟨j, hj, h1 | h2 | ⟨i, hiI, hiJ⟩⟩
    · exact ⟨j, hj, Or.inl h1⟩
    · exact ⟨j, hj, Or.inr (Or.inl h2)⟩
    · split_ifs at hiJ with hij
      · exact ⟨j, hj, Or.inr (Or.inr ⟨i, hiI, ne_of_gt hiJ.1, hiJ.2⟩)⟩
      · exact ⟨j, hj, Or.inr (Or.inr ⟨i, hiI, fun h ↦ hij (h ▸ hj), hiJ⟩)⟩
  · rintro ⟨j, hj, h1 | h2 | ⟨i, hiI, hne, hinter⟩⟩
    · exact ⟨j, hj, Or.inl h1⟩
    · exact ⟨j, hj, Or.inr (Or.inl h2)⟩
    · by_cases hiJ : i ∈ J
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨i, hiJ, Or.inr (Or.inr ⟨j, (Finset.mem_inter.mp hj).1, ?_⟩)⟩
          rw [ite_eq_left hj, Finset.inter_comm]
          exact ⟨hlt, hinter⟩
        · refine ⟨j, hj, Or.inr (Or.inr ⟨i, hiI, ?_⟩)⟩
          rw [ite_eq_left hiJ]
          exact ⟨hgt, hinter⟩
      · refine ⟨j, hj, Or.inr (Or.inr ⟨i, hiI, ?_⟩)⟩
        rw [ite_eq_right hiJ]
        exact hinter

/-- `algoIsT1OrT2Exec` with `rigidCliquesExec clq` agrees with `IsIncrementalT1OrT2`. -/
theorem algoIsT1OrT2Exec_eq_true_iff_isIncrementalT1OrT2 [Fintype V] [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {v : V} {cfg : Fin m → Finset V} {decs decsFwd : List (Fin m)}
    (hset : decs.toFinset = decsFwd.toFinset) :
    algoIsT1OrT2Exec clq (rigidCliquesExec clq) v cfg decs = true ↔
      IsIncrementalT1OrT2 clq v decsFwd cfg := by
  rw [algoIsT1OrT2Exec_eq_true_iff, rigidCliquesExec_eq, hset, isIncrementalT1OrT2_iff]
  dsimp only
  rw [Finset.inter_comm (decsFwd.toFinset \ rigidCliques clq) (cliquesOfVertex clq v)]
  constructor
  · rintro ⟨j, hj, h1 | h2 | ⟨i, hiI, hne, hinter⟩⟩
    · exact ⟨j, hj, Or.inl (Or.inl h1)⟩
    · exact ⟨j, hj, Or.inl (Or.inr h2)⟩
    · exact ⟨j, hj, Or.inr ⟨i, hiI, hne, hinter⟩⟩
  · rintro ⟨j, hj, (h1 | h2) | ⟨i, hiI, hne, hinter⟩⟩
    · exact ⟨j, hj, Or.inl h1⟩
    · exact ⟨j, hj, Or.inr (Or.inl h2)⟩
    · exact ⟨j, hj, Or.inr (Or.inr ⟨i, hiI, hne, hinter⟩)⟩

/-- Along a valid search-tree step `(v, i)` from a non-`T1`, non-`T2` parent, `algoIsT1OrT2Exec`
returns `true` iff the child node satisfies `IsT1Node ∨ IsT2Node`. -/
theorem algoIsT1OrT2Exec_iff_isT1_or_isT2 [Fintype V] [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {pref : List V} {decs : List (Fin m)}
    (hval : ValidDecisions clq pref decs.reverse) {v : V} {i : Fin m}
    (hi : i ∈ cliquesOfVertex clq v)
    (hnot1 : ¬ IsT1Node clq decs.reverse (runDecisions pref decs.reverse clq))
    (hnot2 : ¬ IsT2Node clq decs.reverse (runDecisions pref decs.reverse clq)) :
    algoIsT1OrT2Exec clq (rigidCliquesExec clq) v
        (applyDecision v i (runDecisions pref decs.reverse clq)) (i :: decs) = true ↔
      IsT1Node clq (decs.reverse ++ [i])
          (applyDecision v i (runDecisions pref decs.reverse clq)) ∨
        IsT2Node clq (decs.reverse ++ [i])
          (applyDecision v i (runDecisions pref decs.reverse clq)) := by
  have hset : (i :: decs).toFinset = (decs.reverse ++ [i]).toFinset := by
    ext x; simp
  exact (algoIsT1OrT2Exec_eq_true_iff_isIncrementalT1OrT2 hset).trans
    (isIncrementalT1OrT2_iff_isT1_or_isT2_of_valid hval hi hnot1 hnot2)

end ComputableHelpersAndPruning

section RecursiveEnumerator

variable {V : Type*}

private theorem forall₂_append_iff {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (hlen : l₁.length = r₁.length) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) ↔ List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂ := by
  induction l₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases r₁ with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [List.forall₂_cons, ih hlen, and_assoc]

/-- Candidate clique indices `V_ℓ` for vertex `v` from parent configuration `cfg`, keeping only
rigid indices or indices whose current component `cfg k` intersects no rigid maximal clique. -/
def candidateCliques [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (v : V) (cfg : Fin m → Finset V) : List (Fin m) :=
  (List.finRange m).filter fun k ↦
    v ∈ clq k ∧ (k ∈ rgd ∨ (cliquesOfSetExec clq (cfg k) ∩ rgd) = ∅)

/-- Definitional expansion of `candidateCliques`. -/
lemma candidateCliques_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (v : V) (cfg : Fin m → Finset V) :
    candidateCliques clq rgd v cfg =
      (List.finRange m).filter fun k ↦
        v ∈ clq k ∧ (k ∈ rgd ∨ (cliquesOfSetExec clq (cfg k) ∩ rgd) = ∅) := rfl

/-- Membership characterization for `candidateCliques`. -/
theorem mem_candidateCliques_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {rgd : Finset (Fin m)} {v : V} {cfg : Fin m → Finset V} {k : Fin m} :
    k ∈ candidateCliques clq rgd v cfg ↔
      k ∈ cliquesOfVertex clq v ∧
        (k ∈ rgd ∨ ¬ (cliquesOfSet clq (cfg k) ∩ rgd).Nonempty) := by
  rw [candidateCliques_def, List.mem_filter]
  simp [Finset.not_nonempty_iff_eq_empty]

/-- `candidateCliques` is duplicate-free. -/
theorem nodup_candidateCliques [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (v : V) (cfg : Fin m → Finset V) :
    (candidateCliques clq rgd v cfg).Nodup :=
  (List.nodup_finRange m).filter _

/-- Pre-filtering `V_ℓ` only omits branches `k ∉ rigidCliques clq` whose component `cfg k`
intersects `rigidCliques clq`, which immediately satisfy `IsT1Node` after
`applyDecision v k cfg`. -/
theorem candidateCliques_prune_isT1 [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {v : V} {cfg : Fin m → Finset V} {decs : List (Fin m)} {k : Fin m}
    (hk_not : k ∉ rigidCliques clq)
    (hk_inter : (cliquesOfSet clq (cfg k) ∩ rigidCliques clq).Nonempty) :
    IsT1Node clq (decs ++ [k]) (applyDecision v k cfg) := by
  refine Or.inl ⟨k, List.mem_append.mpr (Or.inr List.mem_cons_self), hk_not, ?_⟩
  simpa [applyDecision_apply] using hk_inter

/-- Structurally recursive DFS over the remaining shared vertices `rem`, enumerating all terminal
configurations that survive `T1`/`T2` pruning. -/
def enumerateConfigsAux [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m)) :
    List V → (Fin m → Finset V) → List (Fin m) → List (Fin m → Finset V)
  | [], cfg, _ => [cfg]
  | v :: vs, cfg, decs =>
    (candidateCliques clq rgd v cfg).flatMap fun i ↦
      let cfg' := applyDecision v i cfg
      let decs' := i :: decs
      if algoIsT1OrT2Exec clq rgd v cfg' decs' then []
      else enumerateConfigsAux clq rgd vs cfg' decs'

/-- Base-case expansion of `enumerateConfigsAux`. -/
@[simp]
lemma enumerateConfigsAux_nil [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (cfg : Fin m → Finset V) (decs : List (Fin m)) :
    enumerateConfigsAux clq rgd [] cfg decs = [cfg] := rfl

/-- Step-case expansion of `enumerateConfigsAux`. -/
lemma enumerateConfigsAux_cons [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (v : V) (vs : List V) (cfg : Fin m → Finset V)
    (decs : List (Fin m)) :
    enumerateConfigsAux clq rgd (v :: vs) cfg decs =
      (candidateCliques clq rgd v cfg).flatMap fun i ↦
        let cfg' := applyDecision v i cfg
        let decs' := i :: decs
        if algoIsT1OrT2Exec clq rgd v cfg' decs' then []
        else enumerateConfigsAux clq rgd vs cfg' decs' := rfl

/-- Enumerate all canonical maximal-clique-partition configurations of `G` via `T1`/`T2`-pruned
depth-first search from `clq` along `S`. -/
def enumerateConfigs [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) : List (Fin m → Finset V) :=
  enumerateConfigsAux clq (rigidCliquesExec clq) S clq []

/-- Definitional expansion of `enumerateConfigs`. -/
lemma enumerateConfigs_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) :
    enumerateConfigs clq S = enumerateConfigsAux clq (rigidCliquesExec clq) S clq [] := rfl

/-- Enumerate all maximal clique-partitions represented by `enumerateConfigs`. -/
def enumerateMCP [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V) :
    List (Finset (Finset V)) :=
  (enumerateConfigs clq S).map cfgRepr

/-- Definitional expansion of `enumerateMCP`. -/
lemma enumerateMCP_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V) :
    enumerateMCP clq S = (enumerateConfigs clq S).map cfgRepr := rfl

private theorem mem_enumerateConfigsAux_sound [Fintype V] [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S pref rem : List V} (happend : pref ++ rem = S)
    {decs : List (Fin m)} (hval : ValidDecisions clq pref decs.reverse)
    (hno : ∀ k ≤ pref.length,
      ¬ IsT1Node clq (decs.reverse.take k) (runDecisions (pref.take k) (decs.reverse.take k) clq) ∧
      ¬ IsT2Node clq (decs.reverse.take k) (runDecisions (pref.take k) (decs.reverse.take k) clq))
    {leaf : Fin m → Finset V}
    (hmem : leaf ∈ enumerateConfigsAux clq (rigidCliquesExec clq) rem
      (runDecisions pref decs.reverse clq) decs) :
    IsLeafT12Tree clq S leaf := by
  induction rem generalizing pref decs with
  | nil =>
    rw [enumerateConfigsAux_nil, List.mem_singleton] at hmem
    rw [List.append_nil] at happend
    subst happend
    exact ⟨decs.reverse, hval, hmem, hno⟩
  | cons v vs ih =>
    rw [enumerateConfigsAux_cons, List.mem_flatMap] at hmem
    obtain ⟨i, hi_cand, hi_branch⟩ := hmem
    have hi_clq : i ∈ cliquesOfVertex clq v := (mem_candidateCliques_iff.mp hi_cand).1
    dsimp only at hi_branch
    split_ifs at hi_branch with halgo
    · simp at hi_branch
    · have htop := hno pref.length le_rfl
      rw [List.take_length, show decs.reverse.take pref.length = decs.reverse from
        List.take_of_length_le hval.length_eq.symm.le] at htop
      have hnot12 : ¬ (IsT1Node clq (decs.reverse ++ [i])
            (applyDecision v i (runDecisions pref decs.reverse clq)) ∨
          IsT2Node clq (decs.reverse ++ [i])
            (applyDecision v i (runDecisions pref decs.reverse clq))) := by
        rw [← algoIsT1OrT2Exec_iff_isT1_or_isT2 hval hi_clq htop.1 htop.2]
        exact halgo
      have hval' : ValidDecisions clq (pref ++ [v]) (i :: decs).reverse := by
        rw [List.reverse_cons, validDecisions_iff, forall₂_append_iff hval.length_eq]
        exact ⟨hval, List.Forall₂.cons hi_clq List.Forall₂.nil⟩
      have hrun' : runDecisions (pref ++ [v]) (i :: decs).reverse clq =
          applyDecision v i (runDecisions pref decs.reverse clq) := by
        rw [List.reverse_cons, runDecisions_append hval.length_eq, runDecisions_cons,
          runDecisions_nil]
      have hno' : ∀ k ≤ (pref ++ [v]).length,
          ¬ IsT1Node clq ((i :: decs).reverse.take k)
              (runDecisions ((pref ++ [v]).take k) ((i :: decs).reverse.take k) clq) ∧
          ¬ IsT2Node clq ((i :: decs).reverse.take k)
              (runDecisions ((pref ++ [v]).take k) ((i :: decs).reverse.take k) clq) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · have hk_le : k ≤ pref.length := Nat.lt_succ_iff.mp hlt
          have hdec_len : k ≤ decs.reverse.length := hval.length_eq ▸ hk_le
          rw [List.reverse_cons, List.take_append_of_le_length hdec_len,
            List.take_append_of_le_length hk_le]
          exact hno k hk_le
        · have hpref_len : (pref ++ [v]).length = pref.length + 1 := by simp
          rw [List.take_of_length_le (by simp [hval.length_eq]), ← hpref_len, List.take_length,
            hrun', List.reverse_cons]
          exact ⟨fun h1 ↦ hnot12 (Or.inl h1), fun h2 ↦ hnot12 (Or.inr h2)⟩
      rw [← hrun'] at hi_branch
      exact ih (by simpa [List.append_assoc] using happend) hval' hno' hi_branch

private theorem mem_enumerateConfigsAux_complete [Fintype V] [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S pref rem : List V} (happend : pref ++ rem = S)
    {decs remDecs : List (Fin m)} (hval_pref : ValidDecisions clq pref decs.reverse)
    (hval_rem : ValidDecisions clq rem remDecs)
    {leaf : Fin m → Finset V}
    (hleaf_eq : leaf = runDecisions rem remDecs (runDecisions pref decs.reverse clq))
    (hno : ∀ k ≤ S.length,
      ¬ IsT1Node clq ((decs.reverse ++ remDecs).take k)
          (runDecisions (S.take k) ((decs.reverse ++ remDecs).take k) clq) ∧
      ¬ IsT2Node clq ((decs.reverse ++ remDecs).take k)
          (runDecisions (S.take k) ((decs.reverse ++ remDecs).take k) clq)) :
    leaf ∈ enumerateConfigsAux clq (rigidCliquesExec clq) rem
      (runDecisions pref decs.reverse clq) decs := by
  induction rem generalizing pref decs remDecs with
  | nil =>
    simp only [validDecisions_iff, List.forall₂_nil_left_iff] at hval_rem
    subst hval_rem
    rw [runDecisions_nil] at hleaf_eq
    rw [enumerateConfigsAux_nil, List.mem_singleton]
    exact hleaf_eq
  | cons v vs ih =>
    rcases remDecs with _ | ⟨i, ds⟩
    · simp at hval_rem
    · rw [validDecisions_iff, List.forall₂_cons, ← validDecisions_iff] at hval_rem
      obtain ⟨hi_clq, hval_ds⟩ := hval_rem
      set cfg := runDecisions pref decs.reverse clq
      set cfg' := applyDecision v i cfg
      have hleaf_next : leaf = runDecisions vs ds cfg' := by
        simpa [runDecisions_cons] using hleaf_eq
      have hk_len : pref.length + 1 ≤ S.length := by rw [← happend]; simp
      have hstep_no := hno (pref.length + 1) hk_len
      have htake_S : S.take (pref.length + 1) = pref ++ [v] := by
        rw [← happend, show pref ++ v :: vs = (pref ++ [v]) ++ vs by simp,
          List.take_left' (by simp)]
      have htake_decs : (decs.reverse ++ i :: ds).take (pref.length + 1) = decs.reverse ++ [i] := by
        rw [show decs.reverse ++ i :: ds = (decs.reverse ++ [i]) ++ ds by simp,
          List.take_left' (by simp [hval_pref.length_eq])]
      have hrun' : runDecisions (pref ++ [v]) (decs.reverse ++ [i]) clq = cfg' := by
        rw [runDecisions_append hval_pref.length_eq, runDecisions_cons, runDecisions_nil]
      rw [htake_S, htake_decs, hrun'] at hstep_no
      have hi_cand : i ∈ candidateCliques clq (rigidCliquesExec clq) v cfg := by
        rw [mem_candidateCliques_iff, rigidCliquesExec_eq]
        refine ⟨hi_clq, ?_⟩
        by_cases hi_rgd : i ∈ rigidCliques clq
        · exact Or.inl hi_rgd
        · right
          intro hinter
          exact hstep_no.1 (candidateCliques_prune_isT1 hi_rgd hinter)
      have halgo_false :
          algoIsT1OrT2Exec clq (rigidCliquesExec clq) v cfg' (i :: decs) = false := by
        by_contra htrue
        have hinc := (algoIsT1OrT2Exec_eq_true_iff_isIncrementalT1OrT2
          (decsFwd := decs.reverse ++ [i]) (by ext x; simp)).mp
          (Bool.eq_true_of_not_eq_false htrue)
        rcases hinc.isT1_or_isT2 with h1 | h2
        · exact hstep_no.1 h1
        · exact hstep_no.2 h2
      rw [enumerateConfigsAux_cons, List.mem_flatMap]
      refine ⟨i, hi_cand, ?_⟩
      dsimp only
      rw [ite_eq_right ((Bool.not_eq_true _).mpr halgo_false)]
      have hval_pref' : ValidDecisions clq (pref ++ [v]) (i :: decs).reverse := by
        rw [List.reverse_cons, validDecisions_iff, forall₂_append_iff hval_pref.length_eq]
        exact ⟨hval_pref, List.Forall₂.cons hi_clq List.Forall₂.nil⟩
      have hno' : ∀ k ≤ S.length,
          ¬ IsT1Node clq (((i :: decs).reverse ++ ds).take k)
              (runDecisions (S.take k) (((i :: decs).reverse ++ ds).take k) clq) ∧
          ¬ IsT2Node clq (((i :: decs).reverse ++ ds).take k)
              (runDecisions (S.take k) (((i :: decs).reverse ++ ds).take k) clq) := by
        simpa [List.reverse_cons, List.append_assoc] using hno
      change leaf ∈ enumerateConfigsAux clq (rigidCliquesExec clq) vs cfg' (i :: decs)
      rw [← hrun', ← List.reverse_cons] at hleaf_next ⊢
      exact ih (by simpa [List.append_assoc] using happend) hval_pref' hval_ds hleaf_next hno'

/-- Exact characterization of `enumerateConfigs`: a configuration is emitted iff it is a leaf of the
doubly pruned search tree `IsLeafT12Tree clq S`. -/
theorem enumerateConfigs_iff_isLeafT12Tree [Fintype V] [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} {cfg : Fin m → Finset V} :
    cfg ∈ enumerateConfigs clq S ↔ IsLeafT12Tree clq S cfg := by
  constructor
  · intro hmem
    have hmem' : cfg ∈ enumerateConfigsAux clq (rigidCliquesExec clq) S
        (runDecisions [] ([] : List (Fin m)).reverse clq) [] := by
      simpa [enumerateConfigs_def, List.reverse_nil, runDecisions_nil] using hmem
    refine mem_enumerateConfigsAux_sound (pref := []) (rem := S) (decs := []) rfl (by simp)
      (fun k hk ↦ ?_) hmem'
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨not_isT1Node_nil _ _, not_isT2Node_nil _ _⟩
  · rintro ⟨decs, hval, hleaf, hno⟩
    have hres := mem_enumerateConfigsAux_complete (pref := []) (rem := S) (decs := [])
      (remDecs := decs) rfl (by simp) hval (by simpa using hleaf) (by simpa using hno)
    rw [List.reverse_nil, runDecisions_nil] at hres
    rw [enumerateConfigs_def]
    exact hres

/-- Characterization of `enumerateConfigs` via `inPiMCPBang`: a configuration is emitted iff it
belongs to `\Pi^!_{\mathrm{mcp}}(G)`. -/
theorem enumerateConfigs_iff_inPiMCPBang [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V} :
    cfg ∈ enumerateConfigs clq S ↔ inPiMCPBang G clq cfg :=
  enumerateConfigs_iff_isLeafT12Tree.trans (lemma6_leafT12Tree_eq_inPiMCPBang hclq hS)

/-- Soundness of `enumerateMCP`: every vertex-set family emitted by `enumerateMCP clq S` is a
maximal clique-partition of `G`. -/
theorem enumerateMCP_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {P : Finset (Finset V)} (hmem : P ∈ enumerateMCP clq S) :
    IsMaximalCliquePartition G P := by
  rw [enumerateMCP_def, List.mem_map] at hmem
  obtain ⟨cfg, hcfg_mem, rfl⟩ := hmem
  exact ((enumerateConfigs_iff_inPiMCPBang hclq hS).mp hcfg_mem).1.2

/-- Completeness of `enumerateMCP`: every maximal clique-partition of `G` is produced by
`enumerateMCP clq S`. -/
theorem enumerateMCP_complete [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {P : Finset (Finset V)} (hP : IsMaximalCliquePartition G P) :
    P ∈ enumerateMCP clq S := by
  obtain ⟨cfg, ⟨hbang, hrepr⟩, _⟩ := lemma5_existsUnique_inPiMCPBang hclq hP
  rw [enumerateMCP_def, List.mem_map]
  exact ⟨cfg, (enumerateConfigs_iff_inPiMCPBang hclq hS).mpr hbang, hrepr⟩

private theorem mem_enumerateConfigsAux_at_step [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {rgd : Finset (Fin m)} {v : V} {vs : List V} {cfg : Fin m → Finset V}
    {decs : List (Fin m)} (hnot : v ∉ vs) {i : Fin m} {leaf : Fin m → Finset V}
    (hmem : leaf ∈ enumerateConfigsAux clq rgd vs (applyDecision v i cfg) (i :: decs)) :
    (v ∈ cfg i → v ∈ leaf i) ∧ ∀ j : Fin m, j ≠ i → v ∉ leaf j := by
  suffices h : ∀ (rem : List V) (c : Fin m → Finset V) (d : List (Fin m)),
      v ∉ rem → leaf ∈ enumerateConfigsAux clq rgd rem c d →
      (∀ k : Fin m, v ∈ leaf k ↔ v ∈ c k) by
    have hiff := h vs (applyDecision v i cfg) (i :: decs) hnot hmem
    refine ⟨fun hv ↦ (hiff i).mpr ?_, fun j hji hmem_j ↦ ?_⟩
    · rw [mem_applyDecision_iff, ite_eq_left rfl]; exact hv
    · have h' := (hiff j).mp hmem_j
      rw [mem_applyDecision_iff, ite_eq_right hji] at h'
      exact h'.1 rfl
  intro rem
  induction rem with
  | nil =>
    intro c d _ hm k
    rw [enumerateConfigsAux_nil, List.mem_singleton] at hm
    rw [hm]
  | cons u us ih =>
    intro c d hnu hm k
    have huv : u ≠ v := fun h ↦ hnu (h ▸ List.mem_cons_self)
    have hnus : v ∉ us := fun h ↦ hnu (List.mem_cons_of_mem u h)
    rw [enumerateConfigsAux_cons, List.mem_flatMap] at hm
    obtain ⟨a, _, ha_mem⟩ := hm
    dsimp only at ha_mem
    split_ifs at ha_mem
    · simp at ha_mem
    · rw [ih (applyDecision u a c) (a :: d) hnus ha_mem k, mem_applyDecision_iff]
      split_ifs
      · rfl
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨huv.symm, h⟩⟩

private theorem nodup_flatMap_of_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → List.Disjoint (f a) (f b)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hl.2 (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hxy ↦ hdisj x (List.mem_cons_of_mem a hx) y
        (List.mem_cons_of_mem a hy) hxy), ?_⟩
    intro x hxa y hyt heq
    subst heq
    rw [List.mem_flatMap] at hyt
    obtain ⟨b, hb, hxb⟩ := hyt
    have hab : a ≠ b := fun h ↦ hl.1 (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab hxa hxb

private theorem enumerateConfigsAux_nodup [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    (rgd : Finset (Fin m)) (rem : List V) (cfg : Fin m → Finset V) (decs : List (Fin m))
    (hrem : rem.Nodup) (hcov : ∀ v ∈ rem, ∀ i : Fin m, v ∈ clq i → v ∈ cfg i) :
    (enumerateConfigsAux clq rgd rem cfg decs).Nodup := by
  induction rem generalizing cfg decs with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hrem
    rw [enumerateConfigsAux_cons]
    refine nodup_flatMap_of_disjoint (nodup_candidateCliques clq rgd v cfg) ?_ ?_
    · intro i _
      dsimp only
      split_ifs
      · exact List.nodup_nil
      · refine ih (applyDecision v i cfg) (i :: decs) hrem.2 fun w hw k hw_clq ↦ ?_
        have hwv : w ≠ v := fun h ↦ hrem.1 (h ▸ hw)
        rw [mem_applyDecision_iff]
        split_ifs
        · exact hcov w (List.mem_cons_of_mem v hw) k hw_clq
        · exact ⟨hwv, hcov w (List.mem_cons_of_mem v hw) k hw_clq⟩
    · intro i hi j hj hij x hxi hxj
      dsimp only at hxi hxj
      split_ifs at hxi
      · simp at hxi
      · split_ifs at hxj
        · simp at hxj
        · have hv_clq : v ∈ clq i :=
            mem_cliquesOfVertex_iff.mp (mem_candidateCliques_iff.mp hi).1
          have hv_cfg : v ∈ cfg i := hcov v List.mem_cons_self i hv_clq
          have hv_xi := (mem_enumerateConfigsAux_at_step hrem.1 hxi).1 hv_cfg
          have hv_xj := (mem_enumerateConfigsAux_at_step hrem.1 hxj).2 i hij
          exact hv_xj hv_xi

/-- `enumerateConfigs` produces no duplicate configurations. -/
theorem enumerateConfigs_nodup [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    {S : List V} (hS : S.Nodup) : (enumerateConfigs clq S).Nodup :=
  enumerateConfigsAux_nodup (rigidCliquesExec clq) S clq [] hS fun _ _ _ h ↦ h

/-- `enumerateMCP` emits each maximal clique-partition at most once (`Nodup`). -/
theorem enumerateMCP_nodup [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) : (enumerateMCP clq S).Nodup := by
  rw [enumerateMCP_def]
  refine (enumerateConfigs_nodup clq hS.1).map_on fun c₁ hc₁ c₂ hc₂ heq ↦ ?_
  have hb₁ := (enumerateConfigs_iff_inPiMCPBang hclq hS).mp hc₁
  have hb₂ := (enumerateConfigs_iff_inPiMCPBang hclq hS).mp hc₂
  obtain ⟨_, _, huniq⟩ := lemma5_existsUnique_inPiMCPBang hclq hb₁.1.2
  exact (huniq c₁ ⟨hb₁, rfl⟩).trans (huniq c₂ ⟨hb₂, heq.symm⟩).symm

/-- Complete characterization of `enumerateMCP`: a family `P` is emitted iff `P` is a maximal
clique-partition of `G`. -/
theorem enumerateMCP_iff_isMaximalCliquePartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {P : Finset (Finset V)} :
    P ∈ enumerateMCP clq S ↔ IsMaximalCliquePartition G P :=
  ⟨enumerateMCP_sound hclq hS, enumerateMCP_complete hclq hS⟩

/-- Exact cardinality formula: the length of `enumerateMCP clq S` equals the total number of
maximal clique-partitions of `G`. -/
theorem enumerateMCP_length_eq_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) :
    (enumerateMCP clq S).length =
      Nat.card { P : Finset (Finset V) // IsMaximalCliquePartition G P } := by
  have hnodup := enumerateMCP_nodup hclq hS
  let e : Fin (enumerateMCP clq S).length ≃
      { P : Finset (Finset V) // IsMaximalCliquePartition G P } :=
    { toFun := fun k ↦ ⟨(enumerateMCP clq S)[k],
        enumerateMCP_sound hclq hS (List.getElem_mem k.isLt)⟩
      invFun := fun P ↦ ⟨(enumerateMCP clq S).idxOf P.1,
        List.idxOf_lt_length_of_mem (enumerateMCP_complete hclq hS P.2)⟩
      left_inv := fun k ↦ Fin.ext (hnodup.idxOf_getElem k.val k.isLt)
      right_inv := fun P ↦ Subtype.ext (List.getElem_idxOf _) }
  rw [← Nat.card_fin (enumerateMCP clq S).length, Nat.card_congr e]

end RecursiveEnumerator

section RepairedStackMachine

variable {V : Type*}

/-- Stack frame storing the parent configuration `cfg` before processing `vert`, remaining suffix
`rem`, cumulative decision list `decs`, and remaining candidate indices `cands`. -/
@[ext]
structure SearchFrame (V : Type*) (m : ℕ) where
  /-- Current shared vertex being branched on. -/
  vert : V
  /-- Remaining shared vertices after `vert`. -/
  rem : List V
  /-- Parent configuration before assigning `vert`. -/
  cfg : Fin m → Finset V
  /-- Cumulative clique indices chosen along ancestors. -/
  decs : List (Fin m)
  /-- Remaining candidate clique indices in `V_ℓ` for `vert`. -/
  cands : List (Fin m)

/-- State of the repaired incremental DFS enumerator: holds the current leaf configuration (if any)
and the explicit ancestor frame stack. -/
@[ext]
structure RepairedSearchState (V : Type*) (m : ℕ) where
  /-- Current maximal-clique-partition configuration ready to yield (`none` when exhausted). -/
  current : Option (Fin m → Finset V)
  /-- Stack of active DFS frames preserving parent configurations. -/
  stack : List (SearchFrame V m)

/-- Weight of a single DFS frame, bounded strictly by powers of `m + 2`. -/
def frameWeight (m : ℕ) (f : SearchFrame V m) : ℕ :=
  (f.cands.length + 1) * (m + 2) ^ f.rem.length

/-- Definitional expansion of `frameWeight`. -/
lemma frameWeight_def (m : ℕ) (f : SearchFrame V m) :
    frameWeight m f = (f.cands.length + 1) * (m + 2) ^ f.rem.length := rfl

/-- Termination measure for `RepairedSearchState` frame stacks. -/
def stackWeight (m : ℕ) (stack : List (SearchFrame V m)) : ℕ :=
  (stack.map (frameWeight m)).sum

/-- Definitional expansion of `stackWeight`. -/
lemma stackWeight_def (m : ℕ) (stack : List (SearchFrame V m)) :
    stackWeight m stack = (stack.map (frameWeight m)).sum := rfl

private theorem stackWeight_pop_lt {m : ℕ} (f : SearchFrame V m) (rest : List (SearchFrame V m)) :
    stackWeight m rest < stackWeight m (f :: rest) := by
  have hw : 0 < frameWeight m f := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)
  simp only [stackWeight, List.map_cons, List.sum_cons]; omega

private theorem stackWeight_step_lt {m : ℕ} (vert : V) (rem : List V) (cfg : Fin m → Finset V)
    (decs : List (Fin m)) (i : Fin m) (is : List (Fin m)) (rest : List (SearchFrame V m)) :
    stackWeight m (⟨vert, rem, cfg, decs, is⟩ :: rest) <
      stackWeight m (⟨vert, rem, cfg, decs, i :: is⟩ :: rest) := by
  simp only [stackWeight, List.map_cons, List.sum_cons, frameWeight, List.length_cons]
  have hlt : (is.length + 1) * (m + 2) ^ rem.length <
      (is.length + 1 + 1) * (m + 2) ^ rem.length :=
    Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
  omega

private theorem stackWeight_push_lt [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (vert v' : V) (vs' : List V) (cfg : Fin m → Finset V)
    (decs : List (Fin m)) (i : Fin m) (is : List (Fin m)) (rest : List (SearchFrame V m)) :
    let cfg' := applyDecision vert i cfg
    let child : SearchFrame V m :=
      ⟨v', vs', cfg', i :: decs, candidateCliques clq rgd v' cfg'⟩
    stackWeight m (child :: ⟨vert, v' :: vs', cfg, decs, is⟩ :: rest) <
      stackWeight m (⟨vert, v' :: vs', cfg, decs, i :: is⟩ :: rest) := by
  dsimp only
  set cfg' := applyDecision vert i cfg
  set cands' := candidateCliques clq rgd v' cfg'
  simp only [stackWeight, List.map_cons, List.sum_cons, frameWeight, List.length_cons]
  have hc_len : cands'.length ≤ m := by
    dsimp only [cands', candidateCliques]
    exact (List.length_filter_le _ _).trans (by simp)
  have h1 : (cands'.length + 1) * (m + 2) ^ vs'.length < (m + 2) * (m + 2) ^ vs'.length :=
    Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
  have hpow_step : (m + 2) * (m + 2) ^ vs'.length = (m + 2) ^ (vs'.length + 1) := by
    rw [pow_succ']
  have h2 : (is.length + 1) * (m + 2) ^ (vs'.length + 1) + (m + 2) ^ (vs'.length + 1) =
      (is.length + 1 + 1) * (m + 2) ^ (vs'.length + 1) := by
    rw [← Nat.succ_mul]
  omega

/-- Advance the repaired DFS stack until either the next valid leaf configuration is found or the
stack is exhausted. -/
def repairedFindNextClique [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (stack : List (SearchFrame V m)) :
    Option (Fin m → Finset V) × List (SearchFrame V m) :=
  match stack with
  | [] => (none, [])
  | ⟨_, _, _, _, []⟩ :: rest => repairedFindNextClique clq rgd rest
  | ⟨vert, rem, cfg, decs, i :: is⟩ :: rest =>
    let cfg' := applyDecision vert i cfg
    let decs' := i :: decs
    if algoIsT1OrT2Exec clq rgd vert cfg' decs' then
      repairedFindNextClique clq rgd (⟨vert, rem, cfg, decs, is⟩ :: rest)
    else
      match rem with
      | [] => (some cfg', ⟨vert, [], cfg, decs, is⟩ :: rest)
      | v' :: vs' =>
        let cands' := candidateCliques clq rgd v' cfg'
        repairedFindNextClique clq rgd
          (⟨v', vs', cfg', decs', cands'⟩ :: ⟨vert, v' :: vs', cfg, decs, is⟩ :: rest)
termination_by stackWeight m stack
decreasing_by
  · exact stackWeight_pop_lt _ rest
  · exact stackWeight_step_lt vert rem cfg decs i is rest
  · exact stackWeight_push_lt clq rgd vert v' vs' cfg decs i is rest

/-- Definitional unfolding of `repairedFindNextClique`. -/
lemma repairedFindNextClique_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (stack : List (SearchFrame V m)) :
    repairedFindNextClique clq rgd stack =
      match stack with
      | [] => (none, [])
      | ⟨_, _, _, _, []⟩ :: rest => repairedFindNextClique clq rgd rest
      | ⟨vert, rem, cfg, decs, i :: is⟩ :: rest =>
        let cfg' := applyDecision vert i cfg
        let decs' := i :: decs
        if algoIsT1OrT2Exec clq rgd vert cfg' decs' then
          repairedFindNextClique clq rgd (⟨vert, rem, cfg, decs, is⟩ :: rest)
        else
          match rem with
          | [] => (some cfg', ⟨vert, [], cfg, decs, is⟩ :: rest)
          | v' :: vs' =>
            let cands' := candidateCliques clq rgd v' cfg'
            repairedFindNextClique clq rgd
              (⟨v', vs', cfg', decs', cands'⟩ :: ⟨vert, v' :: vs', cfg, decs, is⟩ :: rest) :=
  repairedFindNextClique.eq_def clq rgd stack

private def evalFrame [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (f : SearchFrame V m) : List (Fin m → Finset V) :=
  f.cands.flatMap fun i ↦
    let cfg' := applyDecision f.vert i f.cfg
    let decs' := i :: f.decs
    if algoIsT1OrT2Exec clq rgd f.vert cfg' decs' then []
    else enumerateConfigsAux clq rgd f.rem cfg' decs'

private def evalStack [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (stack : List (SearchFrame V m)) : List (Fin m → Finset V) :=
  stack.flatMap (evalFrame clq rgd)

private theorem repairedFindNextClique_aux [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (stack : List (SearchFrame V m)) :
    (stack ≠ [] → stackWeight m (repairedFindNextClique clq rgd stack).2 < stackWeight m stack) ∧
      match (repairedFindNextClique clq rgd stack).1 with
      | none => (repairedFindNextClique clq rgd stack).2 = [] ∧ evalStack clq rgd stack = []
      | some cfg => evalStack clq rgd stack =
          cfg :: evalStack clq rgd (repairedFindNextClique clq rgd stack).2 := by
  induction stack using (WellFounded.induction (InvImage.wf (stackWeight m) Nat.lt_wfRel.wf)) with
  | h stack ih =>
    rcases stack with _ | ⟨⟨vert, rem, cfg, decs, cands⟩, rest⟩
    · have hnil : repairedFindNextClique clq rgd [] = (none, []) := by
        rw [repairedFindNextClique.eq_def]
      refine ⟨fun h ↦ False.elim (h rfl), ?_⟩
      simp [hnil, evalStack]
    · rcases cands with _ | ⟨i, is⟩
      · have hpop : repairedFindNextClique clq rgd (⟨vert, rem, cfg, decs, []⟩ :: rest) =
            repairedFindNextClique clq rgd rest := by
          rw [repairedFindNextClique.eq_def]
        have hlt_rest := stackWeight_pop_lt ⟨vert, rem, cfg, decs, []⟩ rest
        obtain ⟨ih_lt, ih_spec⟩ := ih rest hlt_rest
        have heval : evalStack clq rgd (⟨vert, rem, cfg, decs, []⟩ :: rest) =
            evalStack clq rgd rest := by simp [evalStack, evalFrame]
        rw [hpop, heval]
        refine ⟨fun _ ↦ ?_, ih_spec⟩
        by_cases hr : rest = []
        · subst hr
          have hnil : repairedFindNextClique clq rgd [] = (none, []) := by
            rw [repairedFindNextClique.eq_def]
          rw [hnil]; simpa [stackWeight] using hlt_rest
        · exact (ih_lt hr).trans hlt_rest
      · have hlt_f' := stackWeight_step_lt vert rem cfg decs i is rest
        by_cases halgo : algoIsT1OrT2Exec clq rgd vert (applyDecision vert i cfg) (i :: decs) = true
        · have hstep : repairedFindNextClique clq rgd (⟨vert, rem, cfg, decs, i :: is⟩ :: rest) =
              repairedFindNextClique clq rgd (⟨vert, rem, cfg, decs, is⟩ :: rest) := by
            conv_lhs => rw [repairedFindNextClique.eq_def]
            simp [halgo]
          obtain ⟨ih_lt, ih_spec⟩ := ih _ hlt_f'
          have heval : evalStack clq rgd (⟨vert, rem, cfg, decs, i :: is⟩ :: rest) =
              evalStack clq rgd (⟨vert, rem, cfg, decs, is⟩ :: rest) := by
            simp [evalStack, evalFrame, halgo]
          rw [hstep, heval]
          exact ⟨fun _ ↦ (ih_lt (List.cons_ne_nil _ _)).trans hlt_f', ih_spec⟩
        · rcases rem with _ | ⟨v', vs'⟩
          · have hbase : repairedFindNextClique clq rgd (⟨vert, [], cfg, decs, i :: is⟩ :: rest) =
                (some (applyDecision vert i cfg), ⟨vert, [], cfg, decs, is⟩ :: rest) := by
              conv_lhs => rw [repairedFindNextClique.eq_def]
              simp [halgo]
            rw [hbase]
            refine ⟨fun _ ↦ hlt_f', ?_⟩
            simp [evalStack, evalFrame, halgo, enumerateConfigsAux_nil]
          · set cfg' := applyDecision vert i cfg
            set decs' := i :: decs
            set cands' := candidateCliques clq rgd v' cfg'
            set child : SearchFrame V m := ⟨v', vs', cfg', decs', cands'⟩
            have hpush : repairedFindNextClique clq rgd
                (⟨vert, v' :: vs', cfg, decs, i :: is⟩ :: rest) =
                repairedFindNextClique clq rgd
                  (child :: ⟨vert, v' :: vs', cfg, decs, is⟩ :: rest) := by
              conv_lhs => rw [repairedFindNextClique.eq_def]
              simp [halgo, child, cands', cfg', decs']
            have hlt_child := stackWeight_push_lt clq rgd vert v' vs' cfg decs i is rest
            obtain ⟨ih_lt, ih_spec⟩ := ih _ hlt_child
            have heval : evalStack clq rgd (⟨vert, v' :: vs', cfg, decs, i :: is⟩ :: rest) =
                evalStack clq rgd (child :: ⟨vert, v' :: vs', cfg, decs, is⟩ :: rest) := by
              simp [evalStack, List.flatMap_cons, evalFrame, halgo, enumerateConfigsAux_cons,
                child, cands', cfg', decs', List.append_assoc]
            rw [hpush, heval]
            exact ⟨fun _ ↦ (ih_lt (List.cons_ne_nil _ _)).trans hlt_child, ih_spec⟩

/-- Initialize the repaired incremental search state (`S = []` yields the root `clq` directly). -/
def repairedInitSearch [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) : RepairedSearchState V m :=
  match S with
  | [] => { current := some clq, stack := [] }
  | v :: vs =>
    let rgd := rigidCliquesExec clq
    let res := repairedFindNextClique clq rgd [⟨v, vs, clq, [], candidateCliques clq rgd v clq⟩]
    { current := res.1, stack := res.2 }

/-- Definitional expansion of `repairedInitSearch`. -/
lemma repairedInitSearch_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) :
    repairedInitSearch clq S =
      match S with
      | [] => { current := some clq, stack := [] }
      | v :: vs =>
        let rgd := rigidCliquesExec clq
        let res :=
          repairedFindNextClique clq rgd [⟨v, vs, clq, [], candidateCliques clq rgd v clq⟩]
        { current := res.1, stack := res.2 } := rfl

/-- Test whether the repaired search state has another configuration to emit. -/
def repairedHasNext {m : ℕ} (st : RepairedSearchState V m) : Bool :=
  st.current.isSome

/-- Definitional expansion of `repairedHasNext`. -/
lemma repairedHasNext_def {m : ℕ} (st : RepairedSearchState V m) :
    repairedHasNext st = st.current.isSome := rfl

@[simp, grind =]
theorem repairedHasNext_eq_true_iff {m : ℕ} {st : RepairedSearchState V m} :
    repairedHasNext st = true ↔ st.current.isSome := by
  simp [repairedHasNext_def]

/-- Emit the next configuration and advance the repaired search state. -/
def repairedNextCfg [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (st : RepairedSearchState V m) : Option (Fin m → Finset V) × RepairedSearchState V m :=
  match st.current with
  | none => (none, st)
  | some cfg =>
    let res := repairedFindNextClique clq rgd st.stack
    (some cfg, { current := res.1, stack := res.2 })

/-- Definitional expansion of `repairedNextCfg`. -/
lemma repairedNextCfg_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (st : RepairedSearchState V m) :
    repairedNextCfg clq rgd st =
      match st.current with
      | none => (none, st)
      | some cfg =>
        let res := repairedFindNextClique clq rgd st.stack
        (some cfg, { current := res.1, stack := res.2 }) := rfl

/-- Emit the next maximal clique-partition (`cfgRepr`) and advance the repaired search state. -/
def repairedNext [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (st : RepairedSearchState V m) : Option (Finset (Finset V)) × RepairedSearchState V m :=
  let step := repairedNextCfg clq rgd st
  (step.1.map cfgRepr, step.2)

/-- Definitional expansion of `repairedNext`. -/
lemma repairedNext_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (st : RepairedSearchState V m) :
    repairedNext clq rgd st =
      let step := repairedNextCfg clq rgd st
      (step.1.map cfgRepr, step.2) := rfl

/-- Drain all remaining configurations from a `RepairedSearchState`. -/
def runRepairedSearchLoop [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (st : RepairedSearchState V m) : List (Fin m → Finset V) :=
  match st with
  | ⟨none, _⟩ => []
  | ⟨some cfg, stack⟩ =>
    let res := repairedFindNextClique clq rgd stack
    cfg :: runRepairedSearchLoop clq rgd { current := res.1, stack := res.2 }
termination_by (if st.current.isSome then 1 else 0) + stackWeight m st.stack
decreasing_by
  by_cases hst : stack = []
  · subst hst
    have hnil : repairedFindNextClique clq rgd [] = (none, []) := by
      rw [repairedFindNextClique.eq_def]
    simp [hnil, stackWeight]
  · have hlt := (repairedFindNextClique_aux clq rgd stack).1 hst
    have hbool : (if (repairedFindNextClique clq rgd stack).1.isSome then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    simp only [Option.isSome_some, ↓reduceIte]
    omega

/-- Definitional unfolding of `runRepairedSearchLoop`. -/
lemma runRepairedSearchLoop_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (st : RepairedSearchState V m) :
    runRepairedSearchLoop clq rgd st =
      match st with
      | ⟨none, _⟩ => []
      | ⟨some cfg, stack⟩ =>
        let res := repairedFindNextClique clq rgd stack
        cfg :: runRepairedSearchLoop clq rgd { current := res.1, stack := res.2 } :=
  runRepairedSearchLoop.eq_def clq rgd st

/-- Execute the repaired search machine from start to exhaustion, returning configurations. -/
def runRepairedSearchConfigs [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) : List (Fin m → Finset V) :=
  runRepairedSearchLoop clq (rigidCliquesExec clq) (repairedInitSearch clq S)

/-- Definitional expansion of `runRepairedSearchConfigs`. -/
lemma runRepairedSearchConfigs_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) :
    runRepairedSearchConfigs clq S =
      runRepairedSearchLoop clq (rigidCliquesExec clq) (repairedInitSearch clq S) := rfl

/-- Execute the repaired search machine from start to exhaustion, returning clique-partitions. -/
def runRepairedSearch [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) : List (Finset (Finset V)) :=
  (runRepairedSearchConfigs clq S).map cfgRepr

/-- Definitional expansion of `runRepairedSearch`. -/
lemma runRepairedSearch_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) :
    runRepairedSearch clq S = (runRepairedSearchConfigs clq S).map cfgRepr := rfl

private theorem runRepairedSearchLoop_eq_evalStack [DecidableEq V] {m : ℕ}
    (clq : Fin m → Finset V) (rgd : Finset (Fin m)) (st : RepairedSearchState V m) :
    runRepairedSearchLoop clq rgd st =
      match st.current with
      | none => []
      | some cfg => cfg :: evalStack clq rgd st.stack := by
  induction st using (WellFounded.induction
      (InvImage.wf (fun s : RepairedSearchState V m ↦
        (if s.current.isSome then 1 else 0) + stackWeight m s.stack) Nat.lt_wfRel.wf)) with
  | h st ih =>
    rcases st with ⟨_ | cfg, stack⟩
    · rw [runRepairedSearchLoop.eq_1]
    · rw [runRepairedSearchLoop.eq_2]
      dsimp only
      let res := repairedFindNextClique clq rgd stack
      have hdec : (if res.1.isSome then 1 else 0) + stackWeight m res.2 <
          (if (some cfg : Option (Fin m → Finset V)).isSome then 1 else 0) +
            stackWeight m stack := by
        by_cases hst : stack = []
        · subst hst
          have hnil : repairedFindNextClique clq rgd [] = (none, []) := by
            rw [repairedFindNextClique.eq_def]
          simp [res, hnil, stackWeight]
        · have hlt : stackWeight m res.2 < stackWeight m stack :=
            (repairedFindNextClique_aux clq rgd stack).1 hst
          have hbool : (if res.1.isSome then 1 else 0) ≤ 1 := by split_ifs <;> omega
          simp only [Option.isSome_some, ↓reduceIte]
          omega
      rw [ih { current := res.1, stack := res.2 } hdec]
      have hspec := (repairedFindNextClique_aux clq rgd stack).2
      rcases hres : res.1 with _ | cfg'
      · simp only [res, hres] at hspec; simp [hspec.2]
      · simp only [res, hres] at hspec; simp [res, hspec]

/-- The repaired stack-based search machine outputs the exact same configuration list as
`enumerateConfigs`. -/
theorem runRepairedSearchConfigs_eq_enumerateConfigs [Fintype V] [DecidableEq V] {m : ℕ}
    (clq : Fin m → Finset V) (S : List V) :
    runRepairedSearchConfigs clq S = enumerateConfigs clq S := by
  cases S with
  | nil =>
    simp [runRepairedSearchConfigs, repairedInitSearch, runRepairedSearchLoop_eq_evalStack,
      evalStack, enumerateConfigs_def]
  | cons v vs =>
    simp only [runRepairedSearchConfigs, repairedInitSearch, runRepairedSearchLoop_eq_evalStack]
    set rgd := rigidCliquesExec clq
    set root : SearchFrame V m := ⟨v, vs, clq, [], candidateCliques clq rgd v clq⟩
    have hspec := (repairedFindNextClique_aux clq rgd [root]).2
    have heval : evalStack clq rgd [root] = enumerateConfigs clq (v :: vs) := by
      simp only [evalStack, evalFrame, root, enumerateConfigs_def, enumerateConfigsAux_cons,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show rgd = rigidCliquesExec clq from rfl]
    rcases hres : (repairedFindNextClique clq rgd [root]).1 with _ | cfg
    · simp only [hres] at hspec
      exact heval.symm ▸ hspec.2.symm
    · simp only [hres] at hspec
      rw [← heval]
      exact hspec.symm

/-- The repaired stack-based search machine outputs the exact same list of maximal
clique-partitions as `enumerateMCP`. -/
theorem runRepairedSearch_eq_enumerateMCP [Fintype V] [DecidableEq V] {m : ℕ}
    (clq : Fin m → Finset V) (S : List V) :
    runRepairedSearch clq S = enumerateMCP clq S := by
  rw [runRepairedSearch, enumerateMCP_def, runRepairedSearchConfigs_eq_enumerateConfigs]

end RepairedStackMachine

section LiteralPaperPseudocodeAndErrata

variable {V : Type*}

/-- Mutable search state modeling the array-based imperative enumerator: 1-based depth `ℓ`,
configuration array `cfg[1..s]`, 1-based decision array `choice[1..s]`, and the `cfg[1] == null`
termination flag. -/
@[ext]
structure PaperSearchState (V : Type*) (m : ℕ) where
  /-- Current 1-based search depth `ℓ`. -/
  depth : ℕ
  /-- Mutable array `cfg[1..s]` (0-indexed in `cfgs`). -/
  cfgs : List (Fin m → Finset V)
  /-- Mutable array `choice[1..s]` (0 = unassigned, `k.val + 1` = clique `k`). -/
  choices : List ℕ
  /-- Flag recording whether `cfg[1] == null`. -/
  hasNull : Bool

/-- Convert the 1-based prefix `choice[1..ℓ]` to a `Finset (Fin m)`. -/
def paperChoicesToFinset {m : ℕ} (choices : List ℕ) (ℓ : ℕ) : Finset (Fin m) :=
  ((choices.take ℓ).filterMap fun c ↦
    if h : 0 < c ∧ c - 1 < m then some ⟨c - 1, h.2⟩ else none).toFinset

/-- Definitional expansion of `paperChoicesToFinset`. -/
lemma paperChoicesToFinset_def {m : ℕ} (choices : List ℕ) (ℓ : ℕ) :
    paperChoicesToFinset choices ℓ =
      ((choices.take ℓ).filterMap fun c ↦
        if h : 0 < c ∧ c - 1 < m then some ⟨c - 1, h.2⟩ else none).toFinset := rfl

/-- Literal `isT1orT2` pruning procedure reading cumulative choices from `choices[1..ℓ]`. -/
def paperIsT1OrT2 [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (v : V) (cfg : Fin m → Finset V) (ℓ : ℕ) (choices : List ℕ) : Bool :=
  let I : Finset (Fin m) := paperChoicesToFinset choices ℓ \ rgd
  let J : Finset (Fin m) := I ∩ cliquesOfVertexExec clq v
  decide <| ∃ j ∈ J,
    (cliquesOfSetExec clq (cfg j) ∩ rgd).Nonempty ∨
      (∃ i : Fin m, j < i ∧ i ∈ cliquesOfSetExec clq (cfg j)) ∨
      (∃ i ∈ I, if i ∈ J then
        j < i ∧ (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty
      else (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty)

/-- Definitional expansion of `paperIsT1OrT2`. -/
lemma paperIsT1OrT2_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (v : V) (cfg : Fin m → Finset V) (ℓ : ℕ) (choices : List ℕ) :
    paperIsT1OrT2 clq rgd v cfg ℓ choices =
      let I : Finset (Fin m) := paperChoicesToFinset choices ℓ \ rgd
      let J : Finset (Fin m) := I ∩ cliquesOfVertexExec clq v
      decide (∃ j ∈ J,
        (cliquesOfSetExec clq (cfg j) ∩ rgd).Nonempty ∨
          (∃ i : Fin m, j < i ∧ i ∈ cliquesOfSetExec clq (cfg j)) ∨
          (∃ i ∈ I, if i ∈ J then
            j < i ∧ (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty
          else (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty)) := rfl

/-- Acceptance characterization of `paperIsT1OrT2`. -/
theorem paperIsT1OrT2_eq_true_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {rgd : Finset (Fin m)} {v : V} {cfg : Fin m → Finset V} {ℓ : ℕ} {choices : List ℕ} :
    paperIsT1OrT2 clq rgd v cfg ℓ choices = true ↔
      let I : Finset (Fin m) := paperChoicesToFinset choices ℓ \ rgd
      let J : Finset (Fin m) := I ∩ cliquesOfVertexExec clq v
      ∃ j ∈ J,
        (cliquesOfSetExec clq (cfg j) ∩ rgd).Nonempty ∨
          (∃ i : Fin m, j < i ∧ i ∈ cliquesOfSetExec clq (cfg j)) ∨
          (∃ i ∈ I, if i ∈ J then
            j < i ∧ (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty
          else (cliquesOfSetExec clq (cfg i) ∩ cliquesOfSetExec clq (cfg j)).Nonempty) := by
  rw [paperIsT1OrT2_def, decide_eq_true_eq]

/-- Computable upper bound on remaining iterations of the array-based search `while` loop. -/
def paperLoopWeight (s m ℓ : ℕ) (choices : List ℕ) : ℕ :=
  if ℓ = 0 ∨ s < ℓ then 0
  else ((List.range ℓ).map fun k ↦
    (m - min m (choices.getD k 0) + 1) * (m + 2) ^ (s - 1 - k)).sum

/-- Definitional expansion of `paperLoopWeight`. -/
lemma paperLoopWeight_def (s m ℓ : ℕ) (choices : List ℕ) :
    paperLoopWeight s m ℓ choices =
      if ℓ = 0 ∨ s < ℓ then 0
      else ((List.range ℓ).map fun k ↦
        (m - min m (choices.getD k 0) + 1) * (m + 2) ^ (s - 1 - k)).sum := rfl

/-- Fuel-bounded structural implementation of the array-based `while ℓ ≥ 1` loop with in-place
overwriting of `cfgs[ℓ - 1]`. -/
def paperLoopFuel [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) : ℕ → ℕ → List (Fin m → Finset V) → List ℕ → PaperSearchState V m
  | 0, _, cfgs, choices => { depth := 0, cfgs := cfgs, choices := choices, hasNull := true }
  | fuel + 1, ℓ, cfgs, choices =>
    if h : ℓ = 0 ∨ S.length < ℓ ∨ choices.length ≤ ℓ - 1 then
      { depth := 0, cfgs := cfgs, choices := choices, hasNull := true }
    else
      let v := S[ℓ - 1]'(by omega)
      let curCfg := cfgs.getD (ℓ - 1) clq
      let curChoice := choices.getD (ℓ - 1) 0
      let V_l := (List.finRange m).filter fun k ↦
        v ∈ clq k ∧ curChoice < k.val + 1 ∧ (k ∈ rgd ∨ (cliquesOfSetExec clq (curCfg k) ∩ rgd) = ∅)
      match V_l with
      | [] => paperLoopFuel clq rgd S fuel (ℓ - 1) cfgs (choices.set (ℓ - 1) 0)
      | i :: _ =>
        let choices' := choices.set (ℓ - 1) (i.val + 1)
        let cfg' : Fin m → Finset V := fun k ↦
          if k ∈ cliquesOfVertexExec clq v ∧ k ≠ i then (curCfg k).erase v else curCfg k
        let cfgs' := cfgs.set (ℓ - 1) cfg'
        if paperIsT1OrT2 clq rgd v cfg' ℓ choices' then
          paperLoopFuel clq rgd S fuel ℓ cfgs' choices'
        else if ℓ = S.length then
          { depth := ℓ, cfgs := cfgs', choices := choices', hasNull := false }
        else
          paperLoopFuel clq rgd S fuel (ℓ + 1) (cfgs'.set ℓ cfg') choices'

/-- Base-case expansion of `paperLoopFuel` when fuel reaches zero. -/
@[simp]
lemma paperLoopFuel_zero [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) (ℓ : ℕ) (cfgs : List (Fin m → Finset V)) (choices : List ℕ) :
    paperLoopFuel clq rgd S 0 ℓ cfgs choices =
      { depth := 0, cfgs := cfgs, choices := choices, hasNull := true } := rfl

/-- Definitional unfolding of `paperLoopFuel`. -/
lemma paperLoopFuel_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) (fuel ℓ : ℕ) (cfgs : List (Fin m → Finset V)) (choices : List ℕ) :
    paperLoopFuel clq rgd S fuel ℓ cfgs choices =
      match fuel with
      | 0 => { depth := 0, cfgs := cfgs, choices := choices, hasNull := true }
      | fuel + 1 =>
        if _ : ℓ = 0 ∨ S.length < ℓ ∨ choices.length ≤ ℓ - 1 then
          { depth := 0, cfgs := cfgs, choices := choices, hasNull := true }
        else
          let v := S[ℓ - 1]'(by omega)
          let curCfg := cfgs.getD (ℓ - 1) clq
          let curChoice := choices.getD (ℓ - 1) 0
          let V_l := (List.finRange m).filter fun k ↦
            v ∈ clq k ∧ curChoice < k.val + 1 ∧
              (k ∈ rgd ∨ (cliquesOfSetExec clq (curCfg k) ∩ rgd) = ∅)
          match V_l with
          | [] => paperLoopFuel clq rgd S fuel (ℓ - 1) cfgs (choices.set (ℓ - 1) 0)
          | i :: _ =>
            let choices' := choices.set (ℓ - 1) (i.val + 1)
            let cfg' : Fin m → Finset V := fun k ↦
              if k ∈ cliquesOfVertexExec clq v ∧ k ≠ i then (curCfg k).erase v else curCfg k
            let cfgs' := cfgs.set (ℓ - 1) cfg'
            if paperIsT1OrT2 clq rgd v cfg' ℓ choices' then
              paperLoopFuel clq rgd S fuel ℓ cfgs' choices'
            else if ℓ = S.length then
              { depth := ℓ, cfgs := cfgs', choices := choices', hasNull := false }
            else
              paperLoopFuel clq rgd S fuel (ℓ + 1) (cfgs'.set ℓ cfg') choices' := by
  cases fuel <;> rfl

/-- Literal `findNextClique` procedure guarded by `0 < S.length`. -/
def paperFindNextClique [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) (st : PaperSearchState V m) : PaperSearchState V m :=
  if 0 < S.length then
    let fuel := paperLoopWeight S.length m st.depth st.choices + 1
    paperLoopFuel clq rgd S fuel st.depth st.cfgs st.choices
  else { st with cfgs := st.cfgs, hasNull := true }

/-- Definitional expansion of `paperFindNextClique`. -/
lemma paperFindNextClique_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (S : List V) (st : PaperSearchState V m) :
    paperFindNextClique clq rgd S st =
      if 0 < S.length then
        let fuel := paperLoopWeight S.length m st.depth st.choices + 1
        paperLoopFuel clq rgd S fuel st.depth st.cfgs st.choices
      else { st with cfgs := st.cfgs, hasNull := true } := rfl

/-- Literal `initSearch` procedure initializing `cfgs`, `choices`, and calling
`paperFindNextClique`. -/
def paperInitSearch [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V) :
    PaperSearchState V m :=
  let s := S.length
  let st₀ : PaperSearchState V m :=
    { depth := 1
      cfgs := List.replicate (max s 1) clq
      choices := List.replicate s 0
      hasNull := false }
  paperFindNextClique clq (rigidCliquesExec clq) S st₀

/-- Definitional expansion of `paperInitSearch`. -/
lemma paperInitSearch_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) :
    paperInitSearch clq S =
      let s := S.length
      let st₀ : PaperSearchState V m :=
        { depth := 1
          cfgs := List.replicate (max s 1) clq
          choices := List.replicate s 0
          hasNull := false }
      paperFindNextClique clq (rigidCliquesExec clq) S st₀ := rfl

/-- Literal `hasNext` predicate testing `!st.hasNull`. -/
def paperHasNext {m : ℕ} (st : PaperSearchState V m) : Bool :=
  !st.hasNull

/-- Definitional expansion of `paperHasNext`. -/
lemma paperHasNext_def {m : ℕ} (st : PaperSearchState V m) :
    paperHasNext st = !st.hasNull := rfl

@[simp, grind =]
theorem paperHasNext_eq_true_iff {m : ℕ} {st : PaperSearchState V m} :
    paperHasNext st = true ↔ st.hasNull = false := by
  simp [paperHasNext_def]

/-- Literal `next` procedure returning `cfgRepr (cfg[ℓ])` and advancing via
`paperFindNextClique`. -/
def paperNext [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) (st : PaperSearchState V m) :
    Option (Finset (Finset V)) × PaperSearchState V m :=
  if st.hasNull then (none, st)
  else
    let result := cfgRepr (st.cfgs.getD (st.depth - 1) clq)
    let st' := paperFindNextClique clq rgd S st
    (some result, st')

/-- Definitional expansion of `paperNext`. -/
lemma paperNext_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) (st : PaperSearchState V m) :
    paperNext clq rgd S st =
      if st.hasNull then (none, st)
      else
        let result := cfgRepr (st.cfgs.getD (st.depth - 1) clq)
        let st' := paperFindNextClique clq rgd S st
        (some result, st') := rfl

/-- Computable fuel-bounded driver draining `paperNext` while `paperHasNext` holds. -/
def paperRunSearchFuel [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (rgd : Finset (Fin m))
    (S : List V) : ℕ → PaperSearchState V m → List (Finset (Finset V))
  | 0, _ => []
  | fuel + 1, st =>
    if st.hasNull then []
    else
      let step := paperNext clq rgd S st
      match step.1 with
      | none => []
      | some P => P :: paperRunSearchFuel clq rgd S fuel step.2

/-- Base-case expansion of `paperRunSearchFuel` when fuel reaches zero. -/
@[simp]
lemma paperRunSearchFuel_zero [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (S : List V) (st : PaperSearchState V m) :
    paperRunSearchFuel clq rgd S 0 st = [] := rfl

/-- Definitional unfolding of `paperRunSearchFuel`. -/
lemma paperRunSearchFuel_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (rgd : Finset (Fin m)) (S : List V) (fuel : ℕ) (st : PaperSearchState V m) :
    paperRunSearchFuel clq rgd S fuel st =
      match fuel with
      | 0 => []
      | fuel + 1 =>
        if st.hasNull then []
        else
          let step := paperNext clq rgd S st
          match step.1 with
          | none => []
          | some P => P :: paperRunSearchFuel clq rgd S fuel step.2 := by
  cases fuel <;> rfl

/-- Execute the literal array-based state machine from `paperInitSearch` until `paperHasNext`
becomes `false`. -/
def paperRunSearch [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V) :
    List (Finset (Finset V)) :=
  let st := paperInitSearch clq S
  let fuel := paperLoopWeight S.length m st.depth st.choices + 2
  paperRunSearchFuel clq (rigidCliquesExec clq) S fuel st

/-- Definitional expansion of `paperRunSearch`. -/
lemma paperRunSearch_def [Fintype V] [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V)
    (S : List V) :
    paperRunSearch clq S =
      let st := paperInitSearch clq S
      let fuel := paperLoopWeight S.length m st.depth st.choices + 2
      paperRunSearchFuel clq (rigidCliquesExec clq) S fuel st := rfl

/-- **Discrepancy on empty shared-vertex lists (`s = 0`)**: on `K_3` (`Fin 3`, complete graph),
there are no shared vertices (`S = []`), and `{Finset.univ}` is the unique maximal clique-partition,
yet `paperInitSearch` falls through `0 < S.length` to `hasNull = true` and `paperRunSearch`
returns `[]`, whereas `enumerateMCP` returns `[{Finset.univ}]`. -/
theorem paper_s_zero_counterexample :
    ∃ (m : ℕ) (G : SimpleGraph (Fin 3)) (clq : Fin m → Finset (Fin 3)) (S : List (Fin 3)),
      IsMaximalCliqueEnum G clq ∧ IsSharedVertList clq S ∧
        IsMaximalCliquePartition G {Finset.univ} ∧
        (paperInitSearch clq S).hasNull = true ∧
        paperRunSearch clq S = [] ∧
        enumerateMCP clq S = [{Finset.univ}] := by
  let G : SimpleGraph (Fin 3) := ⊤
  let clq : Fin 1 → Finset (Fin 3) := fun _ ↦ Finset.univ
  let S : List (Fin 3) := []
  have hclq : IsMaximalCliqueEnum G clq := by
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun C ↦ ?_⟩
    rw [isMaximalClique_iff_forall_notMem]
    have hdec : (∃ i : Fin 1, clq i = C) ↔
        (C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
          ∀ x : Fin 3, x ∉ C → ∃ y ∈ C, ¬ G.Adj x y) := by
      revert C; decide
    exact hdec
  have hS : IsSharedVertList clq S := by
    refine ⟨List.nodup_nil, fun v ↦ ?_⟩
    have hv : v ∈ S ↔ 1 < (Finset.univ.filter fun i : Fin 1 ↦ v ∈ clq i).card := by
      revert v; decide
    rw [hv, cliqueMult_def, cliquesOfVertex_def]
  have hP : IsMaximalCliquePartition G {Finset.univ} := by
    rw [isMaximalCliquePartition_iff, isCliquePartition_iff, isCliqueCover_iff, isCover_iff]
    refine ⟨⟨⟨⟨by decide, by decide⟩, fun C hC ↦ ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.mp hC]
      intro x _ y _ hxy
      exact hxy
    · intro C₁ hC₁ C₂ hC₂ hne
      exact False.elim (hne ((Finset.mem_singleton.mp (Finset.mem_coe.mp hC₁)).trans
        (Finset.mem_singleton.mp (Finset.mem_coe.mp hC₂)).symm))
    · intro C₁ hC₁ C₂ hC₂ hne _
      exact hne ((Finset.mem_singleton.mp hC₁).trans (Finset.mem_singleton.mp hC₂).symm)
  have hnull : (paperInitSearch clq S).hasNull = true := by decide
  have hpaper : paperRunSearch clq S = [] := by decide
  have henum : enumerateMCP clq S = [{Finset.univ}] := by decide
  exact ⟨1, G, clq, S, hclq, hS, hP, hnull, hpaper, henum⟩

/-- **Discrepancy from in-place configuration mutation**: on `P_3` (`Fin 3`, path `0 - 1 - 2` with
`clq = [{0, 1}, {1, 2}]` and `S = [1]`), overwriting `cfg[ℓ]` in place inside `findNextClique`
causes the second branch at `ℓ = 1` to erase `1` from an already-mutated configuration, so
`paperRunSearch` emits the non-cover `{{0}, {2}}` and omits the valid maximal clique-partition
`{{0}, {1, 2}}`, whereas `enumerateMCP` enumerates `[{{0, 1}, {2}}, {{0}, {1, 2}}]`. -/
theorem paper_inplace_mutation_counterexample :
    ∃ (m : ℕ) (G : SimpleGraph (Fin 3)) (clq : Fin m → Finset (Fin 3)) (S : List (Fin 3)),
      IsMaximalCliqueEnum G clq ∧ IsSharedVertList clq S ∧
        ({{0}, {2}} : Finset (Finset (Fin 3))) ∈ paperRunSearch clq S ∧
        ¬ IsCover (Fin 3) ({{0}, {2}} : Finset (Finset (Fin 3))) ∧
        ¬ IsMaximalCliquePartition G ({{0}, {2}} : Finset (Finset (Fin 3))) ∧
        IsMaximalCliquePartition G ({{0}, {1, 2}} : Finset (Finset (Fin 3))) ∧
        ({{0}, {1, 2}} : Finset (Finset (Fin 3))) ∉ paperRunSearch clq S ∧
        enumerateMCP clq S = [{{0, 1}, {2}}, {{0}, {1, 2}}] := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b : Fin 3 ↦ a.val + 1 = b.val
  let clq : Fin 2 → Finset (Fin 3) := fun
    | 0 => {0, 1}
    | 1 => {1, 2}
  let S : List (Fin 3) := [1]
  have hclq : IsMaximalCliqueEnum G clq := by
    refine ⟨by decide, fun C ↦ ?_⟩
    rw [isMaximalClique_iff_forall_notMem]
    have hdec : (∃ i : Fin 2, clq i = C) ↔
        (C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧
          ∀ x : Fin 3, x ∉ C → ∃ y ∈ C, ¬ G.Adj x y) := by
      revert C; decide
    exact hdec
  have hS : IsSharedVertList clq S := by
    refine ⟨by decide, fun v ↦ ?_⟩
    have hv : v ∈ S ↔ 1 < (Finset.univ.filter fun i : Fin 2 ↦ v ∈ clq i).card := by
      revert v; decide
    rw [hv, cliqueMult_def, cliquesOfVertex_def]
  have hmem_bad : ({{0}, {2}} : Finset (Finset (Fin 3))) ∈ paperRunSearch clq S := by decide
  have hnot_cov : ¬ IsCover (Fin 3) ({{0}, {2}} : Finset (Finset (Fin 3))) := by
    rw [isCover_iff]
    decide
  have hnot_mcp : ¬ IsMaximalCliquePartition G ({{0}, {2}} : Finset (Finset (Fin 3))) :=
    fun h ↦ hnot_cov h.1.1.1
  have hgood_mcp : IsMaximalCliquePartition G ({{0}, {1, 2}} : Finset (Finset (Fin 3))) := by
    rw [isMaximalCliquePartition_iff, isCliquePartition_iff, isCliqueCover_iff, isCover_iff]
    refine ⟨⟨⟨⟨by decide, by decide⟩, fun C hC ↦ ?_⟩, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hC with rfl | hC2
      · simp at hx hy; omega
      · rw [Finset.mem_singleton] at hC2; subst hC2
        have hcl : ∀ a ∈ ({1, 2} : Finset (Fin 3)), ∀ b ∈ ({1, 2} : Finset (Fin 3)),
            a ≠ b → G.Adj a b := by decide
        exact hcl x hx y hy hxy
    · intro C₁ hC₁ C₂ hC₂ hne
      have hdisj : ∀ A ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3))),
          ∀ B ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3))), A ≠ B → Disjoint A B := by decide
      exact hdisj C₁ hC₁ C₂ hC₂ hne
    · intro C₁ hC₁ C₂ hC₂ hne hcl
      have hncl : ∀ A ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3))),
          ∀ B ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3))), A ≠ B →
            ¬ ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → G.Adj x y := by decide
      exact hncl C₁ hC₁ C₂ hC₂ hne fun x hx y hy hxy ↦
        hcl (by simpa [Finset.mem_coe] using hx) (by simpa [Finset.mem_coe] using hy) hxy
  have hnot_mem : ({{0}, {1, 2}} : Finset (Finset (Fin 3))) ∉ paperRunSearch clq S := by decide
  have henum : enumerateMCP clq S = [{{0, 1}, {2}}, {{0}, {1, 2}}] := by decide
  exact ⟨2, G, clq, S, hclq, hS, hmem_bad, hnot_cov, hnot_mcp, hgood_mcp, hnot_mem, henum⟩

end LiteralPaperPseudocodeAndErrata

end Papers.arxiv_2309_13800

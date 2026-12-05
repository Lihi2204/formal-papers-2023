module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Neil McKay, "Ordinal Sums
   of Numbers", arXiv:2305.16516 (v1), https://arxiv.org/abs/2305.16516v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.Dyadic.ShortSurreal
public import PaperLib.SetTheory.Game.OrdinalSum

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Blue-Red Hackenbush and Teetering Towers

This module formalizes the combinatorial game rulesets introduced in Section 1 and Section 3 of
`arXiv:2305.16516v1` ("Ordinal Sums of Numbers" by Alexander Clow and Neil McKay) under standard
Lean axioms:

1. **Blue-Red Hackenbush (`HackenbushColor`, `HackenbushEdge`, `HackenbushGraph`)**: finite rooted
   2-colored graphs on `ℕ` vertices (with root `0`), reachability-based pruning of edges
   disconnected from `0`, well-founded conversion `HackenbushGraph.toPGame` to `SetTheory.PGame`,
   and the exact structural `Relabelling` decomposing the Figure 1 graph `figHackenbushG` as the
   ordinal sum `figHackenbushH.toPGame.ordinalSum figHackenbushK.toPGame`.
2. **Stories and special integer forms (`Story`, `specialZero`, `specialInt`)**: two-colored
   stories `b + (-r)` with `Story.toPGame`, shortness, numericity, Conway equivalence with
   `intToPGame s.value`, move characterizations, and the special forms `\underline{0} = 1 - 1`
   (`specialZero`) and `\underline{k} = k + \underline{0}` (`specialInt`).
3. **Teetering Towers (`Tower`, `TeeteringPosition`) and Figures 2–3**: iterated ordinal-sum
   semantics `Tower.toPGame`, direct brick-and-above-story removal semantics `Tower.brickPGame`,
   the structural `Relabelling` and `EquivModDom` bridge between them, disjunctive-sum game
   positions `TeeteringPosition.toPGame` (with `IsShort` and `IsNumeric` instances), and the
   concrete Figure 2 (`figSumOfTowers`) and Figure 3 (`figHackenbushTowers`) positions.

## Main declarations

- `Papers.arxiv_2305_16516.HackenbushColor`,
  `Papers.arxiv_2305_16516.HackenbushEdge`,
  `Papers.arxiv_2305_16516.HackenbushGraph`,
  `Papers.arxiv_2305_16516.HackenbushGraph.prune`,
  `Papers.arxiv_2305_16516.HackenbushGraph.toPGame`,
  `Papers.arxiv_2305_16516.figHackenbushH`,
  `Papers.arxiv_2305_16516.figHackenbushK`,
  `Papers.arxiv_2305_16516.figHackenbushG`,
  `Papers.arxiv_2305_16516.figHackenbushG_relabelling`: Blue-Red Hackenbush and the Figure 1
  ordinal sum decomposition.
- `Papers.arxiv_2305_16516.Story`,
  `Papers.arxiv_2305_16516.Story.value`,
  `Papers.arxiv_2305_16516.Story.toPGame`,
  `Papers.arxiv_2305_16516.Story.toPGame_equiv_intToPGame`,
  `Papers.arxiv_2305_16516.specialZero`,
  `Papers.arxiv_2305_16516.specialInt`: Teetering Towers stories and `\underline{0}`,
  `\underline{k}` pre-games.
- `Papers.arxiv_2305_16516.Tower`,
  `Papers.arxiv_2305_16516.Tower.toPGame`,
  `Papers.arxiv_2305_16516.Tower.brickPGame`,
  `Papers.arxiv_2305_16516.Tower.brickPGameRelabelling`,
  `Papers.arxiv_2305_16516.Tower.brickPGame_equivModDom_toPGame`,
  `Papers.arxiv_2305_16516.TeeteringPosition`,
  `Papers.arxiv_2305_16516.TeeteringPosition.toPGame`,
  `Papers.arxiv_2305_16516.figSumOfTowers`,
  `Papers.arxiv_2305_16516.figHackenbushTowers`: towers, direct brick-removal semantics,
  disjunctive positions, and Figures 2–3.

## Source correspondence

- `arXiv:2305.16516v1`, Section 1 (`Fig: Hackenbush`): `HackenbushColor`, `HackenbushEdge`,
  `HackenbushGraph`, `HackenbushGraph.prune`, `HackenbushGraph.toPGame`, `figHackenbushH`,
  `figHackenbushK`, `figHackenbushG`, `figHackenbushG_relabelling`.
- `arXiv:2305.16516v1`, Section 1 (`SumOfTowers`, `HackenbushTowers`): `Story`, `Tower`,
  `Tower.toPGame`, `Tower.brickPGame`, `Tower.brickPGame_equivModDom_toPGame`,
  `TeeteringPosition`, `TeeteringPosition.toPGame`, `figSumOfTowers`, `figHackenbushTowers`.
- `arXiv:2305.16516v1`, Section 3 (`\underline{0}`, `\underline{k}`): `specialZero`,
  `specialZero_eq_story`, `specialInt`, `specialInt_isShort`, `specialInt_isNumeric`,
  `specialInt_equiv`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

/-! ### 1. Blue-Red Hackenbush and the Figure 1 ordinal sum -/

/-- Edge color in Blue-Red Hackenbush: Left deletes `blue` edges and Right deletes `red` edges. -/
inductive HackenbushColor : Type
  | blue : HackenbushColor
  | red : HackenbushColor
  deriving DecidableEq

/-- An undirected edge in a Blue-Red Hackenbush graph with endpoints `src`, `dst : ℕ` and color
`color`. -/
@[ext]
structure HackenbushEdge : Type where
  /-- First endpoint vertex in `ℕ`. -/
  src : ℕ
  /-- Second endpoint vertex in `ℕ`. -/
  dst : ℕ
  /-- Player color of the edge (`blue` for Left, `red` for Right). -/
  color : HackenbushColor
  deriving DecidableEq

/-- A finite Blue-Red Hackenbush graph on `ℕ` vertices rooted at vertex `0`, given by its list of
colored edges. -/
@[ext]
structure HackenbushGraph : Type where
  /-- Edge list defining the finite rooted Hackenbush graph. -/
  edges : List HackenbushEdge
  deriving DecidableEq

namespace HackenbushGraph

/-- Undirected adjacency relation between vertices induced by an edge list `edges`. -/
def Adj (edges : List HackenbushEdge) (u v : ℕ) : Prop :=
  ∃ e ∈ edges, (e.src = u ∧ e.dst = v) ∨ (e.dst = u ∧ e.src = v)

/-- Definitional unfolding of `Adj`. -/
theorem adj_def (edges : List HackenbushEdge) (u v : ℕ) :
    Adj edges u v = (∃ e ∈ edges, (e.src = u ∧ e.dst = v) ∨ (e.dst = u ∧ e.src = v)) := rfl

/-- Vertex `v` is reachable from the root `0` in `edges` via undirected paths. -/
def Reachable (edges : List HackenbushEdge) (v : ℕ) : Prop :=
  Relation.ReflTransGen (Adj edges) 0 v

/-- Definitional unfolding of `Reachable`. -/
theorem reachable_def (edges : List HackenbushEdge) (v : ℕ) :
    Reachable edges v = Relation.ReflTransGen (Adj edges) 0 v := rfl

/-- Root `0` is always reachable from itself. -/
theorem reachable_zero (edges : List HackenbushEdge) : Reachable edges 0 :=
  Relation.ReflTransGen.refl
end HackenbushGraph
end Papers.arxiv_2305_16516
end
public noncomputable section
namespace Papers.arxiv_2305_16516
open SetTheory PGame
universe u
namespace HackenbushGraph

private def foldReach (S : Finset ℕ) (l : List HackenbushEdge) (init : Finset ℕ) : Finset ℕ :=
  l.foldl (fun acc e ↦
    let acc₁ := if e.src ∈ S then insert e.dst acc else acc
    if e.dst ∈ S then insert e.src acc₁ else acc₁) init

private def stepReach (edges : List HackenbushEdge) (S : Finset ℕ) : Finset ℕ :=
  foldReach S edges S

private theorem subset_foldReach (S : Finset ℕ) (l : List HackenbushEdge) (init : Finset ℕ) :
    init ⊆ foldReach S l init := by
  induction l generalizing init with
  | nil => exact Finset.Subset.rfl
  | cons _ es ih =>
    simp only [foldReach, List.foldl_cons]
    exact Finset.Subset.trans (fun _ hx ↦ by split_ifs <;> simp [hx]) (ih _)

private theorem mem_foldReach_of_mem_list {S : Finset ℕ} {l : List HackenbushEdge}
    {init : Finset ℕ} {e : HackenbushEdge} (he : e ∈ l) :
    (e.src ∈ S → e.dst ∈ foldReach S l init) ∧ (e.dst ∈ S → e.src ∈ foldReach S l init) := by
  induction l generalizing init with
  | nil => simp at he
  | cons _ es ih =>
    simp only [foldReach, List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | hes
    · constructor <;> intro h <;> refine subset_foldReach S es _ ?_ <;>
        by_cases h₁ : e.src ∈ S <;> by_cases h₂ : e.dst ∈ S <;>
        simp [h, h₁, h₂, Finset.mem_insert]
    · exact ih hes

private theorem mem_foldReach_dest {S : Finset ℕ} {l : List HackenbushEdge} {init : Finset ℕ}
    {v : ℕ} (hv : v ∈ foldReach S l init) :
    v ∈ init ∨ ∃ e ∈ l, (e.src ∈ S ∧ e.dst = v) ∨ (e.dst ∈ S ∧ e.src = v) := by
  induction l generalizing init with
  | nil => exact Or.inl hv
  | cons e' es ih =>
    simp only [foldReach, List.foldl_cons] at hv
    rcases ih hv with hacc | ⟨e, he, h⟩
    · by_cases h₂ : e'.dst ∈ S <;> by_cases h₁ : e'.src ∈ S <;>
        simp only [h₁, h₂, ↓reduceIte, Finset.mem_insert] at hacc
      · rcases hacc with rfl | rfl | hinit <;>
          [exact Or.inr ⟨e', List.mem_cons_self, Or.inr ⟨h₂, rfl⟩⟩;
           exact Or.inr ⟨e', List.mem_cons_self, Or.inl ⟨h₁, rfl⟩⟩; exact Or.inl hinit]
      · rcases hacc with rfl | hinit <;>
          [exact Or.inr ⟨e', List.mem_cons_self, Or.inr ⟨h₂, rfl⟩⟩; exact Or.inl hinit]
      · rcases hacc with rfl | hinit <;>
          [exact Or.inr ⟨e', List.mem_cons_self, Or.inl ⟨h₁, rfl⟩⟩; exact Or.inl hinit]
      · exact Or.inl hacc
    · exact Or.inr ⟨e, List.mem_cons_of_mem e' he, h⟩

private theorem mem_stepReach_iff {edges : List HackenbushEdge} {S : Finset ℕ} {v : ℕ} :
    v ∈ stepReach edges S ↔ v ∈ S ∨ ∃ u ∈ S, Adj edges u v := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rcases mem_foldReach_dest hv with hS | ⟨e, he, ⟨hsrc, rfl⟩ | ⟨hdst, rfl⟩⟩
    · exact Or.inl hS
    · exact Or.inr ⟨e.src, hsrc, e, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨e.dst, hdst, e, he, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (hv | ⟨u, hu, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact subset_foldReach S edges S hv
    · exact (mem_foldReach_of_mem_list he).1 hu
    · exact (mem_foldReach_of_mem_list he).2 hu

/-- Vertices reachable from `0` in `edges`, computed by `edges.length` breadth-first expansion
steps starting from `{0}`. -/
def reachableVerts (edges : List HackenbushEdge) : Finset ℕ :=
  Nat.iterate (stepReach edges) edges.length {0}

private theorem zero_mem_iterate_stepReach (edges : List HackenbushEdge) (k : ℕ) :
    0 ∈ Nat.iterate (stepReach edges) k {0} := by
  induction k with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply']; exact subset_foldReach _ edges _ ih

private theorem iterate_stepReach_mono (edges : List HackenbushEdge) (a d : ℕ) :
    Nat.iterate (stepReach edges) a {0} ⊆ Nat.iterate (stepReach edges) (a + d) {0} := by
  induction d with
  | zero => simp
  | succ _ ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (subset_foldReach _ edges _)

private theorem reachable_of_mem_iterate {edges : List HackenbushEdge} {k v : ℕ}
    (hv : v ∈ Nat.iterate (stepReach edges) k {0}) : Reachable edges v := by
  induction k generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hv
    subst hv; exact reachable_zero edges
  | succ _ ih =>
    rw [Function.iterate_succ_apply', mem_stepReach_iff] at hv
    rcases hv with hvk | ⟨_, hu, huv⟩
    · exact ih hvk
    · exact Relation.ReflTransGen.tail (ih hu) huv

private def uncoveredCount (edges : List HackenbushEdge) (S : Finset ℕ) : ℕ :=
  (edges.filter (fun e ↦ !(decide (e.src ∈ S ∧ e.dst ∈ S)))).length

private theorem length_filter_le_of_imp {α : Type*} (l : List α) {p q : α → Bool}
    (hpq : ∀ x ∈ l, q x = true → p x = true) : (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hih := ih fun x hx ↦ hpq x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    by_cases hqa : q a = true
    · simp only [hqa, hpq a List.mem_cons_self hqa, ↓reduceIte, List.length_cons]; omega
    · simp only [hqa, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp <;> omega

private theorem length_filter_lt_of_imp {α : Type*} (l : List α) {p q : α → Bool}
    (hpq : ∀ x ∈ l, q x = true → p x = true) (hstrict : ∃ e ∈ l, p e = true ∧ q e = false) :
    (l.filter q).length + 1 ≤ (l.filter p).length := by
  induction l with
  | nil => simp at hstrict
  | cons a as ih =>
    rcases hstrict with ⟨e, he, hpe, hqe⟩
    rcases List.mem_cons.mp he with rfl | hes
    · simp only [List.filter_cons, hqe, hpe, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.add_le_add_right
        (length_filter_le_of_imp as fun x hx ↦ hpq x (List.mem_cons_of_mem _ hx)) 1
    · have hih := ih (fun x hx ↦ hpq x (List.mem_cons_of_mem _ hx)) ⟨e, hes, hpe, hqe⟩
      simp only [List.filter_cons]
      by_cases hqa : q a = true
      · simp only [hqa, hpq a List.mem_cons_self hqa, ↓reduceIte, List.length_cons]; omega
      · simp only [hqa, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp <;> omega

private theorem uncoveredCount_step_or_closed (edges : List HackenbushEdge) (k : ℕ) :
    (∀ u ∈ Nat.iterate (stepReach edges) k {0}, ∀ v,
      Adj edges u v → v ∈ Nat.iterate (stepReach edges) k {0}) ∨
    uncoveredCount edges (Nat.iterate (stepReach edges) (k + 1) {0}) + 1 ≤
      uncoveredCount edges (Nat.iterate (stepReach edges) k {0}) := by
  classical
  let Sk := Nat.iterate (stepReach edges) k {0}
  by_cases hclosed : ∀ u ∈ Sk, ∀ v, Adj edges u v → v ∈ Sk
  · exact Or.inl hclosed
  · right; push Not at hclosed; rcases hclosed with ⟨u, hu, v, ⟨e, he, hdir⟩, hv⟩
    refine length_filter_lt_of_imp edges (fun x _ hx ↦ ?_) ⟨e, he, ?_, ?_⟩
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] at hx ⊢
      rw [Function.iterate_succ_apply'] at hx
      exact fun hs hd ↦ hx (subset_foldReach _ edges _ hs) (subset_foldReach _ edges _ hd)
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and]
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun _ ↦ hv; exact fun h _ ↦ hv h]
    · simp only [Function.iterate_succ_apply', Bool.not_eq_false', decide_eq_true_eq]
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨subset_foldReach _ edges _ hu,
          mem_stepReach_iff.mpr (Or.inr ⟨_, hu, e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨mem_stepReach_iff.mpr (Or.inr ⟨_, hu, e, he, Or.inr ⟨rfl, rfl⟩⟩),
          subset_foldReach _ edges _ hu⟩

private theorem reachable_mem_of_closed {edges : List HackenbushEdge} {S : Finset ℕ}
    (h0 : 0 ∈ S) (hclosed : ∀ u ∈ S, ∀ v, Adj edges u v → v ∈ S) {v : ℕ}
    (hv : Reachable edges v) : v ∈ S := by
  induction hv with
  | refl => exact h0
  | tail _ huv ih => exact hclosed _ ih _ huv

private theorem mem_reachableVerts_of_reachable {edges : List HackenbushEdge} {v : ℕ}
    (hv : Reachable edges v) : v ∈ reachableVerts edges := by
  have hsteps : ∀ d : ℕ,
      (∃ k ≤ d, ∀ u ∈ Nat.iterate (stepReach edges) k {0}, ∀ w,
        Adj edges u w → w ∈ Nat.iterate (stepReach edges) k {0}) ∨
      uncoveredCount edges (Nat.iterate (stepReach edges) d {0}) + d ≤ edges.length := by
    intro d
    induction d with
    | zero => exact Or.inr (by simpa [uncoveredCount] using List.length_filter_le _ _)
    | succ d ih =>
      rcases ih with ⟨k, hk, hcl⟩ | hle
      · exact Or.inl ⟨k, Nat.le_succ_of_le hk, hcl⟩
      · rcases uncoveredCount_step_or_closed edges d with hcl | hdec
        · exact Or.inl ⟨d, Nat.le_succ d, hcl⟩
        · exact Or.inr (by omega)
  rcases hsteps edges.length with ⟨k, hk, hcl⟩ | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hsub := iterate_stepReach_mono edges k d
    rw [← hd] at hsub
    exact hsub (reachable_mem_of_closed (zero_mem_iterate_stepReach edges k) hcl hv)
  · have hzero : uncoveredCount edges (reachableVerts edges) = 0 := by
      have : uncoveredCount edges (Nat.iterate (stepReach edges) edges.length {0}) = 0 := by omega
      exact this
    have hempty := List.length_eq_zero_iff.mp hzero
    refine reachable_mem_of_closed (zero_mem_iterate_stepReach edges edges.length) ?_ hv
    intro u _ w ⟨e, he, hdir⟩
    have hmem : e.src ∈ reachableVerts edges ∧ e.dst ∈ reachableVerts edges := by
      by_contra hnot
      have hin : e ∈ edges.filter (fun e ↦
          !(decide (e.src ∈ reachableVerts edges ∧ e.dst ∈ reachableVerts edges))) :=
        List.mem_filter.mpr ⟨he, by simp [hnot]⟩
      rw [hempty] at hin
      simp at hin
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hmem.2; exact hmem.1]

/-- `v` lies in `reachableVerts edges` if and only if `v` is reachable from `0` in `edges`. -/
@[simp, grind =]
theorem mem_reachableVerts_iff {edges : List HackenbushEdge} {v : ℕ} :
    v ∈ reachableVerts edges ↔ Reachable edges v :=
  ⟨reachable_of_mem_iterate, mem_reachableVerts_of_reachable⟩

end HackenbushGraph

end Papers.arxiv_2305_16516

end

@[expose] public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

namespace HackenbushGraph

/-- Prune an edge list by keeping only edges whose endpoints remain reachable from root `0`. -/
def prune (edges : List HackenbushEdge) : List HackenbushEdge :=
  edges.filter (fun e ↦ decide (e.src ∈ reachableVerts edges ∧ e.dst ∈ reachableVerts edges))

/-- Definitional unfolding of `HackenbushGraph.prune`. -/
theorem prune_def (edges : List HackenbushEdge) :
    prune edges =
      edges.filter (fun e ↦ decide (e.src ∈ reachableVerts edges ∧ e.dst ∈ reachableVerts edges)) :=
  rfl

/-- Pruning never increases the number of edges. -/
theorem length_prune_le (edges : List HackenbushEdge) : (prune edges).length ≤ edges.length :=
  List.length_filter_le _ _

/-- Membership characterization for `HackenbushGraph.prune`. -/
@[simp, grind =]
theorem mem_prune_iff {edges : List HackenbushEdge} {e : HackenbushEdge} :
    e ∈ prune edges ↔ e ∈ edges ∧ Reachable edges e.src ∧ Reachable edges e.dst := by
  simp [prune_def]

/-- Pruning agrees with filtering by graph reachability on `edges`. -/
theorem prune_eq_filter_reachable (edges : List HackenbushEdge) [DecidablePred (Reachable edges)] :
    prune edges =
      edges.filter (fun e ↦ decide (Reachable edges e.src ∧ Reachable edges e.dst)) :=
  List.filter_congr fun _ _ ↦ by simp [mem_reachableVerts_iff]

/-- Recursive conversion of an edge list into a combinatorial pre-game `PGame.{u}`: Left deletes a
`blue` edge and prunes disconnected components, while Right deletes a `red` edge and prunes. -/
def edgesToPGame (edges : List HackenbushEdge) : PGame.{u} :=
  PGame.mk
    (ULift.{u} { i : Fin edges.length // edges[i].color = .blue })
    (ULift.{u} { j : Fin edges.length // edges[j].color = .red })
    (fun i ↦ edgesToPGame (prune (edges.eraseIdx i.down.1)))
    (fun j ↦ edgesToPGame (prune (edges.eraseIdx j.down.1)))
termination_by edges.length
decreasing_by
  · exact Nat.lt_of_le_of_lt (length_prune_le _)
      (by rw [List.length_eraseIdx_of_lt i.down.1.isLt]
          exact Nat.sub_lt i.down.1.pos Nat.zero_lt_one)
  · exact Nat.lt_of_le_of_lt (length_prune_le _)
      (by rw [List.length_eraseIdx_of_lt j.down.1.isLt]
          exact Nat.sub_lt j.down.1.pos Nat.zero_lt_one)

/-- Equation lemma unfolding `edgesToPGame` as a `PGame.mk` node. -/
theorem edgesToPGame_def (edges : List HackenbushEdge) :
    (edgesToPGame edges : PGame.{u}) =
      PGame.mk
        (ULift.{u} { i : Fin edges.length // edges[i].color = .blue })
        (ULift.{u} { j : Fin edges.length // edges[j].color = .red })
        (fun i ↦ edgesToPGame (prune (edges.eraseIdx i.down.1)))
        (fun j ↦ edgesToPGame (prune (edges.eraseIdx j.down.1))) := by
  conv_lhs => rw [edgesToPGame]

/-- Every edge-list Hackenbush pre-game is short (`IsShort`). -/
instance instIsShortEdgesToPGame (edges : List HackenbushEdge) :
    IsShort (edgesToPGame edges : PGame.{u}) := by
  suffices ∀ n : ℕ, ∀ es : List HackenbushEdge, es.length ≤ n →
      IsShort (edgesToPGame es : PGame.{u}) from this edges.length edges le_rfl
  intro n
  induction n with
  | zero =>
    intro es hes
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hes); rw [edgesToPGame_def]
    exact isShort_mk_iff.mpr
      ⟨inferInstance, inferInstance, fun i ↦ i.down.1.elim0, fun j ↦ j.down.1.elim0⟩
  | succ n ih =>
    intro es hes; rw [edgesToPGame_def]
    refine isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun i ↦ ih _ ?_, fun j ↦ ih _ ?_⟩
    · have := Nat.lt_of_le_of_lt (length_prune_le (es.eraseIdx i.down.1))
        (by rw [List.length_eraseIdx_of_lt i.down.1.isLt]
            exact Nat.sub_lt i.down.1.pos Nat.zero_lt_one)
      omega
    · have := Nat.lt_of_le_of_lt (length_prune_le (es.eraseIdx j.down.1))
        (by rw [List.length_eraseIdx_of_lt j.down.1.isLt]
            exact Nat.sub_lt j.down.1.pos Nat.zero_lt_one)
      omega

/-- Combinatorial pre-game `G.toPGame : PGame.{u}` associated to a Blue-Red Hackenbush graph `G`.
-/
def toPGame (G : HackenbushGraph) : PGame.{u} :=
  edgesToPGame G.edges

/-- Definitional unfolding of `HackenbushGraph.toPGame`. -/
theorem toPGame_def (G : HackenbushGraph) : (G.toPGame : PGame.{u}) = edgesToPGame G.edges := rfl

/-- Every Blue-Red Hackenbush pre-game `G.toPGame` is short (`IsShort`). -/
instance instIsShortToPGame (G : HackenbushGraph) : IsShort (G.toPGame : PGame.{u}) :=
  instIsShortEdgesToPGame G.edges

end HackenbushGraph

/-- The base path graph `H` of the Hackenbush ordinal-sum example:
`0 -[red]- 1 -[red]- 2 -[blue]- 3`. -/
def figHackenbushH : HackenbushGraph :=
  ⟨[⟨0, 1, .red⟩, ⟨1, 2, .red⟩, ⟨2, 3, .blue⟩]⟩

/-- The subordinate 4-cycle graph `K` of the Hackenbush ordinal-sum example:
`0 -[red]- 1 -[blue]- 2 -[blue]- 3 -[red]- 0`. -/
def figHackenbushK : HackenbushGraph :=
  ⟨[⟨0, 1, .red⟩, ⟨1, 2, .blue⟩, ⟨2, 3, .blue⟩, ⟨3, 0, .red⟩]⟩

/-- The composite graph `G` obtained by attaching `K` at vertex `3` of `H`. -/
def figHackenbushG : HackenbushGraph :=
  ⟨[⟨0, 1, .red⟩, ⟨1, 2, .red⟩, ⟨2, 3, .blue⟩,
    ⟨3, 4, .red⟩, ⟨4, 5, .blue⟩, ⟨5, 6, .blue⟩, ⟨6, 3, .red⟩]⟩

end Papers.arxiv_2305_16516

end

public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

private def shiftEdge (d : ℕ) (e : HackenbushEdge) : HackenbushEdge :=
  ⟨e.src + d, e.dst + d, e.color⟩

private theorem figHackenbushH_reachable (v : ℕ) (hv : v ≤ 3) :
    HackenbushGraph.Reachable figHackenbushH.edges v := by
  have h1 : HackenbushGraph.Reachable figHackenbushH.edges 1 :=
    Relation.ReflTransGen.single ⟨⟨0, 1, .red⟩, by simp [figHackenbushH], Or.inl ⟨rfl, rfl⟩⟩
  have h2 : HackenbushGraph.Reachable figHackenbushH.edges 2 :=
    Relation.ReflTransGen.tail h1 ⟨⟨1, 2, .red⟩, by simp [figHackenbushH], Or.inl ⟨rfl, rfl⟩⟩
  have h3 : HackenbushGraph.Reachable figHackenbushH.edges 3 :=
    Relation.ReflTransGen.tail h2 ⟨⟨2, 3, .blue⟩, by simp [figHackenbushH], Or.inl ⟨rfl, rfl⟩⟩
  match v with
  | 0 => exact HackenbushGraph.reachable_zero _
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private theorem reachable_append_left {l₁ l₂ : List HackenbushEdge} {v : ℕ}
    (h : HackenbushGraph.Reachable l₁ v) : HackenbushGraph.Reachable (l₁ ++ l₂) v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    rcases huv with ⟨e, he, dir⟩
    exact Relation.ReflTransGen.tail ih ⟨e, List.mem_append_left l₂ he, dir⟩

private theorem reachable_graft_of_reachable {L : List HackenbushEdge} {v : ℕ}
    (h : HackenbushGraph.Reachable L v) :
    HackenbushGraph.Reachable (figHackenbushH.edges ++ L.map (shiftEdge 3)) (v + 3) := by
  have h3 := reachable_append_left (l₂ := L.map (shiftEdge 3))
    (figHackenbushH_reachable 3 (by decide))
  refine h3.trans ?_
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    rcases huv with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail ih
        ⟨shiftEdge 3 e, List.mem_append_right _ (List.mem_map_of_mem he), Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail ih
        ⟨shiftEdge 3 e, List.mem_append_right _ (List.mem_map_of_mem he), Or.inr ⟨rfl, rfl⟩⟩

private theorem reachable_of_reachable_graft {L : List HackenbushEdge} {v : ℕ}
    (h : HackenbushGraph.Reachable (figHackenbushH.edges ++ L.map (shiftEdge 3)) (v + 3)) :
    HackenbushGraph.Reachable L v := by
  suffices ∀ w : ℕ, HackenbushGraph.Reachable (figHackenbushH.edges ++ L.map (shiftEdge 3)) w →
      3 ≤ w → HackenbushGraph.Reachable L (w - 3) by
    simpa only [Nat.add_sub_cancel] using this (v + 3) h (Nat.le_add_left 3 v)
  intro w hw
  induction hw with
  | refl => intro hle; omega
  | @tail x y _ hxy ih =>
    intro hy
    rcases hxy with ⟨e, he, dir⟩
    rcases List.mem_append.mp he with heH | heL
    · have : x ≤ 3 ∧ y ≤ 3 := by
        simp only [figHackenbushH, List.mem_cons, List.not_mem_nil, or_false] at heH
        rcases heH with rfl | rfl | rfl <;> rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          dsimp only <;> omega
      rw [show y = 3 by omega]
      exact HackenbushGraph.reachable_zero L
    · rcases List.mem_map.mp heL with ⟨e₀, he₀, rfl⟩
      have hx3 : 3 ≤ x := by rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [shiftEdge]
      refine Relation.ReflTransGen.tail (ih hx3) ⟨e₀, he₀, ?_⟩
      rcases dir with ⟨hx, hy'⟩ | ⟨hx, hy'⟩ <;> simp only [shiftEdge] at hx hy'
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩

private theorem prune_graft_eq (L : List HackenbushEdge) :
    HackenbushGraph.prune (figHackenbushH.edges ++ L.map (shiftEdge 3)) =
      figHackenbushH.edges ++ (HackenbushGraph.prune L).map (shiftEdge 3) := by
  classical
  rw [HackenbushGraph.prune_eq_filter_reachable, List.filter_append]
  congr 1
  · rw [List.filter_eq_self]
    intro e he
    simp only [decide_eq_true_eq]
    have hbd : e.src ≤ 3 ∧ e.dst ≤ 3 := by
      simp only [figHackenbushH, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    exact ⟨reachable_append_left (figHackenbushH_reachable _ hbd.1),
      reachable_append_left (figHackenbushH_reachable _ hbd.2)⟩
  · rw [List.filter_map, HackenbushGraph.prune_eq_filter_reachable]
    congr 1
    refine List.filter_congr fun e _ ↦ ?_
    simp only [Function.comp_apply, shiftEdge]
    exact decide_eq_decide.mpr
      (and_congr ⟨reachable_of_reachable_graft, reachable_graft_of_reachable⟩
        ⟨reachable_of_reachable_graft, reachable_graft_of_reachable⟩)

private theorem reachable_invariant {edges : List HackenbushEdge} (P : ℕ → Prop)
    (h0 : P 0) (hstep : ∀ e ∈ edges, (P e.src → P e.dst) ∧ (P e.dst → P e.src))
    {v : ℕ} (hv : HackenbushGraph.Reachable edges v) : P v := by
  induction hv with
  | refl => exact h0
  | tail _ huv ih =>
    rcases huv with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hstep e he).1 ih
    · exact (hstep e he).2 ih

private theorem figH_eraseIdx_bound (idx : ℕ) (hidx : idx < 3) {e : HackenbushEdge}
    (he : e ∈ figHackenbushH.edges.eraseIdx idx) :
    (e.src ≤ idx → e.dst ≤ idx) ∧ (e.dst ≤ idx → e.src ≤ idx) := by
  rcases idx with _ | _ | _ | _
  · have h : e ∈ [⟨1, 2, .red⟩, ⟨2, 3, .blue⟩] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h : e ∈ [⟨0, 1, .red⟩, ⟨2, 3, .blue⟩] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · have h : e ∈ [⟨0, 1, .red⟩, ⟨1, 2, .red⟩] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · omega

private theorem prune_graft_eraseIdx_H (L : List HackenbushEdge) (i : Fin 3) :
    HackenbushGraph.prune (figHackenbushH.edges.eraseIdx i.1 ++ L.map (shiftEdge 3)) =
      HackenbushGraph.prune (figHackenbushH.edges.eraseIdx i.1) := by
  classical
  rcases i with ⟨idx, hidx⟩
  rw [HackenbushGraph.prune_eq_filter_reachable, HackenbushGraph.prune_eq_filter_reachable,
    List.filter_append]
  have hle : ∀ v, HackenbushGraph.Reachable
      (figHackenbushH.edges.eraseIdx idx ++ L.map (shiftEdge 3)) v → v ≤ idx := by
    intro v hv
    refine reachable_invariant (· ≤ idx) (Nat.zero_le idx) (fun e he ↦ ?_) hv
    rcases List.mem_append.mp he with heH | heL
    · exact figH_eraseIdx_bound idx hidx heH
    · rcases List.mem_map.mp heL with ⟨e₀, _, rfl⟩
      exact ⟨fun h ↦ by simp [shiftEdge] at h; omega, fun h ↦ by simp [shiftEdge] at h; omega⟩
  have hfilterL : (L.map (shiftEdge 3)).filter (fun e ↦ decide (HackenbushGraph.Reachable
      (figHackenbushH.edges.eraseIdx idx ++ L.map (shiftEdge 3)) e.src ∧
      HackenbushGraph.Reachable
      (figHackenbushH.edges.eraseIdx idx ++ L.map (shiftEdge 3)) e.dst)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, _, rfl⟩
    simp only [decide_eq_true_eq, not_and]
    intro hsrc _; have hle' := hle _ hsrc; simp only [shiftEdge] at hle'; omega
  rw [hfilterL, List.append_nil]
  refine List.filter_congr fun e _ ↦ decide_eq_decide.mpr ?_
  have hbwd : ∀ v, HackenbushGraph.Reachable
      (figHackenbushH.edges.eraseIdx idx ++ L.map (shiftEdge 3)) v →
      HackenbushGraph.Reachable (figHackenbushH.edges.eraseIdx idx) v := by
    intro v hv
    refine reachable_invariant (HackenbushGraph.Reachable (figHackenbushH.edges.eraseIdx idx))
      (HackenbushGraph.reachable_zero _) (fun e' he' ↦ ?_) hv
    rcases List.mem_append.mp he' with he'H | he'L
    · exact ⟨fun hr ↦ Relation.ReflTransGen.tail hr ⟨e', he'H, Or.inl ⟨rfl, rfl⟩⟩,
        fun hr ↦ Relation.ReflTransGen.tail hr ⟨e', he'H, Or.inr ⟨rfl, rfl⟩⟩⟩
    · rcases List.mem_map.mp he'L with ⟨e₀, _, rfl⟩
      constructor <;> intro hr <;> exfalso <;>
        have hle' := hle _ (reachable_append_left hr) <;> simp [shiftEdge] at hle' <;> omega
  exact and_congr ⟨hbwd _, reachable_append_left⟩ ⟨hbwd _, reachable_append_left⟩

private theorem length_graft (L : List HackenbushEdge) :
    (figHackenbushH.edges ++ L.map (shiftEdge 3)).length = 3 + L.length := by
  have hlenH : figHackenbushH.edges.length = 3 := rfl
  rw [List.length_append, List.length_map, hlenH]

private theorem getElem_graft_inl (L : List HackenbushEdge) (i : ℕ) (hi : i < 3) :
    (figHackenbushH.edges ++ L.map (shiftEdge 3))[i]'(by rw [length_graft]; omega) =
      figHackenbushH.edges[i]'hi :=
  List.getElem_append_left hi

private theorem getElem_graft_inr (L : List HackenbushEdge) (i : ℕ) (hge : ¬ i < 3)
    (hi : i < (figHackenbushH.edges ++ L.map (shiftEdge 3)).length) :
    ((figHackenbushH.edges ++ L.map (shiftEdge 3))[i]'hi).color =
      (L[i - 3]'(by rw [length_graft] at hi; omega)).color := by
  have hlenH : figHackenbushH.edges.length = 3 := rfl
  rw [List.getElem_append_right (by omega)]
  simp [hlenH, shiftEdge]

private def graftColorEquiv (L : List HackenbushEdge) (c : HackenbushColor) :
    ULift.{u} { i : Fin (figHackenbushH.edges ++ L.map (shiftEdge 3)).length //
        (figHackenbushH.edges ++ L.map (shiftEdge 3))[i].color = c } ≃
      ULift.{u} { i : Fin figHackenbushH.edges.length // figHackenbushH.edges[i].color = c } ⊕
        ULift.{u} { k : Fin L.length // L[k].color = c } where
  toFun p :=
    if h : p.down.1.1 < 3 then
      Sum.inl (ULift.up ⟨⟨p.down.1.1, h⟩, by
        have hcol :
            (figHackenbushH.edges ++ L.map (shiftEdge 3))[p.down.1.1].color = c := p.down.2
        rw [getElem_graft_inl L p.down.1.1 h] at hcol
        exact hcol⟩)
    else
      Sum.inr (ULift.up ⟨⟨p.down.1.1 - 3, by
          have hlt : p.down.1.1 < 3 + L.length := by
            simpa only [length_graft] using p.down.1.isLt
          omega⟩,
        by
          have hcol :
              (figHackenbushH.edges ++ L.map (shiftEdge 3))[p.down.1.1].color = c := p.down.2
          rw [getElem_graft_inr L p.down.1.1 h p.down.1.isLt] at hcol
          exact hcol⟩)
  invFun
    | Sum.inl ⟨⟨⟨i, hi⟩, hcol⟩⟩ =>
      ULift.up ⟨⟨i, by
          rw [length_graft]; have hlenH : figHackenbushH.edges.length = 3 := rfl; omega⟩,
        by
          have hlenH : figHackenbushH.edges.length = 3 := rfl
          have hi3 : i < 3 := by omega
          change ((figHackenbushH.edges ++ L.map (shiftEdge 3))[i]'(by
            rw [length_graft]; omega)).color = c
          rw [getElem_graft_inl L i hi3]
          exact hcol⟩
    | Sum.inr ⟨⟨⟨k, hk⟩, hcol⟩⟩ =>
      ULift.up ⟨⟨3 + k, by rw [length_graft]; omega⟩, by
        change ((figHackenbushH.edges ++ L.map (shiftEdge 3))[3 + k]'(by
          rw [length_graft]; omega)).color = c
        rw [getElem_graft_inr L (3 + k) (by omega) (by rw [length_graft]; omega)]
        simpa only [Fin.getElem_fin, Nat.add_sub_cancel_left] using hcol⟩
  left_inv p := by dsimp only; split_ifs with h <;> [rfl; (ext; dsimp only; omega)]
  right_inv s := by
    rcases s with ⟨⟨⟨i, hi⟩, _⟩⟩ | ⟨⟨⟨k, hk⟩, _⟩⟩
    · have hi3 : i < 3 := hi; dsimp only; simp only [hi3, ↓reduceDIte]
    · have hn : ¬ 3 + k < 3 := by omega
      dsimp only; simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp only; omega

private theorem prune_graft_eraseIdx_lt (L : List HackenbushEdge) (i : ℕ) (hi : i < 3) :
    HackenbushGraph.prune ((figHackenbushH.edges ++ L.map (shiftEdge 3)).eraseIdx i) =
      HackenbushGraph.prune (figHackenbushH.edges.eraseIdx i) := by
  have hltH : i < figHackenbushH.edges.length := hi
  rw [List.eraseIdx_append_of_lt_length hltH]
  exact prune_graft_eraseIdx_H L ⟨i, hi⟩

private theorem prune_graft_eraseIdx_ge (L : List HackenbushEdge) (i : ℕ) (hge : ¬ i < 3) :
    HackenbushGraph.prune ((figHackenbushH.edges ++ L.map (shiftEdge 3)).eraseIdx i) =
      figHackenbushH.edges ++ (HackenbushGraph.prune (L.eraseIdx (i - 3))).map (shiftEdge 3) := by
  have hlenH : figHackenbushH.edges.length = 3 := rfl
  rw [List.eraseIdx_append_of_length_le (by omega), hlenH, List.eraseIdx_map]
  exact prune_graft_eq (L.eraseIdx (i - 3))

private def relabellingOfEq {a b : PGame.{u}} (h : a = b) : Relabelling a b :=
  h ▸ Relabelling.refl a

private abbrev edgesMk (edges : List HackenbushEdge) : PGame.{u} :=
  PGame.mk
    (ULift.{u} { i : Fin edges.length // edges[i].color = .blue })
    (ULift.{u} { j : Fin edges.length // edges[j].color = .red })
    (fun i ↦ HackenbushGraph.edgesToPGame (HackenbushGraph.prune (edges.eraseIdx i.down.1)))
    (fun j ↦ HackenbushGraph.edgesToPGame (HackenbushGraph.prune (edges.eraseIdx j.down.1)))

private abbrev graftRhsMk (L : List HackenbushEdge) : PGame.{u} :=
  let hNode := edgesMk.{u} figHackenbushH.edges
  PGame.mk
    (hNode.LeftMoves ⊕ ULift.{u} { k : Fin L.length // L[k].color = .blue })
    (hNode.RightMoves ⊕ ULift.{u} { k : Fin L.length // L[k].color = .red })
    (Sum.elim hNode.moveLeft (fun k ↦ hNode.ordinalSum
      (HackenbushGraph.edgesToPGame (HackenbushGraph.prune (L.eraseIdx k.down.1)))))
    (Sum.elim hNode.moveRight (fun k ↦ hNode.ordinalSum
      (HackenbushGraph.edgesToPGame (HackenbushGraph.prune (L.eraseIdx k.down.1)))))

private def graftRelabellingAux : ∀ (n : ℕ) (L : List HackenbushEdge), L.length ≤ n →
    (HackenbushGraph.edgesToPGame (figHackenbushH.edges ++ L.map (shiftEdge 3)) :
      PGame.{u}).Relabelling
      (figHackenbushH.toPGame.ordinalSum (HackenbushGraph.edgesToPGame L))
  | 0, L, hlen => by
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    have hlhs_eq : (HackenbushGraph.edgesToPGame
        (figHackenbushH.edges ++ ([] : List HackenbushEdge).map (shiftEdge 3)) : PGame.{u}) =
        figHackenbushH.toPGame := by simp [HackenbushGraph.toPGame]
    have h0 : (HackenbushGraph.edgesToPGame ([] : List HackenbushEdge) : PGame.{u}) =
        edgesMk [] := HackenbushGraph.edgesToPGame_def []
    let r0 : Relabelling (edgesMk ([] : List HackenbushEdge) : PGame.{u}) 0 :=
      @Relabelling.mk (edgesMk []) (0 : PGame.{u})
        { toFun := fun i ↦ i.down.1.elim0, invFun := PEmpty.elim,
          left_inv := fun i ↦ i.down.1.elim0, right_inv := fun x ↦ x.elim }
        { toFun := fun j ↦ j.down.1.elim0, invFun := PEmpty.elim,
          left_inv := fun j ↦ j.down.1.elim0, right_inv := fun x ↦ x.elim }
        (fun i ↦ i.down.1.elim0) (fun j ↦ (PEmpty.elim : PEmpty.{u + 1} → _) j)
    exact (relabellingOfEq hlhs_eq).trans ((Relabelling.ordinalSumZero _).symm.trans
      ((Relabelling.refl _).ordinalSumCongr ((relabellingOfEq h0).trans r0).symm))
  | m + 1, L, hlen => by
    have hlhs_eq : (HackenbushGraph.edgesToPGame
        (figHackenbushH.edges ++ L.map (shiftEdge 3)) : PGame.{u}) =
        edgesMk (figHackenbushH.edges ++ L.map (shiftEdge 3)) := HackenbushGraph.edgesToPGame_def _
    have hH_eq : (figHackenbushH.toPGame : PGame.{u}) = edgesMk figHackenbushH.edges :=
      HackenbushGraph.edgesToPGame_def _
    have hL_eq : (HackenbushGraph.edgesToPGame L : PGame.{u}) = edgesMk L :=
      HackenbushGraph.edgesToPGame_def _
    have hR_eq : (edgesMk.{u} figHackenbushH.edges).ordinalSum (HackenbushGraph.edgesToPGame L) =
        graftRhsMk L := by rw [hL_eq, ordinalSum_mk]
    let mid : Relabelling (edgesMk.{u} (figHackenbushH.edges ++ L.map (shiftEdge 3)))
        (graftRhsMk L) :=
      @Relabelling.mk _ _ (graftColorEquiv L .blue) (graftColorEquiv L .red)
        (fun i ↦ by
          change ULift.{u} { i : Fin (figHackenbushH.edges ++ L.map (shiftEdge 3)).length //
            (figHackenbushH.edges ++ L.map (shiftEdge 3))[i].color = .blue } at i
          by_cases hlt : i.down.1.1 < 3
          · have hgc : graftColorEquiv L .blue i = Sum.inl (ULift.up ⟨⟨i.down.1.1, hlt⟩, by
                have hc : (figHackenbushH.edges ++ L.map (shiftEdge 3))[i.down.1.1].color =
                  .blue := i.down.2
                rw [getElem_graft_inl L i.down.1.1 hlt] at hc; exact hc⟩) := by
              simp [graftColorEquiv, hlt]
            change Relabelling (HackenbushGraph.edgesToPGame (HackenbushGraph.prune
              ((figHackenbushH.edges ++ L.map (shiftEdge 3)).eraseIdx i.down.1.1)))
              ((graftRhsMk L).moveLeft (graftColorEquiv L .blue i))
            rw [hgc]; dsimp only [graftRhsMk, moveLeft_mk, Sum.elim_inl]
            rw [prune_graft_eraseIdx_lt L i.down.1.1 hlt]; exact Relabelling.refl _
          · have hlen_g := length_graft L
            have hlt' : i.down.1.1 - 3 < L.length := by have := i.down.1.isLt; omega
            have hgc : graftColorEquiv L .blue i = Sum.inr (ULift.up ⟨⟨i.down.1.1 - 3, hlt'⟩, by
                have hc : (figHackenbushH.edges ++ L.map (shiftEdge 3))[i.down.1.1].color =
                  .blue := i.down.2
                rw [getElem_graft_inr L i.down.1.1 hlt i.down.1.isLt] at hc; exact hc⟩) := by
              simp [graftColorEquiv, hlt]
            change Relabelling (HackenbushGraph.edgesToPGame (HackenbushGraph.prune
              ((figHackenbushH.edges ++ L.map (shiftEdge 3)).eraseIdx i.down.1.1)))
              ((graftRhsMk L).moveLeft (graftColorEquiv L .blue i))
            rw [hgc]; dsimp only [graftRhsMk, moveLeft_mk, Sum.elim_inr]
            rw [prune_graft_eraseIdx_ge L i.down.1.1 hlt]
            refine (graftRelabellingAux m _ ?_).trans
              ((relabellingOfEq hH_eq).ordinalSumCongr (Relabelling.refl _))
            have hlt'' := Nat.lt_of_le_of_lt
              (HackenbushGraph.length_prune_le (L.eraseIdx (i.down.1.1 - 3)))
              (by rw [List.length_eraseIdx_of_lt hlt']; exact Nat.sub_lt (by omega) Nat.zero_lt_one)
            omega)
        (fun j ↦ by
          dsimp only [rightMoves_mk, moveRight_mk, graftColorEquiv]
          rcases j with ⟨⟨k, hk⟩⟩ | ⟨⟨k, hk⟩⟩
          · change Relabelling (HackenbushGraph.edgesToPGame (HackenbushGraph.prune
                ((figHackenbushH.edges ++ L.map (shiftEdge 3)).eraseIdx k.1)))
              ((edgesMk figHackenbushH.edges).moveRight ⟨k, hk⟩)
            rw [prune_graft_eraseIdx_lt L k.1 k.isLt]; exact Relabelling.refl _
          · change Relabelling (HackenbushGraph.edgesToPGame (HackenbushGraph.prune
                ((figHackenbushH.edges ++ L.map (shiftEdge 3)).eraseIdx (3 + k.1))))
              ((edgesMk figHackenbushH.edges).ordinalSum
                (HackenbushGraph.edgesToPGame (HackenbushGraph.prune (L.eraseIdx k.1))))
            rw [prune_graft_eraseIdx_ge L (3 + k.1) (by omega), Nat.add_sub_cancel_left]
            refine (graftRelabellingAux m _ ?_).trans
              ((relabellingOfEq hH_eq).ordinalSumCongr (Relabelling.refl _))
            have hlt' := Nat.lt_of_le_of_lt (HackenbushGraph.length_prune_le (L.eraseIdx k.1))
              (by rw [List.length_eraseIdx_of_lt k.isLt]; exact Nat.sub_lt k.pos Nat.zero_lt_one)
            omega)
    exact (relabellingOfEq hlhs_eq).trans
      (mid.trans ((relabellingOfEq hR_eq.symm).trans
        ((relabellingOfEq hH_eq.symm).ordinalSumCongr (Relabelling.refl _))))

/-- Structural relabelling identifying `figHackenbushG.toPGame` with the ordinal sum
`figHackenbushH.toPGame.ordinalSum figHackenbushK.toPGame`. -/
def figHackenbushG_relabelling :
    (figHackenbushG.toPGame : PGame.{u}).Relabelling
      (figHackenbushH.toPGame.ordinalSum figHackenbushK.toPGame) :=
  graftRelabellingAux figHackenbushK.edges.length figHackenbushK.edges le_rfl

/-- Conway equivalence identifying `figHackenbushG.toPGame` with
`figHackenbushH.toPGame.ordinalSum figHackenbushK.toPGame`. -/
theorem figHackenbushG_equiv :
    (figHackenbushG.toPGame : PGame.{u}).Equiv
      (figHackenbushH.toPGame.ordinalSum figHackenbushK.toPGame) :=
  figHackenbushG_relabelling.equiv

end Papers.arxiv_2305_16516

end

@[expose] public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

/-! ### 2. Stories and special integer forms -/

/-- A story in Teetering Towers consists of `blue` positive blue bricks and `red` negative red
bricks, representing `b + (-r)`. -/
@[ext]
structure Story : Type where
  /-- Number of blue (Left) bricks in the story. -/
  blue : ℕ
  /-- Number of red (Right) bricks in the story. -/
  red : ℕ
  deriving DecidableEq

namespace Story

/-- Net integer value `blue - red` of a story. -/
def value (s : Story) : ℤ := (s.blue : ℤ) - s.red

/-- Definitional unfolding of `Story.value`. -/
theorem value_def (s : Story) : s.value = (s.blue : ℤ) - s.red := rfl

/-- Combinatorial pre-game `natToPGame s.blue + -(natToPGame s.red)` associated to a story `s`. -/
def toPGame (s : Story) : PGame.{u} :=
  natToPGame s.blue + -(natToPGame s.red)

/-- Definitional unfolding of `Story.toPGame`. -/
theorem toPGame_def (s : Story) :
    (s.toPGame : PGame.{u}) = natToPGame s.blue + -(natToPGame s.red) := rfl

/-- Every story pre-game `s.toPGame` is short (`IsShort`). -/
instance instIsShortStoryToPGame (s : Story) : IsShort (s.toPGame : PGame.{u}) := by
  rw [toPGame_def]; infer_instance

/-- Every story pre-game `s.toPGame` is numeric (`IsNumeric`). -/
instance instIsNumericStoryToPGame (s : Story) : IsNumeric (s.toPGame : PGame.{u}) := by
  rw [toPGame_def]; infer_instance

/-- Every story pre-game `s.toPGame` is Conway-equivalent to `intToPGame s.value`. -/
theorem toPGame_equiv_intToPGame (s : Story) :
    (s.toPGame : PGame.{u}).Equiv (intToPGame s.value) := by
  rw [toPGame_def, value_def, Int.sub_eq_add_neg, ← intToPGame_ofNat s.blue,
    ← intToPGame_ofNat s.red, ← intToPGame_neg]
  exact (intToPGame_add_equiv (s.blue : ℤ) (-(s.red : ℤ))).symm

/-- Order characterization of `Story.toPGame` via `Story.value`. -/
@[simp, grind =]
theorem toPGame_le_iff {s₁ s₂ : Story} :
    (s₁.toPGame : PGame.{u}) ≤ s₂.toPGame ↔ s₁.value ≤ s₂.value :=
  ((toPGame_equiv_intToPGame s₁).le_congr (toPGame_equiv_intToPGame s₂)).trans intToPGame_le_iff

/-- Strict order characterization of `Story.toPGame` via `Story.value`. -/
@[simp, grind =]
theorem toPGame_lt_iff {s₁ s₂ : Story} :
    (s₁.toPGame : PGame.{u}) < s₂.toPGame ↔ s₁.value < s₂.value := by
  rw [lt_iff_le_not_ge, toPGame_le_iff, toPGame_le_iff, Int.lt_iff_le_and_not_ge]

/-- Conway equivalence characterization of `Story.toPGame` via `Story.value`. -/
@[simp, grind =]
theorem toPGame_equiv_iff {s₁ s₂ : Story} :
    (s₁.toPGame : PGame.{u}).Equiv s₂.toPGame ↔ s₁.value = s₂.value := by
  rw [equiv_iff_le_and_ge, toPGame_le_iff, toPGame_le_iff, ← le_antisymm_iff]

/-- Every story `s` has at most one Left move from `s.toPGame`. -/
instance instSubsingletonLeftMoves (s : Story) :
    Subsingleton (s.toPGame : PGame.{u}).LeftMoves := by
  rcases s with ⟨b, r⟩; rw [toPGame_def]
  refine ⟨fun i₁ i₂ ↦ ?_⟩
  obtain ⟨s₁, rfl⟩ := toLeftMovesAdd.symm.surjective i₁
  obtain ⟨s₂, rfl⟩ := toLeftMovesAdd.symm.surjective i₂
  rcases s₁ with a₁ | c₁ <;> rcases s₂ with a₂ | c₂
  · cases b with
    | zero => exact IsEmpty.elim' instIsEmptyLeftMovesZero a₁
    | succ => congr 1
  · exact (IsEmpty.false (toLeftMovesNeg c₂)).elim
  · exact (IsEmpty.false (toLeftMovesNeg c₁)).elim
  · exact (IsEmpty.false (toLeftMovesNeg c₁)).elim

/-- Every story `s` has at most one Right move from `s.toPGame`. -/
instance instSubsingletonRightMoves (s : Story) :
    Subsingleton (s.toPGame : PGame.{u}).RightMoves := by
  rcases s with ⟨b, r⟩; rw [toPGame_def]
  refine ⟨fun j₁ j₂ ↦ ?_⟩
  obtain ⟨s₁, rfl⟩ := toRightMovesAdd.symm.surjective j₁
  obtain ⟨s₂, rfl⟩ := toRightMovesAdd.symm.surjective j₂
  rcases s₁ with a₁ | c₁
  · exact (IsEmpty.false a₁).elim
  · rcases s₂ with a₂ | c₂
    · exact (IsEmpty.false a₂).elim
    · congr 1
      obtain ⟨c₁', rfl⟩ := toRightMovesNeg.symm.surjective c₁
      obtain ⟨c₂', rfl⟩ := toRightMovesNeg.symm.surjective c₂
      cases r with
      | zero => exact IsEmpty.elim' instIsEmptyLeftMovesZero c₁'
      | succ => congr 1

/-- A story `s` with `s.blue = 0` has no Left moves. -/
theorem isEmpty_leftMoves_of_blue_eq_zero (s : Story) (hb : s.blue = 0) :
    IsEmpty (s.toPGame : PGame.{u}).LeftMoves := by
  rw [toPGame_def, hb, natToPGame_zero]
  exact ⟨fun i ↦ (toLeftMovesAdd i).elim IsEmpty.false (fun c ↦ IsEmpty.false (toLeftMovesNeg c))⟩

/-- A story `s` with `s.red = 0` has no Right moves. -/
theorem isEmpty_rightMoves_of_red_eq_zero (s : Story) (hr : s.red = 0) :
    IsEmpty (s.toPGame : PGame.{u}).RightMoves := by
  rw [toPGame_def, hr, natToPGame_zero, neg_zero]
  exact ⟨fun j ↦ (toRightMovesAdd j).elim IsEmpty.false IsEmpty.false⟩

/-- Canonical equivalence between `ULift { _u : Unit // 0 < s.blue }` and `s.toPGame.LeftMoves`.
-/
def leftMovesEquiv (s : Story) :
    ULift.{u} { _u : Unit // 0 < s.blue } ≃ (s.toPGame : PGame.{u}).LeftMoves :=
  if hb : 0 < s.blue then
    let mv : (s.toPGame : PGame.{u}).LeftMoves :=
      match hs : s.blue with
      | 0 => False.elim (by omega)
      | b + 1 => cast (congrArg LeftMoves (by rw [toPGame_def, hs]))
          (toLeftMovesAdd.symm (Sum.inl default) :
            (natToPGame (b + 1) + -(natToPGame s.red) : PGame.{u}).LeftMoves)
    { toFun := fun _ ↦ mv, invFun := fun _ ↦ ULift.up ⟨(), hb⟩,
      left_inv := fun ⟨⟨⟨⟩, _⟩⟩ ↦ rfl, right_inv := fun i ↦ Subsingleton.elim _ i }
  else
    let _ : IsEmpty (ULift.{u} { _u : Unit // 0 < s.blue }) := ⟨fun x ↦ hb x.down.2⟩
    let _ := isEmpty_leftMoves_of_blue_eq_zero s (by omega)
    _root_.Equiv.equivOfIsEmpty _ _

/-- Canonical equivalence between `ULift { _u : Unit // 0 < s.red }` and `s.toPGame.RightMoves`.
-/
def rightMovesEquiv (s : Story) :
    ULift.{u} { _u : Unit // 0 < s.red } ≃ (s.toPGame : PGame.{u}).RightMoves :=
  if hr : 0 < s.red then
    let mv : (s.toPGame : PGame.{u}).RightMoves :=
      match hs : s.red with
      | 0 => False.elim (by omega)
      | r + 1 => cast (congrArg RightMoves (by rw [toPGame_def, hs]))
          (toRightMovesAdd.symm (Sum.inr (toRightMovesNeg.symm default)) :
            (natToPGame s.blue + -(natToPGame (r + 1)) : PGame.{u}).RightMoves)
    { toFun := fun _ ↦ mv, invFun := fun _ ↦ ULift.up ⟨(), hr⟩,
      left_inv := fun ⟨⟨⟨⟩, _⟩⟩ ↦ rfl, right_inv := fun j ↦ Subsingleton.elim _ j }
  else
    let _ : IsEmpty (ULift.{u} { _u : Unit // 0 < s.red }) := ⟨fun x ↦ hr x.down.2⟩
    let _ := isEmpty_rightMoves_of_red_eq_zero s (by omega)
    _root_.Equiv.equivOfIsEmpty _ _

/-- Every Left move from `s.toPGame` (when `0 < s.blue`) leads to `⟨s.blue - 1, s.red⟩.toPGame`.
-/
theorem toPGame_moveLeft (s : Story) (hb : 0 < s.blue) (i : (s.toPGame : PGame.{u}).LeftMoves) :
    (s.toPGame : PGame.{u}).moveLeft i = (⟨s.blue - 1, s.red⟩ : Story).toPGame := by
  rcases s with ⟨b', r⟩; dsimp only at hb ⊢
  cases b' with
  | zero => omega
  | succ b =>
    have hi : i = toLeftMovesAdd.symm (Sum.inl default) := Subsingleton.elim i _
    have hm : (Story.toPGame ⟨b + 1, r⟩ : PGame.{u}).moveLeft i =
        (natToPGame (b + 1) + -(natToPGame r) : PGame.{u}).moveLeft
          (toLeftMovesAdd.symm (Sum.inl default)) := by rw [hi]; rfl
    rw [hm, add_moveLeft_inl, natToPGame_succ_moveLeft, Nat.add_sub_cancel]; rfl

/-- Every Right move from `s.toPGame` (when `0 < s.red`) leads to `⟨s.blue, s.red - 1⟩.toPGame`.
-/
theorem toPGame_moveRight (s : Story) (hr : 0 < s.red) (j : (s.toPGame : PGame.{u}).RightMoves) :
    (s.toPGame : PGame.{u}).moveRight j = (⟨s.blue, s.red - 1⟩ : Story).toPGame := by
  rcases s with ⟨b, r'⟩; dsimp only at hr ⊢
  cases r' with
  | zero => omega
  | succ r =>
    have hj : j = toRightMovesAdd.symm (Sum.inr (toRightMovesNeg.symm default)) :=
      Subsingleton.elim j _
    have hm : (Story.toPGame ⟨b, r + 1⟩ : PGame.{u}).moveRight j =
        (natToPGame b + -(natToPGame (r + 1)) : PGame.{u}).moveRight
          (toRightMovesAdd.symm (Sum.inr (toRightMovesNeg.symm default))) := by rw [hj]; rfl
    rw [hm, add_moveRight_inr, moveRight_neg, natToPGame_succ_moveLeft, Nat.add_sub_cancel]; rfl

end Story

/-- The special zero game `specialZero = 1 - 1` (`\underline{0}`). -/
def specialZero : PGame.{u} := (1 : PGame.{u}) - 1

/-- Definitional unfolding of `specialZero`. -/
theorem specialZero_def : (specialZero : PGame.{u}) = 1 - 1 := rfl

/-- `specialZero` coincides with `Story.toPGame ⟨1, 1⟩`. -/
theorem specialZero_eq_story : (specialZero : PGame.{u}) = Story.toPGame ⟨1, 1⟩ := rfl

/-- `specialZero` is short (`IsShort`). -/
instance instIsShortSpecialZero : IsShort (specialZero : PGame.{u}) := by
  rw [specialZero_def]; infer_instance

/-- `specialZero` is numeric (`IsNumeric`). -/
instance instIsNumericSpecialZero : IsNumeric (specialZero : PGame.{u}) := by
  rw [specialZero_def]; infer_instance

/-- `specialZero` is Conway-equivalent to `0`. -/
theorem specialZero_equiv : (specialZero : PGame.{u}).Equiv 0 := sub_self_equiv 1

/-- The special integer form `specialInt k = intToPGame k + specialZero` (`\underline{k}`). -/
def specialInt (k : ℤ) : PGame.{u} := intToPGame k + specialZero

/-- Definitional unfolding of `specialInt`. -/
theorem specialInt_def (k : ℤ) : (specialInt k : PGame.{u}) = intToPGame k + specialZero := rfl

/-- Every `specialInt k` is short (`IsShort`). -/
instance specialInt_isShort (k : ℤ) : IsShort (specialInt k : PGame.{u}) := by
  rw [specialInt_def]; infer_instance

/-- Every `specialInt k` is numeric (`IsNumeric`). -/
instance specialInt_isNumeric (k : ℤ) : IsNumeric (specialInt k : PGame.{u}) := by
  rw [specialInt_def]; infer_instance

/-- Every `specialInt k` is Conway-equivalent to `intToPGame k`. -/
theorem specialInt_equiv (k : ℤ) : (specialInt k : PGame.{u}).Equiv (intToPGame k) :=
  ((PGame.Equiv.refl (intToPGame k)).add_congr specialZero_equiv).trans
    (add_zero_equiv (intToPGame k))

/-! ### 3. Towers, brick-removal semantics, and Teetering Positions -/

/-- A tower in Teetering Towers is a finite list of stories ordered from bottom (`head`) to top
(`last`). -/
abbrev Tower : Type := List Story

namespace Tower

/-- Ordinal-sum pre-game semantics of a tower `T` via `listOrdinalSum`. -/
def toPGame (T : Tower) : PGame.{u} :=
  listOrdinalSum (T.map Story.toPGame)

/-- Definitional unfolding of `Tower.toPGame`. -/
theorem toPGame_def (T : Tower) :
    (T.toPGame : PGame.{u}) = listOrdinalSum (T.map Story.toPGame) := rfl

/-- The empty tower denotes the zero pre-game `0`. -/
@[simp, grind =]
theorem toPGame_nil : (Tower.toPGame [] : PGame.{u}) = 0 := rfl

/-- A singleton tower `[s]` denotes `s.toPGame`. -/
@[simp, grind =]
theorem toPGame_singleton (s : Story) : (Tower.toPGame [s] : PGame.{u}) = s.toPGame := rfl

/-- Recursive unfolding of `Tower.toPGame` on a tower with at least two stories. -/
@[simp, grind =]
theorem toPGame_cons_cons (s₁ s₂ : Story) (rest : Tower) :
    (Tower.toPGame (s₁ :: s₂ :: rest) : PGame.{u}) =
      s₁.toPGame.ordinalSum (Tower.toPGame (s₂ :: rest)) := rfl

/-- Conway equivalence between `Tower.toPGame (s :: T)` and `s.toPGame.ordinalSum T.toPGame`. -/
theorem toPGame_cons_equiv (s : Story) (T : Tower) :
    (Tower.toPGame (s :: T) : PGame.{u}).Equiv (s.toPGame.ordinalSum T.toPGame) :=
  listOrdinalSum_cons_equiv s.toPGame (T.map Story.toPGame)

/-- Every tower pre-game `T.toPGame` is short (`IsShort`). -/
instance instIsShortTowerToPGame (T : Tower) : IsShort (T.toPGame : PGame.{u}) :=
  isShort_listOrdinalSum fun _ hg ↦ by
    rcases List.mem_map.mp hg with ⟨s, _, rfl⟩; exact Story.instIsShortStoryToPGame s

/-- Every tower pre-game `T.toPGame` is numeric (`IsNumeric`). -/
instance instIsNumericTowerToPGame (T : Tower) : IsNumeric (T.toPGame : PGame.{u}) :=
  isNumeric_listOrdinalSum fun _ hg ↦ by
    rcases List.mem_map.mp hg with ⟨s, _, rfl⟩; exact Story.instIsNumericStoryToPGame s

/-- Total brick count of a tower `T`. -/
def totalBricks (T : Tower) : ℕ :=
  T.foldl (fun acc s ↦ acc + s.blue + s.red) 0

private theorem foldl_totalBricks_eq (T : Tower) (a : ℕ) :
    T.foldl (fun acc s ↦ acc + s.blue + s.red) a = a + totalBricks T := by
  induction T generalizing a with
  | nil => simp [totalBricks]
  | cons s _ ih =>
    simp only [totalBricks, List.foldl_cons, Nat.zero_add]
    rw [ih (a + s.blue + s.red), ih (s.blue + s.red)]; omega

private theorem totalBricks_cons (s : Story) (T : Tower) :
    totalBricks (s :: T) = s.blue + s.red + totalBricks T := by
  simp only [totalBricks, List.foldl_cons, Nat.zero_add]
  exact foldl_totalBricks_eq T (s.blue + s.red)

private theorem totalBricks_append (T₁ T₂ : Tower) :
    totalBricks (T₁ ++ T₂) = totalBricks T₁ + totalBricks T₂ := by
  induction T₁ with
  | nil => simp [totalBricks]
  | cons _ _ ih => rw [List.cons_append, totalBricks_cons, totalBricks_cons, ih]; omega

/-- Result of removing one blue brick from story `i` and deleting every story above `i`. -/
def removeBlue (T : Tower) (i : Fin T.length) : Tower :=
  T.take i.1 ++ [⟨T[i].blue - 1, T[i].red⟩]

/-- Result of removing one red brick from story `j` and deleting every story above `j`. -/
def removeRed (T : Tower) (j : Fin T.length) : Tower :=
  T.take j.1 ++ [⟨T[j].blue, T[j].red - 1⟩]

private theorem totalBricks_split (T : Tower) (i : Fin T.length) :
    totalBricks T = totalBricks (T.take i.1) + (T[i].blue + T[i].red) +
      totalBricks (T.drop (i.1 + 1)) := by
  have hsplit : T = T.take i.1 ++ T[i] :: T.drop (i.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop i.1 T]
    congr 1; exact List.drop_eq_getElem_cons i.isLt
  conv_lhs => rw [hsplit]
  rw [totalBricks_append, totalBricks_cons]; omega

private theorem measure_replace_lt (T : Tower) (i : Fin T.length) (s' : Story)
    (hs : s'.blue + s'.red < T[i].blue + T[i].red) :
    totalBricks (T.take i.1 ++ [s']) + (T.take i.1 ++ [s']).length < totalBricks T + T.length := by
  have hsplit := totalBricks_split T i
  have hlen : (T.take i.1 ++ [s']).length = i.1 + 1 := by simp [List.length_take]
  have hbricks : totalBricks (T.take i.1 ++ [s']) =
      totalBricks (T.take i.1) + (s'.blue + s'.red) := by
    simp only [totalBricks_append, totalBricks_cons]
    rw [show totalBricks [] = 0 from rfl]; omega
  omega

private theorem measure_removeBlue_lt (T : Tower) (i : Fin T.length) (hb : 0 < T[i].blue) :
    totalBricks (T.removeBlue i) + (T.removeBlue i).length < totalBricks T + T.length :=
  measure_replace_lt T i ⟨T[i].blue - 1, T[i].red⟩ (by dsimp only; omega)

private theorem measure_removeRed_lt (T : Tower) (j : Fin T.length) (hr : 0 < T[j].red) :
    totalBricks (T.removeRed j) + (T.removeRed j).length < totalBricks T + T.length :=
  measure_replace_lt T j ⟨T[j].blue, T[j].red - 1⟩ (by dsimp only; omega)

/-- Direct brick-removal pre-game semantics of a tower `T`: Left removes a blue brick from some
story `i` together with all stories above `i`, and Right removes a red brick from some story `j`
together with all stories above `j`. -/
def brickPGame (T : Tower) : PGame.{u} :=
  PGame.mk
    (ULift.{u} { i : Fin T.length // 0 < T[i].blue })
    (ULift.{u} { j : Fin T.length // 0 < T[j].red })
    (fun i ↦ brickPGame (T.removeBlue i.down.1))
    (fun j ↦ brickPGame (T.removeRed j.down.1))
termination_by T.totalBricks + T.length
decreasing_by
  · exact measure_removeBlue_lt T i.down.1 i.down.2
  · exact measure_removeRed_lt T j.down.1 j.down.2

/-- Equation lemma unfolding `Tower.brickPGame` as a `PGame.mk` node. -/
theorem brickPGame_def (T : Tower) :
    (T.brickPGame : PGame.{u}) =
      PGame.mk
        (ULift.{u} { i : Fin T.length // 0 < T[i].blue })
        (ULift.{u} { j : Fin T.length // 0 < T[j].red })
        (fun i ↦ brickPGame (T.removeBlue i.down.1))
        (fun j ↦ brickPGame (T.removeRed j.down.1)) := by
  conv_lhs => rw [brickPGame]

end Tower

end Papers.arxiv_2305_16516

end

public noncomputable section

namespace Papers.arxiv_2305_16516

open SetTheory PGame

universe u

namespace Tower

private def singletonIdxEquiv (P : Story → Prop) (s : Story) :
    ULift.{u} { i : Fin ([s] : Tower).length // P ([s] : Tower)[i] } ≃
      ULift.{u} { _u : Unit // P s } where
  toFun p := ULift.up ⟨(), by
    have h0 : p.down.1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.down.1.isLt)
    exact Eq.mp (congrArg (fun k : Fin ([s] : Tower).length ↦ P ([s] : Tower)[k]) h0) p.down.2⟩
  invFun q := ULift.up ⟨⟨0, Nat.zero_lt_one⟩, q.down.2⟩
  left_inv p := by ext; exact (Nat.lt_one_iff.mp p.down.1.isLt).symm
  right_inv _ := rfl

private def consIdxEquiv (P : Story → Prop) (s : Story) (tail : Tower) :
    ULift.{u} { i : Fin (s :: tail).length // P (s :: tail)[i] } ≃
      ULift.{u} { _u : Unit // P s } ⊕ ULift.{u} { k : Fin tail.length // P tail[k] } where
  toFun p := match h : p.down.1.1 with
    | 0 => Sum.inl (ULift.up ⟨(), by simpa [h] using p.down.2⟩)
    | k + 1 =>
      have hk : k < tail.length := by have := p.down.1.isLt; simp [h] at this; omega
      Sum.inr (ULift.up ⟨⟨k, hk⟩, by simpa [h] using p.down.2⟩)
  invFun
    | Sum.inl q => ULift.up ⟨⟨0, Nat.zero_lt_succ tail.length⟩, q.down.2⟩
    | Sum.inr q => ULift.up ⟨⟨q.down.1.1 + 1, Nat.succ_lt_succ q.down.1.isLt⟩, q.down.2⟩
  left_inv p := by rcases p with ⟨⟨⟨_ | k, hi⟩, hp⟩⟩ <;> rfl
  right_inv x := by rcases x with ⟨⟨⟨⟩, _⟩⟩ | ⟨⟨⟨_, _⟩, _⟩⟩ <;> rfl

private def relabellingOfEq {a b : PGame.{u}} (h : a = b) : Relabelling a b :=
  h ▸ Relabelling.refl a

private theorem toPGame_cons_ne_nil (s : Story) {tail : Tower} (hne : tail ≠ []) :
    (Tower.toPGame (s :: tail) : PGame.{u}) = s.toPGame.ordinalSum (Tower.toPGame tail) := by
  cases tail with | nil => exact absurd rfl hne | cons _ _ => rfl

private theorem removeBlue_ne_nil (T : Tower) (i : Fin T.length) : removeBlue T i ≠ [] := by
  simp [removeBlue]

private theorem removeRed_ne_nil (T : Tower) (j : Fin T.length) : removeRed T j ≠ [] := by
  simp [removeRed]

private abbrev brickMk (T : Tower) : PGame.{u} :=
  PGame.mk (ULift.{u} { i : Fin T.length // 0 < T[i].blue })
    (ULift.{u} { j : Fin T.length // 0 < T[j].red })
    (fun i ↦ brickPGame (removeBlue T i.down.1)) (fun j ↦ brickPGame (removeRed T j.down.1))

private abbrev ordBrickMk (s : Story) (tail : Tower) : PGame.{u} :=
  PGame.mk (s.toPGame.LeftMoves ⊕ ULift.{u} { k : Fin tail.length // 0 < tail[k].blue })
    (s.toPGame.RightMoves ⊕ ULift.{u} { k : Fin tail.length // 0 < tail[k].red })
    (Sum.elim s.toPGame.moveLeft
      (fun k ↦ s.toPGame.ordinalSum (brickPGame (removeBlue tail k.down.1))))
    (Sum.elim s.toPGame.moveRight
      (fun k ↦ s.toPGame.ordinalSum (brickPGame (removeRed tail k.down.1))))

private def brickPGameRelabellingAux :
    ∀ (m : ℕ) (T : Tower), T.totalBricks + T.length ≤ m →
      (T.brickPGame : PGame.{u}).Relabelling T.toPGame
  | _, [], _ => by
    have hL : (brickPGame [] : PGame.{u}) = brickMk [] := brickPGame_def []
    have hR : (Tower.toPGame [] : PGame.{u}) = PGame.mk PEmpty PEmpty PEmpty.elim PEmpty.elim := rfl
    let r : Relabelling (brickMk.{u} []) (PGame.mk PEmpty PEmpty PEmpty.elim PEmpty.elim) :=
      @Relabelling.mk (brickMk []) (PGame.mk PEmpty PEmpty PEmpty.elim PEmpty.elim)
        { toFun := fun i ↦ i.down.1.elim0, invFun := PEmpty.elim,
          left_inv := fun i ↦ i.down.1.elim0, right_inv := fun x ↦ x.elim }
        { toFun := fun j ↦ j.down.1.elim0, invFun := PEmpty.elim,
          left_inv := fun j ↦ j.down.1.elim0, right_inv := fun x ↦ x.elim }
        (fun i ↦ i.down.1.elim0) (fun j ↦ (PEmpty.elim : PEmpty.{u + 1} → _) j)
    exact (relabellingOfEq hL).trans (r.trans (relabellingOfEq hR.symm))
  | 0, _ :: _, hm => False.elim (by simp at hm)
  | n + 1, [s], _ => by
    let eL := (singletonIdxEquiv.{u} (fun x ↦ 0 < x.blue) s).trans s.leftMovesEquiv
    let eR := (singletonIdxEquiv.{u} (fun x ↦ 0 < x.red) s).trans s.rightMovesEquiv
    have hL : (brickPGame [s] : PGame.{u}) = brickMk [s] := brickPGame_def [s]
    have hS : (s.toPGame : PGame.{u}) = PGame.mk s.toPGame.LeftMoves s.toPGame.RightMoves
        s.toPGame.moveLeft s.toPGame.moveRight := (mk_move _).symm
    let r : Relabelling (brickMk.{u} [s]) (PGame.mk s.toPGame.LeftMoves
        s.toPGame.RightMoves s.toPGame.moveLeft s.toPGame.moveRight) :=
      @Relabelling.mk _ _ eL eR
        (fun i ↦ by
          change ULift.{u} { i : Fin ([s] : Tower).length // 0 < ([s] : Tower)[i].blue } at i
          have hi0 : i.down.1.1 = 0 := Nat.lt_one_iff.mp i.down.1.isLt
          have hrb : removeBlue [s] i.down.1 = [⟨s.blue - 1, s.red⟩] := by simp [removeBlue]
          have hpos : 0 < s.blue := by have := i.down.2; simpa [hi0] using this
          change Relabelling (brickPGame (removeBlue [s] i.down.1)) (s.toPGame.moveLeft (eL i))
          rw [hrb, Story.toPGame_moveLeft s hpos]
          refine brickPGameRelabellingAux n [⟨s.blue - 1, s.red⟩] ?_
          have hlt := measure_removeBlue_lt [s] i.down.1 i.down.2; rw [hrb] at hlt; omega)
        (fun j ↦ by
          change s.toPGame.RightMoves at j
          let j₀ := eR.symm j
          have hj0 : j₀.down.1.1 = 0 := Nat.lt_one_iff.mp j₀.down.1.isLt
          have hrr : removeRed [s] j₀.down.1 = [⟨s.blue, s.red - 1⟩] := by simp [removeRed]
          have hpos : 0 < s.red := by have := j₀.down.2; simpa [hj0] using this
          change Relabelling (brickPGame (removeRed [s] j₀.down.1)) (s.toPGame.moveRight j)
          rw [hrr, Story.toPGame_moveRight s hpos]
          refine brickPGameRelabellingAux n [⟨s.blue, s.red - 1⟩] ?_
          have hlt := measure_removeRed_lt [s] j₀.down.1 j₀.down.2; rw [hrr] at hlt; omega)
    exact (relabellingOfEq hL).trans (r.trans (relabellingOfEq hS.symm))
  | n + 1, s :: s' :: rest, hm => by
    let tail : Tower := s' :: rest
    let eL := (consIdxEquiv.{u} (fun x ↦ 0 < x.blue) s tail).trans
      (_root_.Equiv.sumCongr s.leftMovesEquiv (_root_.Equiv.refl _))
    let eR := (consIdxEquiv.{u} (fun x ↦ 0 < x.red) s tail).trans
      (_root_.Equiv.sumCongr s.rightMovesEquiv (_root_.Equiv.refl _))
    have hL : (brickPGame (s :: tail) : PGame.{u}) = brickMk (s :: tail) := brickPGame_def _
    have hTail_eq : (brickPGame tail : PGame.{u}) = brickMk tail := brickPGame_def tail
    have hOrd_eq : s.toPGame.ordinalSum (brickPGame tail) = ordBrickMk s tail := by
      rw [hTail_eq, ordinalSum_mk]
    have hm' : totalBricks (s :: tail) + (s :: tail).length ≤ n + 1 := hm
    have htm : tail.totalBricks + tail.length ≤ n := by
      rw [totalBricks_cons s tail, List.length_cons] at hm'; omega
    have ihTail := brickPGameRelabellingAux n tail htm
    let step1 : Relabelling (brickMk.{u} (s :: tail)) (ordBrickMk.{u} s tail) :=
      @Relabelling.mk _ _ eL eR
        (fun i ↦ by
          change ULift.{u} { i : Fin (s :: tail).length // 0 < (s :: tail)[i].blue } at i
          rcases i with ⟨⟨⟨_ | k, hi⟩, hb⟩⟩
          · have hrb : removeBlue (s :: tail) ⟨0, hi⟩ = [⟨s.blue - 1, s.red⟩] := rfl
            change Relabelling (brickPGame (removeBlue (s :: tail) ⟨0, hi⟩)) (s.toPGame.moveLeft _)
            rw [hrb, Story.toPGame_moveLeft s hb]
            refine brickPGameRelabellingAux n [⟨s.blue - 1, s.red⟩] ?_
            have hlt := measure_removeBlue_lt (s :: tail) ⟨0, hi⟩ hb; rw [hrb] at hlt; omega
          · have hk : k < tail.length := Nat.lt_of_succ_lt_succ hi
            have hrb : removeBlue (s :: tail) ⟨k + 1, hi⟩ = s :: removeBlue tail ⟨k, hk⟩ := rfl
            change Relabelling (brickPGame (removeBlue (s :: tail) ⟨k + 1, hi⟩))
              (s.toPGame.ordinalSum (brickPGame (removeBlue tail ⟨k, hk⟩)))
            rw [hrb]
            have hlt := measure_removeBlue_lt (s :: tail) ⟨k + 1, hi⟩ hb; rw [hrb] at hlt
            have hsub := measure_removeBlue_lt tail ⟨k, hk⟩ hb
            have ihFull := brickPGameRelabellingAux n (s :: removeBlue tail ⟨k, hk⟩) (by omega)
            have ihSub := brickPGameRelabellingAux n (removeBlue tail ⟨k, hk⟩) (by omega)
            rw [toPGame_cons_ne_nil s (removeBlue_ne_nil tail ⟨k, hk⟩)] at ihFull
            exact ihFull.trans ((Relabelling.refl s.toPGame).ordinalSumCongr ihSub).symm)
        (fun j ↦ by
          change s.toPGame.RightMoves ⊕ ULift.{u} { k : Fin tail.length // 0 < tail[k].red } at j
          rcases j with a | ⟨k, hk⟩
          · let j₀ := eR.symm (Sum.inl a)
            have hj₀ : j₀.down.1.1 = 0 := by simp [j₀, eR, consIdxEquiv]
            have hpos : 0 < s.red := j₀.down.2
            have hrr : removeRed (s :: tail) j₀.down.1 = [⟨s.blue, s.red - 1⟩] := by
              simp [removeRed, hj₀]
            change Relabelling (brickPGame (removeRed (s :: tail) j₀.down.1))
              (s.toPGame.moveRight a)
            rw [hrr, Story.toPGame_moveRight s hpos]
            refine brickPGameRelabellingAux n [⟨s.blue, s.red - 1⟩] ?_
            have hlt := measure_removeRed_lt (s :: tail) j₀.down.1 hpos; rw [hrr] at hlt; omega
          · let j₀ := eR.symm (Sum.inr ⟨k, hk⟩)
            have hrr : removeRed (s :: tail) j₀.down.1 = s :: removeRed tail k := rfl
            change Relabelling (brickPGame (removeRed (s :: tail) j₀.down.1))
              (s.toPGame.ordinalSum (brickPGame (removeRed tail k)))
            rw [hrr]
            have hlt := measure_removeRed_lt (s :: tail) j₀.down.1 j₀.down.2; rw [hrr] at hlt
            have hsub := measure_removeRed_lt tail k hk
            have ihFull := brickPGameRelabellingAux n (s :: removeRed tail k) (by omega)
            have ihSub := brickPGameRelabellingAux n (removeRed tail k) (by omega)
            rw [toPGame_cons_ne_nil s (removeRed_ne_nil tail k)] at ihFull
            exact ihFull.trans ((Relabelling.refl s.toPGame).ordinalSumCongr ihSub).symm)
    exact (relabellingOfEq hL).trans
      (step1.trans ((relabellingOfEq hOrd_eq.symm).trans
        ((Relabelling.refl s.toPGame).ordinalSumCongr ihTail)))

/-- Structural relabelling identifying the direct brick-removal semantics `T.brickPGame` with the
iterated ordinal-sum semantics `T.toPGame`. -/
def brickPGameRelabelling (T : Tower) : (T.brickPGame : PGame.{u}).Relabelling T.toPGame :=
  brickPGameRelabellingAux (T.totalBricks + T.length) T le_rfl

/-- Direct brick-removal semantics `T.brickPGame` and iterated ordinal-sum semantics `T.toPGame`
are equivalent modulo domination. -/
theorem brickPGame_equivModDom_toPGame (T : Tower) :
    (T.brickPGame : PGame.{u}).EquivModDom T.toPGame :=
  (brickPGameRelabelling T).equivModDom

/-- Direct brick-removal semantics `T.brickPGame` and iterated ordinal-sum semantics `T.toPGame`
are Conway-equivalent. -/
theorem brickPGame_equiv_toPGame (T : Tower) :
    (T.brickPGame : PGame.{u}).Equiv T.toPGame :=
  (brickPGameRelabelling T).equiv

end Tower
end Papers.arxiv_2305_16516
end

@[expose] public noncomputable section
namespace Papers.arxiv_2305_16516
open SetTheory PGame
universe u

namespace Tower
/-- Every direct brick-removal tower game `T.brickPGame` is short (`IsShort`). -/
instance instIsShortBrickPGame (T : Tower) : IsShort (T.brickPGame : PGame.{u}) :=
  (brickPGameRelabelling T).symm.isShort

/-- Every direct brick-removal tower game `T.brickPGame` is numeric (`IsNumeric`). -/
instance instIsNumericBrickPGame (T : Tower) : IsNumeric (T.brickPGame : PGame.{u}) :=
  (brickPGameRelabelling T).symm.isNumeric
end Tower

/-- A position in Teetering Towers is a finite list of towers played in disjunctive sum. -/
abbrev TeeteringPosition : Type := List Tower

namespace TeeteringPosition

/-- Disjunctive-sum pre-game semantics of a Teetering Towers position via `Tower.toPGame`. -/
def toPGame : TeeteringPosition → PGame.{u}
  | [] => 0
  | T :: Ps => T.toPGame + toPGame Ps

/-- The empty Teetering Towers position denotes `0`. -/
@[simp, grind =]
theorem toPGame_nil : (TeeteringPosition.toPGame [] : PGame.{u}) = 0 := rfl

/-- Recursive unfolding of `TeeteringPosition.toPGame` on `T :: Ps`. -/
@[simp, grind =]
theorem toPGame_cons (T : Tower) (Ps : TeeteringPosition) :
    (TeeteringPosition.toPGame (T :: Ps) : PGame.{u}) = T.toPGame + toPGame Ps := rfl

/-- A single-tower position `[T]` is Conway-equivalent to `T.toPGame`. -/
theorem toPGame_singleton_equiv (T : Tower) :
    (TeeteringPosition.toPGame [T] : PGame.{u}).Equiv T.toPGame := add_zero_equiv T.toPGame

/-- Every Teetering Towers position `P.toPGame` is short (`IsShort`). -/
instance instIsShortTeeteringPositionToPGame (P : TeeteringPosition) :
    IsShort (P.toPGame : PGame.{u}) := by
  induction P with | nil => exact instIsShortZero | cons T _ _ => exact instIsShortAdd T.toPGame _

/-- Every Teetering Towers position `P.toPGame` is numeric (`IsNumeric`). -/
instance instIsNumericTeeteringPositionToPGame (P : TeeteringPosition) :
    IsNumeric (P.toPGame : PGame.{u}) := by
  induction P with
  | nil => exact instIsNumericZero
  | cons T _ _ => exact instIsNumericAdd T.toPGame _

/-- Direct brick-removal disjunctive-sum pre-game of a Teetering Towers position. -/
def brickPGame : TeeteringPosition → PGame.{u}
  | [] => 0
  | T :: Ps => T.brickPGame + brickPGame Ps

/-- Equivalence modulo domination between `P.brickPGame` and `P.toPGame`. -/
theorem brickPGame_equivModDom_toPGame (P : TeeteringPosition) :
    (P.brickPGame : PGame.{u}).EquivModDom P.toPGame := by
  induction P with
  | nil => exact EquivModDom.refl 0
  | cons T _ ih => exact (Tower.brickPGame_equivModDom_toPGame T).add_congr ih

/-- Conway equivalence between `P.brickPGame` and `P.toPGame`. -/
theorem brickPGame_equiv_toPGame (P : TeeteringPosition) :
    (P.brickPGame : PGame.{u}).Equiv P.toPGame := (brickPGame_equivModDom_toPGame P).equiv

/-- Every direct brick-removal position `P.brickPGame` is short (`IsShort`). -/
instance instIsShortTeeteringPositionBrickPGame (P : TeeteringPosition) :
    IsShort (P.brickPGame : PGame.{u}) := by
  induction P with
  | nil => change IsShort (0 : PGame.{u}); exact instIsShortZero
  | cons T Ps _ => change IsShort (T.brickPGame + brickPGame Ps); infer_instance

/-- Every direct brick-removal position `P.brickPGame` is numeric (`IsNumeric`). -/
instance instIsNumericTeeteringPositionBrickPGame (P : TeeteringPosition) :
    IsNumeric (P.brickPGame : PGame.{u}) := by
  induction P with
  | nil => change IsNumeric (0 : PGame.{u}); exact instIsNumericZero
  | cons T Ps _ => change IsNumeric (T.brickPGame + brickPGame Ps); infer_instance

end TeeteringPosition

/-- The three-tower Teetering Towers example position (`SumOfTowers`). -/
def figSumOfTowers : TeeteringPosition := [[⟨1, 2⟩, ⟨2, 2⟩], [⟨2, 2⟩, ⟨3, 2⟩, ⟨0, 1⟩], [⟨5, 3⟩]]

/-- The three-tower Teetering Towers example position equivalent to a Hackenbush position
(`HackenbushTowers`). -/
def figHackenbushTowers : TeeteringPosition :=
  [[⟨0, 2⟩, ⟨0, 1⟩], [⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], [⟨4, 2⟩]]

/-- `figSumOfTowers.toPGame` is numeric (`IsNumeric`). -/
theorem figSumOfTowers_isNumeric : IsNumeric (figSumOfTowers.toPGame : PGame.{u}) := inferInstance

/-- `figSumOfTowers.toPGame` is short (`IsShort`). -/
theorem figSumOfTowers_isShort : IsShort (figSumOfTowers.toPGame : PGame.{u}) := inferInstance

/-- `figHackenbushTowers.toPGame` is numeric (`IsNumeric`). -/
theorem figHackenbushTowers_isNumeric : IsNumeric (figHackenbushTowers.toPGame : PGame.{u}) :=
  inferInstance

/-- `figHackenbushTowers.toPGame` is short (`IsShort`). -/
theorem figHackenbushTowers_isShort : IsShort (figHackenbushTowers.toPGame : PGame.{u}) :=
  inferInstance

/-- The first two towers of `figHackenbushTowers` consist entirely of monochromatic stories. -/
theorem figHackenbushTowers_prefix_monochromatic :
    ∀ T ∈ figHackenbushTowers.take 2, ∀ s ∈ T, s.blue = 0 ∨ s.red = 0 := by decide

end Papers.arxiv_2305_16516

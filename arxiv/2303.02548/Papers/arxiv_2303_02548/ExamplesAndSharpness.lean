module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.WalkLifting

/-!
# Figure 1 Examples and Cut-Vertex Sharpness Constructions

Concrete finite multigraph and parameterized cut-vertex bowtie multigraph constructions
establishing the walk, cycle, dynamic-edge-set, and degree-threshold sharpness claims of the
source paper under standard Lean axioms.

## Main declarations

* `fig1H`, `fig1G`, `fig1Col`: `3`-color graph `K_{1,2}` and `7`-vertex, `16`-edge multigraph.
* `fig1P`, `fig1_P_isDynamicHCycle`, `fig1_no_long_hCycle_through_right_lobe`: `2`-change dynamic
  `H`-cycle `P` of length `4` and absence of `0`-change `H`-cycles of length `> 2` in `{4, 5, 6}`.
* `fig1T`, `fig1_T_isDynamicHPath`: `1`-change dynamic `H`-path and `H`-trail `T` of length `4`.
* `fig1C`, `fig1CRepaired`, `fig1_C_discrepancy`, `fig1_C_repaired_isDynamicHCycle`,
  `fig1_no_le_one_change_dynamicHCycle_right_lobe`: wrap-around non-adjacency of `C`, `2`-change
  lower bound on right-lobe dynamic `H`-cycles of length `> 2`, and `2`-change repair.
* `fig1_dynamicEdgeSets`: `E_{v_1 v_4}` is dynamic whereas `E_{v_1 v_2}` is not (`N_H = {R}`).
* `twoCliqueCutGraph`, `twoCliqueCutCol`, `minDegree_dynamicHCycle_length_sharp`,
  `dynamicOre_part_b_threshold_sharp`: union of two `K_m^r` multigraphs sharing cut-vertex `m - 1`,
  proving sharpness of the minimum-dynamic-degree cycle bound and Dynamic Ore part (b) threshold.

## Source correspondence

Corresponds to `fig:dynamic_edge` (`main.tex` lines 101–168) and the examples and sharpness
constructions in `main.tex` lines 178, 186, 225, and 340 of
`main.tex` (`arXiv:2303.02548`).

## Formalization Notes

In `main.tex` line 178, `C = (v_4, e_9, v_5, e_{14}, e_{13}, v_6, e_{15}, v_7, e_{11}, v_4)` has
last edge `e_{11}` (color `G`) non-adjacent in `H` to first edge `e_9` (color `B`), so `C` is not
a closed dynamic `H`-walk (`fig1_C_discrepancy`), and every dynamic `H`-cycle of length `> 2`
through `{v_5, v_6, v_7}` requires at least `2` changes
(`fig1_no_le_one_change_dynamicHCycle_right_lobe`, `fig1_C_repaired_isDynamicHCycle`).
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section WalkHelpers

variable {V E C : Type*} {G : Graph V E}

private def stepEnds : ∀ {u v : V}, DynamicWalk G u v → List (E(G) × E(G))
  | _, _, .nil => []
  | _, _, .cons es hne hlink rest =>
    (⟨es.head hne, (hlink _ (List.head_mem hne)).edge_mem⟩,
     ⟨es.getLast hne, (hlink _ (List.getLast_mem hne)).edge_mem⟩) :: stepEnds rest

private def stepChanges : ∀ {u v : V}, DynamicWalk G u v → List ℕ
  | _, _, .nil => []
  | _, _, .cons es _ _ rest => (es.length - 1) :: stepChanges rest

private lemma stepEnds_length : ∀ {u v : V} (W : DynamicWalk G u v), (stepEnds W).length = W.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ rest => by simp [stepEnds, stepEnds_length rest]

private lemma stepChanges_length :
    ∀ {u v : V} (W : DynamicWalk G u v), (stepChanges W).length = W.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ rest => by simp [stepChanges, stepChanges_length rest]

private lemma stepChanges_sum :
    ∀ {u v : V} (W : DynamicWalk G u v), (stepChanges W).sum = W.changes
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ rest => by simp [stepChanges, stepChanges_sum rest]

private lemma support_getElem_length :
    ∀ {u v : V} (W : DynamicWalk G u v),
      W.support[W.length]'(by rw [W.length_support]; omega) = v
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ rest => by simpa using support_getElem_length rest

private lemma firstEdge?_eq_stepEnds_zero :
    ∀ {u v : V} (W : DynamicWalk G u v) (hpos : 0 < W.length),
      W.firstEdge? = some ((stepEnds W)[0]'(by rw [stepEnds_length]; exact hpos)).1
  | _, _, .nil, hpos => by simp at hpos
  | _, _, .cons _ _ _ _, _ => by simp [stepEnds, DynamicWalk.firstEdge?_cons_eq]

private lemma lastEdge?_eq_stepEnds_pred :
    ∀ {u v : V} (W : DynamicWalk G u v) (hpos : 0 < W.length),
      W.lastEdge? = some ((stepEnds W)[W.length - 1]'(by rw [stepEnds_length]; omega)).2
  | _, _, .nil, hpos => by simp at hpos
  | _, _, .cons _ _ _ .nil, _ => by simp [stepEnds, DynamicWalk.lastEdge?_cons_nil]
  | _, _, .cons es hne hlink (.cons es' hne' hlink' rest), _ => by
    rw [DynamicWalk.lastEdge?_cons_of_not_nil hne hlink (DynamicWalk.not_nil_cons _ _ _ _)]
    simpa [stepEnds] using
      lastEdge?_eq_stepEnds_pred (DynamicWalk.cons es' hne' hlink' rest) (by simp)

private lemma stepEnds_isLink_and_change :
    ∀ {u v : V} (W : DynamicWalk G u v) (i : ℕ) (hi : i < W.length),
      G.IsLink ((stepEnds W)[i]'(by rw [stepEnds_length]; exact hi)).1.1
        (W.support[i]'(by rw [W.length_support]; omega))
        (W.support[i + 1]'(by rw [W.length_support]; omega)) ∧
      G.IsLink ((stepEnds W)[i]'(by rw [stepEnds_length]; exact hi)).2.1
        (W.support[i]'(by rw [W.length_support]; omega))
        (W.support[i + 1]'(by rw [W.length_support]; omega)) ∧
      (((stepEnds W)[i]'(by rw [stepEnds_length]; exact hi)).1 ≠
          ((stepEnds W)[i]'(by rw [stepEnds_length]; exact hi)).2 →
        1 ≤ (stepChanges W)[i]'(by rw [stepChanges_length]; exact hi))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons es hne hlink rest, 0, _ => by
    refine ⟨by cases rest <;> simpa [stepEnds] using hlink _ (List.head_mem hne),
      by cases rest <;> simpa [stepEnds] using hlink _ (List.getLast_mem hne), fun hne_e ↦ ?_⟩
    rcases es with _ | ⟨_, _ | ⟨_, _⟩⟩
    · exact (hne rfl).elim
    · simp [stepEnds] at hne_e
    · simp [stepChanges]
  | _, _, .cons _ _ _ rest, i + 1, hi => by
    simpa [stepEnds, stepChanges] using stepEnds_isLink_and_change rest i (by simpa using hi)

private lemma step_adj_of_isDynamicHWalk {H : LoopedGraph C} {c : E(G) → C} :
    ∀ {u v : V} (W : DynamicWalk G u v), W.IsDynamicHWalk H c →
      ∀ (i : ℕ) (hi : i + 1 < W.length),
        H.Adj (c ((stepEnds W)[i]'(by rw [stepEnds_length]; omega)).2)
          (c ((stepEnds W)[i + 1]'(by rw [stepEnds_length]; omega)).1)
  | _, _, .nil, _, _, hi => by simp at hi
  | _, _, .cons _ _ _ .nil, _, _, hi => by simp at hi
  | _, _, .cons _ _ _ (.cons es₂ hne₂ hlink₂ rest), hW, 0, _ => by
    rw [DynamicWalk.isDynamicHWalk_cons] at hW
    have hmem : ⟨es₂.head hne₂, (hlink₂ _ (List.head_mem hne₂)).edge_mem⟩ ∈
        (DynamicWalk.cons es₂ hne₂ hlink₂ rest).firstEdge? := by
      rw [DynamicWalk.firstEdge?_cons_eq]; rfl
    simpa [stepEnds] using hW.2 _ hmem
  | _, _, .cons _ _ _ rest, hW, i + 1, hi => by
    rw [DynamicWalk.isDynamicHWalk_cons] at hW
    simpa [stepEnds] using step_adj_of_isDynamicHWalk rest hW.1 i (by simpa using hi)

private def finNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨if i.1 + 1 = L then 0 else i.1 + 1, by have := i.isLt; split_ifs <;> omega⟩

private def finPrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨if i.1 = 0 then L - 1 else i.1 - 1, by have := i.isLt; split_ifs <;> omega⟩

private lemma finNext_finPrev {L : ℕ} (i : Fin L) : finNext (finPrev i) = i := by
  have := i.isLt; apply Fin.ext
  by_cases h0 : i.1 = 0
  · simp [finNext, finPrev, h0]; omega
  · simp [finNext, finPrev, h0]; split_ifs <;> omega

private lemma finPrev_finNext {L : ℕ} (i : Fin L) : finPrev (finNext i) = i := by
  have := i.isLt; apply Fin.ext
  by_cases h1 : i.1 + 1 = L <;> simp [finNext, finPrev, h1]; omega

private lemma closed_support_next {u : V} (W : DynamicWalk G u u) (i : Fin W.length) :
    W.support[i.1 + 1]'(by rw [W.length_support]; have := i.isLt; omega) =
      W.support[(finNext i).1]'(by rw [W.length_support]; have := (finNext i).isLt; omega) := by
  have := i.isLt; dsimp [finNext]; split_ifs with h1
  · have h0 : W.support[0]'(by rw [W.length_support]; omega) = u := by cases W <;> rfl
    simpa [h1, h0] using support_getElem_length W
  · rfl

private lemma closed_support_index_inj {u : V} (W : DynamicWalk G u u)
    (hnd : W.support.tail.Nodup) :
    Function.Injective
      (fun i : Fin W.length ↦ W.support[i.1]'(by rw [W.length_support]; omega)) := by
  have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
  let idx : Fin W.length → Fin W.support.tail.length := fun i ↦
    ⟨if i.1 = 0 then W.length - 1 else i.1 - 1,
      by rw [List.length_tail, W.length_support]; have := i.isLt; split_ifs <;> omega⟩
  have hidx_eq : ∀ i : Fin W.length, W.support.tail[(idx i).1] =
      W.support[i.1]'(by rw [W.length_support]; omega) := fun i ↦ by
    have := i.isLt; dsimp [idx]; split_ifs with h0
    · rw [List.getElem_tail]
      have hsub : W.length - 1 + 1 = W.length := by omega
      simp only [hsub, h0, support_getElem_length]; cases W <;> rfl
    · rw [List.getElem_tail]
      have hsub : i.1 - 1 + 1 = i.1 := by omega
      simp only [hsub]
  intro i j hij
  have hv := congrArg Fin.val (@hnd_inj (idx i) (idx j)
    (by dsimp only; rw [hidx_eq, hidx_eq]; exact hij))
  have := i.isLt; have := j.isLt
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
    simp [idx, hi0, hj0] at hv <;> exact Fin.ext (by omega)

private lemma mem_closed_support_iff_exists_fin {u : V} (W : DynamicWalk G u u)
    (hpos : 0 < W.length) (x : V) :
    x ∈ W.support ↔ ∃ i : Fin W.length,
      W.support[i.1]'(by rw [W.length_support]; omega) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem _⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; rw [W.length_support] at hk
  by_cases hkL : k = W.length
  · have h0 : W.support[0]'(by rw [W.length_support]; omega) = u := by cases W <;> rfl
    exact ⟨⟨0, hpos⟩, by simpa [hkL, h0] using (support_getElem_length W).symm⟩
  · exact ⟨⟨k, by omega⟩, rfl⟩

end WalkHelpers

/-! ### Section 1: Figure 1 Multigraph, Dynamic Walks, and Right-Lobe Obstruction -/

section Figure1

/-- The `3`-color loopless graph `K_{1,2}` on `Fin 3` (`0 = B`, `1 = R`, `2 = G`) with `B ~ R`
and `G ~ R`. -/
@[expose]
def fig1H : LoopedGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

@[simp]
theorem fig1H_adj_iff (x y : Fin 3) :
    fig1H.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := Iff.rfl

/-- Decidability of adjacency in `fig1H`. -/
local instance instDecidableAdjFig1H : DecidableRel fig1H.Adj := fun x y ↦
  inferInstanceAs
    (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))

/-- The color graph `fig1H` has no self-loops. -/
theorem fig1H_loopSet : fig1H.loopSet = ∅ := by
  ext x; simp only [LoopedGraph.mem_loopSet, Set.mem_empty_iff_false, iff_false]; revert x; decide

/-- Ordered endpoint pairs `(u, v)` on `Fin 7` (`0..6`) for the `16` edges (`0..15`) of `fig1G`. -/
@[expose]
def fig1Ends (e : Fin 16) : Fin 7 × Fin 7 :=
  match e.1 with
  | 0 | 1 => (0, 1) | 2 | 3 => (0, 3) | 4 | 5 => (1, 2) | 6 | 7 => (2, 3)
  | 8 | 9 => (3, 4) | 10 | 11 => (3, 6) | 12 | 13 => (4, 5) | _ => (5, 6)

/-- The `7`-vertex, `16`-edge loopless multigraph on `Fin 7` and `Fin 16` formed by two `4`-cycles
of `2`-parallel edge bundles sharing the cut-vertex `3`. -/
@[expose]
def fig1G : Graph (Fin 7) (Fin 16) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = (fig1Ends e).1 ∧ v = (fig1Ends e).2) ∨
    (u = (fig1Ends e).2 ∧ v = (fig1Ends e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(fig1Ends e).1, (fig1Ends e).2, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexSet_fig1G : V(fig1G) = Set.univ := rfl
@[simp] theorem edgeSet_fig1G : E(fig1G) = Set.univ := rfl

/-- Characterization of edge-endpoint incidence in `fig1G`. -/
theorem isLink_fig1G_iff (e : Fin 16) (u v : Fin 7) :
    fig1G.IsLink e u v ↔
      (u = (fig1Ends e).1 ∧ v = (fig1Ends e).2) ∨
        (u = (fig1Ends e).2 ∧ v = (fig1Ends e).1) := Iff.rfl

/-- Decidability of edge-endpoint incidence in `fig1G`. -/
local instance instDecidableIsLinkFig1G (e : Fin 16) (u v : Fin 7) :
    Decidable (fig1G.IsLink e u v) :=
  inferInstanceAs (Decidable ((u = (fig1Ends e).1 ∧ v = (fig1Ends e).2) ∨
    (u = (fig1Ends e).2 ∧ v = (fig1Ends e).1)))

private lemma fig1Ends_fst_ne_snd : ∀ e : Fin 16, (fig1Ends e).1 ≠ (fig1Ends e).2 := by decide

/-- The multigraph `fig1G` has no loops. -/
instance instLooplessFig1G : fig1G.Loopless where
  not_isLoopAt e u hu := by
    rw [← Graph.isLink_self_iff, isLink_fig1G_iff] at hu
    exact hu.elim (fun ⟨h₁, h₂⟩ ↦ fig1Ends_fst_ne_snd e (h₁.symm.trans h₂))
      fun ⟨h₁, h₂⟩ ↦ fig1Ends_fst_ne_snd e (h₂.symm.trans h₁)

/-- Underlying edge-color table on `Fin 16` into `Fin 3` (`0 = B`, `1 = R`, `2 = G`). -/
@[expose]
def fig1EdgeColor (e : Fin 16) : Fin 3 :=
  match e.1 with
  | 0 | 2 | 6 | 8 | 9 | 12 => 0 | 1 | 4 | 10 => 2 | _ => 1

/-- Edge coloring `E(fig1G) → Fin 3` assigning each edge of `fig1G` its color in `fig1H`. -/
@[expose]
def fig1Col (e : E(fig1G)) : Fin 3 := fig1EdgeColor e.1

/-- Unapplied definitional equation for `fig1Col`. -/
theorem fig1Col_def : fig1Col = fun e : E(fig1G) ↦ fig1EdgeColor e.1 := rfl

@[simp] theorem fig1Col_apply (e : E(fig1G)) : fig1Col e = fig1EdgeColor e.1 := rfl

/-- The `2`-change dynamic `H`-cycle `(3, [8], 4, [13, 12], 5, [15], 6, [10, 11], 3)` in `fig1G`. -/
def fig1P : DynamicWalk fig1G 3 3 :=
  .cons (w := 4) [8] (by decide) (by decide) <|
  .cons (w := 5) [13, 12] (by decide) (by decide) <|
  .cons (w := 6) [15] (by decide) (by decide) <|
  .cons (w := 3) [10, 11] (by decide) (by decide) .nil

/-- The `1`-change dynamic `H`-path `(0, [3], 3, [9], 4, [13, 12], 5, [14], 6)` in `fig1G`. -/
def fig1T : DynamicWalk fig1G 0 6 :=
  .cons (w := 3) [3] (by decide) (by decide) <|
  .cons (w := 4) [9] (by decide) (by decide) <|
  .cons (w := 5) [13, 12] (by decide) (by decide) <|
  .cons (w := 6) [14] (by decide) (by decide) .nil

/-- The `1`-change dynamic walk `(3, [8], 4, [13, 12], 5, [14], 6, [10], 3)` in `fig1G`, whose
final edge `10` (color `2`) and initial edge `8` (color `0`) are non-adjacent in `fig1H`. -/
def fig1C : DynamicWalk fig1G 3 3 :=
  .cons (w := 4) [8] (by decide) (by decide) <|
  .cons (w := 5) [13, 12] (by decide) (by decide) <|
  .cons (w := 6) [14] (by decide) (by decide) <|
  .cons (w := 3) [10] (by decide) (by decide) .nil

/-- Repaired `2`-change dynamic `H`-cycle `(3, [8], 4, [13, 12], 5, [14], 6, [10, 11], 3)` obtained
from `fig1C` by appending the parallel edge `11` (color `1`) on the closing step `(6, 3)`. -/
def fig1CRepaired : DynamicWalk fig1G 3 3 :=
  .cons (w := 4) [8] (by decide) (by decide) <|
  .cons (w := 5) [13, 12] (by decide) (by decide) <|
  .cons (w := 6) [14] (by decide) (by decide) <|
  .cons (w := 3) [10, 11] (by decide) (by decide) .nil

private lemma fig1_closed_wrap {W : DynamicWalk fig1G 3 3} (hpos : 0 < W.length)
    (hadj : fig1H.Adj (fig1Col ((stepEnds W)[W.length - 1]'(by rw [stepEnds_length]; omega)).2)
      (fig1Col ((stepEnds W)[0]'(by rw [stepEnds_length]; exact hpos)).1)) :
    ∀ a ∈ W.lastEdge?, ∀ b ∈ W.firstEdge?, fig1H.Adj (fig1Col a) (fig1Col b) := by
  intro a ha b hb
  rw [lastEdge?_eq_stepEnds_pred W hpos, Option.mem_def, Option.some.injEq] at ha
  rw [firstEdge?_eq_stepEnds_zero W hpos, Option.mem_def, Option.some.injEq] at hb
  exact ha ▸ hb ▸ hadj

/-- The sequence `fig1P` is a `2`-change dynamic `H`-cycle of length `4` in `fig1G`. -/
theorem fig1_P_isDynamicHCycle :
    fig1P.IsDynamicHCycle fig1H fig1Col ∧ fig1P.length = 4 ∧ fig1P.changes = 2 := by
  refine ⟨(DynamicWalk.isDynamicHCycle_def _ _ _).mpr
    ⟨(DynamicWalk.isClosedDynamicHWalk_def _ _ _).mpr
      ⟨fun h ↦ absurd (congrArg DynamicWalk.length h) (by decide), ?_,
        fig1_closed_wrap (by decide) (by decide)⟩, by decide, by decide⟩, rfl, rfl⟩
  simp only [fig1P, DynamicWalk.isDynamicHWalk_cons, DynamicWalk.isDynamicHWalk_nil,
    DynamicWalk.firstEdge?_cons_eq, DynamicWalk.firstEdge?_nil, Option.mem_def,
    Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true]; decide

/-- The sequence `fig1T` is both a dynamic `H`-path and a dynamic `H`-trail of length `4` with
`1` change. -/
theorem fig1_T_isDynamicHPath :
    fig1T.IsDynamicHPath fig1H fig1Col ∧ fig1T.IsDynamicHTrail fig1H fig1Col ∧
      fig1T.length = 4 ∧ fig1T.changes = 1 := by
  have hwalk : fig1T.IsDynamicHWalk fig1H fig1Col := by
    simp only [fig1T, DynamicWalk.isDynamicHWalk_cons, DynamicWalk.isDynamicHWalk_nil,
      DynamicWalk.firstEdge?_cons_eq, DynamicWalk.firstEdge?_nil, Option.mem_def,
      Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true]; decide
  exact ⟨(DynamicWalk.isDynamicHPath_def _ _ _).mpr ⟨by decide, by decide, hwalk⟩,
    (DynamicWalk.isDynamicHTrail_def _ _ _).mpr ⟨by decide, hwalk⟩, rfl, rfl⟩

/-- The `1`-change sequence `fig1C` is a dynamic `H`-walk of length `4` with `1` change, but is
neither a closed dynamic `H`-walk nor a dynamic `H`-cycle because its last edge `10` (color `2`)
and first edge `8` (color `0`) are not adjacent in `fig1H`. -/
theorem fig1_C_discrepancy :
    fig1C.IsDynamicHWalk fig1H fig1Col ∧ fig1C.length = 4 ∧ fig1C.changes = 1 ∧
      ¬ fig1C.IsClosedDynamicHWalk fig1H fig1Col ∧ ¬ fig1C.IsDynamicHCycle fig1H fig1Col := by
  have hwalk : fig1C.IsDynamicHWalk fig1H fig1Col := by
    simp only [fig1C, DynamicWalk.isDynamicHWalk_cons, DynamicWalk.isDynamicHWalk_nil,
      DynamicWalk.firstEdge?_cons_eq, DynamicWalk.firstEdge?_nil, Option.mem_def,
      Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true]; decide
  have hnot_closed : ¬ fig1C.IsClosedDynamicHWalk fig1H fig1Col := by
    rw [DynamicWalk.isClosedDynamicHWalk_def]; rintro ⟨-, -, hwrap⟩
    exact absurd (hwrap ⟨10, trivial⟩
      (by rw [lastEdge?_eq_stepEnds_pred fig1C (by decide)]; rfl) ⟨8, trivial⟩
      (by rw [firstEdge?_eq_stepEnds_zero fig1C (by decide)]; rfl)) (by decide)
  exact ⟨hwalk, rfl, rfl, hnot_closed,
    fun hcyc ↦ hnot_closed ((DynamicWalk.isDynamicHCycle_def _ _ _).mp hcyc).1⟩

/-- Appending edge `11` to the final step of `fig1C` yields a `2`-change dynamic `H`-cycle of
length `4`. -/
theorem fig1_C_repaired_isDynamicHCycle :
    fig1CRepaired.IsDynamicHCycle fig1H fig1Col ∧
      fig1CRepaired.length = 4 ∧ fig1CRepaired.changes = 2 := by
  refine ⟨(DynamicWalk.isDynamicHCycle_def _ _ _).mpr
    ⟨(DynamicWalk.isClosedDynamicHWalk_def _ _ _).mpr
      ⟨fun h ↦ absurd (congrArg DynamicWalk.length h) (by decide), ?_,
        fig1_closed_wrap (by decide) (by decide)⟩, by decide, by decide⟩, rfl, rfl⟩
  simp only [fig1CRepaired, DynamicWalk.isDynamicHWalk_cons, DynamicWalk.isDynamicHWalk_nil,
    DynamicWalk.firstEdge?_cons_eq, DynamicWalk.firstEdge?_nil, Option.mem_def,
    Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true]; decide

private lemma list_sum_ge_two_of_two_indices {l : List ℕ} {i j : ℕ}
    (hij : i < j) (hj : j < l.length) (hi1 : 1 ≤ l[i]'(by omega)) (hj1 : 1 ≤ l[j]'hj) :
    2 ≤ l.sum := by
  have hsplit : l = l.take j ++ (l[j]'hj :: l.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlt : i < (l.take j).length := by simp [Nat.min_eq_left (Nat.le_of_lt hj), hij]
  have hsum1 : l[i]'(by omega) ≤ (l.take j).sum :=
    List.le_sum_of_mem (List.getElem_take ▸ List.getElem_mem hlt)
  rw [hsplit, List.sum_append, List.sum_cons]; omega

private lemma fig1_adj_4 : ∀ (e : Fin 16) (y : Fin 7), fig1G.IsLink e 4 y → y = 3 ∨ y = 5 := by
  decide
private lemma fig1_adj_5 : ∀ (e : Fin 16) (y : Fin 7), fig1G.IsLink e 5 y → y = 4 ∨ y = 6 := by
  decide
private lemma fig1_adj_6 : ∀ (e : Fin 16) (y : Fin 7), fig1G.IsLink e 6 y → y = 3 ∨ y = 5 := by
  decide
private lemma fig1_col_34 : ∀ e : Fin 16,
    (fig1G.IsLink e 3 4 ∨ fig1G.IsLink e 4 3) → fig1EdgeColor e = 0 := by decide
private lemma fig1_col_56 : ∀ e : Fin 16,
    (fig1G.IsLink e 5 6 ∨ fig1G.IsLink e 6 5) → fig1EdgeColor e = 1 := by decide
private lemma fig1H_adj_zero_iff : ∀ c : Fin 3, fig1H.Adj 0 c ↔ c = 1 := by decide
private lemma fig1H_adj_one_ne : ∀ c : Fin 3, fig1H.Adj c 1 → c ≠ 1 := by decide

/-- Every dynamic `H`-cycle in `fig1G` of length greater than `2` that visits any of the right-lobe
vertices `4`, `5`, or `6` (`v_5`, `v_6`, `v_7`) has length `4` and makes at least `2` parallel-edge
changes. -/
theorem fig1_changes_ge_two_of_dynamicHCycle_right_lobe {u : Fin 7}
    (W : DynamicWalk fig1G u u) (hW : W.IsDynamicHCycle fig1H fig1Col) (hlen : 2 < W.length)
    (hmem : (4 : Fin 7) ∈ W.support ∨ (5 : Fin 7) ∈ W.support ∨ (6 : Fin 7) ∈ W.support) :
    W.length = 4 ∧ 2 ≤ W.changes := by
  rw [DynamicWalk.isDynamicHCycle_def] at hW; obtain ⟨hclosed, -, hnd⟩ := hW
  rw [DynamicWalk.isClosedDynamicHWalk_def] at hclosed; obtain ⟨-, hwalk, hwrap⟩ := hclosed
  let L := W.length; have hL : 3 ≤ L := by omega
  let v : Fin L → Fin 7 := fun i ↦ W.support[i.1]'(by rw [W.length_support]; omega)
  have hv_inj : Function.Injective v := closed_support_index_inj W hnd
  have hprv_ne_nxt : ∀ i : Fin L, finPrev i ≠ finNext i := fun i h ↦ by
    have := i.isLt; have hv := congrArg Fin.val h
    dsimp [finPrev, finNext] at hv; split_ifs at hv <;> omega
  have hpp_ne : ∀ i : Fin L, finPrev (finPrev i) ≠ i := fun i h ↦ by
    have := i.isLt; have hv := congrArg Fin.val h; dsimp [finPrev] at hv; split_ifs at hv <;> omega
  have hnn_ne : ∀ i : Fin L, finNext (finNext i) ≠ i := fun i h ↦ by
    have := i.isLt; have hv := congrArg Fin.val h; dsimp [finNext] at hv; split_ifs at hv <;> omega
  let ef : Fin L → E(fig1G) :=
    fun i ↦ ((stepEnds W)[i.1]'(by rw [stepEnds_length]; exact i.isLt)).1
  let el : Fin L → E(fig1G) :=
    fun i ↦ ((stepEnds W)[i.1]'(by rw [stepEnds_length]; exact i.isLt)).2
  have hstep : ∀ i : Fin L, fig1G.IsLink (ef i).1 (v i) (v (finNext i)) ∧
      fig1G.IsLink (el i).1 (v i) (v (finNext i)) ∧
      (fig1EdgeColor (ef i).1 ≠ fig1EdgeColor (el i).1 →
        1 ≤ (stepChanges W)[i.1]'(by rw [stepChanges_length]; exact i.isLt)) := fun i ↦ by
    obtain ⟨hf, hl, hch⟩ := stepEnds_isLink_and_change W i.1 i.isLt
    exact ⟨by dsimp [v]; exact closed_support_next W i ▸ hf,
      by dsimp [v]; exact closed_support_next W i ▸ hl,
      fun hcol ↦ hch fun heq ↦ hcol (congrArg _ (congrArg Subtype.val heq))⟩
  have hadj_cyc : ∀ i : Fin L,
      fig1H.Adj (fig1EdgeColor (el i).1) (fig1EdgeColor (ef (finNext i)).1) := fun i ↦ by
    have hi := i.isLt
    by_cases h1 : i.1 + 1 = L
    · have hlast : el i ∈ W.lastEdge? := by
        rw [lastEdge?_eq_stepEnds_pred W (by omega), Option.mem_def, Option.some.injEq]
        have heq : W.length - 1 = i.1 := by omega
        simp only [el, heq]
      have hfirst : ef (finNext i) ∈ W.firstEdge? := by
        rw [firstEdge?_eq_stepEnds_zero W (by omega), Option.mem_def, Option.some.injEq]
        simp only [ef, finNext, h1, ↓reduceIte]
      exact hwrap (el i) hlast (ef (finNext i)) hfirst
    · have hnxt : ef (finNext i) =
          ((stepEnds W)[i.1 + 1]'(by rw [stepEnds_length]; omega)).1 := by
        simp only [ef, finNext, h1, ↓reduceIte]
      exact hnxt ▸ step_adj_of_isDynamicHWalk W hwalk i.1 (by omega)
  have pick5 : ∀ j : Fin L, (v j = 4 ∨ v j = 6) → ∃ i : Fin L, v i = 5 := fun j hj46 ↦ by
    have hne_nb : v (finPrev j) ≠ v (finNext j) := fun h ↦ hprv_ne_nxt j (hv_inj h)
    have hlk1 := (hstep (finPrev j)).1.symm; rw [finNext_finPrev] at hlk1; have hlk2 := (hstep j).1
    have hnb : (v (finPrev j) = 3 ∨ v (finPrev j) = 5) ∧
        (v (finNext j) = 3 ∨ v (finNext j) = 5) := by
      rcases hj46 with hj | hj <;> rw [hj] at hlk1 hlk2
      exacts [⟨fig1_adj_4 _ _ hlk1, fig1_adj_4 _ _ hlk2⟩,
        ⟨fig1_adj_6 _ _ hlk1, fig1_adj_6 _ _ hlk2⟩]
    rcases hnb with ⟨h1 | h1, h2 | h2⟩
    exacts [absurd (h1.trans h2.symm) hne_nb, ⟨finNext j, h2⟩, ⟨finPrev j, h1⟩, ⟨finPrev j, h1⟩]
  obtain ⟨i, hi5⟩ : ∃ i : Fin L, v i = 5 := by
    rcases hmem with h4 | h5 | h6
    · obtain ⟨j, hj⟩ := (mem_closed_support_iff_exists_fin W (by omega) 4).mp h4
      exact pick5 j (.inl hj)
    · exact (mem_closed_support_iff_exists_fin W (by omega) 5).mp h5
    · obtain ⟨j, hj⟩ := (mem_closed_support_iff_exists_fin W (by omega) 6).mp h6
      exact pick5 j (.inr hj)
  have hnb5_1 : v (finPrev i) = 4 ∨ v (finPrev i) = 6 := by
    have hlk := (hstep (finPrev i)).1.symm; rw [finNext_finPrev, hi5] at hlk
    exact fig1_adj_5 _ _ hlk
  have hnb5_2 : v (finNext i) = 4 ∨ v (finNext i) = 6 := by
    have hlk := (hstep i).1; rw [hi5] at hlk; exact fig1_adj_5 _ _ hlk
  have two_blocks : ∀ a b : Fin L, a ≠ b → fig1EdgeColor (ef a).1 ≠ fig1EdgeColor (el a).1 →
      fig1EdgeColor (ef b).1 ≠ fig1EdgeColor (el b).1 → 2 ≤ W.changes := fun a b hab ha hb ↦ by
    rw [← stepChanges_sum W]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact list_sum_ge_two_of_two_indices hlt (by rw [stepChanges_length]; exact b.isLt)
        ((hstep a).2.2 ha) ((hstep b).2.2 hb)
    · exact list_sum_ge_two_of_two_indices hgt (by rw [stepChanges_length]; exact a.isLt)
        ((hstep b).2.2 hb) ((hstep a).2.2 ha)
  have len4_of_eq : finPrev (finPrev i) = finNext (finNext i) → L = 4 := fun h ↦ by
    have := i.isLt; have hv := congrArg Fin.val h
    dsimp [finPrev, finNext] at hv; split_ifs at hv <;> omega
  have fwd_ch : ∀ s : Fin L, fig1EdgeColor (el (finPrev s)).1 = 0 →
      fig1EdgeColor (ef (finNext s)).1 = 1 → fig1EdgeColor (ef s).1 ≠ fig1EdgeColor (el s).1 :=
    fun s h0 h1 ↦ by
      have hef1 : fig1EdgeColor (ef s).1 = 1 := (fig1H_adj_zero_iff _).mp
        (by have h := hadj_cyc (finPrev s); rwa [finNext_finPrev, h0] at h)
      have hel1 : fig1EdgeColor (el s).1 ≠ 1 := fig1H_adj_one_ne _
        (by have h := hadj_cyc s; rwa [h1] at h)
      exact hef1 ▸ hel1.symm
  have bwd_ch : ∀ s : Fin L, fig1EdgeColor (el (finPrev s)).1 = 1 →
      fig1EdgeColor (ef (finNext s)).1 = 0 → fig1EdgeColor (ef s).1 ≠ fig1EdgeColor (el s).1 :=
    fun s h1 h0 ↦ by
      have hef1 : fig1EdgeColor (ef s).1 ≠ 1 := fig1H_adj_one_ne _ (fig1H.adj_symm
        (by have h := hadj_cyc (finPrev s); rwa [finNext_finPrev, h1] at h))
      have hel1 : fig1EdgeColor (el s).1 = 1 := (fig1H_adj_zero_iff _).mp (fig1H.adj_symm
        (by have h := hadj_cyc s; rwa [h0] at h))
      exact hel1 ▸ hef1
  rcases hnb5_1 with hp4 | hp6 <;> rcases hnb5_2 with hn4 | hn6
  · exact absurd (hv_inj (hp4.trans hn4.symm)) (hprv_ne_nxt i)
  · have hpp3 : v (finPrev (finPrev i)) = 3 := by
      have hlk := (hstep (finPrev (finPrev i))).1.symm; rw [finNext_finPrev, hp4] at hlk
      exact (fig1_adj_4 _ _ hlk).resolve_right fun h5 ↦ hpp_ne i (hv_inj (h5.trans hi5.symm))
    have hnn3 : v (finNext (finNext i)) = 3 := by
      have hlk := (hstep (finNext i)).1; rw [hn6] at hlk
      exact (fig1_adj_6 _ _ hlk).resolve_right fun h5 ↦ hnn_ne i (hv_inj (h5.trans hi5.symm))
    have heq : finPrev (finPrev i) = finNext (finNext i) := hv_inj (hpp3.trans hnn3.symm)
    refine ⟨len4_of_eq heq, two_blocks (finPrev i) (finNext i) (hprv_ne_nxt i)
      (fwd_ch _ (fig1_col_34 _ (.inl (by
        have h := (hstep (finPrev (finPrev i))).2.1; rwa [finNext_finPrev, hpp3, hp4] at h)))
        (by rw [finNext_finPrev]; exact fig1_col_56 _ (.inl (by
          have h := (hstep i).1; rwa [hi5, hn6] at h))))
      (bwd_ch _ (by rw [finPrev_finNext]; exact fig1_col_56 _ (.inl (by
        have h := (hstep i).2.1; rwa [hi5, hn6] at h)))
        (by rw [← heq]; exact fig1_col_34 _ (.inl (by
          have h := (hstep (finPrev (finPrev i))).1; rwa [finNext_finPrev, hpp3, hp4] at h))))⟩
  · have hpp3 : v (finPrev (finPrev i)) = 3 := by
      have hlk := (hstep (finPrev (finPrev i))).1.symm; rw [finNext_finPrev, hp6] at hlk
      exact (fig1_adj_6 _ _ hlk).resolve_right fun h5 ↦ hpp_ne i (hv_inj (h5.trans hi5.symm))
    have hnn3 : v (finNext (finNext i)) = 3 := by
      have hlk := (hstep (finNext i)).1; rw [hn4] at hlk
      exact (fig1_adj_4 _ _ hlk).resolve_right fun h5 ↦ hnn_ne i (hv_inj (h5.trans hi5.symm))
    have heq : finPrev (finPrev i) = finNext (finNext i) := hv_inj (hpp3.trans hnn3.symm)
    refine ⟨len4_of_eq heq, two_blocks (finPrev (finPrev i)) i (hpp_ne i)
      (fwd_ch _ (by rw [heq, finPrev_finNext]; exact fig1_col_34 _ (.inr (by
        have h := (hstep (finNext i)).2.1; rwa [hn4, hnn3] at h)))
        (by rw [finNext_finPrev]; exact fig1_col_56 _ (.inr (by
          have h := (hstep (finPrev i)).1; rwa [finNext_finPrev, hp6, hi5] at h))))
      (bwd_ch _ (fig1_col_56 _ (.inr (by
        have h := (hstep (finPrev i)).2.1; rwa [finNext_finPrev, hp6, hi5] at h)))
        (fig1_col_34 _ (.inr (by have h := (hstep (finNext i)).1; rwa [hn4, hnn3] at h))))⟩
  · exact absurd (hv_inj (hp6.trans hn6.symm)) (hprv_ne_nxt i)

/-- No dynamic `H`-cycle in `fig1G` of length greater than `2` with at most `1` change visits any
of the right-lobe vertices `4`, `5`, or `6` (`v_5`, `v_6`, `v_7`). -/
theorem fig1_no_le_one_change_dynamicHCycle_right_lobe {u : Fin 7}
    (W : DynamicWalk fig1G u u) (hW : W.IsDynamicHCycle fig1H fig1Col)
    (hlen : 2 < W.length) (hch : W.changes ≤ 1) :
    (4 : Fin 7) ∉ W.support ∧ (5 : Fin 7) ∉ W.support ∧ (6 : Fin 7) ∉ W.support :=
  ⟨fun h4 ↦ by
     have := (fig1_changes_ge_two_of_dynamicHCycle_right_lobe W hW hlen (.inl h4)).2; omega,
   fun h5 ↦ by
     have := (fig1_changes_ge_two_of_dynamicHCycle_right_lobe W hW hlen (.inr (.inl h5))).2; omega,
   fun h6 ↦ by
     have := (fig1_changes_ge_two_of_dynamicHCycle_right_lobe W hW hlen (.inr (.inr h6))).2; omega⟩

/-- No `0`-change `H`-cycle in `fig1G` of length greater than `2` visits any of the right-lobe
vertices `4`, `5`, or `6` (`v_5`, `v_6`, `v_7`). -/
theorem fig1_no_long_hCycle_through_right_lobe {u : Fin 7}
    (Cy : fig1G.Walk u u) (hCy : isHCycle Cy fig1H fig1Col) (hlen : 2 < Cy.length) :
    (4 : Fin 7) ∉ Cy.support ∧ (5 : Fin 7) ∉ Cy.support ∧ (6 : Fin 7) ∉ Cy.support := by
  obtain ⟨hdyn, hch0⟩ := isHCycle_to_dynamic hCy
  simpa using fig1_no_le_one_change_dynamicHCycle_right_lobe
    (DynamicWalk.ofWalk Cy) hdyn (by simpa using hlen) (by omega)

private lemma fig1_link_01_iff : ∀ e : Fin 16, fig1G.IsLink e 0 1 ↔ e = 0 ∨ e = 1 := by decide

/-- In `fig1G`, the edge bundle `E_{0,3}` (`E_{v_1 v_4}`) is a dynamic edge set, whereas
`E_{0,1}` (`E_{v_1 v_2}`) is not a dynamic edge set since both parallel edges `0` and `1` have
identical `fig1H`-neighborhood `{1}` (`{R}`). -/
theorem fig1_dynamicEdgeSets :
    IsDynamicEdgeSet fig1G fig1H fig1Col 0 3 ∧ ¬ IsDynamicEdgeSet fig1G fig1H fig1Col 0 1 ∧
      loopedNeighborSet fig1H (fig1Col ⟨0, trivial⟩) = {1} ∧
      loopedNeighborSet fig1H (fig1Col ⟨1, trivial⟩) = {1} := by
  have hN0 : loopedNeighborSet fig1H (fig1Col ⟨0, trivial⟩) = {1} := by
    ext x; simp only [mem_loopedNeighborSet, Set.mem_singleton_iff]; revert x; decide
  have hN1 : loopedNeighborSet fig1H (fig1Col ⟨1, trivial⟩) = {1} := by
    ext x; simp only [mem_loopedNeighborSet, Set.mem_singleton_iff]; revert x; decide
  refine ⟨(isDynamicEdgeSet_def _ _ _ _ _).mpr ⟨⟨2, trivial⟩, ⟨3, trivial⟩,
    by decide, by decide, ?_, ?_, ?_⟩, ?_, hN0, hN1⟩
  · intro heq
    have hmem : (1 : Fin 3) ∈ loopedNeighborSet fig1H (fig1Col ⟨2, trivial⟩) := by
      rw [mem_loopedNeighborSet]; decide
    rw [heq, mem_loopedNeighborSet] at hmem; exact absurd hmem (by decide)
  · intro hsub
    have hmem := hsub (by rw [mem_loopedNeighborSet]; decide : (1 : Fin 3) ∈ _)
    rw [mem_loopedNeighborSet] at hmem; exact absurd hmem (by decide)
  · intro hsub
    have hmem := hsub (by rw [mem_loopedNeighborSet]; decide : (0 : Fin 3) ∈ _)
    rw [mem_loopedNeighborSet] at hmem; exact absurd hmem (by decide)
  · rw [isDynamicEdgeSet_def]; rintro ⟨e, f, he, hf, hne, -⟩
    have hNe : ∀ g : E(fig1G), fig1G.IsLink g.1 0 1 → loopedNeighborSet fig1H (fig1Col g) = {1} :=
      fun g hg ↦ ((fig1_link_01_iff g.1).mp hg).elim
        (fun h0 ↦ (Subtype.ext h0 : g = ⟨0, trivial⟩) ▸ hN0)
        (fun h1 ↦ (Subtype.ext h1 : g = ⟨1, trivial⟩) ▸ hN1)
    exact hne ((hNe e he).trans (hNe f hf).symm)

end Figure1

/-! ### Section 2: Cut-Vertex Bowtie Multigraphs and Degree-Threshold Sharpness -/

section CutVertexBowtie

/-- Edge index type for the union of two complete `r`-parallel multigraphs `K_m^r` on
`Fin (2 * m - 1)` sharing the cut-vertex `m - 1`. -/
abbrev TwoCliqueCutEdge (m r : ℕ) : Type :=
  {p : Fin (2 * m - 1) × Fin (2 * m - 1) //
    p.1 < p.2 ∧ (p.2.1 ≤ m - 1 ∨ m - 1 ≤ p.1.1)} × Fin r

/-- Parameterized loopless multigraph on `Fin (2 * m - 1)` consisting of two `r`-parallel complete
multigraphs `K_m^r` on `{0, ..., m - 1}` and `{m - 1, ..., 2 * m - 2}` sharing `m - 1`. -/
@[expose]
def twoCliqueCutGraph (m r : ℕ) : Graph (Fin (2 * m - 1)) (TwoCliqueCutEdge m r) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = e.1.1.1 ∧ v = e.1.1.2) ∨ (u = e.1.1.2 ∧ v = e.1.1.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1.1.1, e.1.1.2, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexSet_twoCliqueCutGraph (m r : ℕ) : V(twoCliqueCutGraph m r) = Set.univ := rfl
@[simp] theorem edgeSet_twoCliqueCutGraph (m r : ℕ) : E(twoCliqueCutGraph m r) = Set.univ := rfl

/-- Characterization of edge-endpoint incidence in `twoCliqueCutGraph m r`. -/
theorem isLink_twoCliqueCutGraph_iff (m r : ℕ)
    (e : TwoCliqueCutEdge m r) (u v : Fin (2 * m - 1)) :
    (twoCliqueCutGraph m r).IsLink e u v ↔
      (u = e.1.1.1 ∧ v = e.1.1.2) ∨ (u = e.1.1.2 ∧ v = e.1.1.1) := Iff.rfl

/-- `twoCliqueCutGraph m r` has no loops. -/
instance instLooplessTwoCliqueCutGraph (m r : ℕ) : (twoCliqueCutGraph m r).Loopless where
  not_isLoopAt e u hu := by
    rw [← Graph.isLink_self_iff, isLink_twoCliqueCutGraph_iff] at hu
    exact hu.elim (fun ⟨h₁, h₂⟩ ↦ absurd (h₁.symm.trans h₂) (ne_of_lt e.1.2.1))
      fun ⟨h₁, h₂⟩ ↦ absurd (h₁.symm.trans h₂) (ne_of_gt e.1.2.1)

/-- `twoCliqueCutGraph m r` is nonempty whenever `1 ≤ m`. -/
theorem vertexSet_twoCliqueCutGraph_nonempty {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    V(twoCliqueCutGraph m r).Nonempty := ⟨⟨0, by omega⟩, Set.mem_univ _⟩

/-- The vertex set of `twoCliqueCutGraph m r` has cardinality `2 * m - 1`. -/
theorem ncard_vertexSet_twoCliqueCutGraph (m r : ℕ) :
    V(twoCliqueCutGraph m r).ncard = 2 * m - 1 := by simp [Set.ncard_univ]

/-- Edge coloring of `twoCliqueCutGraph m r` into `Fin k` (`r ≤ k`) via parallel lane index. -/
@[expose]
def twoCliqueCutCol {m r k : ℕ} (hrk : r ≤ k) (e : E(twoCliqueCutGraph m r)) : Fin k :=
  Fin.castLE hrk e.1.2

/-- Unapplied definitional equation for `twoCliqueCutCol`. -/
theorem twoCliqueCutCol_def {m r k : ℕ} (hrk : r ≤ k) :
    twoCliqueCutCol (m := m) hrk = fun e : E(twoCliqueCutGraph m r) ↦ Fin.castLE hrk e.1.2 := rfl

@[simp]
theorem twoCliqueCutCol_apply {m r k : ℕ} (hrk : r ≤ k) (e : E(twoCliqueCutGraph m r)) :
    twoCliqueCutCol hrk e = Fin.castLE hrk e.1.2 := rfl

private def sameLobe (m : ℕ) (u v : Fin (2 * m - 1)) : Prop :=
  (u.1 ≤ m - 1 ∧ v.1 ≤ m - 1) ∨ (m - 1 ≤ u.1 ∧ m - 1 ≤ v.1)

private lemma sameLobe_of_isLink {m r : ℕ} {e : TwoCliqueCutEdge m r}
    {u v : Fin (2 * m - 1)} (h : (twoCliqueCutGraph m r).IsLink e u v) :
    u ≠ v ∧ sameLobe m u v := by
  have hlt := e.1.2.1; have hlobe := e.1.2.2; rw [isLink_twoCliqueCutGraph_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ne_of_lt hlt, hlobe.imp (fun hle ↦ ⟨by omega, hle⟩) (fun hge ↦ ⟨hge, by omega⟩)⟩
  · exact ⟨ne_of_gt hlt, hlobe.imp (fun hle ↦ ⟨hle, by omega⟩) (fun hge ↦ ⟨by omega, hge⟩)⟩

private def mkTwoCliqueCutEdge {m r : ℕ} {u v : Fin (2 * m - 1)}
    (huv : u ≠ v) (hsame : sameLobe m u v) (b : Fin r) : TwoCliqueCutEdge m r :=
  if h : u < v then (⟨(u, v), h, hsame.imp And.right And.left⟩, b)
  else (⟨(v, u), lt_of_le_of_ne (not_lt.mp h) huv.symm, hsame.imp And.left And.right⟩, b)

private lemma isLink_mkTwoCliqueCutEdge {m r : ℕ} {u v : Fin (2 * m - 1)}
    (huv : u ≠ v) (hsame : sameLobe m u v) (b : Fin r) :
    (twoCliqueCutGraph m r).IsLink (mkTwoCliqueCutEdge huv hsame b) u v := by
  by_cases h : u < v <;> simp [mkTwoCliqueCutEdge, h, isLink_twoCliqueCutGraph_iff]

private lemma snd_mkTwoCliqueCutEdge {m r : ℕ} {u v : Fin (2 * m - 1)}
    (huv : u ≠ v) (hsame : sameLobe m u v) (b : Fin r) :
    (mkTwoCliqueCutEdge huv hsame b).2 = b := by by_cases h : u < v <;> simp [mkTwoCliqueCutEdge, h]

private lemma completeLooped_isCompleteMultipartite (k : ℕ) :
    ((⊤ : SimpleGraph (Fin k)).toLoopedGraph).toSimpleGraph.IsCompleteMultipartite := by
  rw [SimpleGraph.toSimpleGraph_toLoopedGraph]
  exact ⟨fun a b c hab hbc hac ↦ by
    simp only [SimpleGraph.top_adj, ne_eq, not_not] at hab hbc hac; exact hac (hab.trans hbc)⟩

/-- At every vertex `u` of `twoCliqueCutGraph m r` (`2 ≤ m`, `r ≤ k`), `auxGraph` under
`(⊤ : SimpleGraph (Fin k)).toLoopedGraph` and `twoCliqueCutCol hrk` is complete `r`-partite. -/
theorem twoCliqueCutGraph_auxGraph_isCompleteKPartite {m r k : ℕ} (hm : 2 ≤ m) (hrk : r ≤ k)
    (u : Fin (2 * m - 1)) :
    IsCompleteKPartite (auxGraph (twoCliqueCutGraph m r) (⊤ : SimpleGraph (Fin k)).toLoopedGraph
      (twoCliqueCutCol hrk) u) r := by
  obtain ⟨v, huv, hsame⟩ : ∃ v : Fin (2 * m - 1), u ≠ v ∧ sameLobe m u v := by
    by_cases hu0 : u.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, fun h ↦ ?_, .inl ⟨by omega, le_rfl⟩⟩
      have hv : u.1 = m - 1 := by simpa using congrArg Fin.val h
      omega
    · by_cases hule : u.1 ≤ m - 1
      · exact ⟨⟨0, by omega⟩, fun h ↦ hu0 (by simpa using congrArg Fin.val h), .inl ⟨hule, by simp⟩⟩
      · refine ⟨⟨m - 1, by omega⟩, fun h ↦ ?_, .inr ⟨by omega, le_rfl⟩⟩
        have hv : u.1 = m - 1 := by simpa using congrArg Fin.val h
        omega
  rw [isCompleteKPartite_def]
  refine ⟨fun a ↦ a.1.1.2, fun b ↦ ⟨⟨⟨mkTwoCliqueCutEdge huv hsame b, trivial⟩,
      ⟨v, isLink_mkTwoCliqueCutEdge huv hsame b⟩⟩,
      snd_mkTwoCliqueCutEdge huv hsame b⟩, fun a c ↦ ?_⟩
  rw [auxGraph_adj, SimpleGraph.toLoopedGraph_adj, SimpleGraph.top_adj]
  simp only [twoCliqueCutCol_apply, ne_eq, Fin.castLE_inj]
  exact ⟨fun h ↦ h.2, fun hne ↦ ⟨fun h ↦ hne (congrArg (fun x ↦ x.1.1.2) h), hne⟩⟩

/-- In `twoCliqueCutGraph m r` (`2 ≤ r ≤ k`), two vertices `u, v` form a dynamic edge set iff they
are distinct and belong to a common `K_m^r` lobe (`≤ m - 1` or `≥ m - 1`). -/
theorem twoCliqueCutGraph_isDynamicEdgeSet_iff {m r k : ℕ} (hr : 2 ≤ r)
    (hrk : r ≤ k) (u v : Fin (2 * m - 1)) :
    IsDynamicEdgeSet (twoCliqueCutGraph m r) (⊤ : SimpleGraph (Fin k)).toLoopedGraph
      (twoCliqueCutCol hrk) u v ↔
      u ≠ v ∧ ((u.1 ≤ m - 1 ∧ v.1 ≤ m - 1) ∨ (m - 1 ≤ u.1 ∧ m - 1 ≤ v.1)) := by
  rw [isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite _
    (SimpleGraph.loopSet_toLoopedGraph ⊤) (completeLooped_isCompleteMultipartite k)
    (twoCliqueCutCol hrk) u v, isAdjDynamicEdgeSet_def]
  refine ⟨fun ⟨e, _, _, he, _⟩ ↦ sameLobe_of_isLink he, fun ⟨huv, hsame⟩ ↦ ?_⟩
  have hsame' : sameLobe m u v := hsame
  let b₀ : Fin r := ⟨0, by omega⟩; let b₁ : Fin r := ⟨1, by omega⟩
  let e₀ : E(twoCliqueCutGraph m r) := ⟨mkTwoCliqueCutEdge huv hsame' b₀, trivial⟩
  let e₁ : E(twoCliqueCutGraph m r) := ⟨mkTwoCliqueCutEdge huv hsame' b₁, trivial⟩
  have hsnd_ne : e₀.1.2 ≠ e₁.1.2 := by
    dsimp only [e₀, e₁]; rw [snd_mkTwoCliqueCutEdge, snd_mkTwoCliqueCutEdge]; intro h
    have hv : (0 : ℕ) = 1 := by simpa [b₀, b₁] using congrArg Fin.val h
    omega
  refine ⟨e₀, e₁, fun h ↦ hsnd_ne (congrArg (fun x : E(twoCliqueCutGraph m r) ↦ x.1.2) h),
    isLink_mkTwoCliqueCutEdge huv hsame' b₀, isLink_mkTwoCliqueCutEdge huv hsame' b₁, ?_⟩
  rw [SimpleGraph.toLoopedGraph_adj, SimpleGraph.top_adj, twoCliqueCutCol_apply,
    twoCliqueCutCol_apply, ne_eq, Fin.castLE_inj]; exact hsnd_ne

private lemma ncard_left_lobe {m : ℕ} (hm : 1 ≤ m) :
    {v : Fin (2 * m - 1) | v.1 ≤ m - 1}.ncard = m := by
  simpa [Set.ncard_univ] using Set.ncard_congr
    (s := {v : Fin (2 * m - 1) | v.1 ≤ m - 1}) (t := (Set.univ : Set (Fin m)))
    (fun v hv ↦ ⟨v.1, by simp only [Set.mem_ofPred_eq] at hv; omega⟩) (fun _ _ ↦ Set.mem_univ _)
    (fun a b _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun y _ ↦ ⟨⟨y.1, by have := y.isLt; omega⟩, by have := y.isLt; simp; omega, Fin.ext rfl⟩)

private lemma ncard_right_lobe {m : ℕ} (hm : 1 ≤ m) :
    {v : Fin (2 * m - 1) | m - 1 ≤ v.1}.ncard = m := by
  simpa [Set.ncard_univ] using Set.ncard_congr
    (s := {v : Fin (2 * m - 1) | m - 1 ≤ v.1}) (t := (Set.univ : Set (Fin m)))
    (fun v hv ↦ ⟨v.1 - (m - 1), by have := v.isLt; simp only [Set.mem_ofPred_eq] at hv; omega⟩)
    (fun _ _ ↦ Set.mem_univ _)
    (fun a b ha hb h ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb
      have hv : a.1 - (m - 1) = b.1 - (m - 1) := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun y _ ↦ ⟨⟨(m - 1) + y.1, by have := y.isLt; omega⟩,
      by simp; omega, Fin.ext (by dsimp; omega)⟩)

/-- Every non-cut vertex `u` (`u.1 ≠ m - 1`) in `twoCliqueCutGraph m r` (`2 ≤ m`, `2 ≤ r ≤ k`) has
dynamic degree `m - 1`. -/
theorem twoCliqueCutGraph_dynamicDegree_of_ne_cut {m r k : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hrk : r ≤ k) {u : Fin (2 * m - 1)} (hu : u.1 ≠ m - 1) :
    dynamicDegree (twoCliqueCutGraph m r) (⊤ : SimpleGraph (Fin k)).toLoopedGraph
      (twoCliqueCutCol hrk) u = m - 1 := by
  rw [dynamicDegree_def]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hset : dynamicNeighbors (twoCliqueCutGraph m r)
        (⊤ : SimpleGraph (Fin k)).toLoopedGraph (twoCliqueCutCol hrk) u =
        {v : Fin (2 * m - 1) | v.1 ≤ m - 1} \ {u} := by
      ext v; rw [mem_dynamicNeighbors, twoCliqueCutGraph_isDynamicEdgeSet_iff hr hrk,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨huv, h⟩ ↦ ⟨h.elim And.right fun ⟨hu', _⟩ ↦ by omega, Ne.symm huv⟩,
        fun ⟨hv, hvu⟩ ↦ ⟨Ne.symm hvu, .inl ⟨by omega, hv⟩⟩⟩
    rw [hset, Set.ncard_sdiff_singleton_of_mem (by simp; omega), ncard_left_lobe (by omega)]
  · have hset : dynamicNeighbors (twoCliqueCutGraph m r)
        (⊤ : SimpleGraph (Fin k)).toLoopedGraph (twoCliqueCutCol hrk) u =
        {v : Fin (2 * m - 1) | m - 1 ≤ v.1} \ {u} := by
      ext v; rw [mem_dynamicNeighbors, twoCliqueCutGraph_isDynamicEdgeSet_iff hr hrk,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨huv, h⟩ ↦ ⟨h.elim (fun ⟨hu', _⟩ ↦ by omega) And.right, Ne.symm huv⟩,
        fun ⟨hv, hvu⟩ ↦ ⟨Ne.symm hvu, .inr ⟨by omega, hv⟩⟩⟩
    rw [hset, Set.ncard_sdiff_singleton_of_mem (by simp; omega), ncard_right_lobe (by omega)]

/-- The cut-vertex `u` (`u.1 = m - 1`) in `twoCliqueCutGraph m r` (`2 ≤ r ≤ k`) has dynamic
degree `2 * m - 2`. -/
theorem twoCliqueCutGraph_dynamicDegree_cut {m r k : ℕ} (hr : 2 ≤ r)
    (hrk : r ≤ k) {u : Fin (2 * m - 1)} (hu : u.1 = m - 1) :
    dynamicDegree (twoCliqueCutGraph m r) (⊤ : SimpleGraph (Fin k)).toLoopedGraph
      (twoCliqueCutCol hrk) u = 2 * m - 2 := by
  rw [dynamicDegree_def]
  have hset : dynamicNeighbors (twoCliqueCutGraph m r)
      (⊤ : SimpleGraph (Fin k)).toLoopedGraph (twoCliqueCutCol hrk) u = Set.univ \ {u} := by
    ext v; rw [mem_dynamicNeighbors, twoCliqueCutGraph_isDynamicEdgeSet_iff hr hrk,
      Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨huv, _⟩ ↦ ⟨Set.mem_univ v, Ne.symm huv⟩, fun ⟨_, hvu⟩ ↦ ⟨Ne.symm hvu, ?_⟩⟩
    exact if hv : v.1 ≤ m - 1 then .inl ⟨by omega, hv⟩ else .inr ⟨by omega, by omega⟩
  rw [hset, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ u), Set.ncard_univ]; simp; omega

/-- Every vertex in `twoCliqueCutGraph m r` (`2 ≤ m`, `2 ≤ r ≤ k`) has dynamic degree at least
`m - 1`. -/
theorem twoCliqueCutGraph_min_dynamicDegree {m r k : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hrk : r ≤ k) (u : Fin (2 * m - 1)) :
    m - 1 ≤ dynamicDegree (twoCliqueCutGraph m r) (⊤ : SimpleGraph (Fin k)).toLoopedGraph
      (twoCliqueCutCol hrk) u := by
  by_cases hu : u.1 = m - 1
  · rw [twoCliqueCutGraph_dynamicDegree_cut hr hrk hu]; omega
  · rw [twoCliqueCutGraph_dynamicDegree_of_ne_cut hm hr hrk hu]

private lemma exists_finNext_exit {L : ℕ} {P : Fin L → Prop} {x₀ y₀ : Fin L}
    (hx : P x₀) (hy : ¬ P y₀) : ∃ a : Fin L, P a ∧ ¬ P (finNext a) := by
  by_contra hall; push Not at hall
  have hpos : 0 < L := Nat.zero_lt_of_lt x₀.isLt
  have hup : ∀ {x : Fin L}, P x → ∀ j : ℕ, x.1 ≤ j → (hj : j < L) → P ⟨j, hj⟩ := by
    intro x hpx j hxj hj
    induction j with
    | zero => exact (Fin.ext (by dsimp; omega) : x = ⟨0, hj⟩) ▸ hpx
    | succ j ih =>
      by_cases hxj' : x.1 ≤ j
      · have hp := hall ⟨j, by omega⟩ (ih hxj' (by omega))
        simpa [finNext, show j + 1 ≠ L by omega] using hp
      · exact (Fin.ext (by dsimp; omega) : x = ⟨j + 1, hj⟩) ▸ hpx
  have hp0 : P ⟨0, hpos⟩ := by
    have hp := hall ⟨L - 1, by omega⟩ (hup hx (L - 1) (by have := x₀.isLt; omega) (by omega))
    simpa [finNext, show L - 1 + 1 = L by omega] using hp
  exact hy (hup hp0 y₀.1 (Nat.zero_le _) y₀.isLt)

/-- Every dynamic `H`-cycle in `twoCliqueCutGraph m r` (`2 ≤ m`, under any color graph `H` and
edge coloring `col`) is confined to one of the two `K_m^r` lobes and therefore has length at most
`m`. -/
theorem twoCliqueCutGraph_dynamicHCycle_length_le {C : Type*} {m r : ℕ} (hm : 2 ≤ m)
    {H : LoopedGraph C} {col : E(twoCliqueCutGraph m r) → C} {u : Fin (2 * m - 1)}
    (W : DynamicWalk (twoCliqueCutGraph m r) u u) (hW : W.IsDynamicHCycle H col) :
    W.length ≤ m := by
  rw [DynamicWalk.isDynamicHCycle_def] at hW; obtain ⟨hclosed, -, hnd⟩ := hW
  rw [DynamicWalk.isClosedDynamicHWalk_def] at hclosed
  let L := W.length
  let v : Fin L → Fin (2 * m - 1) := fun i ↦ W.support[i.1]'(by rw [W.length_support]; omega)
  have hv_inj : Function.Injective v := closed_support_index_inj W hnd
  have hsame : ∀ i : Fin L, sameLobe m (v i) (v (finNext i)) := fun i ↦ by
    have hlk := (stepEnds_isLink_and_change W i.1 i.isLt).1
    exact (sameLobe_of_isLink (by dsimp [v]; exact closed_support_next W i ▸ hlk)).2
  have hdichot : (∀ i : Fin L, (v i).1 ≤ m - 1) ∨ (∀ i : Fin L, m - 1 ≤ (v i).1) := by
    by_contra hboth; push Not at hboth; obtain ⟨⟨j₀, hj₀⟩, ⟨i₀, hi₀⟩⟩ := hboth
    obtain ⟨a, ha_lt, ha_nlt⟩ := exists_finNext_exit (P := fun x ↦ (v x).1 < m - 1)
      hi₀ (by omega : ¬ (v j₀).1 < m - 1)
    obtain ⟨d, hd_gt, hd_ngt⟩ := exists_finNext_exit (P := fun x ↦ m - 1 < (v x).1)
      hj₀ (by omega : ¬ m - 1 < (v i₀).1)
    have hna : (v (finNext a)).1 = m - 1 := by rcases hsame a with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hnd_eq : (v (finNext d)).1 = m - 1 := by rcases hsame d with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have heq_ad : a = d := by
      simpa [finPrev_finNext] using congrArg finPrev (hv_inj (Fin.ext (hna.trans hnd_eq.symm)))
    subst heq_ad; omega
  rcases hdichot with hleft | hright
  · let g : Fin L → Fin m := fun i ↦ ⟨(v i).1, by have := hleft i; omega⟩
    have hg_inj : Function.Injective g := fun a b h ↦
      hv_inj (Fin.ext (by simpa [g] using congrArg Fin.val h))
    simpa [L] using Fintype.card_le_of_injective g hg_inj
  · let g : Fin L → Fin m := fun i ↦
      ⟨(v i).1 - (m - 1), by have := (v i).isLt; have := hright i; omega⟩
    have hg_inj : Function.Injective g := fun a b h ↦ by
      have := hright a; have := hright b
      have hv : (v a).1 - (m - 1) = (v b).1 - (m - 1) := by simpa [g] using congrArg Fin.val h
      exact hv_inj (Fin.ext (by omega))
    simpa [L] using Fintype.card_le_of_injective g hg_inj

/-- **Sharpness of minimum-dynamic-degree cycle length**: for all `n ≥ 3` and `k ≥ 2`, the
`2`-parallel cut-vertex bowtie multigraph `twoCliqueCutGraph n 2` colored by
`(⊤ : SimpleGraph (Fin k)).toLoopedGraph` satisfies every hypothesis of
`dynamicCycle_of_minDegree_loopless_completeMultipartite` with `d = n - 1 ≥ 2` (yielding a
`≤ 1`-change dynamic `H`-cycle of length at least `n`), while every dynamic `H`-cycle has length at
most `n`. -/
theorem minDegree_dynamicHCycle_length_sharp {n k : ℕ} (hn : 3 ≤ n) (hrk : 2 ≤ k) :
    let G := twoCliqueCutGraph n 2
    let H := (⊤ : SimpleGraph (Fin k)).toLoopedGraph
    let col := twoCliqueCutCol (m := n) hrk
    V(G).Nonempty ∧ V(G).ncard = 2 * n - 1 ∧
      (∀ u ∈ V(G), IsCompleteKPartite (auxGraph G H col u) 2) ∧
      (∀ u ∈ V(G), n - 1 ≤ dynamicDegree G H col u) ∧
      (∃ (u : Fin (2 * n - 1)) (W : DynamicWalk G u u),
        W.IsDynamicHCycle H col ∧ W.changes ≤ 1 ∧ n ≤ W.length) ∧
      (∀ (u : Fin (2 * n - 1)) (W : DynamicWalk G u u),
        W.IsDynamicHCycle H col → W.length ≤ n) := by
  intro G H col
  have hV : V(G).Nonempty := vertexSet_twoCliqueCutGraph_nonempty (by omega) 2
  have hpart : ∀ u ∈ V(G), IsCompleteKPartite (auxGraph G H col u) 2 :=
    fun u _ ↦ twoCliqueCutGraph_auxGraph_isCompleteKPartite (by omega) hrk u
  have hdeg : ∀ u ∈ V(G), n - 1 ≤ dynamicDegree G H col u :=
    fun u _ ↦ twoCliqueCutGraph_min_dynamicDegree (by omega) le_rfl hrk u
  obtain ⟨u, W, hcyc, hch, hlen⟩ :=
    dynamicCycle_of_minDegree_loopless_completeMultipartite G H
      (SimpleGraph.loopSet_toLoopedGraph ⊤) (completeLooped_isCompleteMultipartite k) col
      hV (d := n - 1) (by omega) hdeg (fun u hu ↦ ⟨2, le_rfl, hpart u hu⟩)
  exact ⟨hV, ncard_vertexSet_twoCliqueCutGraph n 2, hpart, hdeg, ⟨u, W, hcyc, hch, by omega⟩,
    fun _ W' hW' ↦ twoCliqueCutGraph_dynamicHCycle_length_le (by omega) W' hW'⟩

/-- **Sharpness of Dynamic Ore part (b) degree-sum threshold**: for all `m ≥ 2` and `k ≥ 3`, the
`3`-parallel cut-vertex bowtie multigraph `twoCliqueCutGraph m 3` on `N = 2 * m - 1` vertices has
complete `3`-partite auxiliary graphs at every vertex and satisfies
`dynamicDegree x + dynamicDegree y = N - 1` for every non-dynamic pair of distinct vertices
`x ≠ y`, yet admits neither a Hamiltonian `H`-cycle nor a spanning dynamic `H`-cycle. -/
theorem dynamicOre_part_b_threshold_sharp {m k : ℕ} (hm : 2 ≤ m) (hrk : 3 ≤ k) :
    let G := twoCliqueCutGraph m 3
    let H := (⊤ : SimpleGraph (Fin k)).toLoopedGraph
    let col := twoCliqueCutCol (m := m) hrk
    V(G).Nonempty ∧ V(G).ncard = 2 * m - 1 ∧
      (∀ u ∈ V(G), IsCompleteKPartite (auxGraph G H col u) 3) ∧
      (∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y → ¬ IsDynamicEdgeSet G H col x y →
        dynamicDegree G H col x + dynamicDegree G H col y = V(G).ncard - 1) ∧
      (¬ ∃ (u : Fin (2 * m - 1)) (Cy : G.Walk u u),
        isHCycle Cy H col ∧ ∀ w ∈ V(G), w ∈ Cy.support) ∧
      (¬ ∃ (u : Fin (2 * m - 1)) (W : DynamicWalk G u u),
        W.IsDynamicHCycle H col ∧ W.IsSpanning) := by
  intro G H col
  have hno_span : ¬ ∃ (u : Fin (2 * m - 1)) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H col ∧ W.IsSpanning := by
    rintro ⟨u, W, hcyc, hspan⟩
    have hle_m : W.length ≤ m := twoCliqueCutGraph_dynamicHCycle_length_le hm W hcyc
    rw [DynamicWalk.isDynamicHCycle_def] at hcyc; obtain ⟨hclosed, -, -⟩ := hcyc
    rw [DynamicWalk.isClosedDynamicHWalk_def] at hclosed; rw [DynamicWalk.isSpanning_def] at hspan
    have hpos : 0 < W.length := by cases W with | nil => exact (hclosed.1 rfl).elim | cons => simp
    have hsurj : Function.Surjective
        (fun i : Fin W.length ↦ W.support[i.1]'(by rw [W.length_support]; omega)) :=
      fun w ↦ (mem_closed_support_iff_exists_fin W hpos w).mp (hspan w (Set.mem_univ w))
    have hcard : 2 * m - 1 ≤ W.length := by simpa using Fintype.card_le_of_surjective _ hsurj
    omega
  refine ⟨vertexSet_twoCliqueCutGraph_nonempty (by omega) 3, ncard_vertexSet_twoCliqueCutGraph m 3,
    fun u _ ↦ twoCliqueCutGraph_auxGraph_isCompleteKPartite hm hrk u,
    fun x _ y _ hxy hnot ↦ ?_, ?_, hno_span⟩
  · rw [twoCliqueCutGraph_isDynamicEdgeSet_iff (by omega) hrk] at hnot
    have hx_ne : x.1 ≠ m - 1 := fun hx ↦ hnot ⟨hxy,
      if hy : y.1 ≤ m - 1 then .inl ⟨by omega, hy⟩ else .inr ⟨by omega, by omega⟩⟩
    have hy_ne : y.1 ≠ m - 1 := fun hy ↦ hnot ⟨hxy,
      if hx : x.1 ≤ m - 1 then .inl ⟨hx, by omega⟩ else .inr ⟨by omega, by omega⟩⟩
    rw [twoCliqueCutGraph_dynamicDegree_of_ne_cut hm (by omega) hrk hx_ne,
      twoCliqueCutGraph_dynamicDegree_of_ne_cut hm (by omega) hrk hy_ne,
      ncard_vertexSet_twoCliqueCutGraph]; omega
  · rintro ⟨u, Cy, hCy, hspan⟩
    exact hno_span ⟨u, DynamicWalk.ofWalk Cy, (isHCycle_to_dynamic hCy).1,
      (DynamicWalk.isSpanning_def _).mpr fun w hw ↦ by simpa using hspan w hw⟩

end CutVertexBowtie

end Papers.arxiv_2303_02548

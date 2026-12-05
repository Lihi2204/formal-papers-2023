module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.Defs
public import Papers.arxiv_2312_01804.Encoding
public import Papers.arxiv_2312_01804.BottleneckMatching
public import Papers.arxiv_2312_01804.ModularDecompCore
public import Papers.arxiv_2312_01804.LenstraLinAlg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for `arXiv:2312.01804`

This module provides unconditional, non-degenerate concrete witnesses demonstrating that the
hypotheses of every major graph class, decision problem, modular decomposition theorem, bottleneck
matching lemma, and fixed-dimension integer linear programming theorem in
`Papers.arxiv_2312_01804` are jointly inhabited and nontrivial (with both YES and NO instances).

## Main results

- `obsOneWitness_spec`: non-degenerate YES/NO witness for Observation 1 (`th:kgreatern`).
- `diamondWitness_spec`: 4-vertex width-2 diamond DAG witnessing Lemma 2, Theorem 4 (`th:2agents`),
  and Theorem 6 (`th:width-two-MINMAX-MINSUM`), with strict width 2 (`¬ HasWidthLe ... 1`).
- `bottleneckWitness_spec`: 3×3 weighted bipartite matching witness for Lemma 3.
- `restrictedWitness_spec`: 5-vertex YES/NO witness for Theorem 5 (`MinMaxRestricted 3`).
- `outStarsWitness_spec`: 5-vertex 2-star YES/NO witness for Theorem 7 (`MinMaxOutStars`).
- `outForestWitness_spec`: 6-vertex depth-2 out-forest YES/NO witness for Theorem 8
  (`MinMaxOutForest 2`), strictly outside `IsOutStarCollection`.
- `ttfWitness_spec`: 6-vertex transitive-triangle-free DAG with a 3-vertex path module and a
  2-vertex independent-set module, witnessing Theorem 9 (`unique_minPathISModularPartition_*`).
- `completeBipWitness_spec`: 4-vertex complete bipartite DAG with 2 independent-set modules,
  witnessing Theorems 10–11 (`FPTPathIS`, `FPTIndepSet`).
- `lenstraFeasibleWitness_spec`, `lenstraInfeasibleWitness_spec`: bounded feasible and bounded
  infeasible concrete ILPs witnessing the Lenstra ILP engine.
-/

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow

/-! ### Reusable Witness Helpers -/

private theorem adj_iff_mem_arcs (G : DigraphRep) (u v : Fin G.numVertices) :
    G.toDigraph.Adj u v ↔ (u.val, v.val) ∈ G.arcs :=
  (DigraphRep.adjBool_fin_eq_true_iff G u v).symm.trans
    (DigraphRep.adjBool_eq_true_iff G u.val v.val)

private theorem reaches_val_le_of_arcs_lt (G : DigraphRep)
    (h : ∀ e ∈ G.arcs, e.1 < e.2) {u v : Fin G.numVertices}
    (hr : Reaches G.toDigraph u v) : u.val ≤ v.val := by
  obtain ⟨p, hp, hhead, hlast⟩ := reaches_iff_exists_directedPath.mp hr
  have hch := (isDirectedWalk_iff_chain.mp (isDirectedPath_iff.mp hp).1).2
  clear hr hp
  induction p generalizing u with
  | nil => simp at hhead
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [← hhead, ← hlast]
    | cons y tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [← hhead]
      have hxy : x.val < y.val :=
        h _ ((adj_iff_mem_arcs G x y).mp (List.isChain_cons_cons.mp hch).1)
      have hle : y.val ≤ v.val :=
        ih rfl (by simpa using hlast) (List.isChain_cons_cons.mp hch).2
      omega

private theorem strictReaches_val_lt_of_arcs_lt (G : DigraphRep)
    (h : ∀ e ∈ G.arcs, e.1 < e.2) {u v : Fin G.numVertices}
    (hr : StrictReaches G.toDigraph u v) : u.val < v.val := by
  obtain ⟨w, huw, hwv⟩ := strictReaches_iff_exists_adj_reaches.mp hr
  have h1 : u.val < w.val := h _ ((adj_iff_mem_arcs G u w).mp huw)
  have h2 : w.val ≤ v.val := reaches_val_le_of_arcs_lt G h hwv
  omega

private theorem isDAG_of_arcs_lt (G : DigraphRep) (h : ∀ e ∈ G.arcs, e.1 < e.2) :
    IsDAG G.toDigraph :=
  isDAG_iff.mpr fun v hv => lt_irrefl v.val (strictReaches_val_lt_of_arcs_lt G h hv)

private theorem isSource_of_not_target (G : DigraphRep) (s : Fin G.numVertices)
    (h : ∀ e ∈ G.arcs, e.2 ≠ s.val) : IsSource G.toDigraph s := by
  rw [isSource_iff]
  intro u hadj
  exact h (u.val, s.val) ((adj_iff_mem_arcs G u s).mp hadj) rfl

private theorem not_minMaxFeasible_zero_of_source (G : DigraphRep) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin G.numVertices) (hs : IsSource G.toDigraph s) :
    ¬ MinMaxFeasible G.toDigraph k 0 := by
  rw [minMaxFeasible_iff]
  rintro ⟨π, hπ⟩
  have hmem : ∀ a : Fin k, s ∈ π.items a := by
    intro a
    have ha := hπ a
    rw [dissatisfaction_eq_card_sub_satisfaction, satisfaction_eq_card_dominatedSet,
      Fintype.card_fin] at ha
    have hle : (dominatedSet G.toDigraph (π.items a)).card ≤ G.numVertices :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hcard : (dominatedSet G.toDigraph (π.items a)).card =
        (Finset.univ : Finset (Fin G.numVertices)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hs_dom : s ∈ dominatedSet G.toDigraph (π.items a) := by
      rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ s
    obtain ⟨u, hu, hur⟩ := mem_dominatedSet.mp hs_dom
    exact ((reaches_iff_eq_of_isSource hs).mp hur) ▸ hu
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by intro h; simp at h
  exact Finset.disjoint_left.mp (π.pairwiseDisjoint _ _ h01) (hmem _) (hmem _)

private theorem hasNoPathOfLengthTwo_of_arcs (G : DigraphRep)
    (h : ∀ e₁ ∈ G.arcs, ∀ e₂ ∈ G.arcs, e₁.2 ≠ e₂.1) : HasNoPathOfLengthTwo G.toDigraph := by
  rw [hasNoPathOfLengthTwo_iff]
  intro u v w huv hvw
  exact h _ ((adj_iff_mem_arcs G u v).mp huv) _ ((adj_iff_mem_arcs G v w).mp hvw) rfl

private theorem inDegree_eq_card_filter_arcs (G : DigraphRep) (v : Fin G.numVertices) :
    inDegree G.toDigraph v =
      (Finset.univ.filter fun u : Fin G.numVertices => (u.val, v.val) ∈ G.arcs).card := by
  rw [inDegree_eq_card_inNeighbors]
  congr 1
  ext u
  rw [mem_inNeighbors, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact adj_iff_mem_arcs G u v

private theorem card_dominatedSet_ge_of_subset (G : DigraphRep)
    {B T : Finset (Fin G.numVertices)}
    (h : ∀ v ∈ T, ∃ u ∈ B, Reaches G.toDigraph u v) :
    T.card ≤ (dominatedSet G.toDigraph B).card :=
  Finset.card_le_card fun v hv => mem_dominatedSet.mpr (h v hv)

private theorem pairwiseDisjoint_fin2 {α : Type*} {f : Fin 2 → Finset α}
    (h01 : Disjoint (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) :
    ∀ a₁ a₂ : Fin 2, a₁ ≠ a₂ → Disjoint (f a₁) (f a₂) := by
  intro a₁ a₂ hne
  fin_cases a₁ <;> fin_cases a₂ <;>
    first | exact absurd rfl hne | exact h01 | exact h01.symm

private theorem minMaxFeasible_two_of_sets (G : DigraphRep) (δ : ℕ)
    (B0 B1 : Finset (Fin G.numVertices)) (hdisj : Disjoint B0 B1)
    (h0 : G.numVertices - (dominatedSet G.toDigraph B0).card ≤ δ)
    (h1 : G.numVertices - (dominatedSet G.toDigraph B1).card ≤ δ) :
    MinMaxFeasible G.toDigraph 2 δ := by
  rw [minMaxFeasible_iff]
  let items : Fin 2 → Finset (Fin G.numVertices) := fun a =>
    match a with
    | ⟨0, _⟩ => B0
    | ⟨1, _⟩ => B1
  refine ⟨⟨items, pairwiseDisjoint_fin2 hdisj⟩, fun a => ?_⟩
  rw [dissatisfaction_eq_card_sub_satisfaction, satisfaction_eq_card_dominatedSet,
    Fintype.card_fin]
  fin_cases a
  · exact h0
  · exact h1

private theorem no_univ_pathModule_of_two_sources {V : Type*} [Fintype V]
    {G : Digraph V} {s₁ s₂ : V} (hne : s₁ ≠ s₂) (h₁ : IsSource G s₁) (h₂ : IsSource G s₂) :
    ¬ IsPathModule G Finset.univ := by
  rw [isPathModule_iff, isInducedDirectedPath_iff]
  rintro ⟨_, p, _, _, hmem, hadj⟩
  have h1 : s₁ ∈ p := (hmem s₁).mpr (Finset.mem_univ s₁)
  have h2 : s₂ ∈ p := (hmem s₂).mpr (Finset.mem_univ s₂)
  obtain ⟨i₁, hi₁, e₁⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨i₂, hi₂, e₂⟩ := List.mem_iff_getElem.mp h2
  have hi_zero : ∀ {i} (hi : i < p.length), IsSource G p[i] → i = 0 := by
    intro i hi hsrc
    by_contra hnz
    have hpred : G.Adj p[i - 1] p[i] := (hadj (i - 1) i (by omega) hi).mpr (by omega)
    exact isSource_iff.mp hsrc _ hpred
  have z1 : i₁ = 0 := hi_zero hi₁ (e₁.symm ▸ h₁)
  have z2 : i₂ = 0 := hi_zero hi₂ (e₂.symm ▸ h₂)
  subst z1; subst z2
  exact hne (e₁.symm.trans e₂)

public section

/-! ### Observation 1 Witness (`k > |V|`) -/

/-- Two-vertex directed arc `0 → 1`, used with `k = 3 > 2` to witness Observation 1. -/
def obsOneWitnessDAG : DigraphRep := ⟨2, [(0, 1)]⟩

/-- Observation 1 (`th:kgreatern`) joint witness: `obsOneWitnessDAG` is a 2-vertex DAG where
`k = 3 > 2` agents yield a YES instance at `δ = 2` and a NO instance at `δ = 1`. -/
theorem obsOneWitness_spec :
    IsDAG obsOneWitnessDAG.toDigraph ∧
    (⟨obsOneWitnessDAG, 3, 2⟩ : MinMaxInstance) ∈ MinMaxProblem ∧
    (⟨obsOneWitnessDAG, 3, 1⟩ : MinMaxInstance) ∉ MinMaxProblem := by
  have hDAG : IsDAG obsOneWitnessDAG.toDigraph :=
    isDAG_of_arcs_lt obsOneWitnessDAG (by simp [obsOneWitnessDAG])
  have hk : Fintype.card (Fin obsOneWitnessDAG.numVertices) < 3 := by
    rw [Fintype.card_fin]; decide
  refine ⟨hDAG, ?_, ?_⟩
  · rw [mem_minMaxProblem_iff]
    refine ⟨hDAG, (minMaxFeasible_iff_of_gt_card obsOneWitnessDAG.toDigraph hk).mpr ?_⟩
    rw [Fintype.card_fin]; decide
  · intro hmem
    rw [mem_minMaxProblem_iff] at hmem
    have hle := (minMaxFeasible_iff_of_gt_card obsOneWitnessDAG.toDigraph hk).mp hmem.2
    rw [Fintype.card_fin] at hle
    exact absurd hle (by decide)

/-! ### Lemma 2, Theorem 4, and Theorem 6 Witness (Width-2 Diamond DAG) -/

/-- Four-vertex diamond DAG (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`) of exact width 2. -/
def diamondWitnessDAG : DigraphRep := ⟨4, [(0, 1), (0, 2), (1, 3), (2, 3)]⟩

/-- Joint non-degenerate witness for Lemma 2, Theorem 4 (`MinMaxFixedK 2`), and Theorem 6
(`MinMaxWidthTwo`): `diamondWitnessDAG` is a DAG of exact width 2 (`HasWidthLe ... 2` and
`¬ HasWidthLe ... 1`) with optimal 2-agent dissatisfaction equal to 1. -/
theorem diamondWitness_spec :
    IsDAG diamondWitnessDAG.toDigraph ∧
    HasWidthLe diamondWitnessDAG.toDigraph 2 ∧
    ¬ HasWidthLe diamondWitnessDAG.toDigraph 1 ∧
    (⟨diamondWitnessDAG, 2, 1⟩ : MinMaxInstance) ∈ MinMaxFixedK 2 ∧
    (⟨diamondWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxFixedK 2 ∧
    (⟨diamondWitnessDAG, 2, 1⟩ : MinMaxInstance) ∈ MinMaxWidthTwo ∧
    (⟨diamondWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxWidthTwo := by
  have harcs_lt : ∀ e ∈ diamondWitnessDAG.arcs, e.1 < e.2 := by simp [diamondWitnessDAG]
  have hDAG : IsDAG diamondWitnessDAG.toDigraph := isDAG_of_arcs_lt diamondWitnessDAG harcs_lt
  have h01 : diamondWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [diamondWitnessDAG])
  have h02 : diamondWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [diamondWitnessDAG])
  have h13 : diamondWitnessDAG.toDigraph.Adj ⟨1, by decide⟩ ⟨3, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [diamondWitnessDAG])
  have h23 : diamondWitnessDAG.toDigraph.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [diamondWitnessDAG])
  have hwidth2 : HasWidthLe diamondWitnessDAG.toDigraph 2 := by
    rw [hasWidthLe_iff]
    intro S hanti
    rw [isAntichain_iff] at hanti
    let C1 : Finset (Fin diamondWitnessDAG.numVertices) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩}
    let C2 : Finset (Fin diamondWitnessDAG.numVertices) := {⟨2, by decide⟩}
    have hcov : S ⊆ (S ∩ C1) ∪ (S ∩ C2) := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
      fin_cases v
      · left; exact ⟨hv, by simp [C1]⟩
      · left; exact ⟨hv, by simp [C1]⟩
      · right; exact ⟨hv, by simp [C2]⟩
      · left; exact ⟨hv, by simp [C1]⟩
    have hc1 : (S ∩ C1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      have haS := (Finset.mem_inter.mp ha).1
      have hbS := (Finset.mem_inter.mp hb).1
      have haC := (Finset.mem_inter.mp ha).2
      have hbC := (Finset.mem_inter.mp hb).2
      simp only [C1, Finset.mem_insert, Finset.mem_singleton] at haC hbC
      rcases haC with rfl | rfl | rfl <;> rcases hbC with rfl | rfl | rfl
      · exact hne rfl
      · exact hanti _ haS _ hbS hne (reaches_single h01)
      · exact hanti _ haS _ hbS hne (reaches_trans (reaches_single h01) (reaches_single h13))
      · exact hanti _ hbS _ haS (Ne.symm hne) (reaches_single h01)
      · exact hne rfl
      · exact hanti _ haS _ hbS hne (reaches_single h13)
      · exact hanti _ hbS _ haS (Ne.symm hne)
          (reaches_trans (reaches_single h01) (reaches_single h13))
      · exact hanti _ hbS _ haS (Ne.symm hne) (reaches_single h13)
      · exact hne rfl
    have hc2 : (S ∩ C2).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp [C2])
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  have hnot_w1 : ¬ HasWidthLe diamondWitnessDAG.toDigraph 1 := by
    rw [hasWidthLe_iff]
    intro hle
    let S : Finset (Fin diamondWitnessDAG.numVertices) := {⟨1, by decide⟩, ⟨2, by decide⟩}
    have hanti : IsAntichain diamondWitnessDAG.toDigraph S := by
      rw [isAntichain_iff]
      intro u hu v hv hne huv
      have hsr : StrictReaches diamondWitnessDAG.toDigraph u v :=
        (strictReaches_iff_ne_and_reaches hDAG).mpr ⟨hne, huv⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne rfl
      · obtain ⟨w, h1w, hw2⟩ := strictReaches_iff_exists_adj_reaches.mp hsr
        have hw : w = ⟨3, by decide⟩ := by
          have hm := (adj_iff_mem_arcs _ _ _).mp h1w
          fin_cases w <;> simp [diamondWitnessDAG] at hm ⊢
        subst hw
        have hle_w := reaches_val_le_of_arcs_lt diamondWitnessDAG harcs_lt hw2
        exact absurd hle_w (by decide)
      · have hlt := strictReaches_val_lt_of_arcs_lt diamondWitnessDAG harcs_lt hsr
        exact absurd hlt (by decide)
      · exact hne rfl
    have hcard := hle S hanti
    have h2 : S.card = 2 := by decide
    omega
  have hfeas1 : MinMaxFeasible diamondWitnessDAG.toDigraph 2 1 := by
    refine minMaxFeasible_two_of_sets diamondWitnessDAG 1
      {⟨0, by decide⟩} {⟨1, by decide⟩, ⟨2, by decide⟩} ?_ ?_ ?_
    · decide
    · have hc := card_dominatedSet_ge_of_subset diamondWitnessDAG (B := {⟨0, by decide⟩})
          (T := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨0, by decide⟩, by simp, reaches_single h01⟩
        · exact ⟨⟨0, by decide⟩, by simp, reaches_single h02⟩)
      have hcard : ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} :
          Finset (Fin diamondWitnessDAG.numVertices)).card = 3 := by decide
      have h3 : 3 ≤ (dominatedSet diamondWitnessDAG.toDigraph {⟨0, by decide⟩}).card :=
        hcard ▸ hc
      dsimp only [diamondWitnessDAG] at h3 ⊢; omega
    · have hc := card_dominatedSet_ge_of_subset diamondWitnessDAG
          (B := {⟨1, by decide⟩, ⟨2, by decide⟩})
          (T := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨⟨1, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨2, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨1, by decide⟩, by simp, reaches_single h13⟩)
      have hcard : ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} :
          Finset (Fin diamondWitnessDAG.numVertices)).card = 3 := by decide
      have h3 : 3 ≤ (dominatedSet diamondWitnessDAG.toDigraph
          {⟨1, by decide⟩, ⟨2, by decide⟩}).card := hcard ▸ hc
      dsimp only [diamondWitnessDAG] at h3 ⊢; omega
  have hnot0 : ¬ MinMaxFeasible diamondWitnessDAG.toDigraph 2 0 :=
    not_minMaxFeasible_zero_of_source diamondWitnessDAG (le_refl 2) ⟨0, by decide⟩
      (isSource_of_not_target diamondWitnessDAG ⟨0, by decide⟩ (by simp [diamondWitnessDAG]))
  exact ⟨hDAG, hwidth2, hnot_w1,
    mem_minMaxFixedK_iff.mpr ⟨rfl, mem_minMaxProblem_iff.mpr ⟨hDAG, hfeas1⟩⟩,
    fun h => hnot0 (mem_minMaxProblem_iff.mp (mem_minMaxFixedK_iff.mp h).2).2,
    mem_minMaxWidthTwo_iff.mpr ⟨hwidth2, mem_minMaxProblem_iff.mpr ⟨hDAG, hfeas1⟩⟩,
    fun h => hnot0 (mem_minMaxProblem_iff.mp (mem_minMaxWidthTwo_iff.mp h).2).2⟩

/-! ### Lemma 3 Witness (Bottleneck `k`-Matching) -/

/-- Concrete 3×3 rational weighted bipartite graph (`C_6` edges) with target matching size 2. -/
def bottleneckWitnessInst : WeightedBipartiteInstance :=
  ⟨3,
   [true, true, false, false, true, true, true, false, true],
   [5, 2, 0, 0, 3, 4, 1, 0, 6],
   2⟩

/-- Lemma 3 (`matching-k-min-sum`) joint witness: `bottleneckWitnessInst` admits a 2-matching and
`solveBottleneckKMatchingRat` returns an optimal bottleneck 2-matching. -/
theorem bottleneckWitness_spec :
    IsOptimalBottleneckKMatching
      (BipartitePerfectMatching.graph bottleneckWitnessInst.adj bottleneckWitnessInst.numSide)
      bottleneckWitnessInst.weightFn bottleneckWitnessInst.cardTarget
      (BipartitePerfectMatching.edgeSet bottleneckWitnessInst.numSide
        (solveBottleneckKMatchingRat bottleneckWitnessInst)) := by
  refine isOptimalBottleneckKMatching_solveBottleneckKMatchingRat bottleneckWitnessInst ?_
  dsimp only [bottleneckWitnessInst]
  refine ⟨({(0, 1), (2, 0)} : Finset (Fin 3 × Fin 3)), ?_, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp [BipartitePerfectMatching.graph, BipartitePerfectMatching.adj]
  · intro u v₁ v₂ h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | exact absurd h (by decide)
  · intro u₁ u₂ v h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      first | rfl | exact absurd h (by decide)

/-! ### Theorem 5 Witness (`MinMaxRestricted 3`) -/

/-- Five-vertex bipartite orientation (`0 → 3`, `1 → 3`, `1 → 4`, `2 → 4`) with no path of length
two and maximum in-degree 2. -/
def restrictedWitnessDAG : DigraphRep := ⟨5, [(0, 3), (1, 3), (1, 4), (2, 4)]⟩

/-- Theorem 5 (`th:3agents`) joint witness: `restrictedWitnessDAG` satisfies all structural
hypotheses of `MinMaxRestricted 3`, with a YES instance at `δ = 3` and a NO instance at `δ = 0`. -/
theorem restrictedWitness_spec :
    IsDAG restrictedWitnessDAG.toDigraph ∧
    HasNoPathOfLengthTwo restrictedWitnessDAG.toDigraph ∧
    MaxInDegreeLe restrictedWitnessDAG.toDigraph 2 ∧
    (⟨restrictedWitnessDAG, 3, 3⟩ : MinMaxInstance) ∈ MinMaxRestricted 3 ∧
    (⟨restrictedWitnessDAG, 3, 0⟩ : MinMaxInstance) ∉ MinMaxRestricted 3 := by
  have hDAG : IsDAG restrictedWitnessDAG.toDigraph :=
    isDAG_of_arcs_lt restrictedWitnessDAG (by simp [restrictedWitnessDAG])
  have hno2 : HasNoPathOfLengthTwo restrictedWitnessDAG.toDigraph :=
    hasNoPathOfLengthTwo_of_arcs restrictedWitnessDAG (by simp [restrictedWitnessDAG])
  have hdeg : MaxInDegreeLe restrictedWitnessDAG.toDigraph 2 := by
    rw [maxInDegreeLe_iff]
    intro v
    rw [inDegree_eq_card_filter_arcs]
    fin_cases v <;> decide
  have h03 : restrictedWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [restrictedWitnessDAG])
  have h13 : restrictedWitnessDAG.toDigraph.Adj ⟨1, by decide⟩ ⟨3, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [restrictedWitnessDAG])
  have h24 : restrictedWitnessDAG.toDigraph.Adj ⟨2, by decide⟩ ⟨4, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [restrictedWitnessDAG])
  have hyes : (⟨restrictedWitnessDAG, 3, 3⟩ : MinMaxInstance) ∈ MinMaxRestricted 3 := by
    rw [mem_minMaxRestricted_iff, mem_minMaxProblem_iff, minMaxFeasible_iff]
    refine ⟨rfl, hno2, hdeg, hDAG, ?_⟩
    let items : Fin 3 → Finset (Fin restrictedWitnessDAG.numVertices) := fun a =>
      match a with
      | ⟨0, _⟩ => {⟨0, by decide⟩}
      | ⟨1, _⟩ => {⟨1, by decide⟩}
      | ⟨2, _⟩ => {⟨2, by decide⟩}
    have hdisj : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → Disjoint (items a₁) (items a₂) := by
      intro a₁ a₂ hne
      fin_cases a₁ <;> fin_cases a₂ <;> first | exact absurd rfl hne | decide
    refine ⟨⟨items, hdisj⟩, fun a => ?_⟩
    rw [dissatisfaction_eq_card_sub_satisfaction, satisfaction_eq_card_dominatedSet,
      Fintype.card_fin]
    have h2 : 2 ≤ (dominatedSet restrictedWitnessDAG.toDigraph (items a)).card := by
      fin_cases a
      · have hc := card_dominatedSet_ge_of_subset restrictedWitnessDAG (B := items ⟨0, by decide⟩)
            (T := {⟨0, by decide⟩, ⟨3, by decide⟩}) (fun v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨⟨0, by decide⟩, by simp [items], reaches_refl _ _⟩
          · exact ⟨⟨0, by decide⟩, by simp [items], reaches_single h03⟩)
        have hcard : ({⟨0, by decide⟩, ⟨3, by decide⟩} :
            Finset (Fin restrictedWitnessDAG.numVertices)).card = 2 := by decide
        exact hcard ▸ hc
      · have hc := card_dominatedSet_ge_of_subset restrictedWitnessDAG (B := items ⟨1, by decide⟩)
            (T := {⟨1, by decide⟩, ⟨3, by decide⟩}) (fun v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨⟨1, by decide⟩, by simp [items], reaches_refl _ _⟩
          · exact ⟨⟨1, by decide⟩, by simp [items], reaches_single h13⟩)
        have hcard : ({⟨1, by decide⟩, ⟨3, by decide⟩} :
            Finset (Fin restrictedWitnessDAG.numVertices)).card = 2 := by decide
        exact hcard ▸ hc
      · have hc := card_dominatedSet_ge_of_subset restrictedWitnessDAG (B := items ⟨2, by decide⟩)
            (T := {⟨2, by decide⟩, ⟨4, by decide⟩}) (fun v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨⟨2, by decide⟩, by simp [items], reaches_refl _ _⟩
          · exact ⟨⟨2, by decide⟩, by simp [items], reaches_single h24⟩)
        have hcard : ({⟨2, by decide⟩, ⟨4, by decide⟩} :
            Finset (Fin restrictedWitnessDAG.numVertices)).card = 2 := by decide
        exact hcard ▸ hc
    dsimp only [restrictedWitnessDAG] at h2 ⊢
    omega
  have hno : (⟨restrictedWitnessDAG, 3, 0⟩ : MinMaxInstance) ∉ MinMaxRestricted 3 := fun h =>
    not_minMaxFeasible_zero_of_source restrictedWitnessDAG (by decide) ⟨0, by decide⟩
      (isSource_of_not_target restrictedWitnessDAG ⟨0, by decide⟩ (by simp [restrictedWitnessDAG]))
      (mem_minMaxProblem_iff.mp (mem_minMaxRestricted_iff.mp h).2.2.2).2
  exact ⟨hDAG, hno2, hdeg, hyes, hno⟩

/-! ### Theorem 7 Witness (`MinMaxOutStars`) -/

/-- Five-vertex collection of two out-stars (`0 → 1`, `0 → 2` and `3 → 4`). -/
def outStarsWitnessDAG : DigraphRep := ⟨5, [(0, 1), (0, 2), (3, 4)]⟩

/-- Theorem 7 (`th:minmax-out-stars`) joint witness: `outStarsWitnessDAG` is a nontrivial
out-star collection with optimal 2-agent dissatisfaction equal to 1. -/
theorem outStarsWitness_spec :
    IsOutStarCollection outStarsWitnessDAG.toDigraph ∧
    (⟨outStarsWitnessDAG, 2, 1⟩ : MinMaxInstance) ∈ MinMaxOutStars ∧
    (⟨outStarsWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxOutStars := by
  have hDAG : IsDAG outStarsWitnessDAG.toDigraph :=
    isDAG_of_arcs_lt outStarsWitnessDAG (by simp [outStarsWitnessDAG])
  have hdeg : MaxInDegreeLe outStarsWitnessDAG.toDigraph 1 := by
    rw [maxInDegreeLe_iff]
    intro v; rw [inDegree_eq_card_filter_arcs]; fin_cases v <;> decide
  have hno2 : HasNoPathOfLengthTwo outStarsWitnessDAG.toDigraph :=
    hasNoPathOfLengthTwo_of_arcs outStarsWitnessDAG (by simp [outStarsWitnessDAG])
  have hstar : IsOutStarCollection outStarsWitnessDAG.toDigraph :=
    isOutStarCollection_iff.mpr ⟨isOutForest_iff.mpr ⟨hDAG, hdeg⟩, hno2⟩
  have h01 : outStarsWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outStarsWitnessDAG])
  have h02 : outStarsWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outStarsWitnessDAG])
  have h34 : outStarsWitnessDAG.toDigraph.Adj ⟨3, by decide⟩ ⟨4, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outStarsWitnessDAG])
  have hfeas1 : MinMaxFeasible outStarsWitnessDAG.toDigraph 2 1 := by
    refine minMaxFeasible_two_of_sets outStarsWitnessDAG 1
      {⟨0, by decide⟩, ⟨4, by decide⟩} {⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
      ?_ ?_ ?_
    · decide
    · have hc := card_dominatedSet_ge_of_subset outStarsWitnessDAG
          (B := {⟨0, by decide⟩, ⟨4, by decide⟩})
          (T := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨0, by decide⟩, by simp, reaches_single h01⟩
        · exact ⟨⟨0, by decide⟩, by simp, reaches_single h02⟩
        · exact ⟨⟨4, by decide⟩, by simp, reaches_refl _ _⟩)
      have hcard : ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} :
          Finset (Fin outStarsWitnessDAG.numVertices)).card = 4 := by decide
      have h4 : 4 ≤ (dominatedSet outStarsWitnessDAG.toDigraph
          {⟨0, by decide⟩, ⟨4, by decide⟩}).card := le_trans (le_of_eq hcard.symm) hc
      dsimp only [outStarsWitnessDAG] at h4 ⊢; omega
    · have hc := card_dominatedSet_ge_of_subset outStarsWitnessDAG
          (B := {⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩})
          (T := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨⟨1, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨2, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨3, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨3, by decide⟩, by simp, reaches_single h34⟩)
      have hcard : ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} :
          Finset (Fin outStarsWitnessDAG.numVertices)).card = 4 := by decide
      have h4 : 4 ≤ (dominatedSet outStarsWitnessDAG.toDigraph
          {⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}).card := by rw [← hcard]; exact hc
      dsimp only [outStarsWitnessDAG] at h4 ⊢; omega
  have hno : (⟨outStarsWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxOutStars := fun h =>
    not_minMaxFeasible_zero_of_source outStarsWitnessDAG (le_refl 2) ⟨0, by decide⟩
      (isSource_of_not_target outStarsWitnessDAG ⟨0, by decide⟩ (by simp [outStarsWitnessDAG]))
      (mem_minMaxProblem_iff.mp (mem_minMaxOutStars_iff.mp h).2).2
  exact ⟨hstar, mem_minMaxOutStars_iff.mpr ⟨hstar, mem_minMaxProblem_iff.mpr ⟨hDAG, hfeas1⟩⟩, hno⟩

/-! ### Theorem 8 Witness (`MinMaxOutForest 2`) -/

/-- Six-vertex depth-2 out-forest (`0 → 1 → 2`, `0 → 3`, `4 → 5`), strictly outside out-stars. -/
def outForestWitnessDAG : DigraphRep := ⟨6, [(0, 1), (1, 2), (0, 3), (4, 5)]⟩

/-- Theorem 8 (`th:same-tree-const-MINMAX`) joint witness: `outForestWitnessDAG` is an out-forest
that is not an out-star collection, with optimal 2-agent dissatisfaction equal to 1. -/
theorem outForestWitness_spec :
    IsOutForest outForestWitnessDAG.toDigraph ∧
    ¬ IsOutStarCollection outForestWitnessDAG.toDigraph ∧
    (⟨outForestWitnessDAG, 2, 1⟩ : MinMaxInstance) ∈ MinMaxOutForest 2 ∧
    (⟨outForestWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxOutForest 2 := by
  have hDAG : IsDAG outForestWitnessDAG.toDigraph :=
    isDAG_of_arcs_lt outForestWitnessDAG (by simp [outForestWitnessDAG])
  have hdeg : MaxInDegreeLe outForestWitnessDAG.toDigraph 1 := by
    rw [maxInDegreeLe_iff]
    intro v; rw [inDegree_eq_card_filter_arcs]; fin_cases v <;> decide
  have hfor : IsOutForest outForestWitnessDAG.toDigraph := isOutForest_iff.mpr ⟨hDAG, hdeg⟩
  have h01 : outForestWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outForestWitnessDAG])
  have h12 : outForestWitnessDAG.toDigraph.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outForestWitnessDAG])
  have h03 : outForestWitnessDAG.toDigraph.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outForestWitnessDAG])
  have h45 : outForestWitnessDAG.toDigraph.Adj ⟨4, by decide⟩ ⟨5, by decide⟩ :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [outForestWitnessDAG])
  have hnot_star : ¬ IsOutStarCollection outForestWitnessDAG.toDigraph := fun h =>
    (hasNoPathOfLengthTwo_iff.mp (isOutStarCollection_iff.mp h).2)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ h01 h12
  have hfeas1 : MinMaxFeasible outForestWitnessDAG.toDigraph 2 1 := by
    refine minMaxFeasible_two_of_sets outForestWitnessDAG 1
      {⟨0, by decide⟩, ⟨5, by decide⟩} {⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩}
      ?_ ?_ ?_
    · decide
    · have hc := card_dominatedSet_ge_of_subset outForestWitnessDAG
          (B := {⟨0, by decide⟩, ⟨5, by decide⟩})
          (T := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
            ⟨5, by decide⟩}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨0, by decide⟩, by simp, reaches_single h01⟩
        · exact ⟨⟨0, by decide⟩, by simp,
            reaches_trans (reaches_single h01) (reaches_single h12)⟩
        · exact ⟨⟨0, by decide⟩, by simp, reaches_single h03⟩
        · exact ⟨⟨5, by decide⟩, by simp, reaches_refl _ _⟩)
      have hcard : ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
          ⟨5, by decide⟩} : Finset (Fin outForestWitnessDAG.numVertices)).card = 5 := by decide
      have h5 : 5 ≤ (dominatedSet outForestWitnessDAG.toDigraph
          {⟨0, by decide⟩, ⟨5, by decide⟩}).card := le_trans (le_of_eq hcard.symm) hc
      dsimp only [outForestWitnessDAG] at h5 ⊢; omega
    · have hc := card_dominatedSet_ge_of_subset outForestWitnessDAG
          (B := {⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩})
          (T := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
            ⟨5, by decide⟩}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨1, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨1, by decide⟩, by simp, reaches_single h12⟩
        · exact ⟨⟨3, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨4, by decide⟩, by simp, reaches_refl _ _⟩
        · exact ⟨⟨4, by decide⟩, by simp, reaches_single h45⟩)
      have hcard : ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
          ⟨5, by decide⟩} : Finset (Fin outForestWitnessDAG.numVertices)).card = 5 := by decide
      have h5 : 5 ≤ (dominatedSet outForestWitnessDAG.toDigraph
          {⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩}).card := hcard ▸ hc
      dsimp only [outForestWitnessDAG] at h5 ⊢; omega
  have hno : (⟨outForestWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxOutForest 2 := fun h =>
    not_minMaxFeasible_zero_of_source outForestWitnessDAG (le_refl 2) ⟨0, by decide⟩
      (isSource_of_not_target outForestWitnessDAG ⟨0, by decide⟩ (by simp [outForestWitnessDAG]))
      (mem_minMaxProblem_iff.mp (mem_minMaxOutForest_iff.mp h).2.2).2
  exact ⟨hfor, hnot_star,
    mem_minMaxOutForest_iff.mpr ⟨rfl, hfor, mem_minMaxProblem_iff.mpr ⟨hDAG, hfeas1⟩⟩, hno⟩

/-! ### Theorem 9 Witness (Transitive-Triangle-Free Modular Decomposition) -/

/-- Six-vertex transitive-triangle-free DAG (`0 → 1 → 2`, `3 → 5`, `4 → 5`) having a 3-vertex path
module `{0, 1, 2}` and a 2-vertex independent-set module `{3, 4}`. -/
def ttfWitnessDAG : DigraphRep := ⟨6, [(0, 1), (1, 2), (3, 5), (4, 5)]⟩

/-- Theorem 9 (`th:module-decomp`) joint witness: `ttfWitnessDAG` is a transitive-triangle-free
DAG with `minPathISModuleCount = 3` and `minISModuleCount = 5`, strictly separating path/IS-module
decomposition from IS-module decomposition and instantiating uniqueness. -/
theorem ttfWitness_spec :
    IsDAG ttfWitnessDAG.toDigraph ∧
    IsTransitiveTriangleFree ttfWitnessDAG.toDigraph ∧
    minPathISModuleCount ttfWitnessDAG.toDigraph = 3 ∧
    minISModuleCount ttfWitnessDAG.toDigraph = 5 ∧
    ∀ P₁ P₂, IsPathOrISModularPartition ttfWitnessDAG.toDigraph P₁ →
      IsPathOrISModularPartition ttfWitnessDAG.toDigraph P₂ →
      P₁.card = 3 → P₂.card = 3 → P₁ = P₂ := by
  have hDAG : IsDAG ttfWitnessDAG.toDigraph :=
    isDAG_of_arcs_lt ttfWitnessDAG (by simp [ttfWitnessDAG])
  have httf : IsTransitiveTriangleFree ttfWitnessDAG.toDigraph := by
    rw [isTransitiveTriangleFree_iff]
    intro u v w huv hvw huw
    rw [adj_iff_mem_arcs] at huv hvw huw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [ttfWitnessDAG] at huv hvw huw
  let v0 : Fin ttfWitnessDAG.numVertices := ⟨0, by decide⟩
  let v1 : Fin ttfWitnessDAG.numVertices := ⟨1, by decide⟩
  let v2 : Fin ttfWitnessDAG.numVertices := ⟨2, by decide⟩
  let v3 : Fin ttfWitnessDAG.numVertices := ⟨3, by decide⟩
  let v4 : Fin ttfWitnessDAG.numVertices := ⟨4, by decide⟩
  let v5 : Fin ttfWitnessDAG.numVertices := ⟨5, by decide⟩
  have h01 : ttfWitnessDAG.toDigraph.Adj v0 v1 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [ttfWitnessDAG, v0, v1])
  have h12 : ttfWitnessDAG.toDigraph.Adj v1 v2 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [ttfWitnessDAG, v1, v2])
  have h35 : ttfWitnessDAG.toDigraph.Adj v3 v5 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [ttfWitnessDAG, v3, v5])
  have h45 : ttfWitnessDAG.toDigraph.Adj v4 v5 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [ttfWitnessDAG, v4, v5])
  have hmod_012 : IsPathModule ttfWitnessDAG.toDigraph {v0, v1, v2} := by
    rw [isPathModule_iff, isModule_iff, isInducedDirectedPath_iff]
    refine ⟨?_, [v0, v1, v2], by decide, by decide, ?_, ?_⟩
    · intro x hx y hy z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      push Not at hz
      rw [adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs]
      fin_cases z <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [ttfWitnessDAG, v0, v1, v2] at hz ⊢
    · intro v; fin_cases v <;> simp [v0, v1, v2]
    · intro i j hi hj
      rw [adj_iff_mem_arcs]
      have hi' : i < 3 := hi; have hj' : j < 3 := hj
      interval_cases i <;> interval_cases j <;> simp [ttfWitnessDAG, v0, v1, v2]
  have hmod_34 : IsIndepSetModule ttfWitnessDAG.toDigraph {v3, v4} := by
    rw [isIndepSetModule_iff, isModule_iff, isIndepSet_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx y hy z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      push Not at hz
      rw [adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs]
      fin_cases z <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [ttfWitnessDAG, v3, v4] at hz ⊢
    · intro x hx y hy
      rw [adj_iff_mem_arcs]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [ttfWitnessDAG, v3, v4]
  have hP3 : IsPathOrISModularPartition ttfWitnessDAG.toDigraph
      {{v0, v1, v2}, {v3, v4}, {v5}} := by
    rw [isPathOrISModularPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨by simp, Or.inl hmod_012⟩
      · exact ⟨by simp, Or.inr hmod_34⟩
      · exact ⟨by simp, Or.inr (isIndepSetModule_singleton hDAG.irrefl v5)⟩
    · intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · ext v; fin_cases v <;> simp [v0, v1, v2, v3, v4, v5]
  have hminP_le : minPathISModuleCount ttfWitnessDAG.toDigraph ≤ 3 := by
    have hle := (minPathISModuleCount_spec (G := ttfWitnessDAG.toDigraph) hDAG.irrefl).2 _ hP3
    have hc : ({{v0, v1, v2}, {v3, v4}, {v5}} :
        Finset (Finset (Fin ttfWitnessDAG.numVertices))).card = 3 := by decide
    omega
  have hminP_ge : 3 ≤ minPathISModuleCount ttfWitnessDAG.toDigraph := by
    obtain ⟨P, hP, hcardP⟩ :=
      (minPathISModuleCount_spec (G := ttfWitnessDAG.toDigraph) hDAG.irrefl).1
    rw [← hcardP]
    rw [isPathOrISModularPartition_iff] at hP
    obtain ⟨hblocks, _, hcov⟩ := hP
    have hex_blk : ∀ v : Fin ttfWitnessDAG.numVertices, ∃ X ∈ P, v ∈ X := fun v => by
      have hv : v ∈ P.biUnion id := hcov.symm ▸ Finset.mem_univ v
      simpa [Finset.mem_biUnion] using hv
    obtain ⟨X0, hX0, hv0⟩ := hex_blk v0
    obtain ⟨X3, hX3, hv3⟩ := hex_blk v3
    obtain ⟨X5, hX5, hv5⟩ := hex_blk v5
    have h0_ne_3 : X0 ≠ X3 := by
      intro heq; subst heq
      have hmod := (hblocks X0 hX0).2
      have hmod_X : IsModule ttfWitnessDAG.toDigraph X0 := by
        rcases hmod with hp | hi
        · exact (isPathModule_iff.mp hp).1
        · exact (isIndepSetModule_iff.mp hi).2.1
      have hv1_in : v1 ∈ X0 := by
        by_contra hv1_out
        have h := ((isModule_iff.mp hmod_X) v0 hv0 v3 hv3 v1 hv1_out).2.mp h01
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v3, v1])
      have hv2_in : v2 ∈ X0 := by
        by_contra hv2_out
        have h := ((isModule_iff.mp hmod_X) v1 hv1_in v3 hv3 v2 hv2_out).2.mp h12
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v3, v2])
      have hv5_in : v5 ∈ X0 := by
        by_contra hv5_out
        have h := ((isModule_iff.mp hmod_X) v3 hv3 v0 hv0 v5 hv5_out).2.mp h35
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v0, v5])
      have hv4_in : v4 ∈ X0 := by
        by_contra hv4_out
        have h := ((isModule_iff.mp hmod_X) v5 hv5_in v0 hv0 v4 hv4_out).1.mp h45
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v4, v0])
      have huniv : X0 = Finset.univ := by
        ext v; fin_cases v <;> simpa [v0, v1, v2, v3, v4, v5]
      rw [huniv] at hmod
      rcases hmod with hp | hi
      · exact no_univ_pathModule_of_two_sources (by decide : v0 ≠ v3)
          (isSource_of_not_target ttfWitnessDAG v0 (by simp [ttfWitnessDAG, v0]))
          (isSource_of_not_target ttfWitnessDAG v3 (by simp [ttfWitnessDAG, v3])) hp
      · exact (isIndepSet_iff.mp (isIndepSetModule_iff.mp hi).2.2)
          v0 (Finset.mem_univ _) v1 (Finset.mem_univ _) h01
    have h0_ne_5 : X0 ≠ X5 := by
      intro heq; subst heq
      have hmod := (hblocks X0 hX0).2
      have hmod_X : IsModule ttfWitnessDAG.toDigraph X0 := by
        rcases hmod with hp | hi
        · exact (isPathModule_iff.mp hp).1
        · exact (isIndepSetModule_iff.mp hi).2.1
      have hv3_in : v3 ∈ X0 := by
        by_contra hv3_out
        have h := ((isModule_iff.mp hmod_X) v5 hv5 v0 hv0 v3 hv3_out).1.mp h35
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v3, v0])
      have hv1_in : v1 ∈ X0 := by
        by_contra hv1_out
        have h := ((isModule_iff.mp hmod_X) v0 hv0 v3 hv3_in v1 hv1_out).2.mp h01
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v3, v1])
      have hv2_in : v2 ∈ X0 := by
        by_contra hv2_out
        have h := ((isModule_iff.mp hmod_X) v1 hv1_in v3 hv3_in v2 hv2_out).2.mp h12
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v3, v2])
      have hv4_in : v4 ∈ X0 := by
        by_contra hv4_out
        have h := ((isModule_iff.mp hmod_X) v5 hv5 v0 hv0 v4 hv4_out).1.mp h45
        exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v4, v0])
      have huniv : X0 = Finset.univ := by
        ext v; fin_cases v <;> simpa [v0, v1, v2, v3, v4, v5]
      rw [huniv] at hmod
      rcases hmod with hp | hi
      · exact no_univ_pathModule_of_two_sources (by decide : v0 ≠ v3)
          (isSource_of_not_target ttfWitnessDAG v0 (by simp [ttfWitnessDAG, v0]))
          (isSource_of_not_target ttfWitnessDAG v3 (by simp [ttfWitnessDAG, v3])) hp
      · exact (isIndepSet_iff.mp (isIndepSetModule_iff.mp hi).2.2)
          v0 (Finset.mem_univ _) v1 (Finset.mem_univ _) h01
    have h3_ne_5 : X3 ≠ X5 := by
      intro heq; subst heq
      have hmod := (hblocks X3 hX3).2
      rcases hmod with hp | hi
      · have hmod_X := (isPathModule_iff.mp hp).1
        have hv4_in : v4 ∈ X3 := by
          by_contra hv4_out
          have h := ((isModule_iff.mp hmod_X) v5 hv5 v3 hv3 v4 hv4_out).1.mp h45
          exact absurd ((adj_iff_mem_arcs _ _ _).mp h) (by simp [ttfWitnessDAG, v4, v3])
        obtain ⟨p, _, _, hmem, hadj⟩ := isInducedDirectedPath_iff.mp (isPathModule_iff.mp hp).2
        obtain ⟨i3, hi3, e3⟩ := List.mem_iff_getElem.mp ((hmem v3).mpr hv3)
        obtain ⟨i4, hi4, e4⟩ := List.mem_iff_getElem.mp ((hmem v4).mpr hv4_in)
        have hsrc3 := isSource_of_not_target ttfWitnessDAG v3 (by simp [ttfWitnessDAG, v3])
        have hsrc4 := isSource_of_not_target ttfWitnessDAG v4 (by simp [ttfWitnessDAG, v4])
        have z3 : i3 = 0 := by
          by_contra hnz
          exact isSource_iff.mp hsrc3 _ (e3 ▸ (hadj (i3 - 1) i3 (by omega) hi3).mpr (by omega))
        have z4 : i4 = 0 := by
          by_contra hnz
          exact isSource_iff.mp hsrc4 _ (e4 ▸ (hadj (i4 - 1) i4 (by omega) hi4).mpr (by omega))
        subst z3; subst z4
        exact absurd (e3.symm.trans e4) (by decide)
      · exact (isIndepSet_iff.mp (isIndepSetModule_iff.mp hi).2.2) v3 hv3 v5 hv5 h35
    have hsub : ({X0, X3, X5} : Finset (Finset (Fin ttfWitnessDAG.numVertices))) ⊆ P := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    have hcard3 : ({X0, X3, X5} : Finset (Finset (Fin ttfWitnessDAG.numVertices))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne_3, h0_ne_5]),
        Finset.card_insert_of_notMem (by simp [h3_ne_5]), Finset.card_singleton]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hminP : minPathISModuleCount ttfWitnessDAG.toDigraph = 3 := le_antisymm hminP_le hminP_ge
  have hP5 : IsISModularPartition ttfWitnessDAG.toDigraph
      {{v0}, {v1}, {v2}, {v3, v4}, {v5}} := by
    rw [isISModularPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl
      · exact isIndepSetModule_singleton hDAG.irrefl v0
      · exact isIndepSetModule_singleton hDAG.irrefl v1
      · exact isIndepSetModule_singleton hDAG.irrefl v2
      · exact hmod_34
      · exact isIndepSetModule_singleton hDAG.irrefl v5
    · intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · ext v; fin_cases v <;> simp [v0, v1, v2, v3, v4, v5]
  have hminI_le : minISModuleCount ttfWitnessDAG.toDigraph ≤ 5 := by
    have hle := (minISModuleCount_spec (G := ttfWitnessDAG.toDigraph) hDAG.irrefl).2 _ hP5
    have hc : ({{v0}, {v1}, {v2}, {v3, v4}, {v5}} :
        Finset (Finset (Fin ttfWitnessDAG.numVertices))).card = 5 := by decide
    omega
  have hminI_ge : 5 ≤ minISModuleCount ttfWitnessDAG.toDigraph := by
    obtain ⟨P, hP, hcardP⟩ := (minISModuleCount_spec (G := ttfWitnessDAG.toDigraph) hDAG.irrefl).1
    rw [← hcardP]
    rw [isISModularPartition_iff] at hP
    obtain ⟨hblocks, _, hcov⟩ := hP
    have hex_blk : ∀ v : Fin ttfWitnessDAG.numVertices, ∃ X ∈ P, v ∈ X := fun v => by
      have hv : v ∈ P.biUnion id := hcov.symm ▸ Finset.mem_univ v
      simpa [Finset.mem_biUnion] using hv
    obtain ⟨X0, hX0, hv0⟩ := hex_blk v0
    obtain ⟨X1, hX1, hv1⟩ := hex_blk v1
    obtain ⟨X2, hX2, hv2⟩ := hex_blk v2
    obtain ⟨X3, hX3, hv3⟩ := hex_blk v3
    obtain ⟨X5, hX5, hv5⟩ := hex_blk v5
    have hnot_ft : ∀ {a b : Fin ttfWitnessDAG.numVertices},
        ¬ FalseTwin ttfWitnessDAG.toDigraph a b →
        ∀ {Xa Xb}, Xa ∈ P → a ∈ Xa → Xb ∈ P → b ∈ Xb → Xa ≠ Xb := by
      intro a b hnft Xa Xb hXa ha hXb hb heq
      subst heq
      exact hnft (falseTwin_of_mem_isIndepSetModule (hblocks Xa hXa) ha hb)
    have hft_false : ∀ a b : Fin ttfWitnessDAG.numVertices,
        (∃ z : Fin ttfWitnessDAG.numVertices,
          (ttfWitnessDAG.toDigraph.Adj z a ∧ ¬ ttfWitnessDAG.toDigraph.Adj z b) ∨
          (ttfWitnessDAG.toDigraph.Adj a z ∧ ¬ ttfWitnessDAG.toDigraph.Adj b z)) →
        ¬ FalseTwin ttfWitnessDAG.toDigraph a b := by
      rintro a b ⟨z, ⟨hza, hnzb⟩ | ⟨haz, hnbz⟩⟩ hft
      · exact hnzb ((falseTwin_iff.mp hft).1 z |>.mp hza)
      · exact hnbz ((falseTwin_iff.mp hft).2 z |>.mp haz)
    have h01_ne : X0 ≠ X1 := hnot_ft (hft_false v0 v1 ⟨v1, Or.inr ⟨h01, hDAG.irrefl v1⟩⟩)
      hX0 hv0 hX1 hv1
    have h02_ne : X0 ≠ X2 := hnot_ft (hft_false v0 v2 ⟨v1, Or.inr ⟨h01, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v2, v1]⟩⟩) hX0 hv0 hX2 hv2
    have h03_ne : X0 ≠ X3 := hnot_ft (hft_false v0 v3 ⟨v1, Or.inr ⟨h01, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v3, v1]⟩⟩) hX0 hv0 hX3 hv3
    have h05_ne : X0 ≠ X5 := hnot_ft (hft_false v0 v5 ⟨v1, Or.inr ⟨h01, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v5, v1]⟩⟩) hX0 hv0 hX5 hv5
    have h12_ne : X1 ≠ X2 := hnot_ft (hft_false v1 v2 ⟨v2, Or.inr ⟨h12, hDAG.irrefl v2⟩⟩)
      hX1 hv1 hX2 hv2
    have h13_ne : X1 ≠ X3 := hnot_ft (hft_false v1 v3 ⟨v2, Or.inr ⟨h12, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v3, v2]⟩⟩) hX1 hv1 hX3 hv3
    have h15_ne : X1 ≠ X5 := hnot_ft (hft_false v1 v5 ⟨v2, Or.inr ⟨h12, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v5, v2]⟩⟩) hX1 hv1 hX5 hv5
    have h23_ne : X2 ≠ X3 := hnot_ft (hft_false v2 v3 ⟨v1, Or.inl ⟨h12, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v1, v3]⟩⟩) hX2 hv2 hX3 hv3
    have h25_ne : X2 ≠ X5 := hnot_ft (hft_false v2 v5 ⟨v1, Or.inl ⟨h12, by
      rw [adj_iff_mem_arcs]; simp [ttfWitnessDAG, v1, v5]⟩⟩) hX2 hv2 hX5 hv5
    have h35_ne : X3 ≠ X5 := hnot_ft (hft_false v3 v5 ⟨v5, Or.inr ⟨h35, hDAG.irrefl v5⟩⟩)
      hX3 hv3 hX5 hv5
    have hsub : ({X0, X1, X2, X3, X5} : Finset (Finset (Fin ttfWitnessDAG.numVertices))) ⊆ P := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard5 : ({X0, X1, X2, X3, X5} :
        Finset (Finset (Fin ttfWitnessDAG.numVertices))).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02_ne, h03_ne, h05_ne]),
        Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne, h15_ne]),
        Finset.card_insert_of_notMem (by simp [h23_ne, h25_ne]),
        Finset.card_insert_of_notMem (by simp [h35_ne]),
        Finset.card_singleton]
    exact hcard5 ▸ Finset.card_le_card hsub
  have hminI : minISModuleCount ttfWitnessDAG.toDigraph = 5 := le_antisymm hminI_le hminI_ge
  refine ⟨hDAG, httf, hminP, hminI, fun P₁ P₂ hP₁ hP₂ hc₁ hc₂ => ?_⟩
  exact unique_minPathISModularPartition_of_transitiveTriangleFree hDAG httf hP₁ hP₂
    (hc₁.trans hminP.symm) (hc₂.trans hminP.symm)

/-! ### Theorems 10 & 11 Witness (Complete Bipartite Orientation with 2 IS-Modules) -/

/-- Four-vertex complete bipartite DAG (`{0, 1} → {2, 3}`), partitioned into 2 independent-set
modules. -/
def completeBipWitnessDAG : DigraphRep := ⟨4, [(0, 2), (0, 3), (1, 2), (1, 3)]⟩

/-- Theorems 10 and 11 joint witness: `completeBipWitnessDAG` is a 4-vertex DAG with exactly 2
independent-set modules and 2 path/IS modules, yielding a YES instance at `(k = 2, δ = 1)` and a
NO instance at `(k = 2, δ = 0)`. -/
theorem completeBipWitness_spec :
    IsDAG completeBipWitnessDAG.toDigraph ∧
    minISModuleCount completeBipWitnessDAG.toDigraph = 2 ∧
    minPathISModuleCount completeBipWitnessDAG.toDigraph = 2 ∧
    (⟨completeBipWitnessDAG, 2, 1⟩ : MinMaxInstance) ∈ MinMaxProblem ∧
    (⟨completeBipWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxProblem := by
  have hDAG : IsDAG completeBipWitnessDAG.toDigraph :=
    isDAG_of_arcs_lt completeBipWitnessDAG (by simp [completeBipWitnessDAG])
  let v0 : Fin completeBipWitnessDAG.numVertices := ⟨0, by decide⟩
  let v1 : Fin completeBipWitnessDAG.numVertices := ⟨1, by decide⟩
  let v2 : Fin completeBipWitnessDAG.numVertices := ⟨2, by decide⟩
  let v3 : Fin completeBipWitnessDAG.numVertices := ⟨3, by decide⟩
  have h02 : completeBipWitnessDAG.toDigraph.Adj v0 v2 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [completeBipWitnessDAG, v0, v2])
  have h03 : completeBipWitnessDAG.toDigraph.Adj v0 v3 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [completeBipWitnessDAG, v0, v3])
  have h12 : completeBipWitnessDAG.toDigraph.Adj v1 v2 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [completeBipWitnessDAG, v1, v2])
  have h13 : completeBipWitnessDAG.toDigraph.Adj v1 v3 :=
    (adj_iff_mem_arcs _ _ _).mpr (by simp [completeBipWitnessDAG, v1, v3])
  have hP2 : IsISModularPartition completeBipWitnessDAG.toDigraph {{v0, v1}, {v2, v3}} := by
    rw [isISModularPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · rw [isIndepSetModule_iff, isModule_iff, isIndepSet_iff]
        refine ⟨by simp, ?_, ?_⟩
        · intro x hx y hy z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
          push Not at hz
          rw [adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs]
          fin_cases z <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [completeBipWitnessDAG, v0, v1] at hz ⊢
        · intro x hx y hy
          rw [adj_iff_mem_arcs]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [completeBipWitnessDAG, v0, v1]
      · rw [isIndepSetModule_iff, isModule_iff, isIndepSet_iff]
        refine ⟨by simp, ?_, ?_⟩
        · intro x hx y hy z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
          push Not at hz
          rw [adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs, adj_iff_mem_arcs]
          fin_cases z <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [completeBipWitnessDAG, v2, v3] at hz ⊢
        · intro x hx y hy
          rw [adj_iff_mem_arcs]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [completeBipWitnessDAG, v2, v3]
    · intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · ext v; fin_cases v <;> simp [v0, v1, v2, v3]
  have hminI_le : minISModuleCount completeBipWitnessDAG.toDigraph ≤ 2 := by
    have hle := (minISModuleCount_spec (G := completeBipWitnessDAG.toDigraph) hDAG.irrefl).2 _ hP2
    have hc : ({{v0, v1}, {v2, v3}} :
        Finset (Finset (Fin completeBipWitnessDAG.numVertices))).card = 2 := by decide
    omega
  have hminP_ge : 2 ≤ minPathISModuleCount completeBipWitnessDAG.toDigraph := by
    obtain ⟨P, hP, hcardP⟩ :=
      (minPathISModuleCount_spec (G := completeBipWitnessDAG.toDigraph) hDAG.irrefl).1
    rw [← hcardP]
    rw [isPathOrISModularPartition_iff] at hP
    obtain ⟨hblocks, _, hcov⟩ := hP
    by_contra hlt
    have hle1 : P.card ≤ 1 := by omega
    have hne_empty : P.Nonempty := by
      have hv0 : v0 ∈ P.biUnion id := hcov.symm ▸ Finset.mem_univ v0
      obtain ⟨X, hX, _⟩ := Finset.mem_biUnion.mp hv0
      exact ⟨X, hX⟩
    have hc1 : P.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne_empty)
    obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp hc1
    have hX_univ : X = Finset.univ := by simpa using hcov
    subst hX_univ
    rcases (hblocks Finset.univ (Finset.mem_singleton_self _)).2 with hp | hi
    · exact no_univ_pathModule_of_two_sources (by decide : v0 ≠ v1)
        (isSource_of_not_target completeBipWitnessDAG v0 (by simp [completeBipWitnessDAG, v0]))
        (isSource_of_not_target completeBipWitnessDAG v1 (by simp [completeBipWitnessDAG, v1])) hp
    · exact (isIndepSet_iff.mp (isIndepSetModule_iff.mp hi).2.2)
        v0 (Finset.mem_univ _) v2 (Finset.mem_univ _) h02
  have hle_PI := minPathISModuleCount_le_minISModuleCount
    (G := completeBipWitnessDAG.toDigraph) hDAG.irrefl
  have hminI : minISModuleCount completeBipWitnessDAG.toDigraph = 2 := by omega
  have hminP : minPathISModuleCount completeBipWitnessDAG.toDigraph = 2 := by omega
  have hfeas1 : MinMaxFeasible completeBipWitnessDAG.toDigraph 2 1 := by
    refine minMaxFeasible_two_of_sets completeBipWitnessDAG 1 {v0} {v1} (by decide) ?_ ?_
    · have hc := card_dominatedSet_ge_of_subset completeBipWitnessDAG (B := {v0})
          (T := {v0, v2, v3}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨v0, by simp, reaches_refl _ _⟩
        · exact ⟨v0, by simp, reaches_single h02⟩
        · exact ⟨v0, by simp, reaches_single h03⟩)
      have hcard : ({v0, v2, v3} :
          Finset (Fin completeBipWitnessDAG.numVertices)).card = 3 := by decide
      have h3 : 3 ≤ (dominatedSet completeBipWitnessDAG.toDigraph {v0}).card := hcard ▸ hc
      dsimp only [completeBipWitnessDAG] at h3 ⊢; omega
    · have hc := card_dominatedSet_ge_of_subset completeBipWitnessDAG (B := {v1})
          (T := {v1, v2, v3}) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨v1, by simp, reaches_refl _ _⟩
        · exact ⟨v1, by simp, reaches_single h12⟩
        · exact ⟨v1, by simp, reaches_single h13⟩)
      have hcard : ({v1, v2, v3} :
          Finset (Fin completeBipWitnessDAG.numVertices)).card = 3 := by decide
      have h3 : 3 ≤ (dominatedSet completeBipWitnessDAG.toDigraph {v1}).card := hcard ▸ hc
      dsimp only [completeBipWitnessDAG] at h3 ⊢; omega
  have hno0 : (⟨completeBipWitnessDAG, 2, 0⟩ : MinMaxInstance) ∉ MinMaxProblem := fun h =>
    not_minMaxFeasible_zero_of_source completeBipWitnessDAG (le_refl 2) v0
      (isSource_of_not_target completeBipWitnessDAG v0 (by simp [completeBipWitnessDAG, v0]))
      (mem_minMaxProblem_iff.mp h).2
  exact ⟨hDAG, hminI, hminP, mem_minMaxProblem_iff.mpr ⟨hDAG, hfeas1⟩, hno0⟩

/-! ### Lenstra Fixed-Dimension ILP Engine Witnesses -/

/-- Concrete bounded feasible 2-variable ILP: `0 ≤ x ≤ 3`, `0 ≤ y ≤ 3`, `2x + 3y ≤ 7`,
`x + y ≥ 2`. -/
def lenstraFeasibleWitness : IntLinearSystem :=
  ⟨2, [([1, 0], 3), ([-1, 0], 0), ([0, 1], 3), ([0, -1], 0), ([2, 3], 7), ([-1, -1], -2)]⟩

/-- Concrete bounded infeasible 1-variable ILP: `0 ≤ x ≤ 1` and `2x = 1`. -/
def lenstraInfeasibleWitness : IntLinearSystem :=
  ⟨1, [([1], 1), ([-1], 0), ([2], 1), ([-2], -1)]⟩

/-- Joint witness for the Lenstra ILP engine (feasible case): `lenstraFeasibleWitness` is both
LP-bounded and integer-feasible (witnessed by `(1, 1)`). -/
theorem lenstraFeasibleWitness_spec :
    IsBoundedLP lenstraFeasibleWitness ∧ ILPFeasible lenstraFeasibleWitness := by
  constructor
  · rw [isBoundedLP_iff]
    refine ⟨3, fun x hx j => ?_⟩
    rw [inPolyhedron_iff] at hx
    have h0u := hx ([1, 0], 3) (by simp [lenstraFeasibleWitness])
    have h0l := hx ([-1, 0], 0) (by simp [lenstraFeasibleWitness])
    have h1u := hx ([0, 1], 3) (by simp [lenstraFeasibleWitness])
    have h1l := hx ([0, -1], 0) (by simp [lenstraFeasibleWitness])
    change (∑ i : Fin 2, (([1, 0] : List ℤ).getD i.val 0 : ℝ) * x i) ≤ (3 : ℤ) at h0u
    change (∑ i : Fin 2, (([-1, 0] : List ℤ).getD i.val 0 : ℝ) * x i) ≤ (0 : ℤ) at h0l
    change (∑ i : Fin 2, (([0, 1] : List ℤ).getD i.val 0 : ℝ) * x i) ≤ (3 : ℤ) at h1u
    change (∑ i : Fin 2, (([0, -1] : List ℤ).getD i.val 0 : ℝ) * x i) ≤ (0 : ℤ) at h1l
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Int.cast_one,
      Int.cast_neg, Int.cast_zero, Int.cast_ofNat, one_mul, neg_mul, zero_mul, add_zero,
      zero_add] at h0u h0l h1u h1l
    have h0u' : x ⟨0, by decide⟩ ≤ 3 := h0u
    have h0l' : -x ⟨0, by decide⟩ ≤ 0 := h0l
    have h1u' : x ⟨1, by decide⟩ ≤ 3 := h1u
    have h1l' : -x ⟨1, by decide⟩ ≤ 0 := h1l
    fin_cases j
    · dsimp only; rw [abs_le]; constructor <;> linarith
    · dsimp only; rw [abs_le]; constructor <;> linarith
  · rw [ilpFeasible_iff]
    refine ⟨fun _ => 1, fun r hr => ?_⟩
    simp only [lenstraFeasibleWitness, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      change (∑ i : Fin 2, _) ≤ _ <;> simp [Fin.sum_univ_two]

/-- Joint witness for the Lenstra ILP engine (infeasible case): `lenstraInfeasibleWitness` is
LP-bounded (`0 ≤ x ≤ 1`) yet integer-infeasible (`2x = 1` has no integer solution). -/
theorem lenstraInfeasibleWitness_spec :
    IsBoundedLP lenstraInfeasibleWitness ∧ ¬ ILPFeasible lenstraInfeasibleWitness := by
  constructor
  · rw [isBoundedLP_iff]
    refine ⟨1, fun x hx j => ?_⟩
    rw [inPolyhedron_iff] at hx
    have h0u := hx ([1], 1) (by simp [lenstraInfeasibleWitness])
    have h0l := hx ([-1], 0) (by simp [lenstraInfeasibleWitness])
    change (∑ i : Fin 1, (([1] : List ℤ).getD i.val 0 : ℝ) * x i) ≤ (1 : ℤ) at h0u
    change (∑ i : Fin 1, (([-1] : List ℤ).getD i.val 0 : ℝ) * x i) ≤ (0 : ℤ) at h0l
    simp only [Fin.sum_univ_one, Fin.val_zero, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, Int.cast_one, Int.cast_neg, Int.cast_zero,
      one_mul, neg_mul] at h0u h0l
    have h0u' : x ⟨0, by decide⟩ ≤ 1 := h0u
    have h0l' : -x ⟨0, by decide⟩ ≤ 0 := h0l
    fin_cases j
    dsimp only; rw [abs_le]; constructor <;> linarith
  · rw [ilpFeasible_iff]
    rintro ⟨x, hx⟩
    have hu := hx ([2], 1) (by simp [lenstraInfeasibleWitness])
    have hl := hx ([-2], -1) (by simp [lenstraInfeasibleWitness])
    change (∑ i : Fin 1, ([2] : List ℤ).getD i.val 0 * x i) ≤ 1 at hu
    change (∑ i : Fin 1, ([-2] : List ℤ).getD i.val 0 * x i) ≤ -1 at hl
    simp only [Fin.sum_univ_one, Fin.val_zero, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some] at hu hl
    omega

end

end Papers.arxiv_2312_01804

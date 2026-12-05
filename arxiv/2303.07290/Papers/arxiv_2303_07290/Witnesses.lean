module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.Defs
public import Papers.arxiv_2303_07290.Lattice
public import Papers.arxiv_2303_07290.Submodularity
public import Papers.arxiv_2303_07290.SumCovAlgo
public import Papers.arxiv_2303_07290.DisjointCuts
public import Papers.arxiv_2303_07290.DisjointMaxFlowProg
public import Papers.arxiv_2303_07290.DisjointPathGraphProg
public import Papers.arxiv_2303_07290.HardnessDefs
public import Papers.arxiv_2303_07290.HardnessBalanced
public import Papers.arxiv_2303_07290.HardnessTwoFixed
public import Papers.arxiv_2303_07290.HardnessMinDMC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Unconditional, non-degenerate ground witnesses verifying joint satisfiability and non-vacuity of
all custom structures, predicates, algorithmic preconditions, and NP-hard decision languages in
the formalization of Mark de Berg, Andrés López Martínez, and Frits Spieksma,
*"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.witnessDigraph`: a 6-vertex, 7-arc digraph (`s = 0`, `t = 5`) with
  `minCutSize = 2`, a non-empty non-path arc set `{(3, 2)}`, 3 pairwise-disjoint minimum `s`–`t`
  cuts, and incomparable minimum `s`–`t` cuts.
* `Papers.arxiv_2303_07290.witnessSTPathGraph`: a non-degenerate `STPathGraph (Fin 6)` of
  height `2` with non-empty non-path arc set.
* `Papers.arxiv_2303_07290.witnessYesBip` / `Papers.arxiv_2303_07290.witnessNoBip`: matched
  bipartite graphs on 4 + 4 vertices separating YES and NO instances of `MatchedMinCVCB`,
  `BalancedMinVCMB`, `BipartiteTwoFixed3DMC`, `Min3DMC`, and `MinKDMC`.

## Main results

* `Papers.arxiv_2303_07290.witnessDigraph_minCutSize`: `minCutSize witnessDigraph 0 5 = 2`.
* `Papers.arxiv_2303_07290.witnessMinCuts_disjoint_and_incomparable`: exhibits 3 pairwise-disjoint
  ordered minimum cuts (`dSum = 12`, `dCov = 6`, `dMin = 4`) and 2 incomparable minimum cuts.
* `Papers.arxiv_2303_07290.witnessWordRAM_instantiation`: jointly instantiates the uniform
  Word-RAM theorems (`theorem_1_sum_cov_strongly_poly`, `lemma_4_10_stPathGraphConstruction`,
  `corollary_4_11_disjointGeneral`, `theorem_1_2_disjoint_min_cuts`) on `witnessDigraph` at
  word width `w = 24`.
* `Papers.arxiv_2303_07290.witnessHardness_yes_and_no`: simultaneously exhibits non-degenerate
  YES and NO instances for all Section 5 decision languages.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.WordRAM

/-! ### Part 1: Non-Degenerate Digraph, Cut Lattice, and `STPathGraph` Witness -/

/-- Explicit arc set of `witnessDigraph`: two 3-arc `0`–`5` dipaths `0 → 1 → 3 → 5` and
`0 → 2 → 4 → 5` together with the constraining non-path cross-arc `3 → 2`. -/
@[expose] def witnessArcs : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 3), (3, 5), (0, 2), (2, 4), (4, 5), (3, 2)}

/-- Concrete 6-vertex, 7-arc digraph with `s = 0`, `t = 5`, `minCutSize = 2`, 3 pairwise-disjoint
minimum cuts, incomparable minimum cuts, and non-empty non-path arc set `{(3, 2)}`. -/
@[expose] def witnessDigraph : Digraph (Fin 6) where
  Adj u v := (u, v) ∈ witnessArcs

instance instDecidableRelWitnessDigraph : DecidableRel witnessDigraph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ witnessArcs))

private theorem witness_path_hit {X : Finset (Fin 6 × Fin 6)}
    (hX : IsSTCut witnessDigraph 0 5 X) {a b : Fin 6}
    (ha : witnessDigraph.Adj 0 a) (hab : witnessDigraph.Adj a b) (hb : witnessDigraph.Adj b 5) :
    (0, a) ∈ X ∨ (a, b) ∈ X ∨ (b, 5) ∈ X := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have hr1 : Relation.ReflTransGen
      (fun u v => witnessDigraph.Adj u v ∧ (u, v) ∉ X) 0 a :=
    Relation.ReflTransGen.single ⟨ha, h1⟩
  have hr2 : Relation.ReflTransGen
      (fun u v => witnessDigraph.Adj u v ∧ (u, v) ∉ X) 0 b :=
    hr1.tail ⟨hab, h2⟩
  have hr3 : Relation.ReflTransGen
      (fun u v => witnessDigraph.Adj u v ∧ (u, v) ∉ X) 0 5 :=
    hr2.tail ⟨hb, h3⟩
  exact not_mem_reachSet_of_isSTCut hX (mem_reachSet.mpr hr3)

/-- `witnessDigraph` has minimum `0`–`5` cut size exactly `2`. -/
theorem witnessDigraph_minCutSize : minCutSize witnessDigraph 0 5 = 2 := by
  have hle : minCutSize witnessDigraph 0 5 ≤ 2 := by
    have hcut : IsSTCut witnessDigraph 0 5 (witnessDigraph.outArcs {0}) :=
      isSTCut_outArcs witnessDigraph (by decide) (by decide)
    have h1 := minCutSize_le_card hcut
    have hcard : (witnessDigraph.outArcs {0}).card = 2 := by decide
    omega
  have hge : 2 ≤ minCutSize witnessDigraph 0 5 := by
    obtain ⟨X, hX⟩ := exists_isMinSTCut witnessDigraph (by decide : (0 : Fin 6) ≠ 5)
    rw [← hX.card_eq_minCutSize]
    have hp1 := witness_path_hit hX.isSTCut (a := 1) (b := 3) (by decide) (by decide) (by decide)
    have hp2 := witness_path_hit hX.isSTCut (a := 2) (b := 4) (by decide) (by decide) (by decide)
    obtain ⟨e1, he1_in, he1_X⟩ : ∃ e1 ∈ ({(0, 1), (1, 3), (3, 5)} : Finset (Fin 6 × Fin 6)),
        e1 ∈ X := by
      rcases hp1 with h | h | h
      · exact ⟨(0, 1), by decide, h⟩
      · exact ⟨(1, 3), by decide, h⟩
      · exact ⟨(3, 5), by decide, h⟩
    obtain ⟨e2, he2_in, he2_X⟩ : ∃ e2 ∈ ({(0, 2), (2, 4), (4, 5)} : Finset (Fin 6 × Fin 6)),
        e2 ∈ X := by
      rcases hp2 with h | h | h
      · exact ⟨(0, 2), by decide, h⟩
      · exact ⟨(2, 4), by decide, h⟩
      · exact ⟨(4, 5), by decide, h⟩
    have hne : e1 ≠ e2 := by
      intro heq
      subst heq
      have hdisj : Disjoint ({(0, 1), (1, 3), (3, 5)} : Finset (Fin 6 × Fin 6))
          {(0, 2), (2, 4), (4, 5)} := by decide
      exact Finset.disjoint_left.mp hdisj he1_in he2_in
    have hsub : ({e1, e2} : Finset (Fin 6 × Fin 6)) ⊆ X := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | h2
      · exact he1_X
      · exact (Finset.mem_singleton.mp h2) ▸ he2_X
    have h2 : ({e1, e2} : Finset (Fin 6 × Fin 6)).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  omega

private theorem witness_isMinCut_outArcs (S : Finset (Fin 6))
    (h0 : (0 : Fin 6) ∈ S) (h5 : (5 : Fin 6) ∉ S)
    (hcard : (witnessDigraph.outArcs S).card = 2) :
    IsMinSTCut witnessDigraph 0 5 (witnessDigraph.outArcs S) :=
  isMinSTCut_iff_card_eq.mpr ⟨isSTCut_outArcs witnessDigraph h0 h5, by
    rw [witnessDigraph_minCutSize, hcard]⟩

/-- The 2 arc-disjoint `0`–`5` dipaths `[0, 1, 3, 5]` and `[0, 2, 4, 5]` of `witnessDigraph`. -/
def witnessPaths : Fin (minCutSize witnessDigraph 0 5) → List (Fin 6) :=
  fun i => if i.1 = 0 then [0, 1, 3, 5] else [0, 2, 4, 5]

private theorem witnessPaths_isDipath (i : Fin (minCutSize witnessDigraph 0 5)) :
    witnessDigraph.IsDipath 0 5 (witnessPaths i) := by
  unfold witnessPaths
  split_ifs with h0
  · refine ⟨by decide, rfl, rfl, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]; decide
  · refine ⟨by decide, rfl, rfl, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]; decide

private theorem witnessPaths_arcDisjoint : Digraph.ArcDisjoint witnessPaths := by
  intro i j hij e hei hej
  have hi : i.1 < 2 := by rw [← witnessDigraph_minCutSize]; exact i.2
  have hj : j.1 < 2 := by rw [← witnessDigraph_minCutSize]; exact j.2
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  unfold witnessPaths at hei hej
  by_cases hi0 : i.1 = 0
  · have hj0 : j.1 ≠ 0 := by omega
    rw [ite_eq_left hi0] at hei; rw [ite_eq_right hj0] at hej
    have : e ∈ ([0, 1, 3, 5] : List (Fin 6)).zip [1, 3, 5] ∧
        e ∈ ([0, 2, 4, 5] : List (Fin 6)).zip [2, 4, 5] := ⟨hei, hej⟩
    rcases e with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp at this
  · have hj0 : j.1 = 0 := by omega
    rw [ite_eq_right hi0] at hei; rw [ite_eq_left hj0] at hej
    have : e ∈ ([0, 2, 4, 5] : List (Fin 6)).zip [2, 4, 5] ∧
        e ∈ ([0, 1, 3, 5] : List (Fin 6)).zip [1, 3, 5] := ⟨hei, hej⟩
    rcases e with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp at this

/-- Non-degenerate `STPathGraph (Fin 6)` of height `2` with non-empty non-path arc set. -/
def witnessSTPathGraph : STPathGraph (Fin 6) where
  graph := witnessDigraph
  decAdj := instDecidableRelWitnessDigraph
  s := 0
  t := 5
  hst := by decide
  paths := witnessPaths
  isDipath := witnessPaths_isDipath
  arcDisjoint := witnessPaths_arcDisjoint
  covers v := by
    have h0 : 0 < minCutSize witnessDigraph 0 5 := by rw [witnessDigraph_minCutSize]; omega
    have h1 : 1 < minCutSize witnessDigraph 0 5 := by rw [witnessDigraph_minCutSize]; omega
    fin_cases v
    · exact ⟨⟨0, h0⟩, by simp [witnessPaths]⟩
    · exact ⟨⟨0, h0⟩, by simp [witnessPaths]⟩
    · exact ⟨⟨1, h1⟩, by simp [witnessPaths]⟩
    · exact ⟨⟨0, h0⟩, by simp [witnessPaths]⟩
    · exact ⟨⟨1, h1⟩, by simp [witnessPaths]⟩
    · exact ⟨⟨0, h0⟩, by simp [witnessPaths]⟩

/-- The non-path arc `(3, 2)` lies outside `pathArcSet witnessPaths` and inside
`(augmentedPathGraph witnessDigraph witnessPaths).nonPathArcs`. -/
theorem witnessPathGraph_nonPathArc_mem :
    ((3 : Fin 6), (2 : Fin 6)) ∈ arcSet witnessDigraph \ pathArcSet witnessPaths ∧
    ((3 : Fin 6), (2 : Fin 6)) ∈
      (augmentedPathGraph witnessDigraph witnessPaths).nonPathArcs := by
  have hnotP : ((3 : Fin 6), (2 : Fin 6)) ∉ pathArcSet witnessPaths := by
    rw [mem_pathArcSet]
    rintro ⟨i, hi⟩
    unfold witnessPaths at hi
    split_ifs at hi <;> simp at hi
  constructor
  · exact Finset.mem_sdiff.mpr ⟨mem_arcSet.mpr (by decide), hnotP⟩
  · rw [mem_augmentedPathGraph_nonPathArcs]
    refine ⟨mem_pathVertSet.mpr (witnessSTPathGraph.covers 3),
      mem_pathVertSet.mpr (witnessSTPathGraph.covers 2), Or.inl ⟨by decide, hnotP⟩⟩

/-- `witnessDigraph` simultaneously admits 3 pairwise-disjoint strictly ordered minimum `0`–`5`
cuts (`dSum = 12`, `dCov = 6`, `dMin = 4`) and 2 incomparable minimum `0`–`5` cuts (witnessing a
non-chain distributive lattice `MinCut`). -/
theorem witnessMinCuts_disjoint_and_incomparable :
    ∃ (C : OrderedMinCutTuple witnessDigraph 0 5 3) (Y₁ Y₂ : MinCut witnessDigraph 0 5),
      (Pairwise fun i j : Fin 3 => Disjoint (C.cuts i).edges (C.cuts j).edges) ∧
      dSum (fun i => (C.cuts i).edges) = 12 ∧
      dCov (fun i => (C.cuts i).edges) = 6 ∧
      dMin (fun i => (C.cuts i).edges) = 4 ∧
      ¬ (Y₁ ≤ Y₂) ∧ ¬ (Y₂ ≤ Y₁) := by
  let X₀ : MinCut witnessDigraph 0 5 :=
    ⟨witnessDigraph.outArcs {0}, witness_isMinCut_outArcs {0} (by decide) (by decide) (by decide)⟩
  let X₁ : MinCut witnessDigraph 0 5 :=
    ⟨witnessDigraph.outArcs {0, 1, 2},
      witness_isMinCut_outArcs {0, 1, 2} (by decide) (by decide) (by decide)⟩
  let X₂ : MinCut witnessDigraph 0 5 :=
    ⟨witnessDigraph.outArcs {0, 1, 2, 3, 4},
      witness_isMinCut_outArcs {0, 1, 2, 3, 4} (by decide) (by decide) (by decide)⟩
  let Y₁ : MinCut witnessDigraph 0 5 :=
    ⟨witnessDigraph.outArcs {0, 1},
      witness_isMinCut_outArcs {0, 1} (by decide) (by decide) (by decide)⟩
  let Y₂ : MinCut witnessDigraph 0 5 :=
    ⟨witnessDigraph.outArcs {0, 2},
      witness_isMinCut_outArcs {0, 2} (by decide) (by decide) (by decide)⟩
  have hR0 : reachSet witnessDigraph X₀.edges 0 = {0} := by
    apply Finset.Subset.antisymm (reachSet_outArcs_subset witnessDigraph (by decide))
    intro v hv; rw [Finset.mem_singleton.mp hv]; exact self_mem_reachSet _ _ _
  have hR1 : reachSet witnessDigraph X₁.edges 0 = {0, 1, 2} := by
    apply Finset.Subset.antisymm (reachSet_outArcs_subset witnessDigraph (by decide))
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact self_mem_reachSet _ _ _
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact mem_reachSet.mpr (Relation.ReflTransGen.single ⟨by decide, by decide⟩)
      · rw [Finset.mem_singleton.mp hv2]
        exact mem_reachSet.mpr (Relation.ReflTransGen.single ⟨by decide, by decide⟩)
  have hR2 : reachSet witnessDigraph X₂.edges 0 = {0, 1, 2, 3, 4} := by
    apply Finset.Subset.antisymm (reachSet_outArcs_subset witnessDigraph (by decide))
    intro v hv
    have hr1 : Relation.ReflTransGen (fun a b => witnessDigraph.Adj a b ∧ (a, b) ∉ X₂.edges) 0 1 :=
      Relation.ReflTransGen.single ⟨by decide, by decide⟩
    have hr2 : Relation.ReflTransGen (fun a b => witnessDigraph.Adj a b ∧ (a, b) ∉ X₂.edges) 0 2 :=
      Relation.ReflTransGen.single ⟨by decide, by decide⟩
    have hr3 : Relation.ReflTransGen (fun a b => witnessDigraph.Adj a b ∧ (a, b) ∉ X₂.edges) 0 3 :=
      hr1.tail ⟨by decide, by decide⟩
    have hr4 : Relation.ReflTransGen (fun a b => witnessDigraph.Adj a b ∧ (a, b) ∉ X₂.edges) 0 4 :=
      hr2.tail ⟨by decide, by decide⟩
    fin_cases v
    · exact self_mem_reachSet _ _ _
    · exact mem_reachSet.mpr hr1
    · exact mem_reachSet.mpr hr2
    · exact mem_reachSet.mpr hr3
    · exact mem_reachSet.mpr hr4
    · exfalso; exact absurd hv (by decide)
  have h01 : X₀ ≤ X₁ := by
    rw [minCut_le_iff_reachSet_subset, hR0, hR1]; decide
  have h12 : X₁ ≤ X₂ := by
    rw [minCut_le_iff_reachSet_subset, hR1, hR2]; decide
  let cuts : Fin 3 → MinCut witnessDigraph 0 5 := ![X₀, X₁, X₂]
  have hmono : Monotone cuts := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h01
    · exact h01.trans h12
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact h12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hdisj : Pairwise fun i j : Fin 3 => Disjoint (cuts i).edges (cuts j).edges := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp only [cuts, Matrix.cons_val_zero, Matrix.cons_val_one, X₀, X₁]; decide
    · dsimp only [cuts, Matrix.cons_val_zero, Matrix.cons_val_two, X₀, X₂]; decide
    · dsimp only [cuts, Matrix.cons_val_zero, Matrix.cons_val_one, X₀, X₁]; decide
    · exact absurd rfl hij
    · dsimp only [cuts, Matrix.cons_val_one, Matrix.cons_val_two, X₁, X₂]; decide
    · dsimp only [cuts, Matrix.cons_val_zero, Matrix.cons_val_two, X₀, X₂]; decide
    · dsimp only [cuts, Matrix.cons_val_one, Matrix.cons_val_two, X₁, X₂]; decide
    · exact absurd rfl hij
  have hcard : ∀ i : Fin 3, (cuts i).edges.card = 2 := fun i => by
    rw [(cuts i).isMin.card_eq_minCutSize, witnessDigraph_minCutSize]
  have hinter0 : ∀ i j : Fin 3, i ≠ j → ((cuts i).edges ∩ (cuts j).edges).card = 0 :=
    fun i j hij => Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hdisj hij))
  have hdSumHat : dSumHat (fun i => (cuts i).edges) = 0 := by
    rw [← sum_inter_card_eq_dSumHat]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact hinter0 i j (ne_of_lt (Finset.mem_filter.mp hj).2)
  have hdSum : dSum (fun i => (cuts i).edges) = 12 := by
    have h := dSum_add_two_mul_dSumHat (C := fun i => (cuts i).edges) (lam := 2) hcard
    rw [hdSumHat] at h
    norm_num at h
    omega
  have hdCov : dCov (fun i => (cuts i).edges) = 6 := by
    rw [dCov_eq_card_edgeUnion]
    have hu : edgeUnion (fun i => (cuts i).edges) =
        witnessDigraph.outArcs {0} ∪ witnessDigraph.outArcs {0, 1, 2} ∪
          witnessDigraph.outArcs {0, 1, 2, 3, 4} := by
      ext e
      simp only [mem_edgeUnion, Finset.mem_union, Fin.exists_fin_succ, Fin.isValue,
        Fin.exists_fin_zero, or_false]
      dsimp only [cuts, X₀, X₁, X₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ]
      tauto
    rw [hu]; decide
  have hdMinHat : dMinHat (fun i => (cuts i).edges) = 0 :=
    Nat.eq_zero_of_le_zero (dMinHat_le_iff.mpr fun i j hij => by rw [hinter0 i j (ne_of_lt hij)])
  have hdMin : dMin (fun i => (cuts i).edges) = 4 := by
    have h := dMin_add_two_mul_dMinHat (C := fun i => (cuts i).edges) (lam := 2) (by decide) hcard
    rw [hdMinHat] at h; omega
  refine ⟨⟨cuts, hmono⟩, Y₁, Y₂, hdisj, hdSum, hdCov, hdMin, ?_, ?_⟩
  · intro hle
    rw [minCut_le_iff_reachSet_subset] at hle
    have h1_in : (1 : Fin 6) ∈ reachSet witnessDigraph Y₁.edges 0 :=
      mem_reachSet.mpr (Relation.ReflTransGen.single ⟨by decide, by decide⟩)
    have h1_out := reachSet_outArcs_subset witnessDigraph (S := ({0, 2} : Finset (Fin 6)))
      (by decide) (hle h1_in)
    exact absurd h1_out (by decide)
  · intro hle
    rw [minCut_le_iff_reachSet_subset] at hle
    have h2_in : (2 : Fin 6) ∈ reachSet witnessDigraph Y₂.edges 0 :=
      mem_reachSet.mpr (Relation.ReflTransGen.single ⟨by decide, by decide⟩)
    have h2_out := reachSet_outArcs_subset witnessDigraph (S := ({0, 1} : Finset (Fin 6)))
      (by decide) (hle h2_in)
    exact absurd h2_out (by decide)

/-- Joint non-degenerate Word-RAM instantiation on `witnessDigraph` (`n = 6, m = 7, λ = 2, k = 3`)
at word width `w = 24`, confirming concrete halting executions of `theorem_1_sum_cov_strongly_poly`,
`lemma_4_10_stPathGraphConstruction`, `corollary_4_11_disjointGeneral`, and
`theorem_1_2_disjoint_min_cuts` with `12 ≤ dSum`, `6 ≤ dCov`, and `3 ≤ ℓ`. -/
theorem witnessWordRAM_instantiation :
    (∃ (R C pc : ℕ) (prog : Program .exact R) (y : Data R) (steps res : ℕ),
      let S : Fin 3 → Finset (Fin 6) := fun i =>
        Finset.univ.filter fun v => y.mem (dmcCutAddr 6 3 i.1 v.1) < dmcN 6 3
      let X : Fin 3 → Finset (Fin 6 × Fin 6) := fun i => witnessDigraph.outArcs (S i)
      Runs 24 prog (State.init (encodeDMCInput witnessDigraph 0 5 3)) ⟨pc, y⟩ steps ∧
      step 24 prog ⟨pc, y⟩ = .halt res ∧
      steps + 1 ≤ C * (3 * 6 + 1) ^ 5 ∧
      (∀ i, IsMinSTCut witnessDigraph 0 5 (X i)) ∧
      12 ≤ dSum X) ∧
    (∃ (R C pc : ℕ) (prog : Program .exact R) (y : Data R) (steps res : ℕ),
      let S : Fin 3 → Finset (Fin 6) := fun i =>
        Finset.univ.filter fun v => y.mem (dmcCutAddr 6 3 i.1 v.1) < dmcN 6 3
      let X : Fin 3 → Finset (Fin 6 × Fin 6) := fun i => witnessDigraph.outArcs (S i)
      Runs 24 prog (State.init (encodeDMCInput witnessDigraph 0 5 3)) ⟨pc, y⟩ steps ∧
      step 24 prog ⟨pc, y⟩ = .halt res ∧
      steps + 1 ≤ C * (3 * 6 + 1) ^ 5 ∧
      (∀ i, IsMinSTCut witnessDigraph 0 5 (X i)) ∧
      6 ≤ dCov X) ∧
    (∃ (R C pc : ℕ) (prog : Program .exact R) (y : Data R) (steps scratchBase : ℕ),
      let c : PGCtx := ⟨6, (arcSet witnessDigraph).card, 0, 5, 0, scratchBase⟩
      let P : Fin (minCutSize witnessDigraph 0 5) → List (Fin 6) := fun i =>
        pgDecodePath 0 (pgPathOffBase c) (pgPathVertsBase c) y.mem i.1
      let H' : AugmentedPathGraph (Fin 6) :=
        { verts := pathVertSet P, s := 0, t := 5, height := minCutSize witnessDigraph 0 5,
          paths := P,
          nonPathArcs := pgDecodeNonPathArcs 0 (y.mem (pgNpCountAddr c))
            (pgNpSrcBase c) (pgNpDstBase c) y.mem }
      Runs 24 prog (State.init (encodeCSRDigraph witnessDigraph 0 5)) ⟨pc, y⟩ steps ∧
      step 24 prog ⟨pc, y⟩ = .halt 2 ∧
      steps + 1 ≤ C * (7 * (2 + 1) + 1) ∧
      H'.nonPathArcs.card ≤ 14 ∧
      ∀ X : Finset (Fin 6 × Fin 6), IsMinSTCut witnessDigraph 0 5 X ↔ H'.IsMinCut X) ∧
    (∃ (R C pc : ℕ) (prog : Program .exact R) (y : Data R) (steps ℓ : ℕ),
      Runs 24 prog (State.init (encodeCSRDigraph witnessDigraph 0 5)) ⟨pc, y⟩ steps ∧
      step 24 prog ⟨pc, y⟩ = .halt ℓ ∧
      3 ≤ ℓ ∧
      steps + 1 ≤ C * (7 * (2 + 1) + 1)) := by
  have harc : arcSet witnessDigraph = witnessArcs := by
    ext ⟨u, v⟩; rw [mem_arcSet]; rfl
  have hm : (arcSet witnessDigraph).card = 7 := by rw [harc]; decide
  have hst : (0 : Fin 6) ≠ 5 := by decide
  have hlam : minCutSize witnessDigraph 0 5 = 2 := witnessDigraph_minCutSize
  obtain ⟨C3, _, _, hdisj3, hdsum3, hdcov3, _, _, _⟩ := witnessMinCuts_disjoint_and_incomparable
  obtain ⟨⟨R1, C1, pc1, _, prog1, h1⟩, ⟨R2, C2, pc2, _, prog2, h2⟩⟩ :=
    theorem_1_sum_cov_strongly_poly
  have hw_dmc : Fits 24 (dmcWordBound 6 3) := by
    change dmcWordBound 6 3 < 2 ^ 24; decide
  obtain ⟨y1, st1, r1, hr1, hh1, hs1, hm1, hopt1⟩ := h1 witnessDigraph 0 5 24 hst (by decide) hw_dmc
  obtain ⟨y2, st2, r2, hr2, hh2, hs2, hm2, hopt2⟩ := h2 witnessDigraph 0 5 24 hst (by decide) hw_dmc
  obtain ⟨R3, C3', pc3, _, prog3, h3⟩ := lemma_4_10_stPathGraphConstruction
  have hw_pg : Fits 24 (pgWordBound 6 (arcSet witnessDigraph).card) := by
    rw [hm]; change pgWordBound 6 7 < 2 ^ 24; decide
  obtain ⟨y3, st3, sb3, hr3, hh3, hs3, _, _, hcard3, _, hsame3⟩ :=
    h3 witnessDigraph 0 5 24 hst hw_pg
  obtain ⟨R4, C4, pc4, _, prog4, h4⟩ := theorem_1_2_disjoint_min_cuts
  have hw_disj : Fits 24 (disjointWordBound 6 (arcSet witnessDigraph).card) := by
    rw [hm]; change disjointWordBound 6 7 < 2 ^ 24; decide
  obtain ⟨y4, st4, ℓ4, _, hr4, hh4, hs4, _, hmax4, _⟩ :=
    h4 witnessDigraph 0 5 24 hst (by omega) hw_disj
  refine ⟨⟨R1, C1, pc1, prog1, y1, st1, r1, hr1, hh1, hs1, hm1,
      by have := hopt1 C3.cuts; omega⟩,
    ⟨R2, C2, pc2, prog2, y2, st2, r2, hr2, hh2, hs2, hm2,
      by have := hopt2 C3.cuts; omega⟩,
    ⟨R3, C3', pc3, prog3, y3, st3, sb3, hr3, by rw [← hlam]; exact hh3,
      by rw [hm, hlam] at hs3; exact hs3,
      hcard3.trans (by rw [hm, hlam]), hsame3⟩,
    ⟨R4, C4, pc4, prog4, y4, st4, ℓ4, hr4, hh4, hmax4 3 C3.cuts hdisj3,
      by rw [hm, hlam] at hs4; exact hs4⟩⟩

/-! ### Part 2: Non-Degenerate YES and NO Witnesses for Section 5 Hardness Languages -/

/-- Matched 4 + 4 bipartite YES witness for `CanonicalMatchedBalancedMinVCMB` (admits balanced
minimum vertex cover `CA = {0, 2}`, `CB = {1, 3}`). -/
@[expose] def witnessYesBip : BipartiteGraph where
  leftVerts := [0, 1, 2, 3]
  rightVerts := [0, 1, 2, 3]
  edges := [(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (2, 3)]

/-- Matched 4 + 4 complete bipartite `K_{4,4}` NO witness for `BalancedMinVCMB` (its only minimum
vertex covers are `({0,1,2,3}, ∅)` and `(∅, {0,1,2,3})`, neither balanced). -/
@[expose] def witnessNoBip : BipartiteGraph where
  leftVerts := [0, 1, 2, 3]
  rightVerts := [0, 1, 2, 3]
  edges := (List.range 4).flatMap fun a => (List.range 4).map fun b => (a, b)

private theorem witnessYesBip_matched : witnessYesBip.HasPerfectMatching :=
  ⟨Equiv.refl _, fun a => by
    rcases a with ⟨x, hx⟩
    change (x, x) ∈ witnessYesBip.edges
    simp only [witnessYesBip, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide⟩

private theorem witnessNoBip_matched : witnessNoBip.HasPerfectMatching :=
  ⟨Equiv.refl _, fun a => by
    rcases a with ⟨x, hx⟩
    change (x, x) ∈ witnessNoBip.edges
    simp only [witnessNoBip, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide⟩

private theorem witnessYesBip_in_canonical : witnessYesBip ∈ CanonicalMatchedBalancedMinVCMB := by
  refine ⟨rfl, ?_, witnessYesBip_matched, {0, 2}, {1, 3}, ?_, by decide⟩
  · intro i hi
    rw [mem_normBipartiteEdges]
    refine ⟨hi, hi, ?_⟩
    have hx : (distinctList witnessYesBip.leftVerts)[i]'hi ∈ witnessYesBip.leftVerts :=
      mem_distinctList.mp (List.getElem_mem hi)
    simp only [witnessYesBip, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h <;> simp [h]
  · rw [BipartiteGraph.isMinVertexCover_iff_of_matching witnessYesBip_matched]
    refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
    intro a _ b _ hab
    simp only [witnessYesBip, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

private theorem witnessNoBip_not_balanced : witnessNoBip ∉ BalancedMinVCMB := by
  rintro ⟨_, CA, CB, hmin, hbal⟩
  obtain ⟨hcov, hsum⟩ :=
    (BipartiteGraph.isMinVertexCover_iff_of_matching witnessNoBip_matched).mp hmin
  have hL : witnessNoBip.leftVerts.toFinset = {0, 1, 2, 3} := by decide
  have hR : witnessNoBip.rightVerts.toFinset = {0, 1, 2, 3} := by decide
  have hcardL : witnessNoBip.leftVerts.toFinset.card = 4 := by decide
  have hCA2 : CA.card = 2 := by omega
  have hCB2 : CB.card = 2 := by omega
  have ha_ex : ∃ a ∈ ({0, 1, 2, 3} : Finset ℕ), a ∉ CA := by
    by_contra h
    push Not at h
    have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ CA := fun x hx => h x hx
    have := Finset.card_le_card hsub
    have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
    omega
  have hb_ex : ∃ b ∈ ({0, 1, 2, 3} : Finset ℕ), b ∉ CB := by
    by_contra h
    push Not at h
    have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ CB := fun x hx => h x hx
    have := Finset.card_le_card hsub
    have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
    omega
  obtain ⟨a, ha4, ha_not⟩ := ha_ex
  obtain ⟨b, hb4, hb_not⟩ := hb_ex
  have haL : a ∈ witnessNoBip.leftVerts := List.mem_toFinset.mp (hL ▸ ha4)
  have hbR : b ∈ witnessNoBip.rightVerts := List.mem_toFinset.mp (hR ▸ hb4)
  have hab : (a, b) ∈ witnessNoBip.edges := by
    have ha_lt : a < 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha4; omega
    have hb_lt : b < 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb4; omega
    simp only [witnessNoBip, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨a, ha_lt, b, hb_lt, rfl, rfl⟩
  rcases hcov.2.2 a haL b hbR hab with h | h
  · exact ha_not h
  · exact hb_not h

/-- Non-degenerate YES and NO instances for all Section 5 decision languages (`MatchedMinCVCB`,
`MinCVCB`, `BalancedMinVCMB`, `BipartiteTwoFixed3DMC`, `TwoFixed3DMC`, `Min3DMC`, and
`MinKDMC` with `k = 3`), confirming non-vacuity of every NP-hardness statement. -/
theorem witnessHardness_yes_and_no :
    (⟨witnessYesBip, 2, 2⟩ ∈ MatchedMinCVCB ∧ ⟨witnessNoBip, 2, 2⟩ ∉ MinCVCB) ∧
    (witnessYesBip ∈ BalancedMinVCMB ∧ witnessNoBip ∉ BalancedMinVCMB) ∧
    (balancedToTwoFixed3DMC witnessYesBip ∈ BipartiteTwoFixed3DMC ∧
      balancedToTwoFixed3DMC witnessNoBip ∉ TwoFixed3DMC) ∧
    (balancedToMin3DMC witnessYesBip ∈ Min3DMC ∧
      balancedToMin3DMC witnessNoBip ∉ Min3DMC) ∧
    (⟨(balancedToMin3DMC witnessYesBip).digraph, 3, (balancedToMin3DMC witnessYesBip).ell⟩ ∈
        MinKDMC ∧
      ⟨(balancedToMin3DMC witnessNoBip).digraph, 3, (balancedToMin3DMC witnessNoBip).ell⟩ ∉
        MinKDMC) := by
  have hyesC := witnessYesBip_in_canonical
  have hnoB := witnessNoBip_not_balanced
  have hnoC : witnessNoBip ∉ CanonicalMatchedBalancedMinVCMB := fun h => hnoB h.2.2
  have hyes_cvcb : ⟨witnessYesBip, 2, 2⟩ ∈ MatchedMinCVCB := by
    obtain ⟨CA, CB, hmin, hbal⟩ := hyesC.2.2.2
    obtain ⟨_, hsum⟩ :=
      (BipartiteGraph.isMinVertexCover_iff_of_matching witnessYesBip_matched).mp hmin
    have h4 : witnessYesBip.leftVerts.toFinset.card = 4 := by decide
    exact ⟨witnessYesBip_matched, by decide, by decide, CA, CB, hmin,
      by dsimp only; omega, by dsimp only; omega⟩
  have hno_cvcb : ⟨witnessNoBip, 2, 2⟩ ∉ MinCVCB := by
    rintro ⟨_, _, CA, CB, hmin, hA, hB⟩
    dsimp only at hA hB
    obtain ⟨_, hsum⟩ :=
      (BipartiteGraph.isMinVertexCover_iff_of_matching witnessNoBip_matched).mp hmin
    have h4 : witnessNoBip.leftVerts.toFinset.card = 4 := by decide
    exact hnoB ⟨witnessNoBip_matched, CA, CB, hmin, by omega⟩
  have h2f_yes : balancedToTwoFixed3DMC witnessYesBip ∈ BipartiteTwoFixed3DMC :=
    (balancedToTwoFixed3DMC_mem_iff witnessYesBip).mp hyesC
  have h2f_no : balancedToTwoFixed3DMC witnessNoBip ∉ TwoFixed3DMC := fun h =>
    hnoC ((balancedToTwoFixed3DMC_mem_iff witnessNoBip).mpr
      ⟨balancedToTwoFixed3DMC_isBipartiteST witnessNoBip, h⟩)
  have hm3_yes : balancedToMin3DMC witnessYesBip ∈ Min3DMC :=
    (balancedToMin3DMC_mem_iff witnessYesBip).mp hyesC
  have hm3_no : balancedToMin3DMC witnessNoBip ∉ Min3DMC := fun h =>
    hnoC ((balancedToMin3DMC_mem_iff witnessNoBip).mpr h)
  have hmk_yes :
      ⟨(balancedToMin3DMC witnessYesBip).digraph, 3, (balancedToMin3DMC witnessYesBip).ell⟩ ∈
        MinKDMC := by
    rw [mem_Min3DMC] at hm3_yes
    rw [mem_MinKDMC]
    exact ⟨by decide, hm3_yes⟩
  have hmk_no :
      ⟨(balancedToMin3DMC witnessNoBip).digraph, 3, (balancedToMin3DMC witnessNoBip).ell⟩ ∉
        MinKDMC := by
    rw [mem_Min3DMC] at hm3_no
    rw [mem_MinKDMC]
    exact fun h => hm3_no h.2
  exact ⟨⟨hyes_cvcb, hno_cvcb⟩, ⟨hyesC.2.2, hnoB⟩, ⟨h2f_yes, h2f_no⟩, ⟨hm3_yes, hm3_no⟩,
    ⟨hmk_yes, hmk_no⟩⟩

end Papers.arxiv_2303_07290

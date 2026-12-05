module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin
   Li, "Integral closure and normality of edge ideals of some edge-weighted graphs",
   arXiv:2308.06016v1, https://arxiv.org/abs/2308.06016v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06016.CycleSixNormality
public import Papers.arxiv_2308_06016.CycleTwoNormality

/-!
# Normality of Edge Ideals of Integrally Closed Weighted Cycles and Paths

This module completes the classification of normality for weighted edge ideals `G.edgeIdeal R` of
edge-weighted cycle graphs `SimpleGraph.cycleGraph n` (`3 ≤ n`) and path graphs
`SimpleGraph.pathGraph n` over a commutative integral domain `R`:

1. **Weighted cycles (`isNormalIdeal_edgeIdeal_of_cycleGraph`)**: If `G.graph = cycleGraph n`
   (`3 ≤ n`) and `G.edgeIdeal R` is integrally closed, then
   `nonTrivialEdgeSet_ncard_le_three_of_cycleGraph` limits `G.nonTrivialEdgeSet.ncard` to at most
   `3`. Combining the subsingleton case (`ncard ≤ 1`,
   `isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet`), the two-edge case
   (`ncard = 2`, `isNormalIdeal_edgeIdeal_of_cycleGraph_two_nonTrivial`), and the three-edge case
   (`ncard = 3`, `isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial`) yields
   `(G.edgeIdeal R).IsNormalIdeal`.
2. **Weighted paths (`isNormalIdeal_edgeIdeal_of_pathGraph`)**: If `G.graph = pathGraph n` and
   `G.edgeIdeal R` is integrally closed, then for `n < 2` the graph is edgeless (`⊥`), while for
   `2 ≤ n` embedding `G` as the induced subgraph on `{v : Fin (n + 1) | v.1 < n}` inside a
   weighted `(n + 1)`-cycle `C` whose two edges incident to `Fin.last n` carry weight `1`
   preserves avoidance of forbidden induced subgraphs
   (`not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair`), making `C.edgeIdeal R`
   integrally closed and hence normal by the cycle theorem; hereditary permanence
   (`isNormalIdeal_edgeIdeal_induce`) and isomorphism invariance (`Iso.isNormalIdeal_iff`)
   then yield normality of `G.edgeIdeal R`.
3. **Intended-domain witnesses over `ℚ`**: Non-degenerate concrete witnesses on `Fin 6`, `Fin 4`,
   and `Fin 3` (`witnessCycleSix`, `witnessPathFour`, `witnessPathThreeNonIC`) verify non-vacuity
   and sharpness of the integral-closedness hypothesis.

## Main declarations

- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph`: normality of every
  integrally closed weighted edge ideal of a cycle `SimpleGraph.cycleGraph n` (`3 ≤ n`).
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_pathGraph`: normality of every
  integrally closed weighted edge ideal of a path `SimpleGraph.pathGraph n`.
- `SimpleGraph.EdgeWeightedGraph.witnessCycleSix`,
  `SimpleGraph.EdgeWeightedGraph.nonTrivialEdgeSet_ncard_witnessCycleSix`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_witnessCycleSix`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_witnessCycleSix`: alternatingly weighted `6`-cycle
  witness with weights `2, 1, 3, 1, 2, 1` over `ℚ`.
- `SimpleGraph.EdgeWeightedGraph.witnessPathFour`,
  `SimpleGraph.EdgeWeightedGraph.isNonTriviallyWeighted_witnessPathFour`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_witnessPathFour`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_witnessPathFour`: non-trivially weighted `4`-vertex
  path witness with weights `2, 1, 3` over `ℚ`.
- `SimpleGraph.EdgeWeightedGraph.witnessPathThreeNonIC`,
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_witnessPathThreeNonIC`: non-integrally
  closed `3`-vertex path counterexample with weights `2, 2` over `ℚ`.

## Source correspondence

Corresponds to Section 4 of `arXiv:2308.06016` (`main.tex`,
lines 1199–1268):

- `\label{cycle3}`: `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph`.
- `\label{line}`: `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_pathGraph`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace SimpleGraph

open _root_.SimpleGraph

namespace EdgeWeightedGraph

/-! ### 1. Normality of integrally closed weighted cycles -/

section CycleNormality

/-- Over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin n)` (`3 ≤ n`) has
underlying graph `SimpleGraph.cycleGraph n` and its weighted edge ideal `G.edgeIdeal R` is
integrally closed, then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_cycleGraph {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 3 ≤ n) {G : EdgeWeightedGraph (Fin n)}
    (hG : G.graph = SimpleGraph.cycleGraph n)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    (G.edgeIdeal R).IsNormalIdeal := by
  have hle : G.nonTrivialEdgeSet.ncard ≤ 3 :=
    nonTrivialEdgeSet_ncard_le_three_of_cycleGraph hn hG hic
  rcases (by omega : G.nonTrivialEdgeSet.ncard ≤ 1 ∨
      G.nonTrivialEdgeSet.ncard = 2 ∨ G.nonTrivialEdgeSet.ncard = 3) with h1 | h2 | h3
  · have hsub : G.nonTrivialEdgeSet.Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp h1
    exact isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet hn hG hsub
  · exact isNormalIdeal_edgeIdeal_of_cycleGraph_two_nonTrivial hn hG h2 hic
  · exact isNormalIdeal_edgeIdeal_of_cycleGraph_three_nonTrivial hn hG h3 hic

end CycleNormality

/-! ### 2. Embedding paths into cycles and normality of weighted paths -/

section PathNormality

private lemma fin_castSucc_sub_val_eq_one_iff {n : ℕ} (a b : Fin n) :
    ((a.castSucc - b.castSucc : Fin (n + 1)) : ℕ) = 1 ↔ b.1 + 1 = a.1 := by
  have ha : a.1 < n := a.isLt
  have hb : b.1 < n := b.isLt
  by_cases hle : b.1 ≤ a.1
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simpa using hle : b.castSucc.1 ≤ a.castSucc.1)),
      Fin.val_castSucc, Fin.val_castSucc]
    omega
  · have hlt : a.castSucc < b.castSucc := Fin.lt_def.mpr (by simp; omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.val_castSucc, Fin.val_castSucc]
    omega

private lemma cycleGraph_succ_adj_castSucc {n : ℕ} (i j : Fin n) :
    (cycleGraph (n + 1)).Adj i.castSucc j.castSucc ↔ (pathGraph n).Adj i j := by
  rw [cycleGraph_adj', pathGraph_adj, fin_castSucc_sub_val_eq_one_iff,
    fin_castSucc_sub_val_eq_one_iff, or_comm]

private def embedPathPairWeight {n : ℕ} (G : EdgeWeightedGraph (Fin n))
    (hG : G.graph = pathGraph n) (u v : Fin (n + 1)) : ℕ+ :=
  if hu : u.1 < n then
    if hv : v.1 < n then
      if hadj : (pathGraph n).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ then
        G.edgeWeight (hG.symm ▸ hadj)
      else 1
    else 1
  else 1

private lemma embedPathPairWeight_comm {n : ℕ} (G : EdgeWeightedGraph (Fin n))
    (hG : G.graph = pathGraph n) (u v : Fin (n + 1)) :
    embedPathPairWeight G hG u v = embedPathPairWeight G hG v u := by
  by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
  · by_cases hadj : (pathGraph n).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
    · simp only [embedPathPairWeight, hu, hv, hadj, hadj.symm, ↓reduceDIte]
      exact (G.edgeWeight_symm (hG.symm ▸ hadj)).symm
    · have hadj' : ¬ (pathGraph n).Adj ⟨v.1, hv⟩ ⟨u.1, hu⟩ := fun h ↦ hadj h.symm
      simp only [embedPathPairWeight, hu, hv, hadj, hadj', ↓reduceDIte]
  all_goals simp only [embedPathPairWeight, hu, hv, ↓reduceDIte]

private def embedPathToCycle {n : ℕ} (G : EdgeWeightedGraph (Fin n))
    (hG : G.graph = pathGraph n) : EdgeWeightedGraph (Fin (n + 1)) where
  graph := cycleGraph (n + 1)
  weight e := Sym2.lift ⟨embedPathPairWeight G hG, embedPathPairWeight_comm G hG⟩ e.1

private lemma embedPathToCycle_edgeWeight_castSucc {n : ℕ} (G : EdgeWeightedGraph (Fin n))
    (hG : G.graph = pathGraph n) {i j : Fin n} (h : (pathGraph n).Adj i j)
    (h' : (embedPathToCycle G hG).graph.Adj i.castSucc j.castSucc) :
    (embedPathToCycle G hG).edgeWeight h' = G.edgeWeight (hG.symm ▸ h) := by
  rw [edgeWeight_def]
  change embedPathPairWeight G hG i.castSucc j.castSucc = G.edgeWeight (hG.symm ▸ h)
  have hi : i.castSucc.1 < n := i.isLt
  have hj : j.castSucc.1 < n := j.isLt
  have hij : (pathGraph n).Adj ⟨i.castSucc.1, hi⟩ ⟨j.castSucc.1, hj⟩ := h
  simp only [embedPathPairWeight, hi, hj, hij, ↓reduceDIte]

private lemma embedPathToCycle_nonTrivial_endpoints {n : ℕ} (G : EdgeWeightedGraph (Fin n))
    (hG : G.graph = pathGraph n) {u v : Fin (n + 1)}
    (h : (embedPathToCycle G hG).graph.Adj u v)
    (hw : 2 ≤ ((embedPathToCycle G hG).edgeWeight h : ℕ)) :
    ∃ (hu : u.1 < n) (hv : v.1 < n) (hadj : G.graph.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩),
      G.edgeWeight hadj = (embedPathToCycle G hG).edgeWeight h := by
  rw [edgeWeight_def] at hw
  change 2 ≤ (embedPathPairWeight G hG u v : ℕ) at hw
  by_cases hu : u.1 < n
  · by_cases hv : v.1 < n
    · by_cases hadj : (pathGraph n).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      · refine ⟨hu, hv, hG.symm ▸ hadj, ?_⟩
        rw [edgeWeight_def (embedPathToCycle G hG) h]
        change G.edgeWeight (hG.symm ▸ hadj) = embedPathPairWeight G hG u v
        simp only [embedPathPairWeight, hu, hv, hadj, ↓reduceDIte]
      · exfalso
        simp only [embedPathPairWeight, hu, hv, hadj, ↓reduceDIte, PNat.val_ofNat] at hw
        omega
    · exfalso
      simp only [embedPathPairWeight, hu, hv, ↓reduceDIte, PNat.val_ofNat] at hw
      omega
  · exfalso
    simp only [embedPathPairWeight, hu, ↓reduceDIte, PNat.val_ofNat] at hw
    omega

private def embedPathToCycleIso {n : ℕ} (G : EdgeWeightedGraph (Fin n))
    (hG : G.graph = pathGraph n) :
    G.Iso ((embedPathToCycle G hG).induce {v : Fin (n + 1) | v.1 < n}) where
  toRelIso :=
    { toFun := fun i ↦ ⟨i.castSucc, i.isLt⟩
      invFun := fun v ↦ ⟨v.1.1, v.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := fun {i j} ↦ by
        rw [induce_graph, SimpleGraph.induce_adj]
        change (cycleGraph (n + 1)).Adj i.castSucc j.castSucc ↔ G.graph.Adj i j
        rw [cycleGraph_succ_adj_castSucc, hG] }
  weight_eq := fun {i j} h ↦ by
    rw [induce_edgeWeight]
    exact embedPathToCycle_edgeWeight_castSucc G hG (hG ▸ h) _

private lemma not_hasForbiddenInducedSubgraph_embedPathToCycle {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (G : EdgeWeightedGraph (Fin n)) (hG : G.graph = pathGraph n)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    ¬ (embedPathToCycle G hG).HasForbiddenInducedSubgraph := by
  let C := embedPathToCycle G hG
  rw [not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair]
  intro e₁ e₂ hne hw₁ hw₂
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      obtain ⟨hu₁, hv₁, h₁, hwe₁⟩ := embedPathToCycle_nonTrivial_endpoints G hG he₁ hw₁
      obtain ⟨hu₂, hv₂, h₂, hwe₂⟩ := embedPathToCycle_nonTrivial_endpoints G hG he₂ hw₂
      let e₁' : G.graph.edgeSet := ⟨s(⟨u₁.1, hu₁⟩, ⟨v₁.1, hv₁⟩), h₁⟩
      let e₂' : G.graph.edgeSet := ⟨s(⟨u₂.1, hu₂⟩, ⟨v₂.1, hv₂⟩), h₂⟩
      have hne' : e₁' ≠ e₂' := by
        intro heq
        apply hne
        apply Subtype.ext
        have hval := congrArg (Sym2.map Fin.castSucc ∘ Subtype.val) heq
        have hu₁' : (⟨u₁.1, hu₁⟩ : Fin n).castSucc = u₁ := Fin.ext rfl
        have hv₁' : (⟨v₁.1, hv₁⟩ : Fin n).castSucc = v₁ := Fin.ext rfl
        have hu₂' : (⟨u₂.1, hu₂⟩ : Fin n).castSucc = u₂ := Fin.ext rfl
        have hv₂' : (⟨v₂.1, hv₂⟩ : Fin n).castSucc = v₂ := Fin.ext rfl
        simpa [e₁', e₂', hu₁', hv₁', hu₂', hv₂'] using hval
      have hnf : ¬ G.HasForbiddenInducedSubgraph :=
        (isIntegrallyClosedIdeal_edgeIdeal_iff (R := R) G).mp hic
      have hw₁' : 2 ≤ (G.weight e₁' : ℕ) := by
        rw [← edgeWeight_def, hwe₁]
        exact hw₁
      have hw₂' : 2 ≤ (G.weight e₂' : ℕ) := by
        rw [← edgeWeight_def, hwe₂]
        exact hw₂
      obtain ⟨x, hx, y, hy, hxy, hwxy⟩ :=
        (not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair G).mp hnf
          e₁' e₂' hne' hw₁' hw₂'
      have hxy_path : (pathGraph n).Adj x y := hG ▸ hxy
      have hxy_cyc : C.graph.Adj x.castSucc y.castSucc :=
        (cycleGraph_succ_adj_castSucc x y).mpr hxy_path
      refine ⟨x.castSucc, ?_, y.castSucc, ?_, hxy_cyc, ?_⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Sym2.mem_mk_left u₁ v₁
        · exact Sym2.mem_mk_right u₁ v₁
      · rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact Sym2.mem_mk_left u₂ v₂
        · exact Sym2.mem_mk_right u₂ v₂
      · rw [embedPathToCycle_edgeWeight_castSucc G hG hxy_path]
        exact hwxy

/-- Over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin n)` has underlying
graph `SimpleGraph.pathGraph n` and its weighted edge ideal `G.edgeIdeal R` is integrally closed,
then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_pathGraph {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {G : EdgeWeightedGraph (Fin n)}
    (hG : G.graph = SimpleGraph.pathGraph n)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    (G.edgeIdeal R).IsNormalIdeal := by
  by_cases hn : n < 2
  · have hbot : G.graph = ⊥ := by
      ext u v
      rw [hG, pathGraph_adj, bot_adj, iff_false]
      have hu : u.1 < n := u.isLt
      have hv : v.1 < n := v.isLt
      omega
    exact G.isNormalIdeal_edgeIdeal_of_eq_bot hbot
  · let C := embedPathToCycle G hG
    have hic_C : (C.edgeIdeal R).IsIntegrallyClosedIdeal :=
      (isIntegrallyClosedIdeal_edgeIdeal_iff (R := R) C).mpr
        (not_hasForbiddenInducedSubgraph_embedPathToCycle G hG hic)
    have hnorm_C : (C.edgeIdeal R).IsNormalIdeal :=
      isNormalIdeal_edgeIdeal_of_cycleGraph (by omega : 3 ≤ n + 1) rfl hic_C
    have hnorm_ind : ((C.induce {v : Fin (n + 1) | v.1 < n}).edgeIdeal R).IsNormalIdeal :=
      isNormalIdeal_edgeIdeal_induce {v : Fin (n + 1) | v.1 < n} hnorm_C
    exact ((embedPathToCycleIso G hG).isNormalIdeal_iff R).mpr hnorm_ind

end PathNormality

/-! ### 3. Concrete non-degenerate intended-domain witnesses over `ℚ` -/

section Witnesses

/-- Concrete alternatingly weighted `6`-cycle on `Fin 6` with weights `2, 1, 3, 1, 2, 1` on
`{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}` respectively. -/
def witnessCycleSix : EdgeWeightedGraph (Fin 6) where
  graph := cycleGraph 6
  weight e :=
    if e.1 = s(0, 1) then 2
    else if e.1 = s(2, 3) then 3
    else if e.1 = s(4, 5) then 2
    else 1

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.witnessCycleSix`. -/
lemma witnessCycleSix_def :
    witnessCycleSix =
      { graph := cycleGraph 6
        weight := fun e ↦
          if e.1 = s(0, 1) then 2
          else if e.1 = s(2, 3) then 3
          else if e.1 = s(4, 5) then 2
          else 1 } := rfl

/-- Underlying graph of `witnessCycleSix`. -/
lemma witnessCycleSix_graph : witnessCycleSix.graph = cycleGraph 6 := rfl

@[simp, grind =]
lemma witnessCycleSix_weight (e : witnessCycleSix.graph.edgeSet) :
    witnessCycleSix.weight e =
      if e.1 = s(0, 1) then 2
      else if e.1 = s(2, 3) then 3
      else if e.1 = s(4, 5) then 2
      else 1 := rfl

private lemma mem_nonTrivialEdgeSet_witnessCycleSix (e : witnessCycleSix.graph.edgeSet) :
    e ∈ witnessCycleSix.nonTrivialEdgeSet ↔
      e.1 = s(0, 1) ∨ e.1 = s(2, 3) ∨ e.1 = s(4, 5) := by
  rw [mem_nonTrivialEdgeSet_iff, witnessCycleSix_weight]
  split_ifs with h01 h23 h45
  · simp [h01]
  · simp [h23]
  · simp [h45]
  · simp [h01, h23, h45]

/-- `witnessCycleSix` has exactly three non-trivially weighted edges. -/
theorem nonTrivialEdgeSet_ncard_witnessCycleSix :
    witnessCycleSix.nonTrivialEdgeSet.ncard = 3 := by
  let e₀ : witnessCycleSix.graph.edgeSet :=
    ⟨s(0, 1), by rw [witnessCycleSix_graph, mem_edgeSet, cycleGraph_adj]; decide⟩
  let e₂ : witnessCycleSix.graph.edgeSet :=
    ⟨s(2, 3), by rw [witnessCycleSix_graph, mem_edgeSet, cycleGraph_adj]; decide⟩
  let e₄ : witnessCycleSix.graph.edgeSet :=
    ⟨s(4, 5), by rw [witnessCycleSix_graph, mem_edgeSet, cycleGraph_adj]; decide⟩
  have hset : witnessCycleSix.nonTrivialEdgeSet = {e₀, e₂, e₄} := by
    ext e
    rw [mem_nonTrivialEdgeSet_witnessCycleSix]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  have h0_not : e₀ ∉ ({e₂, e₄} : Set witnessCycleSix.graph.edgeSet) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    decide
  have h2_not : e₂ ∉ ({e₄} : Set witnessCycleSix.graph.edgeSet) := by
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
    decide
  rw [hset, Set.ncard_insert_of_notMem h0_not (Set.toFinite _),
    Set.ncard_insert_of_notMem h2_not (Set.toFinite _), Set.ncard_singleton]

/-- The weighted edge ideal of `witnessCycleSix` over `ℚ` is integrally closed. -/
theorem isIntegrallyClosedIdeal_witnessCycleSix :
    (witnessCycleSix.edgeIdeal ℚ).IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_edgeIdeal_iff,
    not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair]
  intro e₁ e₂ hne hw₁ hw₂
  have h1 := (mem_nonTrivialEdgeSet_witnessCycleSix e₁).mp hw₁
  have h2 := (mem_nonTrivialEdgeSet_witnessCycleSix e₂).mp hw₂
  have ha12 : witnessCycleSix.graph.Adj 1 2 := by
    rw [witnessCycleSix_graph, cycleGraph_adj]; decide
  have ha34 : witnessCycleSix.graph.Adj 3 4 := by
    rw [witnessCycleSix_graph, cycleGraph_adj]; decide
  have ha50 : witnessCycleSix.graph.Adj 5 0 := by
    rw [witnessCycleSix_graph, cycleGraph_adj]; decide
  have hw12 : witnessCycleSix.edgeWeight ha12 = 1 := by rw [edgeWeight_def]; simp
  have hw34 : witnessCycleSix.edgeWeight ha34 = 1 := by rw [edgeWeight_def]; simp
  have hw50 : witnessCycleSix.edgeWeight ha50 = 1 := by rw [edgeWeight_def]; simp
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
  · exact ⟨1, by simp [h1], 2, by simp [h2], ha12, hw12⟩
  · exact ⟨0, by simp [h1], 5, by simp [h2], ha50.symm, (edgeWeight_symm _ ha50).trans hw50⟩
  · exact ⟨2, by simp [h1], 1, by simp [h2], ha12.symm, (edgeWeight_symm _ ha12).trans hw12⟩
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
  · exact ⟨3, by simp [h1], 4, by simp [h2], ha34, hw34⟩
  · exact ⟨5, by simp [h1], 0, by simp [h2], ha50, hw50⟩
  · exact ⟨4, by simp [h1], 3, by simp [h2], ha34.symm, (edgeWeight_symm _ ha34).trans hw34⟩
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne

/-- The weighted edge ideal of `witnessCycleSix` over `ℚ` is normal. -/
theorem isNormalIdeal_witnessCycleSix :
    (witnessCycleSix.edgeIdeal ℚ).IsNormalIdeal :=
  isNormalIdeal_edgeIdeal_of_cycleGraph (by decide) witnessCycleSix_graph
    isIntegrallyClosedIdeal_witnessCycleSix

/-- Concrete non-trivially weighted `4`-vertex path on `Fin 4` with weights `2, 1, 3` on
`{0, 1}, {1, 2}, {2, 3}` respectively. -/
def witnessPathFour : EdgeWeightedGraph (Fin 4) where
  graph := pathGraph 4
  weight e :=
    if e.1 = s(0, 1) then 2
    else if e.1 = s(2, 3) then 3
    else 1

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.witnessPathFour`. -/
lemma witnessPathFour_def :
    witnessPathFour =
      { graph := pathGraph 4
        weight := fun e ↦
          if e.1 = s(0, 1) then 2
          else if e.1 = s(2, 3) then 3
          else 1 } := rfl

/-- Underlying graph of `witnessPathFour`. -/
lemma witnessPathFour_graph : witnessPathFour.graph = pathGraph 4 := rfl

@[simp, grind =]
lemma witnessPathFour_weight (e : witnessPathFour.graph.edgeSet) :
    witnessPathFour.weight e =
      if e.1 = s(0, 1) then 2
      else if e.1 = s(2, 3) then 3
      else 1 := rfl

/-- `witnessPathFour` is non-trivially weighted. -/
theorem isNonTriviallyWeighted_witnessPathFour :
    witnessPathFour.IsNonTriviallyWeighted :=
  ⟨⟨s(0, 1), by rw [witnessPathFour_graph, mem_edgeSet, pathGraph_adj]; decide⟩,
    by rw [witnessPathFour_weight]; dsimp only; decide⟩

private lemma mem_nonTrivialEdgeSet_witnessPathFour (e : witnessPathFour.graph.edgeSet) :
    e ∈ witnessPathFour.nonTrivialEdgeSet ↔ e.1 = s(0, 1) ∨ e.1 = s(2, 3) := by
  rw [mem_nonTrivialEdgeSet_iff, witnessPathFour_weight]
  split_ifs with h01 h23
  · simp [h01]
  · simp [h23]
  · simp [h01, h23]

/-- The weighted edge ideal of `witnessPathFour` over `ℚ` is integrally closed. -/
theorem isIntegrallyClosedIdeal_witnessPathFour :
    (witnessPathFour.edgeIdeal ℚ).IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_edgeIdeal_iff,
    not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair]
  intro e₁ e₂ hne hw₁ hw₂
  have h1 := (mem_nonTrivialEdgeSet_witnessPathFour e₁).mp hw₁
  have h2 := (mem_nonTrivialEdgeSet_witnessPathFour e₂).mp hw₂
  have ha12 : witnessPathFour.graph.Adj 1 2 := by
    rw [witnessPathFour_graph, pathGraph_adj]; decide
  have hw12 : witnessPathFour.edgeWeight ha12 = 1 := by rw [edgeWeight_def]; simp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
  · exact ⟨1, by simp [h1], 2, by simp [h2], ha12, hw12⟩
  · exact ⟨2, by simp [h1], 1, by simp [h2], ha12.symm, (edgeWeight_symm _ ha12).trans hw12⟩
  · exact absurd (Subtype.ext (h1.trans h2.symm)) hne

/-- The weighted edge ideal of `witnessPathFour` over `ℚ` is normal. -/
theorem isNormalIdeal_witnessPathFour :
    (witnessPathFour.edgeIdeal ℚ).IsNormalIdeal :=
  isNormalIdeal_edgeIdeal_of_pathGraph witnessPathFour_graph
    isIntegrallyClosedIdeal_witnessPathFour

/-- Concrete non-integrally closed `3`-vertex weighted path on `Fin 3` with weights `2, 2` on
`{0, 1}, {1, 2}`. -/
def witnessPathThreeNonIC : EdgeWeightedGraph (Fin 3) where
  graph := pathGraph 3
  weight _ := 2

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.witnessPathThreeNonIC`. -/
lemma witnessPathThreeNonIC_def :
    witnessPathThreeNonIC =
      { graph := pathGraph 3
        weight := fun _ ↦ 2 } := rfl

/-- Underlying graph of `witnessPathThreeNonIC`. -/
lemma witnessPathThreeNonIC_graph : witnessPathThreeNonIC.graph = pathGraph 3 := rfl

@[simp, grind =]
lemma witnessPathThreeNonIC_weight (e : witnessPathThreeNonIC.graph.edgeSet) :
    witnessPathThreeNonIC.weight e = 2 := rfl

/-- The weighted edge ideal of `witnessPathThreeNonIC` over `ℚ` is not integrally closed. -/
theorem not_isIntegrallyClosedIdeal_witnessPathThreeNonIC :
    ¬ (witnessPathThreeNonIC.edgeIdeal ℚ).IsIntegrallyClosedIdeal :=
  not_isIntegrallyClosedIdeal_pathGraph_three witnessPathThreeNonIC_graph (fun _ ↦ le_rfl)

end Witnesses

end EdgeWeightedGraph

end SimpleGraph

end Papers.arxiv_2308_06016

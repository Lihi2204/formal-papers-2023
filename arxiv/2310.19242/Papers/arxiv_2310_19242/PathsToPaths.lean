module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.Decompositions

/-!
# Paths-to-Paths Counterexample on Four Vertices

This module formalizes Section 4 of Asthana and Goyal
(`arXiv:2310.19242v2`, *"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*),
constructing the `4`-vertex, `9`-edge, `3`-colored multigraph `pathCounterexampleGraph` (`Fin 4`
vertices, `Fin 3 × Fin 3` edges) whose color classes under `pathCounterexampleColoring` (`0` = red,
`1` = blue, `2` = green) induce three monochromatic spanning paths (`0 - 2 - 3 - 1`,
`0 - 1 - 2 - 3`, and `0 - 3 - 2 - 1`), and proving that:

* It admits no decomposition into `3` edge-disjoint rainbow spanning paths (`PathsToPaths` fails,
  and in fact no `3` pairwise edge-disjoint rainbow spanning paths exist even without assuming
  coverage upfront, nor do `3` pairwise edge-disjoint covering rainbow paths exist even without
  assuming spanning upfront);
* When neither spanning nor edge coverage is required, `3` pairwise edge-disjoint single-edge
  rainbow paths do exist (showing that the standing spanning/decomposition requirement of Section 4
  is essential);
* `TreesToTrees` still holds on `(pathCounterexampleGraph, pathCounterexampleColoring)`.

## Main declarations

* `Papers.arxiv_2310_19242.IsPath`, `Papers.arxiv_2310_19242.IsSpanningPath.isPath`:
  unspanning path predicate (tree with all extended degrees at most `2`).
* `Papers.arxiv_2310_19242.pathCounterexampleEnds`,
  `Papers.arxiv_2310_19242.pathCounterexampleGraph`,
  `Papers.arxiv_2310_19242.pathCounterexampleColoring`: the `4`-vertex multigraph, its endpoint
  table, its `3`-edge-coloring, and their `@[simp]` evaluation/incidence API.
* `Papers.arxiv_2310_19242.isMonoSpanningPathColoring_pathCounterexampleGraph`,
  `Papers.arxiv_2310_19242.isMonoSpanningTreeColoring_pathCounterexampleGraph`,
  `Papers.arxiv_2310_19242.connected_pathCounterexampleGraph`: verification that every color class
  is a spanning path (hence a spanning tree) and that the multigraph is connected.
* `Papers.arxiv_2310_19242.IsRainbowSpanningPathDecomp.degree_zero_eq_one_of_mem`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningPathDecomp.edgeSet_eq_of_mem_zero_one`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningPathDecomp.isSpanningStarAt_two_of_mem`: the
  degree-`3` vertex forcing at `0`, the two forced edge sets, and the forced star structure at `2`
  for the rainbow spanning path containing `(0, 1)`.
* `Papers.arxiv_2310_19242.not_pathsToPaths_pathCounterexampleGraph`,
  `not_exists_pairwise_disjoint_rainbowSpanningPath_pathCounterexampleGraph`,
  `not_exists_covering_pairwise_disjoint_rainbowPath_pathCounterexampleGraph`,
  `Papers.arxiv_2310_19242.exists_monoSpanningPathColoring_not_pathsToPaths`: refutation of
  `PathsToPaths` on `pathCounterexampleGraph`, covering non-spanning-upfront impossibility, and
  general existence of a monochromatic-spanning-path counterexample.
* `Papers.arxiv_2310_19242.exists_three_disjoint_singleEdge_rainbowPath_pathCounterexampleGraph`:
  sharpness witness showing `3` non-covering, non-spanning edge-disjoint rainbow paths exist.
* `Papers.arxiv_2310_19242.treesToTrees_pathCounterexampleGraph`: explicit rainbow spanning tree
  decomposition showing `TreesToTrees` still holds on `pathCounterexampleGraph`.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v2` (`main.tex`):

* Section 4, Proposition:
  `pathCounterexampleGraph`, `isMonoSpanningPathColoring_pathCounterexampleGraph`,
  `IsRainbowSpanningPathDecomp.degree_zero_eq_one_of_mem`,
  `IsRainbowSpanningPathDecomp.edgeSet_eq_of_mem_zero_one`,
  `IsRainbowSpanningPathDecomp.isSpanningStarAt_two_of_mem`,
  `not_pathsToPaths_pathCounterexampleGraph`,
  `not_exists_pairwise_disjoint_rainbowSpanningPath_pathCounterexampleGraph`,
  `not_exists_covering_pairwise_disjoint_rainbowPath_pathCounterexampleGraph`,
  `exists_monoSpanningPathColoring_not_pathsToPaths`,
  `treesToTrees_pathCounterexampleGraph`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph Sym2

namespace Papers.arxiv_2310_19242

/-! ### 1. General Unspanning Path Predicate -/

section IsPath

/-- A multigraph `P` is a *path* if it is a tree in which every vertex has extended degree at
most `2`. -/
def IsPath {α : Type*} {β : Type*} (P : Graph α β) : Prop :=
  P.IsTree ∧ ∀ v ∈ V(P), P.eDegree v ≤ 2

/-- Unfolding characterization of `IsPath`. -/
@[grind =] theorem isPath_def {α β : Type*} (P : Graph α β) :
    IsPath P ↔ P.IsTree ∧ ∀ v ∈ V(P), P.eDegree v ≤ 2 := Iff.rfl

/-- Every path is a tree. -/
theorem IsPath.isTree {α β : Type*} {P : Graph α β} (h : IsPath P) : P.IsTree := h.1

/-- Every vertex of a path has extended degree at most `2`. -/
theorem IsPath.eDegree_le_two {α β : Type*} {P : Graph α β} (h : IsPath P) {v : α}
    (hv : v ∈ V(P)) : P.eDegree v ≤ 2 := h.2 v hv

/-- Every spanning path of `G` is a path. -/
theorem IsSpanningPath.isPath {α β : Type*} {P G : Graph α β} (h : IsSpanningPath P G) :
    IsPath P :=
  (isPath_def P).mpr ⟨h.isTree, fun _ hv ↦ h.eDegree_le_two hv⟩

end IsPath

/-! ### 2. Construction and Basic API of the 4-Vertex Counterexample Multigraph -/

/-- Ordered endpoint pair `(u, v)` for each edge `(k, i) : Fin 3 × Fin 3` in the `4`-vertex
Paths-to-Paths counterexample multigraph, where `k` is the color (`0` red, `1` blue, `2` green) and
`i` indexes the three edges of the `k`-th monochromatic spanning path. -/
def pathCounterexampleEnds (e : Fin 3 × Fin 3) : Fin 4 × Fin 4 :=
  ![ ![(2, 3), (0, 2), (1, 3)],
     ![(0, 1), (1, 2), (2, 3)],
     ![(0, 3), (1, 2), (2, 3)] ] e.1 e.2

/-- Unfolding characterization of `pathCounterexampleEnds`. -/
theorem pathCounterexampleEnds_def (e : Fin 3 × Fin 3) :
    pathCounterexampleEnds e =
      ![ ![(2, 3), (0, 2), (1, 3)],
         ![(0, 1), (1, 2), (2, 3)],
         ![(0, 3), (1, 2), (2, 3)] ] e.1 e.2 := by
  rw [pathCounterexampleEnds]

@[simp, grind =] theorem pathCounterexampleEnds_zero_zero :
    pathCounterexampleEnds (0, 0) = (2, 3) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_zero_one :
    pathCounterexampleEnds (0, 1) = (0, 2) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_zero_two :
    pathCounterexampleEnds (0, 2) = (1, 3) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_one_zero :
    pathCounterexampleEnds (1, 0) = (0, 1) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_one_one :
    pathCounterexampleEnds (1, 1) = (1, 2) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_one_two :
    pathCounterexampleEnds (1, 2) = (2, 3) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_two_zero :
    pathCounterexampleEnds (2, 0) = (0, 3) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_two_one :
    pathCounterexampleEnds (2, 1) = (1, 2) := by rw [pathCounterexampleEnds]; rfl
@[simp, grind =] theorem pathCounterexampleEnds_two_two :
    pathCounterexampleEnds (2, 2) = (2, 3) := by rw [pathCounterexampleEnds]; rfl

/-- Every edge of `pathCounterexampleEnds` has distinct endpoints. -/
@[simp] theorem pathCounterexampleEnds_fst_ne_snd (e : Fin 3 × Fin 3) :
    (pathCounterexampleEnds e).1 ≠ (pathCounterexampleEnds e).2 := by
  rcases e with ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> decide

/-- The `4`-vertex, `9`-edge multigraph on `Fin 4` with edge set `Fin 3 × Fin 3` realizing the
three monochromatic spanning paths `0 - 2 - 3 - 1`, `0 - 1 - 2 - 3`, and `0 - 3 - 2 - 1`. -/
def pathCounterexampleGraph : Graph (Fin 4) (Fin 3 × Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s((pathCounterexampleEnds e).1, (pathCounterexampleEnds e).2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hEq := h₁.trans h₂.symm
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨_, _, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Unfolding characterization of `pathCounterexampleGraph` links. -/
@[simp, grind =] theorem pathCounterexampleGraph_isLink_iff {e : Fin 3 × Fin 3} {x y : Fin 4} :
    pathCounterexampleGraph.IsLink e x y ↔
      s(x, y) = s((pathCounterexampleEnds e).1, (pathCounterexampleEnds e).2) := by
  rw [pathCounterexampleGraph]

@[simp, grind =] theorem vertexSet_pathCounterexampleGraph :
    V(pathCounterexampleGraph) = Set.univ := by rw [pathCounterexampleGraph]

@[simp, grind =] theorem edgeSet_pathCounterexampleGraph :
    E(pathCounterexampleGraph) = Set.univ := by rw [pathCounterexampleGraph]

/-- Incidence characterization for `pathCounterexampleGraph`. -/
@[simp, grind =] theorem pathCounterexampleGraph_inc_iff {e : Fin 3 × Fin 3} {x : Fin 4} :
    pathCounterexampleGraph.Inc e x ↔
      x = (pathCounterexampleEnds e).1 ∨ x = (pathCounterexampleEnds e).2 := by
  constructor
  · rintro ⟨y, hy⟩
    rw [pathCounterexampleGraph_isLink_iff, Sym2.eq_iff] at hy
    rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(pathCounterexampleEnds e).2, by rw [pathCounterexampleGraph_isLink_iff]⟩
    · exact ⟨(pathCounterexampleEnds e).1, by rw [pathCounterexampleGraph_isLink_iff, Sym2.eq_swap]⟩

/-- `pathCounterexampleGraph` is loopless. -/
theorem loopless_pathCounterexampleGraph : pathCounterexampleGraph.Loopless where
  not_isLoopAt e x hloop := by
    rw [← isLink_self_iff, pathCounterexampleGraph_isLink_iff, Sym2.eq_iff] at hloop
    rcases hloop with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
    · exact pathCounterexampleEnds_fst_ne_snd e (hx₁.symm.trans hx₂)
    · exact pathCounterexampleEnds_fst_ne_snd e (hx₂.symm.trans hx₁)

/-- The `3`-edge-coloring of `pathCounterexampleGraph` sending `(k, i)` to `k`. -/
def pathCounterexampleColoring (e : Fin 3 × Fin 3) : Fin 3 := e.1

/-- Unfolding characterization of `pathCounterexampleColoring`. -/
theorem pathCounterexampleColoring_def : pathCounterexampleColoring = Prod.fst := by
  funext e; rw [pathCounterexampleColoring]

/-- Evaluation of `pathCounterexampleColoring`. -/
@[simp, grind =] theorem pathCounterexampleColoring_apply (e : Fin 3 × Fin 3) :
    pathCounterexampleColoring e = e.1 := by rw [pathCounterexampleColoring]

/-- Each color class of `(pathCounterexampleGraph, pathCounterexampleColoring)` is the restriction
to the three edges `{(k, 0), (k, 1), (k, 2)}`. -/
theorem colorClass_pathCounterexampleGraph (k : Fin 3) :
    colorClass pathCounterexampleGraph pathCounterexampleColoring k =
      pathCounterexampleGraph.restrict {(k, 0), (k, 1), (k, 2)} := by
  rw [colorClass_def]
  congr 1
  ext ⟨k', i'⟩
  simp only [mem_ofPred_eq, pathCounterexampleColoring_apply, mem_insert_iff, mem_singleton_iff,
    Prod.ext_iff]
  constructor
  · rintro rfl
    fin_cases i' <;> simp
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl

/-- Vertex `0` is incident with precisely the three edges `(0, 1)`, `(1, 0)`, and `(2, 0)`. -/
theorem incidenceSet_pathCounterexampleGraph_zero :
    pathCounterexampleGraph.incidenceSet 0 = {(0, 1), (1, 0), (2, 0)} := by
  ext ⟨k, i⟩
  rw [mem_incidenceSet, pathCounterexampleGraph_inc_iff]
  fin_cases k <;> fin_cases i <;> decide

/-- Vertex `0` has degree `3` in `pathCounterexampleGraph`. -/
theorem degree_pathCounterexampleGraph_zero : pathCounterexampleGraph.degree 0 = 3 := by
  have _ : pathCounterexampleGraph.Loopless := loopless_pathCounterexampleGraph
  rw [pathCounterexampleGraph.degree_eq_incidenceCount, pathCounterexampleGraph.incidenceCount_def,
    incidenceSet_pathCounterexampleGraph_zero,
    ncard_insert_of_notMem (by decide) (Set.finite_singleton _ |>.insert _),
    ncard_pair (by decide)]

/-! ### 3. Monochromatic Spanning Paths and Connectedness -/

private lemma isSpanningPath_restrict_of_chain {β : Type*} {G : Graph (Fin 4) β}
    (hV : V(G) = Set.univ) (a b c d : Fin 4) {e₁ e₂ e₃ : β}
    (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G)) (he₃ : e₃ ∈ E(G))
    (hne₁₂ : e₁ ≠ e₂) (hne₁₃ : e₁ ≠ e₃) (hne₂₃ : e₂ ≠ e₃)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (l₁ : G.IsLink e₁ a b) (l₂ : G.IsLink e₂ b c) (l₃ : G.IsLink e₃ c d) :
    IsSpanningPath (G.restrict {e₁, e₂, e₃}) G := by
  classical
  let H : Graph (Fin 4) β := G.restrict {e₁, e₂, e₃}
  have hsub : ({e₁, e₂, e₃} : Set β) ⊆ E(G) :=
    insert_subset he₁ (insert_subset he₂ (singleton_subset_iff.mpr he₃))
  have hVH : V(H) = Set.univ := by rw [vertexSet_restrict, hV]
  have hEH : E(H) = {e₁, e₂, e₃} := by rw [edgeSet_restrict, inter_eq_right.mpr hsub]
  have h1 : H.IsLink e₁ a b := ⟨mem_insert _ _, l₁⟩
  have h2 : H.IsLink e₂ b c := ⟨mem_insert_of_mem _ (mem_insert _ _), l₂⟩
  have h3 : H.IsLink e₃ c d := ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), l₃⟩
  have hall : ∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d := by
    let S : Finset (Fin 4) := {a, b, c, d}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    intro v
    have hv : v ∈ S := hSuniv ▸ Finset.mem_univ v
    simpa [S] using hv
  have hreach_a : ∀ v : Fin 4, H.Reachable a v := fun v ↦ by
    rcases hall v with rfl | rfl | rfl | rfl
    · exact Reachable.refl (by simp [H, hV])
    · exact h1.reachable
    · exact h1.reachable.trans h2.reachable
    · exact (h1.reachable.trans h2.reachable).trans h3.reachable
  have hconn : H.Connected :=
    connected_iff_forall_reachable.mpr ⟨⟨a, by simp [H, hV]⟩, fun x y _ _ ↦
      (hreach_a x).symm.trans (hreach_a y)⟩
  have hVfin : Finite V(H) := by rw [hVH]; infer_instance
  have hEfin : Finite E(H) := Set.Finite.to_subtype (by
    rw [hEH]; exact ((Set.finite_singleton e₃).insert e₂).insert e₁)
  have hEcard : E(H).ncard = 3 := by
    rw [hEH, ncard_insert_of_notMem (by simp [hne₁₂, hne₁₃]) ((Set.finite_singleton e₃).insert e₂),
      ncard_pair hne₂₃]
  have hVcard : V(H).ncard = 4 := by
    rw [hVH, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hTree : H.IsTree :=
    (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ H hVfin hEfin).mpr ⟨hconn, by omega⟩
  have hST : H.IsSpanningTree G :=
    (isSpanningTree_def H G).mpr ⟨G.restrict_isSpanningSubgraph _, hTree⟩
  have hloop : H.Loopless := hTree.loopless
  have hdeg : ∀ v ∈ V(H), H.degree v ≤ 2 := fun v _ ↦ by
    rw [H.degree_eq_incidenceCount, H.incidenceCount_def]
    have hinc_sub : H.incidenceSet v ⊆ {e₁, e₂, e₃} :=
      (H.incidenceSet_subset_edgeSet v).trans hEH.le
    have hle_pair : ∀ (x y : β), H.incidenceSet v ⊆ {x, y} → (H.incidenceSet v).ncard ≤ 2 := by
      intro x y hxy
      exact (Set.ncard_le_ncard hxy ((Set.finite_singleton y).insert x)).trans
        ((Set.ncard_insert_le x {y}).trans (by simp))
    rcases hall v with rfl | rfl | rfl | rfl
    · refine hle_pair e₁ e₂ fun e he ↦ ?_
      rcases hinc_sub he with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at he
        rcases ((H.mem_incidenceSet v e₃).mp he).eq_or_eq_of_isLink h3 with hvc | hvd
        · exact absurd hvc hac
        · exact absurd hvd had
    · refine hle_pair e₁ e₂ fun e he ↦ ?_
      rcases hinc_sub he with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at he
        rcases ((H.mem_incidenceSet v e₃).mp he).eq_or_eq_of_isLink h3 with hvc | hvd
        · exact absurd hvc hbc
        · exact absurd hvd hbd
    · refine hle_pair e₂ e₃ fun e he ↦ ?_
      rcases hinc_sub he with h | h | h
      · rw [h] at he
        rcases ((H.mem_incidenceSet v e₁).mp he).eq_or_eq_of_isLink h1 with hva | hvb
        · exact absurd hva.symm hac
        · exact absurd hvb.symm hbc
      · exact Or.inl h
      · exact Or.inr h
    · refine hle_pair e₂ e₃ fun e he ↦ ?_
      rcases hinc_sub he with h | h | h
      · rw [h] at he
        rcases ((H.mem_incidenceSet v e₁).mp he).eq_or_eq_of_isLink h1 with hva | hvb
        · exact absurd hva.symm had
        · exact absurd hvb.symm hbd
      · exact Or.inl h
      · exact Or.inr h
  have hVGfin : Finite V(G) := by rw [hV]; infer_instance
  exact (@isSpanningPath_iff_degree_le_two _ _ H G hVGfin).mpr ⟨hST, hdeg⟩

/-- Every color class of `(pathCounterexampleGraph, pathCounterexampleColoring)` is a spanning path
of `pathCounterexampleGraph`. -/
theorem isMonoSpanningPathColoring_pathCounterexampleGraph :
    IsMonoSpanningPathColoring pathCounterexampleGraph pathCounterexampleColoring := by
  rw [isMonoSpanningPathColoring_def]
  intro k
  rw [colorClass_pathCounterexampleGraph k]
  fin_cases k
  · have hset : ({(0, 0), (0, 1), (0, 2)} : Set (Fin 3 × Fin 3)) = {(0, 1), (0, 0), (0, 2)} := by
      ext e; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    change IsSpanningPath (pathCounterexampleGraph.restrict {(0, 0), (0, 1), (0, 2)}) _
    rw [hset]
    exact isSpanningPath_restrict_of_chain vertexSet_pathCounterexampleGraph 0 2 3 1
      trivial trivial trivial (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp [Sym2.eq_swap])
  · exact isSpanningPath_restrict_of_chain vertexSet_pathCounterexampleGraph 0 1 2 3
      trivial trivial trivial (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp)
  · have hset : ({(2, 0), (2, 1), (2, 2)} : Set (Fin 3 × Fin 3)) = {(2, 0), (2, 2), (2, 1)} := by
      ext e; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    change IsSpanningPath (pathCounterexampleGraph.restrict {(2, 0), (2, 1), (2, 2)}) _
    rw [hset]
    exact isSpanningPath_restrict_of_chain vertexSet_pathCounterexampleGraph 0 3 2 1
      trivial trivial trivial (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by simp [Sym2.eq_swap]) (by simp [Sym2.eq_swap])

/-- Every color class of `(pathCounterexampleGraph, pathCounterexampleColoring)` is a spanning tree
of `pathCounterexampleGraph`. -/
theorem isMonoSpanningTreeColoring_pathCounterexampleGraph :
    IsMonoSpanningTreeColoring pathCounterexampleGraph pathCounterexampleColoring :=
  isMonoSpanningPathColoring_pathCounterexampleGraph.isMonoSpanningTreeColoring

/-- `pathCounterexampleGraph` is connected. -/
theorem connected_pathCounterexampleGraph : pathCounterexampleGraph.Connected :=
  isMonoSpanningTreeColoring_pathCounterexampleGraph.connected

/-! ### 4. Degree-3 Vertex Forcing and Refutation of Paths-to-Paths -/

private lemma degree_zero_pos_of_isSpanningTree {T : Graph (Fin 4) (Fin 3 × Fin 3)}
    (hT : T.IsSpanningTree pathCounterexampleGraph) : 1 ≤ T.degree 0 := by
  have hreach : T.Reachable 0 1 :=
    hT.isTree.connected.reachable (by rw [hT.vertexSet_eq]; trivial)
      (by rw [hT.vertexSet_eq]; trivial)
  obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hreach
  cases w with
  | @cons _ _ _ e h _ =>
    have hloop : T.Loopless := hT.isTree.loopless
    have hVfin : Finite V(T) := by
      rw [hT.vertexSet_eq, vertexSet_pathCounterexampleGraph]; infer_instance
    have hfin : (T.incidenceSet 0).Finite :=
      hT.isTree.finite_edgeSet.subset (T.incidenceSet_subset_edgeSet 0)
    rw [T.degree_eq_incidenceCount, T.incidenceCount_def]
    exact (Set.ncard_pos hfin).mpr ⟨e, (T.mem_incidenceSet 0 e).mpr h.inc_left⟩

/-- In any rainbow spanning path decomposition of
`(pathCounterexampleGraph, pathCounterexampleColoring)`, every rainbow spanning path `P ∈ D` has
degree `1` at vertex `0` (so `0` is an endpoint of every path in `D`). -/
theorem IsRainbowSpanningPathDecomp.degree_zero_eq_one_of_mem
    {D : Set (Graph (Fin 4) (Fin 3 × Fin 3))}
    (hD : IsRainbowSpanningPathDecomp pathCounterexampleGraph pathCounterexampleColoring D)
    {P : Graph (Fin 4) (Fin 3 × Fin 3)} (hP : P ∈ D) : P.degree 0 = 1 := by
  classical
  have hDT : IsRainbowSpanningTreeDecomp pathCounterexampleGraph pathCounterexampleColoring D :=
    hD.isRainbowSpanningTreeDecomp
  have hsum : pathCounterexampleGraph.degree 0 = ∑ Q ∈ hDT.finite.toFinset, Q.degree 0 :=
    hDT.degree_eq_sum 0
  rw [degree_pathCounterexampleGraph_zero] at hsum
  have hcard : hDT.finite.toFinset.card = 3 := by
    rw [hDT.card_toFinset, Fintype.card_fin]
  have hge : ∀ Q ∈ hDT.finite.toFinset, 1 ≤ Q.degree 0 := fun Q hQ ↦
    degree_zero_pos_of_isSpanningTree
      (hD.isRainbowSpanningPath_of_mem (hDT.finite.mem_toFinset.mp hQ)).isSpanningTree
  have hPmem : P ∈ hDT.finite.toFinset := hDT.finite.mem_toFinset.mpr hP
  have hrest_ge : (hDT.finite.toFinset.erase P).card ≤
      ∑ Q ∈ hDT.finite.toFinset.erase P, Q.degree 0 := by
    calc (hDT.finite.toFinset.erase P).card
        = ∑ _ ∈ hDT.finite.toFinset.erase P, 1 := by simp
      _ ≤ ∑ Q ∈ hDT.finite.toFinset.erase P, Q.degree 0 :=
        Finset.sum_le_sum fun Q hQ ↦ hge Q (Finset.mem_of_mem_erase hQ)
  have hsplit : P.degree 0 + ∑ Q ∈ hDT.finite.toFinset.erase P, Q.degree 0 = 3 := by
    rw [Finset.add_sum_erase hDT.finite.toFinset (fun Q ↦ Q.degree 0) hPmem, ← hsum]
  have hcard_erase : (hDT.finite.toFinset.erase P).card = 2 := by
    rw [Finset.card_erase_of_mem hPmem, hcard]
  have hPge : 1 ≤ P.degree 0 := hge P hPmem
  omega

/-- In any rainbow spanning path decomposition `D` of
`(pathCounterexampleGraph, pathCounterexampleColoring)`, the rainbow spanning path `P ∈ D`
containing the red edge `(0, 1)` (`{0, 2}`) has edge set equal to either
`{(0, 1), (1, 1), (2, 2)}` or `{(0, 1), (1, 2), (2, 1)}`. -/
theorem IsRainbowSpanningPathDecomp.edgeSet_eq_of_mem_zero_one
    {D : Set (Graph (Fin 4) (Fin 3 × Fin 3))}
    (hD : IsRainbowSpanningPathDecomp pathCounterexampleGraph pathCounterexampleColoring D)
    {P : Graph (Fin 4) (Fin 3 × Fin 3)} (hP : P ∈ D) (h01 : (0, 1) ∈ E(P)) :
    E(P) = {(0, 1), (1, 1), (2, 2)} ∨ E(P) = {(0, 1), (1, 2), (2, 1)} := by
  have hPpath : IsRainbowSpanningPath P pathCounterexampleGraph pathCounterexampleColoring :=
    hD.isRainbowSpanningPath_of_mem hP
  have hPtree : P.IsRainbowSpanningTree pathCounterexampleGraph pathCounterexampleColoring :=
    hPpath.isRainbowSpanningTree
  have hPle : P ≤ pathCounterexampleGraph := hPtree.le
  have hdeg0 : P.degree 0 = 1 := hD.degree_zero_eq_one_of_mem hP
  have hloopP : P.Loopless := hPtree.isTree.loopless
  have hsimpP : P.Simple := hPtree.isTree.simple
  have hinc01 : (0, 1) ∈ P.incidenceSet 0 := by
    rw [mem_incidenceSet, hPle.inc_congr h01, pathCounterexampleGraph_inc_iff]
    simp
  have hcard0 : (P.incidenceSet 0).ncard = 1 := by
    rwa [P.degree_eq_incidenceCount, P.incidenceCount_def] at hdeg0
  have hinc0_eq : P.incidenceSet 0 = {(0, 1)} := by
    obtain ⟨e, he⟩ := ncard_eq_one.mp hcard0
    rw [he] at hinc01 ⊢
    rw [mem_singleton_iff.mp hinc01]
  have hnot10 : (1, 0) ∉ E(P) := fun h10 ↦ by
    have hmem : (1, 0) ∈ P.incidenceSet 0 := by
      rw [mem_incidenceSet, hPle.inc_congr h10, pathCounterexampleGraph_inc_iff]
      simp
    rw [hinc0_eq, mem_singleton_iff] at hmem
    exact absurd hmem (by decide)
  have hnot20 : (2, 0) ∉ E(P) := fun h20 ↦ by
    have hmem : (2, 0) ∈ P.incidenceSet 0 := by
      rw [mem_incidenceSet, hPle.inc_congr h20, pathCounterexampleGraph_inc_iff]
      simp
    rw [hinc0_eq, mem_singleton_iff] at hmem
    exact absurd hmem (by decide)
  have hcard_col : Fintype.card (Fin 3) = V(pathCounterexampleGraph).ncard - 1 := by simp
  obtain ⟨e₁, ⟨he₁P, hce₁⟩, -⟩ :=
    isRainbowSpanningTree_existsUnique_mem_edgeSet_color hcard_col hPtree 1
  obtain ⟨e₂, ⟨he₂P, hce₂⟩, -⟩ :=
    isRainbowSpanningTree_existsUnique_mem_edgeSet_color hcard_col hPtree 2
  have he₁_cases : e₁ = (1, 1) ∨ e₁ = (1, 2) := by
    rcases e₁ with ⟨k₁, i₁⟩
    rw [pathCounterexampleColoring_apply] at hce₁
    subst hce₁
    fin_cases i₁
    · exact absurd he₁P hnot10
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he₂_cases : e₂ = (2, 1) ∨ e₂ = (2, 2) := by
    rcases e₂ with ⟨k₂, i₂⟩
    rw [pathCounterexampleColoring_apply] at hce₂
    subst hce₂
    fin_cases i₂
    · exact absurd he₂P hnot20
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htwo_opts :
      (e₁ = (1, 1) ∧ e₂ = (2, 2)) ∨ (e₁ = (1, 2) ∧ e₂ = (2, 1)) := by
    rcases he₁_cases with rfl | rfl <;> rcases he₂_cases with rfl | rfl
    · have l1 : P.IsLink (1, 1) 1 2 := (hPle.isLink_iff he₁P).mpr (by simp)
      have l2 : P.IsLink (2, 1) 1 2 := (hPle.isLink_iff he₂P).mpr (by simp)
      exact absurd (hsimpP.eq_of_isLink l1 l2) (by decide)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have l1 : P.IsLink (1, 2) 2 3 := (hPle.isLink_iff he₁P).mpr (by simp)
      have l2 : P.IsLink (2, 2) 2 3 := (hPle.isLink_iff he₂P).mpr (by simp)
      exact absurd (hsimpP.eq_of_isLink l1 l2) (by decide)
  have he₁₀ : (0, 1) ≠ e₁ := by rcases htwo_opts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have he₂₀ : (0, 1) ≠ e₂ := by rcases htwo_opts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have he₁₂ : e₁ ≠ e₂ := by rcases htwo_opts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hsubE : {(0, 1), e₁, e₂} ⊆ E(P) :=
    insert_subset h01 (insert_subset he₁P (singleton_subset_iff.mpr he₂P))
  have hVfin : Finite V(P) := by
    rw [hPtree.vertexSet_eq, vertexSet_pathCounterexampleGraph]; infer_instance
  have hEP_fin : E(P).Finite := hPtree.isTree.finite_edgeSet
  have hEP_card : E(P).ncard = 3 := by
    have hV := hPtree.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hPtree.vertexSet_eq, vertexSet_pathCounterexampleGraph, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at hV
    omega
  have hsub_card : ({(0, 1), e₁, e₂} : Set (Fin 3 × Fin 3)).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [he₁₀, he₂₀]) ((Set.finite_singleton e₂).insert e₁),
      ncard_pair he₁₂]
  have hEP_eq : E(P) = {(0, 1), e₁, e₂} :=
    (eq_of_subset_of_ncard_le hsubE (by rw [hEP_card, hsub_card]) hEP_fin).symm
  rcases htwo_opts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hEP_eq
  · exact Or.inr hEP_eq

/-- In any rainbow spanning path decomposition `D` of
`(pathCounterexampleGraph, pathCounterexampleColoring)`, the rainbow spanning path `P ∈ D`
containing the red edge `(0, 1)` (`{0, 2}`) is forced to be a spanning star centered at `2`. -/
theorem IsRainbowSpanningPathDecomp.isSpanningStarAt_two_of_mem
    {D : Set (Graph (Fin 4) (Fin 3 × Fin 3))}
    (hD : IsRainbowSpanningPathDecomp pathCounterexampleGraph pathCounterexampleColoring D)
    {P : Graph (Fin 4) (Fin 3 × Fin 3)} (hP : P ∈ D) (h01 : (0, 1) ∈ E(P)) :
    IsSpanningStarAt P pathCounterexampleGraph 2 := by
  have hPtree : P.IsRainbowSpanningTree pathCounterexampleGraph pathCounterexampleColoring :=
    (hD.isRainbowSpanningPath_of_mem hP).isRainbowSpanningTree
  have hPle : P ≤ pathCounterexampleGraph := hPtree.le
  have hopts := hD.edgeSet_eq_of_mem_zero_one hP h01
  have hinc2 : ∀ e ∈ E(P), P.Inc e 2 := fun e he ↦ by
    rw [hPle.inc_congr he, pathCounterexampleGraph_inc_iff]
    rcases hopts with hE | hE <;> rw [hE] at he <;> rcases he with rfl | rfl | rfl <;> simp
  exact (isSpanningStarAt_def P pathCounterexampleGraph 2).mpr
    ⟨hPtree.isSpanningTree, (isStarAt_def P 2).mpr
      ⟨hPtree.isTree, by rw [hPtree.vertexSet_eq]; trivial, hinc2⟩⟩

/-- `PathsToPaths` fails for `(pathCounterexampleGraph, pathCounterexampleColoring)`. -/
theorem not_pathsToPaths_pathCounterexampleGraph :
    ¬ PathsToPaths pathCounterexampleGraph pathCounterexampleColoring := by
  rw [pathsToPaths_def]
  rintro ⟨D, hD⟩
  have hcov : (⋃ P ∈ D, E(P)) = E(pathCounterexampleGraph) := hD.biUnion_edgeSet_eq
  have h01_mem : (0, 1) ∈ ⋃ P ∈ D, E(P) := by rw [hcov]; trivial
  obtain ⟨P, hPD, h01P⟩ := mem_iUnion₂.mp h01_mem
  have hPpath : IsSpanningPath P pathCounterexampleGraph :=
    (hD.isRainbowSpanningPath_of_mem hPD).isSpanningPath
  have hPstar : IsSpanningStarAt P pathCounterexampleGraph 2 :=
    hD.isSpanningStarAt_two_of_mem hPD h01P
  have h4 : 4 ≤ V(pathCounterexampleGraph).ncard := by simp
  exact hPpath.not_isStarAt_of_four_le h4 2 hPstar.isStarAt

/-- There is no family of `3` pairwise edge-disjoint rainbow spanning paths in
`(pathCounterexampleGraph, pathCounterexampleColoring)` (even without requiring edge coverage
upfront). -/
theorem not_exists_pairwise_disjoint_rainbowSpanningPath_pathCounterexampleGraph :
    ¬ ∃ P : Fin 3 → Graph (Fin 4) (Fin 3 × Fin 3),
      (∀ i : Fin 3,
        IsRainbowSpanningPath (P i) pathCounterexampleGraph pathCounterexampleColoring) ∧
      Pairwise (Disjoint on fun i : Fin 3 ↦ E(P i)) := by
  rintro ⟨P, hP, hdisj⟩
  have hTfam : IsRainbowSpanningTreeFamily pathCounterexampleGraph pathCounterexampleColoring P :=
    isRainbowSpanningTreeFamily_of_pairwise_disjoint
      isMonoSpanningTreeColoring_pathCounterexampleGraph
      (fun i ↦ (hP i).isRainbowSpanningTree) hdisj
  have hPfam : IsRainbowSpanningPathFamily pathCounterexampleGraph pathCounterexampleColoring P :=
    (isRainbowSpanningPathFamily_def _ _ _).mpr ⟨hP, hdisj, hTfam.iUnion_edgeSet_eq⟩
  have hcard : Fintype.card (Fin 3) = V(pathCounterexampleGraph).ncard - 1 := by simp
  exact not_pathsToPaths_pathCounterexampleGraph
    ((pathsToPaths_def _ _).mpr
      ⟨Set.range P, hPfam.isRainbowSpanningPathDecomp_range_of_card hcard⟩)

/-- There is no family of `3` pairwise edge-disjoint covering rainbow paths in
`(pathCounterexampleGraph, pathCounterexampleColoring)` even without assuming spanning upfront:
covering all `9` edges with `3` rainbow subgraphs forces each subgraph to have `3` edges, hence `4`
vertices, hence to be spanning. -/
theorem not_exists_covering_pairwise_disjoint_rainbowPath_pathCounterexampleGraph :
    ¬ ∃ P : Fin 3 → Graph (Fin 4) (Fin 3 × Fin 3),
      (∀ i : Fin 3, P i ≤ pathCounterexampleGraph ∧ IsPath (P i) ∧
        (P i).IsRainbow pathCounterexampleColoring) ∧
      Pairwise (Disjoint on fun i : Fin 3 ↦ E(P i)) ∧
      (⋃ i : Fin 3, E(P i)) = E(pathCounterexampleGraph) := by
  rintro ⟨P, hP, hdisj, hcov⟩
  have hle_three : ∀ i : Fin 3, E(P i).ncard ≤ 3 := fun i ↦ by
    have hVfin : Finite V(P i) := (Set.toFinite V(pathCounterexampleGraph)).subset
      (hP i).1.vertexSet_mono |>.to_subtype
    have hEfin : E(P i).Finite := (hP i).2.1.isTree.finite_edgeSet
    have hcard_img : (pathCounterexampleColoring '' E(P i)).ncard ≤ 3 :=
      (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans
        (by rw [Set.ncard_univ, Nat.card_fin])
    rwa [← (hP i).2.2.ncard_image_edgeSet]
  have hsum : ∑ i : Fin 3, E(P i).ncard = 9 := by
    have hEfin : ∀ i : Fin 3, E(P i).Finite := fun i ↦ Set.toFinite E(P i)
    have hcov_fin : (Finset.univ.biUnion fun i : Fin 3 ↦ (hEfin i).toFinset) = Finset.univ := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, Set.Finite.mem_toFinset, true_and, iff_true]
      exact Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ e)
    have hdisj_fin : Set.Pairwise (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
        (Disjoint on fun i : Fin 3 ↦ (hEfin i).toFinset) := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro e hi hj
      exact Set.disjoint_left.mp (hdisj hij)
        ((hEfin i).mem_toFinset.mp hi) ((hEfin j).mem_toFinset.mp hj)
    have hcard_sum : (Finset.univ.biUnion fun i : Fin 3 ↦ (hEfin i).toFinset).card =
        ∑ i : Fin 3, (hEfin i).toFinset.card := Finset.card_biUnion hdisj_fin
    rw [hcov_fin, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard_sum
    have hnc : ∀ i : Fin 3, E(P i).ncard = (hEfin i).toFinset.card := fun i ↦ by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    simp_rw [hnc]
    exact hcard_sum.symm
  have h_eq_three : ∀ i : Fin 3, E(P i).ncard = 3 := by
    have h0 := hle_three 0; have h1 := hle_three 1; have h2 := hle_three 2
    rw [Fin.sum_univ_three] at hsum
    intro i; fin_cases i
    · change E(P 0).ncard = 3; omega
    · change E(P 1).ncard = 3; omega
    · change E(P 2).ncard = 3; omega
  refine not_exists_pairwise_disjoint_rainbowSpanningPath_pathCounterexampleGraph ⟨P, fun i ↦ ?_,
    hdisj⟩
  have hVfin : Finite V(P i) := (Set.toFinite V(pathCounterexampleGraph)).subset
    (hP i).1.vertexSet_mono |>.to_subtype
  have hVnc : V(P i).ncard = 4 := by
    have htree := (hP i).2.1.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [h_eq_three i] at htree
    exact htree
  have hVeq : V(P i) = V(pathCounterexampleGraph) :=
    Set.eq_of_subset_of_ncard_le (hP i).1.vertexSet_mono
      (by rw [hVnc, vertexSet_pathCounterexampleGraph, Set.ncard_univ, Nat.card_fin])
      (Set.toFinite _)
  have hspan : P i ≤s pathCounterexampleGraph := ⟨(hP i).1, hVeq⟩
  have hST : (P i).IsSpanningTree pathCounterexampleGraph :=
    (isSpanningTree_def (P i) pathCounterexampleGraph).mpr ⟨hspan, (hP i).2.1.isTree⟩
  exact (isRainbowSpanningPath_def _ _ _).mpr
    ⟨(isSpanningPath_def _ _).mpr ⟨hST, fun _ hv ↦ (hP i).2.1.eDegree_le_two hv⟩, (hP i).2.2⟩

/-- There exists a connected `4`-vertex multigraph with a monochromatic spanning path `3`-coloring
for which `PathsToPaths` fails. -/
theorem exists_monoSpanningPathColoring_not_pathsToPaths :
    ∃ (G : Graph (Fin 4) (Fin 3 × Fin 3)) (c : Fin 3 × Fin 3 → Fin 3),
      G.Connected ∧ IsMonoSpanningPathColoring G c ∧ ¬ PathsToPaths G c :=
  ⟨pathCounterexampleGraph, pathCounterexampleColoring,
    connected_pathCounterexampleGraph,
    isMonoSpanningPathColoring_pathCounterexampleGraph,
    not_pathsToPaths_pathCounterexampleGraph⟩

private def singleEdgePath {α : Type*} {β : Type*}
    (G : Graph α β) (e : β) (a b : α) (_hne : a ≠ b) (_hlink : G.IsLink e a b) : Graph α β where
  vertexSet := {a, b}
  edgeSet := {e}
  IsLink e' x y := e' = e ∧ s(x, y) = s(a, b)
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hEq := h₁.2.trans h₂.2.symm
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink _ :=
    ⟨fun he ↦ ⟨a, b, he, rfl⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ x _ h := by
    have hx : x ∈ s(a, b) := by rw [← h.2]; exact Sym2.mem_mk_left x _
    simpa [Sym2.mem_iff] using hx

private lemma singleEdgePath_le {α β : Type*} {G : Graph α β} {e : β} {a b : α}
    (hne : a ≠ b) (hlink : G.IsLink e a b) :
    singleEdgePath G e a b hne hlink ≤ G where
  vertexSet_mono _ hx := by
    rcases hx with rfl | rfl
    exacts [hlink.left_mem, hlink.right_mem]
  isLink_mono {_ _ _} h := by
    rcases h with ⟨rfl, hxy⟩
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hlink, hlink.symm]

private lemma isPath_singleEdgePath {α β : Type*} {G : Graph α β} {e : β}
    {a b : α} (hne : a ≠ b) (hlink : G.IsLink e a b) :
    IsPath (singleEdgePath G e a b hne hlink) := by
  let P := singleEdgePath G e a b hne hlink
  have hPab : P.IsLink e a b := ⟨rfl, rfl⟩
  have hconn : P.Connected := by
    refine connected_iff_forall_reachable.mpr ⟨⟨a, Or.inl rfl⟩, fun x y hx hy ↦ ?_⟩
    have hax : P.Reachable a x := by
      rcases hx with rfl | rfl
      · exact Reachable.refl (Or.inl rfl)
      · exact hPab.reachable
    have hay : P.Reachable a y := by
      rcases hy with rfl | rfl
      · exact Reachable.refl (Or.inl rfl)
      · exact hPab.reachable
    exact hax.symm.trans hay
  have hVfin : Finite V(P) := ((Set.finite_singleton b).insert a).to_subtype
  have hEfin : Finite E(P) := (Set.finite_singleton e).to_subtype
  have hVcard : V(P).ncard = 2 := Set.ncard_pair hne
  have hEcard : E(P).ncard = 1 := Set.ncard_singleton e
  have htree : P.IsTree := (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ P hVfin hEfin).mpr
    ⟨hconn, by omega⟩
  refine (isPath_def P).mpr ⟨htree, fun v hv ↦ ?_⟩
  have hsub : P.incidenceSet v ⊆ {e} := fun e' ⟨_, he'⟩ ↦ he'.1
  have hloop : P.loopSet v = ∅ := by
    ext e'; simpa [mem_loopSet] using htree.loopless.not_isLoopAt e' v
  rw [P.eDegree_def, hloop, encard_empty, add_zero]
  exact (encard_le_encard hsub).trans (by rw [encard_singleton]; norm_num)

/-- When neither spanning nor edge coverage is required, `3` pairwise edge-disjoint rainbow
single-edge paths do exist in `(pathCounterexampleGraph, pathCounterexampleColoring)`. -/
theorem exists_three_disjoint_singleEdge_rainbowPath_pathCounterexampleGraph :
    ∃ P : Fin 3 → Graph (Fin 4) (Fin 3 × Fin 3),
      (∀ i : Fin 3, P i ≤ pathCounterexampleGraph ∧ IsPath (P i) ∧
        (P i).IsRainbow pathCounterexampleColoring) ∧
      Pairwise (Disjoint on fun i : Fin 3 ↦ E(P i)) := by
  let P0 := singleEdgePath pathCounterexampleGraph (0, 1) 0 2 (by decide) (by simp)
  let P1 := singleEdgePath pathCounterexampleGraph (1, 0) 0 1 (by decide) (by simp)
  let P2 := singleEdgePath pathCounterexampleGraph (2, 0) 0 3 (by decide) (by simp)
  let P : Fin 3 → Graph (Fin 4) (Fin 3 × Fin 3)
    | 0 => P0
    | 1 => P1
    | 2 => P2
  have hrain : ∀ (e : Fin 3 × Fin 3) (a b : Fin 4) (hne : a ≠ b)
      (hl : pathCounterexampleGraph.IsLink e a b),
      (singleEdgePath pathCounterexampleGraph e a b hne hl).IsRainbow
        pathCounterexampleColoring := fun e a b hne hl ↦ by
    rw [isRainbow_def]
    intro e₁ he₁ e₂ he₂ _
    have h₁ : e₁ = e := he₁
    have h₂ : e₂ = e := he₂
    exact h₁.trans h₂.symm
  refine ⟨P, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact ⟨singleEdgePath_le _ _, isPath_singleEdgePath _ _, hrain _ _ _ _ _⟩
    · exact ⟨singleEdgePath_le _ _, isPath_singleEdgePath _ _, hrain _ _ _ _ _⟩
    · exact ⟨singleEdgePath_le _ _, isPath_singleEdgePath _ _, hrain _ _ _ _ _⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro e hi hj
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | (have h₁ : e = _ := hi; have h₂ : e = _ := hj; exact absurd (h₁.symm.trans h₂) (by decide))

/-! ### 5. Existence of a Rainbow Spanning Tree Decomposition (Trees-to-Trees) -/

private lemma isRainbowSpanningTree_restrict_fin3 {F : Set (Fin 3 × Fin 3)}
    (hT : (pathCounterexampleGraph.restrict F).IsSpanningTree pathCounterexampleGraph)
    (hR : Set.InjOn pathCounterexampleColoring F) :
    (pathCounterexampleGraph.restrict F).IsRainbowSpanningTree
      pathCounterexampleGraph pathCounterexampleColoring :=
  ⟨hT, (isRainbow_restrict_of_subset (by simp)).mpr hR⟩

/-- `TreesToTrees` still holds on `(pathCounterexampleGraph, pathCounterexampleColoring)`:
taking the stars `{(0, 1), (1, 1), (2, 2)}` (centered at `2`) and `{(0, 2), (1, 2), (2, 0)}`
(centered at `3`) together with the path `{(0, 0), (1, 0), (2, 1)}` (`0 - 1 - 2 - 3`) yields `3`
pairwise edge-disjoint rainbow spanning trees. -/
theorem treesToTrees_pathCounterexampleGraph :
    TreesToTrees pathCounterexampleGraph pathCounterexampleColoring := by
  let E₀ : Set (Fin 3 × Fin 3) := {(0, 1), (1, 1), (2, 2)}
  let E₁ : Set (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 1)}
  let E₂ : Set (Fin 3 × Fin 3) := {(0, 2), (1, 2), (2, 0)}
  let F : Fin 3 → Graph (Fin 4) (Fin 3 × Fin 3) := fun i ↦ match i with
    | 0 => pathCounterexampleGraph.restrict E₀
    | 1 => pathCounterexampleGraph.restrict E₁
    | 2 => pathCounterexampleGraph.restrict E₂
  have _ : pathCounterexampleGraph.Loopless := loopless_pathCounterexampleGraph
  have hT₀ : (F 0).IsRainbowSpanningTree pathCounterexampleGraph pathCounterexampleColoring := by
    refine isRainbowSpanningTree_restrict_fin3 (isSpanningStarAt_restrict_of_loopless (r := 2)
      (by simp) (fun e he ↦ ?_) (fun v _ hv2 ↦ ?_)).isSpanningTree ?_
    · rcases he with rfl | rfl | rfl <;> rw [pathCounterexampleGraph_inc_iff] <;> simp
    · fin_cases v
      · exact ⟨(0, 1), ⟨mem_insert _ _, by simp⟩, fun e ⟨he, hl⟩ ↦ by
          rcases he with rfl | rfl | rfl <;> simp at hl ⊢⟩
      · exact ⟨(1, 1), ⟨mem_insert_of_mem _ (mem_insert _ _), by simp⟩, fun e ⟨he, hl⟩ ↦ by
          rcases he with rfl | rfl | rfl <;> simp at hl ⊢⟩
      · exact absurd rfl hv2
      · exact ⟨(2, 2), ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), by simp⟩,
          fun e ⟨he, hl⟩ ↦ by rcases he with rfl | rfl | rfl <;> simp at hl ⊢⟩
    · intro a ha b hb hab
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hab ⊢
  have hT₁ : (F 1).IsRainbowSpanningTree pathCounterexampleGraph pathCounterexampleColoring := by
    have hset : E₁ = {(1, 0), (2, 1), (0, 0)} := by
      ext e; simp only [E₁, mem_insert_iff, mem_singleton_iff]; tauto
    change (pathCounterexampleGraph.restrict E₁).IsRainbowSpanningTree _ _
    rw [hset]
    refine isRainbowSpanningTree_restrict_fin3
      (isSpanningPath_restrict_of_chain vertexSet_pathCounterexampleGraph 0 1 2 3
        trivial trivial trivial (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp) (by simp) (by simp)).isSpanningTree ?_
    intro a ha b hb hab
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hab ⊢
  have hT₂ : (F 2).IsRainbowSpanningTree pathCounterexampleGraph pathCounterexampleColoring := by
    refine isRainbowSpanningTree_restrict_fin3 (isSpanningStarAt_restrict_of_loopless (r := 3)
      (by simp) (fun e he ↦ ?_) (fun v _ hv3 ↦ ?_)).isSpanningTree ?_
    · rcases he with rfl | rfl | rfl <;> rw [pathCounterexampleGraph_inc_iff] <;> simp
    · fin_cases v
      · exact ⟨(2, 0), ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), by simp⟩,
          fun e ⟨he, hl⟩ ↦ by rcases he with rfl | rfl | rfl <;> simp at hl ⊢⟩
      · exact ⟨(0, 2), ⟨mem_insert _ _, by simp⟩, fun e ⟨he, hl⟩ ↦ by
          rcases he with rfl | rfl | rfl <;> simp at hl ⊢⟩
      · exact ⟨(1, 2), ⟨mem_insert_of_mem _ (mem_insert _ _), by simp⟩, fun e ⟨he, hl⟩ ↦ by
          rcases he with rfl | rfl | rfl <;> simp at hl ⊢⟩
      · exact absurd rfl hv3
    · intro a ha b hb hab
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hab ⊢
  have hT_all : ∀ i : Fin 3,
      (F i).IsRainbowSpanningTree pathCounterexampleGraph pathCounterexampleColoring := fun i ↦ by
    fin_cases i <;> [exact hT₀; exact hT₁; exact hT₂]
  have hdisj : Pairwise (Disjoint on fun i : Fin 3 ↦ E(F i)) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro e hei hej
    fin_cases i <;> fin_cases j <;> simp only [F, edgeSet_restrict, mem_inter_iff] at hei hej
    all_goals first
      | exact hij rfl
      | (rcases hei.2 with rfl | rfl | rfl <;> rcases hej.2 with h | h | h <;> simp at h)
  have hfam : IsRainbowSpanningTreeFamily pathCounterexampleGraph pathCounterexampleColoring F :=
    isRainbowSpanningTreeFamily_of_pairwise_disjoint
      isMonoSpanningTreeColoring_pathCounterexampleGraph hT_all hdisj
  have hcard : Fintype.card (Fin 3) = V(pathCounterexampleGraph).ncard - 1 := by simp
  exact (treesToTrees_def _ _).mpr
    ⟨Set.range F, hfam.isRainbowSpanningTreeDecomp_range_of_card hcard⟩

end Papers.arxiv_2310_19242

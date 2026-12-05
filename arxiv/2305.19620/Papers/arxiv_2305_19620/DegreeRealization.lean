module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Mostafa
   Tavakoli, "Graphs whose mixed metric dimension is equal to their order", arXiv:2305.19620,
   https://arxiv.org/abs/2305.19620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19620.Amalgamation

/-!
# Ribbon Families and Realization of Order and Maximum Degree (`arXiv:2305.19620`, §2)

This module formalizes the strong-product ribbon families $H_r$, $H_r^-$, $\Lambda_{k,r}$, and
$\Lambda_{k,r}^-$ and the realization theorem for the order and maximum degree of
max-mdim graphs from Section 2 of Ali Ghalavand, Sandi Klavžar, and Mostafa Tavakoli, *Graphs whose
mixed metric dimension is equal to their order* (`arXiv:2305.19620`):

1. **Ribbon and amalgamated families (`graphHr`, `graphHrMinus`, `graphLambda`,
   `graphLambdaMinus`)**: explicit constructions of $H_r = P_r \boxtimes K_2$, $H_r^-$,
   $\Lambda_{k,r} = A(H_r, e; K_k, f)$, and $\Lambda_{k,r}^- = A(H_r^-, e; K_k, f)$, with their
   connectivity, max-mdim property, vertex counts, and maximum degree $k + 1$ for $k \ge 4$.
2. **Order and maximum-degree realization**: sharp realization of connected max-mdim graphs on
   `Fin n` with maximum degree `t` for all `5 ≤ t` and `t < n`
   (`exists_connected_isMaxMdim_fin_and_maxDegree_eq`,
   `exists_connected_isMaxMdim_fin_maxDegree_eq_iff`,
   `exists_isMaxMdim_fin_maxDegree_eq_iff`), together with the boundary refutation at `n = t`
   (`maxDegree_ne_card_of_pos`, `not_exists_maxMdim_card_five_maxDegree_five`).

## Main declarations

* `Papers.arxiv_2305_19620.graphHr`, `Papers.arxiv_2305_19620.graphHrMinus`
* `Papers.arxiv_2305_19620.graphLambda`, `Papers.arxiv_2305_19620.graphLambdaMinus`
* `Papers.arxiv_2305_19620.maxDegree_graphLambda`,
  `Papers.arxiv_2305_19620.maxDegree_graphLambdaMinus`
* `Papers.arxiv_2305_19620.maxDegree_ne_card_of_pos`,
  `Papers.arxiv_2305_19620.not_exists_maxMdim_card_five_maxDegree_five`
* `Papers.arxiv_2305_19620.exists_connected_isMaxMdim_fin_and_maxDegree_eq`,
  `Papers.arxiv_2305_19620.exists_connected_isMaxMdim_fin_maxDegree_eq_iff`

## Source correspondence

* `main.tex` (`arXiv:2305.19620`):
  * Line 241 and lines 243–397: `graphHr`, `isMaxMdim_graphHr`, `graphHrMinus`,
    `isMaxMdim_graphHrMinus`, `graphLambda`, `isMaxMdim_graphLambda`, `maxDegree_graphLambda`,
    `graphLambdaMinus`, `isMaxMdim_graphLambdaMinus`, `maxDegree_graphLambdaMinus`.
  * Lines 236–238 and 399–403: `exists_connected_isMaxMdim_fin_and_maxDegree_eq`,
    `exists_connected_isMaxMdim_fin_maxDegree_eq_iff`,
    `exists_isMaxMdim_fin_and_maxDegree_eq`, `exists_isMaxMdim_fin_maxDegree_eq_iff`,
    `maxDegree_ne_card_of_pos`, `not_exists_maxMdim_card_five_maxDegree_five`.

## Formalization Notes

* `main.tex`, lines 236–238 (`arXiv:2305.19620`): the stated
  inequality $n \ge t \ge 5$ includes the boundary case $n = t$, for which no simple graph of order
  $n \ge 1$ can satisfy $\Delta(G) = n$ because looplessness forces $\Delta(G) \le n - 1$
  (`maxDegree_ne_card_of_pos`, `not_exists_maxMdim_card_five_maxDegree_five`). Moreover, the proof's
  parity parameterizations $r = (n - t + 3) / 2$ (when $n - t + 1$ is even) and
  $r = (n - t + 4) / 2$ (when $n - t + 1$ is odd) evaluate to $r = 2$ at $n = t + 1$ and $r = 3$ at
  $n = t + 2$ rather than $r \ge 4$. Both families $\Lambda_{k,r}$ ($r \ge 2$) and
  $\Lambda_{k,r}^-$ ($r \ge 3$) remain valid at those indices, yielding the sharp necessary and
  sufficient condition $n > t \ge 5$ (`exists_connected_isMaxMdim_fin_maxDegree_eq_iff`).
-/

public section

namespace Papers.arxiv_2305_19620

open SimpleGraph

/-! ### 1. Ribbon Graphs $H_r$, $H_r^-$ and Families $\Lambda_{k,r}$, $\Lambda_{k,r}^-$ -/

section RibbonAndLambdaFamilies

/-- Strong-product ribbon graph $H_r = P_r \boxtimes K_2$ on `Fin r × Fin 2`. -/
def graphHr (r : ℕ) : SimpleGraph (Fin r × Fin 2) :=
  pathGraph r ⊠ completeGraph (Fin 2)

/-- Definitional expansion of `graphHr r`. -/
theorem graphHr_def (r : ℕ) : graphHr r = pathGraph r ⊠ completeGraph (Fin 2) := by
  rfl

/-- Decidable adjacency on `graphHr r`. -/
instance instDecidableRelGraphHrAdj (r : ℕ) : DecidableRel (graphHr r).Adj :=
  fun p q ↦ inferInstanceAs (Decidable ((pathGraph r ⊠ completeGraph (Fin 2)).Adj p q))

/-- Adjacency characterization of `graphHr r`. -/
@[simp]
theorem graphHr_adj {r : ℕ} {p q : Fin r × Fin 2} :
    (graphHr r).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ (pathGraph r).Adj p.1 q.1) := by
  rw [graphHr_def, strongProd_adj]
  exact and_congr_right fun _ ↦ and_iff_left (eq_or_ne p.2 q.2)

/-- For `1 ≤ r`, the strong-product ribbon graph `graphHr r` is connected. -/
theorem graphHr_connected {r : ℕ} (hr : 1 ≤ r) : (graphHr r).Connected := by
  have hP : (pathGraph r).Connected := connected_pathGraph.mpr (by omega)
  have hK : (completeGraph (Fin 2)).Connected :=
    Connected.mk fun a b ↦ by fin_cases a <;> fin_cases b <;>
      first | exact Reachable.refl _ | exact Adj.reachable (by decide)
  rw [graphHr_def]
  exact SimpleGraph.Connected.strongProd hP hK

/-- Every vertex `(i, b)` of `graphHr r` has `(i, 1 - b)` as a maximal neighbor. -/
theorem isMaximalNeighbor_graphHr_flip (r : ℕ) (i : Fin r) (b : Fin 2) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (graphHr r) (i, b) (i, 1 - b) := by
  have hb : b ≠ 1 - b := by fin_cases b <;> decide
  refine ⟨graphHr_adj.mpr ⟨fun h ↦ hb (congrArg Prod.snd h), Or.inl rfl⟩, ?_⟩
  rintro ⟨j, c⟩ hij hjne
  exact graphHr_adj.mpr ⟨hjne.symm, (graphHr_adj.mp hij).2⟩

/-- Every ribbon graph `graphHr r` ($P_r \boxtimes K_2$) is a max-mdim graph. -/
theorem isMaxMdim_graphHr (r : ℕ) : IsMaxMdim (graphHr r) :=
  IsMaxMdim.of_forall_hasMaximalNeighbor fun ⟨i, b⟩ ↦
    ⟨(i, 1 - b), isMaximalNeighbor_graphHr_flip r i b⟩

/-- Lower-left corner vertex `(0, 0)` of `graphHr r` (`2 ≤ r`). -/
def graphHrLeft0 {r : ℕ} (hr : 2 ≤ r) : Fin r × Fin 2 := (⟨0, by omega⟩, 0)

/-- Upper-left corner vertex `(0, 1)` of `graphHr r` (`2 ≤ r`). -/
def graphHrLeft1 {r : ℕ} (hr : 2 ≤ r) : Fin r × Fin 2 := (⟨0, by omega⟩, 1)

/-- Definitional expansion of `graphHrLeft0`. -/
theorem graphHrLeft0_def {r : ℕ} (hr : 2 ≤ r) :
    graphHrLeft0 hr = ((⟨0, by omega⟩, 0) : Fin r × Fin 2) := by
  rfl

/-- Definitional expansion of `graphHrLeft1`. -/
theorem graphHrLeft1_def {r : ℕ} (hr : 2 ≤ r) :
    graphHrLeft1 hr = ((⟨0, by omega⟩, 1) : Fin r × Fin 2) := by
  rfl

/-- The two left-end vertices of `graphHr r` (`2 ≤ r`) are adjacent. -/
theorem graphHr_adj_left {r : ℕ} (hr : 2 ≤ r) :
    (graphHr r).Adj (graphHrLeft0 hr) (graphHrLeft1 hr) :=
  (isMaximalNeighbor_graphHr_flip r ⟨0, by omega⟩ 0).adj

/-- `graphHrLeft1 hr` is a maximal neighbor of `graphHrLeft0 hr` in `graphHr r`. -/
theorem isMaximalNeighbor_graphHr_left01 {r : ℕ} (hr : 2 ≤ r) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (graphHr r) (graphHrLeft0 hr) (graphHrLeft1 hr) :=
  isMaximalNeighbor_graphHr_flip r ⟨0, by omega⟩ 0

/-- `graphHrLeft0 hr` is a maximal neighbor of `graphHrLeft1 hr` in `graphHr r`. -/
theorem isMaximalNeighbor_graphHr_left10 {r : ℕ} (hr : 2 ≤ r) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (graphHr r) (graphHrLeft1 hr) (graphHrLeft0 hr) :=
  isMaximalNeighbor_graphHr_flip r ⟨0, by omega⟩ 1

private lemma ncard_closedNeighborSet_completeGraph_fin_two (b : Fin 2) :
    ((completeGraph (Fin 2)).closedNeighborSet b).ncard = 2 := by
  have huniv : (completeGraph (Fin 2)).closedNeighborSet b = Set.univ := by
    ext c
    simp only [mem_closedNeighborSet, Set.mem_univ, iff_true]
    exact (eq_or_ne c b).elim Or.inl fun h ↦ Or.inr h.symm
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma degree_graphHr_eq_closedNeighbor_pathGraph (r : ℕ) (p : Fin r × Fin 2) :
    (graphHr r).degree p = (((pathGraph r).neighborSet p.1).ncard + 1) * 2 - 1 := by
  rw [← ncard_neighborSet, graphHr_def, ncard_neighborSet_strongProd,
    ncard_closedNeighborSet_completeGraph_fin_two,
    ← ncard_neighborSet_add_one_eq_ncard_closedNeighborSet]

private lemma ncard_neighborSet_pathGraph_zero {r : ℕ} (hr : 2 ≤ r) :
    ((pathGraph r).neighborSet ⟨0, by omega⟩).ncard = 1 := by
  have hset : (pathGraph r).neighborSet ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  rw [hset, Set.ncard_singleton]

/-- For `2 ≤ r`, the lower-left vertex `graphHrLeft0 hr` of `graphHr r` has degree `3`. -/
theorem degree_graphHr_left0 {r : ℕ} (hr : 2 ≤ r) :
    (graphHr r).degree (graphHrLeft0 hr) = 3 := by
  rw [degree_graphHr_eq_closedNeighbor_pathGraph, graphHrLeft0_def,
    ncard_neighborSet_pathGraph_zero hr]

/-- For `2 ≤ r`, the upper-left vertex `graphHrLeft1 hr` of `graphHr r` has degree `3`. -/
theorem degree_graphHr_left1 {r : ℕ} (hr : 2 ≤ r) :
    (graphHr r).degree (graphHrLeft1 hr) = 3 := by
  rw [degree_graphHr_eq_closedNeighbor_pathGraph, graphHrLeft1_def,
    ncard_neighborSet_pathGraph_zero hr]

private lemma ncard_le_one_of_forall_eq {α : Type*} [Finite α] {s : Set α}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x = y) : s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (Set.ncard_le_ncard (fun y hy ↦ hs y hy x hx) (Set.toFinite _)).trans_eq
      (Set.ncard_singleton x)

/-- Every vertex of `graphHr r` has degree at most `5`. -/
theorem degree_graphHr_le_five (r : ℕ) (p : Fin r × Fin 2) :
    (graphHr r).degree p ≤ 5 := by
  rw [degree_graphHr_eq_closedNeighbor_pathGraph]
  have hsub : (pathGraph r).neighborSet p.1 ⊆
      {j : Fin r | p.1.val + 1 = j.val} ∪ {j : Fin r | j.val + 1 = p.1.val} :=
    fun _ hj ↦ pathGraph_adj.mp hj
  have hs1 : ({j : Fin r | p.1.val + 1 = j.val} : Set (Fin r)).ncard ≤ 1 :=
    ncard_le_one_of_forall_eq fun j₁ hj₁ j₂ hj₂ ↦ Fin.ext (by
      rw [Set.mem_ofPred_eq] at hj₁ hj₂; omega)
  have hs2 : ({j : Fin r | j.val + 1 = p.1.val} : Set (Fin r)).ncard ≤ 1 :=
    ncard_le_one_of_forall_eq fun j₁ hj₁ j₂ hj₂ ↦ Fin.ext (by
      rw [Set.mem_ofPred_eq] at hj₁ hj₂; omega)
  have hle : ((pathGraph r).neighborSet p.1).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hs1 hs2))
  omega

/-- Vertex subtype of $H_r^-$, obtained from `Fin r × Fin 2` by deleting the right-end corner
`(r - 1, 0)`. -/
abbrev GraphHrMinusVert (r : ℕ) : Type :=
  {p : Fin r × Fin 2 // ¬ (p.1.val + 1 = r ∧ p.2 = 0)}

/-- Induced subgraph $H_r^-$ of `graphHr r` obtained by removing a degree-`3` corner vertex. -/
def graphHrMinus (r : ℕ) : SimpleGraph (GraphHrMinusVert r) :=
  (graphHr r).induce {p : Fin r × Fin 2 | ¬ (p.1.val + 1 = r ∧ p.2 = 0)}

/-- Decidable adjacency on `graphHrMinus r`. -/
instance instDecidableRelGraphHrMinusAdj (r : ℕ) : DecidableRel (graphHrMinus r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((graphHr r).Adj u.val v.val))

/-- Adjacency characterization of `graphHrMinus r`. -/
@[simp]
theorem graphHrMinus_adj {r : ℕ} {u v : GraphHrMinusVert r} :
    (graphHrMinus r).Adj u v ↔ (graphHr r).Adj u.val v.val := by
  rfl

/-- For `1 ≤ r`, `GraphHrMinusVert r` has `2 * r - 1` vertices. -/
theorem card_graphHrMinusVert {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (GraphHrMinusVert r) = 2 * r - 1 := by
  let corner : Fin r × Fin 2 := (⟨r - 1, by omega⟩, 0)
  have heq : GraphHrMinusVert r ≃ {p : Fin r × Fin 2 // p ∉ ({corner} : Finset (Fin r × Fin 2))} :=
    Equiv.subtypeEquivRight fun ⟨i, b⟩ ↦ by
      simp only [Finset.mem_singleton, Prod.mk.injEq, corner, Fin.ext_iff]
      omega
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_singleton, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `2 ≤ r`, the punctured ribbon graph `graphHrMinus r` is connected. -/
theorem graphHrMinus_connected {r : ℕ} (hr : 2 ≤ r) : (graphHrMinus r).Connected := by
  let topVert : ∀ k : ℕ, k < r → GraphHrMinusVert r :=
    fun k hk ↦ ⟨(⟨k, hk⟩, 1), by simp⟩
  have htop : ∀ (k : ℕ) (hk : k < r),
      (graphHrMinus r).Reachable (topVert 0 (by omega)) (topVert k hk) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hstep : (graphHrMinus r).Adj (topVert k (by omega)) (topVert (k + 1) hk) := by
        rw [graphHrMinus_adj, graphHr_adj]
        exact ⟨by simp [topVert, Fin.ext_iff], Or.inr (pathGraph_adj.mpr (Or.inl rfl))⟩
      exact (ih (by omega)).trans hstep.reachable
  have hall : ∀ u : GraphHrMinusVert r, (graphHrMinus r).Reachable (topVert 0 (by omega)) u := by
    rintro ⟨⟨i, b⟩, hu⟩
    fin_cases b
    · have hadj : (graphHrMinus r).Adj (topVert i.val i.isLt) ⟨(i, 0), hu⟩ := by
        rw [graphHrMinus_adj, graphHr_adj]
        exact ⟨by simp [topVert], Or.inl rfl⟩
      exact (htop i.val i.isLt).trans hadj.reachable
    · exact htop i.val i.isLt
  have hne : Nonempty (GraphHrMinusVert r) := ⟨topVert 0 (by omega)⟩
  exact Connected.mk fun u v ↦ (hall u).symm.trans (hall v)

private lemma isMaximalNeighbor_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : S}
    (h : PaperLib.SimpleGraph.IsMaximalNeighbor G u.val v.val) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (G.induce S) u v :=
  ⟨h.adj, fun _ huz hzv ↦ h.adj_of_adj_ne huz (Subtype.coe_ne_coe.mpr hzv)⟩

/-- For `2 ≤ r`, the punctured ribbon graph `graphHrMinus r` ($H_r^-$) is a max-mdim graph. -/
theorem isMaxMdim_graphHrMinus {r : ℕ} (hr : 2 ≤ r) : IsMaxMdim (graphHrMinus r) := by
  refine IsMaxMdim.of_forall_hasMaximalNeighbor ?_
  rintro ⟨⟨i, b⟩, hu⟩
  by_cases hlast : i.val + 1 = r
  · have hb : b = 1 := by
      fin_cases b
      · exact absurd ⟨hlast, rfl⟩ hu
      · rfl
    subst hb
    let w : GraphHrMinusVert r := ⟨(⟨r - 2, by omega⟩, 0), fun ⟨h1, _⟩ ↦ by dsimp at h1; omega⟩
    refine ⟨w, isMaximalNeighbor_induce ⟨?_, ?_⟩⟩
    · rw [graphHr_adj]
      exact ⟨by simp [w], Or.inr (pathGraph_adj.mpr (Or.inr (by dsimp [w]; omega)))⟩
    · rintro ⟨j, c⟩ hij hjne
      rw [graphHr_adj] at hij ⊢
      refine ⟨hjne.symm, ?_⟩
      rcases hij.2 with hji | hpadj
      · have hij_val : i.val = j.val := congrArg Fin.val hji
        exact Or.inr (pathGraph_adj.mpr (Or.inl (by dsimp [w]; omega)))
      · dsimp only at hpadj
        rw [pathGraph_adj] at hpadj
        have hj : j.val = r - 2 := by have := j.isLt; omega
        exact Or.inl (Fin.ext (by dsimp [w]; omega))
  · let w : GraphHrMinusVert r := ⟨(i, 1 - b), by simp [hlast]⟩
    exact ⟨w, isMaximalNeighbor_induce (isMaximalNeighbor_graphHr_flip r i b)⟩

/-- Lower-left corner vertex `(0, 0)` of `graphHrMinus r` (`3 ≤ r`). -/
def graphHrMinusLeft0 {r : ℕ} (hr : 3 ≤ r) : GraphHrMinusVert r :=
  ⟨graphHrLeft0 (by omega), fun ⟨h1, _⟩ ↦ by rw [graphHrLeft0_def] at h1; dsimp at h1; omega⟩

/-- Upper-left corner vertex `(0, 1)` of `graphHrMinus r` (`3 ≤ r`). -/
def graphHrMinusLeft1 {r : ℕ} (hr : 3 ≤ r) : GraphHrMinusVert r :=
  ⟨graphHrLeft1 (by omega), by rw [graphHrLeft1_def]; simp⟩

/-- Definitional expansion of `graphHrMinusLeft0` on underlying coordinates. -/
theorem graphHrMinusLeft0_val {r : ℕ} (hr : 3 ≤ r) :
    (graphHrMinusLeft0 hr).val = graphHrLeft0 (by omega) := by
  rfl

/-- Definitional expansion of `graphHrMinusLeft1` on underlying coordinates. -/
theorem graphHrMinusLeft1_val {r : ℕ} (hr : 3 ≤ r) :
    (graphHrMinusLeft1 hr).val = graphHrLeft1 (by omega) := by
  rfl

/-- The two left-end vertices of `graphHrMinus r` (`3 ≤ r`) are adjacent. -/
theorem graphHrMinus_adj_left {r : ℕ} (hr : 3 ≤ r) :
    (graphHrMinus r).Adj (graphHrMinusLeft0 hr) (graphHrMinusLeft1 hr) := by
  rw [graphHrMinus_adj, graphHrMinusLeft0_val, graphHrMinusLeft1_val]
  exact graphHr_adj_left (by omega)

/-- `graphHrMinusLeft1 hr` is a maximal neighbor of `graphHrMinusLeft0 hr` in `graphHrMinus r`. -/
theorem isMaximalNeighbor_graphHrMinus_left01 {r : ℕ} (hr : 3 ≤ r) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (graphHrMinus r)
      (graphHrMinusLeft0 hr) (graphHrMinusLeft1 hr) :=
  isMaximalNeighbor_induce (by
    rw [graphHrMinusLeft0_val, graphHrMinusLeft1_val]
    exact isMaximalNeighbor_graphHr_left01 (by omega))

/-- `graphHrMinusLeft0 hr` is a maximal neighbor of `graphHrMinusLeft1 hr` in `graphHrMinus r`. -/
theorem isMaximalNeighbor_graphHrMinus_left10 {r : ℕ} (hr : 3 ≤ r) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (graphHrMinus r)
      (graphHrMinusLeft1 hr) (graphHrMinusLeft0 hr) :=
  isMaximalNeighbor_induce (by
    rw [graphHrMinusLeft0_val, graphHrMinusLeft1_val]
    exact isMaximalNeighbor_graphHr_left10 (by omega))

private lemma degree_graphHrMinus_eq_of_fst_eq_zero {r : ℕ} (hr : 3 ≤ r)
    (u : GraphHrMinusVert r) (hu0 : u.val.1.val = 0) :
    (graphHrMinus r).degree u = (graphHr r).degree u.val := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have himg : Subtype.val '' (graphHrMinus r).neighborSet u = (graphHr r).neighborSet u.val := by
    ext q; constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hq
      have hqmem : ¬ (q.1.val + 1 = r ∧ q.2 = 0) := by
        rcases (graphHr_adj.mp hq).2 with h1 | h1
        · have hq0 : q.1.val = 0 := by rw [← h1, hu0]
          omega
        · have hq1 := pathGraph_adj.mp h1; omega
      exact ⟨⟨q, hqmem⟩, hq, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- For `3 ≤ r`, the lower-left vertex `graphHrMinusLeft0 hr` of `graphHrMinus r` has degree `3`. -/
theorem degree_graphHrMinus_left0 {r : ℕ} (hr : 3 ≤ r) :
    (graphHrMinus r).degree (graphHrMinusLeft0 hr) = 3 := by
  have hu0 : (graphHrMinusLeft0 hr).val.1.val = 0 := by
    rw [graphHrMinusLeft0_val, graphHrLeft0_def]
  rw [degree_graphHrMinus_eq_of_fst_eq_zero hr _ hu0, graphHrMinusLeft0_val]
  exact degree_graphHr_left0 (by omega)

/-- For `3 ≤ r`, the upper-left vertex `graphHrMinusLeft1 hr` of `graphHrMinus r` has degree `3`. -/
theorem degree_graphHrMinus_left1 {r : ℕ} (hr : 3 ≤ r) :
    (graphHrMinus r).degree (graphHrMinusLeft1 hr) = 3 := by
  have hu0 : (graphHrMinusLeft1 hr).val.1.val = 0 := by
    rw [graphHrMinusLeft1_val, graphHrLeft1_def]
  rw [degree_graphHrMinus_eq_of_fst_eq_zero hr _ hu0, graphHrMinusLeft1_val]
  exact degree_graphHr_left1 (by omega)

/-- Every vertex of `graphHrMinus r` has degree at most `5`. -/
theorem degree_graphHrMinus_le_five (r : ℕ) (u : GraphHrMinusVert r) :
    (graphHrMinus r).degree u ≤ 5 := by
  have hsub : Subtype.val '' (graphHrMinus r).neighborSet u ⊆ (graphHr r).neighborSet u.val := by
    rintro _ ⟨v, hv, rfl⟩; exact hv
  have hle : (graphHrMinus r).degree u ≤ (graphHr r).degree u.val := by
    rw [← ncard_neighborSet, ← ncard_neighborSet,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact hle.trans (degree_graphHr_le_five r u.val)

/-- First fixed endpoint `0` of the distinguished edge in `completeGraph (Fin k)` (`2 ≤ k`). -/
def completeV0 {k : ℕ} (hk : 2 ≤ k) : Fin k := ⟨0, by omega⟩

/-- Second fixed endpoint `1` of the distinguished edge in `completeGraph (Fin k)` (`2 ≤ k`). -/
def completeV1 {k : ℕ} (hk : 2 ≤ k) : Fin k := ⟨1, by omega⟩

/-- Adjacency of the distinguished edge `{0, 1}` in `completeGraph (Fin k)` (`2 ≤ k`). -/
theorem completeEdgeAdj {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin k)).Adj (completeV0 hk) (completeV1 hk) := by
  simp [completeV0, completeV1, Fin.ext_iff]

private lemma completeGraph_connected_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin k)).Connected := by
  have hne : Nonempty (Fin k) := ⟨completeV0 hk⟩
  exact Connected.mk fun u v ↦
    (eq_or_ne u v).elim (fun h ↦ h ▸ Reachable.refl u) fun h ↦ Adj.reachable h

private lemma isMaximalNeighbor_completeGraph_of_adj {k : ℕ} {u v : Fin k}
    (huv : (completeGraph (Fin k)).Adj u v) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (completeGraph (Fin k)) u v :=
  ⟨huv, fun _ _ hzv ↦ hzv.symm⟩

private lemma degree_completeGraph_fin (k : ℕ) (w : Fin k) :
    (completeGraph (Fin k)).degree w = k - 1 := by
  rw [← ncard_neighborSet]
  have hset : (completeGraph (Fin k)).neighborSet w = {w}ᶜ := by ext z; simp [eq_comm]
  rw [hset, Set.ncard_compl ({w} : Set (Fin k)), Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma maxDegree_edgeAmalg_completeGraph {U : Type*} [Fintype U] [DecidableEq U]
    {L : SimpleGraph U} [DecidableRel L.Adj] {u₀ u₁ : U} (hu : L.Adj u₀ u₁)
    (hdeg₀ : L.degree u₀ = 3) (hdeg₁ : L.degree u₁ = 3) (hdeg_le : ∀ x : U, L.degree x ≤ 5)
    {k : ℕ} (hk : 2 ≤ k) (hk4 : 4 ≤ k) :
    (edgeAmalg hu (completeEdgeAdj hk)).maxDegree = k + 1 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ (k + 1) fun p ↦ ?_
    rcases edgeAmalgVert_cases hu (completeEdgeAdj hk) p with ⟨x, rfl⟩ | ⟨y, hy, hy', rfl⟩
    · by_cases hx0 : x = u₀
      · subst x; rw [degree_edgeAmalg_inl_fst, hdeg₀, degree_completeGraph_fin]; omega
      · by_cases hx1 : x = u₁
        · subst x; rw [degree_edgeAmalg_inl_snd, hdeg₁, degree_completeGraph_fin]; omega
        · rw [degree_edgeAmalg_inl_of_ne _ _ hx0 hx1]
          have h5 := hdeg_le x; omega
    · rw [degree_edgeAmalg_inr_of_ne _ _ hy hy', degree_completeGraph_fin]; omega
  · have hdeg : (edgeAmalg hu (completeEdgeAdj hk)).degree
        (edgeAmalgInl hu (completeEdgeAdj hk) u₀) = k + 1 := by
      rw [degree_edgeAmalg_inl_fst, hdeg₀, degree_completeGraph_fin]; omega
    exact hdeg ▸ degree_le_maxDegree _ _

/-- Vertex type of the edge-amalgamated graph $\Lambda_{k,r} = A(H_r, e; K_k, f)$ (`2 ≤ k`,
`2 ≤ r`). -/
abbrev GraphLambdaVert {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) : Type :=
  EdgeAmalgVert (graphHr_adj_left hr) (completeEdgeAdj hk)

/-- The edge-amalgamated graph $\Lambda_{k,r} = A(H_r, e; K_k, f)$ obtained by identifying the
left-end degree-`3` edge of $H_r$ with an edge of $K_k$. -/
def graphLambda {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) : SimpleGraph (GraphLambdaVert hk hr) :=
  edgeAmalg (graphHr_adj_left hr) (completeEdgeAdj hk)

/-- Definitional expansion of `graphLambda hk hr`. -/
theorem graphLambda_def {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    graphLambda hk hr = edgeAmalg (graphHr_adj_left hr) (completeEdgeAdj hk) := by
  rfl

/-- Decidable adjacency on `graphLambda hk hr`. -/
instance instDecidableRelGraphLambdaAdj {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    DecidableRel (graphLambda hk hr).Adj :=
  inferInstanceAs (DecidableRel (edgeAmalg (graphHr_adj_left hr) (completeEdgeAdj hk)).Adj)

/-- Order of $\Lambda_{k,r}$: `Fintype.card (GraphLambdaVert hk hr) = k + 2 * r - 2`. -/
theorem card_graphLambdaVert {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Fintype.card (GraphLambdaVert hk hr) = k + 2 * r - 2 := by
  rw [card_edgeAmalgVert, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Every graph `graphLambda hk hr` ($\Lambda_{k,r}$ with `2 ≤ k` and `2 ≤ r`) is connected. -/
theorem graphLambda_connected {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    (graphLambda hk hr).Connected := by
  rw [graphLambda_def]
  exact Connected.edgeAmalg (graphHr_adj_left hr) (completeEdgeAdj hk)
    (graphHr_connected (by omega)) (completeGraph_connected_of_two_le hk)

/-- Every graph `graphLambda hk hr` ($\Lambda_{k,r}$ with `2 ≤ k` and `2 ≤ r`) is a max-mdim
graph. -/
theorem isMaxMdim_graphLambda {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    IsMaxMdim (graphLambda hk hr) := by
  have hnt : Nontrivial (Fin k) := ⟨completeV0 hk, completeV1 hk, (completeEdgeAdj hk).ne⟩
  rw [graphLambda_def]
  exact isMaxMdim_edgeAmalg (graphHr_adj_left hr) (completeEdgeAdj hk)
    (isMaxMdim_graphHr r) isMaxMdim_completeGraph
    (isMaximalNeighbor_graphHr_left01 hr) (isMaximalNeighbor_graphHr_left10 hr)
    (isMaximalNeighbor_completeGraph_of_adj (completeEdgeAdj hk))
    (isMaximalNeighbor_completeGraph_of_adj (completeEdgeAdj hk).symm)

/-- For `4 ≤ k` and `2 ≤ r`, `graphLambda` ($\Lambda_{k,r}$) has maximum degree `k + 1`. -/
theorem maxDegree_graphLambda {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hk4 : 4 ≤ k) :
    (graphLambda hk hr).maxDegree = k + 1 :=
  maxDegree_edgeAmalg_completeGraph (graphHr_adj_left hr)
    (degree_graphHr_left0 hr) (degree_graphHr_left1 hr) (degree_graphHr_le_five r) hk hk4

/-- Vertex type of the edge-amalgamated graph $\Lambda_{k,r}^- = A(H_r^-, e; K_k, f)$ (`2 ≤ k`,
`3 ≤ r`). -/
abbrev GraphLambdaMinusVert {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) : Type :=
  EdgeAmalgVert (graphHrMinus_adj_left hr) (completeEdgeAdj hk)

/-- The edge-amalgamated graph $\Lambda_{k,r}^- = A(H_r^-, e; K_k, f)$ obtained by identifying the
left-end degree-`3` edge of $H_r^-$ with an edge of $K_k$. -/
def graphLambdaMinus {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    SimpleGraph (GraphLambdaMinusVert hk hr) :=
  edgeAmalg (graphHrMinus_adj_left hr) (completeEdgeAdj hk)

/-- Definitional expansion of `graphLambdaMinus hk hr`. -/
theorem graphLambdaMinus_def {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    graphLambdaMinus hk hr = edgeAmalg (graphHrMinus_adj_left hr) (completeEdgeAdj hk) := by
  rfl

/-- Decidable adjacency on `graphLambdaMinus hk hr`. -/
instance instDecidableRelGraphLambdaMinusAdj {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    DecidableRel (graphLambdaMinus hk hr).Adj :=
  inferInstanceAs (DecidableRel (edgeAmalg (graphHrMinus_adj_left hr) (completeEdgeAdj hk)).Adj)

/-- Order of $\Lambda_{k,r}^-$: `Fintype.card (GraphLambdaMinusVert hk hr) = k + 2 * r - 3`. -/
theorem card_graphLambdaMinusVert {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    Fintype.card (GraphLambdaMinusVert hk hr) = k + 2 * r - 3 := by
  rw [card_edgeAmalgVert, card_graphHrMinusVert (by omega), Fintype.card_fin]
  omega

/-- Every graph `graphLambdaMinus hk hr` ($\Lambda_{k,r}^-$ with `2 ≤ k` and `3 ≤ r`) is
connected. -/
theorem graphLambdaMinus_connected {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    (graphLambdaMinus hk hr).Connected := by
  rw [graphLambdaMinus_def]
  exact Connected.edgeAmalg (graphHrMinus_adj_left hr) (completeEdgeAdj hk)
    (graphHrMinus_connected (by omega)) (completeGraph_connected_of_two_le hk)

/-- Every graph `graphLambdaMinus hk hr` ($\Lambda_{k,r}^-$ with `2 ≤ k` and `3 ≤ r`) is a max-mdim
graph. -/
theorem isMaxMdim_graphLambdaMinus {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    IsMaxMdim (graphLambdaMinus hk hr) := by
  have hnt : Nontrivial (Fin k) := ⟨completeV0 hk, completeV1 hk, (completeEdgeAdj hk).ne⟩
  rw [graphLambdaMinus_def]
  exact isMaxMdim_edgeAmalg (graphHrMinus_adj_left hr) (completeEdgeAdj hk)
    (isMaxMdim_graphHrMinus (by omega)) isMaxMdim_completeGraph
    (isMaximalNeighbor_graphHrMinus_left01 hr) (isMaximalNeighbor_graphHrMinus_left10 hr)
    (isMaximalNeighbor_completeGraph_of_adj (completeEdgeAdj hk))
    (isMaximalNeighbor_completeGraph_of_adj (completeEdgeAdj hk).symm)

/-- For `4 ≤ k` and `3 ≤ r`, `graphLambdaMinus` ($\Lambda_{k,r}^-$) has maximum degree `k + 1`. -/
theorem maxDegree_graphLambdaMinus {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (hk4 : 4 ≤ k) :
    (graphLambdaMinus hk hr).maxDegree = k + 1 :=
  maxDegree_edgeAmalg_completeGraph (graphHrMinus_adj_left hr)
    (degree_graphHrMinus_left0 hr) (degree_graphHrMinus_left1 hr)
    (degree_graphHrMinus_le_five r) hk hk4

end RibbonAndLambdaFamilies

/-! ### 2. Order and Maximum-Degree Realization and Boundary Refutation at $n = t$ -/

section DegreeRealization

/-- No nonempty finite simple graph can have maximum degree equal to its order `Fintype.card V`. -/
theorem maxDegree_ne_card_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) :
    G.maxDegree ≠ Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  exact G.maxDegree_lt_card_verts.ne

/-- Boundary counterexample at `n = t = 5`: on any `5`-vertex type `V`, there is no simple
max-mdim graph `G` with `G.maxDegree = 5`. -/
theorem not_exists_maxMdim_card_five_maxDegree_five {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 5) :
    ¬ ∃ (G : SimpleGraph V) (hD : DecidableRel G.Adj),
      IsMaxMdim G ∧ @SimpleGraph.maxDegree V G inferInstance hD = 5 := by
  rintro ⟨G, hD, _, hdeg⟩
  exact @maxDegree_ne_card_of_pos V inferInstance G hD (by omega) (hdeg.trans hcard.symm)

private lemma exists_fin_of_card_eq {U : Type*} [Fintype U] (L : SimpleGraph U)
    [DecidableRel L.Adj] {n t : ℕ} (hcard : Fintype.card U = n)
    (hConn : L.Connected) (hMax : IsMaxMdim L) (hDeg : L.maxDegree = t) :
    ∃ (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      G.Connected ∧ IsMaxMdim G ∧ @SimpleGraph.maxDegree (Fin n) G inferInstance hD = t := by
  let e : Fin n ≃ U := ((Fintype.equivFin U).trans (finCongr hcard)).symm
  let hD : DecidableRel (L.comap e).Adj := fun i j ↦ inferInstanceAs (Decidable (L.Adj (e i) (e j)))
  let iso : L.comap e ≃g L := ⟨e, Iff.rfl⟩
  have hGConn : (L.comap e).Connected := by
    have : Nonempty (Fin n) := ⟨e.symm hConn.nonempty.some⟩
    refine Connected.mk fun i j ↦ ?_
    have hr : (L.comap e).Reachable (e.symm (e i)) (e.symm (e j)) :=
      (hConn (e i) (e j)).map iso.symm.toHom
    simpa only [Equiv.symm_apply_apply] using hr
  have hGMax : IsMaxMdim (L.comap e) := (Iso.isMaxMdim_iff iso).mpr hMax
  have hGDeg : @SimpleGraph.maxDegree (Fin n) (L.comap e) inferInstance hD = t := by
    have heq := @SimpleGraph.Iso.maxDegree_eq (Fin n) (L.comap e) U L inferInstance hD
      inferInstance inferInstance iso
    exact heq.trans hDeg
  exact ⟨L.comap e, hD, hGConn, hGMax, hGDeg⟩

/-- For every `n` and `t` satisfying `5 ≤ t` and `t < n`, there exists a connected max-mdim simple
graph on `Fin n` whose maximum degree equals `t`. -/
theorem exists_connected_isMaxMdim_fin_and_maxDegree_eq {n t : ℕ} (ht : 5 ≤ t) (htn : t < n) :
    ∃ (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      G.Connected ∧ IsMaxMdim G ∧ @SimpleGraph.maxDegree (Fin n) G inferInstance hD = t := by
  have hk : 2 ≤ t - 1 := by omega
  have hk4 : 4 ≤ t - 1 := by omega
  rcases Nat.even_or_odd (n - t + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hr : 2 ≤ (n - t + 3) / 2 := by omega
    refine exists_fin_of_card_eq (graphLambda hk hr) ?_
      (graphLambda_connected hk hr) (isMaxMdim_graphLambda hk hr) ?_
    · rw [card_graphLambdaVert hk hr]; omega
    · rw [maxDegree_graphLambda hk hr hk4]; omega
  · have hr : 3 ≤ (n - t + 4) / 2 := by omega
    refine exists_fin_of_card_eq (graphLambdaMinus hk hr) ?_
      (graphLambdaMinus_connected hk hr) (isMaxMdim_graphLambdaMinus hk hr) ?_
    · rw [card_graphLambdaMinusVert hk hr]; omega
    · rw [maxDegree_graphLambdaMinus hk hr hk4]; omega

/-- For `5 ≤ t`, a connected max-mdim simple graph on `Fin n` with maximum degree `t` exists if and
only if `t < n`. -/
theorem exists_connected_isMaxMdim_fin_maxDegree_eq_iff {n t : ℕ} (ht : 5 ≤ t) :
    (∃ (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      G.Connected ∧ IsMaxMdim G ∧ @SimpleGraph.maxDegree (Fin n) G inferInstance hD = t) ↔
      t < n := by
  constructor
  · rintro ⟨G, hD, hConn, _, hDeg⟩
    have : Nonempty (Fin n) := hConn.nonempty
    have hlt := @SimpleGraph.maxDegree_lt_card_verts (Fin n) G inferInstance hD this
    rw [hDeg, Fintype.card_fin] at hlt
    exact hlt
  · exact exists_connected_isMaxMdim_fin_and_maxDegree_eq ht

/-- For every `n` and `t` satisfying `5 ≤ t` and `t < n`, there exists a max-mdim simple graph on
`Fin n` whose maximum degree equals `t`. -/
theorem exists_isMaxMdim_fin_and_maxDegree_eq {n t : ℕ} (ht : 5 ≤ t) (htn : t < n) :
    ∃ (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      IsMaxMdim G ∧ @SimpleGraph.maxDegree (Fin n) G inferInstance hD = t := by
  rcases exists_connected_isMaxMdim_fin_and_maxDegree_eq ht htn with ⟨G, hD, _, hMax, hDeg⟩
  exact ⟨G, hD, hMax, hDeg⟩

/-- For `5 ≤ t`, a max-mdim simple graph on `Fin n` with maximum degree `t` exists if and only if
`t < n`. -/
theorem exists_isMaxMdim_fin_maxDegree_eq_iff {n t : ℕ} (ht : 5 ≤ t) :
    (∃ (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      IsMaxMdim G ∧ @SimpleGraph.maxDegree (Fin n) G inferInstance hD = t) ↔ t < n := by
  constructor
  · rintro ⟨G, hD, _, hDeg⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 := @SimpleGraph.maxDegree_of_subsingleton (Fin 0) G inferInstance hD inferInstance
      omega
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hlt := @SimpleGraph.maxDegree_lt_card_verts (Fin n) G inferInstance hD this
      rw [hDeg, Fintype.card_fin] at hlt
      exact hlt
  · exact exists_isMaxMdim_fin_and_maxDegree_eq ht

end DegreeRealization

end Papers.arxiv_2305_19620

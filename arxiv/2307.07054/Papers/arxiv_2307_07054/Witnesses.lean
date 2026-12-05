module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.Defs

/-!
# Edge Witness Families and Fundamental Building Blocks

This module formalizes $e$-witness families and the three witness-family building blocks for local
edge elimination in the symmetric traveling salesman problem (TSP) from Cook, Helsgaun, Hougardy,
and Schroeder (`arXiv:2307.07054v1`), proved under standard Lean axioms:

1. **$e$-witness families (`Papers.arxiv_2307_07054.IsEdgeWitnessFamily`, Section 1.1)**:
   families $\mathcal{Q} = \{F_1, \dots, F_q\}$ of edge subsets $F_i \subseteq E(G)$ with
   $e \in F_i$ such that every tour containing $e$ contains at least one $F_i \in \mathcal{Q}$,
   the fundamental witness-family edge elimination theorem
   (`isEliminatedEdge_of_isEdgeWitnessFamily`), and step-by-step witness-family refinement
   (`IsEdgeWitnessFamily.refine`, `IsEdgeWitnessFamily.erase_of_not_subset_tour`).
2. **The three witness-family building blocks (Section 1.1, Examples 1–3)**:
   * **Example 1 ($e$-centered paths and subwalks of length $t$, lines 162–165)**:
     the 1-indexed center position $\lceil t/2 \rceil$ (`ceilHalf`) and 0-indexed list index
     `centerEdgeIdx`, $e$-centered paths (`Walk.IsCenteredPath`) and $e$-centered tour subwalks
     (`Walk.IsCenteredSubwalk`), the finite families `centeredPathWitnessFamily` and
     `centeredSubwalkWitnessFamily`, and the theorems that they form $e$-witness families for
     $1 \le t < |V|$ (`isEdgeWitnessFamily_centeredPathWitnessFamily`) and $1 \le t \le |V|$
     (`isEdgeWitnessFamily_centeredSubwalkWitnessFamily`).
   * **Example 2 (second edge at an endpoint, lines 166–168)**:
     `endpointWitnessFamily G a b` consisting of `{s(a, b), s(a, x)}` for all neighbors $x \ne b$
     of $a$, and `isEdgeWitnessFamily_endpointWitnessFamily`.
   * **Example 3 (pair of edges at a non-endpoint vertex, lines 170–171)**:
     `vertexPairWitnessFamily G e v` consisting of `{e, s(v, x), s(v, y)}` for all pairs of
     distinct neighbors $x, y$ of $v$, `isEdgeWitnessFamily_vertexPairWitnessFamily`, and
     `card_eq_three_of_mem_vertexPairWitnessFamily` when $v \notin e$.

## Main declarations

* `Papers.arxiv_2307_07054.IsEdgeWitnessFamily`: An $e$-witness family in `G`.
* `Papers.arxiv_2307_07054.isEliminatedEdge_of_isEdgeWitnessFamily`: Edge elimination via an
  $e$-witness family of incompatible edge sets.
* `Papers.arxiv_2307_07054.IsEdgeWitnessFamily.refine`: Refining an $e$-witness family by
  replacing a member $F_0$ with a sub-family covering all tours containing $F_0$.
* `Papers.arxiv_2307_07054.ceilHalf`, `Papers.arxiv_2307_07054.centerEdgeIdx`: 1-indexed and
  0-indexed center-edge positions $\lceil t/2 \rceil$ and $\lceil t/2 \rceil - 1$ for a path of
  length $t$.
* `Papers.arxiv_2307_07054.Walk.IsCenteredPath`,
  `Papers.arxiv_2307_07054.Walk.IsCenteredSubwalk`: $e$-centered paths and $e$-centered tour
  subwalks of length $t$.
* `Papers.arxiv_2307_07054.centeredPathWitnessFamily`,
  `Papers.arxiv_2307_07054.centeredSubwalkWitnessFamily`,
  `Papers.arxiv_2307_07054.isEdgeWitnessFamily_centeredPathWitnessFamily`,
  `Papers.arxiv_2307_07054.isEdgeWitnessFamily_centeredSubwalkWitnessFamily`: Example 1 witness
  families.
* `Papers.arxiv_2307_07054.endpointWitnessFamily`,
  `Papers.arxiv_2307_07054.isEdgeWitnessFamily_endpointWitnessFamily`: Example 2 witness family
  at an endpoint of $e = ab$.
* `Papers.arxiv_2307_07054.vertexPairWitnessFamily`,
  `Papers.arxiv_2307_07054.isEdgeWitnessFamily_vertexPairWitnessFamily`: Example 3 witness family
  at a vertex $v \in V$.

## Source correspondence

* Section 1.1 (`\label{section_witnesses}`, lines 155–177): $e$-witness families, Examples 1–3,
  and edge elimination via incompatible witness families.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Section 1.1: $e$-witness families and edge elimination -/

section EdgeWitnessFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite family `Q` of edge sets is an *`e`-witness family* (or *witness family for edge `e`*)
in `G` if every `F ∈ Q` is a subset of `G.edgeFinset` containing `e`, and every tour `T` of `G`
having `e ∈ T.edgeSet` also has `F ⊆ T.edgeSet` for some `F ∈ Q`. -/
structure IsEdgeWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (Q : Finset (Finset (Sym2 V))) : Prop where
  /-- Every witness set `F ∈ Q` is a subset of `G.edgeFinset`. -/
  subset_edgeFinset : ∀ F ∈ Q, F ⊆ G.edgeFinset
  /-- Every witness set `F ∈ Q` contains the target edge `e`. -/
  mem_of_mem : ∀ F ∈ Q, e ∈ F
  /-- Every tour `T` of `G` containing `e` contains some `F ∈ Q` as a subset of `T.edgeSet`. -/
  exists_subset_tour : ∀ T : Tour G, e ∈ T.edgeSet → ∃ F ∈ Q, F ⊆ T.edgeSet

lemma isEdgeWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (Q : Finset (Finset (Sym2 V))) :
    IsEdgeWitnessFamily G e Q ↔
      (∀ F ∈ Q, F ⊆ G.edgeFinset) ∧ (∀ F ∈ Q, e ∈ F) ∧
        (∀ T : Tour G, e ∈ T.edgeSet → ∃ F ∈ Q, F ⊆ T.edgeSet) :=
  ⟨fun h ↦ ⟨h.subset_edgeFinset, h.mem_of_mem, h.exists_subset_tour⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma isEdgeWitnessFamily_iff {e : Sym2 V} {Q : Finset (Finset (Sym2 V))} :
    IsEdgeWitnessFamily G e Q ↔
      (∀ F ∈ Q, F ⊆ G.edgeFinset) ∧ (∀ F ∈ Q, e ∈ F) ∧
        (∀ T : Tour G, e ∈ T.edgeSet → ∃ F ∈ Q, F ⊆ T.edgeSet) :=
  isEdgeWitnessFamily_def G e Q

/-- For any edge `e ∈ G.edgeFinset`, the singleton family `{{e}}` is an `e`-witness family. -/
theorem isEdgeWitnessFamily_singleton {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    IsEdgeWitnessFamily G e {{e}} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    rw [mem_singleton.mp hF]
    exact singleton_subset_iff.mpr he
  · intro F hF
    rw [mem_singleton.mp hF]
    exact mem_singleton_self e
  · intro T heT
    exact ⟨{e}, mem_singleton_self _, singleton_subset_iff.mpr heT⟩

/-- **Witness Family Edge Elimination Theorem**: if `e` has an `e`-witness family `Q` in `G` such
that every `F ∈ Q` is incompatible with TSP optimality for edge lengths `d`, then `e` can be
eliminated from the TSP instance `(G, d)`. -/
theorem isEliminatedEdge_of_isEdgeWitnessFamily {d : Sym2 V → ℝ} {e : Sym2 V}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsEdgeWitnessFamily G e Q)
    (hInc : ∀ F ∈ Q, IsIncompatible G d F) :
    IsEliminatedEdge G d e := by
  rw [isEliminatedEdge_iff]
  intro T hT heT
  obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_tour T heT
  exact isIncompatible_iff.mp (hInc F hFQ) T hT hFT

/-- If `e` has an `e`-witness family `Q` in `G` such that every `F ∈ Q` is incompatible with TSP
optimality, then `{e}` is incompatible with TSP optimality. -/
theorem isIncompatible_singleton_of_isEdgeWitnessFamily {d : Sym2 V → ℝ} {e : Sym2 V}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsEdgeWitnessFamily G e Q)
    (hInc : ∀ F ∈ Q, IsIncompatible G d F) :
    IsIncompatible G d {e} :=
  isEliminatedEdge_iff_isIncompatible_singleton.mp
    (isEliminatedEdge_of_isEdgeWitnessFamily hQ hInc)

/-- Refining an `e`-witness family `Q` by replacing a member `F₀ ∈ Q` with a sub-family `Q_sub` of
extensions `F ⊇ F₀` covering all tours that contain `F₀` produces an `e`-witness family. -/
theorem IsEdgeWitnessFamily.refine {e : Sym2 V} {Q : Finset (Finset (Sym2 V))}
    (hQ : IsEdgeWitnessFamily G e Q) {F₀ : Finset (Sym2 V)} (hF₀ : F₀ ∈ Q)
    {Q_sub : Finset (Finset (Sym2 V))}
    (hsub : ∀ F ∈ Q_sub, F ⊆ G.edgeFinset ∧ F₀ ⊆ F)
    (htour : ∀ T : Tour G, F₀ ⊆ T.edgeSet → ∃ F ∈ Q_sub, F ⊆ T.edgeSet) :
    IsEdgeWitnessFamily G e (Q.erase F₀ ∪ Q_sub) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    rcases mem_union.mp hF with hF₁ | hF₂
    · exact hQ.subset_edgeFinset F (mem_of_mem_erase hF₁)
    · exact (hsub F hF₂).1
  · intro F hF
    rcases mem_union.mp hF with hF₁ | hF₂
    · exact hQ.mem_of_mem F (mem_of_mem_erase hF₁)
    · exact (hsub F hF₂).2 (hQ.mem_of_mem F₀ hF₀)
  · intro T heT
    obtain ⟨F₁, hF₁Q, hF₁T⟩ := hQ.exists_subset_tour T heT
    by_cases hEq : F₁ = F₀
    · subst hEq
      obtain ⟨F₂, hF₂Q, hF₂T⟩ := htour T hF₁T
      exact ⟨F₂, mem_union_right _ hF₂Q, hF₂T⟩
    · exact ⟨F₁, mem_union_left _ (mem_erase.mpr ⟨hEq, hF₁Q⟩), hF₁T⟩

/-- Removing an edge set `F₀` that is contained in no tour of `G` from an `e`-witness family `Q`
preserves the `e`-witness family property. -/
theorem IsEdgeWitnessFamily.erase_of_not_subset_tour {e : Sym2 V} {Q : Finset (Finset (Sym2 V))}
    (hQ : IsEdgeWitnessFamily G e Q) {F₀ : Finset (Sym2 V)}
    (hnot : ∀ T : Tour G, ¬F₀ ⊆ T.edgeSet) :
    IsEdgeWitnessFamily G e (Q.erase F₀) := by
  refine ⟨fun F hF ↦ hQ.subset_edgeFinset F (mem_of_mem_erase hF),
    fun F hF ↦ hQ.mem_of_mem F (mem_of_mem_erase hF), fun T heT ↦ ?_⟩
  obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_tour T heT
  refine ⟨F, mem_erase.mpr ⟨?_, hFQ⟩, hFT⟩
  rintro rfl
  exact hnot T hFT

end EdgeWitnessFamily

/-! ### Section 1.1, Example 1: $e$-centered paths and subwalks of length $t$ -/

section CenteredPaths

/-- The 1-indexed center edge position $\lceil t / 2 \rceil = \lfloor (t + 1) / 2 \rfloor$ of a
path of length `t` with ordered edges $(e_1, \dots, e_t)$. -/
def ceilHalf (t : ℕ) : ℕ :=
  (t + 1) / 2

lemma ceilHalf_def (t : ℕ) : ceilHalf t = (t + 1) / 2 := by rfl

/-- The 0-indexed list index $\lceil t / 2 \rceil - 1 = \lfloor (t - 1) / 2 \rfloor$ of the center
edge in `p.edges` for a walk `p` of length `t`. -/
def centerEdgeIdx (t : ℕ) : ℕ :=
  (t - 1) / 2

lemma centerEdgeIdx_def (t : ℕ) : centerEdgeIdx t = (t - 1) / 2 := by rfl

@[simp, grind =]
lemma ceilHalf_sub_one (t : ℕ) : ceilHalf t - 1 = centerEdgeIdx t := by
  rw [ceilHalf_def, centerEdgeIdx_def]
  lia

lemma ceilHalf_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ ceilHalf t := by
  rw [ceilHalf_def]
  lia

lemma ceilHalf_le (t : ℕ) : ceilHalf t ≤ t := by
  rw [ceilHalf_def]
  lia

lemma centerEdgeIdx_lt_of_pos {t : ℕ} (ht : 1 ≤ t) : centerEdgeIdx t < t := by
  rw [centerEdgeIdx_def]
  lia

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p : G.Walk u v` is an *`e`-centered path of length `t`* if `p` is a path of length `t`
whose edge at 1-based position $\lceil t / 2 \rceil$ (0-based index `centerEdgeIdx t`) is `e`. -/
def Walk.IsCenteredPath {u v : V} (e : Sym2 V) (t : ℕ) (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.length = t ∧ p.edges[centerEdgeIdx t]? = some e

lemma Walk.isCenteredPath_def {u v : V} (e : Sym2 V) (t : ℕ) (p : G.Walk u v) :
    Walk.IsCenteredPath e t p ↔
      p.IsPath ∧ p.length = t ∧ p.edges[centerEdgeIdx t]? = some e := by rfl

@[simp, grind =]
lemma Walk.isCenteredPath_iff {u v : V} {e : Sym2 V} {t : ℕ} {p : G.Walk u v} :
    Walk.IsCenteredPath e t p ↔
      p.IsPath ∧ p.length = t ∧ p.edges[centerEdgeIdx t]? = some e := by rfl

/-- A walk `p : G.Walk u v` is an *`e`-centered subwalk of length `t`* if `p` is a trail of length
`t` whose `dropLast` prefix is a simple path and whose edge at 1-based position
$\lceil t / 2 \rceil$ (0-based index `centerEdgeIdx t`) is `e`. For $1 \le t < |V|$ every tour
subwalk of length $t$ is a simple path (`Walk.IsCenteredPath`), while for $t = |V|$ the closed tour
walk itself is a trail of length $|V|$ whose `dropLast` is a Hamiltonian path. -/
def Walk.IsCenteredSubwalk {u v : V} (e : Sym2 V) (t : ℕ) (p : G.Walk u v) : Prop :=
  p.IsTrail ∧ p.dropLast.IsPath ∧ p.length = t ∧ p.edges[centerEdgeIdx t]? = some e

lemma Walk.isCenteredSubwalk_def {u v : V} (e : Sym2 V) (t : ℕ) (p : G.Walk u v) :
    Walk.IsCenteredSubwalk e t p ↔
      p.IsTrail ∧ p.dropLast.IsPath ∧ p.length = t ∧ p.edges[centerEdgeIdx t]? = some e := by rfl

@[simp, grind =]
lemma Walk.isCenteredSubwalk_iff {u v : V} {e : Sym2 V} {t : ℕ} {p : G.Walk u v} :
    Walk.IsCenteredSubwalk e t p ↔
      p.IsTrail ∧ p.dropLast.IsPath ∧ p.length = t ∧ p.edges[centerEdgeIdx t]? = some e := by rfl

/-- Every `e`-centered path of length `t` is an `e`-centered subwalk of length `t`. -/
lemma Walk.IsCenteredPath.isCenteredSubwalk {u v : V} {e : Sym2 V} {t : ℕ} {p : G.Walk u v}
    (hp : Walk.IsCenteredPath e t p) :
    Walk.IsCenteredSubwalk e t p := by
  rw [Walk.isCenteredPath_iff] at hp
  rw [Walk.isCenteredSubwalk_iff]
  exact ⟨hp.1.isTrail, hp.1.dropLast, hp.2.1, hp.2.2⟩

/-- The center edge `e` belongs to `p.edges` for any `e`-centered subwalk `p`. -/
lemma Walk.IsCenteredSubwalk.mem_edges {u v : V} {e : Sym2 V} {t : ℕ} {p : G.Walk u v}
    (hp : Walk.IsCenteredSubwalk e t p) :
    e ∈ p.edges := by
  rw [Walk.isCenteredSubwalk_iff] at hp
  exact List.mem_of_getElem? hp.2.2.2

/-- The center edge `e` belongs to `p.edges` for any `e`-centered path `p`. -/
lemma Walk.IsCenteredPath.mem_edges {u v : V} {e : Sym2 V} {t : ℕ} {p : G.Walk u v}
    (hp : Walk.IsCenteredPath e t p) :
    e ∈ p.edges :=
  hp.isCenteredSubwalk.mem_edges

/-- The undirected edge set `p.edges.toFinset` of an `e`-centered subwalk of length `t` has
cardinality `t`. -/
lemma Walk.IsCenteredSubwalk.card_edges_toFinset [DecidableEq V] {u v : V} {e : Sym2 V} {t : ℕ}
    {p : G.Walk u v} (hp : Walk.IsCenteredSubwalk e t p) :
    p.edges.toFinset.card = t := by
  rw [Walk.isCenteredSubwalk_iff] at hp
  rw [List.toFinset_card_of_nodup hp.1.edges_nodup, Walk.length_edges, hp.2.2.1]

/-- The undirected edge set `p.edges.toFinset` of an `e`-centered path of length `t` has
cardinality `t`. -/
lemma Walk.IsCenteredPath.card_edges_toFinset [DecidableEq V] {u v : V} {e : Sym2 V} {t : ℕ}
    {p : G.Walk u v} (hp : Walk.IsCenteredPath e t p) :
    p.edges.toFinset.card = t :=
  hp.isCenteredSubwalk.card_edges_toFinset

section ExtractFromTour

variable [DecidableEq V]

private lemma idxOf_getVert_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {k : ℕ} (hk : k < c.length) :
    c.support.idxOf (c.getVert k) = k := by
  have hu : c.getVert k ∈ c.support := c.getVert_mem_support k
  rw [← c.length_takeUntil hu]
  have hle : (c.takeUntil (c.getVert k) hu).length ≤ k := by
    by_contra! hlt
    exact c.getVert_lt_length_takeUntil_ne hu hlt rfl
  have hlen : 3 ≤ c.length := hc.three_le_length
  exact hc.getVert_injOn'
    (by simp only [Set.mem_ofPred_eq]; lia)
    (by simp only [Set.mem_ofPred_eq]; lia)
    (c.getVert_length_takeUntil hu)

private lemma rotate_getVert_edges {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {k : ℕ} (hk : k < c.length) :
    (c.rotate (c.getVert k) (c.getVert_mem_support k)).edges =
      c.edges.drop k ++ c.edges.take k := by
  have hidx : c.support.idxOf (c.getVert k) = k := idxOf_getVert_of_isCycle hc hk
  rw [Walk.rotate, Walk.edges_append, Walk.dropUntil_eq_drop, Walk.takeUntil_eq_take,
    Walk.edges_copy, Walk.edges_copy, Walk.edges_drop, Walk.edges_take, hidx]

variable [Fintype V]

private lemma exists_rotated_cycle_centerEdge (T : Tour G) {e : Sym2 V} (he : e ∈ T.edgeSet)
    {m : ℕ} (hm : m < Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ c.length = Fintype.card V ∧ c.edges.toFinset = T.edgeSet ∧
        c.edges[m]? = some e := by
  induction e with
  | h a b =>
    obtain ⟨hab, p, hcyc, _, _, _, _, hT_edges⟩ := T.exists_walk_cons_of_mem_edgeSet he
    let c₀ : G.Walk a a := Walk.cons hab p
    have hc₀_cyc : c₀.IsCycle := hcyc.isCycle
    have hc₀_len : c₀.length = Fintype.card V := hcyc.length_eq
    have hc₀_edges : c₀.edges.toFinset = T.edgeSet := by
      rw [Tour.edgeSet_def] at hT_edges
      exact hT_edges
    have hc₀_zero : c₀.edges[0]? = some s(a, b) := rfl
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨a, c₀, hc₀_cyc, hc₀_len, hc₀_edges, hc₀_zero⟩
    · let k := c₀.length - m
      have hk_lt : k < c₀.length := by lia
      have hk_pos : 0 < k := by lia
      let u := c₀.getVert k
      have hu : u ∈ c₀.support := c₀.getVert_mem_support k
      let c := c₀.rotate u hu
      have hc_cyc : c.IsCycle := (Walk.isCycle_rotate hu).mpr hc₀_cyc
      have hc_len : c.length = Fintype.card V := (Walk.length_rotate c₀ u hu).trans hc₀_len
      have hc_edges : c.edges.toFinset = T.edgeSet := by
        rw [← hc₀_edges]
        ext f
        simp only [List.mem_toFinset]
        exact (c₀.rotate_edges u hu).perm.mem_iff
      have hc_get : c.edges[m]? = some s(a, b) := by
        rw [rotate_getVert_edges hc₀_cyc hk_lt]
        have hdrop_len : (c₀.edges.drop k).length = m := by
          rw [List.length_drop, Walk.length_edges]
          lia
        rw [List.getElem?_append_right (by lia), hdrop_len, Nat.sub_self,
          List.getElem?_take_of_lt hk_pos, hc₀_zero]
      exact ⟨u, c, hc_cyc, hc_len, hc_edges, hc_get⟩

/-- Every tour `T : Tour G` containing `e ∈ T.edgeSet` contains the edge set of an `e`-centered
subwalk of length `t` for any `1 ≤ t ≤ Fintype.card V`. -/
theorem Tour.exists_isCenteredSubwalk_of_mem_edgeSet (T : Tour G) {e : Sym2 V}
    (he : e ∈ T.edgeSet) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v),
      Walk.IsCenteredSubwalk e t p ∧ p.edges.toFinset ⊆ T.edgeSet := by
  have hm_lt_t : centerEdgeIdx t < t := centerEdgeIdx_lt_of_pos ht₁
  obtain ⟨u, c, hc_cyc, hc_len, hc_edges, hc_get⟩ :=
    exists_rotated_cycle_centerEdge T he (hm_lt_t.trans_le ht₂)
  let p := c.take t
  have hp_trail : p.IsTrail := hc_cyc.isTrail.take t
  have hp_drop : p.dropLast.IsPath := by
    rw [Walk.dropLast, Walk.take_take, Walk.isPath_copy]
    apply hc_cyc.isPath_take
    rw [Walk.take_length]
    lia
  have hp_len : p.length = t := by
    rw [Walk.take_length]
    lia
  have hp_center : p.edges[centerEdgeIdx t]? = some e := by
    rw [Walk.edges_take, List.getElem?_take_of_lt hm_lt_t, hc_get]
  have hp_sub : p.edges.toFinset ⊆ T.edgeSet := by
    rw [← hc_edges]
    intro f hf
    rw [List.mem_toFinset] at hf ⊢
    rw [Walk.edges_take] at hf
    exact List.mem_of_mem_take hf
  refine ⟨u, c.getVert t, p, ?_, hp_sub⟩
  rw [Walk.isCenteredSubwalk_iff]
  exact ⟨hp_trail, hp_drop, hp_len, hp_center⟩

/-- Every tour `T : Tour G` containing `e ∈ T.edgeSet` contains the edge set of an `e`-centered
path of length `t` for any `1 ≤ t < Fintype.card V`. -/
theorem Tour.exists_isCenteredPath_of_mem_edgeSet (T : Tour G) {e : Sym2 V}
    (he : e ∈ T.edgeSet) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v),
      Walk.IsCenteredPath e t p ∧ p.edges.toFinset ⊆ T.edgeSet := by
  have hm_lt_t : centerEdgeIdx t < t := centerEdgeIdx_lt_of_pos ht₁
  obtain ⟨u, c, hc_cyc, hc_len, hc_edges, hc_get⟩ :=
    exists_rotated_cycle_centerEdge T he (hm_lt_t.trans ht₂)
  let p := c.take t
  have hp_path : p.IsPath := hc_cyc.isPath_take (by lia)
  have hp_len : p.length = t := by
    rw [Walk.take_length]
    lia
  have hp_center : p.edges[centerEdgeIdx t]? = some e := by
    rw [Walk.edges_take, List.getElem?_take_of_lt hm_lt_t, hc_get]
  have hp_sub : p.edges.toFinset ⊆ T.edgeSet := by
    rw [← hc_edges]
    intro f hf
    rw [List.mem_toFinset] at hf ⊢
    rw [Walk.edges_take] at hf
    exact List.mem_of_mem_take hf
  refine ⟨u, c.getVert t, p, ?_, hp_sub⟩
  rw [Walk.isCenteredPath_iff]
  exact ⟨hp_path, hp_len, hp_center⟩

end ExtractFromTour

section CenteredWitnessFamilies

variable [Fintype V] [DecidableEq V]

/-- The finite family of edge sets of all `e`-centered paths of length `t` in `G`. -/
noncomputable def centeredPathWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (t : ℕ) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun F ↦ ∃ (u v : V) (p : G.Walk u v), Walk.IsCenteredPath e t p ∧ p.edges.toFinset = F)
    (Classical.decPred _) G.edgeFinset.powerset

lemma centeredPathWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (t : ℕ) :
    centeredPathWitnessFamily G e t =
      @Finset.filter (Finset (Sym2 V))
        (fun F ↦ ∃ (u v : V) (p : G.Walk u v), Walk.IsCenteredPath e t p ∧ p.edges.toFinset = F)
        (Classical.decPred _) G.edgeFinset.powerset := by rfl

variable [DecidableRel G.Adj]

@[simp, grind =]
lemma mem_centeredPathWitnessFamily_iff {e : Sym2 V} {t : ℕ} {F : Finset (Sym2 V)} :
    F ∈ centeredPathWitnessFamily G e t ↔
      ∃ (u v : V) (p : G.Walk u v), Walk.IsCenteredPath e t p ∧ p.edges.toFinset = F := by
  rw [centeredPathWitnessFamily_def, @mem_filter _ _ (Classical.decPred _), mem_powerset,
    and_iff_right_iff_imp]
  rintro ⟨u, v, p, _, rfl⟩ f hf
  exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hf))

/-- For `t = 1` and any edge `e ∈ G.edgeFinset`, `{e}` belongs to
`centeredPathWitnessFamily G e 1`. -/
lemma singleton_mem_centeredPathWitnessFamily_one {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    {e} ∈ centeredPathWitnessFamily G e 1 := by
  rw [mem_centeredPathWitnessFamily_iff]
  induction e with
  | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    refine ⟨a, b, hab.toWalk, ?_, by simp⟩
    rw [Walk.isCenteredPath_iff, centerEdgeIdx_def]
    exact ⟨hab.isPath_toWalk, rfl, rfl⟩

/-- For any positive integer `t < Fintype.card V`, the family `centeredPathWitnessFamily G e t` of
edge sets of all `e`-centered paths of length `t` in `G` is an `e`-witness family. -/
theorem isEdgeWitnessFamily_centeredPathWitnessFamily {e : Sym2 V} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V) :
    IsEdgeWitnessFamily G e (centeredPathWitnessFamily G e t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF f hf
    obtain ⟨u, v, p, _, rfl⟩ := mem_centeredPathWitnessFamily_iff.mp hF
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hf))
  · intro F hF
    obtain ⟨u, v, p, hp, rfl⟩ := mem_centeredPathWitnessFamily_iff.mp hF
    exact List.mem_toFinset.mpr hp.mem_edges
  · intro T heT
    obtain ⟨u, v, p, hp, hsub⟩ := T.exists_isCenteredPath_of_mem_edgeSet heT ht₁ ht₂
    exact ⟨p.edges.toFinset, mem_centeredPathWitnessFamily_iff.mpr ⟨u, v, p, hp, rfl⟩, hsub⟩

omit [DecidableRel G.Adj] in
/-- The finite family of edge sets of all `e`-centered subwalks of length `t` in `G`. -/
noncomputable def centeredSubwalkWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (t : ℕ) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun F ↦ ∃ (u v : V) (p : G.Walk u v), Walk.IsCenteredSubwalk e t p ∧ p.edges.toFinset = F)
    (Classical.decPred _) G.edgeFinset.powerset

omit [DecidableRel G.Adj] in
lemma centeredSubwalkWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (t : ℕ) :
    centeredSubwalkWitnessFamily G e t =
      @Finset.filter (Finset (Sym2 V))
        (fun F ↦ ∃ (u v : V) (p : G.Walk u v), Walk.IsCenteredSubwalk e t p ∧ p.edges.toFinset = F)
        (Classical.decPred _) G.edgeFinset.powerset := by rfl

@[simp, grind =]
lemma mem_centeredSubwalkWitnessFamily_iff {e : Sym2 V} {t : ℕ} {F : Finset (Sym2 V)} :
    F ∈ centeredSubwalkWitnessFamily G e t ↔
      ∃ (u v : V) (p : G.Walk u v), Walk.IsCenteredSubwalk e t p ∧ p.edges.toFinset = F := by
  rw [centeredSubwalkWitnessFamily_def, @mem_filter _ _ (Classical.decPred _), mem_powerset,
    and_iff_right_iff_imp]
  rintro ⟨u, v, p, _, rfl⟩ f hf
  exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hf))

/-- Every member of `centeredPathWitnessFamily G e t` belongs to
`centeredSubwalkWitnessFamily G e t`. -/
lemma centeredPathWitnessFamily_subset_centeredSubwalkWitnessFamily (e : Sym2 V) (t : ℕ) :
    centeredPathWitnessFamily G e t ⊆ centeredSubwalkWitnessFamily G e t := by
  intro F hF
  obtain ⟨u, v, p, hp, rfl⟩ := mem_centeredPathWitnessFamily_iff.mp hF
  exact mem_centeredSubwalkWitnessFamily_iff.mpr ⟨u, v, p, hp.isCenteredSubwalk, rfl⟩

/-- For any integer `t` with `1 ≤ t ≤ Fintype.card V`, the family
`centeredSubwalkWitnessFamily G e t` is an `e`-witness family. -/
theorem isEdgeWitnessFamily_centeredSubwalkWitnessFamily {e : Sym2 V} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card V) :
    IsEdgeWitnessFamily G e (centeredSubwalkWitnessFamily G e t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF f hf
    obtain ⟨u, v, p, _, rfl⟩ := mem_centeredSubwalkWitnessFamily_iff.mp hF
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hf))
  · intro F hF
    obtain ⟨u, v, p, hp, rfl⟩ := mem_centeredSubwalkWitnessFamily_iff.mp hF
    exact List.mem_toFinset.mpr hp.mem_edges
  · intro T heT
    obtain ⟨u, v, p, hp, hsub⟩ := T.exists_isCenteredSubwalk_of_mem_edgeSet heT ht₁ ht₂
    exact ⟨p.edges.toFinset, mem_centeredSubwalkWitnessFamily_iff.mpr ⟨u, v, p, hp, rfl⟩, hsub⟩

end CenteredWitnessFamilies

end CenteredPaths

/-! ### Section 1.1, Examples 2 and 3: Endpoint and vertex-pair witness families -/

section EndpointAndVertexPairWitnesses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `s(a, b)`-witness family consisting of the two-edge sets `{s(a, b), s(a, x)}` for every
neighbor `x` of `a` in `G` with `x ≠ b`. -/
def endpointWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : Finset (Finset (Sym2 V)) :=
  ((G.neighborFinset a).erase b).image (fun x ↦ {s(a, b), s(a, x)})

lemma endpointWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    endpointWitnessFamily G a b =
      ((G.neighborFinset a).erase b).image (fun x ↦ {s(a, b), s(a, x)}) := by rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma mem_endpointWitnessFamily_iff {a b : V} {F : Finset (Sym2 V)} :
    F ∈ endpointWitnessFamily G a b ↔
      ∃ x : V, x ≠ b ∧ G.Adj a x ∧ F = {s(a, b), s(a, x)} := by
  rw [endpointWitnessFamily_def, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_erase, mem_neighborFinset] at hx
    exact ⟨x, hx.1, hx.2, rfl⟩
  · rintro ⟨x, hxb, hax, rfl⟩
    exact ⟨x, mem_erase.mpr ⟨hxb, (G.mem_neighborFinset a x).mpr hax⟩, rfl⟩

/-- Every member of `endpointWitnessFamily G a b` has cardinality `2`. -/
theorem card_eq_two_of_mem_endpointWitnessFamily {a b : V} {F : Finset (Sym2 V)}
    (hF : F ∈ endpointWitnessFamily G a b) :
    F.card = 2 := by
  obtain ⟨x, hxb, hax, rfl⟩ := mem_endpointWitnessFamily_iff.mp hF
  refine card_pair ?_
  intro hEq
  rcases Sym2.eq_iff.mp hEq with ⟨_, hbx⟩ | ⟨hab, _⟩
  · exact hxb hbx.symm
  · exact hax.ne hab

/-- For any edge `s(a, b)` of `G` (`hab : G.Adj a b`), `endpointWitnessFamily G a b` is an
`s(a, b)`-witness family. -/
theorem isEdgeWitnessFamily_endpointWitnessFamily {a b : V} (hab : G.Adj a b) :
    IsEdgeWitnessFamily G s(a, b) (endpointWitnessFamily G a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨x, _, hax, rfl⟩ := mem_endpointWitnessFamily_iff.mp hF
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_edgeFinset.mpr hab
    · exact mem_edgeFinset.mpr hax
  · intro F hF
    obtain ⟨x, _, _, rfl⟩ := mem_endpointWitnessFamily_iff.mp hF
    simp
  · intro T habT
    obtain ⟨x, hxb, hax, haxT, _⟩ := T.exists_other_incidentEdge habT
    refine ⟨{s(a, b), s(a, x)}, mem_endpointWitnessFamily_iff.mpr ⟨x, hxb, hax, rfl⟩, ?_⟩
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact habT
    · exact haxT

omit [DecidableRel G.Adj] in
/-- The `e`-witness family at a vertex `v : V` consisting of `{e, s(v, x), s(v, y)}` for all pairs
of distinct neighbors `x, y` of `v` in `G`. -/
def vertexPairWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (v : V) : Finset (Finset (Sym2 V)) :=
  ((G.neighborFinset v).offDiag).image (fun xy ↦ {e, s(v, xy.1), s(v, xy.2)})

omit [DecidableRel G.Adj] in
lemma vertexPairWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (v : V) :
    vertexPairWitnessFamily G e v =
      ((G.neighborFinset v).offDiag).image (fun xy ↦ {e, s(v, xy.1), s(v, xy.2)}) := by rfl

@[simp, grind =]
lemma mem_vertexPairWitnessFamily_iff {e : Sym2 V} {v : V} {F : Finset (Sym2 V)} :
    F ∈ vertexPairWitnessFamily G e v ↔
      ∃ x y : V, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ F = {e, s(v, x), s(v, y)} := by
  rw [vertexPairWitnessFamily_def, mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rw [mem_offDiag, mem_neighborFinset, mem_neighborFinset] at hxy
    exact ⟨x, y, hxy.2.2, hxy.1, hxy.2.1, rfl⟩
  · rintro ⟨x, y, hxy, hvx, hvy, rfl⟩
    exact ⟨(x, y), mem_offDiag.mpr
      ⟨(G.mem_neighborFinset v x).mpr hvx, (G.mem_neighborFinset v y).mpr hvy, hxy⟩, rfl⟩

/-- When `v ∉ e` ($v \in V \setminus \{a, b\}$), every witness set
`F ∈ vertexPairWitnessFamily G e v` consists of three distinct edges (`F.card = 3`). -/
theorem card_eq_three_of_mem_vertexPairWitnessFamily {e : Sym2 V} {v : V} (hv : v ∉ e)
    {F : Finset (Sym2 V)} (hF : F ∈ vertexPairWitnessFamily G e v) :
    F.card = 3 := by
  obtain ⟨x, y, hxy, hvx, _, rfl⟩ := mem_vertexPairWitnessFamily_iff.mp hF
  have he_ne_vx : e ≠ s(v, x) := by
    rintro rfl
    exact hv (Sym2.mem_mk_left v x)
  have he_ne_vy : e ≠ s(v, y) := by
    rintro rfl
    exact hv (Sym2.mem_mk_left v y)
  have hvx_ne_vy : s(v, x) ≠ s(v, y) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, hxv⟩
    · exact hxy h
    · exact hvx.ne hxv.symm
  rw [card_insert_of_notMem, card_pair hvx_ne_vy]
  simp [he_ne_vx, he_ne_vy]

/-- For any edge `e ∈ G.edgeFinset` and any vertex `v : V`, `vertexPairWitnessFamily G e v` is an
`e`-witness family. -/
theorem isEdgeWitnessFamily_vertexPairWitnessFamily {e : Sym2 V}
    (he : e ∈ G.edgeFinset) (v : V) :
    IsEdgeWitnessFamily G e (vertexPairWitnessFamily G e v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨x, y, _, hvx, hvy, rfl⟩ := mem_vertexPairWitnessFamily_iff.mp hF
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact he
    · exact mem_edgeFinset.mpr hvx
    · exact mem_edgeFinset.mpr hvy
  · intro F hF
    obtain ⟨x, y, _, _, _, rfl⟩ := mem_vertexPairWitnessFamily_iff.mp hF
    simp
  · intro T heT
    obtain ⟨x, y, hxy, hvx, hvy, hinc⟩ := T.exists_incidentEdges_eq_pair v
    have hvxT : s(v, x) ∈ T.edgeSet := by
      have : s(v, x) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1
    have hvyT : s(v, y) ∈ T.edgeSet := by
      have : s(v, y) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1
    refine ⟨{e, s(v, x), s(v, y)},
      mem_vertexPairWitnessFamily_iff.mpr ⟨x, y, hxy, hvx, hvy, rfl⟩, ?_⟩
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact heT
    · exact hvxT
    · exact hvyT

end EndpointAndVertexPairWitnesses

end Papers.arxiv_2307_07054

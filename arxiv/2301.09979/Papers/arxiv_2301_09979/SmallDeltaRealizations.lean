module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "General
   sharp upper bounds on the total coalition number", arXiv:2301.09979,
   https://arxiv.org/abs/2301.09979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2301_09979.CubicClassification

/-!
# Realizations and Non-Uniqueness for Small Maximum Degree ($\Delta(G) \le 3$)

Formalizes the complete multipartite singleton-partition theorem, the feasibility of all three
optimal total coalition graphs ($C_4$, $\overline{C_4}$, $P_4$) at $\Delta(G) = 2$ and $TC(G) = 4$
together with the connected `cycleGraph 8` counterexample to the Section 5 connected-uniqueness
claim, the explicit realizations of all 8 realizable $\Delta(G) = 3, \nu = 3$ optimal total
coalition graphs, and the non-uniqueness of optimal total coalition graphs at $\Delta(G) = 3$ even
with fixed matching number $\nu = 3$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.singletonFinpartition` and
  `Papers.arxiv_2301_09979.isOptimalTotalCoalitionPartition_singletonFinpartition`: for any
  finite isolate-free complete multipartite graph $G$, the singleton partition is an optimal total
  coalition partition realizing $TCG(G, \Psi) \simeq G$ with $TC(G) = |V(G)|$.
- `Papers.arxiv_2301_09979.exists_optimal_totalCoalitionGraph_of_maxDegree_two`: each of
  `cycleGraph 4`, `(cycleGraph 4)ᶜ`, and `pathGraph 4` occurs as an optimal total coalition graph
  for an isolate-free graph with $\Delta(G) = 2$ and $TC(G) = 4$.
- `Papers.arxiv_2301_09979.exists_connected_optimal_totalCoalitionGraph_not_iso_cycleGraph_four`:
  `cycleGraph 8` is finite, connected, and isolate-free with $\Delta = 2$ and $TC = 4$, yet admits
  optimal total coalition partitions realizing `(cycleGraph 4)ᶜ` and `pathGraph 4` (neither
  isomorphic to `cycleGraph 4`).
- `Papers.arxiv_2301_09979.exists_optimal_totalCoalitionGraph_iso_cubicCandidate_iff`: necessary
  and sufficient characterization of all 6-vertex optimal total coalition graphs for
  $\Delta(G) = 3$, $TC(G) = 6$, and $\nu = 3$ (`IsRealizableCubicCandidate k`).
- `Papers.arxiv_2301_09979.exists_nonisomorphic_optimal_totalCoalitionGraphs_fixed_matching`:
  existence of a single isolate-free graph with $\Delta(G) = 3$ and $TC(G) = 6$ having two optimal
  total coalition partitions with matching number `3` whose total coalition graphs are not
  isomorphic.

## Source correspondence

Corresponds to Section 3 (, line 171), Section 4 (line 334), and Section 5
(lines 344–407, including Footnote 1 on line 360 and Figures ,
, , , ) of
`arXiv:2301.09979`.

## Formalization Notes

Section 5 line 347 states that when $\Delta(G) = 2$ and $TC(G) = 4$, only $C_4$ is possible as an
optimal total coalition graph if $G$ is connected. As formalized in
`exists_connected_optimal_totalCoalitionGraph_not_iso_cycleGraph_four` and documented in
`README.md#formalization-notes`, the connected graph $C_8$ (`cycleGraph 8`) satisfies all
standing assumptions ($\Delta(C_8) = 2$, $TC(C_8) = 4$) and admits optimal total coalition
partitions realizing both $\overline{C_4}$ and $P_4$ in addition to $C_4$.
-/

@[expose] public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Complete Multipartite Singleton Partitions (Section 5, Footnote 1) -/

section CompleteMultipartite

/-- The vertex partition of `Finset.univ` into singleton classes `{v}`. -/
noncomputable def singletonFinpartition (V : Type*) [Fintype V] [DecidableEq V] :
    Finpartition (Finset.univ : Finset V) :=
  finpartitionOfIndexed (fun v : V ↦ ({v} : Finset V))
    (fun _ _ hne ↦ Finset.disjoint_singleton.mpr hne)
    (fun v ↦ Finset.singleton_nonempty v)
    (fun v ↦ ⟨v, Finset.mem_singleton_self v⟩)

/-- For any finite isolate-free complete multipartite graph `G`, the singleton partition is an
optimal total coalition partition with `TC(G) = Fintype.card V` and
`TCG(G, singletonFinpartition V) ≃g G`. -/
theorem isOptimalTotalCoalitionPartition_singletonFinpartition {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices)
    (hmp : G.IsCompleteMultipartite) :
    IsOptimalTotalCoalitionPartition G (singletonFinpartition V) ∧
      totalCoalitionNumber G = Fintype.card V ∧
      Nonempty (totalCoalitionGraph G (singletonFinpartition V) ≃g G) := by
  let C : V → Finset V := fun v ↦ {v}
  have hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j) :=
    fun _ _ hne ↦ Finset.disjoint_singleton.mpr hne
  have hne : ∀ i, (C i).Nonempty := fun v ↦ Finset.singleton_nonempty v
  have hcov : ∀ v : V, ∃ i, v ∈ C i := fun v ↦ ⟨v, Finset.mem_singleton_self v⟩
  have hinj : Function.Injective C := fun _ _ h ↦ Finset.singleton_injective h
  let P := singletonFinpartition V
  have hP_card : P.parts.card = Fintype.card V :=
    finpartitionOfIndexed_parts_card C hinj hdisj hne hcov
  have hnot_dom : ∀ v : V, ¬ IsTotalDominatingSet G (C v : Set V) := by
    intro v hdom
    obtain ⟨u, huv, hadj⟩ := hdom v
    simp only [C, Finset.coe_singleton, Set.mem_singleton_iff] at huv
    exact G.loopless.irrefl v (huv ▸ hadj)
  have hpair_iff : ∀ u v : V, u ≠ v →
      (IsTotalDominatingSet G ((C u : Set V) ∪ (C v : Set V)) ↔ G.Adj u v) := by
    intro u v huv
    refine ⟨fun hdom ↦ ?_, fun hadj w ↦ ?_⟩
    · obtain ⟨z, hz, hadj_uz⟩ := hdom u
      simp only [C, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff] at hz
      rcases hz with hzu | hzv
      · exact (G.loopless.irrefl u (hzu ▸ hadj_uz)).elim
      · exact hzv ▸ hadj_uz
    · by_cases huw : G.Adj u w
      · exact ⟨u, Set.mem_union_left _ (by simp [C]), huw.symm⟩
      · refine ⟨v, Set.mem_union_right _ (by simp [C]), ?_⟩
        by_contra hvw
        have hnv : ¬ G.Adj w v := hvw
        exact hmp.trans u w v huw hnv hadj
  have hP_tcp : IsTotalCoalitionPartition G P := by
    refine isTotalCoalitionPartition_of_forall_not_dom G P (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨v, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
      exact hnot_dom v
    · obtain ⟨u, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
      obtain ⟨v, huv⟩ := hG u
      exact ⟨C v, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨v, rfl⟩,
        fun h ↦ huv.ne (hinj h).symm, (hpair_iff u v huv.ne).mpr huv⟩
  have hTC_eq : totalCoalitionNumber G = Fintype.card V :=
    le_antisymm (totalCoalitionNumber_le_card G)
      (hP_card ▸ le_totalCoalitionNumber_of_isTotalCoalitionPartition hP_tcp)
  let eParts : V ≃ P.parts :=
    { toFun := fun v ↦ ⟨C v, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨v, rfl⟩⟩
      invFun := fun A ↦ Classical.choose
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov A.1).mp A.2)
      left_inv := fun v ↦ hinj (Classical.choose_spec
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov (C v)).mp
          ((mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨v, rfl⟩)))
      right_inv := fun A ↦ Subtype.ext (Classical.choose_spec
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov A.1).mp A.2)) }
  have hiso : G ≃g totalCoalitionGraph G P :=
    { toEquiv := eParts
      map_rel_iff' := fun {u v} ↦ by
        simp only [totalCoalitionGraph_adj, isTotalCoalition_iff, eParts, Equiv.coe_fn_mk]
        refine ⟨fun ⟨_, _, _, hdom⟩ ↦ ?_, fun hadj ↦ ?_⟩
        · by_cases huv : u = v
          · subst huv; rw [Set.union_self] at hdom; exact (hnot_dom u hdom).elim
          · exact (hpair_iff u v huv).mp hdom
        · have huv : u ≠ v := hadj.ne
          exact ⟨Finset.disjoint_coe.mpr (hdisj huv), hnot_dom u, hnot_dom v,
            (hpair_iff u v huv).mpr hadj⟩ }
  exact ⟨⟨hP_tcp, hP_card.trans hTC_eq.symm⟩, hTC_eq, ⟨hiso.symm⟩⟩

end CompleteMultipartite

/-! ### 2. Computable Indexed-Partition Realization Infrastructure -/

section IndexedRealization

private def isFinsetTotalDom {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Bool :=
  decide (∀ v : V, ∃ u ∈ S, G.Adj v u)

private lemma isTotalDominatingSet_iff_isFinsetTotalDom {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsTotalDominatingSet G (S : Set V) ↔ isFinsetTotalDom G S = true := by
  simp [isFinsetTotalDom, isTotalDominatingSet_iff]

private lemma realizes_of_indexed {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (C : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ v : V, ∃ i, v ∈ C i)
    (hH : H.HasNoIsolatedVertices)
    (hsingle : ∀ i : ι, isFinsetTotalDom G (C i) = false)
    (hpair : ∀ i j : ι, i ≠ j → isFinsetTotalDom G (C i ∪ C j) = decide (H.Adj i j)) :
    let P := finpartitionOfIndexed C hdisj hne hcov
    IsTotalCoalitionPartition G P ∧
      P.parts.card = Fintype.card ι ∧
      Nonempty (totalCoalitionGraph G P ≃g H) := by
  classical
  have hinj : Function.Injective C := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨x, hx⟩ := hne i
    exact Finset.disjoint_left.mp (hdisj hne_ij) hx (hij ▸ hx)
  let P := finpartitionOfIndexed C hdisj hne hcov
  have hcard : P.parts.card = Fintype.card ι :=
    finpartitionOfIndexed_parts_card C hinj hdisj hne hcov
  have hnot_dom : ∀ i : ι, ¬ IsTotalDominatingSet G (C i : Set V) := by
    intro i hdom
    rw [isTotalDominatingSet_iff_isFinsetTotalDom] at hdom
    rw [hsingle i] at hdom
    exact Bool.false_ne_true hdom
  have hunion_iff : ∀ i j : ι, i ≠ j →
      (IsTotalDominatingSet G ((C i : Set V) ∪ (C j : Set V)) ↔ H.Adj i j) := by
    intro i j hij
    rw [← Finset.coe_union, isTotalDominatingSet_iff_isFinsetTotalDom, hpair i j hij,
      decide_eq_true_eq]
  have hP : IsTotalCoalitionPartition G P := by
    refine isTotalCoalitionPartition_of_forall_not_dom G P (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨i, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
      exact hnot_dom i
    · obtain ⟨i, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
      obtain ⟨j, hij⟩ := hH i
      exact ⟨C j, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨j, rfl⟩,
        fun h ↦ hij.ne (hinj h).symm, (hunion_iff i j hij.ne).mpr hij⟩
  let eParts : ι ≃ P.parts :=
    { toFun := fun i ↦ ⟨C i, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨i, rfl⟩⟩
      invFun := fun A ↦ Classical.choose
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov A.1).mp A.2)
      left_inv := fun i ↦ hinj (Classical.choose_spec
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov (C i)).mp
          ((mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨i, rfl⟩)))
      right_inv := fun A ↦ Subtype.ext (Classical.choose_spec
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov A.1).mp A.2)) }
  have hiso : H ≃g totalCoalitionGraph G P :=
    { toEquiv := eParts
      map_rel_iff' := fun {i j} ↦ by
        simp only [totalCoalitionGraph_adj, isTotalCoalition_iff, eParts, Equiv.coe_fn_mk]
        refine ⟨fun ⟨_, _, _, hdom⟩ ↦ ?_, fun hadj ↦ ?_⟩
        · by_cases hij : i = j
          · subst hij; rw [Set.union_self] at hdom; exact (hnot_dom i hdom).elim
          · exact (hunion_iff i j hij).mp hdom
        · have hij : i ≠ j := hadj.ne
          exact ⟨Finset.disjoint_coe.mpr (hdisj hij), hnot_dom i, hnot_dom j,
            (hunion_iff i j hij).mpr hadj⟩ }
  exact ⟨hP, hcard, ⟨hiso.symm⟩⟩

end IndexedRealization

/-! ### 3. $\Delta(G) = 2, TC(G) = 4$ Feasibility and `cycleGraph 8` Counterexample -/

section MaxDegreeTwo

/-- `cycleGraph 8` is connected. -/
theorem cycleGraph_eight_connected : (cycleGraph 8).Connected :=
  connected_cycleGraph_add_one

/-- `cycleGraph 8` has no isolated vertices. -/
theorem cycleGraph_eight_hasNoIsolatedVertices : (cycleGraph 8).HasNoIsolatedVertices := by
  intro v
  exact ⟨v + 1, by simp [cycleGraph_adj]⟩

/-- `cycleGraph 8` has maximum degree `2`. -/
theorem cycleGraph_eight_maxDegree : (cycleGraph 8).maxDegree = 2 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
    exact (cycleGraph_degree_three_le (n := 5) (v := v)).le
  · have h0 : (cycleGraph 8).degree 0 = 2 := cycleGraph_degree_three_le (n := 5) (v := 0)
    exact h0 ▸ (cycleGraph 8).degree_le_maxDegree 0

private def c8ClassesC4 : Fin 4 → Finset (Fin 8)
  | 0 => {0, 4}
  | 1 => {1, 5}
  | 2 => {2, 6}
  | 3 => {3, 7}

private def c8ClassesComplC4 : Fin 4 → Finset (Fin 8)
  | 0 => {0, 1, 4}
  | 1 => {2, 3, 6}
  | 2 => {5}
  | 3 => {7}

private def c8ClassesP4 : Fin 4 → Finset (Fin 8)
  | 0 => {5}
  | 1 => {0, 1, 4}
  | 2 => {2, 3, 7}
  | 3 => {6}

private lemma c8_realizes (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj]
    (C : Fin 4 → Finset (Fin 8))
    (hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ v : Fin 8, ∃ i, v ∈ C i)
    (hH : H.HasNoIsolatedVertices)
    (hsingle : ∀ i : Fin 4, isFinsetTotalDom (cycleGraph 8) (C i) = false)
    (hpair : ∀ i j : Fin 4, i ≠ j →
      isFinsetTotalDom (cycleGraph 8) (C i ∪ C j) = decide (H.Adj i j)) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsTotalCoalitionPartition (cycleGraph 8) P ∧ P.parts.card = 4 ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g H) := by
  have h := realizes_of_indexed (cycleGraph 8) H C hdisj hne hcov hH hsingle hpair
  exact ⟨_, h.1, h.2.1, h.2.2⟩

private lemma c8_realizes_c4 :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsTotalCoalitionPartition (cycleGraph 8) P ∧ P.parts.card = 4 ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g cycleGraph 4) :=
  c8_realizes (cycleGraph 4) c8ClassesC4 (by decide) (by decide) (by decide)
    (by intro v; revert v; decide) (by decide) (by decide)

private lemma c8_realizes_compl_c4 :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsTotalCoalitionPartition (cycleGraph 8) P ∧ P.parts.card = 4 ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g (cycleGraph 4)ᶜ) :=
  c8_realizes (cycleGraph 4)ᶜ c8ClassesComplC4 (by decide) (by decide) (by decide)
    (by intro v; revert v; decide) (by decide) (by decide)

private lemma c8_realizes_p4 :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsTotalCoalitionPartition (cycleGraph 8) P ∧ P.parts.card = 4 ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g pathGraph 4) :=
  c8_realizes (pathGraph 4) c8ClassesP4 (by decide) (by decide) (by decide)
    (by intro v; revert v; decide) (by decide) (by decide)

/-- The total coalition number of `cycleGraph 8` is `4`. -/
theorem totalCoalitionNumber_cycleGraph_eight : totalCoalitionNumber (cycleGraph 8) = 4 := by
  apply le_antisymm
  · have hq := totalCoalitionNumber_le_div_four cycleGraph_eight_hasNoIsolatedVertices
    rw [cycleGraph_eight_maxDegree] at hq
    omega
  · obtain ⟨P, hP, hcard, -⟩ := c8_realizes_c4
    exact hcard ▸ le_totalCoalitionNumber_of_isTotalCoalitionPartition hP

private lemma not_iso_compl_c4_c4 : ¬ Nonempty ((cycleGraph 4)ᶜ ≃g cycleGraph 4) := by
  rintro ⟨e⟩
  have hdeg := e.degree_eq 0
  have hd1 : ((cycleGraph 4)ᶜ).degree 0 = 1 := by decide
  have hd2 : (cycleGraph 4).degree (e 0) = 2 :=
    cycleGraph_degree_three_le (n := 1) (v := e 0)
  omega

private lemma not_iso_p4_c4 : ¬ Nonempty (pathGraph 4 ≃g cycleGraph 4) := by
  rintro ⟨e⟩
  have hdeg := e.degree_eq 0
  have hd1 : (pathGraph 4).degree 0 = 1 := by decide
  have hd2 : (cycleGraph 4).degree (e 0) = 2 :=
    cycleGraph_degree_three_le (n := 1) (v := e 0)
  omega

/-- All three candidate graphs (`cycleGraph 4`, `(cycleGraph 4)ᶜ`, and `pathGraph 4`) occur as
optimal total coalition graphs of an isolate-free graph with $\Delta(G) = 2$ and $TC(G) = 4$. -/
theorem exists_optimal_totalCoalitionGraph_of_maxDegree_two :
    (∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsOptimalTotalCoalitionPartition (cycleGraph 8) P ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g cycleGraph 4)) ∧
    (∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsOptimalTotalCoalitionPartition (cycleGraph 8) P ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g (cycleGraph 4)ᶜ)) ∧
    (∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      IsOptimalTotalCoalitionPartition (cycleGraph 8) P ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P ≃g pathGraph 4)) := by
  obtain ⟨P₁, hP₁, hc₁, hi₁⟩ := c8_realizes_c4
  obtain ⟨P₂, hP₂, hc₂, hi₂⟩ := c8_realizes_compl_c4
  obtain ⟨P₃, hP₃, hc₃, hi₃⟩ := c8_realizes_p4
  have hTC := totalCoalitionNumber_cycleGraph_eight.symm
  exact ⟨⟨P₁, ⟨hP₁, hc₁.trans hTC⟩, hi₁⟩,
    ⟨P₂, ⟨hP₂, hc₂.trans hTC⟩, hi₂⟩,
    ⟨P₃, ⟨hP₃, hc₃.trans hTC⟩, hi₃⟩⟩

/-- Counterexample to the Section 5 line 347 connected-uniqueness claim: `cycleGraph 8` is finite,
connected, and isolate-free with $\Delta = 2$ and $TC = 4$, and admits optimal total coalition
partitions whose total coalition graphs are isomorphic to `(cycleGraph 4)ᶜ` and `pathGraph 4`,
neither of which is isomorphic to `cycleGraph 4`. -/
theorem exists_connected_optimal_totalCoalitionGraph_not_iso_cycleGraph_four :
    (cycleGraph 8).Connected ∧
      (cycleGraph 8).HasNoIsolatedVertices ∧
      (cycleGraph 8).maxDegree = 2 ∧
      totalCoalitionNumber (cycleGraph 8) = 4 ∧
      (∃ P₁ P₂ : Finpartition (Finset.univ : Finset (Fin 8)),
        IsOptimalTotalCoalitionPartition (cycleGraph 8) P₁ ∧
        IsOptimalTotalCoalitionPartition (cycleGraph 8) P₂ ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P₁ ≃g (cycleGraph 4)ᶜ) ∧
        Nonempty (totalCoalitionGraph (cycleGraph 8) P₂ ≃g pathGraph 4) ∧
        ¬ Nonempty (totalCoalitionGraph (cycleGraph 8) P₁ ≃g cycleGraph 4) ∧
        ¬ Nonempty (totalCoalitionGraph (cycleGraph 8) P₂ ≃g cycleGraph 4)) := by
  obtain ⟨-, ⟨P₁, hP₁, ⟨e₁⟩⟩, ⟨P₂, hP₂, ⟨e₂⟩⟩⟩ :=
    exists_optimal_totalCoalitionGraph_of_maxDegree_two
  refine ⟨cycleGraph_eight_connected, cycleGraph_eight_hasNoIsolatedVertices,
    cycleGraph_eight_maxDegree, totalCoalitionNumber_cycleGraph_eight,
    P₁, P₂, hP₁, hP₂, ⟨e₁⟩, ⟨e₂⟩, fun ⟨f₁⟩ ↦ not_iso_compl_c4_c4 ⟨e₁.symm.trans f₁⟩,
    fun ⟨f₂⟩ ↦ not_iso_p4_c4 ⟨e₂.symm.trans f₂⟩⟩

end MaxDegreeTwo

/-! ### 4. Explicit Realizations and Non-Uniqueness for $\Delta(G) = 3, TC(G) = 6, \nu = 3$ -/

section CubicRealizations

/-- Undirected edge list on `Fin 12` defining `cubicWitnessGraph`. -/
def cubicWitnessEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
   (0, 6), (1, 4), (2, 7), (3, 5), (0, 10), (1, 11),
   (2, 9), (3, 8), (4, 11), (5, 10), (6, 9), (7, 8)]

/-- Undirected edge list on `Fin 12` defining `cubicWitnessGraphAlt`. -/
def cubicWitnessAltEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 4), (0, 9), (1, 6), (1, 10), (2, 3),
   (2, 7), (2, 8), (3, 5), (3, 11), (4, 7), (4, 8),
   (5, 6), (5, 10), (6, 11), (7, 9), (8, 9), (10, 11)]

/-- Concrete 12-vertex cubic isolate-free graph realizing six pairwise non-isomorphic optimal
total coalition graphs (`cubicCandidate k` for `k ∈ {0, 1, 2, 3, 5, 9}`) at $\Delta(G) = 3$,
$TC(G) = 6$, and $\nu = 3$. -/
def cubicWitnessGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    (cubicWitnessEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency on `cubicWitnessGraph`. -/
instance instDecidableRelCubicWitnessGraphAdj : DecidableRel cubicWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (cubicWitnessEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true))

/-- Concrete 12-vertex cubic isolate-free graph realizing `cubicCandidate 6` at $\Delta(G) = 3$,
$TC(G) = 6$, and $\nu = 3$. -/
def cubicWitnessGraphAlt : SimpleGraph (Fin 12) where
  Adj u v :=
    (cubicWitnessAltEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency on `cubicWitnessGraphAlt`. -/
instance instDecidableRelCubicWitnessGraphAltAdj : DecidableRel cubicWitnessGraphAlt.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (cubicWitnessAltEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true))

/-- `cubicWitnessGraph` has no isolated vertices. -/
lemma cubicWitnessGraph_hasNoIsolatedVertices : cubicWitnessGraph.HasNoIsolatedVertices := by
  intro v; revert v; decide

/-- `cubicWitnessGraph` has maximum degree `3`. -/
lemma cubicWitnessGraph_maxDegree : cubicWitnessGraph.maxDegree = 3 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
    fin_cases v <;> decide
  · have h0 : cubicWitnessGraph.degree 0 = 3 := by decide
    exact h0 ▸ cubicWitnessGraph.degree_le_maxDegree 0

/-- `cubicWitnessGraphAlt` has no isolated vertices. -/
lemma cubicWitnessGraphAlt_hasNoIsolatedVertices : cubicWitnessGraphAlt.HasNoIsolatedVertices := by
  intro v; revert v; decide

/-- `cubicWitnessGraphAlt` has maximum degree `3`. -/
lemma cubicWitnessGraphAlt_maxDegree : cubicWitnessGraphAlt.maxDegree = 3 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
    fin_cases v <;> decide
  · have h0 : cubicWitnessGraphAlt.degree 0 = 3 := by decide
    exact h0 ▸ cubicWitnessGraphAlt.degree_le_maxDegree 0

/-- Every candidate graph `cubicCandidate k` has no isolated vertices. -/
lemma cubicCandidate_hasNoIsolatedVertices (k : Fin 13) :
    (cubicCandidate k).HasNoIsolatedVertices := by
  intro v; fin_cases k <;> revert v <;> decide

/-- Every candidate graph `cubicCandidate k` has maximum matching size `3`. -/
lemma cubicCandidate_maxMatchingSize (k : Fin 13) :
    (cubicCandidate k).maxMatchingSize = 3 := by
  apply le_antisymm
  · have h2 := two_mul_maxMatchingSize_le_card (cubicCandidate k)
    simp only [Fintype.card_fin] at h2
    omega
  · have hle : cubicCandidate 0 ≤ cubicCandidate k := by
      intro u v
      fin_cases k <;> revert u v <;> decide
    refine le_trans ?_ (maxMatchingSize_mono hle)
    let M : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
    have hM : (cubicCandidate 0).IsMatchingSet (M : Set (Sym2 (Fin 6))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;> decide
      · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · rw [Set.disjoint_left]; intro z hz1 hz2
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hz1 hz2; omega
        · rw [Set.disjoint_left]; intro z hz1 hz2
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hz1 hz2; omega
        · rw [Set.disjoint_left]; intro z hz1 hz2
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hz1 hz2; omega
        · exact (hne rfl).elim
        · rw [Set.disjoint_left]; intro z hz1 hz2
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hz1 hz2; omega
        · rw [Set.disjoint_left]; intro z hz1 hz2
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hz1 hz2; omega
        · rw [Set.disjoint_left]; intro z hz1 hz2
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hz1 hz2; omega
        · exact (hne rfl).elim
    have hMcard : M.card = 3 := by decide
    exact hMcard ▸ hM.card_le_maxMatchingSize

private def classesCand0 : Fin 6 → Finset (Fin 12)
  | 0 => {0, 1, 2} | 1 => {3} | 2 => {5, 6, 7} | 3 => {4} | 4 => {8, 9, 11} | 5 => {10}

private def classesCand1 : Fin 6 → Finset (Fin 12)
  | 0 => {4, 5, 6} | 1 => {7} | 2 => {8, 9, 11} | 3 => {10} | 4 => {0, 1, 2} | 5 => {3}

private def classesCand2 : Fin 6 → Finset (Fin 12)
  | 0 => {8, 9, 10} | 1 => {11} | 2 => {0, 1, 2} | 3 => {3} | 4 => {4, 5, 6} | 5 => {7}

private def classesCand3 : Fin 6 → Finset (Fin 12)
  | 0 => {4, 5, 6} | 1 => {7} | 2 => {8, 10, 11} | 3 => {9} | 4 => {0, 1, 2} | 5 => {3}

private def classesCand5 : Fin 6 → Finset (Fin 12)
  | 0 => {0, 1, 2} | 1 => {3} | 2 => {4, 5, 7} | 3 => {6} | 4 => {8, 9, 10} | 5 => {11}

private def classesCand6 : Fin 6 → Finset (Fin 12)
  | 0 => {0, 1, 2} | 1 => {3} | 2 => {4, 5} | 3 => {6, 7} | 4 => {8, 9, 10} | 5 => {11}

private def classesCand9 : Fin 6 → Finset (Fin 12)
  | 0 => {4, 5, 6} | 1 => {7} | 2 => {8, 10, 11} | 3 => {9} | 4 => {0, 1, 3} | 5 => {2}

private lemma optimal_of_cubic_realization {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (hΔ : G.maxDegree = 3) {k : Fin 13}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P)
    (hcard : P.parts.card = 6) (hiso : Nonempty (totalCoalitionGraph G P ≃g cubicCandidate k)) :
    totalCoalitionNumber G = 6 ∧
      IsOptimalTotalCoalitionPartition G P ∧
      (totalCoalitionGraph G P).maxMatchingSize = 3 := by
  have hTC_le : totalCoalitionNumber G ≤ 6 := by
    have hodd : Odd G.maxDegree := hΔ ▸ ⟨1, rfl⟩
    have h := totalCoalitionNumber_le_of_odd_maxDegree hG hodd
    rw [hΔ] at h
    exact h
  have hTC_ge : 6 ≤ totalCoalitionNumber G :=
    hcard ▸ le_totalCoalitionNumber_of_isTotalCoalitionPartition hP
  have hTC : totalCoalitionNumber G = 6 := le_antisymm hTC_le hTC_ge
  obtain ⟨e⟩ := hiso
  exact ⟨hTC, ⟨hP, hcard.trans hTC.symm⟩,
    (maxMatchingSize_congr e).trans (cubicCandidate_maxMatchingSize k)⟩

private lemma g12_realizes (k : Fin 13) (C : Fin 6 → Finset (Fin 12))
    (hdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ v : Fin 12, ∃ i, v ∈ C i)
    (hsingle : ∀ i : Fin 6, isFinsetTotalDom cubicWitnessGraph (C i) = false)
    (hpair : ∀ i j : Fin 6, i ≠ j →
      isFinsetTotalDom cubicWitnessGraph (C i ∪ C j) = decide ((cubicCandidate k).Adj i j)) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate k) := by
  have hr := realizes_of_indexed cubicWitnessGraph (cubicCandidate k) C hdisj hne hcov
    (cubicCandidate_hasNoIsolatedVertices k) hsingle hpair
  obtain ⟨hTC, hopt, hm⟩ := optimal_of_cubic_realization cubicWitnessGraph_hasNoIsolatedVertices
    cubicWitnessGraph_maxDegree hr.1 hr.2.1 hr.2.2
  exact ⟨_, hTC, hopt, hm, hr.2.2⟩

private lemma g12_realizes_zero :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate 0) :=
  g12_realizes 0 classesCand0 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g12_realizes_one :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate 1) :=
  g12_realizes 1 classesCand1 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g12_realizes_two :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate 2) :=
  g12_realizes 2 classesCand2 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g12_realizes_three :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate 3) :=
  g12_realizes 3 classesCand3 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g12_realizes_five :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate 5) :=
  g12_realizes 5 classesCand5 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g12_realizes_nine :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraph P ∧
      (totalCoalitionGraph cubicWitnessGraph P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraph P ≃g cubicCandidate 9) :=
  g12_realizes 9 classesCand9 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g12Alt_realizes_six :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 12)),
      totalCoalitionNumber cubicWitnessGraphAlt = 6 ∧
      IsOptimalTotalCoalitionPartition cubicWitnessGraphAlt P ∧
      (totalCoalitionGraph cubicWitnessGraphAlt P).maxMatchingSize = 3 ∧
      Nonempty (totalCoalitionGraph cubicWitnessGraphAlt P ≃g cubicCandidate 6) := by
  have hr := realizes_of_indexed cubicWitnessGraphAlt (cubicCandidate 6) classesCand6
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (by decide)
    (by decide)
    (cubicCandidate_hasNoIsolatedVertices 6)
    (by decide)
    (by decide)
  obtain ⟨hTC, hopt, hm⟩ := optimal_of_cubic_realization cubicWitnessGraphAlt_hasNoIsolatedVertices
    cubicWitnessGraphAlt_maxDegree hr.1 hr.2.1 hr.2.2
  exact ⟨_, hTC, hopt, hm, hr.2.2⟩

private lemma k33_realizes_twelve :
    (cubicCandidate 12).HasNoIsolatedVertices ∧
      (cubicCandidate 12).maxDegree = 3 ∧
      totalCoalitionNumber (cubicCandidate 12) = 6 ∧
      IsOptimalTotalCoalitionPartition (cubicCandidate 12) (singletonFinpartition (Fin 6)) ∧
      (totalCoalitionGraph (cubicCandidate 12) (singletonFinpartition (Fin 6))).maxMatchingSize =
        3 ∧
      Nonempty (totalCoalitionGraph (cubicCandidate 12) (singletonFinpartition (Fin 6)) ≃g
        cubicCandidate 12) := by
  have hmp : (cubicCandidate 12).IsCompleteMultipartite := by
    refine ⟨fun a b c ↦ ?_⟩
    revert a b c
    decide
  have hG := cubicCandidate_hasNoIsolatedVertices 12
  have hΔ : (cubicCandidate 12).maxDegree = 3 := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
      fin_cases v <;> decide
    · have h0 : (cubicCandidate 12).degree 0 = 3 := by decide
      exact h0 ▸ (cubicCandidate 12).degree_le_maxDegree 0
  obtain ⟨hopt, hTC, ⟨e⟩⟩ := isOptimalTotalCoalitionPartition_singletonFinpartition hG hmp
  have hTC6 : totalCoalitionNumber (cubicCandidate 12) = 6 := hTC
  have hm : (totalCoalitionGraph (cubicCandidate 12)
      (singletonFinpartition (Fin 6))).maxMatchingSize = 3 :=
    (maxMatchingSize_congr e).trans (cubicCandidate_maxMatchingSize 12)
  exact ⟨hG, hΔ, hTC6, hopt, hm, ⟨e⟩⟩

/-- Necessary and sufficient characterization of all 6-vertex optimal total coalition graphs with
$\Delta(G) = 3$, $TC(G) = 6$, and $\nu(TCG(G, P)) = 3$: `cubicCandidate k` is realized if and only
if `IsRealizableCubicCandidate k` (`k ∈ {0, 1, 2, 3, 5, 6, 9, 12}`). -/
theorem exists_optimal_totalCoalitionGraph_iso_cubicCandidate_iff (k : Fin 13) :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj) (P : Finpartition (Finset.univ : Finset V)),
        G.HasNoIsolatedVertices ∧ G.maxDegree = 3 ∧ totalCoalitionNumber G = 6 ∧
        IsOptimalTotalCoalitionPartition G P ∧
        (totalCoalitionGraph G P).maxMatchingSize = 3 ∧
        Nonempty (totalCoalitionGraph G P ≃g cubicCandidate k)) ↔
      IsRealizableCubicCandidate k := by
  refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨V, _, _, G, _, P, _, hΔ, hTC, hP, _, hiso⟩
    by_contra hnot
    exact not_nonempty_totalCoalitionGraph_iso_cubicCandidate_of_not_realizable hΔ hTC hP hnot hiso
  · rcases (isRealizableCubicCandidate_iff k).mp hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12_realizes_zero
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraph, inferInstance, P,
        cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC, hopt, hm, hiso⟩
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12_realizes_one
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraph, inferInstance, P,
        cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC, hopt, hm, hiso⟩
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12_realizes_two
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraph, inferInstance, P,
        cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC, hopt, hm, hiso⟩
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12_realizes_three
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraph, inferInstance, P,
        cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC, hopt, hm, hiso⟩
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12_realizes_five
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraph, inferInstance, P,
        cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC, hopt, hm, hiso⟩
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12Alt_realizes_six
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraphAlt, inferInstance, P,
        cubicWitnessGraphAlt_hasNoIsolatedVertices, cubicWitnessGraphAlt_maxDegree, hTC, hopt, hm,
        hiso⟩
    · obtain ⟨P, hTC, hopt, hm, hiso⟩ := g12_realizes_nine
      exact ⟨Fin 12, inferInstance, inferInstance, cubicWitnessGraph, inferInstance, P,
        cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC, hopt, hm, hiso⟩
    · obtain ⟨hG, hΔ, hTC, hopt, hm, hiso⟩ := k33_realizes_twelve
      exact ⟨Fin 6, inferInstance, inferInstance, cubicCandidate 12, inferInstance,
        singletonFinpartition (Fin 6), hG, hΔ, hTC, hopt, hm, hiso⟩

/-- Non-uniqueness of optimal total coalition graphs at $\Delta(G) = 3$ even with fixed matching
number (`fig:opt` / Section 4 line 334): `cubicWitnessGraph` has $\Delta(G) = 3$ and $TC(G) = 6$,
and admits two optimal total coalition partitions both having matching number `3` whose total
coalition graphs are not isomorphic. -/
theorem exists_nonisomorphic_optimal_totalCoalitionGraphs_fixed_matching :
    cubicWitnessGraph.HasNoIsolatedVertices ∧
      cubicWitnessGraph.maxDegree = 3 ∧
      totalCoalitionNumber cubicWitnessGraph = 6 ∧
      ∃ P₁ P₂ : Finpartition (Finset.univ : Finset (Fin 12)),
        IsOptimalTotalCoalitionPartition cubicWitnessGraph P₁ ∧
        IsOptimalTotalCoalitionPartition cubicWitnessGraph P₂ ∧
        (totalCoalitionGraph cubicWitnessGraph P₁).maxMatchingSize = 3 ∧
        (totalCoalitionGraph cubicWitnessGraph P₂).maxMatchingSize = 3 ∧
        ¬ Nonempty (totalCoalitionGraph cubicWitnessGraph P₁ ≃g
          totalCoalitionGraph cubicWitnessGraph P₂) := by
  obtain ⟨P₁, hTC, hP₁, hm₁, ⟨e₁⟩⟩ := g12_realizes_one
  obtain ⟨P₂, -, hP₂, hm₂, ⟨e₂⟩⟩ := g12_realizes_five
  refine ⟨cubicWitnessGraph_hasNoIsolatedVertices, cubicWitnessGraph_maxDegree, hTC,
    P₁, P₂, hP₁, hP₂, hm₁, hm₂, fun ⟨f⟩ ↦ ?_⟩
  exact not_nonempty_iso_cubicCandidate_of_ne (by decide : (1 : Fin 13) ≠ 5)
    ⟨e₁.symm.trans (f.trans e₂)⟩

end CubicRealizations

end Papers.arxiv_2301_09979

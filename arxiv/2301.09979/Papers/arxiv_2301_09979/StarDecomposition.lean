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

public import Papers.arxiv_2301_09979.QuadraticBounds

/-!
# Star-Clique Decomposition for Extremal Total Coalition Graphs

Proves the structural star-clique isomorphism for total coalition partitions attaining
$|\Psi| = \nu(TCG(G, \Psi))(\Delta(G) - \nu(TCG(G, \Psi)) + 2)$ when either
$\Delta(G) - \nu \ge 2$ or ($\Delta(G) - \nu = 1$ and $\nu \ge 2$), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_starClique_of_card_parts_eq`: isomorphism
  between $TCG(G, \Psi)$ and `starCliqueGraph ν (Δ - ν + 1)`.

## Source correspondence

Supports the structural decomposition shared by Section 4 and Section 5 ($\Delta(G) = 4$ and
$\Delta(G) = 3, \nu = 2$) of `arXiv:2301.09979`.

## Formalization Notes

See `README.md#formalization-notes` for proof-detail notes on the center-clique vertex choice
and the $\Delta = 5, \nu = 4$ two-leaf case.
-/

public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

section StarDecomposition

variable {V : Type*}

private lemma nonempty_of_lt_maxDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hlt : m < G.maxDegree) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hlt

private lemma card_le_maxDegree_of_forall_hits [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)} (v : V) (T : Finset P.parts)
    (hhits : ∀ Z ∈ T, ∃ w ∈ G.neighborFinset v, w ∈ Z.1) :
    T.card ≤ G.maxDegree := by
  classical
  choose f hfN hfZ using hhits
  calc
    T.card = (T.attach.image fun Z ↦ f Z.1 Z.2).card := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩ h
          apply Subtype.ext
          by_contra hne
          have heq : f Z₁ hZ₁ = f Z₂ hZ₂ := h
          exact Finset.disjoint_left.mp (P.disjoint Z₁.2 Z₂.2 (Subtype.coe_ne_coe.mpr hne))
            (hfZ Z₁ hZ₁) (heq ▸ hfZ Z₂ hZ₂)
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card fun w hw ↦ by
        obtain ⟨⟨Z, hZ⟩, -, rfl⟩ := Finset.mem_image.mp hw
        exact hfN Z hZ
    _ = G.degree v := card_neighborFinset_eq_degree G v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

private lemma exists_hit_of_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)} (v : V)
    {C Z : P.parts} (hC : ∀ u ∈ C.1, ¬ G.Adj v u) (hCZ : (totalCoalitionGraph G P).Adj C Z) :
    ∃ w ∈ G.neighborFinset v, w ∈ Z.1 := by
  obtain ⟨w, hwCZ, hvw⟩ := hCZ.2.2.2 v
  rcases hwCZ with hwC | hwZ
  · exact (hC w hwC hvw).elim
  · exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwZ⟩

private lemma exists_hit_of_edge_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)} (v : V)
    {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    {e : Sym2 P.parts} (he : e ∈ M) :
    ∃ Z ∈ e, ∃ w ∈ G.neighborFinset v, w ∈ Z.1 := by
  have he_edge : e ∈ (totalCoalitionGraph G P).edgeSet := hM.1 he
  induction e using Sym2.ind with | _ A B =>
  obtain ⟨w, hwAB, hvw⟩ := he_edge.2.2.2 v
  rcases hwAB with hwA | hwB
  · exact ⟨A, Sym2.mem_mk_left A B, w, (mem_neighborFinset G v w).mpr hvw,
      Finset.mem_coe.mp hwA⟩
  · exact ⟨B, Sym2.mem_mk_right A B, w, (mem_neighborFinset G v w).mpr hvw,
      Finset.mem_coe.mp hwB⟩

private lemma disjoint_sym2_of_ne {α : Type*} {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (s(a, b) : Set α) (s(c, d) : Set α) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz2 with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

private lemma ne_of_disjoint_sym2 {α : Type*} {a b : Sym2 α}
    (h : Disjoint (a : Set α) (b : Set α)) : a ≠ b := by
  intro hab
  subst hab
  induction a using Sym2.ind with | _ x y =>
  exact Set.disjoint_left.mp h (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x y)

private lemma isMatchingSet_pair {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {e₁ e₂ : Sym2 α} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet)
    (hd : Disjoint (e₁ : Set α) (e₂ : Set α)) :
    H.IsMatchingSet (({e₁, e₂} : Finset (Sym2 α)) : Set (Sym2 α)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> assumption
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hab rfl).elim

private lemma isMatchingSet_triple {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {e₁ e₂ e₃ : Sym2 α} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet) (he₃ : e₃ ∈ H.edgeSet)
    (hd₁₂ : Disjoint (e₁ : Set α) (e₂ : Set α))
    (hd₁₃ : Disjoint (e₁ : Set α) (e₃ : Set α))
    (hd₂₃ : Disjoint (e₂ : Set α) (e₃ : Set α)) :
    H.IsMatchingSet (({e₁, e₂, e₃} : Finset (Sym2 α)) : Set (Sym2 α)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact (hab rfl).elim
      | exact hd₁₂
      | exact hd₁₂.symm
      | exact hd₁₃
      | exact hd₁₃.symm
      | exact hd₂₃
      | exact hd₂₃.symm

private lemma not_adj_of_matching_replace {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {M M_rem M_add : Finset (Sym2 α)}
    (hM : H.IsMatchingSet (M : Set (Sym2 α))) (hMcard : M.card = H.maxMatchingSize)
    (hrem_sub : M_rem ⊆ M) (hlt : M_rem.card < M_add.card)
    (hMadd : H.IsMatchingSet (M_add : Set (Sym2 α)))
    (hdisj : ∀ a ∈ M_add, ∀ b ∈ M \ M_rem, Disjoint (a : Set α) (b : Set α)) :
    False := by
  have hdisj_sets : Disjoint M_add (M \ M_rem) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have hne := hMadd.not_isDiag ha
    induction a using Sym2.ind with | _ x y =>
    exact Set.disjoint_left.mp (hdisj _ ha _ hb) (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x y)
  have hM' : H.IsMatchingSet (((M_add ∪ (M \ M_rem) : Finset (Sym2 α)) : Set (Sym2 α))) := by
    refine ⟨?_, ?_⟩
    · simp only [Finset.coe_union, Set.union_subset_iff]
      exact ⟨hMadd.1, fun e he ↦ hM.1 (Finset.mem_sdiff.mp he).1⟩
    · intro a ha b hb hab
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hMadd.2 ha hb hab
      · exact hdisj a ha b hb
      · exact (hdisj b hb a ha).symm
      · exact hM.2 (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
  have hle := hM'.card_le_maxMatchingSize
  rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_sdiff_of_subset hrem_sub, hMcard] at hle
  have hle_rem : M_rem.card ≤ H.maxMatchingSize := hMcard ▸ Finset.card_le_card hrem_sub
  omega

private lemma outside_partition_props [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = (totalCoalitionGraph G P).maxMatchingSize)
    (hlt : M.card < G.maxDegree)
    (hcard : P.parts.card = M.card * (G.maxDegree - M.card + 2)) :
    (Finset.univ \ edgeMatchingVerts M = M.biUnion (edgeOutsideNeighbors G P M)) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
        Disjoint (edgeOutsideNeighbors G P M e₁) (edgeOutsideNeighbors G P M e₂)) ∧
      (∀ e ∈ M, (edgeOutsideNeighbors G P M e).card = G.maxDegree - M.card) := by
  classical
  have hcov : Finset.univ \ edgeMatchingVerts M ⊆ M.biUnion (edgeOutsideNeighbors G P M) := by
    intro X hX
    rw [Finset.mem_sdiff] at hX
    obtain ⟨e, heM, heOut⟩ := exists_mem_edgeOutsideNeighbors_of_notMem hP hM hMcard hX.2
    exact Finset.mem_biUnion.mpr ⟨e, heM, heOut⟩
  have hsub : M.biUnion (edgeOutsideNeighbors G P M) ⊆ Finset.univ \ edgeMatchingVerts M := by
    intro X hX
    obtain ⟨e, -, heX⟩ := Finset.mem_biUnion.mp hX
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ X,
      ((mem_edgeOutsideNeighbors G P M e X).mp heX).1⟩
  have heq_set : Finset.univ \ edgeMatchingVerts M = M.biUnion (edgeOutsideNeighbors G P M) :=
    Finset.Subset.antisymm hcov hsub
  have h_part : P.parts.card =
      2 * M.card + (M.biUnion (edgeOutsideNeighbors G P M)).card := by
    have hcard_univ : (Finset.univ : Finset P.parts).card =
        (edgeMatchingVerts M).card + (Finset.univ \ edgeMatchingVerts M).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    rw [Finset.card_univ, Fintype.card_coe] at hcard_univ
    rw [hcard_univ, hM.card_edgeMatchingVerts, heq_set]
  have hbi_le : (M.biUnion (edgeOutsideNeighbors G P M)).card ≤
      ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card := Finset.card_biUnion_le
  have hsum_le : ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card ≤
      M.card * (G.maxDegree - M.card) := by
    calc
      ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card
          ≤ ∑ _e ∈ M, (G.maxDegree - M.card) := Finset.sum_le_sum fun e he ↦
              card_edgeOutsideNeighbors_le hP hM hMcard hlt he
      _ = M.card * (G.maxDegree - M.card) := by simp
  have hmul_eq : M.card * (G.maxDegree - M.card + 2) =
      2 * M.card + M.card * (G.maxDegree - M.card) := by ring
  have hbi_eq : (M.biUnion (edgeOutsideNeighbors G P M)).card =
      ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card := by omega
  have hsum_eq : ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card =
      M.card * (G.maxDegree - M.card) := by omega
  have hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      Disjoint (edgeOutsideNeighbors G P M e₁) (edgeOutsideNeighbors G P M e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro X hX₁ hX₂
    have hsub1 : M.biUnion (edgeOutsideNeighbors G P M) ⊆
        (M.erase e₁).biUnion (edgeOutsideNeighbors G P M) ∪
          ((edgeOutsideNeighbors G P M e₁).erase X) := by
      intro Y hY
      obtain ⟨e, heM, heY⟩ := Finset.mem_biUnion.mp hY
      by_cases hee₁ : e = e₁
      · subst hee₁
        by_cases hYX : Y = X
        · subst hYX
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨e₂, Finset.mem_erase.mpr ⟨hne.symm, he₂⟩, hX₂⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hYX, heY⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_erase.mpr ⟨hee₁, heM⟩, heY⟩)
    have hlt_bi : (M.biUnion (edgeOutsideNeighbors G P M)).card <
        ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card := by
      calc
        (M.biUnion (edgeOutsideNeighbors G P M)).card
            ≤ ((M.erase e₁).biUnion (edgeOutsideNeighbors G P M) ∪
                ((edgeOutsideNeighbors G P M e₁).erase X)).card := Finset.card_le_card hsub1
        _ ≤ ((M.erase e₁).biUnion (edgeOutsideNeighbors G P M)).card +
              ((edgeOutsideNeighbors G P M e₁).erase X).card := Finset.card_union_le _ _
        _ ≤ (∑ e ∈ M.erase e₁, (edgeOutsideNeighbors G P M e).card) +
              ((edgeOutsideNeighbors G P M e₁).card - 1) :=
            Nat.add_le_add Finset.card_biUnion_le (by rw [Finset.card_erase_of_mem hX₁])
        _ < (∑ e ∈ M.erase e₁, (edgeOutsideNeighbors G P M e).card) +
              (edgeOutsideNeighbors G P M e₁).card := by
            have hpos : 0 < (edgeOutsideNeighbors G P M e₁).card := Finset.card_pos.mpr ⟨X, hX₁⟩
            omega
        _ = ∑ e ∈ M, (edgeOutsideNeighbors G P M e).card := by
            rw [add_comm, Finset.add_sum_erase M (fun e ↦ (edgeOutsideNeighbors G P M e).card) he₁]
    omega
  have hcards : ∀ e ∈ M, (edgeOutsideNeighbors G P M e).card = G.maxDegree - M.card := by
    intro e he
    by_contra hne
    have hlt_e : (edgeOutsideNeighbors G P M e).card < G.maxDegree - M.card :=
      lt_of_le_of_ne (card_edgeOutsideNeighbors_le hP hM hMcard hlt he) hne
    have hlt_sum : ∑ e' ∈ M, (edgeOutsideNeighbors G P M e').card <
        ∑ _e' ∈ M, (G.maxDegree - M.card) :=
      Finset.sum_lt_sum (fun e' he' ↦ card_edgeOutsideNeighbors_le hP hM hMcard hlt he')
        ⟨e, he, hlt_e⟩
    simp only [Finset.sum_const, smul_eq_mul] at hlt_sum
    omega
  exact ⟨heq_set, hdisj, hcards⟩

private lemma exists_unique_endpoint_adj_of_one_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hΔ : G.maxDegree - M.card = 1) (hM2 : 2 ≤ M.card)
    (hdisj_out : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      Disjoint (edgeOutsideNeighbors G P M e₁) (edgeOutsideNeighbors G P M e₂))
    (hcards : ∀ e ∈ M, (edgeOutsideNeighbors G P M e).card = 1)
    {e : Sym2 P.parts} (he : e ∈ M) :
    ∃ A ∈ e, ∃ B ∈ e, A ≠ B ∧
      ∀ X ∈ edgeOutsideNeighbors G P M e,
        (totalCoalitionGraph G P).Adj A X ∧ ¬ (totalCoalitionGraph G P).Adj B X := by
  classical
  have hnd : ¬ e.IsDiag := hM.not_isDiag he
  induction e using Sym2.ind with | _ A B =>
  have hAB : A ≠ B := by simpa using hnd
  have he_card : (edgeOutsideNeighbors G P M s(A, B)).card = 1 := hcards s(A, B) he
  obtain ⟨X, hX_eq⟩ := Finset.card_eq_one.mp he_card
  have hX : X ∈ edgeOutsideNeighbors G P M s(A, B) := hX_eq ▸ Finset.mem_singleton_self X
  obtain ⟨hXnot, E, hEe, hEX⟩ := (mem_edgeOutsideNeighbors G P M s(A, B) X).mp hX
  have hnot_both : ¬ ((totalCoalitionGraph G P).Adj A X ∧ (totalCoalitionGraph G P).Adj B X) := by
    rintro ⟨hAX, hBX⟩
    have hne_er : (M.erase s(A, B)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem he]
      omega
    let e' := hne_er.choose
    have he' : e' ∈ M.erase s(A, B) := hne_er.choose_spec
    have he'M : e' ∈ M := Finset.mem_of_mem_erase he'
    have he'ne : e' ≠ s(A, B) := Finset.ne_of_mem_erase he'
    obtain ⟨Y, hY_eq⟩ := Finset.card_eq_one.mp (hcards e' he'M)
    have hY : Y ∈ edgeOutsideNeighbors G P M e' := hY_eq ▸ Finset.mem_singleton_self Y
    obtain ⟨hYnot, C, hCe', hCY⟩ := (mem_edgeOutsideNeighbors G P M e' Y).mp hY
    have hnd' : ¬ e'.IsDiag := hM.not_isDiag he'M
    obtain ⟨P₁, P₂, he'_eq⟩ : ∃ P₁ P₂, e' = s(P₁, P₂) := by
      induction e' using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
    have hP12 : P₁ ≠ P₂ := by simpa [he'_eq] using hnd'
    obtain ⟨D, hDe', hCD⟩ : ∃ D ∈ e', C ≠ D := by
      rw [he'_eq] at hCe' ⊢
      rcases Sym2.mem_iff.mp hCe' with rfl | rfl
      · exact ⟨P₂, Sym2.mem_mk_right C P₂, hP12⟩
      · exact ⟨P₁, Sym2.mem_mk_left P₁ C, hP12.symm⟩
    have hCD_adj : (totalCoalitionGraph G P).Adj C D := by
      have he'_edge : e' ∈ (totalCoalitionGraph G P).edgeSet := hM.1 he'M
      rw [he'_eq] at hCe' hDe' he'_edge
      rcases Sym2.mem_iff.mp hCe' with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hDe' with rfl | rfl
      · exact (hCD rfl).elim
      · exact he'_edge
      · exact he'_edge.symm
      · exact (hCD rfl).elim
    have hnotC : ¬ IsTotalDominatingSet G (C.1 : Set V) := hP.1 C.1 C.2
    rw [isTotalDominatingSet_iff, not_forall] at hnotC
    obtain ⟨v, hv⟩ := hnotC
    push Not at hv
    let hits : P.parts → Prop := fun Z ↦ ∃ w ∈ G.neighborFinset v, w ∈ Z.1
    have hhits_edge : ∀ {U W : P.parts}, (totalCoalitionGraph G P).Adj U W →
        hits U ∨ hits W := by
      intro U W hUW
      obtain ⟨w, hwUW, hvw⟩ := hUW.2.2.2 v
      rcases hwUW with hwU | hwW
      · left; exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwU⟩
      · right; exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwW⟩
    have hD_hits : hits D := exists_hit_of_adj v hv hCD_adj
    have hY_hits : hits Y := exists_hit_of_adj v hv hCY
    have hAB_adj : (totalCoalitionGraph G P).Adj A B := hM.1 he
    have h_or1 : hits A ∨ hits B := hhits_edge hAB_adj
    have h_or2 : hits A ∨ hits X := hhits_edge hAX
    have h_or3 : hits B ∨ hits X := hhits_edge hBX
    have hAvm : A ∈ edgeMatchingVerts M :=
      (mem_edgeMatchingVerts_iff).mpr ⟨s(A, B), he, Sym2.mem_mk_left A B⟩
    have hBvm : B ∈ edgeMatchingVerts M :=
      (mem_edgeMatchingVerts_iff).mpr ⟨s(A, B), he, Sym2.mem_mk_right A B⟩
    have hXA : X ≠ A := fun h ↦ hXnot (h ▸ hAvm)
    have hXB : X ≠ B := fun h ↦ hXnot (h ▸ hBvm)
    let T3 : Finset P.parts := ({A, B, X} : Finset P.parts).filter hits
    have hT3_card : 2 ≤ T3.card := by
      by_cases hA : hits A
      · rcases h_or3 with hB | hX'
        · have hsub : {A, B} ⊆ T3 := fun z hz ↦ by
            simp only [T3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp [hA, hB]
          exact (Finset.card_pair hAB).symm.trans_le (Finset.card_le_card hsub)
        · have hsub : {A, X} ⊆ T3 := fun z hz ↦ by
            simp only [T3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp [hA, hX']
          exact (Finset.card_pair hXA.symm).symm.trans_le (Finset.card_le_card hsub)
      · have hB : hits B := h_or1.resolve_left hA
        have hX' : hits X := h_or2.resolve_left hA
        have hsub : {B, X} ⊆ T3 := fun z hz ↦ by
          simp only [T3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp [hB, hX']
        exact (Finset.card_pair hXB.symm).symm.trans_le (Finset.card_le_card hsub)
    let Mrest := (M.erase s(A, B)).erase e'
    have hMrest_wit : ∀ e'' ∈ Mrest, ∃ Z ∈ e'', hits Z := fun e'' he'' ↦
      exists_hit_of_edge_mem v hM (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he''))
    let clsRest : Mrest → P.parts := fun e'' ↦ (hMrest_wit e''.1 e''.2).choose
    have hclsRest_inj : Function.Injective clsRest := by
      intro e₁ e₂ hxy
      apply Subtype.ext
      by_contra hne
      have he₁M : e₁.1 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase e₁.2)
      have he₂M : e₂.1 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase e₂.2)
      have hcl : (hMrest_wit e₁.1 e₁.2).choose = (hMrest_wit e₂.1 e₂.2).choose := hxy
      exact Set.disjoint_left.mp (hM.2 he₁M he₂M hne)
        (hMrest_wit e₁.1 e₁.2).choose_spec.1 (hcl ▸ (hMrest_wit e₂.1 e₂.2).choose_spec.1)
    let Trest : Finset P.parts := Mrest.attach.image clsRest
    have hTrest_card : Trest.card = M.card - 2 := by
      rw [Finset.card_image_of_injective _ hclsRest_inj, Finset.card_attach,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he'ne, he'M⟩),
        Finset.card_erase_of_mem he]
      omega
    let T : Finset P.parts := insert D (insert Y (T3 ∪ Trest))
    have hdisj_ee' := hM.2 he he'M he'ne.symm
    have hD_ne_Y : D ≠ Y := fun h ↦ hYnot (h ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e', he'M, hDe'⟩)
    have hYX : Y ≠ X := fun h ↦
      Finset.disjoint_left.mp (hdisj_out s(A, B) he e' he'M he'ne.symm) hX (h ▸ hY)
    have hD_nmem : D ∉ insert Y (T3 ∪ Trest) := by
      simp only [Finset.mem_insert, Finset.mem_union, T3, Finset.mem_filter,
        Trest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rintro (rfl | ⟨hDm, -⟩ | ⟨e'', he'', hDe''⟩)
      · exact hD_ne_Y rfl
      · rcases hDm with rfl | rfl | hDm
        · exact Set.disjoint_left.mp hdisj_ee' (Sym2.mem_mk_left D B) hDe'
        · exact Set.disjoint_left.mp hdisj_ee' (Sym2.mem_mk_right A D) hDe'
        · rw [Finset.mem_singleton] at hDm
          exact hXnot (hDm ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e', he'M, hDe'⟩)
      · have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
        have he''_ne : e'' ≠ e' := Finset.ne_of_mem_erase he''
        exact Set.disjoint_left.mp (hM.2 he'M he''M he''_ne.symm) hDe'
          (hDe'' ▸ (hMrest_wit e'' he'').choose_spec.1)
    have hY_nmem : Y ∉ T3 ∪ Trest := by
      simp only [Finset.mem_union, T3, Finset.mem_filter, Trest, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      rintro (⟨hYm, -⟩ | ⟨e'', he'', hYe''⟩)
      · rcases Finset.mem_insert.mp hYm with rfl | hYm
        · exact hYnot hAvm
        · rcases Finset.mem_insert.mp hYm with rfl | hYm
          · exact hYnot hBvm
          · rw [Finset.mem_singleton] at hYm; exact hYX hYm
      · have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
        have hC := (hMrest_wit e'' he'').choose_spec.1
        exact hYnot (hYe'' ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e'', he''M, hC⟩)
    have hT3_disj_Trest : Disjoint T3 Trest := by
      rw [Finset.disjoint_left]
      intro Z hZT3 hZTr
      simp only [Trest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hZTr
      obtain ⟨e'', he'', rfl⟩ := hZTr
      have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
      have he''_ne : e'' ≠ s(A, B) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he'')
      have hC := (hMrest_wit e'' he'').choose_spec.1
      have hZm := (Finset.mem_filter.mp hZT3).1
      rcases Finset.mem_insert.mp hZm with hZA | hZm
      · exact Set.disjoint_left.mp (hM.2 he he''M he''_ne.symm)
          (hZA ▸ Sym2.mem_mk_left A B) hC
      · rcases Finset.mem_insert.mp hZm with hZB | hZX
        · exact Set.disjoint_left.mp (hM.2 he he''M he''_ne.symm)
            (hZB ▸ Sym2.mem_mk_right A B) hC
        · rw [Finset.mem_singleton] at hZX
          exact hXnot (hZX ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e'', he''M, hC⟩)
    have hhits_T : ∀ Z ∈ T, hits Z := by
      intro Z hZ
      simp only [T, Finset.mem_insert, Finset.mem_union, T3, Finset.mem_filter,
        Trest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hZ
      rcases hZ with rfl | rfl | ⟨-, hhit⟩ | ⟨e'', he'', rfl⟩
      · exact hD_hits
      · exact hY_hits
      · exact hhit
      · exact (hMrest_wit e'' he'').choose_spec.2
    have hT_le := card_le_maxDegree_of_forall_hits v T hhits_T
    have hT_card : T.card = 2 + T3.card + Trest.card := by
      simp only [T]
      rw [Finset.card_insert_of_notMem hD_nmem, Finset.card_insert_of_notMem hY_nmem,
        Finset.card_union_of_disjoint hT3_disj_Trest]
      ring
    omega
  rcases Sym2.mem_iff.mp hEe with rfl | rfl
  · refine ⟨E, Sym2.mem_mk_left E B, B, Sym2.mem_mk_right E B, hAB, fun Z hZ ↦ ?_⟩
    rw [hX_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨hEX, fun hBX ↦ hnot_both ⟨hEX, hBX⟩⟩
  · refine ⟨E, Sym2.mem_mk_right A E, A, Sym2.mem_mk_left A E, hAB.symm, fun Z hZ ↦ ?_⟩
    rw [hX_eq, Finset.mem_singleton] at hZ
    subst hZ
    exact ⟨hEX, fun hAX ↦ hnot_both ⟨hAX, hEX⟩⟩

private noncomputable def starDataOfEq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = (totalCoalitionGraph G P).maxMatchingSize)
    (hlt : M.card < G.maxDegree)
    (hcard : P.parts.card = M.card * (G.maxDegree - M.card + 2))
    (hbranch : 2 ≤ G.maxDegree - M.card ∨ (G.maxDegree - M.card = 1 ∧ 2 ≤ M.card)) :
    {s : M → P.parts // ∀ e : M, s e ∈ e.1 ∧ ∃ t ∈ e.1, s e ≠ t ∧
      ∀ X ∈ edgeOutsideNeighbors G P M e.1,
        (totalCoalitionGraph G P).Adj (s e) X ∧ ¬ (totalCoalitionGraph G P).Adj t X} := by
  classical
  have hprops := outside_partition_props hP hM hMcard hlt hcard
  have hex : ∀ e : M, ∃ A ∈ e.1, ∃ B ∈ e.1, A ≠ B ∧
      ∀ X ∈ edgeOutsideNeighbors G P M e.1,
        (totalCoalitionGraph G P).Adj A X ∧ ¬ (totalCoalitionGraph G P).Adj B X := by
    intro e
    rcases hbranch with h2 | ⟨h1, hM2⟩
    · have hc2 : 2 ≤ (edgeOutsideNeighbors G P M e.1).card := by
        rw [hprops.2.2 e.1 e.2]; exact h2
      exact exists_unique_endpoint_adj_of_two_le_card hM hMcard e.2 hc2
    · have hcards : ∀ e' ∈ M, (edgeOutsideNeighbors G P M e').card = 1 := fun e' he' ↦ by
        rw [hprops.2.2 e' he', h1]
      exact exists_unique_endpoint_adj_of_one_eq hP hM h1 hM2 hprops.2.1 hcards e.2
  exact ⟨fun e ↦ (hex e).choose, fun e ↦ (hex e).choose_spec⟩

/-- **Canonical star-clique characterization**: for any total coalition partition `P` of a finite
graph `G` attaining $|P| = m(\Delta(G) - m + 2)$ with $m = \nu(TCG(G, P)) < \Delta(G)$
and either $\Delta(G) - m \ge 2$ or ($\Delta(G) - m = 1$ and $m \ge 2$), the total coalition graph
$TCG(G, P)$ is isomorphic to `starCliqueGraph m (G.maxDegree - m + 1)`. -/
theorem totalCoalitionGraph_iso_starClique_of_card_parts_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P)
    (hlt : (totalCoalitionGraph G P).maxMatchingSize < G.maxDegree)
    (hcard : P.parts.card = (totalCoalitionGraph G P).maxMatchingSize *
      (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 2))
    (hbranch : 2 ≤ G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize ∨
      (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize = 1 ∧
        2 ≤ (totalCoalitionGraph G P).maxMatchingSize)) :
    Nonempty (totalCoalitionGraph G P ≃g
      starCliqueGraph (totalCoalitionGraph G P).maxMatchingSize
        (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1)) := by
  classical
  have : Nonempty V := nonempty_of_lt_maxDegree hlt
  obtain ⟨M, hM, hMcard⟩ := (totalCoalitionGraph G P).exists_isMatchingSet_card_eq_maxMatchingSize
  have hlt' : M.card < G.maxDegree := hMcard.symm ▸ hlt
  have hcard' : P.parts.card = M.card * (G.maxDegree - M.card + 2) := hMcard.symm ▸ hcard
  have hbranch' : 2 ≤ G.maxDegree - M.card ∨ (G.maxDegree - M.card = 1 ∧ 2 ≤ M.card) :=
    hMcard.symm ▸ hbranch
  have hprops := outside_partition_props hP hM hMcard hlt' hcard'
  let sData := starDataOfEq hP hM hMcard hlt' hcard' hbranch'
  let s : M → P.parts := sData.1
  let t : M → P.parts := fun e ↦ (sData.2 e).2.choose
  have hs_mem : ∀ e : M, s e ∈ e.1 := fun e ↦ (sData.2 e).1
  have ht_mem : ∀ e : M, t e ∈ e.1 := fun e ↦ (sData.2 e).2.choose_spec.1
  have hst_ne : ∀ e : M, s e ≠ t e := fun e ↦ (sData.2 e).2.choose_spec.2.1
  have hst_adj_out : ∀ (e : M) {X : P.parts}, X ∈ edgeOutsideNeighbors G P M e.1 →
      (totalCoalitionGraph G P).Adj (s e) X ∧ ¬ (totalCoalitionGraph G P).Adj (t e) X :=
    fun e _ hX ↦ (sData.2 e).2.choose_spec.2.2 _ hX
  have hst_adj : ∀ e : M, (totalCoalitionGraph G P).Adj (s e) (t e) := by
    intro e
    have he_edge : e.1 ∈ (totalCoalitionGraph G P).edgeSet := hM.1 e.2
    obtain ⟨A, B, hAB⟩ : ∃ A B : P.parts, e.1 = s(A, B) := by
      induction e.1 using Sym2.ind with | _ A B => exact ⟨A, B, rfl⟩
    have hsm := hs_mem e
    have htm := ht_mem e
    rw [hAB] at hsm htm he_edge
    rcases Sym2.mem_iff.mp hsm with h1 | h1 <;> rcases Sym2.mem_iff.mp htm with h2 | h2
    · exact ((hst_ne e) (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact he_edge
    · rw [h1, h2]; exact he_edge.symm
    · exact ((hst_ne e) (h1.trans h2.symm)).elim
  have hdisj_e : ∀ {e₁ e₂ : M}, e₁ ≠ e₂ → Disjoint (e₁.1 : Set P.parts) (e₂.1 : Set P.parts) :=
    fun {e₁ e₂} hne ↦ hM.2 e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hs_inj : Function.Injective s := by
    intro e₁ e₂ h
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_e hne) (hs_mem e₁) (h ▸ hs_mem e₂)
  have ht_inj : Function.Injective t := by
    intro e₁ e₂ h
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_e hne) (ht_mem e₁) (h ▸ ht_mem e₂)
  have hst_disj : ∀ e₁ e₂ : M, s e₁ ≠ t e₂ := by
    intro e₁ e₂ h
    by_cases h12 : e₁ = e₂
    · subst h12; exact hst_ne e₁ h
    · exact Set.disjoint_left.mp (hdisj_e h12) (hs_mem e₁) (h ▸ ht_mem e₂)
  let Lset : M → Finset P.parts := fun e ↦ insert (t e) (edgeOutsideNeighbors G P M e.1)
  have hLset_card : ∀ e : M, (Lset e).card = G.maxDegree - M.card + 1 := by
    intro e
    have ht_nmem : t e ∉ edgeOutsideNeighbors G P M e.1 := fun ht ↦
      ((mem_edgeOutsideNeighbors G P M e.1 (t e)).mp ht).1
        ((mem_edgeMatchingVerts_iff).mpr ⟨e.1, e.2, ht_mem e⟩)
    rw [Finset.card_insert_of_notMem ht_nmem, hprops.2.2 e.1 e.2]
  have hs_adj_L : ∀ (e : M) {X : P.parts}, X ∈ Lset e →
      (totalCoalitionGraph G P).Adj (s e) X := by
    intro e X hX
    rcases Finset.mem_insert.mp hX with rfl | hOut
    · exact hst_adj e
    · exact (hst_adj_out e hOut).1
  have hs_nmem_L : ∀ e₁ e₂ : M, s e₁ ∉ Lset e₂ := by
    intro e₁ e₂ h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hst_disj e₁ e₂ h1
    · exact ((mem_edgeOutsideNeighbors G P M e₂.1 (s e₁)).mp h2).1
        ((mem_edgeMatchingVerts_iff).mpr ⟨e₁.1, e₁.2, hs_mem e₁⟩)
  have hLset_disj : ∀ {e₁ e₂ : M}, e₁ ≠ e₂ → Disjoint (Lset e₁) (Lset e₂) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro X hX₁ hX₂
    rcases Finset.mem_insert.mp hX₁ with rfl | hOut₁ <;>
      rcases Finset.mem_insert.mp hX₂ with h2 | hOut₂
    · exact hne (ht_inj h2)
    · exact ((mem_edgeOutsideNeighbors G P M e₂.1 (t e₁)).mp hOut₂).1
        ((mem_edgeMatchingVerts_iff).mpr ⟨e₁.1, e₁.2, ht_mem e₁⟩)
    · exact ((mem_edgeOutsideNeighbors G P M e₁.1 X).mp hOut₁).1
        ((mem_edgeMatchingVerts_iff).mpr ⟨e₂.1, e₂.2, h2 ▸ ht_mem e₂⟩)
    · exact Finset.disjoint_left.mp
        (hprops.2.1 e₁.1 e₁.2 e₂.1 e₂.2 (Subtype.coe_ne_coe.mpr hne)) hOut₁ hOut₂
  have hno_sL : ∀ (e₁ e₂ : M) {X : P.parts}, e₁ ≠ e₂ → X ∈ Lset e₂ →
      ¬ (totalCoalitionGraph G P).Adj (s e₁) X := by
    intro e₁ e₂ X hne hX hadj
    rcases Finset.mem_insert.mp hX with rfl | hOut
    · have hOut_pos : 0 < (edgeOutsideNeighbors G P M e₂.1).card := by
        rw [hprops.2.2 e₂.1 e₂.2]; omega
      obtain ⟨Y, hY⟩ := Finset.card_pos.mp hOut_pos
      have hs2Y : (totalCoalitionGraph G P).Adj (s e₂) Y := (hst_adj_out e₂ hY).1
      have hnotS : ¬ IsTotalDominatingSet G ((s e₁).1 : Set V) := hP.1 (s e₁).1 (s e₁).2
      rw [isTotalDominatingSet_iff, not_forall] at hnotS
      obtain ⟨v, hv⟩ := hnotS
      push Not at hv
      have hYnot : Y ∉ edgeMatchingVerts M :=
        ((mem_edgeOutsideNeighbors G P M e₂.1 Y).mp hY).1
      have h_or : (∃ w ∈ G.neighborFinset v, w ∈ (s e₂).1) ∨
          (∃ w ∈ G.neighborFinset v, w ∈ Y.1) := by
        obtain ⟨w, hw, hvw⟩ := hs2Y.2.2.2 v
        rcases hw with hs2 | hYw
        · left; exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hs2⟩
        · right; exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hYw⟩
      let pick2 : P.parts :=
        if ∃ w ∈ G.neighborFinset v, w ∈ (s e₂).1 then s e₂ else Y
      have hpick2_hit : ∃ w ∈ G.neighborFinset v, w ∈ pick2.1 := by
        dsimp only [pick2]
        split_ifs with h
        · exact h
        · exact h_or.resolve_left h
      have hpick2_mem : pick2 = s e₂ ∨ pick2 = Y := by
        dsimp only [pick2]; split_ifs <;> simp
      let Mrest := (M.erase e₁.1).erase e₂.1
      have hMrest_wit : ∀ e'' ∈ Mrest, ∃ Z ∈ e'', ∃ w ∈ G.neighborFinset v, w ∈ Z.1 :=
        fun e'' he'' ↦ exists_hit_of_edge_mem v hM
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he''))
      let clsRest : Mrest → P.parts := fun e'' ↦ (hMrest_wit e''.1 e''.2).choose
      have hclsRest_inj : Function.Injective clsRest := by
        intro a b hab
        apply Subtype.ext
        by_contra hne_ab
        have haM : a.1 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)
        have hbM : b.1 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)
        have hcl : (hMrest_wit a.1 a.2).choose = (hMrest_wit b.1 b.2).choose := hab
        exact Set.disjoint_left.mp (hM.2 haM hbM hne_ab)
          (hMrest_wit a.1 a.2).choose_spec.1 (hcl ▸ (hMrest_wit b.1 b.2).choose_spec.1)
      let Trest : Finset P.parts := Mrest.attach.image clsRest
      have hTrest_card : Trest.card = M.card - 2 := by
        rw [Finset.card_image_of_injective _ hclsRest_inj, Finset.card_attach,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hne.symm, e₂.2⟩),
          Finset.card_erase_of_mem e₁.2]
        omega
      let T : Finset P.parts := insert (t e₂) (insert pick2 (Lset e₁ ∪ Trest))
      have ht2_nmem : t e₂ ∉ insert pick2 (Lset e₁ ∪ Trest) := by
        simp only [Finset.mem_insert, Finset.mem_union, Trest, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        rintro (hpt | htL | ⟨e'', he'', hte''⟩)
        · rcases hpick2_mem with hps | hpY
          · exact hst_ne e₂ (hpt.trans hps).symm
          · exact hYnot ((hpt.trans hpY) ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e₂.1, e₂.2, ht_mem e₂⟩)
        · exact Finset.disjoint_left.mp (hLset_disj hne) htL (Finset.mem_insert_self _ _)
        · have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
          have he''ne : e'' ≠ e₂.1 := Finset.ne_of_mem_erase he''
          exact Set.disjoint_left.mp (hM.2 e₂.2 he''M he''ne.symm) (ht_mem e₂)
            (hte'' ▸ (hMrest_wit e'' he'').choose_spec.1)
      have hpick2_nmem : pick2 ∉ Lset e₁ ∪ Trest := by
        simp only [Finset.mem_union, Trest, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        rintro (hpL | ⟨e'', he'', hpe''⟩)
        · rcases hpick2_mem with hps | hpY
          · exact hs_nmem_L e₂ e₁ (hps ▸ hpL)
          · exact Finset.disjoint_left.mp (hLset_disj hne) (hpY ▸ hpL)
              (Finset.mem_insert_of_mem hY)
        · have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
          have he''ne : e'' ≠ e₂.1 := Finset.ne_of_mem_erase he''
          have hC := (hMrest_wit e'' he'').choose_spec.1
          rcases hpick2_mem with hps | hpY
          · exact Set.disjoint_left.mp (hM.2 e₂.2 he''M he''ne.symm) (hs_mem e₂)
              ((hps ▸ hpe'') ▸ hC)
          · exact hYnot ((hpY ▸ hpe'') ▸ (mem_edgeMatchingVerts_iff).mpr ⟨e'', he''M, hC⟩)
      have hL1_disj_Trest : Disjoint (Lset e₁) Trest := by
        rw [Finset.disjoint_left]
        intro Z hZL hZTr
        simp only [Trest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hZTr
        obtain ⟨e'', he'', rfl⟩ := hZTr
        have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
        have he''ne : e'' ≠ e₁.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he'')
        have hC := (hMrest_wit e'' he'').choose_spec.1
        rcases Finset.mem_insert.mp hZL with hZt | hZOut
        · have hZt' : (hMrest_wit e'' he'').choose = t e₁ := hZt
          exact Set.disjoint_left.mp (hM.2 e₁.2 he''M he''ne.symm)
            (hZt'.symm ▸ ht_mem e₁) hC
        · exact ((mem_edgeOutsideNeighbors G P M e₁.1 _).mp hZOut).1
            ((mem_edgeMatchingVerts_iff).mpr ⟨e'', he''M, hC⟩)
      have hhits_T : ∀ Z ∈ T, ∃ w ∈ G.neighborFinset v, w ∈ Z.1 := by
        intro Z hZ
        simp only [T, Finset.mem_insert, Finset.mem_union, Trest, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists] at hZ
        rcases hZ with rfl | rfl | hZL | ⟨e'', he'', rfl⟩
        · exact exists_hit_of_adj v hv hadj
        · exact hpick2_hit
        · exact exists_hit_of_adj v hv (hs_adj_L e₁ hZL)
        · exact (hMrest_wit e'' he'').choose_spec.2
      have hT_le := card_le_maxDegree_of_forall_hits v T hhits_T
      have hT_card : T.card = 2 + (Lset e₁).card + Trest.card := by
        simp only [T]
        rw [Finset.card_insert_of_notMem ht2_nmem, Finset.card_insert_of_notMem hpick2_nmem,
          Finset.card_union_of_disjoint hL1_disj_Trest]
        ring
      have hL1c := hLset_card e₁
      omega
    · have hX1 : X ∈ edgeOutsideNeighbors G P M e₁.1 :=
        (mem_edgeOutsideNeighbors G P M e₁.1 X).mpr
          ⟨((mem_edgeOutsideNeighbors G P M e₂.1 X).mp hOut).1, s e₁, hs_mem e₁, hadj⟩
      exact Finset.disjoint_left.mp
        (hprops.2.1 e₁.1 e₁.2 e₂.1 e₂.2 (Subtype.coe_ne_coe.mpr hne)) hX1 hOut
  have hs_adj_s : ∀ {e₁ e₂ : M}, e₁ ≠ e₂ →
      (totalCoalitionGraph G P).Adj (s e₁) (s e₂) := by
    intro e₁ e₂ hne
    by_contra hnadj
    have hdisj12 : Disjoint ((s e₁).1 : Set V) ((s e₂).1 : Set V) :=
      Finset.disjoint_coe.mpr (P.disjoint (s e₁).2 (s e₂).2
        (Subtype.coe_ne_coe.mpr (fun h ↦ hne (hs_inj h))))
    have hn1 : ¬ IsTotalDominatingSet G ((s e₁).1 : Set V) := hP.1 (s e₁).1 (s e₁).2
    have hn2 : ¬ IsTotalDominatingSet G ((s e₂).1 : Set V) := hP.1 (s e₂).1 (s e₂).2
    have hnot_dom : ¬ IsTotalDominatingSet G (((s e₁).1 : Set V) ∪ ((s e₂).1 : Set V)) :=
      fun hdom ↦ hnadj ⟨hdisj12, hn1, hn2, hdom⟩
    rw [isTotalDominatingSet_iff, not_forall] at hnot_dom
    obtain ⟨w, hw⟩ := hnot_dom
    push Not at hw
    have hw1 : ∀ u ∈ (s e₁).1, ¬ G.Adj w u := fun u hu ↦ hw u (Or.inl hu)
    have hw2 : ∀ u ∈ (s e₂).1, ¬ G.Adj w u := fun u hu ↦ hw u (Or.inr hu)
    let Mrest := (M.erase e₁.1).erase e₂.1
    have hMrest_wit : ∀ e'' ∈ Mrest, ∃ Z ∈ e'', ∃ u ∈ G.neighborFinset w, u ∈ Z.1 :=
      fun e'' he'' ↦ exists_hit_of_edge_mem w hM
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he''))
    let clsRest : Mrest → P.parts := fun e'' ↦ (hMrest_wit e''.1 e''.2).choose
    have hclsRest_inj : Function.Injective clsRest := by
      intro a b hab
      apply Subtype.ext
      by_contra hne_ab
      have haM : a.1 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)
      have hbM : b.1 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)
      have hcl : (hMrest_wit a.1 a.2).choose = (hMrest_wit b.1 b.2).choose := hab
      exact Set.disjoint_left.mp (hM.2 haM hbM hne_ab)
        (hMrest_wit a.1 a.2).choose_spec.1 (hcl ▸ (hMrest_wit b.1 b.2).choose_spec.1)
    let Trest : Finset P.parts := Mrest.attach.image clsRest
    have hTrest_card : Trest.card = M.card - 2 := by
      rw [Finset.card_image_of_injective _ hclsRest_inj, Finset.card_attach,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hne.symm, e₂.2⟩),
        Finset.card_erase_of_mem e₁.2]
      omega
    have hdisj_L_Tr : ∀ (e₀ : M), (e₀ = e₁ ∨ e₀ = e₂) → Disjoint (Lset e₀) Trest := by
      intro e₀ he₀
      rw [Finset.disjoint_left]
      intro Z hZL hZTr
      simp only [Trest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hZTr
      obtain ⟨e'', he'', rfl⟩ := hZTr
      have he''M : e'' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'')
      have he''1 : e'' ≠ e₁.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he'')
      have he''2 : e'' ≠ e₂.1 := Finset.ne_of_mem_erase he''
      have he''0 : e'' ≠ e₀.1 := by rcases he₀ with rfl | rfl <;> assumption
      have hC := (hMrest_wit e'' he'').choose_spec.1
      rcases Finset.mem_insert.mp hZL with hZt | hZOut
      · have hZt' : (hMrest_wit e'' he'').choose = t e₀ := hZt
        exact Set.disjoint_left.mp (hM.2 e₀.2 he''M he''0.symm) (hZt'.symm ▸ ht_mem e₀) hC
      · exact ((mem_edgeOutsideNeighbors G P M e₀.1 _).mp hZOut).1
          ((mem_edgeMatchingVerts_iff).mpr ⟨e'', he''M, hC⟩)
    let T : Finset P.parts := Lset e₁ ∪ Lset e₂ ∪ Trest
    have hT_card : T.card = (Lset e₁).card + (Lset e₂).card + Trest.card := by
      simp only [T]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj_L_Tr e₁ (Or.inl rfl), hdisj_L_Tr e₂ (Or.inr rfl)⟩),
        Finset.card_union_of_disjoint (hLset_disj hne)]
    have hhits_T : ∀ Z ∈ T, ∃ u ∈ G.neighborFinset w, u ∈ Z.1 := by
      intro Z hZ
      simp only [T, Finset.mem_union, Trest, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists] at hZ
      rcases hZ with (hZ1 | hZ2) | ⟨e'', he'', rfl⟩
      · exact exists_hit_of_adj w hw1 (hs_adj_L e₁ hZ1)
      · exact exists_hit_of_adj w hw2 (hs_adj_L e₂ hZ2)
      · exact (hMrest_wit e'' he'').choose_spec.2
    have hT_le := card_le_maxDegree_of_forall_hits w T hhits_T
    have hL1c := hLset_card e₁
    have hL2c := hLset_card e₂
    have hMpos : 2 ≤ M.card :=
      Finset.one_lt_card.mpr ⟨e₁.1, e₁.2, e₂.1, e₂.2, Subtype.coe_ne_coe.mpr hne⟩
    omega
  let inStar (e : M) (Z : P.parts) : Prop := Z = s e ∨ Z ∈ Lset e
  have hinStar_nmem_other : ∀ {e : M} {Z : P.parts}, inStar e Z →
      ∀ {b : Sym2 P.parts}, b ∈ M → b ≠ e.1 → Z ∉ b := by
    intro e Z hZ b hb hbe hZb
    rcases hZ with rfl | hZL
    · exact Set.disjoint_left.mp (hM.2 e.2 hb hbe.symm) (hs_mem e) hZb
    · rcases Finset.mem_insert.mp hZL with rfl | hOut
      · exact Set.disjoint_left.mp (hM.2 e.2 hb hbe.symm) (ht_mem e) hZb
      · exact ((mem_edgeOutsideNeighbors G P M e.1 Z).mp hOut).1
          ((mem_edgeMatchingVerts_iff).mpr ⟨b, hb, hZb⟩)
  have hinStar_disj : ∀ {e₁ e₂ : M}, e₁ ≠ e₂ → ∀ {Z₁ Z₂ : P.parts},
      inStar e₁ Z₁ → inStar e₂ Z₂ → Z₁ ≠ Z₂ := by
    intro e₁ e₂ hne Z₁ Z₂ hZ₁ hZ₂ hEq
    subst hEq
    rcases hZ₁ with rfl | hL₁ <;> rcases hZ₂ with h2 | hL₂
    · exact hne (hs_inj h2)
    · exact hs_nmem_L e₁ e₂ hL₂
    · exact hs_nmem_L e₂ e₁ (h2 ▸ hL₁)
    · exact Finset.disjoint_left.mp (hLset_disj hne) hL₁ hL₂
  have hnot_LL : ∀ (e₁ e₂ : M) {X₁ X₂ : P.parts}, X₁ ∈ Lset e₁ → X₂ ∈ Lset e₂ → X₁ ≠ X₂ →
      ¬ (totalCoalitionGraph G P).Adj X₁ X₂ := by
    intro e₁ e₂ X₁ X₂ hX₁ hX₂ hXne hadj
    by_cases h12 : e₁ = e₂
    · subst h12
      rcases hbranch' with h2 | ⟨h1, hM2⟩
      · have hc3 : 3 ≤ (Lset e₁).card := by rw [hLset_card e₁]; omega
        have hc_er : 0 < (((Lset e₁).erase X₁).erase X₂).card := by
          have hmem2 : X₂ ∈ (Lset e₁).erase X₁ := Finset.mem_erase.mpr ⟨hXne.symm, hX₂⟩
          rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hX₁]
          omega
        obtain ⟨Y, hY⟩ := Finset.card_pos.mp hc_er
        have hYX₂ : Y ≠ X₂ := Finset.ne_of_mem_erase hY
        have hY1 := Finset.mem_of_mem_erase hY
        have hYX₁ : Y ≠ X₁ := Finset.ne_of_mem_erase hY1
        have hYL : Y ∈ Lset e₁ := Finset.mem_of_mem_erase hY1
        have hsY : (totalCoalitionGraph G P).Adj (s e₁) Y := hs_adj_L e₁ hYL
        have hX₁s : X₁ ≠ s e₁ := fun h ↦ hs_nmem_L e₁ e₁ (h ▸ hX₁)
        have hX₂s : X₂ ≠ s e₁ := fun h ↦ hs_nmem_L e₁ e₁ (h ▸ hX₂)
        have hdisj12 := disjoint_sym2_of_ne hX₁s.symm hX₂s.symm hYX₁ hYX₂
        have hne12 := ne_of_disjoint_sym2 hdisj12
        refine not_adj_of_matching_replace hM hMcard (M_rem := {e₁.1})
          (M_add := {s(s e₁, Y), s(X₁, X₂)}) (Finset.singleton_subset_iff.mpr e₁.2)
          (by rw [Finset.card_singleton, Finset.card_pair hne12]; omega)
          (isMatchingSet_pair hsY hadj hdisj12) fun a ha b hb ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
        rw [Set.disjoint_left]
        intro Z hZa hZb
        have hZ : inStar e₁ Z := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hZa with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hYL
          · exact Or.inr hX₁
          · exact Or.inr hX₂
        exact hinStar_nmem_other hZ hb.1 hb.2 hZb
      · have hne_er : (M.erase e₁.1).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem e₁.2]; omega
        let e' : M := ⟨hne_er.choose, Finset.mem_of_mem_erase hne_er.choose_spec⟩
        have hee' : e' ≠ e₁ := fun h ↦
          Finset.ne_of_mem_erase hne_er.choose_spec (congrArg Subtype.val h)
        have hdeg_s' : (totalCoalitionGraph G P).degree (s e') = G.maxDegree := by
          let N' : Finset P.parts :=
            ((M.erase e'.1).attach.image fun a ↦ s ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ∪ Lset e'
          have hN'_sub : N' ⊆ (totalCoalitionGraph G P).neighborFinset (s e') := by
            intro Z hZ
            rw [mem_neighborFinset]
            rcases Finset.mem_union.mp hZ with hS | hL
            · obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.mp hS
              exact hs_adj_s (fun h ↦ Finset.ne_of_mem_erase ha (congrArg Subtype.val h).symm)
            · exact hs_adj_L e' hL
          have hN'_disj : Disjoint
              ((M.erase e'.1).attach.image fun a ↦ s ⟨a.1, Finset.mem_of_mem_erase a.2⟩)
              (Lset e') := by
            rw [Finset.disjoint_left]
            intro Z hS hL
            obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.mp hS
            exact hs_nmem_L ⟨a, Finset.mem_of_mem_erase ha⟩ e' hL
          have hN'_card : N'.card = G.maxDegree := by
            rw [Finset.card_union_of_disjoint hN'_disj, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_erase_of_mem e'.2, hLset_card e']
              omega
            · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
              exact Subtype.ext (congrArg (Subtype.val : M → Sym2 P.parts) (hs_inj hab))
          have hle_deg : G.maxDegree ≤ (totalCoalitionGraph G P).degree (s e') := by
            rw [← card_neighborFinset_eq_degree, ← hN'_card]
            exact Finset.card_le_card hN'_sub
          have hge_deg : (totalCoalitionGraph G P).degree (s e') ≤ G.maxDegree :=
            ((totalCoalitionGraph G P).degree_le_maxDegree (s e')).trans
              (totalCoalitionGraph_maxDegree_le hP)
          omega
        have hvc := isVertexCover_neighborSet_of_degree_eq_maxDegree hP hdeg_s'
        rcases hvc hadj with h1 | h2
        · exact hno_sL e' e₁ hee' hX₁ h1
        · exact hno_sL e' e₁ hee' hX₂ h2
    · have hc1 : 0 < ((Lset e₁).erase X₁).card := by
        rw [Finset.card_erase_of_mem hX₁, hLset_card e₁]; omega
      have hc2 : 0 < ((Lset e₂).erase X₂).card := by
        rw [Finset.card_erase_of_mem hX₂, hLset_card e₂]; omega
      obtain ⟨Y₁, hY₁⟩ := Finset.card_pos.mp hc1
      obtain ⟨Y₂, hY₂⟩ := Finset.card_pos.mp hc2
      have hY₁X₁ : Y₁ ≠ X₁ := Finset.ne_of_mem_erase hY₁
      have hY₂X₂ : Y₂ ≠ X₂ := Finset.ne_of_mem_erase hY₂
      have hY₁L : Y₁ ∈ Lset e₁ := Finset.mem_of_mem_erase hY₁
      have hY₂L : Y₂ ∈ Lset e₂ := Finset.mem_of_mem_erase hY₂
      have hsY₁ : (totalCoalitionGraph G P).Adj (s e₁) Y₁ := hs_adj_L e₁ hY₁L
      have hsY₂ : (totalCoalitionGraph G P).Adj (s e₂) Y₂ := hs_adj_L e₂ hY₂L
      have hdisj_ab : Disjoint (s(s e₁, Y₁) : Set P.parts) (s(s e₂, Y₂) : Set P.parts) :=
        disjoint_sym2_of_ne
          (hinStar_disj h12 (Or.inl rfl) (Or.inl rfl))
          (hinStar_disj h12 (Or.inl rfl) (Or.inr hY₂L))
          (hinStar_disj h12 (Or.inr hY₁L) (Or.inl rfl))
          (hinStar_disj h12 (Or.inr hY₁L) (Or.inr hY₂L))
      have hdisj_ac : Disjoint (s(s e₁, Y₁) : Set P.parts) (s(X₁, X₂) : Set P.parts) :=
        disjoint_sym2_of_ne
          (fun h ↦ hs_nmem_L e₁ e₁ (h ▸ hX₁))
          (hinStar_disj h12 (Or.inl rfl) (Or.inr hX₂))
          hY₁X₁
          (hinStar_disj h12 (Or.inr hY₁L) (Or.inr hX₂))
      have hdisj_bc : Disjoint (s(s e₂, Y₂) : Set P.parts) (s(X₁, X₂) : Set P.parts) :=
        disjoint_sym2_of_ne
          (hinStar_disj h12 (Or.inr hX₁) (Or.inl rfl)).symm
          (fun h ↦ hs_nmem_L e₂ e₂ (h ▸ hX₂))
          (hinStar_disj h12 (Or.inr hX₁) (Or.inr hY₂L)).symm
          hY₂X₂
      have hne_ab := ne_of_disjoint_sym2 hdisj_ab
      have hne_ac := ne_of_disjoint_sym2 hdisj_ac
      have hne_bc := ne_of_disjoint_sym2 hdisj_bc
      refine not_adj_of_matching_replace hM hMcard (M_rem := {e₁.1, e₂.1})
        (M_add := {s(s e₁, Y₁), s(s e₂, Y₂), s(X₁, X₂)})
        (Finset.insert_subset_iff.mpr ⟨e₁.2, Finset.singleton_subset_iff.mpr e₂.2⟩)
        (by
          have hna : s(s e₁, Y₁) ∉ ({s(s e₂, Y₂), s(X₁, X₂)} : Finset (Sym2 P.parts)) := by
            simp [hne_ab, hne_ac]
          rw [Finset.card_pair (Subtype.coe_ne_coe.mpr h12), Finset.card_insert_of_notMem hna,
            Finset.card_pair hne_bc]
          omega)
        (isMatchingSet_triple hsY₁ hsY₂ hadj hdisj_ab hdisj_ac hdisj_bc) fun a ha b hb ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      rw [Set.disjoint_left]
      intro Z hZa hZb
      have hZ : inStar e₁ Z ∨ inStar e₂ Z := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hZa with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hY₁L)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hY₂L)
        · exact Or.inl (Or.inr hX₁)
        · exact Or.inr (Or.inr hX₂)
      rcases hZ with hZ1 | hZ2
      · exact hinStar_nmem_other hZ1 hb.1 hb.2.1 hZb
      · exact hinStar_nmem_other hZ2 hb.1 hb.2.2 hZb
  let mEquiv : Fin (totalCoalitionGraph G P).maxMatchingSize ≃ M :=
    (Equiv.cast (congrArg Fin hMcard.symm)).trans M.equivFin.symm
  let lEquiv : ∀ i : Fin (totalCoalitionGraph G P).maxMatchingSize,
      Fin (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1) ≃ Lset (mEquiv i) :=
    fun i ↦ (Equiv.cast (congrArg Fin (by rw [hLset_card (mEquiv i), hMcard]))).trans
      (Lset (mEquiv i)).equivFin.symm
  let f : Fin (totalCoalitionGraph G P).maxMatchingSize ⊕
      (Fin (totalCoalitionGraph G P).maxMatchingSize ×
        Fin (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1)) → P.parts
    | .inl i => s (mEquiv i)
    | .inr (i, j) => (lEquiv i j).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rcases x with i₁ | ⟨i₁, j₁⟩ <;> rcases y with i₂ | ⟨i₂, j₂⟩
    · dsimp only [f] at hxy
      exact congrArg Sum.inl (mEquiv.injective (hs_inj hxy))
    · dsimp only [f] at hxy
      exact (hs_nmem_L (mEquiv i₁) (mEquiv i₂) (hxy ▸ (lEquiv i₂ j₂).2)).elim
    · dsimp only [f] at hxy
      exact (hs_nmem_L (mEquiv i₂) (mEquiv i₁) (hxy.symm ▸ (lEquiv i₁ j₁).2)).elim
    · dsimp only [f] at hxy
      have hi : i₁ = i₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hLset_disj (mEquiv.injective.ne hne))
          (lEquiv i₁ j₁).2 (hxy ▸ (lEquiv i₂ j₂).2)
      subst hi
      exact congrArg (Sum.inr ∘ Prod.mk i₁) ((lEquiv i₁).injective (Subtype.ext hxy))
  have hf_surj : Function.Surjective f := by
    have hcard_eq : Fintype.card
        (Fin (totalCoalitionGraph G P).maxMatchingSize ⊕
          (Fin (totalCoalitionGraph G P).maxMatchingSize ×
            Fin (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1))) =
        Fintype.card P.parts := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      rw [hcard]
      ring
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  let eEquiv : Fin (totalCoalitionGraph G P).maxMatchingSize ⊕
      (Fin (totalCoalitionGraph G P).maxMatchingSize ×
        Fin (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1)) ≃ P.parts :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨⟨eEquiv.symm, fun {X Y} ↦ ?_⟩⟩
  suffices h : ∀ x y, (totalCoalitionGraph G P).Adj (f x) (f y) ↔
      (starCliqueGraph (totalCoalitionGraph G P).maxMatchingSize
        (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1)).Adj x y by
    have hxy := (h (eEquiv.symm X) (eEquiv.symm Y)).symm
    change _ ↔ (totalCoalitionGraph G P).Adj
      (eEquiv (eEquiv.symm X)) (eEquiv (eEquiv.symm Y)) at hxy
    rwa [eEquiv.apply_symm_apply, eEquiv.apply_symm_apply] at hxy
  intro x y
  rcases x with i₁ | ⟨i₁, j₁⟩ <;> rcases y with i₂ | ⟨i₂, j₂⟩
  · simp only [f, starCliqueGraph_adj_inl_inl]
    refine ⟨fun hadj hi ↦ (totalCoalitionGraph G P).ne_of_adj hadj (by rw [hi]),
      fun hi ↦ hs_adj_s (mEquiv.injective.ne hi)⟩
  · simp only [f, starCliqueGraph_adj_inl_inr]
    refine ⟨fun hadj ↦ ?_, fun hi ↦ by subst hi; exact hs_adj_L (mEquiv i₁) (lEquiv i₁ j₂).2⟩
    by_contra hne
    exact hno_sL (mEquiv i₁) (mEquiv i₂) (mEquiv.injective.ne hne) (lEquiv i₂ j₂).2 hadj
  · simp only [f, starCliqueGraph_adj_inr_inl]
    refine ⟨fun hadj ↦ ?_, fun hi ↦ by subst hi; exact (hs_adj_L (mEquiv i₁) (lEquiv i₁ j₁).2).symm⟩
    by_contra hne
    exact hno_sL (mEquiv i₂) (mEquiv i₁) (mEquiv.injective.ne hne).symm (lEquiv i₁ j₁).2
      hadj.symm
  · simp only [f, starCliqueGraph_adj_inr_inr, iff_false]
    intro hadj
    exact hnot_LL (mEquiv i₁) (mEquiv i₂) (lEquiv i₁ j₁).2 (lEquiv i₂ j₂).2 hadj.ne hadj

end StarDecomposition

end Papers.arxiv_2301_09979

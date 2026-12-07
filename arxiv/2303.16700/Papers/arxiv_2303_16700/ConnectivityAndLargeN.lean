module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v2), https://arxiv.org/abs/2303.16700v2.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos
public import Papers.arxiv_2303_16700.GridInequality

/-!
# Vertex Connectivity, Connectedness, and Hamiltonicity for Large Point Sets

Vertex-connectivity lower bounds, connectedness characterization, boundary witness, and
Hamiltonicity of the edge disjointness graph $D(P)$ for general-position planar point sets with
$|P| \geq 9$, adapted from Section 2 (up to Subsection 2.1) of J. Leaños, Christophe Ndjatchi, and
L. M. Ríos-Castro, *Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v2`).

## Main declarations

- **Vertex-connectivity lower bound for $D(P)$**:
  - `isVertexConnected_segmentDisjointnessGraph`, `connectivityLowerBound_le_vertexConnectivity`.
- **Connectedness characterization and boundary witness**:
  - `connected_segmentDisjointnessGraph_of_five_le`, `connected_segmentDisjointnessGraph_iff`,
    `connected_segmentDisjointnessGraph_iff_of_three_le`.
  - `twoPointSet`, `twoPointSet_def`, `mem_twoPointSet_iff`, `card_twoPointSet`,
    `isInGeneralPosition_twoPointSet`, `connected_segmentDisjointnessGraph_twoPointSet`,
    `not_five_le_card_twoPointSet`.
- **Spanning-cycle Chvátal–Erdős bridge and Hamiltonicity for $|P| \geq 9$**:
  - `hasSpanningCycle_of_indepNum_le_vertexConnectivity`, `not_hasSpanningCycle_top_fin_two`.
  - `le_connectivityLowerBound_of_nine_le`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_nine_le`,
    `isHamiltonian_segmentDisjointnessGraph_of_nine_le`.

## Source correspondence

- Section 2 (`Hamiltonicity.tex`, lines 310–363):
  - `\label{p:ge5}`: `connected_segmentDisjointnessGraph_iff`,
    `connected_segmentDisjointnessGraph_iff_of_three_le`, `twoPointSet`.
  - `\label{t:upconec}`: `isVertexConnected_segmentDisjointnessGraph`,
    `connectivityLowerBound_le_vertexConnectivity`.
  - `\label{t:upbounindep}`: `hasSpanningCycle_of_indepNum_le_vertexConnectivity`,
    `not_hasSpanningCycle_top_fin_two`.
  - `\label{l:nine}`: `le_connectivityLowerBound_of_nine_le`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_nine_le`,
    `isHamiltonian_segmentDisjointnessGraph_of_nine_le`.

## Formalization Notes

- In `arXiv:2303.16700v2`, Section 2, Proposition 3 (`\label{p:ge5}`, line 315) states under the
  standing hypothesis $n = |P| \geq 2$ that $D(P)$ is connected if and only if $n \geq 5$ (cited on
  line 382 for $n \in \{2, 3, 4\}$). When $n = 2$, $D(P)$ has $\binom{2}{2} = 1$ vertex and is a
  connected singleton graph (`twoPointSet`, `connected_segmentDisjointnessGraph_twoPointSet`).
  Across all $n \geq 2$, $D(P)$ is connected if and only if $n = 2$ or $n \geq 5$
  (`connected_segmentDisjointnessGraph_iff`), and for $n \geq 3$, $D(P)$ is connected if and only
  if $n \geq 5$ (`connected_segmentDisjointnessGraph_iff_of_three_le`). Since a singleton graph
  has no spanning cycle, non-Hamiltonicity at $n = 2$ is unaffected.
- In `arXiv:2303.16700v2`, Section 2.1, Theorem 8 (`\label{t:upbounindep}`, line 353, citing
  Chvátal–Erdős 1972) omits the standard order hypothesis $|V(G)| \geq 3$ needed to exclude $K_2$
  (`not_hasSpanningCycle_top_fin_two`). In its application to $D(P)$ for $n \geq 9$, $|V(D(P))|
  = \binom{n}{2} \geq 36 \geq 3$ holds automatically.
-/

public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Vertex Connectivity of $D(P)$ -/

section ConnectivityBound

private lemma le_card_of_isIndepSet_part {P : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (SegmentOf P)]
    (hP : IsInGeneralPosition P) {C D S_fin : Finset (SegmentOf P)}
    (hu : C ∪ D = Finset.univ \ S_fin)
    (hno_edge : ∀ c ∈ C, ∀ d ∈ D, ¬ Disjoint c.1 d.1)
    (hInd : (segmentDisjointnessGraph P).IsIndepSet (C : Set (SegmentOf P)))
    {e : SegmentOf P} (he : e ∈ C) : connectivityLowerBound P.card ≤ S_fin.card := by
  have hsubS : (segmentDisjointnessGraph P).neighborSet e ⊆ (S_fin : Set (SegmentOf P)) := by
    intro w hw; rw [SimpleGraph.mem_neighborSet] at hw; by_contra hw_notS
    have hw_CD : w ∈ C ∪ D := hu.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS⟩
    rcases Finset.mem_union.mp hw_CD with hwC | hwD
    · exact hInd he hwC hw.ne hw
    · exact hno_edge e he w hwD ((segmentDisjointnessGraph_adj P _ _).mp hw)
  have hdeg := connectivityLowerBound_le_ncard_neighborSet hP e
  have hle := (Set.ncard_le_ncard hsubS (Set.toFinite _)).trans (Set.ncard_coe_finset S_fin).le
  omega

/-- For any planar point set `P` in general position with `3 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` is `(connectivityLowerBound P.card)`-vertex-connected. -/
theorem isVertexConnected_segmentDisjointnessGraph {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 3 ≤ P.card) :
    (segmentDisjointnessGraph P).IsVertexConnected (connectivityLowerBound P.card) := by
  classical
  have hcard_seg : connectivityLowerBound P.card + 1 ≤ Fintype.card (SegmentOf P) := by
    rw [card_segmentOf]
    exact connectivityLowerBound_add_one_le_choose_two hcard
  rcases lt_or_ge P.card 5 with hlt5 | hge5
  · have hk0 : connectivityLowerBound P.card = 0 := by
      rcases (show P.card = 3 ∨ P.card = 4 by omega) with h3 | h4
      · rw [connectivityLowerBound_def, h3]; decide
      · rw [connectivityLowerBound_def, h4]; decide
    rw [hk0, Nat.cast_zero, SimpleGraph.isVertexConnected_zero]
    exact Fintype.card_pos_iff.mp (by omega)
  · rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, fun S hS ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast hcard_seg
    · by_contra hnot_pre
      let S_fin : Finset (SegmentOf P) := S.toFinset
      have hS_card_lt : S_fin.card < connectivityLowerBound P.card := by
        have hcoe : (S_fin : Set (SegmentOf P)) = S := Set.coe_toFinset S
        rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hS
        exact hS
      simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
      obtain ⟨u₀, v₀, hnot_reach⟩ := hnot_pre
      let A : Finset (SegmentOf P) := (Finset.univ \ S_fin).filter
        (fun x ↦ ∃ hx : x ∈ Sᶜ, ((segmentDisjointnessGraph P).induce Sᶜ).Reachable u₀ ⟨x, hx⟩)
      let B : Finset (SegmentOf P) := (Finset.univ \ S_fin) \ A
      have hu₀_mem : u₀.1 ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.not.mpr u₀.2⟩, u₀.2, .rfl⟩
      have hv₀_mem : v₀.1 ∈ B := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.not.mpr v₀.2⟩,
         fun hvA ↦ let ⟨_, hr⟩ := (Finset.mem_filter.mp hvA).2; hnot_reach hr⟩
      have hAB_eq : A ∪ B = Finset.univ \ S_fin :=
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have huniv_sdiff : Finset.univ \ (A ∪ B) = S_fin := by
        ext x; simp only [hAB_eq, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      have hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a.1 b.1 := fun a ha b hb hdisj ↦ by
        obtain ⟨_, haS, hra⟩ := Finset.mem_filter.mp ha
        have hbS : b ∈ Sᶜ :=
          Set.mem_toFinset.not.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
        have hadj_ind : ((segmentDisjointnessGraph P).induce Sᶜ).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
          (segmentDisjointnessGraph_adj P a b).mpr hdisj
        exact (Finset.mem_sdiff.mp hb).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hbS, hra.trans hadj_ind.reachable⟩)
      by_cases hA_ind : (segmentDisjointnessGraph P).IsIndepSet (A : Set (SegmentOf P))
      · exact hS_card_lt.not_ge (le_card_of_isIndepSet_part hP hAB_eq hno_edge hA_ind hu₀_mem)
      · by_cases hB_ind : (segmentDisjointnessGraph P).IsIndepSet (B : Set (SegmentOf P))
        · exact hS_card_lt.not_ge (le_card_of_isIndepSet_part hP (Finset.union_comm B A ▸ hAB_eq)
            (fun b hb a ha d ↦ hno_edge a ha b hb d.symm) hB_ind hv₀_mem)
        · obtain ⟨X₁, X₂, hX₁, hX₂, hdX, huX, hcX₁, hcX₂, hsX₁, hsX₂⟩ :=
            exists_bipartition_of_not_isIndepSet hP hno_edge hB_ind
          obtain ⟨Y₁, Y₂, hY₁, hY₂, hdY, huY, hcY₁, hcY₂, hsY₁, hsY₂⟩ :=
            exists_bipartition_of_not_isIndepSet hP
              (fun b hb a ha d ↦ hno_edge a ha b hb d.symm) hA_ind
          have hge := card_compl_union_ge_of_isGridPart hP hge5
            (isGridPart_iff.mpr ⟨Finset.disjoint_sdiff, hno_edge, hX₁, hX₂, hY₁, hY₂, hdX, huX,
              hcX₁, hcX₂, hdY, huY, hcY₁, hcY₂, hsX₁, hsX₂, hsY₁, hsY₂⟩)
          rw [huniv_sdiff] at hge; omega

/-- For any planar point set `P` in general position with `3 ≤ P.card`, the vertex connectivity of
`segmentDisjointnessGraph P` is at least `connectivityLowerBound P.card`. -/
theorem connectivityLowerBound_le_vertexConnectivity {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 3 ≤ P.card) :
    (connectivityLowerBound P.card : ℕ∞) ≤ (segmentDisjointnessGraph P).vertexConnectivity := by
  have hconn := isVertexConnected_segmentDisjointnessGraph hP hcard
  have : Nonempty (SegmentOf P) := hconn.nonempty
  exact (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity
    (connectivityLowerBound P.card)).mp hconn

end ConnectivityBound

/-! ### 2. Connectedness Characterization of $D(P)$ and Two-Point Boundary Witness -/

section Connectedness

/-- For any planar point set `P` in general position with `5 ≤ P.card`,
`segmentDisjointnessGraph P` is connected. -/
theorem connected_segmentDisjointnessGraph_of_five_le {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 5 ≤ P.card) :
    (segmentDisjointnessGraph P).Connected := by
  have hconn := isVertexConnected_segmentDisjointnessGraph hP (by omega)
  have h1 : 1 ≤ connectivityLowerBound P.card := by
    rw [connectivityLowerBound_def]
    have hc : (2 : ℕ).choose 2 ≤ ((P.card - 1) / 2).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    rw [Nat.choose_self] at hc; omega
  exact (hconn.anti (by exact_mod_cast h1 : (1 : ℕ∞) ≤ connectivityLowerBound P.card)).connected
    one_ne_zero

private lemma connected_segmentDisjointnessGraph_of_card_eq_two
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card = 2) :
    (segmentDisjointnessGraph P).Connected := by
  have hc : Fintype.card (SegmentOf P) = 1 := by rw [card_segmentOf, hcard]; rfl
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hc
  have : Nonempty (SegmentOf P) := ⟨s₀⟩
  exact { preconnected := fun u v ↦ by rw [hs₀ u, hs₀ v] }

private lemma adj_mem_segsWithin_erase {P : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {a b : EuclideanSpace ℝ (Fin 2)} {s v : SegmentOf P} (hs_eq : s.1 = segment ℝ a b)
    (hadj : (segmentDisjointnessGraph P).Adj s v) :
    v ∈ segsWithin ((Finset.erase_subset b _).trans (Finset.erase_subset a P)) := by
  rw [segmentDisjointnessGraph_adj, hs_eq] at hadj
  obtain ⟨x, hx, y, hy, hxy, hv_eq⟩ := mem_pointSegments_iff.mp v.2
  rw [hv_eq] at hadj
  refine (mem_segsWithin_iff _).mpr ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx⟩⟩,
    y, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hy⟩⟩, hxy, hv_eq⟩
  · exact fun h ↦ Set.disjoint_left.mp hadj (right_mem_segment ℝ a b) (h ▸ left_mem_segment ℝ x y)
  · exact fun h ↦ Set.disjoint_left.mp hadj (left_mem_segment ℝ a b) (h ▸ left_mem_segment ℝ x y)
  · exact fun h ↦ Set.disjoint_left.mp hadj (right_mem_segment ℝ a b) (h ▸ right_mem_segment ℝ x y)
  · exact fun h ↦ Set.disjoint_left.mp hadj (left_mem_segment ℝ a b) (h ▸ right_mem_segment ℝ x y)

private lemma not_connected_segmentDisjointnessGraph_of_card_eq_three
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card = 3) :
    ¬ (segmentDisjointnessGraph P).Connected := by
  classical
  intro hconn
  have hc : Fintype.card (SegmentOf P) = 3 := by rw [card_segmentOf, hcard]; rfl
  have : Nontrivial (SegmentOf P) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, t, hst⟩ := exists_pair_ne (SegmentOf P)
  obtain ⟨p⟩ := hconn.preconnected s t
  cases p with
  | nil => exact hst rfl
  | @cons _ w _ hadj _ =>
    obtain ⟨a, ha, b, hb, hab, hs_eq⟩ := mem_pointSegments_iff.mp s.2
    have hmem := adj_mem_segsWithin_erase hs_eq hadj
    have hcard_R : ((P.erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hcard]
    have hc0 : (segsWithin ((Finset.erase_subset b _).trans (Finset.erase_subset a P))).card = 0 :=
      by rw [card_segsWithin, hcard_R]; rfl
    exact Finset.notMem_empty w (Finset.card_eq_zero.mp hc0 ▸ hmem)

private lemma not_connected_segmentDisjointnessGraph_of_card_eq_four
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card = 4) :
    ¬ (segmentDisjointnessGraph P).Connected := by
  classical
  intro hconn
  have hc : Fintype.card (SegmentOf P) = 6 := by rw [card_segmentOf, hcard]; rfl
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (SegmentOf P))
  obtain ⟨a, ha, b, hb, hab, hs₀_eq⟩ := mem_pointSegments_iff.mp s₀.2
  have hRP : (P.erase a).erase b ⊆ P := (Finset.erase_subset b _).trans (Finset.erase_subset a P)
  have hR_card : ((P.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hcard]
  obtain ⟨t₀, ht₀_eq⟩ := Finset.card_eq_one.mp
    (show (segsWithin hRP).card = 1 by rw [card_segsWithin, hR_card]; rfl)
  obtain ⟨c, hcR, d, hdR, hcd, ht₀_seg⟩ :=
    (mem_segsWithin_iff hRP).mp (ht₀_eq ▸ Finset.mem_singleton_self t₀)
  have hR'P : (P.erase c).erase d ⊆ P := (Finset.erase_subset d _).trans (Finset.erase_subset c P)
  have hR'_card : ((P.erase c).erase d).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, hRP hdR⟩),
      Finset.card_erase_of_mem (hRP hcR), hcard]
  obtain ⟨s₁, hs₁_eq⟩ := Finset.card_eq_one.mp
    (show (segsWithin hR'P).card = 1 by rw [card_segsWithin, hR'_card]; rfl)
  have hs₀_mem_R' : s₀ ∈ segsWithin hR'P := (mem_segsWithin_iff hR'P).mpr
    ⟨a, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hdR)).symm,
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hcR)).symm, ha⟩⟩,
     b, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hdR).symm,
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hcR).symm, hb⟩⟩, hab, hs₀_eq⟩
  have hs₁_s₀ : s₁ = s₀ := (Finset.mem_singleton.mp (hs₁_eq ▸ hs₀_mem_R')).symm
  have hwalk : ∀ {u v : SegmentOf P} (p : (segmentDisjointnessGraph P).Walk u v),
      u ∈ ({s₀, t₀} : Finset (SegmentOf P)) → v ∈ ({s₀, t₀} : Finset (SegmentOf P)) := by
    intro u v p; induction p with
    | nil => exact id
    | @cons u m v hadj _ ih =>
      intro hu; apply ih
      rcases Finset.mem_insert.mp hu with rfl | hut
      · exact Finset.mem_insert_of_mem (ht₀_eq ▸ adj_mem_segsWithin_erase hs₀_eq hadj)
      · rw [Finset.mem_singleton.mp hut] at hadj
        exact Finset.mem_insert.mpr
          (.inl (Finset.mem_singleton.mp (hs₁_s₀ ▸ hs₁_eq ▸ adj_mem_segsWithin_erase ht₀_seg hadj)))
  have hlt : ({s₀, t₀} : Finset (SegmentOf P)).card <
      (Finset.univ : Finset (SegmentOf P)).card := by
    rw [Finset.card_univ, hc]
    exact (Finset.card_insert_le s₀ {t₀}).trans_lt (by rw [Finset.card_singleton]; omega)
  obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p⟩ := hconn.preconnected s₀ w
  exact hw_not (hwalk p (Finset.mem_insert_self s₀ {t₀}))

/-- For a planar point set `P` in general position with `2 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` is connected if and only if `P.card = 2` or `5 ≤ P.card`. -/
theorem connected_segmentDisjointnessGraph_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    (segmentDisjointnessGraph P).Connected ↔ P.card = 2 ∨ 5 ≤ P.card := by
  refine ⟨fun hconn ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hnot
    rcases (show P.card = 3 ∨ P.card = 4 by omega) with h3 | h4
    · exact not_connected_segmentDisjointnessGraph_of_card_eq_three h3 hconn
    · exact not_connected_segmentDisjointnessGraph_of_card_eq_four h4 hconn
  · rcases h with h2 | h5
    · exact connected_segmentDisjointnessGraph_of_card_eq_two h2
    · exact connected_segmentDisjointnessGraph_of_five_le hP h5

/-- For a planar point set `P` in general position with `3 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` is connected if and only if `5 ≤ P.card`. -/
theorem connected_segmentDisjointnessGraph_iff_of_three_le {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : 3 ≤ P.card) :
    (segmentDisjointnessGraph P).Connected ↔ 5 ≤ P.card := by
  rw [connected_segmentDisjointnessGraph_iff hP (by omega)]
  omega

/-- Canonical `2`-element planar point set `{(0, 0), (1, 0)}` witnessing that
`segmentDisjointnessGraph P` is connected when `P.card = 2` (`1` segment vertex). -/
noncomputable def twoPointSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  {mkPlanePoint 0 0, mkPlanePoint 1 0}

/-- Definitional unfolding of `twoPointSet`. -/
theorem twoPointSet_def :
    twoPointSet =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
       {mkPlanePoint 0 0, mkPlanePoint 1 0}) := by
  rfl

@[simp, grind =]
theorem mem_twoPointSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoPointSet ↔ x = mkPlanePoint 0 0 ∨ x = mkPlanePoint 1 0 := by
  classical
  change x ∈ @insert (EuclideanSpace ℝ (Fin 2)) (Finset (EuclideanSpace ℝ (Fin 2)))
    (@Finset.instInsert _ (Classical.decEq _)) (mkPlanePoint 0 0) {mkPlanePoint 1 0} ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- `twoPointSet` has cardinality `2`. -/
@[simp]
theorem card_twoPointSet : twoPointSet.card = 2 := by
  classical
  have hne : mkPlanePoint 0 0 ≠ mkPlanePoint 1 0 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp only [mkPlanePoint_apply_zero] at h0; norm_num at h0
  exact Finset.card_eq_two.mpr
    ⟨mkPlanePoint 0 0, mkPlanePoint 1 0, hne, Finset.ext fun x ↦ by
      simp only [mem_twoPointSet_iff, Finset.mem_insert, Finset.mem_singleton]⟩

/-- `twoPointSet` is in general position (vacuously, as it contains fewer than `3` points). -/
theorem isInGeneralPosition_twoPointSet : IsInGeneralPosition twoPointSet := by
  rw [isInGeneralPosition_iff_not_collinear]; intro a b c ha hb hc hab hbc hac _
  rw [mem_twoPointSet_iff] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | exact False.elim (hab rfl) | exact False.elim (hbc rfl) | exact False.elim (hac rfl)

/-- The edge disjointness graph of `twoPointSet` is connected (`1` vertex). -/
theorem connected_segmentDisjointnessGraph_twoPointSet :
    (segmentDisjointnessGraph twoPointSet).Connected :=
  connected_segmentDisjointnessGraph_of_card_eq_two card_twoPointSet

/-- `twoPointSet` has fewer than `5` points, witnessing that `3 ≤ P.card` is needed in
`connected_segmentDisjointnessGraph_iff_of_three_le`. -/
theorem not_five_le_card_twoPointSet : ¬ 5 ≤ twoPointSet.card := by
  rw [card_twoPointSet]; decide

end Connectedness

/-! ### 3. Chvátal–Erdős Spanning-Cycle Bridge and Hamiltonicity for $|P| \geq 9$ -/

section LargePointSets

/-- **Chvátal–Erdős spanning-cycle theorem**: every finite simple graph `G` on `3 ≤ Fintype.card V`
vertices satisfying `(G.indepNum : ℕ∞) ≤ G.vertexConnectivity` admits a spanning cycle. -/
theorem hasSpanningCycle_of_indepNum_le_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hind : (G.indepNum : ℕ∞) ≤ G.vertexConnectivity) : HasSpanningCycle G := by
  classical
  exact (hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)).mpr
    (isHamiltonian_of_indepNum_le_vertexConnectivity hcard hind)

/-- Despite satisfying `(indepNum : ℕ∞) ≤ vertexConnectivity`, the complete graph `K_2` on `Fin 2`
admits no spanning cycle, showing that `3 ≤ Fintype.card V` cannot be omitted in
`hasSpanningCycle_of_indepNum_le_vertexConnectivity`. -/
theorem not_hasSpanningCycle_top_fin_two : ¬ HasSpanningCycle (⊤ : SimpleGraph (Fin 2)) :=
  not_hasSpanningCycle_of_card_lt_three (by decide)

/-- For every `9 ≤ n`, the connectivity lower bound satisfies `n ≤ connectivityLowerBound n`. -/
theorem le_connectivityLowerBound_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    n ≤ connectivityLowerBound n := by
  suffices h : (2 * n : ℤ) ≤ 2 * (connectivityLowerBound n : ℤ) by
    have hnat : 2 * n ≤ 2 * connectivityLowerBound n := by exact_mod_cast h
    omega
  rw [connectivityLowerBound_def, Nat.cast_add, mul_add, two_mul_choose_two_int,
    two_mul_choose_two_int]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 5 ≤ k := by omega
    have hd1 : (2 * k - 2) / 2 = k - 1 := by omega
    have hd2 : (2 * k - 1) / 2 = k - 1 := by omega
    rw [hd1, hd2, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; nlinarith
  · have hk : 4 ≤ k := by omega
    have hd1 : (2 * k + 1 - 2) / 2 = k - 1 := by omega
    have hd2 : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hd1, hd2, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; nlinarith

/-- For every planar point set `P` in general position with `9 ≤ P.card`, the edge disjointness
graph `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_nine_le
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : 9 ≤ P.card) : HasSpanningCycle (segmentDisjointnessGraph P) := by
  have hcard_verts : 3 ≤ Fintype.card (SegmentOf P) := by
    rw [card_segmentOf]
    have h9 : (9 : ℕ).choose 2 ≤ P.card.choose 2 := Nat.choose_le_choose 2 hcard
    have hc9 : (9 : ℕ).choose 2 = 36 := by decide
    omega
  have hind_le : (segmentDisjointnessGraph P).indepNum ≤ P.card := by
    rcases indepNum_segmentDisjointnessGraph_eq_sub_one_or_eq hP (by omega) with h | h <;> omega
  have hn_le : P.card ≤ connectivityLowerBound P.card := le_connectivityLowerBound_of_nine_le hcard
  have hconn_le :
      (connectivityLowerBound P.card : ℕ∞) ≤ (segmentDisjointnessGraph P).vertexConnectivity :=
    connectivityLowerBound_le_vertexConnectivity hP (by omega)
  exact hasSpanningCycle_of_indepNum_le_vertexConnectivity hcard_verts
    ((Nat.cast_le.mpr (hind_le.trans hn_le)).trans hconn_le)

/-- For every planar point set `P` in general position with `9 ≤ P.card`, the edge disjointness
graph `segmentDisjointnessGraph P` is Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_nine_le
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 9 ≤ P.card) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_nine_le hP hcard).isHamiltonian

end LargePointSets

end Papers.arxiv_2303_16700

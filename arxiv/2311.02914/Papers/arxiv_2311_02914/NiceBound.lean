module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs
public import Papers.arxiv_2311_02914.Multigraph
import Papers.arxiv_2311_02914.H0Complete

/-!
# Partition, Auxiliary Multigraph, and Square-Clique Bound for Nice Graphs

Vertex partition `(S*, T*, R*)`, auxiliary multigraph `H*` (`auxMultigraph`), degree and
edge-incidence bounds, and the sharp $\frac{5}{2} D$ square-clique bound for nice graphs.

## Main declarations

* `afterSet`, `afterSet_def`, `mem_afterSet`, `restSet`, `restSet_def`, `mem_restSet`,
  `disjoint_afterSet_self`, `disjoint_restSet_self`, `disjoint_restSet_afterSet`,
  `union_restSet_afterSet`: partition of `V` into `S`, `T*`, and `R*`.
* `neighborFinset_deleteEdgesOutside_inter_eq`, `neighborFinset_deleteEdgesOutside_of_mem`,
  `afterSet_deleteEdgesOutside`, `restSet_deleteEdgesOutside`,
  `card_neighborFinset_inter_le_two_of_mem_restSet`,
  `card_neighborFinset_inter_afterSet_le_two`,
  `card_neighborFinset_inter_afterSet_add_restSet`: Remark `\label{rem:ScapV}` and neighborhood
  splitting.
* `afterSet_nonempty`, `card_neighborFinset_inter_afterSet_eq_two`,
  `card_le_two_mul_add_card_neighborFinset_afterSet`, `deg_afterSet_lower_bound`: Claims
  `\label{claim:Tnotempty}` and `\label{claim:degvinT}`.
* `auxMultigraph`, `auxMultigraph_mult_def`, `auxMultigraph_mult_eq`, `auxMultigraph_deg`,
  `auxMultigraph_edgeCount`, `auxMultigraph_edge_inc`, `auxMultigraph_isSquareAuxMultigraph`:
  Construction `\label{construction-H*}` and Remark `\label{remark-basic}`.
* `two_mul_card_le_five_mul_of_isNice`, `two_mul_cliqueNum_le_five_mul_of_isNice_max`: Theorem
  `\label{thm:cynice}`.

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
`\label{thm:cynice}` (lines 320–322), `T*`/`R*` and `\label{rem:ScapV}` (lines 377–382),
`\label{claim:Tnotempty}` (lines 416–422), `\label{claim:degvinT}` (lines 427–457),
`\label{construction-H*}` and `\label{remark-basic}` (lines 462–484).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_02914

open scoped Finset
open SimpleGraph

/-! ### 1. Partition `(S*, T*, R*)` and Remark `rem:ScapV` -/

section Partition

variable {V : Type*} [Fintype V]

/-- The set `T*` of vertices appearing strictly after every vertex of `S` in `ord` that have at
least one neighbor in `S`. -/
def afterSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) : Finset V :=
  Finset.univ.filter fun v ↦ (∀ u ∈ S, ord.symm u < ord.symm v) ∧ ∃ u ∈ S, G.Adj v u

/-- Unfolding equation for `afterSet`. -/
theorem afterSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) :
    afterSet G S ord =
      Finset.univ.filter fun v ↦ (∀ u ∈ S, ord.symm u < ord.symm v) ∧ ∃ u ∈ S, G.Adj v u := by
  rfl

/-- Membership characterization for `afterSet`. -/
@[simp, grind =]
theorem mem_afterSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {v : V} :
    v ∈ afterSet G S ord ↔ (∀ u ∈ S, ord.symm u < ord.symm v) ∧ ∃ u ∈ S, G.Adj v u := by
  simp [afterSet]

/-- The remaining vertex set `R* = V \ (S ∪ T*)`. -/
def restSet [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) : Finset V :=
  Finset.univ \ (S ∪ afterSet G S ord)

/-- Unfolding equation for `restSet`. -/
theorem restSet_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {n : ℕ} (ord : Fin n ≃ V) : restSet G S ord = Finset.univ \ (S ∪ afterSet G S ord) := by rfl

/-- Membership characterization for `restSet`. -/
@[simp, grind =]
theorem mem_restSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {v : V} :
    v ∈ restSet G S ord ↔ v ∉ S ∧ v ∉ afterSet G S ord := by simp [restSet]

/-- `S` and `afterSet G S ord` are disjoint. -/
theorem disjoint_afterSet_self {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} : Disjoint S (afterSet G S ord) :=
  Finset.disjoint_left.mpr fun u huS huT ↦ lt_irrefl _ ((mem_afterSet.mp huT).1 u huS)

/-- `S` and `restSet G S ord` are disjoint. -/
theorem disjoint_restSet_self [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} : Disjoint S (restSet G S ord) :=
  Finset.disjoint_right.mpr fun _ hvR ↦ (mem_restSet.mp hvR).1

/-- `restSet G S ord` and `afterSet G S ord` are disjoint. -/
theorem disjoint_restSet_afterSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} : Disjoint (restSet G S ord) (afterSet G S ord) :=
  Finset.disjoint_left.mpr fun _ hvR ↦ (mem_restSet.mp hvR).2

/-- The three sets `S`, `afterSet G S ord`, and `restSet G S ord` partition `Finset.univ`. -/
theorem union_restSet_afterSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} :
    S ∪ afterSet G S ord ∪ restSet G S ord = Finset.univ := by
  rw [restSet_def, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- Deleting edges outside `S` preserves the `S`-neighbors of every vertex (Remark `rem:ScapV`). -/
theorem neighborFinset_deleteEdgesOutside_inter_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [DecidableRel (deleteEdgesOutside G (S : Set V)).Adj]
    (v : V) :
    (deleteEdgesOutside G (S : Set V)).neighborFinset v ∩ S = G.neighborFinset v ∩ S := by
  ext w; simp only [Finset.mem_inter, mem_neighborFinset, deleteEdgesOutside_adj, Finset.mem_coe]
  tauto

/-- Deleting edges outside `S` preserves the full neighborhood of every vertex in `S`
(Remark `rem:ScapV`). -/
theorem neighborFinset_deleteEdgesOutside_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) [DecidableRel (deleteEdgesOutside G (S : Set V)).Adj] {v : V} (hv : v ∈ S) :
    (deleteEdgesOutside G (S : Set V)).neighborFinset v = G.neighborFinset v := by
  ext w; simp [mem_neighborFinset, deleteEdgesOutside_adj, hv]

/-- Deleting edges outside `S` preserves `afterSet G S ord`. -/
theorem afterSet_deleteEdgesOutside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (deleteEdgesOutside G (S : Set V)).Adj] {n : ℕ} (ord : Fin n ≃ V) :
    afterSet (deleteEdgesOutside G (S : Set V)) S ord = afterSet G S ord := by
  ext v; simp only [mem_afterSet, deleteEdgesOutside_adj, Finset.mem_coe]
  exact and_congr_right fun _ ↦ exists_congr fun u ↦
    ⟨fun ⟨hu, hadj, _⟩ ↦ ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ ↦ ⟨hu, hadj, Or.inr hu⟩⟩

/-- Deleting edges outside `S` preserves `restSet G S ord`. -/
theorem restSet_deleteEdgesOutside [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) [DecidableRel (deleteEdgesOutside G (S : Set V)).Adj] {n : ℕ}
    (ord : Fin n ≃ V) :
    restSet (deleteEdgesOutside G (S : Set V)) S ord = restSet G S ord := by
  rw [restSet_def, restSet_def, afterSet_deleteEdgesOutside]

/-- Every vertex `v ∈ restSet G S ord` has at most `2` neighbors in `S` when `ord` is a later
`2`-degeneracy ordering in which `S` appears consecutively (Remark `rem:ScapV`). -/
theorem card_neighborFinset_inter_le_two_of_mem_restSet [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V}
    (hdeg : IsLaterDegeneracyOrdering G 2 ord) (hcon : IsConsecutiveInOrder (S : Set V) ord)
    {v : V} (hv : v ∈ restSet G S ord) : #(G.neighborFinset v ∩ S) ≤ 2 := by
  rcases (G.neighborFinset v ∩ S).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · simp [hemp]
  rcases mem_restSet.mp hv with ⟨hvS, hvT⟩
  have hne : ∃ u ∈ S, G.Adj v u := by
    rcases Finset.mem_inter.mp hw with ⟨hwN, hwS⟩
    exact ⟨w, hwS, (G.mem_neighborFinset v w).mp hwN⟩
  obtain ⟨u₀, hu₀S, hu₀⟩ : ∃ u₀ ∈ S, ¬ ord.symm u₀ < ord.symm v := by
    by_contra! hall; exact hvT (mem_afterSet.mpr ⟨hall, hne⟩)
  have hlt : ∀ u ∈ S, ord.symm v < ord.symm u := fun u huS ↦ by
    by_contra hle
    have hv_in : ord (ord.symm v) ∈ (S : Set V) :=
      isConsecutiveInOrder_iff.mp hcon (ord.symm u) (ord.symm v) (ord.symm u₀)
        (not_lt.mp hle) (not_lt.mp hu₀) (by simpa using huS) (by simpa using hu₀S)
    exact hvS (by simpa using hv_in)
  have hsub : (G.neighborFinset v ∩ S).image ord.symm ⊆ laterNeighborFinset G ord (ord.symm v) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
    rcases Finset.mem_inter.mp hu with ⟨huN, huS⟩
    exact mem_laterNeighborFinset.mpr ⟨hlt u huS, by simpa using (G.mem_neighborFinset v u).mp huN⟩
  exact (Finset.card_image_of_injective _ ord.symm.injective).symm.trans_le <|
    (Finset.card_le_card hsub).trans
      ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hdeg) (ord.symm v))

/-- Every vertex `v ∈ S` has at most `2` neighbors in `afterSet G S ord` under any later
`2`-degeneracy ordering `ord`. -/
theorem card_neighborFinset_inter_afterSet_le_two [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V}
    (hdeg : IsLaterDegeneracyOrdering G 2 ord) {v : V} (hv : v ∈ S) :
    #(G.neighborFinset v ∩ afterSet G S ord) ≤ 2 := by
  have hsub : (G.neighborFinset v ∩ afterSet G S ord).image ord.symm ⊆
      laterNeighborFinset G ord (ord.symm v) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨w, hw, rfl⟩
    rcases Finset.mem_inter.mp hw with ⟨hwN, hwT⟩
    exact mem_laterNeighborFinset.mpr
      ⟨(mem_afterSet.mp hwT).1 v hv, by simpa using (G.mem_neighborFinset v w).mp hwN⟩
  exact (Finset.card_image_of_injective _ ord.symm.injective).symm.trans_le <|
    (Finset.card_le_card hsub).trans
      ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hdeg) (ord.symm v))

/-- For an independent set `S`, the neighbors of each `v ∈ S` split disjointly between
`afterSet G S ord` and `restSet G S ord`. -/
theorem card_neighborFinset_inter_afterSet_add_restSet [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V}
    (hInd : G.IsIndepSet (S : Set V)) {v : V} (hv : v ∈ S) :
    #(G.neighborFinset v ∩ afterSet G S ord) + #(G.neighborFinset v ∩ restSet G S ord) =
      G.degree v := by
  have hdisj : Disjoint (G.neighborFinset v ∩ afterSet G S ord)
      (G.neighborFinset v ∩ restSet G S ord) :=
    disjoint_restSet_afterSet.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (G.neighborFinset v ∩ afterSet G S ord) ∪
      (G.neighborFinset v ∩ restSet G S ord) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_restSet]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ ?_⟩
    have hwS : w ∉ S := fun hwS ↦ by
      have hadj := (G.mem_neighborFinset v w).mp hw; exact hInd hv hwS hadj.ne hadj
    by_cases hwT : w ∈ afterSet G S ord
    · exact Or.inl ⟨hw, hwT⟩
    · exact Or.inr ⟨hw, hwS, hwT⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree]

end Partition

/-! ### 2. Claims `claim:Tnotempty` and `claim:degvinT` -/

section DegreeClaims

variable {V : Type*} [Fintype V]

private lemma erase_subset_biUnion_afterSet_restSet [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V}
    (hNice : IsNiceWithOrder G (S : Set V) ord) {v : V} (hv : v ∈ S) :
    S.erase v ⊆
      ((G.neighborFinset v ∩ afterSet G S ord).biUnion fun w ↦
        (G.neighborFinset w ∩ S).erase v) ∪
      ((G.neighborFinset v ∩ restSet G S ord).biUnion fun r ↦
        (G.neighborFinset r ∩ S).erase v) := by
  intro s hs
  rcases Finset.mem_erase.mp hs with ⟨hsv, hsS⟩
  rcases isNiceWithOrder_iff.mp hNice with ⟨hcl, hind, _, _⟩
  obtain ⟨w, hvw, hws⟩ := (isClique_graphPower_two_of_isIndepSet_iff hind).mp hcl hv hsS hsv.symm
  have hwN : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
  have hsNw : s ∈ (G.neighborFinset w ∩ S).erase v :=
    Finset.mem_erase.mpr ⟨hsv, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w s).mpr hws, hsS⟩⟩
  by_cases hwT : w ∈ afterSet G S ord
  · exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwN, hwT⟩, hsNw⟩)
  · have hwS : w ∉ S := fun hwS ↦ hind hv hwS hvw.ne hvw
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwN, mem_restSet.mpr ⟨hwS, hwT⟩⟩, hsNw⟩)

private lemma card_biUnion_restSet_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} (hdeg : IsLaterDegeneracyOrdering G 2 ord)
    (hcon : IsConsecutiveInOrder (S : Set V) ord) {v : V} (hv : v ∈ S) :
    #((G.neighborFinset v ∩ restSet G S ord).biUnion fun r ↦ (G.neighborFinset r ∩ S).erase v) ≤
      #(G.neighborFinset v ∩ restSet G S ord) := by
  refine Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun r hr ↦ ?_).trans_eq (by simp))
  rcases Finset.mem_inter.mp hr with ⟨hrN, hrR⟩
  have hv_mem : v ∈ G.neighborFinset r ∩ S := Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset r v).mpr ((G.mem_neighborFinset v r).mp hrN).symm, hv⟩
  have hle2 := card_neighborFinset_inter_le_two_of_mem_restSet hdeg hcon hrR
  rw [Finset.card_erase_of_mem hv_mem]; omega

private lemma card_erase_inter_add_one_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {D : ℕ} (hΔ : G.maxDegree ≤ D) {u w : V} (huS : u ∈ S) (huw : G.Adj u w) :
    #((G.neighborFinset w ∩ S).erase u) + 1 ≤ D := by
  have hu_mem : u ∈ G.neighborFinset w ∩ S :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, huS⟩
  rw [Finset.card_erase_add_one hu_mem]
  exact (Finset.card_le_card Finset.inter_subset_left).trans <|
    (card_neighborFinset_eq_degree G w).trans_le ((G.degree_le_maxDegree w).trans hΔ)

/-- Claim `claim:Tnotempty`: in a nice configuration with `Δ(G) ≤ D` and `D + 1 < #S`, the set
`afterSet G S ord` is nonempty. -/
theorem afterSet_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {D : ℕ} (hNice : IsNiceWithOrder G (S : Set V) ord)
    (hΔ : G.maxDegree ≤ D) (hS : D + 1 < #S) : (afterSet G S ord).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #S by omega)
  rcases isNiceWithOrder_iff.mp hNice with ⟨_, _, hdeg, hcon⟩
  have hcov := erase_subset_biUnion_afterSet_restSet hNice hv
  rw [hemp, Finset.inter_empty, Finset.biUnion_empty, Finset.empty_union] at hcov
  have hRle : #(G.neighborFinset v ∩ restSet G S ord) ≤ D :=
    (Finset.card_le_card Finset.inter_subset_left).trans <|
      (card_neighborFinset_eq_degree G v).trans_le ((G.degree_le_maxDegree v).trans hΔ)
  have herase : #(S.erase v) ≤ D :=
    (Finset.card_le_card hcov).trans ((card_biUnion_restSet_le hdeg hcon hv).trans hRle)
  have hcard : #S = #(S.erase v) + 1 := (Finset.card_erase_add_one hv).symm
  omega

/-- Claim `claim:degvinT` (1): in a nice configuration with `1 ≤ D`, `Δ(G) ≤ D`, and `2 * D ≤ #S`,
every vertex `v ∈ S` has exactly `2` neighbors in `afterSet G S ord`. -/
theorem card_neighborFinset_inter_afterSet_eq_two [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {D : ℕ}
    (hNice : IsNiceWithOrder G (S : Set V) ord) (hD : 1 ≤ D) (hΔ : G.maxDegree ≤ D)
    (hS : 2 * D ≤ #S) {v : V} (hv : v ∈ S) :
    #(G.neighborFinset v ∩ afterSet G S ord) = 2 := by
  rcases isNiceWithOrder_iff.mp hNice with ⟨hcl, hind, hdeg, hcon⟩
  have hle2 := card_neighborFinset_inter_afterSet_le_two hdeg hv
  have hsum := card_neighborFinset_inter_afterSet_add_restSet (ord := ord) hind hv
  have hdv : G.degree v ≤ D := (G.degree_le_maxDegree v).trans hΔ
  have hcard : #S = #(S.erase v) + 1 := (Finset.card_erase_add_one hv).symm
  by_cases hD1 : D = 1
  · exfalso
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < #(S.erase v) by omega)
    rcases Finset.mem_erase.mp hs with ⟨hsv, hsS⟩
    obtain ⟨w, hvw, hws⟩ := (isClique_graphPower_two_of_isIndepSet_iff hind).mp hcl hv hsS hsv.symm
    have hsub : ({v, s} : Finset V) ⊆ G.neighborFinset w := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with hxv | hx
      · rw [hxv]; exact (G.mem_neighborFinset w v).mpr hvw.symm
      · rw [Finset.mem_singleton.mp hx]; exact (G.mem_neighborFinset w s).mpr hws
    have hdw := (G.degree_le_maxDegree w).trans hΔ
    have h2 : 2 ≤ G.degree w := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hsv.symm]
      exact Finset.card_le_card hsub
    omega
  have hcov := erase_subset_biUnion_afterSet_restSet hNice hv
  have hR := card_biUnion_restSet_le hdeg hcon hv
  by_contra hne2
  rcases (by omega : #(G.neighborFinset v ∩ afterSet G S ord) = 0 ∨
      #(G.neighborFinset v ∩ afterSet G S ord) = 1) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.biUnion_empty, Finset.empty_union] at hcov
    have herase : #(S.erase v) ≤ #(G.neighborFinset v ∩ restSet G S ord) :=
      (Finset.card_le_card hcov).trans hR
    omega
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    rw [hw, Finset.singleton_biUnion] at hcov
    have hvw : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)).1
    have hw_card := card_erase_inter_add_one_le hΔ hv hvw
    have herase : #(S.erase v) ≤
        #((G.neighborFinset w ∩ S).erase v) + #(G.neighborFinset v ∩ restSet G S ord) :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hR _))
    omega

private lemma card_le_two_mul_add_of_two_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {D : ℕ}
    (hNice : IsNiceWithOrder G (S : Set V) ord) (hΔ : G.maxDegree ≤ D) (hD2 : 2 ≤ D)
    {v : V} (hv : v ∈ afterSet G S ord) : #S + 3 ≤ 2 * D + #(G.neighborFinset v ∩ S) := by
  rcases isNiceWithOrder_iff.mp hNice with ⟨_, hind, hdeg, hcon⟩
  obtain ⟨u, huS, hvu⟩ := (mem_afterSet.mp hv).2
  have hv_mem : v ∈ G.neighborFinset u ∩ afterSet G S ord :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hvu.symm, hv⟩
  have hle2 := card_neighborFinset_inter_afterSet_le_two hdeg huS
  have hge1 : 1 ≤ #(G.neighborFinset u ∩ afterSet G S ord) := Finset.card_pos.mpr ⟨v, hv_mem⟩
  have hsum := card_neighborFinset_inter_afterSet_add_restSet (ord := ord) hind huS
  have hdu : G.degree u ≤ D := (G.degree_le_maxDegree u).trans hΔ
  have hcard : #S = #(S.erase u) + 1 := (Finset.card_erase_add_one huS).symm
  have hv_erase : #((G.neighborFinset v ∩ S).erase u) + 1 = #(G.neighborFinset v ∩ S) :=
    Finset.card_erase_add_one
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, huS⟩)
  have hcov := erase_subset_biUnion_afterSet_restSet hNice huS
  have hR := card_biUnion_restSet_le hdeg hcon huS
  rcases (by omega : #(G.neighborFinset u ∩ afterSet G S ord) = 1 ∨
      #(G.neighborFinset u ∩ afterSet G S ord) = 2) with h1 | h2
  · have heq : G.neighborFinset u ∩ afterSet G S ord = {v} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv_mem)
        (by rw [Finset.card_singleton]; omega)).symm
    rw [heq, Finset.singleton_biUnion] at hcov
    have herase : #(S.erase u) ≤
        #((G.neighborFinset v ∩ S).erase u) + #(G.neighborFinset u ∩ restSet G S ord) :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hR _))
    omega
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv_mem, h2])
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp
      (Finset.mem_inter.mp (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).2).1
    have heq : G.neighborFinset u ∩ afterSet G S ord = {v, w} := by
      rw [← Finset.insert_erase hv_mem, hw]
    rw [heq, Finset.biUnion_insert, Finset.singleton_biUnion] at hcov
    have hw_card := card_erase_inter_add_one_le hΔ huS huw
    have herase : #(S.erase u) ≤
        (#((G.neighborFinset v ∩ S).erase u) + #((G.neighborFinset w ∩ S).erase u)) +
          #(G.neighborFinset u ∩ restSet G S ord) :=
      (Finset.card_le_card hcov).trans <|
        (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) hR)
    omega

/-- Claim `claim:degvinT` (2): in a nice configuration with `Δ(G) ≤ D` and `2 * D ≤ #S`, every
vertex `v ∈ afterSet G S ord` satisfies `#S + 3 ≤ 2 * D + #(G.neighborFinset v ∩ S)`. -/
theorem card_le_two_mul_add_card_neighborFinset_afterSet [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {D : ℕ}
    (hNice : IsNiceWithOrder G (S : Set V) ord) (hΔ : G.maxDegree ≤ D) (hS : 2 * D ≤ #S)
    {v : V} (hv : v ∈ afterSet G S ord) : #S + 3 ≤ 2 * D + #(G.neighborFinset v ∩ S) := by
  obtain ⟨u, huS, hvu⟩ := (mem_afterSet.mp hv).2
  have hD1 : 1 ≤ D := (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu⟩).trans_le <|
    (card_neighborFinset_eq_degree G v).trans_le ((G.degree_le_maxDegree v).trans hΔ)
  have hu2 := card_neighborFinset_inter_afterSet_eq_two hNice hD1 hΔ hS huS
  have hD2 : 2 ≤ D := (hu2 ▸ Finset.card_le_card Finset.inter_subset_left).trans <|
    (card_neighborFinset_eq_degree G u).trans_le ((G.degree_le_maxDegree u).trans hΔ)
  exact card_le_two_mul_add_of_two_le hNice hΔ hD2 hv

/-- Corollary of Claim `claim:degvinT` (2): when `5 * D < 2 * #S + 120`, every vertex
`v ∈ afterSet G S ord` has `D ≤ 2 * #(G.neighborFinset v ∩ S) + 114`. -/
theorem deg_afterSet_lower_bound [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {D : ℕ} (hNice : IsNiceWithOrder G (S : Set V) ord)
    (hΔ : G.maxDegree ≤ D) (hS : 5 * D < 2 * #S + 120) {v : V} (hv : v ∈ afterSet G S ord) :
    D ≤ 2 * #(G.neighborFinset v ∩ S) + 114 := by
  by_cases hD2 : 2 ≤ D
  · have := card_le_two_mul_add_of_two_le hNice hΔ hD2 hv; omega
  · omega

end DegreeClaims

/-! ### 3. Auxiliary Multigraph `H*` (Construction `construction-H*` and Remark `remark-basic`) -/

section AuxMultigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construction `construction-H*`: the loopless auxiliary multigraph `H*` on `afterSet G S ord`
in which the multiplicity between distinct `u, v ∈ T*` is the number of common neighbors of `u`
and `v` in `S`. -/
def auxMultigraph (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) : EdgeMultigraph {v // v ∈ afterSet G S ord} where
  mult u v := if u = v then 0 else #(S.filter fun s ↦ G.Adj s u.1 ∧ G.Adj s v.1)
  symm u v := by
    by_cases huv : u = v
    · subst huv; rfl
    · simp only [huv, Ne.symm huv, ↓reduceIte]; congr 1; ext s; simp [and_comm]
  loopless v := by simp

/-- Unfolding equation for the edge multiplicity of `auxMultigraph`. -/
theorem auxMultigraph_mult_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (u v : {v // v ∈ afterSet G S ord}) :
    (auxMultigraph G S ord).mult u v =
      if u = v then 0 else #(S.filter fun s ↦ G.Adj s u.1 ∧ G.Adj s v.1) := by rfl

/-- For distinct `u, v ∈ afterSet G S ord`, the multiplicity in `auxMultigraph G S ord` counts the
vertices in `S` adjacent to both `u` and `v`. -/
theorem auxMultigraph_mult_eq {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {u v : {v // v ∈ afterSet G S ord}} (huv : u ≠ v) :
    (auxMultigraph G S ord).mult u v = #(S.filter fun s ↦ G.Adj s u.1 ∧ G.Adj s v.1) := by
  rw [auxMultigraph_mult_def]; simp only [huv, ↓reduceIte]

/-- When every vertex of `S` has exactly `2` neighbors in `afterSet G S ord`, the degree of each
`u ∈ T*` in `auxMultigraph G S ord` equals `#(G.neighborFinset u ∩ S)`. -/
theorem auxMultigraph_deg {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} (hdeg2 : ∀ s ∈ S, #(G.neighborFinset s ∩ afterSet G S ord) = 2)
    (u : {v // v ∈ afterSet G S ord}) :
    (auxMultigraph G S ord).deg u = #(G.neighborFinset u.1 ∩ S) := by
  rw [EdgeMultigraph.deg_def]
  have hterm : ∀ v : {v // v ∈ afterSet G S ord},
      (auxMultigraph G S ord).mult u v =
        ∑ s ∈ G.neighborFinset u.1 ∩ S, if v ≠ u ∧ G.Adj s v.1 then 1 else 0 := fun v ↦ by
    rw [auxMultigraph_mult_def, Finset.sum_boole, Nat.cast_id]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]; congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨hsS, hsu, hsv⟩ ↦ ⟨⟨hsu.symm, hsS⟩, Ne.symm huv, hsv⟩,
        fun ⟨⟨hus, hsS⟩, _, hsv⟩ ↦ ⟨hsS, hus.symm, hsv⟩⟩
  calc ∑ v : {v // v ∈ afterSet G S ord}, (auxMultigraph G S ord).mult u v
      = ∑ v : {v // v ∈ afterSet G S ord},
          ∑ s ∈ G.neighborFinset u.1 ∩ S, if v ≠ u ∧ G.Adj s v.1 then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ hterm v
    _ = ∑ s ∈ G.neighborFinset u.1 ∩ S,
          ∑ v : {v // v ∈ afterSet G S ord}, if v ≠ u ∧ G.Adj s v.1 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ _s ∈ G.neighborFinset u.1 ∩ S, 1 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rcases Finset.mem_inter.mp hs with ⟨hsu, hsS⟩
        rw [Finset.sum_boole, Nat.cast_id]
        have hbij : #(Finset.univ.filter fun v : {v // v ∈ afterSet G S ord} ↦
            v ≠ u ∧ G.Adj s v.1) = #((G.neighborFinset s ∩ afterSet G S ord).erase u.1) := by
          refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hvu, hsv⟩
            exact Finset.mem_erase.mpr ⟨fun h ↦ hvu (Subtype.ext h),
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v.1).mpr hsv, v.2⟩⟩
          · intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwu, hwI⟩
            rcases Finset.mem_inter.mp hwI with ⟨hsw, hwT⟩
            exact ⟨⟨w, hwT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h ↦ hwu (congrArg Subtype.val h), (G.mem_neighborFinset s w).mp hsw⟩, rfl⟩
        have hu_mem : u.1 ∈ G.neighborFinset s ∩ afterSet G S ord := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset s u.1).mpr ((G.mem_neighborFinset u.1 s).mp hsu).symm, u.2⟩
        rw [hbij, Finset.card_erase_of_mem hu_mem, hdeg2 s hsS]
    _ = #(G.neighborFinset u.1 ∩ S) := by simp

/-- When every vertex of `S` has exactly `2` neighbors in `afterSet G S ord`, the total number of
edges in `auxMultigraph G S ord` equals `#S`. -/
theorem auxMultigraph_edgeCount {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} (hdeg2 : ∀ s ∈ S, #(G.neighborFinset s ∩ afterSet G S ord) = 2) :
    (auxMultigraph G S ord).edgeCount = #S := by
  have h2 := (auxMultigraph G S ord).sum_deg_eq_two_mul_edgeCount
  have hsum : ∑ u : {v // v ∈ afterSet G S ord}, (auxMultigraph G S ord).deg u = 2 * #S := by
    calc ∑ u : {v // v ∈ afterSet G S ord}, (auxMultigraph G S ord).deg u
        = ∑ u : {v // v ∈ afterSet G S ord}, #(G.neighborFinset u.1 ∩ S) :=
          Finset.sum_congr rfl fun u _ ↦ auxMultigraph_deg hdeg2 u
      _ = ∑ u ∈ afterSet G S ord, #(G.neighborFinset u ∩ S) :=
          Finset.sum_coe_sort (afterSet G S ord) fun u ↦ #(G.neighborFinset u ∩ S)
      _ = ∑ u ∈ afterSet G S ord, ∑ s ∈ S, if G.Adj u s then 1 else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext s; simp [mem_neighborFinset, and_comm]
      _ = ∑ s ∈ S, ∑ u ∈ afterSet G S ord, if G.Adj u s then 1 else 0 := Finset.sum_comm
      _ = ∑ s ∈ S, #(G.neighborFinset s ∩ afterSet G S ord) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext u; simp [mem_neighborFinset, adj_comm, and_comm]
      _ = ∑ _s ∈ S, 2 := Finset.sum_congr rfl fun s hs ↦ hdeg2 s hs
      _ = 2 * #S := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- Remark `remark-basic`: every positive-multiplicity edge `(u, v)` in `auxMultigraph G S ord`
misses at most `D - 2` edges of `H*`, i.e., `edgeCount + mult u v + 2 ≤ deg u + deg v + D`. -/
theorem auxMultigraph_edge_inc {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {D : ℕ} (hNice : IsNiceWithOrder G (S : Set V) ord)
    (hΔ : G.maxDegree ≤ D) (hdeg2 : ∀ s ∈ S, #(G.neighborFinset s ∩ afterSet G S ord) = 2)
    {u v : {v // v ∈ afterSet G S ord}} (huv : 0 < (auxMultigraph G S ord).mult u v) :
    (auxMultigraph G S ord).edgeCount + (auxMultigraph G S ord).mult u v + 2 ≤
      (auxMultigraph G S ord).deg u + (auxMultigraph G S ord).deg v + D := by
  have hne : u ≠ v := by rintro rfl; simp at huv
  rw [auxMultigraph_mult_eq hne] at huv ⊢
  rw [auxMultigraph_edgeCount hdeg2, auxMultigraph_deg hdeg2 u, auxMultigraph_deg hdeg2 v]
  obtain ⟨s, hs⟩ := Finset.card_pos.mp huv
  rcases Finset.mem_filter.mp hs with ⟨hsS, hsu, hsv⟩
  rcases isNiceWithOrder_iff.mp hNice with ⟨_, hind, hdeg, hcon⟩
  have hTs : G.neighborFinset s ∩ afterSet G S ord = {u.1, v.1} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s u.1).mpr hsu, u.2⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v.1).mpr hsv, v.2⟩
    · rw [Finset.card_pair fun h ↦ hne (Subtype.ext h), hdeg2 s hsS]
  have hsum := card_neighborFinset_inter_afterSet_add_restSet (ord := ord) hind hsS
  rw [hdeg2 s hsS] at hsum
  have hds : G.degree s ≤ D := (G.degree_le_maxDegree s).trans hΔ
  let A : Finset V := G.neighborFinset u.1 ∩ S
  let B : Finset V := G.neighborFinset v.1 ∩ S
  have hAB_sub : A ∪ B ⊆ S :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hAB_inter : A ∩ B = S.filter fun x ↦ G.Adj x u.1 ∧ G.Adj x v.1 := by
    ext x; simp only [A, B, Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨⟨hux, hxS⟩, ⟨hvx, _⟩⟩ ↦ ⟨hxS, hux.symm, hvx.symm⟩,
      fun ⟨hxS, hxu, hxv⟩ ↦ ⟨⟨hxu.symm, hxS⟩, ⟨hxv.symm, hxS⟩⟩⟩
  have hsdiff_sub : S \ (A ∪ B) ⊆
      (G.neighborFinset s ∩ restSet G S ord).biUnion fun r ↦ (G.neighborFinset r ∩ S).erase s := by
    intro s' hs'
    rcases Finset.mem_sdiff.mp hs' with ⟨hs'S, hs'not⟩
    have hs'ne : s' ≠ s := by
      rintro rfl
      exact hs'not (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 s').mpr hsu.symm, hsS⟩))
    have hcov :=
      erase_subset_biUnion_afterSet_restSet hNice hsS (Finset.mem_erase.mpr ⟨hs'ne, hs'S⟩)
    rcases Finset.mem_union.mp hcov with hT | hR
    · exfalso
      rcases Finset.mem_biUnion.mp hT with ⟨w, hwT, hs'w⟩
      rw [hTs] at hwT
      have hs'w' := (Finset.mem_erase.mp hs'w).2
      rcases Finset.mem_insert.mp hwT with rfl | hwv
      · exact hs'not (Finset.mem_union_left _ hs'w')
      · rw [Finset.mem_singleton.mp hwv] at hs'w'
        exact hs'not (Finset.mem_union_right _ hs'w')
    · exact hR
  have hsdiff_le : #(S \ (A ∪ B)) ≤ #(G.neighborFinset s ∩ restSet G S ord) :=
    (Finset.card_le_card hsdiff_sub).trans (card_biUnion_restSet_le hdeg hcon hsS)
  have hpart := Finset.card_sdiff_add_card_eq_card hAB_sub
  have hui := Finset.card_union_add_card_inter A B
  rw [hAB_inter] at hui
  change #S + #(S.filter fun x ↦ G.Adj x u.1 ∧ G.Adj x v.1) + 2 ≤ #A + #B + D
  omega

/-- The auxiliary multigraph `auxMultigraph G S ord` of any nice configuration with `Δ(G) ≤ D`
and `2 * D ≤ #S` satisfies `EdgeMultigraph.IsSquareAuxMultigraph D`. -/
theorem auxMultigraph_isSquareAuxMultigraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {D : ℕ}
    (hNice : IsNiceWithOrder G (S : Set V) ord) (hΔ : G.maxDegree ≤ D) (hS : 2 * D ≤ #S) :
    (auxMultigraph G S ord).IsSquareAuxMultigraph D := by
  have hdeg2_of_mem : ∀ u : {v // v ∈ afterSet G S ord},
      ∀ s ∈ S, #(G.neighborFinset s ∩ afterSet G S ord) = 2 := fun u ↦ by
    obtain ⟨s₀, _, hus₀⟩ := (mem_afterSet.mp u.2).2
    have hD1 : 1 ≤ D :=
      (Finset.card_pos.mpr ⟨s₀, (G.mem_neighborFinset u.1 s₀).mpr hus₀⟩).trans_le <|
        (card_neighborFinset_eq_degree G u.1).trans_le ((G.degree_le_maxDegree u.1).trans hΔ)
    exact fun s hs ↦ card_neighborFinset_inter_afterSet_eq_two hNice hD1 hΔ hS hs
  refine ⟨fun u ↦ ?_, fun u ↦ ?_,
    fun u v huv ↦ auxMultigraph_edge_inc hNice hΔ (hdeg2_of_mem u) huv, fun v ↦ ?_⟩
  · rw [auxMultigraph_deg (hdeg2_of_mem u) u]
    obtain ⟨s, hsS, hus⟩ := (mem_afterSet.mp u.2).2
    exact Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 s).mpr hus, hsS⟩⟩
  · rw [auxMultigraph_deg (hdeg2_of_mem u) u]
    exact (Finset.card_le_card Finset.inter_subset_left).trans <|
      (card_neighborFinset_eq_degree G u.1).trans_le ((G.degree_le_maxDegree u.1).trans hΔ)
  · rw [auxMultigraph_edgeCount (hdeg2_of_mem v), auxMultigraph_deg (hdeg2_of_mem v) v]
    exact card_le_two_mul_add_card_neighborFinset_afterSet hNice hΔ hS v.2

end AuxMultigraph

/-! ### 4. Theorem `thm:cynice`: Square-Clique Bound for Nice Graphs -/

section NiceCliqueBound

/-- Theorem `thm:cynice` (for any clique `S` in `G^2`): if `G` is nice with respect to `S` and
`Δ(G) ≤ D` with `1 ≤ D`, then `2 * #S ≤ 5 * D`. -/
theorem two_mul_card_le_five_mul_of_isNice {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D) (hΔ : G.maxDegree ≤ D) {S : Finset V}
    (hNice : IsNice G (S : Set V)) : 2 * #S ≤ 5 * D := by
  classical
  by_contra hlt
  have hS2 : 2 * D ≤ #S := by omega
  obtain ⟨ord, hord⟩ := isNice_iff_exists_isNiceWithOrder.mp hNice
  have hdeg2 : ∀ s ∈ S, #(G.neighborFinset s ∩ afterSet G S ord) = 2 := fun s hs ↦
    card_neighborFinset_inter_afterSet_eq_two hord hD hΔ hS2 hs
  have hbound := (auxMultigraph_isSquareAuxMultigraph hord hΔ hS2).two_mul_edgeCount_le_five_mul
  rw [auxMultigraph_edgeCount hdeg2] at hbound; omega

/-- Theorem `thm:cynice`: if `G` is nice with respect to a maximum clique `S` in `G^2` and
`Δ(G) ≤ D` with `1 ≤ D`, then `2 * (G.graphPower 2).cliqueNum ≤ 5 * D`. -/
theorem two_mul_cliqueNum_le_five_mul_of_isNice_max {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D) (hΔ : G.maxDegree ≤ D) {S : Finset V}
    (hNice : IsNice G (S : Set V)) (hMax : #S = (G.graphPower 2).cliqueNum) :
    2 * (G.graphPower 2).cliqueNum ≤ 5 * D :=
  hMax ▸ two_mul_card_le_five_mul_of_isNice hD hΔ hNice

end NiceCliqueBound

end Papers.arxiv_2311_02914

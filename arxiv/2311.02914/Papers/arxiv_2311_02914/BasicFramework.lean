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
public import Papers.arxiv_2311_02914.NiceBound
public import Papers.arxiv_2311_02914.H0Complete
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Basic Framework and Completeness of the Auxiliary Simple Graph

This file instantiates the nice-graph partition `(S*, T*, R*)` and auxiliary multigraph `H*` on
the Section 3.1 counterexample configuration `(G, S, ord, S*, ord*)` (`S* ⊆ S`, `#(S \ S*) ≤ 60`,
`5 * D < 2 * #S`), proves `#T* = 6` together with the key neighborhood lower bound on `S \ S*`,
and specializes the Section 3.2 completeness analysis to `H*`.

## Main declarations

* `two_mul_card_Sstar_bounds`: Remark `\label{sizeofS*}` (`5 * D - 120 < 2 * #S* ≤ 5 * D`).
* `tstar_nonempty`: Claim `\label{claim:Tnotempty}` (`T*.Nonempty`).
* `card_neighborFinset_inter_tstar_eq_two`, `card_G_neighborFinset_inter_tstar_eq_two`,
  `deg_tstar_lower_bound`: Claim `\label{claim:degvinT}` (1) and (2).
* `hstar_isSquareAuxMultigraph`, `hstar_edgeCount`, `hstar_deg`: auxiliary multigraph invariants
  for `H* = auxMultigraph (deleteEdgesOutside G S*) S* ordStar`.
* `hstar_connected_and_card_le_six`: Claim `\label{size>6}` (`H*.underlying.Connected ∧ #T* ≤ 6`).
* `two_le_card_neighborFinset_inter_tstar_of_mem_sdiff`: Subclaim `\label{claim-T}`
  (`2 ≤ #(G.neighborFinset v ∩ T*)` for every `v ∈ S \ S*`).
* `hstar_connected_and_card_eq_six`: Claim `\label{size 6}` (`H*.underlying.Connected ∧ #T* = 6`).
* `hstar_three_le_underlying_degree`, `hstar_compl_underlying_triangleFree`,
  `hstar_underlying_eq_top`: Claims `\label{lem:degreeV=6}`, and
  `\label{lem:H0complete}` instantiated on `H*`.

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
Remark `\label{sizeofS*}` (lines 370–372), Section 3.1 (`\label{subsection-one}`, lines 411–646)
including Claims `\label{claim:Tnotempty}`, Subclaim
`\label{claim-T}`, and Claim `\label{size 6}`, and the specialization of Section 3.2 Claims
`\label{lem:degreeV=6}`, and `\label{lem:H0complete}` (lines
650–1424) to `H*`.
-/

public section

namespace Papers.arxiv_2311_02914

open scoped Finset
open SimpleGraph

/-! ### Private Combinatorial Helpers -/

section Helpers

private lemma five_mul_lt_two_mul_card_add {V : Type*} [DecidableEq V] {D : ℕ}
    {S Sstar : Finset V} (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60)
    (hgt : 5 * D < 2 * #S) : 5 * D < 2 * #Sstar + 120 := by
  have hcard := Finset.card_sdiff_add_card_eq_card hSsub
  omega

private lemma isIndepSet_of_deleteEdgesOutside {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hInd : (deleteEdgesOutside G S).IsIndepSet S) : G.IsIndepSet S :=
  fun _ hu _ hv hne hadj ↦ hInd hu hv hne (deleteEdgesOutside_adj.mpr ⟨hadj, Or.inl hu⟩)

private lemma exists_earlier_mem_of_card_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {x y : V} {A : Finset V}
    (hxy : G.Adj x y) (hlt : ord.symm x < ord.symm y) (hyA : y ∉ A)
    (hAsub : A ⊆ G.neighborFinset x) (hAcard : #A = 2) :
    ∃ a ∈ A, ord.symm a < ord.symm x := by
  classical
  by_contra! hno
  let B : Finset V := insert y A
  have hBcard : #B = 3 := by rw [Finset.card_insert_of_notMem hyA, hAcard]
  have hBsub : B.image ord.symm ⊆ laterNeighborFinset G ord (ord.symm x) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨z, hzB, rfl⟩
    rcases Finset.mem_insert.mp hzB with rfl | hzA
    · exact mem_laterNeighborFinset.mpr ⟨hlt, by simpa using hxy⟩
    · have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (hAsub hzA)
      have hne : ord.symm x ≠ ord.symm z := fun h ↦ hxz.ne (ord.symm.injective h)
      exact mem_laterNeighborFinset.mpr ⟨lt_of_le_of_ne (hno z hzA) hne, by simpa using hxz⟩
  have hle := (Finset.card_image_of_injective B ord.symm.injective).symm.trans_le <|
    (Finset.card_le_card hBsub).trans
      ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm x))
  omega

private lemma card_biUnion_later_image_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (A : Finset V) :
    #(A.biUnion fun u ↦ (laterNeighborFinset G ord (ord.symm u)).image ord) ≤ 2 * #A := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ u ∈ A, #((laterNeighborFinset G ord (ord.symm u)).image ord)
      ≤ ∑ _u ∈ A, 2 := Finset.sum_le_sum fun u _ ↦
        Finset.card_image_le.trans
          ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm u))
    _ = 2 * #A := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private lemma card_neighborFinset_inter_le_of_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hΔ : G.maxDegree ≤ D)
    (v : V) (A : Finset V) : #(G.neighborFinset v ∩ A) ≤ D :=
  (Finset.card_le_card Finset.inter_subset_left).trans <|
    (card_neighborFinset_eq_degree G v).trans_le ((G.degree_le_maxDegree v).trans hΔ)

private lemma sum_card_neighborFinset_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, #(G.neighborFinset a ∩ B) = ∑ b ∈ B, #(G.neighborFinset b ∩ A) := by
  calc ∑ a ∈ A, #(G.neighborFinset a ∩ B)
      = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext b; simp [mem_neighborFinset, and_comm]
    _ = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, #(G.neighborFinset b ∩ A) := Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext a; simp [mem_neighborFinset, adj_comm, and_comm]

end Helpers

/-! ### 1. Cardinality, Degree, and Auxiliary Multigraph Bounds -/

section BasicBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remark `sizeofS*`: in the Section 3.1 configuration with `24 ≤ D`, `#S*` satisfies
`5 * D - 120 < 2 * #S*` and `2 * #S* ≤ 5 * D`. -/
theorem two_mul_card_Sstar_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hD : 24 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    5 * D - 120 < 2 * #Sstar ∧ 2 * #Sstar ≤ 5 * D := by
  classical
  have hlb := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  have hΔstar : (deleteEdgesOutside G (Sstar : Set V)).maxDegree ≤ D :=
    deleteEdgesOutside_maxDegree_le.trans hΔ
  have hub := two_mul_card_le_five_mul_of_isNice (by omega) hΔstar hNice.isNice
  exact ⟨by omega, hub⟩

/-- Claim `claim:Tnotempty`: in the Section 3.1 configuration with `41 ≤ D`, the set
`T* = afterSet (deleteEdgesOutside G S*) S* ordStar` is nonempty. -/
theorem tstar_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hD : 41 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).Nonempty := by
  have hlb := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  exact afterSet_nonempty hNice (deleteEdgesOutside_maxDegree_le.trans hΔ) (by omega)

/-- Claim `claim:degvinT` (1): in the Section 3.1 configuration with `118 ≤ D`, every vertex
`v ∈ S*` has exactly `2` neighbors in `T*` in `G* = deleteEdgesOutside G S*`. -/
theorem card_neighborFinset_inter_tstar_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n : ℕ} (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {v : V} (hv : v ∈ Sstar) :
    #((deleteEdgesOutside G (Sstar : Set V)).neighborFinset v ∩
      afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) = 2 := by
  have hlb := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  exact card_neighborFinset_inter_afterSet_eq_two hNice (by omega)
    (deleteEdgesOutside_maxDegree_le.trans hΔ) (by omega) hv

/-- Claim `claim:degvinT` (1) in `G`: every vertex `v ∈ S*` has exactly `2` neighbors in `T*`
inside `G`, by Remark `rem:ScapV`. -/
theorem card_G_neighborFinset_inter_tstar_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n : ℕ} (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {v : V} (hv : v ∈ Sstar) :
    #(G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) = 2 := by
  rw [← neighborFinset_deleteEdgesOutside_of_mem G Sstar hv]
  exact card_neighborFinset_inter_tstar_eq_two hD hΔ hSsub hsdiff hgt hNice hv

/-- Claim `claim:degvinT` (2): in the Section 3.1 configuration, every vertex `v ∈ T*` satisfies
`D ≤ 2 * #(G*.neighborFinset v ∩ S*) + 114`. -/
theorem deg_tstar_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {v : V} (hv : v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) :
    D ≤ 2 * #((deleteEdgesOutside G (Sstar : Set V)).neighborFinset v ∩ Sstar) + 114 :=
  deg_afterSet_lower_bound hNice (deleteEdgesOutside_maxDegree_le.trans hΔ)
    (five_mul_lt_two_mul_card_add hSsub hsdiff hgt) hv

/-- The auxiliary multigraph `H*` on `T*` satisfies `EdgeMultigraph.IsSquareAuxMultigraph D`. -/
theorem hstar_isSquareAuxMultigraph {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).IsSquareAuxMultigraph D :=
  auxMultigraph_isSquareAuxMultigraph hNice (deleteEdgesOutside_maxDegree_le.trans hΔ) (by
    have := five_mul_lt_two_mul_card_add hSsub hsdiff hgt; omega)

/-- The total edge count of `H*` equals `#S*`. -/
theorem hstar_edgeCount {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).edgeCount = #Sstar :=
  auxMultigraph_edgeCount fun _ hs ↦
    card_neighborFinset_inter_tstar_eq_two hD hΔ hSsub hsdiff hgt hNice hs

/-- The degree of each vertex `u ∈ T*` in `H*` equals `#(G*.neighborFinset u.1 ∩ S*)`. -/
theorem hstar_deg {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    (u : {v // v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar}) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).deg u =
      #((deleteEdgesOutside G (Sstar : Set V)).neighborFinset u.1 ∩ Sstar) :=
  auxMultigraph_deg (fun _ hs ↦
    card_neighborFinset_inter_tstar_eq_two hD hΔ hSsub hsdiff hgt hNice hs) u

end BasicBounds

/-! ### 2. Claims `size>6`, `claim-T`, and `size 6` -/

section SizeOfTStar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Claim `size>6`: in the Section 3.1 configuration with `14318 ≤ D`, the underlying simple graph
of `H*` is connected and `#T* ≤ 6`. -/
theorem hstar_connected_and_card_le_six {G : SimpleGraph V} [DecidableRel G.Adj] {D n : ℕ}
    (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).underlying.Connected ∧
      #(afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) ≤ 6 := by
  have hAux := hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice
  have hedge := hstar_edgeCount (by omega) hΔ hSsub hsdiff hgt hNice
  have hlb := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  obtain ⟨t₀, ht₀⟩ := tstar_nonempty (by omega) hΔ hSsub hsdiff hgt hNice
  have : Nonempty {v // v ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar} :=
    ⟨⟨t₀, ht₀⟩⟩
  refine ⟨hAux.underlying_connected (by omega), ?_⟩
  exact (Fintype.card_coe _).symm.trans_le
    (hAux.card_le_six (c := 60) (by omega) (by omega) (by omega))

/-- Subclaim `claim-T`: in the Section 3.1 configuration with `14318 ≤ D`, every vertex
`v ∈ S \ S*` has at least `2` neighbors in `T*` inside `G`. -/
theorem two_le_card_neighborFinset_inter_tstar_of_mem_sdiff {G : SimpleGraph V}
    [DecidableRel G.Adj] {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D)
    {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    {v : V} (hv : v ∈ S \ Sstar) :
    2 ≤ #(G.neighborFinset v ∩ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  let Rstar := restSet Gstar Sstar ordStar
  change 2 ≤ #(G.neighborFinset v ∩ Tstar)
  by_contra! hlt
  have hvt : #(G.neighborFinset v ∩ Tstar) ≤ 1 := by omega
  rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotSstar⟩
  rcases isNiceWithOrder_iff.mp hNice with ⟨_, hIndStar, hdegStar, hconStar⟩
  have hIndG : G.IsIndepSet (Sstar : Set V) := isIndepSet_of_deleteEdgesOutside hIndStar
  have hTle6 : #Tstar ≤ 6 :=
    (hstar_connected_and_card_le_six hD hΔ hSsub hsdiff hgt hNice).2
  let Y₁ : Finset V := (G.neighborFinset v \ Tstar).filter fun w ↦ #(G.neighborFinset w ∩ Sstar) = 1
  let Y₂ : Finset V := (G.neighborFinset v \ Tstar).filter fun w ↦ #(G.neighborFinset w ∩ Sstar) = 2
  let X₁ : Finset V := Y₂.filter fun w ↦ ord.symm w < ord.symm v
  let X₂ : Finset V := Y₂.filter fun w ↦ ord.symm v < ord.symm w
  have hY₂_sub : Y₂ ⊆ X₁ ∪ X₂ := fun w hw ↦ by
    have hvw : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
    have hne : ord.symm w ≠ ord.symm v := fun h ↦ hvw.ne.symm (ord.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hlt'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hgt'⟩)
  have hX₂_le : #X₂ ≤ 2 := by
    have hsub : X₂.image ord.symm ⊆ laterNeighborFinset G ord (ord.symm v) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hwY₂, hvw_lt⟩
      have hvw : G.Adj v w :=
        (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwY₂).1).1
      exact mem_laterNeighborFinset.mpr ⟨hvw_lt, by simpa using hvw⟩
    exact (Finset.card_image_of_injective X₂ ord.symm.injective).symm.trans_le <|
      (Finset.card_le_card hsub).trans
        ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm v))
  let L₁ : Finset V := Tstar.biUnion fun u ↦ (laterNeighborFinset G ord (ord.symm u)).image ord
  let L₂ : Finset V := L₁.biUnion fun w₁ ↦ (laterNeighborFinset G ord (ord.symm w₁)).image ord
  have hX₁_sub : X₁ ⊆ L₂ := fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hwY₂, hwv_lt⟩
    rcases Finset.mem_filter.mp hwY₂ with ⟨hwSdiff, hwCard⟩
    rcases Finset.mem_sdiff.mp hwSdiff with ⟨hwNv, hwNotT⟩
    have hwv : G.Adj w v := ((G.mem_neighborFinset v w).mp hwNv).symm
    obtain ⟨w₁, hw₁Mem, hw₁_lt⟩ := exists_earlier_mem_of_card_eq_two hord hwv hwv_lt
      (fun hm ↦ hvNotSstar (Finset.mem_inter.mp hm).2) Finset.inter_subset_left hwCard
    rcases Finset.mem_inter.mp hw₁Mem with ⟨hw₁Nw, hw₁Sstar⟩
    have hw₁w : G.Adj w₁ w := ((G.mem_neighborFinset w w₁).mp hw₁Nw).symm
    have hw₁Tcard : #(G.neighborFinset w₁ ∩ Tstar) = 2 :=
      card_G_neighborFinset_inter_tstar_eq_two (by omega) hΔ hSsub hsdiff hgt hNice hw₁Sstar
    obtain ⟨u₁, hu₁Mem, hu₁_lt⟩ := exists_earlier_mem_of_card_eq_two hord hw₁w hw₁_lt
      (fun hm ↦ hwNotT (Finset.mem_inter.mp hm).2) Finset.inter_subset_left hw₁Tcard
    rcases Finset.mem_inter.mp hu₁Mem with ⟨hu₁Nw₁, hu₁T⟩
    have hu₁w₁ : G.Adj u₁ w₁ := ((G.mem_neighborFinset w₁ u₁).mp hu₁Nw₁).symm
    have hw₁L₁ : w₁ ∈ L₁ := Finset.mem_biUnion.mpr ⟨u₁, hu₁T,
      Finset.mem_image.mpr ⟨ord.symm w₁,
        mem_laterNeighborFinset.mpr ⟨hu₁_lt, by simpa using hu₁w₁⟩, ord.apply_symm_apply w₁⟩⟩
    exact Finset.mem_biUnion.mpr ⟨w₁, hw₁L₁,
      Finset.mem_image.mpr ⟨ord.symm w,
        mem_laterNeighborFinset.mpr ⟨hw₁_lt, by simpa using hw₁w⟩, ord.apply_symm_apply w⟩⟩
  have hL₁_le : #L₁ ≤ 2 * #Tstar := card_biUnion_later_image_le hord Tstar
  have hL₂_le : #L₂ ≤ 2 * #L₁ := card_biUnion_later_image_le hord L₁
  have hX₁_le : #X₁ ≤ 4 * #Tstar := (Finset.card_le_card hX₁_sub).trans (by omega)
  have hY₂_le : #Y₂ ≤ 26 := by
    have := (Finset.card_le_card hY₂_sub).trans (Finset.card_union_le X₁ X₂)
    omega
  let A₀ : Finset V := G.neighborFinset v ∩ Sstar
  let A₁ : Finset V := Y₁.biUnion fun w ↦ G.neighborFinset w ∩ Sstar
  let A₂ : Finset V := Y₂.biUnion fun w ↦ G.neighborFinset w ∩ Sstar
  let A₃ : Finset V := (G.neighborFinset v ∩ Tstar).biUnion fun u ↦ G.neighborFinset u ∩ Sstar
  have hcover : Sstar ⊆ (A₀ ∪ A₁) ∪ (A₂ ∪ A₃) := fun s hs ↦ by
    have hvs : v ≠ s := fun h ↦ hvNotSstar (h ▸ hs)
    rcases (graphPower_two_adj_iff.mp (hS hvS (hSsub hs) hvs)).2 with hadj | ⟨w, hvw, hws⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hadj, hs⟩))
    · have hwNv : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
      have hsNw : s ∈ G.neighborFinset w ∩ Sstar :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w s).mpr hws, hs⟩
      by_cases hwT : w ∈ Tstar
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwNv, hwT⟩, hsNw⟩))
      · have hwNotSstar : w ∉ Sstar := fun hwS ↦ hIndG hwS hs hws.ne hws
        have hwR : w ∈ Rstar := mem_restSet.mpr ⟨hwNotSstar, hwT⟩
        have hw_le2 : #(G.neighborFinset w ∩ Sstar) ≤ 2 := by
          rw [← neighborFinset_deleteEdgesOutside_inter_eq G Sstar w]
          exact card_neighborFinset_inter_le_two_of_mem_restSet hdegStar hconStar hwR
        have hw_pos : 0 < #(G.neighborFinset w ∩ Sstar) := Finset.card_pos.mpr ⟨s, hsNw⟩
        rcases (by omega : #(G.neighborFinset w ∩ Sstar) = 1 ∨
            #(G.neighborFinset w ∩ Sstar) = 2) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwNv, hwT⟩, h1⟩, hsNw⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwNv, hwT⟩, h2⟩, hsNw⟩))
  have hA₁_le : #A₁ ≤ #Y₁ :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun w hw ↦ le_of_eq (Finset.mem_filter.mp hw).2).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])
  have hA₂_le : #A₂ ≤ 2 * #Y₂ :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun w hw ↦ le_of_eq (Finset.mem_filter.mp hw).2).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
  have hA₃_le : #A₃ ≤ D := by
    have hbi : #A₃ ≤ #(G.neighborFinset v ∩ Tstar) * D :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun u _ ↦ card_neighborFinset_inter_le_of_maxDegree_le hΔ u Sstar
          ).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have hmul := Nat.mul_le_mul_right D hvt; omega
  have hA₀Y_le : #A₀ + #Y₁ + #Y₂ ≤ D := by
    have hzero : ∀ w ∈ A₀, #(G.neighborFinset w ∩ Sstar) = 0 := fun w hw0 ↦
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rcases Finset.mem_inter.mp hz with ⟨hwz, hzS⟩
        have hadj := (G.mem_neighborFinset w z).mp hwz
        exact hIndG (Finset.mem_inter.mp hw0).2 hzS hadj.ne hadj)
    have hdisj01 : Disjoint A₀ Y₁ := Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
      have := hzero w hw0; have := (Finset.mem_filter.mp hw1).2; omega
    have hdisj02 : Disjoint A₀ Y₂ := Finset.disjoint_left.mpr fun w hw0 hw2 ↦ by
      have := hzero w hw0; have := (Finset.mem_filter.mp hw2).2; omega
    have hdisj12 : Disjoint Y₁ Y₂ := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have := (Finset.mem_filter.mp hw1).2; have := (Finset.mem_filter.mp hw2).2; omega
    have hsubN : (A₀ ∪ Y₁) ∪ Y₂ ⊆ G.neighborFinset v :=
      Finset.union_subset
        (Finset.union_subset Finset.inter_subset_left
          (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset))
        (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset)
    have hcard_u : #((A₀ ∪ Y₁) ∪ Y₂) = #A₀ + #Y₁ + #Y₂ := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01]
    rw [← hcard_u]
    exact (Finset.card_le_card hsubN).trans <|
      (card_neighborFinset_eq_degree G v).trans_le ((G.degree_le_maxDegree v).trans hΔ)
  have hSstar_le : #Sstar ≤ #A₀ + #A₁ + (#A₂ + #A₃) :=
    (Finset.card_le_card hcover).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
  have hlb := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  omega

/-- Claim `size 6`: in the Section 3.1 configuration with `14318 ≤ D`, the underlying simple graph
of `H*` is connected and `#T* = 6`. -/
theorem hstar_connected_and_card_eq_six {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).underlying.Connected ∧
      #(afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar) = 6 := by
  let Gstar := deleteEdgesOutside G (Sstar : Set V)
  let Tstar := afterSet Gstar Sstar ordStar
  rcases hstar_connected_and_card_le_six hD hΔ hSsub hsdiff hgt hNice with ⟨hConn, hTle6⟩
  change #Tstar ≤ 6 at hTle6
  have hAux := hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice
  have hedge := hstar_edgeCount (by omega) hΔ hSsub hsdiff hgt hNice
  have hlb := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  have hTge5 : 5 ≤ #Tstar :=
    (hAux.five_le_card (c := 60) (by omega) (by omega)).trans_eq (Fintype.card_coe _)
  refine ⟨hConn, ?_⟩
  change #Tstar = 6
  by_contra hne6
  have hT5 : #Tstar = 5 := by omega
  have hlow : 2 * #S ≤ ∑ w ∈ S, #(G.neighborFinset w ∩ Tstar) := by
    calc 2 * #S = ∑ _w ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ w ∈ S, #(G.neighborFinset w ∩ Tstar) := Finset.sum_le_sum fun w hw ↦ by
        by_cases hwStar : w ∈ Sstar
        · exact le_of_eq (card_G_neighborFinset_inter_tstar_eq_two (by omega) hΔ hSsub hsdiff
            hgt hNice hwStar).symm
        · exact two_le_card_neighborFinset_inter_tstar_of_mem_sdiff hD hΔ hord hS hSsub hsdiff
            hgt hNice (Finset.mem_sdiff.mpr ⟨hw, hwStar⟩)
  have hup : ∑ u ∈ Tstar, #(G.neighborFinset u ∩ S) ≤ 5 * D := by
    calc ∑ u ∈ Tstar, #(G.neighborFinset u ∩ S)
        ≤ ∑ _u ∈ Tstar, D :=
          Finset.sum_le_sum fun u _ ↦ card_neighborFinset_inter_le_of_maxDegree_le hΔ u S
      _ = #Tstar * D := by rw [Finset.sum_const, smul_eq_mul]
      _ = 5 * D := by rw [hT5]
  rw [sum_card_neighborFinset_inter_comm G S Tstar] at hlow
  omega

end SizeOfTStar

/-! ### 3. Section 3.2 Instantiated on `H*` -/

section HStarComplete

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma five_mul_lt_two_mul_hstar_edgeCount_add {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n : ℕ} (hD : 118 ≤ D) (hΔ : G.maxDegree ≤ D) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin n ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    5 * D < 2 * (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).edgeCount +
      2 * 60 := by
  have := hstar_edgeCount hD hΔ hSsub hsdiff hgt hNice
  have := five_mul_lt_two_mul_card_add hSsub hsdiff hgt
  omega

/-- Claim `lem:degreeV=6` instantiated on `H*`: every vertex of `H*` has degree at least `3` in
the underlying simple graph `H*.underlying`. -/
theorem hstar_three_le_underlying_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin m ≃ V}
    [DecidableRel
      (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).underlying.Adj]
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar)
    (v : {u // u ∈ afterSet (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar}) :
    3 ≤ (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).underlying.degree v :=
  (hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice).three_le_underlying_degree
    (c := 60)
    ((Fintype.card_coe _).trans
      (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2)
    (five_mul_lt_two_mul_hstar_edgeCount_add (by omega) hΔ hSsub hsdiff hgt hNice)
    (by omega) v

/-- Claim `lem:H0trianglegfree` instantiated on `H*`: the complement of `H*.underlying` is
triangle-free. -/
theorem hstar_compl_underlying_triangleFree {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).underlyingᶜ.CliqueFree
      3 :=
  (hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice).compl_underlying_triangleFree
    (c := 60)
    ((Fintype.card_coe _).trans
      (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2)
    (five_mul_lt_two_mul_hstar_edgeCount_add (by omega) hΔ hSsub hsdiff hgt hNice)
    (by omega)

/-- Claim `lem:H0complete` instantiated on `H*`: the underlying simple graph `H*.underlying` is
complete (`⊤`). -/
theorem hstar_underlying_eq_top {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n m : ℕ} (hD : 14318 ≤ D) (hΔ : G.maxDegree ≤ D) {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) {S Sstar : Finset V}
    [DecidableRel (deleteEdgesOutside G (Sstar : Set V)).Adj]
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSsub : Sstar ⊆ S) (hsdiff : #(S \ Sstar) ≤ 60) (hgt : 5 * D < 2 * #S)
    {ordStar : Fin m ≃ V}
    (hNice : IsNiceWithOrder (deleteEdgesOutside G (Sstar : Set V)) (Sstar : Set V) ordStar) :
    (auxMultigraph (deleteEdgesOutside G (Sstar : Set V)) Sstar ordStar).underlying = ⊤ :=
  (hstar_isSquareAuxMultigraph (by omega) hΔ hSsub hsdiff hgt hNice).underlying_eq_top (c := 60)
    ((Fintype.card_coe _).trans
      (hstar_connected_and_card_eq_six hD hΔ hord hS hSsub hsdiff hgt hNice).2)
    (five_mul_lt_two_mul_hstar_edgeCount_add (by omega) hΔ hSsub hsdiff hgt hNice)
    (by omega)

end HStarComplete

end Papers.arxiv_2311_02914

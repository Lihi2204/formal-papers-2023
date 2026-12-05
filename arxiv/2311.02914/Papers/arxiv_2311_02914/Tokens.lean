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

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Token Model, Cranston–Yu Subgraph Construction, and Discharging Bound

Formalization of the Appendix token-passing model, the parameterized Construction `\label{con:CY}`
(indexed by an integer-scaled threshold `t : ℕ` representing `4 θ`), structural niceness claims,
and the integer-scaled discharging bound `#(badSet G S ord t) * t ≤ 24 * #S` for squares of
$2$-degenerate graphs.

## Main declarations

- `primaryTokens`, `secondaryTokens`, `totalTokens`, `primaryTokens_le_degree`,
  `primaryTokens_le_totalTokens`, `primaryTokens_le_totalTokens_of_lt_adj`,
  `sum_totalTokens_le_six_mul`, `card_le_token_bound_sharp`, `card_le_token_bound`
- `basicSet`, `nonbasicSet`, `bigSet`, `laterOfNonbasic`, `badSet`, `cySubset`, `cyGraph`,
  `cyBlock`, `cyOrder`, `cyOrder_symm_lt_iff`, `cyOrder_lt_of_block`,
  `cyOrder_lt_of_start_middle`, `cyOrder_lt_of_middle_end`, `cyOrder_lt_of_start_end`,
  `cyOrder_mono_on_start`, `cyOrder_mono_on_middle`, `cyOrder_mono_on_end`,
  `cyOrder_lt_of_mem_cySubset_mem_bigSet`, `sdiff_cySubset_subset_badSet`,
  `laterOfNonbasic_subset_badSet`
- `hSlack_of_two_mul_t_add`, `hSlack_of_paper_bound`, `basic_later_neighbors_mem_bigSet`,
  `cySubset_isConsecutive`, `isIndepSet_cySubset`, `cySubset_isIndepSet`,
  `compl_cySubset_isIndepSet`, `cyOrder_isLaterDegeneracyOrdering`,
  `cySubset_isClique_graphPower_two`, `cyGraph_isNiceWithOrder`, `cyGraph_isNice`,
  `card_badSet_mul_le`, `mem_laterOfNonbasic_of_not_mem_bigSet`

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`, Appendix
lines 2004–2204: `\eqref{equa:tokens}`, `\eqref{tokens-upper}`, unnamed
consecutiveness/independence claim, and the discharging argument of `\label{claim:discharge}`.

## Formalization Notes

None (the parameterized threshold `t` accommodates both `t = D - 16` and tightened thresholds;
the numerical arithmetic discrepancy in `\label{claim:discharge}` is tracked separately where
threshold constants are instantiated).
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Token Model -/

section TokenModel
variable {V : Type*} [DecidableEq V]

/-- The number of primary tokens received by `v` from earlier neighbors in `S` under `ord`. -/
def primaryTokens (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (v : V) : ℕ :=
  #((Finset.univ : Finset (Fin n)).filter fun j ↦ j < ord.symm v ∧ ord j ∈ S ∧ G.Adj (ord j) v)
theorem primaryTokens_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (v : V) :
    primaryTokens G S ord v = #((Finset.univ : Finset (Fin n)).filter
      fun j ↦ j < ord.symm v ∧ ord j ∈ S ∧ G.Adj (ord j) v) := by rfl

/-- The number of secondary tokens received by `v`: the sum of `primaryTokens` over all earlier
neighbors of `v` in `G` under `ord`. -/
def secondaryTokens (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (v : V) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j < ord.symm v ∧ G.Adj (ord j) v),
    primaryTokens G S ord (ord j)
theorem secondaryTokens_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (v : V) :
    secondaryTokens G S ord v =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j < ord.symm v ∧ G.Adj (ord j) v),
        primaryTokens G S ord (ord j) := by rfl

/-- The total number of tokens (`primaryTokens + secondaryTokens`) held by `v` before deletion. -/
def totalTokens (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (v : V) : ℕ :=
  primaryTokens G S ord v + secondaryTokens G S ord v
theorem totalTokens_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (v : V) :
    totalTokens G S ord v = primaryTokens G S ord v + secondaryTokens G S ord v := by rfl

/-- Each vertex receives at most `G.degree v` primary tokens. -/
theorem primaryTokens_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} (v : V) :
    primaryTokens G S ord v ≤ G.degree v := by
  rw [primaryTokens_def, ← card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ ord.injective]
  refine Finset.card_le_card fun w hw ↦ ?_
  rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
  exact (G.mem_neighborFinset v (ord j)).mpr (Finset.mem_filter.mp hj).2.2.2.symm

/-- The primary token count at `v` does not exceed the total token count at `v`. -/
theorem primaryTokens_le_totalTokens {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} (v : V) :
    primaryTokens G S ord v ≤ totalTokens G S ord v :=
  Nat.le_add_right _ _

/-- If `u` precedes its neighbor `v` in `ord`, then `primaryTokens u ≤ totalTokens v`. -/
theorem primaryTokens_le_totalTokens_of_lt_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {u v : V}
    (hlt : ord.symm u < ord.symm v) (hadj : G.Adj u v) :
    primaryTokens G S ord u ≤ totalTokens G S ord v := by
  have hmem : ord.symm u ∈ (Finset.univ : Finset (Fin n)).filter
      (fun j ↦ j < ord.symm v ∧ G.Adj (ord j) v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa using hadj⟩
  have hle : primaryTokens G S ord (ord (ord.symm u)) ≤ secondaryTokens G S ord v :=
    Finset.single_le_sum (f := fun j ↦ primaryTokens G S ord (ord j))
      (fun _ _ ↦ Nat.zero_le _) hmem
  rw [totalTokens_def]
  simpa using hle.trans (Nat.le_add_left _ _)

omit [DecidableEq V] in
private lemma sum_earlier_adj_eq_sum_later_mul [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ord : Fin n ≃ V) (f : V → ℕ) :
    ∑ v : V, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
        (fun j ↦ j < ord.symm v ∧ G.Adj (ord j) v), f (ord j) =
      ∑ u : V, #(laterNeighborFinset G ord (ord.symm u)) * f u := by
  rw [← Equiv.sum_comp ord, ← Equiv.sum_comp ord]
  simp only [Equiv.symm_apply_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond : ∀ i : Fin n, (if j < i ∧ G.Adj (ord j) (ord i) then f (ord j) else 0) =
      if i ∈ laterNeighborFinset G ord j then f (ord j) else 0 := fun i ↦ by
    simp only [mem_laterNeighborFinset]
  simp_rw [hcond, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]

/-- Double-counting upper bound `\eqref{tokens-upper}`: in a later $2$-degeneracy ordering,
the sum of `totalTokens` over all vertices is at most `6 * #S`. -/
theorem sum_totalTokens_le_six_mul [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) :
    ∑ v : V, totalTokens G S ord v ≤ 6 * #S := by
  have hdeg : ∀ i : Fin n, #(laterNeighborFinset G ord i) ≤ 2 :=
    isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord
  have hprim_eq : ∀ v : V, primaryTokens G S ord v =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j < ord.symm v ∧ G.Adj (ord j) v),
        if ord j ∈ S then 1 else 0 := fun v ↦ by
    rw [primaryTokens_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j < ord.symm v <;> by_cases h2 : G.Adj (ord j) v <;>
      by_cases h3 : ord j ∈ S <;> simp [h1, h2, h3]
  have hprim_sum : ∑ v : V, primaryTokens G S ord v ≤ 2 * #S := by
    simp_rw [hprim_eq]
    rw [sum_earlier_adj_eq_sum_later_mul ord (fun u ↦ if u ∈ S then 1 else 0)]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact (Finset.sum_le_sum fun u _ ↦ hdeg (ord.symm u)).trans (by simp [mul_comm])
  have hsec_sum : ∑ v : V, secondaryTokens G S ord v ≤ 4 * #S := by
    simp_rw [secondaryTokens_def]
    rw [sum_earlier_adj_eq_sum_later_mul ord (primaryTokens G S ord)]
    have hle : ∑ u : V, #(laterNeighborFinset G ord (ord.symm u)) * primaryTokens G S ord u ≤
        ∑ u : V, 2 * primaryTokens G S ord u :=
      Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (hdeg (ord.symm u))
    rw [← Finset.mul_sum] at hle; omega
  simp_rw [totalTokens_def]; rw [Finset.sum_add_distrib]; omega

/-- Sharp form of Claim `\eqref{equa:tokens}`: for any `v ∈ S` in a clique `S` of `G.graphPower 2`,
`#S ≤ totalTokens v + D + ∑_{j ∈ later(v)} primaryTokens (ord j) + 3`. -/
theorem card_le_token_bound_sharp [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n : ℕ} {S : Finset V} {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hΔ : G.maxDegree ≤ D)
    (hS : (G.graphPower 2).IsClique (S : Set V)) {v : V} (hv : v ∈ S) :
    #S ≤ totalTokens G S ord v + D +
      (∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j)) + 3 := by
  have hdeg : ∀ k : Fin n, #(laterNeighborFinset G ord k) ≤ 2 :=
    isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord
  let i : Fin n := ord.symm v
  have hi_ord : ord i = v := ord.apply_symm_apply v
  let L : Finset (Fin n) := laterNeighborFinset G ord i
  let E : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun j ↦ j < i ∧ G.Adj (ord j) v
  have hL_le : #L ≤ 2 := hdeg i
  have hLE_le : #L + #E ≤ D := by
    have hdisj : Disjoint L E := Finset.disjoint_left.mpr fun j hjL hjE ↦
      lt_asymm (mem_laterNeighborFinset.mp hjL).1 (Finset.mem_filter.mp hjE).2.1
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_image_of_injective _ ord.injective]
    have hsub : (L ∪ E).image ord ⊆ G.neighborFinset v := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩; rw [G.mem_neighborFinset]
      rcases Finset.mem_union.mp hj with hjL | hjE
      · simpa [hi_ord] using (mem_laterNeighborFinset.mp hjL).2
      · exact (Finset.mem_filter.mp hjE).2.2.symm
    exact (Finset.card_le_card hsub).trans
      (by rw [card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree v).trans hΔ)
  let T₁ : Finset V := {v}
  let T₂ : Finset V := L.image ord
  let T₃ : Finset V :=
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ j < i ∧ ord j ∈ S ∧ G.Adj (ord j) v).image ord
  let T₄ : Finset V := E.biUnion fun j ↦ ((Finset.univ : Finset (Fin n)).filter
    fun k ↦ k < j ∧ ord k ∈ S ∧ G.Adj (ord k) (ord j)).image ord
  let T₅ : Finset V := E.biUnion fun j ↦ ((laterNeighborFinset G ord j).erase i).image ord
  let T₆ : Finset V := L.biUnion fun j ↦ (((Finset.univ : Finset (Fin n)).filter
    fun k ↦ k < j ∧ ord k ∈ S ∧ G.Adj (ord k) (ord j)).erase i).image ord
  let T₇ : Finset V := L.biUnion fun j ↦ (laterNeighborFinset G ord j).image ord
  have hcover : S ⊆ T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅ ∪ T₆ ∪ T₇ := fun x hxS ↦ by
    simp only [Finset.mem_union]
    by_cases hxv : x = v
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_singleton.mpr hxv))))))
    · let k : Fin n := ord.symm x
      have hk_ord : ord k = x := ord.apply_symm_apply x
      have hki : k ≠ i := fun h ↦ hxv (by rw [← hk_ord, h, hi_ord])
      rcases (graphPower_two_adj_iff.mp (hS hv hxS (Ne.symm hxv))).2 with hadj | ⟨w, hvw, hwx⟩
      · rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hk_ord ▸ hxS, hk_ord ▸ hadj.symm⟩,
            hk_ord⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨k,
            mem_laterNeighborFinset.mpr ⟨hgt, by simpa [hi_ord, hk_ord] using hadj⟩, hk_ord⟩))))))
      · let j : Fin n := ord.symm w
        have hj_ord : ord j = w := ord.apply_symm_apply w
        have hji : j ≠ i := fun h ↦ hvw.ne (by rw [← hi_ord, ← h, hj_ord])
        have hkj : k ≠ j := fun h ↦ hwx.ne (by rw [← hj_ord, ← h, hk_ord])
        rcases lt_or_gt_of_ne hji with hjlt | hjgt
        · have hjE : j ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hj_ord ▸ hvw.symm⟩
          rcases lt_or_gt_of_ne hkj with hklt | hkgt
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨j, hjE,
              Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt,
                hk_ord ▸ hxS, by simpa [hj_ord, hk_ord] using hwx.symm⟩, hk_ord⟩⟩))))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨j, hjE,
              Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, mem_laterNeighborFinset.mpr
                ⟨hkgt, by simpa [hj_ord, hk_ord] using hwx⟩⟩, hk_ord⟩⟩)))
        · have hjL : j ∈ L :=
            mem_laterNeighborFinset.mpr ⟨hjgt, by simpa [hi_ord, hj_ord] using hvw⟩
          rcases lt_or_gt_of_ne hkj with hklt | hkgt
          · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨j, hjL, Finset.mem_image.mpr ⟨k,
              Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt,
                hk_ord ▸ hxS, by simpa [hj_ord, hk_ord] using hwx.symm⟩⟩, hk_ord⟩⟩))
          · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hjL, Finset.mem_image.mpr ⟨k,
              mem_laterNeighborFinset.mpr ⟨hkgt, by simpa [hj_ord, hk_ord] using hwx⟩, hk_ord⟩⟩)
  have h1 : #T₁ = 1 := Finset.card_singleton v
  have h2 : #T₂ = #L := Finset.card_image_of_injective L ord.injective
  have h3 : #T₃ = primaryTokens G S ord v := by
    rw [Finset.card_image_of_injective _ ord.injective, primaryTokens_def]
  have h4 : #T₄ ≤ secondaryTokens G S ord v := by
    refine Finset.card_biUnion_le.trans ?_; rw [secondaryTokens_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.card_image_of_injective _ ord.injective, primaryTokens_def, Equiv.symm_apply_apply]
  have h5 : #T₅ ≤ #E := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun j hjE ↦ ?_).trans (by simp))
    rw [Finset.card_image_of_injective _ ord.injective]
    rcases Finset.mem_filter.mp hjE with ⟨_, hjlt, hjadj⟩
    have hi_mem : i ∈ laterNeighborFinset G ord j :=
      mem_laterNeighborFinset.mpr ⟨hjlt, by simpa [hi_ord] using hjadj⟩
    have := hdeg j; rw [Finset.card_erase_of_mem hi_mem]; omega
  have h6 : #T₆ + #L ≤ ∑ j ∈ L, primaryTokens G S ord (ord j) := by
    have h6_le : #T₆ ≤ ∑ j ∈ L, (primaryTokens G S ord (ord j) - 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j hjL ↦ ?_)
      rw [Finset.card_image_of_injective _ ord.injective]
      rcases mem_laterNeighborFinset.mp hjL with ⟨hij, hadj⟩
      have hi_mem : i ∈ (Finset.univ : Finset (Fin n)).filter
          (fun k ↦ k < j ∧ ord k ∈ S ∧ G.Adj (ord k) (ord j)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hi_ord ▸ hv, hadj⟩
      rw [Finset.card_erase_of_mem hi_mem, primaryTokens_def, Equiv.symm_apply_apply]
    have hsum_add : (∑ j ∈ L, (primaryTokens G S ord (ord j) - 1)) + #L =
        ∑ j ∈ L, primaryTokens G S ord (ord j) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hjL ↦ ?_
      rcases mem_laterNeighborFinset.mp hjL with ⟨hij, hadj⟩
      have hpos : 0 < primaryTokens G S ord (ord j) := by
        rw [primaryTokens_def, Equiv.symm_apply_apply]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hij, hi_ord ▸ hv, hadj⟩⟩
      omega
    omega
  have h7 : #T₇ ≤ 2 * #L := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ 2) fun j _ ↦ by
      rw [Finset.card_image_of_injective _ ord.injective]; exact hdeg j).trans (by simp [mul_comm]))
  have hS_le : #S ≤ #T₁ + #T₂ + #T₃ + #T₄ + #T₅ + #T₆ + #T₇ := by
    have ha := Finset.card_le_card hcover
    have hb := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅ ∪ T₆) T₇
    have hc := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅) T₆
    have hd := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃ ∪ T₄) T₅
    have he := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃) T₄
    have hf := Finset.card_union_le (T₁ ∪ T₂) T₃
    have hg := Finset.card_union_le T₁ T₂
    omega
  change #S ≤ totalTokens G S ord v + D + (∑ j ∈ L, primaryTokens G S ord (ord j)) + 3
  rw [totalTokens_def]; omega

/-- Paper Eq. `\eqref{equa:tokens}` verbatim: for any `v ∈ S` in a clique `S` of `G.graphPower 2`,
`#S ≤ 1 + totalTokens v + D + ∑_{j ∈ later(v)} primaryTokens (ord j) + 6`. -/
theorem card_le_token_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D n : ℕ} {S : Finset V} {ord : Fin n ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hΔ : G.maxDegree ≤ D)
    (hS : (G.graphPower 2).IsClique (S : Set V)) {v : V} (hv : v ∈ S) :
    #S ≤ 1 + totalTokens G S ord v + D +
      (∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j)) + 6 :=
  (card_le_token_bound_sharp hord hΔ hS hv).trans (by omega)

end TokenModel

/-! ### 2. Parameterized Construction `\label{con:CY}` -/

section ConstructionCY
variable {V : Type*} [DecidableEq V]

/-- The set `\ba` of basic vertices in `S` with `4 * totalTokens v < t`. -/
def basicSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Finset V :=
  S.filter fun v ↦ 4 * totalTokens G S ord v < t
theorem basicSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    basicSet G S ord t = S.filter fun v ↦ 4 * totalTokens G S ord v < t := by rfl
@[simp, grind =] theorem mem_basicSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    v ∈ basicSet G S ord t ↔ v ∈ S ∧ 4 * totalTokens G S ord v < t := by simp [basicSet]

/-- The set `\no = S \setminus \ba` of nonbasic vertices in `S`. -/
def nonbasicSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Finset V :=
  S \ basicSet G S ord t
theorem nonbasicSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    nonbasicSet G S ord t = S \ basicSet G S ord t := by rfl
@[simp, grind =] theorem mem_nonbasicSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    v ∈ nonbasicSet G S ord t ↔ v ∈ S ∧ t ≤ 4 * totalTokens G S ord v := by
  simp only [nonbasicSet, Finset.mem_sdiff, mem_basicSet, not_and, not_lt]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, h hv⟩, fun ⟨hv, h⟩ ↦ ⟨hv, fun _ ↦ h⟩⟩

variable [Fintype V]

/-- The set `\bi` of big vertices with `4 * primaryTokens v > t`. -/
def bigSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ t < 4 * primaryTokens G S ord v
theorem bigSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    bigSet G S ord t = Finset.univ.filter fun v ↦ t < 4 * primaryTokens G S ord v := by rfl
@[simp, grind =] theorem mem_bigSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    v ∈ bigSet G S ord t ↔ t < 4 * primaryTokens G S ord v := by simp [bigSet]

/-- The set `W` of vertices appearing later than some adjacent vertex in `nonbasicSet`. -/
def laterOfNonbasic (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Finset V :=
  Finset.univ.filter fun w ↦
    ∃ u ∈ nonbasicSet G S ord t, ord.symm u < ord.symm w ∧ G.Adj u w
theorem laterOfNonbasic_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    laterOfNonbasic G S ord t = Finset.univ.filter fun w ↦
      ∃ u ∈ nonbasicSet G S ord t, ord.symm u < ord.symm w ∧ G.Adj u w := by rfl
@[simp, grind =] theorem mem_laterOfNonbasic {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {w : V} :
    w ∈ laterOfNonbasic G S ord t ↔
      ∃ u ∈ nonbasicSet G S ord t, ord.symm u < ord.symm w ∧ G.Adj u w := by
  simp only [laterOfNonbasic, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The excluded set `X = \bi \cup \no \cup W`. -/
def badSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Finset V :=
  bigSet G S ord t ∪ nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t
theorem badSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    badSet G S ord t = bigSet G S ord t ∪ nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t := by
  rfl
@[simp, grind =] theorem mem_badSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    v ∈ badSet G S ord t ↔
      v ∈ bigSet G S ord t ∨ v ∈ nonbasicSet G S ord t ∨ v ∈ laterOfNonbasic G S ord t := by
  simp only [badSet, Finset.mem_union, or_assoc]

/-- The pruned clique subset `S^* = \ba \setminus W` of Construction `\label{con:CY}`(1). -/
def cySubset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Finset V :=
  basicSet G S ord t \ laterOfNonbasic G S ord t
theorem cySubset_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    cySubset G S ord t = basicSet G S ord t \ laterOfNonbasic G S ord t := by rfl
@[simp, grind =] theorem mem_cySubset {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    v ∈ cySubset G S ord t ↔ v ∈ basicSet G S ord t ∧ v ∉ laterOfNonbasic G S ord t := by
  simp only [cySubset, Finset.mem_sdiff]

/-- The modified subgraph `G^*` of Construction `\label{con:CY}`(3), keeping only edges meeting
`cySubset G S ord t`. -/
def cyGraph (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : SimpleGraph V :=
  deleteEdgesOutside G (cySubset G S ord t : Set V)
theorem cyGraph_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    cyGraph G S ord t = deleteEdgesOutside G (cySubset G S ord t : Set V) := by rfl
@[simp, grind =] theorem cyGraph_adj {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {u v : V} :
    (cyGraph G S ord t).Adj u v ↔ G.Adj u v ∧ (u ∈ cySubset G S ord t ∨ v ∈ cySubset G S ord t) :=
  by rw [cyGraph_def, deleteEdgesOutside_adj]; rfl

/-- `cyGraph G S ord t` is a spanning subgraph of `G`. -/
theorem cyGraph_le {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} : cyGraph G S ord t ≤ G :=
  deleteEdgesOutside_le

/-- `cySubset G S ord t` is a subset of `basicSet G S ord t`. -/
theorem cySubset_subset_basicSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} : cySubset G S ord t ⊆ basicSet G S ord t :=
  fun _ hv ↦ (mem_cySubset.mp hv).1

/-- `cySubset G S ord t` is a subset of `S`. -/
theorem cySubset_subset {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} : cySubset G S ord t ⊆ S :=
  fun _ hv ↦ (mem_basicSet.mp (cySubset_subset_basicSet hv)).1

/-- Basic and big vertices are disjoint (`\ba \cap \bi = \emptyset`). -/
theorem not_mem_bigSet_of_mem_basicSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} (hv : v ∈ basicSet G S ord t) :
    v ∉ bigSet G S ord t := by
  have h1 := (mem_basicSet.mp hv).2
  have h2 := primaryTokens_le_totalTokens (G := G) (S := S) (ord := ord) v
  rw [mem_bigSet]; omega

/-- Every vertex of `cySubset G S ord t` lies outside `badSet G S ord t`. -/
theorem not_mem_badSet_of_mem_cySubset {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {v : V} (hv : v ∈ cySubset G S ord t) :
    v ∉ badSet G S ord t := by
  rcases mem_cySubset.mp hv with ⟨hbas, hnlat⟩
  rw [mem_badSet]; rintro (hbig | hnb | hlat)
  · exact not_mem_bigSet_of_mem_basicSet hbas hbig
  · have h1 := (mem_basicSet.mp hbas).2; have h2 := (mem_nonbasicSet.mp hnb).2; omega
  · exact hnlat hlat

/-- Every vertex removed from `S` lies in `badSet G S ord t`. -/
theorem sdiff_cySubset_subset_badSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} : S \ cySubset G S ord t ⊆ badSet G S ord t := fun v hv ↦ by
  rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvnc⟩; rw [mem_badSet]
  by_cases hbas : v ∈ basicSet G S ord t
  · exact Or.inr (Or.inr (by by_contra hnlat; exact hvnc (mem_cySubset.mpr ⟨hbas, hnlat⟩)))
  · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hvS, hbas⟩))

/-- `laterOfNonbasic G S ord t` is a subset of `badSet G S ord t`. -/
theorem laterOfNonbasic_subset_badSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} : laterOfNonbasic G S ord t ⊆ badSet G S ord t :=
  fun _ hv ↦ mem_badSet.mpr (Or.inr (Or.inr hv))

/-- Three-block classification of vertices for Construction `\label{con:CY}`(2): `0` for start
`(\no \cup W) \setminus \bi`, `1` for middle `V \setminus X`, and `2` for end `\bi`. -/
def cyBlock (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) (v : V) : Fin 3 :=
  if v ∈ bigSet G S ord t then 2 else if v ∈ badSet G S ord t then 0 else 1
theorem cyBlock_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) (v : V) :
    cyBlock G S ord t v =
      if v ∈ bigSet G S ord t then 2 else if v ∈ badSet G S ord t then 0 else 1 := by rfl

/-- Characterization of start-block (`0`) membership in `cyBlock`. -/
theorem cyBlock_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    cyBlock G S ord t v = 0 ↔
      v ∈ (nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t) \ bigSet G S ord t := by
  rw [cyBlock_def, Finset.mem_sdiff, Finset.mem_union]
  by_cases hbig : v ∈ bigSet G S ord t
  · simp [hbig]
  · simp only [hbig, ↓reduceIte, not_false_eq_true, and_true]
    by_cases hbad : v ∈ badSet G S ord t
    · simp only [hbad, ↓reduceIte, true_iff]; exact (mem_badSet.mp hbad).resolve_left hbig
    · simp only [hbad, ↓reduceIte, show ((1 : Fin 3) = 0) ↔ False by decide, false_iff]
      exact fun h ↦ hbad (mem_badSet.mpr (Or.inr h))

/-- Characterization of middle-block (`1`) membership in `cyBlock`. -/
theorem cyBlock_eq_one_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    cyBlock G S ord t v = 1 ↔ v ∉ badSet G S ord t := by
  rw [cyBlock_def]
  by_cases hbig : v ∈ bigSet G S ord t
  · have hbad : v ∈ badSet G S ord t := mem_badSet.mpr (Or.inl hbig)
    simp only [hbig, ↓reduceIte, hbad, not_true_eq_false]; decide
  · by_cases hbad : v ∈ badSet G S ord t
    · simp only [hbig, hbad, ↓reduceIte, not_true_eq_false]; decide
    · simp only [hbig, hbad, ↓reduceIte, not_false_eq_true]

/-- Characterization of end-block (`2`) membership in `cyBlock`. -/
theorem cyBlock_eq_two_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {v : V} :
    cyBlock G S ord t v = 2 ↔ v ∈ bigSet G S ord t := by
  rw [cyBlock_def]
  by_cases hbig : v ∈ bigSet G S ord t
  · simp only [hbig, ↓reduceIte]
  · by_cases hbad : v ∈ badSet G S ord t <;>
      simp only [hbig, hbad, ↓reduceIte] <;> decide

private def cyRank (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) (i : Fin n) : ℕ :=
  (cyBlock G S ord t (ord i)).val * n + i.val

private lemma cyRank_lt_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} (i j : Fin n) :
    cyRank G S ord t i < cyRank G S ord t j ↔
      cyBlock G S ord t (ord i) < cyBlock G S ord t (ord j) ∨
        (cyBlock G S ord t (ord i) = cyBlock G S ord t (ord j) ∧ i < j) := by
  simp only [cyRank, Fin.lt_def, Fin.ext_iff]
  rcases lt_trichotomy (cyBlock G S ord t (ord i)).val (cyBlock G S ord t (ord j)).val with
    hlt | heq | hgt
  · have hmul : ((cyBlock G S ord t (ord i)).val + 1) * n ≤
        (cyBlock G S ord t (ord j)).val * n := Nat.mul_le_mul_right n hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul; have hi := i.isLt
    exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by omega⟩
  · simp only [heq, lt_self_iff_false, false_or, true_and, Nat.add_lt_add_iff_left]
  · have hmul : ((cyBlock G S ord t (ord j)).val + 1) * n ≤
        (cyBlock G S ord t (ord i)).val * n := Nat.mul_le_mul_right n hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul; have hj := j.isLt
    exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega⟩

private lemma cyRank_injective (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Function.Injective (cyRank G S ord t) := fun i j hij ↦ by
  have h1 : cyRank G S ord t i % n = i.val := by
    rw [cyRank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have h2 : cyRank G S ord t j % n = j.val := by
    rw [cyRank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  exact Fin.ext (by rw [← h1, hij, h2])

private lemma card_image_cyRank (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    #((Finset.univ : Finset (Fin n)).image (cyRank G S ord t)) = n := by
  rw [Finset.card_image_of_injective _ (cyRank_injective G S ord t), Finset.card_fin]

private def cyRankEquiv (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) :
    Fin n ≃ ↑((Finset.univ : Finset (Fin n)).image (cyRank G S ord t)) where
  toFun i := ⟨cyRank G S ord t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  invFun x := ⟨x.1 % n, Nat.mod_lt _ (by
    obtain ⟨i, _, _⟩ := Finset.mem_image.mp x.2; exact Nat.zero_lt_of_lt i.isLt)⟩
  left_inv i := Fin.ext (by
    change ((cyBlock G S ord t (ord i)).val * n + i.val) % n = i.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt])
  right_inv x := Subtype.ext (by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
    have hfin : (⟨x.1 % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n) = i :=
      Fin.ext (by
        dsimp only
        rw [← hi, cyRank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt])
    simpa [hfin] using hi)

/-- The reordered vertex bijection `\sigma^*` of Construction `\label{con:CY}`(2), placing
`(\no \cup W) \setminus \bi` first, `V \setminus X` in the middle, and `\bi` last while
preserving the relative order of `ord` within each block. -/
def cyOrder (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) : Fin n ≃ V :=
  ((((Finset.univ : Finset (Fin n)).image (cyRank G S ord t)).orderIsoOfFin
    (card_image_cyRank G S ord t)).toEquiv.trans (cyRankEquiv G S ord t).symm).trans ord

/-- Exact order characterization of `cyOrder`: vertices are ordered first by `cyBlock` and then
by their original index in `ord`. -/
theorem cyOrder_symm_lt_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} (u v : V) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v ↔
      cyBlock G S ord t u < cyBlock G S ord t v ∨
        (cyBlock G S ord t u = cyBlock G S ord t v ∧ ord.symm u < ord.symm v) := by
  let e := ((Finset.univ : Finset (Fin n)).image (cyRank G S ord t)).orderIsoOfFin
    (card_image_cyRank G S ord t)
  change e.symm (cyRankEquiv G S ord t (ord.symm u)) <
    e.symm (cyRankEquiv G S ord t (ord.symm v)) ↔ _
  rw [e.symm.lt_iff_lt]
  change cyRank G S ord t (ord.symm u) < cyRank G S ord t (ord.symm v) ↔ _
  simpa only [Equiv.apply_symm_apply] using
    cyRank_lt_iff (G := G) (S := S) (ord := ord) (t := t) (ord.symm u) (ord.symm v)

/-- Earlier `cyBlock` strictly precedes later `cyBlock` in `cyOrder`. -/
theorem cyOrder_lt_of_block {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V} (h : cyBlock G S ord t u < cyBlock G S ord t v) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v :=
  (cyOrder_symm_lt_iff u v).mpr (Or.inl h)

/-- Every vertex in `(\no \cup W) \setminus \bi` precedes every vertex outside `badSet`. -/
theorem cyOrder_lt_of_start_middle {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V}
    (hu : u ∈ (nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t) \ bigSet G S ord t)
    (hv : v ∉ badSet G S ord t) : (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v :=
  cyOrder_lt_of_block (by rw [cyBlock_eq_zero_iff.mpr hu, cyBlock_eq_one_iff.mpr hv]; decide)

/-- Every vertex outside `badSet` precedes every vertex in `bigSet`. -/
theorem cyOrder_lt_of_middle_end {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V}
    (hu : u ∉ badSet G S ord t) (hv : v ∈ bigSet G S ord t) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v :=
  cyOrder_lt_of_block (by rw [cyBlock_eq_one_iff.mpr hu, cyBlock_eq_two_iff.mpr hv]; decide)

/-- Every vertex in `(\no \cup W) \setminus \bi` precedes every vertex in `bigSet`. -/
theorem cyOrder_lt_of_start_end {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V}
    (hu : u ∈ (nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t) \ bigSet G S ord t)
    (hv : v ∈ bigSet G S ord t) : (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v :=
  cyOrder_lt_of_block (by rw [cyBlock_eq_zero_iff.mpr hu, cyBlock_eq_two_iff.mpr hv]; decide)

/-- `cyOrder` preserves the relative order of `ord` on `(\no \cup W) \setminus \bi`. -/
theorem cyOrder_mono_on_start {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V}
    (hu : u ∈ (nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t) \ bigSet G S ord t)
    (hv : v ∈ (nonbasicSet G S ord t ∪ laterOfNonbasic G S ord t) \ bigSet G S ord t) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v ↔ ord.symm u < ord.symm v := by
  rw [cyOrder_symm_lt_iff, cyBlock_eq_zero_iff.mpr hu, cyBlock_eq_zero_iff.mpr hv]; simp

/-- `cyOrder` preserves the relative order of `ord` on `V \setminus X`. -/
theorem cyOrder_mono_on_middle {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V}
    (hu : u ∉ badSet G S ord t) (hv : v ∉ badSet G S ord t) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v ↔ ord.symm u < ord.symm v := by
  rw [cyOrder_symm_lt_iff, cyBlock_eq_one_iff.mpr hu, cyBlock_eq_one_iff.mpr hv]; simp

/-- `cyOrder` preserves the relative order of `ord` on `bigSet`. -/
theorem cyOrder_mono_on_end {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {u v : V}
    (hu : u ∈ bigSet G S ord t) (hv : v ∈ bigSet G S ord t) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm v ↔ ord.symm u < ord.symm v := by
  rw [cyOrder_symm_lt_iff, cyBlock_eq_two_iff.mpr hu, cyBlock_eq_two_iff.mpr hv]; simp

/-- Every vertex of `cySubset G S ord t` precedes every vertex of `bigSet G S ord t` in
`cyOrder G S ord t`. -/
theorem cyOrder_lt_of_mem_cySubset_mem_bigSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} {u b : V}
    (hu : u ∈ cySubset G S ord t) (hb : b ∈ bigSet G S ord t) :
    (cyOrder G S ord t).symm u < (cyOrder G S ord t).symm b :=
  cyOrder_lt_of_middle_end (not_mem_badSet_of_mem_cySubset hu) hb

end ConstructionCY

/-! ### 3. Structural Claims and Discharging Bound -/

section StructuralClaimsAndDischarging
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Derive the token slack hypothesis from `2 * t + 8 * D + 12 < 4 * #S` using the sharp token
bound `card_le_token_bound_sharp`. -/
theorem hSlack_of_two_mul_t_add {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D) (hS : (G.graphPower 2).IsClique (S : Set V))
    (hcard : 2 * t + 8 * D + 12 < 4 * #S) :
    ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j) :=
  fun _ hv ↦ by have := card_le_token_bound_sharp hord hΔ hS hv; omega

/-- Derive the token slack hypothesis from `2 * t + 8 * D + 28 < 4 * #S` (the paper's slack
constant from Eq. `\eqref{equa:tokens}`). -/
theorem hSlack_of_paper_bound {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D) (hS : (G.graphPower 2).IsClique (S : Set V))
    (hcard : 2 * t + 8 * D + 28 < 4 * #S) :
    ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j) :=
  hSlack_of_two_mul_t_add hord hΔ hS (by omega)

/-- Claim `\label{claim:vinbasic}`: every vertex `v ∈ basicSet G S ord t` has exactly two later
neighbors in `ord`, and both belong to `bigSet G S ord t`. -/
theorem basic_later_neighbors_mem_bigSet {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    {v : V} (hv : v ∈ basicSet G S ord t) :
    #(laterNeighborFinset G ord (ord.symm v)) = 2 ∧
      ∀ j ∈ laterNeighborFinset G ord (ord.symm v), ord j ∈ bigSet G S ord t := by
  rcases mem_basicSet.mp hv with ⟨hvS, hvtok⟩
  set L := laterNeighborFinset G ord (ord.symm v)
  have hL_le : #L ≤ 2 :=
    (isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm v)
  have hslack : 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ L, primaryTokens G S ord (ord j) := hSlack v hvS
  have hpr_le : ∀ j : Fin n, primaryTokens G S ord (ord j) ≤ D := fun j ↦
    (primaryTokens_le_degree (ord j)).trans ((G.degree_le_maxDegree _).trans hΔ)
  have hL_eq : #L = 2 := by
    by_contra hne
    have hsum_le : ∑ j ∈ L, primaryTokens G S ord (ord j) ≤ D :=
      (Finset.sum_le_sum fun j _ ↦ hpr_le j).trans
        (by simpa using Nat.mul_le_mul_right D (by omega : #L ≤ 1))
    omega
  refine ⟨hL_eq, fun j hjL ↦ mem_bigSet.mpr ?_⟩
  have hsplit : ∑ k ∈ L, primaryTokens G S ord (ord k) =
      primaryTokens G S ord (ord j) + ∑ k ∈ L.erase j, primaryTokens G S ord (ord k) :=
    (Finset.add_sum_erase L (fun k ↦ primaryTokens G S ord (ord k)) hjL).symm
  have herase_le : ∑ k ∈ L.erase j, primaryTokens G S ord (ord k) ≤ D :=
    (Finset.sum_le_sum fun k _ ↦ hpr_le k).trans
      (by simp [Finset.card_erase_of_mem hjL, hL_eq])
  omega

/-- Unnamed Claim (line 2124, part 1): when `ord` maximizes `firstIndexIn S ord hSne` and every
edge meets `S`, the pruned subset `cySubset G S ord t` appears consecutively in `cyOrder`. -/
theorem cySubset_isConsecutive {G : SimpleGraph V} [DecidableRel G.Adj] {D t : ℕ}
    {S : Finset V} {ord : Fin (Fintype.card V) ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    (hSne : S.Nonempty)
    (hmax : ∀ ord' : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord' →
      (firstIndexIn S ord' hSne).val ≤ (firstIndexIn S ord hSne).val)
    (hedge : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    IsConsecutiveInOrder (cySubset G S ord t : Set V) (cyOrder G S ord t) := by
  rw [isConsecutiveInOrder_iff]; intro i j k hij hjk hi hk
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · exact hi
  let u := cyOrder G S ord t i; let v := cyOrder G S ord t j; let w := cyOrder G S ord t k
  have hmono : ∀ a b : Fin (Fintype.card V), a ≤ b →
      cyBlock G S ord t (cyOrder G S ord t a) ≤ cyBlock G S ord t (cyOrder G S ord t b) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rcases (cyOrder_symm_lt_iff (G := G) (S := S) (ord := ord) (t := t)
          (cyOrder G S ord t a) (cyOrder G S ord t b)).mp (by simpa using hlt) with h1 | ⟨h2, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h2
  have hbu : cyBlock G S ord t u = 1 := cyBlock_eq_one_iff.mpr (not_mem_badSet_of_mem_cySubset hi)
  have hbw : cyBlock G S ord t w = 1 := cyBlock_eq_one_iff.mpr (not_mem_badSet_of_mem_cySubset hk)
  have hv_nbad : v ∉ badSet G S ord t :=
    cyBlock_eq_one_iff.mp (le_antisymm (hbw ▸ hmono j k hjk) (hbu ▸ hmono i j hij))
  by_contra hv_ncy
  have hv_nS : v ∉ S := fun hvS ↦ hv_nbad (sdiff_cySubset_subset_badSet
    (Finset.mem_sdiff.mpr ⟨hvS, hv_ncy⟩))
  have huv_ord : ord.symm u < ord.symm v :=
    (cyOrder_mono_on_middle (not_mem_badSet_of_mem_cySubset hi) hv_nbad).mp
      (by simpa [u, v] using hij_lt)
  have hfirst_lt : firstIndexIn S ord hSne < ord.symm v :=
    lt_of_le_of_lt (firstIndexIn_le hSne (by simpa using cySubset_subset hi)) huv_ord
  obtain ⟨m, hm_lt, hmS, hmadj⟩ := exists_earlier_neighbor_in_of_max_firstIndex
    hord hSne hmax hedge hfirst_lt (by simpa using hv_nS)
  by_cases hmbas : ord m ∈ basicSet G S ord t
  · have hv_mem_later : ord.symm v ∈ laterNeighborFinset G ord (ord.symm (ord m)) := by
      rw [Equiv.symm_apply_apply, mem_laterNeighborFinset]; exact ⟨hm_lt, hmadj⟩
    exact hv_nbad (mem_badSet.mpr (Or.inl (by
      simpa using (basic_later_neighbors_mem_bigSet hord hΔ hSlack hmbas).2 _ hv_mem_later)))
  · exact hv_nbad (mem_badSet.mpr (Or.inr (Or.inr (mem_laterOfNonbasic.mpr
      ⟨ord m, Finset.mem_sdiff.mpr ⟨hmS, hmbas⟩, by simpa using hm_lt, by simpa using hmadj⟩))))

/-- `cySubset G S ord t` is an independent set already in the original graph `G`. -/
theorem isIndepSet_cySubset {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j)) :
    G.IsIndepSet (cySubset G S ord t : Set V) := by
  have haux : ∀ {a b : V}, a ∈ cySubset G S ord t → b ∈ cySubset G S ord t →
      ord.symm a < ord.symm b → G.Adj a b → False := fun {a b} ha hb hlt hadj ↦
    not_mem_bigSet_of_mem_basicSet (cySubset_subset_basicSet hb) (by
      simpa using (basic_later_neighbors_mem_bigSet hord hΔ hSlack
        (cySubset_subset_basicSet ha)).2 (ord.symm b)
        (mem_laterNeighborFinset.mpr ⟨hlt, by simpa using hadj⟩))
  intro u hu w hw hne hadj
  rcases lt_or_gt_of_ne (fun h ↦ hne (ord.symm.injective h)) with hlt | hgt
  · exact haux hu hw hlt hadj
  · exact haux hw hu hgt hadj.symm

/-- Unnamed Claim (line 2124, part 2): `cySubset G S ord t` is an independent set of
`cyGraph G S ord t`. -/
theorem cySubset_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j)) :
    (cyGraph G S ord t).IsIndepSet (cySubset G S ord t : Set V) :=
  fun _ hu _ hw hne hadj ↦ isIndepSet_cySubset hord hΔ hSlack hu hw hne (cyGraph_le hadj)

/-- Unnamed Claim (line 2124, part 3): the complement of `cySubset G S ord t` is an independent
set of `cyGraph G S ord t`. -/
theorem compl_cySubset_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} :
    (cyGraph G S ord t).IsIndepSet (cySubset G S ord t : Set V)ᶜ :=
  isIndepSet_compl_deleteEdgesOutside

private lemma ord_lt_of_cyGraph_adj_cyOrder_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {D t n : ℕ} {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    {x y : V} (hadj : (cyGraph G S ord t).Adj x y)
    (hlt : (cyOrder G S ord t).symm x < (cyOrder G S ord t).symm y) :
    ord.symm x < ord.symm y := by
  rcases cyGraph_adj.mp hadj with ⟨hGadj, hx_cy | hy_cy⟩
  · rcases (cyOrder_symm_lt_iff x y).mp hlt with hblt | ⟨_, hord_lt⟩
    · have hbx : cyBlock G S ord t x = 1 :=
        cyBlock_eq_one_iff.mpr (not_mem_badSet_of_mem_cySubset hx_cy)
      have hy_big : y ∈ bigSet G S ord t := cyBlock_eq_two_iff.mp (Fin.ext (by
        have h1 : (1 : Fin 3) < cyBlock G S ord t y := hbx ▸ hblt
        have h1' : 1 < (cyBlock G S ord t y).val := h1
        have h3 := (cyBlock G S ord t y).isLt; omega))
      refine (lt_or_gt_of_ne fun h ↦ hGadj.ne (ord.symm.injective h)).resolve_right fun hyx ↦ ?_
      have := primaryTokens_le_totalTokens_of_lt_adj (G := G) (S := S) (ord := ord) hyx hGadj.symm
      have := (mem_basicSet.mp (cySubset_subset_basicSet hx_cy)).2
      have := mem_bigSet.mp hy_big; omega
    · exact hord_lt
  · rcases (cyOrder_symm_lt_iff x y).mp hlt with hblt | ⟨_, hord_lt⟩
    · have hby : cyBlock G S ord t y = 1 :=
        cyBlock_eq_one_iff.mpr (not_mem_badSet_of_mem_cySubset hy_cy)
      have hx_nbig : x ∉ bigSet G S ord t := (Finset.mem_sdiff.mp (cyBlock_eq_zero_iff.mp
        (Fin.ext (by
          have h1 : cyBlock G S ord t x < (1 : Fin 3) := hby ▸ hblt
          have h1' : (cyBlock G S ord t x).val < 1 := h1; omega)))).2
      refine (lt_or_gt_of_ne fun h ↦ hGadj.ne (ord.symm.injective h)).resolve_right fun hyx ↦ ?_
      exact hx_nbig (by
        simpa using (basic_later_neighbors_mem_bigSet hord hΔ hSlack
          (cySubset_subset_basicSet hy_cy)).2 (ord.symm x)
          (mem_laterNeighborFinset.mpr ⟨hyx, by simpa using hGadj.symm⟩))
    · exact hord_lt

/-- Claim `\label{claim:2-degen}`: `cyOrder G S ord t` is a later $2$-degeneracy ordering of
`cyGraph G S ord t`. -/
theorem cyOrder_isLaterDegeneracyOrdering {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j)) :
    IsLaterDegeneracyOrdering (cyGraph G S ord t) 2 (cyOrder G S ord t) := by
  rw [isLaterDegeneracyOrdering_iff]; intro i
  let f : Fin n → Fin n := fun j ↦ ord.symm (cyOrder G S ord t j)
  rw [← Set.ncard_image_of_injective _ (ord.symm.injective.comp (cyOrder G S ord t).injective)]
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
    (isLaterDegeneracyOrdering_iff.mp hord (f i))
  rintro _ ⟨j, ⟨hij, hadj⟩, rfl⟩
  exact ⟨ord_lt_of_cyGraph_adj_cyOrder_lt hord hΔ hSlack hadj (by simpa using hij),
    by simpa [f] using cyGraph_le hadj⟩

/-- Claim `\label{claim:clique}`: `cySubset G S ord t` remains a clique in
`(cyGraph G S ord t).graphPower 2`. -/
theorem cySubset_isClique_graphPower_two {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {n : ℕ} {ord : Fin n ≃ V} {t : ℕ} (hS : (G.graphPower 2).IsClique (S : Set V)) :
    ((cyGraph G S ord t).graphPower 2).IsClique (cySubset G S ord t : Set V) := by
  rw [cyGraph_def, isClique_graphPower_two_deleteEdgesOutside_iff]
  exact fun _ hu _ hv hne ↦ hS (cySubset_subset hu) (cySubset_subset hv) hne

/-- Combined niceness witness: `cyGraph G S ord t` is nice with respect to `cySubset G S ord t`
and `cyOrder G S ord t`. -/
theorem cyGraph_isNiceWithOrder {G : SimpleGraph V} [DecidableRel G.Adj] {D t : ℕ}
    {S : Finset V} {ord : Fin (Fintype.card V) ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hΔ : G.maxDegree ≤ D)
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    (hSne : S.Nonempty)
    (hmax : ∀ ord' : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord' →
      (firstIndexIn S ord' hSne).val ≤ (firstIndexIn S ord hSne).val)
    (hedge : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    IsNiceWithOrder (cyGraph G S ord t) (cySubset G S ord t : Set V) (cyOrder G S ord t) :=
  isNiceWithOrder_iff.mpr ⟨cySubset_isClique_graphPower_two hS, cySubset_isIndepSet hord hΔ hSlack,
    cyOrder_isLaterDegeneracyOrdering hord hΔ hSlack,
    cySubset_isConsecutive hord hΔ hSlack hSne hmax hedge⟩

/-- `cyGraph G S ord t` is nice with respect to `cySubset G S ord t`. -/
theorem cyGraph_isNice {G : SimpleGraph V} [DecidableRel G.Adj] {D t : ℕ}
    {S : Finset V} {ord : Fin (Fintype.card V) ≃ V}
    (hord : IsLaterDegeneracyOrdering G 2 ord) (hΔ : G.maxDegree ≤ D)
    (hS : (G.graphPower 2).IsClique (S : Set V))
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    (hSne : S.Nonempty)
    (hmax : ∀ ord' : Fin (Fintype.card V) ≃ V, IsLaterDegeneracyOrdering G 2 ord' →
      (firstIndexIn S ord' hSne).val ≤ (firstIndexIn S ord hSne).val)
    (hedge : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    IsNice (cyGraph G S ord t) (cySubset G S ord t : Set V) :=
  (cyGraph_isNiceWithOrder hord hΔ hS hSlack hSne hmax hedge).isNice

private def chargeSend (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {n : ℕ}
    (ord : Fin n ≃ V) (t : ℕ) (x w : V) : ℕ :=
  if x ∈ nonbasicSet G S ord t ∧ x ∉ bigSet G S ord t ∧
      ord.symm x < ord.symm w ∧ G.Adj x w ∧ w ∉ bigSet G S ord t then
    if 2 * t ≤ 4 * totalTokens G S ord x then t else 4 * totalTokens G S ord x - t
  else 0

private lemma card_later_not_big_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord) (htD : t ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    {x : V} (hxS : x ∈ S) (hx_lt : 4 * totalTokens G S ord x < 3 * t) :
    #((laterNeighborFinset G ord (ord.symm x)).filter fun j ↦ ord j ∉ bigSet G S ord t) ≤ 1 := by
  set L := laterNeighborFinset G ord (ord.symm x)
  have hL_le : #L ≤ 2 :=
    (isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm x)
  have hex_big : ∃ j₀ ∈ L, ord j₀ ∈ bigSet G S ord t := by
    by_contra! hall
    have hsum_le : 4 * ∑ j ∈ L, primaryTokens G S ord (ord j) ≤ 2 * t := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun j hj ↦ not_lt.mp (by simpa using hall j hj)).trans
        (by simpa using Nat.mul_le_mul_right t hL_le)
    have hslack : 2 * t + 4 * D < 4 * totalTokens G S ord x +
        4 * ∑ j ∈ L, primaryTokens G S ord (ord j) := hSlack x hxS
    omega
  obtain ⟨j₀, hj₀L, hj₀_big⟩ := hex_big
  have hsub : L.filter (fun j ↦ ord j ∉ bigSet G S ord t) ⊆ L.erase j₀ := fun j hj ↦ by
    rcases Finset.mem_filter.mp hj with ⟨hjL, hj_nbig⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ hj_nbig (h ▸ hj₀_big), hjL⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hj₀L]; omega)

private lemma sum_chargeSend_eq {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n : ℕ}
    {ord : Fin n ≃ V} {t : ℕ} {x : V}
    (hx_nb : x ∈ nonbasicSet G S ord t) (hx_nbig : x ∉ bigSet G S ord t) :
    ∑ w : V, chargeSend G S ord t x w =
      #((laterNeighborFinset G ord (ord.symm x)).filter fun j ↦ ord j ∉ bigSet G S ord t) *
        (if 2 * t ≤ 4 * totalTokens G S ord x then t else 4 * totalTokens G S ord x - t) := by
  rw [← Equiv.sum_comp ord]
  let c := if 2 * t ≤ 4 * totalTokens G S ord x then t else 4 * totalTokens G S ord x - t
  have hterm : ∀ j : Fin n, chargeSend G S ord t x (ord j) =
      if j ∈ (laterNeighborFinset G ord (ord.symm x)).filter (fun j ↦ ord j ∉ bigSet G S ord t)
      then c else 0 := fun j ↦ by
    simp only [chargeSend, c, hx_nb, hx_nbig, true_and, Finset.mem_filter,
      mem_laterNeighborFinset, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    by_cases h1 : ord.symm x < j <;> by_cases h2 : G.Adj x (ord j) <;>
      by_cases h3 : ord j ∉ bigSet G S ord t <;> simp [h1, h2, h3]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]; rfl

/-- Core discharging bound (pure `ℕ` form of Claim `\label{claim:discharge}`):
`#(badSet G S ord t) * t ≤ 24 * #S`. -/
theorem card_badSet_mul_le {G : SimpleGraph V} [DecidableRel G.Adj] {D t n : ℕ}
    {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D) (htD : t ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j)) :
    #(badSet G S ord t) * t ≤ 24 * #S := by
  let outC : V → ℕ := fun x ↦ ∑ w : V, chargeSend G S ord t x w
  let inC : V → ℕ := fun v ↦ ∑ u : V, chargeSend G S ord t u v
  let finC : V → ℕ := fun v ↦ 4 * totalTokens G S ord v - outC v + inC v
  have hout_nb : ∀ x, x ∈ nonbasicSet G S ord t → x ∉ bigSet G S ord t →
      outC x + t ≤ 4 * totalTokens G S ord x := by
    intro x hx_nb hx_nbig
    rcases mem_nonbasicSet.mp hx_nb with ⟨hxS, hxtok⟩
    change ∑ w : V, chargeSend G S ord t x w + t ≤ _; rw [sum_chargeSend_eq hx_nb hx_nbig]
    let m := #((laterNeighborFinset G ord (ord.symm x)).filter fun j ↦ ord j ∉ bigSet G S ord t)
    have hm2 : m ≤ 2 := (Finset.card_filter_le _ _).trans
      ((isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm x))
    by_cases h3 : 3 * t ≤ 4 * totalTokens G S ord x
    · have h2 : 2 * t ≤ 4 * totalTokens G S ord x := by omega
      have hmt : m * t ≤ 2 * t := Nat.mul_le_mul_right t hm2
      change m * (if 2 * t ≤ 4 * totalTokens G S ord x then t else _) + t ≤ _
      simp only [h2, ↓reduceIte]; omega
    · have hm1 : m ≤ 1 := card_later_not_big_le_one hord htD hSlack hxS (not_le.mp h3)
      by_cases h2 : 2 * t ≤ 4 * totalTokens G S ord x
      · have hmt : m * t ≤ 1 * t := Nat.mul_le_mul_right t hm1
        change m * (if 2 * t ≤ 4 * totalTokens G S ord x then t else _) + t ≤ _
        simp only [h2, ↓reduceIte]; omega
      · have hmt : m * (4 * totalTokens G S ord x - t) ≤ 1 * (4 * totalTokens G S ord x - t) :=
          Nat.mul_le_mul_right _ hm1
        change m * (if 2 * t ≤ 4 * totalTokens G S ord x then t else _) + t ≤ _
        simp only [h2, ↓reduceIte]; omega
  have hout_le : ∀ x : V, outC x ≤ 4 * totalTokens G S ord x := fun x ↦ by
    by_cases h : x ∈ nonbasicSet G S ord t ∧ x ∉ bigSet G S ord t
    · have := hout_nb x h.1 h.2; omega
    · have hzero : outC x = 0 := Finset.sum_eq_zero fun w _ ↦ by
        simp only [chargeSend, ite_eq_right_iff]; intro hc; exact (h ⟨hc.1, hc.2.1⟩).elim
      omega
  have hsum_eq : ∑ v : V, finC v = ∑ v : V, 4 * totalTokens G S ord v := by
    have hcomm : ∑ v : V, inC v = ∑ x : V, outC x := Finset.sum_comm
    calc ∑ v : V, finC v
        = (∑ v : V, (4 * totalTokens G S ord v - outC v)) + ∑ v : V, inC v := Finset.sum_add_distrib
      _ = (∑ v : V, (4 * totalTokens G S ord v - outC v)) + ∑ v : V, outC v := by rw [hcomm]
      _ = ∑ v : V, (4 * totalTokens G S ord v - outC v + outC v) := Finset.sum_add_distrib.symm
      _ = ∑ v : V, 4 * totalTokens G S ord v :=
          Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hout_le v)
  have hbad_ge : ∀ v ∈ badSet G S ord t, t ≤ finC v := fun v hv ↦ by
    by_cases hv_big : v ∈ bigSet G S ord t
    · have hout0 : outC v = 0 := Finset.sum_eq_zero fun w _ ↦ by
        simp only [chargeSend, hv_big, not_true_eq_false, false_and, and_false, ↓reduceIte]
      have := mem_bigSet.mp hv_big
      have := primaryTokens_le_totalTokens (G := G) (S := S) (ord := ord) v
      change t ≤ 4 * totalTokens G S ord v - outC v + inC v; omega
    · by_cases hv_nb : v ∈ nonbasicSet G S ord t
      · have := hout_nb v hv_nb hv_big
        change t ≤ 4 * totalTokens G S ord v - outC v + inC v; omega
      · have hv_lat := ((mem_badSet.mp hv).resolve_left hv_big).resolve_left hv_nb
        have hout0 : outC v = 0 := Finset.sum_eq_zero fun w _ ↦ by
          simp only [chargeSend, hv_nb, false_and, ↓reduceIte]
        obtain ⟨u, hu_nb, huv_lt, huv_adj⟩ := mem_laterOfNonbasic.mp hv_lat
        by_cases hu_big : u ∈ bigSet G S ord t
        · have := mem_bigSet.mp hu_big
          have := primaryTokens_le_totalTokens_of_lt_adj (G := G) (S := S) (ord := ord)
            huv_lt huv_adj
          change t ≤ 4 * totalTokens G S ord v - outC v + inC v; omega
        · have hsend_le : chargeSend G S ord t u v ≤ inC v :=
            Finset.single_le_sum (f := fun x ↦ chargeSend G S ord t x v)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          by_cases h2 : 2 * t ≤ 4 * totalTokens G S ord u
          · have hsend_eq : chargeSend G S ord t u v = t := by
              simp only [chargeSend, hu_nb, hu_big, huv_lt, huv_adj, hv_big,
                not_false_eq_true, and_self, ↓reduceIte, h2]
            change t ≤ 4 * totalTokens G S ord v - outC v + inC v; omega
          · have hsend_eq : chargeSend G S ord t u v = 4 * totalTokens G S ord u - t := by
              simp only [chargeSend, hu_nb, hu_big, huv_lt, huv_adj, hv_big,
                not_false_eq_true, and_self, ↓reduceIte, h2]
            rcases mem_nonbasicSet.mp hu_nb with ⟨huS, hutok⟩
            set Lu := laterNeighborFinset G ord (ord.symm u)
            have hv_mem_Lu : ord.symm v ∈ Lu :=
              mem_laterNeighborFinset.mpr ⟨huv_lt, by simpa using huv_adj⟩
            have hLu_le : #Lu ≤ 2 :=
              (isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm u)
            have hsplit : ∑ j ∈ Lu, primaryTokens G S ord (ord j) = primaryTokens G S ord v +
                ∑ j ∈ Lu.erase (ord.symm v), primaryTokens G S ord (ord j) := by
              simpa using
                (Finset.add_sum_erase Lu (fun j ↦ primaryTokens G S ord (ord j)) hv_mem_Lu).symm
            have herase_le : ∑ j ∈ Lu.erase (ord.symm v), primaryTokens G S ord (ord j) ≤ D :=
              (Finset.sum_le_sum fun j _ ↦ (primaryTokens_le_degree (ord j)).trans
                ((G.degree_le_maxDegree _).trans hΔ)).trans (by
                have h1 : #(Lu.erase (ord.symm v)) ≤ 1 := by
                  rw [Finset.card_erase_of_mem hv_mem_Lu]; omega
                simpa using Nat.mul_le_mul_right D h1)
            have hslack : 2 * t + 4 * D < 4 * totalTokens G S ord u +
                4 * ∑ j ∈ Lu, primaryTokens G S ord (ord j) := hSlack u huS
            have := primaryTokens_le_totalTokens (G := G) (S := S) (ord := ord) v
            change t ≤ 4 * totalTokens G S ord v - outC v + inC v; omega
  calc #(badSet G S ord t) * t
      = ∑ _v ∈ badSet G S ord t, t := by simp
    _ ≤ ∑ v ∈ badSet G S ord t, finC v := Finset.sum_le_sum hbad_ge
    _ ≤ ∑ v : V, finC v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = ∑ v : V, 4 * totalTokens G S ord v := hsum_eq
    _ = 4 * ∑ v : V, totalTokens G S ord v := (Finset.mul_sum Finset.univ _ 4).symm
    _ ≤ 4 * (6 * #S) := Nat.mul_le_mul_left 4 (sum_totalTokens_le_six_mul hord)
    _ = 24 * #S := by omega

/-- A non-big vertex adjacent to two distinct vertices of `cySubset G S ord t` and to a vertex of
`S \ cySubset G S ord t` must belong to `laterOfNonbasic G S ord t`. -/
theorem mem_laterOfNonbasic_of_not_mem_bigSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {D t n : ℕ} {S : Finset V} {ord : Fin n ≃ V} (hord : IsLaterDegeneracyOrdering G 2 ord)
    (hΔ : G.maxDegree ≤ D)
    (hSlack : ∀ v ∈ S, 2 * t + 4 * D < 4 * totalTokens G S ord v +
      4 * ∑ j ∈ laterNeighborFinset G ord (ord.symm v), primaryTokens G S ord (ord j))
    {w v₁ v₂ z : V} (hw : w ∉ bigSet G S ord t)
    (hv₁ : v₁ ∈ cySubset G S ord t) (hv₂ : v₂ ∈ cySubset G S ord t) (hne : v₁ ≠ v₂)
    (hwv₁ : G.Adj w v₁) (hwv₂ : G.Adj w v₂)
    (hz : z ∈ S \ cySubset G S ord t) (hwz : G.Adj w z) :
    w ∈ laterOfNonbasic G S ord t := by
  have hw_lt : ∀ v ∈ cySubset G S ord t, G.Adj w v → ord.symm w < ord.symm v := fun v hv hwv ↦
    (lt_or_gt_of_ne fun h ↦ hwv.ne (ord.symm.injective h)).resolve_right fun hgt ↦ hw (by
      simpa using (basic_later_neighbors_mem_bigSet hord hΔ hSlack
        (cySubset_subset_basicSet hv)).2 (ord.symm w)
        (mem_laterNeighborFinset.mpr ⟨hgt, by simpa using hwv.symm⟩))
  let Lw := laterNeighborFinset G ord (ord.symm w)
  have hpair_sub : ({ord.symm v₁, ord.symm v₂} : Finset (Fin n)) ⊆ Lw := fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj₂
    · exact mem_laterNeighborFinset.mpr ⟨hw_lt v₁ hv₁ hwv₁, by simpa using hwv₁⟩
    · rw [Finset.mem_singleton.mp hj₂]
      exact mem_laterNeighborFinset.mpr ⟨hw_lt v₂ hv₂ hwv₂, by simpa using hwv₂⟩
  have hLw_eq : ({ord.symm v₁, ord.symm v₂} : Finset (Fin n)) = Lw :=
    Finset.eq_of_subset_of_card_le hpair_sub (by
      rw [Finset.card_pair fun h ↦ hne (ord.symm.injective h)]
      exact (isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le.mp hord) (ord.symm w))
  rcases Finset.mem_sdiff.mp hz with ⟨hzS, hz_ncy⟩
  have hzw_lt : ord.symm z < ord.symm w :=
    (lt_or_gt_of_ne fun h ↦ hwz.ne.symm (ord.symm.injective h)).resolve_right fun hgt ↦ by
      have hz_mem : ord.symm z ∈ Lw := mem_laterNeighborFinset.mpr ⟨hgt, by simpa using hwz⟩
      rw [← hLw_eq] at hz_mem
      rcases Finset.mem_insert.mp hz_mem with h1 | h2
      · exact hz_ncy (ord.symm.injective h1 ▸ hv₁)
      · exact hz_ncy (ord.symm.injective (Finset.mem_singleton.mp h2) ▸ hv₂)
  have hz_nb : z ∈ nonbasicSet G S ord t := Finset.mem_sdiff.mpr ⟨hzS, fun hz_bas ↦ hw (by
    simpa using (basic_later_neighbors_mem_bigSet hord hΔ hSlack hz_bas).2 (ord.symm w)
      (mem_laterNeighborFinset.mpr ⟨hzw_lt, by simpa using hwz.symm⟩))⟩
  exact mem_laterOfNonbasic.mpr ⟨z, hz_nb, hzw_lt, hwz.symm⟩

end StructuralClaimsAndDischarging

end Papers.arxiv_2311_02914

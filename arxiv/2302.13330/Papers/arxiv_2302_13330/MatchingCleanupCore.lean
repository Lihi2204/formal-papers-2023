module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.Properties

/-!
# Partial Matchings and Star-Arming Augmentation Combinatorics

Monotone partial-matching threshold property `hasMatchingSizeGe`, canonical vertex-pair matching
lists `IsPairMatching`, unsaturated vertex lists, and the 3-edge star-arming and augmenting-path
combinatorial core under standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph
Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `hasMatchingSizeGe`, `isMonotoneGraphProp_hasMatchingSizeGe`,
  `hasMatchingSizeGe_div_two_iff_nearPerfectMatchingProp`,
  `hasMatchingSizeGe_iff_perfectMatchingProp`: monotone multigraph partial-matching property and
  equivalences with `nearPerfectMatchingProp` and `perfectMatchingProp`.
* `IsPairMatching`, `maxMatchSize`, `canonicalPairMatching`, `unsatVertices`,
  `isPairMatching_append_singleton`: canonical maximum-size pair matchings and unsaturated vertex
  lists.
* `augmentOne`, `armedList`, `armedList_invariant`, `augList`, `augList_invariant`,
  `exists_augmented_pairMatching`: 3-edge alternating augmentation and two-window star-arming
  combinatorics.

## Source correspondence

Source file: `main.tex`:
* Section 4.1 clean-up reduction (`\label{sec:pm_upperbound}`, lines 444--449):
  `hasMatchingSizeGe`, `exists_augmented_pairMatching`.

## Formalization Notes

* See `Papers.arxiv_2302_13330.Properties` regarding even-order parity for `perfectMatchingProp`
  (`evenSemiRandomTau perfectMatchingProp`) versus `nearPerfectMatchingProp` on all orders.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 1: Monotone Partial-Matching Property and Canonical Pair Matchings -/

section PartialMatchings

/-- Multigraph property asserting the existence of a matching of cardinality at least `s`. -/
def hasMatchingSizeGe (s : ℕ) ⦃n : ℕ⦄ (G : Graph (Fin n) ℕ) : Prop :=
  ∃ M : Set E(G), G.IsMatching M ∧ s ≤ M.ncard

/-- Explicit unfolding characterization of `hasMatchingSizeGe`. -/
theorem hasMatchingSizeGe_def (s : ℕ) {n : ℕ} (G : Graph (Fin n) ℕ) :
    hasMatchingSizeGe s G ↔ ∃ M : Set E(G), G.IsMatching M ∧ s ≤ M.ncard := (Iff.rfl)

/-- Every multigraph has a matching of cardinality at least `0`. -/
@[simp]
theorem hasMatchingSizeGe_zero {n : ℕ} (G : Graph (Fin n) ℕ) : hasMatchingSizeGe 0 G :=
  ⟨∅, G.isMatching_empty, Nat.zero_le _⟩

/-- Monotonicity of `hasMatchingSizeGe s` along subgraph inclusions `G ≤ H`. -/
theorem hasMatchingSizeGe.mono {s n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤ H)
    (hG : hasMatchingSizeGe s G) : hasMatchingSizeGe s H := by
  obtain ⟨M, hM, hs⟩ := hG
  refine ⟨Set.inclusion hGH.edgeSet_mono '' M, hM.image_inclusion hGH, ?_⟩
  rwa [Set.ncard_image_of_injective _ (Set.inclusion_injective hGH.edgeSet_mono)]

/-- `hasMatchingSizeGe s` is a monotone multigraph property. -/
theorem isMonotoneGraphProp_hasMatchingSizeGe (s : ℕ) :
    IsMonotoneGraphProp (hasMatchingSizeGe s) :=
  (isMonotoneGraphProp_def _).mpr fun _ _ _ _ hGH hG ↦ hG.mono hGH.le

/-- Decreasing the target matching cardinality weakens `hasMatchingSizeGe`. -/
theorem hasMatchingSizeGe_anti_size {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {n : ℕ} {G : Graph (Fin n) ℕ}
    (hG : hasMatchingSizeGe s₂ G) : hasMatchingSizeGe s₁ G :=
  let ⟨M, hM, hcard⟩ := hG; ⟨M, hM, hs.trans hcard⟩

/-- Every matching on `Fin n` has size at most `n / 2`. -/
theorem hasMatchingSizeGe_le_div_two {s n : ℕ} {G : Graph (Fin n) ℕ}
    (hG : hasMatchingSizeGe s G) : s ≤ n / 2 := by
  obtain ⟨M, hM, hs⟩ := hG; have hsupp := ncard_matchingSupport_of_isMatching hM
  have hle : (G.matchingSupport M).ncard ≤ n :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_fin])
  omega

/-- On `Fin n`, `hasMatchingSizeGe (n / 2) G` is equivalent to `nearPerfectMatchingProp G`. -/
theorem hasMatchingSizeGe_div_two_iff_nearPerfectMatchingProp {n : ℕ} (G : Graph (Fin n) ℕ) :
    hasMatchingSizeGe (n / 2) G ↔ nearPerfectMatchingProp G := by
  rw [hasMatchingSizeGe_def, nearPerfectMatchingProp_def]
  exact exists_congr fun M ↦ and_congr_right fun hM ↦ by
    rw [ncard_matchingSupport_of_isMatching hM]; omega

/-- On `Fin (2 * m)` with `V(G) = Set.univ`, `hasMatchingSizeGe m G` is equivalent to
`perfectMatchingProp G`. -/
theorem hasMatchingSizeGe_iff_perfectMatchingProp {m : ℕ} {G : Graph (Fin (2 * m)) ℕ}
    (hV : V(G) = Set.univ) : hasMatchingSizeGe m G ↔ perfectMatchingProp G := by
  have h := (hasMatchingSizeGe_div_two_iff_nearPerfectMatchingProp G).trans
    (nearPerfectMatchingProp_iff_perfectMatchingProp_of_even ⟨m, by omega⟩ hV)
  rwa [show (2 * m) / 2 = m by omega] at h

/-- Flat list of all endpoint vertices appearing in a list of vertex pairs. -/
def pairVertices {n : ℕ} (pairs : List (Fin n × Fin n)) : List (Fin n) :=
  pairs.map Prod.fst ++ pairs.map Prod.snd

/-- Explicit unfolding equation for `pairVertices`. -/
theorem pairVertices_def {n : ℕ} (pairs : List (Fin n × Fin n)) :
    pairVertices pairs = pairs.map Prod.fst ++ pairs.map Prod.snd := (rfl)

/-- A list of vertex pairs represents a valid vertex-disjoint matching in `G`. -/
def IsPairMatching {n : ℕ} (G : Graph (Fin n) ℕ) (pairs : List (Fin n × Fin n)) : Prop :=
  (pairVertices pairs).Nodup ∧ ∀ p ∈ pairs, ∃ e : ℕ, G.IsLink e p.1 p.2

/-- Explicit unfolding characterization of `IsPairMatching`. -/
theorem isPairMatching_def {n : ℕ} (G : Graph (Fin n) ℕ) (pairs : List (Fin n × Fin n)) :
    IsPairMatching G pairs ↔
      (pairVertices pairs).Nodup ∧ ∀ p ∈ pairs, ∃ e : ℕ, G.IsLink e p.1 p.2 := (Iff.rfl)

/-- The flat vertex list of a pair matching is duplicate-free. -/
theorem IsPairMatching.nodup {n : ℕ} {G : Graph (Fin n) ℕ} {pairs : List (Fin n × Fin n)}
    (hp : IsPairMatching G pairs) : (pairVertices pairs).Nodup := hp.1

/-- Every pair in a pair matching is joined by an edge in `G`. -/
theorem IsPairMatching.exists_isLink {n : ℕ} {G : Graph (Fin n) ℕ} {pairs : List (Fin n × Fin n)}
    (hp : IsPairMatching G pairs) {p : Fin n × Fin n} (hmem : p ∈ pairs) :
    ∃ e : ℕ, G.IsLink e p.1 p.2 := hp.2 p hmem

/-- The empty pair list is a valid pair matching in any multigraph. -/
theorem isPairMatching_nil {n : ℕ} (G : Graph (Fin n) ℕ) : IsPairMatching G [] :=
  ⟨by simp [pairVertices], by simp⟩

/-- Monotonicity of `IsPairMatching` along subgraph inclusions `G ≤ H`. -/
theorem IsPairMatching.mono {n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤ H)
    {pairs : List (Fin n × Fin n)} (hp : IsPairMatching G pairs) : IsPairMatching H pairs :=
  ⟨hp.1, fun p hmem ↦ let ⟨e, he⟩ := hp.2 p hmem; ⟨e, he.mono hGH⟩⟩

/-- Length of `pairVertices pairs` equals `2 * pairs.length`. -/
theorem length_pairVertices {n : ℕ} (pairs : List (Fin n × Fin n)) :
    (pairVertices pairs).length = 2 * pairs.length := by
  simp only [pairVertices, List.length_append, List.length_map]; omega

private lemma getElem_pairVertices_left {n : ℕ} (pairs : List (Fin n × Fin n)) (i : ℕ)
    (hi : i < pairs.length) (h : i < (pairVertices pairs).length) :
    (pairVertices pairs)[i]'h = pairs[i].1 := by
  dsimp only [pairVertices] at h ⊢
  rw [List.getElem_append_left (by simp [hi]), List.getElem_map]

private lemma getElem_pairVertices_right {n : ℕ} (pairs : List (Fin n × Fin n)) (i : ℕ)
    (hi : i < pairs.length) (h : pairs.length + i < (pairVertices pairs).length) :
    (pairVertices pairs)[pairs.length + i]'h = pairs[i].2 := by
  dsimp only [pairVertices] at h ⊢
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]

/-- Every pair matching has length at most `n / 2`. -/
theorem IsPairMatching.length_le_div_two {n : ℕ} {G : Graph (Fin n) ℕ}
    {pairs : List (Fin n × Fin n)} (hp : IsPairMatching G pairs) : pairs.length ≤ n / 2 := by
  have hnd := hp.1.length_le_card; rw [length_pairVertices, Fintype.card_fin] at hnd; omega

/-- If `(pairVertices pairs).Nodup`, then the two endpoints of each pair are distinct. -/
theorem pairVertices_fst_ne_snd {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) (i : Fin pairs.length) :
    pairs[i.1].1 ≠ pairs[i.1].2 := fun heq ↦ by
  have hlen := length_pairVertices pairs
  have h1 : (pairVertices pairs)[i.1]'(by omega) = pairs[i.1].1 :=
    getElem_pairVertices_left pairs i.1 i.2 _
  have h2 : (pairVertices pairs)[pairs.length + i.1]'(by omega) = pairs[i.1].2 :=
    getElem_pairVertices_right pairs i.1 i.2 _
  have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm)); omega

/-- In a `Nodup` pair list, any vertex shared by two pairs forces their indices to be equal. -/
theorem pairVertices_disjoint_indices {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) {i j : Fin pairs.length} {x : Fin n}
    (hi : x = pairs[i.1].1 ∨ x = pairs[i.1].2) (hj : x = pairs[j.1].1 ∨ x = pairs[j.1].2) :
    i = j := by
  have hlen := length_pairVertices pairs
  have hfst : ∀ r : Fin pairs.length, (pairVertices pairs)[r.1]'(by omega) = pairs[r.1].1 :=
    fun r ↦ getElem_pairVertices_left pairs r.1 r.2 _
  have hsnd : ∀ r : Fin pairs.length,
      (pairVertices pairs)[pairs.length + r.1]'(by omega) = pairs[r.1].2 :=
    fun r ↦ getElem_pairVertices_right pairs r.1 r.2 _
  rcases hi with rfl | rfl <;> rcases hj with hj | hj
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp ((hfst i).trans (hj.trans (hfst j).symm)))
  · have := (List.Nodup.getElem_inj_iff hnd).mp ((hfst i).trans (hj.trans (hsnd j).symm)); omega
  · have := (List.Nodup.getElem_inj_iff hnd).mp ((hsnd i).trans (hj.trans (hfst j).symm)); omega
  · have := (List.Nodup.getElem_inj_iff hnd).mp ((hsnd i).trans (hj.trans (hsnd j).symm))
    exact Fin.ext (by omega)

/-- Equivalence between `hasMatchingSizeGe s G` and existence of a pair matching of length `≥ s`. -/
theorem hasMatchingSizeGe_iff_exists_isPairMatching {s n : ℕ} (G : Graph (Fin n) ℕ) :
    hasMatchingSizeGe s G ↔ ∃ pairs : List (Fin n × Fin n),
      IsPairMatching G pairs ∧ s ≤ pairs.length := by
  refine ⟨fun ⟨M, hM, hs⟩ ↦ ?_, fun ⟨pairs, hp, hs⟩ ↦ ?_⟩
  · by_cases hfin : M.Finite
    · let L_e : List E(G) := hfin.toFinset.toList
      have hL_nd : L_e.Nodup := hfin.toFinset.nodup_toList
      have hL_len : L_e.length = M.ncard := by
        rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card M hfin]
      have hL_mem : ∀ e ∈ L_e, e ∈ M := fun e he ↦ hfin.mem_toFinset.mp (Finset.mem_toList.mp he)
      let endpts : E(G) → Fin n × Fin n := fun e ↦
        let hex := G.exists_isLink_of_mem_edgeSet e.2
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
      have hend : ∀ e : E(G), G.IsLink e.1 (endpts e).1 (endpts e).2 := fun e ↦
        Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
      let pairs := L_e.map endpts
      refine ⟨pairs, ⟨?_, fun p hp ↦ let ⟨e, _, he⟩ := List.mem_map.mp hp; ⟨e.1, he ▸ hend e⟩⟩,
        by simpa [pairs, hL_len] using hs⟩
      rw [List.nodup_iff_injective_get]; intro a b hab; simp only [List.get_eq_getElem] at hab
      have hlen_pv : (pairVertices pairs).length = 2 * L_e.length := by
        rw [length_pairVertices]; simp [pairs]
      let idxOf : ∀ m : ℕ, m < 2 * L_e.length → Fin L_e.length := fun m hm ↦
        if hlt : m < L_e.length then ⟨m, hlt⟩ else ⟨m - L_e.length, by omega⟩
      have hval : ∀ (m : ℕ) (hm : m < 2 * L_e.length),
          G.Inc (L_e[(idxOf m hm).1]).1 ((pairVertices pairs)[m]'(hlen_pv.symm ▸ hm)) ∧
            ((pairVertices pairs)[m]'(hlen_pv.symm ▸ hm) =
              if hlt : m < L_e.length then (endpts L_e[m]).1
              else (endpts (L_e[m - L_e.length]'(by omega))).2) := fun m hm ↦ by
        by_cases hlt : m < L_e.length
        · have hg : (pairVertices pairs)[m]'(hlen_pv.symm ▸ hm) = (endpts L_e[m]).1 :=
            (getElem_pairVertices_left pairs m (by simpa [pairs] using hlt) _).trans
              (by simp [pairs])
          simp only [idxOf, hlt, ↓reduceDIte, hg, and_true]; exact (hend L_e[m]).inc_left
        · have hlen_p : pairs.length = L_e.length := by simp [pairs]
          have hidx : pairs.length + (m - L_e.length) = m := by omega
          have hg : (pairVertices pairs)[m]'(hlen_pv.symm ▸ hm) =
              (endpts (L_e[m - L_e.length]'(by omega))).2 := by
            calc (pairVertices pairs)[m]'(hlen_pv.symm ▸ hm)
                = (pairVertices pairs)[pairs.length + (m - L_e.length)]'(by
                    rw [hidx]; exact hlen_pv.symm ▸ hm) := by simp only [hidx]
              _ = pairs[m - L_e.length].2 :=
                    getElem_pairVertices_right pairs (m - L_e.length) (by omega) _
              _ = (endpts (L_e[m - L_e.length]'(by omega))).2 := by simp [pairs]
          simp only [idxOf, hlt, ↓reduceDIte, hg, and_true]; exact (hend _).inc_right
      have ha_lt : a.1 < 2 * L_e.length := hlen_pv ▸ a.2
      have hb_lt : b.1 < 2 * L_e.length := hlen_pv ▸ b.2
      have hidx_eq : (idxOf a.1 ha_lt).1 = (idxOf b.1 hb_lt).1 :=
        (List.Nodup.getElem_inj_iff hL_nd).mp (hM.eq_of_inc (hL_mem _ (List.getElem_mem _))
          (hL_mem _ (List.getElem_mem _)) (hval a.1 ha_lt).1 (hab ▸ (hval b.1 hb_lt).1))
      have hva := (hval a.1 ha_lt).2; have hvb := (hval b.1 hb_lt).2; rw [hab] at hva
      by_cases ha1 : a.1 < L_e.length <;> by_cases hb1 : b.1 < L_e.length
      · simp only [idxOf, ha1, hb1, ↓reduceDIte] at hidx_eq; exact Fin.ext hidx_eq
      · simp only [idxOf, ha1, hb1, ↓reduceDIte] at hidx_eq hva hvb
        have hsub : L_e[b.1 - L_e.length] = L_e[a.1] := by simp only [hidx_eq]
        have heq_end : (endpts L_e[a.1]).1 = (endpts L_e[a.1]).2 := by
          simpa [hsub] using hva.symm.trans hvb
        exact (hM.not_isLoopAt (hL_mem _ (List.getElem_mem _)) _
          (heq_end ▸ hend L_e[a.1])).elim
      · simp only [idxOf, ha1, hb1, ↓reduceDIte] at hidx_eq hva hvb
        have hsub : L_e[a.1 - L_e.length] = L_e[b.1] := by simp only [hidx_eq]
        have heq_end : (endpts L_e[b.1]).2 = (endpts L_e[b.1]).1 := by
          simpa [hsub] using hva.symm.trans hvb
        exact (hM.not_isLoopAt (hL_mem _ (List.getElem_mem _)) _
          (heq_end.symm ▸ hend L_e[b.1])).elim
      · simp only [idxOf, ha1, hb1, ↓reduceDIte] at hidx_eq; exact Fin.ext (by omega)
    · rw [Set.Infinite.ncard hfin] at hs; exact ⟨[], isPairMatching_nil G, by omega⟩
  · have hex : ∀ i : Fin pairs.length, ∃ e : ℕ, G.IsLink e pairs[i.1].1 pairs[i.1].2 :=
      fun i ↦ hp.2 pairs[i.1] (List.getElem_mem _)
    let eSub : Fin pairs.length → E(G) := fun i ↦
      ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).edge_mem⟩
    have heLink : ∀ i : Fin pairs.length, G.IsLink (eSub i).1 pairs[i.1].1 pairs[i.1].2 :=
      fun i ↦ Classical.choose_spec (hex i)
    have hinc : ∀ (i : Fin pairs.length) (x : Fin n),
        G.Inc (eSub i).1 x → x = pairs[i.1].1 ∨ x = pairs[i.1].2 := fun i x ⟨_, hxy⟩ ↦ by
      rcases hxy.eq_and_eq_or_eq_and_eq (heLink i) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hinj : Function.Injective eSub := fun i j hij ↦
      pairVertices_disjoint_indices hp.1 (Or.inl rfl) (hinc j _ (hij ▸ (heLink i).inc_left))
    refine ⟨Set.range eSub, isMatching_def.mpr ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩ x hloop
      rcases (hloop : G.IsLink (eSub i).1 x x).eq_and_eq_or_eq_and_eq (heLink i) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pairVertices_fst_ne_snd hp.1 i (h1.symm.trans h2)
      · exact pairVertices_fst_ne_snd hp.1 i (h2.symm.trans h1)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij x ⟨hxi, hxj⟩
      exact hij (congrArg eSub (pairVertices_disjoint_indices hp.1 (hinc i x hxi) (hinc j x hxj)))
    · rw [Set.ncard_range_of_injective hinj, Nat.card_fin]; exact hs

/-- Maximum matching size of a multigraph `G : Graph (Fin n) ℕ`. -/
noncomputable def maxMatchSize {n : ℕ} (G : Graph (Fin n) ℕ) : ℕ :=
  sSup {k : ℕ | ∃ pairs : List (Fin n × Fin n), IsPairMatching G pairs ∧ pairs.length = k}

/-- Explicit unfolding equation for `maxMatchSize`. -/
theorem maxMatchSize_def {n : ℕ} (G : Graph (Fin n) ℕ) :
    maxMatchSize G =
      sSup {k : ℕ | ∃ pairs : List (Fin n × Fin n), IsPairMatching G pairs ∧ pairs.length = k} :=
  (rfl)

private lemma bddAbove_matchSizes {n : ℕ} (G : Graph (Fin n) ℕ) :
    BddAbove {k : ℕ | ∃ pairs : List (Fin n × Fin n), IsPairMatching G pairs ∧ pairs.length = k} :=
  ⟨n / 2, fun _ ⟨_, hp, hk⟩ ↦ hk ▸ hp.length_le_div_two⟩

private lemma maxMatchSize_mem {n : ℕ} (G : Graph (Fin n) ℕ) :
    maxMatchSize G ∈
      {k : ℕ | ∃ pairs : List (Fin n × Fin n), IsPairMatching G pairs ∧ pairs.length = k} :=
  Nat.sSup_mem ⟨0, [], isPairMatching_nil G, rfl⟩ (bddAbove_matchSizes G)

/-- Canonical maximum-size pair matching in `G : Graph (Fin n) ℕ`. -/
noncomputable def canonicalPairMatching {n : ℕ} (G : Graph (Fin n) ℕ) :
    List (Fin n × Fin n) := Classical.choose (maxMatchSize_mem G)

/-- `canonicalPairMatching G` is a valid pair matching in `G`. -/
theorem isPairMatching_canonicalPairMatching {n : ℕ} (G : Graph (Fin n) ℕ) :
    IsPairMatching G (canonicalPairMatching G) := (Classical.choose_spec (maxMatchSize_mem G)).1

/-- Length of `canonicalPairMatching G` equals `maxMatchSize G`. -/
theorem length_canonicalPairMatching {n : ℕ} (G : Graph (Fin n) ℕ) :
    (canonicalPairMatching G).length = maxMatchSize G :=
  (Classical.choose_spec (maxMatchSize_mem G)).2

/-- Every pair matching in `G` has length at most `maxMatchSize G`. -/
theorem le_maxMatchSize_of_isPairMatching {n : ℕ} {G : Graph (Fin n) ℕ}
    {pairs : List (Fin n × Fin n)} (hp : IsPairMatching G pairs) :
    pairs.length ≤ maxMatchSize G :=
  le_csSup (bddAbove_matchSizes G) ⟨pairs, hp, rfl⟩

/-- `maxMatchSize G ≤ n / 2` for every `G : Graph (Fin n) ℕ`. -/
theorem maxMatchSize_le_div_two {n : ℕ} (G : Graph (Fin n) ℕ) : maxMatchSize G ≤ n / 2 :=
  length_canonicalPairMatching G ▸ (isPairMatching_canonicalPairMatching G).length_le_div_two

/-- Monotonicity of `maxMatchSize` along `G ≤ H`. -/
theorem maxMatchSize_mono {n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤ H) :
    maxMatchSize G ≤ maxMatchSize H :=
  length_canonicalPairMatching G ▸
    le_maxMatchSize_of_isPairMatching ((isPairMatching_canonicalPairMatching G).mono hGH)

/-- `hasMatchingSizeGe s G` holds iff `s ≤ maxMatchSize G`. -/
theorem hasMatchingSizeGe_iff_le_maxMatchSize {s n : ℕ} (G : Graph (Fin n) ℕ) :
    hasMatchingSizeGe s G ↔ s ≤ maxMatchSize G := by
  rw [hasMatchingSizeGe_iff_exists_isPairMatching]
  exact ⟨fun ⟨_, hp, hs⟩ ↦ hs.trans (le_maxMatchSize_of_isPairMatching hp),
    fun hs ↦ ⟨canonicalPairMatching G, isPairMatching_canonicalPairMatching G,
      hs.trans_eq (length_canonicalPairMatching G).symm⟩⟩

end PartialMatchings

/-! ### Section 2: Unsaturated Vertices and 3-Edge Star-Arming Combinatorics -/

section AugmentationCore

/-- List of vertices in `Fin n` not matched by `pairs`. -/
def unsatVertices {n : ℕ} (pairs : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v ↦ !decide (v ∈ pairVertices pairs)

/-- Explicit unfolding equation for `unsatVertices`. -/
theorem unsatVertices_def {n : ℕ} (pairs : List (Fin n × Fin n)) :
    unsatVertices pairs = (List.finRange n).filter fun v ↦ !decide (v ∈ pairVertices pairs) :=
  (rfl)

/-- `unsatVertices pairs` is duplicate-free. -/
theorem nodup_unsatVertices {n : ℕ} (pairs : List (Fin n × Fin n)) :
    (unsatVertices pairs).Nodup := (List.nodup_finRange n).filter _

/-- Membership characterization for `unsatVertices pairs`. -/
theorem mem_unsatVertices_iff {n : ℕ} (pairs : List (Fin n × Fin n)) (v : Fin n) :
    v ∈ unsatVertices pairs ↔ v ∉ pairVertices pairs := by simp [unsatVertices]

/-- Length of `unsatVertices pairs` equals `n - 2 * pairs.length` when `pairVertices pairs` is
duplicate-free. -/
theorem length_unsatVertices {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) : (unsatVertices pairs).length = n - 2 * pairs.length := by
  rw [← List.toFinset_card_of_nodup (nodup_unsatVertices pairs)]
  have hcompl : (unsatVertices pairs).toFinset = (pairVertices pairs).toFinsetᶜ := by
    ext v; simp [mem_unsatVertices_iff]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hnd,
    length_pairVertices]

/-- Appending a single new edge `(u, v)` between distinct unsaturated vertices extends a pair
matching. -/
theorem isPairMatching_append_singleton {n : ℕ} {G H : Graph (Fin n) ℕ}
    {pairs : List (Fin n × Fin n)} (hp : IsPairMatching G pairs) (hGH : G ≤ H)
    {u v : Fin n} (hu : u ∉ pairVertices pairs) (hv : v ∉ pairVertices pairs) (huv : u ≠ v)
    (hlink : ∃ e : ℕ, H.IsLink e u v) : IsPairMatching H (pairs ++ [(u, v)]) := by
  have hperm : (pairVertices (pairs ++ [(u, v)])).Perm (u :: v :: pairVertices pairs) := by
    rw [List.perm_iff_count]; intro a
    simp only [pairVertices, List.map_append, List.map_singleton, List.count_append,
      List.count_cons, List.count_nil]; omega
  refine ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [huv, hu],
    List.nodup_cons.mpr ⟨hv, hp.1⟩⟩), fun p hp_mem ↦ ?_⟩
  rw [List.mem_append, List.mem_singleton] at hp_mem
  rcases hp_mem with hp₀ | rfl
  · obtain ⟨e, he⟩ := hp.2 p hp₀; exact ⟨e, he.mono hGH⟩
  · exact hlink

/-- Selected green endpoint of an oriented pair `(idx, b)`. -/
def greenV {n : ℕ} (pairs : List (Fin n × Fin n)) (eb : Fin pairs.length × Bool) : Fin n :=
  if eb.2 then pairs[eb.1.1].1 else pairs[eb.1.1].2

/-- Explicit unfolding equation for `greenV`. -/
theorem greenV_def {n : ℕ} (pairs : List (Fin n × Fin n)) (eb : Fin pairs.length × Bool) :
    greenV pairs eb = if eb.2 then pairs[eb.1.1].1 else pairs[eb.1.1].2 := (rfl)

/-- Selected red endpoint (opposite mate of `greenV`) of an oriented pair `(idx, b)`. -/
def redV {n : ℕ} (pairs : List (Fin n × Fin n)) (eb : Fin pairs.length × Bool) : Fin n :=
  if eb.2 then pairs[eb.1.1].2 else pairs[eb.1.1].1

/-- Explicit unfolding equation for `redV`. -/
theorem redV_def {n : ℕ} (pairs : List (Fin n × Fin n)) (eb : Fin pairs.length × Bool) :
    redV pairs eb = if eb.2 then pairs[eb.1.1].2 else pairs[eb.1.1].1 := (rfl)

/-- Replace pair `k` of `cur` by two edges along a length-3 augmenting path through `z₁` and
`z₂`. -/
def augmentOne {n : ℕ} (cur : List (Fin n × Fin n)) (k : ℕ) (_hk : k < cur.length)
    (b : Bool) (z₁ z₂ : Fin n) : List (Fin n × Fin n) :=
  (cur.set k (z₁, if b then cur[k].1 else cur[k].2)) ++ [(if b then cur[k].2 else cur[k].1, z₂)]

/-- Augmenting along a 3-edge path preserves `IsPairMatching`, adds `1` to length, adds `{z₁, z₂}`
to matched vertices, and leaves all other pairs unchanged. -/
theorem isPairMatching_augmentOne {n : ℕ} {G : Graph (Fin n) ℕ}
    {cur : List (Fin n × Fin n)} (hcur : IsPairMatching G cur) (k : ℕ) (hk : k < cur.length)
    (b : Bool) {z₁ z₂ : Fin n} (hz12 : z₁ ≠ z₂) (hz1 : z₁ ∉ pairVertices cur)
    (hz2 : z₂ ∉ pairVertices cur)
    (hl1 : ∃ e : ℕ, G.IsLink e z₁ (if b then cur[k].1 else cur[k].2))
    (hl2 : ∃ e : ℕ, G.IsLink e (if b then cur[k].2 else cur[k].1) z₂) :
    IsPairMatching G (augmentOne cur k hk b z₁ z₂) ∧
      (augmentOne cur k hk b z₁ z₂).length = cur.length + 1 ∧
      (∀ x, x ∈ pairVertices (augmentOne cur k hk b z₁ z₂) ↔
        x = z₁ ∨ x = z₂ ∨ x ∈ pairVertices cur) ∧
      (∀ (j : ℕ) (hj : j < cur.length), j ≠ k →
        (augmentOne cur k hk b z₁ z₂)[j]'(by dsimp only [augmentOne]; simp; omega) = cur[j]) := by
  have hperm :
      (pairVertices (augmentOne cur k hk b z₁ z₂)).Perm (z₁ :: z₂ :: pairVertices cur) := by
    have hsplit : cur = cur.take k ++ cur[k] :: cur.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k cur, List.drop_eq_getElem_cons hk]
    have hset : cur.set k (z₁, if b then cur[k].1 else cur[k].2) =
        cur.take k ++ (z₁, if b then cur[k].1 else cur[k].2) :: cur.drop (k + 1) := by
      rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [List.perm_iff_count]; intro a; dsimp only [augmentOne]; rw [hset]; conv_rhs => rw [hsplit]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pairVertices,
      List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons,
      List.count_nil] <;> omega
  refine ⟨⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [hz12, hz1],
      List.nodup_cons.mpr ⟨hz2, hcur.1⟩⟩), fun p hp_mem ↦ ?_⟩,
    by simp [augmentOne], fun x ↦ by rw [hperm.mem_iff]; simp, fun j hj hjk ↦ ?_⟩
  · dsimp only [augmentOne] at hp_mem
    rw [List.mem_append, List.mem_singleton] at hp_mem
    rcases hp_mem with hset_mem | rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hset_mem; rw [List.length_set] at hj
      by_cases hjk : j = k
      · subst hjk; rw [List.getElem_set_self]; exact hl1
      · rw [List.getElem_set_ne (Ne.symm hjk)]; exact hcur.2 _ (List.getElem_mem _)
    · exact hl2
  · have hj_set : j < (cur.set k (z₁, if b then cur[k].1 else cur[k].2)).length := by simp [hj]
    simp only [augmentOne, List.getElem_append_left hj_set, List.getElem_set_ne hjk.symm]

/-- Find an unused pair index in `pairs` containing vertex `u`, returning its orientation. -/
def findUnusedPair {n : ℕ} (pairs : List (Fin n × Fin n))
    (acc : List (Fin pairs.length × Bool)) (u : Fin n) : Option (Fin pairs.length × Bool) :=
  ((List.finRange pairs.length).find? fun idx ↦
    !decide (idx ∈ acc.map Prod.fst) && decide (pairs[idx.1].1 = u ∨ pairs[idx.1].2 = u)).map
    fun idx ↦ (idx, decide (pairs[idx.1].1 = u))

/-- Specification of `findUnusedPair`: a `some eb` result is unused in `acc` with `greenV = u`. -/
theorem findUnusedPair_some_spec {n : ℕ} {pairs : List (Fin n × Fin n)}
    {acc : List (Fin pairs.length × Bool)} {u : Fin n} {eb : Fin pairs.length × Bool}
    (h : findUnusedPair pairs acc u = some eb) :
    eb.1 ∉ acc.map Prod.fst ∧ greenV pairs eb = u := by
  rw [findUnusedPair, Option.map_eq_some_iff] at h; obtain ⟨idx, hfind, rfl⟩ := h
  have hp := List.find?_some hfind
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hp
  refine ⟨hp.1, ?_⟩; rw [greenV]; split_ifs with h1
  · exact decide_eq_true_eq.mp h1
  · exact hp.2.resolve_left (by simpa using h1)

/-- Finset of all vertices belonging to pairs not yet present in `acc`. -/
def unusedPairVerticesFinset {n : ℕ} (pairs : List (Fin n × Fin n))
    (acc : List (Fin pairs.length × Bool)) : Finset (Fin n) :=
  (Finset.univ.filter fun idx : Fin pairs.length ↦ idx ∉ acc.map Prod.fst).biUnion
    fun idx ↦ {pairs[idx.1].1, pairs[idx.1].2}

/-- Membership in `unusedPairVerticesFinset pairs acc` ensures `findUnusedPair` succeeds. -/
theorem findUnusedPair_isSome_of_mem {n : ℕ} {pairs : List (Fin n × Fin n)}
    {acc : List (Fin pairs.length × Bool)} {u : Fin n}
    (hu : u ∈ unusedPairVerticesFinset pairs acc) : (findUnusedPair pairs acc u).isSome := by
  rw [unusedPairVerticesFinset, Finset.mem_biUnion] at hu; obtain ⟨idx, hidx, hu_pair⟩ := hu
  have hnot : idx ∉ acc.map Prod.fst := (Finset.mem_filter.mp hidx).2
  have hor : pairs[idx.1].1 = u ∨ pairs[idx.1].2 = u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_pair
    exact hu_pair.imp Eq.symm Eq.symm
  rw [findUnusedPair, Option.isSome_map, List.find?_isSome]
  exact ⟨idx, List.mem_finRange idx, by simp [hnot, hor]⟩

/-- Exact cardinality `2 * (pairs.length - acc.length)` of `unusedPairVerticesFinset`. -/
theorem card_unusedPairVerticesFinset {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) (acc : List (Fin pairs.length × Bool))
    (hacc_nd : (acc.map Prod.fst).Nodup) :
    (unusedPairVerticesFinset pairs acc).card = 2 * (pairs.length - acc.length) := by
  rw [unusedPairVerticesFinset, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun idx _ ↦ Finset.card_pair (pairVertices_fst_ne_snd hnd idx),
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hc : (Finset.univ.filter fun idx : Fin pairs.length ↦ idx ∉ acc.map Prod.fst) =
        (acc.map Prod.fst).toFinsetᶜ := by ext idx; simp
    rw [hc, Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hacc_nd,
      List.length_map]
  · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hxi hxj; simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    exact hij (pairVertices_disjoint_indices hnd hxi hxj)

/-- Single step of the Phase-1 star-arming accumulator along slice edges. -/
def armStep {n s : ℕ} (pairs : List (Fin n × Fin n)) (y₁ : Fin s → Fin n)
    (hs : 0 < s) (q : ℕ) (acc : List (Fin pairs.length × Bool)) (uv : Fin n × Fin n) :
    List (Fin pairs.length × Bool) :=
  if acc.length < s * q then
    match findUnusedPair pairs acc uv.1 with
    | some eb => if uv.2 = y₁ ⟨acc.length % s, Nat.mod_lt _ hs⟩ then acc ++ [eb] else acc
    | none => acc
  else acc

/-- Explicit unfolding equation for `armStep`. -/
theorem armStep_def {n s : ℕ} (pairs : List (Fin n × Fin n)) (y₁ : Fin s → Fin n)
    (hs : 0 < s) (q : ℕ) (acc : List (Fin pairs.length × Bool)) (uv : Fin n × Fin n) :
    armStep pairs y₁ hs q acc uv =
      if acc.length < s * q then
        match findUnusedPair pairs acc uv.1 with
        | some eb => if uv.2 = y₁ ⟨acc.length % s, Nat.mod_lt _ hs⟩ then acc ++ [eb] else acc
        | none => acc
      else acc := (rfl)

/-- Accumulated list of armed pairs over a round slice `slice₁`. -/
def armedList {n s : ℕ} (pairs : List (Fin n × Fin n)) (y₁ : Fin s → Fin n)
    (hs : 0 < s) (q : ℕ) (slice₁ : List (Fin n × Fin n)) : List (Fin pairs.length × Bool) :=
  slice₁.foldl (armStep pairs y₁ hs q) []

/-- `armedList` on the empty slice is empty. -/
@[simp]
theorem armedList_nil {n s : ℕ} (pairs : List (Fin n × Fin n)) (y₁ : Fin s → Fin n)
    (hs : 0 < s) (q : ℕ) : armedList pairs y₁ hs q [] = [] := (rfl)

/-- Appending one edge `uv` to `slice₁` updates `armedList` via `armStep`. -/
theorem armedList_append_singleton {n s : ℕ} (pairs : List (Fin n × Fin n))
    (y₁ : Fin s → Fin n) (hs : 0 < s) (q : ℕ) (sl : List (Fin n × Fin n)) (uv : Fin n × Fin n) :
    armedList pairs y₁ hs q (sl ++ [uv]) =
      armStep pairs y₁ hs q (armedList pairs y₁ hs q sl) uv := by
  simp [armedList]

/-- `armStep` never decreases the length of the accumulator. -/
theorem le_length_armStep {n s : ℕ} (pairs : List (Fin n × Fin n)) (y₁ : Fin s → Fin n)
    (hs : 0 < s) (q : ℕ) (acc : List (Fin pairs.length × Bool)) (uv : Fin n × Fin n) :
    acc.length ≤ (armStep pairs y₁ hs q acc uv).length := by
  dsimp only [armStep]
  by_cases hlt : acc.length < s * q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    cases findUnusedPair pairs acc uv.1 with
    | none => exact le_rfl
    | some _ => dsimp only; split_ifs <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

/-- `armStep` increases the accumulator length by `1` when active and `uv` hits an unused pair. -/
theorem length_armStep_eq_add_one {n s : ℕ} {pairs : List (Fin n × Fin n)} {y₁ : Fin s → Fin n}
    {hs : 0 < s} {q : ℕ} {acc : List (Fin pairs.length × Bool)} {uv : Fin n × Fin n}
    {eb : Fin pairs.length × Bool} (hlt : acc.length < s * q)
    (hfind : findUnusedPair pairs acc uv.1 = some eb)
    (hv : uv.2 = y₁ ⟨acc.length % s, Nat.mod_lt _ hs⟩) :
    (armStep pairs y₁ hs q acc uv).length = acc.length + 1 := by
  dsimp only [armStep]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hfind]
  dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]; simp

/-- Invariant of `armedList`: bounded length, distinct pair indices, and every armed edge lies in
`slice₁`. -/
theorem armedList_invariant {n s : ℕ} (pairs : List (Fin n × Fin n))
    (y₁ : Fin s → Fin n) (hs : 0 < s) (q : ℕ) :
    ∀ slice₁ : List (Fin n × Fin n),
      let acc := armedList pairs y₁ hs q slice₁
      acc.length ≤ s * q ∧ (acc.map Prod.fst).Nodup ∧
        ∀ (k : ℕ) (hk : k < acc.length),
          (greenV pairs acc[k], y₁ ⟨k % s, Nat.mod_lt _ hs⟩) ∈ slice₁ := by
  intro slice₁; induction slice₁ using List.reverseRecOn with
  | nil => simp [armedList]
  | append_singleton sl uv ih =>
    dsimp only at ih ⊢
    rw [armedList_append_singleton]
    set acc := armedList pairs y₁ hs q sl
    have hsub : ∀ p ∈ sl, p ∈ sl ++ [uv] := fun _ hp ↦ List.mem_append_left _ hp
    dsimp only [armStep]
    by_cases hlt : acc.length < s * q
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      cases hfind : findUnusedPair pairs acc uv.1 with
      | none => exact ⟨ih.1, ih.2.1, fun k hk ↦ hsub _ (ih.2.2 k hk)⟩
      | some eb =>
        dsimp only
        by_cases hv : uv.2 = y₁ ⟨acc.length % s, Nat.mod_lt _ hs⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
          obtain ⟨hnot, hgreen⟩ := findUnusedPair_some_spec hfind
          refine ⟨by simp; omega, ?_, fun k hk ↦ ?_⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            exact ⟨ih.2.1, List.nodup_singleton _, fun x hx y hy ↦ by
              rw [List.mem_singleton] at hy; exact fun heq ↦ hnot (hy ▸ heq ▸ hx)⟩
          · rw [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
            · rw [List.getElem_append_left hk']; exact hsub _ (ih.2.2 k hk')
            · simp only [List.getElem_append_right (le_refl acc.length), Nat.sub_self,
                List.getElem_singleton, hgreen, ← hv, List.mem_append, List.mem_singleton, or_true]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
          exact ⟨ih.1, ih.2.1, fun k hk ↦ hsub _ (ih.2.2 k hk)⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact ⟨ih.1, ih.2.1, fun k hk ↦ hsub _ (ih.2.2 k hk)⟩

/-- Find an index `(i, j)` whose red vertex equals `u` and whose star center `i` has not yet been
augmented in `aug`. -/
def findUnaugRed {n s q : ℕ} (rMap : Fin s × Fin q → Fin n)
    (aug : List (Fin s × Fin q)) (u : Fin n) : Option (Fin s × Fin q) :=
  ((List.finRange s).flatMap fun i ↦ (List.finRange q).map fun j ↦ (i, j)).find? fun ij ↦
    !decide (ij.1 ∈ aug.map Prod.fst) && decide (rMap ij = u)

/-- Specification of `findUnaugRed`: a `some ij` result has unaugmented star index and `rMap = u`.
-/
theorem findUnaugRed_some_spec {n s q : ℕ} {rMap : Fin s × Fin q → Fin n}
    {aug : List (Fin s × Fin q)} {u : Fin n} {ij : Fin s × Fin q}
    (h : findUnaugRed rMap aug u = some ij) :
    ij.1 ∉ aug.map Prod.fst ∧ rMap ij = u := by
  simpa [findUnaugRed, Bool.and_eq_true, Bool.not_eq_true'] using List.find?_some h

/-- Finset of red vertices belonging to unaugmented stars. -/
def unaugRedFinset {n s q : ℕ} (rMap : Fin s × Fin q → Fin n)
    (aug : List (Fin s × Fin q)) : Finset (Fin n) :=
  ((Finset.univ.filter fun i : Fin s ↦ i ∉ aug.map Prod.fst) ×ˢ
    (Finset.univ : Finset (Fin q))).image rMap

/-- Membership in `unaugRedFinset rMap aug` ensures `findUnaugRed` succeeds. -/
theorem findUnaugRed_isSome_of_mem {n s q : ℕ} {rMap : Fin s × Fin q → Fin n}
    {aug : List (Fin s × Fin q)} {u : Fin n} (hu : u ∈ unaugRedFinset rMap aug) :
    (findUnaugRed rMap aug u).isSome := by
  rw [unaugRedFinset, Finset.mem_image] at hu; obtain ⟨⟨i, j⟩, hij, hru⟩ := hu
  have hi_not : i ∉ aug.map Prod.fst := (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
  rw [findUnaugRed, List.find?_isSome]
  exact ⟨(i, j), List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩, by simp [hi_not, hru]⟩

/-- Exact cardinality `(s - aug.length) * q` of `unaugRedFinset` when `rMap` is injective. -/
theorem card_unaugRedFinset {n s q : ℕ} {rMap : Fin s × Fin q → Fin n}
    (hinj : Function.Injective rMap) (aug : List (Fin s × Fin q))
    (haug_nd : (aug.map Prod.fst).Nodup) :
    (unaugRedFinset rMap aug).card = (s - aug.length) * q := by
  rw [unaugRedFinset, Finset.card_image_of_injective _ hinj, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hc : (Finset.univ.filter fun i : Fin s ↦ i ∉ aug.map Prod.fst) =
      (aug.map Prod.fst).toFinsetᶜ := by ext i; simp
  rw [hc, Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup haug_nd, List.length_map]

/-- Single step of the Phase-2 red-vertex augmentation accumulator along slice edges. -/
def augStep {n s q : ℕ} (rMap : Fin s × Fin q → Fin n) (y₂ : Fin s → Fin n)
    (h : ℕ) (aug : List (Fin s × Fin q)) (uv : Fin n × Fin n) : List (Fin s × Fin q) :=
  if aug.length < h then
    match findUnaugRed rMap aug uv.1 with
    | some ij => if uv.2 = y₂ ij.1 then aug ++ [ij] else aug
    | none => aug
  else aug

/-- Explicit unfolding equation for `augStep`. -/
theorem augStep_def {n s q : ℕ} (rMap : Fin s × Fin q → Fin n) (y₂ : Fin s → Fin n)
    (h : ℕ) (aug : List (Fin s × Fin q)) (uv : Fin n × Fin n) :
    augStep rMap y₂ h aug uv =
      if aug.length < h then
        match findUnaugRed rMap aug uv.1 with
        | some ij => if uv.2 = y₂ ij.1 then aug ++ [ij] else aug
        | none => aug
      else aug := (rfl)

/-- Accumulated list of augmented stars over a round slice `slice₂`. -/
def augList {n s q : ℕ} (rMap : Fin s × Fin q → Fin n) (y₂ : Fin s → Fin n)
    (h : ℕ) (slice₂ : List (Fin n × Fin n)) : List (Fin s × Fin q) :=
  slice₂.foldl (augStep rMap y₂ h) []

/-- `augList` on the empty slice is empty. -/
@[simp]
theorem augList_nil {n s q : ℕ} (rMap : Fin s × Fin q → Fin n) (y₂ : Fin s → Fin n) (h : ℕ) :
    augList rMap y₂ h [] = [] := (rfl)

/-- Appending one edge `uv` to `slice₂` updates `augList` via `augStep`. -/
theorem augList_append_singleton {n s q : ℕ} (rMap : Fin s × Fin q → Fin n)
    (y₂ : Fin s → Fin n) (h : ℕ) (sl : List (Fin n × Fin n)) (uv : Fin n × Fin n) :
    augList rMap y₂ h (sl ++ [uv]) = augStep rMap y₂ h (augList rMap y₂ h sl) uv := by
  simp [augList]

/-- `augStep` never decreases the length of the accumulator. -/
theorem le_length_augStep {n s q : ℕ} (rMap : Fin s × Fin q → Fin n) (y₂ : Fin s → Fin n)
    (h : ℕ) (aug : List (Fin s × Fin q)) (uv : Fin n × Fin n) :
    aug.length ≤ (augStep rMap y₂ h aug uv).length := by
  dsimp only [augStep]
  by_cases hlt : aug.length < h
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hlt h0]
    cases findUnaugRed rMap aug uv.1 with
    | none => exact le_rfl
    | some _ => dsimp only; split_ifs <;> simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hlt]

/-- `augStep` increases the accumulator length by `1` when active and `uv` completes a 3-edge
augmenting path. -/
theorem length_augStep_eq_add_one {n s q : ℕ} {rMap : Fin s × Fin q → Fin n}
    {y₂ : Fin s → Fin n} {h : ℕ} {aug : List (Fin s × Fin q)} {uv : Fin n × Fin n}
    {ij : Fin s × Fin q} (hlt : aug.length < h)
    (hfind : findUnaugRed rMap aug uv.1 = some ij) (hv : uv.2 = y₂ ij.1) :
    (augStep rMap y₂ h aug uv).length = aug.length + 1 := by
  dsimp only [augStep]
  rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hlt h0, hfind]
  dsimp only; rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hv h0]; simp

/-- Invariant of `augList`: bounded length, distinct star indices, and every closing edge lies in
`slice₂`. -/
theorem augList_invariant {n s q : ℕ} (rMap : Fin s × Fin q → Fin n)
    (y₂ : Fin s → Fin n) (h : ℕ) :
    ∀ slice₂ : List (Fin n × Fin n),
      let aug := augList rMap y₂ h slice₂
      aug.length ≤ h ∧ (aug.map Prod.fst).Nodup ∧
        ∀ ij ∈ aug, (rMap ij, y₂ ij.1) ∈ slice₂ := by
  intro slice₂; induction slice₂ using List.reverseRecOn with
  | nil => simp [augList]
  | append_singleton sl uv ih =>
    dsimp only at ih ⊢
    rw [augList_append_singleton]
    set aug := augList rMap y₂ h sl
    have hsub : ∀ p ∈ sl, p ∈ sl ++ [uv] := fun _ hp ↦ List.mem_append_left _ hp
    dsimp only [augStep]
    by_cases hlt : aug.length < h
    · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hlt h0]
      cases hfind : findUnaugRed rMap aug uv.1 with
      | none => exact ⟨ih.1, ih.2.1, fun ij hij ↦ hsub _ (ih.2.2 ij hij)⟩
      | some ij₀ =>
        dsimp only
        by_cases hv : uv.2 = y₂ ij₀.1
        · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hv h0]
          have hsp := findUnaugRed_some_spec hfind
          refine ⟨by simp; omega, ?_, fun ij hij ↦ ?_⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            exact ⟨ih.2.1, List.nodup_singleton _, fun x hx y hy ↦ by
              rw [List.mem_singleton] at hy; exact fun heq ↦ hsp.1 (hy ▸ heq ▸ hx)⟩
          · rw [List.mem_append, List.mem_singleton] at hij
            rcases hij with hij₀ | rfl
            · exact hsub _ (ih.2.2 ij hij₀)
            · simp [hsp.2, ← hv]
        · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hv]
          exact ⟨ih.1, ih.2.1, fun ij hij ↦ hsub _ (ih.2.2 ij hij)⟩
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hlt]
      exact ⟨ih.1, ih.2.1, fun ij hij ↦ hsub _ (ih.2.2 ij hij)⟩

/-- Combining armed pairs and red-closing edges produces a pair matching in `G₂` larger by
`aug.length`. -/
theorem exists_augmented_pairMatching {n s q : ℕ} {G₀ G₂ : Graph (Fin n) ℕ}
    (hG₀₂ : G₀ ≤ G₂) {pairs : List (Fin n × Fin n)} (hp : IsPairMatching G₀ pairs)
    {y₁ y₂ : Fin s → Fin n}
    (hy_disj : ∀ i : Fin s, y₁ i ∉ pairVertices pairs ∧ y₂ i ∉ pairVertices pairs ∧ y₁ i ≠ y₂ i)
    (hy_inj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
      y₁ i₁ ≠ y₁ i₂ ∧ y₁ i₁ ≠ y₂ i₂ ∧ y₂ i₁ ≠ y₁ i₂ ∧ y₂ i₁ ≠ y₂ i₂)
    (ebMap : Fin s × Fin q → Fin pairs.length × Bool)
    (heb_inj : Function.Injective (Prod.fst ∘ ebMap))
    (harm_link : ∀ ij : Fin s × Fin q, ∃ e : ℕ, G₂.IsLink e (greenV pairs (ebMap ij)) (y₁ ij.1))
    (aug : List (Fin s × Fin q)) (haug_nd : (aug.map Prod.fst).Nodup)
    (haug_link : ∀ ij ∈ aug, ∃ e : ℕ, G₂.IsLink e (redV pairs (ebMap ij)) (y₂ ij.1)) :
    ∃ pairs' : List (Fin n × Fin n),
      IsPairMatching G₂ pairs' ∧ pairs'.length = pairs.length + aug.length := by
  suffices hrec : ∀ L : List (Fin s × Fin q), (L.map Prod.fst).Nodup →
      (∀ ij ∈ L, ∃ e : ℕ, G₂.IsLink e (redV pairs (ebMap ij)) (y₂ ij.1)) →
      ∃ cur : List (Fin n × Fin n),
        IsPairMatching G₂ cur ∧ cur.length = pairs.length + L.length ∧
        (∀ x, x ∈ pairVertices cur ↔
          x ∈ pairVertices pairs ∨ ∃ ij ∈ L, x = y₁ ij.1 ∨ x = y₂ ij.1) ∧
        (∀ (k : ℕ) (hk : k < pairs.length), (∀ ij ∈ L, (ebMap ij).1.1 ≠ k) →
          cur[k]? = some pairs[k]) by
    obtain ⟨cur, hcur, hlen, _, _⟩ := hrec aug haug_nd haug_link; exact ⟨cur, hcur, hlen⟩
  intro L; induction L with
  | nil =>
    intro _ _
    exact ⟨pairs, hp.mono hG₀₂, by simp, fun _ ↦ by simp,
      fun k hk _ ↦ List.getElem?_eq_getElem hk⟩
  | cons ij rest ih =>
    intro hnd hlink; rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨cur, hcur, hlen, hmem, hkeep⟩ := ih hnd.2 fun x hx ↦ hlink x (List.mem_cons_of_mem _ hx)
    let k := (ebMap ij).1.1; have hk_cur : k < cur.length := by have := (ebMap ij).1.2; omega
    have hcur_k : cur[k] = pairs[k] := Option.some.inj
      ((List.getElem?_eq_getElem hk_cur).symm.trans
        (hkeep k (ebMap ij).1.2 fun ij' hij' heq ↦
          hnd.1 ((congrArg Prod.fst (heb_inj (Fin.ext heq))) ▸ List.mem_map_of_mem hij')))
    have hy1_not : y₁ ij.1 ∉ pairVertices cur := by
      rw [hmem]; rintro (h0 | ⟨ij', hij', h1 | h2⟩)
      · exact (hy_disj ij.1).1 h0
      · exact (hy_inj ij.1 ij'.1 fun h ↦ hnd.1 (h ▸ List.mem_map_of_mem hij')).1 h1
      · exact (hy_inj ij.1 ij'.1 fun h ↦ hnd.1 (h ▸ List.mem_map_of_mem hij')).2.1 h2
    have hy2_not : y₂ ij.1 ∉ pairVertices cur := by
      rw [hmem]; rintro (h0 | ⟨ij', hij', h1 | h2⟩)
      · exact (hy_disj ij.1).2.1 h0
      · exact (hy_inj ij.1 ij'.1 fun h ↦ hnd.1 (h ▸ List.mem_map_of_mem hij')).2.2.1 h1
      · exact (hy_inj ij.1 ij'.1 fun h ↦ hnd.1 (h ▸ List.mem_map_of_mem hij')).2.2.2 h2
    obtain ⟨e₁, he₁⟩ := harm_link ij; obtain ⟨e₂, he₂⟩ := hlink ij List.mem_cons_self
    obtain ⟨ha1, hlen1, hmem1, hget1⟩ := isPairMatching_augmentOne hcur k hk_cur (ebMap ij).2
      (hy_disj ij.1).2.2 hy1_not hy2_not
      (by rw [hcur_k]; exact ⟨e₁, he₁.symm⟩) (by rw [hcur_k]; exact ⟨e₂, he₂⟩)
    refine ⟨_, ha1, by rw [hlen1, hlen]; simp; omega, fun x ↦ ?_, fun j hj hjunmod ↦ ?_⟩
    · rw [hmem1, hmem]; simp only [List.mem_cons]
      constructor
      · rintro (rfl | rfl | h0 | ⟨ij', hij', h12⟩)
        · exact Or.inr ⟨ij, Or.inl rfl, Or.inl rfl⟩
        · exact Or.inr ⟨ij, Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl h0
        · exact Or.inr ⟨ij', Or.inr hij', h12⟩
      · rintro (h0 | ⟨ij', rfl | hij', h12⟩)
        · exact Or.inr (Or.inr (Or.inl h0))
        · rcases h12 with rfl | rfl <;> simp
        · exact Or.inr (Or.inr (Or.inr ⟨ij', hij', h12⟩))
    · have hj_cur : j < cur.length := by omega
      have hj_aug : j < (augmentOne cur k hk_cur (ebMap ij).2 (y₁ ij.1) (y₂ ij.1)).length := by
        rw [hlen1]; omega
      rw [List.getElem?_eq_getElem hj_aug,
        hget1 j hj_cur (fun hjk ↦ hjunmod ij List.mem_cons_self hjk.symm),
        ← List.getElem?_eq_getElem hj_cur]
      exact hkeep j hj fun ij' hij' ↦ hjunmod ij' (List.mem_cons_of_mem _ hij')

end AugmentationCore

end Papers.arxiv_2302_13330

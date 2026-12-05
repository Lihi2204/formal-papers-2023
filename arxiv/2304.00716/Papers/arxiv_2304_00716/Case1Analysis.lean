module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenL3
public import Papers.arxiv_2304_00716.LocalStructure
import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_00716.Case1Complete
import Papers.arxiv_2304_00716.Case1Pendant
import Papers.arxiv_2304_00716.CaseHelpers
import Papers.arxiv_2304_00716.ExtremalBounds
import Papers.arxiv_2304_00716.ExtremalPoly

/-!
# Section 4, Case 1 Classification for Spectral Extremal Graphs

This module completes the Case 1 classification in Section 4 of `arXiv:2304.00716v2`: when every
vertex of $H = \mathrm{nonIsolatedInduce}\; G$ outside an induced $5$-cycle $f$ is adjacent to
$f$, it isolates $V_2 \ne \varnothing$, orients $S$ so $N_{4,1} = \varnothing$, resolves Subcase 1.2
($N_{1,3} \ne \varnothing \implies H \simeq_g T_m$ and $m \equiv 1 \pmod{3}$), and dispatches
Subcase 1.1 ($N_{1,3} = \varnothing$) to `case1_subcase1_complete` and `case1_subcase1_pendant`.

## Source correspondence

* Section 4, Case 1 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 1154–1315):
  `case1_classification`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

/-- When every vertex of `H = nonIsolatedInduce G` outside an induced `5`-cycle `f` is adjacent to
`f`, `H` is isomorphic to `Y_m`, `T_m`, or `L_m` according to `m % 3`. -/
theorem case1_classification {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G)
    (f : SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G)
    (hcase1 : ∀ v : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ v) →
      ∃ i : Fin 5, (nonIsolatedInduce G).Adj v (f i)) :
    (m % 3 = 0 → Nonempty (nonIsolatedInduce G ≃g graphYm m)) ∧
      (m % 3 = 1 → Nonempty (nonIsolatedInduce G ≃g graphTm m)) ∧
      (m % 3 = 2 → Nonempty (nonIsolatedInduce G ≃g graphLm m)) := by
  classical
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hcf, _, hm_eq⟩
  obtain ⟨hH1, hH2, hH3⟩ := lem_H123 hm_even hm hH_ext
  obtain ⟨hT1, hT2, hT3, hT4⟩ := lem_T1234 hm_even hm hH_ext
  obtain ⟨hL1, hL2, hL3, hL4⟩ := lem_L1234 hm_even hm hH_ext
  have hpendant_le3 : ∀ (f' : SimpleGraph.cycleGraph 5 ↪g H) (k : Fin 5)
      (Z : Finset (nonIsolatedSet G)),
      (∀ z ∈ Z, (∀ i : Fin 5, f' i ≠ z) ∧ ∀ i : Fin 5, H.Adj z (f' i) ↔ i = k) →
      Z.card ≤ 3 := fun f' k Z hZ ↦ by
    by_contra! hZ4
    obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ Z.card by omega)
    let e4 := (Finset.equivFinOfCardEq hS4_card).symm
    obtain ⟨f'', hf''⟩ := c5_shift_emb f' k
    exact not_H1_of_four_pendants hH1 hcf f''
      (fun r i ↦ by rw [hf'']; exact (hZ _ (hS4_sub (e4 r).2)).1 _)
      (fun a b h ↦ e4.injective (Subtype.ext h))
      (fun r i ↦ by
        rw [hf'', (hZ _ (hS4_sub (e4 r).2)).2]
        exact ⟨fun h ↦ by simpa using congrArg (· - k) h, fun h ↦ by simp [h]⟩)
  have hV1_indep : ∀ (f' : SimpleGraph.cycleGraph 5 ↪g H) {x y : nonIsolatedSet G}
      {kx ky : Fin 5}, (∀ i : Fin 5, f' i ≠ x) → (∀ i : Fin 5, f' i ≠ y) →
      (∀ i : Fin 5, H.Adj x (f' i) ↔ i = kx) → (∀ i : Fin 5, H.Adj y (f' i) ↔ i = ky) →
      ¬ H.Adj x y := fun f' {x y kx ky} hx hy hxS hyS hadj ↦ by
    obtain ⟨f'', hf''⟩ := c5_shift_emb f' kx
    have hxS' : ∀ i : Fin 5, H.Adj x (f'' i) ↔ i = 0 := fun i ↦ by
      rw [hf'', hxS]; exact ⟨fun h ↦ by simpa using congrArg (· - kx) h, fun h ↦ by simp [h]⟩
    have hyS' : ∀ i : Fin 5, H.Adj y (f'' i) ↔ i = ky - kx := fun i ↦ by
      rw [hf'', hyS]
      exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h, sub_add_cancel]⟩
    have hx' : ∀ i, f'' i ≠ x := fun i ↦ by rw [hf'']; exact hx _
    have hy' : ∀ i, f'' i ≠ y := fun i ↦ by rw [hf'']; exact hy _
    generalize ky - kx = d at hyS'
    fin_cases d
    · exact not_tri hcf ((hxS' 0).mpr rfl) ((hyS' 0).mpr rfl).symm hadj
    · exact not_T1_of_adj_pendants hT1 f'' hx' hy' hadj.ne hxS' hyS' hadj
    · exact not_T2_of_adj_pendants hT2 f'' hx' hy' hadj.ne hxS' hyS' hadj
    · obtain ⟨g, hg⟩ := c5_rev_emb f'' 0
      exact not_T2_of_adj_pendants hT2 g (fun i ↦ by rw [hg]; exact hx' _)
        (fun i ↦ by rw [hg]; exact hy' _) hadj.ne
        (fun i ↦ by rw [hg, hxS']; fin_cases i <;> decide)
        (fun i ↦ by rw [hg, hyS']; fin_cases i <;> decide) hadj
    · obtain ⟨g, hg⟩ := c5_rev_emb f'' 0
      exact not_T1_of_adj_pendants hT1 g (fun i ↦ by rw [hg]; exact hx' _)
        (fun i ↦ by rw [hg]; exact hy' _) hadj.ne
        (fun i ↦ by rw [hg, hxS']; fin_cases i <;> decide)
        (fun i ↦ by rw [hg, hyS']; fin_cases i <;> decide) hadj
  have hV2_ne : ∃ v : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ v) ∧
      ∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f (i + k)) ↔ i = 0 ∨ i = 2 := by
    by_contra hnoV2
    have hV1_all : ∀ v, (∀ i : Fin 5, f i ≠ v) →
        ∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f i) ↔ i = k := fun v hv ↦ by
      rcases c5_nbr_class hcf f (v := v) with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨i, hi⟩ := hcase1 v hv; exact absurd hi (h0 i)
      · exact ⟨k, fun i ↦ by have := hk (i - k); simpa [sub_eq_zero] using this⟩
      · exact absurd ⟨v, hv, k, hk⟩ hnoV2
    have hdeg_le : ∀ v : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ v) → H.degree v ≤ 1 := fun v hv ↦ by
      obtain ⟨kv, hkv⟩ := hV1_all v hv
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : H.neighborFinset v ⊆ {f kv} := fun w hw ↦ by
        rw [Finset.mem_singleton]; rw [H.mem_neighborFinset] at hw
        by_cases hwS : ∃ i : Fin 5, f i = w
        · obtain ⟨i, rfl⟩ := hwS; exact congrArg f ((hkv i).mp hw)
        · push Not at hwS; obtain ⟨kw, hkw⟩ := hV1_all w hwS
          exact absurd hw (hV1_indep f hv hwS hkv hkw)
      exact (Finset.card_le_card hsub).trans (by simp)
    let Pk : Fin 5 → Finset (nonIsolatedSet G) := fun k ↦
      Finset.univ.filter fun z ↦ (∀ i : Fin 5, f i ≠ z) ∧ ∀ i : Fin 5, H.Adj z (f i) ↔ i = k
    have hPk_le : ∀ k : Fin 5, (Pk k).card ≤ 3 := fun k ↦
      hpendant_le3 f k (Pk k) fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hV_card : Fintype.card (nonIsolatedSet G) ≤ 20 := by
      have hcov_all : (Finset.univ : Finset (nonIsolatedSet G)) ⊆
          (Finset.univ.image f) ∪ Finset.univ.biUnion Pk := fun w _ ↦ by
        rw [Finset.mem_union]; by_cases hwS : ∃ i : Fin 5, f i = w
        · obtain ⟨i, rfl⟩ := hwS; exact .inl (Finset.mem_image_of_mem f (Finset.mem_univ i))
        · push Not at hwS; obtain ⟨k, hk⟩ := hV1_all w hwS
          exact .inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hk⟩⟩)
      calc Fintype.card (nonIsolatedSet G) = (Finset.univ : Finset (nonIsolatedSet G)).card := rfl
        _ ≤ ((Finset.univ.image f) ∪ Finset.univ.biUnion Pk).card := Finset.card_le_card hcov_all
        _ ≤ (Finset.univ.image f).card + (Finset.univ.biUnion Pk).card := Finset.card_union_le _ _
        _ ≤ 5 + ∑ k : Fin 5, (Pk k).card := by
            gcongr
            · exact Finset.card_image_le.trans (by simp)
            · exact Finset.card_biUnion_le
        _ ≤ 5 + ∑ _ : Fin 5, 3 := by gcongr with k; exact hPk_le k
        _ = 20 := by simp
    have hdeg_f : ∀ i : Fin 5, H.degree (f i) ≤ 5 := fun i ↦ by
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : H.neighborFinset (f i) ⊆ {f (i - 1), f (i + 1)} ∪ Pk i := fun w hw ↦ by
        rw [H.mem_neighborFinset] at hw; rw [Finset.mem_union]
        by_cases hwS : ∃ j : Fin 5, f j = w
        · obtain ⟨j, rfl⟩ := hwS; left
          have hadj := f.map_rel_iff.mp hw; rw [SimpleGraph.cycleGraph_adj] at hadj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hadj with h | h
          · left; exact congrArg f (by rw [← h]; abel)
          · right; exact congrArg f (by rw [← h]; abel)
        · push Not at hwS; obtain ⟨kw, hkw⟩ := hV1_all w hwS
          have hki : i = kw := (hkw i).mp hw.symm
          right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hki ▸ hkw⟩
      calc (H.neighborFinset (f i)).card ≤ ({f (i - 1), f (i + 1)} ∪ Pk i).card :=
            Finset.card_le_card hsub
        _ ≤ ({f (i - 1), f (i + 1)} : Finset _).card + (Pk i).card := Finset.card_union_le _ _
        _ ≤ 2 + 3 := by
            gcongr
            · exact Finset.card_le_two
            · exact hPk_le i
    have h2 := H.sum_degrees_eq_twice_card_edges
    have hsum_eq : ∑ w : nonIsolatedSet G, H.degree w =
        ∑ w ∈ Finset.univ.image f, H.degree w +
          ∑ w ∈ Finset.univ \ Finset.univ.image f, H.degree w := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h1 : ∑ w ∈ Finset.univ.image f, H.degree w ≤ 25 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
      calc ∑ i : Fin 5, H.degree (f i) ≤ ∑ _ : Fin 5, 5 := Finset.sum_le_sum fun i _ ↦ hdeg_f i
        _ = 25 := by simp
    have h2' : ∑ w ∈ Finset.univ \ Finset.univ.image f, H.degree w ≤ 20 := by
      calc ∑ w ∈ Finset.univ \ Finset.univ.image f, H.degree w
          ≤ ∑ _ ∈ Finset.univ \ Finset.univ.image f, 1 := Finset.sum_le_sum fun w hw ↦
            hdeg_le w (fun i h ↦ (Finset.mem_sdiff.mp hw).2
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
        _ = (Finset.univ \ Finset.univ.image f).card := by simp
        _ ≤ Fintype.card (nonIsolatedSet G) := Finset.card_le_univ _
        _ ≤ 20 := hV_card
    omega
  obtain ⟨v₀, hv₀_f, k₀, hk₀⟩ := hV2_ne
  obtain ⟨f₁, hf₁⟩ := c5_shift_emb f k₀
  have hv₀_f₁ : ∀ i : Fin 5, f₁ i ≠ v₀ := fun i ↦ by rw [hf₁]; exact hv₀_f _
  have hv₀S₁ : ∀ i : Fin 5, H.Adj v₀ (f₁ i) ↔ i = 0 ∨ i = 2 := fun i ↦ by rw [hf₁]; exact hk₀ i
  have hcase1_f₁ : ∀ v, (∀ i : Fin 5, f₁ i ≠ v) → ∃ i : Fin 5, H.Adj v (f₁ i) := fun v hv ↦ by
    obtain ⟨i, hi⟩ := hcase1 v fun i h ↦ hv (i - k₀) (by rw [hf₁, sub_add_cancel]; exact h)
    exact ⟨i - k₀, by rw [hf₁, sub_add_cancel]; exact hi⟩
  have hex_orient : ∃ f₀ : SimpleGraph.cycleGraph 5 ↪g H,
      (∀ i : Fin 5, f₀ i ≠ v₀) ∧ (∀ i : Fin 5, H.Adj v₀ (f₀ i) ↔ i = 0 ∨ i = 2) ∧
      (∀ v, (∀ i : Fin 5, f₀ i ≠ v) → ∃ i : Fin 5, H.Adj v (f₀ i)) ∧
      (∀ v, (∀ i : Fin 5, f₀ i ≠ v) → ¬ (∀ i : Fin 5, H.Adj v (f₀ i) ↔ i = 4 ∨ i = 1)) := by
    by_cases h41 : ∃ w, (∀ i : Fin 5, f₁ i ≠ w) ∧ ∀ i : Fin 5, H.Adj w (f₁ i) ↔ i = 4 ∨ i = 1
    · obtain ⟨w, hw_f, hwS⟩ := h41
      obtain ⟨f₀, hf₀⟩ := c5_rev_emb f₁ 2
      refine ⟨f₀, fun i ↦ by rw [hf₀]; exact hv₀_f₁ _,
        fun i ↦ by rw [hf₀, hv₀S₁]; fin_cases i <;> decide,
        fun v hv ↦ by
          obtain ⟨i, hi⟩ := hcase1_f₁ v fun i h ↦ hv (2 - i) (by rw [hf₀, sub_sub_cancel]; exact h)
          exact ⟨2 - i, by rw [hf₀, sub_sub_cancel]; exact hi⟩,
        fun v hv hvS ↦ ?_⟩
      have hw_f₀ : ∀ i : Fin 5, f₀ i ≠ w := fun i ↦ by rw [hf₀]; exact hw_f _
      have hwS₀ : ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = 1 ∨ i = 3 := fun i ↦ by
        rw [hf₀, hwS]; fin_cases i <;> decide
      have hwv : w ≠ v := fun h ↦ by
        subst h; exact absurd ((hvS 3).mp ((hwS₀ 3).mpr (.inr rfl))) (by decide)
      obtain ⟨g, hg⟩ := c5_rev_emb f₀ 3
      exact not_H3_of_two hH3 hcf g (fun i ↦ by rw [hg]; exact hw_f₀ _)
        (fun i ↦ by rw [hg]; exact hv _) hwv
        (fun i ↦ by rw [hg, hwS₀]; fin_cases i <;> decide)
        (fun i ↦ by rw [hg, hvS]; fin_cases i <;> decide)
    · exact ⟨f₁, hv₀_f₁, hv₀S₁, hcase1_f₁, fun v hv hvS ↦ h41 ⟨v, hv, hvS⟩⟩
  obtain ⟨f₀, hv₀_f₀, hv₀S₀, hcase1_f₀, hno41⟩ := hex_orient
  let N₀₂ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f₀ i ≠ w) ∧ ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = 0 ∨ i = 2
  let N₁₃ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f₀ i ≠ w) ∧ ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = 1 ∨ i = 3
  let Z₀ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f₀ i ≠ w) ∧ ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = 0
  let Z₁ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f₀ i ≠ w) ∧ ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = 1
  let Z₂ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f₀ i ≠ w) ∧ ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = 2
  have hv₀_N02 : v₀ ∈ N₀₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_f₀, hv₀S₀⟩
  have hpart : ∀ w : nonIsolatedSet G,
      (∃ i : Fin 5, f₀ i = w) ∨ w ∈ N₀₂ ∨ w ∈ N₁₃ ∨ w ∈ Z₀ ∨ w ∈ Z₁ ∨ w ∈ Z₂ := fun w ↦ by
    by_cases hwS : ∃ i : Fin 5, f₀ i = w
    · exact .inl hwS
    · push Not at hwS
      rcases c5_nbr_class hcf f₀ (v := w) with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨i, hi⟩ := hcase1_f₀ w hwS; exact absurd hi (h0 i)
      · have hk' : ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i = k := fun i ↦ by
          have := hk (i - k); simpa [sub_eq_zero] using this
        have hvw : v₀ ≠ w := fun h ↦ by
          subst h; have e0 := (hk' 0).mp ((hv₀S₀ 0).mpr (.inl rfl))
          have e2 := (hk' 2).mp ((hv₀S₀ 2).mpr (.inr rfl))
          exact absurd (e0.trans e2.symm) (by decide)
        fin_cases k
        · exact .inr (.inr (.inr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hk'⟩))))
        · exact .inr (.inr (.inr (.inr (.inl
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hk'⟩)))))
        · exact .inr (.inr (.inr (.inr (.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hk'⟩)))))
        · exact absurd (not_T34_of_two_one hT3 hT4 f₀ hv₀_f₀ hwS hvw hv₀S₀ hk') False.elim
        · obtain ⟨g, hg⟩ := c5_rev_emb f₀ 2
          exact absurd (not_T34_of_two_one hT3 hT4 g (fun i ↦ by rw [hg]; exact hv₀_f₀ _)
            (fun i ↦ by rw [hg]; exact hwS _) hvw
            (fun i ↦ by rw [hg, hv₀S₀]; fin_cases i <;> decide)
            (fun i ↦ by rw [hg, hk']; fin_cases i <;> decide)) False.elim
      · have hk' : ∀ i : Fin 5, H.Adj w (f₀ i) ↔ i - k = 0 ∨ i - k = 2 := fun i ↦ by
          simpa using hk (i - k)
        fin_cases k
        · exact .inr (.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwS, fun i ↦ by rw [hk']; fin_cases i <;> decide⟩))
        · exact .inr (.inr (.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwS, fun i ↦ by rw [hk']; fin_cases i <;> decide⟩)))
        · have hvw : v₀ ≠ w := fun h ↦ by
            subst h; exact absurd ((hv₀S₀ 4).mp ((hk' 4).mpr (.inr (by decide)))) (by decide)
          exact absurd (not_H3_of_two hH3 hcf f₀ hv₀_f₀ hwS hvw hv₀S₀
            (fun i ↦ by rw [hk']; fin_cases i <;> decide)) False.elim
        · have hvw : v₀ ≠ w := fun h ↦ by
            subst h; exact absurd ((hv₀S₀ 3).mp ((hk' 3).mpr (.inl (by decide)))) (by decide)
          obtain ⟨g, hg⟩ := c5_rev_emb f₀ 2
          exact absurd (not_H3_of_two hH3 hcf g (fun i ↦ by rw [hg]; exact hv₀_f₀ _)
            (fun i ↦ by rw [hg]; exact hwS _) hvw
            (fun i ↦ by rw [hg, hv₀S₀]; fin_cases i <;> decide)
            (fun i ↦ by rw [hg, hk']; fin_cases i <;> decide)) False.elim
        · exact absurd (hno41 w hwS fun i ↦ by rw [hk']; fin_cases i <;> decide) False.elim
  by_cases hN13 : N₁₃.Nonempty
  · obtain ⟨v₁, hv₁_N13⟩ := hN13
    have hv₁' := (Finset.mem_filter.mp hv₁_N13).2
    have h01 : ∀ x ∈ N₀₂, ∀ y ∈ N₁₃, H.Adj x y := fun x hx y hy ↦ by
      have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
      have hxy : x ≠ y := fun h ↦ by
        subst h; exact absurd ((hy'.2 0).mp ((hx'.2 0).mpr (.inl rfl))) (by decide)
      exact adj_of_not_H2 hH2 f₀ hx'.1 hy'.1 hxy hx'.2 hy'.2
    have hZ0_empty : Z₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      have hv1z : v₁ ≠ z := fun h ↦ by
        subst h; exact absurd ((hz'.2 1).mp ((hv₁'.2 1).mpr (.inl rfl))) (by decide)
      obtain ⟨g, hg⟩ := c5_rev_emb f₀ 3
      exact not_T34_of_two_one hT3 hT4 g (fun i ↦ by rw [hg]; exact hv₁'.1 _)
        (fun i ↦ by rw [hg]; exact hz'.1 _) hv1z
        (fun i ↦ by rw [hg, hv₁'.2]; fin_cases i <;> decide)
        (fun i ↦ by rw [hg, hz'.2]; fin_cases i <;> decide)
    have hZ1_empty : Z₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      have hv01 : H.Adj v₀ v₁ := h01 v₀ hv₀_N02 v₁ hv₁_N13
      have hv0z : v₀ ≠ z := fun h ↦ by
        subst h; exact absurd ((hz'.2 0).mp ((hv₀S₀ 0).mpr (.inl rfl))) (by decide)
      have hv1z : v₁ ≠ z := fun h ↦ by
        subst h; exact absurd ((hz'.2 3).mp ((hv₁'.2 3).mpr (.inr rfl))) (by decide)
      have hnv1z : ¬ H.Adj v₁ z := fun h ↦
        not_tri hcf ((hv₁'.2 1).mpr (.inl rfl)) ((hz'.2 1).mpr rfl).symm h
      by_cases hv0z_adj : H.Adj v₀ z
      · exact not_L3_of_adj hL3 f₀ hv₀_f₀ hv₁'.1 hz'.1 hv01.ne hv0z hv1z hv₀S₀ hv₁'.2 hv01
          hz'.2 hv0z_adj hnv1z
      · exact not_L4_of_nonadj hL4 f₀ hv₀_f₀ hv₁'.1 hz'.1 hv01.ne hv0z hv1z hv₀S₀ hv₁'.2 hv01
          hz'.2 hv0z_adj hnv1z
    have hZ2_empty : Z₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      have hv01 : H.Adj v₀ v₁ := h01 v₀ hv₀_N02 v₁ hv₁_N13
      have hv0z : v₀ ≠ z := fun h ↦ by
        subst h; exact absurd ((hz'.2 0).mp ((hv₀S₀ 0).mpr (.inl rfl))) (by decide)
      have hv1z : v₁ ≠ z := fun h ↦ by
        subst h; exact absurd ((hz'.2 1).mp ((hv₁'.2 1).mpr (.inl rfl))) (by decide)
      have hnv0z : ¬ H.Adj v₀ z := fun h ↦
        not_tri hcf ((hv₀S₀ 2).mpr (.inr rfl)) ((hz'.2 2).mpr rfl).symm h
      obtain ⟨g, hg⟩ := c5_rev_emb f₀ 3
      by_cases hv1z_adj : H.Adj v₁ z
      · exact not_L3_of_adj hL3 g (fun i ↦ by rw [hg]; exact hv₁'.1 _)
          (fun i ↦ by rw [hg]; exact hv₀_f₀ _) (fun i ↦ by rw [hg]; exact hz'.1 _)
          hv01.ne' hv1z hv0z (fun i ↦ by rw [hg, hv₁'.2]; fin_cases i <;> decide)
          (fun i ↦ by rw [hg, hv₀S₀]; fin_cases i <;> decide) hv01.symm
          (fun i ↦ by rw [hg, hz'.2]; fin_cases i <;> decide) hv1z_adj hnv0z
      · exact not_L4_of_nonadj hL4 g (fun i ↦ by rw [hg]; exact hv₁'.1 _)
          (fun i ↦ by rw [hg]; exact hv₀_f₀ _) (fun i ↦ by rw [hg]; exact hz'.1 _)
          hv01.ne' hv1z hv0z (fun i ↦ by rw [hg, hv₁'.2]; fin_cases i <;> decide)
          (fun i ↦ by rw [hg, hv₀S₀]; fin_cases i <;> decide) hv01.symm
          (fun i ↦ by rw [hg, hz'.2]; fin_cases i <;> decide) hv1z_adj hnv0z
    let a := N₀₂.card + 2; let b := N₁₃.card + 2
    have ha3 : 3 ≤ a := by have := Finset.card_pos.mpr ⟨v₀, hv₀_N02⟩; omega
    have hb3 : 3 ≤ b := by have := Finset.card_pos.mpr ⟨v₁, hv₁_N13⟩; omega
    have hiso_ab : H ≃g SimpleGraph.subdividedCompleteBipartite a b :=
      isoSubdividedTwoSided f₀
        (fun i h ↦ (Finset.mem_filter.mp h).2.1 i rfl)
        (fun i h ↦ (Finset.mem_filter.mp h).2.1 i rfl)
        (Finset.disjoint_left.mpr fun x hx hy ↦
          absurd (((Finset.mem_filter.mp hy).2.2 0).mp
            (((Finset.mem_filter.mp hx).2.2 0).mpr (.inl rfl))) (by decide))
        (fun w ↦ by
          rcases hpart w with h | h | h | h | h | h
          exacts [.inl h, .inr (.inl h), .inr (.inr h),
            absurd h (by rw [hZ0_empty]; simp), absurd h (by rw [hZ1_empty]; simp),
            absurd h (by rw [hZ2_empty]; simp)])
        (fun x hx ↦ (Finset.mem_filter.mp hx).2.2)
        (fun y hy ↦ (Finset.mem_filter.mp hy).2.2)
        (fun x₁ hx₁ x₂ hx₂ hadj ↦ not_tri hcf
          (((Finset.mem_filter.mp hx₁).2.2 0).mpr (.inl rfl))
          (((Finset.mem_filter.mp hx₂).2.2 0).mpr (.inl rfl)).symm hadj)
        (fun y₁ hy₁ y₂ hy₂ hadj ↦ not_tri hcf
          (((Finset.mem_filter.mp hy₁).2.2 1).mpr (.inl rfl))
          (((Finset.mem_filter.mp hy₂).2.2 1).mpr (.inl rfl)).symm hadj)
        h01
    have hm_ab : m = a * b + 1 := by
      have hc := SimpleGraph.subdividedCompleteBipartite_card_edgeFinset (a := a) (b := b)
        (by omega) (by omega)
      have heq : H.edgeFinset.card =
          (SimpleGraph.subdividedCompleteBipartite a b).edgeFinset.card := by
        simp only [SimpleGraph.edgeFinset, Set.toFinset_card]
        exact Fintype.card_congr hiso_ab.mapEdgeSet
      omega
    have hordered : ∃ a' b' : ℕ, b' ≤ a' ∧ 3 ≤ b' ∧ m = a' * b' + 1 ∧
        Nonempty (H ≃g SimpleGraph.subdividedCompleteBipartite a' b') := by
      rcases le_total b a with hba | hab
      · exact ⟨a, b, hba, hb3, hm_ab, ⟨hiso_ab⟩⟩
      · exact ⟨b, a, hab, ha3, by rw [hm_ab, mul_comm],
          ⟨hiso_ab.trans (SimpleGraph.subdividedCompleteBipartiteSymmIso a b)⟩⟩
    obtain ⟨a', b', hba', hb'3, hm_ab', ⟨hiso'⟩⟩ := hordered
    have hb'_odd : Odd b' := by
      rcases Nat.even_or_odd b' with ⟨k, hk⟩ | hodd
      · have hm_odd : m = 2 * (a' * k) + 1 := by rw [hm_ab', hk]; ring
        rcases hm_even with ⟨r, hr⟩; omega
      · exact hodd
    have hb'_eq3 : b' = 3 := by
      by_contra hne3
      have hb'5 : 5 ≤ b' := by rcases hb'_odd with ⟨k, hk⟩; omega
      have hlt := adjSpectralRadius_subdividedCompleteBipartite_lt_graphLm hba' hb'5 hm_ab'
        hm_even hm
      rw [← hiso'.adjSpectralRadius_eq] at hlt
      exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphLm m)
        (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))
    subst hb'_eq3
    have hm_mod1 : m % 3 = 1 := by omega
    refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_, fun h2 ↦ by omega⟩
    have ha'_eq : a' = (m - 1) / 3 := by omega
    rw [ha'_eq] at hiso'
    exact ⟨hiso'.trans (graphTmIsoSubdivided (by omega)).symm⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hN13
    have hZ0_le3 : Z₀.card ≤ 3 := hpendant_le3 f₀ 0 Z₀ fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hZ1_le3 : Z₁.card ≤ 3 := hpendant_le3 f₀ 1 Z₁ fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hZ2_le3 : Z₂.card ≤ 3 := hpendant_le3 f₀ 2 Z₂ fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hX_S : ∀ x ∈ N₀₂, ∀ i : Fin 5, H.Adj x (f₀ i) ↔ i = 0 ∨ i = 2 :=
      fun x hx ↦ (Finset.mem_filter.mp hx).2.2
    have hZ0_S : ∀ z ∈ Z₀, ∀ i : Fin 5, H.Adj z (f₀ i) ↔ i = 0 :=
      fun z hz ↦ (Finset.mem_filter.mp hz).2.2
    have hZ1_S : ∀ z ∈ Z₁, ∀ i : Fin 5, H.Adj z (f₀ i) ↔ i = 1 :=
      fun z hz ↦ (Finset.mem_filter.mp hz).2.2
    have hZ2_S : ∀ z ∈ Z₂, ∀ i : Fin 5, H.Adj z (f₀ i) ↔ i = 2 :=
      fun z hz ↦ (Finset.mem_filter.mp hz).2.2
    have hXX : ∀ x₁ ∈ N₀₂, ∀ x₂ ∈ N₀₂, ¬ H.Adj x₁ x₂ := fun x₁ hx₁ x₂ hx₂ hadj ↦
      not_tri hcf ((hX_S x₁ hx₁ 0).mpr (.inl rfl)) ((hX_S x₂ hx₂ 0).mpr (.inl rfl)).symm hadj
    have hXZ0 : ∀ x ∈ N₀₂, ∀ z ∈ Z₀, ¬ H.Adj x z := fun x hx z hz hadj ↦
      not_tri hcf ((hX_S x hx 0).mpr (.inl rfl)) ((hZ0_S z hz 0).mpr rfl).symm hadj
    have hXZ2 : ∀ x ∈ N₀₂, ∀ z ∈ Z₂, ¬ H.Adj x z := fun x hx z hz hadj ↦
      not_tri hcf ((hX_S x hx 2).mpr (.inr rfl)) ((hZ2_S z hz 2).mpr rfl).symm hadj
    have hZ1_dichot : (∀ x ∈ N₀₂, ∀ z ∈ Z₁, H.Adj x z) ∨ (∀ x ∈ N₀₂, ∀ z ∈ Z₁, ¬ H.Adj x z) := by
      by_cases hex : ∃ x ∈ N₀₂, ∃ z ∈ Z₁, H.Adj x z
      · left; obtain ⟨x₀, hx₀, z₀, hz₀, hx₀z₀⟩ := hex
        have hx₀' := (Finset.mem_filter.mp hx₀).2; have hz₀' := (Finset.mem_filter.mp hz₀).2
        have hz₀_all : ∀ x ∈ N₀₂, H.Adj x z₀ := fun x hx ↦ by
          by_contra hnxz₀
          have hx' := (Finset.mem_filter.mp hx).2
          have hxx₀ : x₀ ≠ x := fun h ↦ hnxz₀ (h ▸ hx₀z₀)
          have hxz₀ : x ≠ z₀ := fun h ↦ by
            subst h; exact absurd ((hz₀'.2 0).mp ((hx'.2 0).mpr (.inl rfl))) (by decide)
          exact not_L1_of_partial_adj hL1 hcf f₀ hx₀'.1 hx'.1 hz₀'.1 hxx₀ hx₀z₀.ne hxz₀
            hx₀'.2 hx'.2 hz₀'.2 hx₀z₀ hnxz₀
        intro x hx z hz; by_contra hnxz
        have hx' := (Finset.mem_filter.mp hx).2; have hz' := (Finset.mem_filter.mp hz).2
        have hxz₀ : H.Adj x z₀ := hz₀_all x hx
        have hxz : x ≠ z := fun h ↦ by
          subst h; exact absurd ((hz'.2 0).mp ((hx'.2 0).mpr (.inl rfl))) (by decide)
        have hz₀z : z₀ ≠ z := fun h ↦ hnxz (h ▸ hxz₀)
        exact not_L2_of_mixed_pendants hL2 hcf f₀ hx'.1 hz₀'.1 hz'.1 hxz₀.ne hxz hz₀z
          hx'.2 hz₀'.2 hz'.2 hxz₀ hnxz
      · push Not at hex; exact .inr hex
    have hdis_fX : ∀ i : Fin 5, f₀ i ∉ N₀₂ := fun i h ↦ (Finset.mem_filter.mp h).2.1 i rfl
    have hdis_fZ0 : ∀ i : Fin 5, f₀ i ∉ Z₀ := fun i h ↦ (Finset.mem_filter.mp h).2.1 i rfl
    have hdis_fZ1 : ∀ i : Fin 5, f₀ i ∉ Z₁ := fun i h ↦ (Finset.mem_filter.mp h).2.1 i rfl
    have hdis_fZ2 : ∀ i : Fin 5, f₀ i ∉ Z₂ := fun i h ↦ (Finset.mem_filter.mp h).2.1 i rfl
    have hdis_XZ1 : Disjoint N₀₂ Z₁ := Finset.disjoint_left.mpr fun x hx hz ↦
      absurd ((hZ1_S x hz 0).mp ((hX_S x hx 0).mpr (.inl rfl))) (by decide)
    have hdis_XZ0 : Disjoint N₀₂ Z₀ := Finset.disjoint_left.mpr fun x hx hz ↦
      absurd ((hZ0_S x hz 2).mp ((hX_S x hx 2).mpr (.inr rfl))) (by decide)
    have hdis_XZ2 : Disjoint N₀₂ Z₂ := Finset.disjoint_left.mpr fun x hx hz ↦
      absurd ((hZ2_S x hz 0).mp ((hX_S x hx 0).mpr (.inl rfl))) (by decide)
    have hdis_Z10 : Disjoint Z₁ Z₀ := Finset.disjoint_left.mpr fun x hx hz ↦
      absurd ((hZ0_S x hz 1).mp ((hZ1_S x hx 1).mpr rfl)) (by decide)
    have hdis_Z12 : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun x hx hz ↦
      absurd ((hZ2_S x hz 1).mp ((hZ1_S x hx 1).mpr rfl)) (by decide)
    have hdis_Z02 : Disjoint Z₀ Z₂ := Finset.disjoint_left.mpr fun x hx hz ↦
      absurd ((hZ2_S x hz 0).mp ((hZ0_S x hx 0).mpr rfl)) (by decide)
    have hcov11 : ∀ w, (∃ i : Fin 5, f₀ i = w) ∨ w ∈ N₀₂ ∨ w ∈ Z₁ ∨ w ∈ Z₀ ∨ w ∈ Z₂ := fun w ↦ by
      rcases hpart w with h | h | h | h | h | h
      exacts [.inl h, .inr (.inl h), absurd h (by rw [hN13]; simp),
        .inr (.inr (.inr (.inl h))), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h)))]
    by_cases hfull : Z₁.Nonempty ∧ ∀ x ∈ N₀₂, ∀ z ∈ Z₁, H.Adj x z
    · exact case1_subcase1_complete hm_even hm hG f₀ ⟨v₀, hv₀_N02⟩ hfull.1 hZ1_le3 hZ0_le3
        hZ2_le3 hdis_fX hdis_fZ0 hdis_fZ1 hdis_fZ2 hdis_XZ1 hdis_XZ0 hdis_XZ2 hdis_Z10
        hdis_Z12 hdis_Z02 hcov11 hX_S hZ0_S hZ1_S hZ2_S hXX hfull.2 hXZ0 hXZ2
        (fun hx hy hxS hyS ↦ hV1_indep f₀ hx hy hxS hyS)
    · have hXZ1_no : ∀ x ∈ N₀₂, ∀ z ∈ Z₁, ¬ H.Adj x z := by
        rcases hZ1_dichot with hall | hno
        · intro x hx z hz; exact absurd ⟨⟨z, hz⟩, hall⟩ hfull
        · exact hno
      exact case1_subcase1_pendant hm_even hm hG f₀ hZ0_le3 hZ1_le3 hZ2_le3 hdis_fX hdis_fZ0
        hdis_fZ1 hdis_fZ2 hdis_XZ1 hdis_XZ0 hdis_XZ2 hcov11 hX_S hZ0_S hZ1_S hZ2_S hXX hXZ0
        hXZ1_no hXZ2 (fun hx hy hxS hyS ↦ hV1_indep f₀ hx hy hxS hyS)

end Papers.arxiv_2304_00716

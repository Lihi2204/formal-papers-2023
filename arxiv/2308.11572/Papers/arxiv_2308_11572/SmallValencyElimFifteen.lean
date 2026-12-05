module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11572.SmallValencyEliminations

/-!
# Elimination of `(15, 10, 6; 3, 5)` Neumaier Graphs (`arXiv:2308.11572v1`)

Proves that no Neumaier graph with parameters `(15, 10, 6; 3, 5)` exists via the complement-graph
(`4`-regular, `μ' = 1`, `C` independent of size `5`, `R = V \ C` `2`-regular and triangle-free)
cycle-partition parity contradiction, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.11572».not_isNeumaierWith_fifteen_ten_six`: non-existence of any
  `(15, 10, 6; 3, 5)`-Neumaier graph.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.3, line 351):
- Eliminates `(15, 10, 6; 3, 5)` (`k = 10, c = 5, a = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

private noncomputable def nextNbr {V : Type*} [DecidableEq V]
    (NR : V → Finset V) (p c : V) : V :=
  if h : ((NR c).erase p).Nonempty then h.choose else c

private lemma nextNbr_spec {V : Type*} [DecidableEq V]
    {NR : V → Finset V} (h2 : ∀ c, (NR c).card = 2) {p c : V} (hp : p ∈ NR c) :
    nextNbr NR p c ∈ NR c ∧ nextNbr NR p c ≠ p ∧ NR c = {p, nextNbr NR p c} := by
  have her : ((NR c).erase p).card = 1 := by rw [Finset.card_erase_of_mem hp, h2 c]
  have hne : ((NR c).erase p).Nonempty := Finset.card_pos.mp (by rw [her]; omega)
  have hmem : nextNbr NR p c ∈ (NR c).erase p := by
    dsimp only [nextNbr]; split_ifs; exact hne.choose_spec
  refine ⟨(Finset.mem_erase.mp hmem).2, (Finset.mem_erase.mp hmem).1, ?_⟩
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp her
  have hmu := hu ▸ hmem; rw [Finset.mem_singleton] at hmu
  rw [← Finset.insert_erase hp, hu, hmu, Finset.insert_eq]

private noncomputable def walkPair {V : Type*} (next : V → V → V) (v₀ v₁ : V) : ℕ → V × V
  | 0 => (v₀, v₁)
  | n + 1 => let p := walkPair next v₀ v₁ n; (p.2, next p.1 p.2)

private lemma pair_of_mem_card_two {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (h2 : S.card = 2) (hx : x ∈ S) : ∃ y ∈ S, y ≠ x ∧ S = {x, y} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, h2])
  have hmy := Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)
  exact ⟨y, hmy.2, hmy.1, by rw [← Finset.insert_erase hx, hy, Finset.insert_eq]⟩

private lemma eq_pair_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (h2 : S.card = 2) (hne : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : S = {x, y} :=
  (Finset.eq_of_subset_of_card_le (fun _ hz ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [h2, Finset.card_pair hne])).symm

/-- There is no Neumaier graph with parameters `(15, 10, 6; 3, 5)`. -/
theorem not_isNeumaierWith_fifteen_ten_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 15 10 6 3 5) : False := by
  classical
  let H := Gᶜ
  have hH_reg := compl_isRegularOfDegree_of_isEdgeRegularWith hN.isEdgeRegularWith
  have hH_mu : ∀ {u v : V}, u ≠ v → ¬ H.Adj u v →
      (H.neighborFinset u ∩ H.neighborFinset v).card = 1 :=
    compl_card_neighborFinset_inter_of_not_adj hN.isEdgeRegularWith
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  have hC_ind : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y := fun _ hx _ hy ↦ compl_clique_indep hC hx hy
  let R : Finset V := Finset.univ \ C
  have hR_card : R.card = 10 := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      hN.card_eq, hC.card_eq]
  let B (u : V) : Finset V := H.neighborFinset u ∩ C
  let NR (u : V) : Finset V := H.neighborFinset u ∩ R
  have hB_sub : ∀ u : V, B u ⊆ C := fun _ ↦ Finset.inter_subset_right
  have hB_card : ∀ {u : V}, u ∈ R → (B u).card = 2 := fun {u} hu ↦
    compl_card_neighborFinset_inter_clique hC (Finset.mem_sdiff.mp hu).2
  have hNR_sub : ∀ u : V, NR u ⊆ R := fun _ ↦ Finset.inter_subset_right
  have hNR_card : ∀ {u : V}, u ∈ R → (NR u).card = 2 := fun {u} hu ↦ by
    have hsplit : H.neighborFinset u = B u ∪ NR u := by
      ext w; simp only [B, NR, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]; tauto
    have hdis : Disjoint (B u) (NR u) := Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₂).2).2 (Finset.mem_inter.mp hw₁).2
    have hdeg := card_neighborFinset_eq_degree H u ▸ hH_reg u
    rw [hsplit, Finset.card_union_of_disjoint hdis, hB_card hu] at hdeg; omega
  have hNR_symm : ∀ {u v : V}, u ∈ R → v ∈ R → (v ∈ NR u ↔ u ∈ NR v) := fun {u v} hu hv ↦ by
    simp only [NR, Finset.mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨hadj, _⟩ ↦ ⟨hadj.symm, hu⟩, fun ⟨hadj, _⟩ ↦ ⟨hadj.symm, hv⟩⟩
  have hinter_split : ∀ {u v : V}, u ∈ R → v ∈ R → u ≠ v → ¬ H.Adj u v →
      (B u ∩ B v).card + (NR u ∩ NR v).card = 1 := fun {u v} _ _ hne hna ↦ by
    have hsplit : H.neighborFinset u ∩ H.neighborFinset v = (B u ∩ B v) ∪ (NR u ∩ NR v) := by
      ext w; simp only [B, NR, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]; tauto
    have hdis : Disjoint (B u ∩ B v) (NR u ∩ NR v) := Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw₂).1).2).2
        (Finset.mem_inter.mp (Finset.mem_inter.mp hw₁).1).2
    rw [← hH_mu hne hna, hsplit, Finset.card_union_of_disjoint hdis]
  have hB_inj : Set.InjOn B (R : Set V) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ :=
      Finset.one_lt_card.mp (by rw [hB_card hu₁]; omega : 1 < (B u₁).card)
    have hx₁' := Finset.mem_inter.mp hx₁; have hx₂' := Finset.mem_inter.mp hx₂
    have hy₁ := Finset.mem_inter.mp (heq ▸ hx₁); have hy₂ := Finset.mem_inter.mp (heq ▸ hx₂)
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hH_mu hx12 (hC_ind x₁ hx₁'.2 x₂ hx₂'.2))
    have e1 : u₁ ∈ ({w} : Finset V) := hw ▸ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset H x₁ u₁).mpr ((mem_neighborFinset H u₁ x₁).mp hx₁'.1).symm,
        (mem_neighborFinset H x₂ u₁).mpr ((mem_neighborFinset H u₁ x₂).mp hx₂'.1).symm⟩
    have e2 : u₂ ∈ ({w} : Finset V) := hw ▸ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset H x₁ u₂).mpr ((mem_neighborFinset H u₂ x₁).mp hy₁.1).symm,
        (mem_neighborFinset H x₂ u₂).mpr ((mem_neighborFinset H u₂ x₂).mp hy₂.1).symm⟩
    rw [Finset.mem_singleton] at e1 e2; exact e1.trans e2.symm
  have hB_bij : R.image B = C.powersetCard 2 := Finset.eq_of_subset_of_card_le
    (fun _ hS ↦ let ⟨u, huR, hu⟩ := Finset.mem_image.mp hS
      hu ▸ Finset.mem_powersetCard.mpr ⟨hB_sub u, hB_card huR⟩)
    (by rw [Finset.card_image_of_injOn hB_inj, hR_card, Finset.card_powersetCard, hC.card_eq]
        decide)
  have hC4_free : ∀ {u v : V}, u ∈ R → v ∈ R → u ≠ v → ¬ H.Adj u v → (NR u ∩ NR v).card ≤ 1 :=
    fun hu hv hne hna ↦ by have := hinter_split hu hv hne hna; omega
  have hC3_free : ∀ {u v w : V}, u ∈ R → v ∈ R → w ∈ R →
      H.Adj u v → H.Adj v w → H.Adj u w → False := fun {u v w} huR hvR hwR huv hvw huw ↦ by
    have hNR3 : ∀ {a b c : V}, a ∈ R → b ∈ R → c ∈ R → b ≠ c → H.Adj a b → H.Adj a c →
        NR a = {b, c} := fun {a b c} haR hbR hcR hbc hab hac ↦ eq_pair_of_mem (hNR_card haR) hbc
      (Finset.mem_inter.mpr ⟨(mem_neighborFinset H a b).mpr hab, hbR⟩)
      (Finset.mem_inter.mpr ⟨(mem_neighborFinset H a c).mpr hac, hcR⟩)
    have hNRu := hNR3 huR hvR hwR hvw.ne huv huw
    have hNRv := hNR3 hvR huR hwR huw.ne huv.symm hvw
    have hNRw := hNR3 hwR huR hvR huv.ne huw.symm hvw.symm
    let 𝒜 : Finset (Finset V) := (C \ B u).powersetCard 2
    have h𝒜_sub : 𝒜 ⊆ {B v, B w} := fun S hS ↦ by
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨z, hzR, hzB⟩ := Finset.mem_image.mp
        (hB_bij ▸ Finset.mem_powersetCard.mpr ⟨hS.1.trans Finset.sdiff_subset, hS.2⟩)
      have hdis_zu : Disjoint (B z) (B u) := by
        rw [hzB]; exact Finset.disjoint_left.mpr fun _ hc₁ hc₂ ↦
          (Finset.mem_sdiff.mp (hS.1 hc₁)).2 hc₂
      have hzu : z ≠ u := fun h ↦ by
        subst h; obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hB_card hzR]; omega)
        exact Finset.disjoint_left.mp hdis_zu hc hc
      have hz_vw : z = v ∨ z = w := by_contra fun hnot ↦ by
        push Not at hnot
        have hzna : ¬ H.Adj u z := fun hadj ↦ by
          have hm : z ∈ NR u := Finset.mem_inter.mpr ⟨(mem_neighborFinset H u z).mpr hadj, hzR⟩
          rw [hNRu, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2 rfl]
        have hNR_empty : NR u ∩ NR z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
          rw [Finset.mem_inter, hNRu, Finset.mem_insert, Finset.mem_singleton] at hy
          have hyz := (hNR_symm hzR (by rcases hy.1 with rfl | rfl <;> assumption)).mp hy.2
          rcases hy.1 with rfl | rfl
          · rw [hNRv, Finset.mem_insert, Finset.mem_singleton] at hyz
            rcases hyz with rfl | rfl <;> [exact hzu rfl; exact hnot.2 rfl]
          · rw [hNRw, Finset.mem_insert, Finset.mem_singleton] at hyz
            rcases hyz with rfl | rfl <;> [exact hzu rfl; exact hnot.1 rfl]
        have hsp := hinter_split huR hzR hzu.symm hzna
        rw [hNR_empty, Finset.card_empty, add_zero, Finset.disjoint_iff_inter_eq_empty.mp
          hdis_zu.symm, Finset.card_empty] at hsp; omega
      rw [Finset.mem_insert, Finset.mem_singleton]; rcases hz_vw with rfl | rfl <;> simp [hzB]
    have hle := Finset.card_le_card h𝒜_sub
    have hcard2 : ({B v, B w} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
    have h𝒜_card : 𝒜.card = 3 := by
      dsimp only [𝒜]; rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (hB_sub u),
        hC.card_eq, hB_card huR]; decide
    omega
  have hclosed_lb : ∀ {K : Finset V}, K ⊆ R → K.Nonempty → (∀ x ∈ K, NR x ⊆ K) → 5 ≤ K.card := by
    intro K hKR ⟨a, haK⟩ hKcl; have haR : a ∈ R := hKR haK
    obtain ⟨b, d, hbd, hNRa⟩ := Finset.card_eq_two.mp (hNR_card haR)
    have hb_NR : b ∈ NR a := hNRa ▸ Finset.mem_insert_self b {d}
    have hd_NR : d ∈ NR a := hNRa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hbK := hKcl a haK hb_NR; have hdK := hKcl a haK hd_NR
    have hbR := hKR hbK; have hdR := hKR hdK
    have hab : H.Adj a b := (mem_neighborFinset H a b).mp (Finset.mem_inter.mp hb_NR).1
    have had : H.Adj a d := (mem_neighborFinset H a d).mp (Finset.mem_inter.mp hd_NR).1
    have hnbd : ¬ H.Adj b d := fun h ↦ hC3_free haR hbR hdR hab h had
    obtain ⟨c, hc_NR, hca, _⟩ := pair_of_mem_card_two (hNR_card hbR) ((hNR_symm haR hbR).mp hb_NR)
    obtain ⟨e, he_NR, hea, _⟩ := pair_of_mem_card_two (hNR_card hdR) ((hNR_symm haR hdR).mp hd_NR)
    have hbc : H.Adj b c := (mem_neighborFinset H b c).mp (Finset.mem_inter.mp hc_NR).1
    have hde : H.Adj d e := (mem_neighborFinset H d e).mp (Finset.mem_inter.mp he_NR).1
    have hcd : c ≠ d := fun h ↦ hnbd (h ▸ hbc); have heb : e ≠ b := fun h ↦ hnbd (h ▸ hde.symm)
    have hce : c ≠ e := fun h ↦ by
      subst h
      have hle := (Finset.card_le_card (s := ({a, c} : Finset V)) (t := NR b ∩ NR d) fun _ hz ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(hNR_symm haR hbR).mp hb_NR, (hNR_symm haR hdR).mp hd_NR⟩
        · exact Finset.mem_inter.mpr ⟨hc_NR, he_NR⟩).trans (hC4_free hbR hdR hbd hnbd)
      rw [Finset.card_pair hca.symm] at hle; omega
    have hle := Finset.card_le_card (s := ({a, b, c, d, e} : Finset V)) (t := K) fun _ hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first | exact haK | exact hbK | exact hdK | exact hKcl b hbK hc_NR | exact hKcl d hdK he_NR
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hca.symm, had.ne, hea.symm]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd, heb.symm]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde.ne] at hle; exact hle
  have hclosed_le : ∀ {K : Finset V}, K ⊆ R → K ≠ R → (∀ x ∈ K, NR x ⊆ K) → K.card ≤ 5 := by
    intro K hKR hne hKcl
    have hne_compl : (R \ K).Nonempty := by_contra fun hem ↦ by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
      exact hne (Finset.Subset.antisymm hKR hem)
    have h5 := hclosed_lb Finset.sdiff_subset hne_compl fun x hx y hy ↦ Finset.mem_sdiff.mpr
      ⟨hNR_sub x hy, fun hyK ↦ (Finset.mem_sdiff.mp hx).2
        (hKcl y hyK ((hNR_symm (Finset.mem_sdiff.mp hx).1 (hNR_sub x hy)).mp hy))⟩
    rw [Finset.card_sdiff_of_subset hKR, hR_card] at h5; omega
  obtain ⟨v₀, hv₀R⟩ := Finset.card_pos.mp (by rw [hR_card]; omega)
  obtain ⟨v₁, hv₁_NR⟩ := Finset.card_pos.mp (by rw [hNR_card hv₀R]; omega)
  let NRa (u : V) : Finset V := if u ∈ R then NR u else {v₀, v₁}
  have hNRa_eq : ∀ {u : V}, u ∈ R → NRa u = NR u := fun hu ↦ by simp only [NRa, hu, ↓reduceIte]
  have hNRa_card : ∀ u : V, (NRa u).card = 2 := fun u ↦ by
    by_cases hu : u ∈ R
    · rw [hNRa_eq hu, hNR_card hu]
    · simp only [NRa, hu, ↓reduceIte]
      exact Finset.card_pair ((mem_neighborFinset H v₀ v₁).mp (Finset.mem_inter.mp hv₁_NR).1).ne
  let v (n : ℕ) : V := (walkPair (nextNbr NRa) v₀ v₁ n).1
  have hv_succ2 : ∀ n : ℕ, v (n + 2) = nextNbr NRa (v n) (v (n + 1)) := fun _ ↦ rfl
  have hv_mem_adj : ∀ n : ℕ, v n ∈ R ∧ v (n + 1) ∈ NR (v n) := fun n ↦ by
    induction n with
    | zero => exact ⟨hv₀R, hv₁_NR⟩
    | succ n ih =>
      have hn1R := hNR_sub (v n) ih.2
      have hsp := nextNbr_spec hNRa_card
        (by rw [hNRa_eq hn1R]; exact (hNR_symm ih.1 hn1R).mp ih.2)
      rw [hNRa_eq hn1R] at hsp
      exact ⟨hn1R, by rw [show n + 1 + 1 = n + 2 by rfl, hv_succ2]; exact hsp.1⟩
  have hvR : ∀ n : ℕ, v n ∈ R := fun n ↦ (hv_mem_adj n).1
  have hv_adj : ∀ n : ℕ, H.Adj (v n) (v (n + 1)) := fun n ↦
    (mem_neighborFinset H (v n) (v (n + 1))).mp (Finset.mem_inter.mp (hv_mem_adj n).2).1
  have hv_NR : ∀ n : ℕ, NR (v (n + 1)) = {v n, v (n + 2)} := fun n ↦ by
    have hsp := (nextNbr_spec hNRa_card (by
      rw [hNRa_eq (hvR (n + 1))]; exact (hNR_symm (hvR n) (hvR (n + 1))).mp (hv_mem_adj n).2)).2.2
    rw [hNRa_eq (hvR (n + 1)), ← hv_succ2] at hsp; exact hsp
  have hv_ne2 : ∀ n : ℕ, v (n + 2) ≠ v n := fun n ↦ by
    rw [hv_succ2]; exact (nextNbr_spec hNRa_card (by
      rw [hNRa_eq (hvR (n + 1))]; exact (hNR_symm (hvR n) (hvR (n + 1))).mp (hv_mem_adj n).2)).2.1
  have hnot_mid : ∀ {k : ℕ}, 2 ≤ k → Set.InjOn v (Finset.range k : Set ℕ) →
      ∀ j : ℕ, 1 ≤ j → j < k → v k ≠ v j := fun {k} hk hinj j hj1 hjk hveq ↦ by
    by_cases hjk1 : j = k - 1
    · subst hjk1; exact (show k - 1 + 1 = k by omega ▸ hv_adj (k - 1)).ne hveq.symm
    by_cases hjk2 : j = k - 2
    · subst hjk2; exact hv_ne2 (k - 2) (by rw [show k - 2 + 2 = k by omega]; exact hveq)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hkk : k - 1 + 1 = k := by omega
    have hmk : v (k - 1) ∈ NR (v k) :=
      (hNR_symm (hvR (k - 1)) (hvR k)).mp (hkk ▸ (hv_mem_adj (k - 1)).2)
    rw [hveq, Nat.succ_eq_add_one, hv_NR j', Finset.mem_insert, Finset.mem_singleton] at hmk
    rcases hmk with h | h <;> have he := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h <;> omega
  have hclosed_of_loop : ∀ {k : ℕ}, 5 ≤ k → Set.InjOn v (Finset.range k : Set ℕ) → v k = v 0 →
      ∀ x ∈ (Finset.range k).image v, NR x ⊆ (Finset.range k).image v := by
    intro k hk hinj hloop x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; have h0_1 := (hv_mem_adj 0).2; have hkk : k - 1 + 1 = k := by omega
      have h0_k : v (k - 1) ∈ NR (v 0) := by
        rw [← hloop]; exact (hNR_symm (hvR (k - 1)) (hvR k)).mp (hkk ▸ (hv_mem_adj (k - 1)).2)
      have h1k : v 1 ≠ v (k - 1) := fun h ↦ by
        have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h; omega
      rw [eq_pair_of_mem (hNR_card (hvR 0)) h1k h0_1 h0_k]
      intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [Nat.succ_eq_add_one, hv_NR j]; intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hj2 : j + 2 = k
        · rw [hj2, hloop]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨j + 2, Finset.mem_range.mpr (by omega), rfl⟩
  have hinj5 : Set.InjOn v (Finset.range 5 : Set ℕ) := by
    have hv02 := (hv_ne2 0).symm; have hv13 := (hv_ne2 1).symm
    have hv03 : v 0 ≠ v 3 := fun h ↦ by
      have ha := hv_adj 2; rw [← h] at ha
      exact hC3_free (hvR 0) (hvR 1) (hvR 2) (hv_adj 0) (hv_adj 1) ha.symm
    have hv14 : v 1 ≠ v 4 := fun h ↦ by
      have ha := hv_adj 3; rw [← h] at ha
      exact hC3_free (hvR 1) (hvR 2) (hvR 3) (hv_adj 1) (hv_adj 2) ha.symm
    have hv04 : v 0 ≠ v 4 := fun h ↦ by
      have hle := (Finset.card_le_card (s := ({v 1, v 3} : Finset V)) (t := NR (v 0) ∩ NR (v 2))
        fun z hz ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(hv_mem_adj 0).2,
              (hNR_symm (hvR 1) (hvR 2)).mp (hv_mem_adj 1).2⟩
          · have hm3 := (hv_mem_adj 3).2; rw [← h] at hm3
            exact Finset.mem_inter.mpr ⟨(hNR_symm (hvR 3) (hvR 0)).mp hm3, (hv_mem_adj 2).2⟩).trans
        (hC4_free (hvR 0) (hvR 2) hv02 fun hadj ↦
          hC3_free (hvR 0) (hvR 1) (hvR 2) (hv_adj 0) (hv_adj 1) hadj)
      rw [Finset.card_pair hv13] at hle; omega
    have hlt : ∀ {i j : ℕ}, i < 5 → j < 5 → i < j → v i ≠ v j := fun {i j} hi hj hij ↦ by
      by_cases hj1 : j = i + 1; · subst hj1; exact (hv_adj i).ne
      by_cases hj2 : j = i + 2; · subst hj2; exact (hv_ne2 i).symm
      by_cases h03 : i = 0 ∧ j = 3; · rw [h03.1, h03.2]; exact hv03
      by_cases h14 : i = 1 ∧ j = 4; · rw [h14.1, h14.2]; exact hv14
      by_cases h04 : i = 0 ∧ j = 4; · rw [h04.1, h04.2]; exact hv04
      omega
    intro i hi j hj hij; simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hlt hi hj h hij).elim
    · rfl
    · exact (hlt hj hi h hij.symm).elim
  by_cases hv50 : v 5 = v 0
  · let K := (Finset.range 5).image v
    have hKR : K ⊆ R := fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hvR i
    have hK_card : K.card = 5 := by rw [Finset.card_image_of_injOn hinj5, Finset.card_range]
    have hK_cl := hclosed_of_loop (le_refl 5) hinj5 hv50
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset hKR, hR_card, hK_card]; omega)
    have huR := (Finset.mem_sdiff.mp hu).1; have huK := (Finset.mem_sdiff.mp hu).2
    have hBu_meet : ∀ x ∈ K, (B u ∩ B x).card = 1 := fun x hxK ↦ by
      have huna : ¬ H.Adj u x := fun hadj ↦ huK <| hK_cl x hxK <|
        Finset.mem_inter.mpr ⟨(mem_neighborFinset H x u).mpr hadj.symm, huR⟩
      have hNR_emp : NR u ∩ NR x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        rw [Finset.mem_inter] at hw
        exact huK (hK_cl w (hK_cl x hxK hw.2) ((hNR_symm huR (hKR (hK_cl x hxK hw.2))).mp hw.1))
      have hsp := hinter_split huR (hKR hxK) (fun h ↦ huK (h ▸ hxK)) huna
      rw [hNR_emp, Finset.card_empty, add_zero] at hsp; exact hsp
    obtain ⟨c₁, c₂, hc12, hBu⟩ := Finset.card_eq_two.mp (hB_card huR)
    have hxor : ∀ x ∈ K, (c₁ ∈ B x) ↔ ¬ (c₂ ∈ B x) := fun x hxK ↦ by
      have hm1 := hBu_meet x hxK
      refine ⟨fun h1 h2 ↦ ?_, fun h2 ↦ ?_⟩
      · have hle := Finset.card_le_card (s := ({c₁, c₂} : Finset V)) (t := B u ∩ B x) fun c hc ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with hc | hc
          · rw [hc]; exact Finset.mem_inter.mpr ⟨hBu ▸ Finset.mem_insert_self c₁ {c₂}, h1⟩
          · rw [hc]; exact Finset.mem_inter.mpr
              ⟨hBu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂), h2⟩
        rw [hm1, Finset.card_pair hc12] at hle; omega
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hm1
        have hcmem := hc ▸ Finset.mem_singleton_self c
        have hcBu := hBu ▸ (Finset.mem_inter.mp hcmem).1
        rw [Finset.mem_insert, Finset.mem_singleton] at hcBu
        rcases hcBu with rfl | rfl <;> [exact (Finset.mem_inter.mp hcmem).2;
          exact (h2 (Finset.mem_inter.mp hcmem).2).elim]
    have hflip : ∀ {i j m : ℕ}, i < 5 → j < 5 → i ≠ j →
        v m ∈ NR (v i) → v m ∈ NR (v j) → ((c₁ ∈ B (v i)) ↔ ¬ (c₁ ∈ B (v j))) :=
      fun {i j m} hi hj hij hmi hmj ↦ by
        have hna : ¬ H.Adj (v i) (v j) := fun hadj ↦ hC3_free (hvR i) (hvR j) (hvR m) hadj
          ((mem_neighborFinset H (v j) (v m)).mp (Finset.mem_inter.mp hmj).1)
          ((mem_neighborFinset H (v i) (v m)).mp (Finset.mem_inter.mp hmi).1)
        have hsp := hinter_split (hvR i) (hvR j)
          (fun h ↦ hij (hinj5 (by simp [hi]) (by simp [hj]) h)) hna
        have hpos : 0 < (NR (v i) ∩ NR (v j)).card :=
          Finset.card_pos.mpr ⟨v m, Finset.mem_inter.mpr ⟨hmi, hmj⟩⟩
        have hdis : Disjoint (B (v i)) (B (v j)) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
        refine ⟨fun h1 h1' ↦ Finset.disjoint_left.mp hdis h1 h1', fun hn1 ↦ ?_⟩
        have h2j : c₂ ∈ B (v j) := by_contra fun hn2 ↦
          hn1 ((hxor (v j) (Finset.mem_image_of_mem v (Finset.mem_range.mpr hj))).mpr hn2)
        exact (hxor (v i) (Finset.mem_image_of_mem v (Finset.mem_range.mpr hi))).mpr
          fun h2i ↦ Finset.disjoint_left.mp hdis h2i h2j
    have h0_mem4 : v 4 ∈ NR (v 0) := hv50 ▸ (hNR_symm (hvR 4) (hvR 5)).mp (hv_mem_adj 4).2
    have e02 := hflip (i := 0) (j := 2) (m := 1) (by omega) (by omega) (by decide)
      (hv_mem_adj 0).2 ((hNR_symm (hvR 1) (hvR 2)).mp (hv_mem_adj 1).2)
    have e24 := hflip (i := 2) (j := 4) (m := 3) (by omega) (by omega) (by decide)
      (hv_mem_adj 2).2 ((hNR_symm (hvR 3) (hvR 4)).mp (hv_mem_adj 3).2)
    have e41 := hflip (i := 4) (j := 1) (m := 0) (by omega) (by omega) (by decide)
      ((hNR_symm (hvR 0) (hvR 4)).mp h0_mem4) ((hNR_symm (hvR 0) (hvR 1)).mp (hv_mem_adj 0).2)
    have e13 := hflip (i := 1) (j := 3) (m := 2) (by omega) (by omega) (by decide)
      (hv_mem_adj 1).2 ((hNR_symm (hvR 2) (hvR 3)).mp (hv_mem_adj 2).2)
    have e30 := hflip (i := 3) (j := 0) (m := 4) (by omega) (by omega) (by decide)
      (hv_mem_adj 3).2 h0_mem4
    by_cases h0 : c₁ ∈ B (v 0)
    · have h2 : c₁ ∉ B (v 2) := e02.mp h0
      have h4 : c₁ ∈ B (v 4) := by_contra fun h ↦ h2 (e24.mpr h)
      have h1 : c₁ ∉ B (v 1) := e41.mp h4; exact e30.mp (by_contra fun h ↦ h1 (e13.mpr h)) h0
    · have h2 : c₁ ∈ B (v 2) := by_contra fun h ↦ h0 (e02.mpr h)
      have h4 : c₁ ∉ B (v 4) := e24.mp h2
      have h1 : c₁ ∈ B (v 1) := by_contra fun h ↦ h4 (e41.mpr h); exact (e13.mp h1) (e30.mpr h0)
  · have hinj_le : ∀ k : ℕ, 5 ≤ k → k ≤ 10 → Set.InjOn v (Finset.range k : Set ℕ) :=
      fun k hk5 ↦ by
        induction k, hk5 using Nat.le_induction with
        | base => intro _; exact hinj5
        | succ k hk ih =>
          intro hk10; have hinjk := ih (by omega)
          have hk0 : v k ≠ v 0 := fun hloop ↦ by
            by_cases hk5' : k = 5; · exact hv50 (hk5' ▸ hloop)
            have hcard : ((Finset.range k).image v).card = k := by
              rw [Finset.card_image_of_injOn hinjk, Finset.card_range]
            have hle := hclosed_le
              (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hvR i)
              (fun h ↦ by rw [h, hR_card] at hcard; omega) (hclosed_of_loop hk hinjk hloop)
            omega
          intro i hi j hj hij; simp only [Finset.mem_coe, Finset.mem_range] at hi hj
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl <;>
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · exact hinjk (by simp [hik]) (by simp [hjk]) hij
          · exfalso; by_cases hi0 : i = 0; · exact hk0 (hi0 ▸ hij.symm)
            exact hnot_mid (by omega) hinjk i (Nat.pos_of_ne_zero hi0) hik hij.symm
          · exfalso; by_cases hj0 : j = 0; · exact hk0 (hj0 ▸ hij)
            exact hnot_mid (by omega) hinjk j (Nat.pos_of_ne_zero hj0) hjk hij
          · rfl
    have hinj10 := hinj_le 10 (by omega) (by omega)
    have hR_img10 : (Finset.range 10).image v = R := Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hvR i)
      (by rw [Finset.card_image_of_injOn hinj10, Finset.card_range, hR_card])
    have hv10_0 : v 10 = v 0 := by
      rcases Finset.mem_image.mp (hR_img10 ▸ hvR 10) with ⟨i, hi, hiv⟩; rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0; · subst hi0; exact hiv.symm
      exact (hnot_mid (by omega) hinj10 i (Nat.pos_of_ne_zero hi0) hi hiv.symm).elim
    have h91 : v 9 ≠ v 1 := fun h ↦ by
      have := hinj10 (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide : 9 < 10)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide : 1 < 10))) h
      omega
    have hNR0 : NR (v 0) = {v 9, v 1} := eq_pair_of_mem (hNR_card (hvR 0)) h91
      (hv10_0 ▸ (hNR_symm (hvR 9) (hvR 10)).mp (hv_mem_adj 9).2) (hv_mem_adj 0).2
    have hZ : ∀ i : ZMod 10, (i = 0 → i.val = 0 ∧ (i - 1).val = 9 ∧ (i + 1).val = 1) ∧
        (i ≠ 0 → ∃ j < 9, i.val = j + 1 ∧ (i - 1).val = j ∧
          ((j + 2 < 10 ∧ (i + 1).val = j + 2) ∨ (j = 8 ∧ (i + 1).val = 0))) := by decide
    obtain ⟨w, hwR, hw_inj, hw_NR⟩ : ∃ w : ZMod 10 → V,
        (∀ i, w i ∈ R) ∧ Function.Injective w ∧ (∀ i, NR (w i) = {w (i - 1), w (i + 1)}) := by
      refine ⟨fun i ↦ v i.val, fun i ↦ hvR i.val, fun i j h ↦ ZMod.val_injective 10
        (hinj10 (Finset.mem_coe.mpr (Finset.mem_range.mpr i.val_lt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j.val_lt)) h), fun i ↦ ?_⟩
      by_cases hi0 : i = 0
      · obtain ⟨h0, h1, h2⟩ := (hZ i).1 hi0; dsimp only; rw [h0, h1, h2, hNR0]
      · obtain ⟨j, _, h0, h1, h2 | h2⟩ := (hZ i).2 hi0
        · dsimp only; rw [h0, h1, h2.2, hv_NR j]
        · dsimp only; rw [h0, h1, h2.2, hv_NR j, h2.1, hv10_0]
    have hw_disj2 : ∀ i : ZMod 10, Disjoint (B (w i)) (B (w (i + 2))) := fun i ↦ by
      have hm1 : w (i + 1) ∈ NR (w i) := by rw [hw_NR i]; simp
      have hm2 : w (i + 1) ∈ NR (w (i + 2)) := by
        rw [hw_NR (i + 2), show i + 2 - 1 = i + 1 by ring]; simp
      have hna : ¬ H.Adj (w i) (w (i + 2)) := fun hadj ↦
        hC3_free (hwR i) (hwR (i + 2)) (hwR (i + 1)) hadj
          ((mem_neighborFinset H (w (i + 2)) (w (i + 1))).mp (Finset.mem_inter.mp hm2).1)
          ((mem_neighborFinset H (w i) (w (i + 1))).mp (Finset.mem_inter.mp hm1).1)
      have hne2 : i ≠ i + 2 := fun h ↦ (by decide : (2 : ZMod 10) ≠ 0) (by linear_combination -h)
      have hsp := hinter_split (hwR i) (hwR (i + 2)) (hw_inj.ne hne2) hna
      have hpos : 0 < (NR (w i) ∩ NR (w (i + 2))).card :=
        Finset.card_pos.mpr ⟨w (i + 1), Finset.mem_inter.mpr ⟨hm1, hm2⟩⟩
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hw_meet : ∀ {i j : ZMod 10}, j - i ∉ ({0, 1, 2, 8, 9} : Finset (ZMod 10)) →
        (B (w i) ∩ B (w j)).card = 1 := fun {i j} hnin ↦ by
      have h0 : j - i ≠ 0 := fun h ↦ hnin (by simp [h])
      have h1 : j - i ≠ 1 := fun h ↦ hnin (by simp [h])
      have h9 : j - i ≠ 9 := fun h ↦ hnin (by simp [h])
      have h2 : j - i ≠ 2 := fun h ↦ hnin (by simp [h])
      have h8 : j - i ≠ 8 := fun h ↦ hnin (by simp [h])
      have hij : i ≠ j := fun h ↦ h0 (sub_eq_zero.mpr h.symm)
      have hj_not : w j ∉ NR (w i) := by
        rw [hw_NR i, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have he := hw_inj h
        · exact h9 (by rw [he]; ring_nf; exact (by decide : (-1 : ZMod 10) = 9))
        · exact h1 (by rw [he]; ring)
      have hdis : Disjoint (NR (w i)) (NR (w j)) := by
        rw [hw_NR i, hw_NR j, Finset.disjoint_left]
        intro _ hz1 hz2; rw [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> have he := hw_inj h
        · exact h0 (by rw [show j - i = (j - 1) - (i - 1) by ring, sub_eq_zero.mpr he.symm])
        · exact h8 (by calc j - i = (j + 1) - (i - 1) - 2 := by ring
            _ = -2 := by rw [← he, sub_self, zero_sub]
            _ = 8 := by decide)
        · exact h2 (by calc j - i = (j - 1) - (i + 1) + 2 := by ring
            _ = 2 := by rw [he, sub_self, zero_add])
        · exact h0 (by rw [show j - i = (j + 1) - (i + 1) by ring, sub_eq_zero.mpr he.symm])
      have hsp := hinter_split (hwR i) (hwR j) (hw_inj.ne hij) fun hadj ↦
        hj_not (Finset.mem_inter.mpr ⟨(mem_neighborFinset H (w i) (w j)).mpr hadj, hwR j⟩)
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.card_empty, add_zero] at hsp; exact hsp
    have h50_card : (B (w 5) ∩ B (w 0)).card = 1 := hw_meet (by decide)
    obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp h50_card
    have hc₁_mem := hc₁_eq ▸ Finset.mem_singleton_self c₁
    have hc₁_5 := (Finset.mem_inter.mp hc₁_mem).1; have hc₁_0 := (Finset.mem_inter.mp hc₁_mem).2
    obtain ⟨c₂, hc₂_5, hc21, hB5_eq⟩ := pair_of_mem_card_two (hB_card (hwR 5)) hc₁_5
    have hc12 : c₁ ≠ c₂ := hc21.symm
    obtain ⟨d₀, hd₀_0, hd₀_c1, hB0_eq⟩ := pair_of_mem_card_two (hB_card (hwR 0)) hc₁_0
    have hd₀_c2 : d₀ ≠ c₂ := fun h ↦ hc12 (Finset.mem_singleton.mp
      (hc₁_eq ▸ Finset.mem_inter.mpr ⟨hc₂_5, h ▸ hd₀_0⟩)).symm
    have hdis_02 : Disjoint (B (w 0)) (B (w 2)) := hw_disj2 0
    have hdis_08 : Disjoint (B (w 0)) (B (w 8)) := by
      rw [show (0 : ZMod 10) = 8 + 2 by decide]; exact (hw_disj2 8).symm
    have hm_other : ∀ {i j : ZMod 10} {x y : V}, B (w i) = {x, y} →
        (B (w j) ∩ B (w i)).card = 1 → x ∉ B (w j) → y ∈ B (w j) := fun {i j x y} hBi hm hxnot ↦ by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hm]; omega)
      rw [Finset.mem_inter, hBi, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl <;> [exact (hxnot hz.1).elim; exact hz.1]
    have hc₂_2 : c₂ ∈ B (w 2) :=
      hm_other hB5_eq (by rw [Finset.inter_comm]; exact hw_meet (by decide))
        (fun h ↦ Finset.disjoint_left.mp hdis_02 hc₁_0 h)
    have hc₂_8 : c₂ ∈ B (w 8) :=
      hm_other hB5_eq (by rw [Finset.inter_comm]; exact hw_meet (by decide))
        (fun h ↦ Finset.disjoint_left.mp hdis_08 hc₁_0 h)
    obtain ⟨d₂, hd₂_2, hd₂_c2, hB2_eq⟩ := pair_of_mem_card_two (hB_card (hwR 2)) hc₂_2
    obtain ⟨d₈, hd₈_8, hd₈_c2, hB8_eq⟩ := pair_of_mem_card_two (hB_card (hwR 8)) hc₂_8
    have hd2_c1 : d₂ ≠ c₁ := fun h ↦ Finset.disjoint_left.mp hdis_02 hc₁_0 (h ▸ hd₂_2)
    have hd2_d0 : d₂ ≠ d₀ := fun h ↦ Finset.disjoint_left.mp hdis_02 hd₀_0 (h ▸ hd₂_2)
    have hd8_c1 : d₈ ≠ c₁ := fun h ↦ Finset.disjoint_left.mp hdis_08 hc₁_0 (h ▸ hd₈_8)
    have hd8_d0 : d₈ ≠ d₀ := fun h ↦ Finset.disjoint_left.mp hdis_08 hd₀_0 (h ▸ hd₈_8)
    have hd28 : d₂ ≠ d₈ := fun h ↦
      (hw_inj.ne (by decide)) (hB_inj (hwR 2) (hwR 8) (by rw [hB2_eq, hB8_eq, h]))
    have hC_eq : C = {c₁, c₂, d₀, d₂, d₈} := (Finset.eq_of_subset_of_card_le (fun _ hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hB_sub _ hc₁_5 | exact hB_sub _ hc₂_5 | exact hB_sub _ hd₀_0 |
          exact hB_sub _ hd₂_2 | exact hB_sub _ hd₈_8)
      (by rw [hC.card_eq, Finset.card_insert_of_notMem (by
          simp [hc12, hd₀_c1.symm, hd2_c1.symm, hd8_c1.symm]),
        Finset.card_insert_of_notMem (by simp [hd₀_c2.symm, hd₂_c2.symm, hd₈_c2.symm]),
        Finset.card_insert_of_notMem (by simp [hd2_d0.symm, hd8_d0.symm]),
        Finset.card_pair hd28])).symm
    have hnot_c2d : ∀ {j : ZMod 10}, j ≠ 2 → j ≠ 8 → c₂ ∈ B (w j) →
        d₂ ∉ B (w j) ∧ d₈ ∉ B (w j) := fun {j} hj2 hj8 hc2j ↦
      ⟨fun hd2j ↦ hj2 (hw_inj (hB_inj (hwR j) (hwR 2)
        ((eq_pair_of_mem (hB_card (hwR j)) hd₂_c2.symm hc2j hd2j).trans hB2_eq.symm))),
       fun hd8j ↦ hj8 (hw_inj (hB_inj (hwR j) (hwR 8)
        ((eq_pair_of_mem (hB_card (hwR j)) hd₈_c2.symm hc2j hd8j).trans hB8_eq.symm)))⟩
    have hB_forced : ∀ {j : ZMod 10}, c₁ ∉ B (w j) → c₂ ∈ B (w j) → d₂ ∉ B (w j) →
        d₈ ∉ B (w j) → B (w j) = {c₂, d₀} := fun {j} hnc1 hc2 hnd2 hnd8 ↦
      Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        have hzC := hB_sub (w j) hz; rw [hC_eq] at hzC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzC ⊢
        rcases hzC with h | h | h | h | h
        · exact (hnc1 (h ▸ hz)).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (hnd2 (h ▸ hz)).elim
        · exact (hnd8 (h ▸ hz)).elim) (by rw [hB_card (hwR j), Finset.card_pair hd₀_c2.symm])
    have hcontra : ∀ {p q : ZMod 10}, B (w p) = {c₂, d₀} → Disjoint (B (w q)) (B (w 5)) →
        Disjoint (B (w q)) (B (w p)) → (B (w q) ∩ B (w 0)).card = 1 → False := by
      intro p q hBp hdis5 hdisp hq0
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hq0]; omega)
      rw [Finset.mem_inter, hB0_eq, Finset.mem_insert, Finset.mem_singleton] at hz
      have hzC := hB_sub (w q) hz.1; rw [hC_eq] at hzC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
      rcases hzC with rfl | rfl | hz0 | rfl | rfl
      · exact Finset.disjoint_left.mp hdis5 hz.1 hc₁_5
      · exact Finset.disjoint_left.mp hdis5 hz.1 hc₂_5
      · rw [hz0] at hz; exact Finset.disjoint_left.mp hdisp hz.1
          (hBp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₀))
      · rcases hz.2 with h | h <;> [exact hd2_c1 h; exact hd2_d0 h]
      · rcases hz.2 with h | h <;> [exact hd8_c1 h; exact hd8_d0 h]
    have h15_card : (B (w 1) ∩ B (w 5)).card = 1 := hw_meet (by decide)
    by_cases hc₁_1 : c₁ ∈ B (w 1)
    · have hc₂_not_1 : c₂ ∉ B (w 1) := fun h ↦ by
        have hle := Finset.card_le_card (s := ({c₁, c₂} : Finset V)) (t := B (w 1) ∩ B (w 5))
          fun _ hz ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
        rw [h15_card, Finset.card_pair hc12] at hle; omega
      have hd₈_1 := hm_other hB8_eq (hw_meet (i := 1) (j := 8) (by decide)) hc₂_not_1
      have hdis_91 : Disjoint (B (w 9)) (B (w 1)) := by
        rw [show (1 : ZMod 10) = 9 + 2 by decide]; exact hw_disj2 9
      have hc₁_not_9 : c₁ ∉ B (w 9) := fun h ↦ Finset.disjoint_left.mp hdis_91 h hc₁_1
      have hd₈_not_9 : d₈ ∉ B (w 9) := fun h ↦ Finset.disjoint_left.mp hdis_91 h hd₈_1
      have hc₂_9 := hm_other hB5_eq (hw_meet (i := 9) (j := 5) (by decide)) hc₁_not_9
      exact hcontra (hB_forced hc₁_not_9 hc₂_9 (hnot_c2d (by decide) (by decide) hc₂_9).1 hd₈_not_9)
        (by rw [show (7 : ZMod 10) = 5 + 2 by decide]; exact (hw_disj2 5).symm)
        (by rw [show (9 : ZMod 10) = 7 + 2 by decide]; exact hw_disj2 7)
        (hw_meet (i := 7) (j := 0) (by decide))
    · have hc₂_1 := hm_other hB5_eq h15_card hc₁_1
      have hnd := hnot_c2d (by decide) (by decide) hc₂_1
      exact hcontra (hB_forced hc₁_1 hc₂_1 hnd.1 hnd.2)
        (by rw [show (5 : ZMod 10) = 3 + 2 by decide]; exact hw_disj2 3)
        (by rw [show (3 : ZMod 10) = 1 + 2 by decide]; exact (hw_disj2 1).symm)
        (hw_meet (i := 3) (j := 0) (by decide))

end Papers.arxiv_2308_11572

module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.Thrackles

/-!
# Bipartite Grid Counting Inequality for Segment Cuts

Bipartition extraction for non-independent cut shores and the four-quadrant grid-counting
inequality bounding vertex separators of the edge disjointness graph $D(P)$, adapted from the
proof of `\label{t:upconec}` in Section 2 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
*Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v1`).

## Main declarations

- **Cut-shore bipartition and grid partitions**:
  - `exists_bipartition_of_not_isIndepSet`.
  - `IsGridPart`, `isGridPart_def`, `isGridPart_iff`.
- **Grid-counting separator bound**:
  - `card_compl_union_ge_of_isGridPart`, `connectivityLowerBound_add_one_le_choose_two`.

## Source correspondence

- Section 2 (`Hamiltonicity.tex`, lines 331–352, proof of `\label{t:upconec}`):
  - Point-set bipartition from two disjoint segments in a cut shore:
    `exists_bipartition_of_not_isIndepSet`.
  - Four-quadrant grid partition and separator cardinality bound:
    `IsGridPart`, `card_compl_union_ge_of_isGridPart`.
  - Strict bound $\kappa_{\mathrm{lb}}(n) < \binom{n}{2}$ for $n \geq 3$:
    `connectivityLowerBound_add_one_le_choose_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

section GridCounting

private lemma eq_and_eq_of_segment_eq_of_disjoint {Q U : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQU : Disjoint Q U) {z₁ z₂ u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hz₁ : z₁ ∈ Q) (hz₂ : z₂ ∈ Q) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (hseg : segment ℝ z₁ u₁ = segment ℝ z₂ u₂) : z₁ = z₂ ∧ u₁ = u₂ := by
  have hp := (segment_eq_segment_iff (Finset.disjoint_iff_ne.mp hQU _ hz₁ _ hu₁)
    (Finset.disjoint_iff_ne.mp hQU _ hz₂ _ hu₂)).mp hseg
  refine ⟨?_, ?_⟩
  · rcases Set.mem_insert_iff.mp (hp ▸ Set.mem_insert z₁ {u₁}) with rfl | hz₁u₂
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hQU hz₁ (Set.mem_singleton_iff.mp hz₁u₂ ▸ hu₂))
  · rcases Set.mem_insert_iff.mp (hp ▸ Set.mem_insert_of_mem z₁ (Set.mem_singleton u₁)) with
      hu₁z₂ | hu₁u₂
    · exact False.elim (Finset.disjoint_left.mp hQU (hu₁z₂ ▸ hz₂) hu₁)
    · exact Set.mem_singleton_iff.mp hu₁u₂

private def embedBetween {U V P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hUP : U ⊆ P) (hVP : V ⊆ P) (hUV : Disjoint U V) : ↥(U ×ˢ V) ↪ SegmentOf P where
  toFun x := mkSegmentOf (hUP (Finset.mem_product.mp x.2).1) (hVP (Finset.mem_product.mp x.2).2)
    (Finset.disjoint_iff_ne.mp hUV _ (Finset.mem_product.mp x.2).1 _ (Finset.mem_product.mp x.2).2)
  inj' x₁ x₂ h := by
    obtain ⟨h1, h2⟩ := eq_and_eq_of_segment_eq_of_disjoint hUV
      (Finset.mem_product.mp x₁.2).1 (Finset.mem_product.mp x₂.2).1
      (Finset.mem_product.mp x₁.2).2 (Finset.mem_product.mp x₂.2).2
      (by simpa only [mkSegmentOf_val] using congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext h1 h2)

private noncomputable def segsBetween {U V P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hUP : U ⊆ P) (hVP : V ⊆ P) (hUV : Disjoint U V) : Finset (SegmentOf P) :=
  (U ×ˢ V).attach.map (embedBetween hUP hVP hUV)

private lemma card_segsBetween {U V P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hUP : U ⊆ P) (hVP : V ⊆ P) (hUV : Disjoint U V) :
    (segsBetween hUP hVP hUV).card = U.card * V.card := by
  rw [segsBetween, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma mem_segsBetween_iff {U V P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hUP : U ⊆ P) (hVP : V ⊆ P) (hUV : Disjoint U V) {t : SegmentOf P} :
    t ∈ segsBetween hUP hVP hUV ↔ ∃ u ∈ U, ∃ v ∈ V, t.1 = segment ℝ u v := by
  rw [segsBetween, Finset.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨x.1.1, (Finset.mem_product.mp x.2).1, x.1.2, (Finset.mem_product.mp x.2).2, rfl⟩
  · rintro ⟨u, hu, v, hv, ht⟩
    exact ⟨⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩, Finset.mem_attach _ _, SegmentOf.ext ht.symm⟩

private lemma segsBetween_comm {U V P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hUP : U ⊆ P) (hVP : V ⊆ P) (hUV : Disjoint U V) :
    segsBetween hUP hVP hUV = segsBetween hVP hUP hUV.symm := by
  ext t; rw [mem_segsBetween_iff, mem_segsBetween_iff]
  exact ⟨fun ⟨u, hu, v, hv, ht⟩ ↦ ⟨v, hv, u, hu, ht.trans (segment_symm ℝ u v)⟩,
    fun ⟨v, hv, u, hu, ht⟩ ↦ ⟨u, hu, v, hv, ht.trans (segment_symm ℝ v u)⟩⟩

private lemma sum_deg_segsBetween {Q U P : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (SegmentOf P)]
    (hQP : Q ⊆ P) (hUP : U ⊆ P) (hQU : Disjoint Q U)
    {E : Finset (SegmentOf P)} (hE : E ⊆ segsBetween hQP hUP hQU) :
    ∑ z ∈ Q.attach,
      (U.attach.filter (fun u ↦
        mkSegmentOf (hQP z.2) (hUP u.2) (Finset.disjoint_iff_ne.mp hQU _ z.2 _ u.2) ∈ E)).card =
      E.card := by
  let emb : ∀ z : ↥Q, ↥U ↪ SegmentOf P := fun z ↦
    { toFun := fun u ↦ mkSegmentOf (hQP z.2) (hUP u.2) (Finset.disjoint_iff_ne.mp hQU _ z.2 _ u.2)
      inj' := fun u₁ u₂ h ↦ Subtype.ext (eq_and_eq_of_segment_eq_of_disjoint hQU z.2 z.2 u₁.2 u₂.2
        (by simpa only [mkSegmentOf_val] using congrArg Subtype.val h)).2 }
  have hdisj : (Q.attach : Set ↥Q).PairwiseDisjoint
      (fun z ↦ (U.attach.filter (fun u ↦ emb z u ∈ E)).map (emb z)) := by
    intro z₁ _ z₂ _ hz₁₂
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hz₁₂ ?_
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp ht₁
    obtain ⟨u₂, _, heq⟩ := Finset.mem_map.mp ht₂
    have hseg : segment ℝ z₂.1 u₂.1 = segment ℝ z₁.1 u₁.1 := congrArg Subtype.val heq
    exact Subtype.ext (eq_and_eq_of_segment_eq_of_disjoint hQU z₂.2 z₁.2 u₂.2 u₁.2 hseg).1.symm
  have hbiUnion : Q.attach.biUnion
      (fun z ↦ (U.attach.filter (fun u ↦ emb z u ∈ E)).map (emb z)) = E := by
    ext t; rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨z, _, ht⟩; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.mem_filter.mp hu).2
    · intro ht; obtain ⟨z, hz, u, hu, ht_eq⟩ := (mem_segsBetween_iff hQP hUP hQU).mp (hE ht)
      have hmk : emb ⟨z, hz⟩ ⟨u, hu⟩ = t := SegmentOf.ext ht_eq.symm
      refine ⟨⟨z, hz⟩, Finset.mem_attach _ _, Finset.mem_map.mpr ⟨⟨u, hu⟩, ?_, hmk⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmk.symm ▸ ht⟩
  have hsum := Finset.card_biUnion hdisj
  rw [hbiUnion] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun z _ ↦ (Finset.card_map (emb z)).symm

private lemma corner_card_ineq {P Q U V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P)
    (hQP : Q ⊆ P) (hUP : U ⊆ P) (hVP : V ⊆ P)
    (hQU : Disjoint Q U) (hQV : Disjoint Q V) (hUV : Disjoint U V)
    {EU EV : Finset (SegmentOf P)}
    (hEU : EU ⊆ segsBetween hQP hUP hQU) (hEV : EV ⊆ segsBetween hQP hVP hQV)
    (hcross : ∀ e₁ ∈ EU, ∀ e₂ ∈ EV, ¬ Disjoint e₁.1 e₂.1) :
    V.card * EU.card + U.card * EV.card ≤ (Q.card + 1) * U.card * V.card := by
  classical
  let NU : ↥Q → Finset ↥U := fun z ↦
    U.attach.filter (fun u ↦
      mkSegmentOf (hQP z.2) (hUP u.2) (Finset.disjoint_iff_ne.mp hQU _ z.2 _ u.2) ∈ EU)
  let NV : ↥Q → Finset ↥V := fun z ↦
    V.attach.filter (fun v ↦
      mkSegmentOf (hQP z.2) (hVP v.2) (Finset.disjoint_iff_ne.mp hQV _ z.2 _ v.2) ∈ EV)
  have hsumU : ∑ z ∈ Q.attach, (NU z).card = EU.card := sum_deg_segsBetween hQP hUP hQU hEU
  have hsumV : ∑ z ∈ Q.attach, (NV z).card = EV.card := sum_deg_segsBetween hQP hVP hQV hEV
  let pairEmb : ↥Q → (↥U × ↥V) ↪ (↥Q × (↥U × ↥V)) := fun z ↦
    ⟨fun uv ↦ (z, uv), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let Spair : Finset (↥Q × (↥U × ↥V)) :=
    Q.attach.biUnion (fun z ↦ (NU z ×ˢ NV z).map (pairEmb z))
  have hSpair_disj : (Q.attach : Set ↥Q).PairwiseDisjoint
      (fun z ↦ (NU z ×ˢ NV z).map (pairEmb z)) := by
    intro z₁ _ z₂ _ hz₁₂
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hz₁₂ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hp₂
    exact (Prod.mk.inj heq).1.symm
  have hSpair_card : Spair.card = ∑ z ∈ Q.attach, (NU z).card * (NV z).card := by
    rw [Finset.card_biUnion hSpair_disj]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.card_map _).trans (Finset.card_product _ _)
  let π : ↥Spair → ↥U × ↥V := fun p ↦ p.1.2
  have hπ_inj : Function.Injective π := by
    rintro ⟨⟨z₁, u, v⟩, hp₁⟩ ⟨⟨z₂, u', v'⟩, hp₂⟩ heq
    dsimp only [π] at heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    suffices hz : z₁ = z₂ by subst hz; rfl
    by_contra hz_ne
    have hz_val_ne : z₁.1 ≠ z₂.1 := fun h ↦ hz_ne (Subtype.ext h)
    obtain ⟨_, _, hm₁⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨_, huv₁, heq₁⟩ := Finset.mem_map.mp hm₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁.symm
    obtain ⟨_, _, hm₂⟩ := Finset.mem_biUnion.mp hp₂
    obtain ⟨_, huv₂, heq₂⟩ := Finset.mem_map.mp hm₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂.symm
    have hu₁ := (Finset.mem_filter.mp (Finset.mem_product.mp huv₁).1).2
    have hv₁ := (Finset.mem_filter.mp (Finset.mem_product.mp huv₁).2).2
    have hu₂ := (Finset.mem_filter.mp (Finset.mem_product.mp huv₂).1).2
    have hv₂ := (Finset.mem_filter.mp (Finset.mem_product.mp huv₂).2).2
    have hcr : SegmentsCrossProperly z₁.1 u.1 z₂.1 v.1 :=
      (not_disjoint_segment_iff_cross hP (hQP z₁.2) (hUP u.2) (hQP z₂.2) (hVP v.2)
        (Finset.disjoint_iff_ne.mp hQU _ z₁.2 _ u.2) (Finset.disjoint_iff_ne.mp hQV _ z₂.2 _ v.2)
        hz_val_ne (Finset.disjoint_iff_ne.mp hQV _ z₁.2 _ v.2)
        (Finset.disjoint_iff_ne.mp hQU _ z₂.2 _ u.2).symm
        (Finset.disjoint_iff_ne.mp hUV _ u.2 _ v.2)).mp (hcross _ hu₁ _ hv₂)
    exact hcross _ hu₂ _ hv₁
      (disjoint_opposite_of_segmentsCrossProperly hP (hQP z₁.2) (hQP z₂.2) (hUP u.2) (hVP v.2) hcr)
  have hprod_le : ∑ z ∈ Q.attach, (NU z).card * (NV z).card ≤ U.card * V.card := by
    simpa only [Fintype.card_coe, Fintype.card_prod, hSpair_card] using
      Fintype.card_le_of_injective π hπ_inj
  have hnonneg : (0 : ℤ) ≤ ∑ z ∈ Q.attach,
      ((U.card : ℤ) - ((NU z).card : ℤ)) * ((V.card : ℤ) - ((NV z).card : ℤ)) :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (by have hle : (NU z).card ≤ U.card :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans U.card_attach.le
          omega)
      (by have hle : (NV z).card ≤ V.card :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans V.card_attach.le
          omega)
  have hexpand : (∑ z ∈ Q.attach,
      ((U.card : ℤ) - ((NU z).card : ℤ)) * ((V.card : ℤ) - ((NV z).card : ℤ))) =
      (Q.card : ℤ) * (U.card : ℤ) * (V.card : ℤ) -
        (V.card : ℤ) * (EU.card : ℤ) - (U.card : ℤ) * (EV.card : ℤ) +
        ((∑ z ∈ Q.attach, (NU z).card * (NV z).card : ℕ) : ℤ) := by
    have hterm : ∀ z : ↥Q,
        ((U.card : ℤ) - ((NU z).card : ℤ)) * ((V.card : ℤ) - ((NV z).card : ℤ)) =
          ((U.card : ℤ) * (V.card : ℤ) - (V.card : ℤ) * ((NU z).card : ℤ)) -
            (U.card : ℤ) * ((NV z).card : ℤ) + ((NU z).card * (NV z).card : ℕ) :=
      fun _ ↦ by push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, hsumU, hsumV]; ring
  have hprod_int : ((∑ z ∈ Q.attach, (NU z).card * (NV z).card : ℕ) : ℤ) ≤
      (U.card : ℤ) * (V.card : ℤ) := by exact_mod_cast hprod_le
  have hineq_int : (V.card : ℤ) * (EU.card : ℤ) + (U.card : ℤ) * (EV.card : ℤ) ≤
      ((Q.card : ℤ) + 1) * (U.card : ℤ) * (V.card : ℤ) := by linarith
  exact_mod_cast hineq_int

/-- If `D` is not an independent set of `segmentDisjointnessGraph P` on a general-position set
`P` and every segment in `C` meets every segment in `D`, then `P` admits a bipartition `(X₁, X₂)`
with parts of size at least `2` whose internal segments are disjoint from `C`. -/
theorem exists_bipartition_of_not_isIndepSet {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {C D : Finset (SegmentOf P)}
    (hCD : ∀ c ∈ C, ∀ d ∈ D, ¬ Disjoint c.1 d.1)
    (hD : ¬ (segmentDisjointnessGraph P).IsIndepSet (D : Set (SegmentOf P))) :
    ∃ (X₁ X₂ : Finset (EuclideanSpace ℝ (Fin 2))) (hX₁ : X₁ ⊆ P) (hX₂ : X₂ ⊆ P),
      Disjoint X₁ X₂ ∧ (∀ x ∈ P, x ∈ X₁ ∨ x ∈ X₂) ∧ 2 ≤ X₁.card ∧ 2 ≤ X₂.card ∧
      Disjoint (segsWithin hX₁) C ∧ Disjoint (segsWithin hX₂) C := by
  classical
  rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hD; push Not at hD
  obtain ⟨d₁, hd₁, d₂, hd₂, _, hadj⟩ := hD
  rw [segmentDisjointnessGraph_adj] at hadj
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀, hd₁_eq⟩ := mem_pointSegments_iff.mp d₁.2
  obtain ⟨r₀, hr₀, s₀, hs₀, hrs₀, hd₂_eq⟩ := mem_pointSegments_iff.mp d₂.2
  rw [hd₁_eq, hd₂_eq] at hadj
  have hne_pr : p₀ ≠ r₀ := fun h ↦
    Set.disjoint_left.mp hadj (left_mem_segment ℝ p₀ q₀) (h ▸ left_mem_segment ℝ r₀ s₀)
  have hne_ps : p₀ ≠ s₀ := fun h ↦
    Set.disjoint_left.mp hadj (left_mem_segment ℝ p₀ q₀) (h ▸ right_mem_segment ℝ r₀ s₀)
  have hne_qr : q₀ ≠ r₀ := fun h ↦
    Set.disjoint_left.mp hadj (right_mem_segment ℝ p₀ q₀) (h ▸ left_mem_segment ℝ r₀ s₀)
  have hne_qs : q₀ ≠ s₀ := fun h ↦
    Set.disjoint_left.mp hadj (right_mem_segment ℝ p₀ q₀) (h ▸ right_mem_segment ℝ r₀ s₀)
  have hnot_cr : ¬ SegmentsCrossProperly p₀ q₀ r₀ s₀ :=
    fun hcr ↦ hcr.not_disjoint_segment hadj
  rw [segmentsCrossProperly_iff_orientDet hP hp₀ hq₀ hr₀ hs₀] at hnot_cr
  have hgp := isInGeneralPosition_iff_orientDet_ne_zero.mp hP
  have hmul_or : 0 < orientDet p₀ q₀ r₀ * orientDet p₀ q₀ s₀ ∨
      0 < orientDet r₀ s₀ p₀ * orientDet r₀ s₀ q₀ := by
    by_cases h₁ : orientDet p₀ q₀ r₀ * orientDet p₀ q₀ s₀ < 0
    · right
      have h₂ : ¬ orientDet r₀ s₀ p₀ * orientDet r₀ s₀ q₀ < 0 := fun h₂ ↦ hnot_cr ⟨h₁, h₂⟩
      exact lt_of_le_of_ne (not_lt.mp h₂) (mul_ne_zero
        (hgp hr₀ hs₀ hp₀ hrs₀ hne_ps.symm hne_pr.symm)
        (hgp hr₀ hs₀ hq₀ hrs₀ hne_qs.symm hne_qr.symm)).symm
    · left
      exact lt_of_le_of_ne (not_lt.mp h₁) (mul_ne_zero
        (hgp hp₀ hq₀ hr₀ hpq₀ hne_qr hne_pr)
        (hgp hp₀ hq₀ hs₀ hpq₀ hne_qs hne_ps)).symm
  have orient_fix : ∀ (b₁ : SegmentOf P) (p' q' r s : EuclideanSpace ℝ (Fin 2)),
      p' ∈ P → q' ∈ P → p' ≠ q' → b₁.1 = segment ℝ p' q' →
      0 < orientDet p' q' r * orientDet p' q' s →
      ∃ (p q : EuclideanSpace ℝ (Fin 2)), p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ b₁.1 = segment ℝ p q ∧
        0 < orientDet p q r ∧ 0 < orientDet p q s := by
    intro b₁ p' q' r s hp' hq' hpq' hb₁ hpos
    rcases lt_or_gt_of_ne (show orientDet p' q' r ≠ 0 from fun h0 ↦ by
        rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos) with hneg | hpos_r
    · exact ⟨q', p', hq', hp', hpq'.symm, hb₁.trans (segment_symm ℝ p' q'),
        by rw [orientDet_swap_left]; linarith, by rw [orientDet_swap_left]; nlinarith⟩
    · exact ⟨p', q', hp', hq', hpq', hb₁, hpos_r, by nlinarith⟩
  obtain ⟨b₁, b₂, p, q, r, s, hb₁D, hb₂D, hp, hq, hr, hs, hpq, hrs, hb₁_eq, hb₂_eq,
      hr_pos, hs_pos⟩ : ∃ (b₁ b₂ : SegmentOf P) (p q r s : EuclideanSpace ℝ (Fin 2)),
        b₁ ∈ D ∧ b₂ ∈ D ∧ p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ s ∈ P ∧ p ≠ q ∧ r ≠ s ∧
        b₁.1 = segment ℝ p q ∧ b₂.1 = segment ℝ r s ∧
        0 < orientDet p q r ∧ 0 < orientDet p q s := by
    rcases hmul_or with hpos₁ | hpos₂
    · obtain ⟨p, q, hp, hq, hpq, hb₁, hr_pos, hs_pos⟩ :=
        orient_fix d₁ p₀ q₀ r₀ s₀ hp₀ hq₀ hpq₀ hd₁_eq hpos₁
      exact ⟨d₁, d₂, p, q, r₀, s₀, hd₁, hd₂, hp, hq, hr₀, hs₀, hpq, hrs₀, hb₁, hd₂_eq,
        hr_pos, hs_pos⟩
    · obtain ⟨p, q, hp, hq, hpq, hb₂, hr_pos, hs_pos⟩ :=
        orient_fix d₂ r₀ s₀ p₀ q₀ hr₀ hs₀ hrs₀ hd₂_eq hpos₂
      exact ⟨d₂, d₁, p, q, p₀, q₀, hd₂, hd₁, hp, hq, hp₀, hq₀, hpq, hpq₀, hb₂, hd₁_eq,
        hr_pos, hs_pos⟩
  let X₁ := P.filter (fun z ↦ 0 < orientDet p q z)
  let X₂ := P.filter (fun z ↦ ¬ 0 < orientDet p q z)
  have hX₁ : X₁ ⊆ P := Finset.filter_subset _ P; have hX₂ : X₂ ⊆ P := Finset.filter_subset _ P
  refine ⟨X₁, X₂, hX₁, hX₂, Finset.disjoint_filter.mpr (fun _ _ h₁ h₂ ↦ h₂ h₁),
    fun x hx ↦ (em (0 < orientDet p q x)).imp (fun h ↦ Finset.mem_filter.mpr ⟨hx, h⟩)
      (fun h ↦ Finset.mem_filter.mpr ⟨hx, h⟩),
    Finset.one_lt_card.mpr
      ⟨r, Finset.mem_filter.mpr ⟨hr, hr_pos⟩, s, Finset.mem_filter.mpr ⟨hs, hs_pos⟩, hrs⟩,
    Finset.one_lt_card.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [orientDet_self_mid]; exact lt_irrefl 0⟩,
       q, Finset.mem_filter.mpr ⟨hq, by rw [orientDet_self_right]; exact lt_irrefl 0⟩, hpq⟩,
    Finset.disjoint_left.mpr fun e heX₁ heC ↦ by
      obtain ⟨u, hu, v, hv, _, he_eq⟩ := (mem_segsWithin_iff hX₁).mp heX₁
      exact hCD e heC b₁ hb₁D (he_eq ▸ hb₁_eq ▸ (disjoint_segment_of_orientDet_pos
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2).symm),
    Finset.disjoint_left.mpr fun e heX₂ heC ↦ by
      obtain ⟨u, hu, v, hv, _, he_eq⟩ := (mem_segsWithin_iff hX₂).mp heX₂
      exact hCD e heC b₂ hb₂D (he_eq ▸ hb₂_eq ▸ disjoint_segments_of_orientDet_nonpos_pos
        (not_lt.mp (Finset.mem_filter.mp hu).2) (not_lt.mp (Finset.mem_filter.mp hv).2)
        hr_pos hs_pos)⟩

/-- A grid partition of `P` relative to disjoint segment sets `A, B` consists of two bipartitions
`(X₁, X₂)` and `(Y₁, Y₂)` of `P` with parts of size at least `2` such that every segment of `A`
meets every segment of `B`, no segment of `A` lies inside `X₁` or `X₂`, and no segment of `B` lies
inside `Y₁` or `Y₂`. -/
def IsGridPart (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (A B : Finset (SegmentOf P))
    (X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Disjoint A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a.1 b.1) ∧
    ∃ (hX₁ : X₁ ⊆ P) (hX₂ : X₂ ⊆ P) (hY₁ : Y₁ ⊆ P) (hY₂ : Y₂ ⊆ P),
      Disjoint X₁ X₂ ∧ (∀ x ∈ P, x ∈ X₁ ∨ x ∈ X₂) ∧ 2 ≤ X₁.card ∧ 2 ≤ X₂.card ∧
      Disjoint Y₁ Y₂ ∧ (∀ x ∈ P, x ∈ Y₁ ∨ x ∈ Y₂) ∧ 2 ≤ Y₁.card ∧ 2 ≤ Y₂.card ∧
      Disjoint (segsWithin hX₁) A ∧ Disjoint (segsWithin hX₂) A ∧
      Disjoint (segsWithin hY₁) B ∧ Disjoint (segsWithin hY₂) B

/-- Definitional unfolding of `IsGridPart`. -/
theorem isGridPart_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (A B : Finset (SegmentOf P))
    (X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsGridPart P A B X₁ X₂ Y₁ Y₂ =
      (Disjoint A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a.1 b.1) ∧
        ∃ (hX₁ : X₁ ⊆ P) (hX₂ : X₂ ⊆ P) (hY₁ : Y₁ ⊆ P) (hY₂ : Y₂ ⊆ P),
          Disjoint X₁ X₂ ∧ (∀ x ∈ P, x ∈ X₁ ∨ x ∈ X₂) ∧ 2 ≤ X₁.card ∧ 2 ≤ X₂.card ∧
          Disjoint Y₁ Y₂ ∧ (∀ x ∈ P, x ∈ Y₁ ∨ x ∈ Y₂) ∧ 2 ≤ Y₁.card ∧ 2 ≤ Y₂.card ∧
          Disjoint (segsWithin hX₁) A ∧ Disjoint (segsWithin hX₂) A ∧
          Disjoint (segsWithin hY₁) B ∧ Disjoint (segsWithin hY₂) B) := by
  rfl

/-- Equivalence unfolding `IsGridPart` into its partition and disjointness conditions. -/
theorem isGridPart_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {A B : Finset (SegmentOf P)}
    {X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsGridPart P A B X₁ X₂ Y₁ Y₂ ↔
      Disjoint A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a.1 b.1) ∧
        ∃ (hX₁ : X₁ ⊆ P) (hX₂ : X₂ ⊆ P) (hY₁ : Y₁ ⊆ P) (hY₂ : Y₂ ⊆ P),
          Disjoint X₁ X₂ ∧ (∀ x ∈ P, x ∈ X₁ ∨ x ∈ X₂) ∧ 2 ≤ X₁.card ∧ 2 ≤ X₂.card ∧
          Disjoint Y₁ Y₂ ∧ (∀ x ∈ P, x ∈ Y₁ ∨ x ∈ Y₂) ∧ 2 ≤ Y₁.card ∧ 2 ≤ Y₂.card ∧
          Disjoint (segsWithin hX₁) A ∧ Disjoint (segsWithin hX₂) A ∧
          Disjoint (segsWithin hY₁) B ∧ Disjoint (segsWithin hY₂) B := by
  exact Iff.rfl

private lemma isGridPart_swapX {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {A B : Finset (SegmentOf P)} {X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGridPart P A B X₁ X₂ Y₁ Y₂) : IsGridPart P A B X₂ X₁ Y₁ Y₂ :=
  let ⟨hAB, hcr, hX₁, hX₂, hY₁, hY₂, hdX, huX, hcX₁, hcX₂,
    hdY, huY, hcY₁, hcY₂, hsX₁, hsX₂, hsY₁, hsY₂⟩ := h
  ⟨hAB, hcr, hX₂, hX₁, hY₁, hY₂, hdX.symm, fun x hx ↦ (huX x hx).symm, hcX₂, hcX₁,
    hdY, huY, hcY₁, hcY₂, hsX₂, hsX₁, hsY₁, hsY₂⟩

private lemma isGridPart_swapY {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {A B : Finset (SegmentOf P)} {X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGridPart P A B X₁ X₂ Y₁ Y₂) : IsGridPart P A B X₁ X₂ Y₂ Y₁ :=
  let ⟨hAB, hcr, hX₁, hX₂, hY₁, hY₂, hdX, huX, hcX₁, hcX₂,
    hdY, huY, hcY₁, hcY₂, hsX₁, hsX₂, hsY₁, hsY₂⟩ := h
  ⟨hAB, hcr, hX₁, hX₂, hY₂, hY₁, hdX, huX, hcX₁, hcX₂,
    hdY.symm, fun x hx ↦ (huY x hx).symm, hcY₂, hcY₁, hsX₁, hsX₂, hsY₂, hsY₁⟩

private lemma isGridPart_transpose {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {A B : Finset (SegmentOf P)} {X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGridPart P A B X₁ X₂ Y₁ Y₂) : IsGridPart P B A Y₁ Y₂ X₁ X₂ :=
  let ⟨hAB, hcr, hX₁, hX₂, hY₁, hY₂, hdX, huX, hcX₁, hcX₂,
    hdY, huY, hcY₁, hcY₂, hsX₁, hsX₂, hsY₁, hsY₂⟩ := h
  ⟨hAB.symm, fun b hb a ha hdisj ↦ hcr a ha b hb hdisj.symm,
    hY₁, hY₂, hX₁, hX₂, hdY, huY, hcY₁, hcY₂, hdX, huX, hcX₁, hcX₂, hsY₁, hsY₂, hsX₁, hsX₂⟩

private lemma choose_two_grid_identity (a b c d : ℕ) :
    (a + b).choose 2 + (c + d).choose 2 + a * c + b * d =
      (a + c).choose 2 + (b + d).choose 2 + a * b + c * d := by
  suffices h : 2 * (((a + b).choose 2 + (c + d).choose 2 + a * c + b * d : ℕ) : ℤ) =
      2 * (((a + c).choose 2 + (b + d).choose 2 + a * b + c * d : ℕ) : ℤ) by
    have hnat : 2 * ((a + b).choose 2 + (c + d).choose 2 + a * c + b * d) =
        2 * ((a + c).choose 2 + (b + d).choose 2 + a * b + c * d) := by exact_mod_cast h
    omega
  push_cast
  have h1 := two_mul_choose_two_int (a + b); have h2 := two_mul_choose_two_int (c + d)
  have h3 := two_mul_choose_two_int (a + c); have h4 := two_mul_choose_two_int (b + d)
  push_cast at h1 h2 h3 h4
  linarith [show ((a : ℤ) + b) * (a + b - 1) + (c + d) * (c + d - 1) + 2 * a * c + 2 * b * d =
      (a + c) * (a + c - 1) + (b + d) * (b + d - 1) + 2 * a * b + 2 * c * d by ring]

private lemma grid_algebraic_step_int {a b c d t eb el er : ℤ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hY₁ : 2 ≤ a + c) (hY₂ : 2 ≤ b + d)
    (had : a ≤ d) (hbd : b ≤ d) (hcd : c ≤ d) (hbc : b ≤ c) (hc1 : 1 ≤ c)
    (hc11 : c * t + b * el ≤ (a + 1) * b * c) (hc21 : a * eb + d * el ≤ (c + 1) * a * d)
    (hc22 : b * eb + c * er ≤ (d + 1) * b * c) (heb : eb ≤ c * d) :
    t + eb + el + er ≤ a + b + c + d - 2 + a * b + c * d := by
  have hd1 : 1 ≤ d := hc1.trans hcd
  have hm1 := mul_le_mul_of_nonneg_left hc11 (by omega : 0 ≤ d)
  have hm2 := mul_le_mul_of_nonneg_left hc21 (by omega : 0 ≤ c - b)
  have hm3 := mul_le_mul_of_nonneg_left hc22 (by omega : 0 ≤ d)
  have hm4 := mul_le_mul_of_nonneg_left heb
    (mul_nonneg (by omega : 0 ≤ c - b) (by omega : 0 ≤ d - a))
  have hlhs : d * (c * t + b * el) + (c - b) * (a * eb + d * el) +
      d * (b * eb + c * er) + (c - b) * (d - a) * eb = c * d * (t + eb + el + er) := by ring
  have hrhs : (a + b + c + d - 2 + a * b + c * d) * (c * d) -
      (d * ((a + 1) * b * c) + (c - b) * ((c + 1) * a * d) +
        d * ((d + 1) * b * c) + (c - b) * (d - a) * (c * d)) =
      d * (c * (c - 2) + c * (d - b) + a * b) := by ring
  have hrem : 0 ≤ d * (c * (c - 2) + c * (d - b) + a * b) := by
    refine mul_nonneg (by omega) ?_
    rcases (show c = 1 ∨ 2 ≤ c by omega) with rfl | hc2
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · nlinarith [mul_nonneg ha0 hb0]
      · omega
    · have h1 : 0 ≤ c * (c - 2) := mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ c * (d - b) := mul_nonneg (by omega) (by omega)
      have h3 : 0 ≤ a * b := mul_nonneg ha0 hb0
      linarith
  have hprod : c * d * (t + eb + el + er) ≤
      (a + b + c + d - 2 + a * b + c * d) * (c * d) := by linarith
  have hcd_pos : 0 < c * d := mul_pos (by omega) (by omega)
  nlinarith

private lemma grid_algebraic_step {a b c d t eb el er : ℕ}
    (hY₁ : 2 ≤ a + c) (hY₂ : 2 ≤ b + d)
    (had : a ≤ d) (hbd : b ≤ d) (hcd : c ≤ d) (hbc : b ≤ c) (hc1 : 1 ≤ c)
    (hc11 : c * t + b * el ≤ (a + 1) * b * c) (hc21 : a * eb + d * el ≤ (c + 1) * a * d)
    (hc22 : b * eb + c * er ≤ (d + 1) * b * c) (heb : eb ≤ c * d) :
    t + eb + el + er ≤ (a + b + c + d - 2) + a * b + c * d := by
  have hn2 : 2 ≤ a + b + c + d := by omega
  have hint := grid_algebraic_step_int (a := a) (b := b) (c := c) (d := d)
    (t := t) (eb := eb) (el := el) (er := er)
    (Nat.cast_nonneg a) (Nat.cast_nonneg b) (by exact_mod_cast hY₁) (by exact_mod_cast hY₂)
    (by exact_mod_cast had) (by exact_mod_cast hbd) (by exact_mod_cast hcd)
    (by exact_mod_cast hbc) (by exact_mod_cast hc1)
    (by exact_mod_cast hc11) (by exact_mod_cast hc21) (by exact_mod_cast hc22)
    (by exact_mod_cast heb)
  have hcast : ((a + b + c + d - 2 : ℕ) : ℤ) = (a : ℤ) + b + c + d - 2 := by
    rw [Nat.cast_sub hn2]; push_cast; ring
  have hcast' : ((t + eb + el + er : ℕ) : ℤ) ≤
      ((a + b + c + d - 2 + a * b + c * d : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hcast'

private lemma segsWithin_inter_subset_segsBetween
    {P X Y₁ Y₂ Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] [DecidableEq (SegmentOf P)]
    (hX : X ⊆ P) (hY₁ : Y₁ ⊆ P) (hY₂ : Y₂ ⊆ P) (hQ₁ : Q₁ ⊆ P) (hQ₂ : Q₂ ⊆ P)
    (hdQ : Disjoint Q₁ Q₂) (huQ : Q₁ ∪ Q₂ = X) (hQ₁Y₁ : Q₁ ⊆ Y₁) (hQ₂Y₂ : Q₂ ⊆ Y₂)
    {B : Finset (SegmentOf P)}
    (hsY₁ : Disjoint (segsWithin hY₁) B) (hsY₂ : Disjoint (segsWithin hY₂) B) :
    segsWithin hX ∩ B ⊆ segsBetween hQ₁ hQ₂ hdQ ∩ B := by
  intro e he
  obtain ⟨heX, heB⟩ := Finset.mem_inter.mp he
  refine Finset.mem_inter.mpr ⟨?_, heB⟩
  obtain ⟨u, hu, v, hv, huv, he_eq⟩ := (mem_segsWithin_iff hX).mp heX
  rw [← huQ] at hu hv
  rcases Finset.mem_union.mp hu with hu₁ | hu₂ <;> rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact False.elim (Finset.disjoint_left.mp hsY₁
      ((mem_segsWithin_iff hY₁).mpr ⟨u, hQ₁Y₁ hu₁, v, hQ₁Y₁ hv₁, huv, he_eq⟩) heB)
  · exact (mem_segsBetween_iff hQ₁ hQ₂ hdQ).mpr ⟨u, hu₁, v, hv₂, he_eq⟩
  · exact (mem_segsBetween_iff hQ₁ hQ₂ hdQ).mpr ⟨v, hv₁, u, hu₂, he_eq.trans (segment_symm ℝ u v)⟩
  · exact False.elim (Finset.disjoint_left.mp hsY₂
      ((mem_segsWithin_iff hY₂).mpr ⟨u, hQ₂Y₂ hu₂, v, hQ₂Y₂ hv₂, huv, he_eq⟩) heB)

private lemma disjoint_segsBetween_segsWithin
    {P U₁ U₂ X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hU₁ : U₁ ⊆ P) (hU₂ : U₂ ⊆ P) (hX : X ⊆ P) (hdU : Disjoint U₁ U₂)
    (hdisj : Disjoint U₁ X ∨ Disjoint U₂ X) :
    Disjoint (segsBetween hU₁ hU₂ hdU) (segsWithin hX) := by
  refine Finset.disjoint_left.mpr fun e heB heW ↦ ?_
  obtain ⟨u, hu, v, hv, he_eq⟩ := (mem_segsBetween_iff hU₁ hU₂ hdU).mp heB
  obtain ⟨x, hx, y, hy, hxy, he_eq'⟩ := (mem_segsWithin_iff hX).mp heW
  have hp := (segment_eq_segment_iff (Finset.disjoint_iff_ne.mp hdU _ hu _ hv) hxy).mp
    (he_eq.symm.trans he_eq')
  rcases hdisj with hd₁ | hd₂
  · have huMem : u ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) := hp ▸ Set.mem_insert u {v}
    rcases Set.mem_insert_iff.mp huMem with rfl | huy
    · exact Finset.disjoint_left.mp hd₁ hu hx
    · exact Finset.disjoint_left.mp hd₁ hu (Set.mem_singleton_iff.mp huy ▸ hy)
  · have hvMem : v ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hp ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
    rcases Set.mem_insert_iff.mp hvMem with rfl | hvy
    · exact Finset.disjoint_left.mp hd₂ hv hx
    · exact Finset.disjoint_left.mp hd₂ hv (Set.mem_singleton_iff.mp hvy ▸ hy)

private lemma segsBetween_subset_segsWithin {P U V W : Finset (EuclideanSpace ℝ (Fin 2))}
    (hUP : U ⊆ P) (hVP : V ⊆ P) (hWP : W ⊆ P) (hUV : Disjoint U V)
    (hUW : U ⊆ W) (hVW : V ⊆ W) :
    segsBetween hUP hVP hUV ⊆ segsWithin hWP := fun e he ↦ by
  obtain ⟨u, hu, v, hv, he_eq⟩ := (mem_segsBetween_iff hUP hVP hUV).mp he
  exact (mem_segsWithin_iff hWP).mpr ⟨u, hUW hu, v, hVW hv,
    Finset.disjoint_iff_ne.mp hUV _ hu _ hv, he_eq⟩

private lemma card_compl_union_ge_of_isGridPart_norm {P : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (SegmentOf P)]
    (hP : IsInGeneralPosition P) (hn : 5 ≤ P.card)
    {A B : Finset (SegmentOf P)} {X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG : IsGridPart P A B X₁ X₂ Y₁ Y₂)
    (had : (X₁ ∩ Y₁).card ≤ (X₂ ∩ Y₂).card) (hbd : (X₁ ∩ Y₂).card ≤ (X₂ ∩ Y₂).card)
    (hcd : (X₂ ∩ Y₁).card ≤ (X₂ ∩ Y₂).card) (hbc : (X₁ ∩ Y₂).card ≤ (X₂ ∩ Y₁).card) :
    connectivityLowerBound P.card ≤ (Finset.univ \ (A ∪ B)).card := by
  classical
  rcases hG with ⟨hAB, hcr, hX₁, hX₂, hY₁, hY₂, hdX, huX_mem, hcX₁, hcX₂,
    hdY, huY_mem, hcY₁, hcY₂, hsX₁, hsX₂, hsY₁, hsY₂⟩
  have huX : X₁ ∪ X₂ = P := Finset.Subset.antisymm (Finset.union_subset hX₁ hX₂)
    (fun x hx ↦ Finset.mem_union.mpr (huX_mem x hx))
  have huY : Y₁ ∪ Y₂ = P := Finset.Subset.antisymm (Finset.union_subset hY₁ hY₂)
    (fun x hx ↦ Finset.mem_union.mpr (huY_mem x hx))
  have hQ₁₁ : X₁ ∩ Y₁ ⊆ P := Finset.inter_subset_left.trans hX₁
  have hQ₁₂ : X₁ ∩ Y₂ ⊆ P := Finset.inter_subset_left.trans hX₁
  have hQ₂₁ : X₂ ∩ Y₁ ⊆ P := Finset.inter_subset_left.trans hX₂
  have hQ₂₂ : X₂ ∩ Y₂ ⊆ P := Finset.inter_subset_left.trans hX₂
  have hd_11_12 : Disjoint (X₁ ∩ Y₁) (X₁ ∩ Y₂) :=
    hdY.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd_21_22 : Disjoint (X₂ ∩ Y₁) (X₂ ∩ Y₂) :=
    hdY.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd_11_21 : Disjoint (X₁ ∩ Y₁) (X₂ ∩ Y₁) :=
    hdX.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd_12_22 : Disjoint (X₁ ∩ Y₂) (X₂ ∩ Y₂) :=
    hdX.mono Finset.inter_subset_left Finset.inter_subset_left
  have hu_X₁ : (X₁ ∩ Y₁) ∪ (X₁ ∩ Y₂) = X₁ := by
    rw [← Finset.inter_union_distrib_left, huY, Finset.inter_eq_left.mpr hX₁]
  have hu_X₂ : (X₂ ∩ Y₁) ∪ (X₂ ∩ Y₂) = X₂ := by
    rw [← Finset.inter_union_distrib_left, huY, Finset.inter_eq_left.mpr hX₂]
  let ST := segsBetween hQ₁₁ hQ₁₂ hd_11_12; let SB := segsBetween hQ₂₁ hQ₂₂ hd_21_22
  let SL := segsBetween hQ₁₁ hQ₂₁ hd_11_21; let SR := segsBetween hQ₁₂ hQ₂₂ hd_12_22
  let ET := ST ∩ B; let EB := SB ∩ B; let EL := SL ∩ A; let ER := SR ∩ A
  have hBX₁ := segsWithin_inter_subset_segsBetween hX₁ hY₁ hY₂ hQ₁₁ hQ₁₂ hd_11_12 hu_X₁
    Finset.inter_subset_right Finset.inter_subset_right hsY₁ hsY₂
  have hBX₂ := segsWithin_inter_subset_segsBetween hX₂ hY₁ hY₂ hQ₂₁ hQ₂₂ hd_21_22 hu_X₂
    Finset.inter_subset_right Finset.inter_subset_right hsY₁ hsY₂
  have hET_sub : ET ⊆ segsWithin hX₁ := Finset.inter_subset_left.trans
    (segsBetween_subset_segsWithin hQ₁₁ hQ₁₂ hX₁ hd_11_12
      Finset.inter_subset_left Finset.inter_subset_left)
  have hEB_sub : EB ⊆ segsWithin hX₂ := Finset.inter_subset_left.trans
    (segsBetween_subset_segsWithin hQ₂₁ hQ₂₂ hX₂ hd_21_22
      Finset.inter_subset_left Finset.inter_subset_left)
  have hSL_sub_Y₁ : SL ⊆ segsWithin hY₁ := segsBetween_subset_segsWithin hQ₁₁ hQ₂₁ hY₁ hd_11_21
    Finset.inter_subset_right Finset.inter_subset_right
  have hSR_sub_Y₂ : SR ⊆ segsWithin hY₂ := segsBetween_subset_segsWithin hQ₁₂ hQ₂₂ hY₂ hd_12_22
    Finset.inter_subset_right Finset.inter_subset_right
  let W₁ := segsWithin hX₁ \ ET; let W₂ := segsWithin hX₂ \ EB
  let W₃ := SL \ EL; let W₄ := SR \ ER
  have hW_union_sub : W₁ ∪ W₂ ∪ W₃ ∪ W₄ ⊆ Finset.univ \ (A ∪ B) := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · intro e he; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun h ↦ (Finset.mem_union.mp h).elim
        (Finset.disjoint_left.mp hsX₁ h1) (fun hb ↦ h2 (hBX₁ (Finset.mem_inter.mpr ⟨h1, hb⟩)))⟩
    · intro e he; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun h ↦ (Finset.mem_union.mp h).elim
        (Finset.disjoint_left.mp hsX₂ h1) (fun hb ↦ h2 (hBX₂ (Finset.mem_inter.mpr ⟨h1, hb⟩)))⟩
    · intro e he; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun h ↦ (Finset.mem_union.mp h).elim
        (fun ha ↦ h2 (Finset.mem_inter.mpr ⟨h1, ha⟩))
        (Finset.disjoint_left.mp hsY₁ (hSL_sub_Y₁ h1))⟩
    · intro e he; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun h ↦ (Finset.mem_union.mp h).elim
        (fun ha ↦ h2 (Finset.mem_inter.mpr ⟨h1, ha⟩))
        (Finset.disjoint_left.mp hsY₂ (hSR_sub_Y₂ h1))⟩
  have hW_card : (W₁ ∪ W₂ ∪ W₃ ∪ W₄).card = W₁.card + W₂.card + W₃.card + W₄.card := by
    have hd12_3 : Disjoint (W₁ ∪ W₂) W₃ := Finset.disjoint_union_left.mpr
      ⟨(disjoint_segsBetween_segsWithin hQ₁₁ hQ₂₁ hX₁ hd_11_21
          (.inr (hdX.symm.mono_left Finset.inter_subset_left))).symm.mono
          Finset.sdiff_subset Finset.sdiff_subset,
       (disjoint_segsBetween_segsWithin hQ₁₁ hQ₂₁ hX₂ hd_11_21
          (.inl (hdX.mono_left Finset.inter_subset_left))).symm.mono
          Finset.sdiff_subset Finset.sdiff_subset⟩
    have hd123_4 : Disjoint (W₁ ∪ W₂ ∪ W₃) W₄ := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨(disjoint_segsBetween_segsWithin hQ₁₂ hQ₂₂ hX₁ hd_12_22
            (.inr (hdX.symm.mono_left Finset.inter_subset_left))).symm.mono
            Finset.sdiff_subset Finset.sdiff_subset,
         (disjoint_segsBetween_segsWithin hQ₁₂ hQ₂₂ hX₂ hd_12_22
            (.inl (hdX.mono_left Finset.inter_subset_left))).symm.mono
            Finset.sdiff_subset Finset.sdiff_subset⟩,
       ((disjoint_segsWithin hY₁ hY₂ hdY).mono hSL_sub_Y₁ hSR_sub_Y₂).mono
         Finset.sdiff_subset Finset.sdiff_subset⟩
    rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint
        ((disjoint_segsWithin hX₁ hX₂ hdX).mono Finset.sdiff_subset Finset.sdiff_subset)]
  have hab_eq : X₁.card = (X₁ ∩ Y₁).card + (X₁ ∩ Y₂).card := by
    nth_rw 1 [← hu_X₁]; exact Finset.card_union_of_disjoint hd_11_12
  have hcd_eq : X₂.card = (X₂ ∩ Y₁).card + (X₂ ∩ Y₂).card := by
    nth_rw 1 [← hu_X₂]; exact Finset.card_union_of_disjoint hd_21_22
  have hn_eq : P.card = (X₁ ∩ Y₁).card + (X₁ ∩ Y₂).card + (X₂ ∩ Y₁).card + (X₂ ∩ Y₂).card := by
    have hP_card : P.card = X₁.card + X₂.card := by rw [← huX, Finset.card_union_of_disjoint hdX]
    omega
  have hW₁_c : W₁.card + ET.card = ((X₁ ∩ Y₁).card + (X₁ ∩ Y₂).card).choose 2 := by
    rw [← hab_eq, ← card_segsWithin hX₁]; exact Finset.card_sdiff_add_card_eq_card hET_sub
  have hW₂_c : W₂.card + EB.card = ((X₂ ∩ Y₁).card + (X₂ ∩ Y₂).card).choose 2 := by
    rw [← hcd_eq, ← card_segsWithin hX₂]; exact Finset.card_sdiff_add_card_eq_card hEB_sub
  have hW₃_c : W₃.card + EL.card = (X₁ ∩ Y₁).card * (X₂ ∩ Y₁).card := by
    rw [← card_segsBetween hQ₁₁ hQ₂₁ hd_11_21]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hW₄_c : W₄.card + ER.card = (X₁ ∩ Y₂).card * (X₂ ∩ Y₂).card := by
    rw [← card_segsBetween hQ₁₂ hQ₂₂ hd_12_22]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hS₀_sum :
      ((X₁ ∩ Y₁).card + (X₂ ∩ Y₁).card).choose 2 + ((X₁ ∩ Y₂).card + (X₂ ∩ Y₂).card).choose 2 +
        (X₁ ∩ Y₁).card * (X₁ ∩ Y₂).card + (X₂ ∩ Y₁).card * (X₂ ∩ Y₂).card ≤
      (Finset.univ \ (A ∪ B)).card + (ET.card + EB.card + EL.card + ER.card) := by
    have hle := Finset.card_le_card hW_union_sub; rw [hW_card] at hle
    have hid := choose_two_grid_identity (X₁ ∩ Y₁).card (X₁ ∩ Y₂).card
      (X₂ ∩ Y₁).card (X₂ ∩ Y₂).card
    omega
  have hconv : connectivityLowerBound P.card + (P.card - 2) ≤
      ((X₁ ∩ Y₁).card + (X₂ ∩ Y₁).card).choose 2 +
        ((X₁ ∩ Y₂).card + (X₂ ∩ Y₂).card).choose 2 := by
    have h1 := connectivityLowerBound_le_add_choose_two
      ((X₁ ∩ Y₁).card + (X₂ ∩ Y₁).card) ((X₁ ∩ Y₂).card + (X₂ ∩ Y₂).card)
    have h2 : ((X₁ ∩ Y₁).card + (X₂ ∩ Y₁).card) + ((X₁ ∩ Y₂).card + (X₂ ∩ Y₂).card) + 2 =
        P.card + 2 := by omega
    rwa [h2, connectivityLowerBound_add_two (by omega)] at h1
  have hET_le : ET.card ≤ (X₁ ∩ Y₁).card * (X₁ ∩ Y₂).card :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_segsBetween hQ₁₁ hQ₁₂ hd_11_12).le
  have hEB_le : EB.card ≤ (X₂ ∩ Y₁).card * (X₂ ∩ Y₂).card :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_segsBetween hQ₂₁ hQ₂₂ hd_21_22).le
  have hEL_le : EL.card ≤ (X₁ ∩ Y₁).card * (X₂ ∩ Y₁).card :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_segsBetween hQ₁₁ hQ₂₁ hd_11_21).le
  have hER_le : ER.card ≤ (X₁ ∩ Y₂).card * (X₂ ∩ Y₂).card :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_segsBetween hQ₁₂ hQ₂₂ hd_12_22).le
  rcases Nat.eq_zero_or_pos (X₂ ∩ Y₁).card with hc0 | hc1
  · have hb0 : (X₁ ∩ Y₂).card = 0 := by omega
    rw [hb0, mul_zero] at hET_le; rw [hc0, zero_mul] at hEB_le
    rw [hc0, mul_zero] at hEL_le; rw [hb0, zero_mul] at hER_le; omega
  · have hd_12_21 : Disjoint (X₁ ∩ Y₂) (X₂ ∩ Y₁) :=
      hdX.mono Finset.inter_subset_left Finset.inter_subset_left
    have hd_22_11 : Disjoint (X₂ ∩ Y₂) (X₁ ∩ Y₁) :=
      hdX.symm.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcrBA : ∀ {E₁ E₂ : Finset (SegmentOf P)}, E₁ ⊆ B → E₂ ⊆ A →
        ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, ¬ Disjoint e₁.1 e₂.1 :=
      fun h₁ h₂ e₁ he₁ e₂ he₂ d ↦ hcr e₂ (h₂ he₂) e₁ (h₁ he₁) d.symm
    have hc11 : (X₂ ∩ Y₁).card * ET.card + (X₁ ∩ Y₂).card * EL.card ≤
        ((X₁ ∩ Y₁).card + 1) * (X₁ ∩ Y₂).card * (X₂ ∩ Y₁).card :=
      corner_card_ineq hP hQ₁₁ hQ₁₂ hQ₂₁ hd_11_12 hd_11_21 hd_12_21 Finset.inter_subset_left
        Finset.inter_subset_left (hcrBA Finset.inter_subset_right Finset.inter_subset_right)
    have hc21 : (X₁ ∩ Y₁).card * EB.card + (X₂ ∩ Y₂).card * EL.card ≤
        ((X₂ ∩ Y₁).card + 1) * (X₁ ∩ Y₁).card * (X₂ ∩ Y₂).card := by
      have h := corner_card_ineq hP hQ₂₁ hQ₂₂ hQ₁₁ hd_21_22 hd_11_21.symm hd_22_11
        Finset.inter_subset_left (Finset.inter_subset_left.trans_eq
          (segsBetween_comm hQ₁₁ hQ₂₁ hd_11_21))
        (hcrBA Finset.inter_subset_right Finset.inter_subset_right)
      linarith
    have hc22 : (X₁ ∩ Y₂).card * EB.card + (X₂ ∩ Y₁).card * ER.card ≤
        ((X₂ ∩ Y₂).card + 1) * (X₁ ∩ Y₂).card * (X₂ ∩ Y₁).card := by
      have h := corner_card_ineq hP hQ₂₂ hQ₂₁ hQ₁₂ hd_21_22.symm hd_12_22.symm hd_12_21.symm
        (Finset.inter_subset_left.trans_eq (segsBetween_comm hQ₂₁ hQ₂₂ hd_21_22))
        (Finset.inter_subset_left.trans_eq (segsBetween_comm hQ₁₂ hQ₂₂ hd_12_22))
        (hcrBA Finset.inter_subset_right Finset.inter_subset_right)
      linarith
    have hac_ge : 2 ≤ (X₁ ∩ Y₁).card + (X₂ ∩ Y₁).card := by
      have hu_Y₁ : (X₁ ∩ Y₁) ∪ (X₂ ∩ Y₁) = Y₁ := by
        rw [← Finset.union_inter_distrib_right, huX, Finset.inter_eq_right.mpr hY₁]
      rwa [← Finset.card_union_of_disjoint hd_11_21, hu_Y₁]
    have hbd_ge : 2 ≤ (X₁ ∩ Y₂).card + (X₂ ∩ Y₂).card := by
      have hu_Y₂ : (X₁ ∩ Y₂) ∪ (X₂ ∩ Y₂) = Y₂ := by
        rw [← Finset.union_inter_distrib_right, huX, Finset.inter_eq_right.mpr hY₂]
      rwa [← Finset.card_union_of_disjoint hd_12_22, hu_Y₂]
    have hstep := grid_algebraic_step hac_ge hbd_ge had hbd hcd hbc hc1 hc11 hc21 hc22 hEB_le
    rw [← hn_eq] at hstep; omega

/-- Grid-counting separator bound: for `5 ≤ P.card` in general position and any grid partition
`IsGridPart P A B X₁ X₂ Y₁ Y₂`, at least `connectivityLowerBound P.card` segments lie outside
`A ∪ B`. -/
theorem card_compl_union_ge_of_isGridPart {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hn : 5 ≤ P.card)
    {A B : Finset (SegmentOf P)} {X₁ X₂ Y₁ Y₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG : IsGridPart P A B X₁ X₂ Y₁ Y₂) :
    connectivityLowerBound P.card ≤ (Finset.univ \ (A ∪ B)).card := by
  have hstep1 : ∃ X₁' X₂' Y₁' Y₂', IsGridPart P A B X₁' X₂' Y₁' Y₂' ∧
      max (X₁' ∩ Y₁').card (X₁' ∩ Y₂').card ≤ max (X₂' ∩ Y₁').card (X₂' ∩ Y₂').card := by
    rcases le_total (max (X₁ ∩ Y₁).card (X₁ ∩ Y₂).card) (max (X₂ ∩ Y₁).card (X₂ ∩ Y₂).card)
      with h | h
    · exact ⟨X₁, X₂, Y₁, Y₂, hG, h⟩
    · exact ⟨X₂, X₁, Y₁, Y₂, isGridPart_swapX hG, h⟩
  obtain ⟨X₁', X₂', Y₁', Y₂', hG₁, hmax⟩ := hstep1
  have hstep2 : ∃ U₁ U₂ V₁ V₂, IsGridPart P A B U₁ U₂ V₁ V₂ ∧
      (U₁ ∩ V₁).card ≤ (U₂ ∩ V₂).card ∧ (U₁ ∩ V₂).card ≤ (U₂ ∩ V₂).card ∧
      (U₂ ∩ V₁).card ≤ (U₂ ∩ V₂).card := by
    rcases le_total (X₂' ∩ Y₁').card (X₂' ∩ Y₂').card with h | h
    · rw [max_eq_right h] at hmax
      exact ⟨X₁', X₂', Y₁', Y₂', hG₁, (max_le_iff.mp hmax).1, (max_le_iff.mp hmax).2, h⟩
    · rw [max_eq_left h] at hmax
      exact ⟨X₁', X₂', Y₂', Y₁', isGridPart_swapY hG₁,
        (max_le_iff.mp hmax).2, (max_le_iff.mp hmax).1, h⟩
  obtain ⟨U₁, U₂, V₁, V₂, hG₂, had, hbd, hcd⟩ := hstep2
  rcases le_total (U₁ ∩ V₂).card (U₂ ∩ V₁).card with hbc | hcb
  · exact card_compl_union_ge_of_isGridPart_norm hP hn hG₂ had hbd hcd hbc
  · rw [Finset.union_comm A B]
    exact card_compl_union_ge_of_isGridPart_norm hP hn (isGridPart_transpose hG₂)
      (by rw [Finset.inter_comm V₁ U₁, Finset.inter_comm V₂ U₂]; exact had)
      (by rw [Finset.inter_comm V₁ U₂, Finset.inter_comm V₂ U₂]; exact hcd)
      (by rw [Finset.inter_comm V₂ U₁, Finset.inter_comm V₂ U₂]; exact hbd)
      (by rw [Finset.inter_comm V₁ U₂, Finset.inter_comm V₂ U₁]; exact hcb)

/-- For `3 ≤ n`, `connectivityLowerBound n + 1 ≤ n.choose 2`. -/
theorem connectivityLowerBound_add_one_le_choose_two {n : ℕ} (hn : 3 ≤ n) :
    connectivityLowerBound n + 1 ≤ n.choose 2 := by
  have h1 : connectivityLowerBound n ≤ (n - 2).choose 2 := by
    rw [connectivityLowerBound_def]
    have hid := choose_two_grid_identity ((n - 2) / 2) ((n - 1) / 2) 0 0
    simp only [add_zero, mul_zero, Nat.choose_zero_succ] at hid
    rw [show (n - 2) / 2 + (n - 1) / 2 = n - 2 by omega] at hid
    have hnonneg : 0 ≤ ((n - 2) / 2) * ((n - 1) / 2) := Nat.zero_le _
    omega
  have hc1 : (n - 2 + 1).choose 2 = n - 2 + (n - 2).choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (n - 2) 1
  have hc2 : (n - 2 + 2).choose 2 = n - 2 + 1 + (n - 2 + 1).choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (n - 2 + 1) 1
  have hn_eq : n - 2 + 2 = n := by omega
  rw [hn_eq] at hc2; omega

end GridCounting

end Papers.arxiv_2303_16700

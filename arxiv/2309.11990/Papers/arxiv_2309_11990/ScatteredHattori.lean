module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Order.SorgenfreyLine
public import Papers.arxiv_2309_11990.Defs

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2309_11990.ScatteredGluing
import Papers.arxiv_2309_11990.ScatteredSingletonGluing
import Papers.arxiv_2309_11990.Subspaces

/-!
# Scattered Hattori Spaces and Homeomorphism with the Sorgenfrey Line

This module formalizes Proposition 3.2 (`\cite[Theorem 6]{K}` and `\cite[Theorem 2.8]{BS}`) and
Corollary 3.3 from Section 3 of Vitalij A. Chatyrko, *On $\sigma$-compact Hattori spaces*
(`arXiv:2309.11990v1`):

1. **Characterization of $H(A) \simeq_t \mathbb{R}_\ell$ (Proposition 3.2)**:
   `HattoriSpace.nonempty_homeomorph_sorgenfreyLine_iff_isScatteredSpace` proves that
   `HattoriSpace A` is homeomorphic to `TopologicalSpace.SorgenfreyLine` if and only if $A$ is
   scattered (`TopologicalSpace.IsScatteredSpace ↥A`).
2. **Characterization of $\sigma$-compact subsets when $A$ is scattered (Corollary 3.3)**:
   `HattoriSpace.isSigmaCompact_iff_countable_of_isScatteredSpace` proves that when $A$ is
   scattered, a subset of `HattoriSpace A` is $\sigma$-compact if and only if it is countable.

## Main declarations

- `Papers.arxiv_2309_11990.HattoriSpace.`
  `nonempty_homeomorph_sorgenfreyLine_iff_isScatteredSpace`.
- `Papers.arxiv_2309_11990.HattoriSpace.`
  `isSigmaCompact_iff_countable_of_isScatteredSpace`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 3, Proposition 3.2 (`\cite[Theorem 6]{K}` and `\cite[Theorem 2.8]{BS}`, lines 290–291):
  `HattoriSpace.nonempty_homeomorph_sorgenfreyLine_iff_isScatteredSpace`.
- Section 3, Corollary 3.3 (lines 293–294):
  `HattoriSpace.isSigmaCompact_iff_countable_of_isScatteredSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function Set Topology

namespace HattoriSpace

section ForwardDirection

private lemma countable_of_secondCountable_sorgenfrey
    (Z : Set TopologicalSpace.SorgenfreyLine) [SecondCountableTopology ↥Z] : Z.Countable := by
  classical
  let B := TopologicalSpace.countableBasis ↥Z
  have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis ↥Z
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis ↥Z
  have hchoose : ∀ z : ↥Z, ∃ U ∈ B, z ∈ U ∧ U ⊆ Subtype.val ⁻¹' Ici z.1 := fun z ↦
    hB_basis.mem_nhds_iff.mp
      (((TopologicalSpace.SorgenfreyLine.isOpen_Ici z.1).preimage
        continuous_subtype_val).mem_nhds (mem_preimage.mpr (mem_Ici.mpr le_rfl)))
  let f : ↥Z → ↥B := fun z ↦ ⟨(hchoose z).choose, (hchoose z).choose_spec.1⟩
  have hf_inj : Injective f := by
    intro z₁ z₂ heq
    have hU : (f z₁).1 = (f z₂).1 := congrArg Subtype.val heq
    have hz₁_in : z₁ ∈ (f z₂).1 := hU ▸ (hchoose z₁).choose_spec.2.1
    have hz₂_in : z₂ ∈ (f z₁).1 := hU.symm ▸ (hchoose z₂).choose_spec.2.1
    have h1 : z₂.1 ≤ z₁.1 := (hchoose z₂).choose_spec.2.2 hz₁_in
    have h2 : z₁.1 ≤ z₂.1 := (hchoose z₁).choose_spec.2.2 hz₂_in
    exact Subtype.ext (le_antisymm h2 h1)
  have : Countable ↥B := hB_cnt.to_subtype
  exact Set.countable_coe_iff.mp hf_inj.countable

private lemma countable_of_homeomorph_sorgenfreyLine {A : Set ℝ}
    (h : HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine) : A.Countable := by
  let eA : ↥A ≃ₜ ↥(h '' (ofReal (A := A) '' A)) :=
    (subspaceHomeomorphRealOfSubset (A := A) Set.Subset.rfl).symm.trans
      (h.image (ofReal (A := A) '' A))
  have : SecondCountableTopology ↥(h '' (ofReal (A := A) '' A)) :=
    eA.symm.secondCountableTopology
  have hZ_cnt : (h '' (ofReal (A := A) '' A)).Countable :=
    countable_of_secondCountable_sorgenfrey _
  have : Countable ↥(h '' (ofReal (A := A) '' A)) := hZ_cnt.to_subtype
  exact Set.countable_coe_iff.mp eA.injective.countable

private lemma isScatteredSpace_of_homeomorph_sorgenfreyLine {A : Set ℝ}
    (h : HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine) :
    TopologicalSpace.IsScatteredSpace ↥A := by
  classical
  have hA_cnt : A.Countable := countable_of_homeomorph_sorgenfreyLine h
  by_contra hnot
  rw [TopologicalSpace.isScatteredSpace_iff] at hnot
  push Not at hnot
  obtain ⟨S, hSne, hnoIso⟩ := hnot
  let D : Set ℝ := Subtype.val '' S
  have hDA : D ⊆ A := Subtype.coe_image_subset A S
  let K : Set ℝ := closure D
  have hK_closed : IsClosed K := isClosed_closure
  have : CompleteSpace ↥K := hK_closed.completeSpace_coe
  have : Nonempty ↥K := ((hSne.image Subtype.val).mono subset_closure).to_subtype
  let φ : ℝ → ℝ := fun t ↦ (h (ofReal (A := A) t)).toReal
  have hφ_inj : Injective φ := fun x y hxy ↦
    ofReal_injective (h.injective (TopologicalSpace.SorgenfreyLine.toReal_injective hxy))
  have hK_noIso : ∀ x : ↥K, interior ({x} : Set ↥K) = ∅ := by
    intro x
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hxy : y = x := hball (Metric.mem_ball_self hr)
    subst hxy
    obtain ⟨d₁, ⟨s₁, hs₁S, rfl⟩, hd₁⟩ := Metric.mem_closure_iff.mp y.2 r hr
    let W : Set ↥A := Subtype.val ⁻¹' Metric.ball y.1 r
    have hW_open : IsOpen W := Metric.isOpen_ball.preimage continuous_subtype_val
    have hs₁W : s₁ ∈ W := mem_preimage.mpr (Metric.mem_ball.mpr (by rwa [dist_comm]))
    have hWS_ne : W ∩ S ≠ {s₁} := hnoIso s₁ hs₁S W hW_open
    have hex₂ : ∃ s₂ ∈ S, s₂ ∈ W ∧ s₂ ≠ s₁ := by
      by_contra hall
      push Not at hall
      exact hWS_ne (Set.ext fun s ↦ ⟨fun ⟨hsW, hsS⟩ ↦ hall s hsS hsW,
        fun hs ↦ hs.symm ▸ ⟨hs₁W, hs₁S⟩⟩)
    obtain ⟨s₂, hs₂S, hs₂W, hs₂_ne⟩ := hex₂
    have h1 : (⟨s₁.1, subset_closure ⟨s₁, hs₁S, rfl⟩⟩ : ↥K) ∈ ({y} : Set ↥K) :=
      hball (Metric.mem_ball.mpr (by simpa only [Subtype.dist_eq, dist_comm] using hd₁))
    have h2 : (⟨s₂.1, subset_closure ⟨s₂, hs₂S, rfl⟩⟩ : ↥K) ∈ ({y} : Set ↥K) :=
      hball hs₂W
    exact hs₂_ne (Subtype.ext ((congrArg Subtype.val h2).trans (congrArg Subtype.val h1).symm))
  let Sm : ℕ → Set ℝ := fun m ↦
    {z ∈ K \ A | ∀ t : ℝ, t < z → φ t < φ z ∨ φ z + 1 / ((m : ℝ) + 1) ≤ φ t}
  have hSm_cov : K \ A ⊆ ⋃ m : ℕ, Sm m := by
    rintro z ⟨hzK, hzA⟩
    have hopen : IsOpen (Ico (ofReal (A := A) z) (ofReal (z + 1))) := isOpen_Ico_of_notMem hzA
    have hnhds : h.symm ⁻¹' Ico (ofReal (A := A) z) (ofReal (z + 1)) ∈ 𝓝 (h (ofReal z)) :=
      h.symm.continuous.continuousAt.preimage_mem_nhds
        (by
          rw [h.symm_apply_apply]
          exact hopen.mem_nhds ⟨le_rfl, ofReal_lt_ofReal.mpr (by linarith)⟩)
    obtain ⟨w, hw, hball⟩ := TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico.mp hnhds
    have hw' : φ z < w.toReal := TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hw
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hw')
    refine mem_iUnion.mpr ⟨m, ⟨hzK, hzA⟩, fun t htz ↦ ?_⟩
    by_contra hbad
    push Not at hbad
    have ht_ico : h (ofReal (A := A) t) ∈ Ico (h (ofReal z)) w := by
      refine ⟨TopologicalSpace.SorgenfreyLine.toReal_le_toReal.mp hbad.1, ?_⟩
      exact TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mp (by linarith [hbad.2])
    have ht_hat := hball ht_ico
    simp only [mem_preimage, h.symm_apply_apply, mem_Ico, ofReal_le_ofReal] at ht_hat
    linarith [ht_hat.1]
  have hex_int : ∃ m : ℕ, (interior (Subtype.val ⁻¹' closure (Sm m) : Set ↥K)).Nonempty := by
    by_contra hemp
    push Not at hemp
    let KA : Set ↥K := Subtype.val ⁻¹' A
    have hKA_cnt : Countable ↥KA := (hA_cnt.preimage Subtype.val_injective).to_subtype
    let idx := ℕ ⊕ ↥KA
    let F : idx → Set ↥K := Sum.elim (fun m ↦ Subtype.val ⁻¹' closure (Sm m)) (fun a ↦ {a.1})
    have hFc : ∀ i, IsClosed (F i) := fun
      | Sum.inl m => isClosed_closure.preimage continuous_subtype_val
      | Sum.inr a => isClosed_singleton
    have hFcov : (⋃ i, F i) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hxA : x.1 ∈ A
      · exact ⟨Sum.inr ⟨x, hxA⟩, rfl⟩
      · obtain ⟨m, hm⟩ := mem_iUnion.mp (hSm_cov ⟨x.2, hxA⟩)
        exact ⟨Sum.inl m, subset_closure hm⟩
    obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hFc hFcov
    rcases i with m | a
    · exact hi.ne_empty (hemp m)
    · exact hi.ne_empty (hK_noIso a.1)
  obtain ⟨m, x₀, hx₀⟩ := hex_int
  obtain ⟨r, hr, hballK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  obtain ⟨d, hdD, hdr⟩ := Metric.mem_closure_iff.mp x₀.2 r hr
  let dK : ↥K := ⟨d, subset_closure hdD⟩
  have hd_cl : d ∈ closure (Sm m) :=
    hballK (a := dK)
      (Metric.mem_ball.mpr (by simpa only [dK, Subtype.dist_eq, dist_comm] using hdr))
  have hdA : (ofReal (A := A) d).toReal ∈ A := by
    rw [toReal_ofReal]
    exact hDA hdD
  have hφ_contAt : ContinuousAt φ d := by
    have hcont_ofReal : ContinuousAt (ofReal (A := A)) d := by
      rw [ContinuousAt, (hasBasis_nhds_of_mem hdA).tendsto_right_iff, toReal_ofReal]
      intro ε hε
      filter_upwards [Ioo_mem_nhds (by linarith : d - ε < d) (by linarith : d < d + ε)] with t ht
      exact ⟨ofReal_lt_ofReal.mpr ht.1, ofReal_lt_ofReal.mpr ht.2⟩
    exact (TopologicalSpace.SorgenfreyLine.continuous_toReal.comp h.continuous).continuousAt.comp
      hcont_ofReal
  have hmin_nhds : h ⁻¹' Ico (h (ofReal d)) (h (ofReal d) +
      TopologicalSpace.SorgenfreyLine.ofReal 1) ∈ 𝓝 (ofReal (A := A) d) := by
    refine h.continuous.continuousAt.preimage_mem_nhds
      ((TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).mem_nhds ⟨le_rfl, ?_⟩)
    rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_add,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal]
    linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := (hasBasis_nhds_of_mem hdA).mem_iff.mp hmin_nhds
  rw [toReal_ofReal] at hball₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hφ_contAt
    (1 / (2 * ((m : ℝ) + 1))) (by positivity)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hφ_bd : ∀ w : ℝ, |w - d| < δ →
      φ d ≤ φ w ∧ φ w < φ d + 1 / (2 * ((m : ℝ) + 1)) := by
    intro w hw
    have hw₁ : |w - d| < δ₁ := hw.trans_le (min_le_left _ _)
    have hw₂ : dist w d < δ₂ := by simpa only [Real.dist_eq] using hw.trans_le (min_le_right _ _)
    have h1 := TopologicalSpace.SorgenfreyLine.toReal_le_toReal.mpr
      (hball₁ (a := ofReal w) ⟨ofReal_lt_ofReal.mpr (by linarith [(abs_lt.mp hw₁).1]),
        ofReal_lt_ofReal.mpr (by linarith [(abs_lt.mp hw₁).2])⟩).1
    have h2 := (abs_lt.mp (by simpa only [Real.dist_eq] using hball₂ hw₂)).2
    exact ⟨h1, by linarith⟩
  let t₀ : ℝ := d - δ / 2
  have ht₀_bd := hφ_bd t₀ (by
    rw [show t₀ - d = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  have ht₀_gt : φ d < φ t₀ :=
    lt_of_le_of_ne ht₀_bd.1 (fun heq ↦ (by dsimp [t₀]; linarith : d ≠ t₀) (hφ_inj heq))
  obtain ⟨δ₃, hδ₃, hball₃⟩ :=
    Metric.continuousAt_iff.mp hφ_contAt (φ t₀ - φ d) (sub_pos.mpr ht₀_gt)
  let δ' : ℝ := min (δ / 2) δ₃
  have hδ' : 0 < δ' := lt_min (by linarith) hδ₃
  obtain ⟨z, hzSm, hzd⟩ := Metric.mem_closure_iff.mp hd_cl δ' hδ'
  have hzd_abs : |z - d| < δ' := by simpa only [Real.dist_eq, abs_sub_comm] using hzd
  have htz : t₀ < z := by dsimp only [t₀]; linarith [(abs_lt.mp hzd_abs).1, min_le_left (δ / 2) δ₃]
  have hz_lt_t₀ : φ z < φ t₀ := by
    have hdist : dist z d < δ₃ := by
      rw [Real.dist_eq]
      exact hzd_abs.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hball₃ hdist)).2]
  have hz_ge_d : φ d ≤ φ z :=
    (hφ_bd z (hzd_abs.trans_le ((min_le_left _ _).trans (by linarith)))).1
  have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
  have hhalf : 1 / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [one_div, one_div, inv_lt_inv₀ (by positivity) hm1]
    linarith
  rcases hzSm.2 t₀ htz with h1 | h2
  · linarith
  · linarith [ht₀_bd.2]

end ForwardDirection

section ReverseDirection

private lemma dense_compl_of_countable {A : Set ℝ} (hA_cnt : A.Countable) :
    Dense (Set.univ \ A) := by
  have heq : Set.univ \ A = ⋂ a ∈ A, ({a}ᶜ : Set ℝ) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hx a ha hxa ↦ hx (hxa ▸ ha), fun h hx ↦ h x hx rfl⟩
  rw [heq]
  exact dense_biInter_of_isOpen (fun _ _ ↦ isClosed_singleton.isOpen_compl) hA_cnt
    fun a _ ↦ dense_compl_singleton a

private lemma nonempty_homeomorph_sorgenfreyLine_of_isScatteredSpace {A : Set ℝ}
    (hScattered : TopologicalSpace.IsScatteredSpace ↥A) :
    Nonempty (HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine) := by
  have hA_cnt : A.Countable := countable_of_isScatteredSpace_real hScattered
  have hDense : Dense (Set.univ \ A) := dense_compl_of_countable hA_cnt
  let Bad : Set ↥A := {x : ↥A |
    ¬ ∃ p q : ℝ, p < x.1 ∧ x.1 < q ∧ p ∉ A ∧ q ∉ A ∧ HereditarilyGoodIco A p q}
  have hBad_empty : Bad = ∅ := by
    by_contra hne
    change Bad ≠ ∅ at hne
    rw [← Set.nonempty_iff_ne_empty] at hne
    obtain ⟨x, hxBad, U, hU_open, hUBad⟩ := hScattered Bad hne
    rw [isOpen_induced_iff] at hU_open
    obtain ⟨W, hW_open, rfl⟩ := hU_open
    have hxW : x.1 ∈ W := (hUBad.symm ▸ Set.mem_singleton x).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open x.1 hxW
    obtain ⟨p, hpA, hpx⟩ := hDense.exists_between (by linarith : x.1 - r < x.1)
    obtain ⟨q, hqA, hxq⟩ := hDense.exists_between (by linarith : x.1 < x.1 + r)
    have hpq_sub : Ioo p q ⊆ W := fun t ht ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht.2, hxq.2], by linarith [ht.1, hpx.1]⟩)
    have hGood_pq : HereditarilyGoodIco A p q := by
      intro u v hpu hvq huv hu hv
      have hsub_good : ∀ y ∈ A ∩ Ioo p q, y ≠ x.1 →
          ∃ p' q' : ℝ, p' < y ∧ y < q' ∧ p' ∉ A ∧ q' ∉ A ∧ HereditarilyGoodIco A p' q' := by
        intro y hy hyne
        have hy_notBad : (⟨y, hy.1⟩ : ↥A) ∉ Bad := by
          intro hyBad
          have hyU : (⟨y, hy.1⟩ : ↥A) ∈ Subtype.val ⁻¹' W := hpq_sub hy.2
          have heq_sub : (⟨y, hy.1⟩ : ↥A) ∈ Subtype.val ⁻¹' W ∩ Bad := ⟨hyU, hyBad⟩
          rw [hUBad, Set.mem_singleton_iff] at heq_sub
          exact hyne (congrArg Subtype.val heq_sub)
        simpa only [Bad, Set.mem_ofPred_eq, not_not] using hy_notBad
      have h_in_pq : ∀ {a b y : ℝ}, p ≤ a → b ≤ q → y ∈ A ∩ Ico a b → y ∈ A ∩ Ioo p q :=
        fun hpa hbq hy ↦
          ⟨hy.1, lt_of_le_of_ne (hpa.trans hy.2.1) (fun h ↦ hpA.2 (h.symm ▸ hy.1)),
            hy.2.2.trans_le hbq⟩
      rcases lt_or_ge x.1 u with hxu | hux
      · refine goodIco_of_countable_cover_hereditarilyGood hA_cnt huv hu hv ?_
        intro y hy
        exact hsub_good y (h_in_pq hpu hvq hy) (by linarith [hy.2.1])
      · rcases le_or_gt v x.1 with hvx | hxv
        · refine goodIco_of_countable_cover_hereditarilyGood hA_cnt huv hu hv ?_
          intro y hy
          exact hsub_good y (h_in_pq hpu hvq hy) (by linarith [hy.2.2])
        · have hux_lt : u < x.1 := lt_of_le_of_ne hux fun h ↦ hu (h ▸ x.2)
          refine goodIco_of_singleton_split hDense hux_lt hxv hu x.2 hv ?_ ?_
          · intro a b hua hab hbx ha hb
            refine goodIco_of_countable_cover_hereditarilyGood hA_cnt hab ha hb ?_
            intro y hy
            exact hsub_good y (h_in_pq (hpu.trans hua) (hbx.le.trans (hxv.le.trans hvq)) hy)
              (by linarith [hy.2.2])
          · intro a b hxa hab hbv ha hb
            refine goodIco_of_countable_cover_hereditarilyGood hA_cnt hab ha hb ?_
            intro y hy
            exact hsub_good y
              (h_in_pq (hpu.trans (hux_lt.le.trans hxa.le)) (hbv.trans hvq) hy)
              (by linarith [hy.2.1])
    exact hxBad ⟨p, q, hpx.2, hxq.1, hpA.2, hqA.2, hGood_pq⟩
  have hGoodAll : ∀ a b : ℝ, a < b → a ∉ A → b ∉ A → GoodIco A a b := by
    intro a b hab ha hb
    refine goodIco_of_countable_cover_hereditarilyGood hA_cnt hab ha hb ?_
    intro y hy
    have hy_notBad : (⟨y, hy.1⟩ : ↥A) ∉ Bad := by
      rw [hBad_empty]
      exact Set.notMem_empty _
    simpa only [Bad, Set.mem_ofPred_eq, not_not] using hy_notBad
  exact homeomorph_sorgenfreyLine_of_forall_goodIco hDense hGoodAll

end ReverseDirection

/-! ### Proposition 3.2 and Corollary 3.3 -/

/-- **Proposition 3.2** (`\cite[Theorem 6]{K}` and `\cite[Theorem 2.8]{BS}`): `HattoriSpace A`
is homeomorphic to `TopologicalSpace.SorgenfreyLine` if and only if $A$ is scattered in the
Euclidean topology on $\mathbb{R}$. -/
theorem nonempty_homeomorph_sorgenfreyLine_iff_isScatteredSpace {A : Set ℝ} :
    Nonempty (HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine) ↔
      TopologicalSpace.IsScatteredSpace ↥A :=
  ⟨fun ⟨h⟩ ↦ isScatteredSpace_of_homeomorph_sorgenfreyLine h,
    nonempty_homeomorph_sorgenfreyLine_of_isScatteredSpace⟩

/-- **Corollary 3.3**: If $A$ is scattered in the Euclidean topology on $\mathbb{R}$, then a subset
$S$ of `HattoriSpace A` is $\sigma$-compact if and only if $S$ is countable. -/
theorem isSigmaCompact_iff_countable_of_isScatteredSpace {A : Set ℝ}
    (hScattered : TopologicalSpace.IsScatteredSpace ↥A) {S : Set (HattoriSpace A)} :
    IsSigmaCompact S ↔ S.Countable := by
  obtain ⟨h⟩ := nonempty_homeomorph_sorgenfreyLine_iff_isScatteredSpace.mpr hScattered
  have himg : IsSigmaCompact S ↔ IsSigmaCompact (h '' S) := by
    rw [isSigmaCompact_iff_isSigmaCompact_univ,
      (h.isEmbedding.comp Topology.IsEmbedding.subtypeVal).isSigmaCompact_iff]
    have heq : ((h ∘ Subtype.val) '' (Set.univ : Set ↥S)) = h '' S := by
      ext y; simp
    rw [heq]
  rw [himg, SorgenfreyLine.isSigmaCompact_iff_countable]
  refine ⟨fun hcnt ↦ ?_, fun hcnt ↦ hcnt.image h⟩
  simpa only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id'] using
    hcnt.image h.symm

end HattoriSpace

end Papers.arxiv_2309_11990

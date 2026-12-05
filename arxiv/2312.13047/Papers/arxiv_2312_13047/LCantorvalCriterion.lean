module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.LCantorval

import TauCeti.Topology.ConnectedComponents

/-!
# Left-Accumulation Criterion and Right Gap-Correction Transitions (`arXiv:2312.13047`)

This module supplies the reusable criterion and transition calculus used to prove Theorem
`\label{thm11}` in Section 3 of Wojciech Bielas, Mateusz Kula, and Szymon Plewik,
*On compact subsets of the reals* (`arXiv:2312.13047v1`):
1. `isLCantorval_of_isLeftOriented_of_exists_interval_sSup`: left-oriented spaces in which every
   bounded-above gap has an adjacent right interval satisfy the `L`-Cantorval gap-accumulation
   property on the left.
2. Transition lemmas for `IsRightGapCorrection`:
   - `IsRightGapCorrection.V_eq_inter_Icc`, `IsRightGapCorrection.exists_forall_sSup_lt`
   - `image_connectedComponentIn_of_homeomorph`, `intervalsOf_image_homeomorph_iff`
   - `IsRightGapCorrection.left_image_block`, `IsRightGapCorrection.nonCrossing`,
     `IsRightGapCorrection.preserve_interval_mem`
   - `IsRightGapCorrection.gap_pushforward`, `IsRightGapCorrection.gap_pullback`

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, lines 311--338, 344--377: left-accumulation criterion and transition properties of
  right-half gap corrections.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Left-accumulation criterion for left-oriented spaces -/

section LeftCantorvalCriterion

private lemma isPreconnected_preimage_subtype' {X I : Set ℝ} (hI_conn : IsPreconnected I)
    (hI_sub : I ⊆ X) : IsPreconnected (Subtype.val ⁻¹' I : Set ↥X) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
  have himg : Subtype.val '' (Subtype.val ⁻¹' I : Set ↥X) = I := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hI_sub hx, hx⟩⟩
  rwa [himg]

private lemma not_both_isRealFreeEndpoint {X I : Set ℝ} (hXc : IsCompact X)
    (hclopen : ∀ W : Set ↥X, W.Nonempty → IsClopen W →
      ∃ x : ↥X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥X, IsFreeEndpoint (connectedComponent x) e)
    (hI : I ∈ intervalsOf X) :
    ¬ (IsRealFreeEndpoint X I (sInf I) ∧ IsRealFreeEndpoint X I (sSup I)) := by
  rintro ⟨ha_free, hb_free⟩
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hlt, hIcc⟩ := IsIntervalOf.eq_Icc hXc hI
  rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hXc hI (sInf I)).mp ha_free with
    ⟨_, c, hc, hc_sub⟩ | ⟨heq, _⟩
  · rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hXc hI (sSup I)).mp hb_free with
      ⟨heq, _⟩ | ⟨_, d, hd, hd_sub⟩
    · exact hlt.ne heq.symm
    · obtain ⟨⟨x₀, hx₀, hIeq⟩, _⟩ := isIntervalOf_iff.mp hI'
      let W : Set ↥X := Subtype.val ⁻¹' I
      have hW_comp : W = connectedComponent ⟨x₀, hx₀⟩ := by
        ext z; simp [W, hIeq, connectedComponentIn_eq_image hx₀]
      have hW_eq_Ioo : W = Subtype.val ⁻¹' Ioo c d := by
        ext z; simp only [W, mem_preimage, mem_Ioo]
        rw [hIcc]
        refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hc.trans_le hz1, hz2.trans_lt hd⟩, fun ⟨hcz, hzd⟩ ↦ ⟨?_, ?_⟩⟩
        · exact by_contra fun hlt1 ↦ hc_sub ⟨hcz, not_le.mp hlt1⟩ z.2
        · exact by_contra fun hlt2 ↦ hd_sub ⟨not_le.mp hlt2, hzd⟩ z.2
      have hW_clopen : IsClopen W :=
        ⟨hW_comp ▸ isClosed_connectedComponent,
          hW_eq_Ioo ▸ isOpen_Ioo.preimage continuous_subtype_val⟩
      obtain ⟨w, hw⟩ := hI'.nonempty
      obtain ⟨x, hxW, _, hx_uniq⟩ := hclopen W ⟨⟨w, hI'.subset hw⟩, hw⟩ hW_clopen
      have hx_eq : connectedComponent x = W := by
        have hx_in : x ∈ connectedComponent ⟨x₀, hx₀⟩ := hW_comp ▸ hxW mem_connectedComponent
        rw [hW_comp]
        exact (connectedComponent_eq hx_in).symm
      rw [hx_eq] at hx_uniq
      obtain ⟨e, _, he_u⟩ := hx_uniq
      have ha_eq : (⟨sInf I, ha_free.1⟩ : ↥X) = e := he_u _ ha_free.2
      have hb_eq : (⟨sSup I, hb_free.1⟩ : ↥X) = e := he_u _ hb_free.2
      exact hlt.ne (congrArg Subtype.val (ha_eq.trans hb_eq.symm))
  · exact hlt.ne heq

/-- If a nonempty compact subset `X ⊆ ℝ` is left-oriented, every nonempty clopen subset of `↥X`
contains a nontrivial component with a unique free endpoint, and every bounded-above `X`-gap has an
`X`-interval containing its supremum, then `X` is an `L`-Cantorval. -/
theorem isLCantorval_of_isLeftOriented_of_exists_interval_sSup {X : Set ℝ}
    (hXne : X.Nonempty) (hXc : IsCompact X) (hleft : IsLeftOriented X)
    (hclopen : ∀ W : Set ↥X, W.Nonempty → IsClopen W →
      ∃ x : ↥X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥X, IsFreeEndpoint (connectedComponent x) e)
    (hadj : ∀ G ∈ gapsOf X, BddAbove G → ∃ I ∈ intervalsOf X, sSup G ∈ I) :
    IsLCantorval X := by
  refine ⟨hXne, hXc, hadj, fun G hG hGb δ hδ ↦ ?_⟩
  obtain ⟨haX, _, d, hd, hd_sub⟩ := IsGapOf.bddBelow_endpoints hXc hXne hG hGb
  set a : ℝ := sInf G
  have hcompl_left : ∀ {r : ℝ}, 0 < r → (Ioo (a - r) a ∩ Xᶜ).Nonempty := by
    intro r hr
    by_contra hno
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
    have hIcc_sub : Icc (a - r / 2) a ⊆ X := fun z hz ↦ hz.2.lt_or_eq.elim
      (fun hlt ↦ by_contra fun hzX ↦ hno z ⟨⟨by linarith [hz.1], hlt⟩, hzX⟩)
      fun heq ↦ heq ▸ haX
    let I : Set ℝ := connectedComponentIn X a
    have hIcc_comp : Icc (a - r / 2) a ⊆ I :=
      isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr (by linarith)) hIcc_sub
    have hI_nt : I.Nontrivial :=
      ⟨a - r / 2, hIcc_comp (left_mem_Icc.mpr (by linarith)),
        a, hIcc_comp (right_mem_Icc.mpr (by linarith)), by linarith⟩
    have hI_mem : I ∈ intervalsOf X := mem_intervalsOf_iff.mpr ⟨⟨a, haX, rfl⟩, hI_nt⟩
    have hI_le : I ⊆ Iic a := fun z hz ↦ by_contra fun hgt ↦ by
      have hzgt : a < z := not_le.mp hgt
      let m := (a + min z d) / 2
      have hm_lt : m < min z d := by dsimp only [m]; linarith [lt_min hzgt hd]
      have hm_gt : a < m := by dsimp only [m]; linarith [lt_min hzgt hd]
      have hmI : m ∈ I := (mem_intervalsOf_iff.mp hI_mem).ordConnected.out
        (mem_connectedComponentIn haX) hz ⟨hm_gt.le, hm_lt.le.trans (min_le_left _ _)⟩
      exact (mem_gapsOf_iff.mp hG).subset_compl
        (hd_sub ⟨hm_gt, hm_lt.trans_le (min_le_right _ _)⟩)
        ((mem_intervalsOf_iff.mp hI_mem).subset hmI)
    have hsSup_eq : sSup I = a := le_antisymm
      (csSup_le (mem_intervalsOf_iff.mp hI_mem).nonempty hI_le)
      (le_csSup ((mem_intervalsOf_iff.mp hI_mem).isCompact hXc).bddAbove
        (mem_connectedComponentIn haX))
    have hb_free : IsRealFreeEndpoint X I (sSup I) :=
      (IsIntervalOf.isRealFreeEndpoint_sSup_iff hXc hI_mem).mpr ⟨G, hG, hGb, hsSup_eq.symm⟩
    have ha_not : ¬ IsRealFreeEndpoint X I (sInf I) := fun ha_free ↦
      not_both_isRealFreeEndpoint hXc hclopen hI_mem ⟨ha_free, hb_free⟩
    have huniq : ∃! e : ℝ, IsRealFreeEndpoint X I e := by
      refine ⟨sSup I, hb_free, fun e he ↦ ?_⟩
      rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hXc hI_mem e).mp he with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd he ha_not
      · rfl
    exact ha_not (hleft I hI_mem huniq)
  have hX_left : ∀ {c : ℝ}, c < a → (Ioo c a ∩ X).Nonempty := by
    intro c hc
    by_contra hno
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
    let W : Set ↥X := Subtype.val ⁻¹' Ioo c d
    have hW_sing : W = {⟨a, haX⟩} := by
      ext z; simp only [W, mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.ext_iff]
      refine ⟨fun ⟨hcz, hzd⟩ ↦ by_contra fun hne ↦ ?_, fun heq ↦ heq ▸ ⟨hc, hd⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno z.1 ⟨⟨hcz, hlt⟩, z.2⟩
      · exact (mem_gapsOf_iff.mp hG).subset_compl (hd_sub ⟨hgt, hzd⟩) z.2
    have hW_clopen : IsClopen W :=
      ⟨hW_sing ▸ isClosed_singleton, isOpen_Ioo.preimage continuous_subtype_val⟩
    obtain ⟨x, hxW, hx_nt, _⟩ := hclopen W ⟨⟨a, haX⟩, hW_sing ▸ rfl⟩ hW_clopen
    have hx_sub : connectedComponent x ⊆ ({⟨a, haX⟩} : Set ↥X) := hW_sing ▸ hxW
    exact (Set.subsingleton_singleton.anti hx_sub).not_nontrivial hx_nt
  obtain ⟨y₁, hy₁_oo, hy₁_compl⟩ := hcompl_left hδ
  obtain ⟨x₁, hx₁_oo, hx₁X⟩ := hX_left hy₁_oo.2
  obtain ⟨y₂, hy₂_oo, hy₂_compl⟩ := hcompl_left (sub_pos.mpr hx₁_oo.2)
  have hy₂_gt : x₁ < y₂ := by linarith [hy₂_oo.1]
  have hgap_H : connectedComponentIn Xᶜ y₂ ∈ gapsOf X :=
    mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨y₂, hy₂_compl, rfl⟩)
  have hH_sub : connectedComponentIn Xᶜ y₂ ⊆ Ioo (a - δ) a := fun z hz ↦ by
    have hz_gt : x₁ < z := by_contra fun hle ↦
      connectedComponentIn_subset Xᶜ y₂
        (isPreconnected_connectedComponentIn.ordConnected.out
          hz (mem_connectedComponentIn hy₂_compl) ⟨not_lt.mp hle, hy₂_gt.le⟩) hx₁X
    have hz_lt : z < a := by_contra fun hge ↦
      connectedComponentIn_subset Xᶜ y₂
        (isPreconnected_connectedComponentIn.ordConnected.out
          (mem_connectedComponentIn hy₂_compl) hz ⟨hy₂_oo.2.le, not_lt.mp hge⟩) haX
    exact ⟨hy₁_oo.1.trans (hx₁_oo.1.trans hz_gt), hz_lt⟩
  let W : Set ↥X := Subtype.val ⁻¹' Ioo y₁ y₂
  have hW_closed_eq : W = Subtype.val ⁻¹' Icc y₁ y₂ := by
    ext z; simp only [W, mem_preimage, mem_Ioo, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦
      ⟨lt_of_le_of_ne h1 fun heq ↦ hy₁_compl (heq ▸ z.2),
       lt_of_le_of_ne h2 fun heq ↦ hy₂_compl (heq ▸ z.2)⟩⟩
  have hW_clopen : IsClopen W :=
    ⟨hW_closed_eq ▸ isClosed_Icc.preimage continuous_subtype_val,
      isOpen_Ioo.preimage continuous_subtype_val⟩
  obtain ⟨x, hxW, hx_nt, _⟩ := hclopen W ⟨⟨x₁, hx₁X⟩, hx₁_oo.1, hy₂_gt⟩ hW_clopen
  let I : Set ℝ := connectedComponentIn X x.1
  have hI_eq : I = Subtype.val '' connectedComponent x := by
    simpa [I] using connectedComponentIn_eq_image x.2
  have hI_mem : I ∈ intervalsOf X := by
    obtain ⟨u, hu, v, hv, huv⟩ := hx_nt
    refine mem_intervalsOf_iff.mpr ⟨⟨x.1, x.2, rfl⟩,
      u.1, hI_eq ▸ mem_image_of_mem _ hu, v.1, hI_eq ▸ mem_image_of_mem _ hv,
      fun h ↦ huv (Subtype.ext h)⟩
  have hI_sub : I ⊆ Ioo (a - δ) a := by
    intro y hy
    rw [hI_eq] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzW := hxW hz
    exact ⟨hy₁_oo.1.trans hzW.1, hzW.2.trans hy₂_oo.2⟩
  exact ⟨⟨I, hI_mem, hI_sub⟩, ⟨connectedComponentIn Xᶜ y₂, hgap_H, hH_sub⟩⟩

end LeftCantorvalCriterion

/-! ### Transition lemmas for `IsRightGapCorrection` -/

section RightGapCorrectionTransitions

/-- Each block `V k` of an `IsRightGapCorrection` equals `X ∩ [sInf (V k), sSup (V k)]`. -/
lemma IsRightGapCorrection.V_eq_inter_Icc {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) (k : ℕ) :
    V k = X ∩ Icc (sInf (V k)) (sSup (V k)) := by
  have hseg := (isRightGapCorrection_iff.mp hcorr).2.2.2.2.2.2.1 k
  obtain ⟨_, _, _, ⟨c, d, _, hVk_eq⟩, _⟩ := isSegmentLike_iff.mp hseg
  obtain ⟨hcomp, _, _⟩ := hcorr.bdd_blocks
  have hinf_mem : sInf (V k) ∈ V k := (hcomp k).2.1
  have hsup_mem : sSup (V k) ∈ V k := (hcomp k).2.2.1
  have hinf_le : ∀ x ∈ V k, sInf (V k) ≤ x := fun _ hx ↦ csInf_le (hcomp k).1.bddBelow hx
  have hsup_ge : ∀ x ∈ V k, x ≤ sSup (V k) := fun _ hx ↦ le_csSup (hcomp k).1.bddAbove hx
  rw [hVk_eq] at hinf_mem hsup_mem hinf_le hsup_ge ⊢
  exact Subset.antisymm (fun x hx ↦ ⟨hx.1, hinf_le x hx, hsup_ge x hx⟩)
    (fun x ⟨hxX, hinf, hsup⟩ ↦ ⟨hxX, hinf_mem.2.1.trans hinf, hsup.trans hsup_mem.2.2⟩)

/-- For any `δ > 0`, eventually all blocks `V k` lie inside `(b, b + δ)`. -/
lemma IsRightGapCorrection.exists_forall_sSup_lt {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, b < sInf (V k) ∧ sSup (V k) < b + δ := by
  obtain ⟨k₀, hk₀⟩ := hcorr.exists_mem_V_near_right hδ
  obtain ⟨hcomp, hlt, _⟩ := hcorr.bdd_blocks
  obtain ⟨η, _, _, hUnion⟩ := (isRightGapCorrection_iff.mp hcorr).2.2.2.2.2.2.2.1
  refine ⟨k₀ + 1, Nat.succ_pos k₀, fun k hk ↦ ⟨?_, ?_⟩⟩
  · exact ((hUnion ▸ subset_iUnion V k) (hcomp k).2.1).2.1
  · exact (hlt (Nat.lt_of_succ_le hk)).trans hk₀

/-- A homeomorphism `e : ↥X ≃ₜ ↥Y` induced by `f : ℝ → ℝ` maps `connectedComponentIn X x` onto
`connectedComponentIn Y (f x)`. -/
lemma image_connectedComponentIn_of_homeomorph {X Y : Set ℝ} {f : ℝ → ℝ}
    (e : ↥X ≃ₜ ↥Y) (he : ∀ x : ↥X, (e x : ℝ) = f x.1) {x : ℝ} (hx : x ∈ X) :
    f '' connectedComponentIn X x = connectedComponentIn Y (f x) := by
  have himg_coe : ∀ s : Set ↥X, f '' (Subtype.val '' s) = Subtype.val '' (e '' s) := fun s ↦ by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨e z, mem_image_of_mem e hz, he z⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.1, mem_image_of_mem Subtype.val hz, (he z).symm⟩
  have hfxY : f x ∈ Y := (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).2
  have he_pt : e ⟨x, hx⟩ = ⟨f x, hfxY⟩ := Subtype.ext (he ⟨x, hx⟩)
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image hfxY, himg_coe,
    e.image_connectedComponent, he_pt]

/-- A homeomorphism `e : ↥X ≃ₜ ↥Y` induced by `f : ℝ → ℝ` preserves and reflects `intervalsOf`. -/
lemma intervalsOf_image_homeomorph_iff {X Y : Set ℝ} {f : ℝ → ℝ}
    (e : ↥X ≃ₜ ↥Y) (he : ∀ x : ↥X, (e x : ℝ) = f x.1) {I : Set ℝ} (hIX : I ⊆ X) :
    f '' I ∈ intervalsOf Y ↔ I ∈ intervalsOf X := by
  constructor
  · rintro ⟨⟨y, hyY, hJeq⟩, u, hu, v, hv, huv⟩
    obtain ⟨⟨x, hxX⟩, hxe⟩ := e.surjective ⟨y, hyY⟩
    have hfx : f x = y := (he ⟨x, hxX⟩).symm.trans (congrArg Subtype.val hxe)
    have hI_comp : f '' I = f '' connectedComponentIn X x := by
      rw [image_connectedComponentIn_of_homeomorph e he hxX, hfx, hJeq]
    have hinj : InjOn f X := fun x₁ hx₁ x₂ hx₂ hf ↦
      congrArg Subtype.val (e.injective (Subtype.ext ((he ⟨x₁, hx₁⟩).trans
        (hf.trans (he ⟨x₂, hx₂⟩).symm))))
    have hI_eq : I = connectedComponentIn X x := by
      ext z; constructor
      · intro hz
        obtain ⟨w, hw, hfw⟩ := hI_comp ▸ mem_image_of_mem f hz
        exact (hinj (connectedComponentIn_subset X x hw) (hIX hz) hfw) ▸ hw
      · intro hz
        obtain ⟨w, hw, hfw⟩ := hI_comp.symm ▸ mem_image_of_mem f hz
        exact (hinj (hIX hw) (connectedComponentIn_subset X x hz) hfw) ▸ hw
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact mem_intervalsOf_iff.mpr ⟨⟨x, hxX, hI_eq⟩, u', hu', v', hv', fun h ↦ huv (congrArg f h)⟩
  · rintro ⟨⟨x, hxX, rfl⟩, u, hu, v, hv, huv⟩
    have hfxY : f x ∈ Y := (he ⟨x, hxX⟩) ▸ (e ⟨x, hxX⟩).2
    refine mem_intervalsOf_iff.mpr ⟨⟨f x, hfxY,
      image_connectedComponentIn_of_homeomorph e he hxX⟩,
      f u, mem_image_of_mem f hu, f v, mem_image_of_mem f hv, fun h ↦ huv ?_⟩
    have huX := connectedComponentIn_subset X x hu
    have hvX := connectedComponentIn_subset X x hv
    exact congrArg Subtype.val (e.injective (Subtype.ext ((he ⟨u, huX⟩).trans
      (h.trans (he ⟨v, hvX⟩).symm))))

/-- Ordering, interval-embedding, and right-convergence properties of the shifted images
`f '' V k` (`k > 0`) inside `(a, b)` for an `IsRightGapCorrection`. -/
lemma IsRightGapCorrection.left_image_block {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) :
    (∀ {k : ℕ}, 0 < k →
      a < f (sInf (V k)) ∧ f (sInf (V k)) ≤ f (sSup (V k)) ∧ f (sSup (V k)) < b ∧
      f (sInf (V k)) = 2 * b - sSup (V k) ∧ f (sSup (V k)) = 2 * b - sInf (V k)) ∧
    (∀ {j k : ℕ}, 0 < j → j < k → f (sSup (V j)) < f (sInf (V k))) ∧
    (∀ {k : ℕ}, 0 < k → ∃ I ∈ intervalsOf X,
      I ⊆ V k ∧ sInf I = sInf (V k) ∧ f '' I ∈ intervalsOf (f '' X) ∧
      sInf (f '' I) = f (sInf (V k)) ∧ f (sInf (V k)) ∈ f '' I ∧ f '' I ⊆ Ioo a b) ∧
    (∀ r < b, ∃ K : ℕ, 0 < K ∧ r < f (sInf (V K))) := by
  obtain ⟨hXc, hab, _, _, _, _, hseg, ⟨η, hη0, hη_lt, hUnion⟩, _, hfV, _⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, hlt, _⟩ := hcorr.bdd_blocks
  have hηba : η < b - a := hη_lt.trans_le (min_le_left _ _)
  have hf_eqs : ∀ {k : ℕ}, 0 < k →
      a < f (sInf (V k)) ∧ f (sInf (V k)) ≤ f (sSup (V k)) ∧ f (sSup (V k)) < b ∧
      f (sInf (V k)) = 2 * b - sSup (V k) ∧ f (sSup (V k)) = 2 * b - sInf (V k) := fun {k} hk ↦ by
    have hinf_V := (hcomp k).2.1
    have hsup_V := (hcomp k).2.2.1
    have hinf_oo := ((hUnion ▸ subset_iUnion V k) hinf_V).2
    have hsup_oo := ((hUnion ▸ subset_iUnion V k) hsup_V).2
    have h1 : f (sInf (V k)) = 2 * b - sSup (V k) := by rw [hfV k hk _ hinf_V]; ring
    have h2 : f (sSup (V k)) = 2 * b - sInf (V k) := by rw [hfV k hk _ hsup_V]; ring
    refine ⟨?_, ?_, ?_, h1, h2⟩ <;> linarith [(hcomp k).2.2.2, hinf_oo.1, hsup_oo.2, hηba]
  have hmono : ∀ {j k : ℕ}, 0 < j → j < k → f (sSup (V j)) < f (sInf (V k)) :=
    fun {j k} hj hjk ↦ by
      rw [(hf_eqs hj).2.2.2.2, (hf_eqs (hj.trans hjk)).2.2.2.1]
      linarith [hlt hjk]
  have hI_blk : ∀ {k : ℕ}, 0 < k → ∃ I ∈ intervalsOf X,
      I ⊆ V k ∧ sInf I = sInf (V k) ∧ f '' I ∈ intervalsOf (f '' X) ∧
      sInf (f '' I) = f (sInf (V k)) ∧ f (sInf (V k)) ∈ f '' I ∧ f '' I ⊆ Ioo a b := by
    intro k hk
    obtain ⟨_, hVk_sub, hVk_clopen, _, I, hI, hinf_I⟩ := isSegmentLike_iff.mp (hseg k)
    have hI' := mem_intervalsOf_iff.mp hI
    have hI_sub_Vk : I ⊆ V k := by
      have hpre_conn := isPreconnected_preimage_subtype' hI'.isPreconnected hI'.subset
      have hsub := (disjoint_or_subset_of_isClopen hpre_conn hVk_clopen).resolve_left fun hdisj ↦
        disjoint_left.mp hdisj
          (show (⟨sInf (V k), hVk_sub (hcomp k).2.1⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hinf_I)
          (hcomp k).2.1
      exact fun z hzI ↦ hsub (show (⟨z, hI'.subset hzI⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hzI)
    have hsInf_I : sInf I = sInf (V k) := le_antisymm
      (csInf_le (hI'.isCompact hXc).bddBelow hinf_I)
      (le_csInf hI'.nonempty fun z hzI ↦ csInf_le (hcomp k).1.bddBelow (hI_sub_Vk hzI))
    have hfI_int : f '' I ∈ intervalsOf (f '' X) :=
      (intervalsOf_image_homeomorph_iff hcorr.homeomorph hcorr.homeomorph_apply hI'.subset).mpr hI
    have hsInf_fI : sInf (f '' I) = f (sInf (V k)) := by
      have hfIc := ((mem_intervalsOf_iff.mp hfI_int).isCompact
        (hXc.image_of_continuousOn hcorr.continuousOn))
      refine le_antisymm (csInf_le hfIc.bddBelow (mem_image_of_mem f (hsInf_I ▸ hinf_I)))
        (le_csInf (hI'.nonempty.image f) ?_)
      rintro _ ⟨z, hzI, rfl⟩
      rw [hfV k hk z (hI_sub_Vk hzI), hfV k hk (sInf (V k)) (hcomp k).2.1]
      exact sub_le_sub_right (csInf_le (hcomp k).1.bddBelow (hI_sub_Vk hzI)) _
    have hfI_sub : f '' I ⊆ Ioo a b := by
      rintro _ ⟨z, hzI, rfl⟩
      have hz_Vk := hI_sub_Vk hzI
      rw [hfV k hk z hz_Vk]
      have hge := csInf_le (hcomp k).1.bddBelow hz_Vk
      have hle := le_csSup (hcomp k).1.bddAbove hz_Vk
      have hlo := (hf_eqs hk).1
      have hhi := (hf_eqs hk).2.2.1
      rw [(hf_eqs hk).2.2.2.1] at hlo
      rw [(hf_eqs hk).2.2.2.2] at hhi
      exact ⟨by linarith, by linarith⟩
    exact ⟨I, hI, hI_sub_Vk, hsInf_I, hfI_int, hsInf_fI, mem_image_of_mem f (hsInf_I ▸ hinf_I),
      hfI_sub⟩
  have hconv : ∀ r < b, ∃ K : ℕ, 0 < K ∧ r < f (sInf (V K)) := fun r hr ↦ by
    obtain ⟨K, hK0, hK_lt⟩ := hcorr.exists_forall_sSup_lt (sub_pos.mpr hr)
    refine ⟨K, hK0, ?_⟩
    rw [(hf_eqs hK0).2.2.2.1]
    linarith [(hK_lt K le_rfl).2]
  exact ⟨hf_eqs, hmono, hI_blk, hconv⟩

/-- Any point `c ∈ X \ ({b} ∪ ⋃ k > 0, V k)` is fixed by `f` and preserves order comparisons with
all points of `X`. -/
lemma IsRightGapCorrection.nonCrossing {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) {c : ℝ} (hcX : c ∈ X) (hcb : c ≠ b)
    (hcU : c ∉ ⋃ k > 0, V k) :
    f c = c ∧
      (∀ z ∈ X, z < c ↔ f z < c) ∧
      (∀ z ∈ X, c ≤ z ↔ c ≤ f z) ∧
      (∀ z ∈ X, c < z ↔ c < f z) ∧
      (∀ z ∈ X, z ≤ c ↔ f z ≤ c) := by
  obtain ⟨_, hab, hcompl, _, _, _, _, ⟨η, _, _, hUnion⟩, _, _, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, hlt, _⟩ := hcorr.bdd_blocks
  obtain ⟨hleft_lt, _, _, _⟩ := hcorr.left_image_block
  have hfc : f c = c := hfOff c ⟨hcX, hcU⟩
  have hlt_iff : ∀ z ∈ X, z < c ↔ f z < c := fun z hzX ↦ by
    by_cases hzU : z ∈ ⋃ k > 0, V k
    · simp only [mem_iUnion, exists_prop] at hzU
      obtain ⟨k, hk0, hzVk⟩ := hzU
      have hz_oo := ((hUnion ▸ subset_iUnion V k) hzVk).2
      have hfz_oo : f z ∈ Ioo a b := by
        rw [(isRightGapCorrection_iff.mp hcorr).2.2.2.2.2.2.2.2.2.1 k hk0 z hzVk]
        have hlo := (hleft_lt hk0).1
        have hhi := (hleft_lt hk0).2.2.1
        rw [(hleft_lt hk0).2.2.2.1] at hlo
        rw [(hleft_lt hk0).2.2.2.2] at hhi
        exact ⟨by linarith [csInf_le (hcomp k).1.bddBelow hzVk],
          by linarith [le_csSup (hcomp k).1.bddAbove hzVk]⟩
      rcases lt_or_gt_of_ne hcb with hlt_cb | hgt_bc
      · have hca : c ≤ a := by_contra fun hgt ↦ hcompl ⟨not_le.mp hgt, hlt_cb⟩ hcX
        exact ⟨fun hzc ↦ absurd (hzc.trans_le hca) (hab.trans hz_oo.1).not_gt,
          fun hfzc ↦ absurd (hfz_oo.1.trans hfzc) hca.not_gt⟩
      · have hc_ge : sInf (V 0) ≤ c := by
          by_cases hlt_eta : c < b + η
          · have hc_U : c ∈ ⋃ k : ℕ, V k := hUnion ▸ ⟨hcX, hgt_bc, hlt_eta⟩
            obtain ⟨m, hm⟩ := mem_iUnion.mp hc_U
            rcases Nat.eq_zero_or_pos m with rfl | hm0
            · exact csInf_le (hcomp 0).1.bddBelow hm
            · exact absurd (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm0, hm⟩⟩) hcU
          · exact ((hUnion ▸ subset_iUnion V 0) (hcomp 0).2.1).2.2.le.trans (not_lt.mp hlt_eta)
        have hzc : z < c := (le_csSup (hcomp k).1.bddAbove hzVk).trans_lt
          ((hlt hk0).trans_le hc_ge)
        have hfzc : f z < c := hfz_oo.2.trans hgt_bc
        exact iff_of_true hzc hfzc
    · rw [hfOff z ⟨hzX, hzU⟩]
  have hle_iff : ∀ z ∈ X, c ≤ z ↔ c ≤ f z := fun z hzX ↦ by
    rw [← not_lt, ← not_lt, hlt_iff z hzX]
  have hgt_iff : ∀ z ∈ X, c < z ↔ c < f z := fun z hzX ↦ by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle_iff z hzX]
    refine and_congr Iff.rfl (not_congr ?_)
    exact ⟨fun h ↦ h ▸ hfc.symm, fun h ↦ hcorr.injOn hcX hzX (hfc.trans h)⟩
  have hle2_iff : ∀ z ∈ X, z ≤ c ↔ f z ≤ c := fun z hzX ↦ by
    rw [← not_lt, ← not_lt, hgt_iff z hzX]
  exact ⟨hfc, hlt_iff, hle_iff, hgt_iff, hle2_iff⟩

/-- Any `X`-interval containing a point outside `{b} ∪ ⋃ k > 0, V k` is pointwise fixed by `f`
and remains an interval of `f '' X`. -/
lemma IsRightGapCorrection.preserve_interval_mem {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) {I : Set ℝ}
    (hI : I ∈ intervalsOf X) {c : ℝ} (hcI : c ∈ I) (hcU : c ∉ ⋃ k > 0, V k) :
    (∀ k > 0, Disjoint I (V k)) ∧ (∀ x ∈ I, f x = x) ∧ f '' I = I ∧
      I ∈ intervalsOf (f '' X) := by
  have hI' := mem_intervalsOf_iff.mp hI
  have hseg := (isRightGapCorrection_iff.mp hcorr).2.2.2.2.2.2.1
  have hfOff := (isRightGapCorrection_iff.mp hcorr).2.2.2.2.2.2.2.2.2.2
  have hdisj : ∀ k > 0, Disjoint I (V k) := fun k hk0 ↦ by
    have hclopen := (isSegmentLike_iff.mp (hseg k)).2.2.1
    have hpre_conn := isPreconnected_preimage_subtype' hI'.isPreconnected hI'.subset
    refine disjoint_left.mpr fun x hxI hxVk ↦ ?_
    have hsub := (disjoint_or_subset_of_isClopen hpre_conn hclopen).resolve_left fun hdj ↦
      disjoint_left.mp hdj (show (⟨x, hI'.subset hxI⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hxI) hxVk
    have hcVk : c ∈ V k := hsub (show (⟨c, hI'.subset hcI⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hcI)
    exact hcU (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk0, hcVk⟩⟩)
  have hf_id : ∀ x ∈ I, f x = x := fun x hxI ↦
    hfOff x ⟨hI'.subset hxI, fun hxU ↦ by
      simp only [mem_iUnion, exists_prop] at hxU
      obtain ⟨k, hk0, hxVk⟩ := hxU
      exact (hdisj k hk0).notMem_of_mem_left hxI hxVk⟩
  have hfI_eq : f '' I = I := by
    ext y
    exact ⟨by rintro ⟨x, hxI, rfl⟩; rwa [hf_id x hxI], fun hyI ↦ ⟨y, hyI, hf_id y hyI⟩⟩
  have hfI_int : I ∈ intervalsOf (f '' X) := by
    rw [← hfI_eq]
    exact (intervalsOf_image_homeomorph_iff hcorr.homeomorph hcorr.homeomorph_apply
      hI'.subset).mpr hI
  exact ⟨hdisj, hf_id, hfI_eq, hfI_int⟩

private lemma trivial_ne_sInf_V {X : Set ℝ} {V : ℕ → Set ℝ}
    (hseg : ∀ k : ℕ, IsSegmentLike X (V k))
    {q : ℝ} (htriv : connectedComponentIn X q = {q}) (k : ℕ) : q ≠ sInf (V k) := by
  intro heq
  obtain ⟨_, _, _, _, I, hI, hsInf_I⟩ := isSegmentLike_iff.mp (hseg k)
  obtain ⟨⟨x, _, rfl⟩, hnt⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hI)
  rw [← heq] at hsInf_I
  have hcomp : connectedComponentIn X q = connectedComponentIn X x :=
    (connectedComponentIn_eq hsInf_I).symm
  rw [htriv] at hcomp
  exact hnt.ne_singleton hcomp.symm

/-- Pushforward of a bounded `X`-gap `(p, q)` with trivial right endpoint `q ≠ b` along an
`IsRightGapCorrection`. -/
lemma IsRightGapCorrection.gap_pushforward {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) {p q : ℝ} (hpq : p < q)
    (hgap : Ioo p q ∈ gapsOf X) (htriv : connectedComponentIn X q = {q}) (hqb : q ≠ b) :
    f p < f q ∧ Ioo (f p) (f q) ∈ gapsOf (f '' X) := by
  obtain ⟨hXc, _, hcompl, hbX, _, _, hseg, ⟨η, _, _, hUnion⟩, _, hfV, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, hlt, _⟩ := hcorr.bdd_blocks
  obtain ⟨hleft_1, hleft_2, _, _⟩ := hcorr.left_image_block
  have hXne : X.Nonempty := ⟨b, hbX⟩
  have hpX : p ∈ X := by
    simpa [csInf_Ioo hpq] using (IsGapOf.bddBelow_endpoints hXc hXne hgap bddBelow_Ioo).1
  have hqX : q ∈ X := by
    simpa [csSup_Ioo hpq] using (IsGapOf.bddAbove_endpoints hXc hXne hgap bddAbove_Ioo).1
  have hsub_compl : Ioo p q ⊆ Xᶜ := (mem_gapsOf_iff.mp hgap).subset_compl
  by_cases hqU : ∃ k : ℕ, 0 < k ∧ q ∈ V k
  · obtain ⟨k, hk0, hqVk⟩ := hqU
    have hq_ne : q ≠ sInf (V k) := trivial_ne_sInf_V hseg htriv k
    have hinf_lt_q : sInf (V k) < q :=
      lt_of_le_of_ne (csInf_le (hcomp k).1.bddBelow hqVk) hq_ne.symm
    have hinf_le_p : sInf (V k) ≤ p := by_contra fun hlt1 ↦
      hsub_compl ⟨not_le.mp hlt1, hinf_lt_q⟩ ((isSegmentLike_iff.mp (hseg k)).2.1 (hcomp k).2.1)
    have hpVk : p ∈ V k := (hcorr.V_eq_inter_Icc k).symm ▸
      ⟨hpX, hinf_le_p, hpq.le.trans (le_csSup (hcomp k).1.bddAbove hqVk)⟩
    have hfpq : f p < f q := by
      rw [hfV k hk0 p hpVk, hfV k hk0 q hqVk]
      linarith
    have hIoo_sub_ab : Ioo (f p) (f q) ⊆ Ioo a b := fun y hy ↦ by
      rw [hfV k hk0 p hpVk, hfV k hk0 q hqVk, mem_Ioo] at hy
      have hlo := (hleft_1 hk0).1
      have hhi := (hleft_1 hk0).2.2.1
      rw [(hleft_1 hk0).2.2.2.1] at hlo
      rw [(hleft_1 hk0).2.2.2.2] at hhi
      exact ⟨by linarith [hlo, hinf_le_p, hy.1],
        by linarith [hy.2, le_csSup (hcomp k).1.bddAbove hqVk, hhi]⟩
    have hsub_compl' : Ioo (f p) (f q) ⊆ (f '' X)ᶜ := by
      rintro _ hy ⟨x, hxX, rfl⟩
      by_cases hxU : x ∈ ⋃ j > 0, V j
      · simp only [mem_iUnion, exists_prop] at hxU
        obtain ⟨j, hj0, hxVj⟩ := hxU
        rcases lt_trichotomy j k with hjk | rfl | hkj
        · have hfx_le : f x ≤ f (sSup (V j)) := by
            rw [hfV j hj0 x hxVj, hfV j hj0 _ (hcomp j).2.2.1]
            exact sub_le_sub_right (le_csSup (hcomp j).1.bddAbove hxVj) _
          have hfp_ge : f (sInf (V k)) ≤ f p := by
            rw [hfV k hk0 p hpVk, hfV k hk0 _ (hcomp k).2.1]
            exact sub_le_sub_right hinf_le_p _
          exact hy.1.not_ge (hfx_le.trans ((hleft_2 hj0 hjk).le.trans hfp_ge))
        · rw [hfV j hj0 p hpVk, hfV j hj0 q hqVk, hfV j hj0 x hxVj] at hy
          exact hsub_compl ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxX
        · have hfx_ge : f (sInf (V j)) ≤ f x := by
            rw [hfV j hj0 x hxVj, hfV j hj0 _ (hcomp j).2.1]
            exact sub_le_sub_right (csInf_le (hcomp j).1.bddBelow hxVj) _
          have hfq_le : f q ≤ f (sSup (V k)) := by
            rw [hfV k hk0 q hqVk, hfV k hk0 _ (hcomp k).2.2.1]
            exact sub_le_sub_right (le_csSup (hcomp k).1.bddAbove hqVk) _
          exact hy.2.not_ge (hfq_le.trans ((hleft_2 hk0 hkj).le.trans hfx_ge))
      · rw [hfOff x ⟨hxX, hxU⟩] at hy
        exact hcompl (hIoo_sub_ab hy) hxX
    exact ⟨hfpq, Ioo_mem_gapsOf hfpq (mem_image_of_mem f hpX) (mem_image_of_mem f hqX) hsub_compl'⟩
  · have hqU' : q ∉ ⋃ k > 0, V k := by
      simp only [mem_iUnion, exists_prop]; exact hqU
    have hpU' : p ∉ ⋃ k > 0, V k := by
      simp only [mem_iUnion, exists_prop]
      rintro ⟨k, hk0, hpVk⟩
      have hp_lt_s0 : p < sInf (V 0) :=
        (le_csSup (hcomp k).1.bddAbove hpVk).trans_lt (hlt hk0)
      have hs0_X : sInf (V 0) ∈ X := (isSegmentLike_iff.mp (hseg 0)).2.1 (hcomp 0).2.1
      have hq_ne_s0 : q ≠ sInf (V 0) := trivial_ne_sInf_V hseg htriv 0
      rcases lt_or_gt_of_ne hq_ne_s0 with hq_lt | hs0_lt
      · have hp_oo := ((hUnion ▸ subset_iUnion V k) hpVk).2
        have hs0_oo := ((hUnion ▸ subset_iUnion V 0) (hcomp 0).2.1).2
        have hq_in : q ∈ ⋃ j : ℕ, V j :=
          hUnion ▸ ⟨hqX, hp_oo.1.trans hpq, hq_lt.trans hs0_oo.2⟩
        obtain ⟨j, hqVj⟩ := mem_iUnion.mp hq_in
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hq_lt.not_ge (csInf_le (hcomp 0).1.bddBelow hqVj)
        · exact hqU ⟨j, hj0, hqVj⟩
      · exact hsub_compl ⟨hp_lt_s0, hs0_lt⟩ hs0_X
    have hfp : f p = p := hfOff p ⟨hpX, hpU'⟩
    have hfq : f q = q := hfOff q ⟨hqX, hqU'⟩
    have hsub_compl' : Ioo (f p) (f q) ⊆ (f '' X)ᶜ := by
      rw [hfp, hfq]
      rintro _ hy ⟨x, hxX, rfl⟩
      by_cases hxU : x ∈ ⋃ j > 0, V j
      · simp only [mem_iUnion, exists_prop] at hxU
        obtain ⟨j, hj0, hxVj⟩ := hxU
        have hfx_oo : f x ∈ Ioo a b := by
          rw [hfV j hj0 x hxVj]
          have hlo := (hleft_1 hj0).1
          have hhi := (hleft_1 hj0).2.2.1
          rw [(hleft_1 hj0).2.2.2.1] at hlo
          rw [(hleft_1 hj0).2.2.2.2] at hhi
          exact ⟨hlo.trans_le (by linarith [csInf_le (hcomp j).1.bddBelow hxVj]),
            lt_of_le_of_lt (by linarith [le_csSup (hcomp j).1.bddAbove hxVj]) hhi⟩
        have hbq : b < q := by_contra fun hle ↦ by
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hqb'
          · exact hqb rfl
          · exact hcompl ⟨hfx_oo.1.trans hy.2, hqb'⟩ hqX
        have hbp : b ≤ p := by_contra fun hlt1 ↦ hsub_compl ⟨not_le.mp hlt1, hbq⟩ hbX
        exact hfx_oo.2.not_ge (hbp.trans hy.1.le)
      · rw [hfOff x ⟨hxX, hxU⟩] at hy
        exact hsub_compl hy hxX
    exact ⟨by rw [hfp, hfq]; exact hpq,
      Ioo_mem_gapsOf (by rw [hfp, hfq]; exact hpq) (mem_image_of_mem f hpX)
        (mem_image_of_mem f hqX) hsub_compl'⟩

/-- Pullback of a bounded `f '' X`-gap `(p', q')` with trivial right endpoint `q' ≠ b` along an
`IsRightGapCorrection`. -/
lemma IsRightGapCorrection.gap_pullback {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) {p' q' : ℝ} (hpq' : p' < q')
    (hgap' : Ioo p' q' ∈ gapsOf (f '' X))
    (htriv' : connectedComponentIn (f '' X) q' = {q'}) (hq'b : q' ≠ b) :
    ∃ p q : ℝ, p ∈ X ∧ q ∈ X ∧ p < q ∧ f p = p' ∧ f q = q' ∧ Ioo p q ∈ gapsOf X ∧
      connectedComponentIn X q = {q} := by
  obtain ⟨hXc, _, hcompl, hbX, _, _, hseg, ⟨η, _, _, hUnion⟩, _, hfV, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, hlt, _⟩ := hcorr.bdd_blocks
  obtain ⟨hleft_1, hleft_2, hleft_3, _⟩ := hcorr.left_image_block
  have hYc : IsCompact (f '' X) := hXc.image_of_continuousOn hcorr.continuousOn
  have hYne : (f '' X).Nonempty := ⟨f b, mem_image_of_mem f hbX⟩
  have hp'Y : p' ∈ f '' X := by
    simpa [csInf_Ioo hpq'] using (IsGapOf.bddBelow_endpoints hYc hYne hgap' bddBelow_Ioo).1
  have hq'Y : q' ∈ f '' X := by
    simpa [csSup_Ioo hpq'] using (IsGapOf.bddAbove_endpoints hYc hYne hgap' bddAbove_Ioo).1
  have hsub_compl' : Ioo p' q' ⊆ (f '' X)ᶜ := (mem_gapsOf_iff.mp hgap').subset_compl
  obtain ⟨p, hpX, rfl⟩ := hp'Y
  obtain ⟨q, hqX, rfl⟩ := hq'Y
  have hb_notin : b ∉ ⋃ k > 0, V k := by
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k _ hbk
    exact ((hUnion ▸ subset_iUnion V k) hbk).2.1.ne rfl
  have hfb : f b = b := hfOff b ⟨hbX, hb_notin⟩
  have hqb : q ≠ b := fun h ↦ hq'b (h ▸ hfb)
  have htriv : connectedComponentIn X q = {q} := by
    have himg :=
      image_connectedComponentIn_of_homeomorph hcorr.homeomorph hcorr.homeomorph_apply hqX
    rw [htriv'] at himg
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ (mem_singleton_iff.mp hz).symm ▸ mem_connectedComponentIn hqX⟩
    have hfz : f z = f q := by
      have : f z ∈ ({f q} : Set ℝ) := himg ▸ mem_image_of_mem f hz
      exact this
    exact hcorr.injOn (connectedComponentIn_subset X q hz) hqX hfz
  by_cases hqU : ∃ k : ℕ, 0 < k ∧ q ∈ V k
  · obtain ⟨k, hk0, hqVk⟩ := hqU
    have hfq_ne : f q ≠ f (sInf (V k)) := fun heq ↦ by
      obtain ⟨_, _, _, _, hfI_int, _, hmem, _⟩ := hleft_3 hk0
      obtain ⟨⟨x, _, hJeq⟩, hnt⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hfI_int)
      rw [← heq, hJeq] at hmem
      have h1 : connectedComponentIn (f '' X) (f q) = connectedComponentIn (f '' X) x :=
        (connectedComponentIn_eq hmem).symm
      rw [htriv'] at h1
      exact hnt.ne_singleton (hJeq.trans h1.symm)
    have hfinf_lt : f (sInf (V k)) < f q := lt_of_le_of_ne (by
      rw [hfV k hk0 q hqVk, hfV k hk0 _ (hcomp k).2.1]
      exact sub_le_sub_right (csInf_le (hcomp k).1.bddBelow hqVk) _) hfq_ne.symm
    have hfinf_le_fp : f (sInf (V k)) ≤ f p := by_contra fun hlt1 ↦ by
      obtain ⟨_, _, _, _, hfI_int, _, hmem, _⟩ := hleft_3 hk0
      exact hsub_compl' ⟨not_le.mp hlt1, hfinf_lt⟩ ((mem_intervalsOf_iff.mp hfI_int).subset hmem)
    have hfp_ab : f p ∈ Ioo a b :=
      ⟨(hleft_1 hk0).1.trans_le hfinf_le_fp, hpq'.trans (by
        rw [hfV k hk0 q hqVk]
        have hhi := (hleft_1 hk0).2.2.1
        rw [(hleft_1 hk0).2.2.2.2] at hhi
        exact lt_of_le_of_lt (by linarith [le_csSup (hcomp k).1.bddAbove hqVk]) hhi)⟩
    have hpVk : p ∈ V k := by
      by_cases hpU : p ∈ ⋃ j > 0, V j
      · simp only [mem_iUnion, exists_prop] at hpU
        obtain ⟨j, hj0, hpVj⟩ := hpU
        rcases lt_trichotomy j k with hjk | rfl | hkj
        · have hfp_le : f p ≤ f (sSup (V j)) := by
            rw [hfV j hj0 p hpVj, hfV j hj0 _ (hcomp j).2.2.1]
            exact sub_le_sub_right (le_csSup (hcomp j).1.bddAbove hpVj) _
          exact absurd (hfp_le.trans_lt ((hleft_2 hj0 hjk).trans_le hfinf_le_fp)) (lt_irrefl _)
        · exact hpVj
        · have hfp_ge : f (sInf (V j)) ≤ f p := by
            rw [hfV j hj0 p hpVj, hfV j hj0 _ (hcomp j).2.1]
            exact sub_le_sub_right (csInf_le (hcomp j).1.bddBelow hpVj) _
          have hfq_le : f q ≤ f (sSup (V k)) := by
            rw [hfV k hk0 q hqVk, hfV k hk0 _ (hcomp k).2.2.1]
            exact sub_le_sub_right (le_csSup (hcomp k).1.bddAbove hqVk) _
          exact absurd ((hpq'.trans_le hfq_le).trans_le ((hleft_2 hk0 hkj).le.trans hfp_ge))
            (lt_irrefl _)
      · exact absurd hfp_ab fun h ↦ hcompl (hfOff p ⟨hpX, hpU⟩ ▸ h) hpX
    have hpq : p < q := by
      rw [hfV k hk0 p hpVk, hfV k hk0 q hqVk] at hpq'
      linarith
    have hsub_compl : Ioo p q ⊆ Xᶜ := fun x hx hxX ↦ by
      have hxVk : x ∈ V k := (hcorr.V_eq_inter_Icc k).symm ▸ ⟨hxX,
        (csInf_le (hcomp k).1.bddBelow hpVk).trans hx.1.le,
        hx.2.le.trans (le_csSup (hcomp k).1.bddAbove hqVk)⟩
      have hfx_oo : f x ∈ Ioo (f p) (f q) := by
        rw [hfV k hk0 x hxVk, hfV k hk0 p hpVk, hfV k hk0 q hqVk]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact hsub_compl' hfx_oo (mem_image_of_mem f hxX)
    exact ⟨p, q, hpX, hqX, hpq, rfl, rfl, Ioo_mem_gapsOf hpq hpX hqX hsub_compl, htriv⟩
  · have hqU' : q ∉ ⋃ k > 0, V k := by
      simp only [mem_iUnion, exists_prop]; exact hqU
    have hfq : f q = q := hfOff q ⟨hqX, hqU'⟩
    have hpU' : p ∉ ⋃ k > 0, V k := by
      simp only [mem_iUnion, exists_prop]
      rintro ⟨k, hk0, hpVk⟩
      have hfp_ab : f p ∈ Ioo a b := by
        rw [hfV k hk0 p hpVk]
        have hlo := (hleft_1 hk0).1
        have hhi := (hleft_1 hk0).2.2.1
        rw [(hleft_1 hk0).2.2.2.1] at hlo
        rw [(hleft_1 hk0).2.2.2.2] at hhi
        exact ⟨hlo.trans_le (by linarith [csInf_le (hcomp k).1.bddBelow hpVk]),
          lt_of_le_of_lt (by linarith [le_csSup (hcomp k).1.bddAbove hpVk]) hhi⟩
      have hbq : b < q := by_contra fun hle ↦ by
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hqb'
        · exact hqb rfl
        · exact hcompl ⟨hfp_ab.1.trans (hfq ▸ hpq'), hqb'⟩ hqX
      exact hsub_compl' ⟨hfp_ab.2, hfq.symm ▸ hbq⟩ (hfb ▸ mem_image_of_mem f hbX)
    have hfp : f p = p := hfOff p ⟨hpX, hpU'⟩
    have hpq : p < q := by rwa [← hfp, ← hfq]
    have hsub_compl : Ioo p q ⊆ Xᶜ := fun x hx hxX ↦ by
      by_cases hxU : x ∈ ⋃ k > 0, V k
      · simp only [mem_iUnion, exists_prop] at hxU
        obtain ⟨k, hk0, hxVk⟩ := hxU
        have hx_oo := ((hUnion ▸ subset_iUnion V k) hxVk).2
        have hbp : b ≤ p := by_contra fun hlt1 ↦
          hsub_compl' ⟨hfp.symm ▸ not_le.mp hlt1, hfq.symm ▸ hx_oo.1.trans hx.2⟩
            (hfb ▸ mem_image_of_mem f hbX)
        have hxs0 : x < sInf (V 0) := (le_csSup (hcomp k).1.bddAbove hxVk).trans_lt (hlt hk0)
        have hs0_oo := ((hUnion ▸ subset_iUnion V 0) (hcomp 0).2.1).2
        have hp_eq_b : p = b := le_antisymm (by_contra fun hlt1 ↦ by
          have hp_in : p ∈ ⋃ j : ℕ, V j :=
            hUnion ▸ ⟨hpX, not_le.mp hlt1, (hx.1.trans hxs0).trans hs0_oo.2⟩
          obtain ⟨j, hpVj⟩ := mem_iUnion.mp hp_in
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact (hx.1.trans hxs0).not_ge (csInf_le (hcomp 0).1.bddBelow hpVj)
          · exact hpU' (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj0, hpVj⟩⟩)) hbp
        have hs0_notin : sInf (V 0) ∉ ⋃ j > 0, V j := by
          simp only [mem_iUnion, exists_prop, not_exists, not_and]
          intro j hj0 hs0Vj
          exact (hcorr.bdd_blocks.2.2 hj0.ne).notMem_of_mem_left (hcomp 0).2.1 hs0Vj
        have hs0_X : sInf (V 0) ∈ X := (isSegmentLike_iff.mp (hseg 0)).2.1 (hcomp 0).2.1
        have hfs0 : f (sInf (V 0)) = sInf (V 0) := hfOff _ ⟨hs0_X, hs0_notin⟩
        have hs0_lt_q : sInf (V 0) < q := by_contra fun hle ↦ by
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt1
          · exact trivial_ne_sInf_V hseg htriv 0 heq
          · have hq_in : q ∈ ⋃ j : ℕ, V j :=
              hUnion ▸ ⟨hqX, hp_eq_b ▸ hpq, hlt1.trans hs0_oo.2⟩
            obtain ⟨j, hqVj⟩ := mem_iUnion.mp hq_in
            rcases Nat.eq_zero_or_pos j with rfl | hj0
            · exact hlt1.not_ge (csInf_le (hcomp 0).1.bddBelow hqVj)
            · exact hqU' (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj0, hqVj⟩⟩)
        exact hsub_compl' ⟨hfp.symm ▸ hp_eq_b ▸ hs0_oo.1, hfq.symm ▸ hs0_lt_q⟩
          (hfs0 ▸ mem_image_of_mem f hs0_X)
      · exact hsub_compl' ⟨hfp.symm ▸ hx.1, hfq.symm ▸ hx.2⟩
          (hfOff x ⟨hxX, hxU⟩ ▸ mem_image_of_mem f hxX)
    exact ⟨p, q, hpX, hqX, hpq, rfl, rfl, Ioo_mem_gapsOf hpq hpX hqX hsub_compl, htriv⟩

end RightGapCorrectionTransitions

end Papers.arxiv_2312_13047

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Silversmith, "Cross‐ratio degrees and
   triangulations", arXiv:2310.07377 (v2), https://arxiv.org/abs/2310.07377v2, DOI:
   https://doi.org/10.1112/blms.13148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07377.DoubleBijection

/-!
# Double-Multiplicativity of Cross-Ratio Degrees

This module proves the double-multiplicativity identity for cross-ratio degrees under standard
Lean axioms: whenever a finite index set decomposes as `I = {i₁, i₂, i₃, i₄, i₅, i₆} ⊔ X ⊔ Y ⊔ Z`,
`U` has `|I| - 3` four-element subsets containing `S₁ = {i₁, i₂, i₃, i₄}`,
`S₂ = {i₃, i₄, i₅, i₆}`, `S₃ = {i₁, i₂, i₅, i₆}`, and every `S ∈ U` lies in `X ∪ S₁`, `Y ∪ S₂`,
or `Z ∪ S₃`, the cross-ratio degree factors as
`crossRatioDegree I U = 2 * d_{X ∪ S₁, U_X} * d_{Y ∪ S₂, U_Y} * d_{Z ∪ S₃, U_Z}`.

## Main declarations

* `Papers.arxiv_2310_07377.crossRatioDegree_double_multiplicative`: double-multiplicativity of
  cross-ratio degrees across a three-way decomposition sharing a `6`-element core.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Section 3, Lemma 3.1:
    `crossRatioDegree_double_multiplicative`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

/-! ### 5. Bijection and double-multiplicativity theorem -/

section BijectionAndMain

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma BalancedCtx.mk_term_and_bal (C : BalancedCtx I) {PX PY PZ : Finset I}
    (hPX : PX ⊆ C.X) (hPY : PY ⊆ C.Y) (hPZ : PZ ⊆ C.Z)
    (hX : C.mkAX PX ∈ C.gpX) (hY : C.mkAY PY ∈ C.gpY) (hZ : C.mkAZ PZ ∈ C.gpZ) :
    C.lhsTerm (C.mkA₁ PX, C.mkA₁₁ PX PZ, C.mkA₂₁ PX PY) =
      C.rhsTerm (C.mkAX PX, C.mkAY PY, C.mkAZ PZ) ∧
    (C.rhsTerm (C.mkAX PX, C.mkAY PY, C.mkAZ PZ) ≠ 0 → C.mkA₁ PX ∈ C.typeOneBal) := by
  obtain ⟨h11sub, h21sub, hA₁c, h12diff, h22diff, hAXc, hAYc, hAZc⟩ := C.mk_sets hPX hPY hPZ
  obtain ⟨h1X, h11X, h1cX, h21X, h1Y, h21Y, h1cZ, h11Z, hinjZ, hinjY⟩ :=
    C.mk_inter_and_inj hPX hPY hPZ
  have hgold := (C.mk_goldner_iff hPX hPY hPZ).mpr ⟨hX, hY, hZ⟩
  have hnd := nodup6_ne C.hnd
  set A₁ := C.mkA₁ PX; set A₁₁ := C.mkA₁₁ PX PZ; set A₂₁ := C.mkA₂₁ PX PY
  set B₁ := liftOpt A₁ A₁₁; set B₂ := liftOpt (A₁ᶜ : Finset I) A₂₁
  set U₁ := splitSubsetsOne C.U C.S₁ A₁; set U₂ := splitSubsetsTwo C.U C.S₁ A₁
  set S₁X := C.S₁.subtype (· ∈ C.AX); set S₂Y := C.S₂.subtype (· ∈ C.AY)
  set S₃Z := C.S₃.subtype (· ∈ C.AZ)
  let FX1 : Finset (Finset I) := (C.UX₀.erase C.S₁).filter fun S ↦ 3 ≤ (S ∩ A₁).card
  let FX2 : Finset (Finset I) := (C.UX₀.erase C.S₁).filter fun S ↦ 3 ≤ (S ∩ A₁ᶜ).card
  let FZ1 : Finset (Finset I) := (C.UZ₀.erase C.S₃).filter fun S ↦ 3 ≤ (S ∩ A₁₁).card
  let FZ2 : Finset (Finset I) := (C.UZ₀.erase C.S₃).filter fun S ↦ (S ∩ A₁₁).card ≤ 1
  let FY1 : Finset (Finset I) := (C.UY₀.erase C.S₂).filter fun S ↦ (S ∩ A₂₁).card ≤ 1
  let FY2 : Finset (Finset I) := (C.UY₀.erase C.S₂).filter fun S ↦ 3 ≤ (S ∩ A₂₁).card
  have himg_FX1 : FX1.image (Finset.subtype (· ∈ C.AX)) = splitFilterOne C.UX S₁X (C.mkAX PX) := by
    ext s; rw [Finset.mem_image]
    simp only [FX1, splitFilterOne_def, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨⟨hSne, hSU, hSA⟩, h3⟩, rfl⟩
      refine ⟨⟨fun h ↦ hSne (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
        (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
        (Finset.mem_filter.mpr ⟨C.hS₁, Finset.subset_union_right⟩) h),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩, ?_⟩
      rwa [card_inter_subtype_eq hSA, ← h1X, Finset.inter_left_comm, Finset.inter_eq_left.mpr hSA,
        Finset.inter_comm]
    · rintro ⟨⟨hne, hsU⟩, h3⟩
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      refine ⟨S, ⟨⟨fun h ↦ hne (by rw [h]), hSU, hSA⟩, ?_⟩, rfl⟩
      rwa [card_inter_subtype_eq hSA, ← h1X, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm] at h3
  have himg_FX2 : FX2.image (Finset.subtype (· ∈ C.AX)) = splitFilterTwo C.UX S₁X (C.mkAX PX) := by
    ext s; rw [Finset.mem_image]
    simp only [FX2, splitFilterTwo_def, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨⟨hSne, hSU, hSA⟩, h3⟩, rfl⟩
      refine ⟨⟨fun h ↦ hSne (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
        (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
        (Finset.mem_filter.mpr ⟨C.hS₁, Finset.subset_union_right⟩) h),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩, ?_⟩
      rwa [hAXc, card_inter_subtype_eq hSA, ← h1cX, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm]
    · rintro ⟨⟨hne, hsU⟩, h3⟩
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      refine ⟨S, ⟨⟨fun h ↦ hne (by rw [h]), hSU, hSA⟩, ?_⟩, rfl⟩
      rwa [hAXc, card_inter_subtype_eq hSA, ← h1cX, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm] at h3
  have himg_FZ1 : FZ1.image (Finset.subtype (· ∈ C.AZ)) = splitFilterOne C.UZ S₃Z (C.mkAZ PZ) := by
    ext s; rw [Finset.mem_image]
    simp only [FZ1, splitFilterOne_def, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨⟨hSne, hSU, hSA⟩, h3⟩, rfl⟩
      refine ⟨⟨fun h ↦ hSne (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
        (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
        (Finset.mem_filter.mpr ⟨C.hS₃, Finset.subset_union_right⟩) h),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩, ?_⟩
      rwa [card_inter_subtype_eq hSA, ← h11Z, Finset.inter_left_comm, Finset.inter_eq_left.mpr hSA,
        Finset.inter_comm]
    · rintro ⟨⟨hne, hsU⟩, h3⟩
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      refine ⟨S, ⟨⟨fun h ↦ hne (by rw [h]), hSU, hSA⟩, ?_⟩, rfl⟩
      rwa [card_inter_subtype_eq hSA, ← h11Z, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm] at h3
  have himg_FZ2 : FZ2.image (Finset.subtype (· ∈ C.AZ)) = splitFilterTwo C.UZ S₃Z (C.mkAZ PZ) := by
    ext s; rw [Finset.mem_image]
    simp only [FZ2, splitFilterTwo_def, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨⟨hSne, hSU, hSA⟩, h1⟩, rfl⟩
      refine ⟨⟨fun h ↦ hSne (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
        (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
        (Finset.mem_filter.mpr ⟨C.hS₃, Finset.subset_union_right⟩) h),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩, ?_⟩
      have hc := card_inter_add_card_inter_compl (S.subtype (· ∈ C.AZ)) (C.mkAZ PZ)
      rw [card_subtype_eq hSA, C.hU_four S hSU, card_inter_subtype_eq hSA, ← h11Z,
        Finset.inter_left_comm, Finset.inter_eq_left.mpr hSA, Finset.inter_comm] at hc; omega
    · rintro ⟨⟨hne, hsU⟩, h3⟩
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      refine ⟨S, ⟨⟨fun h ↦ hne (by rw [h]), hSU, hSA⟩, ?_⟩, rfl⟩
      have hc := card_inter_add_card_inter_compl (S.subtype (· ∈ C.AZ)) (C.mkAZ PZ)
      rw [card_subtype_eq hSA, C.hU_four S hSU, card_inter_subtype_eq hSA, ← h11Z,
        Finset.inter_left_comm, Finset.inter_eq_left.mpr hSA, Finset.inter_comm] at hc; omega
  have himg_FY1 : FY1.image (Finset.subtype (· ∈ C.AY)) = splitFilterOne C.UY S₂Y (C.mkAY PY) := by
    ext s; rw [Finset.mem_image]
    simp only [FY1, splitFilterOne_def, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨⟨hSne, hSU, hSA⟩, h1⟩, rfl⟩
      refine ⟨⟨fun h ↦ hSne (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
        (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
        (Finset.mem_filter.mpr ⟨C.hS₂, Finset.subset_union_right⟩) h),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩, ?_⟩
      have hc := card_inter_add_card_inter_compl (S.subtype (· ∈ C.AY)) (C.mkAY PY)
      rw [card_subtype_eq hSA, C.hU_four S hSU, hAYc, ← h21Y,
        card_inter_subtype_eq hSA (P := A₂₁ ∩ C.AY), Finset.inter_comm A₂₁ C.AY,
        ← Finset.inter_assoc, Finset.inter_eq_left.mpr hSA] at hc; omega
    · rintro ⟨⟨hne, hsU⟩, h3⟩
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      refine ⟨S, ⟨⟨fun h ↦ hne (by rw [h]), hSU, hSA⟩, ?_⟩, rfl⟩
      have hc := card_inter_add_card_inter_compl (S.subtype (· ∈ C.AY)) (C.mkAY PY)
      rw [card_subtype_eq hSA, C.hU_four S hSU, hAYc, ← h21Y,
        card_inter_subtype_eq hSA (P := A₂₁ ∩ C.AY), Finset.inter_comm A₂₁ C.AY,
        ← Finset.inter_assoc, Finset.inter_eq_left.mpr hSA] at hc; omega
  have himg_FY2 : FY2.image (Finset.subtype (· ∈ C.AY)) = splitFilterTwo C.UY S₂Y (C.mkAY PY) := by
    ext s; rw [Finset.mem_image]
    simp only [FY2, splitFilterTwo_def, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨⟨hSne, hSU, hSA⟩, h3⟩, rfl⟩
      refine ⟨⟨fun h ↦ hSne (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
        (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
        (Finset.mem_filter.mpr ⟨C.hS₂, Finset.subset_union_right⟩) h),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩, ?_⟩
      rwa [hAYc, card_inter_subtype_eq hSA, ← h21Y, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm]
    · rintro ⟨⟨hne, hsU⟩, h3⟩
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      refine ⟨S, ⟨⟨fun h ↦ hne (by rw [h]), hSU, hSA⟩, ?_⟩, rfl⟩
      rwa [hAYc, card_inter_subtype_eq hSA, ← h21Y, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm] at h3
  have hY_le1 : ∀ S ∈ C.U, S ⊆ C.AY → (S ∩ A₁).card ≤ 1 := fun S _ hSA ↦ by
    have hsub : S ∩ A₁ ⊆ {C.i₅} := by
      rw [← h1Y]; exact fun x hx ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hSA (Finset.mem_inter.mp hx).1⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hZ_ge3 : ∀ S ∈ C.U, S ⊆ C.AZ → 3 ≤ (S ∩ A₁).card := fun S hSU hSA ↦ by
    have hsub : S ∩ A₁ᶜ ⊆ {C.i₆} := by
      rw [← h1cZ]; exact fun x hx ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hSA (Finset.mem_inter.mp hx).1⟩
    have hle := (Finset.card_le_card hsub).trans (by simp : ({C.i₆} : Finset I).card ≤ 1)
    have hc := card_inter_add_card_inter_compl S A₁; rw [C.hU_four S hSU] at hc; omega
  have hZ_not1 : ∀ S ∈ C.UZ₀, S ≠ C.S₁ := fun S hS hEq ↦ by
    have h3Z : C.i₃ ∈ C.AZ := (Finset.mem_filter.mp hS).2 (hEq ▸ by simp [DoubleCtx.S₁_def])
    rcases Finset.mem_union.mp h3Z with hZ' | hS₃
    · exact (C.notMem_of_S₀ (by simp : C.i₃ ∈ C.S₀)).2.2 hZ'
    · simp [DoubleCtx.S₃_def, hnd, Ne.symm] at hS₃
  have hY_not1 : ∀ S ∈ C.UY₀, S ≠ C.S₁ := fun S hS hEq ↦ by
    have h1Y' : C.i₁ ∈ C.AY := (Finset.mem_filter.mp hS).2 (hEq ▸ by simp [DoubleCtx.S₁_def])
    rcases Finset.mem_union.mp h1Y' with hY' | hS₂
    · exact (C.notMem_of_S₀ (by simp : C.i₁ ∈ C.S₀)).2.1 hY'
    · simp [DoubleCtx.S₂_def, hnd] at hS₂
  have hU₁_eq : U₁ = FX1.image (Finset.image (mapToOne A₁)) ∪
      C.UZ₀.image (Finset.image (mapToOne A₁)) := by
    ext s; simp only [U₁, splitSubsetsOne_def, splitFilterOne_def, FX1, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨⟨hSne, hSU⟩, h3⟩, rfl⟩
      rcases C.hU S hSU with hSA | hSA | hSA
      · exact Or.inl ⟨S, ⟨⟨hSne, hSU, hSA⟩, h3⟩, rfl⟩
      · have := hY_le1 S hSU hSA; omega
      · exact Or.inr ⟨S, ⟨hSU, hSA⟩, rfl⟩
    · rintro (⟨S, ⟨⟨hSne, hSU, _⟩, h3⟩, rfl⟩ | ⟨S, ⟨hSU, hSA⟩, rfl⟩)
      · exact ⟨S, ⟨⟨hSne, hSU⟩, h3⟩, rfl⟩
      · exact ⟨S, ⟨⟨hZ_not1 S (Finset.mem_filter.mpr ⟨hSU, hSA⟩), hSU⟩, hZ_ge3 S hSU hSA⟩, rfl⟩
  have hU₂_eq : U₂ = FX2.image (Finset.image (mapToTwo A₁)) ∪
      C.UY₀.image (Finset.image (mapToTwo A₁)) := by
    ext s; simp only [U₂, splitSubsetsTwo_def, splitFilterTwo_def, FX2, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨⟨hSne, hSU⟩, h3⟩, rfl⟩
      rcases C.hU S hSU with hSA | hSA | hSA
      · exact Or.inl ⟨S, ⟨⟨hSne, hSU, hSA⟩, h3⟩, rfl⟩
      · exact Or.inr ⟨S, ⟨hSU, hSA⟩, rfl⟩
      · have hc := card_inter_add_card_inter_compl S A₁
        have h3' := hZ_ge3 S hSU hSA; rw [C.hU_four S hSU] at hc; omega
    · rintro (⟨S, ⟨⟨hSne, hSU, _⟩, h3⟩, rfl⟩ | ⟨S, ⟨hSU, hSA⟩, rfl⟩)
      · exact ⟨S, ⟨⟨hSne, hSU⟩, h3⟩, rfl⟩
      · have hc := card_inter_add_card_inter_compl S A₁
        have h1' := hY_le1 S hSU hSA; rw [C.hU_four S hSU] at hc
        exact ⟨S, ⟨⟨hY_not1 S (Finset.mem_filter.mpr ⟨hSU, hSA⟩), hSU⟩, by omega⟩, rfl⟩
  have hX_ne_S₃ : ∀ S ∈ FX1, S.image (mapToOne A₁) ≠ C.S₃.image (mapToOne A₁) := fun S hS hEq ↦ by
    have h5A₁ : C.i₅ ∈ A₁ := by simp [A₁]
    have hm : some ⟨C.i₅, h5A₁⟩ ∈ S.image (mapToOne A₁) := by
      rw [hEq]; exact Finset.mem_image.mpr ⟨C.i₅, by simp [DoubleCtx.S₃_def], mapToOne_of_mem h5A₁⟩
    rcases Finset.mem_image.mp hm with ⟨x, hxS, hx5⟩
    by_cases hxA : x ∈ A₁
    · rw [mapToOne_of_mem hxA] at hx5
      have hxi : x = C.i₅ := congrArg Subtype.val (Option.some.inj hx5)
      have h5AX : C.i₅ ∈ C.AX := hxi ▸
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1)).2 hxS
      rcases Finset.mem_union.mp h5AX with hX' | hS₁
      · exact (C.notMem_of_S₀ (by simp : C.i₅ ∈ C.S₀)).1 hX'
      · simp [DoubleCtx.S₁_def, hnd, Ne.symm] at hS₁
    · rw [mapToOne_of_notMem hxA] at hx5; exact absurd hx5 (by simp)
  have hX_ne_S₂ : ∀ S ∈ FX2, S.image (mapToTwo A₁) ≠ C.S₂.image (mapToTwo A₁) := fun S hS hEq ↦ by
    have h6A₁ : C.i₆ ∉ A₁ := by
      have h6 := C.notMem_of_S₀ (x := C.i₆) (by simp)
      have h6PX : C.i₆ ∉ PX := fun h ↦ h6.1 (hPX h)
      simp [A₁, hnd, Ne.symm, h6.2.2, h6PX]
    have hm : some ⟨C.i₆, Finset.mem_compl.mpr h6A₁⟩ ∈ S.image (mapToTwo A₁) := by
      rw [hEq]; exact Finset.mem_image.mpr ⟨C.i₆, by simp [DoubleCtx.S₂_def],
        mapToTwo_of_notMem_left h6A₁⟩
    rcases Finset.mem_image.mp hm with ⟨x, hxS, hx6⟩
    by_cases hxA : x ∈ A₁
    · rw [mapToTwo_eq_none_of_mem hxA] at hx6; exact absurd hx6 (by simp)
    · rw [mapToTwo_of_notMem_left hxA] at hx6
      have hxi : x = C.i₆ := congrArg Subtype.val (Option.some.inj hx6)
      have h6AX : C.i₆ ∈ C.AX := hxi ▸
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1)).2 hxS
      rcases Finset.mem_union.mp h6AX with hX' | hS₁
      · exact (C.notMem_of_S₀ (by simp : C.i₆ ∈ C.S₀)).1 hX'
      · simp [DoubleCtx.S₁_def, hnd, Ne.symm] at hS₁
  have hU11_eq : splitSubsetsOne U₁ (C.S₃.image (mapToOne A₁)) B₁ =
      FX1.image (Finset.image (mapToOne B₁ ∘ mapToOne A₁)) ∪
      FZ1.image (Finset.image (mapToOne B₁ ∘ mapToOne A₁)) := by
    ext s; simp only [splitSubsetsOne_def, Finset.mem_union, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht_er, h3⟩ := Finset.mem_filter.mp ht
      obtain ⟨hne, htU₁⟩ := Finset.mem_erase.mp ht_er
      rw [hU₁_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at htU₁
      rcases htU₁ with ⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩
      · exact Or.inl ⟨S, hSF, Finset.image_image.symm⟩
      · rw [card_inter_liftOpt_eq h11sub] at h3
        exact Or.inr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hne (by rw [h]), hSF⟩, h3⟩, Finset.image_image.symm⟩
    · rintro (⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩)
      · have hSA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).2
        have h3 := (Finset.mem_filter.mp hSF).2
        refine ⟨S.image (mapToOne A₁), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨hX_ne_S₃ S hSF, hU₁_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hSF)⟩,
          ?_⟩, Finset.image_image⟩
        rw [card_inter_liftOpt_eq h11sub, ← Finset.inter_eq_left.mpr hSA,
          Finset.inter_right_comm, Finset.inter_assoc, h11X, ← h1X, ← Finset.inter_assoc,
          Finset.inter_right_comm, Finset.inter_eq_left.mpr hSA]; exact h3
      · obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hSF
        obtain ⟨hSne, hSZ⟩ := Finset.mem_erase.mp hSe
        refine ⟨S.image (mapToOne A₁), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun hEq ↦ hSne (finset_image_eq_of_injOn hinjZ
            (Finset.mem_filter.mp hSZ).2 Finset.subset_union_right hEq),
          hU₁_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hSZ)⟩, ?_⟩,
          Finset.image_image⟩
        rwa [card_inter_liftOpt_eq h11sub]
  have hU12_eq : splitSubsetsTwo U₁ (C.S₃.image (mapToOne A₁)) B₁ =
      FZ2.image (Finset.image (mapToTwo B₁ ∘ mapToOne A₁)) := by
    ext s; simp only [splitSubsetsTwo_def, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht_er, h3⟩ := Finset.mem_filter.mp ht
      obtain ⟨hne, htU₁⟩ := Finset.mem_erase.mp ht_er
      rw [hU₁_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at htU₁
      rcases htU₁ with ⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩
      · have hSU := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).1
        have hSA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).2
        have h4 : (S.image (mapToOne A₁)).card = 4 :=
          card_image_mapToOne_of_card_inter (C.hU_four S hSU) (Finset.mem_filter.mp hSF).2
        have hc := card_inter_add_card_inter_compl (S.image (mapToOne A₁)) B₁
        rw [h4, card_inter_liftOpt_eq h11sub, ← Finset.inter_eq_left.mpr hSA,
          Finset.inter_right_comm, Finset.inter_assoc, h11X, ← h1X, ← Finset.inter_assoc,
          Finset.inter_right_comm, Finset.inter_eq_left.mpr hSA] at hc
        have := (Finset.mem_filter.mp hSF).2; omega
      · obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
        have h4 : (S.image (mapToOne A₁)).card = 4 :=
          card_image_mapToOne_of_card_inter (C.hU_four S hSU) (hZ_ge3 S hSU hSA)
        have hc := card_inter_add_card_inter_compl (S.image (mapToOne A₁)) B₁
        rw [h4, card_inter_liftOpt_eq h11sub] at hc
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hne (by rw [h]), hSF⟩, by omega⟩, Finset.image_image.symm⟩
    · rintro ⟨S, hSF, rfl⟩
      obtain ⟨hSe, h1⟩ := Finset.mem_filter.mp hSF
      obtain ⟨hSne, hSZ⟩ := Finset.mem_erase.mp hSe
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSZ
      have h4 : (S.image (mapToOne A₁)).card = 4 :=
        card_image_mapToOne_of_card_inter (C.hU_four S hSU) (hZ_ge3 S hSU hSA)
      have hc := card_inter_add_card_inter_compl (S.image (mapToOne A₁)) B₁
      rw [h4, card_inter_liftOpt_eq h11sub] at hc
      exact ⟨S.image (mapToOne A₁), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun hEq ↦ hSne (finset_image_eq_of_injOn hinjZ hSA
          Finset.subset_union_right hEq),
        hU₁_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hSZ)⟩, by omega⟩,
        Finset.image_image⟩
  have hU21_eq : splitSubsetsOne U₂ (C.S₂.image (mapToTwo A₁)) B₂ =
      FX2.image (Finset.image (mapToOne B₂ ∘ mapToOne (A₁ᶜ : Finset I))) ∪
      FY2.image (Finset.image (mapToOne B₂ ∘ mapToOne (A₁ᶜ : Finset I))) := by
    ext s; simp only [splitSubsetsOne_def, Finset.mem_union, Finset.mem_image,
      ← mapToTwo_eq_mapToOne_compl]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht_er, h3⟩ := Finset.mem_filter.mp ht
      obtain ⟨hne, htU₂⟩ := Finset.mem_erase.mp ht_er
      rw [hU₂_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at htU₂
      rcases htU₂ with ⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩
      · exact Or.inl ⟨S, hSF, Finset.image_image.symm⟩
      · rw [mapToTwo_eq_mapToOne_compl, card_inter_liftOpt_eq h21sub] at h3
        exact Or.inr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hne (by rw [h]), hSF⟩, h3⟩, Finset.image_image.symm⟩
    · rintro (⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩)
      · have hSA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).2
        have h3 := (Finset.mem_filter.mp hSF).2
        refine ⟨S.image (mapToTwo A₁), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨hX_ne_S₂ S hSF, hU₂_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hSF)⟩,
          ?_⟩, Finset.image_image⟩
        rw [mapToTwo_eq_mapToOne_compl, card_inter_liftOpt_eq h21sub,
          ← Finset.inter_eq_left.mpr hSA,
          Finset.inter_right_comm, Finset.inter_assoc, h21X, ← h1cX, ← Finset.inter_assoc,
          Finset.inter_right_comm, Finset.inter_eq_left.mpr hSA]; exact h3
      · obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hSF
        obtain ⟨hSne, hSY⟩ := Finset.mem_erase.mp hSe
        refine ⟨S.image (mapToTwo A₁), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun hEq ↦ hSne (finset_image_eq_of_injOn hinjY
            (Finset.mem_filter.mp hSY).2 Finset.subset_union_right hEq),
          hU₂_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hSY)⟩, ?_⟩,
          Finset.image_image⟩
        rwa [mapToTwo_eq_mapToOne_compl, card_inter_liftOpt_eq h21sub]
  have hU22_eq : splitSubsetsTwo U₂ (C.S₂.image (mapToTwo A₁)) B₂ =
      FY1.image (Finset.image (mapToTwo B₂ ∘ mapToOne (A₁ᶜ : Finset I))) := by
    ext s; simp only [splitSubsetsTwo_def, Finset.mem_image, ← mapToTwo_eq_mapToOne_compl]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht_er, h3⟩ := Finset.mem_filter.mp ht
      obtain ⟨hne, htU₂⟩ := Finset.mem_erase.mp ht_er
      rw [hU₂_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at htU₂
      rcases htU₂ with ⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩
      · have hSU := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).1
        have hSA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).2
        have h4 : (S.image (mapToTwo A₁)).card = 4 :=
          card_image_mapToTwo_of_card_inter (C.hU_four S hSU) (Finset.mem_filter.mp hSF).2
        have hc := card_inter_add_card_inter_compl (S.image (mapToTwo A₁)) B₂
        simp_rw [mapToTwo_eq_mapToOne_compl] at h4 hc h3
        rw [h4, card_inter_liftOpt_eq h21sub, ← Finset.inter_eq_left.mpr hSA,
          Finset.inter_right_comm, Finset.inter_assoc, h21X, ← h1cX, ← Finset.inter_assoc,
          Finset.inter_right_comm, Finset.inter_eq_left.mpr hSA] at hc
        have := (Finset.mem_filter.mp hSF).2; omega
      · obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
        have h4 : (S.image (mapToTwo A₁)).card = 4 := by
          have hc0 := card_inter_add_card_inter_compl S A₁
          have h10 := hY_le1 S hSU hSA; rw [C.hU_four S hSU] at hc0
          exact card_image_mapToTwo_of_card_inter (C.hU_four S hSU) (by omega)
        have hc := card_inter_add_card_inter_compl (S.image (mapToTwo A₁)) B₂
        simp_rw [mapToTwo_eq_mapToOne_compl] at h4 hc h3
        rw [h4, card_inter_liftOpt_eq h21sub] at hc
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hne (by rw [h]), hSF⟩, by omega⟩, Finset.image_image.symm⟩
    · rintro ⟨S, hSF, rfl⟩
      obtain ⟨hSe, h1⟩ := Finset.mem_filter.mp hSF
      obtain ⟨hSne, hSY⟩ := Finset.mem_erase.mp hSe
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSY
      have h4 : (S.image (mapToTwo A₁)).card = 4 := by
        have hc0 := card_inter_add_card_inter_compl S A₁
        have h10 := hY_le1 S hSU hSA; rw [C.hU_four S hSU] at hc0
        exact card_image_mapToTwo_of_card_inter (C.hU_four S hSU) (by omega)
      have hc := card_inter_add_card_inter_compl (S.image (mapToTwo A₁)) B₂
      rw [h4, mapToTwo_eq_mapToOne_compl, card_inter_liftOpt_eq h21sub] at hc
      exact ⟨S.image (mapToTwo A₁), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun hEq ↦ hSne (finset_image_eq_of_injOn hinjY hSA
          Finset.subset_union_right hEq),
        hU₂_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hSY)⟩,
        by rw [mapToTwo_eq_mapToOne_compl]; omega⟩, Finset.image_image⟩
  have hd11 : crossRatioDegree (Option B₁) (splitSubsetsOne U₁ (C.S₃.image (mapToOne A₁)) B₁) =
      crossRatioDegree (Option (C.mkAX PX)) (splitSubsetsOne C.UX S₁X (C.mkAX PX)) *
      crossRatioDegree (Option (C.mkAZ PZ)) (splitSubsetsOne C.UZ S₃Z (C.mkAZ PZ)) := by
    rw [hU11_eq, splitSubsetsOne_def, splitSubsetsOne_def, ← himg_FX1, ← himg_FZ1]
    exact vertex_three_overlap_eq C.h12 h11sub rfl
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₁ ∈ C.S₀)).1 (hPX h))
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₂ ∈ C.S₀)).1 (hPX h))
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₁ ∈ C.S₀)).2.2 (hPZ h))
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₂ ∈ C.S₀)).2.2 (hPZ h))
      (C.hXZ.mono hPX hPZ)
      (Finset.union_subset (fun x hx ↦ by
        simp only [DoubleCtx.AX_def, DoubleCtx.S₁_def,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp) (hPX.trans Finset.subset_union_left)) h11X
      (Finset.union_subset (fun x hx ↦ by
        simp only [DoubleCtx.AZ_def, DoubleCtx.S₃_def,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp) (hPZ.trans Finset.subset_union_left)) h11Z rfl rfl
      (fun S hS ↦ by
        obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hSe)
        refine ⟨hSA, ?_⟩
        rw [← Finset.image_image]
        refine card_image_mapToOne_of_card_inter
          (card_image_mapToOne_of_card_inter (C.hU_four S hSU) h3) ?_
        rw [card_inter_liftOpt_eq h11sub, ← Finset.inter_eq_left.mpr hSA,
          Finset.inter_right_comm, Finset.inter_assoc, h11X, ← h1X, ← Finset.inter_assoc,
          Finset.inter_right_comm, Finset.inter_eq_left.mpr hSA]; exact h3)
      (fun S hS ↦ by
        obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hSe)
        refine ⟨hSA, ?_⟩
        rw [← Finset.image_image]
        refine card_image_mapToOne_of_card_inter
          (card_image_mapToOne_of_card_inter (C.hU_four S hSU) (hZ_ge3 S hSU hSA)) ?_
        rwa [card_inter_liftOpt_eq h11sub])
  have hd21 : crossRatioDegree (Option B₂) (splitSubsetsOne U₂ (C.S₂.image (mapToTwo A₁)) B₂) =
      crossRatioDegree (Option ((C.mkAX PX)ᶜ : Finset C.AX))
        (splitSubsetsTwo C.UX S₁X (C.mkAX PX)) *
      crossRatioDegree (Option ((C.mkAY PY)ᶜ : Finset C.AY))
        (splitSubsetsTwo C.UY S₂Y (C.mkAY PY)) := by
    rw [hU21_eq, splitSubsetsTwo_def, splitSubsetsTwo_def, mapToTwo_eq_mapToOne_compl,
      mapToTwo_eq_mapToOne_compl, ← himg_FX2, ← himg_FY2]
    exact vertex_three_overlap_eq C.h34 h21sub rfl
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₃ ∈ C.S₀)).1 (Finset.mem_sdiff.mp h).1)
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₄ ∈ C.S₀)).1 (Finset.mem_sdiff.mp h).1)
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₃ ∈ C.S₀)).2.1 (Finset.mem_sdiff.mp h).1)
      (fun h ↦ (C.notMem_of_S₀ (by simp : C.i₄ ∈ C.S₀)).2.1 (Finset.mem_sdiff.mp h).1)
      (C.hXY.mono Finset.sdiff_subset Finset.sdiff_subset)
      (Finset.union_subset (fun x hx ↦ by
        simp only [DoubleCtx.AX_def, DoubleCtx.S₁_def,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
        (Finset.sdiff_subset.trans Finset.subset_union_left)) h21X
      (Finset.union_subset (fun x hx ↦ by
        simp only [DoubleCtx.AY_def, DoubleCtx.S₂_def,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp) (Finset.sdiff_subset.trans Finset.subset_union_left))
      h21Y hAXc hAYc
      (fun S hS ↦ by
        obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hSe)
        refine ⟨hSA, ?_⟩
        rw [← Finset.image_image]
        refine card_image_mapToOne_of_card_inter
          (card_image_mapToOne_of_card_inter (C.hU_four S hSU) h3) ?_
        rw [card_inter_liftOpt_eq h21sub, ← Finset.inter_eq_left.mpr hSA,
          Finset.inter_right_comm, Finset.inter_assoc, h21X, ← h1cX, ← Finset.inter_assoc,
          Finset.inter_right_comm, Finset.inter_eq_left.mpr hSA]; exact h3)
      (fun S hS ↦ by
        obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hSe)
        refine ⟨hSA, ?_⟩
        rw [← Finset.image_image]
        have hc0 := card_inter_add_card_inter_compl S A₁
        have h10 := hY_le1 S hSU hSA; rw [C.hU_four S hSU] at hc0
        refine card_image_mapToOne_of_card_inter
          (card_image_mapToOne_of_card_inter (C.hU_four S hSU) (by omega)) ?_
        rwa [card_inter_liftOpt_eq h21sub])
  have hd12 : crossRatioDegree (Option (B₁ᶜ : Finset (Option A₁)))
        (splitSubsetsTwo U₁ (C.S₃.image (mapToOne A₁)) B₁) =
      crossRatioDegree (Option ((C.mkAZ PZ)ᶜ : Finset C.AZ))
        (splitSubsetsTwo C.UZ S₃Z (C.mkAZ PZ)) := by
    rw [hU12_eq, splitSubsetsTwo_def, mapToTwo_eq_mapToOne_compl, ← himg_FZ2]
    refine vertex_compl_eq (q := C.i₆) h11sub (by simp) ?_ ?_ ?_ ?_
      (fun S hS ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1)).2)
    · have h6 := C.notMem_of_S₀ (x := C.i₆) (by simp)
      have h6PX : C.i₆ ∉ PX := fun h ↦ h6.1 (hPX h)
      simp [A₁, hnd, Ne.symm, h6.2.2, h6PX]
    · rw [h12diff]; exact Finset.union_subset (by simp)
        (Finset.sdiff_subset.trans Finset.subset_union_left)
    · intro x hxZ hxA; exact Finset.mem_singleton.mp (h1cZ ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_compl.mpr hxA, hxZ⟩)
    · rw [hAZc, h12diff]; congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ((h | h) | h); exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)],
        by rintro (h | h | h); exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr h]⟩
  have hd22 : crossRatioDegree (Option (B₂ᶜ : Finset (Option (A₁ᶜ : Finset I))))
        (splitSubsetsTwo U₂ (C.S₂.image (mapToTwo A₁)) B₂) =
      crossRatioDegree (Option (C.mkAY PY)) (splitSubsetsOne C.UY S₂Y (C.mkAY PY)) := by
    rw [hU22_eq, splitSubsetsOne_def, ← himg_FY1]
    refine vertex_compl_eq (q := C.i₅) h21sub (by simp) ?_ ?_ ?_ ?_
      (fun S hS ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1)).2)
    · simp [A₁]
    · rw [h22diff]; exact Finset.union_subset (by simp) (hPY.trans Finset.subset_union_left)
    · intro x hxY hxAc; exact Finset.mem_singleton.mp (h1Y ▸ Finset.mem_inter.mpr
        ⟨by simpa using hxAc, hxY⟩)
    · rw [BalancedCtx.mkAY_def, h22diff]; congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ((h | h) | h); exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)],
        by rintro (h | h | h); exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]⟩
  have hterm : C.lhsTerm (A₁, A₁₁, A₂₁) = C.rhsTerm (C.mkAX PX, C.mkAY PY, C.mkAZ PZ) := by
    rw [BalancedCtx.lhsTerm_def, BalancedCtx.rhsTerm_def]; dsimp only
    rw [hd11, hd12, hd21, hd22]; ring
  refine ⟨hterm, fun hrhs ↦ Finset.mem_filter.mpr ⟨hgold.1, ?_, ?_⟩⟩
  · simp only [BalancedCtx.rhsTerm_def, mul_ne_zero_iff] at hrhs
    have hAX_card : (C.mkAX PX).card = PX.card + 2 := by
      rw [BalancedCtx.mkAX_def, card_subtype_eq
        (Finset.union_subset (fun x hx ↦ by
          simp only [DoubleCtx.AX_def, DoubleCtx.S₁_def,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp) (hPX.trans Finset.subset_union_left)),
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl <;> exact (C.notMem_of_S₀ (by simp)).1 (hPX h2)),
        Finset.card_pair C.h12]; omega
    have hX1_c : (splitSubsetsOne C.UX S₁X (C.mkAX PX)).card = PX.card := by
      have hv : (splitSubsetsOne C.UX S₁X (C.mkAX PX)).card + 3 =
          Fintype.card (Option (C.mkAX PX)) := by
        by_contra hne; exact hrhs.1.1.1 (crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne h.2.1)
      rw [Fintype.card_option, Fintype.card_coe, hAX_card] at hv; omega
    let g₁ : Option (C.mkAX PX) → Option A₁ := Option.map fun t ↦
      ⟨t.1.1, by
        have hm := Finset.mem_subtype.mp t.2
        rcases Finset.mem_union.mp hm with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1 <;> simp [A₁, h1]
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)⟩
    have hg₁_inj : Function.Injective g₁ := Option.map_injective fun t₁ t₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : A₁ → I) h))
    have hFX1_eq : FX1.image (Finset.image (mapToOne A₁)) =
        (splitSubsetsOne C.UX S₁X (C.mkAX PX)).image (Finset.image g₁) := by
      rw [splitSubsetsOne_def, ← himg_FX1, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun S hSF ↦ ?_
      have hSA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).2
      ext o; simp only [Function.comp_apply, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxS, rfl⟩
        refine ⟨mapToOne (C.mkAX PX) ⟨x, hSA hxS⟩, ⟨x, hSA hxS, hxS, rfl⟩, ?_⟩
        by_cases hxA : x ∈ A₁
        · have hxM : (⟨x, hSA hxS⟩ : C.AX) ∈ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact Finset.mem_inter.mpr ⟨hxA, hSA hxS⟩
          rw [mapToOne_of_mem hxM, mapToOne_of_mem hxA]; rfl
        · have hxM : (⟨x, hSA hxS⟩ : C.AX) ∉ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact fun h ↦ hxA (Finset.mem_inter.mp h).1
          rw [mapToOne_of_notMem hxM, mapToOne_of_notMem hxA]; rfl
      · rintro ⟨_, ⟨x, hxE, hxS, rfl⟩, rfl⟩
        refine ⟨x, hxS, ?_⟩
        by_cases hxA : x ∈ A₁
        · have hxM : (⟨x, hxE⟩ : C.AX) ∈ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact Finset.mem_inter.mpr ⟨hxA, hxE⟩
          rw [mapToOne_of_mem hxM, mapToOne_of_mem hxA]; rfl
        · have hxM : (⟨x, hxE⟩ : C.AX) ∉ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact fun h ↦ hxA (Finset.mem_inter.mp h).1
          rw [mapToOne_of_notMem hxM, mapToOne_of_notMem hxA]; rfl
    have hdisj1 : Disjoint (FX1.image (Finset.image (mapToOne A₁)))
        (C.UZ₀.image (Finset.image (mapToOne A₁))) := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨SX, hSX, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨SZ, hSZ, hEq⟩
      have hSX_sub :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSX).1)).2
      have hSZ_sub := (Finset.mem_filter.mp hSZ).2
      have hsub : SX ∩ A₁ ⊆ {C.i₁, C.i₂} := fun x hx ↦ by
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxA⟩
        have hm : some ⟨x, hxA⟩ ∈ SZ.image (mapToOne A₁) :=
          hEq ▸ Finset.mem_image.mpr ⟨x, hxS, mapToOne_of_mem hxA⟩
        rcases Finset.mem_image.mp hm with ⟨y, hyS, hyx⟩
        by_cases hyA : y ∈ A₁
        · rw [mapToOne_of_mem hyA] at hyx
          have hxy : x = y := (congrArg Subtype.val (Option.some.inj hyx)).symm
          have hxAX : x ∈ C.AX := hSX_sub hxS
          have hxAZ : x ∈ C.AZ := hxy ▸ hSZ_sub hyS
          rcases Finset.mem_union.mp hxAX with hX' | hS₁ <;>
            rcases Finset.mem_union.mp hxAZ with hZ' | hS₃
          · exact absurd hZ' (Finset.disjoint_left.mp C.hXZ hX')
          · exact absurd hX' (Finset.disjoint_left.mp C.hS₀X (C.S_subsets.2.2 hS₃))
          · exact absurd hZ' (Finset.disjoint_left.mp C.hS₀Z (C.S_subsets.1 hS₁))
          · simp only [DoubleCtx.S₁_def, DoubleCtx.S₃_def, Finset.mem_insert,
              Finset.mem_singleton] at hS₁ hS₃ ⊢
            rcases hS₁ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp [hnd, Ne.symm] at hS₃
            · simp [hnd, Ne.symm] at hS₃
        · rw [mapToOne_of_notMem hyA] at hyx; exact absurd hyx (by simp)
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      have h3 := (Finset.mem_filter.mp hSX).2; omega
    have hA₁_c : A₁.card = PX.card + C.Z.card + 3 := by
      have hd1 : Disjoint ({C.i₁, C.i₂, C.i₅} : Finset I) PX :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (C.notMem_of_S₀ (by
            simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | rfl <;> simp)).1 (hPX h2)
      have hd2 : Disjoint ({C.i₁, C.i₂, C.i₅} ∪ PX) C.Z := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦
          (C.notMem_of_S₀ (by
            simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | rfl <;> simp)).2.2 h2, C.hXZ.mono_left hPX⟩
      dsimp only [A₁]
      rw [BalancedCtx.mkA₁_def, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1,
        Finset.card_insert_of_notMem (by simp [C.h12, C.h15]), Finset.card_pair C.h25]; omega
    change U₁.card = A₁.card - 2
    rw [hU₁_eq, Finset.card_union_of_disjoint hdisj1, hFX1_eq,
      Finset.card_image_of_injective _ (Finset.image_injective hg₁_inj), hX1_c,
      Finset.card_image_of_injOn (fun S hS T hT hEq ↦
        finset_image_eq_of_injOn hinjZ (Finset.mem_filter.mp hS).2
          (Finset.mem_filter.mp hT).2 hEq), C.hUZ_card, hA₁_c]; omega
  · simp only [BalancedCtx.rhsTerm_def, mul_ne_zero_iff] at hrhs
    have hAXc_card : ((C.mkAX PX)ᶜ : Finset C.AX).card = (C.X \ PX).card + 2 := by
      rw [hAXc, card_subtype_eq
        (Finset.union_subset (fun x hx ↦ by
          simp only [DoubleCtx.AX_def, DoubleCtx.S₁_def,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp) (Finset.sdiff_subset.trans Finset.subset_union_left)),
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl <;>
            exact (C.notMem_of_S₀ (by simp)).1 (Finset.mem_sdiff.mp h2).1),
        Finset.card_pair C.h34]; omega
    have hX2_c : (splitSubsetsTwo C.UX S₁X (C.mkAX PX)).card = (C.X \ PX).card := by
      have hv : (splitSubsetsTwo C.UX S₁X (C.mkAX PX)).card + 3 =
          Fintype.card (Option ((C.mkAX PX)ᶜ : Finset C.AX)) := by
        by_contra hne; exact hrhs.1.1.2 (crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne h.2.1)
      rw [Fintype.card_option, Fintype.card_coe, hAXc_card] at hv; omega
    let g₂ : Option ((C.mkAX PX)ᶜ : Finset C.AX) → Option (A₁ᶜ : Finset I) := Option.map fun t ↦
      ⟨t.1.1, by
        have ht2 := Finset.mem_subtype.mp ((Finset.ext_iff.mp hAXc t.1).mp t.2)
        rw [hA₁c]; rcases Finset.mem_union.mp ht2 with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h1 | h1 <;> simp [h1]
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)⟩
    have hg₂_inj : Function.Injective g₂ := Option.map_injective fun t₁ t₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : (A₁ᶜ : Finset I) → I) h))
    have hFX2_eq : FX2.image (Finset.image (mapToTwo A₁)) =
        (splitSubsetsTwo C.UX S₁X (C.mkAX PX)).image (Finset.image g₂) := by
      rw [splitSubsetsTwo_def, ← himg_FX2, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun S hSF ↦ ?_
      have hSA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1)).2
      ext o; simp only [Function.comp_apply, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxS, rfl⟩
        refine ⟨mapToTwo (C.mkAX PX) ⟨x, hSA hxS⟩, ⟨x, hSA hxS, hxS, rfl⟩, ?_⟩
        by_cases hxA : x ∈ A₁
        · have hxM : (⟨x, hSA hxS⟩ : C.AX) ∈ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact Finset.mem_inter.mpr ⟨hxA, hSA hxS⟩
          rw [mapToTwo_eq_none_of_mem hxM, mapToTwo_eq_none_of_mem hxA]; rfl
        · have hxM : (⟨x, hSA hxS⟩ : C.AX) ∉ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact fun h ↦ hxA (Finset.mem_inter.mp h).1
          rw [mapToTwo_of_notMem_left hxM, mapToTwo_of_notMem_left hxA]; rfl
      · rintro ⟨_, ⟨x, hxE, hxS, rfl⟩, rfl⟩
        refine ⟨x, hxS, ?_⟩
        by_cases hxA : x ∈ A₁
        · have hxM : (⟨x, hxE⟩ : C.AX) ∈ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact Finset.mem_inter.mpr ⟨hxA, hxE⟩
          rw [mapToTwo_eq_none_of_mem hxM, mapToTwo_eq_none_of_mem hxA]; rfl
        · have hxM : (⟨x, hxE⟩ : C.AX) ∉ C.mkAX PX := by
            rw [BalancedCtx.mkAX_def, Finset.mem_subtype, ← h1X]
            exact fun h ↦ hxA (Finset.mem_inter.mp h).1
          rw [mapToTwo_of_notMem_left hxM, mapToTwo_of_notMem_left hxA]; rfl
    have hdisj2 : Disjoint (FX2.image (Finset.image (mapToTwo A₁)))
        (C.UY₀.image (Finset.image (mapToTwo A₁))) := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨SX, hSX, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨SY, hSY, hEq⟩
      have hSX_sub :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSX).1)).2
      have hSY_sub := (Finset.mem_filter.mp hSY).2
      have hsub : SX ∩ A₁ᶜ ⊆ {C.i₃, C.i₄} := fun x hx ↦ by
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxAc⟩
        have hxA : x ∉ A₁ := Finset.mem_compl.mp hxAc
        have hm : some ⟨x, hxAc⟩ ∈ SY.image (mapToTwo A₁) :=
          hEq ▸ Finset.mem_image.mpr ⟨x, hxS, mapToTwo_of_notMem_left hxA⟩
        rcases Finset.mem_image.mp hm with ⟨y, hyS, hyx⟩
        by_cases hyA : y ∈ A₁
        · rw [mapToTwo_eq_none_of_mem hyA] at hyx; exact absurd hyx (by simp)
        · rw [mapToTwo_of_notMem_left hyA] at hyx
          have hxy : x = y := (congrArg Subtype.val (Option.some.inj hyx)).symm
          have hxAX : x ∈ C.AX := hSX_sub hxS
          have hxAY : x ∈ C.AY := hxy ▸ hSY_sub hyS
          rcases Finset.mem_union.mp hxAX with hX' | hS₁ <;>
            rcases Finset.mem_union.mp hxAY with hY' | hS₂
          · exact absurd hY' (Finset.disjoint_left.mp C.hXY hX')
          · exact absurd hX' (Finset.disjoint_left.mp C.hS₀X (C.S_subsets.2.1 hS₂))
          · exact absurd hY' (Finset.disjoint_left.mp C.hS₀Y (C.S_subsets.1 hS₁))
          · simp only [DoubleCtx.S₁_def, DoubleCtx.S₂_def, Finset.mem_insert,
              Finset.mem_singleton] at hS₁ hS₂ ⊢
            rcases hS₁ with rfl | rfl | rfl | rfl
            · simp [hnd] at hS₂
            · simp [hnd] at hS₂
            · exact Or.inl rfl
            · exact Or.inr rfl
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      have h3 := (Finset.mem_filter.mp hSX).2; omega
    have hA₁c_c : A₁ᶜ.card = (C.X \ PX).card + C.Y.card + 3 := by
      have hd1 : Disjoint ({C.i₃, C.i₄, C.i₆} : Finset I) (C.X \ PX) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (C.notMem_of_S₀ (by
            simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | rfl <;> simp)).1 (Finset.mem_sdiff.mp h2).1
      have hd2 : Disjoint ({C.i₃, C.i₄, C.i₆} ∪ (C.X \ PX)) C.Y := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦
          (C.notMem_of_S₀ (by
            simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | rfl <;> simp)).2.1 h2, C.hXY.mono_left Finset.sdiff_subset⟩
      rw [hA₁c, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_insert_of_notMem (by simp [C.h34, C.h36]), Finset.card_pair C.h46]; omega
    change U₂.card = A₁ᶜ.card - 2
    rw [hU₂_eq, Finset.card_union_of_disjoint hdisj2, hFX2_eq,
      Finset.card_image_of_injective _ (Finset.image_injective hg₂_inj), hX2_c,
      Finset.card_image_of_injOn (fun S hS T hT hEq ↦
        finset_image_eq_of_injOn hinjY (Finset.mem_filter.mp hS).2
          (Finset.mem_filter.mp hT).2 hEq), C.hUY_card, hA₁c_c]; omega

private lemma BalancedCtx.rhs_triple_sum (C : BalancedCtx I) :
    crossRatioDegree C.AX C.UX * crossRatioDegree C.AY C.UY * crossRatioDegree C.AZ C.UZ =
      ∑ r ∈ C.rhsSupp, C.rhsTerm r := by
  obtain ⟨-, hAX_c, hAY_c, hAZ_c, -, -, -, -, -⟩ := C.cards
  let x₁ : C.AX := ⟨C.i₁, by simp⟩; let x₂ : C.AX := ⟨C.i₂, by simp⟩
  let x₃ : C.AX := ⟨C.i₃, by simp⟩; let x₄ : C.AX := ⟨C.i₄, by simp⟩
  have hSX_eq : ({x₁, x₂, x₃, x₄} : Finset C.AX) = C.S₁.subtype (· ∈ C.AX) := by
    ext ⟨x, hx⟩; simp [x₁, x₂, x₃, x₄, DoubleCtx.S₁_def]
  let y₁ : C.AY := ⟨C.i₅, by simp⟩; let y₂ : C.AY := ⟨C.i₆, by simp⟩
  let y₃ : C.AY := ⟨C.i₃, by simp⟩; let y₄ : C.AY := ⟨C.i₄, by simp⟩
  have hSY_eq : ({y₁, y₂, y₃, y₄} : Finset C.AY) = C.S₂.subtype (· ∈ C.AY) := by
    ext ⟨x, hx⟩
    simp only [y₁, y₂, y₃, y₄, DoubleCtx.S₂_def, Finset.mem_subtype, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  let z₁ : C.AZ := ⟨C.i₁, by simp⟩; let z₂ : C.AZ := ⟨C.i₂, by simp⟩
  let z₃ : C.AZ := ⟨C.i₅, by simp⟩; let z₄ : C.AZ := ⟨C.i₆, by simp⟩
  have hSZ_eq : ({z₁, z₂, z₃, z₄} : Finset C.AZ) = C.S₃.subtype (· ∈ C.AZ) := by
    ext ⟨x, hx⟩; simp [z₁, z₂, z₃, z₄, DoubleCtx.S₃_def]
  have hUX_c : C.UX.card + 3 = Fintype.card C.AX := by
    rw [Fintype.card_coe, Finset.card_image_of_injOn (subtype_injOn_of_subset
      fun _ hS ↦ (Finset.mem_filter.mp hS).2), C.hUX_card, hAX_c]
  have hUX_4 : ∀ s ∈ C.UX, s.card = 4 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    rw [card_subtype_eq (Finset.mem_filter.mp hSF).2, C.hU_four S (Finset.mem_filter.mp hSF).1]
  have hSX_mem : ({x₁, x₂, x₃, x₄} : Finset C.AX) ∈ C.UX := by
    rw [hSX_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨C.hS₁, Finset.subset_union_right⟩)
  have hdX : crossRatioDegree C.AX C.UX = ∑ AX' ∈ C.gpX,
      crossRatioDegree (Option AX') (splitSubsetsOne C.UX (C.S₁.subtype (· ∈ C.AX)) AX') *
      crossRatioDegree (Option (AX'ᶜ : Finset C.AX))
        (splitSubsetsTwo C.UX (C.S₁.subtype (· ∈ C.AX)) AX') := by
    rw [crossRatioDegree_goldner_recursion (I := C.AX) hUX_c hUX_4 (i₁ := x₁) (i₂ := x₂)
      (i₃ := x₃) (i₄ := x₄) (fun h ↦ C.h12 (congrArg Subtype.val h))
      (fun h ↦ C.h13 (congrArg Subtype.val h)) (fun h ↦ C.h14 (congrArg Subtype.val h))
      (fun h ↦ C.h23 (congrArg Subtype.val h)) (fun h ↦ C.h24 (congrArg Subtype.val h))
      (fun h ↦ C.h34 (congrArg Subtype.val h)) hSX_mem]
    simp_rw [hSX_eq]; rfl
  have hUY_c : C.UY.card + 3 = Fintype.card C.AY := by
    rw [Fintype.card_coe, Finset.card_image_of_injOn (subtype_injOn_of_subset
      fun _ hS ↦ (Finset.mem_filter.mp hS).2), C.hUY_card, hAY_c]
  have hUY_4 : ∀ s ∈ C.UY, s.card = 4 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    rw [card_subtype_eq (Finset.mem_filter.mp hSF).2, C.hU_four S (Finset.mem_filter.mp hSF).1]
  have hSY_mem : ({y₁, y₂, y₃, y₄} : Finset C.AY) ∈ C.UY := by
    rw [hSY_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨C.hS₂, Finset.subset_union_right⟩)
  have hdY : crossRatioDegree C.AY C.UY = ∑ AY' ∈ C.gpY,
      crossRatioDegree (Option AY') (splitSubsetsOne C.UY (C.S₂.subtype (· ∈ C.AY)) AY') *
      crossRatioDegree (Option (AY'ᶜ : Finset C.AY))
        (splitSubsetsTwo C.UY (C.S₂.subtype (· ∈ C.AY)) AY') := by
    rw [crossRatioDegree_goldner_recursion (I := C.AY) hUY_c hUY_4 (i₁ := y₁) (i₂ := y₂)
      (i₃ := y₃) (i₄ := y₄) (fun h ↦ C.h56 (congrArg Subtype.val h))
      (fun h ↦ C.h35.symm (congrArg Subtype.val h)) (fun h ↦ C.h45.symm (congrArg Subtype.val h))
      (fun h ↦ C.h36.symm (congrArg Subtype.val h)) (fun h ↦ C.h46.symm (congrArg Subtype.val h))
      (fun h ↦ C.h34 (congrArg Subtype.val h)) hSY_mem]
    simp_rw [hSY_eq]; rfl
  have hUZ_c : C.UZ.card + 3 = Fintype.card C.AZ := by
    rw [Fintype.card_coe, Finset.card_image_of_injOn (subtype_injOn_of_subset
      fun _ hS ↦ (Finset.mem_filter.mp hS).2), C.hUZ_card, hAZ_c]
  have hUZ_4 : ∀ s ∈ C.UZ, s.card = 4 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    rw [card_subtype_eq (Finset.mem_filter.mp hSF).2, C.hU_four S (Finset.mem_filter.mp hSF).1]
  have hSZ_mem : ({z₁, z₂, z₃, z₄} : Finset C.AZ) ∈ C.UZ := by
    rw [hSZ_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨C.hS₃, Finset.subset_union_right⟩)
  have hdZ : crossRatioDegree C.AZ C.UZ = ∑ AZ' ∈ C.gpZ,
      crossRatioDegree (Option AZ') (splitSubsetsOne C.UZ (C.S₃.subtype (· ∈ C.AZ)) AZ') *
      crossRatioDegree (Option (AZ'ᶜ : Finset C.AZ))
        (splitSubsetsTwo C.UZ (C.S₃.subtype (· ∈ C.AZ)) AZ') := by
    rw [crossRatioDegree_goldner_recursion (I := C.AZ) hUZ_c hUZ_4 (i₁ := z₁) (i₂ := z₂)
      (i₃ := z₃) (i₄ := z₄) (fun h ↦ C.h12 (congrArg Subtype.val h))
      (fun h ↦ C.h15 (congrArg Subtype.val h)) (fun h ↦ C.h16 (congrArg Subtype.val h))
      (fun h ↦ C.h25 (congrArg Subtype.val h)) (fun h ↦ C.h26 (congrArg Subtype.val h))
      (fun h ↦ C.h56 (congrArg Subtype.val h)) hSZ_mem]
    simp_rw [hSZ_eq]; rfl
  rw [hdX, hdY, hdZ, mul_assoc, Finset.sum_mul_sum (s := C.gpY) (t := C.gpZ),
    Finset.sum_mul_sum (s := C.gpX)]
  symm; rw [BalancedCtx.rhsSupp_def, Finset.sum_filter, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x; rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Finset C.AX,
      (∑ y : Finset C.AY, ∑ z : Finset C.AZ,
        if x ∈ C.gpX ∧ y ∈ C.gpY ∧ z ∈ C.gpZ ∧ C.rhsTerm (x, y, z) ≠ 0 then
          C.rhsTerm (x, y, z) else 0) =
      if x ∈ C.gpX then ∑ y ∈ C.gpY, ∑ z ∈ C.gpZ, C.rhsTerm (x, y, z) else 0 := by
    intro x; by_cases hx : x ∈ C.gpX
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      trans ∑ y : Finset C.AY, if y ∈ C.gpY then ∑ z ∈ C.gpZ, C.rhsTerm (x, y, z) else 0
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ C.gpY
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          trans ∑ z : Finset C.AZ, if z ∈ C.gpZ then C.rhsTerm (x, y, z) else 0
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hz : z ∈ C.gpZ <;> by_cases h0 : C.rhsTerm (x, y, z) = 0 <;>
              simp [hx, hy, hz, h0]
          · simp only [Finset.sum_ite_mem, Finset.univ_inter]
        · simp [hy]
      · simp only [Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hx]
  simp_rw [hinner]; simp only [Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [BalancedCtx.rhsTerm_def]; ring

private lemma BalancedCtx.typeOne_sum_eq (C : BalancedCtx I) :
    (∑ A₁ ∈ C.typeOne,
      crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
      crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁)) =
    crossRatioDegree C.AX C.UX * crossRatioDegree C.AY C.UY * crossRatioDegree C.AZ C.UZ := by
  rw [C.typeOne_double_sum, C.rhs_triple_sum]
  let toRhs : Finset I × Finset I × Finset I → Finset C.AX × Finset C.AY × Finset C.AZ :=
    fun t ↦ (C.mkAX (t.2.1 ∩ C.X), C.mkAY ((t.1ᶜ \ t.2.2) ∩ C.Y), C.mkAZ (t.2.1 ∩ C.Z))
  let toLhs : Finset C.AX × Finset C.AY × Finset C.AZ → Finset I × Finset I × Finset I :=
    fun r ↦
      let PX := r.1.image Subtype.val ∩ C.X
      let PY := r.2.1.image Subtype.val ∩ C.Y
      let PZ := r.2.2.image Subtype.val ∩ C.Z
      (C.mkA₁ PX, C.mkA₁₁ PX PZ, C.mkA₂₁ PX PY)
  have hrecon_lhs : ∀ {t}, t ∈ C.lhsSupp →
      t = (C.mkA₁ (t.2.1 ∩ C.X), C.mkA₁₁ (t.2.1 ∩ C.X) (t.2.1 ∩ C.Z),
        C.mkA₂₁ (t.2.1 ∩ C.X) ((t.1ᶜ \ t.2.2) ∩ C.Y)) := by
    intro t ht
    rcases t with ⟨A₁, A₁₁, A₂₁⟩
    obtain ⟨h11Y, h12X, h12Y, h21Z, h22X, h22Z⟩ := C.lhsSupp_empty_inters ht
    obtain ⟨-, hBal, hIn1, hIn2, -⟩ := Finset.mem_filter.mp ht
    dsimp only at hBal hIn1 hIn2 h11Y h12X h12Y h21Z h22X h22Z
    obtain ⟨hgp, hi₅, hi₆⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hBal).1
    obtain ⟨hi₁, hi₂, hi₃, hi₄, -⟩ := mem_goldnerPartitions_iff.mp hgp
    obtain ⟨-, h11sub, h1_11, h2_11, h5_11, -⟩ := Finset.mem_filter.mp hIn1
    obtain ⟨-, h21sub, h3_21, h4_21, h6_21, -⟩ := Finset.mem_filter.mp hIn2
    have hnd := nodup6_ne C.hnd
    have hA₁_eq : A₁ = C.mkA₁ (A₁₁ ∩ C.X) := by
      ext x; simp only [BalancedCtx.mkA₁_def, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      rcases C.mem_blocks x with h0 | hX | hY | hZ
      · obtain ⟨hX, _, hZ⟩ := C.notMem_of_S₀ h0
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
        rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hi₁, hi₂, hi₃, hi₄, hi₅, hi₆, hX, hZ, hnd, Ne.symm]
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
        have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp only [h0, hX, hZ, or_false, false_or, and_true]
        exact ⟨fun hxA ↦ by
          by_contra h; exact Finset.notMem_empty x
            (h12X ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, h⟩, hX⟩), fun h ↦ h11sub h⟩
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
        have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
        have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp only [h0, hX, hZ, or_false, and_false, iff_false]
        intro hxA; by_cases hx11 : x ∈ A₁₁
        · exact Finset.notMem_empty x (h11Y ▸ Finset.mem_inter.mpr ⟨hx11, hY⟩)
        · exact Finset.notMem_empty x
            (h12Y ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hx11⟩, hY⟩)
      · simp only [hZ, or_true, iff_true]
        by_contra hxA; have hxAc : x ∈ A₁ᶜ := Finset.mem_compl.mpr hxA
        by_cases hx21 : x ∈ A₂₁
        · exact Finset.notMem_empty x (h21Z ▸ Finset.mem_inter.mpr ⟨hx21, hZ⟩)
        · exact Finset.notMem_empty x
            (h22Z ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxAc, hx21⟩, hZ⟩)
    have hA₁₁_eq : A₁₁ = C.mkA₁₁ (A₁₁ ∩ C.X) (A₁₁ ∩ C.Z) := by
      ext x
      simp only [BalancedCtx.mkA₁₁_def, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      rcases C.mem_blocks x with h0 | hX | hY | hZ
      · obtain ⟨hX, _, hZ⟩ := C.notMem_of_S₀ h0
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
        have h3_11 : C.i₃ ∉ A₁₁ := fun h ↦ hi₃ (h11sub h)
        have h4_11 : C.i₄ ∉ A₁₁ := fun h ↦ hi₄ (h11sub h)
        have h6_11 : C.i₆ ∉ A₁₁ := fun h ↦ hi₆ (h11sub h)
        rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [h1_11, h2_11, h5_11, h3_11, h4_11, h6_11, hX, hZ, hnd, Ne.symm]
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
        have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp [h0, hX, hZ]
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
        have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
        have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp only [h0, hX, hZ, or_false, and_false, iff_false]
        exact fun hx11 ↦ Finset.notMem_empty x (h11Y ▸ Finset.mem_inter.mpr ⟨hx11, hY⟩)
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
        have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp [h0, hX, hZ]
    have hA₂₁_eq : A₂₁ = C.mkA₂₁ (A₁₁ ∩ C.X) ((A₁ᶜ \ A₂₁) ∩ C.Y) := by
      ext x; simp only [BalancedCtx.mkA₂₁_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rcases C.mem_blocks x with h0 | hX | hY | hZ
      · obtain ⟨hX, hY, _⟩ := C.notMem_of_S₀ h0
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
        have h1_21 : C.i₁ ∉ A₂₁ := fun h ↦ Finset.mem_compl.mp (h21sub h) hi₁
        have h2_21 : C.i₂ ∉ A₂₁ := fun h ↦ Finset.mem_compl.mp (h21sub h) hi₂
        have h5_21 : C.i₅ ∉ A₂₁ := fun h ↦ Finset.mem_compl.mp (h21sub h) hi₅
        rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [h3_21, h4_21, h6_21, h1_21, h2_21, h5_21, hX, hY, hnd, Ne.symm]
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
        have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp only [h0, hX, hY, or_false, false_or, true_and, and_true, false_and]
        refine ⟨fun hx21 hx11 ↦ Finset.mem_compl.mp (h21sub hx21) (h11sub hx11), fun hnx11 ↦ ?_⟩
        have hxAc : x ∈ A₁ᶜ := Finset.mem_compl.mpr fun hxA ↦ Finset.notMem_empty x
          (h12X ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hnx11⟩, hX⟩)
        by_contra hnx21; exact Finset.notMem_empty x
          (h22X ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxAc, hnx21⟩, hX⟩)
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
        have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp only [h0, hX, hY, or_false, false_or, false_and, true_and]
        have hxAc : x ∈ A₁ᶜ := by rw [hA₁_eq]; simp [h0, hX, Finset.disjoint_left.mp C.hYZ hY]
        have hxA : x ∉ A₁ := Finset.mem_compl.mp hxAc
        simp [hxA]
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
        have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
        have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp only [h0, hX, hY, or_false, false_and, iff_false]
        exact fun hx21 ↦ Finset.notMem_empty x (h21Z ▸ Finset.mem_inter.mpr ⟨hx21, hZ⟩)
    exact Prod.ext hA₁_eq (Prod.ext hA₁₁_eq hA₂₁_eq)
  have hrecon_rhs : ∀ {r}, r ∈ C.rhsSupp →
      r = (C.mkAX (r.1.image Subtype.val ∩ C.X), C.mkAY (r.2.1.image Subtype.val ∩ C.Y),
        C.mkAZ (r.2.2.image Subtype.val ∩ C.Z)) := by
    intro r hr; rcases r with ⟨AX', AY', AZ'⟩
    obtain ⟨-, hX, hY, hZ, -⟩ := Finset.mem_filter.mp hr
    obtain ⟨h1X, h2X, h3X, h4X, -⟩ := mem_goldnerPartitions_iff.mp hX
    obtain ⟨h5Y, h6Y, h3Y, h4Y, -⟩ := mem_goldnerPartitions_iff.mp hY
    obtain ⟨h1Z, h2Z, h5Z, h6Z, -⟩ := mem_goldnerPartitions_iff.mp hZ
    have hnd := nodup6_ne C.hnd
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨x, hx⟩; simp only [BalancedCtx.mkAX_def, Finset.mem_subtype, Finset.mem_union,
        Finset.mem_inter, Finset.mem_image, Subtype.exists, Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_union.mp hx with hX' | hS
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX'
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp [h0, hX']
      · have hX' : x ∉ C.X := Finset.disjoint_left.mp C.hS₀X (C.S_subsets.1 hS)
        simp only [DoubleCtx.S₁_def, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> simp [h1X, h2X, h3X, h4X, hX', hnd, Ne.symm]
    · ext ⟨x, hx⟩; simp only [BalancedCtx.mkAY_def, Finset.mem_subtype, Finset.mem_union,
        Finset.mem_inter, Finset.mem_image, Subtype.exists, Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_union.mp hx with hY' | hS
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY'
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp [h0, hY']
      · have hY' : x ∉ C.Y := Finset.disjoint_left.mp C.hS₀Y (C.S_subsets.2.1 hS)
        simp only [DoubleCtx.S₂_def, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> simp [h5Y, h6Y, h3Y, h4Y, hY', hnd, Ne.symm]
    · ext ⟨x, hx⟩; simp only [BalancedCtx.mkAZ_def, Finset.mem_subtype, Finset.mem_union,
        Finset.mem_inter, Finset.mem_image, Subtype.exists, Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_union.mp hx with hZ' | hS
      · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ'
        simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
        simp [h0, hZ']
      · have hZ' : x ∉ C.Z := Finset.disjoint_left.mp C.hS₀Z (C.S_subsets.2.2 hS)
        simp only [DoubleCtx.S₃_def, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> simp [h1Z, h2Z, h5Z, h6Z, hZ', hnd, Ne.symm]
  refine Finset.sum_nbij' toRhs toLhs ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hrec := hrecon_lhs ht
    obtain ⟨-, hBal, hIn1, hIn2, hne⟩ := Finset.mem_filter.mp ht
    have hT1 := (Finset.mem_filter.mp hBal).1
    rw [hrec] at hT1 hIn1 hIn2 hne
    obtain ⟨hX, hY, hZ⟩ := (C.mk_goldner_iff Finset.inter_subset_right Finset.inter_subset_right
      Finset.inter_subset_right).mp ⟨hT1, hIn1, hIn2⟩
    have hteq := (C.mk_term_and_bal Finset.inter_subset_right Finset.inter_subset_right
      Finset.inter_subset_right hX hY hZ).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, hY, hZ, hteq ▸ hne⟩
  · intro r hr
    have hrec := hrecon_rhs hr
    obtain ⟨-, hX, hY, hZ, hne⟩ := Finset.mem_filter.mp hr
    rw [hrec] at hX hY hZ hne
    obtain ⟨-, hIn1, hIn2⟩ := (C.mk_goldner_iff Finset.inter_subset_right
      Finset.inter_subset_right Finset.inter_subset_right).mpr ⟨hX, hY, hZ⟩
    obtain ⟨hteq, hbal⟩ := C.mk_term_and_bal Finset.inter_subset_right
      Finset.inter_subset_right Finset.inter_subset_right hX hY hZ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbal hne, hIn1, hIn2, hteq.symm ▸ hne⟩
  · intro t ht
    have hrec := hrecon_lhs ht
    dsimp only [toLhs, toRhs]
    have hPX : (C.mkAX (t.2.1 ∩ C.X)).image Subtype.val ∩ C.X = t.2.1 ∩ C.X := by
      ext x
      simp only [BalancedCtx.mkAX_def, Finset.mem_inter, Finset.mem_image, Finset.mem_subtype,
        Subtype.exists, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨x, Or.inl h2, Or.inr ⟨h1, h2⟩, rfl⟩, h2⟩⟩
      rintro ⟨⟨_, _, (rfl | rfl) | ⟨h1, h2⟩, rfl⟩, hX⟩
      exacts [absurd hX (C.notMem_of_S₀ (by simp)).1,
        absurd hX (C.notMem_of_S₀ (by simp)).1, ⟨h1, h2⟩]
    have hPY : (C.mkAY ((t.1ᶜ \ t.2.2) ∩ C.Y)).image Subtype.val ∩ C.Y = (t.1ᶜ \ t.2.2) ∩ C.Y := by
      ext x
      simp only [BalancedCtx.mkAY_def, Finset.mem_inter, Finset.mem_image, Finset.mem_subtype,
        Subtype.exists, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨x, Or.inl h2, Or.inr ⟨h1, h2⟩, rfl⟩, h2⟩⟩
      rintro ⟨⟨_, _, (rfl | rfl) | ⟨h1, h2⟩, rfl⟩, hY⟩
      exacts [absurd hY (C.notMem_of_S₀ (by simp)).2.1,
        absurd hY (C.notMem_of_S₀ (by simp)).2.1, ⟨h1, h2⟩]
    have hPZ : (C.mkAZ (t.2.1 ∩ C.Z)).image Subtype.val ∩ C.Z = t.2.1 ∩ C.Z := by
      ext x
      simp only [BalancedCtx.mkAZ_def, Finset.mem_inter, Finset.mem_image, Finset.mem_subtype,
        Subtype.exists, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨x, Or.inl h2, Or.inr ⟨h1, h2⟩, rfl⟩, h2⟩⟩
      rintro ⟨⟨_, _, (rfl | rfl) | ⟨h1, h2⟩, rfl⟩, hZ⟩
      exacts [absurd hZ (C.notMem_of_S₀ (by simp)).2.2,
        absurd hZ (C.notMem_of_S₀ (by simp)).2.2, ⟨h1, h2⟩]
    rw [hPX, hPY, hPZ]; exact hrec.symm
  · intro r hr
    have hrec := hrecon_rhs hr
    set PX := r.1.image Subtype.val ∩ C.X
    set PY := r.2.1.image Subtype.val ∩ C.Y
    set PZ := r.2.2.image Subtype.val ∩ C.Z
    obtain ⟨-, -, -, -, h22diff, -, -, -⟩ := C.mk_sets Finset.inter_subset_right
      Finset.inter_subset_right Finset.inter_subset_right (PX := PX) (PY := PY) (PZ := PZ)
    dsimp only [toRhs, toLhs]
    have hPX : C.mkA₁₁ PX PZ ∩ C.X = PX := by
      ext x; simp only [BalancedCtx.mkA₁₁_def, Finset.mem_inter, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ ⟨Or.inl (Or.inr h), (Finset.mem_inter.mp h).2⟩⟩
      rintro ⟨((rfl | rfl) | hx) | hx, hX⟩
      · exact absurd hX (C.notMem_of_S₀ (by simp)).1
      · exact absurd hX (C.notMem_of_S₀ (by simp)).1
      · exact hx
      · exact absurd (Finset.mem_inter.mp hx).2 (Finset.disjoint_left.mp C.hXZ hX)
    have hPY : ((C.mkA₁ PX)ᶜ \ C.mkA₂₁ PX PY) ∩ C.Y = PY := by
      rw [h22diff]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | h, hY⟩; exacts [absurd hY (C.notMem_of_S₀ (by simp)).2.1, h],
        fun h ↦ ⟨Or.inr h, (Finset.mem_inter.mp h).2⟩⟩
    have hPZ : C.mkA₁₁ PX PZ ∩ C.Z = PZ := by
      ext x; simp only [BalancedCtx.mkA₁₁_def, Finset.mem_inter, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ ⟨Or.inr h, (Finset.mem_inter.mp h).2⟩⟩
      rintro ⟨((rfl | rfl) | hx) | hx, hZ⟩
      · exact absurd hZ (C.notMem_of_S₀ (by simp)).2.2
      · exact absurd hZ (C.notMem_of_S₀ (by simp)).2.2
      · exact absurd (Finset.mem_inter.mp hx).2 (Finset.disjoint_right.mp C.hXZ hZ)
      · exact hx
    rw [hPX, hPY, hPZ]; exact hrec.symm
  · intro t ht
    have hrec := hrecon_lhs ht
    obtain ⟨-, hBal, hIn1, hIn2, -⟩ := Finset.mem_filter.mp ht
    have hT1 := (Finset.mem_filter.mp hBal).1
    rw [hrec] at hT1 hIn1 hIn2
    obtain ⟨hX, hY, hZ⟩ := (C.mk_goldner_iff Finset.inter_subset_right Finset.inter_subset_right
      Finset.inter_subset_right).mp ⟨hT1, hIn1, hIn2⟩
    conv_lhs => rw [hrec]
    exact (C.mk_term_and_bal Finset.inter_subset_right Finset.inter_subset_right
      Finset.inter_subset_right hX hY hZ).1

end BijectionAndMain

/-- Double-multiplicativity of cross-ratio degrees across a three-way decomposition sharing a
`6`-element core `{i₁, i₂, i₃, i₄, i₅, i₆}`. Whenever `I` decomposes as the disjoint union
`{i₁, i₂, i₃, i₄, i₅, i₆} ⊔ X ⊔ Y ⊔ Z`, `U` has `|I| - 3` four-element subsets containing
`{i₁, i₂, i₃, i₄}`, `{i₃, i₄, i₅, i₆}`, and `{i₁, i₂, i₅, i₆}`, and every `S ∈ U` is contained
in `X ∪ {i₁, i₂, i₃, i₄}`, `Y ∪ {i₃, i₄, i₅, i₆}`, or `Z ∪ {i₁, i₂, i₅, i₆}`, the cross-ratio
degree factors as `2 * d_{X ∪ S₁, U_X} * d_{Y ∪ S₂, U_Y} * d_{Z ∪ S₃, U_Z}`. -/
theorem crossRatioDegree_double_multiplicative {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ i₅ i₆ : I} (hnd : [i₁, i₂, i₃, i₄, i₅, i₆].Nodup)
    {X Y Z : Finset I}
    (hS₀X : Disjoint ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) X)
    (hS₀Y : Disjoint ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) Y)
    (hS₀Z : Disjoint ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hunion : ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) ∪ X ∪ Y ∪ Z = Finset.univ)
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4)
    (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (hS₂ : ({i₃, i₄, i₅, i₆} : Finset I) ∈ U)
    (hS₃ : ({i₁, i₂, i₅, i₆} : Finset I) ∈ U)
    (hU : ∀ S ∈ U, S ⊆ X ∪ {i₁, i₂, i₃, i₄} ∨ S ⊆ Y ∪ {i₃, i₄, i₅, i₆} ∨
      S ⊆ Z ∪ {i₁, i₂, i₅, i₆}) :
    let AX : Finset I := X ∪ {i₁, i₂, i₃, i₄}
    let AY : Finset I := Y ∪ {i₃, i₄, i₅, i₆}
    let AZ : Finset I := Z ∪ {i₁, i₂, i₅, i₆}
    let UX := (U.filter (· ⊆ AX)).image (Finset.subtype (· ∈ AX))
    let UY := (U.filter (· ⊆ AY)).image (Finset.subtype (· ∈ AY))
    let UZ := (U.filter (· ⊆ AZ)).image (Finset.subtype (· ∈ AZ))
    crossRatioDegree I U =
      2 * crossRatioDegree AX UX * crossRatioDegree AY UY * crossRatioDegree AZ UZ := by
  let D : DoubleCtx I :=
    { i₁, i₂, i₃, i₄, i₅, i₆, hnd, X, Y, Z, hS₀X, hS₀Y, hS₀Z, hXY, hXZ, hYZ, hunion, U,
      hU_card, hU_four, hS₁, hS₂, hS₃, hU }
  by_cases hbal : D.UX₀.card = X.card + 1 ∧ D.UY₀.card = Y.card + 1 ∧ D.UZ₀.card = Z.card + 1
  · let C : BalancedCtx I :=
      { toDoubleCtx := D, hUX_card := hbal.1, hUY_card := hbal.2.1, hUZ_card := hbal.2.2 }
    change crossRatioDegree I C.U =
      2 * crossRatioDegree C.AX C.UX * crossRatioDegree C.AY C.UY * crossRatioDegree C.AZ C.UZ
    have hswap := C.swap56.typeOne_sum_eq
    change (∑ A₁ ∈ C.swap56.typeOne,
      crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
      crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁)) = _ at hswap
    rw [C.typeOne_typeTwo_sum, C.typeOne_sum_eq, hswap]
    have hAY : crossRatioDegree C.swap56.AY C.swap56.UY = crossRatioDegree C.AY C.UY :=
      crossRatioDegree_subtype_congr C.swap56_AY
    have hAZ : crossRatioDegree C.swap56.AZ C.swap56.UZ = crossRatioDegree C.AZ C.UZ :=
      crossRatioDegree_subtype_congr C.swap56_AZ
    rw [hAY, hAZ]; change _ + crossRatioDegree C.AX C.UX * _ * _ = _; ring
  · exact D.unbalanced hbal

end Papers.arxiv_2310_07377

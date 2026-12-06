module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some remarks on selectively
   star-ccc spaces", arXiv:2312.01626 (v1), https://arxiv.org/abs/2312.01626. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01626.Defs

import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# General Implications for Selectively Star-CCC Spaces

Formalization of the Zorn maximal cellular family refinement lemma, the Zorn bridges from
selectively star-ccc and ccc properties to star-Lindelöf and weakly Lindelöf properties, and the
first half of Section 3 (Theorem 10, Proposition 11, Theorem 12, Corollary 13, and Corollary 14) of
Yuan Sun, "Some remarks on selectively star-ccc spaces" (`arXiv:2312.01626v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_01626.exists_isMaximalCellularFamily_refining`,
  `Papers.arxiv_2312_01626.exists_isMaximalCellularFamily`: existence of maximal cellular
  families refining any open cover (and in arbitrary spaces) via Zorn's lemma.
- `Papers.arxiv_2312_01626.not_isSelectivelyNStarCccSpace_empty`,
  `Papers.arxiv_2312_01626.not_isSelectivelyCccSpace_empty`,
  `Papers.arxiv_2312_01626.not_isSelectivelyOmegaStarCccSpace_empty`: non-satisfaction of
  selective ccc / star-ccc properties on `Empty`, explaining `[Nonempty X]` in Theorem 12 and
  Corollaries 13–14.
- `Papers.arxiv_2312_01626.isNStarLindelofSpace_of_isSelectivelyNStarCccSpace`,
  `Papers.arxiv_2312_01626.isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace`,
  `Papers.arxiv_2312_01626.isWeaklyLindelofSpace_of_hasSuslinProperty`: Zorn bridges.
- `Papers.arxiv_2312_01626.isWeaklyStarLindelofSpace_of_isDcccSpace`: every DCCC space is weakly
  star-Lindelöf (Theorem 10), plus `isWeaklyStronglyTwoStarLindelofSpace_of_isDcccSpace`.
- `Papers.arxiv_2312_01626.IsWeaklyLindelofSpace.isStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyStronglyNStarLindelofSpace.isStronglyNStarLindelofSpace_succ`,
  `Papers.arxiv_2312_01626.IsWeaklyNStarLindelofSpace.isNStarLindelofSpace_succ`,
  `Papers.arxiv_2312_01626.IsWeaklyStronglyStarLindelofSpace.isStronglyTwoStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyStarLindelofSpace.isTwoStarLindelofSpace`: Proposition 11.
- `Papers.arxiv_2312_01626.IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ`,
  `Papers.arxiv_2312_01626.isSelectivelyStarCccSpace_of_lindelofSpace`: Theorem 12.
- `Papers.arxiv_2312_01626.isSelectivelyNStarCccSpace_two_of_hasSuslinProperty`,
  `Papers.arxiv_2312_01626.isSelectivelyNStarCccSpace_three_of_isDcccSpace`: Corollaries 13 and 14.

## Source correspondence

- `main.tex` lines 148–202 (`Section 3. general implications`:
  Theorem 10, Proposition 11, Theorem 12, Corollary 13, and Corollary 14, `arXiv:2312.01626v1`).

## Formalization Notes

- In Theorem 10 (referred to as Theorem 1 in Section 4; `main.tex` lines 152–167), the printed
  proof writes $\mathrm{St}(\bigcup \{U_\alpha : \alpha < \beta\}, \mathcal{U})$ before $U_\beta$
  is introduced; selecting $x_\beta \notin \overline{\mathrm{St}(\bigcup_{\alpha < \beta}
  U_\alpha, \mathcal{U})}$ and $U_\beta \in \mathcal{U}$ with $x_\beta \in U_\beta$ at each
  stage $\beta < \omega_1$ makes the argument completely rigorous.
- Theorem 12 and Corollaries 13–14 (`main.tex` lines 175–201) require `[Nonempty X]`, since
  `Empty` is Lindelöf, CCC, and DCCC while `IsSelectivelyNStarCccSpace k Empty` fails for all $k$.
- Note also that DCCC implies weakly star-Lindelöf (and weakly strongly $2$-star-Lindelöf),
  not weakly strongly $1$-star-Lindelöf, as witnessed by Example 19 in Section 4.
-/

public section

namespace Papers.arxiv_2312_01626

open Set Topology Cardinal

section MaximalCellularZorn

/-- Every open cover $\mathcal{U}$ of a topological space $X$ admits a maximal cellular family
$\mathcal{A}$ in $X$ refining $\mathcal{U}$. -/
theorem exists_isMaximalCellularFamily_refining {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : Set.IsOpenCover 𝒰) :
    ∃ 𝒜 : Set (Set X), IsMaximalCellularFamily 𝒜 ∧ ∀ A ∈ 𝒜, ∃ U ∈ 𝒰, A ⊆ U := by
  let S : Set (Set (Set X)) :=
    {𝒞 | TopologicalSpace.IsCellularFamily 𝒞 ∧ ∀ A ∈ 𝒞, ∃ U ∈ 𝒰, A ⊆ U}
  obtain ⟨𝒜, h𝒜max⟩ := zorn_subset S fun c hcS hchain ↦ by
    refine ⟨⋃₀ c, ⟨⟨fun A hA ↦ ?_, fun A hA B hB hne ↦ ?_⟩, fun A hA ↦ ?_⟩,
      fun 𝒞 h𝒞 ↦ subset_sUnion_of_mem h𝒞⟩
    · obtain ⟨𝒞, h𝒞c, hA𝒞⟩ := mem_sUnion.mp hA
      exact (hcS h𝒞c).1.1 A hA𝒞
    · obtain ⟨𝒞₁, h𝒞₁c, hA𝒞₁⟩ := mem_sUnion.mp hA
      obtain ⟨𝒞₂, h𝒞₂c, hB𝒞₂⟩ := mem_sUnion.mp hB
      rcases hchain.total h𝒞₁c h𝒞₂c with h12 | h21
      · exact (hcS h𝒞₂c).1.pairwiseDisjoint (h12 hA𝒞₁) hB𝒞₂ hne
      · exact (hcS h𝒞₁c).1.pairwiseDisjoint hA𝒞₁ (h21 hB𝒞₂) hne
    · obtain ⟨𝒞, h𝒞c, hA𝒞⟩ := mem_sUnion.mp hA
      exact (hcS h𝒞c).2 A hA𝒞
  refine ⟨𝒜, ?_, h𝒜max.1.2⟩
  refine isMaximalCellularFamily_iff.mpr ⟨h𝒜max.1.1, fun U hUo hUne ↦ ?_⟩
  by_contra! hdisj
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨W, hW𝒰, hxW⟩ := h𝒰.exists_mem x
  let V : Set X := U ∩ W
  have hV_in_S : insert V 𝒜 ∈ S := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro B (rfl | hB)
      · exact ⟨hUo.inter (h𝒰.isOpen hW𝒰), ⟨x, hxU, hxW⟩⟩
      · exact h𝒜max.1.1.1 B hB
    · rw [pairwise_insert_of_symm]
      refine ⟨h𝒜max.1.1.pairwiseDisjoint, fun B hB _ ↦ ?_⟩
      refine disjoint_left.mpr fun z hzV hzB ↦ ?_
      have hzmem : z ∈ (∅ : Set X) := hdisj B hB ▸ ⟨hzV.1, hzB⟩
      exact hzmem.elim
    · rintro B (rfl | hB)
      · exact ⟨W, hW𝒰, inter_subset_right⟩
      · exact h𝒜max.1.2 B hB
  have hle : insert V 𝒜 ≤ 𝒜 := h𝒜max.le_of_ge hV_in_S (subset_insert V 𝒜)
  have hV𝒜 : V ∈ 𝒜 := hle (mem_insert V 𝒜)
  have hxmem : x ∈ (∅ : Set X) := hdisj V hV𝒜 ▸ ⟨hxU, ⟨hxU, hxW⟩⟩
  exact hxmem.elim

/-- Every topological space $X$ admits a maximal cellular family. -/
theorem exists_isMaximalCellularFamily (X : Type*) [TopologicalSpace X] :
    ∃ 𝒜 : Set (Set X), IsMaximalCellularFamily 𝒜 := by
  have hcov : Set.IsOpenCover ({Set.univ} : Set (Set X)) := ⟨by simp, sUnion_singleton Set.univ⟩
  obtain ⟨𝒜, h𝒜, -⟩ := exists_isMaximalCellularFamily_refining hcov
  exact ⟨𝒜, h𝒜⟩

/-- The empty space is not selectively $k$-star-ccc for any $k \in \mathbb{N}$. -/
theorem not_isSelectivelyNStarCccSpace_empty (k : ℕ) : ¬ IsSelectivelyNStarCccSpace k Empty := by
  intro h
  have hcov : Set.IsOpenCover (∅ : Set (Set Empty)) := ⟨by simp, by ext x; exact x.elim⟩
  have hcell : IsMaximalCellularFamily (∅ : Set (Set Empty)) :=
    isMaximalCellularFamily_iff.mpr
      ⟨TopologicalSpace.isCellularFamily_empty, fun _ _ ⟨x, _⟩ ↦ x.elim⟩
  obtain ⟨A, hA, -⟩ := (isSelectivelyNStarCccSpace_iff.mp h) ∅ hcov (fun _ ↦ ∅) (fun _ ↦ hcell)
  exact hA 0

/-- The empty space is not selectively ccc. -/
theorem not_isSelectivelyCccSpace_empty : ¬ IsSelectivelyCccSpace Empty := by
  intro h
  have hcell : IsMaximalCellularFamily (∅ : Set (Set Empty)) :=
    isMaximalCellularFamily_iff.mpr
      ⟨TopologicalSpace.isCellularFamily_empty, fun _ _ ⟨x, _⟩ ↦ x.elim⟩
  obtain ⟨A, hA, -⟩ := (isSelectivelyCccSpace_iff.mp h) (fun _ ↦ ∅) (fun _ ↦ hcell)
  exact hA 0

/-- The empty space is not selectively $\omega$-star-ccc. -/
theorem not_isSelectivelyOmegaStarCccSpace_empty : ¬ IsSelectivelyOmegaStarCccSpace Empty := by
  intro h
  have hcov : Set.IsOpenCover (∅ : Set (Set Empty)) := ⟨by simp, by ext x; exact x.elim⟩
  have hcell : IsMaximalCellularFamily (∅ : Set (Set Empty)) :=
    isMaximalCellularFamily_iff.mpr
      ⟨TopologicalSpace.isCellularFamily_empty, fun _ _ ⟨x, _⟩ ↦ x.elim⟩
  obtain ⟨A, _, _, hA, -⟩ :=
    (isSelectivelyOmegaStarCccSpace_iff.mp h) ∅ hcov (fun _ ↦ ∅) (fun _ ↦ hcell)
  exact hA 0

/-- Every selectively $k$-star-ccc space is $k$-star-Lindelöf. -/
theorem isNStarLindelofSpace_of_isSelectivelyNStarCccSpace {k : ℕ} {X : Type*}
    [TopologicalSpace X] (h : IsSelectivelyNStarCccSpace k X) : IsNStarLindelofSpace k X := by
  classical
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒜, h𝒜, href⟩ := exists_isMaximalCellularFamily_refining h𝒰
  obtain ⟨A, hA, hcov⟩ := (isSelectivelyNStarCccSpace_iff.mp h) 𝒰 h𝒰 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  choose U hU𝒰 hAU using fun n ↦ href (A n) (hA n)
  refine ⟨range U, by rintro _ ⟨n, rfl⟩; exact hU𝒰 n, countable_range U,
    eq_univ_of_univ_subset (hcov.symm.subset.trans (iteratedCoverStar_mono_left fun x hx ↦ ?_))⟩
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  exact mem_sUnion.mpr ⟨U n, mem_range_self n, hAU n hxn⟩

/-- Every selectively $\omega$-star-ccc space is $\omega$-star-Lindelöf. -/
theorem isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace {X : Type*}
    [TopologicalSpace X] (h : IsSelectivelyOmegaStarCccSpace X) : IsOmegaStarLindelofSpace X := by
  classical
  refine isOmegaStarLindelofSpace_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨𝒜, h𝒜, href⟩ := exists_isMaximalCellularFamily_refining h𝒰
  obtain ⟨A, k, hk, hA, hcov⟩ :=
    (isSelectivelyOmegaStarCccSpace_iff.mp h) 𝒰 h𝒰 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  choose U hU𝒰 hAU using fun n ↦ href (A n) (hA n)
  refine ⟨k, hk, range U, by rintro _ ⟨n, rfl⟩; exact hU𝒰 n, countable_range U,
    eq_univ_of_univ_subset (hcov.symm.subset.trans (iteratedCoverStar_mono_left fun x hx ↦ ?_))⟩
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  exact mem_sUnion.mpr ⟨U n, mem_range_self n, hAU n hxn⟩

/-- Every space with the countable chain condition (`TopologicalSpace.HasSuslinProperty`) is
weakly Lindelöf. -/
theorem isWeaklyLindelofSpace_of_hasSuslinProperty {X : Type*} [TopologicalSpace X]
    (h : TopologicalSpace.HasSuslinProperty X) : IsWeaklyLindelofSpace X := by
  classical
  refine isWeaklyLindelofSpace_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨𝒜, h𝒜, href⟩ := exists_isMaximalCellularFamily_refining h𝒰
  have h𝒜cnt : 𝒜.Countable := Cardinal.mk_le_aleph0_iff.mp
    ((TopologicalSpace.card_le_cellularity_of_isCellularFamily
        (isMaximalCellularFamily_iff.mp h𝒜).1).trans
      (TopologicalSpace.hasSuslinProperty_iff.mp h))
  have : Countable 𝒜 := h𝒜cnt.to_subtype
  choose U hU𝒰 hAU using fun A : 𝒜 ↦ href A.1 A.2
  refine ⟨range U, by rintro _ ⟨A, rfl⟩; exact hU𝒰 A, countable_range U,
    eq_univ_of_univ_subset (h𝒜.dense_sUnion.closure_eq.symm.subset.trans (closure_mono ?_))⟩
  intro x hx
  obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp hx
  exact mem_sUnion.mpr ⟨U ⟨A, hA𝒜⟩, mem_range_self _, hAU ⟨A, hA𝒜⟩ hxA⟩

end MaximalCellularZorn

section GeneralImplications

private lemma countable_Iio_lt_aleph1_ord {β : Ordinal.{0}}
    (hβ : β < (Cardinal.aleph 1 : Cardinal.{0}).ord) : (Set.Iio β).Countable := by
  refine Cardinal.mk_le_aleph0_iff.mp ?_
  have hlt : β.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hβ
  have hle : β.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp hlt
  rw [Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{1, 0}]
  exact Cardinal.lift_le.mpr hle

/-- **Theorem 10** (`arXiv:2312.01626v1`, Section 3): every DCCC space is weakly star-Lindelöf. -/
theorem isWeaklyStarLindelofSpace_of_isDcccSpace {X : Type*} [TopologicalSpace X]
    (h : IsDcccSpace X) : IsWeaklyStarLindelofSpace X := by
  classical
  by_contra hnot
  have hnot' : ¬ IsWeaklyNStarLindelofSpace 1 X := hnot
  rw [isWeaklyNStarLindelofSpace_iff] at hnot'
  simp only [iteratedCoverStar_one, not_forall, not_exists, not_and] at hnot'
  obtain ⟨𝒰, h𝒰, hno⟩ := hnot'
  let ω₁ : Ordinal.{0} := (Cardinal.aleph 1 : Cardinal.{0}).ord
  let step : ∀ β : Ordinal.{0}, (∀ α < β, Set X) → Set X := fun β f ↦
    if hs : ∃ (hβ : β < ω₁), ∃ W ∈ 𝒰, ∃ x ∈ W,
        x ∉ closure (coverStar (⋃ p : Set.Iio β, f p.1 p.2) 𝒰) then
      hs.choose_spec.choose
    else
      Set.univ
  let U : Ordinal.{0} → Set X := WellFounded.fix Ordinal.lt_wf step
  have hrec : ∀ β : Ordinal.{0}, β < ω₁ →
      U β ∈ 𝒰 ∧ ∃ x ∈ U β, x ∉ closure (coverStar (⋃ p : Set.Iio β, U p.1) 𝒰) := by
    intro β
    refine WellFounded.induction
      (C := fun γ ↦ γ < ω₁ →
        U γ ∈ 𝒰 ∧ ∃ x ∈ U γ, x ∉ closure (coverStar (⋃ p : Set.Iio γ, U p.1) 𝒰))
      Ordinal.lt_wf β fun γ ih hγ ↦ ?_
    let 𝒱 : Set (Set X) := range (fun p : Set.Iio γ ↦ U p.1)
    have h𝒱sub : 𝒱 ⊆ 𝒰 := by
      rintro _ ⟨p, rfl⟩
      exact (ih p.1 p.2 (p.2.trans hγ)).1
    have : Countable (Set.Iio γ) := (countable_Iio_lt_aleph1_ord hγ).to_subtype
    have h𝒱cnt : 𝒱.Countable := countable_range _
    have hneq : closure (coverStar (⋃ p : Set.Iio γ, U p.1) 𝒰) ≠ Set.univ := by
      simpa only [𝒱, sUnion_range] using hno 𝒱 h𝒱sub h𝒱cnt
    have hex : ∃ x : X, x ∉ closure (coverStar (⋃ p : Set.Iio γ, U p.1) 𝒰) := by
      by_contra! hall
      exact hneq (eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hx⟩ := hex
    obtain ⟨W, hW𝒰, hxW⟩ := h𝒰.exists_mem x
    have hcond : ∃ (hγ' : γ < ω₁), ∃ W ∈ 𝒰, ∃ x ∈ W,
        x ∉ closure (coverStar (⋃ p : Set.Iio γ, U p.1) 𝒰) :=
      ⟨hγ, W, hW𝒰, x, hxW, hx⟩
    have hUeq : U γ = hcond.choose_spec.choose := by
      dsimp only [U]
      rw [WellFounded.fix_eq]
      dsimp only [step]
      split_ifs with h'
      · rfl
      · exact False.elim (h' hcond)
    rw [hUeq]
    exact ⟨hcond.choose_spec.choose_spec.1, hcond.choose_spec.choose_spec.2⟩
  let S : Ordinal.{0} → Set X := fun β ↦ ⋃ p : Set.Iio β, U p.1
  let V : Ordinal.{0} → Set X := fun β ↦ U β \ closure (coverStar (S β) 𝒰)
  let ℬ : Set (Set X) := V '' Set.Iio ω₁
  have hℬopen : ∀ B ∈ ℬ, IsOpen B := by
    rintro _ ⟨β, hβ, rfl⟩
    exact (h𝒰.isOpen (hrec β hβ).1).sdiff isClosed_closure
  have hVne : ∀ {β : Ordinal.{0}}, β < ω₁ → (V β).Nonempty := by
    intro β hβ
    obtain ⟨x, hxU, hxcl⟩ := (hrec β hβ).2
    exact ⟨x, hxU, hxcl⟩
  have hstep_disj : ∀ {W : Set X}, W ∈ 𝒰 → ∀ {α β : Ordinal.{0}}, α < β →
      (W ∩ V α).Nonempty → W ∩ V β = ∅ := by
    intro W hW𝒰 α β hαβ ⟨z, hzW, hzVα⟩
    have hzSβ : z ∈ S β := mem_iUnion.mpr ⟨⟨α, hαβ⟩, hzVα.1⟩
    have hWsub : W ⊆ closure (coverStar (S β) 𝒰) := fun w hwW ↦
      subset_closure (mem_coverStar_iff.mpr ⟨W, hW𝒰, hwW, z, hzW, hzSβ⟩)
    ext w
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hwW hwVβ
    exact hwVβ.2 (hWsub hwW)
  have hℬdisc : TopologicalSpace.IsDiscreteCollection ℬ := by
    intro y
    obtain ⟨W, hW𝒰, hyW⟩ := h𝒰.exists_mem y
    refine ⟨W, (h𝒰.isOpen hW𝒰).mem_nhds hyW, ?_⟩
    rintro _ ⟨⟨α, hα, rfl⟩, hne₁⟩ _ ⟨⟨β, hβ, rfl⟩, hne₂⟩
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (not_nonempty_iff_eq_empty.mpr (hstep_disj hW𝒰 hlt hne₁) hne₂)
    · rfl
    · exact False.elim (not_nonempty_iff_eq_empty.mpr (hstep_disj hW𝒰 hgt hne₂) hne₁)
  have hVinj : Set.InjOn V (Set.Iio ω₁) := by
    intro α hα β hβ heq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · obtain ⟨z, hz⟩ := hVne hα
      have hzSβ : z ∈ S β := mem_iUnion.mpr ⟨⟨α, hlt⟩, hz.1⟩
      have hzcl : z ∈ closure (coverStar (S β) 𝒰) :=
        subset_closure (subset_coverStar_of_sUnion_eq_univ h𝒰.sUnion_eq_univ hzSβ)
      have hzVβ : z ∈ V β := heq ▸ hz
      exact False.elim (hzVβ.2 hzcl)
    · rfl
    · obtain ⟨z, hz⟩ := hVne hβ
      have hzSα : z ∈ S α := mem_iUnion.mpr ⟨⟨β, hgt⟩, hz.1⟩
      have hzcl : z ∈ closure (coverStar (S α) 𝒰) :=
        subset_closure (subset_coverStar_of_sUnion_eq_univ h𝒰.sUnion_eq_univ hzSα)
      have hzVα : z ∈ V α := heq.symm ▸ hz
      exact False.elim (hzVα.2 hzcl)
  have hℬcnt : ℬ.Countable := (isDcccSpace_iff.mp h) ℬ hℬopen hℬdisc
  have : Countable ℬ := hℬcnt.to_subtype
  have hIio_cnt : (Set.Iio ω₁).Countable :=
    Function.Injective.countable (f := fun p : Set.Iio ω₁ ↦ (⟨V p.1, mem_image_of_mem V p.2⟩ : ℬ))
      fun p q hpq ↦ Subtype.ext (hVinj p.2 q.2 (congrArg Subtype.val hpq))
  have hle : Cardinal.aleph 1 ≤ Cardinal.aleph0 := by
    have hmk := Cardinal.mk_le_aleph0_iff.mpr hIio_cnt
    rw [Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{1, 0}] at hmk
    have hcard : ω₁.card = Cardinal.aleph 1 := Cardinal.card_ord (Cardinal.aleph 1)
    rw [hcard] at hmk
    exact Cardinal.lift_le.mp hmk
  have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hle hlt

/-- **Proposition 11** (`arXiv:2312.01626v1`, Section 3): every weakly strongly $k$-star-Lindelöf
space is strongly $(k+1)$-star-Lindelöf. -/
theorem IsWeaklyStronglyNStarLindelofSpace.isStronglyNStarLindelofSpace_succ {k : ℕ}
    {X : Type*} [TopologicalSpace X] (h : IsWeaklyStronglyNStarLindelofSpace k X) :
    IsStronglyNStarLindelofSpace (k + 1) X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨B, hBcnt, hBcov⟩ := (isWeaklyStronglyNStarLindelofSpace_iff.mp h) 𝒰 h𝒰
  refine ⟨B, hBcnt, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU𝒰, hxU⟩ := h𝒰.exists_mem x
  have hxcl : x ∈ closure (iteratedCoverStar k B 𝒰) := hBcov.symm ▸ mem_univ x
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hxcl U (h𝒰.isOpen hU𝒰) hxU
  rw [iteratedCoverStar_succ]
  exact mem_coverStar_iff.mpr ⟨U, hU𝒰, hxU, y, hyU, hy⟩

/-- **Proposition 11** (`arXiv:2312.01626v1`, Section 3): every weakly $k$-star-Lindelöf space is
$(k+1)$-star-Lindelöf. -/
theorem IsWeaklyNStarLindelofSpace.isNStarLindelofSpace_succ {k : ℕ} {X : Type*}
    [TopologicalSpace X] (h : IsWeaklyNStarLindelofSpace k X) :
    IsNStarLindelofSpace (k + 1) X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := (isWeaklyNStarLindelofSpace_iff.mp h) 𝒰 h𝒰
  refine ⟨𝒱, h𝒱sub, h𝒱cnt, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU𝒰, hxU⟩ := h𝒰.exists_mem x
  have hxcl : x ∈ closure (iteratedCoverStar k (⋃₀ 𝒱) 𝒰) := h𝒱cov.symm ▸ mem_univ x
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hxcl U (h𝒰.isOpen hU𝒰) hxU
  rw [iteratedCoverStar_succ]
  exact mem_coverStar_iff.mpr ⟨U, hU𝒰, hxU, y, hyU, hy⟩

/-- **Proposition 11** (`arXiv:2312.01626v1`, Section 3): every weakly Lindelöf space is
star-Lindelöf. -/
theorem IsWeaklyLindelofSpace.isStarLindelofSpace {X : Type*} [TopologicalSpace X]
    (h : IsWeaklyLindelofSpace X) : IsStarLindelofSpace X :=
  isNStarLindelofSpace_one_iff.mp
    (isWeaklyNStarLindelofSpace_zero_iff.mpr h).isNStarLindelofSpace_succ

/-- **Proposition 11** (`arXiv:2312.01626v1`, Section 3): every weakly strongly star-Lindelöf space
is strongly $2$-star-Lindelöf. -/
theorem IsWeaklyStronglyStarLindelofSpace.isStronglyTwoStarLindelofSpace {X : Type*}
    [TopologicalSpace X] (h : IsWeaklyStronglyStarLindelofSpace X) :
    IsStronglyNStarLindelofSpace 2 X :=
  h.isStronglyNStarLindelofSpace_succ

/-- **Proposition 11** (`arXiv:2312.01626v1`, Section 3): every weakly star-Lindelöf space is
$2$-star-Lindelöf. -/
theorem IsWeaklyStarLindelofSpace.isTwoStarLindelofSpace {X : Type*} [TopologicalSpace X]
    (h : IsWeaklyStarLindelofSpace X) : IsNStarLindelofSpace 2 X :=
  h.isNStarLindelofSpace_succ

/-- Every DCCC space is weakly strongly $2$-star-Lindelöf (combining Theorem 10 and
Proposition 11). -/
theorem isWeaklyStronglyTwoStarLindelofSpace_of_isDcccSpace {X : Type*} [TopologicalSpace X]
    (h : IsDcccSpace X) : IsWeaklyStronglyNStarLindelofSpace 2 X :=
  (isWeaklyStarLindelofSpace_of_isDcccSpace h).isWeaklyStronglyNStarLindelofSpace_succ

/-- **Theorem 12** (`arXiv:2312.01626v1`, Section 3): every nonempty $k$-star-Lindelöf space is
selectively $(k+1)$-star-ccc. -/
theorem IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ {k : ℕ} {X : Type*}
    [TopologicalSpace X] [Nonempty X] (h : IsNStarLindelofSpace k X) :
    IsSelectivelyNStarCccSpace (k + 1) X := by
  classical
  refine isSelectivelyNStarCccSpace_iff.mpr fun 𝒰 h𝒰 𝒜 h𝒜 ↦ ?_
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h.exists_countable_subset_iteratedCoverStar 𝒰 h𝒰
  let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
  have h𝒱'cnt : 𝒱'.Countable := h𝒱cnt.mono (sep_subset _ _)
  have hsUnion_eq : ⋃₀ 𝒱' = ⋃₀ 𝒱 := by
    ext x
    simp only [𝒱', mem_sUnion, mem_sep_iff]
    exact ⟨fun ⟨V, ⟨hV, _⟩, hxV⟩ ↦ ⟨V, hV, hxV⟩, fun ⟨V, hV, hxV⟩ ↦ ⟨V, ⟨hV, ⟨x, hxV⟩⟩, hxV⟩⟩
  have h𝒱'ne : 𝒱'.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hempty : ⋃₀ 𝒱 = (∅ : Set X) := by rw [← hsUnion_eq, hemp, sUnion_empty]
    rw [hempty, iteratedCoverStar_empty_left] at h𝒱cov
    exact univ_nonempty.ne_empty h𝒱cov.symm
  obtain ⟨U, hUsurj⟩ := h𝒱'cnt.exists_surjective h𝒱'ne
  let U₀ : ℕ → Set X := fun n ↦ (U n).1
  have hU₀𝒰 : ∀ n, U₀ n ∈ 𝒰 := fun n ↦ h𝒱sub (U n).2.1
  have hU₀ne : ∀ n, (U₀ n).Nonempty := fun n ↦ (U n).2.2
  choose A hA hUA using fun n ↦
    (isMaximalCellularFamily_iff.mp (h𝒜 n)).2 (U₀ n) (h𝒰.isOpen (hU₀𝒰 n)) (hU₀ne n)
  refine ⟨A, hA, eq_univ_of_univ_subset ?_⟩
  rw [← h𝒱cov, ← iteratedCoverStar_succ_right]
  refine iteratedCoverStar_mono_left fun x hx ↦ ?_
  rw [← hsUnion_eq] at hx
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
  obtain ⟨n, hn⟩ := hUsurj ⟨V, hV⟩
  have hxU₀ : x ∈ U₀ n := by
    dsimp only [U₀]
    exact (congrArg Subtype.val hn).symm ▸ hxV
  exact mem_coverStar_iff.mpr
    ⟨U₀ n, hU₀𝒰 n, hxU₀, (hUA n).imp fun _ hy ↦ ⟨hy.1, mem_iUnion.mpr ⟨n, hy.2⟩⟩⟩

/-- **Theorem 12** (`arXiv:2312.01626v1`, Section 3; originally Bal): every nonempty Lindelöf space
is selectively star-ccc. -/
theorem isSelectivelyStarCccSpace_of_lindelofSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] [LindelofSpace X] : IsSelectivelyStarCccSpace X :=
  IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ
    (isNStarLindelofSpace_zero_iff_lindelofSpace.mpr ‹_›)

/-- **Corollary 13** (`arXiv:2312.01626v1`, Section 3; originally Xuan and Song): every nonempty
space with the countable chain condition is selectively $2$-star-ccc. -/
theorem isSelectivelyNStarCccSpace_two_of_hasSuslinProperty {X : Type*} [TopologicalSpace X]
    [Nonempty X] (h : TopologicalSpace.HasSuslinProperty X) :
    IsSelectivelyNStarCccSpace 2 X :=
  IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ
    (isNStarLindelofSpace_one_iff.mpr
      (isWeaklyLindelofSpace_of_hasSuslinProperty h).isStarLindelofSpace)

/-- **Corollary 14** (`arXiv:2312.01626v1`, Section 3): every nonempty DCCC space is selectively
$3$-star-ccc. -/
theorem isSelectivelyNStarCccSpace_three_of_isDcccSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] (h : IsDcccSpace X) : IsSelectivelyNStarCccSpace 3 X :=
  IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ
    (isWeaklyStarLindelofSpace_of_isDcccSpace h).isTwoStarLindelofSpace

end GeneralImplications

end Papers.arxiv_2312_01626

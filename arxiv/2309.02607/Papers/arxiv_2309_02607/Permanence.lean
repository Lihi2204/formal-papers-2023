module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azer Akhmedov, "Big Tiles in Hyperbolic
   Groups", arXiv:2309.02607, https://arxiv.org/abs/2309.02607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02607/README.md.
-/

public import PaperLib.GroupTheory.Amenable.Elementary
public import PaperLib.GroupTheory.Amenable.Tiling
public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import Mathlib.GroupTheory.Coprod.Basic

import PaperLib.GroupTheory.Amenable.FreeTiling
import PaperLib.GroupTheory.Geometric.WreathProduct.Amenability

/-!
# Group Tiles, Center Sets, Two-Element Tiles, and Permanence of Property `(P)`

This module formalizes the foundational definitions, two-element tile characterization, uncountable
tiling multiplicity, coset-transversal tiles, and Chou permanence properties from Azer Akhmedov,
*"Big tiles in hyperbolic groups"* (`arXiv:2309.02607`), under standard Lean axioms inside
`Papers.arxiv_2309_02607`:

- Multiplicative and additive tiling center sets and tiles (`IsTilingCenterSet`, `IsTile`,
  `IsAddTilingCenterSet`, `IsAddTile`), bridges to `Group.IsLeftTile` and `Multiplicative`,
  translation and isomorphism invariance, and homomorphism-preimage pullback criteria
  (`isTilingCenterSet_preimage_of_bijOn`, `isAddTilingCenterSet_preimage_of_bijOn`).
- Explicit countable group (`Multiplicative ℤ × Multiplicative ℤ`) with a 2-element tile admitting
  uncountably many distinct tiling center sets (`exists_tile_uncountable_centerSets`).
- Property `(P)` (`HasPropertyP`), finset reformulation, and exact characterization
  `hasPropertyP_iff_nontrivial_and_hasTilingProperty`.
- Characterization of 2-element tiles `{x, y}` (`isTile_pair_iff`) in terms of `x⁻¹ * y` being
  non-torsion or of finite even order, with negative witness on `Multiplicative (ZMod 3)`.
- Finite-index right-coset and normal-coset transversal tiles (`isTile_of_rightCoset_transversal`,
  `isTile_of_normalCoset_transversal`) and Chou's permanence theorems for normal extensions,
  ascending unions of subgroups, abelian groups, residually finite groups, solvable groups,
  elementary amenable groups (`Group.IsElementaryAmenable`), finite and restricted direct products,
  permutational and standard restricted wreath products, free groups, and free products.

## Main declarations

- `Papers.arxiv_2309_02607.IsTilingCenterSet`, `Papers.arxiv_2309_02607.IsTile`
- `Papers.arxiv_2309_02607.IsAddTilingCenterSet`, `Papers.arxiv_2309_02607.IsAddTile`
- `Papers.arxiv_2309_02607.isTilingCenterSet_preimage_of_bijOn`,
  `Papers.arxiv_2309_02607.isAddTilingCenterSet_preimage_of_bijOn`
- `Papers.arxiv_2309_02607.exists_tile_uncountable_centerSets`
- `Papers.arxiv_2309_02607.HasPropertyP`,
  `Papers.arxiv_2309_02607.hasPropertyP_iff_nontrivial_and_hasTilingProperty`
- `Papers.arxiv_2309_02607.isTile_pair_iff`,
  `Papers.arxiv_2309_02607.not_isTile_pair_zmod_three`
- `Papers.arxiv_2309_02607.isTile_of_rightCoset_transversal`,
  `Papers.arxiv_2309_02607.isTile_of_normalCoset_transversal`
- `Papers.arxiv_2309_02607.hasPropertyP_of_normal_quotient`,
  `Papers.arxiv_2309_02607.hasPropertyP_iSup_of_monotone`,
  `Papers.arxiv_2309_02607.hasPropertyP_of_commGroup`,
  `Papers.arxiv_2309_02607.hasPropertyP_of_residuallyFinite`,
  `Papers.arxiv_2309_02607.hasPropertyP_of_isSolvable`,
  `Papers.arxiv_2309_02607.hasTilingProperty_of_isElementaryAmenable`,
  `Papers.arxiv_2309_02607.hasPropertyP_of_isElementaryAmenable`,
  `Papers.arxiv_2309_02607.hasPropertyP_prod`,
  `Papers.arxiv_2309_02607.hasTilingProperty_restrictedBase`,
  `Papers.arxiv_2309_02607.hasPropertyP_restrictedBase`,
  `Papers.arxiv_2309_02607.hasTilingProperty_restrictedWreathProduct`,
  `Papers.arxiv_2309_02607.hasPropertyP_restrictedWreathProduct`,
  `Papers.arxiv_2309_02607.hasPropertyP_standardRestrictedWreathProduct`,
  `Papers.arxiv_2309_02607.hasPropertyP_freeGroup`,
  `Papers.arxiv_2309_02607.hasPropertyP_coprod`

## Source correspondence

In `Tnew.tex`:
- Lines 69–71 (tile, center set, uncountably many tilings): `IsTilingCenterSet`, `IsTile`,
  `IsAddTilingCenterSet`, `IsAddTile`, `exists_tile_uncountable_centerSets`.
- Lines 79–80 (Property `(P)`): `HasPropertyP`,
  `hasPropertyP_iff_nontrivial_and_hasTilingProperty`.
- Lines 85–86 (Example 1): `isTile_pair_iff`, `not_isTile_pair_zmod_three`.
- Lines 156–186 (Chou permanence `(i)`–`(v)` and corollaries):
  - Line 156 `(i)`: `hasPropertyP_of_normal_quotient`,
    `hasPropertyP_of_hasTilingProperty_normal_quotient`.
  - Line 160 `(ii)`: `hasPropertyP_iSup_of_monotone`, `hasPropertyP_of_iSup_eq_top`.
  - Line 164 `(iii)`: `hasPropertyP_of_commGroup`.
  - Lines 168–172 (coset transversals & `(iv)`): `isTile_of_rightCoset_transversal`,
    `isTile_of_normalCoset_transversal`, `hasPropertyP_of_residuallyFinite`.
  - Lines 176–178 (solvable, elementary amenable, direct sums, direct products, wreath products):
    `hasPropertyP_of_isSolvable`, `hasTilingProperty_of_isElementaryAmenable`,
    `hasPropertyP_of_isElementaryAmenable`, `hasPropertyP_prod`, `hasPropertyP_restrictedBase`,
    `hasPropertyP_restrictedWreathProduct`, `hasPropertyP_standardRestrictedWreathProduct`.
  - Lines 180–185 (`(v)` free products & free groups): `hasPropertyP_freeGroup`,
    `hasPropertyP_coprod`.

## Formalization Notes

None in this module (routine nontriviality `[Nontrivial G]` on groups admitting tiles of
cardinality at least `2` is made explicit in signatures; unconditional `Group.HasTilingProperty`
versions are proved alongside).
-/

@[expose] public section

open Finset Function Set
open scoped Monoid.Coprod Pointwise

namespace Papers.arxiv_2309_02607

/-! ### 1. Tiling Center Sets and Tiles (Multiplicative and Additive) -/

section TileDefs

variable {Γ : Type*} [Group Γ]

/-- A subset `C ⊆ Γ` is a **tiling center set** for `F ⊆ Γ` if every group element `g : Γ` belongs
to a unique left translate `c • F` with `c ∈ C` (expressing the partition `Γ = ⊔_{c ∈ C} cF`). -/
def IsTilingCenterSet (F C : Set Γ) : Prop :=
  ∀ g : Γ, ∃! c : C, g ∈ (c : Γ) • F

theorem isTilingCenterSet_def (F C : Set Γ) :
    IsTilingCenterSet F C ↔ ∀ g : Γ, ∃! c : C, g ∈ (c : Γ) • F :=
  Iff.rfl

/-- Unique-factorization characterization of `IsTilingCenterSet`: every `g : Γ` writes uniquely as
`c * f` with `c ∈ C` and `f ∈ F`. -/
@[simp, grind =]
theorem isTilingCenterSet_iff {F C : Set Γ} :
    IsTilingCenterSet F C ↔
      (∀ g : Γ, ∃ c ∈ C, ∃ f ∈ F, c * f = g) ∧
        ∀ ⦃c₁ : Γ⦄, c₁ ∈ C → ∀ ⦃f₁ : Γ⦄, f₁ ∈ F →
          ∀ ⦃c₂ : Γ⦄, c₂ ∈ C → ∀ ⦃f₂ : Γ⦄, f₂ ∈ F →
            c₁ * f₁ = c₂ * f₂ → c₁ = c₂ ∧ f₁ = f₂ := by
  constructor
  · intro h
    refine ⟨fun g ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨⟨c, hc⟩, hmem, -⟩ := h g
      obtain ⟨f, hf, hcf⟩ := mem_smul_set.mp hmem
      exact ⟨c, hc, f, hf, hcf⟩
    · have hm₁ : c₂ * f₂ ∈ c₁ • F := ⟨f₁, hf₁, heq⟩
      have hm₂ : c₂ * f₂ ∈ c₂ • F := ⟨f₂, hf₂, rfl⟩
      have hc_eq : c₁ = c₂ :=
        congrArg Subtype.val ((h (c₂ * f₂)).unique (y₁ := ⟨c₁, hc₁⟩) (y₂ := ⟨c₂, hc₂⟩) hm₁ hm₂)
      subst hc_eq
      exact ⟨rfl, mul_left_cancel heq⟩
  · rintro ⟨hex, huniq⟩ g
    obtain ⟨c, hc, f, hf, rfl⟩ := hex g
    refine ⟨⟨c, hc⟩, ⟨f, hf, rfl⟩, fun ⟨c', hc'⟩ hmem ↦ ?_⟩
    obtain ⟨f', hf', heq⟩ := mem_smul_set.mp hmem
    exact Subtype.ext (huniq hc' hf' hc hf heq).1

/-- Partition characterization of `IsTilingCenterSet`: `⋃ c ∈ C, c • F = univ` and the translates
`c • F` (`c ∈ C`) are pairwise disjoint. -/
theorem isTilingCenterSet_iff_iUnion_and_pairwiseDisjoint {F C : Set Γ} :
    IsTilingCenterSet F C ↔
      (⋃ c ∈ C, c • F) = Set.univ ∧ C.PairwiseDisjoint (fun c ↦ c • F) := by
  rw [isTilingCenterSet_iff]
  constructor
  · rintro ⟨hex, huniq⟩
    refine ⟨eq_univ_iff_forall.mpr fun g ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    · obtain ⟨c, hc, f, hf, rfl⟩ := hex g
      exact mem_iUnion₂.mpr ⟨c, hc, f, hf, rfl⟩
    · rw [Function.onFun, disjoint_iff_forall_ne]
      rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ heq
      exact hne (huniq hc₁ hf₁ hc₂ hf₂ heq).1
  · rintro ⟨huniv, hdisj⟩
    refine ⟨fun g ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨c, hc, f, hf, hcf⟩ := mem_iUnion₂.mp (eq_univ_iff_forall.mp huniv g)
      exact ⟨c, hc, f, hf, hcf⟩
    · by_cases hc : c₁ = c₂
      · subst hc; exact ⟨rfl, mul_left_cancel heq⟩
      · exact False.elim ((disjoint_left.mp (hdisj hc₁ hc₂ hc)) ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, heq.symm⟩)

/-- Existence of a tiling center set for `F` is equivalent to `Group.IsLeftTile F`. -/
theorem exists_isTilingCenterSet_iff_isLeftTile (F : Set Γ) :
    (∃ C : Set Γ, IsTilingCenterSet F C) ↔ Group.IsLeftTile F := by
  simp only [isTilingCenterSet_iff, Group.isLeftTile_iff]

/-- Left-translating a tiling center set `C` by `x : Γ` yields a tiling center set for `F`. -/
theorem IsTilingCenterSet.smul_center {F C : Set Γ} (hC : IsTilingCenterSet F C) (x : Γ) :
    IsTilingCenterSet F (x • C) := by
  obtain ⟨hex, huniq⟩ := isTilingCenterSet_iff.mp hC
  rw [isTilingCenterSet_iff]
  refine ⟨fun g ↦ ?_, ?_⟩
  · obtain ⟨c, hc, f, hf, hcf⟩ := hex (x⁻¹ * g)
    exact ⟨x * c, smul_mem_smul_set hc, f, hf, by rw [mul_assoc, hcf, mul_inv_cancel_left]⟩
  · rintro _ ⟨c₁, hc₁, rfl⟩ f₁ hf₁ _ ⟨c₂, hc₂, rfl⟩ f₂ hf₂ heq
    have h1 : c₁ * f₁ = c₂ * f₂ :=
      mul_left_cancel (by simpa only [smul_eq_mul, mul_assoc] using heq)
    obtain ⟨rfl, rfl⟩ := huniq hc₁ hf₁ hc₂ hf₂ h1
    exact ⟨rfl, rfl⟩

/-- Every nonempty tiling admits a tiling center set containing `1 : Γ`. -/
theorem IsTilingCenterSet.exists_one_mem {F C : Set Γ} (hC : IsTilingCenterSet F C) :
    ∃ C' : Set Γ, (1 : Γ) ∈ C' ∧ IsTilingCenterSet F C' := by
  obtain ⟨c₀, hc₀, _, _, _⟩ := (isTilingCenterSet_iff.mp hC).1 1
  exact ⟨c₀⁻¹ • C, ⟨c₀, hc₀, inv_mul_cancel c₀⟩, hC.smul_center c₀⁻¹⟩

/-- Homomorphism pullback criterion for tiling center sets: if `φ : Γ →* Q` maps `F ⊆ Γ`
bijectively onto `A ⊆ Q` and `B ⊆ Q` is a tiling center set for `A` in `Q`, then `φ ⁻¹' B` is a
tiling center set for `F` in `Γ`. -/
theorem isTilingCenterSet_preimage_of_bijOn {Q : Type*} [Group Q] (φ : Γ →* Q)
    {F : Set Γ} {A B : Set Q} (hbij : Set.BijOn φ F A) (hB : IsTilingCenterSet A B) :
    IsTilingCenterSet F (φ ⁻¹' B) := by
  obtain ⟨hex, huniq⟩ := isTilingCenterSet_iff.mp hB
  rw [isTilingCenterSet_iff]
  refine ⟨fun g ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
  · obtain ⟨b, hb, a, ha, hba⟩ := hex (φ g)
    obtain ⟨f, hf, rfl⟩ := hbij.surjOn ha
    refine ⟨g * f⁻¹, ?_, f, hf, inv_mul_cancel_right g f⟩
    change φ (g * f⁻¹) ∈ B
    rw [map_mul, map_inv, ← hba, mul_inv_cancel_right]
    exact hb
  · have hφ : φ c₁ * φ f₁ = φ c₂ * φ f₂ := by simpa only [map_mul] using congrArg φ heq
    have hf_eq : f₁ = f₂ :=
      hbij.injOn hf₁ hf₂ (huniq hc₁ (hbij.mapsTo hf₁) hc₂ (hbij.mapsTo hf₂) hφ).2
    subst hf_eq
    exact ⟨mul_right_cancel heq, rfl⟩

/-- A subset `F ⊆ Γ` is a **tile** of `Γ` (in Akhmedov's sense) if `F` is finite, has cardinality
at least `2`, and admits a tiling center set `C ⊆ Γ` partitioning `Γ` into disjoint left translates
`c • F`. -/
def IsTile (F : Set Γ) : Prop :=
  F.Finite ∧ 2 ≤ F.ncard ∧ ∃ C : Set Γ, IsTilingCenterSet F C

theorem isTile_def (F : Set Γ) :
    IsTile F ↔ F.Finite ∧ 2 ≤ F.ncard ∧ ∃ C : Set Γ, IsTilingCenterSet F C :=
  Iff.rfl

/-- Equivalence between `IsTile F` and `F.Finite ∧ 2 ≤ F.ncard ∧ Group.IsLeftTile F`. -/
@[grind =]
theorem isTile_iff_isLeftTile {F : Set Γ} :
    IsTile F ↔ F.Finite ∧ 2 ≤ F.ncard ∧ Group.IsLeftTile F := by
  rw [isTile_def, exists_isTilingCenterSet_iff_isLeftTile]

/-- Every tile is finite. -/
theorem IsTile.finite {F : Set Γ} (hF : IsTile F) : F.Finite := hF.1

/-- Every tile has cardinality at least `2`. -/
theorem IsTile.two_le_ncard {F : Set Γ} (hF : IsTile F) : 2 ≤ F.ncard := hF.2.1

/-- Every tile is nonempty. -/
theorem IsTile.nonempty {F : Set Γ} (hF : IsTile F) : F.Nonempty :=
  (isTile_iff_isLeftTile.mp hF).2.2.nonempty

/-- Every tile is a left tile (`Group.IsLeftTile`). -/
theorem IsTile.isLeftTile {F : Set Γ} (hF : IsTile F) : Group.IsLeftTile F :=
  (isTile_iff_isLeftTile.mp hF).2.2

/-- Any group admitting a tile is nontrivial. -/
theorem IsTile.nontrivial {F : Set Γ} (hF : IsTile F) : Nontrivial Γ := by
  classical
  have hlt : 1 < #hF.finite.toFinset := by
    have h2 := hF.two_le_ncard
    rw [Set.ncard_eq_toFinset_card F hF.finite] at h2
    omega
  obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hlt
  exact ⟨⟨x, y, hxy⟩⟩

@[simp]
theorem not_isTile_empty : ¬ IsTile (∅ : Set Γ) := by
  simp [isTile_def]

@[simp]
theorem not_isTile_singleton (a : Γ) : ¬ IsTile ({a} : Set Γ) := by
  intro h
  have hc : ({a} : Set Γ).ncard = 1 := Set.ncard_singleton a
  have h2 := h.two_le_ncard
  omega

/-- Left translation preserves tiles. -/
theorem IsTile.smul {F : Set Γ} (hF : IsTile F) (x : Γ) : IsTile (x • F) := by
  rw [isTile_iff_isLeftTile] at hF ⊢
  refine ⟨hF.1.map _, ?_, hF.2.2.smul x⟩
  have himg : x • F = (fun y ↦ x * y) '' F := by
    ext z; simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul]
  rw [himg, Set.ncard_image_of_injective F (mul_right_injective x)]
  exact hF.2.1

/-- Right translation preserves tiles. -/
theorem IsTile.op_smul {F : Set Γ} (hF : IsTile F) (x : Γ) :
    IsTile (MulOpposite.op x • F) := by
  rw [isTile_iff_isLeftTile] at hF ⊢
  refine ⟨hF.1.map _, ?_, hF.2.2.op_smul x⟩
  have himg : MulOpposite.op x • F = (fun y ↦ y * x) '' F := by
    ext z
    simp only [Set.mem_smul_set, Set.mem_image, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [himg, Set.ncard_image_of_injective F (mul_left_injective x)]
  exact hF.2.1

/-- Group isomorphisms preserve tiles. -/
theorem IsTile.map {H : Type*} [Group H] {F : Set Γ} (hF : IsTile F) (e : Γ ≃* H) :
    IsTile (e '' F) := by
  rw [isTile_iff_isLeftTile] at hF ⊢
  refine ⟨hF.1.image e, ?_, hF.2.2.map e⟩
  rw [Set.ncard_image_of_injective F e.injective]
  exact hF.2.1

/-- In a nontrivial finite group, `Set.univ` is a tile (with center set `{1}`). -/
theorem isTile_univ [Finite Γ] [Nontrivial Γ] : IsTile (Set.univ : Set Γ) := by
  classical
  let _ := Fintype.ofFinite Γ
  rw [isTile_iff_isLeftTile]
  refine ⟨Set.finite_univ, ?_, Group.isLeftTile_univ⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end TileDefs

section AdditiveTileDefs

variable {A : Type*} [AddGroup A]

/-- Additive counterpart of `IsTilingCenterSet`: `C ⊆ A` is an additive tiling center set for
`F ⊆ A` if every `a : A` belongs to a unique translate `c +ᵥ F` with `c ∈ C`. -/
def IsAddTilingCenterSet (F C : Set A) : Prop :=
  ∀ a : A, ∃! c : C, a ∈ (c : A) +ᵥ F

theorem isAddTilingCenterSet_def (F C : Set A) :
    IsAddTilingCenterSet F C ↔ ∀ a : A, ∃! c : C, a ∈ (c : A) +ᵥ F :=
  Iff.rfl

/-- Unique-decomposition characterization of `IsAddTilingCenterSet`. -/
@[simp, grind =]
theorem isAddTilingCenterSet_iff {F C : Set A} :
    IsAddTilingCenterSet F C ↔
      (∀ a : A, ∃ c ∈ C, ∃ f ∈ F, c + f = a) ∧
        ∀ ⦃c₁ : A⦄, c₁ ∈ C → ∀ ⦃f₁ : A⦄, f₁ ∈ F →
          ∀ ⦃c₂ : A⦄, c₂ ∈ C → ∀ ⦃f₂ : A⦄, f₂ ∈ F →
            c₁ + f₁ = c₂ + f₂ → c₁ = c₂ ∧ f₁ = f₂ := by
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨⟨c, hc⟩, hmem, -⟩ := h a
      obtain ⟨f, hf, hcf⟩ := mem_vadd_set.mp hmem
      exact ⟨c, hc, f, hf, hcf⟩
    · have hm₁ : c₂ + f₂ ∈ c₁ +ᵥ F := ⟨f₁, hf₁, heq⟩
      have hm₂ : c₂ + f₂ ∈ c₂ +ᵥ F := ⟨f₂, hf₂, rfl⟩
      have hc_eq : c₁ = c₂ :=
        congrArg Subtype.val ((h (c₂ + f₂)).unique (y₁ := ⟨c₁, hc₁⟩) (y₂ := ⟨c₂, hc₂⟩) hm₁ hm₂)
      subst hc_eq
      exact ⟨rfl, add_left_cancel heq⟩
  · rintro ⟨hex, huniq⟩ a
    obtain ⟨c, hc, f, hf, rfl⟩ := hex a
    refine ⟨⟨c, hc⟩, ⟨f, hf, rfl⟩, fun ⟨c', hc'⟩ hmem ↦ ?_⟩
    obtain ⟨f', hf', heq⟩ := mem_vadd_set.mp hmem
    exact Subtype.ext (huniq hc' hf' hc hf heq).1

/-- Canonical equivalence between `IsAddTilingCenterSet F C` on `A` and `IsTilingCenterSet` on
`Multiplicative A`. -/
@[grind =]
theorem isAddTilingCenterSet_iff_multiplicative {F C : Set A} :
    IsAddTilingCenterSet F C ↔
      IsTilingCenterSet (Multiplicative.ofAdd '' F) (Multiplicative.ofAdd '' C) := by
  rw [isAddTilingCenterSet_iff, isTilingCenterSet_iff]
  constructor
  · rintro ⟨hex, huniq⟩
    refine ⟨fun g ↦ ?_, ?_⟩
    · obtain ⟨c, hc, f, hf, hcf⟩ := hex (Multiplicative.toAdd g)
      refine ⟨Multiplicative.ofAdd c, mem_image_of_mem _ hc,
        Multiplicative.ofAdd f, mem_image_of_mem _ hf, ?_⟩
      rw [← ofAdd_add, hcf, ofAdd_toAdd]
    · rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨f₁, hf₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ heq
      obtain ⟨rfl, rfl⟩ := huniq hc₁ hf₁ hc₂ hf₂ (Multiplicative.ofAdd.injective
        (by simpa only [ofAdd_add] using heq))
      exact ⟨rfl, rfl⟩
  · rintro ⟨hex, huniq⟩
    refine ⟨fun a ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨f, hf, rfl⟩, hcf⟩ := hex (Multiplicative.ofAdd a)
      exact ⟨c, hc, f, hf, Multiplicative.ofAdd.injective (by simpa only [ofAdd_add] using hcf)⟩
    · have hmul : Multiplicative.ofAdd c₁ * Multiplicative.ofAdd f₁ =
          Multiplicative.ofAdd c₂ * Multiplicative.ofAdd f₂ := by
        rw [← ofAdd_add, ← ofAdd_add, heq]
      obtain ⟨hc_eq, hf_eq⟩ := huniq (mem_image_of_mem _ hc₁) (mem_image_of_mem _ hf₁)
        (mem_image_of_mem _ hc₂) (mem_image_of_mem _ hf₂) hmul
      exact ⟨Multiplicative.ofAdd.injective hc_eq, Multiplicative.ofAdd.injective hf_eq⟩

/-- Bridge between `IsAddTilingCenterSet F C` and `AddSubgroup.IsComplement C F` when `A` is
commutative (`AddCommGroup A`). -/
theorem isAddTilingCenterSet_iff_isComplement {B : Type*} [AddCommGroup B] {F C : Set B} :
    IsAddTilingCenterSet F C ↔ AddSubgroup.IsComplement F C := by
  rw [isAddTilingCenterSet_iff, AddSubgroup.isComplement_iff_existsUnique]
  constructor
  · rintro ⟨hex, huniq⟩ x
    obtain ⟨c, hc, f, hf, rfl⟩ := hex x
    refine ⟨(⟨f, hf⟩, ⟨c, hc⟩), add_comm f c, fun ⟨⟨f', hf'⟩, ⟨c', hc'⟩⟩ h' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq hc' hf' hc hf (by simpa [add_comm] using h')
    rfl
  · intro h
    refine ⟨fun x ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨⟨⟨f, hf⟩, ⟨c, hc⟩⟩, hfc, -⟩ := h x
      exact ⟨c, hc, f, hf, by simpa [add_comm] using hfc⟩
    · have hp := (h (f₂ + c₂)).unique (y₁ := (⟨f₁, hf₁⟩, ⟨c₁, hc₁⟩))
        (y₂ := (⟨f₂, hf₂⟩, ⟨c₂, hc₂⟩)) (by simpa [add_comm] using heq) rfl
      exact ⟨congrArg (·.2.1) hp, congrArg (·.1.1) hp⟩

/-- Shifting an additive center set `C` by `x : A` preserves `IsAddTilingCenterSet F`. -/
theorem IsAddTilingCenterSet.vadd_center {F C : Set A} (hC : IsAddTilingCenterSet F C) (x : A) :
    IsAddTilingCenterSet F (x +ᵥ C) := by
  rw [isAddTilingCenterSet_iff_multiplicative] at hC ⊢
  have himg : Multiplicative.ofAdd '' (x +ᵥ C) =
      Multiplicative.ofAdd x • (Multiplicative.ofAdd '' C) := by
    ext g; constructor
    · rintro ⟨ _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd c, mem_image_of_mem _ hc, by simp [ofAdd_add, smul_eq_mul]⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨x + c, vadd_mem_vadd_set hc, by simp [ofAdd_add, smul_eq_mul]⟩
  rw [himg]
  exact hC.smul_center (Multiplicative.ofAdd x)

/-- Every additive tiling center set can be translated so that `0 ∈ C'`. -/
theorem IsAddTilingCenterSet.exists_zero_mem {F C : Set A} (hC : IsAddTilingCenterSet F C) :
    ∃ C' : Set A, (0 : A) ∈ C' ∧ IsAddTilingCenterSet F C' := by
  obtain ⟨c₀, hc₀, _, _, _⟩ := (isAddTilingCenterSet_iff.mp hC).1 0
  exact ⟨(-c₀) +ᵥ C, ⟨c₀, hc₀, neg_add_cancel c₀⟩, hC.vadd_center (-c₀)⟩

/-- Additive homomorphism pullback criterion for tiling center sets: if `φ : A →+ Q` maps `F ⊆ A`
bijectively onto `S ⊆ Q` and `B ⊆ Q` is an additive tiling center set for `S`, then `φ ⁻¹' B` is
an additive tiling center set for `F` in `A`. -/
theorem isAddTilingCenterSet_preimage_of_bijOn {Q : Type*} [AddGroup Q] (φ : A →+ Q)
    {F : Set A} {S B : Set Q} (hbij : Set.BijOn φ F S) (hB : IsAddTilingCenterSet S B) :
    IsAddTilingCenterSet F (φ ⁻¹' B) := by
  obtain ⟨hex, huniq⟩ := isAddTilingCenterSet_iff.mp hB
  rw [isAddTilingCenterSet_iff]
  refine ⟨fun a ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
  · obtain ⟨b, hb, s, hs, hbs⟩ := hex (φ a)
    obtain ⟨f, hf, rfl⟩ := hbij.surjOn hs
    refine ⟨a - f, ?_, f, hf, sub_add_cancel a f⟩
    change φ (a - f) ∈ B
    rw [map_sub, ← hbs, add_sub_cancel_right]
    exact hb
  · have hφ : φ c₁ + φ f₁ = φ c₂ + φ f₂ := by simpa only [map_add] using congrArg φ heq
    have hf_eq : f₁ = f₂ :=
      hbij.injOn hf₁ hf₂ (huniq hc₁ (hbij.mapsTo hf₁) hc₂ (hbij.mapsTo hf₂) hφ).2
    subst hf_eq
    exact ⟨add_right_cancel heq, rfl⟩

/-- A subset `F ⊆ A` of an additive group is an **additive tile** if `F` is finite, has cardinality
at least `2`, and admits an additive tiling center set `C ⊆ A`. -/
def IsAddTile (F : Set A) : Prop :=
  F.Finite ∧ 2 ≤ F.ncard ∧ ∃ C : Set A, IsAddTilingCenterSet F C

theorem isAddTile_def (F : Set A) :
    IsAddTile F ↔ F.Finite ∧ 2 ≤ F.ncard ∧ ∃ C : Set A, IsAddTilingCenterSet F C :=
  Iff.rfl

/-- Canonical equivalence between `IsAddTile F` on `A` and `IsTile (Multiplicative.ofAdd '' F)` on
`Multiplicative A`. -/
@[grind =]
theorem isAddTile_iff_isTile_multiplicative {F : Set A} :
    IsAddTile F ↔ IsTile (Multiplicative.ofAdd '' F) := by
  rw [isAddTile_def, isTile_def]
  have hfin : (Multiplicative.ofAdd '' F).Finite ↔ F.Finite :=
    Set.finite_image_iff Multiplicative.ofAdd.injective.injOn
  have hcard : (Multiplicative.ofAdd '' F).ncard = F.ncard :=
    Set.ncard_image_of_injective F Multiplicative.ofAdd.injective
  rw [hfin, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩
    exact ⟨Multiplicative.ofAdd '' C, isAddTilingCenterSet_iff_multiplicative.mp hC⟩
  · rintro ⟨C_m, hC_m⟩
    refine ⟨Multiplicative.ofAdd ⁻¹' C_m, isAddTilingCenterSet_iff_multiplicative.mpr ?_⟩
    have himg : Multiplicative.ofAdd '' (Multiplicative.ofAdd ⁻¹' C_m) = C_m :=
      Multiplicative.ofAdd.surjective.image_preimage C_m
    rwa [himg]

/-- Left translation in `A` preserves `IsAddTile`. -/
theorem IsAddTile.vadd {F : Set A} (hF : IsAddTile F) (x : A) : IsAddTile (x +ᵥ F) := by
  rw [isAddTile_iff_isTile_multiplicative] at hF ⊢
  have himg : Multiplicative.ofAdd '' (x +ᵥ F) =
      Multiplicative.ofAdd x • (Multiplicative.ofAdd '' F) := by
    ext g; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd f, mem_image_of_mem _ hf, by simp [ofAdd_add, smul_eq_mul]⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨x + f, vadd_mem_vadd_set hf, by simp [ofAdd_add, smul_eq_mul]⟩
  rw [himg]
  exact hF.smul (Multiplicative.ofAdd x)

@[simp, grind =]
theorem isAddTile_vadd_iff {F : Set A} (x : A) : IsAddTile (x +ᵥ F) ↔ IsAddTile F :=
  ⟨fun h ↦ by rw [← neg_vadd_vadd x F]; exact h.vadd (-x), fun h ↦ h.vadd x⟩

end AdditiveTileDefs

/-! ### 2. Uncountably Many Tilings for a Single Tile -/

section UncountableTilings

private def z2PairTile : Set (Multiplicative ℤ × Multiplicative ℤ) :=
  {(1, 1), (Multiplicative.ofAdd 1, 1)}

private def z2RowShiftCenter (f : ℤ → Bool) : Set (Multiplicative ℤ × Multiplicative ℤ) :=
  {p | ∃ k : ℤ,
    Multiplicative.toAdd p.1 = 2 * k + (if f (Multiplicative.toAdd p.2) then 1 else 0)}

private lemma isTilingCenterSet_z2RowShiftCenter (f : ℤ → Bool) :
    IsTilingCenterSet z2PairTile (z2RowShiftCenter f) := by
  rw [isTilingCenterSet_iff]
  refine ⟨fun g ↦ ?_, fun c₁ hc₁ t₁ ht₁ c₂ hc₂ t₂ ht₂ heq ↦ ?_⟩
  · set x : ℤ := Multiplicative.toAdd g.1
    set y : ℤ := Multiplicative.toAdd g.2
    set b : ℤ := if f y then 1 else 0
    let k : ℤ := (x - b) / 2
    let r : ℤ := (x - b) % 2
    have hdiv : x = (2 * k + b) + r := by omega
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · refine ⟨(Multiplicative.ofAdd (2 * k + b), g.2), ⟨k, by simp [b, y]⟩,
        (1, 1), .inl rfl, Prod.ext ?_ (mul_one g.2)⟩
      exact Multiplicative.toAdd.injective (by simp [toAdd_mul]; omega)
    · refine ⟨(Multiplicative.ofAdd (2 * k + b), g.2), ⟨k, by simp [b, y]⟩,
        (Multiplicative.ofAdd 1, 1), .inr rfl, Prod.ext ?_ (mul_one g.2)⟩
      exact Multiplicative.toAdd.injective (by simp [toAdd_mul]; omega)
  · have hy : c₁.2 = c₂.2 := by
      have h2 := congrArg Prod.snd heq
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simpa using h2
    obtain ⟨k₁, hk₁⟩ := hc₁
    obtain ⟨k₂, hk₂⟩ := hc₂
    rw [hy] at hk₁
    have hx := congrArg (fun p ↦ Multiplicative.toAdd p.1) heq
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · exact ⟨Prod.ext (by simpa using congrArg Prod.fst heq) hy, rfl⟩
    · simp only [Prod.fst_mul, toAdd_mul, toAdd_one, toAdd_ofAdd, add_zero] at hx
      omega
    · simp only [Prod.fst_mul, toAdd_mul, toAdd_one, toAdd_ofAdd, add_zero] at hx
      omega
    · exact ⟨Prod.ext (mul_right_cancel (congrArg Prod.fst heq)) hy, rfl⟩

/-- Explicit witness that a single 2-element tile in a countable group (`Multiplicative ℤ ×
Multiplicative ℤ`) admits uncountably many distinct tiling center sets. -/
theorem exists_tile_uncountable_centerSets :
    ∃ (F : Set (Multiplicative ℤ × Multiplicative ℤ)),
      Countable (Multiplicative ℤ × Multiplicative ℤ) ∧
      IsTile F ∧
      ¬ Set.Countable {C | IsTilingCenterSet F C} := by
  have hcnt_grp : Countable (Multiplicative ℤ × Multiplicative ℤ) :=
    Countable.of_equiv (ℤ × ℤ) (Equiv.prodCongr Multiplicative.ofAdd Multiplicative.ofAdd)
  refine ⟨z2PairTile, hcnt_grp, ?_, ?_⟩
  · have hne : ((1, 1) : Multiplicative ℤ × Multiplicative ℤ) ≠
        (Multiplicative.ofAdd 1, 1) := by
      intro h
      have h1 := congrArg (fun p ↦ Multiplicative.toAdd p.1) h
      simp at h1
    refine ⟨(Set.finite_singleton _).insert _, ?_,
      z2RowShiftCenter (fun _ ↦ false), isTilingCenterSet_z2RowShiftCenter _⟩
    rw [z2PairTile, Set.ncard_pair hne]
  · intro hcnt
    have hinj : Function.Injective (fun f : ℤ → Bool ↦
        (⟨z2RowShiftCenter f, isTilingCenterSet_z2RowShiftCenter f⟩ :
          {C | IsTilingCenterSet z2PairTile C})) := by
      intro f₁ f₂ heq
      have hset : z2RowShiftCenter f₁ = z2RowShiftCenter f₂ := congrArg Subtype.val heq
      funext y
      have hmem : ((1, Multiplicative.ofAdd y) : Multiplicative ℤ × Multiplicative ℤ) ∈
          z2RowShiftCenter f₁ ↔
          ((1, Multiplicative.ofAdd y) : Multiplicative ℤ × Multiplicative ℤ) ∈
          z2RowShiftCenter f₂ := by rw [hset]
      simp only [z2RowShiftCenter, Set.mem_ofPred_eq, toAdd_one, toAdd_ofAdd] at hmem
      cases hf₁ : f₁ y <;> cases hf₂ : f₂ y
      · rfl
      · exfalso
        simp only [hf₁, hf₂, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨k, hk⟩ := hmem.mp ⟨0, by simp⟩
        omega
      · exfalso
        simp only [hf₁, hf₂, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨k, hk⟩ := hmem.mpr ⟨0, by simp⟩
        omega
      · rfl
    have : Countable {C | IsTilingCenterSet z2PairTile C} := hcnt.to_subtype
    have hfun_cnt : Countable (ℤ → Bool) := Function.Injective.countable hinj
    have hnat_cnt : Countable (ℕ → Bool) :=
      Function.Injective.countable (f := fun g : ℕ → Bool ↦ fun z : ℤ ↦ g z.toNat)
        fun g₁ g₂ h ↦ funext fun n ↦ by simpa using congrFun h (n : ℤ)
    obtain ⟨seq, hseq⟩ := countable_iff_exists_surjective.mp hnat_cnt
    obtain ⟨n, hn⟩ := hseq (fun k ↦ !(seq k k))
    have hdiag := congrFun hn n
    cases seq n n <;> simp at hdiag

end UncountableTilings

/-! ### 3. Property `(P)` and Equivalence with Nontrivial `Group.HasTilingProperty` -/

section PropertyP

/-- A group `Γ` satisfies **Property `(P)`** (in Akhmedov's sense, where tiles have cardinality at
least `2`) if every finite subset `K ⊆ Γ` is contained in a tile `F` of `Γ`. -/
def HasPropertyP (Γ : Type*) [Group Γ] : Prop :=
  ∀ K : Set Γ, K.Finite → ∃ F : Set Γ, K ⊆ F ∧ IsTile F

theorem hasPropertyP_def (Γ : Type*) [Group Γ] :
    HasPropertyP Γ ↔ ∀ K : Set Γ, K.Finite → ∃ F : Set Γ, K ⊆ F ∧ IsTile F :=
  Iff.rfl

/-- `Finset` formulation of `HasPropertyP`. -/
theorem hasPropertyP_iff_finset (Γ : Type*) [Group Γ] :
    HasPropertyP Γ ↔ ∀ K : Finset Γ, ∃ F : Finset Γ, K ⊆ F ∧ IsTile (F : Set Γ) := by
  classical
  rw [hasPropertyP_def]
  constructor
  · intro h K
    obtain ⟨F, hKF, hTile⟩ := h (K : Set Γ) K.finite_toSet
    refine ⟨hTile.finite.toFinset, fun x hx ↦ hTile.finite.mem_toFinset.mpr (hKF hx), ?_⟩
    rwa [hTile.finite.coe_toFinset]
  · intro h K hK
    obtain ⟨F, hKF, hTile⟩ := h hK.toFinset
    refine ⟨(F : Set Γ), fun x hx ↦ hKF (hK.mem_toFinset.mpr hx), hTile⟩

/-- Exact relation between `HasPropertyP` (`|F| ≥ 2`) and `Group.HasTilingProperty` (`|F| ≥ 1`):
`HasPropertyP Γ` holds if and only if `Γ` is nontrivial and satisfies
`Group.HasTilingProperty Γ`. -/
@[simp, grind =]
theorem hasPropertyP_iff_nontrivial_and_hasTilingProperty (Γ : Type*) [Group Γ] :
    HasPropertyP Γ ↔ Nontrivial Γ ∧ Group.HasTilingProperty Γ := by
  classical
  rw [hasPropertyP_iff_finset, Group.hasTilingProperty_def]
  constructor
  · intro h
    obtain ⟨F₀, -, hTile₀⟩ := h ∅
    refine ⟨hTile₀.nontrivial, fun K ↦ ?_⟩
    obtain ⟨F, hKF, hTile⟩ := h K
    exact ⟨F, hKF, hTile.isLeftTile⟩
  · rintro ⟨⟨x, y, hxy⟩, hTileProp⟩ K
    obtain ⟨T, hKT, hLeft⟩ := hTileProp (insert x (insert y K))
    have hxT : x ∈ T := hKT (Finset.mem_insert_self x _)
    have hyT : y ∈ T := hKT (Finset.mem_insert_of_mem (Finset.mem_insert_self y K))
    have h2 : 2 ≤ (T : Set Γ).ncard := by
      rw [Set.ncard_coe_finset]
      exact Finset.one_lt_card.mpr ⟨x, hxT, y, hyT, hxy⟩
    exact ⟨T, fun z hz ↦ hKT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)),
      isTile_iff_isLeftTile.mpr ⟨T.finite_toSet, h2, hLeft⟩⟩

/-- Every group satisfying `HasPropertyP` is nontrivial. -/
theorem HasPropertyP.nontrivial {Γ : Type*} [Group Γ] (h : HasPropertyP Γ) : Nontrivial Γ :=
  ((hasPropertyP_iff_nontrivial_and_hasTilingProperty Γ).mp h).1

/-- Every group satisfying `HasPropertyP` satisfies `Group.HasTilingProperty`. -/
theorem HasPropertyP.hasTilingProperty {Γ : Type*} [Group Γ] (h : HasPropertyP Γ) :
    Group.HasTilingProperty Γ :=
  ((hasPropertyP_iff_nontrivial_and_hasTilingProperty Γ).mp h).2

/-- `HasPropertyP` transfers across group isomorphisms. -/
theorem HasPropertyP.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : HasPropertyP G) : HasPropertyP H := by
  obtain ⟨hnt, htp⟩ := (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mp hG
  have : Nontrivial G := hnt
  exact (hasPropertyP_iff_nontrivial_and_hasTilingProperty H).mpr
    ⟨e.symm.surjective.nontrivial, htp.congr e⟩

/-- Group isomorphism invariance of `HasPropertyP`. -/
theorem hasPropertyP_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasPropertyP G ↔ HasPropertyP H :=
  ⟨HasPropertyP.congr e, HasPropertyP.congr e.symm⟩

/-- Every nontrivial finite group satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_finite (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    HasPropertyP G :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mpr
    ⟨inferInstance, Group.hasTilingProperty_of_finite G⟩

end PropertyP

/-! ### 4. Two-Element Tiles (Example 1) -/

section Example1

/-- Characterization of 2-element tiles in an arbitrary group: for distinct elements `x ≠ y` in
`Γ`, the 2-element subset `{x, y}` is a tile of `Γ` if and only if `x⁻¹ * y` is either non-torsion
(`¬ IsOfFinOrder (x⁻¹ * y)`) or of finite even order (`IsOfFinOrder (x⁻¹ * y) ∧
Even (orderOf (x⁻¹ * y))`). -/
theorem isTile_pair_iff {Γ : Type*} [Group Γ] {x y : Γ} (hxy : x ≠ y) :
    IsTile ({x, y} : Set Γ) ↔
      ¬ IsOfFinOrder (x⁻¹ * y) ∨ (IsOfFinOrder (x⁻¹ * y) ∧ Even (orderOf (x⁻¹ * y))) := by
  set g : Γ := x⁻¹ * y
  have hg1 : g ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
  have hshift : ({x, y} : Set Γ) = x • ({1, g} : Set Γ) := by
    ext z
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, .inl rfl, by simp⟩
      · exact ⟨g, .inr rfl, by simp [g]⟩
    · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp [smul_eq_mul, g]
  have htile_shift : IsTile ({x, y} : Set Γ) ↔ IsTile ({1, g} : Set Γ) :=
    ⟨fun h ↦ by simpa [hshift, inv_smul_smul] using h.smul x⁻¹, fun h ↦ hshift ▸ h.smul x⟩
  rw [htile_shift]
  constructor
  · intro hTile
    by_cases hfin : IsOfFinOrder g
    · right
      refine ⟨hfin, ?_⟩
      classical
      obtain ⟨C, hex, huniq⟩ := Group.isLeftTile_iff.mp hTile.isLeftTile
      let H : Subgroup Γ := Subgroup.zpowers g
      have hcardH_eq : Nat.card H = orderOf g := Nat.card_zpowers g
      have hfinH : Finite H :=
        Nat.finite_of_card_ne_zero (hcardH_eq.symm ▸ (orderOf_pos_iff.mpr hfin).ne')
      let _ : Fintype H := Fintype.ofFinite H
      let Cfin : Finset H := (Finset.univ : Finset H).filter fun c ↦ (c : Γ) ∈ C
      have hgH : g ∈ H := Subgroup.mem_zpowers g
      let gH : H := ⟨g, hgH⟩
      have hgH_ne : ∀ c : H, c * gH ≠ c := fun c hc ↦ by
        have h1 : gH = 1 := mul_left_cancel (a := c) (hc.trans (mul_one c).symm)
        exact hg1 (congrArg Subtype.val h1)
      have hcov : (Finset.univ : Finset H) = Cfin.biUnion fun c ↦ ({c, c * gH} : Finset H) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, true_and, true_iff, Cfin]
        obtain ⟨c, hc, t, ht, hct⟩ := hex u.1
        rcases ht with rfl | rfl
        · rw [mul_one] at hct; subst hct
          exact ⟨u, hc, .inl rfl⟩
        · have hcH : c ∈ H := by
            have : c = u.1 * g⁻¹ := eq_mul_inv_of_mul_eq hct
            rw [this]; exact H.mul_mem u.2 (H.inv_mem hgH)
          exact ⟨⟨c, hcH⟩, hc, .inr (Subtype.ext hct.symm)⟩
      have hdisj : (Cfin : Set H).PairwiseDisjoint fun c ↦ ({c, c * gH} : Finset H) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        have hc₁C : (c₁ : Γ) ∈ C := (Finset.mem_filter.mp hc₁).2
        have hc₂C : (c₂ : Γ) ∈ C := (Finset.mem_filter.mp hc₂).2
        rcases Finset.mem_insert.mp hu₁ with h₁ | hu₁' <;>
          rcases Finset.mem_insert.mp hu₂ with h₂ | hu₂'
        · exact hne (h₁.symm.trans h₂)
        · rw [Finset.mem_singleton] at hu₂'
          have hm : (c₁ : Γ) * 1 = (c₂ : Γ) * g := by
            simpa [gH] using (congrArg Subtype.val h₁).symm.trans (congrArg Subtype.val hu₂')
          exact hne (Subtype.ext (huniq hc₁C (.inl rfl) hc₂C (.inr rfl) hm).1)
        · rw [Finset.mem_singleton] at hu₁'
          have hm : (c₁ : Γ) * g = (c₂ : Γ) * 1 := by
            simpa [gH] using (congrArg Subtype.val hu₁').symm.trans (congrArg Subtype.val h₂)
          exact hne (Subtype.ext (huniq hc₁C (.inr rfl) hc₂C (.inl rfl) hm).1)
        · rw [Finset.mem_singleton] at hu₁' hu₂'
          have hm : (c₁ : Γ) * g = (c₂ : Γ) * g := by
            simpa [gH] using congrArg Subtype.val (hu₁'.symm.trans hu₂')
          exact hne (Subtype.ext (huniq hc₁C (.inr rfl) hc₂C (.inr rfl) hm).1)
      have hcard_even : Fintype.card H = 2 * #Cfin := by
        calc Fintype.card H = #(Finset.univ : Finset H) := card_univ.symm
          _ = #(Cfin.biUnion fun c ↦ ({c, c * gH} : Finset H)) := by rw [hcov]
          _ = ∑ c ∈ Cfin, #({c, c * gH} : Finset H) := card_biUnion hdisj
          _ = ∑ _ ∈ Cfin, 2 := sum_congr rfl fun c _ ↦ card_pair (hgH_ne c).symm
          _ = 2 * #Cfin := by rw [sum_const, smul_eq_mul, mul_comm]
      have hord : orderOf g = Fintype.card H := by
        rw [← hcardH_eq, Nat.card_eq_fintype_card]
      exact ⟨#Cfin, by omega⟩
    · exact .inl hfin
  · intro hord
    have hg_cond : Even (orderOf g) ∨ orderOf g = 0 := by
      rcases hord with hinf | ⟨_, heven⟩
      · exact .inr (orderOf_eq_zero_iff.mpr hinf)
      · exact .inl heven
    obtain ⟨C, -, huniv, hdisj, -⟩ :=
      Group.exists_disjoint_pair_partition_of_mul_subset (B := (Set.univ : Set Γ))
        (g := g) (fun _ _ ↦ trivial) hg_cond
    have hfin : ({1, g} : Set Γ).Finite := (Set.finite_singleton g).insert 1
    have hcard : 2 ≤ ({1, g} : Set Γ).ncard := by
      rw [Set.ncard_pair hg1.symm]
    refine ⟨hfin, hcard, C, ?_⟩
    rw [isTilingCenterSet_iff_iUnion_and_pairwiseDisjoint]
    have hsmul_pair : ∀ c : Γ, c • ({1, g} : Set Γ) = ({c, c * g} : Set Γ) := fun c ↦ by
      ext z
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp [smul_eq_mul]
      · rintro (rfl | rfl)
        · exact ⟨1, .inl rfl, by simp⟩
        · exact ⟨g, .inr rfl, rfl⟩
    simp_rw [hsmul_pair]
    exact ⟨huniv.symm, hdisj⟩

/-- Concrete odd-order counterexample for 2-element sets: in `Multiplicative (ZMod 3)`, the
2-element set `{1, Multiplicative.ofAdd 1}` is not a tile because `Multiplicative.ofAdd 1` has
odd order `3`. -/
theorem not_isTile_pair_zmod_three :
    ¬ IsTile ({1, Multiplicative.ofAdd (1 : ZMod 3)} : Set (Multiplicative (ZMod 3))) := by
  have hne : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
    intro h; have := congrArg Multiplicative.toAdd h; simp at this
  rw [isTile_pair_iff hne, inv_one, one_mul]
  have hfin : IsOfFinOrder (Multiplicative.ofAdd (1 : ZMod 3)) := isOfFinOrder_of_finite _
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpow3 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one]
    decide
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 :=
    orderOf_eq_prime hpow3 hne.symm
  rw [hord]
  rintro (hnot | ⟨-, ⟨k, hk⟩⟩)
  · exact hnot hfin
  · omega

end Example1

/-! ### 5. Coset Transversals and Chou's Permanence Properties `(i)`–`(v)` -/

section Permanence

/-- Any right-coset transversal `T` (`Subgroup.IsComplement (H : Set G) T`) of a proper
finite-index subgroup `H < G` (`H ≠ ⊤`) is a tile of `G` with center set `(H : Set G)`. -/
theorem isTile_of_rightCoset_transversal {G : Type*} [Group G] {H : Subgroup G}
    [H.FiniteIndex] (hH : H ≠ ⊤) {T : Set G} (hT : Subgroup.IsComplement (H : Set G) T) :
    IsTile T := by
  have hidx : 2 ≤ H.index := by
    have h0 : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have h1 : H.index ≠ 1 := fun h ↦ hH (Subgroup.index_eq_one.mp h)
    omega
  have heq_card : Nat.card T = H.index := hT.card_right
  have hfin : T.Finite := Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by omega))
  have hncard : T.ncard = H.index := hT.ncard_right
  refine ⟨hfin, by omega, (H : Set G), ?_⟩
  rw [isTilingCenterSet_iff]
  refine ⟨fun g ↦ ?_, fun h₁ hh₁ t₁ ht₁ h₂ hh₂ t₂ ht₂ heq ↦ ?_⟩
  · obtain ⟨⟨⟨h, hh⟩, ⟨t, ht⟩⟩, hht, -⟩ := hT.existsUnique g
    exact ⟨h, hh, t, ht, hht⟩
  · have hp := (hT.existsUnique (h₂ * t₂)).unique
      (y₁ := (⟨h₁, hh₁⟩, ⟨t₁, ht₁⟩)) (y₂ := (⟨h₂, hh₂⟩, ⟨t₂, ht₂⟩)) heq rfl
    exact ⟨congrArg (·.1.1) hp, congrArg (·.2.1) hp⟩

/-- Any coset transversal `T` of a proper finite-index normal subgroup `N ◁ G` (`N ≠ ⊤`) is a tile
of `G` with center set `(N : Set G)`. -/
theorem isTile_of_normalCoset_transversal {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    [N.FiniteIndex] (hN : N ≠ ⊤) {T : Set G}
    (hT : Function.Bijective (fun t : T ↦ (t.1 : G ⧸ N))) : IsTile T := by
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite T := Finite.of_equiv _ (Equiv.ofBijective _ hT).symm
  have hidx : 2 ≤ N.index := by
    have h0 : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have h1 : N.index ≠ 1 := fun h ↦ hN (Subgroup.index_eq_one.mp h)
    omega
  have hncard : T.ncard = N.index := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective _ hT), Subgroup.index_eq_card]
  exact isTile_iff_isLeftTile.mpr
    ⟨Set.toFinite T, by omega, Group.isLeftTile_of_bijective_quotient_mk hT⟩

/-- Helper normal-extension criterion: if `G` is nontrivial and both `G₁` and `G ⧸ G₁` satisfy
`Group.HasTilingProperty`, then `G` satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_hasTilingProperty_normal_quotient {G : Type*} [Group G] [Nontrivial G]
    {G₁ : Subgroup G} [G₁.Normal] (hN : Group.HasTilingProperty G₁)
    (hQ : Group.HasTilingProperty (G ⧸ G₁)) : HasPropertyP G :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mpr
    ⟨inferInstance, Group.hasTilingProperty_of_normal_quotient hN hQ⟩

/-- **Chou Permanence `(i)` (Normal Extensions)**: if `G₁` is a normal subgroup of `G` and both
`G₁` and `G ⧸ G₁` satisfy `HasPropertyP`, then `G` satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_normal_quotient {G : Type*} [Group G] {G₁ : Subgroup G} [G₁.Normal]
    (hN : HasPropertyP G₁) (hQ : HasPropertyP (G ⧸ G₁)) : HasPropertyP G := by
  have : Nontrivial G₁ := hN.nontrivial
  have : Nontrivial G := Function.Injective.nontrivial G₁.subtype_injective
  exact hasPropertyP_of_hasTilingProperty_normal_quotient hN.hasTilingProperty hQ.hasTilingProperty

/-- **Chou Permanence `(ii)` (Ascending Unions of Subgroups)**: if `G_seq : ℕ → Subgroup G` is an
ascending chain (`Monotone G_seq`) and every `G_seq n` satisfies `HasPropertyP`, then the union
subgroup `↥(⨆ n, G_seq n)` satisfies `HasPropertyP`. -/
theorem hasPropertyP_iSup_of_monotone {G : Type*} [Group G] {G_seq : ℕ → Subgroup G}
    (hmono : Monotone G_seq) (hP : ∀ n : ℕ, HasPropertyP (G_seq n)) :
    HasPropertyP ↥(⨆ n, G_seq n) := by
  classical
  have : Nontrivial (G_seq 0) := (hP 0).nontrivial
  have hinj : Function.Injective (Subgroup.inclusion (le_iSup G_seq 0)) :=
    Subgroup.inclusion_injective (le_iSup G_seq 0)
  have : Nontrivial ↥(⨆ n, G_seq n) := Function.Injective.nontrivial hinj
  refine (hasPropertyP_iff_nontrivial_and_hasTilingProperty _).mpr ⟨inferInstance, ?_⟩
  apply Group.hasTilingProperty_of_forall_finset_exists_subgroup
  intro F
  have hmem : ∀ x : F, ∃ n : ℕ, x.1.1 ∈ G_seq n := fun x ↦
    (Subgroup.mem_iSup_of_directed hmono.directed_le).mp x.1.2
  choose idx hidx using hmem
  let n₀ : ℕ := (F.attach.image idx).sup id
  refine ⟨(G_seq n₀).subgroupOf (⨆ n, G_seq n), fun x hx ↦
      hmono (Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_attach F ⟨x, hx⟩)))
        (hidx ⟨x, hx⟩),
    (hP n₀).hasTilingProperty.congr (Subgroup.subgroupOfEquivOfLe (le_iSup G_seq n₀)).symm⟩

/-- Whole-group form of Chou Permanence `(ii)`: if `G_seq : ℕ → Subgroup G` is monotone, exhausts
`G` (`⨆ n, G_seq n = ⊤`), and every `G_seq n` satisfies `HasPropertyP`, then `G` satisfies
`HasPropertyP`. -/
theorem hasPropertyP_of_iSup_eq_top {G : Type*} [Group G] {G_seq : ℕ → Subgroup G}
    (hmono : Monotone G_seq) (htop : ⨆ n, G_seq n = ⊤) (hP : ∀ n : ℕ, HasPropertyP (G_seq n)) :
    HasPropertyP G :=
  (hasPropertyP_iSup_of_monotone hmono hP).congr
    ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)

/-- **Chou Permanence `(iii)` (Abelian Groups)**: every nontrivial abelian group satisfies
`HasPropertyP`. -/
theorem hasPropertyP_of_commGroup (G : Type*) [CommGroup G] [Nontrivial G] : HasPropertyP G :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mpr
    ⟨inferInstance, Group.hasTilingProperty_of_commGroup G⟩

/-- **Chou Permanence `(iv)` (Residually Finite Groups)**: every nontrivial residually finite group
satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_residuallyFinite (G : Type*) [Group G] [Group.ResiduallyFinite G]
    [Nontrivial G] : HasPropertyP G :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mpr
    ⟨inferInstance, Group.hasTilingProperty_of_residuallyFinite G⟩

/-- **Solvable Groups**: every nontrivial solvable group satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] [Nontrivial G] :
    HasPropertyP G :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mpr
    ⟨inferInstance, Group.hasTilingProperty_of_isSolvable G⟩

private lemma exists_directedOn_finset_le {α : Type*} [Preorder α] {D : Set α}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (s : Finset α)
    (hs : ∀ a ∈ s, a ∈ D) : ∃ b ∈ D, ∀ a ∈ s, a ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b₀, hb₀⟩ := hne
    exact ⟨b₀, hb₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a₀ s' _ ih =>
    obtain ⟨b₁, hb₁D, hb₁⟩ := ih fun a ha ↦ hs a (Finset.mem_insert_of_mem ha)
    obtain ⟨b₂, hb₂D, ha₀_le, hb₁_le⟩ := hdir a₀ (hs a₀ (Finset.mem_insert_self a₀ s')) b₁ hb₁D
    refine ⟨b₂, hb₂D, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ha₀_le
    · exact (hb₁ a ha').trans hb₁_le

private lemma hasTilingProperty_of_isChouElementaryAmenable {G : Type*} [Group G]
    (hG : Group.IsChouElementaryAmenable G) : Group.HasTilingProperty G := by
  induction hG with
  | of_finite H => exact Group.hasTilingProperty_of_finite H
  | of_comm H =>
    let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := mul_comm' }
    exact Group.hasTilingProperty_of_commGroup H
  | of_mulEquiv e _ ih => exact ih.congr e
  | of_extension N _ _ ihN ihQ => exact Group.hasTilingProperty_of_normal_quotient ihN ihQ
  | @of_directedUnion H _ D hne hdir htop _ ih =>
    classical
    apply Group.hasTilingProperty_of_forall_finset_exists_subgroup
    intro F
    have hmem : ∀ x : F, ∃ K ∈ D, x.1 ∈ K := fun x ↦
      (Subgroup.mem_sSup_of_directedOn hne hdir).mp (htop ▸ Subgroup.mem_top x.1)
    choose sub hsub using hmem
    obtain ⟨H₀, hH₀D, hle⟩ := exists_directedOn_finset_le hne hdir (F.attach.image sub)
      fun K hK ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hK; exact (hsub x).1
    exact ⟨H₀, fun x hx ↦ hle (sub ⟨x, hx⟩)
      (Finset.mem_image_of_mem sub (Finset.mem_attach F ⟨x, hx⟩)) (hsub ⟨x, hx⟩).2, ih H₀ hH₀D⟩

/-- **Elementary Amenable Groups (Unconditional Form)**: every elementary amenable group
(`Group.IsElementaryAmenable G`) satisfies `Group.HasTilingProperty G`. -/
theorem hasTilingProperty_of_isElementaryAmenable {G : Type*} [Group G]
    (hG : Group.IsElementaryAmenable G) : Group.HasTilingProperty G :=
  hasTilingProperty_of_isChouElementaryAmenable hG.isChouElementaryAmenable

/-- **Elementary Amenable Groups (Property `(P)`)**: every nontrivial elementary amenable group
satisfies `HasPropertyP`. -/
theorem hasPropertyP_of_isElementaryAmenable {G : Type*} [Group G] [Nontrivial G]
    (hG : Group.IsElementaryAmenable G) : HasPropertyP G :=
  (hasPropertyP_iff_nontrivial_and_hasTilingProperty G).mpr
    ⟨inferInstance, hasTilingProperty_of_isElementaryAmenable hG⟩

/-- **Direct Products**: if `G` and `H` satisfy `HasPropertyP`, then `G × H` satisfies
`HasPropertyP`. -/
theorem hasPropertyP_prod {G H : Type*} [Group G] [Group H]
    (hG : HasPropertyP G) (hH : HasPropertyP H) : HasPropertyP (G × H) := by
  have : Nontrivial G := hG.nontrivial
  exact (hasPropertyP_iff_nontrivial_and_hasTilingProperty (G × H)).mpr
    ⟨inferInstance, Group.hasTilingProperty_prod hG.hasTilingProperty hH.hasTilingProperty⟩

private lemma hasTilingProperty_pi_fin {A : Type*} [Group A] (hA : Group.HasTilingProperty A) :
    ∀ n : ℕ, Group.HasTilingProperty (Fin n → A)
  | 0 => Group.hasTilingProperty_of_finite (Fin 0 → A)
  | n + 1 => by
    let eqv : (Fin (n + 1) → A) ≃* A × (Fin n → A) :=
      { toFun := fun f ↦ (f 0, fun k ↦ f k.succ)
        invFun := fun p i ↦ Fin.cases p.1 p.2 i
        left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact (Group.hasTilingProperty_prod hA (hasTilingProperty_pi_fin hA n)).congr eqv.symm

private lemma hasTilingProperty_pi_finite {ι A : Type*} [Finite ι] [Group A]
    (hA : Group.HasTilingProperty A) : Group.HasTilingProperty (ι → A) := by
  let _ := Fintype.ofFinite ι
  let eI := Fintype.equivFin ι
  let eqvI : (Fin (Fintype.card ι) → A) ≃* (ι → A) :=
    { toFun := fun f x ↦ f (eI x)
      invFun := fun f i ↦ f (eI.symm i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun f ↦ funext fun x ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  exact (hasTilingProperty_pi_fin hA (Fintype.card ι)).congr eqvI

/-- **Restricted Direct Products / Direct Sums (Unconditional Form)**: if `A` satisfies
`Group.HasTilingProperty`, then the restricted direct product `RestrictedBase A I = ⨁_{i ∈ I} A`
satisfies `Group.HasTilingProperty`. -/
theorem hasTilingProperty_restrictedBase {A I : Type*} [Group A]
    (hA : Group.HasTilingProperty A) : Group.HasTilingProperty (RestrictedBase A I) := by
  classical
  apply Group.hasTilingProperty_of_forall_finset_exists_subgroup
  intro F
  let S₀ : Finset I := F.biUnion fun x ↦ x.support
  refine ⟨RestrictedBase.supportedIn A S₀,
    fun x hx ↦ RestrictedBase.mem_supportedIn_iff_support_subset.mpr
      (Finset.subset_biUnion_of_mem (fun y : RestrictedBase A I ↦ y.support) hx),
    (hasTilingProperty_pi_finite (ι := S₀) hA).congr (RestrictedBase.supportedInEquivPi A S₀).symm⟩

/-- **Direct Sums / Restricted Direct Products**: for any nonempty index set `I`, if `A` satisfies
`HasPropertyP`, then `RestrictedBase A I = ⨁_{i ∈ I} A` satisfies `HasPropertyP`. -/
theorem hasPropertyP_restrictedBase {A I : Type*} [Group A] [Nonempty I] (hA : HasPropertyP A) :
    HasPropertyP (RestrictedBase A I) := by
  have : Nontrivial A := hA.nontrivial
  have : Nontrivial (RestrictedBase A I) := RestrictedBase.nontrivial_iff.mpr ⟨‹_›, ‹_›⟩
  exact (hasPropertyP_iff_nontrivial_and_hasTilingProperty _).mpr
    ⟨inferInstance, hasTilingProperty_restrictedBase hA.hasTilingProperty⟩

/-- **Restricted Wreath Products (Unconditional Form)**: if `A` and `Γ` satisfy
`Group.HasTilingProperty` and `Γ` acts on `I`, then `RestrictedWreathProduct A Γ I` satisfies
`Group.HasTilingProperty`. -/
theorem hasTilingProperty_restrictedWreathProduct {A Γ I : Type*} [Group A] [Group Γ]
    [MulAction Γ I] (hA : Group.HasTilingProperty A) (hΓ : Group.HasTilingProperty Γ) :
    Group.HasTilingProperty (RestrictedWreathProduct A Γ I) := by
  have hsurj : Function.Surjective
      (SemidirectProduct.rightHom : RestrictedWreathProduct A Γ I →* Γ) :=
    SemidirectProduct.rightHom_surjective
  have hker_eq : (SemidirectProduct.rightHom : RestrictedWreathProduct A Γ I →* Γ).ker =
      (SemidirectProduct.inl : RestrictedBase A I →* RestrictedWreathProduct A Γ I).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hker_tile : Group.HasTilingProperty
      (SemidirectProduct.rightHom : RestrictedWreathProduct A Γ I →* Γ).ker :=
    (hasTilingProperty_restrictedBase hA).congr
      ((MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
        (MulEquiv.subgroupCongr hker_eq.symm))
  exact Group.hasTilingProperty_of_shortExact SemidirectProduct.rightHom hsurj hker_tile hΓ

/-- **Permutational Restricted Wreath Products**: if `A` and `Γ` satisfy `HasPropertyP` and `Γ`
acts on `I`, then `RestrictedWreathProduct A Γ I` satisfies `HasPropertyP`. -/
theorem hasPropertyP_restrictedWreathProduct {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    (hA : HasPropertyP A) (hΓ : HasPropertyP Γ) :
    HasPropertyP (RestrictedWreathProduct A Γ I) := by
  have : Nontrivial Γ := hΓ.nontrivial
  have : Nontrivial (RestrictedWreathProduct A Γ I) :=
    Function.Injective.nontrivial SemidirectProduct.inr_injective
  exact (hasPropertyP_iff_nontrivial_and_hasTilingProperty _).mpr
    ⟨inferInstance,
      hasTilingProperty_restrictedWreathProduct hA.hasTilingProperty hΓ.hasTilingProperty⟩

/-- **Standard Restricted Wreath Products**: if `A` and `Γ` satisfy `HasPropertyP`, then the
standard restricted wreath product `StandardRestrictedWreathProduct A Γ = A ≀ Γ` satisfies
`HasPropertyP`. -/
theorem hasPropertyP_standardRestrictedWreathProduct {A Γ : Type*} [Group A] [Group Γ]
    (hA : HasPropertyP A) (hΓ : HasPropertyP Γ) :
    HasPropertyP (StandardRestrictedWreathProduct A Γ) :=
  hasPropertyP_restrictedWreathProduct hA hΓ

/-- **Free Groups**: for any nonempty generating alphabet `α`, the free group `FreeGroup α`
satisfies `HasPropertyP`. -/
theorem hasPropertyP_freeGroup (α : Type*) [Nonempty α] : HasPropertyP (FreeGroup α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have hne : FreeGroup.of a ≠ 1 := fun h ↦ by
    let φ : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
    have hφ := congrArg (fun x ↦ Multiplicative.toAdd (φ x)) h
    simp [φ] at hφ
  have : Nontrivial (FreeGroup α) := ⟨⟨FreeGroup.of a, 1, hne⟩⟩
  exact (hasPropertyP_iff_nontrivial_and_hasTilingProperty _).mpr
    ⟨inferInstance, Group.hasTilingProperty_freeGroup α⟩

/-- **Chou Permanence `(v)` (Free Products)**: if `G` and `H` satisfy `HasPropertyP`, then their
free product `G ∗ H` satisfies `HasPropertyP`. -/
theorem hasPropertyP_coprod {G H : Type*} [Group G] [Group H]
    (hG : HasPropertyP G) (hH : HasPropertyP H) : HasPropertyP (G ∗ H) := by
  have : Nontrivial G := hG.nontrivial
  have hinj : Function.Injective (Monoid.Coprod.inl : G →* G ∗ H) :=
    Function.LeftInverse.injective (g := Monoid.Coprod.fst) fun x ↦ by simp
  have : Nontrivial (G ∗ H) := Function.Injective.nontrivial hinj
  exact (hasPropertyP_iff_nontrivial_and_hasTilingProperty _).mpr
    ⟨inferInstance, Group.hasTilingProperty_coprod hG.hasTilingProperty hH.hasTilingProperty⟩

end Permanence

end Papers.arxiv_2309_02607

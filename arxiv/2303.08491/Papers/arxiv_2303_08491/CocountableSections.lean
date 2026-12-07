module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08491.AnalyticMaps

import PaperLib.SetTheory.Descriptive.TotallyImperfect
import PaperLib.Topology.Baire.Lavrentiev
import Mathlib.Analysis.Real.Cardinality

/-!
# Chosen Sections, Cardinality of $\mathcal{F}$, and Kuratowski $G_\delta$-Extension

This module develops chosen sections $C(f) \subseteq S(f)$, the continuum cardinality of
$\mathcal{F}$, Kuratowski $G_\delta$-extension from Bernstein sets, and concrete nontrivial
elements of `Papers.arxiv_2303_08491.CocountableIntervalMap` from Sections 3 and 4 of Klaas
Pieter Hart, *Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`):

1. **Chosen sections (`CocountableIntervalMap.chosenSection`)**: canonical sections
   `C(f) ⊆ S(f)` bijecting onto `f[S(f)]` via `f`, with `f(x) ≠ x` on `C(f)` and
   `#f.chosenSection = #f.imageS`.
2. **Cardinality bound and Kuratowski $G_\delta$-extension**: `#CocountableIntervalMap = 𝔠` (in
   particular `#CocountableIntervalMap ≤ 𝔠`), Kuratowski $G_\delta$-extension of any continuous map
   `C(A, unitInterval)` on a Bernstein set `A ⊆ unitInterval` to `CocountableIntervalMap`, and
   concrete nontrivial witnesses (`id` and `x ↦ 1 - x` on `unitInterval`).

## Main declarations

- `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenPreimage`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection_subset_S`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection_subset_dom`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection_apply_ne_self`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection_injOn`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection_surjOn`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection_bijOn`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSectionEquivImageS`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.card_chosenSection_eq_card_imageS`,
  `CocountableIntervalMap.exists_mem_chosenSection_notMem_and_apply_notMem`.
- `Papers.arxiv_2303_08491.card_cocountableIntervalMap_le_continuum`,
  `Papers.arxiv_2303_08491.card_cocountableIntervalMap`,
  `Papers.arxiv_2303_08491.exists_cocountableIntervalMap_of_isBernsteinSet`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.id`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.symm`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Section 3, lines 234--235 and 295--297 ($C(f)$ and avoidance choice):
    `CocountableIntervalMap.chosenSection`,
    `CocountableIntervalMap.exists_mem_chosenSection_notMem_and_apply_notMem`.
  - Section 3, lines 265--271 (Proposition 3.1, $|\mathcal{F}| \le \mathfrak{c}$):
    `card_cocountableIntervalMap_le_continuum`, `card_cocountableIntervalMap`.
  - Section 4, lines 364--371 (Lemma 4.1, $G_\delta$-extension from a Bernstein set):
    `exists_cocountableIntervalMap_of_isBernsteinSet`.
-/

public section

namespace Papers.arxiv_2303_08491

open Descriptive Function MeasureTheory Set TopologicalSpace
open scoped Cardinal Topology

/-! ### 1. Chosen sections `C(f) ⊆ S(f)` over `f[S(f)]` -/

namespace CocountableIntervalMap

/-- Chosen preimage in `S(f)` for each element `y : f.imageS`. -/
noncomputable def chosenPreimage (f : CocountableIntervalMap) (y : f.imageS) : unitInterval :=
  y.2.choose

/-- Definitional unfolding of `CocountableIntervalMap.chosenPreimage`. -/
lemma chosenPreimage_def (f : CocountableIntervalMap) (y : f.imageS) :
    f.chosenPreimage y = y.2.choose := by
  rfl

/-- Every chosen preimage belongs to `f.dom`. -/
theorem chosenPreimage_mem_dom (f : CocountableIntervalMap) (y : f.imageS) :
    f.chosenPreimage y ∈ f.dom :=
  y.2.choose_spec.choose

/-- Every chosen preimage belongs to the moved-point locus `f.S`. -/
theorem chosenPreimage_mem_S (f : CocountableIntervalMap) (y : f.imageS) :
    f.chosenPreimage y ∈ f.S :=
  ⟨y.2.choose_spec.choose, y.2.choose_spec.choose_spec.1⟩

@[simp, grind =]
theorem apply_chosenPreimage (f : CocountableIntervalMap) (y : f.imageS)
    (hx : f.chosenPreimage y ∈ f.dom) :
    f.apply (f.chosenPreimage y) hx = y.1 :=
  y.2.choose_spec.choose_spec.2

/-- `chosenPreimage` is injective on `f.imageS`. -/
theorem chosenPreimage_injective (f : CocountableIntervalMap) : Injective f.chosenPreimage := by
  intro y₁ y₂ heq
  apply Subtype.ext
  have h₁ : f.toContinuousMap ⟨f.chosenPreimage y₁, f.chosenPreimage_mem_dom y₁⟩ = y₁.1 :=
    f.apply_chosenPreimage y₁ (f.chosenPreimage_mem_dom y₁)
  have h₂ : f.toContinuousMap ⟨f.chosenPreimage y₂, heq ▸ f.chosenPreimage_mem_dom y₁⟩ = y₂.1 :=
    f.apply_chosenPreimage y₂ (heq ▸ f.chosenPreimage_mem_dom y₁)
  have hsub : (⟨f.chosenPreimage y₁, f.chosenPreimage_mem_dom y₁⟩ : f.dom) =
      ⟨f.chosenPreimage y₂, heq ▸ f.chosenPreimage_mem_dom y₁⟩ :=
    Subtype.ext heq
  exact h₁.symm.trans ((congrArg f.toContinuousMap hsub).trans h₂)

/-- Chosen section $C(f) \subseteq S(f)$ selecting one moved preimage for each $y \in f[S(f)]$ so
that $f$ restricts to a bijection $C(f) \to f[S(f)]$ and satisfies $f(x) \ne x$ on $C(f)$. -/
noncomputable def chosenSection (f : CocountableIntervalMap) : Set unitInterval :=
  Set.range f.chosenPreimage

/-- Definitional unfolding of `CocountableIntervalMap.chosenSection`. -/
lemma chosenSection_def (f : CocountableIntervalMap) :
    f.chosenSection = Set.range f.chosenPreimage := by
  rfl

@[simp, grind =]
theorem mem_chosenSection_iff {f : CocountableIntervalMap} {x : unitInterval} :
    x ∈ f.chosenSection ↔ ∃ y : f.imageS, f.chosenPreimage y = x :=
  Iff.rfl

/-- Every `f.chosenPreimage y` belongs to `f.chosenSection`. -/
theorem chosenPreimage_mem_chosenSection (f : CocountableIntervalMap) (y : f.imageS) :
    f.chosenPreimage y ∈ f.chosenSection :=
  ⟨y, rfl⟩

/-- The chosen section `C(f)` is contained in the moved-point locus `S(f)`. -/
theorem chosenSection_subset_S (f : CocountableIntervalMap) : f.chosenSection ⊆ f.S := by
  rintro _ ⟨y, rfl⟩
  exact f.chosenPreimage_mem_S y

/-- The chosen section `C(f)` is contained in `dom(f)`. -/
theorem chosenSection_subset_dom (f : CocountableIntervalMap) : f.chosenSection ⊆ f.dom :=
  f.chosenSection_subset_S.trans f.S_subset_dom

/-- Every point `x ∈ C(f)` is strictly moved by `f`: `f(x) ≠ x`. -/
theorem chosenSection_apply_ne_self {f : CocountableIntervalMap} {x : unitInterval}
    (hx : x ∈ f.chosenSection) (hdom : x ∈ f.dom) :
    f.apply x hdom ≠ x :=
  (f.mem_S_iff_of_mem_dom hdom).mp (f.chosenSection_subset_S hx)

/-- Applying `f` to any element of `f.chosenSection` lands in `f.imageS`. -/
theorem apply_mem_imageS_of_mem_chosenSection {f : CocountableIntervalMap} {x : unitInterval}
    (hx : x ∈ f.chosenSection) (hdom : x ∈ f.dom) :
    f.apply x hdom ∈ f.imageS :=
  ⟨x, hdom, f.chosenSection_apply_ne_self hx hdom, rfl⟩

/-- `f.toContinuousMap` maps the preimage of `f.chosenSection` in `f.dom` into `f.imageS`. -/
theorem chosenSection_mapsTo (f : CocountableIntervalMap) :
    MapsTo f.toContinuousMap (((↑) : f.dom → unitInterval) ⁻¹' f.chosenSection) f.imageS :=
  fun z hz ↦ f.apply_mem_imageS_of_mem_chosenSection hz z.2

/-- `f` is injective on `C(f)`. -/
theorem chosenSection_injOn (f : CocountableIntervalMap) :
    InjOn f.toContinuousMap (((↑) : f.dom → unitInterval) ⁻¹' f.chosenSection) := by
  rintro ⟨x₁, hd₁⟩ ⟨y₁, rfl⟩ ⟨x₂, hd₂⟩ ⟨y₂, rfl⟩ heq
  have hy₁ : f.toContinuousMap ⟨f.chosenPreimage y₁, hd₁⟩ = y₁.1 :=
    f.apply_chosenPreimage y₁ hd₁
  have hy₂ : f.toContinuousMap ⟨f.chosenPreimage y₂, hd₂⟩ = y₂.1 :=
    f.apply_chosenPreimage y₂ hd₂
  have hy_eq : y₁ = y₂ := Subtype.ext (hy₁.symm.trans (heq.trans hy₂))
  subst hy_eq
  rfl

/-- Two elements of `f.chosenSection` with equal `f`-values are equal. -/
theorem eq_of_mem_chosenSection_of_apply_eq {f : CocountableIntervalMap} {x₁ x₂ : unitInterval}
    (hx₁ : x₁ ∈ f.chosenSection) (hx₂ : x₂ ∈ f.chosenSection)
    (hd₁ : x₁ ∈ f.dom) (hd₂ : x₂ ∈ f.dom) (heq : f.apply x₁ hd₁ = f.apply x₂ hd₂) :
    x₁ = x₂ :=
  congrArg Subtype.val (f.chosenSection_injOn hx₁ hx₂ heq)

/-- `f` maps `C(f)` surjectively onto `f[S(f)]`. -/
theorem chosenSection_surjOn (f : CocountableIntervalMap) :
    SurjOn f.toContinuousMap (((↑) : f.dom → unitInterval) ⁻¹' f.chosenSection) f.imageS := by
  intro y hy
  refine ⟨⟨f.chosenPreimage ⟨y, hy⟩, f.chosenPreimage_mem_dom ⟨y, hy⟩⟩,
    f.chosenPreimage_mem_chosenSection ⟨y, hy⟩, ?_⟩
  exact f.apply_chosenPreimage ⟨y, hy⟩ (f.chosenPreimage_mem_dom ⟨y, hy⟩)

/-- `f` restricts to a bijection from `C(f)` onto `f[S(f)]`. -/
theorem chosenSection_bijOn (f : CocountableIntervalMap) :
    BijOn f.toContinuousMap (((↑) : f.dom → unitInterval) ⁻¹' f.chosenSection) f.imageS :=
  ⟨f.chosenSection_mapsTo, f.chosenSection_injOn, f.chosenSection_surjOn⟩

@[simp, grind =]
theorem image_chosenSection (f : CocountableIntervalMap) :
    f.image f.chosenSection = f.imageS := by
  ext y
  refine ⟨fun ⟨x, hx, hdom, hy⟩ ↦ hy ▸ f.apply_mem_imageS_of_mem_chosenSection hx hdom,
    fun hy ↦ ⟨f.chosenPreimage ⟨y, hy⟩, f.chosenPreimage_mem_chosenSection ⟨y, hy⟩,
      f.chosenPreimage_mem_dom ⟨y, hy⟩,
      f.apply_chosenPreimage ⟨y, hy⟩ (f.chosenPreimage_mem_dom ⟨y, hy⟩)⟩⟩

/-- Canonical bijection `C(f) ≃ f[S(f)]` induced by `f` and `chosenPreimage`. -/
noncomputable def chosenSectionEquivImageS (f : CocountableIntervalMap) :
    f.chosenSection ≃ f.imageS where
  toFun x := ⟨f.apply x.1 (f.chosenSection_subset_dom x.2),
    f.apply_mem_imageS_of_mem_chosenSection x.2 (f.chosenSection_subset_dom x.2)⟩
  invFun y := ⟨f.chosenPreimage y, f.chosenPreimage_mem_chosenSection y⟩
  left_inv x := Subtype.ext <|
    f.eq_of_mem_chosenSection_of_apply_eq
      (f.chosenPreimage_mem_chosenSection _) x.2
      (f.chosenPreimage_mem_dom _) (f.chosenSection_subset_dom x.2)
      (f.apply_chosenPreimage _ (f.chosenPreimage_mem_dom _))
  right_inv y := Subtype.ext <|
    f.apply_chosenPreimage y (f.chosenSection_subset_dom (f.chosenPreimage_mem_chosenSection y))

@[simp, grind =]
lemma coe_chosenSectionEquivImageS_apply (f : CocountableIntervalMap) (x : f.chosenSection) :
    (f.chosenSectionEquivImageS x : unitInterval) =
      f.apply x.1 (f.chosenSection_subset_dom x.2) := by
  rfl

@[simp, grind =]
lemma coe_chosenSectionEquivImageS_symm_apply (f : CocountableIntervalMap) (y : f.imageS) :
    (f.chosenSectionEquivImageS.symm y : unitInterval) = f.chosenPreimage y := by
  rfl

/-- The chosen section `C(f)` and moved-point image `f[S(f)]` have the same cardinality. -/
@[simp, grind =]
theorem card_chosenSection_eq_card_imageS (f : CocountableIntervalMap) :
    #f.chosenSection = #f.imageS :=
  Cardinal.mk_congr f.chosenSectionEquivImageS

/-- Injectivity of `f` on `C(f)` preserves cardinality on every subset `T ⊆ C(f)`. -/
theorem card_image_eq_of_subset_chosenSection {f : CocountableIntervalMap} {T : Set unitInterval}
    (hT : T ⊆ f.chosenSection) : #(f.image T) = #T := by
  refine Cardinal.mk_congr ⟨fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩,
    fun x ↦ ⟨f.apply x.1 (f.chosenSection_subset_dom (hT x.2)),
      ⟨x.1, x.2, f.chosenSection_subset_dom (hT x.2), rfl⟩⟩, ?_, ?_⟩
  · intro y
    exact Subtype.ext y.2.choose_spec.2.choose_spec
  · intro x
    apply Subtype.ext
    let y : f.image T := ⟨f.apply x.1 (f.chosenSection_subset_dom (hT x.2)),
      ⟨x.1, x.2, f.chosenSection_subset_dom (hT x.2), rfl⟩⟩
    exact f.eq_of_mem_chosenSection_of_apply_eq
      (hT y.2.choose_spec.1) (hT x.2)
      y.2.choose_spec.2.choose (f.chosenSection_subset_dom (hT x.2))
      y.2.choose_spec.2.choose_spec

/-- When `#f.imageS = 𝔠` and `#P < 𝔠`, there exists `a ∈ f.chosenSection \ P` such that
`f(a) ∉ P` and `f(a) ≠ a`. -/
theorem exists_mem_chosenSection_notMem_and_apply_notMem {f : CocountableIntervalMap}
    (hcard : #f.imageS = 𝔠) {P : Set unitInterval} (hP : #P < 𝔠) :
    ∃ a ∈ f.chosenSection, a ∉ P ∧
      ∀ ha : a ∈ f.dom, f.apply a ha ∉ P ∧ f.apply a ha ≠ a := by
  let badDom : Set f.chosenSection := {x : f.chosenSection | x.1 ∈ P}
  let badImg : Set f.chosenSection :=
    {x : f.chosenSection | (f.chosenSectionEquivImageS x : unitInterval) ∈ P}
  have hbadDom_le : #badDom ≤ #P := by
    refine Cardinal.mk_le_of_injective (f := fun x : badDom ↦ (⟨x.1.1, x.2⟩ : P)) ?_
    intro x₁ x₂ h
    have hval : x₁.1.1 = x₂.1.1 := congrArg (Subtype.val : P → unitInterval) h
    exact Subtype.ext (Subtype.ext hval)
  have hbadImg_le : #badImg ≤ #P := by
    refine Cardinal.mk_le_of_injective
      (f := fun x : badImg ↦ (⟨(f.chosenSectionEquivImageS x.1 : unitInterval), x.2⟩ : P)) ?_
    intro x₁ x₂ h
    have hval : (f.chosenSectionEquivImageS x₁.1 : unitInterval) =
        (f.chosenSectionEquivImageS x₂.1 : unitInterval) :=
      congrArg (Subtype.val : P → unitInterval) h
    exact Subtype.ext (f.chosenSectionEquivImageS.injective (Subtype.ext hval))
  have hbad_lt : #(badDom ∪ badImg : Set f.chosenSection) < 𝔠 :=
    (Cardinal.mk_union_le badDom badImg).trans_lt <|
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (hbadDom_le.trans_lt hP) (hbadImg_le.trans_lt hP)
  have huniv_card : #(univ : Set f.chosenSection) = 𝔠 := by
    rw [Cardinal.mk_univ, f.card_chosenSection_eq_card_imageS, hcard]
  have hne : ((univ : Set f.chosenSection) \ (badDom ∪ badImg)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hsub : (univ : Set f.chosenSection) ⊆ badDom ∪ badImg := sdiff_eq_empty.mp hemp
    exact not_lt_of_ge (huniv_card ▸ Cardinal.mk_le_mk_of_subset hsub) hbad_lt
  obtain ⟨⟨a, haC⟩, -, haNot⟩ := hne
  rw [mem_union, not_or] at haNot
  exact ⟨a, haC, haNot.1, fun ha ↦ ⟨haNot.2, f.chosenSection_apply_ne_self haC ha⟩⟩

end CocountableIntervalMap

/-! ### 2. Cardinality bound `#CocountableIntervalMap ≤ 𝔠` -/

private lemma card_cocountableSubsets_unitInterval_le_continuum :
    #{D : Set unitInterval // Dᶜ.Countable} ≤ 𝔠 := by
  let encode : Option (ℕ → unitInterval) → {D : Set unitInterval // Dᶜ.Countable}
    | none => ⟨univ, by simp⟩
    | some u => ⟨(Set.range u)ᶜ, by simpa using countable_range u⟩
  have hsurj : Surjective encode := by
    rintro ⟨D, hDc⟩
    rcases Dᶜ.eq_empty_or_nonempty with hemp | hne
    · refine ⟨none, Subtype.ext ?_⟩
      simpa [encode] using (compl_empty_iff.mp hemp).symm
    · obtain ⟨g, hg⟩ := (Set.countable_iff_exists_surjective hne).mp hDc
      refine ⟨some (Subtype.val ∘ g), Subtype.ext ?_⟩
      have hrange : Set.range (Subtype.val ∘ g) = Dᶜ := by
        rw [range_comp, hg.range_eq]
        exact Subtype.coe_image_univ Dᶜ
      simp [encode, hrange]
  calc
    #{D : Set unitInterval // Dᶜ.Countable}
      ≤ #(Option (ℕ → unitInterval)) := Cardinal.mk_le_of_surjective hsurj
    _ = #(ℕ → unitInterval) + 1 := by simp
    _ = 𝔠 ^ ℵ₀ + 1 := by
        rw [Cardinal.mk_arrow, Cardinal.mk_unitInterval, Cardinal.mk_nat]
        simp
    _ = 𝔠 + 1 := by rw [Cardinal.continuum_power_aleph0]
    _ = 𝔠 := Cardinal.add_one_of_aleph0_le Cardinal.aleph0_le_continuum

private lemma card_continuousMap_unitInterval_le_continuum (X : Type) [TopologicalSpace X]
    [SeparableSpace X] : #C(X, unitInterval) ≤ 𝔠 := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hinj : Injective (fun _ : C(X, unitInterval) ↦ ()) :=
      fun f g _ ↦ ContinuousMap.ext fun x ↦ (hEmpty.false x).elim
    calc
      #C(X, unitInterval) ≤ #Unit := Cardinal.mk_le_of_injective hinj
      _ = 1 := Cardinal.mk_unit
      _ ≤ 𝔠 := Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum
  · let φ : C(X, unitInterval) → (ℕ → unitInterval) :=
      fun g ↦ g ∘ denseSeq X
    have hφ : Injective φ := fun g₁ g₂ h ↦
      ContinuousMap.ext fun x ↦
        congrFun ((denseRange_denseSeq X).equalizer g₁.continuous g₂.continuous h) x
    calc
      #C(X, unitInterval) ≤ #(ℕ → unitInterval) := Cardinal.mk_le_of_injective hφ
      _ = 𝔠 ^ ℵ₀ := by
          rw [Cardinal.mk_arrow, Cardinal.mk_unitInterval, Cardinal.mk_nat]
          simp
      _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- The family $\mathcal{F}$ of continuous maps on co-countable subsets of $[0, 1]$ has cardinality
at most the continuum $\mathfrak{c}$. -/
theorem card_cocountableIntervalMap_le_continuum : #CocountableIntervalMap ≤ 𝔠 := by
  let ι := {D : Set unitInterval // Dᶜ.Countable}
  let ψ : CocountableIntervalMap → Σ D : ι, C(D.1, unitInterval) :=
    fun f ↦ ⟨⟨f.dom, f.compl_countable⟩, f.toContinuousMap⟩
  have hψ : Injective ψ := by
    rintro ⟨d₁, hc₁, g₁⟩ ⟨d₂, hc₂, g₂⟩ h
    have hd : d₁ = d₂ := congrArg (fun p ↦ p.1.1) h
    subst hd
    have hg : g₁ = g₂ := eq_of_heq (Sigma.ext_iff.mp h).2
    subst hg
    rfl
  calc
    #CocountableIntervalMap
      ≤ #(Σ D : ι, C(D.1, unitInterval)) := Cardinal.mk_le_of_injective hψ
    _ = Cardinal.sum (fun D : ι ↦ #C(D.1, unitInterval)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ι ↦ 𝔠) :=
        Cardinal.sum_le_sum _ _ fun D ↦ card_continuousMap_unitInterval_le_continuum D.1
    _ = #ι * 𝔠 := Cardinal.sum_const' ι 𝔠
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' card_cocountableSubsets_unitInterval_le_continuum le_rfl
    _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum

/-- The family $\mathcal{F}$ of continuous maps on co-countable subsets of $[0, 1]$ has exact
cardinality $\mathfrak{c}$. -/
@[simp, grind =]
theorem card_cocountableIntervalMap : #CocountableIntervalMap = 𝔠 := by
  refine le_antisymm card_cocountableIntervalMap_le_continuum ?_
  let cMap : unitInterval → CocountableIntervalMap :=
    fun c ↦ ⟨univ, by simp, ContinuousMap.const univ c⟩
  have hc_inj : Injective cMap := fun c₁ c₂ h ↦ by
    have h0 := (CocountableIntervalMap.ext_iff.mp h).2 0 (mem_univ 0) (mem_univ 0)
    simpa [cMap] using h0
  simpa [Cardinal.mk_unitInterval] using Cardinal.mk_le_of_injective hc_inj

/-! ### 3. Kuratowski $G_\delta$-extension from a Bernstein subset of `[0, 1]` -/

/-- **Kuratowski $G_\delta$-Extension on Bernstein Subsets of `[0, 1]`**: any continuous map
`g : C(A, unitInterval)` defined on a Bernstein subset `A ⊆ unitInterval` extends to an element
`f : CocountableIntervalMap` with `A ⊆ f.dom`. -/
theorem exists_cocountableIntervalMap_of_isBernsteinSet
    {A : Set unitInterval} (hA : IsBernsteinSet A) (g : C(A, unitInterval)) :
    ∃ f : CocountableIntervalMap, A ⊆ f.dom ∧
      ∀ (a : unitInterval) (ha : a ∈ A) (hdom : a ∈ f.dom), f.apply a hdom = g ⟨a, ha⟩ := by
  obtain ⟨G, hAG, F, hG, _, hFc, hFeq⟩ :=
    g.continuous.exists_isGδ_subtype_extension isClosed_closure.isGδ
  obtain ⟨U, hUo, hGU⟩ := hG.eq_iInter_nat
  have hGc : Gᶜ.Countable := by
    have hcompl : Gᶜ = ⋃ n, (U n)ᶜ := by rw [hGU, compl_iInter]
    rw [hcompl]
    refine countable_iUnion fun n ↦ hA.countable_of_isClosed_of_disjoint (hUo n).isClosed_compl ?_
    rw [Set.disjoint_left]
    intro x hxUnc hxA
    have hxG : x ∈ ⋂ m, U m := hGU ▸ hAG hxA
    exact hxUnc (mem_iInter.mp hxG n)
  exact ⟨⟨G, hGc, ⟨F, hFc⟩⟩, hAG, fun a ha _ ↦ hFeq ⟨a, ha⟩⟩

/-! ### 4. Concrete nontrivial elements of `CocountableIntervalMap` -/

namespace CocountableIntervalMap

/-- The identity map $x \mapsto x$ on the full interval $[0, 1]$ as a
`CocountableIntervalMap`. -/
def id : CocountableIntervalMap where
  dom := univ
  compl_countable := by simp
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩

/-- Definitional unfolding of `CocountableIntervalMap.id`. -/
lemma id_def :
    id = ⟨univ, by simp, ⟨Subtype.val, continuous_subtype_val⟩⟩ := by
  rfl

@[simp, grind =]
lemma dom_id : id.dom = univ := by
  rfl

/-- Every element of `unitInterval` belongs to `id.dom`. -/
lemma mem_dom_id (x : unitInterval) : x ∈ id.dom :=
  mem_univ x

@[simp, grind =]
lemma apply_id (x : unitInterval) (hx : x ∈ id.dom) : id.apply x hx = x := by
  rfl

/-- Every point of `[0, 1]` is fixed by `CocountableIntervalMap.id`: `id.E = Set.univ`. -/
@[simp, grind =]
theorem E_id : id.E = univ := by
  ext x
  exact ⟨fun _ ↦ mem_univ x, fun _ ↦ ⟨mem_dom_id x, rfl⟩⟩

/-- No point of `[0, 1]` is moved by `CocountableIntervalMap.id`: `id.S = ∅`. -/
@[simp, grind =]
theorem S_id : id.S = ∅ := by
  ext x
  exact ⟨fun ⟨_, hne⟩ ↦ hne rfl, False.elim⟩

@[simp, grind =]
theorem imageS_id : id.imageS = ∅ := by
  rw [← id.image_S, S_id]
  ext y
  simp

@[simp, grind =]
theorem chosenSection_id : id.chosenSection = ∅ :=
  subset_empty_iff.mp (S_id ▸ id.chosenSection_subset_S)

/-- The order-reversing involution $x \mapsto 1 - x$ (`unitInterval.symm`) on `[0, 1]` as a
`CocountableIntervalMap`. -/
def symm : CocountableIntervalMap where
  dom := univ
  compl_countable := by simp
  toContinuousMap := ⟨fun x ↦ unitInterval.symm x.1,
    unitInterval.continuous_symm.comp continuous_subtype_val⟩

/-- Definitional unfolding of `CocountableIntervalMap.symm`. -/
lemma symm_def :
    symm = ⟨univ, by simp, ⟨fun x ↦ unitInterval.symm x.1,
      unitInterval.continuous_symm.comp continuous_subtype_val⟩⟩ := by
  rfl

@[simp, grind =]
lemma dom_symm : symm.dom = univ := by
  rfl

/-- Every element of `unitInterval` belongs to `symm.dom`. -/
lemma mem_dom_symm (x : unitInterval) : x ∈ symm.dom :=
  mem_univ x

@[simp, grind =]
lemma apply_symm (x : unitInterval) (hx : x ∈ symm.dom) :
    symm.apply x hx = unitInterval.symm x := by
  rfl

/-- The midpoint `1 / 2 ∈ unitInterval`, the unique fixed point of `x ↦ 1 - x`. -/
noncomputable def midpoint : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `CocountableIntervalMap.midpoint`. -/
lemma midpoint_def : midpoint = ⟨1 / 2, by norm_num⟩ := by
  rfl

@[simp, grind =]
lemma coe_midpoint : (midpoint : ℝ) = 1 / 2 := by
  rfl

/-- The fixed-point locus of `x ↦ 1 - x` on `[0, 1]` is `{1 / 2}`. -/
@[simp, grind =]
theorem E_symm : symm.E = {midpoint} := by
  ext x
  rw [symm.mem_E_iff_of_mem_dom (mem_dom_symm x), apply_symm, mem_singleton_iff, Subtype.ext_iff,
    Subtype.ext_iff, unitInterval.coe_symm_eq, coe_midpoint]
  constructor <;> intro h <;> linarith

/-- The moved-point locus of `x ↦ 1 - x` on `[0, 1]` is `[0, 1] \ {1 / 2}`. -/
@[simp, grind =]
theorem S_symm : symm.S = {midpoint}ᶜ := by
  rw [symm.S_eq_dom_diff_E, dom_symm, E_symm, compl_eq_univ_sdiff]

/-- The moved-point image `symm.imageS` of `x ↦ 1 - x` on `[0, 1]` is `[0, 1] \ {1 / 2}`. -/
@[simp, grind =]
theorem imageS_symm : symm.imageS = {midpoint}ᶜ := by
  ext y
  rw [mem_imageS_iff, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨unitInterval.symm y, mem_dom_symm _, ?_, unitInterval.symm_symm y⟩⟩
  · rintro ⟨x, hx, hne, rfl⟩ hmid
    rw [apply_symm] at hmid hne
    apply hne
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    have hval : 1 - (x : ℝ) = 1 / 2 := congrArg Subtype.val hmid
    linarith
  · rw [apply_symm, unitInterval.symm_symm]
    intro heq
    apply hy
    apply Subtype.ext
    rw [coe_midpoint]
    have hval : (y : ℝ) = 1 - (y : ℝ) := congrArg Subtype.val heq
    linarith

/-- The moved-point image of `x ↦ 1 - x` is uncountable. -/
theorem not_countable_imageS_symm : ¬ symm.imageS.Countable := by
  intro hcnt
  have huniv : (univ : Set unitInterval).Countable := by
    have heq : (univ : Set unitInterval) = symm.imageS ∪ {midpoint} := by
      rw [imageS_symm, compl_union_self]
    rw [heq]
    exact hcnt.union (countable_singleton midpoint)
  have hle : #unitInterval ≤ ℵ₀ := by
    simpa using huniv.le_aleph0
  rw [Cardinal.mk_unitInterval] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- The moved-point image of `x ↦ 1 - x` on `[0, 1]` has cardinality continuum `𝔠`. -/
theorem card_imageS_symm : #symm.imageS = 𝔠 :=
  (symm.mk_imageS_eq_continuum_iff).mpr not_countable_imageS_symm

/-- The chosen section of `x ↦ 1 - x` on `[0, 1]` has cardinality continuum `𝔠`. -/
theorem card_chosenSection_symm : #symm.chosenSection = 𝔠 := by
  rw [symm.card_chosenSection_eq_card_imageS, card_imageS_symm]

/-- `CocountableIntervalMap` is nontrivial, witnessed by `symm ≠ id`. -/
instance instNontrivial : Nontrivial CocountableIntervalMap := by
  refine ⟨⟨symm, id, fun h ↦ ?_⟩⟩
  have h0 := (CocountableIntervalMap.ext_iff.mp h).2 0 (mem_dom_symm 0) (mem_dom_id 0)
  rw [apply_symm, apply_id, unitInterval.symm_zero] at h0
  have hval : (1 : ℝ) = 0 := congrArg Subtype.val h0
  norm_num at hval

end CocountableIntervalMap

end Papers.arxiv_2303_08491

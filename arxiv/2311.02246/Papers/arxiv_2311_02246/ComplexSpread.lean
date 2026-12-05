module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Intersection theorems
   for uniform subfamilies of hereditary families", arXiv:2311.02246,
   https://arxiv.org/abs/2311.02246. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import Mathlib.Order.Preorder.Finite

/-!
# Spread Properties and Restriction Bounds for Uniform Layers of Hereditary Families

This module formalizes under standard Lean axioms the set-family restriction operations,
hereditary complexes of bounded-below facet rank, local LYM spread bounds for uniform slices of
hereditary complexes, nontrivial core star-union bounds, the baseline large-rank $t$-intersecting
extremal theorem, and iterated restriction cardinality lower bounds.

Specifically, we establish:
1. **Uniform slices, avoidance, and $(X, Y)$-restrictions**: `uniformLayer`, `avoidAt`, and
   `restrictAt`, together with link/avoidance decompositions, `r`-spreadness preservation under
   avoidance and restriction, and cross-intersection of restricted subfamilies of a
   $t$-intersecting family.
2. **Hereditary families of rank at least $n$**: `IsHereditaryRankGe`, equivalence with extension
   of every face to a face of size at least $n$, and rank behavior under links, avoidance, and
   $(X, Y)$-restrictions.
3. **Spreadness of uniform layers**: bipartite double-counting degree bound
   `n * |(𝒞^{(k)})[{x}]| ≤ k * |𝒞^{(k)}|`, iterated link-star decay, reciprocal `(n / k)`-spreadness
   of links, and weak `(n / k, t)`-spreadness of `uniformLayer 𝒞 k`.
4. **Nontrivial $t$-intersecting core bounds and baseline extremal theorem**: star-union bounds
   for nontrivially $t$-intersecting core families (`starUnion_le_of_nontrivially_tIntersecting`)
   and star rigidity of maximum $t$-intersecting subfamilies when $n \ge 2^{18} k^2 \log_2 k$
   (`thmnew1`).
5. **Restriction size lower bounds and boundary counterexamples**: repaired iterated restriction
   lower bound `card_restrictAt_uniformLayer_ge` under $k + s \le n$ and $s + t < n$, alongside
   concrete counterexamples when $s$ is unbounded (`exists_counterexample_lem4_unbounded_s`) or
   when the complex is empty on a ground set smaller than $t$
   (`exists_counterexample_empty_complex_lt_t`).

## Main declarations

- `Papers.arxiv_2311_02246.uniformLayer`, `Papers.arxiv_2311_02246.avoidAt`,
  `Papers.arxiv_2311_02246.restrictAt`,
  `Papers.arxiv_2311_02246.crossIntersecting_restrictAt`,
  `Papers.arxiv_2311_02246.isRSpread_avoidAt`,
  `Papers.arxiv_2311_02246.isRSpread_restrictAt`
- `Papers.arxiv_2311_02246.IsHereditaryRankGe`,
  `Papers.arxiv_2311_02246.isHereditaryRankGe_iff_forall_exists_superset`,
  `Papers.arxiv_2311_02246.IsHereditaryRankGe.linkAt`,
  `Papers.arxiv_2311_02246.IsHereditaryRankGe.avoidAt`,
  `Papers.arxiv_2311_02246.IsHereditaryRankGe.restrictAt`,
  `Papers.arxiv_2311_02246.isHereditaryRankGe_powerset`,
  `Papers.arxiv_2311_02246.exists_isHereditaryRankGe_and_not_fin_four`
- `Papers.arxiv_2311_02246.mul_card_starAt_singleton_uniformLayer_le`,
  `Papers.arxiv_2311_02246.card_starAt_singleton_uniformLayer_le`,
  `Papers.arxiv_2311_02246.card_starAt_linkAt_uniformLayer_le`,
  `Papers.arxiv_2311_02246.isRSpread_linkAt_uniformLayer`,
  `Papers.arxiv_2311_02246.isRSpread_uniformLayer`,
  `Papers.arxiv_2311_02246.isWeaklySpread_uniformLayer`
- `Papers.arxiv_2311_02246.starUnion_le_of_nontrivially_tIntersecting_twenty_four`,
  `Papers.arxiv_2311_02246.starUnion_le_of_nontrivially_tIntersecting`,
  `Papers.arxiv_2311_02246.starUnion_le_of_nontrivially_tIntersecting_of_le_card`,
  `Papers.arxiv_2311_02246.card_le_half_starAt_of_nontrivially_tIntersecting`,
  `Papers.arxiv_2311_02246.thmnew1`
- `Papers.arxiv_2311_02246.card_restrictAt_uniformLayer_ge`,
  `Papers.arxiv_2311_02246.exists_counterexample_lem4_unbounded_s`,
  `Papers.arxiv_2311_02246.exists_counterexample_empty_complex_lt_t`

## Source correspondence

From `main.tex` (`arXiv:2311.02246v1`):
- Section 1 notation (lines 60–76): `uniformLayer`, `avoidAt`, `restrictAt`, `IsHereditaryRankGe`,
  together with `Finset.starAt`, `Finset.linkAt`, and `Finset.starUnion`.
- Section 3, `\label{lemspread}` (lines 150–166): `mul_card_starAt_singleton_uniformLayer_le`,
  `card_starAt_singleton_uniformLayer_le`, `card_starAt_linkAt_uniformLayer_le`,
  `isRSpread_linkAt_uniformLayer`, `isRSpread_uniformLayer`, `isWeaklySpread_uniformLayer`.
- Section 3, `\label{thmapproxtrivial}` (lines 172–176):
  `starUnion_le_of_nontrivially_tIntersecting_twenty_four`,
  `starUnion_le_of_nontrivially_tIntersecting`,
  `starUnion_le_of_nontrivially_tIntersecting_of_le_card`.
- Section 3, `\label{thmnew1}` (lines 178–183):
  `card_le_half_starAt_of_nontrivially_tIntersecting`, `thmnew1`.
- Section 3, `\label{lem4}` (lines 185–196): `card_restrictAt_uniformLayer_ge`,
  `exists_counterexample_lem4_unbounded_s`.

## Formalization Notes

1. In `\label{lem4}` (`main.tex` lines 185–196), the proof applies the uniform-layer spread bound
   to $\mathcal{C}(T, F \cup T_{i-1})$ of rank at least $n - s - t$ and uniformity $k - t$, which
   requires $k + s \le n$ and $s + t < n$ (fulfilled in all applications in Section 3). Without
   these bounds, e.g. for $n = 3, s = 3, k = 2, t = 1$ on the full simplex $2^{[3]}$, the
   denominator $n - s - t = -1$ is nonzero while $|\mathcal{C}^{(2)}(T, F \cup T)| = 0 < 16$
   (`exists_counterexample_lem4_unbounded_s`).
2. Under the definition that all maximal faces of $\mathcal{C}$ have size at least $n$, the empty
   family $\mathcal{C} = \emptyset$ vacuously satisfies the maximal-face condition for any $n$; if
   additionally $N < t$, no $t$-element subset $T \subseteq [N]$ exists
   (`exists_counterexample_empty_complex_lt_t`). Requiring $\mathcal{C}$ to be nonempty ensures
   $t \le k \le n \le N$.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2311_02246

/-! ### 1. Set-family operations: uniform layers, avoidance, and restrictions -/

section UniformLayer
variable {α : Type*}

/-- The `k`-uniform layer `𝒜^{(k)} = {F ∈ 𝒜 | |F| = k}` of a finite set family `𝒜`. -/
def uniformLayer (𝒜 : Finset (Finset α)) (k : ℕ) : Finset (Finset α) :=
  𝒜.filter (fun F ↦ #F = k)

/-- Definitional unfolding of `uniformLayer`. -/
theorem uniformLayer_def (𝒜 : Finset (Finset α)) (k : ℕ) :
    uniformLayer 𝒜 k = 𝒜.filter (fun F ↦ #F = k) := rfl

@[simp, grind =]
theorem mem_uniformLayer {𝒜 : Finset (Finset α)} {k : ℕ} {F : Finset α} :
    F ∈ uniformLayer 𝒜 k ↔ F ∈ 𝒜 ∧ #F = k :=
  Finset.mem_filter

/-- Every `k`-uniform layer of `𝒜` is a subfamily of `𝒜`. -/
theorem uniformLayer_subset (𝒜 : Finset (Finset α)) (k : ℕ) : uniformLayer 𝒜 k ⊆ 𝒜 :=
  Finset.filter_subset _ 𝒜

/-- Every member of `uniformLayer 𝒜 k` has cardinality `k`. -/
theorem sized_uniformLayer (𝒜 : Finset (Finset α)) (k : ℕ) :
    (uniformLayer 𝒜 k : Set (Finset α)).Sized k :=
  fun _F hF ↦ (mem_uniformLayer.mp hF).2

@[simp]
theorem uniformLayer_empty (k : ℕ) : uniformLayer (∅ : Finset (Finset α)) k = ∅ := by
  ext F; simp

/-- Monotonicity of `uniformLayer` with respect to family inclusion. -/
theorem uniformLayer_mono {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) (k : ℕ) :
    uniformLayer 𝒜 k ⊆ uniformLayer ℬ k :=
  fun _F hF ↦ mem_uniformLayer.mpr ⟨h (mem_uniformLayer.mp hF).1, (mem_uniformLayer.mp hF).2⟩

end UniformLayer

section UniformLayerDecidable
variable {α : Type*} [DecidableEq α]

/-- For `#B ≤ k`, taking the link at `B` commutes with `uniformLayer`, shifting uniformity from `k`
to `k - #B`. -/
theorem linkAt_uniformLayer (𝒜 : Finset (Finset α)) {B : Finset α} {k : ℕ} (hBk : #B ≤ k) :
    (uniformLayer 𝒜 k).linkAt B = uniformLayer (𝒜.linkAt B) (k - #B) := by
  ext P
  simp only [Finset.mem_linkAt, mem_uniformLayer]
  refine ⟨fun ⟨hd, hm, hc⟩ ↦ ⟨⟨hd, hm⟩, ?_⟩, fun ⟨⟨hd, hm⟩, hc⟩ ↦ ⟨hd, hm, ?_⟩⟩
  · rw [Finset.card_union_of_disjoint hd] at hc; omega
  · rw [Finset.card_union_of_disjoint hd]; omega

/-- When `k < #B`, the link of `uniformLayer 𝒜 k` at `B` is empty. -/
theorem linkAt_uniformLayer_of_lt (𝒜 : Finset (Finset α)) {B : Finset α} {k : ℕ} (hkB : k < #B) :
    (uniformLayer 𝒜 k).linkAt B = ∅ := by
  ext P
  simp only [Finset.mem_linkAt, mem_uniformLayer, Finset.notMem_empty, iff_false, not_and]
  intro hd _ hc
  rw [Finset.card_union_of_disjoint hd] at hc
  omega

/-- When `k < #B`, the star of `uniformLayer 𝒜 k` at `B` is empty. -/
theorem starAt_uniformLayer_of_lt (𝒜 : Finset (Finset α)) {B : Finset α} {k : ℕ} (hkB : k < #B) :
    (uniformLayer 𝒜 k).starAt B = ∅ := by
  ext F
  simp only [Finset.mem_starAt, mem_uniformLayer, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨_, rfl⟩ hBF
  exact absurd (Finset.card_le_card hBF) (not_le_of_gt hkB)

/-- The star and link of `uniformLayer 𝒜 k` at `B` have equal cardinality. -/
theorem card_starAt_uniformLayer_eq_card_linkAt (𝒜 : Finset (Finset α)) (k : ℕ) (B : Finset α) :
    #((uniformLayer 𝒜 k).starAt B) = #((uniformLayer 𝒜 k).linkAt B) :=
  (Finset.card_linkAt (uniformLayer 𝒜 k) B).symm

end UniformLayerDecidable

section AvoidAndRestrict
variable {α : Type*} [DecidableEq α]

/-- The avoidance subfamily `𝒜(\bar B) = {F ∈ 𝒜 | Disjoint F B}` consisting of all members of `𝒜`
disjoint from `B`. -/
def avoidAt (𝒜 : Finset (Finset α)) (B : Finset α) : Finset (Finset α) :=
  𝒜.filter (fun F ↦ Disjoint F B)

/-- Definitional unfolding of `avoidAt`. -/
theorem avoidAt_def (𝒜 : Finset (Finset α)) (B : Finset α) :
    avoidAt 𝒜 B = 𝒜.filter (fun F ↦ Disjoint F B) := rfl

@[simp, grind =]
theorem mem_avoidAt {𝒜 : Finset (Finset α)} {B F : Finset α} :
    F ∈ avoidAt 𝒜 B ↔ F ∈ 𝒜 ∧ Disjoint F B :=
  Finset.mem_filter

@[simp]
theorem avoidAt_empty (𝒜 : Finset (Finset α)) : avoidAt 𝒜 ∅ = 𝒜 := by
  ext F; simp

@[simp]
theorem empty_avoidAt (B : Finset α) : avoidAt (∅ : Finset (Finset α)) B = ∅ := by
  ext F; simp

/-- Every avoidance subfamily of `𝒜` is contained in `𝒜`. -/
theorem avoidAt_subset (𝒜 : Finset (Finset α)) (B : Finset α) : avoidAt 𝒜 B ⊆ 𝒜 :=
  Finset.filter_subset _ 𝒜

/-- Left monotonicity of `avoidAt` in the ambient family. -/
theorem avoidAt_mono_left {𝒜₁ 𝒜₂ : Finset (Finset α)} (h : 𝒜₁ ⊆ 𝒜₂) (B : Finset α) :
    avoidAt 𝒜₁ B ⊆ avoidAt 𝒜₂ B :=
  fun _F hF ↦ mem_avoidAt.mpr ⟨h (mem_avoidAt.mp hF).1, (mem_avoidAt.mp hF).2⟩

/-- Right antitonicity of `avoidAt` in the forbidden set `B`. -/
theorem avoidAt_anti_right (𝒜 : Finset (Finset α)) {B₁ B₂ : Finset α} (h : B₁ ⊆ B₂) :
    avoidAt 𝒜 B₂ ⊆ avoidAt 𝒜 B₁ :=
  fun _F hF ↦ mem_avoidAt.mpr ⟨(mem_avoidAt.mp hF).1, (mem_avoidAt.mp hF).2.mono_right h⟩

/-- Avoiding `B₁ ∪ B₂` is equivalent to avoiding `B₁` and then avoiding `B₂`. -/
theorem avoidAt_union (𝒜 : Finset (Finset α)) (B₁ B₂ : Finset α) :
    avoidAt 𝒜 (B₁ ∪ B₂) = avoidAt (avoidAt 𝒜 B₁) B₂ := by
  ext F; simp [and_assoc]

/-- Avoiding `B` commutes with taking the `k`-uniform layer. -/
theorem avoidAt_uniformLayer (𝒜 : Finset (Finset α)) (k : ℕ) (B : Finset α) :
    avoidAt (uniformLayer 𝒜 k) B = uniformLayer (avoidAt 𝒜 B) k := by
  ext F; simp [and_right_comm]

/-- Partition identity `#(avoidAt 𝒜 {x}) + #(𝒜.starAt {x}) = #𝒜` for a singleton `{x}`. -/
theorem card_avoidAt_singleton_add_card_starAt (𝒜 : Finset (Finset α)) (x : α) :
    #(avoidAt 𝒜 {x}) + #(𝒜.starAt {x}) = #𝒜 := by
  have hsdiff : 𝒜 \ avoidAt 𝒜 {x} = 𝒜.starAt {x} := by
    ext F
    simp only [Finset.mem_sdiff, mem_avoidAt, Finset.disjoint_singleton_right, Finset.mem_starAt,
      Finset.singleton_subset_iff]
    tauto
  rw [← hsdiff, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (avoidAt_subset 𝒜 {x})

/-- Union bound on the number of sets in `𝒜` meeting `B`:
`#(𝒜 \ avoidAt 𝒜 B) ≤ ∑ x ∈ B, #(𝒜.starAt {x})`. -/
theorem card_sdiff_avoidAt_le_sum (𝒜 : Finset (Finset α)) (B : Finset α) :
    #(𝒜 \ avoidAt 𝒜 B) ≤ ∑ x ∈ B, #(𝒜.starAt {x}) := by
  have hsub : 𝒜 \ avoidAt 𝒜 B ⊆ B.biUnion (fun x ↦ 𝒜.starAt {x}) := fun F hF ↦ by
    obtain ⟨hF𝒜, hnot⟩ := Finset.mem_sdiff.mp hF
    have hnd : ¬ Disjoint F B := fun hd ↦ hnot (mem_avoidAt.mpr ⟨hF𝒜, hd⟩)
    obtain ⟨x, hxF, hxB⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_starAt.mpr ⟨hF𝒜, by simpa using hxF⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The restricted family `𝒜(X, Y) = {A \ X | A ∈ 𝒜, A ∩ Y = X}` consisting of sets in `𝒜` whose
intersection with `Y` equals `X`, with `X` removed. -/
def restrictAt (𝒜 : Finset (Finset α)) (X Y : Finset α) : Finset (Finset α) :=
  (𝒜.filter (fun A ↦ A ∩ Y = X)).image (· \ X)

/-- Definitional unfolding of `restrictAt`. -/
theorem restrictAt_def (𝒜 : Finset (Finset α)) (X Y : Finset α) :
    restrictAt 𝒜 X Y = (𝒜.filter (fun A ↦ A ∩ Y = X)).image (· \ X) := rfl

@[simp, grind =]
theorem mem_restrictAt {𝒜 : Finset (Finset α)} {X Y P : Finset α} (hXY : X ⊆ Y) :
    P ∈ restrictAt 𝒜 X Y ↔ Disjoint P Y ∧ P ∪ X ∈ 𝒜 := by
  rw [restrictAt_def, Finset.mem_image]
  refine ⟨?_, fun ⟨hdisj, hmem⟩ ↦ ?_⟩
  · rintro ⟨A, hAf, rfl⟩
    obtain ⟨hA𝒜, hAY⟩ := Finset.mem_filter.mp hAf
    have hXA : X ⊆ A := hAY ▸ Finset.inter_subset_left
    refine ⟨Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_, by rwa [Finset.sdiff_union_of_subset hXA]⟩
    obtain ⟨hzA, hzX⟩ := Finset.mem_sdiff.mp hz1
    exact hzX (hAY ▸ Finset.mem_inter.mpr ⟨hzA, hz2⟩)
  · refine ⟨P ∪ X, Finset.mem_filter.mpr ⟨hmem, ?_⟩,
      Finset.union_sdiff_cancel_right (hdisj.mono_right hXY)⟩
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
      Finset.empty_union, Finset.inter_eq_left.mpr hXY]

/-- Restricting `𝒜` at `(X, X)` coincides with the link `𝒜.linkAt X`. -/
@[simp]
theorem restrictAt_self_eq_linkAt (𝒜 : Finset (Finset α)) (X : Finset α) :
    restrictAt 𝒜 X X = 𝒜.linkAt X := by
  ext P; simp [mem_restrictAt Finset.Subset.rfl, Finset.mem_linkAt]

/-- For `X ⊆ Y`, `restrictAt 𝒜 X Y` equals `avoidAt (𝒜.linkAt X) Y`. -/
theorem restrictAt_eq_avoidAt_linkAt (𝒜 : Finset (Finset α)) {X Y : Finset α} (hXY : X ⊆ Y) :
    restrictAt 𝒜 X Y = avoidAt (𝒜.linkAt X) Y := by
  ext P
  simp only [mem_restrictAt hXY, mem_avoidAt, Finset.mem_linkAt]
  exact ⟨fun ⟨hPY, hmem⟩ ↦ ⟨⟨hPY.mono_right hXY, hmem⟩, hPY⟩,
    fun ⟨⟨_, hmem⟩, hPY⟩ ↦ ⟨hPY, hmem⟩⟩

/-- For `X ⊆ Y`, `restrictAt 𝒜 X Y` equals `avoidAt (𝒜.linkAt X) (Y \ X)`. -/
theorem restrictAt_eq_avoidAt_linkAt_sdiff (𝒜 : Finset (Finset α)) {X Y : Finset α} (hXY : X ⊆ Y) :
    restrictAt 𝒜 X Y = avoidAt (𝒜.linkAt X) (Y \ X) := by
  ext P
  simp only [mem_restrictAt hXY, mem_avoidAt, Finset.mem_linkAt]
  refine ⟨fun ⟨hPY, hmem⟩ ↦ ⟨⟨hPY.mono_right hXY, hmem⟩, hPY.mono_right Finset.sdiff_subset⟩,
    fun ⟨⟨hPX, hmem⟩, hPYX⟩ ↦ ⟨?_, hmem⟩⟩
  have hunion : X ∪ (Y \ X) = Y := Finset.union_sdiff_of_subset hXY
  rw [← hunion]
  exact Finset.disjoint_union_right.mpr ⟨hPX, hPYX⟩

/-- Left monotonicity of `restrictAt` in the ambient family. -/
theorem restrictAt_mono_left {𝒜₁ 𝒜₂ : Finset (Finset α)} (h : 𝒜₁ ⊆ 𝒜₂) (X Y : Finset α) :
    restrictAt 𝒜₁ X Y ⊆ restrictAt 𝒜₂ X Y :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

/-- For `X ⊆ Y`, `restrictAt` distributes over set difference in the family argument. -/
theorem restrictAt_sdiff (𝒜 ℬ : Finset (Finset α)) {X Y : Finset α} (hXY : X ⊆ Y) :
    restrictAt (𝒜 \ ℬ) X Y = restrictAt 𝒜 X Y \ restrictAt ℬ X Y := by
  ext P
  simp only [mem_restrictAt hXY, Finset.mem_sdiff]
  tauto

/-- Exact cardinality of `restrictAt 𝒜 X Y` as the number of `A ∈ 𝒜` with `A ∩ Y = X`. -/
theorem card_restrictAt (𝒜 : Finset (Finset α)) (X Y : Finset α) :
    #(restrictAt 𝒜 X Y) = #(𝒜.filter (fun A ↦ A ∩ Y = X)) := by
  rw [restrictAt_def]
  refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_
  have hX₁ : X ⊆ A₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)).2 ▸ Finset.inter_subset_left
  have hX₂ : X ⊆ A₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)).2 ▸ Finset.inter_subset_left
  rw [← Finset.sdiff_union_of_subset hX₁, ← Finset.sdiff_union_of_subset hX₂, hEq]

/-- Every restricted family `restrictAt 𝒜 X Y` has cardinality at most `#(𝒜.starAt X)`. -/
theorem card_restrictAt_le_card_starAt (𝒜 : Finset (Finset α)) (X Y : Finset α) :
    #(restrictAt 𝒜 X Y) ≤ #(𝒜.starAt X) := by
  rw [card_restrictAt]
  exact Finset.card_le_card fun A hA ↦
    Finset.mem_starAt.mpr ⟨(Finset.mem_filter.mp hA).1,
      (Finset.mem_filter.mp hA).2 ▸ Finset.inter_subset_left⟩

/-- Commutation of `restrictAt` with `uniformLayer` when `X ⊆ Y` and `#X ≤ k`. -/
theorem restrictAt_uniformLayer (𝒜 : Finset (Finset α)) {X Y : Finset α} {k : ℕ}
    (hXY : X ⊆ Y) (hXk : #X ≤ k) :
    restrictAt (uniformLayer 𝒜 k) X Y = uniformLayer (restrictAt 𝒜 X Y) (k - #X) := by
  rw [restrictAt_eq_avoidAt_linkAt _ hXY, linkAt_uniformLayer 𝒜 hXk, avoidAt_uniformLayer,
    ← restrictAt_eq_avoidAt_linkAt _ hXY]

/-- Every member of `restrictAt (uniformLayer 𝒜 k) X Y` has cardinality `k - #X` when `X ⊆ Y` and
`#X ≤ k`. -/
theorem sized_restrictAt_uniformLayer (𝒜 : Finset (Finset α)) {X Y : Finset α} {k : ℕ}
    (hXY : X ⊆ Y) (hXk : #X ≤ k) :
    (restrictAt (uniformLayer 𝒜 k) X Y : Set (Finset α)).Sized (k - #X) := by
  rw [restrictAt_uniformLayer 𝒜 hXY hXk]
  exact sized_uniformLayer _ _

/-- Inserting `y` into the right set `Y` (`X ⊆ Y`) avoids `{y}` in `restrictAt 𝒜 X Y`. -/
theorem restrictAt_insert_right (𝒜 : Finset (Finset α)) {X Y : Finset α} (y : α)
    (hXY : X ⊆ Y) :
    restrictAt 𝒜 X (insert y Y) = avoidAt (restrictAt 𝒜 X Y) {y} := by
  have hXY' : X ⊆ insert y Y := hXY.trans (Finset.subset_insert y Y)
  ext P
  simp only [mem_restrictAt hXY', mem_avoidAt, mem_restrictAt hXY, Finset.disjoint_insert_right,
    Finset.disjoint_singleton_right]
  tauto

/-- Cardinality step when inserting `y` into `Y` (`X ⊆ Y`):
`#(restrictAt 𝒜 X (insert y Y)) + #((restrictAt 𝒜 X Y).starAt {y}) = #(restrictAt 𝒜 X Y)`. -/
theorem card_restrictAt_insert_right_add_card_starAt (𝒜 : Finset (Finset α)) {X Y : Finset α}
    (y : α) (hXY : X ⊆ Y) :
    #(restrictAt 𝒜 X (insert y Y)) + #((restrictAt 𝒜 X Y).starAt {y}) = #(restrictAt 𝒜 X Y) := by
  rw [restrictAt_insert_right 𝒜 y hXY, card_avoidAt_singleton_add_card_starAt]

/-- If `ℱ` is `t`-intersecting, `ℱ₁ ⊆ ℱ`, `ℱ₂ ⊆ ℱ`, and `#(U ∩ T) < t`, then the restricted
families `restrictAt ℱ₁ U (T ∪ U)` and `restrictAt ℱ₂ T (T ∪ U)` are cross-intersecting (with no
disjointness requirement on `U` and `T`). -/
theorem crossIntersecting_restrictAt {t : ℕ} {ℱ ℱ₁ ℱ₂ : Finset (Finset α)} {U T : Finset α}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) (h₁ : ℱ₁ ⊆ ℱ) (h₂ : ℱ₂ ⊆ ℱ)
    (hUT : #(U ∩ T) < t) :
    Set.CrossIntersecting (restrictAt ℱ₁ U (T ∪ U) : Set (Finset α))
      (restrictAt ℱ₂ T (T ∪ U) : Set (Finset α)) := by
  intro P₁ hP₁ P₂ hP₂ hdisj
  obtain ⟨hP₁TU, hA₁⟩ := (mem_restrictAt Finset.subset_union_right).mp hP₁
  obtain ⟨hP₂TU, hA₂⟩ := (mem_restrictAt Finset.subset_union_left).mp hP₂
  have hP₁T : Disjoint P₁ T := hP₁TU.mono_right Finset.subset_union_left
  have hP₂U : Disjoint P₂ U := hP₂TU.mono_right Finset.subset_union_right
  have hinter : (P₁ ∪ U) ∩ (P₂ ∪ T) = U ∩ T := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun ⟨hxU, hxT⟩ ↦ ⟨Or.inr hxU, Or.inr hxT⟩⟩
    rintro ⟨hx₁ | hxU, hx₂ | hxT⟩
    · exact (Finset.disjoint_left.mp hdisj hx₁ hx₂).elim
    · exact (Finset.disjoint_left.mp hP₁T hx₁ hxT).elim
    · exact (Finset.disjoint_left.mp hP₂U hx₂ hxU).elim
    · exact ⟨hxU, hxT⟩
  have hge : t ≤ #((P₁ ∪ U) ∩ (P₂ ∪ T)) := hℱ (h₁ hA₁) (h₂ hA₂)
  rw [hinter] at hge
  omega

/-- Avoiding a finite set `B` of cardinality `#B < r` in an `r`-spread family `𝒢` yields an
`(r - #B)`-spread family. -/
theorem isRSpread_avoidAt {r : ℝ} {𝒢 : Finset (Finset α)} {B : Finset α}
    (h𝒢 : 𝒢.IsRSpread r) (hBr : (#B : ℝ) < r) :
    (avoidAt 𝒢 B).IsRSpread (r - (#B : ℝ)) := by
  obtain ⟨hr_pos, h𝒢_ne, h𝒢_sp⟩ := Finset.isRSpread_iff.mp h𝒢
  have hsub_pos : 0 < r - (#B : ℝ) := sub_pos.mpr hBr
  have hsdiff_le : (#(𝒢 \ avoidAt 𝒢 B) : ℝ) ≤ (#B : ℝ) * r⁻¹ * (#𝒢 : ℝ) := calc
    (#(𝒢 \ avoidAt 𝒢 B) : ℝ) ≤ ∑ x ∈ B, (#(𝒢.starAt {x}) : ℝ) := by
      exact_mod_cast card_sdiff_avoidAt_le_sum 𝒢 B
    _ ≤ ∑ _x ∈ B, (r⁻¹ * (#𝒢 : ℝ)) :=
      Finset.sum_le_sum fun x _ ↦ by simpa using h𝒢_sp {x}
    _ = (#B : ℝ) * r⁻¹ * (#𝒢 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hadd : (#(𝒢 \ avoidAt 𝒢 B) : ℝ) + (#(avoidAt 𝒢 B) : ℝ) = (#𝒢 : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (avoidAt_subset 𝒢 B)
  have h𝒢_card_pos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢_ne.card_pos
  have havoid_ge : ((r - (#B : ℝ)) * r⁻¹) * (#𝒢 : ℝ) ≤ (#(avoidAt 𝒢 B) : ℝ) := by
    have h1 : (1 - (#B : ℝ) * r⁻¹) * (#𝒢 : ℝ) ≤ (#(avoidAt 𝒢 B) : ℝ) := by nlinarith
    have h2 : 1 - (#B : ℝ) * r⁻¹ = (r - (#B : ℝ)) * r⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hr_pos.ne']
    rwa [← h2]
  have havoid_pos : (0 : ℝ) < (#(avoidAt 𝒢 B) : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos hsub_pos (inv_pos.mpr hr_pos)) h𝒢_card_pos) havoid_ge
  refine Finset.isRSpread_iff.mpr ⟨hsub_pos, Finset.card_pos.mp (by exact_mod_cast havoid_pos),
    fun X ↦ ?_⟩
  cases hX : #X with
  | zero =>
    rw [Finset.card_eq_zero.mp hX, Finset.starAt_empty, pow_zero, one_mul]
  | succ m =>
    have hstep1 : r⁻¹ * (#𝒢 : ℝ) ≤ (r - (#B : ℝ))⁻¹ * (#(avoidAt 𝒢 B) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left havoid_ge (inv_nonneg.mpr hsub_pos.le)
      rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsub_pos.ne', one_mul] at hm
    have hinv_le : r⁻¹ ≤ (r - (#B : ℝ))⁻¹ :=
      inv_anti₀ hsub_pos (sub_le_self r (Nat.cast_nonneg #B))
    calc (#((avoidAt 𝒢 B).starAt X) : ℝ)
        ≤ (#(𝒢.starAt X) : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.starAt_mono (avoidAt_subset 𝒢 B) X)
      _ ≤ r⁻¹ ^ #X * (#𝒢 : ℝ) := h𝒢_sp X
      _ = r⁻¹ ^ m * (r⁻¹ * (#𝒢 : ℝ)) := by rw [hX, pow_succ, mul_assoc]
      _ ≤ (r - (#B : ℝ))⁻¹ ^ m * ((r - (#B : ℝ))⁻¹ * (#(avoidAt 𝒢 B) : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hinv_le m) hstep1
            (mul_nonneg (inv_nonneg.mpr hr_pos.le) (Nat.cast_nonneg _))
            (pow_nonneg (inv_nonneg.mpr hsub_pos.le) m)
      _ = (r - (#B : ℝ))⁻¹ ^ (m + 1) * (#(avoidAt 𝒢 B) : ℝ) := by rw [pow_succ, mul_assoc]

/-- If `(𝒜.linkAt X).IsRSpread r`, `X ⊆ Y`, and `#(Y \ X) ≤ t` with `(t : ℝ) < r`, then
`restrictAt 𝒜 X Y` is `(r - t)`-spread. -/
theorem isRSpread_restrictAt {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)} {X Y : Finset α}
    (hXY : X ⊆ Y) (hlink : (𝒜.linkAt X).IsRSpread r) (hYX : #(Y \ X) ≤ t) (htr : (t : ℝ) < r) :
    (restrictAt 𝒜 X Y).IsRSpread (r - (t : ℝ)) := by
  have hYX_r : (#(Y \ X) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hYX
  rw [restrictAt_eq_avoidAt_linkAt_sdiff 𝒜 hXY]
  exact (isRSpread_avoidAt hlink (hYX_r.trans_lt htr)).of_le (by linarith) (by linarith)

end AvoidAndRestrict

/-! ### 2. Hereditary families (simplicial complexes) of rank at least `n` -/

section HereditaryRank
variable {α : Type*}

/-- A finite set family `𝒞` is a *hereditary family (simplicial complex) of rank at least `n`* if
`𝒞` is downward-closed under subset inclusion and every inclusion-maximal member of `𝒞` has
cardinality at least `n`. -/
def IsHereditaryRankGe (n : ℕ) (𝒞 : Finset (Finset α)) : Prop :=
  IsLowerSet (𝒞 : Set (Finset α)) ∧ ∀ M, Maximal (· ∈ 𝒞) M → n ≤ #M

/-- Definitional unfolding of `IsHereditaryRankGe`. -/
theorem isHereditaryRankGe_def (n : ℕ) (𝒞 : Finset (Finset α)) :
    IsHereditaryRankGe n 𝒞 =
      (IsLowerSet (𝒞 : Set (Finset α)) ∧ ∀ M, Maximal (· ∈ 𝒞) M → n ≤ #M) := rfl

@[simp, grind =]
theorem isHereditaryRankGe_iff {n : ℕ} {𝒞 : Finset (Finset α)} :
    IsHereditaryRankGe n 𝒞 ↔
      IsLowerSet (𝒞 : Set (Finset α)) ∧ ∀ M, Maximal (· ∈ 𝒞) M → n ≤ #M := Iff.rfl

/-- Characterization of `IsHereditaryRankGe n 𝒞`: `𝒞` is downward-closed and every face `F ∈ 𝒞`
extends to a face `W ∈ 𝒞` with `F ⊆ W` and `n ≤ #W`. -/
theorem isHereditaryRankGe_iff_forall_exists_superset {n : ℕ} {𝒞 : Finset (Finset α)} :
    IsHereditaryRankGe n 𝒞 ↔
      IsLowerSet (𝒞 : Set (Finset α)) ∧ ∀ F ∈ 𝒞, ∃ W ∈ 𝒞, F ⊆ W ∧ n ≤ #W := by
  rw [isHereditaryRankGe_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax F hF ↦ ?_, fun hex M hM ↦ ?_⟩
  · obtain ⟨W, hFW, hWmax⟩ := 𝒞.exists_le_maximal hF
    exact ⟨W, hWmax.prop, hFW, hmax W hWmax⟩
  · obtain ⟨W, hW𝒞, hMW, hnW⟩ := hex M hM.prop
    have hEq : M = W := le_antisymm hMW (hM.le_of_ge hW𝒞 hMW)
    rwa [hEq]

/-- Every nonempty hereditary family of rank at least `n` contains the empty set. -/
theorem IsHereditaryRankGe.empty_mem_of_nonempty {n : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hne : 𝒞.Nonempty) : ∅ ∈ 𝒞 := by
  obtain ⟨F, hF⟩ := hne
  exact h𝒞.1 (Finset.empty_subset F) hF

/-- Every nonempty hereditary family of rank at least `n` has a nonempty `k`-uniform layer for all
`k ≤ n`. -/
theorem IsHereditaryRankGe.uniformLayer_nonempty_of_nonempty {n k : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hne : 𝒞.Nonempty) (hkn : k ≤ n) :
    (uniformLayer 𝒞 k).Nonempty := by
  obtain ⟨F₀, hF₀⟩ := hne
  obtain ⟨W, hW𝒞, -, hnW⟩ := (isHereditaryRankGe_iff_forall_exists_superset.mp h𝒞).2 F₀ hF₀
  obtain ⟨A, hAW, hAk⟩ := Finset.exists_subset_card_eq (hkn.trans hnW)
  exact ⟨A, mem_uniformLayer.mpr ⟨h𝒞.1 hAW hW𝒞, hAk⟩⟩

/-- On a finite ground type `α`, any nonempty hereditary family of rank at least `n` satisfies
`n ≤ Fintype.card α`. -/
theorem IsHereditaryRankGe.le_card_univ_of_nonempty [Fintype α] {n : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hne : 𝒞.Nonempty) : n ≤ Fintype.card α := by
  obtain ⟨F, hF⟩ := hne
  obtain ⟨W, -, -, hnW⟩ := (isHereditaryRankGe_iff_forall_exists_superset.mp h𝒞).2 F hF
  exact hnW.trans W.card_le_univ

/-- Downward monotonicity of `IsHereditaryRankGe` in the rank threshold. -/
theorem IsHereditaryRankGe.mono_rank {m n : ℕ} {𝒞 : Finset (Finset α)} (hmn : m ≤ n)
    (h𝒞 : IsHereditaryRankGe n 𝒞) : IsHereditaryRankGe m 𝒞 :=
  ⟨h𝒞.1, fun M hM ↦ hmn.trans (h𝒞.2 M hM)⟩

/-- Taking the link at `Y` preserves hereditariness and reduces the rank bound to `n - #Y`. -/
theorem IsHereditaryRankGe.linkAt [DecidableEq α] {n : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (Y : Finset α) :
    IsHereditaryRankGe (n - #Y) (𝒞.linkAt Y) := by
  obtain ⟨hlow, hex⟩ := isHereditaryRankGe_iff_forall_exists_superset.mp h𝒞
  refine isHereditaryRankGe_iff_forall_exists_superset.mpr ⟨fun P₁ P₂ hP₂₁ hP₁ ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨hd, hm⟩ := Finset.mem_linkAt.mp hP₁
    exact Finset.mem_linkAt.mpr
      ⟨hd.mono_left hP₂₁, hlow (Finset.union_subset_union_left hP₂₁) hm⟩
  · obtain ⟨hd, hm⟩ := Finset.mem_linkAt.mp hP
    obtain ⟨W, hW𝒞, hPYW, hnW⟩ := hex (P ∪ Y) hm
    have hYW : Y ⊆ W := Finset.subset_union_right.trans hPYW
    refine ⟨W \ Y, Finset.mem_linkAt.mpr ⟨Finset.sdiff_disjoint, by
      rwa [Finset.sdiff_union_of_subset hYW]⟩,
      Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hPYW, hd⟩, ?_⟩
    rw [Finset.card_sdiff_of_subset hYW]
    omega

/-- Avoiding a subset `Z` preserves hereditariness and reduces the rank bound to `n - #Z`. -/
theorem IsHereditaryRankGe.avoidAt [DecidableEq α] {n : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (Z : Finset α) :
    IsHereditaryRankGe (n - #Z) (avoidAt 𝒞 Z) := by
  obtain ⟨hlow, hex⟩ := isHereditaryRankGe_iff_forall_exists_superset.mp h𝒞
  refine isHereditaryRankGe_iff_forall_exists_superset.mpr ⟨fun F₁ F₂ hF₂₁ hF₁ ↦ ?_, fun F hF ↦ ?_⟩
  · obtain ⟨hm, hd⟩ := mem_avoidAt.mp hF₁
    exact mem_avoidAt.mpr ⟨hlow hF₂₁ hm, hd.mono_left hF₂₁⟩
  · obtain ⟨hm, hd⟩ := mem_avoidAt.mp hF
    obtain ⟨W, hW𝒞, hFW, hnW⟩ := hex F hm
    refine ⟨W \ Z, mem_avoidAt.mpr ⟨hlow Finset.sdiff_subset hW𝒞, Finset.sdiff_disjoint⟩,
      Finset.subset_sdiff.mpr ⟨hFW, hd⟩, ?_⟩
    have h1 := Finset.card_sdiff_add_card_inter W Z
    have h2 : #(W ∩ Z) ≤ #Z := Finset.card_le_card Finset.inter_subset_right
    omega

/-- Restricting `𝒞` at `(X, Y)` with `X ⊆ Y` yields a hereditary family of rank at least
`n - #Y`. -/
theorem IsHereditaryRankGe.restrictAt [DecidableEq α] {n : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) {X Y : Finset α} (hXY : X ⊆ Y) :
    IsHereditaryRankGe (n - #Y) (restrictAt 𝒞 X Y) := by
  rw [restrictAt_eq_avoidAt_linkAt_sdiff 𝒞 hXY]
  have h := (h𝒞.linkAt X).avoidAt (Y \ X)
  have hle : #X ≤ #Y := Finset.card_le_card hXY
  rwa [show n - #X - #(Y \ X) = n - #Y by rw [Finset.card_sdiff_of_subset hXY]; omega] at h

/-- The full powerset of a finite set `S` is a hereditary family of rank at least `#S`. -/
theorem isHereditaryRankGe_powerset (S : Finset α) : IsHereditaryRankGe #S S.powerset :=
  isHereditaryRankGe_iff_forall_exists_superset.mpr
    ⟨fun _A _B hBA hA ↦ Finset.mem_powerset.mpr (hBA.trans (Finset.mem_powerset.mp hA)),
      fun _F hF ↦
        ⟨S, Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.mem_powerset.mp hF, le_rfl⟩⟩

/-- On a finite ground type `α`, the family of all subsets is hereditary of rank at least
`Fintype.card α`. -/
theorem isHereditaryRankGe_univ [Fintype α] :
    IsHereditaryRankGe (Fintype.card α) (Finset.univ : Finset (Finset α)) :=
  isHereditaryRankGe_iff_forall_exists_superset.mpr
    ⟨fun _A _B _ _ ↦ Finset.mem_univ _,
      fun F _ ↦ ⟨Finset.univ, Finset.mem_univ _, Finset.subset_univ F, by simp⟩⟩

/-- Concrete positive and negative witnesses for `IsHereditaryRankGe` on `Fin 4`: a pure rank-`3`
two-facet complex satisfies `IsHereditaryRankGe 3` but not `IsHereditaryRankGe 4`, while a downward
closed family with facets `{0, 1, 2}` and `{3}` fails `IsHereditaryRankGe 3`. -/
theorem exists_isHereditaryRankGe_and_not_fin_four :
    ∃ 𝒞₁ 𝒞₂ : Finset (Finset (Fin 4)),
      IsHereditaryRankGe 3 𝒞₁ ∧ ¬ IsHereditaryRankGe 4 𝒞₁ ∧
        IsLowerSet (𝒞₂ : Set (Finset (Fin 4))) ∧ ¬ IsHereditaryRankGe 3 𝒞₂ := by
  let S₁ : Finset (Fin 4) := {0, 1, 2}
  let S₂ : Finset (Fin 4) := {1, 2, 3}
  let 𝒞₁ : Finset (Finset (Fin 4)) := S₁.powerset ∪ S₂.powerset
  let 𝒞₂ : Finset (Finset (Fin 4)) := S₁.powerset ∪ ({3} : Finset (Fin 4)).powerset
  refine ⟨𝒞₁, 𝒞₂, ?_, ?_, ?_, ?_⟩
  · refine isHereditaryRankGe_iff_forall_exists_superset.mpr ⟨fun A B hBA hA ↦ ?_, fun F hF ↦ ?_⟩
    · rcases Finset.mem_union.mp hA with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr
          (hBA.trans (Finset.mem_powerset.mp h1)))
      · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr
          (hBA.trans (Finset.mem_powerset.mp h2)))
    · rcases Finset.mem_union.mp hF with h1 | h2
      · exact ⟨S₁, Finset.mem_union_left _ (Finset.mem_powerset.mpr Finset.Subset.rfl),
          Finset.mem_powerset.mp h1, by decide⟩
      · exact ⟨S₂, Finset.mem_union_right _ (Finset.mem_powerset.mpr Finset.Subset.rfl),
          Finset.mem_powerset.mp h2, by decide⟩
  · intro h4
    obtain ⟨W, hW, -, hnW⟩ := (isHereditaryRankGe_iff_forall_exists_superset.mp h4).2 ∅
      (Finset.mem_union_left _ (Finset.empty_mem_powerset S₁))
    rcases Finset.mem_union.mp hW with h1 | h2
    · have hle : #W ≤ #S₁ := Finset.card_le_card (Finset.mem_powerset.mp h1)
      have hS₁c : #S₁ = 3 := by decide
      omega
    · have hle : #W ≤ #S₂ := Finset.card_le_card (Finset.mem_powerset.mp h2)
      have hS₂c : #S₂ = 3 := by decide
      omega
  · intro A B hBA hA
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr
        (hBA.trans (Finset.mem_powerset.mp h1)))
    · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr
        (hBA.trans (Finset.mem_powerset.mp h2)))
  · intro h3
    obtain ⟨W, hW, hsub, hnW⟩ := (isHereditaryRankGe_iff_forall_exists_superset.mp h3).2 {3}
      (Finset.mem_union_right _ (Finset.mem_powerset.mpr Finset.Subset.rfl))
    rcases Finset.mem_union.mp hW with h1 | h2
    · have h3mem : (3 : Fin 4) ∈ S₁ :=
        (Finset.mem_powerset.mp h1) (hsub (Finset.mem_singleton_self 3))
      exact absurd h3mem (by decide)
    · have hle : #W ≤ #({3} : Finset (Fin 4)) := Finset.card_le_card (Finset.mem_powerset.mp h2)
      rw [Finset.card_singleton] at hle
      omega

end HereditaryRank

/-! ### 3. Local LYM degree bound and spreadness of uniform layers -/

section UniformLayerSpread
variable {α : Type*} [DecidableEq α]

private lemma card_starAt_linkAt_insert_eq (𝒜 : Finset (Finset α)) {S X' : Finset α} {x : α}
    (hxS : x ∉ S) (hxX' : x ∉ X') :
    #((𝒜.linkAt S).starAt (insert x X')) = #((𝒜.linkAt (insert x S)).starAt X') := by
  refine Finset.card_nbij' (fun P ↦ P.erase x) (fun Q ↦ insert x Q) ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hPl, hins⟩ := Finset.mem_starAt.mp (Finset.mem_coe.mp hP)
    obtain ⟨hPS, hPSmem⟩ := Finset.mem_linkAt.mp hPl
    have hxP : x ∈ P := hins (Finset.mem_insert_self x X')
    have hX'P : X' ⊆ P := (Finset.subset_insert x X').trans hins
    have hunion : P.erase x ∪ insert x S = P ∪ S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun _ ↦ Or.inl hxP, fun _ ↦ Or.inr (Or.inl rfl)⟩
      · simp [hzx]
    exact Finset.mem_coe.mpr (Finset.mem_starAt.mpr
      ⟨Finset.mem_linkAt.mpr
        ⟨Finset.disjoint_insert_right.mpr
          ⟨Finset.notMem_erase x P, hPS.mono_left (Finset.erase_subset x P)⟩,
          hunion.symm ▸ hPSmem⟩,
        Finset.subset_erase.mpr ⟨hX'P, hxX'⟩⟩)
  · intro Q hQ
    obtain ⟨hQl, hX'Q⟩ := Finset.mem_starAt.mp (Finset.mem_coe.mp hQ)
    obtain ⟨hQins, hQmem⟩ := Finset.mem_linkAt.mp hQl
    obtain ⟨hxQ, hQS⟩ := Finset.disjoint_insert_right.mp hQins
    have hunion : insert x Q ∪ S = Q ∪ insert x S := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    exact Finset.mem_coe.mpr (Finset.mem_starAt.mpr
      ⟨Finset.mem_linkAt.mpr
        ⟨Finset.disjoint_insert_left.mpr ⟨hxS, hQS⟩, hunion.symm ▸ hQmem⟩,
        Finset.insert_subset_insert x hX'Q⟩)
  · intro P hP
    exact Finset.insert_erase
      ((Finset.mem_starAt.mp (Finset.mem_coe.mp hP)).2 (Finset.mem_insert_self x X'))
  · intro Q hQ
    exact Finset.erase_insert
      (Finset.disjoint_insert_right.mp
        (Finset.mem_linkAt.mp (Finset.mem_starAt.mp (Finset.mem_coe.mp hQ)).1).1).1

/-- Bipartite double-counting degree bound for the `k`-uniform layer of a hereditary family `𝒞` of
rank at least `n`: for every `k ≤ n` and `x : α`,
`n * #((uniformLayer 𝒞 k).starAt {x}) ≤ k * #(uniformLayer 𝒞 k)`. -/
theorem mul_card_starAt_singleton_uniformLayer_le {n k : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hkn : k ≤ n) (x : α) :
    n * #((uniformLayer 𝒞 k).starAt {x}) ≤ k * #(uniformLayer 𝒞 k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [starAt_uniformLayer_of_lt 𝒞 (by simp : 0 < #({x} : Finset α))]; simp
  · set 𝒜 := uniformLayer 𝒞 k
    set ℬ := 𝒜.linkAt {x}
    have hℬ_card : #ℬ = #(𝒜.starAt {x}) := Finset.card_linkAt 𝒜 {x}
    obtain ⟨hlow, hex⟩ := isHereditaryRankGe_iff_forall_exists_superset.mp h𝒞
    have hdouble : (∑ G ∈ ℬ, #(𝒜.filter (G ⊆ ·))) = ∑ F ∈ 𝒜, #(ℬ.filter (· ⊆ F)) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hlow_deg : ∀ G ∈ ℬ, n - k + 1 ≤ #(𝒜.filter (G ⊆ ·)) := fun G hG ↦ by
      obtain ⟨hGx, hGmem, hGcard⟩ := by
        simpa only [ℬ, 𝒜, Finset.mem_linkAt, mem_uniformLayer] using hG
      rw [Finset.card_union_of_disjoint hGx, Finset.card_singleton] at hGcard
      have hG𝒞 : G ∈ 𝒞 := hlow Finset.subset_union_left hGmem
      obtain ⟨W, hW𝒞, hGW, hnW⟩ := hex G hG𝒞
      have himg : (W \ G).image (fun w ↦ insert w G) ⊆ 𝒜.filter (G ⊆ ·) := fun F hF ↦ by
        obtain ⟨w, hwWG, rfl⟩ := Finset.mem_image.mp hF
        obtain ⟨hwW, hwG⟩ := Finset.mem_sdiff.mp hwWG
        refine Finset.mem_filter.mpr ⟨mem_uniformLayer.mpr
          ⟨hlow (Finset.insert_subset hwW hGW) hW𝒞, ?_⟩, Finset.subset_insert w G⟩
        rw [Finset.card_insert_of_notMem hwG]; omega
      have hinj : Set.InjOn (fun w ↦ insert w G) ↑(W \ G) := fun w₁ hw₁ w₂ _ hEq ↦ by
        dsimp only at hEq
        have hw₁G : w₁ ∉ G := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw₁)).2
        have hmem : w₁ ∈ insert w₂ G := hEq ▸ Finset.mem_insert_self w₁ G
        exact (Finset.mem_insert.mp hmem).resolve_right hw₁G
      have hcard_img : #((W \ G).image (fun w ↦ insert w G)) = #(W \ G) :=
        Finset.card_image_of_injOn hinj
      have hWG_card : n - k + 1 ≤ #(W \ G) := by
        rw [Finset.card_sdiff_of_subset hGW]; omega
      exact hWG_card.trans (hcard_img ▸ Finset.card_le_card himg)
    have hsum_low : (n - k + 1) * #ℬ ≤ ∑ G ∈ ℬ, #(𝒜.filter (G ⊆ ·)) := by
      calc (n - k + 1) * #ℬ = ∑ _G ∈ ℬ, (n - k + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ G ∈ ℬ, #(𝒜.filter (G ⊆ ·)) := Finset.sum_le_sum hlow_deg
    have hup_star : ∀ F ∈ 𝒜.starAt {x}, #(ℬ.filter (· ⊆ F)) ≤ 1 := fun F hF ↦ by
      obtain ⟨hF𝒜, hxF⟩ := Finset.mem_starAt.mp hF
      have hxF' : x ∈ F := Finset.singleton_subset_iff.mp hxF
      have hFc : #F = k := (mem_uniformLayer.mp hF𝒜).2
      have hsub : ℬ.filter (· ⊆ F) ⊆ {F.erase x} := fun G hG ↦ by
        obtain ⟨hGℬ, hGF⟩ := Finset.mem_filter.mp hG
        obtain ⟨hGx, _, hGc⟩ := by
          simpa only [ℬ, 𝒜, Finset.mem_linkAt, mem_uniformLayer] using hGℬ
        rw [Finset.card_union_of_disjoint hGx, Finset.card_singleton] at hGc
        have hxG : x ∉ G := Finset.disjoint_singleton_right.mp hGx
        have hGerase : G ⊆ F.erase x := Finset.subset_erase.mpr ⟨hGF, hxG⟩
        exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hGerase
          (by rw [Finset.card_erase_of_mem hxF', hFc]; omega))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hup_nonstar : ∀ F ∈ 𝒜 \ 𝒜.starAt {x}, #(ℬ.filter (· ⊆ F)) ≤ k := fun F hF ↦ by
      have hFc : #F = k := (mem_uniformLayer.mp (Finset.mem_sdiff.mp hF).1).2
      have hsub : ℬ.filter (· ⊆ F) ⊆ F.powersetCard (k - 1) := fun G hG ↦ by
        obtain ⟨hGℬ, hGF⟩ := Finset.mem_filter.mp hG
        obtain ⟨hGx, _, hGc⟩ := by
          simpa only [ℬ, 𝒜, Finset.mem_linkAt, mem_uniformLayer] using hGℬ
        rw [Finset.card_union_of_disjoint hGx, Finset.card_singleton] at hGc
        exact Finset.mem_powersetCard.mpr ⟨hGF, by omega⟩
      have hpow : #(F.powersetCard (k - 1)) = k := by
        rw [Finset.card_powersetCard, hFc, ← Nat.choose_symm (by omega : k - 1 ≤ k),
          show k - (k - 1) = 1 by omega, Nat.choose_one_right]
      exact (Finset.card_le_card hsub).trans_eq hpow
    have hsum_up : ∑ F ∈ 𝒜, #(ℬ.filter (· ⊆ F)) ≤
        k * (#𝒜 - #(𝒜.starAt {x})) + #(𝒜.starAt {x}) := by
      rw [← Finset.sum_sdiff (Finset.starAt_subset 𝒜 {x})]
      have h1 : ∑ F ∈ 𝒜 \ 𝒜.starAt {x}, #(ℬ.filter (· ⊆ F)) ≤ k * (#𝒜 - #(𝒜.starAt {x})) := calc
        _ ≤ ∑ _F ∈ 𝒜 \ 𝒜.starAt {x}, k := Finset.sum_le_sum hup_nonstar
        _ = k * (#𝒜 - #(𝒜.starAt {x})) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm,
            Finset.card_sdiff_of_subset (Finset.starAt_subset 𝒜 {x})]
      have h2 : ∑ F ∈ 𝒜.starAt {x}, #(ℬ.filter (· ⊆ F)) ≤ #(𝒜.starAt {x}) := calc
        _ ≤ ∑ _F ∈ 𝒜.starAt {x}, 1 := Finset.sum_le_sum hup_star
        _ = #(𝒜.starAt {x}) := by simp
      omega
    have hstar_le : #(𝒜.starAt {x}) ≤ #𝒜 := Finset.card_starAt_le_card 𝒜 {x}
    rw [hℬ_card] at hsum_low
    have hineq : (n - k + 1) * #(𝒜.starAt {x}) ≤
        k * (#𝒜 - #(𝒜.starAt {x})) + #(𝒜.starAt {x}) :=
      hsum_low.trans (hdouble ▸ hsum_up)
    have hleft : (n - k + 1) * #(𝒜.starAt {x}) + k * #(𝒜.starAt {x}) =
        n * #(𝒜.starAt {x}) + #(𝒜.starAt {x}) := by
      rw [← add_mul, show n - k + 1 + k = n + 1 by omega, add_one_mul]
    have hright : k * (#𝒜 - #(𝒜.starAt {x})) + k * #(𝒜.starAt {x}) = k * #𝒜 := by
      rw [← mul_add, Nat.sub_add_cancel hstar_le]
    omega

/-- Real-valued single-element degree bound for the `k`-uniform layer of a hereditary family `𝒞` of
rank at least `n`: for every `k ≤ n` and `x : α`,
`(#((uniformLayer 𝒞 k).starAt {x}) : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (#(uniformLayer 𝒞 k) : ℝ)`. -/
theorem card_starAt_singleton_uniformLayer_le {n k : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hkn : k ≤ n) (x : α) :
    (#((uniformLayer 𝒞 k).starAt {x}) : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (#(uniformLayer 𝒞 k) : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [starAt_uniformLayer_of_lt 𝒞 (by simp : 0 < #({x} : Finset α))]; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk_pos hkn)
    have hmul : (n : ℝ) * (#((uniformLayer 𝒞 k).starAt {x}) : ℝ) ≤
        (k : ℝ) * (#(uniformLayer 𝒞 k) : ℝ) := by
      exact_mod_cast mul_card_starAt_singleton_uniformLayer_le h𝒞 hkn x
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    linarith

/-- Conditional link-star bound for the `k`-uniform layer of a hereditary family `𝒞` of rank at
least `n`: for `1 ≤ k ≤ n`, any `S` with `#S ≤ k`, and any finite set `X`,
`(#(((uniformLayer 𝒞 k).linkAt S).starAt X) : ℝ) ≤
  (((n : ℝ) / (k : ℝ))⁻¹) ^ #X * (#((uniformLayer 𝒞 k).linkAt S) : ℝ)`. -/
theorem card_starAt_linkAt_uniformLayer_le {n k : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hk : 1 ≤ k) (hkn : k ≤ n)
    {S : Finset α} (hSk : #S ≤ k) (X : Finset α) :
    (#(((uniformLayer 𝒞 k).linkAt S).starAt X) : ℝ) ≤
      (((n : ℝ) / (k : ℝ))⁻¹) ^ #X * (#((uniformLayer 𝒞 k).linkAt S) : ℝ) := by
  induction X using Finset.induction_on generalizing S with
  | empty => simp
  | @insert x X' hxX' ih =>
    set rinv : ℝ := ((n : ℝ) / (k : ℝ))⁻¹
    have hrinv_nonneg : 0 ≤ rinv := by dsimp only [rinv]; positivity
    by_cases hxS : x ∈ S
    · have hemp : ((uniformLayer 𝒞 k).linkAt S).starAt (insert x X') = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
          obtain ⟨hPl, hins⟩ := Finset.mem_starAt.mp hP
          exact Finset.disjoint_left.mp (Finset.disjoint_of_mem_linkAt hPl)
            (hins (Finset.mem_insert_self x X')) hxS
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg hrinv_nonneg _) (Nat.cast_nonneg _)
    · by_cases hSk_eq : #S = k
      · have hemp : ((uniformLayer 𝒞 k).linkAt S).starAt (insert x X') = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
            obtain ⟨hPl, hins⟩ := Finset.mem_starAt.mp hP
            rw [linkAt_uniformLayer 𝒞 hSk, hSk_eq, Nat.sub_self] at hPl
            have hPc : #P = 0 := (mem_uniformLayer.mp hPl).2
            have hge := Finset.card_le_card hins
            rw [Finset.card_insert_of_notMem hxX'] at hge
            omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg hrinv_nonneg _) (Nat.cast_nonneg _)
      · have hS_lt : #S < k := lt_of_le_of_ne hSk hSk_eq
        have hins_le : #(insert x S) ≤ k := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        rw [card_starAt_linkAt_insert_eq (uniformLayer 𝒞 k) hxS hxX',
          Finset.card_insert_of_notMem hxX', pow_succ, mul_assoc]
        have hstep1 := ih hins_le
        have hcard_ins : #((uniformLayer 𝒞 k).linkAt (insert x S)) =
            #(((uniformLayer 𝒞 k).linkAt S).starAt {x}) := by
          simpa using (card_starAt_linkAt_insert_eq (uniformLayer 𝒞 k) hxS
            (Finset.notMem_empty x)).symm
        have hsingle : (#(((uniformLayer 𝒞 k).linkAt S).starAt {x}) : ℝ) ≤
            rinv * (#((uniformLayer 𝒞 k).linkAt S) : ℝ) := by
          rw [linkAt_uniformLayer 𝒞 hSk]
          have hbound := card_starAt_singleton_uniformLayer_le (h𝒞.linkAt S)
            (by omega : k - #S ≤ n - #S) x
          have hfrac_le : (((k - #S : ℕ) : ℝ) / ((n - #S : ℕ) : ℝ)) ≤ rinv := by
            dsimp only [rinv]
            rw [inv_div, div_le_div_iff₀ (by exact_mod_cast (show 0 < n - #S by omega))
              (by exact_mod_cast (show 0 < n by omega))]
            rw [Nat.cast_sub hSk, Nat.cast_sub (hSk.trans hkn)]
            have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            nlinarith [Nat.cast_nonneg (α := ℝ) #S]
          exact hbound.trans (mul_le_mul_of_nonneg_right hfrac_le (Nat.cast_nonneg _))
        exact hstep1.trans (mul_le_mul_of_nonneg_left (hcard_ins ▸ hsingle)
          (pow_nonneg hrinv_nonneg #X'))

/-- Every nonempty link `(uniformLayer 𝒞 k).linkAt S` (`#S ≤ k`, `1 ≤ k ≤ n`) of a hereditary
family of rank at least `n` is `((n : ℝ) / (k : ℝ))`-spread. -/
theorem isRSpread_linkAt_uniformLayer {n k : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hk : 1 ≤ k) (hkn : k ≤ n)
    {S : Finset α} (hSk : #S ≤ k) (hne : ((uniformLayer 𝒞 k).linkAt S).Nonempty) :
    ((uniformLayer 𝒞 k).linkAt S).IsRSpread ((n : ℝ) / (k : ℝ)) :=
  Finset.isRSpread_iff.mpr
    ⟨div_pos (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast (show 0 < k by omega)),
      hne, card_starAt_linkAt_uniformLayer_le h𝒞 hk hkn hSk⟩

/-- For any nonempty hereditary family `𝒞` of rank at least `n` and `1 ≤ k ≤ n`, `uniformLayer 𝒞 k`
is `((n : ℝ) / (k : ℝ))`-spread. -/
theorem isRSpread_uniformLayer {n k : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hne : 𝒞.Nonempty) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (uniformLayer 𝒞 k).IsRSpread ((n : ℝ) / (k : ℝ)) := by
  have hlink_empty : (uniformLayer 𝒞 k).linkAt ∅ = uniformLayer 𝒞 k := by
    ext P; simp [Finset.mem_linkAt]
  rw [← hlink_empty]
  exact isRSpread_linkAt_uniformLayer h𝒞 hk hkn (by simp)
    (hlink_empty.symm ▸ h𝒞.uniformLayer_nonempty_of_nonempty hne hkn)

/-- Bridge from link-star decay on subsets of size at most `t` to `Finset.IsWeaklySpread R t`. -/
theorem isWeaklySpread_of_linkAt_starAt_le [Fintype α] {R : ℝ} {t : ℕ}
    {𝒜 : Finset (Finset α)} (hR : 0 < R)
    (h : ∀ S : Finset α, #S ≤ t → ∀ X : Finset α,
      (#((𝒜.linkAt S).starAt X) : ℝ) ≤ R⁻¹ ^ #X * (#(𝒜.linkAt S) : ℝ)) :
    𝒜.IsWeaklySpread R t := by
  refine Finset.isWeaklySpread_iff.mpr ⟨hR, fun U htU ↦ ?_⟩
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq htU
  have hunion : T ∪ (U \ T) = U := Finset.union_sdiff_of_subset hTU
  have hcard_eq : #(𝒜.starAt U) = #((𝒜.linkAt T).starAt (U \ T)) := by
    conv_lhs => rw [← hunion]
    exact (Finset.card_starAt_linkAt_of_disjoint 𝒜 Finset.sdiff_disjoint.symm).symm
  have hdeg : (#(𝒜.linkAt T) : ℝ) ≤ (𝒜.maxDegreeAt t : ℝ) := by
    rw [Finset.card_linkAt]
    exact_mod_cast Finset.card_starAt_le_maxDegreeAt 𝒜 hTcard
  have hdiff : #U - t = #(U \ T) := by
    rw [Finset.card_sdiff_of_subset hTU, hTcard]
  rw [hcard_eq, hdiff]
  exact (h T hTcard.le (U \ T)).trans
    (mul_le_mul_of_nonneg_left hdeg (pow_nonneg (inv_nonneg.mpr hR.le) _))

/-- On a finite ground type `α`, if `𝒞` is a hereditary family of rank at least `n` with
`1 ≤ k ≤ n` and `t ≤ k`, then `uniformLayer 𝒞 k` is weakly `((n : ℝ) / (k : ℝ), t)`-spread. -/
theorem isWeaklySpread_uniformLayer [Fintype α] {n k t : ℕ} {𝒞 : Finset (Finset α)}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hk : 1 ≤ k) (hkn : k ≤ n) (htk : t ≤ k) :
    (uniformLayer 𝒞 k).IsWeaklySpread ((n : ℝ) / (k : ℝ)) t :=
  isWeaklySpread_of_linkAt_starAt_le
    (div_pos (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast (show 0 < k by omega)))
    fun S hSt X ↦ card_starAt_linkAt_uniformLayer_le h𝒞 hk hkn (hSt.trans htk) X

end UniformLayerSpread

/-! ### 4. Nontrivial `t`-intersecting core star-union bounds and large-rank extremal theorem -/

section NontrivialCoresAndBaseline
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every member of a nontrivially `t`-intersecting family has cardinality at least `t + 1`. -/
theorem card_gt_t_of_mem_isNontriviallyTIntersecting {t : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : 𝒮.IsNontriviallyTIntersecting t) {S : Finset α} (hS : S ∈ 𝒮) :
    t + 1 ≤ #S := by
  obtain ⟨hint, hinf⟩ := Finset.isNontriviallyTIntersecting_iff.mp h𝒮
  have hge : t ≤ #S := by simpa using hint hS hS
  by_contra hlt
  have hsub : S ⊆ 𝒮.inf id := Finset.le_inf fun C hC ↦ by
    have hSC : t ≤ #(S ∩ C) := hint hS hC
    have hEq : S ∩ C = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hEq ▸ Finset.inter_subset_right
  have hle := Finset.card_le_card hsub
  omega

/-- For any nontrivially `t`-intersecting family `𝒮` on `α`, `𝒮` is nonempty if and only if
`t ≤ Fintype.card α`. -/
theorem nonempty_iff_le_card_of_isNontriviallyTIntersecting {t : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : 𝒮.IsNontriviallyTIntersecting t) :
    𝒮.Nonempty ↔ t ≤ Fintype.card α := by
  refine ⟨fun ⟨S₀, hS₀⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have hgt := card_gt_t_of_mem_isNontriviallyTIntersecting h𝒮 hS₀
    have hle := S₀.card_le_univ
    omega
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hinf := (Finset.isNontriviallyTIntersecting_iff.mp h𝒮).2
    simp only [Finset.inf_empty, Finset.top_eq_univ, Finset.card_univ] at hinf
    omega

/-- Sharp `24 q` star-union bound for a nonempty nontrivially `t`-intersecting core family `𝒮` of
sets of size at most `q` in a weakly `(r₀, t)`-spread family `𝒜`: if `ε ∈ [0, 1]` and
`24 * q ≤ ε * r₀`, there exists a `t`-subset `T` with `|𝒜[𝒮]| ≤ ε |𝒜[T]|`. -/
theorem starUnion_le_of_nontrivially_tIntersecting_twenty_four
    {t q : ℕ} {r₀ ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsWeaklySpread r₀ t) (h𝒮_ne : 𝒮.Nonempty)
    (h𝒮 : 𝒮.IsNontriviallyTIntersecting t) (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hεr : 24 * (q : ℝ) ≤ ε * r₀) :
    ∃ T : Finset α, #T = t ∧ (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (#(𝒜.starAt T) : ℝ) := by
  have ht_univ : t ≤ Fintype.card α :=
    (nonempty_iff_le_card_of_isNontriviallyTIntersecting h𝒮).mp h𝒮_ne
  obtain ⟨T, hTcard, hTmax⟩ := Finset.exists_card_starAt_eq_maxDegreeAt 𝒜 ht_univ
  refine ⟨T, hTcard, ?_⟩
  rw [hTmax]
  exact Finset.kupavskii_nontrivial_cores h𝒜 h𝒮 h𝒮_le hε.1 hε.2 hεr

/-- Star-union bound for a nonempty nontrivially `t`-intersecting core family `𝒮` of sets of size
at most `q` in a weakly `(r₀, t)`-spread family `𝒜` under `2 ^ 17 * q * log₂ q ≤ ε * r₀`
(`ε ∈ (0, 1]`, `1 ≤ t`). -/
theorem starUnion_le_of_nontrivially_tIntersecting
    {t q : ℕ} {r₀ ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (ht : 1 ≤ t)
    (hεr : (2 : ℝ) ^ 17 * (q : ℝ) * Real.logb 2 (q : ℝ) ≤ ε * r₀)
    (h𝒜 : 𝒜.IsWeaklySpread r₀ t) (h𝒮_ne : 𝒮.Nonempty)
    (h𝒮 : 𝒮.IsNontriviallyTIntersecting t) (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q) :
    ∃ T : Finset α, #T = t ∧ (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (#(𝒜.starAt T) : ℝ) := by
  obtain ⟨S₀, hS₀⟩ := h𝒮_ne
  have h2q : 2 ≤ q := by
    have hgt := card_gt_t_of_mem_isNontriviallyTIntersecting h𝒮 hS₀
    have hle := h𝒮_le S₀ hS₀
    omega
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast h2q)
  have h24 : 24 * (q : ℝ) ≤ ε * r₀ := by
    have hmul : (2 : ℝ) ^ 17 * (q : ℝ) * 1 ≤
        (2 : ℝ) ^ 17 * (q : ℝ) * Real.logb 2 (q : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith [show (2 : ℝ) ^ 17 = 131072 by norm_num]
  exact starUnion_le_of_nontrivially_tIntersecting_twenty_four h𝒜 ⟨S₀, hS₀⟩ h𝒮 h𝒮_le
    ⟨hε.1.le, hε.2⟩ h24

/-- Star-union bound for a nontrivially `t`-intersecting core family `𝒮` of sets of size at most
`q` on a finite ground type with `t ≤ Fintype.card α` (in which case `𝒮.Nonempty` holds
automatically). -/
theorem starUnion_le_of_nontrivially_tIntersecting_of_le_card
    {t q : ℕ} {r₀ ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (ht : 1 ≤ t) (ht_card : t ≤ Fintype.card α)
    (hεr : (2 : ℝ) ^ 17 * (q : ℝ) * Real.logb 2 (q : ℝ) ≤ ε * r₀)
    (h𝒜 : 𝒜.IsWeaklySpread r₀ t)
    (h𝒮 : 𝒮.IsNontriviallyTIntersecting t) (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q) :
    ∃ T : Finset α, #T = t ∧ (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (#(𝒜.starAt T) : ℝ) :=
  starUnion_le_of_nontrivially_tIntersecting hε ht hεr h𝒜
    ((nonempty_iff_le_card_of_isNontriviallyTIntersecting h𝒮).mpr ht_card) h𝒮 h𝒮_le

private lemma k_le_n_of_large_rank {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hn_ge : (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) ≤ (n : ℝ)) :
    k ≤ n := by
  by_cases hk2 : 2 ≤ k
  · have hlog : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hk2)
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmul : (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * 1 ≤
        (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hle : (k : ℝ) ≤ (n : ℝ) := by
      nlinarith [show (2 : ℝ) ^ 18 = 262144 by norm_num]
    exact_mod_cast hle
  · omega

/-- For any nonempty hereditary family `𝒞` of rank at least `n` with `n ≥ 2 ^ 18 * k ^ 2 * log₂ k`
(`0 < n, k, t` and `t ≤ k`), every nontrivially `t`-intersecting subfamily `ℱ ⊆ uniformLayer 𝒞 k`
satisfies `|ℱ| ≤ (1 / 2) |((uniformLayer 𝒞 k).starAt T)|` for some `t`-element set `T`. -/
theorem card_le_half_starAt_of_nontrivially_tIntersecting
    {n k t : ℕ} {𝒞 ℱ : Finset (Finset α)}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (htk : t ≤ k)
    (hn_ge : (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) ≤ (n : ℝ))
    (h𝒞 : IsHereditaryRankGe n 𝒞) (h𝒞_ne : 𝒞.Nonempty)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k) (hℱ_nontriv : ℱ.IsNontriviallyTIntersecting t) :
    ∃ T : Finset α, #T = t ∧ (#ℱ : ℝ) ≤ (1 / 2 : ℝ) * (#((uniformLayer 𝒞 k).starAt T) : ℝ) := by
  have hkn : k ≤ n := k_le_n_of_large_rank hn hk hn_ge
  have ht_card : t ≤ Fintype.card α :=
    htk.trans (hkn.trans (h𝒞.le_card_univ_of_nonempty h𝒞_ne))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hεr : (2 : ℝ) ^ 17 * (k : ℝ) * Real.logb 2 (k : ℝ) ≤
      (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) := by
    rw [show (1 / 2 : ℝ) * ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (2 * (k : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith [show (2 : ℝ) ^ 17 * (k : ℝ) * Real.logb 2 (k : ℝ) * (2 * (k : ℝ)) =
      (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) by ring]
  obtain ⟨T, hTcard, hTbound⟩ := starUnion_le_of_nontrivially_tIntersecting_of_le_card
    (ε := 1 / 2) (r₀ := (n : ℝ) / (k : ℝ)) (q := k)
    ⟨by norm_num, by norm_num⟩ ht ht_card hεr
    (isWeaklySpread_uniformLayer h𝒞 hk hkn htk) hℱ_nontriv
    (fun S hS ↦ ((mem_uniformLayer.mp (hℱ_sub hS)).2).le)
  rw [Finset.starUnion_self_of_sized (sized_uniformLayer 𝒞 k) hℱ_sub] at hTbound
  exact ⟨T, hTcard, hTbound⟩

end NontrivialCoresAndBaseline

section LargeRankExtremal

/-- Baseline large-rank extremal theorem for hereditary families: if `0 < n, k, t`, `t ≤ k`,
`2 ^ 18 * k ^ 2 * log₂ k ≤ n`, `𝒞` is a nonempty hereditary family of rank at least `n` on a finite
ground type `α`, and `ℱ ⊆ uniformLayer 𝒞 k` is a `t`-intersecting subfamily of maximum cardinality
among all `t`-intersecting subfamilies of `uniformLayer 𝒞 k`, then
`ℱ = (uniformLayer 𝒞 k).starAt T` for some `t`-element subset `T`. -/
theorem thmnew1 {α : Type*} [Finite α] [DecidableEq α] {n k t : ℕ} {𝒞 ℱ : Finset (Finset α)}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (htk : t ≤ k)
    (hn_ge : (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) ≤ (n : ℝ))
    (h𝒞 : IsHereditaryRankGe n 𝒞) (h𝒞_ne : 𝒞.Nonempty)
    (hℱ_sub : ℱ ⊆ uniformLayer 𝒞 k) (hℱ_int : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hℱ_max : ∀ 𝒢 : Finset (Finset α), 𝒢 ⊆ uniformLayer 𝒞 k →
      (𝒢 : Set (Finset α)).IsTIntersecting t → #𝒢 ≤ #ℱ) :
    ∃ T : Finset α, #T = t ∧ ℱ = (uniformLayer 𝒞 k).starAt T := by
  let _instFintype : Fintype α := Fintype.ofFinite α
  have hkn : k ≤ n := k_le_n_of_large_rank hn hk hn_ge
  have hstar_int : ∀ U : Finset α, #U = t →
      (((uniformLayer 𝒞 k).starAt U : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t :=
    fun U hU _A hA _B hB ↦ hU ▸ Finset.card_le_card
      (Finset.subset_inter (Finset.mem_starAt.mp hA).2 (Finset.mem_starAt.mp hB).2)
  obtain ⟨A₀, hA₀⟩ := h𝒞.uniformLayer_nonempty_of_nonempty h𝒞_ne hkn
  obtain ⟨T₀, hT₀A₀, hT₀c⟩ :=
    Finset.exists_subset_card_eq ((mem_uniformLayer.mp hA₀).2 ▸ htk)
  have hℱ_pos : 0 < #ℱ := lt_of_lt_of_le
    (Finset.card_pos.mpr ⟨A₀, Finset.mem_starAt.mpr ⟨hA₀, hT₀A₀⟩⟩)
    (hℱ_max _ (Finset.starAt_subset _ T₀) (hstar_int T₀ hT₀c))
  have htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t := by
    by_contra hnot
    have hnontriv : ℱ.IsNontriviallyTIntersecting t :=
      Finset.isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mpr ⟨hℱ_int, hnot⟩
    obtain ⟨T₁, hT₁c, hhalf⟩ := card_le_half_starAt_of_nontrivially_tIntersecting
      hn hk ht htk hn_ge h𝒞 h𝒞_ne hℱ_sub hnontriv
    have hle_max : (#((uniformLayer 𝒞 k).starAt T₁) : ℝ) ≤ (#ℱ : ℝ) := by
      exact_mod_cast hℱ_max _ (Finset.starAt_subset _ T₁) (hstar_int T₁ hT₁c)
    have hℱ_pos_r : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast hℱ_pos
    linarith
  obtain ⟨T, hTc, hTsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
  refine ⟨T, hTc, Finset.eq_of_subset_of_card_le
    (fun F hF ↦ Finset.mem_starAt.mpr ⟨hℱ_sub hF, hTsub hF⟩)
    (hℱ_max _ (Finset.starAt_subset _ T) (hstar_int T hTc))⟩

end LargeRankExtremal

/-! ### 5. Iterated restriction lower bound and boundary counterexamples -/

section RestrictionLowerBound

/-- Iterated restriction lower bound for uniform layers of hereditary families: if `𝒞` has rank at
least `n`, `#T = t`, `#F = s`, `k + s ≤ n`, and `s + t < n`, then
`(1 - (k - t) / (n - s - t)) ^ s * |(uniformLayer 𝒞 k).linkAt T| ≤
  |restrictAt (uniformLayer 𝒞 k) T (F ∪ T)|`. -/
theorem card_restrictAt_uniformLayer_ge {α : Type*} [DecidableEq α]
    {n s k t : ℕ} {𝒞 : Finset (Finset α)} {T F : Finset α}
    (h𝒞 : IsHereditaryRankGe n 𝒞) (hT : #T = t) (hF : #F = s)
    (hks : k + s ≤ n) (hst : s + t < n) :
    ((1 - ((k : ℝ) - (t : ℝ)) / ((n : ℝ) - (s : ℝ) - (t : ℝ))) ^ s) *
        (#((uniformLayer 𝒞 k).linkAt T) : ℝ) ≤
      (#(restrictAt (uniformLayer 𝒞 k) T (F ∪ T)) : ℝ) := by
  by_cases htk : t ≤ k
  · set d : ℝ := (n : ℝ) - (s : ℝ) - (t : ℝ)
    set num : ℝ := (k : ℝ) - (t : ℝ)
    set p : ℝ := 1 - num / d
    have hd_pos : 0 < d := by
      dsimp only [d]
      have hlt : (s : ℝ) + (t : ℝ) < (n : ℝ) := by exact_mod_cast hst
      linarith
    have hnum_nonneg : 0 ≤ num := sub_nonneg.mpr (by exact_mod_cast htk)
    have hnum_le_d : num ≤ d := by
      dsimp only [num, d]
      have hle : (k : ℝ) + (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hks
      linarith
    have hp_nonneg : 0 ≤ p := sub_nonneg.mpr ((div_le_one hd_pos).mpr hnum_le_d)
    have hp_le_one : p ≤ 1 := sub_le_self 1 (div_nonneg hnum_nonneg hd_pos.le)
    have hiter : ∀ E : Finset α, Disjoint E T → #E ≤ s →
        p ^ #E * (#((uniformLayer 𝒞 k).linkAt T) : ℝ) ≤
          (#(restrictAt (uniformLayer 𝒞 k) T (E ∪ T)) : ℝ) := by
      intro E
      induction E using Finset.induction_on with
      | empty =>
        intro _ _
        simp
      | @insert x E' hxE' ih =>
        intro hdisj hcard
        obtain ⟨_, hdisj'⟩ := Finset.disjoint_insert_left.mp hdisj
        rw [Finset.card_insert_of_notMem hxE'] at hcard ⊢
        set 𝒜 := restrictAt (uniformLayer 𝒞 k) T (E' ∪ T)
        have hins_union : insert x E' ∪ T = insert x (E' ∪ T) := Finset.insert_union x E' T
        have hpart : (#(restrictAt (uniformLayer 𝒞 k) T (insert x (E' ∪ T))) : ℝ) +
            (#(𝒜.starAt {x}) : ℝ) = (#𝒜 : ℝ) := by
          exact_mod_cast card_restrictAt_insert_right_add_card_starAt (uniformLayer 𝒞 k) x
            Finset.subset_union_right
        have hE'T_card : #(E' ∪ T) = #E' + t := by
          rw [Finset.card_union_of_disjoint hdisj', hT]
        have h𝒜_eq : 𝒜 = uniformLayer (restrictAt 𝒞 T (E' ∪ T)) (k - t) := by
          dsimp only [𝒜]
          rw [restrictAt_uniformLayer 𝒞 Finset.subset_union_right (hT ▸ htk), hT]
        have hrank : IsHereditaryRankGe (n - (#E' + t)) (restrictAt 𝒞 T (E' ∪ T)) :=
          hE'T_card ▸ h𝒞.restrictAt Finset.subset_union_right
        have hstar_le : (#(𝒜.starAt {x}) : ℝ) ≤ (num / d) * (#𝒜 : ℝ) := by
          rw [h𝒜_eq]
          have h1 := card_starAt_singleton_uniformLayer_le hrank
            (by omega : k - t ≤ n - (#E' + t)) x
          have hd' : d ≤ ((n - (#E' + t) : ℕ) : ℝ) := by
            dsimp only [d]
            rw [Nat.cast_sub (by omega : #E' + t ≤ n), Nat.cast_add]
            have hE's : (#E' : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show #E' ≤ s by omega)
            linarith
          have hnum_eq : ((k - t : ℕ) : ℝ) = num := Nat.cast_sub htk
          have hfrac : (((k - t : ℕ) : ℝ) / ((n - (#E' + t) : ℕ) : ℝ)) ≤ num / d := by
            rw [hnum_eq]
            exact div_le_div_of_nonneg_left hnum_nonneg hd_pos hd'
          exact h1.trans (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
        have hstep : p * (#𝒜 : ℝ) ≤
            (#(restrictAt (uniformLayer 𝒞 k) T (insert x E' ∪ T)) : ℝ) := by
          rw [hins_union]
          dsimp only [p]
          linarith
        calc p ^ (#E' + 1) * (#((uniformLayer 𝒞 k).linkAt T) : ℝ)
            = p * (p ^ #E' * (#((uniformLayer 𝒞 k).linkAt T) : ℝ)) := by rw [pow_succ']; ring
          _ ≤ p * (#𝒜 : ℝ) := mul_le_mul_of_nonneg_left (ih hdisj' (by omega)) hp_nonneg
          _ ≤ (#(restrictAt (uniformLayer 𝒞 k) T (insert x E' ∪ T)) : ℝ) := hstep
    have hFT_le : #(F \ T) ≤ s := hF ▸ Finset.card_le_card Finset.sdiff_subset
    have hpow_le : p ^ s ≤ p ^ #(F \ T) := pow_le_pow_of_le_one hp_nonneg hp_le_one hFT_le
    calc p ^ s * (#((uniformLayer 𝒞 k).linkAt T) : ℝ)
        ≤ p ^ #(F \ T) * (#((uniformLayer 𝒞 k).linkAt T) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ ≤ (#(restrictAt (uniformLayer 𝒞 k) T ((F \ T) ∪ T)) : ℝ) :=
          hiter (F \ T) Finset.sdiff_disjoint hFT_le
      _ = (#(restrictAt (uniformLayer 𝒞 k) T (F ∪ T)) : ℝ) := by
          rw [Finset.sdiff_union_self_eq_union]
  · have hlt : k < #T := by omega
    have hlink_empty : (uniformLayer 𝒞 k).linkAt T = ∅ := linkAt_uniformLayer_of_lt 𝒞 hlt
    have hrest_empty : restrictAt (uniformLayer 𝒞 k) T (F ∪ T) = ∅ := by
      rw [restrictAt_eq_avoidAt_linkAt _ Finset.subset_union_right, hlink_empty, empty_avoidAt]
    rw [hlink_empty, hrest_empty]
    simp

/-- Concrete counterexample on `Fin 3` (`n = 3, s = 3, k = 2, t = 1`, `𝒞 = univ`, `T = {0}`,
`F = {0, 1, 2}`) showing that the restriction lower bound fails without `k + s ≤ n` and `s + t < n`
even when all parameters are positive, `t ≤ k ≤ n`, `𝒞` is a pure complex of exact rank `n`, and
the denominator `n - s - t = -1` is nonzero (`0 < 16`). -/
theorem exists_counterexample_lem4_unbounded_s :
    ∃ (n s k t : ℕ) (𝒞 : Finset (Finset (Fin 3))) (T F : Finset (Fin 3)),
      0 < n ∧ 0 < s ∧ 0 < k ∧ 0 < t ∧ t ≤ k ∧ k ≤ n ∧
      IsHereditaryRankGe n 𝒞 ∧ 𝒞.Nonempty ∧
      (∀ M, Maximal (· ∈ 𝒞) M → #M = n) ∧
      #T = t ∧ #F = s ∧ ((n : ℝ) - (s : ℝ) - (t : ℝ)) ≠ 0 ∧
      (#(restrictAt (uniformLayer 𝒞 k) T (F ∪ T)) : ℝ) <
        ((1 - ((k : ℝ) - (t : ℝ)) / ((n : ℝ) - (s : ℝ) - (t : ℝ))) ^ s) *
          (#((uniformLayer 𝒞 k).linkAt T) : ℝ) := by
  refine ⟨3, 3, 2, 1, Finset.univ, {0}, Finset.univ,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by simpa using (isHereditaryRankGe_univ (α := Fin 3)), ⟨∅, Finset.mem_univ ∅⟩,
    fun M hM ↦ ?_, by decide, by decide, by norm_num, ?_⟩
  · have hEq : M = Finset.univ :=
      le_antisymm (Finset.subset_univ M) (hM.le_of_ge (Finset.mem_univ _) (Finset.subset_univ M))
    rw [hEq]; decide
  · have hrest : #(restrictAt (uniformLayer (Finset.univ : Finset (Finset (Fin 3))) 2)
        {0} (Finset.univ ∪ {0})) = 0 := by decide
    have hlink : #((uniformLayer (Finset.univ : Finset (Finset (Fin 3))) 2).linkAt {0}) = 2 := by
      decide
    rw [hrest, hlink]
    norm_num

/-- Concrete counterexample on `Fin 1` (`N = 1, n = 2 ^ 32, k = 2, t = 2`, `𝒞 = ∅`, `ℱ = ∅`)
showing that when `𝒞 = ∅` is permitted on a ground set with `N < t`, `IsHereditaryRankGe n ∅` and
all numerical rank inequalities hold vacuously, yet no `t`-element subset `T` exists. -/
theorem exists_counterexample_empty_complex_lt_t :
    ∃ (n k t : ℕ) (𝒞 ℱ : Finset (Finset (Fin 1))),
      0 < n ∧ 0 < k ∧ 0 < t ∧ t ≤ k ∧
      (2 : ℝ) ^ 13 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) ≤ (n : ℝ) ∧
      (2 : ℝ) ^ 19 * (t : ℝ) * (k : ℝ) * (Real.logb 2 ((n : ℝ) / (k : ℝ))) ^ 2 ≤ (n : ℝ) ∧
      (2 : ℝ) ^ 18 * (k : ℝ) ^ 2 * Real.logb 2 (k : ℝ) ≤ (n : ℝ) ∧
      IsHereditaryRankGe n 𝒞 ∧
      ℱ ⊆ uniformLayer 𝒞 k ∧ (ℱ : Set (Finset (Fin 1))).IsTIntersecting t ∧
      (∀ 𝒢 : Finset (Finset (Fin 1)), 𝒢 ⊆ uniformLayer 𝒞 k →
        (𝒢 : Set (Finset (Fin 1))).IsTIntersecting t → #𝒢 ≤ #ℱ) ∧
      ¬ ∃ T : Finset (Fin 1), #T = t := by
  refine ⟨2 ^ 32, 2, 2, ∅, ∅, by positivity, by decide, by decide, by decide, ?_, ?_, ?_,
    ⟨fun _A _B _ hA ↦ (Finset.notMem_empty _ hA).elim,
      fun _M hM ↦ (Finset.notMem_empty _ hM.prop).elim⟩,
    Finset.empty_subset _, by simp,
    fun 𝒢 h𝒢 _ ↦ by simpa using Finset.card_le_card h𝒢, ?_⟩
  · have hlog4 : Real.logb 2 (2 * (2 : ℝ)) = 2 := by
      rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    push_cast
    rw [hlog4]
    norm_num
  · have hlog31 : Real.logb 2 (((2 ^ 32 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 31 := by
      rw [show ((2 ^ 32 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (31 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    rw [hlog31]
    push_cast
    norm_num
  · have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
    rw [hlog2]
    push_cast
    norm_num
  · rintro ⟨T, hT⟩
    have hle := T.card_le_univ
    rw [Fintype.card_fin, hT] at hle
    omega

end RestrictionLowerBound

end Papers.arxiv_2311_02246

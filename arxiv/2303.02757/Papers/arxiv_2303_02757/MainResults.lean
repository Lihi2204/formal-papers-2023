module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Preechaya Sanyatit,
   "Union vertex-distinguishing edge colorings", arXiv:2303.02757 (v1),
   https://arxiv.org/abs/2303.02757v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02757.Defs
public import Papers.arxiv_2303_02757.OneStarForest
public import Papers.arxiv_2303_02757.PowerSetPartition

/-!
# Main Results on Union Vertex-Distinguishing Edge Colorings

This module completes the resolution of the union vertex-distinguishing chromatic index problem
for finite graphs without connected components of order at most two inside
`namespace Papers.arxiv_2303_02757`.

Combining the canonical `1`-star model and spanning `1`-star forest decomposition from
`OneStarForest.lean` with the power-set star-forest partitions from `PowerSetPartition.lean` and
the gluing and subgraph-extension bounds recalled in `Defs.lean`, we prove:

1. Every ordered set star `A` on `Fin (d + l + 1)` (`2 ≤ d`, `l ≤ d`) is realized as the induced
   union vertex coloring of `oneStarModelLabeling A` on `oneStarModel d l`, and hence every finite
   `1`-star `G` realizes any `(Nat.card V)`-set-star as its vertex-color image.
2. Every finite forest `F` of `1`-stars has exact union vertex-distinguishing chromatic index
   `⌈Real.logb 2 (Nat.card V + 1)⌉₊ = Nat.clog 2 (Nat.card V + 1)`.
3. Every finite graph `G` without connected components of order at most two satisfies
   `unionChromaticIndex G ∈ {⌈Real.logb 2 (Nat.card V + 1)⌉₊, ⌈Real.logb 2 (Nat.card V + 1)⌉₊ + 1}`.
4. When the empty set is permitted as an edge color, every finite graph `G` without connected
   components of order at most two achieves the optimal value
   `emptyAllowedUnionChromaticIndex G = Nat.clog 2 (Nat.card V)` (and `⌈Real.logb 2 (Nat.card V)⌉₊`
   when `V` is nonempty).
5. Every forest of `1`-stars satisfies `SatisfiesForestUnionChromatic`, specializing the open
   conjecture `ForestUnionChromaticConjecture`.
6. Concrete intended-domain witnesses demonstrate non-vacuity, attainment of both values in the
   main two-element set (`pathGraph 3` vs. `⊤ : SimpleGraph (Fin 3)`), disconnected multi-component
   realization (`(pathGraph 3) ⊕g (pathGraph 4)`), and sharpness of the component-order lower bound
   `3 ≤ Nat.card C` (`⊥ : SimpleGraph (Fin 1)` and `⊤ : SimpleGraph (Fin 2)`).

## Main declarations

- `Papers.arxiv_2303_02757.oneStarModelLabeling` and
  `Papers.arxiv_2303_02757.unionVertexColoring_oneStarModelLabeling`: explicit edge labeling on
  `oneStarModel d l` realizing an ordered set star as its union vertex coloring, with
  `Papers.arxiv_2303_02757.IsOneStar.exists_edgeLabeling_range_eq` and
  `Papers.arxiv_2303_02757.IsOneStar.exists_isUnionVertexDistinguishing_range_eq`.
- `Papers.arxiv_2303_02757.IsOneStarForest.unionChromaticIndex_eq_clog` and
  `Papers.arxiv_2303_02757.IsOneStarForest.unionChromaticIndex_eq`: exact union
  vertex-distinguishing chromatic index of a finite forest of `1`-stars.
- `Papers.arxiv_2303_02757.unionChromaticIndex_mem_clog_pair`,
  `Papers.arxiv_2303_02757.unionChromaticIndex_mem_ceil_logb_pair`, and
  `Papers.arxiv_2303_02757.unionChromaticIndex_mem_ceil_logb_pair_of_not_exists_le_two`:
  two-value theorem for `unionChromaticIndex` on finite graphs without components of order at
  most two.
- `Papers.arxiv_2303_02757.IsOneStarForest.emptyAllowedUnionChromaticIndex_eq_clog`,
  `Papers.arxiv_2303_02757.emptyAllowedUnionChromaticIndex_eq_clog`,
  `Papers.arxiv_2303_02757.emptyAllowedUnionChromaticIndex_eq_ceil_logb`, and
  `Papers.arxiv_2303_02757.emptyAllowedUnionChromaticIndex_eq_ceil_logb_of_not_exists_le_two`:
  exact empty-allowed union vertex-distinguishing chromatic index.
- `Papers.arxiv_2303_02757.IsOneStarForest.satisfiesForestUnionChromatic`: unconditional
  verification of `SatisfiesForestUnionChromatic` for `1`-star forests.
- Concrete two-value, multi-component, and small-component sharpness witnesses.

## Source correspondence

Anchored to `main.tex`:

- `\label{thm:main}` (lines 117–119, proof lines 142–161): `unionChromaticIndex_mem_clog_pair`,
  `unionChromaticIndex_mem_ceil_logb_pair`, and
  `unionChromaticIndex_mem_ceil_logb_pair_of_not_exists_le_two`.
- `\label{thm:forest}` (lines 125–127, proof lines 184–213): `oneStarModelLabeling`,
  `unionVertexColoring_oneStarModelLabeling`, `IsOneStar.exists_edgeLabeling_range_eq`,
  `IsOneStar.exists_isUnionVertexDistinguishing_range_eq`,
  `IsOneStarForest.unionChromaticIndex_eq_clog`, and `IsOneStarForest.unionChromaticIndex_eq`.
- `\label{sec:conclude}` empty-set edge-coloring remark (lines 287–291):
  `IsOneStarForest.emptyAllowedUnionChromaticIndex_eq_clog`,
  `emptyAllowedUnionChromaticIndex_eq_clog`, `emptyAllowedUnionChromaticIndex_eq_ceil_logb`, and
  `emptyAllowedUnionChromaticIndex_eq_ceil_logb_of_not_exists_le_two`.
- `\label{sec:conclude}` forest conjecture (lines 106, 298–300):
  `IsOneStarForest.satisfiesForestUnionChromatic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02757

open SimpleGraph

/-! ### 1. Edge-coloring realization on 1-stars -/

/-- Edge labeling of `oneStarModel d l` assigning `A (max i k)` to each edge `i ~ k`, used to
realize an ordered set star `A` as the induced union vertex coloring. -/
def oneStarModelLabeling {α : Type*} {d l : ℕ} (A : Fin (d + l + 1) → Set α) :
    (oneStarModel d l).EdgeLabeling (Set α) :=
  EdgeLabeling.mk (fun i k _ ↦ A (max i k)) (fun i k _ ↦ by rw [max_comm])

/-- Definitional unfolding of `oneStarModelLabeling`. -/
theorem oneStarModelLabeling_def {α : Type*} {d l : ℕ} (A : Fin (d + l + 1) → Set α) :
    oneStarModelLabeling A =
      EdgeLabeling.mk (fun i k _ ↦ A (max i k)) (fun i k _ ↦ by rw [max_comm]) := by
  rfl

@[simp, grind =]
theorem oneStarModelLabeling_get {α : Type*} {d l : ℕ} (A : Fin (d + l + 1) → Set α)
    (i k : Fin (d + l + 1)) (h : (oneStarModel d l).Adj i k) :
    (oneStarModelLabeling A).get i k h = A (max i k) := by
  rfl

/-- Every edge label assigned by `oneStarModelLabeling A` belongs to `Set.range A`. -/
theorem oneStarModelLabeling_mem_range {α : Type*} {d l : ℕ} (A : Fin (d + l + 1) → Set α)
    (e : (oneStarModel d l).edgeSet) :
    oneStarModelLabeling A e ∈ Set.range A := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf i k =>
    have hik : (oneStarModel d l).Adj i k := (oneStarModel d l).mem_edgeSet.mp he
    change (oneStarModelLabeling A).get i k hik ∈ Set.range A
    rw [oneStarModelLabeling_get]
    exact Set.mem_range_self _

/-- For `2 ≤ d`, `l ≤ d`, and any ordered set star `A : Fin (d + l + 1) → Set α`, the induced
union vertex coloring of `oneStarModelLabeling A` on `oneStarModel d l` equals `A` at every
vertex. -/
theorem unionVertexColoring_oneStarModelLabeling {α : Type*} {d l : ℕ} (hd : 2 ≤ d) (hl : l ≤ d)
    {A : Fin (d + l + 1) → Set α} (hA : IsOrderedSetStar A) (v : Fin (d + l + 1)) :
    (oneStarModelLabeling A).unionVertexColoring v = A v := by
  rcases oneStarModel_vert_cases v with rfl | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | hv
  · rw [← hA.iUnion_center_eq hd hl]
    ext a
    simp only [EdgeLabeling.mem_unionVertexColoring_iff, oneStarModelLabeling_get, Set.mem_union,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, h, ha⟩
      rw [max_eq_right (Fin.zero_le u)] at ha
      rcases (oneStarModel_adj_zero u).mp h with ⟨j, hj, hu⟩ | hu
      · exact .inl ⟨j, hj, (Fin.ext hu : u = ⟨2 * j + 1, by omega⟩) ▸ ha⟩
      · exact .inr ⟨u, hu, ha⟩
    · rintro (⟨j, hj, ha⟩ | ⟨k, hk, ha⟩)
      · let u : Fin (d + l + 1) := ⟨2 * j + 1, by omega⟩
        exact ⟨u, (oneStarModel_adj_zero u).mpr (.inl ⟨j, hj, rfl⟩),
          by rwa [max_eq_right (Fin.zero_le u)]⟩
      · exact ⟨k, (oneStarModel_adj_zero k).mpr (.inr hk),
          by rwa [max_eq_right (Fin.zero_le k)]⟩
  · have hv_eq : v = ⟨2 * j + 1, by omega⟩ := Fin.ext hv
    let w : Fin (d + l + 1) := ⟨2 * j + 2, by omega⟩
    have hvw : v ≤ w := Fin.le_def.mpr (by dsimp [w]; omega)
    have hunion : A v ∪ A w = A v := by
      rw [hv_eq]
      exact hA.odd_union_even_eq (by omega) (by omega)
    rw [← hunion]
    ext a
    simp only [EdgeLabeling.mem_unionVertexColoring_iff, oneStarModelLabeling_get, Set.mem_union]
    constructor
    · rintro ⟨u, h, ha⟩
      rcases (oneStarModel_adj_odd hj hv u).mp h with hu0 | hu2
      · obtain rfl : u = 0 := Fin.ext hu0
        rw [max_eq_left (Fin.zero_le v)] at ha
        exact .inl ha
      · obtain rfl : u = w := Fin.ext hu2
        rw [max_eq_right hvw] at ha
        exact .inr ha
    · rintro (ha | ha)
      · exact ⟨0, (oneStarModel_adj_odd hj hv 0).mpr (.inl rfl),
          by rwa [max_eq_left (Fin.zero_le v)]⟩
      · exact ⟨w, (oneStarModel_adj_odd hj hv w).mpr (.inr rfl),
          by rwa [max_eq_right hvw]⟩
  · let u₀ : Fin (d + l + 1) := ⟨2 * j + 1, by omega⟩
    have hu₀v : u₀ ≤ v := Fin.le_def.mpr (by dsimp [u₀]; omega)
    ext a
    simp only [EdgeLabeling.mem_unionVertexColoring_iff, oneStarModelLabeling_get]
    constructor
    · rintro ⟨u, h, ha⟩
      obtain rfl : u = u₀ := Fin.ext ((oneStarModel_adj_even hj hv u).mp h)
      rwa [max_eq_left hu₀v] at ha
    · intro ha
      exact ⟨u₀, (oneStarModel_adj_even hj hv u₀).mpr rfl, by rwa [max_eq_left hu₀v]⟩
  · ext a
    simp only [EdgeLabeling.mem_unionVertexColoring_iff, oneStarModelLabeling_get]
    constructor
    · rintro ⟨u, h, ha⟩
      obtain rfl : u = 0 := Fin.ext ((oneStarModel_adj_leaf hv u).mp h)
      rwa [max_eq_left (Fin.zero_le v)] at ha
    · intro ha
      exact ⟨0, (oneStarModel_adj_leaf hv 0).mpr rfl, by rwa [max_eq_left (Fin.zero_le v)]⟩

/-- Every finite `1`-star `G` and `(Nat.card V)`-set-star `𝒜` admit an edge labeling of `G` with
labels in `𝒜` whose induced union vertex coloring is injective and has range `𝒜`. -/
theorem IsOneStar.exists_edgeLabeling_range_eq {V α : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsOneStar G) {𝒜 : Set (Set α)} (h𝒜 : IsSetStar (Nat.card V) 𝒜) :
    ∃ C : G.EdgeLabeling (Set α),
      Function.Injective C.unionVertexColoring ∧
      Set.range C.unionVertexColoring = 𝒜 ∧
      ∀ e, C e ∈ 𝒜 := by
  obtain ⟨d, l, hd, hl, hcard, ⟨φ⟩⟩ := hG.exists_iso_oneStarModel
  rw [← hcard] at h𝒜
  obtain ⟨A, hA, rfl⟩ := isSetStar_iff.mp h𝒜
  let C : G.EdgeLabeling (Set α) := (oneStarModelLabeling A).pullback φ.toHom
  have hcol : C.unionVertexColoring = A ∘ φ := by
    ext v a
    rw [Function.comp_apply, ← unionVertexColoring_oneStarModelLabeling hd hl hA (φ v),
      ← EdgeLabeling.unionVertexColoring_pullback_iso φ (oneStarModelLabeling A) v]
  refine ⟨C, ?_, ?_, fun e ↦ oneStarModelLabeling_mem_range A (φ.toHom.mapEdgeSet e)⟩
  · rw [hcol]
    exact hA.injective.comp φ.injective
  · rw [hcol]
    exact φ.surjective.range_comp A

/-- Every finite `1`-star `G` and `(Nat.card V)`-set-star `𝒜` of nonempty sets admit a union
vertex-distinguishing edge labeling of `G` whose vertex-color range equals `𝒜`. -/
theorem IsOneStar.exists_isUnionVertexDistinguishing_range_eq {V α : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsOneStar G) {𝒜 : Set (Set α)}
    (h𝒜 : IsSetStar (Nat.card V) 𝒜) (hne : ∀ B ∈ 𝒜, B.Nonempty) :
    ∃ C : G.EdgeLabeling (Set α),
      IsUnionVertexDistinguishing C ∧ Set.range C.unionVertexColoring = 𝒜 := by
  obtain ⟨C, hinj, hrange, hedge⟩ := hG.exists_edgeLabeling_range_eq h𝒜
  refine ⟨C, EdgeLabeling.isUnionVertexDistinguishing_iff.mpr
    ⟨fun e ↦ hne _ (hedge e), fun v ↦ hne _ (hrange ▸ Set.mem_range_self v), hinj⟩, hrange⟩

/-! ### 2. Exact union vertex-distinguishing chromatic index of 1-star forests -/

private lemma sum_card_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, Nat.card c = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ c.mem_supp_iff x)

/-- Every finite forest `F` of `1`-stars has union vertex-distinguishing chromatic index
`Nat.clog 2 (Nat.card V + 1)`. -/
theorem IsOneStarForest.unionChromaticIndex_eq_clog {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : IsOneStarForest F) :
    unionChromaticIndex F = Nat.clog 2 (Nat.card V + 1) := by
  classical
  refine le_antisymm ?_ (clog_le_unionChromaticIndex F)
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk fun c ↦ c.exists_rep
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
  let k : ℕ := Nat.clog 2 (Nat.card V + 1)
  have hk_pow : Nat.card V + 1 ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two (Nat.card V + 1)
  let m : F.ConnectedComponent ⊕ Unit → ℕ :=
    Sum.elim (fun c ↦ Nat.card c) (fun _ ↦ 2 ^ k - 1 - Nat.card V)
  have hsum : ∑ i : F.ConnectedComponent ⊕ Unit, m i = 2 ^ k - 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, m, Sum.elim_inl, Sum.elim_inr]
    rw [sum_card_connectedComponent F]
    omega
  obtain ⟨𝒜, h𝒜_star, h𝒜_disj, h𝒜_union⟩ :=
    isSetStarForest_iff.mp (nonemptySubsets_isSetStarForest hsum)
  have hcomp : ∀ c : F.ConnectedComponent,
      ∃ L : c.toSimpleGraph.EdgeLabeling (Set (Fin k)),
        IsUnionVertexDistinguishing L ∧ Set.range L.unionVertexColoring = 𝒜 (.inl c) := by
    intro c
    refine (isOneStarForest_iff.mp hF c).exists_isUnionVertexDistinguishing_range_eq
      (h𝒜_star (.inl c)) fun B hB ↦ ?_
    have hmem : B ∈ {A : Set (Fin k) | A.Nonempty} :=
      h𝒜_union ▸ Set.mem_iUnion_of_mem (.inl c) hB
    exact hmem
  choose L hL_dist hL_range using hcomp
  refine UnionEdgeColorable.unionChromaticIndex_le (unionEdgeColorable_iff.mpr
    ⟨glueComponents L, isUnionVertexDistinguishing_glueComponents
      (fun c e ↦ (hL_dist c).edge_nonempty e)
      (fun c v ↦ (hL_dist c).unionVertexColoring_nonempty v)
      (fun c ↦ (hL_dist c).injective)
      fun c₁ c₂ hne ↦ ?_⟩)
  dsimp only
  rw [hL_range c₁, hL_range c₂]
  exact h𝒜_disj (Sum.inl_injective.ne hne)

/-- Every finite forest `F` of `1`-stars has union vertex-distinguishing chromatic index
`⌈Real.logb 2 (Nat.card V + 1)⌉₊`. -/
theorem IsOneStarForest.unionChromaticIndex_eq {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : IsOneStarForest F) :
    unionChromaticIndex F = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ := by
  rw [hF.unionChromaticIndex_eq_clog, ceil_logb_two_natCast_add_one]

/-! ### 3. Two-value theorem for arbitrary finite graphs without small components -/

/-- For every finite graph `G` whose connected components each have at least `3` vertices,
`unionChromaticIndex G` belongs to
`{Nat.clog 2 (Nat.card V + 1), Nat.clog 2 (Nat.card V + 1) + 1}`. -/
theorem unionChromaticIndex_mem_clog_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ∀ C : G.ConnectedComponent, 3 ≤ Nat.card C) :
    unionChromaticIndex G ∈
      ({(Nat.clog 2 (Nat.card V + 1) : ℕ∞),
        (Nat.clog 2 (Nat.card V + 1) : ℕ∞) + 1} : Set ℕ∞) := by
  let k : ℕ := Nat.clog 2 (Nat.card V + 1)
  have hlow : (k : ℕ∞) ≤ unionChromaticIndex G := clog_le_unionChromaticIndex G
  obtain ⟨F, hFG, hF⟩ := exists_spanning_isOneStarForest G hG
  have hhigh : unionChromaticIndex G ≤ (k : ℕ∞) + 1 := by
    calc
      unionChromaticIndex G ≤ unionChromaticIndex F + 1 := unionChromaticIndex_le_add_one_of_le hFG
      _ = (k : ℕ∞) + 1 := by rw [hF.unionChromaticIndex_eq_clog]
  change unionChromaticIndex G = (k : ℕ∞) ∨ unionChromaticIndex G = (k : ℕ∞) + 1
  cases hval : unionChromaticIndex G with
  | top =>
    rw [hval] at hhigh
    exact absurd (top_le_iff.mp hhigh) (ENat.natCast_ne_top (k + 1))
  | coe r =>
    rw [hval] at hlow hhigh
    have hr1 : k ≤ r := Nat.cast_le.mp hlow
    have hr2 : r ≤ k + 1 := Nat.cast_le.mp hhigh
    rcases (by omega : r = k ∨ r = k + 1) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-- For every finite graph `G` whose connected components each have at least `3` vertices,
`unionChromaticIndex G` belongs to
`{⌈Real.logb 2 (Nat.card V + 1)⌉₊, ⌈Real.logb 2 (Nat.card V + 1)⌉₊ + 1}`. -/
theorem unionChromaticIndex_mem_ceil_logb_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ∀ C : G.ConnectedComponent, 3 ≤ Nat.card C) :
    unionChromaticIndex G ∈
      ({(⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ : ℕ∞),
        (⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ : ℕ∞) + 1} : Set ℕ∞) := by
  rw [ceil_logb_two_natCast_add_one]
  exact unionChromaticIndex_mem_clog_pair hG

/-- Negated-existential form of `unionChromaticIndex_mem_ceil_logb_pair`: if `G` has no connected
component of order at most two, then `unionChromaticIndex G` belongs to
`{⌈Real.logb 2 (Nat.card V + 1)⌉₊, ⌈Real.logb 2 (Nat.card V + 1)⌉₊ + 1}`. -/
theorem unionChromaticIndex_mem_ceil_logb_pair_of_not_exists_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : ¬ ∃ C : G.ConnectedComponent, Nat.card C ≤ 2) :
    unionChromaticIndex G ∈
      ({(⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ : ℕ∞),
        (⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ : ℕ∞) + 1} : Set ℕ∞) := by
  refine unionChromaticIndex_mem_ceil_logb_pair fun C ↦ ?_
  by_contra! hlt
  exact hG ⟨C, by omega⟩

/-! ### 4. Optimal coloring when the empty set is allowed as an edge color -/

/-- Every finite forest `F` of `1`-stars has empty-allowed union vertex-distinguishing chromatic
index `Nat.clog 2 (Nat.card V)`. -/
theorem IsOneStarForest.emptyAllowedUnionChromaticIndex_eq_clog {V : Type*} [Finite V]
    {F : SimpleGraph V} (hF : IsOneStarForest F) :
    emptyAllowedUnionChromaticIndex F = Nat.clog 2 (Nat.card V) := by
  classical
  refine le_antisymm ?_ (clog_le_emptyAllowedUnionChromaticIndex F)
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk fun c ↦ c.exists_rep
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
  let k : ℕ := Nat.clog 2 (Nat.card V)
  have hk_pow : Nat.card V ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two (Nat.card V)
  let m : F.ConnectedComponent ⊕ Unit → ℕ :=
    Sum.elim (fun c ↦ Nat.card c) (fun _ ↦ 2 ^ k - Nat.card V)
  have hsum : ∑ i : F.ConnectedComponent ⊕ Unit, m i = 2 ^ k := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, m, Sum.elim_inl, Sum.elim_inr]
    rw [sum_card_connectedComponent F]
    omega
  obtain ⟨𝒜, h𝒜_star, h𝒜_disj, -⟩ :=
    isSetStarForest_iff.mp (univ_isSetStarForest hsum)
  have hcomp : ∀ c : F.ConnectedComponent,
      ∃ L : c.toSimpleGraph.EdgeLabeling (Set (Fin k)),
        Function.Injective L.unionVertexColoring ∧
        Set.range L.unionVertexColoring = 𝒜 (.inl c) := by
    intro c
    obtain ⟨L, hinj, hrange, -⟩ :=
      (isOneStarForest_iff.mp hF c).exists_edgeLabeling_range_eq (h𝒜_star (.inl c))
    exact ⟨L, hinj, hrange⟩
  choose L hL_inj hL_range using hcomp
  refine EmptyAllowedUnionColorable.emptyAllowedUnionChromaticIndex_le
    (emptyAllowedUnionColorable_iff.mpr ⟨glueComponents L,
      isEmptyAllowedUnionDistinguishing_glueComponents hL_inj fun c₁ c₂ hne ↦ ?_⟩)
  dsimp only
  rw [hL_range c₁, hL_range c₂]
  exact h𝒜_disj (Sum.inl_injective.ne hne)

/-- Every finite graph `G` whose connected components each have at least `3` vertices achieves the
optimal empty-allowed union vertex-distinguishing chromatic index `Nat.clog 2 (Nat.card V)`. -/
theorem emptyAllowedUnionChromaticIndex_eq_clog {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ∀ C : G.ConnectedComponent, 3 ≤ Nat.card C) :
    emptyAllowedUnionChromaticIndex G = Nat.clog 2 (Nat.card V) := by
  refine le_antisymm ?_ (clog_le_emptyAllowedUnionChromaticIndex G)
  obtain ⟨F, hFG, hF⟩ := exists_spanning_isOneStarForest G hG
  exact (emptyAllowedUnionChromaticIndex_le_of_le hFG).trans
    hF.emptyAllowedUnionChromaticIndex_eq_clog.le

/-- Every nonempty finite graph `G` whose connected components each have at least `3` vertices
achieves `emptyAllowedUnionChromaticIndex G = ⌈Real.logb 2 (Nat.card V)⌉₊`. -/
theorem emptyAllowedUnionChromaticIndex_eq_ceil_logb {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : ∀ C : G.ConnectedComponent, 3 ≤ Nat.card C) :
    emptyAllowedUnionChromaticIndex G = ⌈Real.logb 2 (Nat.card V : ℝ)⌉₊ := by
  rw [emptyAllowedUnionChromaticIndex_eq_clog hG, ceil_logb_two_eq_clog Nat.card_pos]

/-- Negated-existential form of `emptyAllowedUnionChromaticIndex_eq_ceil_logb`: if `G` has no
connected component of order at most two, then
`emptyAllowedUnionChromaticIndex G = ⌈Real.logb 2 (Nat.card V)⌉₊`. -/
theorem emptyAllowedUnionChromaticIndex_eq_ceil_logb_of_not_exists_le_two {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hG : ¬ ∃ C : G.ConnectedComponent, Nat.card C ≤ 2) :
    emptyAllowedUnionChromaticIndex G = ⌈Real.logb 2 (Nat.card V : ℝ)⌉₊ := by
  refine emptyAllowedUnionChromaticIndex_eq_ceil_logb fun C ↦ ?_
  by_contra! hlt
  exact hG ⟨C, by omega⟩

/-! ### 5. Verification of the open forest conjecture on 1-star forests -/

/-- Every forest of `1`-stars satisfies `SatisfiesForestUnionChromatic`. -/
theorem IsOneStarForest.satisfiesForestUnionChromatic {V : Type*} {F : SimpleGraph V}
    (hF : IsOneStarForest F) : SatisfiesForestUnionChromatic F :=
  satisfiesForestUnionChromatic_iff.mpr fun hfin _ _ ↦
    @IsOneStarForest.unionChromaticIndex_eq V hfin F hF

/-! ### 6. Intended-domain witnesses, two-value attainment, and small-component sharpness -/

/-- Every connected component of `pathGraph 3` has at least `3` vertices. -/
theorem three_le_card_connectedComponent_pathGraph_three :
    ∀ C : (pathGraph 3).ConnectedComponent, 3 ≤ Nat.card C :=
  isOneStar_pathGraph_three.isOneStarForest.three_le_card_connectedComponent

/-- The `3`-vertex path `pathGraph 3` attains the lower value `⌈Real.logb 2 (3 + 1)⌉₊ = 2` of the
two-value chromatic index bound. -/
theorem unionChromaticIndex_pathGraph_three :
    unionChromaticIndex (pathGraph 3) = 2 := by
  rw [isOneStar_pathGraph_three.isOneStarForest.unionChromaticIndex_eq_clog, Nat.card_fin]
  decide

/-- Every connected component of the triangle graph `⊤ : SimpleGraph (Fin 3)` has at least `3`
vertices. -/
theorem three_le_card_connectedComponent_top_fin_three :
    ∀ C : (⊤ : SimpleGraph (Fin 3)).ConnectedComponent, 3 ≤ Nat.card C := by
  intro C
  obtain ⟨u, hu⟩ := C.nonempty_supp
  have hall : C.supp = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦ (C.mem_supp_iff v).mpr ?_
    have hreach : (⊤ : SimpleGraph (Fin 3)).Reachable v u := by
      rcases eq_or_ne v u with rfl | hne
      · exact Reachable.rfl
      · exact ((top_adj v u).mpr hne).reachable
    exact (ConnectedComponent.eq.mpr hreach).trans hu
  rw [← C.ncard_supp, hall, Set.ncard_univ, Nat.card_fin]

/-- The triangle graph `⊤ : SimpleGraph (Fin 3)` attains the upper value
`⌈Real.logb 2 (3 + 1)⌉₊ + 1 = 3` of the two-value chromatic index bound. -/
theorem unionChromaticIndex_top_fin_three :
    unionChromaticIndex (⊤ : SimpleGraph (Fin 3)) = 3 := by
  have hmem := unionChromaticIndex_mem_clog_pair three_le_card_connectedComponent_top_fin_three
  rw [Nat.card_fin, show Nat.clog 2 (3 + 1) = 2 by decide] at hmem
  rcases hmem with h2 | h3
  · exfalso
    obtain ⟨C, hC⟩ := unionEdgeColorable_iff.mp (unionChromaticIndex_le_iff.mp h2.le)
    classical
    let s : Finset (Finset (Fin 2)) := Finset.univ.erase ∅
    let f : Fin 3 → s := fun v ↦
      ⟨(C.unionVertexColoring v).toFinset, Finset.mem_erase.mpr
        ⟨(Set.toFinset_nonempty.mpr (hC.unionVertexColoring_nonempty v)).ne_empty,
         Finset.mem_univ _⟩⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦
      hC.injective (Set.toFinset_inj.mp (Subtype.mk.inj hxy))
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by decide⟩).2
    obtain ⟨u, hu⟩ := hf_surj ⟨{0}, by decide⟩
    obtain ⟨v, hv⟩ := hf_surj ⟨{1}, by decide⟩
    have hu_set : C.unionVertexColoring u = {0} := by
      simpa [f] using congrArg (↑· : Finset (Fin 2) → Set (Fin 2)) (congrArg Subtype.val hu)
    have hv_set : C.unionVertexColoring v = {1} := by
      simpa [f] using congrArg (↑· : Finset (Fin 2) → Set (Fin 2)) (congrArg Subtype.val hv)
    have huv : u ≠ v := fun h ↦ by
      have h01 : ({0} : Set (Fin 2)) = {1} := hu_set.symm.trans ((congrArg _ h).trans hv_set)
      have h0mem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h01 ▸ Set.mem_singleton 0
      exact absurd (Set.mem_singleton_iff.mp h0mem) (by decide)
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v := (top_adj u v).mpr huv
    obtain ⟨x, hx⟩ := hC.edge_nonempty ⟨s(u, v), (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mpr hadj⟩
    change x ∈ C.get u v hadj at hx
    have hx0 : x = 0 :=
      Set.mem_singleton_iff.mp (hu_set ▸ C.subset_unionVertexColoring_left hadj hx)
    have hx1 : x = 1 :=
      Set.mem_singleton_iff.mp (hv_set ▸ C.subset_unionVertexColoring_right hadj hx)
    exact absurd (hx0.symm.trans hx1) (by decide)
  · exact h3

/-- Allowing the empty set as an edge color strictly lowers the chromatic index on `K_3` from `3`
to the optimal value `Nat.clog 2 3 = 2`. -/
theorem emptyAllowedUnionChromaticIndex_top_fin_three :
    emptyAllowedUnionChromaticIndex (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [emptyAllowedUnionChromaticIndex_eq_clog three_le_card_connectedComponent_top_fin_three,
    Nat.card_fin]
  decide

/-- The disconnected `7`-vertex graph `(pathGraph 3) ⊕g (pathGraph 4)` is a `2`-component forest
of `1`-stars of orders `3` and `4`. -/
theorem isOneStarForest_pathGraph_three_sum_four :
    IsOneStarForest ((pathGraph 3) ⊕g (pathGraph 4)) :=
  isOneStar_pathGraph_three.isOneStarForest.sum isOneStar_pathGraph_four.isOneStarForest

/-- Every connected component of `(pathGraph 3) ⊕g (pathGraph 4)` has at least `3` vertices. -/
theorem three_le_card_connectedComponent_pathGraph_three_sum_four :
    ∀ C : ((pathGraph 3) ⊕g (pathGraph 4)).ConnectedComponent, 3 ≤ Nat.card C :=
  isOneStarForest_pathGraph_three_sum_four.three_le_card_connectedComponent

/-- The disconnected `7`-vertex `1`-star forest `(pathGraph 3) ⊕g (pathGraph 4)` has exact union
vertex-distinguishing chromatic index `⌈Real.logb 2 (7 + 1)⌉₊ = 3`. -/
theorem unionChromaticIndex_pathGraph_three_sum_four :
    unionChromaticIndex ((pathGraph 3) ⊕g (pathGraph 4)) = 3 := by
  rw [isOneStarForest_pathGraph_three_sum_four.unionChromaticIndex_eq_clog,
    Nat.card_sum, Nat.card_fin, Nat.card_fin]
  decide

/-- Order-`1` sharpness witness: the `1`-vertex forest `⊥ : SimpleGraph (Fin 1)` is acyclic, yet
violating `3 ≤ Nat.card C` forces `unionChromaticIndex = ⊤`. -/
theorem isAcyclic_and_unionChromaticIndex_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).IsAcyclic ∧ unionChromaticIndex (⊥ : SimpleGraph (Fin 1)) = ⊤ := by
  refine ⟨isAcyclic_bot, unionChromaticIndex_eq_top_of_card_connectedComponent_le_two
    ⟨(⊥ : SimpleGraph (Fin 1)).connectedComponentMk 0, ?_⟩⟩
  calc
    Nat.card ((⊥ : SimpleGraph (Fin 1)).connectedComponentMk 0) ≤ Nat.card (Fin 1) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 1 := Nat.card_fin 1
    _ ≤ 2 := by decide

/-- Order-`2` sharpness witness: the `2`-vertex tree `⊤ : SimpleGraph (Fin 2)` is acyclic, yet
violating `3 ≤ Nat.card C` forces `unionChromaticIndex = ⊤`. -/
theorem isAcyclic_and_unionChromaticIndex_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsAcyclic ∧ unionChromaticIndex (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
  refine ⟨?_, unionChromaticIndex_eq_top_of_card_connectedComponent_le_two
    ⟨(⊤ : SimpleGraph (Fin 2)).connectedComponentMk 0, ?_⟩⟩
  · refine isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv hreach ↦ ?_
    have heq : (⊤ : SimpleGraph (Fin 2)).deleteEdges {s(u, v)} = ⊥ := by
      ext x y
      simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, bot_adj, iff_false, not_and,
        not_not]
      intro hxy
      fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y
      all_goals
        first
        | exact absurd rfl huv
        | exact absurd rfl hxy
        | rfl
        | exact Sym2.eq_swap
    rw [heq] at hreach
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact huv rfl
    | cons hadj _ => exact hadj
  · calc
      Nat.card ((⊤ : SimpleGraph (Fin 2)).connectedComponentMk 0) ≤ Nat.card (Fin 2) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 2 := Nat.card_fin 2

/-- Empty-allowed order-`2` sharpness witness: `⊤ : SimpleGraph (Fin 2)` has a connected component
of order `2`, forcing `emptyAllowedUnionChromaticIndex = ⊤`. -/
theorem emptyAllowedUnionChromaticIndex_top_fin_two :
    emptyAllowedUnionChromaticIndex (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
  refine emptyAllowedUnionChromaticIndex_eq_top_of_card_connectedComponent_eq_two
    ⟨(⊤ : SimpleGraph (Fin 2)).connectedComponentMk 0, ?_⟩
  have hall : ((⊤ : SimpleGraph (Fin 2)).connectedComponentMk 0).supp = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦
      (((⊤ : SimpleGraph (Fin 2)).connectedComponentMk 0).mem_supp_iff v).mpr ?_
    rcases eq_or_ne v 0 with rfl | hne
    · rfl
    · exact ConnectedComponent.eq.mpr ((top_adj v 0).mpr hne).reachable
  rw [← ConnectedComponent.ncard_supp, hall, Set.ncard_univ, Nat.card_fin]

end Papers.arxiv_2303_02757

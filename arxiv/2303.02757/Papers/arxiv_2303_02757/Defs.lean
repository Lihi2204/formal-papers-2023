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

public import PaperLib.Combinatorics.SimpleGraph.UnionChromaticIndex.Defs
public import PaperLib.Combinatorics.SimpleGraph.UnionChromaticIndex.Bounds

/-!
# Union Vertex-Distinguishing Edge Colorings: Paper-Level Definitions and Recall

This module re-exports and recalls inside `namespace Papers.arxiv_2303_02757` the foundational
definitions, lower bounds, small-component impossibility theorems, spanning-subgraph extension
lemmas, componentwise gluing constructions, and open forest conjecture from
`PaperLib.Combinatorics.SimpleGraph.UnionChromaticIndex.Defs` and
`PaperLib.Combinatorics.SimpleGraph.UnionChromaticIndex.Bounds`, together with the discrete
base-2 ceiling logarithm bridge used in `Papers.arxiv_2303_02757.MainResults`.

## Main declarations

- `Papers.arxiv_2303_02757.unionVertexColoring`,
  `Papers.arxiv_2303_02757.IsUnionVertexDistinguishing`,
  `Papers.arxiv_2303_02757.UnionEdgeColorable`, and
  `Papers.arxiv_2303_02757.unionChromaticIndex`: transparent paper-level abbreviations for
  union vertex coloring, union vertex-distinguishing edge labelings, `Fin k` union
  edge-colorability, and the `ℕ∞`-valued union vertex-distinguishing chromatic index.
- `Papers.arxiv_2303_02757.IsEmptyAllowedUnionDistinguishing`,
  `Papers.arxiv_2303_02757.EmptyAllowedUnionColorable`, and
  `Papers.arxiv_2303_02757.emptyAllowedUnionChromaticIndex`: transparent paper-level
  abbreviations for the empty-allowed variants.
- `Papers.arxiv_2303_02757.SatisfiesForestUnionChromatic` and
  `Papers.arxiv_2303_02757.ForestUnionChromaticConjecture`: transparent paper-level
  abbreviations for the open forest conjecture.
- `Papers.arxiv_2303_02757.ceil_logb_two_eq_clog` and
  `Papers.arxiv_2303_02757.ceil_logb_two_natCast_add_one`: identities equating
  `⌈Real.logb 2 ·⌉₊` with `Nat.clog 2 ·`.
- Paper-level recall theorems for small-component impossibility, counting lower bounds,
  spanning-subgraph extensions, componentwise gluing, and the forest conjecture.

## Source correspondence

Anchored to `main.tex`:

- Introduction (lines 99–107): `unionVertexColoring`, `IsUnionVertexDistinguishing`,
  `UnionEdgeColorable`, `unionChromaticIndex`,
  `not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two`,
  `unionChromaticIndex_eq_top_of_card_connectedComponent_le_two`,
  `UnionEdgeColorable.card_le_two_pow_sub_one`, and `ceil_logb_le_unionChromaticIndex`.
- `sec:proof` (lines 152–160, 185–191): `UnionEdgeColorable.add_one_of_le`,
  `unionChromaticIndex_le_add_one_of_le`, `glueComponents`, and
  `isUnionVertexDistinguishing_glueComponents`.
- `sec:conclude` (lines 287–300): `IsEmptyAllowedUnionDistinguishing`,
  `EmptyAllowedUnionColorable`, `emptyAllowedUnionChromaticIndex`,
  `not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two`,
  `ceil_logb_le_emptyAllowedUnionChromaticIndex`, `EmptyAllowedUnionColorable.of_le`,
  `isEmptyAllowedUnionDistinguishing_glueComponents`, `SatisfiesForestUnionChromatic`, and
  `ForestUnionChromaticConjecture`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2303_02757

open SimpleGraph

/-! ### 1. Transparent paper-level abbreviations -/

/-- Paper-level alias for `SimpleGraph.EdgeLabeling.unionVertexColoring`. -/
public abbrev unionVertexColoring {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) (v : V) : Set α :=
  SimpleGraph.EdgeLabeling.unionVertexColoring C v

/-- Paper-level alias for `SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing`. -/
public abbrev IsUnionVertexDistinguishing {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) : Prop :=
  SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing C

/-- Paper-level alias for `SimpleGraph.UnionEdgeColorable`. -/
public abbrev UnionEdgeColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  SimpleGraph.UnionEdgeColorable G k

/-- Paper-level alias for `SimpleGraph.unionChromaticIndex`. -/
public noncomputable abbrev unionChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  SimpleGraph.unionChromaticIndex G

/-- Paper-level alias for `SimpleGraph.EdgeLabeling.IsEmptyAllowedUnionDistinguishing`. -/
public abbrev IsEmptyAllowedUnionDistinguishing {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) : Prop :=
  SimpleGraph.EdgeLabeling.IsEmptyAllowedUnionDistinguishing C

/-- Paper-level alias for `SimpleGraph.EmptyAllowedUnionColorable`. -/
public abbrev EmptyAllowedUnionColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  SimpleGraph.EmptyAllowedUnionColorable G k

/-- Paper-level alias for `SimpleGraph.emptyAllowedUnionChromaticIndex`. -/
public noncomputable abbrev emptyAllowedUnionChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  SimpleGraph.emptyAllowedUnionChromaticIndex G

/-- Paper-level alias for `SimpleGraph.SatisfiesForestUnionChromatic`. -/
public abbrev SatisfiesForestUnionChromatic {V : Type*} (F : SimpleGraph V) : Prop :=
  SimpleGraph.SatisfiesForestUnionChromatic F

/-- Paper-level alias for `SimpleGraph.ForestUnionChromaticConjecture`. -/
public abbrev ForestUnionChromaticConjecture : Prop :=
  SimpleGraph.ForestUnionChromaticConjecture

/-- Paper-level alias for `SimpleGraph.EdgeLabeling.glueComponents`. -/
public noncomputable abbrev glueComponents {V α : Type*} {G : SimpleGraph V}
    (L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α)) :
    G.EdgeLabeling (Set α) :=
  SimpleGraph.EdgeLabeling.glueComponents L

/-! ### 2. Base-2 ceiling logarithm bridge -/

/-- For every positive natural number `m`, the real ceiling base-2 logarithm `⌈Real.logb 2 m⌉₊`
equals the discrete ceiling logarithm `Nat.clog 2 m`. -/
theorem ceil_logb_two_eq_clog {m : ℕ} (hm : 0 < m) :
    ⌈Real.logb 2 (m : ℝ)⌉₊ = Nat.clog 2 m := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hm', Real.rpow_natCast,
    ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, Nat.cast_le, Nat.clog_le_iff_le_pow Nat.one_lt_two]

/-- For every natural number `n`, `⌈Real.logb 2 ((n : ℝ) + 1)⌉₊` equals `Nat.clog 2 (n + 1)`. -/
theorem ceil_logb_two_natCast_add_one (n : ℕ) :
    ⌈Real.logb 2 ((n : ℝ) + 1)⌉₊ = Nat.clog 2 (n + 1) := by
  rw [← Nat.cast_add_one]
  exact ceil_logb_two_eq_clog (Nat.succ_pos n)

/-! ### 3. Recall of impossibility, lower-bound, extension, gluing, and conjecture theorems -/

/-- Recall of `SimpleGraph.not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two`.
-/
theorem not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two {V α : Type*}
    {G : SimpleGraph V} {L : G.EdgeLabeling (Set α)}
    (hC : ∃ C : G.ConnectedComponent, ENat.card C ≤ 2) :
    ¬ IsUnionVertexDistinguishing L :=
  SimpleGraph.not_isUnionVertexDistinguishing_of_enatCard_connectedComponent_le_two hC

/-- Recall of `SimpleGraph.unionChromaticIndex_eq_top_of_card_connectedComponent_le_two`. -/
theorem unionChromaticIndex_eq_top_of_card_connectedComponent_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hC : ∃ C : G.ConnectedComponent, Nat.card C ≤ 2) :
    unionChromaticIndex G = ⊤ :=
  SimpleGraph.unionChromaticIndex_eq_top_of_card_connectedComponent_le_two hC

/-- Recall of
`SimpleGraph.not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two`. -/
theorem not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two
    {V α : Type*} {G : SimpleGraph V} {L : G.EdgeLabeling (Set α)}
    (hC : ∃ C : G.ConnectedComponent, ENat.card C = 2) :
    ¬ IsEmptyAllowedUnionDistinguishing L :=
  SimpleGraph.not_isEmptyAllowedUnionDistinguishing_of_enatCard_connectedComponent_eq_two hC

/-- Recall of
`SimpleGraph.emptyAllowedUnionChromaticIndex_eq_top_of_card_connectedComponent_eq_two`. -/
theorem emptyAllowedUnionChromaticIndex_eq_top_of_card_connectedComponent_eq_two {V : Type*}
    [Finite V] {G : SimpleGraph V} (hC : ∃ C : G.ConnectedComponent, Nat.card C = 2) :
    emptyAllowedUnionChromaticIndex G = ⊤ :=
  SimpleGraph.emptyAllowedUnionChromaticIndex_eq_top_of_card_connectedComponent_eq_two hC

/-- Recall of `SimpleGraph.UnionEdgeColorable.card_le_two_pow_sub_one`. -/
theorem UnionEdgeColorable.card_le_two_pow_sub_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : UnionEdgeColorable G k) : Nat.card V ≤ 2 ^ k - 1 :=
  SimpleGraph.UnionEdgeColorable.card_le_two_pow_sub_one h

/-- Recall of `SimpleGraph.UnionEdgeColorable.clog_le`. -/
theorem UnionEdgeColorable.clog_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : UnionEdgeColorable G k) : Nat.clog 2 (Nat.card V + 1) ≤ k :=
  SimpleGraph.UnionEdgeColorable.clog_le h

/-- Recall of `SimpleGraph.clog_le_unionChromaticIndex`. -/
theorem clog_le_unionChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Nat.clog 2 (Nat.card V + 1) : ℕ∞) ≤ unionChromaticIndex G :=
  SimpleGraph.clog_le_unionChromaticIndex G

/-- Recall of `SimpleGraph.ceil_logb_le_unionChromaticIndex`. -/
theorem ceil_logb_le_unionChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ : ℕ∞) ≤ unionChromaticIndex G :=
  SimpleGraph.ceil_logb_le_unionChromaticIndex G

/-- Recall of `SimpleGraph.EmptyAllowedUnionColorable.card_le_two_pow`. -/
theorem EmptyAllowedUnionColorable.card_le_two_pow {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : EmptyAllowedUnionColorable G k) : Nat.card V ≤ 2 ^ k :=
  SimpleGraph.EmptyAllowedUnionColorable.card_le_two_pow h

/-- Recall of `SimpleGraph.EmptyAllowedUnionColorable.clog_le`. -/
theorem EmptyAllowedUnionColorable.clog_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : EmptyAllowedUnionColorable G k) : Nat.clog 2 (Nat.card V) ≤ k :=
  SimpleGraph.EmptyAllowedUnionColorable.clog_le h

/-- Recall of `SimpleGraph.clog_le_emptyAllowedUnionChromaticIndex`. -/
theorem clog_le_emptyAllowedUnionChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Nat.clog 2 (Nat.card V) : ℕ∞) ≤ emptyAllowedUnionChromaticIndex G :=
  SimpleGraph.clog_le_emptyAllowedUnionChromaticIndex G

/-- Recall of `SimpleGraph.ceil_logb_le_emptyAllowedUnionChromaticIndex`. -/
theorem ceil_logb_le_emptyAllowedUnionChromaticIndex {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (⌈Real.logb 2 (Nat.card V : ℝ)⌉₊ : ℕ∞) ≤ emptyAllowedUnionChromaticIndex G :=
  SimpleGraph.ceil_logb_le_emptyAllowedUnionChromaticIndex G

/-- Recall of `SimpleGraph.UnionEdgeColorable.add_one_of_le`. -/
theorem UnionEdgeColorable.add_one_of_le {V : Type*} {F G : SimpleGraph V} (hle : F ≤ G)
    {k : ℕ} (hF : UnionEdgeColorable F k) : UnionEdgeColorable G (k + 1) :=
  SimpleGraph.UnionEdgeColorable.add_one_of_le hle hF

/-- Recall of `SimpleGraph.unionChromaticIndex_le_add_one_of_le`. -/
theorem unionChromaticIndex_le_add_one_of_le {V : Type*} {F G : SimpleGraph V} (hle : F ≤ G) :
    unionChromaticIndex G ≤ unionChromaticIndex F + 1 :=
  SimpleGraph.unionChromaticIndex_le_add_one_of_le hle

/-- Recall of `SimpleGraph.EmptyAllowedUnionColorable.of_le`. -/
theorem EmptyAllowedUnionColorable.of_le {V : Type*} {F G : SimpleGraph V} (hle : F ≤ G)
    {k : ℕ} (hF : EmptyAllowedUnionColorable F k) : EmptyAllowedUnionColorable G k :=
  SimpleGraph.EmptyAllowedUnionColorable.of_le hle hF

/-- Recall of `SimpleGraph.emptyAllowedUnionChromaticIndex_le_of_le`. -/
theorem emptyAllowedUnionChromaticIndex_le_of_le {V : Type*} {F G : SimpleGraph V}
    (hle : F ≤ G) :
    emptyAllowedUnionChromaticIndex G ≤ emptyAllowedUnionChromaticIndex F :=
  SimpleGraph.emptyAllowedUnionChromaticIndex_le_of_le hle

/-- Recall of `SimpleGraph.EdgeLabeling.isUnionVertexDistinguishing_glueComponents`. -/
theorem isUnionVertexDistinguishing_glueComponents {V α : Type*}
    {G : SimpleGraph V} {L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α)}
    (he : ∀ c e, (L c e).Nonempty)
    (hv : ∀ c v, ((L c).unionVertexColoring v).Nonempty)
    (hinj : ∀ c, Function.Injective (L c).unionVertexColoring)
    (hdisj : Pairwise fun c₁ c₂ ↦
      Disjoint (Set.range (L c₁).unionVertexColoring) (Set.range (L c₂).unionVertexColoring)) :
    IsUnionVertexDistinguishing (glueComponents L) :=
  SimpleGraph.EdgeLabeling.isUnionVertexDistinguishing_glueComponents he hv hinj hdisj

/-- Recall of `SimpleGraph.EdgeLabeling.isEmptyAllowedUnionDistinguishing_glueComponents`. -/
theorem isEmptyAllowedUnionDistinguishing_glueComponents {V α : Type*}
    {G : SimpleGraph V} {L : ∀ c : G.ConnectedComponent, c.toSimpleGraph.EdgeLabeling (Set α)}
    (hinj : ∀ c, Function.Injective (L c).unionVertexColoring)
    (hdisj : Pairwise fun c₁ c₂ ↦
      Disjoint (Set.range (L c₁).unionVertexColoring) (Set.range (L c₂).unionVertexColoring)) :
    IsEmptyAllowedUnionDistinguishing (glueComponents L) :=
  SimpleGraph.EdgeLabeling.isEmptyAllowedUnionDistinguishing_glueComponents hinj hdisj

/-- Recall of `SimpleGraph.satisfiesForestUnionChromatic_def`. -/
theorem satisfiesForestUnionChromatic_def {V : Type*} (F : SimpleGraph V) :
    SatisfiesForestUnionChromatic F ↔
      (Finite V → F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
        unionChromaticIndex F = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊) :=
  SimpleGraph.satisfiesForestUnionChromatic_def F

/-- Recall of `SimpleGraph.satisfiesForestUnionChromatic_iff`. -/
theorem satisfiesForestUnionChromatic_iff {V : Type*} {F : SimpleGraph V} :
    SatisfiesForestUnionChromatic F ↔
      (Finite V → F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
        unionChromaticIndex F = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊) :=
  SimpleGraph.satisfiesForestUnionChromatic_iff

/-- Recall of `SimpleGraph.Iso.satisfiesForestUnionChromatic_iff`. -/
theorem iso_satisfiesForestUnionChromatic_iff {V : Type u} {V' : Type v}
    {F : SimpleGraph V} {F' : SimpleGraph V'} (f : F ≃g F') :
    SatisfiesForestUnionChromatic F ↔ SatisfiesForestUnionChromatic F' :=
  SimpleGraph.Iso.satisfiesForestUnionChromatic_iff f

/-- Recall of `SimpleGraph.forestUnionChromaticConjecture_def`. -/
theorem forestUnionChromaticConjecture_def :
    ForestUnionChromaticConjecture ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), SatisfiesForestUnionChromatic F :=
  SimpleGraph.forestUnionChromaticConjecture_def

/-- Recall of `SimpleGraph.forestUnionChromaticConjecture_iff_forall_finite`. -/
theorem forestUnionChromaticConjecture_iff_forall_finite :
    ForestUnionChromaticConjecture ↔
      ∀ {V : Type u} [Finite V] (F : SimpleGraph V),
        F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
          unionChromaticIndex F = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ :=
  SimpleGraph.forestUnionChromaticConjecture_iff_forall_finite

end Papers.arxiv_2303_02757

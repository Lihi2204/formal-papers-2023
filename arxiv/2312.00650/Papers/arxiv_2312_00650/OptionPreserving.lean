module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00650.Basic

import Mathlib.Tactic.FinCases

/-!
# Option-Preserving Maps, Valuations, and Image Rulegraphs

This module formalizes option-preserving maps, source-preserving maps, valuations, and image
rulegraphs and gamegraphs from `arXiv:2312.00650`:

1. **Option-preserving and source-preserving maps**: `IsOptionPreserving`, identity and
   composition laws, faithful digraph-homomorphism implication, `IsSourcePreserving`, and
   equivalence of source preservation and surjectivity for option-preserving gamegraph maps.
2. **Counterexamples on infinite rulegraphs and faithfulness**: infinite counterexamples showing
   that option-preserving rulegraph maps mapping sources injectively or bijectively onto sources
   need not be surjective, together with a faithful digraph homomorphism that is neither option
   preserving nor valuation preserving.
3. **Image rulegraphs, image gamegraphs, and subgamegraph restrictions**: `Rulegraph.image`,
   `Gamegraph.image`, surjective option-preserving factorizations onto images, and restriction of
   option-preserving rulegraph maps to subgamegraphs.
4. **Valuations and preservation**: `IsValuation`, `valuationOf`, uniqueness by well-founded
   induction, valuation instances (`nimNumber`, `normalOutcome`, `misereOutcome`, `fbd`, `minDist`),
   universal preservation along option-preserving maps, and the mouse-in-maze non-valuation
   counterexample.

Concrete game-theoretic morphisms (multi-pile NIM, Wythoff, Grundy's game from `7`, and
geodetic achievement on grid graphs) are formalized in `Papers.arxiv-2312.00650.Examples`.

## Main declarations

- `IsOptionPreserving`, `isOptionPreserving_implies_faithful_hom`
- `IsSourcePreserving`, `isSourcePreserving_iff_surjective`
- `figOptDom`, `figOptCod`, `figOptMap`
- `fig7LeftDom`, `fig7LeftCod`, `fig7LeftMap`, `fig7RightDom`, `fig7RightCod`, `fig7RightMap`
- `fig9Dom`, `fig9Cod`, `fig9Map`
- `Rulegraph.image`, `Gamegraph.image`, `IsOptionPreserving.subgamegraphMap`
- `IsValuation`, `valuationOf`, `eq_of_isOptionPreserving_of_isValuation`,
  `gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving`, `Rulegraph.minDist`
- `mouseMaze`, `mouseTerm`, `mouseOutcome`, `mouseOutcome_not_valuation`, `mouseQuotient`

## Source correspondence

- `main.tex`:
  - Option-preserving and source-preserving maps: `IsOptionPreserving`, `IsSourcePreserving`,
    `\label{fig:OptPreserving}` (`figOptDom`, `figOptCod`, `figOptMap`),
    `\label{prop:sourceIffSurj}` (`isSourcePreserving_iff_surjective`).
  - Infinite counterexamples: `fig7LeftDom`, `fig7LeftCod`, `fig7LeftMap`,
    `fig7RightDom`, `fig7RightCod`, `fig7RightMap`.
  - Valuations (`\label{prop:nim preserving}` and corollary): `IsValuation`, `valuationOf`,
    `muPlus`, `muMinus`, `Rulegraph.minDist`, `eq_of_isOptionPreserving_of_isValuation`,
    `gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving`.
  - Mouse in a maze: `mouseMaze`, `mouseTerm`,
    `mouseOutcome`, `mouseOutcome_not_valuation`, `mouseQuotient`.
  - Faithful digraph homomorphism implication and counterexample:
    `isOptionPreserving_implies_faithful_hom`, `fig9Dom`, `fig9Cod`, `fig9Map`.
  - Image rulegraphs and gamegraphs: `isRulegraph_induce_range`,
    `isGamegraph_induce_range`, `Rulegraph.image`, `Gamegraph.image`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2312_00650

universe u

/-! ### 1. Option-preserving and source-preserving maps -/

section OptionAndSourcePreserving

/-- A digraph map `α : V → W` is *option preserving* if `D.outNeighborSet (α p)` equals
`α '' C.outNeighborSet p` for every vertex `p : V`. -/
def IsOptionPreserving {V W : Type*} (C : Digraph V) (D : Digraph W) (α : V → W) : Prop :=
  ∀ p : V, D.outNeighborSet (α p) = α '' C.outNeighborSet p

/-- Definitional unfolding of `IsOptionPreserving`. -/
lemma isOptionPreserving_def {V W : Type*} (C : Digraph V) (D : Digraph W) (α : V → W) :
    IsOptionPreserving C D α = ∀ p : V, D.outNeighborSet (α p) = α '' C.outNeighborSet p := rfl

/-- Characterization of `IsOptionPreserving`. -/
@[grind =] theorem isOptionPreserving_iff {V W : Type*} {C : Digraph V} {D : Digraph W}
    {α : V → W} :
    IsOptionPreserving C D α ↔ ∀ p : V, D.outNeighborSet (α p) = α '' C.outNeighborSet p := .rfl

/-- An option-preserving map `α : R → S` satisfies `S.opt (α p) = α '' R.opt p`. -/
theorem IsOptionPreserving.opt_eq {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    S.opt (α p) = α '' R.opt p := hα p

/-- The identity map on any digraph is option preserving. -/
@[simp] theorem isOptionPreserving_id {V : Type*} (D : Digraph V) :
    IsOptionPreserving D D id := fun p ↦ by simp

/-- The composition of two option-preserving maps is option preserving. -/
theorem IsOptionPreserving.comp {U V W : Type*} {B : Digraph U} {C : Digraph V} {D : Digraph W}
    {β : V → W} {α : U → V} (hβ : IsOptionPreserving C D β)
    (hα : IsOptionPreserving B C α) : IsOptionPreserving B D (β ∘ α) := fun p ↦ by
  rw [Function.comp_apply, hβ (α p), hα p, Set.image_image]; rfl

/-- Every digraph isomorphism is option preserving. -/
theorem Digraph.Iso.isOptionPreserving {V W : Type*} {C : Digraph V} {D : Digraph W}
    (φ : C.Iso D) : IsOptionPreserving C D φ := fun p ↦ φ.outNeighborSet_apply p

/-- An option-preserving map preserves adjacency (`C.Adj p q → D.Adj (α p) (α q)`). -/
theorem IsOptionPreserving.map_adj {V W : Type*} {C : Digraph V} {D : Digraph W} {α : V → W}
    (hα : IsOptionPreserving C D α) {p q : V} (hpq : C.Adj p q) : D.Adj (α p) (α q) := by
  change α q ∈ D.outNeighborSet (α p)
  rw [hα p]
  exact ⟨q, hpq, rfl⟩

/-- If `α : C → D` is option preserving and `D.Adj (α p) (α q)`, then some option `r` of `p`
satisfies `α q = α r`. -/
theorem IsOptionPreserving.exists_adj_of_map_adj {V W : Type*} {C : Digraph V} {D : Digraph W}
    {α : V → W} (hα : IsOptionPreserving C D α) {p q : V} (hpq : D.Adj (α p) (α q)) :
    ∃ r : V, C.Adj p r ∧ α q = α r := by
  have hmem : α q ∈ α '' C.outNeighborSet p := by rw [← hα p]; exact hpq
  obtain ⟨r, hpr, hrq⟩ := hmem
  exact ⟨r, hpr, hrq.symm⟩

/-- Every option-preserving digraph map is a faithful digraph homomorphism: it preserves arcs and
every arc between image vertices is the image of an arc from the same preimage source. -/
theorem isOptionPreserving_implies_faithful_hom {V W : Type*} {C : Digraph V} {D : Digraph W}
    {α : V → W} (hα : IsOptionPreserving C D α) :
    (∀ {p q : V}, C.Adj p q → D.Adj (α p) (α q)) ∧
      (∀ {p q : V}, D.Adj (α p) (α q) → ∃ r : V, C.Adj p r ∧ α q = α r) :=
  ⟨fun h ↦ hα.map_adj h, fun h ↦ hα.exists_adj_of_map_adj h⟩

/-- Option-preserving maps preserve and reflect sinks at image vertices. -/
theorem IsOptionPreserving.isSink_iff {V W : Type*} {C : Digraph V} {D : Digraph W} {α : V → W}
    (hα : IsOptionPreserving C D α) (p : V) : D.IsSink (α p) ↔ C.IsSink p := by
  rw [Digraph.isSink_iff_outNeighborSet_eq_empty, Digraph.isSink_iff_outNeighborSet_eq_empty,
    hα p, Set.image_eq_empty]

/-- Option-preserving maps preserve reflexive-transitive reachability (subpositions). -/
theorem IsOptionPreserving.reflTransGen {V W : Type*} {C : Digraph V} {D : Digraph W} {α : V → W}
    (hα : IsOptionPreserving C D α) {p q : V} (hpq : Relation.ReflTransGen C.Adj p q) :
    Relation.ReflTransGen D.Adj (α p) (α q) := by
  induction hpq with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hα.map_adj hstep)

/-- A gamegraph map `α : G → H` is *source preserving* if it sends `G.start` to `H.start`. -/
def IsSourcePreserving (G H : Gamegraph.{u}) (α : G → H) : Prop :=
  α G.start = H.start

/-- Definitional unfolding of `IsSourcePreserving`. -/
lemma isSourcePreserving_def (G H : Gamegraph.{u}) (α : G → H) :
    IsSourcePreserving G H α = (α G.start = H.start) := rfl

/-- Characterization of `IsSourcePreserving`. -/
@[grind =] theorem isSourcePreserving_iff {G H : Gamegraph.{u}} {α : G → H} :
    IsSourcePreserving G H α ↔ α G.start = H.start := .rfl

/-- The identity map on any gamegraph is source preserving. -/
theorem isSourcePreserving_id (G : Gamegraph.{u}) : IsSourcePreserving G G id := rfl

/-- The composition of two source-preserving gamegraph maps is source preserving. -/
theorem IsSourcePreserving.comp {G H K : Gamegraph.{u}} {β : H → K} {α : G → H}
    (hβ : IsSourcePreserving H K β) (hα : IsSourcePreserving G H α) :
    IsSourcePreserving G K (β ∘ α) := by
  rw [isSourcePreserving_iff, Function.comp_apply, hα, hβ]

/-- An option-preserving gamegraph map is source preserving iff it is surjective. -/
theorem isSourcePreserving_iff_surjective {G H : Gamegraph.{u}} {α : G → H}
    (hα : IsOptionPreserving G.digraph H.digraph α) :
    IsSourcePreserving G H α ↔ Function.Surjective α := by
  constructor
  · intro hsrc y
    have hreach : Relation.ReflTransGen H.digraph.Adj H.start y := H.reachable y
    have hstart : H.start ∈ Set.range α := ⟨G.start, hsrc⟩
    induction hreach with
    | refl => exact hstart
    | @tail b c _ hbc ih =>
      obtain ⟨p, rfl⟩ := ih
      have hmem : c ∈ α '' G.digraph.outNeighborSet p := by rw [← hα p]; exact hbc
      obtain ⟨q, -, rfl⟩ := hmem
      exact ⟨q, rfl⟩
  · intro hsurj
    obtain ⟨q, hq⟩ := hsurj H.start
    by_cases hqg : q = G.start
    · rw [isSourcePreserving_iff, ← hqg]; exact hq
    · have hnsrc : ¬ G.digraph.IsSource q := by rwa [G.isSource_iff_eq_start]
      rw [Digraph.isSource_iff] at hnsrc; push Not at hnsrc
      obtain ⟨p, hpq⟩ := hnsrc
      exact (H.isSource_start (α p) (hq ▸ hα.map_adj hpq)).elim

/-- Three-vertex rulegraph `1 → 0, 2 → 0` with two sources. -/
def figOptDom : Rulegraph.{0} where
  carrier := Fin 3
  digraph := ⟨fun u v ↦ v = 0 ∧ (u = 1 ∨ u = 2)⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl | rfl⟩ <;> decide

/-- Three-vertex gamegraph `2 → 1 → 0`. -/
def figOptCod : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 3
      digraph := ⟨fun u v ↦ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide }
    2
    (fun u hu ↦ by rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
    (fun s hs ↦ by
      fin_cases s
      · exact (hs 1 (.inr ⟨rfl, rfl⟩)).elim
      · exact (hs 2 (.inl ⟨rfl, rfl⟩)).elim
      · rfl)

/-- Option-preserving map from `figOptDom` into `figOptCod` sending `0 ↦ 0` and `1, 2 ↦ 1`. -/
def figOptMap : Fin 3 → Fin 3 := fun u ↦ if u = 0 then 0 else 1

/-- `figOptMap` is option preserving. -/
theorem figOptMap_isOptionPreserving :
    IsOptionPreserving figOptDom.digraph figOptCod.digraph figOptMap := by
  intro (p : Fin 3); ext (w : Fin 3)
  change ((figOptMap p = 2 ∧ w = 1) ∨ (figOptMap p = 1 ∧ w = 0)) ↔
    ∃ q : Fin 3, (q = 0 ∧ (p = 1 ∨ p = 2)) ∧ figOptMap q = w
  simp only [figOptMap]
  fin_cases p <;> fin_cases w <;> decide

end OptionAndSourcePreserving

/-! ### 2. Infinite counterexamples to surjectivity on rulegraphs -/

section InfiniteCounterexamples

/-- First rulegraph in the infinite counterexample: `Option ℕ` with arcs `some n → none`. -/
def fig7LeftDom : Rulegraph.{0} where
  carrier := Option ℕ
  digraph := ⟨fun u v ↦ (∃ n : ℕ, u = some n) ∧ v = none⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun | none => 0 | some _ => 1)
    fun {u v} ⟨⟨n, hn⟩, hv⟩ ↦ by subst hn hv; exact Nat.zero_lt_one

/-- Codomain rulegraph in the left infinite counterexample: `Option ℤ` with arcs `some k → none`. -/
def fig7LeftCod : Rulegraph.{0} where
  carrier := Option ℤ
  digraph := ⟨fun u v ↦ (∃ k : ℤ, u = some k) ∧ v = none⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure
    (f := fun | none => 0 | some _ => 1)
    fun {u v} ⟨⟨k, hk⟩, hv⟩ ↦ by subst hk hv; exact Nat.zero_lt_one

/-- Option-preserving map `Option.map Int.ofNat` from `fig7LeftDom` to `fig7LeftCod`. -/
def fig7LeftMap : Option ℕ → Option ℤ := Option.map Int.ofNat

/-- `fig7LeftMap` is option preserving. -/
theorem fig7Left_isOptionPreserving :
    IsOptionPreserving fig7LeftDom.digraph fig7LeftCod.digraph fig7LeftMap := by
  intro (p : Option ℕ); ext (w : Option ℤ)
  cases p with
  | none =>
    simp only [fig7LeftMap, Option.map_none, fig7LeftCod, fig7LeftDom]
    constructor
    · rintro ⟨⟨k, hk⟩, _⟩; cases hk
    · rintro ⟨q, ⟨⟨n, hn⟩, _⟩, _⟩; cases hn
  | some n =>
    simp only [fig7LeftMap, Option.map_some, fig7LeftCod, fig7LeftDom]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨none, ⟨⟨n, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨-, rfl⟩, rfl⟩; exact ⟨⟨n, rfl⟩, rfl⟩

/-- Sources in `fig7LeftDom` are precisely the positions `some n`. -/
theorem fig7LeftDom_isSource_iff (p : Option ℕ) :
    fig7LeftDom.digraph.IsSource p ↔ ∃ n : ℕ, p = some n := by
  cases p with
  | none =>
    refine ⟨fun h ↦ (h (some 0) ⟨⟨0, rfl⟩, rfl⟩).elim, fun ⟨n, h⟩ ↦ by cases h⟩
  | some n =>
    refine ⟨fun _ ↦ ⟨n, rfl⟩, fun _ u hu ↦ by cases hu.2⟩

/-- Sources in `fig7LeftCod` are precisely the positions `some k`. -/
theorem fig7LeftCod_isSource_iff (q : Option ℤ) :
    fig7LeftCod.digraph.IsSource q ↔ ∃ k : ℤ, q = some k := by
  cases q with
  | none =>
    refine ⟨fun h ↦ (h (some 0) ⟨⟨0, rfl⟩, rfl⟩).elim, fun ⟨k, h⟩ ↦ by cases h⟩
  | some k =>
    refine ⟨fun _ ↦ ⟨k, rfl⟩, fun _ u hu ↦ by cases hu.2⟩

/-- `fig7LeftMap` maps sources of `fig7LeftDom` injectively to sources of `fig7LeftCod`, yet fails
to be surjective (`some (-1)` is outside its range). -/
theorem fig7Left_sources_and_not_surjective :
    (∀ p : Option ℕ, fig7LeftDom.digraph.IsSource p →
      fig7LeftCod.digraph.IsSource (fig7LeftMap p)) ∧
    Set.InjOn fig7LeftMap {p : Option ℕ | fig7LeftDom.digraph.IsSource p} ∧
    some (-1 : ℤ) ∉ Set.range fig7LeftMap ∧
    ¬ Function.Surjective fig7LeftMap := by
  refine ⟨fun p hp ↦ ?_,
    fun p₁ _ p₂ _ h ↦ Option.map_injective (fun _ _ ↦ Int.ofNat.inj) h, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := (fig7LeftDom_isSource_iff p).mp hp
    exact (fig7LeftCod_isSource_iff _).mpr ⟨n, rfl⟩
  · rintro ⟨p, hp⟩
    cases p with
    | none => cases hp
    | some n =>
      change some (Int.ofNat n) = some (-1) at hp
      cases Option.some.inj hp
  · intro hsurj
    obtain ⟨p, hp⟩ := hsurj (some (-1 : ℤ))
    cases p with
    | none => cases hp
    | some n => cases Option.some.inj hp

/-- Two-position domain gamegraph `1 → 0` for the right-hand diagram of the infinite
counterexample. -/
def fig7RightDom : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 2
      digraph := ⟨fun u v ↦ u = 1 ∧ v = 0⟩
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl⟩; exact Nat.zero_lt_one }
    1
    (fun u hu ↦ by cases hu.2)
    (fun s hs ↦ by
      fin_cases s
      · exact (hs 1 ⟨rfl, rfl⟩).elim
      · rfl)

/-- Codomain rulegraph for the right-hand diagram of the infinite counterexample (`fig1Rulegraph`
from `Basic.lean`, on `Option ℕ` with `none → some 0` and `some (n + 1) → some n`). -/
abbrev fig7RightCod : Rulegraph.{0} := fig1Rulegraph

/-- Rulegraph map from `fig7RightDom` into `fig7RightCod` sending `1 ↦ none` and `0 ↦ some 0`. -/
def fig7RightMap : Fin 2 → Option ℕ := fun x ↦ if x = 0 then some 0 else none

/-- `fig7RightMap` is option preserving. -/
theorem fig7Right_isOptionPreserving :
    IsOptionPreserving fig7RightDom.digraph fig7RightCod.digraph fig7RightMap := by
  intro (p : Fin 2); ext (w : Option ℕ)
  change fig1Digraph.Adj (fig7RightMap p) w ↔
    ∃ q : Fin 2, (p = 1 ∧ q = 0) ∧ fig7RightMap q = w
  fin_cases p
  · change fig1Digraph.Adj (some 0) w ↔ _
    rw [fig1Digraph_adj_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨_, h, -⟩)
      · cases h
      · simp at h
    · rintro ⟨(q : Fin 2), ⟨hp, -⟩, -⟩; simp at hp
  · change fig1Digraph.Adj none w ↔ _
    rw [fig1Digraph_adj_iff]
    constructor
    · rintro (⟨-, rfl⟩ | ⟨_, h, -⟩)
      · exact ⟨(0 : Fin 2), ⟨rfl, rfl⟩, rfl⟩
      · cases h
    · rintro ⟨(q : Fin 2), ⟨-, rfl⟩, rfl⟩; exact .inl ⟨rfl, rfl⟩

/-- `fig7RightMap` maps sources bijectively onto sources of `fig7RightCod`, yet is not
surjective (`some 1` is not in its range). -/
theorem fig7Right_sources_bijOn_and_not_surjective :
    Set.BijOn fig7RightMap {p : Fin 2 | fig7RightDom.digraph.IsSource p}
      {q : Option ℕ | fig7RightCod.digraph.IsSource q} ∧
    some 1 ∉ Set.range fig7RightMap ∧
    ¬ Function.Surjective fig7RightMap := by
  have hdom : ∀ p : Fin 2, fig7RightDom.digraph.IsSource p ↔ p = 1 :=
    fun p ↦ fig7RightDom.isSource_iff_eq_start
  have hcod : ∀ q : Option ℕ, fig7RightCod.digraph.IsSource q ↔ q = none :=
    fig1Rulegraph_isSource_iff
  refine ⟨⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ _ ↦ ?_, fun q hq ↦ ?_⟩, ?_, ?_⟩
  · change fig7RightDom.digraph.IsSource p at hp
    rw [hdom] at hp; subst hp
    change fig7RightCod.digraph.IsSource (fig7RightMap 1)
    rw [hcod]; decide
  · change fig7RightDom.digraph.IsSource p₁ at hp₁
    change fig7RightDom.digraph.IsSource p₂ at hp₂
    rw [hdom] at hp₁ hp₂; exact hp₁.trans hp₂.symm
  · change fig7RightCod.digraph.IsSource q at hq
    rw [hcod] at hq; subst hq
    exact ⟨1, (hdom 1).mpr rfl, by decide⟩
  · rintro ⟨(p : Fin 2), hp⟩
    fin_cases p <;> simp [fig7RightMap] at hp
  · intro hsurj
    obtain ⟨(p : Fin 2), hp⟩ := hsurj (some 1)
    fin_cases p <;> simp [fig7RightMap] at hp

end InfiniteCounterexamples

/-! ### 3. Faithful digraph homomorphism counterexample -/

section FaithfulCounterexample

/-- Two-vertex domain rulegraph `1 → 0`. -/
def fig9Dom : Rulegraph.{0} where
  carrier := Fin 2
  digraph := ⟨fun u v ↦ u = 1 ∧ v = 0⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl⟩; exact Nat.zero_lt_one

/-- Four-vertex codomain rulegraph `3 → 2`, `3 → 1`, `1 → 0`. -/
def fig9Cod : Rulegraph.{0} where
  carrier := Fin 4
  digraph := ⟨fun u v ↦ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Map `1 ↦ 3`, `0 ↦ 2` from `fig9Dom` into `fig9Cod`. -/
def fig9Map : Fin 2 → Fin 4 := fun x ↦ if x = 0 then 2 else 3

/-- `fig9Map` satisfies both conclusions of the faithful-homomorphism proposition, yet is not
option preserving and preserves neither `nimNumber` nor `misereOutcome`. -/
theorem fig9_faithful_not_optPreserving_and_not_valuations :
    ((∀ {p q : Fin 2}, fig9Dom.digraph.Adj p q → fig9Cod.digraph.Adj (fig9Map p) (fig9Map q)) ∧
      (∀ {p q : Fin 2}, fig9Cod.digraph.Adj (fig9Map p) (fig9Map q) →
        ∃ r : Fin 2, fig9Dom.digraph.Adj p r ∧ fig9Map q = fig9Map r)) ∧
    ¬ IsOptionPreserving fig9Dom.digraph fig9Cod.digraph fig9Map ∧
    fig9Cod.nimNumber (fig9Map 1) ≠ fig9Dom.nimNumber (1 : Fin 2) ∧
    fig9Cod.misereOutcome (fig9Map 1) ≠ fig9Dom.misereOutcome (1 : Fin 2) := by
  have hhom : ∀ {p q : Fin 2},
      fig9Dom.digraph.Adj p q → fig9Cod.digraph.Adj (fig9Map p) (fig9Map q) := by
    intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all [fig9Dom, fig9Cod, fig9Map]
  have hback : ∀ {p q : Fin 2}, fig9Cod.digraph.Adj (fig9Map p) (fig9Map q) →
      ∃ r : Fin 2, fig9Dom.digraph.Adj p r ∧ fig9Map q = fig9Map r := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [fig9Dom, fig9Cod, fig9Map]
  have hnopt : ¬ IsOptionPreserving fig9Dom.digraph fig9Cod.digraph fig9Map := by
    intro h
    have hmem : (1 : Fin 4) ∈ fig9Cod.digraph.outNeighborSet (fig9Map (1 : Fin 2)) :=
      show fig9Cod.digraph.Adj (3 : Fin 4) (1 : Fin 4) from .inr (.inl ⟨rfl, rfl⟩)
    rw [h (1 : Fin 2)] at hmem
    obtain ⟨(r : Fin 2), -, hr⟩ := hmem
    fin_cases r
    · change (2 : Fin 4) = 1 at hr; exact absurd hr (by decide)
    · change (3 : Fin 4) = 1 at hr; exact absurd hr (by decide)
  have h0_sink : fig9Dom.digraph.IsSink (0 : Fin 2) := fun q hq ↦ by cases hq.1
  have hdom_nim0 : fig9Dom.nimNumber (0 : Fin 2) = 0 :=
    fig9Dom.nimNumber_eq_zero_of_isSink h0_sink
  have hdom_nim1 : fig9Dom.nimNumber (1 : Fin 2) = 1 := by
    refine fig9Dom.nimNumber_eq_iff.mpr ⟨fun (q : Fin 2) hq ↦ ?_, fun c hc ↦ ?_⟩
    · rcases hq with ⟨-, rfl⟩; rw [hdom_nim0]; exact zero_ne_one
    · rw [Order.lt_one_iff.mp hc]; exact ⟨(0 : Fin 2), ⟨rfl, rfl⟩, hdom_nim0⟩
  have hc0_sink : fig9Cod.digraph.IsSink (0 : Fin 4) := fun (q : Fin 4) hq ↦ by
    rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  have hc2_sink : fig9Cod.digraph.IsSink (2 : Fin 4) := fun (q : Fin 4) hq ↦ by
    rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  have hcod_nim0 : fig9Cod.nimNumber (0 : Fin 4) = 0 :=
    fig9Cod.nimNumber_eq_zero_of_isSink hc0_sink
  have hcod_nim2 : fig9Cod.nimNumber (2 : Fin 4) = 0 :=
    fig9Cod.nimNumber_eq_zero_of_isSink hc2_sink
  have hcod_nim1 : fig9Cod.nimNumber (1 : Fin 4) = 1 := by
    refine fig9Cod.nimNumber_eq_iff.mpr ⟨fun (q : Fin 4) hq ↦ ?_, fun c hc ↦ ?_⟩
    · rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩
      · simp at h
      · simp at h
      · rw [hcod_nim0]; exact zero_ne_one
    · rw [Order.lt_one_iff.mp hc]
      exact ⟨(0 : Fin 4),
        show fig9Cod.digraph.Adj (1 : Fin 4) (0 : Fin 4) from .inr (.inr ⟨rfl, rfl⟩),
        hcod_nim0⟩
  have hcod_nim3 : fig9Cod.nimNumber (3 : Fin 4) = 2 := by
    refine fig9Cod.nimNumber_eq_iff.mpr ⟨fun (q : Fin 4) hq ↦ ?_, fun c hc ↦ ?_⟩
    · rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, _⟩
      · rw [hcod_nim2]; exact fun h ↦ absurd (by exact_mod_cast h : (0 : ℕ) = 2) (by decide)
      · rw [hcod_nim1]; exact fun h ↦ absurd (by exact_mod_cast h : (1 : ℕ) = 2) (by decide)
      · simp at h
    · have h01 : c = 0 ∨ c = 1 := by
        obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hc.le
        have hm : m < 2 := Nat.cast_lt.mp hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact .inl (by simp [Nat.lt_one_iff.mp hlt])
        · exact .inr (by simp)
      rcases h01 with rfl | rfl
      · exact ⟨(2 : Fin 4), show fig9Cod.digraph.Adj (3 : Fin 4) (2 : Fin 4) from .inl ⟨rfl, rfl⟩,
          hcod_nim2⟩
      · exact ⟨(1 : Fin 4),
          show fig9Cod.digraph.Adj (3 : Fin 4) (1 : Fin 4) from .inr (.inl ⟨rfl, rfl⟩),
          hcod_nim1⟩
  have hdom_mis0 : fig9Dom.misereOutcome (0 : Fin 2) = .N :=
    misereOutcome_eq_N_of_isSink (D := fig9Dom.digraph) (hwf := fig9Dom.wellFounded_flip) h0_sink
  have hdom_mis1 : fig9Dom.misereOutcome (1 : Fin 2) = .P := by
    refine (misereOutcome_eq_P_iff_of_not_isSink (D := fig9Dom.digraph)
      (hwf := fig9Dom.wellFounded_flip) (fun h ↦ h (0 : Fin 2) ⟨rfl, rfl⟩)).mpr ?_
    intro q hq; rcases hq with ⟨-, rfl⟩
    exact hdom_mis0
  have hcod_mis0 : fig9Cod.misereOutcome (0 : Fin 4) = .N :=
    misereOutcome_eq_N_of_isSink (D := fig9Cod.digraph) (hwf := fig9Cod.wellFounded_flip) hc0_sink
  have hcod_mis1 : fig9Cod.misereOutcome (1 : Fin 4) = .P := by
    refine (misereOutcome_eq_P_iff_of_not_isSink (D := fig9Cod.digraph)
      (hwf := fig9Cod.wellFounded_flip)
      (fun h ↦ h (0 : Fin 4)
        (show fig9Cod.digraph.Adj (1 : Fin 4) (0 : Fin 4) from .inr (.inr ⟨rfl, rfl⟩)))).mpr ?_
    intro q hq
    rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩
    · simp at h
    · simp at h
    · exact hcod_mis0
  have hcod_mis3 : fig9Cod.misereOutcome (3 : Fin 4) = .N := by
    refine (misereOutcome_eq_N_iff_of_not_isSink (D := fig9Cod.digraph)
      (hwf := fig9Cod.wellFounded_flip)
      (fun h ↦ h (2 : Fin 4)
        (show fig9Cod.digraph.Adj (3 : Fin 4) (2 : Fin 4) from .inl ⟨rfl, rfl⟩))).mpr ?_
    exact ⟨(1 : Fin 4),
      show fig9Cod.digraph.Adj (3 : Fin 4) (1 : Fin 4) from .inr (.inl ⟨rfl, rfl⟩),
      hcod_mis1⟩
  refine ⟨⟨hhom, hback⟩, hnopt, ?_, ?_⟩
  · change fig9Cod.nimNumber (3 : Fin 4) ≠ fig9Dom.nimNumber (1 : Fin 2)
    rw [hcod_nim3, hdom_nim1]
    exact fun h ↦ absurd (by exact_mod_cast h : (2 : ℕ) = 1) (by decide)
  · change fig9Cod.misereOutcome (3 : Fin 4) ≠ fig9Dom.misereOutcome (1 : Fin 2)
    rw [hcod_mis3, hdom_mis1]; decide

end FaithfulCounterexample

/-! ### 4. Image rulegraphs, image gamegraphs, and subgamegraph restrictions -/

section ImageAndSubgamegraph

/-- The subdigraph induced by the range of an option-preserving map from a rulegraph is a
rulegraph. -/
theorem isRulegraph_induce_range {V W : Type*} {C : Digraph V} {D : Digraph W} {α : V → W}
    (hC : IsRulegraph C) (hα : IsOptionPreserving C D α) :
    IsRulegraph (D.induce (Set.range α)) := by
  rw [isRulegraph_iff_not_exists_infiniteWalk]
  rintro ⟨f, hf⟩
  classical
  let p0 : {v : V // α v = (f 0).1} := ⟨(f 0).2.choose, (f 0).2.choose_spec⟩
  let step : ∀ (n : ℕ) (x : {v : V // α v = (f n).1}),
      {w : V // α w = (f (n + 1)).1 ∧ C.Adj x.1 w} := fun n x ↦ by
    have hadj : D.Adj (α x.1) (f (n + 1)).1 := by
      rw [x.2]; exact Digraph.induce_adj.mp (hf n)
    have hmem : (f (n + 1)).1 ∈ α '' C.outNeighborSet x.1 := by rw [← hα x.1]; exact hadj
    exact ⟨hmem.choose, hmem.choose_spec.2, hmem.choose_spec.1⟩
  let seq : ∀ n : ℕ, {v : V // α v = (f n).1} :=
    Nat.rec p0 (fun n x ↦ ⟨(step n x).1, (step n x).2.1⟩)
  exact (isRulegraph_iff_not_exists_infiniteWalk.mp hC)
    ⟨fun n ↦ (seq n).1, fun n ↦ (step n (seq n)).2.2⟩

/-- The subdigraph induced by the range of an option-preserving map from a gamegraph is a
gamegraph. -/
theorem isGamegraph_induce_range {V W : Type*} {C : Digraph V} {D : Digraph W} {α : V → W}
    (hC : IsGamegraph C) (hα : IsOptionPreserving C D α) :
    IsGamegraph (D.induce (Set.range α)) := by
  rcases hC with ⟨hCR, s, -, -, hreach⟩
  have hR : IsRulegraph (D.induce (Set.range α)) := isRulegraph_induce_range hCR hα
  let s' : Set.range α := ⟨α s, ⟨s, rfl⟩⟩
  have hreach' : ∀ q : Set.range α,
      Relation.ReflTransGen (D.induce (Set.range α)).Adj s' q := by
    rintro ⟨_, p, rfl⟩
    induction hreach p with
    | refl => exact .refl
    | @tail x y _ hxy ih => exact ih.tail (Digraph.induce_adj.mpr (hα.map_adj hxy))
  refine ⟨hR, s', fun q hqs' ↦ hR.isAcyclic s' (TransGen.tail' (hreach' q) hqs'), ?_, hreach'⟩
  intro q hq
  cases hreach' q with
  | refl => rfl
  | @tail r _ _ hrq => exact (hq r hrq).elim

/-- The image rulegraph `R.image D α hα` induced by the range of an option-preserving map
`α : R → W` into a digraph `D`. -/
def Rulegraph.image (R : Rulegraph.{u}) {W : Type u} (D : Digraph W) (α : R → W)
    (hα : IsOptionPreserving R.digraph D α) : Rulegraph.{u} where
  carrier := Set.range α
  digraph := D.induce (Set.range α)
  wellFounded_flip := isRulegraph_induce_range R.isRulegraph hα

/-- Canonical surjective factorization of `α` onto `R.image D α hα`. -/
def Rulegraph.imageMap (R : Rulegraph.{u}) {W : Type u} (D : Digraph W) (α : R → W)
    (hα : IsOptionPreserving R.digraph D α) : R → R.image D α hα :=
  Set.rangeFactorization α

/-- `R.imageMap D α hα` is surjective. -/
theorem Rulegraph.imageMap_surjective (R : Rulegraph.{u}) {W : Type u} (D : Digraph W) (α : R → W)
    (hα : IsOptionPreserving R.digraph D α) : Function.Surjective (R.imageMap D α hα) :=
  Set.rangeFactorization_surjective

/-- `R.imageMap D α hα` is option preserving. -/
theorem Rulegraph.imageMap_isOptionPreserving (R : Rulegraph.{u}) {W : Type u} (D : Digraph W)
    (α : R → W) (hα : IsOptionPreserving R.digraph D α) :
    IsOptionPreserving R.digraph (R.image D α hα).digraph (R.imageMap D α hα) := by
  intro p; ext ⟨w, hw⟩
  constructor
  · intro hadj
    change (D.induce (Set.range α)).Adj ⟨α p, ⟨p, rfl⟩⟩ ⟨w, hw⟩ at hadj
    rw [Digraph.induce_adj] at hadj
    have hmem : w ∈ α '' R.digraph.outNeighborSet p := by rw [← hα p]; exact hadj
    obtain ⟨q, hpq, rfl⟩ := hmem
    exact ⟨q, hpq, rfl⟩
  · rintro ⟨q, hpq, hqw⟩
    change (D.induce (Set.range α)).Adj ⟨α p, ⟨p, rfl⟩⟩ ⟨w, hw⟩
    rw [Digraph.induce_adj]
    have hmem : α q ∈ D.outNeighborSet (α p) := by rw [hα p]; exact ⟨q, hpq, rfl⟩
    have hweq : α q = w := congrArg Subtype.val hqw
    exact hweq ▸ hmem

/-- The image gamegraph `G.image D α hα` induced by the range of an option-preserving map
`α : G → W` into a digraph `D`. -/
def Gamegraph.image (G : Gamegraph.{u}) {W : Type u} (D : Digraph W) (α : G → W)
    (hα : IsOptionPreserving G.digraph D α) : Gamegraph.{u} where
  toRulegraph := G.toRulegraph.image D α hα
  start := ⟨α G.start, ⟨G.start, rfl⟩⟩
  isSource_start := by
    have hreach : ∀ q : G.toRulegraph.image D α hα,
        Relation.ReflTransGen (G.toRulegraph.image D α hα).digraph.Adj
          ⟨α G.start, ⟨G.start, rfl⟩⟩ q := by
      rintro ⟨_, p, rfl⟩
      induction G.reachable p with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail (Digraph.induce_adj.mpr (hα.map_adj hxy))
    intro q hqs
    exact (G.toRulegraph.image D α hα).isAcyclic ⟨α G.start, ⟨G.start, rfl⟩⟩
      (TransGen.tail' (hreach q) hqs)
  unique_source := by
    have hreach : ∀ q : G.toRulegraph.image D α hα,
        Relation.ReflTransGen (G.toRulegraph.image D α hα).digraph.Adj
          ⟨α G.start, ⟨G.start, rfl⟩⟩ q := by
      rintro ⟨_, p, rfl⟩
      induction G.reachable p with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail (Digraph.induce_adj.mpr (hα.map_adj hxy))
    intro q hq
    cases hreach q with
    | refl => rfl
    | @tail r _ _ hrq => exact (hq r hrq).elim
  reachable := by
    rintro ⟨_, p, rfl⟩
    induction G.reachable p with
    | refl => exact .refl
    | @tail x y _ hxy ih => exact ih.tail (Digraph.induce_adj.mpr (hα.map_adj hxy))

/-- Canonical surjective factorization of `α` onto `G.image D α hα`. -/
def Gamegraph.imageMap (G : Gamegraph.{u}) {W : Type u} (D : Digraph W) (α : G → W)
    (hα : IsOptionPreserving G.digraph D α) : G → G.image D α hα :=
  Set.rangeFactorization α

/-- `G.imageMap D α hα` is surjective. -/
theorem Gamegraph.imageMap_surjective (G : Gamegraph.{u}) {W : Type u} (D : Digraph W) (α : G → W)
    (hα : IsOptionPreserving G.digraph D α) : Function.Surjective (G.imageMap D α hα) :=
  Set.rangeFactorization_surjective

/-- `G.imageMap D α hα` is option preserving. -/
theorem Gamegraph.imageMap_isOptionPreserving (G : Gamegraph.{u}) {W : Type u} (D : Digraph W)
    (α : G → W) (hα : IsOptionPreserving G.digraph D α) :
    IsOptionPreserving G.digraph (G.image D α hα).digraph (G.imageMap D α hα) :=
  G.toRulegraph.imageMap_isOptionPreserving D α hα

/-- `G.imageMap D α hα` is source preserving. -/
theorem Gamegraph.imageMap_isSourcePreserving (G : Gamegraph.{u}) {W : Type u} (D : Digraph W)
    (α : G → W) (hα : IsOptionPreserving G.digraph D α) :
    IsSourcePreserving G (G.image D α hα) (G.imageMap D α hα) := rfl

/-- Restriction of an option-preserving map `α : R → S` to a subgamegraph `R.subgamegraph p →
S.subgamegraph (α p)`. -/
def IsOptionPreserving.subgamegraphMap {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    R.subgamegraph p → S.subgamegraph (α p) :=
  fun x ↦ S.subgamegraphMk (α (R.subgamegraphVal x))
    (hα.reflTransGen (R.subgamegraphProp x))

/-- The subgamegraph restriction of an option-preserving map is option preserving. -/
theorem IsOptionPreserving.subgamegraphMap_isOptionPreserving {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    IsOptionPreserving (R.subgamegraph p).digraph (S.subgamegraph (α p)).digraph
      (hα.subgamegraphMap p) := by
  intro x; ext y
  simp only [Digraph.mem_outNeighborSet_iff, Rulegraph.subgamegraph_adj_iff,
    IsOptionPreserving.subgamegraphMap, Rulegraph.subgamegraphVal_mk, Set.mem_image]
  constructor
  · intro hadj
    have hmem : S.subgamegraphVal y ∈ α '' R.digraph.outNeighborSet (R.subgamegraphVal x) := by
      rw [← hα (R.subgamegraphVal x)]; exact hadj
    obtain ⟨r, hxr, hr⟩ := hmem
    refine ⟨R.subgamegraphMk r ((R.subgamegraphProp x).tail hxr), ?_, ?_⟩
    · simpa using hxr
    · apply (S.subgamegraphEquiv (α p)).injective; apply Subtype.ext; exact hr
  · rintro ⟨z, hxz, hzy⟩
    have hadj := hα.map_adj hxz
    have hval : α (R.subgamegraphVal z) = S.subgamegraphVal y :=
      congrArg S.subgamegraphVal hzy
    exact hval ▸ hadj

/-- The subgamegraph restriction of an option-preserving map is source preserving. -/
theorem IsOptionPreserving.subgamegraphMap_isSourcePreserving {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    IsSourcePreserving (R.subgamegraph p) (S.subgamegraph (α p)) (hα.subgamegraphMap p) := rfl

end ImageAndSubgamegraph

/-! ### 5. Valuations, universal preservation, and the mouse-in-maze example -/

section Valuations

/-- A rulegraph invariant `f` (defined uniformly for all rulegraphs in universe `u`) is a
*valuation* with combining function `μ : Set Y → Y` if `f R p = μ (f R '' R.opt p)` everywhere. -/
def IsValuation {Y : Type*} (f : ∀ R : Rulegraph.{u}, R → Y) (μ : Set Y → Y) : Prop :=
  ∀ (R : Rulegraph.{u}) (p : R), f R p = μ (f R '' R.opt p)

/-- Definitional unfolding of `IsValuation`. -/
lemma isValuation_def {Y : Type*} (f : ∀ R : Rulegraph.{u}, R → Y) (μ : Set Y → Y) :
    IsValuation f μ = ∀ (R : Rulegraph.{u}) (p : R), f R p = μ (f R '' R.opt p) := rfl

/-- Characterization of `IsValuation`. -/
@[grind =] theorem isValuation_iff {Y : Type*} {f : ∀ R : Rulegraph.{u}, R → Y} {μ : Set Y → Y} :
    IsValuation f μ ↔ ∀ (R : Rulegraph.{u}) (p : R), f R p = μ (f R '' R.opt p) := .rfl

/-- Canonical valuation associated to `μ : Set Y → Y`, defined by well-founded recursion along
reverse moves. -/
noncomputable def valuationOf {Y : Type*} (μ : Set Y → Y) (R : Rulegraph.{u}) (p : R) : Y :=
  R.wellFounded_flip.fix (fun x ih ↦ μ (Set.range fun q : R.opt x ↦ ih q.1 q.2)) p

/-- Recursive unfolding equation for `valuationOf`. -/
theorem valuationOf_eq {Y : Type*} (μ : Set Y → Y) (R : Rulegraph.{u}) (p : R) :
    valuationOf μ R p = μ (valuationOf μ R '' R.opt p) := by
  conv_lhs => rw [valuationOf, WellFounded.fix_eq]
  congr 1; exact (Set.image_eq_range (valuationOf μ R) (R.opt p)).symm

/-- `valuationOf μ` is a valuation with combining map `μ`. -/
theorem isValuation_valuationOf {Y : Type*} (μ : Set Y → Y) :
    IsValuation (valuationOf μ : ∀ R : Rulegraph.{u}, R → Y) μ :=
  valuationOf_eq μ

/-- Any valuation with combining map `μ` coincides with `valuationOf μ`. -/
theorem isValuation_eq_valuationOf {Y : Type*} {f : ∀ R : Rulegraph.{u}, R → Y} {μ : Set Y → Y}
    (hf : IsValuation f μ) (R : Rulegraph.{u}) (p : R) : f R p = valuationOf μ R p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    rw [hf R p, valuationOf_eq]
    congr 1; exact Set.image_congr fun q hq ↦ ih q hq

/-- Option-preserving rulegraph maps preserve every valuation. -/
theorem eq_of_isOptionPreserving_of_isValuation {R S : Rulegraph.{u}} {Y : Type*}
    {f : ∀ T : Rulegraph.{u}, T → Y} {μ : Set Y → Y} (hf : IsValuation f μ)
    {α : R → S} (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    f S (α p) = f R p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    rw [hf S (α p), hα.opt_eq p, Set.image_image, hf R p]
    congr 1; exact Set.image_congr fun q hq ↦ ih q hq

/-- Option-preserving maps preserve `valuationOf μ`. -/
theorem valuationOf_map {R S : Rulegraph.{u}} {Y : Type*} (μ : Set Y → Y)
    {α : R → S} (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    valuationOf μ S (α p) = valuationOf μ R p :=
  eq_of_isOptionPreserving_of_isValuation (isValuation_valuationOf μ) hα p

/-- Combining map for `Rulegraph.nimNumber` (`Ordinal.mex` on `u`-small sets, `0` otherwise). -/
noncomputable def muMex (A : Set Ordinal.{u}) : Ordinal.{u} :=
  by classical exact if h : Small.{u} A then @Ordinal.mex A h else 0

/-- `Rulegraph.nimNumber` is a valuation with combining map `muMex`. -/
theorem isValuation_nimNumber :
    IsValuation (fun R : Rulegraph.{u} ↦ R.nimNumber) muMex := by
  intro R p; dsimp only
  have hsm : Small.{u} (R.nimNumber '' R.opt p) := inferInstance
  rw [muMex, dite_eq_left hsm, R.nimNumber_def p]

/-- Combining map `μ⁺` for normal-play outcomes. -/
noncomputable def muPlus (A : Set Outcome) : Outcome :=
  by classical exact if Outcome.P ∈ A then .N else .P

/-- Normal-play outcome is a valuation with combining map `muPlus`. -/
theorem isValuation_normalOutcome :
    IsValuation (fun R : Rulegraph.{u} ↦ R.normalOutcome) muPlus := by
  intro R p; dsimp only; classical
  rw [muPlus]
  cases h : R.normalOutcome p with
  | P =>
    have hnot : Outcome.P ∉ R.normalOutcome '' R.opt p := by
      rintro ⟨q, hq, hqp⟩
      have hqn := normalOutcome_eq_P_iff.mp h q hq
      change Papers.arxiv_2312_00650.normalOutcome R.digraph R.wellFounded_flip q = .P at hqp
      rw [hqp] at hqn; cases hqn
    rw [ite_eq_right hnot]
  | N =>
    obtain ⟨q, hq, hqp⟩ := normalOutcome_eq_N_iff.mp h
    exact (ite_eq_left (⟨q, hq, hqp⟩ : Outcome.P ∈ R.normalOutcome '' R.opt p)).symm

/-- Combining map `μ⁻` for misère-play outcomes. -/
noncomputable def muMinus (A : Set Outcome) : Outcome :=
  by classical exact if Outcome.P ∈ A ∨ A = ∅ then .N else .P

/-- Misère-play outcome is a valuation with combining map `muMinus`. -/
theorem isValuation_misereOutcome :
    IsValuation (fun R : Rulegraph.{u} ↦ R.misereOutcome) muMinus := by
  intro R p; dsimp only; classical
  rw [muMinus]
  by_cases hs : R.digraph.IsSink p
  · have hopt : R.opt p = ∅ := R.isTerminal_iff_opt_eq_empty.mp hs
    rw [hopt, Set.image_empty, ite_eq_left (.inr rfl)]
    exact misereOutcome_eq_N_of_isSink hs
  · have hne : (R.misereOutcome '' R.opt p).Nonempty := by
      obtain ⟨q, hq⟩ := by
        rw [Digraph.isSink_iff] at hs; push Not at hs; exact hs
      exact ⟨R.misereOutcome q, q, hq, rfl⟩
    cases h : R.misereOutcome p with
    | P =>
      have hnot : ¬ (Outcome.P ∈ R.misereOutcome '' R.opt p ∨
          R.misereOutcome '' R.opt p = ∅) := by
        rintro (⟨q, hq, hqp⟩ | hmt)
        · have hqn := (misereOutcome_eq_P_iff_of_not_isSink hs).mp h q hq
          change Papers.arxiv_2312_00650.misereOutcome R.digraph R.wellFounded_flip q = .P at hqp
          rw [hqp] at hqn; cases hqn
        · exact hne.ne_empty hmt
      rw [ite_eq_right hnot]
    | N =>
      obtain ⟨q, hq, hqp⟩ := (misereOutcome_eq_N_iff_of_not_isSink hs).mp h
      exact (ite_eq_left (.inl (⟨q, hq, hqp⟩ : Outcome.P ∈ R.misereOutcome '' R.opt p))).symm

/-- Combining map for formal birthdays (`sup {x + 1 | x ∈ A}` on `u`-small sets). -/
noncomputable def muFbd (A : Set Ordinal.{u}) : Ordinal.{u} :=
  by classical exact if Small.{u} A then ⨆ x : A, x.1 + 1 else 0

/-- Formal birthday `Rulegraph.fbd` is a valuation with combining map `muFbd`. -/
theorem isValuation_fbd : IsValuation (fun R : Rulegraph.{u} ↦ R.fbd) muFbd := by
  intro R p; dsimp only; classical
  have hsm : Small.{u} (R.fbd '' R.opt p) := inferInstance
  rw [muFbd, ite_eq_left hsm, R.fbd_def p]
  refine le_antisymm (Ordinal.iSup_le fun q ↦ ?_) (Ordinal.iSup_le fun x ↦ ?_)
  · exact Ordinal.le_iSup (fun y : (R.fbd '' R.opt p) ↦ y.1 + 1) ⟨R.fbd q.1, ⟨q.1, q.2, rfl⟩⟩
  · obtain ⟨q, hq, hqx⟩ := x.2
    have hle : R.fbd q + 1 ≤ ⨆ r : R.digraph.outNeighborSet p, R.fbd r.1 + 1 :=
      Ordinal.le_iSup (fun r : R.digraph.outNeighborSet p ↦ R.fbd r.1 + 1) ⟨q, hq⟩
    exact hqx ▸ hle

/-- Combining map for minimum distance to a terminal position. -/
noncomputable def muMinDist (A : Set Ordinal.{u}) : Ordinal.{u} :=
  by classical exact if A = ∅ then 0 else sInf ((· + 1) '' A)

/-- Minimum distance `R.minDist p` from a position `p` to a terminal position in `R`. -/
noncomputable def Rulegraph.minDist (R : Rulegraph.{u}) (p : R) : Ordinal.{u} :=
  R.wellFounded_flip.fix (C := fun _ ↦ Ordinal.{u}) (fun q f ↦ by
    classical
    exact if R.digraph.IsSink q then 0 else sInf (Set.range fun r : R.opt q ↦ f r.1 r.2 + 1)) p

/-- Recursive unfolding of `Rulegraph.minDist` at a sink. -/
@[simp] theorem Rulegraph.minDist_eq_zero_of_isSink {R : Rulegraph.{u}} {p : R}
    (hp : R.digraph.IsSink p) : R.minDist p = 0 := by
  classical
  conv_lhs => rw [Rulegraph.minDist, WellFounded.fix_eq]
  exact ite_eq_left hp

/-- Recursive unfolding of `Rulegraph.minDist` at a non-sink. -/
theorem Rulegraph.minDist_eq_sInf_of_not_isSink {R : Rulegraph.{u}} {p : R}
    (hp : ¬ R.digraph.IsSink p) :
    R.minDist p = sInf ((· + 1) '' (R.minDist '' R.opt p)) := by
  classical
  conv_lhs => rw [Rulegraph.minDist, WellFounded.fix_eq]
  change (if R.digraph.IsSink p then 0
    else sInf (Set.range fun r : R.opt p ↦ R.minDist r.1 + 1)) = _
  rw [ite_eq_right hp]
  congr 1; ext x
  simp only [Set.mem_range, Subtype.exists, Rulegraph.mem_opt_iff, Set.mem_image]
  exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨R.minDist r, ⟨r, hr, rfl⟩, hrx⟩,
    fun ⟨_, ⟨r, hr, rfl⟩, hrx⟩ ↦ ⟨r, hr, hrx⟩⟩

/-- Every option `q` of `p` gives an upper bound `R.minDist p ≤ R.minDist q + 1`. -/
theorem Rulegraph.minDist_le_add_one_of_adj {R : Rulegraph.{u}} {p q : R}
    (hpq : R.digraph.Adj p q) : R.minDist p ≤ R.minDist q + 1 := by
  have hp : ¬ R.digraph.IsSink p := fun h ↦ h q hpq
  rw [R.minDist_eq_sInf_of_not_isSink hp]
  exact csInf_le' ⟨R.minDist q, ⟨q, hpq, rfl⟩, rfl⟩

/-- Every non-sink `p` has an option `q` attaining `R.minDist q + 1 = R.minDist p`. -/
theorem Rulegraph.exists_adj_minDist_add_one {R : Rulegraph.{u}} {p : R}
    (hp : ¬ R.digraph.IsSink p) : ∃ q : R, R.digraph.Adj p q ∧ R.minDist q + 1 = R.minDist p := by
  have hne : ((· + 1) '' (R.minDist '' R.opt p)).Nonempty := by
    rw [Digraph.isSink_iff] at hp; push Not at hp
    obtain ⟨q, hq⟩ := hp
    exact ⟨R.minDist q + 1, R.minDist q, ⟨q, hq, rfl⟩, rfl⟩
  have hmem := csInf_mem hne
  rw [← R.minDist_eq_sInf_of_not_isSink hp] at hmem
  obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ := hmem
  exact ⟨q, hq, hqe⟩

/-- Minimum distance to a terminal position is bounded above by the formal birthday. -/
theorem Rulegraph.minDist_le_fbd (R : Rulegraph.{u}) (p : R) : R.minDist p ≤ R.fbd p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    by_cases hp : R.digraph.IsSink p
    · rw [R.minDist_eq_zero_of_isSink hp]; exact zero_le
    · rw [Digraph.isSink_iff] at hp; push Not at hp
      obtain ⟨q, hq⟩ := hp
      exact (R.minDist_le_add_one_of_adj hq).trans
        (Order.add_one_le_iff.mpr ((ih q hq).trans_lt (R.fbd_lt_of_adj hq)))

/-- Minimum distance `Rulegraph.minDist` is a valuation with combining map `muMinDist`. -/
theorem isValuation_minDist :
    IsValuation (fun R : Rulegraph.{u} ↦ R.minDist) muMinDist := by
  intro R p; dsimp only; classical
  rw [muMinDist]
  by_cases hp : R.digraph.IsSink p
  · rw [R.minDist_eq_zero_of_isSink hp, R.isTerminal_iff_opt_eq_empty.mp hp, Set.image_empty,
      ite_eq_left rfl]
  · have hne : R.minDist '' R.opt p ≠ ∅ := by
      rw [← Set.nonempty_iff_ne_empty]
      rw [Digraph.isSink_iff] at hp; push Not at hp
      obtain ⟨q, hq⟩ := hp
      exact ⟨R.minDist q, q, hq, rfl⟩
    rw [ite_eq_right hne, R.minDist_eq_sInf_of_not_isSink hp]

/-- Option-preserving rulegraph maps preserve `nimNumber`. -/
theorem IsOptionPreserving.nimNumber_eq {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    S.nimNumber (α p) = R.nimNumber p :=
  eq_of_isOptionPreserving_of_isValuation isValuation_nimNumber hα p

/-- Option-preserving rulegraph maps preserve `normalOutcome`. -/
theorem IsOptionPreserving.normalOutcome_eq {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    S.normalOutcome (α p) = R.normalOutcome p :=
  eq_of_isOptionPreserving_of_isValuation isValuation_normalOutcome hα p

/-- Option-preserving rulegraph maps preserve `misereOutcome`. -/
theorem IsOptionPreserving.misereOutcome_eq {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    S.misereOutcome (α p) = R.misereOutcome p :=
  eq_of_isOptionPreserving_of_isValuation isValuation_misereOutcome hα p

/-- Option-preserving rulegraph maps preserve `fbd`. -/
theorem IsOptionPreserving.fbd_eq {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    S.fbd (α p) = R.fbd p :=
  eq_of_isOptionPreserving_of_isValuation isValuation_fbd hα p

/-- Option-preserving rulegraph maps preserve `minDist`. -/
theorem IsOptionPreserving.minDist_eq {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    S.minDist (α p) = R.minDist p :=
  eq_of_isOptionPreserving_of_isValuation isValuation_minDist hα p

/-- A source- and option-preserving gamegraph map preserves nim-number, normal outcome, misère
outcome, and formal birthday. -/
theorem gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving
    {G H : Gamegraph.{u}} {α : G → H}
    (hopt : IsOptionPreserving G.digraph H.digraph α)
    (hsrc : IsSourcePreserving G H α) :
    G.nimNumber = H.nimNumber ∧ G.normalOutcome = H.normalOutcome ∧
      G.misereOutcome = H.misereOutcome ∧ G.fbd = H.fbd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change G.toRulegraph.nimNumber G.start = H.toRulegraph.nimNumber H.start
    rw [← hsrc, hopt.nimNumber_eq]
  · change G.toRulegraph.normalOutcome G.start = H.toRulegraph.normalOutcome H.start
    rw [← hsrc, hopt.normalOutcome_eq]
  · change G.toRulegraph.misereOutcome G.start = H.toRulegraph.misereOutcome H.start
    rw [← hsrc, hopt.misereOutcome_eq]
  · change G.toRulegraph.fbd G.start = H.toRulegraph.fbd H.start
    rw [← hsrc, hopt.fbd_eq]

/-- Position type of the `3 × 4` mouse-in-maze game (`(0..3) × (0..2)` minus `(3, 2)`). -/
abbrev MousePos : Type := {c : Fin 4 × Fin 3 // ¬ (c.1 = 3 ∧ c.2 = 2)}

/-- Move digraph for the `3 × 4` mouse-in-maze game (move right or up until hitting `x = 3` or
`y = 2`). -/
def mouseDigraph : Digraph MousePos where
  Adj p q := p.1.1.1 < 3 ∧ p.1.2.1 < 2 ∧
    ((q.1.1.1 = p.1.1.1 + 1 ∧ q.1.2 = p.1.2) ∨ (q.1.1 = p.1.1 ∧ q.1.2.1 = p.1.2.1 + 1))

/-- Well-foundedness of reverse moves in the `3 × 4` mouse-in-maze game. -/
lemma mouseMaze_wf : WellFounded (flip mouseDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p ↦ 5 - (p.1.1.1 + p.1.2.1))
    fun {p q} ⟨hx, hy, h⟩ ↦ by
      rcases p with ⟨⟨px, py⟩, _⟩; rcases q with ⟨⟨qx, qy⟩, _⟩
      dsimp only at hx hy h ⊢
      rcases h with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩
      · have hyeq : qy.1 = py.1 := congrArg Fin.val hqy; omega
      · have hxeq : qx.1 = px.1 := congrArg Fin.val hqx; omega

/-- The `3 × 4` mouse-in-maze gamegraph starting at `(0, 0)`. -/
def mouseMaze : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := MousePos
      digraph := mouseDigraph
      wellFounded_flip := mouseMaze_wf }
    ⟨(0, 0), by decide⟩
    (fun q h ↦ by
      rcases h.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2)
    (fun s hs ↦ by
      rcases s with ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hs ⟨(0, 0), by decide⟩ ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(0, 1), by decide⟩ ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(0, 0), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(0, 1), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(1, 1), by decide⟩ ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(1, 0), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(1, 1), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(2, 1), by decide⟩ ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(2, 0), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
      · exact (hs ⟨(2, 1), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
      · exact (hxy ⟨rfl, rfl⟩).elim)

/-- Mixed terminal winning assignment for the mouse-in-maze game: cat on the right edge (`x = 3`,
outcome `P`) and cheese on the top edge (`y = 2`, outcome `N`). -/
def mouseTerm : {p : MousePos // mouseDigraph.IsSink p} → Outcome :=
  fun p ↦ if p.1.1.1.1 = 3 then .P else .N

/-- Outcome function of the mouse-in-maze game under `mouseTerm`. -/
noncomputable def mouseOutcome : MousePos → Outcome :=
  Papers.arxiv_2312_00650.outcomeOf mouseDigraph mouseMaze_wf mouseTerm

private lemma mouseMaze_isSink_iff (p : MousePos) :
    mouseDigraph.IsSink p ↔ p.1.1.1 = 3 ∨ p.1.2.1 = 2 := by
  constructor
  · intro hs
    rcases p with ⟨⟨x, y⟩, hxy⟩
    fin_cases x <;> fin_cases y
    · exact (hs ⟨(1, 0), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
    · exact (hs ⟨(1, 1), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
    · exact .inr rfl
    · exact (hs ⟨(2, 0), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
    · exact (hs ⟨(2, 1), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
    · exact .inr rfl
    · exact (hs ⟨(3, 0), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
    · exact (hs ⟨(3, 1), by decide⟩ ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩).elim
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact (hxy ⟨rfl, rfl⟩).elim
  · rintro (hx | hy) q ⟨hx', hy', _⟩
    · exact absurd hx' (by omega)
    · exact absurd hy' (by omega)

/-- Exact outcomes at the positions of the `3 × 4` mouse-in-maze gamegraph, matching the grid
evaluation `(0,0) = P`, `(1,0) = N`, `(1,1) = P`, `(3,0) = P`, `(0,2) = N`. -/
theorem mouseOutcome_values :
    mouseOutcome ⟨(3, 0), by decide⟩ = .P ∧
    mouseOutcome ⟨(3, 1), by decide⟩ = .P ∧
    mouseOutcome ⟨(0, 2), by decide⟩ = .N ∧
    mouseOutcome ⟨(1, 2), by decide⟩ = .N ∧
    mouseOutcome ⟨(2, 2), by decide⟩ = .N ∧
    mouseOutcome ⟨(2, 1), by decide⟩ = .N ∧
    mouseOutcome ⟨(1, 1), by decide⟩ = .P ∧
    mouseOutcome ⟨(0, 1), by decide⟩ = .N ∧
    mouseOutcome ⟨(2, 0), by decide⟩ = .N ∧
    mouseOutcome ⟨(1, 0), by decide⟩ = .N ∧
    mouseOutcome ⟨(0, 0), by decide⟩ = .P := by
  have h30 : mouseOutcome ⟨(3, 0), by decide⟩ = .P := by
    rw [mouseOutcome, outcomeOf_eq_of_isSink ((mouseMaze_isSink_iff _).mpr (.inl rfl))]
    simp [mouseTerm]
  have h31 : mouseOutcome ⟨(3, 1), by decide⟩ = .P := by
    rw [mouseOutcome, outcomeOf_eq_of_isSink ((mouseMaze_isSink_iff _).mpr (.inl rfl))]
    simp [mouseTerm]
  have h02 : mouseOutcome ⟨(0, 2), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_of_isSink ((mouseMaze_isSink_iff _).mpr (.inr rfl))]
    simp [mouseTerm]
  have h12 : mouseOutcome ⟨(1, 2), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_of_isSink ((mouseMaze_isSink_iff _).mpr (.inr rfl))]
    simp [mouseTerm]
  have h22 : mouseOutcome ⟨(2, 2), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_of_isSink ((mouseMaze_isSink_iff _).mpr (.inr rfl))]
    simp [mouseTerm]
  have h21 : mouseOutcome ⟨(2, 1), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_N_iff_of_not_isSink (by rw [mouseMaze_isSink_iff]; decide)]
    exact ⟨⟨(3, 1), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, h31⟩
  have h11 : mouseOutcome ⟨(1, 1), by decide⟩ = .P := by
    rw [mouseOutcome, outcomeOf_eq_P_iff_of_not_isSink (by rw [mouseMaze_isSink_iff]; decide)]
    intro ⟨⟨qx, qy⟩, hq⟩ hadj
    rcases hadj with ⟨-, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have : qx = 2 := Fin.ext (by simpa using h1)
      have : qy = 1 := Fin.ext (by simpa using congrArg Fin.val h2)
      subst_vars; exact h21
    · have : qx = 1 := Fin.ext (by simpa using congrArg Fin.val h1)
      have : qy = 2 := Fin.ext (by simpa using h2)
      subst_vars; exact h12
  have h01 : mouseOutcome ⟨(0, 1), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_N_iff_of_not_isSink (by rw [mouseMaze_isSink_iff]; decide)]
    exact ⟨⟨(1, 1), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, h11⟩
  have h20 : mouseOutcome ⟨(2, 0), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_N_iff_of_not_isSink (by rw [mouseMaze_isSink_iff]; decide)]
    exact ⟨⟨(3, 0), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, h30⟩
  have h10 : mouseOutcome ⟨(1, 0), by decide⟩ = .N := by
    rw [mouseOutcome, outcomeOf_eq_N_iff_of_not_isSink (by rw [mouseMaze_isSink_iff]; decide)]
    exact ⟨⟨(1, 1), by decide⟩, ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩, h11⟩
  have h00 : mouseOutcome ⟨(0, 0), by decide⟩ = .P := by
    rw [mouseOutcome, outcomeOf_eq_P_iff_of_not_isSink (by rw [mouseMaze_isSink_iff]; decide)]
    intro ⟨⟨qx, qy⟩, hq⟩ hadj
    rcases hadj with ⟨-, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have : qx = 1 := Fin.ext (by simpa using h1)
      have : qy = 0 := Fin.ext (by simpa using congrArg Fin.val h2)
      subst_vars; exact h10
    · have : qx = 0 := Fin.ext (by simpa using congrArg Fin.val h1)
      have : qy = 1 := Fin.ext (by simpa using h2)
      subst_vars; exact h01
  exact ⟨h30, h31, h02, h12, h22, h21, h11, h01, h20, h10, h00⟩

/-- `mouseOutcome` is not a valuation: there is no `μ : Set Outcome → Outcome` matching it. -/
theorem mouseOutcome_not_valuation :
    ¬ ∃ μ : Set Outcome → Outcome,
      ∀ p : MousePos, mouseOutcome p = μ (mouseOutcome '' mouseMaze.opt p) := by
  rintro ⟨μ, hμ⟩
  have h30_sink : mouseMaze.digraph.IsSink ⟨(3, 0), by decide⟩ :=
    (mouseMaze_isSink_iff _).mpr (.inl rfl)
  have h02_sink : mouseMaze.digraph.IsSink ⟨(0, 2), by decide⟩ :=
    (mouseMaze_isSink_iff _).mpr (.inr rfl)
  have hopt30 : mouseMaze.opt ⟨(3, 0), by decide⟩ = (∅ : Set MousePos) :=
    mouseMaze.isTerminal_iff_opt_eq_empty.mp h30_sink
  have hopt02 : mouseMaze.opt ⟨(0, 2), by decide⟩ = (∅ : Set MousePos) :=
    mouseMaze.isTerminal_iff_opt_eq_empty.mp h02_sink
  have hP : Outcome.P = μ ∅ := by
    have h1 := hμ ⟨(3, 0), by decide⟩
    rw [hopt30, Set.image_empty, mouseOutcome_values.1] at h1
    exact h1
  have hN : Outcome.N = μ ∅ := by
    have h1 := hμ ⟨(0, 2), by decide⟩
    rw [hopt02, Set.image_empty, mouseOutcome_values.2.2.1] at h1
    exact h1
  have hPN : Outcome.P = Outcome.N := hP.trans hN.symm
  cases hPN

/-- Digraph for the minimal `6`-vertex quotient `mouseQuotient`. -/
def mouseQuotientDigraph : Digraph (Fin 6) where
  Adj u v := (u = 5 ∧ (v = 4 ∨ v = 3)) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ (v = 2 ∨ v = 0)) ∨
    (u = 2 ∧ (v = 1 ∨ v = 0)) ∨ (u = 1 ∧ v = 0)

/-- Minimal `6`-vertex option-preserving quotient of `mouseMaze` collapsing all terminals to `0`
and merging `(1, 1)` with `(2, 0)` at `2`. -/
def mouseQuotient : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 6
      digraph := mouseQuotientDigraph
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide }
    5
    (fun u hu ↦ by
      rcases hu with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h)
    (fun s hs ↦ by
      fin_cases s
      · exact (hs 1 (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))).elim
      · exact (hs 2 (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))).elim
      · exact (hs 4 (.inr (.inl ⟨rfl, rfl⟩))).elim
      · exact (hs 5 (.inl ⟨rfl, .inr rfl⟩)).elim
      · exact (hs 5 (.inl ⟨rfl, .inl rfl⟩)).elim
      · rfl)

/-- Option- and source-preserving quotient map from `mouseMaze` to `mouseQuotient`. -/
def mouseQuotientMap : MousePos → Fin 6 := fun p ↦
  match p.1.1.1, p.1.2.1 with
  | 0, 0 => 5
  | 1, 0 => 4
  | 0, 1 => 3
  | 1, 1 => 2
  | 2, 0 => 2
  | 2, 1 => 1
  | _, _ => 0

private lemma mouseDigraph_step_cases {px : Fin 4} {py : Fin 3} (hpxy : ¬ (px = 3 ∧ py = 2))
    {q : MousePos} (hq : mouseDigraph.Adj ⟨(px, py), hpxy⟩ q) :
    (q.1.1.1 = px.1 + 1 ∧ q.1.2.1 = py.1) ∨ (q.1.1.1 = px.1 ∧ q.1.2.1 = py.1 + 1) := by
  rcases hq with ⟨-, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact .inl ⟨h1, congrArg Fin.val h2⟩
  · exact .inr ⟨congrArg Fin.val h1, h2⟩

/-- `mouseQuotientMap` is option preserving and source preserving, yet no terminal outcome
assignment on `mouseQuotient` makes `outcomeOf` commute with `mouseQuotientMap` (`mouseOutcome`
is not preserved). -/
theorem mouseQuotientMap_isOptionPreserving_and_fails_mouseOutcome :
    IsOptionPreserving mouseMaze.digraph mouseQuotient.digraph mouseQuotientMap ∧
    IsSourcePreserving mouseMaze mouseQuotient mouseQuotientMap ∧
    ∀ term' : {q : Fin 6 // mouseQuotient.digraph.IsSink q} → Outcome,
      ∃ p : MousePos, mouseQuotient.toRulegraph.outcomeOf term' (mouseQuotientMap p) ≠
        mouseOutcome p := by
  have hopt : IsOptionPreserving mouseMaze.digraph mouseQuotient.digraph mouseQuotientMap := by
    intro ⟨⟨px, py⟩, hpxy⟩
    ext (w : Fin 6)
    change mouseQuotientDigraph.Adj (mouseQuotientMap ⟨(px, py), hpxy⟩) w ↔
      ∃ q : MousePos, mouseDigraph.Adj ⟨(px, py), hpxy⟩ q ∧ mouseQuotientMap q = w
    simp only [mouseQuotientDigraph]
    fin_cases px <;> fin_cases py
    all_goals try exact (hpxy ⟨rfl, rfl⟩).elim
    · constructor
      · rintro (⟨-, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨⟨(1, 0), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, rfl⟩
        · exact ⟨⟨(0, 1), by decide⟩, ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩, rfl⟩
        all_goals simp [mouseQuotientMap] at h
      · rintro ⟨⟨⟨qx, qy⟩, hq⟩, hadj, rfl⟩
        rcases mouseDigraph_step_cases hpxy hadj with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;>
          [ (have : qx = 1 := Fin.ext hqx; have : qy = 0 := Fin.ext hqy; subst_vars;
              exact .inl ⟨rfl, .inl rfl⟩);
            (have : qx = 0 := Fin.ext hqx; have : qy = 1 := Fin.ext hqy; subst_vars;
              exact .inl ⟨rfl, .inr rfl⟩) ]
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · exact ⟨⟨(1, 1), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, rfl⟩
        · exact ⟨⟨(0, 2), by decide⟩, ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩, rfl⟩
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
      · rintro ⟨⟨⟨qx, qy⟩, hq⟩, hadj, rfl⟩
        rcases mouseDigraph_step_cases hpxy hadj with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;>
          [ (have : qx = 1 := Fin.ext hqx; have : qy = 1 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inl ⟨rfl, .inl rfl⟩)));
            (have : qx = 0 := Fin.ext hqx; have : qy = 2 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inl ⟨rfl, .inr rfl⟩))) ]
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [mouseQuotientMap] at h
      · rintro ⟨_, hadj, -⟩; exact absurd hadj.2.1 (by simp)
    · constructor
      · rintro (⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · simp [mouseQuotientMap] at h
        · exact ⟨⟨(1, 1), by decide⟩, ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩, rfl⟩
        all_goals simp [mouseQuotientMap] at h
      · rintro ⟨⟨⟨qx, qy⟩, hq⟩, hadj, rfl⟩
        rcases mouseDigraph_step_cases hpxy hadj with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;>
          [ (have : qx = 2 := Fin.ext hqx; have : qy = 0 := Fin.ext hqy; subst_vars;
              exact .inr (.inl ⟨rfl, rfl⟩));
            (have : qx = 1 := Fin.ext hqx; have : qy = 1 := Fin.ext hqy; subst_vars;
              exact .inr (.inl ⟨rfl, rfl⟩)) ]
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl | rfl⟩ | ⟨h, _⟩)
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · exact ⟨⟨(2, 1), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, rfl⟩
        · exact ⟨⟨(1, 2), by decide⟩, ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩, rfl⟩
        · simp [mouseQuotientMap] at h
      · rintro ⟨⟨⟨qx, qy⟩, hq⟩, hadj, rfl⟩
        rcases mouseDigraph_step_cases hpxy hadj with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;>
          [ (have : qx = 2 := Fin.ext hqx; have : qy = 1 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))));
            (have : qx = 1 := Fin.ext hqx; have : qy = 2 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))) ]
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [mouseQuotientMap] at h
      · rintro ⟨_, hadj, -⟩; exact absurd hadj.2.1 (by simp)
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl | rfl⟩ | ⟨h, _⟩)
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · exact ⟨⟨(2, 1), by decide⟩, ⟨by simp, by simp, .inr ⟨rfl, rfl⟩⟩, rfl⟩
        · exact ⟨⟨(3, 0), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, rfl⟩
        · simp [mouseQuotientMap] at h
      · rintro ⟨⟨⟨qx, qy⟩, hq⟩, hadj, rfl⟩
        rcases mouseDigraph_step_cases hpxy hadj with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;>
          [ (have : qx = 3 := Fin.ext hqx; have : qy = 0 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩))));
            (have : qx = 2 := Fin.ext hqx; have : qy = 1 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))) ]
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩)
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · simp [mouseQuotientMap] at h
        · exact ⟨⟨(3, 1), by decide⟩, ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨⟨qx, qy⟩, hq⟩, hadj, rfl⟩
        rcases mouseDigraph_step_cases hpxy hadj with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩ <;>
          [ (have : qx = 3 := Fin.ext hqx; have : qy = 1 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩))));
            (have : qx = 2 := Fin.ext hqx; have : qy = 2 := Fin.ext hqy; subst_vars;
              exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))) ]
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [mouseQuotientMap] at h
      · rintro ⟨_, hadj, -⟩; exact absurd hadj.2.1 (by simp)
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [mouseQuotientMap] at h
      · rintro ⟨_, hadj, -⟩; exact absurd hadj.1 (by simp)
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [mouseQuotientMap] at h
      · rintro ⟨_, hadj, -⟩; exact absurd hadj.1 (by simp)
  refine ⟨hopt, rfl, fun term' ↦ ?_⟩
  by_cases h0 : mouseQuotient.toRulegraph.outcomeOf term' (0 : Fin 6) = .P
  · refine ⟨⟨(0, 2), by decide⟩, ?_⟩
    change mouseQuotient.toRulegraph.outcomeOf term' (0 : Fin 6) ≠
      mouseOutcome ⟨(0, 2), by decide⟩
    rw [h0, mouseOutcome_values.2.2.1]; decide
  · refine ⟨⟨(3, 0), by decide⟩, ?_⟩
    change mouseQuotient.toRulegraph.outcomeOf term' (0 : Fin 6) ≠
      mouseOutcome ⟨(3, 0), by decide⟩
    rw [mouseOutcome_values.1]; exact h0

end Valuations

end Papers.arxiv_2312_00650

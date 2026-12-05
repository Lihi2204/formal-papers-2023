module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v1 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# Interval Intersection Graphs and Uncovered-Vertex Coloring

This module formalizes closed real intervals, their intersection graphs, the Helly property for
interval cliques, perfection of finite interval graphs (`χ = ω`), and the Kostochka–Nešetřil
coloring lemma avoiding color `0` on `ω`-uncovered vertices.

## Main declarations

- `Papers.arxiv_2309_06072.ClosedInterval`: closed bounded nonempty interval `[lo, hi]` in `ℝ`,
  with
  `ClosedInterval.toSet` and intersection characterization `ClosedInterval.inter_nonempty_iff`.
- `Papers.arxiv_2309_06072.intervalIntersectionGraph`: intersection graph of a family of closed
  intervals.
- `Papers.arxiv_2309_06072.coveringFinset`: finset of vertices whose intervals contain a given
  real point `x`.
- `Papers.arxiv_2309_06072.exists_subset_coveringFinset_of_isClique`: Helly property for cliques
  in interval
  graphs.
- `Papers.arxiv_2309_06072.cliqueNum_intervalIntersectionGraph_le_iff`: characterization of the
  clique number
  as the maximum point-covering multiplicity.
- `Papers.arxiv_2309_06072.colorable_intervalIntersectionGraph_of_forall_card_le`,
  `Papers.arxiv_2309_06072.chromaticNumber_intervalIntersectionGraph_eq_cliqueNum`, and
  `Papers.arxiv_2309_06072.colorable_two_of_cliqueFree_three_intervalIntersectionGraph`:
  perfection of finite
  interval graphs and bipartiteness of triangle-free interval graphs.
- `Papers.arxiv_2309_06072.IsUncovered` and
  `Papers.arxiv_2309_06072.exists_coloring_avoiding_zero_on_isUncovered`:
  `ω`-uncovered vertices and existence of a proper `Fin ω`-coloring avoiding `0` on all
  `ω`-uncovered vertices.

## Source correspondence

- Section 1 (perfection of interval graphs) and Section 3 (bipartiteness of triangle-free interval
  graphs): `Papers.arxiv_2309_06072.chromaticNumber_intervalIntersectionGraph_eq_cliqueNum`,
  `Papers.arxiv_2309_06072.colorable_two_of_cliqueFree_three_intervalIntersectionGraph`.
- Section 5 (, citing Kostochka and
  Nešetřil, Lemma 1): `Papers.arxiv_2309_06072.IsUncovered`,
  `Papers.arxiv_2309_06072.exists_coloring_avoiding_zero_on_isUncovered`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Closed intervals on `ℝ` -/

/-- A closed, bounded, nonempty interval `[lo, hi]` in `ℝ`. -/
@[ext]
structure ClosedInterval where
  /-- The left endpoint of the interval. -/
  lo : ℝ
  /-- The right endpoint of the interval. -/
  hi : ℝ
  /-- The left endpoint does not exceed the right endpoint. -/
  hle : lo ≤ hi

namespace ClosedInterval

/-- The underlying closed subset `Set.Icc I.lo I.hi` of `ℝ`. -/
def toSet (I : ClosedInterval) : Set ℝ := Set.Icc I.lo I.hi

@[simp]
lemma mem_toSet_iff (I : ClosedInterval) (x : ℝ) :
    x ∈ I.toSet ↔ I.lo ≤ x ∧ x ≤ I.hi :=
  Iff.rfl

lemma nonempty_toSet (I : ClosedInterval) : I.toSet.Nonempty :=
  ⟨I.lo, le_rfl, I.hle⟩

lemma lo_mem_toSet (I : ClosedInterval) : I.lo ∈ I.toSet :=
  ⟨le_rfl, I.hle⟩

lemma hi_mem_toSet (I : ClosedInterval) : I.hi ∈ I.toSet :=
  ⟨I.hle, le_rfl⟩

/-- Two closed intervals intersect if and only if the maximum of their left endpoints does not
exceed the minimum of their right endpoints. -/
lemma inter_nonempty_iff (I₁ I₂ : ClosedInterval) :
    (I₁.toSet ∩ I₂.toSet).Nonempty ↔ max I₁.lo I₂.lo ≤ min I₁.hi I₂.hi := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    exact le_min (max_le hx₁.1 hx₂.1 |>.trans hx₁.2) (max_le hx₁.1 hx₂.1 |>.trans hx₂.2)
  · intro h
    refine ⟨max I₁.lo I₂.lo, ⟨le_max_left _ _, h.trans (min_le_left _ _)⟩,
      ⟨le_max_right _ _, h.trans (min_le_right _ _)⟩⟩

end ClosedInterval

/-! ### Interval intersection graphs, Helly property, and perfection -/

/-- The intersection graph of a family of closed real intervals: two distinct vertices are adjacent
if and only if their intervals share at least one real point. -/
def intervalIntersectionGraph {V : Type*} (I : V → ClosedInterval) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((I u).toSet ∩ (I v).toSet).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma intervalIntersectionGraph_adj {V : Type*} (I : V → ClosedInterval) (u v : V) :
    (intervalIntersectionGraph I).Adj u v ↔ u ≠ v ∧ ((I u).toSet ∩ (I v).toSet).Nonempty :=
  Iff.rfl

lemma intervalIntersectionGraph_adj_iff {V : Type*} (I : V → ClosedInterval) (u v : V) :
    (intervalIntersectionGraph I).Adj u v ↔
      u ≠ v ∧ max (I u).lo (I v).lo ≤ min (I u).hi (I v).hi := by
  rw [intervalIntersectionGraph_adj, ClosedInterval.inter_nonempty_iff]

/-- The finset of vertices whose intervals contain the point `x : ℝ`. -/
noncomputable def coveringFinset {V : Type*} [Fintype V] (I : V → ClosedInterval) (x : ℝ) :
    Finset V := by
  classical exact Finset.univ.filter fun v ↦ x ∈ (I v).toSet

@[simp]
lemma mem_coveringFinset {V : Type*} [Fintype V] (I : V → ClosedInterval) (x : ℝ) (v : V) :
    v ∈ coveringFinset I x ↔ x ∈ (I v).toSet := by
  classical
  simp [coveringFinset]

/-- All intervals containing a common point `x` form a clique in the interval intersection
graph. -/
lemma isClique_coveringFinset {V : Type*} [Fintype V] (I : V → ClosedInterval) (x : ℝ) :
    (intervalIntersectionGraph I).IsClique (coveringFinset I x : Set V) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, mem_coveringFinset] at hu hv
  exact ⟨huv, x, hu, hv⟩

/-- The number of intervals containing any point `x` is at most the clique number of the interval
intersection graph. -/
lemma card_coveringFinset_le_cliqueNum {V : Type*} [Fintype V] (I : V → ClosedInterval) (x : ℝ) :
    (coveringFinset I x).card ≤ (intervalIntersectionGraph I).cliqueNum :=
  (isClique_coveringFinset I x).card_le_cliqueNum

/-- Helly property for cliques in interval graphs: every nonempty finite clique is contained in
`coveringFinset I x` for some real point `x`. -/
lemma exists_subset_coveringFinset_of_isClique {V : Type*} [Fintype V] (I : V → ClosedInterval)
    {K : Finset V} (hK : K.Nonempty)
    (hclique : (intervalIntersectionGraph I).IsClique (K : Set V)) :
    ∃ x : ℝ, K ⊆ coveringFinset I x := by
  obtain ⟨v₀, hv₀, hmax⟩ := Finset.exists_max_image K (fun v ↦ (I v).lo) hK
  refine ⟨(I v₀).lo, fun v hv ↦ ?_⟩
  rw [mem_coveringFinset, ClosedInterval.mem_toSet_iff]
  refine ⟨hmax v hv, ?_⟩
  by_cases h : v = v₀
  · subst h
    exact (I v).hle
  · have hadj := (intervalIntersectionGraph_adj_iff I v₀ v).mp (hclique hv₀ hv (Ne.symm h))
    exact (le_max_left _ _).trans (hadj.2.trans (min_le_right _ _))

/-- The clique number of a finite interval intersection graph is at most `ω` if and only if every
real point lies in at most `ω` intervals. -/
theorem cliqueNum_intervalIntersectionGraph_le_iff {V : Type*} [Fintype V]
    (I : V → ClosedInterval) (ω : ℕ) :
    (intervalIntersectionGraph I).cliqueNum ≤ ω ↔ ∀ x : ℝ, (coveringFinset I x).card ≤ ω := by
  constructor
  · intro h x
    exact (card_coveringFinset_le_cliqueNum I x).trans h
  · intro h
    obtain ⟨K, hK⟩ := (intervalIntersectionGraph I).exists_isNClique_cliqueNum
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx⟩ := exists_subset_coveringFinset_of_isClique I hne hK.isClique
      exact hK.card_eq.symm.trans_le ((Finset.card_le_card hx).trans (h x))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : (intervalIntersectionGraph I).cliqueNum = 0 := by
        rw [← hK.card_eq, hne, Finset.card_empty]
      rw [h0]
      exact Nat.zero_le ω

/-- A finite interval intersection graph whose point-covering multiplicities are all at most `ω` is
`ω`-colorable. -/
theorem colorable_intervalIntersectionGraph_of_forall_card_le.{u} {V : Type u} [Fintype V]
    (I : V → ClosedInterval) {ω : ℕ} (hω : ∀ x : ℝ, (coveringFinset I x).card ≤ ω) :
    (intervalIntersectionGraph I).Colorable ω := by
  classical
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (J : W → ClosedInterval),
      Fintype.card W = n → (∀ x : ℝ, (coveringFinset J x).card ≤ ω) →
      (intervalIntersectionGraph J).Colorable ω from
    this (Fintype.card V) I rfl hω
  intro n
  induction n with
  | zero =>
    intro W _ J hcard _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact Colorable.of_isEmpty ω
  | succ n ih =>
    intro W _ J hcard hbound
    have hne : (Finset.univ : Finset W).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, hcard]
      exact Nat.succ_pos n
    obtain ⟨v₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset W) (fun v ↦ (J v).lo) hne
    let W' := { v : W // v ≠ v₀ }
    have hcard' : Fintype.card W' = n := by
      simp [W', hcard]
    let J' : W' → ClosedInterval := fun v ↦ J v.1
    have hbound' : ∀ x : ℝ, (coveringFinset J' x).card ≤ ω := by
      intro x
      have hsub : (coveringFinset J' x).image Subtype.val ⊆ coveringFinset J x := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        simpa [J'] using hu
      calc (coveringFinset J' x).card
          = ((coveringFinset J' x).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (coveringFinset J x).card := Finset.card_le_card hsub
        _ ≤ ω := hbound x
    obtain ⟨φ'⟩ := ih J' hcard' hbound'
    let S₀ : Finset W' := Finset.univ.filter fun u ↦ (J v₀).lo ∈ (J u.1).toSet
    have hS₀_card : S₀.card < ω := by
      have hsub : insert v₀ (S₀.image Subtype.val) ⊆ coveringFinset J (J v₀).lo := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (mem_coveringFinset J (J v).lo v).mpr (J v).lo_mem_toSet
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact (mem_coveringFinset J (J v₀).lo u.1).mpr hu
      have hv₀_notMem : v₀ ∉ S₀.image Subtype.val := by
        intro hmem
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
        exact u.2 hu
      have hle : S₀.card + 1 ≤ ω := by
        calc S₀.card + 1
            = (S₀.image Subtype.val).card + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective]
          _ = (insert v₀ (S₀.image Subtype.val)).card :=
              (Finset.card_insert_of_notMem hv₀_notMem).symm
          _ ≤ (coveringFinset J (J v₀).lo).card := Finset.card_le_card hsub
          _ ≤ ω := hbound (J v₀).lo
      omega
    have hlt_univ : (S₀.image φ').card < (Finset.univ : Finset (Fin ω)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_image_le.trans_lt hS₀_card
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    refine ⟨Coloring.mk (fun v ↦ if hv : v = v₀ then c₀ else φ' ⟨v, hv⟩) ?_⟩
    intro u v huv
    have hne_uv : u ≠ v := huv.1
    by_cases hu : u = v₀
    · subst hu
      have hv : v ≠ u := hne_uv.symm
      simp only [dite_true, hv, dite_false]
      intro heq
      apply hc₀
      refine Finset.mem_image.mpr ⟨⟨v, hv⟩, ?_, heq.symm⟩
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, ClosedInterval.mem_toSet_iff]
      have hadj := (intervalIntersectionGraph_adj_iff J u v).mp huv
      exact ⟨hmax v (Finset.mem_univ v), (le_max_left _ _).trans (hadj.2.trans (min_le_right _ _))⟩
    · by_cases hv : v = v₀
      · subst hv
        simp only [hu, dite_false, dite_true]
        intro heq
        apply hc₀
        refine Finset.mem_image.mpr ⟨⟨u, hu⟩, ?_, heq⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, ClosedInterval.mem_toSet_iff]
        have hadj := (intervalIntersectionGraph_adj_iff J u v).mp huv
        exact ⟨hmax u (Finset.mem_univ u),
          (le_max_right _ _).trans (hadj.2.trans (min_le_left _ _))⟩
      · simp only [hu, hv, dite_false]
        exact φ'.valid ⟨fun h ↦ hne_uv (congrArg Subtype.val h), huv.2⟩

/-- Every finite interval intersection graph is colorable in its clique number of colors. -/
theorem colorable_intervalIntersectionGraph_cliqueNum {V : Type*} [Finite V]
    (I : V → ClosedInterval) :
    (intervalIntersectionGraph I).Colorable (intervalIntersectionGraph I).cliqueNum := by
  have := Fintype.ofFinite V
  exact colorable_intervalIntersectionGraph_of_forall_card_le I (card_coveringFinset_le_cliqueNum I)

/-- Perfection of finite interval graphs: the chromatic number equals the clique number. -/
theorem chromaticNumber_intervalIntersectionGraph_eq_cliqueNum {V : Type*} [Finite V]
    (I : V → ClosedInterval) :
    (intervalIntersectionGraph I).chromaticNumber =
      ((intervalIntersectionGraph I).cliqueNum : ℕ∞) :=
  le_antisymm (colorable_intervalIntersectionGraph_cliqueNum I).chromaticNumber_le
    cliqueNum_le_chromaticNumber

/-- Every triangle-free finite interval intersection graph is `2`-colorable (bipartite). -/
theorem colorable_two_of_cliqueFree_three_intervalIntersectionGraph {V : Type*} [Finite V]
    (I : V → ClosedInterval) (h : (intervalIntersectionGraph I).CliqueFree 3) :
    (intervalIntersectionGraph I).Colorable 2 := by
  have := Fintype.ofFinite V
  refine colorable_intervalIntersectionGraph_of_forall_card_le I fun x ↦ ?_
  by_contra! hgt
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact h t ⟨(isClique_coveringFinset I x).subset htsub, htcard⟩

/-! ### `ω`-uncovered vertices and Kostochka–Nešetřil Lemma 1 -/

/-- A vertex `v` in an interval representation `I` is `ω`-uncovered if its interval contains some
real point `x` covered by at most `(ω - 1) / 2` intervals. -/
def IsUncovered {V : Type*} [Fintype V] (I : V → ClosedInterval) (ω : ℕ) (v : V) : Prop :=
  ∃ x ∈ (I v).toSet, ((coveringFinset I x).card : ℝ) ≤ ((ω : ℝ) - 1) / 2

@[simp]
lemma isUncovered_iff {V : Type*} [Fintype V] (I : V → ClosedInterval) (ω : ℕ) (v : V) :
    IsUncovered I ω v ↔ ∃ x ∈ (I v).toSet, 2 * (coveringFinset I x).card + 1 ≤ ω := by
  unfold IsUncovered
  constructor <;> rintro ⟨x, hx, hcard⟩ <;> refine ⟨x, hx, ?_⟩
  · have hreal : ((2 * (coveringFinset I x).card + 1 : ℕ) : ℝ) ≤ (ω : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  · have hreal : ((2 * (coveringFinset I x).card + 1 : ℕ) : ℝ) ≤ (ω : ℝ) := by
      exact_mod_cast hcard
    push_cast at hreal
    linarith

/-- Any induced subgraph of an interval intersection graph is the interval intersection graph of
the restricted interval family. -/
private lemma induce_intervalIntersectionGraph {V : Type*} (I : V → ClosedInterval) (S : Set V) :
    (intervalIntersectionGraph I).induce S = intervalIntersectionGraph (fun v : S ↦ I v.1) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [intervalIntersectionGraph_adj, Subtype.mk.injEq]

/-- Colorability of an induced subgraph of an interval intersection graph with clique number at
most `ω`. -/
private lemma colorable_induce_intervalIntersectionGraph {V : Type*} [Finite V]
    (I : V → ClosedInterval) {ω : ℕ} (hω : (intervalIntersectionGraph I).cliqueNum ≤ ω)
    (S : Set V) :
    ((intervalIntersectionGraph I).induce S).Colorable ω := by
  classical
  have := Fintype.ofFinite V
  rw [induce_intervalIntersectionGraph]
  refine colorable_intervalIntersectionGraph_of_forall_card_le (fun v : S ↦ I v.1) fun x ↦ ?_
  have hsub : (coveringFinset (fun v : S ↦ I v.1) x).image Subtype.val ⊆ coveringFinset I x := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    simpa using hu
  calc (coveringFinset (fun v : S ↦ I v.1) x).card
      = ((coveringFinset (fun v : S ↦ I v.1) x).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (coveringFinset I x).card := Finset.card_le_card hsub
    _ ≤ (intervalIntersectionGraph I).cliqueNum := card_coveringFinset_le_cliqueNum I x
    _ ≤ ω := hω

/-- Given two injective maps `f, g : α → Fin ω` on a finite type `α` that both avoid color `0`,
there is a permutation `σ` of `Fin ω` fixing `0` and mapping `f a` to `g a` for all `a : α`. -/
private lemma exists_perm_fix_zero_extending {α : Type*} [Finite α] {ω : ℕ} [NeZero ω]
    (f g : α → Fin ω) (hf : Function.Injective f) (hg : Function.Injective g)
    (hf0 : ∀ a, f a ≠ 0) (hg0 : ∀ a, g a ≠ 0) :
    ∃ σ : Equiv.Perm (Fin ω), σ 0 = 0 ∧ ∀ a, σ (f a) = g a := by
  let f' : Option α → Fin ω := Option.elim' 0 f
  let g' : Option α → Fin ω := Option.elim' 0 g
  have hf' : Function.Injective f' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (hf0 b)
    · exact absurd h (hf0 a)
    · exact congrArg some (hf h)
  have hg' : Function.Injective g' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (hg0 b)
    · exact absurd h (hg0 a)
    · exact congrArg some (hg h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f' g' hf' hg'
  exact ⟨σ, hσ none, fun a ↦ hσ (some a)⟩

/-- Recoloring an interval subgraph so that a small finset of vertices `T` (of size `< ω`) avoids
color `0`. -/
private lemma exists_coloring_avoiding_zero_on_finset {V : Type*} [Finite V]
    (I : V → ClosedInterval) {ω : ℕ} [NeZero ω] (hω : (intervalIntersectionGraph I).cliqueNum ≤ ω)
    (S : Set V) (T : Finset S) (hT : T.card < ω) :
    ∃ ψ : ((intervalIntersectionGraph I).induce S).Coloring (Fin ω),
      ∀ u ∈ T, ψ u ≠ 0 := by
  classical
  obtain ⟨ψ₀⟩ := colorable_induce_intervalIntersectionGraph I hω S
  have hlt : (T.image ψ₀).card < (Finset.univ : Finset (Fin ω)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt hT
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let e : Equiv.Perm (Fin ω) := Equiv.swap c 0
  refine ⟨((intervalIntersectionGraph I).induce S).recolorOfEquiv e ψ₀, fun u hu heq ↦ ?_⟩
  have hswap : e (ψ₀ u) = 0 := heq
  have hψu : ψ₀ u = c := e.injective (by simpa [e] using hswap)
  exact hc (Finset.mem_image.mpr ⟨u, hu, hψu⟩)

/-- Every interval intersection graph with clique number at most `ω` admits a proper
`Fin ω`-coloring that avoids color `0` on all `ω`-uncovered vertices. -/
theorem exists_coloring_avoiding_zero_on_isUncovered {V : Type*} [Fintype V]
    (I : V → ClosedInterval) {ω : ℕ} (hω : (intervalIntersectionGraph I).cliqueNum ≤ ω) :
    ∃ φ : (intervalIntersectionGraph I).Coloring (Fin ω),
      ∀ v, IsUncovered I ω v → (φ v).val ≠ 0 := by
  classical
  cases ω with
  | zero =>
    have h0 : (intervalIntersectionGraph I).cliqueNum = 0 := Nat.le_zero.mp hω
    have : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact cliqueNum_ne_zero_of_finite (intervalIntersectionGraph I) h0
    exact ⟨Coloring.ofIsEmpty, fun v ↦ isEmptyElim v⟩
  | succ ω' =>
    let ω := ω' + 1
    have : NeZero ω := ⟨Nat.succ_ne_zero ω'⟩
    -- Collect one low-multiplicity witness point for each uncovered vertex.
    let U : Finset V := Finset.univ.filter fun v ↦ IsUncovered I ω v
    have hwit : ∀ v ∈ U, ∃ x ∈ (I v).toSet, 2 * (coveringFinset I x).card + 1 ≤ ω := by
      intro v hv
      exact (isUncovered_iff I ω v).mp (Finset.mem_filter.mp hv).2
    let pt : { v // v ∈ U } → ℝ := fun v ↦ (hwit v.1 v.2).choose
    have hpt_mem : ∀ v : { v // v ∈ U }, pt v ∈ (I v.1).toSet :=
      fun v ↦ (hwit v.1 v.2).choose_spec.1
    have hpt_card : ∀ v : { v // v ∈ U }, 2 * (coveringFinset I (pt v)).card + 1 ≤ ω :=
      fun v ↦ (hwit v.1 v.2).choose_spec.2
    let P : Finset ℝ := Finset.univ.image pt
    by_cases hP : P.card = 0
    · obtain ⟨φ⟩ := colorable_intervalIntersectionGraph_of_forall_card_le I
        (fun x ↦ (card_coveringFinset_le_cliqueNum I x).trans hω)
      refine ⟨φ, fun v hv ↦ ?_⟩
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hmem : pt ⟨v, hvU⟩ ∈ P := Finset.mem_image.mpr ⟨⟨v, hvU⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.card_eq_zero] at hP
      exact absurd (hP ▸ hmem) (Finset.notMem_empty _)
    · -- Sort the finite nonempty set `P` of witness points into a strictly increasing sequence.
      let m := P.card
      have hm : 0 < m := Nat.pos_of_ne_zero hP
      let p : Fin m ↪o ℝ := P.orderEmbOfFin rfl
      have hp_card : ∀ j : Fin m, 2 * (coveringFinset I (p j)).card + 1 ≤ ω := by
        intro j
        have hmem : p j ∈ P := Finset.orderEmbOfFin_mem P rfl j
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
        rw [← hu]
        exact hpt_card u
      have hp_uncov : ∀ v, IsUncovered I ω v → ∃ j : Fin m, v ∈ coveringFinset I (p j) := by
        intro v hv
        have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hmem : pt ⟨v, hvU⟩ ∈ P := Finset.mem_image.mpr ⟨⟨v, hvU⟩, Finset.mem_univ _, rfl⟩
        have hrange : pt ⟨v, hvU⟩ ∈ Set.range p := by
          simpa [p, Finset.range_orderEmbOfFin] using hmem
        obtain ⟨j, hj⟩ := hrange
        exact ⟨j, (mem_coveringFinset I (p j) v).mpr (hj ▸ hpt_mem ⟨v, hvU⟩)⟩
      -- Define prefixes `W k` for `k ≤ m` and overlapping blocks `B k`.
      let W : ℕ → Set V := fun k ↦
        if hk : k < m then { v : V | (I v).lo ≤ p ⟨k, hk⟩ } else Set.univ
      let B : ℕ → Set V := fun k ↦
        if hk : k = 0 then
          { v : V | (I v).lo ≤ p ⟨0, hm⟩ }
        else if hkm : k < m then
          { v : V | p ⟨k - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one) hkm⟩
              ≤ (I v).hi ∧ (I v).lo ≤ p ⟨k, hkm⟩ }
        else
          { v : V | p ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ≤ (I v).hi }
      -- Induction on `k ≤ m`: color `W k` avoiding `0` on all `coveringFinset I (p j)` for `j ≤ k`.
      have hind : ∀ k ≤ m, ∃ φ : ((intervalIntersectionGraph I).induce (W k)).Coloring (Fin ω),
          ∀ (j : Fin m), j.val ≤ k → ∀ (u : W k), u.1 ∈ coveringFinset I (p j) → φ u ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro _
          let T0 : Finset (W 0) :=
            Finset.univ.filter fun u ↦ u.1 ∈ coveringFinset I (p ⟨0, hm⟩)
          have hT0_card : T0.card < ω := by
            have hsub : T0.image Subtype.val ⊆ coveringFinset I (p ⟨0, hm⟩) := by
              intro v hv
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
              exact (Finset.mem_filter.mp hu).2
            have hle : T0.card ≤ (coveringFinset I (p ⟨0, hm⟩)).card := by
              calc T0.card = (T0.image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
                _ ≤ (coveringFinset I (p ⟨0, hm⟩)).card := Finset.card_le_card hsub
            have h2 := hp_card ⟨0, hm⟩
            omega
          obtain ⟨ψ0, hψ0⟩ := exists_coloring_avoiding_zero_on_finset I hω (W 0) T0 hT0_card
          refine ⟨ψ0, fun j hj u hu ↦ hψ0 u ?_⟩
          have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.le_zero.mp hj)
          subst hj0
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        | succ k ih =>
          intro hkm
          have hk_lt : k < m := Nat.lt_of_succ_le hkm
          obtain ⟨φk, hφk⟩ := ih (Nat.le_of_succ_le hkm)
          -- Bound the union `T` of boundary cliques inside `B (k + 1)`.
          let T : Finset (B (k + 1)) :=
            Finset.univ.filter fun u ↦
              u.1 ∈ coveringFinset I (p ⟨k, hk_lt⟩) ∨
              ∃ hlt : k + 1 < m, u.1 ∈ coveringFinset I (p ⟨k + 1, hlt⟩)
          have hT_card : T.card < ω := by
            by_cases hlt : k + 1 < m
            · have hsub : T.image Subtype.val ⊆
                  coveringFinset I (p ⟨k, hk_lt⟩) ∪ coveringFinset I (p ⟨k + 1, hlt⟩) := by
                intro v hv
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
                rcases (Finset.mem_filter.mp hu).2 with h1 | ⟨hlt', h2⟩
                · exact Finset.mem_union_left _ h1
                · exact Finset.mem_union_right _ h2
              have hle : T.card ≤ (coveringFinset I (p ⟨k, hk_lt⟩)).card +
                  (coveringFinset I (p ⟨k + 1, hlt⟩)).card := by
                calc T.card = (T.image Subtype.val).card :=
                      (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  _ ≤ (coveringFinset I (p ⟨k, hk_lt⟩) ∪ coveringFinset I (p ⟨k + 1, hlt⟩)).card :=
                      Finset.card_le_card hsub
                  _ ≤ _ := Finset.card_union_le _ _
              have h1 := hp_card ⟨k, hk_lt⟩
              have h2 := hp_card ⟨k + 1, hlt⟩
              omega
            · have hsub : T.image Subtype.val ⊆ coveringFinset I (p ⟨k, hk_lt⟩) := by
                intro v hv
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
                rcases (Finset.mem_filter.mp hu).2 with h1 | ⟨hlt', _⟩
                · exact h1
                · exact absurd hlt' hlt
              have hle : T.card ≤ (coveringFinset I (p ⟨k, hk_lt⟩)).card := by
                calc T.card = (T.image Subtype.val).card :=
                      (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  _ ≤ (coveringFinset I (p ⟨k, hk_lt⟩)).card := Finset.card_le_card hsub
              have h1 := hp_card ⟨k, hk_lt⟩
              omega
          obtain ⟨ψ, hψ⟩ := exists_coloring_avoiding_zero_on_finset I hω (B (k + 1)) T hT_card
          -- Characterize `W k`, `B (k + 1)`, and `W (k + 1)`.
          have hWk_mem : ∀ v, v ∈ W k ↔ (I v).lo ≤ p ⟨k, hk_lt⟩ := fun v ↦ by
            simp [W, hk_lt]
          have hB_mem : ∀ v, v ∈ B (k + 1) ↔
              p ⟨k, hk_lt⟩ ≤ (I v).hi ∧ v ∈ W (k + 1) := by
            intro v
            by_cases hlt : k + 1 < m
            · simp [B, W, hlt]
            · have hkeq : k = m - 1 := by omega
              subst hkeq
              simp [B, W, hlt]
          have hWk_sub : W k ⊆ W (k + 1) := by
            intro v hv
            by_cases hlt : k + 1 < m
            · simp only [W, hlt, dite_true, Set.mem_ofPred_eq]
              have hv' : (I v).lo ≤ p ⟨k, hk_lt⟩ := (hWk_mem v).mp hv
              have hmono : p ⟨k, hk_lt⟩ ≤ p ⟨k + 1, hlt⟩ :=
                p.monotone (by simp [Fin.le_iff_val_le_val])
              exact hv'.trans hmono
            · simp [W, hlt]
          have hcover : ∀ v ∈ W (k + 1), v ∈ W k ∨ v ∈ B (k + 1) := by
            intro v hv
            by_cases hlo : (I v).lo ≤ p ⟨k, hk_lt⟩
            · exact Or.inl ((hWk_mem v).mpr hlo)
            · push Not at hlo
              exact Or.inr ((hB_mem v).mpr ⟨le_of_lt (hlo.trans_le (I v).hle), hv⟩)
          -- On the overlap clique `Sk = coveringFinset I (p ⟨k, hk_lt⟩)`, align `ψ` to `φk`
          -- via a permutation `σ` of `Fin ω` fixing `0`.
          let Sk : Finset V := coveringFinset I (p ⟨k, hk_lt⟩)
          have hSk_Wk : ∀ v ∈ Sk, v ∈ W k := by
            intro v hv
            exact (hWk_mem v).mpr ((mem_coveringFinset I _ v).mp hv).1
          have hSk_B : ∀ v ∈ Sk, v ∈ B (k + 1) := by
            intro v hv
            have hmem := (mem_coveringFinset I _ v).mp hv
            exact (hB_mem v).mpr ⟨hmem.2, hWk_sub ((hWk_mem v).mpr hmem.1)⟩
          let f : Sk → Fin ω := fun v ↦ ψ ⟨v.1, hSk_B v.1 v.2⟩
          let g : Sk → Fin ω := fun v ↦ φk ⟨v.1, hSk_Wk v.1 v.2⟩
          have hf_inj : Function.Injective f := by
            intro u v huv
            by_contra hne
            have hval : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
            have hadj : ((intervalIntersectionGraph I).induce (B (k + 1))).Adj
                ⟨u.1, hSk_B u.1 u.2⟩ ⟨v.1, hSk_B v.1 v.2⟩ :=
              isClique_coveringFinset I (p ⟨k, hk_lt⟩) u.2 v.2 hval
            exact ψ.valid hadj huv
          have hg_inj : Function.Injective g := by
            intro u v huv
            by_contra hne
            have hval : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
            have hadj : ((intervalIntersectionGraph I).induce (W k)).Adj
                ⟨u.1, hSk_Wk u.1 u.2⟩ ⟨v.1, hSk_Wk v.1 v.2⟩ :=
              isClique_coveringFinset I (p ⟨k, hk_lt⟩) u.2 v.2 hval
            exact φk.valid hadj huv
          have hf0 : ∀ u : Sk, f u ≠ 0 := fun u ↦
            hψ ⟨u.1, hSk_B u.1 u.2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl u.2⟩)
          have hg0 : ∀ u : Sk, g u ≠ 0 := fun u ↦
            hφk ⟨k, hk_lt⟩ le_rfl ⟨u.1, hSk_Wk u.1 u.2⟩ u.2
          obtain ⟨σ, hσ0, hσ_eq⟩ := exists_perm_fix_zero_extending f g hf_inj hg_inj hf0 hg0
          -- Glue `φk` on `W k` and `σ ∘ ψ` on `B (k + 1) \ W k`.
          let col : W (k + 1) → Fin ω := fun u ↦
            if hu : u.1 ∈ W k then φk ⟨u.1, hu⟩
            else σ (ψ ⟨u.1, (hcover u.1 u.2).resolve_left hu⟩)
          have hcol_B : ∀ (u : W (k + 1)) (huB : u.1 ∈ B (k + 1)),
              col u = σ (ψ ⟨u.1, huB⟩) := by
            intro u huB
            by_cases huW : u.1 ∈ W k
            · have huSk : u.1 ∈ Sk := (mem_coveringFinset I _ u.1).mpr
                ⟨(hWk_mem u.1).mp huW, ((hB_mem u.1).mp huB).1⟩
              simp only [col, huW, dite_true]
              exact (hσ_eq ⟨u.1, huSk⟩).symm
            · simp only [col, huW, dite_false]
          have hvalid : ∀ {u v : W (k + 1)},
              ((intervalIntersectionGraph I).induce (W (k + 1))).Adj u v → col u ≠ col v := by
            intro u v huv
            have huv' : (intervalIntersectionGraph I).Adj u.1 v.1 := huv
            by_cases huW : u.1 ∈ W k <;> by_cases hvW : v.1 ∈ W k
            · simp only [col, huW, hvW, dite_true]
              exact φk.valid (show ((intervalIntersectionGraph I).induce (W k)).Adj
                ⟨u.1, huW⟩ ⟨v.1, hvW⟩ from huv')
            · have hvB : v.1 ∈ B (k + 1) := (hcover v.1 v.2).resolve_left hvW
              have hv_lo : p ⟨k, hk_lt⟩ < (I v.1).lo := by
                have := mt (hWk_mem v.1).mpr hvW
                linarith
              obtain ⟨x, hxu, hxv⟩ := huv'.2
              have hu_hi : p ⟨k, hk_lt⟩ ≤ (I u.1).hi := by
                linarith [hxu.2, hxv.1]
              have huB : u.1 ∈ B (k + 1) := (hB_mem u.1).mpr ⟨hu_hi, u.2⟩
              rw [hcol_B u huB, hcol_B v hvB]
              have hadjB : ((intervalIntersectionGraph I).induce (B (k + 1))).Adj
                  ⟨u.1, huB⟩ ⟨v.1, hvB⟩ := huv'
              exact fun h ↦ ψ.valid hadjB (σ.injective h)
            · have huB : u.1 ∈ B (k + 1) := (hcover u.1 u.2).resolve_left huW
              have hu_lo : p ⟨k, hk_lt⟩ < (I u.1).lo := by
                have := mt (hWk_mem u.1).mpr huW
                linarith
              obtain ⟨x, hxu, hxv⟩ := huv'.2
              have hv_hi : p ⟨k, hk_lt⟩ ≤ (I v.1).hi := by
                linarith [hxv.2, hxu.1]
              have hvB : v.1 ∈ B (k + 1) := (hB_mem v.1).mpr ⟨hv_hi, v.2⟩
              rw [hcol_B u huB, hcol_B v hvB]
              have hadjB : ((intervalIntersectionGraph I).induce (B (k + 1))).Adj
                  ⟨u.1, huB⟩ ⟨v.1, hvB⟩ := huv'
              exact fun h ↦ ψ.valid hadjB (σ.injective h)
            · have huB : u.1 ∈ B (k + 1) := (hcover u.1 u.2).resolve_left huW
              have hvB : v.1 ∈ B (k + 1) := (hcover v.1 v.2).resolve_left hvW
              rw [hcol_B u huB, hcol_B v hvB]
              have hadjB : ((intervalIntersectionGraph I).induce (B (k + 1))).Adj
                  ⟨u.1, huB⟩ ⟨v.1, hvB⟩ := huv'
              exact fun h ↦ ψ.valid hadjB (σ.injective h)
          refine ⟨Coloring.mk col hvalid, fun j hj u hu ↦ ?_⟩
          change col u ≠ 0
          rcases Nat.lt_or_eq_of_le hj with hlt_j | heq_j
          · have hjle : j.val ≤ k := Nat.le_of_lt_succ hlt_j
            have huW : u.1 ∈ W k := by
              have hmem := (mem_coveringFinset I _ u.1).mp hu
              have hmono : p j ≤ p ⟨k, hk_lt⟩ := p.monotone (by simpa [Fin.le_iff_val_le_val])
              exact (hWk_mem u.1).mpr (hmem.1.trans hmono)
            simpa only [col, huW, dite_true] using hφk j hjle ⟨u.1, huW⟩ hu
          · have hlt_m : k + 1 < m := heq_j ▸ j.isLt
            have hj_eq : j = ⟨k + 1, hlt_m⟩ := Fin.ext heq_j
            subst hj_eq
            have hmem := (mem_coveringFinset I _ u.1).mp hu
            have hmono : p ⟨k, hk_lt⟩ ≤ p ⟨k + 1, hlt_m⟩ :=
              p.monotone (by simp [Fin.le_iff_val_le_val])
            have huB : u.1 ∈ B (k + 1) := (hB_mem u.1).mpr ⟨hmono.trans hmem.2, u.2⟩
            rw [hcol_B u huB]
            have hψ_ne : ψ ⟨u.1, huB⟩ ≠ 0 :=
              hψ ⟨u.1, huB⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hlt_m, hu⟩⟩)
            exact fun h ↦ hψ_ne (σ.injective (h.trans hσ0.symm))
      -- Extract the global coloring at `k = m`, where `W m = Set.univ`.
      obtain ⟨φm, hφm⟩ := hind m le_rfl
      have hWm : ∀ v : V, v ∈ W m := fun v ↦ by simp [W]
      refine ⟨Coloring.mk (fun v ↦ φm ⟨v, hWm v⟩) (fun huv ↦ φm.valid huv), fun v hv ↦ ?_⟩
      obtain ⟨j, hj⟩ := hp_uncov v hv
      have hne0 := hφm j (Nat.le_of_lt j.isLt) ⟨v, hWm v⟩ hj
      exact fun hval ↦ hne0 (Fin.ext hval)

/-! ### Non-degenerate intended-domain witness -/

/-- A concrete 6-interval family with clique number `3` containing both covered and `3`-uncovered
vertices, witnessing `exists_coloring_avoiding_zero_on_isUncovered` on a non-degenerate domain. -/
def witnessIntervals : Fin 6 → ClosedInterval
  | 0 => ⟨0, 3, by norm_num⟩
  | 1 => ⟨0, 3, by norm_num⟩
  | 2 => ⟨0, 3, by norm_num⟩
  | 3 => ⟨4, 5, by norm_num⟩
  | 4 => ⟨6, 9, by norm_num⟩
  | 5 => ⟨6, 9, by norm_num⟩

/-- On `witnessIntervals`, the clique number is at most `3`, vertex `3` is `3`-uncovered, and
`exists_coloring_avoiding_zero_on_isUncovered` produces a proper `Fin 3`-coloring avoiding color `0`
at vertex `3`. -/
theorem witnessIntervals_coloring_avoiding_zero :
    (intervalIntersectionGraph witnessIntervals).cliqueNum ≤ 3 ∧
      IsUncovered witnessIntervals 3 3 ∧
      ∃ φ : (intervalIntersectionGraph witnessIntervals).Coloring (Fin 3),
        ∀ v, IsUncovered witnessIntervals 3 v → (φ v).val ≠ 0 := by
  have hω : (intervalIntersectionGraph witnessIntervals).cliqueNum ≤ 3 := by
    rw [cliqueNum_intervalIntersectionGraph_le_iff]
    intro x
    by_cases h1 : x ≤ 3
    · have hsub : coveringFinset witnessIntervals x ⊆ ({0, 1, 2} : Finset (Fin 6)) := by
        intro v hv
        rw [mem_coveringFinset, ClosedInterval.mem_toSet_iff] at hv
        fin_cases v <;> simp_all [witnessIntervals] <;> linarith
      exact (Finset.card_le_card hsub).trans (by decide)
    · by_cases h2 : x ≤ 5
      · have hsub : coveringFinset witnessIntervals x ⊆ ({3} : Finset (Fin 6)) := by
          intro v hv
          rw [mem_coveringFinset, ClosedInterval.mem_toSet_iff] at hv
          fin_cases v <;> simp_all [witnessIntervals] <;> linarith
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : coveringFinset witnessIntervals x ⊆ ({4, 5} : Finset (Fin 6)) := by
          intro v hv
          rw [mem_coveringFinset, ClosedInterval.mem_toSet_iff] at hv
          fin_cases v <;> simp_all [witnessIntervals] <;> linarith
        exact (Finset.card_le_card hsub).trans (by decide)
  have huncov : IsUncovered witnessIntervals 3 3 := by
    rw [isUncovered_iff]
    refine ⟨4.5, ⟨by norm_num [witnessIntervals], by norm_num [witnessIntervals]⟩, ?_⟩
    have hsub : coveringFinset witnessIntervals 4.5 ⊆ ({3} : Finset (Fin 6)) := by
      intro v hv
      rw [mem_coveringFinset, ClosedInterval.mem_toSet_iff] at hv
      fin_cases v <;> simp_all [witnessIntervals] <;> norm_num at hv
    have hcard : (coveringFinset witnessIntervals 4.5).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by decide)
    omega
  exact ⟨hω, huncov, exists_coloring_avoiding_zero_on_isUncovered witnessIntervals hω⟩

end Papers.arxiv_2309_06072

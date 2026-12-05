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

public import PaperLib.Combinatorics.SimpleGraph.SubdivisionMetric.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# 1-Stars and Canonical Indexed 1-Star Models

This module develops the graph-theoretic structure of `1`-stars used in the resolution of the union
vertex-distinguishing chromatic index conjecture.

A `1`-star is a graph obtained from a star on at least three vertices by subdividing a subset of
its edges once each (`SimpleGraph.subdivideEdges`, `Papers.arxiv_2303_02757.IsOneStar`). Every
finite `1`-star is isomorphic to a canonical `Fin`-indexed model
`Papers.arxiv_2303_02757.oneStarModel d l` (`2 ≤ d`, `l ≤ d`) whose vertex ordering interleaves
the `l` subdividing vertices and their leaf neighbors before the remaining `d - l` unsubdivided
leaves.

## Main declarations

* `Papers.arxiv_2303_02757.IsOneStar`: predicate that a graph is isomorphic to a `1`-subdivision
  of a star on at least three vertices.
* `Papers.arxiv_2303_02757.isTree_subdivideEdges_starGraph`: any edge subdivision of a star graph
  is a tree.
* `Papers.arxiv_2303_02757.oneStarModel`: canonical `1`-star on `Fin (d + l + 1)` with `d` arms,
  `l` of which are subdivided once.
* `Papers.arxiv_2303_02757.isOneStar_oneStarModel`: `oneStarModel d l` is a `1`-star for `2 ≤ d`
  and `l ≤ d`.
* `Papers.arxiv_2303_02757.IsOneStar.exists_iso_oneStarModel`: every finite `1`-star is
  isomorphic to `oneStarModel d l` for some `2 ≤ d` and `l ≤ d`.
* `Papers.arxiv_2303_02757.isOneStar_pathGraph_three`, `isOneStar_pathGraph_four`,
  `isOneStar_pathGraph_five`: paths on `3`, `4`, and `5` vertices are `1`-stars.

## Source correspondence

* Edge subdivision and `1`-star definition (`main.tex`, line 123): `IsOneStar`.
* Canonical vertex ordering of a `1`-star inside the proof of `\label{thm:forest}` (`main.tex`,
  lines 193–200): `oneStarModel`, `isOneStar_oneStarModel`, `IsOneStar.exists_iso_oneStarModel`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2303_02757

open SimpleGraph

/-! ### Private isomorphism and star-subdivision helpers -/

private lemma subdivideEdges_adj_rec {V₁ V₂ : Type*} {G : SimpleGraph V₁} {M : Set (Sym2 V₁)}
    {H : SimpleGraph V₂} (f : V₁ ⊕ M → V₂)
    (h1 : ∀ u v : V₁, (G.subdivideEdges M).Adj (.inl u) (.inl v) → H.Adj (f (.inl u)) (f (.inl v)))
    (h2 : ∀ (u : V₁) (s : M), (G.subdivideEdges M).Adj (.inl u) (.inr s) →
      H.Adj (f (.inl u)) (f (.inr s)))
    {a b : V₁ ⊕ M} (hab : (G.subdivideEdges M).Adj a b) : H.Adj (f a) (f b) := by
  rcases a with u | s <;> rcases b with v | s'
  · exact h1 u v hab
  · exact h2 u s' hab
  · exact (h2 v s hab.symm).symm
  · exact (not_subdivideEdges_adj_inr_inr G M s s' hab).elim

private noncomputable def isoOfEquivOfHom {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (hconn : H₁.Preconnected) (hacyc : H₂.IsAcyclic) (e : V₁ ≃ V₂)
    (hom : ∀ ⦃x y : V₁⦄, H₁.Adj x y → H₂.Adj (e x) (e y)) : H₁ ≃g H₂ where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    refine ⟨fun hadj ↦ ?_, fun h ↦ hom h⟩
    let f : H₁ →g H₂ := ⟨e, fun h ↦ hom h⟩
    obtain ⟨p, hp⟩ := hconn.exists_isPath x y
    have hp' : (p.map f).IsPath := hp.map (f := f) e.injective
    have heq := (hacyc.subsingleton_path (e x) (e y)).elim ⟨p.map f, hp'⟩ (.singleton hadj)
    have hedges : (p.map f).edges = [s(e x, e y)] := by
      simpa using congrArg (fun q : H₂.Path (e x) (e y) ↦ q.1.edges) heq
    rw [Walk.edges_map] at hedges
    cases hp_edges : p.edges with
    | nil => rw [hp_edges] at hedges; simp at hedges
    | cons e₀ tl =>
      rw [hp_edges, List.map_cons, List.cons.injEq] at hedges
      have he₀ : e₀ = s(x, y) := Sym2.map.injective e.injective hedges.1
      exact p.adj_of_mem_edges (hp_edges ▸ he₀ ▸ List.mem_cons_self)

private lemma starGraph_edge_eq_of_mem_of_ne {W : Type*} {r x : W} (hx : x ≠ r)
    {e : Sym2 W} (he : e ∈ (starGraph r).edgeSet) (hxe : x ∈ e) : e = s(x, r) := by
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff] at hxe
  rcases (starGraph_adj.mp he).2 with rfl | rfl <;> rcases hxe with rfl | rfl
  · exact absurd rfl hx
  · exact Sym2.eq_swap
  · rfl
  · exact absurd rfl hx

/-- Subdividing any subset `M` of edges of a star graph yields a tree. -/
theorem isTree_subdivideEdges_starGraph {W : Type*} (r : W) {M : Set (Sym2 W)}
    (hM : M ⊆ (starGraph r).edgeSet) : ((starGraph r).subdivideEdges M).IsTree := by
  classical
  have hconn : (starGraph r).Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨r, fun w ↦ by
      rcases eq_or_ne w r with rfl | hwr
      · exact Reachable.rfl
      · exact (starGraph_center_adj hwr.symm).reachable⟩
  refine ⟨hconn.subdivideEdges hM, ?_⟩
  let height : W ⊕ M → ℕ
    | .inl w => if w = r then 0 else 2
    | .inr _ => 1
  refine isAcyclic_of_forall_adj_le_eq height fun v u w hvu hvw hfu hfw ↦ ?_
  rcases v with x | s
  · rcases eq_or_ne x r with rfl | hxr
    · rcases u with u' | s'
      · have hu' : u' = x := by by_contra hne; simp [height, hne] at hfu
        subst hu'
        exact (((starGraph u').subdivideEdges M).loopless.irrefl _ hvu).elim
      · simp [height] at hfu
    · have hleaf : ∀ z, ((starGraph r).subdivideEdges M).Adj (.inl x) z →
          (∀ s₀ : M, s₀.1 = s(x, r) → z = .inr s₀) ∧
            ((∀ s₀ : M, s₀.1 ≠ s(x, r)) → z = .inl r) := by
        rintro (y | s') hxz
        · obtain ⟨hxy, hnotM⟩ := (subdivideEdges_adj_inl_inl (starGraph r) M x y).mp hxz
          have hyr : y = r := (starGraph_adj.mp hxy).2.resolve_left hxr
          subst hyr
          refine ⟨fun s₀ hs₀ ↦ (hnotM (hs₀ ▸ s₀.2)).elim, fun _ ↦ rfl⟩
        · have hmem : x ∈ s'.1 := (subdivideEdges_adj_inl_inr_of_subset hM x s').mp hxz
          have heq := starGraph_edge_eq_of_mem_of_ne hxr (hM s'.2) hmem
          exact ⟨fun s₀ hs₀ ↦ congrArg Sum.inr (Subtype.ext (heq.trans hs₀.symm)),
            fun hnone ↦ (hnone s' heq).elim⟩
      by_cases hex : ∃ s₀ : M, s₀.1 = s(x, r)
      · obtain ⟨s₀, hs₀⟩ := hex
        exact ((hleaf u hvu).1 s₀ hs₀).trans ((hleaf w hvw).1 s₀ hs₀).symm
      · push Not at hex
        exact ((hleaf u hvu).2 hex).trans ((hleaf w hvw).2 hex).symm
  · rcases u with u' | su
    · rcases w with w' | sw
      · have hu' : u' = r := by by_contra h; simp [height, h] at hfu
        have hw' : w' = r := by by_contra h; simp [height, h] at hfw
        rw [hu', hw']
      · exact (not_subdivideEdges_adj_inr_inr (starGraph r) M s sw hvw).elim
    · exact (not_subdivideEdges_adj_inr_inr (starGraph r) M s su hvu).elim

/-! ### 1-Stars -/

/-- A graph is a `1`-star if it is obtained from a star graph on at least three vertices by
subdividing each edge in some subset of its edge set once. -/
def IsOneStar {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (r : W) (M : Set (Sym2 W)),
    M ⊆ (starGraph r).edgeSet ∧ 3 ≤ ENat.card W ∧
    Nonempty (G ≃g (starGraph r).subdivideEdges M)

/-- Explicit existential characterization of `IsOneStar`. -/
theorem isOneStar_def {V : Type u} (G : SimpleGraph V) :
    IsOneStar G ↔ ∃ (W : Type u) (r : W) (M : Set (Sym2 W)),
      M ⊆ (starGraph r).edgeSet ∧ 3 ≤ ENat.card W ∧
      Nonempty (G ≃g (starGraph r).subdivideEdges M) :=
  Iff.rfl

@[simp, grind =]
theorem isOneStar_iff {V : Type u} {G : SimpleGraph V} :
    IsOneStar G ↔ ∃ (W : Type u) (r : W) (M : Set (Sym2 W)),
      M ⊆ (starGraph r).edgeSet ∧ 3 ≤ ENat.card W ∧
      Nonempty (G ≃g (starGraph r).subdivideEdges M) :=
  Iff.rfl

private lemma iso_isOneStar_imp {U : Type u} {U' : Type v} {H : SimpleGraph U}
    {H' : SimpleGraph U'} (g : H ≃g H') (hH : IsOneStar H) : IsOneStar H' := by
  obtain ⟨W, r, M, hM, hW, ⟨e⟩⟩ := hH
  let ι : W → U' := fun w ↦ g (e.symm (.inl w))
  have hι : Function.Injective ι := g.injective.comp (e.symm.injective.comp Sum.inl_injective)
  let φ : W ≃ Set.range ι := Equiv.ofInjective ι hι
  let starIso : starGraph r ≃g starGraph (φ r) :=
    { toEquiv := φ
      map_rel_iff' := by simp [starGraph_adj, φ.injective.eq_iff] }
  refine ⟨Set.range ι, φ r, Sym2.map starIso '' M, ?_, ?_,
    ⟨g.symm.trans (e.trans (starIso.subdivideEdges M))⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ (starGraph r).edgeSet := hM hs
    induction s using Sym2.ind with | _ a b =>
    simpa using starIso.map_adj_iff.mpr hs'
  · rwa [← ENat.card_congr φ]

/-- Graph isomorphisms preserve `IsOneStar` across arbitrary universes. -/
theorem iso_isOneStar_iff {V : Type u} {V' : Type v} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') : IsOneStar G ↔ IsOneStar G' :=
  ⟨iso_isOneStar_imp f, iso_isOneStar_imp f.symm⟩

/-- Every `1`-star has `ENat.card` at least `3`. -/
theorem IsOneStar.three_le_enatCard {V : Type*} {G : SimpleGraph V} (hG : IsOneStar G) :
    3 ≤ ENat.card V := by
  obtain ⟨W, r, M, -, hW, ⟨e⟩⟩ := hG
  exact hW.trans (ENat.card_le_card_of_injective
    (e.symm.injective.comp (Sum.inl_injective : Function.Injective (Sum.inl : W → W ⊕ M))))

/-- Every finite `1`-star has at least `3` vertices. -/
theorem IsOneStar.three_le_card {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsOneStar G) :
    3 ≤ Nat.card V := by
  have h := hG.three_le_enatCard
  rw [ENat.card_eq_coe_natCard] at h
  exact Nat.cast_le.mp h

/-- Every `1`-star is a tree. -/
theorem IsOneStar.isTree {V : Type*} {G : SimpleGraph V} (hG : IsOneStar G) : G.IsTree := by
  obtain ⟨W, r, M, hM, -, ⟨e⟩⟩ := hG
  exact e.isTree_iff.mpr (isTree_subdivideEdges_starGraph r hM)

/-! ### Canonical indexed 1-star model -/

private def oneStarBaseRel (d l a b : ℕ) : Prop :=
  let _ := d
  (a = 0 ∧ ((∃ j < l, b = 2 * j + 1) ∨ 2 * l + 1 ≤ b)) ∨
    ∃ j < l, a = 2 * j + 1 ∧ b = 2 * j + 2

private lemma oneStarBaseRel_lt {d l a b : ℕ} (h : oneStarBaseRel d l a b) : a < b := by
  rcases h with ⟨rfl, ⟨j, _, rfl⟩ | hb⟩ | ⟨j, _, rfl, rfl⟩ <;> omega

/-- The canonical `1`-star on `Fin (d + l + 1)` with `d` arms, the first `l` of which are
subdivided once, ordered as `v, u_1, v_1, ..., u_l, v_l, v_{l+1}, ..., v_d`:
* `0` is the center `v`;
* for `j < l`, `2 * j + 1` is the subdivision vertex `u_{j+1}` (adjacent to `0` and `2 * j + 2`)
  and `2 * j + 2` is the leaf `v_{j+1}` (adjacent only to `2 * j + 1`);
* vertices `k` with `2 * l + 1 ≤ k` are the unsubdivided leaves `v_{l+1}, ..., v_d` (adjacent only
  to `0`). -/
def oneStarModel (d l : ℕ) : SimpleGraph (Fin (d + l + 1)) where
  Adj i k := oneStarBaseRel d l i.1 k.1 ∨ oneStarBaseRel d l k.1 i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (Nat.lt_irrefl _ ∘ oneStarBaseRel_lt)
    (Nat.lt_irrefl _ ∘ oneStarBaseRel_lt)⟩

/-- Explicit characterization of adjacency in `oneStarModel`. -/
theorem oneStarModel_def (d l : ℕ) (i k : Fin (d + l + 1)) :
    (oneStarModel d l).Adj i k ↔
      ((i.1 = 0 ∧ ((∃ j < l, k.1 = 2 * j + 1) ∨ 2 * l + 1 ≤ k.1)) ∨
        ∃ j < l, i.1 = 2 * j + 1 ∧ k.1 = 2 * j + 2) ∨
      ((k.1 = 0 ∧ ((∃ j < l, i.1 = 2 * j + 1) ∨ 2 * l + 1 ≤ i.1)) ∨
        ∃ j < l, k.1 = 2 * j + 1 ∧ i.1 = 2 * j + 2) :=
  Iff.rfl

/-- Decidable adjacency on `oneStarModel`. -/
scoped instance instDecidableRelOneStarModelAdj (d l : ℕ) :
    DecidableRel (oneStarModel d l).Adj :=
  fun i k ↦ decidable_of_iff
    (((i.1 = 0 ∧ ((k.1 < 2 * l ∧ k.1 % 2 = 1) ∨ 2 * l + 1 ≤ k.1)) ∨
        (i.1 < 2 * l ∧ i.1 % 2 = 1 ∧ k.1 = i.1 + 1)) ∨
      ((k.1 = 0 ∧ ((i.1 < 2 * l ∧ i.1 % 2 = 1) ∨ 2 * l + 1 ≤ i.1)) ∨
        (k.1 < 2 * l ∧ k.1 % 2 = 1 ∧ i.1 = k.1 + 1)))
    (by
      have aux (a b : ℕ) :
          ((a = 0 ∧ ((b < 2 * l ∧ b % 2 = 1) ∨ 2 * l + 1 ≤ b)) ∨
              (a < 2 * l ∧ a % 2 = 1 ∧ b = a + 1)) ↔
            ((a = 0 ∧ ((∃ j < l, b = 2 * j + 1) ∨ 2 * l + 1 ≤ b)) ∨
              ∃ j < l, a = 2 * j + 1 ∧ b = 2 * j + 2) :=
        ⟨fun | .inl ⟨ha, .inl ⟨_, _⟩⟩ => .inl ⟨ha, .inl ⟨b / 2, by omega, by omega⟩⟩
             | .inl ⟨ha, .inr hb⟩ => .inl ⟨ha, .inr hb⟩
             | .inr ⟨_, _, _⟩ => .inr ⟨a / 2, by omega, by omega, by omega⟩,
         fun | .inl ⟨ha, .inl ⟨_, _, _⟩⟩ => .inl ⟨ha, .inl ⟨by omega, by omega⟩⟩
             | .inl ⟨ha, .inr hb⟩ => .inl ⟨ha, .inr hb⟩
             | .inr ⟨_, _, _, _⟩ => .inr ⟨by omega, by omega, by omega⟩⟩
      rw [oneStarModel_def, aux i.1 k.1, aux k.1 i.1])

/-- Characterization of adjacency `(oneStarModel d l).Adj i k` when `i ≤ k`. -/
theorem oneStarModel_adj_iff_of_le {d l : ℕ} {i k : Fin (d + l + 1)} (hik : i ≤ k) :
    (oneStarModel d l).Adj i k ↔
      (i.1 = 0 ∧ ((∃ j < l, k.1 = 2 * j + 1) ∨ 2 * l + 1 ≤ k.1)) ∨
        ∃ j < l, i.1 = 2 * j + 1 ∧ k.1 = 2 * j + 2 :=
  ⟨fun h ↦ h.elim id fun hk ↦ absurd (oneStarBaseRel_lt hk) (Nat.not_lt.mpr hik), Or.inl⟩

/-- Neighbors of the center `0` in `oneStarModel d l`: the odd subdivision vertices `2 * j + 1`
(`j < l`) and the unsubdivided leaves `k` with `2 * l + 1 ≤ k.1`. -/
theorem oneStarModel_adj_zero {d l : ℕ} (k : Fin (d + l + 1)) :
    (oneStarModel d l).Adj 0 k ↔ (∃ j < l, k.1 = 2 * j + 1) ∨ 2 * l + 1 ≤ k.1 := by
  rw [oneStarModel_adj_iff_of_le (Fin.zero_le k)]; simp

/-- Symmetric form of `oneStarModel_adj_zero`. -/
theorem oneStarModel_adj_zero_right {d l : ℕ} (i : Fin (d + l + 1)) :
    (oneStarModel d l).Adj i 0 ↔ (∃ j < l, i.1 = 2 * j + 1) ∨ 2 * l + 1 ≤ i.1 := by
  rw [adj_comm, oneStarModel_adj_zero]

/-- Neighbors of a subdivision vertex `u` with `u.1 = 2 * j + 1` (`j < l`) in `oneStarModel d l`:
precisely the center `0` and its leaf `2 * j + 2`. -/
theorem oneStarModel_adj_odd {d l j : ℕ} (hj : j < l) {u : Fin (d + l + 1)} (hu : u.1 = 2 * j + 1)
    (k : Fin (d + l + 1)) : (oneStarModel d l).Adj u k ↔ k.1 = 0 ∨ k.1 = 2 * j + 2 := by
  rw [oneStarModel_def, hu]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hk0 ↦ .inr (.inl ⟨hk0, .inl ⟨j, hj, rfl⟩⟩))
    (fun hk2 ↦ .inl (.inr ⟨j, hj, rfl, hk2⟩))⟩
  rcases h with (⟨_, _⟩ | ⟨_, _, _, _⟩) | (⟨hk0, _⟩ | ⟨_, _, _, _⟩)
  exacts [by omega, .inr (by omega), .inl hk0, by omega]

/-- Neighbors of a subdivided leaf `v` with `v.1 = 2 * j + 2` (`j < l`) in `oneStarModel d l`:
solely its subdivision vertex `2 * j + 1`. -/
theorem oneStarModel_adj_even {d l j : ℕ} (hj : j < l) {v : Fin (d + l + 1)}
    (hv : v.1 = 2 * j + 2) (k : Fin (d + l + 1)) :
    (oneStarModel d l).Adj v k ↔ k.1 = 2 * j + 1 := by
  rw [oneStarModel_def, hv]
  refine ⟨?_, fun hk ↦ .inr (.inr ⟨j, hj, hk, rfl⟩)⟩
  rintro ((⟨_, _⟩ | ⟨_, _, _, _⟩) | (⟨_, ⟨_, _, _⟩ | _⟩ | ⟨_, _, _, _⟩)) <;> omega

/-- Neighbors of an unsubdivided leaf `v` with `2 * l + 1 ≤ v.1` in `oneStarModel d l`: solely
the center `0`. -/
theorem oneStarModel_adj_leaf {d l : ℕ} {v : Fin (d + l + 1)} (hv : 2 * l + 1 ≤ v.1)
    (k : Fin (d + l + 1)) :
    (oneStarModel d l).Adj v k ↔ k.1 = 0 := by
  rw [oneStarModel_def]
  refine ⟨fun h ↦ ?_, fun hk0 ↦ .inr (.inl ⟨hk0, .inr hv⟩)⟩
  rcases h with (⟨_, _⟩ | ⟨_, _, _, _⟩) | (⟨hk0, _⟩ | ⟨_, _, _, _⟩)
  exacts [by omega, by omega, hk0, by omega]

/-- Four-way partition of the vertices of `oneStarModel d l` into the center `0`, subdivision
vertices `2 * j + 1` (`j < l`), subdivided leaves `2 * j + 2` (`j < l`), and unsubdivided leaves
`≥ 2 * l + 1`. -/
theorem oneStarModel_vert_cases {d l : ℕ} (i : Fin (d + l + 1)) :
    i = 0 ∨ (∃ j < l, i.1 = 2 * j + 1) ∨ (∃ j < l, i.1 = 2 * j + 2) ∨ 2 * l + 1 ≤ i.1 := by
  by_cases hi0 : i.1 = 0
  · exact .inl (Fin.ext hi0)
  · by_cases hle : i.1 ≤ 2 * l
    · exact if hodd : (i.1 - 1) % 2 = 0 then .inr (.inl ⟨(i.1 - 1) / 2, by omega, by omega⟩)
      else .inr (.inr (.inl ⟨(i.1 - 1) / 2, by omega, by omega⟩))
    · exact .inr (.inr (.inr (by omega)))

private lemma isAcyclic_oneStarModel (d l : ℕ) : (oneStarModel d l).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun i : Fin (d + l + 1) ↦ i.1)
    fun v u w hvu hvw hfu hfw ↦ ?_
  have hu := (oneStarModel_adj_iff_of_le (Fin.le_def.mpr hfu)).mp hvu.symm
  have hw := (oneStarModel_adj_iff_of_le (Fin.le_def.mpr hfw)).mp hvw.symm
  apply Fin.ext
  rcases hu with ⟨_, ⟨ju, _, _⟩ | _⟩ | ⟨ju, _, _, _⟩ <;>
    rcases hw with ⟨_, _⟩ | ⟨jw, _, _, _⟩ <;> omega

private def standardStarSubdivSet (d l : ℕ) : Set (Sym2 (Fin (d + 1))) :=
  {e | ∃ j : Fin l, ∃ hj : j.1 + 1 < d + 1, e = s(0, ⟨j.1 + 1, hj⟩)}

private lemma standardStarSubdivSet_subset (d l : ℕ) :
    standardStarSubdivSet d l ⊆ (starGraph (0 : Fin (d + 1))).edgeSet := by
  rintro _ ⟨j, hj, rfl⟩
  exact starGraph_center_adj (by simp)

private noncomputable def standardStarSubdivEquiv (d l : ℕ) (hl : l ≤ d) :
    Fin l ≃ standardStarSubdivSet d l :=
  Equiv.ofBijective
    (fun j ↦ ⟨s(0, ⟨j.1 + 1, by omega⟩), ⟨j, by omega, rfl⟩⟩)
    ⟨fun j₁ j₂ h ↦ by
      have heq : (s((0 : Fin (d + 1)), ⟨j₁.1 + 1, by omega⟩) : Sym2 (Fin (d + 1))) =
          s(0, ⟨j₂.1 + 1, by omega⟩) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨h0, _⟩
      · exact Fin.ext (Nat.succ.inj (congrArg Fin.val h12))
      · exact absurd (congrArg Fin.val h0) (by simp),
     fun s ↦ by obtain ⟨j, _, hs⟩ := s.2; exact ⟨j, Subtype.ext hs.symm⟩⟩

private lemma standardStarSubdivEquiv_val {d l : ℕ} (hl : l ≤ d) (j : Fin l) :
    (standardStarSubdivEquiv d l hl j).1 = s(0, ⟨j.1 + 1, by omega⟩) :=
  rfl

private noncomputable def subdivideStandardStarIso (d l : ℕ) (hl : l ≤ d) :
    (starGraph (0 : Fin (d + 1))).subdivideEdges (standardStarSubdivSet d l) ≃g
      oneStarModel d l := by
  let M := standardStarSubdivSet d l
  have hM : M ⊆ (starGraph (0 : Fin (d + 1))).edgeSet := standardStarSubdivSet_subset d l
  let β := standardStarSubdivEquiv d l hl
  let fwd : Fin (d + 1) ⊕ Fin l → Fin (d + l + 1)
    | .inl x =>
      if x = 0 then 0
      else if hxl : x.1 ≤ l then ⟨2 * x.1, by omega⟩
      else ⟨x.1 + l, by omega⟩
    | .inr j => ⟨2 * j.1 + 1, by omega⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro (x | j) (y | k) h
    · by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
      · exact congrArg Sum.inl (hx0.trans hy0.symm)
      · have hy0' : y.1 ≠ 0 := fun hy ↦ hy0 (Fin.ext hy)
        simp only [fwd, hx0, hy0, ↓reduceIte] at h
        split_ifs at h with hyl <;> (have := congrArg Fin.val h; simp at this; omega)
      · have hx0' : x.1 ≠ 0 := fun hx ↦ hx0 (Fin.ext hx)
        simp only [fwd, hx0, hy0, ↓reduceIte] at h
        split_ifs at h with hxl <;> (have := congrArg Fin.val h; simp at this; omega)
      · simp only [fwd, hx0, hy0, ↓reduceIte] at h
        split_ifs at h with hxl hyl <;> (have := congrArg Fin.val h; simp at this)
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg Sum.inl (Fin.ext (by omega))
    · simp only [fwd] at h
      split_ifs at h with hx0 hxl
      · subst hx0; have := congrArg Fin.val h; simp at this
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    · simp only [fwd] at h
      split_ifs at h with hy0 hyl
      · subst hy0; have := congrArg Fin.val h; simp at this
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    · simp only [fwd] at h
      have := congrArg Fin.val h; simp at this
      exact congrArg Sum.inr (Fin.ext (by omega))
  let eqvMid : Fin (d + 1) ⊕ Fin l ≃ Fin (d + l + 1) :=
    Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr
      ⟨hfwd_inj, by simp [Nat.add_right_comm]⟩)
  let eqv : Fin (d + 1) ⊕ M ≃ Fin (d + l + 1) :=
    (Equiv.sumCongr (.refl _) β.symm).trans eqvMid
  refine isoOfEquivOfHom
    (isTree_subdivideEdges_starGraph (0 : Fin (d + 1)) hM).connected.preconnected
    (isAcyclic_oneStarModel d l) eqv fun a b hab ↦ subdivideEdges_adj_rec eqv ?_ ?_ hab
  · intro u v huv
    wlog hu0 : u = 0 generalizing u v
    · obtain ⟨huv_adj, _⟩ := (subdivideEdges_adj_inl_inl (starGraph 0) M u v).mp huv
      exact (this v u huv.symm ((starGraph_adj.mp huv_adj).2.resolve_left hu0)).symm
    subst hu0
    obtain ⟨huv_adj, hnotM⟩ := (subdivideEdges_adj_inl_inl (starGraph 0) M 0 v).mp huv
    have hv0 : v ≠ 0 := (starGraph_adj.mp huv_adj).1.symm
    have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
    have hvl : ¬v.1 ≤ l := fun hvl ↦
      hnotM ⟨⟨v.1 - 1, by omega⟩, by omega,
        congrArg (fun z : Fin (d + 1) ↦ s(0, z)) (Fin.ext (by dsimp; omega))⟩
    have heqv0 : eqv (.inl 0) = 0 := by simp [eqv, eqvMid, fwd]
    have heqvv : (eqv (.inl v)).1 = v.1 + l := by simp [eqv, eqvMid, fwd, hv0, hvl]
    rw [heqv0, oneStarModel_adj_zero]
    exact .inr (by omega)
  · intro u s hus
    rw [subdivideEdges_adj_inl_inr_of_subset hM] at hus
    let j : Fin l := β.symm s
    rw [(β.apply_symm_apply s).symm] at hus ⊢
    change u ∈ (β j).1 at hus
    rw [standardStarSubdivEquiv_val hl j, Sym2.mem_iff] at hus
    have heqvs : (eqv (.inr (β j))).1 = 2 * j.1 + 1 := by simp [eqv, eqvMid, fwd]
    rw [adj_comm, oneStarModel_adj_odd j.2 heqvs]
    rcases hus with rfl | rfl
    · exact .inl (by simp [eqv, eqvMid, fwd])
    · have h1 : (⟨j.1 + 1, by omega⟩ : Fin (d + 1)) ≠ 0 := Fin.succ_ne_zero ⟨j.1, by omega⟩
      have h2 : j.1 + 1 ≤ l := by omega
      have heqvu : (eqv (.inl ⟨j.1 + 1, by omega⟩)).1 = 2 * (j.1 + 1) := by
        simp [eqv, eqvMid, fwd, h1, h2]
      exact .inr (by omega)

/-- For `2 ≤ d` and `l ≤ d`, the canonical model `oneStarModel d l` is a `1`-star. -/
theorem isOneStar_oneStarModel {d l : ℕ} (hd : 2 ≤ d) (hl : l ≤ d) :
    IsOneStar (oneStarModel d l) := by
  refine ⟨Fin (d + 1), 0, standardStarSubdivSet d l, standardStarSubdivSet_subset d l, ?_,
    ⟨(subdivideStandardStarIso d l hl).symm⟩⟩
  rw [ENat.card_eq_coe_natCard, Nat.card_fin]
  exact show ((3 : ℕ) : ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) from Nat.cast_le.mpr (by omega)

/-- Every finite `1`-star `G` is isomorphic to `oneStarModel d l` for some `2 ≤ d` and `l ≤ d`
with `d + l + 1 = Nat.card V`. -/
theorem IsOneStar.exists_iso_oneStarModel {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsOneStar G) :
    ∃ d l : ℕ, 2 ≤ d ∧ l ≤ d ∧ d + l + 1 = Nat.card V ∧ Nonempty (G ≃g oneStarModel d l) := by
  classical
  obtain ⟨W, r, M, hM, hW, ⟨e⟩⟩ := hG
  have : Finite (W ⊕ M) := Finite.of_equiv V e.toEquiv
  have : Finite W := Finite.of_injective (Sum.inl : W → W ⊕ M) Sum.inl_injective
  have : Fintype W := Fintype.ofFinite W
  have hWnat : 3 ≤ Fintype.card W := by
    rw [ENat.card_eq_coe_fintype_card] at hW; exact Nat.cast_le.mp hW
  let N := {w : W // w ≠ r}
  have hcardN : Fintype.card N = Fintype.card W - 1 := Fintype.card_subtype_compl (· = r)
  let d : ℕ := Fintype.card N
  have hd : 2 ≤ d := by omega
  let edgeOf : N → Sym2 W := fun u ↦ s(r, u.1)
  let Tset : Set N := {u | edgeOf u ∈ M}
  let l : ℕ := Fintype.card ↥Tset
  have hcard_sum : l + Fintype.card ↥Tsetᶜ = d := by
    simpa [l, d, Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl Tset)
  have hl : l ≤ d := by omega
  let σ : N ≃ Fin d := (Equiv.Set.sumCompl Tset).symm.trans
    ((Equiv.sumCongr (Fintype.equivFin ↥Tset) (Fintype.equivFin ↥Tsetᶜ)).trans
      (finSumFinEquiv.trans (finCongr hcard_sum)))
  have hσ_lt (u : N) : (σ u).1 < l ↔ edgeOf u ∈ M := by
    by_cases hu : u ∈ Tset
    · have heq : (σ u).1 = (Fintype.equivFin ↥Tset ⟨u, hu⟩).1 := by
        simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem hu]
      rw [heq]; exact iff_of_true (Fintype.equivFin ↥Tset ⟨u, hu⟩).2 hu
    · have heq : (σ u).1 = l + (Fintype.equivFin ↥Tsetᶜ ⟨u, hu⟩).1 := by
        simp [σ, Equiv.Set.sumCompl_symm_apply_of_notMem hu, l]
      rw [heq]; exact iff_of_false (by omega) hu
  let α : W ≃ Fin (d + 1) :=
    { toFun w := if hw : w = r then 0 else (σ ⟨w, hw⟩).succ
      invFun := Fin.cases r (fun i ↦ (σ.symm i).1)
      left_inv w := by by_cases hw : w = r <;> simp [hw]
      right_inv := Fin.cases (by simp) (fun i ↦ by simp [(σ.symm i).2]) }
  have hα0 : ∀ w : W, α w = 0 ↔ w = r := fun w ↦ by by_cases hw : w = r <;> simp [α, hw]
  let starIso : starGraph r ≃g starGraph (0 : Fin (d + 1)) :=
    { toEquiv := α, map_rel_iff' := by simp [starGraph_adj, α.injective.eq_iff, hα0] }
  have hM_eq : Sym2.map starIso '' M = standardStarSubdivSet d l := by
    ext e'; constructor
    · rintro ⟨s, hsM, rfl⟩
      have hsAdj : s ∈ (starGraph r).edgeSet := hM hsM
      induction s using Sym2.ind with | _ a b =>
      rcases (starGraph_adj.mp hsAdj).2 with rfl | rfl
      · have hba : b ≠ a := (starGraph_adj.mp hsAdj).1.symm
        let u : N := ⟨b, hba⟩
        exact ⟨⟨(σ u).1, (hσ_lt u).mpr hsM⟩, (σ u).succ.2,
          by simp [starIso, α, hba, u, Fin.succ]⟩
      · have hab' : a ≠ b := (starGraph_adj.mp hsAdj).1
        let u : N := ⟨a, hab'⟩
        have huM : edgeOf u ∈ M := by simpa [edgeOf, u, Sym2.eq_swap] using hsM
        refine ⟨⟨(σ u).1, (hσ_lt u).mpr huM⟩, (σ u).succ.2, ?_⟩
        rw [Sym2.eq_swap]
        simp [starIso, α, hab', u, Fin.succ]
    · rintro ⟨j, hj, rfl⟩
      let u : N := σ.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 hl⟩
      refine ⟨edgeOf u, (hσ_lt u).mp (by simp [u, j.2]), ?_⟩
      simp [edgeOf, starIso, α, u.2, u, Fin.succ]
  let eqvM : ↥(Sym2.map starIso '' M) ≃ ↥(standardStarSubdivSet d l) :=
    ⟨fun s ↦ ⟨s.1, hM_eq ▸ s.2⟩, fun s ↦ ⟨s.1, hM_eq.symm ▸ s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let isoCast : (starGraph (0 : Fin (d + 1))).subdivideEdges (Sym2.map starIso '' M) ≃g
      (starGraph (0 : Fin (d + 1))).subdivideEdges (standardStarSubdivSet d l) :=
    ⟨Equiv.sumCongr (.refl _) eqvM, by
      rintro (u | s) (v | s') <;>
        simp [eqvM, hM_eq, subdivideEdges_adj_inl_inl, subdivideEdges_adj_inl_inr,
          subdivideEdges_adj_inr_inl, not_subdivideEdges_adj_inr_inr]⟩
  let totalIso : G ≃g oneStarModel d l :=
    e.trans ((starIso.subdivideEdges M).trans (isoCast.trans (subdivideStandardStarIso d l hl)))
  exact ⟨d, l, hd, hl, (Nat.card_fin (d + l + 1)).symm.trans
    (Nat.card_congr totalIso.toEquiv).symm, ⟨totalIso⟩⟩

/-- The path graph `P_3` on `3` vertices is a `1`-star. -/
theorem isOneStar_pathGraph_three : IsOneStar (pathGraph 3) :=
  (iso_isOneStar_iff (isoOfEquivOfHom (preconnected_pathGraph 3) (isAcyclic_oneStarModel 2 0)
    (Equiv.swap 0 1) fun x y h ↦ by
      rw [pathGraph_adj] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide)
  ).mpr (isOneStar_oneStarModel le_rfl (Nat.zero_le 2))

/-- The path graph `P_4` on `4` vertices is a `1`-star. -/
theorem isOneStar_pathGraph_four : IsOneStar (pathGraph 4) :=
  (iso_isOneStar_iff (isoOfEquivOfHom (preconnected_pathGraph 4) (isAcyclic_oneStarModel 2 1)
    (Equiv.swap 0 2) fun x y h ↦ by
      rw [pathGraph_adj] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide)
  ).mpr (isOneStar_oneStarModel le_rfl (by omega))

/-- The path graph `P_5` on `5` vertices is a `1`-star. -/
theorem isOneStar_pathGraph_five : IsOneStar (pathGraph 5) :=
  (iso_isOneStar_iff (isoOfEquivOfHom (preconnected_pathGraph 5) (isAcyclic_oneStarModel 2 2)
    (Equiv.swap 0 2) fun x y h ↦ by
      rw [pathGraph_adj] at h; fin_cases x <;> fin_cases y <;> revert h <;> decide)
  ).mpr (isOneStar_oneStarModel le_rfl le_rfl)

end Papers.arxiv_2303_02757

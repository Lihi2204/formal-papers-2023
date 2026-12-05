module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar and Eva Zmazek,
   "Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for the
   Problem", arXiv:2312.11199 (v1), https://arxiv.org/abs/2312.11199v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodeticCover
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Complete Bipartite Geodesics and Strong Edge Geodetic Lower Bounds

Geodesic structure and lower bounds for the strong edge geodetic number of complete bipartite graphs
from Section 2 (`\label{sec:multipartite}`, lines 188–243) of Sandi Klavžar and Eva Zmazek,
*Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for the
Problem* (`arXiv:2312.11199v1`), formalized under standard Lean axioms on Mathlib's canonical
`completeBipartiteGraph (Fin n) (Fin m)`.

## Main declarations (all in `namespace Papers.arxiv_2312_11199`)

* **Geodesic structure of `completeBipartiteGraph`**:
  `edist_completeBipartiteGraph_inl_inr`, `edist_completeBipartiteGraph_inr_inl`,
  `edist_completeBipartiteGraph_inl_inl`, `edist_completeBipartiteGraph_inr_inr`,
  `edist_completeBipartiteGraph_le_two_of_reachable`, `dist_completeBipartiteGraph_inl_inr`,
  `dist_completeBipartiteGraph_inr_inl`, `dist_completeBipartiteGraph_inl_inl`,
  `dist_completeBipartiteGraph_inr_inr`, `diam_completeBipartiteGraph`, `bipartiteLeftTwoWalk`,
  `bipartiteRightTwoWalk`, `length_le_two_of_isGeodesic_completeBipartiteGraph`,
  `eq_cons_nil_of_isGeodesic_of_adj_completeBipartiteGraph`,
  `exists_eq_bipartiteLeftTwoWalk_of_isGeodesic`, `exists_eq_bipartiteRightTwoWalk_of_isGeodesic`,
  `completeBipartiteSwapIso`.
* **Part containment and lower bounds**:
  `range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet`,
  `inl_subset_or_inr_subset_of_isStrongEdgeGeodeticSet`,
  `add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet`,
  `le_strongEdgeGeodeticNum_completeBipartiteGraph`,
  `add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_self`,
  `card_compl_inr_mul_le_choose_two_of_odd_of_isStrongEdgeGeodeticSet`,
  `two_mul_div_add_le_card_of_odd_of_inl_subset_isStrongEdgeGeodeticSet`,
  `add_two_le_strongEdgeGeodeticNum_completeBipartiteGraph_self_of_odd`,
  `add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_sub_one_of_odd`.

## Source correspondence

`main.tex` (Section 2, lines 188–243):
* `\label{lemma: atleastonepartofKnm}` (lines 190–197):
  `range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet`,
  `inl_subset_or_inr_subset_of_isStrongEdgeGeodeticSet`.
* `\label{lem: atleastn+1}` (lines 199–206):
  `add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet`.
* `\label{cor:lower-even}` (lines 208–215):
  `le_strongEdgeGeodeticNum_completeBipartiteGraph`,
  `add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_self`.
* `\label{lem:odd}` (lines 219–228):
  `card_compl_inr_mul_le_choose_two_of_odd_of_isStrongEdgeGeodeticSet`,
  `two_mul_div_add_le_card_of_odd_of_inl_subset_isStrongEdgeGeodeticSet`.
* Unlabelled odd lower-bound corollary (lines 230–242):
  `add_two_le_strongEdgeGeodeticNum_completeBipartiteGraph_self_of_odd`,
  `add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_sub_one_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_11199

open SimpleGraph

/-! ### 1. Geodesic Structure of `completeBipartiteGraph` -/

section Geodesics

variable {α β : Type*}

/-- Extended distance between a left vertex and a right vertex in `completeBipartiteGraph α β` is
`1`. -/
@[local simp]
theorem edist_completeBipartiteGraph_inl_inr (x : α) (y : β) :
    (completeBipartiteGraph α β).edist (Sum.inl x) (Sum.inr y) = 1 :=
  edist_eq_one_iff_adj.mpr (by simp)

/-- Extended distance between a right vertex and a left vertex in `completeBipartiteGraph α β` is
`1`. -/
@[local simp]
theorem edist_completeBipartiteGraph_inr_inl (y : β) (x : α) :
    (completeBipartiteGraph α β).edist (Sum.inr y) (Sum.inl x) = 1 :=
  edist_eq_one_iff_adj.mpr (by simp)

/-- When `β` is nonempty, any two distinct left vertices in `completeBipartiteGraph α β` have
extended distance `2`. -/
theorem edist_completeBipartiteGraph_inl_inl [Nonempty β] {x₁ x₂ : α} (h : x₁ ≠ x₂) :
    (completeBipartiteGraph α β).edist (Sum.inl x₁) (Sum.inl x₂) = 2 := by
  obtain ⟨y⟩ := ‹Nonempty β›
  let p : (completeBipartiteGraph α β).Walk (Sum.inl x₁) (Sum.inl x₂) :=
    Walk.cons (by simp : (completeBipartiteGraph α β).Adj (Sum.inl x₁) (Sum.inr y))
      (Walk.cons (by simp) Walk.nil)
  have hle : (completeBipartiteGraph α β).edist (Sum.inl x₁) (Sum.inl x₂) ≤ 2 := edist_le p
  have hne0 : (completeBipartiteGraph α β).edist (Sum.inl x₁) (Sum.inl x₂) ≠ 0 := by
    simp [edist_eq_zero_iff, h]
  have hne1 : (completeBipartiteGraph α β).edist (Sum.inl x₁) (Sum.inl x₂) ≠ 1 := by
    simp [edist_eq_one_iff_adj]
  rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hle) with ⟨k, hk⟩
  rw [← hk] at hle hne0 hne1 ⊢
  norm_cast at hle hne0 hne1 ⊢
  omega

/-- When `α` is nonempty, any two distinct right vertices in `completeBipartiteGraph α β` have
extended distance `2`. -/
theorem edist_completeBipartiteGraph_inr_inr [Nonempty α] {y₁ y₂ : β} (h : y₁ ≠ y₂) :
    (completeBipartiteGraph α β).edist (Sum.inr y₁) (Sum.inr y₂) = 2 := by
  obtain ⟨x⟩ := ‹Nonempty α›
  let p : (completeBipartiteGraph α β).Walk (Sum.inr y₁) (Sum.inr y₂) :=
    Walk.cons (by simp : (completeBipartiteGraph α β).Adj (Sum.inr y₁) (Sum.inl x))
      (Walk.cons (by simp) Walk.nil)
  have hle : (completeBipartiteGraph α β).edist (Sum.inr y₁) (Sum.inr y₂) ≤ 2 := edist_le p
  have hne0 : (completeBipartiteGraph α β).edist (Sum.inr y₁) (Sum.inr y₂) ≠ 0 := by
    simp [edist_eq_zero_iff, h]
  have hne1 : (completeBipartiteGraph α β).edist (Sum.inr y₁) (Sum.inr y₂) ≠ 1 := by
    simp [edist_eq_one_iff_adj]
  rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hle) with ⟨k, hk⟩
  rw [← hk] at hle hne0 hne1 ⊢
  norm_cast at hle hne0 hne1 ⊢
  omega

/-- Shortest-walk distance between a left vertex and a right vertex in `completeBipartiteGraph α β`
is `1`. -/
@[local simp]
theorem dist_completeBipartiteGraph_inl_inr (x : α) (y : β) :
    (completeBipartiteGraph α β).dist (Sum.inl x) (Sum.inr y) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

/-- Shortest-walk distance between a right vertex and a left vertex in `completeBipartiteGraph α β`
is `1`. -/
@[local simp]
theorem dist_completeBipartiteGraph_inr_inl (y : β) (x : α) :
    (completeBipartiteGraph α β).dist (Sum.inr y) (Sum.inl x) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

/-- When `β` is nonempty, any two distinct left vertices in `completeBipartiteGraph α β` have
shortest-walk distance `2`. -/
theorem dist_completeBipartiteGraph_inl_inl [Nonempty β] {x₁ x₂ : α} (h : x₁ ≠ x₂) :
    (completeBipartiteGraph α β).dist (Sum.inl x₁) (Sum.inl x₂) = 2 := by
  rw [SimpleGraph.dist, edist_completeBipartiteGraph_inl_inl h]; rfl

/-- When `α` is nonempty, any two distinct right vertices in `completeBipartiteGraph α β` have
shortest-walk distance `2`. -/
theorem dist_completeBipartiteGraph_inr_inr [Nonempty α] {y₁ y₂ : β} (h : y₁ ≠ y₂) :
    (completeBipartiteGraph α β).dist (Sum.inr y₁) (Sum.inr y₂) = 2 := by
  rw [SimpleGraph.dist, edist_completeBipartiteGraph_inr_inr h]; rfl

/-- Every reachable pair of vertices in `completeBipartiteGraph α β` has extended distance at most
`2`. -/
theorem edist_completeBipartiteGraph_le_two_of_reachable {u v : α ⊕ β}
    (h : (completeBipartiteGraph α β).Reachable u v) :
    (completeBipartiteGraph α β).edist u v ≤ 2 := by
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
  · by_cases hxx : x₁ = x₂
    · subst hxx; simp
    · obtain ⟨p⟩ := h
      cases p with
      | nil => exact (hxx rfl).elim
      | @cons _ w _ hadj _ =>
        rcases w with x' | y
        · simp at hadj
        · have : Nonempty β := ⟨y⟩
          rw [edist_completeBipartiteGraph_inl_inl hxx]
  · simp
  · simp
  · by_cases hyy : y₁ = y₂
    · subst hyy; simp
    · obtain ⟨p⟩ := h
      cases p with
      | nil => exact (hyy rfl).elim
      | @cons _ w _ hadj _ =>
        rcases w with x | y'
        · have : Nonempty α := ⟨x⟩
          rw [edist_completeBipartiteGraph_inr_inr hyy]
        · simp at hadj

/-- For `2 ≤ n` and `2 ≤ m`, `completeBipartiteGraph (Fin n) (Fin m)` has diameter `2`. -/
theorem diam_completeBipartiteGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).diam = 2 := by
  let x₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let x₁ : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  let y₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
  let y₁ : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hm⟩
  have hpre : (completeBipartiteGraph (Fin n) (Fin m)).Preconnected := fun u v ↦ by
    rcases u with a | b <;> rcases v with c | d
    · exact ⟨Walk.cons (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj
        (Sum.inl a) (Sum.inr y₀)) (Walk.cons (by simp) Walk.nil)⟩
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact ⟨Walk.cons (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj
        (Sum.inr b) (Sum.inl x₀)) (Walk.cons (by simp) Walk.nil)⟩
  have hediam_le : (completeBipartiteGraph (Fin n) (Fin m)).ediam ≤ 2 :=
    ediam_le_of_edist_le fun u v ↦ edist_completeBipartiteGraph_le_two_of_reachable (hpre u v)
  have hediam_ne_top : (completeBipartiteGraph (Fin n) (Fin m)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hediam_le
  have hle : (completeBipartiteGraph (Fin n) (Fin m)).diam ≤ 2 := by
    rw [SimpleGraph.diam]; exact (ENat.toNat_le_toNat hediam_le (by simp)).trans_eq rfl
  have hxne : x₀ ≠ x₁ := fun h ↦ by cases Fin.ext_iff.mp h
  have hyne : y₀ ≠ y₁ := fun h ↦ by cases Fin.ext_iff.mp h
  have : Nonempty (Fin m) := ⟨y₁⟩
  have : Nonempty (Fin n) := ⟨x₁⟩
  have h1 := dist_le_diam hediam_ne_top (u := Sum.inl x₀) (v := Sum.inl x₁)
  have h2 := dist_le_diam hediam_ne_top (u := Sum.inr y₀) (v := Sum.inr y₁)
  rw [dist_completeBipartiteGraph_inl_inl hxne] at h1
  rw [dist_completeBipartiteGraph_inr_inr hyne] at h2
  omega

/-- Canonical two-step walk `Sum.inl x₁ → Sum.inr y → Sum.inl x₂` in
`completeBipartiteGraph α β`. -/
def bipartiteLeftTwoWalk (x₁ : α) (y : β) (x₂ : α) :
    (completeBipartiteGraph α β).Walk (Sum.inl x₁) (Sum.inl x₂) :=
  Walk.cons (by simp : (completeBipartiteGraph α β).Adj (Sum.inl x₁) (Sum.inr y))
    (Walk.cons (by simp) Walk.nil)

/-- Definitional expansion of `Papers.arxiv_2312_11199.bipartiteLeftTwoWalk`. -/
theorem bipartiteLeftTwoWalk_def (x₁ : α) (y : β) (x₂ : α) :
    bipartiteLeftTwoWalk x₁ y x₂ =
      Walk.cons (by simp : (completeBipartiteGraph α β).Adj (Sum.inl x₁) (Sum.inr y))
        (Walk.cons (by simp) Walk.nil) := by rfl
@[simp] theorem length_bipartiteLeftTwoWalk (x₁ : α) (y : β) (x₂ : α) :
    (bipartiteLeftTwoWalk x₁ y x₂).length = 2 := by rfl
@[simp] theorem edges_bipartiteLeftTwoWalk (x₁ : α) (y : β) (x₂ : α) :
    (bipartiteLeftTwoWalk x₁ y x₂).edges = [s(Sum.inl x₁, Sum.inr y), s(Sum.inr y, Sum.inl x₂)] :=
  by rfl
@[simp] theorem reverse_bipartiteLeftTwoWalk (x₁ : α) (y : β) (x₂ : α) :
    (bipartiteLeftTwoWalk x₁ y x₂).reverse = bipartiteLeftTwoWalk x₂ y x₁ := by rfl
@[simp] theorem getVert_one_bipartiteLeftTwoWalk (x₁ : α) (y : β) (x₂ : α) :
    (bipartiteLeftTwoWalk x₁ y x₂).getVert 1 = Sum.inr y := by rfl

/-- `bipartiteLeftTwoWalk x₁ y x₂` is a geodesic in `completeBipartiteGraph α β` if and only if
`x₁ ≠ x₂`. -/
@[grind =]
theorem isGeodesic_bipartiteLeftTwoWalk_iff {x₁ x₂ : α} {y : β} :
    (bipartiteLeftTwoWalk x₁ y x₂).IsGeodesic ↔ x₁ ≠ x₂ := by
  have : Nonempty β := ⟨y⟩
  rw [Walk.isGeodesic_iff, length_bipartiteLeftTwoWalk]
  by_cases h : x₁ = x₂ <;> [subst h; skip] <;> simp [*, dist_completeBipartiteGraph_inl_inl]

/-- Canonical two-step walk `Sum.inr y₁ → Sum.inl x → Sum.inr y₂` in
`completeBipartiteGraph α β`. -/
def bipartiteRightTwoWalk (y₁ : β) (x : α) (y₂ : β) :
    (completeBipartiteGraph α β).Walk (Sum.inr y₁) (Sum.inr y₂) :=
  Walk.cons (by simp : (completeBipartiteGraph α β).Adj (Sum.inr y₁) (Sum.inl x))
    (Walk.cons (by simp) Walk.nil)

/-- Definitional expansion of `Papers.arxiv_2312_11199.bipartiteRightTwoWalk`. -/
theorem bipartiteRightTwoWalk_def (y₁ : β) (x : α) (y₂ : β) :
    bipartiteRightTwoWalk y₁ x y₂ =
      Walk.cons (by simp : (completeBipartiteGraph α β).Adj (Sum.inr y₁) (Sum.inl x))
        (Walk.cons (by simp) Walk.nil) := by rfl
@[simp] theorem length_bipartiteRightTwoWalk (y₁ : β) (x : α) (y₂ : β) :
    (bipartiteRightTwoWalk y₁ x y₂).length = 2 := by rfl
@[simp] theorem edges_bipartiteRightTwoWalk (y₁ : β) (x : α) (y₂ : β) :
    (bipartiteRightTwoWalk y₁ x y₂).edges = [s(Sum.inr y₁, Sum.inl x), s(Sum.inl x, Sum.inr y₂)] :=
  by rfl
@[simp] theorem reverse_bipartiteRightTwoWalk (y₁ : β) (x : α) (y₂ : β) :
    (bipartiteRightTwoWalk y₁ x y₂).reverse = bipartiteRightTwoWalk y₂ x y₁ := by rfl
@[simp] theorem getVert_one_bipartiteRightTwoWalk (y₁ : β) (x : α) (y₂ : β) :
    (bipartiteRightTwoWalk y₁ x y₂).getVert 1 = Sum.inl x := by rfl

/-- `bipartiteRightTwoWalk y₁ x y₂` is a geodesic in `completeBipartiteGraph α β` if and only if
`y₁ ≠ y₂`. -/
@[grind =]
theorem isGeodesic_bipartiteRightTwoWalk_iff {y₁ y₂ : β} {x : α} :
    (bipartiteRightTwoWalk y₁ x y₂).IsGeodesic ↔ y₁ ≠ y₂ := by
  have : Nonempty α := ⟨x⟩
  rw [Walk.isGeodesic_iff, length_bipartiteRightTwoWalk]
  by_cases h : y₁ = y₂ <;> [subst h; skip] <;> simp [*, dist_completeBipartiteGraph_inr_inr]

/-- Every geodesic walk in `completeBipartiteGraph α β` has length at most `2`. -/
theorem length_le_two_of_isGeodesic_completeBipartiteGraph {u v : α ⊕ β}
    {p : (completeBipartiteGraph α β).Walk u v} (hp : p.IsGeodesic) : p.length ≤ 2 :=
  Nat.cast_le.mp <| by
    rw [(Walk.isGeodesic_iff_edist p).mp hp]
    exact edist_completeBipartiteGraph_le_two_of_reachable ⟨p⟩

/-- Every geodesic between adjacent vertices in `completeBipartiteGraph α β` is the single-edge
walk `Walk.cons hadj Walk.nil`. -/
theorem eq_cons_nil_of_isGeodesic_of_adj_completeBipartiteGraph {u v : α ⊕ β}
    (hadj : (completeBipartiteGraph α β).Adj u v)
    {p : (completeBipartiteGraph α β).Walk u v} (hp : p.IsGeodesic) :
    p = Walk.cons hadj Walk.nil := by
  have hlen : p.length = 1 := hp.trans (dist_eq_one_iff_adj.mpr hadj)
  cases p with
  | nil => simp at hlen
  | cons _ q =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hlen

/-- Every geodesic between two distinct left vertices in `completeBipartiteGraph α β` has the form
`bipartiteLeftTwoWalk x₁ y x₂` for some `y : β`. -/
theorem exists_eq_bipartiteLeftTwoWalk_of_isGeodesic {x₁ x₂ : α} (hne : x₁ ≠ x₂)
    {p : (completeBipartiteGraph α β).Walk (Sum.inl x₁) (Sum.inl x₂)} (hp : p.IsGeodesic) :
    ∃ y : β, p = bipartiteLeftTwoWalk x₁ y x₂ := by
  have hle := length_le_two_of_isGeodesic_completeBipartiteGraph hp
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h₁ q =>
    rcases w with x' | y
    · simp at h₁
    · cases q with
      | @cons _ w' _ _ r =>
        cases r with
        | nil => exact ⟨y, rfl⟩
        | cons _ _ => simp at hle

/-- Every geodesic between two distinct right vertices in `completeBipartiteGraph α β` has the form
`bipartiteRightTwoWalk y₁ x y₂` for some `x : α`. -/
theorem exists_eq_bipartiteRightTwoWalk_of_isGeodesic {y₁ y₂ : β} (hne : y₁ ≠ y₂)
    {p : (completeBipartiteGraph α β).Walk (Sum.inr y₁) (Sum.inr y₂)} (hp : p.IsGeodesic) :
    ∃ x : α, p = bipartiteRightTwoWalk y₁ x y₂ := by
  have hle := length_le_two_of_isGeodesic_completeBipartiteGraph hp
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h₁ q =>
    rcases w with x | y'
    · cases q with
      | @cons _ w' _ _ r =>
        cases r with
        | nil => exact ⟨x, rfl⟩
        | cons _ _ => simp at hle
    · simp at h₁

/-- Canonical graph isomorphism swapping the two parts of `completeBipartiteGraph α β`. -/
def completeBipartiteSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {u v} := by rcases u with a | b <;> rcases v with c | d <;> simp

@[simp]
theorem completeBipartiteSwapIso_apply_inl (x : α) :
    completeBipartiteSwapIso α β (Sum.inl x) = Sum.inr x := by rfl

@[simp]
theorem completeBipartiteSwapIso_apply_inr (y : β) :
    completeBipartiteSwapIso α β (Sum.inr y) = Sum.inl y := by rfl

private lemma mem_edges_isGeodesic_completeBipartiteGraph {u v : α ⊕ β}
    {p : (completeBipartiteGraph α β).Walk u v} (hp : p.IsGeodesic) {x : α} {y : β}
    (he : s(Sum.inl x, Sum.inr y) ∈ p.edges) :
    (u = Sum.inl x ∧ v = Sum.inr y ∨ u = Sum.inr y ∧ v = Sum.inl x) ∨
      (∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ (x = x₁ ∨ x = x₂) ∧ u = Sum.inl x₁ ∧ v = Sum.inl x₂ ∧
        HEq p (bipartiteLeftTwoWalk x₁ y x₂)) ∨
      (∃ y₁ y₂ : β, y₁ ≠ y₂ ∧ (y = y₁ ∨ y = y₂) ∧ u = Sum.inr y₁ ∧ v = Sum.inr y₂ ∧
        HEq p (bipartiteRightTwoWalk y₁ x y₂)) := by
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
  · by_cases hxx : x₁ = x₂
    · subst hxx
      have h0 : p.length = 0 := hp.trans SimpleGraph.dist_self
      rw [List.eq_nil_of_length_eq_zero (p.length_edges.trans h0)] at he
      cases he
    · obtain ⟨y', rfl⟩ := exists_eq_bipartiteLeftTwoWalk_of_isGeodesic hxx hp
      simp only [edges_bipartiteLeftTwoWalk, List.mem_cons, List.not_mem_nil, Sym2.eq_iff,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or] at he
      rcases he with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
      · exact Or.inr (Or.inl ⟨x₁, x₂, hxx, Or.inl hx, rfl, rfl, HEq.rfl⟩)
      · exact Or.inr (Or.inl ⟨x₁, x₂, hxx, Or.inr hx, rfl, rfl, HEq.rfl⟩)
  · rw [eq_cons_nil_of_isGeodesic_of_adj_completeBipartiteGraph (by simp) hp] at he
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at he
    rcases he with ⟨rfl, rfl⟩
    exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · rw [eq_cons_nil_of_isGeodesic_of_adj_completeBipartiteGraph (by simp) hp] at he
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or] at he
    rcases he with ⟨rfl, rfl⟩
    exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  · by_cases hyy : y₁ = y₂
    · subst hyy
      have h0 : p.length = 0 := hp.trans SimpleGraph.dist_self
      rw [List.eq_nil_of_length_eq_zero (p.length_edges.trans h0)] at he
      cases he
    · obtain ⟨x', rfl⟩ := exists_eq_bipartiteRightTwoWalk_of_isGeodesic hyy hp
      simp only [edges_bipartiteRightTwoWalk, List.mem_cons, List.not_mem_nil, Sym2.eq_iff,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or] at he
      rcases he with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · exact Or.inr (Or.inr ⟨y₁, y₂, hyy, Or.inl hy, rfl, rfl, HEq.rfl⟩)
      · exact Or.inr (Or.inr ⟨y₁, y₂, hyy, Or.inr hy, rfl, rfl, HEq.rfl⟩)

end Geodesics

/-! ### 2. Part Containment and Even-Case Lower Bounds -/

section LowerBounds

/-- Every strong edge geodetic set of `completeBipartiteGraph (Fin n) (Fin m)` contains either the
entire left part `Set.range Sum.inl` or the entire right part `Set.range Sum.inr`. -/
theorem range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet {n m : ℕ}
    {U : Set (Fin n ⊕ Fin m)}
    (hU : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet U) :
    Set.range Sum.inl ⊆ U ∨ Set.range Sum.inr ⊆ U := by
  by_cases hX : Set.range Sum.inl ⊆ U
  · exact Or.inl hX
  · refine Or.inr ?_
    obtain ⟨_, ⟨x, rfl⟩, hxU⟩ := Set.not_subset.mp hX
    rintro _ ⟨y, rfl⟩
    exact (hU.mem_or_mem_of_adj_of_edist_le_two
      (fun _ _ _ _ hreach ↦ edist_completeBipartiteGraph_le_two_of_reachable hreach)
      (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inl x) (Sum.inr y))).resolve_left
      hxU

/-- Finset form of part containment: every strong edge geodetic finset `U` of
`completeBipartiteGraph (Fin n) (Fin m)` contains all left vertices or all right vertices. -/
theorem inl_subset_or_inr_subset_of_isStrongEdgeGeodeticSet {n m : ℕ}
    {U : Finset (Fin n ⊕ Fin m)}
    (hU : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (U : Set (Fin n ⊕ Fin m))) :
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ U ∨
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ U := by
  rcases range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet hU with hX | hY
  · exact Or.inl fun _ hz ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp hz; hx ▸ hX ⟨x, rfl⟩
  · exact Or.inr fun _ hz ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hz; hy ▸ hY ⟨y, rfl⟩

private lemma card_finset_sum_eq_add {n m : ℕ} (U : Finset (Fin n ⊕ Fin m)) :
    U.card =
      (Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ U)).card +
        (Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∈ U)).card := by
  classical
  have hdisj :
      U = (Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ U)).disjSum
        (Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∈ U)) := by
    ext z; rcases z with x | y <;> simp
  conv_lhs => rw [hdisj]
  exact Finset.card_disjSum _ _

/-- If `1 ≤ m` and `U` is a strong edge geodetic finset of `completeBipartiteGraph (Fin n) (Fin m)`
containing the right part `Set.range Sum.inr`, then `n + 1 ≤ U.card`. -/
theorem add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet {n m : ℕ} (hm : 1 ≤ m)
    {U : Finset (Fin n ⊕ Fin m)}
    (hU : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (U : Set (Fin n ⊕ Fin m)))
    (hY : Set.range Sum.inr ⊆ (U : Set (Fin n ⊕ Fin m))) :
    n + 1 ≤ U.card := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin m)
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hU
  let y₀ : Fin m := ⟨0, hm⟩
  let X_in : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ U)
  let X_out : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∉ U)
  have hX_sum : X_in.card + X_out.card = n := by
    simpa [X_in, X_out] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun x : Fin n ↦ Sum.inl x ∈ U)
  have hY_card : (Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∈ U)).card = m := by
    have hsub : Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∈ U) = Finset.univ := by
      ext y; simp [Finset.mem_coe.mp (hY ⟨y, rfl⟩)]
    simp [hsub]
  have hU_card : U.card = X_in.card + m := by rw [card_finset_sum_eq_add U, hY_card]
  let mid : Fin m → Option (Fin n) := fun y' ↦
    match P (Sum.inr y₀) (Sum.inr y') with
    | none => none
    | some q => (q.getVert 1).getLeft?
  have hsub : X_out.map ⟨Option.some, Option.some_injective _⟩ ⊆
      (Finset.univ.erase y₀).image mid := by
    intro ox hox
    obtain ⟨x, hx_out, rfl⟩ := Finset.mem_map.mp hox
    have hxU : Sum.inl x ∉ (U : Set (Fin n ⊕ Fin m)) := by simpa [X_out] using hx_out
    obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges (G.mem_edgeSet.mpr (by simp [G] :
      G.Adj (Sum.inl x) (Sum.inr y₀)))
    rcases mem_edges_isGeodesic_completeBipartiteGraph (hP.isGeodesic hp) hep with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨x₁, x₂, _, hxx, rfl, rfl, _⟩ | ⟨y₁, y₂, hyy, hy0, rfl, rfl, hq⟩
    · exact (hxU (hP.mem_left hp)).elim
    · exact (hxU (hP.mem_right hp)).elim
    · rcases hxx with rfl | rfl
      · exact (hxU (hP.mem_left hp)).elim
      · exact (hxU (hP.mem_right hp)).elim
    · cases eq_of_heq hq
      rcases hy0 with rfl | rfl
      · refine Finset.mem_image.mpr ⟨y₂, Finset.mem_erase.mpr ⟨hyy.symm, Finset.mem_univ _⟩, ?_⟩
        simp [mid, hp]
      · have hp' : P (Sum.inr y₀) (Sum.inr y₁) = some (bipartiteRightTwoWalk y₀ x y₁) := by
          rw [hP.symm_map (Sum.inr y₁) (Sum.inr y₀), hp]; simp
        refine Finset.mem_image.mpr ⟨y₁, Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩, ?_⟩
        simp [mid, hp']
  have hX_out_le : X_out.card ≤ m - 1 := by
    calc
      X_out.card = (X_out.map ⟨Option.some, Option.some_injective _⟩).card :=
        (Finset.card_map _).symm
      _ ≤ ((Finset.univ.erase y₀).image mid).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase y₀).card := Finset.card_image_le
      _ = m - 1 := by simp [Finset.card_erase_of_mem]
  omega

/-- For `1 ≤ m`, `n ≤ (completeBipartiteGraph (Fin n) (Fin m)).strongEdgeGeodeticNum`. -/
theorem le_strongEdgeGeodeticNum_completeBipartiteGraph {n m : ℕ} (hm : 1 ≤ m) :
    n ≤ (completeBipartiteGraph (Fin n) (Fin m)).strongEdgeGeodeticNum := by
  rw [le_strongEdgeGeodeticNum_iff]
  intro U hU
  rcases inl_subset_or_inr_subset_of_isStrongEdgeGeodeticSet hU with hX | hY
  · calc
      n = (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin n ⊕ Fin m)).card := by simp
      _ ≤ U.card := Finset.card_le_card hX
  · have hY' : Set.range Sum.inr ⊆ (U : Set (Fin n ⊕ Fin m)) := by
      rintro _ ⟨y, rfl⟩; exact Finset.mem_coe.mpr (hY (Finset.mem_map_of_mem _ (Finset.mem_univ y)))
    exact Nat.le_of_succ_le (add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet hm hU hY')

/-- For `1 ≤ n`, `n + 1 ≤ (completeBipartiteGraph (Fin n) (Fin n)).strongEdgeGeodeticNum`. -/
theorem add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_self {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ (completeBipartiteGraph (Fin n) (Fin n)).strongEdgeGeodeticNum := by
  classical
  rw [le_strongEdgeGeodeticNum_iff]
  intro U hU
  rcases range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet hU with hX | hY
  · let e := completeBipartiteSwapIso (Fin n) (Fin n)
    let U' : Finset (Fin n ⊕ Fin n) := U.map e.toEquiv.toEmbedding
    have hU' : (completeBipartiteGraph (Fin n) (Fin n)).IsStrongEdgeGeodeticSet
        (U' : Set (Fin n ⊕ Fin n)) := by
      simpa [U', Finset.coe_map] using
        (e.isStrongEdgeGeodeticSet_image_iff (U : Set (Fin n ⊕ Fin n))).mpr hU
    have hY' : Set.range Sum.inr ⊆ (U' : Set (Fin n ⊕ Fin n)) := by
      rintro _ ⟨y, rfl⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨Sum.inl y, Finset.mem_coe.mp (hX ⟨y, rfl⟩), rfl⟩)
    simpa [U'] using add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet hn hU' hY'
  · exact add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet hn hU hY

end LowerBounds

/-! ### 3. Odd-Part Pair Counting and Lower Bounds -/

section OddLowerBounds

private lemma card_strictLt_pairs (n : ℕ) :
    (Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2)).card = n.choose 2 := by
  have hbij :
      (Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2)).card =
        ((Finset.univ : Finset (Fin n)).sigma Finset.Iio).card := by
    refine Finset.card_bij (fun q _ ↦ ⟨q.2, q.1⟩) (fun q hq ↦ ?_) (fun a _ b _ h ↦ ?_)
      (fun ⟨x₂, x₁⟩ h ↦ ⟨(x₁, x₂), ?_, rfl⟩)
    · simpa using (Finset.mem_filter.mp hq).2
    · cases Sigma.mk.inj_iff.mp h with | intro h2 h1 => exact Prod.ext (eq_of_heq h1) h2
    · simpa using h
  rw [hbij, Finset.card_sigma]
  simp only [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]

private lemma odd_pair_count_core {n m : ℕ} (hn_odd : Odd n) {U : Finset (Fin n ⊕ Fin m)}
    {P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v)}
    (hP : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
      (U : Set (Fin n ⊕ Fin m)) P) :
    (Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∉ U)).card * ((n + 1) / 2) ≤ n.choose 2 := by
  classical
  let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2)
  let Y_out : Finset (Fin m) := Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∉ U)
  let S : Fin m → Finset (Fin n × Fin n) := fun y ↦
    Pairs.filter (fun q ↦ P (Sum.inl q.1) (Sum.inl q.2) = some (bipartiteLeftTwoWalk q.1 y q.2))
  have hdisj : (Y_out : Set (Fin m)).PairwiseDisjoint S := by
    intro y₁ _ y₂ _ hyne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    have hp₁ := (Finset.mem_filter.mp hq₁).2
    have hp₂ := (Finset.mem_filter.mp hq₂).2
    rw [hp₁] at hp₂
    have hv := congrArg (fun w ↦ w.getVert 1) (Option.some.inj hp₂)
    exact hyne (Sum.inr.inj hv)
  have hcov_y : ∀ y ∈ Y_out, (n + 1) / 2 ≤ (S y).card := by
    intro y hy
    have hyU : Sum.inr y ∉ (U : Set (Fin n ⊕ Fin m)) := by simpa [Y_out] using hy
    have huniv_sub : (Finset.univ : Finset (Fin n)) ⊆
        (S y).image Prod.fst ∪ (S y).image Prod.snd := by
      intro x _
      obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges
        ((completeBipartiteGraph (Fin n) (Fin m)).mem_edgeSet.mpr (by simp :
          (completeBipartiteGraph (Fin n) (Fin m)).Adj (Sum.inl x) (Sum.inr y)))
      rcases mem_edges_isGeodesic_completeBipartiteGraph (hP.isGeodesic hp) hep with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨x₁, x₂, hxx, hx_mem, rfl, rfl, hq⟩ |
          ⟨y₁, y₂, _, hy_mem, rfl, rfl, _⟩
      · exact (hyU (hP.mem_right hp)).elim
      · exact (hyU (hP.mem_left hp)).elim
      · cases eq_of_heq hq
        rcases lt_or_gt_of_ne hxx with hlt | hgt
        · have hmemS : (x₁, x₂) ∈ S y :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hp⟩
          rcases hx_mem with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(x, x₂), hmemS, rfl⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(x₁, x), hmemS, rfl⟩))
        · have hp_rev : P (Sum.inl x₂) (Sum.inl x₁) = some (bipartiteLeftTwoWalk x₂ y x₁) := by
            rw [hP.symm_map (Sum.inl x₁) (Sum.inl x₂), hp]; simp
          have hmemS : (x₂, x₁) ∈ S y :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hp_rev⟩
          rcases hx_mem with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(x₂, x), hmemS, rfl⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(x, x₁), hmemS, rfl⟩))
      · rcases hy_mem with rfl | rfl
        · exact (hyU (hP.mem_left hp)).elim
        · exact (hyU (hP.mem_right hp)).elim
    have h2card : n ≤ 2 * (S y).card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ ((S y).image Prod.fst ∪ (S y).image Prod.snd).card := Finset.card_le_card huniv_sub
        _ ≤ ((S y).image Prod.fst).card + ((S y).image Prod.snd).card := Finset.card_union_le _ _
        _ ≤ (S y).card + (S y).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * (S y).card := (two_mul _).symm
    obtain ⟨t, rfl⟩ := hn_odd
    omega
  calc
    Y_out.card * ((n + 1) / 2) = ∑ _ ∈ Y_out, (n + 1) / 2 := by simp
    _ ≤ ∑ y ∈ Y_out, (S y).card := Finset.sum_le_sum hcov_y
    _ = (Y_out.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Pairs.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    _ = n.choose 2 := card_strictLt_pairs n

/-- Exact natural-number pair-counting bound for odd `n`: if `U` is a strong edge geodetic finset of
`completeBipartiteGraph (Fin n) (Fin m)` with `Odd n`, then the number of right vertices outside `U`
multiplied by `(n + 1) / 2` is at most `n.choose 2`. -/
theorem card_compl_inr_mul_le_choose_two_of_odd_of_isStrongEdgeGeodeticSet {n m : ℕ}
    (hn_odd : Odd n) {U : Finset (Fin n ⊕ Fin m)}
    (hU : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (U : Set (Fin n ⊕ Fin m))) :
    (Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∉ U)).card * ((n + 1) / 2) ≤ n.choose 2 := by
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hU
  exact odd_pair_count_core hn_odd hP

/-- If `n` is odd and `U` is a strong edge geodetic finset of
`completeBipartiteGraph (Fin n) (Fin m)` containing the left part `Set.range Sum.inl`, then
`2 * (n : ℝ) / ((n : ℝ) + 1) + (m : ℝ) ≤ (U.card : ℝ)`. -/
theorem two_mul_div_add_le_card_of_odd_of_inl_subset_isStrongEdgeGeodeticSet {n m : ℕ}
    (hn_odd : Odd n) {U : Finset (Fin n ⊕ Fin m)}
    (hU : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (U : Set (Fin n ⊕ Fin m)))
    (hX : Set.range Sum.inl ⊆ (U : Set (Fin n ⊕ Fin m))) :
    2 * (n : ℝ) / ((n : ℝ) + 1) + (m : ℝ) ≤ (U.card : ℝ) := by
  classical
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hU
  have hpair := odd_pair_count_core hn_odd hP
  let Y_in : Finset (Fin m) := Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∈ U)
  let Y_out : Finset (Fin m) := Finset.univ.filter (fun y : Fin m ↦ Sum.inr y ∉ U)
  have hY_sum : Y_in.card + Y_out.card = m := by
    simpa [Y_in, Y_out] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun y : Fin m ↦ Sum.inr y ∈ U)
  have hX_card : (Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ U)).card = n := by
    have hsub : Finset.univ.filter (fun x : Fin n ↦ Sum.inl x ∈ U) = Finset.univ := by
      ext x; simp [Finset.mem_coe.mp (hX ⟨x, rfl⟩)]
    simp [hsub]
  have hU_card : U.card = n + Y_in.card := by rw [card_finset_sum_eq_add U, hX_card]
  obtain ⟨t, ht⟩ := hn_odd
  have hhalf : 2 * ((n + 1) / 2) = n + 1 := by omega
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    obtain ⟨c, hc⟩ := Nat.even_mul_pred_self n
    omega
  have hmul_nat : Y_out.card * (n + 1) ≤ n * (n - 1) := by
    calc
      Y_out.card * (n + 1) = Y_out.card * (2 * ((n + 1) / 2)) := by rw [hhalf]
      _ = 2 * (Y_out.card * ((n + 1) / 2)) := by ring
      _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hpair
      _ = n * (n - 1) := hchoose
  have hmul_real : (Y_out.card : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((Y_out.card * (n + 1) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at hcast
  have hY_real : (Y_in.card : ℝ) + (Y_out.card : ℝ) = (m : ℝ) := by exact_mod_cast hY_sum
  have hU_real : (U.card : ℝ) = (n : ℝ) + (Y_in.card : ℝ) := by exact_mod_cast hU_card
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_add' _ _ _ hpos.ne', div_le_iff₀ hpos, hU_real]
  nlinarith

/-- For odd `n ≥ 3`, `n + 2 ≤ (completeBipartiteGraph (Fin n) (Fin n)).strongEdgeGeodeticNum`. -/
theorem add_two_le_strongEdgeGeodeticNum_completeBipartiteGraph_self_of_odd {n : ℕ} (hn : 3 ≤ n)
    (hn_odd : Odd n) :
    n + 2 ≤ (completeBipartiteGraph (Fin n) (Fin n)).strongEdgeGeodeticNum := by
  classical
  rw [le_strongEdgeGeodeticNum_iff]
  intro U hU
  have hbound : ∀ V : Finset (Fin n ⊕ Fin n),
      (completeBipartiteGraph (Fin n) (Fin n)).IsStrongEdgeGeodeticSet
        (V : Set (Fin n ⊕ Fin n)) →
      Set.range Sum.inl ⊆ (V : Set (Fin n ⊕ Fin n)) → n + 2 ≤ V.card := by
    intro V hV hX
    have hreal := two_mul_div_add_le_card_of_odd_of_inl_subset_isStrongEdgeGeodeticSet
      hn_odd hV hX
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt_real : (n : ℝ) + 1 < (V.card : ℝ) := by
      have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by rw [one_lt_div hpos]; linarith
      linarith
    have hlt_nat : n + 1 < V.card := by exact_mod_cast hlt_real
    omega
  rcases range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet hU with hX | hY
  · exact hbound U hU hX
  · let e := completeBipartiteSwapIso (Fin n) (Fin n)
    let U' : Finset (Fin n ⊕ Fin n) := U.map e.toEquiv.toEmbedding
    have hU' : (completeBipartiteGraph (Fin n) (Fin n)).IsStrongEdgeGeodeticSet
        (U' : Set (Fin n ⊕ Fin n)) := by
      simpa [U', Finset.coe_map] using
        (e.isStrongEdgeGeodeticSet_image_iff (U : Set (Fin n ⊕ Fin n))).mpr hU
    have hX' : Set.range Sum.inl ⊆ (U' : Set (Fin n ⊕ Fin n)) := by
      rintro _ ⟨x, rfl⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨Sum.inr x, Finset.mem_coe.mp (hY ⟨x, rfl⟩), rfl⟩)
    simpa [U'] using hbound U' hU' hX'

/-- For odd `n ≥ 3`,
`n + 1 ≤ (completeBipartiteGraph (Fin n) (Fin (n - 1))).strongEdgeGeodeticNum`. -/
theorem add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_sub_one_of_odd {n : ℕ}
    (hn : 3 ≤ n) (hn_odd : Odd n) :
    n + 1 ≤ (completeBipartiteGraph (Fin n) (Fin (n - 1))).strongEdgeGeodeticNum := by
  rw [le_strongEdgeGeodeticNum_iff]
  intro U hU
  rcases range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet hU with hX | hY
  · have hreal := two_mul_div_add_le_card_of_odd_of_inl_subset_isStrongEdgeGeodeticSet
      hn_odd hU hX
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hreal
    have hlt_real : (n : ℝ) < (U.card : ℝ) := by
      have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by rw [one_lt_div hpos]; linarith
      linarith
    have hlt_nat : n < U.card := by exact_mod_cast hlt_real
    omega
  · exact add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet (by omega) hU hY

end OddLowerBounds

end Papers.arxiv_2312_11199

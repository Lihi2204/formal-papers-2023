module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Hosseini, Mehdi Alaeiyan,
   Zohreh Aliannejadi, "Classification of 3-GNDB Graphs", arXiv:2312.14835,
   https://arxiv.org/abs/2312.14835. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-!
# Definitions for Generalized `k`-Distance-Balanced and `k`-GNDB Graphs

This module formalizes the core graph-theoretic definitions from the Abstract, Section 1
(Introduction), and Section 2 of Hosseini, Alaeiyan, and Aliannejadi (`arXiv:2312.14835`):

* `closerSet G a b` (`W_{ab}`): vertices closer to `a` than to `b` in shortest-path distance.
* `distLayer G i j a b` (`D^i_j(a, b)`, Equation (1)): vertices at distance `i` from `a` and
  distance `j` from `b`.
* `IsDistanceBalanced G` (`DB`), `IsNicelyDistanceBalancedWith G γ` (`NDB`), and
  `IsNicelyDistanceBalanced G`.
* `IsConsistentEdge G k a b` and `IsThreeConsistentEdge G a b`: adjacent vertices `(a, b)`
  oriented so that `|W_{ab}| = k |W_{ba}|` (respectively `3 |W_{ba}|`).
* `IsKGDB G k` / `IsThreeGDB G`: finite connected nonempty generalized `k`-distance-balanced
  (respectively `3`-GDB) graphs.
* `IsKGNDB G k γ` / `IsThreeGNDB G γ`: finite connected nonempty generalized `k`-nicely
  distance-balanced (respectively `3`-GNDB) graphs with parameter `γ_Γ = γ`, together with
  graph-isomorphism invariance (`iso_diam_eq`, `iso_isKGNDB_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2312_14835

open SimpleGraph

section Definitions

variable {V W : Type*}

/-- For vertices `a, b` of a graph `G`, `closerSet G a b` (`W_{ab}` in Section 1) is the set of
vertices strictly closer to `a` than to `b` under the shortest-path metric `G.dist`. -/
def closerSet (G : SimpleGraph V) (a b : V) : Set V :=
  {x : V | G.dist x a < G.dist x b}

@[simp]
theorem mem_closerSet {G : SimpleGraph V} {a b x : V} :
    x ∈ closerSet G a b ↔ G.dist x a < G.dist x b :=
  Iff.rfl

/-- Equation (1) in Section 2: `distLayer G i j a b` (`D^i_j(a, b)`) is the set of vertices at
distance `i` from `a` and distance `j` from `b`. -/
def distLayer (G : SimpleGraph V) (i j : ℕ) (a b : V) : Set V :=
  {x : V | G.dist x a = i ∧ G.dist x b = j}

@[simp]
theorem mem_distLayer {G : SimpleGraph V} {i j : ℕ} {a b x : V} :
    x ∈ distLayer G i j a b ↔ G.dist x a = i ∧ G.dist x b = j :=
  Iff.rfl

/-- An ordered adjacent pair `(a, b)` is `k`-consistent (Section 1 and proof of Theorem 2.5) if
`G.Adj a b` and `|W_{ab}| = k |W_{ba}|`. -/
def IsConsistentEdge (G : SimpleGraph V) (k : ℕ) (a b : V) : Prop :=
  G.Adj a b ∧ (closerSet G a b).ncard = k * (closerSet G b a).ncard

/-- Specialization of `IsConsistentEdge` to `k = 3` (`|W_{ab}| = 3 |W_{ba}|`). -/
abbrev IsThreeConsistentEdge (G : SimpleGraph V) (a b : V) : Prop :=
  IsConsistentEdge G 3 a b

/-- Section 1: A connected nonempty graph `G` is distance-balanced (`DB`) if
`|W_{ab}| = |W_{ba}|` for every edge `ab` of `G`. -/
def IsDistanceBalanced (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G ≠ ⊥ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
    (closerSet G a b).ncard = (closerSet G b a).ncard

/-- Section 1: A connected nonempty graph `G` is nicely distance-balanced (`NDB`) with
positive integer parameter `γ` if `|W_{ab}| = |W_{ba}| = γ` for every edge `ab` of `G`. -/
def IsNicelyDistanceBalancedWith (G : SimpleGraph V) (γ : ℕ) : Prop :=
  G.Connected ∧ G ≠ ⊥ ∧ 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
    (closerSet G a b).ncard = γ ∧ (closerSet G b a).ncard = γ

/-- Section 1: `G` is nicely distance-balanced if it is nicely distance-balanced for some
positive integer `γ`. -/
def IsNicelyDistanceBalanced (G : SimpleGraph V) : Prop :=
  ∃ γ : ℕ, IsNicelyDistanceBalancedWith G γ

/-- Abstract and Section 1: A connected nonempty graph `G` is generalized
`k`-distance-balanced (`k`-GDB) if `k > 0` and for every edge `ab` of `G`, either
`|W_{ab}| = k |W_{ba}|` or `|W_{ba}| = k |W_{ab}|`. -/
def IsKGDB (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Connected ∧ G ≠ ⊥ ∧ 0 < k ∧ ∀ ⦃a b : V⦄, G.Adj a b →
    (closerSet G a b).ncard = k * (closerSet G b a).ncard ∨
      (closerSet G b a).ncard = k * (closerSet G a b).ncard

/-- Abstract and Section 1: Generalized `3`-distance-balanced (`3`-GDB) graph. -/
abbrev IsThreeGDB (G : SimpleGraph V) : Prop :=
  IsKGDB G 3

/-- Abstract, Section 1, and Section 2: A connected nonempty graph `G` is generalized
`k`-nicely distance-balanced (`k`-GNDB) with positive integer parameter `γ` (`γ_Γ`) if `k > 0`,
`γ > 0`, and every edge `ab` of `G` has closer-set cardinalities `{γ, k * γ}` (that is, up to
choosing the consistent orientation of the edge, `|W_{ab}| = k * |W_{ba}|` and `|W_{ba}| = γ`). -/
def IsKGNDB (G : SimpleGraph V) (k γ : ℕ) : Prop :=
  G.Connected ∧ G ≠ ⊥ ∧ 0 < k ∧ 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
    ((closerSet G a b).ncard = k * γ ∧ (closerSet G b a).ncard = γ) ∨
      ((closerSet G b a).ncard = k * γ ∧ (closerSet G a b).ncard = γ)

/-- Abstract, Section 1, and Section 2: Generalized `3`-nicely distance-balanced (`3`-GNDB)
graph with parameter `γ` (`γ_Γ`). -/
abbrev IsThreeGNDB (G : SimpleGraph V) (γ : ℕ) : Prop :=
  IsKGNDB G 3 γ

end Definitions

section BasicLemmas

variable {V W : Type*}

theorem ne_bot_iff_edgeSet_nonempty {G : SimpleGraph V} :
    G ≠ ⊥ ↔ G.edgeSet.Nonempty := by
  constructor
  · intro hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hemp
    exact hne hemp
  · rintro ⟨e, he⟩ rfl
    simp at he

theorem exists_adj_of_ne_bot {G : SimpleGraph V} (hne : G ≠ ⊥) :
    ∃ a b : V, G.Adj a b := by
  by_contra hall
  push Not at hall
  apply hne
  ext u v
  simp [hall u v]

theorem nontrivial_of_ne_bot {G : SimpleGraph V} (hne : G ≠ ⊥) : Nontrivial V := by
  obtain ⟨a, b, hab⟩ := exists_adj_of_ne_bot hne
  exact ⟨⟨a, b, hab.ne⟩⟩

theorem ne_bot_of_connected_nontrivial {G : SimpleGraph V} (hconn : G.Connected)
    [Nontrivial V] : G ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  intro hbot
  subst hbot
  have hnil : p.Nil := by
    cases p with
    | nil => exact Walk.Nil.nil
    | cons hadj _ => exact False.elim hadj
  exact huv (Walk.Nil.eq hnil)

theorem self_mem_closerSet_of_adj {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    a ∈ closerSet G a b := by
  rw [mem_closerSet, dist_self, dist_eq_one_iff_adj.mpr hab]
  exact Nat.zero_lt_one

theorem disjoint_closerSet (G : SimpleGraph V) (a b : V) :
    Disjoint (closerSet G a b) (closerSet G b a) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  simp only [mem_closerSet] at hxa hxb
  exact (lt_asymm hxa hxb).elim

theorem distLayer_eq_empty_of_dist_diff_gt_one {G : SimpleGraph V} (hconn : G.Connected)
    {i j : ℕ} {a b : V} (hab : G.Adj a b) (hij : i + 1 < j ∨ j + 1 < i) :
    distLayer G i j a b = ∅ := by
  ext x
  simp only [mem_distLayer, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxa hxb
  have h1 : G.dist x b ≤ G.dist x a + G.dist a b := hconn.dist_triangle
  have h2 : G.dist x a ≤ G.dist x b + G.dist b a := hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hab] at h1
  rw [dist_eq_one_iff_adj.mpr hab.symm] at h2
  omega

@[simp]
theorem distLayer_zero_one_of_adj {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (hab : G.Adj a b) :
    distLayer G 0 1 a b = {a} := by
  ext x
  simp only [mem_distLayer, Set.mem_singleton_iff, hconn.dist_eq_zero_iff]
  constructor
  · rintro ⟨rfl, _⟩
    rfl
  · rintro rfl
    exact ⟨rfl, dist_eq_one_iff_adj.mpr hab⟩

theorem IsKGNDB.isKGDB {G : SimpleGraph V} {k γ : ℕ} (h : IsKGNDB G k γ) :
    IsKGDB G k := by
  rcases h with ⟨hconn, hne, hk, _, hedge⟩
  refine ⟨hconn, hne, hk, fun a b hab ↦ ?_⟩
  rcases hedge hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · left
    rw [ha, hb]
  · right
    rw [hb, ha]

theorem isKGNDB_iff_isKGDB_and_min_eq {G : SimpleGraph V} {k γ : ℕ} (hk : 1 ≤ k) :
    IsKGNDB G k γ ↔
      IsKGDB G k ∧ 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
        min (closerSet G a b).ncard (closerSet G b a).ncard = γ := by
  constructor
  · intro h
    refine ⟨h.isKGDB, h.2.2.2.1, fun a b hab ↦ ?_⟩
    have hle : γ ≤ k * γ := Nat.le_mul_of_pos_left γ hk
    rcases h.2.2.2.2 hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [ha, hb, min_eq_right hle]
    · rw [ha, hb, min_eq_left hle]
  · rintro ⟨⟨hconn, hne, hkpos, hgdb⟩, hγ, hmin⟩
    refine ⟨hconn, hne, hkpos, hγ, fun a b hab ↦ ?_⟩
    have hm := hmin hab
    rcases hgdb hab with hab_eq | hba_eq
    · left
      have hle : (closerSet G b a).ncard ≤ (closerSet G a b).ncard := by
        rw [hab_eq]
        exact Nat.le_mul_of_pos_left _ hk
      have hb : (closerSet G b a).ncard = γ := by
        rwa [min_eq_right hle] at hm
      exact ⟨hab_eq.trans (by rw [hb]), hb⟩
    · right
      have hle : (closerSet G a b).ncard ≤ (closerSet G b a).ncard := by
        rw [hba_eq]
        exact Nat.le_mul_of_pos_left _ hk
      have ha : (closerSet G a b).ncard = γ := by
        rwa [min_eq_left hle] at hm
      exact ⟨hba_eq.trans (by rw [ha]), ha⟩

theorem isNicelyDistanceBalancedWith_iff_isKGNDB_one {G : SimpleGraph V} {γ : ℕ} :
    IsNicelyDistanceBalancedWith G γ ↔ IsKGNDB G 1 γ := by
  constructor
  · rintro ⟨hconn, hne, hγ, hedge⟩
    refine ⟨hconn, hne, Nat.zero_lt_one, hγ, fun a b hab ↦ ?_⟩
    obtain ⟨ha, hb⟩ := hedge hab
    left
    rw [one_mul]
    exact ⟨ha, hb⟩
  · rintro ⟨hconn, hne, _, hγ, hedge⟩
    refine ⟨hconn, hne, hγ, fun a b hab ↦ ?_⟩
    rcases hedge hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [one_mul] at ha
      exact ⟨ha, hb⟩
    · rw [one_mul] at hb
      exact ⟨ha, hb⟩

theorem IsKGNDB.gamma_unique {G : SimpleGraph V} {k γ₁ γ₂ : ℕ}
    (h₁ : IsKGNDB G k γ₁) (h₂ : IsKGNDB G k γ₂) : γ₁ = γ₂ := by
  have hk : 1 ≤ k := h₁.2.2.1
  obtain ⟨a, b, hab⟩ := exists_adj_of_ne_bot h₁.2.1
  have hm₁ := ((isKGNDB_iff_isKGDB_and_min_eq hk).mp h₁).2.2 hab
  have hm₂ := ((isKGNDB_iff_isKGDB_and_min_eq hk).mp h₂).2.2 hab
  exact hm₁.symm.trans hm₂

theorem iso_image_closerSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a b : V) :
    e '' closerSet G a b = closerSet H (e a) (e b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [closerSet] using hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hy' : H.dist (e (e.symm y)) (e a) < H.dist (e (e.symm y)) (e b) := by
      simpa using hy
    rwa [e.dist_eq, e.dist_eq] at hy'

theorem iso_closerSet_ncard_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a b : V) :
    (closerSet H (e a) (e b)).ncard = (closerSet G a b).ncard := by
  rw [← iso_image_closerSet e a b]
  exact Set.ncard_image_of_injective (closerSet G a b) e.injective

theorem iso_connected_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Connected ↔ H.Connected := by
  constructor
  · intro hG
    refine { preconnected := fun u w ↦ ?_, nonempty := ⟨e (Classical.choice hG.nonempty)⟩ }
    obtain ⟨p⟩ := hG (e.symm u) (e.symm w)
    exact ⟨(p.map e.toHom).copy (by simp) (by simp)⟩
  · intro hH
    refine { preconnected := fun u w ↦ ?_, nonempty := ⟨e.symm (Classical.choice hH.nonempty)⟩ }
    obtain ⟨p⟩ := hH (e u) (e w)
    exact ⟨(p.map e.symm.toHom).copy (by simp) (by simp)⟩

theorem iso_ne_bot_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ≠ ⊥ ↔ H ≠ ⊥ := by
  constructor
  · intro hG
    obtain ⟨a, b, hab⟩ := exists_adj_of_ne_bot hG
    let u : W := e a
    let v : W := e b
    have hadj : H.Adj u v := e.map_adj_iff.mpr hab
    intro hH
    rw [hH] at hadj
    exact hadj
  · intro hH
    obtain ⟨a, b, hab⟩ := exists_adj_of_ne_bot hH
    let u : V := e.symm a
    let v : V := e.symm b
    have hadj : G.Adj u v := e.symm.map_adj_iff.mpr hab
    intro hG
    rw [hG] at hadj
    exact hadj

theorem iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  apply le_antisymm
  · rw [ediam_le_iff]
    intro u v
    rw [← e.edist_eq u v]
    exact edist_le_ediam
  · rw [ediam_le_iff]
    intro u v
    rw [← e.symm.edist_eq u v]
    exact edist_le_ediam

theorem iso_diam_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  simp only [SimpleGraph.diam, iso_ediam_eq e]

theorem iso_isKGNDB_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k γ : ℕ} :
    IsKGNDB G k γ ↔ IsKGNDB H k γ := by
  constructor
  · rintro ⟨hconn, hne, hk, hγ, hedge⟩
    refine ⟨(iso_connected_iff e).mp hconn, (iso_ne_bot_iff e).mp hne, hk, hγ, fun u v huv ↦ ?_⟩
    have hadj : G.Adj (e.symm u) (e.symm v) := e.symm.map_adj_iff.mpr huv
    have hc₁ : (closerSet H u v).ncard = (closerSet G (e.symm u) (e.symm v)).ncard :=
      (iso_closerSet_ncard_eq e.symm u v).symm
    have hc₂ : (closerSet H v u).ncard = (closerSet G (e.symm v) (e.symm u)).ncard :=
      (iso_closerSet_ncard_eq e.symm v u).symm
    rw [hc₁, hc₂]
    exact hedge hadj
  · rintro ⟨hconn, hne, hk, hγ, hedge⟩
    refine ⟨(iso_connected_iff e).mpr hconn, (iso_ne_bot_iff e).mpr hne, hk, hγ, fun a b hab ↦ ?_⟩
    have hadj : H.Adj (e a) (e b) := e.map_adj_iff.mpr hab
    rw [← iso_closerSet_ncard_eq e a b, ← iso_closerSet_ncard_eq e b a]
    exact hedge hadj

end BasicLemmas

end Papers.arxiv_2312_14835

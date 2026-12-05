module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Graphs with $d$-Dimensional $t$-Representation

This module formalizes Section 2 (Preliminaries, `main.tex:210-240`) and the integer-endpoint
normalization of Section 4 (`main.tex:335`) of Balakrishnan, Chakraborty, Jo, Narayanaswamy, and
Sadakane, *"Succinct Data Structure for Graphs with $d$-Dimensional $t$-Representation"*
(`arXiv:2311.02427`).

## Main definitions

* `Papers.arxiv_2311_02427.Box`: a closed nonempty $d$-dimensional axis-parallel box in
  $\mathbb{R}^d$.
* `Papers.arxiv_2311_02427.TDRep`: a $d$-dimensional $t$-representation assigning each vertex at
  most $t$ pairwise disjoint $d$-dimensional boxes.
* `Papers.arxiv_2311_02427.HasTDRep`, `HasTIntervalRep`, `HasDBoxRep`: graph membership in
  $\mathcal{G}_{t,d}$, $\mathcal{G}_t$ ($d = 1$), and $\mathcal{G}_d$ ($t = 1$).
* `Papers.arxiv_2311_02427.cardGtd`, `cardGt`, `cardGd`: cardinalities $|\mathcal{G}_{t,d}|$,
  $|\mathcal{G}_t|$, and $|\mathcal{G}_d|$ of $n$-vertex unlabeled graph classes via
  `UnlabeledGraph` and `unlabeledCount`.
* `Papers.arxiv_2311_02427.IntTDRep`: normalized integer-endpoint $t,d$-intersection
  representation with $t$ boxes per vertex, distinct endpoints in `{0, ..., 2*t*n - 1}` on each
  axis, and vertices ordered by their first axis-1 left endpoint.
* `Papers.arxiv_2311_02427.IntTDRep.IsAxis1Separated`: condition (ii) of `main.tex:335`, namely
  $r^u_{p,1} < l^u_{q,1}$ for $p < q$.

## Main results

* `Papers.arxiv_2311_02427.exists_intTDRep_of_hasTDRep`: every finite graph with a real
  $d$-dimensional $t$-representation ($t, d \ge 1$) is isomorphic to one realized by a normalized
  `IntTDRep`, automatically satisfying `IsAxis1Separated` when $d = 1$ or $t = 1$.
* `Papers.arxiv_2311_02427.exists_intTDRep_not_axis1Separated`: concrete $n = 2, t = 2, d = 2$
  disjoint box representation whose axis-1 projections overlap, showing that assumption (ii) of
  `main.tex:335` is not WLOG on arbitrary input representations when $d \ge 2, t \ge 2$.
-/

public section

namespace Papers.arxiv_2311_02427

/-! ### Unlabeled Graphs (`main.tex:89, 239`) -/

/-- Graph isomorphism as a `Setoid` on `SimpleGraph V`. -/
def isoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Characterization of the isomorphism setoid relation. -/
theorem isoSetoid_iff {V : Type*} {G H : SimpleGraph V} :
    (isoSetoid V).r G H ↔ Nonempty (G ≃g H) :=
  Iff.rfl

/-- An unlabeled simple graph on `n` vertices: an isomorphism class of simple graphs on `Fin n`. -/
abbrev UnlabeledGraph (n : ℕ) : Type :=
  Quotient (isoSetoid (Fin n))

/-- The number of unlabeled simple graphs on `n` vertices satisfying a predicate `H`. -/
noncomputable def unlabeledCount (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) : ℕ :=
  Nat.card {C : UnlabeledGraph n // H C}

/-- Total number of unlabeled simple graphs on `n` vertices. -/
noncomputable def unlabeledGraphCount (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraph n)

/-- `UnlabeledGraph n` is finite for every `n`. -/
theorem finite_unlabeledGraph (n : ℕ) : Finite (UnlabeledGraph n) := by
  classical
  have : Finite (SimpleGraph (Fin n)) := Finite.of_fintype _
  exact Quotient.finite (isoSetoid (Fin n))

/-- Monotonicity of `unlabeledCount`. -/
theorem unlabeledCount_mono {P Q : ∀ {n : ℕ}, UnlabeledGraph n → Prop} {n : ℕ}
    (h : ∀ C : UnlabeledGraph n, P C → Q C) :
    unlabeledCount P n ≤ unlabeledCount Q n := by
  have := finite_unlabeledGraph n
  exact Nat.card_le_card_of_injective (fun C ↦ ⟨C.1, h C.1 C.2⟩)
    fun _ _ hEq ↦ Subtype.ext (by simpa using hEq)

/-- `unlabeledCount` is bounded above by `unlabeledGraphCount`. -/
theorem unlabeledCount_le (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) :
    unlabeledCount H n ≤ unlabeledGraphCount n := by
  have := finite_unlabeledGraph n
  exact Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective

/-! ### Closed $d$-Dimensional Axis-Parallel Boxes -/

/-- A closed nonempty $d$-dimensional axis-parallel box $\prod_{j=1}^d [l_j, r_j]$ in
$\mathbb{R}^d$. -/
@[ext]
structure Box (d : ℕ) where
  /-- Left endpoints along each axis. -/
  left : Fin d → ℝ
  /-- Right endpoints along each axis. -/
  right : Fin d → ℝ
  /-- Each coordinate interval is nonempty (`left j ≤ right j`). -/
  le : ∀ j : Fin d, left j ≤ right j

namespace Box

/-- The underlying subset of $\mathbb{R}^d$ represented by a box. -/
def toSet {d : ℕ} (b : Box d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (b.left j) (b.right j)

/-- Membership in `b.toSet` is coordinatewise containment in `[b.left j, b.right j]`. -/
@[simp]
theorem mem_toSet_iff {d : ℕ} {b : Box d} {x : Fin d → ℝ} :
    x ∈ b.toSet ↔ ∀ j : Fin d, b.left j ≤ x j ∧ x j ≤ b.right j := by
  simp [toSet]

/-- Every box is nonempty as a subset of $\mathbb{R}^d$. -/
theorem toSet_nonempty {d : ℕ} (b : Box d) : b.toSet.Nonempty :=
  ⟨b.left, by simp [b.le]⟩

/-- Two boxes intersect iff their underlying subsets of $\mathbb{R}^d$ have nonempty
intersection. -/
def Intersects {d : ℕ} (b₁ b₂ : Box d) : Prop :=
  (b₁.toSet ∩ b₂.toSet).Nonempty

/-- Two boxes intersect iff on every axis their closed intervals overlap. -/
theorem intersects_iff {d : ℕ} {b₁ b₂ : Box d} :
    b₁.Intersects b₂ ↔ ∀ j : Fin d, b₁.left j ≤ b₂.right j ∧ b₂.left j ≤ b₁.right j := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩ j
    rw [mem_toSet_iff] at hx₁ hx₂
    exact ⟨(hx₁ j).1.trans (hx₂ j).2, (hx₂ j).1.trans (hx₁ j).2⟩
  · intro h
    refine ⟨fun j ↦ max (b₁.left j) (b₂.left j), ?_, ?_⟩
    · rw [mem_toSet_iff]
      intro j
      exact ⟨le_max_left _ _, max_le (b₁.le j) (h j).2⟩
    · rw [mem_toSet_iff]
      intro j
      exact ⟨le_max_right _ _, max_le (h j).1 (b₂.le j)⟩

/-- Box intersection is reflexive. -/
theorem intersects_refl {d : ℕ} (b : Box d) : b.Intersects b := by
  rw [intersects_iff]
  intro j
  exact ⟨b.le j, b.le j⟩

/-- Box intersection is symmetric. -/
theorem intersects_symm {d : ℕ} {b₁ b₂ : Box d} (h : b₁.Intersects b₂) : b₂.Intersects b₁ := by
  rw [intersects_iff] at h ⊢
  intro j
  exact (h j).symm

/-- Two boxes fail to intersect iff they are strictly separated along some axis. -/
theorem not_intersects_iff {d : ℕ} {b₁ b₂ : Box d} :
    ¬ b₁.Intersects b₂ ↔ ∃ j : Fin d, b₁.right j < b₂.left j ∨ b₂.right j < b₁.left j := by
  rw [intersects_iff]
  push Not
  constructor
  · rintro ⟨j, hj⟩
    by_cases h1 : b₂.right j < b₁.left j
    · exact ⟨j, Or.inr h1⟩
    · push Not at h1
      exact ⟨j, Or.inl (hj h1)⟩
  · rintro ⟨j, h | h⟩
    · exact ⟨j, fun _ ↦ h⟩
    · exact ⟨j, fun hle ↦ (lt_irrefl _ (h.trans_le hle)).elim⟩

/-- Embed a `d`-dimensional box into `d'` dimensions (`d ≤ d'`) by setting extra coordinates to
`[0, 0]`. -/
def extendDim {d d' : ℕ} (_hd : d ≤ d') (b : Box d) : Box d' where
  left j := if h : j.val < d then b.left ⟨j.val, h⟩ else 0
  right j := if h : j.val < d then b.right ⟨j.val, h⟩ else 0
  le j := by
    split_ifs with h
    · exact b.le ⟨j.val, h⟩
    · exact le_rfl

/-- Extending dimension preserves box intersection. -/
theorem extendDim_intersects_iff {d d' : ℕ} (hd : d ≤ d') {b₁ b₂ : Box d} :
    (b₁.extendDim hd).Intersects (b₂.extendDim hd) ↔ b₁.Intersects b₂ := by
  rw [intersects_iff, intersects_iff]
  constructor
  · intro h j
    have hj := h ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩
    simpa [extendDim, j.isLt] using hj
  · intro h j
    dsimp only [extendDim]
    split_ifs with hj
    · exact h ⟨j.val, hj⟩
    · exact ⟨le_rfl, le_rfl⟩

/-- Extending dimension is injective on boxes. -/
theorem extendDim_injective {d d' : ℕ} (hd : d ≤ d') :
    Function.Injective (Box.extendDim (d := d) (d' := d') hd) := by
  intro b₁ b₂ h
  ext j
  · have := congrArg (fun b : Box d' ↦ b.left ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩) h
    simpa [extendDim, j.isLt] using this
  · have := congrArg (fun b : Box d' ↦ b.right ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩) h
    simpa [extendDim, j.isLt] using this

end Box

/-! ### $d$-Dimensional $t$-Representations and Graph Classes $\mathcal{G}_{t,d}$ -/

/-- A $d$-dimensional $t$-representation (or $t,d$-intersection representation) of a graph on vertex
type `V` (`main.tex:236`): each vertex `v` is assigned a set of at most `t` pairwise disjoint
$d$-dimensional closed boxes. -/
@[ext]
structure TDRep (V : Type*) (t d : ℕ) where
  /-- The finite set of $d$-dimensional boxes assigned to each vertex. -/
  boxes : V → Finset (Box d)
  /-- Each vertex has at most `t` boxes. -/
  card_le : ∀ v : V, (boxes v).card ≤ t
  /-- Boxes assigned to the same vertex are pairwise disjoint. -/
  pairwise_disjoint : ∀ v : V,
    (boxes v : Set (Box d)).Pairwise fun b₁ b₂ ↦ ¬ b₁.Intersects b₂

namespace TDRep

/-- The simple intersection graph induced by a $d$-dimensional $t$-representation. -/
def toGraph {V : Type*} {t d : ℕ} (R : TDRep V t d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ b₁ ∈ R.boxes u, ∃ b₂ ∈ R.boxes v, b₁.Intersects b₂
  symm := ⟨fun _ _ ⟨hne, b₁, hb₁, b₂, hb₂, hint⟩ ↦
    ⟨hne.symm, b₂, hb₂, b₁, hb₁, Box.intersects_symm hint⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `TDRep.toGraph`. -/
theorem toGraph_adj {V : Type*} {t d : ℕ} (R : TDRep V t d) {u v : V} :
    R.toGraph.Adj u v ↔ u ≠ v ∧ ∃ b₁ ∈ R.boxes u, ∃ b₂ ∈ R.boxes v, b₁.Intersects b₂ :=
  Iff.rfl

/-- Pull back a $d$-dimensional $t$-representation along a bijection on vertices. -/
def comapEquiv {V W : Type*} {t d : ℕ} (e : W ≃ V) (R : TDRep V t d) : TDRep W t d where
  boxes w := R.boxes (e w)
  card_le w := R.card_le (e w)
  pairwise_disjoint w := R.pairwise_disjoint (e w)

/-- Pulling back a `TDRep` along an equivalence yields the isomorphic graph. -/
theorem comapEquiv_toGraph_adj {V W : Type*} {t d : ℕ} (e : W ≃ V) (R : TDRep V t d) {u v : W} :
    (R.comapEquiv e).toGraph.Adj u v ↔ R.toGraph.Adj (e u) (e v) := by
  simp [toGraph_adj, comapEquiv, e.injective.ne_iff]

/-- Increase the box-count bound `t ≤ t'`. -/
def weakenT {V : Type*} {t t' d : ℕ} (ht : t ≤ t') (R : TDRep V t d) : TDRep V t' d where
  boxes := R.boxes
  card_le v := (R.card_le v).trans ht
  pairwise_disjoint := R.pairwise_disjoint

/-- Increasing `t` preserves the induced graph. -/
@[simp]
theorem weakenT_toGraph {V : Type*} {t t' d : ℕ} (ht : t ≤ t') (R : TDRep V t d) :
    (R.weakenT ht).toGraph = R.toGraph := by
  ext u v
  rfl

/-- Increase the dimension `d ≤ d'`. -/
noncomputable def weakenD {V : Type*} {t d d' : ℕ} (hd : d ≤ d') (R : TDRep V t d) :
    TDRep V t d' := by
  classical
  refine
    { boxes := fun v ↦ (R.boxes v).image (Box.extendDim hd)
      card_le := fun v ↦ (Finset.card_image_le).trans (R.card_le v)
      pairwise_disjoint := ?_ }
  intro v b₁ hb₁ b₂ hb₂ hne
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb₁ hb₂
  rcases hb₁ with ⟨a₁, ha₁, rfl⟩
  rcases hb₂ with ⟨a₂, ha₂, rfl⟩
  have ha_ne : a₁ ≠ a₂ := fun heq ↦ hne (heq ▸ rfl)
  rw [Box.extendDim_intersects_iff]
  exact R.pairwise_disjoint v ha₁ ha₂ ha_ne

/-- Increasing `d` preserves the induced graph. -/
@[simp]
theorem weakenD_toGraph {V : Type*} {t d d' : ℕ} (hd : d ≤ d') (R : TDRep V t d) :
    (R.weakenD hd).toGraph = R.toGraph := by
  classical
  ext u v
  simp only [toGraph_adj, weakenD, Finset.mem_image]
  constructor
  · rintro ⟨hne, _, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, hint⟩
    exact ⟨hne, a₁, ha₁, a₂, ha₂, (Box.extendDim_intersects_iff hd).mp hint⟩
  · rintro ⟨hne, a₁, ha₁, a₂, ha₂, hint⟩
    exact ⟨hne, a₁.extendDim hd, ⟨a₁, ha₁, rfl⟩, a₂.extendDim hd, ⟨a₂, ha₂, rfl⟩,
      (Box.extendDim_intersects_iff hd).mpr hint⟩

end TDRep

/-- A graph `G` has a $d$-dimensional $t$-representation (`main.tex:236`). -/
def HasTDRep {V : Type*} (G : SimpleGraph V) (t d : ℕ) : Prop :=
  ∃ R : TDRep V t d, R.toGraph = G

/-- Characterization of `HasTDRep`. -/
theorem hasTDRep_iff {V : Type*} {G : SimpleGraph V} {t d : ℕ} :
    HasTDRep G t d ↔ ∃ R : TDRep V t d, R.toGraph = G :=
  Iff.rfl

/-- A graph `G` has a $t$-interval representation (interval number at most `t`, `main.tex:216`). -/
def HasTIntervalRep {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  HasTDRep G t 1

/-- Characterization of `HasTIntervalRep`. -/
theorem hasTIntervalRep_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} :
    HasTIntervalRep G t ↔ HasTDRep G t 1 := by
  rfl

/-- A graph `G` has a $d$-dimensional box representation (boxicity at most `d`, `main.tex:226`). -/
def HasDBoxRep {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  HasTDRep G 1 d

/-- Characterization of `HasDBoxRep`. -/
theorem hasDBoxRep_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    HasDBoxRep G d ↔ HasTDRep G 1 d := by
  rfl

/-- Having a $d$-dimensional $t$-representation is invariant under graph isomorphism. -/
theorem HasTDRep.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t d : ℕ} (h : HasTDRep G t d) : HasTDRep H t d := by
  rcases h with ⟨R, rfl⟩
  refine ⟨R.comapEquiv e.symm.toEquiv, ?_⟩
  ext u v
  rw [TDRep.comapEquiv_toGraph_adj]
  exact e.symm.map_rel_iff

/-- Isomorphic graphs agree on `HasTDRep`. -/
theorem hasTDRep_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t d : ℕ} : HasTDRep G t d ↔ HasTDRep H t d :=
  ⟨HasTDRep.of_iso e, HasTDRep.of_iso e.symm⟩

/-- Monotonicity of `HasTDRep` in `t` and `d`. -/
theorem HasTDRep.mono {V : Type*} {G : SimpleGraph V} {t t' d d' : ℕ}
    (ht : t ≤ t') (hd : d ≤ d') (h : HasTDRep G t d) : HasTDRep G t' d' := by
  rcases h with ⟨R, rfl⟩
  exact ⟨(R.weakenT ht).weakenD hd, by simp⟩

/-- The empty graph on `Fin n` has a $d$-dimensional $t$-representation for all `t, d`. -/
theorem hasTDRep_bot {V : Type*} (t d : ℕ) : HasTDRep (⊥ : SimpleGraph V) t d := by
  refine ⟨⟨fun _ ↦ ∅, fun _ ↦ Nat.zero_le _, fun _ ↦ by simp⟩, ?_⟩
  ext u v
  simp [TDRep.toGraph_adj]

/-- The complete graph has a $d$-dimensional $t$-representation for all `t ≥ 1, d ≥ 1`. -/
theorem hasTDRep_top {V : Type*} {t d : ℕ} (ht : 1 ≤ t) :
    HasTDRep (⊤ : SimpleGraph V) t d := by
  let b0 : Box d := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl⟩
  refine ⟨⟨fun _ ↦ {b0}, fun _ ↦ by simpa using ht, fun _ ↦ by simp⟩, ?_⟩
  ext u v
  simp [TDRep.toGraph_adj, Box.intersects_refl]

/-- Unlabeled-graph predicate for membership in $\mathcal{G}_{t,d}$ (`main.tex:89, 236`). -/
def HasTDRepUnlabeled (t d : ℕ) {n : ℕ} (C : UnlabeledGraph n) : Prop :=
  Quotient.liftOn C (fun G ↦ HasTDRep G t d) fun _ _ ⟨e⟩ ↦ propext (hasTDRep_iff_of_iso e)

/-- Evaluating `HasTDRepUnlabeled` on a quotient representative. -/
@[simp]
theorem hasTDRepUnlabeled_mk {t d n : ℕ} (G : SimpleGraph (Fin n)) :
    HasTDRepUnlabeled t d (Quotient.mk (isoSetoid (Fin n)) G) ↔ HasTDRep G t d :=
  Iff.rfl

/-- Cardinality $|\mathcal{G}_{t,d}|$ of the class of $n$-vertex unlabeled graphs having a
$d$-dimensional $t$-representation (`main.tex:89, 239`). -/
noncomputable def cardGtd (t d n : ℕ) : ℕ :=
  unlabeledCount (fun {k} C ↦ HasTDRepUnlabeled t d (n := k) C) n

/-- Unfolding identity for `cardGtd`. -/
theorem cardGtd_eq (t d n : ℕ) :
    cardGtd t d n = Nat.card {C : UnlabeledGraph n // HasTDRepUnlabeled t d C} := by
  rfl

/-- Cardinality $|\mathcal{G}_t|$ of the class of $n$-vertex unlabeled $t$-interval graphs
(`main.tex:113, 216`). -/
noncomputable def cardGt (t n : ℕ) : ℕ :=
  cardGtd t 1 n

/-- `cardGt t n` is the `d = 1` specialization of `cardGtd`. -/
theorem cardGt_eq (t n : ℕ) : cardGt t n = cardGtd t 1 n := by
  rfl

/-- Cardinality $|\mathcal{G}_d|$ of the class of $n$-vertex unlabeled $d$-boxicity graphs
(`main.tex:113, 226`). -/
noncomputable def cardGd (d n : ℕ) : ℕ :=
  cardGtd 1 d n

/-- `cardGd d n` is the `t = 1` specialization of `cardGtd`. -/
theorem cardGd_eq (d n : ℕ) : cardGd d n = cardGtd 1 d n := by
  rfl

/-- `cardGtd` is always at least `1` (the empty graph is in $\mathcal{G}_{t,d}$). -/
theorem cardGtd_pos (t d n : ℕ) : 0 < cardGtd t d n := by
  have := finite_unlabeledGraph n
  rw [cardGtd, unlabeledCount]
  have : Nonempty {C : UnlabeledGraph n // HasTDRepUnlabeled t d C} :=
    ⟨⟨Quotient.mk (isoSetoid (Fin n)) (⊥ : SimpleGraph (Fin n)), hasTDRep_bot t d⟩⟩
  exact Nat.card_pos

/-- Monotonicity of `cardGtd` in `t` and `d`. -/
theorem cardGtd_mono {t t' d d' n : ℕ} (ht : t ≤ t') (hd : d ≤ d') :
    cardGtd t d n ≤ cardGtd t' d' n := by
  apply unlabeledCount_mono
  intro C hC
  refine Quotient.inductionOn C (fun G hG ↦ ?_) hC
  exact hG.mono ht hd

/-- `cardGtd t d n` is bounded above by the total number of unlabeled graphs on `n` vertices. -/
theorem cardGtd_le_unlabeledGraphCount (t d n : ℕ) :
    cardGtd t d n ≤ unlabeledGraphCount n :=
  unlabeledCount_le _ n

/-! ### Normalized Integer-Endpoint Representations (`main.tex:335`) -/

/-- A normalized integer-endpoint $t,d$-intersection representation on `Fin n` (`main.tex:335`):
every vertex has `t` pairwise disjoint $d$-dimensional integer boxes, on each axis `j` all
`2 * t * n` endpoints are distinct elements of `Fin (2 * t * n)`, and vertices are ordered so
that `left u 0 0 < left v 0 0` for `u < v`. -/
@[ext]
structure IntTDRep (n t d : ℕ) where
  /-- Left integer endpoint `l^v_{p, j} ∈ {0, ..., 2*t*n - 1}`. -/
  left : Fin n → Fin t → Fin d → Fin (2 * t * n)
  /-- Right integer endpoint `r^v_{p, j} ∈ {0, ..., 2*t*n - 1}`. -/
  right : Fin n → Fin t → Fin d → Fin (2 * t * n)
  /-- Every interval has strictly ordered endpoints (`left < right`). -/
  lt_right : ∀ v p j, (left v p j).val < (right v p j).val
  /-- On every axis `j`, all `2 * t * n` endpoints are pairwise distinct. -/
  endpoints_distinct : ∀ j : Fin d,
    Function.Injective
      (Sum.elim (fun vp : Fin n × Fin t ↦ left vp.1 vp.2 j)
        (fun vp : Fin n × Fin t ↦ right vp.1 vp.2 j))
  /-- Distinct boxes of the same vertex are disjoint along at least one axis. -/
  pairwise_disjoint : ∀ v : Fin n, ∀ p q : Fin t, p ≠ q →
    ∃ j : Fin d, (right v p j).val < (left v q j).val ∨ (right v q j).val < (left v p j).val
  /-- Condition (i) of `main.tex:335`: vertices are ordered by their first axis-1 left endpoint. -/
  first_left_strictMono : ∀ (hd : 0 < d) (ht : 0 < t),
    StrictMono fun v : Fin n ↦ (left v ⟨0, ht⟩ ⟨0, hd⟩).val

namespace IntTDRep

/-- Whether box `(u, p)` and box `(v, q)` intersect along axis `j`. -/
def axisIntersects {n t d : ℕ} (R : IntTDRep n t d)
    (u : Fin n) (p : Fin t) (v : Fin n) (q : Fin t) (j : Fin d) : Prop :=
  (R.left u p j).val ≤ (R.right v q j).val ∧ (R.left v q j).val ≤ (R.right u p j).val

/-- Characterization of `IntTDRep.axisIntersects`. -/
theorem axisIntersects_iff {n t d : ℕ} {R : IntTDRep n t d}
    {u : Fin n} {p : Fin t} {v : Fin n} {q : Fin t} {j : Fin d} :
    R.axisIntersects u p v q j ↔
      (R.left u p j).val ≤ (R.right v q j).val ∧ (R.left v q j).val ≤ (R.right u p j).val := by
  rfl

/-- Whether box `(u, p)` and box `(v, q)` intersect in all `d` dimensions. -/
def boxIntersects {n t d : ℕ} (R : IntTDRep n t d)
    (u : Fin n) (p : Fin t) (v : Fin n) (q : Fin t) : Prop :=
  ∀ j : Fin d, R.axisIntersects u p v q j

/-- Characterization of `IntTDRep.boxIntersects`. -/
theorem boxIntersects_iff {n t d : ℕ} {R : IntTDRep n t d}
    {u : Fin n} {p : Fin t} {v : Fin n} {q : Fin t} :
    R.boxIntersects u p v q ↔ ∀ j : Fin d, R.axisIntersects u p v q j := by
  rfl

/-- Convert box `(v, p)` of an `IntTDRep` to a real `Box d`. -/
def toBox {n t d : ℕ} (R : IntTDRep n t d) (v : Fin n) (p : Fin t) : Box d where
  left j := ((R.left v p j).val : ℝ)
  right j := ((R.right v p j).val : ℝ)
  le j := by exact_mod_cast (R.lt_right v p j).le

/-- Left endpoint of `IntTDRep.toBox`. -/
@[simp]
theorem toBox_left {n t d : ℕ} (R : IntTDRep n t d) (v : Fin n) (p : Fin t) (j : Fin d) :
    (R.toBox v p).left j = ((R.left v p j).val : ℝ) := by
  rfl

/-- Right endpoint of `IntTDRep.toBox`. -/
@[simp]
theorem toBox_right {n t d : ℕ} (R : IntTDRep n t d) (v : Fin n) (p : Fin t) (j : Fin d) :
    (R.toBox v p).right j = ((R.right v p j).val : ℝ) := by
  rfl

/-- Box intersection in `IntTDRep` agrees with real `Box.Intersects`. -/
theorem toBox_intersects_iff {n t d : ℕ} (R : IntTDRep n t d)
    {u v : Fin n} {p q : Fin t} :
    (R.toBox u p).Intersects (R.toBox v q) ↔ R.boxIntersects u p v q := by
  rw [Box.intersects_iff]
  simp only [boxIntersects, axisIntersects, toBox]
  exact forall_congr' fun j ↦ by norm_cast

/-- The simple graph represented by an `IntTDRep`. -/
def toGraph {n t d : ℕ} (R : IntTDRep n t d) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ p q : Fin t, R.boxIntersects u p v q
  symm := ⟨fun _ _ ⟨hne, p, q, h⟩ ↦
    ⟨hne.symm, q, p, fun j ↦ ⟨(h j).2, (h j).1⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `IntTDRep.toGraph`. -/
theorem toGraph_adj {n t d : ℕ} (R : IntTDRep n t d) {u v : Fin n} :
    R.toGraph.Adj u v ↔ u ≠ v ∧ ∃ p q : Fin t, R.boxIntersects u p v q :=
  Iff.rfl

/-- Every `IntTDRep` gives a real `TDRep` representing the exact same graph. -/
noncomputable def toTDRep {n t d : ℕ} (R : IntTDRep n t d) : TDRep (Fin n) t d := by
  classical
  refine
    { boxes := fun v ↦ Finset.univ.image (fun p : Fin t ↦ R.toBox v p)
      card_le := fun v ↦ (Finset.card_image_le).trans (by simp)
      pairwise_disjoint := ?_ }
  intro v b₁ hb₁ b₂ hb₂ hne
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hb₁ hb₂
  rcases hb₁ with ⟨p, rfl⟩
  rcases hb₂ with ⟨q, rfl⟩
  have hpq : p ≠ q := fun h ↦ hne (h ▸ rfl)
  rw [toBox_intersects_iff]
  intro hint
  rcases R.pairwise_disjoint v p q hpq with ⟨j, h | h⟩
  · have := (hint j).2; omega
  · have := (hint j).1; omega

/-- `R.toTDRep.toGraph` equals `R.toGraph`. -/
theorem toTDRep_toGraph {n t d : ℕ} (R : IntTDRep n t d) : R.toTDRep.toGraph = R.toGraph := by
  classical
  ext u v
  simp only [TDRep.toGraph_adj, toGraph_adj, toTDRep, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, _, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hint⟩
    exact ⟨hne, p, q, (R.toBox_intersects_iff).mp hint⟩
  · rintro ⟨hne, p, q, hint⟩
    exact ⟨hne, R.toBox u p, ⟨p, rfl⟩, R.toBox v q, ⟨q, rfl⟩, (R.toBox_intersects_iff).mpr hint⟩

/-- Every `IntTDRep` witnesses `HasTDRep`. -/
theorem hasTDRep {n t d : ℕ} (R : IntTDRep n t d) : HasTDRep R.toGraph t d :=
  ⟨R.toTDRep, R.toTDRep_toGraph⟩

/-- Condition (ii) of `main.tex:335`: for every vertex `v`, the projections of its `t` boxes onto
the first axis are strictly ordered and pairwise disjoint (`r^v_{p,1} < l^v_{q,1}` for `p < q`). -/
def IsAxis1Separated {n t d : ℕ} (R : IntTDRep n t d) (hd : 0 < d) : Prop :=
  ∀ (v : Fin n) (p q : Fin t), p < q → (R.right v p ⟨0, hd⟩).val < (R.left v q ⟨0, hd⟩).val

/-- Characterization of `IntTDRep.IsAxis1Separated`. -/
theorem isAxis1Separated_iff {n t d : ℕ} {R : IntTDRep n t d} {hd : 0 < d} :
    R.IsAxis1Separated hd ↔
      ∀ (v : Fin n) (p q : Fin t), p < q → (R.right v p ⟨0, hd⟩).val < (R.left v q ⟨0, hd⟩).val :=
  Iff.rfl

/-- When `t = 1`, `IsAxis1Separated` holds vacuously for every `IntTDRep`. -/
theorem isAxis1Separated_of_t_eq_one {n d : ℕ} (R : IntTDRep n 1 d) (hd : 0 < d) :
    R.IsAxis1Separated hd := by
  intro v p q hpq
  omega

/-- On every axis `j`, the endpoint map `(Fin n × Fin t) ⊕ (Fin n × Fin t) → Fin (2 * t * n)` is
bijective. -/
theorem endpoints_bijective {n t d : ℕ} (R : IntTDRep n t d) (j : Fin d) :
    Function.Bijective
      (Sum.elim (fun vp : Fin n × Fin t ↦ R.left vp.1 vp.2 j)
        (fun vp : Fin n × Fin t ↦ R.right vp.1 vp.2 j)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨R.endpoints_distinct j, ?_⟩
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

end IntTDRep

/-! ### Real-to-Integer Normalization (`main.tex:335`) -/

section Normalization

private def epCoord {n t : ℕ} (l r : Fin n → Fin t → ℝ) :
    (Fin n × Fin t) ⊕ (Fin n × Fin t) → ℝ
  | Sum.inl vp => l vp.1 vp.2
  | Sum.inr vp => r vp.1 vp.2

private def epTag {n t : ℕ} : (Fin n × Fin t) ⊕ (Fin n × Fin t) → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

private def epIdx {n t : ℕ} : (Fin n × Fin t) ⊕ (Fin n × Fin t) → ℕ
  | Sum.inl vp => vp.1.val * t + vp.2.val
  | Sum.inr vp => vp.1.val * t + vp.2.val

private lemma epIdx_inj {n t : ℕ} {a b : Fin n × Fin t}
    (h : a.1.val * t + a.2.val = b.1.val * t + b.2.val) : a = b := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro ht0; subst ht0; exact Fin.elim0 a.2)
  have hq : a.1.val = b.1.val := by
    have h1 := congrArg (· / t) h
    rw [Nat.add_comm (a.1.val * t), Nat.add_comm (b.1.val * t),
      Nat.add_mul_div_right _ _ ht, Nat.add_mul_div_right _ _ ht,
      Nat.div_eq_of_lt a.2.isLt, Nat.div_eq_of_lt b.2.isLt, Nat.zero_add, Nat.zero_add] at h1
    exact h1
  have hr : a.2.val = b.2.val := by
    rw [hq] at h; omega
  exact Prod.ext (Fin.ext hq) (Fin.ext hr)

private def epLt {n t : ℕ} (l r : Fin n → Fin t → ℝ)
    (x y : (Fin n × Fin t) ⊕ (Fin n × Fin t)) : Prop :=
  epCoord l r x < epCoord l r y ∨
    (epCoord l r x = epCoord l r y ∧
      (epTag x < epTag y ∨ (epTag x = epTag y ∧ epIdx x < epIdx y)))

private lemma epLt_irrefl {n t : ℕ} (l r : Fin n → Fin t → ℝ) :
    ∀ x, ¬ epLt l r x x := by
  intro x h
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith

private lemma epLt_trans {n t : ℕ} (l r : Fin n → Fin t → ℝ) :
    ∀ x y z, epLt l r x y → epLt l r y z → epLt l r x z := by
  intro x y z hxy hyz
  rcases hxy with h1 | ⟨e1, h1 | ⟨t1, i1⟩⟩
  · rcases hyz with h2 | ⟨e2, _⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
  · rcases hyz with h2 | ⟨e2, h2 | ⟨t2, _⟩⟩
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, Or.inl (h1.trans h2)⟩
    · exact Or.inr ⟨e1.trans e2, Or.inl (t2 ▸ h1)⟩
  · rcases hyz with h2 | ⟨e2, h2 | ⟨t2, i2⟩⟩
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, Or.inl (t1.symm ▸ h2)⟩
    · exact Or.inr ⟨e1.trans e2, Or.inr ⟨t1.trans t2, i1.trans i2⟩⟩

private lemma epLt_trichotomous {n t : ℕ} (l r : Fin n → Fin t → ℝ) :
    ∀ x y, epLt l r x y ∨ x = y ∨ epLt l r y x := by
  intro x y
  rcases lt_trichotomy (epCoord l r x) (epCoord l r y) with hc | hc | hc
  · exact Or.inl (Or.inl hc)
  · rcases lt_trichotomy (epTag x) (epTag y) with ht | ht | ht
    · exact Or.inl (Or.inr ⟨hc, Or.inl ht⟩)
    · rcases lt_trichotomy (epIdx x) (epIdx y) with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hc, Or.inr ⟨ht, hi⟩⟩)
      · right; left
        cases x with
        | inl a =>
          cases y with
          | inl b => exact congrArg Sum.inl (epIdx_inj hi)
          | inr b => simp [epTag] at ht
        | inr a =>
          cases y with
          | inl b => simp [epTag] at ht
          | inr b => exact congrArg Sum.inr (epIdx_inj hi)
      · exact Or.inr (Or.inr (Or.inr ⟨hc.symm, Or.inr ⟨ht.symm, hi⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hc.symm, Or.inl ht⟩))
  · exact Or.inr (Or.inr (Or.inl hc))

private noncomputable def epRank {n t : ℕ} (l r : Fin n → Fin t → ℝ)
    (x : (Fin n × Fin t) ⊕ (Fin n × Fin t)) : Fin (2 * t * n) := by
  classical
  refine ⟨(Finset.univ.filter fun y ↦ epLt l r y x).card, ?_⟩
  have hlt : (Finset.univ.filter fun y ↦ epLt l r y x).card <
      Fintype.card ((Fin n × Fin t) ⊕ (Fin n × Fin t)) := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩
    have hx : x ∈ Finset.univ.filter fun y ↦ epLt l r y x := by
      rw [h]; exact Finset.mem_univ x
    exact epLt_irrefl l r x (Finset.mem_filter.mp hx).2
  have hcard : Fintype.card ((Fin n × Fin t) ⊕ (Fin n × Fin t)) = 2 * t * n := by
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  omega

private lemma epRank_lt_iff {n t : ℕ} (l r : Fin n → Fin t → ℝ)
    {x y : (Fin n × Fin t) ⊕ (Fin n × Fin t)} :
    (epRank l r x).val < (epRank l r y).val ↔ epLt l r x y := by
  classical
  have hmono : ∀ a b, epLt l r a b → (epRank l r a).val < (epRank l r b).val := by
    intro a b hab
    change (Finset.univ.filter fun z ↦ epLt l r z a).card <
      (Finset.univ.filter fun z ↦ epLt l r z b).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact epLt_trans l r z a b hz hab
    · have ha : a ∈ Finset.univ.filter fun z ↦ epLt l r z b := by
        simp [hab]
      rw [← heq] at ha
      exact epLt_irrefl l r a (Finset.mem_filter.mp ha).2
  constructor
  · intro hlt
    rcases epLt_trichotomous l r x y with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hmono y x h)).elim
  · exact hmono x y

private lemma epRank_injective {n t : ℕ} (l r : Fin n → Fin t → ℝ) :
    Function.Injective (epRank l r) := by
  intro x y h
  rcases epLt_trichotomous l r x y with hlt | heq | hgt
  · have := (epRank_lt_iff l r).2 hlt; omega
  · exact heq
  · have := (epRank_lt_iff l r).2 hgt; omega

private lemma epRank_inl_lt_inr_iff {n t : ℕ} (l r : Fin n → Fin t → ℝ)
    (a b : Fin n × Fin t) :
    (epRank l r (Sum.inl a)).val < (epRank l r (Sum.inr b)).val ↔
      l a.1 a.2 ≤ r b.1 b.2 := by
  rw [epRank_lt_iff]
  simp only [epLt, epCoord, epTag]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Or.inl Nat.zero_lt_one⟩

private lemma epRank_inr_lt_inl_iff {n t : ℕ} (l r : Fin n → Fin t → ℝ)
    (a b : Fin n × Fin t) :
    (epRank l r (Sum.inr a)).val < (epRank l r (Sum.inl b)).val ↔
      r a.1 a.2 < l b.1 b.2 := by
  rw [epRank_lt_iff]
  simp only [epLt, epCoord, epTag]
  constructor
  · rintro (h | ⟨_, h | ⟨h, _⟩⟩)
    · exact h
    · omega
    · omega
  · intro h
    exact Or.inl h

/-- Every finite graph on `Fin n` with a real $d$-dimensional $t$-representation ($t, d \ge 1$)
is isomorphic to the graph of a normalized integer-endpoint representation `R : IntTDRep n t d`.
Moreover, if `d = 1` or `t = 1`, `R` automatically satisfies `IsAxis1Separated`. -/
theorem exists_intTDRep_of_hasTDRep {n t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : HasTDRep G t d) :
    ∃ (R : IntTDRep n t d), Nonempty (G ≃g R.toGraph) ∧
      (d = 1 ∨ t = 1 → R.IsAxis1Separated (by omega)) := by
  classical
  rcases hG with ⟨T, rfl⟩
  -- Step 1: find an upper bound M strictly above all existing box coordinates.
  let allCoords : Finset ℝ :=
    Finset.univ.biUnion fun v : Fin n ↦
      (T.boxes v).biUnion fun b ↦ Finset.univ.image fun j : Fin d ↦ b.right j
  let M : ℝ := if hne : allCoords.Nonempty then allCoords.max' hne + 1 else 0
  have hM : ∀ v (b : Box d), b ∈ T.boxes v → ∀ j : Fin d, b.right j < M := by
    intro v b hb j
    have hmem : b.right j ∈ allCoords := by
      simp only [allCoords, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨v, b, hb, j, rfl⟩
    have hne : allCoords.Nonempty := ⟨_, hmem⟩
    have hle : b.right j ≤ allCoords.max' hne := Finset.le_max' allCoords _ hmem
    dsimp only [M]
    simp only [hne, ↓reduceDIte]
    linarith
  -- Step 2: pad each vertex's box set with disjoint dummy boxes to a tuple of `t` boxes.
  have hpad : ∀ v : Fin n, ∃ f : Fin t → Box d,
      (∀ p q : Fin t, p ≠ q → ¬ (f p).Intersects (f q)) ∧
      (∀ b : Box d, b ∈ T.boxes v → ∃ p : Fin t, f p = b) ∧
      (∀ p : Fin t, f p ∈ T.boxes v ∨
        ∃ k : ℕ, k = v.val * t + p.val ∧
          (∀ j : Fin d, (f p).left j = M + 2 * (k : ℝ) ∧
            (f p).right j = M + 2 * (k : ℝ) + 1)) := by
    intro v
    let e := (T.boxes v).equivFin
    let c := (T.boxes v).card
    have hc : c ≤ t := T.card_le v
    let f : Fin t → Box d := fun p ↦
      if hp : p.val < c then (e.symm ⟨p.val, hp⟩).val
      else
        let k := v.val * t + p.val
        ⟨fun _ ↦ M + 2 * (k : ℝ), fun _ ↦ M + 2 * (k : ℝ) + 1, fun _ ↦ by linarith⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro p q hpq
      dsimp only [f]
      split_ifs with hp hq
      · have hne : (e.symm ⟨p.val, hp⟩).val ≠ (e.symm ⟨q.val, hq⟩).val := by
          intro h
          have h1 : (⟨p.val, hp⟩ : Fin c) = ⟨q.val, hq⟩ :=
            e.symm.injective (Subtype.ext h)
          have h2 : p.val = q.val := congrArg (Fin.val : Fin c → ℕ) h1
          exact hpq (Fin.ext h2)
        exact T.pairwise_disjoint v (e.symm ⟨p.val, hp⟩).2 (e.symm ⟨q.val, hq⟩).2 hne
      · rw [Box.not_intersects_iff]
        refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        have hlt := hM v _ (e.symm ⟨p.val, hp⟩).2 ⟨0, by omega⟩
        have hnn : (0 : ℝ) ≤ 2 * ((v.val * t + q.val : ℕ) : ℝ) := by positivity
        linarith
      · rw [Box.not_intersects_iff]
        refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
        have hlt := hM v _ (e.symm ⟨q.val, by omega⟩).2 ⟨0, by omega⟩
        have hnn : (0 : ℝ) ≤ 2 * ((v.val * t + p.val : ℕ) : ℝ) := by positivity
        linarith
      · rw [Box.not_intersects_iff]
        refine ⟨⟨0, by omega⟩, ?_⟩
        have hne_k : v.val * t + p.val ≠ v.val * t + q.val := by omega
        rcases Nat.lt_or_gt_of_ne hne_k with hlt | hgt
        · left
          have : ((v.val * t + p.val : ℕ) : ℝ) + 1 ≤ ((v.val * t + q.val : ℕ) : ℝ) := by
            exact_mod_cast hlt
          linarith
        · right
          have : ((v.val * t + q.val : ℕ) : ℝ) + 1 ≤ ((v.val * t + p.val : ℕ) : ℝ) := by
            exact_mod_cast hgt
          linarith
    · intro b hb
      let p0 := e ⟨b, hb⟩
      refine ⟨⟨p0.val, lt_of_lt_of_le p0.isLt hc⟩, ?_⟩
      dsimp only [f]
      split_ifs with hp
      · exact congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)
      · exact (hp p0.isLt).elim
    · intro p
      dsimp only [f]
      split_ifs with hp
      · exact Or.inl (e.symm ⟨p.val, hp⟩).2
      · exact Or.inr ⟨v.val * t + p.val, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  choose B hB_disj hB_cov hB_mem using hpad
  -- Verify that `B` induces the exact same graph as `T`.
  have hB_graph : ∀ u v : Fin n, u ≠ v →
      ((∃ p q : Fin t, (B u p).Intersects (B v q)) ↔
        ∃ b₁ ∈ T.boxes u, ∃ b₂ ∈ T.boxes v, b₁.Intersects b₂) := by
    intro u v huv
    constructor
    · rintro ⟨p, q, hint⟩
      rcases hB_mem u p with hu | ⟨ku, hku, hbu⟩
      · rcases hB_mem v q with hv | ⟨kv, hkv, hbv⟩
        · exact ⟨B u p, hu, B v q, hv, hint⟩
        · exfalso
          have h1 := ((Box.intersects_iff).mp hint ⟨0, by omega⟩).2
          have hlt := hM u (B u p) hu ⟨0, by omega⟩
          have hl := (hbv ⟨0, by omega⟩).1
          have hnn : (0 : ℝ) ≤ 2 * (kv : ℝ) := by positivity
          linarith
      · exfalso
        rcases hB_mem v q with hv | ⟨kv, hkv, hbv⟩
        · have h1 := ((Box.intersects_iff).mp hint ⟨0, by omega⟩).1
          have hlt := hM v (B v q) hv ⟨0, by omega⟩
          have hl := (hbu ⟨0, by omega⟩).1
          have hnn : (0 : ℝ) ≤ 2 * (ku : ℝ) := by positivity
          linarith
        · have hne_k : ku ≠ kv := by
            intro heq
            have hidx : u.val * t + p.val = v.val * t + q.val := by omega
            have : (u, p) = (v, q) := epIdx_inj hidx
            exact huv (congrArg Prod.fst this)
          have h1 := (Box.intersects_iff).mp hint ⟨0, by omega⟩
          have hu0 := hbu ⟨0, by omega⟩
          have hv0 := hbv ⟨0, by omega⟩
          rcases Nat.lt_or_gt_of_ne hne_k with hlt | hgt
          · have : (ku : ℝ) + 1 ≤ (kv : ℝ) := by exact_mod_cast hlt
            linarith
          · have : (kv : ℝ) + 1 ≤ (ku : ℝ) := by exact_mod_cast hgt
            linarith
    · rintro ⟨b₁, hb₁, b₂, hb₂, hint⟩
      rcases hB_cov u b₁ hb₁ with ⟨p, rfl⟩
      rcases hB_cov v b₂ hb₂ with ⟨q, rfl⟩
      exact ⟨p, q, hint⟩
  -- Step 3: normalize endpoints to `Fin (2 * t * n)` via `epRank` on each axis.
  let l0 : Fin n → Fin t → Fin d → Fin (2 * t * n) :=
    fun v p j ↦ epRank (fun u q ↦ (B u q).left j) (fun u q ↦ (B u q).right j) (Sum.inl (v, p))
  let r0 : Fin n → Fin t → Fin d → Fin (2 * t * n) :=
    fun v p j ↦ epRank (fun u q ↦ (B u q).left j) (fun u q ↦ (B u q).right j) (Sum.inr (v, p))
  have hl0_lt_r0 : ∀ v p j, (l0 v p j).val < (r0 v p j).val := fun v p j ↦
    (epRank_inl_lt_inr_iff _ _ (v, p) (v, p)).2 ((B v p).le j)
  have hdist0 : ∀ j, Function.Injective
      (Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
        (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j)) := by
    intro j x y h
    apply epRank_injective (fun u q ↦ (B u q).left j) (fun u q ↦ (B u q).right j)
    cases x <;> cases y <;> exact h
  have hinter0 : ∀ u p v q j,
      ((l0 u p j).val ≤ (r0 v q j).val ∧ (l0 v q j).val ≤ (r0 u p j).val) ↔
        ((B u p).left j ≤ (B v q).right j ∧ (B v q).left j ≤ (B u p).right j) := by
    intro u p v q j
    have h1 : (l0 u p j).val ≤ (r0 v q j).val ↔ (l0 u p j).val < (r0 v q j).val := by
      refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
      have := hdist0 j (by simpa [l0, r0] using Fin.ext heq :
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j) (Sum.inl (u, p)) =
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j) (Sum.inr (v, q)))
      simp at this
    have h2 : (l0 v q j).val ≤ (r0 u p j).val ↔ (l0 v q j).val < (r0 u p j).val := by
      refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
      have := hdist0 j (by simpa [l0, r0] using Fin.ext heq :
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j) (Sum.inl (v, q)) =
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j) (Sum.inr (u, p)))
      simp at this
    rw [h1, h2, epRank_inl_lt_inr_iff, epRank_inl_lt_inr_iff]
  have hdisj0 : ∀ v p q, p ≠ q →
      ∃ j : Fin d, (r0 v p j).val < (l0 v q j).val ∨ (r0 v q j).val < (l0 v p j).val := by
    intro v p q hpq
    rcases (Box.not_intersects_iff).mp (hB_disj v p q hpq) with ⟨j, h | h⟩
    · exact ⟨j, Or.inl ((epRank_inr_lt_inl_iff _ _ (v, p) (v, q)).2 h)⟩
    · exact ⟨j, Or.inr ((epRank_inr_lt_inl_iff _ _ (v, q) (v, p)).2 h)⟩
  -- Step 4: sort each vertex's `t` boxes by axis-0 left endpoint, then sort vertices by box 0.
  let j0 : Fin d := ⟨0, by omega⟩
  have hboxPerm : ∀ v : Fin n, ∃ σ : Equiv.Perm (Fin t),
      StrictMono fun p : Fin t ↦ (l0 v (σ p) j0).val := by
    intro v
    have hinj : Function.Injective fun p : Fin t ↦ (l0 v p j0).val := by
      intro p q h
      have := hdist0 j0 (by simpa using Fin.ext h :
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j0)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j0) (Sum.inl (v, p)) =
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j0)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j0) (Sum.inl (v, q)))
      simpa using this
    let S := Finset.univ.image fun p : Fin t ↦ (l0 v p j0).val
    have hcard : S.card = t := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let o := S.orderIsoOfFin hcard
    have hmem : ∀ p : Fin t, ∃ q : Fin t, (l0 v q j0).val = (o p).val := by
      intro p
      have hm := (o p).2
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hm
      exact hm
    choose f hf using hmem
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ h
      have h1 : (o p₁).val = (o p₂).val := by rw [← hf p₁, ← hf p₂, h]
      exact o.injective (Subtype.ext h1)
    let σ : Equiv.Perm (Fin t) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, fun p₁ p₂ hp ↦ ?_⟩
    change (l0 v (f p₁) j0).val < (l0 v (f p₂) j0).val
    rw [hf p₁, hf p₂]
    exact o.strictMono hp
  choose σ hσ using hboxPerm
  let p0 : Fin t := ⟨0, by omega⟩
  have hvPerm : ∃ τ : Equiv.Perm (Fin n),
      StrictMono fun v : Fin n ↦ (l0 (τ v) (σ (τ v) p0) j0).val := by
    have hinj : Function.Injective fun v : Fin n ↦ (l0 v (σ v p0) j0).val := by
      intro u v h
      have := hdist0 j0 (by simpa using Fin.ext h :
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j0)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j0) (Sum.inl (u, σ u p0)) =
        Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j0)
          (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j0) (Sum.inl (v, σ v p0)))
      simpa using congrArg Prod.fst (Sum.inl.inj this)
    let S := Finset.univ.image fun v : Fin n ↦ (l0 v (σ v p0) j0).val
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let o := S.orderIsoOfFin hcard
    have hmem : ∀ v : Fin n, ∃ u : Fin n, (l0 u (σ u p0) j0).val = (o v).val := by
      intro v
      have hm := (o v).2
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hm
      exact hm
    choose g hg using hmem
    have hg_inj : Function.Injective g := by
      intro u₁ u₂ h
      have h1 : (o u₁).val = (o u₂).val := by rw [← hg u₁, ← hg u₂, h]
      exact o.injective (Subtype.ext h1)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨τ, fun u₁ u₂ hu ↦ ?_⟩
    change (l0 (g u₁) (σ (g u₁) p0) j0).val < (l0 (g u₂) (σ (g u₂) p0) j0).val
    rw [hg u₁, hg u₂]
    exact o.strictMono hu
  rcases hvPerm with ⟨τ, hτ⟩
  -- Build the final `IntTDRep`.
  let R : IntTDRep n t d :=
    { left := fun v p j ↦ l0 (τ v) (σ (τ v) p) j
      right := fun v p j ↦ r0 (τ v) (σ (τ v) p) j
      lt_right := fun v p j ↦ hl0_lt_r0 (τ v) (σ (τ v) p) j
      endpoints_distinct := fun j x y h ↦ by
        have h' := hdist0 j (by
          cases x <;> cases y <;> simpa using h :
            Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
              (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j)
              (Sum.map (fun vp ↦ (τ vp.1, σ (τ vp.1) vp.2))
                (fun vp ↦ (τ vp.1, σ (τ vp.1) vp.2)) x) =
            Sum.elim (fun vp : Fin n × Fin t ↦ l0 vp.1 vp.2 j)
              (fun vp : Fin n × Fin t ↦ r0 vp.1 vp.2 j)
              (Sum.map (fun vp ↦ (τ vp.1, σ (τ vp.1) vp.2))
                (fun vp ↦ (τ vp.1, σ (τ vp.1) vp.2)) y))
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            have hab := Sum.inl.inj h'
            have h1 : a.1 = b.1 := τ.injective (congrArg Prod.fst hab)
            have h2 : a.2 = b.2 := (σ (τ a.1)).injective (by
              have h2' := congrArg Prod.snd hab
              dsimp only at h2'
              rwa [← h1] at h2')
            exact congrArg Sum.inl (Prod.ext h1 h2)
          | inr b => simp at h'
        | inr a =>
          cases y with
          | inl b => simp at h'
          | inr b =>
            have hab := Sum.inr.inj h'
            have h1 : a.1 = b.1 := τ.injective (congrArg Prod.fst hab)
            have h2 : a.2 = b.2 := (σ (τ a.1)).injective (by
              have h2' := congrArg Prod.snd hab
              dsimp only at h2'
              rwa [← h1] at h2')
            exact congrArg Sum.inr (Prod.ext h1 h2)
      pairwise_disjoint := fun v p q hpq ↦
        hdisj0 (τ v) (σ (τ v) p) (σ (τ v) q) fun heq ↦ hpq ((σ (τ v)).injective heq)
      first_left_strictMono := fun _ _ ↦ hτ }
  refine ⟨R, ⟨⟨τ.symm, ?_⟩⟩, ?_⟩
  · intro u v
    rw [IntTDRep.toGraph_adj, TDRep.toGraph_adj]
    constructor
    · rintro ⟨hne, p, q, hint⟩
      have huv : u ≠ v := fun h ↦ hne (h ▸ rfl)
      refine ⟨huv, (hB_graph u v huv).mp ⟨σ u p, σ v q, ?_⟩⟩
      rw [Box.intersects_iff]
      intro j
      have hj := hint j
      dsimp only [IntTDRep.axisIntersects, R] at hj
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hj
      exact (hinter0 u (σ u p) v (σ v q) j).mp hj
    · rintro ⟨huv, hb⟩
      have hne : τ.symm u ≠ τ.symm v := τ.symm.injective.ne huv
      rcases (hB_graph u v huv).mpr hb with ⟨p, q, hint⟩
      refine ⟨hne, (σ u).symm p, (σ v).symm q, fun j ↦ ?_⟩
      dsimp only [IntTDRep.axisIntersects, R]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (hinter0 u p v q j).mpr ((Box.intersects_iff).mp hint j)
  · intro hdt
    rcases hdt with rfl | rfl
    · intro v p q hpq
      rcases R.pairwise_disjoint v p q (ne_of_lt hpq) with ⟨j, h | h⟩
      · have hj : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rwa [hj] at h
      · have hj : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rw [hj] at h
        have hmono : (R.left v p ⟨0, by omega⟩).val < (R.left v q ⟨0, by omega⟩).val :=
          hσ (τ v) hpq
        have hlt := R.lt_right v q ⟨0, by omega⟩
        omega
    · exact R.isAxis1Separated_of_t_eq_one (by omega)

end Normalization

/-! ### Counterexample to WLOG Assumption (ii) (`main.tex:335`) for $d \ge 2, t \ge 2$ -/

/-- Explicit $2,2$-intersection representation on $2$ vertices whose boxes per vertex are pairwise
disjoint in $\mathbb{R}^2$ (separated along axis 2) yet overlap on axis 1, proving that
condition (ii) of `main.tex:335` ($r^u_{p,1} < l^u_{q,1}$ for $p < q$) is not automatically
satisfied by arbitrary input $t,d$-representations when $t \ge 2$ and $d \ge 2$. -/
def nonAxis1SeparatedRep : IntTDRep 2 2 2 where
  left v p j :=
    match v.val, p.val, j.val with
    | 0, 0, 0 => ⟨0, by omega⟩
    | 0, 1, 0 => ⟨1, by omega⟩
    | 1, 0, 0 => ⟨2, by omega⟩
    | 1, 1, 0 => ⟨4, by omega⟩
    | 0, 0, 1 => ⟨0, by omega⟩
    | 0, 1, 1 => ⟨4, by omega⟩
    | 1, 0, 1 => ⟨5, by omega⟩
    | _, _, _ => ⟨2, by omega⟩
  right v p j :=
    match v.val, p.val, j.val with
    | 0, 0, 0 => ⟨7, by omega⟩
    | 0, 1, 0 => ⟨6, by omega⟩
    | 1, 0, 0 => ⟨3, by omega⟩
    | 1, 1, 0 => ⟨5, by omega⟩
    | 0, 0, 1 => ⟨1, by omega⟩
    | 0, 1, 1 => ⟨7, by omega⟩
    | 1, 0, 1 => ⟨6, by omega⟩
    | _, _, _ => ⟨3, by omega⟩
  lt_right v p j := by
    fin_cases v <;> fin_cases p <;> fin_cases j <;> decide
  endpoints_distinct j := by
    fin_cases j
    · decide
    · decide
  pairwise_disjoint v p q hpq := by
    fin_cases v <;> fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide
  first_left_strictMono hd ht := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- `nonAxis1SeparatedRep` fails `IsAxis1Separated` (`main.tex:335` condition (ii)). -/
theorem exists_intTDRep_not_axis1Separated :
    ∃ R : IntTDRep 2 2 2, ¬ R.IsAxis1Separated (by omega) := by
  refine ⟨nonAxis1SeparatedRep, fun h ↦ ?_⟩
  have := h 0 0 1 (by decide)
  norm_num [nonAxis1SeparatedRep] at this

end Papers.arxiv_2311_02427

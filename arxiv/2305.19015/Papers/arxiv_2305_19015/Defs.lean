module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dani Dorfman, Haim Kaplan, Robert E.
   Tarjan, Uri Zwick, "Optimal energetic paths for electric cars", arXiv:2305.19015,
   https://arxiv.org/abs/2305.19015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Optimal Energetic Paths: Core Definitions and Path Cost Formula

This file introduces the weighted directed graph model, battery traversal semantics,
the clamped addition operator `x ⊕_B y = [x + y]_0^B`, the energetic cost `d_B(P)` of
a directed walk, minimum energetic costs `δ_B(s, t)`, negative-cycle predicates, valid
potentials, and minimum energetic path trees from Sections 1–2 of
*Optimal energetic paths for electric cars* (`arXiv:2305.19015`).

## Main definitions

* `Papers.arxiv_2305_19015.WeightedDigraph`: a directed graph `G = (V, A, c)` built on
  `Digraph V` with real arc costs `c : V → V → ℝ`, together with its reversal `G.reverse`.
* `Papers.arxiv_2305_19015.clamp` and `Papers.arxiv_2305_19015.eAdd`: the clamping
  operator `[z]_0^B` and energetic addition `x ⊕_B y = [x + y]_0^B` on `WithTop ℝ`.
* `Papers.arxiv_2305_19015.traverseCharge`: operational battery charge evolution along
  a directed walk starting from an initial charge `b ∈ [0, B]`.
* `Papers.arxiv_2305_19015.pathEnergeticCostFrom` and
  `Papers.arxiv_2305_19015.pathEnergeticCost`: the energetic costs `d_{B,b}(P)` and
  `d_B(P)` of a directed walk (Definition 2.1, `main.tex:200-203`).
* `Papers.arxiv_2305_19015.energeticCostFrom` and
  `Papers.arxiv_2305_19015.energeticCost`: the minimum energetic costs `δ_{B,b}(s, t)`
  and `δ_B(s, t)` (Definition 2.3, `main.tex:230-234`).
* `Papers.arxiv_2305_19015.HasNoNegativeCycles`,
  `Papers.arxiv_2305_19015.HasNoTraversableNegativeCycles`,
  `Papers.arxiv_2305_19015.IsValidPotential`, and
  `Papers.arxiv_2305_19015.IsMinEnergeticTree`.

## Main results

* `Papers.arxiv_2305_19015.add_le_eAdd`, `Papers.arxiv_2305_19015.eAdd_comm`,
  `Papers.arxiv_2305_19015.eAdd_mono`, `Papers.arxiv_2305_19015.eAdd_anti_capacity`:
  fundamental algebraic and order properties of `⊕_B`.
* `Papers.arxiv_2305_19015.eAdd_not_assoc_of_pos`,
  `Papers.arxiv_2305_19015.eAdd_not_assoc_neg_example`: non-associativity witnesses
  from Section 2 (`main.tex:211`).
* `Papers.arxiv_2305_19015.pathEnergeticCost_nil`,
  `Papers.arxiv_2305_19015.pathEnergeticCost_cons`,
  `Papers.arxiv_2305_19015.pathEnergeticCost_eq_foldl`: Lemma 2.2 (`main.tex:213-219`). -/

public section

namespace Papers.arxiv_2305_19015

universe u

/-! ### Weighted directed graphs and walks -/

/-- A weighted directed graph `G = (V, A, c)` with underlying `Digraph V` and real arc
costs `c : V → V → ℝ`. Only values `cost u v` on arcs `G.Adj u v` affect graph paths. -/
@[ext]
structure WeightedDigraph (V : Type u) where
  /-- The underlying directed graph `(V, A)`. -/
  toDigraph : Digraph V
  /-- The energy cost `c(uv)` of each arc `uv`. -/
  cost : V → V → ℝ

attribute [nolint defsWithUnderscore] WeightedDigraph.toDigraph WeightedDigraph.cost

namespace WeightedDigraph

variable {V : Type u} (G : WeightedDigraph V)

/-- Adjacency predicate `uv ∈ A` of a weighted directed graph. -/
@[nolint defsWithUnderscore]
abbrev Adj (u v : V) : Prop := G.toDigraph.Adj u v

/-- The reversed weighted directed graph `G←`, obtained by reversing all arcs while
retaining their costs (`main.tex:414`). -/
@[expose, nolint defsWithUnderscore] def reverse : WeightedDigraph V where
  toDigraph := G.toDigraph.reverse
  cost u v := G.cost v u

@[nolint defsWithUnderscore]
instance instDecidableRelReverseAdj [DecidableRel G.Adj] :
    DecidableRel G.reverse.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj v u))

@[simp]
theorem reverse_adj {u v : V} : G.reverse.Adj u v ↔ G.Adj v u := Iff.rfl

@[simp]
theorem reverse_cost (u v : V) : G.reverse.cost u v = G.cost v u := rfl

@[simp]
theorem reverse_reverse : G.reverse.reverse = G := rfl

/-- The finite set of directed arcs `A ⊆ V × V` of a finite weighted digraph. -/
@[nolint defsWithUnderscore]
def arcs [Fintype V] [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.Adj e.1 e.2

theorem mem_arcs [Fintype V] [DecidableRel G.Adj] {u v : V} :
    (u, v) ∈ G.arcs ↔ G.Adj u v := by
  simp [arcs]

/-- The number of arcs `m = |A|` of a finite weighted digraph. -/
@[nolint defsWithUnderscore]
def arcCount [Fintype V] [DecidableRel G.Adj] : ℕ := G.arcs.card

/-- The arc count equals the sum of out-degrees over all vertices. -/
theorem arcCount_eq_sum_outDegree [Fintype V] [DecidableRel G.Adj] :
    G.arcCount = ∑ u : V, (Finset.univ.filter fun v ↦ G.Adj u v).card := by
  unfold arcCount arcs
  simp only [Finset.card_filter, Fintype.sum_prod_type]

theorem arcCount_reverse [Fintype V] [DecidableRel G.Adj] :
    G.reverse.arcCount = G.arcCount := by
  unfold arcCount arcs
  refine Finset.card_bij (fun (e : V × V) _ ↦ (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_adj] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    cases e₁; cases e₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro e he
    refine ⟨(e.2, e.1), ?_, by cases e; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_adj] at he ⊢
    exact he

/-- Vertex wrapper equipping `V` with the `Quiver` instance of arcs of `G`. -/
@[expose, nolint defsWithUnderscore] def Vertex (_G : WeightedDigraph V) : Type u := V

@[nolint defsWithUnderscore]
instance instQuiverVertex (G : WeightedDigraph V) : Quiver (Vertex G) where
  Hom u v := PLift (G.Adj u v)

/-- Directed walks (called directed paths in the paper) from `u` to `v` in `G`. -/
@[nolint defsWithUnderscore]
abbrev Walk (u v : V) : Type u := Quiver.Path (V := Vertex G) u v

/-- The empty walk at vertex `u`. -/
@[expose, nolint defsWithUnderscore] def Walk.nil {G : WeightedDigraph V} {u : V} : G.Walk u u :=
  Quiver.Path.nil (V := Vertex G)

/-- Extend a walk `p : G.Walk u v` by an arc `h : G.Adj v w`. -/
@[expose, nolint defsWithUnderscore]
def Walk.snoc {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    G.Walk u w :=
  Quiver.Path.cons (V := Vertex G) p ⟨h⟩

/-- Concatenate two walks `p : G.Walk u v` and `q : G.Walk v w`. -/
@[expose, nolint defsWithUnderscore]
def Walk.append {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    G.Walk u w :=
  Quiver.Path.comp (V := Vertex G) p q

/-- A single-arc walk from `u` to `v`. -/
@[expose, nolint defsWithUnderscore]
def Walk.single {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) : G.Walk u v :=
  Walk.snoc Walk.nil h

/-- Prepend an arc `h : G.Adj u v` to a walk `p : G.Walk v w`. -/
@[expose, nolint defsWithUnderscore]
def Walk.prepend {G : WeightedDigraph V} {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    G.Walk u w :=
  Walk.append (Walk.single h) p

/-- The list of vertices visited by a walk `p` in order. -/
@[nolint defsWithUnderscore]
def Walk.support {G : WeightedDigraph V} {u v : V} (p : G.Walk u v) : List V :=
  Quiver.Path.vertices (V := Vertex G) p

/-- A walk is simple if it visits no vertex more than once. -/
@[nolint defsWithUnderscore]
def Walk.IsSimple {G : WeightedDigraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.support.Nodup

/-- The list of arc costs `[c₁, ..., c_k]` along a walk in traversal order. -/
@[nolint defsWithUnderscore]
def Walk.arcCosts {G : WeightedDigraph V} {u : V} : ∀ {v : V}, G.Walk u v → List ℝ
  | _, .nil => []
  | _, .cons (b := b) (c := c) p _ => Walk.arcCosts p ++ [G.cost b c]

/-- The standard additive weight `∑ c(u_{i-1} u_i)` of a walk in `G`. -/
@[nolint defsWithUnderscore]
def walkWeight {G : WeightedDigraph V} {u v : V} (p : G.Walk u v) : ℝ :=
  Quiver.Path.addWeight (V := Vertex G) (fun {i j} _ ↦ G.cost i j) p

/-- Reverse a walk `p : G.Walk u v` to obtain a walk `p.reverse : G.reverse.Walk v u`. -/
@[nolint defsWithUnderscore]
def Walk.reverse {G : WeightedDigraph V} {u : V} : ∀ {v : V}, G.Walk u v → G.reverse.Walk v u
  | _, .nil => Walk.nil
  | _, .cons p e => Walk.prepend (G := G.reverse) e.down (Walk.reverse p)

section WalkAPI

variable {G}

/-- Right-extension induction principle for walks in `G`. -/
theorem Walk.induction {u : V} {motive : ∀ v : V, G.Walk u v → Prop}
    (nil : motive u Walk.nil)
    (snoc : ∀ {v w : V} (p : G.Walk u v) (h : G.Adj v w), motive v p → motive w (p.snoc h))
    {v : V} (p : G.Walk u v) : motive v p := by
  induction p with
  | nil => exact nil
  | cons p e ih => exact snoc p e.down ih

/-- Equivalence between `Walk.single` and extending the empty walk by one arc. -/
theorem Walk.single_eq_snoc {u v : V} (h : G.Adj u v) :
    Walk.single h = Walk.nil.snoc h := by
  rfl

/-- Characterization of simple walks via duplicate-free vertex supports. -/
theorem Walk.isSimple_iff {u v : V} (p : G.Walk u v) :
    p.IsSimple ↔ p.support.Nodup := by
  rfl

/-- Characterization of `Walk.prepend` via `Walk.append` and `Walk.single`. -/
theorem Walk.prepend_eq_append {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    Walk.prepend h p = Walk.append (Walk.single h) p := by
  rfl

@[simp]
theorem Walk.length_nil {u : V} : (Walk.nil (G := G) (u := u)).length = 0 := by
  rfl

@[simp]
theorem Walk.length_snoc {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.snoc h).length = p.length + 1 := by
  rfl

@[simp]
theorem Walk.length_single {u v : V} (h : G.Adj u v) : (Walk.single h).length = 1 := by
  rfl

@[simp]
theorem Walk.append_nil {u v : V} (p : G.Walk u v) : Walk.append p Walk.nil = p := by
  rfl

@[simp]
theorem Walk.nil_append {u v : V} (p : G.Walk u v) : Walk.append Walk.nil p = p :=
  Quiver.Path.nil_comp (V := Vertex G) p

@[simp]
theorem Walk.append_snoc {u v w x : V} (p : G.Walk u v) (q : G.Walk v w) (h : G.Adj w x) :
    Walk.append p (q.snoc h) = (Walk.append p q).snoc h := by
  rfl

@[simp]
theorem Walk.append_assoc {u v w x : V} (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w x) :
    Walk.append (Walk.append p q) r = Walk.append p (Walk.append q r) :=
  Quiver.Path.comp_assoc (V := Vertex G) p q r

@[simp]
theorem Walk.length_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (Walk.append p q).length = p.length + q.length :=
  Quiver.Path.length_comp (V := Vertex G) p q

@[simp]
theorem Walk.length_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.prepend h p).length = p.length + 1 := by
  unfold Walk.prepend
  rw [Walk.length_append, Walk.length_single, Nat.add_comm]

@[simp]
theorem Walk.support_nil {u : V} :
    Walk.support (Walk.nil : G.Walk u u) = [u] := by
  rfl

@[simp]
theorem Walk.support_snoc {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.snoc h).support = p.support.concat w := by
  rfl

/-- The empty walk is simple. -/
theorem Walk.isSimple_nil {u : V} : (Walk.nil : G.Walk u u).IsSimple := by
  rw [Walk.isSimple_iff, Walk.support_nil]
  exact List.nodup_singleton u

/-- Extending a simple walk to an unvisited vertex yields a simple walk. -/
theorem Walk.isSimple_snoc_of_not_mem {u v w : V} {p : G.Walk u v} (hp : p.IsSimple)
    (hw : w ∉ p.support) (h : G.Adj v w) : (p.snoc h).IsSimple := by
  rw [Walk.isSimple_iff, Walk.support_snoc]
  exact hp.concat hw

theorem Walk.support_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Walk.support (Walk.append p q) = p.support.dropLast ++ q.support :=
  Quiver.Path.vertices_comp (V := Vertex G) p q

/-- Dropping the last element of `p.support` and re-appending the endpoint recovers `p.support`. -/
@[simp]
theorem Walk.dropLast_support_append {u v : V} (p : G.Walk u v) :
    p.support.dropLast ++ [v] = p.support :=
  Quiver.Path.dropLast_append_end_eq (V := Vertex G) p

@[simp]
theorem Walk.length_support {u v : V} (p : G.Walk u v) :
    p.support.length = p.length + 1 :=
  Quiver.Path.vertices_length (V := Vertex G) p

theorem Walk.start_mem_support {u v : V} (p : G.Walk u v) : u ∈ p.support :=
  Quiver.Path.start_mem_vertices (V := Vertex G) p

theorem Walk.end_mem_support {u v : V} (p : G.Walk u v) : v ∈ p.support := by
  rw [← Walk.dropLast_support_append p]
  exact List.mem_append_right _ (List.mem_singleton_self v)

theorem Walk.exists_eq_append_of_mem_support {u v x : V} (p : G.Walk u v) (hx : x ∈ p.support) :
    ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v), p = Walk.append p₁ p₂ :=
  Quiver.Path.exists_eq_comp_of_mem_vertices (V := Vertex G) p hx

theorem Walk.length_lt_card_of_isSimple [Fintype V] {u v : V} (p : G.Walk u v)
    (hp : p.IsSimple) : p.length < Fintype.card V := by
  have hcard : p.support.length ≤ Fintype.card V := hp.length_le_card
  rw [Walk.length_support] at hcard
  omega

@[simp]
theorem Walk.arcCosts_nil {u : V} :
    Walk.arcCosts (Walk.nil : G.Walk u u) = [] := by
  rfl

@[simp]
theorem Walk.arcCosts_snoc {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.snoc h).arcCosts = p.arcCosts ++ [G.cost v w] := by
  rfl

@[simp]
theorem Walk.arcCosts_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Walk.arcCosts (Walk.append p q) = p.arcCosts ++ q.arcCosts := by
  induction q using Walk.induction with
  | nil =>
    rw [Walk.append_nil, Walk.arcCosts_nil, List.append_nil]
  | snoc q h ih =>
    rw [Walk.append_snoc, Walk.arcCosts_snoc, Walk.arcCosts_snoc, ih, List.append_assoc]

@[simp]
theorem Walk.arcCosts_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.prepend h p).arcCosts = G.cost u v :: p.arcCosts := by
  unfold Walk.prepend Walk.single
  rw [Walk.arcCosts_append, Walk.arcCosts_snoc, Walk.arcCosts_nil]
  rfl

@[simp]
theorem walkWeight_nil {u : V} :
    walkWeight (Walk.nil : G.Walk u u) = 0 :=
  Quiver.Path.addWeight_nil (V := Vertex G) _ _

@[simp]
theorem walkWeight_snoc {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    walkWeight (p.snoc h) = walkWeight p + G.cost v w :=
  Quiver.Path.addWeight_cons (V := Vertex G) _ _ _

@[simp]
theorem walkWeight_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkWeight (Walk.append p q) = walkWeight p + walkWeight q :=
  Quiver.Path.addWeight_comp (V := Vertex G) _ p q

@[simp]
theorem walkWeight_single {u v : V} (h : G.Adj u v) :
    walkWeight (Walk.single h) = G.cost u v := by
  unfold Walk.single
  rw [walkWeight_snoc, walkWeight_nil, zero_add]

@[simp]
theorem walkWeight_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkWeight (Walk.prepend h p) = G.cost u v + walkWeight p := by
  unfold Walk.prepend
  rw [walkWeight_append, walkWeight_single]

theorem walkWeight_eq_sum_arcCosts {u v : V} (p : G.Walk u v) :
    walkWeight p = p.arcCosts.sum := by
  induction p using Walk.induction with
  | nil => simp
  | snoc p h ih => simp [ih]

@[simp]
theorem Walk.reverse_nil {u : V} :
    Walk.reverse (Walk.nil : G.Walk u u) = Walk.nil := by
  rfl

@[simp]
theorem Walk.reverse_snoc {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.snoc h).reverse = Walk.prepend (G := G.reverse) h p.reverse := by
  rfl

@[simp]
theorem Walk.reverse_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Walk.reverse (Walk.append p q) = Walk.append (G := G.reverse) q.reverse p.reverse := by
  induction q using Walk.induction with
  | nil =>
    rw [Walk.append_nil, Walk.reverse_nil, Walk.nil_append]
  | snoc q h ih =>
    rw [Walk.append_snoc, Walk.reverse_snoc, Walk.reverse_snoc, ih]
    unfold Walk.prepend
    rw [Walk.append_assoc]

@[simp]
theorem Walk.reverse_prepend {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.prepend h p).reverse = p.reverse.snoc (G := G.reverse) h := by
  unfold Walk.prepend Walk.single
  rw [Walk.reverse_append, Walk.reverse_snoc, Walk.reverse_nil]
  rfl

@[simp]
theorem Walk.reverse_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.reverse = p := by
  induction p using Walk.induction with
  | nil => rfl
  | snoc p h ih =>
    rw [Walk.reverse_snoc, Walk.reverse_prepend (G := G.reverse) h p.reverse, ih]
    rfl

@[simp]
theorem Walk.arcCosts_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.arcCosts = p.arcCosts.reverse := by
  induction p using Walk.induction with
  | nil => rfl
  | snoc p h ih =>
    rw [Walk.reverse_snoc, Walk.arcCosts_prepend (G := G.reverse) h p.reverse,
      Walk.arcCosts_snoc, ih, List.reverse_append]
    rfl

@[simp]
theorem walkWeight_reverse {u v : V} (p : G.Walk u v) :
    walkWeight p.reverse = walkWeight p := by
  rw [walkWeight_eq_sum_arcCosts, walkWeight_eq_sum_arcCosts, Walk.arcCosts_reverse,
    List.sum_reverse]

/-- Left-extension induction principle for walks in `G`, decomposing a nonempty walk into
its first arc and remaining suffix (matching Lemma 5.1, `main.tex:416-423`). -/
theorem Walk.inductionLeft {w : V} {motive : ∀ u : V, G.Walk u w → Prop}
    (nil : motive w Walk.nil)
    (prepend : ∀ {u v : V} (h : G.Adj u v) (p : G.Walk v w), motive v p →
      motive u (Walk.prepend h p))
    {u : V} (p : G.Walk u w) : motive u p := by
  have hrev : ∀ {u' : V} (q : G.reverse.Walk w u'), motive u' q.reverse := by
    intro u' q
    induction q using Walk.induction with
    | nil => exact nil
    | snoc q h ih =>
      rw [Walk.reverse_snoc (G := G.reverse)]
      exact prepend h q.reverse ih
  simpa only [Walk.reverse_reverse] using hrev p.reverse

end WalkAPI

end WeightedDigraph

/-! ### Clamping and energetic addition `⊕_B` -/

/-- The battery clamping operator `[z]_0^B` on `WithTop ℝ` (`main.tex:205-210`):
values `< 0` clamp to `0`, values in `[0, B]` are unchanged, and values `> B` (or `⊤`)
become `⊤` (`∞`). -/
@[nolint defsWithUnderscore]
noncomputable def clamp (B : ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (z : ℝ) => if z < 0 then (0 : ℝ) else if z ≤ B then (z : ℝ) else ⊤

/-- The energetic addition operator `x ⊕_B y = [x + y]_0^B` on `WithTop ℝ`
(`main.tex:205-211`). -/
@[nolint defsWithUnderscore]
noncomputable def eAdd (B : ℝ) (x y : WithTop ℝ) : WithTop ℝ :=
  clamp B (x + y)

@[simp]
theorem clamp_top (B : ℝ) : clamp B ⊤ = ⊤ := by
  rfl

theorem clamp_coe (B z : ℝ) :
    clamp B (z : ℝ) =
      if z < 0 then ((0 : ℝ) : WithTop ℝ)
      else if z ≤ B then (z : WithTop ℝ)
      else (⊤ : WithTop ℝ) := by
  rfl

theorem clamp_coe_of_neg {B z : ℝ} (hz : z < 0) : clamp B (z : ℝ) = (0 : ℝ) := by
  simp [clamp_coe, hz]

theorem clamp_coe_of_mem_Icc {B z : ℝ} (h0 : 0 ≤ z) (hB : z ≤ B) :
    clamp B (z : ℝ) = (z : ℝ) := by
  simp [clamp_coe, not_lt.mpr h0, hB]

theorem clamp_coe_of_gt {B z : ℝ} (hB0 : 0 ≤ B) (hB : B < z) :
    clamp B (z : ℝ) = ⊤ := by
  have h0 : ¬ z < 0 := by linarith
  simp [clamp_coe, h0, not_le.mpr hB]

theorem le_clamp {B : ℝ} (x : WithTop ℝ) : x ≤ clamp B x := by
  cases x with
  | top => exact le_rfl
  | coe z =>
    rw [clamp_coe]
    split_ifs with h1 h2
    · exact WithTop.coe_le_coe.mpr h1.le
    · exact le_rfl
    · exact le_top

theorem zero_le_clamp {B : ℝ} (x : WithTop ℝ) : (0 : WithTop ℝ) ≤ clamp B x := by
  cases x with
  | top => exact le_top
  | coe z =>
    rw [clamp_coe]
    split_ifs with h1 h2
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr (not_lt.mp h1)
    · exact le_top

@[gcongr]
theorem clamp_mono {B : ℝ} {x y : WithTop ℝ} (hxy : x ≤ y) : clamp B x ≤ clamp B y := by
  cases x with
  | top =>
    have hy : y = ⊤ := top_unique hxy
    subst hy; exact le_rfl
  | coe a =>
    cases y with
    | top => exact le_top
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp hxy
      rw [clamp_coe, clamp_coe]
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact le_rfl
      · exact WithTop.coe_le_coe.mpr (not_lt.mp h2)
      · exact le_top
      · exfalso; linarith
      · exact WithTop.coe_le_coe.mpr hab
      · exact le_top
      · exfalso; linarith
      · exfalso; linarith
      · exact le_rfl

theorem clamp_anti_capacity {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (x : WithTop ℝ) :
    clamp B₂ x ≤ clamp B₁ x := by
  cases x with
  | top => exact le_rfl
  | coe z =>
    rw [clamp_coe, clamp_coe]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact le_rfl
    · exact le_top
    · exfalso; linarith
    · exact le_rfl

theorem clamp_le_capacity_of_ne_top {B : ℝ} (hB : 0 ≤ B) {x : WithTop ℝ}
    (hx : clamp B x ≠ ⊤) : clamp B x ≤ (B : ℝ) := by
  cases x with
  | top => exact absurd rfl hx
  | coe z =>
    rw [clamp_coe] at hx ⊢
    split_ifs at hx ⊢ with h1 h2
    · exact WithTop.coe_le_coe.mpr hB
    · exact WithTop.coe_le_coe.mpr h2
    · exact absurd rfl hx

/-- For every `x, y : WithTop ℝ`, `x + y ≤ x ⊕_B y` (`main.tex:211, 255`). -/
theorem add_le_eAdd (B : ℝ) (x y : WithTop ℝ) : x + y ≤ eAdd B x y :=
  le_clamp (x + y)

theorem eAdd_comm (B : ℝ) (x y : WithTop ℝ) : eAdd B x y = eAdd B y x := by
  simp only [eAdd, add_comm]

@[simp]
theorem eAdd_top_left (B : ℝ) (y : WithTop ℝ) : eAdd B ⊤ y = ⊤ := by
  simp [eAdd]

@[simp]
theorem eAdd_top_right (B : ℝ) (x : WithTop ℝ) : eAdd B x ⊤ = ⊤ := by
  simp [eAdd]

theorem zero_le_eAdd (B : ℝ) (x y : WithTop ℝ) : (0 : WithTop ℝ) ≤ eAdd B x y :=
  zero_le_clamp (x + y)

@[gcongr]
theorem eAdd_mono {B : ℝ} {x₁ x₂ y₁ y₂ : WithTop ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    eAdd B x₁ y₁ ≤ eAdd B x₂ y₂ :=
  clamp_mono (add_le_add hx hy)

theorem eAdd_anti_capacity {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (x y : WithTop ℝ) :
    eAdd B₂ x y ≤ eAdd B₁ x y :=
  clamp_anti_capacity hB (x + y)

theorem eAdd_le_capacity_of_ne_top {B : ℝ} (hB : 0 ≤ B) {x y : WithTop ℝ}
    (h : eAdd B x y ≠ ⊤) : eAdd B x y ≤ (B : ℝ) :=
  clamp_le_capacity_of_ne_top hB h

theorem eAdd_coe_coe (B x y : ℝ) : eAdd B (x : ℝ) (y : ℝ) = clamp B ((x + y : ℝ) : WithTop ℝ) := by
  simp [eAdd, ← WithTop.coe_add]

/-- Energetic addition with `0 : WithTop ℝ` on the left equals `clamp B`. -/
theorem eAdd_zero_coe (B x : ℝ) : eAdd B (0 : WithTop ℝ) (x : ℝ) = clamp B (x : ℝ) := by
  change eAdd B ((0 : ℝ) : WithTop ℝ) (x : WithTop ℝ) = _
  rw [eAdd_coe_coe, zero_add]

/-- First non-associativity witness from Section 2 (`main.tex:211`): for any `B > 0`,
`B ⊕_B (B ⊕_B (-B)) = B ≠ ⊤ = (B ⊕_B B) ⊕_B (-B)`. -/
theorem eAdd_not_assoc_of_pos {B : ℝ} (hB : 0 < B) :
    eAdd B (B : ℝ) (eAdd B (B : ℝ) ((-B : ℝ) : WithTop ℝ)) ≠
      eAdd B (eAdd B (B : ℝ) (B : ℝ)) ((-B : ℝ) : WithTop ℝ) := by
  have h1 : eAdd B (B : ℝ) ((-B : ℝ) : WithTop ℝ) = (0 : ℝ) := by
    rw [eAdd_coe_coe, add_neg_cancel]
    exact clamp_coe_of_mem_Icc le_rfl hB.le
  have h2 : eAdd B (B : ℝ) (0 : ℝ) = (B : ℝ) := by
    rw [eAdd_coe_coe, add_zero]
    exact clamp_coe_of_mem_Icc hB.le le_rfl
  have h3 : eAdd B (B : ℝ) (B : ℝ) = ⊤ := by
    rw [eAdd_coe_coe]
    exact clamp_coe_of_gt hB.le (by linarith)
  rw [h1, h2, h3, eAdd_top_left]
  exact WithTop.coe_ne_top

/-- Second non-associativity witness from Section 2 (`main.tex:211`): for any `B ≥ 2`,
`((-1) ⊕_B (-2)) ⊕_B 2 = 2 ≠ 0 = (-1) ⊕_B ((-2) ⊕_B 2)`. -/
theorem eAdd_not_assoc_neg_example {B : ℝ} (hB : 2 ≤ B) :
    eAdd B (eAdd B ((-1 : ℝ) : WithTop ℝ) ((-2 : ℝ) : WithTop ℝ)) (2 : ℝ) ≠
      eAdd B ((-1 : ℝ) : WithTop ℝ) (eAdd B ((-2 : ℝ) : WithTop ℝ) (2 : ℝ)) := by
  have h1 : eAdd B ((-1 : ℝ) : WithTop ℝ) ((-2 : ℝ) : WithTop ℝ) = (0 : ℝ) := by
    rw [eAdd_coe_coe]
    exact clamp_coe_of_neg (by norm_num)
  have h2 : eAdd B (0 : ℝ) (2 : ℝ) = (2 : ℝ) := by
    rw [eAdd_coe_coe, zero_add]
    exact clamp_coe_of_mem_Icc (by norm_num) (by linarith)
  have h3 : eAdd B ((-2 : ℝ) : WithTop ℝ) (2 : ℝ) = (0 : ℝ) := by
    rw [eAdd_coe_coe, neg_add_cancel]
    exact clamp_coe_of_mem_Icc le_rfl (by linarith)
  have h4 : eAdd B ((-1 : ℝ) : WithTop ℝ) (0 : ℝ) = (0 : ℝ) := by
    rw [eAdd_coe_coe]
    exact clamp_coe_of_neg (by norm_num)
  rw [h1, h2, h3, h4]
  intro h
  have h' : (2 : ℝ) = 0 := WithTop.coe_eq_coe.mp h
  linarith

/-! ### Operational battery semantics and path energetic cost (Definition 2.1, Lemma 2.2) -/

/-- Operational step of traversing a single arc of cost `c` from battery charge `b` with
capacity `B`: traversable iff `c ≤ b`, yielding charge `min (b - c) B` (`main.tex:152`). -/
@[nolint defsWithUnderscore]
noncomputable def stepCharge (B c : ℝ) (b : Option ℝ) : Option ℝ :=
  match b with
  | none => none
  | some cur => if c ≤ cur then some (min (cur - c) B) else none

@[simp]
theorem stepCharge_none (B c : ℝ) : stepCharge B c none = none := by
  rfl

theorem stepCharge_some (B c cur : ℝ) :
    stepCharge B c (some cur) = if c ≤ cur then some (min (cur - c) B) else none := by
  rfl

/-- Final battery charge after traversing a walk `p` starting at initial charge `b` with
battery capacity `B`, or `none` if the car gets stuck (`main.tex:152, 200-203`). -/
@[nolint defsWithUnderscore]
noncomputable def traverseCharge {V : Type u} (G : WeightedDigraph V) (B b : ℝ) {u : V} :
    ∀ {v : V}, G.Walk u v → Option ℝ
  | _, .nil => some b
  | _, .cons (b := v) (c := w) p _ => stepCharge B (G.cost v w) (traverseCharge G B b p)

@[simp]
theorem traverseCharge_nil {V : Type u} (G : WeightedDigraph V) (B b : ℝ) (u : V) :
    traverseCharge G B b (WeightedDigraph.Walk.nil : G.Walk u u) = some b := by rfl

@[simp]
theorem traverseCharge_snoc {V : Type u} (G : WeightedDigraph V) (B b : ℝ) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    traverseCharge G B b (p.snoc h) = stepCharge B (G.cost v w) (traverseCharge G B b p) := by rfl

/-- Composition law for battery traversal along concatenated walks. -/
theorem traverseCharge_append {V : Type u} (G : WeightedDigraph V) (B b : ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    traverseCharge G B b (WeightedDigraph.Walk.append p q) =
      (traverseCharge G B b p).bind fun b' ↦ traverseCharge G B b' q := by
  induction q using WeightedDigraph.Walk.induction with
  | nil =>
    rw [WeightedDigraph.Walk.append_nil]
    cases traverseCharge G B b p <;> rfl
  | snoc q h ih =>
    rw [WeightedDigraph.Walk.append_snoc, traverseCharge_snoc, ih]
    cases traverseCharge G B b p <;> rfl

/-- Left-extension law for battery traversal along a prepended arc. -/
theorem traverseCharge_prepend {V : Type u} (G : WeightedDigraph V) (B b : ℝ)
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    traverseCharge G B b (WeightedDigraph.Walk.prepend h p) =
      (stepCharge B (G.cost u v) (some b)).bind fun b' ↦ traverseCharge G B b' p := by
  unfold WeightedDigraph.Walk.prepend WeightedDigraph.Walk.single
  rw [traverseCharge_append G, traverseCharge_snoc G, traverseCharge_nil G]

/-- Battery charge stays within `[0, B]` along any traversable walk starting in `[0, B]`. -/
theorem traverseCharge_mem_Icc {V : Type u} {G : WeightedDigraph V} {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) {u v : V} {p : G.Walk u v} {bf : ℝ}
    (h : traverseCharge G B b p = some bf) : 0 ≤ bf ∧ bf ≤ B := by
  induction p using WeightedDigraph.Walk.induction generalizing bf with
  | nil =>
    simp only [traverseCharge_nil, Option.some.injEq] at h
    exact h ▸ ⟨hb0, hbB⟩
  | snoc p e ih =>
    rw [traverseCharge_snoc] at h
    cases hp : traverseCharge G B b p with
    | none => simp [hp] at h
    | some cur =>
      rw [hp, stepCharge_some] at h
      split_ifs at h with hle
      · simp only [Option.some.injEq] at h
        have ⟨_, _⟩ := ih hp
        subst h
        exact ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩

/-- A walk `p` is traversable from initial charge `b` if `traverseCharge G B b p` succeeds. -/
@[nolint defsWithUnderscore]
def IsTraversableFrom {V : Type u} (G : WeightedDigraph V) (B b : ℝ) {u v : V}
    (p : G.Walk u v) : Prop :=
  (traverseCharge G B b p).isSome

/-- A walk `p` is traversable (starting with a fully charged battery of capacity `B`). -/
@[nolint defsWithUnderscore]
def IsTraversable {V : Type u} (G : WeightedDigraph V) (B : ℝ) {u v : V}
    (p : G.Walk u v) : Prop :=
  IsTraversableFrom G B B p

/-- **Definition 2.1 (general initial charge `b`)**: the energetic cost `d_{B,b}(P)` of a
walk `P` starting with initial charge `b` is `b - b_final` if `P` is traversable ending
with charge `b_final`, and `⊤` (`∞`) otherwise (`main.tex:139, 155, 200-203`). -/
@[nolint defsWithUnderscore]
noncomputable def pathEnergeticCostFrom {V : Type u} (G : WeightedDigraph V) (B b : ℝ)
    {u v : V} (p : G.Walk u v) : WithTop ℝ :=
  match traverseCharge G B b p with
  | none => ⊤
  | some bf => WithTop.some (b - bf)

/-- **Definition 2.1** (`main.tex:200-203`): the energetic cost `d_B(P)` of a walk `P`
starting with a fully charged battery of capacity `B`. -/
@[nolint defsWithUnderscore]
noncomputable def pathEnergeticCost {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    {u v : V} (p : G.Walk u v) : WithTop ℝ :=
  pathEnergeticCostFrom G B B p

/-- Characterization of `IsTraversableFrom` via `traverseCharge`. -/
theorem isTraversableFrom_iff {V : Type u} {G : WeightedDigraph V} {B b : ℝ} {u v : V}
    {p : G.Walk u v} :
    IsTraversableFrom G B b p ↔ ∃ bf, traverseCharge G B b p = some bf :=
  Option.isSome_iff_exists

/-- Characterization of `IsTraversable` via full-battery `traverseCharge`. -/
theorem isTraversable_iff {V : Type u} {G : WeightedDigraph V} {B : ℝ} {u v : V}
    {p : G.Walk u v} :
    IsTraversable G B p ↔ ∃ bf, traverseCharge G B B p = some bf :=
  isTraversableFrom_iff

/-- Evaluation of `pathEnergeticCostFrom` when `traverseCharge` succeeds. -/
theorem pathEnergeticCostFrom_of_traverseCharge {V : Type u} {G : WeightedDigraph V}
    {B b : ℝ} {u v : V} {p : G.Walk u v} {bf : ℝ}
    (h : traverseCharge G B b p = some bf) :
    pathEnergeticCostFrom G B b p = WithTop.some (b - bf) := by
  unfold pathEnergeticCostFrom
  rw [h]

/-- Evaluation of `pathEnergeticCostFrom` when `traverseCharge` fails. -/
theorem pathEnergeticCostFrom_of_none {V : Type u} {G : WeightedDigraph V}
    {B b : ℝ} {u v : V} {p : G.Walk u v}
    (h : traverseCharge G B b p = none) :
    pathEnergeticCostFrom G B b p = ⊤ := by
  unfold pathEnergeticCostFrom
  rw [h]

/-- Characterization of `pathEnergeticCostFrom = ⊤` via `traverseCharge = none`. -/
theorem pathEnergeticCostFrom_eq_top_iff {V : Type u} {G : WeightedDigraph V}
    {B b : ℝ} {u v : V} {p : G.Walk u v} :
    pathEnergeticCostFrom G B b p = ⊤ ↔ traverseCharge G B b p = none := by
  unfold pathEnergeticCostFrom
  cases traverseCharge G B b p <;> simp

/-- Characterization of finite `pathEnergeticCostFrom` via `IsTraversableFrom`. -/
theorem pathEnergeticCostFrom_lt_top_iff {V : Type u} {G : WeightedDigraph V} {B b : ℝ}
    {u v : V} {p : G.Walk u v} :
    pathEnergeticCostFrom G B b p < ⊤ ↔ IsTraversableFrom G B b p := by
  unfold pathEnergeticCostFrom IsTraversableFrom
  cases traverseCharge G B b p with
  | none => simp
  | some bf =>
    simp only [Option.isSome_some, iff_true]
    exact WithTop.coe_lt_top (b - bf)

/-- Characterization of finite `pathEnergeticCost` via `IsTraversable`. -/
theorem pathEnergeticCost_lt_top_iff {V : Type u} {G : WeightedDigraph V} {B : ℝ}
    {u v : V} {p : G.Walk u v} :
    pathEnergeticCost G B p < ⊤ ↔ IsTraversable G B p :=
  pathEnergeticCostFrom_lt_top_iff

/-- Relation between `pathEnergeticCost` and `pathEnergeticCostFrom` at full charge `B`. -/
theorem pathEnergeticCost_eq_from {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    {u v : V} (p : G.Walk u v) :
    pathEnergeticCost G B p = pathEnergeticCostFrom G B B p := by rfl

/-- Depletion `B - b_final` starting from arbitrary initial charge `b ∈ [0, B]` satisfies
the `⊕_B` recurrence. -/
theorem depletionFrom_snoc {V : Type u} (G : WeightedDigraph V) {B b : ℝ} (hB : 0 ≤ B)
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (match traverseCharge G B b (p.snoc h) with
      | none => (⊤ : WithTop ℝ)
      | some bf => WithTop.some (B - bf)) =
      eAdd B
        (match traverseCharge G B b p with
          | none => (⊤ : WithTop ℝ)
          | some bf => WithTop.some (B - bf))
        (WithTop.some (G.cost v w)) := by
  rw [traverseCharge_snoc]
  cases hp : traverseCharge G B b p with
  | none =>
    simp [eAdd]
  | some cur =>
    rw [stepCharge_some]
    dsimp only
    rw [eAdd_coe_coe]
    split_ifs with hle
    · have hsum : B - cur + G.cost v w ≤ B := by linarith
      by_cases hneg : B - cur + G.cost v w < 0
      · rw [clamp_coe_of_neg hneg]
        have hmin : min (cur - G.cost v w) B = B := min_eq_right (by linarith)
        dsimp only
        rw [hmin, sub_self]
      · rw [clamp_coe_of_mem_Icc (not_lt.mp hneg) hsum]
        have hmin : min (cur - G.cost v w) B = cur - G.cost v w := min_eq_left (by linarith)
        dsimp only
        rw [hmin]
        exact congrArg WithTop.some (by ring)
    · have hgt : B < B - cur + G.cost v w := by linarith
      rw [clamp_coe_of_gt hB hgt]

/-- **Lemma 2.2 (base case, `k = 0`, `main.tex:213-219`)**: the empty
walk has energetic cost `0`. -/
@[simp]
theorem pathEnergeticCost_nil {V : Type u} (G : WeightedDigraph V) (B : ℝ) (u : V) :
    pathEnergeticCost G B (WeightedDigraph.Walk.nil : G.Walk u u) = (0 : ℝ) := by
  unfold pathEnergeticCost pathEnergeticCostFrom
  rw [traverseCharge_nil G]
  dsimp only
  rw [sub_self]

/-- **Lemma 2.2 (recursive step, `k > 0`, `main.tex:213-219`)**:
for `P = P' · uv`, `d_B(P) = d_B(P') ⊕_B c(uv)`. -/
theorem pathEnergeticCost_cons {V : Type u} (G : WeightedDigraph V) {B : ℝ} (hB : 0 ≤ B)
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    pathEnergeticCost G B (p.snoc h) =
      eAdd B (pathEnergeticCost G B p) (WithTop.some (G.cost v w)) :=
  depletionFrom_snoc G hB p h

/-- Single-arc energetic cost formula `d_B(uv) = 0 ⊕_B c(uv)`. -/
theorem pathEnergeticCost_single {V : Type u} (G : WeightedDigraph V) {B : ℝ} (hB : 0 ≤ B)
    {u v : V} (h : G.Adj u v) :
    pathEnergeticCost G B (WeightedDigraph.Walk.single h) =
      eAdd B (0 : WithTop ℝ) (WithTop.some (G.cost u v)) := by
  rw [WeightedDigraph.Walk.single_eq_snoc, pathEnergeticCost_cons G hB _ h, pathEnergeticCost_nil]
  rfl

/-- **Lemma 2.2 (left-fold formula, `main.tex:217-218`)**:
`d_B(P) = ((···((0 ⊕_B c₁) ⊕_B c₂)···) ⊕_B c_k)`. -/
theorem pathEnergeticCost_eq_foldl {V : Type u} (G : WeightedDigraph V) {B : ℝ} (hB : 0 ≤ B)
    {u v : V} (p : G.Walk u v) :
    pathEnergeticCost G B p =
      p.arcCosts.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c))
        (0 : WithTop ℝ) := by
  induction p using WeightedDigraph.Walk.induction with
  | nil =>
    rw [pathEnergeticCost_nil, WeightedDigraph.Walk.arcCosts_nil]
    rfl
  | snoc p h ih =>
    rw [pathEnergeticCost_cons G hB p h, WeightedDigraph.Walk.arcCosts_snoc,
      List.foldl_append, ih]
    rfl

/-- General-initial-charge recurrence in terms of depletion `(B - b) + d_{B,b}(P)`. -/
theorem pathEnergeticCostFrom_add_deficit_eq_foldl {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hB : 0 ≤ B) {u v : V} (p : G.Walk u v) :
    pathEnergeticCostFrom G B b p + WithTop.some (B - b) =
      p.arcCosts.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c))
        (WithTop.some (B - b)) := by
  have hdepl :
      ∀ {w : V} (q : G.Walk u w),
        pathEnergeticCostFrom G B b q + WithTop.some (B - b) =
          match traverseCharge G B b q with
          | none => (⊤ : WithTop ℝ)
          | some bf => WithTop.some (B - bf) := by
    intro w q
    unfold pathEnergeticCostFrom
    cases traverseCharge G B b q with
    | none => simp
    | some bf =>
      change (WithTop.some (b - bf) : WithTop ℝ) + WithTop.some (B - b) = WithTop.some (B - bf)
      rw [← WithTop.coe_add]
      exact congrArg WithTop.some (by ring)
  rw [hdepl p]
  clear hdepl
  induction p using WeightedDigraph.Walk.induction with
  | nil =>
    rw [traverseCharge_nil, WeightedDigraph.Walk.arcCosts_nil]
    rfl
  | snoc p h ih =>
    calc (match traverseCharge G B b (p.snoc h) with
          | none => (⊤ : WithTop ℝ)
          | some bf => WithTop.some (B - bf))
        = eAdd B (match traverseCharge G B b p with
            | none => (⊤ : WithTop ℝ)
            | some bf => WithTop.some (B - bf)) (WithTop.some (G.cost _ _)) :=
          depletionFrom_snoc G hB p h
      _ = (p.snoc h).arcCosts.foldl
            (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c))
            (WithTop.some (B - b)) := by
          rw [WeightedDigraph.Walk.arcCosts_snoc, List.foldl_append, ih]
          rfl

theorem zero_le_pathEnergeticCost {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    {u v : V} (p : G.Walk u v) :
    (0 : WithTop ℝ) ≤ pathEnergeticCost G B p := by
  induction p using WeightedDigraph.Walk.induction with
  | nil =>
    rw [pathEnergeticCost_nil]
    exact le_rfl
  | snoc p h _ =>
    unfold pathEnergeticCost pathEnergeticCostFrom
    rw [traverseCharge_snoc]
    cases traverseCharge G B B p with
    | none => exact le_top
    | some cur =>
      rw [stepCharge_some]
      split_ifs
      · exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (min_le_right _ B))
      · exact le_top

theorem pathEnergeticCost_le_capacity_of_ne_top {V : Type u} (G : WeightedDigraph V)
    {B : ℝ} (hB : 0 ≤ B) {u v : V} (p : G.Walk u v)
    (hp : pathEnergeticCost G B p ≠ ⊤) :
    pathEnergeticCost G B p ≤ (B : ℝ) := by
  unfold pathEnergeticCost pathEnergeticCostFrom at hp ⊢
  cases htr : traverseCharge G B B p with
  | none => simp [htr] at hp
  | some bf =>
    have ⟨hbf0, _⟩ := traverseCharge_mem_Icc hB le_rfl htr
    exact WithTop.coe_le_coe.mpr (by linarith)

theorem b_sub_B_le_pathEnergeticCostFrom {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) {u v : V} (p : G.Walk u v) :
    WithTop.some (b - B) ≤ pathEnergeticCostFrom G B b p := by
  unfold pathEnergeticCostFrom
  cases htr : traverseCharge G B b p with
  | none => exact le_top
  | some bf =>
    have ⟨_, hbfB⟩ := traverseCharge_mem_Icc hb0 hbB htr
    exact WithTop.coe_le_coe.mpr (by linarith)

theorem walkWeight_le_pathEnergeticCost {V : Type u} (G : WeightedDigraph V) {B : ℝ}
    (hB : 0 ≤ B) {u v : V} (p : G.Walk u v) :
    (G.walkWeight p : WithTop ℝ) ≤ pathEnergeticCost G B p := by
  induction p using WeightedDigraph.Walk.induction with
  | nil =>
    rw [WeightedDigraph.walkWeight_nil, pathEnergeticCost_nil]
  | snoc p h ih =>
    rw [WeightedDigraph.walkWeight_snoc, WithTop.coe_add, pathEnergeticCost_cons G hB p h]
    exact (add_le_add ih le_rfl).trans (add_le_eAdd B _ _)

/-! ### Energetic costs `δ_{B,b}(s, t)`, `δ_B(s, t)`, cycles, potentials, and trees -/

/-- The energetic cost `δ_{B,b}(s, t)` of traveling from `s` to `t` starting with initial
charge `b` and battery capacity `B` (`main.tex:139, 155`). Equals `⊤` (`∞`) when no
traversable `s`-`t` path exists. -/
@[nolint defsWithUnderscore]
noncomputable def energeticCostFrom {V : Type u} (G : WeightedDigraph V) (B b : ℝ)
    (s t : V) : WithTop ℝ :=
  sInf (Set.range fun p : G.Walk s t ↦ pathEnergeticCostFrom G B b p)

/-- **Definition 2.3** (`main.tex:230-234`): the energetic cost `δ_B(s, t) = δ_{B,B}(s, t)`
of traveling from `s` to `t` starting with a fully charged battery of capacity `B`. -/
@[nolint defsWithUnderscore]
noncomputable def energeticCost {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    (s t : V) : WithTop ℝ :=
  energeticCostFrom G B B s t

theorem bddBelow_range_pathEnergeticCostFrom {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) (s t : V) :
    BddBelow (Set.range fun p : G.Walk s t ↦ pathEnergeticCostFrom G B b p) :=
  ⟨WithTop.some (b - B), by
    rintro _ ⟨p, rfl⟩
    exact b_sub_B_le_pathEnergeticCostFrom G hb0 hbB p⟩

theorem bddBelow_range_pathEnergeticCost {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    (s t : V) :
    BddBelow (Set.range fun p : G.Walk s t ↦ pathEnergeticCost G B p) :=
  ⟨(0 : WithTop ℝ), by
    rintro _ ⟨p, rfl⟩
    exact zero_le_pathEnergeticCost G B p⟩

theorem energeticCostFrom_le {V : Type u} (G : WeightedDigraph V) {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) {s t : V} (p : G.Walk s t) :
    energeticCostFrom G B b s t ≤ pathEnergeticCostFrom G B b p :=
  (WithTop.isGLB_sInf' (bddBelow_range_pathEnergeticCostFrom G hb0 hbB s t)).1 ⟨p, rfl⟩

theorem le_energeticCostFrom {V : Type u} (G : WeightedDigraph V) {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) {s t : V} {x : WithTop ℝ}
    (h : ∀ p : G.Walk s t, x ≤ pathEnergeticCostFrom G B b p) :
    x ≤ energeticCostFrom G B b s t :=
  (WithTop.isGLB_sInf' (bddBelow_range_pathEnergeticCostFrom G hb0 hbB s t)).2 <| by
    rintro _ ⟨p, rfl⟩
    exact h p

theorem energeticCost_le {V : Type u} (G : WeightedDigraph V) (B : ℝ) {s t : V}
    (p : G.Walk s t) :
    energeticCost G B s t ≤ pathEnergeticCost G B p :=
  (WithTop.isGLB_sInf' (bddBelow_range_pathEnergeticCost G B s t)).1 ⟨p, rfl⟩

theorem le_energeticCost {V : Type u} (G : WeightedDigraph V) (B : ℝ) {s t : V}
    {x : WithTop ℝ} (h : ∀ p : G.Walk s t, x ≤ pathEnergeticCost G B p) :
    x ≤ energeticCost G B s t :=
  (WithTop.isGLB_sInf' (bddBelow_range_pathEnergeticCost G B s t)).2 <| by
    rintro _ ⟨p, rfl⟩
    exact h p

theorem zero_le_energeticCost {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s t : V) :
    (0 : WithTop ℝ) ≤ energeticCost G B s t :=
  le_energeticCost G B fun p ↦ zero_le_pathEnergeticCost G B p

@[simp]
theorem energeticCost_self {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V) :
    energeticCost G B s s = (0 : ℝ) :=
  le_antisymm
    ((energeticCost_le G B (WeightedDigraph.Walk.nil : G.Walk s s)).trans_eq
      (pathEnergeticCost_nil G B s))
    (zero_le_energeticCost G B s s)

theorem energeticCost_self_lt_top {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V) :
    energeticCost G B s s < ⊤ := by
  rw [energeticCost_self G]
  exact WithTop.coe_lt_top 0

/-- A walk `p : G.Walk s t` is a *minimum energetic path* from `s` to `t` if
`δ_B(s, t) < ∞` and `d_B(p) = δ_B(s, t)` (Definition 2.3, `main.tex:233`). -/
@[nolint defsWithUnderscore]
def IsMinEnergeticPath {V : Type u} (G : WeightedDigraph V) (B : ℝ) {s t : V}
    (p : G.Walk s t) : Prop :=
  energeticCost G B s t < ⊤ ∧ pathEnergeticCost G B p = energeticCost G B s t

/-- Characterization of `IsMinEnergeticPath`. -/
theorem isMinEnergeticPath_iff {V : Type u} {G : WeightedDigraph V} {B : ℝ} {s t : V}
    {p : G.Walk s t} :
    IsMinEnergeticPath G B p ↔
      energeticCost G B s t < ⊤ ∧ pathEnergeticCost G B p = energeticCost G B s t := by
  rfl

/-- `G` has no negative cycles: every directed closed walk has non-negative total cost. -/
@[nolint defsWithUnderscore]
def HasNoNegativeCycles {V : Type u} (G : WeightedDigraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), 0 ≤ G.walkWeight c

/-- Characterization of `HasNoNegativeCycles`. -/
theorem hasNoNegativeCycles_iff {V : Type u} {G : WeightedDigraph V} :
    HasNoNegativeCycles G ↔ ∀ (v : V) (c : G.Walk v v), 0 ≤ G.walkWeight c := by
  rfl

/-- `G` has no traversable negative cycles for battery capacity `B`: every closed walk
that is traversable with a fully charged battery of capacity `B` has non-negative total
cost (`main.tex:236, 270`). -/
@[nolint defsWithUnderscore]
def HasNoTraversableNegativeCycles {V : Type u} (G : WeightedDigraph V) (B : ℝ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), IsTraversable G B c → 0 ≤ G.walkWeight c

/-- Characterization of `HasNoTraversableNegativeCycles`. -/
theorem hasNoTraversableNegativeCycles_iff {V : Type u} {G : WeightedDigraph V} {B : ℝ} :
    HasNoTraversableNegativeCycles G B ↔
      ∀ (v : V) (c : G.Walk v v), IsTraversable G B c → 0 ≤ G.walkWeight c := by
  rfl

/-- Absence of negative cycles implies absence of traversable negative cycles. -/
theorem HasNoNegativeCycles.hasNoTraversableNegativeCycles {V : Type u}
    {G : WeightedDigraph V} (h : HasNoNegativeCycles G) (B : ℝ) :
    HasNoTraversableNegativeCycles G B :=
  fun v c _ ↦ h v c

/-- A potential function `p : V → ℝ` is valid for `G` if `c(uv) - p(u) + p(v) ≥ 0` for
every arc `uv ∈ A` (`main.tex:172, 362`). -/
@[nolint defsWithUnderscore]
def IsValidPotential {V : Type u} (G : WeightedDigraph V) (p : V → ℝ) : Prop :=
  ∀ u v : V, G.Adj u v → 0 ≤ G.cost u v - p u + p v

/-- Characterization of `IsValidPotential`. -/
theorem isValidPotential_iff {V : Type u} {G : WeightedDigraph V} {p : V → ℝ} :
    IsValidPotential G p ↔ ∀ u v : V, G.Adj u v → 0 ≤ G.cost u v - p u + p v := by
  rfl

/-- Every arc along a walk `p` follows the predecessor pointers `π`. -/
@[nolint defsWithUnderscore]
def Walk.UsesPred {V : Type u} {G : WeightedDigraph V} (π : V → Option V) {u : V} :
    ∀ {v : V}, G.Walk u v → Prop
  | _, .nil => True
  | _, @Quiver.Path.cons _ _ _ b c p _ => Walk.UsesPred π p ∧ π c = some b

/-- The empty walk vacuously follows any predecessor map `π`. -/
@[simp]
theorem Walk.usesPred_nil {V : Type u} {G : WeightedDigraph V} (π : V → Option V) (u : V) :
    Walk.UsesPred π (WeightedDigraph.Walk.nil : G.Walk u u) := by
  trivial

/-- Extending a walk by an arc `v → w` follows `π` iff the prefix does and `π w = some v`. -/
theorem Walk.usesPred_snoc {V : Type u} {G : WeightedDigraph V} (π : V → Option V)
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    Walk.UsesPred π (p.snoc h) ↔ Walk.UsesPred π p ∧ π w = some v := by
  rfl

/-- The digraph induced by predecessor pointers `π : V → Option V` on the energetically
reachable vertices from `s`, with arcs `u → v` whenever `π v = some u`. -/
@[nolint defsWithUnderscore]
def reachablePredDigraph {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V)
    (π : V → Option V) : Digraph {v : V // energeticCost G B s v < ⊤} where
  Adj a b := π b.1 = some a.1

/-- Adjacency characterization for `reachablePredDigraph`. -/
theorem reachablePredDigraph_adj {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V)
    (π : V → Option V) (a b : {v : V // energeticCost G B s v < ⊤}) :
    (reachablePredDigraph G B s π).Adj a b ↔ π b.1 = some a.1 := by rfl

/-- A predecessor map `π : V → Option V` defines a *tree of minimum energetic paths*
from `s` to all energetically reachable vertices (`main.tex:240, 276, 392`):
1. `π s = none`, and every arc `u → v` with `π v = some u` is an arc of `G`;
2. unreachable vertices have `π v = none`;
3. restricted to `{v // δ_B(s, v) < ∞}`, `π` forms a spanning out-arborescence rooted
   at `s` (`Digraph.IsOutArborescence`);
4. every reachable vertex `v` is connected from `s` by a walk along `π` whose energetic
   cost equals `δ_B(s, v)`. -/
structure IsMinEnergeticTree {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V)
    (π : V → Option V) : Prop where
  /-- The source has no predecessor. -/
  root_pred : π s = none
  /-- Every predecessor pointer corresponds to an arc in `G`. -/
  pred_adj : ∀ {u v : V}, π v = some u → G.Adj u v
  /-- Unreachable vertices have no predecessor. -/
  unreachable_pred : ∀ v : V, ¬ energeticCost G B s v < ⊤ → π v = none
  /-- On the energetically reachable vertices, the induced digraph is a spanning
  out-arborescence rooted at `s`. -/
  isOutArborescence :
    (reachablePredDigraph G B s π).IsOutArborescence ⟨s, energeticCost_self_lt_top G B s⟩
  /-- Every reachable vertex `v` is connected from `s` by a walk along `π` whose
  energetic cost equals `δ_B(s, v)`. -/
  exists_tree_min_path : ∀ v : V, energeticCost G B s v < ⊤ →
    ∃ p : G.Walk s v, Walk.UsesPred π p ∧ pathEnergeticCost G B p = energeticCost G B s v

end Papers.arxiv_2305_19015

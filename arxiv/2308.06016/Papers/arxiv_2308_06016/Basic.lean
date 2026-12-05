module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin
   Li, "Integral closure and normality of edge ideals of some edge-weighted graphs",
   arXiv:2308.06016v1, https://arxiv.org/abs/2308.06016v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIntegralClosure
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

/-!
# Edge-Weighted Simple Graphs, Weighted Edge Ideals, and LP Membership Bridges

This module introduces edge-weighted simple graphs `SimpleGraph.EdgeWeightedGraph V` with positive
integer edge weights $\omega : E(G) \to \mathbb{N}^+$, their edge exponent vectors, weighted edge
ideals `I(G_\omega) \subseteq R[V]`, induced weighted subgraphs, weighted graph isomorphisms, and
linear-programming / Newton-polyhedron membership bridges indexed directly by the edge set
`G.graph.edgeSet`.

## Main declarations

- `SimpleGraph.EdgeWeightedGraph`, `SimpleGraph.EdgeWeightedGraph.edgeWeight`,
  `SimpleGraph.EdgeWeightedGraph.IsTriviallyWeighted`,
  `SimpleGraph.EdgeWeightedGraph.IsNonTriviallyWeighted`,
  `SimpleGraph.EdgeWeightedGraph.AllEdgesNonTrivial`,
  `SimpleGraph.EdgeWeightedGraph.nonTrivialEdgeSet`,
  `SimpleGraph.EdgeWeightedGraph.triviallyWeighted`: edge-weighted simple graphs and weight
  predicates.
- `SimpleGraph.EdgeWeightedGraph.edgeExponent`, `SimpleGraph.EdgeWeightedGraph.edgeIdeal`,
  `SimpleGraph.EdgeWeightedGraph.isMonomialIdeal_edgeIdeal`,
  `SimpleGraph.EdgeWeightedGraph.edgeIdeal_eq_simpleGraph_edgeIdeal_of_isTriviallyWeighted`,
  `SimpleGraph.EdgeWeightedGraph.minimalMonomialExponents_edgeIdeal`,
  `SimpleGraph.EdgeWeightedGraph.monomial_mem_edgeIdeal_iff`: edge exponent vectors, weighted edge
  ideals, minimal monomial generators, and membership criteria.
- `SimpleGraph.EdgeWeightedGraph.monomial_mem_edgeIdeal_pow_iff`,
  `SimpleGraph.EdgeWeightedGraph.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff`,
  `SimpleGraph.EdgeWeightedGraph.monomial_mem_integralClosureIdeal_edgeIdeal_iff_exists_convex`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_of_eq_bot`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_eq_bot`: edge-indexed integer/real LP
  and Newton-polyhedron membership characterizations for powers and integral closures of weighted
  edge ideals.
- `SimpleGraph.EdgeWeightedGraph.induce`, `SimpleGraph.EdgeWeightedGraph.induceAmbient`,
  `SimpleGraph.EdgeWeightedGraph.Iso`, `SimpleGraph.EdgeWeightedGraph.Iso.map_edgeIdeal`,
  `SimpleGraph.EdgeWeightedGraph.Iso.isIntegrallyClosedIdeal_pow_iff`,
  `SimpleGraph.EdgeWeightedGraph.Iso.isIntegrallyClosedIdeal_iff`,
  `SimpleGraph.EdgeWeightedGraph.Iso.isNormalIdeal_iff`,
  `SimpleGraph.EdgeWeightedGraph.Iso.nonTrivialEdgeSetEquiv`: induced weighted subgraphs and
  weighted graph isomorphisms with ideal and normality transport.

## Source correspondence

Corresponds to Section 1 (introduction) and Section 2 (preliminaries) of `arXiv:2308.06016`
(`main.tex`), together with the edge-indexed specializations of:

- `\label{integrally closed_1}`, `\label{integrally closed_2}`:
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial`.
- `\label{integrally closed_3}`:
  `SimpleGraph.EdgeWeightedGraph.monomial_mem_integralClosureIdeal_edgeIdeal_iff_exists_convex`.
- `\label{normal}` (`\label{normal-1}`, `\label{normal-2}`):
  `SimpleGraph.EdgeWeightedGraph.monomial_mem_edgeIdeal_pow_iff`,
  `SimpleGraph.EdgeWeightedGraph.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Edge-weighted simple graphs and weight predicates -/

/-- An edge-weighted simple graph on vertex type `V`, consisting of an underlying simple graph
`graph : SimpleGraph V` and a positive integer weight function `weight : graph.edgeSet → ℕ+`. -/
@[ext]
structure EdgeWeightedGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Positive integer edge weights $\omega : E(G) \to \mathbb{N}^+$. -/
  weight : graph.edgeSet → ℕ+

namespace EdgeWeightedGraph

section WeightAPI

variable {V : Type*}

/-- The positive integer weight of an edge `{u, v}` given `h : G.graph.Adj u v`. -/
def edgeWeight (G : EdgeWeightedGraph V) {u v : V} (h : G.graph.Adj u v) : ℕ+ :=
  G.weight ⟨s(u, v), h⟩

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.edgeWeight`. -/
lemma edgeWeight_def (G : EdgeWeightedGraph V) {u v : V} (h : G.graph.Adj u v) :
    G.edgeWeight h = G.weight ⟨s(u, v), h⟩ := rfl

/-- Symmetry of `edgeWeight` in the endpoints of an edge. -/
lemma edgeWeight_symm (G : EdgeWeightedGraph V) {u v : V} (h : G.graph.Adj u v) :
    G.edgeWeight h.symm = G.edgeWeight h := by
  have heq : (⟨s(v, u), h.symm⟩ : G.graph.edgeSet) = ⟨s(u, v), h⟩ :=
    Subtype.ext (Sym2.eq_swap)
  rw [edgeWeight_def, edgeWeight_def, heq]

/-- Every edge weight is at least `1` as a natural number. -/
theorem edgeWeight_pos (G : EdgeWeightedGraph V) {u v : V} (h : G.graph.Adj u v) :
    1 ≤ (G.edgeWeight h : ℕ) :=
  (G.edgeWeight h).pos

/-- Predicate that every edge of `G` has weight `1` (trivially weighted). -/
def IsTriviallyWeighted (G : EdgeWeightedGraph V) : Prop :=
  ∀ e, G.weight e = 1

/-- Unfolding characterization of `SimpleGraph.EdgeWeightedGraph.IsTriviallyWeighted`. -/
@[simp, grind =]
lemma isTriviallyWeighted_iff (G : EdgeWeightedGraph V) :
    G.IsTriviallyWeighted ↔ ∀ e, G.weight e = 1 := Iff.rfl

/-- Predicate that `G` has at least one edge of weight at least `2` (non-trivially weighted). -/
def IsNonTriviallyWeighted (G : EdgeWeightedGraph V) : Prop :=
  ∃ e, 2 ≤ (G.weight e : ℕ)

/-- Unfolding characterization of `SimpleGraph.EdgeWeightedGraph.IsNonTriviallyWeighted`. -/
@[simp, grind =]
lemma isNonTriviallyWeighted_iff (G : EdgeWeightedGraph V) :
    G.IsNonTriviallyWeighted ↔ ∃ e, 2 ≤ (G.weight e : ℕ) := Iff.rfl

/-- A weighted graph is not trivially weighted if and only if it is non-trivially weighted. -/
theorem not_isTriviallyWeighted_iff_isNonTriviallyWeighted (G : EdgeWeightedGraph V) :
    ¬ G.IsTriviallyWeighted ↔ G.IsNonTriviallyWeighted := by
  rw [isTriviallyWeighted_iff, isNonTriviallyWeighted_iff]
  push Not
  refine exists_congr fun e ↦ ?_
  have hpos : 1 ≤ (G.weight e : ℕ) := (G.weight e).pos
  constructor
  · intro hne
    have hval : (G.weight e : ℕ) ≠ 1 := fun hv ↦ hne (Subtype.ext hv)
    omega
  · intro hge h1
    have hval : (G.weight e : ℕ) = 1 := congrArg PNat.val h1
    omega

/-- Predicate that every edge of `G` has non-trivial weight (at least `2`). -/
def AllEdgesNonTrivial (G : EdgeWeightedGraph V) : Prop :=
  ∀ e, 2 ≤ (G.weight e : ℕ)

/-- Unfolding characterization of `SimpleGraph.EdgeWeightedGraph.AllEdgesNonTrivial`. -/
@[simp, grind =]
lemma allEdgesNonTrivial_iff (G : EdgeWeightedGraph V) :
    G.AllEdgesNonTrivial ↔ ∀ e, 2 ≤ (G.weight e : ℕ) := Iff.rfl

/-- The set of edges of `G` having weight at least `2`. -/
def nonTrivialEdgeSet (G : EdgeWeightedGraph V) : Set G.graph.edgeSet :=
  {e | 2 ≤ (G.weight e : ℕ)}

/-- Membership characterization of `SimpleGraph.EdgeWeightedGraph.nonTrivialEdgeSet`. -/
@[simp, grind =]
lemma mem_nonTrivialEdgeSet_iff (G : EdgeWeightedGraph V) (e : G.graph.edgeSet) :
    e ∈ G.nonTrivialEdgeSet ↔ 2 ≤ (G.weight e : ℕ) := Iff.rfl

/-- The trivially weighted graph on a simple graph `G : SimpleGraph V` (all edge weights `1`). -/
def triviallyWeighted (G : SimpleGraph V) : EdgeWeightedGraph V where
  graph := G
  weight := fun _ ↦ 1

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.triviallyWeighted`. -/
lemma triviallyWeighted_def (G : SimpleGraph V) :
    triviallyWeighted G = ⟨G, fun _ ↦ 1⟩ := rfl

/-- The underlying graph of `triviallyWeighted G` is `G`. -/
@[simp, grind =]
lemma triviallyWeighted_graph (G : SimpleGraph V) :
    (triviallyWeighted G).graph = G := rfl

/-- Every edge weight of `triviallyWeighted G` is `1`. -/
@[simp, grind =]
lemma triviallyWeighted_weight (G : SimpleGraph V) (e : (triviallyWeighted G).graph.edgeSet) :
    (triviallyWeighted G).weight e = 1 := rfl

/-- `triviallyWeighted G` is trivially weighted. -/
theorem isTriviallyWeighted_triviallyWeighted (G : SimpleGraph V) :
    (triviallyWeighted G).IsTriviallyWeighted :=
  fun _ ↦ rfl

end WeightAPI

/-! ### 2. Edge exponents and weighted edge ideals -/

section EdgeExponent

variable {V : Type*}

/-- The monomial exponent vector `ω(e) · (e_u + e_v) : V →₀ ℕ` associated to an edge `e = {u, v}`
of `G`. -/
noncomputable def edgeExponent (G : EdgeWeightedGraph V) (e : G.graph.edgeSet) : V →₀ ℕ :=
  Sym2.lift
    ⟨fun u v ↦ Finsupp.single u (G.weight e : ℕ) + Finsupp.single v (G.weight e : ℕ),
      fun _ _ ↦ add_comm _ _⟩
    e.1

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.edgeExponent`. -/
lemma edgeExponent_def (G : EdgeWeightedGraph V) (e : G.graph.edgeSet) :
    G.edgeExponent e =
      Sym2.lift
        ⟨fun u v ↦ Finsupp.single u (G.weight e : ℕ) + Finsupp.single v (G.weight e : ℕ),
          fun _ _ ↦ add_comm _ _⟩
        e.1 := rfl

/-- Evaluation of `edgeExponent` on an explicit edge `⟨s(u, v), h⟩`. -/
@[simp]
lemma edgeExponent_mk (G : EdgeWeightedGraph V) {u v : V} (h : G.graph.Adj u v) :
    G.edgeExponent ⟨s(u, v), h⟩ =
      Finsupp.single u (G.edgeWeight h : ℕ) + Finsupp.single v (G.edgeWeight h : ℕ) := rfl

/-- At any vertex `v` incident to `e`, `G.edgeExponent e v` equals `(G.weight e : ℕ)`. -/
theorem edgeExponent_apply_of_mem (G : EdgeWeightedGraph V) {e : G.graph.edgeSet} {v : V}
    (hv : v ∈ e.1) : G.edgeExponent e v = (G.weight e : ℕ) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.graph.Adj x y := he
    have hxy : x ≠ y := G.graph.ne_of_adj hadj
    rw [edgeExponent_mk G hadj, Finsupp.add_apply]
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hxy, add_zero, edgeWeight_def]
    · rw [Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_same, zero_add, edgeWeight_def]

/-- At any vertex `v` not incident to `e`, `G.edgeExponent e v = 0`. -/
theorem edgeExponent_apply_of_notMem (G : EdgeWeightedGraph V) {e : G.graph.edgeSet} {v : V}
    (hv : v ∉ e.1) : G.edgeExponent e v = 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.graph.Adj x y := he
    rw [Sym2.mem_iff] at hv
    push Not at hv
    rw [edgeExponent_mk G hadj, Finsupp.add_apply, Finsupp.single_eq_of_ne hv.1,
      Finsupp.single_eq_of_ne hv.2, add_zero]

/-- The support of `G.edgeExponent e` consists precisely of the two endpoints of `e`. -/
@[grind =]
theorem mem_support_edgeExponent_iff (G : EdgeWeightedGraph V) (e : G.graph.edgeSet) (v : V) :
    v ∈ (G.edgeExponent e).support ↔ v ∈ e.1 := by
  rw [Finsupp.mem_support_iff]
  by_cases hv : v ∈ e.1
  · rw [G.edgeExponent_apply_of_mem hv]
    exact ⟨fun _ ↦ hv, fun _ ↦ (G.weight e).ne_zero⟩
  · rw [G.edgeExponent_apply_of_notMem hv]
    exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hv h).elim⟩

/-- Every edge exponent vector is nonzero. -/
theorem edgeExponent_ne_zero (G : EdgeWeightedGraph V) (e : G.graph.edgeSet) :
    G.edgeExponent e ≠ 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    intro h0
    have hx := congrArg (fun f : V →₀ ℕ ↦ f x) h0
    rw [G.edgeExponent_apply_of_mem (Sym2.mem_mk_left x y), Finsupp.zero_apply] at hx
    exact (G.weight ⟨s(x, y), he⟩).ne_zero hx

/-- Distinct edges have incomparable edge exponent vectors:
`G.edgeExponent e₁ ≤ G.edgeExponent e₂ ↔ e₁ = e₂`. -/
theorem edgeExponent_le_iff_eq (G : EdgeWeightedGraph V) (e₁ e₂ : G.graph.edgeSet) :
    G.edgeExponent e₁ ≤ G.edgeExponent e₂ ↔ e₁ = e₂ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hsub : ∀ v : V, v ∈ e₁.1 → v ∈ e₂.1 := fun v hv ↦ by
    rw [← G.mem_support_edgeExponent_iff] at hv ⊢
    exact Finsupp.mem_support_iff.mpr
      (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) (hle v)))
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      have hne₁ : x₁ ≠ y₁ := G.graph.ne_of_adj he₁
      have hx₁ : x₁ ∈ s(x₂, y₂) := hsub x₁ (Sym2.mem_mk_left x₁ y₁)
      have hy₁ : y₁ ∈ s(x₂, y₂) := hsub y₁ (Sym2.mem_mk_right x₁ y₁)
      apply Subtype.ext
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hy₁ with rfl | rfl
      · exact (hne₁ rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne₁ rfl).elim

/-- The edge-exponent map `G.edgeExponent : G.graph.edgeSet → (V →₀ ℕ)` is injective. -/
theorem edgeExponent_injective (G : EdgeWeightedGraph V) :
    Function.Injective G.edgeExponent :=
  fun e₁ e₂ h ↦ (G.edgeExponent_le_iff_eq e₁ e₂).mp h.le

end EdgeExponent

section EdgeIdeal

variable {V : Type*}

/-- The weighted edge ideal of `G : EdgeWeightedGraph V` over a commutative semiring `R`,
spanned by `X u ^ ω(u, v) * X v ^ ω(u, v)` over all adjacent pairs `u, v` of `G.graph`. -/
noncomputable def edgeIdeal (R : Type*) [CommSemiring R] (G : EdgeWeightedGraph V) :
    Ideal (MvPolynomial V R) :=
  Ideal.span {f : MvPolynomial V R |
    ∃ (u v : V) (h : G.graph.Adj u v),
      f = MvPolynomial.X u ^ (G.edgeWeight h : ℕ) * MvPolynomial.X v ^ (G.edgeWeight h : ℕ)}

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.edgeIdeal`. -/
lemma edgeIdeal_def (R : Type*) [CommSemiring R] (G : EdgeWeightedGraph V) :
    G.edgeIdeal R =
      Ideal.span {f : MvPolynomial V R |
        ∃ (u v : V) (h : G.graph.Adj u v),
          f = MvPolynomial.X u ^ (G.edgeWeight h : ℕ) *
            MvPolynomial.X v ^ (G.edgeWeight h : ℕ)} := rfl

private lemma monomial_edgeExponent_mk_eq_mul_X_pow (R : Type*) [CommSemiring R]
    (G : EdgeWeightedGraph V) {u v : V} (h : G.graph.Adj u v) :
    MvPolynomial.monomial (G.edgeExponent ⟨s(u, v), h⟩) (1 : R) =
      MvPolynomial.X u ^ (G.edgeWeight h : ℕ) * MvPolynomial.X v ^ (G.edgeWeight h : ℕ) := by
  rw [edgeExponent_mk, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- The weighted edge ideal is spanned by the monic monomials of `Set.range G.edgeExponent`. -/
theorem edgeIdeal_eq_span_edgeExponent (R : Type*) [CommSemiring R] (G : EdgeWeightedGraph V) :
    G.edgeIdeal R =
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : R)) '' Set.range G.edgeExponent) := by
  rw [edgeIdeal_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨u, v, h, rfl⟩
    exact ⟨G.edgeExponent ⟨s(u, v), h⟩, ⟨⟨s(u, v), h⟩, rfl⟩,
      G.monomial_edgeExponent_mk_eq_mul_X_pow R h⟩
  · rintro ⟨_, ⟨⟨e, he⟩, rfl⟩, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨u, v, he, G.monomial_edgeExponent_mk_eq_mul_X_pow R he⟩

/-- Every weighted edge ideal is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (G : EdgeWeightedGraph V) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R) := by
  rw [G.edgeIdeal_eq_span_edgeExponent R]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- For every edge `e` of `G`, `monomial (G.edgeExponent e) 1` belongs to `G.edgeIdeal R`. -/
theorem monomial_edgeExponent_mem_edgeIdeal (R : Type*) [CommSemiring R]
    (G : EdgeWeightedGraph V) (e : G.graph.edgeSet) :
    MvPolynomial.monomial (G.edgeExponent e) (1 : R) ∈ G.edgeIdeal R := by
  rw [G.edgeIdeal_eq_span_edgeExponent R]
  exact Ideal.subset_span ⟨G.edgeExponent e, ⟨e, rfl⟩, rfl⟩

/-- If `G.graph.Adj u v`, then `X u ^ ω(u, v) * X v ^ ω(u, v)` belongs to `G.edgeIdeal R`. -/
theorem mul_X_pow_mem_edgeIdeal (R : Type*) [CommSemiring R] (G : EdgeWeightedGraph V)
    {u v : V} (h : G.graph.Adj u v) :
    MvPolynomial.X u ^ (G.edgeWeight h : ℕ) * MvPolynomial.X v ^ (G.edgeWeight h : ℕ) ∈
      G.edgeIdeal R :=
  Ideal.subset_span ⟨u, v, h, rfl⟩

/-- Over `[Nontrivial R]`, every weighted edge ideal `G.edgeIdeal R` is a proper ideal. -/
theorem edgeIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] (G : EdgeWeightedGraph V) :
    G.edgeIdeal R ≠ ⊤ := fun htop ↦ by
  classical
  have hmem : MvPolynomial.monomial (0 : V →₀ ℕ) (1 : R) ∈ G.edgeIdeal R := by
    rw [htop]
    exact Submodule.mem_top
  rw [G.edgeIdeal_eq_span_edgeExponent R, MvPolynomial.mem_ideal_span_monomial_image] at hmem
  have h0supp : (0 : V →₀ ℕ) ∈ (MvPolynomial.monomial (0 : V →₀ ℕ) (1 : R)).support := by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
  obtain ⟨_, ⟨e, rfl⟩, hle⟩ := hmem 0 h0supp
  exact G.edgeExponent_ne_zero e (le_antisymm hle bot_le)

/-- For a trivially weighted graph `G`, `G.edgeIdeal R` coincides with the unweighted edge ideal
`G.graph.edgeIdeal R`. -/
theorem edgeIdeal_eq_simpleGraph_edgeIdeal_of_isTriviallyWeighted (R : Type*) [CommSemiring R]
    {G : EdgeWeightedGraph V} (h : G.IsTriviallyWeighted) :
    G.edgeIdeal R = G.graph.edgeIdeal R := by
  rw [edgeIdeal_def, SimpleGraph.edgeIdeal_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    have hw : (G.edgeWeight hadj : ℕ) = 1 := congrArg PNat.val (h ⟨s(u, v), hadj⟩)
    exact ⟨u, v, hadj, by rw [hw, pow_one, pow_one]⟩
  · rintro ⟨u, v, hadj, rfl⟩
    have hw : (G.edgeWeight hadj : ℕ) = 1 := congrArg PNat.val (h ⟨s(u, v), hadj⟩)
    exact ⟨u, v, hadj, by rw [hw, pow_one, pow_one]⟩

/-- Over `[Nontrivial R]`, the minimal monomial exponents of `G.edgeIdeal R` are precisely
`Set.range G.edgeExponent`. -/
theorem minimalMonomialExponents_edgeIdeal (R : Type*) [CommSemiring R] [Nontrivial R]
    (G : EdgeWeightedGraph V) :
    MvPolynomial.minimalMonomialExponents (G.edgeIdeal R) = Set.range G.edgeExponent := by
  symm
  rw [(G.isMonomialIdeal_edgeIdeal R).eq_minimalMonomialExponents_iff]
  refine ⟨?_, G.edgeIdeal_eq_span_edgeExponent R⟩
  rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne hle
  exact hne (congrArg G.edgeExponent ((G.edgeExponent_le_iff_eq e₁ e₂).mp hle))

/-- Over `[Nontrivial R]`, a monic monomial `monomial a 1` lies in `G.edgeIdeal R` iff there exists
an adjacent pair `u, v` with `ω(u, v) ≤ a u` and `ω(u, v) ≤ a v`. -/
theorem monomial_mem_edgeIdeal_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    (G : EdgeWeightedGraph V) (a : V →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∈ G.edgeIdeal R ↔
      ∃ (u v : V) (h : G.graph.Adj u v),
        (G.edgeWeight h : ℕ) ≤ a u ∧ (G.edgeWeight h : ℕ) ≤ a v := by
  classical
  rw [G.edgeIdeal_eq_span_edgeExponent R, MvPolynomial.mem_ideal_span_monomial_image]
  have hsupp : (MvPolynomial.monomial a (1 : R)).support = {a} := by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨e, he⟩, hle⟩
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨u, v, he, ?_, ?_⟩
      · have hu := hle u
        rwa [G.edgeExponent_apply_of_mem (Sym2.mem_mk_left u v)] at hu
      · have hv := hle v
        rwa [G.edgeExponent_apply_of_mem (Sym2.mem_mk_right u v)] at hv
  · rintro ⟨u, v, h, hu, hv⟩
    refine ⟨⟨s(u, v), h⟩, fun x ↦ ?_⟩
    by_cases hx : x ∈ s(u, v)
    · rw [G.edgeExponent_apply_of_mem hx]
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact hv
    · rw [G.edgeExponent_apply_of_notMem hx]
      exact Nat.zero_le _

/-- If the underlying graph of `G` is `⊥` (edgeless), then `G.edgeIdeal R = ⊥`. -/
theorem edgeIdeal_eq_bot_of_graph_eq_bot (R : Type*) [CommSemiring R]
    {G : EdgeWeightedGraph V} (h : G.graph = ⊥) : G.edgeIdeal R = ⊥ := by
  rw [edgeIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨u, v, hadj, rfl⟩
  rw [h] at hadj
  exact ((SimpleGraph.bot_adj u v).mp hadj).elim

end EdgeIdeal

/-! ### 3. Edge-indexed LP and Newton polyhedron bridges -/

section LPAndNewtonBridges

variable {V R : Type*} [CommRing R] [IsDomain R]

private noncomputable def edgeEquivMinimalMonomialFinset [Finite V] (G : EdgeWeightedGraph V) :
    G.graph.edgeSet ≃ MvPolynomial.minimalMonomialFinset (G.edgeIdeal R) :=
  Equiv.ofBijective
    (fun e ↦ ⟨G.edgeExponent e, by
      rw [MvPolynomial.mem_minimalMonomialFinset_iff, G.minimalMonomialExponents_edgeIdeal R]
      exact ⟨e, rfl⟩⟩)
    ⟨fun _ _ h ↦ G.edgeExponent_injective (congrArg Subtype.val h),
     fun ⟨α, hα⟩ ↦ by
      rw [MvPolynomial.mem_minimalMonomialFinset_iff, G.minimalMonomialExponents_edgeIdeal R] at hα
      obtain ⟨e, rfl⟩ := hα
      exact ⟨e, rfl⟩⟩

private lemma edgeEquivMinimalMonomialFinset_val [Finite V] (G : EdgeWeightedGraph V)
    (e : G.graph.edgeSet) :
    ((G.edgeEquivMinimalMonomialFinset (R := R) e :
      MvPolynomial.minimalMonomialFinset (G.edgeIdeal R)) : V →₀ ℕ) = G.edgeExponent e := rfl

/-- **Integer LP membership criterion for powers of a weighted edge ideal**:
`monomial a 1 ∈ G.edgeIdeal R ^ k` iff there exists `y : G.graph.edgeSet → ℕ` with
`∑ e, G.edgeExponent e v * y e ≤ a v` for all `v : V` and `k ≤ ∑ e, y e`. -/
theorem monomial_mem_edgeIdeal_pow_iff [Finite V] (G : EdgeWeightedGraph V)
    [Fintype G.graph.edgeSet] (k : ℕ) (a : V →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∈ G.edgeIdeal R ^ k ↔
      ∃ y : G.graph.edgeSet → ℕ,
        (∀ v : V, ∑ e : G.graph.edgeSet, G.edgeExponent e v * y e ≤ a v) ∧
        k ≤ ∑ e : G.graph.edgeSet, y e := by
  rw [(G.isMonomialIdeal_edgeIdeal R).monomial_mem_pow_iff k a]
  let φ := G.edgeEquivMinimalMonomialFinset (R := R)
  constructor
  · rintro ⟨y, hyle, hysum⟩
    refine ⟨fun e ↦ y (φ e), fun v ↦ ?_, ?_⟩
    · have hsum :
          ∑ e : G.graph.edgeSet, G.edgeExponent e v * y (φ e) =
            ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), g.1 v * y g :=
        Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [hsum]
      exact hyle v
    · have hsum : ∑ e : G.graph.edgeSet, y (φ e) =
          ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), y g :=
        Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [hsum]
      exact hysum
  · rintro ⟨y, hyle, hysum⟩
    refine ⟨fun g ↦ y (φ.symm g), fun v ↦ ?_, ?_⟩
    · have hsum :
          ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), g.1 v * y (φ.symm g) =
            ∑ e : G.graph.edgeSet, G.edgeExponent e v * y e := by
        refine (Fintype.sum_equiv φ _ _ fun e ↦ ?_).symm
        simp [φ, edgeEquivMinimalMonomialFinset_val]
      rw [hsum]
      exact hyle v
    · have hsum : ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), y (φ.symm g) =
          ∑ e : G.graph.edgeSet, y e :=
        (Fintype.sum_equiv φ _ _ fun e ↦ by simp).symm
      rw [hsum]
      exact hysum

/-- **Real LP membership criterion for integral closures of powers of a weighted edge ideal**:
`monomial a 1 ∈ (G.edgeIdeal R ^ k).integralClosureIdeal` iff there exists
`y : G.graph.edgeSet → ℝ` with `0 ≤ y e`, `∑ e, G.edgeExponent e v * y e ≤ a v`, and
`k ≤ ∑ e, y e`. -/
theorem monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff [Finite V] (G : EdgeWeightedGraph V)
    [Fintype G.graph.edgeSet] (k : ℕ) (a : V →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∈ (G.edgeIdeal R ^ k).integralClosureIdeal ↔
      ∃ y : G.graph.edgeSet → ℝ,
        (∀ e, 0 ≤ y e) ∧
        (∀ v : V, ∑ e : G.graph.edgeSet, (G.edgeExponent e v : ℝ) * y e ≤ (a v : ℝ)) ∧
        (k : ℝ) ≤ ∑ e : G.graph.edgeSet, y e := by
  rw [(G.isMonomialIdeal_edgeIdeal R).monomial_mem_integralClosureIdeal_pow_iff k a]
  let φ := G.edgeEquivMinimalMonomialFinset (R := R)
  constructor
  · rintro ⟨y, hy0, hyle, hysum⟩
    refine ⟨fun e ↦ y (φ e), fun e ↦ hy0 (φ e), fun v ↦ ?_, ?_⟩
    · have hsum :
          ∑ e : G.graph.edgeSet, (G.edgeExponent e v : ℝ) * y (φ e) =
            ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), (g.1 v : ℝ) * y g :=
        Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [hsum]
      exact hyle v
    · have hsum : ∑ e : G.graph.edgeSet, y (φ e) =
          ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), y g :=
        Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [hsum]
      exact hysum
  · rintro ⟨y, hy0, hyle, hysum⟩
    refine ⟨fun g ↦ y (φ.symm g), fun g ↦ hy0 (φ.symm g), fun v ↦ ?_, ?_⟩
    · have hsum :
          ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), (g.1 v : ℝ) * y (φ.symm g) =
            ∑ e : G.graph.edgeSet, (G.edgeExponent e v : ℝ) * y e := by
        refine (Fintype.sum_equiv φ _ _ fun e ↦ ?_).symm
        simp [φ, edgeEquivMinimalMonomialFinset_val]
      rw [hsum]
      exact hyle v
    · have hsum : ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), y (φ.symm g) =
          ∑ e : G.graph.edgeSet, y e :=
        (Fintype.sum_equiv φ _ _ fun e ↦ by simp).symm
      rw [hsum]
      exact hysum

/-- **Newton polyhedron convex-combination criterion for weighted edge ideals**:
`monomial a 1 ∈ (G.edgeIdeal R).integralClosureIdeal` iff there exists a rational convex
combination `w : G.graph.edgeSet → ℚ` (`w ≥ 0`, `∑ e, w e = 1`) such that
`⌈∑ e, w e * G.edgeExponent e v⌉₊ ≤ a v` for all `v : V`. -/
theorem monomial_mem_integralClosureIdeal_edgeIdeal_iff_exists_convex [Finite V]
    (G : EdgeWeightedGraph V) [Fintype G.graph.edgeSet] (a : V →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∈ (G.edgeIdeal R).integralClosureIdeal ↔
      ∃ w : G.graph.edgeSet → ℚ,
        (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧
        ∀ v : V, ⌈∑ e, w e * (G.edgeExponent e v : ℚ)⌉₊ ≤ a v := by
  rw [(G.isMonomialIdeal_edgeIdeal R).monomial_mem_integralClosureIdeal_iff_exists_newtonPolyhedron]
  let φ := G.edgeEquivMinimalMonomialFinset (R := R)
  constructor
  · rintro ⟨q, hq, hqa⟩
    obtain ⟨w, hw0, hw1, hwq⟩ := (MvPolynomial.mem_newtonPolyhedron_iff (G.edgeIdeal R) q).mp hq
    refine ⟨fun e ↦ w (φ e), fun e ↦ hw0 (φ e), ?_, fun v ↦ ?_⟩
    · have hsum : ∑ e : G.graph.edgeSet, w (φ e) =
          ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), w g :=
        Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [hsum, hw1]
    · have hsum : ∑ e : G.graph.edgeSet, w (φ e) * (G.edgeExponent e v : ℚ) = q v := by
        rw [← hwq v]
        exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      rw [hsum]
      exact hqa v
  · rintro ⟨w, hw0, hw1, hwa⟩
    refine ⟨fun v ↦ ∑ e : G.graph.edgeSet, w e * (G.edgeExponent e v : ℚ),
      (MvPolynomial.mem_newtonPolyhedron_iff (G.edgeIdeal R) _).mpr ?_, fun v ↦ hwa v⟩
    refine ⟨fun g ↦ w (φ.symm g), fun g ↦ hw0 (φ.symm g), ?_, fun v ↦ ?_⟩
    · have hsum : ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal R), w (φ.symm g) =
          ∑ e : G.graph.edgeSet, w e :=
        (Fintype.sum_equiv φ _ _ fun e ↦ by simp).symm
      rw [hsum, hw1]
    · refine (Fintype.sum_equiv φ _ _ fun e ↦ ?_).symm
      simp [φ, edgeEquivMinimalMonomialFinset_val]

/-- A power `G.edgeIdeal R ^ k` is integrally closed iff every monic monomial in its integral
closure already lies in `G.edgeIdeal R ^ k`. -/
theorem isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial [Finite V]
    (G : EdgeWeightedGraph V) (k : ℕ) :
    (G.edgeIdeal R ^ k).IsIntegrallyClosedIdeal ↔
      ∀ a : V →₀ ℕ, MvPolynomial.monomial a (1 : R) ∈ (G.edgeIdeal R ^ k).integralClosureIdeal →
        MvPolynomial.monomial a (1 : R) ∈ G.edgeIdeal R ^ k := by
  rw [Ideal.isIntegrallyClosedIdeal_iff_le]
  have hmon : MvPolynomial.IsMonomialIdeal (G.edgeIdeal R ^ k).integralClosureIdeal :=
    (G.isMonomialIdeal_edgeIdeal R).isMonomialIdeal_integralClosureIdeal_pow k
  rw [← hmon.monomialUpperSet_subset_iff]
  rfl

/-- If the underlying graph `G.graph` is `⊥` (edgeless), then `G.edgeIdeal R` is integrally closed.
-/
theorem isIntegrallyClosedIdeal_edgeIdeal_of_eq_bot
    {G : EdgeWeightedGraph V} (h : G.graph = ⊥) :
    (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  rw [G.edgeIdeal_eq_bot_of_graph_eq_bot R h, Ideal.isIntegrallyClosedIdeal_bot_iff]
  infer_instance

/-- If the underlying graph `G.graph` is `⊥` (edgeless), then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_eq_bot
    {G : EdgeWeightedGraph V} (h : G.graph = ⊥) :
    (G.edgeIdeal R).IsNormalIdeal := by
  rw [Ideal.isNormalIdeal_iff]
  intro n hn
  rw [G.edgeIdeal_eq_bot_of_graph_eq_bot R h, Ideal.bot_pow (Nat.one_le_iff_ne_zero.mp hn),
    Ideal.isIntegrallyClosedIdeal_bot_iff]
  infer_instance

end LPAndNewtonBridges

/-! ### 4. Induced weighted subgraphs and weighted graph isomorphisms -/

section InducedSubgraphs

variable {V : Type*}

/-- The induced edge-weighted subgraph of `G` on a vertex subset `A : Set V`, with vertex type `A`
and inherited edge weights. -/
def induce (G : EdgeWeightedGraph V) (A : Set V) : EdgeWeightedGraph A where
  graph := G.graph.induce A
  weight := fun e ↦ G.weight ⟨e.1.map Subtype.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he⟩

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.induce`. -/
lemma induce_def (G : EdgeWeightedGraph V) (A : Set V) :
    G.induce A =
      { graph := G.graph.induce A
        weight := fun e ↦ G.weight ⟨e.1.map Subtype.val, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v => exact he⟩ } := rfl

/-- The underlying graph of `G.induce A` is `G.graph.induce A`. -/
@[simp, grind =]
lemma induce_graph (G : EdgeWeightedGraph V) (A : Set V) :
    (G.induce A).graph = G.graph.induce A := rfl

/-- Edge weights in `G.induce A` agree with the corresponding edge weights in `G`. -/
@[simp, grind =]
lemma induce_edgeWeight (G : EdgeWeightedGraph V) (A : Set V) {u v : A}
    (h : (G.induce A).graph.Adj u v) :
    (G.induce A).edgeWeight h = G.edgeWeight (u := u.1) (v := v.1) h := rfl

/-- The ambient induced edge-weighted subgraph of `G` on `A : Set V`, keeping the ambient vertex
type `V` and retaining only edges with both endpoints in `A`. -/
def induceAmbient (G : EdgeWeightedGraph V) (A : Set V) : EdgeWeightedGraph V where
  graph :=
    { Adj := fun u v ↦ u ∈ A ∧ v ∈ A ∧ G.graph.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.ne rfl⟩ }
  weight := fun e ↦ G.weight ⟨e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he.2.2⟩

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.induceAmbient`. -/
lemma induceAmbient_def (G : EdgeWeightedGraph V) (A : Set V) :
    G.induceAmbient A =
      { graph :=
          { Adj := fun u v ↦ u ∈ A ∧ v ∈ A ∧ G.graph.Adj u v
            symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
            loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.ne rfl⟩ }
        weight := fun e ↦ G.weight ⟨e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v => exact he.2.2⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.EdgeWeightedGraph.induceAmbient`. -/
@[simp, grind =]
lemma induceAmbient_adj (G : EdgeWeightedGraph V) (A : Set V) (u v : V) :
    (G.induceAmbient A).graph.Adj u v ↔ u ∈ A ∧ v ∈ A ∧ G.graph.Adj u v := Iff.rfl

/-- Edge weights in `G.induceAmbient A` agree with those in `G`. -/
@[simp, grind =]
lemma induceAmbient_edgeWeight (G : EdgeWeightedGraph V) (A : Set V) {u v : V}
    (h : (G.induceAmbient A).graph.Adj u v) :
    (G.induceAmbient A).edgeWeight h = G.edgeWeight h.2.2 := rfl

/-- The weighted edge ideal of `G.induceAmbient A` is contained in `G.edgeIdeal R`. -/
theorem edgeIdeal_induceAmbient_le (R : Type*) [CommSemiring R] (G : EdgeWeightedGraph V)
    (A : Set V) :
    (G.induceAmbient A).edgeIdeal R ≤ G.edgeIdeal R := by
  rw [edgeIdeal_def, edgeIdeal_def]
  refine Ideal.span_mono ?_
  rintro _ ⟨u, v, h, rfl⟩
  exact ⟨u, v, h.2.2, by rw [induceAmbient_edgeWeight]⟩

end InducedSubgraphs

section Isomorphisms

/-- An isomorphism between edge-weighted simple graphs `G` and `H`: an isomorphism of their
underlying simple graphs that preserves all edge weights. -/
structure Iso {V W : Type*} (G : EdgeWeightedGraph V) (H : EdgeWeightedGraph W) extends
    G.graph ≃g H.graph where
  /-- Edge weights are preserved under the underlying graph isomorphism. -/
  weight_eq : ∀ {u v : V} (h : G.graph.Adj u v),
    H.edgeWeight (toRelIso.map_rel_iff.mpr h) = G.edgeWeight h

namespace Iso

variable {V W U : Type*}

/-- Extensionality for edge-weighted graph isomorphisms. -/
@[ext]
theorem ext {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} {e₁ e₂ : G.Iso H}
    (h : ∀ v : V, e₁.toRelIso v = e₂.toRelIso v) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr
  exact RelIso.ext h

/-- Identity isomorphism on an edge-weighted graph `G`. -/
def refl (G : EdgeWeightedGraph V) : G.Iso G where
  toRelIso := SimpleGraph.Iso.refl
  weight_eq := fun _ ↦ rfl

@[simp, grind =]
lemma refl_toRelIso (G : EdgeWeightedGraph V) :
    (Iso.refl G).toRelIso = SimpleGraph.Iso.refl := rfl

/-- Inverse of an edge-weighted graph isomorphism `e : G.Iso H`. -/
def symm {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H) : H.Iso G where
  toRelIso := e.toRelIso.symm
  weight_eq := fun {u v} h ↦ by
    have h' : G.graph.Adj (e.toRelIso.symm u) (e.toRelIso.symm v) :=
      e.toRelIso.symm.map_rel_iff.mpr h
    have hw := e.weight_eq h'
    have hst : (⟨s(e.toRelIso (e.toRelIso.symm u), e.toRelIso (e.toRelIso.symm v)),
        e.toRelIso.map_rel_iff.mpr h'⟩ : H.graph.edgeSet) = ⟨s(u, v), h⟩ := by
      apply Subtype.ext
      simp
    rw [edgeWeight_def, hst, ← edgeWeight_def] at hw
    exact hw.symm

@[simp, grind =]
lemma symm_toRelIso {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H) :
    e.symm.toRelIso = e.toRelIso.symm := rfl

@[simp]
lemma symm_symm {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H) :
    e.symm.symm = e := by
  ext v
  rfl

/-- Composition of edge-weighted graph isomorphisms. -/
def trans {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} {K : EdgeWeightedGraph U}
    (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  weight_eq := fun {u v} h ↦ by
    have h₁ : H.graph.Adj (e₁.toRelIso u) (e₁.toRelIso v) := e₁.toRelIso.map_rel_iff.mpr h
    have h₂ : K.graph.Adj (e₂.toRelIso (e₁.toRelIso u)) (e₂.toRelIso (e₁.toRelIso v)) :=
      e₂.toRelIso.map_rel_iff.mpr h₁
    exact (e₂.weight_eq h₁).trans (e₁.weight_eq h)

@[simp, grind =]
lemma trans_toRelIso {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} {K : EdgeWeightedGraph U}
    (e₁ : G.Iso H) (e₂ : H.Iso K) :
    (e₁.trans e₂).toRelIso = e₁.toRelIso.trans e₂.toRelIso := rfl

/-- The induced equivalence on underlying edge sets `G.graph.edgeSet ≃ H.graph.edgeSet`. -/
def edgeSetEquiv {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H) :
    G.graph.edgeSet ≃ H.graph.edgeSet where
  toFun := fun x ↦ ⟨x.1.map e.toRelIso, by
    rcases x with ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ u v => exact e.toRelIso.map_rel_iff.mpr hx⟩
  invFun := fun y ↦ ⟨y.1.map e.toRelIso.symm, by
    rcases y with ⟨y, hy⟩
    induction y using Sym2.ind with
    | _ u v => exact e.toRelIso.symm.map_rel_iff.mpr hy⟩
  left_inv := fun ⟨x, _⟩ ↦ by
    apply Subtype.ext
    induction x using Sym2.ind with
    | _ u v => simp
  right_inv := fun ⟨y, _⟩ ↦ by
    apply Subtype.ext
    induction y using Sym2.ind with
    | _ u v => simp

@[simp, grind =]
lemma coe_edgeSetEquiv_apply {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H)
    (x : G.graph.edgeSet) :
    (e.edgeSetEquiv x : Sym2 W) = x.1.map e.toRelIso := rfl

@[simp, grind =]
lemma coe_edgeSetEquiv_symm_apply {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W}
    (e : G.Iso H) (y : H.graph.edgeSet) :
    (e.edgeSetEquiv.symm y : Sym2 V) = y.1.map e.toRelIso.symm := rfl

/-- `edgeSetEquiv` preserves edge weights. -/
theorem weight_edgeSetEquiv {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H)
    (x : G.graph.edgeSet) :
    H.weight (e.edgeSetEquiv x) = G.weight x := by
  rcases x with ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ u v => exact e.weight_eq hx

/-- Mapping `G.edgeIdeal R` along the polynomial renaming equivalence `MvPolynomial.renameEquiv`
induced by `e : G.Iso H` yields `H.edgeIdeal R`. -/
theorem map_edgeIdeal (R : Type*) [CommSemiring R] {G : EdgeWeightedGraph V}
    {H : EdgeWeightedGraph W} (e : G.Iso H) :
    (G.edgeIdeal R).map (MvPolynomial.renameEquiv R e.toEquiv).toRingHom = H.edgeIdeal R := by
  rw [edgeIdeal_def, edgeIdeal_def, Ideal.map_span]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred]
  constructor
  · rintro ⟨_, ⟨u, v, h, rfl⟩, rfl⟩
    refine ⟨e.toRelIso u, e.toRelIso v, e.toRelIso.map_rel_iff.mpr h, ?_⟩
    rw [e.weight_eq h]
    simp [MvPolynomial.renameEquiv_apply]
  · rintro ⟨u, v, h, rfl⟩
    have h' : G.graph.Adj (e.toRelIso.symm u) (e.toRelIso.symm v) :=
      e.toRelIso.symm.map_rel_iff.mpr h
    refine ⟨MvPolynomial.X (e.toRelIso.symm u) ^ (G.edgeWeight h' : ℕ) *
        MvPolynomial.X (e.toRelIso.symm v) ^ (G.edgeWeight h' : ℕ),
      ⟨e.toRelIso.symm u, e.toRelIso.symm v, h', rfl⟩, ?_⟩
    have hw : G.edgeWeight h' = H.edgeWeight h := e.symm.weight_eq h
    rw [hw]
    simp [MvPolynomial.renameEquiv_apply]

/-- Integral closedness of any power `G.edgeIdeal R ^ k` is invariant under weighted graph
isomorphism. -/
theorem isIntegrallyClosedIdeal_pow_iff (R : Type*) [CommRing R] {G : EdgeWeightedGraph V}
    {H : EdgeWeightedGraph W} (e : G.Iso H) (k : ℕ) :
    (G.edgeIdeal R ^ k).IsIntegrallyClosedIdeal ↔ (H.edgeIdeal R ^ k).IsIntegrallyClosedIdeal := by
  let φ : MvPolynomial V R ≃+* MvPolynomial W R :=
    (MvPolynomial.renameEquiv R e.toEquiv).toRingEquiv
  have hmap : (G.edgeIdeal R ^ k).map φ.toRingHom = H.edgeIdeal R ^ k := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ k) (e.map_edgeIdeal R)
  rw [← hmap]
  exact (Ideal.isIntegrallyClosedIdeal_map_iff φ (G.edgeIdeal R ^ k)).symm

/-- Integral closedness of `G.edgeIdeal R` is invariant under weighted graph isomorphism. -/
theorem isIntegrallyClosedIdeal_iff (R : Type*) [CommRing R] {G : EdgeWeightedGraph V}
    {H : EdgeWeightedGraph W} (e : G.Iso H) :
    (G.edgeIdeal R).IsIntegrallyClosedIdeal ↔ (H.edgeIdeal R).IsIntegrallyClosedIdeal := by
  simpa only [pow_one] using e.isIntegrallyClosedIdeal_pow_iff R 1

/-- Normality of `G.edgeIdeal R` is invariant under weighted graph isomorphism. -/
theorem isNormalIdeal_iff (R : Type*) [CommRing R] {G : EdgeWeightedGraph V}
    {H : EdgeWeightedGraph W} (e : G.Iso H) :
    (G.edgeIdeal R).IsNormalIdeal ↔ (H.edgeIdeal R).IsNormalIdeal := by
  let φ : MvPolynomial V R ≃+* MvPolynomial W R :=
    (MvPolynomial.renameEquiv R e.toEquiv).toRingEquiv
  have hmap : (G.edgeIdeal R).map φ.toRingHom = H.edgeIdeal R := e.map_edgeIdeal R
  rw [← hmap]
  exact (Ideal.isNormalIdeal_map_iff φ (G.edgeIdeal R)).symm

/-- `AllEdgesNonTrivial` is invariant under weighted graph isomorphism. -/
theorem allEdgesNonTrivial_iff {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W}
    (e : G.Iso H) :
    G.AllEdgesNonTrivial ↔ H.AllEdgesNonTrivial := by
  rw [EdgeWeightedGraph.allEdgesNonTrivial_iff, EdgeWeightedGraph.allEdgesNonTrivial_iff]
  constructor
  · intro h y
    have hxy := e.weight_edgeSetEquiv (e.edgeSetEquiv.symm y)
    rw [Equiv.apply_symm_apply] at hxy
    rw [hxy]
    exact h (e.edgeSetEquiv.symm y)
  · intro h x
    rw [← e.weight_edgeSetEquiv x]
    exact h (e.edgeSetEquiv x)

/-- `IsTriviallyWeighted` is invariant under weighted graph isomorphism. -/
theorem isTriviallyWeighted_iff {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W}
    (e : G.Iso H) :
    G.IsTriviallyWeighted ↔ H.IsTriviallyWeighted := by
  rw [EdgeWeightedGraph.isTriviallyWeighted_iff, EdgeWeightedGraph.isTriviallyWeighted_iff]
  constructor
  · intro h y
    have hxy := e.weight_edgeSetEquiv (e.edgeSetEquiv.symm y)
    rw [Equiv.apply_symm_apply] at hxy
    rw [hxy]
    exact h (e.edgeSetEquiv.symm y)
  · intro h x
    rw [← e.weight_edgeSetEquiv x]
    exact h (e.edgeSetEquiv x)

/-- Bijection between the sets of non-trivially weighted edges induced by `e : G.Iso H`. -/
def nonTrivialEdgeSetEquiv {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W} (e : G.Iso H) :
    G.nonTrivialEdgeSet ≃ H.nonTrivialEdgeSet where
  toFun := fun x ↦ ⟨e.edgeSetEquiv x.1, by
    rw [mem_nonTrivialEdgeSet_iff, e.weight_edgeSetEquiv]
    exact x.2⟩
  invFun := fun y ↦ ⟨e.edgeSetEquiv.symm y.1, by
    have hxy := e.weight_edgeSetEquiv (e.edgeSetEquiv.symm y.1)
    rw [Equiv.apply_symm_apply] at hxy
    rw [mem_nonTrivialEdgeSet_iff, ← hxy]
    exact y.2⟩
  left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.edgeSetEquiv.symm_apply_apply x)
  right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.edgeSetEquiv.apply_symm_apply y)

@[simp, grind =]
lemma coe_nonTrivialEdgeSetEquiv_apply {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W}
    (e : G.Iso H) (x : G.nonTrivialEdgeSet) :
    (e.nonTrivialEdgeSetEquiv x : H.graph.edgeSet) = e.edgeSetEquiv x.1 := rfl

@[simp, grind =]
lemma coe_nonTrivialEdgeSetEquiv_symm_apply {G : EdgeWeightedGraph V} {H : EdgeWeightedGraph W}
    (e : G.Iso H) (y : H.nonTrivialEdgeSet) :
    (e.nonTrivialEdgeSetEquiv.symm y : G.graph.edgeSet) = e.edgeSetEquiv.symm y.1 := rfl

end Iso

end Isomorphisms

end EdgeWeightedGraph

end SimpleGraph

end Papers.arxiv_2308_06016

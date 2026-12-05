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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2308_06016.Basic

/-!
# Integral Closure of Edge Ideals of Edge-Weighted Graphs

This module characterizes integrally closed edge ideals of edge-weighted simple graphs
`SimpleGraph.EdgeWeightedGraph V` over a commutative integral domain `R` with `[Finite V]`.
Specifically, we prove that weighted graphs with at most one non-trivially weighted edge have
integrally closed edge ideals, that integral closedness of powers and normality pass to induced
weighted subgraphs, that the three non-trivially weighted forbidden graphs `pathGraph 3`,
`twoDisjointEdges`, and `cycleGraph 3` fail to be integrally closed, and that `G.edgeIdeal R` is
integrally closed if and only if `G` contains none of those three forbidden induced weighted
subgraphs.

## Main declarations

- `SimpleGraph.twoDisjointEdges`, `SimpleGraph.twoDisjointEdges_def`,
  `SimpleGraph.twoDisjointEdges_adj`: the disjoint union $P_2 \sqcup P_2$ on `Fin 4`.
- `EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_of_subsingleton_nonTrivialEdgeSet`:
  edge ideals of weighted graphs with at most one non-trivially weighted edge are integrally closed.
- `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induce_pow`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow_iff_induce`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_induce`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_induceAmbient`: hereditary permanence of
  integral closedness of powers and normality under taking induced weighted subgraphs.
- `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_pathGraph_three`,
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_twoDisjointEdges`,
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_cycleGraph_three`: failure of integral
  closedness for the three non-trivially weighted forbidden graphs.
- `SimpleGraph.EdgeWeightedGraph.HasForbiddenInducedSubgraph`,
  `SimpleGraph.EdgeWeightedGraph.hasForbiddenInducedSubgraph_def`,
  `SimpleGraph.EdgeWeightedGraph.hasForbiddenInducedSubgraph_iff`,
  `SimpleGraph.EdgeWeightedGraph.not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair`,
  `SimpleGraph.EdgeWeightedGraph.Iso.hasForbiddenInducedSubgraph_iff`: the forbidden induced
  weighted subgraph predicate and its edge-pair characterization.
- `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_of_hasForbiddenInducedSubgraph`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_iff`: full forbidden induced
  subgraph characterization of integrally closed weighted edge ideals.

## Source correspondence

Corresponds to Section 3 of `arXiv:2308.06016` (`main.tex`,
lines 483–786):

- `\label{trivial}`:
  `EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_of_subsingleton_nonTrivialEdgeSet`.
- `\label{subgraph}`:
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induce_pow`,
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow`.
- `\label{induced graph}`:
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_induce`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_induceAmbient`.
- `\label{3subgraph}` (`\label{3subgraph-1}`):
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_pathGraph_three`,
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_twoDisjointEdges`,
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_cycleGraph_three`.
- `\label{not closed}`:
  `SimpleGraph.EdgeWeightedGraph.not_isIntegrallyClosedIdeal_of_hasForbiddenInducedSubgraph`.
- `\label{main}`:
  `SimpleGraph.EdgeWeightedGraph.isIntegrallyClosedIdeal_edgeIdeal_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace SimpleGraph

open _root_.SimpleGraph

/-- The disjoint union of two single-edge paths ($P_2 \sqcup P_2$) on `Fin 4`, with edges
`{0, 1}` and `{2, 3}`. -/
def twoDisjointEdges : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional formula for `SimpleGraph.twoDisjointEdges`. -/
lemma twoDisjointEdges_def :
    twoDisjointEdges =
      { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.twoDisjointEdges`. -/
@[simp, grind =]
lemma twoDisjointEdges_adj (u v : Fin 4) :
    twoDisjointEdges.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

namespace EdgeWeightedGraph

/-! ### 1. Graphs with at most one non-trivially weighted edge -/

section AtMostOneNonTrivialEdge

variable {V R : Type*} [CommRing R] [IsDomain R]

private lemma one_le_of_pos_weight_mem {G : EdgeWeightedGraph V} [Fintype G.graph.edgeSet]
    {a : V →₀ ℕ} {w : G.graph.edgeSet → ℚ} (hw0 : ∀ e, 0 ≤ w e)
    (hwa : ∀ v : V, ⌈∑ e, w e * (G.edgeExponent e v : ℚ)⌉₊ ≤ a v)
    {e : G.graph.edgeSet} (hwe : 0 < w e) {v : V} (hv : v ∈ e.1) : 1 ≤ a v := by
  have hterm : 0 < w e * (G.edgeExponent e v : ℚ) := by
    rw [G.edgeExponent_apply_of_mem hv]
    exact mul_pos hwe (Nat.cast_pos.mpr (G.weight e).pos)
  have hle : w e * (G.edgeExponent e v : ℚ) ≤ ∑ e', w e' * (G.edgeExponent e' v : ℚ) :=
    Finset.single_le_sum
      (fun e' _ ↦ mul_nonneg (hw0 e') (Nat.cast_nonneg _)) (Finset.mem_univ e)
  exact (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (lt_of_lt_of_le hterm hle))).trans (hwa v)

private lemma monomial_mem_edgeIdeal_of_weight_eq_one {G : EdgeWeightedGraph V}
    [Fintype G.graph.edgeSet] {a : V →₀ ℕ} {w : G.graph.edgeSet → ℚ} (hw0 : ∀ e, 0 ≤ w e)
    (hwa : ∀ v : V, ⌈∑ e, w e * (G.edgeExponent e v : ℚ)⌉₊ ≤ a v)
    {e₀ : G.graph.edgeSet} (he₀ : w e₀ = 1) :
    MvPolynomial.monomial a (1 : R) ∈ G.edgeIdeal R := by
  have hle : ∀ v : V, G.edgeExponent e₀ v ≤ a v := fun v ↦ by
    have hterm : (G.edgeExponent e₀ v : ℚ) ≤ ∑ e, w e * (G.edgeExponent e v : ℚ) := by
      have h1 : (G.edgeExponent e₀ v : ℚ) = w e₀ * (G.edgeExponent e₀ v : ℚ) := by
        rw [he₀, one_mul]
      rw [h1]
      exact Finset.single_le_sum
        (fun e _ ↦ mul_nonneg (hw0 e) (Nat.cast_nonneg _)) (Finset.mem_univ e₀)
    have hceil : G.edgeExponent e₀ v ≤ ⌈∑ e, w e * (G.edgeExponent e v : ℚ)⌉₊ := by
      rw [← Nat.cast_le (α := ℚ)]
      exact hterm.trans (Nat.le_ceil _)
    exact hceil.trans (hwa v)
  rcases e₀ with ⟨e₀, he₀_adj⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hadj : G.graph.Adj u v := he₀_adj
    rw [G.monomial_mem_edgeIdeal_iff R a]
    refine ⟨u, v, hadj, ?_, ?_⟩
    · have hu := hle u
      rw [G.edgeExponent_apply_of_mem (Sym2.mem_mk_left u v)] at hu
      rwa [edgeWeight_def]
    · have hv := hle v
      rw [G.edgeExponent_apply_of_mem (Sym2.mem_mk_right u v)] at hv
      rwa [edgeWeight_def]

private lemma monomial_mem_edgeIdeal_of_trivial_pos {G : EdgeWeightedGraph V}
    [Fintype G.graph.edgeSet] {a : V →₀ ℕ} {w : G.graph.edgeSet → ℚ} (hw0 : ∀ e, 0 ≤ w e)
    (hwa : ∀ v : V, ⌈∑ e, w e * (G.edgeExponent e v : ℚ)⌉₊ ≤ a v)
    {e : G.graph.edgeSet} (hpos : 0 < w e) (hw_eq : (G.weight e : ℕ) = 1) :
    MvPolynomial.monomial a (1 : R) ∈ G.edgeIdeal R := by
  rcases e with ⟨e, he_adj⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.graph.Adj u v := he_adj
    rw [G.monomial_mem_edgeIdeal_iff R a]
    refine ⟨u, v, hadj, ?_, ?_⟩
    · rw [edgeWeight_def, hw_eq]
      exact one_le_of_pos_weight_mem hw0 hwa hpos (Sym2.mem_mk_left u v)
    · rw [edgeWeight_def, hw_eq]
      exact one_le_of_pos_weight_mem hw0 hwa hpos (Sym2.mem_mk_right u v)

private lemma exists_ne_pos_of_sum_eq_one {α : Type*} [Fintype α]
    {w : α → ℚ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hne1 : ∀ e, w e ≠ 1) :
    ∃ e₁ e₂ : α, e₁ ≠ e₂ ∧ 0 < w e₁ ∧ 0 < w e₂ := by
  classical
  have hsum_ne : ∑ e ∈ (Finset.univ : Finset α), w e ≠ 0 := by rw [hw1]; exact one_ne_zero
  obtain ⟨e₁, _, he₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have he₁_pos : 0 < w e₁ := lt_of_le_of_ne (hw0 e₁) (Ne.symm he₁_ne)
  have he₁_lt : w e₁ < 1 := by
    have hle : w e₁ ≤ 1 := by
      rw [← hw1]
      exact Finset.single_le_sum (fun e _ ↦ hw0 e) (Finset.mem_univ e₁)
    exact lt_of_le_of_ne hle (hne1 e₁)
  have hrest_ne : ∑ e ∈ Finset.univ.erase e₁, w e ≠ 0 := by
    have hadd : ∑ e ∈ Finset.univ.erase e₁, w e + w e₁ = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ e₁), hw1]
    intro h0
    rw [h0, zero_add] at hadd
    exact he₁_lt.ne hadd
  obtain ⟨e₂, he₂_mem, he₂_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest_ne
  exact ⟨e₁, e₂, (Finset.mem_erase.mp he₂_mem).1.symm, he₁_pos,
    lt_of_le_of_ne (hw0 e₂) (Ne.symm he₂_ne)⟩

/-- Over a commutative integral domain `R` and a finite vertex type `V`, if an edge-weighted graph
`G` has at most one edge of weight at least `2`, then its weighted edge ideal `G.edgeIdeal R` is
integrally closed. -/
theorem isIntegrallyClosedIdeal_edgeIdeal_of_subsingleton_nonTrivialEdgeSet
    [Finite V] {G : EdgeWeightedGraph V} (h : G.nonTrivialEdgeSet.Subsingleton) :
    (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  classical
  have := Fintype.ofFinite G.graph.edgeSet
  rw [← pow_one (G.edgeIdeal R), G.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial 1]
  intro a ha
  rw [pow_one] at ha ⊢
  obtain ⟨w, hw0, hw1, hwa⟩ :=
    (G.monomial_mem_integralClosureIdeal_edgeIdeal_iff_exists_convex a).mp ha
  by_cases h1 : ∃ e₀, w e₀ = 1
  · obtain ⟨e₀, he₀⟩ := h1
    exact monomial_mem_edgeIdeal_of_weight_eq_one hw0 hwa he₀
  · push Not at h1
    obtain ⟨e₁, e₂, hne, hpos₁, hpos₂⟩ := exists_ne_pos_of_sum_eq_one hw0 hw1 h1
    by_cases hnt₁ : e₁ ∈ G.nonTrivialEdgeSet
    · have hnt₂ : e₂ ∉ G.nonTrivialEdgeSet := fun h2 ↦ hne (h hnt₁ h2)
      rw [mem_nonTrivialEdgeSet_iff] at hnt₂
      exact monomial_mem_edgeIdeal_of_trivial_pos hw0 hwa hpos₂
        (by have := (G.weight e₂).pos; omega)
    · rw [mem_nonTrivialEdgeSet_iff] at hnt₁
      exact monomial_mem_edgeIdeal_of_trivial_pos hw0 hwa hpos₁
        (by have := (G.weight e₁).pos; omega)

end AtMostOneNonTrivialEdge

/-! ### 2. Hereditary permanence for induced weighted subgraphs -/

section InducedSubgraphPermanence

variable {V R : Type*} [CommRing R] [IsDomain R]

private def induceEdgeEmbedding (G : EdgeWeightedGraph V) (A : Set V) :
    (G.induce A).graph.edgeSet ↪ G.graph.edgeSet where
  toFun e := ⟨e.1.map Subtype.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he⟩
  inj' := fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦ by
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)

private lemma induceEdgeEmbedding_weight (G : EdgeWeightedGraph V) (A : Set V)
    (e : (G.induce A).graph.edgeSet) :
    G.weight (induceEdgeEmbedding G A e) = (G.induce A).weight e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (G.induce A).graph.Adj u v := he
    exact (G.induce_edgeWeight A hadj).symm

private lemma edgeExponent_induceEdgeEmbedding_val (G : EdgeWeightedGraph V) (A : Set V)
    (e : (G.induce A).graph.edgeSet) (u : A) :
    G.edgeExponent (induceEdgeEmbedding G A e) u.1 = (G.induce A).edgeExponent e u := by
  have hmem_iff : u.1 ∈ (induceEdgeEmbedding G A e).1 ↔ u ∈ e.1 := by
    change u.1 ∈ e.1.map Subtype.val ↔ u ∈ e.1
    simp only [Sym2.mem_map, Subtype.val_inj, exists_eq_right]
  by_cases hu : u ∈ e.1
  · rw [G.edgeExponent_apply_of_mem (hmem_iff.mpr hu), (G.induce A).edgeExponent_apply_of_mem hu,
      induceEdgeEmbedding_weight]
  · rw [G.edgeExponent_apply_of_notMem (fun h ↦ hu (hmem_iff.mp h)),
      (G.induce A).edgeExponent_apply_of_notMem hu]

private lemma edgeExponent_induceEdgeEmbedding_of_notMem (G : EdgeWeightedGraph V) (A : Set V)
    (e : (G.induce A).graph.edgeSet) {v : V} (hv : v ∉ A) :
    G.edgeExponent (induceEdgeEmbedding G A e) v = 0 := by
  refine G.edgeExponent_apply_of_notMem ?_
  change v ∉ e.1.map Subtype.val
  rw [Sym2.mem_map]
  rintro ⟨u, _, rfl⟩
  exact hv u.2

private noncomputable def induceEdgeEquivAmbient (G : EdgeWeightedGraph V) (A : Set V) :
    (G.induce A).graph.edgeSet ≃ (G.induceAmbient A).graph.edgeSet :=
  Equiv.ofBijective
    (fun e ↦ ⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨u.2, v.2, he⟩⟩)
    ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦
      Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)),
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : u ∈ A ∧ v ∈ A ∧ G.graph.Adj u v := he
        exact ⟨⟨s(⟨u, hadj.1⟩, ⟨v, hadj.2.1⟩), hadj.2.2⟩, rfl⟩⟩

private lemma induceEdgeEquivAmbient_weight (G : EdgeWeightedGraph V) (A : Set V)
    (e : (G.induce A).graph.edgeSet) :
    (G.induceAmbient A).weight (induceEdgeEquivAmbient G A e) = (G.induce A).weight e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (G.induce A).graph.Adj u v := he
    have hadjA : (G.induceAmbient A).graph.Adj u.1 v.1 := ⟨u.2, v.2, hadj⟩
    change (G.induceAmbient A).edgeWeight hadjA = (G.induce A).edgeWeight hadj
    rw [G.induceAmbient_edgeWeight A hadjA, G.induce_edgeWeight A hadj]

private lemma edgeExponent_induceEdgeEquivAmbient_val (G : EdgeWeightedGraph V) (A : Set V)
    (e : (G.induce A).graph.edgeSet) (u : A) :
    (G.induceAmbient A).edgeExponent (induceEdgeEquivAmbient G A e) u.1 =
      (G.induce A).edgeExponent e u := by
  have hmem_iff : u.1 ∈ (induceEdgeEquivAmbient G A e).1 ↔ u ∈ e.1 := by
    change u.1 ∈ e.1.map Subtype.val ↔ u ∈ e.1
    simp only [Sym2.mem_map, Subtype.val_inj, exists_eq_right]
  by_cases hu : u ∈ e.1
  · rw [(G.induceAmbient A).edgeExponent_apply_of_mem (hmem_iff.mpr hu),
      (G.induce A).edgeExponent_apply_of_mem hu, induceEdgeEquivAmbient_weight]
  · rw [(G.induceAmbient A).edgeExponent_apply_of_notMem (fun h ↦ hu (hmem_iff.mp h)),
      (G.induce A).edgeExponent_apply_of_notMem hu]

private lemma edgeExponent_induceAmbient_of_notMem (G : EdgeWeightedGraph V) (A : Set V)
    (e : (G.induceAmbient A).graph.edgeSet) {v : V} (hv : v ∉ A) :
    (G.induceAmbient A).edgeExponent e v = 0 := by
  refine (G.induceAmbient A).edgeExponent_apply_of_notMem ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff]
    rintro (rfl | rfl)
    · exact hv he.1
    · exact hv he.2.1

/-- Over a commutative integral domain `R` and a finite vertex type `V`, if the `k`-th power
`G.edgeIdeal R ^ k` is integrally closed, then so is `((G.induce A).edgeIdeal R) ^ k` for every
vertex subset `A : Set V`. -/
theorem isIntegrallyClosedIdeal_edgeIdeal_induce_pow [Finite V] {G : EdgeWeightedGraph V} {k : ℕ}
    (A : Set V) (hG : (G.edgeIdeal R ^ k).IsIntegrallyClosedIdeal) :
    ((G.induce A).edgeIdeal R ^ k).IsIntegrallyClosedIdeal := by
  classical
  let H := G.induce A
  have := Fintype.ofFinite G.graph.edgeSet
  have := Fintype.ofFinite H.graph.edgeSet
  let ι := induceEdgeEmbedding G A
  rw [H.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial k]
  intro a ha
  obtain ⟨y, hy0, hyle, hysum⟩ :=
    (H.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k a).mp ha
  let a' : V →₀ ℕ := Finsupp.mapDomain Subtype.val a
  let y' : G.graph.edgeSet → ℝ := Function.extend ι y 0
  have hy'0 : ∀ e, 0 ≤ y' e := fun e ↦ by
    by_cases he : ∃ e₀, ι e₀ = e
    · obtain ⟨e₀, rfl⟩ := he
      simp only [y', ι.injective.extend_apply]
      exact hy0 e₀
    · simp only [y', Function.extend_apply' _ _ _ he, Pi.zero_apply, le_refl]
  have hy'_zero : ∀ e : G.graph.edgeSet, e ∉ Finset.univ.image ι → y' e = 0 := fun e he ↦ by
    have hnot : ¬ ∃ e₀, ι e₀ = e := fun ⟨e₀, h⟩ ↦
      he (Finset.mem_image.mpr ⟨e₀, Finset.mem_univ e₀, h⟩)
    simp only [y', Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
  have ha'_val : ∀ u : A, a' u.1 = a u := fun u ↦
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective a u
  have ha'_notMem : ∀ v : V, v ∉ A → a' v = 0 := fun v hv ↦
    Finsupp.mapDomain_of_notMem_range a v fun ⟨u, h⟩ ↦ hv (h ▸ u.2)
  have ha'_ic : MvPolynomial.monomial a' (1 : R) ∈ (G.edgeIdeal R ^ k).integralClosureIdeal := by
    rw [G.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k a']
    refine ⟨y', hy'0, fun v ↦ ?_, ?_⟩
    · have hsum_eq :
          ∑ e : G.graph.edgeSet, (G.edgeExponent e v : ℝ) * y' e =
            ∑ e₀ : H.graph.edgeSet, (G.edgeExponent (ι e₀) v : ℝ) * y e₀ := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))
          (fun e _ he ↦ by rw [hy'_zero e he, mul_zero]),
          Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]
        exact Finset.sum_congr rfl fun e₀ _ ↦ by simp only [y', ι.injective.extend_apply]
      rw [hsum_eq]
      by_cases hv : v ∈ A
      · let u : A := ⟨v, hv⟩
        have hcongr :
            ∑ e₀ : H.graph.edgeSet, (G.edgeExponent (ι e₀) v : ℝ) * y e₀ =
              ∑ e₀ : H.graph.edgeSet, (H.edgeExponent e₀ u : ℝ) * y e₀ :=
          Finset.sum_congr rfl fun e₀ _ ↦ by rw [edgeExponent_induceEdgeEmbedding_val G A e₀ u]
        rw [hcongr]
        exact (hyle u).trans (by rw [← ha'_val u])
      · rw [Finset.sum_eq_zero fun e₀ _ ↦ by
          rw [edgeExponent_induceEdgeEmbedding_of_notMem G A e₀ hv, Nat.cast_zero, zero_mul]]
        exact Nat.cast_nonneg _
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))
        (fun e _ he ↦ hy'_zero e he),
        Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]
      simpa only [y', ι.injective.extend_apply] using hysum
  rw [(Ideal.isIntegrallyClosedIdeal_iff _).mp hG] at ha'_ic
  obtain ⟨z, hzle, hzsum⟩ := (G.monomial_mem_edgeIdeal_pow_iff k a').mp ha'_ic
  have hz_zero : ∀ e : G.graph.edgeSet, e ∉ Finset.univ.image ι → z e = 0 := fun e he ↦ by
    by_contra hne
    have hpos : 1 ≤ z e := Nat.pos_of_ne_zero hne
    have hmemA : ∀ v ∈ e.1, v ∈ A := fun v hv ↦ by
      by_contra hvA
      have hge1 : 1 ≤ G.edgeExponent e v * z e := by
        rw [G.edgeExponent_apply_of_mem hv]
        exact Nat.mul_pos (G.weight e).pos hpos
      have hle_sum : G.edgeExponent e v * z e ≤ ∑ e', G.edgeExponent e' v * z e' :=
        Finset.single_le_sum (f := fun e' ↦ G.edgeExponent e' v * z e')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
      have hle_a' : 1 ≤ a' v := (hge1.trans hle_sum).trans (hzle v)
      rw [ha'_notMem v hvA] at hle_a'
      omega
    rcases e with ⟨e, he_adj⟩
    induction e using Sym2.ind with
    | _ x y =>
      let e₀ : H.graph.edgeSet :=
        ⟨s(⟨x, hmemA x (Sym2.mem_mk_left x y)⟩, ⟨y, hmemA y (Sym2.mem_mk_right x y)⟩), he_adj⟩
      exact he (Finset.mem_image.mpr ⟨e₀, Finset.mem_univ e₀, rfl⟩)
  rw [H.monomial_mem_edgeIdeal_pow_iff k a]
  refine ⟨fun e₀ ↦ z (ι e₀), fun u ↦ ?_, ?_⟩
  · have hsum_eq :
        ∑ e₀ : H.graph.edgeSet, H.edgeExponent e₀ u * z (ι e₀) =
          ∑ e ∈ Finset.univ.image ι, G.edgeExponent e u.1 * z e := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]
      exact Finset.sum_congr rfl fun e₀ _ ↦ by rw [edgeExponent_induceEdgeEmbedding_val G A e₀ u]
    rw [hsum_eq]
    exact ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (hzle u.1)).trans
      (le_of_eq (ha'_val u))
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))
      (fun e _ he ↦ hz_zero e he),
      Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)] at hzsum
    exact hzsum

private lemma monomial_mem_edgeIdeal_induceAmbient_pow_iff [Finite V] (G : EdgeWeightedGraph V)
    (A : Set V) (k : ℕ) (a : V →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∈ (G.induceAmbient A).edgeIdeal R ^ k ↔
      MvPolynomial.monomial (a.comapDomain Subtype.val Subtype.val_injective.injOn) (1 : R) ∈
        (G.induce A).edgeIdeal R ^ k := by
  classical
  let H := G.induce A
  let HA := G.induceAmbient A
  have := Fintype.ofFinite H.graph.edgeSet
  have := Fintype.ofFinite HA.graph.edgeSet
  let ψ := induceEdgeEquivAmbient G A
  rw [HA.monomial_mem_edgeIdeal_pow_iff k a, H.monomial_mem_edgeIdeal_pow_iff k]
  constructor
  · rintro ⟨y, hyle, hysum⟩
    refine ⟨fun e ↦ y (ψ e), fun u ↦ ?_, (Fintype.sum_equiv ψ _ _ fun _ ↦ rfl).trans_ge hysum⟩
    have hsum : ∑ e : H.graph.edgeSet, H.edgeExponent e u * y (ψ e) =
        ∑ e' : HA.graph.edgeSet, HA.edgeExponent e' u.1 * y e' :=
      Fintype.sum_equiv ψ _ _ fun e ↦ by rw [edgeExponent_induceEdgeEquivAmbient_val G A e u]
    rw [hsum, Finsupp.comapDomain_apply]
    exact hyle u.1
  · rintro ⟨y, hyle, hysum⟩
    refine ⟨fun e' ↦ y (ψ.symm e'), fun v ↦ ?_,
      (Fintype.sum_equiv ψ _ _ fun e ↦ by rw [Equiv.symm_apply_apply]).symm.trans_ge hysum⟩
    by_cases hv : v ∈ A
    · let u : A := ⟨v, hv⟩
      have hsum : ∑ e' : HA.graph.edgeSet, HA.edgeExponent e' v * y (ψ.symm e') =
          ∑ e : H.graph.edgeSet, H.edgeExponent e u * y e :=
        (Fintype.sum_equiv ψ _ _ fun e ↦ by
          rw [Equiv.symm_apply_apply, edgeExponent_induceEdgeEquivAmbient_val G A e u]).symm
      rw [hsum]
      simpa only [Finsupp.comapDomain_apply] using hyle u
    · rw [Finset.sum_eq_zero fun e' _ ↦ by
        rw [edgeExponent_induceAmbient_of_notMem G A e' hv, zero_mul]]
      exact Nat.zero_le _

private lemma monomial_mem_integralClosureIdeal_induceAmbient_pow_iff [Finite V]
    (G : EdgeWeightedGraph V) (A : Set V) (k : ℕ) (a : V →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∈ ((G.induceAmbient A).edgeIdeal R ^ k).integralClosureIdeal ↔
      MvPolynomial.monomial (a.comapDomain Subtype.val Subtype.val_injective.injOn) (1 : R) ∈
        ((G.induce A).edgeIdeal R ^ k).integralClosureIdeal := by
  classical
  let H := G.induce A
  let HA := G.induceAmbient A
  have := Fintype.ofFinite H.graph.edgeSet
  have := Fintype.ofFinite HA.graph.edgeSet
  let ψ := induceEdgeEquivAmbient G A
  rw [HA.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k a,
    H.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k]
  constructor
  · rintro ⟨y, hy0, hyle, hysum⟩
    refine ⟨fun e ↦ y (ψ e), fun e ↦ hy0 (ψ e), fun u ↦ ?_,
      (Fintype.sum_equiv ψ _ _ fun _ ↦ rfl).trans_ge hysum⟩
    have hsum : ∑ e : H.graph.edgeSet, (H.edgeExponent e u : ℝ) * y (ψ e) =
        ∑ e' : HA.graph.edgeSet, (HA.edgeExponent e' u.1 : ℝ) * y e' :=
      Fintype.sum_equiv ψ _ _ fun e ↦ by rw [edgeExponent_induceEdgeEquivAmbient_val G A e u]
    rw [hsum, Finsupp.comapDomain_apply]
    exact hyle u.1
  · rintro ⟨y, hy0, hyle, hysum⟩
    refine ⟨fun e' ↦ y (ψ.symm e'), fun e' ↦ hy0 (ψ.symm e'), fun v ↦ ?_,
      (Fintype.sum_equiv ψ _ _ fun e ↦ by rw [Equiv.symm_apply_apply]).symm.trans_ge hysum⟩
    by_cases hv : v ∈ A
    · let u : A := ⟨v, hv⟩
      have hsum : ∑ e' : HA.graph.edgeSet, (HA.edgeExponent e' v : ℝ) * y (ψ.symm e') =
          ∑ e : H.graph.edgeSet, (H.edgeExponent e u : ℝ) * y e :=
        (Fintype.sum_equiv ψ _ _ fun e ↦ by
          rw [Equiv.symm_apply_apply, edgeExponent_induceEdgeEquivAmbient_val G A e u]).symm
      rw [hsum]
      simpa only [Finsupp.comapDomain_apply] using hyle u
    · rw [Finset.sum_eq_zero fun e' _ ↦ by
        rw [edgeExponent_induceAmbient_of_notMem G A e' hv, Nat.cast_zero, zero_mul]]
      exact Nat.cast_nonneg _

/-- Over a commutative integral domain `R` and a finite vertex type `V`, integral closedness of the
`k`-th power of the ambient induced subgraph `G.induceAmbient A` is equivalent to integral
closedness of the `k`-th power of the subtype induced subgraph `G.induce A`. -/
theorem isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow_iff_induce [Finite V]
    (G : EdgeWeightedGraph V) (A : Set V) (k : ℕ) :
    ((G.induceAmbient A).edgeIdeal R ^ k).IsIntegrallyClosedIdeal ↔
      ((G.induce A).edgeIdeal R ^ k).IsIntegrallyClosedIdeal := by
  rw [(G.induceAmbient A).isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial k,
    (G.induce A).isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial k]
  constructor
  · intro h b hb
    let a : V →₀ ℕ := Finsupp.mapDomain Subtype.val b
    have hcomap : a.comapDomain Subtype.val Subtype.val_injective.injOn = b := by
      ext u
      rw [Finsupp.comapDomain_apply]
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective b u
    have ha : MvPolynomial.monomial a (1 : R) ∈
        ((G.induceAmbient A).edgeIdeal R ^ k).integralClosureIdeal := by
      rw [monomial_mem_integralClosureIdeal_induceAmbient_pow_iff G A k a, hcomap]
      exact hb
    have hmem := h a ha
    rwa [monomial_mem_edgeIdeal_induceAmbient_pow_iff G A k a, hcomap] at hmem
  · intro h a ha
    rw [monomial_mem_integralClosureIdeal_induceAmbient_pow_iff G A k a] at ha
    rw [monomial_mem_edgeIdeal_induceAmbient_pow_iff G A k a]
    exact h _ ha

/-- Over a commutative integral domain `R` and a finite vertex type `V`, if `G.edgeIdeal R ^ k` is
integrally closed, then so is `((G.induceAmbient A).edgeIdeal R) ^ k` for every `A : Set V`. -/
theorem isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow [Finite V] {G : EdgeWeightedGraph V}
    {k : ℕ} (A : Set V) (hG : (G.edgeIdeal R ^ k).IsIntegrallyClosedIdeal) :
    ((G.induceAmbient A).edgeIdeal R ^ k).IsIntegrallyClosedIdeal :=
  (isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow_iff_induce G A k).mpr
    (isIntegrallyClosedIdeal_edgeIdeal_induce_pow A hG)

/-- Over a commutative integral domain `R` and a finite vertex type `V`, if `G.edgeIdeal R` is a
normal ideal, then so is `(G.induce A).edgeIdeal R` for every `A : Set V`. -/
theorem isNormalIdeal_edgeIdeal_induce [Finite V] {G : EdgeWeightedGraph V}
    (A : Set V) (hG : (G.edgeIdeal R).IsNormalIdeal) :
    ((G.induce A).edgeIdeal R).IsNormalIdeal := by
  rw [Ideal.isNormalIdeal_iff] at hG ⊢
  exact fun n hn ↦ isIntegrallyClosedIdeal_edgeIdeal_induce_pow A (hG n hn)

/-- Over a commutative integral domain `R` and a finite vertex type `V`, if `G.edgeIdeal R` is a
normal ideal, then so is `(G.induceAmbient A).edgeIdeal R` for every `A : Set V`. -/
theorem isNormalIdeal_edgeIdeal_induceAmbient [Finite V] {G : EdgeWeightedGraph V}
    (A : Set V) (hG : (G.edgeIdeal R).IsNormalIdeal) :
    ((G.induceAmbient A).edgeIdeal R).IsNormalIdeal := by
  rw [Ideal.isNormalIdeal_iff] at hG ⊢
  exact fun n hn ↦ isIntegrallyClosedIdeal_edgeIdeal_induceAmbient_pow A (hG n hn)

end InducedSubgraphPermanence

/-! ### 3. Forbidden induced weighted subgraphs -/

section ForbiddenSubgraphs

private lemma not_isIntegrallyClosedIdeal_of_double_eq_add_edgeExponent
    {V R : Type*} [CommRing R] {G : EdgeWeightedGraph V}
    {a b : V →₀ ℕ} {e₁ e₂ : G.graph.edgeSet}
    (hnot : MvPolynomial.monomial a (1 : R) ∉ G.edgeIdeal R)
    (hadd : a + a = G.edgeExponent e₁ + G.edgeExponent e₂ + b) :
    ¬ (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  intro hic
  have hsq : MvPolynomial.monomial a (1 : R) ^ 2 ∈ G.edgeIdeal R ^ 2 := by
    rw [sq, sq, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
    have hmul :
        MvPolynomial.monomial (G.edgeExponent e₁ + G.edgeExponent e₂ + b) (1 : R) =
          (MvPolynomial.monomial (G.edgeExponent e₁) (1 : R) *
            MvPolynomial.monomial (G.edgeExponent e₂) (1 : R)) *
          MvPolynomial.monomial b (1 : R) := by
      simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul]
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_mul (G.monomial_edgeExponent_mem_edgeIdeal R e₁)
        (G.monomial_edgeExponent_mem_edgeIdeal R e₂))
  have hmem : MvPolynomial.monomial a (1 : R) ∈ (G.edgeIdeal R).integralClosureIdeal :=
    Ideal.pow_mem_pow_imp_mem_integralClosureIdeal (by decide : 0 < 2) hsq
  rw [(Ideal.isIntegrallyClosedIdeal_iff _).mp hic] at hmem
  exact hnot hmem

private lemma edgeWeight_eq_of_mk_eq {V : Type*} {G : EdgeWeightedGraph V}
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.graph.Adj u₁ v₁) (h₂ : G.graph.Adj u₂ v₂)
    (heq : s(u₁, v₁) = s(u₂, v₂)) : G.edgeWeight h₁ = G.edgeWeight h₂ := by
  rw [edgeWeight_def, edgeWeight_def]
  exact congrArg G.weight (Subtype.ext heq)

/-- Over any nontrivial commutative ring `R`, if `G` is a weighted path on `Fin 3` (`pathGraph 3`)
with all edges of weight at least `2`, then `G.edgeIdeal R` is not integrally closed. -/
theorem not_isIntegrallyClosedIdeal_pathGraph_three {R : Type*} [CommRing R] [Nontrivial R]
    {G : EdgeWeightedGraph (Fin 3)} (hG : G.graph = pathGraph 3) (hw : G.AllEdgesNonTrivial) :
    ¬ (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  have h01 : G.graph.Adj 0 1 := by rw [hG, pathGraph_adj]; decide
  have h12 : G.graph.Adj 1 2 := by rw [hG, pathGraph_adj]; decide
  set ω₁ : ℕ := (G.edgeWeight h01 : ℕ)
  set ω₂ : ℕ := (G.edgeWeight h12 : ℕ)
  have hω₁ : 2 ≤ ω₁ := hw ⟨s(0, 1), h01⟩
  have hω₂ : 2 ≤ ω₂ := hw ⟨s(1, 2), h12⟩
  let a : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (ω₁ - 1) + Finsupp.single 1 (ω₁ + ω₂) + Finsupp.single 2 (ω₂ - 1)
  let b : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (ω₁ - 2) + Finsupp.single 1 (ω₁ + ω₂) + Finsupp.single 2 (ω₂ - 2)
  refine not_isIntegrallyClosedIdeal_of_double_eq_add_edgeExponent (a := a) (b := b)
    (e₁ := ⟨s(0, 1), h01⟩) (e₂ := ⟨s(1, 2), h12⟩) ?_ ?_
  · rw [G.monomial_mem_edgeIdeal_iff R a]
    rintro ⟨u, v, h⟩
    fin_cases u <;> fin_cases v <;> rcases h with ⟨hadj, hu, hv⟩ <;> dsimp only at hadj hu hv
    all_goals try exact absurd (hG ▸ hadj) (by rw [pathGraph_adj]; decide)
    all_goals simp only [a, Finsupp.add_apply, Finsupp.single_apply] at hu hv; norm_num at hu hv
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h01 rfl); omega
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h01 Sym2.eq_swap); omega
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h12 rfl); omega
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h12 Sym2.eq_swap); omega
  · ext i
    fin_cases i <;>
      simp only [a, b, edgeExponent_mk, Finsupp.add_apply, Finsupp.single_apply] <;>
      norm_num <;> omega

/-- Over any nontrivial commutative ring `R`, if `G` is a weighted disjoint union of two edges
(`twoDisjointEdges`) on `Fin 4` with all edges of weight at least `2`, then `G.edgeIdeal R` is not
integrally closed. -/
theorem not_isIntegrallyClosedIdeal_twoDisjointEdges {R : Type*} [CommRing R] [Nontrivial R]
    {G : EdgeWeightedGraph (Fin 4)} (hG : G.graph = twoDisjointEdges)
    (hw : G.AllEdgesNonTrivial) :
    ¬ (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  have h01 : G.graph.Adj 0 1 := by rw [hG, twoDisjointEdges_adj]; decide
  have h23 : G.graph.Adj 2 3 := by rw [hG, twoDisjointEdges_adj]; decide
  set ω₁ : ℕ := (G.edgeWeight h01 : ℕ)
  set ω₃ : ℕ := (G.edgeWeight h23 : ℕ)
  have hω₁ : 2 ≤ ω₁ := hw ⟨s(0, 1), h01⟩
  have hω₃ : 2 ≤ ω₃ := hw ⟨s(2, 3), h23⟩
  let a : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (ω₁ - 1) + Finsupp.single 1 (ω₁ - 1) +
      Finsupp.single 2 (ω₃ - 1) + Finsupp.single 3 (ω₃ - 1)
  let b : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (ω₁ - 2) + Finsupp.single 1 (ω₁ - 2) +
      Finsupp.single 2 (ω₃ - 2) + Finsupp.single 3 (ω₃ - 2)
  refine not_isIntegrallyClosedIdeal_of_double_eq_add_edgeExponent (a := a) (b := b)
    (e₁ := ⟨s(0, 1), h01⟩) (e₂ := ⟨s(2, 3), h23⟩) ?_ ?_
  · rw [G.monomial_mem_edgeIdeal_iff R a]
    rintro ⟨u, v, h⟩
    fin_cases u <;> fin_cases v <;> rcases h with ⟨hadj, hu, hv⟩ <;> dsimp only at hadj hu hv
    all_goals try exact absurd (hG ▸ hadj) (by rw [twoDisjointEdges_adj]; decide)
    all_goals simp only [a, Finsupp.add_apply, Finsupp.single_apply] at hu hv; norm_num at hu hv
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h01 rfl); omega
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h01 Sym2.eq_swap); omega
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h23 rfl); omega
    · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h23 Sym2.eq_swap); omega
  · ext i
    fin_cases i <;>
      simp only [a, b, edgeExponent_mk, Finsupp.add_apply, Finsupp.single_apply] <;>
      norm_num <;> omega

private lemma monomial_notMem_edgeIdeal_cycleGraph_three {R : Type*} [CommRing R] [Nontrivial R]
    {G : EdgeWeightedGraph (Fin 3)} {h01 : G.graph.Adj 0 1} {h12 : G.graph.Adj 1 2}
    {h20 : G.graph.Adj 2 0} {a : Fin 3 →₀ ℕ}
    (h1 : a 0 < (G.edgeWeight h01 : ℕ) ∨ a 1 < (G.edgeWeight h01 : ℕ))
    (h2 : a 1 < (G.edgeWeight h12 : ℕ) ∨ a 2 < (G.edgeWeight h12 : ℕ))
    (h3 : a 2 < (G.edgeWeight h20 : ℕ) ∨ a 0 < (G.edgeWeight h20 : ℕ)) :
    MvPolynomial.monomial a (1 : R) ∉ G.edgeIdeal R := by
  rw [G.monomial_mem_edgeIdeal_iff R a]
  rintro ⟨u, v, h⟩
  fin_cases u <;> fin_cases v <;> rcases h with ⟨hadj, hu, hv⟩ <;> dsimp only at hadj hu hv
  all_goals try exact absurd rfl (G.graph.ne_of_adj hadj)
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu hv
  · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h01 rfl); omega
  · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h20 Sym2.eq_swap); omega
  · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h01 Sym2.eq_swap); omega
  · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h12 rfl); omega
  · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h20 rfl); omega
  · have := congrArg PNat.val (edgeWeight_eq_of_mk_eq hadj h12 Sym2.eq_swap); omega

/-- Over any nontrivial commutative ring `R`, if `G` is a weighted 3-cycle (`cycleGraph 3`) on
`Fin 3` with all edges of weight at least `2`, then `G.edgeIdeal R` is not integrally closed. -/
theorem not_isIntegrallyClosedIdeal_cycleGraph_three {R : Type*} [CommRing R] [Nontrivial R]
    {G : EdgeWeightedGraph (Fin 3)} (hG : G.graph = cycleGraph 3) (hw : G.AllEdgesNonTrivial) :
    ¬ (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  have htop : G.graph = ⊤ := hG.trans cycleGraph_three_eq_top
  have h01 : G.graph.Adj 0 1 := by rw [htop]; decide
  have h12 : G.graph.Adj 1 2 := by rw [htop]; decide
  have h20 : G.graph.Adj 2 0 := by rw [htop]; decide
  set ω₁ : ℕ := (G.edgeWeight h01 : ℕ)
  set ω₂ : ℕ := (G.edgeWeight h12 : ℕ)
  set ω₃ : ℕ := (G.edgeWeight h20 : ℕ)
  have hω₁ : 2 ≤ ω₁ := hw ⟨s(0, 1), h01⟩
  have hω₂ : 2 ≤ ω₂ := hw ⟨s(1, 2), h12⟩
  have hω₃ : 2 ≤ ω₃ := hw ⟨s(2, 0), h20⟩
  by_cases hcmp : ω₂ ≤ ω₁
  · let a : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (ω₃ - 1) + Finsupp.single 1 (ω₂ - 1) + Finsupp.single 2 (ω₂ + ω₃)
    let b : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (ω₃ - 2) + Finsupp.single 1 (ω₂ - 2) + Finsupp.single 2 (ω₂ + ω₃)
    have ha0 : a 0 = ω₃ - 1 := by simp [a]
    have ha1 : a 1 = ω₂ - 1 := by simp [a]
    refine not_isIntegrallyClosedIdeal_of_double_eq_add_edgeExponent (a := a) (b := b)
      (e₁ := ⟨s(2, 0), h20⟩) (e₂ := ⟨s(1, 2), h12⟩)
      (monomial_notMem_edgeIdeal_cycleGraph_three (h01 := h01) (h12 := h12) (h20 := h20)
        (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))) ?_
    ext i
    fin_cases i <;>
      simp only [a, b, edgeExponent_mk, Finsupp.add_apply, Finsupp.single_apply] <;>
      norm_num <;> omega
  · let a : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (ω₁ + ω₃) + Finsupp.single 1 (ω₁ - 1) + Finsupp.single 2 (ω₃ - 1)
    let b : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (ω₁ + ω₃) + Finsupp.single 1 (ω₁ - 2) + Finsupp.single 2 (ω₃ - 2)
    have ha1 : a 1 = ω₁ - 1 := by simp [a]
    have ha2 : a 2 = ω₃ - 1 := by simp [a]
    refine not_isIntegrallyClosedIdeal_of_double_eq_add_edgeExponent (a := a) (b := b)
      (e₁ := ⟨s(0, 1), h01⟩) (e₂ := ⟨s(2, 0), h20⟩)
      (monomial_notMem_edgeIdeal_cycleGraph_three (h01 := h01) (h12 := h12) (h20 := h20)
        (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))) ?_
    ext i
    fin_cases i <;>
      simp only [a, b, edgeExponent_mk, Finsupp.add_apply, Finsupp.single_apply] <;>
      norm_num <;> omega

section ForbiddenPredicate

variable {V : Type*}

/-- Predicate that an edge-weighted graph `G` contains as an induced weighted subgraph one of the
three non-trivially weighted forbidden graphs: `pathGraph 3`, `twoDisjointEdges`, or `cycleGraph 3`,
with every edge having weight at least `2`. -/
def HasForbiddenInducedSubgraph (G : EdgeWeightedGraph V) : Prop :=
  (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 3)),
    H.graph = pathGraph 3 ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) ∨
  (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 4)),
    H.graph = twoDisjointEdges ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) ∨
  (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 3)),
    H.graph = cycleGraph 3 ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H))

/-- Definitional formula for `SimpleGraph.EdgeWeightedGraph.HasForbiddenInducedSubgraph`. -/
lemma hasForbiddenInducedSubgraph_def (G : EdgeWeightedGraph V) :
    G.HasForbiddenInducedSubgraph =
      ((∃ (A : Set V) (H : EdgeWeightedGraph (Fin 3)),
          H.graph = pathGraph 3 ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) ∨
        (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 4)),
          H.graph = twoDisjointEdges ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) ∨
        (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 3)),
          H.graph = cycleGraph 3 ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H))) := rfl

/-- Unfolding characterization of `SimpleGraph.EdgeWeightedGraph.HasForbiddenInducedSubgraph`. -/
@[simp, grind =]
lemma hasForbiddenInducedSubgraph_iff (G : EdgeWeightedGraph V) :
    G.HasForbiddenInducedSubgraph ↔
      (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 3)),
        H.graph = pathGraph 3 ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) ∨
      (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 4)),
        H.graph = twoDisjointEdges ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) ∨
      (∃ (A : Set V) (H : EdgeWeightedGraph (Fin 3)),
        H.graph = cycleGraph 3 ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H)) := Iff.rfl

private noncomputable def fin3EquivTriple {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Fin 3 ≃ ({x, y, z} : Set V) :=
  Equiv.ofBijective
    (fun i ↦ match i.1 with
      | 0 => ⟨x, by simp⟩
      | 1 => ⟨y, by simp⟩
      | _ => ⟨z, by simp⟩)
    ⟨fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all,
     fun ⟨v, hv⟩ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩⟩

private lemma fin3EquivTriple_val {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (i : Fin 3) :
    (fin3EquivTriple hxy hyz hxz i).1 =
      match i.1 with
      | 0 => x
      | 1 => y
      | _ => z := by
  fin_cases i <;> rfl

private noncomputable def fin4EquivQuad {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin 4 ≃ ({a, b, c, d} : Set V) :=
  Equiv.ofBijective
    (fun i ↦ match i.1 with
      | 0 => ⟨a, by simp⟩
      | 1 => ⟨b, by simp⟩
      | 2 => ⟨c, by simp⟩
      | _ => ⟨d, by simp⟩)
    ⟨fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all,
     fun ⟨v, hv⟩ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩

private lemma fin4EquivQuad_val {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin 4) :
    (fin4EquivQuad hab hac had hbc hbd hcd i).1 =
      match i.1 with
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d := by
  fin_cases i <;> rfl

private lemma induced_iso_of_rel_iff {n : ℕ} (G : EdgeWeightedGraph V) (A : Set V)
    (K : SimpleGraph (Fin n)) (f : Fin n ≃ A)
    (hrel : ∀ i j : Fin n, K.Adj i j ↔ G.graph.Adj (f i).1 (f j).1)
    (hwt : ∀ (i j : Fin n) (h : G.graph.Adj (f i).1 (f j).1), 2 ≤ (G.edgeWeight h : ℕ)) :
    ∃ H : EdgeWeightedGraph (Fin n),
      H.graph = K ∧ H.AllEdgesNonTrivial ∧ Nonempty ((G.induce A).Iso H) := by
  let H : EdgeWeightedGraph (Fin n) :=
    { graph := K
      weight := fun e ↦ G.weight ⟨e.1.map (fun i ↦ (f i).1), by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ i j => exact (hrel i j).mp he⟩ }
  have hnt : H.AllEdgesNonTrivial := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ i j => exact hwt i j ((hrel i j).mp he)
  let iso : H.Iso (G.induce A) :=
    { toRelIso :=
        { toEquiv := f
          map_rel_iff' := fun {i j} ↦ (hrel i j).symm }
      weight_eq := fun {i j} hij ↦ by
        rw [G.induce_edgeWeight A]
        rfl }
  exact ⟨H, rfl, hnt, ⟨iso.symm⟩⟩

private lemma adj_and_weight_eq_one_of_wedge {G : EdgeWeightedGraph V}
    (hnf : ¬ G.HasForbiddenInducedSubgraph) {x y z : V} (hxz_ne : x ≠ z)
    (hxy : G.graph.Adj x y) (hyz : G.graph.Adj y z)
    (hwxy : 2 ≤ (G.edgeWeight hxy : ℕ)) (hwyz : 2 ≤ (G.edgeWeight hyz : ℕ)) :
    ∃ hxz : G.graph.Adj x z, G.edgeWeight hxz = 1 := by
  let f := fin3EquivTriple hxy.ne hyz.ne hxz_ne
  by_cases hxz : G.graph.Adj x z
  · refine ⟨hxz, ?_⟩
    by_contra hne1
    have hwxz : 2 ≤ (G.edgeWeight hxz : ℕ) := by
      have hpos := (G.edgeWeight hxz).pos
      have hval : (G.edgeWeight hxz : ℕ) ≠ 1 := fun hv ↦ hne1 (Subtype.ext hv)
      omega
    have hrel : ∀ i j : Fin 3, (cycleGraph 3).Adj i j ↔ G.graph.Adj (f i).1 (f j).1 := fun i j ↦ by
      rw [cycleGraph_three_eq_top]
      fin_cases i <;> fin_cases j <;>
        simp [f, fin3EquivTriple_val, hxy, hxy.symm, hyz, hyz.symm, hxz, hxz.symm]
    have hwt : ∀ (i j : Fin 3) (h : G.graph.Adj (f i).1 (f j).1), 2 ≤ (G.edgeWeight h : ℕ) := by
      intro i j
      fin_cases i <;> fin_cases j <;> intro h <;> dsimp only at h ⊢
      all_goals try exact absurd h (G.graph.loopless.irrefl _)
      · exact hwxy
      · exact hwxz
      · rw [edgeWeight_eq_of_mk_eq h hxy Sym2.eq_swap]; exact hwxy
      · exact hwyz
      · rw [edgeWeight_eq_of_mk_eq h hxz Sym2.eq_swap]; exact hwxz
      · rw [edgeWeight_eq_of_mk_eq h hyz Sym2.eq_swap]; exact hwyz
    obtain ⟨H, hgraph, hnt, hiso⟩ :=
      induced_iso_of_rel_iff G {x, y, z} (cycleGraph 3) f hrel hwt
    exact hnf (Or.inr (Or.inr ⟨{x, y, z}, H, hgraph, hnt, hiso⟩))
  · exfalso
    have hzx : ¬ G.graph.Adj z x := fun h ↦ hxz h.symm
    have hrel : ∀ i j : Fin 3, (pathGraph 3).Adj i j ↔ G.graph.Adj (f i).1 (f j).1 := fun i j ↦ by
      rw [pathGraph_adj]
      fin_cases i <;> fin_cases j <;>
        simp [f, fin3EquivTriple_val, hxy, hxy.symm, hyz, hyz.symm, hxz, hzx]
    have hwt : ∀ (i j : Fin 3) (h : G.graph.Adj (f i).1 (f j).1), 2 ≤ (G.edgeWeight h : ℕ) := by
      intro i j
      fin_cases i <;> fin_cases j <;> intro h <;> dsimp only at h ⊢
      all_goals try exact absurd h (G.graph.loopless.irrefl _)
      all_goals try exact absurd h hxz
      all_goals try exact absurd h hzx
      · exact hwxy
      · rw [edgeWeight_eq_of_mk_eq h hxy Sym2.eq_swap]; exact hwxy
      · exact hwyz
      · rw [edgeWeight_eq_of_mk_eq h hyz Sym2.eq_swap]; exact hwyz
    obtain ⟨H, hgraph, hnt, hiso⟩ :=
      induced_iso_of_rel_iff G {x, y, z} (pathGraph 3) f hrel hwt
    exact hnf (Or.inl ⟨{x, y, z}, H, hgraph, hnt, hiso⟩)

private lemma not_forall_nonTrivial_pair_of_induced_two_edges {n : ℕ}
    {G : EdgeWeightedGraph V} (A : Set V) (H : EdgeWeightedGraph (Fin n))
    (hnt : H.AllEdgesNonTrivial) (iso : (G.induce A).Iso H)
    (f₁ f₂ : H.graph.edgeSet) (hne : f₁ ≠ f₂)
    (hall : ∀ (e₁ e₂ : G.graph.edgeSet), e₁ ≠ e₂ →
      2 ≤ (G.weight e₁ : ℕ) → 2 ≤ (G.weight e₂ : ℕ) →
      ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, ∃ h : G.graph.Adj u v, G.edgeWeight h = 1) : False := by
  let ι := induceEdgeEmbedding G A
  let e₁' := iso.edgeSetEquiv.symm f₁
  let e₂' := iso.edgeSetEquiv.symm f₂
  have hene : ι e₁' ≠ ι e₂' := fun h ↦ hne (iso.edgeSetEquiv.symm.injective (ι.injective h))
  have hw₁ : 2 ≤ (G.weight (ι e₁') : ℕ) := by
    rw [induceEdgeEmbedding_weight]
    have hw := iso.weight_edgeSetEquiv e₁'
    rw [Equiv.apply_symm_apply] at hw
    rw [← hw]
    exact hnt f₁
  have hw₂ : 2 ≤ (G.weight (ι e₂') : ℕ) := by
    rw [induceEdgeEmbedding_weight]
    have hw := iso.weight_edgeSetEquiv e₂'
    rw [Equiv.apply_symm_apply] at hw
    rw [← hw]
    exact hnt f₂
  obtain ⟨u, hu, v, hv, hadj, hweq⟩ := hall (ι e₁') (ι e₂') hene hw₁ hw₂
  have huA : u ∈ A := by
    change u ∈ e₁'.1.map Subtype.val at hu
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hu
    exact x.2
  have hvA : v ∈ A := by
    change v ∈ e₂'.1.map Subtype.val at hv
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hv
    exact y.2
  have hadjA : (G.induce A).graph.Adj ⟨u, huA⟩ ⟨v, hvA⟩ := hadj
  let euv : (G.induce A).graph.edgeSet := ⟨s(⟨u, huA⟩, ⟨v, hvA⟩), hadjA⟩
  have hw_ind : (G.induce A).weight euv = 1 := by
    rw [← edgeWeight_def, G.induce_edgeWeight A hadjA]
    exact hweq
  have hge2 : 2 ≤ (H.weight (iso.edgeSetEquiv euv) : ℕ) := hnt (iso.edgeSetEquiv euv)
  rw [iso.weight_edgeSetEquiv, hw_ind] at hge2
  exact absurd hge2 (by decide)

private lemma exists_cross_edge_of_not_hasForbidden {G : EdgeWeightedGraph V}
    (hnf : ¬ G.HasForbiddenInducedSubgraph) {a₁ b₁ a₂ b₂ : V}
    (h1_adj : G.graph.Adj a₁ b₁) (h2_adj : G.graph.Adj a₂ b₂)
    (hwa₁b₁ : 2 ≤ (G.edgeWeight h1_adj : ℕ)) (hwa₂b₂ : 2 ≤ (G.edgeWeight h2_adj : ℕ))
    (ha₁a₂ : a₁ ≠ a₂) (ha₁b₂ : a₁ ≠ b₂) (hb₁a₂ : b₁ ≠ a₂) (hb₁b₂ : b₁ ≠ b₂) :
    ∃ u ∈ s(a₁, b₁), ∃ v ∈ s(a₂, b₂), G.graph.Adj u v := by
  by_contra hno
  push Not at hno
  have h1 : ¬ G.graph.Adj a₁ a₂ := hno a₁ (Sym2.mem_mk_left _ _) a₂ (Sym2.mem_mk_left _ _)
  have h2 : ¬ G.graph.Adj a₁ b₂ := hno a₁ (Sym2.mem_mk_left _ _) b₂ (Sym2.mem_mk_right _ _)
  have h3 : ¬ G.graph.Adj b₁ a₂ := hno b₁ (Sym2.mem_mk_right _ _) a₂ (Sym2.mem_mk_left _ _)
  have h4 : ¬ G.graph.Adj b₁ b₂ := hno b₁ (Sym2.mem_mk_right _ _) b₂ (Sym2.mem_mk_right _ _)
  have h1' : ¬ G.graph.Adj a₂ a₁ := fun h ↦ h1 h.symm
  have h2' : ¬ G.graph.Adj b₂ a₁ := fun h ↦ h2 h.symm
  have h3' : ¬ G.graph.Adj a₂ b₁ := fun h ↦ h3 h.symm
  have h4' : ¬ G.graph.Adj b₂ b₁ := fun h ↦ h4 h.symm
  let f := fin4EquivQuad h1_adj.ne ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂ h2_adj.ne
  have hrel : ∀ i j : Fin 4, twoDisjointEdges.Adj i j ↔ G.graph.Adj (f i).1 (f j).1 := by
    intro i j
    rw [twoDisjointEdges_adj]
    fin_cases i <;> fin_cases j <;>
      simp [f, fin4EquivQuad_val, h1_adj, h1_adj.symm, h2_adj, h2_adj.symm,
        h1, h2, h3, h4, h1', h2', h3', h4']
  have hwt : ∀ (i j : Fin 4) (h : G.graph.Adj (f i).1 (f j).1), 2 ≤ (G.edgeWeight h : ℕ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h <;> dsimp only at h ⊢
    all_goals try exact absurd h (G.graph.loopless.irrefl _)
    all_goals try exact absurd h h1
    all_goals try exact absurd h h2
    all_goals try exact absurd h h3
    all_goals try exact absurd h h4
    all_goals try exact absurd h h1'
    all_goals try exact absurd h h2'
    all_goals try exact absurd h h3'
    all_goals try exact absurd h h4'
    · exact hwa₁b₁
    · rw [edgeWeight_eq_of_mk_eq h h1_adj Sym2.eq_swap]; exact hwa₁b₁
    · exact hwa₂b₂
    · rw [edgeWeight_eq_of_mk_eq h h2_adj Sym2.eq_swap]; exact hwa₂b₂
  obtain ⟨H, hgraph, hnt, hiso⟩ :=
    induced_iso_of_rel_iff G {a₁, b₁, a₂, b₂} twoDisjointEdges f hrel hwt
  exact hnf (Or.inr (Or.inl ⟨{a₁, b₁, a₂, b₂}, H, hgraph, hnt, hiso⟩))

/-- Combinatorial characterization of `¬ G.HasForbiddenInducedSubgraph`: an edge-weighted graph `G`
avoids all three non-trivially weighted forbidden induced subgraphs if and only if for every pair of
distinct edges `e₁ ≠ e₂` of weight at least `2`, there is a weight-`1` edge connecting some endpoint
of `e₁` to some endpoint of `e₂`. -/
theorem not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair (G : EdgeWeightedGraph V) :
    ¬ G.HasForbiddenInducedSubgraph ↔
      ∀ (e₁ e₂ : G.graph.edgeSet), e₁ ≠ e₂ →
        2 ≤ (G.weight e₁ : ℕ) → 2 ≤ (G.weight e₂ : ℕ) →
        ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, ∃ h : G.graph.Adj u v, G.edgeWeight h = 1 := by
  constructor
  · intro hnf e₁ e₂ hne hw₁ hw₂
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1_adj : G.graph.Adj a₁ b₁ := he₁
        have h2_adj : G.graph.Adj a₂ b₂ := he₂
        have hsne : s(a₁, b₁) ≠ s(a₂, b₂) := fun h ↦ hne (Subtype.ext h)
        have hwa₁b₁ : 2 ≤ (G.edgeWeight h1_adj : ℕ) := hw₁
        have hwa₂b₂ : 2 ≤ (G.edgeWeight h2_adj : ℕ) := hw₂
        by_cases ha₁a₂ : a₁ = a₂
        · subst ha₁a₂
          have hbne : b₁ ≠ b₂ := fun h ↦ hsne (by rw [h])
          obtain ⟨h, hw⟩ := adj_and_weight_eq_one_of_wedge hnf hbne h1_adj.symm h2_adj
            (by rw [edgeWeight_symm]; exact hwa₁b₁) hwa₂b₂
          exact ⟨b₁, Sym2.mem_mk_right _ _, b₂, Sym2.mem_mk_right _ _, h, hw⟩
        by_cases ha₁b₂ : a₁ = b₂
        · subst ha₁b₂
          have hbne : b₁ ≠ a₂ := fun h ↦ hsne (by rw [h, Sym2.eq_swap])
          obtain ⟨h, hw⟩ := adj_and_weight_eq_one_of_wedge hnf hbne h1_adj.symm h2_adj.symm
            (by rw [edgeWeight_symm]; exact hwa₁b₁) (by rw [edgeWeight_symm]; exact hwa₂b₂)
          exact ⟨b₁, Sym2.mem_mk_right _ _, a₂, Sym2.mem_mk_left _ _, h, hw⟩
        by_cases hb₁a₂ : b₁ = a₂
        · subst hb₁a₂
          have hane : a₁ ≠ b₂ := fun h ↦ hsne (by rw [h, Sym2.eq_swap])
          obtain ⟨h, hw⟩ := adj_and_weight_eq_one_of_wedge hnf hane h1_adj h2_adj hwa₁b₁ hwa₂b₂
          exact ⟨a₁, Sym2.mem_mk_left _ _, b₂, Sym2.mem_mk_right _ _, h, hw⟩
        by_cases hb₁b₂ : b₁ = b₂
        · subst hb₁b₂
          have hane : a₁ ≠ a₂ := fun h ↦ hsne (by rw [h])
          obtain ⟨h, hw⟩ := adj_and_weight_eq_one_of_wedge hnf hane h1_adj h2_adj.symm
            hwa₁b₁ (by rw [edgeWeight_symm]; exact hwa₂b₂)
          exact ⟨a₁, Sym2.mem_mk_left _ _, a₂, Sym2.mem_mk_left _ _, h, hw⟩
        obtain ⟨u, hu, v, hv, huv⟩ := exists_cross_edge_of_not_hasForbidden hnf h1_adj h2_adj
          hwa₁b₁ hwa₂b₂ ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂
        by_cases hwuv : G.edgeWeight huv = 1
        · exact ⟨u, hu, v, hv, huv, hwuv⟩
        · have hwuv2 : 2 ≤ (G.edgeWeight huv : ℕ) := by
            have hpos := (G.edgeWeight huv).pos
            have hval : (G.edgeWeight huv : ℕ) ≠ 1 := fun h ↦ hwuv (Subtype.ext h)
            omega
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · have hb₁v : b₁ ≠ v := by
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact hb₁a₂
              · exact hb₁b₂
            obtain ⟨h, hw⟩ := adj_and_weight_eq_one_of_wedge hnf hb₁v h1_adj.symm huv
              (by rw [edgeWeight_symm]; exact hwa₁b₁) hwuv2
            exact ⟨b₁, Sym2.mem_mk_right _ _, v, hv, h, hw⟩
          · have ha₁v : a₁ ≠ v := by
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact ha₁a₂
              · exact ha₁b₂
            obtain ⟨h, hw⟩ := adj_and_weight_eq_one_of_wedge hnf ha₁v h1_adj huv hwa₁b₁ hwuv2
            exact ⟨a₁, Sym2.mem_mk_left _ _, v, hv, h, hw⟩
  · intro hall hforb
    rcases hforb with
      ⟨A, H, hgraph, hnt, ⟨iso⟩⟩ | ⟨A, H, hgraph, hnt, ⟨iso⟩⟩ | ⟨A, H, hgraph, hnt, ⟨iso⟩⟩
    · have h01 : H.graph.Adj 0 1 := by rw [hgraph, pathGraph_adj]; decide
      have h12 : H.graph.Adj 1 2 := by rw [hgraph, pathGraph_adj]; decide
      refine not_forall_nonTrivial_pair_of_induced_two_edges A H hnt iso
        ⟨s(0, 1), h01⟩ ⟨s(1, 2), h12⟩ (fun h ↦ ?_) hall
      have hv : s((0 : Fin 3), 1) = s(1, 2) := congrArg Subtype.val h
      exact absurd hv (by decide)
    · have h01 : H.graph.Adj 0 1 := by rw [hgraph, twoDisjointEdges_adj]; decide
      have h23 : H.graph.Adj 2 3 := by rw [hgraph, twoDisjointEdges_adj]; decide
      refine not_forall_nonTrivial_pair_of_induced_two_edges A H hnt iso
        ⟨s(0, 1), h01⟩ ⟨s(2, 3), h23⟩ (fun h ↦ ?_) hall
      have hv : s((0 : Fin 4), 1) = s(2, 3) := congrArg Subtype.val h
      exact absurd hv (by decide)
    · have h01 : H.graph.Adj 0 1 := by rw [hgraph, cycleGraph_three_eq_top]; decide
      have h12 : H.graph.Adj 1 2 := by rw [hgraph, cycleGraph_three_eq_top]; decide
      refine not_forall_nonTrivial_pair_of_induced_two_edges A H hnt iso
        ⟨s(0, 1), h01⟩ ⟨s(1, 2), h12⟩ (fun h ↦ ?_) hall
      have hv : s((0 : Fin 3), 1) = s(1, 2) := congrArg Subtype.val h
      exact absurd hv (by decide)

private lemma Iso.not_hasForbiddenInducedSubgraph_imp {W : Type*} {G : EdgeWeightedGraph V}
    {K : EdgeWeightedGraph W} (e : G.Iso K) (hnf : ¬ G.HasForbiddenInducedSubgraph) :
    ¬ K.HasForbiddenInducedSubgraph := by
  rw [not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair] at hnf ⊢
  intro f₁ f₂ hne hw₁ hw₂
  let e₁ := e.edgeSetEquiv.symm f₁
  let e₂ := e.edgeSetEquiv.symm f₂
  have hene : e₁ ≠ e₂ := fun h ↦ hne (e.edgeSetEquiv.symm.injective h)
  have hwe₁ : 2 ≤ (G.weight e₁ : ℕ) := by
    have hw := e.weight_edgeSetEquiv e₁
    rw [Equiv.apply_symm_apply] at hw
    rwa [← hw]
  have hwe₂ : 2 ≤ (G.weight e₂ : ℕ) := by
    have hw := e.weight_edgeSetEquiv e₂
    rw [Equiv.apply_symm_apply] at hw
    rwa [← hw]
  obtain ⟨u, hu, v, hv, hadj, hweq⟩ := hnf e₁ e₂ hene hwe₁ hwe₂
  refine ⟨e.toRelIso u, ?_, e.toRelIso v, ?_, e.toRelIso.map_rel_iff.mpr hadj, ?_⟩
  · have hf₁ : f₁ = e.edgeSetEquiv e₁ := (Equiv.apply_symm_apply _ _).symm
    rw [hf₁]
    exact Sym2.mem_map.mpr ⟨u, hu, rfl⟩
  · have hf₂ : f₂ = e.edgeSetEquiv e₂ := (Equiv.apply_symm_apply _ _).symm
    rw [hf₂]
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  · rw [e.weight_eq hadj, hweq]

/-- `HasForbiddenInducedSubgraph` is invariant under edge-weighted graph isomorphism. -/
theorem Iso.hasForbiddenInducedSubgraph_iff {W : Type*} {G : EdgeWeightedGraph V}
    {K : EdgeWeightedGraph W} (e : G.Iso K) :
    G.HasForbiddenInducedSubgraph ↔ K.HasForbiddenInducedSubgraph := by
  rw [← not_iff_not]
  exact ⟨e.not_hasForbiddenInducedSubgraph_imp, e.symm.not_hasForbiddenInducedSubgraph_imp⟩

end ForbiddenPredicate

end ForbiddenSubgraphs

/-! ### 4. Forbidden induced subgraph characterization of integrally closed weighted edge ideals -/

section MainCharacterization

variable {V R : Type*} [CommRing R] [IsDomain R]

/-- Over a commutative integral domain `R` and a finite vertex type `V`, if an edge-weighted graph
`G` contains one of the three non-trivially weighted forbidden induced subgraphs, then
`G.edgeIdeal R` is not integrally closed. -/
theorem not_isIntegrallyClosedIdeal_of_hasForbiddenInducedSubgraph [Finite V]
    {G : EdgeWeightedGraph V} (h : G.HasForbiddenInducedSubgraph) :
    ¬ (G.edgeIdeal R).IsIntegrallyClosedIdeal := by
  intro hic
  have hic_pow : (G.edgeIdeal R ^ 1).IsIntegrallyClosedIdeal := by simpa only [pow_one] using hic
  have htransport :
      ∀ {n : ℕ} {A : Set V} {H : EdgeWeightedGraph (Fin n)},
        (G.induce A).Iso H → (H.edgeIdeal R).IsIntegrallyClosedIdeal := fun {_ A _} iso ↦ by
    have hind := isIntegrallyClosedIdeal_edgeIdeal_induce_pow A hic_pow
    rw [pow_one] at hind
    exact (iso.isIntegrallyClosedIdeal_iff R).mp hind
  rcases h with
    ⟨_, _, hgraph, hnt, ⟨iso⟩⟩ | ⟨_, _, hgraph, hnt, ⟨iso⟩⟩ | ⟨_, _, hgraph, hnt, ⟨iso⟩⟩
  · exact not_isIntegrallyClosedIdeal_pathGraph_three hgraph hnt (htransport iso)
  · exact not_isIntegrallyClosedIdeal_twoDisjointEdges hgraph hnt (htransport iso)
  · exact not_isIntegrallyClosedIdeal_cycleGraph_three hgraph hnt (htransport iso)

/-- **Characterization of integrally closed weighted edge ideals**: over a commutative integral
domain `R` and a finite vertex type `V`, the weighted edge ideal `G.edgeIdeal R` is integrally
closed if and only if `G` does not contain any of the three non-trivially weighted forbidden graphs
`pathGraph 3`, `twoDisjointEdges`, or `cycleGraph 3` as an induced weighted subgraph. -/
theorem isIntegrallyClosedIdeal_edgeIdeal_iff [Finite V] (G : EdgeWeightedGraph V) :
    (G.edgeIdeal R).IsIntegrallyClosedIdeal ↔ ¬ G.HasForbiddenInducedSubgraph := by
  refine ⟨fun hic hforb ↦ not_isIntegrallyClosedIdeal_of_hasForbiddenInducedSubgraph hforb hic,
    fun hnf ↦ ?_⟩
  classical
  have := Fintype.ofFinite G.graph.edgeSet
  rw [← pow_one (G.edgeIdeal R), G.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial 1]
  intro a ha
  rw [pow_one] at ha ⊢
  obtain ⟨w, hw0, hw1, hwa⟩ :=
    (G.monomial_mem_integralClosureIdeal_edgeIdeal_iff_exists_convex a).mp ha
  by_cases h1 : ∃ e₀, w e₀ = 1
  · obtain ⟨e₀, he₀⟩ := h1
    exact monomial_mem_edgeIdeal_of_weight_eq_one hw0 hwa he₀
  · push Not at h1
    by_cases htriv : ∃ e : G.graph.edgeSet, 0 < w e ∧ G.weight e = 1
    · obtain ⟨e, hpos, hweq⟩ := htriv
      exact monomial_mem_edgeIdeal_of_trivial_pos hw0 hwa hpos (congrArg PNat.val hweq)
    · push Not at htriv
      obtain ⟨e₁, e₂, hne, hpos₁, hpos₂⟩ := exists_ne_pos_of_sum_eq_one hw0 hw1 h1
      have hw₁ : 2 ≤ (G.weight e₁ : ℕ) := by
        have hpos := (G.weight e₁).pos
        have hval : (G.weight e₁ : ℕ) ≠ 1 := fun hv ↦ htriv e₁ hpos₁ (Subtype.ext hv)
        omega
      have hw₂ : 2 ≤ (G.weight e₂ : ℕ) := by
        have hpos := (G.weight e₂).pos
        have hval : (G.weight e₂ : ℕ) ≠ 1 := fun hv ↦ htriv e₂ hpos₂ (Subtype.ext hv)
        omega
      obtain ⟨u, hu, v, hv, hadj, hweq⟩ :=
        (not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair G).mp hnf e₁ e₂ hne hw₁ hw₂
      rw [G.monomial_mem_edgeIdeal_iff R a]
      refine ⟨u, v, hadj, ?_, ?_⟩
      · rw [hweq, PNat.val_ofNat]
        exact one_le_of_pos_weight_mem hw0 hwa hpos₁ hu
      · rw [hweq, PNat.val_ofNat]
        exact one_le_of_pos_weight_mem hw0 hwa hpos₂ hv

end MainCharacterization

end EdgeWeightedGraph

end SimpleGraph

end Papers.arxiv_2308_06016

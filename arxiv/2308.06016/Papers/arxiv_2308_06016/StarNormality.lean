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

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2308_06016.Basic

/-!
# Normality of Edge Ideals of Edge-Weighted Star Graphs

This module proves that the weighted edge ideal `G.edgeIdeal R` of an edge-weighted star graph
`G : SimpleGraph.EdgeWeightedGraph V` on a finite vertex set `V` over a commutative integral domain
`R` is normal whenever it is integrally closed.

The argument proceeds directly from `SimpleGraph.starGraph` and the edge-indexed LP membership
criteria in `Papers.arxiv_2308_06016.Basic`:

1. **At most one non-trivial edge**: If `G.graph = SimpleGraph.starGraph c` and `G.edgeIdeal R` is
   integrally closed, then `G.nonTrivialEdgeSet` is subsingleton (at most one edge has weight at
   least `2`), proved via the explicit square witness `x_i^{w₁ - 1} x_c^{w₁ + w₂} x_j^{w₂ - 1}`
   whenever two distinct edges `{i, c}` and `{j, c}` have weights `w₁, w₂ ≥ 2`.
2. **Unified integer LP rounding**: Whenever `G.graph = SimpleGraph.starGraph c` and
   `G.nonTrivialEdgeSet.Subsingleton`, every feasible real packing `y : G.graph.edgeSet → ℝ` of
   weight at least `k` beneath an exponent vector `a : V →₀ ℕ` can be rounded to an integer packing
   `z : G.graph.edgeSet → ℕ` of weight at least `k`. This single argument simultaneously covers
   trivially weighted star graphs and star graphs with one non-trivial edge, yielding
   `(G.edgeIdeal R).IsNormalIdeal`.
3. **Specialization to `Fin n`**: Combining (1) and (2) gives normality for both arbitrary center
   `c : V` (`SimpleGraph.starGraph c`) and the canonical `n`-vertex star graph
   `SimpleGraph.finStarGraph n` on `Fin n` centered at `n - 1`.

## Main declarations

- `SimpleGraph.finStarGraph`: canonical `n`-vertex star graph on `Fin n` centered at `n - 1`
  (equal to `⊥` for `n ≤ 1` and `SimpleGraph.starGraph ⟨n - 1, _⟩` for `n ≥ 1`).
- `SimpleGraph.EdgeWeightedGraph.subsingleton_nonTrivialEdgeSet_of_starGraph`: an integrally
  closed weighted edge ideal on `SimpleGraph.starGraph c` has at most one non-trivially weighted
  edge.
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_starGraph_of_subsingleton`: every
  edge-weighted star graph with at most one non-trivially weighted edge has normal edge ideal.
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_starGraph`: coordinate-free normality
  theorem for integrally closed edge-weighted star graphs on any finite vertex type.
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_finStarGraph`: `Fin n` specialization
  matching the `n`-vertex weighted star graph normality theorem.

## Source correspondence

Corresponds to Section 4 of `arXiv:2308.06016` (`main.tex`,
lines 830–883, unlabelled `Theorem` on weighted star graph normality):

- Weighted star graph normality theorem (unlabelled `Theorem`, lines 830–883):
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_starGraph`,
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_finStarGraph`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Canonical `n`-vertex star graph on `Fin n` -/

/-- The canonical `n`-vertex star graph on `Fin n`, with vertex `n - 1` adjacent to every other
vertex (matching edge set `{{i, n - 1} | i < n - 1}`, and equal to `⊥` for `n ≤ 1`). -/
def finStarGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = n - 1 ∧ v.val ≠ n - 1) ∨ (v.val = n - 1 ∧ u.val ≠ n - 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Definitional formula for `SimpleGraph.finStarGraph`. -/
lemma finStarGraph_def (n : ℕ) :
    finStarGraph n =
      { Adj := fun u v ↦ (u.val = n - 1 ∧ v.val ≠ n - 1) ∨ (v.val = n - 1 ∧ u.val ≠ n - 1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.finStarGraph`. -/
@[simp, grind =]
lemma finStarGraph_adj (n : ℕ) (u v : Fin n) :
    (finStarGraph n).Adj u v ↔
      (u.val = n - 1 ∧ v.val ≠ n - 1) ∨ (v.val = n - 1 ∧ u.val ≠ n - 1) := Iff.rfl

/-- For `n = 0`, `finStarGraph 0 = ⊥`. -/
@[simp]
lemma finStarGraph_zero : finStarGraph 0 = ⊥ := by
  ext u v
  exact Fin.elim0 u

/-- For `0 < n`, `finStarGraph n` equals `SimpleGraph.starGraph ⟨n - 1, _⟩`. -/
theorem finStarGraph_eq_starGraph {n : ℕ} (hn : 0 < n) :
    finStarGraph n = starGraph ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  ext u v
  rw [finStarGraph_adj, starGraph_adj]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · refine ⟨fun h ↦ hv (h ▸ hu), Or.inl (Fin.ext hu)⟩
    · refine ⟨fun h ↦ hu (h.symm ▸ hv), Or.inr (Fin.ext hv)⟩
  · rintro ⟨hne, hu | hv⟩
    · left
      refine ⟨congrArg Fin.val hu, fun hv ↦ hne (hu.trans (Fin.ext hv).symm)⟩
    · right
      refine ⟨congrArg Fin.val hv, fun hu ↦ hne ((Fin.ext hu).trans hv.symm)⟩

namespace EdgeWeightedGraph

/-! ### 2. Necessity of at most one non-trivial edge on a star graph -/

section SubsingletonNonTrivial

variable {V R : Type*} [CommRing R] [IsDomain R]

private lemma star_edge_eq_mk_center {V : Type*} {G : EdgeWeightedGraph V} {c : V}
    (hG : G.graph = starGraph c) {u v : V} (h : s(u, v) ∈ G.graph.edgeSet) :
    ∃ i : V, i ≠ c ∧ s(u, v) = s(i, c) := by
  have hadj : (starGraph c).Adj u v := hG ▸ h
  rw [starGraph_adj] at hadj
  rcases hadj.2 with rfl | rfl
  · exact ⟨v, hadj.1.symm, Sym2.eq_swap⟩
  · exact ⟨u, hadj.1, rfl⟩

private lemma two_nonTrivial_edges_monomial_mem_integralClosure [Finite V]
    {G : EdgeWeightedGraph V} {i j c : V} (hij : i ≠ j) (hi : i ≠ c) (hj : j ≠ c)
    (hadj_i : G.graph.Adj i c) (hadj_j : G.graph.Adj j c)
    (hw₁ : 2 ≤ (G.edgeWeight hadj_i : ℕ)) (hw₂ : 2 ≤ (G.edgeWeight hadj_j : ℕ)) :
    MvPolynomial.monomial
        (Finsupp.single i ((G.edgeWeight hadj_i : ℕ) - 1) +
          Finsupp.single c ((G.edgeWeight hadj_i : ℕ) + (G.edgeWeight hadj_j : ℕ)) +
          Finsupp.single j ((G.edgeWeight hadj_j : ℕ) - 1))
        (1 : R) ∈
      (G.edgeIdeal R).integralClosureIdeal := by
  classical
  set w₁ : ℕ := (G.edgeWeight hadj_i : ℕ)
  set w₂ : ℕ := (G.edgeWeight hadj_j : ℕ)
  let a : V →₀ ℕ :=
    Finsupp.single i (w₁ - 1) + Finsupp.single c (w₁ + w₂) + Finsupp.single j (w₂ - 1)
  rw [(G.isMonomialIdeal_edgeIdeal R).monomial_mem_integralClosureIdeal_iff_exists_pow]
  refine ⟨2, by decide, ?_⟩
  have hfintype : Fintype G.graph.edgeSet := Fintype.ofFinite _
  rw [MvPolynomial.monomial_pow, one_pow, G.monomial_mem_edgeIdeal_pow_iff 2 (2 • a)]
  let e_i : G.graph.edgeSet := ⟨s(i, c), hadj_i⟩
  let e_j : G.graph.edgeSet := ⟨s(j, c), hadj_j⟩
  have heij : e_i ≠ e_j := by
    intro h
    have hval : s(i, c) = s(j, c) := congrArg Subtype.val h
    have hmem : i ∈ s(j, c) := hval ▸ Sym2.mem_mk_left i c
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hij rfl
    · exact hi rfl
  have hsum_pair : ∀ f : G.graph.edgeSet → ℕ,
      ∑ e : G.graph.edgeSet, (if e = e_i ∨ e = e_j then f e else 0) = f e_i + f e_j := by
    intro f
    have hfilter :
        ∑ e : G.graph.edgeSet, (if e = e_i ∨ e = e_j then f e else 0) =
          ∑ e ∈ ({e_i, e_j} : Finset G.graph.edgeSet), f e := by
      rw [← Finset.sum_subset (Finset.subset_univ ({e_i, e_j} : Finset G.graph.edgeSet))]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        have hor : e = e_i ∨ e = e_j := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using he
        exact ite_eq_left hor
      · intro e _ hnot
        have hnot' : ¬ (e = e_i ∨ e = e_j) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hnot
        exact ite_eq_right hnot'
    rw [hfilter, Finset.sum_pair heij]
  refine ⟨fun e ↦ if e = e_i ∨ e = e_j then 1 else 0, fun v ↦ ?_, ?_⟩
  · have hcongr :
        ∑ e : G.graph.edgeSet, G.edgeExponent e v * (if e = e_i ∨ e = e_j then 1 else 0) =
          ∑ e : G.graph.edgeSet, if e = e_i ∨ e = e_j then G.edgeExponent e v else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [hcongr, hsum_pair, Finsupp.smul_apply, smul_eq_mul]
    by_cases hvi : v = i
    · subst hvi
      have h1 : G.edgeExponent e_i v = w₁ :=
        G.edgeExponent_apply_of_mem (Sym2.mem_mk_left v c)
      have h2 : G.edgeExponent e_j v = 0 :=
        G.edgeExponent_apply_of_notMem (by rw [Sym2.mem_iff]; push Not; exact ⟨hij, hi⟩)
      have hai : a v = w₁ - 1 := by simp [a, hi, hij.symm]
      rw [h1, h2, hai]
      omega
    · by_cases hvj : v = j
      · subst hvj
        have h1 : G.edgeExponent e_i v = 0 :=
          G.edgeExponent_apply_of_notMem (by rw [Sym2.mem_iff]; push Not; exact ⟨hij.symm, hj⟩)
        have h2 : G.edgeExponent e_j v = w₂ :=
          G.edgeExponent_apply_of_mem (Sym2.mem_mk_left v c)
        have haj : a v = w₂ - 1 := by simp [a, hj, hij]
        rw [h1, h2, haj]
        omega
      · by_cases hvc : v = c
        · subst hvc
          have h1 : G.edgeExponent e_i v = w₁ :=
            G.edgeExponent_apply_of_mem (Sym2.mem_mk_right i v)
          have h2 : G.edgeExponent e_j v = w₂ :=
            G.edgeExponent_apply_of_mem (Sym2.mem_mk_right j v)
          have hac : a v = w₁ + w₂ := by simp [a, hi.symm, hj.symm]
          rw [h1, h2, hac]
          omega
        · have h1 : G.edgeExponent e_i v = 0 :=
            G.edgeExponent_apply_of_notMem (by rw [Sym2.mem_iff]; push Not; exact ⟨hvi, hvc⟩)
          have h2 : G.edgeExponent e_j v = 0 :=
            G.edgeExponent_apply_of_notMem (by rw [Sym2.mem_iff]; push Not; exact ⟨hvj, hvc⟩)
          rw [h1, h2]
          exact Nat.zero_le _
  · simpa only using (hsum_pair (fun _ ↦ 1)).symm.le

/-- If `G` is an edge-weighted star graph centered at `c : V` whose edge ideal `G.edgeIdeal R` is
integrally closed, then `G` has at most one edge of weight at least `2`. -/
theorem subsingleton_nonTrivialEdgeSet_of_starGraph [Finite V]
    {G : EdgeWeightedGraph V} {c : V} (hG : G.graph = starGraph c)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    G.nonTrivialEdgeSet.Subsingleton := by
  classical
  rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂
  rw [mem_nonTrivialEdgeSet_iff] at h₁ h₂
  by_contra hne
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      obtain ⟨i, hi, he₁_eq⟩ := star_edge_eq_mk_center hG he₁
      obtain ⟨j, hj, he₂_eq⟩ := star_edge_eq_mk_center hG he₂
      have hij : i ≠ j := fun h ↦ hne (Subtype.ext (he₁_eq.trans (h ▸ he₂_eq.symm)))
      have hadj_i : G.graph.Adj i c := by rw [hG, starGraph_adj]; exact ⟨hi, Or.inr rfl⟩
      have hadj_j : G.graph.Adj j c := by rw [hG, starGraph_adj]; exact ⟨hj, Or.inr rfl⟩
      set w₁ : ℕ := (G.edgeWeight hadj_i : ℕ)
      set w₂ : ℕ := (G.edgeWeight hadj_j : ℕ)
      have hw₁ : 2 ≤ w₁ := by
        have hsub : (⟨s(u₁, v₁), he₁⟩ : G.graph.edgeSet) = ⟨s(i, c), hadj_i⟩ := Subtype.ext he₁_eq
        simpa only [w₁, edgeWeight_def, ← hsub] using h₁
      have hw₂ : 2 ≤ w₂ := by
        have hsub : (⟨s(u₂, v₂), he₂⟩ : G.graph.edgeSet) = ⟨s(j, c), hadj_j⟩ := Subtype.ext he₂_eq
        simpa only [w₂, edgeWeight_def, ← hsub] using h₂
      let a : V →₀ ℕ :=
        Finsupp.single i (w₁ - 1) + Finsupp.single c (w₁ + w₂) + Finsupp.single j (w₂ - 1)
      have hmem_ic : MvPolynomial.monomial a (1 : R) ∈ (G.edgeIdeal R).integralClosureIdeal :=
        two_nonTrivial_edges_monomial_mem_integralClosure hij hi hj hadj_i hadj_j hw₁ hw₂
      have hmem_I : MvPolynomial.monomial a (1 : R) ∈ G.edgeIdeal R := by
        rwa [hic.integralClosureIdeal_eq] at hmem_ic
      rw [G.monomial_mem_edgeIdeal_iff R a] at hmem_I
      obtain ⟨x, y, hxy, hax, hay⟩ := hmem_I
      have hxy_star : (starGraph c).Adj x y := hG ▸ hxy
      rw [starGraph_adj] at hxy_star
      obtain ⟨u, huc, hwu⟩ : ∃ u : V, u ≠ c ∧
          ∀ (h : G.graph.Adj u c), (G.edgeWeight h : ℕ) ≤ a u := by
        rcases hxy_star.2 with rfl | rfl
        · refine ⟨y, hxy_star.1.symm, fun h ↦ ?_⟩
          rw [G.edgeWeight_symm hxy]
          exact hay
        · exact ⟨x, hxy_star.1, fun _ ↦ hax⟩
      by_cases hui : u = i
      · subst hui
        have hle := hwu hadj_i
        have hai : a u = w₁ - 1 := by simp [a, hi, hij.symm]
        rw [hai] at hle
        omega
      · by_cases huj : u = j
        · subst huj
          have hle := hwu hadj_j
          have haj : a u = w₂ - 1 := by simp [a, hj, hij]
          rw [haj] at hle
          omega
        · have hadj_u : G.graph.Adj u c := by rw [hG, starGraph_adj]; exact ⟨huc, Or.inr rfl⟩
          have hle := hwu hadj_u
          have hpos : 1 ≤ (G.edgeWeight hadj_u : ℕ) := G.edgeWeight_pos hadj_u
          have ha0 : a u = 0 := by simp [a, Ne.symm hui, Ne.symm huc, Ne.symm huj]
          rw [ha0] at hle
          omega

end SubsingletonNonTrivial

/-! ### 3. Unified integer LP rounding and normality for weighted star graphs -/

section StarNormality

/-- Greedy natural-number budget allocation: if `k ≤ ∑ u ∈ s, a u`, then there exists
`z : V → ℕ` with `z u ≤ a u` for all `u ∈ s`, `z u = 0` outside `s`, and `∑ u ∈ s, z u = k`. -/
private lemma exists_le_and_sum_eq {V : Type*} (s : Finset V) (a : V → ℕ)
    (k : ℕ) (hk : k ≤ ∑ u ∈ s, a u) :
    ∃ z : V → ℕ, (∀ u ∈ s, z u ≤ a u) ∧ (∀ u ∉ s, z u = 0) ∧ ∑ u ∈ s, z u = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.sum_empty] at hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ ↦ rfl, by simp [hk0]⟩
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hk
    let zx : ℕ := min k (a x)
    have hrem : k - zx ≤ ∑ u ∈ s, a u := by
      have : k ≤ a x + ∑ u ∈ s, a u := hk
      have : zx = min k (a x) := rfl
      omega
    obtain ⟨z', hz'le, hz'out, hz'sum⟩ := ih (k - zx) hrem
    refine ⟨fun u ↦ if u = x then zx else z' u, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · simp [zx]
      · have hne : u ≠ x := fun h ↦ hx (h ▸ hus)
        simpa [hne] using hz'le u hus
    · intro u hu
      have hne : u ≠ x := fun h ↦ hu (h ▸ Finset.mem_insert_self x s)
      have hus : u ∉ s := fun h ↦ hu (Finset.mem_insert_of_mem h)
      simpa [hne] using hz'out u hus
    · rw [Finset.sum_insert hx, ite_eq_left rfl]
      have hcongr : ∑ u ∈ s, (if u = x then zx else z' u) = ∑ u ∈ s, z' u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : u ≠ x := fun h ↦ hx (h ▸ hu)
        rw [ite_eq_right hne]
      rw [hcongr, hz'sum]
      have : zx ≤ k := Nat.min_le_left k (a x)
      omega

/-- Core integer rounding step for the star LP system with one distinguished weight `w₁ ≥ 1`
at leaf `u₀` and weight `1` at all other leaves. -/
private lemma star_lp_integer_rounding {L : Type*} [Fintype L] (u₀ : L) (w : L → ℕ)
    (hw₀ : 1 ≤ w u₀) (hw_other : ∀ u : L, u ≠ u₀ → w u = 1)
    (aL : L → ℕ) (ac k : ℕ) (yL : L → ℝ)
    (hy0 : ∀ u, 0 ≤ yL u)
    (hyleaf : ∀ u, (w u : ℝ) * yL u ≤ (aL u : ℝ))
    (hycenter : ∑ u : L, (w u : ℝ) * yL u ≤ (ac : ℝ))
    (hysum : (k : ℝ) ≤ ∑ u : L, yL u) :
    ∃ zL : L → ℕ,
      (∀ u, w u * zL u ≤ aL u) ∧
      ∑ u : L, w u * zL u ≤ ac ∧
      k ≤ ∑ u : L, zL u := by
  classical
  let L' : Finset L := Finset.univ.erase u₀
  have hsplit_y : ∑ u : L, yL u = yL u₀ + ∑ u ∈ L', yL u := by
    rw [← Finset.add_sum_erase Finset.univ yL (Finset.mem_univ u₀)]
  have hsplit_center :
      ∑ u : L, (w u : ℝ) * yL u = (w u₀ : ℝ) * yL u₀ + ∑ u ∈ L', yL u := by
    rw [← Finset.add_sum_erase Finset.univ (fun u ↦ (w u : ℝ) * yL u) (Finset.mem_univ u₀)]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hw_other u (Finset.mem_erase.mp hu).1, Nat.cast_one, one_mul]
  have hac_ge_k : k ≤ ac := by
    have hreal : (k : ℝ) ≤ (ac : ℝ) := by
      have hw1_real : (1 : ℝ) ≤ (w u₀ : ℝ) := by exact_mod_cast hw₀
      have hyu0_le : yL u₀ ≤ (w u₀ : ℝ) * yL u₀ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1_real (hy0 u₀)
      calc
        (k : ℝ) ≤ yL u₀ + ∑ u ∈ L', yL u := by rwa [← hsplit_y]
        _ ≤ (w u₀ : ℝ) * yL u₀ + ∑ u ∈ L', yL u := add_le_add_left hyu0_le _
        _ ≤ (ac : ℝ) := by rwa [← hsplit_center]
    exact_mod_cast hreal
  set b : ℕ := ∑ u ∈ L', aL u
  by_cases hkb : k ≤ b
  · obtain ⟨z, hz_le, hz_out, hz_sum⟩ := exists_le_and_sum_eq L' aL k hkb
    refine ⟨z, ?_, ?_, ?_⟩
    · intro u
      by_cases hu : u = u₀
      · subst hu
        rw [hz_out u (Finset.notMem_erase u Finset.univ), mul_zero]
        exact Nat.zero_le _
      · rw [hw_other u hu, one_mul]
        exact hz_le u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
    · rw [← Finset.add_sum_erase Finset.univ (fun u ↦ w u * z u) (Finset.mem_univ u₀)]
      rw [hz_out u₀ (Finset.notMem_erase u₀ Finset.univ), mul_zero, zero_add]
      have hsum_L' : ∑ u ∈ L', w u * z u = ∑ u ∈ L', z u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hw_other u (Finset.mem_erase.mp hu).1, one_mul]
      rw [hsum_L', hz_sum]
      exact hac_ge_k
    · rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ u₀)]
      rw [hz_out u₀ (Finset.notMem_erase u₀ Finset.univ), zero_add, hz_sum]
  · push Not at hkb
    let zL : L → ℕ := fun u ↦ if u = u₀ then k - b else aL u
    have hyL'_le_b : ∑ u ∈ L', yL u ≤ (b : ℝ) := by
      have hle : ∑ u ∈ L', yL u ≤ ∑ u ∈ L', (aL u : ℝ) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have h := hyleaf u
        rwa [hw_other u (Finset.mem_erase.mp hu).1, Nat.cast_one, one_mul] at h
      simpa only [b, Nat.cast_sum] using hle
    have hyu₀_ge : ((k - b : ℕ) : ℝ) ≤ yL u₀ := by
      rw [Nat.cast_sub hkb.le]
      linarith [hysum, hsplit_y, hyL'_le_b]
    refine ⟨zL, ?_, ?_, ?_⟩
    · intro u
      by_cases hu : u = u₀
      · subst hu
        have hreal : ((w u * (k - b) : ℕ) : ℝ) ≤ (aL u : ℝ) := by
          rw [Nat.cast_mul]
          calc
            (w u : ℝ) * ((k - b : ℕ) : ℝ) ≤ (w u : ℝ) * yL u :=
              mul_le_mul_of_nonneg_left hyu₀_ge (Nat.cast_nonneg (w u))
            _ ≤ (aL u : ℝ) := hyleaf u
        have hnat : w u * (k - b) ≤ aL u := by exact_mod_cast hreal
        simpa only [zL, ite_eq_left rfl] using hnat
      · simp only [zL, ite_eq_right hu]
        rw [hw_other u hu, one_mul]
    · rw [← Finset.add_sum_erase Finset.univ (fun u ↦ w u * zL u) (Finset.mem_univ u₀)]
      have hsum_L' : ∑ u ∈ L', w u * zL u = b := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
        simp only [zL, ite_eq_right hne]
        rw [hw_other u hne, one_mul]
      rw [hsum_L']
      simp only [zL, ite_eq_left rfl]
      have hreal : ((w u₀ * (k - b) + b : ℕ) : ℝ) ≤ (ac : ℝ) := by
        have hw1_sub : (0 : ℝ) ≤ (w u₀ : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (w u₀ : ℝ) := by exact_mod_cast hw₀
          linarith
        have hmul : ((w u₀ : ℝ) - 1) * ((k - b : ℕ) : ℝ) ≤ ((w u₀ : ℝ) - 1) * yL u₀ :=
          mul_le_mul_of_nonneg_left hyu₀_ge hw1_sub
        have hcast : ((w u₀ * (k - b) + b : ℕ) : ℝ) =
            ((w u₀ : ℝ) - 1) * ((k - b : ℕ) : ℝ) + (k : ℝ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkb.le]
          ring
        rw [hcast]
        linarith [hmul, hysum, hsplit_y, hsplit_center, hycenter]
      exact_mod_cast hreal
    · rw [← Finset.add_sum_erase Finset.univ zL (Finset.mem_univ u₀)]
      have hsum_L' : ∑ u ∈ L', zL u = b := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [zL, ite_eq_right (Finset.mem_erase.mp hu).1]
      rw [hsum_L']
      simp only [zL, ite_eq_left rfl]
      omega

/-- Bijection between non-center vertices `{u : V // u ≠ c}` and edges of a star graph centered at
`c`. -/
private noncomputable def starLeafEquivEdge {V : Type*} {G : EdgeWeightedGraph V} {c : V}
    (hG : G.graph = starGraph c) : {u : V // u ≠ c} ≃ G.graph.edgeSet :=
  Equiv.ofBijective
    (fun u ↦ ⟨s(u.1, c), by
      rw [hG, mem_edgeSet, starGraph_adj]
      exact ⟨u.2, Or.inr rfl⟩⟩)
    ⟨fun u v huv ↦ by
      apply Subtype.ext
      have hval : s(u.1, c) = s(v.1, c) := congrArg Subtype.val huv
      have hmem : u.1 ∈ s(v.1, c) := hval ▸ Sym2.mem_mk_left u.1 c
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · exact h1
      · exact (u.2 h2).elim,
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (starGraph c).Adj x y := hG ▸ he
        rw [starGraph_adj] at hadj
        rcases hadj.2 with rfl | rfl
        · exact ⟨⟨y, hadj.1.symm⟩, Subtype.ext Sym2.eq_swap⟩
        · exact ⟨⟨x, hadj.1⟩, rfl⟩⟩

variable {V R : Type*} [CommRing R] [IsDomain R]

/-- **Normality of weighted star graphs with at most one non-trivial edge**:
if `G.graph = SimpleGraph.starGraph c` on a finite vertex type `V` and at most one edge of `G` has
weight at least `2`, then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_starGraph_of_subsingleton [Finite V]
    {G : EdgeWeightedGraph V} {c : V} (hG : G.graph = starGraph c)
    (hsub : G.nonTrivialEdgeSet.Subsingleton) :
    (G.edgeIdeal R).IsNormalIdeal := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hfinE : Fintype G.graph.edgeSet := Fintype.ofFinite _
  by_cases hempty : IsEmpty {u : V // u ≠ c}
  · have hbot : G.graph = ⊥ := by
      ext u v
      rw [hG, starGraph_adj, bot_adj, iff_false]
      rintro ⟨hne, rfl | rfl⟩
      · exact hempty.false ⟨v, hne.symm⟩
      · exact hempty.false ⟨u, hne⟩
    exact G.isNormalIdeal_edgeIdeal_of_eq_bot hbot
  · rw [not_isEmpty_iff] at hempty
    let φ : {u : V // u ≠ c} ≃ G.graph.edgeSet := starLeafEquivEdge hG
    obtain ⟨u₀, hu₀_other⟩ : ∃ u₀ : {u : V // u ≠ c},
        ∀ u : {u : V // u ≠ c}, u ≠ u₀ → (G.weight (φ u) : ℕ) = 1 := by
      by_cases hnt : G.nonTrivialEdgeSet.Nonempty
      · obtain ⟨e₀, he₀⟩ := hnt
        refine ⟨φ.symm e₀, fun u hu ↦ ?_⟩
        have hne_e : φ u ≠ e₀ := fun h ↦ hu (by simpa using congrArg φ.symm h)
        have hnot : φ u ∉ G.nonTrivialEdgeSet := fun hmem ↦ hne_e (hsub hmem he₀)
        rw [mem_nonTrivialEdgeSet_iff] at hnot
        have hpos : 1 ≤ (G.weight (φ u) : ℕ) := (G.weight (φ u)).pos
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hnt
        obtain ⟨u₀⟩ := hempty
        refine ⟨u₀, fun u _ ↦ ?_⟩
        have hnot : φ u ∉ G.nonTrivialEdgeSet := by rw [hnt]; exact Set.notMem_empty _
        rw [mem_nonTrivialEdgeSet_iff] at hnot
        have hpos : 1 ≤ (G.weight (φ u) : ℕ) := (G.weight (φ u)).pos
        omega
    have hφ_val : ∀ u : {u : V // u ≠ c}, (φ u).1 = s(u.1, c) := fun _ ↦ rfl
    have hexp_leaf : ∀ (u v : {u : V // u ≠ c}),
        G.edgeExponent (φ u) v.1 = if u = v then (G.weight (φ u) : ℕ) else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl]
        exact G.edgeExponent_apply_of_mem (by rw [hφ_val]; exact Sym2.mem_mk_left u.1 c)
      · rw [ite_eq_right huv]
        apply G.edgeExponent_apply_of_notMem
        rw [hφ_val, Sym2.mem_iff]
        push Not
        exact ⟨fun h ↦ huv (Subtype.ext h.symm), v.2⟩
    have hexp_center : ∀ u : {u : V // u ≠ c},
        G.edgeExponent (φ u) c = (G.weight (φ u) : ℕ) := fun u ↦
      G.edgeExponent_apply_of_mem (by rw [hφ_val]; exact Sym2.mem_mk_right u.1 c)
    rw [Ideal.isNormalIdeal_iff]
    intro k _hk
    rw [G.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial k]
    intro a ha
    rw [G.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k a] at ha
    obtain ⟨y, hy0, hyle, hysum⟩ := ha
    rw [G.monomial_mem_edgeIdeal_pow_iff k a]
    let yL : {u : V // u ≠ c} → ℝ := fun u ↦ y (φ u)
    have hyL_sum : (k : ℝ) ≤ ∑ u : {u : V // u ≠ c}, yL u := by
      rwa [Fintype.sum_equiv φ yL y (fun _ ↦ rfl)]
    have hyL_leaf : ∀ u : {u : V // u ≠ c}, (G.weight (φ u) : ℝ) * yL u ≤ (a u.1 : ℝ) := by
      intro u
      have h := hyle u.1
      rw [← Fintype.sum_equiv φ (fun v ↦ (G.edgeExponent (φ v) u.1 : ℝ) * yL v)
        (fun e ↦ (G.edgeExponent e u.1 : ℝ) * y e) (fun _ ↦ rfl)] at h
      have hsingle :
          ∑ v : {v : V // v ≠ c}, (G.edgeExponent (φ v) u.1 : ℝ) * yL v =
            (G.weight (φ u) : ℝ) * yL u := by
        rw [Finset.sum_eq_single u]
        · rw [hexp_leaf u u, ite_eq_left rfl]
        · intro v _ hvu
          rw [hexp_leaf v u, ite_eq_right hvu, Nat.cast_zero, zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_univ u)).elim
      rwa [hsingle] at h
    have hyL_center :
        ∑ u : {u : V // u ≠ c}, (G.weight (φ u) : ℝ) * yL u ≤ (a c : ℝ) := by
      have h := hyle c
      rw [← Fintype.sum_equiv φ (fun v ↦ (G.edgeExponent (φ v) c : ℝ) * yL v)
        (fun e ↦ (G.edgeExponent e c : ℝ) * y e) (fun _ ↦ rfl)] at h
      simpa only [hexp_center] using h
    obtain ⟨zL, hzL_leaf, hzL_center, hzL_sum⟩ :=
      star_lp_integer_rounding u₀ (fun u ↦ (G.weight (φ u) : ℕ)) (G.weight (φ u₀)).pos
        hu₀_other (fun u ↦ a u.1) (a c) k yL (fun u ↦ hy0 (φ u)) hyL_leaf hyL_center hyL_sum
    refine ⟨fun e ↦ zL (φ.symm e), fun v ↦ ?_, ?_⟩
    · have hsum :
          ∑ e : G.graph.edgeSet, G.edgeExponent e v * zL (φ.symm e) =
            ∑ u : {u : V // u ≠ c}, G.edgeExponent (φ u) v * zL u := by
        refine (Fintype.sum_equiv φ (fun u ↦ G.edgeExponent (φ u) v * zL u)
          (fun e ↦ G.edgeExponent e v * zL (φ.symm e)) fun u ↦ ?_).symm
        simp
      rw [hsum]
      by_cases hvc : v = c
      · subst hvc
        simpa only [hexp_center] using hzL_center
      · let v' : {u : V // u ≠ c} := ⟨v, hvc⟩
        have hsingle :
            ∑ u : {u : V // u ≠ c}, G.edgeExponent (φ u) v'.1 * zL u =
              (G.weight (φ v') : ℕ) * zL v' := by
          rw [Finset.sum_eq_single v']
          · rw [hexp_leaf v' v', ite_eq_left rfl]
          · intro u _ huv
            rw [hexp_leaf u v', ite_eq_right huv, zero_mul]
          · intro hnot
            exact (hnot (Finset.mem_univ v')).elim
        rw [show v = v'.1 from rfl, hsingle]
        exact hzL_leaf v'
    · have hsum :
          ∑ e : G.graph.edgeSet, zL (φ.symm e) = ∑ u : {u : V // u ≠ c}, zL u :=
        (Fintype.sum_equiv φ zL (fun e ↦ zL (φ.symm e)) fun u ↦ by simp).symm
      rw [hsum]
      exact hzL_sum

/-- **Normality of integrally closed edge-weighted star graphs (coordinate-free)**:
if `G` is an edge-weighted star graph centered at `c : V` on a finite vertex type `V` over a
commutative integral domain `R`, and `G.edgeIdeal R` is integrally closed, then `G.edgeIdeal R` is
normal. -/
theorem isNormalIdeal_edgeIdeal_of_starGraph [Finite V]
    {G : EdgeWeightedGraph V} {c : V} (hG : G.graph = starGraph c)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    (G.edgeIdeal R).IsNormalIdeal :=
  G.isNormalIdeal_edgeIdeal_of_starGraph_of_subsingleton hG
    (G.subsingleton_nonTrivialEdgeSet_of_starGraph hG hic)

/-- **Normality of integrally closed `n`-vertex edge-weighted star graphs**:
if `G : EdgeWeightedGraph (Fin n)` has underlying graph `SimpleGraph.finStarGraph n` over a
commutative integral domain `R` and `G.edgeIdeal R` is integrally closed, then `G.edgeIdeal R` is
normal. -/
theorem isNormalIdeal_edgeIdeal_of_finStarGraph {n : ℕ}
    {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = finStarGraph n)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    (G.edgeIdeal R).IsNormalIdeal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact G.isNormalIdeal_edgeIdeal_of_eq_bot (hG.trans finStarGraph_zero)
  · exact G.isNormalIdeal_edgeIdeal_of_starGraph (hG.trans (finStarGraph_eq_starGraph hn)) hic

end StarNormality

end EdgeWeightedGraph

end SimpleGraph

end Papers.arxiv_2308_06016

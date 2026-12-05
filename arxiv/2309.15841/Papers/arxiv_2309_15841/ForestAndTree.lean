module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Spectral properties of edge Laplacian matrix", arXiv:2309.15841,
   https://arxiv.org/abs/2309.15841v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2309_15841.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Edge Adjacency Nilpotency for Forests and Edge Laplacian Spectrum of Trees

Proves that the edge adjacency matrix `M` of a finite simple graph `G` is nilpotent (over any
characteristic-zero semiring) if and only if `G` is a forest (`G.IsAcyclic`), proves that for a
connected finite graph `G` the characteristic polynomials (and complex eigenvalue multiplicities)
of the edge Laplacian matrix `N` and the edge degree matrix `D` coincide if and only if `G` is a
tree (`G.IsTree`), establishes the exact factored characteristic polynomial and eigenvalue
multiplicity formula for `N` on trees, and provides compiling counterexamples to the ungrouped
multiplicity phrasing in the paper's tree corollary. All results hold under standard Lean axioms.

## Main declarations

- `edgeAdjacencyMatrix_pow_card_eq_zero_of_isAcyclic`: for any finite forest `G` and semiring `R`,
  `edgeAdjacencyMatrix G R ^ Fintype.card V = 0`.
- `isNilpotent_edgeAdjacencyMatrix_iff_isAcyclic`: over a characteristic-zero semiring `R`,
  `IsNilpotent (edgeAdjacencyMatrix G R) ↔ G.IsAcyclic`.
- `charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_of_isAcyclic`: for any finite forest `G`
  and commutative ring `R`, `(edgeLaplacianMatrix G R).charpoly = (edgeDegMatrix G R).charpoly`.
- `isAcyclic_of_charpoly_edgeLaplacianMatrix_eq`: over a characteristic-zero commutative ring `R`,
  `(edgeLaplacianMatrix G R).charpoly = (edgeDegMatrix G R).charpoly` implies `G.IsAcyclic` via
  strong induction on principal minor cycle lengths and Cayley–Hamilton.
- `charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_iff_isTree` and
  `rootMultiplicity_edgeLaplacianMatrix_eq_edgeDegMatrix_iff_isTree`: for connected `G`, `N` and
  `D` share the same characteristic polynomial (equivalently, the same complex eigenvalues with
  algebraic multiplicities) if and only if `G` is a tree.
- `charpoly_edgeDegMatrix_eq_prod_vertices`, `charpoly_edgeLaplacianMatrix_of_isTree`, and
  `rootMultiplicity_edgeLaplacianMatrix_of_isTree`: sharp vertex-grouped characteristic polynomial
  and algebraic multiplicity formulas on trees.
- `counterexample_tree_leaf_multiplicity_at_least_two`, `counterexample_pathGraph_six_corollary`,
  and `counterexample_singleton_tree_corollary`: compiling counterexamples on nontrivial trees,
  `pathGraph 6`, and the singleton tree.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.15841v1`), Section 2
(lines 240–426: Table 1, Theorem 2, Theorem 3, and Corollary 4).

## Formalization Notes

In Corollary 4 (`main.tex`, lines 423–426), the algebraic multiplicity of an eigenvalue `μ` of `N`
on a tree equals the sum of vertex degrees `d_v` over all vertices `v` satisfying `d_v - 1 = μ`
(rather than a single vertex's degree `d_i`, and on the singleton tree `n = 1` with `d_1 = 0`,
`d_1 - 1 = -1` has multiplicity `0` and is not an eigenvalue). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_15841

open SimpleGraph Matrix Polynomial

/-! ### 1. Non-Backtracking Walks and Nilpotency of `M` on Forests -/

section ForestNilpotency

private lemma dart_fst_ne_snd_iff_edge_ne {V : Type*} {G : SimpleGraph V}
    {d₁ d₂ : G.Dart} (h : d₁.snd = d₂.fst) :
    d₁.fst ≠ d₂.snd ↔ d₁.edge ≠ d₂.edge := by
  have h1 : d₁.edge = s(d₁.fst, d₁.snd) := rfl
  have h2 : d₂.edge = s(d₂.fst, d₂.snd) := rfl
  rw [h1, h2, ne_eq, ne_eq, Sym2.eq_iff]
  constructor
  · rintro hne (⟨ha, _⟩ | ⟨ha, _⟩)
    · exact d₁.adj.ne (ha.trans h.symm)
    · exact hne ha
  · rintro hne ha
    exact hne (.inr ⟨ha, h⟩)

/-- Over any semiring `R`, powers of `edgeAdjacencyMatrix G R` are obtained from powers of
`edgeAdjacencyMatrix G ℕ` by applying `Nat.castRingHom R` entrywise. -/
theorem edgeAdjacencyMatrix_pow_eq_map_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] (k : ℕ) :
    edgeAdjacencyMatrix G R ^ k =
      (edgeAdjacencyMatrix G ℕ ^ k).map (Nat.castRingHom R) := by
  rw [Matrix.map_pow,
    edgeAdjacencyMatrix_map G ℕ (Nat.castRingHom R) (map_zero _) (map_one _)]

private lemma one_le_edgeAdjacencyMatrix_nat_pow_of_seq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (f : ℕ → G.Dart)
    (hf : ∀ i : ℕ, edgeAdjacencyMatrix G ℕ (f i) (f (i + 1)) = 1) :
    ∀ k : ℕ, 1 ≤ (edgeAdjacencyMatrix G ℕ ^ k) (f 0) (f k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Matrix.mul_apply]
    have hle := Finset.single_le_sum
      (f := fun d ↦ (edgeAdjacencyMatrix G ℕ ^ k) (f 0) d * edgeAdjacencyMatrix G ℕ d (f (k + 1)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (f k))
    have ih := one_le_edgeAdjacencyMatrix_nat_pow_of_seq f hf k
    rw [hf k, mul_one] at hle
    exact ih.trans hle

private lemma exists_nonbacktracking_walk_of_pow_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (k : ℕ) (d₀ d' : G.Dart), (edgeAdjacencyMatrix G ℕ ^ k) d₀ d' ≠ 0 →
      ∃ w : G.Walk d₀.fst d'.snd,
        w.length = k + 1 ∧ w.edges.head? = some d₀.edge ∧ List.IsChain (· ≠ ·) w.edges
  | 0, d₀, d', hne => by
    simp only [pow_zero, Matrix.one_apply] at hne
    have hd : d₀ = d' := by
      by_contra h
      exact hne (ite_eq_right_iff.mpr fun heq ↦ absurd heq h)
    subst hd
    refine ⟨Walk.cons d₀.adj Walk.nil, rfl, rfl, ?_⟩
    simp
  | k + 1, d₀, d', hne => by
    rw [pow_succ', Matrix.mul_apply] at hne
    obtain ⟨d₁, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hM : edgeAdjacencyMatrix G ℕ d₀ d₁ ≠ 0 := left_ne_zero_of_mul hmul
    have hpow : (edgeAdjacencyMatrix G ℕ ^ k) d₁ d' ≠ 0 := right_ne_zero_of_mul hmul
    rw [edgeAdjacencyMatrix_apply] at hM
    have hcond : d₀.snd = d₁.fst ∧ d₀.fst ≠ d₁.snd := by
      by_contra h
      exact hM (ite_eq_right_iff.mpr fun hc ↦ absurd hc h)
    have hedge : d₀.edge ≠ d₁.edge := (dart_fst_ne_snd_iff_edge_ne hcond.1).mp hcond.2
    obtain ⟨w₁, hlen, hhead, hchain⟩ :=
      exists_nonbacktracking_walk_of_pow_ne_zero k d₁ d' hpow
    let w₁' : G.Walk d₀.snd d'.snd := w₁.copy hcond.1.symm rfl
    refine ⟨Walk.cons d₀.adj w₁', ?_, ?_, ?_⟩
    · simp [w₁', hlen]
    · rfl
    · have hw₁'_edges : w₁'.edges = w₁.edges := Walk.edges_copy w₁ hcond.1.symm rfl
      rw [Walk.edges_cons, hw₁'_edges, List.isChain_cons]
      refine ⟨?_, hchain⟩
      intro b hb
      rw [hhead] at hb
      obtain rfl := Option.some.inj hb.symm
      exact hedge

/-- If `G` is a finite forest (`G.IsAcyclic`), then over any semiring `R` the `|V|`-th power of
the edge adjacency matrix `M` is zero. -/
theorem edgeAdjacencyMatrix_pow_card_eq_zero_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [Semiring R] (hG : G.IsAcyclic) :
    edgeAdjacencyMatrix G R ^ Fintype.card V = 0 := by
  suffices hnat : edgeAdjacencyMatrix G ℕ ^ Fintype.card V = 0 by
    rw [edgeAdjacencyMatrix_pow_eq_map_nat G R, hnat]
    ext d₁ d₂
    simp
  ext d₀ d'
  simp only [Matrix.zero_apply]
  by_contra hne
  obtain ⟨w, hlen, _, hchain⟩ :=
    exists_nonbacktracking_walk_of_pow_ne_zero (Fintype.card V) d₀ d' hne
  have hpath : w.IsPath := (hG.isPath_iff_isChain w).mpr hchain
  have hcard : w.support.length ≤ Fintype.card V := hpath.support_nodup.length_le_card
  rw [Walk.length_support, hlen] at hcard
  omega

private lemma cycle_periodic_dart_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    let L := c.length
    have hL : 0 < L := by have := hc.three_le_length; omega
    let f : ℕ → G.Dart := fun i ↦
      c.darts[i % L]'(by rw [Walk.length_darts]; exact Nat.mod_lt _ hL)
    ∀ i : ℕ, edgeAdjacencyMatrix G ℕ (f i) (f (i + 1)) = 1 := by
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have hL : 0 < c.length := by omega
  intro L hL' f i
  have hr : i % L < L := Nat.mod_lt _ hL
  have hmod : (i + 1) % L = (i % L + 1) % L := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
  rw [edgeAdjacencyMatrix_apply]
  refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ?_)
  by_cases hr1 : i % L + 1 < L
  · have hmod' : (i + 1) % L = i % L + 1 := by rw [hmod, Nat.mod_eq_of_lt hr1]
    have hsnd : (f i).snd = (f (i + 1)).fst := by
      dsimp only [f]
      simp only [hmod', Walk.snd_darts_getElem, Walk.fst_darts_getElem, List.getElem_tail,
        List.getElem_dropLast]
    refine ⟨hsnd, (dart_fst_ne_snd_iff_edge_ne hsnd).mpr ?_⟩
    dsimp only [f]
    simp only [hmod', Walk.edge_getElem_darts]
    intro heq
    have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  · have hreq : i % L + 1 = L := by omega
    have hmod' : (i + 1) % L = 0 := by rw [hmod, hreq, Nat.mod_self]
    have hsnd : (f i).snd = (f (i + 1)).fst := by
      dsimp only [f]
      simp only [hmod', Walk.snd_darts_getElem, Walk.fst_darts_getElem, List.getElem_tail,
        List.getElem_dropLast, hreq]
      change c.support[c.length] = c.support[0]
      rw [Walk.support_getElem_length, Walk.support_getElem_zero]
    refine ⟨hsnd, (dart_fst_ne_snd_iff_edge_ne hsnd).mpr ?_⟩
    dsimp only [f]
    simp only [hmod', Walk.edge_getElem_darts]
    intro heq
    have hinj := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega

/-- The edge adjacency matrix `M` of a finite simple graph `G` over a characteristic-zero semiring
`R` is nilpotent if and only if `G` is a forest (`G.IsAcyclic`). -/
theorem isNilpotent_edgeAdjacencyMatrix_iff_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] [CharZero R] :
    IsNilpotent (edgeAdjacencyMatrix G R) ↔ G.IsAcyclic := by
  constructor
  · rintro ⟨K, hK⟩
    rw [edgeAdjacencyMatrix_pow_eq_map_nat] at hK
    have hK_nat : edgeAdjacencyMatrix G ℕ ^ K = 0 := by
      ext d₁ d₂
      have h0 := congrFun (congrFun hK d₁) d₂
      simpa using h0
    by_contra hnot
    rw [not_isAcyclic_iff_exists_isCycle] at hnot
    obtain ⟨u, c, hc⟩ := hnot
    have hL3 : 3 ≤ c.length := hc.three_le_length
    have hL0 : 0 < c.length := by omega
    let f : ℕ → G.Dart := fun i ↦
      c.darts[i % c.length]'(by rw [Walk.length_darts]; exact Nat.mod_lt _ hL0)
    have hf : ∀ i : ℕ, edgeAdjacencyMatrix G ℕ (f i) (f (i + 1)) = 1 :=
      cycle_periodic_dart_step hc
    have hle := one_le_edgeAdjacencyMatrix_nat_pow_of_seq f hf ((K + 1) * c.length)
    have hf_per : f ((K + 1) * c.length) = f 0 := by
      dsimp only [f]
      simp [Nat.mul_mod_left]
    rw [hf_per] at hle
    have hzero : edgeAdjacencyMatrix G ℕ ^ ((K + 1) * c.length) = 0 := by
      rw [pow_mul, pow_succ, hK_nat, zero_mul, zero_pow (by omega)]
    rw [hzero, Matrix.zero_apply] at hle
    omega
  · intro hG
    exact ⟨Fintype.card V, edgeAdjacencyMatrix_pow_card_eq_zero_of_isAcyclic R hG⟩

end ForestNilpotency

/-! ### 2. Characteristic Polynomial Equality and Tree Characterization -/

section TreeCharacterization

private lemma prod_edgeLaplacianMatrix_perm_eq_zero_of_isAcyclic {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*} [CommRing R]
    (hG : G.IsAcyclic) (s : Finset G.Dart) {σ : Equiv.Perm s} (hσ : σ ≠ 1) :
    (∏ x : s, edgeLaplacianMatrix G R x.1 (σ x).1) = 0 := by
  by_contra hne
  have hfac : ∀ x : s, edgeLaplacianMatrix G R x.1 (σ x).1 ≠ 0 := fun x ↦
    fun hx ↦ hne (Finset.prod_eq_zero (Finset.mem_univ x) hx)
  have ⟨x₀, hx₀⟩ : ∃ x₀ : s, σ x₀ ≠ x₀ := by
    by_contra! h
    exact hσ (Equiv.ext h)
  let f : ℕ → G.Dart := fun i ↦ ((σ ^ i) x₀).1
  have hf : ∀ i : ℕ, edgeAdjacencyMatrix G ℕ (f i) (f (i + 1)) = 1 := by
    intro i
    let y : s := (σ ^ i) x₀
    have hy_step : (σ ^ (i + 1)) x₀ = σ y := by rw [pow_succ', Equiv.Perm.mul_apply]
    have hy_ne : σ y ≠ y := by
      intro heq
      have hcomm : (σ * σ ^ i) x₀ = (σ ^ i * σ) x₀ := by rw [← pow_succ', ← pow_succ]
      simp only [Equiv.Perm.mul_apply] at hcomm
      rw [hcomm] at heq
      exact hx₀ ((σ ^ i).injective heq)
    have hy_val_ne : y.1 ≠ (σ y).1 := fun hv ↦ hy_ne (Subtype.ext hv.symm)
    have hN := hfac y
    rw [edgeLaplacianMatrix_apply, ite_eq_right_iff.mpr (fun hv ↦ absurd hv hy_val_ne),
      zero_sub, neg_ne_zero] at hN
    have hcond : y.1.snd = (σ y).1.fst ∧ y.1.fst ≠ (σ y).1.snd := by
      by_contra hc
      exact hN (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    dsimp only [f]
    rw [hy_step, edgeAdjacencyMatrix_apply]
    exact ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc
  have hle := one_le_edgeAdjacencyMatrix_nat_pow_of_seq f hf (Fintype.card V)
  rw [edgeAdjacencyMatrix_pow_card_eq_zero_of_isAcyclic ℕ hG, Matrix.zero_apply] at hle
  omega

/-- For any finite forest `G` (`G.IsAcyclic`) and commutative ring `R`, the edge Laplacian matrix
`N` and the edge degree matrix `D` have the same characteristic polynomial. -/
theorem charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_of_isAcyclic {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [CommRing R]
    (hG : G.IsAcyclic) :
    (edgeLaplacianMatrix G R).charpoly = (edgeDegMatrix G R).charpoly := by
  nontriviality R
  ext k
  let q := Fintype.card G.Dart
  by_cases hk : q < k
  · have hdegN : (edgeLaplacianMatrix G R).charpoly.natDegree = q :=
      Matrix.charpoly_natDegree_eq_dim _
    have hdegD : (edgeDegMatrix G R).charpoly.natDegree = q :=
      Matrix.charpoly_natDegree_eq_dim _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegN ▸ hk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdegD ▸ hk)]
  · push Not at hk
    have hsub : q - (q - k) = k := Nat.sub_sub_self hk
    rw [← hsub, Matrix.charpoly_coeff_eq_sum_minors _ (q - k) (Nat.sub_le q k),
      Matrix.charpoly_coeff_eq_sum_minors _ (q - k) (Nat.sub_le q k)]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Matrix.det_transpose, Matrix.det_apply',
      ← Matrix.det_transpose ((edgeDegMatrix G R).submatrix Subtype.val Subtype.val),
      Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    by_cases hσ : σ = 1
    · subst hσ
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [x.1.adj.ne.symm]
    · rw [prod_edgeLaplacianMatrix_perm_eq_zero_of_isAcyclic hG s hσ, mul_zero]
      have ⟨x₀, hx₀⟩ : ∃ x₀ : s, σ x₀ ≠ x₀ := by
        by_contra! h
        exact hσ (Equiv.ext h)
      have hx₀_val : x₀.1 ≠ (σ x₀).1 := fun hv ↦ hx₀ (Subtype.ext hv.symm)
      have hD0 : edgeDegMatrix G R x₀.1 (σ x₀).1 = 0 := by simp [hx₀_val]
      rw [Finset.prod_eq_zero (Finset.mem_univ x₀) hD0, mul_zero]

private lemma cycle_reduction_of_smaller_cycles_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (ih : ∀ r < m, ∀ c : Equiv.Perm G.Dart, c.IsCycle → c.support.card = r →
      (∏ d ∈ c.support, edgeAdjacencyMatrix G ℤ d (c d)) = 0)
    {s : Finset G.Dart} (hs : s.card = m) {σ : Equiv.Perm s} (hσ : σ ≠ 1) :
    ((∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1) = 0 ∧
      (∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1) = 0) ∨
    ((Equiv.Perm.ofSubtype σ).IsCycle ∧ (Equiv.Perm.ofSubtype σ).support = s ∧
      ∀ x : s, σ x ≠ x) := by
  classical
  let σ' : Equiv.Perm G.Dart := Equiv.Perm.ofSubtype σ
  have ⟨x₀, hx₀⟩ : ∃ x₀ : s, σ x₀ ≠ x₀ := by
    by_contra! h
    exact hσ (Equiv.ext h)
  have hx₀' : σ' x₀.1 ≠ x₀.1 := by
    rw [Equiv.Perm.ofSubtype_apply_coe]
    exact fun h ↦ hx₀ (Subtype.ext h)
  let c : Equiv.Perm G.Dart := σ'.cycleOf x₀.1
  have hc : c.IsCycle := σ'.isCycle_cycleOf hx₀'
  have hc_sub_σ' : c.support ⊆ σ'.support := σ'.support_cycleOf_le x₀.1
  have hσ'_sub_s : σ'.support ⊆ s := by
    intro d hd
    by_contra hds
    exact (Equiv.Perm.mem_support.mp hd) (Equiv.Perm.ofSubtype_apply_of_not_mem σ hds)
  have hc_sub_s : c.support ⊆ s := hc_sub_σ'.trans hσ'_sub_s
  have hc_le : c.support.card ≤ m := hs ▸ Finset.card_le_card hc_sub_s
  by_cases hlt : c.support.card < m
  · left
    have hprod0 := ih c.support.card hlt c hc rfl
    obtain ⟨d, hd_mem, hd0⟩ : ∃ d ∈ c.support, edgeAdjacencyMatrix G ℤ d (c d) = 0 := by
      by_contra! hpos
      exact absurd hprod0 (Finset.prod_ne_zero_iff.mpr hpos)
    have hsame : σ'.SameCycle x₀.1 d :=
      (Equiv.Perm.mem_support_cycleOf_iff' hx₀').mp hd_mem
    have hcd : c d = σ' d := hsame.cycleOf_apply
    have hds : d ∈ s := hc_sub_s hd_mem
    let x : s := ⟨d, hds⟩
    have hσx : (σ x).1 = c d := by
      rw [hcd]
      exact (Equiv.Perm.ofSubtype_apply_coe σ x).symm
    have hMx : edgeAdjacencyMatrix G ℤ x.1 (σ x).1 = 0 := by
      change edgeAdjacencyMatrix G ℤ d (σ x).1 = 0
      rw [hσx, hd0]
    have hx_ne : x.1 ≠ (σ x).1 := by
      change d ≠ (σ x).1
      rw [hσx]
      exact (Equiv.Perm.mem_support.mp hd_mem).symm
    have hNx : edgeLaplacianMatrix G ℤ x.1 (σ x).1 = 0 := by
      rw [edgeLaplacianMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne,
        zero_sub, neg_eq_zero]
      rw [edgeAdjacencyMatrix_apply] at hMx
      exact hMx
    exact ⟨Finset.prod_eq_zero (Finset.mem_univ x) hMx,
      Finset.prod_eq_zero (Finset.mem_univ x) hNx⟩
  · right
    have hcard_eq : c.support.card = m := le_antisymm hc_le (not_lt.mp hlt)
    have hc_eq_s : c.support = s :=
      Finset.eq_of_subset_of_card_le hc_sub_s (by rw [hs, hcard_eq])
    have hσ'_eq_s : σ'.support = s :=
      Finset.Subset.antisymm hσ'_sub_s (hc_eq_s ▸ hc_sub_σ')
    have hσ'_eq_c : Equiv.Perm.ofSubtype σ = c := by
      apply Equiv.Perm.ext
      intro d
      change σ' d = c d
      by_cases hd : d ∈ c.support
      · have hsame : σ'.SameCycle x₀.1 d :=
          (Equiv.Perm.mem_support_cycleOf_iff' hx₀').mp hd
        exact hsame.cycleOf_apply.symm
      · have hd' : d ∉ σ'.support := by rwa [hσ'_eq_s, ← hc_eq_s]
        rw [Equiv.Perm.notMem_support.mp hd, Equiv.Perm.notMem_support.mp hd']
    refine ⟨by rw [hσ'_eq_c]; exact hc, hσ'_eq_s, fun x ↦ ?_⟩
    have hx_mem : x.1 ∈ σ'.support := hσ'_eq_s.symm ▸ x.2
    intro hfix
    apply Equiv.Perm.mem_support.mp hx_mem
    rw [Equiv.Perm.ofSubtype_apply_coe, hfix]

private lemma full_cycle_term_eq_neg_prod_edgeAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset G.Dart} {σ : Equiv.Perm s}
    (hc : (Equiv.Perm.ofSubtype σ).IsCycle)
    (hsupp : (Equiv.Perm.ofSubtype σ).support = s)
    (hmov : ∀ x : s, σ x ≠ x) :
    (Equiv.Perm.sign σ : ℤ) * (∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1) =
      - (∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1) := by
  classical
  have hsign : (Equiv.Perm.sign σ : ℤ) = - ((-1 : ℤ) ^ s.card) := by
    have hs1 : Equiv.Perm.sign σ = - ((-1 : ℤˣ) ^ s.card) := by
      rw [← Equiv.Perm.sign_ofSubtype σ, hc.sign, hsupp]
    have hs2 := congrArg (Units.val : ℤˣ → ℤ) hs1
    simpa only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one] using hs2
  have hprod :
      (∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1) =
        (-1 : ℤ) ^ s.card * ∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1 := by
    have hstep : ∀ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1 =
        - edgeAdjacencyMatrix G ℤ x.1 (σ x).1 := by
      intro x
      have hx_ne : x.1 ≠ (σ x).1 := fun h ↦ hmov x (Subtype.ext h.symm)
      rw [edgeLaplacianMatrix_apply, edgeAdjacencyMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne, zero_sub]
    simp_rw [hstep]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_coe]
  rw [hsign, hprod]
  have hpow : (-1 : ℤ) ^ s.card * (-1 : ℤ) ^ s.card = 1 := by
    rw [← mul_pow]
    norm_num
  calc (- ((-1 : ℤ) ^ s.card)) * ((-1 : ℤ) ^ s.card *
        ∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1)
      = - (((-1 : ℤ) ^ s.card * (-1 : ℤ) ^ s.card) *
        ∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1) := by ring
    _ = - (∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1) := by rw [hpow, one_mul]

private lemma prod_edgeAdjacency_cycle_eq_zero_of_charpoly_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchar : (edgeLaplacianMatrix G ℤ).charpoly = (edgeDegMatrix G ℤ).charpoly) :
    ∀ (m : ℕ) (c : Equiv.Perm G.Dart), c.IsCycle → c.support.card = m →
      (∏ d ∈ c.support, edgeAdjacencyMatrix G ℤ d (c d)) = 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c₀ hc₀ hm₀
    have hm2 : 2 ≤ m := hm₀ ▸ hc₀.two_le_card_support
    have hm_le : m ≤ Fintype.card G.Dart := hm₀ ▸ c₀.support.card_le_univ
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (Fintype.card G.Dart - m)) hchar
    rw [Matrix.charpoly_coeff_eq_sum_minors _ m hm_le,
      Matrix.charpoly_coeff_eq_sum_minors _ m hm_le] at hcoeff
    have hminors :
        (∑ s ∈ (Finset.univ : Finset G.Dart).powersetCard m,
          ((edgeLaplacianMatrix G ℤ).submatrix Subtype.val Subtype.val : Matrix s s ℤ).det) =
        ∑ s ∈ (Finset.univ : Finset G.Dart).powersetCard m,
          ((edgeDegMatrix G ℤ).submatrix Subtype.val Subtype.val : Matrix s s ℤ).det :=
      mul_left_cancel₀ (pow_ne_zero m (by decide : (-1 : ℤ) ≠ 0)) hcoeff
    have hsplit : ∀ s : Finset G.Dart,
        ((edgeLaplacianMatrix G ℤ).submatrix Subtype.val Subtype.val : Matrix s s ℤ).det =
          ((edgeDegMatrix G ℤ).submatrix Subtype.val Subtype.val : Matrix s s ℤ).det +
            ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm s)).erase 1,
              (Equiv.Perm.sign σ : ℤ) * ∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1 := by
      intro s
      have hdiag : ((edgeDegMatrix G ℤ).submatrix Subtype.val Subtype.val : Matrix s s ℤ) =
          Matrix.diagonal (fun x : s ↦ ((G.degree x.1.snd - 1 : ℕ) : ℤ)) := by
        ext x y
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      rw [hdiag, Matrix.det_diagonal,
        ← Matrix.det_transpose ((edgeLaplacianMatrix G ℤ).submatrix Subtype.val Subtype.val),
        Matrix.det_apply', ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm s))]
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Int.cast_id]
      congr 1
      simp only [map_one, Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
      exact Finset.prod_congr rfl fun x _ ↦ by simp [x.1.adj.ne.symm]
    simp_rw [hsplit, Finset.sum_add_distrib] at hminors
    have hsum_zero : (∑ s ∈ (Finset.univ : Finset G.Dart).powersetCard m,
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm s)).erase 1,
          - ((Equiv.Perm.sign σ : ℤ) * ∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1)) = 0 := by
      have h0 : (∑ s ∈ (Finset.univ : Finset G.Dart).powersetCard m,
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm s)).erase 1,
            (Equiv.Perm.sign σ : ℤ) * ∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1) = 0 := by
        linarith
      simp_rw [Finset.sum_neg_distrib]; rw [h0, neg_zero]
    have hnonneg : ∀ s ∈ (Finset.univ : Finset G.Dart).powersetCard m,
        ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm s)).erase 1,
          0 ≤ - ((Equiv.Perm.sign σ : ℤ) * ∏ x : s, edgeLaplacianMatrix G ℤ x.1 (σ x).1) := by
      intro s hs σ hσ_mem
      rcases cycle_reduction_of_smaller_cycles_zero ih (Finset.mem_powersetCard.mp hs).2
          (Finset.mem_erase.mp hσ_mem).1 with ⟨_, hN0⟩ | ⟨hc, hsupp, hmov⟩
      · rw [hN0, mul_zero, neg_zero]
      · rw [full_cycle_term_eq_neg_prod_edgeAdjacency hc hsupp hmov, neg_neg]
        exact Finset.prod_nonneg fun x _ ↦ edgeAdjacencyMatrix_nonneg G ℤ x.1 (σ x).1
    have hall_s := (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦
      Finset.sum_nonneg (hnonneg s hs)).mp hsum_zero
    let s₀ : Finset G.Dart := c₀.support
    have hs₀_mem : s₀ ∈ (Finset.univ : Finset G.Dart).powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hm₀⟩
    let σ₀ : Equiv.Perm s₀ := c₀.subtypePermOfSupport
    have hof_σ₀ : Equiv.Perm.ofSubtype σ₀ = c₀ :=
      Equiv.Perm.ofSubtype_subtypePerm _ fun _ hx ↦ Equiv.Perm.mem_support.mpr hx
    have hσ₀_ne : σ₀ ≠ 1 := fun h1 ↦ hc₀.ne_one (by rw [← hof_σ₀, h1, map_one])
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg (hnonneg s₀ hs₀_mem)).mp
      (hall_s s₀ hs₀_mem) σ₀ (Finset.mem_erase.mpr ⟨hσ₀_ne, Finset.mem_univ _⟩)
    have hmov₀ : ∀ x : s₀, σ₀ x ≠ x := fun x hfix ↦
      Equiv.Perm.mem_support.mp x.2
        (by simpa [σ₀, Equiv.Perm.subtypePermOfSupport] using congrArg Subtype.val hfix)
    rw [full_cycle_term_eq_neg_prod_edgeAdjacency (hof_σ₀ ▸ hc₀) (hof_σ₀ ▸ rfl) hmov₀,
      neg_neg] at hterm_zero
    rw [← Finset.prod_coe_sort s₀ (fun d ↦ edgeAdjacencyMatrix G ℤ d (c₀ d))]
    exact (Finset.prod_congr rfl fun x _ ↦ by
      simp [σ₀, Equiv.Perm.subtypePermOfSupport]).trans hterm_zero

/-- Over `ℤ`, if the edge Laplacian matrix `N` and edge degree matrix `D` have the same
characteristic polynomial, then the characteristic polynomial of the edge adjacency matrix `M` is
`X ^ Fintype.card G.Dart` (every principal minor sum `m_k` for `1 ≤ k` vanishes). -/
theorem charpoly_edgeAdjacencyMatrix_eq_X_pow_of_charpoly_edgeLaplacianMatrix_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchar : (edgeLaplacianMatrix G ℤ).charpoly = (edgeDegMatrix G ℤ).charpoly) :
    (edgeAdjacencyMatrix G ℤ).charpoly = X ^ Fintype.card G.Dart := by
  classical
  have hcyc := prod_edgeAdjacency_cycle_eq_zero_of_charpoly_eq hchar
  let q := Fintype.card G.Dart
  ext k
  by_cases hgt : q < k
  · have hdegM : (edgeAdjacencyMatrix G ℤ).charpoly.natDegree = q :=
      Matrix.charpoly_natDegree_eq_dim _
    have hdegX : (X ^ q : ℤ[X]).natDegree = q := Polynomial.natDegree_X_pow q
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegM ▸ hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdegX ▸ hgt)]
  · push Not at hgt
    by_cases heq : k = q
    · subst heq
      have hmon : (edgeAdjacencyMatrix G ℤ).charpoly.Monic := Matrix.charpoly_monic _
      have hdegM : (edgeAdjacencyMatrix G ℤ).charpoly.natDegree = q :=
        Matrix.charpoly_natDegree_eq_dim _
      rw [← hdegM, ← Polynomial.leadingCoeff, hmon.leadingCoeff, hdegM,
        Polynomial.coeff_X_pow_self]
    · have hlt : k < q := lt_of_le_of_ne hgt heq
      let m := q - k
      have hm1 : 1 ≤ m := by omega
      have hm_le : m ≤ q := Nat.sub_le q k
      have hk_eq : q - m = k := Nat.sub_sub_self hgt
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h heq), ← hk_eq,
        Matrix.charpoly_coeff_eq_sum_minors _ m hm_le]
      suffices hsum0 :
          (∑ s ∈ (Finset.univ : Finset G.Dart).powersetCard m,
            ((edgeAdjacencyMatrix G ℤ).submatrix Subtype.val Subtype.val : Matrix s s ℤ).det) =
          0 by
        rw [hsum0, mul_zero]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_card : s.card = m := (Finset.mem_powersetCard.mp hs).2
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
      by_cases hσ : σ = 1
      · subst hσ
        obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        have h0 : edgeAdjacencyMatrix G ℤ d₀ d₀ = 0 := edgeAdjacencyMatrix_diag_eq_zero G ℤ d₀
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨d₀, hd₀⟩ : s)) h0, mul_zero]
      · rcases cycle_reduction_of_smaller_cycles_zero
            (fun r _ c hc hr ↦ hcyc r c hc hr) hs_card hσ with ⟨hM0, _⟩ | ⟨hc, hsupp, _⟩
        · rw [hM0, mul_zero]
        · have h0 := hcyc m (Equiv.Perm.ofSubtype σ) hc (hsupp.symm ▸ hs_card)
          rw [hsupp, ← Finset.prod_coe_sort s] at h0
          have h0' : (∏ x : s, edgeAdjacencyMatrix G ℤ x.1 (σ x).1) = 0 := by
            refine Eq.trans ?_ h0
            refine Finset.prod_congr rfl fun x _ ↦ ?_
            exact congrArg (edgeAdjacencyMatrix G ℤ x.1) (Equiv.Perm.ofSubtype_apply_coe σ x).symm
          rw [h0', mul_zero]

/-- Over any characteristic-zero commutative ring `R`, if `edgeLaplacianMatrix G R` and
`edgeDegMatrix G R` have the same characteristic polynomial, then `G` is a forest (`G.IsAcyclic`).
-/
theorem isAcyclic_of_charpoly_edgeLaplacianMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*} [CommRing R] [CharZero R]
    (hchar : (edgeLaplacianMatrix G R).charpoly = (edgeDegMatrix G R).charpoly) :
    G.IsAcyclic := by
  have hN_map : edgeLaplacianMatrix G R = (edgeLaplacianMatrix G ℤ).map (Int.castRingHom R) :=
    (edgeLaplacianMatrix_map G ℤ (Int.castRingHom R)).symm
  have hD_map : edgeDegMatrix G R = (edgeDegMatrix G ℤ).map (Int.castRingHom R) :=
    (edgeDegMatrix_map G ℤ (Int.castRingHom R)).symm
  rw [hN_map, hD_map, Matrix.charpoly_map, Matrix.charpoly_map] at hchar
  have hcharZ : (edgeLaplacianMatrix G ℤ).charpoly = (edgeDegMatrix G ℤ).charpoly :=
    Polynomial.map_injective (Int.castRingHom R) Int.cast_injective hchar
  have hMchar := charpoly_edgeAdjacencyMatrix_eq_X_pow_of_charpoly_edgeLaplacianMatrix_eq hcharZ
  have hCH := Matrix.aeval_self_charpoly (edgeAdjacencyMatrix G ℤ)
  rw [hMchar, map_pow, aeval_X] at hCH
  exact (isNilpotent_edgeAdjacencyMatrix_iff_isAcyclic G ℤ).mp ⟨Fintype.card G.Dart, hCH⟩

/-- Over any characteristic-zero commutative ring `R`, the edge Laplacian matrix `N` and edge
degree matrix `D` of a finite simple graph `G` have the same characteristic polynomial if and only
if `G` is a forest (`G.IsAcyclic`). -/
theorem charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_iff_isAcyclic {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [CommRing R] [CharZero R] :
    (edgeLaplacianMatrix G R).charpoly = (edgeDegMatrix G R).charpoly ↔ G.IsAcyclic :=
  ⟨isAcyclic_of_charpoly_edgeLaplacianMatrix_eq,
   charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_of_isAcyclic R⟩

/-- For a connected finite graph `G` and characteristic-zero commutative ring `R`, the edge
Laplacian matrix `N` and edge degree matrix `D` have the same characteristic polynomial if and
only if `G` is a tree (`G.IsTree`). -/
theorem charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_iff_isTree {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*)
    [CommRing R] [CharZero R] (hconn : G.Connected) :
    (edgeLaplacianMatrix G R).charpoly = (edgeDegMatrix G R).charpoly ↔ G.IsTree := by
  rw [charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_iff_isAcyclic, isTree_iff]
  exact ⟨fun h ↦ ⟨hconn, h⟩, fun h ↦ h.2⟩

private lemma monic_eq_iff_forall_rootMultiplicity_eq {K : Type*} [Field K] [IsAlgClosed K]
    {p q : K[X]} (hp : p.Monic) (hq : q.Monic) :
    (∀ μ : K, p.rootMultiplicity μ = q.rootMultiplicity μ) ↔ p = q := by
  classical
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  have hroots : p.roots = q.roots := by
    ext μ
    rw [Polynomial.count_roots, Polynomial.count_roots, h μ]
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp,
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hq, hroots]

/-- For a connected finite graph `G`, the complex eigenvalues of `edgeLaplacianMatrix G ℂ` and
`edgeDegMatrix G ℂ` coincide (with algebraic multiplicities) if and only if `G` is a tree. -/
theorem rootMultiplicity_edgeLaplacianMatrix_eq_edgeDegMatrix_iff_isTree {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ μ : ℂ, (edgeLaplacianMatrix G ℂ).charpoly.rootMultiplicity μ =
        (edgeDegMatrix G ℂ).charpoly.rootMultiplicity μ) ↔
      G.IsTree := by
  rw [monic_eq_iff_forall_rootMultiplicity_eq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _),
    charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_iff_isTree ℂ hconn]

end TreeCharacterization

/-! ### 3. Repaired Tree Eigenvalue Multiplicity Formula and Counterexamples -/

section TreeSpectrumAndCounterexamples

private lemma card_darts_snd_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((Finset.univ : Finset G.Dart).filter (fun d : G.Dart ↦ d.snd = v)).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun d _ ↦ d.fst)
    (fun d hd ↦ ?_)
    (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    (fun u hu ↦ ?_)
  · have hv : d.snd = v := (Finset.mem_filter.mp hd).2
    exact (G.mem_neighborFinset v d.fst).mpr (hv ▸ d.adj.symm)
  · have h1 : d₁.snd = v := (Finset.mem_filter.mp hd₁).2
    have h2 : d₂.snd = v := (Finset.mem_filter.mp hd₂).2
    exact Dart.ext _ _ (Prod.ext h (h1.trans h2.symm))
  · have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
    exact ⟨⟨(u, v), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- For any finite simple graph `G` and commutative ring `R`, the characteristic polynomial of the
edge degree matrix `D` factors over vertices as
`∏ v : V, (X - C ((G.degree v - 1 : ℕ) : R)) ^ G.degree v`. -/
theorem charpoly_edgeDegMatrix_eq_prod_vertices_natSub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (edgeDegMatrix G R).charpoly =
      ∏ v : V, (X - C ((G.degree v - 1 : ℕ) : R)) ^ G.degree v := by
  rw [edgeDegMatrix_def, Matrix.charpoly_diagonal, ← Finset.prod_fiberwise_of_maps_to
    (g := fun d : G.Dart ↦ d.snd) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hcongr :
      (∏ d ∈ (Finset.univ : Finset G.Dart).filter (fun d ↦ d.snd = v),
          (X - C ((G.degree d.snd - 1 : ℕ) : R))) =
        ∏ _d ∈ (Finset.univ : Finset G.Dart).filter (fun d ↦ d.snd = v),
          (X - C ((G.degree v - 1 : ℕ) : R)) :=
    Finset.prod_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hcongr, Finset.prod_const, card_darts_snd_eq_degree]

/-- For any finite simple graph `G` and commutative ring `R`, the characteristic polynomial of the
edge degree matrix `D` factors over vertices as
`∏ v : V, (X - C ((G.degree v : R) - 1)) ^ G.degree v`. -/
theorem charpoly_edgeDegMatrix_eq_prod_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (edgeDegMatrix G R).charpoly =
      ∏ v : V, (X - C ((G.degree v : R) - 1)) ^ G.degree v := by
  rw [charpoly_edgeDegMatrix_eq_prod_vertices_natSub]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
  · simp [h0]
  · rw [Nat.cast_sub hpos, Nat.cast_one]

/-- For any finite tree `G` (`G.IsTree`) and commutative ring `R`, the characteristic polynomial
of the edge Laplacian matrix `N` equals `∏ v : V, (X - C ((G.degree v : R) - 1)) ^ G.degree v`. -/
theorem charpoly_edgeLaplacianMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [CommRing R] (hT : G.IsTree) :
    (edgeLaplacianMatrix G R).charpoly =
      ∏ v : V, (X - C ((G.degree v : R) - 1)) ^ G.degree v := by
  rw [charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_of_isAcyclic R hT.isAcyclic,
    charpoly_edgeDegMatrix_eq_prod_vertices]

/-- Sharp repaired version of the paper's tree eigenvalue multiplicity corollary: for any finite
tree `G`, field `K`, and scalar `μ : K`, the algebraic multiplicity of `μ` as an eigenvalue of
`edgeLaplacianMatrix G K` equals the sum of degrees `G.degree v` over all vertices `v` satisfying
`(G.degree v : K) - 1 = μ`. -/
theorem rootMultiplicity_edgeLaplacianMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Type*} [Field K] [DecidableEq K]
    (hT : G.IsTree) (μ : K) :
    (edgeLaplacianMatrix G K).charpoly.rootMultiplicity μ =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ ((G.degree v : K) - 1) = μ), G.degree v := by
  rw [charpoly_edgeLaplacianMatrix_of_isTree K hT, ← Polynomial.count_roots]
  have hmon : (∏ v : V, (X - C ((G.degree v : K) - 1)) ^ G.degree v).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun v _ ↦ (Polynomial.monic_X_sub_C _).pow _
  rw [Polynomial.roots_prod _ _ hmon.ne_zero, Multiset.count_bind]
  have hmap :
      ((Finset.univ : Finset V).val.map fun v ↦
          Multiset.count μ (((X - C ((G.degree v : K) - 1)) ^ G.degree v).roots)).sum =
        ∑ v : V, if ((G.degree v : K) - 1) = μ then G.degree v else 0 := by
    change (∑ v : V, Multiset.count μ (((X - C ((G.degree v : K) - 1)) ^ G.degree v).roots)) = _
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.count_replicate]
  rw [hmap, Finset.sum_filter]

/-- Counterexample for all finite trees on at least `2` vertices: every nontrivial finite tree has
at least two leaves of degree `1`, so the eigenvalue `0 = 1 - 1` of `edgeLaplacianMatrix G ℝ` has
algebraic multiplicity at least `2` (never equal to a single leaf's degree `1`). -/
theorem counterexample_tree_leaf_multiplicity_at_least_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u : V, G.degree u = 1 ∧
      2 ≤ (edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity ((G.degree u : ℝ) - 1) ∧
      (edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity ((G.degree u : ℝ) - 1) ≠
        G.degree u := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  have hmult :
      2 ≤ (edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity ((G.degree u : ℝ) - 1) := by
    rw [rootMultiplicity_edgeLaplacianMatrix_of_isTree hT]
    let S := Finset.univ.filter (fun w : V ↦ ((G.degree w : ℝ) - 1) = ((G.degree u : ℝ) - 1))
    have hsub : ({u, v} : Finset V) ⊆ S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hw'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hv, hu]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ G.degree w) hsub
      fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair huv, hu, hv] at hle
    exact hle
  exact ⟨u, hu, hmult, by omega⟩

/-- Concrete counterexample on `pathGraph 6` (the 6-vertex path graph): `pathGraph 6` is a tree
with leaves of degree `1` and internal vertices of degree `2`, and the eigenvalues `0` and `1` of
`edgeLaplacianMatrix (pathGraph 6) ℝ` have multiplicities `2` and `8`, respectively (rather than
`1` and `2`). -/
theorem counterexample_pathGraph_six_corollary :
    (pathGraph 6).IsTree ∧
      (pathGraph 6).degree 0 = 1 ∧
      (pathGraph 6).degree 1 = 2 ∧
      (edgeLaplacianMatrix (pathGraph 6) ℝ).charpoly.rootMultiplicity 0 = 2 ∧
      (edgeLaplacianMatrix (pathGraph 6) ℝ).charpoly.rootMultiplicity 1 = 8 := by
  have hT : (pathGraph 6).IsTree := isTree_pathGraph_add_one 5
  have hd0 : (pathGraph 6).degree 0 = 1 := by decide
  have hd1 : (pathGraph 6).degree 1 = 2 := by decide
  have hd2 : (pathGraph 6).degree 2 = 2 := by decide
  have hd3 : (pathGraph 6).degree 3 = 2 := by decide
  have hd4 : (pathGraph 6).degree 4 = 2 := by decide
  have hd5 : (pathGraph 6).degree 5 = 1 := by decide
  refine ⟨hT, hd0, hd1, ?_, ?_⟩
  · rw [rootMultiplicity_edgeLaplacianMatrix_of_isTree hT 0, Finset.sum_filter, Fin.sum_univ_six]
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    norm_num
  · rw [rootMultiplicity_edgeLaplacianMatrix_of_isTree hT 1, Finset.sum_filter, Fin.sum_univ_six]
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    norm_num

/-- Concrete counterexample on the singleton tree `⊥ : SimpleGraph (Fin 1)`: the unique vertex `0`
has degree `d₁ = 0`, so `d₁ - 1 = -1` has algebraic multiplicity `0` and is not an eigenvalue of
`edgeLaplacianMatrix (⊥ : SimpleGraph (Fin 1)) ℝ`. -/
theorem counterexample_singleton_tree_corollary :
    let G : SimpleGraph (Fin 1) := ⊥
    G.IsTree ∧
      G.degree 0 = 0 ∧
      (edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity ((G.degree 0 : ℝ) - 1) = 0 ∧
      ¬ (edgeLaplacianMatrix G ℝ).charpoly.IsRoot ((G.degree 0 : ℝ) - 1) := by
  dsimp only
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := IsTree.of_subsingleton
  have hd0 : (⊥ : SimpleGraph (Fin 1)).degree 0 = 0 := by simp
  have hchar : (edgeLaplacianMatrix (⊥ : SimpleGraph (Fin 1)) ℝ).charpoly = 1 := by
    rw [charpoly_edgeLaplacianMatrix_of_isTree ℝ hT, Fin.prod_univ_one, hd0, pow_zero]
  refine ⟨hT, hd0, ?_, ?_⟩
  · rw [hchar, ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
  · rw [hchar]
    simp

end TreeSpectrumAndCounterexamples

end Papers.arxiv_2309_15841

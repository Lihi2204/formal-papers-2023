module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SubcubeCount
public import PaperLib.Data.Nat.Popcount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SpecialBijection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypercube Graph Cuts, Isoperimetry, and Sum-of-Squares Bounds

This module formalizes the hypercube edge-isoperimetric inequalities and real sum-of-squares bound
used in the additive-energy analysis over $\mathbb{F}_2^n$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05632.boolEquivZMod2`, `Papers.arxiv_2305_05632.boolVecEquivZMod2`,
  `Papers.arxiv_2305_05632.hypercubeF2`, `Papers.arxiv_2305_05632.hypercubeF2Iso`:
  hypercube graph $Q_n$ on $\mathbb{F}_2^n$ and its graph isomorphism with
  `SimpleGraph.hypercubeGraph n`.
* `Papers.arxiv_2305_05632.graphEdgeCount`, `Papers.arxiv_2305_05632.graphCutEdgeCount`,
  `Papers.arxiv_2305_05632.two_mul_edgeCount_add_cutEdgeCount`,
  `Papers.arxiv_2305_05632.cutEdgeCount_hypercubeF2_eq_sum`:
  spanned edge count $e(A)$, cut edge count $e(A, B)$, degree-sum identity
  $2 e(T) + e(T, \overline{T}) = n |T|$, and coordinate-direction cut decomposition.
* `Papers.arxiv_2305_05632.psi`, `Papers.arxiv_2305_05632.two_mul_psi_le_mul`,
  `Papers.arxiv_2305_05632.psi_add_le`, `Papers.arxiv_2305_05632.sum_psi_le_psi_sum`:
  cumulative binary digit sum $\Psi(t) = \sum_{i = 0}^{t - 1} s_2(i)$ and its dyadic and
  superadditivity properties.
* `Papers.arxiv_2305_05632.hart_edgeCount_le_psi`,
  `Papers.arxiv_2305_05632.hart_edgeCount_initial_eq_psi`,
  `Papers.arxiv_2305_05632.hart_cutEdgeCount_ge`,
  `Papers.arxiv_2305_05632.hart_cutEdgeCount_initial_eq`:
  Hart's edge-isoperimetric upper and cut lower bounds on $Q_n$ together with equality on initial
  binary segments.
* `Papers.arxiv_2305_05632.cutcrossing_edges`, `Papers.arxiv_2305_05632.multiHypercubeF2`,
  `Papers.arxiv_2305_05632.cutcrossing_edges_multi_sum`,
  `Papers.arxiv_2305_05632.cutcrossing_edges_2`:
  crossing-edge lower bounds $2^d (n - d)$ for cuts in $Q_n$ and in disjoint unions $k Q_n$.
* `Papers.arxiv_2305_05632.sum_sq_le_of_bounded_and_large_count`:
  upper bound on $\sum_i h_i^2$ under global and tail-count bounds.

## Source correspondence

* `arXiv:2305.05632v3` (`main.tex`):
  * Graph edge and cut counts (`main.tex`, lines 281, 724–726, 737) and hypercube graph $Q_n$:
    `graphEdgeCount`, `graphCutEdgeCount`, `hypercubeF2`,
    `hypercubeF2Iso`, `two_mul_edgeCount_add_cutEdgeCount`, `cutEdgeCount_hypercubeF2_eq_sum`.
  * Cumulative binary digit sum $\Psi$ (Definition 5.6, `main.tex`, lines 728–730): `psi`,
    `psi_two_pow`, `psi_two_pow_add`, `two_mul_psi_le_mul`, `psi_add_le`, `sum_psi_le_psi_sum`.
  * Lemma 5.7 (`Hart1`, `main.tex`, lines 734–736):
    `hart_edgeCount_le_psi`, `hart_edgeCount_initial_eq_psi`.
  * Corollary 5.8 (`Hart2`, `main.tex`, lines 739–741): `hart_cutEdgeCount_ge`,
    `hart_cutEdgeCount_add_two_mul_psi_ge`, `hart_cutEdgeCount_initial_eq`.
  * Proposition 5.9 (`cutcrossing_edges`, `main.tex`, lines 745–760):
    `two_pow_mul_sub_le_sub_two_mul_psi`, `cutcrossing_edges`.
  * Proposition 5.10 (`cutcrossing_edges_2`, `main.tex`, lines 764–789): `multiHypercubeF2`,
    `cutcrossing_edges_multi_sum`, `cutcrossing_edges_2`.
  * Lemma 5.12 (`sumofsquaresbound`, `main.tex`, lines 813–822):
    `sum_sq_le_of_bounded_and_large_count`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

open PaperLib

/-! ### 1. Hypercube Graph $Q_n$ on $\mathbb{F}_2^n$ and Edge/Cut Counts -/

/-- Equivalence between `Bool` and `ZMod 2` sending `false` to `0` and `true` to `1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

theorem boolEquivZMod2_def :
    (boolEquivZMod2 : Bool → ZMod 2) = fun b ↦ if b then 1 else 0 := by rfl

theorem boolEquivZMod2_apply (b : Bool) : boolEquivZMod2 b = if b then 1 else 0 := by rfl

@[simp]
theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

@[simp]
theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

@[simp]
theorem boolEquivZMod2_symm_apply (x : ZMod 2) : boolEquivZMod2.symm x = decide (x = 1) := by rfl

/-- Coordinatewise equivalence between Boolean words `Fin n → Bool` and vectors in
$\mathbb{F}_2^n$. -/
def boolVecEquivZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZMod2

theorem boolVecEquivZMod2_def (n : ℕ) :
    boolVecEquivZMod2 n = Equiv.piCongrRight fun _ ↦ boolEquivZMod2 := by rfl

@[simp]
theorem boolVecEquivZMod2_apply (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    boolVecEquivZMod2 n x i = boolEquivZMod2 (x i) := by rfl

@[simp]
theorem boolVecEquivZMod2_symm_apply (n : ℕ) (y : Fin n → ZMod 2) (i : Fin n) :
    (boolVecEquivZMod2 n).symm y i = boolEquivZMod2.symm (y i) := by rfl

/-- The $n$-dimensional hypercube graph $Q_n$ on vertex set $\mathbb{F}_2^n$, where two vertices
are adjacent if and only if their Hamming distance is $1$. -/
def hypercubeF2 (n : ℕ) : SimpleGraph (Fin n → ZMod 2) :=
  SimpleGraph.hammingGraph (Fin n) (ZMod 2)

theorem hypercubeF2_def (n : ℕ) :
    hypercubeF2 n = SimpleGraph.hammingGraph (Fin n) (ZMod 2) := by rfl

@[simp]
theorem hypercubeF2_adj {n : ℕ} {x y : Fin n → ZMod 2} :
    (hypercubeF2 n).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by rfl

/-- Decidability of adjacency in `hypercubeF2 n`. -/
instance instDecidableRelHypercubeF2Adj (n : ℕ) : DecidableRel (hypercubeF2 n).Adj :=
  fun x y ↦ decidable_of_iff (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) hypercubeF2_adj.symm

/-- Two vertices in `hypercubeF2 n` are adjacent if and only if their Hamming distance is $1$. -/
theorem hypercubeF2_adj_iff_hammingDist {n : ℕ} {x y : Fin n → ZMod 2} :
    (hypercubeF2 n).Adj x y ↔ hammingDist x y = 1 := by
  rw [hypercubeF2_def]
  exact SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one

private lemma zmod2_ne_iff_eq_add_one : ∀ a b : ZMod 2, a ≠ b ↔ b = a + 1 := by decide

/-- Adjacency in `hypercubeF2 n` is equivalent to differing by a standard basis vector
`Pi.single i 1`. -/
theorem hypercubeF2_adj_iff_exists_add_single {n : ℕ} {x y : Fin n → ZMod 2} :
    (hypercubeF2 n).Adj x y ↔ ∃ i : Fin n, y = x + Pi.single i 1 := by
  rw [hypercubeF2_adj]
  refine ⟨fun ⟨i, hne, hall⟩ ↦ ⟨i, funext fun j ↦ ?_⟩, fun ⟨i, hy⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
  · by_cases hj : j = i
    · subst hj
      simp [(zmod2_ne_iff_eq_add_one (x j) (y j)).mp hne]
    · simp [Pi.single_eq_of_ne hj, (hall j hj).symm]
  · rw [hy, zmod2_ne_iff_eq_add_one]
    simp
  · rw [hy]
    simp [Pi.single_eq_of_ne hj]

/-- Graph isomorphism between `SimpleGraph.hypercubeGraph n` on `Fin n → Bool` and `hypercubeF2 n`
on `Fin n → ZMod 2`. -/
def hypercubeF2Iso (n : ℕ) : SimpleGraph.hypercubeGraph n ≃g hypercubeF2 n where
  toEquiv := boolVecEquivZMod2 n
  map_rel_iff' {x y} := by
    simp only [hypercubeF2_adj, SimpleGraph.hypercubeGraph_adj, boolVecEquivZMod2_apply,
      boolEquivZMod2.injective.ne_iff, boolEquivZMod2.injective.eq_iff]

theorem hypercubeF2Iso_def (n : ℕ) : (hypercubeF2Iso n).toEquiv = boolVecEquivZMod2 n := by rfl

@[simp]
theorem hypercubeF2Iso_toEquiv (n : ℕ) : (hypercubeF2Iso n).toEquiv = boolVecEquivZMod2 n := by rfl

@[simp]
theorem hypercubeF2Iso_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeF2Iso n x = boolVecEquivZMod2 n x := by rfl

@[simp]
theorem hypercubeF2Iso_symm_apply (n : ℕ) (y : Fin n → ZMod 2) :
    (hypercubeF2Iso n).symm y = (boolVecEquivZMod2 n).symm y := by rfl

/-- Number of edges $e(A)$ of a finite simple graph $G$ spanned by a vertex subset $A$. -/
noncomputable def graphEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) : ℕ :=
  by classical exact (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)).card

theorem graphEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    graphEdgeCount G A =
      (by classical exact (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)).card) := by rfl

/-- Explicit filter-cardinality formula for `graphEdgeCount` under given decidability instances. -/
theorem graphEdgeCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    graphEdgeCount G A = (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)).card := by
  rw [graphEdgeCount_def]
  congr 1
  ext e
  simp

@[simp]
theorem graphEdgeCount_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeCount G ∅ = 0 := by
  classical
  rw [graphEdgeCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
    intro hall
    exact Finset.notMem_empty u (hall u (Sym2.mem_mk_left u v))

/-- Number of edges $e(A, B)$ of a finite simple graph $G$ having an endpoint in $A$ and an
endpoint in $B$. -/
noncomputable def graphCutEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) : ℕ :=
  by classical exact (G.edgeFinset.filter (fun e ↦ (∃ x ∈ e, x ∈ A) ∧ (∃ y ∈ e, y ∈ B))).card

theorem graphCutEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    graphCutEdgeCount G A B =
      (by classical exact
        (G.edgeFinset.filter (fun e ↦ (∃ x ∈ e, x ∈ A) ∧ (∃ y ∈ e, y ∈ B))).card) := by rfl

/-- Explicit filter-cardinality formula for `graphCutEdgeCount` under given decidability
instances. -/
theorem graphCutEdgeCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    graphCutEdgeCount G A B =
      (G.edgeFinset.filter (fun e ↦ (∃ x ∈ e, x ∈ A) ∧ (∃ y ∈ e, y ∈ B))).card := by
  rw [graphCutEdgeCount_def]
  congr 1
  ext e
  simp

@[simp]
theorem graphCutEdgeCount_empty_left {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset V) :
    graphCutEdgeCount G ∅ B = 0 := by
  classical
  rw [graphCutEdgeCount_eq_card_filter]
  simp

@[simp]
theorem graphCutEdgeCount_empty_right {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    graphCutEdgeCount G A ∅ = 0 := by
  classical
  rw [graphCutEdgeCount_eq_card_filter]
  simp

/-- Symmetry of `graphCutEdgeCount` in the two vertex subsets. -/
theorem graphCutEdgeCount_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    graphCutEdgeCount G A B = graphCutEdgeCount G B A := by
  classical
  rw [graphCutEdgeCount_eq_card_filter, graphCutEdgeCount_eq_card_filter]
  congr 1
  ext e
  simp [and_comm]

/-- Graph isomorphisms preserve spanned edge counts `graphEdgeCount`. -/
theorem graphEdgeCount_map_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (A : Finset V) :
    graphEdgeCount H (A.map φ.toEquiv.toEmbedding) = graphEdgeCount G A := by
  classical
  rw [graphEdgeCount_eq_card_filter, graphEdgeCount_eq_card_filter]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map φ) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      refine ⟨φ.map_rel_iff.mpr he.1, ?_⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact Finset.mem_map.mpr ⟨u, he.2 u (Sym2.mem_mk_left u v), rfl⟩
      · exact Finset.mem_map.mpr ⟨v, he.2 v (Sym2.mem_mk_right u v), rfl⟩
  · intro e₁ _ e₂ _ hmap
    exact Sym2.map.injective φ.injective hmap
  · intro e' he'
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ u' v' =>
      rw [SimpleGraph.mem_edgeSet] at he'
      refine ⟨s(φ.symm u', φ.symm v'), ?_, by simp [Sym2.map_mk]⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine ⟨φ.symm.map_rel_iff.mpr he'.1, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · rcases Finset.mem_map.mp (he'.2 u' (Sym2.mem_mk_left u' v')) with ⟨a, ha, rfl⟩
        simpa using ha
      · rcases Finset.mem_map.mp (he'.2 v' (Sym2.mem_mk_right u' v')) with ⟨a, ha, rfl⟩
        simpa using ha

/-- Graph isomorphisms preserve cut edge counts `graphCutEdgeCount`. -/
theorem graphCutEdgeCount_map_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (A B : Finset V) :
    graphCutEdgeCount H (A.map φ.toEquiv.toEmbedding) (B.map φ.toEquiv.toEmbedding) =
      graphCutEdgeCount G A B := by
  classical
  rw [graphCutEdgeCount_eq_card_filter, graphCutEdgeCount_eq_card_filter]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map φ) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hadj, ⟨x, hx_e, hxA⟩, ⟨y, hy_e, hyB⟩⟩
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      refine ⟨φ.map_rel_iff.mpr hadj,
        ⟨φ x, ?_, Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩,
        ⟨φ y, ?_, Finset.mem_map.mpr ⟨y, hyB, rfl⟩⟩⟩
      · rw [← Sym2.map_mk]
        exact Sym2.mem_map.mpr ⟨x, hx_e, rfl⟩
      · rw [← Sym2.map_mk]
        exact Sym2.mem_map.mpr ⟨y, hy_e, rfl⟩
  · intro e₁ _ e₂ _ hmap
    exact Sym2.map.injective φ.injective hmap
  · intro e' he'
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ u' v' =>
      rw [SimpleGraph.mem_edgeSet] at he'
      rcases he' with ⟨hadj, ⟨x', hx'_e, hx'A⟩, ⟨y', hy'_e, hy'B⟩⟩
      rcases Finset.mem_map.mp hx'A with ⟨x, hxA, rfl⟩
      rcases Finset.mem_map.mp hy'B with ⟨y, hyB, rfl⟩
      refine ⟨s(φ.symm u', φ.symm v'), ?_, by simp [Sym2.map_mk]⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine ⟨φ.symm.map_rel_iff.mpr hadj, ⟨x, ?_, hxA⟩, ⟨y, ?_, hyB⟩⟩
      · simp only [Sym2.mem_iff] at hx'_e ⊢
        rcases hx'_e with h | h <;> [left; right] <;> simp [← h]
      · simp only [Sym2.mem_iff] at hy'_e ⊢
        rcases hy'_e with h | h <;> [left; right] <;> simp [← h]

private lemma two_mul_graphEdgeCount_eq_card_darts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :
    2 * graphEdgeCount G T = ((T ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  classical
  rw [graphEdgeCount_eq_card_filter]
  let D := (T ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)
  let E := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ T)
  have hmaps : ∀ p ∈ D, s(p.1, p.2) ∈ E := by
    intro p hp
    simp only [D, E, Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at hp ⊢
    refine ⟨hp.2, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hp.1.1
    · exact hp.1.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ E, (D.filter (fun p ↦ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    simp only [E, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hadj : G.Adj u v := he.1
      have hne : u ≠ v := G.ne_of_adj hadj
      have hu : u ∈ T := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ T := he.2 v (Sym2.mem_mk_right u v)
      have hset : D.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [D, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hv⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hv, hu⟩, G.adj_symm hadj⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact hne (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma graphCutEdgeCount_compl_eq_card_darts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    graphCutEdgeCount G T Tᶜ = ((T ×ˢ Tᶜ).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  rw [graphCutEdgeCount_eq_card_filter]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at hp ⊢
    exact ⟨hp.2, ⟨p.1, Sym2.mem_mk_left p.1 p.2, hp.1.1⟩,
      ⟨p.2, Sym2.mem_mk_right p.1 p.2, hp.1.2⟩⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1.1 h₂.1.2
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hadj, ⟨x, hxe, hxT⟩, ⟨y, hye, hyTc⟩⟩
      by_cases hu : u ∈ T
      · have hv : v ∈ Tᶜ := by
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact absurd hu (Finset.mem_compl.mp hyTc)
          · exact hyTc
        refine ⟨(u, v), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩
      · have hv : v ∈ T := by
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact absurd hxT hu
          · exact hxT
        refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_compl.mpr hu⟩, G.adj_symm hadj⟩

private lemma pi_single_one_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ (Pi.single i 1 : Fin n → ZMod 2)) := by
  intro i j (hij : Pi.single i 1 = Pi.single j 1)
  by_contra hne
  have hval := congr_fun hij i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  exact one_ne_zero hval

/-- Coordinate-direction decomposition of the crossing edge count $e(T, \overline{T})$ in
`hypercubeF2 n`. -/
theorem cutEdgeCount_hypercubeF2_eq_sum (n : ℕ) (T : Finset (Fin n → ZMod 2)) :
    graphCutEdgeCount (hypercubeF2 n) T Tᶜ =
      ∑ i : Fin n, (T.filter (fun x ↦ x + Pi.single i 1 ∉ T)).card := by
  rw [graphCutEdgeCount_compl_eq_card_darts]
  have hbij : ((T ×ˢ Tᶜ).filter (fun p ↦ (hypercubeF2 n).Adj p.1 p.2)).card =
      ((T ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun q ↦ q.1 + Pi.single q.2 1 ∉ T)).card := by
    symm
    refine Finset.card_bij (fun q _ ↦ (q.1, q.1 + Pi.single q.2 1)) ?_ ?_ ?_
    · intro ⟨x, i⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_compl, hypercubeF2_adj_iff_exists_add_single] at hq ⊢
      exact ⟨⟨hq.1, hq.2⟩, ⟨i, rfl⟩⟩
    · intro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, hsum⟩
      have hsingle : (Pi.single i₁ 1 : Fin n → ZMod 2) = Pi.single i₂ 1 :=
        add_left_cancel hsum
      exact Prod.ext rfl (pi_single_one_injective n hsingle)
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        hypercubeF2_adj_iff_exists_add_single] at hp
      rcases hp with ⟨⟨hxT, hyTc⟩, ⟨i, rfl⟩⟩
      exact ⟨(x, i), by simp [hxT, hyTc], rfl⟩
  rw [hbij]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

/-- Double-counting relation $2 e(T) + e(T, \overline{T}) = n |T|$ for any vertex subset $T$ of the
hypercube graph $Q_n$ over $\mathbb{F}_2^n$. -/
theorem two_mul_edgeCount_add_cutEdgeCount (n : ℕ) (T : Finset (Fin n → ZMod 2)) :
    2 * graphEdgeCount (hypercubeF2 n) T + graphCutEdgeCount (hypercubeF2 n) T Tᶜ = n * T.card := by
  rw [two_mul_graphEdgeCount_eq_card_darts, graphCutEdgeCount_compl_eq_card_darts]
  let D_in := (T ×ˢ T).filter (fun p ↦ (hypercubeF2 n).Adj p.1 p.2)
  let D_out := (T ×ˢ Tᶜ).filter (fun p ↦ (hypercubeF2 n).Adj p.1 p.2)
  let D_all := (T ×ˢ (Finset.univ : Finset (Fin n → ZMod 2))).filter
    (fun p ↦ (hypercubeF2 n).Adj p.1 p.2)
  have hdisj : Disjoint D_in D_out := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [D_in, D_out, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    exact hp₂.1.2 hp₁.1.2
  have hunion : D_in ∪ D_out = D_all := by
    ext ⟨x, y⟩
    simp only [D_in, D_out, D_all, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl, Finset.mem_univ, and_true]
    by_cases hy : y ∈ T <;> simp [hy]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hall : D_all.card = (T ×ˢ (Finset.univ : Finset (Fin n))).card := by
    symm
    refine Finset.card_bij (fun q _ ↦ (q.1, q.1 + Pi.single q.2 1)) ?_ ?_ ?_
    · intro ⟨x, i⟩ hq
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hq
      simp only [D_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        hypercubeF2_adj_iff_exists_add_single]
      exact ⟨hq, ⟨i, rfl⟩⟩
    · intro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, hsum⟩
      exact Prod.ext rfl (pi_single_one_injective n (add_left_cancel hsum))
    · intro ⟨x, y⟩ hp
      simp only [D_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        hypercubeF2_adj_iff_exists_add_single] at hp
      rcases hp with ⟨hxT, ⟨i, rfl⟩⟩
      exact ⟨(x, i), by simp [hxT], rfl⟩
  rw [hall, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-! ### 2. The Cumulative Binary Digit Sum Function $\Psi$ -/

/-- The cumulative binary digit sum $\Psi(t) = \sum_{i = 0}^{t - 1} s_2(i)$. -/
def psi (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, i.popcount

theorem psi_def (t : ℕ) : psi t = ∑ i ∈ Finset.range t, i.popcount := by rfl

@[simp]
theorem psi_zero : psi 0 = 0 := by
  simp [psi_def]

@[simp]
theorem psi_one : psi 1 = 0 := by
  simp [psi_def]

/-- Step recurrence $\Psi(t + 1) = \Psi(t) + s_2(t)$. -/
theorem psi_succ (t : ℕ) : psi (t + 1) = psi t + t.popcount := by
  rw [psi_def, psi_def, Finset.sum_range_succ]

/-- Monotonicity of $\Psi$. -/
theorem psi_mono : Monotone psi := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Dyadic recurrence $\Psi(2^d + r) = \Psi(2^d) + r + \Psi(r)$ for $r \le 2^d$. -/
theorem psi_two_pow_add {d r : ℕ} (hr : r ≤ 2 ^ d) :
    psi (2 ^ d + r) = psi (2 ^ d) + r + psi r := by
  rw [psi_def, Finset.sum_range_add, ← psi_def]
  have htail : ∑ i ∈ Finset.range r, (2 ^ d + i).popcount = r + psi r := by
    have hcongr : ∑ i ∈ Finset.range r, (2 ^ d + i).popcount =
        ∑ i ∈ Finset.range r, (1 + i.popcount) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Nat.popcount_two_pow_add (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      psi_def]
  omega

private lemma two_mul_psi_two_pow (d : ℕ) : 2 * psi (2 ^ d) = d * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow, psi_two_pow_add (le_refl _)]
    linarith

/-- Closed form $\Psi(2^k) = k \cdot 2^{k - 1}$ for $k \ge 1$. -/
theorem psi_two_pow {k : ℕ} (hk : 1 ≤ k) : psi (2 ^ k) = k * 2 ^ (k - 1) := by
  have h2 : 2 * psi (2 ^ k) = 2 * (k * 2 ^ (k - 1)) := by
    rw [two_mul_psi_two_pow]
    cases k with
    | zero => omega
    | succ m => simp; ring
  omega

/-- Upper bound $2 \Psi(r) \le d \cdot r$ whenever $r \le 2^d$. -/
theorem two_mul_psi_le_mul {d r : ℕ} (hr : r ≤ 2 ^ d) : 2 * psi r ≤ d * r := by
  induction d generalizing r with
  | zero =>
    interval_cases r <;> simp
  | succ d ih =>
    by_cases hle : r ≤ 2 ^ d
    · exact le_trans (ih hle) (Nat.mul_le_mul_right r (Nat.le_succ d))
    · have hs_le : r - 2 ^ d ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hr_eq : r = 2 ^ d + (r - 2 ^ d) := by omega
      rw [hr_eq, psi_two_pow_add hs_le]
      have h1 := two_mul_psi_two_pow d
      have h2 := ih hs_le
      nlinarith

/-- Strengthened superadditivity $\Psi(t_1) + \Psi(t_2) + \min(t_1, t_2) \le \Psi(t_1 + t_2)$. -/
theorem psi_add_min_le (t₁ t₂ : ℕ) : psi t₁ + psi t₂ + min t₁ t₂ ≤ psi (t₁ + t₂) := by
  have haux : ∀ a b : ℕ, a ≤ b → psi b + psi a + a ≤ psi (b + a) := by
    intro a b hab
    rcases eq_zero_or_pos b with rfl | hb
    · have ha : a = 0 := by omega
      subst ha
      simp
    · have hspec := Nat.sum_range_popcountChoose_add_pred_le_sum_Ico hb hab (le_refl 1)
      simp only [Nat.popcountChoose_one_left, Nat.sub_self, Nat.popcountChoose_zero_left] at hspec
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← psi_def] at hspec
      have hsplit := Finset.sum_range_add_sum_Ico Nat.popcount (Nat.le_add_right b a)
      rw [← psi_def, ← psi_def] at hsplit
      omega
  rcases le_total t₁ t₂ with h | h
  · have := haux t₁ t₂ h
    rw [min_eq_left h, add_comm t₁ t₂]
    omega
  · have := haux t₂ t₁ h
    rw [min_eq_right h]
    omega

/-- Superadditivity $\Psi(t_1) + \Psi(t_2) \le \Psi(t_1 + t_2)$ of the cumulative binary digit sum
function. -/
theorem psi_add_le (t₁ t₂ : ℕ) : psi t₁ + psi t₂ ≤ psi (t₁ + t₂) := by
  have := psi_add_min_le t₁ t₂
  omega

/-- Finite-sum superadditivity $\sum_{i \in s} \Psi(f(i)) \le \Psi(\sum_{i \in s} f(i))$. -/
theorem sum_psi_le_psi_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, psi (f i) ≤ psi (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih (psi (f a))) (psi_add_le (f a) (∑ i ∈ s, f i))

/-! ### 3. Hart's Hypercube Edge-Isoperimetric Inequality and Cut Bound -/

/-- Hart's hypercube edge-isoperimetric inequality $e(T) \le \Psi(|T|)$ for any vertex subset $T$
of `hypercubeF2 n`. -/
theorem hart_edgeCount_le_psi (n : ℕ) (T : Finset (Fin n → ZMod 2)) :
    graphEdgeCount (hypercubeF2 n) T ≤ psi T.card := by
  let S : Finset (Fin n → Bool) := T.map (boolVecEquivZMod2 n).symm.toEmbedding
  have hT : T = S.map (hypercubeF2Iso n).toEquiv.toEmbedding := by
    rw [hypercubeF2Iso_toEquiv]
    ext x
    simp [S]
  have hcard : S.card = T.card := Finset.card_map _
  rw [hT, graphEdgeCount_map_iso (hypercubeF2Iso n) S, graphEdgeCount_eq_card_filter,
    ← Subcube.containedSubcubeCount_one_eq_card_edgeFinset_filter]
  refine le_trans (Subcube.containedSubcubeCount_le_sum_popcountChoose S) ?_
  simp [hcard, Nat.popcountChoose_one_left, psi_def]

/-- Optimality of the initial binary segment in `hypercubeF2 n`: the image of
`Subcube.initialBinFinset t n` spans exactly $\Psi(t)$ edges whenever $t \le 2^n$. -/
theorem hart_edgeCount_initial_eq_psi {n t : ℕ} (ht : t ≤ 2 ^ n) :
    graphEdgeCount (hypercubeF2 n)
      ((Subcube.initialBinFinset t n).map (boolVecEquivZMod2 n).toEmbedding) = psi t := by
  have hemb : (boolVecEquivZMod2 n).toEmbedding = (hypercubeF2Iso n).toEquiv.toEmbedding := by
    rw [hypercubeF2Iso_toEquiv]
  rw [hemb, graphEdgeCount_map_iso (hypercubeF2Iso n), graphEdgeCount_eq_card_filter,
    ← Subcube.containedSubcubeCount_one_eq_card_edgeFinset_filter,
    Subcube.containedSubcubeCount_initialBinFinset ht]
  simp [Nat.popcountChoose_one_left, psi_def]

/-- Non-truncating form of Hart's cut lower bound:
$n |T| \le e(T, \overline{T}) + 2 \Psi(|T|)$ for every subset $T$ of `hypercubeF2 n`. -/
theorem hart_cutEdgeCount_add_two_mul_psi_ge (n : ℕ) (T : Finset (Fin n → ZMod 2)) :
    n * T.card ≤ graphCutEdgeCount (hypercubeF2 n) T Tᶜ + 2 * psi T.card := by
  have hdeg := two_mul_edgeCount_add_cutEdgeCount n T
  have hhart := hart_edgeCount_le_psi n T
  omega

/-- Hart's hypercube cut lower bound $n |T| - 2 \Psi(|T|) \le e(T, \overline{T})$ for every subset
$T$ of `hypercubeF2 n`. -/
theorem hart_cutEdgeCount_ge (n : ℕ) (T : Finset (Fin n → ZMod 2)) :
    n * T.card - 2 * psi T.card ≤ graphCutEdgeCount (hypercubeF2 n) T Tᶜ := by
  have := hart_cutEdgeCount_add_two_mul_psi_ge n T
  omega

/-- Exactness of Hart's hypercube cut lower bound on the initial binary segment of size
$t \le 2^n$. -/
theorem hart_cutEdgeCount_initial_eq {n t : ℕ} (ht : t ≤ 2 ^ n) :
    graphCutEdgeCount (hypercubeF2 n)
      ((Subcube.initialBinFinset t n).map (boolVecEquivZMod2 n).toEmbedding)
      ((Subcube.initialBinFinset t n).map (boolVecEquivZMod2 n).toEmbedding)ᶜ =
      n * t - 2 * psi t := by
  set T₀ := (Subcube.initialBinFinset t n).map (boolVecEquivZMod2 n).toEmbedding
  have hcard : T₀.card = t := by
    rw [Finset.card_map, Subcube.card_initialBinFinset ht]
  have hdeg := two_mul_edgeCount_add_cutEdgeCount n T₀
  rw [hart_edgeCount_initial_eq_psi ht, hcard] at hdeg
  omega

/-! ### 4. Crossing Edges of Single Hypercube Cuts -/

private lemma two_pow_mul_sub_mono {n d k : ℕ} (hdk : d ≤ k) (hk : k ≤ n - 1) :
    2 ^ d * (n - d) ≤ 2 ^ k * (n - k) := by
  induction k, hdk using Nat.le_induction with
  | base => exact le_refl _
  | succ m hdm ih =>
    have hm1 : m ≤ n - 1 := by omega
    refine le_trans (ih hm1) ?_
    have hpow : 2 ^ (m + 1) * (n - (m + 1)) = 2 ^ m * (2 * (n - (m + 1))) := by ring
    rw [hpow]
    refine Nat.mul_le_mul_left (2 ^ m) ?_
    omega

/-- Numerical lower bound $2^d (n - d) \le n t - 2 \Psi(t)$ for $1 \le n$, $d \le n - 1$, and
$2^d \le t \le 2^{n - 1}$. -/
theorem two_pow_mul_sub_le_sub_two_mul_psi {n d t : ℕ} (hn : 1 ≤ n) (hd : d ≤ n - 1)
    (ht1 : 2 ^ d ≤ t) (ht2 : t ≤ 2 ^ (n - 1)) :
    2 ^ d * (n - d) ≤ n * t - 2 * psi t := by
  rcases eq_or_lt_of_le ht2 with rfl | ht_lt
  · rw [two_mul_psi_two_pow, ← Nat.sub_mul, mul_comm (n - (n - 1))]
    exact two_pow_mul_sub_mono hd (le_refl _)
  · have ht_pos : 0 < t := lt_of_lt_of_le (Nat.two_pow_pos d) ht1
    let k := Nat.log 2 t
    have hk_le_t : 2 ^ k ≤ t := Nat.pow_log_le_self 2 (Nat.ne_of_gt ht_pos)
    have ht_lt_k1 : t < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) t
    have hdk : d ≤ k := by
      have : d < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt ht1 ht_lt_k1)
      omega
    have hk_lt_n1 : k < n - 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hk_le_t ht_lt)
    have hk2 : k + 2 ≤ n := by omega
    let r := t - 2 ^ k
    have ht_eq : t = 2 ^ k + r := by omega
    have hr_le : r ≤ 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have hpsi_t : 2 * psi t ≤ k * 2 ^ k + n * r := by
      rw [ht_eq, psi_two_pow_add hr_le]
      have h1 := two_mul_psi_two_pow k
      have h2 := two_mul_psi_le_mul hr_le
      have h3 : (k + 2) * r ≤ n * r := Nat.mul_le_mul_right r hk2
      linarith
    have hk_bound : 2 ^ k * (n - k) ≤ n * t - 2 * psi t := by
      have hsum : 2 ^ k * (n - k) + (k * 2 ^ k + n * r) = n * t := by
        rw [ht_eq]
        have hkn : n - k + k = n := by omega
        calc
          2 ^ k * (n - k) + (k * 2 ^ k + n * r) = (n - k + k) * 2 ^ k + n * r := by ring
          _ = n * (2 ^ k + r) := by rw [hkn]; ring
      omega
    exact le_trans (two_pow_mul_sub_mono hdk (by omega)) hk_bound

/-- Any cut $(T, \overline{T})$ of `hypercubeF2 n` ($n \ge 1$) with $|T| \ge 2^d$ and
$|\overline{T}| \ge 2^d$ ($d \le n - 1$) crosses at least $2^d (n - d)$ edges. -/
theorem cutcrossing_edges {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n - 1) (T : Finset (Fin n → ZMod 2))
    (hT : 2 ^ d ≤ T.card) (hTc : 2 ^ d ≤ Tᶜ.card) :
    2 ^ d * (n - d) ≤ graphCutEdgeCount (hypercubeF2 n) T Tᶜ := by
  have htot : T.card + Tᶜ.card = 2 * 2 ^ (n - 1) := by
    rw [Finset.card_add_card_compl, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  by_cases hle : T.card ≤ 2 ^ (n - 1)
  · exact le_trans (two_pow_mul_sub_le_sub_two_mul_psi hn hd hT hle) (hart_cutEdgeCount_ge n T)
  · have hle_c : Tᶜ.card ≤ 2 ^ (n - 1) := by omega
    have hbound := le_trans (two_pow_mul_sub_le_sub_two_mul_psi hn hd hTc hle_c)
      (hart_cutEdgeCount_ge n Tᶜ)
    rwa [compl_compl, graphCutEdgeCount_symm] at hbound

/-! ### 5. Crossing Edges in Disjoint Unions $k Q_n$ -/

/-- Disjoint union $k Q_n$ of $k$ copies of the $n$-dimensional hypercube graph on vertex set
`Fin k × (Fin n → ZMod 2)`. -/
def multiHypercubeF2 (k n : ℕ) : SimpleGraph (Fin k × (Fin n → ZMod 2)) where
  Adj p q := p.1 = q.1 ∧ (hypercubeF2 n).Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hypercubeF2 n).adj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ (hypercubeF2 n).loopless.irrefl _ h.2⟩

theorem multiHypercubeF2_def (k n : ℕ) :
    multiHypercubeF2 k n =
      { Adj := fun p q ↦ p.1 = q.1 ∧ (hypercubeF2 n).Adj p.2 q.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hypercubeF2 n).adj_symm h.2⟩⟩
        loopless := ⟨fun _ h ↦ (hypercubeF2 n).loopless.irrefl _ h.2⟩ } := by rfl

@[simp]
theorem multiHypercubeF2_adj {k n : ℕ} {p q : Fin k × (Fin n → ZMod 2)} :
    (multiHypercubeF2 k n).Adj p q ↔ p.1 = q.1 ∧ (hypercubeF2 n).Adj p.2 q.2 := by rfl

/-- Decidability of adjacency in `multiHypercubeF2 k n`. -/
instance instDecidableRelMultiHypercubeF2Adj (k n : ℕ) :
    DecidableRel (multiHypercubeF2 k n).Adj :=
  fun p q ↦ decidable_of_iff (p.1 = q.1 ∧ (hypercubeF2 n).Adj p.2 q.2) multiHypercubeF2_adj.symm

/-- Cut edge count in `multiHypercubeF2 k n` decomposes as the sum of slice cut edge counts across
the $k$ copies of `hypercubeF2 n`. -/
theorem graphCutEdgeCount_multiHypercubeF2_eq_sum (k n : ℕ)
    (A B : Finset (Fin k × (Fin n → ZMod 2))) :
    graphCutEdgeCount (multiHypercubeF2 k n) A B =
      ∑ i : Fin k, graphCutEdgeCount (hypercubeF2 n)
        ((A.filter (fun p ↦ p.1 = i)).image Prod.snd)
        ((B.filter (fun p ↦ p.1 = i)).image Prod.snd) := by
  classical
  simp_rw [graphCutEdgeCount_eq_card_filter]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun se _ ↦ se.2.map (Prod.mk se.1)) ?_ ?_ ?_
  · rintro ⟨i, e⟩ hse
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, Finset.mem_image] at hse
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hse
      rcases hse with ⟨hadj, ⟨x, hxe, ⟨pA, hpA, rfl⟩⟩, ⟨y, hye, ⟨pB, hpB, rfl⟩⟩⟩
      simp only [Finset.mem_filter]
      refine ⟨?_, ⟨(i, pA.2), ?_, ?_⟩, ⟨(i, pB.2), ?_, ?_⟩⟩
      · rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, multiHypercubeF2_adj]
        exact ⟨rfl, hadj⟩
      · exact Sym2.mem_map.mpr ⟨pA.2, hxe, rfl⟩
      · rw [← hpA.2, Prod.mk.eta]
        exact hpA.1
      · exact Sym2.mem_map.mpr ⟨pB.2, hye, rfl⟩
      · rw [← hpB.2, Prod.mk.eta]
        exact hpB.1
  · rintro ⟨i₁, e₁⟩ _ ⟨i₂, e₂⟩ _ heq
    have hi : i₁ = i₂ := by
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Prod.mk.inj h).1
    subst hi
    congr 1
    exact Sym2.map.injective (fun _ _ h ↦ (Prod.mk.inj h).2) heq
  · intro E hE
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hE
    induction E using Sym2.ind with
    | _ p q =>
      rw [SimpleGraph.mem_edgeSet, multiHypercubeF2_adj] at hE
      rcases hE with ⟨⟨hpq1, hadj⟩, ⟨x, hxE, hxA⟩, ⟨y, hyE, hyB⟩⟩
      refine ⟨⟨p.1, s(p.2, q.2)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
        refine ⟨hadj, ⟨x.2, ?_, ⟨x, ⟨hxA, ?_⟩, rfl⟩⟩, ⟨y.2, ?_, ⟨y, ⟨hyB, ?_⟩, rfl⟩⟩⟩
        · rcases Sym2.mem_iff.mp hxE with rfl | rfl <;> simp
        · rcases Sym2.mem_iff.mp hxE with rfl | rfl
          · rfl
          · exact hpq1.symm
        · rcases Sym2.mem_iff.mp hyE with rfl | rfl <;> simp
        · rcases Sym2.mem_iff.mp hyE with rfl | rfl
          · rfl
          · exact hpq1.symm
      · rw [Sym2.map_mk]
        have hp_eq : (p.1, p.2) = p := Prod.mk.eta
        have hq_eq : (p.1, q.2) = q := by rw [hpq1]
        rw [hp_eq, hq_eq]

/-- Indexed-slice crossing-edge bound across $k$ copies of `hypercubeF2 n`: if
$\sum_i |A_i| \ge 2^d$ and $1 \le |A_i| \le 2^{n - 1}$ for each $i$, with $d + 2 \le n$, then the
total number of crossing edges is at least $2^d (n - d)$. -/
theorem cutcrossing_edges_multi_sum {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : d + 2 ≤ n)
    (A : Fin k → Finset (Fin n → ZMod 2)) (hA_card : 2 ^ d ≤ ∑ i, (A i).card)
    (hA_each : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 2 ^ (n - 1)) :
    2 ^ d * (n - d) ≤ ∑ i, graphCutEdgeCount (hypercubeF2 n) (A i) (A i)ᶜ := by
  have hd1 : d ≤ n - 1 := by omega
  by_cases hcase : ∃ i : Fin k, 2 ^ d ≤ (A i).card
  · rcases hcase with ⟨i₀, hi₀⟩
    have hcompl : 2 ^ d ≤ (A i₀)ᶜ.card := by
      have htot : (A i₀).card + (A i₀)ᶜ.card = 2 * 2 ^ (n - 1) := by
        rw [Finset.card_add_card_compl, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ZMod.card]
        cases n with
        | zero => omega
        | succ m => simp [pow_succ']
      have hpow_le : 2 ^ d ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by decide) hd1
      have hAi₀_le := (hA_each i₀).2
      omega
    have hsingle := cutcrossing_edges hn hd1 (A i₀) hi₀ hcompl
    exact le_trans hsingle
      (Finset.single_le_sum (f := fun i ↦ graphCutEdgeCount (hypercubeF2 n) (A i) (A i)ᶜ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  · push Not at hcase
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let S : Finset (Fin k) :=
      Finset.univ.filter (fun j ↦ 2 ^ d ≤ ∑ i ∈ Finset.Iic j, (A i).card)
    have hS_ne : S.Nonempty := by
      refine ⟨lastIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hIic : Finset.Iic lastIdx = Finset.univ := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, lastIdx]
        exact Nat.le_sub_one_of_lt i.2
      rwa [hIic]
    let j₀ := S.min' hS_ne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS_ne
    have hσ_ge : 2 ^ d ≤ ∑ i ∈ Finset.Iic j₀, (A i).card :=
      (Finset.mem_filter.mp hj₀_mem).2
    have hprev_lt : ∑ i ∈ Finset.Iio j₀, (A i).card < 2 ^ d := by
      rcases eq_zero_or_pos j₀.1 with hj0 | hjpos
      · have hIio : Finset.Iio j₀ = ∅ := by
          ext i
          simp [Fin.lt_def, hj0]
        rw [hIio, Finset.sum_empty]
        exact Nat.two_pow_pos d
      · let j_prev : Fin k := ⟨j₀.1 - 1, by omega⟩
        have hj_lt : j_prev < j₀ := by
          rw [Fin.lt_def]
          dsimp [j_prev]
          omega
        have hj_not : j_prev ∉ S := fun hmem ↦ not_le_of_gt hj_lt (Finset.min'_le S j_prev hmem)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
        have hIio_eq : Finset.Iio j₀ = Finset.Iic j_prev := by
          ext i
          simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, j_prev]
          omega
        rwa [hIio_eq]
    have hIic_split : Finset.Iic j₀ = insert j₀ (Finset.Iio j₀) := by
      ext i
      simp [le_iff_eq_or_lt]
    have hσ_le : ∑ i ∈ Finset.Iic j₀, (A i).card ≤ 2 ^ (n - 1) := by
      have hlt : ∑ i ∈ Finset.Iic j₀, (A i).card < 2 ^ d + 2 ^ d := by
        rw [hIic_split, Finset.sum_insert Finset.notMem_Iio_self]
        have hj₀_card := hcase j₀
        omega
      have hpow_le : 2 ^ (d + 1) ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
      omega
    set σ := ∑ i ∈ Finset.Iic j₀, (A i).card
    have hhart_sum : n * σ ≤
        (∑ i ∈ Finset.Iic j₀, graphCutEdgeCount (hypercubeF2 n) (A i) (A i)ᶜ) + 2 * psi σ := by
      have h1 : ∑ i ∈ Finset.Iic j₀, n * (A i).card ≤
          ∑ i ∈ Finset.Iic j₀,
            (graphCutEdgeCount (hypercubeF2 n) (A i) (A i)ᶜ + 2 * psi (A i).card) :=
        Finset.sum_le_sum fun i _ ↦ hart_cutEdgeCount_add_two_mul_psi_ge n (A i)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      change n * σ ≤ _ at h1
      have h2 : ∑ i ∈ Finset.Iic j₀, psi (A i).card ≤ psi σ :=
        sum_psi_le_psi_sum (Finset.Iic j₀) (fun i ↦ (A i).card)
      omega
    have hprefix : n * σ - 2 * psi σ ≤
        ∑ i ∈ Finset.Iic j₀, graphCutEdgeCount (hypercubeF2 n) (A i) (A i)ᶜ := by omega
    have hnum := two_pow_mul_sub_le_sub_two_mul_psi hn hd1 hσ_ge hσ_le
    refine le_trans (le_trans hnum hprefix) ?_
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Any cut $(A, \overline{A})$ of the disjoint union `multiHypercubeF2 k n` ($n \ge 1$, $k \ge 1$,
$d + 2 \le n$) satisfying $|A| \ge 2^d$ and $1 \le |A \cap Q_n^{(i)}| \le 2^{n - 1}$ for every
copy $i$ crosses at least $2^d (n - d)$ edges. -/
theorem cutcrossing_edges_2 {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : d + 2 ≤ n)
    (A : Finset (Fin k × (Fin n → ZMod 2))) (hA : 2 ^ d ≤ A.card)
    (hA_each : ∀ i : Fin k, 1 ≤ (A.filter (fun p ↦ p.1 = i)).card ∧
      (A.filter (fun p ↦ p.1 = i)).card ≤ 2 ^ (n - 1)) :
    2 ^ d * (n - d) ≤ graphCutEdgeCount (multiHypercubeF2 k n) A Aᶜ := by
  let slice (i : Fin k) : Finset (Fin n → ZMod 2) :=
    (A.filter (fun p ↦ p.1 = i)).image Prod.snd
  have hslice_compl : ∀ i : Fin k,
      ((Aᶜ.filter (fun p ↦ p.1 = i)).image Prod.snd) = (slice i)ᶜ := by
    intro i
    ext x
    simp only [slice, Finset.mem_image, Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨⟨j, y⟩, ⟨hjA, rfl⟩, rfl⟩ ⟨⟨j', y'⟩, ⟨hj'A, rfl⟩, rfl⟩
      exact hjA hj'A
    · intro hnot
      refine ⟨(i, x), ⟨fun hmem ↦ hnot ⟨(i, x), ⟨hmem, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hslice_card : ∀ i : Fin k, (slice i).card = (A.filter (fun p ↦ p.1 = i)).card := by
    intro i
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hsnd
    simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.2.trans hp₂.2.symm) hsnd
  have hsum_card : ∑ i : Fin k, (slice i).card = A.card := by
    simp_rw [hslice_card]
    exact (Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1)).symm
  rw [graphCutEdgeCount_multiHypercubeF2_eq_sum]
  have hcongr : ∑ i : Fin k, graphCutEdgeCount (hypercubeF2 n) (slice i)
      ((Aᶜ.filter (fun p ↦ p.1 = i)).image Prod.snd) =
      ∑ i : Fin k, graphCutEdgeCount (hypercubeF2 n) (slice i) (slice i)ᶜ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hslice_compl i]
  rw [hcongr]
  refine cutcrossing_edges_multi_sum hn hk hd slice (hsum_card.symm ▸ hA) fun i ↦ ?_
  rw [hslice_card i]
  exact hA_each i

/-! ### 6. Sum-of-Squares Upper Bound -/

/-- If $(h_i)_{i \in \iota}$ are non-negative reals bounded above by $M$, and at most $\alpha'$
indices exceed $M_1$ (with $0 < M_1 < M$ and $\alpha' \le |\iota|$), then
$\sum_i h_i^2 \le \alpha' M^2 + (\sum_i h_i - \alpha' M) M_1$. -/
theorem sum_sq_le_of_bounded_and_large_count {ι : Type*} [Fintype ι] (h : ι → ℝ) {α' : ℕ}
    {M₁ M : ℝ} [DecidablePred fun i ↦ M₁ < h i] (hM₁ : 0 < M₁) (hM : M₁ < M)
    (h_nonneg : ∀ i, 0 ≤ h i) (h_le : ∀ i, h i ≤ M)
    (h_large : (Finset.univ.filter (fun i ↦ M₁ < h i)).card ≤ α') (hα' : α' ≤ Fintype.card ι) :
    ∑ i, (h i) ^ 2 ≤ (α' : ℝ) * M ^ 2 + ((∑ i, h i) - (α' : ℝ) * M) * M₁ := by
  let L := Finset.univ.filter (fun i ↦ M₁ < h i)
  classical
  obtain ⟨L', hLL', hL'card⟩ := Finset.exists_superset_card_eq h_large hα'
  have hL'univ : L' ⊆ Finset.univ := Finset.subset_univ L'
  let S' := Finset.univ \ L'
  have hdisj : Disjoint L' S' := Finset.disjoint_sdiff
  have hunion : L' ∪ S' = Finset.univ := Finset.union_sdiff_of_subset hL'univ
  have hS'card : (S'.card : ℝ) = (Fintype.card ι : ℝ) - (α' : ℝ) := by
    rw [Finset.card_sdiff_of_subset hL'univ, Finset.card_univ, hL'card, Nat.cast_sub hα']
  have hbound_L' : ∀ i ∈ L', (h i - M₁ / 2) ^ 2 ≤ (M - M₁ / 2) ^ 2 := by
    intro i _
    have hpos : 0 < M - M₁ / 2 := by linarith [hM₁, hM]
    rw [sq_le_sq, abs_of_pos hpos, abs_le]
    exact ⟨by linarith [h_nonneg i, hM], by linarith [h_le i]⟩
  have hbound_S' : ∀ i ∈ S', (h i - M₁ / 2) ^ 2 ≤ (M₁ / 2) ^ 2 := by
    intro i hi
    have hi_notL : i ∉ L := fun hmem ↦ (Finset.mem_sdiff.mp hi).2 (hLL' hmem)
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_notL
    rw [sq_le_sq, abs_of_pos (half_pos hM₁), abs_le]
    exact ⟨by linarith [h_nonneg i], by linarith [hi_notL]⟩
  have hsum_shifted : ∑ i : ι, (h i - M₁ / 2) ^ 2 ≤
      (α' : ℝ) * (M - M₁ / 2) ^ 2 + ((Fintype.card ι : ℝ) - (α' : ℝ)) * (M₁ / 2) ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ L', (h i - M₁ / 2) ^ 2 ≤ (α' : ℝ) * (M - M₁ / 2) ^ 2 := by
      refine le_trans (Finset.sum_le_sum hbound_L') ?_
      rw [Finset.sum_const, nsmul_eq_mul, hL'card]
    have h2 : ∑ i ∈ S', (h i - M₁ / 2) ^ 2 ≤ ((Fintype.card ι : ℝ) - (α' : ℝ)) * (M₁ / 2) ^ 2 := by
      refine le_trans (Finset.sum_le_sum hbound_S') ?_
      rw [Finset.sum_const, nsmul_eq_mul, hS'card]
    linarith
  have hexpand : ∑ i : ι, (h i - M₁ / 2) ^ 2 =
      (∑ i : ι, (h i) ^ 2) - (∑ i : ι, h i) * M₁ + (Fintype.card ι : ℝ) * (M₁ / 2) ^ 2 := by
    have hpt : ∀ i : ι, (h i - M₁ / 2) ^ 2 = (h i) ^ 2 - h i * M₁ + (M₁ / 2) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [show (α' : ℝ) * (M - M₁ / 2) ^ 2 +
      ((Fintype.card ι : ℝ) - (α' : ℝ)) * (M₁ / 2) ^ 2 =
      (α' : ℝ) * M ^ 2 - (α' : ℝ) * M * M₁ + (Fintype.card ι : ℝ) * (M₁ / 2) ^ 2 by ring]

end Papers.arxiv_2305_05632

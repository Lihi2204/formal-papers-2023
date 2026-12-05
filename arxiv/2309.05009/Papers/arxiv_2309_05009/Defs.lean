module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric and Extended Adjacency Matrices, Direct Sums, and Additive Generators

Core matrix definitions for loopless multigraph adjacency matrices (`SymMat V` and
`AdjMatrix m := SymMat (Fin m)`) and extended adjacency matrices (`ExtSymMat V` and
`ExtAdjMatrix m`), degrees, simple support graphs, non-isolated vertices, multi-vertex graph
connectivity (`IsConn`), permutation actions, direct sums, and Proposition 2.1's additive monoid
generators.

## Main declarations

- `Papers.arxiv_2309_05009.SymMat` and `Papers.arxiv_2309_05009.AdjMatrix`: symmetric
  zero-diagonal `ℕ`-valued matrices.
- `Papers.arxiv_2309_05009.SymMat.degree`: edge count `(∑ i, ∑ j, M.mat i j) / 2`, equal to
  `∑ i < j, M.mat i j` on linearly ordered vertex types.
- `Papers.arxiv_2309_05009.SymMat.supportGraph`, `NoIsolated`, `IsGraphConnected`, `IsConn`:
  canonical `SimpleGraph` bridge and handshaking bound `Fintype.card V ≤ 2 * M.degree`.
- `Papers.arxiv_2309_05009.elemAdj`, `adjMatrix_eq_sum_elemAdj`, `closure_elemAdj_eq_top`:
  additive monoid generators of `AdjMatrix m` (Proposition 2.1, strictly off-diagonal `i < j`).
- `Papers.arxiv_2309_05009.SymMat.permAct`, `SymMat.sum`, `SymMat.directSum`: permutation
  action `P M Pᵀ` and block-diagonal direct sums.
- `Papers.arxiv_2309_05009.ExtSymMat` and `Papers.arxiv_2309_05009.ExtAdjMatrix`: extended
  adjacency matrices `(M, a)` (Definition 2.1(2), Remark 2.1, and Equations (2.1), (2.4)–(2.5)).

## Source correspondence

Formalizes Section 2.1 (Definition 2.1(1)–(2), Remark 2.1, Proposition 2.1, permutation
conjugation (2.1), and direct sums (2.2)–(2.5)) of Zhou Mai, *Dual of the Hopf Algebra
Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`
(`main.tex`, lines 203–537).

## Formalization Notes

Proposition 2.1 (`main.tex`:286–292) writes `i ≤ j, k ≤ l` for the additive generators
`M(i, j)`; for `i = j` the diagonal entry is `1 ≠ 0`, so the generators are strictly `i < j`
(proved in `closure_elemAdj_eq_top`; counterexample in `ErrataSection2.lean`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators Matrix

/-! ### Symmetric zero-diagonal matrices (`SymMat` and `AdjMatrix`) -/

/-- A symmetric `ℕ`-valued matrix on vertex type `V` with zero diagonal, representing the
adjacency matrix of a loopless multigraph on `V`. -/
@[ext]
structure SymMat (V : Type*) where
  /-- Underlying `V × V` matrix of edge multiplicities. -/
  mat : Matrix V V ℕ
  /-- Symmetry of the adjacency matrix. -/
  isSymm : mat.IsSymm
  /-- Zero main diagonal (no self-loops). -/
  diag_zero : ∀ i : V, mat i i = 0

/-- An `m × m` adjacency matrix in `M_adj(m, ℕ)`. -/
abbrev AdjMatrix (m : ℕ) := SymMat (Fin m)

namespace SymMat

variable {V W U : Type*}

/-- Symmetry at entry level. -/
lemma mat_symm (M : SymMat V) (i j : V) : M.mat j i = M.mat i j :=
  M.isSymm.apply i j

@[simp]
lemma diag_zero_apply (M : SymMat V) (i : V) : M.mat i i = 0 :=
  M.diag_zero i

instance instDecidableEq [Fintype V] : DecidableEq (SymMat V) := fun a b ↦
  decidable_of_iff (a.mat = b.mat) ⟨fun h ↦ SymMat.ext h, fun h ↦ congrArg SymMat.mat h⟩

instance instAddCommMonoid : AddCommMonoid (SymMat V) where
  zero := ⟨0, Matrix.isSymm_zero, fun _ ↦ rfl⟩
  add M N := ⟨M.mat + N.mat, M.isSymm.add N.isSymm, fun i ↦ by simp⟩
  nsmul n M := ⟨n • M.mat, M.isSymm.smul n, fun i ↦ by simp⟩
  add_assoc a b c := SymMat.ext (add_assoc a.mat b.mat c.mat)
  zero_add a := SymMat.ext (zero_add a.mat)
  add_zero a := SymMat.ext (add_zero a.mat)
  add_comm a b := SymMat.ext (add_comm a.mat b.mat)
  nsmul_zero a := SymMat.ext (zero_smul ℕ a.mat)
  nsmul_succ n a := SymMat.ext (succ_nsmul a.mat n)

@[simp]
lemma zero_mat : (0 : SymMat V).mat = 0 := by
  rfl

@[simp]
lemma add_mat (M N : SymMat V) : (M + N).mat = M.mat + N.mat := by
  rfl

@[simp]
lemma nsmul_mat (n : ℕ) (M : SymMat V) : (n • M).mat = n • M.mat := by
  rfl

@[simp]
lemma sum_mat {ι : Type*} (s : Finset ι) (f : ι → SymMat V) :
    (∑ k ∈ s, f k).mat = ∑ k ∈ s, (f k).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Underlying simple support graph of `M`: two vertices are adjacent iff `M.mat u v > 0`. -/
def supportGraph (M : SymMat V) : SimpleGraph V where
  Adj u v := 0 < M.mat u v
  symm := ⟨fun u v h ↦ by rwa [M.mat_symm]⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

@[simp]
lemma supportGraph_adj (M : SymMat V) (u v : V) :
    M.supportGraph.Adj u v ↔ 0 < M.mat u v := by
  rfl

/-- `M` has no isolated vertices (every row has a nonzero entry). -/
def NoIsolated (M : SymMat V) : Prop :=
  ∀ i : V, ∃ j : V, 0 < M.mat i j

lemma noIsolated_def (M : SymMat V) :
    M.NoIsolated = ∀ i : V, ∃ j : V, 0 < M.mat i j := by
  rfl

@[simp]
lemma noIsolated_iff (M : SymMat V) :
    M.NoIsolated ↔ ∀ i : V, ∃ j : V, 0 < M.mat i j := by
  rfl

/-- Graph connectivity of `M`, defined via connectivity of its simple support graph. -/
def IsGraphConnected (M : SymMat V) : Prop :=
  M.supportGraph.Connected

lemma isGraphConnected_def (M : SymMat V) :
    M.IsGraphConnected = M.supportGraph.Connected := by
  rfl

@[simp]
lemma isGraphConnected_iff (M : SymMat V) :
    M.IsGraphConnected ↔ M.supportGraph.Connected := by
  rfl

/-- Any connected matrix on at least two vertices has no isolated vertices. -/
lemma IsGraphConnected.noIsolated {M : SymMat V} (hM : M.IsGraphConnected)
    (hnt : Nontrivial V) : M.NoIsolated := by
  intro i
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨p⟩ := hM.preconnected i j
  cases p with
  | nil => exact (hij rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- A matrix with no isolated vertices on a nonempty vertex type has at least two vertices. -/
lemma NoIsolated.nontrivial_of_nonempty {M : SymMat V} (hM : M.NoIsolated) [Nonempty V] :
    Nontrivial V := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨j, hj⟩ := hM i
  have hij : i ≠ j := by
    rintro rfl
    simp at hj
  exact ⟨⟨i, j, hij⟩⟩

/-- No `1 × 1` zero-diagonal adjacency matrix satisfies `NoIsolated`. -/
lemma not_noIsolated_fin_one (M : AdjMatrix 1) : ¬ M.NoIsolated := by
  intro h
  obtain ⟨j, hj⟩ := h 0
  have hj0 : j = 0 := Subsingleton.elim j 0
  subst hj0
  simp at hj

/-- If `M : AdjMatrix m` has no isolated vertices and `m ≠ 0`, then `2 ≤ m`. -/
lemma NoIsolated.two_le_order {m : ℕ} {M : AdjMatrix m} (hM : M.NoIsolated) (hm : m ≠ 0) :
    2 ≤ m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  have hnt := hM.nontrivial_of_nonempty
  have hcard : 1 < Fintype.card (Fin m) := Fintype.one_lt_card
  simp only [Fintype.card_fin] at hcard
  omega

/-- Connectedness of a non-trivial adjacency matrix (`|V| ≥ 2` and connected support graph),
matching non-zero connected classes in `M_adj(+∞, ℕ)`. -/
def IsConn (M : SymMat V) : Prop :=
  Nontrivial V ∧ M.supportGraph.Connected

lemma isConn_def (M : SymMat V) :
    M.IsConn = (Nontrivial V ∧ M.supportGraph.Connected) := by
  rfl

@[simp]
lemma isConn_iff (M : SymMat V) :
    M.IsConn ↔ Nontrivial V ∧ M.supportGraph.Connected := by
  rfl

lemma IsConn.nontrivial {M : SymMat V} (hM : M.IsConn) : Nontrivial V :=
  hM.1

lemma IsConn.isGraphConnected {M : SymMat V} (hM : M.IsConn) : M.IsGraphConnected :=
  hM.2

lemma IsConn.noIsolated {M : SymMat V} (hM : M.IsConn) : M.NoIsolated :=
  hM.isGraphConnected.noIsolated hM.1

/-- The degree (total number of edges) of a finite adjacency matrix. -/
def degree [Fintype V] (M : SymMat V) : ℕ :=
  (∑ i : V, ∑ j : V, M.mat i j) / 2

lemma degree_def [Fintype V] (M : SymMat V) :
    M.degree = (∑ i : V, ∑ j : V, M.mat i j) / 2 := by
  rfl

private lemma sum_mat_eq_two_mul_sum_lt [Fintype V] [LinearOrder V] (M : SymMat V) :
    (∑ i : V, ∑ j : V, M.mat i j) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), M.mat p.1 p.2 := by
  have hsplit :
      (∑ i : V, ∑ j : V, M.mat i j) =
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), M.mat p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.2 < p.1), M.mat p.1 p.2) := by
    have hprod : (∑ i : V, ∑ j : V, M.mat i j) = ∑ p : V × V, M.mat p.1 p.2 :=
      (Fintype.sum_prod_type' (fun i j ↦ M.mat i j)).symm
    rw [hprod]
    rw [← Finset.sum_filter_of_ne (p := fun p : V × V ↦ p.1 ≠ p.2)]
    · have hunion : Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2) =
          Finset.univ.filter (fun p : V × V ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : V × V ↦ p.2 < p.1) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : V × V ↦ p.1 < p.2))
          (Finset.univ.filter (fun p : V × V ↦ p.2 < p.1)) := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2
        exact lt_asymm h1 h2
      rw [hunion, Finset.sum_union hdisj]
    · intro p _ hp
      by_cases heq : p.1 = p.2
      · exact (hp (by rw [heq, M.diag_zero])).elim
      · exact heq
  have hsymm :
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.2 < p.1), M.mat p.1 p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), M.mat p.1 p.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simpa using hq, rfl⟩
    · intro p _; exact M.mat_symm p.2 p.1
  omega

/-- Twice the degree equals the sum of all matrix entries. -/
lemma two_mul_degree [Fintype V] (M : SymMat V) :
    2 * M.degree = ∑ i : V, ∑ j : V, M.mat i j := by
  classical
  have hlin : Nonempty (LinearOrder V) := ⟨WellOrderingRel.isWellOrder.linearOrder⟩
  obtain ⟨_⟩ := hlin
  have h := sum_mat_eq_two_mul_sum_lt M
  rw [degree, h]
  omega

/-- On a linearly ordered vertex set (in particular `Fin m`), `degree` equals `∑_{i < j} m_{ij}`. -/
lemma degree_eq_sum_lt [Fintype V] [LinearOrder V] (M : SymMat V) :
    M.degree = ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), M.mat p.1 p.2 := by
  have h1 := two_mul_degree M
  have h2 := sum_mat_eq_two_mul_sum_lt M
  omega

@[simp]
lemma degree_zero [Fintype V] : (0 : SymMat V).degree = 0 := by
  simp [degree]

@[simp]
lemma degree_add [Fintype V] (M N : SymMat V) : (M + N).degree = M.degree + N.degree := by
  have h1 := two_mul_degree (M + N)
  have h2 := two_mul_degree M
  have h3 := two_mul_degree N
  have hsum : (∑ i : V, ∑ j : V, (M + N).mat i j) =
      (∑ i : V, ∑ j : V, M.mat i j) + (∑ i : V, ∑ j : V, N.mat i j) := by
    simp only [add_mat, Matrix.add_apply, Finset.sum_add_distrib]
  omega

lemma degree_eq_zero_iff [Fintype V] (M : SymMat V) : M.degree = 0 ↔ M = 0 := by
  constructor
  · intro h
    have h2 := two_mul_degree M
    rw [h, mul_zero] at h2
    ext i j
    have hsum0 : ∑ a : V, ∑ b : V, M.mat a b = 0 := h2.symm
    have hi : ∑ b : V, M.mat i b = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
  · rintro rfl
    exact degree_zero

/-- Every entry of `M` is bounded by its degree. -/
lemma entry_le_degree [Fintype V] (M : SymMat V) (i j : V) : M.mat i j ≤ M.degree := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  · have h2 := two_mul_degree M
    have hsym := M.mat_symm i j
    have hpair : M.mat i j + M.mat j i ≤ ∑ a : V, ∑ b : V, M.mat a b := by
      have h1 : M.mat i j ≤ ∑ b : V, M.mat i b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have h2' : M.mat j i ≤ ∑ b : V, M.mat j b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h3 : (∑ b : V, M.mat i b) + (∑ b : V, M.mat j b) ≤
          ∑ a : V, ∑ b : V, M.mat a b := by
        have hsp : ∑ a ∈ ({i, j} : Finset V), ∑ b : V, M.mat a b =
            (∑ b : V, M.mat i b) + (∑ b : V, M.mat j b) :=
          Finset.sum_pair hij
        rw [← hsp]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      omega
    omega

/-- Handshaking bound: a matrix with no isolated vertices has at most `2 * degree` vertices. -/
lemma NoIsolated.card_le_two_mul_degree [Fintype V] {M : SymMat V} (hM : M.NoIsolated) :
    Fintype.card V ≤ 2 * M.degree := by
  rw [two_mul_degree]
  calc Fintype.card V = ∑ _i : V, 1 := by simp
    _ ≤ ∑ i : V, ∑ j : V, M.mat i j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨j, hj⟩ := hM i
      exact le_trans hj (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

/-! ### Reindexing, permutation action, and direct sums -/

/-- Reindex a symmetric zero-diagonal matrix along a vertex equivalence `e : W ≃ V`. -/
@[expose] def reindex (e : W ≃ V) (M : SymMat V) : SymMat W where
  mat := M.mat.submatrix e e
  isSymm := M.isSymm.submatrix e
  diag_zero i := M.diag_zero (e i)

@[simp]
lemma reindex_mat (e : W ≃ V) (M : SymMat V) (i j : W) :
    (M.reindex e).mat i j = M.mat (e i) (e j) := by
  rfl

@[simp]
lemma reindex_refl (M : SymMat V) : M.reindex (Equiv.refl V) = M := by
  ext i j; rfl

@[simp]
lemma reindex_trans (e₁ : U ≃ W) (e₂ : W ≃ V) (M : SymMat V) :
    (M.reindex e₂).reindex e₁ = M.reindex (e₁.trans e₂) := by
  ext i j; rfl

lemma degree_reindex [Fintype V] [Fintype W] (e : W ≃ V) (M : SymMat V) :
    (M.reindex e).degree = M.degree := by
  simp only [degree, reindex_mat]
  congr 1
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

lemma noIsolated_reindex (e : W ≃ V) (M : SymMat V) :
    (M.reindex e).NoIsolated ↔ M.NoIsolated := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h (e.symm i)
    exact ⟨e j, by simpa using hj⟩
  · intro h i
    obtain ⟨j, hj⟩ := h (e i)
    exact ⟨e.symm j, by simpa using hj⟩

/-- Reindexing induces an isomorphism of simple support graphs. -/
def supportGraphReindexIso (e : W ≃ V) (M : SymMat V) :
    (M.reindex e).supportGraph ≃g M.supportGraph where
  toEquiv := e
  map_rel_iff' := Iff.rfl

lemma isGraphConnected_reindex (e : W ≃ V) (M : SymMat V) :
    (M.reindex e).IsGraphConnected ↔ M.IsGraphConnected := by
  let iso := supportGraphReindexIso e M
  exact ⟨fun h ↦ iso.connected_iff.mp h, fun h ↦ iso.connected_iff.mpr h⟩

lemma isConn_reindex (e : W ≃ V) (M : SymMat V) :
    (M.reindex e).IsConn ↔ M.IsConn := by
  simp only [isConn_iff, e.nontrivial_congr]
  exact and_congr_right fun _ ↦ isGraphConnected_reindex e M

/-- Action of a permutation `π ∈ S_m` on `M ∈ M_adj(m, ℕ)` by `(π(M))_{ij} = M_{π(i), π(j)}`. -/
@[expose] def permAct {m : ℕ} (π : Equiv.Perm (Fin m)) (M : AdjMatrix m) : AdjMatrix m :=
  M.reindex π

@[simp]
lemma permAct_mat {m : ℕ} (π : Equiv.Perm (Fin m)) (M : AdjMatrix m) (i j : Fin m) :
    (permAct π M).mat i j = M.mat (π i) (π j) := by
  rfl

/-- The permutation action agrees with conjugation `P_π M P_πᵀ` by the permutation matrix. -/
lemma permAct_eq_conj_permMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) (M : AdjMatrix m) :
    (permAct π M).mat = π.toPEquiv.toMatrix * M.mat * (π.toPEquiv.toMatrix)ᵀ := by
  have htr : (π.toPEquiv.toMatrix : Matrix (Fin m) (Fin m) ℕ)ᵀ = π.symm.toPEquiv.toMatrix := by
    rw [← PEquiv.toMatrix_symm]
    rfl
  rw [htr, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [permAct]

/-- Coordinate-free direct sum `M ⊕ N` on `V ⊕ W`. -/
@[expose] def sum (M : SymMat V) (N : SymMat W) : SymMat (V ⊕ W) where
  mat := Matrix.fromBlocks M.mat 0 0 N.mat
  isSymm := M.isSymm.fromBlocks (by simp) N.isSymm
  diag_zero i := by cases i with | inl v => exact M.diag_zero v | inr w => exact N.diag_zero w

@[simp]
lemma sum_mat_inl_inl (M : SymMat V) (N : SymMat W) (i j : V) :
    (M.sum N).mat (Sum.inl i) (Sum.inl j) = M.mat i j := by
  rfl

@[simp]
lemma sum_mat_inr_inr (M : SymMat V) (N : SymMat W) (i j : W) :
    (M.sum N).mat (Sum.inr i) (Sum.inr j) = N.mat i j := by
  rfl

@[simp]
lemma sum_mat_inl_inr (M : SymMat V) (N : SymMat W) (i : V) (j : W) :
    (M.sum N).mat (Sum.inl i) (Sum.inr j) = 0 := by
  rfl

@[simp]
lemma sum_mat_inr_inl (M : SymMat V) (N : SymMat W) (i : W) (j : V) :
    (M.sum N).mat (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

lemma degree_sum [Fintype V] [Fintype W] (M : SymMat V) (N : SymMat W) :
    (M.sum N).degree = M.degree + N.degree := by
  have h1 := two_mul_degree (M.sum N)
  have h2 := two_mul_degree M
  have h3 := two_mul_degree N
  have hsum : (∑ i : V ⊕ W, ∑ j : V ⊕ W, (M.sum N).mat i j) =
      (∑ i : V, ∑ j : V, M.mat i j) + (∑ i : W, ∑ j : W, N.mat i j) := by
    simp [Fintype.sum_sum_type]
  omega

lemma noIsolated_sum_iff (M : SymMat V) (N : SymMat W) :
    (M.sum N).NoIsolated ↔ M.NoIsolated ∧ N.NoIsolated := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨j, hj⟩ := h (Sum.inl i)
      cases j with
      | inl v => exact ⟨v, hj⟩
      | inr w => simp at hj
    · obtain ⟨j, hj⟩ := h (Sum.inr i)
      cases j with
      | inl v => simp at hj
      | inr w => exact ⟨w, hj⟩
  · rintro ⟨hM, hN⟩ x
    cases x with
    | inl v => obtain ⟨u, hu⟩ := hM v; exact ⟨Sum.inl u, hu⟩
    | inr w => obtain ⟨u, hu⟩ := hN w; exact ⟨Sum.inr u, hu⟩

/-- Concrete `Fin`-indexed block-diagonal direct sum `M ⊕ N = diag(M, N) ∈ M_adj(m + n, ℕ)`. -/
@[expose] def directSum {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) : AdjMatrix (m + n) :=
  (M.sum N).reindex finSumFinEquiv.symm

lemma directSum_mat_eq_fromBlocks {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) :
    (M.directSum N).mat =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M.mat 0 0 N.mat) := by
  ext i j
  rfl

@[simp]
lemma directSum_mat_castAdd {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) (i j : Fin m) :
    (M.directSum N).mat (Fin.castAdd n i) (Fin.castAdd n j) = M.mat i j := by
  simp [directSum, finSumFinEquiv_symm_apply_castAdd]

@[simp]
lemma directSum_mat_natAdd {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) (i j : Fin n) :
    (M.directSum N).mat (Fin.natAdd m i) (Fin.natAdd m j) = N.mat i j := by
  simp [directSum, finSumFinEquiv_symm_apply_natAdd]

@[simp]
lemma directSum_mat_castAdd_natAdd {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin m) (j : Fin n) :
    (M.directSum N).mat (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  simp [directSum, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp]
lemma directSum_mat_natAdd_castAdd {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (i : Fin n) (j : Fin m) :
    (M.directSum N).mat (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  simp [directSum, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

lemma degree_directSum {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) :
    (M.directSum N).degree = M.degree + N.degree := by
  rw [directSum, degree_reindex, degree_sum]

lemma noIsolated_directSum_iff {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) :
    (M.directSum N).NoIsolated ↔ M.NoIsolated ∧ N.NoIsolated := by
  rw [directSum, noIsolated_reindex, noIsolated_sum_iff]

end SymMat

/-! ### Proposition 2.1: additive generators of `M_adj(m, ℕ)` -/

/-- Elementary off-diagonal adjacency matrix `M(i, j)` (`i ≠ j`) with `1` at `(i, j)` and `(j, i)`
and `0` elsewhere. -/
def elemAdj {m : ℕ} (i j : Fin m) (hij : i ≠ j) : AdjMatrix m where
  mat := Matrix.of fun k l ↦ (if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)
  isSymm := by
    ext k l
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (l = i ∧ k = j) ↔ (k = j ∧ l = i) := and_comm
    have h2 : (l = j ∧ k = i) ↔ (k = i ∧ l = j) := and_comm
    simp only [h1, h2]
    exact Nat.add_comm _ _
  diag_zero k := by
    simp only [Matrix.of_apply]
    have h1 : ¬ (k = i ∧ k = j) := fun ⟨a, b⟩ ↦ hij (a.symm.trans b)
    have h2 : ¬ (k = j ∧ k = i) := fun ⟨a, b⟩ ↦ hij (b.symm.trans a)
    simp [h1, h2]

@[simp]
lemma elemAdj_mat {m : ℕ} (i j : Fin m) (hij : i ≠ j) (k l : Fin m) :
    (elemAdj i j hij).mat k l =
      (if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0) := by
  rfl

lemma elemAdj_symm {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    elemAdj i j hij = elemAdj j i hij.symm := by
  ext k l
  simp only [elemAdj_mat]
  exact Nat.add_comm _ _

/-- Every `M ∈ M_adj(m, ℕ)` is the finite `ℕ`-linear combination of the strictly off-diagonal
generators `elemAdj i j` (`i < j`). -/
theorem adjMatrix_eq_sum_elemAdj {m : ℕ} (M : AdjMatrix m) :
    M = ∑ p : {p : Fin m × Fin m // p.1 < p.2},
      M.mat p.1.1 p.1.2 • elemAdj p.1.1 p.1.2 (ne_of_lt p.2) := by
  ext k l
  rw [SymMat.sum_mat, Matrix.sum_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hmem : (⟨(k, l), hkl⟩ : {p : Fin m × Fin m // p.1 < p.2}) ∈ Finset.univ :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨(k, l), hkl⟩]
    · simp [ne_of_lt hkl]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      simp only [SymMat.nsmul_mat, Matrix.smul_apply, smul_eq_mul, elemAdj_mat]
      have h1 : ¬ (k = a ∧ l = b) := fun ⟨hk, hl⟩ ↦ hne (Subtype.ext (Prod.ext hk.symm hl.symm))
      have h2 : ¬ (k = b ∧ l = a) := fun ⟨hk, hl⟩ ↦ by subst hk hl; exact lt_asymm hkl hab
      simp [h1, h2]
    · intro h; exact (h hmem).elim
  · rw [M.diag_zero k]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [SymMat.nsmul_mat, Matrix.smul_apply, smul_eq_mul, elemAdj_mat]
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have h1 : ¬ (k = p.1.1 ∧ k = p.1.2) := fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)
    have h2 : ¬ (k = p.1.2 ∧ k = p.1.1) := fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1)
    simp [h1, h2]
  · have hmem : (⟨(l, k), hlk⟩ : {p : Fin m × Fin m // p.1 < p.2}) ∈ Finset.univ :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨(l, k), hlk⟩]
    · simp [ne_of_gt hlk, M.mat_symm]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      simp only [SymMat.nsmul_mat, Matrix.smul_apply, smul_eq_mul, elemAdj_mat]
      have h1 : ¬ (k = a ∧ l = b) := fun ⟨hk, hl⟩ ↦ by subst hk hl; exact lt_asymm hlk hab
      have h2 : ¬ (k = b ∧ l = a) := fun ⟨hk, hl⟩ ↦ hne (Subtype.ext (Prod.ext hl.symm hk.symm))
      simp [h1, h2]
    · intro h; exact (h hmem).elim

/-- Proposition 2.1 (strictly off-diagonal generators): under matrix addition, `M_adj(m, ℕ)` is
generated as an additive monoid by `{M(i, j) | i < j}`. -/
theorem closure_elemAdj_eq_top (m : ℕ) :
    AddSubmonoid.closure
      (Set.range fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
        elemAdj p.1.1 p.1.2 (ne_of_lt p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [adjMatrix_eq_sum_elemAdj M]
  refine sum_mem fun p _ ↦ ?_
  exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self p)) _

/-! ### Extended adjacency matrices (`ExtSymMat` and `ExtAdjMatrix`) -/

/-- Multi-index direct sum `a ⊞ b ∈ ℕ^{m + n}` (Equation (2.4)). -/
def multiIndexAppend {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) : Fin (m + n) → ℕ :=
  Sum.elim a b ∘ finSumFinEquiv.symm

@[simp]
lemma multiIndexAppend_castAdd {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) (i : Fin m) :
    multiIndexAppend a b (Fin.castAdd n i) = a i := by
  simp [multiIndexAppend, finSumFinEquiv_symm_apply_castAdd]

@[simp]
lemma multiIndexAppend_natAdd {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) (j : Fin n) :
    multiIndexAppend a b (Fin.natAdd m j) = b j := by
  simp [multiIndexAppend, finSumFinEquiv_symm_apply_natAdd]

/-- An extended adjacency matrix `(M, a)` on internal vertex set `V` (Definition 2.1(2)),
consisting of an internal zero-diagonal symmetric matrix `M` and external counts `a : V → ℕ`. -/
@[ext]
structure ExtSymMat (V : Type*) where
  /-- Internal part `M`. -/
  mat : SymMat V
  /-- External part `a`, assigning `a i` external lines to internal vertex `i`. -/
  extVec : V → ℕ

/-- An extended adjacency matrix `(M, a) ∈ M_adj(m + 1, ℕ)_{(e)}` with `m` internal vertices. -/
abbrev ExtAdjMatrix (m : ℕ) := ExtSymMat (Fin m)

namespace ExtSymMat

variable {V W U : Type*}

/-- Block-matrix realization `((M, aᵀ), (a, 0))` of `(M, a)` on `V ⊕ Unit` (Equation (2.1)). -/
def toSymMat (E : ExtSymMat V) : SymMat (V ⊕ Unit) where
  mat := Matrix.fromBlocks E.mat.mat (Matrix.of fun i _ ↦ E.extVec i)
    (Matrix.of fun _ j ↦ E.extVec j) 0
  isSymm := by
    ext x y
    cases x <;> cases y
    · exact E.mat.mat_symm _ _
    · rfl
    · rfl
    · rfl
  diag_zero x := by
    cases x with
    | inl v => exact E.mat.diag_zero v
    | inr _ => rfl

@[simp]
lemma toSymMat_inl_inl (E : ExtSymMat V) (i j : V) :
    E.toSymMat.mat (Sum.inl i) (Sum.inl j) = E.mat.mat i j := by
  rfl

@[simp]
lemma toSymMat_inl_inr (E : ExtSymMat V) (i : V) :
    E.toSymMat.mat (Sum.inl i) (Sum.inr ()) = E.extVec i := by
  rfl

@[simp]
lemma toSymMat_inr_inl (E : ExtSymMat V) (j : V) :
    E.toSymMat.mat (Sum.inr ()) (Sum.inl j) = E.extVec j := by
  rfl

lemma toSymMat_inr_inr (E : ExtSymMat V) :
    E.toSymMat.mat (Sum.inr ()) (Sum.inr ()) = 0 := by
  rfl

/-- Concrete `(m + 1) × (m + 1)` matrix realization of `(M, a) ∈ M_adj(m + 1, ℕ)_{(e)}`. -/
def toAdjMatrix {m : ℕ} (E : ExtAdjMatrix m) : AdjMatrix (m + 1) :=
  E.toSymMat.reindex
    ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.ofUnique Unit (Fin 1))).trans
      finSumFinEquiv).symm

/-- Internal degree `deg(M, a) = deg M` (Definition 2.1(2)). -/
def degree [Fintype V] (E : ExtSymMat V) : ℕ :=
  E.mat.degree

@[simp]
lemma degree_eq [Fintype V] (E : ExtSymMat V) : E.degree = E.mat.degree := by
  rfl

/-- Total number of external lines `|a| = ∑ i, a i` (Remark 2.1). -/
def extLineCount [Fintype V] (E : ExtSymMat V) : ℕ :=
  ∑ i : V, E.extVec i

lemma extLineCount_def [Fintype V] (E : ExtSymMat V) : E.extLineCount = ∑ i : V, E.extVec i := by
  rfl

/-- Connectedness of an extended adjacency matrix `(M, a)` is connectedness of `M` (Remark 2.2). -/
def IsConn (E : ExtSymMat V) : Prop :=
  E.mat.IsConn

@[simp]
lemma isConn_iff (E : ExtSymMat V) : E.IsConn ↔ E.mat.IsConn := by
  rfl

/-- Reindex an extended adjacency matrix along `e : W ≃ V`. -/
@[expose] def reindex (e : W ≃ V) (E : ExtSymMat V) : ExtSymMat W where
  mat := E.mat.reindex e
  extVec w := E.extVec (e w)

@[simp]
lemma reindex_mat (e : W ≃ V) (E : ExtSymMat V) : (E.reindex e).mat = E.mat.reindex e := by
  rfl

@[simp]
lemma reindex_extVec (e : W ≃ V) (E : ExtSymMat V) (w : W) :
    (E.reindex e).extVec w = E.extVec (e w) := by
  rfl

@[simp]
lemma reindex_refl (E : ExtSymMat V) : E.reindex (Equiv.refl V) = E := by
  ext <;> rfl

@[simp]
lemma reindex_trans (e₁ : U ≃ W) (e₂ : W ≃ V) (E : ExtSymMat V) :
    (E.reindex e₂).reindex e₁ = E.reindex (e₁.trans e₂) := by
  ext <;> rfl

/-- Action `π((M, b)) = (π(M), π(b))` of `π ∈ S_m` on `ExtAdjMatrix m`. -/
@[expose] def permAct {m : ℕ} (π : Equiv.Perm (Fin m)) (E : ExtAdjMatrix m) : ExtAdjMatrix m :=
  E.reindex π

/-- Block-matrix conjugation identity `diag(P_π, 1) (M, b) diag(P_πᵀ, 1) = π((M, b))`
(`main.tex` lines 359–377). -/
lemma permAct_toSymMat_eq_conj_blockPerm {m : ℕ} (π : Equiv.Perm (Fin m)) (E : ExtAdjMatrix m) :
    (permAct π E).toSymMat.mat =
      (Matrix.fromBlocks π.toPEquiv.toMatrix 0 0 1 :
          Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℕ) *
        E.toSymMat.mat *
        (Matrix.fromBlocks π.toPEquiv.toMatrix 0 0 1 :
          Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℕ)ᵀ := by
  let σ : Equiv.Perm (Fin m ⊕ Unit) := Equiv.sumCongr π (Equiv.refl Unit)
  have hsum : (σ.toPEquiv.toMatrix : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℕ) =
      Matrix.fromBlocks π.toPEquiv.toMatrix 0 0 1 := by
    ext x y
    cases x <;> cases y <;> simp [σ, PEquiv.toMatrix]
  have hact : (permAct π E).toSymMat = E.toSymMat.reindex σ := by
    ext x y
    cases x <;> cases y <;> rfl
  have htr : (σ.toPEquiv.toMatrix : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℕ)ᵀ =
      σ.symm.toPEquiv.toMatrix := by
    rw [← PEquiv.toMatrix_symm]
    rfl
  rw [hact, ← hsum, htr, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  simp [SymMat.reindex]

/-- Coordinate-free direct sum `(M₁, b₁) ⊕ (M₂, b₂)` on `V ⊕ W`. -/
@[expose] def sum (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) : ExtSymMat (V ⊕ W) where
  mat := E₁.mat.sum E₂.mat
  extVec := Sum.elim E₁.extVec E₂.extVec

@[simp]
lemma sum_mat (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) :
    (E₁.sum E₂).mat = E₁.mat.sum E₂.mat := by
  rfl

@[simp]
lemma sum_extVec_inl (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) (v : V) :
    (E₁.sum E₂).extVec (Sum.inl v) = E₁.extVec v := by
  rfl

@[simp]
lemma sum_extVec_inr (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) (w : W) :
    (E₁.sum E₂).extVec (Sum.inr w) = E₂.extVec w := by
  rfl

/-- Concrete `Fin`-indexed extended direct sum `(M₁, b₁) ⊕ (M₂, b₂) = (M₁ ⊕ M₂, b₁ ⊞ b₂)`
(Equation (2.5)). -/
@[expose] def directSum {m n : ℕ} (E₁ : ExtAdjMatrix m) (E₂ : ExtAdjMatrix n) :
    ExtAdjMatrix (m + n) :=
  (E₁.sum E₂).reindex finSumFinEquiv.symm

@[simp]
lemma directSum_mat {m n : ℕ} (E₁ : ExtAdjMatrix m) (E₂ : ExtAdjMatrix n) :
    (E₁.directSum E₂).mat = E₁.mat.directSum E₂.mat := by
  rfl

@[simp]
lemma directSum_extVec {m n : ℕ} (E₁ : ExtAdjMatrix m) (E₂ : ExtAdjMatrix n) :
    (E₁.directSum E₂).extVec = multiIndexAppend E₁.extVec E₂.extVec := by
  rfl

end ExtSymMat

end Papers.arxiv_2309_05009

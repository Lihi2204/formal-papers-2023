module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Díaz and Ana I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph", arXiv:2303.09739,
https://arxiv.org/abs/2303.09739 (DOI: 10.1142/s0219498827502483).
Original work dedicated to the public domain under CC0 1.0 Universal
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Definitions for the Inverse Eigenvalue Problem of Graphs with Clusters and Cliques

This module formalizes the foundational graph-matrix definitions, cluster operations, spectral
predicates, and benchmark graph families studied by Roberto C. Díaz and Ana I. Julio in
`arXiv:2303.09739` (*New results about the Inverse Eigenvalue Problem of a Graph*).

## Main declarations

* `Papers.arxiv_2303_09739.matrixGraph`: the simple graph $\mathcal{G}(A)$ of off-diagonal
  nonzero entries of a symmetric matrix $A$.
* `Papers.arxiv_2303_09739.normSignlessLapMatrix`: the normalized signless Laplacian
  $\widehat{\mathcal{Q}}(G) = D(G)^{-1/2} Q(G) D(G)^{-1/2}$.
* `Papers.arxiv_2303_09739.principalSubmatrix`: the $(n-1) \times (n-1)$ principal submatrix
  $M(i)$ obtained by deleting row and column $i$.
* `Papers.arxiv_2303_09739.symmSpectrum`: the algebraic eigenvalue multiset $\sigma(M)$ of a
  real matrix $M$, given by `M.charpoly.roots`.
* `Papers.arxiv_2303_09739.distinctEigenvalueCount`: the number $q(A)$ of distinct real roots
  of the characteristic polynomial of $A$.
* `Papers.arxiv_2303_09739.IsCluster`: a cluster $(C, S)$ in a simple graph $G$, consisting of
  a maximal independent set $C$ of cardinality $|C| \ge 2$ whose vertices all have open
  neighborhood $S$.
* `Papers.arxiv_2303_09739.clusterInsert` and `Papers.arxiv_2303_09739.clusterInsertClique`:
  the graph $G(H)$ obtained by inserting the edges of $H$ onto a cluster $C$ of $G$, and its
  specialization $G(K_{|C|})$.
* `Papers.arxiv_2303_09739.Interlaces` and `Papers.arxiv_2303_09739.RealizesLambdaMuIEP`:
  the interlacing condition and the $\lambda,\mu$-inverse eigenvalue problem on a graph $G$.
* `Papers.arxiv_2303_09739.HasStrongSpectralProperty`: the strong spectral property (SSP) for a
  real symmetric matrix.
* `Papers.arxiv_2303_09739.lollipopGraph`, `Papers.arxiv_2303_09739.vertexSum`,
  `Papers.arxiv_2303_09739.genBarbellGraph`, and
  `Papers.arxiv_2303_09739.joinCliqueUnionGraph`: the $(k,p)$-lollipop graph $L_{k,p}$, the
  vertex-sum $G \oplus_v H$, the generalized barbell graph $B_{k_1,p,k_2}$, and the join family
  $\mathcal{G}(i) = K_i \vee (K_j \cup K_{n-i-j})$.
* `Papers.arxiv_2303_09739.HasConstRowSum`: constant row-sum matrices $\mathcal{CS}_\lambda$.

## Source correspondence

* Section 1 prose (`main.tex:77-130`): `matrixGraph`, `normSignlessLapMatrix`,
  `principalSubmatrix`, `symmSpectrum`, membership of $A_G, L_G, Q_G, \widehat{\mathcal{A}}_G,
  \widehat{\mathcal{L}}_G, \widehat{\mathcal{Q}}_G$ in `SimpleGraph.symmPattern`.
* Definition 1.1 (`main.tex:132-134`): `IsCluster`.
* Definition 1.2 (`main.tex:189-193`): `clusterInsert`, `clusterInsertClique`.
* Section 2 prose (`main.tex:252-265`): `IsJacobiMatrix`, `IsPeriodicJacobiMatrix`.
* Problem 1 (`main.tex:267-271`): `Interlaces`, `RealizesLambdaMuIEP`.
* Definition 2.1 (`main.tex:289-296`): `HasStrongSpectralProperty`.
* Section 2 prose (`main.tex:298-388`): `lollipopGraph`, `vertexSum`, `genBarbellGraph`,
  `distinctEigenvalueCount`.
* Section 3 prose (`main.tex:456`, `main.tex:701-704`): `HasConstRowSum`, `joinCliqueUnionGraph`.

## Formalization notes

In `main.tex:85`, the signless Laplacian is written in passing prose as
$Q(G) = D(G) + L(G)$, while `main.tex:87` defines its normalization by
$\widehat{\mathcal{Q}}(G) = D(G)^{-1/2} Q(G) D(G)^{-1/2} = I_n + \widehat{\mathcal{A}}(G)$,
confirming the standard convention $Q(G) = D(G) + A(G)$ (`SimpleGraph.signlessLapMatrix`).
For the normalized matrices $\widehat{\mathcal{A}}_G, \widehat{\mathcal{L}}_G,
\widehat{\mathcal{Q}}_G \in \mathcal{S}(G)$ (`main.tex:128`), positivity of vertex degrees
($d_v > 0$, automatic for connected graphs on $n \ge 2$ vertices) ensures non-vanishing
scaling on every edge.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Matrix Polynomial SimpleGraph

section GraphMatrices

variable {V : Type*}

/-- The simple graph $\mathcal{G}(A)$ associated with a symmetric matrix $A$, having an edge
between distinct vertices $i$ and $j$ precisely when $A_{i,j} \ne 0$. -/
def matrixGraph {R : Type*} [Zero R] (A : Matrix V V R) (hA : A.IsSymm) : SimpleGraph V where
  Adj i j := i ≠ j ∧ A i j ≠ 0
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by simpa [hA.apply i j] using h.2⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

@[simp]
theorem matrixGraph_adj {R : Type*} [Zero R] {A : Matrix V V R} (hA : A.IsSymm) (i j : V) :
    (matrixGraph A hA).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 :=
  Iff.rfl

/-- A matrix $A$ belongs to the symmetric pattern $\mathcal{S}(G)$ (`G.symmPattern R`) if and only
if $A$ is symmetric and its associated graph $\mathcal{G}(A)$ equals $G$. -/
theorem mem_symmPattern_iff_matrixGraph_eq {R : Type*} [Zero R] (G : SimpleGraph V)
    (A : Matrix V V R) :
    A ∈ G.symmPattern R ↔ ∃ hA : A.IsSymm, matrixGraph A hA = G := by
  rw [G.mem_symmPattern_iff]
  constructor
  · rintro ⟨hA, hadj⟩
    refine ⟨hA, SimpleGraph.ext ?_⟩
    ext i j
    simp only [matrixGraph_adj]
    by_cases hij : i = j
    · subst hij
      simp
    · exact ⟨fun h ↦ (hadj i j hij).mp h.2, fun h ↦ ⟨hij, (hadj i j hij).mpr h⟩⟩
  · rintro ⟨hA, rfl⟩
    exact ⟨hA, fun i j hij ↦ ⟨fun h ↦ ⟨hij, h⟩, fun h ↦ h.2⟩⟩

/-- The normalized signless Laplacian matrix
$\widehat{\mathcal{Q}}(G) = D(G)^{-1/2} Q(G) D(G)^{-1/2}$ of a finite simple graph $G$. -/
noncomputable def normSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.invSqrtDegMatrix * G.signlessLapMatrix ℝ * G.invSqrtDegMatrix

theorem normSignlessLapMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    normSignlessLapMatrix G =
      G.invSqrtDegMatrix * G.signlessLapMatrix ℝ * G.invSqrtDegMatrix :=
  rfl

/-- For any finite simple graph $G$, the signless Laplacian $Q(G)$ belongs to $\mathcal{S}(G)$. -/
theorem signlessLapMatrix_mem_symmPattern [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.signlessLapMatrix ℝ ∈ G.symmPattern ℝ := by
  rw [G.mem_symmPattern_iff]
  refine ⟨G.isSymm_signlessLapMatrix ℝ, fun i j hij ↦ ?_⟩
  rw [G.signlessLapMatrix_apply_ne ℝ hij]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- For a finite simple graph $G$ without isolated vertices, the normalized signless Laplacian
$\widehat{\mathcal{Q}}(G)$ equals $I + \widehat{\mathcal{A}}(G)$. -/
theorem normSignlessLapMatrix_eq_one_add_normSymmAdjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    normSignlessLapMatrix G = 1 + G.normSymmAdjMatrix := by
  have hsum_ql : G.signlessLapMatrix ℝ + G.lapMatrix ℝ = 2 • G.degMatrix ℝ := by
    rw [G.signlessLapMatrix_def, SimpleGraph.lapMatrix]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, two_smul]
    ring
  have hprod : G.invSqrtDegMatrix * G.degMatrix ℝ * G.invSqrtDegMatrix = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have hd : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hdeg u))
      have h1 : (G.invSqrtDegMatrix * G.degMatrix ℝ * G.invSqrtDegMatrix) u u =
          (Real.sqrt (G.degree u))⁻¹ * (G.degree u : ℝ) * (Real.sqrt (G.degree u))⁻¹ := by
        rw [G.invSqrtDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        simp
      rw [h1, Matrix.one_apply_eq]
      calc
        (Real.sqrt (G.degree u))⁻¹ * (G.degree u : ℝ) * (Real.sqrt (G.degree u))⁻¹
            = (G.degree u : ℝ) * (Real.sqrt (G.degree u) * Real.sqrt (G.degree u))⁻¹ := by
              rw [_root_.mul_inv_rev]
              ring
        _ = (G.degree u : ℝ) * (G.degree u : ℝ)⁻¹ := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ = 1 := mul_inv_cancel₀ hd
    · rw [G.invSqrtDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
  have hnorm_sum : normSignlessLapMatrix G + G.normLapMatrix = 2 • (1 : Matrix V V ℝ) := by
    rw [normSignlessLapMatrix, G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul]
    calc
      G.invSqrtDegMatrix * G.signlessLapMatrix ℝ * G.invSqrtDegMatrix +
          G.invSqrtDegMatrix * G.lapMatrix ℝ * G.invSqrtDegMatrix
          = G.invSqrtDegMatrix * (G.signlessLapMatrix ℝ + G.lapMatrix ℝ) *
              G.invSqrtDegMatrix := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = G.invSqrtDegMatrix * (2 • G.degMatrix ℝ) * G.invSqrtDegMatrix := by rw [hsum_ql]
      _ = 2 • (G.invSqrtDegMatrix * G.degMatrix ℝ * G.invSqrtDegMatrix) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = 2 • 1 := by rw [hprod]
  calc
    normSignlessLapMatrix G = 2 • (1 : Matrix V V ℝ) - G.normLapMatrix :=
      eq_sub_of_add_eq hnorm_sum
    _ = 1 + (1 - G.normLapMatrix) := by rw [two_smul, add_sub_assoc]
    _ = 1 + G.normSymmAdjMatrix := by rw [← G.normSymmAdjMatrix_def]

/-- For a finite simple graph $G$ without isolated vertices, the normalized adjacency, normalized
Laplacian, and normalized signless Laplacian matrices all belong to $\mathcal{S}(G)$. -/
theorem normMatrices_mem_symmPattern [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normSymmAdjMatrix ∈ G.symmPattern ℝ ∧
      G.normLapMatrix ∈ G.symmPattern ℝ ∧
      normSignlessLapMatrix G ∈ G.symmPattern ℝ := by
  have pos_inv : ∀ u v : V,
      (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ ≠ 0 := fun u v ↦
    inv_ne_zero (mul_ne_zero
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hdeg u)))
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hdeg v))))
  have hlap : G.normLapMatrix ∈ G.symmPattern ℝ := by
    rw [G.mem_symmPattern_iff]
    refine ⟨G.isSymm_normLapMatrix, fun i j hij ↦ ?_⟩
    by_cases hadj : G.Adj i j
    · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
      exact ⟨fun _ ↦ hadj, fun _ ↦ neg_ne_zero.mpr (pos_inv i j)⟩
    · rw [G.normLapMatrix_apply_of_ne_not_adj hij hadj]
      exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hadj h).elim⟩
  have hadj_eq : G.normSymmAdjMatrix =
      -G.normLapMatrix + Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    rw [G.normSymmAdjMatrix_def, sub_eq_neg_add, Matrix.diagonal_one]
  have hadj_mem : G.normSymmAdjMatrix ∈ G.symmPattern ℝ := by
    rw [hadj_eq, G.add_diagonal_mem_symmPattern_iff]
    exact (G.neg_mem_symmPattern_iff ℝ).mpr hlap
  have hsignless_mem : normSignlessLapMatrix G ∈ G.symmPattern ℝ := by
    rw [normSignlessLapMatrix_eq_one_add_normSymmAdjMatrix G hdeg]
    have h1 : (1 : Matrix V V ℝ) + G.normSymmAdjMatrix =
        G.normSymmAdjMatrix + Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      rw [add_comm, Matrix.diagonal_one]
    rw [h1, G.add_diagonal_mem_symmPattern_iff]
    exact hadj_mem
  exact ⟨hadj_mem, hlap, hsignless_mem⟩

/-- The principal submatrix $M(i)$ obtained by removing row $i$ and column $i$ from $M$. -/
def principalSubmatrix {R : Type*} (M : Matrix V V R) (i : V) :
    Matrix {v : V // v ≠ i} {v : V // v ≠ i} R :=
  M.submatrix Subtype.val Subtype.val

@[simp]
theorem principalSubmatrix_apply {R : Type*} (M : Matrix V V R) (i : V)
    (u v : {x : V // x ≠ i}) :
    principalSubmatrix M i u v = M u.1 v.1 :=
  rfl

/-- The algebraic eigenvalue spectrum $\sigma(M)$ of a real matrix $M$, represented as the
multiset of real roots of its characteristic polynomial `M.charpoly.roots`. For a real symmetric
matrix of order $n$, this multiset has cardinality $n$. -/
noncomputable def symmSpectrum [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : Multiset ℝ :=
  M.charpoly.roots

theorem symmSpectrum_def [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    symmSpectrum M = M.charpoly.roots :=
  rfl

@[simp]
theorem card_symmSpectrum_of_isSymm [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) :
    (symmSpectrum M).card = Fintype.card V :=
  hM.card_roots_charpoly_eq_card

/-- The number $q(A)$ of distinct real eigenvalues of a square real matrix $A$. -/
noncomputable def distinctEigenvalueCount [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℕ :=
  (symmSpectrum A).toFinset.card

theorem distinctEigenvalueCount_eq_card_toFinset [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    distinctEigenvalueCount A = (symmSpectrum A).toFinset.card :=
  rfl

theorem distinctEigenvalueCount_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    distinctEigenvalueCount A = A.charpoly.roots.toFinset.card :=
  rfl

/-- The minimum number of distinct eigenvalues $q(G)$ (`G.minDistinctEigenvalues`) equals the
infimum of `distinctEigenvalueCount A` over all $A \in \mathcal{S}(G)$. -/
theorem minDistinctEigenvalues_eq_sInf_distinctEigenvalueCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.minDistinctEigenvalues =
      sInf {k : ℕ | ∃ A ∈ G.symmPattern ℝ, distinctEigenvalueCount A = k} :=
  G.minDistinctEigenvalues_eq_sInf_card_toFinset_roots

end GraphMatrices

section Clusters

variable {V W : Type*}

/-- A cluster $(C, S)$ in a simple graph $G$ is a pair of vertex subsets where $C$ is a maximal
independent set of cardinality at least $2$ whose vertices all share the exact open neighborhood
$S$. -/
def IsCluster (G : SimpleGraph V) (C S : Set V) : Prop :=
  G.IsIndepSet C ∧ 2 ≤ C.ncard ∧ (∀ u ∈ C, G.neighborSet u = S) ∧
    ∀ C' : Set V, G.IsIndepSet C' → (∀ u ∈ C', G.neighborSet u = S) → C ⊆ C' → C' ⊆ C

theorem isCluster_def (G : SimpleGraph V) (C S : Set V) :
    IsCluster G C S ↔
      G.IsIndepSet C ∧ 2 ≤ C.ncard ∧ (∀ u ∈ C, G.neighborSet u = S) ∧
        ∀ C' : Set V, G.IsIndepSet C' → (∀ u ∈ C', G.neighborSet u = S) → C ⊆ C' → C' ⊆ C :=
  Iff.rfl

/-- Any set of vertices sharing the same open neighborhood $S$ in a loopless simple graph is
automatically an independent set. -/
theorem isIndepSet_of_neighborSet_eq (G : SimpleGraph V) {C S : Set V}
    (hS : ∀ u ∈ C, G.neighborSet u = S) :
    G.IsIndepSet C := by
  intro u hu v hv _ hadj
  have hvS : v ∈ S := by
    rw [← hS u hu]
    exact hadj
  rw [← hS v hv] at hvS
  exact G.loopless.irrefl v hvS

/-- In any simple graph $G$, $(C, S)$ is a cluster if and only if $2 \le |C|$ and $C$ is the exact
set of all vertices whose open neighborhood in $G$ equals $S$. -/
theorem isCluster_iff_eq_setOf_neighborSet_eq (G : SimpleGraph V) (C S : Set V) :
    IsCluster G C S ↔ 2 ≤ C.ncard ∧ C = {u : V | G.neighborSet u = S} := by
  constructor
  · rintro ⟨_, hcard, hS, hmax⟩
    refine ⟨hcard, Set.Subset.antisymm (fun u hu ↦ hS u hu) ?_⟩
    have hind : G.IsIndepSet {u : V | G.neighborSet u = S} :=
      isIndepSet_of_neighborSet_eq G (fun _ hu ↦ hu)
    exact hmax {u : V | G.neighborSet u = S} hind (fun _ hu ↦ hu) (fun u hu ↦ hS u hu)
  · rintro ⟨hcard, rfl⟩
    refine ⟨isIndepSet_of_neighborSet_eq G (fun _ hu ↦ hu), hcard, fun _ hu ↦ hu, ?_⟩
    intro C' _ hC' _ u hu
    exact hC' u hu

theorem IsCluster.disjoint (G : SimpleGraph V) {C S : Set V} (h : IsCluster G C S) :
    Disjoint C S := by
  rw [Set.disjoint_left]
  intro u hu huS
  have heq := h.2.2.1 u hu
  rw [← heq] at huS
  exact G.loopless.irrefl u huS

/-- Given a graph $G$, a vertex subset $C \subseteq V$, a graph $H$ on vertex type $W$, and an
identification $e : C \simeq W$ (equivalently $W \simeq C$), `clusterInsert G C H e` is the graph
$G(H)$ obtained by adding the edges of $H$ onto $C$ via $e$. -/
def clusterInsert (G : SimpleGraph V) (C : Set V) (H : SimpleGraph W) (e : C ≃ W) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∨ ∃ (hu : u ∈ C) (hv : v ∈ C), H.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩)
  symm := ⟨fun u v h ↦ by
    rcases h with hadj | ⟨hu, hv, hH⟩
    · exact Or.inl hadj.symm
    · exact Or.inr ⟨hv, hu, hH.symm⟩⟩
  loopless := ⟨by
    rintro u (hadj | ⟨hu, _, hH⟩)
    · exact G.loopless.irrefl u hadj
    · exact H.loopless.irrefl (e ⟨u, hu⟩) hH⟩

@[simp]
theorem clusterInsert_adj (G : SimpleGraph V) (C : Set V) (H : SimpleGraph W) (e : C ≃ W)
    (u v : V) :
    (clusterInsert G C H e).Adj u v ↔
      G.Adj u v ∨ ∃ (hu : u ∈ C) (hv : v ∈ C), H.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩) :=
  Iff.rfl

/-- The graph $G(K_{|C|})$ obtained from $G$ by turning the vertex subset $C$ into a clique while
preserving all existing edges of $G$. This coincides with `clusterInsert G C ⊤ e` for every
identification $e : C \simeq \mathrm{Fin}\;|C|$. -/
def clusterInsertClique (G : SimpleGraph V) (C : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v)
  symm := ⟨fun u v h ↦ by
    rcases h with hadj | ⟨hu, hv, hne⟩
    · exact Or.inl hadj.symm
    · exact Or.inr ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨by
    rintro u (hadj | ⟨_, _, hne⟩)
    · exact G.loopless.irrefl u hadj
    · exact hne rfl⟩

@[simp]
theorem clusterInsertClique_adj (G : SimpleGraph V) (C : Set V) (u v : V) :
    (clusterInsertClique G C).Adj u v ↔ G.Adj u v ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v) :=
  Iff.rfl

/-- `clusterInsert G C ⊤ e` agrees identically with `clusterInsertClique G C` for any
identification $e : C \simeq W$. -/
theorem clusterInsert_top_eq_clusterInsertClique (G : SimpleGraph V) (C : Set V) (e : C ≃ W) :
    clusterInsert G C (⊤ : SimpleGraph W) e = clusterInsertClique G C := by
  ext u v
  simp only [clusterInsert_adj, top_adj, ne_eq, e.injective.eq_iff, Subtype.mk.injEq,
    clusterInsertClique_adj]
  tauto

end Clusters

section SpectralPredicates

/-- Non-strict Cauchy interlacing $\lambda_1 \ge \mu_1 \ge \lambda_2 \ge \dots \ge \mu_{n-1} \ge
\lambda_n$ for sequences $\lambda : \mathrm{Fin}\;(m + 1) \to \mathbb{R}$ and
$\mu : \mathrm{Fin}\;m \to \mathbb{R}$. -/
def Interlaces {m : ℕ} (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, lam i.succ ≤ mu i ∧ mu i ≤ lam i.castSucc

@[simp]
theorem interlaces_iff {m : ℕ} (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ) :
    Interlaces lam mu ↔ ∀ i : Fin m, lam i.succ ≤ mu i ∧ mu i ≤ lam i.castSucc :=
  Iff.rfl

/-- Strict Cauchy interlacing $\lambda_1 > \mu_1 > \lambda_2 > \dots > \mu_{n-1} > \lambda_n$. -/
def StrictInterlaces {m : ℕ} (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, lam i.succ < mu i ∧ mu i < lam i.castSucc

@[simp]
theorem strictInterlaces_iff {m : ℕ} (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ) :
    StrictInterlaces lam mu ↔ ∀ i : Fin m, lam i.succ < mu i ∧ mu i < lam i.castSucc :=
  Iff.rfl

theorem StrictInterlaces.interlaces {m : ℕ} {lam : Fin (m + 1) → ℝ} {mu : Fin m → ℝ}
    (h : StrictInterlaces lam mu) : Interlaces lam mu :=
  fun i ↦ ⟨(h i).1.le, (h i).2.le⟩

/-- Solvability of the $\lambda,\mu$-inverse eigenvalue problem on a graph $G$ at vertex $i$:
existence of $M \in \mathcal{S}(G)$ with $\sigma(M) = \{\lambda_1,\dots,\lambda_n\}$ and
$\sigma(M(i)) = \{\mu_1,\dots,\mu_{n-1}\}$. -/
def RealizesLambdaMuIEP {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : V)
    {m : ℕ} (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∃ M ∈ G.symmPattern ℝ,
    symmSpectrum M = (List.ofFn lam : Multiset ℝ) ∧
      symmSpectrum (principalSubmatrix M i) = (List.ofFn mu : Multiset ℝ)

/-- A real symmetric matrix $A$ has the strong spectral property (SSP) if $X = 0$ is the unique
real symmetric matrix satisfying $[A, X] = A X - X A = 0$, $A \circ X = 0$, and $I \circ X = 0$,
where $\circ$ denotes the entrywise (Hadamard) product. -/
def HasStrongSpectralProperty {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ ∀ X : Matrix V V ℝ,
    X.IsSymm → A * X - X * A = 0 → Matrix.hadamard A X = 0 → Matrix.hadamard 1 X = 0 → X = 0

theorem hasStrongSpectralProperty_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    HasStrongSpectralProperty A ↔
      A.IsSymm ∧ ∀ X : Matrix V V ℝ,
        X.IsSymm → A * X - X * A = 0 → Matrix.hadamard A X = 0 → Matrix.hadamard 1 X = 0 → X = 0 :=
  Iff.rfl

/-- Every matrix in $\mathcal{S}(K_V)$ (`(⊤ : SimpleGraph V).symmPattern ℝ`) automatically satisfies
the strong spectral property, because every off-diagonal entry is nonzero. -/
theorem hasStrongSpectralProperty_of_mem_symmPattern_top {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A ∈ (⊤ : SimpleGraph V).symmPattern ℝ) :
    HasStrongSpectralProperty A := by
  rw [SimpleGraph.mem_symmPattern_top_iff] at hA
  refine ⟨hA.1, fun X _ _ hAX hIX ↦ ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag := congr_fun (congr_fun hIX i) i
    simpa [Matrix.hadamard_apply] using hdiag
  · have hoff := congr_fun (congr_fun hAX i) j
    simp only [Matrix.hadamard_apply, Matrix.zero_apply, mul_eq_zero] at hoff
    exact hoff.resolve_left (hA.2 i j hij)

/-- Reindexing a matrix along an equivalence preserves the strong spectral property. -/
theorem HasStrongSpectralProperty.reindex {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {A : Matrix V V ℝ} (hA : HasStrongSpectralProperty A) (e : V ≃ W) :
    HasStrongSpectralProperty (A.reindex e e) := by
  refine ⟨hA.1.submatrix e.symm, fun X hX hcomm hAX hIX ↦ ?_⟩
  let Y : Matrix V V ℝ := X.reindex e.symm e.symm
  have hYsymm : Y.IsSymm := hX.submatrix e
  have hYcomm : A * Y - Y * A = 0 := by
    ext i j
    have h := congr_fun (congr_fun hcomm (e i)) (e j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.zero_apply, Equiv.symm_symm, Y] at h ⊢
    have h1 : (∑ x : W, A (e.symm (e i)) (e.symm x) * X x (e j)) =
        ∑ x : V, A i x * X (e x) (e j) := by
      rw [← e.sum_comp]
      simp
    have h2 : (∑ x : W, X (e i) x * A (e.symm x) (e.symm (e j))) =
        ∑ x : V, X (e i) (e x) * A x j := by
      rw [← e.sum_comp]
      simp
    rw [h1, h2] at h
    exact h
  have hAY : Matrix.hadamard A Y = 0 := by
    ext i j
    have h := congr_fun (congr_fun hAX (e i)) (e j)
    simpa [Matrix.hadamard_apply, Y] using h
  have hIY : Matrix.hadamard 1 Y = 0 := by
    ext i j
    have h := congr_fun (congr_fun hIX (e i)) (e j)
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.hadamard_apply, Y] using h
    · simp [Matrix.hadamard_apply, hij]
  have hY0 : Y = 0 := hA.2 Y hYsymm hYcomm hAY hIY
  ext i j
  have h := congr_fun (congr_fun hY0 (e.symm i)) (e.symm j)
  simpa [Y] using h

/-- A real $n \times n$ matrix $J$ is a Jacobi matrix if it is symmetric, tridiagonal, and has
strictly positive superdiagonal and subdiagonal entries (`J i (i + 1) > 0`). -/
def IsJacobiMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  J.IsSymm ∧
    (∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - j) → J i j = 0) ∧
    ∀ i : Fin n, (h : i.1 + 1 < n) → 0 < J i ⟨i.1 + 1, h⟩

/-- Every Jacobi matrix of order $n$ belongs to $\mathcal{S}(P_n)$. -/
theorem IsJacobiMatrix.mem_symmPattern_pathGraph {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsJacobiMatrix J) :
    J ∈ (SimpleGraph.pathGraph n).symmPattern ℝ := by
  rw [(SimpleGraph.pathGraph n).mem_symmPattern_iff]
  refine ⟨hJ.1, fun i j hij ↦ ?_⟩
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · intro hne
    have hle : Int.natAbs ((i : ℤ) - j) ≤ 1 := by
      by_contra hgt
      exact hne (hJ.2.1 i j (Nat.lt_of_not_ge hgt))
    have hpos : 0 < Int.natAbs ((i : ℤ) - j) := by
      have : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij))
      exact Int.natAbs_pos.mpr this
    omega
  · intro hadj
    rcases hadj with h1 | h2
    · have hi : i.1 + 1 < n := by
        rw [h1]
        exact j.2
      have hjeq : j = ⟨i.1 + 1, hi⟩ := Fin.ext h1.symm
      rw [hjeq]
      exact (hJ.2.2 i hi).ne'
    · have hj : j.1 + 1 < n := by
        rw [h2]
        exact i.2
      have hieq : i = ⟨j.1 + 1, hj⟩ := Fin.ext h2.symm
      have hsymm : J i j = J j i := hJ.1.apply j i
      rw [hsymm, hieq]
      exact (hJ.2.2 j hj).ne'

/-- A real $n \times n$ matrix ($n \ge 3$) is a periodic Jacobi matrix if it is symmetric, has
strictly positive consecutive off-diagonal entries AND strictly positive corner entry
$J_{0, n-1} > 0$, and vanishes on all other off-diagonal positions. -/
def IsPeriodicJacobiMatrix {n : ℕ} (hn : 3 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  J.IsSymm ∧
    (∀ i : Fin n, (h : i.1 + 1 < n) → 0 < J i ⟨i.1 + 1, h⟩) ∧
    0 < J ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ∧
    ∀ i j : Fin n, i ≠ j →
      Int.natAbs ((i : ℤ) - j) ≠ 1 → Int.natAbs ((i : ℤ) - j) ≠ n - 1 → J i j = 0

/-- A square matrix $A$ belongs to the constant row-sum class $\mathcal{CS}_\lambda$ if the
all-ones vector $\mathbf{e} = (1,\dots,1)^T$ satisfies $A \mathbf{e} = \lambda \mathbf{e}$. -/
def HasConstRowSum {V R : Type*} [Fintype V] [Semiring R] (A : Matrix V V R) (lam : R) : Prop :=
  A *ᵥ (fun _ ↦ 1) = fun _ ↦ lam

@[simp]
theorem hasConstRowSum_iff {V R : Type*} [Fintype V] [Semiring R] (A : Matrix V V R) (lam : R) :
    HasConstRowSum A lam ↔ A *ᵥ (fun _ ↦ 1) = fun _ ↦ lam :=
  Iff.rfl

end SpectralPredicates

section GraphFamilies

/-- The $(k, p)$-lollipop graph $L_{k,p}$ on `Fin k ⊕ Fin p`, obtained from a complete graph $K_k$
on the left summand and a path graph $P_p$ on the right summand by adding an edge (when $k \ge 1$
and $p \ge 1$) between the last vertex `k - 1` of $K_k$ and the first vertex `0` of $P_p$. -/
def lollipopGraph (k p : ℕ) : SimpleGraph (Fin k ⊕ Fin p) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => (SimpleGraph.pathGraph p).Adj i j
    | .inl i, .inr j => i.1 + 1 = k ∧ j.1 = 0
    | .inr i, .inl j => j.1 + 1 = k ∧ i.1 = 0
  symm := ⟨fun x y h ↦ by
    rcases x with i | i
    · rcases y with j | j
      · exact h.symm
      · exact h
    · rcases y with j | j
      · exact h
      · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i)
    · simp
    · exact (SimpleGraph.pathGraph p).loopless.irrefl i⟩

@[simp]
theorem lollipopGraph_adj_inl_inl {k p : ℕ} (i j : Fin k) :
    (lollipopGraph k p).Adj (.inl i) (.inl j) ↔ i ≠ j :=
  Iff.rfl

@[simp]
theorem lollipopGraph_adj_inr_inr {k p : ℕ} (i j : Fin p) :
    (lollipopGraph k p).Adj (.inr i) (.inr j) ↔ (SimpleGraph.pathGraph p).Adj i j :=
  Iff.rfl

@[simp]
theorem lollipopGraph_adj_inl_inr {k p : ℕ} (i : Fin k) (j : Fin p) :
    (lollipopGraph k p).Adj (.inl i) (.inr j) ↔ i.1 + 1 = k ∧ j.1 = 0 :=
  Iff.rfl

@[simp]
theorem lollipopGraph_adj_inr_inl {k p : ℕ} (i : Fin p) (j : Fin k) :
    (lollipopGraph k p).Adj (.inr i) (.inl j) ↔ j.1 + 1 = k ∧ i.1 = 0 :=
  Iff.rfl

/-- The vertex-sum $G \oplus_{v_0 \sim w_0} H$ of two graphs $G$ (at $v_0 \in V$) and $H$ (at
$w_0 \in W$), realized on $V \oplus \{w : W // w \ne w_0\}$ by identifying $w_0$ with $v_0$. -/
def vertexSum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (w₀ : W) :
    SimpleGraph (V ⊕ {w : W // w ≠ w₀}) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u.1 v.1
    | .inl u, .inr w => u = v₀ ∧ H.Adj w₀ w.1
    | .inr w, .inl u => u = v₀ ∧ H.Adj w₀ w.1
  symm := ⟨fun x y h ↦ by
    rcases x with u | u
    · rcases y with v | v
      · exact h.symm
      · exact h
    · rcases y with v | v
      · exact h
      · exact h.symm⟩
  loopless := ⟨by
    rintro (u | w)
    · exact G.loopless.irrefl u
    · exact H.loopless.irrefl w.1⟩

/-- The generalized barbell graph $B_{k_1, p, k_2} = K_{k_1} \oplus_v P_{p+2} \oplus_w K_{k_2}$ on
$k_1 + p + k_2$ vertices (`Fin k₁ ⊕ Fin p ⊕ Fin k₂`), where vertex `k₁ - 1` of $K_{k_1}$ is $v$,
the $p$ interior vertices of $P_{p+2}$ are `Fin p`, and vertex `0` of $K_{k_2}$ is $w$:
* if $p = 0$, $P_2$ connects $v$ (`inl (k₁ - 1)`) directly to $w$ (`inr (inr 0)`);
* if $p \ge 1$, $v$ connects to `inr (inl 0)`, `Fin p` carries `pathGraph p`, and `inr (inl (p-1))`
  connects to $w$ (`inr (inr 0)`). -/
def genBarbellGraph (k₁ p k₂ : ℕ) : SimpleGraph (Fin k₁ ⊕ Fin p ⊕ Fin k₂) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr (.inl i), .inr (.inl j) => (SimpleGraph.pathGraph p).Adj i j
    | .inr (.inr i), .inr (.inr j) => i ≠ j
    | .inl i, .inr (.inl j) => i.1 + 1 = k₁ ∧ j.1 = 0
    | .inr (.inl j), .inl i => i.1 + 1 = k₁ ∧ j.1 = 0
    | .inr (.inl i), .inr (.inr j) => i.1 + 1 = p ∧ j.1 = 0
    | .inr (.inr j), .inr (.inl i) => i.1 + 1 = p ∧ j.1 = 0
    | .inl i, .inr (.inr j) => p = 0 ∧ i.1 + 1 = k₁ ∧ j.1 = 0
    | .inr (.inr j), .inl i => p = 0 ∧ i.1 + 1 = k₁ ∧ j.1 = 0
  symm := ⟨fun x y h ↦ by
    rcases x with i | (i | i)
    · rcases y with j | (j | j)
      · exact h.symm
      · exact h
      · exact h
    · rcases y with j | (j | j)
      · exact h
      · exact h.symm
      · exact h
    · rcases y with j | (j | j)
      · exact h
      · exact h
      · exact h.symm⟩
  loopless := ⟨by
    rintro (i | (i | i))
    · simp
    · exact (SimpleGraph.pathGraph p).loopless.irrefl i
    · simp⟩

/-- The graph family $\mathcal{G}(i) = K_i \vee (K_j \cup K_{n - i - j})$ defined on
`Fin j ⊕ Fin i ⊕ Fin (n - i - j)` following the vertex ordering $(K_j, K_i, K_{n - i - j})$,
isomorphic to
`(⊤ : SimpleGraph (Fin i)).join ((⊤ : SimpleGraph (Fin j)) ⊕g (⊤ : SimpleGraph (Fin (n-i-j))))`. -/
def joinCliqueUnionGraph (n j i : ℕ) : SimpleGraph (Fin j ⊕ Fin i ⊕ Fin (n - i - j)) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => u ≠ v
    | .inr (.inl u), .inr (.inl v) => u ≠ v
    | .inr (.inr u), .inr (.inr v) => u ≠ v
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | .inl _, .inr (.inr _) => False
    | .inr (.inr _), .inl _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | (u | u)
    · rcases y with v | (v | v)
      · exact h.symm
      · exact h
      · exact h
    · rcases y with v | (v | v)
      · exact h
      · exact h.symm
      · exact h
    · rcases y with v | (v | v)
      · exact h
      · exact h
      · exact h.symm⟩
  loopless := ⟨by
    rintro (u | (u | u))
    · simp
    · simp
    · simp⟩

theorem joinCliqueUnionGraph_adj (n j i : ℕ)
    (x y : Fin j ⊕ Fin i ⊕ Fin (n - i - j)) :
    (joinCliqueUnionGraph n j i).Adj x y ↔
      match x, y with
      | .inl u, .inl v => u ≠ v
      | .inr (.inl u), .inr (.inl v) => u ≠ v
      | .inr (.inr u), .inr (.inr v) => u ≠ v
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | .inl _, .inr (.inr _) => False
      | .inr (.inr _), .inl _ => False :=
  Iff.rfl

/-- Canonical graph isomorphism between `joinCliqueUnionGraph n j i` and the `SimpleGraph.join` of
$K_i$ with the disjoint union $K_j \oplus_g K_{n - i - j}$. -/
def joinCliqueUnionGraphIso (n j i : ℕ) :
    joinCliqueUnionGraph n j i ≃g
      (⊤ : SimpleGraph (Fin i)).join
        ((⊤ : SimpleGraph (Fin j)) ⊕g (⊤ : SimpleGraph (Fin (n - i - j)))) where
  toFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inr u)
  invFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inr u)
  left_inv x := by
    rcases x with u | (u | u)
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with u | (u | u)
    · rfl
    · rfl
    · rfl
  map_rel_iff' {x y} := by
    rcases x with u | (u | u)
    · rcases y with v | (v | v)
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
    · rcases y with v | (v | v)
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
    · rcases y with v | (v | v)
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]
      · simp [joinCliqueUnionGraph, SimpleGraph.join_adj]

end GraphFamilies

end Papers.arxiv_2303_09739

end

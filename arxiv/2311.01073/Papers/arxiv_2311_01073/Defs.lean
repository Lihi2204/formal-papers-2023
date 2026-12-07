module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, Milos Dakovic, Ali
   Bagheri Bardi, Milos Brajovic, Isidora Stankovic, "Fourier Analysis of Signals on Directed
   Acyclic Graphs (DAG) Using Graph Zero-Padding", arXiv:2311.01073 (v3),
   https://arxiv.org/abs/2311.01073. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions for Graph Zero-Padding on Directed Acyclic Graphs

Core definitions and equational API for polynomial graph filters, Graph Fourier Transform (GFT)
and inverse GFT (IGFT), unilaterally connected DAGs, canonical Hamiltonian-ordered DAGs,
eigenvalue total variation, connected DAG zero-padding, and general DAG subdivision zero-padding.

## Main declarations

- `Papers.arxiv_2311_01073.graphSystemOutput`: polynomial graph shift filter output (Eq. 2).
- `Papers.arxiv_2311_01073.gft`, `Papers.arxiv_2311_01073.igft`,
  `Papers.arxiv_2311_01073.spectralFilter`: diagonalized Graph Fourier Transform and spectral
  filtering (Eqs. 3–5).
- `Papers.arxiv_2311_01073.IsConnectedDAG`, `Papers.arxiv_2311_01073.IsCanonicalConnectedDAG`:
  unilaterally connected DAGs and Hamiltonian-ordered connected DAGs on `Fin N` (Section 3).
- `Papers.arxiv_2311_01073.pathDigraph`, `Papers.arxiv_2311_01073.cycleDigraph`:
  directed path and cycle domains for classical discrete-time signals (Section 4).
- `Papers.arxiv_2311_01073.totalVariationEigenvalue`: eigenvalue total variation $E_{TV}$
  (Section 4).
- `Papers.arxiv_2311_01073.connectedZeroPadBlocks`,
  `Papers.arxiv_2311_01073.zeroPadConnectedDigraph`, `Papers.arxiv_2311_01073.zeroPadSignal`:
  block zero-padded adjacency matrix $\mathbf{A}_{ZP}$ and zero-padded signal $\mathbf{x}_{ZP}$
  for connected DAGs (Section 5, Eq. 8).
- `Papers.arxiv_2311_01073.generalZeroPadDigraph`: zero-padded digraph replacing $K$ added
  connecting edges and the sink-to-source return edge by paths of $M$ added vertices (Section 6).
-/

public section

namespace Papers.arxiv_2311_01073

open Matrix Finset

section GraphSignalProcessing

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Output of a polynomial linear shift-invariant graph filter of order `S` with impulse response
coefficients `h : Fin (S + 1) → R` and shift matrix `T` applied to signal `x : V → R`:
`y = ∑ s : Fin (S + 1), h s • (T ^ (s : ℕ) *ᵥ x)`. -/
def graphSystemOutput [Semiring R] (T : Matrix V V R) (S : ℕ) (h : Fin (S + 1) → R)
    (x : V → R) : V → R :=
  ∑ s : Fin (S + 1), h s • ((T ^ (s : ℕ)) *ᵥ x)

lemma graphSystemOutput_def [Semiring R] (T : Matrix V V R) (S : ℕ) (h : Fin (S + 1) → R)
    (x : V → R) :
    graphSystemOutput T S h x = ∑ s : Fin (S + 1), h s • ((T ^ (s : ℕ)) *ᵥ x) := by
  rfl

@[simp]
theorem graphSystemOutput_apply [Semiring R] (T : Matrix V V R) (S : ℕ) (h : Fin (S + 1) → R)
    (x : V → R) (v : V) :
    graphSystemOutput T S h x v = ∑ s : Fin (S + 1), h s * ((T ^ (s : ℕ)) *ᵥ x) v := by
  simp [graphSystemOutput_def]

/-- Graph Fourier Transform (GFT) `X = V⁻¹ *ᵥ x` with respect to an invertible eigenvector
matrix `V_eig : (Matrix V V R)ˣ`. -/
def gft [CommRing R] (V_eig : (Matrix V V R)ˣ) (x : V → R) : V → R :=
  (↑V_eig⁻¹ : Matrix V V R) *ᵥ x

lemma gft_def [CommRing R] (V_eig : (Matrix V V R)ˣ) (x : V → R) :
    gft V_eig x = (↑V_eig⁻¹ : Matrix V V R) *ᵥ x := by
  rfl

@[simp]
theorem gft_apply [CommRing R] (V_eig : (Matrix V V R)ˣ) (x : V → R) (k : V) :
    gft V_eig x k = ((↑V_eig⁻¹ : Matrix V V R) *ᵥ x) k := by
  rfl

/-- Inverse Graph Fourier Transform (IGFT) `x = V *ᵥ X` with respect to an invertible eigenvector
matrix `V_eig : (Matrix V V R)ˣ`. -/
def igft [CommRing R] (V_eig : (Matrix V V R)ˣ) (X : V → R) : V → R :=
  (V_eig : Matrix V V R) *ᵥ X

lemma igft_def [CommRing R] (V_eig : (Matrix V V R)ˣ) (X : V → R) :
    igft V_eig X = (V_eig : Matrix V V R) *ᵥ X := by
  rfl

@[simp]
theorem igft_apply [CommRing R] (V_eig : (Matrix V V R)ˣ) (X : V → R) (v : V) :
    igft V_eig X v = ((V_eig : Matrix V V R) *ᵥ X) v := by
  rfl

/-- Spectral transfer-function multiplication `H(Λ) *ᵥ X` for eigenvalues `lam : V → R` and
filter coefficients `h : Fin (S + 1) → R`. -/
def spectralFilter [CommRing R] (lam : V → R) (S : ℕ) (h : Fin (S + 1) → R)
    (X : V → R) : V → R :=
  Matrix.diagonal (fun k ↦ ∑ s : Fin (S + 1), h s * lam k ^ (s : ℕ)) *ᵥ X

lemma spectralFilter_def [CommRing R] (lam : V → R) (S : ℕ) (h : Fin (S + 1) → R)
    (X : V → R) :
    spectralFilter lam S h X =
      Matrix.diagonal (fun k ↦ ∑ s : Fin (S + 1), h s * lam k ^ (s : ℕ)) *ᵥ X := by
  rfl

@[simp]
theorem spectralFilter_apply [CommRing R] (lam : V → R) (S : ℕ) (h : Fin (S + 1) → R)
    (X : V → R) (k : V) :
    spectralFilter lam S h X k = (∑ s : Fin (S + 1), h s * lam k ^ (s : ℕ)) * X k := by
  simp [spectralFilter_def, Matrix.mulVec_diagonal]

end GraphSignalProcessing

section DAGDefinitions

/-- A directed graph `D` is a *connected DAG* (unilaterally connected acyclic digraph) if `D` is
acyclic and for every pair of vertices `u, v`, there exists a directed path from `u` to `v` or
from `v` to `u`. -/
def IsConnectedDAG {V : Type*} (D : Digraph V) : Prop :=
  D.IsAcyclic ∧ ∀ u v : V, Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u

lemma isConnectedDAG_def {V : Type*} (D : Digraph V) :
    IsConnectedDAG D =
      (D.IsAcyclic ∧
        ∀ u v : V, Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u) := by
  rfl

@[simp]
theorem isConnectedDAG_iff {V : Type*} {D : Digraph V} :
    IsConnectedDAG D ↔
      D.IsAcyclic ∧
        ∀ u v : V, Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u := by
  rfl

/-- A digraph on `Fin N` is a *canonical connected DAG* if it is acyclic and contains the
standard Hamiltonian path `0 → 1 → ⋯ → N - 1`. -/
def IsCanonicalConnectedDAG {N : ℕ} (D : Digraph (Fin N)) : Prop :=
  D.IsAcyclic ∧ ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩

lemma isCanonicalConnectedDAG_def {N : ℕ} (D : Digraph (Fin N)) :
    IsCanonicalConnectedDAG D =
      (D.IsAcyclic ∧
        ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) := by
  rfl

@[simp]
theorem isCanonicalConnectedDAG_iff {N : ℕ} {D : Digraph (Fin N)} :
    IsCanonicalConnectedDAG D ↔
      D.IsAcyclic ∧
        ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
  rfl

/-- Directed path digraph `0 → 1 → ⋯ → N - 1` on `Fin N`. -/
def pathDigraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := i.1 + 1 = j.1

lemma pathDigraph_def (N : ℕ) :
    pathDigraph N = ⟨fun i j : Fin N ↦ i.1 + 1 = j.1⟩ := by
  rfl

@[simp]
theorem pathDigraph_adj (N : ℕ) (i j : Fin N) :
    (pathDigraph N).Adj i j ↔ i.1 + 1 = j.1 := by
  rfl

/-- Directed cycle digraph `0 → 1 → ⋯ → N - 1 → 0` on `Fin N`. -/
def cycleDigraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := (i.1 + 1) % N = j.1

lemma cycleDigraph_def (N : ℕ) :
    cycleDigraph N = ⟨fun i j : Fin N ↦ (i.1 + 1) % N = j.1⟩ := by
  rfl

@[simp]
theorem cycleDigraph_adj (N : ℕ) (i j : Fin N) :
    (cycleDigraph N).Adj i j ↔ (i.1 + 1) % N = j.1 := by
  rfl

/-- Eigenvalue total variation `E_{TV}(k) = ‖1 - λ_k / max_m ‖λ_m‖‖` measuring oscillation speed
of GFT eigenvectors. -/
noncomputable def totalVariationEigenvalue {V : Type*} [Fintype V] [Nonempty V]
    (lam : V → ℂ) (k : V) : ℝ :=
  ‖(1 : ℂ) - lam k / ((Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖lam m‖ : ℝ) : ℂ)‖

lemma totalVariationEigenvalue_def {V : Type*} [Fintype V] [Nonempty V]
    (lam : V → ℂ) (k : V) :
    totalVariationEigenvalue lam k =
      ‖(1 : ℂ) - lam k / ((Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖lam m‖ : ℝ) : ℂ)‖ := by
  rfl

end DAGDefinitions

section ZeroPaddingDefinitions

/-- Zero-padding a signal `x : Fin N → R` with `M` zeros on the auxiliary vertices `Fin M`. -/
def zeroPadSignal {N : ℕ} {R : Type*} [Zero R] (M : ℕ) (x : Fin N → R) :
    Fin N ⊕ Fin M → R :=
  Sum.elim x 0

lemma zeroPadSignal_def {N : ℕ} {R : Type*} [Zero R] (M : ℕ) (x : Fin N → R) :
    zeroPadSignal M x = Sum.elim x 0 := by
  rfl

@[simp]
theorem zeroPadSignal_inl {N : ℕ} {R : Type*} [Zero R] (M : ℕ) (x : Fin N → R) (i : Fin N) :
    zeroPadSignal M x (Sum.inl i) = x i := by
  rfl

@[simp]
theorem zeroPadSignal_inr {N : ℕ} {R : Type*} [Zero R] (M : ℕ) (x : Fin N → R) (j : Fin M) :
    zeroPadSignal M x (Sum.inr j) = 0 := by
  rfl

/-- Upper-right coupling block `C : Matrix (Fin N) (Fin M) R` with `1` in the lower-left entry
`(N - 1, 0)` (connecting the DAG sink to the first padded vertex) and `0` elsewhere. -/
def zeroPadRightBlock (N M : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin N) (Fin M) R :=
  Matrix.of fun (i : Fin N) (j : Fin M) ↦ if i.1 + 1 = N ∧ j.1 = 0 then 1 else 0

lemma zeroPadRightBlock_def (N M : ℕ) (R : Type*) [Zero R] [One R] :
    zeroPadRightBlock N M R =
      Matrix.of fun (i : Fin N) (j : Fin M) ↦ if i.1 + 1 = N ∧ j.1 = 0 then 1 else 0 := by
  rfl

@[simp]
theorem zeroPadRightBlock_apply (N M : ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin N) (j : Fin M) :
    zeroPadRightBlock N M R i j = if i.1 + 1 = N ∧ j.1 = 0 then 1 else 0 := by
  rfl

/-- Lower-left coupling block `D : Matrix (Fin M) (Fin N) R` with `1` in the lower-left entry
`(M - 1, 0)` (connecting the last padded vertex to the DAG source) and `0` elsewhere. -/
def zeroPadLeftBlock (N M : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin M) (Fin N) R :=
  Matrix.of fun (i : Fin M) (j : Fin N) ↦ if i.1 + 1 = M ∧ j.1 = 0 then 1 else 0

lemma zeroPadLeftBlock_def (N M : ℕ) (R : Type*) [Zero R] [One R] :
    zeroPadLeftBlock N M R =
      Matrix.of fun (i : Fin M) (j : Fin N) ↦ if i.1 + 1 = M ∧ j.1 = 0 then 1 else 0 := by
  rfl

@[simp]
theorem zeroPadLeftBlock_apply (N M : ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin M) (j : Fin N) :
    zeroPadLeftBlock N M R i j = if i.1 + 1 = M ∧ j.1 = 0 then 1 else 0 := by
  rfl

/-- Super-diagonal Jordan shift block `J : Matrix (Fin M) (Fin M) R` with `1` on `(r, r + 1)`
and `0` elsewhere. -/
def zeroPadShiftBlock (M : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun (i : Fin M) (j : Fin M) ↦ if i.1 + 1 = j.1 then 1 else 0

lemma zeroPadShiftBlock_def (M : ℕ) (R : Type*) [Zero R] [One R] :
    zeroPadShiftBlock M R =
      Matrix.of fun (i : Fin M) (j : Fin M) ↦ if i.1 + 1 = j.1 then 1 else 0 := by
  rfl

@[simp]
theorem zeroPadShiftBlock_apply (M : ℕ) (R : Type*) [Zero R] [One R]
    (i j : Fin M) :
    zeroPadShiftBlock M R i j = if i.1 + 1 = j.1 then 1 else 0 := by
  rfl

/-- Block zero-padded adjacency matrix `A_{ZP} = [[A, C], [D, J]]` for a connected DAG adjacency
matrix `A : Matrix (Fin N) (Fin N) R` with `M` added return-path vertices (Eq. 8). -/
def connectedZeroPadBlocks {N : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin N) (Fin N) R) (M : ℕ) :
    Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) R :=
  Matrix.fromBlocks A (zeroPadRightBlock N M R)
    (zeroPadLeftBlock N M R) (zeroPadShiftBlock M R)

lemma connectedZeroPadBlocks_def {N : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin N) (Fin N) R) (M : ℕ) :
    connectedZeroPadBlocks A M =
      Matrix.fromBlocks A (zeroPadRightBlock N M R)
        (zeroPadLeftBlock N M R) (zeroPadShiftBlock M R) := by
  rfl

@[simp]
theorem connectedZeroPadBlocks_inl_inl {N : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin N) (Fin N) R) (M : ℕ) (i j : Fin N) :
    connectedZeroPadBlocks A M (Sum.inl i) (Sum.inl j) = A i j := by
  rfl

@[simp]
theorem connectedZeroPadBlocks_inl_inr {N : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin N) (Fin N) R) (M : ℕ) (i : Fin N) (j : Fin M) :
    connectedZeroPadBlocks A M (Sum.inl i) (Sum.inr j) =
      if i.1 + 1 = N ∧ j.1 = 0 then 1 else 0 := by
  rfl

@[simp]
theorem connectedZeroPadBlocks_inr_inl {N : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin N) (Fin N) R) (M : ℕ) (i : Fin M) (j : Fin N) :
    connectedZeroPadBlocks A M (Sum.inr i) (Sum.inl j) =
      if i.1 + 1 = M ∧ j.1 = 0 then 1 else 0 := by
  rfl

@[simp]
theorem connectedZeroPadBlocks_inr_inr {N : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin N) (Fin N) R) (M : ℕ) (i j : Fin M) :
    connectedZeroPadBlocks A M (Sum.inr i) (Sum.inr j) =
      if i.1 + 1 = j.1 then 1 else 0 := by
  rfl

/-- Sink-to-source perturbation matrix adding the return edge `(N - 1, 0)` without auxiliary
vertices (`M = 0`). -/
def sinkToSourceMatrix {N : ℕ} {R : Type*} [One R]
    (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun (i : Fin N) (j : Fin N) ↦ if i.1 + 1 = N ∧ j.1 = 0 then 1 else A i j

lemma sinkToSourceMatrix_def {N : ℕ} {R : Type*} [One R]
    (A : Matrix (Fin N) (Fin N) R) :
    sinkToSourceMatrix A =
      Matrix.of fun (i : Fin N) (j : Fin N) ↦ if i.1 + 1 = N ∧ j.1 = 0 then 1 else A i j := by
  rfl

@[simp]
theorem sinkToSourceMatrix_apply {N : ℕ} {R : Type*} [One R]
    (A : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    sinkToSourceMatrix A i j = if i.1 + 1 = N ∧ j.1 = 0 then 1 else A i j := by
  rfl

/-- Zero-padded connected digraph obtained by attaching a directed path of `M` auxiliary vertices
from the sink `N - 1` back to the source `0`. -/
def zeroPadConnectedDigraph {N : ℕ} (D : Digraph (Fin N)) (M : ℕ) :
    Digraph (Fin N ⊕ Fin M) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => D.Adj i j
    | Sum.inl i, Sum.inr j => i.1 + 1 = N ∧ j.1 = 0
    | Sum.inr i, Sum.inl j => i.1 + 1 = M ∧ j.1 = 0
    | Sum.inr i, Sum.inr j => i.1 + 1 = j.1

@[simp]
theorem zeroPadConnectedDigraph_adj_inl_inl {N : ℕ} (D : Digraph (Fin N)) (M : ℕ)
    (i j : Fin N) :
    (zeroPadConnectedDigraph D M).Adj (Sum.inl i) (Sum.inl j) ↔ D.Adj i j := by
  rfl

@[simp]
theorem zeroPadConnectedDigraph_adj_inl_inr {N : ℕ} (D : Digraph (Fin N)) (M : ℕ)
    (i : Fin N) (j : Fin M) :
    (zeroPadConnectedDigraph D M).Adj (Sum.inl i) (Sum.inr j) ↔ i.1 + 1 = N ∧ j.1 = 0 := by
  rfl

@[simp]
theorem zeroPadConnectedDigraph_adj_inr_inl {N : ℕ} (D : Digraph (Fin N)) (M : ℕ)
    (i : Fin M) (j : Fin N) :
    (zeroPadConnectedDigraph D M).Adj (Sum.inr i) (Sum.inl j) ↔ i.1 + 1 = M ∧ j.1 = 0 := by
  rfl

@[simp]
theorem zeroPadConnectedDigraph_adj_inr_inr {N : ℕ} (D : Digraph (Fin N)) (M : ℕ)
    (i j : Fin M) :
    (zeroPadConnectedDigraph D M).Adj (Sum.inr i) (Sum.inr j) ↔ i.1 + 1 = j.1 := by
  rfl

/-- Block decomposition Eq. (8): `(zeroPadConnectedDigraph D M).adjMatrix R` equals
`connectedZeroPadBlocks (D.adjMatrix R) M`. -/
@[simp]
theorem adjMatrix_zeroPadConnectedDigraph {N M : ℕ} {R : Type*} [Zero R] [One R]
    (D : Digraph (Fin N)) :
    (zeroPadConnectedDigraph D M).adjMatrix R = connectedZeroPadBlocks (D.adjMatrix R) M := by
  classical
  ext u v
  rcases u with i | i <;> rcases v with j | j <;> simp [Digraph.adjMatrix_apply]

/-- General DAG zero-padding digraph on `N + (K + 1) * M` vertices: keeps all original edges of
`D`, replaces each of the `K` added connecting edges `addedEdges r = (u, v)` by a directed path
of `M` vertices `u → (r, 0) → ⋯ → (r, M - 1) → v`, and adds a return path of `M` vertices
`(N - 1) → (last, 0) → ⋯ → (last, M - 1) → 0` (when `M = 0`, adds the direct edges). -/
def generalZeroPadDigraph {N : ℕ} (D : Digraph (Fin N)) (K : ℕ)
    (addedEdges : Fin K → Fin N × Fin N) (M : ℕ) :
    Digraph (Fin N ⊕ (Fin (K + 1) × Fin M)) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v =>
        D.Adj u v ∨
          (M = 0 ∧ ((∃ r : Fin K, addedEdges r = (u, v)) ∨ (u.1 + 1 = N ∧ v.1 = 0)))
    | Sum.inl u, Sum.inr (r, j) =>
        j.1 = 0 ∧
          ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).1 = u) ∨
            (r = Fin.last K ∧ u.1 + 1 = N))
    | Sum.inr (r, i), Sum.inl v =>
        i.1 + 1 = M ∧
          ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).2 = v) ∨
            (r = Fin.last K ∧ v.1 = 0))
    | Sum.inr (r₁, i), Sum.inr (r₂, j) =>
        r₁ = r₂ ∧ i.1 + 1 = j.1

@[simp]
theorem generalZeroPadDigraph_adj_inl_inl {N : ℕ} (D : Digraph (Fin N)) (K : ℕ)
    (addedEdges : Fin K → Fin N × Fin N) (M : ℕ) (u v : Fin N) :
    (generalZeroPadDigraph D K addedEdges M).Adj (Sum.inl u) (Sum.inl v) ↔
      D.Adj u v ∨
        (M = 0 ∧ ((∃ r : Fin K, addedEdges r = (u, v)) ∨ (u.1 + 1 = N ∧ v.1 = 0))) := by
  rfl

@[simp]
theorem generalZeroPadDigraph_adj_inl_inr {N : ℕ} (D : Digraph (Fin N)) (K : ℕ)
    (addedEdges : Fin K → Fin N × Fin N) (M : ℕ) (u : Fin N) (r : Fin (K + 1)) (j : Fin M) :
    (generalZeroPadDigraph D K addedEdges M).Adj (Sum.inl u) (Sum.inr (r, j)) ↔
      j.1 = 0 ∧
        ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).1 = u) ∨
          (r = Fin.last K ∧ u.1 + 1 = N)) := by
  rfl

@[simp]
theorem generalZeroPadDigraph_adj_inr_inl {N : ℕ} (D : Digraph (Fin N)) (K : ℕ)
    (addedEdges : Fin K → Fin N × Fin N) (M : ℕ) (r : Fin (K + 1)) (i : Fin M) (v : Fin N) :
    (generalZeroPadDigraph D K addedEdges M).Adj (Sum.inr (r, i)) (Sum.inl v) ↔
      i.1 + 1 = M ∧
        ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).2 = v) ∨
          (r = Fin.last K ∧ v.1 = 0)) := by
  rfl

@[simp]
theorem generalZeroPadDigraph_adj_inr_inr {N : ℕ} (D : Digraph (Fin N)) (K : ℕ)
    (addedEdges : Fin K → Fin N × Fin N) (M : ℕ) (r₁ r₂ : Fin (K + 1)) (i j : Fin M) :
    (generalZeroPadDigraph D K addedEdges M).Adj (Sum.inr (r₁, i)) (Sum.inr (r₂, j)) ↔
      r₁ = r₂ ∧ i.1 + 1 = j.1 := by
  rfl

end ZeroPaddingDefinitions

end Papers.arxiv_2311_01073

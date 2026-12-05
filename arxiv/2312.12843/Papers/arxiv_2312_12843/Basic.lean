module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "On spectrum
   of corona product of duplication signed graph and its application", arXiv:2312.12843,
   https://arxiv.org/abs/2312.12843. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Signed Graph Spectra, Harary's Theorem, Duplication Signed Graphs, and Corona Products

Foundational signed-graph spectral machinery from Sonar and Srivastava (`arXiv:2312.12843`):
- Signed matrices (`signedAdjMatrix`, `signedLapMatrix`, `signedSignlessLapMatrix`), switching
  conjugation (`switchDiagMatrix`), `signedDegree`, `IsNetRegular`, `IsCoRegular`, and
  `AreACospectral`/`AreLCospectral`/`AreQCospectral`.
- Markings (`canonicalMarking`, `muSignature`, `canonicalMuSignature`), balance of $\mu$-signed
  graphs, and Harary's theorem (`isBalanced_iff_exists_marking`,
  `isBalanced_iff_exists_eq_muSignature`, `isBalanced_iff_isSwitchingEquiv_allPositive`).
- Block symmetric determinants/spectra (`det_fromBlocks_symm_offdiag`,
  `charpoly_fromBlocks_symm_offdiag`, `roots_charpoly_fromBlocks_symm_offdiag`).
- Duplication signed graphs (`duplicationGraph`, `duplicationSignature`,
  `canonicalDuplicationSignature`) and corona products (`dupAddVertexCoronaGraph`,
  `dupAddVertexCoronaSig`, `dupVertexCoronaGraph`, `dupVertexCoronaSig`,
  `dupAddVertexCoronaGraph_iso`).
-/

@[expose] public section

open Finset SimpleGraph
open scoped Matrix Polynomial

namespace Papers.arxiv_2312_12843

/-! ### 1. Signed Graph Matrices, Switching Conjugation, Regularity, and Spectra -/

section SignedMatrices
variable {V : Type*}

/-- The signed adjacency matrix `A(G, σ)` over a ring `R`. -/
def signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.of fun u v ↦ if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0
theorem signedAdjMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : signedAdjMatrix G σ R =
      Matrix.of fun u v ↦ if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0 := rfl
@[simp, grind =] theorem signedAdjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (u v : V) :
    signedAdjMatrix G σ R u v = if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0 := rfl
theorem signedAdjMatrix_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] {u v : V} (h : G.Adj u v) :
    signedAdjMatrix G σ R u v = ((σ.get u v h : ℤ) : R) := by simp [h]
theorem signedAdjMatrix_apply_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] {u v : V} (h : ¬ G.Adj u v) :
    signedAdjMatrix G σ R u v = 0 := by simp [h]
@[simp] theorem signedAdjMatrix_allPositive (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Ring R] : signedAdjMatrix G (allPositiveSignature G) R = G.adjMatrix R := by
  ext u v; by_cases h : G.Adj u v <;> simp [h, adjMatrix_apply]

theorem isSymm_signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] : (signedAdjMatrix G σ R).IsSymm := by
  ext u v; by_cases h : G.Adj u v
  · rw [Matrix.transpose_apply, signedAdjMatrix_apply_of_adj _ _ h.symm,
      signedAdjMatrix_apply_of_adj _ _ h, EdgeLabeling.get_comm]
  · simp [Matrix.transpose_apply, G.adj_comm, h]
theorem isHermitian_signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] [StarRing R] :
    (signedAdjMatrix G σ R).IsHermitian := by
  ext u v; by_cases h : G.Adj u v
  · rw [Matrix.conjTranspose_apply, signedAdjMatrix_apply_of_adj _ _ h.symm,
      signedAdjMatrix_apply_of_adj _ _ h, star_intCast, EdgeLabeling.get_comm]
  · simp [Matrix.conjTranspose_apply, G.adj_comm, h]
theorem signedAdjMatrix_submatrix_iso {W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (e : G₁ ≃g G₂)
    (R : Type*) [Ring R] :
    (signedAdjMatrix G₂ σ₂ R).submatrix e e = signedAdjMatrix G₁ (σ₂.pullback e.toHom) R := by
  ext u v; by_cases h : G₁.Adj u v <;> simp [h, e.map_rel_iff]

/-- The diagonal involutive switching matrix associated with a vertex subset `S : Finset V`. -/
def switchDiagMatrix [DecidableEq V] (S : Finset V) (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.diagonal fun v ↦ if v ∈ S then (-1 : R) else 1
theorem switchDiagMatrix_def [DecidableEq V] (S : Finset V) (R : Type*) [Ring R] :
    switchDiagMatrix S R = Matrix.diagonal fun v ↦ if v ∈ S then (-1 : R) else 1 := rfl
@[simp, grind =] theorem switchDiagMatrix_apply [DecidableEq V] (S : Finset V) (R : Type*)
    [Ring R] (u v : V) :
    switchDiagMatrix S R u v = if u = v then (if u ∈ S then (-1 : R) else 1) else 0 := by
  simp [switchDiagMatrix_def, Matrix.diagonal_apply]

section FiniteMatrices
variable [Fintype V] [DecidableEq V]

/-- The signed Laplacian matrix `L(G, σ) = D(G) - A(G, σ)`. -/
def signedLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : Matrix V V R := G.degMatrix R - signedAdjMatrix G σ R
/-- The signed signless Laplacian matrix `Q(G, σ) = D(G) + A(G, σ)`. -/
def signedSignlessLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : Matrix V V R := G.degMatrix R + signedAdjMatrix G σ R
section LapAPI
variable (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R]
theorem signedLapMatrix_def :
    signedLapMatrix G σ R = G.degMatrix R - signedAdjMatrix G σ R := rfl
@[simp, grind =] theorem signedLapMatrix_apply (u v : V) :
    signedLapMatrix G σ R u v = (if u = v then (G.degree u : R) else 0) -
      (if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0) := by
  simp [signedLapMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_apply]
@[simp] theorem signedLapMatrix_allPositive :
    signedLapMatrix G (allPositiveSignature G) R = G.lapMatrix R := by
  simp [signedLapMatrix_def, SimpleGraph.lapMatrix]
theorem isSymm_signedLapMatrix : (signedLapMatrix G σ R).IsSymm :=
  (G.isSymm_degMatrix R).sub (isSymm_signedAdjMatrix G σ R)
theorem isHermitian_signedLapMatrix [StarRing R] : (signedLapMatrix G σ R).IsHermitian :=
  (G.isHermitian_degMatrix R).sub (isHermitian_signedAdjMatrix G σ R)
theorem signedSignlessLapMatrix_def :
    signedSignlessLapMatrix G σ R = G.degMatrix R + signedAdjMatrix G σ R := rfl
@[simp, grind =] theorem signedSignlessLapMatrix_apply (u v : V) :
    signedSignlessLapMatrix G σ R u v = (if u = v then (G.degree u : R) else 0) +
      (if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0) := by
  simp [signedSignlessLapMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_apply]
theorem isSymm_signedSignlessLapMatrix : (signedSignlessLapMatrix G σ R).IsSymm :=
  (G.isSymm_degMatrix R).add (isSymm_signedAdjMatrix G σ R)
theorem isHermitian_signedSignlessLapMatrix [StarRing R] :
    (signedSignlessLapMatrix G σ R).IsHermitian :=
  (G.isHermitian_degMatrix R).add (isHermitian_signedAdjMatrix G σ R)
end LapAPI

private lemma degMatrix_submatrix_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (R : Type*) [Ring R] : (G₂.degMatrix R).submatrix e e = G₁.degMatrix R := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [SimpleGraph.degMatrix, e.degree_eq]
  · simp [SimpleGraph.degMatrix, huv, e.injective.ne huv]
theorem signedLapMatrix_submatrix_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) (e : G₁ ≃g G₂) (R : Type*) [Ring R] :
    (signedLapMatrix G₂ σ₂ R).submatrix e e = signedLapMatrix G₁ (σ₂.pullback e.toHom) R := by
  ext u v; simp only [Matrix.submatrix_apply, signedLapMatrix_def, Matrix.sub_apply]
  rw [← Matrix.submatrix_apply (G₂.degMatrix R), ← Matrix.submatrix_apply (signedAdjMatrix G₂ σ₂ R),
    degMatrix_submatrix_iso, signedAdjMatrix_submatrix_iso]
theorem signedSignlessLapMatrix_submatrix_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) (e : G₁ ≃g G₂) (R : Type*) [Ring R] :
    (signedSignlessLapMatrix G₂ σ₂ R).submatrix e e =
      signedSignlessLapMatrix G₁ (σ₂.pullback e.toHom) R := by
  ext u v; simp only [Matrix.submatrix_apply, signedSignlessLapMatrix_def, Matrix.add_apply]
  rw [← Matrix.submatrix_apply (G₂.degMatrix R), ← Matrix.submatrix_apply (signedAdjMatrix G₂ σ₂ R),
    degMatrix_submatrix_iso, signedAdjMatrix_submatrix_iso]

private lemma switchDiagMatrix_mul_diagonal (S : Finset V) (R : Type*) [Ring R] (d : V → R) :
    switchDiagMatrix S R * Matrix.diagonal d * switchDiagMatrix S R = Matrix.diagonal d := by
  rw [switchDiagMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext u v; by_cases huv : u = v <;> simp [huv]; subst huv; by_cases hu : u ∈ S <;> simp [hu]
@[simp] theorem switchDiagMatrix_mul_self (S : Finset V) (R : Type*) [Ring R] :
    switchDiagMatrix S R * switchDiagMatrix S R = 1 := by
  simpa [Matrix.diagonal_one] using switchDiagMatrix_mul_diagonal S R (fun _ ↦ 1)
private lemma charpoly_switch_conj {R : Type*} [CommRing R] {A B : Matrix V V R} (S : Finset V)
    (h : switchDiagMatrix S R * A * switchDiagMatrix S R = B) : B.charpoly = A.charpoly := by
  rw [← h, Matrix.charpoly_mul_comm, ← mul_assoc, switchDiagMatrix_mul_self, one_mul]

section SwitchConj
variable (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (S : Finset V)
/-- Conjugating `signedAdjMatrix G σ R` by `switchDiagMatrix S R` yields
`signedAdjMatrix G (switchSet σ S) R`. -/
theorem switchDiagMatrix_mul_signedAdjMatrix_mul (R : Type*) [Ring R] :
    switchDiagMatrix S R * signedAdjMatrix G σ R * switchDiagMatrix S R =
      signedAdjMatrix G (switchSet σ S) R := by
  classical
  ext u v; simp only [switchDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : G.Adj u v <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [h, hu, hv, switchSet_get]
theorem switchDiagMatrix_mul_signedLapMatrix_mul (R : Type*) [Ring R] :
    switchDiagMatrix S R * signedLapMatrix G σ R * switchDiagMatrix S R =
      signedLapMatrix G (switchSet σ S) R := by
  have hD : switchDiagMatrix S R * G.degMatrix R * switchDiagMatrix S R = G.degMatrix R :=
    switchDiagMatrix_mul_diagonal S R _
  rw [signedLapMatrix_def, Matrix.mul_sub, Matrix.sub_mul, hD,
    switchDiagMatrix_mul_signedAdjMatrix_mul, signedLapMatrix_def]
theorem switchDiagMatrix_mul_signedSignlessLapMatrix_mul (R : Type*) [Ring R] :
    switchDiagMatrix S R * signedSignlessLapMatrix G σ R * switchDiagMatrix S R =
      signedSignlessLapMatrix G (switchSet σ S) R := by
  have hD : switchDiagMatrix S R * G.degMatrix R * switchDiagMatrix S R = G.degMatrix R :=
    switchDiagMatrix_mul_diagonal S R _
  rw [signedSignlessLapMatrix_def, Matrix.mul_add, Matrix.add_mul, hD,
    switchDiagMatrix_mul_signedAdjMatrix_mul, signedSignlessLapMatrix_def]
/-- Vertex-set switching preserves the characteristic polynomial of `signedAdjMatrix`. -/
theorem charpoly_signedAdjMatrix_switchSet (R : Type*) [CommRing R] :
    (signedAdjMatrix G (switchSet σ S) R).charpoly = (signedAdjMatrix G σ R).charpoly :=
  charpoly_switch_conj S (switchDiagMatrix_mul_signedAdjMatrix_mul G σ S R)
/-- Vertex-set switching preserves the characteristic polynomial of `signedLapMatrix`. -/
theorem charpoly_signedLapMatrix_switchSet (R : Type*) [CommRing R] :
    (signedLapMatrix G (switchSet σ S) R).charpoly = (signedLapMatrix G σ R).charpoly :=
  charpoly_switch_conj S (switchDiagMatrix_mul_signedLapMatrix_mul G σ S R)
/-- Vertex-set switching preserves the characteristic polynomial of `signedSignlessLapMatrix`. -/
theorem charpoly_signedSignlessLapMatrix_switchSet (R : Type*) [CommRing R] :
    (signedSignlessLapMatrix G (switchSet σ S) R).charpoly =
      (signedSignlessLapMatrix G σ R).charpoly :=
  charpoly_switch_conj S (switchDiagMatrix_mul_signedSignlessLapMatrix_mul G σ S R)
end SwitchConj

section SwitchEquivCharpoly
variable {G : SimpleGraph V} [DecidableRel G.Adj] {σ σ' : G.EdgeLabeling ℤˣ}
theorem charpoly_signedAdjMatrix_eq_of_isSwitchingEquiv (h : IsSwitchingEquiv σ σ')
    (R : Type*) [CommRing R] :
    (signedAdjMatrix G σ' R).charpoly = (signedAdjMatrix G σ R).charpoly := by
  obtain ⟨S, rfl⟩ := isSwitchingEquiv_iff_exists_switchSet.mp h
  exact charpoly_signedAdjMatrix_switchSet G σ S R
theorem charpoly_signedLapMatrix_eq_of_isSwitchingEquiv (h : IsSwitchingEquiv σ σ')
    (R : Type*) [CommRing R] :
    (signedLapMatrix G σ' R).charpoly = (signedLapMatrix G σ R).charpoly := by
  obtain ⟨S, rfl⟩ := isSwitchingEquiv_iff_exists_switchSet.mp h
  exact charpoly_signedLapMatrix_switchSet G σ S R
theorem charpoly_signedSignlessLapMatrix_eq_of_isSwitchingEquiv (h : IsSwitchingEquiv σ σ')
    (R : Type*) [CommRing R] :
    (signedSignlessLapMatrix G σ' R).charpoly = (signedSignlessLapMatrix G σ R).charpoly := by
  obtain ⟨S, rfl⟩ := isSwitchingEquiv_iff_exists_switchSet.mp h
  exact charpoly_signedSignlessLapMatrix_switchSet G σ S R
end SwitchEquivCharpoly
end FiniteMatrices

section Regularity
/-- The signed degree `sdeg(u) = d_u^+ - d_u^-` of a vertex `u` in `(G, σ)`. -/
def signedDegree (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (u : V) : ℤ :=
  ∑ v ∈ (G.neighborFinset u).attach, (σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2) : ℤ)
theorem signedDegree_def (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (u : V) :
    signedDegree G σ u = ∑ v ∈ (G.neighborFinset u).attach,
      (σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2) : ℤ) := rfl
theorem signedDegree_eq_sum_signedAdjMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (u : V) :
    (signedDegree G σ u : R) = ∑ v : V, signedAdjMatrix G σ R u v := by
  rw [signedDegree_def, Int.cast_sum, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))
    (fun v _ hv ↦ signedAdjMatrix_apply_of_not_adj σ R (mt (G.mem_neighborFinset u v).mpr hv)),
    ← Finset.sum_attach (G.neighborFinset u)]
  exact Finset.sum_congr rfl fun v _ ↦
    (signedAdjMatrix_apply_of_adj σ R ((G.mem_neighborFinset u v.1).mp v.2)).symm
theorem signedDegree_eq_pos_sub_neg (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) (u : V) :
    signedDegree G σ u =
      (((G.neighborFinset u).attach.filter fun v ↦
          σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2) = 1).card : ℤ) -
        (((G.neighborFinset u).attach.filter fun v ↦
          σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2) = -1).card : ℤ) := by
  classical
  let s := (G.neighborFinset u).attach
  let f : {v // v ∈ G.neighborFinset u} → ℤˣ :=
    fun v ↦ σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2)
  have hflt : s.filter (fun v ↦ ¬ f v = 1) = s.filter (fun v ↦ f v = -1) := by
    ext v; rcases Int.units_eq_one_or (f v) with h | h <;> simp [f, h]
  have hsum : ∀ c : ℤˣ, ∑ v ∈ s.filter (fun v ↦ f v = c), (f v : ℤ) =
      ((s.filter (fun v ↦ f v = c)).card : ℤ) * (c : ℤ) := fun c ↦
    (Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]).trans (by simp)
  rw [signedDegree_def, ← Finset.sum_filter_add_sum_filter_not s (fun v ↦ f v = 1), hflt,
    hsum 1, hsum (-1)]; simp [s, f, sub_eq_add_neg]

/-- A signed graph `(G, σ)` is net-regular with net degree `k`. -/
def IsNetRegular (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (k : ℤ) : Prop :=
  ∀ u : V, signedDegree G σ u = k
theorem isNetRegular_def (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (k : ℤ) :
    IsNetRegular G σ k ↔ ∀ u : V, signedDegree G σ u = k := Iff.rfl
@[simp, grind =] theorem isNetRegular_iff (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) (k : ℤ) :
    IsNetRegular G σ k ↔ ∀ u : V, signedDegree G σ u = k := Iff.rfl
/-- `(G, σ)` is `(r, k)`-co-regular if `G` is `r`-regular and `σ` is `k`-net-regular. -/
def IsCoRegular (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (r : ℕ)
    (k : ℤ) : Prop := G.IsRegularOfDegree r ∧ IsNetRegular G σ k
theorem isCoRegular_def (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (r : ℕ)
    (k : ℤ) : IsCoRegular G σ r k ↔ G.IsRegularOfDegree r ∧ IsNetRegular G σ k := Iff.rfl
@[simp, grind =] theorem isCoRegular_iff (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) (r : ℕ) (k : ℤ) :
    IsCoRegular G σ r k ↔ G.IsRegularOfDegree r ∧ IsNetRegular G σ k := Iff.rfl
end Regularity

section Spectra
variable [Fintype V] [DecidableEq V]

/-- Ordered real eigenvalues of `signedAdjMatrix G σ ℝ`. -/
noncomputable def signedAdjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_signedAdjMatrix G σ ℝ).eigenvalues₀
/-- Ordered real eigenvalues of `signedLapMatrix G σ ℝ`. -/
noncomputable def signedLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_signedLapMatrix G σ ℝ).eigenvalues₀
/-- Ordered real eigenvalues of `signedSignlessLapMatrix G σ ℝ`. -/
noncomputable def signedSignlessLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_signedSignlessLapMatrix G σ ℝ).eigenvalues₀
section EigAPI
variable (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
theorem signedAdjEigenvalues_def :
    signedAdjEigenvalues G σ = (isHermitian_signedAdjMatrix G σ ℝ).eigenvalues₀ := rfl
theorem signedLapEigenvalues_def :
    signedLapEigenvalues G σ = (isHermitian_signedLapMatrix G σ ℝ).eigenvalues₀ := rfl
theorem signedSignlessLapEigenvalues_def :
    signedSignlessLapEigenvalues G σ =
      (isHermitian_signedSignlessLapMatrix G σ ℝ).eigenvalues₀ := rfl
theorem roots_charpoly_signedAdjMatrix_real : (signedAdjMatrix G σ ℝ).charpoly.roots =
    Multiset.map (signedAdjEigenvalues G σ) Finset.univ.val := by
  simpa [signedAdjEigenvalues_def] using
    (isHermitian_signedAdjMatrix G σ ℝ).roots_charpoly_eq_eigenvalues₀
theorem roots_charpoly_signedLapMatrix_real : (signedLapMatrix G σ ℝ).charpoly.roots =
    Multiset.map (signedLapEigenvalues G σ) Finset.univ.val := by
  simpa [signedLapEigenvalues_def] using
    (isHermitian_signedLapMatrix G σ ℝ).roots_charpoly_eq_eigenvalues₀
theorem roots_charpoly_signedSignlessLapMatrix_real :
    (signedSignlessLapMatrix G σ ℝ).charpoly.roots =
      Multiset.map (signedSignlessLapEigenvalues G σ) Finset.univ.val := by
  simpa [signedSignlessLapEigenvalues_def] using
    (isHermitian_signedSignlessLapMatrix G σ ℝ).roots_charpoly_eq_eigenvalues₀
end EigAPI

private lemma charpoly_real_eq_prod_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.charpoly = ((Multiset.map hA.eigenvalues₀ Finset.univ.val).map
      fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  rw [hA.charpoly_eq, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl
private lemma charpoly_eq_iff_multiset_eigenvalues_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    A₁.charpoly = A₂.charpoly ↔ Multiset.map hA₁.eigenvalues₀ Finset.univ.val =
      Multiset.map hA₂.eigenvalues₀ Finset.univ.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr₁ := hA₁.roots_charpoly_eq_eigenvalues₀; have hr₂ := hA₂.roots_charpoly_eq_eigenvalues₀
    have hre : (RCLike.ofReal : ℝ → ℝ) = id := rfl
    simp only [hre, Function.id_comp] at hr₁ hr₂; rw [← hr₁, ← hr₂, h]
  · rw [charpoly_real_eq_prod_of_isHermitian hA₁, charpoly_real_eq_prod_of_isHermitian hA₂, h]

/-- `A`-cospectrality of two finite signed graphs via real characteristic polynomials. -/
def AreACospectral {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) : Prop :=
  (signedAdjMatrix G₁ σ₁ ℝ).charpoly = (signedAdjMatrix G₂ σ₂ ℝ).charpoly
/-- `L`-cospectrality of two finite signed graphs via real characteristic polynomials. -/
def AreLCospectral {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) : Prop :=
  (signedLapMatrix G₁ σ₁ ℝ).charpoly = (signedLapMatrix G₂ σ₂ ℝ).charpoly
/-- `Q`-cospectrality of two finite signed graphs via real characteristic polynomials. -/
def AreQCospectral {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) : Prop :=
  (signedSignlessLapMatrix G₁ σ₁ ℝ).charpoly = (signedSignlessLapMatrix G₂ σ₂ ℝ).charpoly
section CospectralAPI
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
  (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
theorem areACospectral_def : AreACospectral G₁ σ₁ G₂ σ₂ ↔
    (signedAdjMatrix G₁ σ₁ ℝ).charpoly = (signedAdjMatrix G₂ σ₂ ℝ).charpoly := Iff.rfl
theorem areACospectral_iff_multiset_eq : AreACospectral G₁ σ₁ G₂ σ₂ ↔
    Multiset.map (signedAdjEigenvalues G₁ σ₁) Finset.univ.val =
      Multiset.map (signedAdjEigenvalues G₂ σ₂) Finset.univ.val :=
  charpoly_eq_iff_multiset_eigenvalues_eq (isHermitian_signedAdjMatrix G₁ σ₁ ℝ)
    (isHermitian_signedAdjMatrix G₂ σ₂ ℝ)
theorem areLCospectral_def : AreLCospectral G₁ σ₁ G₂ σ₂ ↔
    (signedLapMatrix G₁ σ₁ ℝ).charpoly = (signedLapMatrix G₂ σ₂ ℝ).charpoly := Iff.rfl
theorem areLCospectral_iff_multiset_eq : AreLCospectral G₁ σ₁ G₂ σ₂ ↔
    Multiset.map (signedLapEigenvalues G₁ σ₁) Finset.univ.val =
      Multiset.map (signedLapEigenvalues G₂ σ₂) Finset.univ.val :=
  charpoly_eq_iff_multiset_eigenvalues_eq (isHermitian_signedLapMatrix G₁ σ₁ ℝ)
    (isHermitian_signedLapMatrix G₂ σ₂ ℝ)
theorem areQCospectral_def : AreQCospectral G₁ σ₁ G₂ σ₂ ↔
    (signedSignlessLapMatrix G₁ σ₁ ℝ).charpoly =
      (signedSignlessLapMatrix G₂ σ₂ ℝ).charpoly := Iff.rfl
theorem areQCospectral_iff_multiset_eq : AreQCospectral G₁ σ₁ G₂ σ₂ ↔
    Multiset.map (signedSignlessLapEigenvalues G₁ σ₁) Finset.univ.val =
      Multiset.map (signedSignlessLapEigenvalues G₂ σ₂) Finset.univ.val :=
  charpoly_eq_iff_multiset_eigenvalues_eq (isHermitian_signedSignlessLapMatrix G₁ σ₁ ℝ)
    (isHermitian_signedSignlessLapMatrix G₂ σ₂ ℝ)
end CospectralAPI
theorem areACospectral_of_isSwitchingEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ₁ σ₂ : G.EdgeLabeling ℤˣ} (h : IsSwitchingEquiv σ₁ σ₂) : AreACospectral G σ₁ G σ₂ :=
  (charpoly_signedAdjMatrix_eq_of_isSwitchingEquiv h ℝ).symm
theorem areLCospectral_of_isSwitchingEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ₁ σ₂ : G.EdgeLabeling ℤˣ} (h : IsSwitchingEquiv σ₁ σ₂) : AreLCospectral G σ₁ G σ₂ :=
  (charpoly_signedLapMatrix_eq_of_isSwitchingEquiv h ℝ).symm
theorem areQCospectral_of_isSwitchingEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ₁ σ₂ : G.EdgeLabeling ℤˣ} (h : IsSwitchingEquiv σ₁ σ₂) : AreQCospectral G σ₁ G σ₂ :=
  (charpoly_signedSignlessLapMatrix_eq_of_isSwitchingEquiv h ℝ).symm
end Spectra
end SignedMatrices

/-! ### 2. Markings, $\mu$-Signed Graphs, and Harary's Theorem -/

section MarkingsAndHarary
variable {V : Type*}
/-- The canonical marking `μ(u) = ∏_{e ∈ E_u} σ(e)` of a vertex `u` in `(G, σ)`. -/
def canonicalMarking (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) (u : V) : ℤˣ :=
  ∏ v ∈ (G.neighborFinset u).attach, σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2)
theorem canonicalMarking_def (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ)
    (u : V) : canonicalMarking G σ u =
      ∏ v ∈ (G.neighborFinset u).attach, σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2) := rfl
/-- The `μ`-signature on `G` determined by a vertex marking `μ : V → ℤˣ`. -/
def muSignature (G : SimpleGraph V) (μ : V → ℤˣ) : G.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ μ u * μ v) (fun u v _ ↦ mul_comm (μ v) (μ u))
theorem muSignature_def (G : SimpleGraph V) (μ : V → ℤˣ) : muSignature G μ =
    EdgeLabeling.mk (fun u v _ ↦ μ u * μ v) (fun u v _ ↦ mul_comm (μ v) (μ u)) := rfl
@[simp, grind =] theorem muSignature_get (G : SimpleGraph V) (μ : V → ℤˣ) {u v : V}
    (h : G.Adj u v) : (muSignature G μ).get u v h = μ u * μ v := rfl
/-- The canonical `μ`-signature on `G` induced by the canonical marking of `σ`. -/
def canonicalMuSignature (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) :
    G.EdgeLabeling ℤˣ := muSignature G (canonicalMarking G σ)
theorem canonicalMuSignature_def (G : SimpleGraph V) [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) :
    canonicalMuSignature G σ = muSignature G (canonicalMarking G σ) := rfl
@[simp, grind =] theorem canonicalMuSignature_get (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) {u v : V} (h : G.Adj u v) :
    (canonicalMuSignature G σ).get u v h =
      canonicalMarking G σ u * canonicalMarking G σ v := rfl

private lemma int_units_mul_self (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> decide
theorem walk_sign_muSignature {G : SimpleGraph V} (μ : V → ℤˣ) {u v : V} (w : G.Walk u v) :
    w.sign (muSignature G μ) = μ u * μ v := by
  induction w with
  | @nil a => simp
  | @cons a b c h q ih =>
    rw [Walk.sign_cons, muSignature_get, ih]
    calc (μ a * μ b) * (μ b * μ c) = μ a * (μ b * μ b) * μ c := by ac_rfl
      _ = μ a * μ c := by rw [int_units_mul_self, mul_one]
/-- Every `μ`-signed graph is balanced. -/
theorem isBalanced_muSignature (G : SimpleGraph V) (μ : V → ℤˣ) :
    IsBalanced (muSignature G μ) := fun _ _ _ ↦ by rw [walk_sign_muSignature, int_units_mul_self]
/-- Every canonical `μ`-signed graph is balanced. -/
theorem isBalanced_canonicalMuSignature (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) : IsBalanced (canonicalMuSignature G σ) :=
  isBalanced_muSignature G (canonicalMarking G σ)

private lemma exists_closed_subwalk_of_not_nodup_support {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih (fun hr ↦ hnodup ⟨hxr, hr⟩)
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

private lemma isCycle_of_nodup_tail_two_le {G : SimpleGraph V} {u x y z : V}
    (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z) (q'' : G.Walk z u)
    (hnodup : (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ q''))).support.tail.Nodup) :
    (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ q''))).IsCycle := by
  have hqpath : (Walk.cons h₂ (Walk.cons h₃ q'')).IsPath :=
    Walk.IsPath.mk' (by simpa using hnodup)
  rw [Walk.cons_isCycle_iff]; refine ⟨hqpath, fun hmem ↦ ?_⟩
  rw [Walk.edges_cons, List.mem_cons] at hmem; rcases hmem with heq | hmem'
  · rw [Sym2.eq_iff] at heq; rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
    · exact G.ne_of_adj h₁ hux
    · have hnd : (Walk.cons h₃ q'').support.Nodup := by
        have h := hqpath.support_nodup; rw [Walk.support_cons, List.nodup_cons] at h; exact h.2
      rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (huy ▸ q''.end_mem_support)
  · have h := hqpath.support_nodup; rw [Walk.support_cons, List.nodup_cons] at h
    exact h.1 (Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem')

/-- In a balanced signed graph, every closed walk has sign `+1`. -/
theorem closed_walk_sign_eq_one_of_isBalanced {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (hbal : IsBalanced σ) : ∀ ⦃u : V⦄ (w : G.Walk u u), w.sign σ = 1 := by
  suffices ∀ n : ℕ, ∀ {u : V} (w : G.Walk u u), w.length = n → w.sign σ = 1 from
    fun u w ↦ this w.length w rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen; cases w with
    | nil => rfl
    | @cons _ x _ h₁ q =>
      by_cases hnodup : (Walk.cons h₁ q).support.tail.Nodup
      · cases q with
        | nil => exact (G.irrefl h₁).elim
        | @cons _ y _ h₂ q' => cases q' with
          | nil => rw [Walk.sign_cons, Walk.sign_cons, Walk.sign_nil, mul_one,
              EdgeLabeling.get_comm, int_units_mul_self]
          | @cons _ z _ h₃ q'' =>
            exact hbal _ (isCycle_of_nodup_tail_two_le h₁ h₂ h₃ q'' hnodup)
      · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ :=
          exists_closed_subwalk_of_not_nodup_support q (by simpa using hnodup)
        let w' : G.Walk u u := Walk.cons h₁ (q₁.append q₃)
        have hsum : w'.length + q₂.length = n := by
          subst hlen; simp only [w', Walk.length_cons, Walk.length_append]; omega
        have hw' : 0 < w'.length := by simp [w']
        have hlen1 : w'.length < n := by omega
        have hlen2 : q₂.length < n := by omega
        calc (Walk.cons h₁ (q₁.append (q₂.append q₃))).sign σ
            = w'.sign σ * q₂.sign σ := by simp only [w', Walk.sign_cons, Walk.sign_append]; ac_rfl
          _ = 1 * 1 := by rw [ih w'.length hlen1 w' rfl, ih q₂.length hlen2 q₂ rfl]
          _ = 1 := one_mul 1

private lemma walk_sign_copy {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).sign σ = w.sign σ := by
  subst hu hv; rfl

/-- **Harary's theorem (vertex-marking form)**: `(G, σ)` is balanced iff there exists a marking
`μ : V → ℤˣ` with `σ(uv) = μ(u) μ(v)` on every edge. -/
theorem isBalanced_iff_exists_marking {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ ∃ μ : V → ℤˣ, ∀ ⦃u v : V⦄ (h : G.Adj u v), σ.get u v h = μ u * μ v := by
  constructor
  · intro hbal
    let rep : V → V := fun v ↦ Quot.out (G.connectedComponentMk v)
    have hreach : ∀ v : V, G.Reachable (rep v) v := fun v ↦ by
      rw [← ConnectedComponent.eq]; exact Quot.out_eq (G.connectedComponentMk v)
    let path : ∀ v : V, G.Walk (rep v) v := fun v ↦ (hreach v).some
    refine ⟨fun v ↦ (path v).sign σ, fun u v h ↦ ?_⟩
    have hrep := congrArg Quot.out (ConnectedComponent.connectedComponentMk_eq_of_adj h)
    let c : G.Walk (rep u) (rep u) :=
      (path u).append ((Walk.cons h (path v).reverse).copy rfl hrep.symm)
    have hc : c.sign σ = 1 := closed_walk_sign_eq_one_of_isBalanced hbal c
    rw [Walk.sign_append, walk_sign_copy, Walk.sign_cons, Walk.sign_reverse] at hc
    calc σ.get u v h = ((path u).sign σ * (path u).sign σ) * σ.get u v h *
          ((path v).sign σ * (path v).sign σ) := by
          rw [int_units_mul_self, int_units_mul_self, one_mul, mul_one]
      _ = ((path u).sign σ * (σ.get u v h * (path v).sign σ)) *
          ((path u).sign σ * (path v).sign σ) := by ac_rfl
      _ = (path u).sign σ * (path v).sign σ := by rw [hc, one_mul]
  · rintro ⟨μ, hμ⟩; exact (EdgeLabeling.ext_get fun u v h ↦ hμ h : σ = muSignature G μ) ▸
      isBalanced_muSignature G μ
/-- **Harary's theorem ($\mu$-signed graph form)**: `(G, σ)` is balanced iff `σ = muSignature G μ`
for some marking `μ : V → ℤˣ`. -/
theorem isBalanced_iff_exists_eq_muSignature {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ ∃ μ : V → ℤˣ, σ = muSignature G μ := by
  rw [isBalanced_iff_exists_marking]
  exact ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, EdgeLabeling.ext_get fun u v h ↦ hμ h⟩,
    fun ⟨μ, hσ⟩ ↦ ⟨μ, fun u v h ↦ by rw [hσ, muSignature_get]⟩⟩
theorem muSignature_eq_switchSet [Fintype V] (G : SimpleGraph V) (μ : V → ℤˣ) :
    muSignature G μ =
      switchSet (allPositiveSignature G) (Finset.univ.filter fun v ↦ μ v = -1) := by
  classical
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [muSignature_get, switchSet_get, allPositiveSignature_get]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Int.units_eq_one_or (μ u) with hu | hu <;>
    rcases Int.units_eq_one_or (μ v) with hv | hv <;> simp [hu, hv]
/-- **Harary's theorem (switching form)**: on a finite vertex type, `(G, σ)` is balanced iff `σ`
is switching equivalent to `allPositiveSignature G`. -/
theorem isBalanced_iff_isSwitchingEquiv_allPositive [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsBalanced σ ↔ IsSwitchingEquiv σ (allPositiveSignature G) := by
  have := Fintype.ofFinite V; constructor
  · intro hbal; obtain ⟨μ, rfl⟩ := (isBalanced_iff_exists_eq_muSignature σ).mp hbal
    exact IsSwitchingEquiv.symm <| isSwitchingEquiv_iff_exists_switchSet.mpr
      ⟨Finset.univ.filter fun v ↦ μ v = -1, (muSignature_eq_switchSet G μ).symm⟩
  · intro hsw
    obtain ⟨S, rfl⟩ := isSwitchingEquiv_iff_exists_switchSet.mp (IsSwitchingEquiv.symm hsw)
    rw [isBalanced_switchSet_iff]; exact isBalanced_allPositive G
theorem isSwitchingEquiv_muSignature_of_isBalanced [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (hbal : IsBalanced σ) (μ : V → ℤˣ) :
    IsSwitchingEquiv σ (muSignature G μ) :=
  IsSwitchingEquiv.trans ((isBalanced_iff_isSwitchingEquiv_allPositive σ).mp hbal)
    (IsSwitchingEquiv.symm <| (isBalanced_iff_isSwitchingEquiv_allPositive
      (muSignature G μ)).mp (isBalanced_muSignature G μ))
section BalancedCospectral
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {σ : G.EdgeLabeling ℤˣ} (μ : V → ℤˣ)
theorem areACospectral_muSignature_of_isBalanced (hbal : IsBalanced σ) :
    AreACospectral G σ G (muSignature G μ) :=
  areACospectral_of_isSwitchingEquiv (isSwitchingEquiv_muSignature_of_isBalanced hbal μ)
theorem areLCospectral_muSignature_of_isBalanced (hbal : IsBalanced σ) :
    AreLCospectral G σ G (muSignature G μ) :=
  areLCospectral_of_isSwitchingEquiv (isSwitchingEquiv_muSignature_of_isBalanced hbal μ)
theorem areQCospectral_muSignature_of_isBalanced (hbal : IsBalanced σ) :
    AreQCospectral G σ G (muSignature G μ) :=
  areQCospectral_of_isSwitchingEquiv (isSwitchingEquiv_muSignature_of_isBalanced hbal μ)
end BalancedCospectral
end MarkingsAndHarary

/-! ### 3. Block Symmetric Matrices of Order `2 × 2` -/

section BlockSymmOffdiag
/-- Determinant of `[A₁, A₂; A₂, A₁]` over any commutative ring `R`:
equals `det (A₁ + A₂) * det (A₁ - A₂)`. -/
theorem det_fromBlocks_symm_offdiag {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A₁ A₂ : Matrix n n R) :
    (Matrix.fromBlocks A₁ A₂ A₂ A₁).det = (A₁ + A₂).det * (A₁ - A₂).det := by
  have hmul : Matrix.fromBlocks (1 : Matrix n n R) 1 0 1 * Matrix.fromBlocks A₁ A₂ A₂ A₁ *
      Matrix.fromBlocks 1 (-1) 0 1 = Matrix.fromBlocks (A₁ + A₂) 0 A₂ (A₁ - A₂) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg] <;> abel
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, one_mul, mul_one] at hdet
  exact hdet
/-- Characteristic polynomial of `[A₁, A₂; A₂, A₁]` factors as
`(A₁ + A₂).charpoly * (A₁ - A₂).charpoly`. -/
theorem charpoly_fromBlocks_symm_offdiag {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A₁ A₂ : Matrix n n R) :
    (Matrix.fromBlocks A₁ A₂ A₂ A₁).charpoly = (A₁ + A₂).charpoly * (A₁ - A₂).charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks, det_fromBlocks_symm_offdiag]
  congr 1 <;> (change Matrix.det _ = Matrix.det _; congr 1; ext i j; by_cases hij : i = j <;>
    simp [hij, sub_eq_add_neg] <;> abel)
/-- Over any integral domain `R`, the root multiset of `[A₁, A₂; A₂, A₁]` splits into `A₁ + A₂`
and `A₁ - A₂`. -/
theorem roots_charpoly_fromBlocks_symm_offdiag {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (A₁ A₂ : Matrix n n R) :
    (Matrix.fromBlocks A₁ A₂ A₂ A₁).charpoly.roots =
      (A₁ + A₂).charpoly.roots + (A₁ - A₂).charpoly.roots := by
  have hne : (A₁ + A₂).charpoly * (A₁ - A₂).charpoly ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_fromBlocks_symm_offdiag, Polynomial.roots_mul hne]
/-- Eigenvalue-multiset form over `ℝ` for Hermitian `A₁, A₂`. -/
theorem eigenvalues_fromBlocks_symm_offdiag {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    Multiset.map (hA₁.fromBlocks hA₂.eq hA₁).eigenvalues₀ Finset.univ.val =
      Multiset.map (hA₁.add hA₂).eigenvalues₀ Finset.univ.val +
        Multiset.map (hA₁.sub hA₂).eigenvalues₀ Finset.univ.val := by
  have h12 := (hA₁.fromBlocks hA₂.eq hA₁).roots_charpoly_eq_eigenvalues₀
  have hadd := (hA₁.add hA₂).roots_charpoly_eq_eigenvalues₀
  have hsub := (hA₁.sub hA₂).roots_charpoly_eq_eigenvalues₀
  simp only [show (RCLike.ofReal : ℝ → ℝ) = id from rfl, Function.id_comp] at h12 hadd hsub
  rw [← h12, ← hadd, ← hsub]; exact roots_charpoly_fromBlocks_symm_offdiag A₁ A₂
end BlockSymmOffdiag

/-! ### 4. Duplication Signed Graph -/

section DuplicationGraph
variable {V : Type*}

/-- The duplication graph `DG` on `V ⊕ V` (`G.bipartiteDoubleCover`). -/
def duplicationGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) := G.bipartiteDoubleCover
theorem duplicationGraph_def (G : SimpleGraph V) :
    duplicationGraph G = G.bipartiteDoubleCover := rfl
instance instDecidableRelDuplicationGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (duplicationGraph G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.bipartiteDoubleCover.Adj x y))
@[simp, grind =] theorem duplicationGraph_adj (G : SimpleGraph V) (x y : V ⊕ V) :
    (duplicationGraph G).Adj x y ↔ match x, y with
      | .inl u, .inr v => G.Adj u v | .inr u, .inl v => G.Adj u v | _, _ => False := by
  rcases x with u | u <;> rcases y with v | v <;> rfl
theorem duplicationGraph_inl_inr (G : SimpleGraph V) (u v : V) :
    (duplicationGraph G).Adj (.inl u) (.inr v) ↔ G.Adj u v := Iff.rfl
theorem duplicationGraph_inr_inl (G : SimpleGraph V) (u v : V) :
    (duplicationGraph G).Adj (.inr u) (.inl v) ↔ G.Adj u v := Iff.rfl
theorem not_duplicationGraph_inl_inl (G : SimpleGraph V) (u v : V) :
    ¬ (duplicationGraph G).Adj (.inl u) (.inl v) := not_false
theorem not_duplicationGraph_inr_inr (G : SimpleGraph V) (u v : V) :
    ¬ (duplicationGraph G).Adj (.inr u) (.inr v) := not_false
/-- The signature of the duplication signed graph `DΓ` induced by a marking `μ : V → ℤˣ`. -/
def duplicationSignature (G : SimpleGraph V) (μ : V → ℤˣ) :
    (duplicationGraph G).EdgeLabeling ℤˣ := muSignature (duplicationGraph G) (Sum.elim μ μ)
theorem duplicationSignature_def (G : SimpleGraph V) (μ : V → ℤˣ) :
    duplicationSignature G μ = muSignature (duplicationGraph G) (Sum.elim μ μ) := rfl
@[simp, grind =] theorem duplicationSignature_get_inl_inr (G : SimpleGraph V) (μ : V → ℤˣ)
    {u v : V} (h : (duplicationGraph G).Adj (.inl u) (.inr v)) :
    (duplicationSignature G μ).get (.inl u) (.inr v) h = μ u * μ v := rfl
@[simp, grind =] theorem duplicationSignature_get_inr_inl (G : SimpleGraph V) (μ : V → ℤˣ)
    {u v : V} (h : (duplicationGraph G).Adj (.inr u) (.inl v)) :
    (duplicationSignature G μ).get (.inr u) (.inl v) h = μ u * μ v := rfl
/-- The duplication signed graph equipped with the canonical marking of `(G, σ)`. -/
def canonicalDuplicationSignature (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) : (duplicationGraph G).EdgeLabeling ℤˣ :=
  duplicationSignature G (canonicalMarking G σ)
theorem canonicalDuplicationSignature_def (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) :
    canonicalDuplicationSignature G σ = duplicationSignature G (canonicalMarking G σ) := rfl
/-- The duplication signed graph of any signed graph is balanced. -/
theorem isBalanced_duplicationSignature (G : SimpleGraph V) (μ : V → ℤˣ) :
    IsBalanced (duplicationSignature G μ) :=
  isBalanced_muSignature (duplicationGraph G) (Sum.elim μ μ)
/-- The canonical duplication signed graph of any locally finite signed graph is balanced. -/
theorem isBalanced_canonicalDuplicationSignature (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) : IsBalanced (canonicalDuplicationSignature G σ) :=
  isBalanced_duplicationSignature G (canonicalMarking G σ)
/-- Block decomposition of `A(DΓ)`: `[0, A(Γ_μ); A(Γ_μ), 0]`. -/
theorem signedAdjMatrix_duplication (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℤˣ)
    (R : Type*) [Ring R] :
    signedAdjMatrix (duplicationGraph G) (duplicationSignature G μ) R =
      Matrix.fromBlocks 0 (signedAdjMatrix G (muSignature G μ) R)
        (signedAdjMatrix G (muSignature G μ) R) 0 := by
  ext (u | u) (v | v) <;> simp

section DuplicationMatrices
variable [Fintype V]
private lemma duplicationGraph_degree_inl (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (duplicationGraph G).degree (.inl u) = G.degree u := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl v => v | .inr v => v) ?_ ?_
    (fun v hv ↦ ⟨.inr v, by simpa using hv, rfl⟩)
  · intro x hx; rw [(duplicationGraph G).mem_neighborFinset] at hx; rw [G.mem_neighborFinset]
    rcases x with v | v <;> first | exact absurd hx (not_duplicationGraph_inl_inl G u v) | exact hx
  · intro x hx y hy hxy; rw [(duplicationGraph G).mem_neighborFinset] at hx hy
    rcases x with x | x <;> rcases y with y | y <;>
      first | exact absurd hx (not_duplicationGraph_inl_inl G u x) |
        exact absurd hy (not_duplicationGraph_inl_inl G u y) | exact congrArg Sum.inr hxy
private lemma duplicationGraph_degree_inr (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (duplicationGraph G).degree (.inr u) = G.degree u := by
  let e : duplicationGraph G ≃g duplicationGraph G :=
    ⟨Equiv.sumComm V V, fun {x y} ↦ by rcases x with a | a <;> rcases y with b | b <;> simp⟩
  exact (e.degree_eq (.inr u)).symm.trans (duplicationGraph_degree_inl G u)
private lemma degMatrix_duplication [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Ring R] :
    (duplicationGraph G).degMatrix R = Matrix.fromBlocks (G.degMatrix R) 0 0 (G.degMatrix R) := by
  ext (u | u) (v | v)
  · by_cases huv : u = v <;> simp [SimpleGraph.degMatrix, huv, duplicationGraph_degree_inl]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases huv : u = v <;> simp [SimpleGraph.degMatrix, huv, duplicationGraph_degree_inr]
/-- Block decomposition of `L(DΓ)`: `[D(Γ_μ), -A(Γ_μ); -A(Γ_μ), D(Γ_μ)]`. -/
theorem signedLapMatrix_duplication [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℤˣ) (R : Type*) [Ring R] :
    signedLapMatrix (duplicationGraph G) (duplicationSignature G μ) R =
      Matrix.fromBlocks (G.degMatrix R) (-signedAdjMatrix G (muSignature G μ) R)
        (-signedAdjMatrix G (muSignature G μ) R) (G.degMatrix R) := by
  rw [signedLapMatrix_def, degMatrix_duplication, signedAdjMatrix_duplication]
  ext (u | u) (v | v) <;> simp
/-- Characteristic polynomial of `L(DΓ)` factors as `charpoly L(Γ_μ) * charpoly Q(Γ_μ)`. -/
theorem charpoly_signedLapMatrix_duplication [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V → ℤˣ) (R : Type*) [CommRing R] :
    (signedLapMatrix (duplicationGraph G) (duplicationSignature G μ) R).charpoly =
      (signedLapMatrix G (muSignature G μ) R).charpoly *
        (signedSignlessLapMatrix G (muSignature G μ) R).charpoly := by
  rw [signedLapMatrix_duplication, charpoly_fromBlocks_symm_offdiag, signedLapMatrix_def,
    signedSignlessLapMatrix_def, sub_neg_eq_add]; congr 1; simp [sub_eq_add_neg]
end DuplicationMatrices
end DuplicationGraph

/-! ### 5. Corona Products of Duplication Signed Graphs and Switching Isomorphism -/

section CoronaProducts
/-- Vertex type `(V₁ ⊕ V₁) ⊕ (V₂ × V₁)` of both duplication corona products. -/
abbrev CoronaVertex (V₁ V₂ : Type*) := (V₁ ⊕ V₁) ⊕ (V₂ × V₁)

section AddVertexCorona
/-- Underlying unsigned graph of the duplication add-vertex corona product `Γ₁ ⊛ Γ₂`. -/
def dupAddVertexCoronaGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (CoronaVertex V₁ V₂) where
  Adj
    | .inl a, .inl b => (duplicationGraph G₁).Adj a b
    | .inl (.inr i), .inr (_, i') => i = i' | .inr (_, i'), .inl (.inr i) => i' = i
    | .inr (j₁, i₁), .inr (j₂, i₂) => i₁ = i₂ ∧ G₂.Adj j₁ j₂ | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
      first | exact h.symm | exact absurd h id | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (u | a) | ⟨j, i⟩ <;>
      first | exact (duplicationGraph G₁).loopless.irrefl _ h | exact G₂.loopless.irrefl j h.2⟩
/-- Edge signature of the duplication add-vertex corona product `Γ₁ ⊛ Γ₂`. -/
def dupAddVertexCoronaSig {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    (dupAddVertexCoronaGraph G₁ G₂).EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun x y h ↦ match x, y with
      | .inl a, .inl b => (duplicationSignature G₁ μ₁).get a b h
      | .inl (.inr i), .inr (j, _) => μ₁ i * μ₂ j | .inr (j, _), .inl (.inr i) => μ₂ j * μ₁ i
      | .inr (j₁, _), .inr (j₂, _) => σ₂.get j₁ j₂ h.2
      | .inl (.inl _), .inr _ => 1 | .inr _, .inl (.inl _) => 1)
    (fun x y h ↦ by
      rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
        first | exact EdgeLabeling.get_comm _ _ _ | exact absurd h id | exact mul_comm _ _)
/-- Edge signature of `Γ₁ ⊛ Γ₂` using the canonical markings of `Γ₁` and `Γ₂`. -/
def canonicalDupAddVertexCoronaSig {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (G₂ : SimpleGraph V₂) [G₂.LocallyFinite]
    (σ₂ : G₂.EdgeLabeling ℤˣ) : (dupAddVertexCoronaGraph G₁ G₂).EdgeLabeling ℤˣ :=
  dupAddVertexCoronaSig G₁ (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂)
instance instDecidableRelDupAddVertexCoronaAdj {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (dupAddVertexCoronaGraph G₁ G₂).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((duplicationGraph G₁).Adj a b))
  | .inl (.inl _), .inr _ => inferInstanceAs (Decidable False)
  | .inl (.inr i), .inr (_, i') => inferInstanceAs (Decidable (i = i'))
  | .inr _, .inl (.inl _) => inferInstanceAs (Decidable False)
  | .inr (_, i'), .inl (.inr i) => inferInstanceAs (Decidable (i' = i))
  | .inr (j₁, i₁), .inr (j₂, i₂) => inferInstanceAs (Decidable (i₁ = i₂ ∧ G₂.Adj j₁ j₂))
section AddVertexCoronaAPI
variable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
theorem dupAddVertexCoronaGraph_def (x y : CoronaVertex V₁ V₂) :
    (dupAddVertexCoronaGraph G₁ G₂).Adj x y ↔ match x, y with
      | .inl a, .inl b => (duplicationGraph G₁).Adj a b
      | .inl (.inr i), .inr (_, i') => i = i' | .inr (_, i'), .inl (.inr i) => i' = i
      | .inr (j₁, i₁), .inr (j₂, i₂) => i₁ = i₂ ∧ G₂.Adj j₁ j₂ | _, _ => False := Iff.rfl
@[simp] theorem dupAddVertexCoronaGraph_adj_inl_inl (a b : V₁ ⊕ V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).Adj (.inl a) (.inl b) ↔ (duplicationGraph G₁).Adj a b := Iff.rfl
@[simp] theorem dupAddVertexCoronaGraph_adj_inl_inl_inr (u : V₁) (j : V₂) (i : V₁) :
    ¬ (dupAddVertexCoronaGraph G₁ G₂).Adj (.inl (.inl u)) (.inr (j, i)) := not_false
@[simp] theorem dupAddVertexCoronaGraph_adj_inl_inr_inr (a : V₁) (j : V₂) (i : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).Adj (.inl (.inr a)) (.inr (j, i)) ↔ a = i := Iff.rfl
@[simp] theorem dupAddVertexCoronaGraph_adj_inr_inl_inl (j : V₂) (i u : V₁) :
    ¬ (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (j, i)) (.inl (.inl u)) := not_false
@[simp] theorem dupAddVertexCoronaGraph_adj_inr_inl_inr (j : V₂) (i a : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (j, i)) (.inl (.inr a)) ↔ i = a := Iff.rfl
@[simp] theorem dupAddVertexCoronaGraph_adj_inr_inr (j₁ j₂ : V₂) (i₁ i₂ : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (j₁, i₁)) (.inr (j₂, i₂)) ↔
      i₁ = i₂ ∧ G₂.Adj j₁ j₂ := Iff.rfl
variable (μ₁ : V₁ → ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ)
theorem dupAddVertexCoronaSig_def {x y : CoronaVertex V₁ V₂}
    (h : (dupAddVertexCoronaGraph G₁ G₂).Adj x y) :
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get x y h = match x, y, h with
      | .inl a, .inl b, h => (duplicationSignature G₁ μ₁).get a b h
      | .inl (.inr i), .inr (j, _), _ => μ₁ i * μ₂ j
      | .inr (j, _), .inl (.inr i), _ => μ₂ j * μ₁ i
      | .inr (j₁, _), .inr (j₂, _), h => σ₂.get j₁ j₂ h.2
      | .inl (.inl _), .inr _, h => absurd h id | .inr _, .inl (.inl _), h => absurd h id := by
  rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
    first | rfl | exact absurd h id
@[simp] theorem dupAddVertexCoronaSig_get_inl_inl {a b : V₁ ⊕ V₁}
    (h : (dupAddVertexCoronaGraph G₁ G₂).Adj (.inl a) (.inl b)) :
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inl a) (.inl b) h =
      (duplicationSignature G₁ μ₁).get a b h := rfl
@[simp] theorem dupAddVertexCoronaSig_get_inl_inr_inr {a i : V₁} {j : V₂}
    (h : (dupAddVertexCoronaGraph G₁ G₂).Adj (.inl (.inr a)) (.inr (j, i))) :
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inl (.inr a)) (.inr (j, i)) h = μ₁ a * μ₂ j := rfl
@[simp] theorem dupAddVertexCoronaSig_get_inr_inl_inr {a i : V₁} {j : V₂}
    (h : (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (j, i)) (.inl (.inr a))) :
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inr (j, i)) (.inl (.inr a)) h = μ₂ j * μ₁ a := rfl
@[simp] theorem dupAddVertexCoronaSig_get_inr_inr {j₁ j₂ : V₂} {i₁ i₂ : V₁}
    (h : (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (j₁, i₁)) (.inr (j₂, i₂))) :
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inr (j₁, i₁)) (.inr (j₂, i₂)) h =
      σ₂.get j₁ j₂ h.2 := rfl
theorem canonicalDupAddVertexCoronaSig_def [G₁.LocallyFinite] (σ₁ : G₁.EdgeLabeling ℤˣ)
    [G₂.LocallyFinite] : canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂ =
      dupAddVertexCoronaSig G₁ (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂) := rfl
end AddVertexCoronaAPI
end AddVertexCorona

section VertexCorona
/-- Underlying unsigned graph of the duplication vertex corona product `Γ₁ ⊚ Γ₂`. -/
def dupVertexCoronaGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (CoronaVertex V₁ V₂) where
  Adj
    | .inl a, .inl b => (duplicationGraph G₁).Adj a b
    | .inl (.inl i), .inr (_, i') => i = i' | .inr (_, i'), .inl (.inl i) => i' = i
    | .inr (j₁, i₁), .inr (j₂, i₂) => i₁ = i₂ ∧ G₂.Adj j₁ j₂ | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
      first | exact h.symm | exact absurd h id | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (u | a) | ⟨j, i⟩ <;>
      first | exact (duplicationGraph G₁).loopless.irrefl _ h | exact G₂.loopless.irrefl j h.2⟩
/-- Edge signature of the duplication vertex corona product `Γ₁ ⊚ Γ₂`. -/
def dupVertexCoronaSig {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    (dupVertexCoronaGraph G₁ G₂).EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun x y h ↦ match x, y with
      | .inl a, .inl b => (duplicationSignature G₁ μ₁).get a b h
      | .inl (.inl i), .inr (j, _) => μ₁ i * μ₂ j | .inr (j, _), .inl (.inl i) => μ₂ j * μ₁ i
      | .inr (j₁, _), .inr (j₂, _) => σ₂.get j₁ j₂ h.2
      | .inl (.inr _), .inr _ => 1 | .inr _, .inl (.inr _) => 1)
    (fun x y h ↦ by
      rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
        first | exact EdgeLabeling.get_comm _ _ _ | exact absurd h id | exact mul_comm _ _)
/-- Edge signature of `Γ₁ ⊚ Γ₂` using the canonical markings of `Γ₁` and `Γ₂`. -/
def canonicalDupVertexCoronaSig {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (G₂ : SimpleGraph V₂) [G₂.LocallyFinite]
    (σ₂ : G₂.EdgeLabeling ℤˣ) : (dupVertexCoronaGraph G₁ G₂).EdgeLabeling ℤˣ :=
  dupVertexCoronaSig G₁ (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂)
instance instDecidableRelDupVertexCoronaAdj {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (dupVertexCoronaGraph G₁ G₂).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((duplicationGraph G₁).Adj a b))
  | .inl (.inl i), .inr (_, i') => inferInstanceAs (Decidable (i = i'))
  | .inl (.inr _), .inr _ => inferInstanceAs (Decidable False)
  | .inr (_, i'), .inl (.inl i) => inferInstanceAs (Decidable (i' = i))
  | .inr _, .inl (.inr _) => inferInstanceAs (Decidable False)
  | .inr (j₁, i₁), .inr (j₂, i₂) => inferInstanceAs (Decidable (i₁ = i₂ ∧ G₂.Adj j₁ j₂))
section VertexCoronaAPI
variable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
theorem dupVertexCoronaGraph_def (x y : CoronaVertex V₁ V₂) :
    (dupVertexCoronaGraph G₁ G₂).Adj x y ↔ match x, y with
      | .inl a, .inl b => (duplicationGraph G₁).Adj a b
      | .inl (.inl i), .inr (_, i') => i = i' | .inr (_, i'), .inl (.inl i) => i' = i
      | .inr (j₁, i₁), .inr (j₂, i₂) => i₁ = i₂ ∧ G₂.Adj j₁ j₂ | _, _ => False := Iff.rfl
@[simp] theorem dupVertexCoronaGraph_adj_inl_inl (a b : V₁ ⊕ V₁) :
    (dupVertexCoronaGraph G₁ G₂).Adj (.inl a) (.inl b) ↔ (duplicationGraph G₁).Adj a b := Iff.rfl
@[simp] theorem dupVertexCoronaGraph_adj_inl_inl_inr (u : V₁) (j : V₂) (i : V₁) :
    (dupVertexCoronaGraph G₁ G₂).Adj (.inl (.inl u)) (.inr (j, i)) ↔ u = i := Iff.rfl
@[simp] theorem dupVertexCoronaGraph_adj_inl_inr_inr (a : V₁) (j : V₂) (i : V₁) :
    ¬ (dupVertexCoronaGraph G₁ G₂).Adj (.inl (.inr a)) (.inr (j, i)) := not_false
@[simp] theorem dupVertexCoronaGraph_adj_inr_inl_inl (j : V₂) (i u : V₁) :
    (dupVertexCoronaGraph G₁ G₂).Adj (.inr (j, i)) (.inl (.inl u)) ↔ i = u := Iff.rfl
@[simp] theorem dupVertexCoronaGraph_adj_inr_inl_inr (j : V₂) (i a : V₁) :
    ¬ (dupVertexCoronaGraph G₁ G₂).Adj (.inr (j, i)) (.inl (.inr a)) := not_false
@[simp] theorem dupVertexCoronaGraph_adj_inr_inr (j₁ j₂ : V₂) (i₁ i₂ : V₁) :
    (dupVertexCoronaGraph G₁ G₂).Adj (.inr (j₁, i₁)) (.inr (j₂, i₂)) ↔
      i₁ = i₂ ∧ G₂.Adj j₁ j₂ := Iff.rfl
variable (μ₁ : V₁ → ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ)
theorem dupVertexCoronaSig_def {x y : CoronaVertex V₁ V₂}
    (h : (dupVertexCoronaGraph G₁ G₂).Adj x y) :
    (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get x y h = match x, y, h with
      | .inl a, .inl b, h => (duplicationSignature G₁ μ₁).get a b h
      | .inl (.inl i), .inr (j, _), _ => μ₁ i * μ₂ j
      | .inr (j, _), .inl (.inl i), _ => μ₂ j * μ₁ i
      | .inr (j₁, _), .inr (j₂, _), h => σ₂.get j₁ j₂ h.2
      | .inl (.inr _), .inr _, h => absurd h id | .inr _, .inl (.inr _), h => absurd h id := by
  rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
    first | rfl | exact absurd h id
@[simp] theorem dupVertexCoronaSig_get_inl_inl {a b : V₁ ⊕ V₁}
    (h : (dupVertexCoronaGraph G₁ G₂).Adj (.inl a) (.inl b)) :
    (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inl a) (.inl b) h =
      (duplicationSignature G₁ μ₁).get a b h := rfl
@[simp] theorem dupVertexCoronaSig_get_inl_inl_inr {u i : V₁} {j : V₂}
    (h : (dupVertexCoronaGraph G₁ G₂).Adj (.inl (.inl u)) (.inr (j, i))) :
    (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inl (.inl u)) (.inr (j, i)) h = μ₁ u * μ₂ j := rfl
@[simp] theorem dupVertexCoronaSig_get_inr_inl_inl {u i : V₁} {j : V₂}
    (h : (dupVertexCoronaGraph G₁ G₂).Adj (.inr (j, i)) (.inl (.inl u))) :
    (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inr (j, i)) (.inl (.inl u)) h = μ₂ j * μ₁ u := rfl
@[simp] theorem dupVertexCoronaSig_get_inr_inr {j₁ j₂ : V₂} {i₁ i₂ : V₁}
    (h : (dupVertexCoronaGraph G₁ G₂).Adj (.inr (j₁, i₁)) (.inr (j₂, i₂))) :
    (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (.inr (j₁, i₁)) (.inr (j₂, i₂)) h =
      σ₂.get j₁ j₂ h.2 := rfl
theorem canonicalDupVertexCoronaSig_def [G₁.LocallyFinite] (σ₁ : G₁.EdgeLabeling ℤˣ)
    [G₂.LocallyFinite] : canonicalDupVertexCoronaSig G₁ σ₁ G₂ σ₂ =
      dupVertexCoronaSig G₁ (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂) := rfl
end VertexCoronaAPI
end VertexCorona

section SwitchingIso
/-- Vertex bijection swapping `u_i` (`inl (inl i)`) and `a_i` (`inl (inr i)`) while fixing
each `v_j^i` (`inr (j, i)`). -/
def coronaSwapEquiv (V₁ V₂ : Type*) : CoronaVertex V₁ V₂ ≃ CoronaVertex V₁ V₂ :=
  Equiv.sumCongr (Equiv.sumComm V₁ V₁) (Equiv.refl (V₂ × V₁))
theorem coronaSwapEquiv_def (V₁ V₂ : Type*) :
    coronaSwapEquiv V₁ V₂ = Equiv.sumCongr (Equiv.sumComm V₁ V₁) (Equiv.refl (V₂ × V₁)) := rfl
@[simp] theorem coronaSwapEquiv_inl_inl (V₁ V₂ : Type*) (u : V₁) :
    coronaSwapEquiv V₁ V₂ (.inl (.inl u)) = .inl (.inr u) := rfl
@[simp] theorem coronaSwapEquiv_inl_inr (V₁ V₂ : Type*) (a : V₁) :
    coronaSwapEquiv V₁ V₂ (.inl (.inr a)) = .inl (.inl a) := rfl
@[simp] theorem coronaSwapEquiv_inr (V₁ V₂ : Type*) (p : V₂ × V₁) :
    coronaSwapEquiv V₁ V₂ (.inr p) = .inr p := rfl
@[simp] theorem coronaSwapEquiv_symm (V₁ V₂ : Type*) :
    (coronaSwapEquiv V₁ V₂).symm = coronaSwapEquiv V₁ V₂ := by ext ((u | a) | ⟨j, i⟩) <;> rfl
/-- Graph isomorphism between `G₁ ⊛ G₂` and `G₁ ⊚ G₂`, induced by `coronaSwapEquiv`. -/
def dupAddVertexCoronaGraph_iso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    dupAddVertexCoronaGraph G₁ G₂ ≃g dupVertexCoronaGraph G₁ G₂ where
  toEquiv := coronaSwapEquiv V₁ V₂
  map_rel_iff' := by rintro ((u | a) | ⟨j₁, i₁⟩) ((u' | a') | ⟨j₂, i₂⟩) <;> simp
@[simp] theorem dupAddVertexCoronaGraph_iso_apply {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (x : CoronaVertex V₁ V₂) :
    dupAddVertexCoronaGraph_iso G₁ G₂ x = coronaSwapEquiv V₁ V₂ x := rfl

section SwitchingIsoThms
variable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂)
  (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ)
/-- Pulling back the edge signature of `Γ₁ ⊚ Γ₂` along `dupAddVertexCoronaGraph_iso` recovers
the edge signature of `Γ₁ ⊛ Γ₂` identically. -/
theorem pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig :
    (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).pullback (dupAddVertexCoronaGraph_iso G₁ G₂).toHom =
      dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂ := by
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  have h' : (dupVertexCoronaGraph G₁ G₂).Adj (dupAddVertexCoronaGraph_iso G₁ G₂ x)
      (dupAddVertexCoronaGraph_iso G₁ G₂ y) :=
    (dupAddVertexCoronaGraph_iso G₁ G₂).map_rel_iff.mpr h
  change (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get (dupAddVertexCoronaGraph_iso G₁ G₂ x)
      (dupAddVertexCoronaGraph_iso G₁ G₂ y) h' =
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get x y h
  rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
    try (exact absurd h id)
  · exact (duplicationSignature_get_inr_inl G₁ μ₁ h').trans
      (duplicationSignature_get_inl_inr G₁ μ₁ h).symm
  · exact (duplicationSignature_get_inl_inr G₁ μ₁ h').trans
      (duplicationSignature_get_inr_inl G₁ μ₁ h).symm
  all_goals rfl
theorem pullback_canonicalDupVertexCoronaSig_eq [G₁.LocallyFinite] (σ₁ : G₁.EdgeLabeling ℤˣ)
    [G₂.LocallyFinite] : (canonicalDupVertexCoronaSig G₁ σ₁ G₂ σ₂).pullback
      (dupAddVertexCoronaGraph_iso G₁ G₂).toHom = canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂ :=
  pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig G₁ (canonicalMarking G₁ σ₁) G₂ σ₂
    (canonicalMarking G₂ σ₂)
/-- The signature of `Γ₁ ⊛ Γ₂` and the pulled-back signature of `Γ₁ ⊚ Γ₂` are switching
equivalent on `dupAddVertexCoronaGraph G₁ G₂`. -/
theorem isSwitchingEquiv_dupAddVertexCoronaSig_pullback [DecidableEq V₁] [DecidableEq V₂] :
    IsSwitchingEquiv (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
      ((dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).pullback
        (dupAddVertexCoronaGraph_iso G₁ G₂).toHom) := by
  rw [pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig]; exact isSwitchingEquiv_refl _
/-- Both duplication corona products are `A`-cospectral. -/
theorem areACospectral_dupAddVertexCorona_dupVertexCorona [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreACospectral (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
      (dupVertexCoronaGraph G₁ G₂) (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) := by
  rw [areACospectral_def, ← pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂,
    ← signedAdjMatrix_submatrix_iso _ (dupAddVertexCoronaGraph_iso G₁ G₂) ℝ]
  exact Matrix.charpoly_reindex (dupAddVertexCoronaGraph_iso G₁ G₂).symm.toEquiv
    (signedAdjMatrix _ _ ℝ)
/-- Both duplication corona products are `L`-cospectral. -/
theorem areLCospectral_dupAddVertexCorona_dupVertexCorona [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreLCospectral (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
      (dupVertexCoronaGraph G₁ G₂) (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) := by
  rw [areLCospectral_def, ← pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂,
    ← signedLapMatrix_submatrix_iso _ (dupAddVertexCoronaGraph_iso G₁ G₂) ℝ]
  exact Matrix.charpoly_reindex (dupAddVertexCoronaGraph_iso G₁ G₂).symm.toEquiv
    (signedLapMatrix _ _ ℝ)
/-- Both duplication corona products are `Q`-cospectral. -/
theorem areQCospectral_dupAddVertexCorona_dupVertexCorona [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    AreQCospectral (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
      (dupVertexCoronaGraph G₁ G₂) (dupVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) := by
  rw [areQCospectral_def, ← pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂,
    ← signedSignlessLapMatrix_submatrix_iso _ (dupAddVertexCoronaGraph_iso G₁ G₂) ℝ]
  exact Matrix.charpoly_reindex (dupAddVertexCoronaGraph_iso G₁ G₂).symm.toEquiv
    (signedSignlessLapMatrix _ _ ℝ)
end SwitchingIsoThms
end SwitchingIso
end CoronaProducts
end Papers.arxiv_2312_12843

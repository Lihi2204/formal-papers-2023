module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, Riccardo Muolo, Timoteo
   Carletti, "Pattern reconstruction through generalized eigenvectors on defective networks",
   arXiv:2305.12930 (v2), https://arxiv.org/abs/2305.12930, DOI:
   https://doi.org/10.1209/0295-5075/acfbad. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_12930.Linearization
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Generating Directed Networks with Prescribed Defective Laplacian Spectra

This module formalizes Appendix C (`CarlettiEtAlV2.tex:383-542`) of
Dorchain, Muolo, and Carletti, constructing a positively weighted directed network whose
in-degree directed Laplacian has any prescribed real non-positive defective spectrum
$\{0, \Lambda^{(1)}, \dots, \Lambda^{(s)}\}$ with simple zero eigenvalue and prescribed Jordan
block sizes $m_1, \dots, m_s \ge 1$.

## Main declarations

- `nilpotentSuperdiag`, `paramJordanBlock`, `jordanScaleMatrix`,
  `paramJordanBlock_similar_standard`, `charpoly_paramJordanBlock`: parameterized upper-bidiagonal
  Jordan blocks $\mathbf{B}^{(j)} = \Lambda^{(j)} \mathbf{I}_{m_j} + \mathbf{N}_{m_j}(a)$, diagonal
  similarity to the standard unit-superdiagonal Jordan block for any unit $a \in R^\times$, and
  characteristic polynomial $(X - \Lambda^{(j)})^{m_j}$.
- `BlockNode`, `RootedBlockNode`, `prescribedJordanMatrix`, `laplacianSimilarityMatrix`,
  `laplacianSimilarityInv`, `laplacianSimilarityMatrix_mul_inv`,
  `laplacianSimilarityInv_mul_self`, `constructedLaplacian`: the $(n+1) \times (n+1)$ prescribed
  Jordan matrix $\mathbf{J}_L = \mathrm{diag}(0, \mathbf{B}^{(1)}, \dots, \mathbf{B}^{(s)})$,
  explicit lower-triangular shear $\mathbf{S}$ and its exact inverse $\mathbf{S}^{-1}$, and the
  constructed Laplacian $\mathbf{L} = \mathbf{S} \mathbf{J}_L \mathbf{S}^{-1}$.
- `charpoly_constructedLaplacian`, `constructedLaplacian_mulVec_one`,
  `constructedLaplacian_eq_fromBlocks`, `firstCol_block_apply`, `constructedLaplacian_diag`:
  spectral preservation $\chi(\mathbf{L}) = X \prod_j (X - \Lambda^{(j)})^{m_j}$, zero row sums
  $\mathbf{L}\mathbf{u}_{n+1} = 0$, explicit block decomposition, first-column block entries
  $(-\Lambda^{(k)} - a, \dots, -\Lambda^{(k)} - a, -\Lambda^{(k)})^\top$, and diagonal entries.
- `constructedAdjacency`, `constructedAdjacency_nonneg`, `directedLaplacian_constructedAdjacency`,
  `constructedAdjacency_realizes_spectrum`, `constructedAdjacency_root_inWeight_zero`,
  `constructedAdjacency_root_out_edges`, `constructedAdjacency_block_chain`: non-negative weighted
  directed adjacency matrix $A_{uv} = (1 - \delta_{uv}) L_{uv}$ whenever $0 \le a$ and
  $\Lambda^{(j)} \le -a$, exact realization `directedLaplacian A = L`, and the folding-fan graph
  motifs (zero root in-degree, $n$ root out-edges, and directed chains within each Jordan block).

## Source correspondence

- `CarlettiEtAlV2.tex:390-405` and `CarlettiEtAlV2.tex:521-533`:
  `nilpotentSuperdiag`, `paramJordanBlock`, `jordanScaleMatrix`,
  `paramJordanBlock_similar_standard`, `charpoly_paramJordanBlock`.
- `CarlettiEtAlV2.tex:407-445`: `BlockNode`, `RootedBlockNode`,
  `prescribedJordanMatrix`, `laplacianSimilarityMatrix`, `laplacianSimilarityInv`,
  `laplacianSimilarityMatrix_mul_inv`, `laplacianSimilarityInv_mul_self`, `constructedLaplacian`.
- `CarlettiEtAlV2.tex:446-520`:
  `charpoly_constructedLaplacian`, `constructedLaplacian_mulVec_one`,
  `constructedLaplacian_eq_fromBlocks`, `firstCol_block_apply`, `constructedLaplacian_diag`.
- `CarlettiEtAlV2.tex:445` and `CarlettiEtAlV2.tex:515-541`:
  `constructedAdjacency`, `constructedAdjacency_nonneg`, `directedLaplacian_constructedAdjacency`,
  `constructedAdjacency_realizes_spectrum`, `constructedAdjacency_root_inWeight_zero`,
  `constructedAdjacency_root_out_edges`, `constructedAdjacency_block_chain`.
-/

namespace Papers.arxiv_2305_12930

open scoped Matrix

@[expose] public section

section JordanBlocks

/-- The $m \times m$ nilpotent superdiagonal matrix $\mathbf{N}_m(a)$ with entry $a$ on the first
superdiagonal $(i, i+1)$ and $0$ elsewhere. -/
def nilpotentSuperdiag {R : Type*} [Ring R] (a : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) + 1 = (j : ℕ) then a else 0

/-- Definitional unfolding of `nilpotentSuperdiag`. -/
theorem nilpotentSuperdiag_def {R : Type*} [Ring R] (a : R) (m : ℕ) :
    nilpotentSuperdiag a m =
      Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) + 1 = (j : ℕ) then a else 0 := rfl

/-- Entrywise evaluation of `nilpotentSuperdiag`. -/
@[simp, grind =]
theorem nilpotentSuperdiag_apply {R : Type*} [Ring R] (a : R) (m : ℕ) (i j : Fin m) :
    nilpotentSuperdiag a m i j = if (i : ℕ) + 1 = (j : ℕ) then a else 0 := rfl

/-- The $m \times m$ parameterized upper-bidiagonal Jordan block
$\mathbf{B}(\Lambda, a) = \Lambda \mathbf{I}_m + \mathbf{N}_m(a)$. -/
def paramJordanBlock {R : Type*} [Ring R] (lam a : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  lam • (1 : Matrix (Fin m) (Fin m) R) + nilpotentSuperdiag a m

/-- Definitional unfolding of `paramJordanBlock`. -/
theorem paramJordanBlock_def {R : Type*} [Ring R] (lam a : R) (m : ℕ) :
    paramJordanBlock lam a m = lam • (1 : Matrix (Fin m) (Fin m) R) + nilpotentSuperdiag a m := rfl

/-- Entrywise evaluation of `paramJordanBlock`. -/
@[simp, grind =]
theorem paramJordanBlock_apply {R : Type*} [Ring R] (lam a : R) (m : ℕ) (i j : Fin m) :
    paramJordanBlock lam a m i j =
      (if i = j then lam else 0) + if (i : ℕ) + 1 = (j : ℕ) then a else 0 := by
  simp [paramJordanBlock_def, Matrix.one_apply]

/-- Diagonal scaling matrix $\mathrm{diag}(1, a, a^2, \dots, a^{m-1})$ used to conjugate
`paramJordanBlock lam a m` to the unit-superdiagonal Jordan block `paramJordanBlock lam 1 m`. -/
def jordanScaleMatrix {R : Type*} [Ring R] (a : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.diagonal (fun i : Fin m ↦ a ^ (i : ℕ))

/-- Definitional unfolding of `jordanScaleMatrix`. -/
theorem jordanScaleMatrix_def {R : Type*} [Ring R] (a : R) (m : ℕ) :
    jordanScaleMatrix a m = Matrix.diagonal (fun i : Fin m ↦ a ^ (i : ℕ)) := rfl

/-- Entrywise evaluation of `jordanScaleMatrix`. -/
@[simp, grind =]
theorem jordanScaleMatrix_apply {R : Type*} [Ring R] (a : R) (m : ℕ) (i j : Fin m) :
    jordanScaleMatrix a m i j = if i = j then a ^ (i : ℕ) else 0 := by
  simp [jordanScaleMatrix_def, Matrix.diagonal_apply]

/-- For every unit $a \in R^\times$ over a commutative ring $R$, the diagonal matrix
$D_a = \mathrm{diag}(1, a, \dots, a^{m-1})$ is invertible with inverse $D_{a^{-1}}$ and conjugates
`paramJordanBlock lam (a : R) m` to the standard unit-superdiagonal Jordan block
`paramJordanBlock lam 1 m`. -/
theorem paramJordanBlock_similar_standard {R : Type*} [CommRing R] (lam : R) (a : Rˣ) (m : ℕ) :
    jordanScaleMatrix ((a⁻¹ : Rˣ) : R) m * jordanScaleMatrix (a : R) m = 1 ∧
      jordanScaleMatrix (a : R) m * jordanScaleMatrix ((a⁻¹ : Rˣ) : R) m = 1 ∧
      jordanScaleMatrix (a : R) m * paramJordanBlock lam (a : R) m *
        jordanScaleMatrix ((a⁻¹ : Rˣ) : R) m = paramJordanBlock lam 1 m := by
  have hmul : ∀ u v : Rˣ, u * v = 1 →
      jordanScaleMatrix (u : R) m * jordanScaleMatrix (v : R) m = 1 := by
    intro u v huv
    ext i j
    simp only [Matrix.mul_apply, jordanScaleMatrix_apply, Matrix.one_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with hij
    · subst hij
      rw [← mul_pow, ← Units.val_mul, huv, Units.val_one, one_pow]
    · exact mul_zero _
  refine ⟨hmul a⁻¹ a (inv_mul_cancel a), hmul a a⁻¹ (mul_inv_cancel a), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, jordanScaleMatrix_apply, paramJordanBlock_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  by_cases hij : i = j
  · subst hij
    have hns : ¬ (i : ℕ) + 1 = (i : ℕ) := by omega
    simp only [↓reduceIte, hns, add_zero]
    rw [mul_right_comm, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow,
      one_mul]
  · by_cases hsucc : (i : ℕ) + 1 = (j : ℕ)
    · simp only [hij, ↓reduceIte, hsucc, zero_add]
      rw [← hsucc, pow_succ']
      calc
        ((a : R) ^ (i : ℕ)) * (a : R) * (((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) ^ (i : ℕ))
            = ((a : R) * ((a⁻¹ : Rˣ) : R)) *
                (((a : R) ^ (i : ℕ)) * ((a⁻¹ : Rˣ) : R) ^ (i : ℕ)) := by ring
        _ = 1 := by
          rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, one_mul]
    · simp [hij, hsucc]

/-- The characteristic polynomial of the $m \times m$ parameterized Jordan block
$\mathbf{B}(\Lambda, a)$ is $(X - \Lambda)^m$. -/
theorem charpoly_paramJordanBlock {R : Type*} [CommRing R] (lam a : R) (m : ℕ) :
    (paramJordanBlock lam a m).charpoly = (Polynomial.X - Polynomial.C lam) ^ m := by
  induction m with
  | zero =>
    simp [Matrix.charpoly]
  | succ m ih =>
    rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol0 : ∀ i : Fin m, (paramJordanBlock lam a (m + 1)).charmatrix i.succ 0 = 0 := by
      intro i
      simp [Matrix.charmatrix]
    have hdiag0 :
        (paramJordanBlock lam a (m + 1)).charmatrix 0 0 = Polynomial.X - Polynomial.C lam := by
      simp [Matrix.charmatrix]
    have hsub :
        (paramJordanBlock lam a (m + 1)).charmatrix.submatrix Fin.succ Fin.succ =
          (paramJordanBlock lam a m).charmatrix := by
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.charmatrix, Matrix.diagonal_apply, Fin.succ_inj]
    have hsum0 : (∑ i : Fin m, (-1) ^ (i.succ : ℕ) *
        (paramJordanBlock lam a (m + 1)).charmatrix i.succ 0 *
        ((paramJordanBlock lam a (m + 1)).charmatrix.submatrix i.succ.succAbove Fin.succ).det) =
        0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hcol0 i]
      simp
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hdiag0, hsub]
    rw [hsum0, add_zero, ← Matrix.charpoly, ih, pow_succ']

end JordanBlocks

section PrescribedConstruction

/-- Dependent vertex index type $\bigsqcup_{j \in \mathrm{Fin}\,s} \mathrm{Fin}\,m_j$ for the
non-zero Jordan blocks of total cardinality $n = \sum_{j=0}^{s-1} m_j$. -/
abbrev BlockNode {R : Type*} {s : ℕ} (specs : Fin s → R × ℕ) : Type :=
  Σ j : Fin s, Fin (specs j).2

/-- Augmented vertex index type $\mathrm{Fin}\,1 \oplus \mathrm{BlockNode}(\mathrm{specs})$ of
total cardinality $n + 1$, where `Sum.inl 0` is the root node for $\Lambda^{(0)} = 0$. -/
abbrev RootedBlockNode {R : Type*} {s : ℕ} (specs : Fin s → R × ℕ) : Type :=
  Fin 1 ⊕ BlockNode specs

/-- The total number of vertices in `RootedBlockNode specs` is $1 + \sum_j m_j$. -/
theorem card_rootedBlockNode {R : Type*} {s : ℕ} (specs : Fin s → R × ℕ) :
    Fintype.card (RootedBlockNode specs) = 1 + ∑ j : Fin s, (specs j).2 := by
  simp

/-- The $(n + 1) \times (n + 1)$ prescribed Jordan canonical matrix
$\mathbf{J}_L = \mathrm{diag}(0, \mathbf{B}^{(1)}, \dots, \mathbf{B}^{(s)})$ (`eq:JLmat`). -/
def prescribedJordanMatrix {R : Type*} [Ring R] {s : ℕ} (specs : Fin s → R × ℕ) (a : R) :
    Matrix (RootedBlockNode specs) (RootedBlockNode specs) R :=
  Matrix.fromBlocks 0 0 0
    (Matrix.blockDiagonal' fun j ↦ paramJordanBlock (specs j).1 a (specs j).2)

/-- Definitional unfolding of `prescribedJordanMatrix`. -/
theorem prescribedJordanMatrix_def {R : Type*} [Ring R] {s : ℕ}
    (specs : Fin s → R × ℕ) (a : R) :
    prescribedJordanMatrix specs a =
      Matrix.fromBlocks 0 0 0
        (Matrix.blockDiagonal' fun j ↦ paramJordanBlock (specs j).1 a (specs j).2) := rfl

/-- The lower-triangular similarity matrix
$\mathbf{S} = \begin{pmatrix} 1 & \vec{0}_n^\top \\ \mathbf{u}_n & \mathbf{I}_n \end{pmatrix}$
(`eq:S`). -/
def laplacianSimilarityMatrix {R : Type*} [Ring R] (V : Type*) [DecidableEq V] :
    Matrix (Fin 1 ⊕ V) (Fin 1 ⊕ V) R :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ 1) 1

/-- Definitional unfolding of `laplacianSimilarityMatrix`. -/
theorem laplacianSimilarityMatrix_def {R : Type*} [Ring R] (V : Type*) [DecidableEq V] :
    laplacianSimilarityMatrix (R := R) V =
      Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ 1) 1 := rfl

/-- The exact inverse similarity matrix
$\mathbf{S}^{-1} = \begin{pmatrix} 1 & \vec{0}_n^\top \\ -\mathbf{u}_n & \mathbf{I}_n \end{pmatrix}$
(`eq:Sinv`). -/
def laplacianSimilarityInv {R : Type*} [Ring R] (V : Type*) [DecidableEq V] :
    Matrix (Fin 1 ⊕ V) (Fin 1 ⊕ V) R :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1

/-- Definitional unfolding of `laplacianSimilarityInv`. -/
theorem laplacianSimilarityInv_def {R : Type*} [Ring R] (V : Type*) [DecidableEq V] :
    laplacianSimilarityInv (R := R) V =
      Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1 := rfl

/-- Right-inverse identity $\mathbf{S}\mathbf{S}^{-1} = \mathbf{I}_{n+1}$. -/
theorem laplacianSimilarityMatrix_mul_inv {R : Type*} [Ring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    laplacianSimilarityMatrix (R := R) V * laplacianSimilarityInv (R := R) V = 1 := by
  rw [laplacianSimilarityMatrix_def, laplacianSimilarityInv_def, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Left-inverse identity $\mathbf{S}^{-1}\mathbf{S} = \mathbf{I}_{n+1}$. -/
theorem laplacianSimilarityInv_mul_self {R : Type*} [Ring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    laplacianSimilarityInv (R := R) V * laplacianSimilarityMatrix (R := R) V = 1 := by
  rw [laplacianSimilarityInv_def, laplacianSimilarityMatrix_def, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- The constructed Laplacian matrix $\mathbf{L} = \mathbf{S}\mathbf{J}_L\mathbf{S}^{-1}$
(`eq:L`). -/
def constructedLaplacian {R : Type*} [Ring R] {s : ℕ} (specs : Fin s → R × ℕ) (a : R) :
    Matrix (RootedBlockNode specs) (RootedBlockNode specs) R :=
  laplacianSimilarityMatrix (BlockNode specs) * prescribedJordanMatrix specs a *
    laplacianSimilarityInv (BlockNode specs)

/-- Definitional unfolding of `constructedLaplacian`. -/
theorem constructedLaplacian_def {R : Type*} [Ring R] {s : ℕ}
    (specs : Fin s → R × ℕ) (a : R) :
    constructedLaplacian specs a =
      laplacianSimilarityMatrix (BlockNode specs) * prescribedJordanMatrix specs a *
        laplacianSimilarityInv (BlockNode specs) := rfl

end PrescribedConstruction

section SpectrumAndBlockForm

private lemma charpoly_blockDiagonal' {o R : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have hcm : (Matrix.blockDiagonal' M).charmatrix =
      Matrix.blockDiagonal' fun i ↦ (M i).charmatrix := by
    refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
    by_cases hij : i₁ = i₂
    · subst hij
      by_cases hjj : j₁ = j₂
      · subst hjj; simp
      · have hne : (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₁, j₂⟩ :=
          fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne, hjj]
    · have hne : (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₂, j₂⟩ := fun h ↦ hij (Sigma.mk.inj h).1
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero, neg_zero]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal']
  rfl

/-- Similarity invariance yields the exact prescribed characteristic polynomial
$\chi(\mathbf{L}) = X \prod_{j=0}^{s-1} (X - \Lambda^{(j)})^{m_j}$. -/
theorem charpoly_constructedLaplacian {R : Type*} [CommRing R] {s : ℕ}
    (specs : Fin s → R × ℕ) (a : R) :
    (constructedLaplacian specs a).charpoly =
      Polynomial.X * ∏ j : Fin s, (Polynomial.X - Polynomial.C (specs j).1) ^ (specs j).2 := by
  rw [constructedLaplacian_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    laplacianSimilarityInv_mul_self, Matrix.one_mul, prescribedJordanMatrix_def,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_blockDiagonal']
  have hzero : (0 : Matrix (Fin 1) (Fin 1) R).charpoly = Polynomial.X := by
    simp [Matrix.charpoly]
  simp [hzero, charpoly_paramJordanBlock]

/-- Multiplying $\mathbf{S}^{-1}$ by the all-ones vector $\mathbf{u}_{n+1}$ yields the first
standard basis vector $\mathbf{e}_1 = (1, 0, \dots, 0)^\top$. -/
theorem laplacianSimilarityInv_mulVec_one {R : Type*} [Ring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    laplacianSimilarityInv (R := R) V *ᵥ (fun _ ↦ (1 : R)) =
      Sum.elim (fun _ : Fin 1 ↦ (1 : R)) (fun _ : V ↦ (0 : R)) := by
  ext (i | i)
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [laplacianSimilarityInv_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [laplacianSimilarityInv_def, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Zero row-sum property (`eq:Lsum0`): $\mathbf{L}\mathbf{u}_{n+1} = 0$. -/
theorem constructedLaplacian_mulVec_one {R : Type*} [Ring R] {s : ℕ}
    (specs : Fin s → R × ℕ) (a : R) :
    constructedLaplacian specs a *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  rw [constructedLaplacian_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    laplacianSimilarityInv_mulVec_one]
  have hJe : prescribedJordanMatrix specs a *ᵥ
      Sum.elim (fun _ : Fin 1 ↦ (1 : R)) (fun _ : BlockNode specs ↦ (0 : R)) = 0 := by
    ext (i | i) <;> simp [prescribedJordanMatrix_def, Matrix.mulVec, dotProduct]
  rw [hJe, Matrix.mulVec_zero]

/-- Explicit block decomposition of $\mathbf{L} = \mathbf{S}\mathbf{J}_L\mathbf{S}^{-1}$
(`CarlettiEtAlV2.tex:501-509`). -/
theorem constructedLaplacian_eq_fromBlocks {R : Type*} [Ring R] {s : ℕ}
    (specs : Fin s → R × ℕ) (a : R) :
    constructedLaplacian specs a =
      Matrix.fromBlocks 0 0
        (Matrix.of fun (jk : BlockNode specs) (_ : Fin 1) ↦
          -((paramJordanBlock (specs jk.1).1 a (specs jk.1).2 *ᵥ (fun _ ↦ 1)) jk.2))
        (Matrix.blockDiagonal' fun j ↦ paramJordanBlock (specs j).1 a (specs j).2) := by
  rw [constructedLaplacian_def, laplacianSimilarityMatrix_def, prescribedJordanMatrix_def,
    laplacianSimilarityInv_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · ext; simp
  · ext; simp
  · ext ⟨j, r⟩ k
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.blockDiagonal'_apply,
      Fintype.sum_sigma]
  · ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    simp [Matrix.blockDiagonal'_apply]

/-- Explicit evaluation of the $k$-th first-column block $-\mathbf{B}^{(k)}\mathbf{u}_{m_k} =
(-\Lambda^{(k)} - a, \dots, -\Lambda^{(k)} - a, -\Lambda^{(k)})^\top$
(`CarlettiEtAlV2.tex:517`). -/
theorem firstCol_block_apply {R : Type*} [Ring R] (lam a : R) (m : ℕ) (r : Fin m) :
    -(paramJordanBlock lam a m *ᵥ (fun _ ↦ (1 : R))) r =
      if (r : ℕ) + 1 < m then -lam - a else -lam := by
  simp only [Matrix.mulVec, dotProduct, paramJordanBlock_apply, mul_one, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with hr
  · have hsum : (∑ x : Fin m, if (r : ℕ) + 1 = (x : ℕ) then a else 0) = a := by
      rw [Finset.sum_eq_single ⟨(r : ℕ) + 1, hr⟩]
      · simp
      · intro b _ hb
        have hne : (r : ℕ) + 1 ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    abel
  · have hsum : (∑ x : Fin m, if (r : ℕ) + 1 = (x : ℕ) then a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hne : (r : ℕ) + 1 ≠ (b : ℕ) := by omega
      simp [hne]
    rw [hsum, add_zero]

/-- Diagonal entries of $\mathbf{L}$ (`eq:Ldiag`): $0$ at the root node and $\Lambda^{(j)}$ on
every node in block $j$. -/
theorem constructedLaplacian_diag {R : Type*} [Ring R] {s : ℕ}
    (specs : Fin s → R × ℕ) (a : R) :
    constructedLaplacian specs a (Sum.inl 0) (Sum.inl 0) = 0 ∧
      ∀ jk : BlockNode specs,
        constructedLaplacian specs a (Sum.inr jk) (Sum.inr jk) = (specs jk.1).1 := by
  rw [constructedLaplacian_eq_fromBlocks]
  refine ⟨by simp, fun ⟨j, r⟩ ↦ ?_⟩
  simp [Matrix.blockDiagonal'_apply]

end SpectrumAndBlockForm

section NetworkRealization

/-- Directed weighted adjacency matrix $A_{uv} = (1 - \delta_{uv}) L_{uv}$ extracted from
`constructedLaplacian specs a` (`CarlettiEtAlV2.tex:445`). -/
def constructedAdjacency {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ) :
    Matrix (RootedBlockNode specs) (RootedBlockNode specs) ℝ :=
  Matrix.of fun u v ↦ if u = v then 0 else constructedLaplacian specs a u v

/-- Definitional unfolding of `constructedAdjacency`. -/
theorem constructedAdjacency_def {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ) :
    constructedAdjacency specs a =
      Matrix.of fun u v ↦ if u = v then 0 else constructedLaplacian specs a u v := rfl

/-- Entrywise evaluation of `constructedAdjacency`. -/
@[simp, grind =]
theorem constructedAdjacency_apply {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ)
    (u v : RootedBlockNode specs) :
    constructedAdjacency specs a u v = if u = v then 0 else constructedLaplacian specs a u v := rfl

/-- Whenever $a \ge 0$ and $\Lambda^{(j)} \le -a$ for all $j$, every entry of
`constructedAdjacency specs a` is non-negative (`CarlettiEtAlV2.tex:515-533`). -/
theorem constructedAdjacency_nonneg {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hspec : ∀ j, (specs j).1 ≤ -a) :
    ∀ u v, 0 ≤ constructedAdjacency specs a u v := by
  intro u v
  rw [constructedAdjacency_apply]
  split_ifs with huv
  · exact le_rfl
  · rw [constructedLaplacian_eq_fromBlocks]
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        exact absurd (congrArg Sum.inl (Subsingleton.elim i j)) huv
      | inr jk =>
        simp
    | inr jk₁ =>
      cases v with
      | inl _ =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, firstCol_block_apply]
        have hlam : (specs jk₁.1).1 ≤ -a := hspec jk₁.1
        split_ifs <;> linarith
      | inr jk₂ =>
        rcases jk₁ with ⟨j₁, r₁⟩
        rcases jk₂ with ⟨j₂, r₂⟩
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
        split_ifs with hj
        · subst hj
          have hrne : r₁ ≠ r₂ := fun h ↦ huv (by simp [h])
          simp only [cast_eq, paramJordanBlock_apply, hrne, ↓reduceIte, zero_add]
          split_ifs
          · exact ha
          · exact le_rfl
        · exact le_rfl

/-- `constructedAdjacency specs a` is a `Matrix.IsNonnegWeightMatrix` whenever $0 \le a$ and
$\Lambda^{(j)} \le -a$ for all $j$. -/
theorem constructedAdjacency_isNonnegWeightMatrix {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hspec : ∀ j, (specs j).1 ≤ -a) :
    (constructedAdjacency specs a).IsNonnegWeightMatrix :=
  constructedAdjacency_nonneg specs a ha hspec

/-- The in-degree directed Laplacian of `constructedAdjacency specs a` equals
`constructedLaplacian specs a` identically. -/
theorem directedLaplacian_constructedAdjacency {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ) :
    directedLaplacian (constructedAdjacency specs a) = constructedLaplacian specs a := by
  have hrow : ∀ u : RootedBlockNode specs, ∑ v, constructedLaplacian specs a u v = 0 := by
    intro u
    have h := congrFun (constructedLaplacian_mulVec_one specs a) u
    simpa [Matrix.mulVec, dotProduct] using h
  ext u v
  rw [directedLaplacian_apply]
  by_cases huv : u = v
  · subst huv
    simp only [constructedAdjacency_apply, ↓reduceIte, zero_sub]
    have hsplit : ∑ w : RootedBlockNode specs, constructedLaplacian specs a u w =
        constructedLaplacian specs a u u +
          ∑ w ∈ Finset.univ.erase u, constructedLaplacian specs a u w :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
    have herase : (∑ w : RootedBlockNode specs,
        if u = w then (0 : ℝ) else constructedLaplacian specs a u w) =
          ∑ w ∈ Finset.univ.erase u, constructedLaplacian specs a u w := by
      have hite : ∀ w : RootedBlockNode specs,
          (if u = w then (0 : ℝ) else constructedLaplacian specs a u w) =
            if w ∈ Finset.univ.erase u then constructedLaplacian specs a u w else 0 := by
        intro w
        by_cases hwu : u = w
        · simp [hwu]
        · have hne : w ≠ u := Ne.symm hwu
          simp [hwu, hne]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [herase]
    linarith [hrow u]
  · simp [constructedAdjacency_apply, huv]

/-- Complete prescribed-spectrum network realization theorem: for $0 \le a$ and
$\Lambda^{(j)} \le -a$, `constructedAdjacency specs a` is a non-negative weighted directed
adjacency matrix whose directed Laplacian equals $\mathbf{L}$ and has characteristic polynomial
$X \prod_{j=0}^{s-1} (X - \Lambda^{(j)})^{m_j}$. -/
theorem constructedAdjacency_realizes_spectrum {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hspec : ∀ j, (specs j).1 ≤ -a) :
    (constructedAdjacency specs a).IsNonnegWeightMatrix ∧
      directedLaplacian (constructedAdjacency specs a) = constructedLaplacian specs a ∧
      (directedLaplacian (constructedAdjacency specs a)).charpoly =
        Polynomial.X * ∏ j : Fin s, (Polynomial.X - Polynomial.C (specs j).1) ^ (specs j).2 :=
  ⟨constructedAdjacency_isNonnegWeightMatrix specs a ha hspec,
    directedLaplacian_constructedAdjacency specs a,
    by rw [directedLaplacian_constructedAdjacency, charpoly_constructedLaplacian]⟩

/-- The root node `Sum.inl 0` has zero incoming edges (`A (Sum.inl 0) v = 0` for all `v`, so
its weighted in-degree `(constructedAdjacency specs a).outWeight (Sum.inl 0)` vanishes under the
paper's convention where $A_{uv}$ is the weight of the edge $v \to u$). -/
theorem constructedAdjacency_root_inWeight_zero {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ) :
    (∀ v, constructedAdjacency specs a (Sum.inl 0) v = 0) ∧
      (constructedAdjacency specs a).outWeight (Sum.inl 0) = 0 := by
  have hrow : ∀ v, constructedAdjacency specs a (Sum.inl 0) v = 0 := by
    intro v
    rw [constructedAdjacency_apply]
    split_ifs with hv
    · rfl
    · cases v with
      | inl j => exact absurd (congrArg Sum.inl (Subsingleton.elim 0 j)) hv
      | inr jk => simp [constructedLaplacian_eq_fromBlocks]
  exact ⟨hrow, by rw [Matrix.outWeight_def]; simp_rw [hrow]; simp⟩

/-- When $0 < a$ and $\Lambda^{(j)} < -a$ for every $j$, the root node `Sum.inl 0` sends a
strictly positive directed edge `Sum.inl 0 → Sum.inr jk` to every one of the $n = \sum_j m_j$
block nodes (maximal out-degree $k_1^{(\mathrm{out})} = n$). -/
theorem constructedAdjacency_root_out_edges {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ)
    (ha : 0 < a) (hspec : ∀ j, (specs j).1 < -a) :
    (∀ jk : BlockNode specs, 0 < constructedAdjacency specs a (Sum.inr jk) (Sum.inl 0)) ∧
      (Finset.univ.filter fun jk : BlockNode specs ↦
        0 < constructedAdjacency specs a (Sum.inr jk) (Sum.inl 0)).card =
          Fintype.card (BlockNode specs) := by
  have hedge : ∀ jk : BlockNode specs,
      0 < constructedAdjacency specs a (Sum.inr jk) (Sum.inl 0) := by
    intro jk
    rw [constructedAdjacency_apply, ite_eq_right_iff.mpr (by simp),
      constructedLaplacian_eq_fromBlocks]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, firstCol_block_apply]
    have hlam : (specs jk.1).1 < -a := hspec jk.1
    split_ifs <;> linarith
  refine ⟨hedge, ?_⟩
  rw [Finset.filter_true_of_mem (fun jk _ ↦ hedge jk), Finset.card_univ]

/-- Within each Jordan block $j$ of size $m_j$, consecutive nodes form a directed chain
$\langle j, r + 1 \rangle \to \langle j, r \rangle$ of edge weight $a$ (`A (Sum.inr ⟨j, r⟩)
(Sum.inr ⟨j, ⟨r + 1, hr⟩⟩) = a`), forming the folding-fan motif of Fig. `\ref{fig:figuremi}`. -/
theorem constructedAdjacency_block_chain {s : ℕ} (specs : Fin s → ℝ × ℕ) (a : ℝ)
    (j : Fin s) (r : Fin (specs j).2) (hr : (r : ℕ) + 1 < (specs j).2) :
    constructedAdjacency specs a (Sum.inr ⟨j, r⟩) (Sum.inr ⟨j, ⟨(r : ℕ) + 1, hr⟩⟩) = a := by
  have hrne : r ≠ ⟨(r : ℕ) + 1, hr⟩ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  have hne : (Sum.inr ⟨j, r⟩ : RootedBlockNode specs) ≠ Sum.inr ⟨j, ⟨(r : ℕ) + 1, hr⟩⟩ :=
    fun h ↦ hrne (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
  rw [constructedAdjacency_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    constructedLaplacian_eq_fromBlocks]
  simp [Matrix.blockDiagonal'_apply, hrne]

end NetworkRealization

end

end Papers.arxiv_2305_12930

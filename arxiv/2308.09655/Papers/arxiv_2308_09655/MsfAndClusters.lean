module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PiecewiseLinear.MasterStability
public import PaperLib.Dynamics.PiecewiseLinear.Saltation
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2308_09655.PwlModels
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Nonsmooth Master Stability Function, Graph Spectra, and Cluster Synchronization

Lean 4 formalization under standard Lean axioms of Sections 6.1–6.4 of Stephen Coombes,
Mustafa Şayli, Rüdiger Thul, Rachel Nicks, Mason A. Porter, and Yi Ming Lai, *Oscillatory
networks: Insights from piecewise-linear modeling*, `arXiv:2308.09655`
(`SIAMRevMaintex-arxiv.tex`, `\label{sec:strongly}`, lines 1168–1638).

## Main declarations

- **Section 6.1**: `msfDiffusiveNetworkRHS`, `msfGeneralNetworkRHS`,
  `msfDiffusiveNetworkRHS_sync`, `msfGeneralNetworkRHS_sync_const_rowSum`,
  `msfGeneralNetworkRHS_sync_balanced`, `msfVariational_kronecker_eq`, `msfNetworkMonodromy`,
  `msfNetworkMonodromy_conj_blockDiag`, `det_msfNetworkMonodromy`,
  `msfNetworkMonodromy_zero_mode_block`, `msfMonodromy_real_zero_eq_pwlMonodromy`.
- **Section 6.2**: `twoNodeReciprocalAdj`, `twoNodeModalP`,
  `outLaplacian_twoNodeReciprocal_eigs`, `twoNodeReciprocal_msf_monodromy_decoupling`.
- **Section 6.3**: `globalCoupling_spectrum`, `globalCoupling_eigenvalue_iff`,
  `starCoupling_spectrum`, `starCoupling_eigenvalue_iff`,
  `outLaplacian_rowCirculant_mulVec_circulantEigvec`, `circulantCoupling_spectrum`.
- **Section 6.4**: `networkSymmetryGroup`, `msfDiffusiveNetworkRHS_perm`, `clusterSyncSubspace`,
  `msfDiffusiveNetworkRHS_mem_clusterSyncSubspace`, `msfDiffusiveNetworkRHS_equitable_invariant`,
  `clusterIndicator`, `clusterVariationalMatrix`, `clusterVariationalMatrix_mulVec_uncurry`,
  `clusterVariationalMatrix_conj`, `clusterSaltationMatrix`, `clusterSaltationMatrix_conj`,
  `fiveNodeLaplacian`, `fiveNodeLaplacian_eq_outLaplacian`, `fiveNodeCluster`, `fiveNodeQuotient`,
  `isEquitablePartition_fiveNode`, `fiveNodeQuotient_charpoly_dvd`,
  `fiveNodeCluster_not_symmetry_orbit`, `fiveNodeReducedMatrix`, `fiveNode_reduced_matrix_eq`,
  `fiveNodeQ`, `fiveNodeBlockLaplacian`, `fiveNodeQ_mul_transpose`, `fiveNodeQ_transpose_mul`,
  `fiveNodeQ_conj_laplacian`, `fiveNodeQ_conj_indicators`, `fiveNode_blockDiag_eq`,
  `fiveNodeTransverseExp`, `fiveNodePsiT3`, `fiveNodePsiT4`, `fiveNodePsiT5`,
  `fiveNodeModalMatrix`, `fiveNodeSyncModalMonodromy`, `fiveNodeClusterMonodromy`,
  `fiveNode_cluster_monodromy_blockDiag`, `det_fiveNode_cluster_monodromy`,
  `fiveNodeSyncSaltation1`, `fiveNodeSyncSaltation2`, `erratum_fiveNode_saltation_singular`,
  `equitableClusterSubspace`, `merged_cluster_transverse_dim`,
  `erratum_merged_cluster_transverse_dim_fiveNode`.

## Source correspondence

- Section 6.1 (`\label{subsec:strongly}`): `\label{MSFnetworkEqn}`, `\label{MSFnetworkVar}`,
  `\label{MSFnetworkVarTensor}`, `\label{MSFnetworkMoreGeneral}`,
  `\label{MSFnetworkMoreGeneralSync}`, `\label{MSFnetworkVarEigfinalPWL2}`, `\label{Gamma}`.
- Section 6.2 (`\label{PWLthreemethodcomarisons}`, lines 1296–1300).
- Section 6.3 (`\label{sec:spectra}`, `\label{star}`, lines 1382–1426).
- Section 6.4 (`\label{ssec:symmetries}`, `\label{eq:ClusterVariational}`,
  `\label{eq:blockVariational}`, `\label{eq:Laplacian5}`, `\label{eq:saltation}`,
  transverse Floquet monodromies on lines 1576–1596, lines 1429–1636).

## Formalization notes

Two formula discrepancies in Section 6.4 of `SIAMRevMaintex-arxiv.tex` (`arXiv:2308.09655`;
Items #4–#5 in `README.md#formalization-notes`):
- **Item #4 — Line 1502 (merged-cluster transverse dimension)**: Merging two clusters in an
  $M$-cluster state ($2 \le M \le N$) gives $m(M - 1)$ longitudinal and $m(N - M + 1)$
  transverse dimensions (`merged_cluster_transverse_dim`), whereas line 1502 writes $m(M + 1)$
  ($8 \neq 6$ for $N = 5, M = 3, m = 2$; `erratum_merged_cluster_transverse_dim_fiveNode`).
- **Item #5 — Line 1553 (single-cluster 4D saltation operator)**: When only cluster $i$
  switches, the 4D saltation matrix is $P_1 \otimes S_1 + P_2 \otimes I_2$ or
  $P_1 \otimes I_2 + P_2 \otimes S_2$ (`fiveNodeSyncSaltation1`, `fiveNodeSyncSaltation2`),
  whereas $P_i \otimes S_i$ on line 1553 is singular even on the continuous absolute PWL model
  where $S_i = I_2$ (`erratum_fiveNode_saltation_singular`).
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2308_09655

/-! ### 1. Section 6.1: Diffusive & General Coupled Networks and Nonsmooth MSF -/

/-- Diffusively coupled network RHS: $\dot{x}_i = f(x_i) - \sigma \sum_j L_{ij} H(x_j)$. -/
def msfDiffusiveNetworkRHS {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  f (x i) - σ • ∑ j : Fin N, L i j • H (x j)

theorem msfDiffusiveNetworkRHS_def {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin m → ℝ) (i : Fin N) :
    msfDiffusiveNetworkRHS f H σ L x i = f (x i) - σ • ∑ j : Fin N, L i j • H (x j) := rfl

@[simp, grind =]
theorem msfDiffusiveNetworkRHS_apply {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin m → ℝ) (i : Fin N) (a : Fin m) :
    msfDiffusiveNetworkRHS f H σ L x i a = f (x i) a - σ * ∑ j : Fin N, L i j * H (x j) a := by
  simp [msfDiffusiveNetworkRHS_def, Finset.sum_apply]

/-- General coupled network RHS: $\dot{x}_i = f(x_i) + \sigma \sum_j W_{ij} H(x_j)$. -/
def msfGeneralNetworkRHS {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin m → ℝ) (i : Fin N) : Fin m → ℝ :=
  f (x i) + σ • ∑ j : Fin N, W i j • H (x j)

theorem msfGeneralNetworkRHS_def {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin m → ℝ) (i : Fin N) :
    msfGeneralNetworkRHS f H σ W x i = f (x i) + σ • ∑ j : Fin N, W i j • H (x j) := rfl

@[simp, grind =]
theorem msfGeneralNetworkRHS_apply {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin m → ℝ) (i : Fin N) (a : Fin m) :
    msfGeneralNetworkRHS f H σ W x i a = f (x i) a + σ * ∑ j : Fin N, W i j * H (x j) a := by
  simp [msfGeneralNetworkRHS_def, Finset.sum_apply]

/-- **Synchronization-manifold invariance** for `W.outLaplacian`. -/
theorem msfDiffusiveNetworkRHS_sync {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (s : Fin m → ℝ) (i : Fin N) :
    msfDiffusiveNetworkRHS f H σ W.outLaplacian (fun _ ↦ s) i = f s := by
  rw [msfDiffusiveNetworkRHS_def, Dynamics.sum_outLaplacian_smul_const, smul_zero, sub_zero]

/-- **Constant-row-sum reduction**: $\sum_j W_{ij} = c \implies f(s) + (\sigma c) H(s)$. -/
theorem msfGeneralNetworkRHS_sync_const_rowSum {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (σ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = c)
    (s : Fin m → ℝ) (i : Fin N) :
    msfGeneralNetworkRHS f H σ W (fun _ ↦ s) i = f s + (σ * c) • H s := by
  rw [msfGeneralNetworkRHS_def, Dynamics.sum_coupling_const_rowSum hrow (H s) i, smul_smul]

/-- **Balanced-network invariance**: $\sum_j W_{ij} = 0 \implies f(s)$ independent of $\sigma$. -/
theorem msfGeneralNetworkRHS_sync_balanced {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (σ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ} (hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = 0)
    (s : Fin m → ℝ) (i : Fin N) :
    msfGeneralNetworkRHS f H σ W (fun _ ↦ s) i = f s := by
  rw [msfGeneralNetworkRHS_sync_const_rowSum f H σ hrow s i, mul_zero, zero_smul, add_zero]

/-- **Componentwise-to-Kronecker variational equivalence** (`\label{MSFnetworkVarTensor}`). -/
theorem msfVariational_kronecker_eq {m N : ℕ} (Df DH : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (δx : Fin N → Fin m → ℝ) (i : Fin N) (a : Fin m) :
    (Df *ᵥ δx i - σ • (DH *ᵥ ∑ j : Fin N, L i j • δx j)) a =
      ((((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Df) - σ • (L ⊗ₖ DH)) *ᵥ Function.uncurry δx)
        (i, a) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.smul_apply, Matrix.one_kronecker_eq_blockDiagLeft, Matrix.blockDiagLeft_mulVec]
  congr 1; simp only [smul_eq_mul]; congr 1
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
    Matrix.kroneckerMap_apply, Function.uncurry_apply_pair, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Full $M$-stage nonsmooth PWL network monodromy matrix over $\mathbb{C}$. -/
noncomputable def msfNetworkMonodromy {N m M : ℕ} (L : Matrix (Fin N) (Fin N) ℂ)
    (A S : Fin M → Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (T : Fin M → ℂ) (σ : ℂ) : Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ :=
  (List.ofFn fun i : Fin M ↦
    ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ S i) *
      NormedSpace.exp (T i • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A i - σ • (L ⊗ₖ J)))).reverse.prod

theorem msfNetworkMonodromy_def {N m M : ℕ} (L : Matrix (Fin N) (Fin N) ℂ)
    (A S : Fin M → Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (T : Fin M → ℂ) (σ : ℂ) :
    msfNetworkMonodromy L A S J T σ =
      (List.ofFn fun i : Fin M ↦
        ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ S i) *
          NormedSpace.exp
            (T i • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A i - σ • (L ⊗ₖ J)))).reverse.prod := rfl

/-- **Nonsmooth MSF monodromy block-diagonalization** into `msfMonodromy` blocks at
$\beta_l = \sigma\lambda_l$. -/
theorem msfNetworkMonodromy_conj_blockDiag {N m M : ℕ} {P Pinv L : Matrix (Fin N) (Fin N) ℂ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : Fin N → ℂ}
    (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (A S : Fin M → Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (T : Fin M → ℂ) (σ : ℂ) :
    (Pinv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        msfNetworkMonodromy L A S J T σ * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      Matrix.blockDiagLeft (fun l ↦ Dynamics.msfMonodromy A S J T (σ * lam l)) :=
  Dynamics.msf_monodromy_blockDiag hPinv hP hdiag A S J T σ

/-- **Nonsmooth MSF monodromy determinant factorization** into modal MSF determinants. -/
theorem det_msfNetworkMonodromy {N m M : ℕ} {P Pinv L : Matrix (Fin N) (Fin N) ℂ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : Fin N → ℂ}
    (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (A S : Fin M → Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (T : Fin M → ℂ) (σ : ℂ) :
    (msfNetworkMonodromy L A S J T σ).det =
      ∏ l : Fin N, (Dynamics.msfMonodromy A S J T (σ * lam l)).det :=
  Dynamics.det_msf_network_monodromy hPinv hP hdiag A S J T σ

/-- **Tangential zero-mode recovery**: at $\lambda_0 = 0$, the $0$-th block recovers
`Dynamics.msfMonodromy A S J T 0`. -/
theorem msfNetworkMonodromy_zero_mode_block {N m M : ℕ}
    {P Pinv L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : Fin (N + 1) → ℂ}
    (hdiag : Pinv * L * P = Matrix.diagonal lam) (hlam0 : lam 0 = 0)
    (A S : Fin M → Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (T : Fin M → ℂ) (σ : ℂ) (a b : Fin m) :
    ((Pinv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        msfNetworkMonodromy L A S J T σ * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) (0, a) (0, b) =
      Dynamics.msfMonodromy A S J T 0 a b := by
  rw [msfNetworkMonodromy_conj_blockDiag hPinv hP hdiag A S J T σ,
    Matrix.blockDiagLeft_apply, ite_eq_left rfl, hlam0, mul_zero]

/-- Over $\mathbb{R}$, `Dynamics.msfMonodromy` at $\beta = 0$ equals `Dynamics.pwlMonodromy`. -/
theorem msfMonodromy_real_zero_eq_pwlMonodromy {m M : ℕ}
    (A S : Fin M → Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin m) ℝ) (T : Fin M → ℝ) :
    Dynamics.msfMonodromy A S J T (0 : ℝ) = Dynamics.pwlMonodromy A S T := by
  simp [Dynamics.msfMonodromy_def, Dynamics.pwlMonodromy_def]

/-! ### 2. Section 6.2: Reciprocal $N = 2$ Oscillator Network -/

/-- Adjacency matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ of the reciprocal $N = 2$
oscillator network. -/
def twoNodeReciprocalAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem twoNodeReciprocalAdj_def :
    twoNodeReciprocalAdj = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl

@[simp, grind =]
theorem twoNodeReciprocalAdj_apply (i j : Fin 2) :
    twoNodeReciprocalAdj i j = if i = j then 0 else 1 := rfl

/-- Modal matrix $P = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$
($P^{-1} = \frac{1}{2} P$). -/
def twoNodeModalP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

theorem twoNodeModalP_def :
    twoNodeModalP = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1 := rfl

@[simp, grind =]
theorem twoNodeModalP_apply (i j : Fin 2) :
    twoNodeModalP i j = if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- **Reciprocal $N = 2$ Laplacian eigendecomposition**: $L [1, 1]^\top = 0$,
$L [1, -1]^\top = 2 [1, -1]^\top$, and $P^{-1} L P = \mathrm{diag}(0, 2)$. -/
theorem outLaplacian_twoNodeReciprocal_eigs :
    let L := twoNodeReciprocalAdj.outLaplacian
    let P := twoNodeModalP
    let Pinv := (1 / 2 : ℝ) • twoNodeModalP
    L *ᵥ ![1, 1] = 0 ∧ L *ᵥ ![1, -1] = (2 : ℝ) • ![1, -1] ∧
    Pinv * P = 1 ∧ P * Pinv = 1 ∧ Pinv * L * P = Matrix.diagonal ![0, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.outLaplacian_apply,
        Matrix.outWeight_def]
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.outLaplacian_apply,
        Matrix.outWeight_def] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, twoNodeModalP]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, twoNodeModalP]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, twoNodeModalP,
        Matrix.outLaplacian_apply, Matrix.outWeight_def, twoNodeReciprocalAdj]

/-- **Reciprocal $N = 2$ nonsmooth MSF decoupling** with transverse parameter
$\beta = 2\sigma$. -/
theorem twoNodeReciprocal_msf_monodromy_decoupling {m M : ℕ}
    (A S : Fin M → Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin m) ℝ)
    (T : Fin M → ℝ) (σ : ℝ) :
    let L := twoNodeReciprocalAdj.outLaplacian
    let P := twoNodeModalP
    let Pinv := (1 / 2 : ℝ) • twoNodeModalP
    (Pinv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        (List.ofFn fun i : Fin M ↦
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ S i) *
            NormedSpace.exp
              (T i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A i - σ • (L ⊗ₖ J)))).reverse.prod *
        (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.blockDiagLeft
        ![Dynamics.msfMonodromy A S J T 0, Dynamics.msfMonodromy A S J T (2 * σ)] := by
  obtain ⟨_, _, hPinv, hP, hdiag⟩ := outLaplacian_twoNodeReciprocal_eigs
  dsimp only
  rw [Dynamics.msf_monodromy_blockDiag hPinv hP hdiag A S J T σ]
  congr 1; funext l; fin_cases l <;> simp [mul_comm]

/-! ### 3. Section 6.3: Canonical Graph Spectra -/

private lemma sum_two_opposite_eq_zero {N : ℕ} (i₀ i₁ : Fin N) (hne : i₀ ≠ i₁) :
    ∑ j : Fin N, (if j = i₀ then (1 : ℝ) else if j = i₁ then -1 else 0) = 0 := by
  rw [Finset.sum_eq_add i₀ i₁ hne]
  · simp [hne.symm]
  · intro c _ hc; simp [hc.1, hc.2]
  · simp
  · simp

/-- **Global coupling and Laplacian spectra** ($w_{ij} = N^{-1}$, $N \neq 0$). -/
theorem globalCoupling_spectrum {N : ℕ} (hN : N ≠ 0) :
    Dynamics.globalCouplingMatrix N *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
    (∀ u : Fin N → ℝ, ∑ j : Fin N, u j = 0 → Dynamics.globalCouplingMatrix N *ᵥ u = 0) ∧
    (Dynamics.globalCouplingMatrix N).outLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
    (∀ u : Fin N → ℝ, ∑ j : Fin N, u j = 0 →
      (Dynamics.globalCouplingMatrix N).outLaplacian *ᵥ u = u) :=
  ⟨Dynamics.globalCouplingMatrix_mulVec_one hN,
    fun _ hu ↦ Dynamics.globalCouplingMatrix_mulVec_of_sum_eq_zero hu,
    Dynamics.outLaplacian_globalCouplingMatrix_mulVec_one N,
    fun _ hu ↦ Dynamics.outLaplacian_globalCouplingMatrix_mulVec_of_sum_eq_zero hN hu⟩

/-- **Complete eigenvalue classification of global coupling** ($N \ge 2$): $\mu \in \{1, 0\}$. -/
theorem globalCoupling_eigenvalue_iff {N : ℕ} (hN : 2 ≤ N) (μ : ℝ) :
    (∃ u : Fin N → ℝ, u ≠ 0 ∧ Dynamics.globalCouplingMatrix N *ᵥ u = μ • u) ↔ μ = 1 ∨ μ = 0 := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  constructor
  · rintro ⟨u, hu, heig⟩
    by_cases hsum : ∑ j : Fin N, u j = 0
    · right
      rw [Dynamics.globalCouplingMatrix_mulVec_of_sum_eq_zero hsum] at heig
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      have hi' := congrFun heig.symm i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi'
      exact hi'.resolve_right hi
    · left
      have hsum_eq := congrArg (fun v : Fin N → ℝ ↦ ∑ i : Fin N, v i) heig
      simp only [Matrix.mulVec, dotProduct, Dynamics.globalCouplingMatrix_apply,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hNR] at hsum_eq
      exact mul_right_cancel₀ hsum (by linear_combination -hsum_eq)
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h ⟨0, by omega⟩,
        by simpa using Dynamics.globalCouplingMatrix_mulVec_one hN0⟩
    · refine ⟨fun j ↦ if j = ⟨0, by omega⟩ then 1 else if j = ⟨1, by omega⟩ then -1 else 0,
        fun h ↦ by simpa using congrFun h ⟨0, by omega⟩, ?_⟩
      simpa using Dynamics.globalCouplingMatrix_mulVec_of_sum_eq_zero
        (sum_two_opposite_eq_zero ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]))

/-- **Star coupling and Laplacian spectra** ($K = N - 1$, $N = n + 1 \ge 2$). -/
theorem starCoupling_spectrum {n : ℕ} (hn : n ≠ 0) :
    let W := Dynamics.starCouplingMatrix n (n : ℝ)
    let uAlt : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then -1 else 1
    W *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧ W *ᵥ uAlt = (-1 : ℝ) • uAlt ∧
    (∀ u : Fin (n + 1) → ℝ, u 0 = 0 → ∑ j : Fin (n + 1), u j = 0 → W *ᵥ u = 0) ∧
    W.outLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
    W.outLaplacian *ᵥ uAlt = (2 : ℝ) • uAlt ∧
    (∀ u : Fin (n + 1) → ℝ, u 0 = 0 → ∑ j : Fin (n + 1), u j = 0 →
      W.outLaplacian *ᵥ u = u) :=
  ⟨Dynamics.starCouplingMatrix_mulVec_one hn, Dynamics.starCouplingMatrix_mulVec_alt hn,
    fun _ hu0 hsum ↦ Dynamics.starCouplingMatrix_mulVec_of_leaf_sum_zero hu0 hsum,
    Dynamics.outLaplacian_starCouplingMatrix_mulVec_one n,
    Dynamics.outLaplacian_starCouplingMatrix_mulVec_alt hn,
    fun _ hu0 hsum ↦
      Dynamics.outLaplacian_starCouplingMatrix_mulVec_of_leaf_sum_zero hn hu0 hsum⟩

/-- **Complete eigenvalue classification of star coupling** ($N = n + 1 \ge 3$):
$\mu \in \{1, -1, 0\}$. -/
theorem starCoupling_eigenvalue_iff {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    (∃ u : Fin (n + 1) → ℝ, u ≠ 0 ∧ Dynamics.starCouplingMatrix n (n : ℝ) *ᵥ u = μ • u) ↔
      μ = 1 ∨ μ = -1 ∨ μ = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  constructor
  · rintro ⟨u, hu, heig⟩
    have hleaf : ∀ j : Fin n, u 0 = μ * u j.succ := fun j ↦ by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ_ne_zero] using
        congrFun heig j.succ
    by_cases hu0 : u 0 = 0
    · right; right
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      have hi0 : i ≠ 0 := by rintro rfl; exact hi hu0
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      have hj := hleaf j; rw [hu0] at hj
      exact (mul_eq_zero.mp hj.symm).resolve_right hi
    · have hhub := congrFun heig 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Dynamics.starCouplingMatrix_apply,
        ↓reduceIte, zero_mul, zero_add, Fin.succ_ne_zero, ← Finset.mul_sum, Pi.smul_apply,
        smul_eq_mul] at hhub
      have hmul : μ * ((n : ℝ)⁻¹ * ∑ x : Fin n, u x.succ) = μ * (μ * u 0) :=
        congrArg (μ * ·) hhub
      have hlhs : μ * ((n : ℝ)⁻¹ * ∑ x : Fin n, u x.succ) = u 0 := by
        rw [← mul_left_comm, Finset.mul_sum]; simp_rw [← hleaf]; simp [hnR]
      rw [hlhs] at hmul
      have hsq : μ ^ 2 = 1 := mul_right_cancel₀ hu0 (by linear_combination -hmul)
      rcases sq_eq_one_iff.mp hsq with rfl | rfl
      · left; rfl
      · right; left; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0,
        by simpa using Dynamics.starCouplingMatrix_mulVec_one hn0⟩
    · exact ⟨fun i ↦ if i = 0 then -1 else 1, fun h ↦ by simpa using congrFun h 0,
        Dynamics.starCouplingMatrix_mulVec_alt hn0⟩
    · refine ⟨fun j ↦ if j = ⟨1, by omega⟩ then 1 else if j = ⟨2, by omega⟩ then -1 else 0,
        fun h ↦ by simpa using congrFun h ⟨1, by omega⟩, ?_⟩
      simpa using Dynamics.starCouplingMatrix_mulVec_of_leaf_sum_zero (by simp [Fin.ext_iff])
        (sum_two_opposite_eq_zero ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]))

/-- **Out-Laplacian spectrum of a row-circulant coupling matrix**. -/
theorem outLaplacian_rowCirculant_mulVec_circulantEigvec {N : ℕ} (hN : N ≠ 0)
    (w : Fin N → ℝ) (l : Fin N) :
    (Matrix.rowCirculant w).outLaplacian.map Complex.ofReal *ᵥ
        Dynamics.circulantEigvec N l =
      ((∑ j : Fin N, (w j : ℂ)) - Dynamics.circulantEigval w l) •
        Dynamics.circulantEigvec N l := by
  have : NeZero N := ⟨hN⟩
  have hrow : ∀ i : Fin N, ∑ j : Fin N, Matrix.rowCirculant w i j = ∑ j : Fin N, w j :=
    fun i ↦ by
      simp only [Matrix.rowCirculant_apply]
      exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
  have hL : (Matrix.rowCirculant w).outLaplacian.map Complex.ofReal =
      (∑ j : Fin N, (w j : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Matrix.rowCirculant w).map Complex.ofReal := by
    ext i j
    simp only [Matrix.map_apply, Matrix.outLaplacian_apply, Matrix.outWeight_def, hrow i,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [hL, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Dynamics.rowCirculant_mulVec_circulantEigvec hN w l, sub_smul]

/-- **Circulant coupling spectral summary**: Fourier eigenvectors and real symmetric
eigenvalues. -/
theorem circulantCoupling_spectrum {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hsym : ∀ j : Fin N, w (-j) = w j) (l : Fin N) :
    (Matrix.rowCirculant w).map Complex.ofReal *ᵥ Dynamics.circulantEigvec N l =
      Dynamics.circulantEigval w l • Dynamics.circulantEigvec N l ∧
    (Dynamics.circulantEigval w l).im = 0 ∧
    Dynamics.circulantEigval w (-l) = Dynamics.circulantEigval w l :=
  ⟨Dynamics.rowCirculant_mulVec_circulantEigvec (NeZero.ne N) w l,
    Dynamics.circulantEigval_real_of_symm hsym l,
    Dynamics.circulantEigval_neg_of_symm hsym l⟩

/-! ### 4. Section 6.4: Symmetries, Equitable Partitions, and Cluster Conjugation -/

/-- The **network permutation symmetry group**
$\Gamma = \{\gamma \in S_N \mid M_\gamma L = L M_\gamma\}$. -/
def networkSymmetryGroup {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {γ | γ.permMatrix ℝ * L = L * γ.permMatrix ℝ}
  one_mem' := by simp
  mul_mem' {α β} hα hβ := by
    change α.permMatrix ℝ * L = L * α.permMatrix ℝ at hα
    change β.permMatrix ℝ * L = L * β.permMatrix ℝ at hβ
    change (α * β).permMatrix ℝ * L = L * (α * β).permMatrix ℝ
    rw [← Matrix.permMatrix_commute_iff] at hα hβ ⊢
    intro i j; simp [Equiv.Perm.mul_apply, hα, hβ]
  inv_mem' {γ} hγ := by
    change γ.permMatrix ℝ * L = L * γ.permMatrix ℝ at hγ
    change γ⁻¹.permMatrix ℝ * L = L * γ⁻¹.permMatrix ℝ
    rw [← Matrix.permMatrix_commute_iff] at hγ ⊢
    intro i j; simpa using (hγ (γ⁻¹ i) (γ⁻¹ j)).symm

@[simp, grind =]
theorem mem_networkSymmetryGroup_iff {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    {γ : Equiv.Perm (Fin N)} :
    γ ∈ networkSymmetryGroup L ↔ γ.permMatrix ℝ * L = L * γ.permMatrix ℝ := Iff.rfl

/-- Entrywise characterization: $\gamma \in \mathrm{networkSymmetryGroup}(L)$ iff
$L_{\gamma(i), \gamma(j)} = L_{ij}$ for all $i, j$. -/
theorem mem_networkSymmetryGroup_iff_apply {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    {γ : Equiv.Perm (Fin N)} :
    γ ∈ networkSymmetryGroup L ↔ ∀ i j : Fin N, L (γ i) (γ j) = L i j :=
  (Matrix.permMatrix_commute_iff γ L).symm

/-- **Permutation equivariance of `msfDiffusiveNetworkRHS`** under $\gamma \in \Gamma$. -/
theorem msfDiffusiveNetworkRHS_perm {m N : ℕ} (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ)
    {L : Matrix (Fin N) (Fin N) ℝ} {γ : Equiv.Perm (Fin N)} (hγ : γ ∈ networkSymmetryGroup L)
    (x : Fin N → Fin m → ℝ) (i : Fin N) :
    msfDiffusiveNetworkRHS f H σ L (fun j ↦ x (γ j)) i =
      msfDiffusiveNetworkRHS f H σ L x (γ i) := by
  have hL := mem_networkSymmetryGroup_iff_apply.mp hγ
  rw [msfDiffusiveNetworkRHS_def, msfDiffusiveNetworkRHS_def]; congr 2
  calc
    ∑ j : Fin N, L i j • H (x (γ j))
      = ∑ j : Fin N, L (γ i) (γ j) • H (x (γ j)) := by simp_rw [hL i]
    _ = ∑ k : Fin N, L (γ i) k • H (x k) := Fintype.sum_equiv γ _ _ fun _ ↦ rfl

/-- The **fixed-point / cluster synchrony subspace**
$\mathrm{Fix}(S) = \{x \mid \forall \gamma \in S, x_{\gamma(i)} = x_i\}$. -/
def clusterSyncSubspace {N m : ℕ} (S : Subgroup (Equiv.Perm (Fin N))) :
    Submodule ℝ (Fin N → Fin m → ℝ) where
  carrier := {x | ∀ γ ∈ S, ∀ i : Fin N, x (γ i) = x i}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy γ hγ i := by simp [hx γ hγ i, hy γ hγ i]
  smul_mem' c x hx γ hγ i := by simp [hx γ hγ i]

@[simp, grind =]
theorem mem_clusterSyncSubspace_iff {N m : ℕ} {S : Subgroup (Equiv.Perm (Fin N))}
    {x : Fin N → Fin m → ℝ} :
    x ∈ clusterSyncSubspace S ↔ ∀ γ ∈ S, ∀ i : Fin N, x (γ i) = x i := Iff.rfl

/-- **Flow-invariance of symmetry cluster states**: if $S \le \mathrm{networkSymmetryGroup}(L)$,
`msfDiffusiveNetworkRHS f H σ L` maps `clusterSyncSubspace S` into itself. -/
theorem msfDiffusiveNetworkRHS_mem_clusterSyncSubspace {N m : ℕ}
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ) {L : Matrix (Fin N) (Fin N) ℝ}
    {S : Subgroup (Equiv.Perm (Fin N))} (hS : S ≤ networkSymmetryGroup L)
    {x : Fin N → Fin m → ℝ} (hx : x ∈ clusterSyncSubspace S) :
    msfDiffusiveNetworkRHS f H σ L x ∈ clusterSyncSubspace S := by
  intro γ hγ i
  rw [← msfDiffusiveNetworkRHS_perm f H σ (hS hγ) x i,
    show (fun j ↦ x (γ j)) = x from funext (hx γ hγ)]

/-- **Quotient dynamics and flow-invariance of equitable Laplacian clusters**. -/
theorem msfDiffusiveNetworkRHS_equitable_invariant {N M m : ℕ}
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (σ : ℝ) {L : Matrix (Fin N) (Fin N) ℝ}
    {c : Fin N → Fin M} {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQ : ∀ i : Fin N, ∀ l : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ c j = l), L i j = Q (c i) l)
    {x : Fin N → Fin m → ℝ} {s : Fin M → Fin m → ℝ} (hx : ∀ i : Fin N, x i = s (c i))
    (i : Fin N) :
    msfDiffusiveNetworkRHS f H σ L x i = f (s (c i)) - σ • ∑ l : Fin M, Q (c i) l • H (s l) := by
  rw [msfDiffusiveNetworkRHS_def, hx i]; congr 2
  have hmap : ∀ j ∈ (Finset.univ : Finset (Fin N)), c j ∈ (Finset.univ : Finset (Fin M)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc
    ∑ j ∈ Finset.univ.filter (fun j ↦ c j = l), L i j • H (x j)
      = ∑ j ∈ Finset.univ.filter (fun j ↦ c j = l), L i j • H (s l) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hx j, (Finset.mem_filter.mp hj).2]
    _ = Q (c i) l • H (s l) := by rw [← Finset.sum_smul, hQ i l]

/-- Diagonal cluster-indicator matrix $E^{(k)} = \mathrm{diag}(\mathbf{1}_{c(i) = k})$. -/
def clusterIndicator {N M : ℕ} (c : Fin N → Fin M) (k : Fin M) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ if c i = k then 1 else 0

theorem clusterIndicator_def {N M : ℕ} (c : Fin N → Fin M) (k : Fin M) :
    clusterIndicator c k = Matrix.diagonal fun i ↦ if c i = k then 1 else 0 := rfl

@[simp, grind =]
theorem clusterIndicator_apply {N M : ℕ} (c : Fin N → Fin M) (k : Fin M) (i j : Fin N) :
    clusterIndicator c k i j = if i = j then (if c i = k then 1 else 0) else 0 := by
  rw [clusterIndicator_def, Matrix.diagonal_apply]

/-- Partition of unity $\sum_{k=1}^M E^{(k)} = I_N$. -/
theorem sum_clusterIndicator {N M : ℕ} (c : Fin N → Fin M) :
    ∑ k : Fin M, clusterIndicator c k = (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j; rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Full $m N \times m N$ Kronecker variational matrix about an $M$-cluster state. -/
def clusterVariationalMatrix {N M m : ℕ} (c : Fin N → Fin M) (L : Matrix (Fin N) (Fin N) ℝ)
    (Df DH : Fin M → Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  ∑ k : Fin M, clusterIndicator c k ⊗ₖ Df k -
    σ • ∑ k : Fin M, (L * clusterIndicator c k) ⊗ₖ DH k

theorem clusterVariationalMatrix_def {N M m : ℕ} (c : Fin N → Fin M)
    (L : Matrix (Fin N) (Fin N) ℝ) (Df DH : Fin M → Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) :
    clusterVariationalMatrix c L Df DH σ =
      ∑ k : Fin M, clusterIndicator c k ⊗ₖ Df k -
        σ • ∑ k : Fin M, (L * clusterIndicator c k) ⊗ₖ DH k := rfl

/-- **Componentwise action of `clusterVariationalMatrix`** on $U = \mathrm{uncurry}(\delta x)$. -/
theorem clusterVariationalMatrix_mulVec_uncurry {N M m : ℕ} (c : Fin N → Fin M)
    (L : Matrix (Fin N) (Fin N) ℝ) (Df DH : Fin M → Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (δx : Fin N → Fin m → ℝ) (i : Fin N) (a : Fin m) :
    (clusterVariationalMatrix c L Df DH σ *ᵥ Function.uncurry δx) (i, a) =
      (Df (c i) *ᵥ δx i - σ • ∑ j : Fin N, L i j • (DH (c j) *ᵥ δx j)) a := by
  rw [clusterVariationalMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.smul_apply]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      clusterIndicator_apply, ← Finset.univ_product_univ, Finset.sum_product,
      Function.uncurry_apply_pair]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_eq_single (c i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro j _ hji; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hji]
    · simp
  · simp only [smul_eq_mul]; congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      clusterIndicator_def, Matrix.mul_diagonal, ← Finset.univ_product_univ, Finset.sum_product,
      Function.uncurry_apply_pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_eq_single (c j)]
    · simp [mul_assoc]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

/-- **Cluster variational similarity** under $Q \otimes I_m$. -/
theorem clusterVariationalMatrix_conj {N M m : ℕ} {Q Qinv : Matrix (Fin N) (Fin N) ℝ}
    (hQinv : Qinv * Q = 1) (c : Fin N → Fin M) (L : Matrix (Fin N) (Fin N) ℝ)
    (Df DH : Fin M → Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) :
    (Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        clusterVariationalMatrix c L Df DH σ * (Qinv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      ∑ k : Fin M, (Q * clusterIndicator c k * Qinv) ⊗ₖ Df k -
        σ • ∑ k : Fin M, ((Q * L * Qinv) * (Q * clusterIndicator c k * Qinv)) ⊗ₖ DH k :=
  Dynamics.cluster_variational_conj hQinv L (clusterIndicator c) Df DH σ

/-- Full $m N \times m N$ cluster saltation matrix $S = \sum_{k=1}^M E^{(k)} \otimes S_k$. -/
def clusterSaltationMatrix {N M m : ℕ} (c : Fin N → Fin M)
    (S : Fin M → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  ∑ k : Fin M, clusterIndicator c k ⊗ₖ S k

theorem clusterSaltationMatrix_def {N M m : ℕ} (c : Fin N → Fin M)
    (S : Fin M → Matrix (Fin m) (Fin m) ℝ) :
    clusterSaltationMatrix c S = ∑ k : Fin M, clusterIndicator c k ⊗ₖ S k := rfl

/-- When all cluster saltation matrices equal $I_m$, `clusterSaltationMatrix` equals $I_{m N}$. -/
@[simp]
theorem clusterSaltationMatrix_one {N M m : ℕ} (c : Fin N → Fin M) :
    clusterSaltationMatrix c (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; have hsum := congrFun (congrFun (sum_clusterIndicator c) i) j
  rw [clusterSaltationMatrix_def, Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ← Finset.sum_mul,
    Matrix.sum_apply] at hsum ⊢
  rw [hsum]; by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

/-- **Cluster saltation similarity** under $Q \otimes I_m$. -/
theorem clusterSaltationMatrix_conj {N M m : ℕ} (Q Qinv : Matrix (Fin N) (Fin N) ℝ)
    (c : Fin N → Fin M) (S : Fin M → Matrix (Fin m) (Fin m) ℝ) :
    (Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        clusterSaltationMatrix c S * (Qinv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      ∑ k : Fin M, (Q * clusterIndicator c k * Qinv) ⊗ₖ S k :=
  Dynamics.cluster_saltation_conj Q Qinv (clusterIndicator c) S

/-! ### 5. Section 6.4: Explicit Five-Node Laplacian Cluster Benchmark -/

/-- Underlying unweighted 4-wheel adjacency matrix of the five-node network. -/
def fiveNodeAdj : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![0, 1, 0, 1, 1] | 1 => ![1, 0, 1, 0, 1] | 2 => ![0, 1, 0, 1, 1]
    | 3 => ![1, 0, 1, 0, 1] | 4 => ![1, 1, 1, 1, 0]

/-- Graph Laplacian matrix $\mathcal{L} \in \mathbb{R}^{5 \times 5}$ of the five-node network. -/
def fiveNodeLaplacian : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![3, -1, 0, -1, -1] | 1 => ![-1, 3, -1, 0, -1] | 2 => ![0, -1, 3, -1, -1]
    | 3 => ![-1, 0, -1, 3, -1] | 4 => ![-1, -1, -1, -1, 4]

/-- `fiveNodeLaplacian` is the out-Laplacian of `fiveNodeAdj`. -/
theorem fiveNodeLaplacian_eq_outLaplacian :
    fiveNodeLaplacian = fiveNodeAdj.outLaplacian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fiveNodeLaplacian, fiveNodeAdj, Matrix.outLaplacian_apply, Matrix.outWeight_def,
      Fin.sum_univ_five] <;> norm_num

/-- Two-cluster assignment `fiveNodeCluster : Fin 5 → Fin 2` ($\{0, 2, 4\} \mapsto 0$,
$\{1, 3\} \mapsto 1$). -/
def fiveNodeCluster : Fin 5 → Fin 2 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0

/-- Exact $2 \times 2$ quotient matrix $\begin{bmatrix} 2 & -2 \\ -3 & 3 \end{bmatrix}$. -/
def fiveNodeQuotient : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -2) else (if j = 0 then -3 else 3)

/-- Fiberwise row-sum identity relating `fiveNodeLaplacian` and `fiveNodeQuotient`. -/
theorem fiveNodeLaplacian_quotient_sum (i : Fin 5) (l : Fin 2) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ fiveNodeCluster j = l), fiveNodeLaplacian i j =
      fiveNodeQuotient (fiveNodeCluster i) l := by
  rw [Finset.sum_filter]; fin_cases i <;> fin_cases l <;>
    simp [Fin.sum_univ_five, fiveNodeCluster, fiveNodeLaplacian, fiveNodeQuotient] <;> norm_num

/-- **`fiveNodeCluster` is an equitable Laplacian partition of `fiveNodeLaplacian`**. -/
theorem isEquitablePartition_fiveNode :
    Matrix.IsEquitablePartition fiveNodeCluster fiveNodeQuotient fiveNodeLaplacian :=
  fiveNodeLaplacian_quotient_sum

private lemma fiveNodeCluster_surjective : Function.Surjective fiveNodeCluster := fun k ↦ by
  fin_cases k <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

/-- **Quotient characteristic-polynomial divisibility on the five-node network**:
`fiveNodeQuotient.charpoly` divides `fiveNodeLaplacian.charpoly`. -/
theorem fiveNodeQuotient_charpoly_dvd :
    fiveNodeQuotient.charpoly ∣ fiveNodeLaplacian.charpoly :=
  isEquitablePartition_fiveNode.charpoly_dvd fiveNodeCluster_surjective

/-- **`fiveNodeCluster` is NOT a symmetry orbit**: no $\gamma \in \Gamma$ maps $0$ to $4$. -/
theorem fiveNodeCluster_not_symmetry_orbit :
    fiveNodeCluster 0 = fiveNodeCluster 4 ∧
    ∀ γ ∈ networkSymmetryGroup fiveNodeLaplacian, γ 0 ≠ 4 := by
  refine ⟨rfl, fun γ hγ h04 ↦ ?_⟩
  have hdiag := (mem_networkSymmetryGroup_iff_apply.mp hγ) 0 0
  rw [h04] at hdiag; norm_num [fiveNodeLaplacian] at hdiag

/-- Reduced $2 m \times 2 m$ cluster matrix
$\begin{bmatrix} A_1 - 2\sigma DH & 2\sigma DH \\ 3\sigma DH & A_2 - 3\sigma DH \end{bmatrix}$. -/
def fiveNodeReducedMatrix {m : ℕ} (A₁ A₂ DH : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => (A₁ - (2 * σ) • DH) p.2 q.2 | 0, 1 => ((2 * σ) • DH) p.2 q.2
    | 1, 0 => ((3 * σ) • DH) p.2 q.2 | 1, 1 => (A₂ - (3 * σ) • DH) p.2 q.2

/-- **Reduced 4D affine dynamics on the five-node two-cluster manifold**. -/
theorem fiveNode_reduced_matrix_eq {m : ℕ} {f H : (Fin m → ℝ) → (Fin m → ℝ)}
    {A₁ A₂ DH : Matrix (Fin m) (Fin m) ℝ} {b₁ b₂ : Fin m → ℝ} {s : Fin 2 → Fin m → ℝ}
    (hf0 : f (s 0) = A₁ *ᵥ s 0 + b₁) (hf1 : f (s 1) = A₂ *ᵥ s 1 + b₂)
    (hH : ∀ y : Fin m → ℝ, H y = DH *ᵥ y) (σ : ℝ) (i : Fin 5) (a : Fin m) :
    msfDiffusiveNetworkRHS f H σ fiveNodeLaplacian (fun j ↦ s (fiveNodeCluster j)) i a =
      (fiveNodeReducedMatrix A₁ A₂ DH σ *ᵥ Function.uncurry s + Function.uncurry ![b₁, b₂])
        (fiveNodeCluster i, a) := by
  rw [msfDiffusiveNetworkRHS_equitable_invariant f H σ fiveNodeLaplacian_quotient_sum
    (fun _ ↦ rfl) i]
  have hmul0 : (fiveNodeReducedMatrix A₁ A₂ DH σ *ᵥ Function.uncurry s) (0, a) =
      (A₁ *ᵥ s 0 - (2 * σ) • (DH *ᵥ s 0) + (2 * σ) • (DH *ᵥ s 1)) a := by
    simp only [fiveNodeReducedMatrix, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ,
      Finset.sum_product, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Function.uncurry_apply_pair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul1 : (fiveNodeReducedMatrix A₁ A₂ DH σ *ᵥ Function.uncurry s) (1, a) =
      ((3 * σ) • (DH *ᵥ s 0) + (A₂ *ᵥ s 1 - (3 * σ) • (DH *ᵥ s 1))) a := by
    simp only [fiveNodeReducedMatrix, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ,
      Finset.sum_product, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Function.uncurry_apply_pair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  generalize fiveNodeCluster i = k; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, hmul0, hf0, hH, Fin.sum_univ_two,
      fiveNodeQuotient, Matrix.of_apply, ↓reduceIte, one_ne_zero, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Function.uncurry_apply_pair, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, hmul1, hf1, hH, Fin.sum_univ_two,
      fiveNodeQuotient, Matrix.of_apply, one_ne_zero, ↓reduceIte, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Function.uncurry_apply_pair, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Explicit $5 \times 5$ orthogonal matrix $Q$ block-diagonalizing `fiveNodeLaplacian`. -/
noncomputable def fiveNodeQ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => (1 / Real.sqrt 2) • ![0, 1, 0, 1, 0] | 1 => (1 / Real.sqrt 3) • ![1, 0, 1, 0, 1]
    | 2 => (1 / Real.sqrt 6) • ![1, 0, 1, 0, -2] | 3 => (1 / Real.sqrt 2) • ![1, 0, -1, 0, 0]
    | 4 => (1 / Real.sqrt 2) • ![0, 1, 0, -1, 0]

/-- Block-diagonalized $5 \times 5$ Laplacian $\mathcal{L}''$ (line 1573). -/
noncomputable def fiveNodeBlockLaplacian : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![3, -Real.sqrt 6, 0, 0, 0] | 1 => ![-Real.sqrt 6, 2, 0, 0, 0]
    | 2 => ![0, 0, 5, 0, 0] | 3 => ![0, 0, 0, 3, 0] | 4 => ![0, 0, 0, 0, 3]

private def fiveNodeQInt : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![0, 1, 0, 1, 0] | 1 => ![1, 0, 1, 0, 1] | 2 => ![1, 0, 1, 0, -2]
    | 3 => ![1, 0, -1, 0, 0] | 4 => ![0, 1, 0, -1, 0]

private noncomputable def fiveNodeScaleVec : Fin 5 → ℝ :=
  ![1 / Real.sqrt 2, 1 / Real.sqrt 3, 1 / Real.sqrt 6, 1 / Real.sqrt 2, 1 / Real.sqrt 2]

private lemma fiveNodeQ_eq_diagonal_mul :
    fiveNodeQ = Matrix.diagonal fiveNodeScaleVec * fiveNodeQInt := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fiveNodeQ, fiveNodeScaleVec, fiveNodeQInt, Matrix.diagonal_mul]

private lemma fiveNodeQInt_mul_transpose :
    fiveNodeQInt * fiveNodeQIntᵀ = Matrix.diagonal ![2, 3, 6, 2, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fiveNodeQInt, Matrix.mul_apply, Fin.sum_univ_five, Function.swap] <;> norm_num

private lemma inv_sqrt_sq_mul {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * r * (Real.sqrt r)⁻¹ = 1 := by
  have hne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hne]; exact (Real.sq_sqrt hr.le).symm

/-- **Row-orthonormality of `fiveNodeQ`**: $Q Q^\top = I_5$. -/
theorem fiveNodeQ_mul_transpose : fiveNodeQ * fiveNodeQᵀ = 1 := by
  rw [fiveNodeQ_eq_diagonal_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc
    Matrix.diagonal fiveNodeScaleVec * fiveNodeQInt *
        (fiveNodeQIntᵀ * Matrix.diagonal fiveNodeScaleVec)
      = Matrix.diagonal fiveNodeScaleVec * (fiveNodeQInt * fiveNodeQIntᵀ) *
          Matrix.diagonal fiveNodeScaleVec := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal fiveNodeScaleVec * Matrix.diagonal ![2, 3, 6, 2, 2] *
          Matrix.diagonal fiveNodeScaleVec := by rw [fiveNodeQInt_mul_transpose]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; fin_cases i <;>
            simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
              Fin.reduceFinMk, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
              fiveNodeScaleVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              one_div] <;>
            exact inv_sqrt_sq_mul (by norm_num)
        · simp [hij]

/-- **Column-orthonormality of `fiveNodeQ`**: $Q^\top Q = I_5$. -/
theorem fiveNodeQ_transpose_mul : fiveNodeQᵀ * fiveNodeQ = 1 :=
  mul_eq_one_comm.mp fiveNodeQ_mul_transpose

private def fiveNodeConjInt : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![6, -6, 0, 0, 0] | 1 => ![-6, 6, 0, 0, 0] | 2 => ![0, 0, 30, 0, 0]
    | 3 => ![0, 0, 0, 6, 0] | 4 => ![0, 0, 0, 0, 6]

private lemma fiveNodeQInt_conj_laplacian :
    fiveNodeQInt * fiveNodeLaplacian * fiveNodeQIntᵀ = fiveNodeConjInt := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fiveNodeQInt, fiveNodeLaplacian, fiveNodeConjInt, Matrix.mul_apply,
      Fin.sum_univ_five, Function.swap] <;> norm_num

private lemma neg_six_div_sqrt2_sqrt3 :
    (Real.sqrt 2)⁻¹ * (-6) * (Real.sqrt 3)⁻¹ = -Real.sqrt 6 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  field_simp [h2, h3]; ring_nf
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

/-- **Exact orthogonal block-diagonalization of `fiveNodeLaplacian`**:
$Q \mathcal{L} Q^\top = \mathcal{L}''$. -/
theorem fiveNodeQ_conj_laplacian :
    fiveNodeQ * fiveNodeLaplacian * fiveNodeQᵀ = fiveNodeBlockLaplacian := by
  rw [fiveNodeQ_eq_diagonal_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hassoc :
      Matrix.diagonal fiveNodeScaleVec * fiveNodeQInt * fiveNodeLaplacian *
          (fiveNodeQIntᵀ * Matrix.diagonal fiveNodeScaleVec) =
        Matrix.diagonal fiveNodeScaleVec *
          (fiveNodeQInt * fiveNodeLaplacian * fiveNodeQIntᵀ) *
          Matrix.diagonal fiveNodeScaleVec := by simp only [Matrix.mul_assoc]
  rw [hassoc, fiveNodeQInt_conj_laplacian]
  have h2 := inv_sqrt_sq_mul (by norm_num : (0 : ℝ) < 2)
  have h3 := inv_sqrt_sq_mul (by norm_num : (0 : ℝ) < 3)
  have h6 := inv_sqrt_sq_mul (by norm_num : (0 : ℝ) < 6)
  have h23 := neg_six_div_sqrt2_sqrt3
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.diagonal_mul,
      Matrix.mul_diagonal, fiveNodeScaleVec, fiveNodeConjInt, fiveNodeBlockLaplacian,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div,
      mul_zero, zero_mul] <;>
    first | exact h23 | linear_combination h23 | linear_combination 3 * h2 |
      linear_combination 2 * h3 | linear_combination 5 * h6

/-- **Conjugated cluster indicators**: $Q E^{(1)} Q^\top = \mathrm{diag}(0, 1, 1, 1, 0)$ and
$Q E^{(2)} Q^\top = \mathrm{diag}(1, 0, 0, 0, 1)$. -/
theorem fiveNodeQ_conj_indicators :
    fiveNodeQ * clusterIndicator fiveNodeCluster 0 * fiveNodeQᵀ =
      Matrix.diagonal ![0, 1, 1, 1, 0] ∧
    fiveNodeQ * clusterIndicator fiveNodeCluster 1 * fiveNodeQᵀ =
      Matrix.diagonal ![1, 0, 0, 0, 1] := by
  have h0 : fiveNodeQ * clusterIndicator fiveNodeCluster 0 =
      Matrix.diagonal ![0, 1, 1, 1, 0] * fiveNodeQ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fiveNodeQ, fiveNodeCluster, clusterIndicator_def, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
  have h1 : fiveNodeQ * clusterIndicator fiveNodeCluster 1 =
      Matrix.diagonal ![1, 0, 0, 0, 1] * fiveNodeQ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fiveNodeQ, fiveNodeCluster, clusterIndicator_def, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
  exact ⟨by rw [h0, Matrix.mul_assoc, fiveNodeQ_mul_transpose, Matrix.mul_one],
    by rw [h1, Matrix.mul_assoc, fiveNodeQ_mul_transpose, Matrix.mul_one]⟩

/-- Block-diagonalized 5-node variational matrix in $V = (Q \otimes I_m) U$ coordinates. -/
noncomputable def fiveNodeBlockVariational {m : ℕ} (Df₁ Df₂ DH : Matrix (Fin m) (Fin m) ℝ)
    (σ : ℝ) : Matrix (Fin 5 × Fin m) (Fin 5 × Fin m) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => (Df₂ - (3 * σ) • DH) p.2 q.2 | 0, 1 => ((Real.sqrt 6 * σ) • DH) p.2 q.2
    | 1, 0 => ((Real.sqrt 6 * σ) • DH) p.2 q.2 | 1, 1 => (Df₁ - (2 * σ) • DH) p.2 q.2
    | 2, 2 => (Df₁ - (5 * σ) • DH) p.2 q.2 | 3, 3 => (Df₁ - (3 * σ) • DH) p.2 q.2
    | 4, 4 => (Df₂ - (3 * σ) • DH) p.2 q.2 | _, _ => 0

/-- **Exact variational and saltation decoupling of the 5-node cluster state**. -/
theorem fiveNode_blockDiag_eq {m : ℕ} (Df₁ Df₂ DH S₁ S₂ : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) :
    (fiveNodeQ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        clusterVariationalMatrix fiveNodeCluster fiveNodeLaplacian ![Df₁, Df₂] ![DH, DH] σ *
        (fiveNodeQᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      fiveNodeBlockVariational Df₁ Df₂ DH σ ∧
    (fiveNodeQ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        clusterSaltationMatrix fiveNodeCluster ![S₁, S₂] *
        (fiveNodeQᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.blockDiagLeft ![S₂, S₁, S₁, S₁, S₂] := by
  obtain ⟨hJ0, hJ1⟩ := fiveNodeQ_conj_indicators
  constructor
  · rw [clusterVariationalMatrix_conj fiveNodeQ_transpose_mul, Fin.sum_univ_two, Fin.sum_univ_two,
      fiveNodeQ_conj_laplacian, hJ0, hJ1]
    ext ⟨r, a⟩ ⟨s, b⟩; fin_cases r <;> fin_cases s <;>
      simp [fiveNodeBlockVariational, fiveNodeBlockLaplacian, Matrix.mul_diagonal] <;> ring
  · rw [clusterSaltationMatrix_conj, Fin.sum_univ_two, hJ0, hJ1]
    ext ⟨r, a⟩ ⟨s, b⟩; fin_cases r <;> fin_cases s <;> simp [Matrix.blockDiagLeft_apply]

/-! #### Four-Stage Five-Node Cluster Monodromy and Transverse Floquet Operators
(`SIAMRevMaintex-arxiv.tex`, Equations (6.19)–(6.21), lines 1576–1596) -/

/-- Transverse propagator $\mathcal{E}_\mu^\beta(t) = \exp(t (A_\mu - \beta\sigma DH))$. -/
noncomputable def fiveNodeTransverseExp {m : ℕ} (Aμ DH : Matrix (Fin m) (Fin m) ℝ) (β σ t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ := NormedSpace.exp (t • (Aμ - (β * σ) • DH))
theorem fiveNodeTransverseExp_def {m : ℕ} (Aμ DH : Matrix (Fin m) (Fin m) ℝ) (β σ t : ℝ) :
    fiveNodeTransverseExp Aμ DH β σ t = NormedSpace.exp (t • (Aμ - (β * σ) • DH)) := rfl
private lemma fiveNodeTransverseExp_mul {m : ℕ} (Aμ DH : Matrix (Fin m) (Fin m) ℝ)
    (β σ t₁ t₂ : ℝ) : fiveNodeTransverseExp Aμ DH β σ t₁ * fiveNodeTransverseExp Aμ DH β σ t₂ =
      fiveNodeTransverseExp Aμ DH β σ (t₁ + t₂) := by
  rw [fiveNodeTransverseExp_def, fiveNodeTransverseExp_def, fiveNodeTransverseExp_def, add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left t₁).smul_right t₂)).symm
/-- Transverse monodromy $\Psi_{t_3}$ for the $\beta = 3$ mode supported on cluster $1$. -/
noncomputable def fiveNodePsiT3 {m : ℕ} (A₁ A₂ DH S₁₁ S₁₂ : Matrix (Fin m) (Fin m) ℝ)
    (σ T₁₁ Δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  S₁₂ * fiveNodeTransverseExp A₂ DH 3 σ (Δ - T₁₁) * S₁₁ * fiveNodeTransverseExp A₁ DH 3 σ T₁₁
theorem fiveNodePsiT3_def {m : ℕ} (A₁ A₂ DH S₁₁ S₁₂ : Matrix (Fin m) (Fin m) ℝ) (σ T₁₁ Δ : ℝ) :
    fiveNodePsiT3 A₁ A₂ DH S₁₁ S₁₂ σ T₁₁ Δ = S₁₂ * fiveNodeTransverseExp A₂ DH 3 σ (Δ - T₁₁) *
      S₁₁ * fiveNodeTransverseExp A₁ DH 3 σ T₁₁ := rfl
/-- Transverse monodromy $\Psi_{t_4}$ for the $\beta = 3$ mode supported on cluster $2$. -/
noncomputable def fiveNodePsiT4 {m : ℕ} (A₁ A₂ DH S₂₁ S₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (σ T₂₁ T₂₂ Δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fiveNodeTransverseExp A₁ DH 3 σ (Δ - T₂₂) * S₂₂ *
    fiveNodeTransverseExp A₂ DH 3 σ (T₂₂ - T₂₁) * S₂₁ * fiveNodeTransverseExp A₁ DH 3 σ T₂₁
theorem fiveNodePsiT4_def {m : ℕ} (A₁ A₂ DH S₂₁ S₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (σ T₂₁ T₂₂ Δ : ℝ) : fiveNodePsiT4 A₁ A₂ DH S₂₁ S₂₂ σ T₂₁ T₂₂ Δ =
      fiveNodeTransverseExp A₁ DH 3 σ (Δ - T₂₂) * S₂₂ *
        fiveNodeTransverseExp A₂ DH 3 σ (T₂₂ - T₂₁) * S₂₁ *
        fiveNodeTransverseExp A₁ DH 3 σ T₂₁ := rfl
/-- Transverse monodromy $\Psi_{t_5}$ for the $\beta = 5$ mode supported on cluster $1$. -/
noncomputable def fiveNodePsiT5 {m : ℕ} (A₁ A₂ DH S₁₁ S₁₂ : Matrix (Fin m) (Fin m) ℝ)
    (σ T₁₁ Δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  S₁₂ * fiveNodeTransverseExp A₂ DH 5 σ (Δ - T₁₁) * S₁₁ * fiveNodeTransverseExp A₁ DH 5 σ T₁₁
theorem fiveNodePsiT5_def {m : ℕ} (A₁ A₂ DH S₁₁ S₁₂ : Matrix (Fin m) (Fin m) ℝ) (σ T₁₁ Δ : ℝ) :
    fiveNodePsiT5 A₁ A₂ DH S₁₁ S₁₂ σ T₁₁ Δ = S₁₂ * fiveNodeTransverseExp A₂ DH 5 σ (Δ - T₁₁) *
      S₁₁ * fiveNodeTransverseExp A₁ DH 5 σ T₁₁ := rfl

/-- Block-diagonal $5 m \times 5 m$ modal matrix with sync block `Bsync` and `B₂, B₃, B₄`. -/
def fiveNodeModalMatrix {m : ℕ} (Bsync : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ)
    (B₂ B₃ B₄ : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin 5 × Fin m) (Fin 5 × Fin m) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => Bsync (0, p.2) (0, q.2) | 0, 1 => Bsync (0, p.2) (1, q.2)
    | 1, 0 => Bsync (1, p.2) (0, q.2) | 1, 1 => Bsync (1, p.2) (1, q.2)
    | 2, 2 => B₂ p.2 q.2 | 3, 3 => B₃ p.2 q.2 | 4, 4 => B₄ p.2 q.2 | _, _ => 0
private def fiveNodeModalEquiv (m : ℕ) : (Fin 2 × Fin m) ⊕ (Fin 3 × Fin m) ≃ Fin 5 × Fin m where
  toFun x := match x with
    | .inl (0, a) => (0, a) | .inl (1, a) => (1, a) | .inr (0, a) => (2, a)
    | .inr (1, a) => (3, a) | .inr (2, a) => (4, a)
  invFun x := match x with
    | (0, a) => .inl (0, a) | (1, a) => .inl (1, a) | (2, a) => .inr (0, a)
    | (3, a) => .inr (1, a) | (4, a) => .inr (2, a)
  left_inv x := by rcases x with ⟨k, a⟩ | ⟨k, a⟩ <;> fin_cases k <;> rfl
  right_inv x := by rcases x with ⟨k, a⟩; fin_cases k <;> rfl
private lemma fiveNodeModalMatrix_eq_reindex {m : ℕ}
    (Bsync : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) (B₂ B₃ B₄ : Matrix (Fin m) (Fin m) ℝ) :
    fiveNodeModalMatrix Bsync B₂ B₃ B₄ = Matrix.reindexAlgEquiv ℝ ℝ (fiveNodeModalEquiv m)
      (Matrix.fromBlocks Bsync 0 0 (Matrix.blockDiagLeft ![B₂, B₃, B₄])) := by
  ext ⟨r, a⟩ ⟨s, b⟩; fin_cases r <;> fin_cases s <;>
    simp [fiveNodeModalMatrix, fiveNodeModalEquiv, Matrix.blockDiagLeft_apply]
private lemma fiveNodeModalMatrix_mul {m : ℕ} (A₀ B₀ : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ)
    (A₂ A₃ A₄ B₂ B₃ B₄ : Matrix (Fin m) (Fin m) ℝ) :
    fiveNodeModalMatrix A₀ A₂ A₃ A₄ * fiveNodeModalMatrix B₀ B₂ B₃ B₄ =
      fiveNodeModalMatrix (A₀ * B₀) (A₂ * B₂) (A₃ * B₃) (A₄ * B₄) := by
  rw [fiveNodeModalMatrix_eq_reindex A₀, fiveNodeModalMatrix_eq_reindex B₀,
    fiveNodeModalMatrix_eq_reindex (A₀ * B₀), ← map_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.blockDiagLeft_mul]
  congr 3; funext k; fin_cases k <;> rfl
private lemma exp_fiveNodeModalMatrix {m : ℕ}
    (Bsync : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) (B₂ B₃ B₄ : Matrix (Fin m) (Fin m) ℝ) :
    NormedSpace.exp (fiveNodeModalMatrix Bsync B₂ B₃ B₄) = fiveNodeModalMatrix
      (NormedSpace.exp Bsync) (NormedSpace.exp B₂) (NormedSpace.exp B₃) (NormedSpace.exp B₄) := by
  let R := Matrix.reindexAlgEquiv ℝ ℝ (fiveNodeModalEquiv m)
  have hexp : ∀ X, NormedSpace.exp (R X) = R (NormedSpace.exp X) := fun X ↦
    Matrix.ext fun i j ↦ Matrix.exp_apply_eq_of_forall_pow_apply_eq _ X i j _ _ fun k ↦
      congrFun (congrFun (map_pow R X k).symm i) j
  rw [fiveNodeModalMatrix_eq_reindex, hexp, Matrix.exp_fromBlocks_diagonal,
    Matrix.exp_blockDiagLeft, fiveNodeModalMatrix_eq_reindex]
  congr 3; funext k; fin_cases k <;> rfl
/-- Four-stage $2 m \times 2 m$ sync monodromy block in $V = (Q \otimes I_m) U$ coordinates. -/
noncomputable def fiveNodeSyncModalMonodromy {m : ℕ}
    (A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ : Matrix (Fin m) (Fin m) ℝ) (σ T₂₁ T₂₂ T₁₁ Δ : ℝ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  let e : Fin 2 × Fin m → Fin 5 × Fin m := Prod.map (Fin.castAdd 3) id
  let V (D₁ D₂) := (fiveNodeBlockVariational D₁ D₂ DH σ).submatrix e e
  let B := Matrix.blockDiagLeft; let E := NormedSpace.exp
  B ![1, S₁₂] * E ((Δ - T₁₁) • V A₂ A₁) * B ![1, S₁₁] * E ((T₁₁ - T₂₂) • V A₁ A₁) *
    B ![S₂₂, 1] * E ((T₂₂ - T₂₁) • V A₁ A₂) * B ![S₂₁, 1] * E (T₂₁ • V A₁ A₁)
/-- Full $5 m \times 5 m$ four-stage cluster monodromy over one four-switch period. -/
noncomputable def fiveNodeClusterMonodromy {m : ℕ}
    (A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ : Matrix (Fin m) (Fin m) ℝ) (σ T₂₁ T₂₂ T₁₁ Δ : ℝ) :
    Matrix (Fin 5 × Fin m) (Fin 5 × Fin m) ℝ :=
  let V (D₁ D₂) :=
    clusterVariationalMatrix fiveNodeCluster fiveNodeLaplacian ![D₁, D₂] ![DH, DH] σ
  let S (J₁ J₂) := clusterSaltationMatrix fiveNodeCluster ![J₁, J₂]; let E := NormedSpace.exp
  (S S₁₂ 1 * E ((Δ - T₁₁) • V A₂ A₁)) * (S S₁₁ 1 * E ((T₁₁ - T₂₂) • V A₁ A₁)) *
    (S 1 S₂₂ * E ((T₂₂ - T₂₁) • V A₁ A₂)) * (S 1 S₂₁ * E (T₂₁ • V A₁ A₁))

private lemma fiveNodeQ_kron_mul (m : ℕ) :
    let I : Matrix (Fin m) (Fin m) ℝ := 1
    (fiveNodeQ ⊗ₖ I) * (fiveNodeQᵀ ⊗ₖ I) = 1 ∧ (fiveNodeQᵀ ⊗ₖ I) * (fiveNodeQ ⊗ₖ I) = 1 :=
  ⟨by simp [← Matrix.mul_kronecker_mul, fiveNodeQ_mul_transpose],
   by simp [← Matrix.mul_kronecker_mul, fiveNodeQ_transpose_mul]⟩
private lemma conj_mul {R : Type*} [Monoid R] {u v : R} (hvu : v * u = 1) (a b : R) :
    u * (a * b) * v = (u * a * v) * (u * b * v) := by
  calc u * (a * b) * v = u * a * (v * u) * b * v := by rw [hvu, mul_one]; simp [mul_assoc]
    _ = (u * a * v) * (u * b * v) := by simp [mul_assoc]
private lemma fiveNode_stage_conj {m : ℕ} (D₁ D₂ H S₁ S₂ : Matrix (Fin m) (Fin m) ℝ) (σ t : ℝ) :
    (fiveNodeQ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        (clusterSaltationMatrix fiveNodeCluster ![S₁, S₂] * NormedSpace.exp
          (t • clusterVariationalMatrix fiveNodeCluster fiveNodeLaplacian ![D₁, D₂] ![H, H] σ))
        * (fiveNodeQᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      fiveNodeModalMatrix (Matrix.blockDiagLeft ![S₂, S₁] * NormedSpace.exp
        (t • (fiveNodeBlockVariational D₁ D₂ H σ).submatrix
          (Prod.map (Fin.castAdd 3) id) (Prod.map (Fin.castAdd 3) id)))
        (S₁ * fiveNodeTransverseExp D₁ H 5 σ t) (S₁ * fiveNodeTransverseExp D₁ H 3 σ t)
        (S₂ * fiveNodeTransverseExp D₂ H 3 σ t) := by
  let e : Fin 2 × Fin m → Fin 5 × Fin m := Prod.map (Fin.castAdd 3) id
  obtain ⟨hUV, hVU⟩ := fiveNodeQ_kron_mul m
  obtain ⟨hVar, hSalt⟩ := fiveNode_blockDiag_eq D₁ D₂ H S₁ S₂ σ
  have hSaltM : Matrix.blockDiagLeft ![S₂, S₁, S₁, S₁, S₂] =
      fiveNodeModalMatrix (Matrix.blockDiagLeft ![S₂, S₁]) S₁ S₁ S₂ := by
    ext ⟨r, _⟩ ⟨s, _⟩; fin_cases r <;> fin_cases s <;>
      simp [fiveNodeModalMatrix, Matrix.blockDiagLeft_apply]
  have hVarM : t • fiveNodeBlockVariational D₁ D₂ H σ =
      fiveNodeModalMatrix (t • (fiveNodeBlockVariational D₁ D₂ H σ).submatrix e e)
        (t • (D₁ - (5 * σ) • H)) (t • (D₁ - (3 * σ) • H)) (t • (D₂ - (3 * σ) • H)) := by
    ext ⟨r, _⟩ ⟨s, _⟩; fin_cases r <;> fin_cases s <;>
      simp [e, fiveNodeBlockVariational, fiveNodeModalMatrix]
  rw [conj_mul hVU, hSalt, hSaltM, ← Matrix.inv_eq_right_inv hUV,
    ← Matrix.exp_conj _ _ (isUnit_iff_exists.mpr ⟨_, hUV, hVU⟩), Matrix.inv_eq_right_inv hUV,
    Matrix.mul_smul, Matrix.smul_mul, hVar, hVarM, exp_fiveNodeModalMatrix,
    fiveNodeModalMatrix_mul]; rfl

/-- **Four-stage five-node cluster monodromy decoupling** into sync and transverse blocks. -/
theorem fiveNode_cluster_monodromy_blockDiag {m : ℕ}
    (A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ : Matrix (Fin m) (Fin m) ℝ) (σ T₂₁ T₂₂ T₁₁ Δ : ℝ) :
    (fiveNodeQ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *
        fiveNodeClusterMonodromy A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ σ T₂₁ T₂₂ T₁₁ Δ *
        (fiveNodeQᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) =
      fiveNodeModalMatrix (fiveNodeSyncModalMonodromy A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ σ T₂₁ T₂₂ T₁₁ Δ)
        (fiveNodePsiT5 A₁ A₂ DH S₁₁ S₁₂ σ T₁₁ Δ) (fiveNodePsiT3 A₁ A₂ DH S₁₁ S₁₂ σ T₁₁ Δ)
        (fiveNodePsiT4 A₁ A₂ DH S₂₁ S₂₂ σ T₂₁ T₂₂ Δ) := by
  obtain ⟨_, hVU⟩ := fiveNodeQ_kron_mul m; rw [fiveNodeClusterMonodromy]; dsimp only
  iterate 3 rw [conj_mul hVU]
  simp only [fiveNode_stage_conj, fiveNodeModalMatrix_mul]; congr 1
  · simp only [fiveNodeSyncModalMonodromy, Matrix.mul_assoc]
  · simp only [one_mul, mul_assoc, fiveNodeTransverseExp_mul, fiveNodePsiT5_def]; congr 4; ring
  · simp only [one_mul, mul_assoc, fiveNodeTransverseExp_mul, fiveNodePsiT3_def]; congr 4; ring
  · simp only [one_mul, fiveNodePsiT4_def, ← mul_assoc, fiveNodeTransverseExp_mul]; congr 4; ring

/-- **Determinant factorization of the five-node four-stage cluster monodromy**. -/
theorem det_fiveNode_cluster_monodromy {m : ℕ}
    (A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ : Matrix (Fin m) (Fin m) ℝ) (σ T₂₁ T₂₂ T₁₁ Δ : ℝ) :
    (fiveNodeClusterMonodromy A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ σ T₂₁ T₂₂ T₁₁ Δ).det =
      (fiveNodeSyncModalMonodromy A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ σ T₂₁ T₂₂ T₁₁ Δ).det *
        (fiveNodePsiT5 A₁ A₂ DH S₁₁ S₁₂ σ T₁₁ Δ).det *
        (fiveNodePsiT3 A₁ A₂ DH S₁₁ S₁₂ σ T₁₁ Δ).det *
        (fiveNodePsiT4 A₁ A₂ DH S₂₁ S₂₂ σ T₂₁ T₂₂ Δ).det := by
  have hconj := congrArg Matrix.det
    (fiveNode_cluster_monodromy_blockDiag A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ σ T₂₁ T₂₂ T₁₁ Δ)
  rw [fiveNodeModalMatrix_eq_reindex, Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagLeft, Fin.prod_univ_three, Matrix.det_mul,
    Matrix.det_mul] at hconj
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hconj
  have hdetU := congrArg Matrix.det (fiveNodeQ_kron_mul m).1
  rw [Matrix.det_mul, Matrix.det_one] at hdetU
  linear_combination hconj -
    (fiveNodeClusterMonodromy A₁ A₂ DH S₁₁ S₁₂ S₂₁ S₂₂ σ T₂₁ T₂₂ T₁₁ Δ).det * hdetU

/-! ### 6. Section 6.4 Discrepancies & Repairs: Saltation (line 1553) and Transverse Dimension -/

/-- Cluster-1 projector $P_1 = \mathrm{diag}(1, 0)$ on `Fin 2`. -/
def fiveNodeProj1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- Cluster-2 projector $P_2 = \mathrm{diag}(0, 1)$ on `Fin 2`. -/
def fiveNodeProj2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

/-- **Repaired 4D sync saltation matrix** $P_1 \otimes S_1 + P_2 \otimes I_2$. -/
def fiveNodeSyncSaltation1 (S₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fiveNodeProj1 ⊗ₖ S₁ + fiveNodeProj2 ⊗ₖ 1

/-- **Repaired 4D sync saltation matrix** $P_1 \otimes I_2 + P_2 \otimes S_2$. -/
def fiveNodeSyncSaltation2 (S₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fiveNodeProj1 ⊗ₖ 1 + fiveNodeProj2 ⊗ₖ S₂

theorem fiveNodeSyncSaltation1_eq_blockDiag (S₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    fiveNodeSyncSaltation1 S₁ = Matrix.blockDiagLeft ![S₁, 1] := by
  ext ⟨k, a⟩ ⟨l, b⟩; fin_cases k <;> fin_cases l <;>
    simp [fiveNodeSyncSaltation1, fiveNodeProj1, fiveNodeProj2]

theorem fiveNodeSyncSaltation2_eq_blockDiag (S₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    fiveNodeSyncSaltation2 S₂ = Matrix.blockDiagLeft ![1, S₂] := by
  ext ⟨k, a⟩ ⟨l, b⟩; fin_cases k <;> fin_cases l <;>
    simp [fiveNodeSyncSaltation2, fiveNodeProj1, fiveNodeProj2]

/-- Identity recovery `fiveNodeSyncSaltation1 1 = 1` for continuous vector fields. -/
@[simp]
theorem fiveNodeSyncSaltation1_one : fiveNodeSyncSaltation1 1 = 1 := by
  rw [fiveNodeSyncSaltation1_eq_blockDiag]
  ext ⟨k, a⟩ ⟨l, b⟩; fin_cases k <;> fin_cases l <;> simp [Matrix.one_apply]

/-- Determinant preservation `det (fiveNodeSyncSaltation1 S₁) = S₁.det`. -/
theorem det_fiveNodeSyncSaltation1 (S₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    (fiveNodeSyncSaltation1 S₁).det = S₁.det := by
  rw [fiveNodeSyncSaltation1_eq_blockDiag, Matrix.det_blockDiagLeft, Fin.prod_univ_two]; simp

/-- Identity recovery `fiveNodeSyncSaltation2 1 = 1` for continuous vector fields. -/
@[simp]
theorem fiveNodeSyncSaltation2_one : fiveNodeSyncSaltation2 1 = 1 := by
  rw [fiveNodeSyncSaltation2_eq_blockDiag]
  ext ⟨k, a⟩ ⟨l, b⟩; fin_cases k <;> fin_cases l <;> simp [Matrix.one_apply]

/-- Determinant preservation `det (fiveNodeSyncSaltation2 S₂) = S₂.det`. -/
theorem det_fiveNodeSyncSaltation2 (S₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (fiveNodeSyncSaltation2 S₂).det = S₂.det := by
  rw [fiveNodeSyncSaltation2_eq_blockDiag, Matrix.det_blockDiagLeft, Fin.prod_univ_two]; simp

/-- **Erratum #5 counterexample (line 1553 vs. lines 1569 & 1610)**: for the 5-node absolute PWL
oscillator network (`absoluteA1`, `absoluteA2`, `absoluteField1`, `absoluteField2`, coupling
matrix `DH = Matrix.single 0 0 1`), continuity at $v = a$ makes $S_1 = S_2 = I_2$, yet the literal
formula $P_1 \otimes S_1$ on line 1553 has determinant $0$, is not $I_4$, and makes the 4-event
synchronization monodromy $\Psi_s$ (line 1549) singular, whereas the repaired operators
`fiveNodeSyncSaltation1` and `fiveNodeSyncSaltation2` give a nonsingular monodromy. -/
theorem erratum_fiveNode_saltation_singular (a vbar wbar d w₁ w₂ σ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    let DH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 (1 : ℝ)
    let E₁ := NormedSpace.exp (Δ₁ • fiveNodeReducedMatrix (absoluteA1 d) (absoluteA1 d) DH σ)
    let E₂ := NormedSpace.exp (Δ₂ • fiveNodeReducedMatrix (absoluteA1 d) (absoluteA2 d) DH σ)
    let E₃ := NormedSpace.exp (Δ₃ • fiveNodeReducedMatrix (absoluteA1 d) (absoluteA1 d) DH σ)
    let E₄ := NormedSpace.exp (Δ₄ • fiveNodeReducedMatrix (absoluteA2 d) (absoluteA1 d) DH σ)
    let S₁ := Dynamics.saltationMatrix 1
      (absoluteField2 a vbar wbar d ![a, w₁]) (absoluteField1 a vbar wbar d ![a, w₁]) ![1, 0]
    let S₂ := Dynamics.saltationMatrix 1
      (absoluteField1 a vbar wbar d ![a, w₂]) (absoluteField2 a vbar wbar d ![a, w₂]) ![1, 0]
    S₁ = 1 ∧ S₂ = 1 ∧
    (fiveNodeProj1 ⊗ₖ S₁).det = 0 ∧ fiveNodeProj1 ⊗ₖ S₁ ≠ 1 ∧
    ((fiveNodeProj1 ⊗ₖ S₁) * E₄ * (fiveNodeProj1 ⊗ₖ S₁) * E₃ *
      (fiveNodeProj2 ⊗ₖ S₂) * E₂ * (fiveNodeProj2 ⊗ₖ S₂) * E₁).det = 0 ∧
    (fiveNodeSyncSaltation1 S₁ * E₄ * fiveNodeSyncSaltation1 S₁ * E₃ *
      fiveNodeSyncSaltation2 S₂ * E₂ * fiveNodeSyncSaltation2 S₂ * E₁).det ≠ 0 := by
  intro DH E₁ E₂ E₃ E₄ S₁ S₂
  have hS₁ : S₁ = 1 :=
    Dynamics.saltationMatrix_one_of_eq (absolute_continuous_on_switch a vbar wbar d w₁) ![1, 0]
  have hS₂ : S₂ = 1 := absolute_saltation_eq_one a vbar wbar d w₂ ![1, 0]
  have hP1 : fiveNodeProj1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.blockDiagLeft ![1, 0] := by
    ext ⟨k, i⟩ ⟨l, j⟩; fin_cases k <;> fin_cases l <;> simp [fiveNodeProj1]
  have hdet0 : (fiveNodeProj1 ⊗ₖ S₁).det = 0 := by
    rw [hS₁, hP1, Matrix.det_blockDiagLeft, Fin.prod_univ_two]; simp
  have hunit : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      (NormedSpace.exp M).det ≠ 0 := fun M ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp M)).ne_zero
  refine ⟨hS₁, hS₂, hdet0,
    fun h1 ↦ zero_ne_one (hdet0 ▸ (congrArg Matrix.det h1).trans Matrix.det_one), ?_, ?_⟩
  · simp only [Matrix.det_mul, hdet0, zero_mul]
  · rw [hS₁, hS₂, fiveNodeSyncSaltation1_one, fiveNodeSyncSaltation2_one]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hunit _) (hunit _)) (hunit _)) (hunit _)

/-- The linear subspace of $(\mathbb{R}^m)^N$ of states constant on each fiber of $c$. -/
def equitableClusterSubspace {N K m : ℕ} (c : Fin N → Fin K) :
    Submodule ℝ (Fin N → Fin m → ℝ) where
  carrier := {x | ∀ i j : Fin N, c i = c j → x i = x j}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  smul_mem' r x hx i j hij := by simp [hx i j hij]

/-- Dimension decomposition of `equitableClusterSubspace` for surjective $c$. -/
theorem finrank_equitableClusterSubspace {N K m : ℕ} {c : Fin N → Fin K}
    (hc : Function.Surjective c) :
    Module.finrank ℝ (equitableClusterSubspace (m := m) c) = m * K ∧
    Module.finrank ℝ ((Fin N → Fin m → ℝ) ⧸ equitableClusterSubspace (m := m) c) =
      m * (N - K) := by
  have hpi : ∀ r : ℕ, Module.finrank ℝ (Fin r → Fin m → ℝ) = m * r := fun r ↦ by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one]; exact Nat.mul_comm r m
  let pull : (Fin K → Fin m → ℝ) →ₗ[ℝ] (Fin N → Fin m → ℝ) :=
    { toFun := fun s i ↦ s (c i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective pull := fun s₁ s₂ h ↦ funext fun k ↦ by
    obtain ⟨i, rfl⟩ := hc k; exact congrFun h i
  have hrange : LinearMap.range pull = equitableClusterSubspace (m := m) c := by
    ext x; change (∃ s, pull s = x) ↔ ∀ i j : Fin N, c i = c j → x i = x j
    exact ⟨fun ⟨s, hs⟩ i j hij ↦ hs ▸ congrArg s hij, fun hx ↦
      ⟨fun k ↦ x (Function.surjInv hc k), funext fun i ↦
        hx (Function.surjInv hc (c i)) i (Function.surjInv_eq hc (c i))⟩⟩
  have hfin_sub : Module.finrank ℝ (equitableClusterSubspace (m := m) c) = m * K := by
    rw [← hrange, (LinearEquiv.ofInjective pull hinj).finrank_eq.symm, hpi K]
  have hK_le : K ≤ N := by simpa using Fintype.card_le_of_surjective c hc
  have hsum := Submodule.finrank_quotient_add_finrank (equitableClusterSubspace (m := m) c)
  rw [hfin_sub, hpi N] at hsum
  have hsub : m * N - m * K = m * (N - K) := (Nat.mul_sub_left_distrib m N K).symm
  exact ⟨hfin_sub, by omega⟩

/-- **Repaired merged-cluster dimension decomposition (line 1502)**: merging two clusters in an
$M$-cluster state ($2 \le M \le N$) gives $m(M - 1)$ longitudinal and $m(N - M + 1)$ transverse
dimensions, summing to $m N$. -/
theorem merged_cluster_transverse_dim {N M m : ℕ} (hM2 : 2 ≤ M) (hMN : M ≤ N)
    {c' : Fin N → Fin (M - 1)} (hc' : Function.Surjective c') :
    Module.finrank ℝ (equitableClusterSubspace (m := m) c') = m * (M - 1) ∧
    Module.finrank ℝ ((Fin N → Fin m → ℝ) ⧸ equitableClusterSubspace (m := m) c') =
      m * (N - M + 1) ∧
    m * (M - 1) + m * (N - M + 1) = m * N := by
  obtain ⟨hlong, htrans⟩ := finrank_equitableClusterSubspace (m := m) hc'
  rw [show N - (M - 1) = N - M + 1 by omega] at htrans
  exact ⟨hlong, htrans, by rw [← Nat.mul_add]; congr 1; omega⟩

/-- Three-cluster symmetry-orbit partition
$\{0, 2\} \mapsto 0, \{1, 3\} \mapsto 1, \{4\} \mapsto 2$ of `fiveNodeLaplacian`. -/
def fiveNodeSymmCluster : Fin 5 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2

/-- **Erratum #4 counterexample on the 5-node planar oscillator network (line 1502)**: for
$N = 5, M = 3, m = 2$, `fiveNodeCluster` has $4$ synchronization-manifold dimensions and
$2(5 - 3 + 1) = 6$ transverse dimensions, whereas $m(M + 1) = 2(3 + 1) = 8 \neq 6$. -/
theorem erratum_merged_cluster_transverse_dim_fiveNode :
    Function.Surjective fiveNodeSymmCluster ∧ Function.Surjective fiveNodeCluster ∧
    Matrix.IsEquitablePartition fiveNodeCluster fiveNodeQuotient fiveNodeLaplacian ∧
    Module.finrank ℝ (equitableClusterSubspace (m := 2) fiveNodeCluster) = 4 ∧
    Module.finrank ℝ ((Fin 5 → Fin 2 → ℝ) ⧸ equitableClusterSubspace (m := 2) fiveNodeCluster) =
      2 * (5 - 3 + 1) ∧
    2 * (5 - 3 + 1) = 6 ∧
    2 * (3 + 1) ≠ Module.finrank ℝ
      ((Fin 5 → Fin 2 → ℝ) ⧸ equitableClusterSubspace (m := 2) fiveNodeCluster) := by
  have hsurj3 : Function.Surjective fiveNodeSymmCluster := fun k ↦ by
    fin_cases k <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨4, rfl⟩
  obtain ⟨hlong, htrans, _⟩ := merged_cluster_transverse_dim (N := 5) (M := 3) (m := 2)
    (by omega) (by omega) fiveNodeCluster_surjective
  exact ⟨hsurj3, fiveNodeCluster_surjective, isEquitablePartition_fiveNode, by omega, htrans,
    by omega, by omega⟩

end Papers.arxiv_2308_09655

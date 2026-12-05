module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2307_15899.DGMatrix

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral Structure and Exponential Stability of the Central-Flux DG Matrix

Establishes the stability and spectral properties of the 1D periodic central-flux modal
Discontinuous Galerkin (DG) matrix $A = (\Delta x \mathcal{M})^{-1} \mathcal{D}$:

1. **Proposition 1 (Exponential DG stability in both canonical norms)**:
   - Exact orthogonality of $\exp(t S_A)$ for the skew-symmetric conjugate
     $S_A = \mathcal{M}^{1/2} A \mathcal{M}^{-1/2}$, yielding exact $L^2$ ($\mathcal{M}$-norm)
     isometry $\|\exp(t A) v\|_{\mathcal{M}} = \|v\|_{\mathcal{M}}$ and unit induced operator norm
     $\|\exp(t A)\|_{\mathcal{M}} = 1$ uniformly in $k$, $N$, $\Delta x$, and $t$.
   - Kronecker factorization $\mathcal{M}^{1/2} = I_N \otimes M^{1/2}$ and
     $\mathcal{M}^{-1/2} = I_N \otimes M^{-1/2}$, yielding the $N$-, $\Delta x$-, and $t$-uniform
     Euclidean 2-norm bound
     $\|\exp(t A)\|_2 \le \|M^{1/2}\|_2 \|M^{-1/2}\|_2$ for every polynomial degree $k$.
2. **Remark 1 (Block-circulant DFT reduction)**:
   - Unitary block-diagonalization of $A_{\mathbb{C}}$ via the positive-phase unitary DFT matrix
     `Matrix.posDFTMatrix N` ($F_N \otimes I_{k+1}$) into the $(k+1) \times (k+1)$ Fourier symbol
     blocks $\mathcal{C}_j = \Delta x^{-1} M^{-1}(D_1 + \rho_j D_2 + \rho_j^{N-1} D_3)$, proving
     exact equivalence of complex eigenvalues and characteristic polynomial factorization.
3. **Remark 2 (Purely imaginary spectrum, complex diagonalizability, charpoly parity)**:
   - Every complex eigenvalue of $A$ (and of every Fourier symbol $\mathcal{C}_j$) has zero real
     part.
   - $A_{\mathbb{C}}$ is diagonalizable over $\mathbb{C}$ with purely imaginary diagonal entries
     via the spectral theorem for the Hermitian matrix $i (S_A)_{\mathbb{C}}$.
   - Characteristic polynomial parity
     $P_A(-\lambda) = (-1)^{(k+1)N} P_A(\lambda)$ and $P_A(0) = 0$.

## Main declarations

- `dgMassNorm`, `dgMassOpNorm`, `dgMassOpNorm_eq_sSup`
- `exp_skewSymmForm_orthogonal`, `dgMassNorm_exp_dgMatrix`, `dgMassOpNorm_exp_dgMatrix`
- `proposition1_massOpNorm`, `cfcSqrt_globalMassMatrix`, `invSqrt_globalMassMatrix`,
  `l2OpNorm_exp_dgMatrix_le`, `proposition1_l2OpNorm`
- `dgRootOfUnity`, `dgFourierSymbol`, `dgMatrix_dft_blockDiagonal`,
  `exists_eigenvector_dgMatrix_iff_exists_dgFourierSymbol`, `charpoly_dgMatrix_map_complex_eq_prod`
- `dgMatrix_complex_eigenvalue_re_eq_zero`, `dgFourierSymbol_eigenvalue_re_eq_zero`,
  `skewSymmForm_unitary_diagonalizable`, `dgMatrix_diagonalizable_complex`,
  `dgMatrix_charpoly_eq_skewSymmForm`, `dgMatrix_charpoly_neg`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 2, Remark 1 (L282–287): block-circulant DFT reduction to $\mathcal{C}_j$.
- Section 2, Remark 2 (`\label{remark_eigenA}`, L289–302): purely imaginary eigenvalues,
  diagonalizability, and characteristic polynomial parity.
- Section 2, Proposition 1 (L316–340): uniform operator-norm bound $\|\exp(t A)\| \le C$.
-/

namespace Papers.arxiv_2307_15899

open Matrix Polynomial
open scoped Kronecker MatrixOrder

public section

noncomputable section

/-! ### 1. Mass-Matrix Induced Norm and Proposition 1 (Exponential DG Stability) -/

private lemma cfcSqrt_globalMassMatrix_isSymm (k N : ℕ) :
    (CFC.sqrt (globalMassMatrix k N)).IsSymm :=
  isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (globalMassMatrix k N))).isHermitian

private lemma cfcSqrt_localMassMatrix_isSymm (k : ℕ) :
    (CFC.sqrt (localMassMatrix k)).IsSymm :=
  isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (localMassMatrix k))).isHermitian

private lemma isUnit_cfcSqrt_globalMassMatrix (k N : ℕ) :
    IsUnit (CFC.sqrt (globalMassMatrix k N)) := by
  have hM := posDef_globalMassMatrix k N
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 := congr_arg Matrix.det hM.sqrt_mul_invSqrt
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)

private lemma isUnit_cfcSqrt_localMassMatrix (k : ℕ) :
    IsUnit (CFC.sqrt (localMassMatrix k)) := by
  have hM := posDef_localMassMatrix k
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 := congr_arg Matrix.det hM.sqrt_mul_invSqrt
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)

private lemma l2OpNorm_eq_norm_l2Operator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.l2OpNorm A = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  rfl

private lemma euclidean_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- The $\mathcal{M}$-induced ($L^2$) modal vector norm
$\|v\|_{\mathcal{M}} = \sqrt{v^T \mathcal{M} v}$ on $\mathbb{R}^{N \times (k+1)}$. -/
def dgMassNorm (k N : ℕ) (v : Fin N × Fin (k + 1) → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (globalMassMatrix k N *ᵥ v))

/-- Definitional unfolding of `dgMassNorm`. -/
lemma dgMassNorm_def (k N : ℕ) (v : Fin N × Fin (k + 1) → ℝ) :
    dgMassNorm k N v = Real.sqrt (v ⬝ᵥ (globalMassMatrix k N *ᵥ v)) := by
  rfl

/-- Nonnegativity of `dgMassNorm`. -/
lemma dgMassNorm_nonneg (k N : ℕ) (v : Fin N × Fin (k + 1) → ℝ) :
    0 ≤ dgMassNorm k N v :=
  Real.sqrt_nonneg _

/-- Squared $\mathcal{M}$-norm equals the positive-definite quadratic form $v^T \mathcal{M} v$. -/
lemma dgMassNorm_sq (k N : ℕ) (v : Fin N × Fin (k + 1) → ℝ) :
    (dgMassNorm k N v) ^ 2 = v ⬝ᵥ (globalMassMatrix k N *ᵥ v) := by
  rw [dgMassNorm_def]
  have hnn : 0 ≤ v ⬝ᵥ (globalMassMatrix k N *ᵥ v) := by
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posDef_globalMassMatrix k N).posSemidef).2 v
  exact Real.sq_sqrt hnn

/-- Characterization of `dgMassNorm` as the Euclidean norm of $\mathcal{M}^{1/2} v$. -/
theorem dgMassNorm_eq_euclidean_sqrt (k N : ℕ) (v : Fin N × Fin (k + 1) → ℝ) :
    dgMassNorm k N v = ‖WithLp.toLp 2 (CFC.sqrt (globalMassMatrix k N) *ᵥ v)‖ := by
  refine (sq_eq_sq₀ (dgMassNorm_nonneg k N v) (norm_nonneg _)).mp ?_
  rw [dgMassNorm_sq, euclidean_norm_sq_eq_dotProduct]
  have hM := posDef_globalMassMatrix k N
  have hsymm := cfcSqrt_globalMassMatrix_isSymm k N
  calc v ⬝ᵥ (globalMassMatrix k N *ᵥ v)
      = v ⬝ᵥ ((CFC.sqrt (globalMassMatrix k N) * CFC.sqrt (globalMassMatrix k N)) *ᵥ v) := by
        rw [CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
    _ = v ⬝ᵥ ((CFC.sqrt (globalMassMatrix k N))ᵀ *ᵥ (CFC.sqrt (globalMassMatrix k N) *ᵥ v)) := by
        rw [hsymm.eq, Matrix.mulVec_mulVec]
    _ = (CFC.sqrt (globalMassMatrix k N) *ᵥ v) ⬝ᵥ (CFC.sqrt (globalMassMatrix k N) *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The $\mathcal{M}$-norm of the zero vector is $0$. -/
@[simp]
lemma dgMassNorm_zero (k N : ℕ) : dgMassNorm k N 0 = 0 := by
  simp [dgMassNorm_def]

/-- Positive definiteness of `dgMassNorm`: $\|v\|_{\mathcal{M}} = 0 \iff v = 0$. -/
lemma dgMassNorm_eq_zero_iff (k N : ℕ) (v : Fin N × Fin (k + 1) → ℝ) :
    dgMassNorm k N v = 0 ↔ v = 0 := by
  rw [dgMassNorm_eq_euclidean_sqrt, norm_eq_zero]
  constructor
  · intro hv
    have h0 : CFC.sqrt (globalMassMatrix k N) *ᵥ v = 0 :=
      (WithLp.toLp_injective 2) hv
    have h1 := congr_arg ((posDef_globalMassMatrix k N).invSqrt *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, (posDef_globalMassMatrix k N).invSqrt_mul_sqrt,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  · intro hv; subst hv; simp

/-- Homogeneity of `dgMassNorm`: $\|c v\|_{\mathcal{M}} = |c| \|v\|_{\mathcal{M}}$. -/
lemma dgMassNorm_smul (k N : ℕ) (c : ℝ) (v : Fin N × Fin (k + 1) → ℝ) :
    dgMassNorm k N (c • v) = |c| * dgMassNorm k N v := by
  rw [dgMassNorm_eq_euclidean_sqrt, dgMassNorm_eq_euclidean_sqrt, Matrix.mulVec_smul]
  change ‖c • WithLp.toLp 2 (CFC.sqrt (globalMassMatrix k N) *ᵥ v)‖ = _
  rw [norm_smul, Real.norm_eq_abs]

/-- The matrix norm induced by the $\mathcal{M}$-inner-product norm:
$\|B\|_{\mathcal{M}} = \|\mathcal{M}^{1/2} B \mathcal{M}^{-1/2}\|_2$. -/
def dgMassOpNorm (k N : ℕ)
    (B : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) : ℝ :=
  Matrix.l2OpNorm (CFC.sqrt (globalMassMatrix k N) * B * (posDef_globalMassMatrix k N).invSqrt)

/-- Definitional unfolding of `dgMassOpNorm`. -/
lemma dgMassOpNorm_def (k N : ℕ)
    (B : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) :
    dgMassOpNorm k N B =
      Matrix.l2OpNorm
        (CFC.sqrt (globalMassMatrix k N) * B * (posDef_globalMassMatrix k N).invSqrt) := by
  rfl

/-- Nonnegativity of `dgMassOpNorm`. -/
lemma dgMassOpNorm_nonneg (k N : ℕ)
    (B : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) :
    0 ≤ dgMassOpNorm k N B :=
  Matrix.l2OpNorm_nonneg _

/-- The identity matrix has $\mathcal{M}$-induced operator norm $1$ for $N \ge 1$. -/
@[simp]
lemma dgMassOpNorm_one (k N : ℕ) [NeZero N] : dgMassOpNorm k N 1 = 1 := by
  rw [dgMassOpNorm_def, Matrix.mul_one, (posDef_globalMassMatrix k N).sqrt_mul_invSqrt,
    Matrix.l2OpNorm_one]

/-- Submultiplicativity of `dgMassOpNorm`: $\|B_1 B_2\|_{\mathcal{M}} \le \|B_1\|_{\mathcal{M}}
\|B_2\|_{\mathcal{M}}$. -/
theorem dgMassOpNorm_mul_le (k N : ℕ)
    (B₁ B₂ : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) :
    dgMassOpNorm k N (B₁ * B₂) ≤ dgMassOpNorm k N B₁ * dgMassOpNorm k N B₂ := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMassOpNorm_def, dgMassOpNorm_def, dgMassOpNorm_def]
  have hsplit : CFC.sqrt (globalMassMatrix k N) * (B₁ * B₂) * hM.invSqrt =
      (CFC.sqrt (globalMassMatrix k N) * B₁ * hM.invSqrt) *
        (CFC.sqrt (globalMassMatrix k N) * B₂ * hM.invSqrt) := by
    calc CFC.sqrt (globalMassMatrix k N) * (B₁ * B₂) * hM.invSqrt
        = CFC.sqrt (globalMassMatrix k N) * B₁ * (hM.invSqrt * CFC.sqrt (globalMassMatrix k N)) *
            B₂ * hM.invSqrt := by
          rw [hM.invSqrt_mul_sqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt (globalMassMatrix k N) * B₁ * hM.invSqrt) *
            (CFC.sqrt (globalMassMatrix k N) * B₂ * hM.invSqrt) := by
          simp only [Matrix.mul_assoc]
  rw [hsplit]
  exact Matrix.l2OpNorm_mul_le _ _

/-- Operator-norm compatibility: $\|B v\|_{\mathcal{M}} \le \|B\|_{\mathcal{M}}
\|v\|_{\mathcal{M}}$. -/
theorem dgMassNorm_mulVec_le (k N : ℕ)
    (B : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ)
    (v : Fin N × Fin (k + 1) → ℝ) :
    dgMassNorm k N (B *ᵥ v) ≤ dgMassOpNorm k N B * dgMassNorm k N v := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMassNorm_eq_euclidean_sqrt, dgMassNorm_eq_euclidean_sqrt, dgMassOpNorm_def]
  set C := CFC.sqrt (globalMassMatrix k N) * B * hM.invSqrt
  set w : EuclideanSpace ℝ (Fin N × Fin (k + 1)) :=
    WithLp.toLp 2 (CFC.sqrt (globalMassMatrix k N) *ᵥ v)
  have hCw : WithLp.toLp 2 (CFC.sqrt (globalMassMatrix k N) *ᵥ (B *ᵥ v)) =
      Matrix.toEuclideanRectCLM C w := by
    ext i
    change (CFC.sqrt (globalMassMatrix k N) *ᵥ (B *ᵥ v)) i = (C *ᵥ w.ofLp) i
    have hvec : C *ᵥ w.ofLp = CFC.sqrt (globalMassMatrix k N) *ᵥ (B *ᵥ v) := by
      calc C *ᵥ (CFC.sqrt (globalMassMatrix k N) *ᵥ v)
          = (CFC.sqrt (globalMassMatrix k N) * B * hM.invSqrt *
              CFC.sqrt (globalMassMatrix k N)) *ᵥ v := by
            rw [Matrix.mulVec_mulVec]
        _ = (CFC.sqrt (globalMassMatrix k N) * B *
              (hM.invSqrt * CFC.sqrt (globalMassMatrix k N))) *ᵥ v := by
            simp only [Matrix.mul_assoc]
        _ = CFC.sqrt (globalMassMatrix k N) *ᵥ (B *ᵥ v) := by
            rw [hM.invSqrt_mul_sqrt, Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [hvec]
  rw [hCw, Matrix.l2OpNorm_def]
  exact (Matrix.toEuclideanRectCLM C).le_opNorm w

/-- Upper-bound characterization of `dgMassOpNorm`. -/
theorem dgMassOpNorm_le_of_forall (k N : ℕ)
    (B : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, dgMassNorm k N (B *ᵥ v) ≤ c * dgMassNorm k N v) :
    dgMassOpNorm k N B ≤ c := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMassOpNorm_def, Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun w ↦ ?_
  let v : Fin N × Fin (k + 1) → ℝ := hM.invSqrt *ᵥ w.ofLp
  have hv_norm : dgMassNorm k N v = ‖w‖ := by
    rw [dgMassNorm_eq_euclidean_sqrt]
    have heq : CFC.sqrt (globalMassMatrix k N) *ᵥ v = w.ofLp := by
      rw [Matrix.mulVec_mulVec, hM.sqrt_mul_invSqrt, Matrix.one_mulVec]
    rw [heq]
  have hBv_norm : dgMassNorm k N (B *ᵥ v) =
      ‖Matrix.toEuclideanRectCLM
        (CFC.sqrt (globalMassMatrix k N) * B * hM.invSqrt) w‖ := by
    rw [dgMassNorm_eq_euclidean_sqrt]
    congr 1
    ext i
    change (CFC.sqrt (globalMassMatrix k N) *ᵥ (B *ᵥ (hM.invSqrt *ᵥ w.ofLp))) i =
      ((CFC.sqrt (globalMassMatrix k N) * B * hM.invSqrt) *ᵥ w.ofLp) i
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simpa only [hv_norm, hBv_norm] using h v

/-- Exact induced-norm identity: `dgMassOpNorm` equals the supremum of $\|B v\|_{\mathcal{M}}$
over the unit sphere $\{v : \|v\|_{\mathcal{M}} = 1\}$. -/
theorem dgMassOpNorm_eq_sSup (k N : ℕ) [NeZero N]
    (B : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) :
    dgMassOpNorm k N B =
      sSup { r : ℝ | ∃ v : Fin N × Fin (k + 1) → ℝ,
        dgMassNorm k N v = 1 ∧ r = dgMassNorm k N (B *ᵥ v) } := by
  set S : Set ℝ := { r : ℝ | ∃ v : Fin N × Fin (k + 1) → ℝ,
    dgMassNorm k N v = 1 ∧ r = dgMassNorm k N (B *ᵥ v) }
  have hM := posDef_globalMassMatrix k N
  let e₀ : Fin N × Fin (k + 1) → ℝ := Pi.single (0, 0) (1 : ℝ)
  let v₀ : Fin N × Fin (k + 1) → ℝ := hM.invSqrt *ᵥ e₀
  have hv₀ : dgMassNorm k N v₀ = 1 := by
    rw [dgMassNorm_eq_euclidean_sqrt]
    have heq : CFC.sqrt (globalMassMatrix k N) *ᵥ v₀ = e₀ := by
      rw [Matrix.mulVec_mulVec, hM.sqrt_mul_invSqrt, Matrix.one_mulVec]
    rw [heq]
    have hsq : ‖WithLp.toLp 2 e₀‖ ^ 2 = 1 := by
      rw [euclidean_norm_sq_eq_dotProduct, dotProduct,
        Finset.sum_eq_single ((0, 0) : Fin N × Fin (k + 1))]
      · simp [e₀]
      · intro x _ hx; simp [e₀, hx]
      · simp
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 e₀)])
  have hne : S.Nonempty := ⟨dgMassNorm k N (B *ᵥ v₀), v₀, hv₀, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨dgMassOpNorm k N B, ?_⟩
    rintro r ⟨v, hv1, rfl⟩
    simpa [hv1] using dgMassNorm_mulVec_le k N B v
  refine le_antisymm ?_ (csSup_le hne fun r ⟨v, hv1, hr⟩ ↦ by
    rw [hr]; simpa [hv1] using dgMassNorm_mulVec_le k N B v)
  have hsSup_nonneg : 0 ≤ sSup S :=
    (dgMassNorm_nonneg k N (B *ᵥ v₀)).trans (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
  refine dgMassOpNorm_le_of_forall k N B hsSup_nonneg fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < dgMassNorm k N v :=
      lt_of_le_of_ne (dgMassNorm_nonneg k N v) (Ne.symm (mt (dgMassNorm_eq_zero_iff k N v).mp hv))
    let u := (dgMassNorm k N v)⁻¹ • v
    have hu1 : dgMassNorm k N u = 1 := by
      rw [dgMassNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hBu : dgMassNorm k N (B *ᵥ u) ≤ sSup S := le_csSup hbdd ⟨u, hu1, rfl⟩
    rw [show B *ᵥ u = (dgMassNorm k N v)⁻¹ • (B *ᵥ v) by rw [Matrix.mulVec_smul],
      dgMassNorm_smul, abs_of_pos (inv_pos.mpr hv_pos)] at hBu
    exact (inv_mul_le_iff₀ hv_pos).mp hBu |>.trans_eq (mul_comm _ _)

/-- Transpose of $\exp(t S_A)$ equals $\exp(-t S_A)$ by skew-symmetry $S_A^T = -S_A$. -/
theorem exp_skewSymmForm_transpose (k N : ℕ) [NeZero N] (dx t : ℝ) :
    (NormedSpace.exp (t • skewSymmForm k N dx))ᵀ =
      NormedSpace.exp (-(t • skewSymmForm k N dx)) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, skewSymmForm_transpose, smul_neg]

/-- Orthogonality of $\exp(t S_A)$: $\exp(t S_A)^T \exp(t S_A) = I$. -/
theorem exp_skewSymmForm_orthogonal (k N : ℕ) [NeZero N] (dx t : ℝ) :
    (NormedSpace.exp (t • skewSymmForm k N dx))ᵀ *
      NormedSpace.exp (t • skewSymmForm k N dx) = 1 := by
  rw [exp_skewSymmForm_transpose, Matrix.exp_neg_mul_exp]

/-- Orthogonality of $\exp(t S_A)$ on the right: $\exp(t S_A) \exp(t S_A)^T = I$. -/
theorem exp_skewSymmForm_mul_transpose (k N : ℕ) [NeZero N] (dx t : ℝ) :
    NormedSpace.exp (t • skewSymmForm k N dx) *
      (NormedSpace.exp (t • skewSymmForm k N dx))ᵀ = 1 := by
  rw [exp_skewSymmForm_transpose, Matrix.exp_mul_exp_neg]

/-- Every orthogonal propagator $\exp(t S_A)$ has Euclidean operator norm exactly $1$. -/
theorem l2OpNorm_exp_skewSymmForm (k N : ℕ) [NeZero N] (dx t : ℝ) :
    Matrix.l2OpNorm (NormedSpace.exp (t • skewSymmForm k N dx)) = 1 := by
  set Q := NormedSpace.exp (t • skewSymmForm k N dx)
  have hQ : Qᴴ * Q = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact exp_skewSymmForm_orthogonal k N dx t
  refine le_antisymm (Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hQ) ?_
  have h1 : (1 : ℝ) ≤ Matrix.l2OpNorm Q * Matrix.l2OpNorm Q := by
    calc (1 : ℝ) = Matrix.l2OpNorm (1 : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ) :=
          (Matrix.l2OpNorm_one).symm
      _ = Matrix.l2OpNorm (Qᴴ * Q) := by rw [hQ]
      _ ≤ Matrix.l2OpNorm Qᴴ * Matrix.l2OpNorm Q := Matrix.l2OpNorm_mul_le _ _
      _ = Matrix.l2OpNorm Q * Matrix.l2OpNorm Q := by rw [Matrix.l2OpNorm_conjTranspose]
  nlinarith [Matrix.l2OpNorm_nonneg Q]

/-- Conjugation formula for the DG matrix exponential:
$\exp(t A) = \mathcal{M}^{-1/2} \exp(t S_A) \mathcal{M}^{1/2}$. -/
theorem exp_dgMatrix_eq_conj_exp_skewSymmForm (k N : ℕ) [NeZero N] (dx t : ℝ) :
    NormedSpace.exp (t • dgMatrix k N dx) =
      (posDef_globalMassMatrix k N).invSqrt *
        NormedSpace.exp (t • skewSymmForm k N dx) *
        CFC.sqrt (globalMassMatrix k N) := by
  have hM := posDef_globalMassMatrix k N
  have hinv : hM.invSqrt⁻¹ = CFC.sqrt (globalMassMatrix k N) :=
    Matrix.inv_eq_right_inv hM.invSqrt_mul_sqrt
  have hconj : t • dgMatrix k N dx =
      hM.invSqrt * (t • skewSymmForm k N dx) * hM.invSqrt⁻¹ := by
    rw [hinv, dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.exp_conj _ _ hM.isUnit_invSqrt, hinv]

/-- Exact $L^2$ ($\mathcal{M}$-norm) isometry of the exponential-DG propagator for all
$k, N, \Delta x, t$, and all modal vectors $v$. -/
theorem dgMassNorm_exp_dgMatrix (k N : ℕ) [NeZero N] (dx t : ℝ)
    (v : Fin N × Fin (k + 1) → ℝ) :
    dgMassNorm k N (NormedSpace.exp (t • dgMatrix k N dx) *ᵥ v) = dgMassNorm k N v := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMassNorm_eq_euclidean_sqrt, dgMassNorm_eq_euclidean_sqrt]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct]
  set Q := NormedSpace.exp (t • skewSymmForm k N dx)
  set w := CFC.sqrt (globalMassMatrix k N) *ᵥ v
  have hmul : CFC.sqrt (globalMassMatrix k N) *ᵥ (NormedSpace.exp (t • dgMatrix k N dx) *ᵥ v) =
      Q *ᵥ w := by
    calc CFC.sqrt (globalMassMatrix k N) *ᵥ (NormedSpace.exp (t • dgMatrix k N dx) *ᵥ v)
        = (CFC.sqrt (globalMassMatrix k N) * (hM.invSqrt * Q *
            CFC.sqrt (globalMassMatrix k N))) *ᵥ v := by
          rw [exp_dgMatrix_eq_conj_exp_skewSymmForm, Matrix.mulVec_mulVec]
      _ = ((CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) * Q *
            CFC.sqrt (globalMassMatrix k N)) *ᵥ v := by
          simp only [Matrix.mul_assoc]
      _ = Q *ᵥ w := by
          rw [hM.sqrt_mul_invSqrt, Matrix.one_mul, Matrix.mulVec_mulVec]
  rw [hmul]
  calc (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)
      = (w ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ w) := by rw [Matrix.vecMul_transpose]
    _ = w ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ w)) := by rw [← Matrix.dotProduct_mulVec]
    _ = w ⬝ᵥ ((Qᵀ * Q) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
    _ = w ⬝ᵥ w := by rw [exp_skewSymmForm_orthogonal, Matrix.one_mulVec]

/-- Exact $\mathcal{M}$-induced operator norm of the exponential-DG propagator:
$\|\exp(t A)\|_{\mathcal{M}} = 1$. -/
theorem dgMassOpNorm_exp_dgMatrix (k N : ℕ) [NeZero N] (dx t : ℝ) :
    dgMassOpNorm k N (NormedSpace.exp (t • dgMatrix k N dx)) = 1 := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMassOpNorm_def, exp_dgMatrix_eq_conj_exp_skewSymmForm]
  have hsimp : CFC.sqrt (globalMassMatrix k N) *
      (hM.invSqrt * NormedSpace.exp (t • skewSymmForm k N dx) *
        CFC.sqrt (globalMassMatrix k N)) * hM.invSqrt =
      NormedSpace.exp (t • skewSymmForm k N dx) := by
    calc CFC.sqrt (globalMassMatrix k N) *
          (hM.invSqrt * NormedSpace.exp (t • skewSymmForm k N dx) *
            CFC.sqrt (globalMassMatrix k N)) * hM.invSqrt
        = (CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) *
            NormedSpace.exp (t • skewSymmForm k N dx) *
            (CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) := by
          simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp (t • skewSymmForm k N dx) := by
          rw [hM.sqrt_mul_invSqrt, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp, l2OpNorm_exp_skewSymmForm]

/-- Proposition 1 (`\label{prop:1}`, L316–340) in the canonical $\mathcal{M}$-induced ($L^2$)
operator norm: there exists $C > 0$ (namely $C = 1$) such that
$\|\exp(t A)\|_{\mathcal{M}} \le C$ for all $k, N, \Delta x, t$. -/
theorem proposition1_massOpNorm :
    ∃ C > 0, ∀ (k N : ℕ) [NeZero N] (dx t : ℝ),
      dgMassOpNorm k N (NormedSpace.exp (t • dgMatrix k N dx)) ≤ C :=
  ⟨1, zero_lt_one, fun k N _ dx t ↦ (dgMassOpNorm_exp_dgMatrix k N dx t).le⟩

/-- Kronecker factorization of the square root of the global mass matrix:
$\mathcal{M}^{1/2} = I_N \otimes M^{1/2}$. -/
theorem cfcSqrt_globalMassMatrix (k N : ℕ) :
    CFC.sqrt (globalMassMatrix k N) =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ CFC.sqrt (localMassMatrix k) := by
  have hM := posDef_globalMassMatrix k N
  have hm := posDef_localMassMatrix k
  have hkr_nonneg : 0 ≤ (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ CFC.sqrt (localMassMatrix k) :=
    (Matrix.PosSemidef.one.kronecker
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (localMassMatrix k)))).nonneg
  rw [CFC.sqrt_eq_iff (globalMassMatrix k N) _ hM.posSemidef.nonneg hkr_nonneg]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
    CFC.sqrt_mul_sqrt_self _ hm.posSemidef.nonneg, globalMassMatrix_def]

/-- Kronecker factorization of the inverse square root of the global mass matrix:
$\mathcal{M}^{-1/2} = I_N \otimes M^{-1/2}$. -/
theorem invSqrt_globalMassMatrix (k N : ℕ) :
    (posDef_globalMassMatrix k N).invSqrt =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (posDef_localMassMatrix k).invSqrt := by
  rw [Matrix.PosDef.invSqrt_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [cfcSqrt_globalMassMatrix, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    (posDef_localMassMatrix k).sqrt_mul_invSqrt, Matrix.one_kronecker_one]

/-- The Euclidean 2-norm of $\mathcal{M}^{1/2}$ is independent of the mesh size $N$. -/
theorem l2OpNorm_cfcSqrt_globalMassMatrix (k N : ℕ) [NeZero N] :
    Matrix.l2OpNorm (CFC.sqrt (globalMassMatrix k N)) =
      Matrix.l2OpNorm (CFC.sqrt (localMassMatrix k)) := by
  rw [cfcSqrt_globalMassMatrix, l2OpNorm_eq_norm_l2Operator, l2OpNorm_eq_norm_l2Operator]
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_kronecker, ← l2OpNorm_eq_norm_l2Operator, Matrix.l2OpNorm_one, one_mul]

/-- The Euclidean 2-norm of $\mathcal{M}^{-1/2}$ is independent of the mesh size $N$. -/
theorem l2OpNorm_invSqrt_globalMassMatrix (k N : ℕ) [NeZero N] :
    Matrix.l2OpNorm (posDef_globalMassMatrix k N).invSqrt =
      Matrix.l2OpNorm (posDef_localMassMatrix k).invSqrt := by
  rw [invSqrt_globalMassMatrix, l2OpNorm_eq_norm_l2Operator, l2OpNorm_eq_norm_l2Operator]
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_kronecker, ← l2OpNorm_eq_norm_l2Operator, Matrix.l2OpNorm_one, one_mul]

/-- Explicit Euclidean 2-norm stability bound for the exponential-DG propagator, uniform in
$N$, $\Delta x$, and $t$:
$\|\exp(t A)\|_2 \le \|M^{1/2}\|_2 \|M^{-1/2}\|_2 = \sqrt{\mathrm{cond}_2(M)}$. -/
theorem l2OpNorm_exp_dgMatrix_le (k N : ℕ) [NeZero N] (dx t : ℝ) :
    Matrix.l2OpNorm (NormedSpace.exp (t • dgMatrix k N dx)) ≤
      Matrix.l2OpNorm (CFC.sqrt (localMassMatrix k)) *
        Matrix.l2OpNorm (posDef_localMassMatrix k).invSqrt := by
  rw [exp_dgMatrix_eq_conj_exp_skewSymmForm]
  calc Matrix.l2OpNorm ((posDef_globalMassMatrix k N).invSqrt *
          NormedSpace.exp (t • skewSymmForm k N dx) *
          CFC.sqrt (globalMassMatrix k N))
      ≤ Matrix.l2OpNorm ((posDef_globalMassMatrix k N).invSqrt *
          NormedSpace.exp (t • skewSymmForm k N dx)) *
          Matrix.l2OpNorm (CFC.sqrt (globalMassMatrix k N)) :=
        Matrix.l2OpNorm_mul_le _ _
    _ ≤ (Matrix.l2OpNorm (posDef_globalMassMatrix k N).invSqrt *
          Matrix.l2OpNorm (NormedSpace.exp (t • skewSymmForm k N dx))) *
          Matrix.l2OpNorm (CFC.sqrt (globalMassMatrix k N)) :=
        mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le _ _) (Matrix.l2OpNorm_nonneg _)
    _ = Matrix.l2OpNorm (CFC.sqrt (localMassMatrix k)) *
          Matrix.l2OpNorm (posDef_localMassMatrix k).invSqrt := by
        rw [l2OpNorm_exp_skewSymmForm, mul_one, l2OpNorm_invSqrt_globalMassMatrix,
          l2OpNorm_cfcSqrt_globalMassMatrix, mul_comm]

/-- Proposition 1 (L316–340) in the standard Euclidean 2-norm `Matrix.l2OpNorm`: for every
polynomial degree $k$, there exists $C > 0$ (uniform in $N, \Delta x, t$) such that
$\|\exp(t A)\|_2 \le C$. -/
theorem proposition1_l2OpNorm (k : ℕ) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (dx t : ℝ),
      Matrix.l2OpNorm (NormedSpace.exp (t • dgMatrix k N dx)) ≤ C := by
  have hsqrt_ne : CFC.sqrt (localMassMatrix k) ≠ 0 := by
    intro h0
    have h1 := (posDef_localMassMatrix k).sqrt_mul_invSqrt
    rw [h0, Matrix.zero_mul] at h1
    have h00 := congr_fun (congr_fun h1 0) 0
    simp at h00
  have hinv_ne : (posDef_localMassMatrix k).invSqrt ≠ 0 := by
    intro h0
    have h1 := (posDef_localMassMatrix k).invSqrt_mul_sqrt
    rw [h0, Matrix.zero_mul] at h1
    have h00 := congr_fun (congr_fun h1 0) 0
    simp at h00
  have hpos1 : 0 < Matrix.l2OpNorm (CFC.sqrt (localMassMatrix k)) :=
    lt_of_le_of_ne (Matrix.l2OpNorm_nonneg _)
      (Ne.symm (mt (Matrix.l2OpNorm_eq_zero_iff _).mp hsqrt_ne))
  have hpos2 : 0 < Matrix.l2OpNorm (posDef_localMassMatrix k).invSqrt :=
    lt_of_le_of_ne (Matrix.l2OpNorm_nonneg _)
      (Ne.symm (mt (Matrix.l2OpNorm_eq_zero_iff _).mp hinv_ne))
  exact ⟨Matrix.l2OpNorm (CFC.sqrt (localMassMatrix k)) *
      Matrix.l2OpNorm (posDef_localMassMatrix k).invSqrt,
    mul_pos hpos1 hpos2, fun N _ dx t ↦ l2OpNorm_exp_dgMatrix_le k N dx t⟩

/-! ### 2. Remark 1: Block-Circulant DFT Reduction to $(k+1) \times (k+1)$ Fourier Symbols -/

/-- Primitive-power $N$-th root of unity $\rho_j = \exp(2\pi i j / N)$ for
$j \in \mathrm{Fin}\,N$. -/
def dgRootOfUnity (N : ℕ) (j : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ))

/-- Definitional unfolding of `dgRootOfUnity`. -/
lemma dgRootOfUnity_def (N : ℕ) (j : Fin N) :
    dgRootOfUnity N j = Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) := by
  rfl

/-- Every `dgRootOfUnity N j` is an $N$-th root of unity: $\rho_j^N = 1$. -/
theorem dgRootOfUnity_pow_N (N : ℕ) [NeZero N] (j : Fin N) :
    (dgRootOfUnity N j) ^ N = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dgRootOfUnity_def, ← Complex.exp_nat_mul]
  rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) =
      (j.1 : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
  exact Complex.exp_nat_mul_two_pi_mul_I j.1

/-- Complex conjugate of $\rho_j$ equals $\rho_j^{N-1}$ for $N \ge 1$. -/
theorem star_dgRootOfUnity (N : ℕ) [NeZero N] (j : Fin N) :
    star (dgRootOfUnity N j) = (dgRootOfUnity N j) ^ (N - 1) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hmul_pow : dgRootOfUnity N j * (dgRootOfUnity N j) ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hN1, dgRootOfUnity_pow_N]
  have hmul_star : dgRootOfUnity N j * star (dgRootOfUnity N j) = 1 := by
    rw [dgRootOfUnity_def, RCLike.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) =
        -(2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : dgRootOfUnity N j ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_pow.symm)

/-- The $(k+1) \times (k+1)$ complex Fourier symbol matrix
$\mathcal{C}_j = \Delta x^{-1} M^{-1}(D_1 + \rho_j D_2 + \rho_j^{N-1} D_3)$ of Remark 1. -/
def dgFourierSymbol (k N : ℕ) (dx : ℝ) (j : Fin N) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  (dx⁻¹ : ℂ) • (((localMassMatrix k).map Complex.ofReal)⁻¹ *
    ((localStiffFlux1 k).map Complex.ofReal +
      dgRootOfUnity N j • (localFluxRight k).map Complex.ofReal +
      (dgRootOfUnity N j) ^ (N - 1) • (localFluxLeft k).map Complex.ofReal))

/-- Definitional unfolding of `dgFourierSymbol`. -/
lemma dgFourierSymbol_def (k N : ℕ) (dx : ℝ) (j : Fin N) :
    dgFourierSymbol k N dx j =
      (dx⁻¹ : ℂ) • (((localMassMatrix k).map Complex.ofReal)⁻¹ *
        ((localStiffFlux1 k).map Complex.ofReal +
          dgRootOfUnity N j • (localFluxRight k).map Complex.ofReal +
          (dgRootOfUnity N j) ^ (N - 1) • (localFluxLeft k).map Complex.ofReal)) := by
  rfl

private lemma map_ofReal_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_kronecker {l m n p : Type*}
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    (A ⊗ₖ B).map Complex.ofReal = A.map Complex.ofReal ⊗ₖ B.map Complex.ofReal := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [Matrix.kroneckerMap_apply]

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_localMassMatrix_inv (k : ℕ) :
    ((localMassMatrix k)⁻¹).map Complex.ofReal = ((localMassMatrix k).map Complex.ofReal)⁻¹ := by
  have hdet : IsUnit (localMassMatrix k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_localMassMatrix k)
  have hmul : (localMassMatrix k).map Complex.ofReal *
      ((localMassMatrix k)⁻¹).map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, Matrix.mul_nonsing_inv _ hdet, map_ofReal_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma map_ofReal_add {m n : Type*} (A B : Matrix m n ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j; simp

private lemma kronecker_conjTranspose {l m n p : Type*}
    (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-- Action of the complexified cyclic shift matrix on `Matrix.posDFTMatrix N`:
$S_{\mathbb{C}} F_N = F_N \mathrm{diag}(\rho_0, \dots, \rho_{N-1})$. -/
theorem cyclicShiftMatrix_map_mul_posDFTMatrix (N : ℕ) [NeZero N] :
    (cyclicShiftMatrix N).map Complex.ofReal * Matrix.posDFTMatrix N =
      Matrix.posDFTMatrix N * Matrix.diagonal (dgRootOfUnity N) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext r j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hlhs : ∑ x : Fin N, (cyclicShiftMatrix N).map Complex.ofReal r x *
      Matrix.posDFTMatrix N x j = Matrix.posDFTMatrix N (r + 1) j := by
    rw [Finset.sum_eq_single (r + 1)]
    · simp [cyclicShiftMatrix_apply]
    · intro x _ hx
      simp [cyclicShiftMatrix_apply, hx]
    · simp
  rw [hlhs, Matrix.posDFTMatrix_apply, Matrix.posDFTMatrix_apply, dgRootOfUnity_def]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 1
  by_cases hr : r.1 + 1 < N
  · have hval : ((r + 1 : Fin N) : ℕ) = r.1 + 1 := by
      rw [Fin.val_add_one_of_lt' hr]
    rw [hval]
    push_cast
    congr 1
    ring
  · have hrN : r.1 + 1 = N := by omega
    have hval : ((r + 1 : Fin N) : ℕ) = 0 := by
      have : r + 1 = 0 := by
        rcases eq_or_ne N 1 with rfl | hN1
        · exact Subsingleton.elim _ _
        · apply Fin.ext
          rw [Fin.val_add, Fin.val_one' N, show 1 % N = 1 from Nat.mod_eq_of_lt (by omega),
            hrN, Nat.mod_self, Fin.val_zero]
      simp [this]
    have harg : 2 * Real.pi * Complex.I * (r.1 : ℂ) * (j.1 : ℂ) / (N : ℂ) +
        2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ) =
        (j.1 : ℂ) * (2 * Real.pi * Complex.I) := by
      have hrC : (r.1 : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hrN
      calc 2 * Real.pi * Complex.I * (r.1 : ℂ) * (j.1 : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)
          = 2 * Real.pi * Complex.I * ((r.1 : ℂ) + 1) * (j.1 : ℂ) / (N : ℂ) := by ring
        _ = 2 * Real.pi * Complex.I * (N : ℂ) * (j.1 : ℂ) / (N : ℂ) := by rw [hrC]
        _ = (j.1 : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNne]
    rw [hval, harg, Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Complex.exp_nat_mul_two_pi_mul_I]

/-- Unitary DFT diagonalization of the right cyclic shift matrix:
$F_N^* S_{\mathbb{C}} F_N = \mathrm{diag}(\rho_0, \dots, \rho_{N-1})$. -/
theorem posDFTMatrix_conjTranspose_mul_cyclicShift_mul (N : ℕ) [NeZero N] :
    (Matrix.posDFTMatrix N)ᴴ * (cyclicShiftMatrix N).map Complex.ofReal * Matrix.posDFTMatrix N =
      Matrix.diagonal (dgRootOfUnity N) := by
  rw [Matrix.mul_assoc, cyclicShiftMatrix_map_mul_posDFTMatrix, ← Matrix.mul_assoc,
    Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- Unitary DFT diagonalization of the left cyclic shift matrix:
$F_N^* (S^T)_{\mathbb{C}} F_N = \mathrm{diag}(\rho_0^{N-1}, \dots, \rho_{N-1}^{N-1})$. -/
theorem posDFTMatrix_conjTranspose_mul_cyclicShift_transpose_mul (N : ℕ) [NeZero N] :
    (Matrix.posDFTMatrix N)ᴴ * ((cyclicShiftMatrix N)ᵀ).map Complex.ofReal *
      Matrix.posDFTMatrix N =
      Matrix.diagonal (fun j : Fin N ↦ (dgRootOfUnity N j) ^ (N - 1)) := by
  have hH : ((cyclicShiftMatrix N)ᵀ).map Complex.ofReal =
      ((cyclicShiftMatrix N).map Complex.ofReal)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h := congr_arg Matrix.conjTranspose (posDFTMatrix_conjTranspose_mul_cyclicShift_mul N)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, ← hH] at h
  rw [h, Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  exact star_dgRootOfUnity N j

/-- Entrywise block-diagonalization of the complexified DG matrix under $F_N \otimes I_{k+1}$. -/
theorem dgMatrix_dft_blockDiagonal_apply (k N : ℕ) [NeZero N] (dx : ℝ)
    (j₁ j₂ : Fin N) (l m : Fin (k + 1)) :
    ((Matrix.posDFTMatrix N ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))ᴴ *
      (dgMatrix k N dx).map Complex.ofReal *
      (Matrix.posDFTMatrix N ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) (j₁, l) (j₂, m) =
      if j₁ = j₂ then dgFourierSymbol k N dx j₁ l m else 0 := by
  set F := Matrix.posDFTMatrix N
  set I := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  set C₁ := ((localMassMatrix k).map Complex.ofReal)⁻¹ * (localStiffFlux1 k).map Complex.ofReal
  set C₂ := ((localMassMatrix k).map Complex.ofReal)⁻¹ * (localFluxRight k).map Complex.ofReal
  set C₃ := ((localMassMatrix k).map Complex.ofReal)⁻¹ * (localFluxLeft k).map Complex.ofReal
  have hA : (dgMatrix k N dx).map Complex.ofReal =
      (dx⁻¹ : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ C₁ +
        (cyclicShiftMatrix N).map Complex.ofReal ⊗ₖ C₂ +
        ((cyclicShiftMatrix N)ᵀ).map Complex.ofReal ⊗ₖ C₃) := by
    rw [dgMatrix_eq_blockCirculant, map_ofReal_smul, Complex.ofReal_inv, map_ofReal_add,
      map_ofReal_add, map_ofReal_kronecker, map_ofReal_kronecker, map_ofReal_kronecker,
      map_ofReal_one, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_localMassMatrix_inv]
  have hconj_kron : ∀ (X : Matrix (Fin N) (Fin N) ℂ)
      (Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      (F ⊗ₖ I)ᴴ * (X ⊗ₖ Y) * (F ⊗ₖ I) = (Fᴴ * X * F) ⊗ₖ Y := by
    intro X Y
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hconj : (F ⊗ₖ I)ᴴ * (dgMatrix k N dx).map Complex.ofReal * (F ⊗ₖ I) =
      (dx⁻¹ : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ C₁ +
        Matrix.diagonal (dgRootOfUnity N) ⊗ₖ C₂ +
        Matrix.diagonal (fun j : Fin N ↦ (dgRootOfUnity N j) ^ (N - 1)) ⊗ₖ C₃) := by
    rw [hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, hconj_kron, hconj_kron, hconj_kron,
      Matrix.mul_one, Matrix.posDFTMatrix_conjTranspose_mul_self,
      posDFTMatrix_conjTranspose_mul_cyclicShift_mul,
      posDFTMatrix_conjTranspose_mul_cyclicShift_transpose_mul]
  rw [hconj]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, one_mul, dgFourierSymbol_def, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, C₁, C₂, C₃]
  · simp [hj]

/-- Remark 1 (L282–287) block-diagonalization theorem: conjugating $A_{\mathbb{C}}$ by
$F_N \otimes I_{k+1}$ and swapping the product index order yields
`Matrix.blockDiagonal (dgFourierSymbol k N dx)`. -/
theorem dgMatrix_dft_blockDiagonal (k N : ℕ) [NeZero N] (dx : ℝ) :
    Matrix.reindex (Equiv.prodComm (Fin N) (Fin (k + 1)))
      (Equiv.prodComm (Fin N) (Fin (k + 1)))
      ((Matrix.posDFTMatrix N ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))ᴴ *
        (dgMatrix k N dx).map Complex.ofReal *
        (Matrix.posDFTMatrix N ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))) =
      Matrix.blockDiagonal (dgFourierSymbol k N dx) := by
  ext ⟨l, j₁⟩ ⟨m, j₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  exact dgMatrix_dft_blockDiagonal_apply k N dx j₁ j₂ l m

/-- Remark 1 (L282–287) eigenvalue reduction: $\mu \in \mathbb{C}$ is an eigenvalue of
$A_{\mathbb{C}}$ if and only if $\mu$ is an eigenvalue of the $(k+1) \times (k+1)$ Fourier symbol
$\mathcal{C}_j$ for some $j \in \mathrm{Fin}\,N$. -/
theorem exists_eigenvector_dgMatrix_iff_exists_dgFourierSymbol {k N : ℕ} [NeZero N]
    {dx : ℝ} {μ : ℂ} :
    (∃ v : Fin N × Fin (k + 1) → ℂ,
      v ≠ 0 ∧ (dgMatrix k N dx).map Complex.ofReal *ᵥ v = μ • v) ↔
    (∃ j : Fin N, ∃ w : Fin (k + 1) → ℂ,
      w ≠ 0 ∧ dgFourierSymbol k N dx j *ᵥ w = μ • w) := by
  set U := Matrix.posDFTMatrix N ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  set B := Uᴴ * (dgMatrix k N dx).map Complex.ofReal * U
  have hU_left : Uᴴ * U = 1 := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]
  have hU_right : U * Uᴴ = 1 := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul, Matrix.one_kronecker_one]
  have hB_mulVec : ∀ (y : Fin N × Fin (k + 1) → ℂ) (j : Fin N) (l : Fin (k + 1)),
      (B *ᵥ y) (j, l) = (dgFourierSymbol k N dx j *ᵥ fun m ↦ y (j, m)) l := by
    intro y j l
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [B, U]
      rw [dgMatrix_dft_blockDiagonal_apply k N dx j j l m]; simp
    · intro j₂ _ hj₂
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      dsimp only [B, U]
      rw [dgMatrix_dft_blockDiagonal_apply k N dx j j₂ l m]
      simp [Ne.symm hj₂]
    · simp
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    let y : Fin N × Fin (k + 1) → ℂ := Uᴴ *ᵥ v
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hv_ne
      calc v = (U * Uᴴ) *ᵥ v := by rw [hU_right, Matrix.one_mulVec]
        _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hy_eig : B *ᵥ y = μ • y := by
      calc B *ᵥ y
          = (Uᴴ * (dgMatrix k N dx).map Complex.ofReal * (U * Uᴴ)) *ᵥ v := by
            simp only [B, y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ ((dgMatrix k N dx).map Complex.ofReal *ᵥ v) := by
            rw [hU_right, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = μ • y := by rw [hv_eig, Matrix.mulVec_smul]
    have hex : ∃ p : Fin N × Fin (k + 1), y p ≠ 0 := Function.ne_iff.mp hy_ne
    obtain ⟨⟨j, m₀⟩, hm₀⟩ := hex
    refine ⟨j, fun m ↦ y (j, m), fun hw0 ↦ hm₀ (congr_fun hw0 m₀), ?_⟩
    funext l
    rw [← hB_mulVec y j l, hy_eig]
    rfl
  · rintro ⟨j, w, hw_ne, hw_eig⟩
    let y : Fin N × Fin (k + 1) → ℂ := fun p ↦ if p.1 = j then w p.2 else 0
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hw_ne
      funext m
      have := congr_fun hy0 (j, m)
      simpa [y] using this
    have hy_eig : B *ᵥ y = μ • y := by
      funext ⟨j', l⟩
      rw [hB_mulVec]
      by_cases hj : j' = j
      · subst hj
        have hfun : (fun m ↦ y (j', m)) = w := by funext m; simp [y]
        rw [hfun, hw_eig]
        simp [y]
      · have hfun : (fun m ↦ y (j', m)) = 0 := by funext m; simp [y, hj]
        rw [hfun, Matrix.mulVec_zero]
        simp [y, hj]
    let v : Fin N × Fin (k + 1) → ℂ := U *ᵥ y
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hy_ne
      calc y = (Uᴴ * U) *ᵥ y := by rw [hU_left, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    refine ⟨v, hv_ne, ?_⟩
    calc (dgMatrix k N dx).map Complex.ofReal *ᵥ v
        = ((U * Uᴴ) * (dgMatrix k N dx).map Complex.ofReal * U) *ᵥ y := by
          rw [hU_right, Matrix.one_mul, Matrix.mulVec_mulVec]
      _ = U *ᵥ (B *ᵥ y) := by simp only [B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • v := by rw [hy_eig, Matrix.mulVec_smul]

/-- Characteristic polynomial factorization induced by the Remark 1 DFT block-diagonalization:
$P_{A_{\mathbb{C}}}(\lambda) = \prod_{j=0}^{N-1} P_{\mathcal{C}_j}(\lambda)$. -/
theorem charpoly_dgMatrix_map_complex_eq_prod (k N : ℕ) [NeZero N] (dx : ℝ) :
    ((dgMatrix k N dx).map Complex.ofReal).charpoly =
      ∏ j : Fin N, (dgFourierSymbol k N dx j).charpoly := by
  set U := Matrix.posDFTMatrix N ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  set B := Uᴴ * (dgMatrix k N dx).map Complex.ofReal * U
  have hU_right : U * Uᴴ = 1 := by
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul, Matrix.one_kronecker_one]
  have hB_cp : B.charpoly = ((dgMatrix k N dx).map Complex.ofReal).charpoly := by
    calc B.charpoly
        = (U * (Uᴴ * (dgMatrix k N dx).map Complex.ofReal)).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = ((U * Uᴴ) * (dgMatrix k N dx).map Complex.ofReal).charpoly := by
          rw [Matrix.mul_assoc]
      _ = ((dgMatrix k N dx).map Complex.ofReal).charpoly := by
          rw [hU_right, Matrix.one_mul]
  rw [← hB_cp]
  have hre : (Matrix.blockDiagonal (dgFourierSymbol k N dx)).charpoly = B.charpoly := by
    rw [← dgMatrix_dft_blockDiagonal k N dx]
    exact Matrix.charpoly_reindex (Equiv.prodComm (Fin N) (Fin (k + 1))) B
  rw [← hre]
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly, Polynomial.eval_prod]
  simp_rw [Matrix.eval_charpoly]
  have hsub : Matrix.scalar (Fin (k + 1) × Fin N) z -
      Matrix.blockDiagonal (dgFourierSymbol k N dx) =
      Matrix.blockDiagonal (fun j : Fin N ↦
        Matrix.scalar (Fin (k + 1)) z - dgFourierSymbol k N dx j) := by
    ext ⟨l, j₁⟩ ⟨m, j₂⟩
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hlm : l = m <;>
        simp [Matrix.scalar_apply, Matrix.blockDiagonal_apply, hlm]
    · simp [Matrix.scalar_apply, Matrix.blockDiagonal_apply, hj]
  rw [hsub, Matrix.det_blockDiagonal]

/-! ### 3. Remark 2: Purely Imaginary Spectrum, Complex Diagonalizability, and Charpoly Parity -/

private lemma skewSymmForm_map_conjTranspose (k N : ℕ) [NeZero N] (dx : ℝ) :
    ((skewSymmForm k N dx).map Complex.ofReal)ᴴ = -((skewSymmForm k N dx).map Complex.ofReal) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, RCLike.star_def,
    Complex.conj_ofReal]
  have h := congr_fun (congr_fun (skewSymmForm_transpose k N dx) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h, Complex.ofReal_neg]

/-- Remark 2 (L289–302): every complex eigenvalue of the DG matrix $A$ is purely imaginary
($\mathrm{Re}(\mu) = 0$). -/
theorem dgMatrix_complex_eigenvalue_re_eq_zero {k N : ℕ} [NeZero N] {dx : ℝ} {μ : ℂ}
    {v : Fin N × Fin (k + 1) → ℂ} (hv : v ≠ 0)
    (heig : (dgMatrix k N dx).map Complex.ofReal *ᵥ v = μ • v) :
    μ.re = 0 := by
  have hM := posDef_globalMassMatrix k N
  set S := (skewSymmForm k N dx).map Complex.ofReal
  set R := (CFC.sqrt (globalMassMatrix k N)).map Complex.ofReal
  set Rinv := hM.invSqrt.map Complex.ofReal
  have hRRinv : Rinv * R = 1 := by
    rw [← map_ofReal_mul, hM.invSqrt_mul_sqrt, map_ofReal_one]
  have hRA : R * (dgMatrix k N dx).map Complex.ofReal = S * R := by
    rw [← map_ofReal_mul, ← map_ofReal_mul, dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM.sqrt_mul_invSqrt, Matrix.one_mul]
  let w := R *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    calc v = (Rinv * R) *ᵥ v := by rw [hRRinv, Matrix.one_mulVec]
      _ = Rinv *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hw_eig : S *ᵥ w = μ • w := by
    calc S *ᵥ w = (S * R) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (R * (dgMatrix k N dx).map Complex.ofReal) *ᵥ v := by rw [hRA]
      _ = R *ᵥ ((dgMatrix k N dx).map Complex.ofReal *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = μ • w := by rw [heig, Matrix.mulVec_smul]
  have hstar_quad : star (star w ⬝ᵥ (S *ᵥ w)) = -(star w ⬝ᵥ (S *ᵥ w)) := by
    calc star (star w ⬝ᵥ (S *ᵥ w))
        = ∑ i, w i * ∑ j, star (S i j) * star (w j) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, star (w j) * ∑ i, Sᴴ j i * w i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.conjTranspose_apply]
          ring
      _ = star w ⬝ᵥ (Sᴴ *ᵥ w) := rfl
      _ = -(star w ⬝ᵥ (S *ᵥ w)) := by
          rw [skewSymmForm_map_conjTranspose, Matrix.neg_mulVec, dotProduct_neg]
  have hnorm_pos : (0 : ℝ) < ∑ i, ‖w i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖w i‖) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi₀)⟩
  have hc_eq : star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul']
    norm_cast
  have hc_ne : star w ⬝ᵥ w ≠ 0 := by
    rw [hc_eq]
    exact Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hc_star : star (star w ⬝ᵥ w) = star w ⬝ᵥ w := by
    rw [hc_eq, RCLike.star_def, Complex.conj_ofReal]
  have hquad_val : star w ⬝ᵥ (S *ᵥ w) = μ * (star w ⬝ᵥ w) := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul]
  rw [hquad_val, star_mul', hc_star, ← neg_mul] at hstar_quad
  have hμ_star : star μ = -μ := mul_right_cancel₀ hc_ne hstar_quad
  have hre := congr_arg Complex.re hμ_star
  simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Corollary of Remarks 1 and 2: every complex eigenvalue of every Fourier symbol
$\mathcal{C}_j$ is purely imaginary ($\mathrm{Re}(\mu) = 0$). -/
theorem dgFourierSymbol_eigenvalue_re_eq_zero {k N : ℕ} [NeZero N] {dx : ℝ}
    {j : Fin N} {μ : ℂ} {w : Fin (k + 1) → ℂ} (hw : w ≠ 0)
    (heig : dgFourierSymbol k N dx j *ᵥ w = μ • w) :
    μ.re = 0 := by
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    exists_eigenvector_dgMatrix_iff_exists_dgFourierSymbol.mpr ⟨j, w, hw, heig⟩
  exact dgMatrix_complex_eigenvalue_re_eq_zero hv_ne hv_eig

/-- Unitary diagonalizability of the complexified skew-symmetric conjugate $S_A$ with purely
imaginary diagonal entries, via the spectral theorem for the Hermitian matrix
$H = i (S_A)_{\mathbb{C}}$. -/
theorem skewSymmForm_unitary_diagonalizable (k N : ℕ) [NeZero N] (dx : ℝ) :
    ∃ (U : Matrix.unitaryGroup (Fin N × Fin (k + 1)) ℂ)
      (D : Fin N × Fin (k + 1) → ℂ),
      (skewSymmForm k N dx).map Complex.ofReal =
        (U : Matrix _ _ ℂ) * Matrix.diagonal D * (U : Matrix _ _ ℂ)ᴴ ∧
      ∀ i, (D i).re = 0 := by
  set S := (skewSymmForm k N dx).map Complex.ofReal
  set H := Complex.I • S
  have hH : H.IsHermitian := by
    dsimp only [H, S]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, skewSymmForm_map_conjTranspose,
      smul_neg, RCLike.star_def, Complex.conj_I, neg_smul, neg_neg]
  refine ⟨hH.eigenvectorUnitary, fun i ↦ (-Complex.I) * (hH.eigenvalues i : ℂ), ?_, ?_⟩
  · have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    have hS_eq : S = (-Complex.I) • H := by
      simp [H, smul_smul]
    conv_lhs => rw [hS_eq, hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · intro i
    simp

/-- Remark 2 (L289–302): the complexified DG matrix $A_{\mathbb{C}}$ is diagonalizable over
$\mathbb{C}$ with purely imaginary diagonal entries. -/
theorem dgMatrix_diagonalizable_complex (k N : ℕ) [NeZero N] (dx : ℝ) :
    ∃ (P : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℂ)
      (D : Fin N × Fin (k + 1) → ℂ),
      IsUnit P ∧
      (dgMatrix k N dx).map Complex.ofReal = P * Matrix.diagonal D * P⁻¹ ∧
      ∀ i, (D i).re = 0 := by
  have hM := posDef_globalMassMatrix k N
  obtain ⟨U, D, hS_diag, hD_im⟩ := skewSymmForm_unitary_diagonalizable k N dx
  set R := (CFC.sqrt (globalMassMatrix k N)).map Complex.ofReal
  set Rinv := hM.invSqrt.map Complex.ofReal
  set Umat : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℂ := U.1
  set P := Rinv * Umat
  set Pinv := Umatᴴ * R
  have hRRinv : R * Rinv = 1 := by
    rw [← map_ofReal_mul, hM.sqrt_mul_invSqrt, map_ofReal_one]
  have hRinvR : Rinv * R = 1 := by
    rw [← map_ofReal_mul, hM.invSqrt_mul_sqrt, map_ofReal_one]
  have hUU : Umat * Umatᴴ = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hUstarU : Umatᴴ * Umat = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hPPinv : P * Pinv = 1 := by
    calc (Rinv * Umat) * (Umatᴴ * R)
        = Rinv * (Umat * Umatᴴ) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hRinvR]
  have hPinvP : Pinv * P = 1 := by
    calc (Umatᴴ * R) * (Rinv * Umat)
        = Umatᴴ * (R * Rinv) * Umat := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRRinv, Matrix.mul_one, hUstarU]
  have hP_unit : IsUnit P := isUnit_iff_exists.mpr ⟨Pinv, hPPinv, hPinvP⟩
  have hP_inv : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  refine ⟨P, D, hP_unit, ?_, hD_im⟩
  rw [hP_inv, dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt, map_ofReal_mul, map_ofReal_mul,
    hS_diag]
  simp only [P, Pinv, R, Rinv, Matrix.mul_assoc]

/-- The DG matrix $A$ and its skew-symmetric conjugate $S_A$ share the same characteristic
polynomial. -/
theorem dgMatrix_charpoly_eq_skewSymmForm (k N : ℕ) [NeZero N] (dx : ℝ) :
    (dgMatrix k N dx).charpoly = (skewSymmForm k N dx).charpoly := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt]
  calc (hM.invSqrt * skewSymmForm k N dx * CFC.sqrt (globalMassMatrix k N)).charpoly
      = (CFC.sqrt (globalMassMatrix k N) * (hM.invSqrt * skewSymmForm k N dx)).charpoly :=
        Matrix.charpoly_mul_comm _ _
    _ = ((CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) * skewSymmForm k N dx).charpoly := by
        rw [Matrix.mul_assoc]
    _ = (skewSymmForm k N dx).charpoly := by
        rw [hM.sqrt_mul_invSqrt, Matrix.one_mul]

/-- Remark 2 (L293–294) characteristic polynomial parity:
$P_A(-\lambda) = (-1)^{(k+1)N} P_A(\lambda)$ for every $k, N, \Delta x, \lambda$. -/
theorem dgMatrix_charpoly_neg (k N : ℕ) [NeZero N] (dx lam : ℝ) :
    ((dgMatrix k N dx).charpoly).eval (-lam) =
      (-1 : ℝ) ^ ((k + 1) * N) * ((dgMatrix k N dx).charpoly).eval lam := by
  rw [dgMatrix_charpoly_eq_skewSymmForm, Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hcard : Fintype.card (Fin N × Fin (k + 1)) = (k + 1) * N := by
    simp [mul_comm]
  have hneg : Matrix.scalar (Fin N × Fin (k + 1)) (-lam) - skewSymmForm k N dx =
      -((Matrix.scalar (Fin N × Fin (k + 1)) lam - skewSymmForm k N dx)ᵀ) := by
    ext i j
    have htr := congr_fun (congr_fun (skewSymmForm_transpose k N dx) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at htr
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq]
      linarith
    · simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
      linarith
  rw [hneg, Matrix.det_neg, Matrix.det_transpose, hcard]

/-- Characteristic polynomial parity in the odd-dimension case: $P_A(-\lambda) = -P_A(\lambda)$. -/
theorem dgMatrix_charpoly_neg_odd {k N : ℕ} [NeZero N] (hodd : Odd ((k + 1) * N))
    (dx lam : ℝ) :
    ((dgMatrix k N dx).charpoly).eval (-lam) = -((dgMatrix k N dx).charpoly).eval lam := by
  rw [dgMatrix_charpoly_neg, hodd.neg_one_pow, neg_one_mul]

/-- Characteristic polynomial parity in the even-dimension case: $P_A(-\lambda) = P_A(\lambda)$. -/
theorem dgMatrix_charpoly_neg_even {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N))
    (dx lam : ℝ) :
    ((dgMatrix k N dx).charpoly).eval (-lam) = ((dgMatrix k N dx).charpoly).eval lam := by
  rw [dgMatrix_charpoly_neg, heven.neg_one_pow, one_mul]

/-- Zero is always a root of the characteristic polynomial of $A$: $P_A(0) = 0$. -/
theorem dgMatrix_charpoly_eval_zero (k N : ℕ) [NeZero N] (dx : ℝ) :
    ((dgMatrix k N dx).charpoly).eval 0 = 0 := by
  rw [Matrix.eval_charpoly]
  have hzero : Matrix.scalar (Fin N × Fin (k + 1)) (0 : ℝ) - dgMatrix k N dx =
      -dgMatrix k N dx := by
    simp
  rw [hzero, Matrix.det_neg]
  have hdet0 : (dgMatrix k N dx).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun jm ↦ if jm.2.1 = 0 then 1 else 0, ?_, dgMatrix_mulVec_const k N dx 1⟩
    intro h0
    have := congr_fun h0 (0, 0)
    simp at this
  rw [hdet0, mul_zero]

end

end

end Papers.arxiv_2307_15899

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Striegel, Göran Kauermann, Jonas
   Biehler, "Weighted high dimensional data reduction of finite Element Features -- An
   Application on High Pressure of an Abdominal Aortic Aneurysm", arXiv:2305.03732,
   https://arxiv.org/abs/2305.03732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03732.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Markov Random Field Precision Matrix and Regularization

Formalization of the graph-Laplacian GMRF precision matrix $\bm{Q}$, its diagonal regularization
$\tilde{\bm{Q}} = \bm{Q} + \epsilon \bm{I}$, the regularized covariance matrix
$\bm{\Sigma} = \tilde{\bm{Q}}^{-1}$ (Section 4.1 and Appendix of `arXiv:2305.03732v1`), and the
Cholesky Frobenius norm trace identity
$\mathrm{tr}(\bm{W}\bm{\Sigma}) = \Vert \bm{W}^{1/2} \bm{C}^{-T} \Vert_F^2$.

## Main declarations

- `Papers.arxiv_2305_03732.gmrfPrecisionMatrix_posSemidef` and
  `Papers.arxiv_2305_03732.gmrfPrecisionMatrix_not_isUnit`: $\bm{Q}$ is symmetric positive
  semidefinite with $\bm{Q}\mathbf{1} = \mathbf{0}$, hence singular on nonempty grids.
- `Papers.arxiv_2305_03732.regPrecisionMatrix_posDef` and
  `Papers.arxiv_2305_03732.gmrfCovarianceMatrix_posDef`: regularized precision
  $\tilde{\bm{Q}} = \bm{Q} + \epsilon \bm{I}$ and covariance $\bm{\Sigma} = \tilde{\bm{Q}}^{-1}$
  are symmetric positive definite for every $\epsilon > 0$.
- `Papers.arxiv_2305_03732.trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_invTranspose` and
  `Papers.arxiv_2305_03732.trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_inv`: Cholesky trace
  identities for lower ($\tilde{\bm{Q}} = \bm{C}\bm{C}^T$) and upper
  ($\tilde{\bm{Q}} = \bm{C}^T\bm{C}$) conventions.
- `Papers.arxiv_2305_03732.exists_lowerCholesky_frobeniusSq_inv_ne_trace`: `Fin 2` witness
  showing lower Cholesky requires $\bm{C}^{-T}$ rather than $\bm{C}^{-1}$.

## Source correspondence

- `paper_arxiv.tex`: Section 4.1 ("Basis Definition", lines 436–443) and Appendix
  ("Miscellaneous Numerics", lines 920–930).
- `simulation_study.tex`: "Error Rate Numerics" (equation (2)).

## Formalization notes

- In `simulation_study.tex` ("Error Rate Numerics", equation (2)), the derivation states
  $\mathrm{tr}(\bm{W}\bm{\Sigma}) = \Vert \bm{W}^{1/2}\bm{C}^{-1} \Vert_F^2$ for a lower Cholesky
  factor $\bm{C}$ ($\tilde{\bm{Q}} = \bm{C}\bm{C}^T$). Because
  $\tilde{\bm{Q}}^{-1} = \bm{C}^{-T}\bm{C}^{-1}$, the lower-Cholesky identity uses $\bm{C}^{-T}$
  (`trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_invTranspose`) rather than $\bm{C}^{-1}$
  (refuted on `Fin 2` by `exists_lowerCholesky_frobeniusSq_inv_ne_trace`, while $\bm{C}^{-1}$ holds
  under the upper-Cholesky convention $\tilde{\bm{Q}} = \bm{C}^T\bm{C}$ in
  `trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_inv`). See
  `Papers/arxiv_2305_03732/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2305_03732

open Finset Matrix SimpleGraph

section GMRFPrecision

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Diagonal entries of `Q` equal the vertex neighborhood sizes `|ne(s_i)|`. -/
@[simp, grind =]
theorem gmrfPrecisionMatrix_diag (i : V) :
    gmrfPrecisionMatrix G i i = (G.degree i : ℝ) := by
  rw [gmrfPrecisionMatrix_def]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

/-- Off-diagonal entries of `Q` for adjacent vertices equal `-1`. -/
theorem gmrfPrecisionMatrix_adj {i j : V} (hij : G.Adj i j) :
    gmrfPrecisionMatrix G i j = -1 := by
  have hne : i ≠ j := G.ne_of_adj hij
  rw [gmrfPrecisionMatrix_def]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hne, hij]

/-- Off-diagonal entries of `Q` for non-adjacent distinct vertices equal `0`. -/
theorem gmrfPrecisionMatrix_not_adj {i j : V} (hne : i ≠ j) (hnadj : ¬G.Adj i j) :
    gmrfPrecisionMatrix G i j = 0 := by
  rw [gmrfPrecisionMatrix_def]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hne, hnadj]

/-- The intrinsic GMRF precision matrix `Q` is symmetric. -/
theorem gmrfPrecisionMatrix_isSymm :
    (gmrfPrecisionMatrix G).IsSymm := by
  rw [gmrfPrecisionMatrix_def]
  exact G.isSymm_lapMatrix ℝ

/-- The intrinsic GMRF precision matrix `Q` is positive semidefinite. -/
theorem gmrfPrecisionMatrix_posSemidef :
    (gmrfPrecisionMatrix G).PosSemidef := by
  rw [gmrfPrecisionMatrix_def]
  exact G.posSemidef_lapMatrix ℝ

/-- The all-ones constant vector `1` lies in the kernel of `Q` (eigenvalue `0`). -/
@[simp]
theorem gmrfPrecisionMatrix_mulVec_one :
    gmrfPrecisionMatrix G *ᵥ 1 = 0 := by
  rw [gmrfPrecisionMatrix_def]
  exact G.lapMatrix_mulVec_one_eq_zero ℝ

/-- On any nonempty vertex set, the unregularized GMRF precision matrix `Q` is not invertible. -/
theorem gmrfPrecisionMatrix_not_isUnit [Nonempty V] :
    ¬IsUnit (gmrfPrecisionMatrix G) := by
  rw [gmrfPrecisionMatrix_def]
  exact G.not_isUnit_lapMatrix ℝ

/-- Quadratic form expansion `bᵀ Q b = (1/2) ∑_{i ~ j} (b_i - b_j)²`. -/
theorem gmrfPrecisionMatrix_quadForm (b : V → ℝ) :
    b ⬝ᵥ (gmrfPrecisionMatrix G *ᵥ b) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (b i - b j) ^ 2 else 0) / 2 := by
  rw [gmrfPrecisionMatrix_def]
  simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ b

/-- The regularized precision matrix `Q̃ = Q + ε • I` is symmetric. -/
theorem regPrecisionMatrix_isSymm (ε : ℝ) :
    (regPrecisionMatrix G ε).IsSymm := by
  rw [regPrecisionMatrix_def]
  exact (gmrfPrecisionMatrix_isSymm G).add ((Matrix.isSymm_one).smul ε)

/-- Quadratic form expansion `bᵀ Q̃ b = bᵀ Q b + ε (b ⬝ᵥ b)`. -/
theorem regPrecisionMatrix_quadForm (ε : ℝ) (b : V → ℝ) :
    b ⬝ᵥ (regPrecisionMatrix G ε *ᵥ b) =
      b ⬝ᵥ (gmrfPrecisionMatrix G *ᵥ b) + ε * (b ⬝ᵥ b) := by
  rw [regPrecisionMatrix_def]
  simp [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- For every `ε > 0`, the regularized precision matrix `Q̃ = Q + ε • I` is strictly
positive definite. -/
theorem regPrecisionMatrix_posDef {ε : ℝ} (hε : 0 < ε) :
    (regPrecisionMatrix G ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simpa using regPrecisionMatrix_isSymm G ε) ?_
  intro b hb
  rw [star_trivial, regPrecisionMatrix_quadForm]
  have h1 : 0 ≤ b ⬝ᵥ (gmrfPrecisionMatrix G *ᵥ b) := by
    simpa using (gmrfPrecisionMatrix_posSemidef G).dotProduct_mulVec_nonneg b
  have h2 : 0 < b ⬝ᵥ b := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have hsq : 0 < b i * b i := mul_self_pos.mpr hi
    have hle : b i * b i ≤ ∑ j : V, b j * b j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (b j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hsq hle
  nlinarith

/-- For every `ε > 0`, the regularized precision matrix `Q̃ = Q + ε • I` is invertible. -/
theorem regPrecisionMatrix_isUnit {ε : ℝ} (hε : 0 < ε) :
    IsUnit (regPrecisionMatrix G ε) :=
  (regPrecisionMatrix_posDef G hε).isUnit

/-- For every `ε > 0`, the GMRF covariance matrix `Σ = Q̃⁻¹` is positive definite. -/
theorem gmrfCovarianceMatrix_posDef {ε : ℝ} (hε : 0 < ε) :
    (gmrfCovarianceMatrix G ε).PosDef := by
  rw [gmrfCovarianceMatrix_def]
  exact (regPrecisionMatrix_posDef G hε).inv

/-- For every `ε > 0`, the GMRF covariance matrix `Σ = Q̃⁻¹` is symmetric. -/
theorem gmrfCovarianceMatrix_isSymm {ε : ℝ} (hε : 0 < ε) :
    (gmrfCovarianceMatrix G ε).IsSymm :=
  (gmrfCovarianceMatrix_posDef G hε).isHermitian

/-- Right inverse identity `(Q + ε • I) * Σ = I` for `ε > 0`. -/
theorem regPrecisionMatrix_mul_gmrfCovarianceMatrix {ε : ℝ} (hε : 0 < ε) :
    regPrecisionMatrix G ε * gmrfCovarianceMatrix G ε = 1 := by
  rw [gmrfCovarianceMatrix_def]
  exact Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (regPrecisionMatrix_posDef G hε).det_pos.ne')

/-- Left inverse identity `Σ * (Q + ε • I) = I` for `ε > 0`. -/
theorem gmrfCovarianceMatrix_mul_regPrecisionMatrix {ε : ℝ} (hε : 0 < ε) :
    gmrfCovarianceMatrix G ε * regPrecisionMatrix G ε = 1 := by
  rw [gmrfCovarianceMatrix_def]
  exact Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ (regPrecisionMatrix_posDef G hε).det_pos.ne')

end GMRFPrecision

section CholeskyTraceIdentity

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- For non-negative weights `w`, `W^{1/2} * W^{1/2} = diagonal w`. -/
theorem sqrtWeightDiagonal_mul_self {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    sqrtWeightDiagonal w * sqrtWeightDiagonal w = Matrix.diagonal w := by
  rw [sqrtWeightDiagonal_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_self_sqrt (hw i)]
  · simp [hij]

/-- Cyclic trace symmetry `tr(diagonal w * S) = tr(W^{1/2} * S * W^{1/2})` for `w ≥ 0`. -/
theorem trace_diagonal_mul_eq_trace_sqrt_conj {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : Matrix V V ℝ) :
    (Matrix.diagonal w * S).trace =
      (sqrtWeightDiagonal w * S * sqrtWeightDiagonal w).trace := by
  calc (Matrix.diagonal w * S).trace
    _ = ((sqrtWeightDiagonal w * sqrtWeightDiagonal w) * S).trace := by
      rw [sqrtWeightDiagonal_mul_self hw]
    _ = (sqrtWeightDiagonal w * (sqrtWeightDiagonal w * S)).trace := by
      rw [Matrix.mul_assoc]
    _ = (sqrtWeightDiagonal w * S * sqrtWeightDiagonal w).trace := by
      rw [Matrix.trace_mul_comm (sqrtWeightDiagonal w) (sqrtWeightDiagonal w * S),
        Matrix.mul_assoc]

/-- Cholesky Frobenius-norm trace identity: if `Q̃ = C * Cᵀ` with `IsUnit C`, `S = Q̃⁻¹`, and
`0 ≤ w`, then `tr(diagonal w * S) = ∑ i, ∑ j, ((W^{1/2} * Cᵀ⁻¹) i j)^2`. -/
theorem trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_invTranspose
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {Qtilde S C : Matrix V V ℝ}
    (hchol : Qtilde = C * Cᵀ) (hC : IsUnit C) (hS : S = Qtilde⁻¹) :
    (Matrix.diagonal w * S).trace =
      ∑ i : V, ∑ j : V, ((sqrtWeightDiagonal w * Cᵀ⁻¹) i j) ^ 2 := by
  obtain ⟨u, rfl⟩ := hC
  have hC_det : IsUnit (u : Matrix V V ℝ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact u.isUnit
  have hCt_det : IsUnit (u : Matrix V V ℝ)ᵀ.det := by
    simpa [Matrix.det_transpose] using hC_det
  have hS_eq : S = (u : Matrix V V ℝ)ᵀ⁻¹ * (u : Matrix V V ℝ)⁻¹ := by
    have hprod : ((u : Matrix V V ℝ)ᵀ⁻¹ * (u : Matrix V V ℝ)⁻¹) *
        ((u : Matrix V V ℝ) * (u : Matrix V V ℝ)ᵀ) = 1 := by
      calc ((u : Matrix V V ℝ)ᵀ⁻¹ * (u : Matrix V V ℝ)⁻¹) *
            ((u : Matrix V V ℝ) * (u : Matrix V V ℝ)ᵀ)
        _ = (u : Matrix V V ℝ)ᵀ⁻¹ *
              (((u : Matrix V V ℝ)⁻¹ * (u : Matrix V V ℝ)) * (u : Matrix V V ℝ)ᵀ) := by
          simp only [Matrix.mul_assoc]
        _ = (u : Matrix V V ℝ)ᵀ⁻¹ * (u : Matrix V V ℝ)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hC_det, Matrix.one_mul]
        _ = 1 := Matrix.nonsing_inv_mul _ hCt_det
    rw [hS, hchol]
    exact Matrix.inv_eq_left_inv hprod
  have hCt_inv : (u : Matrix V V ℝ)ᵀ⁻¹ᵀ = (u : Matrix V V ℝ)⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hdiag_t : (sqrtWeightDiagonal w)ᵀ = sqrtWeightDiagonal w := by
    rw [sqrtWeightDiagonal_def]
    exact Matrix.isSymm_diagonal _
  have hM_eq : sqrtWeightDiagonal w * S * sqrtWeightDiagonal w =
      (sqrtWeightDiagonal w * (u : Matrix V V ℝ)ᵀ⁻¹) *
        (sqrtWeightDiagonal w * (u : Matrix V V ℝ)ᵀ⁻¹)ᵀ := by
    rw [hS_eq, Matrix.transpose_mul, hdiag_t, hCt_inv]
    simp only [Matrix.mul_assoc]
  rw [trace_diagonal_mul_eq_trace_sqrt_conj hw S, hM_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Upper-Cholesky Frobenius-norm trace identity: if `Q̃ = Cᵀ * C` with `IsUnit C`, `S = Q̃⁻¹`, and
`0 ≤ w`, then `tr(diagonal w * S) = ∑ i, ∑ j, ((W^{1/2} * C⁻¹) i j)^2`. -/
theorem trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_inv
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {Qtilde S C : Matrix V V ℝ}
    (hchol : Qtilde = Cᵀ * C) (hC : IsUnit C) (hS : S = Qtilde⁻¹) :
    (Matrix.diagonal w * S).trace =
      ∑ i : V, ∑ j : V, ((sqrtWeightDiagonal w * C⁻¹) i j) ^ 2 := by
  have hCt : IsUnit Cᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hC ⊢
    simpa [Matrix.det_transpose] using hC
  have h := trace_diagonal_mul_eq_frobeniusSq_sqrtWeight_mul_invTranspose hw
    (C := Cᵀ) (by simpa [Matrix.transpose_transpose] using hchol) hCt hS
  simpa [Matrix.transpose_transpose] using h

/-- Concrete `Fin 2` witness showing that for a genuine lower Cholesky factor `C` (lower-triangular
with strictly positive diagonal, `Q̃ = C * Cᵀ`, `IsUnit C`, `S = Q̃⁻¹`) and probability-normalized
weights `w ≥ 0`, `∑ i, w i = 1`, using `C⁻¹` instead of `Cᵀ⁻¹` fails the trace identity
(`tr(diagonal w * S) = 2 ≠ 1`). -/
theorem exists_lowerCholesky_frobeniusSq_inv_ne_trace :
    ∃ (C Qtilde S : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 2, w i = 1) ∧
        (∀ i j : Fin 2, i < j → C i j = 0) ∧ (∀ i : Fin 2, 0 < C i i) ∧
        Qtilde = C * Cᵀ ∧ IsUnit C ∧ S = Qtilde⁻¹ ∧
        (Matrix.diagonal w * S).trace ≠
          ∑ i : Fin 2, ∑ j : Fin 2, ((sqrtWeightDiagonal w * C⁻¹) i j) ^ 2 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
  let Cinv : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-1, 1]]
  let Qmat : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 2]]
  let Smat : Matrix (Fin 2) (Fin 2) ℝ := ![![2, -1], ![-1, 1]]
  let w : Fin 2 → ℝ := ![1, 0]
  let Qtilde : Matrix (Fin 2) (Fin 2) ℝ := C * Cᵀ
  let S : Matrix (Fin 2) (Fin 2) ℝ := Qtilde⁻¹
  refine ⟨C, Qtilde, S, w, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨by simp [w], by simp [w]⟩
  · simp [w, Fin.sum_univ_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [C]
  · exact Fin.forall_fin_two.mpr ⟨by simp [C], by simp [C]⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : C.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [C]
    rw [hdet]
    exact isUnit_one
  · have hCinv : C⁻¹ = Cinv := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Cinv, C]
    have hQ : Qtilde = Qmat := by
      ext i j
      rw [show Qtilde = C * Cᵀ from rfl, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [Qmat, C]; ring
    have hS_eq : S = Smat := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hQ]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Smat, Qmat] <;> ring
    have htr : (Matrix.diagonal w * S).trace = 2 := by
      rw [hS_eq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [w, Smat]
    have hfrob :
        ∑ i : Fin 2, ∑ j : Fin 2, ((sqrtWeightDiagonal w * C⁻¹) i j) ^ 2 = 1 := by
      rw [sqrtWeightDiagonal_def, hCinv]
      simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]
      simp [w, Cinv]
    rw [htr, hfrob]
    exact ne_of_gt (one_lt_two (α := ℝ))

end CholeskyTraceIdentity

end Papers.arxiv_2305_03732

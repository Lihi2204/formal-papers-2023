module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import Papers.arxiv_2301_12965.Representations
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Objectives, Surrogates, Hessians, and Alternating Minimization Sequences

Norms, singular values, row-space projectors, QMF / RQMF / kernel-RQMF losses, quadratic
projection surrogates and Hessians, alternating minimization sequences, whitening operators, and
regularization sensitivity for Zhai, Chen, and Sun, *Quadratic Matrix Factorization with
Applications to Manifold Learning* (`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `frobNormSq`, `vecL2NormSq`, `vecL2Norm`, `vecL1Norm`: squared Frobenius norm, squared and
  unsquared Euclidean norms, and vector `ℓ_1` norm.
* `singularValue`, `minSingularValue`, `tensorSliceMaxSV`, `rowSpaceProj`: 1-based singular
  values `σ_i(M)`, smallest singular value `σ_min(M)`, maximum slice top singular value
  `b = max_k σ_1(B_k)`, and row-space orthogonal projector `P_M = Mᵀ (M Mᵀ)^† M`.
* `qmfBestR`, `rqmfBestR`, `qmfLoss`, `rqmfLoss`, `krqmfLoss`, `IsFeasiblePhi`,
  `IsLinearFactor`: closed-form updates, unregularized / regularized / kernel-weighted losses,
  Stiefel-centered feasible set `G`, and linear factorization subspace `Ω`.
* `projObj`, `surrogateObj`, `gammaMat`, `zetaVec`, `hessOffDiag`, `hessSurrogate`,
  `IsAltMinSeq`: quadratic projection objective `h(τ)`, symmetric surrogate `g(τ, η)`, Hessian
  blocks `Γ_η`, `H_{η, τ}`, `H_g(τ, η)`, and alternating minimization iterates.
* `centerMat`, `whitenMat`, `IsQMFAlgSeq`, `IsRQMFAlgSeq`, `sensitivity`: centering projector
  `H_m`, whitening factor `Z_t`, QMF / RQMF alternating minimization sequences, and sensitivity
  function `s(λ) = ‖R̃(λ) J‖_F^2`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:notation}`, equations `\eqref{equ:9}`,
  `\eqref{equ:13}`, `\eqref{equ:16}`, `\eqref{equ:18}`, `\eqref{equ:19}`, `\eqref{h}`,
  `\eqref{equ:21}`, `\eqref{equ:25}`, `\eqref{equ:26}`, `\eqref{equ:32}`, `\eqref{equ:39}`,
  `\eqref{equ:41}`, `\eqref{equ:62}`, Algorithms `\ref{alg:1}` and `\ref{alg:2}`, and
  Section `\ref{sec:3.1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix

/-! ### 1. Norms, Singular Values, and Row-Space Projector -/

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j) ^ 2`. -/
def frobNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (M i j) ^ 2

/-- Definitional expansion of `frobNormSq`. -/
theorem frobNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobNormSq M = ∑ i : ι, ∑ j : κ, (M i j) ^ 2 := by rfl

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobNormSq (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobNormSq]

@[simp]
theorem frobNormSq_neg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobNormSq (-M) = frobNormSq M := by
  simp [frobNormSq]

@[simp]
theorem frobNormSq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobNormSq Mᵀ = frobNormSq M := by
  rw [frobNormSq, frobNormSq, Finset.sum_comm]
  rfl

@[simp]
theorem frobNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [frobNormSq_def] at h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (M i j)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    exact frobNormSq_zero

/-- Strict positivity of `frobNormSq` for nonzero matrices. -/
theorem frobNormSq_pos_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    0 < frobNormSq M ↔ M ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  · intro h
    exact lt_of_le_of_ne (frobNormSq_nonneg M)
      (Ne.symm ((not_congr (frobNormSq_eq_zero_iff M)).mpr h))

/-- Continuity of `frobNormSq`. -/
theorem continuous_frobNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (frobNormSq : Matrix ι κ ℝ → ℝ) := by
  have h : (frobNormSq : Matrix ι κ ℝ → ℝ) = fun M ↦ ∑ i : ι, ∑ j : κ, (M i j) ^ 2 := by
    ext M; rfl
  rw [h]; fun_prop

section FrobNorm

open scoped Matrix.Norms.Frobenius

/-- Identification of `frobNormSq M` with `‖M‖ ^ 2` under the Frobenius norm. -/
theorem frobNormSq_eq_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    frobNormSq M = ‖M‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [frobNormSq]

end FrobNorm

/-- Trace formula `frobNormSq M = (M * Mᵀ).trace`. -/
theorem frobNormSq_eq_trace_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : frobNormSq M = (M * Mᵀ).trace := by
  simp only [frobNormSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

/-- Trace formula `frobNormSq M = (Mᵀ * M).trace`. -/
theorem frobNormSq_eq_trace_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : frobNormSq M = (Mᵀ * M).trace := by
  rw [← frobNormSq_transpose, frobNormSq_eq_trace_mul_transpose, transpose_transpose]

/-- Each tensor slice `B_k` satisfies `‖B_k‖_F^2 ≤ ‖Q_{k·}‖_2^2`. -/
theorem frobNormSq_slice_le_rowL2Norm_sq {D d : ℕ}
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) (k : Fin D) :
    frobNormSq (quadMatToTensor Q k) ≤ (Q.rowL2Norm k) ^ 2 := by
  rw [frobNormSq, Matrix.rowL2Norm_sq]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, (quadMatToTensor Q k i j) ^ 2) =
      ∑ ij : QuadIdx d,
        if ij.1.1 = ij.1.2 then (Q k ij) ^ 2 else (1 / 2 : ℝ) * (Q k ij) ^ 2 := by
    rw [← sum_quadIdx_eq_sum_pairs (fun i j ↦ (quadMatToTensor Q k i j) ^ 2)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rcases ij with ⟨⟨i, j⟩, hij⟩
    by_cases h1 : i = j
    · subst h1; simp [quadMatToTensor_apply_diag]
    · have hlt : i < j := lt_of_le_of_ne hij h1
      simp only [h1, ite_false]
      rw [quadMatToTensor_apply_lt Q k hlt, quadMatToTensor_apply_gt Q k hlt]
      ring
  rw [h1]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  split_ifs
  · exact le_rfl
  · nlinarith [sq_nonneg (Q k ij)]

/-- Squared Euclidean norm `∑ i, (v i) ^ 2` of a finite vector. -/
def vecL2NormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i) ^ 2

/-- Definitional expansion of `vecL2NormSq`. -/
theorem vecL2NormSq_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2NormSq v = ∑ i : ι, (v i) ^ 2 := by rfl

/-- Dot-product characterization `vecL2NormSq v = v ⬝ᵥ v`. -/
theorem vecL2NormSq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2NormSq v = v ⬝ᵥ v := by
  simp [vecL2NormSq, dotProduct, sq]

/-- Nonnegativity of `vecL2NormSq`. -/
theorem vecL2NormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecL2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem vecL2NormSq_zero {ι : Type*} [Fintype ι] : vecL2NormSq (0 : ι → ℝ) = 0 := by
  simp [vecL2NormSq]

@[simp]
theorem vecL2NormSq_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2NormSq (-v) = vecL2NormSq v := by
  simp [vecL2NormSq]

@[simp]
theorem vecL2NormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2NormSq v = 0 ↔ v = 0 := by
  rw [vecL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- EuclideanSpace norm bridge `vecL2NormSq v = ‖WithLp.toLp 2 v‖ ^ 2`. -/
theorem vecL2NormSq_eq_euclidean_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2NormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecL2NormSq]

/-- Euclidean `ℓ_2` norm `√(∑ i, (v i) ^ 2)` of a finite vector. -/
def vecL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (vecL2NormSq v)

/-- Definitional expansion of `vecL2Norm`. -/
theorem vecL2Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Norm v = Real.sqrt (vecL2NormSq v) := by rfl

/-- Nonnegativity of `vecL2Norm`. -/
theorem vecL2Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecL2Norm v :=
  Real.sqrt_nonneg _

@[simp]
theorem vecL2Norm_zero {ι : Type*} [Fintype ι] : vecL2Norm (0 : ι → ℝ) = 0 := by
  simp [vecL2Norm]

@[simp]
theorem vecL2Norm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecL2Norm (-v) = vecL2Norm v := by
  simp [vecL2Norm]

@[simp]
theorem sq_vecL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Norm v ^ 2 = vecL2NormSq v :=
  Real.sq_sqrt (vecL2NormSq_nonneg v)

/-- EuclideanSpace norm identification `vecL2Norm v = ‖WithLp.toLp 2 v‖`. -/
theorem vecL2Norm_eq_euclidean_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [vecL2Norm_def, vecL2NormSq_eq_euclidean_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- `ℓ_1` norm `∑ i, |v i|` of a finite vector. -/
def vecL1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, |v i|

/-- Definitional expansion of `vecL1Norm`. -/
theorem vecL1Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL1Norm v = ∑ i : ι, |v i| := by rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem vecL1Norm_zero {ι : Type*} [Fintype ι] : vecL1Norm (0 : ι → ℝ) = 0 := by
  simp [vecL1Norm]

@[simp]
theorem vecL1Norm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecL1Norm (-v) = vecL1Norm v := by
  simp [vecL1Norm]

/-- Triangle inequality for `vecL1Norm`. -/
theorem vecL1Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Homogeneity of `vecL1Norm`. -/
theorem vecL1Norm_smul {ι : Type*} [Fintype ι] (a : ℝ) (v : ι → ℝ) :
    vecL1Norm (a • v) = |a| * vecL1Norm v := by
  simp [vecL1Norm_def, abs_mul, Finset.mul_sum]

/-- The `i`-th singular value (1-based: `i = 1` is `σ_1`, `i = d` is `σ_d`) of `M`. -/
def singularValue {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues (i - 1)

/-- Definitional expansion of `singularValue`. -/
theorem singularValue_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (i : ℕ) :
    singularValue M i = (Matrix.toEuclideanLin M).singularValues (i - 1) := by rfl

/-- Nonnegativity of `singularValue`. -/
theorem singularValue_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (i : ℕ) : 0 ≤ singularValue M i :=
  LinearMap.singularValues_nonneg _ _

/-- The smallest singular value `σ_min(M) = σ_{min(|ι|, |κ|)}(M)` of `M`. -/
def minSingularValue {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues (min (Fintype.card ι) (Fintype.card κ) - 1)

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) :
    minSingularValue M =
      (Matrix.toEuclideanLin M).singularValues (min (Fintype.card ι) (Fintype.card κ) - 1) := by rfl

/-- Nonnegativity of `minSingularValue`. -/
theorem minSingularValue_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : 0 ≤ minSingularValue M :=
  LinearMap.singularValues_nonneg _ _

/-- Maximum top singular value `b = max_k σ_1(B_k)` across slices of `B`. -/
def tensorSliceMaxSV {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if h : 0 < D then
    (Finset.univ : Finset (Fin D)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      fun k ↦ singularValue (B k) 1
  else 0

/-- Definitional expansion of `tensorSliceMaxSV`. -/
theorem tensorSliceMaxSV_def {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    tensorSliceMaxSV B =
      if h : 0 < D then
        (Finset.univ : Finset (Fin D)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          fun k ↦ singularValue (B k) 1
      else 0 := by rfl

/-- Nonnegativity of `tensorSliceMaxSV`. -/
theorem tensorSliceMaxSV_nonneg {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ tensorSliceMaxSV B := by
  rw [tensorSliceMaxSV_def]
  split_ifs with h
  · exact le_trans (singularValue_nonneg (B ⟨0, h⟩) 1)
      (Finset.le_sup' (fun k : Fin D ↦ singularValue (B k) 1) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every slice top singular value is bounded by `tensorSliceMaxSV B`. -/
theorem singularValue_slice_le_tensorSliceMaxSV {D d : ℕ}
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (k : Fin D) :
    singularValue (B k) 1 ≤ tensorSliceMaxSV B := by
  have hD : 0 < D := Fin.pos k
  simp only [tensorSliceMaxSV_def, hD, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin D ↦ singularValue (B j) 1) (Finset.mem_univ k)

/-- Row-space orthogonal projector `P_M = Mᵀ (M Mᵀ)^† M`. -/
def rowSpaceProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Mᵀ * (M * Mᵀ).covariancePseudoInverse * M

/-- Definitional expansion of `rowSpaceProj`. -/
theorem rowSpaceProj_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    rowSpaceProj M = Mᵀ * (M * Mᵀ).covariancePseudoInverse * M := by rfl

/-! ### 2. QMF, RQMF, and Kernel-RQMF Objectives and Feasible Sets -/

/-- Closed-form QMF update `R̃ = X T(Φ)ᵀ (T(Φ) T(Φ)ᵀ)^†`. -/
def qmfBestR {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin D) (FeatureIdx d) ℝ :=
  X * (liftT Φ)ᵀ * (liftT Φ * (liftT Φ)ᵀ).covariancePseudoInverse

/-- Definitional expansion of `qmfBestR`. -/
theorem qmfBestR_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfBestR X Φ = X * (liftT Φ)ᵀ * (liftT Φ * (liftT Φ)ᵀ).covariancePseudoInverse := by rfl

/-- Closed-form RQMF update `R̃(λ) = X T(Φ)ᵀ (T(Φ) T(Φ)ᵀ + λ J Jᵀ)⁻¹`. -/
def rqmfBestR {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin D) (FeatureIdx d) ℝ :=
  X * (liftT Φ)ᵀ * (liftT Φ * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ))⁻¹

/-- Definitional expansion of `rqmfBestR`. -/
theorem rqmfBestR_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    rqmfBestR X lam Φ =
      X * (liftT Φ)ᵀ * (liftT Φ * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ))⁻¹ := by rfl

/-- Unregularized QMF loss `ℓ(R, Φ) = ‖X - R T(Φ)‖_F^2`. -/
def qmfLoss {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  frobNormSq (X - R * liftT Φ)

/-- Definitional expansion of `qmfLoss`. -/
theorem qmfLoss_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X R Φ = frobNormSq (X - R * liftT Φ) := by rfl

/-- Nonnegativity of `qmfLoss`. -/
theorem qmfLoss_nonneg {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    0 ≤ qmfLoss X R Φ :=
  frobNormSq_nonneg _

/-- Continuity of `qmfLoss` in `(R, Φ)`. -/
theorem continuous_qmfLoss {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) :
    Continuous (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
      qmfLoss X p.1 p.2) := by
  have hsub : Continuous (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
      X - p.1 * liftT p.2) :=
    continuous_const.sub (continuous_fst.matrix_mul ((continuous_liftT d m).comp continuous_snd))
  have h : (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
      qmfLoss X p.1 p.2) = fun p ↦ frobNormSq (X - p.1 * liftT p.2) := by
    ext p; exact qmfLoss_def X p.1 p.2
  rw [h]
  exact continuous_frobNormSq.comp hsub

/-- Regularized QMF loss `ℓ_λ(R, Φ) = ‖X - R T(Φ)‖_F^2 + λ ‖R J‖_F^2`. -/
def rqmfLoss {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  qmfLoss X R Φ + lam * frobNormSq (R * regJ d)

/-- Definitional expansion of `rqmfLoss`. -/
theorem rqmfLoss_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    rqmfLoss X lam R Φ = qmfLoss X R Φ + lam * frobNormSq (R * regJ d) := by rfl

/-- Kernel-weighted RQMF loss
`ℓ_{λ, y, h}(R, Φ) = ‖(X - R T(Φ)) W^{1/2}‖_F^2 + λ ‖R J‖_F^2`,
where `w i = K_h(x_i, y) ≥ 0` are the kernel weights. -/
def krqmfLoss {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  frobNormSq ((X - R * liftT Φ) * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) +
    lam * frobNormSq (R * regJ d)

/-- Definitional expansion of `krqmfLoss`. -/
theorem krqmfLoss_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    krqmfLoss X w lam R Φ =
      frobNormSq ((X - R * liftT Φ) * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) +
        lam * frobNormSq (R * regJ d) := by rfl

/-- Feasible set `G = {Φ ∈ ℝ^{d × m} | Φ Φᵀ = I_d, Φ 1_m = 0}`. -/
def IsFeasiblePhi {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  Φ * Φᵀ = 1 ∧ Φ *ᵥ (fun _ ↦ 1) = 0

/-- Definitional expansion of `IsFeasiblePhi`. -/
theorem isFeasiblePhi_def {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) :
    IsFeasiblePhi Φ ↔ Φ * Φᵀ = 1 ∧ Φ *ᵥ (fun _ ↦ 1) = 0 := by rfl

/-- Characterization of `IsFeasiblePhi`. -/
@[simp]
theorem isFeasiblePhi_iff {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) :
    IsFeasiblePhi Φ ↔ Φ * Φᵀ = 1 ∧ Φ *ᵥ (fun _ ↦ 1) = 0 := by rfl

/-- Linear matrix factorization subspace `Ω = {R | R = [c, A, Q], Q = 0}`. -/
def IsLinearFactor {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) : Prop :=
  unpackQ R = 0

/-- Definitional expansion of `IsLinearFactor`. -/
theorem isLinearFactor_def {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    IsLinearFactor R ↔ unpackQ R = 0 := by rfl

/-- Characterization of `IsLinearFactor`. -/
@[simp]
theorem isLinearFactor_iff {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    IsLinearFactor R ↔ unpackQ R = 0 := by rfl

/-- Equivalence `R ∈ Ω ↔ R * regJ d = 0`. -/
theorem isLinearFactor_iff_mul_regJ {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    IsLinearFactor R ↔ R * regJ d = 0 := by
  rw [isLinearFactor_iff, mul_regJ_eq_unpackQ]

/-! ### 3. Quadratic Projection Surrogate, Hessian, and Algorithms -/

/-- Quadratic projection objective `h(τ) = ‖x - c - A τ - B(τ, τ)‖_2^2`. -/
def projObj {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) : ℝ :=
  vecL2NormSq (x - c - A *ᵥ tau - tensorEval B tau tau)

/-- Definitional expansion of `projObj`. -/
theorem projObj_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) :
    projObj x c A B tau = vecL2NormSq (x - c - A *ᵥ tau - tensorEval B tau tau) := by rfl

/-- Nonnegativity of `projObj`. -/
theorem projObj_nonneg {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) :
    0 ≤ projObj x c A B tau :=
  vecL2NormSq_nonneg _

/-- Quadratic projection surrogate `g(τ, η) = 1/2 ‖x - c - A τ - B(τ, η)‖_2^2 +
1/2 ‖x - c - A η - B(τ, η)‖_2^2`. -/
def surrogateObj {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ tau - tensorEval B tau eta) +
    (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ eta - tensorEval B tau eta)

/-- Definitional expansion of `surrogateObj`. -/
theorem surrogateObj_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    surrogateObj x c A B tau eta =
      (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ tau - tensorEval B tau eta) +
        (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ eta - tensorEval B tau eta) := by rfl

/-- Nonnegativity of `surrogateObj`. -/
theorem surrogateObj_nonneg {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    0 ≤ surrogateObj x c A B tau eta := by
  rw [surrogateObj_def]
  linarith [vecL2NormSq_nonneg (x - c - A *ᵥ tau - tensorEval B tau eta),
    vecL2NormSq_nonneg (x - c - A *ᵥ eta - tensorEval B tau eta)]

@[simp]
theorem surrogateObj_diag {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) :
    surrogateObj x c A B tau tau = projObj x c A B tau := by
  simp only [surrogateObj_def, projObj_def]; ring

/-- Symmetry `g(τ, η) = g(η, τ)` of the surrogate objective for symmetric `B`. -/
theorem surrogateObj_symm {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    surrogateObj x c A B tau eta = surrogateObj x c A B eta tau := by
  simp only [surrogateObj_def, tensorEval_symm hB tau eta]; ring

/-- Matrix `Γ_η = (A + B_η)ᵀ (A + B_η) + B_ηᵀ B_η`. -/
def gammaMat {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (A + tensorAction B eta)ᵀ * (A + tensorAction B eta) +
    (tensorAction B eta)ᵀ * tensorAction B eta

/-- Definitional expansion of `gammaMat`. -/
theorem gammaMat_def {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ) :
    gammaMat A B eta = (A + tensorAction B eta)ᵀ * (A + tensorAction B eta) +
      (tensorAction B eta)ᵀ * tensorAction B eta := by rfl

/-- Symmetry of `gammaMat A B eta`. -/
theorem isSymm_gammaMat {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ) :
    (gammaMat A B eta).IsSymm := by
  rw [gammaMat_def, IsSymm, transpose_add, transpose_mul, transpose_transpose,
    transpose_mul, transpose_transpose]

/-- Vector `ζ_η = (A + B_η)ᵀ (x - c) + B_ηᵀ (x - c - A η)`. -/
def zetaVec {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ) : Fin d → ℝ :=
  (A + tensorAction B eta)ᵀ *ᵥ (x - c) + (tensorAction B eta)ᵀ *ᵥ (x - c - A *ᵥ eta)

/-- Definitional expansion of `zetaVec`. -/
theorem zetaVec_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ) :
    zetaVec x c A B eta =
      (A + tensorAction B eta)ᵀ *ᵥ (x - c) + (tensorAction B eta)ᵀ *ᵥ (x - c - A *ᵥ eta) := by rfl

/-- Off-diagonal Hessian block `H_{η, τ}`. -/
def hessOffDiag {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (-2 : ℝ) • tensorAdjoint B (x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta) +
    (tensorAction B eta)ᵀ * (A + tensorAction B tau) +
    (A + tensorAction B eta)ᵀ * tensorAction B tau

/-- Definitional expansion of `hessOffDiag`. -/
theorem hessOffDiag_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    hessOffDiag x c A B tau eta =
      (-2 : ℝ) • tensorAdjoint B
        (x - c - (1 / 2 : ℝ) • (A *ᵥ (tau + eta)) - tensorEval B tau eta) +
      (tensorAction B eta)ᵀ * (A + tensorAction B tau) +
      (A + tensorAction B eta)ᵀ * tensorAction B tau := by rfl

/-- Transpose relation `H_{η, τ}ᵀ = H_{τ, η}` for symmetric `B`. -/
theorem transpose_hessOffDiag {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    (hessOffDiag x c A B tau eta)ᵀ = hessOffDiag x c A B eta tau := by
  rw [hessOffDiag_def, hessOffDiag_def, transpose_add, transpose_add, transpose_smul,
    (isSymm_tensorAdjoint hB _).eq, tensorEval_symm hB tau eta, add_comm tau eta,
    transpose_mul, transpose_add, transpose_transpose, transpose_mul, transpose_transpose]
  abel

/-- Diagonal symmetry of `hessOffDiag` at `τ = η` for symmetric `B`. -/
theorem isSymm_hessOffDiag_diag {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau : Fin d → ℝ) :
    (hessOffDiag x c A B tau tau).IsSymm :=
  transpose_hessOffDiag x c A hB tau tau

/-- Full `2d × 2d` Hessian `H_g(τ, η)` of the surrogate objective `g`. -/
def hessSurrogate {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (gammaMat A B eta) (hessOffDiag x c A B tau eta)
    (hessOffDiag x c A B tau eta)ᵀ (gammaMat A B tau)

/-- Definitional expansion of `hessSurrogate`. -/
theorem hessSurrogate_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    hessSurrogate x c A B tau eta =
      Matrix.fromBlocks (gammaMat A B eta) (hessOffDiag x c A B tau eta)
        (hessOffDiag x c A B tau eta)ᵀ (gammaMat A B tau) := by rfl

/-- Symmetry (`IsHermitian`) of the full surrogate Hessian `hessSurrogate`. -/
theorem isHermitian_hessSurrogate {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    (hessSurrogate x c A B tau eta).IsHermitian := by
  rw [hessSurrogate_def, IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
    (isSymm_gammaMat A B eta).eq, (isSymm_gammaMat A B tau).eq, transpose_transpose]

/-- Alternating minimization sequence `(τ_s, η_s)` for the surrogate objective starting at
`(0, 0)`. -/
def IsAltMinSeq {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : ℕ → Fin d → ℝ) : Prop :=
  tau 0 = 0 ∧ eta 0 = 0 ∧
    ∀ s : ℕ,
      (∀ u : Fin d → ℝ, surrogateObj x c A B (tau (s + 1)) (eta s) ≤
        surrogateObj x c A B u (eta s)) ∧
      (∀ v : Fin d → ℝ, surrogateObj x c A B (tau (s + 1)) (eta (s + 1)) ≤
        surrogateObj x c A B (tau (s + 1)) v)

/-- Definitional expansion of `IsAltMinSeq`. -/
theorem isAltMinSeq_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : ℕ → Fin d → ℝ) :
    IsAltMinSeq x c A B tau eta ↔
      tau 0 = 0 ∧ eta 0 = 0 ∧
        ∀ s : ℕ,
          (∀ u : Fin d → ℝ, surrogateObj x c A B (tau (s + 1)) (eta s) ≤
            surrogateObj x c A B u (eta s)) ∧
          (∀ v : Fin d → ℝ, surrogateObj x c A B (tau (s + 1)) (eta (s + 1)) ≤
            surrogateObj x c A B (tau (s + 1)) v) := by rfl

/-- Definitional characterization of `IsAltMinSeq`. -/
@[simp]
theorem isAltMinSeq_iff {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : ℕ → Fin d → ℝ) :
    IsAltMinSeq x c A B tau eta ↔
      tau 0 = 0 ∧ eta 0 = 0 ∧
        ∀ s : ℕ,
          (∀ u : Fin d → ℝ, surrogateObj x c A B (tau (s + 1)) (eta s) ≤
            surrogateObj x c A B u (eta s)) ∧
          (∀ v : Fin d → ℝ, surrogateObj x c A B (tau (s + 1)) (eta (s + 1)) ≤
            surrogateObj x c A B (tau (s + 1)) v) := by rfl

/-- Centering matrix `H_m = I_m - (1 / m) 1_m 1_mᵀ`. -/
def centerMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (m : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional expansion of `centerMat`. -/
theorem centerMat_def (m : ℕ) :
    centerMat m = 1 - (m : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

/-- Symmetry of the centering matrix `centerMat m`. -/
theorem centerMat_isSymm (m : ℕ) : (centerMat m).IsSymm := by
  ext i j
  simp [centerMat_def, Matrix.one_apply, eq_comm]

/-- Idempotency `H_m * H_m = H_m` of the centering matrix. -/
theorem centerMat_idempotent (m : ℕ) : centerMat m * centerMat m = centerMat m := by
  by_cases hm : m = 0
  · subst hm; ext i; exact Fin.elim0 i
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let ones : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
  have hones : ones * ones = (m : ℝ) • ones := by
    ext i j
    simp [ones, Matrix.mul_apply]
  change (1 - (m : ℝ)⁻¹ • ones) * (1 - (m : ℝ)⁻¹ • ones) = 1 - (m : ℝ)⁻¹ • ones
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, hones, smul_smul, smul_smul]
  have hcoef : (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m : ℝ) = (m : ℝ)⁻¹ := by
    field_simp [hm']
  rw [hcoef]
  module

/-- Annihilation of the all-ones vector `H_m *ᵥ 1_m = 0`. -/
@[simp]
theorem centerMat_mulVec_ones (m : ℕ) :
    centerMat m *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  by_cases hm : m = 0
  · subst hm; ext i; exact Fin.elim0 i
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  ext i
  rw [centerMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [mulVec, dotProduct, hm']

section Whiten

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Whitening-centering factor `Z_t = (Φ̃_t H_m Φ̃_tᵀ)^{†/2}` matching
`(Φ̃_t H_m Φ̃_tᵀ)^{-1/2}` whenever invertible. -/
def whitenMat {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt ((Φtilde * centerMat m * Φtildeᵀ).covariancePseudoInverse)

/-- Definitional expansion of `whitenMat`. -/
theorem whitenMat_def {d m : ℕ} (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    whitenMat Φtilde = CFC.sqrt ((Φtilde * centerMat m * Φtildeᵀ).covariancePseudoInverse) := by
  rfl

end Whiten

/-- Alternating minimization update sequence `(R_t, Φ̃_t, Φ_t)` for unregularized QMF. -/
def IsQMFAlgSeq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    R t = qmfBestR X (Φ (t - 1)) ∧
    (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ, qmfLoss X (R t) (Φtilde t) ≤ qmfLoss X (R t) Ψ') ∧
    Φ t = whitenMat (Φtilde t) * Φtilde t * centerMat m

/-- Definitional expansion of `IsQMFAlgSeq`. -/
theorem isQMFAlgSeq_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ) :
    IsQMFAlgSeq X R Φtilde Φ ↔
      ∀ t : ℕ, 1 ≤ t →
        R t = qmfBestR X (Φ (t - 1)) ∧
        (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ, qmfLoss X (R t) (Φtilde t) ≤ qmfLoss X (R t) Ψ') ∧
        Φ t = whitenMat (Φtilde t) * Φtilde t * centerMat m := by rfl

/-- Definitional characterization of `IsQMFAlgSeq`. -/
@[simp]
theorem isQMFAlgSeq_iff {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ) :
    IsQMFAlgSeq X R Φtilde Φ ↔
      ∀ t : ℕ, 1 ≤ t →
        R t = qmfBestR X (Φ (t - 1)) ∧
        (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ, qmfLoss X (R t) (Φtilde t) ≤ qmfLoss X (R t) Ψ') ∧
        Φ t = whitenMat (Φtilde t) * Φtilde t * centerMat m := by rfl

/-- Alternating minimization update sequence `(R_t, Φ̃_t, Φ_t)` for regularized QMF. -/
def IsRQMFAlgSeq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    R t = rqmfBestR X lam (Φ (t - 1)) ∧
    (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
      rqmfLoss X lam (R t) (Φtilde t) ≤ rqmfLoss X lam (R t) Ψ') ∧
    Φ t = whitenMat (Φtilde t) * Φtilde t * centerMat m

/-- Definitional expansion of `IsRQMFAlgSeq`. -/
theorem isRQMFAlgSeq_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ) :
    IsRQMFAlgSeq X lam R Φtilde Φ ↔
      ∀ t : ℕ, 1 ≤ t →
        R t = rqmfBestR X lam (Φ (t - 1)) ∧
        (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
          rqmfLoss X lam (R t) (Φtilde t) ≤ rqmfLoss X lam (R t) Ψ') ∧
        Φ t = whitenMat (Φtilde t) * Φtilde t * centerMat m := by rfl

/-- Definitional characterization of `IsRQMFAlgSeq`. -/
@[simp]
theorem isRQMFAlgSeq_iff {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ) :
    IsRQMFAlgSeq X lam R Φtilde Φ ↔
      ∀ t : ℕ, 1 ≤ t →
        R t = rqmfBestR X lam (Φ (t - 1)) ∧
        (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
          rqmfLoss X lam (R t) (Φtilde t) ≤ rqmfLoss X lam (R t) Ψ') ∧
        Φ t = whitenMat (Φtilde t) * Φtilde t * centerMat m := by rfl

/-- Sensitivity function `s(λ) = ‖R̃(λ) J‖_F^2` for fixed `Φ`. -/
def sensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) : ℝ :=
  frobNormSq (rqmfBestR X lam Φ * regJ d)

/-- Definitional expansion of `sensitivity`. -/
theorem sensitivity_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    sensitivity X Φ lam = frobNormSq (rqmfBestR X lam Φ * regJ d) := by rfl

/-- Nonnegativity of `sensitivity`. -/
theorem sensitivity_nonneg {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    0 ≤ sensitivity X Φ lam :=
  frobNormSq_nonneg _

end Papers.arxiv_2301_12965

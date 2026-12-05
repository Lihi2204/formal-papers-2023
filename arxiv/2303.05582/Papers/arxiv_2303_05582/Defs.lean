module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# ADMM-DAD Operators, Frame Constraints, and Generalization Risk Definitions

Definitions and basic API for the ADMM Deep Analysis Decoding (ADMM-DAD) unfolding network
for analysis-based Compressed Sensing (`arXiv:2303.05582v3`), including spectral and Frobenius
matrix norms, frame-bounded redundant analysis operators, unrolled ADMM layers, clipped
decoders, enhanced hypothesis classes, empirical/population MSE losses, and Lipschitz
perturbation constants.

## Main declarations

- `Papers.«arxiv-2303.05582».opNorm`, `Papers.«arxiv-2303.05582».frobNorm`: spectral (`2 → 2`)
  and Frobenius norms on finite real matrices.
- `Papers.«arxiv-2303.05582».IsFrameWithBounds`, `Papers.«arxiv-2303.05582».frameClass`:
  redundant analysis operators `Φ : Matrix (Fin N) (Fin n) ℝ` whose rows form a frame with
  uniform frame bounds `0 < α ≤ β`.
- `Papers.«arxiv-2303.05582».admmR`, `Papers.«arxiv-2303.05582».admmW`,
  `Papers.«arxiv-2303.05582».admmTheta`, `Papers.«arxiv-2303.05582».admmLambda`,
  `Papers.«arxiv-2303.05582».admmThetaTilde`, `Papers.«arxiv-2303.05582».admmIPrime`,
  `Papers.«arxiv-2303.05582».admmIDoublePrime`: unrolled ADMM operator blocks.
- `Papers.«arxiv-2303.05582».admmLayer1`, `Papers.«arxiv-2303.05582».admmLayerStep`,
  `Papers.«arxiv-2303.05582».admmIntermediateDecoder`, `Papers.«arxiv-2303.05582».admmAffineMap`,
  `Papers.«arxiv-2303.05582».clipOut`, `Papers.«arxiv-2303.05582».clipOutMat`,
  `Papers.«arxiv-2303.05582».admmDecoder`: ADMM-DAD layers, affine readout, clipping, and decoder.
- `Papers.«arxiv-2303.05582».enhancedHypothesisClass`,
  `Papers.«arxiv-2303.05582».enhancedMatrixClass`, `Papers.«arxiv-2303.05582».empiricalTrainMSE`,
  `Papers.«arxiv-2303.05582».trueMSE`, `Papers.«arxiv-2303.05582».generalizationError`,
  `Papers.«arxiv-2303.05582».empiricalRademacherMSE`.
- `Papers.«arxiv-2303.05582».qConst`, `Papers.«arxiv-2303.05582».gConst`,
  `Papers.«arxiv-2303.05582».lipschitzK`, `Papers.«arxiv-2303.05582».lipschitzSigma`:
  perturbation constants from Proposition `boundedoutput`, Theorem `lipschitz`, and
  Corollary `lipdec`.

## Source correspondence

Corresponds to `elsarticle_template_num_names.tex`
(`arXiv:2303.05582v3`):
- Notation (`L184–201`) & Section `analcs` (`L250–296`): `opNorm`, `frobNorm`, `admmR`,
  `admmW`, `admmTheta`, `admmLambda`, `admmThetaTilde`, `admmIPrime`, `admmIDoublePrime`,
  `admmTau`, `admmB`, `admmLayer1`, `admmLayerStep`, `admmIntermediateDecoder`, `admmCPhi`,
  `admmAffineMap`, `clipOut`, `admmDecoder`.
- Definition `frame` (`\label{frame}`, `L324–326`) & Remark `phibound` (`\label{phibound}`,
  `L328–330`): `IsFrameWithBounds`, `frameClass`.
- Definition `hypothesis` (`\label{hypothesis}`, `L334–339`) & equations (`L345–360`):
  `enhancedHypothesisClass`, `empiricalTrainMSE`, `trueMSE`, `generalizationError`,
  `empiricalRademacherMSE`.
- Proposition `boundedoutput` (`\label{boundedoutput}`, `L429`), Theorem `lipschitz`
  (`\label{lipschitz}`, `L465–467`), Corollary `lipdec` (`\label{lipdec}`, `L477`), and
  equation (`L516–519`): `qConst`, `gConst`, `lipschitzK`, `lipschitzSigma`,
  `enhancedMatrixClass`.
- Formalization notes: Proposition `\ref{boundedoutput}` (`L429`) defines
  `q = ρ / (α - ρ * ‖Aᵀ * A‖_{2→2})`; we define `qConst α ρ = (ρ * α)⁻¹` (see
  `README.md#formalization-notes`). Definition `\ref{frame}` (`L324–326`) defines `\mathcal{F}_β`
  without a uniform lower bound `α`; `frameClass N n α β` makes the uniform lower bound
  `0 < α ≤ β` explicit.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2303_05582

/-! ### 1. Matrix Spectral and Frobenius Norms -/

section MatrixNorms

/-- Spectral (`2 → 2`) operator norm of a real matrix `A : Matrix (Fin p) (Fin q) ℝ`. -/
def opNorm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin p) (Fin q) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional expansion of `opNorm` under `Matrix.Norms.L2Operator`. -/
lemma opNorm_eq_l2_opNorm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    open scoped Matrix.Norms.L2Operator in opNorm A = ‖A‖ := by rfl

/-- Nonnegativity of `opNorm`. -/
theorem opNorm_nonneg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNorm_eq_l2_opNorm]; exact norm_nonneg A

/-- Spectral norm of `0` is `0`. -/
@[simp] theorem opNorm_zero (p q : ℕ) : opNorm (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNorm_eq_l2_opNorm, norm_zero]

/-- Triangle inequality for `opNorm`. -/
theorem opNorm_add_le {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simp only [opNorm_eq_l2_opNorm]; exact norm_add_le A B

/-- Subtraction triangle inequality for `opNorm`. -/
theorem opNorm_sub_le {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simp only [opNorm_eq_l2_opNorm]; exact norm_sub_le A B

/-- Negation invariance of `opNorm`. -/
@[simp] theorem opNorm_neg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : opNorm (-A) = opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simp only [opNorm_eq_l2_opNorm, norm_neg]

/-- Scalar multiplication law for `opNorm`. -/
@[simp] theorem opNorm_smul {p q : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (c • A) = |c| * opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simp only [opNorm_eq_l2_opNorm, norm_smul, Real.norm_eq_abs]

/-- Sub-multiplicativity of `opNorm`. -/
theorem opNorm_mul_le {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B :=
  Matrix.l2_opNorm_mul A B

/-- Transpose invariance of `opNorm` over `ℝ`. -/
@[simp] theorem opNorm_transpose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    opNorm Aᵀ = opNorm A := by
  simpa [opNorm] using Matrix.l2_opNorm_conjTranspose A

/-- Spectral norm of `Aᵀ * A` equals `(opNorm A) ^ 2`. -/
@[simp] theorem opNorm_transpose_mul_self {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (Aᵀ * A) = opNorm A ^ 2 := by
  simpa [opNorm, sq] using Matrix.l2_opNorm_conjTranspose_mul_self A

/-- Identity matrix has `opNorm 1 ≤ 1`. -/
theorem opNorm_one_le (p : ℕ) : opNorm (1 : Matrix (Fin p) (Fin p) ℝ) ≤ 1 :=
  Matrix.l2_opNorm_one_le

/-- Identity matrix on `Fin (p + 1)` has `opNorm 1 = 1`. -/
@[simp] theorem opNorm_one (p : ℕ) : opNorm (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = 1 :=
  Matrix.l2_opNorm_one

/-- Spectral norm bounds Euclidean matrix-vector multiplication. -/
theorem opNorm_mulVec_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (A *ᵥ x.ofLp)‖ ≤ opNorm A * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

/-- Upper bound criterion for `opNorm` via Euclidean matrix-vector action. -/
theorem opNorm_le_bound {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : EuclideanSpace ℝ (Fin q),
      ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (A *ᵥ x.ofLp)‖ ≤ M * ‖x‖) :
    opNorm A ≤ M := by
  rw [opNorm, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hM h

/-- Frobenius norm of a real matrix `A : Matrix ι κ ℝ` over finite index types. -/
def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  √(∑ i : ι, ∑ j : κ, A i j ^ 2)

/-- Definitional expansion of `frobNorm`. -/
lemma frobNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A = √(∑ i : ι, ∑ j : κ, A i j ^ 2) := by rfl

/-- Nonnegativity of `frobNorm`. -/
theorem frobNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Squared Frobenius norm equals the sum of squared entries. -/
theorem frobNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Frobenius norm of `0` is `0`. -/
@[simp] theorem frobNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobNorm_def]

/-- Negation invariance of `frobNorm`. -/
@[simp] theorem frobNorm_neg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm_def]

/-- Squared Frobenius norm equals the sum of squared column Euclidean norms. -/
theorem frobNorm_sq_eq_sum_col_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    frobNorm A ^ 2 = ∑ j : κ, ‖(EuclideanSpace.equiv ι ℝ).symm (fun i ↦ A i j)‖ ^ 2 := by
  rw [frobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Frobenius norm equals the Frobenius `Norm` from `Matrix.Norms.Frobenius`. -/
theorem frobNorm_eq_frobenius_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    open scoped Matrix.Norms.Frobenius in frobNorm A = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (frobNorm_nonneg A) (norm_nonneg A)).mp ?_
  rw [frobNorm_sq, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

/-- Extensional zero characterization for `frobNorm`. -/
@[simp] theorem frobNorm_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} :
    frobNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm, norm_eq_zero]

/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simp only [frobNorm_eq_frobenius_norm]; exact norm_add_le A B

/-- Subtraction triangle inequality for `frobNorm`. -/
theorem frobNorm_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  simpa only [sub_eq_add_neg, frobNorm_neg] using frobNorm_add_le A (-B)

/-- Scalar multiplication law for `frobNorm`. -/
@[simp] theorem frobNorm_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (A : Matrix ι κ ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simp only [frobNorm_eq_frobenius_norm, norm_smul, Real.norm_eq_abs]

/-- Left spectral-norm bound on Frobenius norm of a matrix product:
`‖A * B‖_F ≤ ‖A‖_{2→2} * ‖B‖_F`. -/
theorem frobNorm_mul_le_opNorm_mul_frobNorm {p q : ℕ} {κ : Type*} [Fintype κ]
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) κ ℝ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg B))).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum_col_norm_sq, frobNorm_sq_eq_sum_col_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let bj : EuclideanSpace ℝ (Fin q) := (EuclideanSpace.equiv (Fin q) ℝ).symm (fun i ↦ B i j)
  have hcol : (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ (A * B) i j) =
      (EuclideanSpace.equiv (Fin p) ℝ).symm (A *ᵥ bj.ofLp) := by
    ext i; simp [bj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  have hmv := opNorm_mulVec_le A bj
  exact (pow_le_pow_left₀ (norm_nonneg _) hmv 2).trans_eq (by ring)

/-- Dimension-dependent comparison `‖A‖_F ≤ √q * ‖A‖_{2→2}`. -/
theorem frobNorm_le_sqrt_mul_opNorm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    frobNorm A ≤ √(q : ℝ) * opNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm, opNorm]
  simpa using Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

/-- Spectral norm is bounded above by Frobenius norm: `‖A‖_{2→2} ≤ ‖A‖_F`. -/
theorem opNorm_le_frobNorm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    opNorm A ≤ frobNorm A := by
  refine opNorm_le_bound A (frobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobNorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
    (fun j ↦ A i j) (fun j ↦ x.ofLp j)
  have hentry : ‖((EuclideanSpace.equiv (Fin p) ℝ).symm (A *ᵥ x.ofLp)).ofLp i‖ ^ 2 =
      (∑ j : Fin q, A i j * x.ofLp j) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [hentry]
  refine hcs.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Sub-multiplicativity of `frobNorm`. -/
theorem frobNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))).mp ?_
  rw [mul_pow, frobNorm_sq, frobNorm_sq, frobNorm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (∑ m : μ, (A * B) i m ^ 2)
      ≤ ∑ m : μ, (∑ k : κ, A i k ^ 2) * (∑ k : κ, B k m ^ 2) :=
        Finset.sum_le_sum fun m _ ↦ by
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun k ↦ A i k) (fun k ↦ B k m)
    _ = (∑ k : κ, A i k ^ 2) * ∑ k : κ, ∑ m : μ, B k m ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

end MatrixNorms

/-! ### 2. Redundant Analysis Operators and Frame Bounds (Definition `frame`, Remark `phibound`) -/

section FrameClass

/-- The `S`-operator `S = Φᵀ * Φ` associated with an analysis operator `Φ`. -/
def frameOpMat {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Φᵀ * Φ

/-- Definitional expansion of `frameOpMat`. -/
lemma frameOpMat_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) :
    frameOpMat Φ = Φᵀ * Φ := by rfl

/-- Row `i` of `Φ : Matrix (Fin N) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
def analysisRow {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (Φ i)

/-- Definitional expansion of `analysisRow`. -/
lemma analysisRow_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    analysisRow Φ i = (EuclideanSpace.equiv (Fin n) ℝ).symm (Φ i) := by rfl

/-- Predicate asserting that the rows of `Φ : Matrix (Fin N) (Fin n) ℝ` form a frame for
`EuclideanSpace ℝ (Fin n)` with lower bound `α > 0` and upper bound `β ≥ α`
(Definition `\ref{frame}` and Remark `\ref{phibound}`). -/
def IsFrameWithBounds {N n : ℕ} (α β : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  0 < α ∧ α ≤ β ∧ FiniteFrame.HasBounds ℝ α β (analysisRow Φ)

/-- Definitional expansion of `IsFrameWithBounds`. -/
lemma isFrameWithBounds_def {N n : ℕ} (α β : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    IsFrameWithBounds α β Φ = (0 < α ∧ α ≤ β ∧ FiniteFrame.HasBounds ℝ α β (analysisRow Φ)) := by
  rfl

/-- Characterization of `IsFrameWithBounds`. -/
@[simp] theorem isFrameWithBounds_iff {N n : ℕ} {α β : ℝ} {Φ : Matrix (Fin N) (Fin n) ℝ} :
    IsFrameWithBounds α β Φ ↔ 0 < α ∧ α ≤ β ∧ FiniteFrame.HasBounds ℝ α β (analysisRow Φ) := by
  rfl

/-- Equivalence between `IsFrameWithBounds α β Φ` and the explicit quadratic form inequality
`α * ‖x‖^2 ≤ ∑ i, ⟪analysisRow Φ i, x⟫^2 ≤ β * ‖x‖^2`. -/
theorem isFrameWithBounds_iff_sum_inner_sq {N n : ℕ} {α β : ℝ} {Φ : Matrix (Fin N) (Fin n) ℝ} :
    IsFrameWithBounds α β Φ ↔
      0 < α ∧ α ≤ β ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        α * ‖x‖ ^ 2 ≤ ∑ i : Fin N, ‖⟪analysisRow Φ i, x⟫_ℝ‖ ^ 2 ∧
        ∑ i : Fin N, ‖⟪analysisRow Φ i, x⟫_ℝ‖ ^ 2 ≤ β * ‖x‖ ^ 2 := by
  rw [isFrameWithBounds_iff, FiniteFrame.hasBounds_iff]
  tauto

/-- Equivalence between `IsFrameWithBounds α β Φ` and Euclidean matrix-vector bounds
`α * ‖x‖^2 ≤ ‖Φ x‖_2^2 ≤ β * ‖x‖^2`. -/
theorem isFrameWithBounds_iff_mulVec {N n : ℕ} {α β : ℝ} {Φ : Matrix (Fin N) (Fin n) ℝ} :
    IsFrameWithBounds α β Φ ↔
      0 < α ∧ α ≤ β ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        α * ‖x‖ ^ 2 ≤ ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ x.ofLp)‖ ^ 2 ∧
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ x.ofLp)‖ ^ 2 ≤ β * ‖x‖ ^ 2 := by
  rw [isFrameWithBounds_iff_sum_inner_sq]
  have hsum : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin N, ‖⟪analysisRow Φ i, x⟫_ℝ‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ x.ofLp)‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪analysisRow Φ i, x⟫_ℝ = (Φ *ᵥ x.ofLp) i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [analysisRow_def, Matrix.mulVec, dotProduct, mul_comm]
    rw [hinner]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hsum]

/-- The class `ℱ_{α,β}` of frame-bounded redundant analysis operators
(Definition `\ref{frame}`). -/
def frameClass (N n : ℕ) (α β : ℝ) : Set (Matrix (Fin N) (Fin n) ℝ) :=
  {Φ | IsFrameWithBounds α β Φ}

/-- Definitional expansion of `frameClass`. -/
lemma frameClass_def (N n : ℕ) (α β : ℝ) :
    frameClass N n α β = {Φ | IsFrameWithBounds α β Φ} := by rfl

/-- Membership characterization for `frameClass`. -/
@[simp] theorem mem_frameClass_iff {N n : ℕ} {α β : ℝ} {Φ : Matrix (Fin N) (Fin n) ℝ} :
    Φ ∈ frameClass N n α β ↔ IsFrameWithBounds α β Φ := by rfl

/-- Spectral norm upper bound `opNorm Φ ≤ √β` for `Φ ∈ frameClass N n α β`
(Remark `\ref{phibound}`). -/
theorem opNorm_le_sqrt_of_isFrameWithBounds {N n : ℕ} {α β : ℝ} {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) : opNorm Φ ≤ √β := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, hαβ, hbd⟩
  have hβ : 0 ≤ β := le_trans hα.le hαβ
  rw [opNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg β) fun x ↦ ?_
  change ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ x.ofLp)‖ ≤ √β * ‖x‖
  have hx := (hbd x).2
  have hsq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ x.ofLp)‖ ^ 2 ≤ (√β * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hβ]
    exact hx
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg β) (norm_nonneg x))).mp hsq

/-- Spectral norm upper bound `opNorm (frameOpMat Φ) ≤ β` (Remark `\ref{phibound}`). -/
theorem opNorm_frameOpMat_le {N n : ℕ} {α β : ℝ} {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) : opNorm (frameOpMat Φ) ≤ β := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, hαβ, _⟩
  rw [frameOpMat_def, opNorm_transpose_mul_self]
  have h1 := opNorm_le_sqrt_of_isFrameWithBounds hΦ
  exact (pow_le_pow_left₀ (opNorm_nonneg Φ) h1 2).trans_eq (Real.sq_sqrt (le_trans hα.le hαβ))

end FrameClass

/-! ### 3. Unrolled ADMM-DAD Operators and Decoder (Section `analcs`, Eqs. (10)–(25)) -/

section ADMMOperators

/-- Matrix `R = Aᵀ * A + ρ • (Φᵀ * Φ) ∈ ℝ^{n × n}` (Eq. (12)). -/
def admmR {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A + ρ • (Φᵀ * Φ)

/-- Definitional expansion of `admmR`. -/
lemma admmR_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    admmR A ρ Φ = Aᵀ * A + ρ • (Φᵀ * Φ) := by rfl

/-- Matrix `W = ρ • (Φ * R⁻¹ * Φᵀ) ∈ ℝ^{N × N}` (Eq. (11)). -/
def admmW {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ρ • (Φ * (admmR A ρ Φ)⁻¹ * Φᵀ)

/-- Definitional expansion of `admmW`. -/
lemma admmW_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    admmW A ρ Φ = ρ • (Φ * (admmR A ρ Φ)⁻¹ * Φᵀ) := by rfl

/-- Squared Frobenius norm of `Matrix.fromRows A B` decomposes additively over the two row
blocks. -/
theorem frobNorm_fromRows_sq {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (A : Matrix α₁ β ℝ) (B : Matrix α₂ β ℝ) :
    frobNorm (Matrix.fromRows A B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 := by
  rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, Fintype.sum_sum_type]
  rfl

/-- Block matrix `Θ = [-I - W | W] ∈ ℝ^{N × 2N}` (Eq. (10)). -/
def admmTheta {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromCols (-1 - admmW A ρ Φ) (admmW A ρ Φ)

/-- Definitional expansion of `admmTheta`. -/
lemma admmTheta_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) :
    admmTheta A ρ Φ = Matrix.fromCols (-1 - admmW A ρ Φ) (admmW A ρ Φ) := by rfl

/-- Block matrix `Λ = [I - W | W] ∈ ℝ^{N × 2N}` (Eq. (14)). -/
def admmLambda {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromCols (1 - admmW A ρ Φ) (admmW A ρ Φ)

/-- Definitional expansion of `admmLambda`. -/
lemma admmLambda_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) :
    admmLambda A ρ Φ = Matrix.fromCols (1 - admmW A ρ Φ) (admmW A ρ Φ) := by rfl

/-- Block matrix `Θ̃ = [Λ ; 0] ∈ ℝ^{2N × 2N}` (Eq. (13)). -/
def admmThetaTilde {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromRows (admmLambda A ρ Φ) 0

/-- Definitional expansion of `admmThetaTilde`. -/
lemma admmThetaTilde_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) :
    admmThetaTilde A ρ Φ = Matrix.fromRows (admmLambda A ρ Φ) 0 := by rfl

/-- Block selection matrix `I' = [I ; 0] ∈ ℝ^{2N × N}` (Eq. (15)). -/
def admmIPrime (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ :=
  Matrix.fromRows 1 0

/-- Definitional expansion of `admmIPrime`. -/
lemma admmIPrime_def (N : ℕ) :
    admmIPrime N = Matrix.fromRows (1 : Matrix (Fin N) (Fin N) ℝ) 0 := by rfl

/-- Block difference matrix `I'' = [-I ; I] ∈ ℝ^{2N × N}` (Eq. (16)). -/
def admmIDoublePrime (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ :=
  Matrix.fromRows (-1) 1

/-- Definitional expansion of `admmIDoublePrime`. -/
lemma admmIDoublePrime_def (N : ℕ) :
    admmIDoublePrime N = Matrix.fromRows (-1 : Matrix (Fin N) (Fin N) ℝ) 1 := by rfl

/-- Matrix-batched `τ(Y) = R⁻¹ * Aᵀ * Y ∈ ℝ^{n × s}` (Eq. (18)). -/
def admmTau {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) : Matrix (Fin n) (Fin s) ℝ :=
  (admmR A ρ Φ)⁻¹ * Aᵀ * Y

/-- Definitional expansion of `admmTau`. -/
lemma admmTau_def {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    admmTau A ρ Φ Y = (admmR A ρ Φ)⁻¹ * Aᵀ * Y := by rfl

/-- Matrix-batched bias `b(Y) = Φ * τ(Y) ∈ ℝ^{N × s}` (Eq. (17)). -/
def admmB {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) : Matrix (Fin N) (Fin s) ℝ :=
  Φ * admmTau A ρ Φ Y

/-- Definitional expansion of `admmB`. -/
lemma admmB_def {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    admmB A ρ Φ Y = Φ * admmTau A ρ Φ Y := by rfl

/-- Entrywise soft-thresholding `𝒮_τ` applied to a real matrix `X` (Eq. (2)). -/
def matSoftThreshold {p q : ℕ} (τ : ℝ) (X : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ Real.softThreshold τ (X i j)

/-- Entrywise evaluation of `matSoftThreshold`. -/
@[simp] theorem matSoftThreshold_apply {p q : ℕ} (τ : ℝ) (X : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin q) :
    matSoftThreshold τ X i j = Real.softThreshold τ (X i j) := by rfl

/-- First ADMM-DAD layer output `f₁(Y) = I' * b + I'' * 𝒮_{λ/ρ}(b)` (Eq. (19)). -/
def admmLayer1 {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin s) ℝ :=
  let B := admmB A ρ Φ Y
  admmIPrime N * B + admmIDoublePrime N * matSoftThreshold (lam / ρ) B

/-- Definitional expansion of `admmLayer1`. -/
lemma admmLayer1_def {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    admmLayer1 A ρ lam Φ Y =
      admmIPrime N * admmB A ρ Φ Y +
        admmIDoublePrime N * matSoftThreshold (lam / ρ) (admmB A ρ Φ Y) := by rfl

/-- Subsequent ADMM-DAD layer map `f_k(V) = Θ̃ * V + I' * b + I'' * 𝒮_{λ/ρ}(Θ * V + b)`
(Eq. (20)). -/
def admmLayerStep {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin s) ℝ :=
  let B := admmB A ρ Φ Y
  admmThetaTilde A ρ Φ * V + admmIPrime N * B +
    admmIDoublePrime N * matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + B)

/-- Definitional expansion of `admmLayerStep`. -/
lemma admmLayerStep_def {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    admmLayerStep A ρ lam Φ Y V =
      admmThetaTilde A ρ Φ * V + admmIPrime N * admmB A ρ Φ Y +
        admmIDoublePrime N *
          matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + admmB A ρ Φ Y) := by rfl

/-- `L`-layer intermediate decoder `f^L_Φ(Y) = f_L ∘ ⋯ ∘ f_1(Y)` for `L ≥ 1` (Eq. (21)).
For `L = 0` it defaults to `0`, for `L = 1` it is `admmLayer1`, and for `L = k + 1` (`k ≥ 1`)
it applies `admmLayerStep` to the `k`-layer output. -/
def admmIntermediateDecoder {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin s) ℝ →
    Matrix (Fin N ⊕ Fin N) (Fin s) ℝ
  | 0, _ => 0
  | 1, Y => admmLayer1 A ρ lam Φ Y
  | k + 2, Y => admmLayerStep A ρ lam Φ Y (admmIntermediateDecoder A ρ lam Φ (k + 1) Y)

/-- Zero-layer default `L = 0` of `admmIntermediateDecoder`. -/
@[simp] theorem admmIntermediateDecoder_zero {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    admmIntermediateDecoder A ρ lam Φ 0 Y = 0 := by rfl

/-- Base case `L = 1` of `admmIntermediateDecoder`. -/
@[simp] theorem admmIntermediateDecoder_one {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    admmIntermediateDecoder A ρ lam Φ 1 Y = admmLayer1 A ρ lam Φ Y := by rfl

/-- Recursive step `k + 1 → k + 2` of `admmIntermediateDecoder`. -/
@[simp] theorem admmIntermediateDecoder_succ_succ {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    admmIntermediateDecoder A ρ lam Φ (k + 2) Y =
      admmLayerStep A ρ lam Φ Y (admmIntermediateDecoder A ρ lam Φ (k + 1) Y) := by rfl

/-- Linear readout matrix `C_Φ = [-ρ R⁻¹ Φᵀ | ρ R⁻¹ Φᵀ] ∈ ℝ^{n × 2N}` (Eq. (23)). -/
def admmCPhi {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin n) (Fin N ⊕ Fin N) ℝ :=
  let M := ρ • ((admmR A ρ Φ)⁻¹ * Φᵀ)
  Matrix.fromCols (-M) M

/-- Definitional expansion of `admmCPhi`. -/
lemma admmCPhi_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) :
    admmCPhi A ρ Φ =
      Matrix.fromCols (-(ρ • ((admmR A ρ Φ)⁻¹ * Φᵀ))) (ρ • ((admmR A ρ Φ)⁻¹ * Φᵀ)) := by rfl

/-- Affine readout map `T_Φ(V) = C_Φ * V + τ(Y)` (Eq. (22)). -/
def admmAffineMap {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) : Matrix (Fin n) (Fin s) ℝ :=
  admmCPhi A ρ Φ * V + admmTau A ρ Φ Y

/-- Definitional expansion of `admmAffineMap`. -/
lemma admmAffineMap_def {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    admmAffineMap A ρ Φ Y V = admmCPhi A ρ Φ * V + admmTau A ρ Φ Y := by rfl

/-- Vector clipping function `σ(x)` onto the Euclidean ball of radius `B_out > 0` (Eq. (24)). -/
def clipOut {n : ℕ} (B_out : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖x‖ ≤ B_out then x else (B_out / ‖x‖) • x

/-- Definitional expansion of `clipOut`. -/
lemma clipOut_def {n : ℕ} (B_out : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    clipOut B_out x = if ‖x‖ ≤ B_out then x else (B_out / ‖x‖) • x := by rfl

/-- Columnwise application of `clipOut B_out` to a matrix `X : Matrix (Fin n) (Fin s) ℝ`. -/
def clipOutMat {n s : ℕ} (B_out : ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin s) ℝ :=
  Matrix.of fun i j ↦
    (clipOut B_out ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun r ↦ X r j))).ofLp i

/-- Entrywise evaluation of `clipOutMat`. -/
@[simp] theorem clipOutMat_apply {n s : ℕ} (B_out : ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (i : Fin n) (j : Fin s) :
    clipOutMat B_out X i j =
      (clipOut B_out ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun r ↦ X r j))).ofLp i := by rfl

/-- Column extraction lemma for `clipOutMat`. -/
theorem clipOutMat_col {n s : ℕ} (B_out : ℝ) (X : Matrix (Fin n) (Fin s) ℝ) (j : Fin s) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ clipOutMat B_out X i j) =
      clipOut B_out ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ X i j)) := by
  ext i; simp [clipOutMat]

/-- Single-sample column matrix embedding
`y : EuclideanSpace ℝ (Fin m) ↦ Matrix (Fin m) (Fin 1) ℝ`. -/
def vecToColMat {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ y.ofLp i

/-- Entrywise evaluation of `vecToColMat`. -/
@[simp] theorem vecToColMat_apply {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin 1) :
    vecToColMat y i j = y.ofLp i := by rfl

/-- Column-to-vector extraction `Matrix (Fin n) (Fin 1) ℝ ↦ EuclideanSpace ℝ (Fin n)`. -/
def colMatToVec {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ X i 0)

/-- Coordinate evaluation of `colMatToVec`. -/
@[simp] theorem colMatToVec_apply {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) (i : Fin n) :
    (colMatToVec X).ofLp i = X i 0 := by rfl

/-- Full ADMM-DAD decoder `dec_Φ^L(y) = σ(T_Φ(f_Φ^L(y)))` on `EuclideanSpace ℝ (Fin m)`
(Eq. (25)). -/
def admmDecoder {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam B_out : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  let Y := vecToColMat y
  clipOut B_out (colMatToVec (admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y)))

/-- Definitional expansion of `admmDecoder`. -/
lemma admmDecoder_def {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam B_out : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    admmDecoder A ρ lam B_out Φ L y =
      clipOut B_out (colMatToVec
        (admmAffineMap A ρ Φ (vecToColMat y)
          (admmIntermediateDecoder A ρ lam Φ L (vecToColMat y)))) := by rfl

end ADMMOperators

/-! ### 4. Enhanced Hypothesis Class, Matrix Class, Losses, and Perturbation Constants -/

section HypothesisAndConstants

/-- Enhanced hypothesis class `𝐇^L` of ADMM-DAD decoders parametrized by `Φ ∈ frameClass N n α β`
(Definition `\ref{hypothesis}`, Eq. (27)). -/
def enhancedHypothesisClass {m n : ℕ} (N : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam B_out α β : ℝ) (L : ℕ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :=
  {h | ∃ Φ ∈ frameClass N n α β, h = admmDecoder A ρ lam B_out Φ L}

/-- Membership characterization for `enhancedHypothesisClass`. -/
@[simp] theorem mem_enhancedHypothesisClass_iff {m n N : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ρ lam B_out α β : ℝ} {L : ℕ} {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    h ∈ enhancedHypothesisClass N A ρ lam B_out α β L ↔
      ∃ Φ ∈ frameClass N n α β, h = admmDecoder A ρ lam B_out Φ L := by rfl

/-- Batch matrix `Y = (y_1 | ⋯ | y_s) ∈ ℝ^{m × s}` extracted from a sample
`S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
def sampleMatY {m n s : ℕ}
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin s) ℝ :=
  Matrix.of fun i j ↦ (S j).2.ofLp i

/-- Entrywise evaluation of `sampleMatY`. -/
@[simp] theorem sampleMatY_apply {m n s : ℕ}
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin s) :
    sampleMatY S i j = (S j).2.ofLp i := by rfl

/-- Column `j` of `sampleMatY S` equals `(S j).2`. -/
theorem sampleMatY_col {m n s : ℕ}
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (j : Fin s) :
    (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ sampleMatY S i j) = (S j).2 := by
  ext i; rfl

/-- Batch matrix class `𝐌 = {σ(T_Φ(f_Φ^L(Y))) : Φ ∈ ℱ_{α,β}}` (Eq. (51)). -/
def enhancedMatrixClass {m n s : ℕ} (N : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam B_out α β : ℝ) (L : ℕ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    Set (Matrix (Fin n) (Fin s) ℝ) :=
  {M | ∃ Φ ∈ frameClass N n α β,
    M = clipOutMat B_out (admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y))}

/-- Membership characterization for `enhancedMatrixClass`. -/
@[simp] theorem mem_enhancedMatrixClass_iff {m n N s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ρ lam B_out α β : ℝ} {L : ℕ} {Y : Matrix (Fin m) (Fin s) ℝ}
    {M : Matrix (Fin n) (Fin s) ℝ} :
    M ∈ enhancedMatrixClass N A ρ lam B_out α β L Y ↔
      ∃ Φ ∈ frameClass N n α β,
        M = clipOutMat B_out (admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y)) :=
  by rfl

/-- Training mean-squared error `𝓛̂_{train}(h) = (1/s) ∑_{j=1}^s ‖h(y_j) - x_j‖_2^2`
(Eq. (29)). -/
def empiricalTrainMSE {m n s : ℕ}
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (s : ℝ)⁻¹ * ∑ j : Fin s, ‖h (S j).2 - (S j).1‖ ^ 2

/-- Definitional expansion of `empiricalTrainMSE`. -/
lemma empiricalTrainMSE_def {m n s : ℕ}
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    empiricalTrainMSE S h = (s : ℝ)⁻¹ * ∑ j : Fin s, ‖h (S j).2 - (S j).1‖ ^ 2 := by rfl

/-- Population (true) MSE loss `𝓛(h) = 𝔼_{(x,y)∼𝒟}[‖h(y) - x‖_2^2]` (Eq. (30)). -/
def trueMSE {m n : ℕ}
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, ‖h z.2 - z.1‖ ^ 2 ∂𝒟

/-- Definitional expansion of `trueMSE`. -/
lemma trueMSE_def {m n : ℕ}
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    trueMSE 𝒟 h = ∫ z, ‖h z.2 - z.1‖ ^ 2 ∂𝒟 := by rfl

/-- Generalization error `GE(h) = |𝓛̂_{train}(h) - 𝓛(h)|` (Eq. (31)). -/
def generalizationError {m n s : ℕ}
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  |empiricalTrainMSE S h - trueMSE 𝒟 h|

/-- Definitional expansion of `generalizationError`. -/
lemma generalizationError_def {m n s : ℕ}
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    generalizationError 𝒟 S h = |empiricalTrainMSE S h - trueMSE 𝒟 h| := by rfl

/-- Empirical Rademacher complexity `𝓡_𝐒(ℓ ∘ 𝐇)` of the squared-error loss class (Eq. (32)). -/
def empiricalRademacherMSE {m n s : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)))
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  ProbabilityTheory.empiricalRademacherComplexity
    ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) '' H) S

/-- Definitional expansion of `empiricalRademacherMSE`. -/
lemma empiricalRademacherMSE_def {m n s : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)))
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    empiricalRademacherMSE H S =
      ProbabilityTheory.empiricalRademacherComplexity
        ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
          (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) '' H) S :=
  by rfl

/-- Inverse spectral bound `q = (ρ * α)⁻¹` on `R = Aᵀ * A + ρ • Φᵀ * Φ`
(repaired Proposition `\ref{boundedoutput}`, Eq. (44)). -/
def qConst (α ρ : ℝ) : ℝ :=
  (ρ * α)⁻¹

/-- Definitional expansion of `qConst`. -/
lemma qConst_def (α ρ : ℝ) : qConst α ρ = (ρ * α)⁻¹ := by rfl

/-- Layer amplification factor `G = 3 * (1 + 2 * β * q * ρ)`
(Theorem `\ref{lipschitz}`, `L467`). -/
def gConst (α β ρ : ℝ) : ℝ :=
  3 * (1 + 2 * β * qConst α ρ * ρ)

/-- Definitional expansion of `gConst`. -/
lemma gConst_def (α β ρ : ℝ) : gConst α β ρ = 3 * (1 + 2 * β * qConst α ρ * ρ) := by rfl

/-- Lipschitz constant `K_L` of the intermediate decoder `f^L_Φ(Y)` with respect to `Φ`
(Theorem `\ref{lipschitz}`, Eq. (46)). -/
def lipschitzK {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ α β : ℝ) (L : ℕ)
    (Y : Matrix (Fin m) (Fin s) ℝ) : ℝ :=
  let q := qConst α ρ
  let G := gConst α β ρ
  q * G ^ L +
    ∑ k ∈ Finset.Icc 2 L,
      G ^ (L - k) *
        (q * G +
          36 * β * q ^ 2 * ρ * (1 + β * q * ρ) * opNorm A * frobNorm Y *
            ∑ i ∈ Finset.range (k - 1), G ^ i)

/-- Definitional expansion of `lipschitzK`. -/
lemma lipschitzK_def {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ α β : ℝ) (L : ℕ)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    lipschitzK A ρ α β L Y =
      qConst α ρ * gConst α β ρ ^ L +
        ∑ k ∈ Finset.Icc 2 L,
          gConst α β ρ ^ (L - k) *
            (qConst α ρ * gConst α β ρ +
              36 * β * qConst α ρ ^ 2 * ρ * (1 + β * qConst α ρ * ρ) * opNorm A * frobNorm Y *
                ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i) := by rfl

/-- Lipschitz constant `Σ_L` of the clipped decoder `σ(T_Φ(f^L_Φ(Y)))` with respect to `Φ`
(Corollary `\ref{lipdec}`, Eq. (48)). -/
def lipschitzSigma {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ α β : ℝ) (L : ℕ)
    (Y : Matrix (Fin m) (Fin s) ℝ) : ℝ :=
  let q := qConst α ρ
  2 * q * ρ * √β *
    (lipschitzK A ρ α β L Y +
      3 * opNorm A * frobNorm Y * q * (1 + 2 * β * q * ρ) *
        ∑ k ∈ Finset.range L, 3 ^ k * (1 + 2 * β * q * ρ) ^ k)

/-- Definitional expansion of `lipschitzSigma`. -/
lemma lipschitzSigma_def {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ α β : ℝ) (L : ℕ)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    lipschitzSigma A ρ α β L Y =
      2 * qConst α ρ * ρ * √β *
        (lipschitzK A ρ α β L Y +
          3 * opNorm A * frobNorm Y * qConst α ρ * (1 + 2 * β * qConst α ρ * ρ) *
            ∑ k ∈ Finset.range L, 3 ^ k * (1 + 2 * β * qConst α ρ * ρ) ^ k) := by rfl

end HypothesisAndConstants

end Papers.arxiv_2303_05582

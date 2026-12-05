module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Infinite-Horizon Discounted Linear Quadratic Tracking

Formalization of the augmented state-space construction, discounted algebraic Riccati equation
(ARE), and existence and uniqueness analysis in Section 4.2 (Infinite-Horizon LQT) of E. Zavrakli,
A. Parnell, A. Dickson, and S. Dey, *Data-driven Linear Quadratic Tracking based Temperature
Control of a Big Area Additive Manufacturing System* (`arXiv:2307.07039`,
`main.tex` lines 166–209):

1. **Reference generator and augmented state-space construction**:
   `Papers.arxiv_2307_07039.lqtRefTrajectory`, `Papers.arxiv_2307_07039.lqtAugState`,
   `Papers.arxiv_2307_07039.lqtAugSysMat`, `Papers.arxiv_2307_07039.lqtAugInputMat`,
   `Papers.arxiv_2307_07039.lqtDiffMat`, `Papers.arxiv_2307_07039.lqtAugWeightMat`, rollout
   equivalence (`Papers.arxiv_2307_07039.controlTrajectory_lqtAug`), quadratic tracking error
   (`Papers.arxiv_2307_07039.dotProduct_lqtAugWeightMat_mulVec`), and symmetry, positive
   semidefiniteness, and Gram transport.
2. **Discounted LQT gain, discounted ARE, and `√γ` scaling bridge**:
   `Papers.arxiv_2307_07039.discControlHessian`, `Papers.arxiv_2307_07039.discLqtGain`,
   `Papers.arxiv_2307_07039.discRiccatiStep`, `Papers.arxiv_2307_07039.IsDiscStabilizing`, and
   `Papers.arxiv_2307_07039.IsDiscStabilizingARE`, reduced for `0 ≤ γ` to the undiscounted DARE
   on `(√γ • T, √γ • B₁)`, yielding completion of squares, Joseph identity, infinite-horizon cost
   evaluation, optimality, uniqueness, and existence.
3. **Augmented LQT existence, uniqueness, and kernel/normalization remarks**: upper
   block-triangular Schur stability (`Papers.arxiv_2307_07039.isSchurStable_fromBlocks_zero₂₁`),
   scalar-contraction preservation of stability, stabilizability, and detectability on the
   augmented LQT system, unique augmented ARE solution for stabilizable/detectable plants
   (`0 ≤ γ < 1`, `F = 1`), and kernel/normalization remarks
   (`Papers.arxiv_2307_07039.half_value_ne_tsum_stageCost`,
   `Papers.arxiv_2307_07039.not_posDef_lqtAug_are_one`).

## Main declarations

- `Papers.arxiv_2307_07039.lqtRefTrajectory`, `Papers.arxiv_2307_07039.lqtAugState`,
  `Papers.arxiv_2307_07039.lqtAugSysMat`, `Papers.arxiv_2307_07039.lqtAugInputMat`,
  `Papers.arxiv_2307_07039.lqtDiffMat`, `Papers.arxiv_2307_07039.lqtAugWeightMat`,
  `Papers.arxiv_2307_07039.controlTrajectory_lqtAug`,
  `Papers.arxiv_2307_07039.dotProduct_lqtAugWeightMat_mulVec`,
  `Papers.arxiv_2307_07039.discStageCost_lqtAug_eq`.
- `Papers.arxiv_2307_07039.discControlHessian`, `Papers.arxiv_2307_07039.discLqtGain`,
  `Papers.arxiv_2307_07039.discRiccatiStep`, `Papers.arxiv_2307_07039.IsDiscStabilizing`,
  `Papers.arxiv_2307_07039.IsDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.discRiccatiStep_eq_riccatiStep_sqrt`,
  `Papers.arxiv_2307_07039.isDiscStabilizingARE_iff_isStabilizingDARE_sqrt`,
  `Papers.arxiv_2307_07039.disc_step_completion_of_squares`,
  `Papers.arxiv_2307_07039.hasSum_discStageCost_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.le_tsum_discStageCost_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.eq_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.existsUnique_isDiscStabilizingARE`.
- `Papers.arxiv_2307_07039.isSchurStable_fromBlocks_zero₂₁`,
  `Papers.arxiv_2307_07039.isSchurStable_smul_of_abs_le_one`,
  `Papers.arxiv_2307_07039.isStabilizable_lqtAug_sqrt`,
  `Papers.arxiv_2307_07039.isDetectable_lqtAug_sqrt`,
  `Papers.arxiv_2307_07039.existsUnique_isDiscStabilizingARE_lqtAug`,
  `Papers.arxiv_2307_07039.existsUnique_isDiscStabilizingARE_lqtAug_constRef`,
  `Papers.arxiv_2307_07039.half_value_ne_tsum_stageCost`,
  `Papers.arxiv_2307_07039.mulVec_sumElim_self_eq_zero_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.not_posDef_lqtAug_are_one`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2307.07039`, lines 166–209):
- `\label{reference_sys}`: `Papers.arxiv_2307_07039.lqtRefTrajectory`,
  `Papers.arxiv_2307_07039.lqtRefTrajectory_zero`,
  `Papers.arxiv_2307_07039.lqtRefTrajectory_succ`.
- Augmented state equation (lines 171–183): `Papers.arxiv_2307_07039.lqtAugState`,
  `Papers.arxiv_2307_07039.lqtAugSysMat`, `Papers.arxiv_2307_07039.lqtAugInputMat`,
  `Papers.arxiv_2307_07039.lqtDiffMat`, `Papers.arxiv_2307_07039.lqtAugWeightMat`,
  `Papers.arxiv_2307_07039.controlTrajectory_lqtAug`,
  `Papers.arxiv_2307_07039.dotProduct_lqtAugWeightMat_mulVec`.
- `\label{perf_index3}`: `Papers.arxiv_2307_07039.discStageCost_lqtAug_eq`,
  `Papers.arxiv_2307_07039.hasSum_discStageCost_of_isDiscStabilizingARE`.
- `\label{policy_lqt_rl}`, `\label{riccati}`:
  `Papers.arxiv_2307_07039.discControlHessian`, `Papers.arxiv_2307_07039.discLqtGain`,
  `Papers.arxiv_2307_07039.discRiccatiStep`,
  `Papers.arxiv_2307_07039.discRiccatiEq_iff_discRiccatiStep_eq`,
  `Papers.arxiv_2307_07039.IsDiscStabilizing`, `Papers.arxiv_2307_07039.IsDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.existsUnique_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.existsUnique_isDiscStabilizingARE_lqtAug_constRef`.
- `\label{quad_form_value_function}`, `\label{bellman}`:
  `Papers.arxiv_2307_07039.hasSum_discStageCost_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.le_tsum_discStageCost_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.tsum_discStageCost_eq_iff_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.half_value_ne_tsum_stageCost`,
  `Papers.arxiv_2307_07039.mulVec_sumElim_self_eq_zero_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.not_posDef_lqtAug_are_one`.

## Formalization Notes

- **Value function `1/2` factor (`\label{quad_form_value_function}`, line 203)**:
  `V(X) = (1/2) X^T P X` carries an extra `1/2` factor relative to `\label{perf_index3}` and
  `\label{bellman}` (`Papers.arxiv_2307_07039.half_value_ne_tsum_stageCost`).
- **Strict positive definiteness `P > 0` (line 205)**: when `A = F = 1` and `0 ≤ γ < 1`, the
  augmented tracking weight vanishes on diagonal states `Sum.elim v v`, so the stabilizing ARE
  solution `P` satisfies `P *ᵥ Sum.elim v v = 0` and is positive semidefinite rather than positive
  definite (`Papers.arxiv_2307_07039.not_posDef_lqtAug_are_one`).
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Filter Matrix
open scoped Matrix Topology

/-! ### Private matrix quadratic-form, scaling, and stability helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosSemidef) (v : d → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_transpose_mul_mul {d m : Type*} [Fintype m] (M : Matrix m d ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {d m : Type*} [Finite d] [Fintype m] (M : Matrix m d ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {d m : Type*} [Fintype d] [Fintype m]
    (M : Matrix m d ℝ) (S : Matrix m m ℝ) (x : d → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma sqrt_conj_mul {d₁ d₂ d₃ : Type*} [Fintype d₁] {γ : ℝ} (hγ : 0 ≤ γ)
    (A : Matrix d₁ d₂ ℝ) (P : Matrix d₁ d₁ ℝ) (B : Matrix d₁ d₃ ℝ) :
    (√γ • A)ᵀ * P * (√γ • B) = γ • (Aᵀ * P * B) := by
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hγ]

private lemma tendsto_matrix_iff {ι d₁ d₂ R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix d₁ d₂ R} {M : Matrix d₁ d₂ R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

end PrivateHelpers

/-! ### Section 1: Reference Generator and Augmented State-Space Construction -/

section AugmentedLQTDefs

variable {n m : Type*}

/-- Autonomous reference trajectory $r(t) = F^t r_0$ generated by $r(t + 1) = F r(t)$. -/
def lqtRefTrajectory [Fintype n] [DecidableEq n] (F : Matrix n n ℝ) (r₀ : n → ℝ) (t : ℕ) :
    n → ℝ := (F ^ t) *ᵥ r₀
/-- Definitional formula for `Papers.arxiv_2307_07039.lqtRefTrajectory`. -/
theorem lqtRefTrajectory_def [Fintype n] [DecidableEq n] (F : Matrix n n ℝ) (r₀ : n → ℝ)
    (t : ℕ) : lqtRefTrajectory F r₀ t = (F ^ t) *ᵥ r₀ := rfl
@[simp, grind =]
lemma lqtRefTrajectory_zero [Fintype n] [DecidableEq n] (F : Matrix n n ℝ) (r₀ : n → ℝ) :
    lqtRefTrajectory F r₀ 0 = r₀ := by simp [lqtRefTrajectory_def]
@[simp, grind =]
lemma lqtRefTrajectory_succ [Fintype n] [DecidableEq n] (F : Matrix n n ℝ) (r₀ : n → ℝ)
    (t : ℕ) : lqtRefTrajectory F r₀ (t + 1) = F *ᵥ lqtRefTrajectory F r₀ t := by
  rw [lqtRefTrajectory_def, lqtRefTrajectory_def, pow_succ', mulVec_mulVec]
@[simp]
lemma lqtRefTrajectory_one [Fintype n] [DecidableEq n] (r₀ : n → ℝ) (t : ℕ) :
    lqtRefTrajectory (1 : Matrix n n ℝ) r₀ t = r₀ := by simp [lqtRefTrajectory_def]

/-- Augmented state vector $X = \begin{bmatrix} x \\ r \end{bmatrix} \in \mathbb{R}^{n \oplus n}$
combining plant state `x` and reference `r`. -/
def lqtAugState (x r : n → ℝ) : n ⊕ n → ℝ := Sum.elim x r
/-- Definitional formula for `Papers.arxiv_2307_07039.lqtAugState`. -/
theorem lqtAugState_def (x r : n → ℝ) : lqtAugState x r = Sum.elim x r := rfl
@[simp, grind =]
lemma lqtAugState_inl (x r : n → ℝ) (i : n) : lqtAugState x r (Sum.inl i) = x i := rfl
@[simp, grind =]
lemma lqtAugState_inr (x r : n → ℝ) (i : n) : lqtAugState x r (Sum.inr i) = r i := rfl

/-- Augmented system state matrix $T = \begin{bmatrix} A & 0 \\ 0 & F \end{bmatrix}$ on `n ⊕ n`. -/
def lqtAugSysMat (A F : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks A 0 0 F
/-- Definitional formula for `Papers.arxiv_2307_07039.lqtAugSysMat`. -/
theorem lqtAugSysMat_def (A F : Matrix n n ℝ) : lqtAugSysMat A F = fromBlocks A 0 0 F := rfl
@[simp, grind =]
lemma lqtAugSysMat_mulVec_sumElim [Fintype n] (A F : Matrix n n ℝ) (x r : n → ℝ) :
    lqtAugSysMat A F *ᵥ Sum.elim x r = Sum.elim (A *ᵥ x) (F *ᵥ r) := by
  rw [lqtAugSysMat_def, fromBlocks_mulVec]; simp

/-- Augmented input matrix $B_1 = \begin{bmatrix} B \\ 0 \end{bmatrix}$ on `(n ⊕ n) × m`. -/
def lqtAugInputMat (B : Matrix n m ℝ) : Matrix (n ⊕ n) m ℝ := fromRows B (0 : Matrix n m ℝ)
/-- Definitional formula for `Papers.arxiv_2307_07039.lqtAugInputMat`. -/
theorem lqtAugInputMat_def (B : Matrix n m ℝ) :
    lqtAugInputMat B = fromRows B (0 : Matrix n m ℝ) := rfl
@[simp, grind =]
lemma lqtAugInputMat_mulVec [Fintype m] (B : Matrix n m ℝ) (u : m → ℝ) :
    lqtAugInputMat B *ᵥ u = Sum.elim (B *ᵥ u) 0 := by
  rw [lqtAugInputMat_def, fromRows_mulVec, zero_mulVec]

/-- Tracking-error projection matrix $\begin{bmatrix} I & -I \end{bmatrix}$ mapping
`Sum.elim x r` to `x - r`. -/
def lqtDiffMat (n : Type*) [DecidableEq n] : Matrix n (n ⊕ n) ℝ :=
  fromCols (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ)
/-- Definitional formula for `Papers.arxiv_2307_07039.lqtDiffMat`. -/
theorem lqtDiffMat_def [DecidableEq n] :
    lqtDiffMat n = fromCols (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ) := rfl

end AugmentedLQTDefs

section AugmentedLQTProps

variable {n m p : Type*} [Fintype n]

@[simp, grind =]
lemma lqtDiffMat_mulVec_sumElim [DecidableEq n] (x r : n → ℝ) :
    lqtDiffMat n *ᵥ Sum.elim x r = x - r := by
  rw [lqtDiffMat_def, fromCols_mulVec_sumElim, one_mulVec, neg_mulVec, one_mulVec, sub_eq_add_neg]

@[simp, grind =]
lemma lqtDiffMat_mulVec_lqtAugState [DecidableEq n] (x r : n → ℝ) :
    lqtDiffMat n *ᵥ lqtAugState x r = x - r := lqtDiffMat_mulVec_sumElim x r

/-- Multiplying `C` on the right by `lqtDiffMat n` gives `fromCols C (-C)`. -/
theorem mul_lqtDiffMat [DecidableEq n] (C : Matrix p n ℝ) :
    C * lqtDiffMat n = fromCols C (-C) := by
  rw [lqtDiffMat_def, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one]

/-- Augmented state tracking weight matrix
$Q_1 = \begin{bmatrix} I & -I \end{bmatrix}^\top Q \begin{bmatrix} I & -I \end{bmatrix}$. -/
def lqtAugWeightMat [DecidableEq n] (Q : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (lqtDiffMat n)ᵀ * Q * lqtDiffMat n

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtAugWeightMat`. -/
theorem lqtAugWeightMat_def [DecidableEq n] (Q : Matrix n n ℝ) :
    lqtAugWeightMat Q = (lqtDiffMat n)ᵀ * Q * lqtDiffMat n := rfl

/-- Explicit `2 × 2` block representation `lqtAugWeightMat Q = fromBlocks Q (-Q) (-Q) Q`. -/
theorem lqtAugWeightMat_eq_fromBlocks [DecidableEq n] (Q : Matrix n n ℝ) :
    lqtAugWeightMat Q = fromBlocks Q (-Q) (-Q) Q := by
  rw [lqtAugWeightMat_def, lqtDiffMat_def, transpose_fromCols, transpose_one, transpose_neg,
    transpose_one, Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- **Augmented state-space rollout equivalence**: the trajectory of `(lqtAugSysMat A F,
lqtAugInputMat B)` from `Sum.elim x₀ r₀` equals `Sum.elim` of the plant and reference
trajectories. -/
theorem controlTrajectory_lqtAug [DecidableEq n] [Fintype m]
    (A F : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ r₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    controlTrajectory (lqtAugSysMat A F) (lqtAugInputMat B) (Sum.elim x₀ r₀) u t =
      Sum.elim (controlTrajectory A B x₀ u t) (lqtRefTrajectory F r₀ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [controlTrajectory_succ, ih, lqtAugSysMat_mulVec_sumElim, lqtAugInputMat_mulVec,
      controlTrajectory_succ, lqtRefTrajectory_succ]
    ext (i | i) <;> simp

@[simp, grind =]
theorem dotProduct_lqtAugWeightMat_mulVec [DecidableEq n] (Q : Matrix n n ℝ) (x r : n → ℝ) :
    Sum.elim x r ⬝ᵥ (lqtAugWeightMat Q *ᵥ Sum.elim x r) = (x - r) ⬝ᵥ (Q *ᵥ (x - r)) := by
  rw [lqtAugWeightMat_def, dotProduct_transpose_mul_mul_mulVec, lqtDiffMat_mulVec_sumElim]

/-- Equivalence of discounted stage costs between the tracking and augmented formulations. -/
theorem discStageCost_lqtAug_eq [DecidableEq n] [Fintype m]
    (A F : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (x₀ r₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    let X := controlTrajectory (lqtAugSysMat A F) (lqtAugInputMat B) (Sum.elim x₀ r₀) u
    γ ^ t * (X t ⬝ᵥ (lqtAugWeightMat Q *ᵥ X t) + u t ⬝ᵥ (R *ᵥ u t)) =
      γ ^ t * ((controlTrajectory A B x₀ u t - lqtRefTrajectory F r₀ t) ⬝ᵥ
        (Q *ᵥ (controlTrajectory A B x₀ u t - lqtRefTrajectory F r₀ t)) + u t ⬝ᵥ (R *ᵥ u t)) := by
  dsimp only; rw [controlTrajectory_lqtAug, dotProduct_lqtAugWeightMat_mulVec]

/-- `lqtAugWeightMat` preserves matrix symmetry. -/
theorem isSymm_lqtAugWeightMat [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm) :
    (lqtAugWeightMat Q).IsSymm := lqtAugWeightMat_def Q ▸ isSymm_transpose_mul_mul (lqtDiffMat n) hQ

/-- `lqtAugWeightMat` preserves positive semidefiniteness. -/
theorem posSemidef_lqtAugWeightMat [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (lqtAugWeightMat Q).PosSemidef :=
  lqtAugWeightMat_def Q ▸ posSemidef_transpose_mul_mul (lqtDiffMat n) hQ

/-- Gram factorization transport: `Q = Cᵀ * C` implies
`lqtAugWeightMat Q = (C * lqtDiffMat n)ᵀ * (C * lqtDiffMat n)`. -/
theorem lqtAugWeightMat_eq_transpose_mul [DecidableEq n] [Fintype p]
    {Q : Matrix n n ℝ} {C : Matrix p n ℝ} (hQ : Q = Cᵀ * C) :
    lqtAugWeightMat Q = (C * lqtDiffMat n)ᵀ * (C * lqtDiffMat n) := by
  rw [lqtAugWeightMat_def, hQ, transpose_mul]; simp only [Matrix.mul_assoc]

end AugmentedLQTProps

/-! ### Section 2: Discounted LQT Gain, Discounted ARE, and `√γ` Reduction -/

section DiscountedDefinitions

variable {d m : Type*} [Fintype d]

/-- Discounted LQT control Hessian matrix $S_\gamma(B_1, R, P) = R + \gamma B_1^\top P B_1$. -/
def discControlHessian (B₁ : Matrix d m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) :
    Matrix m m ℝ := R + γ • (B₁ᵀ * P * B₁)

/-- Definitional formula for `Papers.arxiv_2307_07039.discControlHessian`. -/
theorem discControlHessian_def (B₁ : Matrix d m ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (P : Matrix d d ℝ) : discControlHessian B₁ R γ P = R + γ • (B₁ᵀ * P * B₁) := rfl

@[simp, grind =]
lemma discControlHessian_apply (B₁ : Matrix d m ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (P : Matrix d d ℝ) (i j : m) :
    discControlHessian B₁ R γ P i j = (R + γ • (B₁ᵀ * P * B₁)) i j := rfl

/-- Symmetry of `discControlHessian B₁ R γ P` when `R` and `P` are symmetric. -/
theorem isSymm_discControlHessian (B₁ : Matrix d m ℝ) {R : Matrix m m ℝ} {P : Matrix d d ℝ}
    (γ : ℝ) (hR : R.IsSymm) (hP : P.IsSymm) : (discControlHessian B₁ R γ P).IsSymm :=
  hR.add ((isSymm_transpose_mul_mul B₁ hP).smul γ)

variable [Fintype m]

/-- Discounted LQT feedback gain
$K_\gamma(T, B_1, R, P) = (R + \gamma B_1^\top P B_1)^{-1} (\gamma B_1^\top P T)$. -/
noncomputable def discLqtGain [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) : Matrix m d ℝ :=
  (discControlHessian B₁ R γ P)⁻¹ * (γ • (B₁ᵀ * P * T))

/-- Definitional formula for `Papers.arxiv_2307_07039.discLqtGain`. -/
theorem discLqtGain_def [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (P : Matrix d d ℝ) :
    discLqtGain T B₁ R γ P = (discControlHessian B₁ R γ P)⁻¹ * (γ • (B₁ᵀ * P * T)) := rfl

@[simp, grind =]
lemma discLqtGain_apply [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) (i : m) (j : d) :
    discLqtGain T B₁ R γ P i j =
      ((discControlHessian B₁ R γ P)⁻¹ * (γ • (B₁ᵀ * P * T))) i j := rfl

/-- Discounted algebraic Riccati operator
$\mathcal{T}_\gamma(P) = Q_1 + \gamma T^\top P T -
\gamma^2 T^\top P B_1 (R + \gamma B_1^\top P B_1)^{-1} B_1^\top P T$. -/
noncomputable def discRiccatiStep [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) : Matrix d d ℝ :=
  Q₁ + γ • (Tᵀ * P * T) -
    γ ^ 2 • (Tᵀ * P * B₁ * (discControlHessian B₁ R γ P)⁻¹ * (B₁ᵀ * P * T))

/-- Definitional formula for `Papers.arxiv_2307_07039.discRiccatiStep`. -/
theorem discRiccatiStep_def [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) :
    discRiccatiStep T B₁ Q₁ R γ P =
      Q₁ + γ • (Tᵀ * P * T) -
        γ ^ 2 • (Tᵀ * P * B₁ * (discControlHessian B₁ R γ P)⁻¹ * (B₁ᵀ * P * T)) := rfl

@[simp, grind =]
lemma discRiccatiStep_apply [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) (i j : d) :
    discRiccatiStep T B₁ Q₁ R γ P i j =
      (Q₁ + γ • (Tᵀ * P * T) -
        γ ^ 2 • (Tᵀ * P * B₁ * (discControlHessian B₁ R γ P)⁻¹ * (B₁ᵀ * P * T))) i j := rfl

/-- Equivalence between the zero-residual discounted ARE and `discRiccatiStep T B₁ Q₁ R γ P = P`. -/
theorem discRiccatiEq_iff_discRiccatiStep_eq [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) :
    Q₁ - P + γ • (Tᵀ * P * T) -
        γ ^ 2 • (Tᵀ * P * B₁ * (discControlHessian B₁ R γ P)⁻¹ * (B₁ᵀ * P * T)) = 0 ↔
      discRiccatiStep T B₁ Q₁ R γ P = P := by
  rw [discRiccatiStep_def, ← sub_eq_zero (b := P)]
  simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- A gain `K` is **$\gamma$-discounted stabilizing** for `(T, B₁)` if
`√γ • (T - B₁ * K)` is Schur stable. -/
def IsDiscStabilizing [DecidableEq d] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (γ : ℝ)
    (K : Matrix m d ℝ) : Prop := (√γ • (T - B₁ * K)).IsSchurStable

/-- Definitional unfolding of `Papers.arxiv_2307_07039.IsDiscStabilizing`. -/
theorem isDiscStabilizing_def [DecidableEq d] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (γ : ℝ)
    (K : Matrix m d ℝ) : IsDiscStabilizing T B₁ γ K = (√γ • (T - B₁ * K)).IsSchurStable := rfl

@[simp, grind =]
lemma isDiscStabilizing_iff [DecidableEq d] {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {γ : ℝ}
    {K : Matrix m d ℝ} : IsDiscStabilizing T B₁ γ K ↔ (√γ • (T - B₁ * K)).IsSchurStable := Iff.rfl

/-- A matrix `P` is a **stabilizing discounted ARE solution** for `(T, B₁, Q₁, R, γ)` if
`P.PosSemidef`, `discRiccatiStep T B₁ Q₁ R γ P = P`, and `discLqtGain T B₁ R γ P` is
$\gamma$-discounted stabilizing. -/
def IsDiscStabilizingARE [DecidableEq d] [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) : Prop :=
  P.PosSemidef ∧ discRiccatiStep T B₁ Q₁ R γ P = P ∧
    IsDiscStabilizing T B₁ γ (discLqtGain T B₁ R γ P)

/-- Definitional unfolding of `Papers.arxiv_2307_07039.IsDiscStabilizingARE`. -/
theorem isDiscStabilizingARE_def [DecidableEq d] [DecidableEq m] (T : Matrix d d ℝ)
    (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (P : Matrix d d ℝ) :
    IsDiscStabilizingARE T B₁ Q₁ R γ P =
      (P.PosSemidef ∧ discRiccatiStep T B₁ Q₁ R γ P = P ∧
        IsDiscStabilizing T B₁ γ (discLqtGain T B₁ R γ P)) := rfl

@[simp, grind =]
lemma isDiscStabilizingARE_iff [DecidableEq d] [DecidableEq m] {T : Matrix d d ℝ}
    {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {γ : ℝ} {P : Matrix d d ℝ} :
    IsDiscStabilizingARE T B₁ Q₁ R γ P ↔
      P.PosSemidef ∧ discRiccatiStep T B₁ Q₁ R γ P = P ∧
        IsDiscStabilizing T B₁ γ (discLqtGain T B₁ R γ P) := Iff.rfl

end DiscountedDefinitions

section SqrtScalingBridge

variable {d m : Type*} [Fintype d]

/-- `√γ` scaling bridge for `discControlHessian`. -/
theorem discControlHessian_eq_lqrControlHessian_sqrt (B₁ : Matrix d m ℝ) (R : Matrix m m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (P : Matrix d d ℝ) :
    discControlHessian B₁ R γ P = lqrControlHessian (√γ • B₁) R P := by
  rw [discControlHessian_def, lqrControlHessian_def, sqrt_conj_mul hγ]

/-- Positive definiteness of `discControlHessian B₁ R γ P` for `0 ≤ γ`, `R.PosDef`, and
`P.PosSemidef`. -/
theorem posDef_discControlHessian [Finite m] (B₁ : Matrix d m ℝ) {R : Matrix m m ℝ}
    {P : Matrix d d ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef) (hP : P.PosSemidef) :
    (discControlHessian B₁ R γ P).PosDef :=
  discControlHessian_eq_lqrControlHessian_sqrt B₁ R hγ P ▸ posDef_lqrControlHessian (√γ • B₁) hR hP

variable [Fintype m]

/-- `√γ` scaling bridge for `discLqtGain`. -/
theorem discLqtGain_eq_lqrGain_sqrt [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (P : Matrix d d ℝ) :
    discLqtGain T B₁ R γ P = lqrGain (√γ • T) (√γ • B₁) R P := by
  rw [discLqtGain_def, lqrGain_def, discControlHessian_eq_lqrControlHessian_sqrt B₁ R hγ P,
    sqrt_conj_mul hγ]

/-- `√γ` scaling bridge for `discRiccatiStep`. -/
theorem discRiccatiStep_eq_riccatiStep_sqrt [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (P : Matrix d d ℝ) :
    discRiccatiStep T B₁ Q₁ R γ P = riccatiStep (√γ • T) (√γ • B₁) Q₁ R P := by
  rw [discRiccatiStep_def, riccatiStep_def,
    discControlHessian_eq_lqrControlHessian_sqrt B₁ R hγ P, sqrt_conj_mul hγ T P T]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hγ,
    ← sq]

/-- `√γ` scaling bridge for `IsDiscStabilizingARE`. -/
theorem isDiscStabilizingARE_iff_isStabilizingDARE_sqrt [DecidableEq d] [DecidableEq m]
    (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (P : Matrix d d ℝ) :
    IsDiscStabilizingARE T B₁ Q₁ R γ P ↔ IsStabilizingDARE (√γ • T) (√γ • B₁) Q₁ R P := by
  rw [isDiscStabilizingARE_iff, isStabilizingDARE_iff, isDiscStabilizing_iff,
    discRiccatiStep_eq_riccatiStep_sqrt T B₁ Q₁ R hγ P,
    discLqtGain_eq_lqrGain_sqrt T B₁ R hγ P, smul_sub, Matrix.smul_mul]

/-- **Discounted single-step completion of squares** (`0 ≤ γ`, `R.PosDef`, `P.PosSemidef`). -/
theorem disc_step_completion_of_squares [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) {R : Matrix m m ℝ} {P : Matrix d d ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef) (hP : P.PosSemidef) (x : d → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q₁ *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        γ * ((T *ᵥ x + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ x + B₁ *ᵥ u))) =
      x ⬝ᵥ (discRiccatiStep T B₁ Q₁ R γ P *ᵥ x) +
        (u + discLqtGain T B₁ R γ P *ᵥ x) ⬝ᵥ
          (discControlHessian B₁ R γ P *ᵥ (u + discLqtGain T B₁ R γ P *ᵥ x)) := by
  have hcomp := lqr_step_completion_of_squares (√γ • T) (√γ • B₁) Q₁ hR hP x u
  have hquad : ((√γ • T) *ᵥ x + (√γ • B₁) *ᵥ u) ⬝ᵥ
      (P *ᵥ ((√γ • T) *ᵥ x + (√γ • B₁) *ᵥ u)) =
      γ * ((T *ᵥ x + B₁ *ᵥ u) ⬝ᵥ (P *ᵥ (T *ᵥ x + B₁ *ᵥ u))) := by
    rw [smul_mulVec, smul_mulVec, ← smul_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hγ]
  rwa [hquad, ← discRiccatiStep_eq_riccatiStep_sqrt T B₁ Q₁ R hγ P,
    ← discLqtGain_eq_lqrGain_sqrt T B₁ R hγ P,
    ← discControlHessian_eq_lqrControlHessian_sqrt B₁ R hγ P] at hcomp

/-- **Discounted matrix Joseph completion-of-squares identity**. -/
theorem disc_matrix_joseph_completion_of_squares [DecidableEq m] (T : Matrix d d ℝ)
    (B₁ : Matrix d m ℝ) {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {P : Matrix d d ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hQ₁ : Q₁.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (K : Matrix m d ℝ) :
    Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) =
      discRiccatiStep T B₁ Q₁ R γ P +
        (K - discLqtGain T B₁ R γ P)ᵀ * discControlHessian B₁ R γ P *
          (K - discLqtGain T B₁ R γ P) := by
  have hj := lqr_matrix_joseph_completion_of_squares (√γ • T) (√γ • B₁) hQ₁ hR hP K
  have hcl : (√γ • T - (√γ • B₁) * K)ᵀ * P * (√γ • T - (√γ • B₁) * K) =
      γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) := by
    rw [Matrix.smul_mul, ← smul_sub, sqrt_conj_mul hγ]
  rwa [hcl, ← discRiccatiStep_eq_riccatiStep_sqrt T B₁ Q₁ R hγ P,
    ← discLqtGain_eq_lqrGain_sqrt T B₁ R hγ P,
    ← discControlHessian_eq_lqrControlHessian_sqrt B₁ R hγ P] at hj

/-- Symmetric positive-semidefinite Joseph form of `discRiccatiStep`. -/
theorem discRiccatiStep_eq_joseph [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {P : Matrix d d ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hQ₁ : Q₁.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    discRiccatiStep T B₁ Q₁ R γ P =
      Q₁ + (discLqtGain T B₁ R γ P)ᵀ * R * discLqtGain T B₁ R γ P +
        γ • ((T - B₁ * discLqtGain T B₁ R γ P)ᵀ * P * (T - B₁ * discLqtGain T B₁ R γ P)) := by
  have hj := disc_matrix_joseph_completion_of_squares T B₁ hγ hQ₁ hR hP (discLqtGain T B₁ R γ P)
  simpa using hj.symm

end SqrtScalingBridge

section DiscountedInfiniteHorizon

variable {d m p : Type*} [Fintype d] [Fintype m]

private lemma controlTrajectory_sqrt_smul (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (γ : ℝ)
    (X₀ : d → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    controlTrajectory (√γ • T) (√γ • B₁) X₀ (fun k ↦ (√γ) ^ k • u k) t =
      (√γ) ^ t • controlTrajectory T B₁ X₀ u t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [controlTrajectory_succ, ih, mulVec_smul, smul_mulVec, smul_smul, ← pow_succ,
      ← smul_add]

private lemma discStageCost_eq_sqrt_stageCost (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (X₀ : d → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    let X := controlTrajectory T B₁ X₀ u
    let X' := controlTrajectory (√γ • T) (√γ • B₁) X₀ (fun k ↦ (√γ) ^ k • u k)
    let u' := fun k ↦ (√γ) ^ k • u k
    γ ^ t * (X t ⬝ᵥ (Q₁ *ᵥ X t) + u t ⬝ᵥ (R *ᵥ u t)) =
      X' t ⬝ᵥ (Q₁ *ᵥ X' t) + u' t ⬝ᵥ (R *ᵥ u' t) := by
  intro X X' u'
  have hsq : (√γ) ^ t * (√γ) ^ t = γ ^ t := by rw [← mul_pow, Real.mul_self_sqrt hγ]
  dsimp only [X, X', u']
  rw [controlTrajectory_sqrt_smul]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, hsq, mul_add]

variable [DecidableEq d]

private lemma sqrt_closedLoop_pow_mulVec (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (K : Matrix m d ℝ) (γ : ℝ) (X₀ : d → ℝ) (t : ℕ) :
    (((√γ • T) - (√γ • B₁) * K) ^ t) *ᵥ X₀ =
      (√γ) ^ t • (((T - B₁ * K) ^ t) *ᵥ X₀) := by
  rw [Matrix.smul_mul, ← smul_sub, smul_pow, smul_mulVec]

variable [DecidableEq m]

/-- **Infinite-horizon discounted `HasSum` cost evaluation** along `u*(t) = -K* *ᵥ X*(t)`. -/
theorem hasSum_discStageCost_of_isDiscStabilizingARE {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ}
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {P : Matrix d d ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hQ₁ : Q₁.PosSemidef) (hR : R.PosDef)
    (hP : IsDiscStabilizingARE T B₁ Q₁ R γ P) (X₀ : d → ℝ) :
    let K := discLqtGain T B₁ R γ P
    let Tcl := T - B₁ * K
    HasSum (fun t : ℕ ↦
      γ ^ t * (((Tcl ^ t) *ᵥ X₀) ⬝ᵥ (Q₁ *ᵥ ((Tcl ^ t) *ᵥ X₀)) +
        (-(K *ᵥ ((Tcl ^ t) *ᵥ X₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Tcl ^ t) *ᵥ X₀))))))
      (X₀ ⬝ᵥ (P *ᵥ X₀)) := by
  intro K Tcl
  have hs := hasSum_stageCost_of_isStabilizingDARE hQ₁ hR
    ((isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ Q₁ R hγ P).mp hP) X₀
  refine hs.congr_fun fun t ↦ ?_
  have hsq : (√γ) ^ t * (√γ) ^ t = γ ^ t := by rw [← mul_pow, Real.mul_self_sqrt hγ]
  dsimp only [K, Tcl]
  simp_rw [← discLqtGain_eq_lqrGain_sqrt T B₁ R hγ P]
  rw [sqrt_closedLoop_pow_mulVec T B₁ (discLqtGain T B₁ R γ P) γ X₀ t]
  simp only [mulVec_smul, ← smul_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ← mul_assoc, hsq, mul_add]

/-- **Discounted infinite-horizon optimality lower bound** for any control `u` with
`(√γ) ^ t • X(t) → 0` and summable discounted stage cost. -/
theorem le_tsum_discStageCost_of_isDiscStabilizingARE {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ}
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {P : Matrix d d ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef) (hP : IsDiscStabilizingARE T B₁ Q₁ R γ P)
    {X₀ : d → ℝ} {u : ℕ → m → ℝ}
    (hX_lim : Tendsto (fun t : ℕ ↦ (√γ) ^ t • controlTrajectory T B₁ X₀ u t) atTop (𝓝 0))
    (hsum : Summable (fun t : ℕ ↦
      γ ^ t * (controlTrajectory T B₁ X₀ u t ⬝ᵥ (Q₁ *ᵥ controlTrajectory T B₁ X₀ u t) +
        u t ⬝ᵥ (R *ᵥ u t)))) :
    X₀ ⬝ᵥ (P *ᵥ X₀) ≤
      ∑' t : ℕ,
        γ ^ t * (controlTrajectory T B₁ X₀ u t ⬝ᵥ (Q₁ *ᵥ controlTrajectory T B₁ X₀ u t) +
          u t ⬝ᵥ (R *ᵥ u t)) :=
  (le_tsum_stageCost_of_isStabilizingDARE hR
    ((isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ Q₁ R hγ P).mp hP)
    ((funext (controlTrajectory_sqrt_smul T B₁ γ X₀ u)) ▸ hX_lim)
    (hsum.congr fun t ↦ discStageCost_eq_sqrt_stageCost T B₁ Q₁ R hγ X₀ u t)).trans_eq
    (tsum_congr fun t ↦ (discStageCost_eq_sqrt_stageCost T B₁ Q₁ R hγ X₀ u t).symm)

/-- **Unique optimality of the discounted LQT feedback** (for `0 < γ`). -/
theorem tsum_discStageCost_eq_iff_of_isDiscStabilizingARE {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ}
    {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {P : Matrix d d ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hQ₁ : Q₁.PosSemidef) (hR : R.PosDef)
    (hP : IsDiscStabilizingARE T B₁ Q₁ R γ P) {X₀ : d → ℝ} {u : ℕ → m → ℝ}
    (hX_lim : Tendsto (fun t : ℕ ↦ (√γ) ^ t • controlTrajectory T B₁ X₀ u t) atTop (𝓝 0))
    (hsum : Summable (fun t : ℕ ↦
      γ ^ t * (controlTrajectory T B₁ X₀ u t ⬝ᵥ (Q₁ *ᵥ controlTrajectory T B₁ X₀ u t) +
        u t ⬝ᵥ (R *ᵥ u t)))) :
    (∑' t : ℕ,
        γ ^ t * (controlTrajectory T B₁ X₀ u t ⬝ᵥ (Q₁ *ᵥ controlTrajectory T B₁ X₀ u t) +
          u t ⬝ᵥ (R *ᵥ u t))) = X₀ ⬝ᵥ (P *ᵥ X₀) ↔
      ∀ t : ℕ, u t = -(discLqtGain T B₁ R γ P *ᵥ
        (((T - B₁ * discLqtGain T B₁ R γ P) ^ t) *ᵥ X₀)) := by
  rw [tsum_congr fun t ↦ discStageCost_eq_sqrt_stageCost T B₁ Q₁ R hγ.le X₀ u t,
    tsum_stageCost_eq_iff_of_isStabilizingDARE hQ₁ hR
      ((isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ Q₁ R hγ.le P).mp hP)
      ((funext (controlTrajectory_sqrt_smul T B₁ γ X₀ u)) ▸ hX_lim)
      (hsum.congr fun t ↦ discStageCost_eq_sqrt_stageCost T B₁ Q₁ R hγ.le X₀ u t)]
  refine forall_congr' fun t ↦ ?_
  have hsqrt_ne : (√γ) ^ t ≠ 0 := pow_ne_zero t (Real.sqrt_pos.mpr hγ).ne'
  rw [← discLqtGain_eq_lqrGain_sqrt T B₁ R hγ.le P,
    sqrt_closedLoop_pow_mulVec T B₁ (discLqtGain T B₁ R γ P) γ X₀ t, mulVec_smul, ← smul_neg]
  exact ⟨fun h ↦ smul_right_injective (m → ℝ) hsqrt_ne h, fun h ↦ congrArg ((√γ) ^ t • ·) h⟩

/-- **Uniqueness of stabilizing discounted ARE solutions**. -/
theorem eq_of_isDiscStabilizingARE {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {P₁ P₂ : Matrix d d ℝ}
    (hγ : 0 ≤ γ) (hQ₁ : Q₁.PosSemidef) (hR : R.PosDef)
    (h₁ : IsDiscStabilizingARE T B₁ Q₁ R γ P₁)
    (h₂ : IsDiscStabilizingARE T B₁ Q₁ R γ P₂) : P₁ = P₂ :=
  eq_of_isStabilizingDARE hQ₁ hR
    ((isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ Q₁ R hγ P₁).mp h₁)
    ((isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ Q₁ R hγ P₂).mp h₂)

/-- **General existence and uniqueness of stabilizing discounted ARE solutions** under
`0 ≤ γ`, `R.PosDef`, `IsStabilizable (√γ • T) (√γ • B₁)`, and `IsDetectable (√γ • T) C₁`. -/
theorem existsUnique_isDiscStabilizingARE [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hstab : IsStabilizable (√γ • T) (√γ • B₁)) (hdet : IsDetectable (√γ • T) C₁) :
    ∃! P : Matrix d d ℝ, IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ P := by
  simp_rw [isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ (C₁ᵀ * C₁) R hγ]
  exact existsUnique_isStabilizingDARE hR hstab hdet

end DiscountedInfiniteHorizon

/-! ### Section 3: Augmented LQT Existence, Uniqueness, and Kernel/Normalization Remarks -/

section AugmentedExistenceUniqueness

/-- **Upper block-triangular Schur stability**: if `M₁₁` and `M₂₂` are Schur stable, then
`fromBlocks M₁₁ M₁₂ 0 M₂₂` is Schur stable. -/
theorem isSchurStable_fromBlocks_zero₂₁ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {M₁₁ : Matrix n₁ n₁ ℝ} (M₁₂ : Matrix n₁ n₂ ℝ) {M₂₂ : Matrix n₂ n₂ ℝ}
    (h₁ : M₁₁.IsSchurStable) (h₂ : M₂₂.IsSchurStable) :
    (fromBlocks M₁₁ M₁₂ 0 M₂₂).IsSchurStable := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  obtain ⟨v, hv_ne, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [fromBlocks_map, Matrix.map_zero Complex.ofRealHom (map_zero Complex.ofRealHom),
    fromBlocks_mulVec, Matrix.zero_mulVec, zero_add] at hv
  set v₁ : n₁ → ℂ := v ∘ Sum.inl
  set v₂ : n₂ → ℂ := v ∘ Sum.inr
  by_cases hv₂ : v₂ = 0
  · have hv₁ : v₁ ≠ 0 := fun h ↦ hv_ne (funext fun x ↦ by
      cases x with | inl i => exact congr_fun h i | inr j => exact congr_fun hv₂ j)
    have h₁v : (M₁₁.map Complex.ofRealHom) *ᵥ v₁ = μ • v₁ := by
      ext i; simpa [v₁, v₂, hv₂] using congr_fun hv (Sum.inl i)
    exact isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp h₁ μ
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v₁, hv₁, h₁v⟩)
  · have h₂v : (M₂₂.map Complex.ofRealHom) *ᵥ v₂ = μ • v₂ := by
      ext j; simpa [v₂] using congr_fun hv (Sum.inr j)
    exact isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp h₂ μ
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v₂, hv₂, h₂v⟩)

/-- Scaling a Schur-stable matrix by `c` with `|c| ≤ 1` preserves Schur stability. -/
theorem isSchurStable_smul_of_abs_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {c : ℝ} (hc : |c| ≤ 1) :
    (c • A).IsSchurStable := by
  rw [isSchurStable_iff, tendsto_matrix_iff] at hA ⊢
  intro i j
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp (hA i j)))
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg c) hc)

private lemma isSchurStable_sqrt_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {γ : ℝ} (hγ1 : γ ≤ 1) :
    (√γ • A).IsSchurStable :=
  isSchurStable_smul_of_abs_le_one hA
    (by rw [abs_of_nonneg (Real.sqrt_nonneg γ)]; exact Real.sqrt_le_one.mpr hγ1)

/-- For `γ < 1`, the scaled identity matrix `√γ • 1` is Schur stable. -/
theorem isSchurStable_sqrt_one_of_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {γ : ℝ} (hγ1 : γ < 1) : (√γ • (1 : Matrix n n ℝ)).IsSchurStable :=
  isSchurStable_smul_one (by
    rw [abs_of_nonneg (Real.sqrt_nonneg γ), Real.sqrt_lt' (by norm_num)]; simpa using hγ1)

/-- For `γ ≤ 1`, stabilizability of `(A, B)` implies stabilizability of `(√γ • A, √γ • B)`. -/
theorem isStabilizable_smul_sqrt {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hstab : IsStabilizable A B) {γ : ℝ} (hγ1 : γ ≤ 1) :
    IsStabilizable (√γ • A) (√γ • B) := by
  obtain ⟨K, hK⟩ := isStabilizable_iff.mp hstab
  refine isStabilizable_iff.mpr ⟨K, ?_⟩
  rw [Matrix.smul_mul, ← smul_sub]
  exact isSchurStable_sqrt_smul hK hγ1

/-- Augmented LQT stabilizability under `γ ≤ 1` and `(√γ • F).IsSchurStable`. -/
theorem isStabilizable_lqtAug_sqrt {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A F : Matrix n n ℝ} {B : Matrix n m ℝ} (hstab : IsStabilizable A B)
    {γ : ℝ} (hγ1 : γ ≤ 1) (hF : (√γ • F).IsSchurStable) :
    IsStabilizable (√γ • lqtAugSysMat A F) (√γ • lqtAugInputMat B) := by
  obtain ⟨K₀, hK₀⟩ := isStabilizable_iff.mp hstab
  refine isStabilizable_iff.mpr ⟨fromCols K₀ (0 : Matrix m n ℝ), ?_⟩
  have hcl : √γ • lqtAugSysMat A F -
      (√γ • lqtAugInputMat B) * fromCols K₀ (0 : Matrix m n ℝ) =
      fromBlocks (√γ • (A - B * K₀)) 0 0 (√γ • F) := by
    rw [lqtAugSysMat_def, lqtAugInputMat_def, Matrix.smul_mul, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [smul_sub]
  rw [hcl]
  exact isSchurStable_fromBlocks_zero₂₁ 0 (isSchurStable_sqrt_smul hK₀ hγ1) hF

/-- Augmented LQT detectability under `γ ≤ 1` and `(√γ • F).IsSchurStable`. -/
theorem isDetectable_lqtAug_sqrt {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A F : Matrix n n ℝ} {C : Matrix p n ℝ} (hdet : IsDetectable A C)
    {γ : ℝ} (hγ1 : γ ≤ 1) (hF : (√γ • F).IsSchurStable) :
    IsDetectable (√γ • lqtAugSysMat A F) (C * lqtDiffMat n) := by
  obtain ⟨L₀, hL₀⟩ := isDetectable_iff.mp hdet
  refine isDetectable_iff.mpr ⟨fromRows (√γ • L₀) (0 : Matrix n p ℝ), ?_⟩
  have hcl : √γ • lqtAugSysMat A F -
      fromRows (√γ • L₀) (0 : Matrix n p ℝ) * (C * lqtDiffMat n) =
      fromBlocks (√γ • (A - L₀ * C)) (√γ • (L₀ * C)) 0 (√γ • F) := by
    rw [lqtAugSysMat_def, mul_lqtDiffMat, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Matrix.smul_mul, smul_sub]
  rw [hcl]
  exact isSchurStable_fromBlocks_zero₂₁ (√γ • (L₀ * C)) (isSchurStable_sqrt_smul hL₀ hγ1) hF

/-- **Augmented LQT existence and uniqueness**: for `0 ≤ γ ≤ 1`, stabilizable `(A, B)`,
detectable `(A, C)`, `R.PosDef`, and `(√γ • F).IsSchurStable`, there exists a unique stabilizing
discounted ARE solution `P`. -/
theorem existsUnique_isDiscStabilizingARE_lqtAug {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A F : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C) (hF : (√γ • F).IsSchurStable) :
    ∃! P : Matrix (n ⊕ n) (n ⊕ n) ℝ,
      IsDiscStabilizingARE (lqtAugSysMat A F) (lqtAugInputMat B)
        (lqtAugWeightMat (Cᵀ * C)) R γ P := by
  rw [lqtAugWeightMat_eq_transpose_mul rfl]
  exact existsUnique_isDiscStabilizingARE hγ0 hR
    (isStabilizable_lqtAug_sqrt hstab hγ1 hF) (isDetectable_lqtAug_sqrt hdet hγ1 hF)

/-- **Constant-reference (`F = 1`) augmented LQT existence and uniqueness** for `0 ≤ γ < 1`. -/
theorem existsUnique_isDiscStabilizingARE_lqtAug_constRef {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    ∃! P : Matrix (n ⊕ n) (n ⊕ n) ℝ,
      IsDiscStabilizingARE (lqtAugSysMat A 1) (lqtAugInputMat B)
        (lqtAugWeightMat (Cᵀ * C)) R γ P :=
  existsUnique_isDiscStabilizingARE_lqtAug hγ0 hγ1.le hR hstab hdet
    (isSchurStable_sqrt_one_of_lt_one hγ1)

/-- Remark on the `1/2` normalization factor relative to the discounted value function. -/
theorem half_value_ne_tsum_stageCost {d : Type*} [Fintype d] {P : Matrix d d ℝ} {X₀ : d → ℝ}
    (hP : X₀ ⬝ᵥ (P *ᵥ X₀) ≠ 0) :
    (1 / 2 : ℝ) * (X₀ ⬝ᵥ (P *ᵥ X₀)) ≠ X₀ ⬝ᵥ (P *ᵥ X₀) := fun h ↦ hP (by linarith)

/-- When `A = F` and `(√γ • A).IsSchurStable`, every diagonal state `Sum.elim v v` lies in the
kernel of any stabilizing discounted ARE solution `P`. -/
theorem mulVec_sumElim_self_eq_zero_of_isDiscStabilizingARE {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef) (hA : (√γ • A).IsSchurStable)
    (hP : IsDiscStabilizingARE (lqtAugSysMat A A) (lqtAugInputMat B)
      (lqtAugWeightMat Q) R γ P) (v : n → ℝ) :
    Sum.elim v v ⬝ᵥ (P *ᵥ Sum.elim v v) = 0 ∧ P *ᵥ Sum.elim v v = 0 := by
  set X := controlTrajectory (lqtAugSysMat A A) (lqtAugInputMat B) (Sum.elim v v) 0
  have htraj : ∀ t : ℕ, X t = Sum.elim ((A ^ t) *ᵥ v) ((A ^ t) *ᵥ v) := fun t ↦ by
    dsimp only [X]
    rw [controlTrajectory_lqtAug, controlTrajectory_zero_control, lqtRefTrajectory_def]
  have hcost0 : ∀ t : ℕ, γ ^ t * (X t ⬝ᵥ (lqtAugWeightMat Q *ᵥ X t) +
      (0 : ℕ → m → ℝ) t ⬝ᵥ (R *ᵥ (0 : ℕ → m → ℝ) t)) = 0 := fun t ↦ by
    rw [htraj t, dotProduct_lqtAugWeightMat_mulVec, sub_self, mulVec_zero, dotProduct_zero,
      Pi.zero_apply, mulVec_zero, dotProduct_zero, add_zero, mul_zero]
  have hX_lim : Tendsto (fun t : ℕ ↦ (√γ) ^ t • X t) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℕ ↦ ((√γ • A) ^ t) *ᵥ v) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mulVec] using
        ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ v).tendsto 0).comp
          (isSchurStable_iff.mp hA)
    have hcont : Continuous (fun w : n → ℝ ↦ Sum.elim w w) :=
      continuous_pi fun i ↦ by cases i <;> exact continuous_apply _
    have hlim : Tendsto (fun t : ℕ ↦ Sum.elim (((√γ • A) ^ t) *ᵥ v) (((√γ • A) ^ t) *ᵥ v))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Sum.elim_zero_zero] using (hcont.tendsto 0).comp hpow
    refine hlim.congr fun t ↦ ?_
    rw [htraj t, smul_pow, smul_mulVec]; ext (i | i) <;> rfl
  have hle := le_tsum_discStageCost_of_isDiscStabilizingARE hγ hR hP hX_lim
    (by
      change Summable fun t : ℕ ↦ γ ^ t * (X t ⬝ᵥ (lqtAugWeightMat Q *ᵥ X t) +
        (0 : ℕ → m → ℝ) t ⬝ᵥ (R *ᵥ (0 : ℕ → m → ℝ) t))
      simp_rw [hcost0]
      exact summable_zero)
  change X 0 ⬝ᵥ (P *ᵥ X 0) ≤ ∑' t : ℕ, γ ^ t * (X t ⬝ᵥ (lqtAugWeightMat Q *ᵥ X t) +
      (0 : ℕ → m → ℝ) t ⬝ᵥ (R *ᵥ (0 : ℕ → m → ℝ) t)) at hle
  simp_rw [hcost0, tsum_zero] at hle
  have hpsd := (isDiscStabilizingARE_iff.mp hP).1
  have h0 : Sum.elim v v ⬝ᵥ (P *ᵥ Sum.elim v v) = 0 := by
    simpa [X] using le_antisymm hle (posSemidef_quad_nonneg hpsd _)
  exact ⟨h0, hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using h0)⟩

/-- When `A = F = 1`, `0 ≤ γ < 1`, and `[Nonempty n]`, no stabilizing discounted ARE solution is
strictly positive definite (`PosDef`). -/
theorem not_posDef_lqtAug_are_one {n m : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : R.PosDef)
    (hP : IsDiscStabilizingARE (lqtAugSysMat 1 1) (lqtAugInputMat B)
      (lqtAugWeightMat Q) R γ P) : ¬ P.PosDef := by
  intro hP_pos
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let v : n → ℝ := fun _ ↦ 1
  have hzero := (mulVec_sumElim_self_eq_zero_of_isDiscStabilizingARE hγ0 hR
    (isSchurStable_sqrt_one_of_lt_one hγ1) hP v).1
  have hne : Sum.elim v v ≠ 0 := fun h ↦ by
    have := congr_fun h (Sum.inl i₀); norm_num [v] at this
  exact (by simpa using hP_pos.dotProduct_mulVec_pos hne :
    0 < Sum.elim v v ⬝ᵥ (P *ᵥ Sum.elim v v)).ne' hzero

end AugmentedExistenceUniqueness

end Papers.arxiv_2307_07039

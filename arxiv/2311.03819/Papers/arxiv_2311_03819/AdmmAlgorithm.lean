module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasquale Cascarano, Alessandro Benfenati,
   Ulugbek S. Kamilov, and Xiaojian Xu, "Constrained Regularization by Denoising with Automatic
   Parameter Selection", arXiv:2311.03819, https://arxiv.org/abs/2311.03819. Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Papers.arxiv_2311_03819.AugmentedLagrangian
public import Papers.arxiv_2311_03819.ImageMetrics

/-!
# Constrained Regularization by Denoising: ADMM Operators, Scaled Duals, and 2D FFT

Formalization of Algorithm 1, dual multiplier updates, fixed-point / KKT
saddle-point equivalence, scaled dual variables, penalty-continuation rescaling, 2D-BCCB unitary
Fourier diagonalization of the `x`-subproblem, and a divergence counterexample for the printed
dual-update signs from Section 2 (`method.tex`, lines 23–58) of Cascarano, Benfenati, Kamilov,
and Xu, *Constrained Regularization by Denoising with Automatic Parameter Selection*
(`arXiv:2311.03819`).

## Main declarations

* Initialization, dual updates, and ADMM operators: `ConstrainedRED.credInit`,
  `ConstrainedRED.credPrintedDualUpdateR`, `ConstrainedRED.credPrintedDualUpdateT`,
  `ConstrainedRED.credDualUpdateR`, `ConstrainedRED.credDualUpdateT`,
  `ConstrainedRED.credPrintedStep`, `ConstrainedRED.credExactStep`,
  `ConstrainedRED.credExactStep_eq_self_iff_isCredAugLagSaddlePoint`,
  `ConstrainedRED.isCredMin_of_credExactStep_eq_self`.
* Scaled dual formulation and penalty continuation: `ConstrainedRED.credScaledStep`,
  `ConstrainedRED.credScaledStep_conjugacy`, `ConstrainedRED.credScaledStep_iterate_conjugacy`,
  `ConstrainedRED.credDualUpdateR_penaltySchedule`,
  `ConstrainedRED.credDualUpdateT_penaltySchedule`.
* 2D periodic BCCB / FFT diagonalization (`method.tex`, line 57):
  `ConstrainedRED.isBCCB2D_credXMatrix`,
  `ConstrainedRED.credXMatrix_map_ofReal_eq_unitaryDFT2DFlat`,
  `ConstrainedRED.nonsing_inv_credXMatrix_map_ofReal_eq_unitaryDFT2DFlat`,
  `ConstrainedRED.unitaryDFT2DFlat_mulVec_credUpdateX`,
  `ConstrainedRED.exists_bccb_credXMatrix_fft_witness`.
* Disproof of printed Algorithm 1 dual signs:
  `ConstrainedRED.errata_credPrintedStep_diverges_fin2`.

## Source correspondence

Anchored to `method.tex` (lines 23–58) and
`num_res.tex` (line 9):

* `\label{al:redpen}`, Line 1 (line 30): `credInit`.
* `\label{al:redpen}`, Lines 7–8 (lines 48, 52): `credPrintedDualUpdateR`,
  `credPrintedDualUpdateT`, `credDualUpdateR`, `credDualUpdateT`, `credPrintedStep`,
  `credExactStep`, `credExactStep_eq_self_iff_isCredAugLagSaddlePoint`,
  `isCredMin_of_credExactStep_eq_self`, `errata_credPrintedStep_diverges_fin2`.
* Remark (line 57), FFT diagonalization under periodic boundary conditions:
  `isBCCB2D_credXMatrix`, `credXMatrix_map_ofReal_eq_unitaryDFT2DFlat`,
  `nonsing_inv_credXMatrix_map_ofReal_eq_unitaryDFT2DFlat`, `unitaryDFT2DFlat_mulVec_credUpdateX`,
  `exists_bccb_credXMatrix_fft_witness`.
* Remark (line 57) and `num_res.tex` (line 9), scaled dual change of variables
  $\lambda \sim \lambda / \beta$: `credScaledStep`, `credScaledStep_conjugacy`,
  `credScaledStep_iterate_conjugacy`, `credDualUpdateR_penaltySchedule`,
  `credDualUpdateT_penaltySchedule`.

## Formalization Notes

* `method.tex`, lines 48 and 52 (`\label{al:redpen}`, dual-update sign discrepancy): relative to
  Eq. `\label{eq:augmented_Lagrangian_constrained}` ($\mathbf{A}\mathbf{x} - \mathbf{b} -
  \mathbf{r} + \lambda_{\mathbf{r}} / \beta_{\mathbf{r}}$ and $\mathbf{x} - \mathbf{t} +
  \lambda_{\mathbf{t}} / \beta_{\mathbf{t}}$) and Lines 3–6 of Algorithm 1, dual ascent requires
  $+\beta_{\mathbf{r}}(\mathbf{A}\mathbf{x}^{k+1} - \mathbf{b} - \mathbf{r}^{k+1})$ and
  $+\beta_{\mathbf{t}}(\mathbf{x}^{k+1} - \mathbf{t}^{k+1})$ (`credDualUpdateR`,
  `credDualUpdateT`). Printed Lines 48 and 52 use the negated residuals $\mathbf{r}^{k+1} -
  \mathbf{A}\mathbf{x}^{k+1} + \mathbf{b}$ and $-\mathbf{x}^{k+1} + \mathbf{t}^{k+1}$
  (`credPrintedDualUpdateR`, `credPrintedDualUpdateT`). Starting from the exact Line 1
  initialization on `Fin 2` with `A = 1`, `b = 2 • e₀`, `δ = 1`, `β_r = β_t = 1`, and `f = 0`
  (where the 1-step `t`-update coincides with exact minimization), `credPrintedStep` diverges with
  `(x^k) 0 → +∞` (`errata_credPrintedStep_diverges_fin2`) instead of converging to the unique CRED
  minimizer `e₀`.
* `method.tex`, line 30 (notation notes): Line 1 initializes $\mathbf{r}^0 = \mathbf{b} -
  \mathbf{A}\mathbf{x}^0$ (opposite sign to Eq. `\label{eq:unconstrained}`) and prints
  $\beta_{\mathbf{u}}$ for $\beta_{\mathbf{t}}$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ComplexOrder InnerProductSpace Matrix NNReal

namespace ConstrainedRED

private lemma inner_toEuclideanLin_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma tangent_le_of_convexOn_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {g t : E} (hg : HasGradientAt φ g t) (u : E) : φ t + ⟪g, u - t⟫_ℝ ≤ φ u := by
  have hline : HasDerivAt (fun c : ℝ ↦ t + c • (u - t)) (u - t) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - t)).const_add t
  have hgrad0 : HasFDerivAt φ (innerSL ℝ g) (t + (0 : ℝ) • (u - t)) := by
    simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hcomp : HasDerivAt (fun c : ℝ ↦ φ (t + c • (u - t))) ⟪g, u - t⟫_ℝ (0 : ℝ) := by
    simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      hgrad0.comp_hasDerivAt (0 : ℝ) hline
  have htend : Tendsto (slope (fun c : ℝ ↦ φ (t + c • (u - t))) 0) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪g, u - t⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun c (hc : c ∈ Ioi (0 : ℝ)) ↦ (hc.ne' : c ≠ 0))
  have hle : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      slope (fun c : ℝ ↦ φ (t + c • (u - t))) 0 c ≤ φ u - φ t := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with c ⟨hc0, hc1⟩
    have hcomb : t + c • (u - t) = (1 - c) • t + c • u := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ t) (mem_univ u) (sub_nonneg.mpr hc1) hc0.le (sub_add_cancel 1 c)
    rw [← hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ hc0]
    linarith
  linarith [le_of_tendsto htend hle]

/-! ### 1. Algorithm 1 initialization, dual updates, and iteration operators -/

section AlgorithmOperators

variable {n : ℕ}

/-- Algorithm 1 Line 1 initialization (`method.tex`, line 30): `x⁰ = 0`, `r⁰ = b - A x⁰`,
`t⁰ = 0`, and initial multipliers `(lamT0, lamR0)`. -/
def credInit (A : Matrix (Fin n) (Fin n) ℝ) (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  ((0 : EuclideanSpace ℝ (Fin n)), b - Matrix.toEuclideanLin A 0,
    (0 : EuclideanSpace ℝ (Fin n)), lamT0, lamR0)

theorem credInit_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) :
    credInit A b lamT0 lamR0 =
      ((0 : EuclideanSpace ℝ (Fin n)), b - Matrix.toEuclideanLin A 0,
        (0 : EuclideanSpace ℝ (Fin n)), lamT0, lamR0) := rfl

@[simp, grind =] theorem credInit_fst (A : Matrix (Fin n) (Fin n) ℝ)
    (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) : (credInit A b lamT0 lamR0).1 = 0 := rfl

@[simp, grind =] theorem credInit_r (A : Matrix (Fin n) (Fin n) ℝ)
    (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) : (credInit A b lamT0 lamR0).2.1 = b := by
  simp [credInit_def]

@[simp, grind =] theorem credInit_t (A : Matrix (Fin n) (Fin n) ℝ)
    (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) : (credInit A b lamT0 lamR0).2.2.1 = 0 := rfl

@[simp, grind =] theorem credInit_lamT (A : Matrix (Fin n) (Fin n) ℝ)
    (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) :
    (credInit A b lamT0 lamR0).2.2.2.1 = lamT0 := rfl

@[simp, grind =] theorem credInit_lamR (A : Matrix (Fin n) (Fin n) ℝ)
    (b lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) :
    (credInit A b lamT0 lamR0).2.2.2.2 = lamR0 := rfl

/-- Printed Algorithm 1 `λ_r`-update (`method.tex`, line 48):
`λ_r + β_r • (r' - A x' + b)`. -/
def credPrintedDualUpdateR (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β_r : ℝ) (x' r' lamR : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lamR + β_r • (r' - Matrix.toEuclideanLin A x' + b)

theorem credPrintedDualUpdateR_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β_r : ℝ) (x' r' lamR : EuclideanSpace ℝ (Fin n)) :
    credPrintedDualUpdateR A b β_r x' r' lamR =
      lamR + β_r • (r' - Matrix.toEuclideanLin A x' + b) := rfl

/-- Printed Algorithm 1 `λ_t`-update (`method.tex`, line 52): `λ_t + β_t • (-x' + t')`. -/
def credPrintedDualUpdateT (β_t : ℝ) (x' t' lamT : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  lamT + β_t • (-x' + t')

theorem credPrintedDualUpdateT_def (β_t : ℝ) (x' t' lamT : EuclideanSpace ℝ (Fin n)) :
    credPrintedDualUpdateT β_t x' t' lamT = lamT + β_t • (-x' + t') := rfl

/-- Corrected dual ascent `λ_r`-update relative to Eq. `(eq:augmented_Lagrangian_constrained)`:
`λ_r + β_r • (A x' - b - r')`. -/
def credDualUpdateR (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (β_r : ℝ)
    (x' r' lamR : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lamR + β_r • (Matrix.toEuclideanLin A x' - b - r')

theorem credDualUpdateR_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β_r : ℝ) (x' r' lamR : EuclideanSpace ℝ (Fin n)) :
    credDualUpdateR A b β_r x' r' lamR =
      lamR + β_r • (Matrix.toEuclideanLin A x' - b - r') := rfl

/-- Corrected dual ascent `λ_t`-update relative to Eq. `(eq:augmented_Lagrangian_constrained)`:
`λ_t + β_t • (x' - t')`. -/
def credDualUpdateT (β_t : ℝ) (x' t' lamT : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  lamT + β_t • (x' - t')

theorem credDualUpdateT_def (β_t : ℝ) (x' t' lamT : EuclideanSpace ℝ (Fin n)) :
    credDualUpdateT β_t x' t' lamT = lamT + β_t • (x' - t') := rfl

@[simp] theorem credDualUpdateR_eq_self_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β_r : ℝ} (hβr : β_r ≠ 0)
    {x' r' lamR : EuclideanSpace ℝ (Fin n)} :
    credDualUpdateR A b β_r x' r' lamR = lamR ↔ r' = Matrix.toEuclideanLin A x' - b := by
  rw [credDualUpdateR_def, add_eq_left, smul_eq_zero, or_iff_right hβr, sub_eq_zero, eq_comm]

@[simp] theorem credDualUpdateT_eq_self_iff {β_t : ℝ} (hβt : β_t ≠ 0)
    {x' t' lamT : EuclideanSpace ℝ (Fin n)} :
    credDualUpdateT β_t x' t' lamT = lamT ↔ x' = t' := by
  rw [credDualUpdateT_def, add_eq_left, smul_eq_zero, or_iff_right hβt, sub_eq_zero]

/-- `credPrintedDualUpdateR` equals dual descent `lamR - β_r • (A x' - b - r')`. -/
theorem credPrintedDualUpdateR_eq_sub (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (β_r : ℝ) (x' r' lamR : EuclideanSpace ℝ (Fin n)) :
    credPrintedDualUpdateR A b β_r x' r' lamR =
      lamR - β_r • (Matrix.toEuclideanLin A x' - b - r') := by
  rw [credPrintedDualUpdateR_def, show r' - Matrix.toEuclideanLin A x' + b =
    -(Matrix.toEuclideanLin A x' - b - r') by abel, smul_neg, ← sub_eq_add_neg]

/-- `credPrintedDualUpdateT` equals dual descent `lamT - β_t • (x' - t')`. -/
theorem credPrintedDualUpdateT_eq_sub (β_t : ℝ) (x' t' lamT : EuclideanSpace ℝ (Fin n)) :
    credPrintedDualUpdateT β_t x' t' lamT = lamT - β_t • (x' - t') := by
  rw [credPrintedDualUpdateT_def, show -x' + t' = -(x' - t') by abel, smul_neg, ← sub_eq_add_neg]

/-- Literal printed Algorithm 1 step (`method.tex`, lines 32–52) on `(x, r, t, lamT, lamR)`. -/
def credPrintedStep (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let x' := credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  let t' := credFixedPointMap f β_t x' s.2.2.2.1 s.2.2.1
  let r' := credUpdateR A b δ β_r x' s.2.2.2.2
  (x', r', t', credPrintedDualUpdateT β_t x' t' s.2.2.2.1,
    credPrintedDualUpdateR A b β_r x' r' s.2.2.2.2)

theorem credPrintedStep_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    credPrintedStep A b f δ β_r β_t s =
      (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
        credUpdateR A b δ β_r (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          s.2.2.2.2,
        credFixedPointMap f β_t (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          s.2.2.2.1 s.2.2.1,
        credPrintedDualUpdateT β_t (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          (credFixedPointMap f β_t (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
            s.2.2.2.1 s.2.2.1) s.2.2.2.1,
        credPrintedDualUpdateR A b β_r (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          (credUpdateR A b δ β_r (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
            s.2.2.2.2) s.2.2.2.2) := rfl

/-- Corrected exact CRED ADMM step (`method.tex`, lines 32–57) on `(x, r, t, lamT, lamR)`,
solving the `t`-subproblem exactly via `credExactUpdateT` ("zeroing the derivative") and updating
both multipliers by dual ascent. -/
def credExactStep (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let x' := credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  let t' := credExactUpdateT f hf hβt hK x' s.2.2.2.1
  let r' := credUpdateR A b δ β_r x' s.2.2.2.2
  (x', r', t', credDualUpdateT β_t x' t' s.2.2.2.1, credDualUpdateR A b β_r x' r' s.2.2.2.2)

theorem credExactStep_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    credExactStep A b f hf δ β_r hβt hK s =
      (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
        credUpdateR A b δ β_r (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          s.2.2.2.2,
        credExactUpdateT f hf hβt hK
          (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) s.2.2.2.1,
        credDualUpdateT β_t (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          (credExactUpdateT f hf hβt hK
            (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) s.2.2.2.1) s.2.2.2.1,
        credDualUpdateR A b β_r (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          (credUpdateR A b δ β_r (credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
            s.2.2.2.2) s.2.2.2.2) := rfl

@[simp] theorem credExactStep_x (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).1 =
      credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := rfl

/-- The `r`-component of `credExactStep` equals `credUpdateR`. -/
theorem credExactStep_r (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).2.1 =
      credUpdateR A b δ β_r (credExactStep A b f hf δ β_r hβt hK s).1 s.2.2.2.2 := rfl

/-- The `t`-component of `credExactStep` equals `credExactUpdateT`. -/
theorem credExactStep_t (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).2.2.1 =
      credExactUpdateT f hf hβt hK (credExactStep A b f hf δ β_r hβt hK s).1 s.2.2.2.1 := rfl

/-- The `λ_t`-component of `credExactStep` equals `credDualUpdateT`. -/
theorem credExactStep_lamT (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).2.2.2.1 =
      credDualUpdateT β_t (credExactStep A b f hf δ β_r hβt hK s).1
        (credExactStep A b f hf δ β_r hβt hK s).2.2.1 s.2.2.2.1 := rfl

/-- The `λ_r`-component of `credExactStep` equals `credDualUpdateR`. -/
theorem credExactStep_lamR (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).2.2.2.2 =
      credDualUpdateR A b β_r (credExactStep A b f hf δ β_r hβt hK s).1
        (credExactStep A b f hf δ β_r hβt hK s).2.1 s.2.2.2.2 := rfl

/-- For `0 ≤ δ`, the `r`-component after `credExactStep` belongs to `discrepancyBall δ`. -/
theorem credExactStep_r_mem (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    {δ : ℝ} (hδ : 0 ≤ δ) (β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).2.1 ∈
      (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) :=
  credUpdateR_mem_discrepancyBall A b hδ β_r _ _

/-- Normal-cone inequality for the updated multiplier `λ_r'` at `r'` over `discrepancyBall δ`. -/
theorem credExactStep_lamR_normal (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))) :
    ⟪(credExactStep A b f hf δ β_r hβt hK s).2.2.2.2,
      y - (credExactStep A b f hf δ β_r hβt hK s).2.1⟫_ℝ ≤ 0 := by
  let s' := credExactStep A b f hf δ β_r hβt hK s
  let z : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin A s'.1 - b + (1 / β_r) • s.2.2.2.2
  have hproj : s'.2.1 = ballProj δ z := by
    rw [show s'.2.1 = credUpdateR A b δ β_r s'.1 s.2.2.2.2 from
      credExactStep_r A b f hf δ β_r hβt hK s, credUpdateR_def]
  have hz_sub : z - s'.2.1 = (1 / β_r) • s'.2.2.2.2 := by
    rw [show s'.2.2.2.2 = credDualUpdateR A b β_r s'.1 s'.2.1 s.2.2.2.2 from
      credExactStep_lamR A b f hf δ β_r hβt hK s, credDualUpdateR_def]
    dsimp only [z]; rw [smul_add, smul_smul, one_div_mul_cancel hβr.ne', one_smul]; abel
  have hball := ballProj_inner_le_zero hδ z hy
  rw [← hproj, hz_sub, real_inner_smul_left] at hball
  exact nonpos_of_mul_nonpos_right hball (one_div_pos.mpr hβr)

/-- Dual gradient identity `λ_t' = t' - f t'` after `credExactStep`. -/
theorem credExactStep_lamT_eq_sub_f (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {K : ℝ≥0} (hf : LipschitzWith K f) (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t)
    (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (credExactStep A b f hf δ β_r hβt hK s).2.2.2.1 =
      (credExactStep A b f hf δ β_r hβt hK s).2.2.1 -
        f (credExactStep A b f hf δ β_r hβt hK s).2.2.1 := by
  let s' := credExactStep A b f hf δ β_r hβt hK s
  have hfp : credFixedPointMap f β_t s'.1 s.2.2.2.1 s'.2.2.1 = s'.2.2.1 :=
    (credExactUpdateT_isFixedPt f hf hβt hK s'.1 s.2.2.2.1).eq
  have h1β : 1 + β_t ≠ 0 := by linarith
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ (1 + β_t) • v) hfp
  rw [credFixedPointMap_def, smul_add, smul_smul, mul_one_div_cancel h1β, one_smul, smul_smul,
    mul_div_cancel₀ _ h1β, smul_add, smul_smul, mul_one_div_cancel hβt.ne', one_smul, add_smul,
    one_smul] at hmul
  rw [credExactStep_lamT, credDualUpdateT_def]
  rw [show s'.2.2.1 - f s'.2.2.1 =
      (s'.2.2.1 + β_t • s'.2.2.1) - f s'.2.2.1 - β_t • s'.2.2.1 by abel, ← hmul, smul_sub]
  abel

/-- Dual stationarity residual identity `Aᵀ λ_r' + λ_t' = β_r Aᵀ (r - r') + β_t (t - t')`. -/
theorem credExactStep_dual_stationarity (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {K : ℝ≥0} (hf : LipschitzWith K f) (δ : ℝ) {β_r β_t : ℝ} (hβr : 0 < β_r) (hβt : 0 < β_t)
    (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin Aᵀ (credExactStep A b f hf δ β_r hβt hK s).2.2.2.2 +
        (credExactStep A b f hf δ β_r hβt hK s).2.2.2.1 =
      β_r • Matrix.toEuclideanLin Aᵀ (s.2.1 - (credExactStep A b f hf δ β_r hβt hK s).2.1) +
        β_t • (s.2.2.1 - (credExactStep A b f hf δ β_r hβt hK s).2.2.1) := by
  let s' := credExactStep A b f hf δ β_r hβt hK s
  have hsys := credXMatrix_mul_credUpdateX A b hβr.le hβt s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  rw [← credExactStep_x A b f hf δ β_r hβt hK s, credXMatrix_def, map_add, map_smul,
    Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, credHalfX_def] at hsys
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ β_t • v) hsys
  simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ hβt.ne', one_smul] at hmul
  rw [map_sub, map_add, map_smul] at hmul
  simp only [smul_sub, smul_add, smul_smul, mul_one_div_cancel hβr.ne', one_smul] at hmul
  have hlamR_eq : Matrix.toEuclideanLin Aᵀ s'.2.2.2.2 =
      Matrix.toEuclideanLin Aᵀ s.2.2.2.2 +
        β_r • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A s'.1 - b - s'.2.1) := by
    change Matrix.toEuclideanLin Aᵀ (credDualUpdateR A b β_r s'.1 s'.2.1 s.2.2.2.2) = _
    rw [credDualUpdateR_def, map_add, map_smul]
  have hlamT_eq : s'.2.2.2.1 = s.2.2.2.1 + β_t • (s'.1 - s'.2.2.1) := by
    change credDualUpdateT β_t s'.1 s'.2.2.1 s.2.2.2.1 = _
    rw [credDualUpdateT_def]
  rw [hlamR_eq, hlamT_eq]
  simp only [map_sub, smul_sub]
  rw [show Matrix.toEuclideanLin Aᵀ s.2.2.2.2 +
      (β_r • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A s'.1) -
        β_r • Matrix.toEuclideanLin Aᵀ b - β_r • Matrix.toEuclideanLin Aᵀ s'.2.1) +
      (s.2.2.2.1 + (β_t • s'.1 - β_t • s'.2.2.1)) =
      (β_r • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A s'.1) + β_t • s'.1 -
        (β_r • Matrix.toEuclideanLin Aᵀ b + β_r • Matrix.toEuclideanLin Aᵀ s.2.1 -
          Matrix.toEuclideanLin Aᵀ s.2.2.2.2 + (β_t • s.2.2.1 - s.2.2.2.1))) +
      (β_r • Matrix.toEuclideanLin Aᵀ s.2.1 - β_r • Matrix.toEuclideanLin Aᵀ s'.2.1 +
        (β_t • s.2.2.1 - β_t • s'.2.2.1)) by abel, hmul, sub_self, zero_add]

/-- **ADMM fixed-point equivalence**: for `0 ≤ δ`, `0 < β_r`, `0 < β_t`, convex
`redFunctional f`, and RED gradient at `s.2.2.1`, `s` is a fixed point of `credExactStep` if and
only if `s` is a primal-dual saddle point of `credPrimalDualAugLag`. -/
theorem credExactStep_eq_self_iff_isCredAugLagSaddlePoint (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hg : HasGradientAt (redFunctional f) (s.2.2.1 - f s.2.2.1) s.2.2.1) :
    credExactStep A b f hf δ β_r hβt hK s = s ↔
      IsCredAugLagSaddlePoint A b f δ β_r β_t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  let s' := credExactStep A b f hf δ β_r hβt hK s
  constructor
  · intro hfp
    have hx : s'.1 = s.1 := congrArg Prod.fst hfp
    have hr : s'.2.1 = s.2.1 := congrArg (fun p ↦ p.2.1) hfp
    have ht : s'.2.2.1 = s.2.2.1 := congrArg (fun p ↦ p.2.2.1) hfp
    have hlamT : s'.2.2.2.1 = s.2.2.2.1 := congrArg (fun p ↦ p.2.2.2.1) hfp
    have hlamR : s'.2.2.2.2 = s.2.2.2.2 := congrArg (fun p ↦ p.2.2.2.2) hfp
    have hr_eq : s.2.1 = Matrix.toEuclideanLin A s.1 - b := by
      have hl : credDualUpdateR A b β_r s'.1 s'.2.1 s.2.2.2.2 = s.2.2.2.2 :=
        (credExactStep_lamR A b f hf δ β_r hβt hK s).symm.trans hlamR
      rw [hx, hr, credDualUpdateR_eq_self_iff hβr.ne'] at hl; exact hl
    have ht_eq : s.1 = s.2.2.1 := by
      have hl : credDualUpdateT β_t s'.1 s'.2.2.1 s.2.2.2.1 = s.2.2.2.1 :=
        (credExactStep_lamT A b f hf δ β_r hβt hK s).symm.trans hlamT
      rw [hx, ht, credDualUpdateT_eq_self_iff hβt.ne'] at hl; exact hl
    have hr_mem : s.2.1 ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) :=
      hr ▸ credExactStep_r_mem A b f hf hδ β_r hβt hK s
    have hstat : Matrix.toEuclideanLin Aᵀ s.2.2.2.2 + s.2.2.2.1 = 0 := by
      have hs := credExactStep_dual_stationarity A b f hf δ hβr hβt hK s
      change Matrix.toEuclideanLin Aᵀ s'.2.2.2.2 + s'.2.2.2.1 =
        β_r • Matrix.toEuclideanLin Aᵀ (s.2.1 - s'.2.1) + β_t • (s.2.2.1 - s'.2.2.1) at hs
      rw [hr, ht, hlamR, hlamT, sub_self, sub_self, map_zero, smul_zero, smul_zero, add_zero] at hs
      exact hs
    have hlamT_grad : s.2.2.2.1 = s.2.2.1 - f s.2.2.1 := by
      have hl := credExactStep_lamT_eq_sub_f A b f hf δ β_r hβt hK s
      change s'.2.2.2.1 = s'.2.2.1 - f s'.2.2.1 at hl
      rwa [hlamT, ht] at hl
    have hsubg : ∀ u, redFunctional f s.2.2.1 + ⟪s.2.2.2.1, u - s.2.2.1⟫_ℝ ≤
        redFunctional f u := fun u ↦ by
      rw [hlamT_grad]
      exact tangent_le_of_convexOn_of_hasGradientAt hconv hg u
    have hcone : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
        ⟪s.2.2.2.2, y - s.2.1⟫_ℝ ≤ 0 := fun y hy ↦ by
      have hc := credExactStep_lamR_normal A b f hf hδ hβr hβt hK s hy
      change ⟪s'.2.2.2.2, y - s'.2.1⟫_ℝ ≤ 0 at hc
      rwa [hlamR, hr] at hc
    exact (isCredAugLagSaddlePoint_iff_kkt A b hβr.le hβt.le hconv
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mpr ⟨hr_eq, hr_mem, ht_eq, hstat, hsubg, hcone⟩
  · intro hsaddle
    obtain ⟨hr_eq, hr_mem, ht_eq, _, _, _⟩ :=
      (isCredAugLagSaddlePoint_iff_kkt A b hβr.le hβt.le hconv
        s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mp hsaddle
    have hx : s'.1 = s.1 := by
      rw [show s'.1 = credUpdateX A b β_r β_t s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 from rfl]
      exact ((isMin_credAugLag_x_iff_eq_credUpdateX A b f hβr hβt hr_mem
        s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mp (fun x ↦
          (isMin_credAugLag_iff_credPrimalDual A b f δ hβr.ne' hβt.ne'
            s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mpr hsaddle.2.2 x s.2.1 s.2.2.1)).symm
    have ht : s'.2.2.1 = s.2.2.1 := by
      rw [credExactStep_t, hx]
      have hfp : credFixedPointMap f β_t s.1 s.2.2.2.1 s.2.2.1 = s.2.2.1 :=
        (isMin_credAugLag_t_iff_fixedPt A b hβt s.1 hr_mem hconv hg).mp (fun t ↦
          (isMin_credAugLag_iff_credPrimalDual A b f δ hβr.ne' hβt.ne'
            s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mpr hsaddle.2.2 s.1 s.2.1 t)
      exact (credExactUpdateT_unique f hf hβt hK hfp).symm
    have hr : s'.2.1 = s.2.1 := by
      rw [credExactStep_r, hx]
      exact ((isMin_credAugLag_r_iff_eq_credUpdateR A b f hδ hβr
        s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mp (fun r ↦
          (isMin_credAugLag_iff_credPrimalDual A b f δ hβr.ne' hβt.ne'
            s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).mpr hsaddle.2.2 s.1 r s.2.2.1)).symm
    have hlamT : s'.2.2.2.1 = s.2.2.2.1 := by
      rw [credExactStep_lamT, hx, ht, credDualUpdateT_eq_self_iff hβt.ne']; exact ht_eq
    have hlamR : s'.2.2.2.2 = s.2.2.2.2 := by
      rw [credExactStep_lamR, hx, hr, credDualUpdateR_eq_self_iff hβr.ne']; exact hr_eq
    exact Prod.ext hx (Prod.ext hr (Prod.ext ht (Prod.ext hlamT hlamR)))

/-- Any fixed point of `credExactStep` yields a constrained CRED minimizer `IsCredMin`. -/
theorem isCredMin_of_credExactStep_eq_self (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hg : HasGradientAt (redFunctional f) (s.2.2.1 - f s.2.2.1) s.2.2.1)
    (hfp : credExactStep A b f hf δ β_r hβt hK s = s) : IsCredMin A b f δ s.1 :=
  isCredMin_of_isCredAugLagSaddlePoint A b f
    ((credExactStep_eq_self_iff_isCredAugLagSaddlePoint A b hf hδ hβr hβt hK hconv s hg).mp hfp)

end AlgorithmOperators

/-! ### 2. Scaled dual formulation and penalty continuation (`method.tex`, line 57) -/

section ScaledDual

variable {n : ℕ}

/-- Scaled dual rescaling of `credHalfX`. -/
theorem credHalfX_smul_dual (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {β_r β_t : ℝ} (hβr : β_r ≠ 0) (hβt : β_t ≠ 0) (r t uT uR : EuclideanSpace ℝ (Fin n)) :
    credHalfX A b β_r β_t r t (β_t • uT) (β_r • uR) =
      (β_r / β_t) • Matrix.toEuclideanLin Aᵀ (b + r - uR) + (t - uT) := by
  rw [credHalfX_def, smul_smul, one_div_mul_cancel hβr, one_smul,
    smul_smul, one_div_mul_cancel hβt, one_smul]

/-- Scaled dual rescaling of `credFixedPointMap`. -/
theorem credFixedPointMap_smul_dual (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {β_t : ℝ} (hβt : β_t ≠ 0) (x uT t : EuclideanSpace ℝ (Fin n)) :
    credFixedPointMap f β_t x (β_t • uT) t =
      (1 / (1 + β_t)) • f t + (β_t / (1 + β_t)) • (x + uT) := by
  rw [credFixedPointMap_def, smul_smul, one_div_mul_cancel hβt, one_smul]

/-- Scaled dual rescaling of `credUpdateR`. -/
theorem credUpdateR_smul_dual (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) {β_r : ℝ} (hβr : β_r ≠ 0) (x uR : EuclideanSpace ℝ (Fin n)) :
    credUpdateR A b δ β_r x (β_r • uR) =
      ballProj δ (Matrix.toEuclideanLin A x - b + uR) := by
  rw [credUpdateR_def, smul_smul, one_div_mul_cancel hβr, one_smul]

/-- Scaled dual rescaling of `credDualUpdateR`. -/
theorem credDualUpdateR_smul_dual (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β_r : ℝ) (x' r' uR : EuclideanSpace ℝ (Fin n)) :
    credDualUpdateR A b β_r x' r' (β_r • uR) =
      β_r • (uR + (Matrix.toEuclideanLin A x' - b - r')) := by
  rw [credDualUpdateR_def, smul_add]

/-- Scaled dual rescaling of `credDualUpdateT`. -/
theorem credDualUpdateT_smul_dual (β_t : ℝ) (x' t' uT : EuclideanSpace ℝ (Fin n)) :
    credDualUpdateT β_t x' t' (β_t • uT) = β_t • (uT + (x' - t')) := by
  rw [credDualUpdateT_def, smul_add]

/-- Scaled-dual exact CRED ADMM step under the change of variables `u = λ / β` (`method.tex`,
line 57) on `(x, r, t, uT, uR)`. -/
def credScaledStep (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let halfX := (β_r / β_t) • Matrix.toEuclideanLin Aᵀ (b + s.2.1 - s.2.2.2.2) +
    (s.2.2.1 - s.2.2.2.1)
  let x' := Matrix.toEuclideanLin (credXMatrix A β_r β_t)⁻¹ halfX
  let t' := credExactUpdateT f hf hβt hK x' (β_t • s.2.2.2.1)
  let r' := ballProj δ (Matrix.toEuclideanLin A x' - b + s.2.2.2.2)
  (x', r', t', s.2.2.2.1 + (x' - t'), s.2.2.2.2 + (Matrix.toEuclideanLin A x' - b - r'))

theorem credScaledStep_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ β_r : ℝ) {β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    credScaledStep A b f hf δ β_r hβt hK s =
      (let x' := Matrix.toEuclideanLin (credXMatrix A β_r β_t)⁻¹
          ((β_r / β_t) • Matrix.toEuclideanLin Aᵀ (b + s.2.1 - s.2.2.2.2) +
            (s.2.2.1 - s.2.2.2.1))
      let t' := credExactUpdateT f hf hβt hK x' (β_t • s.2.2.2.1)
      let r' := ballProj δ (Matrix.toEuclideanLin A x' - b + s.2.2.2.2)
      (x', r', t', s.2.2.2.1 + (x' - t'), s.2.2.2.2 + (Matrix.toEuclideanLin A x' - b - r'))) :=
  rfl

/-- Exact one-step conjugacy between scaled dual iteration `credScaledStep` and unscaled
`credExactStep`. -/
theorem credScaledStep_conjugacy (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0} (hf : LipschitzWith K f)
    (δ : ℝ) {β_r β_t : ℝ} (hβr : β_r ≠ 0) (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    credExactStep A b f hf δ β_r hβt hK (s.1, s.2.1, s.2.2.1, β_t • s.2.2.2.1, β_r • s.2.2.2.2) =
      ((credScaledStep A b f hf δ β_r hβt hK s).1,
        (credScaledStep A b f hf δ β_r hβt hK s).2.1,
        (credScaledStep A b f hf δ β_r hβt hK s).2.2.1,
        β_t • (credScaledStep A b f hf δ β_r hβt hK s).2.2.2.1,
        β_r • (credScaledStep A b f hf δ β_r hβt hK s).2.2.2.2) := by
  have hx : credUpdateX A b β_r β_t s.2.1 s.2.2.1 (β_t • s.2.2.2.1) (β_r • s.2.2.2.2) =
      (credScaledStep A b f hf δ β_r hβt hK s).1 := by
    rw [credUpdateX_def, credHalfX_smul_dual A b hβr hβt.ne', credScaledStep_def]
  have ht : credExactUpdateT f hf hβt hK
      (credExactStep A b f hf δ β_r hβt hK
        (s.1, s.2.1, s.2.2.1, β_t • s.2.2.2.1, β_r • s.2.2.2.2)).1
      (β_t • s.2.2.2.1) = (credScaledStep A b f hf δ β_r hβt hK s).2.2.1 := by
    rw [credExactStep_x, hx, credScaledStep_def]
  have hr : credUpdateR A b δ β_r
      (credExactStep A b f hf δ β_r hβt hK
        (s.1, s.2.1, s.2.2.1, β_t • s.2.2.2.1, β_r • s.2.2.2.2)).1
      (β_r • s.2.2.2.2) = (credScaledStep A b f hf δ β_r hβt hK s).2.1 := by
    rw [credExactStep_x, hx, credUpdateR_smul_dual A b δ hβr, credScaledStep_def]
  refine Prod.ext (by rw [credExactStep_x, hx])
    (Prod.ext (by rw [credExactStep_r, hr])
    (Prod.ext (by rw [credExactStep_t, ht])
    (Prod.ext ?_ ?_)))
  · rw [credExactStep_lamT, credExactStep_x, hx, credExactStep_t, ht,
      credDualUpdateT_smul_dual, credScaledStep_def]
  · rw [credExactStep_lamR, credExactStep_x, hx, credExactStep_r, hr,
      credDualUpdateR_smul_dual, credScaledStep_def]

/-- `k`-step conjugacy between scaled dual iteration `credScaledStep` and `credExactStep`. -/
theorem credScaledStep_iterate_conjugacy (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {K : ℝ≥0} (hf : LipschitzWith K f) (δ : ℝ) {β_r β_t : ℝ} (hβr : β_r ≠ 0) (hβt : 0 < β_t)
    (hK : (K : ℝ) < 1 + β_t)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (credExactStep A b f hf δ β_r hβt hK)^[k]
        (s₀.1, s₀.2.1, s₀.2.2.1, β_t • s₀.2.2.2.1, β_r • s₀.2.2.2.2) =
      let sk := (credScaledStep A b f hf δ β_r hβt hK)^[k] s₀
      (sk.1, sk.2.1, sk.2.2.1, β_t • sk.2.2.2.1, β_r • sk.2.2.2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact credScaledStep_conjugacy A b f hf δ hβr hβt hK _

/-- Scaled-dual rescaling identity for geometric penalty continuation `penaltySchedule β₀ γ`
(`num_res.tex:9`): dividing the `k`-step `λ_r`-update by `penaltySchedule β₀ γ (k + 1)` rescales
by `1 / γ`. -/
theorem credDualUpdateR_penaltySchedule (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {β₀ γ : ℝ} (hβ : β₀ ≠ 0) (hγ : γ ≠ 0) (k : ℕ)
    (x' r' uR : EuclideanSpace ℝ (Fin n)) :
    (1 / penaltySchedule β₀ γ (k + 1)) •
        credDualUpdateR A b (penaltySchedule β₀ γ k) x' r' (penaltySchedule β₀ γ k • uR) =
      (1 / γ) • (uR + (Matrix.toEuclideanLin A x' - b - r')) := by
  rw [credDualUpdateR_smul_dual, penaltySchedule_succ, smul_smul]
  have hpk : penaltySchedule β₀ γ k ≠ 0 := by
    rw [penaltySchedule_def]; exact mul_ne_zero hβ (pow_ne_zero k hγ)
  congr 1; field_simp [hpk, hγ]

/-- Scaled-dual rescaling identity for geometric penalty continuation `penaltySchedule β₀ γ` on
the `t`-multiplier (`num_res.tex:9`). -/
theorem credDualUpdateT_penaltySchedule {β₀ γ : ℝ} (hβ : β₀ ≠ 0) (hγ : γ ≠ 0) (k : ℕ)
    (x' t' uT : EuclideanSpace ℝ (Fin n)) :
    (1 / penaltySchedule β₀ γ (k + 1)) •
        credDualUpdateT (penaltySchedule β₀ γ k) x' t' (penaltySchedule β₀ γ k • uT) =
      (1 / γ) • (uT + (x' - t')) := by
  have hpk : penaltySchedule β₀ γ k ≠ 0 := by
    rw [penaltySchedule_def]; exact mul_ne_zero hβ (pow_ne_zero k hγ)
  rw [credDualUpdateT_smul_dual, penaltySchedule_succ, smul_smul]
  congr 1; field_simp [hpk, hγ]

end ScaledDual

/-! ### 3. 2D periodic boundary conditions and FFT diagonalization (`method.tex`, line 57) -/

section PeriodicFFT

variable {nr nc : ℕ}

/-- **BCCB closure of the `x`-subproblem system matrix**: if `A` on flattened `Fin (nr * nc)`
represents a 2D periodic operator (`Matrix.IsBCCB2D`), then `credXMatrix A β_r β_t` is also
2D BCCB. -/
theorem isBCCB2D_credXMatrix (A : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ) (β_r β_t : ℝ)
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A)) :
    Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (credXMatrix A β_r β_t)) := by
  rw [Matrix.reindex_apply, Equiv.symm_symm] at hA
  have hATA : (Aᵀ * A).submatrix finProdFinEquiv finProdFinEquiv =
      (A.submatrix finProdFinEquiv finProdFinEquiv)ᵀ *
        (A.submatrix finProdFinEquiv finProdFinEquiv) := by
    rw [← Matrix.submatrix_mul_equiv Aᵀ A finProdFinEquiv finProdFinEquiv finProdFinEquiv,
      Matrix.transpose_submatrix]
  have hcred : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (credXMatrix A β_r β_t) =
      (β_r / β_t) • ((Aᵀ * A).submatrix finProdFinEquiv finProdFinEquiv) + 1 := by
    ext p q; by_cases hpq : p = q <;> simp [credXMatrix_def, hpq]
  rw [hcred, hATA]
  exact ((hA.transpose.mul hA).smul (β_r / β_t)).add Matrix.isBCCB2D_one

private lemma bccb_eig_pair_mul (A : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ) :
    (Aᵀ * A).map Complex.ofReal = (A.map Complex.ofReal)ᴴ * (A.map Complex.ofReal) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_ofReal]

/-- **2D Unitary DFT diagonalization of `credXMatrix`** (`method.tex`, line 57): when `A` on
`Fin (nr * nc)` (`[NeZero nr] [NeZero nc]`) is 2D BCCB under `finProdFinEquiv`, the complexified
normal matrix `(credXMatrix A β_r β_t).map Complex.ofReal` is diagonalized by
`Matrix.unitaryDFT2DFlat nr nc` with nonnegative real eigenvalues
`(β_r / β_t) * ‖aHat k‖ ^ 2 + 1`, where `aHat` is the 2D DFT eigenvalue spectrum of `A`. -/
theorem credXMatrix_map_ofReal_eq_unitaryDFT2DFlat [NeZero nr] [NeZero nc]
    (A : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ) (β_r β_t : ℝ)
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A)) :
    let F := Matrix.unitaryDFT2DFlat nr nc
    let aHat : Fin (nr * nc) → ℂ := fun k ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D nr nc *ᵥ (fun p ↦ (A (finProdFinEquiv p)
        (finProdFinEquiv (0, 0)) : ℂ))) (finProdFinEquiv.symm k)
    (credXMatrix A β_r β_t).map Complex.ofReal =
      Fᴴ * Matrix.diagonal (fun k ↦ (((β_r / β_t) * ‖aHat k‖ ^ 2 + 1 : ℝ) : ℂ)) * F := by
  intro F aHat
  have hAC : Matrix.IsBCCB2D
      (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (A.map Complex.ofReal)) := by
    have heq : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (A.map Complex.ofReal) =
        (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A).map Complex.ofReal := by
      ext p q; simp
    rw [heq]; exact hA.map Complex.ofReal
  have hdiagA : A.map Complex.ofReal = Fᴴ * Matrix.diagonal aHat * F := by
    simpa [F, aHat] using Matrix.IsBCCB2D.eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat hAC
  have hdiagAT : (A.map Complex.ofReal)ᴴ = Fᴴ * Matrix.diagonal (star aHat) * F := by
    rw [hdiagA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hATA : (Aᵀ * A).map Complex.ofReal =
      Fᴴ * Matrix.diagonal (fun k ↦ ((‖aHat k‖ ^ 2 : ℝ) : ℂ)) * F := by
    rw [bccb_eig_pair_mul, hdiagAT, hdiagA]
    have hmul : (Fᴴ * Matrix.diagonal (star aHat) * F) *
        (Fᴴ * Matrix.diagonal aHat * F) =
        Fᴴ * (Matrix.diagonal (star aHat) * ((F * Fᴴ) * Matrix.diagonal aHat)) * F := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.unitaryDFT2DFlat_mul_conjTranspose, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    have hstar : (fun k ↦ star aHat k * aHat k) = fun k ↦ ((‖aHat k‖ ^ 2 : ℝ) : ℂ) := by
      ext k; rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [hstar]
  have hone : (1 : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ).map Complex.ofReal =
      Fᴴ * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * F := by
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.conjTranspose_mul_unitaryDFT2DFlat]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hcred : (credXMatrix A β_r β_t).map Complex.ofReal =
      ((β_r / β_t : ℝ) : ℂ) • (Aᵀ * A).map Complex.ofReal +
        (1 : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ).map Complex.ofReal := by
    rw [credXMatrix_def]; ext i j
    by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul, Complex.ofReal_add]
  have hcomb : ((β_r / β_t : ℝ) : ℂ) •
        (Fᴴ * Matrix.diagonal (fun k ↦ ((‖aHat k‖ ^ 2 : ℝ) : ℂ)) * F) +
        Fᴴ * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * F =
      Fᴴ * (((β_r / β_t : ℝ) : ℂ) • Matrix.diagonal (fun k ↦ ((‖aHat k‖ ^ 2 : ℝ) : ℂ)) +
        Matrix.diagonal (fun _ ↦ (1 : ℂ))) * F := by
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
  have hdiag_sum : ((β_r / β_t : ℝ) : ℂ) • Matrix.diagonal (fun k ↦ ((‖aHat k‖ ^ 2 : ℝ) : ℂ)) +
      Matrix.diagonal (fun _ ↦ (1 : ℂ)) =
      Matrix.diagonal (fun k ↦ (((β_r / β_t) * ‖aHat k‖ ^ 2 + 1 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_add, Complex.ofReal_mul]
  rw [hcred, hATA, hone, hcomb, hdiag_sum]

/-- **2D Unitary DFT diagonalization of the inverse system `(credXMatrix A β_r β_t)⁻¹`**
(`method.tex`, line 57): for `0 ≤ β_r` and `0 < β_t`, inverting `credXMatrix` reduces in the 2D
DFT basis to coordinatewise division by `(β_r / β_t) * ‖aHat k‖ ^ 2 + 1`. -/
theorem nonsing_inv_credXMatrix_map_ofReal_eq_unitaryDFT2DFlat [NeZero nr] [NeZero nc]
    (A : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ) {β_r β_t : ℝ}
    (hβr : 0 ≤ β_r) (hβt : 0 < β_t)
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A)) :
    let F := Matrix.unitaryDFT2DFlat nr nc
    let aHat : Fin (nr * nc) → ℂ := fun k ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D nr nc *ᵥ (fun p ↦ (A (finProdFinEquiv p)
        (finProdFinEquiv (0, 0)) : ℂ))) (finProdFinEquiv.symm k)
    ((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal =
      Fᴴ * Matrix.diagonal (fun k ↦ ((1 / ((β_r / β_t) * ‖aHat k‖ ^ 2 + 1) : ℝ) : ℂ)) * F := by
  intro F aHat
  let d : Fin (nr * nc) → ℂ := fun k ↦ (((β_r / β_t) * ‖aHat k‖ ^ 2 + 1 : ℝ) : ℂ)
  let dInv : Fin (nr * nc) → ℂ := fun k ↦ ((1 / ((β_r / β_t) * ‖aHat k‖ ^ 2 + 1) : ℝ) : ℂ)
  have hd_pos : ∀ k, (0 : ℝ) < (β_r / β_t) * ‖aHat k‖ ^ 2 + 1 := fun k ↦ by
    have hnn : 0 ≤ (β_r / β_t) * ‖aHat k‖ ^ 2 := mul_nonneg (div_nonneg hβr hβt.le) (sq_nonneg _)
    linarith
  have hM : (credXMatrix A β_r β_t).map Complex.ofReal = Fᴴ * Matrix.diagonal d * F :=
    credXMatrix_map_ofReal_eq_unitaryDFT2DFlat A β_r β_t hA
  have hprod :
      (credXMatrix A β_r β_t).map Complex.ofReal * (Fᴴ * Matrix.diagonal dInv * F) = 1 := by
    rw [hM, show (Fᴴ * Matrix.diagonal d * F) * (Fᴴ * Matrix.diagonal dInv * F) =
        Fᴴ * (Matrix.diagonal d * ((F * Fᴴ) * Matrix.diagonal dInv)) * F by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.unitaryDFT2DFlat_mul_conjTranspose, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    have hd1 : (fun k ↦ d k * dInv k) = fun _ ↦ (1 : ℂ) := by
      ext k; simp only [d, dInv, ← Complex.ofReal_mul]
      rw [mul_one_div_cancel (hd_pos k).ne', Complex.ofReal_one]
    rw [hd1, Matrix.diagonal_one, Matrix.mul_one, Matrix.conjTranspose_mul_unitaryDFT2DFlat]
  have hinv_real : ((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal *
      (credXMatrix A β_r β_t).map Complex.ofReal = 1 := by
    have hu : IsUnit (credXMatrix A β_r β_t).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_credXMatrix A hβr hβt)
    have h1 := congrArg (Matrix.map · Complex.ofReal) (Matrix.nonsing_inv_mul _ hu)
    have hmap_mul : ((credXMatrix A β_r β_t)⁻¹ * credXMatrix A β_r β_t).map Complex.ofReal =
        ((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal *
          (credXMatrix A β_r β_t).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← hmap_mul, h1]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc ((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal
      = ((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal *
          ((credXMatrix A β_r β_t).map Complex.ofReal * (Fᴴ * Matrix.diagonal dInv * F)) := by
        rw [hprod, Matrix.mul_one]
    _ = (((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal *
          (credXMatrix A β_r β_t).map Complex.ofReal) * (Fᴴ * Matrix.diagonal dInv * F) := by
        simp only [Matrix.mul_assoc]
    _ = Fᴴ * Matrix.diagonal dInv * F := by rw [hinv_real, Matrix.one_mul]

/-- **2D FFT frequency-domain formula for `credUpdateX`** (`method.tex`, lines 32–36, 57):
under periodic 2D BCCB assumptions on `A` (`0 ≤ β_r`, `0 < β_t`), the 2D unitary DFT of
`credUpdateX A b β_r β_t r t lamT lamR` is computed frequency-by-frequency via division by
`(β_r / β_t) * ‖aHat k‖ ^ 2 + 1`. -/
theorem unitaryDFT2DFlat_mulVec_credUpdateX [NeZero nr] [NeZero nc]
    (A : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℝ) (b : EuclideanSpace ℝ (Fin (nr * nc)))
    {β_r β_t : ℝ} (hβr : 0 ≤ β_r) (hβt : 0 < β_t)
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (r t lamT lamR : EuclideanSpace ℝ (Fin (nr * nc))) (k : Fin (nr * nc)) :
    let F := Matrix.unitaryDFT2DFlat nr nc
    let aHat : Fin (nr * nc) → ℂ := fun j ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D nr nc *ᵥ (fun p ↦ (A (finProdFinEquiv p)
        (finProdFinEquiv (0, 0)) : ℂ))) (finProdFinEquiv.symm j)
    (F *ᵥ (fun j ↦ (credUpdateX A b β_r β_t r t lamT lamR j : ℂ))) k =
      ((1 / ((β_r / β_t) * ‖aHat k‖ ^ 2 + 1) : ℝ) : ℂ) *
        (F *ᵥ (fun j ↦ (credHalfX A b β_r β_t r t lamT lamR j : ℂ))) k := by
  intro F aHat
  let h : Fin (nr * nc) → ℂ := fun j ↦ (credHalfX A b β_r β_t r t lamT lamR j : ℂ)
  have hx : (fun j ↦ (credUpdateX A b β_r β_t r t lamT lamR j : ℂ)) =
      (((credXMatrix A β_r β_t)⁻¹).map Complex.ofReal) *ᵥ h := by
    ext j
    rw [credUpdateX_def, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, h]
  rw [hx, Matrix.mulVec_mulVec,
    nonsing_inv_credXMatrix_map_ofReal_eq_unitaryDFT2DFlat A hβr hβt hA,
    ← Matrix.mul_assoc F, ← Matrix.mul_assoc F,
    Matrix.unitaryDFT2DFlat_mul_conjTranspose, Matrix.one_mul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]

/-- Non-trivial 2D-BCCB FFT witness on `Fin (2 * 2)`: exhibits a non-diagonal real 2D BCCB blur
operator `A` whose `credXMatrix A 2 1` is simultaneously BCCB and diagonalized by
`Matrix.unitaryDFT2DFlat 2 2`. -/
theorem exists_bccb_credXMatrix_fft_witness :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      A ≠ 0 ∧ (∀ c : ℝ, A ≠ c • 1) ∧
      Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A) ∧
      Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (credXMatrix A 2 1)) ∧
      ∃ aHat : Fin (2 * 2) → ℂ,
        ((credXMatrix A 2 1)⁻¹).map Complex.ofReal =
          (Matrix.unitaryDFT2DFlat 2 2)ᴴ *
            Matrix.diagonal (fun k ↦ ((1 / ((2 / 1 : ℝ) * ‖aHat k‖ ^ 2 + 1) : ℝ) : ℂ)) *
            Matrix.unitaryDFT2DFlat 2 2 := by
  let ker : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 2 else if p = (0, 1) then 1 else 0
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.bccb2D ker)
  have hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A) := by
    have heq : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A = Matrix.bccb2D ker := by
      ext p q; simp [A]
    rw [heq]; exact Matrix.isBCCB2D_bccb2D ker
  have hne0 : A ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 (finProdFinEquiv (0, 0))) (finProdFinEquiv (0, 0))
    simp [A, ker] at h
  have hne_smul : ∀ c : ℝ, A ≠ c • 1 := fun c hc ↦ by
    have h := congrFun (congrFun hc (finProdFinEquiv (0, 1))) (finProdFinEquiv (0, 0))
    have hneq : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) ≠
        finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) :=
      finProdFinEquiv.injective.ne (by decide)
    have hp01 : ((0 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) := by decide
    simp [A, ker, hneq, hp01] at h
  refine ⟨A, hne0, hne_smul, hA, isBCCB2D_credXMatrix A 2 1 hA, _,
    nonsing_inv_credXMatrix_map_ofReal_eq_unitaryDFT2DFlat A (by norm_num) (by norm_num) hA⟩

end PeriodicFFT

/-! ### 4. Printed Algorithm 1 divergence disproof (`method.tex`, lines 48, 52) -/

section PrintedStepDivergence

private lemma credPrintedStep_fin2_axis (s : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (hs1 : s.2.1 1 = 0 ∧ s.2.2.1 1 = 0 ∧ s.2.2.2.1 1 = 0 ∧ s.2.2.2.2 1 = 0) :
    let s' := credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1 s
    let zr := s'.1 0 - 2 + s.2.2.2.2 0
    (s'.1 1 = 0 ∧ s'.2.1 1 = 0 ∧ s'.2.2.1 1 = 0 ∧ s'.2.2.2.1 1 = 0 ∧ s'.2.2.2.2 1 = 0) ∧
    s'.1 0 = (2 + s.2.1 0 + s.2.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2 0) / 2 ∧
    s'.2.2.1 0 = (s'.1 0 + s.2.2.2.1 0) / 2 ∧
    s'.2.1 0 = (if zr ^ 2 ≤ 1 then zr else if 0 ≤ zr then 1 else -1) ∧
    s'.2.2.2.2 0 = s.2.2.2.2 0 + s'.2.1 0 - s'.1 0 + 2 ∧
    s'.2.2.2.1 0 = s.2.2.2.1 0 - s'.1 0 + s'.2.2.1 0 := by
  intro s' zr
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  rcases hs1 with ⟨hr1, ht1, hlt1, hlr1⟩
  have hmat : credXMatrix A 1 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [credXMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hmat_inv : (credXMatrix A 1 1)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hmat]; refine Matrix.inv_eq_left_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hx_eq : ∀ i : Fin 2, s'.1 i =
      (1 / 2 : ℝ) * ((b i + s.2.1 i - s.2.2.2.2 i) + (s.2.2.1 i - s.2.2.2.1 i)) := fun i ↦ by
    change credUpdateX A b 1 1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 i = _
    rw [credUpdateX_def, credHalfX_def, hmat_inv, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp [A, Matrix.toLpLin_one]
  have hx1 : s'.1 1 = 0 := by
    rw [hx_eq 1, hr1, ht1, hlt1, hlr1]; simp [b, EuclideanSpace.single]
  have hx0 : s'.1 0 = (2 + s.2.1 0 + s.2.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2 0) / 2 := by
    rw [hx_eq 0]; simp [b, EuclideanSpace.single]; ring
  have ht_eq : ∀ i : Fin 2, s'.2.2.1 i = (1 / 2 : ℝ) * (s'.1 i + s.2.2.2.1 i) := fun i ↦ by
    change credFixedPointMap f 1 s'.1 s.2.2.2.1 s.2.2.1 i = _
    rw [credFixedPointMap_def]; simp [f]; ring
  have ht1' : s'.2.2.1 1 = 0 := by rw [ht_eq 1, hx1, hlt1]; ring
  have ht0 : s'.2.2.1 0 = (s'.1 0 + s.2.2.2.1 0) / 2 := by rw [ht_eq 0]; ring
  let zvec := Matrix.toEuclideanLin A s'.1 - b + (1 / 1 : ℝ) • s.2.2.2.2
  have hzvec1 : zvec 1 = 0 := by
    simp [zvec, A, b, Matrix.toLpLin_one, hx1, hlr1, EuclideanSpace.single]
  have hzvec0 : zvec 0 = zr := by
    simp [zvec, zr, A, b, Matrix.toLpLin_one, EuclideanSpace.single]
  have hznorm_sq : ‖zvec‖ ^ 2 = zr ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hzvec0, hzvec1]
    simp [Real.norm_eq_abs, sq_abs]
  have hznorm : ‖zvec‖ = |zr| := by
    rw [← Real.sqrt_sq (norm_nonneg zvec), hznorm_sq, Real.sqrt_sq_eq_abs]
  have hr_eq : s'.2.1 = ballProj 1 zvec := by
    change credUpdateR A b 1 1 s'.1 s.2.2.2.2 = ballProj 1 zvec
    rw [credUpdateR_def]
  have hr1' : s'.2.1 1 = 0 := by
    rw [hr_eq, ballProj_def]
    split_ifs <;> simp [hzvec1]
  have hr0 : s'.2.1 0 = if zr ^ 2 ≤ 1 then zr else if 0 ≤ zr then 1 else -1 := by
    rw [hr_eq, ballProj_def, hznorm_sq]
    split_ifs with hle hpos
    · exact hzvec0
    · have hzr_pos : 0 < zr := by nlinarith
      simp [hzvec0, hznorm, Real.sqrt_one, abs_of_pos hzr_pos, hzr_pos.ne']
    · have hzr_neg : zr < 0 := lt_of_not_ge hpos
      simp [hzvec0, hznorm, Real.sqrt_one, abs_of_neg hzr_neg, div_neg_eq_neg_div, hzr_neg.ne]
  have hlr1' : s'.2.2.2.2 1 = 0 := by
    change credPrintedDualUpdateR A b 1 s'.1 s'.2.1 s.2.2.2.2 1 = 0
    rw [credPrintedDualUpdateR_def]
    simp [hlr1, hr1', A, b, Matrix.toLpLin_one, hx1, EuclideanSpace.single]
  have hlt1' : s'.2.2.2.1 1 = 0 := by
    change credPrintedDualUpdateT 1 s'.1 s'.2.2.1 s.2.2.2.1 1 = 0
    rw [credPrintedDualUpdateT_def]; simp [hlt1, hx1, ht1']
  have hlr0 : s'.2.2.2.2 0 = s.2.2.2.2 0 + s'.2.1 0 - s'.1 0 + 2 := by
    change credPrintedDualUpdateR A b 1 s'.1 s'.2.1 s.2.2.2.2 0 = _
    rw [credPrintedDualUpdateR_def]; simp [A, b, Matrix.toLpLin_one, EuclideanSpace.single]; ring
  have hlt0 : s'.2.2.2.1 0 = s.2.2.2.1 0 - s'.1 0 + s'.2.2.1 0 := by
    change credPrintedDualUpdateT 1 s'.1 s'.2.2.1 s.2.2.2.1 0 = _
    rw [credPrintedDualUpdateT_def]; simp; ring
  exact ⟨⟨hx1, hr1', ht1', hlt1', hlr1'⟩, hx0, ht0, hr0, hlr0, hlt0⟩

private lemma credPrintedStep_fin2_smul_e0 (x r t lt lr x' r' t' lt' lr' : ℝ)
    (hx' : x' = (2 + r + t - lt - lr) / 2) (ht' : t' = (x' + lt) / 2)
    (hr' : r' = if (x' - 2 + lr) ^ 2 ≤ 1 then x' - 2 + lr else if 0 ≤ x' - 2 + lr then 1 else -1)
    (hlr' : lr' = lr + r' - x' + 2) (hlt' : lt' = lt - x' + t') :
    credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1
        (x • EuclideanSpace.single 0 (1 : ℝ), r • EuclideanSpace.single 0 (1 : ℝ),
          t • EuclideanSpace.single 0 (1 : ℝ), lt • EuclideanSpace.single 0 (1 : ℝ),
          lr • EuclideanSpace.single 0 (1 : ℝ)) =
      (x' • EuclideanSpace.single 0 (1 : ℝ), r' • EuclideanSpace.single 0 (1 : ℝ),
        t' • EuclideanSpace.single 0 (1 : ℝ), lt' • EuclideanSpace.single 0 (1 : ℝ),
        lr' • EuclideanSpace.single 0 (1 : ℝ)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let s := (x • e0, r • e0, t • e0, lt • e0, lr • e0)
  have hs1 : s.2.1 1 = 0 ∧ s.2.2.1 1 = 0 ∧ s.2.2.2.1 1 = 0 ∧ s.2.2.2.2 1 = 0 := by
    simp [s, e0, EuclideanSpace.single]
  obtain ⟨⟨hx1, hr1, ht1, hlt1, hlr1⟩, hx0, ht0, hr0, hlr0, hlt0⟩ :=
    credPrintedStep_fin2_axis s hs1
  have hs0 : s.2.1 0 = r ∧ s.2.2.1 0 = t ∧ s.2.2.2.1 0 = lt ∧ s.2.2.2.2 0 = lr := by
    simp [s, e0, EuclideanSpace.single]
  rw [hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2] at hx0
  have hx_eq :
      (credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1 s).1 0 = x' := by linarith
  simp only [hs0.2.2.1, hs0.2.2.2] at ht0 hr0 hlr0 hlt0
  rw [hx_eq] at ht0 hr0 hlr0 hlt0
  have ht_eq :
      (credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1 s).2.2.1 0 = t' := by linarith
  have hr_eq :
      (credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1 s).2.1 0 = r' := by
    rw [hr0, hr']
  rw [hr_eq] at hlr0
  rw [ht_eq] at hlt0
  have hlr_eq :
      (credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1 s).2.2.2.2 0 = lr' := by linarith
  have hlt_eq :
      (credPrintedStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 1 1 1 s).2.2.2.1 0 = lt' := by linarith
  ext i <;> fin_cases i <;>
    simp [s, hx_eq, hx1, hr_eq, hr1, ht_eq, ht1, hlt_eq, hlt1, hlr_eq, hlr1,
      e0, EuclideanSpace.single]

/-- **Divergence disproof for Algorithm 1's printed dual signs** (`method.tex`, lines 48 and 52):
on `EuclideanSpace ℝ (Fin 2)` with `A = 1`, `b = 2 • e₀`, `δ = 1`, `β_r = β_t = 1`, and `f = 0`
(so `f` is `ContDiff ℝ ⊤`, globally homogeneous, `0`-Lipschitz, with symmetric derivative and
strongly convex `redFunctional`, and the 1-step `t`-update coincides with `credExactUpdateT`),
`e₀` is a CRED minimizer (`IsCredMin`) and admits a KKT saddle point, yet starting from Line 1
(`credInit A b 0 0`), the printed iteration `credPrintedStep` diverges with `(x^k) 0 → +∞` and
fails to converge to any point. -/
theorem errata_credPrintedStep_diverges_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let δ : ℝ := 1
    let β_r : ℝ := 1
    let β_t : ℝ := 1
    let s₀ := credInit A b 0 0
    ContDiff ℝ ⊤ f ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), IsLocallyHomogeneousAt f x) ∧
    LipschitzWith 1 f ∧
    ConvexOn ℝ Set.univ (redFunctional f) ∧
    IsCredMin A b f δ e0 ∧
    IsCredAugLagSaddlePoint A b f δ β_r β_t e0 (-e0) e0 e0 (-e0) ∧
    Tendsto (fun k : ℕ ↦ ((credPrintedStep A b f δ β_r β_t)^[k] s₀).1 0) atTop atTop ∧
    ∀ xLim : EuclideanSpace ℝ (Fin 2),
      ¬ Tendsto (fun k : ℕ ↦ ((credPrintedStep A b f δ β_r β_t)^[k] s₀).1) atTop (𝓝 xLim) := by
  intro A e0 b f δ β_r β_t s₀
  have hlip : LipschitzWith 1 f := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simp [f]
  have hconv : ConvexOn ℝ Set.univ (redFunctional f) :=
    convexOn_redFunctional_of_lipschitzWith_one (Df := fun _ ↦ 0)
      (fun x ↦ hasFDerivAt_const 0 x) (fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ by simp [f]⟩)
      (fun _ u v ↦ by simp) hlip
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt (redFunctional f) x x := fun x ↦ by
    simpa [f, sub_zero] using hasGradientAt_redFunctional (f := f) (Df := 0)
      (hasFDerivAt_const 0 x) ⟨1, zero_lt_one, fun c _ ↦ by simp [f]⟩ (fun u v ↦ by simp)
  have hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t e0 (-e0) e0 e0 (-e0) := by
    refine (isCredAugLagSaddlePoint_iff_kkt A b (by norm_num) (by norm_num) hconv
      e0 (-e0) e0 e0 (-e0)).mpr ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [A, Matrix.toLpLin_one, LinearMap.id_apply, b]; module
    · simp [mem_discrepancyBall_iff, e0, PiLp.norm_single, δ]
    · simp only [A, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply]; module
    · exact fun t ↦ tangent_le_of_convexOn_of_hasGradientAt hconv (hgrad e0) t
    · intro y hy
      have hy0_sq : (y 0) ^ 2 ≤ 1 := by
        have hnorm : ‖y‖ ^ 2 ≤ 1 := (mem_discrepancyBall_iff).mp hy
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
        have h1 : 0 ≤ ‖y 1‖ ^ 2 := sq_nonneg _
        have h0 : ‖y 0‖ ^ 2 = (y 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        linarith
      have hy0_ge : -1 ≤ y 0 := by nlinarith
      have hinner : ⟪-e0, y - (-e0)⟫_ℝ = -(y 0 + 1) := by
        rw [inner_neg_left, inner_sub_right, inner_neg_right, sub_neg_eq_add,
          real_inner_self_eq_norm_sq, show ‖e0‖ ^ 2 = 1 by simp [e0, PiLp.norm_single],
          show ⟪e0, y⟫_ℝ = y 0 by simp [e0, EuclideanSpace.inner_single_left]]
      rw [hinner]; linarith
  let T := credPrintedStep A b f δ β_r β_t
  let seq := fun k : ℕ ↦ T^[k] s₀
  have haxis : ∀ s, (s.2.1 1 = 0 ∧ s.2.2.1 1 = 0 ∧ s.2.2.2.1 1 = 0 ∧ s.2.2.2.2 1 = 0) →
      let s' := T s
      let zr := s'.1 0 - 2 + s.2.2.2.2 0
      (s'.1 1 = 0 ∧ s'.2.1 1 = 0 ∧ s'.2.2.1 1 = 0 ∧ s'.2.2.2.1 1 = 0 ∧ s'.2.2.2.2 1 = 0) ∧
      s'.1 0 = (2 + s.2.1 0 + s.2.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2 0) / 2 ∧
      s'.2.2.1 0 = (s'.1 0 + s.2.2.2.1 0) / 2 ∧
      s'.2.1 0 = (if zr ^ 2 ≤ 1 then zr else if 0 ≤ zr then 1 else -1) ∧
      s'.2.2.2.2 0 = s.2.2.2.2 0 + s'.2.1 0 - s'.1 0 + 2 ∧
      s'.2.2.2.1 0 = s.2.2.2.1 0 - s'.1 0 + s'.2.2.1 0 := by
    intro s hs1
    dsimp only [T, A, b, f, e0, δ, β_r, β_t]
    exact credPrintedStep_fin2_axis s hs1
  have hsmul : ∀ x r t lt lr x' r' t' lt' lr' : ℝ,
      x' = (2 + r + t - lt - lr) / 2 → t' = (x' + lt) / 2 →
      r' = (if (x' - 2 + lr) ^ 2 ≤ 1 then x' - 2 + lr else if 0 ≤ x' - 2 + lr then 1 else -1) →
      lr' = lr + r' - x' + 2 → lt' = lt - x' + t' →
      T (x • e0, r • e0, t • e0, lt • e0, lr • e0) =
        (x' • e0, r' • e0, t' • e0, lt' • e0, lr' • e0) := by
    intro x r t lt lr x' r' t' lt' lr' hx' ht' hr' hlr' hlt'
    dsimp only [T, A, b, f, e0, δ, β_r, β_t]
    exact credPrintedStep_fin2_smul_e0 x r t lt lr x' r' t' lt' lr' hx' ht' hr' hlr' hlt'
  have hs0_smul :
      s₀ = ((0 : ℝ) • e0, (2 : ℝ) • e0, (0 : ℝ) • e0, (0 : ℝ) • e0, (0 : ℝ) • e0) := by
    simp [s₀, credInit_def, b]
  have hstep1 :
      seq 1 = ((2 : ℝ) • e0, (0 : ℝ) • e0, (1 : ℝ) • e0, (-1 : ℝ) • e0, (0 : ℝ) • e0) := by
    rw [show seq 1 = T s₀ from congrFun (Function.iterate_one T) s₀, hs0_smul]
    exact hsmul 0 2 0 0 0 2 0 1 (-1) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hstep2 : seq 2 =
      ((2 : ℝ) • e0, (0 : ℝ) • e0, (1 / 2 : ℝ) • e0, (-5 / 2 : ℝ) • e0, (0 : ℝ) • e0) := by
    rw [show seq 2 = T (seq 1) from Function.iterate_succ_apply' T 1 s₀, hstep1]
    exact hsmul 2 0 1 (-1) 0 2 0 (1 / 2) (-5 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep3 : seq 3 =
      ((5 / 2 : ℝ) • e0, (1 / 2 : ℝ) • e0, (0 : ℝ) • e0, (-5 : ℝ) • e0, (0 : ℝ) • e0) := by
    rw [show seq 3 = T (seq 2) from Function.iterate_succ_apply' T 2 s₀, hstep2]
    exact hsmul 2 0 (1 / 2) (-5 / 2) 0 (5 / 2) (1 / 2) 0 (-5) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep4 : seq 4 =
      ((15 / 4 : ℝ) • e0, (1 : ℝ) • e0, (-5 / 8 : ℝ) • e0, (-75 / 8 : ℝ) • e0,
        (-3 / 4 : ℝ) • e0) := by
    rw [show seq 4 = T (seq 3) from Function.iterate_succ_apply' T 3 s₀, hstep3]
    exact hsmul (5 / 2) (1 / 2) 0 (-5) 0 (15 / 4) 1 (-5 / 8) (-75 / 8)
      (-3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hinv : ∀ m : ℕ,
      (seq (m + 4)).2.1 1 = 0 ∧ (seq (m + 4)).2.2.1 1 = 0 ∧ (seq (m + 4)).2.2.2.1 1 = 0 ∧
        (seq (m + 4)).2.2.2.2 1 = 0 ∧ (seq (m + 4)).2.1 0 = 1 ∧ (seq (m + 4)).2.2.1 0 ≤ 0 ∧
        (seq (m + 4)).2.2.2.2 0 ≤ 0 ∧
        8 + 3 * (m : ℝ) ≤ (seq (m + 4)).2.2.2.2 0 - (seq (m + 4)).2.2.2.1 0 ∧
        8 + 3 * (m : ℝ) ≤ (seq (m + 4)).2.2.1 0 + (seq (m + 4)).2.2.2.2 0 -
          (seq (m + 4)).2.2.2.1 0 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.zero_add, hstep4]
      simp [e0, EuclideanSpace.single]; norm_num
    | succ m ih =>
      rcases ih with ⟨hr1, ht1, hlt1, hlr1, hr0, ht0, hlr0, hd, htd⟩
      obtain ⟨⟨_, hr1', ht1', hlt1', hlr1'⟩, hx0', ht0', hr0', hlr0', hlt0'⟩ :=
        haxis (seq (m + 4)) ⟨hr1, ht1, hlt1, hlr1⟩
      have hsucc : seq (m + 1 + 4) = T (seq (m + 4)) := by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega]
        exact Function.iterate_succ_apply' T _ s₀
      rw [← hsucc] at hr1' ht1' hlt1' hlr1' hx0' ht0' hr0' hlr0' hlt0'
      rw [hr0] at hx0'
      have hzr_ge : 2 ≤ (seq (m + 1 + 4)).1 0 - 2 + (seq (m + 4)).2.2.2.2 0 := by
        linarith only [hx0', htd, show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hr0_eq : (seq (m + 1 + 4)).2.1 0 = 1 := by
        have hnot : ¬ ((seq (m + 1 + 4)).1 0 - 2 + (seq (m + 4)).2.2.2.2 0) ^ 2 ≤ 1 := by
          nlinarith only [hzr_ge]
        have hpos : 0 ≤ (seq (m + 1 + 4)).1 0 - 2 + (seq (m + 4)).2.2.2.2 0 := by
          linarith only [hzr_ge]
        simp [hr0', hnot, hpos]
      have hht : (seq (m + 1 + 4)).2.2.1 0 ≤ 0 := by
        linarith only [hx0', ht0', ht0, hd, show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hhlr : (seq (m + 1 + 4)).2.2.2.2 0 ≤ 0 := by
        linarith only [hx0', hlr0', hr0_eq, hlr0, htd, show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      have hhtd : 8 + 3 * ((m + 1 : ℕ) : ℝ) ≤ (seq (m + 1 + 4)).2.2.1 0 +
          (seq (m + 1 + 4)).2.2.2.2 0 - (seq (m + 1 + 4)).2.2.2.1 0 := by
        linarith only [hm1, hlr0', hlt0', hr0_eq, hd]
      have hhd : 8 + 3 * ((m + 1 : ℕ) : ℝ) ≤ (seq (m + 1 + 4)).2.2.2.2 0 -
          (seq (m + 1 + 4)).2.2.2.1 0 := by
        linarith only [hhtd, hht]
      exact ⟨hr1', ht1', hlt1', hlr1', hr0_eq, hht, hhlr, hhd, hhtd⟩
  have hdiv : Tendsto (fun k : ℕ ↦ (seq k).1 0) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 5]
    have hlow : ∀ m : ℕ, (3 * (m : ℝ) + 11) / 2 ≤ (seq (m + 5)).1 0 := fun m ↦ by
      have hax := hinv m
      obtain ⟨_, hx0', _, _, _, _⟩ := haxis (seq (m + 4))
        ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1⟩
      have hs5 : seq (m + 5) = T (seq (m + 4)) := by
        rw [show m + 5 = (m + 4) + 1 by omega]
        exact Function.iterate_succ_apply' T _ s₀
      rw [← hs5, hax.2.2.2.2.1] at hx0'
      linarith only [hx0', hax.2.2.2.2.2.2.1, hax.2.2.2.2.2.2.2.2]
    have hlin : Tendsto (fun m : ℕ ↦ (3 * (m : ℝ) + 11) / 2) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max 0 B), fun m hm ↦ ?_⟩
      have hm_le : B ≤ (m : ℝ) := (le_max_right 0 B).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast hm))
      linarith only [hm_le]
    exact tendsto_atTop_mono hlow hlin
  refine ⟨contDiff_const, fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ by simp [f]⟩, hlip, hconv,
    isCredMin_of_isCredAugLagSaddlePoint A b f hsaddle, hsaddle, hdiv, fun xLim hlim ↦ ?_⟩
  have hc0 : Tendsto (fun k : ℕ ↦ (seq k).1 0) atTop (𝓝 (xLim 0)) :=
    ((continuous_apply 0).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).continuousAt.tendsto.comp hlim
  exact not_tendsto_atTop_of_tendsto_nhds hc0 hdiv

end PrintedStepDivergence

end ConstrainedRED

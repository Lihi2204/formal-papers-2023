module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Simplicial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2302_10573.Multiobjective
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# MVSK Portfolio Selection Model, Higher Moments, and Linear Scalarization

Formalization of Sections 2.1-2.3 and 3 (preamble) of Andries Steenkamp,
*Convex scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1` (`MVSK.tex:363-496`).

## Main declarations

- **Domains**: `Papers.arxiv_2302_10573.portfolioSimplex`,
  `Papers.arxiv_2302_10573.portfolioBox`, `Papers.arxiv_2302_10573.portfolioCube`,
  with bridges to `Multiobjective.stdSimplexSet`, convexity, compactness, and nonemptiness.
- **Returns, moments, and moment matrices**: `Papers.arxiv_2302_10573.expectedReturn`,
  `Papers.arxiv_2302_10573.centralizedReturn`, `Papers.arxiv_2302_10573.meanObj`,
  `Papers.arxiv_2302_10573.momentObj`, `Papers.arxiv_2302_10573.covMatrix`,
  `Papers.arxiv_2302_10573.skewMatrix`, `Papers.arxiv_2302_10573.kurtMatrix`,
  matrix-form identities (`momentObj_two_eq_quad`, `momentObj_three_eq_tensor`,
  `momentObj_four_eq_tensor`), `covMatrix_posSemidef`, `kurtMatrix_posSemidef`, convexity of
  `f_1, f_2, f_4`, and non-convexity of `-f_3` (`skewness_nonconvex_witness`).
- **MVSK and linear scalarization**: `Papers.arxiv_2302_10573.mvskMinObj`,
  `Papers.arxiv_2302_10573.MvskParetoOptimal`, `Papers.arxiv_2302_10573.scalarizedMvsk`,
  neatness, local Pareto efficiency, and positive weight scaling invariance.

## Source correspondence

- `MVSK.tex:367-382`: `portfolioSimplex`, `portfolioBox`, `portfolioCube`.
- `MVSK.tex:389-419`: `expectedReturn`, `centralizedReturn`, `meanObj`, `momentObj`,
  `covMatrix`, `skewMatrix`, `kurtMatrix`, PSD and convexity properties.
- `MVSK.tex:423-486`: `mvskMinObj`, `MvskParetoOptimal`,
  `scalarizedMvsk`, `scalarizedMvsk_neat_of_pos`, `scalarizedMvsk_isLocallyEfficient_of_pos`,
  `scalarizedMvsk_isMinOn_smul_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_10573

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Portfolio Optimization Domains: Simplex and Cube -/

section PortfolioDomains

/-- Standard portfolio simplex `Δ^n = {w ∈ ℝ^n | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}`
(`MVSK.tex:371`) in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def portfolioSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Definitional equality for `portfolioSimplex`. -/
theorem portfolioSimplex_def (n : ℕ) :
    portfolioSimplex n = {w : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := rfl

/-- Membership characterization for `portfolioSimplex`. -/
@[simp]
theorem mem_portfolioSimplex_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ portfolioSimplex n ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Bridge identifying `portfolioSimplex n` with the preimage of
`Multiobjective.stdSimplexSet n` under `WithLp.ofLp`. -/
theorem portfolioSimplex_eq_preimage_stdSimplexSet (n : ℕ) :
    portfolioSimplex n =
      (WithLp.equiv 2 (Fin n → ℝ)) ⁻¹' Multiobjective.stdSimplexSet n := rfl

/-- Every coordinate of `w ∈ portfolioSimplex n` lies in `[0, 1]` (`MVSK.tex:371`). -/
theorem mem_portfolioSimplex_Icc {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ portfolioSimplex n) (i : Fin n) : w i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hw.1 i, ?_⟩
  calc w i ≤ ∑ j : Fin n, w j :=
        Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
    _ = 1 := hw.2

/-- Convexity of `portfolioSimplex n`. -/
theorem convex_portfolioSimplex (n : ℕ) : Convex ℝ (portfolioSimplex n) := by
  rw [portfolioSimplex_eq_preimage_stdSimplexSet]
  exact (Multiobjective.convex_stdSimplexSet n).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

/-- Compactness of `portfolioSimplex n`. -/
theorem isCompact_portfolioSimplex (n : ℕ) : IsCompact (portfolioSimplex n) := by
  rw [portfolioSimplex_eq_preimage_stdSimplexSet]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
    (Multiobjective.isCompact_stdSimplexSet n)

/-- `portfolioSimplex n` is nonempty if and only if `0 < n`. -/
theorem portfolioSimplex_nonempty_iff {n : ℕ} : (portfolioSimplex n).Nonempty ↔ 0 < n := by
  refine ⟨fun ⟨w, hw⟩ ↦ Multiobjective.stdSimplexSet_nonempty_iff.mp ⟨w.ofLp, hw⟩, fun hn ↦ ?_⟩
  obtain ⟨w, hw⟩ := Multiobjective.stdSimplexSet_nonempty_iff.mpr hn
  exact ⟨WithLp.toLp 2 w, hw⟩

/-- Bounded leverage box `[-B, B]^n` in `EuclideanSpace ℝ (Fin n)` (`MVSK.tex:381`). -/
@[expose] def portfolioBox (B : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ i, w i ∈ Set.Icc (-B) B}

/-- Definitional equality for `portfolioBox`. -/
theorem portfolioBox_def (B : ℝ) (n : ℕ) :
    portfolioBox B n = {w : EuclideanSpace ℝ (Fin n) | ∀ i, w i ∈ Set.Icc (-B) B} := rfl

/-- Membership characterization for `portfolioBox`. -/
@[simp]
theorem mem_portfolioBox_iff {B : ℝ} {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ portfolioBox B n ↔ ∀ i, w i ∈ Set.Icc (-B) B := Iff.rfl

/-- Coordinatewise bound `|w i| ≤ B` on `portfolioBox B n`. -/
theorem abs_le_of_mem_portfolioBox {B : ℝ} {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ portfolioBox B n) (i : Fin n) : |w i| ≤ B :=
  abs_le.mpr (hw i)

/-- Convexity of `portfolioBox B n`. -/
theorem convex_portfolioBox (B : ℝ) (n : ℕ) : Convex ℝ (portfolioBox B n) := by
  intro x hx y hy a b ha hb hab i
  refine ⟨?_, ?_⟩
  · calc -B = a * (-B) + b * (-B) := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc a * x i + b * y i ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = B := by rw [← add_mul, hab, one_mul]

/-- Compactness of `portfolioBox B n`. -/
theorem isCompact_portfolioBox (B : ℝ) (n : ℕ) : IsCompact (portfolioBox B n) := by
  have heq : portfolioBox B n =
      (WithLp.equiv 2 (Fin n → ℝ)) ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (-B) B := by
    ext w
    simp only [portfolioBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, WithLp.equiv_apply]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `portfolioBox B n` is nonempty when `0 ≤ B`. -/
theorem portfolioBox_nonempty_of_nonneg {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (portfolioBox B n).Nonempty :=
  ⟨0, fun _ ↦ ⟨neg_nonpos.mpr hB, hB⟩⟩

/-- Unit portfolio cube `[-1, 1]^n` (`MVSK.tex:381`), allowing short selling and leverage. -/
@[expose] def portfolioCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := portfolioBox 1 n

/-- Definitional equality for `portfolioCube`. -/
theorem portfolioCube_def (n : ℕ) : portfolioCube n = portfolioBox 1 n := rfl

/-- Membership characterization for `portfolioCube`. -/
@[simp]
theorem mem_portfolioCube_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ portfolioCube n ↔ ∀ i, w i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Absolute-value characterization for `portfolioCube`. -/
theorem mem_portfolioCube_iff_abs {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ portfolioCube n ↔ ∀ i, |w i| ≤ 1 := by
  simp only [mem_portfolioCube_iff, Set.mem_Icc, abs_le]

/-- Convexity of `portfolioCube n`. -/
theorem convex_portfolioCube (n : ℕ) : Convex ℝ (portfolioCube n) := convex_portfolioBox 1 n

/-- Compactness of `portfolioCube n`. -/
theorem isCompact_portfolioCube (n : ℕ) : IsCompact (portfolioCube n) := isCompact_portfolioBox 1 n

/-- Nonemptiness of `portfolioCube n` (`0 ∈ [-1, 1]^n`). -/
theorem portfolioCube_nonempty (n : ℕ) : (portfolioCube n).Nonempty :=
  portfolioBox_nonempty_of_nonneg zero_le_one n

/-- The standard simplex is contained in the unit cube (`MVSK.tex:371,381`). -/
theorem portfolioSimplex_subset_portfolioCube (n : ℕ) :
    portfolioSimplex n ⊆ portfolioCube n := fun _ hw i ↦ by
  have h := mem_portfolioSimplex_Icc hw i
  exact ⟨by linarith [h.1], h.2⟩

end PortfolioDomains

/-! ### 2. Returns, Centralization, Statistical Moments, and Moment Matrices -/

section MomentsAndTensors

/-- Vector of expected returns `M := E[Rtilde] = (E[Rtilde_i])_{i ∈ [n]}` (Eq. (12),
`MVSK.tex:390`). -/
@[expose] noncomputable def expectedReturn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∫ ω, Rtilde ω i ∂μ

/-- Definitional equality for `expectedReturn`. -/
theorem expectedReturn_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) :
    expectedReturn μ Rtilde = WithLp.toLp 2 fun i ↦ ∫ ω, Rtilde ω i ∂μ := rfl

/-- Coordinate evaluation of `expectedReturn`. -/
@[simp]
theorem expectedReturn_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    expectedReturn μ Rtilde i = ∫ ω, Rtilde ω i ∂μ := rfl

/-- When `Rtilde` is Bochner integrable, `expectedReturn μ Rtilde = ∫ ω, Rtilde ω ∂μ`. -/
theorem expectedReturn_eq_integral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {Rtilde : Ω → EuclideanSpace ℝ (Fin n)} (hR : Integrable Rtilde μ) :
    expectedReturn μ Rtilde = ∫ ω, Rtilde ω ∂μ := by
  ext i
  rw [expectedReturn_apply]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hR).trans rfl

/-- Centralized relative returns `R := Rtilde - M` (`MVSK.tex:395`). -/
@[expose] noncomputable def centralizedReturn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  Rtilde ω - expectedReturn μ Rtilde

/-- Definitional equality for `centralizedReturn`. -/
theorem centralizedReturn_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    centralizedReturn μ Rtilde ω = Rtilde ω - expectedReturn μ Rtilde := rfl

/-- Coordinate evaluation of `centralizedReturn`. -/
@[simp]
theorem centralizedReturn_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) (i : Fin n) :
    centralizedReturn μ Rtilde ω i = Rtilde ω i - ∫ ω', Rtilde ω' i ∂μ := rfl

/-- Each coordinate of `centralizedReturn μ Rtilde` has zero expectation (`MVSK.tex:403`). -/
theorem integral_centralizedReturn_coord_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Rtilde : Ω → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hRi : Integrable (fun ω ↦ Rtilde ω i) μ) :
    ∫ ω, centralizedReturn μ Rtilde ω i ∂μ = 0 := by
  simp only [centralizedReturn_apply]
  rw [integral_sub hRi (integrable_const _)]
  simp

/-- `centralizedReturn μ Rtilde` has zero Bochner expectation under integrability. -/
theorem integral_centralizedReturn_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Rtilde : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : Integrable Rtilde μ) :
    ∫ ω, centralizedReturn μ Rtilde ω ∂μ = 0 := by
  change ∫ ω, (Rtilde ω - expectedReturn μ Rtilde) ∂μ = 0
  rw [integral_sub hR (integrable_const _), expectedReturn_eq_integral hR]
  simp

/-- Centralization preserves `MemLp` on a finite measure space. -/
theorem memLp_centralizedReturn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ENNReal} {Rtilde : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : MemLp Rtilde p μ) : MemLp (centralizedReturn μ Rtilde) p μ :=
  hR.sub (memLp_const _)

/-- Mean portfolio return objective `f_1(w) = ⟨M, w⟩` (Eq. (13), `MVSK.tex:401`). -/
@[expose] noncomputable def meanObj {n : ℕ} (M w : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪M, w⟫

/-- Definitional equality for `meanObj`. -/
theorem meanObj_def {n : ℕ} (M w : EuclideanSpace ℝ (Fin n)) : meanObj M w = ⟪M, w⟫ := rfl

/-- Inner-product evaluation of `meanObj`. -/
@[simp]
theorem meanObj_apply {n : ℕ} (M w : EuclideanSpace ℝ (Fin n)) : meanObj M w = ⟪M, w⟫ := rfl

/-- Sum formula `meanObj M w = ∑ i, M i * w i`. -/
theorem meanObj_eq_sum {n : ℕ} (M w : EuclideanSpace ℝ (Fin n)) :
    meanObj M w = ∑ i : Fin n, M i * w i := by
  simp only [meanObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (w i) (M i)

/-- Dot-product formula `meanObj M w = M.ofLp ⬝ᵥ w.ofLp`. -/
theorem meanObj_eq_dotProduct {n : ℕ} (M w : EuclideanSpace ℝ (Fin n)) :
    meanObj M w = M.ofLp ⬝ᵥ w.ofLp := meanObj_eq_sum M w

/-- `k`-th central portfolio moment objective `f_k(w) = E[⟨R, w⟩^k]` (Eq. (14),
`MVSK.tex:405`), using `ProbabilityTheory.moment`. -/
@[expose] noncomputable def momentObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ProbabilityTheory.moment (fun ω ↦ ⟪R ω, w⟫) k μ

/-- Definitional equality for `momentObj`. -/
theorem momentObj_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    momentObj R μ k w = ProbabilityTheory.moment (fun ω ↦ ⟪R ω, w⟫) k μ := rfl

/-- Integral expression `momentObj R μ k w = ∫ ω, ⟪R ω, w⟫^k ∂μ`. -/
theorem momentObj_eq_integral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (k : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    momentObj R μ k w = ∫ ω, ⟪R ω, w⟫ ^ k ∂μ := rfl

/-- Kronecker flattening `u ⊗ v` indexed by `Fin n × Fin n` (`MVSK.tex:411-415`). -/
@[expose] def kronVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : Fin n × Fin n → ℝ :=
  fun ij ↦ u ij.1 * v ij.2

/-- Definitional equality for `kronVec`. -/
theorem kronVec_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    kronVec u v = fun ij ↦ u ij.1 * v ij.2 := rfl

/-- Entry evaluation of `kronVec`. -/
@[simp]
theorem kronVec_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (ij : Fin n × Fin n) :
    kronVec u v ij = u ij.1 * v ij.2 := rfl

/-- Covariance matrix `V = E[R R^T] ∈ ℝ^{n × n}` (`MVSK.tex:415`). -/
@[expose] noncomputable def covMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, R ω i * R ω j ∂μ

/-- Definitional equality for `covMatrix`. -/
theorem covMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    covMatrix R μ = Matrix.of fun i j ↦ ∫ ω, R ω i * R ω j ∂μ := rfl

/-- Entry evaluation of `covMatrix`. -/
@[simp]
theorem covMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (i j : Fin n) :
    covMatrix R μ i j = ∫ ω, R ω i * R ω j ∂μ := rfl

/-- For `R = centralizedReturn μ Rtilde`, `covMatrix R μ i j` equals
`ProbabilityTheory.covariance (fun ω ↦ Rtilde ω i) (fun ω ↦ Rtilde ω j) μ`. -/
theorem covMatrix_centralizedReturn_eq_covariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} (Rtilde : Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    covMatrix (centralizedReturn μ Rtilde) μ i j =
      ProbabilityTheory.covariance (fun ω ↦ Rtilde ω i) (fun ω ↦ Rtilde ω j) μ := rfl

/-- Skewness tensor matrix `S = E[(R ⊗ R) R^T] ∈ ℝ^{(n × n) × n}` (`MVSK.tex:415`). -/
@[expose] noncomputable def skewMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    Matrix (Fin n × Fin n) (Fin n) ℝ :=
  Matrix.of fun ij k ↦ ∫ ω, R ω ij.1 * R ω ij.2 * R ω k ∂μ

/-- Definitional equality for `skewMatrix`. -/
theorem skewMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    skewMatrix R μ = Matrix.of fun ij k ↦ ∫ ω, R ω ij.1 * R ω ij.2 * R ω k ∂μ := rfl

/-- Entry evaluation of `skewMatrix`. -/
@[simp]
theorem skewMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (ij : Fin n × Fin n) (k : Fin n) :
    skewMatrix R μ ij k = ∫ ω, R ω ij.1 * R ω ij.2 * R ω k ∂μ := rfl

/-- Kurtosis tensor matrix `K = E[(R ⊗ R)(R ⊗ R)^T] ∈ ℝ^{(n × n) × (n × n)}` (`MVSK.tex:415`). -/
@[expose] noncomputable def kurtMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun ij kl ↦ ∫ ω, R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2 ∂μ

/-- Definitional equality for `kurtMatrix`. -/
theorem kurtMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    kurtMatrix R μ = Matrix.of fun ij kl ↦
      ∫ ω, R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2 ∂μ := rfl

/-- Entry evaluation of `kurtMatrix`. -/
@[simp]
theorem kurtMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (ij kl : Fin n × Fin n) :
    kurtMatrix R μ ij kl = ∫ ω, R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2 ∂μ := rfl

private lemma memLp_coord_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {p : ENNReal} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R p μ) (i : Fin n) :
    MemLp (fun ω ↦ R ω i) p μ :=
  hR.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma integrable_abs_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ) (i : Fin n) :
    Integrable (fun ω ↦ |R ω i| ^ k) μ := by
  have hi := (memLp_coord_of_memLp hR i).integrable_norm_pow (by omega)
  simpa only [Real.norm_eq_abs] using hi

private lemma integrable_mul2_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 2 μ) (i j : Fin n) :
    Integrable (fun ω ↦ R ω i * R ω j) μ := by
  have hi := integrable_abs_pow_of_memLp (by decide) hR i
  have hj := integrable_abs_pow_of_memLp (by decide) hR j
  have hm : AEStronglyMeasurable (fun ω ↦ R ω i * R ω j) μ :=
    (memLp_coord_of_memLp hR i).aestronglyMeasurable.mul
      (memLp_coord_of_memLp hR j).aestronglyMeasurable
  refine (hi.add hj).mono hm (ae_of_all μ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  calc |R ω i| * |R ω j| ≤ |R ω i| ^ 2 + |R ω j| ^ 2 := by
        nlinarith [sq_nonneg (|R ω i| - |R ω j|), abs_nonneg (R ω i), abs_nonneg (R ω j)]
    _ ≤ |(|R ω i| ^ 2 + |R ω j| ^ 2)| := le_abs_self _

private lemma integrable_mul3_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 3 μ) (i j k : Fin n) :
    Integrable (fun ω ↦ R ω i * R ω j * R ω k) μ := by
  have hi := integrable_abs_pow_of_memLp (by decide) hR i
  have hj := integrable_abs_pow_of_memLp (by decide) hR j
  have hk := integrable_abs_pow_of_memLp (by decide) hR k
  have hm : AEStronglyMeasurable (fun ω ↦ R ω i * R ω j * R ω k) μ :=
    ((memLp_coord_of_memLp hR i).aestronglyMeasurable.mul
      (memLp_coord_of_memLp hR j).aestronglyMeasurable).mul
      (memLp_coord_of_memLp hR k).aestronglyMeasurable
  refine ((hi.add hj).add hk).mono hm (ae_of_all μ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  let a := |R ω i|
  let b := |R ω j|
  let c := |R ω k|
  let m := max a (max b c)
  have hm_pow : m ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    dsimp only [m]
    by_cases h1 : b ≤ c
    · rw [max_eq_right h1]
      by_cases h2 : a ≤ c
      · rw [max_eq_right h2]; linarith [pow_nonneg (abs_nonneg (R ω i)) 3,
          pow_nonneg (abs_nonneg (R ω j)) 3]
      · rw [max_eq_left (le_of_not_ge h2)]; linarith [pow_nonneg (abs_nonneg (R ω j)) 3,
          pow_nonneg (abs_nonneg (R ω k)) 3]
    · rw [max_eq_left (le_of_not_ge h1)]
      by_cases h2 : a ≤ b
      · rw [max_eq_right h2]; linarith [pow_nonneg (abs_nonneg (R ω i)) 3,
          pow_nonneg (abs_nonneg (R ω k)) 3]
      · rw [max_eq_left (le_of_not_ge h2)]; linarith [pow_nonneg (abs_nonneg (R ω j)) 3,
          pow_nonneg (abs_nonneg (R ω k)) 3]
  have ha : a ≤ m := le_max_left _ _
  have hb : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hprod : a * b * c ≤ m ^ 3 := by
    calc a * b * c ≤ m * m * m := by gcongr
      _ = m ^ 3 := by ring
  exact (hprod.trans hm_pow).trans (le_abs_self _)

private lemma integrable_mul4_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 4 μ) (i j k l : Fin n) :
    Integrable (fun ω ↦ R ω i * R ω j * R ω k * R ω l) μ := by
  have hi := integrable_abs_pow_of_memLp (by decide) hR i
  have hj := integrable_abs_pow_of_memLp (by decide) hR j
  have hk := integrable_abs_pow_of_memLp (by decide) hR k
  have hl := integrable_abs_pow_of_memLp (by decide) hR l
  have hm : AEStronglyMeasurable (fun ω ↦ R ω i * R ω j * R ω k * R ω l) μ :=
    (((memLp_coord_of_memLp hR i).aestronglyMeasurable.mul
      (memLp_coord_of_memLp hR j).aestronglyMeasurable).mul
      (memLp_coord_of_memLp hR k).aestronglyMeasurable).mul
      (memLp_coord_of_memLp hR l).aestronglyMeasurable
  refine (((hi.add hj).add hk).add hl).mono hm (ae_of_all μ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  have h1 : |R ω i| * |R ω j| ≤ (|R ω i| ^ 2 + |R ω j| ^ 2) := by
    nlinarith [sq_nonneg (|R ω i| - |R ω j|), abs_nonneg (R ω i), abs_nonneg (R ω j)]
  have h2 : |R ω k| * |R ω l| ≤ (|R ω k| ^ 2 + |R ω l| ^ 2) := by
    nlinarith [sq_nonneg (|R ω k| - |R ω l|), abs_nonneg (R ω k), abs_nonneg (R ω l)]
  have h3 : (|R ω i| * |R ω j|) * (|R ω k| * |R ω l|) ≤
      |R ω i| ^ 4 + |R ω j| ^ 4 + |R ω k| ^ 4 + |R ω l| ^ 4 := by
    calc (|R ω i| * |R ω j|) * (|R ω k| * |R ω l|)
          ≤ (|R ω i| * |R ω j|) ^ 2 + (|R ω k| * |R ω l|) ^ 2 := by
            nlinarith [sq_nonneg (|R ω i| * |R ω j| - |R ω k| * |R ω l|)]
      _ = |R ω i| ^ 2 * |R ω j| ^ 2 + |R ω k| ^ 2 * |R ω l| ^ 2 := by ring
      _ ≤ (|R ω i| ^ 4 + |R ω j| ^ 4) + (|R ω k| ^ 4 + |R ω l| ^ 4) := by
            nlinarith [sq_nonneg (|R ω i| ^ 2 - |R ω j| ^ 2),
              sq_nonneg (|R ω k| ^ 2 - |R ω l| ^ 2)]
      _ = _ := by ring
  calc |R ω i| * |R ω j| * |R ω k| * |R ω l|
        = (|R ω i| * |R ω j|) * (|R ω k| * |R ω l|) := by ring
    _ ≤ |R ω i| ^ 4 + |R ω j| ^ 4 + |R ω k| ^ 4 + |R ω l| ^ 4 := h3
    _ ≤ |(|R ω i| ^ 4 + |R ω j| ^ 4 + |R ω k| ^ 4 + |R ω l| ^ 4)| := le_abs_self _

private lemma inner_eq_sum_coords {n : ℕ} (r w : EuclideanSpace ℝ (Fin n)) :
    ⟪r, w⟫ = ∑ i : Fin n, r i * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Quadratic form identity `f_2(w) = w^T V w` (Eq. (15), `MVSK.tex:410`). -/
theorem momentObj_two_eq_quad {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 2 μ) (w : EuclideanSpace ℝ (Fin n)) :
    momentObj R μ 2 w = w.ofLp ⬝ᵥ (covMatrix R μ *ᵥ w.ofLp) := by
  have hexp : ∀ ω : Ω, ⟪R ω, w⟫ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (R ω i * R ω j) * (w i * w j) := fun ω ↦ by
    rw [sq, inner_eq_sum_coords, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [momentObj_eq_integral]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul2_of_memLp hR i j).mul_const _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (integrable_mul2_of_memLp hR _ j).mul_const _]
  simp only [integral_mul_const, dotProduct, Matrix.mulVec, covMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Tensor identity `f_3(w) = (w ⊗ w)^T S w` (Eq. (15), `MVSK.tex:411`). -/
theorem momentObj_three_eq_tensor {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 3 μ) (w : EuclideanSpace ℝ (Fin n)) :
    momentObj R μ 3 w = (kronVec w w) ⬝ᵥ (skewMatrix R μ *ᵥ w.ofLp) := by
  have hexp : ∀ ω : Ω, ⟪R ω, w⟫ ^ 3 =
      ∑ ij : Fin n × Fin n, ∑ k : Fin n,
        (R ω ij.1 * R ω ij.2 * R ω k) * (w ij.1 * w ij.2 * w k) := fun ω ↦ by
    rw [pow_three, inner_eq_sum_coords]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [momentObj_eq_integral]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun ij _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_mul3_of_memLp hR ij.1 ij.2 k).mul_const _]
  simp_rw [integral_finsetSum _ fun k _ ↦ (integrable_mul3_of_memLp hR _ _ k).mul_const _]
  simp only [integral_mul_const, dotProduct, Matrix.mulVec, skewMatrix_apply, kronVec_apply]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Tensor identity `f_4(w) = (w ⊗ w)^T K (w ⊗ w)` (Eq. (15), `MVSK.tex:412`). -/
theorem momentObj_four_eq_tensor {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 4 μ) (w : EuclideanSpace ℝ (Fin n)) :
    momentObj R μ 4 w = (kronVec w w) ⬝ᵥ (kurtMatrix R μ *ᵥ kronVec w w) := by
  have hexp : ∀ ω : Ω, ⟪R ω, w⟫ ^ 4 =
      ∑ ij : Fin n × Fin n, ∑ kl : Fin n × Fin n,
        (R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2) *
          ((w ij.1 * w ij.2) * (w kl.1 * w kl.2)) := fun ω ↦ by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, inner_eq_sum_coords]
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [momentObj_eq_integral]
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun ij _ ↦ integrable_finsetSum Finset.univ fun kl _ ↦
    (integrable_mul4_of_memLp hR ij.1 ij.2 kl.1 kl.2).mul_const _]
  have hinter : ∀ ij : Fin n × Fin n,
      ∫ ω, (∑ kl : Fin n × Fin n,
        (R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2) * ((w ij.1 * w ij.2) * (w kl.1 * w kl.2))) ∂μ =
      ∑ kl : Fin n × Fin n, ∫ ω,
        (R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2) * ((w ij.1 * w ij.2) * (w kl.1 * w kl.2))
          ∂μ := fun ij ↦
    integral_finsetSum Finset.univ fun kl _ ↦
      (integrable_mul4_of_memLp hR ij.1 ij.2 kl.1 kl.2).mul_const _
  simp_rw [hinter]
  simp only [integral_mul_const, dotProduct, Matrix.mulVec, kurtMatrix_apply, kronVec_apply]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ by ring

/-- The covariance matrix `V = covMatrix R μ` is positive semidefinite (`MVSK.tex:418`). -/
theorem covMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 2 μ) :
    (covMatrix R μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, covMatrix_apply]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
  · let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hq := momentObj_two_eq_quad hR w
    have hw : star x ⬝ᵥ (covMatrix R μ *ᵥ x) = momentObj R μ 2 w := by
      simpa only [star_trivial, w] using hq.symm
    rw [hw, momentObj_eq_integral]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- The kurtosis matrix `K = kurtMatrix R μ` is positive semidefinite (`MVSK.tex:418`). -/
theorem kurtMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 4 μ) :
    (kurtMatrix R μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ij kl
    simp only [Matrix.conjTranspose_apply, star_trivial, kurtMatrix_apply]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ by ring)
  · have hquad : star x ⬝ᵥ (kurtMatrix R μ *ᵥ x) =
        ∫ ω, (∑ ij : Fin n × Fin n, x ij * (R ω ij.1 * R ω ij.2)) ^ 2 ∂μ := by
      have hexp : ∀ ω : Ω, (∑ ij : Fin n × Fin n, x ij * (R ω ij.1 * R ω ij.2)) ^ 2 =
          ∑ ij : Fin n × Fin n, ∑ kl : Fin n × Fin n,
            (R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2) * (x ij * x kl) := fun ω ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun kl _ ↦ by ring
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ fun ij _ ↦ integrable_finsetSum Finset.univ fun kl _ ↦
        (integrable_mul4_of_memLp hR ij.1 ij.2 kl.1 kl.2).mul_const _]
      have hinter : ∀ ij : Fin n × Fin n,
          ∫ ω, (∑ kl : Fin n × Fin n,
            (R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2) * (x ij * x kl)) ∂μ =
          ∑ kl : Fin n × Fin n, ∫ ω,
            (R ω ij.1 * R ω ij.2 * R ω kl.1 * R ω kl.2) * (x ij * x kl) ∂μ := fun ij ↦
        integral_finsetSum Finset.univ fun kl _ ↦
          (integrable_mul4_of_memLp hR ij.1 ij.2 kl.1 kl.2).mul_const _
      simp_rw [hinter]
      simp only [integral_mul_const, star_trivial, dotProduct, Matrix.mulVec, kurtMatrix_apply]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun kl _ ↦ by ring
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Even-order moments `f_{2k}(w)` are nonnegative (`MVSK.tex:418`). -/
theorem momentObj_nonneg_of_even {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) {k : ℕ} (hk : Even k)
    (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ momentObj R μ k w := by
  rw [momentObj_eq_integral]
  exact integral_nonneg fun ω ↦ hk.pow_nonneg _

/-- Mean return `f_1` is convex (linear) on `Set.univ` (`MVSK.tex:418`). -/
theorem convexOn_meanObj {n : ℕ} (M : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (meanObj M) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [meanObj_apply, inner_add_right, inner_smul_right, smul_eq_mul, le_refl]

/-- Even-order moment `f_k` is convex on `Set.univ` under `Integrable` (`MVSK.tex:418`). -/
theorem convexOn_momentObj_even {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : Even k)
    (hint : ∀ w : EuclideanSpace ℝ (Fin n), Integrable (fun ω ↦ ⟪R ω, w⟫ ^ k) μ) :
    ConvexOn ℝ Set.univ (momentObj R μ k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [momentObj_eq_integral, smul_eq_mul]
  have hpt : ∀ ω : Ω, ⟪R ω, a • x + b • y⟫ ^ k ≤
      a * ⟪R ω, x⟫ ^ k + b * ⟪R ω, y⟫ ^ k := fun ω ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    simpa only [smul_eq_mul] using
      hk.convexOn_pow.2 (Set.mem_univ ⟪R ω, x⟫) (Set.mem_univ ⟪R ω, y⟫) ha hb hab
  have hrhs : ∫ ω, a * ⟪R ω, x⟫ ^ k + b * ⟪R ω, y⟫ ^ k ∂μ =
      a * ∫ ω, ⟪R ω, x⟫ ^ k ∂μ + b * ∫ ω, ⟪R ω, y⟫ ^ k ∂μ := by
    rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b),
      integral_const_mul, integral_const_mul]
  rw [← hrhs]
  exact integral_mono (hint (a • x + b • y))
    (((hint x).const_mul a).add ((hint y).const_mul b)) hpt

private lemma integrable_inner_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hR : MemLp R k μ) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪R ω, w⟫ ^ k) μ := by
  have hlin : MemLp (fun ω ↦ ⟪R ω, w⟫) k μ := by
    have h0 := hR.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) w)
    change MemLp (fun ω ↦ ⟪w, R ω⟫) k μ at h0
    simpa only [real_inner_comm] using h0
  have hint := hlin.integrable_norm_pow (by omega)
  exact hint.mono (hlin.aestronglyMeasurable.pow k)
    (ae_of_all μ fun ω ↦ by simp [Real.norm_eq_abs])

/-- Variance `f_2` is convex on `Set.univ` (`MVSK.tex:418`). -/
theorem convexOn_momentObj_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 2 μ) :
    ConvexOn ℝ Set.univ (momentObj R μ 2) :=
  convexOn_momentObj_even (by decide) fun w ↦
    integrable_inner_pow_of_memLp (by decide) hR w

/-- Kurtosis `f_4` is convex on `Set.univ` (`MVSK.tex:418`). -/
theorem convexOn_momentObj_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R 4 μ) :
    ConvexOn ℝ Set.univ (momentObj R μ 4) :=
  convexOn_momentObj_even (by decide) fun w ↦
    integrable_inner_pow_of_memLp (by decide) hR w

/-- Skewness `-f_3` can fail to be convex even on `portfolioSimplex 2` (`MVSK.tex:195`):
with deterministic `R = (1, -1)` over `(Fin 2, (1/2) • Measure.count)`,
`-f_3(w) = -(w_0 - w_1)^3` violates convexity between `(0, 1)` and `(1, 0)`. -/
theorem skewness_nonconvex_witness :
    let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let R : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ r
    let μ : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.count
    ¬ ConvexOn ℝ (portfolioSimplex 2) (fun w ↦ -momentObj R μ 3 w) := by
  intro r R μ hconv
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hw₀ : w₀ ∈ portfolioSimplex 2 := ⟨fun i ↦ by fin_cases i <;> norm_num [w₀], by
    simp [Fin.sum_univ_two, w₀]⟩
  have hw₁ : w₁ ∈ portfolioSimplex 2 := ⟨fun i ↦ by fin_cases i <;> norm_num [w₁], by
    simp [Fin.sum_univ_two, w₁]⟩
  have hineq := hconv.2 hw₀ hw₁ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)
  have heval : ∀ w : EuclideanSpace ℝ (Fin 2), -momentObj R μ 3 w = -(w 0 - w 1) ^ 3 := fun w ↦ by
    rw [momentObj_eq_integral, integral_smul_measure, integral_count]
    have hin : ⟪r, w⟫ = w 0 - w 1 := by
      rw [inner_eq_sum_coords, Fin.sum_univ_two]
      simp [r]; ring
    simp only [R, hin, Fin.sum_univ_two, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  simp only [heval, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, w₀, w₁] at hineq
  norm_num at hineq

end MomentsAndTensors

/-! ### 3. MVSK Problem and Linear Scalarization -/

section MvskProblemAndScalarization

/-- Oriented minimization objective vector `(-f_1, f_2, -f_3, f_4) : Fin 4 → ℝ` for the MVSK
problem (Eq. (16), `MVSK.tex:423-431`). -/
@[expose] noncomputable def mvskMinObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) : Fin 4 → ℝ :=
  ![-meanObj M w, momentObj R μ 2 w, -momentObj R μ 3 w, momentObj R μ 4 w]

/-- Definitional equality for `mvskMinObj`. -/
theorem mvskMinObj_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) :
    mvskMinObj M R μ w =
      ![-meanObj M w, momentObj R μ 2 w, -momentObj R μ 3 w, momentObj R μ 4 w] := rfl

/-- Coordinate evaluations for `mvskMinObj`. -/
@[simp]
theorem mvskMinObj_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) : mvskMinObj M R μ w 0 = -meanObj M w := rfl

@[simp]
theorem mvskMinObj_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) : mvskMinObj M R μ w 1 = momentObj R μ 2 w := rfl

@[simp]
theorem mvskMinObj_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) : mvskMinObj M R μ w 2 = -momentObj R μ 3 w := rfl

@[simp]
theorem mvskMinObj_three {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) : mvskMinObj M R μ w 3 = momentObj R μ 4 w := rfl

/-- Pareto efficiency for MVSK on feasible set `S` (`MVSK.tex:423-431`). -/
@[expose] def MvskParetoOptimal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (M : EuclideanSpace ℝ (Fin n))
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsEfficient S (mvskMinObj M R μ) w

/-- Characterization of `MvskParetoOptimal`. -/
@[simp]
theorem mvskParetoOptimal_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {M : EuclideanSpace ℝ (Fin n)}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {w : EuclideanSpace ℝ (Fin n)} :
    MvskParetoOptimal S M R μ w ↔ Multiobjective.IsEfficient S (mvskMinObj M R μ) w := Iff.rfl

/-- Linear scalarization `F_λ(w) = -λ_1 f_1(w) + λ_2 f_2(w) - λ_3 f_3(w) + λ_4 f_4(w)`
(Eq. (18), `MVSK.tex:476`), where 0-indexed `lam 0, lam 1, lam 2, lam 3` correspond to
`λ_1, λ_2, λ_3, λ_4` in `MVSK.tex`. -/
@[expose] noncomputable def scalarizedMvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Multiobjective.weightedObj lam (mvskMinObj M R μ) w

/-- Definitional equality for `scalarizedMvsk`. -/
theorem scalarizedMvsk_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    scalarizedMvsk M R μ lam w = Multiobjective.weightedObj lam (mvskMinObj M R μ) w := rfl

/-- Explicit polynomial expansion of `scalarizedMvsk` (`MVSK.tex:476`). -/
@[simp]
theorem scalarizedMvsk_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    scalarizedMvsk M R μ lam w =
      -(lam 0 * meanObj M w) + lam 1 * momentObj R μ 2 w -
        lam 2 * momentObj R μ 3 w + lam 3 * momentObj R μ 4 w := by
  simp only [scalarizedMvsk_def, Multiobjective.weightedObj_apply, Fin.sum_univ_four,
    mvskMinObj_zero, mvskMinObj_one, mvskMinObj_two, mvskMinObj_three]
  ring

/-- Neatness of `scalarizedMvsk` for strictly positive weights `lam` (`MVSK.tex:485`). -/
theorem scalarizedMvsk_neat_of_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (M : EuclideanSpace ℝ (Fin n))
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) {lam : Fin 4 → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    IsNeatScalarization S (mvskMinObj M R μ) lam :=
  linearScalarization_isNeat_of_pos S (mvskMinObj M R μ) hlam

/-- Local minimizers of `scalarizedMvsk` with `lam > 0` are locally Pareto optimal
(`MVSK.tex:350,485`). -/
theorem scalarizedMvsk_isLocallyEfficient_of_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {M : EuclideanSpace ℝ (Fin n)}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {lam : Fin 4 → ℝ}
    {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ S) (hlam : ∀ i, 0 < lam i)
    (hloc : IsLocalMinOn (scalarizedMvsk M R μ lam) S wStar) :
    Multiobjective.IsLocallyEfficient S (mvskMinObj M R μ) wStar :=
  linearScalarization_isLocallyEfficient_of_pos hwStar hlam hloc

/-- Positive scalar rescaling invariance for `scalarizedMvsk` minimizers (`MVSK.tex:481`). -/
theorem scalarizedMvsk_isMinOn_smul_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {M : EuclideanSpace ℝ (Fin n)}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {lam : Fin 4 → ℝ}
    {wStar : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 < c) :
    IsMinOn (scalarizedMvsk M R μ (fun i ↦ c * lam i)) S wStar ↔
      IsMinOn (scalarizedMvsk M R μ lam) S wStar :=
  linearScalarization_isMinOn_smul_iff hc

end MvskProblemAndScalarization

end Papers.arxiv_2302_10573

end

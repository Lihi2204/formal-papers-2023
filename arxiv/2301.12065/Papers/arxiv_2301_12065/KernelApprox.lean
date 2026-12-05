module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2301_12065.Defs
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Privacy-Preserving Kernel Approximation (Algorithm 1 and Theorem 2)

This file formalizes Algorithm 1 (`Algo-Kernel`, `main.tex:845-859`) and Theorem 2
(`thm:kernel-approx`, `main.tex:875-878`) of Wang, Xu, and Yang (`arXiv:2301.12065`).

## Main definitions

* `Papers.arxiv_2301_12065.srcBinaryMatrix`, `Papers.arxiv_2301_12065.tgtBinaryMatrix`,
  `Papers.arxiv_2301_12065.algoKernelBlock`: the privacy-preserving binary feature matrices and
  block kernel reconstruction of Algorithm 1 (`Algo-Kernel`).
* `Papers.arxiv_2301_12065.frobeniusNorm`: Frobenius norm of a finite real matrix.
* `Papers.arxiv_2301_12065.kernelApproxBound`: the high-probability error bound of Theorem 2.

## Main results

* `Papers.arxiv_2301_12065.algoKernelBlock_eq_approxKernelMatrix`: Algorithm 1 reconstructs
  `approxKernelMatrix` using only binary feature matrices and sample norms.
* `Papers.arxiv_2301_12065.integral_binaryFeature_mul_stdGaussian`: exact expectation
  `1/2 - angle(x, y)/(2π)` for the product of Gaussian half-space indicators via Sheppard's
  formula.
* `Papers.arxiv_2301_12065.thm_kernel_approx_frobenius`: Theorem 2 (`thm:kernel-approx`) in
  Frobenius norm.
* `Papers.arxiv_2301_12065.thm_kernel_approx_opNorm`: Theorem 2 (`thm:kernel-approx`) in
  Euclidean operator (spectral) norm.
* `Papers.arxiv_2301_12065.thm_kernel_approx_nonvacuity`: concrete non-degenerate instantiation
  on `EuclideanSpace ℝ (Fin 2)` with the Euclidean Gibbs GIP kernel.
-/

namespace Papers.arxiv_2301_12065

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace NNReal

noncomputable section

public section

/-! ### Algorithm 1: Privacy-preserving kernel approximation (`Algo-Kernel`, `main.tex:845-859`) -/

/-- Source agent `i`'s binary feature matrix `A_{μ_i} ∈ {0, 1}^{P × N_i}` (`eq:Amat`,
`main.tex:826`). -/
def srcBinaryMatrix {I P : ℕ} {N : Fin I → ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (x : SrcIdx N → F) (i : Fin I) : Matrix (Fin P) (Fin (N i)) ℝ :=
  Matrix.of fun ℓ n ↦ binaryFeature ω (x ⟨i, n⟩) ℓ

/-- Target agent `j`'s binary feature matrix `A_{γ_j} ∈ {0, 1}^{P × M_j}` (`eq:Amat`,
`main.tex:826`). -/
def tgtBinaryMatrix {J P : ℕ} {M : Fin J → ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ω : Fin P → F) (y : TgtIdx M → F) (j : Fin J) : Matrix (Fin P) (Fin (M j)) ℝ :=
  Matrix.of fun ℓ m ↦ binaryFeature ω (y ⟨j, m⟩) ℓ

/-- Block approximated kernel matrix `K̂_{ij}` reconstructed solely from the binary feature
matrices `A` and `B` and the sample norms `rX`, `rY` (`Algo-Kernel` line 10, `main.tex:857`). -/
def algoKernelBlock {P nX nY : ℕ} (g : ℝ → ℝ → ℝ → ℝ)
    (A : Matrix (Fin P) (Fin nX) ℝ) (rX : Fin nX → ℝ)
    (B : Matrix (Fin P) (Fin nY) ℝ) (rY : Fin nY → ℝ) : Matrix (Fin nX) (Fin nY) ℝ :=
  Matrix.of fun n m ↦
    g (Real.pi * |1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, A ℓ n * B ℓ m|) (rX n) (rY m)

/-- Algorithm 1 (`Algo-Kernel`) reconstructs the exact block entries of `approxKernelMatrix` using
only the communicated binary feature matrices and sample norms. -/
theorem algoKernelBlock_eq_approxKernelMatrix {I J P : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ℝ → ℝ → ℝ → ℝ) (ω : Fin P → F) (x : SrcIdx N → F) (y : TgtIdx M → F)
    (i : Fin I) (j : Fin J) (n : Fin (N i)) (m : Fin (M j)) :
    algoKernelBlock g (srcBinaryMatrix ω x i) (fun n' ↦ ‖x ⟨i, n'⟩‖)
      (tgtBinaryMatrix ω y j) (fun m' ↦ ‖y ⟨j, m'⟩‖) n m =
      approxKernelMatrix g ω x y ⟨i, n⟩ ⟨j, m⟩ := by
  simp only [algoKernelBlock, srcBinaryMatrix, tgtBinaryMatrix, Matrix.of_apply,
    approxKernelMatrix_apply, approxKernel_apply, approxAngle_eq]

/-! ### Matrix Frobenius norm and Theorem 2 error bound -/

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{ij}²)` of a finite real matrix. -/
def frobeniusNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ j : κ, (A i j) ^ 2)

/-- Formula for `frobeniusNorm`. -/
theorem frobeniusNorm_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : ι, ∑ j : κ, (A i j) ^ 2) :=
  (rfl)

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- `frobeniusNorm` agrees with Mathlib's `Matrix.frobeniusNormedAddCommGroup` norm. -/
theorem frobeniusNorm_eq_matrix_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNorm A = @Norm.norm (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := κ) (α := ℝ)
  rw [frobeniusNorm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- Every matrix entry is bounded in absolute value by the Frobenius norm. -/
theorem abs_entry_le_frobeniusNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (i : ι) (j : κ) : |A i j| ≤ frobeniusNorm A := by
  rw [frobeniusNorm_eq]
  have hsq : (A i j) ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (A i' j') ^ 2 := by
    have hinner : (A i j) ^ 2 ≤ ∑ j' : κ, (A i j') ^ 2 :=
      Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)
    have houter : ∑ j' : κ, (A i j') ^ 2 ≤ ∑ i' : ι, ∑ j' : κ, (A i' j') ^ 2 :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    exact hinner.trans houter
  calc |A i j| = Real.sqrt ((A i j) ^ 2) := (Real.sqrt_sq_eq_abs (A i j)).symm
    _ ≤ Real.sqrt (∑ i' : ι, ∑ j' : κ, (A i' j') ^ 2) := Real.sqrt_le_sqrt hsq

/-- Uniform entrywise bound implies a Frobenius norm bound `√(|ι| |κ|) · b`. -/
theorem frobeniusNorm_le_of_entry_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {b : ℝ} (hb : 0 ≤ b) (hA : ∀ i j, |A i j| ≤ b) :
    frobeniusNorm A ≤ Real.sqrt ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) * b := by
  rw [frobeniusNorm_eq]
  have hsum : ∑ i : ι, ∑ j : κ, (A i j) ^ 2 ≤
      ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) * b ^ 2 := by
    calc ∑ i : ι, ∑ j : κ, (A i j) ^ 2
        ≤ ∑ _i : ι, ∑ _j : κ, b ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs (A i j)]
          exact sq_le_sq' (by linarith [abs_nonneg (A i j)]) (hA i j)
      _ = ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) * b ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
          ring
  calc Real.sqrt (∑ i : ι, ∑ j : κ, (A i j) ^ 2)
      ≤ Real.sqrt (((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) * b ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) * Real.sqrt (b ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ) * b := by
        rw [Real.sqrt_sq hb]

/-- The high-probability error bound of Theorem 2 (`thm:kernel-approx`, `main.tex:877`):
`G (N + M) (√((32 π² / P) log(2 (N + M) / δ)) + (8 π / (3 P)) log(2 (N + M) / δ))`. -/
def kernelApproxBound (G : ℝ) (N M P : ℕ) (δ : ℝ) : ℝ :=
  G * ((N + M : ℕ) : ℝ) *
    (Real.sqrt ((32 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) +
      (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ))

/-- Formula for `kernelApproxBound`. -/
theorem kernelApproxBound_eq (G : ℝ) (N M P : ℕ) (δ : ℝ) :
    kernelApproxBound G N M P δ =
      G * ((N + M : ℕ) : ℝ) *
        (Real.sqrt ((32 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) +
          (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) :=
  (rfl)

/-- Nonnegativity of `kernelApproxBound` for `G ≥ 0` and `0 < δ ≤ 1`. -/
theorem kernelApproxBound_nonneg {G δ : ℝ} {N M P : ℕ} (hG : 0 ≤ G)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 ≤ kernelApproxBound G N M P δ := by
  rw [kernelApproxBound_eq]
  rcases Nat.eq_zero_or_pos (N + M) with hNM | hNM
  · simp [hNM]
  · have hNM1 : (1 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by exact_mod_cast hNM
    have harg : (1 : ℝ) ≤ 2 * ((N + M : ℕ) : ℝ) / δ := by
      rw [one_le_div hδ0]
      linarith
    have hlog : 0 ≤ Real.log (2 * ((N + M : ℕ) : ℝ) / δ) := Real.log_nonneg harg
    positivity

/-! ### Sheppard's formula and Gaussian half-space expectation -/

/-- Under the standard Gaussian measure on a finite-dimensional real inner product space, the
hyperplane `{ω | ⟪ω, x⟫ = 0}` has measure zero for every nonzero `x`. -/
private theorem stdGaussian_inner_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {x : F} (hx : x ≠ 0) :
    stdGaussian F {ω : F | inner ℝ ω x = 0} = 0 := by
  have hset : {ω : F | inner ℝ ω x = 0} = {ω : F | inner ℝ x ω ∈ ({0} : Set ℝ)} := by
    ext ω
    simp [real_inner_comm]
  rw [hset]
  have hle := ProbabilityTheory.stdGaussian_inner_mem_le (E := F) hx (measurableSet_singleton 0)
  simp only [Real.volume_singleton, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Exact expectation of the Gaussian half-space indicator product (`main.tex:835`):
for nonzero `x, y` in a finite-dimensional real inner product space `F`,
`𝔼_{ω ~ N(0, I)} [𝕀(⟪ω, x⟫ ≥ 0) 𝕀(⟪ω, y⟫ ≥ 0)] = 1/2 - angle(x, y) / (2π)`. -/
theorem integral_binaryFeature_mul_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∫ ω : F, (if 0 ≤ inner ℝ ω x ∧ 0 ≤ inner ℝ ω y then (1 : ℝ) else 0) ∂(stdGaussian F) =
      1 / 2 - InnerProductGeometry.angle x y / (2 * Real.pi) := by
  let A : Set F := {ω | 0 ≤ inner ℝ ω x} ∩ {ω | 0 ≤ inner ℝ ω y}
  let B : Set F := {ω | inner ℝ ω x ≤ 0} ∩ {ω | inner ℝ ω y ≤ 0}
  let C : Set F := {ω | (0 : ℝ) ∈ Set.uIoc (inner ℝ x ω) (inner ℝ y ω)}
  let Z : Set F := {ω | inner ℝ ω x = 0} ∪ {ω | inner ℝ ω y = 0}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const
      (Continuous.inner continuous_id continuous_const).measurable).inter
    (measurableSet_le measurable_const
      (Continuous.inner continuous_id continuous_const).measurable)
  have hB_meas : MeasurableSet B :=
    (measurableSet_le (Continuous.inner continuous_id continuous_const).measurable
      measurable_const).inter
    (measurableSet_le (Continuous.inner continuous_id continuous_const).measurable
      measurable_const)
  have hZ_null : stdGaussian F Z = 0 :=
    measure_union_null (stdGaussian_inner_eq_zero hx) (stdGaussian_inner_eq_zero hy)
  have hZ_real : (stdGaussian F).real Z = 0 := by
    rw [measureReal_def, hZ_null, ENNReal.toReal_zero]
  have hAB_eq : (stdGaussian F).real B = (stdGaussian F).real A := by
    let e : F ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.neg ℝ
    have hmap : (stdGaussian F).map e = stdGaussian F := ProbabilityTheory.stdGaussian_map e
    have hpre : e ⁻¹' A = B := by
      ext ω
      simp [A, B, e, LinearIsometryEquiv.coe_neg, inner_neg_left]
    rw [measureReal_def, measureReal_def, ← hpre,
      ← Measure.map_apply e.continuous.measurable hA_meas, hmap]
  have hC_eq : (stdGaussian F).real C = InnerProductGeometry.angle x y / Real.pi :=
    ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_angle hx hy
  have hC_meas : MeasurableSet C := by
    have h1 : MeasurableSet ({ω : F | inner ℝ x ω < 0} ∩ {ω : F | 0 ≤ inner ℝ y ω}) :=
      (measurableSet_lt (Continuous.inner continuous_const continuous_id).measurable
        measurable_const).inter
      (measurableSet_le measurable_const
        (Continuous.inner continuous_const continuous_id).measurable)
    have h2 : MeasurableSet ({ω : F | inner ℝ y ω < 0} ∩ {ω : F | 0 ≤ inner ℝ x ω}) :=
      (measurableSet_lt (Continuous.inner continuous_const continuous_id).measurable
        measurable_const).inter
      (measurableSet_le measurable_const
        (Continuous.inner continuous_const continuous_id).measurable)
    have hC_eq_union : C =
        ({ω : F | inner ℝ x ω < 0} ∩ {ω : F | 0 ≤ inner ℝ y ω}) ∪
        ({ω : F | inner ℝ y ω < 0} ∩ {ω : F | 0 ≤ inner ℝ x ω}) := by
      ext ω
      simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_uIoc]
    rw [hC_eq_union]
    exact h1.union h2
  have hAB_inter : A ∩ B ⊆ Z := by
    intro ω ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
    exact Or.inl (le_antisymm hx2 hx1)
  have hAC_inter : A ∩ C ⊆ Z := by
    intro ω ⟨⟨hx1, hy1⟩, hC⟩
    rw [Set.mem_ofPred_eq, Set.mem_uIoc, real_inner_comm ω x, real_inner_comm ω y] at hC
    rcases hC with ⟨hxlt, _⟩ | ⟨hylt, _⟩
    · linarith [Set.mem_ofPred_eq.mp hx1]
    · linarith [Set.mem_ofPred_eq.mp hy1]
  have hBC_inter : B ∩ C ⊆ Z := by
    intro ω ⟨⟨hx2, hy2⟩, hC⟩
    rw [Set.mem_ofPred_eq, Set.mem_uIoc, real_inner_comm ω x, real_inner_comm ω y] at hC
    rcases hC with ⟨_, hyge⟩ | ⟨_, hxge⟩
    · exact Or.inr (le_antisymm (Set.mem_ofPred_eq.mp hy2) hyge)
    · exact Or.inl (le_antisymm (Set.mem_ofPred_eq.mp hx2) hxge)
  have huniv : Set.univ ⊆ A ∪ B ∪ C := by
    intro ω _
    by_cases hx0 : 0 ≤ inner ℝ ω x
    · by_cases hy0 : 0 ≤ inner ℝ ω y
      · exact Or.inl (Or.inl ⟨hx0, hy0⟩)
      · push Not at hy0
        exact Or.inr (Set.mem_uIoc.mpr (Or.inr
          ⟨by rwa [real_inner_comm ω y], by rwa [real_inner_comm ω x]⟩))
    · push Not at hx0
      by_cases hy0 : 0 ≤ inner ℝ ω y
      · exact Or.inr (Set.mem_uIoc.mpr (Or.inl
          ⟨by rwa [real_inner_comm ω x], by rwa [real_inner_comm ω y]⟩))
      · push Not at hy0
        exact Or.inl (Or.inr ⟨hx0.le, hy0.le⟩)
  have hAB_real_null : (stdGaussian F).real (A ∩ B) = 0 :=
    measureReal_mono_null hAB_inter hZ_real
  have hAC_real_null : (stdGaussian F).real (A ∩ C) = 0 :=
    measureReal_mono_null hAC_inter hZ_real
  have hBC_real_null : (stdGaussian F).real (B ∩ C) = 0 :=
    measureReal_mono_null hBC_inter hZ_real
  have hAB_union : (stdGaussian F).real (A ∪ B) =
      (stdGaussian F).real A + (stdGaussian F).real B := by
    have h := measureReal_union_add_inter (μ := stdGaussian F) (s := A) hB_meas
    linarith [hAB_real_null]
  have hABC_inter_null : (stdGaussian F).real ((A ∪ B) ∩ C) = 0 := by
    have hsub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
      intro ω h
      rcases h with ⟨hA | hB, hC⟩
      · exact Or.inl ⟨hA, hC⟩
      · exact Or.inr ⟨hB, hC⟩
    have hle := (measureReal_mono (μ := stdGaussian F) hsub).trans
      (measureReal_union_le (A ∩ C) (B ∩ C))
    linarith [measureReal_nonneg (μ := stdGaussian F) (s := (A ∪ B) ∩ C),
      hAC_real_null, hBC_real_null]
  have hABC_union : (stdGaussian F).real (A ∪ B ∪ C) =
      (stdGaussian F).real (A ∪ B) + (stdGaussian F).real C := by
    have h := measureReal_union_add_inter (μ := stdGaussian F) (s := A ∪ B) hC_meas
    linarith [hABC_inter_null]
  have hABC_eq_one : (stdGaussian F).real (A ∪ B ∪ C) = 1 := by
    have heq : A ∪ B ∪ C = Set.univ := Set.eq_univ_of_univ_subset huniv
    rw [heq, probReal_univ]
  have hA_val : (stdGaussian F).real A =
      1 / 2 - InnerProductGeometry.angle x y / (2 * Real.pi) := by
    have hsum : 2 * (stdGaussian F).real A + InnerProductGeometry.angle x y / Real.pi = 1 := by
      linarith [hABC_eq_one, hABC_union, hAB_union, hAB_eq, hC_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    linarith [show InnerProductGeometry.angle x y / (2 * Real.pi) =
      (InnerProductGeometry.angle x y / Real.pi) / 2 by field_simp]
  have hind : (fun ω : F ↦ if 0 ≤ inner ℝ ω x ∧ 0 ≤ inner ℝ ω y then (1 : ℝ) else 0) =
      A.indicator (1 : F → ℝ) := by
    funext ω
    simp [Set.indicator, A]
  rw [hind, integral_indicator_one hA_meas, hA_val]

/-! ### Concentration of the approximated angle via Hoeffding's inequality -/

/-- Two-sided Hoeffding tail bound for the approximated angle `approxAngle ω x y`:
for nonzero `x, y`, `P > 0`, and `t ≥ 0`,
`ℙ(|ψ̂(a_x, a_y) - φ(x, y)| ≥ t) ≤ 2 exp(-P t² / (2 π²))`. -/
theorem prob_abs_approxAngle_sub_angle_ge_le {P : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hP : 0 < P) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
        {ω : Fin P → F | t ≤ |approxAngle ω x y - InnerProductGeometry.angle x y|} ≤
      2 * Real.exp (-(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2)) := by
  let μP : Measure (Fin P → F) := Measure.pi fun _ : Fin P ↦ stdGaussian F
  let A : Set F := {z : F | 0 ≤ inner ℝ z x} ∩ {z : F | 0 ≤ inner ℝ z y}
  let f : F → ℝ := fun z ↦ if 0 ≤ inner ℝ z x ∧ 0 ≤ inner ℝ z y then 1 else 0
  have hf_meas : Measurable f := by
    have hA : MeasurableSet A :=
      (measurableSet_le measurable_const
        (Continuous.inner continuous_id continuous_const).measurable).inter
      (measurableSet_le measurable_const
        (Continuous.inner continuous_id continuous_const).measurable)
    have hfeq : f = A.indicator (fun _ ↦ (1 : ℝ)) := by
      funext z
      simp [f, A, Set.indicator]
    rw [hfeq]
    exact measurable_const.indicator hA
  have hf01 : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    dsimp only [f]
    split_ifs <;> norm_num
  have hsubG : HasSubgaussianMGF
      (fun ω : Fin P → F ↦ ∫ z, f z ∂(stdGaussian F) - (∑ ℓ : Fin P, f (ω ℓ)) / (P : ℝ))
      (4 * P : ℝ≥0)⁻¹ μP :=
    Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div (stdGaussian F) hf_meas hf01 hP
  let X : (Fin P → F) → ℝ := fun ω ↦
    ∫ z, f z ∂(stdGaussian F) - (∑ ℓ : Fin P, f (ω ℓ)) / (P : ℝ)
  have hmean : ∫ z, f z ∂(stdGaussian F) =
      1 / 2 - InnerProductGeometry.angle x y / (2 * Real.pi) :=
    integral_binaryFeature_mul_stdGaussian hx hy
  have hrel : ∀ ω : Fin P → F,
      |approxAngle ω x y - InnerProductGeometry.angle x y| ≤ 2 * Real.pi * |X ω| := by
    intro ω
    have hsum : ∑ ℓ : Fin P, binaryFeature ω x ℓ * binaryFeature ω y ℓ =
        ∑ ℓ : Fin P, f (ω ℓ) :=
      Finset.sum_congr rfl fun ℓ _ ↦ binaryFeature_mul_eq ω x y ℓ
    have hpi : 0 < Real.pi := Real.pi_pos
    have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hlin : Real.pi * (1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, f (ω ℓ)) -
        InnerProductGeometry.angle x y = 2 * Real.pi * X ω := by
      dsimp only [X]
      rw [hmean]
      field_simp [hpi.ne', hPne]
      ring
    have hang : 0 ≤ InnerProductGeometry.angle x y := InnerProductGeometry.angle_nonneg x y
    let u : ℝ := Real.pi * (1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, f (ω ℓ))
    have habs_u : |u| = Real.pi * |1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, f (ω ℓ)| := by
      dsimp only [u]
      rw [abs_mul, abs_of_pos hpi]
    have hrev : |(|u| - |InnerProductGeometry.angle x y|)| ≤
        |u - InnerProductGeometry.angle x y| :=
      abs_abs_sub_abs_le_abs_sub u (InnerProductGeometry.angle x y)
    rw [abs_of_nonneg hang] at hrev
    rw [approxAngle_eq, hsum, ← habs_u]
    calc |(|u| - InnerProductGeometry.angle x y)|
        ≤ |u - InnerProductGeometry.angle x y| := hrev
      _ = |2 * Real.pi * X ω| := by rw [hlin]
      _ = 2 * Real.pi * |X ω| := by rw [abs_mul, abs_of_pos (by positivity)]
  let η : ℝ := t / (2 * Real.pi)
  have hη : 0 ≤ η := div_nonneg ht (by positivity)
  have hsub : {ω : Fin P → F | t ≤ |approxAngle ω x y - InnerProductGeometry.angle x y|} ⊆
      {ω : Fin P → F | η ≤ X ω} ∪ {ω : Fin P → F | η ≤ -X ω} := by
    intro ω hω
    have h1 : t ≤ 2 * Real.pi * |X ω| := hω.trans (hrel ω)
    have h2 : η ≤ |X ω| := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
      (by linarith)
    rcases le_or_gt 0 (X ω) with hX | hX
    · exact Or.inl (by rwa [abs_of_nonneg hX] at h2)
    · exact Or.inr (by rwa [abs_of_neg hX] at h2)
  have hpos := hsubG.measure_ge_le hη
  have hneg := hsubG.neg.measure_ge_le hη
  have hexp_eq : -η ^ 2 / (2 * (((4 * P : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) =
      -(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2) := by
    dsimp only [η]
    push_cast
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    field_simp [hpi, hPne]
    ring
  rw [hexp_eq] at hpos hneg
  calc μP.real {ω | t ≤ |approxAngle ω x y - InnerProductGeometry.angle x y|}
      ≤ μP.real ({ω | η ≤ X ω} ∪ {ω | η ≤ -X ω}) := measureReal_mono hsub
    _ ≤ μP.real {ω | η ≤ X ω} + μP.real {ω | η ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2)) +
        Real.exp (-(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2)) := add_le_add hpos hneg
    _ = 2 * Real.exp (-(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2)) := by ring

/-! ### Theorem 2 (`thm:kernel-approx`, `main.tex:875-878`) -/

/-- Entrywise high-probability event: with probability at least `1 - δ`, every approximated angle
satisfies `|ψ̂(a_{x_n}, a_{y_m}) - φ(x_n, y_m)| ≤ √((4 π² / P) log(2 (N + M) / δ))`. -/
theorem prob_forall_abs_approxAngle_sub_angle_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hP : 0 < P) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {x : ι → F} {y : κ → F} (hx : ∀ n, x n ≠ 0) (hy : ∀ m, y m ≠ 0) :
    let N := Fintype.card ι
    let M := Fintype.card κ
    let t := Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) *
      Real.log (2 * ((N + M : ℕ) : ℝ) / δ))
    1 - δ ≤ (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
      {ω : Fin P → F | ∀ n m, |approxAngle ω (x n) (y m) -
        InnerProductGeometry.angle (x n) (y m)| ≤ t} := by
  intro N M t
  let μP : Measure (Fin P → F) := Measure.pi fun _ : Fin P ↦ stdGaussian F
  let Good : Set (Fin P → F) :=
    {ω | ∀ n m, |approxAngle ω (x n) (y m) - InnerProductGeometry.angle (x n) (y m)| ≤ t}
  change 1 - δ ≤ μP.real Good
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0
    have hGood : Good = Set.univ := by
      ext ω
      simp [Good]
    rw [hGood, probReal_univ]
    linarith
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hM0
    have hGood : Good = Set.univ := by
      ext ω
      simp [Good]
    rw [hGood, probReal_univ]
    linarith
  have hGood_meas : MeasurableSet Good := by
    have hmeas_ang : ∀ n m, Measurable (fun ω : Fin P → F ↦ approxAngle ω (x n) (y m)) := by
      intro n m
      have hterm : ∀ ℓ : Fin P, Measurable (fun ω : Fin P → F ↦
          binaryFeature ω (x n) ℓ * binaryFeature ω (y m) ℓ) := by
        intro ℓ
        let S : Set (Fin P → F) :=
          {ω | 0 ≤ inner ℝ (ω ℓ) (x n)} ∩ {ω | 0 ≤ inner ℝ (ω ℓ) (y m)}
        have hS : MeasurableSet S :=
          (measurableSet_le measurable_const
            (Continuous.inner (continuous_apply ℓ) continuous_const).measurable).inter
          (measurableSet_le measurable_const
            (Continuous.inner (continuous_apply ℓ) continuous_const).measurable)
        have heq : (fun ω : Fin P → F ↦ binaryFeature ω (x n) ℓ * binaryFeature ω (y m) ℓ) =
            S.indicator (fun _ ↦ (1 : ℝ)) := by
          funext ω
          rw [binaryFeature_mul_eq]
          simp [S, Set.indicator]
        rw [heq]
        exact measurable_const.indicator hS
      have hsum : Measurable (fun ω : Fin P → F ↦
          ∑ ℓ : Fin P, binaryFeature ω (x n) ℓ * binaryFeature ω (y m) ℓ) :=
        Finset.measurable_sum Finset.univ fun ℓ _ ↦ hterm ℓ
      have hbody : Measurable (fun ω : Fin P → F ↦
          1 - (2 / (P : ℝ)) * ∑ ℓ : Fin P, binaryFeature ω (x n) ℓ * binaryFeature ω (y m) ℓ) :=
        measurable_const.sub (measurable_const.mul hsum)
      have hang_eq : (fun ω : Fin P → F ↦ approxAngle ω (x n) (y m)) =
          fun ω ↦ Real.pi * |1 - (2 / (P : ℝ)) *
            ∑ ℓ : Fin P, binaryFeature ω (x n) ℓ * binaryFeature ω (y m) ℓ| := by
        funext ω
        exact approxAngle_eq ω (x n) (y m)
      rw [hang_eq]
      exact measurable_const.mul (continuous_abs.measurable.comp hbody)
    have hGood_eq : Good = ⋂ n : ι, ⋂ m : κ,
        {ω : Fin P → F | |approxAngle ω (x n) (y m) -
          InnerProductGeometry.angle (x n) (y m)| ≤ t} := by
      ext ω
      simp [Good]
    rw [hGood_eq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hmeas_ang n m).sub measurable_const)) measurable_const
  have hcompl_eq : 1 - μP.real Good = μP.real Goodᶜ :=
    (probReal_compl_eq_one_sub hGood_meas).symm
  suffices hbad : μP.real Goodᶜ ≤ δ by linarith [hcompl_eq]
  have hNM_pos : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by positivity
  have harg_gt : (1 : ℝ) < 2 * ((N + M : ℕ) : ℝ) / δ := by
    rw [one_lt_div hδ0]
    have hNM2 : (2 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by
      have : 2 ≤ N + M := Nat.add_le_add hNpos hMpos
      exact_mod_cast this
    linarith
  have hL_nonneg : 0 ≤ Real.log (2 * ((N + M : ℕ) : ℝ) / δ) :=
    Real.log_nonneg harg_gt.le
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 =
      (4 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) :=
    Real.sq_sqrt (by positivity)
  let Bad : ι × κ → Set (Fin P → F) := fun p ↦
    {ω : Fin P → F | t ≤ |approxAngle ω (x p.1) (y p.2) -
      InnerProductGeometry.angle (x p.1) (y p.2)|}
  have hbad_sub : Goodᶜ ⊆ ⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨n, m, hnm⟩
    exact Set.mem_biUnion (Finset.mem_univ (n, m)) hnm.le
  have hunion_le : μP.real (⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p) ≤
      ∑ p ∈ (Finset.univ : Finset (ι × κ)), μP.real (Bad p) :=
    measureReal_biUnion_finset_le Finset.univ Bad
  have hterm_le : ∀ p : ι × κ,
      μP.real (Bad p) ≤ δ ^ 2 / (2 * ((N + M : ℕ) : ℝ) ^ 2) := by
    intro p
    have h1 := prob_abs_approxAngle_sub_angle_ge_le hP (hx p.1) (hy p.2) ht_nonneg
    have hexp : -(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2) =
        -2 * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) := by
      rw [ht_sq]
      have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hPne, hpi]
      ring
    have hval : 2 * Real.exp (-(P : ℝ) * t ^ 2 / (2 * Real.pi ^ 2)) =
        δ ^ 2 / (2 * ((N + M : ℕ) : ℝ) ^ 2) := by
      rw [hexp, show -2 * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) =
        Real.log ((2 * ((N + M : ℕ) : ℝ) / δ)⁻¹) +
        Real.log ((2 * ((N + M : ℕ) : ℝ) / δ)⁻¹) by
          rw [Real.log_inv]; ring]
      rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < (2 * ((N + M : ℕ) : ℝ) / δ)⁻¹)]
      have hNMne : ((N + M : ℕ) : ℝ) ≠ 0 := hNM_pos.ne'
      field_simp [hNMne, hδ0.ne']
    linarith [h1, hval]
  calc μP.real Goodᶜ
      ≤ μP.real (⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p) :=
        measureReal_mono hbad_sub (measure_ne_top μP _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (ι × κ)), μP.real (Bad p) := hunion_le
    _ ≤ ∑ _p : ι × κ, (δ ^ 2 / (2 * ((N + M : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun p _ ↦ hterm_le p
    _ = ((N * M : ℕ) : ℝ) * (δ ^ 2 / (2 * ((N + M : ℕ) : ℝ) ^ 2)) := by
        simp [N, M, Fintype.card_prod]
    _ ≤ δ := by
        have hNM_le : ((N * M : ℕ) : ℝ) ≤ 2 * ((N + M : ℕ) : ℝ) ^ 2 := by
          have hsq : (0 : ℝ) ≤ ((N : ℝ) - (M : ℝ)) ^ 2 := sq_nonneg _
          push_cast
          nlinarith
        have hdiv : ((N * M : ℕ) : ℝ) / (2 * ((N + M : ℕ) : ℝ) ^ 2) ≤ 1 :=
          (div_le_one (by positivity)).mpr hNM_le
        have hδsq : δ ^ 2 ≤ δ := by nlinarith
        calc ((N * M : ℕ) : ℝ) * (δ ^ 2 / (2 * ((N + M : ℕ) : ℝ) ^ 2))
            = (((N * M : ℕ) : ℝ) / (2 * ((N + M : ℕ) : ℝ) ^ 2)) * δ ^ 2 := by ring
          _ ≤ 1 * δ := mul_le_mul hdiv hδsq (sq_nonneg δ) zero_le_one
          _ = δ := one_mul δ

/-- Auxiliary comparison between the sharper Hoeffding radius `√(NM) G √((4π²/P) L)` and
`kernelApproxBound G N M P δ`. -/
private theorem sqrt_mul_le_kernelApproxBound {G δ : ℝ} {N M P : ℕ}
    (hG : 0 ≤ G) (hP : 0 < P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.sqrt ((N * M : ℕ) : ℝ) *
        (G * Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) *
          Real.log (2 * ((N + M : ℕ) : ℝ) / δ))) ≤
      kernelApproxBound G N M P δ := by
  rw [kernelApproxBound_eq]
  rcases Nat.eq_zero_or_pos (N + M) with hNM | hNM
  · have hN0 : N = 0 := by omega
    have hM0 : M = 0 := by omega
    simp [hN0, hM0]
  · have hNM1 : (1 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by exact_mod_cast hNM
    have hL : 0 ≤ Real.log (2 * ((N + M : ℕ) : ℝ) / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hsqrtNM : Real.sqrt ((N * M : ℕ) : ℝ) ≤ ((N + M : ℕ) : ℝ) := by
      have hsq : ((N * M : ℕ) : ℝ) ≤ ((N + M : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M]
      calc Real.sqrt ((N * M : ℕ) : ℝ)
          ≤ Real.sqrt (((N + M : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ((N + M : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hrad : Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) *
        Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) ≤
        Real.sqrt ((32 * Real.pi ^ 2 / (P : ℝ)) *
          Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) +
        (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) := by
      have h1 : Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) *
          Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) ≤
          Real.sqrt ((32 * Real.pi ^ 2 / (P : ℝ)) *
            Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hpiL : 0 ≤ Real.pi ^ 2 / (P : ℝ) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) := by
          positivity
        have h4 : (4 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) =
            4 * (Real.pi ^ 2 / (P : ℝ) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) := by ring
        have h32 : (32 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ) =
            32 * (Real.pi ^ 2 / (P : ℝ) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) := by ring
        linarith
      have h2 : 0 ≤ (8 * Real.pi / (3 * (P : ℝ))) *
          Real.log (2 * ((N + M : ℕ) : ℝ) / δ) := by positivity
      linarith
    have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
    calc Real.sqrt ((N * M : ℕ) : ℝ) *
            (G * Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) *
              Real.log (2 * ((N + M : ℕ) : ℝ) / δ)))
        = G * Real.sqrt ((N * M : ℕ) : ℝ) *
            Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) *
              Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) := by ring
      _ ≤ G * ((N + M : ℕ) : ℝ) *
            (Real.sqrt ((32 * Real.pi ^ 2 / (P : ℝ)) *
              Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) +
            (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ)) := by
          gcongr

/-- **Theorem 2 (`thm:kernel-approx`, `main.tex:875-878`) in Frobenius norm.**

Let `K` be the GIP kernel matrix `gipKernelMatrix g x y` and `K̂(ω)` its random-projection
approximation `approxKernelMatrix g ω x y` (`eq:Kmat`, Algorithm 1). Under Assumption 1
(`g` is `G`-Lipschitz in its angle argument on the sample norms) and nonzero samples `x_n, y_m`,
for every `P > 0` and `δ ∈ (0, 1]`, with probability at least `1 - δ` under
`ω_1, …, ω_P ~ N(0, I)`,
`‖K - K̂(ω)‖_F ≤ G (N + M) (√((32 π² / P) log(2 (N + M) / δ)) + (8 π / (3 P)) log(2 (N + M) / δ))`.

Note: this proof establishes the bound directly via Sheppard's formula and Hoeffding's inequality
without requiring the boundedness hypothesis of Assumption 2 (`|κ|, |κ̂| ≤ b`). -/
theorem thm_kernel_approx_frobenius {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {g : ℝ → ℝ → ℝ → ℝ} {G δ : ℝ} (hG : 0 ≤ G) (hP : 0 < P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {x : ι → F} {y : κ → F} (hx : ∀ n, x n ≠ 0) (hy : ∀ m, y m ≠ 0)
    (hlip : ∀ n m φ₁ φ₂, |g φ₁ ‖x n‖ ‖y m‖ - g φ₂ ‖x n‖ ‖y m‖| ≤ G * |φ₁ - φ₂|) :
    1 - δ ≤ (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
      {ω : Fin P → F |
        frobeniusNorm (gipKernelMatrix g x y - approxKernelMatrix g ω x y) ≤
          kernelApproxBound G (Fintype.card ι) (Fintype.card κ) P δ} := by
  let N := Fintype.card ι
  let M := Fintype.card κ
  let t := Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ))
  have hgood := prob_forall_abs_approxAngle_sub_angle_le hP hδ0 hδ1 hx hy
  refine hgood.trans (measureReal_mono fun ω hω ↦ ?_)
  have hentry : ∀ n m, |(gipKernelMatrix g x y - approxKernelMatrix g ω x y) n m| ≤ G * t := by
    intro n m
    simp only [Matrix.sub_apply, gipKernelMatrix_apply, approxKernelMatrix_apply,
      gipKernel_apply, approxKernel_apply]
    calc |g (InnerProductGeometry.angle (x n) (y m)) ‖x n‖ ‖y m‖ -
            g (approxAngle ω (x n) (y m)) ‖x n‖ ‖y m‖|
        ≤ G * |InnerProductGeometry.angle (x n) (y m) - approxAngle ω (x n) (y m)| :=
          hlip n m _ _
      _ = G * |approxAngle ω (x n) (y m) - InnerProductGeometry.angle (x n) (y m)| := by
          rw [abs_sub_comm]
      _ ≤ G * t := mul_le_mul_of_nonneg_left (hω n m) hG
  calc frobeniusNorm (gipKernelMatrix g x y - approxKernelMatrix g ω x y)
      ≤ Real.sqrt ((N * M : ℕ) : ℝ) * (G * t) :=
        frobeniusNorm_le_of_entry_le (mul_nonneg hG (Real.sqrt_nonneg _)) hentry
    _ ≤ kernelApproxBound G N M P δ := sqrt_mul_le_kernelApproxBound hG hP hδ0 hδ1

/-- **Theorem 2 (`thm:kernel-approx`, `main.tex:875-878`) in Euclidean operator (spectral) norm.**

Under the hypotheses of `thm_kernel_approx_frobenius`, with probability at least `1 - δ` under
`ω_1, …, ω_P ~ N(0, I)`, the Euclidean operator norm of `K - K̂(ω)` is bounded by
`kernelApproxBound G (Fintype.card ι) (Fintype.card κ) P δ`. -/
theorem thm_kernel_approx_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {g : ℝ → ℝ → ℝ → ℝ} {G δ : ℝ} (hG : 0 ≤ G) (hP : 0 < P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {x : ι → F} {y : κ → F} (hx : ∀ n, x n ≠ 0) (hy : ∀ m, y m ≠ 0)
    (hlip : ∀ n m φ₁ φ₂, |g φ₁ ‖x n‖ ‖y m‖ - g φ₂ ‖x n‖ ‖y m‖| ≤ G * |φ₁ - φ₂|) :
    1 - δ ≤ (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
      {ω : Fin P → F |
        ‖(Matrix.toEuclideanLin
            (gipKernelMatrix g x y - approxKernelMatrix g ω x y)).toContinuousLinearMap‖ ≤
          kernelApproxBound G (Fintype.card ι) (Fintype.card κ) P δ} := by
  let N := Fintype.card ι
  let M := Fintype.card κ
  let t := Real.sqrt ((4 * Real.pi ^ 2 / (P : ℝ)) * Real.log (2 * ((N + M : ℕ) : ℝ) / δ))
  have hgood := prob_forall_abs_approxAngle_sub_angle_le hP hδ0 hδ1 hx hy
  refine hgood.trans (measureReal_mono fun ω hω ↦ ?_)
  have hentry : ∀ n m,
      ‖(gipKernelMatrix g x y - approxKernelMatrix g ω x y) n m‖ ≤ G * t := by
    intro n m
    rw [Real.norm_eq_abs]
    simp only [Matrix.sub_apply, gipKernelMatrix_apply, approxKernelMatrix_apply,
      gipKernel_apply, approxKernel_apply]
    calc |g (InnerProductGeometry.angle (x n) (y m)) ‖x n‖ ‖y m‖ -
            g (approxAngle ω (x n) (y m)) ‖x n‖ ‖y m‖|
        ≤ G * |InnerProductGeometry.angle (x n) (y m) - approxAngle ω (x n) (y m)| :=
          hlip n m _ _
      _ = G * |approxAngle ω (x n) (y m) - InnerProductGeometry.angle (x n) (y m)| := by
          rw [abs_sub_comm]
      _ ≤ G * t := mul_le_mul_of_nonneg_left (hω n m) hG
  have hbound : 0 ≤ kernelApproxBound G N M P δ := kernelApproxBound_nonneg hG hδ0 hδ1
  refine ContinuousLinearMap.opNorm_le_bound _ hbound fun v ↦ ?_
  have hop := Matrix.norm_toEuclideanLin_le_of_entry_le hentry v
  have hsqrt_eq : Real.sqrt (N : ℝ) * (G * t) * Real.sqrt (M : ℝ) =
      Real.sqrt ((N * M : ℕ) : ℝ) * (G * t) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg N)]
    ring
  calc ‖(Matrix.toEuclideanLin
          (gipKernelMatrix g x y - approxKernelMatrix g ω x y)).toContinuousLinearMap v‖
      ≤ Real.sqrt (N : ℝ) * (G * t) * Real.sqrt (M : ℝ) * ‖v‖ := hop
    _ = Real.sqrt ((N * M : ℕ) : ℝ) * (G * t) * ‖v‖ := by rw [hsqrt_eq]
    _ ≤ kernelApproxBound G N M P δ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sqrt_mul_le_kernelApproxBound hG hP hδ0 hδ1) (norm_nonneg v)

/-! ### Non-vacuity witness for Theorem 2 -/

/-- Non-degenerate instantiation of Theorem 2 on `EuclideanSpace ℝ (Fin 2)` with two distinct
nonzero source samples, two distinct nonzero target samples, the Euclidean squared-cost Gibbs GIP
kernel `euclideanGibbsG 1`, `P = 10`, and `δ = 1/10`. -/
theorem thm_kernel_approx_nonvacuity :
    ∃ (x y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      x 0 ≠ x 1 ∧ y 0 ≠ y 1 ∧ (∀ n, x n ≠ 0) ∧ (∀ m, y m ≠ 0) ∧
      1 - (1 / 10 : ℝ) ≤
        (Measure.pi fun _ : Fin 10 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          {ω | frobeniusNorm
              (gipKernelMatrix (euclideanGibbsG 1) x y -
                approxKernelMatrix (euclideanGibbsG 1) ω x y) ≤
              kernelApproxBound 4 2 2 10 (1 / 10)} := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 (if i = 0 then ![1, 0] else ![1, 1])
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    WithLp.toLp 2 (if j = 0 then ![0, 1] else ![-1, 1])
  have hxne : x 0 ≠ x 1 := by
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [x] at h1
  have hyne : y 0 ≠ y 1 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [y] at h0
  have hx0 : ∀ n, x n ≠ 0 := by
    intro n h
    fin_cases n
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      norm_num [x] at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      norm_num [x] at h0
  have hy0 : ∀ m, y m ≠ 0 := by
    intro m h
    fin_cases m
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      norm_num [y] at h1
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      norm_num [y] at h1
  have hnorm_x : ∀ n, ‖x n‖ ≤ Real.sqrt 2 := by
    intro n
    rw [EuclideanSpace.norm_eq]
    fin_cases n <;>
    · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, x]
      norm_num
  have hnorm_y : ∀ m, ‖y m‖ ≤ Real.sqrt 2 := by
    intro m
    rw [EuclideanSpace.norm_eq]
    fin_cases m <;>
    · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, y]
      norm_num
  have hlip : ∀ n m φ₁ φ₂,
      |euclideanGibbsG 1 φ₁ ‖x n‖ ‖y m‖ - euclideanGibbsG 1 φ₂ ‖x n‖ ‖y m‖| ≤
        4 * |φ₁ - φ₂| := by
    intro n m φ₁ φ₂
    have h := euclideanGibbsG_lipschitz (ε := 1) (R := Real.sqrt 2) zero_lt_one
      (norm_nonneg _) (norm_nonneg _) (hnorm_x n) (hnorm_y m) φ₁ φ₂
    have h4 : 2 * (Real.sqrt 2) ^ 2 / 1 = 4 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rwa [h4] at h
  refine ⟨x, y, hxne, hyne, hx0, hy0, ?_⟩
  simpa using thm_kernel_approx_frobenius (g := euclideanGibbsG 1) (G := 4) (P := 10)
    (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0 hlip

end

end

end Papers.arxiv_2301_12065

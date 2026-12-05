module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12019.GreedyAlgorithm
public import Papers.arxiv_2301_12019.PerthVariogram

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Compiling Counterexamples for Source Discrepancies

This module provides explicit compiling counterexamples on genuine mathematical carriers for the
typographical and normalization discrepancies in `arXiv:2301.12019`:

1. `20_problem.tex` (line 43): `priorInnerBuggy_not_symmetric` shows that `uᵀ Σ_pr⁻¹ u` ignores `v`
   and fails symmetry on `ℝ²` even for `Σ_pr = I₂`.
2. `20_problem.tex` (line 100): `likelihoodBuggy_integral_ne_one` shows that the normalizing factor
   `1 / √(2^K det Σ_L)` omits `(π σ²)^K`, integrating to `√π ≠ 1` on `ℝ` (`K = 1, Σ_L = I₁,
   σ² = 1`).
3. `20_problem.tex` (lines 108, 113): `posteriorBuggyNorm_integral_ne_one` shows that integrating
   the unnormalized likelihood against the prior probability measure `dμ_pr` yields `Z(θ) = 1`
   when `G = 0`, whereas the numerator of `(108)` integrates to `√(2π) ≠ 1`.
4. `631_cholesky.tex` (Algorithm 1, line 59): `choleskyExpandNoSqrt_not_factor` shows that
   omitting `√` in `c ← s - wᵀ w` fails `C Cᵀ = Σ` on `Σ = diag(1, 4)`.
5. `632_obsComp.tex` (line 6) & `633_algorithm.tex` (line 21): `priorSpectralBuggy_ne_self`
   shows that for column-eigenvector matrix `U = [φ₁, φ₂]`, `Uᵀ D_pr U ≠ Σ_pr` when `Uᵀ ≠ U`,
   while `U D_pr Uᵀ = Σ_pr`.
6. `632_obsComp.tex` (Algorithm 3, lines 46--52): `alg3Buggy_ne_paramObsCoef` shows that placing the
   full-order state Gram matrix `S` on the right-hand side instead of `D_pr⁻¹` yields `β_G(θ) / 2`
   instead of `β_G(θ)` even with zero surrogate error.
7. `641_model.tex` (lines 88--94, 103): `perthLiteralCov_const_on_domain`,
   `perthLiteralCov_not_posDef`, and `perthMinOnlyCov_not_posDef` show that the literal
   `a + b - y(h)` variogram with `max(h/c, 1)` collapses identically to `a` on `Ω` (`det = 0`), and
   replacing `max` by `min` without inverting `a + b - y(h)` yields `det < 0`.

## Main declarations

* `Papers.arxiv_2301_12019.priorInnerBuggy`,
  `Papers.arxiv_2301_12019.priorInnerBuggy_not_symmetric`
* `Papers.arxiv_2301_12019.likelihoodBuggy_integral_ne_one`
* `Papers.arxiv_2301_12019.posteriorBuggyNorm_integral_ne_one`
* `Papers.arxiv_2301_12019.choleskyExpandNoSqrt`,
  `Papers.arxiv_2301_12019.choleskyExpandNoSqrt_not_factor`
* `Papers.arxiv_2301_12019.priorSpectralBuggy_ne_self`
* `Papers.arxiv_2301_12019.alg3BuggyStateGramVal`,
  `Papers.arxiv_2301_12019.alg3Buggy_ne_paramObsCoef`
* `Papers.arxiv_2301_12019.perthLiteralCov`, `Papers.arxiv_2301_12019.perthMinOnlyCov`,
  `Papers.arxiv_2301_12019.perthLiteralCov_const_on_domain`,
  `Papers.arxiv_2301_12019.perthLiteralCov_not_posDef`,
  `Papers.arxiv_2301_12019.perthMinOnlyCov_not_posDef`

## Source correspondence

* Source discrepancies in `20_problem.tex` (lines 43, 100, 108, 113), `631_cholesky.tex` (line 59),
  `632_obsComp.tex` (lines 6, 46--52), `633_algorithm.tex` (line 21), and `641_model.tex`
  (lines 88--94, 103).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_12019

section SourceErrata

/-- Typo in the printed prior inner product formula `uᵀ Σ_pr⁻¹ u` ignoring the second argument `v`
(`20_problem.tex`, line 43). -/
noncomputable def priorInnerBuggy {M : ℕ} (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (u _v : Fin M → ℝ) : ℝ :=
  u ⬝ᵥ (SigmaPr⁻¹ *ᵥ u)

/-- Counterexample showing `priorInnerBuggy` fails symmetry on `ℝ^2` with `Σ_pr = I₂`. -/
theorem priorInnerBuggy_not_symmetric :
    ∃ (SigmaPr : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ),
      SigmaPr.PosDef ∧ priorInnerBuggy SigmaPr u v ≠ priorInnerBuggy SigmaPr v u := by
  refine ⟨1, ![1, 0], ![0, 0], ?_, ?_⟩
  · rw [← Matrix.diagonal_one]
    exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
  · simp [priorInnerBuggy]

/-- Counterexample showing the printed Gaussian likelihood density (`20_problem.tex`, line 100)
omitting `π σ²` inside `√((2πσ²)^K det Σ_L)` integrates to `√π ≠ 1` over `ℝ` (`K = 1, Σ_L = I₁,
σ² = 1`). -/
theorem likelihoodBuggy_integral_ne_one :
    (∫ d : ℝ, (1 / Real.sqrt (2 * 1)) * Real.exp (-(1 / 2 : ℝ) * d ^ 2)) = Real.sqrt Real.pi ∧
      (∫ d : ℝ, (1 / Real.sqrt (2 * 1)) * Real.exp (-(1 / 2 : ℝ) * d ^ 2)) ≠ 1 := by
  have hint : (∫ d : ℝ, (1 / Real.sqrt (2 * 1)) * Real.exp (-(1 / 2 : ℝ) * d ^ 2)) =
      Real.sqrt Real.pi := by
    rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hdiv, mul_one, Real.sqrt_mul (by norm_num)]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  refine ⟨hint, ?_⟩
  rw [hint]
  have hpi : (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
  exact (by simpa using Real.sqrt_lt_sqrt (by norm_num) hpi : (1 : ℝ) < Real.sqrt Real.pi).ne'

/-- Counterexample showing the posterior normalization mismatch between `(108)` and `(113)` of
`20_problem.tex`: when `M = 1, Σ_pr = I₁, G = 0, d = 0, σ² = 1`, `Z(θ) = ∫_ℝ 1 dμ_pr = 1`, while
the numerator of `(108)` divided by `Z(θ)` integrates to `√(2π) ≠ 1`. -/
theorem posteriorBuggyNorm_integral_ne_one :
    let Z_buggy : ℝ :=
      ∫ u : ℝ, (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
    Z_buggy = 1 ∧
      (∫ u : ℝ, (1 / Z_buggy) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) = Real.sqrt (2 * Real.pi) ∧
      (∫ u : ℝ, (1 / Z_buggy) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) ≠ 1 := by
  intro Z_buggy
  have hZ : Z_buggy = 1 := by
    dsimp [Z_buggy]
    rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [mul_one, hdiv]
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
    field_simp
  have hnum : (∫ u : ℝ, (1 / Z_buggy) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
      Real.sqrt (2 * Real.pi) := by
    simp_rw [hZ, div_one, one_mul]
    rw [integral_gaussian (1 / 2 : ℝ)]
    have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hdiv]
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hne : Real.sqrt (2 * Real.pi) ≠ 1 :=
    (by simpa using Real.sqrt_lt_sqrt (by norm_num) hpi : (1 : ℝ) < Real.sqrt (2 * Real.pi)).ne'
  refine ⟨hZ, hnum, by rwa [hnum]⟩

/-- Buggy incremental Cholesky update omitting the square root on the diagonal entry `s - wᵀ w`
(`631_cholesky.tex`, Algorithm 1, line 59). -/
noncomputable def choleskyExpandNoSqrt {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (v : Fin K → ℝ) (s : ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  let w : Fin K → ℝ := C⁻¹ *ᵥ v
  let c : ℝ := s - w ⬝ᵥ w
  blockBorder C w 0 c

/-- Counterexample showing `choleskyExpandNoSqrt` fails to factorize positive-definite covariance
matrices (`diag(1, 4)`). -/
theorem choleskyExpandNoSqrt_not_factor :
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let C : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let v : Fin 1 → ℝ := ![0]
    let s : ℝ := 4
    Sigma.PosDef ∧ C * Cᵀ = Sigma.submatrix Fin.castSucc Fin.castSucc ∧
      choleskyExpandNoSqrt C v s * (choleskyExpandNoSqrt C v s)ᵀ ≠ Sigma := by
  intro Sigma C v s
  have hPos : Sigma.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSub : C * Cᵀ = Sigma.submatrix Fin.castSucc Fin.castSucc := by
    ext i j; fin_cases i; fin_cases j; simp [C, Sigma, Matrix.mul_apply]
  refine ⟨hPos, hSub, fun hEq ↦ ?_⟩
  have hv0 : v = 0 := by ext i; fin_cases i; rfl
  have hCbug : choleskyExpandNoSqrt C v s = blockBorder C 0 0 4 := by
    simp [choleskyExpandNoSqrt, hv0, s]
  have hmul : choleskyExpandNoSqrt C v s * (choleskyExpandNoSqrt C v s)ᵀ =
      blockBorder (C * Cᵀ) 0 0 (4 * 4) := by
    rw [hCbug, transpose_blockBorder, blockBorder_mul]
    congr 1
    · ext i j; simp
    · simp
    · simp
    · simp
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M (Fin.last 1) (Fin.last 1))
    (hmul.symm.trans hEq)
  rw [blockBorder_last_last] at hentry
  have hsig : Sigma (Fin.last 1) (Fin.last 1) = 4 := by simp [Sigma]
  rw [hsig] at hentry
  norm_num at hentry

/-- Counterexample for `632_obsComp.tex` (line 6) and `633_algorithm.tex` (line 21): when
`U = [φ₁, φ₂]` has orthonormal eigenvector columns of symmetric positive-definite `Σ_pr` and `D_pr`
contains the corresponding eigenvalues in decreasing order, `Σ_pr = U D_pr Uᵀ`, whereas
`Uᵀ D_pr U ≠ Σ_pr`. -/
theorem priorSpectralBuggy_ne_self :
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let SigmaPr : Matrix (Fin 2) (Fin 2) ℝ := U * D * Uᵀ
    SigmaPr.PosDef ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ j : Fin 2, SigmaPr *ᵥ (fun i ↦ U i j) = D j j • (fun i ↦ U i j)) ∧
      Uᵀ * D * U ≠ SigmaPr := by
  intro U D SigmaPr
  have hUTU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> norm_num
  have hUUT : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> norm_num
  have hSigma_eval : SigmaPr = !![34 / 25, 12 / 25; 12 / 25, 41 / 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp [SigmaPr]
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, U, D, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.of_apply]
        norm_num
  have hSigma_symm : SigmaPr.IsHermitian := by
    rw [hSigma_eval, Matrix.IsHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hDpos : D.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPos : SigmaPr.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSigma_symm fun v hv ↦ ?_
    simp only [star_trivial]
    have hq : v ⬝ᵥ (SigmaPr *ᵥ v) = (Uᵀ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᵀ *ᵥ v)) := by
      calc v ⬝ᵥ (SigmaPr *ᵥ v)
          = v ⬝ᵥ (U *ᵥ (D *ᵥ (Uᵀ *ᵥ v))) := by
              dsimp [SigmaPr]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (v ᵥ* U) ⬝ᵥ (D *ᵥ (Uᵀ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = (Uᵀ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᵀ *ᵥ v)) := by
              rw [← Matrix.vecMul_transpose Uᵀ v, Matrix.transpose_transpose]
    have hw_ne : Uᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      have h1 : (U * Uᵀ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rwa [hUUT, Matrix.one_mulVec] at h1
    rw [hq]
    simpa using hDpos.re_dotProduct_pos hw_ne
  have heig : ∀ j : Fin 2, SigmaPr *ᵥ (fun i ↦ U i j) = D j j • (fun i ↦ U i j) := fun j ↦ by
    rw [hSigma_eval]
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [U, D, Matrix.mulVec, dotProduct] <;> norm_num
  have hne : Uᵀ * D * U ≠ SigmaPr := fun heq ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    rw [hSigma_eval, Matrix.mul_apply, Fin.sum_univ_two] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_two, U, D, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.of_apply] at h01
    norm_num at h01
  exact ⟨hPos, hUTU, hUUT, heig, hne⟩

/-- Positive definiteness of the restricted full-order state Gram matrix `S_{i,j} = ⟨x_θ(φ_i),
x_θ(φ_j)⟩_X` when `stateMap θ` is injective. -/
theorem stateGram_posDef {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (hinj : Function.Injective (stateMap θ)) (n : ℕ) (hnM : n + 1 ≤ m + 1) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      ⟪stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM i)),
       stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))⟫_ℝ).PosDef := by
  let Sfull : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j : Fin (n + 1) ↦
    ⟪stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM i)),
     stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))⟫_ℝ
  have hherm : Sfull.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; simp [Sfull, real_inner_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun c hc ↦ ?_
  simp only [star_trivial]
  let u : Fin (m + 1) → ℝ :=
    ∑ j : Fin (n + 1), c j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
  have hu : u ≠ 0 := fun h0 ↦ hc (by
    ext i
    have hdot : priorEigenvector hSigmaPr (Fin.castLE hnM i) ⬝ᵥ u = 0 := by
      rw [h0, dotProduct_zero]
    dsimp [u] at hdot
    rw [dotProduct_sum] at hdot
    simp only [dotProduct_smul, smul_eq_mul, priorEigenvector_dotProduct hSigmaPr] at hdot
    have hinj' : ∀ j : Fin (n + 1),
        (if Fin.castLE hnM i = Fin.castLE hnM j then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := fun j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castLE hnM i ≠ Fin.castLE hnM j :=
          fun h ↦ hij (Fin.castLE_injective hnM h)
        simp [hij, hne]
    simpa [hinj'] using hdot)
  have hxu : stateMap θ u ≠ 0 := fun h0 ↦ hu (hinj (by simpa using h0))
  have hquad : c ⬝ᵥ (Sfull *ᵥ c) = ‖stateMap θ u‖ ^ 2 := by
    dsimp [u, Sfull]
    rw [map_sum]; simp_rw [map_smul]
    have hsq : ‖∑ j : Fin (n + 1),
        c j • stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))‖ ^ 2 =
        ⟪∑ j : Fin (n + 1), c j • stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j)),
         ∑ j : Fin (n + 1), c j • stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))⟫_ℝ := by
      simp
    rw [hsq]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, conj_trivial,
      dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]; ring
  rw [hquad]
  exact sq_pos_of_pos (norm_pos_iff.mpr hxu)

/-- Buggy restricted surrogate observability computation using the full-order state Gram matrix `S`
on the right-hand side instead of `D_N⁻¹` (`632_obsComp.tex`, Algorithm 3, lines 46--52). -/
noncomputable def alg3BuggyStateGramVal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {k m p : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (stateMap surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (hinj : Function.Injective (stateMap θ)) : ℝ :=
  let n := min m k
  let hnM : n + 1 ≤ m + 1 := restrictedDim_le_left m k
  let hA := restrictedObsGram_posSemidef hSigmaL hSigmaPr (n + 1) hnM obs surrogateMap θ
  let hS := stateGram_posDef hSigmaPr stateMap θ hinj n hnM
  Real.sqrt (genMinEigenvalue hA hS)

private lemma rayleigh_eq_one_of_two_smul {SigmaL SigmaPr : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigmaL : SigmaL = 1) (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin 1 → ℝ) → (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (obs : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
    (hobs_state : ∀ u : Fin 2 → ℝ, obs (stateMap 0 u) = (2 : ℝ) • u)
    (hnorm_state : ∀ u : Fin 2 → ℝ, ‖stateMap 0 u‖ ^ 2 = 4 * (u ⬝ᵥ u))
    (c : Fin (min 1 1 + 1) → ℝ) (hc : c ≠ 0) (hnM : min 1 1 + 1 ≤ 1 + 1) :
    let Mres := restrictedObsMatrix hSigmaPr (min 1 1 + 1) hnM obs stateMap 0
    let Sfull : Matrix (Fin (min 1 1 + 1)) (Fin (min 1 1 + 1)) ℝ :=
      Matrix.of fun i j ↦
        ⟪stateMap 0 (priorEigenvector hSigmaPr (Fin.castLE hnM i)),
         stateMap 0 (priorEigenvector hSigmaPr (Fin.castLE hnM j))⟫_ℝ
    Real.sqrt ((c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c)) / (c ⬝ᵥ (Sfull *ᵥ c))) = 1 := by
  intro Mres Sfull
  let u : Fin 2 → ℝ :=
    ∑ j : Fin (min 1 1 + 1), c j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
  have hu : u ≠ 0 := fun h0 ↦ hc (by
    ext i
    have hdot : priorEigenvector hSigmaPr (Fin.castLE hnM i) ⬝ᵥ u = 0 := by
      rw [h0, dotProduct_zero]
    dsimp [u] at hdot
    rw [dotProduct_sum] at hdot
    simp only [dotProduct_smul, smul_eq_mul, priorEigenvector_dotProduct hSigmaPr] at hdot
    have hinj' : ∀ j : Fin (min 1 1 + 1),
        (if Fin.castLE hnM i = Fin.castLE hnM j then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := fun j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castLE hnM i ≠ Fin.castLE hnM j :=
          fun h ↦ hij (Fin.castLE_injective hnM h)
        simp [hij]
    simpa [hinj'] using hdot)
  have hu_dot : u ⬝ᵥ u ≠ 0 := by
    have hne : ∃ i : Fin 2, u i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact (lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ i₀))).ne'
  have hnum : c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c) = 4 * (u ⬝ᵥ u) := by
    have hq : c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c) =
        (obs (stateMap 0 u)) ⬝ᵥ (SigmaL⁻¹ *ᵥ obs (stateMap 0 u)) := by
      calc c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c)
          = c ⬝ᵥ (Mresᵀ *ᵥ (SigmaL⁻¹ *ᵥ (Mres *ᵥ c))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (c ᵥ* Mresᵀ) ⬝ᵥ (SigmaL⁻¹ *ᵥ (Mres *ᵥ c)) := Matrix.dotProduct_mulVec _ _ _
        _ = (Mres *ᵥ c) ⬝ᵥ (SigmaL⁻¹ *ᵥ (Mres *ᵥ c)) := by rw [Matrix.vecMul_transpose]
        _ = (obs (stateMap 0 u)) ⬝ᵥ (SigmaL⁻¹ *ᵥ obs (stateMap 0 u)) := by
              rw [restrictedObsMatrix_mulVec]
    rw [hq, hobs_state, hSigmaL]
    simp only [inv_one, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hden : c ⬝ᵥ (Sfull *ᵥ c) = 4 * (u ⬝ᵥ u) := by
    have hq : c ⬝ᵥ (Sfull *ᵥ c) = ‖stateMap 0 u‖ ^ 2 := by
      dsimp [u, Sfull]; rw [map_sum]; simp_rw [map_smul, ← real_inner_self_eq_norm_sq]
      simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, conj_trivial,
        dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]; ring
    rw [hq, hnorm_state]
  rw [hnum, hden, div_self (mul_ne_zero (by norm_num) hu_dot), Real.sqrt_one]

/-- Counterexample showing `alg3BuggyStateGramVal` disagrees with `paramObsCoef` (`β_G(θ) / 2 ≠
β_G(θ)`) whenever `S ≠ D_N⁻¹`, even with zero surrogate error (`surrogateMap = stateMap`). -/
theorem alg3Buggy_ne_paramObsCoef :
    let SigmaL : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaPr : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hSigmaL : SigmaL.PosDef := by
      change (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef
      rw [← Matrix.diagonal_one]; exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
    let hSigmaPr : SigmaPr.PosDef := by
      change (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef
      rw [← Matrix.diagonal_one]; exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
    let stateMap : (Fin 1 → ℝ) → (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (2 : ℝ) • (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
    let obs : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
    let θ : Fin 1 → ℝ := 0
    have hinj : Function.Injective (stateMap θ) := fun u v huv ↦
      smul_right_injective (Fin 2 → ℝ) (by norm_num : (2 : ℝ) ≠ 0)
        (by simpa [stateMap] using congrArg WithLp.ofLp huv)
    alg3BuggyStateGramVal hSigmaL hSigmaPr obs stateMap stateMap θ hinj =
        paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) / 2 ∧
      alg3BuggyStateGramVal hSigmaL hSigmaPr obs stateMap stateMap θ hinj ≠
        paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) := by
  intro SigmaL SigmaPr hSigmaL hSigmaPr stateMap obs θ hinj
  have hobs_state : ∀ u : Fin 2 → ℝ, obs (stateMap 0 u) = (2 : ℝ) • u := fun u ↦ by
    ext i; simp [obs, stateMap]
  have hnorm_state : ∀ u : Fin 2 → ℝ, ‖stateMap 0 u‖ ^ 2 = 4 * (u ⬝ᵥ u) := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [stateMap, smul_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((2 : ℝ) * u i) ^ 2 = 4 * (u i * u i); ring
  have hβ : paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) = 2 := by
    have hratio : ∀ u : Fin 2 → ℝ, u ≠ 0 →
        dataNorm SigmaL (paramToObsMap obs stateMap θ u) / priorNorm SigmaPr u = 2 := fun u hu ↦ by
      have hu_dot : 0 < u ⬝ᵥ u := by
        have hne : ∃ i : Fin 2, u i ≠ 0 := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne
        exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
          (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ i₀))
      have hnum : dataNorm SigmaL (paramToObsMap obs stateMap θ u) =
          2 * Real.sqrt (u ⬝ᵥ u) := by
        rw [dataNorm_apply, paramToObsMap_apply]
        have hobs_u : obs (stateMap θ u) = (2 : ℝ) • u := hobs_state u
        rw [hobs_u]
        simp only [SigmaL, inv_one, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, ← mul_assoc]
        have h4 : (2 : ℝ) * 2 * (u ⬝ᵥ u) = 2 ^ 2 * (u ⬝ᵥ u) := by ring
        rw [h4, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
      have hden : priorNorm SigmaPr u = Real.sqrt (u ⬝ᵥ u) := by simp [priorNorm_apply, SigmaPr]
      rw [hnum, hden, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hu_dot).ne']
    rw [paramObsCoef_def]
    have hset : {r : ℝ | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧
        r = dataNorm SigmaL (paramToObsMap obs stateMap θ u) / priorNorm SigmaPr u} = {2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro ⟨u, hu, rfl⟩; exact hratio u hu
      · subst hr
        have hu0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
        exact ⟨![1, 0], hu0, (hratio ![1, 0] hu0).symm⟩
    rw [hset, csInf_singleton]
  have hbug : alg3BuggyStateGramVal hSigmaL hSigmaPr obs stateMap stateMap θ hinj = 1 := by
    dsimp only [alg3BuggyStateGramVal]
    rw [← sInf_sqrt_rayleigh_eq]
    have hnM : min 1 1 + 1 ≤ 1 + 1 := restrictedDim_le_left 1 1
    have hset : {r : ℝ | ∃ c : Fin (min 1 1 + 1) → ℝ, c ≠ 0 ∧
        let Mres := restrictedObsMatrix hSigmaPr (min 1 1 + 1) hnM obs stateMap θ
        let Sfull : Matrix (Fin (min 1 1 + 1)) (Fin (min 1 1 + 1)) ℝ :=
          Matrix.of fun i j ↦
            ⟪stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM i)),
             stateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))⟫_ℝ
        r = Real.sqrt ((c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c)) / (c ⬝ᵥ (Sfull *ᵥ c)))} =
        {1} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro ⟨c, hc, rfl⟩
        exact rayleigh_eq_one_of_two_smul rfl hSigmaPr stateMap obs hobs_state hnorm_state c hc hnM
      · subst hr
        exact ⟨Pi.single 0 1, by simp, (rayleigh_eq_one_of_two_smul rfl hSigmaPr stateMap obs
          hobs_state hnorm_state (Pi.single 0 1) (by simp) hnM).symm⟩
    rw [hset, csInf_singleton]
  rw [hbug, hβ]
  norm_num

/-- Literal printed spherical variogram covariance formula using `max(h/c, 1)` and `a + b - y(h)`
(`641_model.tex`, lines 88--94). -/
noncomputable def perthLiteralCov (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let h := horizDist x y
  perthSill + perthNugget -
    (perthSill + (perthNugget - perthSill) *
      ((3 / 2) * max (h / perthRange) 1 - (1 / 2) * (max (h / perthRange) 1) ^ 3))

/-- Variant spherical variogram formula replacing `max` with `min` in `a + b - y(h)` without
inverting the variogram. -/
noncomputable def perthMinOnlyCov (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let h := horizDist x y
  perthSill + perthNugget -
    (perthSill + (perthNugget - perthSill) *
      ((3 / 2) * min (h / perthRange) 1 - (1 / 2) * (min (h / perthRange) 1) ^ 3))

private lemma horizDist_lt_range_of_mem_domain {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ perthDomain) (hy : y ∈ perthDomain) :
    horizDist x y < perthRange := by
  rcases (mem_perthDomain_iff x).mp hx with ⟨_, ⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩
  rcases (mem_perthDomain_iff y).mp hy with ⟨_, ⟨hy1l, hy1u⟩, ⟨hy2l, hy2u⟩⟩
  have hsq : (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 < perthRange ^ 2 := by
    have h1 : (x 1 - y 1) ^ 2 < 1 := by nlinarith
    have h2 : (x 2 - y 2) ^ 2 < 1 := by nlinarith
    have hr : (2 : ℝ) < perthRange ^ 2 := by rw [perthRange_def]; norm_num
    linarith
  rw [horizDist_def]
  exact lt_of_pow_lt_pow_left₀ 2 (by rw [perthRange_def]; norm_num)
    (by rw [Real.sq_sqrt (by positivity)]; exact hsq)

/-- On the entire Perth Basin domain `Ω`, `perthLiteralCov` collapses to the constant `perthSill`.
-/
theorem perthLiteralCov_const_on_domain {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ perthDomain) (hy : y ∈ perthDomain) :
    perthLiteralCov x y = perthSill := by
  have hdiv : horizDist x y / perthRange ≤ 1 :=
    (div_le_one (by rw [perthRange_def]; norm_num)).mpr (horizDist_lt_range_of_mem_domain hx hy).le
  dsimp [perthLiteralCov]
  rw [max_eq_right hdiv]
  ring

/-- Counterexample showing `perthLiteralCov` yields a singular (`det = 0`), non-positive-definite
covariance matrix for distinct points in `Ω`. -/
theorem perthLiteralCov_not_posDef :
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.05, 0.2, 0.3]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.05, 0.7, 0.8]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ perthLiteralCov (![p₀, p₁] i) (![p₀, p₁] j)
    p₀ ∈ perthDomain ∧ p₁ ∈ perthDomain ∧ p₀ ≠ p₁ ∧ M.det = 0 ∧ ¬ M.PosDef := by
  intro p₀ p₁ M
  have hp₀ : p₀ ∈ perthDomain := by simp [p₀, mem_perthDomain_iff]; norm_num
  have hp₁ : p₁ ∈ perthDomain := by simp [p₁, mem_perthDomain_iff]; norm_num
  have hne : p₀ ≠ p₁ := fun heq ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) heq
    simp [p₀, p₁] at h1; norm_num at h1
  have hM : M = Matrix.of fun _ _ : Fin 2 ↦ perthSill := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, perthLiteralCov_const_on_domain, hp₀, hp₁]
  have hdet : M.det = 0 := by rw [hM, Matrix.det_fin_two]; simp
  refine ⟨hp₀, hp₁, hne, hdet, fun hpos ↦ hpos.det_pos.ne' hdet⟩

/-- Counterexample showing `perthMinOnlyCov` yields a covariance matrix with negative determinant
(hence not positive definite) for distinct points in `Ω`. -/
theorem perthMinOnlyCov_not_posDef :
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.05, 0.2, 0.3]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.05, 0.7, 0.8]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ perthMinOnlyCov (![p₀, p₁] i) (![p₀, p₁] j)
    p₀ ∈ perthDomain ∧ p₁ ∈ perthDomain ∧ p₀ ≠ p₁ ∧ M.det < 0 ∧ ¬ M.PosDef := by
  intro p₀ p₁ M
  have hp₀ : p₀ ∈ perthDomain := by simp [p₀, mem_perthDomain_iff]; norm_num
  have hp₁ : p₁ ∈ perthDomain := by simp [p₁, mem_perthDomain_iff]; norm_num
  have hne : p₀ ≠ p₁ := fun heq ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) heq
    simp [p₀, p₁] at h1; norm_num at h1
  have hdiag0 : perthMinOnlyCov p₀ p₀ = perthNugget := by simp [perthMinOnlyCov]
  have hdiag1 : perthMinOnlyCov p₁ p₁ = perthNugget := by simp [perthMinOnlyCov]
  have hsymm : perthMinOnlyCov p₁ p₀ = perthMinOnlyCov p₀ p₁ := by
    simp [perthMinOnlyCov, horizDist_symm p₁ p₀]
  have hdist_pos : 0 < horizDist p₀ p₁ := by
    rw [horizDist_def, Real.sqrt_pos]; simp [p₀, p₁]; norm_num
  have hc : (0 : ℝ) < perthRange := by rw [perthRange_def]; norm_num
  set t := horizDist p₀ p₁ / perthRange
  have ht_pos : 0 < t := div_pos hdist_pos hc
  have ht_lt : t < 1 := (div_lt_one hc).mpr (horizDist_lt_range_of_mem_domain hp₀ hp₁)
  have ht_sq : t ^ 2 < 1 := by nlinarith
  have hoff_gt : perthNugget < perthMinOnlyCov p₀ p₁ := by
    have hpoly : 0 < (3 / 2 : ℝ) * t - (1 / 2) * t ^ 3 := by nlinarith
    have hsill : 0 < perthSill - perthNugget := by rw [perthSill_def, perthNugget_def]; norm_num
    have heq : perthMinOnlyCov p₀ p₁ =
        perthNugget + (perthSill - perthNugget) * ((3 / 2) * t - (1 / 2) * t ^ 3) := by
      dsimp [perthMinOnlyCov]; rw [min_eq_left ht_lt.le]; ring
    rw [heq]; nlinarith
  have hnugget : (0 : ℝ) < perthNugget := by rw [perthNugget_def]; norm_num
  have hdet : M.det < 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hdiag0, hdiag1, hsymm]
    nlinarith
  refine ⟨hp₀, hp₁, hne, hdet, fun hpos ↦ lt_asymm hdet hpos.det_pos⟩

end SourceErrata

end Papers.arxiv_2301_12019

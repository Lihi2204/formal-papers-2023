module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Vinas, Arash A. Amini, "Step and
   Smooth Decompositions as Topological Clustering", arXiv:2311.05756,
   https://arxiv.org/abs/2311.05756. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05756.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Step and Smooth Decompositions: One-Step KRR Analysis

Formalization of Section 3.1 (`sec:one:step:analysis`) and Appendix B.1 of *Step and Smooth
Decompositions as Topological Clustering* (`arXiv:2311.05756`).

## Main declarations

* `fhatVec`, `sortedEigenvalues`, `eigenbasisMatrix`, `spectral_decomp_sorted`,
  `fhatVec_eigenCoords`: KRR predictor $\widehat{\bm f} = K(K + \tau I_n)^{-1}\bm y$, descending
  eigenvalues $\lambda_0 \ge \cdots \ge \lambda_{n-1} \ge 0$, eigenbasis $V$, and
  $V^\top \widehat{\bm f}$.
* `covariance_eq_ite_of_iIndepFun`, `oneStepMSE_decomp`, `oneStepMSE_decomp_of_iIndepFun`:
  expected one-step MSE decomposition on a probability space (`arxiv.tex:556-567`).
* `ψInv`, `ψInv_def`, `spectralFilter_inv_lower_bound`: inverse spectral filter $\psi^{-1}(t)$
  and lower bound $\psi^{-1}(t) \ge \tau t^{1/2}(1-t)^{-1/2}$ (`supp2.tex:174`).
* `filteredStepNorm_le_base`, `filteredStepNorm_le_of_beta`, `filteredStepNorm_le_max_of_beta`,
  `filteredStepNorm_le_sInf`, `filteredStepNorm_le_at_two`, `filteredStepNorm_le_fixed_exponent`,
  `filteredStepNorm_le_fixed_exponent_of_abs_le`: layer-cake spectral tail bounds
  (`supp2.tex:153-195`, `arxiv.tex:608-624`).
* `prop_beta_lem_counterexample`, `not_universal_constant_prop_beta_lem`: counterexample at
  $\beta = 2$ disproving the universal-constant bound (`arxiv.tex:620`).
* `eventually_le_of_zero_lt_liminf`, `asymptotic_oneStep_mse_tendsto_zero`,
  `asymptotic_oneStep_mse_tendsto_zero_of_liminf`: asymptotic consistency (`arxiv.tex:658-663`).

## Formalization Notes

* `arxiv.tex:558` omits $\Gamma_\tau$ on $-V^\top\bm\varepsilon$ (`560,566` use
  $-\Gamma_\tau V^\top\bm\varepsilon$).
* `arxiv.tex:620` fails with a universal constant at $\beta = 2$ due
  to the log factor in `supp2.tex:194`; disproved in `not_universal_constant_prop_beta_lem` and
  repaired in `filteredStepNorm_le_fixed_exponent` and `filteredStepNorm_le_at_two`.
-/

public section

namespace Papers.arxiv_2311_05756

open Filter MeasureTheory Matrix
open scoped BigOperators Topology

section EigenbasisAndKRR

/-- One-step KRR vector $\widehat{\bm f} = K (K + \tau I_n)^{-1} \bm y$. -/
noncomputable def fhatVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  K *ᵥ ((K + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y)

/-- Definitional unfolding of `fhatVec`. -/
theorem fhatVec_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (y : Fin n → ℝ) :
    fhatVec K τ y = K *ᵥ ((K + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y) := by rfl

/-- Linearity of `fhatVec` in the observation vector `y`. -/
theorem fhatVec_add {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (y₁ y₂ : Fin n → ℝ) :
    fhatVec K τ (y₁ + y₂) = fhatVec K τ y₁ + fhatVec K τ y₂ := by
  simp only [fhatVec_def, mulVec_add]

/-- Descending eigenvalues $\lambda_0 \ge \cdots \ge \lambda_{n-1} \ge 0$ of a PSD matrix. -/
noncomputable def sortedEigenvalues {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : Fin n → ℝ :=
  fun i ↦ hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional unfolding of `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    sortedEigenvalues hK =
      fun i ↦ hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

@[simp]
theorem sortedEigenvalues_apply {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (i : Fin n) :
    sortedEigenvalues hK i =
      hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- The sorted eigenvalues of a PSD matrix are antitone (nonincreasing). -/
theorem sortedEigenvalues_antitone {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : Antitone (sortedEigenvalues hK) :=
  fun _ _ hij ↦ hK.isHermitian.eigenvalues₀_antitone hij

/-- Every sorted eigenvalue of a PSD matrix is nonnegative. -/
theorem sortedEigenvalues_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (i : Fin n) : 0 ≤ sortedEigenvalues hK i :=
  hK.eigenvalues₀_nonneg _

/-- Permutation matching `eigenvalues₀` indexing to `hK.isHermitian.eigenvalues`. -/
noncomputable def eigenPerm (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

/-- Orthogonal eigenbasis matrix $V$ with $K = V \mathrm{diag}(\lambda) V^\top$. -/
noncomputable def eigenbasisMatrix {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i (eigenPerm n j)

/-- Definitional unfolding of `eigenbasisMatrix`. -/
theorem eigenbasisMatrix_def {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    eigenbasisMatrix hK = Matrix.of fun i j ↦
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i (eigenPerm n j) := by
  rfl

@[simp]
theorem eigenbasisMatrix_apply {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (i j : Fin n) :
    eigenbasisMatrix hK i j =
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i (eigenPerm n j) := by
  rfl

/-- Left orthogonality $V V^\top = I_n$ for `eigenbasisMatrix hK`. -/
theorem eigenbasisMatrix_mul_transpose {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : eigenbasisMatrix hK * (eigenbasisMatrix hK)ᵀ = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hK.isHermitian.eigenvectorUnitary
  ext i j; simp only [Matrix.mul_apply, eigenbasisMatrix_apply, Matrix.transpose_apply]
  rw [Equiv.sum_comp (eigenPerm n) (fun m ↦ U i m * U j m)]
  simpa [U, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hU i) j

/-- Right orthogonality $V^\top V = I_n$ for `eigenbasisMatrix hK`. -/
theorem eigenbasisMatrix_transpose_mul {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : (eigenbasisMatrix hK)ᵀ * eigenbasisMatrix hK = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
  ext i j; simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    (eigenPerm n).injective.eq_iff] using
    congrFun (congrFun hU (eigenPerm n i)) (eigenPerm n j)

/-- Spectral decomposition $K = V \mathrm{diag}(\lambda) V^\top$ in descending order. -/
theorem spectral_decomp_sorted {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    K = eigenbasisMatrix hK * Matrix.diagonal (sortedEigenvalues hK) *
      (eigenbasisMatrix hK)ᵀ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
  have hspec : K = U * Matrix.diagonal hK.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hK.isHermitian.spectral_theorem
  have heig : ∀ k : Fin n, sortedEigenvalues hK k = hK.isHermitian.eigenvalues (eigenPerm n k) :=
    fun k ↦ (hK.isHermitian.eigenvalues_apply_equivOfCardEq
      (Fin.cast (Fintype.card_fin n).symm k)).symm
  ext i j; conv_lhs => rw [hspec]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, eigenbasisMatrix_apply, heig]
  exact (Equiv.sum_comp (eigenPerm n)
    (fun m ↦ U i m * hK.isHermitian.eigenvalues m * U j m)).symm

/-- Preservation of squared Euclidean norm under orthogonal change of coordinates `Vᵀ *ᵥ x`. -/
theorem sum_sq_transpose_mulVec_eq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hVVt : V * Vᵀ = 1)
    (x : Fin n → ℝ) : ∑ i : Fin n, (Vᵀ *ᵥ x) i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  have hdot : (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [congrArg (· ⬝ᵥ (Vᵀ *ᵥ x)) (Matrix.mulVec_transpose V x),
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
  simpa only [dotProduct, sq] using hdot

/-- Entrywise bound `|g i| ≤ B` implies `(n : ℝ)⁻¹ * ∑ i, (Vᵀ *ᵥ g) i ^ 2 ≤ B ^ 2`. -/
theorem sum_sq_eigenCoords_le_of_abs_le {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hVVt : V * Vᵀ = 1) {g : Fin n → ℝ} {B : ℝ} (hg : ∀ i : Fin n, |g i| ≤ B) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (Vᵀ *ᵥ g) i ^ 2 ≤ B ^ 2 := by
  rw [sum_sq_transpose_mulVec_eq hVVt]
  have hsum : ∑ i : Fin n, g i ^ 2 ≤ (n : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ (sq_abs (g i)).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hg i) 2)).trans_eq (by simp)
  rcases eq_or_lt_of_le (Nat.cast_nonneg n : (0 : ℝ) ≤ n) with hn0 | hn
  · rw [← hn0, _root_.inv_zero, zero_mul]; positivity
  · exact (inv_mul_le_iff₀ hn).mpr hsum

/-- Eigen-coordinate formula for `fhatVec` given any orthogonal diagonalization. -/
theorem fhatVec_eigenCoords_of_decomp {n : ℕ} {K V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hVVt : V * Vᵀ = 1) (hVtV : Vᵀ * V = 1) (hspec : K = V * Matrix.diagonal lam * Vᵀ)
    (hlam : ∀ i : Fin n, 0 ≤ lam i) {τ : ℝ} (hτ : 0 < τ) (y : Fin n → ℝ) :
    Vᵀ *ᵥ fhatVec K τ y = fun i ↦ (lam i / (lam i + τ)) * (Vᵀ *ᵥ y) i := by
  have hsum_pos : ∀ i : Fin n, lam i + τ ≠ 0 :=
    fun i ↦ (add_pos_of_nonneg_of_pos (hlam i) hτ).ne'
  have hKτ : K + τ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      V * Matrix.diagonal (fun i ↦ lam i + τ) * Vᵀ := by
    have hdiag : Matrix.diagonal lam + τ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ lam i + τ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hdiag, hspec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hVVt, Matrix.mul_assoc]
  let invD : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (lam i + τ)⁻¹
  have hinv_right : (K + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (V * invD * Vᵀ) = 1 := by
    have hD : Matrix.diagonal (fun i ↦ lam i + τ) * invD = 1 := by
      dsimp only [invD]; rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hsum_pos]
    rw [hKτ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ, hVtV, Matrix.one_mul, ← Matrix.mul_assoc _ invD, hD,
      Matrix.one_mul, hVVt]
  have hprod : Vᵀ * (V * Matrix.diagonal lam * Vᵀ * (V * invD * Vᵀ)) =
      Matrix.diagonal (fun i ↦ lam i / (lam i + τ)) * Vᵀ := by
    calc Vᵀ * (V * Matrix.diagonal lam * Vᵀ * (V * invD * Vᵀ))
        = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) * invD * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ lam i / (lam i + τ)) * Vᵀ := by
          rw [hVtV, Matrix.one_mul, Matrix.mul_one]
          simp [invD, Matrix.diagonal_mul_diagonal, div_eq_mul_inv]
  rw [fhatVec_def, Matrix.inv_eq_right_inv hinv_right, hspec]
  calc Vᵀ *ᵥ ((V * Matrix.diagonal lam * Vᵀ) *ᵥ ((V * invD * Vᵀ) *ᵥ y))
      = (Vᵀ * (V * Matrix.diagonal lam * Vᵀ * (V * invD * Vᵀ))) *ᵥ y := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ lam i / (lam i + τ)) *ᵥ (Vᵀ *ᵥ y) := by
        rw [hprod, Matrix.mulVec_mulVec]
    _ = fun i ↦ (lam i / (lam i + τ)) * (Vᵀ *ᵥ y) i := by ext i; rw [Matrix.mulVec_diagonal]

/-- Eigen-coordinate formula (`arxiv.tex:552-558`):
$V^\top \widehat{\bm f} = \Gamma_\tau V^\top \bm y$ with
$\Gamma_\tau = \mathrm{diag}(\lambda_i / (\lambda_i + \tau))$. -/
theorem fhatVec_eigenCoords {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (y : Fin n → ℝ) :
    (eigenbasisMatrix hK)ᵀ *ᵥ fhatVec K τ y =
      fun i ↦ (sortedEigenvalues hK i / (sortedEigenvalues hK i + τ)) *
        ((eigenbasisMatrix hK)ᵀ *ᵥ y) i :=
  fhatVec_eigenCoords_of_decomp (eigenbasisMatrix_mul_transpose hK)
    (eigenbasisMatrix_transpose_mul hK) (spectral_decomp_sorted hK)
    (sortedEigenvalues_nonneg hK) hτ y

/-- Uncorrelated noise covariance $\mathbb{E}[\varepsilon_i \varepsilon_j] =
\sigma^2 \mathbf{1}\{i = j\}$ from `ProbabilityTheory.iIndepFun`, mean `0`, variance `σ^2`. -/
theorem covariance_eq_ite_of_iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ ε ω i) μ)
    (hmeas : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ ε ω i) μ)
    (hmean : ∀ i : Fin n, ∫ ω, ε ω i ∂μ = 0)
    (hvar : ∀ i : Fin n, ∫ ω, ε ω i ^ 2 ∂μ = σ ^ 2) (i j : Fin n) :
    ∫ ω, ε ω i * ε ω j ∂μ = if i = j then σ ^ 2 else 0 := by
  by_cases hij : i = j
  · subst hij; simpa [sq] using hvar i
  · rw [ite_eq_right hij,
      (hindep.indepFun hij).integral_fun_mul_eq_mul_integral (hmeas i) (hmeas j),
      hmean i, hmean j, mul_zero]

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  rw [show (fun ω ↦ f ω * g ω) = fun ω ↦ ((f ω + g ω) ^ 2 - f ω ^ 2 - g ω ^ 2) / 2 from
    funext fun ω ↦ by ring]
  exact (((hf.add hg).integrable_sq.sub hf.integrable_sq).sub hg.integrable_sq).div_const 2

private lemma memLp_finset_sum_const_mul {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → Fin n → ℝ} (hmem : ∀ j : Fin n, MemLp (fun ω ↦ ε ω j) 2 μ) (c : Fin n → ℝ) :
    MemLp (fun ω ↦ ∑ j : Fin n, c j * ε ω j) 2 μ := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]; exact ((hmem j).const_smul (c j)).add ih

/-- Expected one-step KRR MSE decomposition (`arxiv.tex:556-567`):
for $\bm y = \bm f^* + \bm g^* + \bm\varepsilon$ with zero-mean uncorrelated noise of variance
$\sigma^2$. -/
theorem oneStepMSE_decomp {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (fstar gstar : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → Fin n → ℝ} (hmem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hmean : ∀ i : Fin n, ∫ ω, ε ω i ∂μ = 0)
    {σ : ℝ} (hcov : ∀ i j : Fin n, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then σ ^ 2 else 0) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (fstar i - fhatVec K τ (fstar + gstar + ε ω) i) ^ 2 ∂μ ≤
      (2 / (n : ℝ)) * ∑ i : Fin n,
          τ ^ 2 * ((eigenbasisMatrix hK)ᵀ *ᵥ fstar) i ^ 2 / (sortedEigenvalues hK i + τ) ^ 2 +
        (2 / (n : ℝ)) * ∑ i : Fin n,
          spectralFilter (sortedEigenvalues hK i) τ * ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ^ 2 +
        (σ ^ 2 / (n : ℝ)) * ∑ i : Fin n, spectralFilter (sortedEigenvalues hK i) τ := by
  let V := eigenbasisMatrix hK; let lam := sortedEigenvalues hK
  let fbreve := Vᵀ *ᵥ fstar; let gbreve := Vᵀ *ᵥ gstar
  let γ : Fin n → ℝ := fun i ↦ lam i / (lam i + τ)
  let a : Fin n → ℝ := fun i ↦ (τ / (lam i + τ)) * fbreve i - γ i * gbreve i
  let η : Fin n → Ω → ℝ := fun i ω ↦ (Vᵀ *ᵥ ε ω) i
  have hη_eq : ∀ i, η i = fun ω ↦ ∑ j : Fin n, V j i * ε ω j := fun i ↦ by
    ext ω; simp [η, Matrix.mulVec, dotProduct]
  have hη_mem : ∀ i : Fin n, MemLp (η i) 2 μ := fun i ↦
    hη_eq i ▸ memLp_finset_sum_const_mul hmem (fun j ↦ V j i)
  have hη_mean : ∀ i : Fin n, ∫ ω, η i ω ∂μ = 0 := fun i ↦ by
    rw [hη_eq i, integral_finsetSum _ fun j _ ↦ ((hmem j).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hmean]
  have hη_var : ∀ i : Fin n, ∫ ω, η i ω ^ 2 ∂μ = σ ^ 2 := fun i ↦ by
    have hsq : ∀ ω, η i ω ^ 2 = ∑ j : Fin n, ∑ k : Fin n, V j i * V k i * (ε ω j * ε ω k) :=
      fun ω ↦ by
        simp only [η, Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hint : ∀ j k : Fin n, Integrable (fun ω ↦ V j i * V k i * (ε ω j * ε ω k)) μ :=
      fun j k ↦ (integrable_mul_of_memLp_two (hmem j) (hmem k)).const_mul _
    simp_rw [hsq]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
    have hVtV : ∑ j : Fin n, V j i * V j i = 1 := by
      simpa [V, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (eigenbasisMatrix_transpose_mul hK) i) i
    calc ∑ j : Fin n, ∫ ω, ∑ k : Fin n, V j i * V k i * (ε ω j * ε ω k) ∂μ
        = ∑ j : Fin n, V j i * V j i * σ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_finsetSum _ fun k _ ↦ hint j k]; simp_rw [integral_const_mul, hcov]; simp
      _ = σ ^ 2 := by rw [← Finset.sum_mul, hVtV, one_mul]
  have hcoord : ∀ ω i, (Vᵀ *ᵥ (fstar - fhatVec K τ (fstar + gstar + ε ω))) i =
      a i - γ i * η i ω := fun ω i ↦ by
    have hpos : lam i + τ ≠ 0 := (add_pos_of_nonneg_of_pos (sortedEigenvalues_nonneg hK i) hτ).ne'
    have h1 : 1 - γ i = τ / (lam i + τ) := by dsimp only [γ]; field_simp [hpos]; ring
    have hsub : Vᵀ *ᵥ (fstar - fhatVec K τ (fstar + gstar + ε ω)) =
        fbreve - (Vᵀ *ᵥ fhatVec K τ (fstar + gstar + ε ω)) := by
      rw [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, sub_eq_add_neg]
    rw [hsub, Pi.sub_apply, congrFun (fhatVec_eigenCoords hK hτ (fstar + gstar + ε ω)) i,
      show ((eigenbasisMatrix hK)ᵀ *ᵥ (fstar + gstar + ε ω)) i =
        fbreve i + gbreve i + η i ω by simp [fbreve, gbreve, η, V, Matrix.mulVec_add]]
    dsimp only [a, lam, γ] at h1 ⊢; linear_combination fbreve i * h1
  have hmse_ω : ∀ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
      (fstar i - fhatVec K τ (fstar + gstar + ε ω) i) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (a i - γ i * η i ω) ^ 2 := fun ω ↦ by
    congr 1; change ∑ i : Fin n, (fstar - fhatVec K τ (fstar + gstar + ε ω)) i ^ 2 = _
    rw [← sum_sq_transpose_mulVec_eq (eigenbasisMatrix_mul_transpose hK)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord ω i]
  have hterm_val : ∀ i : Fin n,
      ∫ ω, (a i - γ i * η i ω) ^ 2 ∂μ = a i ^ 2 + σ ^ 2 * spectralFilter (lam i) τ := fun i ↦ by
    have hint1 : Integrable (fun _ : Ω ↦ a i ^ 2) μ := integrable_const _
    have hint2 : Integrable (fun ω ↦ (-2 * a i * γ i) * η i ω) μ :=
      ((hη_mem i).integrable one_le_two).const_mul _
    have hint12 : Integrable (fun ω ↦ a i ^ 2 + (-2 * a i * γ i) * η i ω) μ := hint1.add hint2
    simp_rw [show ∀ ω, (a i - γ i * η i ω) ^ 2 =
        a i ^ 2 + (-2 * a i * γ i) * η i ω + γ i ^ 2 * η i ω ^ 2 from fun ω ↦ by ring]
    rw [integral_add hint12 ((hη_mem i).integrable_sq.const_mul _), integral_add hint1 hint2,
      integral_const, probReal_univ, one_smul, integral_const_mul, hη_mean i, mul_zero,
      add_zero, integral_const_mul, hη_var i,
      show γ i ^ 2 = spectralFilter (lam i) τ by
        rw [spectralFilter_def]; dsimp only [γ]; rw [div_pow]]
    ring
  have ha_le : ∀ i : Fin n, a i ^ 2 ≤ 2 * (τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2) +
      2 * (spectralFilter (lam i) τ * gbreve i ^ 2) := fun i ↦ by
    have hsq : 0 ≤ ((τ / (lam i + τ)) * fbreve i + γ i * gbreve i) ^ 2 := sq_nonneg _
    have h1 : ((τ / (lam i + τ)) * fbreve i) ^ 2 = τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2 := by
      rw [mul_pow, div_pow]; ring
    have h2 : (γ i * gbreve i) ^ 2 = spectralFilter (lam i) τ * gbreve i ^ 2 := by
      rw [spectralFilter_def]; dsimp only [γ]; rw [mul_pow, div_pow]
    dsimp only [a] at hsq ⊢; linarith
  have hterm_int : ∀ i : Fin n, Integrable (fun ω ↦ (a i - γ i * η i ω) ^ 2) μ := fun i ↦
    ((memLp_const (a i)).sub ((hη_mem i).const_smul (γ i))).integrable_sq
  simp_rw [hmse_ω]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
  simp_rw [hterm_val, Finset.sum_add_distrib, mul_add]
  have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 ≤
      (2 / (n : ℝ)) * ∑ i : Fin n, τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2 +
        (2 / (n : ℝ)) * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ha_le i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    exact hle.trans_eq (by ring)
  have hvar_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, σ ^ 2 * spectralFilter (lam i) τ =
      (σ ^ 2 / (n : ℝ)) * ∑ i : Fin n, spectralFilter (lam i) τ := by rw [← Finset.mul_sum]; ring
  linarith [hsum_le, hvar_eq]

/-- Corollary of `oneStepMSE_decomp` deriving noise uncorrelatedness from `iIndepFun`. -/
theorem oneStepMSE_decomp_of_iIndepFun {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (fstar gstar : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → Fin n → ℝ} (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ ε ω i) μ)
    (hmem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 μ) (hmean : ∀ i : Fin n, ∫ ω, ε ω i ∂μ = 0)
    {σ : ℝ} (hvar : ∀ i : Fin n, ∫ ω, ε ω i ^ 2 ∂μ = σ ^ 2) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (fstar i - fhatVec K τ (fstar + gstar + ε ω) i) ^ 2 ∂μ ≤
      (2 / (n : ℝ)) * ∑ i : Fin n,
          τ ^ 2 * ((eigenbasisMatrix hK)ᵀ *ᵥ fstar) i ^ 2 / (sortedEigenvalues hK i + τ) ^ 2 +
        (2 / (n : ℝ)) * ∑ i : Fin n,
          spectralFilter (sortedEigenvalues hK i) τ * ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ^ 2 +
        (σ ^ 2 / (n : ℝ)) * ∑ i : Fin n, spectralFilter (sortedEigenvalues hK i) τ :=
  oneStepMSE_decomp hK hτ fstar gstar hmem hmean
    (covariance_eq_ite_of_iIndepFun hindep (fun i ↦ (hmem i).aestronglyMeasurable) hmean hvar)

end EigenbasisAndKRR

section SpectralFilterBounds

/-- Inverse spectral filter $\psi^{-1}(t) = \tau / (t^{-1/2} - 1)$ on $(0, 1)$
(`supp2.tex:174`). -/
noncomputable def ψInv (τ t : ℝ) : ℝ := τ / (t ^ (-(1 / 2 : ℝ)) - 1)

/-- Definitional unfolding of `ψInv`. -/
theorem ψInv_def (τ t : ℝ) : ψInv τ t = τ / (t ^ (-(1 / 2 : ℝ)) - 1) := by rfl

/-- Positivity of `ψInv τ t` for `0 < τ` and `t ∈ (0, 1)`. -/
theorem ψInv_pos {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < ψInv τ t := by
  rw [ψInv_def, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  have hsqrt_lt : Real.sqrt t < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using ht.2)
  exact div_pos hτ (sub_pos.mpr ((one_lt_inv₀ (Real.sqrt_pos.mpr ht.1)).mpr hsqrt_lt))

/-- Threshold equivalence $t < h(\lambda; \tau) \iff \psi^{-1}(t) < \lambda$. -/
theorem lt_spectralFilter_iff_ψInv_lt {lam τ t : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : t < spectralFilter lam τ ↔ ψInv τ t < lam := by
  rw [spectralFilter_def, ψInv_def, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hsqrt_lt : Real.sqrt t < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using ht.2)
  have hsum_pos : 0 < lam + τ := add_pos_of_nonneg_of_pos hlam hτ
  have h1 : t < lam ^ 2 / (lam + τ) ^ 2 ↔ Real.sqrt t < lam / (lam + τ) := by
    conv_lhs => rw [← Real.sq_sqrt ht.1.le, ← div_pow]
    exact sq_lt_sq₀ hsqrt_pos.le (div_nonneg hlam hsum_pos.le)
  have h1m : 0 < 1 - Real.sqrt t := sub_pos.mpr hsqrt_lt
  have heq : τ / ((Real.sqrt t)⁻¹ - 1) = τ * Real.sqrt t / (1 - Real.sqrt t) := by
    field_simp [hsqrt_pos.ne', h1m.ne']
  rw [h1, lt_div_iff₀ hsum_pos, heq, div_lt_iff₀ h1m]
  constructor <;> intro h <;> linarith

/-- Lower bound on the inverse spectral filter (`supp2.tex:174`):
$\tau t^{1/2}(1 - t)^{-1/2} \le \psi^{-1}(t)$ for $\tau \ge 0$, $t \in (0, 1)$. -/
theorem spectralFilter_inv_lower_bound {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    τ * t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ ψInv τ t := by
  rw [ψInv_def, Real.rpow_neg ht.1.le, Real.rpow_neg (sub_pos.mpr ht.2).le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hsqrt_lt : Real.sqrt t < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using ht.2)
  have h1m_pos : 0 < 1 - Real.sqrt t := sub_pos.mpr hsqrt_lt
  have hlt_sqrt : 1 - Real.sqrt t < Real.sqrt (1 - t) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : Real.sqrt t * Real.sqrt t < 1 * Real.sqrt t :=
      mul_lt_mul_of_pos_right hsqrt_lt hsqrt_pos
    linarith [Real.sq_sqrt ht.1.le]
  have hrhs : τ / ((Real.sqrt t)⁻¹ - 1) = τ * Real.sqrt t * (1 - Real.sqrt t)⁻¹ := by
    field_simp [hsqrt_pos.ne', h1m_pos.ne']
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)) h1m_pos).mpr hlt_sqrt.le)
    (mul_nonneg hτ hsqrt_pos.le)

private lemma intervalIntegrable_ite_lt_const (a c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ if t < a then c else 0) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    show (fun t : ℝ ↦ if t < a then c else 0) = (Set.Iio a).indicator (fun _ ↦ c) by
      ext t; simp [Set.indicator]]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iio

private lemma intervalIntegral_indicator_Iio {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ t in (0 : ℝ)..1, (if t < a then (1 : ℝ) else 0) = a := by
  have hint := intervalIntegrable_ite_lt_const a 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha0 ha1)))
    (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha0 ha1)))]
  have h1 : ∫ t in (0 : ℝ)..a, (if t < a then (1 : ℝ) else 0) = a := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ha0 (g := fun _ ↦ (1 : ℝ))
      fun _ ht ↦ ite_eq_left ht.2]; simp
  have h2 : ∫ t in a..1, (if t < a then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ha1 (g := fun _ ↦ (0 : ℝ))
      fun _ ht ↦ ite_eq_right ht.1.not_gt]; simp
  rw [h1, h2, add_zero]

/-- Base bound (`β = 0`) for the filtered step energy (`arxiv.tex:597`). -/
theorem filteredStepNorm_le_base {n : ℕ} (lam gbreve : Fin n → ℝ) {τ B : ℝ}
    (hlam : ∀ i : Fin n, 0 ≤ lam i) (hτ : 0 ≤ τ)
    (hg : (n : ℝ)⁻¹ * ∑ i : Fin n, gbreve i ^ 2 ≤ B ^ 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤ B ^ 2 :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_left (sq_nonneg _) (spectralFilter_le_one (hlam i) hτ))
    (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hg

/-- Single-exponent layer-cake bound (`supp2.tex:166-188`) for `β' ∈ [0, min β 2)`, `β' < 2`. -/
theorem filteredStepNorm_le_of_beta {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n)
    {τ B β β' : ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) (hτ : 0 < τ)
    (hg : (n : ℝ)⁻¹ * ∑ i : Fin n, gbreve i ^ 2 ≤ B ^ 2)
    (htail : HasSpectralTailBound lam gbreve r B β)
    (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β) (hβ'lt : β' < 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤
      B ^ 2 * ((lam r / τ) ^ 2 + (2 / (2 - β')) * (lam r / τ) ^ β') := by
  let a : ℝ := spectralFilter (lam r) τ
  have ha0 : 0 ≤ a := spectralFilter_nonneg _ _
  have ha1 : a ≤ 1 := spectralFilter_le_one (hlam r) hτ.le
  let f : Fin n → ℝ → ℝ := fun i t ↦ if t < spectralFilter (lam i) τ then gbreve i ^ 2 else 0
  have hint_i : ∀ i : Fin n, IntervalIntegrable (f i) volume 0 1 :=
    fun i ↦ intervalIntegrable_ite_lt_const (spectralFilter (lam i) τ) (gbreve i ^ 2)
  let S : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i t
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 =
      ∫ t in (0 : ℝ)..1, S t := by
    have hlayer : ∀ i : Fin n,
        spectralFilter (lam i) τ * gbreve i ^ 2 = ∫ t in (0 : ℝ)..1, f i t := fun i ↦ by
      rw [show f i = fun t ↦ (if t < spectralFilter (lam i) τ then (1 : ℝ) else 0) *
          gbreve i ^ 2 from funext fun t ↦ by simp [f], intervalIntegral.integral_mul_const,
        intervalIntegral_indicator_Iio (spectralFilter_nonneg _ _)
          (spectralFilter_le_one (hlam i) hτ.le)]
    simp_rw [hlayer, intervalIntegral.integral_of_le zero_le_one]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hint_i i).1]
  have hintS : IntervalIntegrable S volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrable_finsetSum _ fun i _ ↦ (hint_i i).1).const_mul _
  have hintSa1 : IntervalIntegrable S volume a 1 :=
    hintS.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha0 ha1))
  have hpart1 : ∫ t in (0 : ℝ)..a, S t ≤ B ^ 2 * (lam r / τ) ^ 2 := by
    have hS_le : ∀ t ∈ Set.Icc (0 : ℝ) a, S t ≤ B ^ 2 := fun t _ ↦
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
        dsimp only [f]; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hg
    exact (intervalIntegral.integral_mono_on ha0
      (hintS.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha0 ha1)))
      intervalIntegrable_const hS_le).trans (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right
        (spectralFilter_le_sq_div (hlam r) hτ) (sq_nonneg B))
  let C : ℝ := B ^ 2 * (lam r / τ) ^ β'
  let g : ℝ → ℝ := fun t ↦ C * t ^ (-β' / 2)
  have hr_neg : -1 < -β' / 2 := by linarith
  have hintg01 : IntervalIntegrable g volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hr_neg).const_mul C
  have hS_le_g : ∀ t ∈ Set.Ioo a 1, S t ≤ g t := fun t ht ↦ by
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt ht.1, ht.2⟩
    have hψ_pos : 0 < ψInv τ t := ψInv_pos hτ ht01
    have hlam_le_ψ : lam r ≤ ψInv τ t := by
      by_contra hlt; push Not at hlt
      exact ht.1.not_gt ((lt_spectralFilter_iff_ψInv_lt (hlam r) hτ ht01).mpr hlt)
    have hS_surv : S t = spectralSurvival lam gbreve (ψInv τ t) := by
      rw [spectralSurvival_def]; dsimp only [S]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [f, lt_spectralFilter_iff_ψInv_lt (hlam i) hτ ht01]
    have hlbd_pos : 0 < τ * t ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
      mul_pos (mul_pos hτ (Real.rpow_pos_of_pos ht01.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr ht01.2) _)
    have hfrac_le : lam r / ψInv τ t ≤
        (lam r / τ) * t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ) := by
      refine (div_le_div_of_nonneg_left (hlam r) hlbd_pos
        (spectralFilter_inv_lower_bound hτ.le ht01)).trans_eq ?_
      rw [Real.rpow_neg ht01.1.le, Real.rpow_neg (sub_pos.mpr ht01.2).le]
      field_simp [hτ.ne', (Real.rpow_pos_of_pos ht01.1 _).ne',
        (Real.rpow_pos_of_pos (sub_pos.mpr ht01.2) _).ne']
    have hmul_split : ((lam r / τ) * t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ)) ^ β' =
        (lam r / τ) ^ β' * t ^ (-β' / 2) * (1 - t) ^ (β' / 2) := by
      rw [Real.mul_rpow (mul_nonneg (div_nonneg (hlam r) hτ.le) (Real.rpow_nonneg ht01.1.le _))
          (Real.rpow_nonneg (sub_pos.mpr ht01.2).le _),
        Real.mul_rpow (div_nonneg (hlam r) hτ.le) (Real.rpow_nonneg ht01.1.le _),
        ← Real.rpow_mul ht01.1.le, ← Real.rpow_mul (sub_pos.mpr ht01.2).le]
      ring_nf
    calc S t = spectralSurvival lam gbreve (ψInv τ t) := hS_surv
      _ ≤ B ^ 2 * (lam r / ψInv τ t) ^ β :=
          (hasSpectralTailBound_iff lam gbreve r B β).mp htail (ψInv τ t) hψ_pos
      _ ≤ B ^ 2 * (lam r / ψInv τ t) ^ β' := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hlam r) hψ_pos.le)
            ((div_le_one hψ_pos).mpr hlam_le_ψ) hβ'0 hβ'le) (sq_nonneg B)
      _ ≤ B ^ 2 * ((lam r / τ) * t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ)) ^ β' :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg (hlam r) hψ_pos.le) hfrac_le hβ'0) (sq_nonneg B)
      _ = B ^ 2 * ((lam r / τ) ^ β' * t ^ (-β' / 2) * (1 - t) ^ (β' / 2)) := by rw [hmul_split]
      _ ≤ g t := (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg
          (Real.rpow_nonneg (div_nonneg (hlam r) hτ.le) _) (Real.rpow_nonneg ht01.1.le _))
          (Real.rpow_le_one (sub_pos.mpr ht01.2).le (by linarith [ht01.1]) (by positivity)))
          (sq_nonneg B)).trans_eq (by dsimp only [g, C]; ring)
  have hpart2 : ∫ t in a..1, S t ≤ B ^ 2 * ((2 / (2 - β')) * (lam r / τ) ^ β') := by
    have hg_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 1), 0 ≤ g t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht ↦ mul_nonneg
        (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg (div_nonneg (hlam r) hτ.le) _))
        (Real.rpow_nonneg ht.1.le _)
    have hint_rpow : ∫ t in (0 : ℝ)..1, t ^ (-β' / 2) = 2 / (2 - β') := by
      have hpos : 0 < -β' / 2 + 1 := by linarith
      rw [integral_rpow (Or.inl hr_neg), Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero,
        show -β' / 2 + 1 = (2 - β') / 2 by ring, one_div_div]
    calc ∫ t in a..1, S t
        ≤ ∫ t in a..1, g t := intervalIntegral.integral_mono_on_of_le_Ioo ha1 hintSa1
          (hintg01.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha0 ha1))) hS_le_g
      _ ≤ ∫ t in (0 : ℝ)..1, g t :=
          intervalIntegral.integral_mono_interval ha0 ha1 le_rfl hg_nn hintg01
      _ = B ^ 2 * ((2 / (2 - β')) * (lam r / τ) ^ β') := by
          rw [intervalIntegral.integral_const_mul, hint_rpow]; dsimp only [C]; ring
  rw [hsum_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hintS.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha0 ha1))) hintSa1]
  linarith [hpart1, hpart2]

/-- Max-form single-exponent layer-cake bound (`supp2.tex:188`). -/
theorem filteredStepNorm_le_max_of_beta {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n)
    {τ B β β' : ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) (hτ : 0 < τ)
    (hg : (n : ℝ)⁻¹ * ∑ i : Fin n, gbreve i ^ 2 ≤ B ^ 2)
    (htail : HasSpectralTailBound lam gbreve r B β)
    (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β) (hβ'lt : β' < 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤
      2 * B ^ 2 * max ((lam r / τ) ^ 2) ((2 / (2 - β')) * (lam r / τ) ^ β') := by
  have hbase := filteredStepNorm_le_of_beta lam gbreve r hlam hτ hg htail hβ'0 hβ'le hβ'lt
  have hmax : (lam r / τ) ^ 2 + (2 / (2 - β')) * (lam r / τ) ^ β' ≤
      2 * max ((lam r / τ) ^ 2) ((2 / (2 - β')) * (lam r / τ) ^ β') := by
    linarith [le_max_left ((lam r / τ) ^ 2) ((2 / (2 - β')) * (lam r / τ) ^ β'),
      le_max_right ((lam r / τ) ^ 2) ((2 / (2 - β')) * (lam r / τ) ^ β')]
  nlinarith [sq_nonneg B, hbase, hmax]

/-- Infimum bound (`supp2.tex:188`) over $\beta' \in [0, \min(\beta, 2))$
for $\beta > 0$. -/
theorem filteredStepNorm_le_sInf {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n)
    {τ B β : ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) (hτ : 0 < τ)
    (hg : (n : ℝ)⁻¹ * ∑ i : Fin n, gbreve i ^ 2 ≤ B ^ 2)
    (hβ : 0 < β) (htail : HasSpectralTailBound lam gbreve r B β) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤
      2 * B ^ 2 * max ((lam r / τ) ^ 2)
        (sInf ((fun β' ↦ (2 / (2 - β')) * (lam r / τ) ^ β') '' Set.Ico 0 (min β 2))) := by
  let S : Set ℝ := (fun β' ↦ (2 / (2 - β')) * (lam r / τ) ^ β') '' Set.Ico 0 (min β 2)
  have hS_ne : S.Nonempty := ⟨_, 0, ⟨le_rfl, lt_min hβ zero_lt_two⟩, rfl⟩
  by_cases hB0 : B = 0
  · subst hB0
    have hL_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (spectralFilter_nonneg _ _) (sq_nonneg _))
    linarith [hL_nn, filteredStepNorm_le_base lam gbreve hlam hτ.le hg]
  · have hB2_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hB0
    have hinf : ((n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2) / B ^ 2 -
        (lam r / τ) ^ 2 ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨β', ⟨hβ'0, hβ'lt⟩, rfl⟩
      have hle := filteredStepNorm_le_of_beta lam gbreve r hlam hτ hg htail
        hβ'0 (hβ'lt.le.trans (min_le_left _ _)) (hβ'lt.trans_le (min_le_right _ _))
      linarith [(div_le_iff₀ hB2_pos).mpr (hle.trans_eq (mul_comm _ _))]
    have hadd : (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤
        B ^ 2 * ((lam r / τ) ^ 2 + sInf S) :=
      ((div_le_iff₀ hB2_pos).mp (by linarith)).trans_eq (mul_comm _ _)
    have hmax : (lam r / τ) ^ 2 + sInf S ≤ 2 * max ((lam r / τ) ^ 2) (sInf S) := by
      linarith [le_max_left ((lam r / τ) ^ 2) (sInf S), le_max_right ((lam r / τ) ^ 2) (sInf S)]
    nlinarith [hB2_pos.le, hadd, hmax]

/-- Exact identity $\xi^{2 - (\log(1/\xi))^{-1}} = e \cdot \xi^2$ for $\xi \in (0, 1)$. -/
theorem rpow_two_sub_inv_log_eq {ξ : ℝ} (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) :
    ξ ^ (2 - (Real.log (1 / ξ))⁻¹) = Real.exp 1 * ξ ^ 2 := by
  have hlog_neg : Real.log ξ < 0 := Real.log_neg hξ_pos hξ_lt
  have hexp : Real.log ξ * -(Real.log (1 / ξ))⁻¹ = 1 := by
    rw [one_div, Real.log_inv]; field_simp [hlog_neg.ne]
  rw [Real.rpow_sub hξ_pos, Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hξ_pos.le,
    Real.rpow_def_of_pos hξ_pos, hexp, mul_comm]

/-- Boundary exponent bound (`supp2.tex:194`) when `2 ≤ β` and `0 < ξ < exp (-1/2)`. -/
theorem filteredStepNorm_le_at_two {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n)
    {τ B β : ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) (hτ : 0 < τ)
    (hg : (n : ℝ)⁻¹ * ∑ i : Fin n, gbreve i ^ 2 ≤ B ^ 2)
    (hβ : 2 ≤ β) (htail : HasSpectralTailBound lam gbreve r B β)
    (hξ_pos : 0 < lam r / τ) (hξ_lt : lam r / τ < Real.exp (-1 / 2)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤
      4 * B ^ 2 * Real.log (1 / (lam r / τ)) *
        (lam r / τ) ^ (2 - (Real.log (1 / (lam r / τ)))⁻¹) := by
  let ξ := lam r / τ
  have hξ_lt1 : ξ < 1 := hξ_lt.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1ξ_gt : Real.exp (1 / 2 : ℝ) < 1 / ξ := by
    rw [lt_div_iff₀ hξ_pos]
    calc Real.exp (1 / 2 : ℝ) * ξ < Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hξ_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / ξ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1ξ_gt
  have hlog_pos : 0 < Real.log (1 / ξ) := by linarith
  let β' : ℝ := 2 - (Real.log (1 / ξ))⁻¹
  have hβ'0 : 0 ≤ β' := by
    have : (Real.log (1 / ξ))⁻¹ < 2 := (inv_lt_comm₀ hlog_pos zero_lt_two).mpr (by linarith)
    dsimp only [β']; linarith
  have hβ'lt : β' < 2 := by dsimp only [β']; linarith [inv_pos.mpr hlog_pos]
  have hbound := filteredStepNorm_le_of_beta lam gbreve r hlam hτ hg htail
    hβ'0 (hβ'lt.le.trans hβ) hβ'lt
  have h2div : 2 / (2 - β') = 2 * Real.log (1 / ξ) := by
    dsimp only [β']; rw [show 2 - (2 - (Real.log (1 / ξ))⁻¹) = (Real.log (1 / ξ))⁻¹ by ring,
      div_inv_eq_mul]
  have hξ2_le : ξ ^ 2 ≤ (2 * Real.log (1 / ξ)) * ξ ^ β' := by
    rw [rpow_two_sub_inv_log_eq hξ_pos hξ_lt1]; dsimp only [ξ] at hlog_gt ⊢
    have h1 : 1 ≤ 2 * Real.log (1 / (lam r / τ)) * Real.exp 1 := by
      nlinarith [Real.one_le_exp zero_le_one]
    calc (lam r / τ) ^ 2 = 1 * (lam r / τ) ^ 2 := (one_mul _).symm
      _ ≤ (2 * Real.log (1 / (lam r / τ)) * Real.exp 1) * (lam r / τ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * Real.log (1 / (lam r / τ)) * (Real.exp 1 * (lam r / τ) ^ 2) := by ring
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2
      ≤ B ^ 2 * (ξ ^ 2 + (2 / (2 - β')) * ξ ^ β') := hbound
    _ = B ^ 2 * (ξ ^ 2 + (2 * Real.log (1 / ξ)) * ξ ^ β') := by rw [h2div]
    _ ≤ B ^ 2 * ((2 * Real.log (1 / ξ)) * ξ ^ β' + (2 * Real.log (1 / ξ)) * ξ ^ β') :=
        mul_le_mul_of_nonneg_left (by gcongr) (sq_nonneg B)
    _ = 4 * B ^ 2 * Real.log (1 / ξ) * ξ ^ (2 - (Real.log (1 / ξ))⁻¹) := by dsimp only [β']; ring

/-- Fixed-exponent spectral filter bound for `β₀ ∈ (0, 2)` with `β₀ ≤ β`. -/
theorem filteredStepNorm_le_fixed_exponent {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n)
    {τ B β β₀ : ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i) (hτ : 0 < τ)
    (hg : (n : ℝ)⁻¹ * ∑ i : Fin n, gbreve i ^ 2 ≤ B ^ 2)
    (hβ₀ : β₀ ∈ Set.Ioo (0 : ℝ) 2) (hβ_ge : β₀ ≤ β)
    (htail : HasSpectralTailBound lam gbreve r B β) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2 ≤
      (4 / (2 - β₀)) * B ^ 2 * max ((lam r / τ) ^ 2) ((lam r / τ) ^ β₀) := by
  have hmax := filteredStepNorm_le_max_of_beta lam gbreve r hlam hτ hg htail hβ₀.1.le hβ_ge hβ₀.2
  have h2pos : 0 < 2 - β₀ := sub_pos.mpr hβ₀.2
  have hc_ge : 1 ≤ 2 / (2 - β₀) := (one_le_div h2pos).mpr (by linarith [hβ₀.1])
  have hmax_le : max ((lam r / τ) ^ 2) ((2 / (2 - β₀)) * (lam r / τ) ^ β₀) ≤
      (2 / (2 - β₀)) * max ((lam r / τ) ^ 2) ((lam r / τ) ^ β₀) :=
    max_le ((le_mul_of_one_le_left (sq_nonneg _) hc_ge).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg zero_le_two h2pos.le)))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg zero_le_two h2pos.le))
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ * gbreve i ^ 2
      ≤ 2 * B ^ 2 * max ((lam r / τ) ^ 2) ((2 / (2 - β₀)) * (lam r / τ) ^ β₀) := hmax
    _ ≤ 2 * B ^ 2 * ((2 / (2 - β₀)) * max ((lam r / τ) ^ 2) ((lam r / τ) ^ β₀)) :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
    _ = (4 / (2 - β₀)) * B ^ 2 * max ((lam r / τ) ^ 2) ((lam r / τ) ^ β₀) := by ring

/-- Fixed-exponent spectral filter bound on a PSD kernel `K` and bounded step vector
`∀ i, |gstar i| ≤ B`. -/
theorem filteredStepNorm_le_fixed_exponent_of_abs_le {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (gstar : Fin n → ℝ) (r : Fin n) {τ B β β₀ : ℝ} (hτ : 0 < τ)
    (hg : ∀ i : Fin n, |gstar i| ≤ B) (hβ₀ : β₀ ∈ Set.Ioo (0 : ℝ) 2) (hβ_ge : β₀ ≤ β)
    (htail : HasSpectralTailBound (sortedEigenvalues hK)
      ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) r B β) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        spectralFilter (sortedEigenvalues hK i) τ * ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ^ 2 ≤
      (4 / (2 - β₀)) * B ^ 2 *
        max ((sortedEigenvalues hK r / τ) ^ 2) ((sortedEigenvalues hK r / τ) ^ β₀) :=
  filteredStepNorm_le_fixed_exponent (sortedEigenvalues hK) ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) r
    (sortedEigenvalues_nonneg hK) hτ
    (sum_sq_eigenCoords_le_of_abs_le (eigenbasisMatrix_mul_transpose hK) hg) hβ₀ hβ_ge htail

private lemma sortedEigenvalues_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (hK : (Matrix.diagonal d).PosSemidef) : sortedEigenvalues hK = d := by
  have hsort := hK.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
  have hroots : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (d i)
  have hmap : (Matrix.diagonal d).charpoly.roots.map RCLike.re = ↑(List.ofFn d) := by
    rw [hroots, Multiset.map_map, Fin.univ_val_map]; rfl
  rw [hmap, Multiset.coe_sort, List.mergeSort_of_pairwise _] at hsort
  · ext i; rw [sortedEigenvalues_apply]
    have hi : i.1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact i.2
    simpa [List.getElem?_ofFn, i.2, hi] using congrArg (fun l : List ℝ ↦ l[i.1]?) hsort.symm
  · simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact List.sortedGE_ofFn_iff.mpr hd

private lemma diag_counterexample_tail2 {n : ℕ} (hn : 0 < n) (gbreve : Fin n → ℝ)
    (hgbreve : ∀ i : Fin n, gbreve i ^ 2 = 1) :
    let d : Fin n → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
    HasSpectralTailBound d gbreve ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 2 := by
  intro d; rw [hasSpectralTailBound_iff]; intro t ht
  have hdr : d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [d]; rw [show ((n - 1 : ℕ) : ℝ) + 1 = n by exact_mod_cast Nat.sub_add_cancel hn]
  rw [spectralSurvival_def, one_pow, one_mul, hdr]
  let s := Finset.univ.filter (fun i : Fin n ↦ t < d i)
  have hsum_card : (∑ i : Fin n, if t < d i then gbreve i ^ 2 else 0) = (s.card : ℝ) := by
    simp_rw [show ∀ i : Fin n, (if t < d i then gbreve i ^ 2 else 0) =
      if i ∈ s then 1 else 0 from fun i ↦ by simp [s, hgbreve i],
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard_le : (s.card : ℝ) ≤ (t ^ 2)⁻¹ := by
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have hlt_m : t < d m := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      have hcard : s.card ≤ m.1 + 1 := by
        have := Finset.card_le_card (s := s.image Fin.val) (t := Finset.range (m.1 + 1))
          fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s i hi))
        rwa [Finset.card_image_of_injective s Fin.val_injective, Finset.card_range] at this
      have h1 : ((m.1 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) < t⁻¹ := by
        rw [show d m = (((m.1 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ by
          dsimp only [d]; rw [Real.rpow_neg (by positivity)]; push_cast; rfl] at hlt_m
        exact lt_inv_of_lt_inv₀ ht hlt_m
      have hsq := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), inv_pow] at hsq
      exact (Nat.cast_le.mpr hcard).trans hsq.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]; positivity
  have hrhs : (((n : ℝ) ^ (-(1 / 2 : ℝ))) / t) ^ (2 : ℝ) = (n : ℝ)⁻¹ * (t ^ 2)⁻¹ := by
    rw [Real.rpow_two, div_pow, Real.rpow_neg (Nat.cast_nonneg n), inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num; ring
  rw [hsum_card, hrhs]
  exact mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma diag_counterexample_not_gt2 {n : ℕ} (hn4 : 4 ≤ n) (gbreve : Fin n → ℝ)
    (hgbreve : ∀ i : Fin n, gbreve i ^ 2 = 1) {β' : ℝ} (hβ' : 2 < β') :
    let d : Fin n → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
    ¬ HasSpectralTailBound d gbreve ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ 1 β' := by
  intro d htail; rw [hasSpectralTailBound_iff] at htail
  have hn_pos : 0 < n := by omega
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  let c : ℝ := (n : ℝ) ^ (1 / β' - 1 / 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lt1 : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn_gt1
    (by linarith [one_div_lt_one_div_of_lt zero_lt_two hβ'])
  let t : ℝ := max (3 / 4 : ℝ) ((1 + c) / 2)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  have ht_pos : 0 < t := by linarith [le_max_left (3 / 4 : ℝ) ((1 + c) / 2)]
  have hd0 : d ⟨0, hn_pos⟩ = 1 := by simp [d]
  have hsurv_ge : (n : ℝ)⁻¹ ≤ spectralSurvival d gbreve t := by
    rw [spectralSurvival_def]
    have h1 : (if t < d ⟨0, hn_pos⟩ then gbreve ⟨0, hn_pos⟩ ^ 2 else 0) = 1 := by
      rw [ite_eq_left (hd0 ▸ ht_lt1), hgbreve]
    have hle := h1 ▸ Finset.single_le_sum
      (f := fun i : Fin n ↦ if t < d i then gbreve i ^ 2 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))
    exact (mul_one (n : ℝ)⁻¹).symm.trans_le
      (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hdr : d ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [d]
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = n by exact_mod_cast Nat.sub_add_cancel hn_pos]
  have hratio_lt : d ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ / t < (n : ℝ) ^ (-(1 / β')) := by
    rw [hdr]
    exact (div_lt_div_of_pos_left (by positivity) hc_pos
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))).trans_eq
      (by dsimp only [c]; rw [← Real.rpow_sub (by positivity)]; congr 1; ring)
  have hrpow_lt : (d ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ / t) ^ β' < (n : ℝ)⁻¹ := by
    have hmul : -(1 / β') * β' = -1 := by field_simp [show β' ≠ 0 by linarith]
    have hpow_eq : ((n : ℝ) ^ (-(1 / β'))) ^ β' = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (Nat.cast_nonneg n), hmul, Real.rpow_neg_one]
    exact hpow_eq ▸ Real.rpow_lt_rpow (by positivity) hratio_lt (by linarith)
  linarith [hsurv_ge, htail t ht_pos, hrpow_lt]

private lemma diag_counterexample_lower (k : ℕ) (gbreve : Fin (4 ^ k) → ℝ)
    (hgbreve : ∀ i : Fin (4 ^ k), gbreve i ^ 2 = 1) :
    let n : ℕ := 4 ^ k
    let d : Fin n → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
    let τ : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
    (k : ℝ) / 8 * (d ⟨n - 1, Nat.sub_lt (pow_pos (by norm_num) k) Nat.one_pos⟩ / τ) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (d i) τ * gbreve i ^ 2 := by
  intro n d τ
  have hn_pos : 0 < n := pow_pos (by norm_num) k
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hdr_eq : d ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [d]
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = n by exact_mod_cast Nat.sub_add_cancel hn_pos]
  rw [hdr_eq]
  have hξ_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ)) / τ) ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ]; rw [← Real.rpow_sub (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hnτ2 : (n : ℝ) * τ ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (n : ℝ) * τ ^ 2 = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) := by simp [τ]
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_add (by positivity)]; norm_num
  let φ : ℕ → ℝ := fun j ↦ spectralFilter (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) τ
  have hsum_range : (∑ i : Fin n, spectralFilter (d i) τ * gbreve i ^ 2) =
      ∑ j ∈ Finset.range n, φ j := by
    simp_rw [hgbreve, mul_one]; exact Fin.sum_univ_eq_sum_range φ n
  let B : ℕ → Finset ℕ := fun p ↦ Finset.Ico (2 ^ p - 1) (2 ^ (p + 1) - 1)
  have hdisj : (Finset.Ico k (2 * k) : Set ℕ).PairwiseDisjoint B := fun p₁ _ p₂ _ hpne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j hj₁ hj₂
    simp only [B, Finset.mem_Ico] at hj₁ hj₂
    rcases lt_or_gt_of_ne hpne with hlt | hlt <;>
      [have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt;
       have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt] <;> omega
  have hsub_range : (Finset.Ico k (2 * k)).biUnion B ⊆ Finset.range n := fun j hj ↦ by
    obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj; simp only [Finset.mem_Ico, B] at hp hjp
    have hpow : 2 ^ (p + 1) ≤ 4 ^ k := (Nat.pow_le_pow_right (by norm_num) hp.2).trans_eq
      (by rw [pow_mul]; norm_num)
    exact Finset.mem_range.mpr (by omega)
  have hτ_eq : ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = τ := by
    have h4 : (n : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2 := by
      dsimp only [n]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    dsimp only [τ]; rw [h4, ← Real.rpow_natCast (((2 ^ k : ℕ) : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]; norm_num
  have hblock : ∀ p ∈ Finset.Ico k (2 * k), (1 : ℝ) / (8 * τ ^ 2) ≤ ∑ j ∈ B p, φ j := by
    intro p hp; simp only [Finset.mem_Ico] at hp
    have hj_le : ∀ j ∈ B p, (1 : ℝ) / (4 * τ ^ 2) * (2 ^ (p + 1) : ℝ)⁻¹ ≤ φ j := fun j hj ↦ by
      simp only [B, Finset.mem_Ico] at hj
      have h2k_le : (2 ^ k : ℕ) ≤ j + 1 := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp.1
        have := Nat.one_le_pow p 2 (by norm_num); omega
      have hlam_le_τ : ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ τ := by
        rw [← hτ_eq, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          inv_le_inv₀ (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2k_le) (by norm_num)
      have hnum_sq : (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 = ((j : ℝ) + 1)⁻¹ := by
        rw [Real.rpow_neg (by positivity), inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]; norm_num
      have hle_j : ((j : ℝ) + 1 : ℝ) ≤ (2 ^ (p + 1) : ℝ) := by
        have := Nat.one_le_pow (p + 1) 2 (by norm_num)
        exact_mod_cast (by omega : j + 1 ≤ 2 ^ (p + 1))
      calc (1 : ℝ) / (4 * τ ^ 2) * (2 ^ (p + 1) : ℝ)⁻¹
          ≤ (1 : ℝ) / (4 * τ ^ 2) * ((j : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (by positivity) (by positivity)).mpr hle_j) (by positivity)
        _ = (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 / (2 * τ) ^ 2 := by rw [hnum_sq]; ring
        _ ≤ φ j := by
            dsimp only [φ]; rw [spectralFilter_def]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hcard_B : (B p).card = 2 ^ p := by
      dsimp only [B]; rw [Nat.card_Ico]; have := Nat.one_le_pow p 2 (by norm_num)
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ p); omega
    calc (1 : ℝ) / (8 * τ ^ 2)
        = ∑ _j ∈ B p, (1 : ℝ) / (4 * τ ^ 2) * (2 ^ (p + 1) : ℝ)⁻¹ := by
          rw [Finset.sum_const, hcard_B, nsmul_eq_mul]; push_cast
          rw [pow_succ]; field_simp [hτ_pos.ne']; ring
      _ ≤ ∑ j ∈ B p, φ j := Finset.sum_le_sum hj_le
  have hsum_ge : (k : ℝ) * (1 / (8 * τ ^ 2)) ≤ ∑ j ∈ Finset.range n, φ j :=
    calc (k : ℝ) * (1 / (8 * τ ^ 2))
        = ∑ _p ∈ Finset.Ico k (2 * k), (1 : ℝ) / (8 * τ ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * k - k = k by omega]
      _ ≤ ∑ j ∈ (Finset.Ico k (2 * k)).biUnion B, φ j :=
          (Finset.sum_le_sum hblock).trans_eq (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ j ∈ Finset.range n, φ j := Finset.sum_le_sum_of_subset_of_nonneg hsub_range
          (fun j _ _ ↦ spectralFilter_nonneg _ _)
  rw [hsum_range, hξ_sq]
  calc (k : ℝ) / 8 * (n : ℝ) ^ (-(1 / 2 : ℝ))
      = (n : ℝ)⁻¹ * ((k : ℝ) * (1 / (8 * τ ^ 2))) := by
        rw [Real.rpow_neg (Nat.cast_nonneg n), ← hnτ2]; field_simp [hn_pos.ne', hτ_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, φ j :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Explicit diagonal counterexample family (`n = 4^k`, `λ_i = (i + 1)^(-1/2)`, `g^* = 1`,
`τ = n^(-1/4)`) realizing exact supremum exponent `β = 2` while violating any universal-constant
bound `C * ξ^2` as `k → ∞`. -/
theorem prop_beta_lem_counterexample (k : ℕ) (hk : 1 ≤ k) :
    let n : ℕ := 4 ^ k
    let d : Fin n → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
    let τ : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
    let gstar : Fin n → ℝ := fun _ ↦ 1
    let r : Fin n := ⟨n - 1, Nat.sub_lt (pow_pos (by norm_num) k) Nat.one_pos⟩
    ∃ (hK : K.PosSemidef),
      0 < τ ∧ τ ≤ min 1 (sortedEigenvalues hK ⟨0, pow_pos (by norm_num) k⟩) ∧
      0 < sortedEigenvalues hK r ∧ sortedEigenvalues hK r ≤ τ ∧
      (∀ i : Fin n, |gstar i| ≤ 1) ∧
      (∀ i : Fin n, ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ^ 2 = 1) ∧
      (∀ i : Fin n, ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ≠ 0 → i ≤ r) ∧
      HasSpectralTailBound (sortedEigenvalues hK) ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) r 1 2 ∧
      (∀ β' : ℝ, 2 < β' →
        ¬ HasSpectralTailBound (sortedEigenvalues hK) ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) r 1 β') ∧
      (k : ℝ) / 8 * (sortedEigenvalues hK r / τ) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          spectralFilter (sortedEigenvalues hK i) τ *
            ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ^ 2 := by
  intro n d K τ gstar r
  have hn_pos : 0 < n := pow_pos (by norm_num) k
  have hn4 : 4 ≤ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; positivity
  have hd_anti : StrictAnti d := fun i j hij ↦ by
    have hlt : ((i : ℕ) + 1 : ℝ) < ((j : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
    have hpos : (0 : ℝ) < (i : ℕ) + 1 := by positivity
    dsimp only [d]; rw [Real.rpow_neg hpos.le, Real.rpow_neg (hpos.trans hlt).le,
      inv_lt_inv₀ (by positivity) (by positivity)]
    exact Real.rpow_lt_rpow hpos.le hlt (by norm_num)
  have hK : K.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ (hd_pos i).le
  have hlam_eq : sortedEigenvalues hK = d :=
    sortedEigenvalues_diagonal_of_antitone hd_anti.antitone hK
  have hτ_le : τ ≤ min 1 (sortedEigenvalues hK ⟨0, hn_pos⟩) := by
    rw [hlam_eq, show d ⟨0, hn_pos⟩ = 1 by simp [d], min_self]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn_gt1.le (by norm_num)
  have hdr_le_τ : sortedEigenvalues hK r ≤ τ := by
    rw [hlam_eq, show d r = (n : ℝ) ^ (-(1 / 2 : ℝ)) by
      dsimp only [d]; rw [show ((r : ℕ) : ℝ) + 1 = n by exact_mod_cast Nat.sub_add_cancel hn_pos]]
    exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
  let V := eigenbasisMatrix hK
  have hVtV : Vᵀ * V = 1 := eigenbasisMatrix_transpose_mul hK
  have hspec : K = V * Matrix.diagonal d * Vᵀ := by
    simpa [hlam_eq] using spectral_decomp_sorted hK
  have hKV : K * V = V * Matrix.diagonal d := by
    calc K * V = V * Matrix.diagonal d * (Vᵀ * V) := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d := by rw [hVtV, Matrix.mul_one]
  have hV_off : ∀ i j : Fin n, i ≠ j → V i j = 0 := fun i j hij ↦ by
    have hent := congrFun (congrFun hKV i) j
    simp only [K, Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    exact (mul_eq_zero.mp (by linarith : (d i - d j) * V i j = 0)).resolve_left
      (sub_ne_zero.mpr (hd_anti.injective.ne hij))
  have hgbreve_sq : ∀ i : Fin n, (Vᵀ *ᵥ gstar) i ^ 2 = 1 := fun j ↦ by
    have hjj := congrFun (congrFun hVtV j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
    have hsum : (∑ i : Fin n, Vᵀ j i * V i j) = V j j * V j j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Matrix.transpose_apply, hV_off i j hij])
        (by simp)]
      simp [Matrix.transpose_apply]
    have heq : (Vᵀ *ᵥ gstar) j = V j j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gstar, mul_one]
      exact Finset.sum_eq_single j (fun i _ hij ↦ hV_off i j hij) (by simp)
    rw [heq]; linarith [hjj, hsum, show V j j ^ 2 = V j j * V j j from sq _]
  exact ⟨hK, by dsimp only [τ]; positivity, hτ_le, hlam_eq ▸ hd_pos r, hdr_le_τ,
    fun _ ↦ by norm_num, hgbreve_sq, fun i _ ↦ Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.2),
    hlam_eq ▸ diag_counterexample_tail2 hn_pos (Vᵀ *ᵥ gstar) hgbreve_sq,
    fun β' hβ' ↦ hlam_eq ▸ diag_counterexample_not_gt2 hn4 (Vᵀ *ᵥ gstar) hgbreve_sq hβ',
    hlam_eq ▸ diag_counterexample_lower k (Vᵀ *ᵥ gstar) hgbreve_sq⟩

/-- Disproof of a universal-constant filtered step-norm bound `C * max (ξ^2) (ξ^β)` across all
tail exponents `β ≥ 0` (witnessed at the critical exponent `β = 2`). -/
theorem not_universal_constant_prop_beta_lem :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (τ : ℝ),
        0 < τ → τ ≤ min 1 (sortedEigenvalues hK ⟨0, NeZero.pos n⟩) →
        ∀ (gstar : Fin n → ℝ), (∀ i : Fin n, |gstar i| ≤ 1) → ∀ (r : Fin n),
          (∀ i : Fin n, ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ≠ 0 → i ≤ r) →
          0 < sortedEigenvalues hK r → sortedEigenvalues hK r ≤ τ →
          ∀ (β : ℝ), 0 ≤ β →
            HasSpectralTailBound (sortedEigenvalues hK)
              ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) r 1 β →
            (∀ β' : ℝ, HasSpectralTailBound (sortedEigenvalues hK)
              ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) r 1 β' → β' ≤ β) →
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              spectralFilter (sortedEigenvalues hK i) τ *
                ((eigenbasisMatrix hK)ᵀ *ᵥ gstar) i ^ 2 ≤
              C * max ((sortedEigenvalues hK r / τ) ^ 2) ((sortedEigenvalues hK r / τ) ^ β) := by
  rintro ⟨C, hC_pos, hC⟩
  let k : ℕ := max 1 (Nat.ceil (8 * C) + 1)
  have hk_gt : C < (k : ℝ) / 8 := by
    have hk_ge : (Nat.ceil (8 * C) + 1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (8 * C) + 1)
    linarith [Nat.le_ceil (8 * C), hk_ge]
  let n : ℕ := 4 ^ k
  have hn_ne : NeZero n := ⟨(pow_pos (by norm_num) k).ne'⟩
  obtain ⟨hK, hτ_pos, hτ_le, hdr_pos, hdr_le, hg, _, hr, htail2, hnot_gt2, hlower⟩ :=
    prop_beta_lem_counterexample k (le_max_left _ _)
  have hmax : ∀ β' : ℝ, HasSpectralTailBound (sortedEigenvalues hK)
      ((eigenbasisMatrix hK)ᵀ *ᵥ fun _ ↦ 1) ⟨n - 1, Nat.sub_lt (pow_pos (by norm_num) k)
        Nat.one_pos⟩ 1 β' → β' ≤ 2 := fun β' htail' ↦ by
    by_contra hlt; push Not at hlt; exact hnot_gt2 β' hlt htail'
  have hbound := hC n (Matrix.diagonal fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) hK
    ((n : ℝ) ^ (-(1 / 4 : ℝ))) hτ_pos hτ_le (fun _ ↦ 1) hg
    ⟨n - 1, Nat.sub_lt (pow_pos (by norm_num) k) Nat.one_pos⟩ hr hdr_pos hdr_le 2 (by norm_num)
    htail2 hmax
  rw [Real.rpow_two, max_self] at hbound
  have hstrict := mul_lt_mul_of_pos_right hk_gt (sq_pos_of_pos (div_pos hdr_pos hτ_pos))
  linarith [hbound, hlower, hstrict]

end SpectralFilterBounds

section AsymptoticConsistency

/-- Connecting `0 < Filter.liminf β atTop` on `ℝ` to an eventual lower bound `β₀ ∈ (0, 2)`. -/
theorem eventually_le_of_zero_lt_liminf {β : ℕ → ℝ}
    (hlim : 0 < Filter.liminf β Filter.atTop) :
    ∃ β₀ ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ m in Filter.atTop, β₀ ≤ β m := by
  have hbdd : Filter.atTop.IsBoundedUnder (· ≥ ·) β := by
    by_contra hnb
    have hset : {a : ℝ | ∀ᶠ m in Filter.atTop, a ≤ β m} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ha ↦ hnb ⟨a, ha⟩
    exact hlim.ne' (by rw [Filter.liminf_eq, hset, Real.sSup_empty])
  let β₀ : ℝ := min (Filter.liminf β Filter.atTop / 2) 1
  exact ⟨β₀, ⟨lt_min (half_pos hlim) zero_lt_one, (min_le_right _ _).trans_lt one_lt_two⟩,
    (Filter.eventually_lt_of_lt_liminf ((min_le_left _ _).trans_lt (half_lt_self hlim)) hbdd).mono
      fun _ hm ↦ hm.le⟩

/-- Asymptotic one-step KRR MSE consistency (`arxiv.tex:658-663`). -/
theorem asymptotic_oneStep_mse_tendsto_zero (N : ℕ → ℕ)
    (K : ∀ m, Matrix (Fin (N m)) (Fin (N m)) ℝ) (hK : ∀ m, (K m).PosSemidef)
    (τ : ℕ → ℝ) (hτ : ∀ m, 0 < τ m) (fstar gstar : ∀ m, Fin (N m) → ℝ)
    (B : ℝ) (hg : ∀ m i, |gstar m i| ≤ B)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] (ε : ∀ m, Ω m → Fin (N m) → ℝ) (σ : ℝ)
    (hmem : ∀ m i, MemLp (fun ω ↦ ε m ω i) 2 (μ m))
    (hmean : ∀ m i, ∫ ω, ε m ω i ∂(μ m) = 0)
    (hcov : ∀ m i j, ∫ ω, ε m ω i * ε m ω j ∂(μ m) = if i = j then σ ^ 2 else 0)
    (r : ∀ m, Fin (N m))
    (hbias : Tendsto (fun m ↦ (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
        τ m ^ 2 * ((eigenbasisMatrix (hK m))ᵀ *ᵥ fstar m) i ^ 2 /
          (sortedEigenvalues (hK m) i + τ m) ^ 2) Filter.atTop (𝓝 0))
    (hvar : Tendsto (fun m ↦ (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m),
        spectralFilter (sortedEigenvalues (hK m) i) (τ m)) Filter.atTop (𝓝 0))
    (hξ : Tendsto (fun m ↦ sortedEigenvalues (hK m) (r m) / τ m) Filter.atTop (𝓝 0))
    (hβ : ∃ β₀ > 0, ∀ᶠ m in Filter.atTop, gstar m = 0 ∨
        ∃ β : ℝ, β₀ ≤ β ∧ HasSpectralTailBound (sortedEigenvalues (hK m))
          ((eigenbasisMatrix (hK m))ᵀ *ᵥ gstar m) (r m) B β) :
    Tendsto (fun m ↦ ∫ ω, (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
        (fstar m i - fhatVec (K m) (τ m) (fstar m + gstar m + ε m ω) i) ^ 2 ∂(μ m))
      Filter.atTop (𝓝 0) := by
  obtain ⟨β₀, hβ₀_pos, htail_ev⟩ := hβ
  let β₁ : ℝ := min β₀ 1
  have hβ₁_pos : 0 < β₁ := lt_min hβ₀_pos zero_lt_one
  have hβ₁_lt2 : β₁ < 2 := (min_le_right _ _).trans_lt one_lt_two
  let mse : ℕ → ℝ := fun m ↦ ∫ ω, (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
      (fstar m i - fhatVec (K m) (τ m) (fstar m + gstar m + ε m ω) i) ^ 2 ∂(μ m)
  let bias : ℕ → ℝ := fun m ↦ (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
      τ m ^ 2 * ((eigenbasisMatrix (hK m))ᵀ *ᵥ fstar m) i ^ 2 /
        (sortedEigenvalues (hK m) i + τ m) ^ 2
  let var : ℕ → ℝ := fun m ↦ (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m),
      spectralFilter (sortedEigenvalues (hK m) i) (τ m)
  let ξ : ℕ → ℝ := fun m ↦ sortedEigenvalues (hK m) (r m) / τ m
  let upper : ℕ → ℝ := fun m ↦
      2 * bias m + 2 * (B ^ 2 * (ξ m ^ 2 + (2 / (2 - β₁)) * ξ m ^ β₁)) + var m
  have hmse_nn : ∀ᶠ m in Filter.atTop, (0 : ℝ) ≤ mse m := Filter.Eventually.of_forall fun m ↦
    integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmse_le : ∀ᶠ m in Filter.atTop, mse m ≤ upper m := htail_ev.mono fun m hm ↦ by
    have hdec := oneStepMSE_decomp (hK m) (hτ m) (fstar m) (gstar m) (hmem m) (hmean m) (hcov m)
    rw [div_eq_mul_inv (2 : ℝ)] at hdec
    have hstep_le : (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
        spectralFilter (sortedEigenvalues (hK m) i) (τ m) *
          ((eigenbasisMatrix (hK m))ᵀ *ᵥ gstar m) i ^ 2 ≤
        B ^ 2 * (ξ m ^ 2 + (2 / (2 - β₁)) * ξ m ^ β₁) := by
      rcases hm with hzero | ⟨β, hβ_ge, htail⟩
      · have hg0 : (eigenbasisMatrix (hK m))ᵀ *ᵥ gstar m = 0 := by rw [hzero, Matrix.mulVec_zero]
        simp only [hg0, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (sq_nonneg B) (add_nonneg (sq_nonneg _)
          (mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hβ₁_lt2).le)
            (Real.rpow_nonneg (div_nonneg (sortedEigenvalues_nonneg (hK m) (r m)) (hτ m).le) _)))
      · exact filteredStepNorm_le_of_beta (sortedEigenvalues (hK m))
          ((eigenbasisMatrix (hK m))ᵀ *ᵥ gstar m) (r m) (sortedEigenvalues_nonneg (hK m)) (hτ m)
          (sum_sq_eigenCoords_le_of_abs_le (eigenbasisMatrix_mul_transpose (hK m)) (hg m))
          htail hβ₁_pos.le ((min_le_left _ _).trans hβ_ge) hβ₁_lt2
    dsimp only [mse, bias, var, upper] at hdec ⊢; linarith [hdec, hstep_le]
  have hupper : Tendsto upper Filter.atTop (𝓝 0) := by
    have hbias2 : Tendsto (fun m ↦ 2 * bias m) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hbias.const_mul 2
    have hξ2 : Tendsto (fun m ↦ ξ m ^ 2) Filter.atTop (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hξ.pow 2
    have hmid : Tendsto (fun m ↦ 2 * (B ^ 2 * (ξ m ^ 2 + (2 / (2 - β₁)) * ξ m ^ β₁)))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hξ2.add ((hξ.rpow_const_nhds_zero hβ₁_pos).const_mul (2 / (2 - β₁)))).const_mul
          (B ^ 2)).const_mul 2
    dsimp only [upper]; simpa only [add_zero] using (hbias2.add hmid).add hvar
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hmse_nn hmse_le

/-- `Filter.liminf` formulation of asymptotic one-step KRR MSE consistency when
`0 < Filter.liminf β Filter.atTop`. -/
theorem asymptotic_oneStep_mse_tendsto_zero_of_liminf (N : ℕ → ℕ)
    (K : ∀ m, Matrix (Fin (N m)) (Fin (N m)) ℝ) (hK : ∀ m, (K m).PosSemidef)
    (τ : ℕ → ℝ) (hτ : ∀ m, 0 < τ m) (fstar gstar : ∀ m, Fin (N m) → ℝ)
    (B : ℝ) (hg : ∀ m i, |gstar m i| ≤ B)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] (ε : ∀ m, Ω m → Fin (N m) → ℝ) (σ : ℝ)
    (hmem : ∀ m i, MemLp (fun ω ↦ ε m ω i) 2 (μ m))
    (hmean : ∀ m i, ∫ ω, ε m ω i ∂(μ m) = 0)
    (hcov : ∀ m i j, ∫ ω, ε m ω i * ε m ω j ∂(μ m) = if i = j then σ ^ 2 else 0)
    (r : ∀ m, Fin (N m))
    (hbias : Tendsto (fun m ↦ (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
        τ m ^ 2 * ((eigenbasisMatrix (hK m))ᵀ *ᵥ fstar m) i ^ 2 /
          (sortedEigenvalues (hK m) i + τ m) ^ 2) Filter.atTop (𝓝 0))
    (hvar : Tendsto (fun m ↦ (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m),
        spectralFilter (sortedEigenvalues (hK m) i) (τ m)) Filter.atTop (𝓝 0))
    (hξ : Tendsto (fun m ↦ sortedEigenvalues (hK m) (r m) / τ m) Filter.atTop (𝓝 0))
    (β : ℕ → ℝ) (hlim : 0 < Filter.liminf β Filter.atTop)
    (htail : ∀ᶠ m in Filter.atTop, gstar m = 0 ∨
        HasSpectralTailBound (sortedEigenvalues (hK m))
          ((eigenbasisMatrix (hK m))ᵀ *ᵥ gstar m) (r m) B (β m)) :
    Tendsto (fun m ↦ ∫ ω, (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
        (fstar m i - fhatVec (K m) (τ m) (fstar m + gstar m + ε m ω) i) ^ 2 ∂(μ m))
      Filter.atTop (𝓝 0) := by
  obtain ⟨β₀, hβ₀, hβ_ev⟩ := eventually_le_of_zero_lt_liminf hlim
  refine asymptotic_oneStep_mse_tendsto_zero N K hK τ hτ fstar gstar B hg ε σ
    hmem hmean hcov r hbias hvar hξ ⟨β₀, hβ₀.1, (hβ_ev.and htail).mono fun m ⟨hmβ, hmt⟩ ↦ ?_⟩
  rcases hmt with hzero | htail_m
  · exact Or.inl hzero
  · exact Or.inr ⟨β m, hmβ, htail_m⟩

end AsymptoticConsistency

end Papers.arxiv_2311_05756

end

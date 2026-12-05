module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tadashi Wadayama and Ayano Nakai-Kasai, "Stochastic
Dynamics of Noisy Average Consensus: Analysis and Optimization",
arXiv:2303.17083 (2023-03-29), https://arxiv.org/abs/2303.17083.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_17083/README.md. -/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2303_17083.LaplacianConsensus

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Independence.Integration

/-!
# Euler–Maruyama Discretization and Asymptotic Moments for Noisy Average Consensus

This module formalizes Section 3.3 and Sections 4.1–4.3 of Tadashi Wadayama and Ayano Nakai-Kasai,
*Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization* (`arXiv:2303.17083v1`):

1. **Euler–Maruyama discretization (`emStepSize`, `emGridTime`, `eulerMaruyamaVecStep`,
   `eulerMaruyamaVecSeq`, `emWienerNoise`)**: uniform time step $\eta = T / N$, grid times
   $t_k = k\eta$, recursive vector update
   $\bm{x}^{(k+1)} = \bm{x}^{(k)} - \eta \bm{L}\bm{x}^{(k)} + \alpha\sqrt{\eta}\bm{z}^{(k)}$
   started at $\bm{x}^{(0)} = \bm{c}$, and canonical standard-Gaussian increment realization on
   `ProbabilityTheory.MultiWienerSpace (Fin n)`.
2. **Residual error recursion (Lemma 1)**: eigenvector decomposition
   $\bm{c} = \sum_{i=1}^n \langle \bm{\xi}_i, \bm{c}\rangle \bm{\xi}_i$, kernel invariance
   $(\bm{I} - \eta\bm{L})(\gamma\mathbf{1}) = \gamma\mathbf{1}$, one-step residual recursion
   `emResidualError_succ`:
   $\bm{e}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{e}^{(k)} + \alpha\sqrt{\eta}\bm{z}^{(k)}$,
   and closed-form sum expansion `emResidualError_eq_sum`.
3. **Mean and covariance evolution (`emResidualMean`, `emResidualCov`)**: recursive equations
   $\bm{\mu}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{\mu}^{(k)}$ and
   $\bm{\Sigma}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{\Sigma}^{(k)}(\bm{I} - \eta\bm{L})^\top +
   \alpha^2 \eta \bm{I}$, positive semidefiniteness of $\bm{\Sigma}^{(k)}$, and exact expectation
   and covariance of $\bm{e}^{(k)}$ under `ProbabilityTheory.multiWienerMeasure (Fin n)`.
4. **Asymptotic mean and covariance at $N \to \infty$ (Lemmas 2 and 3)**: orthogonal
   diagonalization of $(\bm{I} - \eta\bm{L})^k$ and $\bm{\Sigma}^{(k)}$, convergence
   `tendsto_emResidualMean` to
   $\exp(-T\bm{L})(\bm{c} - \gamma\mathbf{1})$, and convergence `tendsto_emResidualCov` to
   $\bm{U}\mathrm{diag}(\alpha^2 T, \theta_2, \dots, \theta_n)\bm{U}^\top$ with
   $\theta_i = \frac{\alpha^2}{2\lambda_i}(1 - e^{-2\lambda_i T})$.

## Main declarations

- **Euler–Maruyama discretization**: `emStepSize`, `emGridTime`, `eulerMaruyamaVecStep`,
  `eulerMaruyamaVecSeq`, `emWienerIncrement`, `emWienerNoise`,
  `eulerMaruyamaVecSeq_emWienerNoise_eq`, `hasLaw_emWienerNoise`, `iIndepFun_emWienerNoise`.
- **Residual error recursion (Lemma 1)**: `emResidualError`, `initial_eq_sum_eigenbasis`,
  `one_sub_smul_weightedLaplacian_mulVec_consensusAvgVec`, `emResidualError_succ`,
  `emResidualError_eq_sum`.
- **Mean and covariance evolution**: `emResidualMean`, `emResidualCov`, `emResidualMean_eq_pow`,
  `emResidualCov_eq_sum`, `posSemidef_emResidualCov`, `integral_emResidualError_apply`,
  `covariance_emResidualError_apply`.
- **Asymptotic limits (Lemmas 2 and 3)**: `one_sub_smul_weightedLaplacian_pow_eq`,
  `emCovEigenvalue`, `emResidualCov_eq_orth_mul_diagonal`, `tendsto_emResidualMean`,
  `asympCovEigenvalue`, `asympCovDiag`, `tendsto_emResidualCov`.

## Source correspondence

Corresponds to `arXiv.tex`, `\label{sec:noisyconsensus}` (Section
3.3) and `\label{sec:analysis_noisy}` (Sections 4.1–4.3):
- `\label{EMscheme}`: `emStepSize`, `emGridTime`, `eulerMaruyamaVecStep`, `eulerMaruyamaVecSeq`,
  `emWienerNoise`, `eulerMaruyamaVecSeq_emWienerNoise_eq`.
- `\label{eigen_extension}`,
  `\label{error_recursive}` (Lemma 1): `initial_eq_sum_eigenbasis`,
  `one_sub_smul_weightedLaplacian_mulVec_consensusAvgVec`, `emResidualError`,
  `emResidualError_succ`, `emResidualError_eq_sum`.
- `\label{cov_update}`: `emResidualMean`, `emResidualCov`, `integral_emResidualError_apply`,
  `covariance_emResidualError_apply`.
- `\label{mean_lemma}`, `\label{asymptotic_mean}` (Lemma 2): `tendsto_emResidualMean`.
- `\label{cov_lemma}`, `\label{asymptotic_cov}` (Lemma 3): `asympCovEigenvalue`, `asympCovDiag`,
  `tendsto_emResidualCov`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17083

open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped Matrix InnerProductSpace Topology NNReal

/-! ### 1. Euler–Maruyama Discretization and Wiener Noise Increments -/

section EulerMaruyamaScheme

/-- Uniform Euler–Maruyama time step $\eta = T / N$ on `[0, T]` divided into `N` bins. -/
noncomputable def emStepSize (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

/-- Definitional unfolding of `emStepSize`. -/
theorem emStepSize_def (T : ℝ) (N : ℕ) : emStepSize T N = T / (N : ℝ) :=
  rfl

/-- Nonnegativity of `emStepSize T N` when `0 ≤ T`. -/
theorem emStepSize_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : 0 ≤ emStepSize T N :=
  div_nonneg hT (Nat.cast_nonneg N)

/-- Strict positivity of `emStepSize T N` when `0 < T` and `0 < N`. -/
theorem emStepSize_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) : 0 < emStepSize T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

/-- Grid time $t_k = k \eta = k (T / N)$ for step index `k`. -/
noncomputable def emGridTime (T : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) * emStepSize T N

/-- Definitional unfolding of `emGridTime`. -/
theorem emGridTime_def (T : ℝ) (N k : ℕ) : emGridTime T N k = (k : ℝ) * emStepSize T N :=
  rfl

/-- Nonnegativity of `emGridTime T N k` when `0 ≤ T`. -/
theorem emGridTime_nonneg {T : ℝ} (hT : 0 ≤ T) (N k : ℕ) : 0 ≤ emGridTime T N k :=
  mul_nonneg (Nat.cast_nonneg k) (emStepSize_nonneg hT N)

/-- Monotonicity of `emGridTime T N` in `k` when `0 ≤ T`. -/
theorem emGridTime_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : Monotone (emGridTime T N) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (emStepSize_nonneg hT N)

/-- Grid increment `emGridTime T N (k + 1) - emGridTime T N k = emStepSize T N`. -/
@[simp]
theorem emGridTime_succ_sub (T : ℝ) (N k : ℕ) :
    emGridTime T N (k + 1) - emGridTime T N k = emStepSize T N := by
  simp only [emGridTime_def, Nat.cast_add, Nat.cast_one]
  ring

/-- One-step Euler–Maruyama vector update
$\bm{x} - \eta \bm{L} \bm{x} + \alpha \sqrt{\eta} \bm{z}$. -/
noncomputable def eulerMaruyamaVecStep {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (x z : Fin n → ℝ) : Fin n → ℝ :=
  x - η • (L *ᵥ x) + (α * Real.sqrt η) • z

/-- Definitional unfolding of `eulerMaruyamaVecStep`. -/
theorem eulerMaruyamaVecStep_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (x z : Fin n → ℝ) :
    eulerMaruyamaVecStep L α η x z = x - η • (L *ᵥ x) + (α * Real.sqrt η) • z :=
  rfl

/-- Matrix-vector form of `eulerMaruyamaVecStep`:
$(\bm{I} - \eta \bm{L})\bm{x} + \alpha \sqrt{\eta} \bm{z}$. -/
theorem eulerMaruyamaVecStep_eq_one_sub {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (x z : Fin n → ℝ) :
    eulerMaruyamaVecStep L α η x z =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) *ᵥ x + (α * Real.sqrt η) • z := by
  rw [eulerMaruyamaVecStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Recursive Euler–Maruyama sequence $\bm{x}^{(k)}$ started at $\bm{x}^{(0)} = \bm{c}$ along
noise vectors $\bm{z}^{(k)}$. -/
noncomputable def eulerMaruyamaVecSeq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ :=
  Nat.rec c fun k x ↦ eulerMaruyamaVecStep L α η x (z k)

/-- Initial state $\bm{x}^{(0)} = \bm{c}$ of `eulerMaruyamaVecSeq`. -/
@[simp]
theorem eulerMaruyamaVecSeq_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) :
    eulerMaruyamaVecSeq L α η c z 0 = c :=
  rfl

/-- One-step recursion $\bm{x}^{(k+1)} = \bm{x}^{(k)} - \eta \bm{L}\bm{x}^{(k)} +
\alpha\sqrt{\eta}\bm{z}^{(k)}$ of `eulerMaruyamaVecSeq`. -/
@[simp]
theorem eulerMaruyamaVecSeq_succ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (k : ℕ) :
    eulerMaruyamaVecSeq L α η c z (k + 1) =
      eulerMaruyamaVecStep L α η (eulerMaruyamaVecSeq L α η c z k) (z k) :=
  rfl

/-- Wiener process increment $\bm{w}^{(k)}(\omega) = \bm{b}(t_{k+1})(\omega) - \bm{b}(t_k)(\omega)$
on `MultiWienerSpace (Fin n)`. -/
noncomputable def emWienerIncrement {n : ℕ} (T : ℝ≥0) (N k : ℕ)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) : ℝ :=
  multiWienerCoord i ⟨emGridTime (T : ℝ) N (k + 1), emGridTime_nonneg T.coe_nonneg N (k + 1)⟩ ω -
    multiWienerCoord i ⟨emGridTime (T : ℝ) N k, emGridTime_nonneg T.coe_nonneg N k⟩ ω

/-- Standardized Gaussian noise vector $\bm{z}^{(k)}(\omega) = \eta^{-1/2}\bm{w}^{(k)}(\omega)$
on `MultiWienerSpace (Fin n)`. -/
noncomputable def emWienerNoise {n : ℕ} (T : ℝ≥0) (N k : ℕ)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) : ℝ :=
  (Real.sqrt (emStepSize (T : ℝ) N))⁻¹ * emWienerIncrement T N k ω i

/-- Equivalence between the Wiener-increment form $\bm{x}^{(k)} - \eta\bm{L}\bm{x}^{(k)} +
\alpha \bm{w}^{(k)}$ and the standardized Gaussian form $\bm{x}^{(k)} - \eta\bm{L}\bm{x}^{(k)} +
\alpha\sqrt{\eta}\bm{z}^{(k)}$ for `0 < T` and `0 < N`. -/
theorem eulerMaruyamaVecSeq_emWienerNoise_eq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {N : ℕ} (hN : 0 < N)
    (c : Fin n → ℝ) (ω : MultiWienerSpace (Fin n)) (k : ℕ) :
    eulerMaruyamaVecSeq L α (emStepSize (T : ℝ) N) c (fun m ↦ emWienerNoise T N m ω) (k + 1) =
      eulerMaruyamaVecSeq L α (emStepSize (T : ℝ) N) c (fun m ↦ emWienerNoise T N m ω) k -
        emStepSize (T : ℝ) N •
          (L *ᵥ eulerMaruyamaVecSeq L α (emStepSize (T : ℝ) N) c
            (fun m ↦ emWienerNoise T N m ω) k) +
        α • emWienerIncrement T N k ω := by
  have hη : 0 < emStepSize (T : ℝ) N := emStepSize_pos hT hN
  have hsq : Real.sqrt (emStepSize (T : ℝ) N) ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  rw [eulerMaruyamaVecSeq_succ, eulerMaruyamaVecStep_def]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, emWienerNoise]
  field_simp [hsq]

/-- Each coordinate of `emWienerNoise T N k` has standard normal law $\mathcal{N}(0, 1)$ under
`multiWienerMeasure (Fin n)` whenever `0 < T` and `0 < N`. -/
theorem hasLaw_emWienerNoise {n : ℕ} {T : ℝ≥0} (hT : 0 < (T : ℝ)) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (i : Fin n) :
    HasLaw (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N k ω i)
      (gaussianReal 0 1) (multiWienerMeasure (Fin n)) := by
  let t₀ : ℝ≥0 := ⟨emGridTime (T : ℝ) N k, emGridTime_nonneg T.coe_nonneg N k⟩
  let t₁ : ℝ≥0 := ⟨emGridTime (T : ℝ) N (k + 1), emGridTime_nonneg T.coe_nonneg N (k + 1)⟩
  have hle : t₀ ≤ t₁ := emGridTime_mono T.coe_nonneg N (Nat.le_succ k)
  have hinc : HasLaw (multiWienerCoord i t₁ - multiWienerCoord i t₀)
      (gaussianReal 0 (t₁ - t₀)) (multiWienerMeasure (Fin n)) :=
    hasLaw_sub_multiWienerCoord i hle
  let c : ℝ := (Real.sqrt (emStepSize (T : ℝ) N))⁻¹
  have hm : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  have hm_inc : Measurable (multiWienerCoord i t₁ - multiWienerCoord i t₀) :=
    ((adapted_multiWienerCoord i t₁).mono ((multiWienerFiltration (Fin n)).le t₁) le_rfl).sub
      ((adapted_multiWienerCoord i t₀).mono ((multiWienerFiltration (Fin n)).le t₀) le_rfl)
  have hcomp :
      (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N k ω i) =
        (fun x : ℝ ↦ c * x) ∘ (multiWienerCoord i t₁ - multiWienerCoord i t₀) :=
    rfl
  have hmap :
      (multiWienerMeasure (Fin n)).map (fun ω ↦ emWienerNoise T N k ω i) =
        ((multiWienerMeasure (Fin n)).map (multiWienerCoord i t₁ - multiWienerCoord i t₀)).map
          (fun x : ℝ ↦ c * x) := by
    rw [hcomp, ← Measure.map_map hm hm_inc]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact hm.comp_aemeasurable hinc.aemeasurable
  · rw [hmap, hinc.map_eq, ProbabilityTheory.gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr 1
    apply NNReal.coe_injective
    have hη : 0 < emStepSize (T : ℝ) N := emStepSize_pos hT hN
    have hdiff : ((t₁ - t₀ : ℝ≥0) : ℝ) = emStepSize (T : ℝ) N := by
      rw [NNReal.coe_sub hle]
      exact emGridTime_succ_sub (T : ℝ) N k
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c, hdiff, inv_pow,
      Real.sq_sqrt hη.le]
    exact inv_mul_cancel₀ hη.ne'

/-- Across coordinates `i : Fin n`, the components `emWienerNoise T N k · i` are mutually
independent under `multiWienerMeasure (Fin n)`. -/
theorem iIndepFun_emWienerNoise {n : ℕ} (T : ℝ≥0) (N k : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : MultiWienerSpace (Fin n)) ↦ emWienerNoise T N k ω i)
      (multiWienerMeasure (Fin n)) := by
  let t₀ : ℝ≥0 := ⟨emGridTime (T : ℝ) N k, emGridTime_nonneg T.coe_nonneg N k⟩
  let t₁ : ℝ≥0 := ⟨emGridTime (T : ℝ) N (k + 1), emGridTime_nonneg T.coe_nonneg N (k + 1)⟩
  have hind := iIndepFun_sub_multiWienerCoord (κ := Fin n) (s := t₀) (t := t₁)
  exact hind.comp (fun _ x ↦ (Real.sqrt (emStepSize (T : ℝ) N))⁻¹ * x) (fun _ ↦ by fun_prop)

end EulerMaruyamaScheme

/-! ### 2. Residual Error Recursion (Lemma 1) -/

section ResidualErrorRecursion

/-- Residual error $\bm{e}^{(k)} = \bm{x}^{(k)} - \gamma\mathbf{1}$ at Euler–Maruyama step `k`.
-/
noncomputable def emResidualError {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  eulerMaruyamaVecSeq L α η c z k - (consensusAvgVec (WithLp.toLp 2 c)).ofLp

/-- Definitional unfolding of `emResidualError`. -/
theorem emResidualError_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (k : ℕ) :
    emResidualError L α η c z k =
      eulerMaruyamaVecSeq L α η c z k - (consensusAvgVec (WithLp.toLp 2 c)).ofLp :=
  rfl

/-- Initial residual error $\bm{e}^{(0)} = \bm{c} - \gamma\mathbf{1}$. -/
@[simp]
theorem emResidualError_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) :
    emResidualError L α η c z 0 = c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp :=
  rfl

/-- Orthonormal eigenbasis expansion of the initial state vector
$\bm{c} = \sum_{i=1}^n \zeta_i \bm{\xi}_i$ with $\zeta_i = \langle \bm{\xi}_i, \bm{c}\rangle$,
separating the consensus ground-state term $\zeta_1\bm{\xi}_1 = \gamma\mathbf{1}$. -/
theorem initial_eq_sum_eigenbasis {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (c : EuclideanSpace ℝ (Fin n)) :
    c = consensusAvgVec c +
      ∑ i ∈ Finset.univ.erase (0 : Fin n),
        ⟪weightedLapEigenbasis G μ hG hμ_symm hμ_pos i, c⟫_ℝ •
          weightedLapEigenbasis G μ hG hμ_symm hμ_pos i := by
  let ξ := weightedLapEigenbasis G μ hG hμ_symm hμ_pos
  have hsum : ∑ i : Fin n, ⟪ξ i, c⟫_ℝ • ξ i = c := by
    simpa only [ξ.repr_apply_apply] using ξ.sum_repr c
  nth_rw 1 [← hsum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
    inner_weightedLapEigenbasis_zero_smul hG hμ_symm hμ_pos c]

/-- The consensus vector $\gamma\mathbf{1}$ is fixed by $\bm{I} - \eta \bm{L}$:
$(\bm{I} - \eta \bm{L})(\gamma\mathbf{1}) = \gamma\mathbf{1}$. -/
theorem one_sub_smul_weightedLaplacian_mulVec_consensusAvgVec {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ)
    (η : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ) *ᵥ
        (consensusAvgVec c).ofLp =
      (consensusAvgVec c).ofLp := by
  have hvec : (consensusAvgVec c).ofLp = consensusAvg c • (1 : Fin n → ℝ) := by
    ext i; simp [consensusAvgVec_apply]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hvec, Matrix.mulVec_smul,
    weightedLaplacian_mulVec_one G μ, smul_zero, smul_zero, sub_zero]

/-- **Lemma 1**: the residual error
$\bm{e}^{(k)} = \bm{x}^{(k)} - \gamma\mathbf{1}$ evolves according to
$\bm{e}^{(k+1)} = (\bm{I} - \eta \bm{L})\bm{e}^{(k)} + \alpha\sqrt{\eta}\bm{z}^{(k)}$
for every $k \ge 0$. -/
theorem emResidualError_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (k : ℕ) :
    emResidualError (weightedLaplacian G μ) α η c z (k + 1) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ) *ᵥ
        emResidualError (weightedLaplacian G μ) α η c z k +
      (α * Real.sqrt η) • z k := by
  let L := weightedLaplacian G μ
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - η • L
  let g : Fin n → ℝ := (consensusAvgVec (WithLp.toLp 2 c)).ofLp
  have hg : A *ᵥ g = g := one_sub_smul_weightedLaplacian_mulVec_consensusAvgVec G μ η _
  rw [emResidualError_def, eulerMaruyamaVecSeq_succ, eulerMaruyamaVecStep_eq_one_sub]
  change A *ᵥ eulerMaruyamaVecSeq L α η c z k + (α * Real.sqrt η) • z k - g =
    A *ᵥ (eulerMaruyamaVecSeq L α η c z k - g) + (α * Real.sqrt η) • z k
  rw [Matrix.mulVec_sub, hg]
  abel

/-- Closed-form unrolling of the residual error recursion:
$\bm{e}^{(k)} = (\bm{I} - \eta \bm{L})^k(\bm{c} - \gamma\mathbf{1}) +
\alpha\sqrt{\eta}\sum_{j=0}^{k-1}(\bm{I} - \eta\bm{L})^{k-1-j}\bm{z}^{(j)}$. -/
theorem emResidualError_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α η : ℝ) (c : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (k : ℕ) :
    emResidualError (weightedLaplacian G μ) α η c z k =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ) ^ k *ᵥ
          (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp) +
        (α * Real.sqrt η) •
          ∑ j ∈ Finset.range k,
            (((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ) ^ (k - 1 - j) *ᵥ
              z j) := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - η • weightedLaplacian G μ
  induction k with
  | zero => simp [emResidualError_zero]
  | succ m ih =>
      rw [emResidualError_succ G μ α η c z m, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← pow_succ', Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.sum_range_succ,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec, smul_add, add_assoc]
      congr 2
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ' A (m - 1 - j), ← hexp]

end ResidualErrorRecursion

/-! ### 3. Mean and Covariance Evolution Equations -/

section MeanAndCovarianceEvolution

/-- Deterministic mean sequence $\bm{\mu}^{(k)}$ of the residual error, satisfying
$\bm{\mu}^{(0)} = \bm{c} - \gamma\mathbf{1}$ and
$\bm{\mu}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{\mu}^{(k)}$. -/
noncomputable def emResidualMean {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (c : Fin n → ℝ) : ℕ → Fin n → ℝ :=
  Nat.rec (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp) fun _ m ↦
    ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) *ᵥ m

/-- Initial residual mean $\bm{\mu}^{(0)} = \bm{c} - \gamma\mathbf{1}$. -/
@[simp]
theorem emResidualMean_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (c : Fin n → ℝ) :
    emResidualMean L η c 0 = c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp :=
  rfl

/-- One-step mean recursion $\bm{\mu}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{\mu}^{(k)}$. -/
@[simp]
theorem emResidualMean_succ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (c : Fin n → ℝ) (k : ℕ) :
    emResidualMean L η c (k + 1) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) *ᵥ emResidualMean L η c k :=
  rfl

/-- Closed-form power formula $\bm{\mu}^{(k)} = (\bm{I} - \eta\bm{L})^k(\bm{c} - \gamma\mathbf{1})$.
-/
theorem emResidualMean_eq_pow {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (c : Fin n → ℝ) (k : ℕ) :
    emResidualMean L η c k =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) ^ k *ᵥ
        (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [emResidualMean_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Deterministic covariance matrix sequence $\bm{\Sigma}^{(k)}$ of the residual error, satisfying
$\bm{\Sigma}^{(0)} = \bm{O}$ and
$\bm{\Sigma}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{\Sigma}^{(k)}(\bm{I} - \eta\bm{L})^\top +
\alpha^2 \eta \bm{I}$. -/
noncomputable def emResidualCov {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α η : ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  Nat.rec 0 fun _ S ↦
    ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) * S *
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L)ᵀ +
    (α ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Initial residual covariance $\bm{\Sigma}^{(0)} = \bm{O}$. -/
@[simp]
theorem emResidualCov_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (α η : ℝ) :
    emResidualCov L α η 0 = 0 :=
  rfl

/-- One-step covariance recursion:
$\bm{\Sigma}^{(k+1)} = (\bm{I} - \eta\bm{L})\bm{\Sigma}^{(k)}(\bm{I} - \eta\bm{L})^\top +
\alpha^2\eta\bm{I}$. -/
@[simp]
theorem emResidualCov_succ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (α η : ℝ) (k : ℕ) :
    emResidualCov L α η (k + 1) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) * emResidualCov L α η k *
        ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L)ᵀ +
      (α ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- Closed-form geometric sum formula
$\bm{\Sigma}^{(k)} = \alpha^2\eta \sum_{j=0}^{k-1}(\bm{I} - \eta\bm{L})^j
((\bm{I} - \eta\bm{L})^\top)^j$. -/
theorem emResidualCov_eq_sum {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (α η : ℝ) (k : ℕ) :
    emResidualCov L α η k =
      (α ^ 2 * η) •
        ∑ j ∈ Finset.range k,
          ((1 : Matrix (Fin n) (Fin n) ℝ) - η • L) ^ j *
            (((1 : Matrix (Fin n) (Fin n) ℝ) - η • L)ᵀ) ^ j := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - η • L
  induction k with
  | zero => simp
  | succ m ih =>
      rw [emResidualCov_succ, ih, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul, Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mul, ← smul_add]
      congr 1
      congr 1
      refine Finset.sum_congr (M := Matrix (Fin n) (Fin n) ℝ) rfl fun j _ ↦ ?_
      change A * (A ^ j * (Aᵀ) ^ j) * Aᵀ = A ^ (j + 1) * (Aᵀ) ^ (j + 1)
      rw [← Matrix.mul_assoc, ← pow_succ' A j, Matrix.mul_assoc, ← pow_succ Aᵀ j]

/-- For `0 ≤ η`, every covariance iterate `emResidualCov L α η k` is positive semidefinite. -/
theorem posSemidef_emResidualCov {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (emResidualCov L α η k).PosSemidef := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - η • L
  induction k with
  | zero => exact Matrix.PosSemidef.zero
  | succ m ih =>
      rw [emResidualCov_succ]
      have hterm1 : (A * emResidualCov L α η m * Aᵀ).PosSemidef := by
        simpa [Matrix.mul_assoc] using ih.mul_mul_conjTranspose_same A
      have hterm2 : ((α ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (by positivity)
      exact hterm1.add hterm2

section StochasticMoments

private lemma memLp_emWienerNoise {n : ℕ} {T : ℝ≥0} (hT : 0 < (T : ℝ)) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (i : Fin n) (p : ℝ≥0) :
    MemLp (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N k ω i)
      p (multiWienerMeasure (Fin n)) :=
  (hasLaw_emWienerNoise hT hN k i).memLp (memLp_id_gaussianReal p)

private lemma integral_emWienerNoise {n : ℕ} {T : ℝ≥0} (hT : 0 < (T : ℝ)) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (i : Fin n) :
    ∫ ω : MultiWienerSpace (Fin n), emWienerNoise T N k ω i ∂(multiWienerMeasure (Fin n)) = 0 := by
  have h := (hasLaw_emWienerNoise hT hN k i).integral_comp (f := id) (by fun_prop)
  simpa using h.trans integral_id_gaussianReal

private lemma integral_emWienerNoise_sq {n : ℕ} {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {N : ℕ} (hN : 0 < N) (k : ℕ) (i : Fin n) :
    ∫ ω : MultiWienerSpace (Fin n), (emWienerNoise T N k ω i) ^ 2
      ∂(multiWienerMeasure (Fin n)) = 1 := by
  have h := (hasLaw_emWienerNoise hT hN k i).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at hv
  simp only [integral_id_gaussianReal, sub_zero, id_eq, NNReal.coe_one] at hv
  simpa [Function.comp_def] using h.trans hv

private lemma indepFun_emWienerNoise_of_ne {n : ℕ} (T : ℝ≥0) (N : ℕ)
    {r₁ r₂ : ℕ} {p₁ p₂ : Fin n} (hne : (r₁, p₁) ≠ (r₂, p₂)) :
    IndepFun (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N r₁ ω p₁)
      (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N r₂ ω p₂)
      (multiWienerMeasure (Fin n)) := by
  by_cases hr : r₁ = r₂
  · subst hr
    have hp : p₁ ≠ p₂ := fun h ↦ hne (congrArg (Prod.mk r₁) h)
    exact (iIndepFun_emWienerNoise T N r₁).indepFun hp
  · suffices hlt : ∀ {a b : ℕ} (q₁ q₂ : Fin n), a < b →
        IndepFun (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N a ω q₁)
          (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N b ω q₂)
          (multiWienerMeasure (Fin n)) by
      rcases lt_or_gt_of_ne hr with h12 | h21
      · exact hlt p₁ p₂ h12
      · exact (hlt p₂ p₁ h21).symm
    intro a b q₁ q₂ hab
    let sa0 : ℝ≥0 := ⟨emGridTime (T : ℝ) N a, emGridTime_nonneg T.coe_nonneg N a⟩
    let sa1 : ℝ≥0 := ⟨emGridTime (T : ℝ) N (a + 1), emGridTime_nonneg T.coe_nonneg N (a + 1)⟩
    let sb0 : ℝ≥0 := ⟨emGridTime (T : ℝ) N b, emGridTime_nonneg T.coe_nonneg N b⟩
    let sb1 : ℝ≥0 := ⟨emGridTime (T : ℝ) N (b + 1), emGridTime_nonneg T.coe_nonneg N (b + 1)⟩
    have hsb : sb0 ≤ sb1 := emGridTime_mono T.coe_nonneg N (Nat.le_succ b)
    have ha1_le_b0 : sa1 ≤ sb0 := emGridTime_mono T.coe_nonneg N (Nat.succ_le_of_lt hab)
    have hind_sup := indep_iSup_comap_sub_multiWienerFiltration (κ := Fin n) hsb
    have hind_q2 : Indep
        (MeasurableSpace.comap (multiWienerCoord q₂ sb1 - multiWienerCoord q₂ sb0) inferInstance)
        (multiWienerFiltration (Fin n) sb0) (multiWienerMeasure (Fin n)) :=
      indep_of_indep_of_le_left hind_sup
        (le_iSup (fun j : Fin n ↦ MeasurableSpace.comap
          (multiWienerCoord j sb1 - multiWienerCoord j sb0) inferInstance) q₂)
    have hmeas_q1 : Measurable[multiWienerFiltration (Fin n) sb0]
        (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N a ω q₁) := by
      have h1 : Measurable[multiWienerFiltration (Fin n) sa1] (multiWienerCoord q₁ sa1) :=
        adapted_multiWienerCoord q₁ sa1
      have h0 : Measurable[multiWienerFiltration (Fin n) sa1] (multiWienerCoord q₁ sa0) :=
        (adapted_multiWienerCoord q₁ sa0).mono
          ((multiWienerFiltration (Fin n)).mono (emGridTime_mono T.coe_nonneg N (Nat.le_succ a)))
          le_rfl
      have hsub : Measurable[multiWienerFiltration (Fin n) sb0]
          (fun ω ↦ multiWienerCoord q₁ sa1 ω - multiWienerCoord q₁ sa0 ω) :=
        (h1.sub h0).mono ((multiWienerFiltration (Fin n)).mono ha1_le_b0) le_rfl
      exact measurable_const.mul hsub
    have hmeas_q2 : Measurable[MeasurableSpace.comap
        (multiWienerCoord q₂ sb1 - multiWienerCoord q₂ sb0) inferInstance]
        (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N b ω q₂) := by
      have hm : Measurable (fun x : ℝ ↦ (Real.sqrt (emStepSize (T : ℝ) N))⁻¹ * x) := by
        fun_prop
      exact hm.comp (comap_measurable _)
    exact ((IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_q2 hmeas_q1.comap_le)
        hmeas_q2.comap_le)).symm

private lemma integral_emWienerNoise_mul {n : ℕ} {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {N : ℕ} (hN : 0 < N) (r₁ r₂ : ℕ) (p₁ p₂ : Fin n) :
    ∫ ω : MultiWienerSpace (Fin n),
        emWienerNoise T N r₁ ω p₁ * emWienerNoise T N r₂ ω p₂
      ∂(multiWienerMeasure (Fin n)) = if r₁ = r₂ ∧ p₁ = p₂ then 1 else 0 := by
  by_cases h : r₁ = r₂ ∧ p₁ = p₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, ← sq]
    exact integral_emWienerNoise_sq hT hN r₁ p₁
  · have hne : (r₁, p₁) ≠ (r₂, p₂) := fun heq ↦ h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    simp only [h, ↓reduceIte]
    have hind := indepFun_emWienerNoise_of_ne T N hne
    change ∫ ω : MultiWienerSpace (Fin n),
      ((fun ω' ↦ emWienerNoise T N r₁ ω' p₁) * (fun ω' ↦ emWienerNoise T N r₂ ω' p₂)) ω
      ∂(multiWienerMeasure (Fin n)) = 0
    rw [hind.integral_mul_eq_mul_integral
      (memLp_emWienerNoise hT hN r₁ p₁ 1).aestronglyMeasurable
      (memLp_emWienerNoise hT hN r₂ p₂ 1).aestronglyMeasurable,
      integral_emWienerNoise hT hN r₁ p₁, zero_mul]

/-- Exact expectation of the Euler–Maruyama residual error at step `k` under
`multiWienerMeasure (Fin n)` (`0 < T`, `0 < N`):
$\mathbb{E}[e^{(k)}_i] = \mu^{(k)}_i$. -/
theorem integral_emResidualError_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {N : ℕ} (hN : 0 < N)
    (c : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    ∫ ω : MultiWienerSpace (Fin n),
        emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k i
      ∂(multiWienerMeasure (Fin n)) =
      emResidualMean (weightedLaplacian G μ) (emStepSize (T : ℝ) N) c k i := by
  let L := weightedLaplacian G μ
  let η := emStepSize (T : ℝ) N
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - η • L
  have hexp (ω : MultiWienerSpace (Fin n)) :
      emResidualError L α η c (fun m ↦ emWienerNoise T N m ω) k i =
        emResidualMean L η c k i +
          ∑ r ∈ Finset.range k, ∑ p : Fin n,
            (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) * emWienerNoise T N r ω p := by
    rw [emResidualError_eq_sum G μ α η c _ k, emResidualMean_eq_pow]
    dsimp only [L, η, A]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    congr 1
    congr 1; ext r
    congr 1; ext p
    ring
  have hexp_fn :
      (fun ω : MultiWienerSpace (Fin n) ↦
        emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k i) =
      fun ω ↦ emResidualMean L η c k i +
        ∑ r ∈ Finset.range k, ∑ p : Fin n,
          (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) * emWienerNoise T N r ω p :=
    funext hexp
  rw [hexp_fn]
  have hint_term (r : ℕ) (p : Fin n) : Integrable
      (fun ω : MultiWienerSpace (Fin n) ↦
        (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) * emWienerNoise T N r ω p)
      (multiWienerMeasure (Fin n)) :=
    ((memLp_emWienerNoise hT hN r p 1).integrable le_rfl).const_mul _
  have hint_inner (r : ℕ) : Integrable
      (fun ω : MultiWienerSpace (Fin n) ↦
        ∑ p : Fin n, (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) * emWienerNoise T N r ω p)
      (multiWienerMeasure (Fin n)) :=
    integrable_finsetSum Finset.univ fun p _ ↦ hint_term r p
  have hint_sum : Integrable
      (fun ω : MultiWienerSpace (Fin n) ↦
        ∑ r ∈ Finset.range k, ∑ p : Fin n,
          (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) * emWienerNoise T N r ω p)
      (multiWienerMeasure (Fin n)) :=
    integrable_finsetSum (Finset.range k) fun r _ ↦ hint_inner r
  rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum (Finset.range k) fun r _ ↦ hint_inner r]
  have hzero :
      (∑ r ∈ Finset.range k, ∫ ω : MultiWienerSpace (Fin n),
        ∑ p : Fin n, (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) * emWienerNoise T N r ω p
        ∂(multiWienerMeasure (Fin n))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun p _ ↦ hint_term r p]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_const_mul, integral_emWienerNoise hT hN r p, mul_zero]
  rw [hzero, add_zero]

/-- Exact entrywise covariance of the Euler–Maruyama residual error at step `k` under
`multiWienerMeasure (Fin n)` (`0 < T`, `0 < N`):
$\mathrm{Cov}(e^{(k)}_i, e^{(k)}_j) = \Sigma^{(k)}_{ij}$. -/
theorem covariance_emResidualError_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {N : ℕ} (hN : 0 < N)
    (c : Fin n → ℝ) (k : ℕ) (i j : Fin n) :
    cov[fun ω : MultiWienerSpace (Fin n) ↦
          emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
            (fun m ↦ emWienerNoise T N m ω) k i,
        fun ω : MultiWienerSpace (Fin n) ↦
          emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
            (fun m ↦ emWienerNoise T N m ω) k j;
        multiWienerMeasure (Fin n)] =
      emResidualCov (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) k i j := by
  let P := multiWienerMeasure (Fin n)
  let L := weightedLaplacian G μ
  let η := emStepSize (T : ℝ) N
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - η • L
  let Z (idx : Fin n) (ω : MultiWienerSpace (Fin n)) : ℝ :=
    ∑ r ∈ Finset.range k, ∑ p : Fin n,
      (α * Real.sqrt η * (A ^ (k - 1 - r)) idx p) * emWienerNoise T N r ω p
  have hZ_mem (idx : Fin n) : MemLp (Z idx) 2 P :=
    memLp_finsetSum (Finset.range k) fun r _ ↦
      memLp_finsetSum Finset.univ fun p _ ↦
        (memLp_emWienerNoise hT hN r p 2).const_mul _
  have hX_eq (idx : Fin n) :
      (fun ω : MultiWienerSpace (Fin n) ↦
        emResidualError L α η c (fun m ↦ emWienerNoise T N m ω) k idx) =
      fun ω ↦ emResidualMean L η c k idx + Z idx ω := by
    ext ω
    rw [emResidualError_eq_sum G μ α η c _ k, emResidualMean_eq_pow]
    change (A ^ k *ᵥ (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) idx +
      (α * Real.sqrt η) *
        (∑ r ∈ Finset.range k, (A ^ (k - 1 - r) *ᵥ fun m ↦ emWienerNoise T N r ω m)) idx = _
    simp only [Z, Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    congr 1; ext r
    congr 1; ext p
    ring
  have hX_mem (idx : Fin n) : MemLp
      (fun ω : MultiWienerSpace (Fin n) ↦
        emResidualError L α η c (fun m ↦ emWienerNoise T N m ω) k idx) 2 P := by
    rw [hX_eq]
    exact (memLp_const _).add (hZ_mem idx)
  have hZ_int (idx : Fin n) : ∫ ω, Z idx ω ∂P = 0 := by
    have hint_term (r : ℕ) (p : Fin n) : Integrable
        (fun ω ↦ (α * Real.sqrt η * (A ^ (k - 1 - r)) idx p) * emWienerNoise T N r ω p) P :=
      ((memLp_emWienerNoise hT hN r p 1).integrable le_rfl).const_mul _
    have hint_inner (r : ℕ) : Integrable
        (fun ω ↦ ∑ p : Fin n, (α * Real.sqrt η * (A ^ (k - 1 - r)) idx p) * emWienerNoise T N r ω p)
        P :=
      integrable_finsetSum Finset.univ fun p _ ↦ hint_term r p
    dsimp only [Z]
    rw [integral_finsetSum (Finset.range k) fun r _ ↦ hint_inner r]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun p _ ↦ hint_term r p]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_const_mul, integral_emWienerNoise hT hN r p, mul_zero]
  rw [ProbabilityTheory.covariance_eq_sub (hX_mem i) (hX_mem j)]
  have hprod_fn :
      (fun ω : MultiWienerSpace (Fin n) ↦
        emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k i *
        emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k j) =
      fun ω ↦ (emResidualMean L η c k i + Z i ω) * (emResidualMean L η c k j + Z j ω) := by
    ext ω
    exact congrArg₂ (· * ·) (congrFun (hX_eq i) ω) (congrFun (hX_eq j) ω)
  change ∫ ω,
      (emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k i *
        emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k j) ∂P -
    (∫ ω, emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
        (fun m ↦ emWienerNoise T N m ω) k i ∂P) *
      (∫ ω, emResidualError (weightedLaplacian G μ) α (emStepSize (T : ℝ) N) c
          (fun m ↦ emWienerNoise T N m ω) k j ∂P) =
    emResidualCov L α η k i j
  rw [integral_emResidualError_apply G μ α hT hN c k i,
    integral_emResidualError_apply G μ α hT hN c k j, hprod_fn]
  have hZ_prod_int : Integrable (fun ω ↦ Z i ω * Z j ω) P :=
    (hZ_mem i).integrable_mul (hZ_mem j)
  have hZ_i_int : Integrable (Z i) P := (hZ_mem i).integrable one_le_two
  have hZ_j_int : Integrable (Z j) P := (hZ_mem j).integrable one_le_two
  have hexpand_int :
      (∫ ω, (emResidualMean L η c k i + Z i ω) * (emResidualMean L η c k j + Z j ω) ∂P) =
      emResidualMean L η c k i * emResidualMean L η c k j + ∫ ω, Z i ω * Z j ω ∂P := by
    have hpt :
        (fun ω : MultiWienerSpace (Fin n) ↦
          (emResidualMean L η c k i + Z i ω) * (emResidualMean L η c k j + Z j ω)) =
        fun ω ↦ (emResidualMean L η c k i * emResidualMean L η c k j +
          emResidualMean L η c k i * Z j ω) +
          (Z i ω * emResidualMean L η c k j + Z i ω * Z j ω) := by
      ext ω; ring
    have hint1 : Integrable (fun ω : MultiWienerSpace (Fin n) ↦
        emResidualMean L η c k i * emResidualMean L η c k j +
          emResidualMean L η c k i * Z j ω) P :=
      (integrable_const _).add (hZ_j_int.const_mul _)
    have hint2 : Integrable (fun ω : MultiWienerSpace (Fin n) ↦
        Z i ω * emResidualMean L η c k j + Z i ω * Z j ω) P :=
      (hZ_i_int.mul_const _).add hZ_prod_int
    rw [hpt, integral_add hint1 hint2,
        integral_add (integrable_const _) (hZ_j_int.const_mul _),
        integral_add (hZ_i_int.mul_const _) hZ_prod_int,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
        hZ_int i, hZ_int j, mul_zero, zero_mul, add_zero, zero_add]
  rw [hexpand_int, add_sub_cancel_left]
  have hprod_expand (ω : MultiWienerSpace (Fin n)) :
      Z i ω * Z j ω =
        ∑ r₁ ∈ Finset.range k, ∑ p₁ : Fin n, ∑ r₂ ∈ Finset.range k, ∑ p₂ : Fin n,
          ((α * Real.sqrt η * (A ^ (k - 1 - r₁)) i p₁) *
            (α * Real.sqrt η * (A ^ (k - 1 - r₂)) j p₂)) *
            (emWienerNoise T N r₁ ω p₁ * emWienerNoise T N r₂ ω p₂) := by
    simp only [Z]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    congr 1; ext r₁
    congr 1; ext p₁
    congr 1; ext r₂
    congr 1; ext p₂
    ring
  simp_rw [hprod_expand]
  have hint_prod (r₁ : ℕ) (p₁ : Fin n) (r₂ : ℕ) (p₂ : Fin n) :
      Integrable (fun ω ↦
        ((α * Real.sqrt η * (A ^ (k - 1 - r₁)) i p₁) *
          (α * Real.sqrt η * (A ^ (k - 1 - r₂)) j p₂)) *
          (emWienerNoise T N r₁ ω p₁ * emWienerNoise T N r₂ ω p₂)) P := by
    have hm1 : MemLp (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N r₁ ω p₁) 2 P := by
      simpa using memLp_emWienerNoise hT hN r₁ p₁ 2
    have hm2 : MemLp (fun ω : MultiWienerSpace (Fin n) ↦ emWienerNoise T N r₂ ω p₂) 2 P := by
      simpa using memLp_emWienerNoise hT hN r₂ p₂ 2
    exact (hm1.integrable_mul hm2).const_mul _
  rw [integral_finsetSum (Finset.range k) fun r₁ _ ↦ integrable_finsetSum Finset.univ fun p₁ _ ↦
    integrable_finsetSum (Finset.range k) fun r₂ _ ↦ integrable_finsetSum Finset.univ fun p₂ _ ↦
      hint_prod r₁ p₁ r₂ p₂]
  have hsum_val :
      (∑ r₁ ∈ Finset.range k, ∫ ω, ∑ p₁ : Fin n, ∑ r₂ ∈ Finset.range k, ∑ p₂ : Fin n,
        ((α * Real.sqrt η * (A ^ (k - 1 - r₁)) i p₁) *
          (α * Real.sqrt η * (A ^ (k - 1 - r₂)) j p₂)) *
          (emWienerNoise T N r₁ ω p₁ * emWienerNoise T N r₂ ω p₂) ∂P) =
      ∑ r ∈ Finset.range k, ∑ p : Fin n,
        (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) *
          (α * Real.sqrt η * (A ^ (k - 1 - r)) j p) := by
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    rw [integral_finsetSum Finset.univ fun p₁ _ ↦ integrable_finsetSum (Finset.range k) fun r₂ _ ↦
      integrable_finsetSum Finset.univ fun p₂ _ ↦ hint_prod r₁ p₁ r₂ p₂]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [integral_finsetSum (Finset.range k) fun r₂ _ ↦ integrable_finsetSum Finset.univ fun p₂ _ ↦
      hint_prod r₁ p₁ r₂ p₂]
    have hr₂_sum :
        (∑ r₂ ∈ Finset.range k, ∫ ω, ∑ p₂ : Fin n,
          ((α * Real.sqrt η * (A ^ (k - 1 - r₁)) i p₁) *
            (α * Real.sqrt η * (A ^ (k - 1 - r₂)) j p₂)) *
            (emWienerNoise T N r₁ ω p₁ * emWienerNoise T N r₂ ω p₂) ∂P) =
        ∫ ω, ∑ p₂ : Fin n,
          ((α * Real.sqrt η * (A ^ (k - 1 - r₁)) i p₁) *
            (α * Real.sqrt η * (A ^ (k - 1 - r₁)) j p₂)) *
            (emWienerNoise T N r₁ ω p₁ * emWienerNoise T N r₁ ω p₂) ∂P := by
      refine Finset.sum_eq_single r₁ ?_ (fun hnot ↦ absurd hr₁ hnot)
      intro r₂ _ hne
      rw [integral_finsetSum Finset.univ fun p₂ _ ↦ hint_prod r₁ p₁ r₂ p₂]
      refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
      rw [integral_const_mul, integral_emWienerNoise_mul hT hN r₁ r₂ p₁ p₂,
        ite_eq_right (fun h ↦ absurd h.1 hne.symm), mul_zero]
    rw [hr₂_sum, integral_finsetSum Finset.univ fun p₂ _ ↦ hint_prod r₁ p₁ r₁ p₂]
    refine (Finset.sum_eq_single p₁ ?_ (fun hnot ↦ absurd (Finset.mem_univ p₁) hnot)).trans ?_
    · intro p₂ _ hne
      rw [integral_const_mul, integral_emWienerNoise_mul hT hN r₁ r₁ p₁ p₂,
        ite_eq_right (fun h ↦ absurd h.2 hne.symm), mul_zero]
    · rw [integral_const_mul, integral_emWienerNoise_mul hT hN r₁ r₁ p₁ p₁,
        ite_eq_left ⟨rfl, rfl⟩, mul_one]
  rw [hsum_val, emResidualCov_eq_sum]
  have hη : 0 ≤ η := (emStepSize_pos hT hN).le
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
  have hrev :
      (∑ r ∈ Finset.range k, ∑ p : Fin n,
        (α * Real.sqrt η * (A ^ (k - 1 - r)) i p) *
          (α * Real.sqrt η * (A ^ (k - 1 - r)) j p)) =
      ∑ m ∈ Finset.range k, ∑ p : Fin n,
        (α * Real.sqrt η * (A ^ m) i p) * (α * Real.sqrt η * (A ^ m) j p) :=
    Finset.sum_range_reflect (fun r ↦ ∑ p : Fin n,
      (α * Real.sqrt η * (A ^ r) i p) * (α * Real.sqrt η * (A ^ r) j p)) k
  rw [hrev]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ← Matrix.transpose_pow, Finset.mul_sum]
  congr 1; ext m
  congr 1; ext p
  calc
    (α * Real.sqrt η * (A ^ m) i p) * (α * Real.sqrt η * (A ^ m) j p)
        = (α ^ 2 * Real.sqrt η ^ 2) * ((A ^ m) i p * (A ^ m) j p) := by ring
    _ = α ^ 2 * η * ((A ^ m) i p * (A ^ m) j p) := by rw [hsq]

end StochasticMoments

end MeanAndCovarianceEvolution

/-! ### 4. Spectral Representation and Asymptotic Mean and Covariance (Lemmas 2 and 3) -/

section AsymptoticMoments

/-- Orthogonal diagonalization of $(\bm{I} - \eta \bm{L})^k$:
$(\bm{I} - \eta \bm{L})^k = \bm{U}\mathrm{diag}((1 - \eta\lambda_1)^k, \dots,
(1 - \eta\lambda_n)^k)\bm{U}^\top$. -/
theorem one_sub_smul_weightedLaplacian_pow_eq {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (η : ℝ) (k : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ) ^ k =
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (fun i ↦ (1 - η * weightedLapEigenvalues G μ hμ_symm i) ^ k) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ := by
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hbase :
      (1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ =
        U * Matrix.diagonal (fun i ↦ 1 - η * lam i) * Uᵀ := by
    rw [weightedLaplacian_eq_orth_mul_diagonal hG hμ_symm hμ_pos]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Uᵀ := by
      rw [Matrix.mul_one, weightedLapOrthMatrix_mul_transpose hG hμ_symm hμ_pos]
    have hdiag :
        (1 : Matrix (Fin n) (Fin n) ℝ) - η • Matrix.diagonal lam =
          Matrix.diagonal (fun i ↦ 1 - η * lam i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      (1 : Matrix (Fin n) (Fin n) ℝ) - η • (U * Matrix.diagonal lam * Uᵀ)
          = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Uᵀ -
              (U * (η • Matrix.diagonal lam)) * Uᵀ := by
            nth_rw 1 [h1]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * ((1 : Matrix (Fin n) (Fin n) ℝ) - η • Matrix.diagonal lam) * Uᵀ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun i ↦ 1 - η * lam i) * Uᵀ := by rw [hdiag]
  induction k with
  | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one,
        weightedLapOrthMatrix_mul_transpose hG hμ_symm hμ_pos]
  | succ m ih =>
      rw [pow_succ, ih, hbase]
      calc
        (U * Matrix.diagonal (fun i ↦ (1 - η * lam i) ^ m) * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ 1 - η * lam i) * Uᵀ)
            = U * Matrix.diagonal (fun i ↦ (1 - η * lam i) ^ m) * (Uᵀ * U) *
                Matrix.diagonal (fun i ↦ 1 - η * lam i) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (1 - η * lam i) ^ m) *
              Matrix.diagonal (fun i ↦ 1 - η * lam i)) * Uᵀ := by
              rw [transpose_mul_weightedLapOrthMatrix hG hμ_symm hμ_pos, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (1 - η * lam i) ^ (m + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              refine congrArg (fun D ↦ U * D * Uᵀ) (congrArg Matrix.diagonal ?_)
              ext i
              rfl

/-- Scalar covariance eigenvalue $s^{(k)}(\lambda) = \sum_{j=0}^{k-1} \alpha^2\eta
(1 - \eta\lambda)^{2j}$ for the discrete-time covariance evolution. -/
def emCovEigenvalue (α η lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, α ^ 2 * η * (1 - η * lam) ^ (2 * j)

/-- Definitional unfolding of `emCovEigenvalue`. -/
theorem emCovEigenvalue_def (α η lam : ℝ) (k : ℕ) :
    emCovEigenvalue α η lam k =
      ∑ j ∈ Finset.range k, α ^ 2 * η * (1 - η * lam) ^ (2 * j) :=
  rfl

/-- At the zero eigenvalue $\lambda = 0$, $s^{(k)}(0) = \alpha^2 k \eta$. -/
theorem emCovEigenvalue_zero (α η : ℝ) (k : ℕ) :
    emCovEigenvalue α η 0 k = α ^ 2 * (k : ℝ) * η := by
  simp only [emCovEigenvalue_def, mul_zero, sub_zero, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- Geometric-series identity
$(1 - (1 - \eta\lambda)^2) s^{(k)}(\lambda) = \alpha^2\eta (1 - (1 - \eta\lambda)^{2k})$. -/
theorem one_sub_sq_mul_emCovEigenvalue (α η lam : ℝ) (k : ℕ) :
    (1 - (1 - η * lam) ^ 2) * emCovEigenvalue α η lam k =
      α ^ 2 * η * (1 - (1 - η * lam) ^ (2 * k)) := by
  let r : ℝ := 1 - η * lam
  have hsum :
      (1 - r ^ 2) * ∑ j ∈ Finset.range k, (r ^ 2) ^ j = 1 - (r ^ 2) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hrew :
      emCovEigenvalue α η lam k = (α ^ 2 * η) * ∑ j ∈ Finset.range k, (r ^ 2) ^ j := by
    rw [emCovEigenvalue_def, Finset.mul_sum]
    congr 1
    ext j
    rw [pow_mul]
  rw [hrew]
  calc
    (1 - r ^ 2) * ((α ^ 2 * η) * ∑ j ∈ Finset.range k, (r ^ 2) ^ j)
        = (α ^ 2 * η) * ((1 - r ^ 2) * ∑ j ∈ Finset.range k, (r ^ 2) ^ j) := by ring
    _ = (α ^ 2 * η) * (1 - (r ^ 2) ^ k) := by rw [hsum]
    _ = α ^ 2 * η * (1 - r ^ (2 * k)) := by rw [pow_mul]

/-- Orthogonal diagonalization of the residual covariance matrix:
$\bm{\Sigma}^{(k)} = \bm{U}\mathrm{diag}(s^{(k)}(\lambda_1), \dots,
s^{(k)}(\lambda_n))\bm{U}^\top$. -/
theorem emResidualCov_eq_orth_mul_diagonal {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (α η : ℝ) (k : ℕ) :
    emResidualCov (weightedLaplacian G μ) α η k =
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (fun i ↦ emCovEigenvalue α η (weightedLapEigenvalues G μ hμ_symm i) k) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ := by
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  rw [emResidualCov_eq_sum]
  have hterm (j : ℕ) :
      ((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ) ^ j *
          (((1 : Matrix (Fin n) (Fin n) ℝ) - η • weightedLaplacian G μ)ᵀ) ^ j =
        U * Matrix.diagonal (fun i ↦ (1 - η * lam i) ^ (2 * j)) * Uᵀ := by
    rw [← Matrix.transpose_pow, one_sub_smul_weightedLaplacian_pow_eq hG hμ_symm hμ_pos η j,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, transpose_mul_weightedLapOrthMatrix hG hμ_symm hμ_pos,
      Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc U,
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc U]
    refine congrArg (fun D ↦ U * D * Uᵀ) (congrArg Matrix.diagonal ?_)
    ext i
    rw [two_mul, pow_add]
  have hdiag_sum :
      (∑ j ∈ Finset.range k,
        Matrix.diagonal (fun i : Fin n ↦ (1 - η * lam i) ^ (2 * j))) =
      Matrix.diagonal (fun i : Fin n ↦ ∑ j ∈ Finset.range k, (1 - η * lam i) ^ (2 * j)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.sum_apply]
  simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [hdiag_sum, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  refine congrArg (fun D ↦ U * D * Uᵀ) (congrArg Matrix.diagonal ?_)
  ext i
  rw [Pi.smul_apply, smul_eq_mul, emCovEigenvalue_def, Finset.mul_sum]

private lemma tendsto_one_sub_mul_div_pow_exp (T lam : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - emStepSize T N * lam) ^ N) atTop
      (𝓝 (Real.exp (-T * lam))) := by
  have h := Real.tendsto_one_add_div_pow_exp (-T * lam)
  refine h.congr fun N ↦ ?_
  congr 1
  simp only [emStepSize_def]
  ring

private lemma tendsto_one_sub_mul_div_pow_two_mul_exp (T lam : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - emStepSize T N * lam) ^ (2 * N)) atTop
      (𝓝 (Real.exp (-2 * lam * T))) := by
  have h := (tendsto_one_sub_mul_div_pow_exp T lam).pow 2
  have hexp : (Real.exp (-T * lam)) ^ 2 = Real.exp (-2 * lam * T) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp] at h
  refine h.congr fun N ↦ ?_
  rw [mul_comm 2 N, pow_mul]

/-- **Lemma 2**: for any $T \in \mathbb{R}$, as
$N \to \infty$ with step size $\eta = T / N$, the residual error mean $\bm{\mu}^{(N)}$ converges
to $\exp(-T\bm{L})(\bm{c} - \gamma\mathbf{1})$. -/
theorem tendsto_emResidualMean {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (T : ℝ) (c : Fin n → ℝ) :
    Tendsto (fun N : ℕ ↦ emResidualMean (weightedLaplacian G μ) (emStepSize T N) c N)
      atTop
      (𝓝 (NormedSpace.exp (-T • weightedLaplacian G μ) *ᵥ
        (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp))) := by
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  let r₀ := c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp
  have hrew (N : ℕ) :
      emResidualMean (weightedLaplacian G μ) (emStepSize T N) c N =
        (U * Matrix.diagonal (fun i ↦ (1 - emStepSize T N * lam i) ^ N) * Uᵀ) *ᵥ r₀ := by
    rw [emResidualMean_eq_pow, one_sub_smul_weightedLaplacian_pow_eq hG hμ_symm hμ_pos]
  have hlim_mat :
      Tendsto (fun N : ℕ ↦ U * Matrix.diagonal (fun i ↦ (1 - emStepSize T N * lam i) ^ N) * Uᵀ)
        atTop (𝓝 (NormedSpace.exp (-T • weightedLaplacian G μ))) := by
    rw [exp_neg_smul_weightedLaplacian_eq hG hμ_symm hμ_pos T]
    have hdiag :
        Tendsto (fun N : ℕ ↦ Matrix.diagonal (fun i : Fin n ↦ (1 - emStepSize T N * lam i) ^ N))
          atTop (𝓝 (Matrix.diagonal (fun i : Fin n ↦ Real.exp (-T * lam i)))) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simpa using tendsto_one_sub_mul_div_pow_exp T (lam i)
      · simp [hij]
    exact (tendsto_const_nhds.mul hdiag).mul tendsto_const_nhds
  simp_rw [hrew]
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  have hsum_tendsto : ∀ s : Finset (Fin n),
      Tendsto (fun N : ℕ ↦ ∑ j ∈ s,
        (U * Matrix.diagonal (fun k ↦ (1 - emStepSize T N * lam k) ^ N) * Uᵀ) i j * r₀ j)
        atTop (𝓝 (∑ j ∈ s, (NormedSpace.exp (-T • weightedLaplacian G μ)) i j * r₀ j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hentry : Tendsto
            (fun N : ℕ ↦ (U * Matrix.diagonal (fun k ↦ (1 - emStepSize T N * lam k) ^ N) * Uᵀ) i a)
            atTop (𝓝 ((NormedSpace.exp (-T • weightedLaplacian G μ)) i a)) :=
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_mat i) a)
        exact (hentry.mul_const (r₀ a)).add ih
  exact hsum_tendsto Finset.univ

/-- Limiting eigenvalue $\theta_i = \frac{\alpha^2}{2\lambda_i}(1 - e^{-2\lambda_i t})$ for
positive Laplacian eigenvalues $\lambda_i > 0$. -/
noncomputable def asympCovEigenvalue (α t lam : ℝ) : ℝ :=
  (α ^ 2 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))

/-- Definitional unfolding of `asympCovEigenvalue`. -/
theorem asympCovEigenvalue_def (α t lam : ℝ) :
    asympCovEigenvalue α t lam = (α ^ 2 / (2 * lam)) * (1 - Real.exp (-2 * lam * t)) :=
  rfl

/-- Limiting diagonal spectrum $(\alpha^2 t, \theta_2, \dots, \theta_n)$ in
$\bm{\Sigma}(t) = \bm{U}\mathrm{diag}(\alpha^2 t, \theta_2, \dots, \theta_n)\bm{U}^\top$. -/
noncomputable def asympCovDiag {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) (α t : ℝ) (i : Fin n) : ℝ :=
  if i = 0 then α ^ 2 * t else asympCovEigenvalue α t (weightedLapEigenvalues G μ hμ_symm i)

/-- Definitional unfolding of `asympCovDiag`. -/
theorem asympCovDiag_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) (α t : ℝ) (i : Fin n) :
    asympCovDiag G μ hμ_symm α t i =
      if i = 0 then α ^ 2 * t else asympCovEigenvalue α t (weightedLapEigenvalues G μ hμ_symm i) :=
  rfl

/-- Evaluation of `asympCovDiag` at index `0` ($\lambda_1 = 0$). -/
@[simp]
theorem asympCovDiag_zero {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) (α t : ℝ) :
    asympCovDiag G μ hμ_symm α t 0 = α ^ 2 * t :=
  rfl

/-- Evaluation of `asympCovDiag` at index `i ≠ 0`. -/
@[simp]
theorem asympCovDiag_of_ne_zero {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) (α t : ℝ) {i : Fin n} (hi : i ≠ 0) :
    asympCovDiag G μ hμ_symm α t i =
      asympCovEigenvalue α t (weightedLapEigenvalues G μ hμ_symm i) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

private lemma tendsto_emCovEigenvalue_pos (α : ℝ) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) :
    Tendsto (fun N : ℕ ↦ emCovEigenvalue α (emStepSize T N) lam N) atTop
      (𝓝 (asympCovEigenvalue α T lam)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T * lam / 2)
  have hev : ∀ᶠ N : ℕ in atTop,
      emCovEigenvalue α (emStepSize T N) lam N =
        (α ^ 2 / (lam * (2 - emStepSize T N * lam))) *
          (1 - (1 - emStepSize T N * lam) ^ (2 * N)) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN1)
    have hη_pos : 0 < emStepSize T N := div_pos hT hN_pos
    have hgt : T * lam / 2 < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
    have hηlam_lt2 : emStepSize T N * lam < 2 := by
      rw [emStepSize_def, div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
      linarith
    have hden_ne : 2 - emStepSize T N * lam ≠ 0 := by linarith
    have h1r2 : 1 - (1 - emStepSize T N * lam) ^ 2 =
        (emStepSize T N * lam) * (2 - emStepSize T N * lam) := by ring
    have h1r2_ne : 1 - (1 - emStepSize T N * lam) ^ 2 ≠ 0 := by
      rw [h1r2]
      exact mul_ne_zero (mul_ne_zero hη_pos.ne' hlam.ne') hden_ne
    have hmul := one_sub_sq_mul_emCovEigenvalue α (emStepSize T N) lam N
    have hdiv : emCovEigenvalue α (emStepSize T N) lam N =
        (α ^ 2 * emStepSize T N * (1 - (1 - emStepSize T N * lam) ^ (2 * N))) /
          (1 - (1 - emStepSize T N * lam) ^ 2) :=
      eq_div_of_mul_eq h1r2_ne (by linarith)
    rw [hdiv, h1r2]
    field_simp [hη_pos.ne', hlam.ne', hden_ne]
  have hη_lim : Tendsto (fun N : ℕ ↦ emStepSize T N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hfac1 : Tendsto (fun N : ℕ ↦ α ^ 2 / (lam * (2 - emStepSize T N * lam))) atTop
      (𝓝 (α ^ 2 / (2 * lam))) := by
    have hden : Tendsto (fun N : ℕ ↦ lam * (2 - emStepSize T N * lam)) atTop
        (𝓝 (lam * (2 - 0 * lam))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hη_lim.mul_const lam))
    have heq_lim : lam * (2 - 0 * lam) = 2 * lam := by ring
    rw [heq_lim] at hden
    exact tendsto_const_nhds.div hden (mul_ne_zero two_ne_zero hlam.ne')
  have hfac2 : Tendsto (fun N : ℕ ↦ 1 - (1 - emStepSize T N * lam) ^ (2 * N)) atTop
      (𝓝 (1 - Real.exp (-2 * lam * T))) :=
    tendsto_const_nhds.sub (tendsto_one_sub_mul_div_pow_two_mul_exp T lam)
  exact (hfac1.mul hfac2).congr' (hev.mono fun _ h ↦ h.symm)

/-- **Lemma 3**: for $T > 0$, as $N \to \infty$
with step size $\eta = T / N$, the residual covariance matrix $\bm{\Sigma}^{(N)}$ converges to
$\bm{U}\mathrm{diag}(\alpha^2 T, \theta_2, \dots, \theta_n)\bm{U}^\top$. -/
theorem tendsto_emResidualCov {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (α : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ emResidualCov (weightedLaplacian G μ) α (emStepSize T N) N)
      atTop
      (𝓝 (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (asympCovDiag G μ hμ_symm α T) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ)) := by
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hrew (N : ℕ) :
      emResidualCov (weightedLaplacian G μ) α (emStepSize T N) N =
        U * Matrix.diagonal (fun i ↦ emCovEigenvalue α (emStepSize T N) (lam i) N) * Uᵀ :=
    emResidualCov_eq_orth_mul_diagonal hG hμ_symm hμ_pos α (emStepSize T N) N
  have hdiag :
      Tendsto
        (fun N : ℕ ↦ Matrix.diagonal (fun i : Fin n ↦ emCovEigenvalue α (emStepSize T N) (lam i) N))
        atTop (𝓝 (Matrix.diagonal (asympCovDiag G μ hμ_symm α T))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      by_cases hi0 : i = 0
      · subst hi0
        have hlam0 : lam 0 = 0 :=
          weightedLapEigenvalues_zero G hμ_symm fun u v h ↦ (hμ_pos u v h).le
        rw [asympCovDiag_zero]
        have hev0 : ∀ᶠ N : ℕ in atTop,
            emCovEigenvalue α (emStepSize T N) (lam 0) N = α ^ 2 * T := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp hN).ne'
          rw [hlam0, emCovEigenvalue_zero, emStepSize_def]
          field_simp [hN_ne]
        exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
      · rw [asympCovDiag_of_ne_zero G μ hμ_symm α T hi0]
        exact tendsto_emCovEigenvalue_pos α hT
          (weightedLapEigenvalues_pos_of_ne_zero hG hμ_symm hμ_pos hi0)
    · simp [hij]
  simp_rw [hrew]
  exact (tendsto_const_nhds.mul hdiag).mul tendsto_const_nhds

end AsymptoticMoments

end Papers.arxiv_2303_17083

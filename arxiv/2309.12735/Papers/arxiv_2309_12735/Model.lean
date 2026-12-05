module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Multi-Dimensional Resource Demand State-Space Model and Kalman Belief Updates

Formalization of the discrete-time multi-dimensional blockchain resource demand and
price-sensitivity model, joint hidden state-space representation, Kalman filter belief
update equations, and quadratic control objective functions from Sections 2, 3, and
Appendix B of Crapis, Moallemi, and Wang (2023), *Optimal Dynamic Fees for Blockchain
Resources*.

## Main declarations

- `Papers.arxiv_2309_12735.matVec`, `Papers.arxiv_2309_12735.vecMat`,
  `Papers.arxiv_2309_12735.matVecLinearEquiv`: column-stacking matrix vectorization operator
  $\mathbf{vec}(B)$ and its inverse reshaping linear equivalence.
- `Papers.arxiv_2309_12735.meanRevertingStep`,
  `Papers.arxiv_2309_12735.meanRevertingTrajectory`,
  `Papers.arxiv_2309_12735.demandStep`, `Papers.arxiv_2309_12735.observedDemand`,
  `Papers.arxiv_2309_12735.sensitivityVecStep`, `Papers.arxiv_2309_12735.sensitivityStep`,
  `Papers.arxiv_2309_12735.detSensitivityStep`: mean-reverting dynamics for potential resource
  demand $d_k$, price-sensitivity matrix $B_k$, deterministic sensitivity trajectory, and
  realized block resource demand $y_k = d_k + B_k p_k + \epsilon_k^y$.
- `Papers.arxiv_2309_12735.HiddenIdx`, `Papers.arxiv_2309_12735.hiddenState`,
  `Papers.arxiv_2309_12735.hiddenDemand`, `Papers.arxiv_2309_12735.hiddenSensitivity`,
  `Papers.arxiv_2309_12735.jointTransitionMatrix`, `Papers.arxiv_2309_12735.jointMean`,
  `Papers.arxiv_2309_12735.priceObsMatrix`,
  `Papers.arxiv_2309_12735.hiddenState_step_eq_meanRevertingStep`,
  `Papers.arxiv_2309_12735.priceObsMatrix_mulVec_hiddenState`,
  `Papers.arxiv_2309_12735.observedDemand_eq_priceObsMatrix_mulVec`: stacked hidden state
  $x_k^\top = [d_k^\top\ \mathbf{vec}(B_k)^\top]$, block-diagonal transition matrix
  $A^x = \mathrm{diag}(A^d, A^B)$, and price-dependent observation matrix $C_k(p_k)$
  satisfying $C_k(p_k) x_k = d_k + B_k p_k$.
- `Papers.arxiv_2309_12735.kalmanPredMean`, `Papers.arxiv_2309_12735.kalmanPredCov`,
  `Papers.arxiv_2309_12735.kalmanObsPredMean`, `Papers.arxiv_2309_12735.kalmanObsPredCov`,
  `Papers.arxiv_2309_12735.kalmanPostMean`, `Papers.arxiv_2309_12735.kalmanPostCov`,
  `Papers.arxiv_2309_12735.kalmanPostMean_eq_add_gain_innovation`: predictive and posterior
  Kalman filter belief parameters $(a_k, S_k)$, $(f_k, F_k)$, and
  $(\hat{x}_k, \hat{\Sigma}_k)$ together with positivity, Joseph, and precision identities.
- `Papers.arxiv_2309_12735.vecNormSq`, `Papers.arxiv_2309_12735.targetStageLoss`,
  `Papers.arxiv_2309_12735.priceFluctStageLoss`, `Papers.arxiv_2309_12735.weightedStageLoss`,
  `Papers.arxiv_2309_12735.finiteHorizonTargetLoss`,
  `Papers.arxiv_2309_12735.finiteHorizonPriceFluctLoss`,
  `Papers.arxiv_2309_12735.finiteHorizonTotalCost`,
  `Papers.arxiv_2309_12735.finiteHorizonAvgCost`:
  single-block and finite-horizon target deviation and price fluctuation loss functionals.

## Source correspondence

- Section 2 (`model.tex`, ):
  - Eq. (1): `meanRevertingStep`, `meanRevertingTrajectory`,
    `demandStep`, `demandStep_sub_mean`.
  - Eq. (2): `observedDemand`, `vecMean_observedDemand_det`.
  - Eq. (3): `matVec`, `vecMat`, `matVecLinearEquiv`,
    `sensitivityVecStep`, `sensitivityStep`.
  - Objective functionals (`model.tex` lines 58–64): `vecNormSq`, `targetStageLoss`,
    `priceFluctStageLoss`, `weightedStageLoss`, `finiteHorizonTargetLoss`,
    `finiteHorizonPriceFluctLoss`, `finiteHorizonTotalCost`, `finiteHorizonAvgCost`.
- Section 3 (`optimal-policy.tex`, ):
  - Information structure and Eq. (4) (, lines 10–33): `HiddenIdx`,
    `hiddenState`, `hiddenDemand`, `hiddenSensitivity`, `jointTransitionMatrix`,
    `jointMean`, `hiddenState_step_eq_meanRevertingStep`, `priceObsMatrix`,
    `priceObsMatrix_mulVec_hiddenState`, `observedDemand_eq_priceObsMatrix_mulVec`.
  - Belief updates (lines 34–57): `kalmanPredMean`, `kalmanPredCov`, `kalmanObsPredMean`,
    `kalmanObsPredCov`, `kalmanPostMean`, `kalmanPostMean_eq_add_gain_innovation`,
    `kalmanPostCov`, `posSemidef_kalmanPostCov`, `kalmanPostCov_eq_joseph`,
    `kalmanPostCov_eq_inv_precision`.
  - Optimization problem Eq. (5) and Assumption 1: `weightedStageLoss_zero_lambda`,
    `finiteHorizonTotalCost_zero_lambda`, `finiteHorizonAvgCost_zero_lambda`.
  - Assumption 2 and Eq. (6): `detSensitivityStep`,
    `meanRevertingTrajectory_zero_noise_sub_mean`.
- Appendix B (`appendix-b-empirical-models.tex`, ): state-space
  summary of $(d_k, \mathbf{vec}(B_k), y_k, x_k, C_k)$.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix MeasureTheory ProbabilityTheory

/-! ### Column-Stacking Matrix Vectorization `\mathbf{vec}` -/

section MatrixVectorization
variable {ι : Type*}

/-- Column-stacking vectorization $\mathbf{vec}(B)$ of a square matrix
$B \in \mathbb{R}^{\iota \times \iota}$, indexed by pairs `(j, i) : ι × ι` where `j` is the
column index and `i` is the row index. -/
def matVec (B : Matrix ι ι ℝ) : ι × ι → ℝ :=
  fun p ↦ B p.2 p.1

/-- Definitional unfolding of `matVec B`. -/
lemma matVec_def (B : Matrix ι ι ℝ) : matVec B = fun p ↦ B p.2 p.1 := by rfl

/-- Evaluation of `matVec B` at a pair `p : ι × ι`. -/
@[simp, grind =] lemma matVec_apply (B : Matrix ι ι ℝ) (p : ι × ι) :
    matVec B p = B p.2 p.1 := by rfl

/-- Evaluation of `matVec B` at `(j, i)` (column `j`, row `i`). -/
lemma matVec_mk (B : Matrix ι ι ℝ) (j i : ι) :
    matVec B (j, i) = B i j := by rfl

/-- Inverse reshaping operator mapping a column-stacked vector
$v \in \mathbb{R}^{\iota \times \iota}$ back to the matrix with entry $(i, j)$ equal to
$v(j, i)$. -/
def vecMat (v : ι × ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ v (j, i)

/-- Definitional unfolding of `vecMat v`. -/
lemma vecMat_def (v : ι × ι → ℝ) : vecMat v = fun i j ↦ v (j, i) := by rfl

/-- Entry `(i, j)` of `vecMat v`. -/
@[simp, grind =] lemma vecMat_apply (v : ι × ι → ℝ) (i j : ι) :
    vecMat v i j = v (j, i) := by rfl

/-- Left inverse identity `vecMat (matVec B) = B`. -/
@[simp] lemma vecMat_matVec (B : Matrix ι ι ℝ) : vecMat (matVec B) = B := by rfl

/-- Right inverse identity `matVec (vecMat v) = v`. -/
@[simp] lemma matVec_vecMat (v : ι × ι → ℝ) : matVec (vecMat v) = v := by rfl

/-- Vectorization of the zero matrix is the zero vector. -/
@[simp] lemma matVec_zero : matVec (0 : Matrix ι ι ℝ) = 0 := by rfl

/-- Additivity of `matVec`. -/
@[simp] lemma matVec_add (B₁ B₂ : Matrix ι ι ℝ) :
    matVec (B₁ + B₂) = matVec B₁ + matVec B₂ := by rfl

/-- Subtraction linearity of `matVec`. -/
@[simp] lemma matVec_sub (B₁ B₂ : Matrix ι ι ℝ) :
    matVec (B₁ - B₂) = matVec B₁ - matVec B₂ := by rfl

/-- Scalar-multiplication homogeneity of `matVec`. -/
@[simp] lemma matVec_smul (c : ℝ) (B : Matrix ι ι ℝ) :
    matVec (c • B) = c • matVec B := by rfl

/-- Linear equivalence
$\mathbf{vec} : \mathbb{R}^{\iota \times \iota} \simeq_{\mathbb{R}}
  (\iota \times \iota \to \mathbb{R})$
between square matrices and column-stacked vectors. -/
def matVecLinearEquiv (ι : Type*) : Matrix ι ι ℝ ≃ₗ[ℝ] (ι × ι → ℝ) where
  toFun := matVec
  invFun := vecMat
  left_inv := vecMat_matVec
  right_inv := matVec_vecMat
  map_add' := matVec_add
  map_smul' := matVec_smul

/-- Forward evaluation of `matVecLinearEquiv`. -/
@[simp] lemma matVecLinearEquiv_apply (B : Matrix ι ι ℝ) :
    matVecLinearEquiv ι B = matVec B := by rfl

/-- Inverse evaluation of `matVecLinearEquiv`. -/
@[simp] lemma matVecLinearEquiv_symm_apply (v : ι × ι → ℝ) :
    (matVecLinearEquiv ι).symm v = vecMat v := by rfl

end MatrixVectorization

/-! ### Mean-Reverting Demand and Price-Sensitivity Dynamics -/

section MeanRevertingDynamics
variable {κ ι : Type*}

/-- One-step first-order vector autoregressive mean-reverting transition
$x_{k+1} = (I - A)\mu + A x_k + \epsilon_k$. -/
def meanRevertingStep [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x ε : κ → ℝ) : κ → ℝ :=
  (1 - A) *ᵥ μ + A *ᵥ x + ε

/-- Definitional unfolding of `meanRevertingStep A μ x ε`. -/
lemma meanRevertingStep_def [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x ε : κ → ℝ) :
    meanRevertingStep A μ x ε = (1 - A) *ᵥ μ + A *ᵥ x + ε := by rfl

/-- Coordinate `i` of `meanRevertingStep A μ x ε`. -/
@[simp, grind =] lemma meanRevertingStep_apply [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x ε : κ → ℝ) (i : κ) :
    meanRevertingStep A μ x ε i = ((1 - A) *ᵥ μ) i + (A *ᵥ x) i + ε i := by rfl

/-- Centered deviation form $x_{k+1} - \mu = A(x_k - \mu) + \epsilon_k$ of `meanRevertingStep`. -/
theorem meanRevertingStep_sub_mean [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x ε : κ → ℝ) :
    meanRevertingStep A μ x ε - μ = A *ᵥ (x - μ) + ε := by
  rw [meanRevertingStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
  abel

/-- At the long-term mean $x = \mu$ with zero shock $\epsilon = 0$, `meanRevertingStep`
fixes $\mu$. -/
@[simp] theorem meanRevertingStep_self_zero [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ : κ → ℝ) :
    meanRevertingStep A μ μ 0 = μ := by
  rw [meanRevertingStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel, add_zero]

/-- Discrete-time trajectory $x_k$ generated by iterating `meanRevertingStep A μ` from initial
state $x_0$ under shock sequence $\epsilon_k$. -/
def meanRevertingTrajectory [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x₀ : κ → ℝ) (ε : ℕ → κ → ℝ) : ℕ → κ → ℝ
  | 0 => x₀
  | k + 1 => meanRevertingStep A μ (meanRevertingTrajectory A μ x₀ ε k) (ε k)

/-- Definitional recursor form of `meanRevertingTrajectory`. -/
lemma meanRevertingTrajectory_def [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x₀ : κ → ℝ) (ε : ℕ → κ → ℝ) :
    meanRevertingTrajectory A μ x₀ ε =
      Nat.rec x₀ fun k xk ↦ meanRevertingStep A μ xk (ε k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [meanRevertingTrajectory, ih]

/-- Initial value `meanRevertingTrajectory A μ x₀ ε 0 = x₀`. -/
@[simp, grind =] lemma meanRevertingTrajectory_zero [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x₀ : κ → ℝ) (ε : ℕ → κ → ℝ) :
    meanRevertingTrajectory A μ x₀ ε 0 = x₀ := by rfl

/-- One-step recursion for `meanRevertingTrajectory A μ x₀ ε (k + 1)`. -/
@[simp, grind =] lemma meanRevertingTrajectory_succ [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x₀ : κ → ℝ) (ε : ℕ → κ → ℝ) (k : ℕ) :
    meanRevertingTrajectory A μ x₀ ε (k + 1) =
      meanRevertingStep A μ (meanRevertingTrajectory A μ x₀ ε k) (ε k) := by rfl

/-- Closed-form centered deviation $x_k - \mu = (A^k)(x_0 - \mu)$ of a deterministic
(zero-noise) mean-reverting trajectory. -/
theorem meanRevertingTrajectory_zero_noise_sub_mean [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (μ x₀ : κ → ℝ) (k : ℕ) :
    meanRevertingTrajectory A μ x₀ (fun _ ↦ 0) k - μ = (A ^ k) *ᵥ (x₀ - μ) := by
  induction k with
  | zero => simp [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [meanRevertingTrajectory_succ, meanRevertingStep_sub_mean, add_zero, ih,
      pow_succ', Matrix.mulVec_mulVec]

/-- Potential resource demand dynamics (Section 2, Eq. (1), ):
$d_{k+1} = (I - A^d)\mu^d + A^d d_k + \epsilon_k^d$. -/
def demandStep [Fintype ι] [DecidableEq ι]
    (Ad : Matrix ι ι ℝ) (μd dk εd : ι → ℝ) : ι → ℝ :=
  meanRevertingStep Ad μd dk εd

/-- Definitional unfolding of `demandStep Ad μd dk εd`. -/
lemma demandStep_def [Fintype ι] [DecidableEq ι]
    (Ad : Matrix ι ι ℝ) (μd dk εd : ι → ℝ) :
    demandStep Ad μd dk εd = meanRevertingStep Ad μd dk εd := by rfl

/-- Coordinate `i` of `demandStep Ad μd dk εd`. -/
@[simp, grind =] lemma demandStep_apply [Fintype ι] [DecidableEq ι]
    (Ad : Matrix ι ι ℝ) (μd dk εd : ι → ℝ) (i : ι) :
    demandStep Ad μd dk εd i = ((1 - Ad) *ᵥ μd) i + (Ad *ᵥ dk) i + εd i := by rfl

/-- Centered deviation form $d_{k+1} - \mu^d = A^d(d_k - \mu^d) + \epsilon_k^d$. -/
theorem demandStep_sub_mean [Fintype ι] [DecidableEq ι]
    (Ad : Matrix ι ι ℝ) (μd dk εd : ι → ℝ) :
    demandStep Ad μd dk εd - μd = Ad *ᵥ (dk - μd) + εd :=
  meanRevertingStep_sub_mean Ad μd dk εd

/-- Observed aggregate block resource demand (Section 2, Eq. (2), ):
$y_k = d_k + B_k p_k + \epsilon_k^y$. -/
def observedDemand [Fintype ι]
    (dk : ι → ℝ) (Bk : Matrix ι ι ℝ) (pk εy : ι → ℝ) : ι → ℝ :=
  dk + Bk *ᵥ pk + εy

/-- Definitional unfolding of `observedDemand dk Bk pk εy`. -/
lemma observedDemand_def [Fintype ι]
    (dk : ι → ℝ) (Bk : Matrix ι ι ℝ) (pk εy : ι → ℝ) :
    observedDemand dk Bk pk εy = dk + Bk *ᵥ pk + εy := by rfl

/-- Coordinate `i` of `observedDemand dk Bk pk εy`. -/
@[simp, grind =] lemma observedDemand_apply [Fintype ι]
    (dk : ι → ℝ) (Bk : Matrix ι ι ℝ) (pk εy : ι → ℝ) (i : ι) :
    observedDemand dk Bk pk εy i = dk i + (Bk *ᵥ pk) i + εy i := by rfl

/-- For deterministic sensitivity matrix $B$ and price vector $p$ and zero-mean observation
noise $\mathbb{E}[\epsilon^y] = 0$, the expected observed demand is
$\mathbb{E}[y] = \mathbb{E}[d] + B p$. -/
theorem vecMean_observedDemand_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {d εy : Ω → ι → ℝ}
    (B : Matrix ι ι ℝ) (p : ι → ℝ)
    (hd : ∀ i, Integrable (fun ω ↦ d ω i) P)
    (hε : ∀ i, Integrable (fun ω ↦ εy ω i) P)
    (hε0 : vecMean P εy = 0) :
    vecMean P (fun ω ↦ observedDemand (d ω) B p (εy ω)) = vecMean P d + B *ᵥ p := by
  have hBp : ∀ i, Integrable (fun _ : Ω ↦ (B *ᵥ p) i) P := fun _ ↦ integrable_const _
  have hdB : ∀ i, Integrable (fun ω ↦ (d ω + B *ᵥ p) i) P := fun i ↦ (hd i).add (hBp i)
  calc
    vecMean P (fun ω ↦ observedDemand (d ω) B p (εy ω)) =
        vecMean P (fun ω ↦ d ω + B *ᵥ p) + vecMean P εy :=
      vecMean_add hdB hε
    _ = vecMean P d + vecMean P (fun _ ↦ B *ᵥ p) + 0 := by
      rw [vecMean_add hd hBp, hε0]
    _ = vecMean P d + B *ᵥ p := by
      rw [vecMean_const, add_zero]

/-- Vectorized price-sensitivity transition (Section 2, Eq. (3), ):
$\mathbf{vec}(B_{k+1}) = (I - A^B)\mu^B + A^B \mathbf{vec}(B_k) + \epsilon_k^B$. -/
def sensitivityVecStep [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) : ι × ι → ℝ :=
  meanRevertingStep AB μB (matVec Bk) εB

/-- Definitional unfolding of `sensitivityVecStep AB μB Bk εB`. -/
lemma sensitivityVecStep_def [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) :
    sensitivityVecStep AB μB Bk εB = meanRevertingStep AB μB (matVec Bk) εB := by rfl

/-- Coordinate `p` of `sensitivityVecStep AB μB Bk εB`. -/
@[simp, grind =] lemma sensitivityVecStep_apply [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) (p : ι × ι) :
    sensitivityVecStep AB μB Bk εB p =
      ((1 - AB) *ᵥ μB) p + (AB *ᵥ matVec Bk) p + εB p := by rfl

/-- Matrix-valued price-sensitivity transition $B_{k+1}$ obtained by reshaping
`sensitivityVecStep AB μB Bk εB` via `vecMat`. -/
def sensitivityStep [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) : Matrix ι ι ℝ :=
  vecMat (sensitivityVecStep AB μB Bk εB)

/-- Definitional unfolding of `sensitivityStep AB μB Bk εB`. -/
lemma sensitivityStep_def [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) :
    sensitivityStep AB μB Bk εB = vecMat (sensitivityVecStep AB μB Bk εB) := by rfl

/-- Entry `(i, j)` of `sensitivityStep AB μB Bk εB`. -/
@[simp, grind =] lemma sensitivityStep_apply [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) (i j : ι) :
    sensitivityStep AB μB Bk εB i j = sensitivityVecStep AB μB Bk εB (j, i) := by rfl

/-- Column-stacking vectorization of `sensitivityStep` recovers `sensitivityVecStep`. -/
@[simp] theorem matVec_sensitivityStep [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) (εB : ι × ι → ℝ) :
    matVec (sensitivityStep AB μB Bk εB) = sensitivityVecStep AB μB Bk εB :=
  matVec_vecMat _

/-- Deterministic price-sensitivity step under Assumption 2 (Section 3.2, Eq. (6),
): $\mathbf{vec}(B_{k+1}) = (I - A^B)\mu^B + A^B \mathbf{vec}(B_k)$. -/
def detSensitivityStep [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ)
    (Bk : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  sensitivityStep AB μB Bk 0

/-- Definitional unfolding of `detSensitivityStep AB μB Bk`. -/
lemma detSensitivityStep_def [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bk : Matrix ι ι ℝ) :
    detSensitivityStep AB μB Bk = sensitivityStep AB μB Bk 0 := by rfl

/-- Entry `(i, j)` of `detSensitivityStep AB μB Bk`. -/
@[simp, grind =] lemma detSensitivityStep_apply [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bk : Matrix ι ι ℝ) (i j : ι) :
    detSensitivityStep AB μB Bk i j = sensitivityVecStep AB μB Bk 0 (j, i) := by rfl

/-- Vectorization of `detSensitivityStep` equals the noise-free mean-reverting step. -/
@[simp] theorem matVec_detSensitivityStep [Fintype ι] [DecidableEq ι]
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bk : Matrix ι ι ℝ) :
    matVec (detSensitivityStep AB μB Bk) = meanRevertingStep AB μB (matVec Bk) 0 := by rfl

end MeanRevertingDynamics

/-! ### Joint Hidden State and Observation Matrix -/

section JointHiddenStateSpace
variable {ι : Type*}

/-- Index type `ι ⊕ (ι × ι)` for the stacked hidden state
$x_k^\top = [d_k^\top\ \mathbf{vec}(B_k)^\top] \in \mathbb{R}^{n + n^2}$. -/
abbrev HiddenIdx (ι : Type*) : Type _ := ι ⊕ (ι × ι)

/-- Stacked hidden state vector $x_k = [d_k;\ \mathbf{vec}(B_k)]$ on `HiddenIdx ι`
(`optimal-policy.tex` line 12). -/
def hiddenState (d : ι → ℝ) (B : Matrix ι ι ℝ) : HiddenIdx ι → ℝ :=
  Sum.elim d (matVec B)

/-- Definitional unfolding of `hiddenState d B`. -/
lemma hiddenState_def (d : ι → ℝ) (B : Matrix ι ι ℝ) :
    hiddenState d B = Sum.elim d (matVec B) := by rfl

/-- Demand component `hiddenState d B (Sum.inl i) = d i`. -/
@[simp, grind =] lemma hiddenState_inl (d : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι) :
    hiddenState d B (Sum.inl i) = d i := by rfl

/-- Price-sensitivity component `hiddenState d B (Sum.inr p) = B p.2 p.1`. -/
@[simp, grind =] lemma hiddenState_inr (d : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι × ι) :
    hiddenState d B (Sum.inr p) = B p.2 p.1 := by rfl

/-- Extraction of the resource demand vector $d_k \in \mathbb{R}^\iota$ from a joint hidden
state $x_k$. -/
def hiddenDemand (x : HiddenIdx ι → ℝ) : ι → ℝ :=
  fun i ↦ x (Sum.inl i)

/-- Definitional unfolding of `hiddenDemand x`. -/
lemma hiddenDemand_def (x : HiddenIdx ι → ℝ) :
    hiddenDemand x = fun i ↦ x (Sum.inl i) := by rfl

/-- Coordinate `i` of `hiddenDemand x`. -/
@[simp, grind =] lemma hiddenDemand_apply (x : HiddenIdx ι → ℝ) (i : ι) :
    hiddenDemand x i = x (Sum.inl i) := by rfl

/-- Extraction of the price-sensitivity matrix $B_k \in \mathbb{R}^{\iota \times \iota}$ from
a joint hidden state $x_k$. -/
def hiddenSensitivity (x : HiddenIdx ι → ℝ) : Matrix ι ι ℝ :=
  vecMat (fun p ↦ x (Sum.inr p))

/-- Definitional unfolding of `hiddenSensitivity x`. -/
lemma hiddenSensitivity_def (x : HiddenIdx ι → ℝ) :
    hiddenSensitivity x = vecMat (fun p ↦ x (Sum.inr p)) := by rfl

/-- Entry `(i, j)` of `hiddenSensitivity x`. -/
@[simp, grind =] lemma hiddenSensitivity_apply (x : HiddenIdx ι → ℝ) (i j : ι) :
    hiddenSensitivity x i j = x (Sum.inr (j, i)) := by rfl

/-- Extracting the demand component from `hiddenState d B` returns `d`. -/
@[simp] lemma hiddenDemand_hiddenState (d : ι → ℝ) (B : Matrix ι ι ℝ) :
    hiddenDemand (hiddenState d B) = d := by rfl

/-- Extracting the price-sensitivity matrix from `hiddenState d B` returns `B`. -/
@[simp] lemma hiddenSensitivity_hiddenState (d : ι → ℝ) (B : Matrix ι ι ℝ) :
    hiddenSensitivity (hiddenState d B) = B := by rfl

/-- Reassembling `hiddenDemand x` and `hiddenSensitivity x` via `hiddenState` recovers `x`. -/
@[simp] lemma hiddenState_hiddenDemand_hiddenSensitivity (x : HiddenIdx ι → ℝ) :
    hiddenState (hiddenDemand x) (hiddenSensitivity x) = x := by
  ext (i | p) <;> rfl

/-- Block-diagonal joint transition matrix $A^x = \mathrm{diag}(A^d, A^B)$ governing the
hidden state $x_k$ (`optimal-policy.tex` lines 14–16). -/
def jointTransitionMatrix (Ad : Matrix ι ι ℝ) (AB : Matrix (ι × ι) (ι × ι) ℝ) :
    Matrix (HiddenIdx ι) (HiddenIdx ι) ℝ :=
  Matrix.fromBlocks Ad 0 0 AB

/-- Definitional unfolding of `jointTransitionMatrix Ad AB`. -/
lemma jointTransitionMatrix_def (Ad : Matrix ι ι ℝ) (AB : Matrix (ι × ι) (ι × ι) ℝ) :
    jointTransitionMatrix Ad AB = Matrix.fromBlocks Ad 0 0 AB := by rfl

/-- Stacked long-term mean vector $\mu^x = [\mu^d;\ \mu^B]$ for the joint hidden state. -/
def jointMean (μd : ι → ℝ) (μB : ι × ι → ℝ) : HiddenIdx ι → ℝ :=
  Sum.elim μd μB

/-- Definitional unfolding of `jointMean μd μB`. -/
lemma jointMean_def (μd : ι → ℝ) (μB : ι × ι → ℝ) :
    jointMean μd μB = Sum.elim μd μB := by rfl

/-- Demand component of `jointMean μd μB`. -/
@[simp, grind =] lemma jointMean_inl (μd : ι → ℝ) (μB : ι × ι → ℝ) (i : ι) :
    jointMean μd μB (Sum.inl i) = μd i := by rfl

/-- Sensitivity component of `jointMean μd μB`. -/
@[simp, grind =] lemma jointMean_inr (μd : ι → ℝ) (μB : ι × ι → ℝ) (p : ι × ι) :
    jointMean μd μB (Sum.inr p) = μB p := by rfl

/-- The separate mean-reverting evolutions of $(d_k, B_k)$ under Eqs. (1) and (3) are
equivalent to a single mean-reverting transition of the stacked hidden state
$x_{k+1} = (I - A^x)\mu^x + A^x x_k + \epsilon_k^x$ (`optimal-policy.tex` lines 14–16). -/
theorem hiddenState_step_eq_meanRevertingStep [Fintype ι] [DecidableEq ι]
    (Ad : Matrix ι ι ℝ) (μd dk εd : ι → ℝ)
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB εB : ι × ι → ℝ) (Bk : Matrix ι ι ℝ) :
    hiddenState (demandStep Ad μd dk εd) (sensitivityStep AB μB Bk εB) =
      meanRevertingStep (jointTransitionMatrix Ad AB) (jointMean μd μB)
        (hiddenState dk Bk) (Sum.elim εd εB) := by
  have h1 : (1 : Matrix (HiddenIdx ι) (HiddenIdx ι) ℝ) - jointTransitionMatrix Ad AB =
      Matrix.fromBlocks (1 - Ad) 0 0 (1 - AB) := by
    ext (i | p) (j | q) <;> simp [jointTransitionMatrix_def, Matrix.one_apply]
  rw [meanRevertingStep_def, h1, hiddenState_def, jointMean_def,
    Matrix.fromBlocks_mulVec, jointTransitionMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | p) <;>
    simp [hiddenState_def, demandStep_def, sensitivityStep_def, sensitivityVecStep_def,
      meanRevertingStep_def]

/-- Price-dependent observation matrix
$C_k(p_k) \in \mathbb{R}^{\iota \times (\iota \oplus (\iota \times \iota))}$
mapping the stacked hidden state $x_k = [d_k;\ \mathbf{vec}(B_k)]$ to the linear demand
prediction $d_k + B_k p_k$ (`optimal-policy.tex` lines 31–33). -/
def priceObsMatrix [DecidableEq ι] (p : ι → ℝ) : Matrix ι (HiddenIdx ι) ℝ :=
  fun i idx ↦
    match idx with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr q => if i = q.2 then p q.1 else 0

/-- Definitional unfolding of `priceObsMatrix p`. -/
lemma priceObsMatrix_def [DecidableEq ι] (p : ι → ℝ) :
    priceObsMatrix p = fun i idx ↦
      match idx with
      | Sum.inl i' => if i = i' then 1 else 0
      | Sum.inr q => if i = q.2 then p q.1 else 0 := by rfl

/-- Demand-block entry `(i, Sum.inl i')` of `priceObsMatrix p`. -/
@[simp, grind =] lemma priceObsMatrix_inl [DecidableEq ι] (p : ι → ℝ) (i i' : ι) :
    priceObsMatrix p i (Sum.inl i') = if i = i' then 1 else 0 := by rfl

/-- Sensitivity-block entry `(i, Sum.inr q)` of `priceObsMatrix p`. -/
@[simp, grind =] lemma priceObsMatrix_inr [DecidableEq ι] (p : ι → ℝ) (i : ι) (q : ι × ι) :
    priceObsMatrix p i (Sum.inr q) = if i = q.2 then p q.1 else 0 := by rfl

/-- Fundamental observation matrix identity $C_k(p) x_k = d + B p$ for
$x_k = [d;\ \mathbf{vec}(B)]$ (`optimal-policy.tex` lines 31–33). -/
theorem priceObsMatrix_mulVec_hiddenState [Fintype ι] [DecidableEq ι]
    (p d : ι → ℝ) (B : Matrix ι ι ℝ) :
    priceObsMatrix p *ᵥ hiddenState d B = d + B *ᵥ p := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, priceObsMatrix_inl,
    hiddenState_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, priceObsMatrix_inr, hiddenState_inr, Pi.add_apply]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Observed block demand written in state-space observation form
$y_k = C_k(p_k) x_k + \epsilon_k^y$ (`optimal-policy.tex` Eq. (4) and line 32). -/
theorem observedDemand_eq_priceObsMatrix_mulVec [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (B : Matrix ι ι ℝ) (p εy : ι → ℝ) :
    observedDemand d B p εy = priceObsMatrix p *ᵥ hiddenState d B + εy := by
  rw [observedDemand_def, priceObsMatrix_mulVec_hiddenState]

end JointHiddenStateSpace

/-! ### Kalman Filter Belief Updates -/

section KalmanBeliefUpdates
variable {ι κ : Type*}

/-- Prior predictive state mean
$a_k = \mathbb{E}[x_k \mid I_{k-1}] = (I - A^x)\mu^x + A^x \hat{x}_{k-1}$
(`optimal-policy.tex` line 39). -/
def kalmanPredMean [Fintype κ] [DecidableEq κ]
    (Ax : Matrix κ κ ℝ) (μx xHat : κ → ℝ) : κ → ℝ :=
  (1 - Ax) *ᵥ μx + Ax *ᵥ xHat

/-- Definitional unfolding of `kalmanPredMean Ax μx xHat`. -/
lemma kalmanPredMean_def [Fintype κ] [DecidableEq κ]
    (Ax : Matrix κ κ ℝ) (μx xHat : κ → ℝ) :
    kalmanPredMean Ax μx xHat = (1 - Ax) *ᵥ μx + Ax *ᵥ xHat := by rfl

/-- Coordinate `i` of `kalmanPredMean Ax μx xHat`. -/
@[simp, grind =] lemma kalmanPredMean_apply [Fintype κ] [DecidableEq κ]
    (Ax : Matrix κ κ ℝ) (μx xHat : κ → ℝ) (i : κ) :
    kalmanPredMean Ax μx xHat i = ((1 - Ax) *ᵥ μx) i + (Ax *ᵥ xHat) i := by rfl

/-- `kalmanPredMean` coincides with a noise-free `meanRevertingStep`. -/
theorem kalmanPredMean_eq_meanRevertingStep_zero [Fintype κ] [DecidableEq κ]
    (Ax : Matrix κ κ ℝ) (μx xHat : κ → ℝ) :
    kalmanPredMean Ax μx xHat = meanRevertingStep Ax μx xHat 0 := by
  rw [kalmanPredMean_def, meanRevertingStep_def, add_zero]

/-- Prior predictive state covariance
$S_k = \mathrm{Var}(x_k \mid I_{k-1}) = A^x \hat{\Sigma}_{k-1} (A^x)^\top + W^x$
(`optimal-policy.tex` line 40). -/
def kalmanPredCov [Fintype κ] (Ax Wx SigmaHat : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  Ax * SigmaHat * Axᵀ + Wx

/-- Definitional unfolding of `kalmanPredCov Ax Wx SigmaHat`. -/
lemma kalmanPredCov_def [Fintype κ] (Ax Wx SigmaHat : Matrix κ κ ℝ) :
    kalmanPredCov Ax Wx SigmaHat = Ax * SigmaHat * Axᵀ + Wx := by rfl

/-- Entry `(i, j)` of `kalmanPredCov Ax Wx SigmaHat`. -/
@[simp, grind =] lemma kalmanPredCov_apply [Fintype κ]
    (Ax Wx SigmaHat : Matrix κ κ ℝ) (i j : κ) :
    kalmanPredCov Ax Wx SigmaHat i j = (Ax * SigmaHat * Axᵀ + Wx) i j := by rfl

/-- Compatibility of `kalmanPredCov` with `kalmanTimeUpdateCov` for unit shock-input matrix. -/
theorem kalmanPredCov_eq_kalmanTimeUpdateCov [Fintype κ] [DecidableEq κ]
    (Ax Wx SigmaHat : Matrix κ κ ℝ) :
    kalmanPredCov Ax Wx SigmaHat = kalmanTimeUpdateCov Ax 1 Wx SigmaHat := by
  rw [kalmanPredCov_def, kalmanTimeUpdateCov_def, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]

/-- Positive semidefiniteness of `kalmanPredCov` when $\hat{\Sigma}_{k-1} \succeq 0$ and
$W^x \succeq 0$. -/
theorem posSemidef_kalmanPredCov [Fintype κ] (Ax : Matrix κ κ ℝ)
    {Wx SigmaHat : Matrix κ κ ℝ} (hSigma : SigmaHat.PosSemidef) (hW : Wx.PosSemidef) :
    (kalmanPredCov Ax Wx SigmaHat).PosSemidef :=
  (hSigma.mul_mul_conjTranspose_same Ax).add hW

/-- Predictive observation mean $f_k = \mathbb{E}[y_k \mid I_{k-1}] = C_k a_k$
(`optimal-policy.tex` line 45). -/
def kalmanObsPredMean [Fintype κ] (Ck : Matrix ι κ ℝ) (ak : κ → ℝ) : ι → ℝ :=
  Ck *ᵥ ak

/-- Definitional unfolding of `kalmanObsPredMean Ck ak`. -/
lemma kalmanObsPredMean_def [Fintype κ] (Ck : Matrix ι κ ℝ) (ak : κ → ℝ) :
    kalmanObsPredMean Ck ak = Ck *ᵥ ak := by rfl

/-- Coordinate `i` of `kalmanObsPredMean Ck ak`. -/
@[simp, grind =] lemma kalmanObsPredMean_apply [Fintype κ]
    (Ck : Matrix ι κ ℝ) (ak : κ → ℝ) (i : ι) :
    kalmanObsPredMean Ck ak i = (Ck *ᵥ ak) i := by rfl

/-- Predictive observation covariance
$F_k = \mathrm{Var}(y_k \mid I_{k-1}) = C_k S_k C_k^\top + W^y$
(`optimal-policy.tex` line 47). -/
def kalmanObsPredCov [Fintype κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  kalmanInnovCov Ck Wy Sk

/-- Definitional unfolding of `kalmanObsPredCov Ck Wy Sk`. -/
lemma kalmanObsPredCov_def [Fintype κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ) :
    kalmanObsPredCov Ck Wy Sk = kalmanInnovCov Ck Wy Sk := by rfl

/-- Entry `(i, j)` of `kalmanObsPredCov Ck Wy Sk`. -/
@[simp, grind =] lemma kalmanObsPredCov_apply [Fintype κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ) (i j : ι) :
    kalmanObsPredCov Ck Wy Sk i j = (Ck * Sk * Ckᵀ + Wy) i j := by rfl

/-- Positive definiteness of `kalmanObsPredCov` when $S_k \succeq 0$ and $W^y \succ 0$. -/
theorem posDef_kalmanObsPredCov [Fintype κ] [Finite ι]
    (Ck : Matrix ι κ ℝ) {Wy : Matrix ι ι ℝ} {Sk : Matrix κ κ ℝ}
    (hS : Sk.PosSemidef) (hW : Wy.PosDef) :
    (kalmanObsPredCov Ck Wy Sk).PosDef :=
  posDef_kalmanInnovCov Ck hS hW

/-- Posterior state mean
$\hat{x}_k = \mathbb{E}[x_k \mid I_k] = (I - K_k C_k) a_k + K_k y_k$
where $K_k = S_k C_k^\top (C_k S_k C_k^\top + W^y)^{-1}$ is the Kalman filter gain
(`optimal-policy.tex` lines 53, 57). -/
noncomputable def kalmanPostMean [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ)
    (ak : κ → ℝ) (yk : ι → ℝ) : κ → ℝ :=
  (1 - kalmanFilterGain Ck Wy Sk * Ck) *ᵥ ak + kalmanFilterGain Ck Wy Sk *ᵥ yk

/-- Definitional unfolding of `kalmanPostMean Ck Wy Sk ak yk`. -/
lemma kalmanPostMean_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ)
    (ak : κ → ℝ) (yk : ι → ℝ) :
    kalmanPostMean Ck Wy Sk ak yk =
      (1 - kalmanFilterGain Ck Wy Sk * Ck) *ᵥ ak + kalmanFilterGain Ck Wy Sk *ᵥ yk := by rfl

/-- Coordinate `i` of `kalmanPostMean Ck Wy Sk ak yk`. -/
@[simp, grind =] lemma kalmanPostMean_apply [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ)
    (ak : κ → ℝ) (yk : ι → ℝ) (i : κ) :
    kalmanPostMean Ck Wy Sk ak yk i =
      ((1 - kalmanFilterGain Ck Wy Sk * Ck) *ᵥ ak) i +
        (kalmanFilterGain Ck Wy Sk *ᵥ yk) i := by rfl

/-- Innovation representation of the posterior mean:
$(I - K_k C_k) a_k + K_k y_k = a_k + K_k(y_k - C_k a_k)$. -/
theorem kalmanPostMean_eq_add_gain_innovation [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ)
    (ak : κ → ℝ) (yk : ι → ℝ) :
    kalmanPostMean Ck Wy Sk ak yk =
      ak + kalmanFilterGain Ck Wy Sk *ᵥ (yk - Ck *ᵥ ak) := by
  rw [kalmanPostMean_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub]
  abel

/-- Posterior state covariance
$\hat{\Sigma}_k = \mathrm{Var}(x_k \mid I_k) = (I - K_k C_k) S_k$
(`optimal-policy.tex` line 54). -/
noncomputable def kalmanPostCov [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  kalmanMeasUpdateCov Ck Wy Sk

/-- Definitional unfolding of `kalmanPostCov Ck Wy Sk`. -/
lemma kalmanPostCov_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ) :
    kalmanPostCov Ck Wy Sk = kalmanMeasUpdateCov Ck Wy Sk := by rfl

/-- Entry `(i, j)` of `kalmanPostCov Ck Wy Sk`. -/
@[simp, grind =] lemma kalmanPostCov_apply [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) (Wy : Matrix ι ι ℝ) (Sk : Matrix κ κ ℝ) (i j : κ) :
    kalmanPostCov Ck Wy Sk i j =
      (((1 : Matrix κ κ ℝ) - kalmanFilterGain Ck Wy Sk * Ck) * Sk) i j := by rfl

/-- Positive semidefiniteness of the posterior covariance $\hat{\Sigma}_k$ when
$S_k \succeq 0$ and $W^y \succ 0$. -/
theorem posSemidef_kalmanPostCov [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) {Wy : Matrix ι ι ℝ} {Sk : Matrix κ κ ℝ}
    (hS : Sk.PosSemidef) (hW : Wy.PosDef) :
    (kalmanPostCov Ck Wy Sk).PosSemidef :=
  posSemidef_kalmanMeasUpdateCov Ck hS hW

/-- Joseph stabilized form of the posterior covariance $\hat{\Sigma}_k$. -/
theorem kalmanPostCov_eq_joseph [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) {Wy : Matrix ι ι ℝ} {Sk : Matrix κ κ ℝ}
    (hS : Sk.PosSemidef) (hW : Wy.PosDef) :
    kalmanPostCov Ck Wy Sk =
      (1 - kalmanFilterGain Ck Wy Sk * Ck) * Sk * (1 - kalmanFilterGain Ck Wy Sk * Ck)ᵀ +
        kalmanFilterGain Ck Wy Sk * Wy * (kalmanFilterGain Ck Wy Sk)ᵀ :=
  kalmanMeasUpdateCov_eq_joseph Ck hS hW

/-- Sherman–Morrison–Woodbury precision identity
$\hat{\Sigma}_k = (S_k^{-1} + C_k^\top (W^y)^{-1} C_k)^{-1}$ for $S_k, W^y \succ 0$. -/
theorem kalmanPostCov_eq_inv_precision [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ck : Matrix ι κ ℝ) {Wy : Matrix ι ι ℝ} {Sk : Matrix κ κ ℝ}
    (hS : Sk.PosDef) (hW : Wy.PosDef) :
    kalmanPostCov Ck Wy Sk = (Sk⁻¹ + Ckᵀ * Wy⁻¹ * Ck)⁻¹ :=
  kalmanMeasUpdateCov_eq_inv_precision Ck hS hW

end KalmanBeliefUpdates

/-! ### Control Objective Functions -/

section ControlObjective
variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean $\ell_2$ norm $\|v\|_2^2 = v \cdot v = \sum_i v_i^2$ of a resource
vector $v \in \mathbb{R}^\iota$. -/
def vecNormSq (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ v

/-- Definitional unfolding of `vecNormSq v`. -/
lemma vecNormSq_def (v : ι → ℝ) : vecNormSq v = v ⬝ᵥ v := by rfl

/-- Sum-of-squares expansion of `vecNormSq v`. -/
@[simp, grind =] lemma vecNormSq_apply (v : ι → ℝ) :
    vecNormSq v = ∑ i : ι, v i * v i := by rfl

/-- Nonnegativity $\|v\|_2^2 \ge 0$ of `vecNormSq`. -/
theorem vecNormSq_nonneg (v : ι → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Definite vanishing $\|v\|_2^2 = 0 \iff v = 0$. -/
theorem vecNormSq_eq_zero_iff (v : ι → ℝ) :
    vecNormSq v = 0 ↔ v = 0 :=
  dotProduct_self_eq_zero

/-- Even symmetry $\|-v\|_2^2 = \|v\|_2^2$ of `vecNormSq`. -/
theorem vecNormSq_neg (v : ι → ℝ) :
    vecNormSq (-v) = vecNormSq v := by
  simp

/-- Symmetry $\|u - v\|_2^2 = \|v - u\|_2^2$ of `vecNormSq`. -/
theorem vecNormSq_sub_comm (u v : ι → ℝ) :
    vecNormSq (u - v) = vecNormSq (v - u) := by
  rw [← neg_sub v u, vecNormSq_neg]

/-- Compatibility of `vecNormSq v` with the squared `WithLp 2` Euclidean norm
$\|\mathrm{toLp}_2(v)\|^2$. -/
theorem vecNormSq_eq_norm_toLp_sq (v : ι → ℝ) :
    vecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [vecNormSq_apply, sq]

/-- Single-block target deviation quadratic loss $\|y_k - t\|_2^2$
(`model.tex` line 59). -/
def targetStageLoss (yk t : ι → ℝ) : ℝ :=
  vecNormSq (yk - t)

/-- Definitional unfolding of `targetStageLoss yk t`. -/
lemma targetStageLoss_def (yk t : ι → ℝ) :
    targetStageLoss yk t = vecNormSq (yk - t) := by rfl

/-- Sum-of-squares formula for `targetStageLoss yk t`. -/
@[simp, grind =] lemma targetStageLoss_apply (yk t : ι → ℝ) :
    targetStageLoss yk t = ∑ i : ι, (yk i - t i) * (yk i - t i) := by rfl

/-- Nonnegativity of `targetStageLoss yk t`. -/
theorem targetStageLoss_nonneg (yk t : ι → ℝ) : 0 ≤ targetStageLoss yk t :=
  vecNormSq_nonneg (yk - t)

/-- `targetStageLoss yk t` vanishes if and only if $y_k = t$. -/
theorem targetStageLoss_eq_zero_iff (yk t : ι → ℝ) :
    targetStageLoss yk t = 0 ↔ yk = t := by
  rw [targetStageLoss_def, vecNormSq_eq_zero_iff, sub_eq_zero]

/-- Single-block price fluctuation quadratic loss $\|p_k - p_{k-1}\|_2^2$
(`model.tex` line 61). -/
def priceFluctStageLoss (pk pPrev : ι → ℝ) : ℝ :=
  vecNormSq (pk - pPrev)

/-- Definitional unfolding of `priceFluctStageLoss pk pPrev`. -/
lemma priceFluctStageLoss_def (pk pPrev : ι → ℝ) :
    priceFluctStageLoss pk pPrev = vecNormSq (pk - pPrev) := by rfl

/-- Sum-of-squares formula for `priceFluctStageLoss pk pPrev`. -/
@[simp, grind =] lemma priceFluctStageLoss_apply (pk pPrev : ι → ℝ) :
    priceFluctStageLoss pk pPrev = ∑ i : ι, (pk i - pPrev i) * (pk i - pPrev i) := by rfl

/-- Nonnegativity of `priceFluctStageLoss pk pPrev`. -/
theorem priceFluctStageLoss_nonneg (pk pPrev : ι → ℝ) :
    0 ≤ priceFluctStageLoss pk pPrev :=
  vecNormSq_nonneg (pk - pPrev)

/-- `priceFluctStageLoss pk pPrev` vanishes if and only if $p_k = p_{k-1}$. -/
theorem priceFluctStageLoss_eq_zero_iff (pk pPrev : ι → ℝ) :
    priceFluctStageLoss pk pPrev = 0 ↔ pk = pPrev := by
  rw [priceFluctStageLoss_def, vecNormSq_eq_zero_iff, sub_eq_zero]

/-- Single-block weighted stage loss $\|y_k - t\|_2^2 + \lambda \|p_k - p_{k-1}\|_2^2$
(`model.tex` line 63, `optimal-policy.tex` Eq. (5)). -/
def weightedStageLoss (lam : ℝ) (t yk pk pPrev : ι → ℝ) : ℝ :=
  targetStageLoss yk t + lam * priceFluctStageLoss pk pPrev

/-- Definitional unfolding of `weightedStageLoss lam t yk pk pPrev`. -/
lemma weightedStageLoss_def (lam : ℝ) (t yk pk pPrev : ι → ℝ) :
    weightedStageLoss lam t yk pk pPrev =
      targetStageLoss yk t + lam * priceFluctStageLoss pk pPrev := by rfl

/-- Evaluation of `weightedStageLoss lam t yk pk pPrev`. -/
@[simp, grind =] lemma weightedStageLoss_apply (lam : ℝ) (t yk pk pPrev : ι → ℝ) :
    weightedStageLoss lam t yk pk pPrev =
      (∑ i : ι, (yk i - t i) * (yk i - t i)) +
        lam * ∑ i : ι, (pk i - pPrev i) * (pk i - pPrev i) := by rfl

/-- Nonnegativity of `weightedStageLoss` when $\lambda \ge 0$. -/
theorem weightedStageLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (t yk pk pPrev : ι → ℝ) :
    0 ≤ weightedStageLoss lam t yk pk pPrev :=
  add_nonneg (targetStageLoss_nonneg yk t)
    (mul_nonneg hlam (priceFluctStageLoss_nonneg pk pPrev))

/-- Under Assumption 1 ($\lambda = 0$, ), `weightedStageLoss`
reduces to `targetStageLoss`. -/
theorem weightedStageLoss_zero_lambda (t yk pk pPrev : ι → ℝ) :
    weightedStageLoss 0 t yk pk pPrev = targetStageLoss yk t := by
  rw [weightedStageLoss_def, zero_mul, add_zero]

/-- Cumulative $K$-horizon target deviation loss $\sum_{k=1}^K \|y_k - t\|_2^2$
(`model.tex` line 59). -/
def finiteHorizonTargetLoss (t : ι → ℝ) (y : ℕ → ι → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, targetStageLoss (y (k + 1)) t

/-- Definitional unfolding of `finiteHorizonTargetLoss t y K`. -/
lemma finiteHorizonTargetLoss_def (t : ι → ℝ) (y : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonTargetLoss t y K =
      ∑ k ∈ Finset.range K, targetStageLoss (y (k + 1)) t := by rfl

/-- Zero-horizon cumulative target loss vanishes. -/
@[simp] lemma finiteHorizonTargetLoss_zero (t : ι → ℝ) (y : ℕ → ι → ℝ) :
    finiteHorizonTargetLoss t y 0 = 0 := by
  simp [finiteHorizonTargetLoss_def]

/-- One-step horizon extension for `finiteHorizonTargetLoss`. -/
lemma finiteHorizonTargetLoss_succ (t : ι → ℝ) (y : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonTargetLoss t y (K + 1) =
      finiteHorizonTargetLoss t y K + targetStageLoss (y (K + 1)) t :=
  Finset.sum_range_succ _ K

/-- Cumulative $K$-horizon price fluctuation loss $\sum_{k=1}^K \|p_k - p_{k-1}\|_2^2$
(`model.tex` line 61). -/
def finiteHorizonPriceFluctLoss (p : ℕ → ι → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, priceFluctStageLoss (p (k + 1)) (p k)

/-- Definitional unfolding of `finiteHorizonPriceFluctLoss p K`. -/
lemma finiteHorizonPriceFluctLoss_def (p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonPriceFluctLoss p K =
      ∑ k ∈ Finset.range K, priceFluctStageLoss (p (k + 1)) (p k) := by rfl

/-- Zero-horizon cumulative price fluctuation loss vanishes. -/
@[simp] lemma finiteHorizonPriceFluctLoss_zero (p : ℕ → ι → ℝ) :
    finiteHorizonPriceFluctLoss p 0 = 0 := by
  simp [finiteHorizonPriceFluctLoss_def]

/-- One-step horizon extension for `finiteHorizonPriceFluctLoss`. -/
lemma finiteHorizonPriceFluctLoss_succ (p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonPriceFluctLoss p (K + 1) =
      finiteHorizonPriceFluctLoss p K + priceFluctStageLoss (p (K + 1)) (p K) :=
  Finset.sum_range_succ _ K

/-- Cumulative $K$-horizon weighted total cost
$\sum_{k=1}^K (\|y_k - t\|_2^2 + \lambda \|p_k - p_{k-1}\|_2^2)$
(`model.tex` line 63, `optimal-policy.tex` Eq. (5)). -/
def finiteHorizonTotalCost (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, weightedStageLoss lam t (y (k + 1)) (p (k + 1)) (p k)

/-- Definitional unfolding of `finiteHorizonTotalCost lam t y p K`. -/
lemma finiteHorizonTotalCost_def (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonTotalCost lam t y p K =
      ∑ k ∈ Finset.range K, weightedStageLoss lam t (y (k + 1)) (p (k + 1)) (p k) := by rfl

/-- Zero-horizon cumulative total cost vanishes. -/
@[simp] lemma finiteHorizonTotalCost_zero (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) :
    finiteHorizonTotalCost lam t y p 0 = 0 := by
  simp [finiteHorizonTotalCost_def]

/-- One-step horizon extension for `finiteHorizonTotalCost`. -/
lemma finiteHorizonTotalCost_succ (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonTotalCost lam t y p (K + 1) =
      finiteHorizonTotalCost lam t y p K +
        weightedStageLoss lam t (y (K + 1)) (p (K + 1)) (p K) :=
  Finset.sum_range_succ _ K

/-- Decomposition of `finiteHorizonTotalCost` into target deviation loss plus $\lambda$
times price fluctuation loss. -/
theorem finiteHorizonTotalCost_eq_add (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonTotalCost lam t y p K =
      finiteHorizonTargetLoss t y K + lam * finiteHorizonPriceFluctLoss p K := by
  simp only [finiteHorizonTotalCost_def, weightedStageLoss_def, finiteHorizonTargetLoss_def,
    finiteHorizonPriceFluctLoss_def, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Under Assumption 1 ($\lambda = 0$), `finiteHorizonTotalCost` equals
`finiteHorizonTargetLoss`. -/
@[simp] theorem finiteHorizonTotalCost_zero_lambda (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonTotalCost 0 t y p K = finiteHorizonTargetLoss t y K := by
  rw [finiteHorizonTotalCost_eq_add, zero_mul, add_zero]

/-- Nonnegativity of `finiteHorizonTotalCost` when $\lambda \ge 0$. -/
theorem finiteHorizonTotalCost_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    0 ≤ finiteHorizonTotalCost lam t y p K :=
  Finset.sum_nonneg fun k _ ↦
    weightedStageLoss_nonneg hlam t (y (k + 1)) (p (k + 1)) (p k)

/-- Finite-horizon average cost
$\frac{1}{K} \sum_{k=1}^K (\|y_k - t\|_2^2 + \lambda \|p_k - p_{k-1}\|_2^2)$
(`model.tex` line 63, `optimal-policy.tex` Eq. (5)). -/
noncomputable def finiteHorizonAvgCost
    (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * finiteHorizonTotalCost lam t y p K

/-- Definitional unfolding of `finiteHorizonAvgCost lam t y p K`. -/
lemma finiteHorizonAvgCost_def (lam : ℝ) (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonAvgCost lam t y p K =
      (K : ℝ)⁻¹ * finiteHorizonTotalCost lam t y p K := by rfl

/-- Under Assumption 1 ($\lambda = 0$), `finiteHorizonAvgCost` reduces to the average target
deviation loss $\frac{1}{K} \sum_{k=1}^K \|y_k - t\|_2^2$. -/
@[simp] theorem finiteHorizonAvgCost_zero_lambda (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    finiteHorizonAvgCost 0 t y p K = (K : ℝ)⁻¹ * finiteHorizonTargetLoss t y K := by
  rw [finiteHorizonAvgCost_def, finiteHorizonTotalCost_zero_lambda]

/-- Nonnegativity of `finiteHorizonAvgCost` when $\lambda \ge 0$. -/
theorem finiteHorizonAvgCost_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ι → ℝ) (y p : ℕ → ι → ℝ) (K : ℕ) :
    0 ≤ finiteHorizonAvgCost lam t y p K :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (finiteHorizonTotalCost_nonneg hlam t y p K)

end ControlObjective

end Papers.arxiv_2309_12735

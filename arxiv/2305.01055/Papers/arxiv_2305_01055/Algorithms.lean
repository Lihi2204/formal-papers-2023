module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01055.Defs

/-!
# Sample Estimators, Meta-ISAD, and Adaptive Penalty Oracles

This module formalizes the cumulative and batch matrix sample estimators, polynomial sampling
schedules, Iterative Sampling Alternating Directions (`Meta-ISAD`) iteration, Adaptive Penalty
Oracle (`APO`) specification, and bounded-Hessian and general-case `ISAD` / `APO` implementations
from `arXiv:2305.01055v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01055».sampleMeanMatrix`, `Papers.«arxiv-2305.01055».batchMeanMatrix`,
  `Papers.«arxiv-2305.01055».sampleMeanMatrix_succ`:
  cumulative sample mean $\bar{M}^t$, batch mean $\hat{M}^{t+1}$, and recursive update identity.
- `Papers.«arxiv-2305.01055».samplingSchedule`:
  sub-Gaussian ($\lceil a t^{1+\epsilon}\rceil$) and general ($\lceil a t^{2+\epsilon}\rceil$)
  sample schedules.
- `Papers.«arxiv-2305.01055».xSubproblemObj`,
  `Papers.«arxiv-2305.01055».augLagrangianSmoothPart_sub_add_bregman_eq_xSubproblemObj_sub`:
  Bregman-regularized $x$-subproblem objective $g^{t+1}$ and exact Augmented Lagrangian identity.
- `Papers.«arxiv-2305.01055».IsMetaISADStep`, `Papers.«arxiv-2305.01055».IsMetaISADRun`,
  `Papers.«arxiv-2305.01055».IsAdaptivePenaltySeq`,
  `Papers.«arxiv-2305.01055».IsAdaptivePenaltySeq.mono_index`:
  pathwise `Meta-ISAD` execution and `APO` stability/decrease requirements.
- `Papers.«arxiv-2305.01055».boundedHessianPhi`, `Papers.«arxiv-2305.01055».apoBounded`,
  `Papers.«arxiv-2305.01055».IsBoundedHessianISADRun`,
  `Papers.«arxiv-2305.01055».generalAPO`, `Papers.«arxiv-2305.01055».IsGeneralISADRun`:
  bounded-Hessian and general-case `ISAD` algorithms and adaptive penalty oracles.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`):
- `\label{alg:1}` and `\eqref{g_function_defin}`: `sampleMeanMatrix`, `sampleMeanMatrix_succ`,
  `xSubproblemObj`, `IsMetaISADStep`, `IsMetaISADRun`.
- `\label{adaptive_penalty_oracle_requirements_defin}` and Remark: `IsAdaptivePenaltySeq`,
  `IsAdaptivePenaltySeq.mono_index`.
- `\label{definition:2}`: `samplingSchedule`.
- `\eqref{eq:phi_defin_bounded_hessian}`, `\label{alg_beta_oracle_simplified}`: `boundedHessianPhi`,
  `apoBounded`, `IsBoundedHessianISADRun`.
- `\label{general_beta_oracle}`: `generalAPO`, `IsGeneralISADRun`,
  `IsGeneralISADRun.isMetaISADRun`.

See `README.md#formalization-notes` and `Papers/arxiv-2305.01055/Counterexamples.lean` for
discrepancy notes and counterexamples.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

/-- Cumulative sample-average matrix $\bar{M}^t = \frac{1}{\theta_t} \sum_{k=1}^{\theta_t} M^k$
from 1-indexed matrix samples $M^1, M^2, \dots$. -/
def sampleMeanMatrix {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : ℕ → ℕ) (t : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ((θ t : ℝ)⁻¹) • ∑ k ∈ Finset.Icc 1 (θ t), M k

theorem sampleMeanMatrix_def {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : ℕ → ℕ) (t : ℕ) :
    sampleMeanMatrix M θ t = ((θ t : ℝ)⁻¹) • ∑ k ∈ Finset.Icc 1 (θ t), M k := by rfl

/-- Round-$t{+}1$ batch-average matrix $\hat{M}^{t+1} = \frac{1}{\theta_{t+1} - \theta_t}
\sum_{k = \theta_t + 1}^{\theta_{t+1}} M^k$. -/
def batchMeanMatrix {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : ℕ → ℕ) (t : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (((θ (t + 1) - θ t : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc (θ t + 1) (θ (t + 1)), M k

theorem batchMeanMatrix_def {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : ℕ → ℕ) (t : ℕ) :
    batchMeanMatrix M θ t =
      (((θ (t + 1) - θ t : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc (θ t + 1) (θ (t + 1)), M k := by rfl

/-- Exact online averaging identity in line 3 of `Meta-ISAD`:
$\bar{M}^{t+1} = \frac{\theta_t}{\theta_{t+1}} \bar{M}^t + \frac{1}{\theta_{t+1}}
\sum_{k = \theta_t + 1}^{\theta_{t+1}} M^k$ whenever $\theta_t \le \theta_{t+1}$ and
$0 < \theta_{t+1}$. -/
theorem sampleMeanMatrix_succ {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ) {θ : ℕ → ℕ} {t : ℕ}
    (hle : θ t ≤ θ (t + 1)) (hpos : 0 < θ (t + 1)) :
    sampleMeanMatrix M θ (t + 1) =
      ((θ t : ℝ) / (θ (t + 1) : ℝ)) • sampleMeanMatrix M θ t +
        ((θ (t + 1) : ℝ)⁻¹) • ∑ k ∈ Finset.Icc (θ t + 1) (θ (t + 1)), M k := by
  have hunion : Finset.Icc 1 (θ (t + 1)) =
      Finset.Icc 1 (θ t) ∪ Finset.Icc (θ t + 1) (θ (t + 1)) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (θ t)) (Finset.Icc (θ t + 1) (θ (t + 1))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [sampleMeanMatrix_def, sampleMeanMatrix_def, hunion, Finset.sum_union hdisj, smul_add]
  congr 1
  by_cases h0 : θ t = 0
  · simp [h0]
  · have htpos : (θ t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have ht1pos : (θ (t + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [smul_smul]
    congr 1
    field_simp [htpos, ht1pos]

/-- Sampling schedule `\label{definition:2}` (with optional positive scale factor $a > 0$,
defaulting to $a = 1$): $\theta_0 = 0$, $\theta_t = \lceil a t^{1+\epsilon}\rceil_+$ in the
sub-Gaussian regime (`subGaussian = true`), and $\theta_t = \lceil a t^{2+\epsilon}\rceil_+$ in the
general bounded-variance regime (`subGaussian = false`). -/
def samplingSchedule (subGaussian : Bool) (ε : ℝ) (a : ℝ := 1) (t : ℕ) : ℕ :=
  if t = 0 then 0
  else Nat.ceil (a * (t : ℝ) ^ (if subGaussian then 1 + ε else 2 + ε))

theorem samplingSchedule_def (subGaussian : Bool) (ε : ℝ) (a : ℝ) (t : ℕ) :
    samplingSchedule subGaussian ε a t =
      if t = 0 then 0
      else Nat.ceil (a * (t : ℝ) ^ (if subGaussian then 1 + ε else 2 + ε)) := by rfl

@[simp]
theorem samplingSchedule_zero (subGaussian : Bool) (ε : ℝ) (a : ℝ) :
    samplingSchedule subGaussian ε a 0 = 0 := by rfl

/-- Primal $x$-update objective $g^{t+1}(x) = h(x) - \langle z_t, \bar{M}^{t+1} x \rangle +
\frac{\beta_t}{2}\|\bar{M}^{t+1} x - y_{t+1}\|^2 + D_\phi(x, x_t)$ from `\eqref{g_function_defin}`.
-/
def xSubproblemObj {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n))
    (βCurr : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h x - ⟪zCurr, MBarNext.toEuclideanLin x⟫_ℝ +
    (βCurr / 2) * ‖MBarNext.toEuclideanLin x - yNext‖ ^ 2 + bregmanDivergence φ x xCurr

theorem xSubproblemObj_def {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n))
    (βCurr : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr x =
      h x - ⟪zCurr, MBarNext.toEuclideanLin x⟫_ℝ +
        (βCurr / 2) * ‖MBarNext.toEuclideanLin x - yNext‖ ^ 2 +
        bregmanDivergence φ x xCurr := by rfl

/-- Difference identity relating $g^{t+1}$ to the Augmented Lagrangian smooth part:
$(\mathcal{L}_\beta(x_1, y, z; A) - \mathcal{L}_\beta(x_2, y, z; A)) + (D_\phi(x_1, x_0) -
D_\phi(x_2, x_0)) = g^{t+1}(x_1) - g^{t+1}(x_2)$. -/
theorem augLagrangianSmoothPart_sub_add_bregman_eq_xSubproblemObj_sub {n : ℕ}
    (h φ : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y z x₀ x₁ x₂ : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    (augLagrangianSmoothPart h β A x₁ y z - augLagrangianSmoothPart h β A x₂ y z) +
        (bregmanDivergence φ x₁ x₀ - bregmanDivergence φ x₂ x₀) =
      xSubproblemObj h φ A y z x₀ β x₁ - xSubproblemObj h φ A y z x₀ β x₂ := by
  simp only [augLagrangianSmoothPart_def, xSubproblemObj_def, inner_sub_right]
  ring

/-- Single-iteration transition predicate of `Meta-ISAD` (`\label{alg:1}`) at step $t \ge 0$ with
current matrix estimator $\bar{M}^{t+1}$ and penalty $\beta_t > 0$. -/
def IsMetaISADStep {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (βCurr : ℝ)
    (xCurr xNext yNext zCurr zNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < βCurr ∧
    P yNext ≠ ⊤ ∧
    IsMinOn (fun y ↦ P y +
      ((⟪zCurr, y⟫_ℝ + (βCurr / 2) * ‖MBarNext.toEuclideanLin xCurr - y‖ ^ 2 : ℝ) : EReal))
      Set.univ yNext ∧
    xNext ∈ criticalSetReal (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr) ∧
    zNext = zCurr - βCurr • (MBarNext.toEuclideanLin xNext - yNext)

theorem isMetaISADStep_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (βCurr : ℝ)
    (xCurr xNext yNext zCurr zNext : EuclideanSpace ℝ (Fin n)) :
    IsMetaISADStep h P φ MBarNext βCurr xCurr xNext yNext zCurr zNext =
      (0 < βCurr ∧
        P yNext ≠ ⊤ ∧
        IsMinOn (fun y ↦ P y +
          ((⟪zCurr, y⟫_ℝ + (βCurr / 2) * ‖MBarNext.toEuclideanLin xCurr - y‖ ^ 2 : ℝ) : EReal))
          Set.univ yNext ∧
        xNext ∈ criticalSetReal (xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr) ∧
        zNext = zCurr - βCurr • (MBarNext.toEuclideanLin xNext - yNext)) := by rfl

/-- Full pathwise execution predicate of `Meta-ISAD` (`\label{alg:1}`) for sample-average sequence
$\{\bar{M}^t\}_{t \ge 1}$. -/
def IsMetaISADRun {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℕ, IsMetaISADStep h P φ (MBar (t + 1)) (β t)
    (x t) (x (t + 1)) (y (t + 1)) (z t) (z (t + 1))

theorem isMetaISADRun_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsMetaISADRun h P φ MBar β x y z =
      (∀ t : ℕ, IsMetaISADStep h P φ (MBar (t + 1)) (β t)
        (x t) (x (t + 1)) (y (t + 1)) (z t) (z (t + 1))) := by rfl

/-- Adaptive Penalty Oracle (`APO`) requirements
(`\label{adaptive_penalty_oracle_requirements_defin}`, pathwise at $\omega$, with repaired squared
empirical Lipschitz constants): there exist $K_{\mathrm{stable}} > 0$ and $\rho > 0$ such that for
all $k > K_{\mathrm{stable}}$, $\beta_k = \beta_{K_{\mathrm{stable}}}$,
$g^{k+1}(x_{k+1}) - g^{k+1}(x_k) \le -\frac{\rho}{2}\|x_{k+1} - x_k\|^2$, and
$\rho > \frac{8}{\beta_k \sigma}\left(L^e_{\nabla h + \nabla \phi}(\{x_t\})^2 +
L^e_{\nabla \phi}(\{x_t\})^2\right)$. -/
def IsAdaptivePenaltySeq {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ K_stable > (0 : ℕ), ∃ ρ > (0 : ℝ),
    (∀ k > K_stable, β k = β K_stable) ∧
    (∀ k > K_stable,
      xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
        xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
        -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2) ∧
    (∀ k > K_stable,
      (8 / (β k * σ)) *
        (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 +
          empiricalLipschitz (gradient φ) x ^ 2) < ρ)

theorem isAdaptivePenaltySeq_def {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsAdaptivePenaltySeq h φ σ MBar β x y z =
      (∃ K_stable > (0 : ℕ), ∃ ρ > (0 : ℝ),
        (∀ k > K_stable, β k = β K_stable) ∧
        (∀ k > K_stable,
          xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
            xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
            -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2) ∧
        (∀ k > K_stable,
          (8 / (β k * σ)) *
            (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 +
              empiricalLipschitz (gradient φ) x ^ 2) < ρ)) := by rfl

@[simp, grind =]
theorem isAdaptivePenaltySeq_iff {n : ℕ} {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsAdaptivePenaltySeq h φ σ MBar β x y z ↔
      ∃ K_stable > (0 : ℕ), ∃ ρ > (0 : ℝ),
        (∀ k > K_stable, β k = β K_stable) ∧
        (∀ k > K_stable,
          xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
            xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
            -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2) ∧
        (∀ k > K_stable,
          (8 / (β k * σ)) *
            (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 +
              empiricalLipschitz (gradient φ) x ^ 2) < ρ) := by rfl

/-- Remark following `\label{adaptive_penalty_oracle_requirements_defin}` (L936–938): the threshold
$K_{\mathrm{stable}}$ need not be the exact index of the last $\beta$-update; any larger threshold
$K' \ge K_{\mathrm{stable}}$ also witnesses the APO stability and decrease conditions. -/
theorem IsAdaptivePenaltySeq.mono_index {n : ℕ} {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} {K_stable K' : ℕ} {ρ : ℝ}
    (hK : 0 < K_stable) (hle : K_stable ≤ K')
    (hstab : ∀ k > K_stable, β k = β K_stable)
    (hdec : ∀ k > K_stable,
      xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
        xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
        -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2)
    (hρ : ∀ k > K_stable,
      (8 / (β k * σ)) *
        (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 +
          empiricalLipschitz (gradient φ) x ^ 2) < ρ) :
    0 < K' ∧ (∀ k > K', β k = β K') ∧
      (∀ k > K',
        xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
          xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
          -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2) ∧
      (∀ k > K',
        (8 / (β k * σ)) *
          (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 +
            empiricalLipschitz (gradient φ) x ^ 2) < ρ) := by
  refine ⟨lt_of_lt_of_le hK hle, ?_, fun k hk ↦ hdec k (lt_of_le_of_lt hle hk),
    fun k hk ↦ hρ k (lt_of_le_of_lt hle hk)⟩
  intro k hk
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hstab k hk
  · rw [hstab k (lt_of_le_of_lt hle hk), hstab K' hlt]

/-- Bounded-Hessian proximal generator $\phi(x) = \frac{\gamma}{2}\|x\|^2 - h(x)$ from
`\eqref{eq:phi_defin_bounded_hessian}`. -/
def boundedHessianPhi {n : ℕ} (γ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (γ / 2) * ‖x‖ ^ 2 - h x

theorem boundedHessianPhi_def {n : ℕ} (γ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    boundedHessianPhi γ h = fun x ↦ (γ / 2) * ‖x‖ ^ 2 - h x := by rfl

@[simp, grind =]
theorem boundedHessianPhi_apply {n : ℕ} (γ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundedHessianPhi γ h x = (γ / 2) * ‖x‖ ^ 2 - h x := by rfl

/-- Bounded-Hessian Adaptive Penalty Oracle $\mathrm{APO}_{\mathrm{B}}$
(`\label{alg_beta_oracle_simplified}`, with repaired $40\gamma^2$ bound matching
$L^e_{\nabla h + \nabla \phi}^2 + L^e_{\nabla \phi}^2 \le 5\gamma^2$). -/
def apoBounded {n : ℕ} [NeZero n] (β : ℝ) (MBar : Matrix (Fin n) (Fin n) ℝ)
    (γ ε : ℝ) : ℝ :=
  let σTilde := gramMinEig MBar
  if σTilde = 0 then β
  else if ((1 + 0.5 * ε) * (40 * γ ^ 2)) / (σTilde * β) < σTilde * β + γ ∧
      σTilde * β + γ < ((1 + 2 * ε) * (40 * γ ^ 2)) / (σTilde * β) then β
  else (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2)) / (2 * σTilde)

theorem apoBounded_def {n : ℕ} [NeZero n] (β : ℝ) (MBar : Matrix (Fin n) (Fin n) ℝ)
    (γ ε : ℝ) :
    apoBounded β MBar γ ε =
      (let σTilde := gramMinEig MBar
       if σTilde = 0 then β
       else if ((1 + 0.5 * ε) * (40 * γ ^ 2)) / (σTilde * β) < σTilde * β + γ ∧
           σTilde * β + γ < ((1 + 2 * ε) * (40 * γ ^ 2)) / (σTilde * β) then β
       else (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 160 * γ ^ 2)) / (2 * σTilde)) := by rfl

/-- Execution predicate of `ISAD - Bounded Hessian` (`\label{alg_bounded_hessian}`): implements
`Meta-ISAD` with $\phi(x) = \frac{\gamma}{2}\|x\|^2 - h(x)$, global $x$-minimization, and
$\beta_{t+1} = \mathrm{APO}_{\mathrm{B}}(\beta_t, \bar{M}^{t+1}, \gamma, \epsilon)$. -/
def IsBoundedHessianISADRun {n : ℕ} [NeZero n] (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (γ ε : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < β 0 ∧
    ∀ t : ℕ,
      P (y (t + 1)) ≠ ⊤ ∧
      IsMinOn (fun y' ↦ P y' +
        ((⟪z t, y'⟫_ℝ + (β t / 2) * ‖(MBar (t + 1)).toEuclideanLin (x t) - y'‖ ^ 2 : ℝ) : EReal))
        Set.univ (y (t + 1)) ∧
      IsMinOn (fun x' ↦ -⟪z t, (MBar (t + 1)).toEuclideanLin x'⟫_ℝ +
        (β t / 2) * ‖(MBar (t + 1)).toEuclideanLin x' - y (t + 1)‖ ^ 2 +
        (γ / 2) * ‖x' - x t‖ ^ 2 + ⟪gradient h (x t), x' - x t⟫_ℝ) Set.univ (x (t + 1)) ∧
      z (t + 1) = z t - β t • ((MBar (t + 1)).toEuclideanLin (x (t + 1)) - y (t + 1)) ∧
      β (t + 1) = apoBounded (β t) (MBar (t + 1)) γ ε

theorem isBoundedHessianISADRun_def {n : ℕ} [NeZero n] (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (γ ε : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsBoundedHessianISADRun h P γ ε MBar β x y z =
      (0 < β 0 ∧
        ∀ t : ℕ,
          P (y (t + 1)) ≠ ⊤ ∧
          IsMinOn (fun y' ↦ P y' +
            ((⟪z t, y'⟫_ℝ + (β t / 2) * ‖(MBar (t + 1)).toEuclideanLin (x t) - y'‖ ^ 2 : ℝ) :
              EReal)) Set.univ (y (t + 1)) ∧
          IsMinOn (fun x' ↦ -⟪z t, (MBar (t + 1)).toEuclideanLin x'⟫_ℝ +
            (β t / 2) * ‖(MBar (t + 1)).toEuclideanLin x' - y (t + 1)‖ ^ 2 +
            (γ / 2) * ‖x' - x t‖ ^ 2 + ⟪gradient h (x t), x' - x t⟫_ℝ) Set.univ (x (t + 1)) ∧
          z (t + 1) = z t - β t • ((MBar (t + 1)).toEuclideanLin (x (t + 1)) - y (t + 1)) ∧
          β (t + 1) = apoBounded (β t) (MBar (t + 1)) γ ε) := by rfl

/-- General Adaptive Penalty Oracle (`\label{general_beta_oracle}`), returning the updated triple
$(\beta_{t+1}, \zeta_{t+1}, \xi_{t+1})$ (guarded when $x_{t+1} = x_t$ so stationary steps preserve
$(\beta, \zeta_t, \xi_t)$ without dividing by zero). -/
def generalAPO {n : ℕ} [NeZero n] (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n))
    (β ζCurr ξCurr ε : ℝ) : ℝ × ℝ × ℝ :=
  if xNext = xCurr then
    (β, ζCurr, ξCurr)
  else
    let ζNext := max ζCurr
      (‖gradient h xNext + gradient φ xNext - gradient h xCurr - gradient φ xCurr‖ ^ 2 /
        ‖xNext - xCurr‖ ^ 2)
    let ξNext := max ξCurr (‖gradient φ xNext - gradient φ xCurr‖ ^ 2 / ‖xNext - xCurr‖ ^ 2)
    let σTilde := gramMinEig MBarNext
    if σTilde = 0 then
      (β, ζNext, ξNext)
    else
      let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr β
      let ρ_t := -(2 * (g xNext - g xCurr)) / ‖xNext - xCurr‖ ^ 2
      if (1 / 4 : ℝ) * ρ_t > (8 * (ζNext + ξNext + ε)) / (β * σTilde) then
        (β, ζNext, ξNext)
      else
        (2 * β, ζNext, ξNext)

theorem generalAPO_def {n : ℕ} [NeZero n] (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarNext : Matrix (Fin n) (Fin n) ℝ) (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n))
    (β ζCurr ξCurr ε : ℝ) :
    generalAPO h φ MBarNext yNext zCurr xCurr xNext β ζCurr ξCurr ε =
      (if xNext = xCurr then
        (β, ζCurr, ξCurr)
      else
        let ζNext := max ζCurr
          (‖gradient h xNext + gradient φ xNext - gradient h xCurr - gradient φ xCurr‖ ^ 2 /
            ‖xNext - xCurr‖ ^ 2)
        let ξNext := max ξCurr (‖gradient φ xNext - gradient φ xCurr‖ ^ 2 / ‖xNext - xCurr‖ ^ 2)
        let σTilde := gramMinEig MBarNext
        if σTilde = 0 then
          (β, ζNext, ξNext)
        else
          let g := xSubproblemObj h φ MBarNext yNext zCurr xCurr β
          let ρ_t := -(2 * (g xNext - g xCurr)) / ‖xNext - xCurr‖ ^ 2
          if (1 / 4 : ℝ) * ρ_t > (8 * (ζNext + ξNext + ε)) / (β * σTilde) then
            (β, ζNext, ξNext)
          else
            (2 * β, ζNext, ξNext)) := by rfl

/-- Execution predicate of `ISAD - General Case` (`\label{alg_general_case}`): implements
`Meta-ISAD` with $\zeta_0 = \xi_0 = 0$ and $(\beta_{t+1}, \zeta_{t+1}, \xi_{t+1}) =
\mathrm{generalAPO}(\dots)$. -/
def IsGeneralISADRun {n : ℕ} [NeZero n] (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β ζ ξ : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < β 0 ∧ ζ 0 = 0 ∧ ξ 0 = 0 ∧
    ∀ t : ℕ,
      IsMetaISADStep h P φ (MBar (t + 1)) (β t) (x t) (x (t + 1)) (y (t + 1)) (z t) (z (t + 1)) ∧
      (β (t + 1), ζ (t + 1), ξ (t + 1)) =
        generalAPO h φ (MBar (t + 1)) (y (t + 1)) (z t) (x t) (x (t + 1)) (β t) (ζ t) (ξ t) ε

theorem isGeneralISADRun_def {n : ℕ} [NeZero n] (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (β ζ ξ : ℕ → ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsGeneralISADRun h P φ ε MBar β ζ ξ x y z =
      (0 < β 0 ∧ ζ 0 = 0 ∧ ξ 0 = 0 ∧
        ∀ t : ℕ,
          IsMetaISADStep h P φ (MBar (t + 1)) (β t)
            (x t) (x (t + 1)) (y (t + 1)) (z t) (z (t + 1)) ∧
          (β (t + 1), ζ (t + 1), ξ (t + 1)) =
            generalAPO h φ (MBar (t + 1)) (y (t + 1)) (z t) (x t) (x (t + 1))
              (β t) (ζ t) (ξ t) ε) := by rfl

/-- Every `IsGeneralISADRun` trajectory is a valid `IsMetaISADRun` trajectory. -/
theorem IsGeneralISADRun.isMetaISADRun {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β ζ ξ : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hrun : IsGeneralISADRun h P φ ε MBar β ζ ξ x y z) :
    IsMetaISADRun h P φ MBar β x y z :=
  fun t ↦ (hrun.2.2.2 t).1

end Papers.arxiv_2305_01055

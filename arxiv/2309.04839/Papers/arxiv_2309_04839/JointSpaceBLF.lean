module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04839.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Adaptive BLF-Based Control for the Virtual Tracking Subsystem

Adaptive barrier Lyapunov function (BLF) controller design and forward-invariant tracking-error
bounds for the Euler-Lagrange virtual tracking subsystem (`arXiv:2309.04839v1`, Section III-A Task 1
and Section III-B):

1. **Constraint set and adaptive BLF controller (`errorConstraintBall`, `blfRegressor`,
   `blfDampingSum`, `adaptiveBlfGain`, `adaptiveBlfTorque`, `IsAdaptiveThetaLaw`, `trueTheta1`,
   `trueTheta2`, `candidateBlf`)**: open error constraint ball $\mathcal{Z}_L = \{e_q \in
   \mathbb{R}^n \mid \lVert e_q \rVert < L\}$, measured-velocity regressor $\varphi =
   (\lVert \hat{\omega} \rVert + D_1)^2$, adaptive feedback $\tau = -\lambda_2 e_q
   \mathcal{N}$, parameter adaptation laws for $\hat{\theta}_1, \hat{\theta}_2$, and logarithmic
   candidate BLF $V$.
2. **Comparison-lemma positivity and barrier estimates (`thetaHat_ge_exp_of_norm_lt`,
   `thetaHat_pos_of_norm_lt`, `sub_sq_div_add_le`, `mul_sub_half_diff_sq_le`,
   `log_div_sub_sq_le`, `norm_le_of_candidateBlf_le`)**: forward positivity of $\hat{\theta}_1,
   \hat{\theta}_2$, algebraic damping bounds, and the logarithmic barrier inequality.
3. **Closed-loop BLF dissipation and invariance (`hasDerivWithinAt_candidateBlf`,
   `hasDerivWithinAt_candidateBlf_le`, `theorem_blf_virtual_tracking`,
   `theorem_blf_virtual_tracking_of_eq_zero`)**: affine dissipation $\dot{V} \le -\kappa V + K$
   inside $\mathcal{Z}_L$ and a non-circular first-exit proof yielding $\lVert e_q(t) \rVert < L$
   for all $t \ge 0$ from $\lVert e_q(0) \rVert < L$ alone.

## Main declarations

* `Papers.arxiv_2309_04839.errorConstraintBall`
* `Papers.arxiv_2309_04839.blfRegressor`
* `Papers.arxiv_2309_04839.blfDampingSum`
* `Papers.arxiv_2309_04839.adaptiveBlfGain`
* `Papers.arxiv_2309_04839.adaptiveBlfTorque`
* `Papers.arxiv_2309_04839.IsAdaptiveThetaLaw`
* `Papers.arxiv_2309_04839.trueTheta1`
* `Papers.arxiv_2309_04839.trueTheta2`
* `Papers.arxiv_2309_04839.candidateBlf`
* `Papers.arxiv_2309_04839.thetaHat_ge_exp_of_norm_lt`
* `Papers.arxiv_2309_04839.thetaHat_pos_of_norm_lt`
* `Papers.arxiv_2309_04839.sub_sq_div_add_le`
* `Papers.arxiv_2309_04839.mul_sub_half_diff_sq_le`
* `Papers.arxiv_2309_04839.log_div_sub_sq_le`
* `Papers.arxiv_2309_04839.norm_le_of_candidateBlf_le`
* `Papers.arxiv_2309_04839.hasDerivWithinAt_candidateBlf`
* `Papers.arxiv_2309_04839.hasDerivWithinAt_candidateBlf_le`
* `Papers.arxiv_2309_04839.theorem_blf_virtual_tracking`
* `Papers.arxiv_2309_04839.theorem_blf_virtual_tracking_of_eq_zero`

## Source correspondence

* `main.tex` (`arXiv:2309.04839v1`):
  - Section III-A Task 1 (`\label{probblf}`, lines 356–362):
    `errorConstraintBall`.
  - Section III-B Controller (`\label{blfu}`, lines 389–405): `adaptiveBlfTorque`,
    `adaptiveBlfGain`, `IsAdaptiveThetaLaw`, `blfRegressor`, `blfDampingSum`.
  - Candidate BLF and unknown parameters (`\label{blf2}`, lines 411–416): `trueTheta1`,
    `trueTheta2`, `candidateBlf`.
  - Theorem 1 (`\label{theorem:blf}`, lines 389–462): `thetaHat_ge_exp_of_norm_lt`,
    `thetaHat_pos_of_norm_lt`, `sub_sq_div_add_le`, `mul_sub_half_diff_sq_le`,
    `log_div_sub_sq_le`, `hasDerivWithinAt_candidateBlf`, `hasDerivWithinAt_candidateBlf_le`,
    `theorem_blf_virtual_tracking`, `theorem_blf_virtual_tracking_of_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2309_04839

/-! ### Adaptive BLF Controller Definitions -/

/-- Open tracking-error constraint ball `𝒵_L = {e_q ∈ ℝⁿ | ‖e_q‖ < L}`. -/
noncomputable def errorConstraintBall (n : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 L

theorem errorConstraintBall_def (n : ℕ) (L : ℝ) :
    errorConstraintBall n L = Metric.ball 0 L := by rfl

@[simp, grind =]
theorem mem_errorConstraintBall_iff {n : ℕ} {L : ℝ} {eq : EuclideanSpace ℝ (Fin n)} :
    eq ∈ errorConstraintBall n L ↔ ‖eq‖ < L :=
  mem_ball_zero_iff

/-- Measured-velocity quadratic regressor `φ = (‖ω̂‖ + D₁)²`. -/
noncomputable def blfRegressor {n : ℕ} (ωHat : EuclideanSpace ℝ (Fin n)) (D₁ : ℝ) : ℝ :=
  (‖ωHat‖ + D₁) ^ 2

theorem blfRegressor_def {n : ℕ} (ωHat : EuclideanSpace ℝ (Fin n)) (D₁ : ℝ) :
    blfRegressor ωHat D₁ = (‖ωHat‖ + D₁) ^ 2 := by rfl

@[simp, grind =]
theorem blfRegressor_apply {n : ℕ} (ωHat : EuclideanSpace ℝ (Fin n)) (D₁ : ℝ) :
    blfRegressor ωHat D₁ = (‖ωHat‖ + D₁) ^ 2 := by rfl

/-- Nonnegativity of the measured-velocity regressor `blfRegressor ωHat D₁`. -/
theorem blfRegressor_nonneg {n : ℕ} (ωHat : EuclideanSpace ℝ (Fin n)) (D₁ : ℝ) :
    0 ≤ blfRegressor ωHat D₁ :=
  sq_nonneg _

/-- Damping regularization sum `Λ = ε + ε₁ + ε₂`. -/
def blfDampingSum (ε ε₁ ε₂ : ℝ) : ℝ :=
  ε + ε₁ + ε₂

theorem blfDampingSum_def (ε ε₁ ε₂ : ℝ) :
    blfDampingSum ε ε₁ ε₂ = ε + ε₁ + ε₂ := by rfl

@[simp, grind =]
theorem blfDampingSum_apply (ε ε₁ ε₂ : ℝ) :
    blfDampingSum ε ε₁ ε₂ = ε + ε₁ + ε₂ := by rfl

/-- Strict positivity of `blfDampingSum ε ε₁ ε₂` when `0 < ε, ε₁, ε₂`. -/
theorem blfDampingSum_pos {ε ε₁ ε₂ : ℝ} (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    0 < blfDampingSum ε ε₁ ε₂ := by
  rw [blfDampingSum_apply]
  linarith

/-- Adaptive BLF scalar gain multiplier `𝒩` combining base gain `k₁` with smooth regularized
rational damping terms. -/
noncomputable def adaptiveBlfGain {n : ℕ} (k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ)
    (eq ν : EuclideanSpace ℝ (Fin n)) : ℝ :=
  k₁ + (θHat₁ * φ) ^ 2 / (θHat₁ * φ * ‖eq‖ + ε₁) +
    θHat₂ ^ 2 / (θHat₂ * ‖eq‖ + ε₂) +
    ‖ν‖ ^ 2 / (‖eq‖ * ‖ν‖ + ε)

theorem adaptiveBlfGain_def {n : ℕ} (k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ)
    (eq ν : EuclideanSpace ℝ (Fin n)) :
    adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν =
      k₁ + (θHat₁ * φ) ^ 2 / (θHat₁ * φ * ‖eq‖ + ε₁) +
        θHat₂ ^ 2 / (θHat₂ * ‖eq‖ + ε₂) +
        ‖ν‖ ^ 2 / (‖eq‖ * ‖ν‖ + ε) := by rfl

@[simp, grind =]
theorem adaptiveBlfGain_apply {n : ℕ} (k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ)
    (eq ν : EuclideanSpace ℝ (Fin n)) :
    adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν =
      k₁ + (θHat₁ * φ) ^ 2 / (θHat₁ * φ * ‖eq‖ + ε₁) +
        θHat₂ ^ 2 / (θHat₂ * ‖eq‖ + ε₂) +
        ‖ν‖ ^ 2 / (‖eq‖ * ‖ν‖ + ε) := by rfl

/-- Strict positivity of all three denominators in `adaptiveBlfGain` when `0 < ε, ε₁, ε₂` and
`0 ≤ θHat₁, θHat₂, φ`. -/
theorem adaptiveBlfGain_denoms_pos {n : ℕ} {ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ}
    (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hθ₁ : 0 ≤ θHat₁) (hθ₂ : 0 ≤ θHat₂) (hφ : 0 ≤ φ)
    (eq ν : EuclideanSpace ℝ (Fin n)) :
    0 < θHat₁ * φ * ‖eq‖ + ε₁ ∧ 0 < θHat₂ * ‖eq‖ + ε₂ ∧ 0 < ‖eq‖ * ‖ν‖ + ε :=
  ⟨by positivity, by positivity, by positivity⟩

/-- Nonnegativity of `adaptiveBlfGain` under `0 ≤ k₁`, `0 < ε, ε₁, ε₂`, `0 ≤ θHat₁, θHat₂, φ`. -/
theorem adaptiveBlfGain_nonneg {n : ℕ} {k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ}
    (hk₁ : 0 ≤ k₁) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hθ₁ : 0 ≤ θHat₁) (hθ₂ : 0 ≤ θHat₂) (hφ : 0 ≤ φ)
    (eq ν : EuclideanSpace ℝ (Fin n)) :
    0 ≤ adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν := by
  rw [adaptiveBlfGain_apply]
  have hd := adaptiveBlfGain_denoms_pos hε hε₁ hε₂ hθ₁ hθ₂ hφ eq ν
  have h1 : 0 ≤ (θHat₁ * φ) ^ 2 / (θHat₁ * φ * ‖eq‖ + ε₁) :=
    div_nonneg (sq_nonneg _) hd.1.le
  have h2 : 0 ≤ θHat₂ ^ 2 / (θHat₂ * ‖eq‖ + ε₂) :=
    div_nonneg (sq_nonneg _) hd.2.1.le
  have h3 : 0 ≤ ‖ν‖ ^ 2 / (‖eq‖ * ‖ν‖ + ε) :=
    div_nonneg (sq_nonneg _) hd.2.2.le
  linarith

/-- Adaptive BLF feedback torque `τ = -λ₂ e_q 𝒩`. -/
noncomputable def adaptiveBlfTorque {n : ℕ} (lam₂ k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ)
    (eq ν : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (-lam₂ * adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν) • eq

theorem adaptiveBlfTorque_def {n : ℕ} (lam₂ k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ)
    (eq ν : EuclideanSpace ℝ (Fin n)) :
    adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν =
      (-lam₂ * adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν) • eq := by rfl

@[simp, grind =]
theorem adaptiveBlfTorque_apply {n : ℕ} (lam₂ k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ : ℝ)
    (eq ν : EuclideanSpace ℝ (Fin n)) :
    adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν =
      (-lam₂ * adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν) • eq := by rfl

/-- Adaptive parameter update ODEs for `(θHat₁, θHat₂)` on `[0, ∞)`. -/
def IsAdaptiveThetaLaw {n : ℕ} (L γθ D₁ : ℝ)
    (eq ωHat : ℝ → EuclideanSpace ℝ (Fin n)) (θHat₁ θHat₂ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt θHat₁
      (-γθ * θHat₁ t + ‖eq t‖ * blfRegressor (ωHat t) D₁ / (L ^ 2 - ‖eq t‖ ^ 2))
      (Ici 0) t ∧
    HasDerivWithinAt θHat₂
      (-γθ * θHat₂ t + ‖eq t‖ / (L ^ 2 - ‖eq t‖ ^ 2))
      (Ici 0) t

theorem isAdaptiveThetaLaw_def {n : ℕ} (L γθ D₁ : ℝ)
    (eq ωHat : ℝ → EuclideanSpace ℝ (Fin n)) (θHat₁ θHat₂ : ℝ → ℝ) :
    IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂ =
      (∀ t, 0 ≤ t →
        HasDerivWithinAt θHat₁
          (-γθ * θHat₁ t + ‖eq t‖ * blfRegressor (ωHat t) D₁ / (L ^ 2 - ‖eq t‖ ^ 2))
          (Ici 0) t ∧
        HasDerivWithinAt θHat₂
          (-γθ * θHat₂ t + ‖eq t‖ / (L ^ 2 - ‖eq t‖ ^ 2))
          (Ici 0) t) := by rfl

@[simp, grind =]
theorem isAdaptiveThetaLaw_iff {n : ℕ} {L γθ D₁ : ℝ}
    {eq ωHat : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ} :
    IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂ ↔
      ∀ t, 0 ≤ t →
        HasDerivWithinAt θHat₁
          (-γθ * θHat₁ t + ‖eq t‖ * blfRegressor (ωHat t) D₁ / (L ^ 2 - ‖eq t‖ ^ 2))
          (Ici 0) t ∧
        HasDerivWithinAt θHat₂
          (-γθ * θHat₂ t + ‖eq t‖ / (L ^ 2 - ‖eq t‖ ^ 2))
          (Ici 0) t := by rfl

/-- Unknown true Coriolis-inertia parameter aggregate `θ₁ = ζc λ₁⁻¹`. -/
noncomputable def trueTheta1 (ζc lam₁ : ℝ) : ℝ :=
  ζc * lam₁⁻¹

theorem trueTheta1_def (ζc lam₁ : ℝ) :
    trueTheta1 ζc lam₁ = ζc * lam₁⁻¹ := by rfl

@[simp, grind =]
theorem trueTheta1_apply (ζc lam₁ : ℝ) :
    trueTheta1 ζc lam₁ = ζc * lam₁⁻¹ := by rfl

/-- Unknown true gravity-disturbance-noise aggregate `θ₂ = λ₁⁻¹ (ζg + D₀) + D₂`. -/
noncomputable def trueTheta2 (lam₁ ζg D₀ D₂ : ℝ) : ℝ :=
  lam₁⁻¹ * (ζg + D₀) + D₂

theorem trueTheta2_def (lam₁ ζg D₀ D₂ : ℝ) :
    trueTheta2 lam₁ ζg D₀ D₂ = lam₁⁻¹ * (ζg + D₀) + D₂ := by rfl

@[simp, grind =]
theorem trueTheta2_apply (lam₁ ζg D₀ D₂ : ℝ) :
    trueTheta2 lam₁ ζg D₀ D₂ = lam₁⁻¹ * (ζg + D₀) + D₂ := by rfl

/-- Logarithmic candidate barrier Lyapunov function
`V = (1/2) log (L² / (L² - ‖e_q‖²)) + (1/2) (θ₁ - θHat₁)² + (1/2) (θ₂ - θHat₂)²`. -/
noncomputable def candidateBlf {n : ℕ} (L θ₁ θ₂ : ℝ)
    (eq : EuclideanSpace ℝ (Fin n)) (θHat₁ θHat₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)) +
    (1 / 2 : ℝ) * (θ₁ - θHat₁) ^ 2 +
    (1 / 2 : ℝ) * (θ₂ - θHat₂) ^ 2

theorem candidateBlf_def {n : ℕ} (L θ₁ θ₂ : ℝ)
    (eq : EuclideanSpace ℝ (Fin n)) (θHat₁ θHat₂ : ℝ) :
    candidateBlf L θ₁ θ₂ eq θHat₁ θHat₂ =
      (1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)) +
        (1 / 2 : ℝ) * (θ₁ - θHat₁) ^ 2 +
        (1 / 2 : ℝ) * (θ₂ - θHat₂) ^ 2 := by rfl

@[simp, grind =]
theorem candidateBlf_apply {n : ℕ} (L θ₁ θ₂ : ℝ)
    (eq : EuclideanSpace ℝ (Fin n)) (θHat₁ θHat₂ : ℝ) :
    candidateBlf L θ₁ θ₂ eq θHat₁ θHat₂ =
      (1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)) +
        (1 / 2 : ℝ) * (θ₁ - θHat₁) ^ 2 +
        (1 / 2 : ℝ) * (θ₂ - θHat₂) ^ 2 := by rfl

/-! ### Comparison Lemma Positivity and Barrier Inequalities -/

private lemma continuousOn_Ici_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) :
    ContinuousOn f (Ici 0) :=
  fun t ht ↦ (hf t ht).continuousWithinAt

/-- Lower exponential bound on adaptive estimates `(θHat₁, θHat₂)` along `[0, T]` via right-hand
comparison whenever `‖eq s‖ < L` on `[0, T)`. -/
theorem thetaHat_ge_exp_of_norm_lt {n : ℕ} {L γθ D₁ T : ℝ}
    {eq ωHat : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
    (hL : 0 < L) (hadapt : IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂)
    (heq : ∀ s ∈ Ico 0 T, ‖eq s‖ < L) :
    ∀ t ∈ Icc 0 T,
      θHat₁ 0 * Real.exp (-γθ * t) ≤ θHat₁ t ∧ θHat₂ 0 * Real.exp (-γθ * t) ≤ θHat₂ t := by
  have hcont₁ : ContinuousOn (fun s ↦ -θHat₁ s) (Icc 0 T) :=
    ((continuousOn_Ici_of_hasDerivWithinAt (fun t ht ↦ (hadapt t ht).1)).mono
      Icc_subset_Ici_self).neg
  have hcont₂ : ContinuousOn (fun s ↦ -θHat₂ s) (Icc 0 T) :=
    ((continuousOn_Ici_of_hasDerivWithinAt (fun t ht ↦ (hadapt t ht).2)).mono
      Icc_subset_Ici_self).neg
  have hderiv₁ : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ -θHat₁ u)
      (-(-γθ * θHat₁ s + ‖eq s‖ * blfRegressor (ωHat s) D₁ / (L ^ 2 - ‖eq s‖ ^ 2)))
      (Ici s) s :=
    fun s hs ↦ ((hadapt s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)).neg
  have hderiv₂ : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ -θHat₂ u)
      (-(-γθ * θHat₂ s + ‖eq s‖ / (L ^ 2 - ‖eq s‖ ^ 2))) (Ici s) s :=
    fun s hs ↦ ((hadapt s hs.1).2.mono (Ici_subset_Ici.mpr hs.1)).neg
  have hden_pos : ∀ s ∈ Ico 0 T, 0 < L ^ 2 - ‖eq s‖ ^ 2 := fun s hs ↦ by
    have hlt := heq s hs
    have hnn := norm_nonneg (eq s)
    nlinarith
  have hle₁ : ∀ s ∈ Ico 0 T,
      -(-γθ * θHat₁ s + ‖eq s‖ * blfRegressor (ωHat s) D₁ / (L ^ 2 - ‖eq s‖ ^ 2)) ≤
        -γθ * (-θHat₁ s) := fun s hs ↦ by
    have hpos : 0 ≤ ‖eq s‖ * blfRegressor (ωHat s) D₁ / (L ^ 2 - ‖eq s‖ ^ 2) :=
      div_nonneg (mul_nonneg (norm_nonneg _) (blfRegressor_nonneg _ _)) (hden_pos s hs).le
    linarith
  have hle₂ : ∀ s ∈ Ico 0 T,
      -(-γθ * θHat₂ s + ‖eq s‖ / (L ^ 2 - ‖eq s‖ ^ 2)) ≤ -γθ * (-θHat₂ s) := fun s hs ↦ by
    have hpos : 0 ≤ ‖eq s‖ / (L ^ 2 - ‖eq s‖ ^ 2) :=
      div_nonneg (norm_nonneg _) (hden_pos s hs).le
    linarith
  intro t ht
  have hb₁ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont₁ hderiv₁ hle₁ ht
  have hb₂ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont₂ hderiv₂ hle₂ ht
  simp only [sub_zero, neg_mul, neg_le_neg_iff] at hb₁ hb₂ ⊢
  exact ⟨hb₁, hb₂⟩

/-- Strict positivity of `θHat₁` and `θHat₂` on `[0, T]` from positive initial values whenever
`‖eq s‖ < L` on `[0, T)`. -/
theorem thetaHat_pos_of_norm_lt {n : ℕ} {L γθ D₁ T : ℝ}
    {eq ωHat : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
    (hL : 0 < L) (hadapt : IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂)
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0)
    (heq : ∀ s ∈ Ico 0 T, ‖eq s‖ < L) :
    ∀ t ∈ Icc 0 T, 0 < θHat₁ t ∧ 0 < θHat₂ t := by
  intro t ht
  have hb := thetaHat_ge_exp_of_norm_lt hL hadapt heq t ht
  exact ⟨(mul_pos hθ₁0 (Real.exp_pos _)).trans_le hb.1,
    (mul_pos hθ₂0 (Real.exp_pos _)).trans_le hb.2⟩

/-- Smooth damping rational bound `A - A² / (A + ε) ≤ ε` for `0 ≤ A` and `0 < ε`. -/
theorem sub_sq_div_add_le {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    A - A ^ 2 / (A + ε) ≤ ε := by
  have hden : 0 < A + ε := by linarith
  have hid : A - A ^ 2 / (A + ε) = (A * ε) / (A + ε) := by
    field_simp [hden.ne']
    ring
  rw [hid, div_le_iff₀ hden]
  nlinarith

/-- Adaptive cross-term bound `(θ - θHat) * θHat ≤ (θ² - (θ - θHat)²) / 2`. -/
theorem mul_sub_half_diff_sq_le (θ θHat : ℝ) :
    (θ - θHat) * θHat ≤ (θ ^ 2 - (θ - θHat) ^ 2) / 2 := by
  nlinarith [sq_nonneg θHat]

/-- Nonnegativity of `Real.log (L² / (L² - ‖eq‖²))` inside `errorConstraintBall n L`. -/
theorem log_div_sub_sq_nonneg {n : ℕ} {L : ℝ} {eq : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (heq : ‖eq‖ < L) :
    0 ≤ Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)) := by
  have hden : 0 < L ^ 2 - ‖eq‖ ^ 2 := by nlinarith [norm_nonneg eq]
  apply Real.log_nonneg
  rw [one_le_div hden]
  nlinarith [sq_nonneg ‖eq‖]

/-- Ren-Ge logarithmic barrier inequality `log (L² / (L² - ‖eq‖²)) ≤ ‖eq‖² / (L² - ‖eq‖²)`
inside `errorConstraintBall n L`. -/
theorem log_div_sub_sq_le {n : ℕ} {L : ℝ} {eq : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (heq : ‖eq‖ < L) :
    Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)) ≤ ‖eq‖ ^ 2 / (L ^ 2 - ‖eq‖ ^ 2) := by
  have hden : 0 < L ^ 2 - ‖eq‖ ^ 2 := by nlinarith [norm_nonneg eq]
  have hpos : 0 < L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2) := div_pos (sq_pos_of_pos hL) hden
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hid : L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2) - 1 = ‖eq‖ ^ 2 / (L ^ 2 - ‖eq‖ ^ 2) := by
    field_simp [hden.ne']
    ring
  linarith

/-- Nonnegativity of `candidateBlf` inside `errorConstraintBall n L`. -/
theorem candidateBlf_nonneg {n : ℕ} {L θ₁ θ₂ θHat₁ θHat₂ : ℝ}
    {eq : EuclideanSpace ℝ (Fin n)} (hL : 0 < L) (heq : ‖eq‖ < L) :
    0 ≤ candidateBlf L θ₁ θ₂ eq θHat₁ θHat₂ := by
  rw [candidateBlf_apply]
  have hlog := log_div_sub_sq_nonneg hL heq
  positivity

/-- Sublevel bound `candidateBlf ≤ B` inside `‖eq‖ < L` yields the explicit error norm bound
`‖eq‖² ≤ L² (1 - exp (-2 B))` and `‖eq‖ ≤ L √(1 - exp (-2 B))`. -/
theorem norm_le_of_candidateBlf_le {n : ℕ} {L θ₁ θ₂ θHat₁ θHat₂ B : ℝ}
    {eq : EuclideanSpace ℝ (Fin n)} (hL : 0 < L) (heq : ‖eq‖ < L)
    (hV : candidateBlf L θ₁ θ₂ eq θHat₁ θHat₂ ≤ B) :
    ‖eq‖ ^ 2 ≤ L ^ 2 * (1 - Real.exp (-2 * B)) ∧
      ‖eq‖ ≤ L * Real.sqrt (1 - Real.exp (-2 * B)) := by
  have hden : 0 < L ^ 2 - ‖eq‖ ^ 2 := by nlinarith [norm_nonneg eq]
  have hrat_pos : 0 < L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2) := div_pos (sq_pos_of_pos hL) hden
  have hlog_le : Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)) ≤ 2 * B := by
    rw [candidateBlf_apply] at hV
    linarith [sq_nonneg (θ₁ - θHat₁), sq_nonneg (θ₂ - θHat₂)]
  have hexp_le : L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2) ≤ Real.exp (2 * B) := by
    calc L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2)
        = Real.exp (Real.log (L ^ 2 / (L ^ 2 - ‖eq‖ ^ 2))) := (Real.exp_log hrat_pos).symm
      _ ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr hlog_le
  have hmul : L ^ 2 ≤ Real.exp (2 * B) * (L ^ 2 - ‖eq‖ ^ 2) :=
    (div_le_iff₀ hden).mp hexp_le
  have hmul_inv : L ^ 2 * Real.exp (-2 * B) ≤ L ^ 2 - ‖eq‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-2 * B)).le
    have hexp_cancel : Real.exp (-2 * B) * Real.exp (2 * B) = 1 := by
      rw [← Real.exp_add]
      simp
    calc L ^ 2 * Real.exp (-2 * B)
        = Real.exp (-2 * B) * L ^ 2 := by ring
      _ ≤ Real.exp (-2 * B) * (Real.exp (2 * B) * (L ^ 2 - ‖eq‖ ^ 2)) := h1
      _ = (Real.exp (-2 * B) * Real.exp (2 * B)) * (L ^ 2 - ‖eq‖ ^ 2) := by ring
      _ = L ^ 2 - ‖eq‖ ^ 2 := by rw [hexp_cancel, one_mul]
  have hsq : ‖eq‖ ^ 2 ≤ L ^ 2 * (1 - Real.exp (-2 * B)) := by linarith
  refine ⟨hsq, ?_⟩
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg eq), Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le] at hsqrt

private lemma mul_sqrt_one_sub_exp_lt {L B : ℝ} (hL : 0 < L) :
    L * Real.sqrt (1 - Real.exp (-2 * B)) < L := by
  have h1 : Real.sqrt (1 - Real.exp (-2 * B)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact sub_lt_self 1 (Real.exp_pos _)
  nlinarith

/-! ### Candidate BLF Derivative and Affine Dissipation -/

/-- Right-hand derivative formula for `candidateBlf` along differentiable trajectories inside
`errorConstraintBall n L`. -/
theorem hasDerivWithinAt_candidateBlf {n : ℕ} {L θ₁ θ₂ : ℝ}
    {eq : ℝ → EuclideanSpace ℝ (Fin n)} {eq' : EuclideanSpace ℝ (Fin n)}
    {θHat₁ θHat₂ : ℝ → ℝ} {θHat₁' θHat₂' t : ℝ}
    (hL : 0 < L) (heq_lt : ‖eq t‖ < L)
    (heq_d : HasDerivWithinAt eq eq' (Ici t) t)
    (hθ₁_d : HasDerivWithinAt θHat₁ θHat₁' (Ici t) t)
    (hθ₂_d : HasDerivWithinAt θHat₂ θHat₂' (Ici t) t) :
    HasDerivWithinAt (fun s ↦ candidateBlf L θ₁ θ₂ (eq s) (θHat₁ s) (θHat₂ s))
      (⟪eq t, eq'⟫ / (L ^ 2 - ‖eq t‖ ^ 2) - (θ₁ - θHat₁ t) * θHat₁' -
        (θ₂ - θHat₂ t) * θHat₂')
      (Ici t) t := by
  have hden_pos : 0 < L ^ 2 - ‖eq t‖ ^ 2 := by nlinarith [norm_nonneg (eq t)]
  have hden_d : HasDerivWithinAt (fun s ↦ L ^ 2 - ‖eq s‖ ^ 2) (-(2 * ⟪eq t, eq'⟫)) (Ici t) t :=
    (ODE.hasDerivWithinAt_norm_sq heq_d).const_sub (L ^ 2)
  have hrat_d : HasDerivWithinAt (fun s ↦ L ^ 2 / (L ^ 2 - ‖eq s‖ ^ 2))
      ((0 * (L ^ 2 - ‖eq t‖ ^ 2) - L ^ 2 * -(2 * ⟪eq t, eq'⟫)) / (L ^ 2 - ‖eq t‖ ^ 2) ^ 2)
      (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (L ^ 2)).div hden_d hden_pos.ne'
  have hrat_ne : L ^ 2 / (L ^ 2 - ‖eq t‖ ^ 2) ≠ 0 :=
    (div_pos (sq_pos_of_pos hL) hden_pos).ne'
  have hlog_d : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq s‖ ^ 2)))
      (⟪eq t, eq'⟫ / (L ^ 2 - ‖eq t‖ ^ 2)) (Ici t) t := by
    have h0 := ((Real.hasDerivAt_log hrat_ne).comp_hasDerivWithinAt t hrat_d).const_mul (1 / 2 : ℝ)
    refine h0.congr_deriv ?_
    field_simp [hL.ne', hden_pos.ne']
    ring
  have hsq₁_d : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * (θ₁ - θHat₁ s) ^ 2)
      (-((θ₁ - θHat₁ t) * θHat₁')) (Ici t) t := by
    have h0 := ((hθ₁_d.const_sub θ₁).pow 2).const_mul (1 / 2 : ℝ)
    exact h0.congr_deriv (by ring)
  have hsq₂_d : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * (θ₂ - θHat₂ s) ^ 2)
      (-((θ₂ - θHat₂ t) * θHat₂')) (Ici t) t := by
    have h0 := ((hθ₂_d.const_sub θ₂).pow 2).const_mul (1 / 2 : ℝ)
    exact h0.congr_deriv (by ring)
  have hsum := (hlog_d.add hsq₁_d).add hsq₂_d
  simp only [candidateBlf_apply]
  exact hsum.congr_deriv (by ring)

private lemma inner_eq_elAcceleration_le {n : ℕ}
    {sys : EulerLagrangeDynamics n}
    {q ω ωHat eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)}
    {D₀ D₁ D₂ lam₁ lam₂ ζc ζg t : ℝ}
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (ht : 0 ≤ t) :
    ⟪eq t, elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t⟫ ≤
      ⟪eq t, toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹ (τ t)⟫ +
        ‖eq t‖ * (trueTheta1 ζc lam₁ * blfRegressor (ωHat t) D₁ +
          trueTheta2 lam₁ ζg D₀ D₂ + ‖ν t‖) := by
  let Minv := toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹
  let rem : EuclideanSpace ℝ (Fin n) :=
    -(toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t)) - sys.gravity (q t) + τd t
  have hel_split : elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t =
      Minv (τ t) + (Minv rem - ξDot t - ν t) := by
    have hvec : τ t - toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t) -
        sys.gravity (q t) + τd t = τ t + rem := by
      dsimp [rem]
      abel
    rw [elAcceleration_apply, ← show Minv = toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹ from rfl]
    rw [hvec, map_add]
    abel
  have hrem_norm : ‖rem‖ ≤ ζc * blfRegressor (ωHat t) D₁ + ζg + D₀ := by
    have hξ' := isBoundedVelocityNoise_iff.mp hξ
    have hCG' := isBoundedCoriolisGravity_iff.mp hCG
    have hτd' := isBoundedDisturbance_iff.mp hτd
    have hξt : ‖ω t - ωHat t‖ ≤ D₁ := by
      simpa only [velocityUncertainty_apply] using (hξ'.2.2 t ht).2.1
    have hC := hCG.norm_coriolis_measured_le hξ'.1.le (q := q t) hξt
    have hG := hCG'.2.2.2 (q t)
    have htd := hτd'.2 t ht
    have h1 : ‖-(toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t)) - sys.gravity (q t)‖ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t)‖ + ‖sys.gravity (q t)‖ := by
      calc ‖-(toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t)) - sys.gravity (q t)‖
          ≤ ‖-(toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t))‖ +
              ‖sys.gravity (q t)‖ := norm_sub_le _ _
        _ = ‖toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t)‖ +
              ‖sys.gravity (q t)‖ := by rw [norm_neg]
    calc ‖rem‖ ≤ ‖-(toEuclideanCLM (𝕜 := ℝ) (sys.coriolis (q t) (ω t)) (ω t)) -
            sys.gravity (q t)‖ + ‖τd t‖ := norm_add_le _ _
      _ ≤ (ζc * blfRegressor (ωHat t) D₁ + ζg) + D₀ := by
          rw [blfRegressor_apply]
          linarith
      _ = ζc * blfRegressor (ωHat t) D₁ + ζg + D₀ := by ring
  have htail_norm : ‖Minv rem - ξDot t - ν t‖ ≤
      trueTheta1 ζc lam₁ * blfRegressor (ωHat t) D₁ + trueTheta2 lam₁ ζg D₀ D₂ + ‖ν t‖ := by
    have hMinv : ‖Minv rem‖ ≤ lam₁⁻¹ * ‖rem‖ := hM.norm_inv_apply_le (q t) rem
    have hinv_nn : 0 ≤ lam₁⁻¹ := inv_nonneg.mpr hM.lam₁_pos.le
    have h1 : ‖Minv rem - ξDot t‖ ≤ ‖Minv rem‖ + ‖ξDot t‖ := norm_sub_le _ _
    have h2 : ‖Minv rem - ξDot t - ν t‖ ≤ ‖Minv rem - ξDot t‖ + ‖ν t‖ := norm_sub_le _ _
    have h3 : lam₁⁻¹ * ‖rem‖ ≤ lam₁⁻¹ * (ζc * blfRegressor (ωHat t) D₁ + ζg + D₀) :=
      mul_le_mul_of_nonneg_left hrem_norm hinv_nn
    have hξdot := ((isBoundedVelocityNoise_iff.mp hξ).2.2 t ht).2.2
    rw [trueTheta1_apply, trueTheta2_apply]
    linarith
  have hcs : ⟪eq t, Minv rem - ξDot t - ν t⟫ ≤ ‖eq t‖ * ‖Minv rem - ξDot t - ν t‖ :=
    real_inner_le_norm _ _
  rw [hel_split, inner_add_right]
  have hmul := mul_le_mul_of_nonneg_left htail_norm (norm_nonneg (eq t))
  linarith

private lemma blf_numerator_damping_le {n : ℕ}
    {sys : EulerLagrangeDynamics n}
    {eq ν τ : EuclideanSpace ℝ (Fin n)}
    {k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ lam₁ lam₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hθ₁ : 0 ≤ θHat₁) (hθ₂ : 0 ≤ θHat₂) (hφ : 0 ≤ φ)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hτ : τ = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν)
    (qt : EuclideanSpace ℝ (Fin n)) :
    ⟪eq, toEuclideanCLM (𝕜 := ℝ) (sys.inertia qt)⁻¹ τ⟫ +
        ‖eq‖ * (θHat₁ * φ + θHat₂ + ‖ν‖) ≤
      -k₁ * ‖eq‖ ^ 2 + blfDampingSum ε ε₁ ε₂ := by
  let N := adaptiveBlfGain k₁ ε ε₁ ε₂ θHat₁ θHat₂ φ eq ν
  have hN_nn : 0 ≤ N := adaptiveBlfGain_nonneg hk₁ hε hε₁ hε₂ hθ₁ hθ₂ hφ eq ν
  have hinner_ctrl : ⟪eq, toEuclideanCLM (𝕜 := ℝ) (sys.inertia qt)⁻¹ τ⟫ ≤ -N * ‖eq‖ ^ 2 := by
    rw [hτ, adaptiveBlfTorque_apply, map_smul, real_inner_smul_right]
    have hray := hM.inner_inv_ge qt eq
    have hscale_nonneg : 0 ≤ lam₂ * N := mul_nonneg hM.lam₂_pos.le hN_nn
    calc (-lam₂ * N) * ⟪eq, toEuclideanCLM (𝕜 := ℝ) (sys.inertia qt)⁻¹ eq⟫
        = -(lam₂ * N) * ⟪eq, toEuclideanCLM (𝕜 := ℝ) (sys.inertia qt)⁻¹ eq⟫ := by ring
      _ ≤ -(lam₂ * N) * (lam₂⁻¹ * ‖eq‖ ^ 2) :=
          mul_le_mul_of_nonpos_left hray (neg_nonpos.mpr hscale_nonneg)
      _ = -(lam₂ * lam₂⁻¹) * N * ‖eq‖ ^ 2 := by ring
      _ = -N * ‖eq‖ ^ 2 := by rw [mul_inv_cancel₀ hM.lam₂_pos.ne']; ring
  let A₁ := θHat₁ * φ * ‖eq‖
  let A₂ := θHat₂ * ‖eq‖
  let A₃ := ‖eq‖ * ‖ν‖
  have hsplit : -N * ‖eq‖ ^ 2 + ‖eq‖ * (θHat₁ * φ + θHat₂ + ‖ν‖) =
      -k₁ * ‖eq‖ ^ 2 + (A₁ - A₁ ^ 2 / (A₁ + ε₁)) + (A₂ - A₂ ^ 2 / (A₂ + ε₂)) +
        (A₃ - A₃ ^ 2 / (A₃ + ε)) := by
    dsimp [N, A₁, A₂, A₃]
    rw [adaptiveBlfGain_apply]
    ring
  have hd₁ := sub_sq_div_add_le (show 0 ≤ A₁ by dsimp [A₁]; positivity) hε₁
  have hd₂ := sub_sq_div_add_le (show 0 ≤ A₂ by dsimp [A₂]; positivity) hε₂
  have hd₃ := sub_sq_div_add_le (show 0 ≤ A₃ by dsimp [A₃]; positivity) hε
  rw [blfDampingSum_apply]
  linarith [hinner_ctrl]

/-- Closed-loop right-hand derivative and affine dissipation inequality `v' ≤ -κ V + K` for
`candidateBlf` inside `errorConstraintBall n L`. -/
theorem hasDerivWithinAt_candidateBlf_le {n : ℕ}
    {sys : EulerLagrangeDynamics n}
    {q ω ωHat eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)}
    {θHat₁ θHat₂ : ℝ → ℝ}
    {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg t : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγθ : 0 < γθ)
    (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁)
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hvts : IsVirtualTrackingTrajectory sys q ω eq τ τd ξDot ν)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂)
    (hτ : τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t) (θHat₂ t)
      (blfRegressor (ωHat t) D₁) (eq t) (ν t))
    (ht : 0 ≤ t) (heq_lt : ‖eq t‖ < L)
    (hθ₁_nn : 0 ≤ θHat₁ t) (hθ₂_nn : 0 ≤ θHat₂ t) :
    let θ₁ := trueTheta1 ζc lam₁
    let θ₂ := trueTheta2 lam₁ ζg D₀ D₂
    let χ := k₁ - blfDampingSum ε ε₁ ε₂ / L ^ 2
    let κ := min (2 * χ) γθ
    let K := blfDampingSum ε ε₁ ε₂ / L ^ 2 + (γθ / 2) * (θ₁ ^ 2 + θ₂ ^ 2)
    let v' :=
      ⟪eq t, elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t⟫ /
          (L ^ 2 - ‖eq t‖ ^ 2) -
        (θ₁ - θHat₁ t) *
          (-γθ * θHat₁ t + ‖eq t‖ * blfRegressor (ωHat t) D₁ / (L ^ 2 - ‖eq t‖ ^ 2)) -
        (θ₂ - θHat₂ t) * (-γθ * θHat₂ t + ‖eq t‖ / (L ^ 2 - ‖eq t‖ ^ 2))
    HasDerivWithinAt (fun s ↦ candidateBlf L θ₁ θ₂ (eq s) (θHat₁ s) (θHat₂ s)) v' (Ici t) t ∧
      v' ≤ -κ * candidateBlf L θ₁ θ₂ (eq t) (θHat₁ t) (θHat₂ t) + K := by
  intro θ₁ θ₂ χ κ K v'
  refine ⟨hasDerivWithinAt_candidateBlf hL heq_lt
    ((isVirtualTrackingTrajectory_iff.mp hvts t ht).mono (Ici_subset_Ici.mpr ht))
    ((hadapt t ht).1.mono (Ici_subset_Ici.mpr ht))
    ((hadapt t ht).2.mono (Ici_subset_Ici.mpr ht)), ?_⟩
  have hden_pos : 0 < L ^ 2 - ‖eq t‖ ^ 2 := by nlinarith [norm_nonneg (eq t)]
  have hLam_pos : 0 < blfDampingSum ε ε₁ ε₂ := blfDampingSum_pos hε hε₁ hε₂
  have hk₁_pos : 0 < k₁ := (div_pos hLam_pos (sq_pos_of_pos hL)).trans hk₁
  have hχ_pos : 0 < χ := sub_pos.mpr hk₁
  have hκ_pos : 0 < κ := lt_min (by linarith) hγθ
  have hinner_el :=
    inner_eq_elAcceleration_le hτd hξ hM hCG ht (q := q) (eq := eq) (τ := τ) (ν := ν)
  have hdamp := blf_numerator_damping_le hk₁_pos.le hε hε₁ hε₂ hθ₁_nn hθ₂_nn
    (blfRegressor_nonneg (ωHat t) D₁) hM hτ (q t)
  have hsplit_num :
      ⟪eq t, toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹ (τ t)⟫ +
          ‖eq t‖ * (θ₁ * blfRegressor (ωHat t) D₁ + θ₂ + ‖ν t‖) =
        (⟪eq t, toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹ (τ t)⟫ +
            ‖eq t‖ * (θHat₁ t * blfRegressor (ωHat t) D₁ + θHat₂ t + ‖ν t‖)) +
          (θ₁ - θHat₁ t) * (‖eq t‖ * blfRegressor (ωHat t) D₁) +
          (θ₂ - θHat₂ t) * ‖eq t‖ := by
    ring
  have hv_step1 : v' ≤ (-k₁ * ‖eq t‖ ^ 2 + blfDampingSum ε ε₁ ε₂) / (L ^ 2 - ‖eq t‖ ^ 2) +
      γθ * ((θ₁ - θHat₁ t) * θHat₁ t + (θ₂ - θHat₂ t) * θHat₂ t) := by
    have hdiv_el := div_le_div_of_nonneg_right (hinner_el.trans_eq hsplit_num) hden_pos.le
    have hdiv_damp := div_le_div_of_nonneg_right hdamp hden_pos.le
    have hid_v : v' = ⟪eq t, elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t⟫ /
        (L ^ 2 - ‖eq t‖ ^ 2) -
        (θ₁ - θHat₁ t) * (‖eq t‖ * blfRegressor (ωHat t) D₁) / (L ^ 2 - ‖eq t‖ ^ 2) -
        (θ₂ - θHat₂ t) * ‖eq t‖ / (L ^ 2 - ‖eq t‖ ^ 2) +
        γθ * ((θ₁ - θHat₁ t) * θHat₁ t + (θ₂ - θHat₂ t) * θHat₂ t) := by
      dsimp [v']
      ring
    have hid_sum : ((⟪eq t, toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹ (τ t)⟫ +
            ‖eq t‖ * (θHat₁ t * blfRegressor (ωHat t) D₁ + θHat₂ t + ‖ν t‖)) +
          (θ₁ - θHat₁ t) * (‖eq t‖ * blfRegressor (ωHat t) D₁) +
          (θ₂ - θHat₂ t) * ‖eq t‖) / (L ^ 2 - ‖eq t‖ ^ 2) -
          (θ₁ - θHat₁ t) * (‖eq t‖ * blfRegressor (ωHat t) D₁) / (L ^ 2 - ‖eq t‖ ^ 2) -
          (θ₂ - θHat₂ t) * ‖eq t‖ / (L ^ 2 - ‖eq t‖ ^ 2) =
        (⟪eq t, toEuclideanCLM (𝕜 := ℝ) (sys.inertia (q t))⁻¹ (τ t)⟫ +
            ‖eq t‖ * (θHat₁ t * blfRegressor (ωHat t) D₁ + θHat₂ t + ‖ν t‖)) /
          (L ^ 2 - ‖eq t‖ ^ 2) := by
      ring
    linarith
  have hbar_id : (-k₁ * ‖eq t‖ ^ 2 + blfDampingSum ε ε₁ ε₂) / (L ^ 2 - ‖eq t‖ ^ 2) =
      -χ * (‖eq t‖ ^ 2 / (L ^ 2 - ‖eq t‖ ^ 2)) + blfDampingSum ε ε₁ ε₂ / L ^ 2 := by
    dsimp [χ]
    field_simp [hL.ne', hden_pos.ne']
    ring
  have hlog_step : -χ * (‖eq t‖ ^ 2 / (L ^ 2 - ‖eq t‖ ^ 2)) ≤
      -(2 * χ) * ((1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq t‖ ^ 2))) := by
    have hle := mul_le_mul_of_nonpos_left (log_div_sub_sq_le hL heq_lt) (neg_nonpos.mpr hχ_pos.le)
    linarith
  have hth_step : γθ * ((θ₁ - θHat₁ t) * θHat₁ t + (θ₂ - θHat₂ t) * θHat₂ t) ≤
      -γθ * ((1 / 2 : ℝ) * (θ₁ - θHat₁ t) ^ 2 + (1 / 2 : ℝ) * (θ₂ - θHat₂ t) ^ 2) +
        (γθ / 2) * (θ₁ ^ 2 + θ₂ ^ 2) := by
    have h1 := mul_sub_half_diff_sq_le θ₁ (θHat₁ t)
    have h2 := mul_sub_half_diff_sq_le θ₂ (θHat₂ t)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hγθ.le
    linarith
  have hlog_nn := log_div_sub_sq_nonneg hL heq_lt
  have hmin_log : -(2 * χ) * ((1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq t‖ ^ 2))) ≤
      -κ * ((1 / 2 : ℝ) * Real.log (L ^ 2 / (L ^ 2 - ‖eq t‖ ^ 2))) :=
    mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
  have hmin_th : -γθ * ((1 / 2 : ℝ) * (θ₁ - θHat₁ t) ^ 2 + (1 / 2 : ℝ) * (θ₂ - θHat₂ t) ^ 2) ≤
      -κ * ((1 / 2 : ℝ) * (θ₁ - θHat₁ t) ^ 2 + (1 / 2 : ℝ) * (θ₂ - θHat₂ t) ^ 2) :=
    mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)
  rw [candidateBlf_apply]
  dsimp [K]
  linarith

/-! ### Theorem 1: Adaptive BLF Invariance for the Virtual Tracking Subsystem -/

private lemma continuousOn_candidateBlf {n : ℕ} {L θ₁ θ₂ : ℝ} {S : Set ℝ}
    {eq : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
    (hL : 0 < L) (heq_cont : ContinuousOn eq S)
    (hθ₁_cont : ContinuousOn θHat₁ S) (hθ₂_cont : ContinuousOn θHat₂ S)
    (heq_lt : ∀ s ∈ S, ‖eq s‖ < L) :
    ContinuousOn (fun s ↦ candidateBlf L θ₁ θ₂ (eq s) (θHat₁ s) (θHat₂ s)) S := by
  have hden_cont : ContinuousOn (fun s ↦ L ^ 2 - ‖eq s‖ ^ 2) S :=
    continuousOn_const.sub (heq_cont.norm.pow 2)
  have hden_pos : ∀ s ∈ S, 0 < L ^ 2 - ‖eq s‖ ^ 2 := fun s hs ↦ by
    have := heq_lt s hs
    nlinarith [norm_nonneg (eq s)]
  have hrat_cont : ContinuousOn (fun s ↦ L ^ 2 / (L ^ 2 - ‖eq s‖ ^ 2)) S :=
    continuousOn_const.div hden_cont (fun s hs ↦ (hden_pos s hs).ne')
  have hlog_cont : ContinuousOn (fun s ↦ Real.log (L ^ 2 / (L ^ 2 - ‖eq s‖ ^ 2))) S :=
    hrat_cont.log (fun s hs ↦ (div_pos (sq_pos_of_pos hL) (hden_pos s hs)).ne')
  have hsq₁ : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (θ₁ - θHat₁ s) ^ 2) S :=
    continuousOn_const.mul ((continuousOn_const.sub hθ₁_cont).pow 2)
  have hsq₂ : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (θ₂ - θHat₂ s) ^ 2) S :=
    continuousOn_const.mul ((continuousOn_const.sub hθ₂_cont).pow 2)
  simp only [candidateBlf_apply]
  exact ((continuousOn_const.mul hlog_cont).add hsq₁).add hsq₂

private lemma affine_exp_convex_le_max {V₀ C κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) :
    V₀ * Real.exp (-κ * s) + C * (1 - Real.exp (-κ * s)) ≤ max V₀ C := by
  have hexp_nn : 0 ≤ Real.exp (-κ * s) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-κ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1m_nn : 0 ≤ 1 - Real.exp (-κ * s) := sub_nonneg.mpr hexp_le
  calc V₀ * Real.exp (-κ * s) + C * (1 - Real.exp (-κ * s))
      ≤ max V₀ C * Real.exp (-κ * s) + max V₀ C * (1 - Real.exp (-κ * s)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = max V₀ C := by ring

/-- Adaptive BLF control guarantees forward invariance `‖eq t‖ < L`, strict parameter positivity
`0 < θHat₁ t` and `0 < θHat₂ t`, and a uniform sublevel bound on `candidateBlf` for all `t ≥ 0`
from the initial condition `‖eq 0‖ < L` alone. -/
theorem theorem_blf_virtual_tracking {n : ℕ}
    {sys : EulerLagrangeDynamics n}
    {q ω ωHat eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)}
    {θHat₁ θHat₂ : ℝ → ℝ}
    {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγθ : 0 < γθ)
    (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁)
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hvts : IsVirtualTrackingTrajectory sys q ω eq τ τd ξDot ν)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂)
    (hτ : ∀ t, 0 ≤ t →
      τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t) (θHat₂ t)
        (blfRegressor (ωHat t) D₁) (eq t) (ν t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0) (heq0 : ‖eq 0‖ < L) :
    (∀ t, 0 ≤ t → ‖eq t‖ < L) ∧
      (∀ t, 0 ≤ t → 0 < θHat₁ t ∧ 0 < θHat₂ t) ∧
      ∃ B > 0, ∀ t, 0 ≤ t →
        candidateBlf L (trueTheta1 ζc lam₁) (trueTheta2 lam₁ ζg D₀ D₂) (eq t)
            (θHat₁ t) (θHat₂ t) ≤ B ∧
          ‖eq t‖ ≤ L * Real.sqrt (1 - Real.exp (-2 * B)) := by
  let θ₁ := trueTheta1 ζc lam₁
  let θ₂ := trueTheta2 lam₁ ζg D₀ D₂
  let χ := k₁ - blfDampingSum ε ε₁ ε₂ / L ^ 2
  let κ := min (2 * χ) γθ
  let K := blfDampingSum ε ε₁ ε₂ / L ^ 2 + (γθ / 2) * (θ₁ ^ 2 + θ₂ ^ 2)
  let V : ℝ → ℝ := fun s ↦ candidateBlf L θ₁ θ₂ (eq s) (θHat₁ s) (θHat₂ s)
  let V' : ℝ → ℝ := fun s ↦
    ⟪eq s, elAcceleration sys (q s) (ω s) (τ s) (τd s) - ξDot s - ν s⟫ /
        (L ^ 2 - ‖eq s‖ ^ 2) -
      (θ₁ - θHat₁ s) *
        (-γθ * θHat₁ s + ‖eq s‖ * blfRegressor (ωHat s) D₁ / (L ^ 2 - ‖eq s‖ ^ 2)) -
      (θ₂ - θHat₂ s) * (-γθ * θHat₂ s + ‖eq s‖ / (L ^ 2 - ‖eq s‖ ^ 2))
  let B := max (V 0) (K / κ)
  have hLam_pos : 0 < blfDampingSum ε ε₁ ε₂ := blfDampingSum_pos hε hε₁ hε₂
  have hχ_pos : 0 < χ := sub_pos.mpr hk₁
  have hκ_pos : 0 < κ := lt_min (by linarith) hγθ
  have hK_pos : 0 < K := by
    have hK0 : 0 < blfDampingSum ε ε₁ ε₂ / L ^ 2 := div_pos hLam_pos (sq_pos_of_pos hL)
    have hK1 : 0 ≤ (γθ / 2) * (θ₁ ^ 2 + θ₂ ^ 2) := by positivity
    dsimp [K]
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (div_pos hK_pos hκ_pos) (le_max_right _ _)
  have heq_cont_Ici : ContinuousOn eq (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt (isVirtualTrackingTrajectory_iff.mp hvts)
  have hθ₁_cont_Ici : ContinuousOn θHat₁ (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt (fun t ht ↦ (hadapt t ht).1)
  have hθ₂_cont_Ici : ContinuousOn θHat₂ (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt (fun t ht ↦ (hadapt t ht).2)
  have hall_lt : ∀ t, 0 ≤ t → ‖eq t‖ < L := by
    by_contra hnot
    push Not at hnot
    obtain ⟨T, hT, hT_ge⟩ := hnot
    have heq_norm_cont : ContinuousOn (fun s ↦ ‖eq s‖) (Icc 0 T) :=
      (heq_cont_Ici.mono Icc_subset_Ici_self).norm
    let S : Set ℝ := {s ∈ Icc 0 T | L ≤ ‖eq s‖}
    have hS_closed : IsClosed S :=
      heq_norm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hT_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne htstar_mem.1.1 (fun h ↦ by linarith [h ▸ htstar_mem.2])
    have hlt_Ico : ∀ s ∈ Ico 0 tstar, ‖eq s‖ < L := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
    have hIco_sub : Ico 0 tstar ⊆ Ici 0 := fun _ hs ↦ hs.1
    have hV_cont : ContinuousOn V (Ico 0 tstar) :=
      continuousOn_candidateBlf hL (heq_cont_Ici.mono hIco_sub)
        (hθ₁_cont_Ici.mono hIco_sub) (hθ₂_cont_Ici.mono hIco_sub) hlt_Ico
    have hV_deriv : ∀ s ∈ Ico 0 tstar,
        HasDerivWithinAt V (V' s) (Ici s) s ∧ V' s ≤ -κ * V s + K := fun s hs ↦ by
      have hθs := thetaHat_pos_of_norm_lt hL hadapt hθ₁0 hθ₂0
        (fun r hr ↦ hlt_Ico r ⟨hr.1, hr.2.trans hs.2⟩) s ⟨hs.1, le_rfl⟩
      exact hasDerivWithinAt_candidateBlf_le hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt
        (hτ s hs.1) hs.1 (hlt_Ico s hs) hθs.1.le hθs.2.le
    have hnorm_bd : ∀ s ∈ Ico 0 tstar, ‖eq s‖ ≤ L * Real.sqrt (1 - Real.exp (-2 * B)) :=
      fun s hs ↦ by
        have hVs := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hκ_pos hV_cont
          (fun r hr ↦ (hV_deriv r hr).1) (fun r hr ↦ (hV_deriv r hr).2) hs
        have hVs_le : V s ≤ B := hVs.trans (affine_exp_convex_le_max hκ_pos hs.1)
        exact (norm_le_of_candidateBlf_le hL (hlt_Ico s hs) hVs_le).2
    have hcont_left : ContinuousWithinAt (fun s ↦ ‖eq s‖) (Ico 0 tstar) tstar :=
      (heq_norm_cont tstar htstar_mem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩)
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]
      infer_instance
    have htstar_le : ‖eq tstar‖ ≤ L * Real.sqrt (1 - Real.exp (-2 * B)) :=
      le_of_tendsto hcont_left (eventually_nhdsWithin_of_forall hnorm_bd)
    linarith [htstar_mem.2, mul_sqrt_one_sub_exp_lt (B := B) hL]
  have hall_θ : ∀ t, 0 ≤ t → 0 < θHat₁ t ∧ 0 < θHat₂ t := fun t ht ↦
    thetaHat_pos_of_norm_lt hL hadapt hθ₁0 hθ₂0 (fun s hs ↦ hall_lt s hs.1) t ⟨ht, le_rfl⟩
  have hV_cont_Ici : ContinuousOn V (Ici 0) :=
    continuousOn_candidateBlf hL heq_cont_Ici hθ₁_cont_Ici hθ₂_cont_Ici hall_lt
  have hV_deriv_Ici : ∀ s ∈ Ici 0,
      HasDerivWithinAt V (V' s) (Ici s) s ∧ V' s ≤ -κ * V s + K := fun s hs ↦
    hasDerivWithinAt_candidateBlf_le hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt
      (hτ s hs) hs (hall_lt s hs) (hall_θ s hs).1.le (hall_θ s hs).2.le
  refine ⟨hall_lt, hall_θ, B, hB_pos, fun t ht ↦ ?_⟩
  have hVt := (ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hκ_pos hV_cont_Ici
    (fun s hs ↦ (hV_deriv_Ici s hs).1) (fun s hs ↦ (hV_deriv_Ici s hs).2) ht).trans
    (affine_exp_convex_le_max hκ_pos ht)
  exact ⟨hVt, (norm_le_of_candidateBlf_le hL (hall_lt t ht) hVt).2⟩

/-- Specialization of `theorem_blf_virtual_tracking` when the initial virtual tracking error
vanishes (`eq 0 = 0`, for instance when `μ 0 = ω̂ 0`). -/
theorem theorem_blf_virtual_tracking_of_eq_zero {n : ℕ}
    {sys : EulerLagrangeDynamics n}
    {q ω ωHat eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)}
    {θHat₁ θHat₂ : ℝ → ℝ}
    {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγθ : 0 < γθ)
    (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁)
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hvts : IsVirtualTrackingTrajectory sys q ω eq τ τd ξDot ν)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ eq ωHat θHat₁ θHat₂)
    (hτ : ∀ t, 0 ≤ t →
      τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t) (θHat₂ t)
        (blfRegressor (ωHat t) D₁) (eq t) (ν t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0) (heq0 : eq 0 = 0) :
    (∀ t, 0 ≤ t → ‖eq t‖ < L) ∧
      (∀ t, 0 ≤ t → 0 < θHat₁ t ∧ 0 < θHat₂ t) ∧
      ∃ B > 0, ∀ t, 0 ≤ t →
        candidateBlf L (trueTheta1 ζc lam₁) (trueTheta2 lam₁ ζg D₀ D₂) (eq t)
            (θHat₁ t) (θHat₂ t) ≤ B ∧
          ‖eq t‖ ≤ L * Real.sqrt (1 - Real.exp (-2 * B)) :=
  theorem_blf_virtual_tracking hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt hτ
    hθ₁0 hθ₂0 (by simpa [heq0] using hL)

end Papers.arxiv_2309_04839

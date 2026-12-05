module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Bai, Yujie Wang, Xiaogang Xiong,
   Mikhail Svinin, "Safe Adaptive Multi-Agent Coverage Control", arXiv:2306.05187,
   https://arxiv.org/abs/2306.05187. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05187.AdaptiveCBF

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Case Study: Planar Multi-Agent Coverage with Collision Avoidance

This module formalizes the planar multi-agent coverage case study of `arXiv:2306.05187`:

1. **Bivariate normal density function (`bivariateNormalDensity`, `caseDensity`)**:
   the spatial importance density $\phi(x, y)$ with parameters $\sigma_x = \sigma_y = 0.3$ and
   $\mu_x = \mu_y = 1.75$, together with strict positivity (`caseDensity_pos`) and uniform upper
   boundedness (`caseDensity_le`).
2. **Piecewise-linear disturbance signal (`caseDisturbance1D`, `caseDisturbance`)**:
   the five-segment disturbance profile over $[0, T]$ with $T = 30$ and $d_{\max} = 1$, together
   with explicit uniform amplitude bounds (`abs_caseDisturbance1D_le`, `norm_caseDisturbance_le`).
3. **Concrete parameter instantiation and non-vacuity (`caseStudy_collision_avoidance`)**:
   explicit instantiation of the case-study parameters ($N = 11$ Fourier basis functions,
   $r_{\mathrm{safe}} = 0.25$, $\theta = 0.5$, $\alpha = \nu = 0.1$, $\bar{d}_{ij} = 20$,
   $E = 0.2$, $V_z = 10$, $\mu = 2$) and positive adaptation gains $K, Q_j$, proving joint
   satisfiability of all Theorem 1 hypotheses and collision-free separation
   $2 r_{\mathrm{safe}} = 0.5 \le \mathrm{dist}(\bm{p}(t), \bm{z}(t))$ for all $t \ge 0$.

## Main declarations

- `bivariateNormalDensity`, `caseDensity`: bivariate Gaussian spatial density function.
- `caseDensity_pos`, `caseDensity_le`: strict positivity and boundedness of `caseDensity`.
- `caseDisturbance1D`, `caseDisturbance`: piecewise-linear disturbance signal on $\mathbb{R}^2$.
- `abs_caseDisturbance1D_le`, `norm_caseDisturbance_le`: uniform bounds on $[0, 30]$.
- `caseStudy_gain_bounds_valid`, `caseStudy_collision_avoidance`: concrete parameter verification
  and non-vacuous collision-avoidance safety theorem for the planar case study.

## Source correspondence

- `\label{sec:case}`, Eq. for $\phi$: `bivariateNormalDensity`, `caseDensity`,
  `caseDensity_pos`, `caseDensity_le`.
- `\label{sec:case}`, Eq. for $d_x(t) = d_y(t)$: `caseDisturbance1D`, `caseDisturbance`,
  `abs_caseDisturbance1D_le`, `norm_caseDisturbance_le`.
- `\label{sec:case}`, parameter tuple $(n, T, l, r_{\mathrm{safe}}, \theta_i, \bar{d}_{ij}, E,
  V_z, \alpha_i, \nu_i, \mu)$: `caseStudy_gain_bounds_valid`, `caseStudy_collision_avoidance`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2306_05187

/-! ## Bivariate Normal Density Function -/

/-- Bivariate normal density function
$\phi(q) = \frac{1}{2\pi \sigma_x \sigma_y}
\exp\!\left(-\frac{1}{2}\left(\frac{(q_0 - \mu_x)^2}{\sigma_x^2} +
\frac{(q_1 - \mu_y)^2}{\sigma_y^2}\right)\right)$ on $\mathbb{R}^2$. -/
noncomputable def bivariateNormalDensity (σx σy μx μy : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * Real.pi * σx * σy)) *
    Real.exp (-(1 / 2) * (((q 0 - μx) / σx) ^ 2 + ((q 1 - μy) / σy) ^ 2))

/-- Definitional equality for `bivariateNormalDensity`. -/
theorem bivariateNormalDensity_def (σx σy μx μy : ℝ) :
    bivariateNormalDensity σx σy μx μy = fun q ↦
      (1 / (2 * Real.pi * σx * σy)) *
        Real.exp (-(1 / 2) * (((q 0 - μx) / σx) ^ 2 + ((q 1 - μy) / σy) ^ 2)) := by
  unfold bivariateNormalDensity; rfl

/-- Evaluation of `bivariateNormalDensity` at `q`. -/
@[simp, grind =]
theorem bivariateNormalDensity_apply (σx σy μx μy : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    bivariateNormalDensity σx σy μx μy q =
      (1 / (2 * Real.pi * σx * σy)) *
        Real.exp (-(1 / 2) * (((q 0 - μx) / σx) ^ 2 + ((q 1 - μy) / σy) ^ 2)) := by
  unfold bivariateNormalDensity; rfl

/-- Strict positivity of `bivariateNormalDensity` for positive standard deviations `σx, σy > 0`. -/
theorem bivariateNormalDensity_pos {σx σy μx μy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (q : EuclideanSpace ℝ (Fin 2)) :
    0 < bivariateNormalDensity σx σy μx μy q := by
  rw [bivariateNormalDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_pos (by positivity) (Real.exp_pos _)

/-- Uniform upper bound `bivariateNormalDensity σx σy μx μy q ≤ 1 / (2 * π * σx * σy)` for
`σx, σy > 0`. -/
theorem bivariateNormalDensity_le {σx σy μx μy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (q : EuclideanSpace ℝ (Fin 2)) :
    bivariateNormalDensity σx σy μx μy q ≤ 1 / (2 * Real.pi * σx * σy) := by
  rw [bivariateNormalDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_le :
      Real.exp (-(1 / 2) * (((q 0 - μx) / σx) ^ 2 + ((q 1 - μy) / σy) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ ((q 0 - μx) / σx) ^ 2 + ((q 1 - μy) / σy) ^ 2 := by positivity
    linarith
  calc (1 / (2 * Real.pi * σx * σy)) *
        Real.exp (-(1 / 2) * (((q 0 - μx) / σx) ^ 2 + ((q 1 - μy) / σy) ^ 2))
      ≤ (1 / (2 * Real.pi * σx * σy)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 1 / (2 * Real.pi * σx * σy) := mul_one _

/-- Case-study bivariate normal density with $\sigma_x = \sigma_y = 0.3$ and
$\mu_x = \mu_y = 1.75$. -/
noncomputable def caseDensity (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bivariateNormalDensity (3 / 10) (3 / 10) (7 / 4) (7 / 4) q

/-- Definitional equality for `caseDensity`. -/
theorem caseDensity_def :
    caseDensity = bivariateNormalDensity (3 / 10) (3 / 10) (7 / 4) (7 / 4) := by
  unfold caseDensity; rfl

/-- Evaluation of `caseDensity` at `q`. -/
@[simp, grind =]
theorem caseDensity_apply (q : EuclideanSpace ℝ (Fin 2)) :
    caseDensity q = bivariateNormalDensity (3 / 10) (3 / 10) (7 / 4) (7 / 4) q := by
  unfold caseDensity; rfl

/-- `caseDensity` is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem caseDensity_pos (q : EuclideanSpace ℝ (Fin 2)) : 0 < caseDensity q :=
  bivariateNormalDensity_pos (by norm_num) (by norm_num) q

/-- `caseDensity` is uniformly bounded above by `1 / (2 * π * (3 / 10) * (3 / 10))`. -/
theorem caseDensity_le (q : EuclideanSpace ℝ (Fin 2)) :
    caseDensity q ≤ 1 / (2 * Real.pi * (3 / 10) * (3 / 10)) :=
  bivariateNormalDensity_le (by norm_num) (by norm_num) q

/-! ## Piecewise-Linear Disturbance Signal -/

/-- One-dimensional piecewise-linear disturbance profile `d_x(t) = d_y(t)` over `[0, T]` with
amplitude parameter `dMax` and horizon `T`. -/
noncomputable def caseDisturbance1D (dMax T t : ℝ) : ℝ :=
  if t < T / 6 then (dMax / 2) * t
  else if t < T / 3 then dMax * t
  else if t < 2 * T / 3 then (dMax / 2) * (T / 2 - t)
  else if t < 5 * T / 6 then -dMax
  else (dMax / 2) * (t - T)

/-- Definitional equality for `caseDisturbance1D`. -/
theorem caseDisturbance1D_def (dMax T : ℝ) :
    caseDisturbance1D dMax T = fun t ↦
      if t < T / 6 then (dMax / 2) * t
      else if t < T / 3 then dMax * t
      else if t < 2 * T / 3 then (dMax / 2) * (T / 2 - t)
      else if t < 5 * T / 6 then -dMax
      else (dMax / 2) * (t - T) := by
  unfold caseDisturbance1D; rfl

/-- Two-dimensional case-study disturbance vector $\bm{d}_i(t) = [d_x(t), d_y(t)]^\top$ with
$d_{\max} = 1$ and $T = 30$. -/
noncomputable def caseDisturbance (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[caseDisturbance1D 1 30 t, caseDisturbance1D 1 30 t]

/-- Definitional equality for `caseDisturbance`. -/
theorem caseDisturbance_def :
    caseDisturbance = fun t ↦ !₂[caseDisturbance1D 1 30 t, caseDisturbance1D 1 30 t] := by
  unfold caseDisturbance; rfl

/-- Evaluation of `caseDisturbance` at `t`. -/
@[simp, grind =]
theorem caseDisturbance_apply (t : ℝ) :
    caseDisturbance t = !₂[caseDisturbance1D 1 30 t, caseDisturbance1D 1 30 t] := by
  unfold caseDisturbance; rfl

/-- Uniform magnitude bound `|caseDisturbance1D 1 30 t| ≤ 10` for all `t ∈ [0, 30]`. -/
theorem abs_caseDisturbance1D_le {t : ℝ} (ht0 : 0 ≤ t) (ht30 : t ≤ 30) :
    |caseDisturbance1D 1 30 t| ≤ 10 := by
  rw [caseDisturbance1D_def]
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · norm_num
  · rw [abs_le]; constructor <;> linarith

/-- Euclidean norm bound `‖caseDisturbance t‖ ≤ 10 * Real.sqrt 2` for all `t ∈ [0, 30]`. -/
theorem norm_caseDisturbance_le {t : ℝ} (ht0 : 0 ≤ t) (ht30 : t ≤ 30) :
    ‖caseDisturbance t‖ ≤ 10 * Real.sqrt 2 := by
  have h1 := abs_caseDisturbance1D_le ht0 ht30
  have hsq : ‖caseDisturbance t‖ ^ 2 ≤ (10 * Real.sqrt 2) ^ 2 := by
    rw [caseDisturbance_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    have hsq1 : |caseDisturbance1D 1 30 t| ^ 2 ≤ 10 ^ 2 :=
      sq_le_sq₀ (abs_nonneg _) (by norm_num) |>.mpr h1
    have hsqrt : (10 * Real.sqrt 2) ^ 2 = 200 := by
      calc (10 * Real.sqrt 2) ^ 2 = 100 * Real.sqrt 2 ^ 2 := by ring
        _ = 100 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 200 := by norm_num
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ## Concrete Parameter Instantiation and Non-Vacuous Safety Guarantee -/

/-- Verification that the concrete case-study parameters ($N = 11$, $r_{\mathrm{safe}} = 0.25$,
$\alpha = 0.1$, $\bar{d}_j = 20$, initial separation $\|\bm{p}_0 - \bm{z}_0\| = 1$, initial
zero parameter estimates, $K = 1/4$, $Q_j = 1/12000$) satisfy the gain bounds and initial
safety conditions of Theorem 1. -/
theorem caseStudy_gain_bounds_valid :
    let p0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let z0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let rSafe : ℝ := 1 / 4
    let α : ℝ := 1 / 10
    let K : ℝ := 1 / 4
    let Q : Fin 11 → ℝ := fun _ ↦ 1 / 12000
    let dBar : Fin 11 → ℝ := fun _ ↦ 20
    2 * rSafe ≤ dist p0 z0 ∧
      K ≤ collisionBarrier rSafe p0 z0 / (2 * (|(0 : ℝ)| + thetaBar α) ^ 2) ∧
      ∀ j : Fin 11,
        Q j ≤ collisionBarrier rSafe p0 z0 /
          (2 * (11 : ℝ) * (‖(0 : EuclideanSpace ℝ (Fin 2))‖ + dBar j) ^ 2) := by
  dsimp only
  have hdist : dist (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hcol :
      collisionBarrier (1 / 4) (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = 3 / 4 := by
    rw [collisionBarrier_apply, ← dist_eq_norm, hdist]
    norm_num
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · rw [hdist]; norm_num
  · rw [hcol, thetaBar_apply]; norm_num
  · rw [hcol, norm_zero]; norm_num

/-- Non-vacuous collision-avoidance safety guarantee on the planar Section IV case-study system:
with $N = 11$ Fourier basis functions, $T = 30$, $r_{\mathrm{safe}} = 0.25$, $\theta = 0.5$,
$\alpha = \nu = 0.1$, $\bar{d}_{ij} = 20$, $E = 0.2$, $V_z = 10$, $\mu = 2$, $K = 1/4$,
$Q_j = 1/12000$, initial positions $\bm{p}(0) = [1, 0]^\top$, $\bm{z}(0) = [0, 0]^\top$, and zero
initial parameter estimates, any admissible `adaptiveCBFSet` controller guarantees
$2 r_{\mathrm{safe}} = 0.5 \le \mathrm{dist}(\bm{p}(t), \bm{z}(t))$ for all $t \ge 0$. -/
theorem caseStudy_collision_avoidance
    {p z u eps dz : ℝ → EuclideanSpace ℝ (Fin 2)} {thetaHat : ℝ → ℝ}
    {dStar : Fin 11 → EuclideanSpace ℝ (Fin 2)}
    {dHat : ℝ → Fin 11 → EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 = !₂[1, 0]) (hz0 : z 0 = !₂[0, 0])
    (htheta0 : thetaHat 0 = 0) (hdHat0 : ∀ j : Fin 11, dHat 0 j = 0)
    (hdStar : ∀ j : Fin 11, ‖dStar j‖ ≤ 20)
    (heps : ∀ t ≥ 0, ‖eps t‖ ≤ 1 / 5)
    (hdz : ∀ t ≥ 0, ‖dz t‖ ≤ 10)
    (hp : ∀ t ≥ 0, HasDerivAt p ((1 / 2 : ℝ) • u t + fatApprox 30 dStar t + eps t) t)
    (hz : ∀ t ≥ 0, HasDerivAt z (dz t) t)
    (htheta : ∀ t ≥ 0,
      HasDerivAt thetaHat
        (thetaUpdateRHS (1 / 10) (1 / 4) 2 ((2 : ℝ) • (p t - z t)) (u t) (thetaHat t)) t)
    (hdHat : ∀ j : Fin 11, ∀ t ≥ 0,
      HasDerivAt (fun s ↦ dHat s j)
        (distWeightUpdateRHS 20 (1 / 10) (1 / 12000) 2 30 (j.1 + 1) t
          ((2 : ℝ) • (p t - z t)) (dHat t j)) t)
    (hu : ∀ t ≥ 0,
      u t ∈ adaptiveCBFSet 30 (1 / 10) 2 (1 / 5) 10 (1 / 4)
        (fun _ ↦ 1 / 12000) (fun _ ↦ 20)
        (collisionBarrier (1 / 4) (p t) (z t))
        ((2 : ℝ) • (p t - z t)) ((-2 : ℝ) • (p t - z t)) (thetaHat t) (dHat t) t) :
    ∀ t ≥ 0, 1 / 2 ≤ dist (p t) (z t) := by
  obtain ⟨hdist0, hK0, hQ0⟩ := caseStudy_gain_bounds_valid
  have hdist0' : 2 * (1 / 4 : ℝ) ≤ dist (p 0) (z 0) := by
    rw [hp0, hz0]; exact hdist0
  have hK_bound :
      (1 / 4 : ℝ) ≤ collisionBarrier (1 / 4) (p 0) (z 0) /
        (2 * (|thetaHat 0| + thetaBar (1 / 10)) ^ 2) := by
    rw [hp0, hz0, htheta0]; exact hK0
  have hQ_bound : ∀ j : Fin 11,
      (1 / 12000 : ℝ) ≤ collisionBarrier (1 / 4) (p 0) (z 0) /
        (2 * (11 : ℝ) * (‖dHat 0 j‖ + 20) ^ 2) := by
    intro j
    rw [hp0, hz0, hdHat0 j]
    exact hQ0 j
  have hsafe := theorem1_collision_avoidance
    (rSafe := 1 / 4) (T := 30) (α := 1 / 10) (ν := 1 / 10) (μ := 2)
    (E_bound := 1 / 5) (Vz := 10) (K := 1 / 4) (θ := 1 / 2)
    (Q := fun _ ↦ 1 / 12000) (dBar := fun _ ↦ 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    ⟨by norm_num, by norm_num⟩ hdStar heps hdz hdist0' hK_bound hQ_bound
    (by rw [htheta0]; norm_num) hp hz htheta hdHat hu
  intro t ht
  linarith [hsafe t ht]

end Papers.arxiv_2306_05187

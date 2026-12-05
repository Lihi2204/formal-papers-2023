module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikhail Karapetyants and Szilárd Csaba László, "A Nesterov type algorithm with double Tikhonov
regularization: fast convergence of the function values and strong convergence to the minimal norm
solution", arXiv:2308.05056 (v1, 2023-08-09), https://arxiv.org/abs/2308.05056. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.TikhonovSmooth
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_05056.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Double Tikhonov Regularized Inertial Algorithm: Lyapunov Descent and Strong Convergence

Tikhonov-regularized modified descent inequality, discrete Lyapunov energy $E_k$, one-step and
integrated Lyapunov descent inequalities, Stolz–Cesàro energy decay $E_k = o(q_k^2 \varepsilon_k)$,
strong convergence of the iterates $(x_k)$ and $(y_k)$ to the minimal-norm minimizer of $f$,
and asymptotic convergence rates for function values, discrete velocity, and gradients.

## Main declarations

- **Tikhonov step inequality (`Papers.arxiv_2308_05056`)**:
  `tikhonovQuadObj_step_le`.
- **Discrete Lyapunov energy and descent (`Papers.arxiv_2308_05056`)**:
  `lyapunovEnergy`, `lyapunovEnergy_def`, `lyapunovEnergy_nonneg`,
  `lyapunovEnergy_step_le`, `lyapunovEnergy_pi_step_le`, `lyapunovEnergy_pi_sum_le`,
  `tendsto_lyapunovEnergy_div_sq_mul_eps`.
- **Strong convergence and asymptotic rates (`Papers.arxiv_2308_05056`)**:
  `isLittleO_tikhonovQuadObj_sub_tikhonovMin`, `tendsto_doubleTikhonovX_minNormMinimizer`,
  `isBigO_sub_min_doubleTikhonovX`, `isLittleO_doubleTikhonovX_sub_prev`,
  `isLittleO_doubleTikhonovX_sub_Y`, `tendsto_doubleTikhonovY_minNormMinimizer`,
  `isLittleO_grad_doubleTikhonovY`, `isLittleO_grad_doubleTikhonovX`,
  `isBigO_sub_min_doubleTikhonovY`, `strongConvergence`.

## Source correspondence

From `mksl-final.tex` (arXiv:2308.05056):
- Section 2 (`lines 193–276`):
  - `\label{descent}`: `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`.
  - `\label{gradLineq}`: `TauCeti.HasLipschitzGrad.bregman_ge_div_two_mul_of_convexOn`.
  - `\label{moddesc}` (`\eqref{f3}`, `\eqref{f4}`):
    `TauCeti.HasLipschitzGrad.apply_sub_smul_le_of_convexOn`,
    `TauCeti.HasLipschitzGrad.apply_sub_smul_le_half_of_le_one_div`,
    `TauCeti.HasLipschitzGrad.apply_sub_smul_le_half_of_convexOn`.
  - Tikhonov minimizer properties (`line 244`, `\eqref{fontos0}`, `\eqref{lfos}`, `\eqref{fontos2}`,
    `\eqref{fontos3}`, `\eqref{fontos5}`):
    `Optimization.tendsto_tikhonovMin_minNormMinimizer`,
    `Optimization.norm_tikhonovMin_le_minNormMinimizer`,
    `Optimization.tikhonovGrad_tikhonovMin_eq_zero`,
    `Optimization.norm_tikhonovMin_sub_le_min`,
    `Optimization.tikhonovQuadObj_sub_ge_inner_add_half`,
    `Optimization.tikhonovQuadObj_sub_ge_half_of_isMin`,
    `Optimization.sub_le_tikhonovQuadObj_sub_add_half`.
  - `\eqref{tf4}`: `tikhonovQuadObj_step_le`.
- Section 3 (`lines 315–514`):
  - Discrete Lyapunov energy (`line 433`): `lyapunovEnergy`.
  - `\eqref{trightfourth}`: `lyapunovEnergy_step_le`.
  - `\eqref{trightfifth}`: `lyapunovEnergy_pi_step_le`.
  - `\eqref{trightsixth}`: `lyapunovEnergy_pi_sum_le`.
  - Stolz–Cesàro energy decay (`lines 456–474`): `tendsto_lyapunovEnergy_div_sq_mul_eps`.
  - `\label{strongconvergence}`: `strongConvergence` and component theorems
    `isLittleO_tikhonovQuadObj_sub_tikhonovMin`, `tendsto_doubleTikhonovX_minNormMinimizer`,
    `isBigO_sub_min_doubleTikhonovX`, `isLittleO_doubleTikhonovX_sub_prev`,
    `isLittleO_doubleTikhonovX_sub_Y`, `tendsto_doubleTikhonovY_minNormMinimizer`,
    `isLittleO_grad_doubleTikhonovY`, `isLittleO_grad_doubleTikhonovX`,
    `isBigO_sub_min_doubleTikhonovY`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_05056

/-! ### Section 2: Tikhonov-Regularized Modified Descent -/

section TikhonovStep

/-- Modified descent inequality for the Tikhonov-regularized objective `tikhonovQuadObj f ε` when
`0 ≤ ε`, `f` is convex on `Set.univ` with `L`-Lipschitz gradient `g`, `0 < s`, `0 < L + ε`,
and `s ≤ 1 / (L + ε)`. -/
theorem tikhonovQuadObj_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L s ε : ℝ} {f : H → ℝ} {g : H → H} (hε : 0 ≤ ε) (hf : ConvexOn ℝ Set.univ f)
    (h : TauCeti.HasLipschitzGrad L f g) (hs : 0 < s) (hLε : 0 < L + ε)
    (hsL : s ≤ 1 / (L + ε)) (x y : H) :
    Optimization.tikhonovQuadObj f ε (y - s • Optimization.tikhonovGrad g ε y) ≤
      Optimization.tikhonovQuadObj f ε x + ⟪Optimization.tikhonovGrad g ε y, y - x⟫_ℝ -
        s / 2 * ‖Optimization.tikhonovGrad g ε y‖ ^ 2 -
        s / 2 * ‖Optimization.tikhonovGrad g ε y - Optimization.tikhonovGrad g ε x‖ ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (Optimization.tikhonovQuadObj f ε) :=
    strongConvexOn_zero.mp ((Optimization.strongConvexOn_tikhonovQuadObj ε hf).mono hε)
  have hsmooth :
      TauCeti.HasLipschitzGrad (L + ε)
        (Optimization.tikhonovQuadObj f ε) (Optimization.tikhonovGrad g ε) :=
    Optimization.hasLipschitzGrad_tikhonovQuadObj h hε
  exact hsmooth.apply_sub_smul_le_half_of_le_one_div hLε hconv hs hsL x y

end TikhonovStep

/-! ### Section 3: Discrete Lyapunov Energy and One-Step Descent -/

section LyapunovEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete Lyapunov energy
$E_k := (p_k + q_k)(f_{k+1}(x_{k+1}) - f_{k+1}(\bar{x}_{k+1})) + \|\eta_{k+1} - x^*\|^2$
where $f_{k+1}$ is the Tikhonov-regularized objective at parameter $\varepsilon_{k+1}$,
$\bar{x}_{k+1}$ is its minimizer, and $x^*$ is the minimal-norm minimizer of $f$. -/
noncomputable def lyapunovEnergy (f : H → ℝ) (s : ℝ) (ε q : ℕ → ℝ) (x y : ℕ → H) (k : ℕ) :
    ℝ :=
  (lyapunovP s ε q k + q k) *
      (Optimization.tikhonovQuadObj f (ε (k + 1)) (x (k + 1)) -
        Optimization.tikhonovQuadObj f (ε (k + 1)) (Optimization.tikhonovMin f (ε (k + 1)))) +
    ‖lyapunovEta s ε q x y (k + 1) - Optimization.minNormMinimizer f‖ ^ 2

/-- Definitional expansion of `lyapunovEnergy`. -/
theorem lyapunovEnergy_def (f : H → ℝ) (s : ℝ) (ε q : ℕ → ℝ) (x y : ℕ → H) (k : ℕ) :
    lyapunovEnergy f s ε q x y k =
      (lyapunovP s ε q k + q k) *
          (Optimization.tikhonovQuadObj f (ε (k + 1)) (x (k + 1)) -
            Optimization.tikhonovQuadObj f (ε (k + 1)) (Optimization.tikhonovMin f (ε (k + 1)))) +
        ‖lyapunovEta s ε q x y (k + 1) - Optimization.minNormMinimizer f‖ ^ 2 := rfl

section Complete

variable [CompleteSpace H]

/-- Nonnegativity of `lyapunovEnergy` when $s > 0$, $\varepsilon_{k+1} > 0$, and $f$ is convex and
$L$-smooth. -/
theorem lyapunovEnergy_nonneg {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ} {x y : ℕ → H}
    {k : ℕ} (hs : 0 < s) (hε : 0 < ε (k + 1)) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) :
    0 ≤ lyapunovEnergy f s ε q x y k := by
  rw [lyapunovEnergy_def, lyapunovP_add_q]
  have hw_nn : 0 ≤ (1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) := by positivity
  have hobj_nn :
      0 ≤ Optimization.tikhonovQuadObj f (ε (k + 1)) (x (k + 1)) -
        Optimization.tikhonovQuadObj f (ε (k + 1)) (Optimization.tikhonovMin f (ε (k + 1))) :=
    sub_nonneg.mpr (Optimization.isMinOn_tikhonovMin hε hf_conv hf_smooth (Set.mem_univ _))
  exact add_nonneg (mul_nonneg hw_nn hobj_nn) (sq_nonneg _)

private lemma weighted_tikhonovQuadObj_step_le {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ k : ℕ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hε_pos : ∀ j ≥ 1, 0 < ε j) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hk2 : 2 ≤ k) (hk₀ : k₀ ≤ k) (hk₂ : k₂ + 1 ≤ k) (h1_curr : 0 < 1 - s * ε k) :
    (lyapunovP s ε q k + q k) *
        (Optimization.tikhonovQuadObj f (ε (k + 1))
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ (k + 1)) -
          Optimization.tikhonovQuadObj f (ε (k + 1)) (Optimization.tikhonovMin f (ε (k + 1)))) -
      (lyapunovP s ε q (k - 1) + q (k - 1)) *
        (Optimization.tikhonovQuadObj f (ε k)
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))) +
      (lyapunovP s ε q (k - 1) + q (k - 1)) * (s / q (k - 1)) *
        (Optimization.tikhonovQuadObj f (ε k)
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
          Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))) ≤
      q k * ε k *
          ⟪Optimization.minNormMinimizer f,
            Optimization.minNormMinimizer f - Optimization.tikhonovMin f (ε (k + 1))⟫_ℝ +
        (lyapunovP s ε q k + q k) * ((ε k - ε (k + 1)) / 2) *
          ‖Optimization.tikhonovMin f (ε (k + 1))‖ ^ 2 +
        ⟪Optimization.tikhonovGrad g (ε k)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k),
          (lyapunovP s ε q k + q k) •
              doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k -
            lyapunovP s ε q k •
              doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k +
            ((s * ε k - 1) * q k) • Optimization.minNormMinimizer f -
            (s / 2 * (lyapunovP s ε q k + q k)) • Optimization.tikhonovGrad g (ε k)
              (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k)⟫_ℝ := by
  set x := doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set y := doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set xStar := Optimization.minNormMinimizer f
  set grad_k := Optimization.tikhonovGrad g (ε k) (y k)
  have hs : 0 < s := hS.1
  have hk1 : 1 ≤ k := by omega
  have hεk_pos : 0 < ε k := hε_pos k hk1
  have hpk_nn : 0 ≤ lyapunovP s ε q k := lyapunovP_nonneg hs hQ (by omega) h1_curr
  have hqk_pos : 0 < q k := q_pos_of_Q hs hQ (by omega) h1_curr
  have hpqk_nn : 0 ≤ lyapunovP s ε q k + q k := add_nonneg hpk_nn hqk_pos.le
  have hx_next : x (k + 1) = y k - s • grad_k := by
    have h := doubleTikhonovX_succ_eq_tikhonovGrad g s (inertialParam s ε q)
      (tikhonovParamC s ε q) ε x₀ x₁ hk1
    simpa only [grad_k, Optimization.tikhonovGrad_def] using h
  have hstep_x := tikhonovQuadObj_step_le hεk_pos.le hf_conv hf_smooth hs
    (hS.2 k hk₀).1 (hS.2 k hk₀).2 (x k) (y k)
  have hstep_xs := tikhonovQuadObj_step_le hεk_pos.le hf_conv hf_smooth hs
    (hS.2 k hk₀).1 (hS.2 k hk₀).2 xStar (y k)
  rw [← hx_next] at hstep_x hstep_xs
  have hgxStar : g xStar = 0 := hf_smooth.grad_eq_zero_of_isMin
    (Optimization.isMinOn_minNormMinimizer hf_conv hf_smooth.continuous hf_argmin)
  have htgrad_xs : Optimization.tikhonovGrad g (ε k) xStar = ε k • xStar := by
    rw [Optimization.tikhonovGrad_def, hgxStar, zero_add]
  have hstep_x' : Optimization.tikhonovQuadObj f (ε k) (x (k + 1)) ≤
      Optimization.tikhonovQuadObj f (ε k) (x k) + ⟪grad_k, y k - x k⟫_ℝ -
        s / 2 * ‖grad_k‖ ^ 2 := by
    linarith [show 0 ≤ s / 2 * ‖grad_k - Optimization.tikhonovGrad g (ε k) (x k)‖ ^ 2 by positivity]
  have hnorm_diff : ‖grad_k - ε k • xStar‖ ^ 2 =
      ‖grad_k‖ ^ 2 - 2 * ε k * ⟪grad_k, xStar⟫_ℝ + ε k ^ 2 * ‖xStar‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hεk_pos.le, real_inner_smul_right,
      mul_pow]; ring
  have hstep_xs' : Optimization.tikhonovQuadObj f (ε k) (x (k + 1)) ≤
      Optimization.tikhonovQuadObj f (ε k) xStar + ⟪grad_k, y k - xStar⟫_ℝ +
        s * ε k * ⟪grad_k, xStar⟫_ℝ - s / 2 * ‖grad_k‖ ^ 2 := by
    rw [htgrad_xs, hnorm_diff] at hstep_xs
    linarith [show 0 ≤ s / 2 * ‖grad_k‖ ^ 2 by positivity,
      show 0 ≤ s / 2 * (ε k ^ 2 * ‖xStar‖ ^ 2) by positivity]
  have hcomb : (lyapunovP s ε q k + q k) * Optimization.tikhonovQuadObj f (ε k) (x (k + 1)) -
      lyapunovP s ε q k * Optimization.tikhonovQuadObj f (ε k) (x k) -
      q k * Optimization.tikhonovQuadObj f (ε k) xStar ≤
        ⟪grad_k, (lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k +
          ((s * ε k - 1) * q k) • xStar - (s / 2 * (lyapunovP s ε q k + q k)) • grad_k⟫_ℝ := by
    have hp := mul_le_mul_of_nonneg_left hstep_x' hpk_nn
    have hq := mul_le_mul_of_nonneg_left hstep_xs' hqk_pos.le
    have hinner : ⟪grad_k, (lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k +
        ((s * ε k - 1) * q k) • xStar - (s / 2 * (lyapunovP s ε q k + q k)) • grad_k⟫_ℝ =
        lyapunovP s ε q k * ⟪grad_k, y k - x k⟫_ℝ +
          q k * (⟪grad_k, y k - xStar⟫_ℝ + s * ε k * ⟪grad_k, xStar⟫_ℝ) -
          (lyapunovP s ε q k + q k) * (s / 2 * ‖grad_k‖ ^ 2) := by
      rw [inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq]; ring
    rw [hinner]; linarith
  have hε_step : ε (k + 1) ≤ ε k := hε_anti hk1 (by omega : 1 ≤ k + 1) (by omega)
  have hobj_mono : Optimization.tikhonovQuadObj f (ε (k + 1)) (x (k + 1)) ≤
      Optimization.tikhonovQuadObj f (ε k) (x (k + 1)) := by
    rw [Optimization.tikhonovQuadObj_def, Optimization.tikhonovQuadObj_def]
    linarith [show 0 ≤ (ε k - ε (k + 1)) / 2 * ‖x (k + 1)‖ ^ 2 by positivity]
  have hw_mono := mul_le_mul_of_nonneg_left hobj_mono hpqk_nn
  have hmin_k : Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k)) ≤
      Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε (k + 1))) :=
    Optimization.isMinOn_tikhonovMin hεk_pos hf_conv hf_smooth (Set.mem_univ _)
  have hp_term :
      lyapunovP s ε q k * ((ε (k + 1) - ε k) / 2 * ‖Optimization.tikhonovMin f (ε (k + 1))‖ ^ 2) ≤
        lyapunovP s ε q k *
          (Optimization.tikhonovQuadObj f (ε (k + 1)) (Optimization.tikhonovMin f (ε (k + 1))) -
            Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))) := by
    refine mul_le_mul_of_nonneg_left ?_ hpk_nn
    rw [Optimization.tikhonovQuadObj_def, Optimization.tikhonovQuadObj_def] at hmin_k ⊢; linarith
  have hq_lb : -(ε k * ⟪xStar, xStar - Optimization.tikhonovMin f (ε (k + 1))⟫_ℝ) +
      (ε (k + 1) - ε k) / 2 * ‖Optimization.tikhonovMin f (ε (k + 1))‖ ^ 2 ≤
        Optimization.tikhonovQuadObj f (ε (k + 1)) (Optimization.tikhonovMin f (ε (k + 1))) -
          Optimization.tikhonovQuadObj f (ε k) xStar := by
    have hsub := Optimization.tikhonovQuadObj_sub_ge_inner_add_half (ε := ε k) hf_conv hf_smooth
      xStar (Optimization.tikhonovMin f (ε (k + 1)))
    rw [htgrad_xs, real_inner_smul_left] at hsub
    have hin : ⟪xStar, Optimization.tikhonovMin f (ε (k + 1)) - xStar⟫_ℝ =
        -⟪xStar, xStar - Optimization.tikhonovMin f (ε (k + 1))⟫_ℝ := by
      rw [show Optimization.tikhonovMin f (ε (k + 1)) - xStar =
        -(xStar - Optimization.tikhonovMin f (ε (k + 1))) by abel, inner_neg_right]
    rw [hin] at hsub
    rw [Optimization.tikhonovQuadObj_def, Optimization.tikhonovQuadObj_def] at hsub ⊢
    linarith [show 0 ≤ ε k / 2 * ‖xStar - Optimization.tikhonovMin f (ε (k + 1))‖ ^ 2 by positivity]
  have hq_term := mul_le_mul_of_nonneg_left hq_lb hqk_pos.le
  have hmin_xk : 0 ≤ Optimization.tikhonovQuadObj f (ε k) (x k) -
      Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k)) :=
    sub_nonneg.mpr (Optimization.isMinOn_tikhonovMin hεk_pos hf_conv hf_smooth (Set.mem_univ _))
  have hp_sub := mul_le_mul_of_nonneg_right (lyapunovP_sub_ge hs hQ hk₂) hmin_xk
  linarith

/-- One-step discrete Lyapunov descent inequality `\eqref{trightfourth}`:
for all $k \ge \max(k_0, k_2 + 1, 2)$ with $1 - s \varepsilon_{k-1}, 1 - s \varepsilon_k,
1 - s \varepsilon_{k+1} > 0$,
$E_k - E_{k-1} + \frac{s}{q_{k-1}} E_{k-1} \le \frac{s}{q_{k-1}} \|x^*\|^2
+ q_k \varepsilon_k \langle x^*, x^* - \bar{x}_{k+1} \rangle
+ (p_k + q_k) \frac{\varepsilon_k - \varepsilon_{k+1}}{2} \|\bar{x}_{k+1}\|^2$. -/
theorem lyapunovEnergy_step_le {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ k : ℕ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hε_pos : ∀ j ≥ 1, 0 < ε j) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hk2 : 2 ≤ k) (hk₀ : k₀ ≤ k) (hk₂ : k₂ + 1 ≤ k)
    (h1_prev : 0 < 1 - s * ε (k - 1)) (h1_curr : 0 < 1 - s * ε k)
    (h1_next : 0 < 1 - s * ε (k + 1)) :
    lyapunovEnergy f s ε q
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
          (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) k -
        lyapunovEnergy f s ε q
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
          (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) (k - 1) +
        (s / q (k - 1)) *
          lyapunovEnergy f s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) (k - 1) ≤
      (s / q (k - 1)) * ‖Optimization.minNormMinimizer f‖ ^ 2 +
        q k * ε k *
          ⟪Optimization.minNormMinimizer f,
            Optimization.minNormMinimizer f - Optimization.tikhonovMin f (ε (k + 1))⟫_ℝ +
        (lyapunovP s ε q k + q k) * ((ε k - ε (k + 1)) / 2) *
          ‖Optimization.tikhonovMin f (ε (k + 1))‖ ^ 2 := by
  have hs : 0 < s := hS.1
  have hqprev : s < q (k - 1) :=
    lt_q_of_Q hs hQ (by omega : k₂ ≤ k - 1) h1_prev (hε_pos (k - 1) (by omega))
  have hqk : s < q k := lt_q_of_Q hs hQ (by omega : k₂ ≤ k) h1_curr (hε_pos k (by omega))
  have hqk1 : s < q (k + 1) :=
    lt_q_of_Q hs hQ (by omega : k₂ ≤ k + 1) h1_next (hε_pos (k + 1) (by omega))
  have hη_succ :=
    doubleTikhonov_lyapunovEta_succ g x₀ x₁ hs (by omega : 1 ≤ k) h1_curr h1_next hqprev hqk hqk1
  have hinner := inner_grad_lyapunovEta_le (Optimization.minNormMinimizer f) hs hqprev h1_curr
    (lt_trans hs hqk) hη_succ
  have hobj := weighted_tikhonovQuadObj_step_le x₀ x₁ hf_conv hf_smooth hf_argmin hS hQ hε_pos
    hε_anti hk2 hk₀ hk₂ h1_curr
  have hkm1 : (k - 1) + 1 = k := by omega
  rw [Optimization.tikhonovGrad_def] at hobj
  rw [lyapunovEnergy_def, lyapunovEnergy_def, hkm1]
  change _ ≤ _ at hinner
  change _ ≤ _ at hobj
  linarith

/-- Weighted discrete Lyapunov step inequality `\eqref{trightfifth}`: multiplying
`lyapunovEnergy_step_le` by $\pi_k := \mathrm{lyapunovPi}\ s\ q\ \bar{k}\ k$ for $k > \bar{k}$. -/
theorem lyapunovEnergy_pi_step_le {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ kbar k : ℕ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hε_pos : ∀ j ≥ 1, 0 < ε j) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hkbar2 : 2 ≤ kbar) (hkbar₀ : k₀ ≤ kbar) (hkbar₂ : k₂ + 1 ≤ kbar)
    (h1 : ∀ j ≥ kbar - 1, 0 < 1 - s * ε j) (hk : kbar < k) :
    lyapunovPi s q kbar k *
          lyapunovEnergy f s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) k -
        lyapunovPi s q kbar (k - 1) *
          lyapunovEnergy f s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) (k - 1) ≤
      (lyapunovPi s q kbar k - lyapunovPi s q kbar (k - 1)) *
          ‖Optimization.minNormMinimizer f‖ ^ 2 +
        q k * ε k * lyapunovPi s q kbar k *
          ⟪Optimization.minNormMinimizer f,
            Optimization.minNormMinimizer f - Optimization.tikhonovMin f (ε (k + 1))⟫_ℝ +
        (lyapunovP s ε q k + q k) * ((ε k - ε (k + 1)) / 2) * lyapunovPi s q kbar k *
          ‖Optimization.tikhonovMin f (ε (k + 1))‖ ^ 2 := by
  set x := doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set y := doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  have hs : 0 < s := hS.1
  have hq_ge : ∀ i ≥ kbar, 2 * s ≤ q (i - 1) := fun i hi ↦
    two_mul_le_q_of_Q hs hQ (by omega) (h1 (i - 1) (by omega)) (hε_pos (i - 1) (by omega))
  have hpi_pos : 0 < lyapunovPi s q kbar k := lyapunovPi_pos hs hq_ge k
  have hpi_diff := lyapunovPi_sub_prev hs hq_ge hk
  have hstep := lyapunovEnergy_step_le x₀ x₁ hf_conv hf_smooth hf_argmin hS hQ hε_pos hε_anti
    (by omega : 2 ≤ k) (by omega : k₀ ≤ k) (by omega : k₂ + 1 ≤ k)
    (h1 (k - 1) (by omega)) (h1 k (by omega)) (h1 (k + 1) (by omega))
  have hmul := mul_le_mul_of_nonneg_left hstep hpi_pos.le
  have hE_lhs :
      lyapunovPi s q kbar k * lyapunovEnergy f s ε q x y k -
          lyapunovPi s q kbar (k - 1) * lyapunovEnergy f s ε q x y (k - 1) =
        lyapunovPi s q kbar k *
          (lyapunovEnergy f s ε q x y k - lyapunovEnergy f s ε q x y (k - 1) +
            (s / q (k - 1)) * lyapunovEnergy f s ε q x y (k - 1)) := by
    linear_combination (lyapunovEnergy f s ε q x y (k - 1)) * hpi_diff
  have hxs_rhs :
      (lyapunovPi s q kbar k - lyapunovPi s q kbar (k - 1)) *
          ‖Optimization.minNormMinimizer f‖ ^ 2 =
        lyapunovPi s q kbar k * ((s / q (k - 1)) * ‖Optimization.minNormMinimizer f‖ ^ 2) := by
    linear_combination (‖Optimization.minNormMinimizer f‖ ^ 2) * hpi_diff
  dsimp only [x, y] at hE_lhs
  rw [hE_lhs, hxs_rhs]
  linarith

/-- Telescoped discrete Lyapunov upper bound `\eqref{trightsixth}` for all $n \ge \bar{k}$. -/
theorem lyapunovEnergy_pi_sum_le {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ kbar n : ℕ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hε_pos : ∀ j ≥ 1, 0 < ε j) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hkbar2 : 2 ≤ kbar) (hkbar₀ : k₀ ≤ kbar) (hkbar₂ : k₂ + 1 ≤ kbar)
    (h1 : ∀ j ≥ kbar - 1, 0 < 1 - s * ε j) (hn : kbar ≤ n) :
    lyapunovPi s q kbar n *
        lyapunovEnergy f s ε q
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
          (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) n ≤
      lyapunovPi s q kbar n * ‖Optimization.minNormMinimizer f‖ ^ 2 +
        (∑ j ∈ Finset.range (n - kbar),
          q (kbar + j + 1) * ε (kbar + j + 1) * lyapunovPi s q kbar (kbar + j + 1) *
            ⟪Optimization.minNormMinimizer f,
              Optimization.minNormMinimizer f - Optimization.tikhonovMin f (ε (kbar + j + 2))⟫_ℝ) +
        (∑ j ∈ Finset.range (n - kbar),
          (lyapunovP s ε q (kbar + j + 1) + q (kbar + j + 1)) *
            ((ε (kbar + j + 1) - ε (kbar + j + 2)) / 2) *
            lyapunovPi s q kbar (kbar + j + 1) *
            ‖Optimization.tikhonovMin f (ε (kbar + j + 2))‖ ^ 2) +
        lyapunovPi s q kbar kbar *
          lyapunovEnergy f s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) kbar := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have hs : 0 < s := hS.1
  have hq_ge : ∀ i ≥ kbar, 2 * s ≤ q (i - 1) := fun i hi ↦
    two_mul_le_q_of_Q hs hQ (by omega) (h1 (i - 1) (by omega)) (hε_pos (i - 1) (by omega))
  induction m with
  | zero =>
    have hpi_nn : 0 ≤ lyapunovPi s q kbar kbar := (lyapunovPi_pos hs hq_ge kbar).le
    have hxs_nn : 0 ≤ lyapunovPi s q kbar kbar * ‖Optimization.minNormMinimizer f‖ ^ 2 :=
      mul_nonneg hpi_nn (sq_nonneg _)
    simp only [add_zero, Finset.range_zero, Finset.sum_empty]
    linarith
  | succ m ihm =>
    have ihm' := ihm (by omega)
    have hstep := lyapunovEnergy_pi_step_le (k := kbar + m + 1) x₀ x₁ hf_conv hf_smooth
      hf_argmin hS hQ hε_pos hε_anti hkbar2 hkbar₀ hkbar₂ h1 (by omega)
    have hsub : (kbar + m + 1) - 1 = kbar + m := by omega
    have hadd1 : kbar + (m + 1) = kbar + m + 1 := by omega
    have hadd2 : kbar + m + 1 + 1 = kbar + m + 2 := by omega
    rw [hsub, hadd2] at hstep
    rw [hadd1, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

end Complete

end LyapunovEnergy

/-! ### Section 3: Stolz–Cesàro Energy Decay `E_n = o(q_n^2 ε_n)` -/

section EnergyDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_sum_inner_div_of_stolz {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {K : ℕ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hs : 0 < s) (hε_pos : ∀ j ≥ 1, 0 < ε j)
    (hε_zero : Tendsto ε atTop (𝓝 0)) (hK1 : 1 ≤ K) (hq_pos : ∀ j ≥ K, 0 < q j)
    {M : ℝ} (hM_bdd : ∀ j ≥ K + 1, q j * ε j / (q (j - 1) * ε (j - 1)) ≤ M)
    {B : ℕ → ℝ} (hB_mono : StrictMono B) (hB_top : Tendsto B atTop atTop)
    (hpi_pos : ∀ m, 0 < lyapunovPi s q K (K + m + 1))
    (hB_lb : ∀ m, lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m)) ≤ B (m + 1) - B m) :
    Tendsto
      (fun m ↦ (B m)⁻¹ *
        ∑ j ∈ Finset.range m,
          q (K + j + 1) * ε (K + j + 1) * lyapunovPi s q K (K + j + 1) *
            ⟪Optimization.minNormMinimizer f,
              Optimization.minNormMinimizer f - Optimization.tikhonovMin f (ε (K + j + 2))⟫_ℝ)
      atTop (𝓝 0) := by
  set xStar := Optimization.minNormMinimizer f
  let A₁ : ℕ → ℝ := fun m ↦
    ∑ j ∈ Finset.range m,
      q (K + j + 1) * ε (K + j + 1) * lyapunovPi s q K (K + j + 1) *
        ⟪xStar, xStar - Optimization.tikhonovMin f (ε (K + j + 2))⟫_ℝ
  have hA₁_lim :
      Tendsto (fun m ↦ (B (m + 1) - B m)⁻¹ • (A₁ (m + 1) - A₁ m)) atTop (𝓝 0) := by
    have hε_ev : ∀ᶠ k in atTop, 0 < ε k := eventually_ge_atTop 1 |>.mono fun k hk ↦ hε_pos k hk
    have hxmin := Optimization.tendsto_tikhonovMin_minNormMinimizer hf_conv hf_smooth hf_argmin
      hε_ev hε_zero
    have hnorm_lim :
        Tendsto (fun m ↦ ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖) atTop (𝓝 0) := by
      have hshift : Tendsto (fun m ↦ Optimization.tikhonovMin f (ε (K + m + 2))) atTop (𝓝 xStar) :=
        hxmin.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
      have hsub := (tendsto_const_nhds (x := xStar)).sub hshift
      rw [sub_self] at hsub
      exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
    have hupp :
        Tendsto (fun m ↦ (M / s) * ‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖)
          atTop (𝓝 0) := by
      simpa using hnorm_lim.const_mul ((M / s) * ‖xStar‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [Real.norm_eq_abs]
    have hAdiff : A₁ (m + 1) - A₁ m = q (K + m + 1) * ε (K + m + 1) *
        lyapunovPi s q K (K + m + 1) *
        ⟪xStar, xStar - Optimization.tikhonovMin f (ε (K + m + 2))⟫_ℝ := by
      dsimp only [A₁]; rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hBdiff_pos : 0 < B (m + 1) - B m := sub_pos.mpr (hB_mono (Nat.lt_succ_self m))
    have hqk_pos : 0 < q (K + m) := hq_pos (K + m) (by omega)
    have hqk1_pos : 0 < q (K + m + 1) := hq_pos (K + m + 1) (by omega)
    have hεk_pos : 0 < ε (K + m) := hε_pos (K + m) (by omega)
    have hεk1_pos : 0 < ε (K + m + 1) := hε_pos (K + m + 1) (by omega)
    have hpi_m_pos : 0 < lyapunovPi s q K (K + m + 1) := hpi_pos m
    have hpref_pos : 0 < q (K + m + 1) * ε (K + m + 1) * lyapunovPi s q K (K + m + 1) := by
      positivity
    have habs_A : |A₁ (m + 1) - A₁ m| ≤ q (K + m + 1) * ε (K + m + 1) *
        lyapunovPi s q K (K + m + 1) *
        (‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖) := by
      rw [hAdiff, abs_mul, abs_of_pos hpref_pos]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm xStar _) hpref_pos.le
    have hdiv1 : |A₁ (m + 1) - A₁ m| / (B (m + 1) - B m) ≤
        (q (K + m + 1) * ε (K + m + 1) * lyapunovPi s q K (K + m + 1) *
          (‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖)) /
        (lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m))) :=
      (div_le_div_of_nonneg_right habs_A hBdiff_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (hB_lb m))
    have hrew : (q (K + m + 1) * ε (K + m + 1) * lyapunovPi s q K (K + m + 1) *
        (‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖)) /
        (lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m))) =
        ((q (K + m + 1) * ε (K + m + 1) / (q (K + m) * ε (K + m))) / s) *
          ‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖ := by
      field_simp [hpi_m_pos.ne', hs.ne', hqk_pos.ne', hεk_pos.ne']
    have hM_step : (q (K + m + 1) * ε (K + m + 1) / (q (K + m) * ε (K + m))) / s ≤ M / s :=
      div_le_div_of_nonneg_right (by simpa [Nat.add_sub_cancel] using hM_bdd (K + m + 1) (by omega))
        hs.le
    calc |(B (m + 1) - B m)⁻¹ • (A₁ (m + 1) - A₁ m)|
        = |A₁ (m + 1) - A₁ m| / (B (m + 1) - B m) := by
          rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hBdiff_pos, div_eq_inv_mul]
      _ ≤ ((q (K + m + 1) * ε (K + m + 1) / (q (K + m) * ε (K + m))) / s) *
            ‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖ := by rwa [hrew] at hdiv1
      _ ≤ (M / s) * ‖xStar‖ * ‖xStar - Optimization.tikhonovMin f (ε (K + m + 2))‖ := by gcongr
  simpa only [smul_eq_mul] using Filter.tendsto_stolz_cesaro_atTop hB_mono hB_top hA₁_lim

private lemma tendsto_sum_tikhonovDiff_div_of_stolz {f : H → ℝ} {g : H → H} {L s : ℝ}
    {ε q : ℕ → ℝ} {K : ℕ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hs : 0 < s) (hε_pos : ∀ j ≥ 1, 0 < ε j) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hK1 : 1 ≤ K) (hq_pos : ∀ j ≥ K, 0 < q j) (h1_pos : ∀ j ≥ K, 0 < 1 - s * ε j)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0))
    {M : ℝ} (hM_bdd : ∀ j ≥ K + 1, q j * ε j / (q (j - 1) * ε (j - 1)) ≤ M)
    {B : ℕ → ℝ} (hB_mono : StrictMono B) (hB_top : Tendsto B atTop atTop)
    (hpi_pos : ∀ m, 0 < lyapunovPi s q K (K + m + 1))
    (hB_lb : ∀ m, lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m)) ≤ B (m + 1) - B m) :
    Tendsto (fun m ↦ (B m)⁻¹ * ∑ j ∈ Finset.range m,
        (lyapunovP s ε q (K + j + 1) + q (K + j + 1)) *
          ((ε (K + j + 1) - ε (K + j + 2)) / 2) * lyapunovPi s q K (K + j + 1) *
          ‖Optimization.tikhonovMin f (ε (K + j + 2))‖ ^ 2) atTop (𝓝 0) := by
  set xStar := Optimization.minNormMinimizer f
  let A₂ : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m,
    (lyapunovP s ε q (K + j + 1) + q (K + j + 1)) * ((ε (K + j + 1) - ε (K + j + 2)) / 2) *
      lyapunovPi s q K (K + j + 1) * ‖Optimization.tikhonovMin f (ε (K + j + 2))‖ ^ 2
  have hA₂_lim :
      Tendsto (fun m ↦ (B (m + 1) - B m)⁻¹ • (A₂ (m + 1) - A₂ m)) atTop (𝓝 0) := by
    have hupp : Tendsto (fun m ↦ (M * ‖xStar‖ ^ 2 / (4 * s ^ 2)) *
        (q (K + m + 1) * (ε (K + m + 1) - ε (K + m + 2)) / ε (K + m + 1))) atTop (𝓝 0) := by
      have hconst := (hε_diff.comp (tendsto_add_atTop_nat (K + 1))).const_mul
        (M * ‖xStar‖ ^ 2 / (4 * s ^ 2))
      rw [mul_zero] at hconst
      refine hconst.congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      have h1 : m + (K + 1) = K + m + 1 := by omega
      have h2 : K + m + 1 + 1 = K + m + 2 := by omega
      rw [h1, h2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun m ↦ ?_) (fun m ↦ ?_)
    · have hBdiff_pos : 0 < B (m + 1) - B m := sub_pos.mpr (hB_mono (Nat.lt_succ_self m))
      have hε_anti_m := hε_anti (by omega : 1 ≤ K + m + 1) (by omega : 1 ≤ K + m + 2) (by omega)
      have hpi_m_pos : 0 < lyapunovPi s q K (K + m + 1) := hpi_pos m
      have hAdiff : A₂ (m + 1) - A₂ m = (1 - s * ε (K + m + 1)) ^ 2 * q (K + m + 1) ^ 2 /
          (2 * s) * ((ε (K + m + 1) - ε (K + m + 2)) / 2) * lyapunovPi s q K (K + m + 1) *
          ‖Optimization.tikhonovMin f (ε (K + m + 2))‖ ^ 2 := by
        dsimp only [A₂]; rw [Finset.sum_range_succ, add_sub_cancel_left, lyapunovP_add_q]
      rw [smul_eq_mul, hAdiff]
      have h0 : 0 ≤ (1 - s * ε (K + m + 1)) ^ 2 * q (K + m + 1) ^ 2 / (2 * s) := by positivity
      have h1 : 0 ≤ (ε (K + m + 1) - ε (K + m + 2)) / 2 := by linarith
      positivity
    · have hBdiff_pos : 0 < B (m + 1) - B m := sub_pos.mpr (hB_mono (Nat.lt_succ_self m))
      have hqk_pos : 0 < q (K + m) := hq_pos (K + m) (by omega)
      have hqk1_pos : 0 < q (K + m + 1) := hq_pos (K + m + 1) (by omega)
      have hεk_pos : 0 < ε (K + m) := hε_pos (K + m) (by omega)
      have hεk1_pos : 0 < ε (K + m + 1) := hε_pos (K + m + 1) (by omega)
      have hεk2_pos : 0 < ε (K + m + 2) := hε_pos (K + m + 2) (by omega)
      have hε_anti_m := hε_anti (by omega : 1 ≤ K + m + 1) (by omega : 1 ≤ K + m + 2) (by omega)
      have hpi_m_pos : 0 < lyapunovPi s q K (K + m + 1) := hpi_pos m
      have h1_pos_m : 0 < 1 - s * ε (K + m + 1) := h1_pos (K + m + 1) (by omega)
      have hsq_le : (1 - s * ε (K + m + 1)) ^ 2 ≤ 1 := by
        have : 0 < s * ε (K + m + 1) := mul_pos hs hεk1_pos; nlinarith
      have hxmin_le : ‖Optimization.tikhonovMin f (ε (K + m + 2))‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by
        have hn := Optimization.norm_tikhonovMin_le_minNormMinimizer
          hεk2_pos hf_conv hf_smooth hf_argmin
        nlinarith [norm_nonneg (Optimization.tikhonovMin f (ε (K + m + 2)))]
      have hAdiff : A₂ (m + 1) - A₂ m = (1 - s * ε (K + m + 1)) ^ 2 * q (K + m + 1) ^ 2 / (2 * s) *
          ((ε (K + m + 1) - ε (K + m + 2)) / 2) * lyapunovPi s q K (K + m + 1) *
          ‖Optimization.tikhonovMin f (ε (K + m + 2))‖ ^ 2 := by
        dsimp only [A₂]; rw [Finset.sum_range_succ, add_sub_cancel_left, lyapunovP_add_q]
      have hA_ub : A₂ (m + 1) - A₂ m ≤ (q (K + m + 1) ^ 2 / (2 * s)) *
          ((ε (K + m + 1) - ε (K + m + 2)) / 2) * lyapunovPi s q K (K + m + 1) * ‖xStar‖ ^ 2 := by
        rw [hAdiff]
        have hw_ub : (1 - s * ε (K + m + 1)) ^ 2 * q (K + m + 1) ^ 2 / (2 * s) ≤
            q (K + m + 1) ^ 2 / (2 * s) :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hsq_le) (by positivity)
        have hd_nn : 0 ≤ (ε (K + m + 1) - ε (K + m + 2)) / 2 := by linarith
        gcongr
      have hdiv1 : (B (m + 1) - B m)⁻¹ • (A₂ (m + 1) - A₂ m) ≤
          ((q (K + m + 1) ^ 2 / (2 * s)) * ((ε (K + m + 1) - ε (K + m + 2)) / 2) *
            lyapunovPi s q K (K + m + 1) * ‖xStar‖ ^ 2) /
          (lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m))) := by
        rw [smul_eq_mul, ← div_eq_inv_mul]
        exact (div_le_div_of_nonneg_right hA_ub hBdiff_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (hB_lb m))
      have hrew : ((q (K + m + 1) ^ 2 / (2 * s)) * ((ε (K + m + 1) - ε (K + m + 2)) / 2) *
          lyapunovPi s q K (K + m + 1) * ‖xStar‖ ^ 2) /
          (lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m))) =
          ((q (K + m + 1) * ε (K + m + 1) / (q (K + m) * ε (K + m))) * ‖xStar‖ ^ 2 / (4 * s ^ 2)) *
            (q (K + m + 1) * (ε (K + m + 1) - ε (K + m + 2)) / ε (K + m + 1)) := by
        field_simp [hpi_m_pos.ne', hs.ne', hqk_pos.ne', hεk_pos.ne', hεk1_pos.ne']; ring
      have hM_step : (q (K + m + 1) * ε (K + m + 1) / (q (K + m) * ε (K + m))) * ‖xStar‖ ^ 2 /
          (4 * s ^ 2) ≤ M * ‖xStar‖ ^ 2 / (4 * s ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by simpa [Nat.add_sub_cancel] using hM_bdd (K + m + 1) (by omega)) (sq_nonneg _))
          (by positivity)
      have hq_diff_nn : 0 ≤ q (K + m + 1) * (ε (K + m + 1) - ε (K + m + 2)) / ε (K + m + 1) := by
        have hd : 0 ≤ ε (K + m + 1) - ε (K + m + 2) := sub_nonneg.mpr hε_anti_m; positivity
      calc (B (m + 1) - B m)⁻¹ • (A₂ (m + 1) - A₂ m)
          ≤ ((q (K + m + 1) * ε (K + m + 1) / (q (K + m) * ε (K + m))) * ‖xStar‖ ^ 2 /
                (4 * s ^ 2)) *
              (q (K + m + 1) * (ε (K + m + 1) - ε (K + m + 2)) / ε (K + m + 1)) := by
            rwa [hrew] at hdiv1
        _ ≤ (M * ‖xStar‖ ^ 2 / (4 * s ^ 2)) *
              (q (K + m + 1) * (ε (K + m + 1) - ε (K + m + 2)) / ε (K + m + 1)) :=
            mul_le_mul_of_nonneg_right hM_step hq_diff_nn
  simpa only [smul_eq_mul] using Filter.tendsto_stolz_cesaro_atTop hB_mono hB_top hA₂_lim

/-- Stolz–Cesàro energy decay $E_n / (q_n^2 \varepsilon_n) \to 0$ as $n \to \infty$. -/
theorem tendsto_lyapunovEnergy_div_sq_mul_eps {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_argmin : (Optimization.argminSet f).Nonempty)
    (hε_pos : ∀ k ≥ 1, 0 < ε k) (hε_anti : AntitoneOn ε (Set.Ici 1))
    (hε_zero : Tendsto ε atTop (𝓝 0)) (hS : SatisfiesStepCondition L s ε k₀)
    (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦
        lyapunovEnergy f s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) n /
          (q n ^ 2 * ε n))
      atTop (𝓝 0) := by
  set x := doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set y := doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set xStar := Optimization.minNormMinimizer f
  have hs : 0 < s := hS.1
  obtain ⟨k₁, hk₁₀, hk₁⟩ := exists_pos_one_sub_mul_of_step hS hε_zero
  let K : ℕ := max (max k₀ k₁) (max k₂ 1) + 1
  have hK2 : 2 ≤ K := Nat.succ_le_succ (le_trans (le_max_right k₂ 1) (le_max_right _ _))
  have hK0 : k₀ ≤ K := Nat.le_trans (le_trans (le_max_left k₀ k₁) (le_max_left _ _)) (Nat.le_succ _)
  have hK2' : k₂ + 1 ≤ K := Nat.succ_le_succ (le_trans (le_max_left k₂ 1) (le_max_right _ _))
  have hk₁K : k₁ ≤ K - 1 := le_trans (le_max_right k₀ k₁) (le_max_left _ _)
  have h1_prev : ∀ j ≥ K - 1, 0 < 1 - s * ε j := fun j hj ↦ hk₁ j (le_trans hk₁K hj)
  have hq_ge : ∀ i ≥ K, 2 * s ≤ q (i - 1) := fun i hi ↦
    two_mul_le_q_of_Q hs hQ (by omega) (h1_prev (i - 1) (by omega)) (hε_pos (i - 1) (by omega))
  have hq_pos : ∀ j ≥ K, 0 < q j := fun j hj ↦ q_pos_of_Q hs hQ (by omega) (h1_prev j (by omega))
  have h1_K : ∀ j ≥ K, 0 < 1 - s * ε j := fun j hj ↦ h1_prev j (by omega)
  rcases hqε_bdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 1
  have hM_bdd : ∀ j ≥ K + 1, q j * ε j / (q (j - 1) * ε (j - 1)) ≤ M := fun j hj ↦
    (hM₀ ⟨j, le_trans hK2' (le_trans (Nat.le_succ K) hj), rfl⟩).trans (le_max_left M₀ 1)
  let B : ℕ → ℝ := fun m ↦ q (K + m) ^ 2 * ε (K + m) * lyapunovPi s q K (K + m)
  have hB_diff :
      ∀ m, B (m + 1) - B m = lyapunovPi s q K (K + m + 1) *
        ((q (K + m + 1) ^ 2 * ε (K + m + 1) - q (K + m) ^ 2 * ε (K + m)) +
          s * q (K + m) * ε (K + m)) := fun m ↦ by
    have hmul := lyapunovPi_mul_factor hs hq_ge (k := K + m) (by omega)
    dsimp only [B]
    rw [← Nat.add_assoc, ← hmul]
    field_simp [(hq_pos (K + m) (by omega)).ne']
    ring
  have hB_lb :
      ∀ m, lyapunovPi s q K (K + m + 1) * (s * q (K + m) * ε (K + m)) ≤ B (m + 1) - B m := by
    intro m
    rw [hB_diff m]
    have hpi_m_pos : 0 < lyapunovPi s q K (K + m + 1) := lyapunovPi_pos hs hq_ge (K + m + 1)
    have hmono := hqε_mono (by omega : k₂ ≤ K + m) (by omega : k₂ ≤ K + m + 1) (by omega)
    nlinarith
  have hB_mono : StrictMono B := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    rw [← sub_pos]
    have hpi_m_pos : 0 < lyapunovPi s q K (K + m + 1) := lyapunovPi_pos hs hq_ge (K + m + 1)
    have hqk_pos : 0 < q (K + m) := hq_pos (K + m) (by omega)
    have hεk_pos : 0 < ε (K + m) := hε_pos (K + m) (by omega)
    exact lt_of_lt_of_le (by positivity) (hB_lb m)
  have hqε_shift : Tendsto (fun m ↦ q (K + m) ^ 2 * ε (K + m)) atTop atTop := by
    simpa only [Function.comp_def, Nat.add_comm K] using hqε_top.comp (tendsto_add_atTop_nat K)
  have hB_top : Tendsto B atTop atTop := by
    have hpiK_pos : 0 < lyapunovPi s q K K := lyapunovPi_pos hs hq_ge K
    refine tendsto_atTop_mono (fun m ↦ ?_) (hqε_shift.const_mul_atTop hpiK_pos)
    dsimp only [B]
    have hpi_le : lyapunovPi s q K K ≤ lyapunovPi s q K (K + m) := by
      rcases Nat.eq_zero_or_pos m with rfl | _
      · simp
      · exact (lyapunovPi_strictMonoOn hs hq_ge (by simp) (by simp) (by omega)).le
    have hqk_pos : 0 < q (K + m) := hq_pos (K + m) (by omega)
    have hεk_pos : 0 < ε (K + m) := hε_pos (K + m) (by omega)
    rw [mul_comm (lyapunovPi s q K K)]
    exact mul_le_mul_of_nonneg_left hpi_le (by positivity)
  have hsum1 := tendsto_sum_inner_div_of_stolz hf_conv hf_smooth hf_argmin hs hε_pos hε_zero
    (by omega) hq_pos hM_bdd hB_mono hB_top (fun m ↦ lyapunovPi_pos hs hq_ge (K + m + 1)) hB_lb
  have hsum2 := tendsto_sum_tikhonovDiff_div_of_stolz hf_conv hf_smooth hf_argmin hs hε_pos hε_anti
    (by omega) hq_pos h1_K hε_diff hM_bdd hB_mono hB_top
    (fun m ↦ lyapunovPi_pos hs hq_ge (K + m + 1)) hB_lb
  have hterm0 : Tendsto (fun m ↦ ‖xStar‖ ^ 2 / (q (K + m) ^ 2 * ε (K + m))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hqε_shift).const_mul (‖xStar‖ ^ 2)
  have htermC :
      Tendsto (fun m ↦ (lyapunovPi s q K K * lyapunovEnergy f s ε q x y K) * (B m)⁻¹)
        atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hB_top).const_mul
      (lyapunovPi s q K K * lyapunovEnergy f s ε q x y K)
  have hupp :
      Tendsto
        (fun m ↦
          ‖xStar‖ ^ 2 / (q (K + m) ^ 2 * ε (K + m)) +
            (B m)⁻¹ *
              (∑ j ∈ Finset.range m,
                q (K + j + 1) * ε (K + j + 1) * lyapunovPi s q K (K + j + 1) *
                  ⟪xStar, xStar - Optimization.tikhonovMin f (ε (K + j + 2))⟫_ℝ) +
            (B m)⁻¹ *
              (∑ j ∈ Finset.range m,
                (lyapunovP s ε q (K + j + 1) + q (K + j + 1)) *
                  ((ε (K + j + 1) - ε (K + j + 2)) / 2) *
                  lyapunovPi s q K (K + j + 1) *
                  ‖Optimization.tikhonovMin f (ε (K + j + 2))‖ ^ 2) +
            (lyapunovPi s q K K * lyapunovEnergy f s ε q x y K) * (B m)⁻¹)
        atTop (𝓝 0) := by
    simpa using ((hterm0.add hsum1).add hsum2).add htermC
  have hshift_lim :
      Tendsto (fun m ↦ lyapunovEnergy f s ε q x y (K + m) / (q (K + m) ^ 2 * ε (K + m)))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun m ↦ ?_) (fun m ↦ ?_)
    · have hE_nn := lyapunovEnergy_nonneg (x := x) (y := y) (q := q) hs
        (hε_pos (K + m + 1) (by omega)) hf_conv hf_smooth
      have hqk_pos : 0 < q (K + m) := hq_pos (K + m) (by omega)
      have hεk_pos : 0 < ε (K + m) := hε_pos (K + m) (by omega)
      positivity
    · have hsum := lyapunovEnergy_pi_sum_le (n := K + m) x₀ x₁ hf_conv hf_smooth hf_argmin
        hS hQ hε_pos hε_anti hK2 hK0 hK2' h1_prev (by omega)
      rw [Nat.add_sub_cancel_left] at hsum
      have hpi_pos : 0 < lyapunovPi s q K (K + m) := lyapunovPi_pos hs hq_ge (K + m)
      have hqk_pos : 0 < q (K + m) := hq_pos (K + m) (by omega)
      have hεk_pos : 0 < ε (K + m) := hε_pos (K + m) (by omega)
      have hBm_pos : 0 < B m := by dsimp only [B]; positivity
      have hdiv := div_le_div_of_nonneg_right hsum hBm_pos.le
      have hL : lyapunovPi s q K (K + m) * lyapunovEnergy f s ε q x y (K + m) / B m =
          lyapunovEnergy f s ε q x y (K + m) / (q (K + m) ^ 2 * ε (K + m)) := by
        dsimp only [B]; field_simp [hpi_pos.ne', hqk_pos.ne', hεk_pos.ne']
      have hR1 : lyapunovPi s q K (K + m) * ‖xStar‖ ^ 2 / B m =
          ‖xStar‖ ^ 2 / (q (K + m) ^ 2 * ε (K + m)) := by
        dsimp only [B]; field_simp [hpi_pos.ne', hqk_pos.ne', hεk_pos.ne']
      dsimp only [x, y, xStar] at hdiv hL hR1 ⊢
      rw [hL] at hdiv; refine hdiv.trans_eq ?_; rw [add_div, add_div, add_div, hR1]; ring
  exact (tendsto_add_atTop_iff_nat K).mp (by simpa only [Nat.add_comm K] using hshift_lim)

end EnergyDecay

/-! ### Section 3: Strong Convergence and Convergence Rates -/

section StrongConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isLittleO_sqrt_of_tendsto_inv_smul {ε : ℕ → ℝ} {u : ℕ → H}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (h : Tendsto (fun n ↦ (Real.sqrt (ε n))⁻¹ • u n) atTop (𝓝 0)) :
    u =o[atTop] (fun n ↦ Real.sqrt (ε n)) := by
  have hnorm : Tendsto (fun n ↦ ‖u n‖ / Real.sqrt (ε n)) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp h).congr' ?_
    filter_upwards [hε_pos] with n hn
    have hsq : 0 < Real.sqrt (ε n) := Real.sqrt_pos.mpr hn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq.le), inv_mul_eq_div]
  refine Asymptotics.isLittleO_norm_left.mp (Asymptotics.isLittleO_of_tendsto' ?_ hnorm)
  filter_upwards [hε_pos] with n hn h0
  exact absurd h0 (Real.sqrt_pos.mpr hn).ne'

private lemma tendsto_x_sub_prev_inv_sqrt {g : H → H} {s : ℝ} {ε q : ℕ → ℝ} (x₀ x₁ : H)
    {xStar : H} (hs : 0 < s) (hε_pos : ∀ k ≥ 1, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hq_pos : ∀ᶠ n in atTop, 0 < q n) (hq_top : Tendsto q atTop atTop)
    (hq_ratio : Tendsto (fun k ↦ q (k + 1) / q k) atTop (𝓝 1))
    (hq_sqrt_top : Tendsto (fun k ↦ q k * Real.sqrt (ε k)) atTop atTop)
    (hc_lim : Tendsto (fun k ↦ tikhonovParamC s ε q k / Real.sqrt (ε k)) atTop (𝓝 0))
    (hx_lim : Tendsto (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
      atTop (𝓝 xStar))
    (hη_lim :
      Tendsto
        (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
          (lyapunovEta s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) n - xStar))
        atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (Real.sqrt (ε n))⁻¹ •
        (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ n -
          doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ (n - 1)))
      atTop (𝓝 0) := by
  set b := inertialParam s ε q
  set c := tikhonovParamC s ε q
  set x := doubleTikhonovX g s b c ε x₀ x₁
  set y := doubleTikhonovY g s b c ε x₀ x₁
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hq_prev_pos : ∀ᶠ n in atTop, 0 < q (n - 1) := hsub1.eventually hq_pos
  have hinv_q_prev : Tendsto (fun n ↦ (q (n - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hq_top.comp hsub1)
  have h1q_prev : Tendsto (fun n ↦ 1 - s / q (n - 1)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_q_prev)
  have h1ε : Tendsto (fun n ↦ 1 - s * ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_zero)
  have h1q_prev_pos : ∀ᶠ n in atTop, 0 < 1 - s / q (n - 1) :=
    h1q_prev.eventually (lt_mem_nhds zero_lt_one)
  have h1ε_pos : ∀ᶠ n in atTop, 0 < 1 - s * ε n := h1ε.eventually (lt_mem_nhds zero_lt_one)
  let α : ℕ → ℝ := fun n ↦ (1 - s * ε n) * q n / (2 * s * (1 - s / q (n - 1)))
  let γ : ℕ → ℝ := fun n ↦ 1 / ((1 - s / q (n - 1)) * (1 - s * ε n))
  let β : ℕ → ℝ := fun n ↦ (1 - s * ε n) / (2 * s * (1 - s / q (n - 1))) * b (n - 1)
  have h1_ratio : Tendsto (fun n ↦ (1 - s * ε n) / (2 * s * (1 - s / q (n - 1))))
      atTop (𝓝 (1 / (2 * s))) := by
    have hdiv := h1ε.div ((tendsto_const_nhds (x := 2 * s)).mul h1q_prev) (by positivity)
    rw [mul_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hα_div : Tendsto (fun n ↦ α n / q n) atTop (𝓝 (1 / (2 * s))) := by
    refine h1_ratio.congr' ?_
    filter_upwards [hq_pos] with n hqn
    dsimp only [α]; field_simp [hqn.ne']
  have hγ_lim : Tendsto γ atTop (𝓝 1) := by
    have hinv := (h1q_prev.mul h1ε).inv₀ (by norm_num : (1 : ℝ) * 1 ≠ 0)
    rw [mul_one, inv_one] at hinv
    exact hinv.congr fun n ↦ by dsimp only [γ]; rw [one_div]
  have hinv_qsqrt : Tendsto (fun n ↦ (q n * Real.sqrt (ε n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq_sqrt_top
  have hcoeff_x_lim : Tendsto (fun n ↦ γ n / (q n * Real.sqrt (ε n)) -
      (α n / q n) * (c n / Real.sqrt (ε n))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hγ_lim.mul hinv_qsqrt).sub (hα_div.mul hc_lim)
  have hrem_lim : Tendsto (fun n ↦ (γ n / (q n * Real.sqrt (ε n)) -
      (α n / q n) * (c n / Real.sqrt (ε n))) • x n - (q n * Real.sqrt (ε n))⁻¹ • xStar)
      atTop (𝓝 0) := by
    simpa using (hcoeff_x_lim.smul hx_lim).sub (hinv_qsqrt.smul_const xStar)
  have hprod_lim :
      Tendsto (fun n ↦ β n • ((Real.sqrt (ε n))⁻¹ • (x n - x (n - 1)))) atTop (𝓝 0) := by
    have hdiff := hη_lim.sub hrem_lim
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hq_pos, hq_prev_pos, h1q_prev_pos, h1ε_pos, hε_ev]
      with n hn1 hqn hqp h1qp h1εn hεn
    have hη_exp := lyapunovEta_eq_linComb (x := x) (y := y) hs.ne' h1qp.ne' h1εn.ne' hqn.ne'
    have hy_exp := doubleTikhonovY_eq_of_ge_one g s b c ε x₀ x₁ hn1
    have hsplit : lyapunovEta s ε q x y n - xStar =
        (α n * b (n - 1)) • (x n - x (n - 1)) + ((γ n - α n * c n) • x n - xStar) := by
      rw [hη_exp]
      dsimp only [x, y, b, c] at hy_exp ⊢; rw [hy_exp]
      change α n • (x n + b (n - 1) • (x n - x (n - 1)) - c n • x n) -
          (α n - γ n) • x n - xStar = _; module
    have hsq_ne : Real.sqrt (ε n) ≠ 0 := (Real.sqrt_pos.mpr hεn).ne'
    have hc1 : (q n * Real.sqrt (ε n))⁻¹ * (α n * b (n - 1)) = β n * (Real.sqrt (ε n))⁻¹ := by
      dsimp only [α, β]; field_simp [hs.ne', hqn.ne', h1qp.ne', hsq_ne]
    have hc2 : (q n * Real.sqrt (ε n))⁻¹ * (γ n - α n * c n) =
        γ n / (q n * Real.sqrt (ε n)) - (α n / q n) * (c n / Real.sqrt (ε n)) := by
      field_simp [hqn.ne', hsq_ne]
    rw [hsplit]; simp only [smul_add, smul_sub, smul_smul]; rw [hc1, hc2]; abel
  have hb_lim : Tendsto (fun n ↦ b (n - 1)) atTop (𝓝 1) :=
    (tendsto_inertialParam_one s hε_zero hq_top hq_ratio).comp hsub1
  have hβ_lim : Tendsto β atTop (𝓝 (1 / (2 * s))) := by
    simpa [β] using h1_ratio.mul hb_lim
  have hβ_inv_lim := hβ_lim.inv₀ (one_div_pos.mpr (by linarith)).ne'
  have hβ_ne : ∀ᶠ n in atTop, β n ≠ 0 :=
    (hβ_lim.eventually (lt_mem_nhds (one_div_pos.mpr (by linarith)))).mono fun _ h ↦ h.ne'
  have hfinal := hβ_inv_lim.smul hprod_lim
  rw [smul_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hβ_ne] with n hβn
  rw [smul_smul, inv_mul_cancel₀ hβn, one_smul]

private lemma tendsto_x_sub_y_inv_sqrt {g : H → H} {s : ℝ} {ε q : ℕ → ℝ} (x₀ x₁ : H)
    {xStar : H} (hε_pos : ∀ k ≥ 1, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hq_top : Tendsto q atTop atTop)
    (hq_ratio : Tendsto (fun k ↦ q (k + 1) / q k) atTop (𝓝 1))
    (hc_lim : Tendsto (fun k ↦ tikhonovParamC s ε q k / Real.sqrt (ε k)) atTop (𝓝 0))
    (hx_lim : Tendsto (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
      atTop (𝓝 xStar))
    (hx_diff :
      Tendsto
        (fun n ↦ (Real.sqrt (ε n))⁻¹ •
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ n -
            doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ (n - 1)))
        atTop (𝓝 0)) :
    Tendsto
        (fun n ↦ (Real.sqrt (ε n))⁻¹ •
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ n -
            doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ n))
        atTop (𝓝 0) ∧
      Tendsto
        (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
        atTop (𝓝 xStar) := by
  set x := doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set y := doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
  have hb_lim : Tendsto (fun n ↦ inertialParam s ε q (n - 1)) atTop (𝓝 1) :=
    (tendsto_inertialParam_one s hε_zero hq_top hq_ratio).comp hsub1
  have hinv_lim : Tendsto (fun n ↦ (Real.sqrt (ε n))⁻¹ • (x n - y n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (-inertialParam s ε q (n - 1)) • ((Real.sqrt (ε n))⁻¹ •
        (x n - x (n - 1)))) atTop (𝓝 0) := by simpa using hb_lim.neg.smul hx_diff
    have h2 : Tendsto (fun n ↦ (tikhonovParamC s ε q n / Real.sqrt (ε n)) • x n)
        atTop (𝓝 0) := by simpa using hc_lim.smul hx_lim
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hε_ev] with n hn1 hεn
    have hy_exp :=
      doubleTikhonovY_eq_of_ge_one g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ hn1
    have hdiff : x n - y n = -(inertialParam s ε q (n - 1) • (x n - x (n - 1))) +
        tikhonovParamC s ε q n • x n := by dsimp only [x, y]; rw [hy_exp]; abel
    simp only [hdiff, smul_add, smul_neg, smul_smul, div_eq_inv_mul, neg_mul, neg_smul]
    rw [mul_comm (Real.sqrt (ε n))⁻¹ (inertialParam s ε q (n - 1)),
      mul_comm (Real.sqrt (ε n))⁻¹ (tikhonovParamC s ε q n)]
  have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_zero
  have hxy_zero : Tendsto (fun n ↦ x n - y n) atTop (𝓝 0) := by
    have hmul := hsqrt_lim.smul hinv_lim
    rw [zero_smul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hε_ev] with n hεn
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hεn).ne', one_smul]
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    have hsub := hx_lim.sub hxy_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by abel
  exact ⟨hinv_lim, hy_lim⟩

private lemma isLittleO_grad_y_of_eta {g : H → H} {s : ℝ} {ε q : ℕ → ℝ} (x₀ x₁ : H)
    {xStar : H} (hs : 0 < s) (hε_pos : ∀ k ≥ 1, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hq_pos : ∀ᶠ n in atTop, 0 < q n) (hq_top : Tendsto q atTop atTop)
    (hq_sqrt_top : Tendsto (fun k ↦ q k * Real.sqrt (ε k)) atTop atTop)
    (hy_lim : Tendsto (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
      atTop (𝓝 xStar))
    (hη_curr :
      Tendsto
        (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
          (lyapunovEta s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) n - xStar))
        atTop (𝓝 0))
    (hη_next :
      Tendsto
        (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
          (lyapunovEta s ε q
            (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
            (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
              (n + 1) - xStar))
        atTop (𝓝 0)) :
    (fun n ↦
        g (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ n))
      =o[atTop] (fun n ↦ Real.sqrt (ε n)) := by
  set x := doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set y := doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set η := lyapunovEta s ε q x y
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
  have hq_prev_pos : ∀ᶠ n in atTop, 0 < q (n - 1) := hsub1.eventually hq_pos
  have hq_gt_s : ∀ᶠ n in atTop, s < q n := hq_top.eventually_gt_atTop s
  have hqp_gt_s : ∀ᶠ n in atTop, s < q (n - 1) := hsub1.eventually hq_gt_s
  have hqn_gt_s : ∀ᶠ n in atTop, s < q (n + 1) := (tendsto_add_atTop_nat 1).eventually hq_gt_s
  have h1ε : Tendsto (fun n ↦ 1 - s * ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_zero)
  have h1ε_pos : ∀ᶠ n in atTop, 0 < 1 - s * ε n := h1ε.eventually (lt_mem_nhds zero_lt_one)
  have h1ε1_pos : ∀ᶠ n in atTop, 0 < 1 - s * ε (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually h1ε_pos
  have hinv_qp : Tendsto (fun n ↦ (q (n - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hq_top.comp hsub1)
  have h1q_prev : Tendsto (fun n ↦ 1 - s / q (n - 1)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_qp)
  have hinv_qsqrt : Tendsto (fun n ↦ (q n * Real.sqrt (ε n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq_sqrt_top
  have hprod_lim : Tendsto (fun n ↦ ((1 - s * ε n) / 2) •
      ((Real.sqrt (ε n))⁻¹ • Optimization.tikhonovGrad g (ε n) (y n))) atTop (𝓝 0) := by
    have h1 := h1q_prev.smul hη_curr
    have h3 : Tendsto (fun n ↦ (s * (q (n - 1))⁻¹ * (q n * Real.sqrt (ε n))⁻¹) • xStar)
        atTop (𝓝 0) := by simpa using ((hinv_qp.const_mul s).mul hinv_qsqrt).smul_const xStar
    have hcomb := (h1.sub hη_next).sub h3
    simp only [smul_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1, h1ε_pos, h1ε1_pos, hqp_gt_s, hq_gt_s, hqn_gt_s,
      hq_pos, hq_prev_pos, hε_ev] with n hn1 h1εn h1εn1 hqp hqk hqn1 hqk_pos hqp_pos hεn
    have hη_succ := doubleTikhonov_lyapunovEta_succ g x₀ x₁ hs hn1 h1εn h1εn1 hqp hqk hqn1
    have hdiff : (1 - s / q (n - 1)) • (η n - xStar) - (η (n + 1) - xStar) -
        (s / q (n - 1)) • xStar =
        ((1 - s * ε n) * q n / 2) • Optimization.tikhonovGrad g (ε n) (y n) := by
      dsimp only [η, x, y]; rw [hη_succ, Optimization.tikhonovGrad_def]; module
    have hsq_ne : Real.sqrt (ε n) ≠ 0 := (Real.sqrt_pos.mpr hεn).ne'
    have hsc_rew : (q n * Real.sqrt (ε n))⁻¹ •
        ((1 - s / q (n - 1)) • (η n - xStar) - (η (n + 1) - xStar) - (s / q (n - 1)) • xStar) =
        (1 - s / q (n - 1)) • ((q n * Real.sqrt (ε n))⁻¹ • (η n - xStar)) -
          (q n * Real.sqrt (ε n))⁻¹ • (η (n + 1) - xStar) -
          (s * (q (n - 1))⁻¹ * (q n * Real.sqrt (ε n))⁻¹) • xStar := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      congr 1; · congr 2; ring
      · congr 1; rw [div_eq_mul_inv]; ring
    rw [← hsc_rew, hdiff, smul_smul, smul_smul]; congr 1; field_simp [hqk_pos.ne', hsq_ne]
  have htgrad_inv : Tendsto
      (fun n ↦ (Real.sqrt (ε n))⁻¹ • Optimization.tikhonovGrad g (ε n) (y n)) atTop (𝓝 0) := by
    have hmul := ((h1ε.div_const 2).inv₀ (by norm_num)).smul hprod_lim
    rw [smul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [h1ε_pos] with n h1εn; rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_zero
  have hgy_inv : Tendsto (fun n ↦ (Real.sqrt (ε n))⁻¹ • g (y n)) atTop (𝓝 0) := by
    have hsub := htgrad_inv.sub (by simpa using hsqrt_lim.smul hy_lim)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hε_ev] with n hεn
    have hsq_mul : (Real.sqrt (ε n))⁻¹ * ε n = Real.sqrt (ε n) := by
      have hsq : Real.sqrt (ε n) * Real.sqrt (ε n) = ε n := Real.mul_self_sqrt hεn.le
      have hne : Real.sqrt (ε n) ≠ 0 := (Real.sqrt_pos.mpr hεn).ne'
      calc (Real.sqrt (ε n))⁻¹ * ε n = (Real.sqrt (ε n))⁻¹ * (Real.sqrt (ε n) * Real.sqrt (ε n)) :=
            by rw [hsq]
        _ = Real.sqrt (ε n) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hg_eq : g (y n) = Optimization.tikhonovGrad g (ε n) (y n) - ε n • y n := by
      rw [Optimization.tikhonovGrad_def]; abel
    rw [hg_eq, smul_sub, smul_smul, hsq_mul]
  exact isLittleO_sqrt_of_tendsto_inv_smul hε_ev hgy_inv

section CompleteTheorems

variable [CompleteSpace H]

private lemma tendsto_tikhonovQuadObj_sub_div_eps {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hs : 0 < s)
    (hε_pos : ∀ k ≥ 1, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hq_pos : ∀ᶠ n in atTop, 0 < q n) (hq_top : Tendsto q atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0))
    (hE : Tendsto (fun n ↦ lyapunovEnergy f s ε q x y n / (q n ^ 2 * ε n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Optimization.tikhonovQuadObj f (ε n) (x n) -
      Optimization.tikhonovQuadObj f (ε n) (Optimization.tikhonovMin f (ε n))) / ε n)
      atTop (𝓝 0) := by
  let gap : ℕ → ℝ := fun k ↦ Optimization.tikhonovQuadObj f (ε k) (x k) -
    Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))
  change Tendsto (fun n ↦ gap n / ε n) atTop (𝓝 0)
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hε1_ev : ∀ᶠ n in atTop, 0 < ε (n + 1) := (tendsto_add_atTop_nat 1).eventually hε_ev
  have h1s_ev : ∀ᶠ n in atTop, 0 < 1 - s * ε n :=
    (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_zero) :
      Tendsto (fun n ↦ 1 - s * ε n) atTop (𝓝 1)).eventually (lt_mem_nhds zero_lt_one)
  have hscaled : Tendsto (fun n ↦ ((1 - s * ε n) ^ 2 / (2 * s)) * (gap (n + 1) / ε n))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE ?_ ?_
    · filter_upwards [hε_ev, hε1_ev] with n hεn hεn1
      have hmin : 0 ≤ gap (n + 1) := sub_nonneg.mpr
        (Optimization.isMinOn_tikhonovMin hεn1 hf_conv hf_smooth (Set.mem_univ (x (n + 1))))
      positivity
    · filter_upwards [hq_pos, hε_ev] with n hqn hεn
      calc ((1 - s * ε n) ^ 2 / (2 * s)) * (gap (n + 1) / ε n)
          = (1 - s * ε n) ^ 2 * q n ^ 2 / (2 * s) * gap (n + 1) / (q n ^ 2 * ε n) := by
              field_simp [hs.ne', hqn.ne', hεn.ne']
        _ ≤ lyapunovEnergy f s ε q x y n / (q n ^ 2 * ε n) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [lyapunovEnergy_def, lyapunovP_add_q]
            linarith [sq_nonneg ‖lyapunovEta s ε q x y (n + 1) - Optimization.minNormMinimizer f‖]
  have hinv_coeff : Tendsto (fun n ↦ ((1 - s * ε n) ^ 2 / (2 * s))⁻¹) atTop (𝓝 (2 * s)) := by
    have h1 : Tendsto (fun n ↦ (1 - s * ε n) ^ 2) atTop (𝓝 ((1 - s * 0) ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hε_zero)).pow 2
    have hlim : Tendsto (fun n ↦ (1 - s * ε n) ^ 2 / (2 * s)) atTop (𝓝 (1 / (2 * s))) := by
      simpa using h1.div_const (2 * s)
    simpa [inv_div] using hlim.inv₀ (one_div_pos.mpr (by linarith)).ne'
  have hshift_prev : Tendsto (fun n ↦ gap (n + 1) / ε n) atTop (𝓝 0) := by
    have hmul := hinv_coeff.mul hscaled; simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [h1s_ev] with n h1s
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hε_ratio : Tendsto (fun n ↦ ε n / ε (n + 1)) atTop (𝓝 1) := by
    have hinv := (tendsto_eps_ratio_one hq_top (hε_ev.mono fun _ h ↦ h.ne') hε_diff).inv₀
      one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_; filter_upwards [hε_ev, hε1_ev] with n _ _; rw [inv_div]
  have hshift_curr : Tendsto (fun n ↦ gap (n + 1) / ε (n + 1)) atTop (𝓝 0) := by
    have hmul := hshift_prev.mul hε_ratio; simp only [zero_mul] at hmul
    refine hmul.congr' ?_; filter_upwards [hε_ev, hε1_ev] with n hεn hεn1
    field_simp [hεn.ne', hεn1.ne']
  exact (tendsto_add_atTop_iff_nat 1).mp hshift_curr

private lemma tendsto_x_and_isBigO_x_of_tikhonovQuadObj {f : H → ℝ} {g : H → H} {L : ℝ} {ε : ℕ → ℝ}
    {x : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hobj : Tendsto (fun n ↦ (Optimization.tikhonovQuadObj f (ε n) (x n) -
      Optimization.tikhonovQuadObj f (ε n) (Optimization.tikhonovMin f (ε n))) / ε n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      (fun n ↦ f (x n) - f (Optimization.minNormMinimizer f)) =O[atTop] ε := by
  set xStar := Optimization.minNormMinimizer f
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hx_tend : Tendsto x atTop (𝓝 xStar) := by
    have hsq_lim : Tendsto (fun n ↦ ‖x n - Optimization.tikhonovMin f (ε n)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hobj.const_mul 2) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [hε_ev] with n hεn
      have hgrow := Optimization.tikhonovQuadObj_sub_ge_half_of_isMin hf_conv
        (Optimization.isMinOn_tikhonovMin hεn hf_conv hf_smooth) (x n)
      calc ‖x n - Optimization.tikhonovMin f (ε n)‖ ^ 2
          = 2 * ((ε n / 2 * ‖x n - Optimization.tikhonovMin f (ε n)‖ ^ 2) / ε n) := by
            field_simp [hεn.ne']
        _ ≤ 2 * ((Optimization.tikhonovQuadObj f (ε n) (x n) -
              Optimization.tikhonovQuadObj f (ε n) (Optimization.tikhonovMin f (ε n))) / ε n) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgrow hεn.le) zero_le_two
    have hnorm_diff : Tendsto (fun n ↦ ‖x n - Optimization.tikhonovMin f (ε n)‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    have hnorm_xs := tendsto_iff_norm_sub_tendsto_zero.mp
      (Optimization.tendsto_tikhonovMin_minNormMinimizer hf_conv hf_smooth hf_argmin hε_ev hε_zero)
    have hnorm_sum : Tendsto (fun n ↦ ‖x n - Optimization.tikhonovMin f (ε n)‖ +
        ‖Optimization.tikhonovMin f (ε n) - xStar‖) atTop (𝓝 0) := by
      simpa using hnorm_diff.add hnorm_xs
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_sum
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    simpa [sub_add_sub_cancel] using norm_add_le (x n - Optimization.tikhonovMin f (ε n))
      (Optimization.tikhonovMin f (ε n) - xStar)
  have hbigO : (fun n ↦ f (x n) - f xStar) =O[atTop] ε := by
    refine Asymptotics.IsBigO.of_bound (1 + ‖xStar‖ ^ 2 / 2) ?_
    have hev_lt := hobj.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hε_ev, hev_lt] with n hεn hlt
    have hmin_f := Optimization.isMinOn_minNormMinimizer hf_conv hf_smooth.continuous hf_argmin
      (Set.mem_univ (x n))
    have hsub_ub := Optimization.sub_le_tikhonovQuadObj_sub_add_half hεn.le
      (Optimization.isMinOn_tikhonovMin hεn hf_conv hf_smooth) (x n) xStar
    have hobj_lt := (div_lt_one hεn).mp hlt
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hmin_f), Real.norm_of_nonneg hεn.le]
    linarith
  exact ⟨hx_tend, hbigO⟩

private lemma tendsto_eta_sub_div_of_lyapunov {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hs : 0 < s)
    (hε_pos : ∀ k ≥ 1, 0 < ε k) (hq_pos : ∀ᶠ n in atTop, 0 < q n)
    (hq_mono : ∀ᶠ n in atTop, q n ≤ q (n + 1))
    (hε_ratio_prev : Tendsto (fun n ↦ ε (n - 1) / ε n) atTop (𝓝 1))
    (hE : Tendsto (fun n ↦ lyapunovEnergy f s ε q x y n / (q n ^ 2 * ε n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
        (lyapunovEta s ε q x y (n + 1) - Optimization.minNormMinimizer f)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
        (lyapunovEta s ε q x y n - Optimization.minNormMinimizer f)) atTop (𝓝 0) := by
  set xStar := Optimization.minNormMinimizer f
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hε1_ev : ∀ᶠ n in atTop, 0 < ε (n + 1) := (tendsto_add_atTop_nat 1).eventually hε_ev
  have hsq_lim : Tendsto (fun n ↦ (‖lyapunovEta s ε q x y (n + 1) - xStar‖ /
      (q n * Real.sqrt (ε n))) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hq_pos, hε_ev, hε1_ev] with n hqn hεn hεn1
    have hw_nn : 0 ≤ lyapunovP s ε q n + q n := by rw [lyapunovP_add_q]; positivity
    have hmin_nn := sub_nonneg.mpr
      (Optimization.isMinOn_tikhonovMin hεn1 hf_conv hf_smooth (Set.mem_univ (x (n + 1))))
    have hle : ‖lyapunovEta s ε q x y (n + 1) - xStar‖ ^ 2 ≤ lyapunovEnergy f s ε q x y n := by
      rw [lyapunovEnergy_def]; linarith [mul_nonneg hw_nn hmin_nn]
    refine le_trans (le_of_eq ?_)
      (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ q n ^ 2 * ε n))
    rw [div_pow, mul_pow, Real.sq_sqrt hεn.le]
  have hnorm_next : Tendsto (fun n ↦ ‖lyapunovEta s ε q x y (n + 1) - xStar‖ /
      (q n * Real.sqrt (ε n))) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hq_pos, hε_ev] with n hqn _
    exact Real.sqrt_sq (div_nonneg (norm_nonneg _) (mul_nonneg hqn.le (Real.sqrt_nonneg _)))
  have hnext : Tendsto (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
      (lyapunovEta s ε q x y (n + 1) - xStar)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_next.congr' ?_)
    filter_upwards [hq_pos, hε_ev] with n hqn _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hqn.le (Real.sqrt_nonneg _))),
      inv_mul_eq_div]
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
  have hq_prev_mono : ∀ᶠ n in atTop, q (n - 1) ≤ q n := by
    filter_upwards [eventually_ge_atTop 1, hsub1.eventually hq_mono] with n hn1 hqm
    have hkm : (n - 1) + 1 = n := by omega
    rwa [hkm] at hqm
  have hnorm_curr : Tendsto (fun n ↦ ‖lyapunovEta s ε q x y n - xStar‖ /
      (q n * Real.sqrt (ε n))) atTop (𝓝 0) := by
    have hsqrt_ratio : Tendsto (fun n ↦ Real.sqrt (ε (n - 1) / ε n)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.continuousAt.tendsto).comp hε_ratio_prev
    have hprod := (hnorm_next.comp hsub1).mul hsqrt_ratio
    rw [zero_mul] at hprod
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod ?_ ?_
    · filter_upwards [hq_pos, hε_ev] with n hqn hεn; positivity
    · filter_upwards [eventually_ge_atTop 2, hq_pos, hsub1.eventually hq_pos, hq_prev_mono,
        hε_ev, hsub1.eventually hε_ev] with n hn2 hqn hqp hqle hεn hεp
      have hkm : (n - 1) + 1 = n := by omega
      dsimp only [Function.comp_def]
      rw [hkm, Real.sqrt_div hεp.le]
      have hle_inv : (q n)⁻¹ ≤ (q (n - 1))⁻¹ := (inv_le_inv₀ hqn hqp).mpr hqle
      have hfac_nn : 0 ≤ ‖lyapunovEta s ε q x y n - xStar‖ / Real.sqrt (ε n) := by positivity
      calc ‖lyapunovEta s ε q x y n - xStar‖ / (q n * Real.sqrt (ε n))
          = (q n)⁻¹ * (‖lyapunovEta s ε q x y n - xStar‖ / Real.sqrt (ε n)) := by
            rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
        _ ≤ (q (n - 1))⁻¹ * (‖lyapunovEta s ε q x y n - xStar‖ / Real.sqrt (ε n)) :=
            mul_le_mul_of_nonneg_right hle_inv hfac_nn
        _ = (‖lyapunovEta s ε q x y n - xStar‖ / (q (n - 1) * Real.sqrt (ε (n - 1)))) *
              (Real.sqrt (ε (n - 1)) / Real.sqrt (ε n)) := by
            have hs_p : Real.sqrt (ε (n - 1)) ≠ 0 := (Real.sqrt_pos.mpr hεp).ne'
            field_simp [hqp.ne', hs_p]
  have hcurr : Tendsto (fun n ↦ (q n * Real.sqrt (ε n))⁻¹ •
      (lyapunovEta s ε q x y n - xStar)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_curr.congr' ?_)
    filter_upwards [hq_pos, hε_ev] with n hqn _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hqn.le (Real.sqrt_nonneg _))),
      inv_mul_eq_div]
  exact ⟨hnext, hcurr⟩

private lemma isLittleO_grad_x_and_isBigO_y_of_x {f : H → ℝ} {g : H → H} {L : ℝ} {ε : ℕ → ℝ}
    {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hxy : (fun n ↦ x n - y n) =o[atTop] (fun n ↦ Real.sqrt (ε n)))
    (hgy : (fun n ↦ g (y n)) =o[atTop] (fun n ↦ Real.sqrt (ε n)))
    (hfx : (fun n ↦ f (x n) - f (Optimization.minNormMinimizer f)) =O[atTop] ε) :
    (fun n ↦ g (x n)) =o[atTop] (fun n ↦ Real.sqrt (ε n)) ∧
      (fun n ↦ f (y n) - f (Optimization.minNormMinimizer f)) =O[atTop] ε := by
  set xStar := Optimization.minNormMinimizer f
  have hε_ev : ∀ᶠ n in atTop, 0 < ε n := eventually_ge_atTop 1 |>.mono fun n hn ↦ hε_pos n hn
  have hbig : (fun n ↦ g (x n) - g (y n)) =O[atTop] (fun n ↦ x n - y n) :=
    Asymptotics.IsBigO.of_bound L (Eventually.of_forall fun n ↦ hf_smooth.lipschitz (x n) (y n))
  have hgx : (fun n ↦ g (x n)) =o[atTop] (fun n ↦ Real.sqrt (ε n)) := by
    simpa only [sub_add_cancel] using (hbig.trans_isLittleO hxy).add hgy
  have hfy : (fun n ↦ f (y n) - f xStar) =O[atTop] ε := by
    have hsqrt_sq : (fun n ↦ Real.sqrt (ε n) * Real.sqrt (ε n)) =ᶠ[atTop] ε := by
      filter_upwards [hε_ev] with n hεn; exact Real.mul_self_sqrt hεn.le
    have hinner_ε : (fun n ↦ ‖g (x n)‖ * ‖x n - y n‖) =O[atTop] ε :=
      (hgx.norm_left.mul hxy.norm_left).isBigO.congr' EventuallyEq.rfl hsqrt_sq
    have hsq_ε : (fun n ↦ L / 2 * ‖y n - x n‖ ^ 2) =O[atTop] ε :=
      ((hxy.norm_left.mul hxy.norm_left).const_mul_left (L / 2)).isBigO.congr'
        (Eventually.of_forall fun n ↦ by simp only [sq, norm_sub_rev (y n) (x n)]) hsqrt_sq
    rcases ((hfx.add hinner_ε).add hsq_ε).bound with ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC] with n hCn
    have hmin_y : f xStar ≤ f (y n) :=
      Optimization.isMinOn_minNormMinimizer hf_conv hf_smooth.continuous hf_argmin (Set.mem_univ _)
    have hdesc := hf_smooth.apply_le_add_inner_add_div_norm_sq (x n) (y n)
    have hcs : ⟪g (x n), y n - x n⟫_ℝ ≤ ‖g (x n)‖ * ‖x n - y n‖ := by
      rw [norm_sub_rev (x n) (y n)]; exact real_inner_le_norm (g (x n)) (y n - x n)
    have hnonneg_y : 0 ≤ f (y n) - f xStar := sub_nonneg.mpr hmin_y
    have hle_ub : f (y n) - f xStar ≤
        (f (x n) - f xStar) + ‖g (x n)‖ * ‖x n - y n‖ + L / 2 * ‖y n - x n‖ ^ 2 := by linarith
    calc ‖f (y n) - f xStar‖
        = f (y n) - f xStar := Real.norm_of_nonneg hnonneg_y
      _ ≤ ‖(f (x n) - f xStar) + ‖g (x n)‖ * ‖x n - y n‖ + L / 2 * ‖y n - x n‖ ^ 2‖ :=
          hle_ub.trans (le_abs_self _)
      _ ≤ C * ‖ε n‖ := hCn
  exact ⟨hgx, hfy⟩

/-- **Strong convergence and optimal asymptotic rates** for the
double Tikhonov regularized inertial algorithm: under `(S)`, `(Q)`, boundedness of
$q_k \varepsilon_k / (q_{k-1} \varepsilon_{k-1})$, monotonicity and divergence of
$q_k^2 \varepsilon_k$, and $q_k (\varepsilon_k - \varepsilon_{k+1}) / \varepsilon_k \to 0$,
both $(x_k)$ and $(y_k)$ converge strongly to the minimal-norm minimizer $x^*$, with
$f_k(x_k) - f_k(\bar{x}_k) = o(\varepsilon_k)$, $f(x_k) - f(x^*) = \mathcal{O}(\varepsilon_k)$,
$f(y_k) - f(x^*) = \mathcal{O}(\varepsilon_k)$,
$\|x_k - x_{k-1}\| = o(\sqrt{\varepsilon_k})$, $\|x_k - y_k\| = o(\sqrt{\varepsilon_k})$,
$\|\nabla f(x_k)\| = o(\sqrt{\varepsilon_k})$, and $\|\nabla f(y_k)\| = o(\sqrt{\varepsilon_k})$. -/
theorem strongConvergence {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ} {k₀ k₂ : ℕ}
    (x₀ x₁ : H) (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
        atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      (fun k ↦ doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k -
        doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) =o[atTop]
        (fun k ↦ Real.sqrt (ε k)) ∧
      Tendsto (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
        atTop (𝓝 (Optimization.minNormMinimizer f)) ∧
      (fun k ↦ Optimization.tikhonovQuadObj f (ε k)
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
        Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))) =o[atTop] ε ∧
      (fun k ↦ f (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
        f (Optimization.minNormMinimizer f)) =O[atTop] ε ∧
      (fun k ↦ f (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
        f (Optimization.minNormMinimizer f)) =O[atTop] ε ∧
      (fun k ↦ doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k -
        doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ (k - 1))
        =o[atTop] (fun k ↦ Real.sqrt (ε k)) ∧
      (fun k ↦ g (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k))
        =o[atTop] (fun k ↦ Real.sqrt (ε k)) ∧
      (fun k ↦ g (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k))
        =o[atTop] (fun k ↦ Real.sqrt (ε k)) := by
  set x := doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  set y := doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
  have hs : 0 < s := hS.1
  obtain ⟨k₁, _, hk₁⟩ := exists_pos_one_sub_mul_of_step hS hε_zero
  let N : ℕ := max (max k₁ k₂) 1
  have hε_ev : ∀ᶠ k in atTop, 0 < ε k := eventually_ge_atTop 1 |>.mono fun k hk ↦ hε_pos k hk
  have hq_N : ∀ k ≥ N, 0 < q k := fun k hk ↦ q_pos_of_Q hs hQ (by omega) (hk₁ k (by omega))
  have hq_pos : ∀ᶠ k in atTop, 0 < q k := eventually_ge_atTop N |>.mono hq_N
  have hq_nn : ∀ᶠ k in atTop, 0 ≤ q k := hq_pos.mono fun _ h ↦ h.le
  have hq_mono_on : MonotoneOn q (Set.Ici N) :=
    monotoneOn_q_of_sq_mul_eps (hqε_mono.mono fun _ hk ↦ by simp only [Set.mem_Ici] at hk ⊢; omega)
      (hε_anti.mono fun _ hk ↦ by simp only [Set.mem_Ici] at hk ⊢; omega)
      (fun k hk ↦ hε_pos k (by omega)) (fun k hk ↦ (hq_N k hk).le)
  have hq_mono : ∀ᶠ k in atTop, q k ≤ q (k + 1) :=
    eventually_ge_atTop N |>.mono fun k hk ↦ hq_mono_on hk (by simp only [Set.mem_Ici]; omega)
      (by omega)
  have hq_top := tendsto_q_atTop_of_sq_mul_eps hqε_top hε_zero hq_nn
  have hq_sqrt_top := tendsto_q_mul_sqrt_eps_atTop hqε_top hq_nn
  have hε_anti_ev : ∀ᶠ k in atTop, ε (k + 1) ≤ ε k :=
    eventually_ge_atTop 1 |>.mono fun k hk ↦ hε_anti hk (by omega : 1 ≤ k + 1) (by omega)
  have hq_ratio := tendsto_q_succ_div_one hs hQ hq_mono hε_anti_ev hq_top hε_zero
  have hc_lim := tendsto_tikhonovParamC_div_sqrt_eps s hε_zero hε_ev hq_nn hqε_top hε_diff
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun k hk ↦ by omega⟩
  have hε_ratio_prev : Tendsto (fun k ↦ ε (k - 1) / ε k) atTop (𝓝 1) := by
    have hne : ∀ᶠ k in atTop, ε k ≠ 0 := hε_ev.mono fun _ h ↦ h.ne'
    have hinv := ((tendsto_eps_ratio_one hq_top hne hε_diff).comp hsub1).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hε_ev, hsub1.eventually hε_ev] with k hk2 hεk hεp
    dsimp only [Function.comp_def]
    have hkm : (k - 1) + 1 = k := by omega
    rw [hkm, inv_div]
  have hE := tendsto_lyapunovEnergy_div_sq_mul_eps x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos
    hε_anti hε_zero hS hQ hqε_bdd hqε_mono hqε_top hε_diff
  have hobj_div := tendsto_tikhonovQuadObj_sub_div_eps hf_conv hf_smooth hs hε_pos hε_zero hq_pos
    hq_top hε_diff hE
  have hobj_littleO : (fun k ↦ Optimization.tikhonovQuadObj f (ε k) (x k) -
      Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))) =o[atTop] ε := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ hobj_div
    filter_upwards [hε_ev] with k hεk h0; exact absurd h0 hεk.ne'
  obtain ⟨hx_tend, hfx⟩ :=
    tendsto_x_and_isBigO_x_of_tikhonovQuadObj hf_conv hf_smooth hf_argmin hε_pos hε_zero hobj_div
  obtain ⟨hη_next, hη_curr⟩ :=
    tendsto_eta_sub_div_of_lyapunov hf_conv hf_smooth hs hε_pos hq_pos hq_mono hε_ratio_prev hE
  have hx_diff_inv := tendsto_x_sub_prev_inv_sqrt x₀ x₁ hs hε_pos hε_zero hq_pos hq_top
    hq_ratio hq_sqrt_top hc_lim hx_tend hη_curr
  have hx_diff := isLittleO_sqrt_of_tendsto_inv_smul hε_ev hx_diff_inv
  obtain ⟨hxy_inv, hy_tend⟩ := tendsto_x_sub_y_inv_sqrt x₀ x₁ hε_pos hε_zero hq_top hq_ratio
    hc_lim hx_tend hx_diff_inv
  have hxy := isLittleO_sqrt_of_tendsto_inv_smul hε_ev hxy_inv
  have hgy := isLittleO_grad_y_of_eta x₀ x₁ hs hε_pos hε_zero hq_pos hq_top hq_sqrt_top hy_tend
    hη_curr hη_next
  obtain ⟨hgx, hfy⟩ := isLittleO_grad_x_and_isBigO_y_of_x hf_conv hf_smooth hf_argmin hε_pos hxy
    hgy hfx
  exact ⟨hx_tend, hxy, hy_tend, hobj_littleO, hfx, hfy, hx_diff, hgx, hgy⟩

/-- Strong convergence `doubleTikhonovX g s b c ε x₀ x₁ → minNormMinimizer f`. -/
theorem tendsto_doubleTikhonovX_minNormMinimizer {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
      atTop (𝓝 (Optimization.minNormMinimizer f)) :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).1

/-- Asymptotic estimate `x_k - y_k = o(√ε_k)` for `doubleTikhonovX` and `doubleTikhonovY`. -/
theorem isLittleO_doubleTikhonovX_sub_Y {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k -
      doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) =o[atTop]
      (fun k ↦ Real.sqrt (ε k)) :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.1

/-- Strong convergence `doubleTikhonovY g s b c ε x₀ x₁ → minNormMinimizer f`. -/
theorem tendsto_doubleTikhonovY_minNormMinimizer {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
      atTop (𝓝 (Optimization.minNormMinimizer f)) :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.1

/-- Asymptotic estimate `f_k(x_k) - f_k(\bar{x}_k) = o(ε_k)` for the regularized energy. -/
theorem isLittleO_tikhonovQuadObj_sub_tikhonovMin {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ Optimization.tikhonovQuadObj f (ε k)
        (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
      Optimization.tikhonovQuadObj f (ε k) (Optimization.tikhonovMin f (ε k))) =o[atTop] ε :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.2.1

/-- Objective value rate `f(x_k) - f(minNormMinimizer f) = O(ε_k)`. -/
theorem isBigO_sub_min_doubleTikhonovX {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ f (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
      f (Optimization.minNormMinimizer f)) =O[atTop] ε :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.2.2.1

/-- Objective value rate `f(y_k) - f(minNormMinimizer f) = O(ε_k)`. -/
theorem isBigO_sub_min_doubleTikhonovY {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ f (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) -
      f (Optimization.minNormMinimizer f)) =O[atTop] ε :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.2.2.2.1

/-- Discrete velocity estimate `x_k - x_{k-1} = o(√ε_k)`. -/
theorem isLittleO_doubleTikhonovX_sub_prev {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k -
      doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ (k - 1)) =o[atTop]
      (fun k ↦ Real.sqrt (ε k)) :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.2.2.2.2.1

/-- Gradient estimate `g(x_k) = o(√ε_k)`. -/
theorem isLittleO_grad_doubleTikhonovX {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ g (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k))
      =o[atTop] (fun k ↦ Real.sqrt (ε k)) :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.2.2.2.2.2.1

/-- Gradient estimate `g(y_k) = o(√ε_k)`. -/
theorem isLittleO_grad_doubleTikhonovY {f : H → ℝ} {g : H → H} {L s : ℝ} {ε q : ℕ → ℝ}
    {k₀ k₂ : ℕ} (x₀ x₁ : H)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_argmin : (Optimization.argminSet f).Nonempty) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hS : SatisfiesStepCondition L s ε k₀) (hQ : SatisfiesQCondition s ε q k₂)
    (hqε_bdd : BddAbove ((fun k ↦ q k * ε k / (q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)))
    (hqε_mono : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici k₂))
    (hqε_top : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    (fun k ↦ g (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k))
      =o[atTop] (fun k ↦ Real.sqrt (ε k)) :=
  (strongConvergence x₀ x₁ hf_conv hf_smooth hf_argmin hε_pos hε_anti hε_zero hS hQ
    hqε_bdd hqε_mono hqε_top hε_diff).2.2.2.2.2.2.2.2

end CompleteTheorems

end StrongConvergenceTheorems

end Papers.arxiv_2308_05056

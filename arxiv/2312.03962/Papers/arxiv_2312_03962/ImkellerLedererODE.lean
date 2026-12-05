module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.AiryShearAdjoint

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Imkeller–Lederer Scaling Function and Intermediate-Regime Adjoint ODE

Deterministic analytical and ODE core for the intermediate scaling regime ($b \sigma \in D$,
$\sigma \to 0$) in Baxendale (`arxiv-2312.03962`):

1. **Imkeller–Lederer scaling function $\Psi(\zeta)$ (`imkellerPsi`)**: explicit integral ratio on
   $(0, \infty)$, strict positivity of its denominator, lower bound $\Psi(\zeta) > -1/2$, and exact
   large-$\zeta$ asymptotic limit $\lim_{\zeta \to \infty} \zeta^{-1/3} \Psi(\zeta) = \gamma_0$
   (`tendsto_imkellerPsi_airyGamma0`).
2. **Intermediate projective integrand and generator (`imkellerPhi`, `imkellerM3`)**:
   $\Phi_\zeta(w) = \zeta^{1/3} \Phi(w) - \frac{1}{1 + w^2}$ and
   $\mathcal{M}_{3,\zeta} G(w) = \zeta^{1/3} \mathcal{M}_0 G(w) + w G'(w)$.
3. **Smooth bounded adjoint family (`imkellerAdjointG`, `exists_smooth_bounded_imkellerM3_eq`)**:
   solves $\mathcal{M}_{3,\zeta} G_\zeta(w) = \Phi_\zeta(w) - \Psi(\zeta)$ for all $\zeta > 0$ with
   smooth $\pi$-periodic projective lift and uniform derivative bounds over any compact
   $D_1 \subseteq (0, \infty)$.

## Main declarations

- `Papers.«arxiv-2312.03962».imkellerPsi`, `Papers.«arxiv-2312.03962».imkellerPsi_gt_neg_half`,
  `Papers.«arxiv-2312.03962».tendsto_imkellerPsi_airyGamma0`.
- `Papers.«arxiv-2312.03962».imkellerPhi` , `Papers.«arxiv-2312.03962».abs_imkellerPhi_le` ,
  `Papers.«arxiv-2312.03962».imkellerM3` .
- `Papers.«arxiv-2312.03962».imkellerAdjointG`, `Papers.«arxiv-2312.03962».imkellerAdjointLift`,
  `Papers.«arxiv-2312.03962».imkellerM3_imkellerAdjointG` ,
  `Papers.«arxiv-2312.03962».exists_uniform_bound_imkellerAdjointG` ,
  `Papers.«arxiv-2312.03962».exists_smooth_bounded_imkellerM3_eq` ,
  `Papers.«arxiv-2312.03962».not_imkellerM3_const_eq` .

## Source correspondence

- `StocHopf_Bax.tex`, Sections 2.3 and 8.2.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

noncomputable section

namespace Papers.arxiv_2312_03962

/-! ### 1. Imkeller–Lederer function `imkellerPsi` and large-`ζ` asymptotics -/

private lemma exp_cubic_linear_le (α u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u ^ 3 / 6 + α ^ 2 * u / 2) ≤
      Real.exp ((3 / 2) * α ^ 2 * (|α| + 1)) * Real.exp (-(1 / 12) * u ^ 3) := by
  rw [← Real.exp_add, add_comm]
  refine Real.exp_le_exp.mpr ?_
  rcases le_or_gt u (3 * (|α| + 1)) with hle | hgt
  · have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
    have hα : α ^ 2 * u / 2 ≤ (3 / 2) * α ^ 2 * (|α| + 1) := by nlinarith [sq_nonneg α]
    linarith
  · have hu2 : 6 * α ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
    have hu3 : 6 * α ^ 2 * u ≤ u ^ 3 := by linarith [mul_le_mul_of_nonneg_right hu2 hu]
    have hpos : 0 ≤ (3 / 2) * α ^ 2 * (|α| + 1) := by positivity
    linarith

private lemma integrableOn_rpow_exp_cubic_linear (α p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-u ^ 3 / 6 + α ^ 2 * u / 2)) (Ioi 0) := by
  set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
  refine ((integrableOn_rpow_mul_exp_neg_mul_cube_Ioi hp (r := 1 / 12) (by norm_num)).const_mul
    M).mono' ((measurable_id.pow_const p).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 p),
    abs_of_pos (Real.exp_pos _)]
  have hm := mul_le_mul_of_nonneg_left (exp_cubic_linear_le α u hu0.le)
    (Real.rpow_pos_of_pos hu0 p).le
  linarith

private lemma rpow_neg_one_third_sq_eq {ζ : ℝ} (hζ : 0 < ζ) (u : ℝ) :
    (ζ ^ (-(1 : ℝ) / 3)) ^ 2 * u / 2 = u / (2 * ζ ^ ((2 : ℝ) / 3)) := by
  have hsq : (ζ ^ (-(1 : ℝ) / 3)) ^ 2 = (ζ ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hζ.le,
      show -(1 : ℝ) / 3 * (2 : ℕ) = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hζ.le]
  rw [hsq]; ring

private lemma rpow_third_mul_neg_third {ζ : ℝ} (hζ : 0 < ζ) :
    ζ ^ ((1 : ℝ) / 3) * ζ ^ (-(1 : ℝ) / 3) = 1 := by
  rw [← Real.rpow_add hζ]; norm_num

/-- The Imkeller–Lederer top Lyapunov scaling function
$\Psi(\zeta) = \frac{1}{2} \frac{\int_0^\infty u^{-1/2} (u \zeta^{1/3} - 1)
\exp(-u^3 / 6 + u / (2 \zeta^{2/3}))\,du}{\int_0^\infty u^{-1/2}
\exp(-u^3 / 6 + u / (2 \zeta^{2/3}))\,du}$ for $\zeta > 0$, extended continuously by $\Psi(0) = 0$
(and $0$ for $\zeta \le 0$). -/
def imkellerPsi (ζ : ℝ) : ℝ :=
  if 0 < ζ then
    (1 / 2) *
      (∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
          Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) /
      (∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))))
  else 0

lemma imkellerPsi_def (ζ : ℝ) :
    imkellerPsi ζ =
      if 0 < ζ then
        (1 / 2) *
          (∫ u in Ioi (0 : ℝ),
            u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
              Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) /
          (∫ u in Ioi (0 : ℝ),
            u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))))
      else 0 := by
  rfl

lemma imkellerPsi_of_pos {ζ : ℝ} (hζ : 0 < ζ) :
    imkellerPsi ζ =
      (1 / 2) *
        (∫ u in Ioi (0 : ℝ),
          u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
            Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) /
        (∫ u in Ioi (0 : ℝ),
          u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) := by
  simp [imkellerPsi_def, hζ]

lemma imkellerPsi_of_nonpos {ζ : ℝ} (hζ : ζ ≤ 0) : imkellerPsi ζ = 0 := by
  simp [imkellerPsi_def, not_lt.mpr hζ]

@[simp, grind =]
lemma imkellerPsi_zero : imkellerPsi 0 = 0 :=
  imkellerPsi_of_nonpos le_rfl

private lemma integrableOn_imkeller_denom {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))))
      (Ioi 0) := by
  refine (integrableOn_rpow_exp_cubic_linear (ζ ^ (-(1 : ℝ) / 3)) (-(1 : ℝ) / 2)
    (by norm_num)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [rpow_neg_one_third_sq_eq hζ u]

private lemma integrableOn_imkeller_half {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))))
      (Ioi 0) := by
  refine (integrableOn_rpow_exp_cubic_linear (ζ ^ (-(1 : ℝ) / 3)) ((1 : ℝ) / 2)
    (by norm_num)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [rpow_neg_one_third_sq_eq hζ u]

/-- Strict positivity of the normalizing integral in `imkellerPsi ζ` for all $\zeta > 0$. -/
theorem imkellerPsi_denom_pos {ζ : ℝ} (hζ : 0 < ζ) :
    0 < ∫ u in Ioi (0 : ℝ),
      u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) := by
  have hbase_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_cube_Ioi (p := -(1 : ℝ) / 2) (r := 1 / 6)
      (by norm_num) (by norm_num)).congr_fun
      (fun u _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioi
  refine lt_of_lt_of_le integral_rpow_neg_half_exp_neg_cube_div_six_pos
    (setIntegral_mono_on hbase_int (integrableOn_imkeller_denom hζ) measurableSet_Ioi fun u hu ↦ ?_)
  have hu0 : 0 < u := hu
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hu0 _).le
  have hnn : 0 ≤ u / (2 * ζ ^ ((2 : ℝ) / 3)) := by positivity
  linarith

private lemma rpow_neg_half_mul_self {u : ℝ} (hu0 : 0 < u) :
    u ^ (-(1 : ℝ) / 2) * u = u ^ ((1 : ℝ) / 2) := by
  have hp : u ^ (-(1 : ℝ) / 2) * u ^ (1 : ℝ) = u ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hu0]; norm_num
  simpa [Real.rpow_one] using hp

/-- For all $\zeta > 0$, the Imkeller–Lederer function satisfies $\Psi(\zeta) > -1/2$. -/
theorem imkellerPsi_gt_neg_half {ζ : ℝ} (hζ : 0 < ζ) : -(1 : ℝ) / 2 < imkellerPsi ζ := by
  rw [imkellerPsi_of_pos hζ]
  have hden_pos := imkellerPsi_denom_pos hζ
  have hden_int := integrableOn_imkeller_denom hζ
  have hhalf_int := integrableOn_imkeller_half hζ
  have hsplit : (∫ u in Ioi (0 : ℝ),
      u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
        Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) =
      ζ ^ ((1 : ℝ) / 3) * (∫ u in Ioi (0 : ℝ),
        u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) -
      ∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) := by
    rw [← integral_const_mul, ← MeasureTheory.integral_sub (hhalf_int.const_mul _) hden_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hpow := rpow_neg_half_mul_self hu
    linear_combination
      (ζ ^ ((1 : ℝ) / 3) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) * hpow
  have hhalf_pos : 0 < ∫ u in Ioi (0 : ℝ),
      u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) := by
    have hb_pos : 0 < ∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6) := by
      have heq := integral_rpow_mul_exp_neg_mul_cube_Ioi (a := 1 / 2) (r := 1 / 6)
        (by norm_num) (by norm_num)
      have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      have hpos : 0 < (1 / 3) * (1 / (1 / 6 : ℝ)) ^ ((1 : ℝ) / 2) * Real.Gamma (1 / 2) := by
        positivity
      rw [show (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) =
        fun u ↦ u ^ (3 * (1 / 2 : ℝ) - 1) * Real.exp (-(1 / 6 : ℝ) * u ^ 3) by
          ext u; congr 2 <;> ring, heq]
      exact hpos
    have hb_int : IntegrableOn (fun u : ℝ ↦ u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_cube_Ioi (p := 1 / 2) (r := 1 / 6)
        (by norm_num) (by norm_num)).congr_fun
        (fun u _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioi
    refine lt_of_lt_of_le hb_pos
      (setIntegral_mono_on hb_int hhalf_int measurableSet_Ioi fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hu0 _).le
    have hnn : 0 ≤ u / (2 * ζ ^ ((2 : ℝ) / 3)) := by positivity
    linarith
  rw [hsplit]
  have hpos_prod : 0 < ζ ^ ((1 : ℝ) / 3) * ∫ u in Ioi (0 : ℝ),
      u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) :=
    mul_pos (Real.rpow_pos_of_pos hζ _) hhalf_pos
  rw [div_lt_div_iff₀ (by norm_num) hden_pos]
  linarith

/-- Large-$\zeta$ asymptotic match $\lim_{\zeta \to \infty} \zeta^{-1/3} \Psi(\zeta) = \gamma_0$
between the Imkeller–Lederer function and the Airy–shear constant `airyGamma0`. -/
theorem tendsto_imkellerPsi_airyGamma0 :
    Tendsto (fun ζ : ℝ ↦ ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) atTop (𝓝 airyGamma0) := by
  let F_num : ℝ → ℝ → ℝ := fun ζ u ↦
    u ^ (-(1 : ℝ) / 2) * (u - ζ ^ (-(1 : ℝ) / 3)) *
      Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
  let F_den : ℝ → ℝ → ℝ := fun ζ u ↦
    u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
  let b_den : ℝ → ℝ := fun u ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + 1 ^ 2 * u / 2)
  let b_num : ℝ → ℝ := fun u ↦
    u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + 1 ^ 2 * u / 2) + b_den u
  have hb_den_int : IntegrableOn b_den (Ioi 0) :=
    integrableOn_rpow_exp_cubic_linear 1 (-(1 : ℝ) / 2) (by norm_num)
  have hb_num_int : IntegrableOn b_num (Ioi 0) :=
    (integrableOn_rpow_exp_cubic_linear 1 ((1 : ℝ) / 2) (by norm_num)).add hb_den_int
  have hζ_neg_lim : Tendsto (fun ζ : ℝ ↦ ζ ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    rw [show -(1 : ℝ) / 3 = -(1 / 3 : ℝ) by ring]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hexp_lim : ∀ u : ℝ,
      Tendsto (fun ζ : ℝ ↦ Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) atTop
        (𝓝 (Real.exp (-u ^ 3 / 6))) := by
    intro u
    have hdiv : Tendsto (fun ζ : ℝ ↦ u / (2 * ζ ^ ((2 : ℝ) / 3))) atTop (𝓝 0) := by
      have hp : Tendsto (fun ζ : ℝ ↦ (ζ ^ ((2 : ℝ) / 3))⁻¹) atTop (𝓝 0) := by
        simpa [Real.rpow_neg] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).congr'
          (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ hζ
              rw [Real.rpow_neg (by linarith)])
      rw [show (fun ζ : ℝ ↦ u / (2 * ζ ^ ((2 : ℝ) / 3))) =
        fun ζ ↦ (u / 2) * (ζ ^ ((2 : ℝ) / 3))⁻¹ by ext ζ; ring]
      simpa using hp.const_mul (u / 2)
    exact (Real.continuous_exp.tendsto (-u ^ 3 / 6)).comp
      (by simpa using hdiv.const_add (-u ^ 3 / 6))
  have hden_lim : Tendsto (fun ζ : ℝ ↦ ∫ u in Ioi (0 : ℝ), F_den ζ u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      b_den ?_ ?_ hb_den_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ _
      exact (measurable_id.pow_const _).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ hζ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hζ23 : 1 ≤ ζ ^ ((2 : ℝ) / 3) := Real.one_le_rpow hζ (by norm_num)
      have hdiv : u / (2 * ζ ^ ((2 : ℝ) / 3)) ≤ 1 ^ 2 * u / 2 := by
        rw [one_pow, one_mul]; exact div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
      rw [Real.norm_eq_abs]; dsimp only [F_den, b_den]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (Real.rpow_pos_of_pos hu0 _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact (hexp_lim u).const_mul _
  have hnum_lim : Tendsto (fun ζ : ℝ ↦ ∫ u in Ioi (0 : ℝ), F_num ζ u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      b_num ?_ ?_ hb_num_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ _
      exact ((measurable_id.pow_const _).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ hζ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hζ23 : 1 ≤ ζ ^ ((2 : ℝ) / 3) := Real.one_le_rpow hζ (by norm_num)
      have hζ13 : |ζ ^ (-(1 : ℝ) / 3)| ≤ 1 := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hζ (by norm_num)
      have hdiv : u / (2 * ζ ^ ((2 : ℝ) / 3)) ≤ 1 ^ 2 * u / 2 := by
        rw [one_pow, one_mul]; exact div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
      have hpow := rpow_neg_half_mul_self hu0
      rw [Real.norm_eq_abs]; dsimp only [F_num, b_num, b_den]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos (Real.exp_pos _)]
      have hsub : |u - ζ ^ (-(1 : ℝ) / 3)| ≤ u + 1 := by
        have hs := abs_sub u (ζ ^ (-(1 : ℝ) / 3)); rw [abs_of_pos hu0] at hs; linarith
      have hm1 := mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos hu0 (-(1 : ℝ) / 2)).le
      have hexp := Real.exp_le_exp.mpr (by linarith :
        -u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)) ≤ -u ^ 3 / 6 + 1 ^ 2 * u / 2)
      calc u ^ (-(1 : ℝ) / 2) * |u - ζ ^ (-(1 : ℝ) / 3)| *
            Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
          ≤ (u ^ (-(1 : ℝ) / 2) * (u + 1)) * Real.exp (-u ^ 3 / 6 + 1 ^ 2 * u / 2) :=
            mul_le_mul hm1 hexp (Real.exp_pos _).le (by positivity)
        _ = u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + 1 ^ 2 * u / 2) +
              u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + 1 ^ 2 * u / 2) := by
            linear_combination Real.exp (-u ^ 3 / 6 + 1 ^ 2 * u / 2) * hpow
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hpow := rpow_neg_half_mul_self hu0
      have hlin : Tendsto (fun ζ : ℝ ↦ u ^ (-(1 : ℝ) / 2) * (u - ζ ^ (-(1 : ℝ) / 3))) atTop
          (𝓝 (u ^ ((1 : ℝ) / 2))) := by
        rw [← hpow]
        simpa using (tendsto_const_nhds.sub hζ_neg_lim).const_mul (u ^ (-(1 : ℝ) / 2))
      exact hlin.mul (hexp_lim u)
  have hquot : Tendsto
      (fun ζ : ℝ ↦ (1 / 2 * ∫ u in Ioi (0 : ℝ), F_num ζ u) / (∫ u in Ioi (0 : ℝ), F_den ζ u))
      atTop (𝓝 airyGamma0) := by
    rw [airyGamma0_eq_integral_ratio]
    exact (hnum_lim.const_mul (1 / 2)).div hden_lim
      integral_rpow_neg_half_exp_neg_cube_div_six_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ hζ
  have hζ0 : 0 < ζ := by linarith
  have hint_eq : (∫ u in Ioi (0 : ℝ), F_num ζ u) =
      ∫ u in Ioi (0 : ℝ), ζ ^ (-(1 : ℝ) / 3) *
        (u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
          Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [F_num]
      have h1 := rpow_third_mul_neg_third hζ0
      linear_combination
        -(u ^ (-(1 : ℝ) / 2) * u * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) * h1
  dsimp only [F_den]
  rw [hint_eq, integral_const_mul, imkellerPsi_of_pos hζ0, ← mul_div_assoc,
    mul_left_comm (ζ ^ (-(1 : ℝ) / 3)) (1 / 2)]

/-! ### 2. Intermediate projective integrand `imkellerPhi` and generator `imkellerM3` -/

/-- Rescaled Furstenberg–Khasminskii integrand
$\Phi_\zeta(w) = \zeta^{1/3} \Phi(w) - \frac{1}{1 + w^2}$ for the intermediate regime. -/
def imkellerPhi (ζ w : ℝ) : ℝ :=
  ζ ^ ((1 : ℝ) / 3) * shearPhi w - 1 / (1 + w ^ 2)

lemma imkellerPhi_def (ζ w : ℝ) :
    imkellerPhi ζ w = ζ ^ ((1 : ℝ) / 3) * shearPhi w - 1 / (1 + w ^ 2) := by
  rfl

@[simp, grind =]
lemma imkellerPhi_apply (ζ w : ℝ) :
    imkellerPhi ζ w = ζ ^ ((1 : ℝ) / 3) * shearPhi w - 1 / (1 + w ^ 2) := by
  rfl

lemma imkellerPhi_zero (ζ : ℝ) : imkellerPhi ζ 0 = -1 := by
  simp [imkellerPhi_apply]

/-- Uniform bound $|\Phi_\zeta(w)| \le \zeta^{1/3} + 1$ for all $\zeta \ge 0$ and
$w \in \mathbb{R}$. -/
theorem abs_imkellerPhi_le {ζ : ℝ} (hζ : 0 ≤ ζ) (w : ℝ) :
    |imkellerPhi ζ w| ≤ ζ ^ ((1 : ℝ) / 3) + 1 := by
  rw [imkellerPhi_apply]
  have h1 : |ζ ^ ((1 : ℝ) / 3) * shearPhi w| ≤ ζ ^ ((1 : ℝ) / 3) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hζ _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hζ _) (abs_shearPhi_le_one w)
  have h2 : |1 / (1 + w ^ 2)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg w]) (by positivity)
  linarith [abs_sub (ζ ^ ((1 : ℝ) / 3) * shearPhi w) (1 / (1 + w ^ 2))]

/-- Intermediate fast projective diffusion generator
$\mathcal{M}_{3,\zeta} G(w) = \zeta^{1/3} \mathcal{M}_0 G(w) + w G'(w)$. -/
def imkellerM3 (ζ : ℝ) (G : ℝ → ℝ) (w : ℝ) : ℝ :=
  ζ ^ ((1 : ℝ) / 3) * shearM0 G w + w * deriv G w

lemma imkellerM3_def (ζ : ℝ) (G : ℝ → ℝ) (w : ℝ) :
    imkellerM3 ζ G w = ζ ^ ((1 : ℝ) / 3) * shearM0 G w + w * deriv G w := by
  rfl

@[simp, grind =]
lemma imkellerM3_apply (ζ : ℝ) (G : ℝ → ℝ) (w : ℝ) :
    imkellerM3 ζ G w = ζ ^ ((1 : ℝ) / 3) * shearM0 G w + w * deriv G w := by
  rfl

/-! ### 3. Intermediate adjoint ODE solution family and compact-set uniform bounds -/

/-- Explicit smooth adjoint ODE solution
$G_\zeta(w) = G_{\zeta^{-1/3},\, \zeta^{-1/3} \Psi(\zeta)}(w)$ to
$\mathcal{M}_{3,\zeta} G_\zeta(w) = \Phi_\zeta(w) - \Psi(\zeta)$. -/
def imkellerAdjointG (ζ w : ℝ) : ℝ :=
  adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) w

lemma imkellerAdjointG_def (ζ w : ℝ) :
    imkellerAdjointG ζ w =
      adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) w := by
  rfl

/-- Projective lift $\widetilde{G}_\zeta(\vartheta)$ of `imkellerAdjointG ζ` via
$w = \tan \vartheta$. -/
def imkellerAdjointLift (ζ θ : ℝ) : ℝ :=
  adjointLift (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) θ

lemma imkellerAdjointLift_def (ζ θ : ℝ) :
    imkellerAdjointLift ζ θ =
      adjointLift (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) θ := by
  rfl

/-- Smoothness of `imkellerAdjointG ζ` on $\mathbb{R}$. -/
theorem contDiff_imkellerAdjointG (ζ : ℝ) : ContDiff ℝ ∞ (imkellerAdjointG ζ) :=
  contDiff_adjointSolG _ _

/-- Projective lift identity $\widetilde{G}_\zeta(\vartheta) = G_\zeta(\tan \vartheta)$ wherever
$\cos \vartheta \neq 0$. -/
theorem imkellerAdjointLift_of_cos_ne_zero (ζ : ℝ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    imkellerAdjointLift ζ θ = imkellerAdjointG ζ (Real.tan θ) := by
  rw [imkellerAdjointLift_def, imkellerAdjointG_def, adjointLift_of_cos_ne_zero hcos]

/-- For every $\zeta > 0$, `imkellerAdjointG ζ` solves the intermediate adjoint ODE
$\mathcal{M}_{3,\zeta} G_\zeta(w) = \Phi_\zeta(w) - \Psi(\zeta)$ on $\mathbb{R}$. -/
theorem imkellerM3_imkellerAdjointG {ζ : ℝ} (hζ : 0 < ζ) (w : ℝ) :
    imkellerM3 ζ (imkellerAdjointG ζ) w = imkellerPhi ζ w - imkellerPsi ζ := by
  have hG_eq : imkellerAdjointG ζ =
      adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) := rfl
  have h1 := rpow_third_mul_neg_third hζ
  have hode := shearM0_adjointSolG_add
    (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) w
  rw [imkellerM3_apply, imkellerPhi_apply, hG_eq]
  have hmul := congrArg (fun x ↦ ζ ^ ((1 : ℝ) / 3) * x) hode
  have hlhs : ζ ^ ((1 : ℝ) / 3) *
      (shearM0 (adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ)) w +
        ζ ^ (-(1 : ℝ) / 3) * w *
          deriv (adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ)) w) =
      ζ ^ ((1 : ℝ) / 3) *
        shearM0 (adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ)) w +
        w * deriv (adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ)) w := by
    linear_combination
      (w * deriv (adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ)) w) * h1
  have hrhs : ζ ^ ((1 : ℝ) / 3) *
      (shearPhi w - ζ ^ (-(1 : ℝ) / 3) / (1 + w ^ 2) -
        ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) =
      ζ ^ ((1 : ℝ) / 3) * shearPhi w - 1 / (1 + w ^ 2) - imkellerPsi ζ := by
    linear_combination (-1 / (1 + w ^ 2) - imkellerPsi ζ) * h1
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma imkeller_gaussian_moment {ζ : ℝ} (hζ : 0 < ζ) :
    (∫ t in Ioi (0 : ℝ),
      ((ζ ^ (-(1 : ℝ) / 3) - t) / 2 + ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) *
        t ^ (-(1 : ℝ) / 2) *
        Real.exp (-t ^ 3 / 6 + (ζ ^ (-(1 : ℝ) / 3)) ^ 2 * t / 2)) = 0 := by
  have h1 := rpow_third_mul_neg_third hζ
  have hpos : ζ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hζ _).ne'
  apply mul_left_cancel₀ hpos
  rw [mul_zero, ← integral_const_mul]
  have hden_int := integrableOn_imkeller_denom hζ
  have hnum_int : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) * (t * ζ ^ ((1 : ℝ) / 3) - 1) *
        Real.exp (-t ^ 3 / 6 + t / (2 * ζ ^ ((2 : ℝ) / 3)))) (Ioi 0) := by
    have hhalf := integrableOn_imkeller_half hζ
    refine IntegrableOn.congr_fun ((hhalf.const_mul (ζ ^ ((1 : ℝ) / 3))).sub hden_int)
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have hpow : t ^ (-(1 : ℝ) / 2) * t = t ^ ((1 : ℝ) / 2) := by
      have hp : t ^ (-(1 : ℝ) / 2) * t ^ (1 : ℝ) = t ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add ht0]; norm_num
      simpa [Real.rpow_one] using hp
    simp only [Pi.sub_apply]
    linear_combination
      -(ζ ^ ((1 : ℝ) / 3) * Real.exp (-t ^ 3 / 6 + t / (2 * ζ ^ ((2 : ℝ) / 3)))) * hpow
  have hcongr : (∫ t in Ioi (0 : ℝ),
      ζ ^ ((1 : ℝ) / 3) *
        (((ζ ^ (-(1 : ℝ) / 3) - t) / 2 + ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) *
          t ^ (-(1 : ℝ) / 2) *
          Real.exp (-t ^ 3 / 6 + (ζ ^ (-(1 : ℝ) / 3)) ^ 2 * t / 2))) =
      ∫ t in Ioi (0 : ℝ),
        (-(1 / 2) * (t ^ (-(1 : ℝ) / 2) * (t * ζ ^ ((1 : ℝ) / 3) - 1) *
            Real.exp (-t ^ 3 / 6 + t / (2 * ζ ^ ((2 : ℝ) / 3)))) +
          imkellerPsi ζ * (t ^ (-(1 : ℝ) / 2) *
            Real.exp (-t ^ 3 / 6 + t / (2 * ζ ^ ((2 : ℝ) / 3))))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [rpow_neg_one_third_sq_eq hζ t]
    linear_combination
      ((1 / 2 + imkellerPsi ζ) * t ^ (-(1 : ℝ) / 2) *
        Real.exp (-t ^ 3 / 6 + t / (2 * ζ ^ ((2 : ℝ) / 3)))) * h1
  rw [hcongr, MeasureTheory.integral_add (hnum_int.const_mul _) (hden_int.const_mul _),
    integral_const_mul, integral_const_mul, imkellerPsi_of_pos hζ,
    div_mul_cancel₀ _ (imkellerPsi_denom_pos hζ).ne']
  ring

/-- For every $\zeta > 0$, the projective lift `imkellerAdjointLift ζ` is smooth ($C^\infty$) and
$\pi$-periodic on $\mathbb{R}$. -/
theorem contDiff_imkellerAdjointLift {ζ : ℝ} (hζ : 0 < ζ) :
    ContDiff ℝ ∞ (imkellerAdjointLift ζ) ∧ Function.Periodic (imkellerAdjointLift ζ) Real.pi :=
  contDiff_adjointLift (imkeller_gaussian_moment hζ)

/-- Uniform bounds on `|imkellerAdjointG ζ w|`, `|(1 + w^2) (imkellerAdjointG ζ)'(w)|`, and
`|(1 + w^2) (imkellerAdjointG ζ)''(w)|` over any compact parameter set $D_1 \subseteq (0, \infty)$
and all $w \in \mathbb{R}$. -/
theorem exists_uniform_bound_imkellerAdjointG {D₁ : Set ℝ}
    (hD₁_comp : IsCompact D₁) (hD₁_pos : D₁ ⊆ Ioi 0) :
    ∃ C > 0, ∀ ζ ∈ D₁, ∀ w : ℝ,
      |imkellerAdjointG ζ w| ≤ C ∧
      |(1 + w ^ 2) * deriv (imkellerAdjointG ζ) w| ≤ C ∧
      |(1 + w ^ 2) * deriv (deriv (imkellerAdjointG ζ)) w| ≤ C := by
  have hα_cont : ContinuousOn (fun ζ : ℝ ↦ ζ ^ (-(1 : ℝ) / 3)) D₁ := fun ζ hζ ↦
    (Real.continuousAt_rpow_const ζ (-(1 : ℝ) / 3) (Or.inl (hD₁_pos hζ).ne')).continuousWithinAt
  obtain ⟨A₀, hA₀⟩ := hD₁_comp.exists_bound_of_continuousOn hα_cont
  set A : ℝ := max 0 A₀
  have hA : 0 ≤ A := le_max_left 0 A₀
  let topInt : ℝ := ∫ u in Ioi (0 : ℝ),
    u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + A ^ 2 * u / 2)
  let botInt : ℝ := ∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)
  have htop_nn : 0 ≤ topInt := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
    have hu0 : 0 < u := hu
    exact mul_nonneg (Real.rpow_pos_of_pos hu0 _).le (Real.exp_pos _).le
  have hbot_pos : 0 < botInt := integral_rpow_neg_half_exp_neg_cube_div_six_pos
  set B : ℝ := A / 2 + topInt / (2 * botInt)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_uniform_bound_adjointSolG A B hA hB
  refine ⟨C, hC_pos, fun ζ hζ_mem w ↦ ?_⟩
  have hζ : 0 < ζ := hD₁_pos hζ_mem
  have hα_le : |ζ ^ (-(1 : ℝ) / 3)| ≤ A :=
    (Real.norm_eq_abs _ ▸ hA₀ ζ hζ_mem).trans (le_max_right 0 A₀)
  have hc_le : |ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ| ≤ B := by
    have hα_nn : 0 ≤ ζ ^ (-(1 : ℝ) / 3) := (Real.rpow_pos_of_pos hζ _).le
    have hα_le' : ζ ^ (-(1 : ℝ) / 3) ≤ A := by rwa [abs_of_nonneg hα_nn] at hα_le
    have hden_pos := imkellerPsi_denom_pos hζ
    have hden_ge : botInt ≤ ∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) := by
      have hb_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6))
          (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_cube_Ioi (p := -(1 : ℝ) / 2) (r := 1 / 6)
          (by norm_num) (by norm_num)).congr_fun
          (fun u _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioi
      refine setIntegral_mono_on hb_int (integrableOn_imkeller_denom hζ) measurableSet_Ioi
        fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hu0 _).le
      have hnn : 0 ≤ u / (2 * ζ ^ ((2 : ℝ) / 3)) := by positivity
      linarith
    have hnum_eq : ζ ^ (-(1 : ℝ) / 3) *
        (∫ u in Ioi (0 : ℝ),
          u ^ (-(1 : ℝ) / 2) * (u * ζ ^ ((1 : ℝ) / 3) - 1) *
            Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) =
        (∫ u in Ioi (0 : ℝ),
          u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) -
        ζ ^ (-(1 : ℝ) / 3) * (∫ u in Ioi (0 : ℝ),
          u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) := by
      have h1 := rpow_third_mul_neg_third hζ
      rw [← integral_const_mul, ← integral_const_mul,
        ← MeasureTheory.integral_sub (integrableOn_imkeller_half hζ)
          ((integrableOn_imkeller_denom hζ).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      have hpow := rpow_neg_half_mul_self hu0
      linear_combination
        (u ^ (-(1 : ℝ) / 2) * u * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) * h1 +
          Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) * hpow
    have hhalf_le : (∫ u in Ioi (0 : ℝ),
        u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))) ≤ topInt := by
      refine setIntegral_mono_on (integrableOn_imkeller_half hζ)
        (integrableOn_rpow_exp_cubic_linear A ((1 : ℝ) / 2) (by norm_num))
        measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hu0 _).le
      rw [← rpow_neg_one_third_sq_eq hζ u]
      have hsq : (ζ ^ (-(1 : ℝ) / 3)) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hα_nn hα_le' 2
      nlinarith [hu0.le]
    have hhalf_nn : 0 ≤ ∫ u in Ioi (0 : ℝ),
        u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3))) :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
        have hu0 : 0 < u := hu
        exact mul_nonneg (Real.rpow_pos_of_pos hu0 _).le (Real.exp_pos _).le
    rw [imkellerPsi_of_pos hζ, ← mul_div_assoc, mul_left_comm (ζ ^ (-(1 : ℝ) / 3)) (1 / 2), hnum_eq,
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hden_pos]
    set I_den := ∫ u in Ioi (0 : ℝ),
      u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
    set I_half := ∫ u in Ioi (0 : ℝ),
      u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6 + u / (2 * ζ ^ ((2 : ℝ) / 3)))
    have htri : |I_half - ζ ^ (-(1 : ℝ) / 3) * I_den| ≤ topInt + A * I_den := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hhalf_nn, abs_mul, abs_of_nonneg hα_nn, abs_of_pos hden_pos]
      linarith [mul_le_mul_of_nonneg_right hα_le' hden_pos.le]
    have hq1 : (1 / 2) * (topInt + A * I_den) / I_den = A / 2 + topInt / (2 * I_den) := by
      field_simp [hden_pos.ne']; ring
    have hq2 : topInt / (2 * I_den) ≤ topInt / (2 * botInt) :=
      div_le_div_of_nonneg_left htop_nn (by positivity) (by linarith)
    calc 1 / 2 * |I_half - ζ ^ (-(1 : ℝ) / 3) * I_den| / I_den
        ≤ (1 / 2) * (topInt + A * I_den) / I_den :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (by norm_num)) hden_pos.le
      _ = A / 2 + topInt / (2 * I_den) := hq1
      _ ≤ B := by dsimp [B]; linarith
  have hG_eq : imkellerAdjointG ζ =
      adjointSolG (ζ ^ (-(1 : ℝ) / 3)) (ζ ^ (-(1 : ℝ) / 3) * imkellerPsi ζ) := rfl
  rw [hG_eq]
  exact hC_bd _ _ hα_le hc_le (imkeller_gaussian_moment hζ) w

/-- Existence of a smooth ($C^\infty$) bounded family $(G_\zeta)_{\zeta > 0}$ solving
$\mathcal{M}_{3,\zeta} G_\zeta(w) = \Phi_\zeta(w) - \Psi(\zeta)$ on $\mathbb{R}$ with smooth
$\pi$-periodic lifts $\widetilde{G}_\zeta(\vartheta) = G_\zeta(\tan \vartheta)$ and uniform bounds
on $|G_\zeta(w)|$, $|(1 + w^2) G_\zeta'(w)|$, and $|(1 + w^2) G_\zeta''(w)|$ over any compact
parameter set $D_1 \subseteq (0, \infty)$. -/
theorem exists_smooth_bounded_imkellerM3_eq {D₁ : Set ℝ}
    (hD₁_comp : IsCompact D₁) (hD₁_pos : D₁ ⊆ Ioi 0) :
    ∃ (G G_tilde : ℝ → ℝ → ℝ) (C : ℝ),
      0 < C ∧
      (∀ ζ > 0, ContDiff ℝ ∞ (G ζ) ∧ ContDiff ℝ ∞ (G_tilde ζ) ∧
        Function.Periodic (G_tilde ζ) Real.pi ∧
        (∀ θ : ℝ, Real.cos θ ≠ 0 → G_tilde ζ θ = G ζ (Real.tan θ)) ∧
        (∀ w : ℝ, imkellerM3 ζ (G ζ) w = imkellerPhi ζ w - imkellerPsi ζ)) ∧
      (∀ ζ ∈ D₁, ∀ w : ℝ,
        |G ζ w| ≤ C ∧
        |(1 + w ^ 2) * deriv (G ζ) w| ≤ C ∧
        |(1 + w ^ 2) * deriv (deriv (G ζ)) w| ≤ C) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_uniform_bound_imkellerAdjointG hD₁_comp hD₁_pos
  refine ⟨imkellerAdjointG, imkellerAdjointLift, C, hC_pos, ?_, hC_bd⟩
  intro ζ hζ
  obtain ⟨hlift_smooth, hlift_per⟩ := contDiff_imkellerAdjointLift hζ
  exact ⟨contDiff_imkellerAdjointG ζ, hlift_smooth, hlift_per,
    fun _ hcos ↦ imkellerAdjointLift_of_cos_ne_zero ζ hcos, imkellerM3_imkellerAdjointG hζ⟩

/-- Non-tautology witness: for every $\zeta > 0$, no constant function solves
$\mathcal{M}_{3,\zeta} G(w) = \Phi_\zeta(w) - \Psi(\zeta)$ on $\mathbb{R}$, since
$\Phi_\zeta(0) - \Psi(\zeta) = -1 - \Psi(\zeta) < -1/2 < 0$. -/
theorem not_imkellerM3_const_eq {ζ : ℝ} (hζ : 0 < ζ) (k : ℝ) :
    ¬ ∀ w : ℝ, imkellerM3 ζ (fun _ : ℝ ↦ k) w = imkellerPhi ζ w - imkellerPsi ζ := by
  intro hall
  have h0 := hall 0
  simp only [imkellerM3_apply, shearM0_apply, deriv_const', mul_zero, add_zero,
    imkellerPhi_zero] at h0
  linarith [imkellerPsi_gt_neg_half hζ]

end Papers.arxiv_2312_03962

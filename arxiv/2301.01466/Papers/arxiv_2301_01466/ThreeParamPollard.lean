module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "A Probabilistic
   Perspective on Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function",
   arXiv:2301.01466v1, https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2301_01466.GenGammaMixture
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Three-Parameter Pollard Distribution and Prabhakar Complete Monotonicity

This module completes the formalization of Section 5 (`\label{sec:genmain}`, `thm:ML3par`) of
Nomvelo Karabo Sibisi, *A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity
of the Mittag-Leffler Function* (`arXiv:2301.01466v1`).

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `gamma_mul_rpow_mul_prabhakar_eq_integral_wThree`,
  `gamma_mul_rpow_mul_prabhakar_eq_integral_scale`, `tendsto_genGammaMixtureDensity_eq_gamma_mul`:
  repaired three-parameter Prabhakar integral representation (`thm:ML3par`, `(eq:ML3par)` with
  the $\Gamma(\gamma) x^{\beta - 1}$ scaling factor).
* `pollardThreeDensity`, `pollardThreeCDF`, `pollardThreeMeasure`, `pollardThreeNNMeasure`:
  three-parameter Pollard density $p_{\alpha, \beta}^\gamma$, CDF $P_{\alpha, \beta}^\gamma$, and
  finite representing measure of total mass $\Gamma(\beta)^{-1}$.
* `integrableOn_pollardThreeDensity`, `integral_pollardThreeDensity_Ioi`,
  `isFiniteMeasure_pollardThreeMeasure`, `pollardThreeCDF_eq_integral_wThree`,
  `pollardThreeCDF_eq_integral_causalConv`: integrability, total mass, and equivalent integral
  representations of $P_{\alpha, \beta}^\gamma$ (`eq:PollardP3par`).
* `prabhakar_neg_mul_rpow_eq_laplace_pollardThreeDensity`,
  `prabhakar_neg_eq_laplace_pollardThreeDensity`, `representsLaplace_pollardThreeNNMeasure`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_neg`: Laplace representation and complete
  monotonicity of $x \mapsto E_{\alpha, \beta}^\gamma(-x)$ (`thm:ML3par`).
* `integrableOn_exp_neg_mul_rpow_mul_prabhakar_of_pos`,
  `integral_exp_neg_mul_rpow_mul_prabhakar_of_pos`,
  `integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_of_pos`,
  `integral_exp_neg_mul_rpow_mul_mittagLeffler_of_pos`,
  `integrableOn_exp_neg_mul_mittagLefflerOne_of_pos`,
  `integral_exp_neg_mul_mittagLefflerOne_of_pos`: full-half-line Laplace transform identities on
  $s > 0$ for all $\lambda > 0$ (`eq:LaplaceML3par`, `eq:LaplaceML2par`, `eq:LaplaceML`, and the
  bottom arrows of the commutative diagrams `eq:Fellerdiagram` and `eq:CommutativeDiagram`).

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`, Section 5):
* `\label{thm:ML3par}`, `\label{eq:ML3par}`: `gamma_mul_rpow_mul_prabhakar_eq_integral_wThree`,
  `gamma_mul_rpow_mul_prabhakar_eq_integral_scale`, `tendsto_genGammaMixtureDensity_eq_gamma_mul`,
  `prabhakar_neg_mul_rpow_eq_laplace_pollardThreeDensity`,
  `prabhakar_neg_eq_laplace_pollardThreeDensity`, `representsLaplace_pollardThreeNNMeasure`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_neg`.
* `\label{eq:PollardP3par}`: `pollardThreeDensity`, `pollardThreeCDF`, `pollardThreeMeasure`,
  `pollardThreeNNMeasure`, `pollardThreeCDF_eq_integral_wThree`,
  `pollardThreeCDF_eq_integral_causalConv`.
* `\label{eq:LaplaceML3par}`, `\label{eq:LaplaceML}` (and the
  commutative diagrams `\label{eq:Fellerdiagram}` and `\label{eq:CommutativeDiagram}`):
  `integrableOn_exp_neg_mul_rpow_mul_prabhakar_of_pos`,
  `integral_exp_neg_mul_rpow_mul_prabhakar_of_pos`,
  `integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_of_pos`,
  `integral_exp_neg_mul_rpow_mul_mittagLeffler_of_pos`,
  `integrableOn_exp_neg_mul_mittagLefflerOne_of_pos`,
  `integral_exp_neg_mul_mittagLefflerOne_of_pos`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2301_01466/MainTheorem.lean` for
compiling counterexamples to the omitted factors in `(eq:ML3par)` and `(eq:PollardP3par)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2301_01466

/-! ### Prabhakar Integral Representation (`thm:ML3par`) -/

private lemma continuousOn_integral_wThree_inv_mul_exp {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hlam : 0 < lam) :
    ContinuousOn
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))
      (Ioi 0) := by
  let g := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
  have hg : Measurable g := measurable_causalConv
    (measurable_riemannLiouvilleKernel (β - α * γ)) (measurable_stableSubDensity (2 * α) 1)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
      (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u
  have heq : EqOn
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))
      (fun x : ℝ ↦ α * x ^ (β - 1) * ∫ u in Ioi (0 : ℝ),
        (u ^ (-β) * g u) * Real.exp (-(lam * (x ^ α * u ^ (-α)))))
      (Ioi 0) := fun x hx ↦ by
    have hx0 : 0 < x := mem_Ioi.mp hx
    dsimp only
    rw [integral_comp_inv_rpow_Ioi hα0 hx0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hsc := wThree_mul_rpow_exp_eq_scale (α := α) (β := β) (γ := γ)
      (r := 0) (lam := lam) hα0 hα1 hx0 hu
    simp only [zero_sub, Real.rpow_neg_one, mul_zero, zero_add, neg_zero] at hsc
    exact hsc
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
    Or.inl (mem_Ioi.mp hx).ne')).mul ?_
  have hbound_int := integrableOn_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ le_rfl
  simp only [mul_zero, neg_zero, zero_sub] at hbound_int
  refine continuousOn_of_dominated (bound := fun u : ℝ ↦ u ^ (-β) * g u)
    (fun x _ ↦ ?_) (fun x hx ↦ ?_) hbound_int ?_
  · exact (((measurable_id.pow_const (-β)).mul hg).mul (Real.measurable_exp.comp
      (measurable_const.mul
        (measurable_const.mul (measurable_id.pow_const (-α)))).neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnn : 0 ≤ (u ^ (-β) * g u) * Real.exp (-(lam * (x ^ α * u ^ (-α)))) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _) (hg_nn u)) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _) (hg_nn u))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le
        (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le α)
          (Real.rpow_nonneg (mem_Ioi.mp hu).le _)))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    exact continuousOn_const.mul (ContinuousOn.rexp (continuousOn_const.mul
      ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
        continuousOn_const)).neg)

private lemma lintegral_exp_neg_mul_integral_wThree {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hlam : 0 < lam) (hs : 0 < s) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t))) =
      ENNReal.ofReal (Real.Gamma γ * (s ^ (α * γ - β) / (lam + s ^ α) ^ γ)) := by
  let g := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
  have hg : Measurable g := measurable_causalConv
    (measurable_riemannLiouvilleKernel (β - α * γ)) (measurable_stableSubDensity (2 * α) 1)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
      (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(s * p.1)) *
        (p.2 ^ ((β - 1) / α) * g (p.1 * p.2 ^ (-1 / α))) * p.2⁻¹ * Real.exp (-(lam * p.2)))) :=
    ((((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      ((measurable_snd.pow_const ((β - 1) / α)).mul
        (hg.comp (measurable_fst.mul (measurable_snd.pow_const (-1 / α)))))).mul
      measurable_snd.inv).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg)).ennreal_ofReal
  have hstep_x : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        (t ^ ((β - 1) / α) * g (x * t ^ (-1 / α))) * t⁻¹ * Real.exp (-(lam * t))) := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hint_t := integrableOn_wThree_mul_rpow_exp hα0 hα1 hγ hβ hx0 le_rfl hlam.le
    have hint_xt : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * x)) *
        (wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))) (Ioi 0) volume :=
      IntegrableOn.congr_fun (hint_t.const_mul (Real.exp (-(s * x))))
        (fun _ _ ↦ by rw [zero_sub, Real.rpow_neg_one]) measurableSet_Ioi
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_xt
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := mem_Ioi.mp ht
        dsimp only
        rw [wThree_eq_scale_causalConv hα0 hα1 ht0 hx0]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (hg_nn _)) (inv_nonneg.mpr ht0.le))
          (Real.exp_pos _).le))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [wThree_eq_scale_causalConv hα0 hα1 (mem_Ioi.mp ht) hx0]; congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep_x,
    lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        (t ^ ((β - 1) / α) * g (x * t ^ (-1 / α))) * t⁻¹ * Real.exp (-(lam * t))) =
      ENNReal.ofReal (s ^ (α * γ - β) * (t ^ (γ - 1) * Real.exp (-((lam + s ^ α) * t)))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hcongr_x : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
          (t ^ ((β - 1) / α) * g (x * t ^ (-1 / α))) * t⁻¹ * Real.exp (-(lam * t)))) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
          (t ^ (γ - 1) * Real.exp (-(lam * t)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hpow : t ^ γ * t⁻¹ = t ^ (γ - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← sub_eq_add_neg]
      rw [← wThree_eq_scale_causalConv hα0 hα1 ht0 hx0, wThree_def, ← hpow]; congr 1; ring
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
        (t ^ (γ - 1) * Real.exp (-(lam * t)))) (Ioi 0) volume := by
      have h0 := integrableOn_exp_neg_mul_causalConv_riemannLiouvilleKernel_stableSubDensity
        (α := α) (r := β - α * γ) (t := t) (s := s) (by linarith) hs
      exact IntegrableOn.congr_fun (h0.mul_const _)
        (fun _ _ ↦ by rw [rhoThree_eq]) measurableSet_Ioi
    rw [hcongr_x, ← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
            (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x))
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)),
      integral_mul_const]
    have hlap_x := laplace_causalConv_riemannLiouvilleKernel_stableSubDensity hα0 hα1
      (r := β - α * γ) (by linarith) ht0 hs
    rw [← rhoThree_eq] at hlap_x
    rw [hlap_x, neg_sub]
    congr 1
    calc s ^ (α * γ - β) * Real.exp (-(t * s ^ α)) * (t ^ (γ - 1) * Real.exp (-(lam * t)))
      _ = s ^ (α * γ - β) * (t ^ (γ - 1) * (Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)))) := by
          ring
      _ = s ^ (α * γ - β) * (t ^ (γ - 1) * Real.exp (-((lam + s ^ α) * t))) := by
          rw [← Real.exp_add]; congr 3; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have houter := (integrableOn_rpow_mul_exp_neg_mul_Ioi hγ hrate).const_mul (s ^ (α * γ - β))
  rw [← ofReal_integral_eq_lintegral_ofReal houter
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg hs.le _)
          (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hrate, one_div,
    Real.inv_rpow hrate.le]
  congr 1; ring

private lemma integrableOn_exp_neg_mul_integral_wThree {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))
      (Ioi 0) volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x)) *
      ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_integral_wThree_inv_mul_exp hα0 hα1 hγ hβ hlam)).aestronglyMeasurable
      measurableSet_Ioi
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hsame : ∫⁻ x in Ioi (0 : ℝ), ‖Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t))‖ₑ =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    refine Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_))
    rw [wThree_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x)) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
      (Real.exp_pos _).le
  rw [hsame, lintegral_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hs]
  exact ENNReal.ofReal_lt_top

/-- Repaired three-parameter Prabhakar integral representation (`thm:ML3par`; repairing the
missing $\Gamma(\gamma) x^{\beta - 1}$ factor in `(eq:ML3par)`):
for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, $\lambda > 0$, and $x > 0$,
$$\Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha) =
  \int_0^\infty w_{\alpha, \beta}^\gamma(x \mid t)\,t^{-1} e^{-\lambda t}\,dt.$$ -/
theorem gamma_mul_rpow_mul_prabhakar_eq_integral_wThree {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hlam : 0 < lam) (hx : 0 < x) :
    Real.Gamma γ * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) =
      ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)) := by
  have hβ0 : 0 < β := lt_trans (mul_pos hα0 hγ) hβ
  set s₀ : ℝ := (lam + 1) ^ (1 / α) + 1
  have hs₀ : 0 < s₀ := add_pos (Real.rpow_pos_of_pos (by linarith) _) one_pos
  have hbound : ∀ s ≥ s₀, |-lam| < s ^ α := fun s hs ↦ by
    rw [abs_neg, abs_of_pos hlam]
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by linarith) _).le
      (by linarith : (lam + 1) ^ (1 / α) < s) hα0
    have hinv : ((lam + 1) ^ (1 / α)) ^ α = lam + 1 := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ lam + 1), one_div_mul_cancel hα0.ne', Real.rpow_one]
    linarith
  have hf_cont : ContinuousOn
      (fun y : ℝ ↦ Real.Gamma γ * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α)))
      (Ioi 0) :=
    continuousOn_const.mul
      ((ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul
        ((Real.contDiff_prabhakar hα0 β γ).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦
            Or.inl (mem_Ioi.mp hy).ne'))))
  have hg_cont := continuousOn_integral_wThree_inv_mul_exp hα0 hα1 hγ hβ hlam
  have hf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) *
      (Real.Gamma γ * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α)))) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_exp_neg_mul_rpow_mul_prabhakar (w := -lam) hα0 hβ0 hγ hs₀
        (hbound s₀ le_rfl)).const_mul (Real.Gamma γ))
      (fun y _ ↦ by rw [neg_mul s₀ y]; ring) measurableSet_Ioi
  have hg_int := integrableOn_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hs₀
  have hlap : ∀ s ≥ s₀,
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          (Real.Gamma γ * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α))) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          ∫ t in Ioi (0 : ℝ), wThree α β γ t y * t⁻¹ * Real.exp (-(lam * t)) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hs₀ hs
    have h1 : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          (Real.Gamma γ * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α))) =
        Real.Gamma γ * (s ^ (α * γ - β) / (lam + s ^ α) ^ γ) := by
      have hpull : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
            (Real.Gamma γ * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α))) =
          Real.Gamma γ * ∫ y in Ioi (0 : ℝ),
            Real.exp (-s * y) * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul s _]; ring
      rw [hpull, Real.integral_exp_neg_mul_rpow_mul_prabhakar hα0 hβ0 hγ hspos (hbound s hs),
        sub_neg_eq_add, add_comm (s ^ α) lam]
    have h2 : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          ∫ t in Ioi (0 : ℝ), wThree α β γ t y * t⁻¹ * Real.exp (-(lam * t)) =
        Real.Gamma γ * (s ^ (α * γ - β) / (lam + s ^ α) ^ γ) := by
      have hint_s := integrableOn_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hspos
      have hlint_s := lintegral_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hspos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦
          mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
            rw [wThree_def]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
              (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
                (fun _ _ ↦ stableSubDensity_nonneg _ _ _) y)) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
              (Real.exp_pos _).le))] at hlint_s
      have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hspos α)
      exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
          rw [wThree_def]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
            (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
              (fun _ _ ↦ stableSubDensity_nonneg _ _ _) y)) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
            (Real.exp_pos _).le)) (by positivity)).mp hlint_s
    rw [h1, h2]
  exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap hx

/-- Unit-scale integral identity (`eq:limitgenmarginaldensity`, proof of `thm:ML3par`):
for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, $\lambda > 0$, and $x > 0$,
$$\Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha) =
  \int_0^\infty \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(x t^{-1/\alpha})\,
  t^{(\beta - 1)/\alpha - 1} e^{-\lambda t}\,dt.$$ -/
theorem gamma_mul_rpow_mul_prabhakar_eq_integral_scale {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hlam : 0 < lam) (hx : 0 < x) :
    Real.Gamma γ * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) =
      ∫ t in Ioi (0 : ℝ),
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) *
          t ^ ((β - 1) / α - 1) * Real.exp (-(lam * t)) := by
  rw [gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ hlam hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hpow : t ^ ((β - 1) / α) * t⁻¹ = t ^ ((β - 1) / α - 1) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← sub_eq_add_neg]
  rw [wThree_eq_scale_causalConv hα0 hα1 ht0 hx]
  calc t ^ ((β - 1) / α) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) *
        t⁻¹ * Real.exp (-(lam * t))
    _ = causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) *
          (t ^ ((β - 1) / α) * t⁻¹) * Real.exp (-(lam * t)) := by ring
    _ = _ := by rw [hpow]

/-- Combined three-parameter Gamma-mixture limit (`thm:ML3par`): for $0 < \alpha < 1$, $\gamma > 0$,
$\alpha \gamma < \beta$, $\mu > 0$, $\lambda > 0$, and $x > 0$,
$$\lim_{n \to \infty} \frac{n}{\mu} m_{\alpha, \beta}^\gamma(x \mid \mu / n, \lambda) =
  \Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha).$$ -/
theorem tendsto_genGammaMixtureDensity_eq_gamma_mul {α β γ μ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / μ) * genGammaMixtureDensity α β γ (μ / n) lam x)
      atTop (𝓝 (Real.Gamma γ * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)))) := by
  rw [gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ hlam hx]
  exact tendsto_genGammaMixtureDensity hα0 hα1 hγ hβ hμ hlam hx

/-! ### Three-Parameter Pollard Distribution and Complete Monotonicity -/

/-- Three-parameter Pollard density $p_{\alpha, \beta}^\gamma(u)$ (`eq:PollardP3par`):
$$p_{\alpha, \beta}^\gamma(u) = \frac{1}{\Gamma(\gamma)}
  \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(u^{-1/\alpha})\,u^{(\beta - 1)/\alpha - 1}$$
for $u > 0$, extended by $0$ for $u \le 0$. Total mass is $\Gamma(\beta)^{-1}$. -/
noncomputable def pollardThreeDensity (α β γ u : ℝ) : ℝ :=
  if 0 < u then
    (Real.Gamma γ)⁻¹ *
      causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
      u ^ ((β - 1) / α - 1)
  else 0

lemma pollardThreeDensity_def (α β γ u : ℝ) :
    pollardThreeDensity α β γ u =
      if 0 < u then
        (Real.Gamma γ)⁻¹ *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
          u ^ ((β - 1) / α - 1)
      else 0 := rfl

@[simp]
lemma pollardThreeDensity_of_pos (α β γ : ℝ) {u : ℝ} (hu : 0 < u) :
    pollardThreeDensity α β γ u =
      (Real.Gamma γ)⁻¹ *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
        u ^ ((β - 1) / α - 1) :=
  ite_eq_left hu

@[simp]
lemma pollardThreeDensity_of_nonpos (α β γ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    pollardThreeDensity α β γ u = 0 :=
  ite_eq_right (not_lt.mpr hu)

lemma pollardThreeDensity_nonneg {α β γ : ℝ} (hγ : 0 < γ) (hβ : α * γ < β) (u : ℝ) :
    0 ≤ pollardThreeDensity α β γ u := by
  rw [pollardThreeDensity_def]
  split_ifs with hu
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) _)) (Real.rpow_nonneg hu.le _)
  · exact le_rfl

@[fun_prop]
theorem measurable_pollardThreeDensity (α β γ : ℝ) : Measurable (pollardThreeDensity α β γ) := by
  have hg : Measurable (causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)) :=
    measurable_causalConv (measurable_riemannLiouvilleKernel (β - α * γ))
      (measurable_stableSubDensity (2 * α) 1)
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (hg.comp (measurable_id.pow_const (-1 / α)))).mul
    (measurable_id.pow_const ((β - 1) / α - 1)))

/-- Three-parameter Pollard distribution function (`eq:PollardP3par`):
$P_{\alpha, \beta}^\gamma(t) = \int_0^t p_{\alpha, \beta}^\gamma(u)\,du$ for $t > 0$,
extended by $0$ for $t \le 0$. -/
noncomputable def pollardThreeCDF (α β γ t : ℝ) : ℝ :=
  if 0 < t then ∫ u in Ioc (0 : ℝ) t, pollardThreeDensity α β γ u else 0

lemma pollardThreeCDF_def (α β γ t : ℝ) :
    pollardThreeCDF α β γ t =
      if 0 < t then ∫ u in Ioc (0 : ℝ) t, pollardThreeDensity α β γ u else 0 := rfl

@[simp]
lemma pollardThreeCDF_of_pos (α β γ : ℝ) {t : ℝ} (ht : 0 < t) :
    pollardThreeCDF α β γ t = ∫ u in Ioc (0 : ℝ) t, pollardThreeDensity α β γ u :=
  ite_eq_left ht

@[simp]
lemma pollardThreeCDF_of_nonpos (α β γ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    pollardThreeCDF α β γ t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- Finite Borel measure on $\mathbb{R}$ with three-parameter Pollard density
$p_{\alpha, \beta}^\gamma$. -/
noncomputable def pollardThreeMeasure (α β γ : ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (pollardThreeDensity α β γ u)

lemma pollardThreeMeasure_def (α β γ : ℝ) :
    pollardThreeMeasure α β γ =
      volume.withDensity fun u ↦ ENNReal.ofReal (pollardThreeDensity α β γ u) := rfl

/-- Pushforward of `pollardThreeMeasure α β γ` to `ℝ≥0` via `Real.toNNReal`. -/
noncomputable def pollardThreeNNMeasure (α β γ : ℝ) : Measure ℝ≥0 :=
  (pollardThreeMeasure α β γ).map Real.toNNReal

lemma pollardThreeNNMeasure_def (α β γ : ℝ) :
    pollardThreeNNMeasure α β γ = (pollardThreeMeasure α β γ).map Real.toNNReal := rfl

private lemma pollardThreeDensity_eq_subst {α β γ u : ℝ} (hα0 : 0 < α) (hu : 0 < u) :
    pollardThreeDensity α β γ u =
      (α * (Real.Gamma γ)⁻¹) * (|-1 / α| * u ^ (-1 / α - 1)) *
        ((u ^ (-1 / α)) ^ (-β) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α))) := by
  rw [pollardThreeDensity_of_pos α β γ hu]
  have habs : |-1 / α| = α⁻¹ := by
    rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hα0), neg_div, neg_neg, one_div]
  have hpow : u ^ (-1 / α - 1) * (u ^ (-1 / α)) ^ (-β) = u ^ ((β - 1) / α - 1) := by
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    congr 1; field_simp [hα0.ne']; ring
  rw [habs, ← hpow]
  have hα_ne : α ≠ 0 := hα0.ne'
  calc (Real.Gamma γ)⁻¹ *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
        (u ^ (-1 / α - 1) * (u ^ (-1 / α)) ^ (-β))
    _ = (α * α⁻¹) * (Real.Gamma γ)⁻¹ * u ^ (-1 / α - 1) *
          ((u ^ (-1 / α)) ^ (-β) *
            causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α))) := by
        rw [mul_inv_cancel₀ hα_ne, one_mul]; ring
    _ = _ := by ring

/-- Integrability of `pollardThreeDensity α β γ` on $(0, \infty)$ for $0 < \alpha < 1$,
$\gamma > 0$, and $\alpha \gamma < \beta$. -/
theorem integrableOn_pollardThreeDensity {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hβ : α * γ < β) :
    IntegrableOn (pollardThreeDensity α β γ) (Ioi 0) volume := by
  have hp : (-1 / α : ℝ) ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have hbase := integrableOn_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ le_rfl
  simp only [mul_zero, neg_zero, zero_sub] at hbase
  have hsub := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
    (fun y : ℝ ↦ y ^ (-β) *
      causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) y) hp).mpr hbase
  refine IntegrableOn.congr_fun (hsub.const_mul (α * (Real.Gamma γ)⁻¹))
    (fun u hu ↦ ?_) measurableSet_Ioi
  rw [pollardThreeDensity_eq_subst hα0 (mem_Ioi.mp hu), smul_eq_mul]; ring

/-- Total mass of the three-parameter Pollard density: for $0 < \alpha < 1$, $\gamma > 0$, and
$\alpha \gamma < \beta$,
$$\int_0^\infty p_{\alpha, \beta}^\gamma(u)\,du = \frac{1}{\Gamma(\beta)}.$$ -/
theorem integral_pollardThreeDensity_Ioi {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hβ : α * γ < β) :
    ∫ u in Ioi (0 : ℝ), pollardThreeDensity α β γ u = (Real.Gamma β)⁻¹ := by
  have hp : (-1 / α : ℝ) ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have hchg := MeasureTheory.integral_comp_rpow_Ioi
    (fun y : ℝ ↦ y ^ (-β) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) y) hp
  simp only [smul_eq_mul] at hchg
  have hmom := integral_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ le_rfl
  simp only [mul_zero, zero_add, neg_zero, zero_sub] at hmom
  have heq : ∫ u in Ioi (0 : ℝ), pollardThreeDensity α β γ u =
      (α * (Real.Gamma γ)⁻¹) * ∫ u in Ioi (0 : ℝ), (|-1 / α| * u ^ (-1 / α - 1)) *
        ((u ^ (-1 / α)) ^ (-β) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [pollardThreeDensity_eq_subst hα0 (mem_Ioi.mp hu)]; ring
  rw [heq, hchg, hmom]
  have hΓγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos (lt_trans (mul_pos hα0 hγ) hβ)).ne'
  field_simp [hα0.ne', hΓγ, hΓβ]

theorem isFiniteMeasure_pollardThreeMeasure {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hβ : α * γ < β) :
    IsFiniteMeasure (pollardThreeMeasure α β γ) := by
  refine ⟨?_⟩
  rw [pollardThreeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsplit : ∫⁻ u : ℝ, ENNReal.ofReal (pollardThreeDensity α β γ u) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (pollardThreeDensity α β γ u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext u; by_cases hu : 0 < u
    · simp [hu]
    · simp [hu, pollardThreeDensity_of_nonpos α β γ (not_lt.mp hu)]
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_pollardThreeDensity hα0 hα1 hγ hβ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
        pollardThreeDensity_nonneg hγ hβ u),
    integral_pollardThreeDensity_Ioi hα0 hα1 hγ hβ]
  exact ENNReal.ofReal_lt_top

/-- Equivalent weighted-$w_{\alpha, \beta}^\gamma$ form of $P_{\alpha, \beta}^\gamma$
(repairing the missing $1 / \Gamma(\gamma)$ factor in the first line of `(eq:PollardP3par)`):
for $0 < \alpha < 1$ and $t \in \mathbb{R}$,
$$P_{\alpha, \beta}^\gamma(t) =
  \frac{1}{\Gamma(\gamma)} \int_0^t w_{\alpha, \beta}^\gamma(1 \mid u)\,u^{-1}\,du.$$ -/
theorem pollardThreeCDF_eq_integral_wThree {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardThreeCDF α β γ t =
      (Real.Gamma γ)⁻¹ * ∫ u in Ioc (0 : ℝ) t, wThree α β γ u 1 * u⁻¹ := by
  by_cases ht : 0 < t
  · rw [pollardThreeCDF_of_pos α β γ ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hpow : u ^ ((β - 1) / α) * u⁻¹ = u ^ ((β - 1) / α - 1) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu.1, ← sub_eq_add_neg]
    rw [pollardThreeDensity_of_pos α β γ hu.1, wThree_eq_scale_causalConv hα0 hα1 hu.1 one_pos,
      one_mul, ← hpow]
    ring
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [pollardThreeCDF_of_nonpos α β γ hle, Ioc_eq_empty_of_le hle, setIntegral_empty, mul_zero]

/-- Equivalent unscaled convolution form of $P_{\alpha, \beta}^\gamma$ (`eq:PollardP3par`,
second line):
$$P_{\alpha, \beta}^\gamma(t) = \frac{1}{\Gamma(\gamma)} \int_0^t
  \{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid u)\}(1)\,u^{\gamma - 1}\,du.$$ -/
theorem pollardThreeCDF_eq_integral_causalConv {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardThreeCDF α β γ t = (Real.Gamma γ)⁻¹ * ∫ u in Ioc (0 : ℝ) t,
      causalConv (rhoThree α β γ) (stableSubDensity (2 * α) u) 1 * u ^ (γ - 1) := by
  rw [pollardThreeCDF_eq_integral_wThree hα0 hα1 t]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hpow : u ^ γ * u⁻¹ = u ^ (γ - 1) := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu.1, ← sub_eq_add_neg]
  rw [wThree_def, ← hpow]; ring

/-- Scaled three-parameter Pollard Laplace representation (`eq:ML3par`, second equality):
for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, $\lambda \ge 0$, and $x \ge 0$,
$$E_{\alpha, \beta}^\gamma(-\lambda x^\alpha) =
  \int_0^\infty e^{-\lambda x^\alpha u} p_{\alpha, \beta}^\gamma(u)\,du.$$ -/
theorem prabhakar_neg_mul_rpow_eq_laplace_pollardThreeDensity {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    Real.prabhakar α β γ (-lam * x ^ α) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * x ^ α * u)) * pollardThreeDensity α β γ u := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [Real.prabhakar_zero, integral_pollardThreeDensity_Ioi hα0 hα1 hγ hβ]
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.zero_rpow hα0.ne']
      simp [Real.prabhakar_zero, integral_pollardThreeDensity_Ioi hα0 hα1 hγ hβ]
    · have hrep := gamma_mul_rpow_mul_prabhakar_eq_integral_scale hα0 hα1 hγ hβ hlam_pos hx_pos
      have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
      have hchg := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
          (x * t ^ (-1 / α)) * t ^ ((β - 1) / α - 1) * Real.exp (-(lam * t))) 0 hxα
      simp only [mul_zero, smul_eq_mul] at hchg
      have hsub : ∫ u in Ioi (0 : ℝ),
          Real.exp (-(lam * x ^ α * u)) * pollardThreeDensity α β γ u =
          (Real.Gamma γ)⁻¹ * x ^ (1 - β) * (x ^ α * ∫ u in Ioi (0 : ℝ),
            causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
              (x * (x ^ α * u) ^ (-1 / α)) *
              (x ^ α * u) ^ ((β - 1) / α - 1) * Real.exp (-(lam * (x ^ α * u)))) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := mem_Ioi.mp hu
        have harg : x * (x ^ α * u) ^ (-1 / α) = u ^ (-1 / α) := by
          rw [Real.mul_rpow hxα.le hu0.le, ← Real.rpow_mul hx_pos.le,
            show α * (-1 / α) = -1 by field_simp [hα0.ne'], Real.rpow_neg_one,
            ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
        have hpow_t : (x ^ α * u) ^ ((β - 1) / α - 1) =
            x ^ (β - 1 - α) * u ^ ((β - 1) / α - 1) := by
          rw [Real.mul_rpow hxα.le hu0.le, ← Real.rpow_mul hx_pos.le]
          congr 2; field_simp [hα0.ne']
        have hxp : x ^ (1 - β) * x ^ α * x ^ (β - 1 - α) = 1 := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
            show 1 - β + α + (β - 1 - α) = 0 by ring, Real.rpow_zero]
        rw [pollardThreeDensity_of_pos α β γ hu0, harg, hpow_t]
        calc Real.exp (-(lam * x ^ α * u)) * ((Real.Gamma γ)⁻¹ *
              causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
              u ^ ((β - 1) / α - 1))
          _ = (Real.Gamma γ)⁻¹ * 1 * (Real.exp (-(lam * x ^ α * u)) *
                causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
                u ^ ((β - 1) / α - 1)) := by ring
          _ = (Real.Gamma γ)⁻¹ * (x ^ (1 - β) * x ^ α * x ^ (β - 1 - α)) *
                (Real.exp (-(lam * x ^ α * u)) *
                  causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
                  u ^ ((β - 1) / α - 1)) := by rw [hxp]
          _ = _ := by rw [mul_assoc lam]; ring
      rw [hsub, hchg, ← mul_assoc (x ^ α), mul_inv_cancel₀ hxα.ne', one_mul, ← hrep]
      have hxp : x ^ (1 - β) * x ^ (β - 1) = 1 := by
        rw [← Real.rpow_add hx_pos, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
      have hΓ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
      symm
      calc (Real.Gamma γ)⁻¹ * x ^ (1 - β) *
            (Real.Gamma γ * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)))
        _ = ((Real.Gamma γ)⁻¹ * Real.Gamma γ) * (x ^ (1 - β) * x ^ (β - 1)) *
              Real.prabhakar α β γ (-lam * x ^ α) := by ring
        _ = Real.prabhakar α β γ (-lam * x ^ α) := by rw [inv_mul_cancel₀ hΓ, hxp, one_mul, one_mul]

/-- Unscaled three-parameter Pollard Laplace representation: for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma < \beta$, and $x \ge 0$,
$$E_{\alpha, \beta}^\gamma(-x) = \int_0^\infty e^{-x u} p_{\alpha, \beta}^\gamma(u)\,du.$$ -/
theorem prabhakar_neg_eq_laplace_pollardThreeDensity {α β γ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hx : 0 ≤ x) :
    Real.prabhakar α β γ (-x) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * pollardThreeDensity α β γ u := by
  simpa only [Real.one_rpow, mul_one] using
    prabhakar_neg_mul_rpow_eq_laplace_pollardThreeDensity hα0 hα1 hγ hβ hx zero_le_one

/-- The finite measure `pollardThreeNNMeasure α β γ` on $\mathbb{R}_{\ge 0}$ represents
$x \mapsto E_{\alpha, \beta}^\gamma(-x)$ as a Laplace transform on $[0, \infty)$. -/
theorem representsLaplace_pollardThreeNNMeasure {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) :
    TauCeti.RepresentsLaplace (pollardThreeNNMeasure α β γ)
      (fun x : ℝ ↦ Real.prabhakar α β γ (-x)) := by
  have _ := isFiniteMeasure_pollardThreeMeasure hα0 hα1 hγ hβ
  have hfin : IsFiniteMeasure (pollardThreeNNMeasure α β γ) :=
    ⟨by
      rw [pollardThreeNNMeasure_def, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ]
      exact measure_lt_top (pollardThreeMeasure α β γ) _⟩
  refine TauCeti.representsLaplace_iff.mpr ⟨hfin, fun x hx ↦ ?_⟩
  rw [prabhakar_neg_eq_laplace_pollardThreeDensity hα0 hα1 hγ hβ hx,
    TauCeti.laplaceTransform_apply, pollardThreeNNMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    pollardThreeMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_pollardThreeDensity α β γ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext u
  by_cases hu : 0 < u
  · rw [indicator_of_mem hu, Real.coe_toNNReal u hu.le,
      ENNReal.toReal_ofReal (pollardThreeDensity_nonneg hγ hβ u), smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem hu, pollardThreeDensity_of_nonpos α β γ (not_lt.mp hu),
      ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]

/-- Complete monotonicity of $x \mapsto E_{\alpha, \beta}^\gamma(-x)$ on $(0, \infty)$ (with
continuity on $[0, \infty)$) for $0 < \alpha < 1$, $\gamma > 0$, and $\alpha \gamma < \beta$
(`thm:ML3par`). -/
theorem isContinuousCompletelyMonotoneOnIoi_prabhakar_neg {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun x : ℝ ↦ Real.prabhakar α β γ (-x)) :=
  (representsLaplace_pollardThreeNNMeasure hα0 hα1 hγ hβ).isContinuousCompletelyMonotoneOnIoi

/-! ### Full-Half-Line Laplace Transforms (`eq:LaplaceML3par`, `eq:LaplaceML2par`,
`eq:LaplaceML`) -/

/-- Full-half-line exponential-weighted integrability of
$x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ for all $s > 0$ and $\lambda > 0$
(`eq:LaplaceML3par`). -/
theorem integrableOn_exp_neg_mul_rpow_mul_prabhakar_of_pos {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(s * x)) * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)))
      (Ioi 0) volume := by
  have hΓ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hint : IntegrableOn (fun x : ℝ ↦ (Real.Gamma γ)⁻¹ * (Real.exp (-(s * x)) *
      ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hs).const_mul (Real.Gamma γ)⁻¹
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  dsimp only
  rw [← gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ hlam hx0]
  field_simp [hΓ]

/-- Full-half-line Laplace transform of
$x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ (`eq:LaplaceML3par`,
`eq:CommutativeDiagram`): for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$,
$\lambda > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x}\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)\,dx
  = \frac{s^{\alpha \gamma - \beta}}{(\lambda + s^\alpha)^\gamma}.$$ -/
theorem integral_exp_neg_mul_rpow_mul_prabhakar_of_pos {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ),
        Real.exp (-(s * x)) * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  have hΓ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hlint := lintegral_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hs
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_neg_mul_integral_wThree hα0 hα1 hγ hβ hlam hs)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        dsimp only
        rw [← gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ hlam
          (mem_Ioi.mp hx)]
        have hrepr := prabhakar_neg_mul_rpow_eq_laplace_pollardThreeDensity hα0 hα1 hγ hβ
          hlam.le (mem_Ioi.mp hx).le
        have hpos_p : 0 ≤ Real.prabhakar α β γ (-lam * x ^ α) := by
          rw [hrepr]
          exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦
            mul_nonneg (Real.exp_pos _).le (pollardThreeDensity_nonneg hγ hβ u)
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.Gamma_pos_of_pos hγ).le
            (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) hpos_p)))] at hlint
  have heq : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)) =
      Real.Gamma γ * (s ^ (α * γ - β) / (lam + s ^ α) ^ γ) := by
    refine (ENNReal.ofReal_eq_ofReal_iff ?_ ?_).mp hlint
    · exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.exp_pos _).le
          (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
            rw [wThree_def]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
              (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
                (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x))
              (inv_nonneg.mpr (mem_Ioi.mp ht).le)) (Real.exp_pos _).le)
    · exact mul_nonneg (Real.Gamma_pos_of_pos hγ).le
        (div_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (by positivity) _))
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) =
      (Real.Gamma γ)⁻¹ * ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ hlam (mem_Ioi.mp hx)]
    field_simp [hΓ]
  rw [hcongr, heq]
  field_simp [hΓ]

/-- Full-half-line exponential-weighted integrability of
$x^{\beta - 1} E_{\alpha, \beta}(-\lambda x^\alpha)$ for all $s > 0$ and $\lambda > 0$
(`eq:LaplaceML2par`). -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_of_pos {α β lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(s * x)) * (x ^ (β - 1) * Real.mittagLeffler α β (-lam * x ^ α)))
      (Ioi 0) volume := by
  have h := integrableOn_exp_neg_mul_rpow_mul_prabhakar_of_pos (β := β) (γ := 1)
    hα0 hα1 one_pos (by linarith) hlam hs
  simpa only [Real.prabhakar_one_gamma] using h

/-- Full-half-line Laplace transform of $x^{\beta - 1} E_{\alpha, \beta}(-\lambda x^\alpha)$
(`eq:LaplaceML2par`): for $0 < \alpha < 1$, $\alpha < \beta$, $\lambda > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x}\,x^{\beta - 1} E_{\alpha, \beta}(-\lambda x^\alpha)\,dx
  = \frac{s^{\alpha - \beta}}{\lambda + s^\alpha}.$$ -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler_of_pos {α β lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ),
        Real.exp (-(s * x)) * (x ^ (β - 1) * Real.mittagLeffler α β (-lam * x ^ α)) =
      s ^ (α - β) / (lam + s ^ α) := by
  have h := integral_exp_neg_mul_rpow_mul_prabhakar_of_pos (β := β) (γ := 1)
    hα0 hα1 one_pos (by linarith) hlam hs
  simpa only [Real.prabhakar_one_gamma, mul_one, Real.rpow_one] using h

/-- Full-half-line exponential-weighted integrability of $E_\alpha(-\lambda x^\alpha)$ for all
$s > 0$ and $\lambda > 0$ (`eq:LaplaceML`). -/
theorem integrableOn_exp_neg_mul_mittagLefflerOne_of_pos {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * Real.mittagLefflerOne α (-lam * x ^ α))
      (Ioi 0) volume := by
  have h := integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_of_pos (β := 1)
    hα0 hα1 hα1 hlam hs
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def] using h

/-- Full-half-line Laplace transform of $E_\alpha(-\lambda x^\alpha)$ (`eq:LaplaceML`,
`eq:Fellerdiagram`): for $0 < \alpha < 1$, $\lambda > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x}\,E_\alpha(-\lambda x^\alpha)\,dx
  = \frac{s^{\alpha - 1}}{\lambda + s^\alpha}.$$ -/
theorem integral_exp_neg_mul_mittagLefflerOne_of_pos {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * Real.mittagLefflerOne α (-lam * x ^ α) =
      s ^ (α - 1) / (lam + s ^ α) := by
  have h := integral_exp_neg_mul_rpow_mul_mittagLeffler_of_pos (β := 1)
    hα0 hα1 hα1 hlam hs
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def] using h

end Papers.arxiv_2301_01466

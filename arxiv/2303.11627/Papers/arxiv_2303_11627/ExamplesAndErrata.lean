module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2303_11627.Defs
public import Papers.arxiv_2303_11627.KatoForms
public import Papers.arxiv_2303_11627.SectorialLoewner
public import Papers.arxiv_2303_11627.SectorialSchatten
public import Papers.arxiv_2303_11627.SubtleSymbolAsymptotics
public import Papers.arxiv_2303_11627.WeightedOperatorCalc
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Concrete Examples, Sturm–Liouville Application, and Errata Counterexamples

Formalization (under standard Lean axioms) of M. V. Kukushkin, *Schatten-von Neumann classes with
more subtle asymptotics than one of the power type* (`arXiv:2303.11627v1`):
Section 3.3 series–contour equivalence and normal restriction (lines 495–526, 628–652),
Section 3.4 Dirichlet Sturm–Liouville operator on $(0, \pi)$ (lines 660–671), Example 2
(`\label{E2}`, lines 1111–1120) with a non-normal sectorial operator and polar criterion, and
verified errata counterexamples (lines 289, 329, 353, 565, 600–605, 902).

Main declarations: `contourEvalApprox`, `contourRes_circleCycle`,
`tendsto_contourRes_circleCycle`, `tendsto_contourEvalApprox`, `tendsto_diagRegOp_apply`,
`subtle_normal_restriction_order`, `H_SL`, `dirichletSin`, `dirichletSin_boundary_and_ode`,
`dirichletSinLp`, `orthonormal_dirichletSinLp`, `orthogonal_dirichletSinLp_eq_zero`,
`dirichletSinBasis`, `sturmLiouvilleEig`, `sturmLiouville_domain_and_asymptotics`, `example2SV`,
`example2SV_pos`, `example2SV_antitone`, `example2SV_isLittleO`, `example2SV_not_summable_rpow`,
`example2SV_summable_rpow_add`, `example2Op`, `example2Op_theorem2_cond`, `closedSector_hasSum`,
`mem_closedSector_mul_conj_of_abs_arg_sub_le`, `isSectorialCLM_of_polar_series`,
`example2NonNormalOp`, `example2NonNormalOp_properties`, `erratum_L289_no_index_doubling`,
`erratum_L329_eq1_factor_two`, `erratum_L353_missing_sqrt`, `erratum_L565_sec_vs_cos`,
`erratum_L600_inverted_ratio`, `erratum_L902_mvt_exponent`.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexConjugate ComplexStarModule
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Section 3.3 Series–Contour Equivalence & Normal Restriction -/

section SeriesContourAndRestriction

private theorem norm_cpow_ofReal' {z : ℂ} (hz : z ≠ 0) (r : ℝ) : ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz), Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]

private theorem norm_exp_neg_mul_le_one {w : ℂ} (hw : 0 ≤ w.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-w * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, show (-w * (t : ℂ)).re = -(w.re * t) by simp]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw ht))

private theorem lp2_eq_tsum_single (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' n : ℕ, y n • lp.single (2 : ℝ≥0∞) n (1 : ℂ)) = y := by
  refine HasSum.tsum_eq ((lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y).congr_fun fun n ↦ ?_)
  ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
  by_cases hkn : k = n <;> simp [hkn, Pi.single_eq_of_ne]

private theorem lp2_norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have hinner : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hhas : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (⟪x, x⟫_ℂ).re :=
    (Complex.reCLM.hasSum (lp.hasSum_inner x x)).congr_fun fun n ↦ by
      rw [Complex.reCLM_apply]
      simpa only [RCLike.re_to_complex] using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x n)
  rw [← hinner, hhas.tsum_eq]

/-- Regularized Abel–Lidskii series approximation on $\ell^2(\mathbb{N}, \mathbb{C})$:
$U_t f = \sum_{n=0}^\infty e^{-\varphi(\lambda_n) t} \varphi(\lambda_n) f_n e_n$. -/
noncomputable def contourEvalApprox (φ : ℂ → ℂ) (lam : ℕ → ℂ) (t : ℝ)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑' n : ℕ, (Complex.exp (-φ (lam n) * (t : ℂ)) * φ (lam n) * f n) •
    lp.single (2 : ℝ≥0∞) n (1 : ℂ)

/-- Unfolding lemma for `contourEvalApprox`. -/
theorem contourEvalApprox_def (φ : ℂ → ℂ) (lam : ℕ → ℂ) (t : ℝ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    contourEvalApprox φ lam t f = ∑' n : ℕ, (Complex.exp (-φ (lam n) * (t : ℂ)) * φ (lam n) *
      f n) • lp.single (2 : ℝ≥0∞) n (1 : ℂ) := by rfl

/-- Cauchy residue evaluation of the regularized kernel along a clockwise circle around
$\lambda_n$ (corresponding to the clockwise sector contour $\vartheta(B)$, Section 3.3 lines
495–501):
$\frac{1}{2\pi i} \int_{-C(\lambda_n, r)} e^{-\varphi(\lambda) t}
\frac{\varphi(\lambda)}{\lambda_n - \lambda}\,d\lambda
= e^{-\varphi(\lambda_n) t} \varphi(\lambda_n)$. -/
theorem contourRes_circleCycle {φ : ℂ → ℂ} {lam : ℕ → ℂ} {n : ℕ} {r t : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall (lam n) r)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun z ↦ Complex.exp (-φ z * (t : ℂ)) * φ z * (lam n - z)⁻¹)
          (-TauCeti.Contour.circleCycle (lam n) r) =
      Complex.exp (-φ (lam n) * (t : ℂ)) * φ (lam n) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-φ z * (t : ℂ)) * φ z
  have hg : DifferentiableOn ℂ g (Metric.closedBall (lam n) r) :=
    (DifferentiableOn.cexp ((hφ.neg).mul_const (t : ℂ))).mul hφ
  have heq : -(∮ z in C(lam n, r), g z * (lam n - z)⁻¹) =
      ∮ z in C(lam n, r), (z - lam n)⁻¹ • g z := by
    simp only [circleIntegral, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [smul_eq_mul, show (lam n - circleMap (lam n) r θ)⁻¹ =
      -(circleMap (lam n) r θ - lam n)⁻¹ from by rw [← inv_neg, neg_sub]]; ring
  rw [map_neg, TauCeti.Contour.Cycle.integral_circleCycle, heq,
    hg.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)]
  simp only [smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_mul]

/-- Passing to $t \to 0^+$ in the contour residue recovers $\varphi(\lambda_n)$. -/
theorem tendsto_contourRes_circleCycle {φ : ℂ → ℂ} {lam : ℕ → ℂ} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall (lam n) r)) :
    Tendsto
      (fun t : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • TauCeti.Contour.Cycle.integral
        (fun z ↦ Complex.exp (-φ z * (t : ℂ)) * φ z * (lam n - z)⁻¹)
        (-TauCeti.Contour.circleCycle (lam n) r))
      (𝓝[>] (0 : ℝ)) (𝓝 (φ (lam n))) := by
  simp_rw [contourRes_circleCycle hr hφ]
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-φ (lam n) * (t : ℂ)) * φ (lam n) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)

/-- The $\ell^2$ regularized series `contourEvalApprox φ lam t f` converges in norm as $t \to 0^+$
to $\sum_n \varphi(\lambda_n) f_n e_n$ for every $f \in D_1(\varphi)$ when
$\mathrm{Re}\,\varphi(\lambda_n) \ge 0$ (`main.tex` lines 504, 524). -/
theorem tendsto_contourEvalApprox {φ : ℂ → ℂ} {lam : ℕ → ℂ} (hre : ∀ n, 0 ≤ (φ (lam n)).re)
    {f : lp (fun _ : ℕ ↦ ℂ) 2} (hf : Summable fun n : ℕ ↦ ‖φ (lam n) * f n‖ ^ (2 : ℕ)) :
    Tendsto (fun t : ℝ ↦ contourEvalApprox φ lam t f) (𝓝[>] (0 : ℝ))
      (𝓝 (⟨fun n ↦ φ (lam n) * f n,
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ φ (lam n) * f n,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩
  change Tendsto (fun t : ℝ ↦ contourEvalApprox φ lam t f) (𝓝[>] (0 : ℝ)) (𝓝 y)
  have hdiff_sum : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖contourEvalApprox φ lam t f - y‖ ^ 2 =
      ∑' n : ℕ, ‖(Complex.exp (-φ (lam n) * (t : ℂ)) - 1) * (φ (lam n) * f n)‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmem_t : Summable fun n : ℕ ↦
        ‖Complex.exp (-φ (lam n) * (t : ℂ)) * φ (lam n) * f n‖ ^ (2 : ℕ) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
        rw [mul_assoc, norm_mul]
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
          (norm_exp_neg_mul_le_one (hre n) ht.le) (norm_nonneg _)).trans_eq (one_mul _)) 2) hf
    let xt : lp (fun _ : ℕ ↦ ℂ) 2 :=
      ⟨fun n ↦ Complex.exp (-φ (lam n) * (t : ℂ)) * φ (lam n) * f n,
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem_t)⟩
    rw [show contourEvalApprox φ lam t f = xt from by
      rw [contourEvalApprox_def]; exact lp2_eq_tsum_single xt, lp2_norm_sq_eq_tsum]
    exact tsum_congr fun n ↦ by change ‖xt n - y n‖ ^ 2 = _; congr 1; dsimp only [xt, y]; ring_nf
  have hdom : Tendsto (fun t : ℝ ↦ ∑' n : ℕ,
      ‖(Complex.exp (-φ (lam n) * (t : ℂ)) - 1) * (φ (lam n) * f n)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∑' _ : ℕ, (0 : ℝ)) by rw [tsum_zero]]
    refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ)) (hf.mul_left 4)
      (fun n ↦ by
        have hc : Continuous fun t : ℝ ↦
            ‖(Complex.exp (-φ (lam n) * (t : ℂ)) - 1) * (φ (lam n) * f n)‖ ^ 2 :=
          (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
            continuous_const).mul continuous_const).norm.pow 2
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0))
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun t ht n ↦ by
        have hle1 : ‖Complex.exp (-φ (lam n) * (t : ℂ)) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans ((add_le_add (norm_exp_neg_mul_le_one (hre n)
            (Set.mem_Ioi.mp ht).le) norm_one.le).trans_eq (by norm_num))
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle1 2)
          (sq_nonneg _)).trans_eq (by norm_num))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp (hdom.congr' (hdiff_sum.mono fun _ ht ↦ ht.symm))

/-- Specialization of `tendsto_contourEvalApprox` to `diagWeightOp` and `diagWeightedOp` on
`finSuppSubmodule`. -/
theorem tendsto_diagRegOp_apply {φ : ℂ → ℂ} {lam : ℕ → ℂ}
    (hφ_tend : Tendsto (fun n ↦ ‖φ (lam n)‖) atTop atTop) (hre : ∀ n, 0 ≤ (φ (lam n)).re)
    (g : finSuppSubmodule) :
    Tendsto (fun t : ℝ ↦
        contourEvalApprox φ lam t (diagWeightOp (fun n ↦ φ (lam n)) hφ_tend g.1))
      (𝓝[>] (0 : ℝ)) (𝓝 (diagWeightedOp (fun n ↦ φ (lam n)) g)) := by
  let u := diagWeightOp (fun n ↦ φ (lam n)) hφ_tend g.1
  have hg2 : (Function.support (g.1 : ℕ → ℂ)).Finite := mem_finSuppSubmodule_iff.mp g.2
  have hf : Summable fun n : ℕ ↦ ‖φ (lam n) * u n‖ ^ (2 : ℕ) :=
    summable_of_ne_finset_zero (s := hg2.toFinset) fun n hn ↦ by
      have hg0 : g.1 n = 0 := by by_contra h; exact hn (hg2.mem_toFinset.mpr h)
      simp [u, diagWeightOp_apply, hg0]
  rw [← show (⟨fun n ↦ φ (lam n) * u n,
      memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩ :
      lp (fun _ : ℕ ↦ ℂ) 2) = diagWeightedOp (fun n ↦ φ (lam n)) g from lp.ext <| funext fun n ↦
    (diagWeightedOp_apply (fun n ↦ φ (lam n)) hφ_tend g n).symm]
  exact tendsto_contourEvalApprox hre hf

/-- **Normal restriction and subtle order theorem (Section 3.3, lines 628–641)**:
if $|\lambda_n| \asymp (n + 1)^{1/\xi}$ in $\mathfrak{L}_0(\theta)$ with $0 < \xi \le 1$,
$0 < \kappa < 1$, and $\xi\kappa\theta < \pi/2$, then $D_1(W) \subseteq D_1(\varphi)$,
$\mathrm{Re}\,\lambda_n \asymp (n + 1)^{1/\xi}$, and the eigenvalues of
`diagRealPartOp (phiFun ξ κ ∘ lam)` satisfy `logPowDeriv κ (·) = o((n + 1)^{-κ})`. -/
theorem subtle_normal_restriction_order {ξ θ κ c₁ c₂ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hξκθ : ξ * κ * θ < Real.pi / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {lam : ℕ → ℂ} (hsec : ∀ n, lam n ∈ Complex.closedSector θ)
    (hnorm_bd : ∀ n : ℕ, c₁ * (n + 1 : ℝ) ^ (1 / ξ) ≤ ‖lam n‖ ∧
      ‖lam n‖ ≤ c₂ * (n + 1 : ℝ) ^ (1 / ξ)) :
    (∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖lam n * f n‖ ^ 2) →
        Summable (fun n : ℕ ↦ ‖phiFun ξ κ (lam n) * f n‖ ^ 2)) ∧
    ((fun n : ℕ ↦ logPowDeriv κ (phiFun ξ κ (lam n)).re) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ))) ∧
    (∀ μ : ℂ,
      (∃ f : lp (fun _ : ℕ ↦ ℂ) 2, f ≠ 0 ∧
        ∀ n : ℕ, ((phiFun ξ κ (lam n)).re : ℂ) * f n = μ * f n) ↔
        ∃ n : ℕ, μ = ((phiFun ξ κ (lam n)).re : ℂ)) ∧
    (∀ n : ℕ, c₁ * Real.cos θ * (n + 1 : ℝ) ^ (1 / ξ) ≤ (lam n).re ∧
      (lam n).re ≤ c₂ * (n + 1 : ℝ) ^ (1 / ξ)) := by
  have hdom : ∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖lam n * f n‖ ^ 2) →
        Summable (fun n : ℕ ↦ ‖phiFun ξ κ (lam n) * f n‖ ^ 2) := fun f hf ↦ by
    have hnorm_t : Tendsto (fun n : ℕ ↦ ‖lam n‖) atTop atTop := tendsto_atTop_mono
      (fun n ↦ (hnorm_bd n).1) (((tendsto_rpow_atTop (one_div_pos.mpr hξ0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hc₁)
    let δ : ℝ := (1 - ξ * κ) / (4 * κ)
    have hξκ_lt1 : ξ * κ < 1 := by nlinarith
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    let K : ℝ := (8 / δ ^ 2) ^ κ; have hK_pos : 0 < K := by positivity
    have hev : ∀ᶠ n : ℕ in atTop, ‖phiFun ξ κ (lam n)‖ ≤ K * ‖lam n‖ := by
      filter_upwards [hnorm_t.eventually_gt_atTop (Real.exp (Real.exp 2)),
        hnorm_t.eventually_ge_atTop (1 : ℝ)] with n hbig hge1
      have hgt1 : 0 < ‖lam n‖ := zero_lt_one.trans_le hge1
      have hz0 : lam n ≠ 0 := norm_pos_iff.mp hgt1
      have hlog_ge_pi : Real.pi ≤ Real.log ‖lam n‖ := by
        have he2 : (4 : ℝ) < Real.exp 2 := by
          have := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        linarith [Real.pi_lt_four, show Real.exp 2 < Real.log ‖lam n‖ from
          Real.log_exp (Real.exp 2) ▸ Real.log_lt_log (Real.exp_pos _) hbig]
      have h1 : ‖Complex.log (lam n)‖ ≤ 2 * Real.log ‖lam n‖ := by
        have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (lam n))
        rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hge1)] at htri
        linarith [Complex.abs_arg_le_pi (lam n)]
      have hpi_le : Real.pi ≤ ‖Complex.log (lam n)‖ := hlog_ge_pi.trans
        ((Complex.log_re _).symm.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
      have hlog_z_ge1 : 1 ≤ ‖Complex.log (lam n)‖ := by linarith [Real.two_le_pi]
      have hlog_rpow1 : Real.log ‖lam n‖ ≤ ‖lam n‖ ^ δ / δ :=
        Real.log_le_rpow_div (norm_nonneg _) hδ
      have h1_le : ‖Complex.log (lam n)‖ ≤ (2 / δ) * ‖lam n‖ ^ δ :=
        h1.trans ((mul_le_mul_of_nonneg_left hlog_rpow1 zero_le_two).trans_eq (by ring))
      have h2_le : ‖Complex.log (Complex.log (lam n))‖ ≤ (4 / δ) * ‖lam n‖ ^ δ := by
        have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (Complex.log (lam n)))
        rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hlog_z_ge1)] at htri
        have hll_le : Real.log ‖Complex.log (lam n)‖ ≤ Real.log (2 * ‖lam n‖) :=
          Real.log_le_log (zero_lt_one.trans_le hlog_z_ge1)
            (h1.trans (by linarith [Real.log_le_self (norm_nonneg (lam n))]))
        have hlog2_le : Real.log (2 * ‖lam n‖) ≤ 2 * Real.log ‖lam n‖ := by
          rw [Real.log_mul two_ne_zero (norm_pos_iff.mpr hz0).ne']
          linarith [Real.log_le_log zero_lt_two (show 2 ≤ ‖lam n‖ by
            linarith [Real.two_le_pi, Real.log_le_self (norm_nonneg (lam n))])]
        exact (show ‖Complex.log (Complex.log (lam n))‖ ≤ 4 * Real.log ‖lam n‖ by
          linarith [Complex.abs_arg_le_pi (Complex.log (lam n))]).trans
          ((mul_le_mul_of_nonneg_left hlog_rpow1 (by norm_num)).trans_eq (by ring))
      have hpsi_ne : psiFun ξ (lam n) ≠ 0 := by
        have hll_ne : Complex.log (Complex.log (lam n)) ≠ 0 := fun h ↦ by
          have : (Complex.log (Complex.log (lam n))).re = 0 := by simp [h]
          rw [Complex.log_re] at this
          linarith [Real.log_pos (by linarith [Real.two_le_pi] : 1 < ‖Complex.log (lam n)‖)]
        rw [psiFun_def]
        exact mul_ne_zero (mul_ne_zero (by
          rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _)
          (norm_pos_iff.mp (zero_lt_one.trans_le hlog_z_ge1))) hll_ne
      have hpsi_le : ‖psiFun ξ (lam n)‖ ≤ (8 / δ ^ 2) * ‖lam n‖ ^ (ξ + 2 * δ) := by
        rw [psiFun_def, norm_mul, norm_mul, norm_cpow_ofReal' hz0]
        refine (show ‖lam n‖ ^ ξ * ‖Complex.log (lam n)‖ * ‖Complex.log (Complex.log (lam n))‖ ≤
            ‖lam n‖ ^ ξ * ((2 / δ) * ‖lam n‖ ^ δ) * ((4 / δ) * ‖lam n‖ ^ δ) by gcongr).trans_eq ?_
        rw [show ‖lam n‖ ^ ξ * ((2 / δ) * ‖lam n‖ ^ δ) * ((4 / δ) * ‖lam n‖ ^ δ) =
            (8 / δ ^ 2) * (‖lam n‖ ^ ξ * ‖lam n‖ ^ δ * ‖lam n‖ ^ δ) by field_simp; ring,
          ← Real.rpow_add hgt1, ← Real.rpow_add hgt1, two_mul]; ring_nf
      have hphi_le : ‖phiFun ξ κ (lam n)‖ ≤ K * (‖lam n‖ ^ (ξ + 2 * δ)) ^ κ := by
        rw [phiFun_def, norm_cpow_ofReal' hpsi_ne]
        exact (Real.rpow_le_rpow (norm_nonneg _) hpsi_le hκ0.le).trans_eq
          (Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
      have hexp_le : (‖lam n‖ ^ (ξ + 2 * δ)) ^ κ ≤ ‖lam n‖ := by
        rw [← Real.rpow_mul (norm_nonneg _)]
        have : (ξ + 2 * δ) * κ = (1 + ξ * κ) / 2 := by dsimp only [δ]; field_simp; ring
        exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)).trans_eq (Real.rpow_one _)
      exact hphi_le.trans (mul_le_mul_of_nonneg_left hexp_le hK_pos.le)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev; rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      ((hf.mul_left (K ^ 2)).comp_injective (add_left_injective N))
    dsimp only [Function.comp_def]; rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) (hN (m + N) (Nat.le_add_left N m)) 2).trans_eq
      (mul_pow _ _ 2)
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
  refine ⟨hdom,
    logPowDeriv_re_phiFun_isLittleO hξ0 hξ1 hθ0 hθ hκ0 hξκθ hsec hc₁ hc₂ hnorm_bd,
    diagRealPartOp_eigenvalue_iff (fun n ↦ phiFun ξ κ (lam n)), fun n ↦ ?_⟩
  have hcos_nn : 0 ≤ Real.cos θ := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩).le
  have hre_ge : Real.cos θ * ‖lam n‖ ≤ (lam n).re := by
    by_cases hz : lam n = 0
    · simp [hz]
    · have harg := ((Complex.mem_closedSector_iff).mp (hsec n)).resolve_left hz
      have hcos_le : Real.cos θ ≤ Real.cos (lam n).arg := by
        rw [← Real.cos_abs (lam n).arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [hθ, Real.pi_pos]) harg
      calc Real.cos θ * ‖lam n‖
          ≤ Real.cos (lam n).arg * ‖lam n‖ := mul_le_mul_of_nonneg_right hcos_le (norm_nonneg _)
        _ = (lam n).re := by rw [Complex.cos_arg hz, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  exact ⟨((mul_le_mul_of_nonneg_left (hnorm_bd n).1 hcos_nn).trans hre_ge).trans_eq' (by ring),
    ((le_abs_self _).trans (Complex.abs_re_le_norm (lam n))).trans (hnorm_bd n).2⟩

end SeriesContourAndRestriction

/-! ### 2. Section 3.4 Concrete Sturm–Liouville Operator on $(0, \pi)$ -/

section SturmLiouville

/-- The ambient Hilbert space $L^2(0, \pi)$ for the Dirichlet Sturm–Liouville problem. -/
abbrev H_SL : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))

/-- Normalized Dirichlet sine eigenfunction
$e_n(x) = \sqrt{2/\pi} \sin((n + 1) x)$ on $(0, \pi)$ (zero-indexed). -/
noncomputable def dirichletSin (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / Real.pi) * Real.sin ((n + 1 : ℝ) * x) : ℝ) : ℂ)

/-- Unfolding lemma for `dirichletSin`. -/
theorem dirichletSin_def (n : ℕ) (x : ℝ) :
    dirichletSin n x = ((Real.sqrt (2 / Real.pi) * Real.sin ((n + 1 : ℝ) * x) : ℝ) : ℂ) := by
  rfl

/-- Boundary conditions $e_n(0) = e_n(\pi) = 0$ and Sturm–Liouville ODE
$-e_n''(x) = (n + 1)^2 e_n(x)$ (Section 3.4, lines 661–668). -/
theorem dirichletSin_boundary_and_ode (n : ℕ) :
    dirichletSin n 0 = 0 ∧
      dirichletSin n Real.pi = 0 ∧
      ∀ x : ℝ, -deriv (deriv (dirichletSin n)) x =
        (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * dirichletSin n x := by
  refine ⟨by simp [dirichletSin], by
      rw [dirichletSin, show (n + 1 : ℝ) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; rfl, Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero], fun x ↦ ?_⟩
  let c : ℝ := Real.sqrt (2 / Real.pi); let k : ℝ := (n + 1 : ℝ)
  have hd1 (y : ℝ) : HasDerivAt (dirichletSin n) ((c * k * Real.cos (k * y) : ℝ) : ℂ) y :=
    ((((Real.hasDerivAt_sin (k * y)).comp y
      (by simpa using (hasDerivAt_id y).const_mul k)).const_mul c).congr_deriv
      (by ring)).ofReal_comp
  have hr3 : HasDerivAt (fun t : ℝ ↦ c * k * Real.cos (k * t)) (-(k ^ 2 * (c * Real.sin (k * x))))
      x :=
    (((Real.hasDerivAt_cos (k * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul k)).const_mul (c * k)).congr_deriv (by ring)
  rw [show deriv (dirichletSin n) = fun y ↦ ((c * k * Real.cos (k * y) : ℝ) : ℂ) from
    funext fun y ↦ (hd1 y).deriv, hr3.ofReal_comp.deriv, Complex.ofReal_neg, neg_neg,
    Complex.ofReal_mul]; rfl

private theorem continuous_dirichletSin (n : ℕ) : Continuous (dirichletSin n) :=
  Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private theorem memLp_dirichletSin (n : ℕ) :
    MemLp (dirichletSin n) 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (continuous_dirichletSin n).aestronglyMeasurable
    (Real.sqrt (2 / Real.pi)) (ae_of_all _ fun x ↦ ?_)
  rw [dirichletSin, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- The Dirichlet sine eigenfunction $e_n$ regarded as an element of `H_SL`. -/
noncomputable def dirichletSinLp (n : ℕ) : H_SL :=
  (memLp_dirichletSin n).toLp (dirichletSin n)

/-- A.e. equality of `dirichletSinLp n` with `dirichletSin n` on $(0, \pi)$. -/
theorem coeFn_dirichletSinLp (n : ℕ) :
    (dirichletSinLp n : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] dirichletSin n :=
  MemLp.coeFn_toLp (memLp_dirichletSin n)

private theorem intervalIntegral_sin_mul_sin (m n : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.sin ((m + 1 : ℝ) * x) * Real.sin ((n + 1 : ℝ) * x) =
      if m = n then Real.pi / 2 else 0 := by
  have hrew : (fun x : ℝ ↦ Real.sin ((m + 1 : ℝ) * x) * Real.sin ((n + 1 : ℝ) * x)) =
      fun x : ℝ ↦ (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x) -
        Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * x)) / 2 := funext fun x ↦ by
    have h2 := Real.two_mul_sin_mul_sin ((m + 1 : ℝ) * x) ((n + 1 : ℝ) * x)
    rw [show (m + 1 : ℝ) * x - (n + 1 : ℝ) * x = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x by
        push_cast; ring,
      show (m + 1 : ℝ) * x + (n + 1 : ℝ) * x = (((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * x by
        push_cast; ring] at h2
    linarith
  have hci (k : ℝ) : IntervalIntegrable (fun x : ℝ ↦ Real.cos (k * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_cos_int (k : ℤ) (hk : k ≠ 0) :
      ∫ x in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * x) = 0 := by
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x :=
      fun x _ ↦ (((Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv
        (by field_simp [hkR])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci _)]
    simp [Real.sin_int_mul_pi]
  rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_sub (hci _) (hci _),
    hint_cos_int ((m : ℤ) + (n : ℤ) + 2) (by omega)]
  by_cases hmn : m = n
  · subst hmn; simp [Real.cos_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
      hint_cos_int ((m : ℤ) - (n : ℤ)) (by omega), sub_zero, zero_div]

/-- Orthonormality of `{dirichletSinLp n}` in $L^2(0, \pi)$ (`main.tex` line 668). -/
theorem orthonormal_dirichletSinLp : Orthonormal ℂ dirichletSinLp := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ ⟪(dirichletSinLp m : ℝ → ℂ) x, (dirichletSinLp n : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ ⟪dirichletSin m x, dirichletSin n x⟫_ℂ :=
    (coeFn_dirichletSinLp m).mp ((coeFn_dirichletSinLp n).mono fun _ hn hm ↦ by
      dsimp; rw [hm, hn])
  have heq : (fun x : ℝ ↦ ⟪dirichletSin m x, dirichletSin n x⟫_ℂ) = fun x : ℝ ↦
      (((2 / Real.pi) * (Real.sin ((m + 1 : ℝ) * x) * Real.sin ((n + 1 : ℝ) * x)) : ℝ) : ℂ) := by
    ext x; rw [dirichletSin, dirichletSin, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1; have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 2 / Real.pi)
    linear_combination (Real.sin ((m + 1 : ℝ) * x) * Real.sin ((n + 1 : ℝ) * x)) * hsq
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, heq, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral_sin_mul_sin m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; congr 1; field_simp [Real.pi_ne_zero]
  · simp [hmn]

/-- Completeness of `{dirichletSinLp n}` in $L^2(0, \pi)$ via odd extension to $(-\pi, \pi]$ and
Parseval's identity `tsum_sq_fourierCoeffOn` (`main.tex` line 669). -/
theorem orthogonal_dirichletSinLp_eq_zero {f : H_SL}
    (hf : ∀ n : ℕ, ⟪dirichletSinLp n, f⟫_ℂ = 0) : f = 0 := by
  let f₀ : ℝ → ℂ := (f : ℝ → ℂ)
  let F : ℝ → ℂ := indicator (Ioo 0 Real.pi) f₀ + indicator (Ioo (-Real.pi) 0) (fun x ↦ -f₀ (-x))
  have hf₀_mem : MemLp f₀ 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) := Lp.memLp f
  have hIoo_sub1 : Ioo (0 : ℝ) Real.pi ⊆ Ioc (-Real.pi) Real.pi :=
    fun _ hx ↦ ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
  have hIoo_sub2 : Ioo (-Real.pi) 0 ⊆ Ioc (-Real.pi) Real.pi :=
    fun _ hx ↦ ⟨hx.1, by linarith [Real.pi_pos, hx.2]⟩
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ)
      (volume.restrict (Ioo (-Real.pi) 0)) (volume.restrict (Ioo 0 Real.pi)) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioo (0 : ℝ) Real.pi) measurableSet_Ioo
    rwa [show (Neg.neg ⁻¹' Ioo (0 : ℝ) Real.pi) = Ioo (-Real.pi) 0 by
      ext x; simp [mem_Ioo, neg_lt]] at h1
  have hF_mem : MemLp F 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    refine MemLp.add ?_ ?_ <;>
      rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioo]
    · rwa [inter_eq_self_of_subset_left hIoo_sub1]
    · rw [inter_eq_self_of_subset_left hIoo_sub2]; exact (hf₀_mem.comp_measurePreserving hmp).neg
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hint_F : IntegrableOn F (Ioc (-Real.pi) Real.pi) := hF_mem.integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf₀_int : IntegrableOn f₀ (Ioo 0 Real.pi) := hf₀_mem.integrable one_le_two
  have hinner_m (m : ℕ) :
      ∫ y in Ioo 0 Real.pi, ((Real.sin ((m + 1 : ℝ) * y) : ℝ) : ℂ) * f₀ y = 0 := by
    have hs_ne : (Real.sqrt (2 / Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h0 : ∫ y in Ioo 0 Real.pi, starRingEnd ℂ (dirichletSin m y) * f₀ y = 0 := by
      rw [← hf m, MeasureTheory.L2.inner_def]
      exact integral_congr_ae ((coeFn_dirichletSinLp m).mono fun y hy ↦ by
        dsimp only; rw [hy, RCLike.inner_apply', mul_comm])
    rw [show (fun y : ℝ ↦ ((Real.sin ((m + 1 : ℝ) * y) : ℝ) : ℂ) * f₀ y) =
        fun y : ℝ ↦ (Real.sqrt (2 / Real.pi) : ℂ)⁻¹ *
          (starRingEnd ℂ (dirichletSin m y) * f₀ y) from funext fun y ↦ by
      rw [dirichletSin_def, Complex.conj_ofReal, Complex.ofReal_mul]; field_simp [hs_ne],
      integral_const_mul, h0, mul_zero]
  have hcoeff_zero (k : ℤ) : fourierCoeffOn hab F k = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp_rw [smul_eq_mul, mul_comm (fourier (-k) (_ : AddCircle _))]
    have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
    have : Fact (0 < Real.pi - (-Real.pi)) := ⟨by linarith [Real.pi_pos]⟩
    have hcont_four :
        Continuous fun x : ℝ ↦ fourier (-k) (x : AddCircle (Real.pi - (-Real.pi))) :=
      (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
    have hint_mul {a b : ℝ} (hab' : a ≤ b) (hs : Ioc a b ⊆ Ioc (-Real.pi) Real.pi) :
        IntervalIntegrable (fun x ↦ F x * fourier (-k) (x : AddCircle (Real.pi - (-Real.pi))))
          volume a b :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab').mpr
        (hint_F.mono_set hs)).mul_continuousOn hcont_four.continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_mul (by linarith [Real.pi_pos]) fun _ hx ↦ ⟨hx.1, hx.2.trans Real.pi_pos.le⟩)
        (hint_mul Real.pi_pos.le fun _ hx ↦ ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hfour_eq (x : ℝ) : fourier (-k) (x : AddCircle (Real.pi - (-Real.pi))) =
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
      rw [fourier_coe_apply, hlen]; congr 1
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hint_neg : ∫ x in Ioo (-Real.pi) 0,
        F x * fourier (-k) (x : AddCircle (Real.pi - (-Real.pi))) =
        ∫ y in Ioo 0 Real.pi, Complex.exp ((k : ℝ) * Complex.I * (y : ℂ)) * (-f₀ y) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_]
      · exact hmp.integral_comp'
          (fun y : ℝ ↦ Complex.exp ((k : ℝ) * Complex.I * (y : ℂ)) * (-f₀ y))
      · have hnot : x ∉ Ioo (0 : ℝ) Real.pi := fun h ↦ absurd h.1 (not_lt.mpr hx.2.le)
        simp only [F, Pi.add_apply, indicator_of_notMem hnot, indicator_of_mem hx, zero_add,
          hfour_eq x, MeasurableEquiv.neg_apply, Complex.ofReal_neg, mul_comm]
        congr 2; push_cast; ring
    have hint_pos : ∫ y in Ioo 0 Real.pi,
        F y * fourier (-k) (y : AddCircle (Real.pi - (-Real.pi))) =
        ∫ y in Ioo 0 Real.pi, Complex.exp ((-k : ℝ) * Complex.I * (y : ℂ)) * f₀ y :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        have hnot : y ∉ Ioo (-Real.pi) 0 := fun h ↦ absurd h.2 (not_lt.mpr hy.1.le)
        simp only [F, Pi.add_apply, indicator_of_mem hy, indicator_of_notMem hnot, add_zero,
          hfour_eq y, mul_comm]; congr 2; push_cast; ring
    have hcexp : ∀ (r : ℝ) (g : ℝ → ℂ), IntegrableOn g (Ioo 0 Real.pi) →
        IntegrableOn (fun y : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I * (y : ℂ)) * g y)
          (Ioo 0 Real.pi) := fun r g hg ↦
      hg.bdd_mul ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [show (r : ℂ) * Complex.I * (y : ℂ) = (((r * y : ℝ) : ℂ)) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    have hsum_int :
        (∫ y in Ioo 0 Real.pi, Complex.exp ((k : ℝ) * Complex.I * (y : ℂ)) * (-f₀ y)) +
        (∫ y in Ioo 0 Real.pi, Complex.exp ((-k : ℝ) * Complex.I * (y : ℂ)) * f₀ y) =
        ∫ y in Ioo 0 Real.pi, (-2 * Complex.I) * (((Real.sin ((k : ℝ) * y) : ℝ) : ℂ) * f₀ y) := by
      rw [← integral_add (hcexp k (fun y ↦ -f₀ y) hf₀_int.neg) (hcexp (-k) f₀ hf₀_int)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hsin : Complex.exp ((-k : ℝ) * Complex.I * (y : ℂ)) -
          Complex.exp ((k : ℝ) * Complex.I * (y : ℂ)) =
          (-2 * Complex.I) * ((Real.sin ((k : ℝ) * y) : ℝ) : ℂ) := by
        rw [show (-k : ℝ) * Complex.I * (y : ℂ) = (-(((k : ℝ) * y : ℝ) : ℂ)) * Complex.I by
            push_cast; ring,
          show (k : ℝ) * Complex.I * (y : ℂ) = (((k : ℝ) * y : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          Complex.ofReal_sin]; ring
      linear_combination (f₀ y) * hsin
    rw [hint_neg, hint_pos, hsum_int]
    change (1 / (Real.pi - -Real.pi)) •
      ∫ y in Ioo 0 Real.pi, (-2 * Complex.I) * (((Real.sin ((k : ℝ) * y) : ℝ) : ℂ) * f₀ y) = 0
    rw [integral_const_mul]
    rcases Int.eq_nat_or_neg k with ⟨_ | m, rfl | rfl⟩ <;> [simp; simp; skip; skip]
    · rw [show (fun y : ℝ ↦ ((Real.sin ((((m + 1 : ℕ) : ℤ) : ℝ) * y) : ℝ) : ℂ) * f₀ y) =
          fun y ↦ ((Real.sin ((m + 1 : ℝ) * y) : ℝ) : ℂ) * f₀ y from funext fun y ↦ by
        push_cast; rfl, hinner_m m, mul_zero, smul_zero]
    · rw [show (fun y : ℝ ↦ ((Real.sin (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * y) : ℝ) : ℂ) * f₀ y) =
          fun y ↦ -(((Real.sin ((m + 1 : ℝ) * y) : ℝ) : ℂ) * f₀ y) from funext fun y ↦ by
        push_cast; rw [neg_mul, Complex.sin_neg, neg_mul], integral_neg, hinner_m m, neg_zero,
        mul_zero, smul_zero]
  have htsum := tsum_sq_fourierCoeffOn hab hF_mem
  simp only [hcoeff_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero, smul_eq_mul] at htsum
  have hint_zero : ∫ x in (-Real.pi)..Real.pi, ‖F x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp htsum.symm).resolve_left (inv_ne_zero (by linarith [Real.pi_pos]))
  rw [intervalIntegral.integral_of_le hab.le] at hint_zero
  have hae_F := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x ↦ sq_nonneg ‖F x‖) hF_mem.norm.integrable_sq).mp hint_zero
  refine Lp.ext ((?_ : f₀ =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] 0).trans
    (Lp.coeFn_zero ℂ 2 _).symm)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hIoo_sub1 hae_F,
    ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
  have hnot : x ∉ Set.Ioo (-Real.pi) 0 := fun h ↦ absurd h.2 (not_lt.mpr hx_mem.1.le)
  have hFx : F x = f₀ x := by simp [F, Set.indicator_of_mem hx_mem, Set.indicator_of_notMem hnot]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hFx] using hx))

/-- The complete orthonormal `HilbertBasis` $\{e_n\}_{n=0}^\infty$ of $L^2(0, \pi)$ formed by
the Dirichlet sine eigenfunctions (`main.tex` line 669). -/
noncomputable def dirichletSinBasis : HilbertBasis ℕ ℂ H_SL :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSinLp <|
    (Submodule.eq_bot_iff _).mpr fun _ hf ↦ orthogonal_dirichletSinLp_eq_zero fun n ↦
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Coercion of `dirichletSinBasis` to `ℕ → H_SL` agrees with `dirichletSinLp`. -/
@[simp]
theorem coe_dirichletSinBasis : (dirichletSinBasis : ℕ → H_SL) = dirichletSinLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The eigenvalues $\lambda_n = (n + 1)^2$ of the Dirichlet Sturm–Liouville operator
$L u = -u''$ on $(0, \pi)$ (`main.tex` line 668). -/
def sturmLiouvilleEig (n : ℕ) : ℝ := (n + 1 : ℝ) ^ 2

/-- Unfolding lemma for `sturmLiouvilleEig`. -/
theorem sturmLiouvilleEig_def (n : ℕ) : sturmLiouvilleEig n = (n + 1 : ℝ) ^ 2 := by rfl

/-- **Section 3.4 Sturm–Liouville application (`main.tex` lines 660–671)**:
the Dirichlet sine basis `{dirichletSinLp n}` solves $L u = -u'' = \lambda_n u$,
$u(0) = u(\pi) = 0$ with order $\mu(L) = 2$ ($\xi = 1/2$, $\lambda_n^{-1} = (n + 1)^{-2}$), and
for every $0 < \kappa < 1$, `phiFun (1/2) κ` maps $D_1(L)$ into $D_1(\varphi(L))$ with
`logPowDeriv κ (phiFun (1/2) κ (sturmLiouvilleEig n)).re = o((n + 1)^{-κ})`. -/
theorem sturmLiouville_domain_and_asymptotics {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (∀ n : ℕ, dirichletSin n 0 = 0 ∧ dirichletSin n Real.pi = 0 ∧
      ∀ x : ℝ, -deriv (deriv (dirichletSin n)) x =
        (sturmLiouvilleEig n : ℂ) * dirichletSin n x) ∧
    ((dirichletSinBasis : ℕ → H_SL) = dirichletSinLp) ∧
    (∀ n : ℕ, (sturmLiouvilleEig n)⁻¹ = (n + 1 : ℝ) ^ (-2 : ℝ)) ∧
    (∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖(sturmLiouvilleEig n : ℂ) * f n‖ ^ 2) →
        Summable (fun n : ℕ ↦ ‖phiFun (1 / 2) κ (sturmLiouvilleEig n : ℂ) * f n‖ ^ 2)) ∧
    ((fun n : ℕ ↦ logPowDeriv κ (phiFun (1 / 2) κ (sturmLiouvilleEig n : ℂ)).re) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-κ))) := by
  have hord := subtle_normal_restriction_order (ξ := 1 / 2) (θ := 0) (κ := κ) (c₁ := 1) (c₂ := 1)
    (by norm_num) (by norm_num) le_rfl (by positivity) hκ0 hκ1
    (by simpa using Real.pi_div_two_pos) zero_lt_one zero_lt_one
    (lam := fun n ↦ (sturmLiouvilleEig n : ℂ))
    (fun n ↦ by
      rw [Complex.closedSector_zero_eq, sturmLiouvilleEig_def]
      exact ⟨sq_nonneg _, Complex.ofReal_im _⟩)
    (fun n ↦ by
      rw [sturmLiouvilleEig_def, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two, one_mul]
      exact ⟨le_rfl, le_rfl⟩)
  refine ⟨dirichletSin_boundary_and_ode, coe_dirichletSinBasis, fun n ↦ ?_, hord.1, hord.2.1⟩
  rw [sturmLiouvilleEig_def, Real.rpow_neg (by positivity), Real.rpow_two]

end SturmLiouville

/-! ### 3. Example 2 and Polar Sectoriality Criterion -/

section Example2

private theorem example2_base_pos (n : ℕ) : 0 < (n + 2 : ℝ) * Real.log (n + 2 : ℝ) := by
  have h1 : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
  exact mul_pos (zero_lt_one.trans h1) (Real.log_pos h1)

private theorem example2_base_mono {m n : ℕ} (hmn : m ≤ n) :
    (m + 2 : ℝ) * Real.log (m + 2 : ℝ) ≤ (n + 2 : ℝ) * Real.log (n + 2 : ℝ) := by
  have hm1 : (1 : ℝ) < (m + 2 : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
  have hle : (m + 2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 2
  exact mul_le_mul hle (Real.log_le_log (by linarith) hle) (Real.log_pos hm1).le (by linarith)

/-- Singular-value sequence $s_n = ((n + 2)\ln(n + 2))^{-1/\rho}$ (zero-indexed) from
Example 2 (`\label{E2}`, `main.tex` lines 1111–1120). -/
noncomputable def example2SV (ρ : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (((n + 2 : ℝ) * Real.log (n + 2 : ℝ)) ^ (-1 / ρ))

/-- Unfolding lemma for `example2SV`. -/
theorem example2SV_def (ρ : ℝ) (n : ℕ) :
    example2SV ρ n = Real.toNNReal (((n + 2 : ℝ) * Real.log (n + 2 : ℝ)) ^ (-1 / ρ)) := by
  rfl

/-- Real coercion of `example2SV`. -/
@[simp]
theorem coe_example2SV (ρ : ℝ) (n : ℕ) :
    (example2SV ρ n : ℝ) = ((n + 2 : ℝ) * Real.log (n + 2 : ℝ)) ^ (-1 / ρ) :=
  Real.coe_toNNReal _ (Real.rpow_nonneg (example2_base_pos n).le _)

/-- Every singular value in `example2SV` is strictly positive. -/
theorem example2SV_pos (ρ : ℝ) (n : ℕ) : 0 < example2SV ρ n :=
  NNReal.coe_pos.mp <| by rw [coe_example2SV]; exact Real.rpow_pos_of_pos (example2_base_pos n) _

/-- Monotonicity (`Antitone`) of `example2SV ρ` for $\rho > 0$. -/
theorem example2SV_antitone {ρ : ℝ} (hρ : 0 < ρ) : Antitone (example2SV ρ) := fun m _ hmn ↦ by
  rw [← NNReal.coe_le_coe, coe_example2SV, coe_example2SV]
  exact Real.rpow_le_rpow_of_nonpos (example2_base_pos m) (example2_base_mono hmn)
    (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

private theorem example2SV_one_lt_zero {ρ : ℝ} (hρ : 0 < ρ) :
    example2SV ρ 1 < example2SV ρ 0 := by
  rw [← NNReal.coe_lt_coe, coe_example2SV, coe_example2SV]
  have hbase_lt : ((0 : ℕ) + 2 : ℝ) * Real.log ((0 : ℕ) + 2 : ℝ) <
      ((1 : ℕ) + 2 : ℝ) * Real.log ((1 : ℕ) + 2 : ℝ) := by
    norm_num; exact mul_lt_mul' (by norm_num) (Real.log_lt_log (by norm_num) (by norm_num))
      (Real.log_pos (by norm_num)).le (by norm_num)
  exact Real.rpow_lt_rpow_of_neg (by simpa using example2_base_pos 0) hbase_lt
    (by rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hρ))

/-- Subtle decay `s_n = o((n + 1)^{-1/\rho})` for `example2SV` when $\rho > 0$. -/
theorem example2SV_isLittleO {ρ : ℝ} (hρ : 0 < ρ) :
    (fun n : ℕ ↦ (example2SV ρ n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / ρ)) := by
  have ht : Tendsto (fun n : ℕ ↦ (Real.log (n + 2 : ℝ)) ^ (-1 / ρ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (one_div_pos.mpr hρ)).comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))).congr
      fun n ↦ by simp [neg_div]
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with n hnc
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog : 0 < Real.log (n + 2 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hexp : -1 / ρ ≤ 0 := by rw [neg_div]; exact neg_nonpos.mpr (by positivity)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn1.le _),
    coe_example2SV, Real.mul_rpow (by positivity) hlog.le, mul_comm c]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hn1 (by linarith) hexp) hnc.le
    (Real.rpow_nonneg hlog.le _) (Real.rpow_nonneg hn1.le _)

/-- Divergence of $\sum_{n=0}^\infty s_n^\rho$ for `example2SV` ($\rho > 0$). -/
theorem example2SV_not_summable_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Summable (fun n : ℕ ↦ (example2SV ρ n : ℝ) ^ ρ) := by
  intro hsum; let g : ℝ → ℝ := fun x ↦ Real.log (Real.log (x + 2))
  have hderiv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (((x + 2) * Real.log (x + 2))⁻¹) x :=
    ((((hasDerivAt_id x).add_const (2 : ℝ)).log (by simp only [id_eq]; linarith)).log
      (Real.log_pos (by simp only [id_eq]; linarith)).ne').congr_deriv
      (by simp only [id_eq, mul_inv]; ring)
  have hstep (n : ℕ) : g ((n : ℝ) + 1) - g (n : ℝ) ≤ (example2SV ρ n : ℝ) ^ ρ := by
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g _ (by linarith : (n : ℝ) < (n : ℝ) + 1)
      (fun x hx ↦ (hderiv x (le_trans (Nat.cast_nonneg n) hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (le_trans (Nat.cast_nonneg n) hx.1.le))
    rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one] at hmv
    rw [← hmv, coe_example2SV, ← Real.rpow_mul (example2_base_pos n).le,
      show (-1 / ρ) * ρ = -1 by field_simp [hρ.ne'], Real.rpow_neg_one]
    refine inv_anti₀ (example2_base_pos n) ?_
    have hle : (n + 2 : ℝ) ≤ c + 2 := by linarith [hc.1]
    exact mul_le_mul hle (Real.log_le_log (by linarith) hle)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))).le (by linarith)
  have htele (N : ℕ) : g (N : ℝ) - g 0 ≤ ∑ n ∈ Finset.range N, (example2SV ρ n : ℝ) ^ ρ := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Nat.cast_succ]; linarith [hstep N]
  have htend : Tendsto (fun N : ℕ ↦ g (N : ℝ) - g 0) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))).atTop_add
      tendsto_const_nhds
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend ((∑' n : ℕ, (example2SV ρ n : ℝ) ^ ρ) + 1)).exists
  linarith [(htele N).trans (hsum.sum_le_tsum (Finset.range N)
    fun n _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _)]

/-- Convergence of $\sum_{n=0}^\infty s_n^{\rho + \varepsilon}$ for all $\varepsilon > 0$. -/
theorem example2SV_summable_rpow_add {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ (example2SV ρ n : ℝ) ^ (ρ + ε)) := by
  have hps : Summable (fun k : ℕ ↦ (((k + 3 : ℕ) : ℝ) ^ (1 + ε / ρ))⁻¹) := by
    rw [summable_nat_add_iff (f := fun m : ℕ ↦ ((m : ℝ) ^ (1 + ε / ρ))⁻¹) 3,
      Real.summable_nat_rpow_inv]; linarith [div_pos hε hρ]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (fun k ↦ ?_) hps
  have hlog_ge : 1 < Real.log ((k + 3 : ℕ) : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (by have : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
          linarith [Real.exp_one_lt_d9])
  have hbase_ge : ((k + 3 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) + 2 : ℝ) * Real.log ((k + 1 : ℕ) + 2 : ℝ) := by
    rw [show ((k + 1 : ℕ) + 2 : ℝ) = ((k + 3 : ℕ) : ℝ) by push_cast; ring]
    exact le_mul_of_one_le_right (by positivity) hlog_ge.le
  rw [coe_example2SV, ← Real.rpow_mul (example2_base_pos (k + 1)).le,
    show (-1 / ρ) * (ρ + ε) = -(1 + ε / ρ) by field_simp [hρ.ne'],
    ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_ge (by linarith [div_pos hε hρ])

/-- Closure of `Complex.closedSector θ` (`0 ≤ θ < π/2`) under convergent infinite series in
$\mathbb{C}$. -/
theorem closedSector_hasSum {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) {a : ℕ → ℂ} {s : ℂ}
    (ha : HasSum a s) (hsec : ∀ n : ℕ, a n ∈ Complex.closedSector θ) :
    s ∈ Complex.closedSector θ := by
  refine (Complex.isClosed_closedSector θ).mem_of_tendsto ha.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => exact Complex.zero_mem_closedSector θ
  | succ N ih =>
    rw [Finset.sum_range_succ]; have hN := hsec N
    rw [mem_closedSector_iff_tan hθ0 hθ] at ih hN ⊢
    refine ⟨add_nonneg ih.1 hN.1, ?_⟩
    simpa [Complex.add_im, Complex.add_re, mul_add] using
      (abs_add_le (∑ n ∈ Finset.range N, a n).im (a N).im).trans (add_le_add ih.2 hN.2)

/-- Diagonal operator on $\ell^2(\mathbb{N}, \mathbb{C})$ realizing Example 2. -/
noncomputable def example2Op (ρ : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  if hρ : 0 < ρ then lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (example2SV_antitone hρ)) else 0

/-- Characterization of `example2Op ρ` for $\rho > 0$. -/
theorem example2Op_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    example2Op ρ = lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (example2SV_antitone hρ)) :=
  dite_eq_left hρ

private theorem example2Op_apply {ρ : ℝ} (hρ : 0 < ρ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    example2Op ρ x n = ((example2SV ρ n : ℝ) : ℂ) * x n := by
  rw [example2Op_of_pos hρ]
  exact (lp.diagonalCLM_apply _ x n).trans (by rw [lp.ofAntitone_apply]; rfl)

/-- Singular values of `example2Op ρ` equal `example2SV ρ`. -/
theorem example2Op_singularValue {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (example2Op ρ).singularValue n = example2SV ρ n := by
  rw [example2Op_of_pos hρ, lp.singularValue_diagonalCLM_ofAntitone]

/-- Verification that `example2Op ρ` satisfies all conditions of Theorem 2 (`\label{E2}`,
`main.tex` lines 1111–1120): compactness, sectoriality ($\theta = 0$), membership in
$\mathfrak{S}^\star_\rho$, and $s_n(B) = o((n + 1)^{-1/\rho})$. -/
theorem example2Op_theorem2_cond {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompactOperator (example2Op ρ) ∧ IsSectorialCLM (example2Op ρ) 0 ∧
      MemSchattenStar ρ (example2Op ρ) ∧
      ((fun n : ℕ ↦ ((example2Op ρ).singularValue n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / ρ))) := by
  have hmemStar : MemSchattenStar ρ (example2Op ρ) := by
    rw [memSchattenStar_iff, example2Op_of_pos hρ]
    refine ⟨hρ, fun ε hε ↦ ?_, fun h ↦ ?_⟩
    · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff]
      exact ⟨by positivity, example2SV_summable_rpow_add hρ hε⟩
    · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff] at h
      exact example2SV_not_summable_rpow hρ h.2
  have hsec : IsSectorialCLM (example2Op ρ) 0 := by
    refine isSectorialCLM_iff.mpr ⟨le_rfl, Real.pi_div_two_pos, fun z hz ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    refine closedSector_hasSum le_rfl Real.pi_div_two_pos
      (lp.hasSum_inner x (example2Op ρ x)) fun n ↦ ?_
    change ⟪x n, example2Op ρ x n⟫_ℂ ∈ Complex.closedSector 0
    rw [example2Op_apply hρ, RCLike.inner_apply', mul_left_comm, Complex.conj_mul',
      show ((example2SV ρ n : ℝ) : ℂ) * ((‖x n‖ : ℝ) : ℂ) ^ 2 =
        (((example2SV ρ n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.closedSector_zero_eq]
    exact ⟨mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _), Complex.ofReal_im _⟩
  exact ⟨hmemStar.isCompactOperator, hsec, hmemStar, by
    simp_rw [example2Op_singularValue hρ]; exact example2SV_isLittleO hρ⟩

/-- If $|\arg u - \arg v| \le \theta < \pi/2$ for nonzero $u, v \in \mathbb{C}$, then
$u \overline{v} \in \mathfrak{L}_0(\theta)$. -/
theorem mem_closedSector_mul_conj_of_abs_arg_sub_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (harg : |u.arg - v.arg| ≤ θ) :
    u * starRingEnd ℂ v ∈ Complex.closedSector θ := by
  let α : ℝ := u.arg - v.arg; have hα_lt : |α| < Real.pi / 2 := harg.trans_lt hθ
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα_lt)
  have hpol : ∀ w : ℂ, w ≠ 0 → w.re = ‖w‖ * Real.cos w.arg ∧ w.im = ‖w‖ * Real.sin w.arg :=
    fun w hw ↦
      ⟨by rw [Complex.cos_arg hw, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)],
       by rw [Complex.sin_arg w, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]⟩
  have hre : (u * starRingEnd ℂ v).re = ‖u‖ * ‖v‖ * Real.cos α := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rw [(hpol u hu).1, (hpol u hu).2, (hpol v hv).1, (hpol v hv).2, Real.cos_sub]; ring
  have him : (u * starRingEnd ℂ v).im = ‖u‖ * ‖v‖ * Real.sin α := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg]
    rw [(hpol u hu).1, (hpol u hu).2, (hpol v hv).1, (hpol v hv).2, Real.sin_sub]; ring
  have htan_abs : |Real.sin α| = Real.tan |α| * Real.cos α := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_abs, div_mul_cancel₀ _ hcos_pos.ne']
    rcases le_total 0 α with hα0 | hα0
    · rw [abs_of_nonneg hα0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0
        (by linarith [(abs_lt.mp hα_lt).2, Real.pi_pos]))]
    · have hsin_np : Real.sin α ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hα0)
          (by linarith [(abs_lt.mp hα_lt).1, Real.pi_pos])
        rwa [Real.sin_neg, neg_nonneg] at this
      rw [abs_of_nonpos hα0, abs_of_nonpos hsin_np, Real.sin_neg]
  have htan_le : Real.tan |α| ≤ Real.tan θ := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos, abs_nonneg α], hα_lt⟩ ⟨by linarith [Real.pi_pos], hθ⟩ harg
  rw [mem_closedSector_iff_tan hθ0 hθ, hre, him, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * ‖v‖), htan_abs]
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htan_le
    hcos_pos.le) (by positivity)).trans_eq (by ring)⟩

/-- Polar-series sectoriality criterion (`\label{eq6}`, Example 2, `main.tex` lines 1111–1118):
if $B f = \sum_{n=0}^\infty s_n \langle e_n, f \rangle g_n$ and every summand
$s_n \langle f, g_n \rangle \langle e_n, f \rangle$ lies in $\mathfrak{L}_0(\theta)$, then
$B$ is sectorial with semi-angle $\theta$. -/
theorem isSectorialCLM_of_polar_series {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    {s : ℕ → ℝ} {e g : ℕ → H}
    (hsum : ∀ f : H, HasSum (fun n : ℕ ↦ ((s n : ℂ) * ⟪e n, f⟫_ℂ) • g n) (B f))
    (hsec : ∀ f : H, ∀ n : ℕ,
      (s n : ℂ) * ⟪f, g n⟫_ℂ * ⟪e n, f⟫_ℂ ∈ Complex.closedSector θ) :
    IsSectorialCLM B θ := by
  refine isSectorialCLM_iff.mpr ⟨hθ0, hθ, fun z hz ↦ ?_⟩
  obtain ⟨f, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  exact closedSector_hasSum hθ0 hθ (((innerSL ℂ f).hasSum (hsum f)).congr_fun fun n ↦ by
    simp only [innerSL_apply_apply, inner_smul_right]; ring) (hsec f)

/-- Repaired argument-angle criterion for Example 2 (`main.tex` line 1117): if
$|\arg\langle e_n, f \rangle - \arg\langle g_n, f \rangle| \le \theta$ for all $f \in \mathfrak{H}$
whenever both inner products are nonzero and $s_n \ge 0$, then $B$ is sectorial with semi-angle
$\theta$. Note that restricting $f$ to $\mathrm{R}(B)$ as written at `main.tex` line 1117 is
insufficient in general (see `README.md#formalization-notes` and
`erratum_L1117_polar_range_insufficient`). -/
theorem isSectorialCLM_of_polar_series_arg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    {s : ℕ → ℝ} (hs : ∀ n : ℕ, 0 ≤ s n) {e g : ℕ → H}
    (hsum : ∀ f : H, HasSum (fun n : ℕ ↦ ((s n : ℂ) * ⟪e n, f⟫_ℂ) • g n) (B f))
    (harg : ∀ f : H, ∀ n : ℕ, ⟪e n, f⟫_ℂ ≠ 0 → ⟪g n, f⟫_ℂ ≠ 0 →
      |(⟪e n, f⟫_ℂ).arg - (⟪g n, f⟫_ℂ).arg| ≤ θ) :
    IsSectorialCLM B θ := by
  refine isSectorialCLM_of_polar_series hθ0 hθ hsum fun f n ↦ ?_
  rw [show (s n : ℂ) * ⟪f, g n⟫_ℂ * ⟪e n, f⟫_ℂ =
      (s n : ℂ) * (⟪e n, f⟫_ℂ * starRingEnd ℂ ⟪g n, f⟫_ℂ) by rw [← inner_conj_symm f (g n)]; ring]
  by_cases he : ⟪e n, f⟫_ℂ = 0; · simp [he]
  by_cases hg : ⟪g n, f⟫_ℂ = 0; · simp [hg]
  have hmem := mem_closedSector_mul_conj_of_abs_arg_sub_le hθ0 hθ he hg (harg f n he hg)
  rw [mem_closedSector_iff_tan hθ0 hθ] at hmem ⊢
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg (hs n)]
  exact ⟨mul_nonneg (hs n) hmem.1, (mul_le_mul_of_nonneg_left hmem.2 (hs n)).trans_eq (by ring)⟩

private noncomputable def sqrtExample2SV (ρ : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (example2SV ρ n))

@[simp] private theorem coe_sqrtExample2SV (ρ : ℝ) (n : ℕ) :
    (sqrtExample2SV ρ n : ℝ) = Real.sqrt (example2SV ρ n) :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

private theorem sqrtExample2SV_antitone {ρ : ℝ} (hρ : 0 < ρ) : Antitone (sqrtExample2SV ρ) :=
  fun _ _ hmn ↦ NNReal.coe_le_coe.mp <| by
    rw [coe_sqrtExample2SV, coe_sqrtExample2SV]
    exact Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (example2SV_antitone hρ hmn))

private noncomputable def example2SqrtOp {ρ : ℝ} (hρ : 0 < ρ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (sqrtExample2SV_antitone hρ))

private theorem example2SqrtOp_apply {ρ : ℝ} (hρ : 0 < ρ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    example2SqrtOp hρ x n = ((sqrtExample2SV ρ n : ℝ) : ℂ) * x n :=
  (lp.diagonalCLM_apply _ x n).trans (by rw [lp.ofAntitone_apply]; rfl)

private theorem example2SqrtOp_isSelfAdjoint {ρ : ℝ} (hρ : 0 < ρ) :
    IsSelfAdjoint (example2SqrtOp hρ) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    HasSum.unique (lp.hasSum_inner (example2SqrtOp hρ x) y)
      ((lp.hasSum_inner x (example2SqrtOp hρ y)).congr_fun fun n ↦ ?_)
  change ⟪example2SqrtOp hρ x n, y n⟫_ℂ = ⟪x n, example2SqrtOp hρ y n⟫_ℂ
  rw [example2SqrtOp_apply hρ, example2SqrtOp_apply hρ, RCLike.inner_apply',
    RCLike.inner_apply', map_mul, Complex.conj_ofReal]; ring

private theorem example2SqrtOp_mul_self {ρ : ℝ} (hρ : 0 < ρ) :
    example2SqrtOp hρ * example2SqrtOp hρ = example2Op ρ := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
  change example2SqrtOp hρ (example2SqrtOp hρ x) n = example2Op ρ x n
  rw [example2SqrtOp_apply hρ, example2SqrtOp_apply hρ, example2Op_apply hρ, ← mul_assoc,
    coe_sqrtExample2SV, ← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg _)]

private noncomputable def lpSwap01 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (Equiv.swap 0 1 n), memℓp_gen <|
        (Equiv.swap (0 : ℕ) 1).summable_iff.mpr
          ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2)⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun x ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      exact ((Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖x n‖ ^ 2)).le

private theorem lpSwap01_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpSwap01 x n = x (Equiv.swap 0 1 n) := rfl

private theorem lpSwap01_norm (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖lpSwap01 x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
    exact (Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖x n‖ ^ 2)

private theorem lpSwap01_isSelfAdjoint : IsSelfAdjoint lpSwap01 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    HasSum.unique (lp.hasSum_inner (lpSwap01 x) y) <| by
      rw [← (Equiv.swap (0 : ℕ) 1).hasSum_iff]
      exact (lp.hasSum_inner x (lpSwap01 y)).congr_fun fun n ↦ by
        simp [lpSwap01_apply, Equiv.swap_apply_self]

/-- Non-normal sectorial operator of Example 2 on $\ell^2(\mathbb{N}, \mathbb{C})$:
$B = S (I + i \tan\theta_0\, J_{01}) S$, where $S = \mathrm{diag}(\sqrt{s_n})$ and $J_{01}$
swaps coordinates $0$ and $1$. -/
noncomputable def example2NonNormalOp (ρ θ₀ : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  if hρ : 0 < ρ then
    example2SqrtOp hρ ∘L (1 + Complex.I • ((Real.tan θ₀ : ℂ) • lpSwap01)) ∘L example2SqrtOp hρ
  else 0

/-- Coordinate action of `example2NonNormalOp ρ θ₀` for $\rho > 0$. -/
theorem example2NonNormalOp_apply {ρ : ℝ} (hρ : 0 < ρ) (θ₀ : ℝ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    example2NonNormalOp ρ θ₀ x n =
      (example2SV ρ n : ℝ) * x n +
        Complex.I * (Real.tan θ₀ : ℂ) * (Real.sqrt (example2SV ρ n) : ℂ) *
          (Real.sqrt (example2SV ρ (Equiv.swap 0 1 n)) : ℂ) * x (Equiv.swap 0 1 n) := by
  rw [example2NonNormalOp, dite_eq_left hρ]
  change (example2SqrtOp hρ ((1 + Complex.I • ((Real.tan θ₀ : ℂ) • lpSwap01))
    (example2SqrtOp hρ x))) n = _
  rw [example2SqrtOp_apply hρ, add_apply, one_apply_eq_self, smul_apply, smul_apply,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, lpSwap01_apply, example2SqrtOp_apply hρ, example2SqrtOp_apply hρ,
    mul_add, ← mul_assoc, ← mul_assoc, coe_sqrtExample2SV, coe_sqrtExample2SV,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg _)]; ring

/-- Complete Example 2 verification for `example2NonNormalOp`: compactness, sectoriality with
semi-angle $\theta_0$, strict non-normality $B B^* \ne B^* B$, membership in
$\mathfrak{S}^\star_\rho$, and $s_n(B) = o((n + 1)^{-1/\rho})$. -/
theorem example2NonNormalOp_properties {ρ θ₀ : ℝ} (hρ : 0 < ρ) (hθ0 : 0 < θ₀)
    (hθ : θ₀ < Real.pi / 2) :
    IsCompactOperator (example2NonNormalOp ρ θ₀) ∧
      IsSectorialCLM (example2NonNormalOp ρ θ₀) θ₀ ∧
      example2NonNormalOp ρ θ₀ * (example2NonNormalOp ρ θ₀).adjoint ≠
        (example2NonNormalOp ρ θ₀).adjoint * example2NonNormalOp ρ θ₀ ∧
      MemSchattenStar ρ (example2NonNormalOp ρ θ₀) ∧
      ((fun n : ℕ ↦ ((example2NonNormalOp ρ θ₀).singularValue n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / ρ))) := by
  let B := example2NonNormalOp ρ θ₀; let S := example2SqrtOp hρ; let t : ℝ := Real.tan θ₀
  let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    1 + Complex.I • ((t : ℂ) • lpSwap01)
  have hB_eq : B = S ∘L U ∘L S := by
    rw [show B = example2NonNormalOp ρ θ₀ from rfl, example2NonNormalOp, dite_eq_left hρ]
  have hS_sa : S.adjoint = S := (example2SqrtOp_isSelfAdjoint hρ).adjoint_eq
  have hU_adj : U.adjoint = 1 - Complex.I • ((t : ℂ) • lpSwap01) := by
    simp only [U, map_add, ContinuousLinearMap.adjoint_one, map_smulₛₗ, Complex.conj_I,
      Complex.conj_ofReal, lpSwap01_isSelfAdjoint.adjoint_eq, neg_smul, ← sub_eq_add_neg]
  have hB_adj : B.adjoint = example2NonNormalOp ρ (-θ₀) := by
    rw [hB_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hS_sa, hU_adj,
      ContinuousLinearMap.comp_assoc, example2NonNormalOp, dite_eq_left hρ]
    simp only [S, t, Real.tan_neg, Complex.ofReal_neg, neg_smul, smul_neg, ← sub_eq_add_neg]
  have hr : (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      ((2 : ℂ)⁻¹) • (B + B.adjoint) :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
      rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint]
      change (2⁻¹ : ℝ) • ((B + B.adjoint) x n) = ((2 : ℂ)⁻¹) • ((B + B.adjoint) x n)
      rw [Complex.real_smul]; push_cast; rfl
  have hReB : (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = example2Op ρ := by
    rw [hr]
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    have h2 : U + U.adjoint = (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _) := by
      rw [hU_adj]; ext y k; simp [U]; ring
    have h1 : B x + B.adjoint x = S ((U + U.adjoint) (S x)) := by
      rw [hB_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hS_sa,
        ContinuousLinearMap.comp_assoc]
      simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
    rw [smul_apply, add_apply, h1, h2, smul_apply, map_smul, one_apply_eq_self,
      ← mul_apply_eq_comp, example2SqrtOp_mul_self hρ, smul_smul]; norm_num
  have hsec : IsSectorialCLM B θ₀ := by
    refine isSectorialCLM_iff.mpr ⟨hθ0.le, hθ, fun z hz ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    have hS_in : ⟪x, B x⟫_ℂ = ⟪S x, U (S x)⟫_ℂ := by
      rw [hB_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, hS_sa]
    have him0 : (⟪S x, lpSwap01 (S x)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [inner_conj_symm]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        lpSwap01_isSelfAdjoint (S x) (S x)
    have hreal : ⟪S x, lpSwap01 (S x)⟫_ℂ = ((⟪S x, lpSwap01 (S x)⟫_ℂ).re : ℂ) :=
      Complex.ext rfl (by simp [him0])
    have hS_self : ⟪S x, S x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := Complex.ext
      (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S x)).symm)
      (Complex.conj_eq_iff_im.mp (inner_conj_symm (S x) (S x)))
    let a : ℝ := ‖S x‖ ^ 2; let b : ℝ := t * (⟪S x, lpSwap01 (S x)⟫_ℂ).re
    have hin : ⟪x, B x⟫_ℂ = (a : ℂ) + Complex.I * (b : ℂ) := by
      rw [hS_in]; change ⟪S x, S x + Complex.I • ((t : ℂ) • lpSwap01 (S x))⟫_ℂ = _
      rw [inner_add_right, inner_smul_right, inner_smul_right, hS_self, Complex.ofReal_mul]
      nth_rw 1 [hreal]
    rw [mem_closedSector_iff_tan hθ0.le hθ, hin]
    have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ
    have hcs : |(⟪S x, lpSwap01 (S x)⟫_ℂ).re| ≤ a := (Complex.abs_re_le_norm _).trans <|
      (norm_inner_le_norm _ _).trans_eq (by rw [lpSwap01_norm, ← pow_two])
    rw [show ((a : ℂ) + Complex.I * (b : ℂ)).re = a by simp,
      show ((a : ℂ) + Complex.I * (b : ℂ)).im = b by simp,
      show b = t * (⟪S x, lpSwap01 (S x)⟫_ℂ).re from rfl, abs_mul, abs_of_pos ht_pos]
    exact ⟨sq_nonneg _, mul_le_mul_of_nonneg_left hcs ht_pos.le⟩
  have hmemStar : MemSchattenStar ρ B := by
    rw [memSchattenStar_iff]; refine ⟨hρ, fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
    · let D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lpSwap01 - 1
      let v : lp (fun _ : ℕ ↦ ℂ) 2 := S (lp.single 2 0 1 - lp.single 2 1 1)
      have hD_rank : (S ∘L D ∘L S).toLinearMap.rank ≤ 1 := by
        refine (Submodule.rank_mono (show LinearMap.range (S ∘L D ∘L S).toLinearMap ≤
            Submodule.span ℂ ({v} : Set (lp (fun _ : ℕ ↦ ℂ) 2)) from fun _ ⟨x, hx⟩ ↦ ?_)).trans
          ((rank_span_le _).trans (by simp))
        have hDS : D (S x) = (S x 1 - S x 0) • (lp.single (2 : ℝ≥0∞) 0 1 - lp.single 2 1 1) := by
          ext k; simp only [D, sub_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lpSwap01_apply, lp.single_apply]
          rcases k with _ | _ | k <;> [simp; simp [Equiv.swap_apply_right];
            (rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
              Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]; ring)]
        rw [← hx]; change S (D (S x)) ∈ Submodule.span ℂ ({v} : Set (lp (fun _ : ℕ ↦ ℂ) 2))
        rw [hDS, map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hB_decomp : B = (1 + Complex.I * (t : ℂ)) • example2Op ρ +
          (Complex.I * (t : ℂ)) • (S ∘L D ∘L S) := by
        rw [hB_eq, ← example2SqrtOp_mul_self hρ]
        refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
        simp only [U, D, add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
          sub_apply, mul_apply_eq_comp, map_add, map_sub, map_smul, lp.coeFn_add, lp.coeFn_sub,
          lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hB_decomp]
      exact (((example2Op_theorem2_cond hρ).2.2.1.memSchatten_add hε).smul _).add
        ((ContinuousLinearMap.memSchatten_of_rank_le (by positivity) hD_rank).smul _)
    · have hRe_mem : (ℜ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).MemSchatten ρ := by
        rw [hr]
        exact (hmem.add ((ContinuousLinearMap.memSchatten_adjoint_iff ρ B).mpr hmem)).smul _
      rw [hReB] at hRe_mem; exact (example2Op_theorem2_cond hρ).2.2.1.not_memSchatten hRe_mem
  have hnonnorm : B * B.adjoint ≠ B.adjoint * B := by
    intro heq
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) 0 (1 : ℂ)
    have hval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e₀ 1) heq
    change B (B.adjoint e₀) 1 = B.adjoint (B e₀) 1 at hval
    have hB0 : B e₀ 0 = ((example2SV ρ 0 : ℝ) : ℂ) := by
      simp [B, example2NonNormalOp_apply hρ θ₀, e₀, lp.single_apply]
    have hB1 : B e₀ 1 = Complex.I * (t : ℂ) * (Real.sqrt (example2SV ρ 1) : ℂ) *
        (Real.sqrt (example2SV ρ 0) : ℂ) := by
      simp [B, example2NonNormalOp_apply hρ θ₀, e₀, lp.single_apply, t]
    have hBa0 : B.adjoint e₀ 0 = ((example2SV ρ 0 : ℝ) : ℂ) := by
      simp [hB_adj, example2NonNormalOp_apply hρ (-θ₀), e₀, lp.single_apply]
    have hBa1 : B.adjoint e₀ 1 = -Complex.I * (t : ℂ) * (Real.sqrt (example2SV ρ 1) : ℂ) *
        (Real.sqrt (example2SV ρ 0) : ℂ) := by
      rw [hB_adj, example2NonNormalOp_apply hρ (-θ₀), Equiv.swap_apply_right]
      simp only [e₀, lp.single_apply, Pi.single_eq_same, Real.tan_neg, Complex.ofReal_neg, t]
      rw [Pi.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)]; ring
    have hval1 : B (B.adjoint e₀) 1 = Complex.I * (t : ℂ) *
        (Real.sqrt (example2SV ρ 1) : ℂ) * (Real.sqrt (example2SV ρ 0) : ℂ) *
        (((example2SV ρ 0 : ℝ) : ℂ) - ((example2SV ρ 1 : ℝ) : ℂ)) := by
      rw [show B = example2NonNormalOp ρ θ₀ from rfl, example2NonNormalOp_apply hρ θ₀,
        Equiv.swap_apply_right, hBa0, hBa1]; ring
    have hval2 : B.adjoint (B e₀) 1 = Complex.I * (t : ℂ) *
        (Real.sqrt (example2SV ρ 1) : ℂ) * (Real.sqrt (example2SV ρ 0) : ℂ) *
        (((example2SV ρ 1 : ℝ) : ℂ) - ((example2SV ρ 0 : ℝ) : ℂ)) := by
      rw [hB_adj, example2NonNormalOp_apply hρ (-θ₀), Equiv.swap_apply_right, hB0, hB1]
      simp only [Real.tan_neg, Complex.ofReal_neg, t]; ring
    rw [hval1, hval2] at hval
    have hdiff : Complex.I * (t : ℂ) *
        (Real.sqrt (example2SV ρ 1) : ℂ) * (Real.sqrt (example2SV ρ 0) : ℂ) *
        (2 * (((example2SV ρ 0 : ℝ) : ℂ) - ((example2SV ρ 1 : ℝ) : ℂ))) = 0 := by
      linear_combination hval
    have hne : ∀ {r : ℝ}, 0 < r → (r : ℂ) ≠ 0 := fun h ↦ Complex.ofReal_ne_zero.mpr h.ne'
    have hsub : ((example2SV ρ 0 : ℝ) : ℂ) - ((example2SV ρ 1 : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      exact sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr (example2SV_one_lt_zero hρ)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (hne (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ)))
      (hne (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (example2SV_pos ρ 1)))))
      (hne (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (example2SV_pos ρ 0)))))
      (mul_ne_zero two_ne_zero hsub) hdiff
  exact ⟨hmemStar.isCompactOperator, hsec, hnonnorm, hmemStar,
    sectorial_isLittleO_singularValue_of_realPart hsec hρ
      (by rw [hReB]; exact (example2Op_theorem2_cond hρ).2.2.2)⟩

end Example2

/-! ### 4. Genuine-Carrier Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the missing index doubling at `main.tex` line 289:
there exists a compact sectorial operator $B$ with semi-angle $\theta = \pi/4$ on $\mathbb{C}^2$
satisfying $s_1(\mathfrak{Im}\,B) > \tan(\pi/4)\,s_1(\mathfrak{Re}\,B)$ (showing why
`singularValue_imaginaryPart_two_mul_le` requires the shifted index $2m$). -/
theorem erratum_L289_no_index_doubling :
    ∃ B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsCompactOperator B ∧ IsSectorialCLM B (Real.pi / 4) ∧
        Real.tan (Real.pi / 4) *
          ((ℜ B : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)).singularValue 1 : ℝ) <
          ((ℑ B : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)).singularValue 1 : ℝ) := by
  let E := EuclideanSpace ℂ (Fin 2); let eqv := EuclideanSpace.equiv (Fin 2) ℂ
  let mkOp (a b c d : ℂ) : E →L[ℂ] E := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ eqv.symm ![a * x 0 + b * x 1, c * x 0 + d * x 1]
      map_add' := fun _ _ ↦ by
        apply eqv.injective; ext i; fin_cases i <;> simp [E, PiLp.add_apply] <;> ring
      map_smul' := fun _ _ ↦ by
        apply eqv.injective; ext i; fin_cases i <;> simp [E, PiLp.smul_apply] <;> ring }
  let B := mkOp 4 (2 * Complex.I) (2 * Complex.I) 1
  let Badj := mkOp 4 (-2 * Complex.I) (-2 * Complex.I) 1
  have hAdj : B.adjoint = Badj := ((ContinuousLinearMap.eq_adjoint_iff Badj B).mpr fun x y ↦ by
    simp only [E, PiLp.inner_apply, Fin.sum_univ_two, Badj, B, mkOp, RCLike.inner_apply',
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    change starRingEnd ℂ (4 * x 0 + -2 * Complex.I * x 1) * y 0 +
        starRingEnd ℂ (-2 * Complex.I * x 0 + 1 * x 1) * y 1 =
      starRingEnd ℂ (x 0) * (4 * y 0 + 2 * Complex.I * y 1) +
        starRingEnd ℂ (x 1) * (2 * Complex.I * y 0 + 1 * y 1)
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat, Complex.conj_I]; ring).symm
  have hRe : ∀ x : E, (ℜ B : E →L[ℂ] E) x 0 = 4 * x 0 ∧
      (ℜ B : E →L[ℂ] E) x 1 = x 1 := fun x ↦ by
    have hr : ((2 : ℝ)⁻¹ : ℝ) • (B + B.adjoint) = ((2 : ℂ)⁻¹) • (B + B.adjoint) :=
      ContinuousLinearMap.ext fun y ↦ by
        change ((2 : ℝ)⁻¹ : ℝ) • ((B + B.adjoint) y) = ((2 : ℂ)⁻¹) • ((B + B.adjoint) y)
        rw [← Complex.coe_smul]; norm_num
    rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hr, smul_apply, add_apply, hAdj]
    change (2 : ℂ)⁻¹ * ((4 * x 0 + 2 * Complex.I * x 1) + (4 * x 0 + -2 * Complex.I * x 1)) =
        4 * x 0 ∧
      (2 : ℂ)⁻¹ * ((2 * Complex.I * x 0 + 1 * x 1) + (-2 * Complex.I * x 0 + 1 * x 1)) = x 1
    constructor <;> ring
  have hIm : ∀ x : E, (ℑ B : E →L[ℂ] E) x 0 = 2 * x 1 ∧
      (ℑ B : E →L[ℂ] E) x 1 = 2 * x 0 := fun x ↦ by
    have hi : -Complex.I • ((2 : ℝ)⁻¹ : ℝ) • (B - B.adjoint) =
        (-Complex.I * (2 : ℂ)⁻¹) • (B - B.adjoint) :=
      ContinuousLinearMap.ext fun y ↦ by
        change -Complex.I • (((2 : ℝ)⁻¹ : ℝ) • ((B - B.adjoint) y)) =
          (-Complex.I * (2 : ℂ)⁻¹) • ((B - B.adjoint) y)
        rw [← Complex.coe_smul, smul_smul]; norm_num
    rw [imaginaryPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hi, smul_apply, sub_apply,
      hAdj]
    change (-Complex.I * (2 : ℂ)⁻¹) *
        ((4 * x 0 + 2 * Complex.I * x 1) - (4 * x 0 + -2 * Complex.I * x 1)) = 2 * x 1 ∧
      (-Complex.I * (2 : ℂ)⁻¹) *
        ((2 * Complex.I * x 0 + 1 * x 1) - (-2 * Complex.I * x 0 + 1 * x 1)) = 2 * x 0
    constructor <;> · ring_nf; rw [Complex.I_sq]; ring
  have hcomp : IsCompactOperator B := (B.memSchatten_of_rank_le zero_lt_one
    ((LinearMap.rank_le_domain _).trans (by rw [← Module.finrank_eq_rank]))).isCompactOperator
  have hsec : IsSectorialCLM B (Real.pi / 4) := by
    refine isSectorialCLM_iff.mpr ⟨by positivity, by linarith [Real.pi_pos], fun z hz ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    let u : ℂ := starRingEnd ℂ (x 0) * x 1
    have hsq (w : ℂ) : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu : starRingEnd ℂ (x 0) * x 1 + starRingEnd ℂ (x 1) * x 0 = ((2 * u.re : ℝ) : ℂ) := by
      rw [← show starRingEnd ℂ u = starRingEnd ℂ (x 1) * x 0 by simp [u, map_mul, mul_comm]]
      exact Complex.add_conj u
    have hsum : ⟪x, B x⟫_ℂ = 4 * ((‖x 0‖ ^ 2 : ℝ) : ℂ) + ((‖x 1‖ ^ 2 : ℝ) : ℂ) +
        2 * Complex.I * ((2 * u.re : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply']
      change starRingEnd ℂ (x 0) * (4 * x 0 + 2 * Complex.I * x 1) +
        starRingEnd ℂ (x 1) * (2 * Complex.I * x 0 + 1 * x 1) = _
      linear_combination 4 * hsq (x 0) + hsq (x 1) + 2 * Complex.I * hu
    rw [mem_closedSector_iff_tan (by positivity) (by linarith [Real.pi_pos]), hsum,
      Real.tan_pi_div_four, one_mul]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    have hle : |4 * u.re| ≤ 4 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      have h2' : |u.re| ≤ ‖x 0‖ * ‖x 1‖ := (Complex.abs_re_le_norm u).trans_eq (by simp [u])
      rw [abs_mul, abs_of_pos (by norm_num)]; nlinarith [sq_nonneg (2 * ‖x 0‖ - ‖x 1‖)]
    refine ⟨by simp only [mul_zero, zero_mul, sub_zero, add_zero]; positivity, ?_⟩
    convert hle using 1 <;> ring_nf
  have hRe_sv : ((ℜ B : E →L[ℂ] E).singularValue 1 : ℝ) ≤ 1 := by
    let V : Submodule ℂ E := Submodule.span ℂ ({EuclideanSpace.single 0 (1 : ℂ)} : Set E)
    refine (NNReal.coe_le_coe.mpr ((ℜ B : E →L[ℂ] E).singularValue_le_nnnorm_comp_orthogonal
      ((rank_span_le _).trans (by simp) : Module.rank ℂ V ≤ (1 : ℕ)))).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_)
    have hy0 : (y : E) 0 = 0 := by
      have h := (Submodule.mem_orthogonal V y).mp y.2 (EuclideanSpace.single 0 1)
        (Submodule.subset_span rfl)
      rw [EuclideanSpace.inner_single_left] at h; simpa using h
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
    change ‖(ℜ B : E →L[ℂ] E) (y : E)‖ ^ 2 ≤ ‖(y : E)‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖(ℜ B : E →L[ℂ] E) (y : E) 0‖ ^ 2 + ‖(ℜ B : E →L[ℂ] E) (y : E) 1‖ ^ 2 ≤
      ‖(y : E) 0‖ ^ 2 + ‖(y : E) 1‖ ^ 2
    rw [(hRe (y : E)).1, (hRe (y : E)).2, hy0]; simp
  have hIm_sv : (2 : ℝ) ≤ ((ℑ B : E →L[ℂ] E).singularValue 1 : ℝ) := by
    refine (ℑ B : E →L[ℂ] E).le_singularValue_of_linearIndependent
      (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℂ)).linearIndependent (c := 2)
      fun x _ ↦ le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change (2 : ℝ) ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤
      ‖(ℑ B : E →L[ℂ] E) x 0‖ ^ 2 + ‖(ℑ B : E →L[ℂ] E) x 1‖ ^ 2
    rw [(hIm x).1, (hIm x).2, norm_mul, norm_mul, Complex.norm_two]; ring_nf; exact le_rfl
  exact ⟨B, hcomp, hsec, by rw [Real.tan_pi_div_four, one_mul]; linarith⟩

/-- Counterexample to `\label{eq1}` at `main.tex` line 329 (missing factor of $2$ and $H^{1/2}$
in place of $H$): for $H = 4I$, $G = I$, $W = H + i H^{1/2} G H^{1/2} = 4(1 + i)I$, and unit
vector $f \in \mathbb{C}$, $\mathrm{Im}\,\langle f, W^2 f \rangle = 32 \ne 8 =
\mathrm{Re}\,\langle H^{1/2} G H^{1/2} f, H^{1/2} f \rangle$. -/
theorem erratum_L329_eq1_factor_two :
    let E := EuclideanSpace ℂ (Fin 1)
    let H_op : E →L[ℂ] E := (4 : ℂ) • 1
    let G : E →L[ℂ] E := 1
    let W : E →L[ℂ] E := H_op + Complex.I • (CFC.sqrt H_op ∘L G ∘L CFC.sqrt H_op)
    let f : E := EuclideanSpace.single 0 1
    H_op.IsPositive ∧ IsSelfAdjoint G ∧ ‖f‖ = 1 ∧
      (⟪f, (W ^ 2) f⟫_ℂ).im ≠ (⟪CFC.sqrt H_op (G (CFC.sqrt H_op f)), CFC.sqrt H_op f⟫_ℂ).re ∧
      (⟪(W ^ 2) f, f⟫_ℂ).im ≠ (⟪CFC.sqrt H_op (G (CFC.sqrt H_op f)), CFC.sqrt H_op f⟫_ℂ).re := by
  intro E H_op G W f
  have h1_nn : (0 : E →L[ℂ] E) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hcast (n : ℝ) : (n : ℂ) • (1 : E →L[ℂ] E) = n • (1 : E →L[ℂ] E) :=
    ContinuousLinearMap.ext fun x ↦ by change (n : ℂ) • x = n • x; rw [Complex.coe_smul]
  have hH_pos : H_op.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp <| by
    rw [show H_op = (4 : ℝ) • (1 : E →L[ℂ] E) by simpa using hcast 4]
    exact smul_nonneg (by norm_num) h1_nn
  have hsqrt : CFC.sqrt H_op = (2 : ℂ) • 1 := CFC.sqrt_unique
    (ContinuousLinearMap.ext fun _ ↦ by
      simp only [H_op, mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul]; norm_num)
    (by rw [show (2 : ℂ) • (1 : E →L[ℂ] E) = (2 : ℝ) • 1 by simpa using hcast 2]
        exact smul_nonneg zero_le_two h1_nn)
  have hf_norm : ‖f‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℂ)).1 0
  have hf_in : ⟪f, f⟫_ℂ = 1 :=
    (orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℂ)) 0 0).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have hW : W = (4 + 4 * Complex.I : ℂ) • (1 : E →L[ℂ] E) := ContinuousLinearMap.ext fun x ↦ by
    simp only [W, H_op, G, hsqrt, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, smul_smul, ← add_smul]; congr 1; ring
  have hW_sq : W ^ 2 = (32 * Complex.I : ℂ) • (1 : E →L[ℂ] E) := by
    rw [pow_two, hW]; refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul, smul_smul]
    exact congrArg (· • x) (by linear_combination 16 * Complex.I_sq)
  have hW2 : (⟪f, (W ^ 2) f⟫_ℂ).im = 32 := by
    rw [hW_sq, smul_apply, one_apply_eq_self, inner_smul_right, hf_in, mul_one]; simp
  have hW2' : (⟪(W ^ 2) f, f⟫_ℂ).im = -32 := by
    have hconj := congrArg Complex.im (inner_conj_symm ((W ^ 2) f) f)
    rw [Complex.conj_im] at hconj; linarith
  have hrhs : (⟪CFC.sqrt H_op (G (CFC.sqrt H_op f)), CFC.sqrt H_op f⟫_ℂ).re = 8 := by
    simp only [G, hsqrt, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right, hf_in]
    simp; norm_num
  exact ⟨hH_pos, IsSelfAdjoint.one _, hf_norm, by linarith, by linarith⟩

/-- Counterexample to the missing square root at `main.tex` line 353:
with $\lambda_0 = 4$, $b_{00} = 1$, $\theta = \pi/4$,
$\frac{\cot\theta}{\lambda_0}\left(\sum b_{nk}^2 \frac{\lambda_n}{\lambda_k}\right)^{1/2} =
\frac{1}{4} < \frac{1}{2} = \cot\theta\left(\sum \frac{b_{nk}^2}{\lambda_k}\right)^{1/2}$. -/
theorem erratum_L353_missing_sqrt :
    let E := EuclideanSpace ℂ (Fin 1)
    let e : Fin 1 → E := fun i ↦ EuclideanSpace.single i 1
    let lam : Fin 1 → ℝ := fun _ ↦ 4
    let G : E →L[ℂ] E := 1
    let b : Fin 1 → Fin 1 → ℂ := fun n k ↦ ⟪e n, G (e k)⟫_ℂ
    let θ : ℝ := Real.pi / 4
    Orthonormal ℂ e ∧ (∀ n, 0 < lam n) ∧ Monotone lam ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      ((Real.tan θ)⁻¹ / lam 0) * Real.sqrt (∑ n, ∑ k, ‖b n k‖ ^ 2 * (lam n / lam k)) <
        (Real.tan θ)⁻¹ * Real.sqrt (∑ n, ∑ k, ‖b n k‖ ^ 2 / lam k) := by
  intro E e lam G b θ
  refine ⟨EuclideanSpace.orthonormal_single, fun _ ↦ by norm_num, fun _ _ _ ↦ le_rfl,
    by dsimp only [θ]; positivity, by dsimp only [θ]; linarith [Real.pi_pos], ?_⟩
  have hb00 : ‖b 0 0‖ = 1 := by
    dsimp only [b, G, e]; rw [one_apply_eq_self,
      orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℂ)) 0 0]; simp
  have hsqrt4 : Real.sqrt (4⁻¹ : ℝ) = 2⁻¹ := by
    rw [Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simp only [Fin.sum_univ_one, hb00, θ, Real.tan_pi_div_four, inv_one, one_mul, lam, one_pow,
    div_self (by norm_num : (4 : ℝ) ≠ 0), mul_one, Real.sqrt_one, one_div, hsqrt4]; norm_num

/-- Counterexample to the $\sec\psi$ coercivity constant at `main.tex` line 565:
for $\psi = \pi/4$, $\varphi = 1 + i \in \mathfrak{L}_0(\psi)$ and $f = e_0 \in \ell^2$,
$\mathrm{Re}\sum \varphi_n |f_n|^2 = 1 < 2 = \sec\psi \sum |\varphi_n| |f_n|^2$
(the valid bound uses $\cos\psi$ as proved in `satisfiesH2_diagWeightedOp`). -/
theorem erratum_L565_sec_vs_cos :
    let ψ : ℝ := Real.pi / 4
    let φv : ℕ → ℂ := fun _ ↦ 1 + Complex.I
    let f : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) 0 (1 : ℂ)
    0 ≤ ψ ∧ ψ < Real.pi / 2 ∧ (∀ n, φv n ∈ Complex.closedSector ψ) ∧ f ≠ 0 ∧
      (∑' n : ℕ, φv n * ((‖f n‖ ^ 2 : ℝ) : ℂ)).re <
        (Real.cos ψ)⁻¹ * ∑' n : ℕ, ‖φv n‖ * ‖f n‖ ^ 2 := by
  intro ψ φv f
  have hsum1 : (∑' n : ℕ, φv n * ((‖f n‖ ^ 2 : ℝ) : ℂ)) = 1 + Complex.I := by
    rw [tsum_eq_single 0] <;> [simp [f, φv, lp.single_apply];
      exact fun n hn ↦ by simp [f, lp.single_apply, Pi.single_eq_of_ne hn]]
  have hsum2 : (∑' n : ℕ, ‖φv n‖ * ‖f n‖ ^ 2) = Real.sqrt 2 := by
    have hnorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [tsum_eq_single 0] <;> [simp [f, φv, lp.single_apply, hnorm];
      exact fun n hn ↦ by simp [f, lp.single_apply, Pi.single_eq_of_ne hn]]
  refine ⟨by dsimp only [ψ]; positivity, by dsimp only [ψ]; linarith [Real.pi_pos],
    fun _ ↦ by
      rw [mem_closedSector_iff_tan (by dsimp only [ψ]; positivity)
        (by dsimp only [ψ]; linarith [Real.pi_pos])]
      simp [φv, ψ, Real.tan_pi_div_four],
    fun h ↦ by have := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h; simp [f] at this, ?_⟩
  rw [hsum1, hsum2, Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Real.cos_pi_div_four,
    inv_div, div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']; norm_num

/-- Counterexample to the inverted $\mathrm{Re}\,\psi / \mathrm{Im}\,\psi$ inequality at
`main.tex` lines 600–605: for $\xi = 1/2$, $\theta = \pi/4$, $\varepsilon = 1$, arbitrarily large
$z \in \mathfrak{L}_0(\theta)$ with small positive argument satisfy
$\mathrm{Re}\,\psi(z) / \mathrm{Im}\,\psi(z) > (1 + \varepsilon)\tan(\xi\theta)$. -/
theorem erratum_L600_inverted_ratio :
    ∀ R : ℝ, ∃ z ∈ Complex.closedSector (Real.pi / 4),
      R < ‖z‖ ∧ 0 < (psiFun (1 / 2) z).im ∧
        (1 + (1 : ℝ)) * Real.tan ((1 / 2) * (Real.pi / 4)) <
          (psiFun (1 / 2) z).re / (psiFun (1 / 2) z).im := by
  intro R
  have hθ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨R₀, hR₀⟩ := tendsto_arg_psiFun_sub (ξ := 1 / 2) (θ := Real.pi / 4)
    (by norm_num) (by norm_num) hθ (1 / 16) (by norm_num)
  let r : ℝ := max (max R R₀) 0 + 1; have hr_pos : 0 < r := by positivity
  let φ : ℝ := 1 / 4
  have hφ_lt : φ ≤ Real.pi / 4 := by dsimp only [φ]; linarith [Real.pi_gt_three]
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_arg : z.arg = φ := by
    rw [show z = (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) by
      simp only [z, mul_comm Complex.I _, Complex.exp_mul_I]]
    exact Complex.arg_mul_cos_add_sin_mul_I hr_pos
      ⟨by dsimp only [φ]; linarith [Real.pi_pos], hφ_lt.trans (by linarith [Real.pi_pos])⟩
  have hz_sec : z ∈ Complex.closedSector (Real.pi / 4) := (Complex.mem_closedSector_iff).mpr
    (Or.inr (by rw [hz_arg, abs_of_pos (by dsimp only [φ]; norm_num)]; exact hφ_lt))
  have harg_diff := hR₀ z hz_sec (by
    rw [hz_norm]; dsimp only [r]; linarith [le_max_right R R₀, le_max_left (max R R₀) 0])
  rw [hz_arg] at harg_diff; dsimp only [φ] at harg_diff
  have harg_lo : (1 / 16 : ℝ) < (psiFun (1 / 2) z).arg := by linarith [(abs_lt.mp harg_diff).1]
  have harg_hi : (psiFun (1 / 2) z).arg < 1 / 4 := by linarith [(abs_lt.mp harg_diff).2]
  have harg_pi2 : (psiFun (1 / 2) z).arg < Real.pi / 2 :=
    harg_hi.trans_le (hφ_lt.trans (by linarith [Real.pi_pos]))
  have hw0 : psiFun (1 / 2) z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.arg_zero] at harg_lo; norm_num at harg_lo
  have hsin_pos : 0 < Real.sin (psiFun (1 / 2) z).arg :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (harg_pi2.trans (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos (psiFun (1 / 2) z).arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_pi2⟩
  have him_pos : 0 < (psiFun (1 / 2) z).im := by
    have := mul_pos hsin_pos (norm_pos_iff.mpr hw0)
    rwa [Complex.sin_arg, div_mul_cancel₀ _ (norm_pos_iff.mpr hw0).ne'] at this
  have hsin_lt := (Real.sin_lt (by linarith : 0 < (psiFun (1 / 2) z).arg)).trans harg_hi
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (psiFun (1 / 2) z).arg := by
    have := Real.sin_sq_add_cos_sq (psiFun (1 / 2) z).arg
    nlinarith [sq_nonneg (Real.sin (psiFun (1 / 2) z).arg),
      sq_nonneg (Real.cos (psiFun (1 / 2) z).arg)]
  have htan_lt : Real.tan (psiFun (1 / 2) z).arg < 1 / 2 := by
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]; nlinarith
  have hbound : (1 + (1 : ℝ)) * Real.tan ((1 / 2) * (Real.pi / 4)) < 2 := by
    have hlt := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ⟩
      (by linarith [Real.pi_pos] : (1 / 2) * (Real.pi / 4) < Real.pi / 4)
    rw [Real.tan_pi_div_four] at hlt; linarith
  have hinv_gt : (2 : ℝ) < (Real.tan (psiFun (1 / 2) z).arg)⁻¹ := (lt_inv_comm₀ (by norm_num)
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) harg_pi2)).mpr (by linarith)
  refine ⟨z, hz_sec, by
    rw [hz_norm]; dsimp only [r]; linarith [le_max_left R R₀, le_max_left (max R R₀) 0],
    him_pos, ?_⟩
  rw [show (psiFun (1 / 2) z).re / (psiFun (1 / 2) z).im = (Real.tan (psiFun (1 / 2) z).arg)⁻¹ by
    rw [Complex.tan_arg, inv_div]]; linarith

/-- Counterexample to the wrong mean-value exponent at `main.tex` line 902:
for $p = 2$, $\xi_0 = 2$, $\xi_1 = 3$,
$\xi_1^p - \xi_0^p = 5 < 16 = p\,\xi_0^{p+1}(\xi_1 - \xi_0)$
(the valid exponent on $\xi_0$ is $p - 1$, not $p + 1$). -/
theorem erratum_L902_mvt_exponent :
    let p : ℝ := 2
    let ξ₀ : ℝ := 2
    let ξ₁ : ℝ := 3
    1 ≤ p ∧ 0 < ξ₀ ∧ ξ₀ < ξ₁ ∧ ξ₁ ^ p - ξ₀ ^ p < p * ξ₀ ^ (p + 1) * (ξ₁ - ξ₀) := by
  norm_num

end ErrataCounterexamples

end

end Papers.arxiv_2303_11627

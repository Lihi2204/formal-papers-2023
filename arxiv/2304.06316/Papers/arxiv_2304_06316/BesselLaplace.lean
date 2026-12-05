module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Modified Bessel Closed Forms, Fractional Vertical-Line Integrals, and Leading Rademacher Profile

This module develops the real and complex modified-Bessel closed forms, fractional inverse-Laplace
vertical-line integrals, and asymptotic log-concavity of the leading Hardy--Ramanujan--Rademacher
profile for the circle-method analysis of $k$-colored partition $k$-cranks
(`main.tex`, `arXiv:2304.06316v1`) under standard Lean axioms:

1. **Half-Integer Closed Forms, Upper Bounds, and Monotonicity of `Real.besselI`**:
   - `Papers.«arxiv-2304.06316».besselI_five_halves`: closed form of $I_{5/2}(x)$ for $x > 0$.
   - `Papers.«arxiv-2304.06316».besselI_three_halves_le`: upper bound
     $I_{3/2}(x) \le e^x / \sqrt{2\pi x}$ for $x > 0$.
   - `Papers.«arxiv-2304.06316».strictMonoOn_besselI`: strict monotonicity of $x \mapsto I_\nu(x)$
     on $(0, \infty)$ for every real order $\nu \ge 0$.

2. **Fractional Inverse-Laplace Vertical-Line Bessel Integral ($\nu > 0$)**:
   - `Papers.«arxiv-2304.06316».integral_cexp_add_inv_div_one_add_mul_I_cpow`: exact evaluation of
     $\int_{\mathbb{R}} \exp(A(1 + iu) + B/(1 + iu))\,(1 + iu)^{-(\nu + 1)}\,du$ in terms of
     `Real.besselI ν (2 * Real.sqrt (A * B))` for $\nu, A, B > 0$.
   - `Papers.«arxiv-2304.06316».integral_cexp_add_div_one_add_mul_I_cpow_of_nonpos`: vanishing of
     the vertical integral for $\nu > 0$, $A \le 0$, and arbitrary $B \in \mathbb{C}$.

3. **Asymptotic Strict Log-Concavity and Equivalence of the Leading Rademacher--Bessel Profile**:
   - `Papers.«arxiv-2304.06316».rademacherMainProfile`,
     `Papers.«arxiv-2304.06316».exists_log_rademacherMainProfile_second_diff_le`, and
     `Papers.«arxiv-2304.06316».isEquivalent_rademacherMainProfile`.

## Main declarations

- `Papers.«arxiv-2304.06316».besselI_five_halves`,
  `Papers.«arxiv-2304.06316».besselI_three_halves_le`,
  `Papers.«arxiv-2304.06316».strictMonoOn_besselI`
- `Papers.«arxiv-2304.06316».integral_cexp_add_inv_div_one_add_mul_I_cpow`,
  `Papers.«arxiv-2304.06316».integral_cexp_add_div_one_add_mul_I_cpow_of_nonpos`
- `Papers.«arxiv-2304.06316».rademacherMainProfile`,
  `Papers.«arxiv-2304.06316».rademacherMainProfile_def`,
  `Papers.«arxiv-2304.06316».exists_log_rademacherMainProfile_second_diff_le`,
  `Papers.«arxiv-2304.06316».isEquivalent_rademacherMainProfile`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\label{def-I}`, `\label{b-I}`, `\label{ditui}`, `\label{def-I-12}`:
    `Papers.«arxiv-2304.06316».besselI_five_halves`,
    `Papers.«arxiv-2304.06316».besselI_three_halves_le`,
    `Papers.«arxiv-2304.06316».strictMonoOn_besselI`.
  - `\label{hatS11-1}`:
    `Papers.«arxiv-2304.06316».integral_cexp_add_inv_div_one_add_mul_I_cpow`,
    `Papers.«arxiv-2304.06316».integral_cexp_add_div_one_add_mul_I_cpow_of_nonpos`.
  - `\label{asym-pk}`, `\label{ineq-concave}`:
    `Papers.«arxiv-2304.06316».rademacherMainProfile`,
    `Papers.«arxiv-2304.06316».exists_log_rademacherMainProfile_second_diff_le`,
    `Papers.«arxiv-2304.06316».isEquivalent_rademacherMainProfile`.

-/

public section

namespace Papers.arxiv_2304_06316

open Asymptotics Complex Filter MeasureTheory Set
open scoped BigOperators FourierTransform Nat Real Topology

/-! ### 1. Half-Integer Closed Forms, Upper Bounds, and Monotonicity of `Real.besselI` -/

private lemma sqrt_two_div_pi_mul_eq {x : ℝ} :
    Real.sqrt (2 / (Real.pi * x)) = 2 * (1 / Real.sqrt (2 * Real.pi * x)) := by
  have h1 : 2 / (Real.pi * x) = 4 / (2 * Real.pi * x) := by ring
  rw [h1, Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

/-- Half-integer closed form
$I_{5/2}(x) = \frac{1}{\sqrt{2\pi x}}\left(-\frac{6}{x}\cosh x + \left(2 + \frac{6}{x^2}\right)
\sinh x\right)$ for $x > 0$. -/
theorem besselI_five_halves {x : ℝ} (hx : 0 < x) :
    Real.besselI (5 / 2) x =
      (1 / Real.sqrt (2 * Real.pi * x)) *
        (-(6 / x) * Real.cosh x + (2 + 6 / x ^ 2) * Real.sinh x) := by
  have hrec := Real.besselI_sub_besselI (3 / 2) hx.ne'
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by ring,
    Real.besselI_one_half hx, Real.besselI_three_halves hx, sqrt_two_div_pi_mul_eq] at hrec
  have h5 :
      Real.besselI (5 / 2) x =
        2 * (1 / Real.sqrt (2 * Real.pi * x)) * Real.sinh x -
          2 * (3 / 2) / x *
            (2 * (1 / Real.sqrt (2 * Real.pi * x)) * (Real.cosh x - Real.sinh x / x)) := by
    linarith
  rw [h5]
  field_simp [hx.ne']
  ring

/-- Upper bound $I_{3/2}(x) \le \frac{e^x}{\sqrt{2\pi x}}$ for every $x > 0$. -/
theorem besselI_three_halves_le {x : ℝ} (hx : 0 < x) :
    Real.besselI (3 / 2) x ≤ Real.exp x / Real.sqrt (2 * Real.pi * x) := by
  rw [Real.besselI_three_halves hx, sqrt_two_div_pi_mul_eq, Real.cosh_eq, Real.sinh_eq]
  have hexp2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hexp_prod : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul : (1 + x) * Real.exp (-x) ≤ Real.exp x := by
    calc (1 + x) * Real.exp (-x)
        ≤ (1 + 2 * x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos (-x)).le
      _ ≤ Real.exp (2 * x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos (-x)).le
      _ = Real.exp x := hexp_prod
  have hinner :
      2 * ((Real.exp x + Real.exp (-x)) / 2 - (Real.exp x - Real.exp (-x)) / 2 / x) ≤
        Real.exp x := by
    rw [div_div]
    have hdiff :
        2 * ((Real.exp x + Real.exp (-x)) / 2 - (Real.exp x - Real.exp (-x)) / (2 * x)) -
          Real.exp x = ((1 + x) * Real.exp (-x) - Real.exp x) / x := by
      field_simp [hx.ne']
      ring
    have hle0 : ((1 + x) * Real.exp (-x) - Real.exp x) / x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
    linarith
  calc 2 * (1 / Real.sqrt (2 * Real.pi * x)) *
        ((Real.exp x + Real.exp (-x)) / 2 - (Real.exp x - Real.exp (-x)) / 2 / x)
      = (1 / Real.sqrt (2 * Real.pi * x)) *
          (2 * ((Real.exp x + Real.exp (-x)) / 2 - (Real.exp x - Real.exp (-x)) / 2 / x)) := by
        ring
    _ ≤ (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp x :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = Real.exp x / Real.sqrt (2 * Real.pi * x) := one_div_mul_eq_div _ _

/-- For every real order $\nu \ge 0$, the modified Bessel function $x \mapsto I_\nu(x)$ is strictly
increasing on $(0, \infty)$. -/
theorem strictMonoOn_besselI {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (Real.besselI ν) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact ((Real.hasDerivAt_besselI ν (mem_Ioi.mp hx).ne').continuousAt).continuousWithinAt
  · rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    rw [(Real.hasDerivAt_besselI ν hx0.ne').deriv]
    have hI1 : 0 < Real.besselI (ν + 1) x := Real.besselI_pos (by linarith) hx0
    have hI0 : 0 < Real.besselI ν x := Real.besselI_pos (by linarith) hx0
    have hterm : 0 ≤ ν / x * Real.besselI ν x :=
      mul_nonneg (div_nonneg hν hx0.le) hI0.le
    linarith

/-! ### 2. Fractional Inverse-Laplace / Vertical-Line Bessel Integral ($\nu > 0$) -/

private lemma norm_one_add_mul_I_eq (u : ℝ) :
    ‖(1 : ℂ) + (u : ℂ) * Complex.I‖ = Real.sqrt (1 + u ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma one_add_mul_I_mem_slitPlane (u : ℝ) :
    (1 : ℂ) + (u : ℂ) * Complex.I ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma one_add_mul_I_ne_zero' (u : ℝ) :
    (1 : ℂ) + (u : ℂ) * Complex.I ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_mul_I_mem_slitPlane u)

private lemma norm_one_add_mul_I_cpow_neg (s u : ℝ) :
    ‖((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1))‖ =
      (1 + u ^ 2) ^ (-(s + 1) / 2) := by
  have hcast : -((s : ℂ) + 1) = ((-(s + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_cpow_real, norm_one_add_mul_I_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma integrable_one_add_sq_rpow_neg {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) := by
  have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hIoi : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(s + 1)) (by linarith) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + u ^ 2) ^ (-(s + 1) / 2)
        ≤ (u ^ 2) ^ (-(s + 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith) (by linarith)
      _ = u ^ (-(s + 1)) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
          congr 1
          ring
  have hIio : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) (Iio (-1)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Iio (-1 : ℝ) = Ioi 1 := by
      ext u
      simp only [mem_preimage, Homeomorph.coe_neg, mem_Iio, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [Homeomorph.coe_neg, show Neg.neg ⁻¹' Iio (-1 : ℝ) = Ioi 1 from hpre]
    exact hIoi.congr_fun (fun u _ ↦ by simp [Function.comp_apply]) measurableSet_Ioi
  rw [← integrableOn_univ]
  have hunion : (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
    ext u
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt u 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [hunion]
  exact (hIio.union hcont.integrableOn_Icc).union hIoi

private lemma integrable_one_add_mul_I_cpow_neg {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ ↦ ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1))) := by
  refine (integrable_one_add_sq_rpow_neg hs).mono' ?_
    (Eventually.of_forall fun u ↦ (norm_one_add_mul_I_cpow_neg s u).le)
  refine (continuous_iff_continuousAt.mpr fun u ↦ ?_).aestronglyMeasurable
  exact ContinuousAt.cpow (by fun_prop) continuousAt_const
    (Or.inl (by simp : 0 < ((1 : ℂ) + (u : ℂ) * Complex.I).re))

private lemma integrableOn_rpow_mul_cexp_neg {s : ℝ} (hs : -1 < s) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ ((x ^ s : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) := by
  have hreal : IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-z.re * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hz
  refine hreal.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne')).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le s),
      Complex.norm_exp, show (-z * (x : ℂ)).re = -z.re * x ^ (1 : ℝ) by simp [Real.rpow_one]]

private lemma differentiableOn_laplace_rpow {s : ℝ} (hs : 0 < s) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ x in Ioi (0 : ℝ), ((x ^ s : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  let V : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
  have hV_nhds : V ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz₀)
  let F : ℂ → ℝ → ℂ := fun z x ↦ ((x ^ s : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z x ↦ -((x : ℂ) * (((x ^ s : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))))
  let bound : ℝ → ℝ := fun x ↦ x ^ (s + 1) * Real.exp (-(z₀.re / 2) * x ^ (1 : ℝ))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (half_pos hz₀)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (s := V) (x₀ := z₀) (F := F) (F' := F') (bound := bound) hV_nhds ?_
    (integrableOn_rpow_mul_cexp_neg (by linarith) hz₀) ?_ ?_ hb_int ?_).2.differentiableAt
  · refine Eventually.of_forall fun z ↦ ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne')).mul (by fun_prop)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((Complex.continuous_ofReal.comp continuous_id).continuousOn.mul
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne')).mul
        (by fun_prop))).neg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z (hz : z₀.re / 2 < z.re)
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le s), Complex.norm_exp,
      show (-z * (x : ℂ)).re = -z.re * x by simp, Real.rpow_one,
      show x * (x ^ s * Real.exp (-z.re * x)) = (x * x ^ s) * Real.exp (-z.re * x) by ring,
      show x * x ^ s = x ^ (s + 1) by
        rw [← Real.rpow_one_add' hx.le (by linarith), add_comm 1 s]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ z _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(x : ℂ)) z :=
      ((hasDerivAt_id' z).neg.mul_const (x : ℂ)).congr_deriv (by ring)
    exact (h1.cexp.const_mul ((x ^ s : ℝ) : ℂ)).congr_deriv (by ring)

private lemma integral_Ioi_rpow_mul_cexp_neg {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Ioi (0 : ℝ), ((x ^ s : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)) =
      z ^ (-((s : ℂ) + 1)) * (Real.Gamma (s + 1) : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let L : ℂ → ℂ := fun w ↦ ∫ x in Ioi (0 : ℝ), ((x ^ s : ℝ) : ℂ) * Complex.exp (-w * (x : ℂ))
  let R : ℂ → ℂ := fun w ↦ w ^ (-((s : ℂ) + 1)) * (Real.Gamma (s + 1) : ℂ)
  have hL_an : AnalyticOnNhd ℂ L U := (differentiableOn_laplace_rpow hs).analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun w (hw : 0 < w.re) ↦ ?_) hU_open
    exact ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _).differentiableWithinAt
  have hreal_eq : ∀ r : ℝ, 0 < r → L (r : ℂ) = R (r : ℂ) := fun r hr ↦ by
    have ha : 0 < (((s : ℂ) + 1)).re := by simp; linarith
    have hG := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s : ℂ) + 1) ha hr
    rw [add_sub_cancel_right] at hG
    have hlhs : L (r : ℂ) = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s : ℂ) * Complex.exp (-((r : ℂ) * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [Complex.ofReal_cpow hx.le, neg_mul]
    have hrhs : (1 / (r : ℂ)) ^ ((s : ℂ) + 1) * Complex.Gamma ((s : ℂ) + 1) = R (r : ℂ) := by
      dsimp only [R]
      have hgam : Complex.Gamma ((s : ℂ) + 1) = (Real.Gamma (s + 1) : ℂ) := by
        rw [show (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
      have hpow : (1 / (r : ℂ)) ^ ((s : ℂ) + 1) = (r : ℂ) ^ (-((s : ℂ) + 1)) := by
        have h1 : (1 / (r : ℂ)) = ((r⁻¹ : ℝ) : ℂ) := by push_cast; ring
        have h2 : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, h2, ← Complex.ofReal_cpow (inv_pos.mpr hr).le, Real.inv_rpow hr.le,
          ← Real.rpow_neg hr.le, Complex.ofReal_cpow hr.le]
        push_cast; ring
      rw [hgam, hpow]
    rw [hlhs, hG, hrhs]
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), L w = R w := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal_eq _ (by positivity))
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_pre h1_mem hfreq hz

private lemma integral_cexp_mul_one_add_mul_I_cpow_neg {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∫ u : ℝ, Complex.exp ((c : ℂ) * (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1)) =
      if 0 < c then ((2 * Real.pi * c ^ s / Real.Gamma (s + 1) : ℝ) : ℂ) else 0 := by
  let g : ℝ → ℂ := fun x ↦
    if 0 < x then ((x ^ s * Real.exp (-x) / Real.Gamma (s + 1) : ℝ) : ℂ) else 0
  have hg_cont : Continuous g := by
    have h0 : ((0 : ℝ) ^ s * Real.exp (-(0 : ℝ)) / Real.Gamma (s + 1)) = 0 := by
      rw [Real.zero_rpow hs.ne', zero_mul, zero_div]
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact continuousAt_const.congr
        (eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (ite_eq_right (not_lt_of_gt hy)).symm)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont0 : ContinuousAt
          (fun y : ℝ ↦ ((y ^ s * Real.exp (-y) / Real.Gamma (s + 1) : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).mul
            (Real.continuous_exp.comp continuous_neg).continuousAt).div_const _)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
      refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
      simp only [g, lt_self_iff_false, ↓reduceIte]
      split_ifs with hy0
      · have hzeroC : (((0 : ℝ) ^ s * Real.exp (-(0 : ℝ)) / Real.Gamma (s + 1) : ℝ) : ℂ) = 0 := by
          rw [h0, Complex.ofReal_zero]
        have hball' := hball hy
        rw [hzeroC] at hball'
        simpa [dist_zero_right] using hball'
      · simpa using hε
    · have hcont_x : ContinuousAt
          (fun y : ℝ ↦ ((y ^ s * Real.exp (-y) / Real.Gamma (s + 1) : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp
          (((Real.continuousAt_rpow_const x s (Or.inl hx.ne')).mul
            (Real.continuous_exp.comp continuous_neg).continuousAt).div_const _)
      exact hcont_x.congr
        (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (ite_eq_left hy).symm)
  have hg_int : Integrable g := by
    have h1 : IntegrableOn
        (fun x : ℝ ↦ ((x ^ s * Real.exp (-x) / Real.Gamma (s + 1) : ℝ) : ℂ)) (Ioi 0) := by
      have hgam := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
      exact ((hgam.congr_fun (fun x _ ↦ by rw [add_sub_cancel_right, mul_comm])
        measurableSet_Ioi).div_const _).ofReal
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    exact h1.congr (Eventually.of_forall fun x ↦ by simp [Set.indicator, g])
  have hF : ∀ ξ : ℝ,
      𝓕 g ξ = ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((s : ℂ) + 1)) := by
    intro ξ
    rw [Real.fourier_eq']
    have hind : (fun x : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)) • g x) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          ((Real.Gamma (s + 1) : ℂ)⁻¹) *
            (((x ^ s : ℝ) : ℂ) *
              Complex.exp (-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (x : ℂ)))) := by
      ext x
      by_cases hx : 0 < x
      · have hxI : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hx
        simp only [indicator_of_mem hxI, g, ite_eq_left hx, smul_eq_mul, RCLike.inner_apply,
          conj_trivial]
        push_cast
        rw [div_eq_inv_mul]
        have hrearr :
            Complex.exp (-2 * (Real.pi : ℂ) * ((ξ : ℂ) * (x : ℂ)) * Complex.I) *
              ((Real.Gamma (s + 1) : ℂ)⁻¹ * (((x ^ s : ℝ) : ℂ) * Complex.exp (-(x : ℂ)))) =
            (Real.Gamma (s + 1) : ℂ)⁻¹ *
              (((x ^ s : ℝ) : ℂ) *
                (Complex.exp (-2 * (Real.pi : ℂ) * ((ξ : ℂ) * (x : ℂ)) * Complex.I) *
                  Complex.exp (-(x : ℂ)))) := by ring
        rw [hrearr, ← Complex.exp_add]
        congr 3
        ring
      · simp [g, hx]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_mul_cexp_neg hs (by simp)]
    have hgam_ne : (Real.Gamma (s + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hgam_ne]
  have hF_int : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun ξ : ℝ ↦
      ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((s : ℂ) + 1)) from funext hF]
    exact (integrable_one_add_mul_I_cpow_neg hs).comp_mul_left'
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hF_int) c
  rw [Real.fourierInv_eq'] at hinv
  have hchange :
      ∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ ξ c) * Complex.I)) • 𝓕 g ξ =
        ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ u : ℝ, Complex.exp ((c : ℂ) * ((u : ℂ) * Complex.I)) *
            ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1)) := by
    have hcomp := Measure.integral_comp_mul_left
      (g := fun u : ℝ ↦ Complex.exp ((c : ℂ) * ((u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1))) (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)] at hcomp
    rw [← hcomp]
    congr 1
    ext ξ
    rw [hF ξ, smul_eq_mul]
    congr 1
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hchange] at hinv
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (c : ℂ) * z) hinv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs : ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (c : ℂ) *
      (((2 * Real.pi)⁻¹ : ℝ) •
        ∫ u : ℝ, Complex.exp ((c : ℂ) * ((u : ℂ) * Complex.I)) *
          ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1))) =
      ∫ u : ℝ, Complex.exp ((c : ℂ) * (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1)) := by
    rw [Complex.real_smul]
    have hrearr :
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (c : ℂ) *
          ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
            ∫ u : ℝ, Complex.exp ((c : ℂ) * ((u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1))) =
        (((2 * Real.pi) * (2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (c : ℂ) *
            ∫ u : ℝ, Complex.exp ((c : ℂ) * ((u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((s : ℂ) + 1))) := by
      push_cast; ring
    rw [hrearr, mul_inv_cancel₀ hpi, Complex.ofReal_one, one_mul, ← integral_const_mul]
    congr 1
    ext u
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hlhs] at hmul
  rw [hmul]
  dsimp only [g]
  split_ifs with hc
  · push_cast
    have hrearr :
        2 * (Real.pi : ℂ) * Complex.exp (c : ℂ) *
          (((c ^ s : ℝ) : ℂ) * Complex.exp (-(c : ℂ)) / (Real.Gamma (s + 1) : ℂ)) =
        2 * (Real.pi : ℂ) * ((c ^ s : ℝ) : ℂ) *
          (Complex.exp (c : ℂ) * Complex.exp (-(c : ℂ))) / (Real.Gamma (s + 1) : ℂ) := by ring
    rw [hrearr, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  · simp

private lemma norm_taylor_term_cpow_le {ν : ℝ} (A : ℝ) (B : ℂ) (j : ℕ) (u : ℝ) :
    ‖(B ^ j / (j.factorial : ℂ)) *
        (Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I)) *
          ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1)))‖ ≤
      (‖B‖ ^ j / (j.factorial : ℝ)) * Real.exp A * (1 + u ^ 2) ^ (-(ν + 1) / 2) := by
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_exp,
    show ((A : ℂ) * (1 + (u : ℂ) * Complex.I)).re = A by simp,
    norm_one_add_mul_I_cpow_neg ((j : ℝ) + ν) u]
  have h1u : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hpow : (1 + u ^ 2) ^ (-((j : ℝ) + ν + 1) / 2) ≤ (1 + u ^ 2) ^ (-(ν + 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1u (by linarith [j.cast_nonneg (α := ℝ)])
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg A)) (by positivity)

private lemma hasSum_integral_cexp_add_div_one_add_mul_I_cpow {ν : ℝ} (hν : 0 < ν) (A : ℝ)
    (B : ℂ) :
    HasSum
      (fun j : ℕ ↦ ∫ u : ℝ,
        (B ^ j / (j.factorial : ℂ)) *
          (Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I)) *
            ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1))))
      (∫ u : ℝ,
        Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) + B / (1 + (u : ℂ) * Complex.I)) *
          ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((ν : ℂ) + 1))) := by
  let F : ℕ → ℝ → ℂ := fun j u ↦
    (B ^ j / (j.factorial : ℂ)) *
      (Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1)))
  let bound : ℕ → ℝ → ℝ := fun j u ↦
    (‖B‖ ^ j / (j.factorial : ℝ)) * Real.exp A * (1 + u ^ 2) ^ (-(ν + 1) / 2)
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦ by
    refine (continuous_iff_continuousAt.mpr fun u ↦ ?_).aestronglyMeasurable
    exact continuousAt_const.mul ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I))).continuousAt.mul
      (ContinuousAt.cpow (by fun_prop) continuousAt_const
        (Or.inl (by simp : 0 < ((1 : ℂ) + (u : ℂ) * Complex.I).re))))
  have hbound_le : ∀ j, ∀ᵐ u ∂volume, ‖F j u‖ ≤ bound j u := fun j ↦
    Eventually.of_forall fun u ↦ norm_taylor_term_cpow_le A B j u
  have hsum_bound : ∀ᵐ u ∂volume, Summable (fun j ↦ bound j u) :=
    Eventually.of_forall fun u ↦ by
      have h1 : Summable (fun j : ℕ ↦ ‖B‖ ^ j / (j.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp ‖B‖).summable
      simpa only [bound, mul_assoc] using
        h1.mul_right (Real.exp A * (1 + u ^ 2) ^ (-(ν + 1) / 2))
  have hint_bound : Integrable (fun u : ℝ ↦ ∑' j, bound j u) := by
    have htsum : (fun u : ℝ ↦ ∑' j, bound j u) =
        fun u : ℝ ↦ (Real.exp ‖B‖ * Real.exp A) * (1 + u ^ 2) ^ (-(ν + 1) / 2) := by
      ext u
      dsimp only [bound]
      simp_rw [mul_assoc, tsum_mul_right]
      have hexp : ∑' j : ℕ, ‖B‖ ^ j / (j.factorial : ℝ) = Real.exp ‖B‖ := by
        have := (NormedSpace.expSeries_div_hasSum_exp ‖B‖).tsum_eq
        rwa [← Real.exp_eq_exp_ℝ] at this
      rw [hexp]
    rw [htsum]
    exact (integrable_one_add_sq_rpow_neg hν).const_mul _
  have hF_hasSum : ∀ᵐ u ∂volume, HasSum (fun j ↦ F j u)
      (Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) + B / (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((ν : ℂ) + 1))) :=
    Eventually.of_forall fun u ↦ by
      set w : ℂ := (1 : ℂ) + (u : ℂ) * Complex.I
      have hw : w ≠ 0 := one_add_mul_I_ne_zero' u
      have hexp := NormedSpace.expSeries_div_hasSum_exp (B / w)
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      have hmul := (hexp.mul_left (Complex.exp ((A : ℂ) * w))).mul_right
        (w ^ (-((ν : ℂ) + 1)))
      rw [← Complex.exp_add] at hmul
      refine hmul.congr_fun fun j ↦ ?_
      dsimp only [F, w]
      have hpow : (w ^ j)⁻¹ * w ^ (-((ν : ℂ) + 1)) =
          w ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1)) := by
        rw [← Complex.cpow_natCast w j, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hw]
        congr 1
        push_cast
        ring
      rw [div_pow, div_div, div_eq_mul_inv (B ^ j), div_eq_mul_inv (B ^ j)]
      calc (B ^ j * (j.factorial : ℂ)⁻¹) *
            (Complex.exp ((A : ℂ) * w) * w ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1)))
          = (B ^ j * (j.factorial : ℂ)⁻¹) *
              (Complex.exp ((A : ℂ) * w) * ((w ^ j)⁻¹ * w ^ (-((ν : ℂ) + 1)))) := by
            rw [hpow]
        _ = Complex.exp ((A : ℂ) * w) * (B ^ j * ((w ^ j * (j.factorial : ℂ))⁻¹)) *
              w ^ (-((ν : ℂ) + 1)) := by
            rw [mul_inv]
            ring
  exact hasSum_integral_of_dominated_convergence bound hF_meas hbound_le hsum_bound
    hint_bound hF_hasSum

/-- Vanishing of the fractional vertical-line Laplace integral when $A \le 0$: for $\nu > 0$,
$A \le 0$, and arbitrary $B \in \mathbb{C}$,
$\int_{\mathbb{R}} \exp(A(1 + iu) + B/(1 + iu))\,(1 + iu)^{-(\nu + 1)}\,du = 0$. -/
theorem integral_cexp_add_div_one_add_mul_I_cpow_of_nonpos {ν A : ℝ}
    (hν : 0 < ν) (hA : A ≤ 0) (B : ℂ) :
    ∫ u : ℝ,
      Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) + B / (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((ν : ℂ) + 1)) = 0 := by
  have hhs := hasSum_integral_cexp_add_div_one_add_mul_I_cpow hν A B
  have hzero : HasSum
      (fun j : ℕ ↦ ∫ u : ℝ,
        (B ^ j / (j.factorial : ℂ)) *
          (Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I)) *
            ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1)))) 0 := by
    refine hasSum_zero.congr_fun fun j ↦ ?_
    rw [integral_const_mul,
      integral_cexp_mul_one_add_mul_I_cpow_neg (s := (j : ℝ) + ν)
        (by linarith [j.cast_nonneg (α := ℝ)]) A,
      ite_eq_right (not_lt.mpr hA), mul_zero]
  exact hhs.unique hzero

/-- Fractional inverse-Laplace vertical-line integral representation of `Real.besselI`:
for $\nu > 0$, $A > 0$, and $B > 0$,
$\int_{\mathbb{R}} \exp(A(1 + iu) + B/(1 + iu))\,(1 + iu)^{-(\nu + 1)}\,du
= 2\pi (A/B)^{\nu / 2} I_\nu(2\sqrt{AB})$. -/
theorem integral_cexp_add_inv_div_one_add_mul_I_cpow {ν A B : ℝ}
    (hν : 0 < ν) (hA : 0 < A) (hB : 0 < B) :
    ∫ u : ℝ,
      Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) + (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((ν : ℂ) + 1)) =
      ((2 * Real.pi * (A / B) ^ (ν / 2) *
        Real.besselI ν (2 * Real.sqrt (A * B)) : ℝ) : ℂ) := by
  have hhs := hasSum_integral_cexp_add_div_one_add_mul_I_cpow hν A (B : ℂ)
  have hbes := (Complex.hasSum_ofReal.mpr (Real.hasSum_besselI ν (2 * Real.sqrt (A * B)))).mul_left
    ((2 * Real.pi * (A / B) ^ (ν / 2) : ℝ) : ℂ)
  have heq :
      (fun j : ℕ ↦ ∫ u : ℝ,
        ((B : ℂ) ^ j / (j.factorial : ℂ)) *
          (Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I)) *
            ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((j : ℝ) + ν : ℝ) : ℂ) + 1)))) =
      fun j : ℕ ↦
        ((2 * Real.pi * (A / B) ^ (ν / 2) : ℝ) : ℂ) *
          ((((2 * Real.sqrt (A * B) / 2) ^ (2 * (j : ℝ) + ν) /
            ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) : ℝ) : ℂ)) := by
    ext j
    rw [integral_const_mul,
      integral_cexp_mul_one_add_mul_I_cpow_neg (s := (j : ℝ) + ν)
        (by linarith [j.cast_nonneg (α := ℝ)]) A,
      ite_eq_left hA]
    have hcast_lhs :
        ((B : ℂ) ^ j / (j.factorial : ℂ)) *
          ((2 * Real.pi * A ^ ((j : ℝ) + ν) / Real.Gamma ((j : ℝ) + ν + 1) : ℝ) : ℂ) =
        (((B ^ j / (j.factorial : ℝ)) *
          (2 * Real.pi * A ^ ((j : ℝ) + ν) / Real.Gamma ((j : ℝ) + ν + 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast_lhs, ← Complex.ofReal_mul]
    congr 1
    have h2 : 2 * Real.sqrt (A * B) / 2 = Real.sqrt (A * B) := by ring
    rw [h2]
    have hpow_sqrt : (Real.sqrt (A * B)) ^ (2 * (j : ℝ) + ν) =
        A ^ ((j : ℝ) + ν / 2) * B ^ ((j : ℝ) + ν / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 * (j : ℝ) + ν) = (j : ℝ) + ν / 2 by ring,
        Real.mul_rpow hA.le hB.le]
    have hpow_AB : (A / B) ^ (ν / 2) * (A ^ ((j : ℝ) + ν / 2) * B ^ ((j : ℝ) + ν / 2)) =
        A ^ ((j : ℝ) + ν) * B ^ j := by
      rw [Real.div_rpow hA.le hB.le]
      have hA_comb : A ^ (ν / 2) * A ^ ((j : ℝ) + ν / 2) = A ^ ((j : ℝ) + ν) := by
        rw [← Real.rpow_add hA]; congr 1; ring
      have hB_comb : B ^ ((j : ℝ) + ν / 2) / B ^ (ν / 2) = B ^ j := by
        rw [← Real.rpow_sub hB, show (j : ℝ) + ν / 2 - ν / 2 = (j : ℝ) by ring,
          Real.rpow_natCast]
      calc A ^ (ν / 2) / B ^ (ν / 2) * (A ^ ((j : ℝ) + ν / 2) * B ^ ((j : ℝ) + ν / 2))
          = (A ^ (ν / 2) * A ^ ((j : ℝ) + ν / 2)) * (B ^ ((j : ℝ) + ν / 2) / B ^ (ν / 2)) := by
            ring
        _ = A ^ ((j : ℝ) + ν) * B ^ j := by rw [hA_comb, hB_comb]
    rw [hpow_sqrt]
    have hrearr :
        2 * Real.pi * (A / B) ^ (ν / 2) *
          (A ^ ((j : ℝ) + ν / 2) * B ^ ((j : ℝ) + ν / 2) /
            ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) =
        2 * Real.pi * ((A / B) ^ (ν / 2) * (A ^ ((j : ℝ) + ν / 2) * B ^ ((j : ℝ) + ν / 2))) /
          ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) := by ring
    rw [hrearr, hpow_AB]
    ring
  rw [heq] at hhs
  exact (hhs.unique hbes).trans (by push_cast; ring)

/-! ### 3. Asymptotic Strict Log-Concavity and Equivalence of the Leading Profile -/

/-- Leading Hardy--Ramanujan--Rademacher modified-Bessel profile
$P_k(x) := 2\pi \left(x - \frac{k}{24}\right)^{-(k/4 + 1/2)}
\left(\frac{k}{24}\right)^{k/4 + 1/2} I_{k/2 + 1}\!\left(4\pi \sqrt{\frac{k}{24}
\left(x - \frac{k}{24}\right)}\right)$ governing $p_k(n)$ for $n > k / 24$. -/
noncomputable def rademacherMainProfile (k : ℕ) (x : ℝ) : ℝ :=
  2 * Real.pi * (x - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
    ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) *
    Real.besselI ((k : ℝ) / 2 + 1) (4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (x - (k : ℝ) / 24)))

/-- Definitional unfolding of `rademacherMainProfile`. -/
theorem rademacherMainProfile_def (k : ℕ) (x : ℝ) :
    rademacherMainProfile k x =
      2 * Real.pi * (x - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
        ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) *
        Real.besselI ((k : ℝ) / 2 + 1)
          (4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (x - (k : ℝ) / 24))) := by rfl

private lemma rademacherMainProfile_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : (k : ℝ) / 24 < x) : 0 < rademacherMainProfile k x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsub : 0 < x - (k : ℝ) / 24 := sub_pos.mpr hx
  have harg : 0 < 4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (x - (k : ℝ) / 24)) := by positivity
  have hI : 0 < Real.besselI ((k : ℝ) / 2 + 1)
      (4 * Real.pi * Real.sqrt ((k : ℝ) / 24 * (x - (k : ℝ) / 24))) :=
    Real.besselI_pos (by linarith) harg
  rw [rademacherMainProfile_def]
  positivity

/-- Asymptotic equivalence of `rademacherMainProfile k n` with the Hardy--Ramanujan--Rademacher
leading term $2 (k / 3)^{(1 + k) / 4} (8 n)^{-(3 + k) / 4} \exp(\pi \sqrt{2 k n / 3})$ as
$n \to \infty$. -/
theorem isEquivalent_rademacherMainProfile {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ rademacherMainProfile k (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) *
          Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (k : ℝ) / 24
  have ha : 0 < a := by dsimp [a]; positivity
  set α : ℝ := 4 * Real.pi * Real.sqrt a
  have hα : 0 < α := by dsimp [α]; positivity
  set ν : ℝ := (k : ℝ) / 2 + 1
  have harg_top : Tendsto (fun n : ℕ ↦ α * Real.sqrt ((n : ℝ) - a)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -a)))).const_mul_atTop
      hα).congr (fun n ↦ by simp [sub_eq_add_neg])
  have hbessel :
      Tendsto (fun n : ℕ ↦
        Real.sqrt (2 * Real.pi * (α * Real.sqrt ((n : ℝ) - a))) *
          Real.exp (-(α * Real.sqrt ((n : ℝ) - a))) *
          Real.besselI ν (α * Real.sqrt ((n : ℝ) - a))) atTop (𝓝 1) :=
    (Real.tendsto_sqrt_mul_exp_neg_mul_besselI ν).comp harg_top
  have hpow_ratio :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) - a) / (n : ℝ)) ^ (-((k : ℝ) + 3) / 4)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) - a) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - a / (n : ℝ)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hnR]
    simpa using hbase.rpow tendsto_const_nhds (Or.inl one_ne_zero)
  have hexp_diff :
      Tendsto (fun n : ℕ ↦
        Real.exp (α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (-a) / (Real.sqrt ((n : ℝ) - a) + Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) - a)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -a)))).congr
            (fun n ↦ by simp [sub_eq_add_neg])
        have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        exact tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) h2
      refine h0.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (a + 1)] with n hn
      have hna : 0 < (n : ℝ) - a := by linarith
      have hn0 : 0 < (n : ℝ) := by linarith
      have hden : Real.sqrt ((n : ℝ) - a) + Real.sqrt (n : ℝ) ≠ 0 := by positivity
      have hsq : Real.sqrt ((n : ℝ) - a) ^ 2 - Real.sqrt (n : ℝ) ^ 2 = -a := by
        rw [Real.sq_sqrt hna.le, Real.sq_sqrt hn0.le]; ring
      field_simp [hden]
      linarith
    have hexp0 : Tendsto (Real.exp ∘ fun n : ℕ ↦ α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)))
        atTop (𝓝 (Real.exp (α * 0))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hsub.const_mul α)
    simpa [Function.comp_def] using hexp0
  have hprod :
      Tendsto (fun n : ℕ ↦
        (Real.sqrt (2 * Real.pi * (α * Real.sqrt ((n : ℝ) - a))) *
          Real.exp (-(α * Real.sqrt ((n : ℝ) - a))) *
          Real.besselI ν (α * Real.sqrt ((n : ℝ) - a))) *
        ((((n : ℝ) - a) / (n : ℝ)) ^ (-((k : ℝ) + 3) / 4)) *
        Real.exp (α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
    simpa using (hbessel.mul hpow_ratio).mul hexp_diff
  refine isEquivalent_of_tendsto_one ?_
  refine hprod.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (a + 1)] with n hn
  have hna : 0 < (n : ℝ) - a := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hz_eq : 4 * Real.pi * Real.sqrt (a * ((n : ℝ) - a)) = α * Real.sqrt ((n : ℝ) - a) := by
    dsimp [α]; rw [Real.sqrt_mul ha.le]; ring
  have hpi_eq : Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3) = α * Real.sqrt (n : ℝ) := by
    dsimp [α, a]
    rw [show 2 * (k : ℝ) * (n : ℝ) / 3 = (16 * (k : ℝ) / 24) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity), show 16 * (k : ℝ) / 24 = 4 ^ 2 * ((k : ℝ) / 24) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have hconst_eq :
      2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) / Real.sqrt (2 * Real.pi * α) =
        2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * 8 ^ (-(3 + (k : ℝ)) / 4) := by
    have h8k : (8 : ℝ) ^ (-(3 + (k : ℝ)) / 4) =
        2 ^ (-3 * (3 + (k : ℝ)) / 4) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have ha_eq : a = (k : ℝ) / 3 * (2 : ℝ) ^ (-3 : ℝ) := by
      dsimp [a]; norm_num; ring
    have h2pi_sqrt : Real.sqrt (2 * Real.pi * α) =
        2 ^ (3 / 2 : ℝ) * Real.pi * a ^ (1 / 4 : ℝ) := by
      have h1 : 2 * Real.pi * α = 2 ^ (3 : ℝ) * Real.pi ^ 2 * a ^ (1 / 2 : ℝ) := by
        dsimp [α]; rw [Real.sqrt_eq_rpow]; ring
      rw [h1, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast Real.pi 2,
        ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul ha.le,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      norm_num
    rw [h2pi_sqrt]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdiv_pi :
        2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) /
          (2 ^ (3 / 2 : ℝ) * Real.pi * a ^ (1 / 4 : ℝ)) =
        2 ^ (-(1 / 2 : ℝ)) * a ^ ((1 + (k : ℝ)) / 4) := by
      have ha_sub : a ^ ((k : ℝ) / 4 + 1 / 2) / a ^ (1 / 4 : ℝ) = a ^ ((1 + (k : ℝ)) / 4) := by
        rw [← Real.rpow_sub ha]; congr 1; ring
      have h2_sub : (2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one 2]
        rw [← Real.rpow_sub two_pos]
        congr 1; norm_num
      calc 2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) /
            (2 ^ (3 / 2 : ℝ) * Real.pi * a ^ (1 / 4 : ℝ))
          = (2 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (Real.pi / Real.pi) *
              (a ^ ((k : ℝ) / 4 + 1 / 2) / a ^ (1 / 4 : ℝ)) := by ring
        _ = 2 ^ (-(1 / 2 : ℝ)) * 1 * a ^ ((1 + (k : ℝ)) / 4) := by
            rw [div_self hpi_ne, h2_sub, ha_sub]
        _ = 2 ^ (-(1 / 2 : ℝ)) * a ^ ((1 + (k : ℝ)) / 4) := by ring
    rw [hdiv_pi, ha_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, h8k]
    have h2_tot : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((-3 : ℝ) * ((1 + (k : ℝ)) / 4)) =
        2 * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) := by
      rw [← Real.rpow_add two_pos,
        show (2 : ℝ) * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]
      congr 1; ring
    calc 2 ^ (-(1 / 2 : ℝ)) * (((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
            (2 : ℝ) ^ ((-3 : ℝ) * ((1 + (k : ℝ)) / 4)))
        = (2 ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((-3 : ℝ) * ((1 + (k : ℝ)) / 4))) *
            ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) := by ring
      _ = 2 * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) := by
          rw [h2_tot]
      _ = 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * (2 : ℝ) ^ (-3 * (3 + (k : ℝ)) / 4) := by
          ring
  have hsqrt_na :
      Real.sqrt (2 * Real.pi * (α * Real.sqrt ((n : ℝ) - a))) =
        Real.sqrt (2 * Real.pi * α) * ((n : ℝ) - a) ^ (1 / 4 : ℝ) := by
    rw [show 2 * Real.pi * (α * Real.sqrt ((n : ℝ) - a)) =
        (2 * Real.pi * α) * Real.sqrt ((n : ℝ) - a) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) - a),
      Real.sqrt_eq_rpow (((n : ℝ) - a) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hna.le]
    congr 1; congr 1; norm_num
  have hexp_ratio :
      Real.exp (-(α * Real.sqrt ((n : ℝ) - a))) *
        Real.exp (α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ))) =
      (Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3)))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg, hpi_eq]
    congr 1; ring
  have hpow_na :
      ((n : ℝ) - a) ^ (1 / 4 : ℝ) * (((n : ℝ) - a) / (n : ℝ)) ^ (-((k : ℝ) + 3) / 4) =
        ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * ((n : ℝ) ^ (-(3 + (k : ℝ)) / 4))⁻¹ := by
    rw [Real.div_rpow hna.le hn0.le, div_eq_mul_inv]
    calc ((n : ℝ) - a) ^ (1 / 4 : ℝ) *
          (((n : ℝ) - a) ^ (-((k : ℝ) + 3) / 4) * ((n : ℝ) ^ (-((k : ℝ) + 3) / 4))⁻¹)
        = (((n : ℝ) - a) ^ (1 / 4 : ℝ) * ((n : ℝ) - a) ^ (-((k : ℝ) + 3) / 4)) *
            ((n : ℝ) ^ (-((k : ℝ) + 3) / 4))⁻¹ := by ring
      _ = ((n : ℝ) - a) ^ ((1 / 4 : ℝ) + -((k : ℝ) + 3) / 4) *
            ((n : ℝ) ^ (-((k : ℝ) + 3) / 4))⁻¹ := by rw [Real.rpow_add hna]
      _ = ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * ((n : ℝ) ^ (-(3 + (k : ℝ)) / 4))⁻¹ := by
          have hexp_l : (1 / 4 : ℝ) + -((k : ℝ) + 3) / 4 = -((k : ℝ) / 4 + 1 / 2) := by ring
          have hexp_r : -((k : ℝ) + 3) / 4 = -(3 + (k : ℝ)) / 4 := by ring
          rw [hexp_l, hexp_r]
  have h8n : (8 * (n : ℝ)) ^ (-(3 + (k : ℝ)) / 4) =
      8 ^ (-(3 + (k : ℝ)) / 4) * (n : ℝ) ^ (-(3 + (k : ℝ)) / 4) :=
    Real.mul_rpow (by norm_num) hn0.le
  dsimp only [Pi.div_apply]
  rw [rademacherMainProfile_def, show (k : ℝ) / 24 = a by rfl, hz_eq, h8n]
  have hC_ne : Real.sqrt (2 * Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden_ne : 2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
      (8 ^ (-(3 + (k : ℝ)) / 4) * (n : ℝ) ^ (-(3 + (k : ℝ)) / 4)) *
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3)) ≠ 0 := by positivity
  calc Real.sqrt (2 * Real.pi * (α * Real.sqrt ((n : ℝ) - a))) *
          Real.exp (-(α * Real.sqrt ((n : ℝ) - a))) *
          Real.besselI ν (α * Real.sqrt ((n : ℝ) - a)) *
          (((n : ℝ) - a) / (n : ℝ)) ^ (-((k : ℝ) + 3) / 4) *
          Real.exp (α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)))
      = (Real.sqrt (2 * Real.pi * α) *
          (((n : ℝ) - a) ^ (1 / 4 : ℝ) * (((n : ℝ) - a) / (n : ℝ)) ^ (-((k : ℝ) + 3) / 4))) *
          (Real.exp (-(α * Real.sqrt ((n : ℝ) - a))) *
            Real.exp (α * (Real.sqrt ((n : ℝ) - a) - Real.sqrt (n : ℝ)))) *
          Real.besselI ν (α * Real.sqrt ((n : ℝ) - a)) := by
          rw [hsqrt_na]; ring
    _ = (Real.sqrt (2 * Real.pi * α) *
          (((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * ((n : ℝ) ^ (-(3 + (k : ℝ)) / 4))⁻¹)) *
          (Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3)))⁻¹ *
          Real.besselI ν (α * Real.sqrt ((n : ℝ) - a)) := by
          rw [hpow_na, hexp_ratio]
    _ = (2 * Real.pi * ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * a ^ ((k : ℝ) / 4 + 1 / 2) *
          Real.besselI ν (α * Real.sqrt ((n : ℝ) - a))) /
          (2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) *
            (8 ^ (-(3 + (k : ℝ)) / 4) * (n : ℝ) ^ (-(3 + (k : ℝ)) / 4)) *
            Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) * (n : ℝ) / 3))) := by
          have hconst_prod :
              2 * Real.pi * a ^ ((k : ℝ) / 4 + 1 / 2) =
                (2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * 8 ^ (-(3 + (k : ℝ)) / 4)) *
                  Real.sqrt (2 * Real.pi * α) := by
            rw [← hconst_eq, div_mul_cancel₀ _ hC_ne]
          have hrhs_rearr :
              2 * Real.pi * ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) * a ^ ((k : ℝ) / 4 + 1 / 2) *
                  Real.besselI ν (α * Real.sqrt ((n : ℝ) - a)) =
                (2 * ((k : ℝ) / 3) ^ ((1 + (k : ℝ)) / 4) * 8 ^ (-(3 + (k : ℝ)) / 4)) *
                  Real.sqrt (2 * Real.pi * α) * ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) *
                  Real.besselI ν (α * Real.sqrt ((n : ℝ) - a)) := by
            linear_combination ((n : ℝ) - a) ^ (-((k : ℝ) / 4 + 1 / 2)) *
              Real.besselI ν (α * Real.sqrt ((n : ℝ) - a)) * hconst_prod
          rw [hrhs_rearr]
          field_simp [hC_ne, (Real.rpow_pos_of_pos hn0 _).ne',
            (Real.exp_pos _).ne',
            (Real.rpow_pos_of_pos (by positivity : 0 < (k : ℝ) / 3) _).ne',
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) _).ne']

private lemma besselIRatio_gt_one_sub {ν z : ℝ} (hν : 1 / 2 ≤ ν) (hz : ν + 1 / 2 < z) :
    1 - (ν + 1 / 2) / z < Real.besselIRatio ν z := by
  have hz_pos : 0 < z := lt_trans (by linarith) hz
  have hμ : 0 ≤ ν - 1 / 2 := by linarith
  have hseg := Real.besselI_div_besselI_lt_div_add_sqrt hμ hz_pos
  rw [show ν - 1 / 2 + 1 / 2 = ν by ring, show ν - 1 / 2 - 1 / 2 = ν - 1 by ring] at hseg
  have hrec := Real.besselI_sub_besselI ν hz_pos.ne'
  have hIν : 0 < Real.besselI ν z := Real.besselI_pos (by linarith) hz_pos
  have hIνm : 0 < Real.besselI (ν - 1) z := Real.besselI_pos (by linarith) hz_pos
  have hdiv_rec :
      Real.besselI (ν - 1) z / Real.besselI ν z - Real.besselIRatio ν z = 2 * ν / z := by
    rw [Real.besselIRatio_eq_div ν hz_pos]
    field_simp [hIν.ne', hz_pos.ne']
    have hmul :
        (Real.besselI (ν - 1) z - Real.besselI (ν + 1) z) * z = 2 * ν * Real.besselI ν z := by
      rw [hrec]
      field_simp [hz_pos.ne']
    linarith
  have hinv_gt : (ν - 1 / 2 + Real.sqrt ((ν - 1 / 2) ^ 2 + z ^ 2)) / z <
      Real.besselI (ν - 1) z / Real.besselI ν z := by
    have hpos_rhs : 0 < Real.besselI ν z / Real.besselI (ν - 1) z := div_pos hIν hIνm
    have hinv := (one_div_lt_one_div (div_pos hz_pos (by positivity)) hpos_rhs).mpr hseg
    simpa [one_div_div] using hinv
  have hsqrt_ge : z ≤ Real.sqrt ((ν - 1 / 2) ^ 2 + z ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (ν - 1 / 2)])
  have hlin : 1 - (ν + 1 / 2) / z ≤
      (ν - 1 / 2 + Real.sqrt ((ν - 1 / 2) ^ 2 + z ^ 2)) / z - 2 * ν / z := by
    rw [← sub_div, le_div_iff₀ hz_pos]
    have h1 : (1 - (ν + 1 / 2) / z) * z = z - (ν + 1 / 2) := by
      field_simp [hz_pos.ne']
    rw [h1]
    linarith
  linarith

private lemma log_rademacherMainProfile_second_deriv_bound {k : ℕ} (hk : 1 ≤ k) :
    let a : ℝ := (k : ℝ) / 24
    let α : ℝ := 4 * Real.pi * Real.sqrt a
    let ν : ℝ := (k : ℝ) / 2 + 1
    let p : ℝ := (k : ℝ) / 4 + 1 / 2
    let zFun : ℝ → ℝ := fun y ↦ α * Real.sqrt (y - a)
    let L' : ℝ → ℝ := fun y ↦
      -p / (y - a) +
        α / (2 * Real.sqrt (y - a)) * (Real.besselIRatio ν (zFun y) + ν / zFun y)
    let L'' : ℝ → ℝ := fun y ↦
      p / (y - a) ^ 2 -
        α / (4 * (y - a) * Real.sqrt (y - a)) * (Real.besselIRatio ν (zFun y) + ν / zFun y) +
        (α / (2 * Real.sqrt (y - a))) ^ 2 *
          (1 - (2 * ν + 1) / zFun y * Real.besselIRatio ν (zFun y) -
            Real.besselIRatio ν (zFun y) ^ 2 - ν / zFun y ^ 2)
    ∃ Y₀ : ℝ, 2 * a + 1 ≤ Y₀ ∧
      (∀ y : ℝ, a < y → HasDerivAt (fun w ↦ Real.log (rademacherMainProfile k w)) (L' y) y) ∧
      (∀ y : ℝ, a < y → HasDerivAt L' (L'' y) y) ∧
      (∀ y : ℝ, Y₀ ≤ y → L'' y ≤ -(α / 16) * y ^ (-(3 : ℝ) / 2)) := by
  intro a α ν p zFun L' L''
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hL_deriv : ∀ y : ℝ, a < y →
      HasDerivAt (fun w ↦ Real.log (rademacherMainProfile k w)) (L' y) y := by
    intro y hy
    have hya : 0 < y - a := sub_pos.mpr hy
    have hz_pos : 0 < zFun y := mul_pos hα (Real.sqrt_pos.mpr hya)
    have hP_pos : 0 < rademacherMainProfile k y := rademacherMainProfile_pos hk hy
    have h1 : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * (w - a) ^ (-p) * a ^ p)
        (2 * Real.pi * (-p * (y - a) ^ (-p - 1)) * a ^ p) y := by
      have hd := ((hasDerivAt_id' y).sub_const a).rpow_const (p := -p) (Or.inl hya.ne')
      exact ((hd.const_mul (2 * Real.pi)).mul_const (a ^ p)).congr_deriv (by ring)
    have hz_deriv : HasDerivAt zFun (α / (2 * Real.sqrt (y - a))) y := by
      have hsq : HasDerivAt (fun w : ℝ ↦ Real.sqrt (w - a)) (1 / (2 * Real.sqrt (y - a))) y := by
        simpa using ((hasDerivAt_id' y).sub_const a).sqrt hya.ne'
      exact (hsq.const_mul α).congr_deriv (by ring)
    have hI_deriv : HasDerivAt (fun w : ℝ ↦ Real.besselI ν (zFun w))
        ((Real.besselI (ν + 1) (zFun y) + ν / zFun y * Real.besselI ν (zFun y)) *
          (α / (2 * Real.sqrt (y - a)))) y :=
      (Real.hasDerivAt_besselI ν hz_pos.ne').comp y hz_deriv
    have hP_eq : rademacherMainProfile k = fun w ↦
        (2 * Real.pi * (w - a) ^ (-p) * a ^ p) * Real.besselI ν (zFun w) := by
      ext w
      rw [rademacherMainProfile_def]
      dsimp only [zFun, α, a, ν, p]
      rw [Real.sqrt_mul (by positivity), ← mul_assoc]
    have hP_deriv : HasDerivAt (rademacherMainProfile k)
        ((2 * Real.pi * (-p * (y - a) ^ (-p - 1)) * a ^ p) * Real.besselI ν (zFun y) +
          (2 * Real.pi * (y - a) ^ (-p) * a ^ p) *
            ((Real.besselI (ν + 1) (zFun y) + ν / zFun y * Real.besselI ν (zFun y)) *
              (α / (2 * Real.sqrt (y - a))))) y := by
      rw [hP_eq]
      exact h1.mul hI_deriv
    have hlog := hP_deriv.log hP_pos.ne'
    refine hlog.congr_deriv ?_
    have hPy : rademacherMainProfile k y =
        (2 * Real.pi * (y - a) ^ (-p) * a ^ p) * Real.besselI ν (zFun y) := by
      rw [hP_eq]
    have hI_ne : Real.besselI ν (zFun y) ≠ 0 := (Real.besselI_pos (by linarith) hz_pos).ne'
    have hpre_ne : 2 * Real.pi * (y - a) ^ (-p) * a ^ p ≠ 0 := by positivity
    have hpow_sub : (y - a) ^ (-p - 1) = (y - a) ^ (-p) / (y - a) := by
      rw [show -p - 1 = -p + (-1) by ring, Real.rpow_add hya, Real.rpow_neg_one, div_eq_mul_inv]
    have hrat : Real.besselI (ν + 1) (zFun y) / Real.besselI ν (zFun y) =
        Real.besselIRatio ν (zFun y) :=
      (Real.besselIRatio_eq_div ν hz_pos).symm
    rw [hPy, hpow_sub]
    calc ((2 * Real.pi * (-p * ((y - a) ^ (-p) / (y - a))) * a ^ p) * Real.besselI ν (zFun y) +
            (2 * Real.pi * (y - a) ^ (-p) * a ^ p) *
              ((Real.besselI (ν + 1) (zFun y) + ν / zFun y * Real.besselI ν (zFun y)) *
                (α / (2 * Real.sqrt (y - a))))) /
          ((2 * Real.pi * (y - a) ^ (-p) * a ^ p) * Real.besselI ν (zFun y))
        = -p / (y - a) +
            α / (2 * Real.sqrt (y - a)) *
              (Real.besselI (ν + 1) (zFun y) / Real.besselI ν (zFun y) + ν / zFun y) := by
          field_simp [hpre_ne, hI_ne, hya.ne', hz_pos.ne']
      _ = L' y := by rw [hrat]
  have hL'_deriv : ∀ y : ℝ, a < y → HasDerivAt L' (L'' y) y := by
    intro y hy
    have hya : 0 < y - a := sub_pos.mpr hy
    have hz_pos : 0 < zFun y := mul_pos hα (Real.sqrt_pos.mpr hya)
    have hsq_pos : 0 < Real.sqrt (y - a) := Real.sqrt_pos.mpr hya
    have hz_deriv : HasDerivAt zFun (α / (2 * Real.sqrt (y - a))) y := by
      have hsq : HasDerivAt (fun w : ℝ ↦ Real.sqrt (w - a)) (1 / (2 * Real.sqrt (y - a))) y := by
        simpa using ((hasDerivAt_id' y).sub_const a).sqrt hya.ne'
      exact (hsq.const_mul α).congr_deriv (by ring)
    have h1 : HasDerivAt (fun w : ℝ ↦ -p / (w - a)) (p / (y - a) ^ 2) y := by
      have hd := (hasDerivAt_const y (-p)).div ((hasDerivAt_id' y).sub_const a) hya.ne'
      exact hd.congr_deriv (by ring)
    have hfac_deriv : HasDerivAt (fun w : ℝ ↦ α / (2 * Real.sqrt (w - a)))
        (-α / (4 * (y - a) * Real.sqrt (y - a))) y := by
      have hden : HasDerivAt (fun w : ℝ ↦ 2 * Real.sqrt (w - a))
          (2 * (1 / (2 * Real.sqrt (y - a)))) y := by
        simpa using (((hasDerivAt_id' y).sub_const a).sqrt hya.ne').const_mul 2
      have hd := (hasDerivAt_const y α).div hden (by positivity)
      refine hd.congr_deriv ?_
      have hsq2 : Real.sqrt (y - a) ^ 2 = y - a := Real.sq_sqrt hya.le
      field_simp [hya.ne', hsq_pos.ne']
      rw [hsq2]
      ring
    have hrat_deriv : HasDerivAt (fun w : ℝ ↦ Real.besselIRatio ν (zFun w) + ν / zFun w)
        ((1 - (2 * ν + 1) / zFun y * Real.besselIRatio ν (zFun y) -
            Real.besselIRatio ν (zFun y) ^ 2 - ν / zFun y ^ 2) *
          (α / (2 * Real.sqrt (y - a)))) y := by
      have hr := (Real.hasDerivAt_besselIRatio (by linarith : -1 < ν) hz_pos.ne').comp y hz_deriv
      have hn := ((hasDerivAt_const y ν).div hz_deriv hz_pos.ne').congr_deriv
        (by
          have h1' : -ν * (α / (2 * Real.sqrt (y - a))) / zFun y ^ 2 =
              -(ν / zFun y ^ 2) * (α / (2 * Real.sqrt (y - a))) := by ring
          simpa using h1')
      exact (hr.add hn).congr_deriv (by ring)
    have hprod := hfac_deriv.mul hrat_deriv
    refine (h1.add hprod).congr_deriv ?_
    dsimp only [L'']
    ring
  set B : ℝ := p + (ν + 1 / 2) ^ 2 / 4
  have hB : 0 < B := by dsimp [B]; positivity
  set Y₀ : ℝ := max (2 * a + 1) (max ((2 * ν + 1) ^ 2 / α ^ 2 + a) ((16 * B / α) ^ 2 + a))
  have hY₀_2a : 2 * a + 1 ≤ Y₀ := le_max_left _ _
  have hY₀_z : (2 * ν + 1) ^ 2 / α ^ 2 + a ≤ Y₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hY₀_B : (16 * B / α) ^ 2 + a ≤ Y₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Y₀, hY₀_2a, hL_deriv, hL'_deriv, fun y hy ↦ ?_⟩
  have hya : 0 < y - a := by linarith [hY₀_2a]
  have hy_pos : 0 < y := by linarith [hY₀_2a]
  have hsq_pos : 0 < Real.sqrt (y - a) := Real.sqrt_pos.mpr hya
  have hz_ge : 2 * ν + 1 ≤ zFun y := by
    dsimp [zFun]
    rw [← div_le_iff₀' hα]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]
    linarith
  have hz_gt : ν + 1 / 2 < zFun y := by linarith
  have hz_pos : 0 < zFun y := lt_trans (by linarith) hz_gt
  have hA_gt : 1 - (ν + 1 / 2) / zFun y < Real.besselIRatio ν (zFun y) :=
    besselIRatio_gt_one_sub (by dsimp [ν]; linarith) hz_gt
  have hdiv_half : (ν + 1 / 2) / zFun y ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hz_pos two_pos]; linarith
  have hA_half : 1 / 2 ≤ Real.besselIRatio ν (zFun y) := by linarith
  have hA_nn : 0 ≤ Real.besselIRatio ν (zFun y) :=
    Real.besselIRatio_nonneg (by linarith) hz_pos.le
  have hric_ub :
      1 - (2 * ν + 1) / zFun y * Real.besselIRatio ν (zFun y) -
          Real.besselIRatio ν (zFun y) ^ 2 ≤
        (ν + 1 / 2) ^ 2 / zFun y ^ 2 := by
    set t₀ : ℝ := 1 - (ν + 1 / 2) / zFun y
    have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; linarith
    have ht₀_lt : t₀ < Real.besselIRatio ν (zFun y) := hA_gt
    have hsq_lt : t₀ ^ 2 < Real.besselIRatio ν (zFun y) ^ 2 :=
      (sq_lt_sq₀ ht₀_nn hA_nn).mpr ht₀_lt
    have hmul_lt : (2 * ν + 1) / zFun y * t₀ <
        (2 * ν + 1) / zFun y * Real.besselIRatio ν (zFun y) :=
      mul_lt_mul_of_pos_left ht₀_lt (div_pos (by linarith) hz_pos)
    have hident : 1 - (2 * ν + 1) / zFun y * t₀ - t₀ ^ 2 = (ν + 1 / 2) ^ 2 / zFun y ^ 2 := by
      dsimp [t₀]
      field_simp [hz_pos.ne']
      ring
    linarith
  have hz_sq : zFun y ^ 2 = α ^ 2 * (y - a) := by
    dsimp [zFun]; rw [mul_pow, Real.sq_sqrt hya.le]
  have hT3 :
      (α / (2 * Real.sqrt (y - a))) ^ 2 *
        (1 - (2 * ν + 1) / zFun y * Real.besselIRatio ν (zFun y) -
          Real.besselIRatio ν (zFun y) ^ 2 - ν / zFun y ^ 2) ≤
        (ν + 1 / 2) ^ 2 / (4 * (y - a) ^ 2) := by
    have hsub1 :
        1 - (2 * ν + 1) / zFun y * Real.besselIRatio ν (zFun y) -
            Real.besselIRatio ν (zFun y) ^ 2 - ν / zFun y ^ 2 ≤
          (ν + 1 / 2) ^ 2 / zFun y ^ 2 := by
      linarith [show 0 ≤ ν / zFun y ^ 2 by positivity]
    have hmul := mul_le_mul_of_nonneg_left hsub1 (sq_nonneg (α / (2 * Real.sqrt (y - a))))
    have hsimp : (α / (2 * Real.sqrt (y - a))) ^ 2 * ((ν + 1 / 2) ^ 2 / zFun y ^ 2) =
        (ν + 1 / 2) ^ 2 / (4 * (y - a) ^ 2) := by
      rw [div_pow, mul_pow, hz_sq]
      have hsq_eq : Real.sqrt (y - a) ^ 2 = y - a := Real.sq_sqrt hya.le
      field_simp [hα.ne', hya.ne']
      rw [hsq_eq]
      ring
    exact hmul.trans_eq hsimp
  have hT2 :
      -(α / (4 * (y - a) * Real.sqrt (y - a)) *
          (Real.besselIRatio ν (zFun y) + ν / zFun y)) ≤
        -(α / (8 * (y - a) * Real.sqrt (y - a))) := by
    have hsum_ge : 1 / 2 ≤ Real.besselIRatio ν (zFun y) + ν / zFun y := by
      linarith [show 0 ≤ ν / zFun y by positivity]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge
      (show 0 ≤ α / (4 * (y - a) * Real.sqrt (y - a)) by positivity)
    have hhalf_eq : α / (4 * (y - a) * Real.sqrt (y - a)) * (1 / 2) =
        α / (8 * (y - a) * Real.sqrt (y - a)) := by
      field_simp [hya.ne', hsq_pos.ne']; ring
    linarith
  have hL''_step : L'' y ≤
      B / (y - a) ^ 2 - α / (8 * (y - a) * Real.sqrt (y - a)) := by
    dsimp only [L'', B]
    have hsum_eq : p / (y - a) ^ 2 + (ν + 1 / 2) ^ 2 / (4 * (y - a) ^ 2) =
        (p + (ν + 1 / 2) ^ 2 / 4) / (y - a) ^ 2 := by
      field_simp [hya.ne']
    linarith
  have hB_le : B / (y - a) ^ 2 ≤ α / (16 * (y - a) * Real.sqrt (y - a)) := by
    have hsq_ge : 16 * B / α ≤ Real.sqrt (y - a) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have h1 : 16 * B * (y - a) * Real.sqrt (y - a) ≤ α * (y - a) ^ 2 := by
      have h2 : 16 * B ≤ α * Real.sqrt (y - a) := (div_le_iff₀' hα).mp hsq_ge
      calc 16 * B * (y - a) * Real.sqrt (y - a)
          = (16 * B) * ((y - a) * Real.sqrt (y - a)) := by ring
        _ ≤ (α * Real.sqrt (y - a)) * ((y - a) * Real.sqrt (y - a)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = α * (y - a) * (Real.sqrt (y - a) ^ 2) := by ring
        _ = α * (y - a) ^ 2 := by rw [Real.sq_sqrt hya.le]; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hya_le_y : (y - a) * Real.sqrt (y - a) ≤ y * Real.sqrt y := by
    have h1 : y - a ≤ y := by linarith
    have h2 : Real.sqrt (y - a) ≤ Real.sqrt y := Real.sqrt_le_sqrt h1
    exact mul_le_mul h1 h2 hsq_pos.le hy_pos.le
  have hy_rpow : y ^ (-(3 : ℝ) / 2) = (y * Real.sqrt y)⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring, Real.rpow_neg hy_pos.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have htail : -(α / (16 * (y - a) * Real.sqrt (y - a))) ≤ -(α / 16) * y ^ (-(3 : ℝ) / 2) := by
    rw [hy_rpow, neg_mul, neg_le_neg_iff]
    calc α / 16 * (y * Real.sqrt y)⁻¹
        = α / (16 * (y * Real.sqrt y)) := by ring
      _ ≤ α / (16 * ((y - a) * Real.sqrt (y - a))) :=
          div_le_div_of_nonneg_left hα.le (by positivity) (by nlinarith [hya_le_y])
      _ = α / (16 * (y - a) * Real.sqrt (y - a)) := by ring
  have hsub_step : B / (y - a) ^ 2 - α / (8 * (y - a) * Real.sqrt (y - a)) ≤
      -(α / (16 * (y - a) * Real.sqrt (y - a))) := by
    have hhalf_16 : α / (8 * (y - a) * Real.sqrt (y - a)) -
        α / (16 * (y - a) * Real.sqrt (y - a)) =
        α / (16 * (y - a) * Real.sqrt (y - a)) := by
      field_simp [hya.ne', hsq_pos.ne']; ring
    linarith
  linarith

/-- For every integer $k \ge 1$, the leading profile `rademacherMainProfile k` is positive and
eventually strictly log-concave with quantitative second-difference decay $O(x^{-3/2})$:
there exist $X_0 > 2$ and $c_0 > 0$ such that for all $x \ge X_0$,
$\log P_k(x - 1) + \log P_k(x + 1) - 2 \log P_k(x) \le -c_0 x^{-3/2}$. -/
theorem exists_log_rademacherMainProfile_second_diff_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ X₀ > (2 : ℝ), ∃ c₀ > (0 : ℝ), ∀ x : ℝ, X₀ ≤ x →
      0 < rademacherMainProfile k (x - 1) ∧
      0 < rademacherMainProfile k x ∧
      0 < rademacherMainProfile k (x + 1) ∧
      Real.log (rademacherMainProfile k (x - 1)) + Real.log (rademacherMainProfile k (x + 1)) -
        2 * Real.log (rademacherMainProfile k x) ≤ -c₀ * x ^ (-(3 : ℝ) / 2) := by
  set a : ℝ := (k : ℝ) / 24
  set α : ℝ := 4 * Real.pi * Real.sqrt a
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨Y₀, hY₀_2a, hL_deriv, hL'_deriv, hL''_le⟩ :=
    log_rademacherMainProfile_second_deriv_bound hk
  set L : ℝ → ℝ := fun y ↦ Real.log (rademacherMainProfile k y)
  set X₀ : ℝ := max 3 (Y₀ + 1)
  have hX₀_gt2 : 2 < X₀ := by linarith [le_max_left (3 : ℝ) (Y₀ + 1)]
  have hX₀_Y₀ : Y₀ + 1 ≤ X₀ := le_max_right _ _
  set c₀ : ℝ := (α / 16) * (2 : ℝ) ^ (-(3 : ℝ) / 2)
  refine ⟨X₀, hX₀_gt2, c₀, by positivity, fun x hx ↦ ?_⟩
  have hx1_Y₀ : Y₀ ≤ x - 1 := by linarith
  have hx_a : a < x - 1 := by
    have hY₀_a : 2 * ((k : ℝ) / 24) + 1 ≤ Y₀ := hY₀_2a
    have h2a_gt : a < 2 * ((k : ℝ) / 24) + 1 := by dsimp [a]; linarith
    linarith
  have hx_pos : 0 < x := by linarith
  refine ⟨rademacherMainProfile_pos hk hx_a, rademacherMainProfile_pos hk (by linarith),
    rademacherMainProfile_pos hk (by linarith), ?_⟩
  let zFun : ℝ → ℝ := fun y ↦ α * Real.sqrt (y - a)
  let L' : ℝ → ℝ := fun y ↦
    -((k : ℝ) / 4 + 1 / 2) / (y - a) +
      α / (2 * Real.sqrt (y - a)) *
        (Real.besselIRatio ((k : ℝ) / 2 + 1) (zFun y) + ((k : ℝ) / 2 + 1) / zFun y)
  let L'' : ℝ → ℝ := fun y ↦
    ((k : ℝ) / 4 + 1 / 2) / (y - a) ^ 2 -
      α / (4 * (y - a) * Real.sqrt (y - a)) *
        (Real.besselIRatio ((k : ℝ) / 2 + 1) (zFun y) + ((k : ℝ) / 2 + 1) / zFun y) +
      (α / (2 * Real.sqrt (y - a))) ^ 2 *
        (1 - (2 * ((k : ℝ) / 2 + 1) + 1) / zFun y *
            Real.besselIRatio ((k : ℝ) / 2 + 1) (zFun y) -
          Real.besselIRatio ((k : ℝ) / 2 + 1) (zFun y) ^ 2 - ((k : ℝ) / 2 + 1) / zFun y ^ 2)
  let g : ℝ → ℝ := fun t ↦ L (x + t) + L (x - t) - 2 * L x
  let g' : ℝ → ℝ := fun t ↦ L' (x + t) - L' (x - t)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hplus : HasDerivAt (fun s : ℝ ↦ L (x + s)) (L' (x + t)) t := by
      have hadd : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add x
      have hd := (hL_deriv (x + t) (by linarith [ht.1])).comp t hadd
      exact hd.congr_deriv (by dsimp [L', zFun, a, α]; ring)
    have hminus : HasDerivAt (fun s : ℝ ↦ L (x - s)) (-L' (x - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub x
      have hd := (hL_deriv (x - t) (by linarith [ht.2])).comp t hsub
      exact hd.congr_deriv (by dsimp [L', zFun, a, α]; ring)
    exact ((hplus.add hminus).sub_const (2 * L x)).congr_deriv (by dsimp [g']; ring)
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
    fun t _ ↦ by simpa using hasDerivAt_pow 2 t
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g'
    (by norm_num : (0 : ℝ) < 1)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
    (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
    (continuousOn_id.pow 2)
    (fun t ht ↦ hh_deriv t (Ioo_subset_Icc_self ht))
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt1 : c < 1 := hc_mem.2
  have hL'_cont : ContinuousOn L' (Icc (x - c) (x + c)) := fun y hy ↦
    (hL'_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope L' L''
    (by linarith : x - c < x + c) hL'_cont
    (fun y hy ↦ hL'_deriv y (by linarith [hy.1]))
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [add_zero, sub_zero]
    ring
  have hg1 : g 1 = L (x + 1) + L (x - 1) - 2 * L x := by dsimp [g]
  simp only [sq, one_mul, mul_zero, sub_zero, hg0] at hc_eq
  have hg1_eq : L (x - 1) + L (x + 1) - 2 * L x = L'' η := by
    have hL'c : L' (x + c) - L' (x - c) = 2 * c * L'' η := by
      rw [hη_eq]
      have hne : (x + c) - (x - c) ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hg_eq : 2 * c * g 1 = g' c := by linarith
    dsimp [g'] at hg_eq
    rw [hL'c] at hg_eq
    have h2c : 2 * c ≠ 0 := by linarith
    have hg1_val : g 1 = L'' η := mul_left_cancel₀ h2c (by linarith)
    linarith [hg1]
  have hη_ge : Y₀ ≤ η := by linarith [hη_mem.1]
  have hη_le : η ≤ 2 * x := by linarith [hη_mem.2, show (1 : ℝ) ≤ x by linarith]
  have hη_pos : 0 < η := by linarith [hY₀_2a]
  have hη_rpow : (2 * x) ^ (-(3 : ℝ) / 2) ≤ η ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hη_pos hη_le (by norm_num)
  have h2x_rpow : (2 * x) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 2) * x ^ (-(3 : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) hx_pos.le
  have hbound := hL''_le η hη_ge
  rw [hg1_eq]
  calc L'' η ≤ -(α / 16) * η ^ (-(3 : ℝ) / 2) := hbound
    _ ≤ -(α / 16) * (2 * x) ^ (-(3 : ℝ) / 2) := by
        nlinarith [hα]
    _ = -c₀ * x ^ (-(3 : ℝ) / 2) := by rw [h2x_rpow]; dsimp [c₀]; ring

end Papers.arxiv_2304_06316

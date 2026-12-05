module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.Energy
public import Papers.arxiv_2301_07611.FiniteDiff
public import Papers.arxiv_2301_07611.SmoothingMollifier
public import Papers.arxiv_2301_07611.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularized Variational Energy and Weak Formulation for $PV_e$-and-$M$ Inversion

Formalizes the mollified quadratic potential $f_\varepsilon$, the regularized variational energy
$E_\varepsilon$, its convexity, coercivity, weak lower semi-continuity, differentiability,
well-posedness, and Heaviside decomposition (`thm:regularised_PV_and_M_inv`, lines 1441–1480 of
`JMFM_resubmission.tex`, `arXiv:2301.07611v2`), incorporating the
repairs from Formalization Note #4.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Mollified Quadratic Cutoff $f_0$ and $f_\varepsilon$ -/

/-- Quadratic negative-part potential $f_0(s) := \frac{1}{2} \min(s, 0)^2$. -/
def f0 (s : ℝ) : ℝ := (1 / 2 : ℝ) * min0 s ^ 2

/-- Definitional unfolding of `f0`. -/
theorem f0_def : f0 = fun s : ℝ ↦ (1 / 2 : ℝ) * min0 s ^ 2 := by rfl

/-- Pointwise evaluation of `f0`. -/
@[simp] theorem f0_apply (s : ℝ) : f0 s = (1 / 2 : ℝ) * min0 s ^ 2 := by rfl

/-- `f0` is continuously differentiable on $\mathbb{R}$ with derivative `min0`. -/
theorem hasDerivAt_f0 (s : ℝ) : HasDerivAt f0 (min0 s) s := by
  rw [f0_def]
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * min0 y ^ 2) ((1 / 2 : ℝ) * (2 * min0 s)) s :=
    (hasDerivAt_min0_sq s).const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) * (2 * min0 s) = min0 s by ring] at hd

/-- Mollified quadratic potential $f_\varepsilon := f_0 * \varphi_\varepsilon$. -/
def fEps (φ : ℝ → ℝ) (ε x : ℝ) : ℝ := ∫ y : ℝ, f0 (x - y) * mollifierScale φ ε y

/-- Definitional unfolding of `fEps`. -/
theorem fEps_def (φ : ℝ → ℝ) (ε : ℝ) :
    fEps φ ε = fun x : ℝ ↦ ∫ y : ℝ, f0 (x - y) * mollifierScale φ ε y := by rfl

/-- Pointwise evaluation of `fEps`. -/
@[simp] theorem fEps_apply (φ : ℝ → ℝ) (ε x : ℝ) :
    fEps φ ε x = ∫ y : ℝ, f0 (x - y) * mollifierScale φ ε y := by rfl

private lemma continuous_mollifierScale_smooth {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) (ε : ℝ) :
    Continuous (mollifierScale φ ε) := by
  rw [mollifierScale_def]
  exact continuous_const.mul (hφ.continuous.comp (continuous_id.div_const ε))

private lemma mollifierScale_nonneg_smooth {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (y : ℝ) : 0 ≤ mollifierScale φ ε y :=
  mollifierScale_apply φ ε y ▸
    mul_nonneg (inv_nonneg.2 hε.le) (((isStandardMollifier_iff φ).1 hφ).2.1 _)

private lemma abs_le_of_mem_support_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : mollifierScale φ ε y ≠ 0) : |y| ≤ ε := by
  rw [mollifierScale_apply, mul_ne_zero_iff] at hy
  have hmem := ((isStandardMollifier_iff φ).1 hφ).2.2.1 (Function.mem_support.2 hy.2)
  exact abs_le.2 ⟨by linarith [(lt_div_iff₀ hε).1 hmem.1],
    by linarith [(div_lt_iff₀ hε).1 hmem.2]⟩

private lemma abs_min0_le_sm (s : ℝ) : |min0 s| ≤ |s| := by
  rw [min0_apply]; rcases le_total s 0 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, abs_zero]; exact abs_nonneg s

/-- Integrability of $y \mapsto f_0(x - y) \varphi_\varepsilon(y)$ on $\mathbb{R}$. -/
theorem integrable_f0_sub_mul_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y : ℝ ↦ f0 (x - y) * mollifierScale φ ε y) :=
  integrable_comp_sub_mul_mollifierScale hφ
    (continuous_const.mul (lipschitzWith_min0.continuous.pow 2)) hε x

/-- Nonnegativity $0 \le f_\varepsilon(x)$. -/
theorem fEps_nonneg {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ fEps φ ε x := by
  refine integral_nonneg fun y ↦
    mul_nonneg (by rw [f0_apply]; positivity) (mollifierScale_nonneg_smooth hφ hε y)

/-- Derivative of $f_\varepsilon$: $f_\varepsilon'(x) = \min_\varepsilon(x)$. -/
theorem hasDerivAt_fEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fEps φ ε) (minEps φ ε x) x := by
  let F : ℝ → ℝ → ℝ := fun u y ↦ f0 (u - y) * mollifierScale φ ε y
  let F' : ℝ → ℝ → ℝ := fun u y ↦ min0 (u - y) * mollifierScale φ ε y
  let bound : ℝ → ℝ := fun y ↦ (|x| + 1 + |y|) * mollifierScale φ ε y
  have hF_meas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F u) volume :=
    Eventually.of_forall fun u ↦ (integrable_f0_sub_mul_mollifierScale hφ hε u).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := integrable_f0_sub_mul_mollifierScale hφ hε x
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (integrable_min0_sub_mul_mollifierScale hφ hε x).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    ((continuous_const.add continuous_abs).mul
      (continuous_mollifierScale_smooth hφ ε)).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScale hφ hε).mul_left
  have hbound_ae : ∀ᵐ y : ℝ, ∀ u ∈ Metric.ball x 1, ‖F' u y‖ ≤ bound y :=
    Eventually.of_forall fun y u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hu_le : |u| ≤ |x| + 1 := by
        calc |u| = |(u - x) + x| := by ring_nf
          _ ≤ |u - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := by linarith [hu]
          _ = |x| + 1 := by ring
      have hmin_le : |min0 (u - y)| ≤ |x| + 1 + |y| := by
        calc |min0 (u - y)| ≤ |u - y| := abs_min0_le_sm _
          _ ≤ |u| + |y| := abs_sub u y
          _ ≤ |x| + 1 + |y| := by linarith
      have hm_nn := mollifierScale_nonneg_smooth hφ hε y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm_nn]
      exact mul_le_mul_of_nonneg_right hmin_le hm_nn
  have hderiv_ae : ∀ᵐ y : ℝ, ∀ u ∈ Metric.ball x 1, HasDerivAt (fun s ↦ F s y) (F' u y) u :=
    Eventually.of_forall fun y u _ ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - y) 1 u := by
        simpa using (hasDerivAt_id u).sub_const y
      have hc := ((hasDerivAt_f0 (u - y)).comp u hsub).mul_const (mollifierScale φ ε y)
      simpa only [F, F', Function.comp_def, mul_one] using hc
  simpa only [fEps_def, F, F', minEps_apply] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      hF_meas hF_int hF'_meas hbound_ae hbound_int hderiv_ae).2

/-- Pointwise derivative `deriv (fEps φ ε) x = minEps φ ε x`. -/
theorem deriv_fEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (fEps φ ε) x = minEps φ ε x :=
  (hasDerivAt_fEps hφ hε x).deriv

/-- Smoothness $f_\varepsilon \in C^\infty(\mathbb{R})$. -/
theorem contDiff_fEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fEps φ ε) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_fEps hφ hε x).differentiableAt, ?_⟩
  rw [show deriv (fEps φ ε) = minEps φ ε from funext (deriv_fEps hφ hε)]
  exact contDiff_minEps hφ hε

/-! ### 2. Regularized Energy Density, Functional, and Weak Formulation -/

/-- Regularized energy density
$e_\varepsilon(r, u) := \frac{1}{2}|u|^2 - \frac{1}{2} f_\varepsilon(r - u_3)$. -/
def regEnergyDensity (φ : ℝ → ℝ) (ε r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * fEps φ ε (r - u 2)

/-- Definitional unfolding of `regEnergyDensity`. -/
theorem regEnergyDensity_def (φ : ℝ → ℝ) (ε r : ℝ) :
    regEnergyDensity φ ε r = fun u : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * fEps φ ε (r - u 2) := by rfl

/-- Pointwise evaluation of `regEnergyDensity`. -/
@[simp] theorem regEnergyDensity_apply (φ : ℝ → ℝ) (ε r : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    regEnergyDensity φ ε r u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * fEps φ ε (r - u 2) := by rfl

/-- Regularized variational energy
$E_\varepsilon(p) := \int_{\mathbb{T}^3} \left(\frac{1}{2}|\nabla p|^2 -
\frac{1}{2}f_\varepsilon(M - \partial_3 p)\right) + \langle PV_e, p \rangle$. -/
def regEnergy (φ : ℝ → ℝ) (ε : ℝ) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) : ℝ :=
  (∫ x : T3, regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) ∂torusMeasure) + PV_e p

/-- Definitional unfolding of `regEnergy`. -/
theorem regEnergy_def (φ : ℝ → ℝ) (ε : ℝ) (M : L2Torus) (PV_e : HMinus1) :
    regEnergy φ ε M PV_e = fun p : ZeroMeanH1Dot ↦
      (∫ x : T3, regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) ∂torusMeasure) + PV_e p := by rfl

/-- Evaluation of `regEnergy` at `p`. -/
theorem regEnergy_apply (φ : ℝ → ℝ) (ε : ℝ) (M : L2Torus) (PV_e : HMinus1)
    (p : ZeroMeanH1Dot) :
    regEnergy φ ε M PV_e p =
      (∫ x : T3, (1 / 2 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2 -
          (1 / 2 : ℝ) * fEps φ ε (M x - (partialDeriv 2 p.toH1).val x) ∂torusMeasure) +
        PV_e p := by
  rw [regEnergy]; simp only [regEnergyDensity_apply, gradH1_apply]

/-- Fréchet derivative of `regEnergyDensity φ ε r` on $\mathbb{R}^3$. -/
theorem hasFDerivAt_regEnergyDensity {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (regEnergyDensity φ ε r)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (u + ((1 / 2 : ℝ) * minEps φ ε (r - u 2)) • EuclideanSpace.single 2 (1 : ℝ))) u := by
  let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
      (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hcoord : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ r - v 2) (-innerSL ℝ e3) u := by
    have hlin : (fun v : EuclideanSpace ℝ (Fin 3) ↦ r - v 2) = fun v ↦ r - innerSL ℝ e3 v := by
      ext v; simp [e3, EuclideanSpace.inner_single_left]
    rw [hlin]
    simpa only [Pi.sub_def, zero_sub] using
      (hasFDerivAt_const r u).sub (innerSL ℝ e3).hasFDerivAt
  have hf : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * fEps φ ε (r - v 2))
      ((1 / 2 : ℝ) • (minEps φ ε (r - u 2) • (-innerSL ℝ e3))) u :=
    ((hasDerivAt_fEps hφ hε (r - u 2)).comp_hasFDerivAt u hcoord).const_mul (1 / 2 : ℝ)
  have hfun : regEnergyDensity φ ε r =
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) -
        fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * fEps φ ε (r - v 2) := by
    ext v; rw [regEnergyDensity_apply, Pi.sub_apply]
  rw [hfun]
  convert hnorm.sub hf using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial, sub_apply, smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, e3, EuclideanSpace.inner_single_left, one_mul]
  ring

/-- `regEnergyDensity φ ε r` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_regEnergyDensity {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (regEnergyDensity φ ε r) := by
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun u : EuclideanSpace ℝ (Fin 3) ↦ r - u 2) :=
    contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  exact hnorm.sub (contDiff_const.mul ((contDiff_fEps hφ hε).comp hcoord))

/-- Strong convexity of `regEnergyDensity φ ε r` with parameter `1 / 2` on $\mathbb{R}^3$. -/
theorem strongConvexOn_regEnergyDensity {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (r : ℝ) : StrongConvexOn Set.univ (1 / 2 : ℝ) (regEnergyDensity φ ε r) := by
  rw [strongConvexOn_univ_iff_monotone_fderiv
    (fun u ↦ (hasFDerivAt_regEnergyDensity hφ hε r u).differentiableAt)]
  intro u v
  rw [(hasFDerivAt_regEnergyDensity hφ hε r u).fderiv,
    (hasFDerivAt_regEnergyDensity hφ hε r v).fderiv]
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial, EuclideanSpace.inner_single_left, one_mul, PiLp.sub_apply]
  have hin : ⟪u, u - v⟫_ℝ - ⟪v, u - v⟫_ℝ = ‖u - v‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hlip : |minEps φ ε (r - u 2) - minEps φ ε (r - v 2)| ≤ |u 2 - v 2| := by
    have h := (lipschitzWith_minEps hφ hε).dist_le_mul (r - u 2) (r - v 2)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    have hsub : (r - u 2) - (r - v 2) = -(u 2 - v 2) := by ring
    rwa [hsub, abs_neg] at h
  have hprod : -((1 / 2 : ℝ) * (u 2 - v 2) ^ 2) ≤
      (1 / 2 : ℝ) * (minEps φ ε (r - u 2) - minEps φ ε (r - v 2)) * (u 2 - v 2) := by
    refine neg_le_of_abs_le ?_
    calc |(1 / 2 : ℝ) * (minEps φ ε (r - u 2) - minEps φ ε (r - v 2)) * (u 2 - v 2)|
        = (1 / 2 : ℝ) * (|minEps φ ε (r - u 2) - minEps φ ε (r - v 2)| * |u 2 - v 2|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      _ ≤ (1 / 2 : ℝ) * (|u 2 - v 2| * |u 2 - v 2|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (abs_nonneg _)) (by norm_num)
      _ = (1 / 2 : ℝ) * (u 2 - v 2) ^ 2 := by rw [← sq, sq_abs]
  have hcomp : (u 2 - v 2) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 : (u 2 - v 2) ^ 2 = ‖(u - v) 2‖ ^ 2 := by
      simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h2]
    exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖(u - v) i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  linarith [hin, hprod, hcomp]

private lemma regEnergyDensity_coercive_pt {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (1 / 8 : ℝ) * ‖u‖ ^ 2 - (3 / 2 : ℝ) * r ^ 2 - (3 / 2 : ℝ) * ε ^ 2 ≤
      regEnergyDensity φ ε r u := by
  have hint_m := integrable_mollifierScale hφ hε
  have hint_f := integrable_f0_sub_mul_mollifierScale hφ hε (r - u 2)
  have hpt : ∀ y : ℝ,
      ((1 / 8 : ℝ) * ‖u‖ ^ 2 - (3 / 2 : ℝ) * r ^ 2 - (3 / 2 : ℝ) * ε ^ 2) *
          mollifierScale φ ε y ≤
        ((1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * f0 (r - u 2 - y)) * mollifierScale φ ε y := by
    intro y
    by_cases hy : mollifierScale φ ε y = 0
    · rw [hy, mul_zero, mul_zero]
    · have hy_abs : |y| ≤ ε := abs_le_of_mem_support_mollifierScale hφ hε hy
      have hy_sq : y ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      have hm_nn := mollifierScale_nonneg_smooth hφ hε y
      refine mul_le_mul_of_nonneg_right ?_ hm_nn
      have hquad : (1 / 8 : ℝ) * ‖u‖ ^ 2 - (3 / 4 : ℝ) * (r - y) ^ 2 ≤
          (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * f0 (r - u 2 - y) := by
        rw [f0_apply, min0_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        by_cases hs : r - u 2 - y < 0
        · rw [min_eq_left hs.le]
          have hnn : 0 ≤ (3 / 8 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) +
              (1 / 8 : ℝ) * (u 2 + 2 * (r - y)) ^ 2 := by positivity
          linarith
        · rw [min_eq_right (not_lt.1 hs), zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero]
          nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (r - y)]
      have hr_y : (r - y) ^ 2 ≤ 2 * r ^ 2 + 2 * ε ^ 2 := by
        nlinarith [sq_nonneg (r + y), hy_sq]
      linarith
  have hmono := integral_mono
    (hint_m.const_mul ((1 / 8 : ℝ) * ‖u‖ ^ 2 - (3 / 2 : ℝ) * r ^ 2 - (3 / 2 : ℝ) * ε ^ 2))
    ((hint_m.const_mul ((1 / 2 : ℝ) * ‖u‖ ^ 2)).sub (hint_f.const_mul (1 / 2 : ℝ)))
    (fun y ↦ by dsimp only [Pi.sub_apply]; simpa [sub_mul, mul_assoc] using hpt y)
  simp only [Pi.sub_apply] at hmono
  rw [integral_const_mul, integral_mollifierScale hφ hε, mul_one,
    integral_sub (hint_m.const_mul _) (hint_f.const_mul _),
    integral_const_mul, integral_mollifierScale hφ hε, mul_one,
    integral_const_mul, ← fEps_apply, ← regEnergyDensity_apply] at hmono
  exact hmono

private lemma regEnergyDensity_upper_pt {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    regEnergyDensity φ ε r u ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [regEnergyDensity_apply]
  linarith [fEps_nonneg hφ hε (r - u 2)]

private lemma memLp_comp_two_sm (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) : MemLp (fun x : T3 ↦ u x 2) 2 torusMeasure := by
  have hlin : (fun x : T3 ↦ u x 2) =
      (innerSL ℝ (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))) ∘ u := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [hlin]
  exact (innerSL ℝ (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))).comp_memLp' hu

private lemma abs_minEps_le {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (s : ℝ) : |minEps φ ε s| ≤ |s| + ε := by
  have h0 : |minEps φ ε s - min0 s| ≤ (∫ y : ℝ, |y| * φ y) * ε := by
    rw [abs_sub_comm]; simpa [minEps_apply] using abs_sub_mollify_le hφ lipschitzWith_min0 hε s
  have hC : (∫ y : ℝ, |y| * φ y) * ε ≤ ε :=
    mul_le_of_le_one_left hε.le (integral_abs_mul_mollifier_le_one hφ)
  calc |minEps φ ε s| = |(minEps φ ε s - min0 s) + min0 s| := by ring_nf
    _ ≤ |minEps φ ε s - min0 s| + |min0 s| := abs_add_le _ _
    _ ≤ ε + |s| := add_le_add (h0.trans hC) (abs_min0_le_sm s)
    _ = |s| + ε := add_comm _ _

/-- `MemLp` of `x ↦ minEps φ ε (M x - (∂₃p)(x))` on $\mathbb{T}^3$. -/
theorem memLp_minEps_sub_partialDeriv {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (p : ZeroMeanH1Dot) :
    MemLp (fun x : T3 ↦ minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) 2 torusMeasure := by
  have hdiff : MemLp (fun x : T3 ↦ M x - (partialDeriv 2 p.toH1).val x) 2 torusMeasure :=
    (Lp.memLp M).sub (Lp.memLp (partialDeriv 2 p.toH1).val)
  have hconst : MemLp (fun _ : T3 ↦ ε) 2 torusMeasure := memLp_const ε
  refine MemLp.of_le (hdiff.norm.add hconst)
    ((contDiff_minEps hφ hε).continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  simpa only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ |M x - (partialDeriv 2 p.toH1).val x| + ε)] using
    abs_minEps_le hφ hε (M x - (partialDeriv 2 p.toH1).val x)

private lemma memLp_minEps_sub_comp {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) :
    MemLp (fun x : T3 ↦ minEps φ ε (M x - u x 2)) 2 torusMeasure := by
  have hdiff : MemLp (fun x : T3 ↦ M x - u x 2) 2 torusMeasure :=
    (Lp.memLp M).sub (memLp_comp_two_sm u hu)
  have hconst : MemLp (fun _ : T3 ↦ ε) 2 torusMeasure := memLp_const ε
  refine MemLp.of_le (hdiff.norm.add hconst)
    ((contDiff_minEps hφ hε).continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  simpa only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ |M x - u x 2| + ε)] using
    abs_minEps_le hφ hε (M x - u x 2)

/-- Integrability of `regEnergyDensity φ ε (M ·) (u ·)` on $\mathbb{T}^3$ whenever
`u ∈ L²(𝕋³, ℝ³)`. -/
theorem integrable_regEnergyDensity_comp {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) :
    Integrable (fun x : T3 ↦ regEnergyDensity φ ε (M x) (u x)) torusMeasure := by
  have hnorm_int : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) * ‖u x‖ ^ 2) torusMeasure :=
    ((hu.norm.integrable_mul hu.norm).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])).const_mul (1 / 2 : ℝ)
  have hM_int : Integrable (fun x : T3 ↦ (3 / 2 : ℝ) * (M x) ^ 2) torusMeasure :=
    (((Lp.memLp M).integrable_mul (Lp.memLp M)).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])).const_mul (3 / 2 : ℝ)
  have hdom_int : Integrable (fun x : T3 ↦
      (1 / 2 : ℝ) * ‖u x‖ ^ 2 + (3 / 2 : ℝ) * (M x) ^ 2 + (3 / 2 : ℝ) * ε ^ 2) torusMeasure :=
    (hnorm_int.add hM_int).add (integrable_const ((3 / 2 : ℝ) * ε ^ 2))
  have hdiff_meas : AEStronglyMeasurable (fun x : T3 ↦ M x - u x 2) torusMeasure :=
    ((Lp.memLp M).sub (memLp_comp_two_sm u hu)).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable
      (fun x : T3 ↦ (1 / 2 : ℝ) * fEps φ ε (M x - u x 2)) torusMeasure :=
    (((contDiff_fEps hφ hε).continuous.comp_aestronglyMeasurable hdiff_meas)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun x : T3 ↦ regEnergyDensity φ ε (M x) (u x)) torusMeasure :=
    hnorm_int.aestronglyMeasurable.sub hf_meas
  refine hdom_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hlo := regEnergyDensity_coercive_pt hφ hε (M x) (u x)
  have hhi := regEnergyDensity_upper_pt hφ hε (M x) (u x)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [sq_nonneg ‖u x‖], by linarith [sq_nonneg (M x), sq_nonneg ε]⟩

/-- The pointwise gradient `x ↦ gradient (regEnergyDensity φ ε (M x)) (u x)` belongs to
$L^2(\mathbb{T}^3, \mathbb{R}^3)$ whenever `u ∈ L²`. -/
theorem memLp_gradient_regEnergyDensity_comp {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) :
    MemLp (fun x : T3 ↦ gradient (regEnergyDensity φ ε (M x)) (u x)) 2 torusMeasure := by
  have heq : (fun x : T3 ↦ gradient (regEnergyDensity φ ε (M x)) (u x)) =
      fun x ↦ u x + ((1 / 2 : ℝ) * minEps φ ε (M x - u x 2)) •
        EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ) := by
    ext x i
    simp only [gradient, (hasFDerivAt_regEnergyDensity hφ hε (M x) (u x)).fderiv,
      LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  have hclm : MemLp (fun x : T3 ↦ ((1 / 2 : ℝ) * minEps φ ε (M x - u x 2)) •
      EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ)) 2 torusMeasure :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))).comp_memLp'
      ((memLp_minEps_sub_comp hφ hε M u hu).const_mul (1 / 2 : ℝ))
  exact hu.add hclm

private lemma gradH1_add_ae_sm (u v : H1Torus) :
    gradH1 (u + v) =ᵐ[torusMeasure] fun x ↦ gradH1 u x + gradH1 v x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (u + v)).val x = (partialDeriv j u).val x + (partialDeriv j v).val x :=
    fun j ↦ by rw [map_add]; exact Lp.coeFn_add (partialDeriv j u).val (partialDeriv j v).val
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2; funext j
  simp only [gradH1_apply, WithLp.ofLp_add, Pi.add_apply]; exact hx j

private lemma gradH1_smul_ae_sm (c : ℝ) (u : H1Torus) :
    gradH1 (c • u) =ᵐ[torusMeasure] fun x ↦ c • gradH1 u x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (c • u)).val x = c * (partialDeriv j u).val x := fun j ↦ by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (partialDeriv j u).val] with x hx
    simpa [smul_eq_mul] using hx
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2; funext j
  simp only [gradH1_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; exact hx j

private lemma integral_sq_L2_sm (f : L2Torus) : ∫ x : T3, (f x) ^ 2 ∂torusMeasure = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- Componentwise norm bound `‖∂_j q‖_{L²} ≤ ‖q‖_{mathring{H}¹}`. -/
theorem norm_partialDeriv_toL2_le_zeroMean (j : Fin 3) (q : ZeroMeanH1Dot) :
    ‖PeriodicSobolev.toL2 (partialDeriv j q.toH1)‖ ≤ ‖q‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy, ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦
    ‖PeriodicSobolev.toL2 (partialDeriv i q.toH1)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- The regularized energy `regEnergy φ ε M PV_e` is $\frac{1}{2}$-strongly convex on
$\mathring{H}^1$. -/
theorem strongConvexOn_regEnergy {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) :
    StrongConvexOn Set.univ (1 / 2 : ℝ) (regEnergy φ ε M PV_e) := by
  rw [strongConvexOn_univ_iff_ineq]
  intro p q θ hθ
  have hcomb_ae : gradH1 (θ • p + (1 - θ) • q).toH1 =ᵐ[torusMeasure]
      fun x ↦ θ • gradH1 p.toH1 x + (1 - θ) • gradH1 q.toH1 x := by
    rw [ZeroMeanH1Dot.toH1_add, ZeroMeanH1Dot.toH1_smul, ZeroMeanH1Dot.toH1_smul]
    filter_upwards [gradH1_add_ae_sm (θ • p.toH1) ((1 - θ) • q.toH1),
      gradH1_smul_ae_sm θ p.toH1, gradH1_smul_ae_sm (1 - θ) q.toH1] with x hadd h1 h2
    rw [hadd, h1, h2]
  have hsub_ae : gradH1 (p - q).toH1 =ᵐ[torusMeasure]
      fun x ↦ gradH1 p.toH1 x - gradH1 q.toH1 x := by
    rw [ZeroMeanH1Dot.toH1_sub]; exact gradH1_sub_ae p.toH1 q.toH1
  have hp_int := integrable_regEnergyDensity_comp hφ hε M (gradH1 p.toH1) (memLp_gradH1 p.toH1)
  have hq_int := integrable_regEnergyDensity_comp hφ hε M (gradH1 q.toH1) (memLp_gradH1 q.toH1)
  have hcomb_int := integrable_regEnergyDensity_comp hφ hε M
    (gradH1 (θ • p + (1 - θ) • q).toH1) (memLp_gradH1 _)
  have hdiff_int : Integrable (fun x : T3 ↦ ‖gradH1 (p - q).toH1 x‖ ^ 2) torusMeasure := by
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_inner_gradH1 (p - q).toH1 (p - q).toH1
  have hsum_int : Integrable (fun x : T3 ↦
      θ * regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) +
        (1 - θ) * regEnergyDensity φ ε (M x) (gradH1 q.toH1 x)) torusMeasure :=
    (hp_int.const_mul θ).add (hq_int.const_mul (1 - θ))
  have hint_rhs : Integrable (fun x : T3 ↦
      θ * regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) +
        (1 - θ) * regEnergyDensity φ ε (M x) (gradH1 q.toH1 x) -
        θ * (1 - θ) * ((1 / 2 : ℝ) / 2) * ‖gradH1 (p - q).toH1 x‖ ^ 2) torusMeasure :=
    (hsum_int.sub (hdiff_int.const_mul (θ * (1 - θ) * ((1 / 2 : ℝ) / 2)))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply])
  have hineq_ae : (fun x : T3 ↦ regEnergyDensity φ ε (M x) (gradH1 (θ • p + (1 - θ) • q).toH1 x))
      ≤ᵐ[torusMeasure] fun x : T3 ↦
        θ * regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) +
          (1 - θ) * regEnergyDensity φ ε (M x) (gradH1 q.toH1 x) -
          θ * (1 - θ) * ((1 / 2 : ℝ) / 2) * ‖gradH1 (p - q).toH1 x‖ ^ 2 := by
    filter_upwards [hcomb_ae, hsub_ae] with x hcx hsx
    rw [hcx, hsx]
    exact (strongConvexOn_univ_iff_ineq (1 / 2 : ℝ) (regEnergyDensity φ ε (M x))).1
      (strongConvexOn_regEnergyDensity hφ hε (M x)) (gradH1 p.toH1 x) (gradH1 q.toH1 x) θ hθ
  have hint_mono := integral_mono_ae hcomb_int hint_rhs hineq_ae
  have hsub_int : ∫ x : T3, (θ * regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) +
        (1 - θ) * regEnergyDensity φ ε (M x) (gradH1 q.toH1 x) -
        θ * (1 - θ) * ((1 / 2 : ℝ) / 2) * ‖gradH1 (p - q).toH1 x‖ ^ 2) ∂torusMeasure =
      (∫ x : T3, θ * regEnergyDensity φ ε (M x) (gradH1 p.toH1 x) +
        (1 - θ) * regEnergyDensity φ ε (M x) (gradH1 q.toH1 x) ∂torusMeasure) -
      ∫ x : T3, (θ * (1 - θ) * ((1 / 2 : ℝ) / 2)) * ‖gradH1 (p - q).toH1 x‖ ^ 2
        ∂torusMeasure := by
    simpa only [mul_assoc] using
      integral_sub hsum_int (hdiff_int.const_mul (θ * (1 - θ) * ((1 / 2 : ℝ) / 2)))
  rw [hsub_int, integral_add (hp_int.const_mul θ) (hq_int.const_mul (1 - θ)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← ZeroMeanH1Dot.norm_sq_eq_integral (p - q)] at hint_mono
  have hpv : PV_e (θ • p + (1 - θ) • q) = θ * PV_e p + (1 - θ) * PV_e q := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [regEnergy, hpv]
  linarith

/-- Coercivity lower bound for `regEnergy φ ε M PV_e`. -/
theorem regEnergy_coercive {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    (1 / 16 : ℝ) * ‖p‖ ^ 2 - (3 / 2 : ℝ) * ‖M‖ ^ 2 -
        (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 * ε ^ 2 - 4 * ‖PV_e‖ ^ 2 ≤
      regEnergy φ ε M PV_e p := by
  have h1 : Integrable (fun x : T3 ↦ (1 / 8 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2) torusMeasure := by
    simpa only [real_inner_self_eq_norm_sq] using
      (integrable_inner_gradH1 p.toH1 p.toH1).const_mul (1 / 8 : ℝ)
  have h2 : Integrable (fun x : T3 ↦ (3 / 2 : ℝ) * (M x) ^ 2) torusMeasure :=
    (((Lp.memLp M).integrable_mul (Lp.memLp M)).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])).const_mul (3 / 2 : ℝ)
  have h12 : Integrable (fun x : T3 ↦
      (1 / 8 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2 - (3 / 2 : ℝ) * (M x) ^ 2) torusMeasure :=
    (h1.sub h2).congr (Eventually.of_forall fun _ ↦ rfl)
  have h3 : Integrable (fun _ : T3 ↦ (3 / 2 : ℝ) * ε ^ 2) torusMeasure :=
    integrable_const ((3 / 2 : ℝ) * ε ^ 2)
  have hmono := integral_mono (h12.sub h3)
    (integrable_regEnergyDensity_comp hφ hε M (gradH1 p.toH1) (memLp_gradH1 p.toH1))
    fun x ↦ regEnergyDensity_coercive_pt hφ hε (M x) (gradH1 p.toH1 x)
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul,
    integral_const, torusMeasure_real_univ, smul_eq_mul,
    integral_norm_sq_gradH1_eq, ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
    integral_sq_L2_sm] at hmono
  have hpv : -(‖PV_e‖ * ‖p‖) ≤ PV_e p := (abs_le.mp (PV_e.le_opNorm p)).1
  have hcs : ‖PV_e‖ * ‖p‖ ≤ (1 / 16 : ℝ) * ‖p‖ ^ 2 + 4 * ‖PV_e‖ ^ 2 := by
    nlinarith [sq_nonneg ((1 / 4 : ℝ) * ‖p‖ - 2 * ‖PV_e‖)]
  rw [regEnergy_def]; linarith

/-- Weak lower semi-continuity of `regEnergy φ ε M PV_e` on `ZeroMeanH1Dot`. -/
theorem regEnergy_weak_lsc {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p : ℕ → ZeroMeanH1Dot) (pLim : ZeroMeanH1Dot)
    (hp : ∀ w : ZeroMeanH1Dot, Tendsto (fun n ↦ ⟪p n, w⟫_ℝ) atTop (𝓝 ⟪pLim, w⟫_ℝ)) :
    regEnergy φ ε M PV_e pLim ≤ Filter.liminf (fun n ↦ regEnergy φ ε M PV_e (p n)) atTop := by
  let f : T3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun x u ↦ regEnergyDensity φ ε (M x) u
  have hlsc : ∫ x : T3, f x (gradH1 pLim.toH1 x) ∂torusMeasure ≤
      Filter.liminf (fun n ↦ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) atTop :=
    cvx_en_implies_wk_lsc f
      (fun x ↦ (strongConvexOn_regEnergyDensity hφ hε (M x)).convexOn (fun _r ↦ by positivity))
      (fun x ↦ (contDiff_regEnergyDensity hφ hε (M x)).of_le (WithTop.coe_le_coe.2 le_top))
      (fun u hu ↦ integrable_regEnergyDensity_comp hφ hε M u hu)
      (fun u hu ↦ memLp_gradient_regEnergyDensity_comp hφ hε M u hu) p pLim hp
  have hpv : Tendsto (fun n ↦ PV_e (p n)) atTop (𝓝 (PV_e pLim)) :=
    (tendsto_inner_iff_tendsto_strongDual p pLim).1 hp PV_e
  have hnorm_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ ≤ C := by
    let T : ℕ → StrongDual ℝ ZeroMeanH1Dot := fun n ↦ innerSL ℝ (p n)
    have hpt : ∀ w : ZeroMeanH1Dot, ∃ Cw : ℝ, ∀ n : ℕ, ‖T n w‖ ≤ Cw := fun w ↦ by
      have hconv_w : Tendsto (fun n ↦ T n w) atTop (𝓝 ⟪pLim, w⟫_ℝ) := by
        simpa [T, innerSL_apply_apply, real_inner_comm] using hp w
      obtain ⟨Cw, hCw⟩ := hconv_w.cauchySeq.isBounded_range.exists_norm_le
      exact ⟨Cw, fun n ↦ hCw (T n w) ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hpt
    exact ⟨C, fun n ↦ by simpa [T, innerSL_apply_norm] using hC n⟩
  obtain ⟨C, hC⟩ := hnorm_bdd
  let C0 : ℝ := max C 0
  have ha_upper : ∀ n : ℕ,
      (∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) ≤ (1 / 2 : ℝ) * C0 ^ 2 := fun n ↦ by
    have hint1 := integrable_regEnergyDensity_comp hφ hε M (gradH1 (p n).toH1)
      (memLp_gradH1 (p n).toH1)
    have hint2 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) * ‖gradH1 (p n).toH1 x‖ ^ 2)
        torusMeasure := by
      simpa only [real_inner_self_eq_norm_sq] using
        (integrable_inner_gradH1 (p n).toH1 (p n).toH1).const_mul (1 / 2 : ℝ)
    have hle := integral_mono hint1 hint2 fun x ↦
      regEnergyDensity_upper_pt hφ hε (M x) (gradH1 (p n).toH1 x)
    rw [integral_const_mul, integral_norm_sq_gradH1_eq,
      ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy] at hle
    have hpn : ‖p n‖ ^ 2 ≤ C0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hC n).trans (le_max_left C 0)) 2
    linarith
  let L0 : ℝ := -(3 / 2 : ℝ) * ‖M‖ ^ 2 - (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 * ε ^ 2
  have ha_lower : ∀ n : ℕ,
      L0 ≤ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure := fun n ↦ by
    have hint_lo : Integrable (fun x : T3 ↦
        -(3 / 2 : ℝ) * (M x) ^ 2 - (3 / 2 : ℝ) * ε ^ 2) torusMeasure :=
      ((((Lp.memLp M).integrable_mul (Lp.memLp M)).congr
        (Eventually.of_forall fun _ ↦ by simp [sq])).const_mul (-(3 / 2 : ℝ))).sub
        (integrable_const ((3 / 2 : ℝ) * ε ^ 2))
    have hmono := integral_mono hint_lo
      (integrable_regEnergyDensity_comp hφ hε M (gradH1 (p n).toH1) (memLp_gradH1 (p n).toH1))
      fun x ↦ by
        have hc := regEnergyDensity_coercive_pt hφ hε (M x) (gradH1 (p n).toH1 x)
        have hnn : 0 ≤ (1 / 8 : ℝ) * ‖gradH1 (p n).toH1 x‖ ^ 2 := by positivity
        dsimp only [f]; linarith
    rw [integral_sub (((((Lp.memLp M).integrable_mul (Lp.memLp M)).congr
        (Eventually.of_forall fun _ ↦ by simp [sq])).const_mul (-(3 / 2 : ℝ))))
        (integrable_const _),
      integral_const_mul, integral_sq_L2_sm, integral_const, torusMeasure_real_univ,
      smul_eq_mul] at hmono
    exact hmono.trans_eq' (by dsimp only [L0]; ring)
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ regEnergy φ ε M PV_e (p n)) := by
    refine (Filter.isBoundedUnder_of ⟨(1 / 2 : ℝ) * C0 ^ 2 + ‖PV_e‖ * C0, fun n ↦ ?_⟩)
      |>.isCoboundedUnder_ge
    have hpv_bd : PV_e (p n) ≤ ‖PV_e‖ * C0 := (le_abs_self _).trans
      ((PV_e.le_opNorm (p n)).trans (mul_le_mul_of_nonneg_left
        ((hC n).trans (le_max_left C 0)) (norm_nonneg _)))
    rw [regEnergy_def]; exact add_le_add (ha_upper n) hpv_bd
  have ha_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) :=
    Filter.isBoundedUnder_of ⟨L0, ha_lower⟩
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  let A : ℝ := ∫ x : T3, f x (gradH1 pLim.toH1 x) ∂torusMeasure
  let δ : ℝ := (A + PV_e pLim - y) / 2
  have hδ : 0 < δ := by rw [regEnergy_def] at hy; dsimp only [δ]; linarith
  have hev_a := Filter.eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (sub_lt_self A hδ) hlsc) ha_bdd
  have hev_pv := hpv.eventually (Ioi_mem_nhds (sub_lt_self (PV_e pLim) hδ))
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [hev_a, hev_pv] with n hna hnpv
  rw [regEnergy_def, show y = (A - δ) + (PV_e pLim - δ) by dsimp only [δ]; ring]
  exact (add_lt_add hna hnpv).le

private def partialDerivTwoCLM_sm : ZeroMeanH1Dot →L[ℝ] L2Torus :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1)
      map_add' := fun ψ₁ ψ₂ ↦ by rw [ZeroMeanH1Dot.toH1_add, map_add, map_add]
      map_smul' := fun c ψ ↦ by
        rw [ZeroMeanH1Dot.toH1_smul, map_smul, map_smul, RingHom.id_apply] }
    1 (fun ψ ↦ by rw [one_mul]; exact norm_partialDeriv_toL2_le_zeroMean 2 ψ)

private lemma partialDerivTwoCLM_sm_apply (ψ : ZeroMeanH1Dot) :
    partialDerivTwoCLM_sm ψ = PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1) := by rfl

private def minEpsDiffL2 {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (p : ZeroMeanH1Dot) : L2Torus :=
  (memLp_minEps_sub_partialDeriv hφ hε M p).toLp _

/-- Fréchet/Gâteaux derivative `DE_ε(p) ∈ H⁻¹(𝕋³)` of `regEnergy` at `p ∈ mathring{H}¹`
(repaired sign `+ ½ min_ε(M - ∂₃p)`, see Formalization Note #4). -/
def regEnergyDeriv {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) : HMinus1 :=
  innerSL ℝ p + (1 / 2 : ℝ) • ((innerSL ℝ (minEpsDiffL2 hφ hε M p)).comp partialDerivTwoCLM_sm) +
    PV_e

/-- Evaluation of `regEnergyDeriv` on a test function $\psi \in \mathring{H}^1$
(`eq:reg_Gateaux_deriv`, with the repaired positive sign on $\frac{1}{2}\min_\varepsilon$). -/
@[simp] theorem regEnergyDeriv_apply {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p ψ : ZeroMeanH1Dot) :
    regEnergyDeriv hφ hε M PV_e p ψ =
      (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
        (1 / 2 : ℝ) * ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure + PV_e ψ := by
  rw [regEnergyDeriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, ZeroMeanH1Dot.inner_eq_integral, L2.inner_def]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_minEps_sub_partialDeriv hφ hε M p)] with x hx
  have hdx : (partialDerivTwoCLM_sm ψ : T3 → ℝ) x = (partialDeriv 2 ψ.toH1).val x := by
    rw [partialDerivTwoCLM_sm_apply, PeriodicSobolev.toL2_apply]
  have hwx : (minEpsDiffL2 hφ hε M p : T3 → ℝ) x =
      minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) := hx
  rw [RCLike.inner_apply, conj_trivial, mul_comm, hwx, hdx]

/-- Weak formulation of the regularized equation
`-\Delta p - ½ ∂₃(min_ε(M - ∂₃p)) = -PV_e` (`eq:regularised_PV_and_M_inv`). -/
def regWeakSolution (φ : ℝ → ℝ) (ε : ℝ) (M : L2Torus) (PV_e : HMinus1)
    (p : ZeroMeanH1Dot) : Prop :=
  ∀ ψ : ZeroMeanH1Dot,
    (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
      (1 / 2 : ℝ) * ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ

/-- Definitional unfolding of `regWeakSolution`. -/
theorem regWeakSolution_def (φ : ℝ → ℝ) (ε : ℝ) (M : L2Torus) (PV_e : HMinus1)
    (p : ZeroMeanH1Dot) :
    regWeakSolution φ ε M PV_e p ↔
      ∀ ψ : ZeroMeanH1Dot,
        (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ := Iff.rfl

/-- Gâteaux differentiability of `regEnergy φ ε M PV_e` at `p` along `ψ ∈ mathring{H}¹`. -/
theorem hasDerivAt_regEnergy {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p ψ : ZeroMeanH1Dot) :
    HasDerivAt (fun t : ℝ ↦ regEnergy φ ε M PV_e (p + t • ψ))
      (regEnergyDeriv hφ hε M PV_e p ψ) 0 := by
  let eTilde : ℝ → T3 → ℝ := fun t x ↦
    regEnergyDensity φ ε (M x) (gradH1 p.toH1 x + t • gradH1 ψ.toH1 x)
  let eTilde' : ℝ → T3 → ℝ := fun t x ↦
    ⟪gradH1 p.toH1 x + t • gradH1 ψ.toH1 x, gradH1 ψ.toH1 x⟫_ℝ +
      (1 / 2 : ℝ) * minEps φ ε (M x - ((partialDeriv 2 p.toH1).val x +
        t * (partialDeriv 2 ψ.toH1).val x)) * (partialDeriv 2 ψ.toH1).val x
  let bound : T3 → ℝ := fun x ↦
    (‖gradH1 p.toH1 x‖ + ‖gradH1 ψ.toH1 x‖) * ‖gradH1 ψ.toH1 x‖ +
      (1 / 2 : ℝ) * (|M x| + |(partialDeriv 2 p.toH1).val x| +
        |(partialDeriv 2 ψ.toH1).val x| + ε) * |(partialDeriv 2 ψ.toH1).val x|
  have heTilde_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (eTilde t) torusMeasure :=
    Eventually.of_forall fun t ↦
      (integrable_regEnergyDensity_comp hφ hε M _
        ((memLp_gradH1 p.toH1).add ((memLp_gradH1 ψ.toH1).const_smul t))).aestronglyMeasurable
  have heTilde0_int : Integrable (eTilde 0) torusMeasure := by
    simpa [eTilde] using integrable_regEnergyDensity_comp hφ hε M (gradH1 p.toH1)
      (memLp_gradH1 p.toH1)
  have h0_2 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) *
      minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) * (partialDeriv 2 ψ.toH1).val x)
      torusMeasure :=
    (((memLp_minEps_sub_partialDeriv hφ hε M p).integrable_mul
      (Lp.memLp (partialDeriv 2 ψ.toH1).val)).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun _ ↦ by simp [mul_assoc])
  have heTilde'0_meas : AEStronglyMeasurable (eTilde' 0) torusMeasure := by
    refine ((integrable_inner_gradH1 p.toH1 ψ.toH1).add h0_2).aestronglyMeasurable.congr ?_
    exact Eventually.of_forall fun _ ↦ by
      dsimp only [eTilde', Pi.add_apply]; rw [zero_smul, add_zero, zero_mul, add_zero]
  have hbound_int : Integrable bound torusMeasure := by
    have h1 := ((memLp_gradH1 p.toH1).norm.add (memLp_gradH1 ψ.toH1).norm).integrable_mul
      (memLp_gradH1 ψ.toH1).norm
    have hdp_n : MemLp (fun x : T3 ↦ |(partialDeriv 2 p.toH1).val x|) 2 torusMeasure := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp (partialDeriv 2 p.toH1).val).norm
    have hdψ_n : MemLp (fun x : T3 ↦ |(partialDeriv 2 ψ.toH1).val x|) 2 torusMeasure := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp (partialDeriv 2 ψ.toH1).val).norm
    have hM_n : MemLp (fun x : T3 ↦ |M x|) 2 torusMeasure := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp M).norm
    have h2 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) *
        (|M x| + |(partialDeriv 2 p.toH1).val x| + |(partialDeriv 2 ψ.toH1).val x| + ε) *
        |(partialDeriv 2 ψ.toH1).val x|) torusMeasure :=
      (((((hM_n.add hdp_n).add hdψ_n).add (memLp_const ε)).integrable_mul hdψ_n).const_mul
        (1 / 2 : ℝ)).congr (Eventually.of_forall fun _ ↦ by simp [mul_assoc])
    exact h1.add h2
  have hbound_ae : ∀ᵐ x ∂torusMeasure, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖eTilde' t x‖ ≤ bound x :=
    Eventually.of_forall fun x t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have ht1 : |t| ≤ 1 := ht.le
      rw [Real.norm_eq_abs]
      have ha : |⟪gradH1 p.toH1 x + t • gradH1 ψ.toH1 x, gradH1 ψ.toH1 x⟫_ℝ| ≤
          (‖gradH1 p.toH1 x‖ + ‖gradH1 ψ.toH1 x‖) * ‖gradH1 ψ.toH1 x‖ := by
        calc |⟪gradH1 p.toH1 x + t • gradH1 ψ.toH1 x, gradH1 ψ.toH1 x⟫_ℝ|
            ≤ ‖gradH1 p.toH1 x + t • gradH1 ψ.toH1 x‖ * ‖gradH1 ψ.toH1 x‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖gradH1 p.toH1 x‖ + |t| * ‖gradH1 ψ.toH1 x‖) * ‖gradH1 ψ.toH1 x‖ := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
          _ ≤ (‖gradH1 p.toH1 x‖ + 1 * ‖gradH1 ψ.toH1 x‖) * ‖gradH1 ψ.toH1 x‖ := by gcongr
          _ = (‖gradH1 p.toH1 x‖ + ‖gradH1 ψ.toH1 x‖) * ‖gradH1 ψ.toH1 x‖ := by ring
      have hb : |(1 / 2 : ℝ) * minEps φ ε (M x - ((partialDeriv 2 p.toH1).val x +
          t * (partialDeriv 2 ψ.toH1).val x)) * (partialDeriv 2 ψ.toH1).val x| ≤
          (1 / 2 : ℝ) * (|M x| + |(partialDeriv 2 p.toH1).val x| +
            |(partialDeriv 2 ψ.toH1).val x| + ε) * |(partialDeriv 2 ψ.toH1).val x| := by
        let s : ℝ := M x - ((partialDeriv 2 p.toH1).val x + t * (partialDeriv 2 ψ.toH1).val x)
        have hmin_le : |minEps φ ε s| ≤ |M x| + |(partialDeriv 2 p.toH1).val x| +
            |(partialDeriv 2 ψ.toH1).val x| + ε := by
          calc |minEps φ ε s| ≤ |s| + ε := abs_minEps_le hφ hε s
            _ ≤ (|M x| + (|(partialDeriv 2 p.toH1).val x| +
                  |t| * |(partialDeriv 2 ψ.toH1).val x|)) + ε := by
                gcongr
                exact (abs_sub _ _).trans
                  (by gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul]))
            _ ≤ (|M x| + (|(partialDeriv 2 p.toH1).val x| +
                  1 * |(partialDeriv 2 ψ.toH1).val x|)) + ε := by gcongr
            _ = |M x| + |(partialDeriv 2 p.toH1).val x| +
                  |(partialDeriv 2 ψ.toH1).val x| + ε := by ring
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmin_le (by norm_num)) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hderiv_ae : ∀ᵐ x ∂torusMeasure, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ eTilde s x) (eTilde' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ gradH1 p.toH1 x + s • gradH1 ψ.toH1 x)
          (gradH1 ψ.toH1 x) t := by
        simpa using ((hasDerivAt_id t).smul_const (gradH1 ψ.toH1 x)).const_add (gradH1 p.toH1 x)
      have hcomp := (hasFDerivAt_regEnergyDensity hφ hε (M x)
        (gradH1 p.toH1 x + t • gradH1 ψ.toH1 x)).comp_hasDerivAt t hline
      have hdeq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          ((gradH1 p.toH1 x + t • gradH1 ψ.toH1 x) +
            ((1 / 2 : ℝ) * minEps φ ε (M x - (gradH1 p.toH1 x + t • gradH1 ψ.toH1 x) 2)) •
              EuclideanSpace.single 2 (1 : ℝ))) (gradH1 ψ.toH1 x) = eTilde' t x := by
        simp only [eTilde', InnerProductSpace.toDual_apply_apply, inner_add_left,
          inner_smul_left, starRingEnd_apply, star_trivial, EuclideanSpace.inner_single_left,
          one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradH1_apply]
      rw [← hdeq]; exact hcomp
  have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 zero_lt_one) heTilde_meas heTilde0_int heTilde'0_meas hbound_ae
    hbound_int hderiv_ae).2
  have heTilde_eq : (fun t : ℝ ↦ ∫ x : T3, eTilde t x ∂torusMeasure) =
      fun t : ℝ ↦ ∫ x : T3, regEnergyDensity φ ε (M x) (gradH1 (p + t • ψ).toH1 x)
        ∂torusMeasure := by
    ext t; refine integral_congr_ae ?_
    have hgrad_ae : gradH1 (p + t • ψ).toH1 =ᵐ[torusMeasure]
        fun x ↦ gradH1 p.toH1 x + t • gradH1 ψ.toH1 x := by
      rw [ZeroMeanH1Dot.toH1_add, ZeroMeanH1Dot.toH1_smul]
      filter_upwards [gradH1_add_ae_sm p.toH1 (t • ψ.toH1),
        gradH1_smul_ae_sm t ψ.toH1] with x ha hs
      rw [ha, hs]
    filter_upwards [hgrad_ae] with x hx; simp only [eTilde, hx]
  have heTilde'_eq : ∫ x : T3, eTilde' 0 x ∂torusMeasure =
      (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
        (1 / 2 : ℝ) * ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure := by
    have he0 : eTilde' 0 = fun x : T3 ↦ ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ +
        (1 / 2 : ℝ) * minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x := by ext x; simp [eTilde']
    rw [he0, integral_add (integrable_inner_gradH1 p.toH1 ψ.toH1) h0_2]
    congr 1; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [heTilde_eq, heTilde'_eq] at hdiff_int
  have hpv : HasDerivAt (fun t : ℝ ↦ PV_e (p + t • ψ)) (PV_e ψ) 0 := by
    have heq : (fun t : ℝ ↦ PV_e (p + t • ψ)) = fun t : ℝ ↦ PV_e p + t * PV_e ψ := by
      ext t; rw [map_add, map_smul, smul_eq_mul]
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (PV_e ψ)).const_add (PV_e p)
  have hfun_eq : (fun t : ℝ ↦ regEnergy φ ε M PV_e (p + t • ψ)) =
      (fun t : ℝ ↦ ∫ x : T3, regEnergyDensity φ ε (M x) (gradH1 (p + t • ψ).toH1 x)
        ∂torusMeasure) + fun t : ℝ ↦ PV_e (p + t • ψ) := by
    ext t; rw [Pi.add_apply, regEnergy_def]
  rw [hfun_eq, regEnergyDeriv_apply]
  exact hdiff_int.add hpv

/-- Lipschitz bound on `regEnergyDeriv` with constant `3 / 2`. -/
theorem norm_regEnergyDeriv_sub_le {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p₁ p₂ : ZeroMeanH1Dot) :
    ‖regEnergyDeriv hφ hε M PV_e p₁ - regEnergyDeriv hφ hε M PV_e p₂‖ ≤
      (3 / 2 : ℝ) * ‖p₁ - p₂‖ := by
  have hdiff : regEnergyDeriv hφ hε M PV_e p₁ - regEnergyDeriv hφ hε M PV_e p₂ =
      innerSL ℝ (p₁ - p₂) +
        (1 / 2 : ℝ) • ((innerSL ℝ (minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂)).comp
          partialDerivTwoCLM_sm) := by
    rw [regEnergyDeriv, regEnergyDeriv]
    ext ψ
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, inner_sub_left]
    ring
  have hw_le : ‖minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂‖ ≤ ‖p₁ - p₂‖ := by
    have hnorm : ‖minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂‖ ≤
        ‖PeriodicSobolev.toL2 (partialDeriv 2 (p₁ - p₂).toH1)‖ := by
      let w1 := minEpsDiffL2 hφ hε M p₁
      let w2 := minEpsDiffL2 hφ hε M p₂
      let d12 := PeriodicSobolev.toL2 (partialDeriv 2 (p₁ - p₂).toH1)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← integral_sq_L2_sm, ← integral_sq_L2_sm]
      refine integral_mono_ae
        (((Lp.memLp (w1 - w2)).integrable_mul (Lp.memLp (w1 - w2))).congr
          (Eventually.of_forall fun _ ↦ by dsimp only [w1, w2]; simp [sq]))
        (((Lp.memLp d12).integrable_mul (Lp.memLp d12)).congr
          (Eventually.of_forall fun _ ↦ by dsimp only [d12]; simp [sq])) ?_
      have hd_ae : d12 =ᵐ[torusMeasure]
          fun x ↦ (partialDeriv 2 p₁.toH1).val x - (partialDeriv 2 p₂.toH1).val x := by
        dsimp only [d12]; rw [PeriodicSobolev.toL2_apply, ZeroMeanH1Dot.toH1_sub, map_sub]
        exact Lp.coeFn_sub (partialDeriv 2 p₁.toH1).val (partialDeriv 2 p₂.toH1).val
      filter_upwards [Lp.coeFn_sub w1 w2,
        MemLp.coeFn_toLp (memLp_minEps_sub_partialDeriv hφ hε M p₁),
        MemLp.coeFn_toLp (memLp_minEps_sub_partialDeriv hφ hε M p₂), hd_ae] with x hsub hw1 hw2 hd
      have h1 : w1 x = minEps φ ε (M x - (partialDeriv 2 p₁.toH1).val x) := hw1
      have h2 : w2 x = minEps φ ε (M x - (partialDeriv 2 p₂.toH1).val x) := hw2
      rw [hsub, Pi.sub_apply, h1, h2, hd, ← sq_abs, ← sq_abs (_ - _)]
      have hlip := (lipschitzWith_minEps hφ hε).dist_le_mul (M x - (partialDeriv 2 p₁.toH1).val x)
        (M x - (partialDeriv 2 p₂.toH1).val x)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
      have heq : (M x - (partialDeriv 2 p₁.toH1).val x) -
          (M x - (partialDeriv 2 p₂.toH1).val x) =
          -((partialDeriv 2 p₁.toH1).val x - (partialDeriv 2 p₂.toH1).val x) := by ring
      rw [heq, abs_neg] at hlip
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    exact hnorm.trans (norm_partialDeriv_toL2_le_zeroMean 2 (p₁ - p₂))
  have hclm_le : ‖partialDerivTwoCLM_sm‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hterm2 : ‖(1 / 2 : ℝ) • ((innerSL ℝ (minEpsDiffL2 hφ hε M p₁ -
      minEpsDiffL2 hφ hε M p₂)).comp partialDerivTwoCLM_sm)‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖(innerSL ℝ (minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂)).comp
            partialDerivTwoCLM_sm‖
        ≤ ‖innerSL ℝ (minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂)‖ *
            ‖partialDerivTwoCLM_sm‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂‖ * 1 := by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left hclm_le (norm_nonneg _)
      _ ≤ ‖p₁ - p₂‖ := by simpa only [mul_one] using hw_le
  rw [hdiff]
  calc ‖innerSL ℝ (p₁ - p₂) + (1 / 2 : ℝ) •
          ((innerSL ℝ (minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂)).comp
            partialDerivTwoCLM_sm)‖
      ≤ ‖innerSL ℝ (p₁ - p₂)‖ + ‖(1 / 2 : ℝ) •
          ((innerSL ℝ (minEpsDiffL2 hφ hε M p₁ - minEpsDiffL2 hφ hε M p₂)).comp
            partialDerivTwoCLM_sm)‖ := norm_add_le _ _
    _ ≤ ‖p₁ - p₂‖ + (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by rw [innerSL_apply_norm]; gcongr
    _ = (3 / 2 : ℝ) * ‖p₁ - p₂‖ := by ring

private lemma hasDerivAt_regEnergy_along {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p h : ZeroMeanH1Dot) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ regEnergy φ ε M PV_e (p + s • h))
      (regEnergyDeriv hφ hε M PV_e (p + t • h) h) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ regEnergy φ ε M PV_e ((p + t • h) + s • h))
      (regEnergyDeriv hφ hε M PV_e (p + t • h) h) (t - t) := by
    simpa only [sub_self] using hasDerivAt_regEnergy hφ hε M PV_e (p + t • h) h
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t h0 hshift
  have hfun : (fun s : ℝ ↦ regEnergy φ ε M PV_e ((p + t • h) + (s - t) • h)) =
      fun s : ℝ ↦ regEnergy φ ε M PV_e (p + s • h) := by ext s; congr 1; module
  rw [← hfun]
  convert hcomp using 1
  · rfl
  · exact (mul_one (regEnergyDeriv hφ hε M PV_e (p + t • h) h)).symm

/-- Fréchet differentiability of `regEnergy φ ε M PV_e` at every `p ∈ mathring{H}¹`. -/
theorem hasFDerivAt_regEnergy {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    HasFDerivAt (regEnergy φ ε M PV_e) (regEnergyDeriv hφ hε M PV_e p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hquad : ∀ h : ZeroMeanH1Dot,
      ‖regEnergy φ ε M PV_e (p + h) - regEnergy φ ε M PV_e p -
          regEnergyDeriv hφ hε M PV_e p h‖ ≤ (3 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
    let g : ℝ → ℝ := fun t ↦
      regEnergy φ ε M PV_e (p + t • h) - t * regEnergyDeriv hφ hε M PV_e p h
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g
          (regEnergyDeriv hφ hε M PV_e (p + t • h) h - regEnergyDeriv hφ hε M PV_e p h)
          (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
      have ht : HasDerivAt (fun s : ℝ ↦ s * regEnergyDeriv hφ hε M PV_e p h)
          (regEnergyDeriv hφ hε M PV_e p h) t := by
        simpa using (hasDerivAt_id t).mul_const (regEnergyDeriv hφ hε M PV_e p h)
      exact ((hasDerivAt_regEnergy_along hφ hε M PV_e p h t).sub ht).hasDerivWithinAt
    have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖regEnergyDeriv hφ hε M PV_e (p + t • h) h - regEnergyDeriv hφ hε M PV_e p h‖ ≤
          (3 / 2 : ℝ) * ‖h‖ ^ 2 := fun t ht ↦ by
      rw [Real.norm_eq_abs, ← sub_apply]
      calc |(regEnergyDeriv hφ hε M PV_e (p + t • h) - regEnergyDeriv hφ hε M PV_e p) h|
          ≤ ‖regEnergyDeriv hφ hε M PV_e (p + t • h) - regEnergyDeriv hφ hε M PV_e p‖ *
              ‖h‖ := (regEnergyDeriv hφ hε M PV_e (p + t • h) -
                regEnergyDeriv hφ hε M PV_e p).le_opNorm h
        _ ≤ ((3 / 2 : ℝ) * ‖(p + t • h) - p‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (norm_regEnergyDeriv_sub_le hφ hε M PV_e (p + t • h) p) (norm_nonneg _)
        _ = (3 / 2 : ℝ) * (|t| * ‖h‖) * ‖h‖ := by
            simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ (3 / 2 : ℝ) * (1 * ‖h‖) * ‖h‖ := by
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
            gcongr
        _ = (3 / 2 : ℝ) * ‖h‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bd (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    have hdiff_eq : g 1 - g 0 = regEnergy φ ε M PV_e (p + h) - regEnergy φ ε M PV_e p -
        regEnergyDeriv hφ hε M PV_e p h := by
      simp only [g, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]; ring
    simpa [hdiff_eq] using hmvt
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ZeroMeanH1Dot) (by positivity : 0 < (2 / 3 : ℝ) * c)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  refine (hquad h).trans ?_
  have h1 : (3 / 2 : ℝ) * ‖h‖ ≤ c := by linarith
  calc (3 / 2 : ℝ) * ‖h‖ ^ 2 = ((3 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Exact Fréchet derivative equality `fderiv ℝ (regEnergy φ ε M PV_e) p = regEnergyDeriv ... p`. -/
theorem fderiv_regEnergy {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    fderiv ℝ (regEnergy φ ε M PV_e) p = regEnergyDeriv hφ hε M PV_e p :=
  (hasFDerivAt_regEnergy hφ hε M PV_e p).fderiv

/-- `regEnergy φ ε M PV_e` is Fréchet differentiable everywhere on `mathring{H}¹`. -/
theorem differentiable_regEnergy {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) : Differentiable ℝ (regEnergy φ ε M PV_e) := fun p ↦
  (hasFDerivAt_regEnergy hφ hε M PV_e p).differentiableAt

/-- Near-minimizer norm bound for `regEnergy φ ε M PV_e`. -/
theorem norm_sub_sq_le_four_mul_regEnergy_sub {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) {pStar : ZeroMeanH1Dot}
    (hpStar : ∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e pStar ≤ regEnergy φ ε M PV_e q)
    (p : ZeroMeanH1Dot) :
    ‖p - pStar‖ ^ 2 ≤ 4 * (regEnergy φ ε M PV_e p - regEnergy φ ε M PV_e pStar) := by
  have hmin : IsLocalMin (regEnergy φ ε M PV_e) pStar := Filter.Eventually.of_forall hpStar
  have hzero : fderiv ℝ (regEnergy φ ε M PV_e) pStar = 0 := hmin.fderiv_eq_zero
  have hfo := (strongConvexOn_univ_iff_firstOrder (differentiable_regEnergy hφ hε M PV_e)).1
    (strongConvexOn_regEnergy hφ hε M PV_e) pStar p
  rw [hzero, zero_apply, add_zero, norm_sub_rev] at hfo
  linarith

/-- Equivalence between `regEnergyDeriv = 0` and `regWeakSolution`. -/
theorem regEnergyDeriv_eq_zero_iff_regWeakSolution {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    regEnergyDeriv hφ hε M PV_e p = 0 ↔ regWeakSolution φ ε M PV_e p := by
  rw [ContinuousLinearMap.ext_iff, regWeakSolution_def]
  refine forall_congr' fun ψ ↦ ?_
  rw [zero_apply, regEnergyDeriv_apply]
  exact add_eq_zero_iff_eq_neg

/-- Variational equivalence: `p` is a global minimizer of `regEnergy` iff it satisfies
`regWeakSolution`. -/
theorem isGlobalMin_regEnergy_iff_regWeakSolution {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    (∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e p ≤ regEnergy φ ε M PV_e q) ↔
      regWeakSolution φ ε M PV_e p := by
  rw [← regEnergyDeriv_eq_zero_iff_regWeakSolution hφ hε]
  constructor
  · intro hp
    have hmin : IsLocalMin (regEnergy φ ε M PV_e) p := Filter.Eventually.of_forall hp
    rw [← fderiv_regEnergy hφ hε]
    exact hmin.fderiv_eq_zero
  · intro hzero q
    have hfo := (strongConvexOn_univ_iff_firstOrder (differentiable_regEnergy hφ hε M PV_e)).1
      (strongConvexOn_regEnergy hφ hε M PV_e) p q
    rw [fderiv_regEnergy hφ hε, hzero, zero_apply, add_zero] at hfo
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) / 2) * ‖p - q‖ ^ 2 := by positivity
    linarith

/-- Existence and uniqueness of the minimizer and weak solution for `regEnergy`
(`thm:regularised_PV_and_M_inv`). -/
theorem thm_regularised_PV_and_M_inv_unique {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) :
    ∃! p : ZeroMeanH1Dot,
      (∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e p ≤ regEnergy φ ε M PV_e q) ∧
        regWeakSolution φ ε M PV_e p := by
  have hbdd : BddBelow (Set.range (regEnergy φ ε M PV_e)) := by
    refine ⟨-(3 / 2 : ℝ) * ‖M‖ ^ 2 - (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 * ε ^ 2 -
        4 * ‖PV_e‖ ^ 2, ?_⟩
    rintro _ ⟨q, rfl⟩
    linarith [regEnergy_coercive hφ hε M PV_e q, sq_nonneg ‖q‖]
  let E₀ : ℝ := sInf (Set.range (regEnergy φ ε M PV_e))
  have hmin_seq : ∀ n : ℕ, ∃ q : ZeroMeanH1Dot,
      E₀ ≤ regEnergy φ ε M PV_e q ∧ regEnergy φ ε M PV_e q < E₀ + 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (lt_add_of_pos_right E₀ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      exact ⟨q, csInf_le hbdd ⟨q, rfl⟩, hq⟩
  choose p hp_ge hp_lt using hmin_seq
  let C : ℝ := max (E₀ + 1 + (3 / 2 : ℝ) * ‖M‖ ^ 2 +
      (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 * ε ^ 2 + 4 * ‖PV_e‖ ^ 2) 0
  have hp_bdd : ∀ n : ℕ, ‖p n‖ ≤ Real.sqrt (16 * C) := fun n ↦ by
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h16 : (1 / 16 : ℝ) * ‖p n‖ ^ 2 ≤ C := by
      linarith [regEnergy_coercive hφ hε M PV_e (p n), hp_lt n,
        le_max_left (E₀ + 1 + (3 / 2 : ℝ) * ‖M‖ ^ 2 +
          (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 * ε ^ 2 + 4 * ‖PV_e‖ ^ 2) 0]
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨pInf, σ, hσ_mono, hweak⟩ := exists_weak_subseq_of_bounded p hp_bdd
  have hlsc := regEnergy_weak_lsc hφ hε M PV_e (fun k ↦ p (σ k)) pInf hweak
  have h_up : Tendsto (fun k ↦ E₀ + 1 / (((σ k : ℕ) : ℝ) + 1)) atTop (𝓝 E₀) := by
    simpa using (tendsto_const_nhds (x := E₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop)
  have hlim : Tendsto (fun k ↦ regEnergy φ ε M PV_e (p (σ k))) atTop (𝓝 E₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up
      (fun k ↦ hp_ge (σ k)) (fun k ↦ (hp_lt (σ k)).le)
  rw [hlim.liminf_eq] at hlsc
  have hpInf_min : ∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e pInf ≤ regEnergy φ ε M PV_e q :=
    fun q ↦ hlsc.trans (csInf_le hbdd ⟨q, rfl⟩)
  refine ⟨pInf, ⟨hpInf_min, (isGlobalMin_regEnergy_iff_regWeakSolution hφ hε M PV_e pInf).1
    hpInf_min⟩, fun q ⟨hq_min, _⟩ ↦ ?_⟩
  have heq : regEnergy φ ε M PV_e q = regEnergy φ ε M PV_e pInf :=
    le_antisymm (hq_min pInf) (hpInf_min q)
  have hsq : ‖q - pInf‖ ^ 2 ≤ 0 := by
    linarith [norm_sub_sq_le_four_mul_regEnergy_sub hφ hε M PV_e hpInf_min q]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (q - pInf)]))

/-- Unique minimizer and regularized weak solution $p_\varepsilon^* \in \mathring{H}^1$ for
`(φ, ε, M, PV_e)`. -/
def uniqueRegWeakSolution {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) : ZeroMeanH1Dot :=
  (thm_regularised_PV_and_M_inv_unique hφ hε M PV_e).choose

/-- Characterization of `uniqueRegWeakSolution`. -/
theorem uniqueRegWeakSolution_def {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (M : L2Torus) (PV_e : HMinus1) :
    (∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e (uniqueRegWeakSolution hφ hε M PV_e) ≤
        regEnergy φ ε M PV_e q) ∧
      regWeakSolution φ ε M PV_e (uniqueRegWeakSolution hφ hε M PV_e) :=
  (thm_regularised_PV_and_M_inv_unique hφ hε M PV_e).choose_spec.1

/-- `uniqueRegWeakSolution` is a global minimizer of `regEnergy`. -/
theorem isGlobalMin_uniqueRegWeakSolution {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) :
    ∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e (uniqueRegWeakSolution hφ hε M PV_e) ≤
      regEnergy φ ε M PV_e q :=
  (uniqueRegWeakSolution_def hφ hε M PV_e).1

/-- `uniqueRegWeakSolution` satisfies `regWeakSolution`. -/
theorem regWeakSolution_uniqueRegWeakSolution {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) :
    regWeakSolution φ ε M PV_e (uniqueRegWeakSolution hφ hε M PV_e) :=
  (uniqueRegWeakSolution_def hφ hε M PV_e).2

/-- Uniqueness of `uniqueRegWeakSolution` among regularized weak solutions. -/
theorem eq_uniqueRegWeakSolution_of_regWeakSolution {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) {M : L2Torus} {PV_e : HMinus1} {p : ZeroMeanH1Dot}
    (hp : regWeakSolution φ ε M PV_e p) : p = uniqueRegWeakSolution hφ hε M PV_e :=
  (thm_regularised_PV_and_M_inv_unique hφ hε M PV_e).choose_spec.2 p
    ⟨(isGlobalMin_regEnergy_iff_regWeakSolution hφ hε M PV_e p).2 hp, hp⟩

/-- Repaired unsaturated regularized Heaviside
$H_u^\varepsilon(s) := \mathbf{1}(s \le -\varepsilon)$ (Erratum #4 replaces `s ≤ ε`). -/
def regHeavisideUnsat (ε s : ℝ) : ℝ := if s ≤ -ε then 1 else 0

/-- Definitional unfolding of `regHeavisideUnsat`. -/
theorem regHeavisideUnsat_def (ε : ℝ) :
    regHeavisideUnsat ε = fun s : ℝ ↦ if s ≤ -ε then 1 else 0 := by rfl

/-- Pointwise evaluation of `regHeavisideUnsat`. -/
@[simp] theorem regHeavisideUnsat_apply (ε s : ℝ) :
    regHeavisideUnsat ε s = if s ≤ -ε then 1 else 0 := by rfl

/-- Interface regularized Heaviside
$H_{\mathrm{int}}^\varepsilon(s) := \mathbf{1}(-\varepsilon < s < \varepsilon)$. -/
def regHeavisideInt (ε s : ℝ) : ℝ := if -ε < s ∧ s < ε then 1 else 0

/-- Definitional unfolding of `regHeavisideInt`. -/
theorem regHeavisideInt_def (ε : ℝ) :
    regHeavisideInt ε = fun s : ℝ ↦ if -ε < s ∧ s < ε then 1 else 0 := by rfl

/-- Pointwise evaluation of `regHeavisideInt`. -/
@[simp] theorem regHeavisideInt_apply (ε s : ℝ) :
    regHeavisideInt ε s = if -ε < s ∧ s < ε then 1 else 0 := by rfl

/-- Exact decomposition
$\min_\varepsilon(s) = s H_u^\varepsilon(s) + F_\varepsilon(s) H_{\mathrm{int}}^\varepsilon(s)$
for any centered mollifier $\varphi$ and $\varepsilon > 0$. -/
theorem minEps_eq_regHeaviside {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (s : ℝ) :
    minEps φ ε s = s * regHeavisideUnsat ε s + FEps φ ε s * regHeavisideInt ε s := by
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  rw [regHeavisideUnsat_apply, regHeavisideInt_apply]
  rcases le_or_gt s (-ε) with h1 | h1
  · have hnot : ¬(-ε < s ∧ s < ε) := fun h ↦ not_lt.2 h1 h.1
    rw [minEps_eq_self_of_le_neg hφ hε h1]; simp only [h1, hnot, ↓reduceIte]; ring
  · rcases lt_or_ge s ε with h2 | h2
    · have hnot : ¬s ≤ -ε := not_le.2 h1
      rw [minEps_eq_FEps_of_centered hφ hε s]; simp only [hnot, h1, h2, and_self, ↓reduceIte]; ring
    · have hnot1 : ¬s ≤ -ε := by linarith
      have hnot2 : ¬(-ε < s ∧ s < ε) := fun h ↦ (not_le.2 h.2) h2
      rw [minEps_eq_zero_of_le hstd hε h2]; simp only [hnot1, hnot2, ↓reduceIte]; ring

/-- Equivalence between `regWeakSolution` and the repaired regularized Heaviside weak equation
\eqref{eq:regularised_PV_and_M_inv_with_Heavisides} (`= -PV_e`). -/
theorem regWeakSolution_heaviside_iff {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    regWeakSolution φ ε M PV_e p ↔
      ∀ ψ : ZeroMeanH1Dot,
        (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3,
            ((M x - (partialDeriv 2 p.toH1).val x) *
                regHeavisideUnsat ε (M x - (partialDeriv 2 p.toH1).val x) +
              FEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
                regHeavisideInt ε (M x - (partialDeriv 2 p.toH1).val x)) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ := by
  simp_rw [regWeakSolution_def, minEps_eq_regHeaviside hφ hε]

/-- Repaired full statement of `thm:regularised_PV_and_M_inv` (incorporating Erratum #4). -/
theorem thm_regularised_PV_and_M_inv {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) :
    (∀ p ψ : ZeroMeanH1Dot,
      HasDerivAt (fun t : ℝ ↦ regEnergy φ ε M PV_e (p + t • ψ))
        ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure + PV_e ψ) 0) ∧
    (∃! p : ZeroMeanH1Dot,
      (∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e p ≤ regEnergy φ ε M PV_e q) ∧
        regWeakSolution φ ε M PV_e p ∧
        (∀ ψ : ZeroMeanH1Dot,
          (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
            (1 / 2 : ℝ) * ∫ x : T3,
              ((M x - (partialDeriv 2 p.toH1).val x) *
                  regHeavisideUnsat ε (M x - (partialDeriv 2 p.toH1).val x) +
                FEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
                  regHeavisideInt ε (M x - (partialDeriv 2 p.toH1).val x)) *
              (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ)) := by
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  refine ⟨fun p ψ ↦ by
    simpa only [regEnergyDeriv_apply hstd hε M PV_e p ψ] using
      hasDerivAt_regEnergy hstd hε M PV_e p ψ, ?_⟩
  obtain ⟨p, hp, hu⟩ := thm_regularised_PV_and_M_inv_unique hstd hε M PV_e
  exact ⟨p, ⟨hp.1, hp.2, (regWeakSolution_heaviside_iff hφ hε M PV_e p).1 hp.2⟩,
    fun q hq ↦ hu q ⟨hq.1, hq.2.1⟩⟩

end Papers.arxiv_2301_07611

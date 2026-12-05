module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_02698.NegativeOrder
public import Papers.arxiv_2312_02698.PositiveOrder

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Independence.Integration

/-!
# Poincaré Distributions on the Upper Half-Plane

Density, probability measure, half-line characteristic function (`prop:half-char-Poincare`), and
exponential moment integrability (`lem:exp-integrability`) for Section 5.3 (`main.tex:899-929`,
`1006-1016`) of *Power means of random variables and characterizations of distributions via
fractional calculus* (`arXiv:2312.02698`).

## Main declarations

- `PoincareParam`, `PoincareParam.D`, `PoincareParam.mean`: parameter space
  `\Theta = \{(a, b, c) \in \mathbb{R}^3 : a > 0, c > 0, a c - b^2 > 0\}`, discriminant
  `D = \sqrt{a c - b^2}`, and mean `-\frac{b}{a} + \frac{D}{a} i \in \mathbb{H}`.
- `poincareDensity`, `poincareMeasure`, `poincareMeasure_apply`, `poincareMeasure_upperHalfPlane`:
  density `p_\theta(x, y) = \frac{D \exp(2D)}{\pi} \exp(-\frac{a(x^2+y^2)+2bx+c}{y}) y^{-2}` on
  `\mathbb{H}` and associated probability measure on `\mathbb{C}`.
- `halfCharFun_poincare` (Proposition 5.3):
  `E[\exp(i t Z)] = \exp(-i \frac{b}{a} t - \frac{D}{a} t)` for `t \ge 0`.
- `integrable_exp_norm_poincare` (Lemma 5.5): `E[\exp(t |Z|)] < \infty` for some `t > 0`.
- `expect_cpow_poincare` (Theorem 5.4 (i)): `E[Z^p] = (-\frac{b}{a} + \frac{D}{a} i)^p` for
  `p \ne 0`.
- `integrable_exp_norm_cpow_poincare` (Theorem 5.4 (ii)): `E[\exp(t |Z|^p)] < \infty` for `t > 0`
  and `0 < |p| < 1`.
- `expect_powerMean_poincare` (Theorem 5.4 (iii)):
  `E[(\frac{1}{n} \sum_{j=1}^n Z_j^p)^{1/p}] = -\frac{b}{a} + \frac{D}{a} i` for `n \ge 2` and
  `0 < |p| \le 1`.

## Source correspondence

- Proposition 5.3 (`main.tex:914-929`, `prop:half-char-Poincare`): `halfCharFun_poincare`.
- Lemma 5.5 (`main.tex:1006-1016`, `lem:exp-integrability`): `integrable_exp_norm_poincare`.
- Theorem 5.4 (`main.tex:932-1048`, `thm:Poincare`): `expect_cpow_poincare`,
  `integrable_exp_norm_cpow_poincare`, `expect_powerMean_poincare`.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### Parameter space, density, and probability measure (`main.tex:901-907`) -/

/-- Parameter space `\Theta = \{(a, b, c) \in \mathbb{R}^3 : a > 0, c > 0, a c - b^2 > 0\}` of the
Poincaré distribution on the upper half-plane (`main.tex:905-907`). -/
structure PoincareParam where
  /-- Quadratic-term scale parameter `a > 0`. -/
  a : ℝ
  /-- Linear-term shift parameter `b \in \mathbb{R}`. -/
  b : ℝ
  /-- Constant-term scale parameter `c > 0`. -/
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  hdet : 0 < a * c - b ^ 2

namespace PoincareParam

/-- Discriminant `D = \sqrt{a c - b^2} > 0` (`main.tex:907`). -/
noncomputable def D (θ : PoincareParam) : ℝ :=
  Real.sqrt (θ.a * θ.c - θ.b ^ 2)

theorem D_pos (θ : PoincareParam) : 0 < θ.D :=
  Real.sqrt_pos.mpr θ.hdet

theorem D_sq (θ : PoincareParam) : θ.D ^ 2 = θ.a * θ.c - θ.b ^ 2 :=
  Real.sq_sqrt θ.hdet.le

/-- Complex mean parameter `-\frac{b}{a} + \frac{D}{a} i \in \mathbb{H}` (`main.tex:938, 943`). -/
noncomputable def mean (θ : PoincareParam) : ℂ :=
  ((-θ.b / θ.a : ℝ) : ℂ) + ((θ.D / θ.a : ℝ) : ℂ) * I

theorem mean_def (θ : PoincareParam) :
    θ.mean = ((-θ.b / θ.a : ℝ) : ℂ) + ((θ.D / θ.a : ℝ) : ℂ) * I := by
  unfold PoincareParam.mean
  rfl

theorem mean_mem_upperHalfPlane (θ : PoincareParam) : θ.mean ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff]
  dsimp [mean]
  simp [div_pos θ.D_pos θ.ha]

end PoincareParam

/-- Unnormalized Poincaré density kernel
`y^{-2} \exp(-(a(x^2 + y^2) + 2bx + c)/y) \mathbf{1}_{y > 0}` on `\mathbb{C}` (`main.tex:905`). -/
noncomputable def poincareKernel (a b c : ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then
    Real.exp (-(a * (z.re ^ 2 + z.im ^ 2) + 2 * b * z.re + c) / z.im) / z.im ^ 2
  else 0

theorem poincareKernel_def (a b c : ℝ) (z : ℂ) :
    poincareKernel a b c z =
      if 0 < z.im then
        Real.exp (-(a * (z.re ^ 2 + z.im ^ 2) + 2 * b * z.re + c) / z.im) / z.im ^ 2
      else 0 := by
  unfold poincareKernel; rfl

private lemma poincareKernel_nonneg (a b c : ℝ) (z : ℂ) : 0 ≤ poincareKernel a b c z := by
  dsimp [poincareKernel]
  split_ifs <;> positivity

private lemma poincareKernel_pos_of_mem {a b c : ℝ} {z : ℂ} (hz : z ∈ upperHalfPlane) :
    0 < poincareKernel a b c z := by
  have him : 0 < z.im := mem_upperHalfPlane_iff.mp hz
  dsimp [poincareKernel]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h him))]
  positivity

@[fun_prop]
private lemma measurable_poincareKernel (a b c : ℝ) : Measurable (poincareKernel a b c) := by
  unfold poincareKernel
  refine Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable) ?_
    measurable_const
  fun_prop

/-- Probability density function of the Poincaré distribution with parameter `\theta = (a, b, c)`
on `\mathbb{H}` (`main.tex:902-904`):
`p_\theta(x + i y) = \frac{D \exp(2D)}{\pi} \exp\left(-\frac{a(x^2+y^2)+2bx+c}{y}\right) y^{-2}`
for `y > 0`, and `0` otherwise. -/
noncomputable def poincareDensity (θ : PoincareParam) (z : ℂ) : ℝ :=
  (θ.D * Real.exp (2 * θ.D) / Real.pi) * poincareKernel θ.a θ.b θ.c z

theorem poincareDensity_def (θ : PoincareParam) (z : ℂ) :
    poincareDensity θ z =
      (θ.D * Real.exp (2 * θ.D) / Real.pi) * poincareKernel θ.a θ.b θ.c z := by
  unfold poincareDensity; rfl

theorem poincareDensity_nonneg (θ : PoincareParam) (z : ℂ) : 0 ≤ poincareDensity θ z :=
  mul_nonneg (by have := θ.D_pos; positivity) (poincareKernel_nonneg θ.a θ.b θ.c z)

theorem poincareDensity_pos_of_mem (θ : PoincareParam) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    0 < poincareDensity θ z :=
  mul_pos (by have := θ.D_pos; positivity) (poincareKernel_pos_of_mem hz)

theorem poincareDensity_eq_zero_of_im_nonpos (θ : PoincareParam) {z : ℂ} (hz : z.im ≤ 0) :
    poincareDensity θ z = 0 := by
  simp [poincareDensity, poincareKernel, not_lt.mpr hz]

@[fun_prop]
theorem measurable_poincareDensity (θ : PoincareParam) : Measurable (poincareDensity θ) := by
  unfold poincareDensity; fun_prop

/-! ### One-dimensional and two-dimensional Gaussian / inverse-Gaussian integrals -/

private lemma integrableOn_rpow_neg_two_mul_exp_neg_sub_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2)))
      (Ioi (0 : ℝ)) := by
  let C : ℝ := Real.exp (2 * α * β) / min 1 (β ^ 2)
  have hmin_pos : 0 < min 1 (β ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hβ)
  have hbase : IntegrableOn (fun s : ℝ ↦ (C * Real.pi) * ProbabilityTheory.cauchyPDFReal 0 1 s)
      (Ioi (0 : ℝ)) :=
    ((ProbabilityTheory.integrable_cauchyPDFReal 0).const_mul (C * Real.pi)).integrableOn
  refine hbase.mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ProbabilityTheory.cauchyPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, one_pow]
  have h1 : -((α * s - β / s) ^ 2) ≤ 2 * α * β - β ^ 2 / s ^ 2 := by
    have hsq : 0 ≤ α ^ 2 * s ^ 2 := by positivity
    have heq : -((α * s - β / s) ^ 2) = 2 * α * β - α ^ 2 * s ^ 2 - β ^ 2 / s ^ 2 := by
      field_simp [hs.ne']; ring
    linarith
  have h2 : 1 + β ^ 2 / s ^ 2 ≤ Real.exp (β ^ 2 / s ^ 2) := by
    linarith [Real.add_one_le_exp (β ^ 2 / s ^ 2)]
  have h3 : (min 1 (β ^ 2)) * (1 + s ^ 2) ≤ s ^ 2 * Real.exp (β ^ 2 / s ^ 2) := by
    calc
      (min 1 (β ^ 2)) * (1 + s ^ 2)
          = min 1 (β ^ 2) * s ^ 2 + min 1 (β ^ 2) * 1 := by ring
      _ ≤ 1 * s ^ 2 + β ^ 2 * 1 := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ = s ^ 2 * (1 + β ^ 2 / s ^ 2) := by field_simp [hs.ne']
      _ ≤ s ^ 2 * Real.exp (β ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
  have h4 : s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2)) ≤ C / (1 + s ^ 2) := by
    rw [Real.rpow_neg hs.le]
    norm_cast
    dsimp [C]
    rw [div_div, le_div_iff₀ (mul_pos hmin_pos (by positivity))]
    calc
      (s ^ 2)⁻¹ * Real.exp (-((α * s - β / s) ^ 2)) * (min 1 (β ^ 2) * (1 + s ^ 2))
          ≤ (s ^ 2)⁻¹ * Real.exp (2 * α * β - β ^ 2 / s ^ 2) *
              (s ^ 2 * Real.exp (β ^ 2 / s ^ 2)) := by
            gcongr
      _ = Real.exp (2 * α * β) := by
            rw [Real.exp_sub]
            field_simp [hs.ne', (Real.exp_pos (β ^ 2 / s ^ 2)).ne']
  calc
    s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2)) ≤ C / (1 + s ^ 2) := h4
    _ = C * Real.pi * (Real.pi⁻¹ * 1 * (s ^ 2 + 1)⁻¹) := by
          field_simp [Real.pi_ne_zero, (show s ^ 2 + 1 ≠ 0 by positivity)]
          ring

private lemma integral_rpow_neg_three_halves_mul_exp_neg_add_div
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ y : ℝ in Ioi (0 : ℝ), y ^ (-(3 / 2 : ℝ)) * Real.exp (-A * y - B / y)) =
      Real.sqrt (Real.pi / B) * Real.exp (-2 * Real.sqrt (A * B)) := by
  let α : ℝ := Real.sqrt A
  let β : ℝ := Real.sqrt B
  have hα : 0 < α := Real.sqrt_pos.mpr hA
  have hβ : 0 < β := Real.sqrt_pos.mpr hB
  have hα2 : α ^ 2 = A := Real.sq_sqrt hA.le
  have hβ2 : β ^ 2 = B := Real.sq_sqrt hB.le
  have h_sq_image : (fun s : ℝ ↦ s ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun hy ↦ ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩⟩
    rintro ⟨s, hs, rfl⟩
    exact sq_pos_of_pos hs
  have h_sq_inj : InjOn (fun s : ℝ ↦ s ^ 2) (Ioi (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [mem_Ioi] at hs₁ hs₂
    nlinarith
  have h_step1 :
      (∫ y : ℝ in Ioi (0 : ℝ), y ^ (-(3 / 2 : ℝ)) * Real.exp (-A * y - B / y)) =
        (2 * Real.exp (-2 * α * β)) *
          ∫ s : ℝ in Ioi (0 : ℝ), s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2)) := by
    nth_rw 1 [← h_sq_image]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun s _ ↦ (hasDerivAt_pow 2 s).hasDerivWithinAt) h_sq_inj
        (fun y : ℝ ↦ y ^ (-(3 / 2 : ℝ)) * Real.exp (-A * y - B / y))]
    have hmul :
        (2 * Real.exp (-2 * α * β)) *
          (∫ s : ℝ in Ioi (0 : ℝ), s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2))) =
        ∫ s : ℝ in Ioi (0 : ℝ),
          (2 * Real.exp (-2 * α * β)) * (s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2))) :=
      (integral_const_mul _ _).symm
    rw [hmul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have h2s : |(2 : ℝ) * s| = 2 * s := abs_of_pos (by positivity)
    norm_num only
    rw [pow_one, h2s, smul_eq_mul]
    have hpow : (s ^ 2) ^ (-(3 / 2 : ℝ)) = s ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1; norm_num
    have hs_pow : s * s ^ (-(3 : ℝ)) = s ^ (-(2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs]
      congr 1; norm_num
    have hexp_eq :
        -A * s ^ 2 - B / s ^ 2 = -2 * α * β + -((α * s - β / s) ^ 2) := by
      rw [← hα2, ← hβ2]
      field_simp [hs.ne']
      ring
    rw [hpow, hexp_eq, Real.exp_add]
    calc
      (2 * s) * (s ^ (-(3 : ℝ)) * (Real.exp (-2 * α * β) * Real.exp (-((α * s - β / s) ^ 2))))
          = (2 * Real.exp (-2 * α * β)) *
              ((s * s ^ (-(3 : ℝ))) * Real.exp (-((α * s - β / s) ^ 2))) := by ring
      _ = (2 * Real.exp (-2 * α * β)) *
            (s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2))) := by rw [hs_pow]
  let J₁ : ℝ := ∫ s : ℝ in Ioi (0 : ℝ), s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2))
  let J₂ : ℝ := ∫ r : ℝ in Ioi (0 : ℝ), Real.exp (-((α * r - β / r) ^ 2))
  have h_inv_image : (fun r : ℝ ↦ (β / α) * r⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun hs ↦ ⟨(β / α) * s⁻¹, by positivity, by field_simp [hα.ne', hβ.ne', hs.ne']⟩⟩
    rintro ⟨r, hr, rfl⟩
    positivity
  have h_inv_inj : InjOn (fun r : ℝ ↦ (β / α) * r⁻¹) (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [mem_Ioi] at hr₁ hr₂
    have h1 : r₁⁻¹ = r₂⁻¹ := mul_left_cancel₀ (div_ne_zero hβ.ne' hα.ne') heq
    exact inv_injective h1
  have h_symm : β * J₁ = α * J₂ := by
    have h_chg : J₁ = (α / β) * J₂ := by
      dsimp [J₁, J₂]
      nth_rw 1 [← h_inv_image]
      rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun r (hr : 0 < r) ↦ ((hasDerivAt_inv hr.ne').const_mul (β / α)).hasDerivWithinAt)
          h_inv_inj (fun s : ℝ ↦ s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2)))]
      have hmul2 :
          (α / β) * ∫ r : ℝ in Ioi (0 : ℝ), Real.exp (-((α * r - β / r) ^ 2)) =
          ∫ r : ℝ in Ioi (0 : ℝ), (α / β) * Real.exp (-((α * r - β / r) ^ 2)) :=
        (integral_const_mul _ _).symm
      rw [hmul2]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have habs : |(β / α) * -(r ^ 2)⁻¹| = (β / α) * (r ^ 2)⁻¹ := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      rw [habs, smul_eq_mul]
      have hr_pow : ((β / α) * r⁻¹) ^ (-(2 : ℝ)) = (α / β) ^ 2 * r ^ 2 := by
        rw [Real.rpow_neg (by positivity)]
        norm_cast
        field_simp [hα.ne', hβ.ne', hr.ne']
      have harg : α * ((β / α) * r⁻¹) - β / ((β / α) * r⁻¹) = -(α * r - β / r) := by
        field_simp [hα.ne', hβ.ne', hr.ne']
        ring
      rw [hr_pow, harg, neg_sq]
      field_simp [hα.ne', hβ.ne', hr.ne']
    rw [h_chg]
    field_simp [hβ.ne']
  let φ : ℝ → ℝ := fun s ↦ α * s - β * s⁻¹
  let φ' : ℝ → ℝ := fun s ↦ α + β * s ^ (-(2 : ℝ))
  have hφ_hasDeriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' s) s := by
    intro s (hs : 0 < s)
    dsimp [φ, φ']
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x - β * x⁻¹) (α * 1 - β * -(s ^ 2)⁻¹) s :=
      ((hasDerivAt_id s).const_mul α).sub ((hasDerivAt_inv hs.ne').const_mul β)
    refine h1.congr_deriv ?_
    rw [Real.rpow_neg hs.le]
    norm_cast
    ring
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s :=
    fun s hs ↦ (hφ_hasDeriv s hs).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_).injOn
    · intro s (hs : 0 < s)
      exact ((continuousAt_const.mul continuousAt_id).sub
        (continuousAt_const.mul (continuousAt_inv₀ hs.ne'))).continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hpos : 0 < φ' s := by
        dsimp [φ']
        have : 0 < s := hs
        positivity
      rwa [(hφ_hasDeriv s hs).deriv]
  have hφ_image : φ '' Ioi (0 : ℝ) = univ := by
    ext u
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    let Δ : ℝ := u ^ 2 + 4 * α * β
    have hΔ : 0 < Δ := by dsimp [Δ]; positivity
    let s : ℝ := (u + Real.sqrt Δ) / (2 * α)
    have hs_pos : 0 < s := by
      have habs_lt : |u| < Real.sqrt Δ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) (by dsimp [Δ]; nlinarith)
      have hu_gt : -Real.sqrt Δ < u := neg_lt_of_abs_lt habs_lt
      have hu_pos : 0 < u + Real.sqrt Δ := by linarith
      dsimp [s]; positivity
    refine ⟨s, hs_pos, ?_⟩
    have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
    have hquad : α * s ^ 2 - u * s - β = 0 := by
      dsimp [s]
      have h1 : (u + Real.sqrt Δ) ^ 2 = u ^ 2 + 2 * u * Real.sqrt Δ + Real.sqrt Δ ^ 2 := by ring
      rw [div_pow, h1, hsq_Δ]
      dsimp [Δ]
      field_simp [hα.ne']
      ring
    dsimp [φ]
    field_simp [hs_pos.ne']
    linarith
  have h_sum_eq : (2 * β) * J₁ = Real.sqrt Real.pi := by
    have h_int1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-((α * s - β / s) ^ 2))) (Ioi (0 : ℝ)) := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < α ^ 2)).const_mul
        (Real.exp (2 * α * β))).integrableOn.mono' (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ β ^ 2 / s ^ 2 := by positivity
      have heq : -((α * s - β / s) ^ 2) = 2 * α * β - α ^ 2 * s ^ 2 - β ^ 2 / s ^ 2 := by
        field_simp [hs.ne']; ring
      linarith
    have h_int2 :
        IntegrableOn (fun s : ℝ ↦ s ^ (-(2 : ℝ)) * Real.exp (-((α * s - β / s) ^ 2)))
          (Ioi (0 : ℝ)) :=
      integrableOn_rpow_neg_two_mul_exp_neg_sub_sq hα hβ
    have h_comb : (2 * β) * J₁ = ∫ s : ℝ in Ioi (0 : ℝ), φ' s * Real.exp (-(φ s ^ 2)) := by
      have heq1 : (2 * β) * J₁ = α * J₂ + β * J₁ := by linarith [h_symm]
      rw [heq1]
      dsimp [J₁, J₂, φ, φ']
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h_int1.const_mul α)
        (h_int2.const_mul β)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [div_eq_mul_inv]
      ring
    have h_sub_gauss :
        (∫ s : ℝ in Ioi (0 : ℝ), φ' s * Real.exp (-(φ s ^ 2))) =
          ∫ u : ℝ, Real.exp (-1 * u ^ 2) := by
      have h_img := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hφ_deriv hφ_inj (fun u : ℝ ↦ Real.exp (-1 * u ^ 2))
      rw [hφ_image, setIntegral_univ] at h_img
      rw [h_img]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hpos : 0 < φ' s := by dsimp [φ']; positivity
      rw [abs_of_pos hpos, smul_eq_mul]
      ring_nf
    rw [h_comb, h_sub_gauss, integral_gaussian 1, div_one]
  have hJ1 : J₁ = Real.sqrt Real.pi / (2 * β) := by
    field_simp [hβ.ne'] at h_sum_eq ⊢
    linarith
  rw [h_step1]
  dsimp [J₁] at hJ1
  rw [hJ1]
  have hsqrt_div : Real.sqrt (Real.pi / B) = Real.sqrt Real.pi / β := by
    dsimp [β]
    exact Real.sqrt_div Real.pi_pos.le B
  have hsqrt_mul : Real.sqrt (A * B) = α * β := Real.sqrt_mul hA.le B
  rw [hsqrt_div, hsqrt_mul]
  field_simp [hβ.ne']

private lemma integrable_and_integral_poincareKernel_halfChar {a b c t : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) (ht : 0 ≤ t) :
    Integrable
        (fun z : ℂ ↦ Complex.exp (I * (t : ℂ) * z) * ((poincareKernel a b c z : ℝ) : ℂ))
        volume ∧
      (∫ z : ℂ, Complex.exp (I * (t : ℂ) * z) * ((poincareKernel a b c z : ℝ) : ℂ)) =
        ((Real.pi / Real.sqrt (a * c - b ^ 2) : ℝ) : ℂ) *
          Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
            ((Real.sqrt (a * c - b ^ 2) / a : ℝ) : ℂ) * (t : ℂ) -
            ((2 * Real.sqrt (a * c - b ^ 2) : ℝ) : ℂ)) := by
  let D₀ : ℝ := Real.sqrt (a * c - b ^ 2)
  have hD₀ : 0 < D₀ := Real.sqrt_pos.mpr hdet
  have hD₀2 : D₀ ^ 2 = a * c - b ^ 2 := Real.sq_sqrt hdet.le
  let f2 : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (I * (t : ℂ) * ((p.2 : ℂ) + (p.1 : ℂ) * I)) *
      ((poincareKernel a b c ((p.2 : ℂ) + (p.1 : ℂ) * I) : ℝ) : ℂ)
  have hf2_meas : Measurable f2 := by
    dsimp [f2]; fun_prop
  have h_inner_x : ∀ y : ℝ, 0 < y →
      (∫ x : ℝ, f2 (y, x)) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
          Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
          (((y ^ (-(3 / 2 : ℝ)) *
            Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * y - (D₀ ^ 2 / a) / y) : ℝ) : ℂ)) := by
    intro y hy
    have h_compl : ∀ x : ℝ,
        -(a * (x ^ 2 + y ^ 2) + 2 * b * x + c) / y =
          -(a * y + (D₀ ^ 2 / a) / y) + -(a / y) * (x + b / a) ^ 2 := by
      intro x
      rw [hD₀2]
      field_simp [ha.ne', hy.ne']
      ring
    have h_shift :
        (∫ x : ℝ, f2 (y, x)) =
          (Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
            ((t * y + a * y + (D₀ ^ 2 / a) / y : ℝ) : ℂ)) *
            (((y ^ (-(2 : ℝ)) : ℝ) : ℂ))) *
          ∫ u : ℝ, Complex.exp (I * (t : ℂ) * (u : ℂ)) *
            Complex.exp (-(((a / y : ℝ) : ℂ)) * (u : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      have hcongr :
          (fun u : ℝ ↦
            (Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
              ((t * y + a * y + (D₀ ^ 2 / a) / y : ℝ) : ℂ)) *
              (((y ^ (-(2 : ℝ)) : ℝ) : ℂ))) *
            (Complex.exp (I * (t : ℂ) * (u : ℂ)) *
              Complex.exp (-(((a / y : ℝ) : ℂ)) * (u : ℂ) ^ 2))) =
          fun u : ℝ ↦ f2 (y, u + (-b / a)) := by
        ext u
        dsimp [f2]
        have him_eq : (((u + -b / a : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
        have hre_eq : (((u + -b / a : ℝ) : ℂ) + (y : ℂ) * I).re = u + -b / a := by simp
        simp only [poincareKernel, him_eq, hre_eq, hy, ↓reduceIte]
        rw [h_compl (u + -b / a), Real.exp_add]
        have hu_shift : u + -b / a + b / a = u := by ring
        rw [hu_shift]
        have hy_pow : ((y ^ 2 : ℝ)⁻¹ : ℂ) = ((y ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
          rw [Real.rpow_neg hy.le]; norm_cast
        push_cast
        rw [← hy_pow]
        have hexp_all :
            Complex.exp (-I * (b / a) * t - (t * y + a * y + D₀ ^ 2 / a / y)) *
              (Complex.exp (I * t * u) * Complex.exp (-(a / y) * u ^ 2)) =
            Complex.exp (I * t * (u + -b / a + y * I)) *
              (Complex.exp (-(a * y + D₀ ^ 2 / a / y)) * Complex.exp (-(a / y) * u ^ 2)) := by
          simp only [← Complex.exp_add]
          congr 1
          have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
          calc
            -I * (b / a) * t - (t * y + a * y + D₀ ^ 2 / a / y) + (I * t * u + -(a / y) * u ^ 2)
                = I * t * (u + -b / a) + (I * I) * (t * y) +
                    (-(a * y + D₀ ^ 2 / a / y) + -(a / y) * u ^ 2) := by
                  rw [hI2]; ring
            _ = I * t * (u + -b / a + y * I) +
                  (-(a * y + D₀ ^ 2 / a / y) + -(a / y) * u ^ 2) := by ring
        calc
          Complex.exp (-I * (b / a) * t - (t * y + a * y + D₀ ^ 2 / a / y)) *
              ((y ^ 2 : ℝ) : ℂ)⁻¹ * (Complex.exp (I * t * u) * Complex.exp (-(a / y) * u ^ 2))
              = (Complex.exp (-I * (b / a) * t - (t * y + a * y + D₀ ^ 2 / a / y)) *
                  (Complex.exp (I * t * u) * Complex.exp (-(a / y) * u ^ 2))) *
                  ((y ^ 2 : ℝ) : ℂ)⁻¹ := by ring
          _ = Complex.exp (I * t * (u + -b / a + y * I)) *
                ((Complex.exp (-(a * y + D₀ ^ 2 / a / y)) * Complex.exp (-(a / y) * u ^ 2)) /
                  ((y ^ 2 : ℝ) : ℂ)) := by
                rw [hexp_all]; simp only [div_eq_mul_inv]; ring
          _ = Complex.exp (I * t * (u + -b / a + y * I)) *
                ((Complex.exp (-(a * y + D₀ ^ 2 / a / y)) * Complex.exp (-(a / y) * u ^ 2)) /
                  (y : ℂ) ^ 2) := by
                rw [Complex.ofReal_pow]
      rw [hcongr]
      exact (integral_add_right_eq_self (fun x : ℝ ↦ f2 (y, x)) (-b / a)).symm
    have hgauss := fourierIntegral_gaussian
      (b := ((a / y : ℝ) : ℂ)) (by simp [div_pos ha hy]) (t : ℂ)
    rw [h_shift, hgauss]
    have hcpow_half :
        ((Real.pi : ℂ) / ((a / y : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * ((y : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) := by
      have hdiv_eq : (Real.pi : ℂ) / ((a / y : ℝ) : ℂ) =
          (((Real.pi / a) * y : ℝ) : ℂ) := by push_cast; field_simp [ha.ne', hy.ne']
      have hcast_half : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv_eq, hcast_half, ← Complex.ofReal_cpow (by positivity),
        Real.mul_rpow (by positivity) hy.le, ← Real.sqrt_eq_rpow,
        Complex.ofReal_mul, Complex.ofReal_cpow hy.le]
    rw [hcpow_half]
    have hy_comb :
        ((y ^ (-(2 : ℝ)) : ℝ) : ℂ) * (y : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
          ((y ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul, ← Real.rpow_add hy]
      congr 2; norm_num
    have hexp_comb :
        Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
            ((t * y + a * y + (D₀ ^ 2 / a) / y : ℝ) : ℂ)) *
          Complex.exp (-(t : ℂ) ^ 2 / (4 * ((a / y : ℝ) : ℂ))) =
        Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
          ((Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * y - (D₀ ^ 2 / a) / y) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [ha.ne', hy.ne']
      ring
    calc
      Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
            ((t * y + a * y + (D₀ ^ 2 / a) / y : ℝ) : ℂ)) *
          ((y ^ (-(2 : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (y : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) ^ 2 / (4 * ((a / y : ℝ) : ℂ))))
          = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
              (Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
                ((t * y + a * y + (D₀ ^ 2 / a) / y : ℝ) : ℂ)) *
                Complex.exp (-(t : ℂ) ^ 2 / (4 * ((a / y : ℝ) : ℂ)))) *
              (((y ^ (-(2 : ℝ)) : ℝ) : ℂ) * (y : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) := by ring
      _ = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
            Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
            ((y ^ (-(3 / 2 : ℝ)) *
              Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * y - (D₀ ^ 2 / a) / y) : ℝ) : ℂ) := by
          rw [hexp_comb, hy_comb]; push_cast; ring
  let g_y0 : ℝ → ℝ := fun y ↦
    if 0 < y then
      Real.sqrt (Real.pi / a) *
        (y ^ (-(3 / 2 : ℝ)) * Real.exp (-a * y - (D₀ ^ 2 / a) / y))
    else 0
  have hgy0_meas : Measurable g_y0 :=
    Measurable.ite measurableSet_Ioi
      (measurable_const.mul ((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_id).sub
          (measurable_const.div measurable_id)))))
      measurable_const
  have hgy0_int : Integrable g_y0 volume := by
    let B : ℝ := D₀ ^ 2 / a
    have hB : 0 < B := div_pos (sq_pos_of_pos hD₀) ha
    have h_Ioc : IntegrableOn g_y0 (Ioc (0 : ℝ) 1) := by
      refine (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)
        (C := 2 * Real.sqrt (Real.pi / a) / B ^ 2)).mono' hgy0_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
      have hy0 : 0 < y := hy.1
      simp only [g_y0, hy0, ↓reduceIte]
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (B / y) ^ 2 ≤ 2 * Real.exp (B / y) := by
        have htaylor := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ B / y) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at htaylor
        have hnonneg : 0 ≤ B / y := by positivity
        linarith
      have h2 : B ^ 2 ≤ 2 * (y ^ 2 * Real.exp (B / y)) := by
        have hdiv_le : B ^ 2 / y ^ 2 ≤ 2 * Real.exp (B / y) := by
          have hdiv : (B / y) ^ 2 = B ^ 2 / y ^ 2 := div_pow B y 2
          linarith
        rw [div_le_iff₀ (sq_pos_of_pos hy0)] at hdiv_le
        linarith
      have h3 : y ^ (-(3 / 2 : ℝ)) * Real.exp (-a * y - B / y) ≤ 2 / B ^ 2 := by
        have hexp_le : Real.exp (-a * y - B / y) ≤ Real.exp (-B / y) := by
          refine Real.exp_le_exp.mpr ?_
          have hnonneg : 0 ≤ a * y := by positivity
          rw [neg_mul, neg_div, ← zero_sub (B / y)]
          exact sub_le_sub_right (neg_nonpos.mpr hnonneg) (B / y)
        have hy_le1 : y ^ ((1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one hy0.le hy.2 (by norm_num)
        calc
          y ^ (-(3 / 2 : ℝ)) * Real.exp (-a * y - B / y)
              ≤ y ^ (-(3 / 2 : ℝ)) * Real.exp (-B / y) :=
                mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hy0.le _)
          _ = (2 * y ^ ((1 / 2 : ℝ))) / (2 * (y ^ 2 * Real.exp (B / y))) := by
                have hsplit : y ^ (-(3 / 2 : ℝ)) = y ^ ((1 / 2 : ℝ)) * (y ^ 2)⁻¹ := by
                  rw [← Real.rpow_natCast, ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0]
                  congr 1; norm_num
                rw [hsplit, neg_div, Real.exp_neg]
                ring
          _ ≤ 2 / B ^ 2 :=
                div_le_div₀ zero_le_two (by linarith) (sq_pos_of_pos hB) h2
      calc
        Real.sqrt (Real.pi / a) * (y ^ (-(3 / 2 : ℝ)) * Real.exp (-a * y - B / y))
            ≤ Real.sqrt (Real.pi / a) * (2 / B ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (Real.pi / a) / B ^ 2 := by ring
    have h_Ioi : IntegrableOn g_y0 (Ioi (1 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul
        (Real.sqrt (Real.pi / a))).mono' hgy0_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_)
      have hy0 : 0 < y := zero_lt_one.trans hy
      simp only [g_y0, hy0, ↓reduceIte]
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_le1 : Real.exp (-a * y - B / y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ a * y := by positivity
        have h2 : 0 ≤ B / y := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _) hexp_le1) (Real.sqrt_nonneg _)
    have h_Ioi0 : IntegrableOn g_y0 (Ioi (0 : ℝ)) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact h_Ioc.union h_Ioi
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ h_Ioi0
    exact (integrableOn_zero).congr_fun
      (fun y (hy : y ≤ 0) ↦ by simp [g_y0, not_lt.mpr hy]) measurableSet_Iic
  let g_y : ℝ → ℝ := fun y ↦
    if 0 < y then
      Real.sqrt (Real.pi / a) *
        (y ^ (-(3 / 2 : ℝ)) * Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * y - (D₀ ^ 2 / a) / y))
    else 0
  have hgy_meas : Measurable g_y :=
    Measurable.ite measurableSet_Ioi
      (measurable_const.mul ((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_id).sub
          (measurable_const.div measurable_id)))))
      measurable_const
  have hgy_int : Integrable g_y volume := by
    refine hgy0_int.mono' hgy_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · simp only [g_y, g_y0, hy, ↓reduceIte]
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hy.le _))
        (Real.sqrt_nonneg _)
      have hquad : a * y ≤ ((t + 2 * a) ^ 2 / (4 * a)) * y := by
        have h_eq : (t + 2 * a) ^ 2 / (4 * a) - a = (t ^ 2 + 4 * a * t) / (4 * a) := by
          field_simp [ha.ne']; ring
        have hdiff_nn : 0 ≤ (t ^ 2 + 4 * a * t) / (4 * a) := by positivity
        nlinarith [show a ≤ (t + 2 * a) ^ 2 / (4 * a) by linarith]
      rw [neg_mul, neg_mul]
      exact sub_le_sub_right (neg_le_neg hquad) ((D₀ ^ 2 / a) / y)
    · simp [g_y, g_y0, hy]
  have hf2_int : Integrable f2 (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hf2_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · by_cases hy : 0 < y
      · let c_y : ℝ := Real.exp (-a * y - (D₀ ^ 2 / a) / y) / y ^ 2
        have hgauss_x :
            Integrable (fun x : ℝ ↦ c_y * Real.exp (-(a / y) * (x + b / a) ^ 2)) volume :=
          ((integrable_exp_neg_mul_sq (div_pos ha hy)).comp_add_right (b / a)).const_mul c_y
        refine hgauss_x.mono' (by dsimp [f2]; fun_prop) (Eventually.of_forall fun x ↦ ?_)
        dsimp [f2, c_y]
        have him_eq : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
        have hre_eq : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
        simp only [poincareKernel, him_eq, hre_eq, hy, ↓reduceIte]
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hre_exp : (I * (t : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = -t * y := by
          simp [Complex.mul_re]
        have hexp_le1 : Real.exp (-t * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h_compl :
            -(a * (x ^ 2 + y ^ 2) + 2 * b * x + c) / y =
              (-a * y - (D₀ ^ 2 / a) / y) + -(a / y) * (x + b / a) ^ 2 := by
          rw [hD₀2]; field_simp [ha.ne', hy.ne']; ring
        rw [hre_exp, h_compl, Real.exp_add]
        have heq_rhs :
            Real.exp (-a * y - (D₀ ^ 2 / a) / y) / y ^ 2 * Real.exp (-(a / y) * (x + b / a) ^ 2) =
              (Real.exp (-a * y - (D₀ ^ 2 / a) / y) * Real.exp (-(a / y) * (x + b / a) ^ 2)) /
                y ^ 2 := by ring
        rw [heq_rhs]
        exact mul_le_of_le_one_left (by positivity) hexp_le1
      · have hzero : (fun x : ℝ ↦ f2 (y, x)) = 0 := by
          ext x; simp [f2, poincareKernel, hy]
        rw [hzero]; exact integrable_zero _ _ _
    · refine hgy0_int.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          hf2_meas.norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        by_cases hy : 0 < y
        · simp only [g_y0, hy, ↓reduceIte]
          let c_y : ℝ := Real.exp (-a * y - (D₀ ^ 2 / a) / y) / y ^ 2
          have hgauss_x :
              Integrable (fun x : ℝ ↦ c_y * Real.exp (-(a / y) * (x + b / a) ^ 2)) volume :=
            ((integrable_exp_neg_mul_sq (div_pos ha hy)).comp_add_right (b / a)).const_mul c_y
          have hle_x :
              (∫ x : ℝ, ‖f2 (y, x)‖) ≤
                ∫ x : ℝ, c_y * Real.exp (-(a / y) * (x + b / a) ^ 2) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hgauss_x (Eventually.of_forall fun x ↦ ?_)
            dsimp [f2, c_y]
            have him_eq : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
            have hre_eq : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
            simp only [poincareKernel, him_eq, hre_eq, hy, ↓reduceIte]
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hre_exp : (I * (t : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = -t * y := by
              simp [Complex.mul_re]
            have hexp_le1 : Real.exp (-t * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have h_compl :
                -(a * (x ^ 2 + y ^ 2) + 2 * b * x + c) / y =
                  (-a * y - (D₀ ^ 2 / a) / y) + -(a / y) * (x + b / a) ^ 2 := by
              rw [hD₀2]; field_simp [ha.ne', hy.ne']; ring
            rw [hre_exp, h_compl, Real.exp_add]
            have heq_rhs :
                Real.exp (-a * y - (D₀ ^ 2 / a) / y) / y ^ 2 *
                  Real.exp (-(a / y) * (x + b / a) ^ 2) =
                (Real.exp (-a * y - (D₀ ^ 2 / a) / y) *
                  Real.exp (-(a / y) * (x + b / a) ^ 2)) / y ^ 2 := by ring
            rw [heq_rhs]
            exact mul_le_of_le_one_left (by positivity) hexp_le1
          have h_eval_x :
              (∫ x : ℝ, c_y * Real.exp (-(a / y) * (x + b / a) ^ 2)) =
                Real.sqrt (Real.pi / a) *
                  (y ^ (-(3 / 2 : ℝ)) * Real.exp (-a * y - (D₀ ^ 2 / a) / y)) := by
            rw [integral_const_mul,
              integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(a / y) * u ^ 2)) (b / a),
              integral_gaussian (a / y)]
            have hsqrt_ay :
                Real.sqrt (Real.pi / (a / y)) = Real.sqrt (Real.pi / a) * Real.sqrt y := by
              have hdiv_eq : Real.pi / (a / y) = (Real.pi / a) * y := by field_simp [ha.ne', hy.ne']
              rw [hdiv_eq, Real.sqrt_mul (by positivity)]
            rw [hsqrt_ay, Real.sqrt_eq_rpow y]
            dsimp [c_y]
            have hy_pow : (y ^ 2)⁻¹ * y ^ ((1 / 2 : ℝ)) = y ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
              congr 1; norm_num
            calc
              Real.exp (-a * y - D₀ ^ 2 / a / y) / y ^ 2 *
                  (Real.sqrt (Real.pi / a) * y ^ ((1 / 2 : ℝ)))
                  = Real.sqrt (Real.pi / a) *
                      (((y ^ 2)⁻¹ * y ^ ((1 / 2 : ℝ))) * Real.exp (-a * y - D₀ ^ 2 / a / y)) := by
                    simp only [div_eq_mul_inv]; ring
              _ = Real.sqrt (Real.pi / a) *
                    (y ^ (-(3 / 2 : ℝ)) * Real.exp (-a * y - D₀ ^ 2 / a / y)) := by rw [hy_pow]
          exact hle_x.trans_eq h_eval_x
        · simp only [g_y0, hy, ↓reduceIte]
          have hzero : (fun x : ℝ ↦ ‖f2 (y, x)‖) = 0 := by
            ext x; simp [f2, poincareKernel, hy]
          rw [hzero]; simp
  let e_swap : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd.trans MeasurableEquiv.prodComm
  have mp : MeasurePreserving e_swap volume (volume.prod volume) :=
    (Measure.measurePreserving_swap).comp Complex.volume_preserving_equiv_real_prod
  have h_comp_z :
      ∀ z : ℂ, (f2 ∘ e_swap) z =
        Complex.exp (I * (t : ℂ) * z) * ((poincareKernel a b c z : ℝ) : ℂ) := fun z ↦
    congrArg (fun w : ℂ ↦ Complex.exp (I * (t : ℂ) * w) * ((poincareKernel a b c w : ℝ) : ℂ))
      (Complex.re_add_im z)
  have h_int_z :
      Integrable (fun z : ℂ ↦ Complex.exp (I * (t : ℂ) * z) * ((poincareKernel a b c z : ℝ) : ℂ))
        volume :=
    ((mp.integrable_comp_emb e_swap.measurableEmbedding).mpr hf2_int).congr
      (Eventually.of_forall h_comp_z)
  refine ⟨h_int_z, ?_⟩
  have h_2d_transfer :
      (∫ z : ℂ, Complex.exp (I * (t : ℂ) * z) * ((poincareKernel a b c z : ℝ) : ℂ)) =
        ∫ p : ℝ × ℝ, f2 p ∂(volume.prod volume) := by
    rw [← mp.integral_comp']
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (h_comp_z z).symm)
  rw [h_2d_transfer, MeasureTheory.integral_prod f2 hf2_int]
  have h_outer_eq :
      (∫ y : ℝ, ∫ x : ℝ, f2 (y, x)) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
          Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
          ((∫ y : ℝ in Ioi (0 : ℝ), y ^ (-(3 / 2 : ℝ)) *
            Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * y - (D₀ ^ 2 / a) / y) : ℝ) : ℂ) := by
    have hcongr :
        (fun y : ℝ ↦ ∫ x : ℝ, f2 (y, x)) =
          fun y : ℝ ↦ ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
            Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
            (((Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ)) *
              Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * r - (D₀ ^ 2 / a) / r)) y : ℝ) : ℂ) := by
      ext y
      by_cases hy : 0 < y
      · simp only [mem_Ioi, hy, indicator_of_mem]
        exact h_inner_x y hy
      · simp only [mem_Ioi, hy, not_false_eq_true, indicator_of_notMem, Complex.ofReal_zero,
          mul_zero]
        have hzero : (fun x : ℝ ↦ f2 (y, x)) = 0 := by
          ext x; simp [f2, poincareKernel, hy]
        rw [hzero]; simp
    rw [hcongr, integral_const_mul]
    change _ = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
      Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
      RCLike.ofReal (∫ y : ℝ in Ioi (0 : ℝ), y ^ (-(3 / 2 : ℝ)) *
        Real.exp (-((t + 2 * a) ^ 2 / (4 * a)) * y - (D₀ ^ 2 / a) / y))
    rw [← integral_indicator measurableSet_Ioi, ← integral_ofReal]
    rfl
  rw [h_outer_eq]
  have hA_pos : 0 < (t + 2 * a) ^ 2 / (4 * a) := by positivity
  have hB_pos : 0 < D₀ ^ 2 / a := div_pos (sq_pos_of_pos hD₀) ha
  rw [integral_rpow_neg_three_halves_mul_exp_neg_add_div hA_pos hB_pos]
  have h_pref :
      Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (D₀ ^ 2 / a)) = Real.pi / D₀ := by
    have h1 : Real.sqrt (Real.pi / (D₀ ^ 2 / a)) = Real.sqrt (Real.pi * a) / D₀ := by
      have heq : Real.pi / (D₀ ^ 2 / a) = (Real.pi * a) / D₀ ^ 2 := by
        field_simp [ha.ne', hD₀.ne']
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hD₀.le]
    rw [h1, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have ha_sq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    calc
      Real.sqrt Real.pi / Real.sqrt a * (Real.sqrt Real.pi * Real.sqrt a / D₀)
          = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt a / Real.sqrt a) / D₀ := by ring
      _ = Real.pi / D₀ := by rw [hpi, div_self ha_sq, mul_one]
  have h_exp_arg :
      2 * Real.sqrt (((t + 2 * a) ^ 2 / (4 * a)) * (D₀ ^ 2 / a)) =
        (D₀ / a) * t + 2 * D₀ := by
    have hprod : ((t + 2 * a) ^ 2 / (4 * a)) * (D₀ ^ 2 / a) =
        (((t + 2 * a) * D₀) / (2 * a)) ^ 2 := by
      field_simp [ha.ne']; ring
    rw [hprod, Real.sqrt_sq (by positivity)]
    field_simp [ha.ne']
  conv_lhs => rw [neg_mul (2 : ℝ), h_exp_arg]
  have h_lhs_rearr :
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
          Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ)) *
        ((Real.sqrt (Real.pi / (D₀ ^ 2 / a)) *
          Real.exp (-((D₀ / a) * t + 2 * D₀)) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (D₀ ^ 2 / a)) : ℝ) : ℂ) *
        Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) +
          ((-((D₀ / a) * t + 2 * D₀) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.exp_add]
    ring
  rw [h_lhs_rearr, h_pref]
  dsimp [D₀]
  congr 2
  push_cast; ring

private lemma integral_poincareKernel_halfChar {a b c t : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) (ht : 0 ≤ t) :
    (∫ z : ℂ, Complex.exp (I * (t : ℂ) * z) * ((poincareKernel a b c z : ℝ) : ℂ)) =
      ((Real.pi / Real.sqrt (a * c - b ^ 2) : ℝ) : ℂ) *
        Complex.exp (-I * ((b / a : ℝ) : ℂ) * (t : ℂ) -
          ((Real.sqrt (a * c - b ^ 2) / a : ℝ) : ℂ) * (t : ℂ) -
          ((2 * Real.sqrt (a * c - b ^ 2) : ℝ) : ℂ)) :=
  (integrable_and_integral_poincareKernel_halfChar ha hdet ht).2

theorem integrable_poincareKernel {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Integrable (poincareKernel a b c) volume := by
  refine ((integrable_and_integral_poincareKernel_halfChar ha hdet le_rfl).1.norm).congr
    (Eventually.of_forall fun z ↦ ?_)
  simp [Complex.norm_real, Real.norm_of_nonneg (poincareKernel_nonneg a b c z)]

private lemma integral_poincareKernel_eq {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (∫ z : ℂ, poincareKernel a b c z) =
      Real.pi / (Real.sqrt (a * c - b ^ 2) * Real.exp (2 * Real.sqrt (a * c - b ^ 2))) := by
  have h0 := integral_poincareKernel_halfChar ha hdet le_rfl
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    zero_sub] at h0
  have hre := congrArg Complex.re h0
  change (∫ z : ℂ, (RCLike.ofReal (poincareKernel a b c z) : ℂ)).re = _ at hre
  rw [integral_ofReal] at hre
  change (Complex.ofReal (∫ z : ℂ, poincareKernel a b c z)).re = _ at hre
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_re, Complex.neg_re, Complex.neg_im, neg_zero, Real.cos_zero, mul_one,
    zero_sub, Real.exp_neg] at hre
  rw [hre]; ring

theorem integrable_poincareDensity (θ : PoincareParam) :
    Integrable (poincareDensity θ) volume :=
  (integrable_poincareKernel θ.ha θ.hdet).const_mul _

theorem integral_poincareDensity (θ : PoincareParam) :
    ∫ z : ℂ, poincareDensity θ z = 1 := by
  dsimp [poincareDensity]
  rw [integral_const_mul, integral_poincareKernel_eq θ.ha θ.hdet]
  change (θ.D * Real.exp (2 * θ.D) / Real.pi) * (Real.pi / (θ.D * Real.exp (2 * θ.D))) = 1
  have hD : θ.D ≠ 0 := θ.D_pos.ne'
  field_simp [hD, Real.pi_ne_zero, (Real.exp_pos (2 * θ.D)).ne']

/-- Poincaré probability measure on `\mathbb{C}` (supported on `\mathbb{H}`) with parameter
`\theta = (a, b, c) \in \Theta` (`main.tex:901-907`). -/
noncomputable def poincareMeasure (θ : PoincareParam) : MeasureTheory.ProbabilityMeasure ℂ :=
  ⟨volume.withDensity (fun z ↦ ENNReal.ofReal (poincareDensity θ z)),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_poincareDensity θ)
          (ae_of_all _ (poincareDensity_nonneg θ)),
        integral_poincareDensity θ, ENNReal.ofReal_one]⟩⟩

theorem poincareMeasure_apply (θ : PoincareParam) {s : Set ℂ} (hs : MeasurableSet s) :
    (poincareMeasure θ : Measure ℂ) s =
      ∫⁻ z in s, ENNReal.ofReal (poincareDensity θ z) := by
  change (volume.withDensity (fun z ↦ ENNReal.ofReal (poincareDensity θ z))) s = _
  exact withDensity_apply _ hs

theorem integral_poincareMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : PoincareParam) (f : ℂ → E) :
    ∫ z : ℂ, f z ∂(poincareMeasure θ : Measure ℂ) =
      ∫ z : ℂ, poincareDensity θ z • f z := by
  change ∫ z : ℂ, f z ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (poincareDensity θ z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_poincareDensity θ).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (poincareDensity_nonneg θ z)]

theorem ae_mem_upperHalfPlane_poincare (θ : PoincareParam) :
    ∀ᵐ z ∂(poincareMeasure θ : Measure ℂ), z ∈ upperHalfPlane := by
  rw [ae_iff]
  have hmeas : MeasurableSet {z : ℂ | z ∉ upperHalfPlane} := by
    simp only [mem_upperHalfPlane_iff]
    exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).compl
  rw [poincareMeasure_apply θ hmeas,
    lintegral_eq_zero_iff (measurable_poincareDensity θ).ennreal_ofReal]
  refine ae_restrict_of_forall_mem hmeas fun z hz ↦ ?_
  rw [mem_ofPred_eq, mem_upperHalfPlane_iff, not_lt] at hz
  simp [poincareDensity_eq_zero_of_im_nonpos θ hz]

/-! ### Proposition 5.3: Half-line characteristic function (`prop:half-char-Poincare`) -/

/-- Proposition 5.3 (`main.tex:914-929`, `prop:half-char-Poincare`): for `Z` distributed
according to `poincareMeasure θ` and `t \ge 0`,
`E[\exp(i t Z)] = \exp\left(-i \frac{b}{a} t - \frac{D}{a} t\right)`. -/
theorem halfCharFun_poincare (θ : PoincareParam) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : ℂ, Complex.exp (I * (t : ℂ) * z) ∂(poincareMeasure θ : Measure ℂ) =
      Complex.exp (-I * ((θ.b / θ.a : ℝ) : ℂ) * (t : ℂ) -
        ((θ.D / θ.a : ℝ) : ℂ) * (t : ℂ)) := by
  rw [integral_poincareMeasure]
  have hcongr :
      (fun z : ℂ ↦ poincareDensity θ z • Complex.exp (I * (t : ℂ) * z)) =
        fun z : ℂ ↦ ((θ.D * Real.exp (2 * θ.D) / Real.pi : ℝ) : ℂ) *
          (Complex.exp (I * (t : ℂ) * z) * ((poincareKernel θ.a θ.b θ.c z : ℝ) : ℂ)) := by
    ext z
    dsimp [poincareDensity]
    simp only [Complex.ofReal_mul]
    ring
  rw [hcongr, integral_const_mul, integral_poincareKernel_halfChar θ.ha θ.hdet ht]
  change ((θ.D * Real.exp (2 * θ.D) / Real.pi : ℝ) : ℂ) *
      (((Real.pi / θ.D : ℝ) : ℂ) *
        Complex.exp (-I * ((θ.b / θ.a : ℝ) : ℂ) * (t : ℂ) -
          ((θ.D / θ.a : ℝ) : ℂ) * (t : ℂ) - ((2 * θ.D : ℝ) : ℂ))) = _
  have h_pref :
      ((θ.D * Real.exp (2 * θ.D) / Real.pi : ℝ) : ℂ) * ((Real.pi / θ.D : ℝ) : ℂ) =
        Complex.exp ((2 * θ.D : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1
    field_simp [θ.D_pos.ne', Real.pi_ne_zero]
  rw [← mul_assoc, h_pref, ← Complex.exp_add]
  congr 1; ring

/-! ### Lemma 5.5: Exponential moment integrability (`lem:exp-integrability`) -/

/-- Lemma 5.5 (`main.tex:1006-1016`, `lem:exp-integrability`): there exists `t > 0` such that
`E[\exp(t |Z|)] < \infty` under `poincareMeasure θ`. -/
theorem integrable_exp_norm_poincare (θ : PoincareParam) :
    ∃ t > 0, Integrable (fun z : ℂ ↦ Real.exp (t * ‖z‖)) (poincareMeasure θ : Measure ℂ) := by
  let ε : ℝ := (θ.a * θ.c - θ.b ^ 2) / (2 * θ.c)
  have hε : 0 < ε := div_pos θ.hdet (by have := θ.hc; positivity)
  have ha' : 0 < θ.a - ε := by
    dsimp [ε]
    have h1 : θ.a - (θ.a * θ.c - θ.b ^ 2) / (2 * θ.c) =
        (θ.a * θ.c + θ.b ^ 2) / (2 * θ.c) := by field_simp [θ.hc.ne']; ring
    rw [h1]; have := θ.ha; have := θ.hc; positivity
  have hdet' : 0 < (θ.a - ε) * θ.c - θ.b ^ 2 := by
    dsimp [ε]
    have h1 : (θ.a - (θ.a * θ.c - θ.b ^ 2) / (2 * θ.c)) * θ.c - θ.b ^ 2 =
        (θ.a * θ.c - θ.b ^ 2) / 2 := by field_simp [θ.hc.ne']; ring
    rw [h1]; linarith [θ.hdet]
  refine ⟨ε / 2, by positivity, ?_⟩
  change Integrable (fun z : ℂ ↦ Real.exp ((ε / 2) * ‖z‖))
    (volume.withDensity (fun z ↦ ENNReal.ofReal (poincareDensity θ z)))
  rw [integrable_withDensity_iff (measurable_poincareDensity θ).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let C : ℝ := θ.D * Real.exp (2 * θ.D) / Real.pi
  have hC_nn : 0 ≤ C := by dsimp [C]; have := θ.D_pos; positivity
  refine ((integrable_poincareKernel ha' hdet').const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun z ↦ ?_)
  rw [ENNReal.toReal_ofReal (poincareDensity_nonneg θ z),
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (poincareDensity_nonneg θ z))]
  by_cases him : 0 < z.im
  · simp only [poincareDensity, poincareKernel, C, him, ↓reduceIte]
    have hexp_bound :
        Real.exp ((ε / 2) * ‖z‖) *
            Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) ≤
          Real.exp (-((θ.a - ε) * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have him_le : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
      have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h_ineq : (ε / 2) * ‖z‖ ≤ ε * (z.re ^ 2 + z.im ^ 2) / z.im := by
        rw [le_div_iff₀ him, hnsq]
        nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - z.im), hε]
      have h_alg :
          -((θ.a - ε) * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im =
            -(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im +
              ε * (z.re ^ 2 + z.im ^ 2) / z.im := by
        field_simp [him.ne']; ring
      linarith
    calc
      Real.exp ((ε / 2) * ‖z‖) *
          (C * (Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) /
            z.im ^ 2))
          = C * ((Real.exp ((ε / 2) * ‖z‖) *
              Real.exp (-(θ.a * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im)) /
                z.im ^ 2) := by
            ring
      _ ≤ C * (Real.exp (-((θ.a - ε) * (z.re ^ 2 + z.im ^ 2) + 2 * θ.b * z.re + θ.c) / z.im) /
            z.im ^ 2) := by
            gcongr
  · simp [poincareDensity, poincareKernel, him]

end Papers.arxiv_2312_02698

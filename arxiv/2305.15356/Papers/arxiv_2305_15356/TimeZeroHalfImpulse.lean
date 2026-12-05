module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.TimeZeroRegularity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Unit-Circle Profile and Origin Impulse at the Critical Exponent $\alpha = 1/2$

Exact analytical evaluation under standard Lean axioms of the critical time-zero velocity profile
$v_{1/2}(e^{i\theta})$ and origin momentum impulse vector $Y$ appearing in Theorem 1.1
(`\label{tw_2/3}`, `\eqref{Euler_2/3}`) of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* `timeZeroOriginImpulse`: definition of
  $Y = \int_{\partial B(0,1)} \bigl(\frac{1}{2} \|v_{1/2}(x)\|^2 x -
  \langle v_{1/2}(x), x \rangle v_{1/2}(x)\bigr)\,dS(x)$.
* `timeZeroVelocity_half_unitCircle`: closed-form unit-circle evaluation
  $v_{1/2}(e^{i\theta}) = -\frac{1}{4} e^{i\theta/2}$ for $\theta \in (0, 2\pi)$ via real FTC.
* `timeZeroOriginImpulse_eq` and `timeZeroOriginImpulse_ne_zero`: proof that the integrand of $Y$
  is identically $(-\frac{1}{32}, 0)$ on $(0, 2\pi)$, giving $Y = (-\frac{\pi}{16}, 0) \ne 0$.

## Source correspondence

* Section 1, Theorem 1.1, `\eqref{Euler_2/3}`: `timeZeroOriginImpulse`,
  `timeZeroVelocity_half_unitCircle`, `timeZeroOriginImpulse_eq`,
  `timeZeroOriginImpulse_ne_zero`.

## Formalization Notes

None in these definitions or evaluations (the Dirac-delta sign erratum in Theorem 1.1 is proved
downstream in `TimeZeroLimit.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped InnerProductSpace Interval Real

/-- Origin momentum impulse vector
$Y = \int_{\partial B(0, 1)} \bigl(\frac{1}{2} \|v_{1/2}(x)\|^2 x -
\langle v_{1/2}(x), x \rangle v_{1/2}(x)\bigr)\,dS(x)$ at the critical exponent $\alpha = 1/2$. -/
def timeZeroOriginImpulse : EuclideanSpace ℝ (Fin 2) :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    let x := ofComplex (circleMap 0 1 θ)
    let v := timeZeroVelocity (1 / 2) x
    ((1 / 2 : ℝ) * ‖v‖ ^ 2) • x - ⟪v, x⟫_ℝ • v

/-- Definitional equation for `timeZeroOriginImpulse`. -/
theorem timeZeroOriginImpulse_def :
    timeZeroOriginImpulse =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        let x := ofComplex (circleMap 0 1 θ)
        let v := timeZeroVelocity (1 / 2) x
        ((1 / 2 : ℝ) * ‖v‖ ^ 2) • x - ⟪v, x⟫_ℝ • v := by rfl

private def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := toComplex, map_add' := fun x y ↦ toComplex_add x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        apply Complex.ext <;> simp [toComplex_apply_re, toComplex_apply_im] }
    1 (fun x ↦ by simp)

private lemma toComplex_timeZeroVelocity_eq_slitIntegral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ halfLineSlit) :
    toComplex (timeZeroVelocity α x) =
      (Complex.I * (α : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ s in Ioi (0 : ℝ), ((s ^ (α - 1) : ℝ) : ℂ) / (star (toComplex x) - (s : ℂ)) := by
  rw [timeZeroVelocity_eq_integral hα0 hα1 hx]
  have hclm := toComplexCLM.integral_comp_comm (integrableOn_timeZero_kernel hα0 hα1 hx)
  change toComplexCLM ((α / (2 * Real.pi)) • _) = _
  rw [map_smul, Complex.real_smul, ← hclm]
  simp only [toComplexCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hy_slit : !₂[s, 0] = ofComplex (s : ℂ) := by
    ext i; fin_cases i <;> simp [ofComplex_apply_zero, ofComplex_apply_one]
  have hstar_s : star (s : ℂ) = (s : ℂ) := by apply Complex.ext <;> simp
  have hker := toComplex_biotSavart_kernel (x := x) (y := !₂[s, 0])
  rw [hy_slit, toComplex_ofComplex, hstar_s] at hker
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    (1 / (2 * Real.pi)) • ((1 / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]))
  have hsmul1 :
      (s ^ (α - 1) / ‖x - !₂[s, 0]‖ ^ 2) • perp (x - !₂[s, 0]) =
      ((2 * Real.pi) * s ^ (α - 1)) • v₀ := by
    dsimp only [v₀]; rw [smul_smul, smul_smul]; congr 1; field_simp [Real.pi_ne_zero]
  have htoC : toComplex (((2 * Real.pi) * s ^ (α - 1)) • v₀) =
      (((2 * Real.pi) * s ^ (α - 1) : ℝ) : ℂ) * toComplex v₀ := by
    apply Complex.ext <;> simp [toComplex_apply_re, toComplex_apply_im]
  rw [hsmul1, htoC]; dsimp only [v₀]; rw [hy_slit, hker]; push_cast
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]

private lemma circleMap_one_not_mem_halfLineSlit' {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    ofComplex (circleMap 0 1 θ) ∉ halfLineSlit := by
  rw [ofComplex_mem_halfLineSlit_iff, mem_halfLineSlitC_iff]
  rintro ⟨hre, him⟩
  have hcircle : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
  rw [hcircle, Complex.exp_mul_I] at hre him
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add] at hre him
  have hcos : Real.cos θ = 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [him] at hsq; nlinarith
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, rfl⟩
  have hk0 : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left hθ0 Real.two_pi_pos.le
  have hk1 : k < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) Real.two_pi_pos.le
  omega

private lemma star_circleMap_one_not_mem_halfLineSlit' {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    ofComplex (star (circleMap 0 1 θ)) ∉ halfLineSlit := by
  have h := circleMap_one_not_mem_halfLineSlit' hθ0 hθ1
  rw [ofComplex_mem_halfLineSlit_iff, mem_halfLineSlitC_iff] at h ⊢
  simpa [Complex.star_def] using h

private lemma norm_star_sub_ofReal_eq' (z : ℂ) (s : ℝ) :
    ‖star z - (s : ℂ)‖ = ‖ofComplex (star z) - !₂[s, 0]‖ := by
  rw [← norm_toComplex (ofComplex (star z) - !₂[s, 0])]
  congr 1; apply Complex.ext
  · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_re]
  · simp [toComplex_sub, toComplex_ofComplex, toComplex_apply_im]

private lemma integrableOn_two_div_sq_sub {a z : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha2 : a ^ 2 = star z)
    (hnorm_z : ‖star z‖ = 1) (hlow : ∀ s : ℝ, 0 ≤ s → δ ≤ ‖ofComplex (star z) - !₂[s, 0]‖) :
    IntegrableOn (fun u : ℝ ↦ (2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2)) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : ∀ u : ℝ, 0 ≤ u → a ^ 2 - (u : ℂ) ^ 2 ≠ 0 := by
    intro u hu h0
    have hlow_u := hlow (u ^ 2) (sq_nonneg u)
    rw [← norm_star_sub_ofReal_eq', ← ha2] at hlow_u
    push_cast at h0 hlow_u
    rw [h0, norm_zero] at hlow_u
    linarith
  refine IntegrableOn.union ?_ ?_
  · have hc : ContinuousOn (fun u : ℝ ↦ (2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2)) (Ioc 0 2) :=
      ContinuousOn.div continuousOn_const
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.pow 2))
        (fun u hu ↦ hne u hu.1.le)
    refine (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne) (C := 2 / δ)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_left (by norm_num) hδ ?_
    have hlow_u := hlow (u ^ 2) (sq_nonneg u)
    rw [← norm_star_sub_ofReal_eq', ← ha2] at hlow_u
    simpa [Complex.ofReal_pow] using hlow_u
  · have hc : ContinuousOn (fun u : ℝ ↦ (2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2)) (Ioi 2) :=
      ContinuousOn.div continuousOn_const
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.pow 2))
        (fun u (hu : 2 < u) ↦ hne u (by linarith))
    have hdom := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_two).const_mul 4
    refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    have hden_ge : u ^ 2 / 2 ≤ ‖a ^ 2 - (u : ℂ) ^ 2‖ := by
      have htri := norm_sub_norm_le ((u : ℂ) ^ 2) (a ^ 2)
      rw [norm_sub_rev, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith), ha2,
        hnorm_z] at htri
      rw [ha2]
      nlinarith
    have hden_pos : 0 < u ^ 2 / 2 := by positivity
    rw [norm_div, Complex.norm_ofNat]
    calc 2 / ‖a ^ 2 - (u : ℂ) ^ 2‖
        ≤ 2 / (u ^ 2 / 2) := div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
      _ = 4 * (u ^ 2)⁻¹ := by ring
      _ = 4 * u ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast]

private lemma integral_sub_rpow_half_unitCircle {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    (∫ s in Ioi (0 : ℝ),
      ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ))) =
      Real.pi * Complex.I * Complex.exp (Complex.I * (θ : ℂ) / 2) := by
  let ψ : ℝ := θ / 2
  have hψ0 : 0 < ψ := by dsimp [ψ]; linarith
  have hψπ : ψ < Real.pi := by dsimp [ψ]; linarith
  let c : ℝ := Real.cos ψ
  let d : ℝ := Real.sin ψ
  have hd : 0 < d := Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ
  have hcd : c ^ 2 + d ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  let a : ℂ := Complex.exp (-Complex.I * ψ)
  have ha_eq : a = ⟨c, -d⟩ := by
    have hexp : a = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
      dsimp [a]; congr 1; push_cast; ring
    rw [hexp, Complex.ext_iff]
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    exact ⟨rfl, rfl⟩
  have ha2 : a ^ 2 = star (circleMap 0 1 θ) := by
    have hcirc : circleMap 0 1 θ = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by simp [circleMap]
    have hstar : star (circleMap 0 1 θ) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [hcirc, Complex.ext_iff]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      trivial
    rw [hstar]
    dsimp [a, ψ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have ha_inv : a⁻¹ = Complex.exp (Complex.I * (θ : ℂ) / 2) := by
    dsimp [a, ψ]
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hnot_slit := star_circleMap_one_not_mem_halfLineSlit' hθ0 hθ1
  obtain ⟨δ, hδ, hlow⟩ := slit_dist_lower_bound hnot_slit
  have hnorm_z : ‖star (circleMap 0 1 θ)‖ = 1 := by
    change ‖starRingEnd ℂ (circleMap 0 1 θ)‖ = 1
    rw [Complex.norm_conj, norm_circleMap_zero, abs_one]
  have hint_u := integrableOn_two_div_sq_sub hδ ha2 hnorm_z (fun s hs ↦ (hlow s hs).1)
  have hsubst :
      (∫ s in Ioi (0 : ℝ),
        ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) / (star (circleMap 0 1 θ) - (s : ℂ))) =
      ∫ u in Ioi (0 : ℝ), (2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2) := by
    have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s; simp only [mem_image, mem_Ioi]
      refine ⟨by rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos hu,
        fun hs ↦ ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩⟩
    have hderiv : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Ioi (0 : ℝ)) u := fun u _ ↦ by
      simpa using ((hasDerivAt_pow 2 u).hasDerivWithinAt)
    have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) := by
      intro u₁ hu₁ u₂ hu₂ h
      have := congrArg Real.sqrt h
      simpa [Real.sqrt_sq (le_of_lt (mem_Ioi.mp hu₁)),
        Real.sqrt_sq (le_of_lt (mem_Ioi.mp hu₂))] using this
    conv_lhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [abs_of_pos (by linarith), Complex.real_smul, ← ha2]
    have hpow : (u ^ 2) ^ ((1 / 2 : ℝ) - 1) = u⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        show u ^ 2 = u ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hu.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [hpow]; push_cast
    have hne : a ^ 2 - (u : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have hlow_u := (hlow (u ^ 2) (sq_nonneg u)).1
      rw [← norm_star_sub_ofReal_eq', ← ha2] at hlow_u
      push_cast at h0 hlow_u
      rw [h0, norm_zero] at hlow_u
      linarith
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [hne, hu_ne]
  let g : ℝ → ℂ := fun u ↦ a * ((2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2))
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := hint_u.const_mul a
  have hg_re_int : IntegrableOn (fun u : ℝ ↦ (g u).re) (Ioi (0 : ℝ)) :=
    Complex.reCLM.integrable_comp hg_int
  have hg_im_int : IntegrableOn (fun u : ℝ ↦ (g u).im) (Ioi (0 : ℝ)) :=
    Complex.imCLM.integrable_comp hg_int
  have hg_parts : ∀ u : ℝ,
      (g u).re = (c - u) / ((c - u) ^ 2 + d ^ 2) + (c + u) / ((c + u) ^ 2 + d ^ 2) ∧
      (g u).im = d / ((c - u) ^ 2 + d ^ 2) + d / ((c + u) ^ 2 + d ^ 2) := by
    intro u
    have hsub_ne : a - (u : ℂ) ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      rw [Complex.sub_im, ha_eq] at him
      simp at him
      linarith
    have hadd_ne : a + (u : ℂ) ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      rw [Complex.add_im, ha_eq] at him
      simp at him
      linarith
    have ha2_ne : a ^ 2 - (u : ℂ) ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero hadd_ne hsub_ne
    have hpf : g u = (a - (u : ℂ))⁻¹ + (a + (u : ℂ))⁻¹ := by
      dsimp [g]
      field_simp [ha2_ne, hsub_ne, hadd_ne]
      ring
    have hns1 : Complex.normSq (a - (u : ℂ)) = (c - u) ^ 2 + d ^ 2 := by
      rw [Complex.normSq_apply, ha_eq]; simp; ring
    have hns2 : Complex.normSq (a + (u : ℂ)) = (c + u) ^ 2 + d ^ 2 := by
      rw [Complex.normSq_apply, ha_eq]; simp; ring
    rw [hpf]
    constructor
    · rw [Complex.add_re, Complex.inv_re, Complex.inv_re, hns1, hns2, ha_eq]; simp
    · rw [Complex.add_im, Complex.inv_im, Complex.inv_im, hns1, hns2, ha_eq]; simp
  have hre_zero : (∫ u in Ioi (0 : ℝ), (g u).re) = 0 := by
    let F_re : ℝ → ℝ := fun u ↦
      (1 / 2 : ℝ) * Real.log ((u + c) ^ 2 + d ^ 2) -
        (1 / 2 : ℝ) * Real.log ((u - c) ^ 2 + d ^ 2)
    have hderiv_re : ∀ u : ℝ, HasDerivAt F_re ((g u).re) u := by
      intro u
      have hpos1 : (u + c) ^ 2 + d ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
      have hpos2 : (u - c) ^ 2 + d ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x + c) ^ 2 + d ^ 2))
          ((c + u) / ((c + u) ^ 2 + d ^ 2)) u := by
        have hsq : HasDerivAt (fun x : ℝ ↦ (x + c) ^ 2 + d ^ 2) (2 * (u + c)) u := by
          have h := ((hasDerivAt_id u).add_const c).pow 2
          simpa using h.add_const (d ^ 2)
        have hlog := (Real.hasDerivAt_log hpos1).comp u hsq
        refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [hpos1]; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - c) ^ 2 + d ^ 2))
          (-((c - u) / ((c - u) ^ 2 + d ^ 2))) u := by
        have hsq : HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2 + d ^ 2) (2 * (u - c)) u := by
          have h := ((hasDerivAt_id u).sub_const c).pow 2
          simpa using h.add_const (d ^ 2)
        have hlog := (Real.hasDerivAt_log hpos2).comp u hsq
        refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [hpos2]; ring
      rw [(hg_parts u).1]
      exact (hd1.sub hd2).congr_deriv (by ring)
    have hcont_re : Continuous (fun u : ℝ ↦ (g u).re) := by
      have heq : (fun u : ℝ ↦ (g u).re) = fun u ↦
          (c - u) / ((c - u) ^ 2 + d ^ 2) + (c + u) / ((c + u) ^ 2 + d ^ 2) :=
        funext fun u ↦ (hg_parts u).1
      rw [heq]
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub continuous_id).div
          (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          fun u ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
      · exact (continuous_const.add continuous_id).div
          (((continuous_const.add continuous_id).pow 2).add continuous_const)
          fun u ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
    have hftc : ∀ R : ℝ, (∫ u in (0 : ℝ)..R, (g u).re) = F_re R - F_re 0 := fun R ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv_re u)
        (hcont_re.intervalIntegrable 0 R)
    have hF0 : F_re 0 = 0 := by
      dsimp [F_re]; rw [zero_add, zero_sub, neg_sq, sub_self]
    have hF_tendsto : Tendsto (fun R : ℝ ↦ F_re R - F_re 0) atTop (𝓝 0) := by
      have hquot : Tendsto (fun R : ℝ ↦ ((R + c) ^ 2 + d ^ 2) / ((R - c) ^ 2 + d ^ 2))
          atTop (𝓝 1) := by
        have hnum : Tendsto (fun R : ℝ ↦ (1 + c / R) ^ 2 + (d / R) ^ 2) atTop (𝓝 1) := by
          have h1 : Tendsto (fun R : ℝ ↦ 1 + c / R) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_const_nhds.div_atTop tendsto_id)
          have h2 : Tendsto (fun R : ℝ ↦ d / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          simpa using (h1.pow 2).add (h2.pow 2)
        have hden : Tendsto (fun R : ℝ ↦ (1 - c / R) ^ 2 + (d / R) ^ 2) atTop (𝓝 1) := by
          have h1 : Tendsto (fun R : ℝ ↦ 1 - c / R) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_nhds.div_atTop tendsto_id)
          have h2 : Tendsto (fun R : ℝ ↦ d / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          simpa using (h1.pow 2).add (h2.pow 2)
        have hdiv : Tendsto (fun R : ℝ ↦
            ((1 + c / R) ^ 2 + (d / R) ^ 2) / ((1 - c / R) ^ 2 + (d / R) ^ 2))
            atTop (𝓝 1) := by
          have h := hnum.div hden one_ne_zero
          rw [div_one] at h
          exact h
        refine hdiv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
        have hden_ne : (1 - c / R) ^ 2 + (d / R) ^ 2 ≠ 0 := by positivity
        have hden2_ne : (R - c) ^ 2 + d ^ 2 ≠ 0 := by positivity
        field_simp [hR.ne', hden_ne, hden2_ne]
      have hlog : Tendsto (fun R : ℝ ↦
          (1 / 2 : ℝ) * Real.log (((R + c) ^ 2 + d ^ 2) / ((R - c) ^ 2 + d ^ 2)))
          atTop (𝓝 0) := by
        simpa [Real.log_one] using
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hquot).const_mul (1 / 2 : ℝ)
      refine hlog.congr' ?_
      filter_upwards [Eventually.of_forall fun _ ↦ trivial] with R _
      rw [hF0, sub_zero]
      dsimp [F_re]
      rw [← mul_sub, Real.log_div
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne']
    have hlim_int := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_re_int tendsto_id
    exact tendsto_nhds_unique hlim_int (hF_tendsto.congr fun R ↦ (hftc R).symm)
  have him_pi : (∫ u in Ioi (0 : ℝ), (g u).im) = Real.pi := by
    let F_im : ℝ → ℝ := fun u ↦ Real.arctan ((u - c) / d) + Real.arctan ((u + c) / d)
    have hderiv_im : ∀ u : ℝ, HasDerivAt F_im ((g u).im) u := by
      intro u
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - c) / d))
          (d / ((c - u) ^ 2 + d ^ 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x - c) / d) (d⁻¹) u := by
          simpa using ((hasDerivAt_id u).sub_const c).div_const d
        have ha := (Real.hasDerivAt_arctan ((u - c) / d)).comp u hlin
        refine ha.congr_deriv ?_
        have hpos : (c - u) ^ 2 + d ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
        have hpos' : 1 + ((u - c) / d) ^ 2 ≠ 0 := by positivity
        field_simp [hd.ne', hpos, hpos']; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.arctan ((x + c) / d))
          (d / ((c + u) ^ 2 + d ^ 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x + c) / d) (d⁻¹) u := by
          simpa using ((hasDerivAt_id u).add_const c).div_const d
        have ha := (Real.hasDerivAt_arctan ((u + c) / d)).comp u hlin
        refine ha.congr_deriv ?_
        have hpos : (c + u) ^ 2 + d ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
        have hpos' : 1 + ((u + c) / d) ^ 2 ≠ 0 := by positivity
        field_simp [hd.ne', hpos, hpos']; ring
      rw [(hg_parts u).2]
      exact hd1.add hd2
    have hcont_im : Continuous (fun u : ℝ ↦ (g u).im) := by
      have heq : (fun u : ℝ ↦ (g u).im) = fun u ↦
          d / ((c - u) ^ 2 + d ^ 2) + d / ((c + u) ^ 2 + d ^ 2) :=
        funext fun u ↦ (hg_parts u).2
      rw [heq]
      refine Continuous.add ?_ ?_
      · exact continuous_const.div
          (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          fun u ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
      · exact continuous_const.div
          (((continuous_const.add continuous_id).pow 2).add continuous_const)
          fun u ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)).ne'
    have hftc : ∀ R : ℝ, (∫ u in (0 : ℝ)..R, (g u).im) = F_im R - F_im 0 := fun R ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv_im u)
        (hcont_im.intervalIntegrable 0 R)
    have hF0 : F_im 0 = 0 := by
      dsimp [F_im]; rw [zero_sub, zero_add, neg_div, Real.arctan_neg, neg_add_cancel]
    have hF_tendsto : Tendsto (fun R : ℝ ↦ F_im R - F_im 0) atTop (𝓝 Real.pi) := by
      have hsub_atTop : Tendsto (fun R : ℝ ↦ (R - c) / d) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M * d + c, fun R hR ↦ by
          rw [le_div_iff₀ hd]; linarith⟩
      have hadd_atTop : Tendsto (fun R : ℝ ↦ (R + c) / d) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M * d - c, fun R hR ↦ by
          rw [le_div_iff₀ hd]; linarith⟩
      have h1 : Tendsto (fun R : ℝ ↦ Real.arctan ((R - c) / d)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsub_atTop
      have h2 : Tendsto (fun R : ℝ ↦ Real.arctan ((R + c) / d)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hadd_atTop
      have hsum : Tendsto F_im atTop (𝓝 Real.pi) := by
        simpa [add_halves] using h1.add h2
      simpa [hF0] using hsum
    have hlim_int := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_im_int tendsto_id
    exact tendsto_nhds_unique hlim_int (hF_tendsto.congr fun R ↦ (hftc R).symm)
  have hg_val : (∫ u in Ioi (0 : ℝ), g u) = (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hg_int]
      simp [hre_zero]
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hg_int]
      simp [him_pi]
  have ha_ne : a ≠ 0 := by dsimp [a]; exact Complex.exp_ne_zero _
  have hmul_int : (∫ u in Ioi (0 : ℝ), g u) =
      a * ∫ u in Ioi (0 : ℝ), (2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2) :=
    integral_const_mul a _
  have hdiv : (∫ u in Ioi (0 : ℝ), (2 : ℂ) / (a ^ 2 - (u : ℂ) ^ 2)) =
      a⁻¹ * ((Real.pi : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ ha_ne
    rw [← hmul_int, hg_val, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
  rw [hsubst, hdiv, ha_inv]; ring

/-- Closed-form unit-circle evaluation of the critical time-zero velocity field at $\alpha = 1/2$:
$v_{1/2}(e^{i\theta}) = -\frac{1}{4} e^{i\theta/2}$ for all $\theta \in (0, 2\pi)$. -/
theorem timeZeroVelocity_half_unitCircle {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    toComplex (timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 1 θ))) =
      -(1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) := by
  rw [toComplex_timeZeroVelocity_eq_slitIntegral (by norm_num) (by norm_num)
      (circleMap_one_not_mem_halfLineSlit' hθ0 hθ1),
    toComplex_ofComplex, integral_sub_rpow_half_unitCircle hθ0 hθ1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc (Complex.I * ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          ((Real.pi : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ) / 2))
      = (Complex.I * Complex.I) * ((1 / 4 : ℂ) * ((Real.pi : ℂ) / (Real.pi : ℂ))) *
          Complex.exp (Complex.I * (θ : ℂ) / 2) := by push_cast; ring
    _ = -(1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) := by
        rw [Complex.I_mul_I, div_self hpi]; ring

/-- Pointwise evaluation on $(0, 2\pi)$ of the integrand defining `timeZeroOriginImpulse`:
$\frac{1}{2}\|v_{1/2}(e^{i\theta})\|^2 e^{i\theta} - \langle v_{1/2}(e^{i\theta}), e^{i\theta}
\rangle v_{1/2}(e^{i\theta}) = (-\frac{1}{32}, 0)$. -/
theorem timeZeroOriginImpulse_integrand_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    ((1 / 2 : ℝ) * ‖timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 1 θ))‖ ^ 2) •
        ofComplex (circleMap 0 1 θ) -
      ⟪timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 1 θ)),
        ofComplex (circleMap 0 1 θ)⟫_ℝ •
        timeZeroVelocity (1 / 2) (ofComplex (circleMap 0 1 θ)) =
      !₂[-(1 / 32 : ℝ), 0] := by
  set x := ofComplex (circleMap 0 1 θ)
  set v := timeZeroVelocity (1 / 2) x
  have hv_eq := timeZeroVelocity_half_unitCircle hθ0 hθ1
  have hv_norm : ‖v‖ = 1 / 4 := by
    rw [← norm_toComplex, hv_eq, norm_mul, norm_neg,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num),
      show Complex.I * (θ : ℂ) / 2 = Complex.I * ((θ / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hv_inner : ⟪v, x⟫_ℝ = -(1 / 4 : ℝ) * Real.cos (θ / 2) := by
    have hx_eq : x = ofComplex (circleMap 0 1 θ) := rfl
    have hv_of : v = ofComplex (-(1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2)) := by
      rw [← hv_eq, ofComplex_toComplex]
    rw [hv_of, hx_eq, inner_ofComplex]
    have hcirc : star (circleMap 0 1 θ) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      have hc : circleMap 0 1 θ = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by simp [circleMap]
      rw [hc, Complex.ext_iff]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      trivial
    have hprod : -(1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) *
        star (circleMap 0 1 θ) =
        ((-(1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (((-θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [hcirc, show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        mul_assoc, ← Complex.exp_add, show -(1 / 4 : ℂ) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by norm_num]
      congr 3; push_cast; ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg]
  have htoC : toComplex (((1 / 2 : ℝ) * ‖v‖ ^ 2) • x - ⟪v, x⟫_ℝ • v) =
      toComplex (!₂[-(1 / 32 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [toComplex_sub, toComplex_smul, toComplex_smul, hv_eq, hv_norm, hv_inner]
    have hxC : toComplex x = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
      simp [x, circleMap]
    rw [hxC, show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(1 / 4 : ℂ) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by norm_num]
    apply Complex.ext
    · have hvec : (toComplex (!₂[-(1 / 32 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).re =
          -(1 / 32 : ℝ) := by rw [toComplex_apply_re]; rfl
      rw [hvec, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have h := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h; exact h
      rw [hcos]; ring
    · have hvec : (toComplex (!₂[-(1 / 32 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).im = 0 := by
        rw [toComplex_apply_im]; rfl
      rw [hvec, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h := Real.sin_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h; exact h
      rw [hsin]; ring
  exact toComplex_inj.mp htoC

/-- Explicit evaluation of the critical origin momentum impulse:
$Y = (-\frac{\pi}{16}, 0)$. -/
theorem timeZeroOriginImpulse_eq :
    timeZeroOriginImpulse = !₂[-(Real.pi / 16), 0] := by
  have hcongr : EqOn
      (fun θ : ℝ ↦
        let x := ofComplex (circleMap 0 1 θ)
        let v := timeZeroVelocity (1 / 2) x
        ((1 / 2 : ℝ) * ‖v‖ ^ 2) • x - ⟪v, x⟫_ℝ • v)
      (fun _ : ℝ ↦ (!₂[-(1 / 32 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))
      (Ioo (0 : ℝ) (2 * Real.pi)) := fun _ hθ ↦
    timeZeroOriginImpulse_integrand_eq hθ.1 hθ.2
  rw [timeZeroOriginImpulse_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const, sub_zero]
  ext i; fin_cases i
  · simp; ring
  · simp

/-- The critical origin momentum impulse $Y = (-\frac{\pi}{16}, 0)$ is nonzero. -/
theorem timeZeroOriginImpulse_ne_zero : timeZeroOriginImpulse ≠ 0 := by
  rw [timeZeroOriginImpulse_eq]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

end Papers.arxiv_2305_15356

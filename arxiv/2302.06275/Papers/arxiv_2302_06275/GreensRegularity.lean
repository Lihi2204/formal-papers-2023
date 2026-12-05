module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.GreensKernelPDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interface $C^1(\mathbb{R})$ Regularity and Global Weak PDE for the Green's Function

Closed-form Gaussian boundary-integral evaluation, global spatial
$C^1(\mathbb{R}) \cap C^\infty(\mathbb{R} \setminus \{0\})$ regularity across the interface `x = 0`,
interface flux matching `W_y(t, 0+) = W_y(t, 0-)`, and global spatial distributional PDEs for the
explicit Green's functions `W(t, y; a)` and `G(t, x; a)` in Section 5 of Jaywan Chung, Yong-Jung
Kim, and Min-Gi Lee, *Random walk with heterogeneous sojourn time* (`arXiv:2302.06275v1`,
`SojournTime_arxiv.tex`).

## Main declarations

- **Closed-form Gaussian representation of the boundary integral**:
  `greensBoundaryTerm_eq_gaussian`, `greensW_zero_source_eq`.
- **Interface $C^1(\mathbb{R}) \cap C^\infty(\mathbb{R} \setminus \{0\})$ regularity and flux
  matching**:
  `greensInterfaceSlope`, `greensInterfaceSlope_def`, `tendsto_deriv_greensW_nhdsGT_zero`,
  `tendsto_deriv_greensW_nhdsLT_zero`, `tendsto_deriv_greensW_nhdsGT_eq_nhdsLT`,
  `hasDerivAt_greensW_zero`, `differentiable_greensW`, `continuous_deriv_greensW`,
  `contDiff_one_greensW`, `contDiffOn_greensW_compl_zero`,
  `differentiable_gammaDiff_mul_greensG`, `continuous_deriv_gammaDiff_mul_greensG`,
  `contDiff_one_gammaDiff_mul_greensG`, `contDiffOn_gammaDiff_mul_greensG_compl_zero`.
- **Global distributional PDE across the interface `x = 0`**:
  `integral_tau_mul_deriv_time_greensW`, `integral_deriv_time_greensG_eq_neg_deriv_flux`,
  `integral_deriv_time_greensG_eq_second_deriv`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 5, lines 630–710).
- Line 644 (`\gamma(\cdot) G(t, \cdot; a) \in C^1(\mathbb{R}) \cap C^\infty(\mathbb{R} \setminus
  \{0\})`): `contDiff_one_gammaDiff_mul_greensG`, `contDiffOn_gammaDiff_mul_greensG_compl_zero`.
- Line 691 (`w_y(t, 0+) = w_y(t, 0-)`): `tendsto_deriv_greensW_nhdsGT_zero`,
  `tendsto_deriv_greensW_nhdsLT_zero`, `tendsto_deriv_greensW_nhdsGT_eq_nhdsLT`,
  `hasDerivAt_greensW_zero`.
- `\eqref{GV}`, `\eqref{5.2}`: `integral_tau_mul_deriv_time_greensW`,
  `integral_deriv_time_greensG_eq_neg_deriv_flux`, `integral_deriv_time_greensG_eq_second_deriv`.

## Formalization Notes

None.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2302_06275

/-! ### Section 5.1: Closed-Form Gaussian Evaluation of `greensBoundaryTerm` -/

section ClosedFormBoundaryTerm

private lemma integral_exp_neg_sq_sub_div_sq {c : ℝ} (hc : 0 ≤ c) :
    (∫ v in Ioi (0 : ℝ), Real.exp (-v ^ 2 - c ^ 2 / v ^ 2)) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hcongr : EqOn (fun v : ℝ ↦ Real.exp (-v ^ 2 - (0 : ℝ) ^ 2 / v ^ 2))
        (fun v : ℝ ↦ Real.exp (-1 * v ^ 2)) (Ioi 0) := fun v _ ↦ by
      dsimp only
      simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_gaussian_Ioi 1, div_one]
    simp
  · let f : ℝ → ℝ := fun v ↦ Real.exp (-v ^ 2 - c ^ 2 / v ^ 2)
    have hf_meas : Measurable f :=
      Real.continuous_exp.measurable.comp
        ((measurable_id.pow_const 2).neg.sub (measurable_const.div (measurable_id.pow_const 2)))
    have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume := by
      refine (integrable_exp_neg_mul_sq zero_lt_one).integrableOn.mono'
        hf_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_nn : 0 ≤ c ^ 2 / v ^ 2 := by positivity
      linarith
    have hcf_int : IntegrableOn (fun v : ℝ ↦ (c / v ^ 2) * f v) (Ioi (0 : ℝ)) volume := by
      refine ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.const_mul (1 / c)).mono'
        ((measurable_const.div (measurable_id.pow_const 2)).mul hf_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := mem_Ioi.mp hv
      have hpos_term : 0 ≤ (c / v ^ 2) * f v := mul_nonneg (by positivity) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hpos_term]
      have hx_le : c ^ 2 / v ^ 2 ≤ Real.exp (c ^ 2 / v ^ 2) :=
        (by linarith : c ^ 2 / v ^ 2 ≤ c ^ 2 / v ^ 2 + 1).trans
          (Real.add_one_le_exp (c ^ 2 / v ^ 2))
      have hprod_le : (c ^ 2 / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2)) ≤ 1 := by
        calc
          (c ^ 2 / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2))
              ≤ Real.exp (c ^ 2 / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2)) :=
                mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hcv_le : (c / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2)) ≤ 1 / c := by
        rw [le_div_iff₀' hc_pos]
        calc
          c * ((c / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2)))
              = (c ^ 2 / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2)) := by ring
          _ ≤ 1 := hprod_le
      calc
        (c / v ^ 2) * f v
            = ((c / v ^ 2) * Real.exp (-(c ^ 2 / v ^ 2))) * Real.exp (-1 * v ^ 2) := by
                dsimp [f]
                rw [mul_assoc, ← Real.exp_add]
                congr 2; ring
        _ ≤ (1 / c) * Real.exp (-1 * v ^ 2) :=
              mul_le_mul_of_nonneg_right hcv_le (Real.exp_pos _).le
    -- Involution `φ₁(u) = c / u` on `(0, ∞)`
    let φ₁ : ℝ → ℝ := fun u ↦ c / u
    have hφ₁_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ₁ (-(c / u ^ 2)) (Ioi 0) u := by
      intro u hu
      have hu_ne : u ≠ 0 := (mem_Ioi.mp hu).ne'
      have hd : HasDerivAt (fun x : ℝ ↦ c * x⁻¹) (c * -(u ^ 2)⁻¹) u :=
        (hasDerivAt_inv hu_ne).const_mul c
      have hfn : (fun x : ℝ ↦ c * x⁻¹) = φ₁ := funext fun x ↦ (div_eq_mul_inv c x).symm
      rw [hfn] at hd
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ring
    have hφ₁_inj : InjOn φ₁ (Ioi 0) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ ≠ 0 := (mem_Ioi.mp hu₁).ne'
      have h2 : u₂ ≠ 0 := (mem_Ioi.mp hu₂).ne'
      dsimp [φ₁] at heq
      field_simp [hc_pos.ne', h1, h2] at heq
      linarith
    have hφ₁_img : φ₁ '' Ioi (0 : ℝ) = Ioi 0 := by
      ext v
      simp only [mem_image, mem_Ioi]
      refine ⟨fun ⟨u, hu, hv⟩ ↦ hv ▸ div_pos hc_pos hu, fun hv ↦ ⟨c / v, div_pos hc_pos hv, ?_⟩⟩
      dsimp [φ₁]
      field_simp [hc_pos.ne', hv.ne']
    have hjac₁ := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hφ₁_deriv hφ₁_inj f
    rw [hφ₁_img] at hjac₁
    have h_eq_cf : (∫ v in Ioi (0 : ℝ), f v) = ∫ u in Ioi (0 : ℝ), (c / u ^ 2) * f u := by
      rw [hjac₁]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hneg : |(-(c / u ^ 2) : ℝ)| = c / u ^ 2 := by
        rw [abs_neg, abs_of_pos (by positivity)]
      rw [smul_eq_mul, hneg]
      congr 1
      dsimp [f, φ₁]
      congr 1
      field_simp [hc_pos.ne', hu_pos.ne']
      ring
    -- Bijection `φ₂(v) = v - c / v` from `(0, ∞)` onto `ℝ`
    let φ₂ : ℝ → ℝ := fun v ↦ v - c / v
    have hφ₂_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt φ₂ (1 + c / v ^ 2) (Ioi 0) v := by
      intro v hv
      have hv_ne : v ≠ 0 := (mem_Ioi.mp hv).ne'
      have hd2 : HasDerivAt (fun x : ℝ ↦ c / x) (c * -(v ^ 2)⁻¹) v := by
        have h : HasDerivAt (fun x : ℝ ↦ c * x⁻¹) (c * -(v ^ 2)⁻¹) v :=
          (hasDerivAt_inv hv_ne).const_mul c
        have hfn : (fun x : ℝ ↦ c * x⁻¹) = fun x : ℝ ↦ c / x :=
          funext fun x ↦ (div_eq_mul_inv c x).symm
        rwa [hfn] at h
      have hsub : HasDerivAt φ₂ (1 - c * -(v ^ 2)⁻¹) v := (hasDerivAt_id v).sub hd2
      exact hsub.hasDerivWithinAt.congr_deriv (by ring)
    have hφ₂_inj : InjOn φ₂ (Ioi 0) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 : 0 < v₁ := mem_Ioi.mp hv₁
      have h2 : 0 < v₂ := mem_Ioi.mp hv₂
      dsimp [φ₂] at heq
      have hfac : (v₁ - v₂) * (1 + c / (v₁ * v₂)) = 0 := by
        have hdiff : (v₁ - c / v₁) - (v₂ - c / v₂) = 0 := sub_eq_zero.mpr heq
        calc
          (v₁ - v₂) * (1 + c / (v₁ * v₂))
              = (v₁ - c / v₁) - (v₂ - c / v₂) := by field_simp [h1.ne', h2.ne']; ring
          _ = 0 := hdiff
      rcases mul_eq_zero.mp hfac with h0 | hpos_bad
      · linarith
      · exfalso
        have hpos : 0 < 1 + c / (v₁ * v₂) := by positivity
        linarith
    have hφ₂_img : φ₂ '' Ioi (0 : ℝ) = univ := by
      ext w
      simp only [mem_image, mem_Ioi, mem_univ, iff_true]
      let disc := Real.sqrt (w ^ 2 + 4 * c)
      have hdisc_gt : |w| < disc := by
        dsimp [disc]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
      let v := (w + disc) / 2
      have hv_pos : 0 < v := by
        dsimp [v]; linarith [neg_abs_le w]
      have hv_sq : v ^ 2 - w * v = c := by
        have hdsq : disc ^ 2 = w ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
        dsimp [v]
        linarith
      refine ⟨v, hv_pos, ?_⟩
      dsimp [φ₂]
      field_simp [hv_pos.ne']
      nlinarith
    let g : ℝ → ℝ := fun w ↦ Real.exp (-2 * c) * Real.exp (-1 * w ^ 2)
    have hjac₂ := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hφ₂_deriv hφ₂_inj g
    rw [hφ₂_img, setIntegral_univ] at hjac₂
    have h_rhs_val : (∫ w : ℝ, g w) = Real.sqrt Real.pi * Real.exp (-2 * c) := by
      dsimp [g]
      rw [MeasureTheory.integral_const_mul, integral_gaussian 1, div_one, mul_comm]
    have h_lhs_congr :
        (∫ v in Ioi (0 : ℝ), |1 + c / v ^ 2| • g (φ₂ v)) =
          ∫ v in Ioi (0 : ℝ), (f v + (c / v ^ 2) * f v) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := mem_Ioi.mp hv
      have habs : |1 + c / v ^ 2| = 1 + c / v ^ 2 := abs_of_pos (by positivity)
      rw [smul_eq_mul, habs]
      dsimp [g, φ₂, f]
      rw [← Real.exp_add]
      have hexp_eq : -2 * c + -1 * (v - c / v) ^ 2 = -v ^ 2 - c ^ 2 / v ^ 2 := by
        field_simp [hv_pos.ne']; ring
      rw [hexp_eq]
      ring
    rw [h_lhs_congr, integral_add hf_int hcf_int, ← h_eq_cf, h_rhs_val] at hjac₂
    linarith

/-- Closed-form Gaussian evaluation of `greensBoundaryTerm`: for every `t > 0` and `y, a : ℝ`,
the improper integral `greensBoundaryTerm t y a` equals
`((√2 - 1) / √(π t)) * exp(-(|a| / √(γ(a)) + |y| / √(γ(y)))² / (4 t))`. -/
theorem greensBoundaryTerm_eq_gaussian {t y a : ℝ} (ht : 0 < t) :
    greensBoundaryTerm t y a =
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-((|a| / Real.sqrt (gammaDiff a) +
          |y| / Real.sqrt (gammaDiff y)) ^ 2) / (4 * t)) := by
  have hγa : 0 < gammaDiff a := gammaDiff_pos a
  have hγy : 0 < gammaDiff y := gammaDiff_pos y
  by_cases hy : y = 0
  · subst hy
    rw [greensBoundaryTerm_zero ht, interfaceBoundaryG_def]
    simp only [abs_zero, zero_div, add_zero]
    congr 2
    rw [div_pow, sq_abs, Real.sq_sqrt hγa.le]
    field_simp [hγa.ne', ht.ne']
  · let β : ℝ := |y| / Real.sqrt (4 * gammaDiff y * t)
    let α : ℝ := |a| / Real.sqrt (4 * gammaDiff a * t)
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hα_nn : 0 ≤ α := by dsimp [α]; positivity
    have hy_sq : y ^ 2 = 4 * gammaDiff y * t * β ^ 2 := by
      dsimp [β]
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
      field_simp [hγy.ne', ht.ne']
    have ha_sq : a ^ 2 = 4 * gammaDiff a * t * α ^ 2 := by
      dsimp [α]
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
      field_simp [hγa.ne', ht.ne']
    let ψ : ℝ → ℝ := fun v ↦ Real.sqrt (v ^ 2 + β ^ 2)
    have hψ_deriv : ∀ v ∈ Ioi (0 : ℝ),
        HasDerivWithinAt ψ (v / Real.sqrt (v ^ 2 + β ^ 2)) (Ioi 0) v := by
      intro v _
      have hrad : 0 < v ^ 2 + β ^ 2 := by positivity
      have h_inner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + β ^ 2) (2 * v) v := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + β ^ 2) (↑(2 : ℕ) * v ^ (2 - 1) + 0) v :=
          (hasDerivAt_pow 2 v).add (hasDerivAt_const v (β ^ 2))
        exact h1.congr_deriv (by ring)
      have hd : HasDerivAt ψ ((2 * v) / (2 * Real.sqrt (v ^ 2 + β ^ 2))) v :=
        h_inner.sqrt hrad.ne'
      refine hd.hasDerivWithinAt.congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hrad).ne']
    have hψ_inj : InjOn ψ (Ioi 0) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 : 0 < v₁ := mem_Ioi.mp hv₁
      have h2 : 0 < v₂ := mem_Ioi.mp hv₂
      dsimp [ψ] at heq
      have hsq : v₁ ^ 2 + β ^ 2 = v₂ ^ 2 + β ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ v₁ ^ 2 + β ^ 2), heq,
          Real.sq_sqrt (by positivity)]
      nlinarith
    have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi β := by
      ext η
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv_pos : 0 < v := mem_Ioi.mp hv
        dsimp [ψ]
        calc
          β = Real.sqrt (β ^ 2) := (Real.sqrt_sq hβ_pos.le).symm
          _ < Real.sqrt (v ^ 2 + β ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg β) (by linarith [sq_pos_of_pos hv_pos])
      · intro hη
        have hdiff_pos : 0 < η ^ 2 - β ^ 2 := by nlinarith
        refine ⟨Real.sqrt (η ^ 2 - β ^ 2), Real.sqrt_pos.mpr hdiff_pos, ?_⟩
        dsimp [ψ]
        rw [Real.sq_sqrt hdiff_pos.le, sub_add_cancel, Real.sqrt_sq (hβ_pos.trans hη).le]
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hψ_deriv hψ_inj (greensIntegrand t y a)
    rw [hψ_img] at hjac
    have hcongr :
        (∫ v in Ioi (0 : ℝ),
          |v / Real.sqrt (v ^ 2 + β ^ 2)| • greensIntegrand t y a (ψ v)) =
        (Real.exp (-α ^ 2 - β ^ 2) / Real.sqrt t) *
          ∫ v in Ioi (0 : ℝ), Real.exp (-v ^ 2 - (α * β) ^ 2 / v ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := mem_Ioi.mp hv
      have hrad_pos : 0 < v ^ 2 + β ^ 2 := by positivity
      have hψ_sq : (ψ v) ^ 2 = v ^ 2 + β ^ 2 := Real.sq_sqrt hrad_pos.le
      have hden_eq : t - y ^ 2 / (4 * gammaDiff y * (ψ v) ^ 2) =
          t * v ^ 2 / (v ^ 2 + β ^ 2) := by
        rw [hy_sq, hψ_sq]
        field_simp [hγy.ne', hrad_pos.ne']
        ring
      have hsqrt_den : Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (ψ v) ^ 2)) =
          Real.sqrt t * v / Real.sqrt (v ^ 2 + β ^ 2) := by
        rw [hden_eq, Real.sqrt_div (by positivity), Real.sqrt_mul ht.le, Real.sqrt_sq hv_pos.le]
      have hexp1_arg : -a ^ 2 / (4 * gammaDiff a * (t - y ^ 2 / (4 * gammaDiff y * (ψ v) ^ 2))) =
          -α ^ 2 - (α * β) ^ 2 / v ^ 2 := by
        rw [hden_eq, ha_sq]
        field_simp [hγa.ne', ht.ne', hv_pos.ne', hrad_pos.ne']
        ring
      rw [smul_eq_mul, abs_of_pos (by positivity), greensIntegrand_def, hsqrt_den, hexp1_arg,
        hψ_sq]
      have hsq_rad_ne : Real.sqrt (v ^ 2 + β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      have hsq_t_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      calc
        (v / Real.sqrt (v ^ 2 + β ^ 2)) *
            (Real.exp (-α ^ 2 - (α * β) ^ 2 / v ^ 2) *
              (Real.exp (-(v ^ 2 + β ^ 2)) / (Real.sqrt t * v / Real.sqrt (v ^ 2 + β ^ 2))))
            = (Real.exp (-α ^ 2 - (α * β) ^ 2 / v ^ 2) * Real.exp (-(v ^ 2 + β ^ 2))) /
                Real.sqrt t := by
              field_simp [hv_pos.ne', hsq_rad_ne, hsq_t_ne]
        _ = (Real.exp (-α ^ 2 - β ^ 2) / Real.sqrt t) *
              Real.exp (-v ^ 2 - (α * β) ^ 2 / v ^ 2) := by
              have heq_exp :
                  Real.exp (-α ^ 2 - (α * β) ^ 2 / v ^ 2) * Real.exp (-(v ^ 2 + β ^ 2)) =
                    Real.exp (-α ^ 2 - β ^ 2) * Real.exp (-v ^ 2 - (α * β) ^ 2 / v ^ 2) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1; ring
              rw [heq_exp, mul_div_right_comm]
    rw [greensBoundaryTerm_def]
    change (2 * (Real.sqrt 2 - 1) / Real.pi) * ∫ η in Ioi β, greensIntegrand t y a η = _
    rw [hjac, hcongr, integral_exp_neg_sq_sub_div_sq (mul_nonneg hα_nn hβ_pos.le)]
    have hexp_sum :
        Real.exp (-α ^ 2 - β ^ 2) * Real.exp (-2 * (α * β)) =
          Real.exp (-((|a| / Real.sqrt (gammaDiff a) +
            |y| / Real.sqrt (gammaDiff y)) ^ 2) / (4 * t)) := by
      rw [← Real.exp_add]
      congr 1
      have hα_rew : α = (|a| / Real.sqrt (gammaDiff a)) / (2 * Real.sqrt t) := by
        dsimp [α]
        rw [show 4 * gammaDiff a * t = 2 ^ 2 * gammaDiff a * t by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        field_simp [(Real.sqrt_pos.mpr hγa).ne', (Real.sqrt_pos.mpr ht).ne']
      have hβ_rew : β = (|y| / Real.sqrt (gammaDiff y)) / (2 * Real.sqrt t) := by
        dsimp [β]
        rw [show 4 * gammaDiff y * t = 2 ^ 2 * gammaDiff y * t by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        field_simp [(Real.sqrt_pos.mpr hγy).ne', (Real.sqrt_pos.mpr ht).ne']
      have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have h1 : -α ^ 2 - β ^ 2 + -2 * (α * β) = -(α + β) ^ 2 := by ring
      rw [h1, hα_rew, hβ_rew]
      field_simp [(Real.sqrt_pos.mpr ht).ne', ht.ne']
      rw [hsq_t]
      ring
    have hπ_pos : 0 < Real.pi := Real.pi_pos
    have hsq_πt : Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t :=
      Real.sqrt_mul hπ_pos.le t
    have hsq_π : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hπ_pos.le
    calc
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
          ((Real.exp (-α ^ 2 - β ^ 2) / Real.sqrt t) *
            ((Real.sqrt Real.pi / 2) * Real.exp (-2 * (α * β))))
          = ((2 * (Real.sqrt 2 - 1) * Real.sqrt Real.pi) / (2 * Real.pi * Real.sqrt t)) *
              (Real.exp (-α ^ 2 - β ^ 2) * Real.exp (-2 * (α * β))) := by ring
      _ = ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
            Real.exp (-((|a| / Real.sqrt (gammaDiff a) +
              |y| / Real.sqrt (gammaDiff y)) ^ 2) / (4 * t)) := by
            rw [hexp_sum, hsq_πt]
            congr 1
            field_simp [hπ_pos.ne', (Real.sqrt_pos.mpr hπ_pos).ne', (Real.sqrt_pos.mpr ht).ne']
            rw [hsq_π]

/-- Closed-form Gaussian formula for `greensW` when the source is at the interface `a = 0`:
`W(t, y; 0) = ((√2 - 1) / √(π t)) * exp(-y² / (4 γ(y) t))` for all `t > 0` and `y : ℝ`. -/
theorem greensW_zero_source_eq {t y : ℝ} (ht : 0 < t) :
    greensW t y 0 =
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-y ^ 2 / (4 * gammaDiff y * t)) := by
  have hγy : 0 < gammaDiff y := gammaDiff_pos y
  rw [greensW_def]
  split_ifs with hy
  · subst hy
    rw [interfaceBoundaryG_def]
  · have hrefl : greensReflectedTerm t y 0 = 0 := by
      rw [greensReflectedTerm_def]
      simp
    rw [hrefl, add_zero, greensBoundaryTerm_eq_gaussian ht]
    simp only [abs_zero, zero_div, zero_add]
    congr 2
    rw [div_pow, sq_abs, Real.sq_sqrt hγy.le]
    field_simp [hγy.ne', ht.ne']

end ClosedFormBoundaryTerm

/-! ### Section 5.1: Spatial $C^1(\mathbb{R})$ Regularity and Interface Flux Matching -/

section SpatialC1Regularity

/-- Common spatial derivative `∂_y W(t, 0; a) = W_y(t, 0+; a) = W_y(t, 0-; a)` of the Green's
function across the interface `y = 0` for `t > 0` (Section 5.1, line 691). -/
def greensInterfaceSlope (t a : ℝ) : ℝ :=
  ((2 - Real.sqrt 2) * a / (2 * t * Real.sqrt (Real.pi * t))) *
    Real.exp (-a ^ 2 / (4 * gammaDiff a * t))

/-- Definitional unfolding lemma for `greensInterfaceSlope`. -/
theorem greensInterfaceSlope_def (t a : ℝ) :
    greensInterfaceSlope t a =
      ((2 - Real.sqrt 2) * a / (2 * t * Real.sqrt (Real.pi * t))) *
        Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) := by
  unfold greensInterfaceSlope
  rfl

private def greensWPosBranch (t a y : ℝ) : ℝ :=
  ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
      Real.exp (-((|a| / Real.sqrt (gammaDiff a) + Real.sqrt 2 * y) ^ 2) / (4 * t)) +
    if 0 < a then
      (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
        (Real.exp (-((y - a) ^ 2) / (2 * t)) - Real.exp (-((y + a) ^ 2) / (2 * t)))
    else 0

private def greensWNegBranch (t a y : ℝ) : ℝ :=
  ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
      Real.exp (-((|a| / Real.sqrt (gammaDiff a) - y) ^ 2) / (4 * t)) +
    if a < 0 then
      (1 / (2 * Real.sqrt (Real.pi * t))) *
        (Real.exp (-((y - a) ^ 2) / (4 * t)) - Real.exp (-((y + a) ^ 2) / (4 * t)))
    else 0

private lemma contDiff_greensWPosBranch (t a : ℝ) :
    ContDiff ℝ ⊤ (greensWPosBranch t a) := by
  unfold greensWPosBranch
  by_cases ha : 0 < a <;> simp only [ha, ↓reduceIte] <;> fun_prop

private lemma contDiff_greensWNegBranch (t a : ℝ) :
    ContDiff ℝ ⊤ (greensWNegBranch t a) := by
  unfold greensWNegBranch
  by_cases ha : a < 0 <;> simp only [ha, ↓reduceIte] <;> fun_prop

private lemma greensW_eq_posBranch_of_nonneg {t y a : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    greensW t y a = greensWPosBranch t a y := by
  have hγa : 0 < gammaDiff a := gammaDiff_pos a
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [greensW_at_zero, interfaceBoundaryG_def]
    dsimp [greensWPosBranch]
    have h0 : -(((0 : ℝ) - a) ^ 2) = -(((0 : ℝ) + a) ^ 2) := by ring
    have h_if : (if 0 < a then
        (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          (Real.exp (-(((0 : ℝ) - a) ^ 2) / (2 * t)) -
            Real.exp (-(((0 : ℝ) + a) ^ 2) / (2 * t))) else 0) = 0 := by
      split_ifs
      · rw [h0, sub_self, mul_zero]
      · rfl
    rw [h_if, add_zero, mul_zero, add_zero]
    congr 2
    rw [div_pow, sq_abs, Real.sq_sqrt hγa.le]
    field_simp [hγa.ne', ht.ne']
  · rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy_pos.ne',
      greensBoundaryTerm_eq_gaussian ht, greensReflectedTerm_def]
    dsimp [greensWPosBranch]
    have hy_term : |y| / Real.sqrt (gammaDiff y) = Real.sqrt 2 * y := by
      rw [abs_of_pos hy_pos, gammaDiff_of_pos hy_pos, Real.sqrt_inv, div_inv_eq_mul, mul_comm]
    rw [hy_term]
    congr 1
    by_cases ha : 0 < a
    · have hcond : (0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0) := Or.inl ⟨ha, hy_pos⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        gammaDiff_of_pos hy_pos]
      have hpre : (2⁻¹ : ℝ) / Real.sqrt (4 * Real.pi * 2⁻¹ * t) =
          1 / (2 * Real.sqrt (2 * Real.pi * t)) := by
        rw [show 4 * Real.pi * (2⁻¹ : ℝ) * t = 2 * Real.pi * t by ring]; ring
      rw [hpre, show 4 * (2⁻¹ : ℝ) * t = 2 * t by ring]
    · have hcond : ¬((0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0)) := by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact ha h1
        · linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma greensW_eq_negBranch_of_nonpos {t y a : ℝ} (ht : 0 < t) (hy : y ≤ 0) :
    greensW t y a = greensWNegBranch t a y := by
  have hγa : 0 < gammaDiff a := gammaDiff_pos a
  rcases eq_or_lt_of_le hy with rfl | hy_neg
  · rw [greensW_at_zero, interfaceBoundaryG_def]
    dsimp [greensWNegBranch]
    have h0 : -(((0 : ℝ) - a) ^ 2) = -(((0 : ℝ) + a) ^ 2) := by ring
    have h_if : (if a < 0 then
        (1 / (2 * Real.sqrt (Real.pi * t))) *
          (Real.exp (-(((0 : ℝ) - a) ^ 2) / (4 * t)) -
            Real.exp (-(((0 : ℝ) + a) ^ 2) / (4 * t))) else 0) = 0 := by
      split_ifs
      · rw [h0, sub_self, mul_zero]
      · rfl
    rw [h_if, add_zero, sub_zero]
    congr 2
    rw [div_pow, sq_abs, Real.sq_sqrt hγa.le]
    field_simp [hγa.ne', ht.ne']
  · rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy_neg.ne,
      greensBoundaryTerm_eq_gaussian ht, greensReflectedTerm_def]
    dsimp [greensWNegBranch]
    have hy_term : |y| / Real.sqrt (gammaDiff y) = -y := by
      rw [abs_of_neg hy_neg, gammaDiff_of_neg hy_neg, Real.sqrt_one, div_one]
    rw [hy_term, sub_eq_add_neg]
    congr 1
    by_cases ha : a < 0
    · have hcond : (0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0) := Or.inr ⟨ha, hy_neg⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        gammaDiff_of_neg hy_neg]
      have hsq : Real.sqrt (4 * Real.pi * (1 : ℝ) * t) = 2 * Real.sqrt (Real.pi * t) := by
        rw [show 4 * Real.pi * (1 : ℝ) * t = 2 ^ 2 * (Real.pi * t) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [hsq, show 4 * (1 : ℝ) * t = 4 * t by ring]
    · have hcond : ¬((0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0)) := by
        rintro (⟨_, h1⟩ | ⟨h2, _⟩)
        · linarith
        · exact ha h2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

private lemma hasDerivAt_greensWPosBranch_zero {t a : ℝ} (ht : 0 < t) :
    HasDerivAt (greensWPosBranch t a) (greensInterfaceSlope t a) 0 := by
  have hγa : 0 < gammaDiff a := gammaDiff_pos a
  let A : ℝ := |a| / Real.sqrt (gammaDiff a)
  have hA_sq : -((A + Real.sqrt 2 * (0 : ℝ)) ^ 2) / (4 * t) =
      -a ^ 2 / (4 * gammaDiff a * t) := by
    dsimp [A]
    rw [mul_zero, add_zero, div_pow, sq_abs, Real.sq_sqrt hγa.le]
    field_simp [hγa.ne', ht.ne']
  have hb_arg : HasDerivAt (fun y : ℝ ↦ -((A + Real.sqrt 2 * y) ^ 2) / (4 * t))
      (-(2 * A * Real.sqrt 2) / (4 * t)) 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ A + Real.sqrt 2 * y) (Real.sqrt 2) 0 := by
      have h : HasDerivAt (fun y : ℝ ↦ A + Real.sqrt 2 * y) (0 + Real.sqrt 2 * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt 2))
      exact h.congr_deriv (by ring)
    have hsq := ((hasDerivAt_pow 2 (A + Real.sqrt 2 * (0 : ℝ))).comp (0 : ℝ) hlin).neg.div_const
      (4 * t)
    exact hsq.congr_deriv (by ring)
  have hb : HasDerivAt
      (fun y : ℝ ↦ ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-((A + Real.sqrt 2 * y) ^ 2) / (4 * t)))
      (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * (-(2 * A * Real.sqrt 2) / (4 * t)))) 0 := by
    have hexp := (Real.hasDerivAt_exp _).comp (0 : ℝ) hb_arg
    rw [hA_sq] at hexp
    exact hexp.const_mul _
  unfold greensWPosBranch
  change HasDerivAt (fun y : ℝ ↦
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-((A + Real.sqrt 2 * y) ^ 2) / (4 * t)) + _) _ 0
  by_cases ha : 0 < a
  · simp only [ha, ↓reduceIte]
    have hA_pos : A = Real.sqrt 2 * a := by
      dsimp [A]
      rw [abs_of_pos ha, gammaDiff_of_pos ha, Real.sqrt_inv, div_inv_eq_mul, mul_comm]
    have hr1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-((y - a) ^ 2) / (2 * t)))
        (Real.exp (-a ^ 2 / (2 * t)) * (a / t)) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - a) 1 0 := (hasDerivAt_id 0).sub_const a
      have h2 := ((hasDerivAt_pow 2 ((0 : ℝ) - a)).comp (0 : ℝ) h1).neg.div_const (2 * t)
      have h3 := (Real.hasDerivAt_exp _).comp (0 : ℝ) h2
      refine h3.congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply]
      have hexp0 : -(((0 : ℝ) - a) ^ 2) / (2 * t) = -a ^ 2 / (2 * t) := by ring
      rw [hexp0]
      field_simp [ht.ne']; ring
    have hr2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-((y + a) ^ 2) / (2 * t)))
        (Real.exp (-a ^ 2 / (2 * t)) * (-a / t)) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + a) 1 0 := (hasDerivAt_id 0).add_const a
      have h2 := ((hasDerivAt_pow 2 ((0 : ℝ) + a)).comp (0 : ℝ) h1).neg.div_const (2 * t)
      have h3 := (Real.hasDerivAt_exp _).comp (0 : ℝ) h2
      refine h3.congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply]
      have hexp0 : -(((0 : ℝ) + a) ^ 2) / (2 * t) = -a ^ 2 / (2 * t) := by ring
      rw [hexp0]
      field_simp [ht.ne']; ring
    have hr := (hr1.sub hr2).const_mul (1 / (2 * Real.sqrt (2 * Real.pi * t)))
    refine (hb.add hr).congr_deriv ?_
    rw [greensInterfaceSlope_def, hA_pos, gammaDiff_of_pos ha]
    have h4 : 4 * (2⁻¹ : ℝ) * t = 2 * t := by ring
    rw [h4]
    have hsq2_t : Real.sqrt (2 * Real.pi * t) = Real.sqrt 2 * Real.sqrt (Real.pi * t) := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sqrt_mul (by norm_num)]
    rw [hsq2_t]
    have hne1 : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [ht.ne', hne1, hne2]
    have hsq2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2']
    have hsq2_4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, hsq2']
      norm_num
    ring_nf
    simp only [hsq2', hsq2_3, hsq2_4]
    ring
  · simp only [ha, ↓reduceIte]
    have ha_le : a ≤ 0 := not_lt.mp ha
    refine (hb.add (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_deriv ?_
    rw [add_zero, greensInterfaceSlope_def]
    rcases eq_or_lt_of_le ha_le with rfl | ha_neg
    · dsimp [A]; simp
    · have hA_neg : A = -a := by
        dsimp [A]
        rw [abs_of_neg ha_neg, gammaDiff_of_neg ha_neg, Real.sqrt_one, div_one]
      rw [hA_neg]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne1 : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
      field_simp [ht.ne', hne1]
      ring_nf
      simp only [hsq2]
      ring

private lemma hasDerivAt_greensWNegBranch_zero {t a : ℝ} (ht : 0 < t) :
    HasDerivAt (greensWNegBranch t a) (greensInterfaceSlope t a) 0 := by
  have hγa : 0 < gammaDiff a := gammaDiff_pos a
  let A : ℝ := |a| / Real.sqrt (gammaDiff a)
  have hA_sq : -((A - (0 : ℝ)) ^ 2) / (4 * t) = -a ^ 2 / (4 * gammaDiff a * t) := by
    dsimp [A]
    rw [sub_zero, div_pow, sq_abs, Real.sq_sqrt hγa.le]
    field_simp [hγa.ne', ht.ne']
  have hb_arg : HasDerivAt (fun y : ℝ ↦ -((A - y) ^ 2) / (4 * t)) (A / (2 * t)) 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ A - y) (-1) 0 := by
      have h : HasDerivAt (fun y : ℝ ↦ A - y) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) A).sub (hasDerivAt_id (0 : ℝ))
      exact h.congr_deriv (by ring)
    have hsq := ((hasDerivAt_pow 2 (A - (0 : ℝ))).comp (0 : ℝ) hlin).neg.div_const (4 * t)
    refine hsq.congr_deriv ?_
    field_simp [ht.ne']; ring
  have hb : HasDerivAt
      (fun y : ℝ ↦ ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-((A - y) ^ 2) / (4 * t)))
      (((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * (A / (2 * t)))) 0 := by
    have hexp := (Real.hasDerivAt_exp _).comp (0 : ℝ) hb_arg
    rw [hA_sq] at hexp
    exact hexp.const_mul _
  unfold greensWNegBranch
  change HasDerivAt (fun y : ℝ ↦
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-((A - y) ^ 2) / (4 * t)) + _) _ 0
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte]
    have hA_neg : A = -a := by
      dsimp [A]
      rw [abs_of_neg ha, gammaDiff_of_neg ha, Real.sqrt_one, div_one]
    have hr1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-((y - a) ^ 2) / (4 * t)))
        (Real.exp (-a ^ 2 / (4 * t)) * (a / (2 * t))) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - a) 1 0 := (hasDerivAt_id 0).sub_const a
      have h2 := ((hasDerivAt_pow 2 ((0 : ℝ) - a)).comp (0 : ℝ) h1).neg.div_const (4 * t)
      have h3 := (Real.hasDerivAt_exp _).comp (0 : ℝ) h2
      refine h3.congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply]
      have hexp0 : -(((0 : ℝ) - a) ^ 2) / (4 * t) = -a ^ 2 / (4 * t) := by ring
      rw [hexp0]
      field_simp [ht.ne']; ring
    have hr2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-((y + a) ^ 2) / (4 * t)))
        (Real.exp (-a ^ 2 / (4 * t)) * (-a / (2 * t))) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + a) 1 0 := (hasDerivAt_id 0).add_const a
      have h2 := ((hasDerivAt_pow 2 ((0 : ℝ) + a)).comp (0 : ℝ) h1).neg.div_const (4 * t)
      have h3 := (Real.hasDerivAt_exp _).comp (0 : ℝ) h2
      refine h3.congr_deriv ?_
      simp only [Function.comp_apply, Pi.neg_apply]
      have hexp0 : -(((0 : ℝ) + a) ^ 2) / (4 * t) = -a ^ 2 / (4 * t) := by ring
      rw [hexp0]
      field_simp [ht.ne']; ring
    have hr := (hr1.sub hr2).const_mul (1 / (2 * Real.sqrt (Real.pi * t)))
    refine (hb.add hr).congr_deriv ?_
    rw [greensInterfaceSlope_def, hA_neg, gammaDiff_of_neg ha, show 4 * (1 : ℝ) * t = 4 * t by ring]
    have hne1 : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
    field_simp [ht.ne', hne1]
    ring
  · simp only [ha, ↓reduceIte]
    have ha_nn : 0 ≤ a := not_lt.mp ha
    refine (hb.add (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_deriv ?_
    rw [add_zero, greensInterfaceSlope_def]
    rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
    · dsimp [A]; simp
    · have hA_pos : A = Real.sqrt 2 * a := by
        dsimp [A]
        rw [abs_of_pos ha_pos, gammaDiff_of_pos ha_pos, Real.sqrt_inv, div_inv_eq_mul, mul_comm]
      rw [hA_pos]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne1 : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
      field_simp [ht.ne', hne1]
      ring_nf
      simp only [hsq2]
      ring

private lemma deriv_greensW_eq_posBranch {t y a : ℝ} (ht : 0 < t) (hy : 0 < y) :
    deriv (fun w ↦ greensW t w a) y = deriv (greensWPosBranch t a) y := by
  have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y] greensWPosBranch t a := by
    filter_upwards [Ioi_mem_nhds hy] with w hw
    exact greensW_eq_posBranch_of_nonneg ht (mem_Ioi.mp hw).le
  exact hev.deriv_eq

private lemma deriv_greensW_eq_negBranch {t y a : ℝ} (ht : 0 < t) (hy : y < 0) :
    deriv (fun w ↦ greensW t w a) y = deriv (greensWNegBranch t a) y := by
  have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y] greensWNegBranch t a := by
    filter_upwards [Iio_mem_nhds hy] with w hw
    exact greensW_eq_negBranch_of_nonpos ht (mem_Iio.mp hw).le
  exact hev.deriv_eq

/-- Right-hand spatial derivative limit `W_y(t, 0+; a) = greensInterfaceSlope t a`
(Section 5.1, line 691). -/
theorem tendsto_deriv_greensW_nhdsGT_zero {t a : ℝ} (ht : 0 < t) :
    Tendsto (deriv (fun y ↦ greensW t y a)) (𝓝[>] 0) (𝓝 (greensInterfaceSlope t a)) := by
  have hcont : Continuous (deriv (greensWPosBranch t a)) :=
    (contDiff_greensWPosBranch t a).continuous_deriv (by decide)
  have h0 : deriv (greensWPosBranch t a) 0 = greensInterfaceSlope t a :=
    (hasDerivAt_greensWPosBranch_zero ht).deriv
  have hlim : Tendsto (deriv (greensWPosBranch t a)) (𝓝[>] 0) (𝓝 (greensInterfaceSlope t a)) := by
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (deriv_greensW_eq_posBranch ht hy).symm

/-- Left-hand spatial derivative limit `W_y(t, 0-; a) = greensInterfaceSlope t a`
(Section 5.1, line 691). -/
theorem tendsto_deriv_greensW_nhdsLT_zero {t a : ℝ} (ht : 0 < t) :
    Tendsto (deriv (fun y ↦ greensW t y a)) (𝓝[<] 0) (𝓝 (greensInterfaceSlope t a)) := by
  have hcont : Continuous (deriv (greensWNegBranch t a)) :=
    (contDiff_greensWNegBranch t a).continuous_deriv (by decide)
  have h0 : deriv (greensWNegBranch t a) 0 = greensInterfaceSlope t a :=
    (hasDerivAt_greensWNegBranch_zero ht).deriv
  have hlim : Tendsto (deriv (greensWNegBranch t a)) (𝓝[<] 0) (𝓝 (greensInterfaceSlope t a)) := by
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (deriv_greensW_eq_negBranch ht hy).symm

/-- Interface flux matching `W_y(t, 0+; a) = W_y(t, 0-; a)` across `y = 0`
(Section 5.1, line 691). -/
theorem tendsto_deriv_greensW_nhdsGT_eq_nhdsLT {t a : ℝ} (ht : 0 < t) :
    ∃ L : ℝ,
      Tendsto (deriv (fun y ↦ greensW t y a)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (deriv (fun y ↦ greensW t y a)) (𝓝[<] 0) (𝓝 L) :=
  ⟨greensInterfaceSlope t a,
    tendsto_deriv_greensW_nhdsGT_zero ht,
    tendsto_deriv_greensW_nhdsLT_zero ht⟩

/-- Two-sided spatial differentiability of `W(t, ·; a)` at the interface `y = 0` for `t > 0`. -/
theorem hasDerivAt_greensW_zero {t a : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y ↦ greensW t y a) (greensInterfaceSlope t a) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hpos := hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_greensWPosBranch_zero (t := t) (a := a) ht)
  have hneg := hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_greensWNegBranch_zero (t := t) (a := a) ht)
  rw [Metric.tendsto_nhdsWithin_nhds] at hpos hneg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hpos ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hneg ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy_mem hy_dist ↦ ?_⟩
  have hy_ne : y ≠ 0 := mem_compl_singleton_iff.mp hy_mem
  rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
  · have h_eq : y⁻¹ • (greensW t (0 + y) a - greensW t 0 a) =
        y⁻¹ • (greensWNegBranch t a (0 + y) - greensWNegBranch t a 0) := by
      rw [zero_add, greensW_eq_negBranch_of_nonpos ht hy_lt.le,
        greensW_eq_negBranch_of_nonpos ht le_rfl]
    rw [h_eq]
    exact hδ₂ hy_mem (hy_dist.trans_le (min_le_right _ _))
  · have h_eq : y⁻¹ • (greensW t (0 + y) a - greensW t 0 a) =
        y⁻¹ • (greensWPosBranch t a (0 + y) - greensWPosBranch t a 0) := by
      rw [zero_add, greensW_eq_posBranch_of_nonneg ht hy_gt.le,
        greensW_eq_posBranch_of_nonneg ht le_rfl]
    rw [h_eq]
    exact hδ₁ hy_mem (hy_dist.trans_le (min_le_left _ _))

/-- Global spatial differentiability of `W(t, ·; a)` on all of `ℝ` for `t > 0`. -/
theorem differentiable_greensW {t a : ℝ} (ht : 0 < t) :
    Differentiable ℝ (fun y ↦ greensW t y a) := by
  intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y] greensWNegBranch t a := by
      filter_upwards [Iio_mem_nhds hy_neg] with w hw
      exact greensW_eq_negBranch_of_nonpos ht (mem_Iio.mp hw).le
    exact (((contDiff_greensWNegBranch t a).differentiable
      (by decide)).differentiableAt.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt
  · exact (hasDerivAt_greensW_zero ht).differentiableAt
  · have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y] greensWPosBranch t a := by
      filter_upwards [Ioi_mem_nhds hy_pos] with w hw
      exact greensW_eq_posBranch_of_nonneg ht (mem_Ioi.mp hw).le
    exact (((contDiff_greensWPosBranch t a).differentiable
      (by decide)).differentiableAt.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt

/-- Continuity of the spatial derivative `∂_y W(t, ·; a)` across `y = 0` on all of `ℝ`. -/
theorem continuous_deriv_greensW {t a : ℝ} (ht : 0 < t) :
    Continuous (deriv (fun y ↦ greensW t y a)) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : deriv (fun w ↦ greensW t w a) =ᶠ[𝓝 y] deriv (greensWNegBranch t a) := by
      filter_upwards [Iio_mem_nhds hy_neg] with w hw
      exact deriv_greensW_eq_negBranch ht hw
    exact (((contDiff_greensWNegBranch t a).continuous_deriv
      (by decide)).continuousAt).congr hev.symm
  · rw [ContinuousAt, (hasDerivAt_greensW_zero ht).deriv, Metric.tendsto_nhds]
    have hgt := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_deriv_greensW_nhdsGT_zero (t := t) (a := a) ht)
    have hlt := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_deriv_greensW_nhdsLT_zero (t := t) (a := a) ht)
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hgt ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hlt ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw ↦ ?_⟩
    rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
    · exact hδ₂ hw_neg (hw.trans_le (min_le_right _ _))
    · rw [(hasDerivAt_greensW_zero ht).deriv, dist_self]; exact hε
    · exact hδ₁ hw_pos (hw.trans_le (min_le_left _ _))
  · have hev : deriv (fun w ↦ greensW t w a) =ᶠ[𝓝 y] deriv (greensWPosBranch t a) := by
      filter_upwards [Ioi_mem_nhds hy_pos] with w hw
      exact deriv_greensW_eq_posBranch ht hw
    exact (((contDiff_greensWPosBranch t a).continuous_deriv
      (by decide)).continuousAt).congr hev.symm

/-- Global `C^1(ℝ)` spatial regularity of `W(t, ·; a)` for `t > 0`
(Section 5, lines 644, 690–691). -/
theorem contDiff_one_greensW {t a : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun y ↦ greensW t y a) :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_greensW ht, continuous_deriv_greensW ht⟩

/-- Smoothness `W(t, ·; a) ∈ C^∞(ℝ \ {0})` away from the interface for `t > 0`
(Section 5, line 644). -/
theorem contDiffOn_greensW_compl_zero {t a : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ⊤ (fun y ↦ greensW t y a) ({0}ᶜ) := by
  intro y hy
  have hy_ne : y ≠ 0 := mem_compl_singleton_iff.mp hy
  rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
  · have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y] greensWNegBranch t a := by
      filter_upwards [Iio_mem_nhds hy_neg] with w hw
      exact greensW_eq_negBranch_of_nonpos ht (mem_Iio.mp hw).le
    exact ((contDiff_greensWNegBranch t a).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun w ↦ greensW t w a) =ᶠ[𝓝 y] greensWPosBranch t a := by
      filter_upwards [Ioi_mem_nhds hy_pos] with w hw
      exact greensW_eq_posBranch_of_nonneg ht (mem_Ioi.mp hw).le
    exact ((contDiff_greensWPosBranch t a).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma gammaDiff_mul_greensG_eq_greensW_apply (t x a : ℝ) :
    gammaDiff x * greensG t x a = greensW t x a := by
  rw [greensG_def, ← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]

private lemma gammaDiff_mul_greensG_eq_greensW (t a : ℝ) :
    (fun x ↦ gammaDiff x * greensG t x a) = fun x ↦ greensW t x a :=
  funext fun x ↦ gammaDiff_mul_greensG_eq_greensW_apply t x a

/-- Global spatial differentiability of `γ(·) G(t, ·; a)` on `ℝ` for `t > 0`
(Section 5, line 644). -/
theorem differentiable_gammaDiff_mul_greensG {t a : ℝ} (ht : 0 < t) :
    Differentiable ℝ (fun x ↦ gammaDiff x * greensG t x a) := by
  rw [gammaDiff_mul_greensG_eq_greensW]
  exact differentiable_greensW ht

/-- Continuity of `∂_x (γ(x) G(t, x; a))` on all of `ℝ` for `t > 0` (Section 5, line 644). -/
theorem continuous_deriv_gammaDiff_mul_greensG {t a : ℝ} (ht : 0 < t) :
    Continuous (deriv (fun x ↦ gammaDiff x * greensG t x a)) := by
  rw [gammaDiff_mul_greensG_eq_greensW]
  exact continuous_deriv_greensW ht

/-- Global `C^1(ℝ)` regularity of `γ(·) G(t, ·; a)` across the interface `x = 0` for `t > 0`
(Section 5, line 644: `γ(·) G(t, ·; a) ∈ C^1(ℝ) ∩ C^∞(ℝ \ {0})`). -/
theorem contDiff_one_gammaDiff_mul_greensG {t a : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun x ↦ gammaDiff x * greensG t x a) := by
  rw [gammaDiff_mul_greensG_eq_greensW]
  exact contDiff_one_greensW ht

/-- Smoothness `γ(·) G(t, ·; a) ∈ C^∞(ℝ \ {0})` away from the interface for `t > 0`
(Section 5, line 644). -/
theorem contDiffOn_gammaDiff_mul_greensG_compl_zero {t a : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ⊤ (fun x ↦ gammaDiff x * greensG t x a) ({0}ᶜ) := by
  rw [gammaDiff_mul_greensG_eq_greensW]
  exact contDiffOn_greensW_compl_zero ht

end SpatialC1Regularity

/-! ### Section 5.1: Global Distributional PDE Across the Interface `x = 0` -/

section GlobalDistributionalPDE

private lemma exists_radius_vanish_test {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ (∀ x, R ≤ |x| → φ x = 0) ∧ (∀ x, R ≤ |x| → deriv φ x = 0) := by
  obtain ⟨B, hB⟩ := hφ_supp.isBounded.subset_closedBall 0
  let R := max B 1 + 1
  have hzero : ∀ x, R - 1 / 2 < |x| → φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hdist := Metric.mem_closedBall.mp (hB hmem)
    rw [Real.dist_eq, sub_zero] at hdist
    dsimp [R] at hx
    linarith [le_max_left B 1]
  refine ⟨R, by positivity, fun x hx ↦ hzero x (by linarith), fun x hx ↦ ?_⟩
  have hnhds : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz
    have hz_abs : R - 1 / 2 < |z| := by linarith [abs_sub_abs_le_abs_sub x z, (abs_lt.mp hz).2]
    exact hzero z hz_abs
  rw [hnhds.deriv_eq, deriv_const]

/-- Global spatial weak PDE across the interface `y = 0` for `W(t, y; a)` (`\eqref{5.2}`):
because `W(t, ·; a) ∈ C^1(ℝ)`, the left and right boundary flux terms at `y = 0` cancel
identically, giving `∫ τ(y) ∂_t W(t, y; a) φ(y) dy = - ∫ ∂_y W(t, y; a) φ'(y) dy` for every
`φ ∈ C_c^1(ℝ)` and `t > 0`. -/
theorem integral_tau_mul_deriv_time_greensW {t a : ℝ} (ht : 0 < t) {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ y, tauSojourn y * deriv (fun s ↦ greensW s y a) t * φ y) =
      - ∫ y, deriv (fun w ↦ greensW t w a) y * deriv φ y := by
  obtain ⟨R, hR_pos, hφ_zero, hdφ_zero⟩ := exists_radius_vanish_test hφ_supp
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hdφ_cont : Continuous (deriv φ) := hφ_diff.continuous_deriv le_rfl
  have hφ_d : ∀ x, HasDerivAt φ (deriv φ x) x := fun x ↦
    (hφ_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt
  -- Smooth branch second derivatives
  let Wp := greensWPosBranch t a
  let Wn := greensWNegBranch t a
  have hWp_smooth : ContDiff ℝ ⊤ Wp := contDiff_greensWPosBranch t a
  have hWn_smooth : ContDiff ℝ ⊤ Wn := contDiff_greensWNegBranch t a
  have hWp_d2_smooth : ContDiff ℝ ⊤ (deriv Wp) := hWp_smooth.deriv'
  have hWn_d2_smooth : ContDiff ℝ ⊤ (deriv Wn) := hWn_smooth.deriv'
  have hWp_d2 : ∀ x, HasDerivAt (deriv Wp) (deriv (deriv Wp) x) x := fun x ↦
    (hWp_d2_smooth.differentiable (by decide)).differentiableAt.hasDerivAt
  have hWn_d2 : ∀ x, HasDerivAt (deriv Wn) (deriv (deriv Wn) x) x := fun x ↦
    (hWn_d2_smooth.differentiable (by decide)).differentiableAt.hasDerivAt
  -- Pointwise PDE identification away from `y = 0`
  have hpde_pos : ∀ y > 0,
      tauSojourn y * deriv (fun s ↦ greensW s y a) t = deriv (deriv Wp) y := by
    intro y hy
    rw [greensW_deriv_pde ht hy.ne', ← mul_assoc, tauSojourn_mul_gammaDiff, one_mul]
    have hev : deriv (fun w ↦ greensW t w a) =ᶠ[𝓝 y] deriv Wp := by
      filter_upwards [Ioi_mem_nhds hy] with w hw
      exact deriv_greensW_eq_posBranch ht hw
    exact hev.deriv_eq
  have hpde_neg : ∀ y < 0,
      tauSojourn y * deriv (fun s ↦ greensW s y a) t = deriv (deriv Wn) y := by
    intro y hy
    rw [greensW_deriv_pde ht hy.ne, ← mul_assoc, tauSojourn_mul_gammaDiff, one_mul]
    have hev : deriv (fun w ↦ greensW t w a) =ᶠ[𝓝 y] deriv Wn := by
      filter_upwards [Iio_mem_nhds hy] with w hw
      exact deriv_greensW_eq_negBranch ht hw
    exact hev.deriv_eq
  -- Truncate both integrals over `ℝ` to `(-R, R] = (-R, 0] ∪ (0, R]`
  let pieceD2 : ℝ → ℝ := fun y ↦
    if y < 0 then deriv (deriv Wn) y * φ y else deriv (deriv Wp) y * φ y
  have hae_lhs :
      (fun y ↦ tauSojourn y * deriv (fun s ↦ greensW s y a) t * φ y) =ᵐ[volume] pieceD2 := by
    have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne0] with y hy0
    dsimp [pieceD2]
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_neg h, hpde_neg y hy_neg]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_pos.not_gt, hpde_pos y hy_pos]
  have hpiece_int : Integrable pieceD2 volume := by
    have hmeas : Measurable pieceD2 :=
      Measurable.ite measurableSet_Iio
        ((hWn_d2_smooth.continuous_deriv (by decide)).mul hφ_cont).measurable
        ((hWp_d2_smooth.continuous_deriv (by decide)).mul hφ_cont).measurable
    obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      ((hWn_d2_smooth.continuous_deriv (by decide)).mul hφ_cont).continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      ((hWp_d2_smooth.continuous_deriv (by decide)).mul hφ_cont).continuousOn
    let M := max (max M1 M2) 0
    have hind : pieceD2 = (Icc (-R) R).indicator pieceD2 := by
      ext y
      by_cases hy : y ∈ Icc (-R) R
      · simp [hy]
      · rw [Set.indicator_of_notMem hy]
        have hyR : R ≤ |y| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h1 | h2
          · exact (by linarith : R ≤ -y).trans (neg_le_abs y)
          · exact (by linarith : R ≤ y).trans (le_abs_self y)
        dsimp [pieceD2]
        split_ifs <;> simp [hφ_zero y hyR]
    rw [hind]
    refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) (M := M) measure_Icc_lt_top.ne
      hmeas.aestronglyMeasurable ?_).integrable_indicator measurableSet_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    dsimp [pieceD2, M]
    split_ifs
    · exact (hM1 y hy).trans ((le_max_left M1 M2).trans (le_max_left _ 0))
    · exact (hM2 y hy).trans ((le_max_right M1 M2).trans (le_max_left _ 0))
  have hrhs_cont : Continuous (fun y ↦ deriv (fun w ↦ greensW t w a) y * deriv φ y) :=
    (continuous_deriv_greensW ht).mul hdφ_cont
  have hrhs_supp : HasCompactSupport (fun y ↦ deriv (fun w ↦ greensW t w a) y * deriv φ y) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun y hy ↦ ?_
    have hyR : R ≤ |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h1 | h2
      · exact (by linarith : R ≤ -y).trans (neg_le_abs y)
      · exact (by linarith : R ≤ y).trans (le_abs_self y)
    simp [hdφ_zero y hyR]
  have hrhs_int : Integrable (fun y ↦ deriv (fun w ↦ greensW t w a) y * deriv φ y) volume :=
    hrhs_cont.integrable_of_hasCompactSupport hrhs_supp
  rw [integral_congr_ae hae_lhs]
  have hlhs_trunc :
      (∫ y, pieceD2 y) = (∫ y in (-R)..0, pieceD2 y) + ∫ y in (0 : ℝ)..R, pieceD2 y := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hpiece_int.intervalIntegrable (a := -R) (b := 0))
      (hpiece_int.intervalIntegrable (a := 0) (b := R)),
      intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have hyR : R ≤ |y| := by
      rcases hy with h1 | h2
      · exact (by linarith : R ≤ -y).trans (neg_le_abs y)
      · exact (by linarith : R ≤ y).trans (le_abs_self y)
    dsimp [pieceD2]
    split_ifs <;> simp [hφ_zero y hyR]
  have hrhs_trunc :
      (∫ y, deriv (fun w ↦ greensW t w a) y * deriv φ y) =
        (∫ y in (-R)..0, deriv (fun w ↦ greensW t w a) y * deriv φ y) +
          ∫ y in (0 : ℝ)..R, deriv (fun w ↦ greensW t w a) y * deriv φ y := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hrhs_int.intervalIntegrable (a := -R) (b := 0))
      (hrhs_int.intervalIntegrable (a := 0) (b := R)),
      intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have hyR : R ≤ |y| := by
      rcases hy with h1 | h2
      · exact (by linarith : R ≤ -y).trans (neg_le_abs y)
      · exact (by linarith : R ≤ y).trans (le_abs_self y)
    simp [hdφ_zero y hyR]
  -- Left half-line `[-R, 0]` integration by parts
  have hneg_ibp :
      (∫ y in (-R)..0, pieceD2 y) +
        (∫ y in (-R)..0, deriv (fun w ↦ greensW t w a) y * deriv φ y) =
        greensInterfaceSlope t a * φ 0 := by
    have hae_n1 : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc (-R) 0 → pieceD2 y = deriv (deriv Wn) y * φ y := by
      have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hne0] with y hy0 hy
      rw [uIoc_of_le (by linarith)] at hy
      have hlt : y < 0 := lt_of_le_of_ne hy.2 hy0
      dsimp [pieceD2]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hae_n2 : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc (-R) 0 →
        deriv (fun w ↦ greensW t w a) y * deriv φ y = deriv Wn y * deriv φ y := by
      have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hne0] with y hy0 hy
      rw [uIoc_of_le (by linarith)] at hy
      rw [deriv_greensW_eq_negBranch ht (lt_of_le_of_ne hy.2 hy0)]
    have hint_n1 : IntervalIntegrable (fun y ↦ deriv (deriv Wn) y * φ y) volume (-R) 0 :=
      ((hWn_d2_smooth.continuous_deriv (by decide)).mul hφ_cont).intervalIntegrable (-R) 0
    have hint_n2 : IntervalIntegrable (fun y ↦ deriv Wn y * deriv φ y) volume (-R) 0 :=
      ((hWn_smooth.continuous_deriv (by decide)).mul hdφ_cont).intervalIntegrable (-R) 0
    rw [intervalIntegral.integral_congr_ae hae_n1, intervalIntegral.integral_congr_ae hae_n2,
      ← intervalIntegral.integral_add hint_n1 hint_n2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ deriv Wn y * φ y)
      (f' := fun y ↦ deriv (deriv Wn) y * φ y + deriv Wn y * deriv φ y)
      (a := -R) (b := 0)
      (fun y _ ↦ (hWn_d2 y).mul (hφ_d y))
      (hint_n1.add hint_n2)
    rw [hftc, (hasDerivAt_greensWNegBranch_zero ht).deriv,
      hφ_zero (-R) (by rw [abs_neg, abs_of_pos hR_pos]), mul_zero, sub_zero]
  -- Right half-line `[0, R]` integration by parts
  have hpos_ibp :
      (∫ y in (0 : ℝ)..R, pieceD2 y) +
        (∫ y in (0 : ℝ)..R, deriv (fun w ↦ greensW t w a) y * deriv φ y) =
        -(greensInterfaceSlope t a * φ 0) := by
    have hae_p1 : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc 0 R → pieceD2 y = deriv (deriv Wp) y * φ y := by
      filter_upwards with y hy
      rw [uIoc_of_le hR_pos.le] at hy
      dsimp [pieceD2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy.1.not_gt]
    have hae_p2 : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc 0 R →
        deriv (fun w ↦ greensW t w a) y * deriv φ y = deriv Wp y * deriv φ y := by
      filter_upwards with y hy
      rw [uIoc_of_le hR_pos.le] at hy
      rw [deriv_greensW_eq_posBranch ht hy.1]
    have hint_p1 : IntervalIntegrable (fun y ↦ deriv (deriv Wp) y * φ y) volume 0 R :=
      ((hWp_d2_smooth.continuous_deriv (by decide)).mul hφ_cont).intervalIntegrable 0 R
    have hint_p2 : IntervalIntegrable (fun y ↦ deriv Wp y * deriv φ y) volume 0 R :=
      ((hWp_smooth.continuous_deriv (by decide)).mul hdφ_cont).intervalIntegrable 0 R
    rw [intervalIntegral.integral_congr_ae hae_p1, intervalIntegral.integral_congr_ae hae_p2,
      ← intervalIntegral.integral_add hint_p1 hint_p2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ deriv Wp y * φ y)
      (f' := fun y ↦ deriv (deriv Wp) y * φ y + deriv Wp y * deriv φ y)
      (a := 0) (b := R)
      (fun y _ ↦ (hWp_d2 y).mul (hφ_d y))
      (hint_p1.add hint_p2)
    rw [hftc, (hasDerivAt_greensWPosBranch_zero ht).deriv,
      hφ_zero R (by rw [abs_of_pos hR_pos]), mul_zero, zero_sub]
  rw [hlhs_trunc, hrhs_trunc]
  linarith

/-- Global first-order spatial weak PDE across the interface `x = 0` for `G(t, x; a)`
(`\eqref{GV}`): `∫ ∂_t G(t, x; a) φ(x) dx = - ∫ ∂_x (γ(x) G(t, x; a)) φ'(x) dx` for every
`φ ∈ C_c^1(ℝ)` and `t > 0`. -/
theorem integral_deriv_time_greensG_eq_neg_deriv_flux {t a : ℝ} (ht : 0 < t) {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ x, deriv (fun s ↦ greensG s x a) t * φ x) =
      - ∫ x, deriv (fun u ↦ gammaDiff u * greensG t u a) x * deriv φ x := by
  have hae_lhs :
      (fun x ↦ deriv (fun s ↦ greensG s x a) t * φ x) =ᵐ[volume]
        fun x ↦ tauSojourn x * deriv (fun s ↦ greensW s x a) t * φ x := by
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne0] with x hx0
    obtain ⟨w_t, _, hwt, _, _⟩ := greensW_pde (a := a) ht hx0
    have hgt : HasDerivAt (fun s ↦ greensG s x a) (tauSojourn x * w_t) t := by
      simpa [greensG_def] using hwt.const_mul (tauSojourn x)
    rw [hgt.deriv, hwt.deriv]
  rw [integral_congr_ae hae_lhs, gammaDiff_mul_greensG_eq_greensW]
  exact integral_tau_mul_deriv_time_greensW ht hφ_diff hφ_supp

/-- Global second-order distributional PDE across `x = 0` for `G(t, x; a)` (`\eqref{GV}`):
`∫ ∂_t G(t, x; a) φ(x) dx = ∫ γ(x) G(t, x; a) φ''(x) dx` for every `φ ∈ C_c^2(ℝ)` and `t > 0`. -/
theorem integral_deriv_time_greensG_eq_second_deriv {t a : ℝ} (ht : 0 < t) {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ x, deriv (fun s ↦ greensG s x a) t * φ x) =
      ∫ x, gammaDiff x * greensG t x a * deriv (deriv φ) x := by
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_diff.of_le (by norm_num)
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) := hφ_diff.deriv'
  obtain ⟨R, _, _, hdφ_zero⟩ := exists_radius_vanish_test hφ_supp
  have hdφ_supp : HasCompactSupport (deriv φ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h1 | h2
    · exact hdφ_zero x ((by linarith : R ≤ -x).trans (neg_le_abs x))
    · exact hdφ_zero x ((by linarith : R ≤ x).trans (le_abs_self x))
  obtain ⟨R₂, hR₂_pos, hd1_zero, hd2_zero⟩ := exists_radius_vanish_test hdφ_supp
  rw [integral_deriv_time_greensG_eq_neg_deriv_flux ht hφ_c1 hφ_supp]
  simp_rw [gammaDiff_mul_greensG_eq_greensW_apply]
  have hW_d : ∀ x, HasDerivAt (fun u ↦ greensW t u a) (deriv (fun u ↦ greensW t u a) x) x :=
    fun x ↦ (differentiable_greensW ht x).hasDerivAt
  have hdφ_d : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    fun x ↦ (hdφ_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hW_cont : Continuous (fun u ↦ greensW t u a) := continuous_greensW ht
  have hdW_cont : Continuous (deriv (fun u ↦ greensW t u a)) := continuous_deriv_greensW ht
  have hd1_cont : Continuous (deriv φ) := hdφ_c1.continuous
  have hd2_cont : Continuous (deriv (deriv φ)) := hdφ_c1.continuous_deriv le_rfl
  have hint1 : Integrable (fun x ↦ deriv (fun u ↦ greensW t u a) x * deriv φ x) volume :=
    (hdW_cont.mul hd1_cont).integrable_of_hasCompactSupport hdφ_supp.mul_left
  have hd2_supp : HasCompactSupport (deriv (deriv φ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R₂) (b := R₂)) fun x hx ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h1 | h2
    · exact hd2_zero x ((by linarith : R₂ ≤ -x).trans (neg_le_abs x))
    · exact hd2_zero x ((by linarith : R₂ ≤ x).trans (le_abs_self x))
  have hint2 : Integrable (fun x ↦ greensW t x a * deriv (deriv φ) x) volume :=
    (hW_cont.mul hd2_cont).integrable_of_hasCompactSupport hd2_supp.mul_left
  have htrunc1 :
      (∫ x, deriv (fun u ↦ greensW t u a) x * deriv φ x) =
        ∫ x in (-R₂)..R₂, deriv (fun u ↦ greensW t u a) x * deriv φ x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hxR : R₂ ≤ |x| := by
      rcases hx with h1 | h2
      · exact (by linarith : R₂ ≤ -x).trans (neg_le_abs x)
      · exact (by linarith : R₂ ≤ x).trans (le_abs_self x)
    simp [hd1_zero x hxR]
  have htrunc2 :
      (∫ x, greensW t x a * deriv (deriv φ) x) =
        ∫ x in (-R₂)..R₂, greensW t x a * deriv (deriv φ) x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hxR : R₂ ≤ |x| := by
      rcases hx with h1 | h2
      · exact (by linarith : R₂ ≤ -x).trans (neg_le_abs x)
      · exact (by linarith : R₂ ≤ x).trans (le_abs_self x)
    simp [hd2_zero x hxR]
  rw [htrunc1, htrunc2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ greensW t x a * deriv φ x)
    (f' := fun x ↦ deriv (fun u ↦ greensW t u a) x * deriv φ x +
      greensW t x a * deriv (deriv φ) x)
    (a := -R₂) (b := R₂)
    (fun x _ ↦ (hW_d x).mul (hdφ_d x))
    (hint1.intervalIntegrable.add hint2.intervalIntegrable)
  rw [intervalIntegral.integral_add hint1.intervalIntegrable hint2.intervalIntegrable,
    hd1_zero R₂ (by rw [abs_of_pos hR₂_pos]),
    hd1_zero (-R₂) (by rw [abs_neg, abs_of_pos hR₂_pos]),
    mul_zero, mul_zero, sub_self] at hftc
  linarith

end GlobalDistributionalPDE

end Papers.arxiv_2302_06275

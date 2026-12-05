module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SincIndefiniteStrip
public import Papers.arxiv_2306_15175.SEConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# SE-Sinc Indefinite Integration and Convergence

Formalization of `seSincIndefApprox`, `integral_zero_to_t_eq_Iic_seTransform`,
`se_indef_strip_bound`, `se_indef_discretization_error`, `\label{thm:SE-Sinc-indef}`
(`thm_seSinc_indef`, `thm_seSinc_indef_sSup`) from Okayama, Hara, and Goto (`arXiv:2306.15175`,
DOI `10.1587/nolta.15.630`) under standard Lean axioms, and `seSincIndef_witness`.

## Source correspondence
* `sinc-coll-initval.tex` (`\label{thm:SE-Sinc-indef}`):
  `thm_seSinc_indef`, `thm_seSinc_indef_sSup`.

-/

public section

open Complex Real Set Filter Topology MeasureTheory

namespace Papers.arxiv_2306_15175

private lemma seTransformDeriv_eq (x) : seTransformDeriv x = Real.exp x / (1 + Real.exp x) := rfl
private lemma sincIndefInt_eq (j : ℤ) (h x : ℝ) : sincIndefInt j h x =
    h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi) := rfl
private lemma seTruncM_eq (α β : ℝ) (n : ℕ) :
    seTruncM α β n = if min α β = α then n else Nat.ceil ((β / α) * (n : ℝ)) := rfl
private lemma seTruncN_eq (α β : ℝ) (n : ℕ) :
    seTruncN α β n = if min α β = α then Nat.ceil ((α / β) * (n : ℝ)) else n := rfl

/-! ### 1. SE-Sinc Indefinite Approximation and Complex SE Derivative -/

/-- SE-Sinc indefinite integration approximation
$\sum_{j=-M}^N f(\psi(jh))\,\psi'(jh)\,J(j, h)(\psi^{-1}(t))$. -/
noncomputable def seSincIndefApprox (f : ℂ → ℂ) (M N : ℕ) (h t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    f (seTransform ((j : ℝ) * h)) *
      (seTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (seInv t) : ℂ)

/-- Definitional expansion of `seSincIndefApprox`. -/
theorem seSincIndefApprox_def (f : ℂ → ℂ) (M N : ℕ) (h t : ℝ) :
    seSincIndefApprox f M N h t = ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      f (seTransform ((j : ℝ) * h)) *
        (seTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (seInv t) : ℂ) := by rfl

/-- Complex derivative $\psi'(\zeta) = e^\zeta / (1 + e^\zeta)$ of `seTransformC`. -/
noncomputable def seTransformDerivC (ζ : ℂ) : ℂ := Complex.exp ζ / (1 + Complex.exp ζ)

/-- Definitional expansion of `seTransformDerivC`. -/
theorem seTransformDerivC_def (ζ : ℂ) :
    seTransformDerivC ζ = Complex.exp ζ / (1 + Complex.exp ζ) := by rfl

/-- Compatibility of `seTransformDerivC` and `seTransformDeriv` on real arguments. -/
@[simp, grind =]
theorem seTransformDerivC_ofReal (x : ℝ) :
    seTransformDerivC (x : ℂ) = (seTransformDeriv x : ℂ) := by
  simp [seTransformDerivC_def, seTransformDeriv_eq]

private lemma one_add_exp_mem_slitPlane {ζ : ℂ} (hζ : |ζ.im| < Real.pi) :
    1 + Complex.exp ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re, Complex.exp_re,
    Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]
  by_cases him : ζ.im = 0
  · left; rw [him, Real.cos_zero, mul_one]; linarith [Real.exp_pos ζ.re]
  · right; refine mul_ne_zero (Real.exp_pos _).ne' ?_
    rcases lt_or_gt_of_ne him with h | h
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [abs_lt.mp hζ])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi h (by linarith [abs_lt.mp hζ])).ne'

/-- Complex differentiability of `seTransformC` with derivative `seTransformDerivC` on
`stripDomain d` for `d ≤ Real.pi`. -/
theorem hasDerivAt_seTransformC {d : ℝ} (hd : d ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    HasDerivAt seTransformC (seTransformDerivC ζ) ζ := by
  rw [mem_stripDomain_iff] at hζ; rw [funext seTransformC_def, seTransformDerivC_def]
  exact ((Complex.hasDerivAt_exp ζ).const_add 1).clog
    (one_add_exp_mem_slitPlane (hζ.trans_le hd))

/-- Derivative identity `deriv seTransformC ζ = seTransformDerivC ζ` on `stripDomain d`. -/
theorem seTransformC_deriv {d : ℝ} (hd : d ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    deriv seTransformC ζ = seTransformDerivC ζ := (hasDerivAt_seTransformC hd hζ).deriv

/-- Holomorphy of `seTransformDerivC` on `stripDomain d` for `d ≤ Real.pi`. -/
theorem differentiableOn_seTransformDerivC {d : ℝ} (hd : d ≤ Real.pi) :
    DifferentiableOn ℂ seTransformDerivC (stripDomain d) := fun ζ hζ ↦ by
  rw [mem_stripDomain_iff] at hζ; rw [funext seTransformDerivC_def]
  exact (Complex.differentiableAt_exp.div ((differentiableAt_const 1).add
    Complex.differentiableAt_exp) (Complex.slitPlane_ne_zero
      (one_add_exp_mem_slitPlane (hζ.trans_le hd)))).differentiableWithinAt

private lemma seTransformDerivC_eqs {ζ : ℂ} (hζ : |ζ.im| < Real.pi) :
    seTransformDerivC ζ = (1 + Complex.exp (-ζ))⁻¹ ∧
      seTransformDerivC ζ = 1 - Complex.exp (-seTransformC ζ) := by
  have hw := Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane hζ)
  rw [seTransformDerivC_def]
  refine ⟨eq_inv_of_mul_eq_one_right ?_, ?_⟩
  · rw [Complex.exp_neg]; field_simp [hw, Complex.exp_ne_zero ζ]; ring
  · rw [seTransformC_def, Complex.exp_neg, Complex.exp_log hw]; field_simp [hw]; ring

/-! ### 2. Strip Pointwise Bound, Real-Line Integrability, and Change of Variables -/

private lemma cos_half_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Real.pi) : 0 < Real.cos (x / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

private noncomputable def seMachidaConst (d : ℝ) : ℝ :=
  ((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d

private lemma seMachidaConst_pos {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi) :
    0 < seMachidaConst d := by
  have hcos := cos_half_pos hd0.le hd
  have hcos1 : Real.cos (d / 2) < 1 :=
    Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have ht2 : 2 < tildeCD d := by rw [tildeCD_def]; linarith [one_lt_one_div hcos hcos1]
  have hlog := Real.log_pos (by linarith : 1 < 1 + tildeCD d); dsimp [seMachidaConst]; positivity

private lemma ofReal_mem_seDomain {d t : ℝ} (hd0 : 0 < d) (ht : 0 < t) : (t : ℂ) ∈ seDomain d :=
  ⟨(seInv t : ℂ), by rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]; exact hd0,
    by rw [seTransformC_ofReal, seTransform_seInv ht]⟩

private lemma inv_one_add_exp_rpow_le_one (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + Real.exp u)⁻¹ ^ r ≤ 1 :=
  Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])) hr

private lemma inv_one_add_exp_rpow_le_exp (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + Real.exp u)⁻¹ ^ r ≤ Real.exp (-r * u) :=
  (Real.rpow_le_rpow (by positivity) (inv_anti₀ (Real.exp_pos u) (by linarith)) hr).trans_eq
    (by rw [← Real.exp_neg, ← Real.exp_mul]; ring_nf)

private lemma norm_inv_one_add_exp_rpow_le {w : ℂ} {b r : ℝ} (hb0 : 0 ≤ b)
    (hb : b < Real.pi) (hw : |w.im| ≤ b) (hr : 0 ≤ r) :
    ‖(1 + Complex.exp w)⁻¹‖ ^ r ≤ (Real.cos (b / 2))⁻¹ ^ r * (1 + Real.exp w.re)⁻¹ ^ r := by
  have hcos := cos_half_pos hb0 hb
  have hbd : ‖(1 + Complex.exp w)⁻¹‖ ≤ (Real.cos (b / 2))⁻¹ * (1 + Real.exp w.re)⁻¹ := by
    conv_lhs => rw [← Complex.re_add_im w]
    refine (norm_inv_one_add_exp_le (x := w.re) (y := w.im) (hw.trans_lt hb)).trans ?_
    rw [one_div, mul_inv, mul_comm (1 + Real.exp w.re)⁻¹]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ hcos ?_) (by positivity)
    rw [← Real.cos_abs (w.im / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (by simp only [abs_div, Nat.abs_ofNat]; linarith)
  exact (Real.rpow_le_rpow (norm_nonneg _) hbd hr).trans_eq
    (Real.mul_rpow (inv_nonneg.mpr hcos.le) (by positivity))

private lemma se_indef_strip_pointwise_bound {f : ℂ → ℂ} {d cDagger α β b : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hb0 : 0 ≤ b) (hbd : b < d) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {ζ : ℂ} (hζ : |ζ.im| ≤ b) :
    ‖f (seTransformC ζ) * seTransformDerivC ζ‖ ≤
      (cDagger * seMachidaConst d ^ (1 - α) * (Real.cos (b / 2))⁻¹ ^ α *
        (Real.cos (b / 2))⁻¹ ^ β) *
        ((1 + Real.exp (-ζ.re))⁻¹ ^ α * (1 + Real.exp ζ.re)⁻¹ ^ β) := by
  have hζ_d : ζ ∈ stripDomain d := mem_stripDomain_iff.mpr (hζ.trans_lt hbd)
  have hζ_pi : |ζ.im| < Real.pi := (hζ.trans_lt hbd).trans hd
  obtain ⟨hderiv_inv, hderiv_sub⟩ := seTransformDerivC_eqs hζ_pi
  let u : ℝ := ‖seTransformC ζ / (1 + seTransformC ζ)‖
  let v : ℝ := ‖1 - Complex.exp (-seTransformC ζ)‖
  have hw := Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane hζ_pi)
  have hse_ne : seTransformC ζ ≠ 0 := fun h0 ↦ Complex.exp_ne_zero ζ (by
    have hexp := Complex.exp_log hw; change Complex.exp (seTransformC ζ) = _ at hexp
    rw [h0, Complex.exp_zero] at hexp; linear_combination -hexp)
  have h1se_ne : 1 + seTransformC ζ ≠ 0 := by
    have hb0' : 0 < max (d / 2) |ζ.im| := lt_of_lt_of_le (half_pos hd0) (le_max_left _ _)
    have hb_lt' : max (d / 2) |ζ.im| < Real.pi := (max_lt (by linarith) (hζ.trans_lt hbd)).trans hd
    exact norm_pos_iff.mp (lt_of_lt_of_le (lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi hb0'
      hb_lt')) (norm_one_add_seTransformC_ge hb0' hb_lt' (le_max_right _ _)))
  have hu_pos : 0 < u := norm_pos_iff.mpr (div_ne_zero hse_ne h1se_ne)
  have hv_pos : 0 < v := by
    rw [show v = ‖1 - Complex.exp (-seTransformC ζ)‖ from rfl, ← hderiv_sub, hderiv_inv]
    exact norm_pos_iff.mpr (inv_ne_zero (Complex.slitPlane_ne_zero
      (one_add_exp_mem_slitPlane (by simpa using hζ_pi))))
  have hv_split : v = v ^ (1 - α) * v ^ α := by
    rw [← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one]
  have huv_bound : u ^ (α - 1) * v ≤ seMachidaConst d ^ (1 - α) * v ^ α := by
    rw [show u ^ (α - 1) * v = (v / u) ^ (1 - α) * v ^ α by
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hu_pos.le,
        Real.div_rpow hv_pos.le hu_pos.le, div_eq_mul_inv]
      (conv_lhs => rw [hv_split]); ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg hv_pos.le hu_pos.le)
      ((div_le_iff₀ hu_pos).mpr (norm_one_sub_exp_neg_le_of_mem_seDomain_machida hd0 hd
        ⟨ζ, hζ_d, rfl⟩)) (sub_nonneg.mpr hα1)) (Real.rpow_nonneg hv_pos.le _)
  have hv_α : v ^ α ≤ (Real.cos (b / 2))⁻¹ ^ α * (1 + Real.exp (-ζ.re))⁻¹ ^ α := by
    simpa [v, ← hderiv_sub, hderiv_inv] using
      norm_inv_one_add_exp_rpow_le (w := -ζ) hb0 (hbd.trans hd) (by simpa using hζ) hα0.le
  have hexp_β : ‖Complex.exp (-seTransformC ζ)‖ ^ β ≤
      (Real.cos (b / 2))⁻¹ ^ β * (1 + Real.exp ζ.re)⁻¹ ^ β := by
    rw [Complex.exp_neg, seTransformC_def, Complex.exp_log hw]
    exact norm_inv_one_add_exp_rpow_le hb0 (hbd.trans hd) hζ hβ0.le
  have hM_pos := seMachidaConst_pos hd0 hd; have hcos := cos_half_pos hb0 (hbd.trans hd)
  calc ‖f (seTransformC ζ) * seTransformDerivC ζ‖ = ‖f (seTransformC ζ)‖ * v := by
        rw [norm_mul, hderiv_sub]
    _ ≤ cDagger * (u ^ (α - 1) * v) * ‖Complex.exp (-seTransformC ζ)‖ ^ β :=
        (mul_le_mul_of_nonneg_right (hf_bound _ ⟨ζ, hζ_d, rfl⟩) hv_pos.le).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left (huv_bound.trans (mul_le_mul_of_nonneg_left
          hv_α (Real.rpow_nonneg hM_pos.le _))) hc.le) hexp_β (by positivity)
          (by positivity)).trans_eq (by ring)

private lemma real_se_pointwise_weight_bound {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) (x : ℝ) :
    ‖f (seTransform x : ℂ) * (seTransformDeriv x : ℂ)‖ ≤
      (cDagger * seMachidaConst d ^ (1 - α)) *
        ((1 + Real.exp (-x))⁻¹ ^ α * (1 + Real.exp x)⁻¹ ^ β) := by
  simpa [zero_div, Real.cos_zero, inv_one, Real.one_rpow, mul_one] using
    se_indef_strip_pointwise_bound hd0 hd le_rfl hd0 hc hα0 hα1 hβ0 hf_bound
      (ζ := (x : ℂ)) (by simp)

private lemma norm_se_indef_ofReal_le_exp {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) (x : ℝ) :
    ‖f (seTransformC (x : ℂ)) * seTransformDerivC (x : ℂ)‖ ≤
        (cDagger * seMachidaConst d ^ (1 - α)) * Real.exp (α * x) ∧
      ‖f (seTransformC (x : ℂ)) * seTransformDerivC (x : ℂ)‖ ≤
        (cDagger * seMachidaConst d ^ (1 - α)) * Real.exp (-β * x) := by
  have hM_pos := seMachidaConst_pos hd0 hd
  have hpt := real_se_pointwise_weight_bound hd0 hd hc hα0 hα1 hβ0 hf_bound x
  rw [← seTransformC_ofReal, ← seTransformDerivC_ofReal] at hpt
  exact ⟨hpt.trans (mul_le_mul_of_nonneg_left ((mul_le_mul ((inv_one_add_exp_rpow_le_exp (-x)
    hα0.le).trans_eq (by rw [neg_mul, mul_neg, neg_neg])) (inv_one_add_exp_rpow_le_one x hβ0.le)
    (by positivity) (by positivity)).trans_eq (mul_one _)) (by positivity)),
    hpt.trans (mul_le_mul_of_nonneg_left ((mul_le_mul (inv_one_add_exp_rpow_le_one (-x) hα0.le)
      (inv_one_add_exp_rpow_le_exp x hβ0.le) (by positivity) zero_le_one).trans_eq (one_mul _))
      (by positivity))⟩

private lemma integrable_exp_neg_rpow_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  let g : ℝ → ℝ := fun t ↦ -(1 / a) * Real.exp (-a * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-a * t)) t := fun t _ ↦
    ((((hasDerivAt_id t).const_mul (-a)).exp).const_mul (-(1 / a))).congr_deriv
      (by dsimp; field_simp [ha.ne'])
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g, neg_mul] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))).const_mul (-(1 / a))
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [g, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval; exact ⟨hint, hval⟩

private lemma integrable_se_indef_weight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β) ∧
      ∫ t : ℝ, (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β ≤ 1 / α + 1 / β := by
  obtain ⟨hint_a, hval_a⟩ := integrable_exp_neg_rpow_Ioi hα
  obtain ⟨hint_b, hval_b⟩ := integrable_exp_neg_rpow_Ioi hβ
  let H1 : ℝ → ℝ := (Set.Ici 0).indicator fun t ↦ Real.exp (-β * t)
  let H2 : ℝ → ℝ := (Set.Ici 0).indicator fun t ↦ Real.exp (-α * t)
  have hH1 : Integrable H1 :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hint_b.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hH2 : Integrable H2 :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hint_a.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hdom : ∀ t : ℝ, (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β ≤ H1 t + H2 (-t) :=
    fun t ↦ (le_total 0 t).elim
      (fun ht ↦ le_add_of_le_of_nonneg (((mul_le_of_le_one_left (by positivity)
        (inv_one_add_exp_rpow_le_one (-t) hα.le)).trans
        (inv_one_add_exp_rpow_le_exp t hβ.le)).trans_eq (Set.indicator_of_mem
          (ht : t ∈ Set.Ici 0) (fun s : ℝ ↦ Real.exp (-β * s))).symm)
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _))
      (fun ht ↦ le_add_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
        (((mul_le_of_le_one_right (by positivity) (inv_one_add_exp_rpow_le_one t hβ.le)).trans
        (inv_one_add_exp_rpow_le_exp (-t) hα.le)).trans_eq (Set.indicator_of_mem
          (neg_nonneg.mpr ht : -t ∈ Set.Ici 0) (fun s : ℝ ↦ Real.exp (-α * s))).symm))
  have hcont : Continuous (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β) :=
    (((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      (fun _ ↦ by dsimp; positivity)).rpow_const (fun _ ↦ Or.inl (by dsimp; positivity))).mul
      (((continuous_const.add Real.continuous_exp).inv₀
        (fun _ ↦ by dsimp; positivity)).rpow_const (fun _ ↦ Or.inl (by dsimp; positivity)))
  have hsum : Integrable (fun t : ℝ ↦ H1 t + H2 (-t)) := hH1.add hH2.comp_neg
  have hint := hsum.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hdom t)
  refine ⟨hint, (integral_mono hint hsum hdom).trans_eq ?_⟩
  rw [integral_add hH1 hH2.comp_neg, integral_neg_eq_self H2, integral_indicator measurableSet_Ici,
    integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm, hval_b, hval_a, add_comm]

/-- Global $L^1(\mathbb{R})$ integrability of the SE-transformed integrand
$x \mapsto f(\psi(x))\,\psi'(x)$. -/
theorem integrable_mul_seTransformDeriv {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    Integrable (fun x : ℝ ↦ f (seTransform x : ℂ) * (seTransformDeriv x : ℂ)) := by
  have hcont_f : Continuous (fun x : ℝ ↦ f (seTransform x : ℂ)) := by
    rw [show (fun x : ℝ ↦ f (seTransform x : ℂ)) = fun x : ℝ ↦ f (seTransformC (x : ℂ)) from
      funext fun x ↦ congrArg f (seTransformC_ofReal x).symm]
    exact hf_diff.continuousOn.comp_continuous ((differentiableOn_seTransformC hd.le).continuousOn
      |>.comp_continuous Complex.continuous_ofReal fun x ↦ mem_stripDomain_iff.mpr (by simp [hd0]))
      fun x ↦ ⟨(x : ℂ), mem_stripDomain_iff.mpr (by simp [hd0]), rfl⟩
  have hcont := hcont_f.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
      fun x ↦ (add_pos zero_lt_one (Real.exp_pos x)).ne'))
  exact ((integrable_se_indef_weight hα0 hβ0).1.const_mul
    (cDagger * seMachidaConst d ^ (1 - α))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ real_se_pointwise_weight_bound hd0 hd hc hα0 hα1 hβ0 hf_bound x)

private lemma integrableOn_Ioc_f_ofReal {f : ℂ → ℂ} {d cDagger α β t : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (ht : 0 < t) : IntegrableOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioc 0 t) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioi 0) :=
    hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hs ↦
      ofReal_mem_seDomain hd0 hs
  have hrpow := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := α - 1) (by linarith))
  refine (hrpow.const_mul (cDagger * (1 + t) ^ (1 - α))).mono'
    ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, hst⟩
  have hexp : ‖Complex.exp (-(s : ℂ))‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg _)
    (by rw [Complex.norm_exp]; simp [hs0.le]) hβ0.le
  have hdiv : ‖(s : ℂ) / (1 + (s : ℂ))‖ = s / (1 + s) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hs0.le (by linarith))]
  have hrpow_le : (s / (1 + s)) ^ (α - 1) ≤ (1 + t) ^ (1 - α) * s ^ (α - 1) := by
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hs0 (by linarith : 0 < 1 + t))
      (div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith))
      (sub_nonpos.mpr hα1)).trans_eq ?_
    rw [Real.div_rpow hs0.le (by linarith), show α - 1 = -(1 - α) by ring,
      Real.rpow_neg (by linarith : 0 ≤ 1 + t), div_inv_eq_mul, mul_comm]
  exact (hf_bound (s : ℂ) (ofReal_mem_seDomain hd0 hs0)).trans (by
    rw [hdiv]
    exact (mul_le_of_le_one_right (by positivity) hexp).trans
      ((mul_le_mul_of_nonneg_left hrpow_le hc.le).trans_eq (by ring)))

/-- Improper SE change-of-variables identity:
$\int_0^t f(s)\,ds = \int_{-\infty}^{\psi^{-1}(t)} f(\psi(x))\,\psi'(x)\,dx$ for $t > 0$. -/
theorem integral_zero_to_t_eq_Iic_seTransform {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {t : ℝ} (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, f (s : ℂ)) =
      ∫ x in Set.Iic (seInv t), f (seTransform x : ℂ) * (seTransformDeriv x : ℂ) := by
  have hlim_lhs := MeasureTheory.intervalIntegral_tendsto_integral_Iic (seInv t)
    (integrable_mul_seTransformDeriv hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound).integrableOn tendsto_id
  have hderiv_se : ∀ x : ℝ, HasDerivAt seTransform (seTransformDeriv x) x := fun x ↦ by
    rw [funext seTransform_def]
    refine ((Real.hasDerivAt_log (add_pos zero_lt_one (Real.exp_pos x)).ne').comp x
      ((Real.hasDerivAt_exp x).const_add 1)).congr_deriv ?_
    rw [seTransformDeriv_eq, div_eq_mul_inv, mul_comm]
  have hcov : ∀ A : ℝ, ∫ x in A..seInv t, f (seTransform x : ℂ) * (seTransformDeriv x : ℂ) =
      ∫ s in seTransform A..t, f (s : ℂ) := fun A ↦ by
    rw [show (fun x : ℝ ↦ f (seTransform x : ℂ) * (seTransformDeriv x : ℂ)) =
        fun x : ℝ ↦ seTransformDeriv x • ((fun s : ℝ ↦ f (s : ℂ)) ∘ seTransform) x from
        funext fun x ↦ by rw [Function.comp_apply, Complex.real_smul, mul_comm],
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (fun x _ ↦ (hderiv_se x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv_se x) (fun x _ ↦ (seTransformDeriv_pos x).le), seTransform_seInv ht]
  have hint_s := integrableOn_Ioc_f_ofReal hd0 hc hα0 hα1 hβ0 hf_diff hf_bound ht
  have hse_tendsto : Tendsto seTransform atBot (𝓝 0) := by
    rw [funext seTransform_def, show (0 : ℝ) = Real.log 1 from Real.log_one.symm]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.add Real.tendsto_exp_atBot)
  have hdom : Tendsto (fun A : ℝ ↦ ∫ s : ℝ, (Set.Ioi (seTransform A)).indicator
      (fun u : ℝ ↦ f (u : ℂ)) s ∂(volume.restrict (Set.Ioc 0 t)))
      atBot (𝓝 (∫ s : ℝ, f (s : ℂ) ∂(volume.restrict (Set.Ioc 0 t)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ ‖f (s : ℂ)‖) (Eventually.of_forall fun A ↦
        hint_s.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun A ↦ Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Set.Ioi (seTransform A) <;> simp [hs]) hint_s.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact tendsto_const_nhds.congr' ((hse_tendsto.eventually (gt_mem_nhds hs.1)).mono fun A hA ↦
      (Set.indicator_of_mem hA (fun u : ℝ ↦ f (u : ℂ))).symm)
  have hlim_rhs : Tendsto (fun A : ℝ ↦ ∫ s in seTransform A..t, f (s : ℂ))
      atBot (𝓝 (∫ s in (0 : ℝ)..t, f (s : ℂ))) := by
    rw [intervalIntegral.integral_of_le ht.le]
    refine hdom.congr' ((hse_tendsto.eventually (gt_mem_nhds ht)).mono fun A hAt ↦ ?_)
    have hset : Set.Ioc 0 t ∩ Set.Ioi (seTransform A) = Set.Ioc (seTransform A) t := Set.ext fun s ↦
      ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(seTransform_pos A).trans h1, h2⟩, h1⟩⟩
    dsimp only; rw [intervalIntegral.integral_of_le hAt.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioi, hset]
  exact (tendsto_nhds_unique (hlim_lhs.congr hcov) hlim_rhs).symm

/-! ### 3. Strip Discretization Error Bounds -/

private lemma summable_exp_neg_mul_nat_indef {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr ha))).congr fun n ↦ by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma tsum_mul_exp_neg_nat {C₀ r : ℝ} (hr : 0 < r) :
    ∑' n : ℕ, C₀ * Real.exp (-r * (n : ℝ)) = C₀ * (1 - Real.exp (-r))⁻¹ := by
  rw [show (fun n : ℕ ↦ C₀ * Real.exp (-r * (n : ℝ))) = fun n : ℕ ↦ C₀ * (Real.exp (-r)) ^ n
      from funext fun n ↦ by rw [← Real.exp_nat_mul]; congr 2; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))]

private lemma summable_norm_F_se_indef {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hh : 0 < h) (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    Summable (fun k : ℤ ↦
      ‖f (seTransformC ((k * h : ℝ) : ℂ)) * seTransformDerivC ((k * h : ℝ) : ℂ)‖) := by
  let C₀ : ℝ := cDagger * seMachidaConst d ^ (1 - α)
  refine Summable.of_nat_of_neg_add_one
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Int.cast_natCast]; exact ((norm_se_indef_ofReal_le_exp hd0 hd hc hα0 hα1 hβ0
        hf_bound _).2).trans_eq (by dsimp [C₀]; ring_nf))
      ((summable_exp_neg_mul_nat_indef (mul_pos hβ0 hh)).mul_left C₀))
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -(((n : ℝ) + 1) * h) by push_cast; ring]
      exact ((norm_se_indef_ofReal_le_exp hd0 hd hc hα0 hα1 hβ0 hf_bound _).1).trans_eq
        (by dsimp [C₀]; rw [mul_assoc (cDagger * _), ← Real.exp_add]; congr 2; ring))
      ((summable_exp_neg_mul_nat_indef (mul_pos hα0 hh)).mul_left (C₀ * Real.exp (-(α * h)))))

/-- Strip discretization error bound for infinite SE-Sinc indefinite quadrature with the explicit
`(1 - exp (-2 * π * d / h))` denominator factor. -/
theorem se_indef_strip_bound {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C₁ > 0, ∀ h : ℝ, 0 < h → ∀ t : ℝ, 0 < t →
      ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
          Approximation.sincIndefInf (fun ζ ↦ f (seTransformC ζ) * seTransformDerivC ζ)
            h (seInv t)‖ ≤
        (C₁ * h / (1 - Real.exp (-2 * Real.pi * d / h))) * Real.exp (-Real.pi * d / h) := by
  let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ) * seTransformDerivC ζ
  let Cfn : ℝ → ℝ := fun b ↦
    cDagger * seMachidaConst d ^ (1 - α) * (Real.cos (b / 2))⁻¹ ^ α * (Real.cos (b / 2))⁻¹ ^ β
  let C₁ : ℝ := 2 * (1 + 2 / Real.pi) * Cfn d * (1 / α + 1 / β) / (Real.pi * d)
  have hM_pos := seMachidaConst_pos hd0 hd; have hcosd_pos := cos_half_pos hd0.le hd
  refine ⟨C₁, by dsimp [C₁, Cfn]; positivity, fun h hh t ht ↦ ?_⟩
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} := (hf_diff.comp
    (differentiableOn_seTransformC hd.le) (Set.mapsTo_image seTransformC (stripDomain d))).mul
    (differentiableOn_seTransformDerivC hd.le)
  have hF_sum := summable_norm_F_se_indef hd0 hd hc hα0 hα1 hβ0 hh hf_bound
  obtain ⟨hg_int, hg_val⟩ := integrable_se_indef_weight hα0 hβ0
  have hint_x := integrable_mul_seTransformDeriv hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  have hF_eq : (fun x : ℝ ↦ F (x : ℂ)) =
      fun x : ℝ ↦ f (seTransform x : ℂ) * (seTransformDeriv x : ℂ) :=
    funext fun x ↦ by dsimp [F]; rw [seTransformC_ofReal, seTransformDerivC_ofReal]
  have hb_bound : ∀ b ∈ Set.Ioo 0 d,
      ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) - Approximation.sincIndefInf F h (seInv t)‖ ≤
        (h * (1 + 2 / Real.pi) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
          Real.exp (-Real.pi * b / h) * (2 * Cfn b * (1 / α + 1 / β)) := by
    intro b ⟨hb0, hbd⟩
    have hcosb_pos := cos_half_pos hb0.le (hbd.trans hd)
    have hCb_pos : 0 < Cfn b := by dsimp [Cfn]; positivity
    have hF_bdd : ∃ K : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ K := ⟨Cfn b, fun ζ hζ ↦
      (se_indef_strip_pointwise_bound hd0 hd hb0.le hbd hc hα0 hα1 hβ0 hf_bound hζ).trans
        (mul_le_of_le_one_right hCb_pos.le ((mul_le_of_le_one_left (by positivity)
          (inv_one_add_exp_rpow_le_one _ hα0.le)).trans (inv_one_add_exp_rpow_le_one _ hβ0.le)))⟩
    have hside : ∀ sgn : ℝ, |sgn| = 1 →
        Integrable (fun s : ℝ ↦ F ((s : ℂ) + (sgn * b : ℂ) * Complex.I)) ∧
          ∫ s : ℝ, ‖F ((s : ℂ) + (sgn * b : ℂ) * Complex.I)‖ ≤ Cfn b * (1 / α + 1 / β) := by
      intro sgn hsgn
      have him : ∀ s : ℝ, |((s : ℂ) + (sgn * b : ℂ) * Complex.I).im| = b := fun s ↦ by
        simp [abs_mul, hsgn, abs_of_pos hb0]
      have hpt : ∀ s : ℝ, ‖F ((s : ℂ) + (sgn * b : ℂ) * Complex.I)‖ ≤
          Cfn b * ((1 + Real.exp (-s))⁻¹ ^ α * (1 + Real.exp s)⁻¹ ^ β) := fun s ↦ by
        simpa [F, Cfn] using se_indef_strip_pointwise_bound hd0 hd hb0.le hbd hc hα0 hα1 hβ0
          hf_bound (him s).le
      have hint_s : Integrable (fun s : ℝ ↦ F ((s : ℂ) + (sgn * b : ℂ) * Complex.I)) :=
        (hg_int.const_mul (Cfn b)).mono' (hF_diff.continuousOn.comp_continuous (by fun_prop)
          fun s ↦ by simpa only [Set.mem_ofPred_eq, him s] using hbd).aestronglyMeasurable
          (ae_of_all _ hpt)
      refine ⟨hint_s, (integral_mono hint_s.norm (hg_int.const_mul (Cfn b)) hpt).trans ?_⟩
      rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hg_val hCb_pos.le
    have hbot := hside (-1) (by norm_num); have htop := hside 1 (by norm_num)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg]
      at hbot htop
    have hden_b : 0 < 1 - Real.exp (-2 * Real.pi * b / h) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hb0]) hh))
    have hstrip := Approximation.norm_integral_Iic_sub_sincIndefInf_le hh ⟨hb0, hbd⟩ hF_diff
      hF_sum hF_bdd hbot.1 htop.1 (hF_eq ▸ hint_x.integrableOn (s := Set.Iic (seInv t)))
    rw [hF_eq, ← integral_zero_to_t_eq_Iic_seTransform hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound ht]
      at hstrip
    exact hstrip.trans (mul_le_mul_of_nonneg_left (by linarith [hbot.2, htop.2]) (by positivity))
  have hexp_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / h) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hh))
  have hcos_inv : ContinuousAt (fun b : ℝ ↦ (Real.cos (b / 2))⁻¹) d :=
    (Real.continuous_cos.continuousAt.comp (continuousAt_id.div_const 2)).inv₀ hcosd_pos.ne'
  have hcont_C : ContinuousAt Cfn d := (continuousAt_const.mul (hcos_inv.rpow continuousAt_const
    (Or.inl (inv_pos.mpr hcosd_pos).ne'))).mul (hcos_inv.rpow continuousAt_const
      (Or.inl (inv_pos.mpr hcosd_pos).ne'))
  have hcont_B : ContinuousAt (fun b : ℝ ↦
      (h * (1 + 2 / Real.pi) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
        Real.exp (-Real.pi * b / h) * (2 * Cfn b * (1 / α + 1 / β))) d :=
    ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.div continuousAt_const (by fun_prop)
      (mul_pos (mul_pos Real.pi_pos hd0) hexp_pos).ne') (by fun_prop))
      (ContinuousAt.mul (continuousAt_const.mul hcont_C) continuousAt_const)
  refine (ge_of_tendsto hcont_B.continuousWithinAt
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hd0) hb_bound)).trans_eq ?_
  dsimp [C₁]; field_simp [Real.pi_ne_zero, hd0.ne', hexp_pos.ne']

/-- Infinite SE-Sinc indefinite quadrature discretization error bound:
$\left\|\int_0^t f(s)\,ds - \sum_{k\in\mathbb{Z}} f(\psi(kh))\psi'(kh)J(k,h)(\psi^{-1}(t))\right\|
\le C h e^{-\pi d / h}$ uniformly for all `h > 0` and `t > 0`. -/
theorem se_indef_discretization_error {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ t : ℝ, 0 < t →
      ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
          Approximation.sincIndefInf (fun ζ ↦ f (seTransformC ζ) * seTransformDerivC ζ)
            h (seInv t)‖ ≤
        C * h * Real.exp (-Real.pi * d / h) := by
  obtain ⟨C₁, hC₁_pos, hstrip⟩ := se_indef_strip_bound hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  have hM_pos := seMachidaConst_pos hd0 hd; let C₀ : ℝ := cDagger * seMachidaConst d ^ (1 - α)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * d) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hd0]))
  have ha1_pos : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hb1_pos : 0 < 1 - Real.exp (-β) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C_small : ℝ := C₁ / (1 - Real.exp (-2 * Real.pi * d))
  let K_tail : ℝ := C₀ * ((1 - Real.exp (-β))⁻¹ + (1 - Real.exp (-α))⁻¹)
  let C_large : ℝ := (C₀ * (1 / α + 1 / β) + (1 + 2 / Real.pi) * K_tail) * Real.exp (Real.pi * d)
  let C : ℝ := max C_small C_large
  refine ⟨C, lt_of_lt_of_le (div_pos hC₁_pos hden_pos) (le_max_left _ _), fun h hh t ht ↦ ?_⟩
  rcases le_or_gt h 1 with hh1 | hh1
  · have hexp : Real.exp (-2 * Real.pi * d / h) ≤ Real.exp (-2 * Real.pi * d) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ hh).mpr (by nlinarith [mul_pos Real.pi_pos hd0, hh1]))
    have hdiv_le : C₁ * h / (1 - Real.exp (-2 * Real.pi * d / h)) ≤ C_small * h :=
      (div_le_div_of_nonneg_left (mul_nonneg hC₁_pos.le hh.le) hden_pos (by linarith)).trans_eq
        (by dsimp [C_small]; ring)
    exact (hstrip h hh t ht).trans (mul_le_mul_of_nonneg_right
      (hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)) (Real.exp_pos _).le)
  · let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ) * seTransformDerivC ζ
    obtain ⟨hg_int, hg_val⟩ := integrable_se_indef_weight hα0 hβ0
    have hint_x := integrable_mul_seTransformDeriv hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
    have hIic_le : ‖∫ s in (0 : ℝ)..t, f (s : ℂ)‖ ≤ C₀ * (1 / α + 1 / β) := by
      rw [integral_zero_to_t_eq_Iic_seTransform hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound ht]
      exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
        ((MeasureTheory.setIntegral_le_integral hint_x.norm (ae_of_all _ fun _ ↦
          norm_nonneg _)).trans (integral_mono hint_x.norm (hg_int.const_mul C₀)
          (real_se_pointwise_weight_bound hd0 hd hc hα0 hα1 hβ0 hf_bound)))).trans (by
        rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hg_val hC₀_pos.le)
    have hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖) :=
      summable_norm_F_se_indef hd0 hd hc hα0 hα1 hβ0 hh hf_bound
    have hsinc_sum := Approximation.summable_sincIndefInf_of_summable_norm hF_sum (seInv t)
    have hsumR : Summable (fun n : ℕ ↦ ‖F (((n : ℤ) * h : ℝ) : ℂ)‖) :=
      hF_sum.comp_injective fun _ _ h ↦ Int.ofNat.inj h
    have hsumL : Summable (fun n : ℕ ↦ ‖F (((-((n : ℤ) + 1) : ℤ) * h : ℝ) : ℂ)‖) :=
      hF_sum.comp_injective fun _ _ hmn ↦ by omega
    have htsum_bound : ∑' k : ℤ, ‖F ((k * h : ℝ) : ℂ)‖ ≤ K_tail := by
      rw [tsum_of_nat_of_neg_add_one hsumR hsumL]
      refine (add_le_add (hsumR.tsum_le_tsum (fun n ↦ by
        dsimp [F]; rw [Int.cast_natCast]
        exact ((norm_se_indef_ofReal_le_exp hd0 hd hc hα0 hα1 hβ0 hf_bound _).2).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [mul_nonneg hβ0.le (Nat.cast_nonneg (α := ℝ) n), hh1])) hC₀_pos.le))
        ((summable_exp_neg_mul_nat_indef hβ0).mul_left C₀)) (hsumL.tsum_le_tsum (fun n ↦ by
          dsimp [F]
          rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -(((n : ℝ) + 1) * h) by push_cast; ring]
          have hm : (n : ℝ) ≤ ((n : ℝ) + 1) * h := by nlinarith [hh1, Nat.cast_nonneg (α := ℝ) n]
          exact ((norm_se_indef_ofReal_le_exp hd0 hd hc hα0 hα1 hβ0 hf_bound _).1).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hα0, hm]))
              hC₀_pos.le)) ((summable_exp_neg_mul_nat_indef hα0).mul_left C₀))).trans_eq ?_
      rw [tsum_mul_exp_neg_nat hβ0, tsum_mul_exp_neg_nat hα0]; dsimp [K_tail]; ring
    have hsinc_le :
        ‖Approximation.sincIndefInf F h (seInv t)‖ ≤ h * (1 + 2 / Real.pi) * K_tail := by
      rw [Approximation.sincIndefInf_def]
      refine (norm_tsum_le_tsum_norm hsinc_sum.norm).trans ((hsinc_sum.norm.tsum_le_tsum
        (fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Approximation.abs_one_half_add_sineIntegral_div_pi_le _) hh.le)
            (norm_nonneg _)).trans_eq (by ring)) (hF_sum.mul_left (h * (1 + 2 / Real.pi)))).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left htsum_bound (by positivity)))
    have hK_nn : 0 ≤ K_tail := by dsimp [K_tail]; positivity
    have h1_le_exp : 1 ≤ Real.exp (Real.pi * d) * Real.exp (-Real.pi * d / h) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, neg_mul, neg_div]
      linarith [div_le_self (by positivity : 0 ≤ Real.pi * d) hh1.le]
    have hdiff : ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) - Approximation.sincIndefInf F h (seInv t)‖ ≤
        (C₀ * (1 / α + 1 / β) + (1 + 2 / Real.pi) * K_tail) * h :=
      (norm_sub_le _ _).trans ((add_le_add (hIic_le.trans (le_mul_of_one_le_right (by positivity)
        hh1.le)) hsinc_le).trans_eq (by ring))
    exact hdiff.trans (((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      h1_le_exp) hh.le).trans_eq (by dsimp [C_large]; ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le) (Real.exp_pos _).le))

/-! ### 4. Truncation Error and Convergence (`\label{thm:SE-Sinc-indef}`) -/

private noncomputable def complIccEquivSumIndef (M N : ℕ) :
    ℕ ⊕ ℕ ≃ ↥((Finset.Icc (-(M : ℤ)) (N : ℤ) : Set ℤ)ᶜ) where
  toFun | Sum.inl k => ⟨-(M : ℤ) - 1 - (k : ℤ), by simp; omega⟩
        | Sum.inr k => ⟨(N : ℤ) + 1 + (k : ℤ), by simp; omega⟩
  invFun j := if hj : (j : ℤ) ≤ -(M : ℤ) - 1
    then Sum.inl ((-(M : ℤ) - 1 - (j : ℤ)).toNat) else Sum.inr (((j : ℤ) - ((N : ℤ) + 1)).toNat)
  left_inv | Sum.inl k => by simp; omega
           | Sum.inr k => by simp [show ¬ ((N : ℤ) + 1 + (k : ℤ) ≤ -(M : ℤ) - 1) by omega]
  right_inv j := by
    have hj := j.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hj
    dsimp only; split_ifs <;> exact Subtype.ext (by dsimp only; omega)

private lemma seSincIndef_tail_split {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hh : 0 < h) (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (M N : ℕ) (t : ℝ) :
    let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ) * seTransformDerivC ζ
    let a : ℤ → ℂ := fun j ↦ F ((j * h : ℝ) : ℂ) * (sincIndefInt j h (seInv t) : ℂ)
    Approximation.sincIndefInf F h (seInv t) - seSincIndefApprox f M N h t =
      (∑' k : ℕ, a (-(M : ℤ) - 1 - (k : ℤ))) + ∑' k : ℕ, a ((N : ℤ) + 1 + (k : ℤ)) := by
  intro F a
  have hsum_norm : Summable (fun j : ℤ ↦ ‖F ((j * h : ℝ) : ℂ)‖) :=
    summable_norm_F_se_indef hd0 hd hc hα0 hα1 hβ0 hh hf_bound
  have ha_sum : Summable a := (Approximation.summable_sincIndefInf_of_summable_norm hsum_norm
    (seInv t)).congr fun j ↦ by dsimp [a]; rw [sincIndefInt_eq]
  have hsum_comp : Summable (fun x : ℕ ⊕ ℕ ↦ a (complIccEquivSumIndef M N x)) :=
    (complIccEquivSumIndef M N).summable_iff.mpr (ha_sum.subtype _)
  rw [show Approximation.sincIndefInf F h (seInv t) = ∑' j : ℤ, a j from
      (Approximation.sincIndefInf_def F h (seInv t)).trans
        (tsum_congr fun j ↦ by dsimp [a]; rw [sincIndefInt_eq]),
    show seSincIndefApprox f M N h t = ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a j from
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp [a, F]; rw [seTransformC_ofReal, seTransformDerivC_ofReal, mul_assoc],
    ← ha_sum.sum_add_tsum_compl (s := Finset.Icc (-(M : ℤ)) (N : ℤ)), add_sub_cancel_left,
    ← (complIccEquivSumIndef M N).tsum_eq (fun x ↦ a x),
    Summable.tsum_sum (hsum_comp.comp_injective Sum.inl_injective)
      (hsum_comp.comp_injective Sum.inr_injective)]
  dsimp [complIccEquivSumIndef]

private lemma seSincIndef_tail_geom {F : ℂ → ℂ} {C₀ r h : ℝ} (hC₀ : 0 ≤ C₀) (hr : 0 < r)
    (hh : 0 < h) (K : ℕ) (idx : ℕ → ℤ) (t : ℝ)
    (hF : ∀ k : ℕ, ‖F ((idx k * h : ℝ) : ℂ)‖ ≤
      C₀ * Real.exp (-r * ((K : ℝ) + 1) * h) * (Real.exp (-r * h)) ^ k) :
    ‖∑' k : ℕ, F ((idx k * h : ℝ) : ℂ) * (sincIndefInt (idx k) h (seInv t) : ℂ)‖ ≤
      (C₀ * (1 + 2 / Real.pi) / r) * Real.exp (-r * (K : ℝ) * h) := by
  let b : ℕ → ℝ := fun k ↦
    C₀ * (1 + 2 / Real.pi) * h * Real.exp (-r * ((K : ℝ) + 1) * h) * (Real.exp (-r * h)) ^ k
  have hdom : ∀ k : ℕ,
      ‖F ((idx k * h : ℝ) : ℂ) * (sincIndefInt (idx k) h (seInv t) : ℂ)‖ ≤ b k := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sincIndefInt_eq, abs_mul, abs_of_pos hh]
    exact (mul_le_mul (hF k) (mul_le_mul_of_nonneg_left
      (Approximation.abs_one_half_add_sineIntegral_div_pi_le _) hh.le)
      (by positivity) (by positivity)).trans_eq (by dsimp [b]; ring)
  have hr_lt : Real.exp (-r * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hr, hh])
  have hb_sum : Summable b := (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have hterm_sum := hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have htsum_eq : ∑' k : ℕ, b k = C₀ * (1 + 2 / Real.pi) * h * Real.exp (-r * (K : ℝ) * h) *
      (Real.exp (-r * h) / (1 - Real.exp (-r * h))) := by
    dsimp [b]; rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt,
      show -r * ((K : ℝ) + 1) * h = (-r * (K : ℝ) * h) + (-r * h) by ring, Real.exp_add]; ring
  have hfrac : Real.exp (-r * h) / (1 - Real.exp (-r * h)) ≤ (r * h)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (sub_pos.mpr hr_lt) (mul_pos hr hh)]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r * h)) (Real.exp_pos (-r * h)).le
    rw [← Real.exp_add, show r * h + -r * h = 0 by ring, Real.exp_zero] at h1; linarith
  exact ((norm_tsum_le_tsum_norm hterm_sum).trans (hterm_sum.tsum_le_tsum hdom hb_sum)).trans
    (htsum_eq ▸ (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq
      (by field_simp [hr.ne', hh.ne']))

private lemma min_mul_le_seTrunc_indef {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    min α β * (n : ℝ) ≤ α * (seTruncM α β n : ℝ) ∧
      min α β * (n : ℝ) ≤ β * (seTruncN α β n : ℝ) := by
  rw [seTruncM_eq, seTruncN_eq]; split_ifs with h
  · refine ⟨by rw [h], ?_⟩
    rw [h, show α * (n : ℝ) = β * ((α / β) * (n : ℝ)) by field_simp [hβ.ne']]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hβ.le
  · have hmin := min_eq_right (lt_of_not_ge fun hle ↦ h (min_eq_left hle)).le
    refine ⟨?_, by rw [hmin]⟩
    rw [hmin, show β * (n : ℝ) = α * ((β / α) * (n : ℝ)) by field_simp [hα.ne']]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hα.le

/-- **SE-Sinc indefinite integration convergence theorem** (`\label{thm:SE-Sinc-indef}`):
for $f$ analytic on `seDomain d` ($0 < d < \pi$) with boundary decay `α ∈ (0, 1]` and `β > 0`,
`‖∫_0^t f(s) ds - seSincIndefApprox f M N h t‖ ≤ C * exp(-√(π d min(α, β) n))`
uniformly for all `n ≥ 1` and `t > 0`. -/
theorem thm_seSinc_indef {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
          seSincIndefApprox f (seTruncM α β n) (seTruncN α β n)
            (seStep d (min α β) n) t‖ ≤
        C * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C_disc, hC_disc_pos, hdisc⟩ :=
    se_indef_discretization_error hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  set μ : ℝ := min α β; have hμ_pos : 0 < μ := lt_min hα0 hβ0
  have hM₀_pos := seMachidaConst_pos hd0 hd; let C₀ : ℝ := cDagger * seMachidaConst d ^ (1 - α)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have h1_pos : 0 < seStep d μ 1 := by rw [seStep_def]; positivity
  let C : ℝ := C_disc * seStep d μ 1 + C₀ * (1 + 2 / Real.pi) / α + C₀ * (1 + 2 / Real.pi) / β
  refine ⟨C, by positivity, fun n hn t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set h : ℝ := seStep d μ n; have hh_pos : 0 < h := by dsimp [h]; rw [seStep_def]; positivity
  have hpi_d_h : Real.pi * d / h = Real.sqrt (Real.pi * d * μ * (n : ℝ)) := by
    rw [← Real.sqrt_sq (div_nonneg (by positivity) hh_pos.le)]
    congr 1; dsimp [h]; rw [seStep_def, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hμn_h : μ * (n : ℝ) * h = Real.sqrt (Real.pi * d * μ * (n : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ μ * (n : ℝ) * h)]
    congr 1; dsimp [h]; rw [seStep_def, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hh_le_h1 : h ≤ seStep d μ 1 := by
    simp only [h, seStep_def, Nat.cast_one, mul_one]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right hμ_pos.le hn_ge1))
  let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ) * seTransformDerivC ζ
  let M : ℕ := seTruncM α β n; let N : ℕ := seTruncN α β n
  let L : ℂ := ∑' k : ℕ, F (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
    (sincIndefInt (-(M : ℤ) - 1 - (k : ℤ)) h (seInv t) : ℂ)
  let R : ℂ := ∑' k : ℕ, F ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
    (sincIndefInt ((N : ℤ) + 1 + (k : ℤ)) h (seInv t) : ℂ)
  have hsplit : Approximation.sincIndefInf F h (seInv t) - seSincIndefApprox f M N h t =
      L + R := seSincIndef_tail_split hd0 hd hc hα0 hα1 hβ0 hh_pos hf_bound M N t
  obtain ⟨hM_tr, hN_tr⟩ := min_mul_le_seTrunc_indef hα0 hβ0 n
  have hdisc_bd := ((hdisc h hh_pos t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh_le_h1 hC_disc_pos.le) (Real.exp_pos _).le)).trans_eq
    (by rw [neg_mul, neg_div, hpi_d_h])
  have hleft_bd : ‖L‖ ≤ (C₀ * (1 + 2 / Real.pi) / α) *
      Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) :=
    (seSincIndef_tail_geom (F := F) hC₀_pos.le hα0 hh_pos M (fun k ↦ -(M : ℤ) - 1 - (k : ℤ)) t
      fun k ↦ ((norm_se_indef_ofReal_le_exp hd0 hd hc hα0 hα1 hβ0 hf_bound _).1).trans_eq (by
        rw [← Real.exp_nat_mul, mul_assoc C₀, ← Real.exp_add]; congr 2; push_cast; ring)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by rw [← hμn_h]; nlinarith [hM_tr, hh_pos])) (by positivity))
  have hright_bd : ‖R‖ ≤ (C₀ * (1 + 2 / Real.pi) / β) *
      Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) :=
    (seSincIndef_tail_geom (F := F) hC₀_pos.le hβ0 hh_pos N (fun k ↦ (N : ℤ) + 1 + (k : ℤ)) t
      fun k ↦ ((norm_se_indef_ofReal_le_exp hd0 hd hc hα0 hα1 hβ0 hf_bound _).2).trans_eq (by
        rw [← Real.exp_nat_mul, mul_assoc C₀, ← Real.exp_add]; congr 2; push_cast; ring)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by rw [← hμn_h]; nlinarith [hN_tr, hh_pos])) (by positivity))
  rw [← sub_add_sub_cancel (∫ s in (0 : ℝ)..t, f (s : ℂ))
      (Approximation.sincIndefInf F h (seInv t)) (seSincIndefApprox f M N h t), hsplit]
  refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
    ((add_le_add hdisc_bd (add_le_add hleft_bd hright_bd)).trans_eq (by dsimp [C]; ring))

/-- Uniform supremum form of `thm_seSinc_indef` (`\label{thm:SE-Sinc-indef}`) over
$t \in (0, \infty)$. -/
theorem thm_seSinc_indef_sSup {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖(∫ s in (0 : ℝ)..(t : ℝ), f (s : ℂ)) -
            seSincIndefApprox f (seTruncM α β n) (seTruncN α β n)
              (seStep d (min α β) n) (t : ℝ)‖) ≤
        C * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_seSinc_indef hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  exact ⟨C, hC_pos, fun n hn ↦ csSup_le ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
    (Set.forall_mem_range.mpr fun t ↦ hpt n hn t.1 t.2)⟩

/-! ### 5. Positive Non-Vacuity Witness -/

/-- Positive non-vacuity witness: $f(z) = e^{-z}$ on `seDomain 1` with `d = 1`, `α = 1`, `β = 1`,
`cDagger = 1`, and $\int_0^t e^{-s}\,ds = 1 - e^{-t}$. -/
theorem seSincIndef_witness :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖(1 - Complex.exp (-(t : ℂ))) -
          seSincIndefApprox (fun z : ℂ ↦ Complex.exp (-z)) n n (seStep 1 1 n) t‖ ≤
        C * Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-z)
  obtain ⟨C, hC_pos, hmain⟩ := thm_seSinc_indef (f := f) zero_lt_one
    (by linarith [Real.pi_gt_three]) zero_lt_one zero_lt_one le_rfl zero_lt_one
    (Complex.differentiable_exp.comp differentiable_id.neg).differentiableOn
    (fun z _ ↦ by simp [f])
  refine ⟨C, hC_pos, fun n hn t ht ↦ ?_⟩
  have hint_eq : (∫ s in (0 : ℝ)..t, f (s : ℂ)) = 1 - Complex.exp (-(t : ℂ)) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -Complex.exp (-(x : ℂ))) (f (s : ℂ)) s := fun s _ ↦
      (by simpa using ((Complex.hasDerivAt_exp (-(s : ℂ))).comp (s : ℂ)
        (hasDerivAt_id (s : ℂ)).neg).fun_neg :
        HasDerivAt (fun z : ℂ ↦ -Complex.exp (-z)) (Complex.exp (-s : ℂ)) (s : ℂ)).comp_ofReal
    simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).intervalIntegrable 0 t)
  have hpt := hmain n hn t ht; rw [hint_eq, seTruncM_eq, seTruncN_eq] at hpt
  simpa [mul_one] using hpt

end Papers.arxiv_2306_15175

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.ApproxPositivity

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.LogHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Logarithmic Sobolev Composition and Division Operators (`arXiv:2303.12522`)

This module constructs the Sobolev logarithm `logW1p` (`log θ ∈ H¹(a, b)`) and continuous-division
operator `divRepLp` (`g / θ ∈ L²(a, b)`) along strictly positive `H¹(a, b)` functions bounded below
by `θ_hat > 0`, and establishes continuity of `t ↦ log θ_n(t)` in `H¹(a, b)` and `L²(0, T; L²)`
integrability of `t ↦ θ_{n,t}(t) / θ_n(t)`.

## Main declarations

* `Papers.«arxiv-2303.12522».divRepLp`: quotient `g / θ ∈ L²(a, b)` against the continuous
  representative of `θ`.
* `Papers.«arxiv-2303.12522».logW1p`: Sobolev logarithm `log θ ∈ H¹(a, b)`.
* `Papers.«arxiv-2303.12522».continuousOn_logW1p`: continuity of `t ↦ log θ_n(t)` into `H¹(a, b)`.
* `Papers.«arxiv-2303.12522».continuousOn_mode_div_rep`: continuity of mode quotients
  `e_k / θ_n(t)`.
* `Papers.«arxiv-2303.12522».memLp_divRepLp_traj`: `L²(0, T; L²(a, b))` membership of
  `θ_{n,t} / θ_n`.

## Source correspondence

* `main.tex`:
  * Section 4.3, proof of Lemma 4.7 (`\label{logarytmy}`): regularity of `τ_n = log θ_n` and
    `τ_{n,t} = θ_{n,t} / θ_n`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_lt (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

/-- Continuous functions on `[a, b]` belong to `L²(a, b)`. -/
lemma memLp_two_Ioo_of_continuousOn_lt {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_lt a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo_lt {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_lt {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_lt hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma abs_log_sub_log_le_lt {θ_hat y₁ y₂ : ℝ} (hθ : 0 < θ_hat)
    (hy₁ : θ_hat ≤ y₁) (hy₂ : θ_hat ≤ y₂) :
    |Real.log y₂ - Real.log y₁| ≤ |y₂ - y₁| / θ_hat := by
  have hp₁ : 0 < y₁ := hθ.trans_le hy₁
  have hp₂ : 0 < y₂ := hθ.trans_le hy₂
  have hhalf : ∀ {u v : ℝ}, θ_hat ≤ u → 0 < v →
      Real.log v - Real.log u ≤ |v - u| / θ_hat := fun {u v} hu hv ↦ by
    have hup : 0 < u := hθ.trans_le hu
    rw [← Real.log_div hv.ne' hup.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv hup)
    have h2 : v / u - 1 = (v - u) / u := by field_simp
    have h3 : (v - u) / u ≤ |v - u| / u := div_le_div_of_nonneg_right (le_abs_self _) hup.le
    have h4 : |v - u| / u ≤ |v - u| / θ_hat :=
      div_le_div_of_nonneg_left (abs_nonneg _) hθ hu
    linarith
  refine abs_le.mpr ⟨?_, hhalf hy₁ hp₂⟩
  have hsw := hhalf hy₂ hp₁
  rw [abs_sub_comm] at hsw
  linarith

/-- Quadratic remainder bound for `log y₂ - log y₁ - (y₂ - y₁) / y₂` when `y₁, y₂ ≥ θ_hat > 0`. -/
lemma log_sub_log_sub_div_bounds_lt {θ_hat y₁ y₂ : ℝ} (hθ : 0 < θ_hat)
    (hy₁ : θ_hat ≤ y₁) (hy₂ : θ_hat ≤ y₂) :
    0 ≤ (Real.log y₂ - Real.log y₁) - (y₂ - y₁) / y₂ ∧
      (Real.log y₂ - Real.log y₁) - (y₂ - y₁) / y₂ ≤ (y₂ - y₁) ^ 2 / θ_hat ^ 2 := by
  have hp₁ : 0 < y₁ := hθ.trans_le hy₁
  have hp₂ : 0 < y₂ := hθ.trans_le hy₂
  have hid1 : (Real.log y₂ - Real.log y₁) - (y₂ - y₁) / y₂ =
      (y₁ / y₂ - 1) - Real.log (y₁ / y₂) := by
    rw [Real.log_div hp₁.ne' hp₂.ne']
    have : (y₂ - y₁) / y₂ = 1 - y₁ / y₂ := by field_simp
    linarith
  have hlow : 0 ≤ (Real.log y₂ - Real.log y₁) - (y₂ - y₁) / y₂ := by
    rw [hid1]
    linarith [Real.log_le_sub_one_of_pos (div_pos hp₁ hp₂)]
  have hup_log : -Real.log (y₁ / y₂) ≤ y₂ / y₁ - 1 := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_sub_one_of_pos (div_pos hp₂ hp₁)
  have hid2 : (y₁ / y₂ - 1) + (y₂ / y₁ - 1) = (y₂ - y₁) ^ 2 / (y₁ * y₂) := by
    field_simp; ring
  have hup : (Real.log y₂ - Real.log y₁) - (y₂ - y₁) / y₂ ≤ (y₂ - y₁) ^ 2 / θ_hat ^ 2 := by
    calc (Real.log y₂ - Real.log y₁) - (y₂ - y₁) / y₂
        = (y₁ / y₂ - 1) + (-Real.log (y₁ / y₂)) := by rw [hid1]; ring
      _ ≤ (y₁ / y₂ - 1) + (y₂ / y₁ - 1) := by linarith only [hup_log]
      _ = (y₂ - y₁) ^ 2 / (y₁ * y₂) := hid2
      _ ≤ (y₂ - y₁) ^ 2 / θ_hat ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hθ 2)
            (by nlinarith [mul_le_mul hy₁ hy₂ hθ.le hp₁.le])
  exact ⟨hlow, hup⟩

private lemma memLp_div_rep_lt {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (r : C(Icc a b, ℝ)) (hpos : ∀ x : Icc a b, θ_hat ≤ r x) :
    MemLp (fun x ↦ g x / r (projIcc a b hab.le x)) 2 (volume.restrict (Ioo a b)) := by
  have hinv_cont : Continuous (fun x ↦ (r (projIcc a b hab.le x))⁻¹) :=
    (r.continuous.comp continuous_projIcc).inv₀ fun x ↦
      (hθ.trans_le (hpos (projIcc a b hab.le x))).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ g x / r (projIcc a b hab.le x))
      (volume.restrict (Ioo a b)) := by
    simp_rw [div_eq_mul_inv]
    exact hg.aestronglyMeasurable.mul hinv_cont.aestronglyMeasurable
  refine (hg.norm.const_mul (1 / θ_hat)).mono' hmeas ?_
  filter_upwards with x
  have hx := hpos (projIcc a b hab.le x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (hθ.trans_le hx),
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hθ hx) (abs_nonneg _)

/-- Division of an `L²(a, b)` function by the continuous interval representative of a strictly
positive `H¹(a, b)` function. -/
def divRepLp {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (memLp_div_rep_lt hab hθ (Lp.memLp g) (W1p.intervalRepresentativeL hab θ) hpos).toLp _

/-- Pointwise a.e. characterization of `divRepLp` on `(a, b)`. -/
lemma coeFn_divRepLp {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    (divRepLp hab hθ g θ hpos : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (g : ℝ → ℝ) x / W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x) :=
  (memLp_div_rep_lt hab hθ (Lp.memLp g) (W1p.intervalRepresentativeL hab θ) hpos).coeFn_toLp

private lemma exists_logW1p_lt {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    ∃! w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ x : Icc a b,
        W1p.intervalRepresentativeL hab w x =
          Real.log (W1p.intervalRepresentativeL hab θ x)) ∧
      (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ (W1p.gradient θ : ℝ → ℝ) x /
          W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x) := by
  let r : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (r x)
  let w₁ : ℝ → ℝ :=
    fun x ↦ (W1p.gradient θ : ℝ → ℝ) x / W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)
  have hr_pos : ∀ x, 0 < r x := fun x ↦ hθ.trans_le (hpos (projIcc a b hab.le x))
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ a b :=
    (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab θ).log
      fun t _ ↦ (hr_pos t).ne'
  have hw₀_der : deriv w₀ =ᵐ[volume.restrict (Ioo a b)] w₁ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab θ] with x hx hmem
    have hdx := hx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)
    exact (hdx.log (hr_pos x).ne').deriv
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Ioo a b)) :=
    memLp_div_rep_lt hab hθ (Lp.memLp (W1p.gradient θ)) (W1p.intervalRepresentativeL hab θ) hpos
  obtain ⟨w, hw_rep, -⟩ :=
    W1p.existsUnique_intervalRepresentativeL_eq hab hw₀_ac (hw₁_mem.ae_eq hw₀_der.symm)
  have hw_proj : ∀ t : ℝ, W1p.intervalRepresentativeL hab w (projIcc a b hab.le t) = w₀ t :=
    fun t ↦ by
      rw [hw_rep (projIcc a b hab.le t)]
      simp only [w₀, r, projIcc_of_mem hab.le (projIcc a b hab.le t).2]
  have hw_grad : (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w₁ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab w,
      (ae_restrict_iff' measurableSet_Ioo).mp hw₀_der] with x hdw hdw0 hx
    have hx_ioc : x ∈ Ι a b := uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hx
    have h1 := hdw hx_ioc
    rw [funext hw_proj] at h1
    rw [← hdw0 hx, h1.deriv]
  refine ⟨w, ⟨fun x ↦ ?_, hw_grad⟩, fun w' ⟨hw'_rep, _⟩ ↦ ?_⟩
  · simpa only [w₀, r, projIcc_of_mem hab.le x.2] using hw_rep x
  · apply W1p.intervalRepresentativeL_injective hab
    ext x
    rw [hw'_rep x, hw_rep x]
    simp only [w₀, r, projIcc_of_mem hab.le x.2]

/-- Sobolev logarithm `log θ ∈ H¹(a, b)` for `θ ∈ H¹(a, b)` bounded below by `θ_hat > 0` on
`[a, b]`. -/
def logW1p {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (exists_logW1p_lt hab hθ θ hpos).choose

/-- Continuous representative formula for `logW1p`. -/
lemma logW1p_rep {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) (x : Icc a b) :
    W1p.intervalRepresentativeL hab (logW1p hab hθ θ hpos) x =
      Real.log (W1p.intervalRepresentativeL hab θ x) :=
  (exists_logW1p_lt hab hθ θ hpos).choose_spec.1.1 x

/-- Weak derivative formula for `logW1p`. -/
lemma logW1p_grad {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    (W1p.gradient (logW1p hab hθ θ hpos) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (W1p.gradient θ : ℝ → ℝ) x /
        W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x) :=
  (exists_logW1p_lt hab hθ θ hpos).choose_spec.1.2

/-- Pointwise a.e. value formula for `logW1p`. -/
lemma logW1p_value {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    (W1p.value (logW1p hab hθ θ hpos) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Real.log (W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)) := by
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (logW1p hab hθ θ hpos)] with x hx
  rw [hx, logW1p_rep]

private lemma norm_logW1p_sub_le {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hu : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab u x)
    (hv : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab v x) :
    ‖logW1p hab hθ u hu - logW1p hab hθ v hv‖ ^ 2 ≤
      ((b - a) / θ_hat ^ 2) *
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ ^ 2 +
        ((1 / θ_hat) * ‖W1p.gradient u - W1p.gradient v‖ +
          (1 / θ_hat ^ 2) *
            ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ *
            ‖W1p.gradient v‖) ^ 2 := by
  have := isFiniteMeasure_Ioo_lt a b
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hval_sq : ‖W1p.value (logW1p hab hθ u hu - logW1p hab hθ v hv)‖ ^ 2 ≤
      ((b - a) / θ_hat ^ 2) *
        ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    let dR : ℝ := ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖
    have hi_le : ∫ x in Ioo a b,
        ‖(W1p.value (logW1p hab hθ u hu - logW1p hab hθ v hv) : ℝ → ℝ) x‖ ^ 2 ≤
        ∫ _ in Ioo a b, (dR / θ_hat) ^ 2 := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (integrableOn_const (by simp)) ?_
      filter_upwards [W1p.value_sub_ae (logW1p hab hθ u hu) (logW1p hab hθ v hv),
        logW1p_value hab hθ u hu, logW1p_value hab hθ v hv] with x hsub hlu hlv
      rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hlu, hlv]
      have hlog := abs_log_sub_log_le_lt hθ (hv (projIcc a b hab.le x)) (hu (projIcc a b hab.le x))
      have hrep : |W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) -
          W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)| ≤ dR :=
        ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u -
          W1p.intervalRepresentativeL hab v) (projIcc a b hab.le x)
      have habs_le : |Real.log (W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) -
          Real.log (W1p.intervalRepresentativeL hab v (projIcc a b hab.le x))| ≤ dR / θ_hat :=
        hlog.trans (div_le_div_of_nonneg_right hrep hθ.le)
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs_le
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hi_le
    refine hi_le.trans_eq ?_
    dsimp only [dR]; ring
  have hgrad_le : ‖W1p.gradient (logW1p hab hθ u hu - logW1p hab hθ v hv)‖ ≤
      (1 / θ_hat) * ‖W1p.gradient u - W1p.gradient v‖ +
        (1 / θ_hat ^ 2) *
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ *
          ‖W1p.gradient v‖ := by
    let dLp : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
      (1 / θ_hat) • (Lp.memLp (W1p.gradient u - W1p.gradient v)).abs.toLp _ +
      ((1 / θ_hat ^ 2) * ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖) •
        (Lp.memLp (W1p.gradient v)).abs.toLp _
    have hpt : ∀ᵐ x ∂volume.restrict (Ioo a b),
        ‖(W1p.gradient (logW1p hab hθ u hu - logW1p hab hθ v hv) : ℝ → ℝ) x‖ ≤
          ‖(dLp : ℝ → ℝ) x‖ := by
      rw [W1p.gradient_sub]
      filter_upwards [Lp.coeFn_sub (W1p.gradient (logW1p hab hθ u hu))
          (W1p.gradient (logW1p hab hθ v hv)),
        logW1p_grad hab hθ u hu, logW1p_grad hab hθ v hv,
        Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v),
        Lp.coeFn_add ((1 / θ_hat) • ((Lp.memLp (W1p.gradient u - W1p.gradient v)).abs.toLp _))
          (((1 / θ_hat ^ 2) *
            ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖) •
            ((Lp.memLp (W1p.gradient v)).abs.toLp _)),
        Lp.coeFn_smul (1 / θ_hat) ((Lp.memLp (W1p.gradient u - W1p.gradient v)).abs.toLp _),
        Lp.coeFn_smul ((1 / θ_hat ^ 2) *
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖)
          ((Lp.memLp (W1p.gradient v)).abs.toLp _),
        (Lp.memLp (W1p.gradient u - W1p.gradient v)).abs.coeFn_toLp,
        (Lp.memLp (W1p.gradient v)).abs.coeFn_toLp] with
        x hg hg1 hg2 hguv hadd hsm1 hsm2 habs1 habs2
      set p := projIcc a b hab.le x
      have hu_pos : 0 < W1p.intervalRepresentativeL hab u p := hθ.trans_le (hu p)
      have hv_pos : 0 < W1p.intervalRepresentativeL hab v p := hθ.trans_le (hv p)
      have hid : (W1p.gradient u : ℝ → ℝ) x / W1p.intervalRepresentativeL hab u p -
          (W1p.gradient v : ℝ → ℝ) x / W1p.intervalRepresentativeL hab v p =
          ((W1p.gradient u - W1p.gradient v : Lp ℝ 2 _) : ℝ → ℝ) x /
            W1p.intervalRepresentativeL hab u p +
          (W1p.gradient v : ℝ → ℝ) x *
            ((W1p.intervalRepresentativeL hab v p - W1p.intervalRepresentativeL hab u p) /
              (W1p.intervalRepresentativeL hab u p * W1p.intervalRepresentativeL hab v p)) := by
        rw [hguv, Pi.sub_apply]; field_simp; ring
      have hterm1 : |((W1p.gradient u - W1p.gradient v : Lp ℝ 2 _) : ℝ → ℝ) x /
          W1p.intervalRepresentativeL hab u p| ≤
          (1 / θ_hat) * |((W1p.gradient u - W1p.gradient v : Lp ℝ 2 _) : ℝ → ℝ) x| := by
        rw [abs_div, abs_of_pos hu_pos, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_div] using one_div_le_one_div_of_le hθ (hu p)) (abs_nonneg _)
      have hrep : |W1p.intervalRepresentativeL hab v p - W1p.intervalRepresentativeL hab u p| ≤
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ := by
        rw [abs_sub_comm]
        exact ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u -
          W1p.intervalRepresentativeL hab v) p
      have hterm2 : |(W1p.gradient v : ℝ → ℝ) x *
          ((W1p.intervalRepresentativeL hab v p - W1p.intervalRepresentativeL hab u p) /
            (W1p.intervalRepresentativeL hab u p * W1p.intervalRepresentativeL hab v p))| ≤
          (1 / θ_hat ^ 2) *
            ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ *
            |(W1p.gradient v : ℝ → ℝ) x| := by
        rw [abs_mul, abs_div, abs_of_pos (mul_pos hu_pos hv_pos), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [div_eq_mul_inv, show (1 / θ_hat ^ 2) *
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ =
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ * (θ_hat ^ 2)⁻¹
          by ring]
        exact mul_le_mul hrep (inv_anti₀ (pow_pos hθ 2)
          (by nlinarith [mul_le_mul (hu p) (hv p) hθ.le hu_pos.le])) (by positivity)
          (norm_nonneg _)
      have hdLp_eq : (dLp : ℝ → ℝ) x =
          (1 / θ_hat) * |((W1p.gradient u - W1p.gradient v : Lp ℝ 2 _) : ℝ → ℝ) x| +
          ((1 / θ_hat ^ 2) *
            ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖) *
            |(W1p.gradient v : ℝ → ℝ) x| := by
        dsimp only [dLp]
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul,
          habs1, habs2, Pi.abs_apply, Pi.abs_apply]
      have hrhsnn : 0 ≤ (dLp : ℝ → ℝ) x := by rw [hdLp_eq]; positivity
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhsnn, hg, Pi.sub_apply, hg1, hg2, hid, hdLp_eq]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hnorm_d : ‖dLp‖ ≤ (1 / θ_hat) * ‖W1p.gradient u - W1p.gradient v‖ +
        (1 / θ_hat ^ 2) *
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ *
          ‖W1p.gradient v‖ := by
      have ha1 : ‖(Lp.memLp (W1p.gradient u - W1p.gradient v)).abs.toLp _‖ =
          ‖W1p.gradient u - W1p.gradient v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae ((Lp.memLp (W1p.gradient u - W1p.gradient v)).abs.coeFn_toLp.mono
          fun x hx ↦ by dsimp only; rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_abs])
      have ha2 : ‖(Lp.memLp (W1p.gradient v)).abs.toLp _‖ = ‖W1p.gradient v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae ((Lp.memLp (W1p.gradient v)).abs.coeFn_toLp.mono
          fun x hx ↦ by dsimp only; rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_abs])
      have h1nn : 0 ≤ 1 / θ_hat := by positivity
      have h2nn : 0 ≤ (1 / θ_hat ^ 2) *
          ‖W1p.intervalRepresentativeL hab u - W1p.intervalRepresentativeL hab v‖ := by positivity
      dsimp only [dLp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1nn, Real.norm_of_nonneg h2nn]
      exact (add_le_add (mul_le_mul_of_nonneg_left ha1.le h1nn)
        (mul_le_mul_of_nonneg_left ha2.le h2nn)).trans_eq (by ring)
    exact (Lp.norm_le_norm_of_ae_le hpt).trans hnorm_d
  exact add_le_add hval_sq (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2)

/-- Continuity on `[0, T]` of `t ↦ logW1p (θ_n t)` in `H¹(a, b)`. -/
lemma continuousOn_logW1p {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hcont : ContinuousOn θ_n (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x) :
    ContinuousOn
      (fun t ↦ if ht : t ∈ Icc 0 T then logW1p hab hθ (θ_n t) (hpos t ht) else 0)
      (Icc 0 T) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ W1p.gradient (θ_n t)
  let r : ℝ → C(Icc a b, ℝ) := fun t ↦ W1p.intervalRepresentativeL hab (θ_n t)
  have hg0 : Tendsto (fun t ↦ ‖g t - g t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp <| by
      simpa only [g, Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
          (p := 2)).continuous.continuousAt.comp_continuousWithinAt (hcont t₀ ht₀)).tendsto
  have hr0 : Tendsto (fun t ↦ ‖r t - r t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((W1p.intervalRepresentativeL hab).continuous.continuousAt.comp_continuousWithinAt
        (hcont t₀ ht₀))
  let B : ℝ → ℝ := fun t ↦
    Real.sqrt (((b - a) / θ_hat ^ 2) * ‖r t - r t₀‖ ^ 2 +
      ((1 / θ_hat) * ‖g t - g t₀‖ +
        (1 / θ_hat ^ 2) * ‖r t - r t₀‖ * ‖g t₀‖) ^ 2)
  have hB0 : Tendsto B (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ((b - a) / θ_hat ^ 2) * ‖r t - r t₀‖ ^ 2 +
        ((1 / θ_hat) * ‖g t - g t₀‖ +
          (1 / θ_hat ^ 2) * ‖r t - r t₀‖ * ‖g t₀‖) ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      convert (tendsto_const_nhds.mul (hr0.pow 2)).add
        (((tendsto_const_nhds.mul hg0).add
          ((tendsto_const_nhds.mul hr0).mul tendsto_const_nhds)).pow 2) using 2
      ring
    simpa only [B, Real.sqrt_zero] using h1.sqrt
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hB0
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dite_eq_left ht, dite_eq_left ht₀]
  have hsq := norm_logW1p_sub_le hab hθ (θ_n t) (θ_n t₀) (hpos t ht) (hpos t₀ ht₀)
  have hle : ‖logW1p hab hθ (θ_n t) (hpos t ht) -
      logW1p hab hθ (θ_n t₀) (hpos t₀ ht₀)‖ ^ 2 ≤ B t ^ 2 := by
    refine hsq.trans_eq ?_
    dsimp only [B, g, r]
    rw [Real.sq_sqrt (by positivity)]
  exact le_of_sq_le_sq hle (Real.sqrt_nonneg _)

/-- Continuous `L²(a, b)` trajectory `t ↦ e_k / θ_n(t)` on `[0, T]`. -/
lemma continuousOn_mode_div_rep {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hcont : ContinuousOn θ_n (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (k : ℕ) :
    ∃ φ_k : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      ContinuousOn φ_k (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (φ_k t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ intervalSineMode a b k x /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) := by
  have := isFiniteMeasure_Ioo_lt a b
  classical
  let φ_k : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    if ht : t ∈ Icc 0 T then
      divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht)
    else 0
  refine ⟨φ_k, ?_, fun t ht ↦ ?_⟩
  · intro t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    let M_mode : ℝ := Real.sqrt (2 / (b - a))
    have hM_nn : 0 ≤ M_mode := Real.sqrt_nonneg _
    have hmode_le : ∀ x : ℝ, |intervalSineMode a b k x| ≤ M_mode := fun x ↦ by
      rw [intervalSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
    let r : ℝ → C(Icc a b, ℝ) := fun t ↦ W1p.intervalRepresentativeL hab (θ_n t)
    have hr0 : Tendsto (fun t ↦ ‖r t - r t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        ((W1p.intervalRepresentativeL hab).continuous.continuousAt.comp_continuousWithinAt
          (hcont t₀ ht₀))
    let C_rad : ℝ := Real.sqrt (b - a) * M_mode / θ_hat ^ 2
    have hC0 : Tendsto (fun t ↦ C_rad * ‖r t - r t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hr0
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hC0
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [φ_k]
    rw [dite_eq_left ht, dite_eq_left ht₀]
    have hsq : ‖divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht) -
        divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t₀) (hpos t₀ ht₀)‖ ^ 2 ≤
        (C_rad * ‖r t - r t₀‖) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hi_le : ∫ x in Ioo a b,
          ‖((divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht) -
            divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t₀) (hpos t₀ ht₀) :
              Lp ℝ 2 _) : ℝ → ℝ) x‖ ^ 2 ≤
          ∫ _ in Ioo a b, ((M_mode / θ_hat ^ 2) * ‖r t - r t₀‖) ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (integrableOn_const (by simp)) ?_
        filter_upwards [Lp.coeFn_sub
            (divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht))
            (divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t₀) (hpos t₀ ht₀)),
          coeFn_divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht),
          coeFn_divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t₀) (hpos t₀ ht₀),
          coeFn_intervalSineHilbertBasis hab k] with x hsub h1 h2 hB
        set p := projIcc a b hab.le x
        have ht_pos : 0 < r t p := hθ.trans_le (hpos t ht p)
        have ht0_pos : 0 < r t₀ p := hθ.trans_le (hpos t₀ ht₀ p)
        have hdiff_eq : (intervalSineHilbertBasis hab k : ℝ → ℝ) x / r t p -
            (intervalSineHilbertBasis hab k : ℝ → ℝ) x / r t₀ p =
            intervalSineMode a b k x * ((r t₀ p - r t p) / (r t p * r t₀ p)) := by
          rw [hB]; field_simp
        have hrep : |r t₀ p - r t p| ≤ ‖r t - r t₀‖ := by
          rw [abs_sub_comm]; exact ContinuousMap.norm_coe_le_norm (r t - r t₀) p
        have hdiv : |r t₀ p - r t p| / (r t p * r t₀ p) ≤ ‖r t - r t₀‖ / θ_hat ^ 2 :=
          div_le_div₀ (norm_nonneg _) hrep (pow_pos hθ 2)
            (by nlinarith [mul_le_mul (hpos t ht p) (hpos t₀ ht₀ p) hθ.le ht_pos.le])
        have habs : |((divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht) -
            divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t₀) (hpos t₀ ht₀) :
              Lp ℝ 2 _) : ℝ → ℝ) x| ≤
            (M_mode / θ_hat ^ 2) * ‖r t - r t₀‖ := by
          rw [hsub, Pi.sub_apply, h1, h2, hdiff_eq, abs_mul, abs_div,
            abs_of_pos (mul_pos ht_pos ht0_pos)]
          exact (mul_le_mul (hmode_le x) hdiv (by positivity) hM_nn).trans_eq (by ring)
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hi_le
      refine hi_le.trans_eq ?_
      dsimp only [C_rad]
      simp only [mul_pow, div_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le)]
      ring
    exact le_of_sq_le_sq hsq (by positivity)
  · filter_upwards [coeFn_divRepLp hab hθ (intervalSineHilbertBasis hab k) (θ_n t) (hpos t ht),
      coeFn_intervalSineHilbertBasis hab k] with x h1 h2
    dsimp only [φ_k]
    rw [dite_eq_left ht, h1, h2]

/-- `L²(0, T; L²(a, b))` membership of `t ↦ divRepLp hab hθ (θ_nt t) (θ_n t)`. -/
lemma memLp_divRepLp_traj {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hcont : ContinuousOn θ_n (Icc 0 T))
    (hθt_mem : MemLp θ_nt 2 (volume.restrict (Ioo 0 T)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x) :
    MemLp (fun t ↦ if ht : t ∈ Icc 0 T then divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht) else 0)
      2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_lt a b
  have := isFiniteMeasure_Ioo_lt 0 T
  let τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    if ht : t ∈ Icc 0 T then divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht) else 0
  let B := intervalSineHilbertBasis hab
  have hmeas : AEStronglyMeasurable τ_nt (volume.restrict (Ioo 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_)
      (.of_forall fun t ↦ ((B.hasSum_repr (τ_nt t)).congr_fun fun k ↦ by
        rw [B.repr_apply_apply, real_inner_comm]).tendsto_sum_nat)
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ ?_
    refine AEStronglyMeasurable.smul_const ?_ (B k)
    obtain ⟨φ_k, hφ_cont, hφ_ae⟩ := continuousOn_mode_div_rep hab hθ hcont hpos k
    have hφ_am : AEStronglyMeasurable φ_k (volume.restrict (Ioo 0 T)) :=
      (hφ_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
    refine (hφ_am.inner hθt_mem.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_oo
    have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
    dsimp only [τ_nt, B]
    rw [dite_eq_left ht, inner_lp_eq_intervalIntegral_lt hab.le,
      inner_lp_eq_intervalIntegral_lt hab.le,
      intervalIntegral_eq_setIntegral_Ioo_lt hab.le,
      intervalIntegral_eq_setIntegral_Ioo_lt hab.le]
    refine integral_congr_ae ?_
    filter_upwards [hφ_ae t ht, coeFn_divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht),
      coeFn_intervalSineHilbertBasis hab k] with x hφx hτx hBx
    rw [hφx, hτx, hBx]; ring
  refine (hθt_mem.norm.const_mul (1 / θ_hat)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_oo
  have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
  rw [dite_eq_left ht]
  have hsq : ‖divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht)‖ ^ 2 ≤ ((1 / θ_hat) * ‖θ_nt t‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp (θ_nt t)).norm.integrable_sq.const_mul _) ?_
    filter_upwards [coeFn_divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hx, sq_abs, sq_abs, div_pow, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hp := hpos t ht (projIcc a b hab.le x)
    have hpow : θ_hat ^ 2 ≤ W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) ^ 2 :=
      pow_le_pow_left₀ hθ.le hp 2
    simpa only [one_div, inv_pow] using inv_anti₀ (pow_pos hθ 2) hpow
  exact le_of_sq_le_sq hsq (by positivity)

end Papers.arxiv_2303_12522

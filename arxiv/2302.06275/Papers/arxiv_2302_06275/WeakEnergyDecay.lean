module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.WeakSolution

import Papers.arxiv_2302_06275.DiscretizationIBP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mass Conservation and Energy Decay for Weak Solutions (`Theorem \ref{thmL1L2}`)

Continuum `L^2` energy functionals `e(t; w)` and `e(t; v)`, smooth-solution energy dissipation,
`L^1(\mathbb{R})` and `L^2(\mathbb{R})` convergence of the piecewise-constant random-walk
interpolants `w_1^{\varepsilon_k}`, total probability mass conservation
`\int_\mathbb{R} \tau(y) w(t, y)\,dy = 1`, and energy dissipation `e(t; w) \le e(0; w)` and
`e(t; v) \le e(0; v)` (`Theorem \ref{thmL1L2}`) for Section 4 of Jaywan Chung, Yong-Jung Kim,
and Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Energy functionals, equivalence, and smooth dissipation**:
  `energyW`, `energyW_def`, `energyV`, `energyV_def`, `energyW_eq_energyV`,
  `hasDerivAt_energyW_of_smooth_pde`, `exists_nondegenerate_smooth_energy_decay`.
- **`L^1` and `L^2` convergence of piecewise-constant interpolants**:
  `tendsto_interpW1_L1`, `tendsto_interpW1_L2`.
- **Mass conservation and energy dissipation (`Theorem \ref{thmL1L2}`)**:
  `integral_tau_mul_eq_one`, `energyW_le_init`, `energyV_le_init`, `thmL1L2_of_contDiff`,
  `exists_nondegenerate_thmL1L2`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 4, lines 562–627).
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Papers.arxiv_2302_06275

/-! ### Continuum Energy Functionals -/

section EnergyDefinitions

/-- Continuum `L^2` energy functional `e(t; w) = \frac{1}{2} \int_\mathbb{R} \tau(y) w(t, y)^2\,dy`
for `\eqref{eqnw}` (Section 4.3, line 564). -/
def energyW (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y, tauSojourn y * (w t y) ^ 2

/-- Definitional unfolding lemma for `energyW`. -/
theorem energyW_def (w : ℝ → ℝ → ℝ) (t : ℝ) :
    energyW w t = (1 / 2 : ℝ) * ∫ y, tauSojourn y * (w t y) ^ 2 := by
  unfold energyW; rfl

/-- Continuum `L^2` energy functional
`e(t; v) = \frac{1}{2} \int_\mathbb{R} v(t, x)^2 / \tau(x)\,dx` for `\eqref{eqnv}`
(Section 4.3, line 620). -/
def energyV (v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, gammaDiff x * (v t x) ^ 2

/-- Definitional unfolding lemma for `energyV`. -/
theorem energyV_def (v : ℝ → ℝ → ℝ) (t : ℝ) :
    energyV v t = (1 / 2 : ℝ) * ∫ x, gammaDiff x * (v t x) ^ 2 := by
  unfold energyV; rfl

/-- Exact equality `e(t; \tau w) = e(t; w)` linking the `v`- and `w`-energy functionals. -/
theorem energyW_eq_energyV (w : ℝ → ℝ → ℝ) (t : ℝ) :
    energyV (fun s x ↦ tauSojourn x * w s x) t = energyW w t := by
  rw [energyV_def, energyW_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1 : gammaDiff x * (tauSojourn x * w t x) ^ 2 =
      (gammaDiff x * tauSojourn x) * (tauSojourn x * (w t x) ^ 2) := by ring
  rw [h1, gammaDiff_mul_tauSojourn, one_mul]

/-- **Smooth-solution energy dissipation**: if `w` solves `\tau(y) w_t = \frac{1}{2} w_{yy}` on
`\mathbb{R} \setminus \{0\}` with spatial `C^1` regularity across `y = 0`, vanishing boundary
flux at `\pm \infty`, and locally dominated time derivative, then the continuum `L^2` energy
`e(t; w)` is differentiable at `t₀` with
`\frac{d}{dt} e(t₀; w) = \int \tau w w_t\,dy = -\frac{1}{2} \int w_y^2\,dy \le 0`. -/
theorem hasDerivAt_energyW_of_smooth_pde
    {w w_t w_y w_yy : ℝ → ℝ → ℝ} {t₀ r : ℝ} (hr : 0 < r)
    {bound : ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hw_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (fun y ↦ tauSojourn y * (w s y) ^ 2) volume)
    (hw_int : Integrable (fun y ↦ tauSojourn y * (w t₀ y) ^ 2) volume)
    (hwt_meas : AEStronglyMeasurable (fun y ↦ tauSojourn y * w t₀ y * w_t t₀ y) volume)
    (hwt_deriv : ∀ y, ∀ s ∈ Metric.ball t₀ r, HasDerivAt (fun τ ↦ w τ y) (w_t s y) s)
    (hwt_bound : ∀ y, ∀ s ∈ Metric.ball t₀ r, |tauSojourn y * w s y * w_t s y| ≤ bound y)
    (hwy_deriv : ∀ y, HasDerivAt (w t₀) (w_y t₀ y) y)
    (hwy_cont : Continuous (w_y t₀))
    (hwyy_deriv : ∀ y, y ≠ 0 → HasDerivAt (w_y t₀) (w_yy t₀ y) y)
    (hwyy_int : Integrable (fun y ↦ w t₀ y * w_yy t₀ y) volume)
    (hwy_sq_int : Integrable (fun y ↦ (w_y t₀ y) ^ 2) volume)
    (hvanish_top : Tendsto (fun y ↦ w t₀ y * w_y t₀ y) atTop (𝓝 0))
    (hvanish_bot : Tendsto (fun y ↦ w t₀ y * w_y t₀ y) atBot (𝓝 0))
    (hpde : ∀ y, y ≠ 0 → tauSojourn y * w_t t₀ y = (1 / 2 : ℝ) * w_yy t₀ y) :
    HasDerivAt (energyW w) (∫ y, tauSojourn y * w t₀ y * w_t t₀ y) t₀ ∧
    HasDerivAt (energyW w) (-(1 / 2 : ℝ) * ∫ y, (w_y t₀ y) ^ 2) t₀ ∧
    deriv (energyW w) t₀ ≤ 0 := by
  have henergy_eq : energyW w = fun s ↦ ∫ y, (1 / 2 : ℝ) * (tauSojourn y * (w s y) ^ 2) :=
    funext fun s ↦ by rw [energyW_def, ← integral_const_mul]
  have hderiv1 : HasDerivAt (energyW w) (∫ y, tauSojourn y * w t₀ y * w_t t₀ y) t₀ := by
    rw [henergy_eq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun s y ↦ tauSojourn y * w s y * w_t s y) (Metric.ball_mem_nhds t₀ hr)
      (hw_meas.mono fun s hs ↦ hs.const_mul _) (hw_int.const_mul _) hwt_meas
      (Eventually.of_forall fun y s hs ↦ by rw [Real.norm_eq_abs]; exact hwt_bound y s hs)
      hbound_int (Eventually.of_forall fun y s hs ↦ ?_)).2
    exact ((((hwt_deriv y s hs).pow 2).const_mul (tauSojourn y)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have h_pde_eq :
      (∫ y, tauSojourn y * w t₀ y * w_t t₀ y) = (1 / 2 : ℝ) * ∫ y, w t₀ y * w_yy t₀ y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show volume {y : ℝ | ¬ y ≠ 0} = 0 by simp)] with y hy
    calc tauSojourn y * w t₀ y * w_t t₀ y = w t₀ y * (tauSojourn y * w_t t₀ y) := by ring
      _ = w t₀ y * ((1 / 2 : ℝ) * w_yy t₀ y) := by rw [hpde y hy]
      _ = (1 / 2 : ℝ) * (w t₀ y * w_yy t₀ y) := by ring
  have hf_cont : Continuous (fun y ↦ w t₀ y * w_y t₀ y) :=
    (continuous_iff_continuousAt.mpr fun y ↦ (hwy_deriv y).continuousAt).mul hwy_cont
  have hf_deriv : ∀ y ≠ 0, HasDerivAt (fun z ↦ w t₀ z * w_y t₀ z)
      ((w_y t₀ y) ^ 2 + w t₀ y * w_yy t₀ y) y := fun y hy ↦
    ((hwy_deriv y).mul (hwyy_deriv y hy)).congr_deriv (by ring)
  have hf'_int : Integrable (fun y ↦ (w_y t₀ y) ^ 2 + w t₀ y * w_yy t₀ y) volume :=
    hwy_sq_int.add hwyy_int
  have h_Ioi := integral_Ioi_of_hasDerivAt_of_tendsto hf_cont.continuousWithinAt
    (fun y hy ↦ hf_deriv y (ne_of_gt hy)) hf'_int.integrableOn hvanish_top
  have h_Iic := integral_Iic_of_hasDerivAt_of_tendsto hf_cont.continuousWithinAt
    (fun y hy ↦ hf_deriv y (ne_of_lt hy)) hf'_int.integrableOn hvanish_bot
  have h_sum : (∫ y, (w_y t₀ y) ^ 2) + ∫ y, w t₀ y * w_yy t₀ y = 0 := by
    rw [← integral_add hwy_sq_int hwyy_int,
      ← intervalIntegral.integral_Iic_add_Ioi hf'_int.integrableOn hf'_int.integrableOn,
      h_Iic, h_Ioi]; ring
  have h_eq : (∫ y, tauSojourn y * w t₀ y * w_t t₀ y) = -(1 / 2 : ℝ) * ∫ y, (w_y t₀ y) ^ 2 := by
    rw [h_pde_eq]; linarith
  have hderiv2 : HasDerivAt (energyW w) (-(1 / 2 : ℝ) * ∫ y, (w_y t₀ y) ^ 2) t₀ := h_eq ▸ hderiv1
  exact ⟨hderiv1, hderiv2, by
    rw [hderiv2.deriv]; linarith [integral_nonneg (μ := volume) fun y ↦ sq_nonneg (w_y t₀ y)]⟩

/-- **Nontrivial space-time witness for smooth energy dissipation**: the closed-form self-similar
Gaussian solution `w(t, y) = t^{-1/2} \exp(-\tau(y) y^2 / (2 t))` of `\tau w_t = \frac{1}{2} w_{yy}`
satisfies every hypothesis of `hasDerivAt_energyW_of_smooth_pde` at `t = 1` with positive value,
positive energy, and strictly negative energy derivative. -/
theorem exists_nondegenerate_smooth_energy_decay :
    ∃ w : ℝ → ℝ → ℝ,
      0 < w 1 0 ∧ 0 < energyW w 1 ∧
      HasDerivAt (energyW w) (-(1 / 2 : ℝ) * ∫ y, (deriv (w 1) y) ^ 2) 1 ∧
      deriv (energyW w) 1 < 0 := by
  let w : ℝ → ℝ → ℝ := fun t y ↦
    (1 / Real.sqrt t) * Real.exp (-(tauSojourn y * y ^ 2) / (2 * t))
  let w_t : ℝ → ℝ → ℝ := fun t y ↦
    w t y * (tauSojourn y * y ^ 2 / (2 * t ^ 2) - 1 / (2 * t))
  let w_y : ℝ → ℝ → ℝ := fun t y ↦ w t y * (-(tauSojourn y * y) / t)
  let w_yy : ℝ → ℝ → ℝ := fun t y ↦
    w t y * ((tauSojourn y) ^ 2 * y ^ 2 / t ^ 2 - tauSojourn y / t)
  let bound : ℝ → ℝ := fun y ↦ 96 * Real.exp (-(1 / 3 : ℝ) * y ^ 2)
  have hw1 : ∀ y, w 1 y = Real.exp (-(tauSojourn y * y ^ 2) / 2) := fun y ↦ by simp [w]
  have hw_meas_t : ∀ t, Measurable (w t) := fun t ↦
    measurable_const.mul (Real.continuous_exp.measurable.comp
      (((measurable_tauSojourn.mul (measurable_id.pow_const 2)).neg).div_const _))
  have hwy_deriv_c : ∀ c y : ℝ, HasDerivAt (fun z ↦ Real.exp (-(c * z ^ 2) / 2))
      (Real.exp (-(c * y ^ 2) / 2) * (-(c * y))) y := fun c y ↦
    ((((hasDerivAt_pow 2 y).const_mul c).neg).div_const 2).exp.congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hwy_deriv : ∀ y, HasDerivAt (w 1) (w_y 1 y) y := by
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ((hwy_deriv_c 1 y).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hy)
        fun z hz ↦ by rw [hw1, tauSojourn_of_neg hz])).congr_deriv
        (by simp [w_y, hw1, tauSojourn_of_neg hy])
    · have hL : HasDerivWithinAt (w 1) 0 (Iic 0) 0 :=
        ((hwy_deriv_c 1 0).congr_deriv (by ring)).hasDerivWithinAt.congr (fun z hz ↦ by
          rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
          · simp [hw1]
          · rw [hw1, tauSojourn_of_neg hlt]) (by simp [hw1])
      have hR : HasDerivWithinAt (w 1) 0 (Ici 0) 0 :=
        ((hwy_deriv_c 2 0).congr_deriv (by ring)).hasDerivWithinAt.congr
          (fun z hz ↦ by rw [hw1, tauSojourn_of_nonneg (mem_Ici.mp hz)]) (by simp [hw1])
      exact (hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hL.union hR)).congr_deriv
        (by simp [w_y])
    · exact ((hwy_deriv_c 2 y).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hy)
        fun z hz ↦ by rw [hw1, tauSojourn_of_pos hz])).congr_deriv
        (by simp [w_y, hw1, tauSojourn_of_pos hy])
  have hwy_cont : Continuous (w_y 1) := by
    have hcont_c : ∀ c : ℝ, Continuous (fun z : ℝ ↦ Real.exp (-(c * z ^ 2) / 2) * (-(c * z))) :=
      fun c ↦ (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_pow 2)).neg).div_const 2)).mul
        (continuous_const.mul continuous_id).neg
    have hL : ContinuousOn (w_y 1) (Iic 0) := (hcont_c 1).continuousOn.congr fun z hz ↦ by
      rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
      · simp [w_y]
      · simp [w_y, hw1, tauSojourn_of_neg hlt]
    have hR : ContinuousOn (w_y 1) (Ici 0) := (hcont_c 2).continuousOn.congr fun z hz ↦ by
      simp [w_y, hw1, tauSojourn_of_nonneg (mem_Ici.mp hz)]
    exact continuousOn_univ.mp
      (by rw [← Iic_union_Ici]; exact hL.union_of_isClosed hR isClosed_Iic isClosed_Ici)
  have hwyy_deriv : ∀ y, y ≠ 0 → HasDerivAt (w_y 1) (w_yy 1 y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact (((hwy_deriv_c 1 y).mul ((hasDerivAt_id y).const_mul 1).neg).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun z hz ↦ by
          simp [w_y, hw1, tauSojourn_of_neg hz])).congr_deriv
        (by simp only [w_yy, hw1, tauSojourn_of_neg hlt, Pi.neg_apply, id_eq]; ring)
    · exact (((hwy_deriv_c 2 y).mul ((hasDerivAt_id y).const_mul 2).neg).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun z hz ↦ by
          simp [w_y, hw1, tauSojourn_of_pos hz])).congr_deriv
        (by simp only [w_yy, hw1, tauSojourn_of_pos hgt, Pi.neg_apply, id_eq]; ring)
  have hwt_deriv : ∀ y, ∀ s ∈ Metric.ball (1 : ℝ) (1 / 2),
      HasDerivAt (fun τ ↦ w τ y) (w_t s y) s := by
    intro y s hs
    have hs_pos : 0 < s := by
      have h := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hs); linarith
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have h1 := (hasDerivAt_const s (1 : ℝ)).div (Real.hasDerivAt_sqrt hs_pos.ne') hsq_pos.ne'
    have h2 := ((hasDerivAt_const s (-(tauSojourn y * y ^ 2))).div
      ((hasDerivAt_id s).const_mul 2) (by simp [hs_pos.ne'])).exp
    refine (h1.mul h2).congr_deriv ?_
    dsimp [w_t, w]; have hsq := Real.sq_sqrt hs_pos.le
    field_simp [hsq_pos.ne', hs_pos.ne']; nlinarith [hsq]
  have hwt_bound : ∀ y, ∀ s ∈ Metric.ball (1 : ℝ) (1 / 2),
      |tauSojourn y * w s y * w_t s y| ≤ bound y := by
    intro y s hs
    have hdist := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hs)
    have hs1 : (1 / 2 : ℝ) < s := by linarith
    have hs2 : s < 3 / 2 := by linarith
    have hinv_le : 1 / Real.sqrt s ≤ 2 := by
      have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith)
      rw [div_le_iff₀ (by linarith)]; linarith
    have hexp_le : Real.exp (-(tauSojourn y * y ^ 2) / (2 * s)) ≤
        Real.exp (-(1 / 3 : ℝ) * y ^ 2) := Real.exp_le_exp.mpr
      (by rw [div_le_iff₀ (by linarith)]; nlinarith [one_le_tauSojourn y, sq_nonneg y])
    have hwsq_le : (w s y) ^ 2 ≤ 4 * Real.exp (-(2 / 3 : ℝ) * y ^ 2) :=
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by positivity)) 2).trans_eq
        (by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 1
          · norm_num
          · congr 1; push_cast; ring)
    have hfac_le : |tauSojourn y * y ^ 2 / (2 * s ^ 2) - 1 / (2 * s)| ≤
        12 * Real.exp ((1 / 3 : ℝ) * y ^ 2) := by
      have h1 : |tauSojourn y * y ^ 2 / (2 * s ^ 2)| ≤ 4 * y ^ 2 := by
        rw [abs_of_nonneg (by have := tauSojourn_pos y; positivity), div_le_iff₀ (by positivity)]
        have hs2' : (1 / 2 : ℝ) ≤ 2 * s ^ 2 := by nlinarith
        nlinarith [tauSojourn_le_two y, sq_nonneg y]
      have h2 : |1 / (2 * s)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith
      exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans
        (by nlinarith [Real.add_one_le_exp ((1 / 3 : ℝ) * y ^ 2), sq_nonneg y])
    have hrew : |tauSojourn y * w s y * w_t s y| =
        tauSojourn y * (w s y) ^ 2 * |tauSojourn y * y ^ 2 / (2 * s ^ 2) - 1 / (2 * s)| := by
      have hτp := tauSojourn_pos y; dsimp [w_t]
      rw [show tauSojourn y * w s y * (w s y * (tauSojourn y * y ^ 2 / (2 * s ^ 2) - 1 / (2 * s))) =
        (tauSojourn y * (w s y) ^ 2) * (tauSojourn y * y ^ 2 / (2 * s ^ 2) - 1 / (2 * s)) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    rw [hrew]
    refine (mul_le_mul (mul_le_mul (tauSojourn_le_two y) hwsq_le (sq_nonneg _) (by positivity))
      hfac_le (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp [bound]
    rw [show (2 : ℝ) * (4 * Real.exp (-(2 / 3 : ℝ) * y ^ 2)) *
        (12 * Real.exp ((1 / 3 : ℝ) * y ^ 2)) =
      96 * (Real.exp (-(2 / 3 : ℝ) * y ^ 2) * Real.exp ((1 / 3 : ℝ) * y ^ 2)) by ring,
      ← Real.exp_add]; congr 2; ring
  have hw1_sq_le : ∀ y, (w 1 y) ^ 2 ≤ Real.exp (-y ^ 2) := fun y ↦ by
    rw [hw1, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by have := one_le_tauSojourn y; norm_num; nlinarith [sq_nonneg y])
  have hexp_poly : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y : ℝ,
      (w 1 y) ^ 2 * (a * y ^ 2 + b) ≤ (2 * a + b) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
    fun a b ha hb y ↦
      (mul_le_mul (hw1_sq_le y)
        (by nlinarith [Real.add_one_le_exp ((1 / 2 : ℝ) * y ^ 2), sq_nonneg y] :
          a * y ^ 2 + b ≤ (2 * a + b) * Real.exp ((1 / 2 : ℝ) * y ^ 2))
        (by positivity) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 96
  have hw_int : Integrable (fun y ↦ tauSojourn y * (w 1 y) ^ 2) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul 2).mono'
      (measurable_tauSojourn.mul ((hw_meas_t 1).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (tauSojourn_pos y).le (sq_nonneg _))]
        simpa using mul_le_mul (tauSojourn_le_two y) (hw1_sq_le y) (sq_nonneg _) (by positivity))
  have hwyy_int : Integrable (fun y ↦ w 1 y * w_yy 1 y) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 10).mono'
      ((hw_meas_t 1).mul ((hw_meas_t 1).mul ((((measurable_tauSojourn.pow_const 2).mul
        (measurable_id.pow_const 2)).div_const _).sub
        (measurable_tauSojourn.div_const _)))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        have hτsq : (tauSojourn y) ^ 2 ≤ 4 := by nlinarith [tauSojourn_pos y, tauSojourn_le_two y]
        rw [show |w 1 y * w_yy 1 y| = (w 1 y) ^ 2 * |(tauSojourn y) ^ 2 * y ^ 2 - tauSojourn y| by
          dsimp [w_yy]
          rw [show w 1 y * (w 1 y * ((tauSojourn y) ^ 2 * y ^ 2 / 1 ^ 2 - tauSojourn y / 1)) =
            (w 1 y) ^ 2 * ((tauSojourn y) ^ 2 * y ^ 2 - tauSojourn y) by ring,
            abs_mul, abs_of_nonneg (sq_nonneg _)]]
        have h1 : |(tauSojourn y) ^ 2 * y ^ 2 - tauSojourn y| ≤ 4 * y ^ 2 + 2 :=
          (abs_sub _ _).trans (add_le_add
            (by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg y])
            (by rw [abs_of_pos (tauSojourn_pos y)]; exact tauSojourn_le_two y))
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans
          (by simpa [show (2 : ℝ) * 4 + 2 =
            10 by norm_num] using hexp_poly 4 2 (by norm_num) (by norm_num) y))
  have hwy_sq_int : Integrable (fun y ↦ (w_y 1 y) ^ 2) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 8).mono'
      (hwy_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), show (w_y 1 y) ^ 2 =
          (w 1 y) ^ 2 * ((tauSojourn y) ^ 2 * y ^ 2) by dsimp [w_y]; ring]
        have hτsq : (tauSojourn y) ^ 2 ≤ 4 := by nlinarith [tauSojourn_pos y, tauSojourn_le_two y]
        exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y] :
            (tauSojourn y) ^ 2 * y ^ 2 ≤ 4 * y ^ 2 + 0) (sq_nonneg _)).trans
          (by simpa [show (2 : ℝ) * 4 + 0 =
            8 by norm_num] using hexp_poly 4 0 (by norm_num) le_rfl y))
  have hvanish : ∀ (l : Filter ℝ), Tendsto (fun y : ℝ ↦ -(1 / 2 : ℝ) * y ^ 2) l atBot →
      Tendsto (fun y ↦ w 1 y * w_y 1 y) l (𝓝 0) := fun l hl ↦
    squeeze_zero_norm (a := fun y ↦ 6 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) (fun y ↦ by
      rw [Real.norm_eq_abs, show |w 1 y * w_y 1 y| = (w 1 y) ^ 2 * (tauSojourn y * |y|) by
        dsimp [w_y]
        rw [show w 1 y * (w 1 y * (-(tauSojourn y * y) / 1)) =
          -((w 1 y) ^ 2 * (tauSojourn y * y)) by ring, abs_neg, abs_mul,
          abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (tauSojourn_pos y)]]
      have hsq : |y| ≤ y ^ 2 + 1 := by
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg (y - 1)]
        · rw [abs_of_neg hy]; nlinarith [sq_nonneg (y + 1)]
      exact (mul_le_mul_of_nonneg_left
          (by nlinarith [tauSojourn_le_two y, abs_nonneg y] : tauSojourn y * |y| ≤ 2 * y ^ 2 + 2)
          (sq_nonneg _)).trans
        (by simpa [show (2 : ℝ) * 2 + 2 =
          6 by norm_num] using hexp_poly 2 2 (by norm_num) (by norm_num) y))
      (by simpa using (Real.tendsto_exp_atBot.comp hl).const_mul 6)
  have hmain := hasDerivAt_energyW_of_smooth_pde (w := w) (w_t := w_t) (w_y := w_y) (w_yy := w_yy)
    (t₀ := 1) (r := 1 / 2) (by norm_num) hbound_int
    (Eventually.of_forall fun s ↦
      (measurable_tauSojourn.mul ((hw_meas_t s).pow_const 2)).aestronglyMeasurable)
    hw_int
    ((measurable_tauSojourn.mul (hw_meas_t 1)).mul ((hw_meas_t 1).mul
      ((((measurable_tauSojourn.mul (measurable_id.pow_const 2)).div_const _).sub
        measurable_const)))).aestronglyMeasurable
    hwt_deriv hwt_bound hwy_deriv hwy_cont hwyy_deriv hwyy_int hwy_sq_int
    (hvanish atTop (Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_pow_atTop (by norm_num))))
    (hvanish atBot (Tendsto.const_mul_atTop_of_neg (by norm_num)
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_abs_atBot_atTop).congr
        fun x ↦ sq_abs x)))
    (fun y _ ↦ by dsimp [w_t, w_yy]; ring)
  have henergy_pos : 0 < energyW w 1 := by
    rw [energyW_def]
    have hset := setIntegral_le_integral (s := Ioc (0 : ℝ) 1) hw_int
      (Eventually.of_forall fun y ↦ mul_nonneg (tauSojourn_pos y).le (sq_nonneg _))
    have hmono : ∫ _ in Ioc (0 : ℝ) 1, (2 * Real.exp (-2) : ℝ) ≤
        ∫ y in Ioc (0 : ℝ) 1, tauSojourn y * (w 1 y) ^ 2 :=
      setIntegral_mono_on (integrableOn_const (by simp)) hw_int.integrableOn
        measurableSet_Ioc fun y hy ↦ by
          rw [tauSojourn_of_pos hy.1, hw1, tauSojourn_of_pos hy.1, ← Real.exp_nat_mul]
          gcongr; norm_num; nlinarith [hy.1, hy.2]
    have hc : ∫ _ in Ioc (0 : ℝ) 1, (2 * Real.exp (-2) : ℝ) = 2 * Real.exp (-2) := by simp
    have hpos : (0 : ℝ) < 2 * Real.exp (-2) := by positivity
    linarith
  have hdir_pos : 0 < ∫ y, (w_y 1 y) ^ 2 := by
    have hset := setIntegral_le_integral (s := Ioc (1 : ℝ) 2) hwy_sq_int
      (Eventually.of_forall fun y ↦ sq_nonneg _)
    have hmono : ∫ _ in Ioc (1 : ℝ) 2, (4 * Real.exp (-8) : ℝ) ≤
        ∫ y in Ioc (1 : ℝ) 2, (w_y 1 y) ^ 2 :=
      setIntegral_mono_on (integrableOn_const (by simp)) hwy_sq_int.integrableOn
        measurableSet_Ioc fun y hy ↦ by
          have hrew : (w_y 1 y) ^ 2 = 4 * y ^ 2 * Real.exp (-2 * y ^ 2) := by
            dsimp [w_y]; rw [hw1, tauSojourn_of_pos (by linarith [hy.1]),
              show -(2 * y ^ 2) / 2 = -y ^ 2 by ring,
              show (Real.exp (-y ^ 2) * (-(2 * y) / 1)) ^ 2 =
                4 * y ^ 2 * (Real.exp (-y ^ 2)) ^ 2 by ring, ← Real.exp_nat_mul]
            congr 2; norm_num
          rw [hrew]
          exact mul_le_mul (by nlinarith [hy.1]) (Real.exp_le_exp.mpr (by nlinarith [hy.1, hy.2]))
            (Real.exp_pos _).le (by positivity)
    have hc : ∫ _ in Ioc (1 : ℝ) 2, (4 * Real.exp (-8) : ℝ) = 4 * Real.exp (-8) := by
      simp; norm_num
    have hpos : (0 : ℝ) < 4 * Real.exp (-8) := by positivity
    linarith
  exact ⟨w, by simp [hw1], henergy_pos,
    by simpa [funext fun y ↦ (hwy_deriv y).deriv] using hmain.2.1,
    by rw [hmain.2.1.deriv]; linarith⟩

end EnergyDefinitions

/-! ### Discrete-to-Continuum Mass, Energy, and Spatial Tail Bounds -/

section DiscreteContinuumBounds

private lemma measurable_interpW1_slice (w₀ : ℝ → ℝ) (ε t : ℝ) :
    Measurable (fun y : ℝ ↦ interpW1 w₀ ε t y) := by
  rw [show (fun y : ℝ ↦ interpW1 w₀ ε t y) =
      fun y ↦ discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y) from
    funext fun y ↦ interpW1_def w₀ ε t y]
  have hgy : Measurable (gridIndexY ε) := by
    rw [show gridIndexY ε = fun y ↦ if y < 0 then ⌊y / (2 * ε)⌋ else ⌊y / ε⌋ from
      funext (gridIndexY_def ε)]
    exact Measurable.ite measurableSet_Iio
      ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const _))
      ((Int.measurable_floor (R := ℝ)).comp (measurable_id.div_const _))
  exact (measurable_of_countable (fun j : ℤ ↦ discreteW w₀ ε (gridIndexT ε t) j)).comp hgy

private lemma intervalIntegral_tau_mul_const_cell {ε : ℝ} (hε : 0 < ε) (j : ℤ) (c : ℝ) :
    ∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * c = 2 * ε * c := by
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  by_cases hj : j < 0
  · rw [intervalIntegral.integral_congr_Ioo_of_le hle (g := fun _ ↦ c) fun y hy ↦ by
        rw [tauSojourn_of_neg (hy.2.trans_le (by
          simpa [gridY_zero] using (strictMono_gridY hε).monotone (by omega : j + 1 ≤ 0))),
          one_mul],
      intervalIntegral.integral_const, smul_eq_mul, gridY_succ_sub,
      ite_eq_left_iff.mpr (by omega)]
  · rw [intervalIntegral.integral_congr_Ioo_of_le hle (g := fun _ ↦ 2 * c) fun y hy ↦ by
        rw [tauSojourn_of_pos ((gridY_nonneg_of_nonneg hε.le (Int.not_lt.mp hj)).trans_lt hy.1)],
      intervalIntegral.integral_const, smul_eq_mul, gridY_succ_sub,
      ite_eq_right_iff.mpr (by omega)]; ring

private lemma intervalIntegral_tau_mul_comp_interpW1_cell (f : ℝ → ℝ) (w₀ : ℝ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) (j : ℤ) :
    ∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * f (interpW1 w₀ ε t y) =
      2 * ε * f (discreteW w₀ ε (gridIndexT ε t) j) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le (gridY_lt_succ hε j).le
      (g := fun y ↦ tauSojourn y * f (discreteW w₀ ε (gridIndexT ε t) j)) fun y hy ↦ by
        rw [interpW1_def, (gridIndexY_eq_iff hε j).mpr ⟨hy.1.le, hy.2⟩],
    intervalIntegral_tau_mul_const_cell hε]

private lemma hasCompactSupport_interpW1_slice {w₀ : ℝ → ℝ} (hw₀ : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasCompactSupport (fun y : ℝ ↦ interpW1 w₀ ε t y) := by
  have hfin := finite_support_discreteW hw₀ hε (gridIndexT ε t)
  let S := hfin.toFinset
  by_cases hne : S.Nonempty
  · let R : ℝ := S.sup' hne (fun j ↦ max |gridY ε j| |gridY ε (j + 1)| + 1)
    have hR_pos : ∀ j ∈ S, max |gridY ε j| |gridY ε (j + 1)| + 1 ≤ R :=
      fun j hj ↦ Finset.le_sup' (fun k ↦ max |gridY ε k| |gridY ε (k + 1)| + 1) hj
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun y hy ↦ ?_
    have hyR : R ≤ |y| := abs_le_of_notMem_Icc hy
    rw [interpW1_def]; by_contra h0
    have hcell := gridCellY_step hε y
    have hy_abs : |y| ≤ max |gridY ε (gridIndexY ε y)| |gridY ε (gridIndexY ε y + 1)| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (gridY ε (gridIndexY ε y)),
          le_max_left |gridY ε (gridIndexY ε y)| |gridY ε (gridIndexY ε y + 1)|, hcell.1],
        by linarith [le_abs_self (gridY ε (gridIndexY ε y + 1)),
          le_max_right |gridY ε (gridIndexY ε y)| |gridY ε (gridIndexY ε y + 1)|, hcell.2]⟩
    linarith [hR_pos (gridIndexY ε y) (hfin.mem_toFinset.mpr h0)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun y _ ↦ ?_
    rw [interpW1_def]; by_contra h0
    have hmem : gridIndexY ε y ∈ S := hfin.mem_toFinset.mpr h0
    rw [hne] at hmem; exact Finset.notMem_empty _ hmem

private lemma integrable_tau_mul_interpW1 {w₀ : ℝ → ℝ} (hw₀ : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Integrable (fun y : ℝ ↦ tauSojourn y * interpW1 w₀ ε t y) := by
  obtain ⟨B, hB⟩ :=
    ((hasCompactSupport_interpW1_slice hw₀ hε t).mul_left).isBounded.subset_closedBall 0
  let R := max B 1 + 1
  let S := (finite_support_discreteW hw₀ hε (gridIndexT ε t)).toFinset
  let M : ℝ≥0 := S.sup (fun j ↦ ‖discreteW w₀ ε (gridIndexT ε t) j‖₊)
  refine integrable_of_bdd_box (R := R) (M := 2 * (M : ℝ))
    (measurable_tauSojourn.mul (measurable_interpW1_slice w₀ ε t)).aestronglyMeasurable
    (fun y ↦ ?_) (fun y hyR ↦ image_eq_zero_of_notMem_tsupport
      (f := fun z : ℝ ↦ tauSojourn z * interpW1 w₀ ε t z) fun hmem ↦ by
        have hdist := Metric.mem_closedBall.mp (hB hmem); rw [Real.dist_eq, sub_zero] at hdist
        dsimp [R] at hyR; linarith [le_max_left B 1])
  rw [abs_mul, abs_of_pos (tauSojourn_pos y), interpW1_def]
  by_cases h0 : discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y) = 0
  · rw [h0, abs_zero, mul_zero]; exact mul_nonneg (by norm_num) (NNReal.coe_nonneg M)
  · exact mul_le_mul (tauSojourn_le_two y)
      (Finset.le_sup (f := fun k ↦ ‖discreteW w₀ ε (gridIndexT ε t) k‖₊)
        ((finite_support_discreteW hw₀ hε (gridIndexT ε t)).mem_toFinset.mpr h0))
      (abs_nonneg _) (by positivity)

private lemma integral_tau_mul_interpW1_eq {w₀ : ℝ → ℝ} (hw₀_int : Integrable w₀)
    (hw₀_supp : HasCompactSupport w₀) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ y, tauSojourn y * interpW1 w₀ ε t y = ∫ y, tauSojourn y * w₀ y := by
  rw [← (hasSum_integral_gridY (integrable_tau_mul_interpW1 hw₀_supp hε t) hε).tsum_eq]
  have hcell : ∀ j, ∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * interpW1 w₀ ε t y =
      2 * ε * discreteW w₀ ε (gridIndexT ε t) j :=
    fun j ↦ intervalIntegral_tau_mul_comp_interpW1_cell id w₀ hε t j
  simp_rw [hcell, tsum_mul_left]
  exact two_mul_eps_mul_tsum_discreteW_eq hw₀_int hε (gridIndexT ε t)

private lemma summable_of_finite_support_fun {f : ℤ → ℝ}
    (hf : (Function.support f).Finite) : Summable f :=
  ⟨∑ j ∈ hf.toFinset, f j, hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    by_contra hne; exact hj (hf.mem_toFinset.mpr hne)⟩

private lemma two_mul_eps_mul_tsum_abs_discreteW_zero_le {w₀ : ℝ → ℝ} (hw₀_int : Integrable w₀)
    (hw₀_supp : HasCompactSupport w₀) {ε : ℝ} (hε : 0 < ε) :
    2 * ε * ∑' j : ℤ, |discreteW w₀ ε 0 j| ≤ ∫ y, tauSojourn y * |w₀ y| := by
  have hτw_abs : Integrable (fun y : ℝ ↦ tauSojourn y * |w₀ y|) :=
    hw₀_int.abs.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (tauSojourn_pos y).le]; exact tauSojourn_le_two y)
  have hs0 : Summable (fun j : ℤ ↦ |discreteW w₀ ε 0 j|) :=
    summable_of_finite_support_fun ((finite_support_discreteW hw₀_supp hε 0).subset
      fun j hj ↦ by simpa only [Function.mem_support, ne_eq, abs_eq_zero] using hj)
  rw [← tsum_mul_left]
  refine ((hs0.mul_left (2 * ε)).tsum_le_tsum (fun j ↦ ?_)
    (hasSum_integral_gridY hτw_abs hε).summable).trans_eq (hasSum_integral_gridY hτw_abs hε).tsum_eq
  rw [discreteW_zero, discreteInitW_def, abs_mul, abs_inv, abs_of_pos (gridY_succ_sub_pos hε j)]
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  have hint_le : |∫ y in gridY ε j..gridY ε (j + 1), w₀ y| ≤
      ∫ y in gridY ε j..gridY ε (j + 1), |w₀ y| := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    exact abs_integral_le_integral_abs
  by_cases hj : j < 0
  · rw [gridY_succ_sub, ite_eq_left_iff.mpr (by omega), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hint_le.trans (intervalIntegral.integral_mono_on hle hw₀_int.abs.intervalIntegrable
      hτw_abs.intervalIntegrable fun y _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (one_le_tauSojourn y) (abs_nonneg (w₀ y)))
  · rw [gridY_succ_sub, ite_eq_right_iff.mpr (by omega),
      show 2 * ε * (ε⁻¹ * |∫ y in gridY ε j..gridY ε (j + 1), w₀ y|) =
        2 * |∫ y in gridY ε j..gridY ε (j + 1), w₀ y| by
          rw [mul_assoc, ← mul_assoc ε, mul_inv_cancel₀ hε.ne', one_mul]]
    refine (mul_le_mul_of_nonneg_left hint_le (by norm_num)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle (hw₀_int.abs.const_mul 2).intervalIntegrable
      hτw_abs.intervalIntegrable fun y hy ↦ ?_
    rw [tauSojourn_of_nonneg ((gridY_nonneg_of_nonneg hε.le (Int.not_lt.mp hj)).trans hy.1)]

private lemma integral_tau_mul_abs_interpW1_le {w₀ : ℝ → ℝ} (hw₀_int : Integrable w₀)
    (hw₀_supp : HasCompactSupport w₀) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ y, tauSojourn y * |interpW1 w₀ ε t y| ≤ ∫ y, tauSojourn y * |w₀ y| := by
  have hfull_abs : Integrable (fun y : ℝ ↦ tauSojourn y * |interpW1 w₀ ε t y|) :=
    (integrable_tau_mul_interpW1 hw₀_supp hε t).abs.congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [abs_mul, abs_of_pos (tauSojourn_pos y)])
  rw [← (hasSum_integral_gridY hfull_abs hε).tsum_eq]
  simp_rw [intervalIntegral_tau_mul_comp_interpW1_cell abs w₀ hε t, tsum_mul_left]
  have hs0 : Summable (fun j : ℤ ↦ |discreteW w₀ ε 0 j|) :=
    summable_of_finite_support_fun ((finite_support_discreteW hw₀_supp hε 0).subset
      fun j hj ↦ by simpa only [Function.mem_support, ne_eq, abs_eq_zero] using hj)
  exact (mul_le_mul_of_nonneg_left
    (tsum_abs_discreteW_le (summable_abs_iff.mp hs0) (gridIndexT ε t)) (by positivity)).trans
    (two_mul_eps_mul_tsum_abs_discreteW_zero_le hw₀_int hw₀_supp hε)

private lemma energyW_interpW1_le_init {w₀ : ℝ → ℝ}
    (hw₀_supp : HasCompactSupport w₀) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    energyW (interpW1 w₀ ε) t ≤ energyW (interpW1 w₀ ε) 0 := by
  have hint_sq : ∀ s : ℝ, Integrable (fun y : ℝ ↦ tauSojourn y * (interpW1 w₀ ε s y) ^ 2) := by
    intro s
    let S := (finite_support_discreteW hw₀_supp hε (gridIndexT ε s)).toFinset
    let M : ℝ≥0 := S.sup (fun j ↦ ‖discreteW w₀ ε (gridIndexT ε s) j‖₊)
    refine ((integrable_tau_mul_interpW1 hw₀_supp hε s).bdd_mul (c := (M : ℝ))
      (measurable_interpW1_slice w₀ ε s).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)).congr (ae_of_all _ fun y ↦ by dsimp only; ring)
    rw [Real.norm_eq_abs, interpW1_def]
    by_cases h0 : discreteW w₀ ε (gridIndexT ε s) (gridIndexY ε y) = 0
    · rw [h0, abs_zero]; exact NNReal.coe_nonneg M
    · exact Finset.le_sup (f := fun j ↦ ‖discreteW w₀ ε (gridIndexT ε s) j‖₊)
        ((finite_support_discreteW hw₀_supp hε (gridIndexT ε s)).mem_toFinset.mpr h0)
  have hformula : ∀ s : ℝ,
      energyW (interpW1 w₀ ε) s = ε * ∑' j : ℤ, (discreteW w₀ ε (gridIndexT ε s) j) ^ 2 := by
    intro s
    rw [energyW_def, ← (hasSum_integral_gridY (hint_sq s) hε).tsum_eq]
    simp_rw [intervalIntegral_tau_mul_comp_interpW1_cell (· ^ 2) w₀ hε s, tsum_mul_left]; ring
  rw [hformula t, hformula 0, show gridIndexT ε 0 = 0 by rw [gridIndexT_def]; simp]
  exact mul_le_mul_of_nonneg_left
    (tsum_sq_discreteW_le (summable_sq_discreteW_of_hasCompactSupport hw₀_supp hε 0)
      (gridIndexT ε t)) hε.le

private lemma interpW1_tail_bound {w₀ : ℝ → ℝ} (hw₀_int : Integrable w₀)
    (hw₀_supp : HasCompactSupport w₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ M_tail : ℝ, 0 ≤ M_tail ∧ ∀ {ε R : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ R →
      ∫ y in {y : ℝ | R + 2 ≤ |y|}, tauSojourn y * |interpW1 w₀ ε t y| ≤ M_tail / R ^ 2 := by
  obtain ⟨B₀, hB₀⟩ := hw₀_supp.isBounded.subset_closedBall 0
  let B := max B₀ 1 + 3
  let I₁ := ∫ y, tauSojourn y * |w₀ y|
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun y ↦ mul_nonneg (tauSojourn_pos y).le (abs_nonneg _)
  refine ⟨B ^ 2 * I₁ + t * I₁, by positivity, fun {ε R} hε hε1 hR1 ↦ ?_⟩
  let ℓ := gridIndexT ε t
  have h_init_vanish : ∀ j : ℤ, B ≤ |gridY ε j| → discreteW w₀ ε 0 j = 0 := by
    intro j hjB
    rw [discreteW_zero, discreteInitW_def, intervalIntegral.integral_congr fun y hy ↦ ?_,
      intervalIntegral.integral_zero, mul_zero]
    rw [uIcc_of_le (gridY_lt_succ hε j).le] at hy
    have hsub := abs_gridY_sub_succ_le ε j
    rw [abs_of_pos (gridY_succ_sub_pos hε j), abs_of_pos hε] at hsub
    have hy_dist : |gridY ε j - y| ≤ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hdist := Metric.mem_closedBall.mp (hB₀ hmem); rw [Real.dist_eq, sub_zero] at hdist
      dsimp [B] at hjB; linarith [abs_sub_abs_le_abs_sub (gridY ε j) y, le_max_left B₀ 1]
  have hfin0 := finite_support_discreteW hw₀_supp hε 0
  have hs0_1 : Summable (fun j : ℤ ↦ |discreteW w₀ ε 0 j|) :=
    summable_of_finite_support_fun (hfin0.subset fun j hj ↦ by
      simpa only [Function.mem_support, ne_eq, abs_eq_zero] using hj)
  have hs0_2 : Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j|) :=
    summable_of_finite_support_fun (hfin0.subset fun j hj h0 ↦ by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, abs_eq_zero,
        not_or] at hj; exact hj.2 h0)
  have h_m0_1 : 2 * ε * ∑' j : ℤ, |discreteW w₀ ε 0 j| ≤ I₁ :=
    two_mul_eps_mul_tsum_abs_discreteW_zero_le hw₀_int hw₀_supp hε
  have h_m0_2 : 2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| ≤ B ^ 2 * I₁ := by
    have htsum : ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| ≤
        B ^ 2 * ∑' j : ℤ, |discreteW w₀ ε 0 j| := by
      rw [← tsum_mul_left]
      refine hs0_2.tsum_le_tsum (fun j ↦ ?_) (hs0_1.mul_left (B ^ 2))
      by_cases hjB : B ≤ |gridY ε j|
      · rw [h_init_vanish j hjB, abs_zero, mul_zero, mul_zero]
      · push Not at hjB
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (gridY ε j), abs_nonneg (gridY ε j)])
          (abs_nonneg _)
    calc 2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j|
        ≤ B ^ 2 * (2 * ε * ∑' j : ℤ, |discreteW w₀ ε 0 j|) := by
          linarith [mul_le_mul_of_nonneg_left htsum (by positivity : 0 ≤ 2 * ε)]
      _ ≤ B ^ 2 * I₁ := mul_le_mul_of_nonneg_left h_m0_1 (sq_nonneg B)
  have h_time_le : 2 * (ℓ : ℝ) * ε ^ 2 ≤ t := by
    simpa [ℓ, gridTime_two_mul] using (mem_timeCell_gridIndexT hε ht).1
  have h_m2_ℓ :
      2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j| ≤ B ^ 2 * I₁ + t * I₁ := by
    have h2 := tsum_gridY_sq_mul_abs_discreteW_le_of_hasCompactSupport hw₀_supp hε ℓ
    calc 2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j|
        ≤ 2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε 0 j| +
            (2 * (ℓ : ℝ) * ε ^ 2) * (2 * ε * ∑' j : ℤ, |discreteW w₀ ε 0 j|) := by
          linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * ε)]
      _ ≤ B ^ 2 * I₁ + t * I₁ :=
          add_le_add h_m0_2 (mul_le_mul h_time_le h_m0_1 (by positivity) ht)
  let tailSet : Set ℝ := {y : ℝ | R + 2 ≤ |y|}
  have htail_meas : MeasurableSet tailSet :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have h_full_int : Integrable (fun y : ℝ ↦ tauSojourn y * |interpW1 w₀ ε t y|) :=
    (integrable_tau_mul_interpW1 hw₀_supp hε t).abs.congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [abs_mul, abs_of_pos (tauSojourn_pos y)])
  have h_tail_int := h_full_int.indicator htail_meas
  rw [← integral_indicator htail_meas, ← (hasSum_integral_gridY h_tail_int hε).tsum_eq]
  have h_cell_tail : ∀ j : ℤ,
      (∫ y in gridY ε j..gridY ε (j + 1),
        tailSet.indicator (fun z : ℝ ↦ tauSojourn z * |interpW1 w₀ ε t z|) y) ≤
      (2 * ε / R ^ 2) * ((gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j|) := by
    intro j
    have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
    by_cases hjR : R ≤ |gridY ε j|
    · have h_ind_le :
          (∫ y in gridY ε j..gridY ε (j + 1),
            tailSet.indicator (fun z : ℝ ↦ tauSojourn z * |interpW1 w₀ ε t z|) y) ≤
          2 * ε * |discreteW w₀ ε ℓ j| := by
        rw [← intervalIntegral_tau_mul_comp_interpW1_cell abs w₀ hε t j]
        refine intervalIntegral.integral_mono_on hle h_tail_int.intervalIntegrable
          h_full_int.intervalIntegrable fun y _ ↦ ?_
        by_cases hy : y ∈ tailSet
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]; exact mul_nonneg (tauSojourn_pos y).le (abs_nonneg _)
      refine h_ind_le.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hsq_ge : R ^ 2 ≤ (gridY ε j) ^ 2 := by nlinarith [sq_abs (gridY ε j)]
      nlinarith [mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤
        2 * ε * |discreteW w₀ ε ℓ j|)]
    · push Not at hjR
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun y hy ↦ by
            rw [uIcc_of_le hle] at hy
            have hsub := abs_gridY_sub_succ_le ε j
            rw [abs_of_pos (gridY_succ_sub_pos hε j), abs_of_pos hε] at hsub
            have hy_dist : |y - gridY ε j| ≤ 2 := by
              rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
            exact Set.indicator_of_notMem (by
              dsimp [tailSet]; push Not; linarith [abs_sub_abs_le_abs_sub y (gridY ε j)]) _,
          intervalIntegral.integral_zero]
      positivity
  have hsℓ_2 : Summable (fun j : ℤ ↦ (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j|) :=
    summable_of_finite_support_fun ((finite_support_discreteW hw₀_supp hε ℓ).subset fun j hj h0 ↦ by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, abs_eq_zero,
        not_or] at hj; exact hj.2 h0)
  calc ∑' j : ℤ, ∫ y in gridY ε j..gridY ε (j + 1),
        tailSet.indicator (fun z : ℝ ↦ tauSojourn z * |interpW1 w₀ ε t z|) y
      ≤ (2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j|) / R ^ 2 := by
        rw [show (2 * ε * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j|) / R ^ 2 =
            (2 * ε / R ^ 2) * ∑' j : ℤ, (gridY ε j) ^ 2 * |discreteW w₀ ε ℓ j| by ring,
          ← tsum_mul_left]
        exact (hasSum_integral_gridY h_tail_int hε).summable.tsum_le_tsum h_cell_tail
          (hsℓ_2.mul_left _)
    _ ≤ (B ^ 2 * I₁ + t * I₁) / R ^ 2 := div_le_div_of_nonneg_right h_m2_ℓ (sq_nonneg R)

end DiscreteContinuumBounds

/-! ### `L^1` and `L^2` Convergence and Energy Dissipation (`Theorem \ref{thmL1L2}`) -/

section TheoremL1L2

private lemma abs_interpW1_le_of_bdd {w₀ : ℝ → ℝ} {C₀ : ℝ} (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    {ε : ℝ} (hε : 0 < ε) (t y : ℝ) :
    |interpW1 w₀ ε t y| ≤ C₀ :=
  abs_interpW1_le (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ hε j) t y

private lemma integrable_abs_interpW1_slice {w₀ : ℝ → ℝ} (hw₀_supp : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Integrable (fun y : ℝ ↦ |interpW1 w₀ ε t y|) := by
  have hfull_abs : Integrable (fun y : ℝ ↦ tauSojourn y * |interpW1 w₀ ε t y|) := by
    refine (integrable_tau_mul_interpW1 hw₀_supp hε t).abs.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [abs_mul, abs_of_pos (tauSojourn_pos y)]
  refine hfull_abs.mono' (measurable_interpW1_slice w₀ ε t).norm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      simpa using mul_le_mul_of_nonneg_right (one_le_tauSojourn y) (abs_nonneg (interpW1 w₀ ε t y)))

private lemma integrable_abs_sub_slice {w₀ : ℝ → ℝ} (hw₀_supp : HasCompactSupport w₀)
    {ε : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_abs : Integrable (fun y : ℝ ↦ |w y|)) (t : ℝ) :
    Integrable (fun y : ℝ ↦ |interpW1 w₀ ε t y - w y|) :=
  ((integrable_abs_interpW1_slice hw₀_supp hε t).add hw_abs).mono'
    ((measurable_interpW1_slice w₀ ε t).sub hw_cont.measurable).norm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub _ _)

private lemma integrable_of_hasDerivAt_compactSupport {w₀ w₀' : ℝ → ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hw₀_supp : HasCompactSupport w₀) :
    Integrable w₀ :=
  (continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt).integrable_of_hasCompactSupport
    hw₀_supp

private lemma continuous_slice_of_unif_interpW {w₀ : ℝ → ℝ}
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) {φ : ℕ → ℕ} {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (w t) := by
  rw [continuous_iff_continuousAt]; intro y₀; rw [Metric.continuousAt_iff]; intro δ hδ
  let K : Set (ℝ × ℝ) := {t} ×ˢ Icc (y₀ - 1) (y₀ + 1)
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := fun p hp ↦ by
    rw [mem_prod, mem_singleton_iff] at hp; exact ⟨hp.1 ▸ ht, mem_univ _⟩
  obtain ⟨N, hN⟩ :=
    hw_unif K (isCompact_singleton.prod isCompact_Icc) hK_sub (δ / 3) (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (continuous_interpW w₀ (hε_pos (φ N)) t).continuousAt (δ / 3) (by positivity)
  refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun y hy ↦ ?_⟩
  have hy_1 : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy.trans_le (min_le_right r 1)
  have h1 := hN N le_rfl (t, y) ⟨mem_singleton t, by rw [abs_lt] at hy_1; exact ⟨by linarith,
    by linarith⟩⟩
  have h2 : |interpW w₀ (ε (φ N)) t y - interpW w₀ (ε (φ N)) t y₀| < δ / 3 := by
    simpa [Real.dist_eq] using hr (hy.trans_le (min_le_left r 1))
  have h3 := hN N le_rfl (t, y₀) ⟨mem_singleton t, by constructor <;> linarith⟩
  rw [Real.dist_eq]
  have htri : |w t y - w t y₀| ≤ |interpW w₀ (ε (φ N)) t y - w t y| +
      |interpW w₀ (ε (φ N)) t y - interpW w₀ (ε (φ N)) t y₀| +
      |interpW w₀ (ε (φ N)) t y₀ - w t y₀| := by
    rw [show w t y - w t y₀ = -(interpW w₀ (ε (φ N)) t y - w t y) +
      (interpW w₀ (ε (φ N)) t y - interpW w₀ (ε (φ N)) t y₀) +
      (interpW w₀ (ε (φ N)) t y₀ - w t y₀) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans_eq (by rw [abs_neg]))
  linarith

private lemma abs_w_le_of_unif {w₀ : ℝ → ℝ} {C₀ : ℝ} (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) {φ : ℕ → ℕ} {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |w t y| ≤ C₀ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := hw_unif {(t, y)} isCompact_singleton
    (fun p hp ↦ by rw [mem_singleton_iff] at hp; rw [hp]; exact ⟨ht, mem_univ y⟩) δ hδ
  have h1 := hN N le_rfl (t, y) (mem_singleton _)
  have h2 : |interpW w₀ (ε (φ N)) t y| ≤ C₀ := abs_interpW_le (hε_pos (φ N))
    (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ N)) j) ht y
  have h3 : |w t y| ≤ |interpW w₀ (ε (φ N)) t y| + |interpW w₀ (ε (φ N)) t y - w t y| := by
    simpa [sub_sub_cancel] using abs_sub (interpW w₀ (ε (φ N)) t y) (interpW w₀ (ε (φ N)) t y -
      w t y)
  linarith

private lemma integrable_abs_slice_w {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y : ℝ ↦ |w t y|) := by
  have hC₀_nonneg : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hw₀_int := integrable_of_hasDerivAt_compactSupport hw₀' hw₀_supp
  have hwt_cont := continuous_slice_of_unif_interpW hε_pos hw_unif ht
  let I₁ := ∫ y, tauSojourn y * |w₀ y|
  have hw1_pt : ∀ y : ℝ,
      Tendsto (fun k ↦ interpW1 w₀ (ε (φ k)) t y) atTop (𝓝 (w t y)) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hsub : ({(t, y)} : Set (ℝ × ℝ)) ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      intro p hp
      rw [mem_singleton_iff] at hp; rw [hp]; exact ⟨ht, mem_univ y⟩
    obtain ⟨hN1, _, _⟩ := tendsto_interpW123_compact hw₀' hC₁ hC₂ hε_pos hε_lim hφ hw_unif
      isCompact_singleton hsub hδ
    obtain ⟨N, hN⟩ := hN1
    exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (t, y) (mem_singleton _)⟩
  have h_w_box : ∀ R : ℝ,
      ∫ y in Icc (-(R + 2)) (R + 2), tauSojourn y * |w t y| ≤ I₁ := by
    intro R
    have h_lim_box :
        Tendsto (fun k ↦ ∫ y in Icc (-(R + 2)) (R + 2),
            tauSojourn y * |interpW1 w₀ (ε (φ k)) t y|) atTop
          (𝓝 (∫ y in Icc (-(R + 2)) (R + 2), tauSojourn y * |w t y|)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ ↦ 2 * C₀) ?_ ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · exact Eventually.of_forall fun k ↦
          (measurable_tauSojourn.mul
            (measurable_interpW1_slice w₀ (ε (φ k)) t).norm).aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (tauSojourn_pos y)]
        exact mul_le_mul (tauSojourn_le_two y)
          (abs_interpW1_le_of_bdd hC₀ (hε_pos (φ k)) t y) (abs_nonneg _) (by positivity)
      · exact Eventually.of_forall fun y ↦
          tendsto_const_nhds.mul (Tendsto.abs (hw1_pt y))
    refine le_of_tendsto h_lim_box (Eventually.of_forall fun k ↦ ?_)
    have hfull_abs : Integrable (fun y : ℝ ↦ tauSojourn y * |interpW1 w₀ (ε (φ k)) t y|) := by
      refine (integrable_tau_mul_interpW1 hw₀_supp (hε_pos (φ k)) t).abs.congr
        (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [abs_mul, abs_of_pos (tauSojourn_pos y)]
    have h_box_le :
        (∫ y in Icc (-(R + 2)) (R + 2), tauSojourn y * |interpW1 w₀ (ε (φ k)) t y|) ≤
          ∫ y, tauSojourn y * |interpW1 w₀ (ε (φ k)) t y| :=
      setIntegral_le_integral hfull_abs
        (ae_of_all _ fun y ↦ mul_nonneg (tauSojourn_pos y).le (abs_nonneg _))
    exact h_box_le.trans (integral_tau_mul_abs_interpW1_le hw₀_int hw₀_supp (hε_pos (φ k)) t)
  let s : ℕ → Set ℝ := fun n ↦ Icc (-(((n + 1 : ℕ) : ℝ) + 2)) (((n + 1 : ℕ) : ℝ) + 2)
  have h_iUnion : (univ : Set ℝ) = ⋃ n : ℕ, s n := by
    ext y
    simp only [s, mem_univ, mem_iUnion, mem_Icc, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    refine ⟨n, ?_, ?_⟩ <;> push_cast <;> linarith [neg_abs_le y, le_abs_self y]
  have h_mono : Monotone s := by
    intro m n hmn
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨hwt_cont.abs.aestronglyMeasurable, ?_⟩
  have h_ind_eq :
      (∫⁻ y : ℝ, ‖|w t y|‖ₑ) = ∫⁻ y : ℝ, ⨆ n : ℕ, (s n).indicator (fun z ↦ ‖|w t z|‖ₑ) y := by
    refine lintegral_congr fun y ↦ ?_
    have hy_univ : y ∈ ⋃ n : ℕ, s n := by rw [← h_iUnion]; exact mem_univ y
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy_univ
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · have h1 : ‖|w t y|‖ₑ = (s n₀).indicator (fun z ↦ ‖|w t z|‖ₑ) y :=
        (Set.indicator_of_mem hn₀ (fun z ↦ ‖|w t z|‖ₑ)).symm
      rw [h1]
      exact le_iSup (fun n ↦ (s n).indicator (fun z ↦ ‖|w t z|‖ₑ) y) n₀
    · by_cases hyn : y ∈ s n
      · rw [Set.indicator_of_mem hyn]
      · rw [Set.indicator_of_notMem hyn]; exact zero_le
  have h_ind_meas : ∀ n : ℕ, Measurable ((s n).indicator (fun z : ℝ ↦ ‖|w t z|‖ₑ)) :=
    fun n ↦ (hwt_cont.measurable.norm.eNorm).indicator measurableSet_Icc
  have h_ind_mono : Monotone (fun n : ℕ ↦ (s n).indicator (fun z : ℝ ↦ ‖|w t z|‖ₑ)) := by
    intro m n hmn y
    dsimp only
    by_cases hym : y ∈ s m
    · rw [Set.indicator_of_mem hym, Set.indicator_of_mem (h_mono hmn hym)]
    · rw [Set.indicator_of_notMem hym]; exact zero_le
  rw [HasFiniteIntegral, h_ind_eq, lintegral_iSup h_ind_meas h_ind_mono]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := I₁))
  rw [lintegral_indicator measurableSet_Icc]
  have hbox_int : IntegrableOn (fun y : ℝ ↦ |w t y|) (s n) volume :=
    hwt_cont.abs.integrableOn_Icc
  have hτ_box_int : IntegrableOn (fun y : ℝ ↦ tauSojourn y * |w t y|) (s n) volume :=
    hbox_int.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn.restrict
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (tauSojourn_pos y).le]; exact tauSojourn_le_two y)
  have h_le_tau :
      (∫⁻ y in s n, ‖|w t y|‖ₑ) ≤
        ENNReal.ofReal (∫ y in s n, tauSojourn y * |w t y|) := by
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hbox_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (setIntegral_mono_on hbox_int hτ_box_int
      measurableSet_Icc fun y _ ↦ ?_)
    calc
      |w t y| = 1 * |w t y| := (one_mul _).symm
      _ ≤ tauSojourn y * |w t y| :=
          mul_le_mul_of_nonneg_right (one_le_tauSojourn y) (abs_nonneg _)
  exact h_le_tau.trans (ENNReal.ofReal_le_ofReal (h_w_box ((n + 1 : ℕ) : ℝ)))

/-- **`L^1(\mathbb{R})` convergence of piecewise-constant random-walk interpolants**:
for compactly supported `w_0 \in W^{2,\infty}(\mathbb{R})`, along any subsequence `\varphi`
converging locally uniformly to `w`, `w_1^{\varepsilon_{\varphi(k)}}(t, \cdot) \to w(t, \cdot)`
in `L^1(\mathbb{R})` for every `t \ge 0` (`Theorem \ref{thmL1L2}`). -/
theorem tendsto_interpW1_L1 {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k ↦ ∫ y, |interpW1 w₀ (ε (φ k)) t y - w t y|) atTop (𝓝 0) := by
  have hw₀_int := integrable_of_hasDerivAt_compactSupport hw₀' hw₀_supp
  have hwt_cont := continuous_slice_of_unif_interpW hε_pos hw_unif ht
  have h_w_int :=
    integrable_abs_slice_w hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  obtain ⟨M_tail, hM_tail_nn, h_tail_k⟩ := interpW1_tail_bound hw₀_int hw₀_supp ht
  have hw1_pt : ∀ y : ℝ,
      Tendsto (fun k ↦ interpW1 w₀ (ε (φ k)) t y) atTop (𝓝 (w t y)) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hsub : ({(t, y)} : Set (ℝ × ℝ)) ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      intro p hp
      rw [mem_singleton_iff] at hp; rw [hp]; exact ⟨ht, mem_univ y⟩
    obtain ⟨hN1, _, _⟩ := tendsto_interpW123_compact hw₀' hC₁ hC₂ hε_pos hε_lim hφ hw_unif
      isCompact_singleton hsub hδ
    obtain ⟨N, hN⟩ := hN1
    exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (t, y) (mem_singleton _)⟩
  have hεφ_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_lim.comp hφ.tendsto_atTop
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hεφ_lim 1 zero_lt_one
  have h_w_tail : ∀ R : ℝ, 1 ≤ R →
      ∫ y in {y : ℝ | R + 2 ≤ |y|}, |w t y| ≤ M_tail / R ^ 2 := by
    intro R hR1
    let tailSet : Set ℝ := {y : ℝ | R + 2 ≤ |y|}
    have htail_meas : MeasurableSet tailSet :=
      isClosed_le continuous_const continuous_abs |>.measurableSet
    have h_annulus : ∀ n : ℕ,
        ∫ y in tailSet ∩ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ)), |w t y| ≤
          M_tail / R ^ 2 := by
      intro n
      let An : Set ℝ := tailSet ∩ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ))
      have hAn_meas : MeasurableSet An := htail_meas.inter measurableSet_Icc
      have hAn_sub : An ⊆ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ)) := inter_subset_right
      have hAn_fin : volume An < ⊤ := (measure_mono hAn_sub).trans_lt measure_Icc_lt_top
      have h_lim_An :
          Tendsto (fun k ↦ ∫ y in An, tauSojourn y * |interpW1 w₀ (ε (φ k)) t y|) atTop
            (𝓝 (∫ y in An, tauSojourn y * |w t y|)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ ↦ 2 * C₀) ?_ ?_ (integrableOn_const (hs := hAn_fin.ne)) ?_
        · exact Eventually.of_forall fun k ↦
            (measurable_tauSojourn.mul
              (measurable_interpW1_slice w₀ (ε (φ k)) t).norm).aestronglyMeasurable
        · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (tauSojourn_pos y)]
          exact mul_le_mul (tauSojourn_le_two y)
            (abs_interpW1_le_of_bdd hC₀ (hε_pos (φ k)) t y) (abs_nonneg _) (by positivity)
        · exact Eventually.of_forall fun y ↦
            tendsto_const_nhds.mul (Tendsto.abs (hw1_pt y))
      have h_tau_An : ∫ y in An, tauSojourn y * |w t y| ≤ M_tail / R ^ 2 := by
        refine le_of_tendsto h_lim_An ?_
        filter_upwards [Filter.eventually_ge_atTop N₁] with k hk
        have hεk1 : ε (φ k) ≤ 1 := by
          have h1 := hN₁ k hk
          rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos (φ k))] at h1
          exact h1.le
        have hfull_abs : Integrable (fun y : ℝ ↦ tauSojourn y * |interpW1 w₀ (ε (φ k)) t y|) := by
          refine (integrable_tau_mul_interpW1 hw₀_supp (hε_pos (φ k)) t).abs.congr
            (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [abs_mul, abs_of_pos (tauSojourn_pos y)]
        have h_mono := setIntegral_mono_set hfull_abs.integrableOn
          (ae_of_all _ fun y ↦ mul_nonneg (tauSojourn_pos y).le (abs_nonneg _))
          (Eventually.of_forall fun y (hy : y ∈ An) ↦ hy.1)
        exact h_mono.trans (h_tail_k (hε_pos (φ k)) hεk1 hR1)
      have h_le_An :
          ∫ y in An, |w t y| ≤ ∫ y in An, tauSojourn y * |w t y| := by
        refine setIntegral_mono_on (h_w_int.integrableOn)
          (h_w_int.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (tauSojourn_pos y).le]
              exact tauSojourn_le_two y)).integrableOn
          hAn_meas fun y _ ↦ ?_
        calc
          |w t y| = 1 * |w t y| := (one_mul _).symm
          _ ≤ tauSojourn y * |w t y| :=
              mul_le_mul_of_nonneg_right (one_le_tauSojourn y) (abs_nonneg _)
      exact h_le_An.trans h_tau_An
    have h_tendsto_tail :
        Tendsto (fun n : ℕ ↦
            ∫ y in tailSet ∩ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ)), |w t y|)
          atTop (𝓝 (∫ y in tailSet, |w t y|)) := by
      have h_eq : tailSet =
          ⋃ n : ℕ, tailSet ∩ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ)) := by
        ext y
        simp only [mem_iUnion, mem_inter_iff, mem_Icc]
        refine ⟨fun hy ↦ ?_, fun ⟨_, hy, _⟩ ↦ hy⟩
        obtain ⟨n, hn⟩ := exists_nat_ge |y|
        exact ⟨n, hy, by linarith [neg_abs_le y, le_abs_self y, hR1],
          by linarith [neg_abs_le y, le_abs_self y, hR1]⟩
      have h_mono : Monotone (fun n : ℕ ↦
          tailSet ∩ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ))) := by
        intro m n hmn
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        refine inter_subset_inter_right _ (Icc_subset_Icc ?_ ?_)
        · linarith
        · linarith
      have h_conv := tendsto_setIntegral_of_monotone
        (fun n ↦ htail_meas.inter measurableSet_Icc) h_mono
        (h_w_int.integrableOn
          (s := ⋃ n : ℕ, tailSet ∩ Icc (-(R + 2 + (n : ℝ))) (R + 2 + (n : ℝ))))
      rwa [← h_eq] at h_conv
    exact le_of_tendsto h_tendsto_tail (Eventually.of_forall h_annulus)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let R : ℝ := max 1 (Real.sqrt (3 * M_tail / δ) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have h_tail_small : M_tail / R ^ 2 < δ / 3 := by
    have hgt : Real.sqrt (3 * M_tail / δ) < R := by
      have h1 : Real.sqrt (3 * M_tail / δ) + 1 ≤ R := le_max_right _ _
      linarith
    have hsq : 3 * M_tail / δ < R ^ 2 := by
      calc
        3 * M_tail / δ = (Real.sqrt (3 * M_tail / δ)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        _ < R ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hR_pos]; exact hgt)
    rw [div_lt_iff₀ (by positivity)] at hsq ⊢
    linarith
  let boxOpen : Set ℝ := Ioo (-(R + 2)) (R + 2)
  let tailSet : Set ℝ := {y : ℝ | R + 2 ≤ |y|}
  have huniv : (univ : Set ℝ) = boxOpen ∪ tailSet := by
    ext y
    simp only [boxOpen, tailSet, mem_univ, mem_union, mem_Ioo, mem_ofPred_eq, true_iff]
    by_cases hlt : |y| < R + 2
    · left; exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    · right; exact not_lt.mp hlt
  have hdisj : Disjoint boxOpen tailSet := by
    rw [Set.disjoint_iff]
    rintro y ⟨h1, h2⟩
    simp only [boxOpen, tailSet, mem_Ioo, mem_ofPred_eq] at h1 h2
    have habs : |y| < R + 2 := abs_lt.mpr h1
    linarith
  let K : Set (ℝ × ℝ) := {t} ×ˢ Icc (-(R + 2)) (R + 2)
  have hK_comp : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    intro p hp
    rw [mem_prod, mem_singleton_iff] at hp
    exact ⟨hp.1 ▸ ht, mem_univ _⟩
  let η : ℝ := δ / (3 * (2 * (R + 2) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨hN_unif, _, _⟩ := tendsto_interpW123_compact hw₀' hC₁ hC₂ hε_pos hε_lim hφ hw_unif
    hK_comp hK_sub hη_pos
  obtain ⟨N₂, hN₂⟩ := hN_unif
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hεk1 : ε (φ k) ≤ 1 := by
    have h1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos (φ k))] at h1
    exact h1.le
  have hk2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
  have hw1_k_int := integrable_abs_interpW1_slice hw₀_supp (hε_pos (φ k)) t
  have hdiff_int := integrable_abs_sub_slice hw₀_supp (hε_pos (φ k)) hwt_cont h_w_int t
  have htail_meas : MeasurableSet tailSet :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
    ← setIntegral_univ, huniv,
    setIntegral_union hdisj htail_meas hdiff_int.integrableOn hdiff_int.integrableOn]
  have h_box_lt : ∫ y in boxOpen, |interpW1 w₀ (ε (φ k)) t y - w t y| < δ / 3 := by
    have h_sub_icc :
        ∫ y in boxOpen, |interpW1 w₀ (ε (φ k)) t y - w t y| ≤
          ∫ y in Icc (-(R + 2)) (R + 2), |interpW1 w₀ (ε (φ k)) t y - w t y| :=
      setIntegral_mono_set hdiff_int.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ hy ↦ Ioo_subset_Icc_self hy)
    have h_le_η :
        ∫ y in Icc (-(R + 2)) (R + 2), |interpW1 w₀ (ε (φ k)) t y - w t y| ≤
          η * (2 * (R + 2)) := by
      have hleR : -(R + 2) ≤ R + 2 := by linarith
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hleR]
      have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(R + 2))
        (b := R + 2) (f := fun y ↦ |interpW1 w₀ (ε (φ k)) t y - w t y|) (C := η)
        fun y hy ↦ by
          rw [uIoc_of_le hleR] at hy
          rw [Real.norm_eq_abs, abs_abs]
          exact (hk2 (t, y) ⟨mem_singleton t, Ioc_subset_Icc_self hy⟩).le
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hleR
        fun _ _ ↦ abs_nonneg _)] at h_norm
      have habs_len : |(R + 2) - -(R + 2)| = 2 * (R + 2) := by
        rw [abs_of_pos (by linarith)]; ring
      rwa [habs_len] at h_norm
    have h_η_lt : η * (2 * (R + 2)) < δ / 3 := by
      have hpos1 : 0 < 2 * (R + 2) + 1 := by linarith
      have h1 : η * (2 * (R + 2)) < η * (2 * (R + 2) + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hη_pos
      have h2 : η * (2 * (R + 2) + 1) = δ / 3 := by
        dsimp [η]
        field_simp [hpos1.ne']
      linarith
    linarith
  have h_tail_lt : ∫ y in tailSet, |interpW1 w₀ (ε (φ k)) t y - w t y| < 2 * (δ / 3) := by
    have h_tri :
        ∫ y in tailSet, |interpW1 w₀ (ε (φ k)) t y - w t y| ≤
          (∫ y in tailSet, |interpW1 w₀ (ε (φ k)) t y|) + ∫ y in tailSet, |w t y| := by
      rw [← integral_add hw1_k_int.integrableOn h_w_int.integrableOn]
      exact setIntegral_mono_on hdiff_int.integrableOn
        (hw1_k_int.integrableOn.add h_w_int.integrableOn) htail_meas fun y _ ↦ abs_sub _ _
    have h_w1_tail :
        ∫ y in tailSet, |interpW1 w₀ (ε (φ k)) t y| ≤ M_tail / R ^ 2 := by
      have hfull_abs : Integrable (fun y : ℝ ↦ tauSojourn y * |interpW1 w₀ (ε (φ k)) t y|) := by
        refine (integrable_tau_mul_interpW1 hw₀_supp (hε_pos (φ k)) t).abs.congr
          (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [abs_mul, abs_of_pos (tauSojourn_pos y)]
      have h_le_tau :
          ∫ y in tailSet, |interpW1 w₀ (ε (φ k)) t y| ≤
            ∫ y in tailSet, tauSojourn y * |interpW1 w₀ (ε (φ k)) t y| := by
        refine setIntegral_mono_on hw1_k_int.integrableOn hfull_abs.integrableOn
          htail_meas fun y _ ↦ ?_
        calc
          |interpW1 w₀ (ε (φ k)) t y| = 1 * |interpW1 w₀ (ε (φ k)) t y| := (one_mul _).symm
          _ ≤ tauSojourn y * |interpW1 w₀ (ε (φ k)) t y| :=
              mul_le_mul_of_nonneg_right (one_le_tauSojourn y) (abs_nonneg _)
      exact h_le_tau.trans (h_tail_k (hε_pos (φ k)) hεk1 hR1)
    have h_w2_tail : ∫ y in tailSet, |w t y| ≤ M_tail / R ^ 2 := h_w_tail R hR1
    linarith
  linarith

/-- **`L^2(\mathbb{R})` convergence of piecewise-constant random-walk interpolants**:
under the hypotheses of `tendsto_interpW1_L1`,
`w_1^{\varepsilon_{\varphi(k)}}(t, \cdot) \to w(t, \cdot)` in `L^2(\mathbb{R})` for every
`t \ge 0` (`Theorem \ref{thmL1L2}`). -/
theorem tendsto_interpW1_L2 {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k ↦ ∫ y, (interpW1 w₀ (ε (φ k)) t y - w t y) ^ 2) atTop (𝓝 0) := by
  have hL1 := tendsto_interpW1_L1 hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  have hlim_mul :
      Tendsto (fun k ↦ (2 * C₀) * ∫ y, |interpW1 w₀ (ε (φ k)) t y - w t y|) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hL1
  refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hlim_mul
  rw [← integral_const_mul]
  have hwt_cont := continuous_slice_of_unif_interpW hε_pos hw_unif ht
  have h_w_int :=
    integrable_abs_slice_w hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  have h_abs_int := integrable_abs_sub_slice hw₀_supp (hε_pos (φ k)) hwt_cont h_w_int t
  have hdiff_bdd : ∀ y : ℝ, |interpW1 w₀ (ε (φ k)) t y - w t y| ≤ 2 * C₀ := fun y ↦
    (abs_sub _ _).trans (by
      linarith [abs_interpW1_le_of_bdd hC₀ (hε_pos (φ k)) t y,
        abs_w_le_of_unif hC₀ hε_pos hw_unif ht y])
  refine integral_mono_ae ?_ (h_abs_int.const_mul (2 * C₀)) (ae_of_all _ fun y ↦ ?_)
  · refine (h_abs_int.const_mul (2 * C₀)).mono'
      (((measurable_interpW1_slice w₀ (ε (φ k)) t).sub hwt_cont.measurable).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hdiff_bdd y) (abs_nonneg _)
  · calc
      (interpW1 w₀ (ε (φ k)) t y - w t y) ^ 2
        = |interpW1 w₀ (ε (φ k)) t y - w t y| * |interpW1 w₀ (ε (φ k)) t y - w t y| := by
          rw [← sq_abs, sq]
      _ ≤ (2 * C₀) * |interpW1 w₀ (ε (φ k)) t y - w t y| :=
          mul_le_mul_of_nonneg_right (hdiff_bdd y) (abs_nonneg _)

/-- **Mass conservation (`Theorem \ref{thmL1L2}`(1))**: if `w_0 \in W^{2,\infty}(\mathbb{R})` has
compact support and `\int_\mathbb{R} \tau(y) w_0(y)\,dy = 1`, then
`\int_\mathbb{R} \tau(y) w(t, y)\,dy = 1` for every `t \ge 0`. -/
theorem integral_tau_mul_eq_one {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    (hw₀_mass : ∫ y, tauSojourn y * w₀ y = 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, tauSojourn y * w t y = 1 := by
  have hw₀_int := integrable_of_hasDerivAt_compactSupport hw₀' hw₀_supp
  have hwt_cont := continuous_slice_of_unif_interpW hε_pos hw_unif ht
  have hL1 := tendsto_interpW1_L1 hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  have h_w_abs :=
    integrable_abs_slice_w hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  have h_w_int : Integrable (w t) :=
    (integrable_norm_iff hwt_cont.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using h_w_abs)
  have h_τw_int : Integrable (fun y : ℝ ↦ tauSojourn y * w t y) :=
    h_w_int.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (tauSojourn_pos y).le]; exact tauSojourn_le_two y)
  have h_tendsto_mass :
      Tendsto (fun k ↦ ∫ y, tauSojourn y * interpW1 w₀ (ε (φ k)) t y) atTop
        (𝓝 (∫ y, tauSojourn y * w t y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim2 :
        Tendsto (fun k ↦ (2 : ℝ) * ∫ y, |interpW1 w₀ (ε (φ k)) t y - w t y|) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hL1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim2
    have hk_int := integrable_tau_mul_interpW1 hw₀_supp (hε_pos (φ k)) t
    have h_abs_int := integrable_abs_sub_slice hw₀_supp (hε_pos (φ k)) hwt_cont h_w_abs t
    rw [Real.norm_eq_abs, ← integral_sub hk_int h_τw_int, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_ae (hk_int.sub h_τw_int).abs (h_abs_int.const_mul 2)
      (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsub_eq :
        |tauSojourn y * interpW1 w₀ (ε (φ k)) t y - tauSojourn y * w t y| =
          tauSojourn y * |interpW1 w₀ (ε (φ k)) t y - w t y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (tauSojourn_pos y)]
    rw [hsub_eq]
    exact mul_le_mul_of_nonneg_right (tauSojourn_le_two y) (abs_nonneg _)
  have h_const_one :
      (fun k ↦ ∫ y, tauSojourn y * interpW1 w₀ (ε (φ k)) t y) = fun _ ↦ (1 : ℝ) := by
    ext k
    rw [integral_tau_mul_interpW1_eq hw₀_int hw₀_supp (hε_pos (φ k)) t, hw₀_mass]
  rw [h_const_one] at h_tendsto_mass
  exact tendsto_nhds_unique h_tendsto_mass tendsto_const_nhds

private lemma tendsto_energyW_interpW1 {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k ↦ energyW (interpW1 w₀ (ε (φ k))) t) atTop (𝓝 (energyW w t)) := by
  have hwt_cont := continuous_slice_of_unif_interpW hε_pos hw_unif ht
  have hL1 := tendsto_interpW1_L1 hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  have h_w_abs :=
    integrable_abs_slice_w hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht
  have h_w_int : Integrable (w t) :=
    (integrable_norm_iff hwt_cont.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using h_w_abs)
  have h_τw2_int : Integrable (fun y : ℝ ↦ tauSojourn y * (w t y) ^ 2) := by
    have h_eq :
        (fun y : ℝ ↦ tauSojourn y * (w t y) ^ 2) =
          fun y ↦ (fun z ↦ tauSojourn z * w t z) y * w t y :=
      funext fun y ↦ by ring
    rw [h_eq]
    refine h_w_int.bdd_mul (c := (2 * C₀ : ℝ))
      (aestronglyMeasurable_tauSojourn.mul hwt_cont.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tauSojourn_pos y)]
    exact mul_le_mul (tauSojourn_le_two y) (abs_w_le_of_unif hC₀ hε_pos hw_unif ht y)
      (abs_nonneg _) (by positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim4 :
      Tendsto (fun k ↦ (2 * C₀) * ∫ y, |interpW1 w₀ (ε (φ k)) t y - w t y|) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hL1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim4
  have hk_τw1_int := integrable_tau_mul_interpW1 hw₀_supp (hε_pos (φ k)) t
  have hk_τw1_sq_int :
      Integrable (fun y : ℝ ↦ tauSojourn y * (interpW1 w₀ (ε (φ k)) t y) ^ 2) := by
    refine (hk_τw1_int.bdd_mul (c := C₀)
      (measurable_interpW1_slice w₀ (ε (φ k)) t).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)).congr (ae_of_all _ fun y ↦ by dsimp only; ring)
    rw [Real.norm_eq_abs]
    exact abs_interpW1_le_of_bdd hC₀ (hε_pos (φ k)) t y
  have h_abs_int := integrable_abs_sub_slice hw₀_supp (hε_pos (φ k)) hwt_cont h_w_abs t
  rw [Real.norm_eq_abs, energyW_def, energyW_def, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), ← integral_sub hk_τw1_sq_int h_τw2_int]
  have h_int_le :
      |∫ y, (tauSojourn y * (interpW1 w₀ (ε (φ k)) t y) ^ 2 - tauSojourn y * (w t y) ^ 2)| ≤
        (4 * C₀) * ∫ y, |interpW1 w₀ (ε (φ k)) t y - w t y| := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_ae (hk_τw1_sq_int.sub h_τw2_int).abs (h_abs_int.const_mul (4 * C₀))
      (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsum_le : |interpW1 w₀ (ε (φ k)) t y + w t y| ≤ 2 * C₀ :=
      (abs_add_le _ _).trans (by
        linarith [abs_interpW1_le_of_bdd hC₀ (hε_pos (φ k)) t y,
          abs_w_le_of_unif hC₀ hε_pos hw_unif ht y])
    have hfac :
        tauSojourn y * (interpW1 w₀ (ε (φ k)) t y) ^ 2 - tauSojourn y * (w t y) ^ 2 =
          tauSojourn y * (interpW1 w₀ (ε (φ k)) t y + w t y) *
            (interpW1 w₀ (ε (φ k)) t y - w t y) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (tauSojourn_pos y)]
    have h1 : tauSojourn y * |interpW1 w₀ (ε (φ k)) t y + w t y| ≤ 4 * C₀ := by
      calc
        tauSojourn y * |interpW1 w₀ (ε (φ k)) t y + w t y| ≤ 2 * (2 * C₀) :=
          mul_le_mul (tauSojourn_le_two y) hsum_le (abs_nonneg _) (by positivity)
        _ = 4 * C₀ := by ring
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  linarith

/-- **Energy dissipation for `\eqref{eqnw}` (`Theorem \ref{thmL1L2}`(2))**: if
`w_0 \in W^{2,\infty}(\mathbb{R})` has compact support, then `e(t; w) \le e(0; w)` for every
`t \ge 0`. -/
theorem energyW_le_init {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    energyW w t ≤ energyW w 0 := by
  exact le_of_tendsto_of_tendsto
    (tendsto_energyW_interpW1 hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht)
    (tendsto_energyW_interpW1 hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif le_rfl)
    (Eventually.of_forall fun k ↦ energyW_interpW1_le_init hw₀_supp (hε_pos (φ k)) t)

/-- **Energy dissipation for `\eqref{eqnv}` (`Theorem \ref{thmL1L2}`(2))**: for
`v(t, x) = \tau(x) w(t, x)`, `e(t; v) \le e(0; v)` for every `t \ge 0`. -/
theorem energyV_le_init {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    energyV (fun s x ↦ tauSojourn x * w s x) t ≤
      energyV (fun s x ↦ tauSojourn x * w s x) 0 := by
  rw [energyW_eq_energyV w t, energyW_eq_energyV w 0]
  exact energyW_le_init hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht

private lemma w2inf_bounds_of_contDiff_supp {w₀ : ℝ → ℝ}
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hw₀_supp : HasCompactSupport w₀) :
    ∃ C₀ C₁ C₂ : ℝ,
      (∀ x, HasDerivAt w₀ (deriv w₀ x) x) ∧
      (∀ x, |w₀ x| ≤ C₀) ∧
      (∀ x, |deriv w₀ x| ≤ C₁) ∧
      (∀ x y, |deriv w₀ x - deriv w₀ y| ≤ C₂ * |x - y|) := by
  have hw₀_two : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) w₀ := hw₀.of_le (by simp)
  obtain ⟨hw₀_diff, -, hw₀'_c1⟩ := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hw₀_two
  have hw₀'_diff : Differentiable ℝ (deriv w₀) := hw₀'_c1.differentiable one_ne_zero
  have hw₀''_cont : Continuous (deriv (deriv w₀)) := hw₀'_c1.continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := hw₀_supp.exists_bound_of_continuous hw₀.continuous
  obtain ⟨C₁, hC₁⟩ := hw₀_supp.deriv.exists_bound_of_continuous hw₀'_c1.continuous
  obtain ⟨C₂, hC₂⟩ := hw₀_supp.deriv.deriv.exists_bound_of_continuous hw₀''_cont
  refine ⟨C₀, C₁, C₂, fun x ↦ (hw₀_diff x).hasDerivAt,
    fun x ↦ by simpa [Real.norm_eq_abs] using hC₀ x,
    fun x ↦ by simpa [Real.norm_eq_abs] using hC₁ x, fun x y ↦ ?_⟩
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hw₀'_diff z)
    (fun z _ ↦ hC₂ z) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

/-- **Mass conservation and energy dissipation (`Theorem \ref{thmL1L2}`, `C_c^\infty(\mathbb{R})`
form)**: for `w_0 \in C_c^\infty(\mathbb{R})` with `\int_\mathbb{R} \tau(y) w_0(y)\,dy = 1`,
along any locally uniformly convergent subsequence `w^{\varepsilon_{\varphi(k)}} \to w`,
mass is conserved and both `e(t; w)` and `e(t; \tau w)` are bounded by their initial values
for all `t \ge 0`. -/
theorem thmL1L2_of_contDiff {w₀ : ℝ → ℝ}
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hw₀_supp : HasCompactSupport w₀)
    (hw₀_mass : ∫ y, tauSojourn y * w₀ y = 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {w : ℝ → ℝ → ℝ}
    (hw_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
      ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
        |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) :
    (∀ t ≥ 0, ∫ y, tauSojourn y * w t y = 1) ∧
    (∀ t ≥ 0, energyW w t ≤ energyW w 0) ∧
    (∀ t ≥ 0, energyV (fun s x ↦ tauSojourn x * w s x) t ≤
      energyV (fun s x ↦ tauSojourn x * w s x) 0) := by
  obtain ⟨C₀, C₁, C₂, hw₀', hC₀, hC₁, hC₂⟩ := w2inf_bounds_of_contDiff_supp hw₀ hw₀_supp
  exact ⟨fun _ ht ↦
      integral_tau_mul_eq_one hw₀' hC₀ hC₁ hC₂ hw₀_supp hw₀_mass hε_pos hε_lim hφ hw_unif ht,
    fun _ ht ↦ energyW_le_init hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht,
    fun _ ht ↦ energyV_le_init hw₀' hC₀ hC₁ hC₂ hw₀_supp hε_pos hε_lim hφ hw_unif ht⟩

/-- Unconditional non-degenerate non-vacuity witness for `Theorem \ref{thmL1L2}`: using the smooth
compactly supported probability datum `bumpCounterexampleW0` (with `w_0'(0) \neq 0`), there exists
a weak solution `w` of `\eqref{eqnw}` with strictly positive initial energy `e(0; w) > 0` that
conserves total probability mass and satisfies both `e(t; w) \le e(0; w)` and
`e(t; \tau w) \le e(0; \tau w)` for all `t \ge 0`. -/
theorem exists_nondegenerate_thmL1L2 :
    ∃ (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) w₀ ∧ HasCompactSupport w₀ ∧
      (∀ x, 0 ≤ w₀ x) ∧ (∫ y, tauSojourn y * w₀ y) = 1 ∧
      deriv w₀ 0 ≠ 0 ∧ 0 < energyW w 0 ∧
      IsWeakSolutionW w₀ w w_y ∧
      (∀ t ≥ 0, ∫ y, tauSojourn y * w t y = 1) ∧
      (∀ t ≥ 0, energyW w t ≤ energyW w 0) ∧
      (∀ t ≥ 0, energyV (fun s x ↦ tauSojourn x * w s x) t ≤
        energyV (fun s x ↦ tauSojourn x * w s x) 0) := by
  obtain ⟨φ, w, w_y, -, hφ, -, -, hw_unif, -, hw_init, hweakW⟩ :=
    exists_subseq_weakSolutionW_of_contDiff
      contDiff_bumpCounterexampleW0 hasCompactSupport_bumpCounterexampleW0
      (ε := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hmass, heW, heV⟩ := thmL1L2_of_contDiff
    contDiff_bumpCounterexampleW0 hasCompactSupport_bumpCounterexampleW0
    integral_tau_mul_bumpCounterexampleW0
    (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat hφ hw_unif
  have hE0_pos : 0 < energyW w 0 := by
    rw [energyW_def]
    refine mul_pos (by positivity) ?_
    have h_eq : (fun y ↦ tauSojourn y * (w 0 y) ^ 2) =
        fun y ↦ tauSojourn y * (bumpCounterexampleW0 y) ^ 2 :=
      funext fun y ↦ by rw [hw_init y]
    rw [h_eq]
    have hcont : Continuous bumpCounterexampleW0 := contDiff_bumpCounterexampleW0.continuous
    have hsq_int : Integrable (fun y ↦ (bumpCounterexampleW0 y) ^ 2) := by
      have hsq_eq : (fun y ↦ (bumpCounterexampleW0 y) ^ 2) =
          fun y ↦ bumpCounterexampleW0 y * bumpCounterexampleW0 y := funext fun y ↦ sq _
      rw [hsq_eq]
      exact (hcont.mul hcont).integrable_of_hasCompactSupport
        hasCompactSupport_bumpCounterexampleW0.mul_left
    have hτsq_int : Integrable (fun y ↦ tauSojourn y * (bumpCounterexampleW0 y) ^ 2) :=
      hsq_int.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (tauSojourn_pos y).le]; exact tauSojourn_le_two y)
    let c : ℝ := bumpCounterexampleW0 0
    have hc : 0 < c := bumpCounterexampleW0_zero_pos
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (c / 2) (by positivity)
    let I : Set ℝ := Icc (-(r / 2)) (r / 2)
    have h_const_le : ∀ y ∈ I, (c / 2) ^ 2 ≤ tauSojourn y * (bumpCounterexampleW0 y) ^ 2 := by
      intro y hy
      have hy_dist : dist y 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hclose := hr hy_dist
      rw [Real.dist_eq] at hclose
      have hval : c / 2 ≤ bumpCounterexampleW0 y := by
        have h1 := (abs_lt.mp hclose).1
        dsimp [c] at h1 ⊢
        linarith
      have hsq_le : (c / 2) ^ 2 ≤ (bumpCounterexampleW0 y) ^ 2 := by nlinarith
      calc
        (c / 2) ^ 2 = 1 * (c / 2) ^ 2 := (one_mul _).symm
        _ ≤ tauSojourn y * (bumpCounterexampleW0 y) ^ 2 :=
            mul_le_mul (one_le_tauSojourn y) hsq_le (sq_nonneg _) (tauSojourn_pos y).le
    have hI_pos : 0 < ∫ _ in I, ((c / 2) ^ 2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      dsimp [I]
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have hlen : r / 2 - -(r / 2) = r := by ring
      rw [hlen]
      positivity
    have hI_le : ∫ _ in I, ((c / 2) ^ 2 : ℝ) ≤
        ∫ y in I, tauSojourn y * (bumpCounterexampleW0 y) ^ 2 :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hτsq_int.integrableOn measurableSet_Icc h_const_le
    have h_sub_le : ∫ y in I, tauSojourn y * (bumpCounterexampleW0 y) ^ 2 ≤
        ∫ y, tauSojourn y * (bumpCounterexampleW0 y) ^ 2 :=
      setIntegral_le_integral hτsq_int
        (ae_of_all _ fun y ↦ mul_nonneg (tauSojourn_pos y).le (sq_nonneg _))
    linarith
  exact ⟨bumpCounterexampleW0, w, w_y, contDiff_bumpCounterexampleW0,
    hasCompactSupport_bumpCounterexampleW0, bumpCounterexampleW0_nonneg,
    integral_tau_mul_bumpCounterexampleW0, deriv_bumpCounterexampleW0_zero_pos.ne',
    hE0_pos, hweakW, hmass, heW, heV⟩

end TheoremL1L2

end Papers.arxiv_2302_06275

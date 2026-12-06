module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Rajmane, Jayvant Patade, M. T.
   Gophane, "Existence and Uniqueness Theorems for Differential Equations with Proportional
   Delay", arXiv:2303.09543, https://arxiv.org/abs/2303.09543. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.MultivariateMittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries, Volterra Equivalence, and Picard–Lindelöf Existence for Proportional-Delay ODEs

Formalizes Sections 2–4 of Rajmane, Patade, and Gophane, *Existence and Uniqueness Theorems for
Differential Equations with Proportional Delay* (`arXiv:2303.09543v1`):
1. Bridge identities connecting `MeasureTheory.riemannLiouvilleIntegral`,
   `MeasureTheory.caputoDeriv`, `MeasureTheory.caputoDerivOrder`, `Real.mittagLefflerOne`, and
   `Real.multiMittagLeffler` to the paper's left-sided fractional operators anchored at $0$
   (including general $m$-th order Caputo derivatives `caputoDerivGeneral` and Taylor-remainder
   right-inversion), together with the factorial-quotient formula for `Nat.multinomial` and the
   series representation and origin evaluation of the multi-parameter Mittag-Leffler function
   $E_{(\alpha_1, \dots, \alpha_n), \beta}(z_1, \dots, z_n)$.
2. The proportional-delay rectangle $R = \{|t| \le a, |y - y_0| \le b, |z - y_0| \le b\}$, initial
   value problem $y'(t) = f(t, y(t), y(qt))$, $y(0) = y_0$ ($0 < q < 1$), and its equivalence with
   the Volterra integral equation $y(t) = y_0 + \int_0^t f(x, y(x), y(qx))\,\mathrm{d}x$ on
   $[-T, T]$.
3. The successive approximation sequence $\phi_k$, uniform bounds and continuity on
   $[-\zeta, \zeta]$ for $\zeta = \min\{a, b / M\}$, factorial step bounds under a two-variable
   Lipschitz condition, uniform convergence on $[-\zeta, \zeta]$, existence and uniqueness of the
   solution, and a concrete nonlinear non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2303.09543».caputoDerivGeneral`,
  `Papers.«arxiv-2303.09543».riemannLiouvilleIntegral_rpow_zero`,
  `Papers.«arxiv-2303.09543».riemannLiouvilleIntegral_rpow_zero_of_nonneg`,
  `Papers.«arxiv-2303.09543».riemannLiouvilleIntegral_caputoDeriv_zero`,
  `Papers.«arxiv-2303.09543».riemannLiouvilleIntegral_caputoDerivGeneral_within`,
  `Papers.«arxiv-2303.09543».riemannLiouvilleIntegral_caputoDerivGeneral`,
  `Papers.«arxiv-2303.09543».mittagLefflerOne_eq_tsum`: fractional power rule, $m$-th order Caputo
  derivative and Caputo–Volterra Taylor-remainder inversion anchored at $0$, and series
  representation of $E_\alpha$.
- `Papers.«arxiv-2303.09543».multinomial_eq_factorial_div`,
  `Papers.«arxiv-2303.09543».multiMittagLeffler`,
  `Papers.«arxiv-2303.09543».multiMittagLeffler_eq_tsum`,
  `Papers.«arxiv-2303.09543».multiMittagLeffler_zero`: multinomial coefficient identity and
  multi-parameter Mittag-Leffler function (reusing `Real.multiMittagLeffler`).
- `Papers.«arxiv-2303.09543».propDelayRect`, `Papers.«arxiv-2303.09543».IsPropDelayIVPSolOn`,
  `Papers.«arxiv-2303.09543».IsPropDelayIntegralSolOn`,
  `Papers.«arxiv-2303.09543».isPropDelayIVPSolOn_iff_integral_Icc_of_rect`,
  `Papers.«arxiv-2303.09543».isPropDelayIVPSolOn_iff_integral_Icc_of_mem_zero`,
  `Papers.«arxiv-2303.09543».isPropDelayIVPSolOn_iff_integral_Icc`: proportional-delay IVP and
  Volterra integral equivalence.
- `Papers.«arxiv-2303.09543».propDelayApprox`,
  `Papers.«arxiv-2303.09543».propDelayApprox_continuousOn_and_bounds`,
  `Papers.«arxiv-2303.09543».propDelayApprox_step_bound`,
  `Papers.«arxiv-2303.09543».tendstoUniformlyOn_propDelayApprox`,
  `Papers.«arxiv-2303.09543».existsUnique_propDelayIVPSolOn_of_lipschitz`,
  `Papers.«arxiv-2303.09543».nonlinearPropDelay_satisfies_thm3_hypotheses`: successive
  approximations, factorial error estimates, uniform convergence, Picard–Lindelöf existence and
  uniqueness, and a nonlinear non-vacuity witness.

## Source correspondence

* `Manuscript.tex`:
  - Section 2 (Preliminaries and Notations): `riemannLiouvilleIntegral_zero_def`,
    `caputoDeriv_zero_def`, `caputoDerivGeneral`, `caputoDerivGeneral_self`,
    `caputoDerivGeneral_of_ne`, `caputoDerivGeneral_one_of_ne_one`,
    `riemannLiouvilleIntegral_rpow_zero`, `riemannLiouvilleIntegral_rpow_zero_of_nonneg`,
    `riemannLiouvilleIntegral_caputoDeriv_zero`,
    `riemannLiouvilleIntegral_caputoDerivGeneral_within`,
    `riemannLiouvilleIntegral_caputoDerivGeneral`, `mittagLefflerOne_eq_tsum`,
    `mittagLefflerOne_zero_eval`, `multinomial_eq_factorial_div`, `multiMittagLeffler`,
    `multiMittagLeffler_eq_tsum`, `multiMittagLeffler_zero`.
  - Section 3 (Proportional-delay IVP and Volterra equivalence): `propDelayRect`,
    `IsPropDelayIVPSolOn`, `IsPropDelayIntegralSolOn`,
    `isPropDelayIVPSolOn_iff_integral_Icc_of_rect`,
    `isPropDelayIVPSolOn_iff_integral_Icc_of_mem_zero`, `isPropDelayIVPSolOn_iff_integral_Icc`.
  - Section 4 (Successive approximations and Picard–Lindelöf existence/uniqueness):
    `propDelayApprox`, `propDelayApprox_continuousOn_and_bounds`, `propDelayApprox_step_bound`,
    `tendstoUniformlyOn_propDelayApprox`, `propDelayApprox_sub_sol_bound`,
    `existsUnique_propDelayIVPSolOn_of_lipschitz`,
    `nonlinearPropDelay_satisfies_thm3_hypotheses`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_09543

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 2: Fractional Operators and Multi-Parameter Mittag-Leffler Functions -/

/-- Unfolding of the left-sided Riemann–Liouville fractional integral anchored at $0$:
$(I_{0^+}^\alpha f)(t) = \int_{(0, t)} \frac{(t - x)^{\alpha - 1}}{\Gamma(\alpha)} f(x)\,
\mathrm{d}x$. -/
lemma riemannLiouvilleIntegral_zero_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 f t =
      ∫ x in Set.Ioo 0 t, ((t - x) ^ (α - 1) / Real.Gamma α) * f x := by
  simp [MeasureTheory.riemannLiouvilleIntegral_def]

/-- Unfolding of the left-sided Caputo fractional derivative anchored at $0$:
$({}^C D_{0^+}^\alpha f)(t) = (I_{0^+}^{1 - \alpha} f')(t)$. -/
lemma caputoDeriv_zero_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.caputoDeriv α 0 f t =
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv f) t :=
  rfl

/-- General $m$-th order left-sided Caputo fractional derivative anchored at $0$:
$({}^C D_{0^+}^\alpha f)(t) = f^{(m)}(t)$ for $\alpha = m$ and
$({}^C D_{0^+}^\alpha f)(t) = (I_{0^+}^{m - \alpha} f^{(m)})(t)$ for $m - 1 < \alpha < m$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def caputoDerivGeneral (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = (m : ℝ) then iteratedDeriv m f t else MeasureTheory.caputoDerivOrder m α 0 f t

/-- Definitional unfolding of `caputoDerivGeneral`. -/
lemma caputoDerivGeneral_def (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivGeneral m α f t =
      if α = (m : ℝ) then iteratedDeriv m f t else MeasureTheory.caputoDerivOrder m α 0 f t :=
  rfl

/-- At an integer order $\alpha = m$, `caputoDerivGeneral m m f t = iteratedDeriv m f t`. -/
@[simp] theorem caputoDerivGeneral_self (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivGeneral m (m : ℝ) f t = iteratedDeriv m f t := by
  simp [caputoDerivGeneral]

/-- For $\alpha \ne m$, `caputoDerivGeneral m α f t` coincides with
`MeasureTheory.caputoDerivOrder m α 0 f t`. -/
theorem caputoDerivGeneral_of_ne {m : ℕ} {α : ℝ} (hα : α ≠ (m : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivGeneral m α f t = MeasureTheory.caputoDerivOrder m α 0 f t := by
  simp [caputoDerivGeneral, hα]

/-- For $m = 1$ and $\alpha \ne 1$, `caputoDerivGeneral 1 α f t` coincides with
`MeasureTheory.caputoDeriv α 0 f t`. -/
theorem caputoDerivGeneral_one_of_ne_one {α : ℝ} (hα : α ≠ 1) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivGeneral 1 α f t = MeasureTheory.caputoDeriv α 0 f t := by
  rw [caputoDerivGeneral_of_ne (by simpa using hα), MeasureTheory.caputoDerivOrder_one]

/-- Power rule for the left-sided Riemann–Liouville fractional integral anchored at $0$:
for $\alpha > 0$, $\beta > -1$, and $t > 0$,
$(I_{0^+}^\alpha (x \mapsto x^\beta))(t) = \frac{\Gamma(\beta + 1)}{\Gamma(\beta + \alpha + 1)}
t^{\beta + \alpha}$. -/
theorem riemannLiouvilleIntegral_rpow_zero {α β t : ℝ} (hα : 0 < α) (hβ : -1 < β) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ x ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + α + 1) * t ^ (β + α) := by
  simpa [sub_zero, add_comm α β] using
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα hβ ht

/-- Power rule for the left-sided Riemann–Liouville fractional integral anchored at $0$ on
$t \ge 0$ when $\alpha > 0$ and $\beta \ge 0$. -/
theorem riemannLiouvilleIntegral_rpow_zero_of_nonneg {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun x ↦ x ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + α + 1) * t ^ (β + α) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [MeasureTheory.riemannLiouvilleIntegral_same, Real.zero_rpow (by linarith), mul_zero]
  · exact riemannLiouvilleIntegral_rpow_zero hα (by linarith) hpos

/-- Caputo–Volterra right-inverse anchored at $0$: for $0 < \alpha < 1$, $f \in C^1([0, T])$,
and $t \in [0, T]$, $(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha f))(t) = f(t) - f(0)$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_zero {α T t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 f) t =
      f t - f 0 :=
  MeasureTheory.riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hf ht

private lemma riemannLiouvilleIntegral_one_iteratedDerivWithin_succ {T t : ℝ} {f : ℝ → ℝ}
    (m : ℕ) (hT : 0 < T) (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral 1 0
        (iteratedDerivWithin (m + 1) f (Set.Icc 0 T)) t =
      iteratedDerivWithin m f (Set.Icc 0 T) t - iteratedDerivWithin m f (Set.Icc 0 T) 0 := by
  let h : ℝ → ℝ := iteratedDerivWithin m f (Set.Icc 0 T)
  have hh : ContDiffOn ℝ 1 h (Set.Icc 0 T) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hT)).mp hf).2
  have hcongr : EqOn (iteratedDerivWithin (m + 1) f (Set.Icc 0 T)) (deriv h) (Set.Ioo 0 t) := by
    intro x hx
    have hxT : x ∈ Set.Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
    have hnhds : Set.Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hxT.1 hxT.2
    have h_eq1 : iteratedDerivWithin (m + 1) f (Set.Icc 0 T) x = iteratedDeriv (m + 1) f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
        (hf.contDiffAt hnhds) ⟨hxT.1.le, hxT.2.le⟩
    have h_feq : h =ᶠ[𝓝 x] iteratedDeriv m f := by
      filter_upwards [Ioo_mem_nhds hxT.1 hxT.2] with y hy
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
        ((hf.of_le (Nat.cast_le.mpr (Nat.le_succ m))).contDiffAt
          (Icc_mem_nhds hy.1 hy.2)) ⟨hy.1.le, hy.2.le⟩
    rw [h_eq1, iteratedDeriv_succ, h_feq.deriv_eq]
  rw [MeasureTheory.riemannLiouvilleIntegral_congr hcongr,
    MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hh.mono (Icc_subset_Icc_right ht.2)) ht.1

private lemma riemannLiouvilleIntegral_nat_iteratedDerivWithin {m : ℕ} {T t : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hT : 0 < T) (hf : ContDiffOn ℝ m f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0
        (iteratedDerivWithin m f (Set.Icc 0 T)) t =
      f t - ∑ k ∈ Finset.range m,
        iteratedDerivWithin k f (Set.Icc 0 T) 0 * t ^ k / (k.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa [iteratedDerivWithin_zero] using
      riemannLiouvilleIntegral_one_iteratedDerivWithin_succ 0 hT hf ht
  | succ m hm ih =>
    have hf_m : ContDiffOn ℝ m f (Set.Icc 0 T) :=
      hf.of_le (by exact_mod_cast Nat.le_succ m)
    let g : ℝ → ℝ := iteratedDerivWithin (m + 1) f (Set.Icc 0 T)
    let h : ℝ → ℝ := iteratedDerivWithin m f (Set.Icc 0 T)
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
    have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
      hf_m.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have h_iter : MeasureTheory.riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) 0 g t =
        MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0
          (MeasureTheory.riemannLiouvilleIntegral 1 0 g) t := by
      rw [Nat.cast_add, Nat.cast_one,
        MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hm_pos zero_lt_one
          hg_cont ht]
    have h_inner : EqOn (MeasureTheory.riemannLiouvilleIntegral 1 0 g) (h - fun _ ↦ h 0)
        (Set.Ioo 0 t) := fun x hx ↦
      riemannLiouvilleIntegral_one_iteratedDerivWithin_succ m hT hf
        ⟨hx.1.le, hx.2.le.trans ht.2⟩
    have hh_rl : MeasureTheory.RiemannLiouvilleIntegrable (m : ℝ) 0 h t :=
      (hh_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hm_pos
    have hc_rl : MeasureTheory.RiemannLiouvilleIntegrable (m : ℝ) 0 (fun _ ↦ h 0) t :=
      continuousOn_const.riemannLiouvilleIntegrable hm_pos
    rw [h_iter, MeasureTheory.riemannLiouvilleIntegral_congr h_inner,
      MeasureTheory.riemannLiouvilleIntegral_sub hh_rl hc_rl, ih hf_m,
      MeasureTheory.riemannLiouvilleIntegral_const hm_pos ht.1 (h 0), sub_zero,
      Real.rpow_natCast, Real.Gamma_nat_eq_factorial, smul_eq_mul, Finset.sum_range_succ]
    dsimp only [h]
    ring

/-- General $m$-th order Caputo–Volterra right-inverse on $[0, T]$ using within-interval
derivatives at $0$: for $1 \le m$, $m - 1 < \alpha \le m$, $T > 0$, $f \in C^m([0, T])$, and
$t \in [0, T]$, $(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha f))(t) =
f(t) - \sum_{k=0}^{m-1} f_{[0, T]}^{(k)}(0) \frac{t^k}{k!}$. -/
theorem riemannLiouvilleIntegral_caputoDerivGeneral_within {m : ℕ} {α T t : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hα_lo : (m - 1 : ℝ) < α) (hα_hi : α ≤ (m : ℝ)) (hT : 0 < T)
    (hf : ContDiffOn ℝ m f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoDerivGeneral m α f) t =
      f t - ∑ k ∈ Finset.range m,
        iteratedDerivWithin k f (Set.Icc 0 T) 0 * t ^ k / (k.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hα_pos : 0 < α := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    linarith
  have h_congr_m : EqOn (iteratedDeriv m f) (iteratedDerivWithin m f (Set.Icc 0 T)) (Set.Ioo 0 T) :=
    fun x hx ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
      (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)) ⟨hx.1.le, hx.2.le⟩).symm
  rcases eq_or_lt_of_le hα_hi with rfl | hα_lt
  · have hcongr : EqOn (caputoDerivGeneral m (m : ℝ) f)
        (iteratedDerivWithin m f (Set.Icc 0 T)) (Set.Ioo 0 t) := fun x hx ↦ by
      rw [caputoDerivGeneral_self]
      exact h_congr_m ⟨hx.1, hx.2.trans_le ht.2⟩
    rw [MeasureTheory.riemannLiouvilleIntegral_congr hcongr]
    exact riemannLiouvilleIntegral_nat_iteratedDerivWithin hm hT hf ht
  · have hma_pos : 0 < (m : ℝ) - α := sub_pos.mpr hα_lt
    have hg_cont : ContinuousOn (iteratedDerivWithin m f (Set.Icc 0 T)) (Set.Icc 0 T) :=
      hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
    have hcongr : EqOn (caputoDerivGeneral m α f)
        (MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - α) 0
          (iteratedDerivWithin m f (Set.Icc 0 T))) (Set.Ioo 0 t) := by
      intro x hx
      rw [caputoDerivGeneral_of_ne hα_lt.ne, MeasureTheory.caputoDerivOrder_def]
      exact MeasureTheory.riemannLiouvilleIntegral_congr
        (h_congr_m.mono (Ioo_subset_Ioo_right (hx.2.le.trans ht.2)))
    rw [MeasureTheory.riemannLiouvilleIntegral_congr hcongr,
      MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos hma_pos hg_cont ht,
      add_sub_cancel]
    exact riemannLiouvilleIntegral_nat_iteratedDerivWithin hm hT hf ht

/-- General $m$-th order Caputo–Volterra right-inverse anchored at $0$: for $1 \le m$,
$m - 1 < \alpha \le m$, $T > 0$, $f \in C^m(\mathbb{R})$, and $t \in [0, T]$,
$(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha f))(t) =
f(t) - \sum_{k=0}^{m-1} f^{(k)}(0) \frac{t^k}{k!}$. -/
theorem riemannLiouvilleIntegral_caputoDerivGeneral {m : ℕ} {α T t : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hα_lo : (m - 1 : ℝ) < α) (hα_hi : α ≤ (m : ℝ)) (hT : 0 < T)
    (hf : ContDiff ℝ m f) (ht : t ∈ Set.Icc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoDerivGeneral m α f) t =
      f t - ∑ k ∈ Finset.range m, iteratedDeriv k f 0 * t ^ k / (k.factorial : ℝ) := by
  rw [riemannLiouvilleIntegral_caputoDerivGeneral_within hm hα_lo hα_hi hT hf.contDiffOn ht]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : (k : ℕ∞ω) ≤ m := by
    exact_mod_cast (Finset.mem_range.mp hk).le
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
    (hf.contDiffAt.of_le hk_le) ⟨le_rfl, hT.le⟩]

/-- Power series expansion of the one-parameter Mittag-Leffler function $E_\alpha(t) =
\sum_{n=0}^\infty \frac{t^n}{\Gamma(\alpha n + 1)}$ for $\alpha > 0$. -/
theorem mittagLefflerOne_eq_tsum {α t : ℝ} (hα : 0 < α) :
    Real.mittagLefflerOne α t = ∑' n : ℕ, t ^ n / Real.Gamma (α * n + 1) := by
  rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 t).tsum_eq]

/-- Origin evaluation $E_\alpha(0) = 1$ for the one-parameter Mittag-Leffler function. -/
theorem mittagLefflerOne_zero_eval (α : ℝ) : Real.mittagLefflerOne α 0 = 1 :=
  Real.mittagLefflerOne_zero α

/-- Multinomial coefficient factorial formula
$(k; l_1, \dots, l_n) = \frac{(l_1 + \cdots + l_n)!}{l_1! \cdots l_n!}$ for Mathlib's
`Nat.multinomial Finset.univ l`. -/
theorem multinomial_eq_factorial_div {n : ℕ} (l : Fin n → ℕ) :
    Nat.multinomial Finset.univ l = (∑ j, l j).factorial / ∏ j, (l j).factorial := by
  have hpos : 0 < ∏ j : Fin n, (l j).factorial :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos (l j)
  rw [← Nat.multinomial_spec, Nat.mul_div_cancel_left _ hpos]

/-- Multi-parameter Mittag-Leffler function
$E_{(\alpha_1, \dots, \alpha_n), \beta}(z_1, \dots, z_n)$ anchored to the shared library carrier
`Real.multiMittagLeffler`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev multiMittagLeffler {n : ℕ} (α : Fin n → ℝ) (β : ℝ) (z : Fin n → ℝ) : ℝ :=
  Real.multiMittagLeffler α β z

/-- Series representation of the multi-parameter Mittag-Leffler function matching Definition 2.4:
$E_{(\alpha_1, \dots, \alpha_n), \beta}(z_1, \dots, z_n) =
\sum_{k=0}^\infty \sum_{l_1 + \cdots + l_n = k} (k; l_1, \dots, l_n)
\frac{\prod_{j=1}^n z_j^{l_j}}{\Gamma(\beta + \sum_{j=1}^n \alpha_j l_j)}$. -/
theorem multiMittagLeffler_eq_tsum {n : ℕ} (α : Fin n → ℝ) (β : ℝ) (z : Fin n → ℝ) :
    multiMittagLeffler α β z =
      ∑' k : ℕ, ∑ l ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ l : ℝ) * (∏ j, z j ^ l j) /
          Real.Gamma (β + ∑ j, α j * l j) :=
  Real.multiMittagLeffler_eq_tsum α β z

/-- Origin value $E_{(\alpha_1, \dots, \alpha_n), \beta}(0) = \Gamma(\beta)^{-1}$. -/
theorem multiMittagLeffler_zero {n : ℕ} (α : Fin n → ℝ) (β : ℝ) :
    multiMittagLeffler α β 0 = (Real.Gamma β)⁻¹ :=
  Real.multiMittagLeffler_zero α β

/-! ### Section 3: Proportional-Delay IVP and Volterra Integral Equivalence -/

/-- The rectangle $R = \{(t, u, v) \in \mathbb{R}^3 \mid |t| \le a,\ |u - y_0| \le b,\
|v - y_0| \le b\}$ on which the right-hand side $f(t, y(t), y(qt))$ is defined. -/
@[expose, nolint defsWithUnderscore]
def propDelayRect (a b y₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ a ∧ |p.2.1 - y₀| ≤ b ∧ |p.2.2 - y₀| ≤ b}

/-- Membership characterization for `propDelayRect`. -/
@[simp, grind =] theorem mem_propDelayRect_iff {a b y₀ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ propDelayRect a b y₀ ↔ |p.1| ≤ a ∧ |p.2.1 - y₀| ≤ b ∧ |p.2.2 - y₀| ≤ b :=
  Iff.rfl

/-- The rectangle `propDelayRect a b y₀` is closed in $\mathbb{R}^3$. -/
theorem isClosed_propDelayRect (a b y₀ : ℝ) : IsClosed (propDelayRect a b y₀) := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ | |p.1| ≤ a} :=
    isClosed_le (continuous_abs.comp continuous_fst) continuous_const
  have h2 : IsClosed {p : ℝ × ℝ × ℝ | |p.2.1 - y₀| ≤ b} :=
    isClosed_le (continuous_abs.comp ((continuous_fst.comp continuous_snd).sub continuous_const))
      continuous_const
  have h3 : IsClosed {p : ℝ × ℝ × ℝ | |p.2.2 - y₀| ≤ b} :=
    isClosed_le (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub continuous_const))
      continuous_const
  exact h1.inter (h2.inter h3)

/-- Predicate asserting that $\phi : \mathbb{R} \to \mathbb{R}$ solves the proportional-delay
initial value problem $y'(t) = f(t, y(t), y(qt))$, $y(0) = y_0$ on $I \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsPropDelayIVPSolOn (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ φ 0 = y₀ ∧ ContinuousOn φ I ∧
    ∀ t ∈ I, HasDerivWithinAt φ (f t (φ t) (φ (q * t))) I t

/-- Unfolding equivalence for `IsPropDelayIVPSolOn`. -/
lemma isPropDelayIVPSolOn_iff {f : ℝ → ℝ → ℝ → ℝ} {q y₀ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    IsPropDelayIVPSolOn f q y₀ I φ ↔
      0 ∈ I ∧ φ 0 = y₀ ∧ ContinuousOn φ I ∧
        ∀ t ∈ I, HasDerivWithinAt φ (f t (φ t) (φ (q * t))) I t :=
  Iff.rfl

/-- Predicate asserting that $\phi : \mathbb{R} \to \mathbb{R}$ solves the Volterra integral
equation $y(t) = y_0 + \int_0^t f(x, y(x), y(qx))\,\mathrm{d}x$ on $I \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsPropDelayIntegralSolOn (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ ContinuousOn φ I ∧
    ∀ t ∈ I, φ t = y₀ + ∫ x in (0 : ℝ)..t, f x (φ x) (φ (q * x))

/-- Unfolding equivalence for `IsPropDelayIntegralSolOn`. -/
lemma isPropDelayIntegralSolOn_iff {f : ℝ → ℝ → ℝ → ℝ} {q y₀ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    IsPropDelayIntegralSolOn f q y₀ I φ ↔
      0 ∈ I ∧ ContinuousOn φ I ∧
        ∀ t ∈ I, φ t = y₀ + ∫ x in (0 : ℝ)..t, f x (φ x) (φ (q * x)) :=
  Iff.rfl

private lemma mul_mem_Icc_of_mem_zero {c d q t : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : t ∈ Set.Icc c d) : q * t ∈ Set.Icc c d :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

private lemma mul_mem_Icc_neg_self {T q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : t ∈ Set.Icc (-T) T) : q * t ∈ Set.Icc (-T) T :=
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  mul_mem_Icc_of_mem_zero (by linarith) hT hq0 hq1 ht

private lemma continuousOn_propDelay_rhs {a b T q y₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc (-T) T, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀)
    (hφ : ContinuousOn φ (Set.Icc (-T) T)) :
    ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc (-T) T) := by
  have hq_cont : ContinuousOn (fun x ↦ φ (q * x)) (Set.Icc (-T) T) :=
    hφ.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx ↦ mul_mem_Icc_neg_self hq0 hq1 hx
  exact hf.comp (continuousOn_id.prodMk (hφ.prodMk hq_cont)) hφR

private lemma hasDerivWithinAt_integral_Icc_of_mem_zero {c d : ℝ} {g : ℝ → ℝ}
    (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < d) (hg : ContinuousOn g (Set.Icc c d))
    {t : ℝ} (ht : t ∈ Set.Icc c d) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..s, g x) (g t) (Set.Icc c d) t := by
  have h0 : (0 : ℝ) ∈ Set.Icc c d := ⟨hc, hd⟩
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
  rcases eq_or_lt_of_le ht.1 with h_eq1 | hlt1
  · rw [← h_eq1] at hint ⊢
    have hnhds : Set.Ioo c d ∈ 𝓝[Set.Ioi c] c :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds hcd)
    have hc_oi : ContinuousWithinAt g (Set.Ioi c) c :=
      ((hg c ⟨le_rfl, hcd.le⟩).mono Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hnhds
    have hsm : StronglyMeasurableAtFilter g (𝓝[Set.Ioi c] c) :=
      ⟨Set.Ioo c d, hnhds, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint hsm hc_oi).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with h_eq2 | hlt2
    · rw [h_eq2] at hint ⊢
      have hnhds : Set.Icc c d ∈ 𝓝[Set.Iic d] d :=
        mem_nhdsWithin.mpr ⟨Set.Ioi c, isOpen_Ioi, hcd, fun x hx ↦ ⟨hx.1.le, hx.2⟩⟩
      have hc_ic : ContinuousWithinAt g (Set.Iic d) d :=
        (hg d ⟨hcd.le, le_rfl⟩).mono_of_mem_nhdsWithin hnhds
      have hsm : StronglyMeasurableAtFilter g (𝓝[Set.Iic d] d) :=
        ⟨Set.Icc c d, hnhds, hg.aestronglyMeasurable measurableSet_Icc⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint hsm hc_ic).mono
        Icc_subset_Iic_self
    · have hnhds : Set.Icc c d ∈ 𝓝 t := Icc_mem_nhds hlt1 hlt2
      have hsm : StronglyMeasurableAtFilter g (𝓝 t) :=
        ⟨Set.Icc c d, hnhds, hg.aestronglyMeasurable measurableSet_Icc⟩
      exact (intervalIntegral.integral_hasDerivAt_right hint hsm
        ((hg t ht).continuousAt hnhds)).hasDerivWithinAt

private lemma isPropDelayIVPSolOn_iff_integral_Icc_aux {c d q y₀ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < d)
    (hcont : ContinuousOn φ (Set.Icc c d) →
      ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc c d)) :
    IsPropDelayIVPSolOn f q y₀ (Set.Icc c d) φ ↔
      IsPropDelayIntegralSolOn f q y₀ (Set.Icc c d) φ := by
  let I := Set.Icc c d
  let g : ℝ → ℝ := fun x ↦ f x (φ x) (φ (q * x))
  have h0 : (0 : ℝ) ∈ I := ⟨hc, hd⟩
  constructor
  · rintro ⟨_, hφ0, hφ_cont, hderiv⟩
    have hg_cont : ContinuousOn g I := hcont hφ_cont
    refine ⟨h0, hφ_cont, fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · have hint : IntervalIntegrable g volume 0 t :=
        (hg_cont.mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
      have hsub : Set.Icc 0 t ⊆ I := Icc_subset_Icc h0.1 ht.2
      have hderiv_oo : ∀ x ∈ Set.Ioo 0 t, HasDerivAt φ (g x) x := fun x hx ↦
        (hderiv x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
          (Icc_mem_nhds (h0.1.trans_lt hx.1) (hx.2.trans_le ht.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 (hφ_cont.mono hsub)
        hderiv_oo hint
      linarith
    · have hint : IntervalIntegrable g volume t 0 :=
        (hg_cont.mono (Set.uIcc_subset_Icc ht h0)).intervalIntegrable
      have hsub : Set.Icc t 0 ⊆ I := Icc_subset_Icc ht.1 h0.2
      have hderiv_oo : ∀ x ∈ Set.Ioo t 0, HasDerivAt φ (g x) x := fun x hx ↦
        (hderiv x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
          (Icc_mem_nhds (ht.1.trans_lt hx.1) (hx.2.trans_le h0.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 (hφ_cont.mono hsub)
        hderiv_oo hint
      rw [intervalIntegral.integral_symm t 0, hftc]
      linarith
  · rintro ⟨_, hφ_cont, hint_eq⟩
    have hg_cont : ContinuousOn g I := hcont hφ_cont
    refine ⟨h0, ?_, hφ_cont, fun t ht ↦ ?_⟩
    · simpa using hint_eq 0 h0
    · have hd' := (hasDerivWithinAt_integral_Icc_of_mem_zero hc hd hcd hg_cont ht).const_add y₀
      exact hd'.congr (fun s hs ↦ hint_eq s hs) (hint_eq t ht)

/-- Equivalence between the proportional-delay initial value problem and the corresponding
Volterra integral equation on $[-T, T]$ when $f$ is continuous on a rectangle containing the
trajectory. -/
theorem isPropDelayIVPSolOn_iff_integral_Icc_of_rect {a b T q y₀ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc (-T) T, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀) :
    IsPropDelayIVPSolOn f q y₀ (Set.Icc (-T) T) φ ↔
      IsPropDelayIntegralSolOn f q y₀ (Set.Icc (-T) T) φ :=
  isPropDelayIVPSolOn_iff_integral_Icc_aux (by linarith) hT.le (by linarith)
    (continuousOn_propDelay_rhs hq0.le hq1.le hf hφR)

/-- Equivalence between the proportional-delay initial value problem and the corresponding
Volterra integral equation on any nondegenerate closed interval $[c, d]$ containing $0$ for
globally continuous $f$. -/
theorem isPropDelayIVPSolOn_iff_integral_Icc_of_mem_zero {c d q y₀ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < d) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    IsPropDelayIVPSolOn f q y₀ (Set.Icc c d) φ ↔
      IsPropDelayIntegralSolOn f q y₀ (Set.Icc c d) φ :=
  isPropDelayIVPSolOn_iff_integral_Icc_aux hc hd hcd fun hφ ↦
    hf.comp_continuousOn (continuousOn_id.prodMk (hφ.prodMk
      (hφ.comp (continuous_const.mul continuous_id).continuousOn
        fun _ hx ↦ mul_mem_Icc_of_mem_zero hc hd hq0.le hq1.le hx)))

/-- Equivalence between the proportional-delay initial value problem and the corresponding
Volterra integral equation on $[-T, T]$ for globally continuous $f$. -/
theorem isPropDelayIVPSolOn_iff_integral_Icc {T q y₀ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    IsPropDelayIVPSolOn f q y₀ (Set.Icc (-T) T) φ ↔
      IsPropDelayIntegralSolOn f q y₀ (Set.Icc (-T) T) φ :=
  isPropDelayIVPSolOn_iff_integral_Icc_of_mem_zero (by linarith) hT.le (by linarith) hq0 hq1 hf

/-! ### Section 4: Successive Approximations and Picard–Lindelöf Existence and Uniqueness -/

/-- Successive approximation sequence $\phi_k$ defined by $\phi_0(t) = y_0$ and
$\phi_{k+1}(t) = y_0 + \int_0^t f(x, \phi_k(x), \phi_k(qx))\,\mathrm{d}x$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def propDelayApprox (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => y₀
  | k + 1, t =>
      y₀ + ∫ x in (0 : ℝ)..t, f x (propDelayApprox f q y₀ k x) (propDelayApprox f q y₀ k (q * x))

/-- Base step $\phi_0(t) = y_0$ of `propDelayApprox`. -/
@[simp, grind =] theorem propDelayApprox_zero (f : ℝ → ℝ → ℝ → ℝ) (q y₀ t : ℝ) :
    propDelayApprox f q y₀ 0 t = y₀ :=
  rfl

/-- Recursive step $\phi_{k+1}(t) = y_0 + \int_0^t f(x, \phi_k(x), \phi_k(qx))\,\mathrm{d}x$
of `propDelayApprox`. -/
theorem propDelayApprox_succ (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) (k : ℕ) (t : ℝ) :
    propDelayApprox f q y₀ (k + 1) t =
      y₀ + ∫ x in (0 : ℝ)..t, f x (propDelayApprox f q y₀ k x) (propDelayApprox f q y₀ k (q * x)) :=
  rfl

/-- Every successive approximation satisfies $\phi_k(0) = y_0$. -/
@[simp, grind =] theorem propDelayApprox_at_zero (f : ℝ → ℝ → ℝ → ℝ) (q y₀ : ℝ) (k : ℕ) :
    propDelayApprox f q y₀ k 0 = y₀ := by
  cases k with
  | zero => rfl
  | succ k => simp [propDelayApprox_succ]

/-- Continuity and rectangle invariance of the successive approximations $\phi_k$ on
$[-\zeta, \zeta]$ where $\zeta = \min\{a, b / M\}$. -/
theorem propDelayApprox_continuousOn_and_bounds {a b M q y₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M) (k : ℕ) :
    let ζ := min a (b / M)
    ContinuousOn (propDelayApprox f q y₀ k) (Set.Icc (-ζ) ζ) ∧
      (∀ t ∈ Set.Icc (-ζ) ζ,
        (t, propDelayApprox f q y₀ k t, propDelayApprox f q y₀ k (q * t)) ∈ propDelayRect a b y₀) ∧
      (∀ t ∈ Set.Icc (-ζ) ζ, |propDelayApprox f q y₀ k t - y₀| ≤ M * |t|) ∧
      (∀ t ∈ Set.Icc (-ζ) ζ, |propDelayApprox f q y₀ k (q * t) - y₀| ≤ M * |t|) := by
  dsimp only
  set ζ := min a (b / M)
  have hζ : 0 < ζ := lt_min ha (div_pos hb hM)
  have hζ_a : ζ ≤ a := min_le_left _ _
  have hζ_b : M * ζ ≤ b := (le_div_iff₀' hM).mp (min_le_right _ _)
  have h0 : (0 : ℝ) ∈ Set.Icc (-ζ) ζ := ⟨by linarith, by linarith⟩
  induction k with
  | zero =>
    refine ⟨continuousOn_const, fun t ht ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · refine ⟨(abs_le.mpr ht).trans hζ_a, ?_, ?_⟩ <;> simp [hb.le]
    · simp only [propDelayApprox_zero, sub_self, abs_zero]
      positivity
    · simp only [propDelayApprox_zero, sub_self, abs_zero]
      positivity
  | succ k ih =>
    obtain ⟨hk_cont, hk_rect, _, _⟩ := ih
    let g : ℝ → ℝ := fun x ↦ f x (propDelayApprox f q y₀ k x) (propDelayApprox f q y₀ k (q * x))
    have hg_cont : ContinuousOn g (Set.Icc (-ζ) ζ) :=
      continuousOn_propDelay_rhs hq0.le hq1.le hf hk_rect hk_cont
    have hint_cont : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (Set.Icc (-ζ) ζ) := by
      have hint_icc : IntegrableOn g (Set.uIcc (-ζ) ζ) volume := by
        rw [uIcc_of_le (by linarith)]
        exact hg_cont.integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_icc
      rw [uIcc_of_le (by linarith : -ζ ≤ ζ)] at hprim
      refine ((continuousOn_const (c := ∫ x in (0 : ℝ)..(-ζ), g x)).add hprim).congr fun t ht ↦ ?_
      dsimp only [Pi.add_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.mono (Set.uIcc_subset_Icc h0 ⟨le_rfl, by linarith⟩)).intervalIntegrable
        (hg_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ht)).intervalIntegrable]
    have h_bound1 : ∀ t ∈ Set.Icc (-ζ) ζ, |propDelayApprox f q y₀ (k + 1) t - y₀| ≤ M * |t| := by
      intro t ht
      rw [propDelayApprox_succ, add_sub_cancel_left]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ f x (propDelayApprox f q y₀ k x) (propDelayApprox f q y₀ k (q * x)))
        (a := 0) (b := t) (C := M) fun x hx ↦ ?_
      · simpa [Real.norm_eq_abs, sub_zero] using hnorm
      · have hxI : x ∈ Set.Icc (-ζ) ζ := uIcc_subset_Icc h0 ht (Ioc_subset_Icc_self hx)
        simpa [Real.norm_eq_abs] using hM_bound _ (hk_rect x hxI)
    have h_bound2 : ∀ t ∈ Set.Icc (-ζ) ζ,
        |propDelayApprox f q y₀ (k + 1) (q * t) - y₀| ≤ M * |t| := by
      intro t ht
      have hqt : q * t ∈ Set.Icc (-ζ) ζ := mul_mem_Icc_neg_self hq0.le hq1.le ht
      calc |propDelayApprox f q y₀ (k + 1) (q * t) - y₀|
          ≤ M * |q * t| := h_bound1 (q * t) hqt
        _ = M * (q * |t|) := by rw [abs_mul, abs_of_pos hq0]
        _ ≤ M * (1 * |t|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1.le (abs_nonneg t)) hM.le
        _ = M * |t| := by ring
    refine ⟨continuousOn_const.add hint_cont, fun t ht ↦ ?_, h_bound1, h_bound2⟩
    have hMt_b : M * |t| ≤ b :=
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM.le).trans hζ_b
    exact ⟨(abs_le.mpr ht).trans hζ_a, (h_bound1 t ht).trans hMt_b, (h_bound2 t ht).trans hMt_b⟩

private lemma abs_integral_le_of_abs_le_const_mul_abs_pow (h : ℝ → ℝ) {C t : ℝ} {k : ℕ}
    (hh : ∀ x ∈ Set.uIcc 0 t, |h x| ≤ C * |x| ^ k) :
    |∫ x in (0 : ℝ)..t, h x| ≤ C * |t| ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rcases le_total 0 t with ht | ht
  · have hbound : ∀ x ∈ Set.Ioc 0 t, ‖h x‖ ≤ C * x ^ k := by
      intro x hx
      rw [Real.norm_eq_abs]
      calc |h x| ≤ C * |x| ^ k := hh x (uIcc_of_le ht ▸ Ioc_subset_Icc_self hx)
        _ = C * x ^ k := by rw [abs_of_nonneg hx.1.le]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
      (Eventually.of_forall hbound)
      (((continuous_id.pow k).const_mul C).intervalIntegrable 0 t)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero, ← mul_div_assoc] at hnorm
    rwa [abs_of_nonneg ht, Nat.cast_add_one]
  · rw [intervalIntegral.integral_symm t 0, abs_neg]
    have hbound : ∀ x ∈ Set.Ioc t 0, ‖h x‖ ≤ C * (-x) ^ k := by
      intro x hx
      rw [Real.norm_eq_abs]
      calc |h x| ≤ C * |x| ^ k := hh x (uIcc_of_ge ht ▸ Ioc_subset_Icc_self hx)
        _ = C * (-x) ^ k := by rw [abs_of_nonpos hx.2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
      (Eventually.of_forall hbound)
      (((continuous_id.neg.pow k).const_mul C).intervalIntegrable t 0)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun u : ℝ ↦ u ^ k), neg_zero, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero, ← mul_div_assoc] at hnorm
    rwa [abs_of_nonpos ht, Nat.cast_add_one]

/-- Factorial step bound for successive approximations under a two-variable Lipschitz condition:
for $n \ge 1$ and $t \in [-\zeta, \zeta]$,
$|\phi_n(t) - \phi_{n-1}(t)| \le M (L_1 + L_2)^{n-1} |t|^n / n!$. -/
theorem propDelayApprox_step_bound {a b M q y₀ L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|)
    {n : ℕ} (hn : 1 ≤ n) :
    let ζ := min a (b / M)
    ∀ t ∈ Set.Icc (-ζ) ζ,
      |propDelayApprox f q y₀ n t - propDelayApprox f q y₀ (n - 1) t| ≤
        M * (L₁ + L₂) ^ (n - 1) * |t| ^ n / (n.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  dsimp only
  set ζ := min a (b / M)
  have hζ : 0 < ζ := lt_min ha (div_pos hb hM)
  have h0 : (0 : ℝ) ∈ Set.Icc (-ζ) ζ := ⟨by linarith, by linarith⟩
  have h2 := fun k ↦ propDelayApprox_continuousOn_and_bounds (f := f) (q := q) (y₀ := y₀)
    ha hb hM hq0 hq1 hf hM_bound k
  induction m with
  | zero =>
    intro t ht
    simpa using (h2 1).2.2.1 t ht
  | succ m ih =>
    intro t ht
    simp only [Nat.succ_sub_one] at ih ⊢
    rw [propDelayApprox_succ, propDelayApprox_succ, add_sub_add_left_eq_sub]
    let g₁ : ℝ → ℝ := fun x ↦
      f x (propDelayApprox f q y₀ (m + 1) x) (propDelayApprox f q y₀ (m + 1) (q * x))
    let g₀ : ℝ → ℝ := fun x ↦
      f x (propDelayApprox f q y₀ m x) (propDelayApprox f q y₀ m (q * x))
    have hg₁_int : IntervalIntegrable g₁ volume 0 t :=
      ((continuousOn_propDelay_rhs hq0.le hq1.le hf (h2 (m + 1)).2.1
        (h2 (m + 1)).1).mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
    have hg₀_int : IntervalIntegrable g₀ volume 0 t :=
      ((continuousOn_propDelay_rhs hq0.le hq1.le hf (h2 m).2.1
        (h2 m).1).mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
    rw [← intervalIntegral.integral_sub hg₁_int hg₀_int]
    let C : ℝ := M * (L₁ + L₂) ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hstep := abs_integral_le_of_abs_le_const_mul_abs_pow
      (g₁ - g₀) (C := C) (t := t) (k := m + 1) fun x hx ↦ ?_
    · refine hstep.trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [C]
      simp only [pow_succ]
      ring
    · have hxI : x ∈ Set.Icc (-ζ) ζ := uIcc_subset_Icc h0 ht hx
      have hqxI : q * x ∈ Set.Icc (-ζ) ζ := mul_mem_Icc_neg_self hq0.le hq1.le hxI
      have hlip_x := hLip x _ _ _ _ ((h2 (m + 1)).2.1 x hxI) ((h2 m).2.1 x hxI)
      have ih_x := ih x hxI
      have ih_qx : |propDelayApprox f q y₀ (m + 1) (q * x) - propDelayApprox f q y₀ m (q * x)| ≤
          M * (L₁ + L₂) ^ m * |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        refine (ih (q * x) hqxI).trans ?_
        rw [abs_mul, abs_of_pos hq0]
        gcongr
        exact mul_le_of_le_one_left (abs_nonneg x) hq1.le
      calc |g₁ x - g₀ x|
          ≤ L₁ * |propDelayApprox f q y₀ (m + 1) x - propDelayApprox f q y₀ m x| +
              L₂ * |propDelayApprox f q y₀ (m + 1) (q * x) - propDelayApprox f q y₀ m (q * x)| :=
            hlip_x
        _ ≤ L₁ * (M * (L₁ + L₂) ^ m * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) +
              L₂ * (M * (L₁ + L₂) ^ m * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
            gcongr
        _ = C * |x| ^ (m + 1) := by
            dsimp only [C]
            rw [pow_succ]
            ring

/-- Uniform convergence of the successive approximations $\phi_k$ on $[-\zeta, \zeta]$ via the
Weierstrass M-test. -/
theorem tendstoUniformlyOn_propDelayApprox {a b M q y₀ L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|) :
    let ζ := min a (b / M)
    ∃ φ : ℝ → ℝ, TendstoUniformlyOn (propDelayApprox f q y₀) φ atTop (Set.Icc (-ζ) ζ) := by
  dsimp only
  set ζ := min a (b / M)
  have hζ : 0 < ζ := lt_min ha (div_pos hb hM)
  let u : ℕ → ℝ → ℝ := fun n t ↦
    propDelayApprox f q y₀ (n + 1) t - propDelayApprox f q y₀ n t
  let bound : ℕ → ℝ := fun n ↦
    M * ζ * (((L₁ + L₂) * ζ) ^ n / (n.factorial : ℝ))
  have hbound_le : ∀ n : ℕ, ∀ t ∈ Set.Icc (-ζ) ζ, ‖u n t‖ ≤ bound n := by
    intro n t ht
    have hstep := propDelayApprox_step_bound (f := f) (q := q) (y₀ := y₀)
      ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip (Nat.succ_pos n) t ht
    simp only [Nat.succ_sub_one] at hstep
    rw [Real.norm_eq_abs]
    have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hpow : |t| ^ (n + 1) ≤ ζ ^ (n + 1) :=
      pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) (n + 1)
    calc |u n t|
        ≤ M * (L₁ + L₂) ^ n * |t| ^ (n + 1) / ((n + 1).factorial : ℝ) := hstep
      _ ≤ M * (L₁ + L₂) ^ n * ζ ^ (n + 1) / (n.factorial : ℝ) := by gcongr
      _ = bound n := by
          dsimp only [bound]
          rw [mul_pow, pow_succ]
          ring
  have hsum_bound : Summable bound :=
    (Real.summable_pow_div_factorial ((L₁ + L₂) * ζ)).mul_left (M * ζ)
  have hsum_u : ∀ t ∈ Set.Icc (-ζ) ζ, Summable (fun n ↦ u n t) := fun t ht ↦
    Summable.of_norm_bounded hsum_bound fun n ↦ hbound_le n t ht
  refine ⟨fun t ↦ y₀ + ∑' n : ℕ, u n t, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ ∑' m : ℕ, bound (m + k)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (∑' n : ℕ, bound n) - ∑ n ∈ Finset.range k, bound n)
        atTop (𝓝 ((∑' n : ℕ, bound n) - ∑' n : ℕ, bound n)) :=
      tendsto_const_nhds.sub hsum_bound.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    refine hlim.congr fun k ↦ ?_
    linarith [hsum_bound.sum_add_tsum_nat_add k]
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk t ht
  have htel : y₀ + ∑ n ∈ Finset.range k, u n t = propDelayApprox f q y₀ k t := by
    rw [Finset.sum_range_sub (fun n ↦ propDelayApprox f q y₀ n t) k, propDelayApprox_zero]
    ring
  rw [← htel, Real.dist_eq, add_sub_add_left_eq_sub, ← (hsum_u t ht).sum_add_tsum_nat_add k,
    add_sub_cancel_left]
  calc |∑' m : ℕ, u (m + k) t|
      ≤ ∑' m : ℕ, bound (m + k) :=
        tsum_of_norm_bounded ((hsum_bound.comp_injective (add_left_injective k)).hasSum)
          fun m ↦ hbound_le (m + k) t ht
    _ < ε := hk

/-- Error bound between any solution $\psi$ staying in $R$ and the $k$-th successive
approximation $\phi_k$ on $[-\zeta, \zeta]$. -/
theorem propDelayApprox_sub_sol_bound {a b M q y₀ L₁ L₂ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|)
    (hψ : IsPropDelayIVPSolOn f q y₀ (Set.Icc (-(min a (b / M))) (min a (b / M))) ψ)
    (hψR : ∀ t ∈ Set.Icc (-(min a (b / M))) (min a (b / M)),
      (t, ψ t, ψ (q * t)) ∈ propDelayRect a b y₀) (k : ℕ) :
    let ζ := min a (b / M)
    ∀ t ∈ Set.Icc (-ζ) ζ,
      |ψ t - propDelayApprox f q y₀ k t| ≤ b * (L₁ + L₂) ^ k * |t| ^ k / (k.factorial : ℝ) := by
  dsimp only
  set ζ := min a (b / M)
  have hζ : 0 < ζ := lt_min ha (div_pos hb hM)
  have h0 : (0 : ℝ) ∈ Set.Icc (-ζ) ζ := ⟨by linarith, by linarith⟩
  have hint_sol := (isPropDelayIVPSolOn_iff_integral_Icc_of_rect hζ hq0 hq1 hf hψR).mp hψ
  have h2 := fun m ↦ propDelayApprox_continuousOn_and_bounds (f := f) (q := q) (y₀ := y₀)
    ha hb hM hq0 hq1 hf hM_bound m
  induction k with
  | zero =>
    intro t ht
    simpa [propDelayApprox_zero] using (hψR t ht).2.1
  | succ k ih =>
    intro t ht
    rw [hint_sol.2.2 t ht, propDelayApprox_succ, add_sub_add_left_eq_sub]
    let gψ : ℝ → ℝ := fun x ↦ f x (ψ x) (ψ (q * x))
    let gk : ℝ → ℝ := fun x ↦
      f x (propDelayApprox f q y₀ k x) (propDelayApprox f q y₀ k (q * x))
    have hgψ_int : IntervalIntegrable gψ volume 0 t :=
      ((continuousOn_propDelay_rhs hq0.le hq1.le hf hψR
        hint_sol.2.1).mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
    have hgk_int : IntervalIntegrable gk volume 0 t :=
      ((continuousOn_propDelay_rhs hq0.le hq1.le hf (h2 k).2.1
        (h2 k).1).mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
    rw [← intervalIntegral.integral_sub hgψ_int hgk_int]
    let C : ℝ := b * (L₁ + L₂) ^ (k + 1) / (k.factorial : ℝ)
    have hstep := abs_integral_le_of_abs_le_const_mul_abs_pow (gψ - gk) (C := C) (t := t) (k := k)
      fun x hx ↦ ?_
    · refine hstep.trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [C]
      ring
    · have hxI : x ∈ Set.Icc (-ζ) ζ := uIcc_subset_Icc h0 ht hx
      have hqxI : q * x ∈ Set.Icc (-ζ) ζ := mul_mem_Icc_neg_self hq0.le hq1.le hxI
      have hlip_x := hLip x _ _ _ _ (hψR x hxI) ((h2 k).2.1 x hxI)
      have ih_x := ih x hxI
      have ih_qx : |ψ (q * x) - propDelayApprox f q y₀ k (q * x)| ≤
          b * (L₁ + L₂) ^ k * |x| ^ k / (k.factorial : ℝ) := by
        refine (ih (q * x) hqxI).trans ?_
        rw [abs_mul, abs_of_pos hq0]
        gcongr
        exact mul_le_of_le_one_left (abs_nonneg x) hq1.le
      calc |gψ x - gk x|
          ≤ L₁ * |ψ x - propDelayApprox f q y₀ k x| +
              L₂ * |ψ (q * x) - propDelayApprox f q y₀ k (q * x)| := hlip_x
        _ ≤ L₁ * (b * (L₁ + L₂) ^ k * |x| ^ k / (k.factorial : ℝ)) +
              L₂ * (b * (L₁ + L₂) ^ k * |x| ^ k / (k.factorial : ℝ)) := by gcongr
        _ = C * |x| ^ k := by
            dsimp only [C]
            rw [pow_succ]
            ring

/-- **Picard–Lindelöf Existence and Uniqueness Theorem for Proportional-Delay ODEs**:
under continuity, boundedness by $M$, and Lipschitz continuity in the state and delayed-state
variables on $R = \{|t| \le a,\ |u - y_0| \le b,\ |v - y_0| \le b\}$, the successive
approximations $\phi_k$ converge uniformly on $[-\zeta, \zeta]$ ($\zeta = \min\{a, b / M\}$) to a
unique solution $\phi$ of $y'(t) = f(t, y(t), y(qt))$, $y(0) = y_0$ on $[-\zeta, \zeta]$ whose
graph remains in $R$. -/
theorem existsUnique_propDelayIVPSolOn_of_lipschitz {a b M q y₀ L₁ L₂ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (propDelayRect a b y₀))
    (hM_bound : ∀ p ∈ propDelayRect a b y₀, |f p.1 p.2.1 p.2.2| ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ propDelayRect a b y₀ → (t, u₂, v₂) ∈ propDelayRect a b y₀ →
        |f t u₁ v₁ - f t u₂ v₂| ≤ L₁ * |u₁ - u₂| + L₂ * |v₁ - v₂|) :
    let ζ := min a (b / M)
    ∃ φ : ℝ → ℝ,
      TendstoUniformlyOn (propDelayApprox f q y₀) φ atTop (Set.Icc (-ζ) ζ) ∧
      IsPropDelayIVPSolOn f q y₀ (Set.Icc (-ζ) ζ) φ ∧
      (∀ t ∈ Set.Icc (-ζ) ζ, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀) ∧
      ∀ ψ : ℝ → ℝ,
        IsPropDelayIVPSolOn f q y₀ (Set.Icc (-ζ) ζ) ψ →
        (∀ t ∈ Set.Icc (-ζ) ζ, (t, ψ t, ψ (q * t)) ∈ propDelayRect a b y₀) →
        Set.EqOn ψ φ (Set.Icc (-ζ) ζ) := by
  dsimp only
  set ζ := min a (b / M)
  have hζ : 0 < ζ := lt_min ha (div_pos hb hM)
  have h0 : (0 : ℝ) ∈ Set.Icc (-ζ) ζ := ⟨by linarith, by linarith⟩
  obtain ⟨φ, h_unif⟩ := tendstoUniformlyOn_propDelayApprox (f := f) (q := q) (y₀ := y₀)
    ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip
  have h2 := fun k ↦ propDelayApprox_continuousOn_and_bounds (f := f) (q := q) (y₀ := y₀)
    ha hb hM hq0 hq1 hf hM_bound k
  have hφ_cont : ContinuousOn φ (Set.Icc (-ζ) ζ) :=
    h_unif.continuousOn (Eventually.of_forall fun k ↦ (h2 k).1).frequently
  have hφR : ∀ t ∈ Set.Icc (-ζ) ζ, (t, φ t, φ (q * t)) ∈ propDelayRect a b y₀ := by
    intro t ht
    have hqt : q * t ∈ Set.Icc (-ζ) ζ := mul_mem_Icc_neg_self hq0.le hq1.le ht
    have htend_triple : Tendsto
        (fun k ↦ (t, propDelayApprox f q y₀ k t, propDelayApprox f q y₀ k (q * t)))
        atTop (𝓝 (t, φ t, φ (q * t))) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk ((h_unif.tendsto_at ht).prodMk (h_unif.tendsto_at hqt))
    exact (isClosed_propDelayRect a b y₀).mem_of_tendsto htend_triple
      (Eventually.of_forall fun k ↦ (h2 k).2.1 t ht)
  have hφ_int : IsPropDelayIntegralSolOn f q y₀ (Set.Icc (-ζ) ζ) φ := by
    refine ⟨h0, hφ_cont, fun t ht ↦ ?_⟩
    let g : ℝ → ℝ := fun x ↦ f x (φ x) (φ (q * x))
    let gk : ℕ → ℝ → ℝ := fun k x ↦
      f x (propDelayApprox f q y₀ k x) (propDelayApprox f q y₀ k (q * x))
    have hg_int : IntervalIntegrable g volume 0 t :=
      ((continuousOn_propDelay_rhs hq0.le hq1.le hf hφR
        hφ_cont).mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
    have hgk_int : ∀ k, IntervalIntegrable (gk k) volume 0 t := fun k ↦
      ((continuousOn_propDelay_rhs hq0.le hq1.le hf (h2 k).2.1
        (h2 k).1).mono (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
    have htend_lhs : Tendsto (fun k ↦ propDelayApprox f q y₀ (k + 1) t) atTop (𝓝 (φ t)) :=
      (h_unif.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
    have htend_rhs : Tendsto (fun k ↦ y₀ + ∫ x in (0 : ℝ)..t, gk k x) atTop
        (𝓝 (y₀ + ∫ x in (0 : ℝ)..t, g x)) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K : ℝ := ((L₁ + L₂) * |t|) + 1
      have hK : 0 < K := by positivity
      have hunif_m := Metric.tendstoUniformlyOn_iff.mp h_unif (ε / K) (div_pos hε hK)
      filter_upwards [hunif_m] with k hk
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hgk_int k) hg_int]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ gk k x - g x) (a := 0) (b := t)
        (C := (L₁ + L₂) * (ε / K)) fun x hx ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero] at hnorm
        calc |∫ x in (0 : ℝ)..t, (gk k x - g x)|
            ≤ (L₁ + L₂) * (ε / K) * |t| := hnorm
          _ = ((L₁ + L₂) * |t|) / K * ε := by ring
          _ < 1 * ε := by
              gcongr
              rw [div_lt_one hK]
              dsimp only [K]
              linarith
          _ = ε := one_mul ε
      · have hxI : x ∈ Set.Icc (-ζ) ζ := uIcc_subset_Icc h0 ht (Ioc_subset_Icc_self hx)
        have hqxI : q * x ∈ Set.Icc (-ζ) ζ := mul_mem_Icc_neg_self hq0.le hq1.le hxI
        rw [Real.norm_eq_abs]
        have hlip_x := hLip x _ _ _ _ ((h2 k).2.1 x hxI) (hφR x hxI)
        have hd1 : |propDelayApprox f q y₀ k x - φ x| ≤ ε / K := by
          rw [← Real.dist_eq, dist_comm]
          exact (hk x hxI).le
        have hd2 : |propDelayApprox f q y₀ k (q * x) - φ (q * x)| ≤ ε / K := by
          rw [← Real.dist_eq, dist_comm]
          exact (hk (q * x) hqxI).le
        calc |gk k x - g x|
            ≤ L₁ * |propDelayApprox f q y₀ k x - φ x| +
                L₂ * |propDelayApprox f q y₀ k (q * x) - φ (q * x)| := hlip_x
          _ ≤ L₁ * (ε / K) + L₂ * (ε / K) := by gcongr
          _ = (L₁ + L₂) * (ε / K) := by ring
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hφ_ivp : IsPropDelayIVPSolOn f q y₀ (Set.Icc (-ζ) ζ) φ :=
    (isPropDelayIVPSolOn_iff_integral_Icc_of_rect hζ hq0 hq1 hf hφR).mpr hφ_int
  refine ⟨φ, h_unif, hφ_ivp, hφR, fun ψ hψ hψR t ht ↦ ?_⟩
  have htend_φ : Tendsto (fun k ↦ propDelayApprox f q y₀ k t) atTop (𝓝 (φ t)) :=
    h_unif.tendsto_at ht
  have htend_bound : Tendsto (fun k : ℕ ↦ b * (((L₁ + L₂) * ζ) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.summable_pow_div_factorial ((L₁ + L₂) * ζ)).tendsto_atTop_zero
  have htend_ψ : Tendsto (fun k ↦ propDelayApprox f q y₀ k t) atTop (𝓝 (ψ t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) htend_bound
    rw [Real.dist_eq, abs_sub_comm]
    have hb_k := propDelayApprox_sub_sol_bound (f := f) (q := q) (y₀ := y₀)
      ha hb hM hq0 hq1 hL₁ hL₂ hf hM_bound hLip hψ hψR k t ht
    have hpow : |t| ^ k ≤ ζ ^ k := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) k
    calc |ψ t - propDelayApprox f q y₀ k t|
        ≤ b * (L₁ + L₂) ^ k * |t| ^ k / (k.factorial : ℝ) := hb_k
      _ ≤ b * (L₁ + L₂) ^ k * ζ ^ k / (k.factorial : ℝ) := by gcongr
      _ = b * (((L₁ + L₂) * ζ) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]
          ring
  exact tendsto_nhds_unique htend_ψ htend_φ

/-- Non-vacuity witness for `existsUnique_propDelayIVPSolOn_of_lipschitz`: the nonlinear
proportional-delay initial value problem $y'(t) = 1 - 2 (y(t/2))^2$, $y(0) = 0$ satisfies all
rectangle continuity, boundedness, and Lipschitz hypotheses on $R = \{|t| \le 1,\ |u| \le 1,\
|v| \le 1\}$ with $M = 3$, $L_1 = 0$, $L_2 = 4$, and $\zeta = 1/3$, and hence admits a unique
solution on $[-1/3, 1/3]$ to which the Picard iterates converge uniformly. -/
theorem nonlinearPropDelay_satisfies_thm3_hypotheses :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ v ↦ 1 - 2 * v ^ 2
    let ζ := min (1 : ℝ) (1 / 3)
    ∃ φ : ℝ → ℝ,
      TendstoUniformlyOn (propDelayApprox f (1 / 2) 0) φ atTop (Set.Icc (-ζ) ζ) ∧
      IsPropDelayIVPSolOn f (1 / 2) 0 (Set.Icc (-ζ) ζ) φ ∧
      (∀ t ∈ Set.Icc (-ζ) ζ, (t, φ t, φ ((1 / 2) * t)) ∈ propDelayRect 1 1 0) ∧
      ∀ ψ : ℝ → ℝ,
        IsPropDelayIVPSolOn f (1 / 2) 0 (Set.Icc (-ζ) ζ) ψ →
        (∀ t ∈ Set.Icc (-ζ) ζ, (t, ψ t, ψ ((1 / 2) * t)) ∈ propDelayRect 1 1 0) →
        Set.EqOn ψ φ (Set.Icc (-ζ) ζ) := by
  refine existsUnique_propDelayIVPSolOn_of_lipschitz (a := 1) (b := 1) (M := 3)
    (q := 1 / 2) (y₀ := 0) (L₁ := 0) (L₂ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (continuous_const.sub
      (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2))).continuousOn
    (fun p hp ↦ ?_) (fun t u₁ v₁ u₂ v₂ hp₁ hp₂ ↦ ?_)
  · rw [mem_propDelayRect_iff, sub_zero, sub_zero] at hp
    have hv : p.2.2 ^ 2 ≤ 1 := by
      have h1 : |p.2.2| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp.2.2 2
      simpa [sq_abs] using h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.2.2]
  · rw [mem_propDelayRect_iff, sub_zero, sub_zero] at hp₁ hp₂
    have hfactor : (1 - 2 * v₁ ^ 2) - (1 - 2 * v₂ ^ 2) = -2 * (v₁ + v₂) * (v₁ - v₂) := by ring
    have hsum_le : |v₁ + v₂| ≤ 2 := by
      calc |v₁ + v₂| ≤ |v₁| + |v₂| := abs_add_le v₁ v₂
        _ ≤ 1 + 1 := add_le_add hp₁.2.2 hp₂.2.2
        _ = 2 := by norm_num
    rw [hfactor, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), zero_mul,
      zero_add]
    calc 2 * |v₁ + v₂| * |v₁ - v₂|
        ≤ 2 * 2 * |v₁ - v₂| := by gcongr
      _ = 4 * |v₁ - v₂| := by ring

end Papers.arxiv_2303_09543

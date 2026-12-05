module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_07787.MasterProblem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power, Logarithmic, and Poly-Logarithmic Oracle Cost Families and Work Master Problem

This module formalizes the extended power and logarithmic oracle cost family $h_r$ ($r \ge 0$),
its inverse $h_r^{-1}$ and closed-form inverse derivative $(h_r')^{-1}$, the poly-logarithmic
oracle cost $\log^2(\delta^{-1})$ with its Lambert $W_0$ inverse derivative, and the
work-controlled master problem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.powerOracleCost`, `Papers.arxiv_2309_07787.invPowerOracleCost`:
  extended power/logarithmic cost family $h_r(\delta)$, inverse $h_r^{-1}(y) = y^{-1/r}$,
  closed-form inverse derivatives, $C^1$ regularity, and `IsTunableOracleCost` instances.
* `Papers.arxiv_2309_07787.polyLogOracleCost`,
  `Papers.arxiv_2309_07787.invOracleDeriv_polyLogOracleCost`: poly-logarithmic oracle cost
  $\log^2(\delta^{-1})$, `IsTunableOracleCost`, and Lambert $W_0$ inverse derivative.
* `Papers.arxiv_2309_07787.workObjective`, `Papers.arxiv_2309_07787.workFeasibleSet`,
  `Papers.arxiv_2309_07787.IsOptimalWorkSchedule`,
  `Papers.arxiv_2309_07787.piecewiseWorkSchedule`: work-controlled master problem, piecewise
  schedule, homogeneity, and constant-distortion equivalence
  `isOptimalWorkSchedule_const_distortion_iff`.

## Source correspondence

* Section 3.2.1 (`TOM.tex`, lines 424–435): poly-logarithmic cost and Lambert $W_0$ inverse
  derivative (`\label{toy}`, `arXiv:2309.07787v1`).
* Section 3.2.2 & Appendix A.4 (`TOM.tex`, lines 451–458, 883–896): power/logarithmic cost
  families and inverse derivatives.
* Section 3.3.1 & Appendix A.4 (`TOM.tex`, lines 510–555, 918–931): work-controlled master
  problem, homogeneity,
  constant-$b$ equivalence, and piecewise work schedule.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Extended Power and Logarithmic Oracle Cost Family -/

section PowerFamily

/-- Extended power and logarithmic oracle cost family $h_r(\delta)$: $-\log(\delta)$ at $r = 0$,
and $\delta^{-r}$ otherwise (used for $r \ge 0$ and $\delta > 0$). -/
noncomputable def powerOracleCost (r δ : ℝ) : ℝ :=
  if r = 0 then -Real.log δ else δ ^ (-r)

theorem powerOracleCost_def (r : ℝ) :
    powerOracleCost r = fun δ ↦ if r = 0 then -Real.log δ else δ ^ (-r) := by rfl

theorem powerOracleCost_apply (r δ : ℝ) :
    powerOracleCost r δ = if r = 0 then -Real.log δ else δ ^ (-r) := by rfl

@[simp]
theorem powerOracleCost_zero (δ : ℝ) : powerOracleCost 0 δ = -Real.log δ := by
  simp [powerOracleCost]

@[simp]
theorem powerOracleCost_of_pos {r : ℝ} (hr : 0 < r) (δ : ℝ) :
    powerOracleCost r δ = δ ^ (-r) := by simp [powerOracleCost, hr.ne']

/-- Inverse $h_r^{-1}(y) = y^{-1/r}$ of the power oracle cost $h_r$ for $r > 0$. -/
noncomputable def invPowerOracleCost (r y : ℝ) : ℝ := y ^ (-1 / r)

theorem invPowerOracleCost_def (r : ℝ) : invPowerOracleCost r = fun y ↦ y ^ (-1 / r) := by rfl

@[simp, grind =]
theorem invPowerOracleCost_apply (r y : ℝ) : invPowerOracleCost r y = y ^ (-1 / r) := by rfl

/-- Left-inverse identity $h_r^{-1}(h_r(\delta)) = \delta$ for $r > 0$ and $\delta > 0$. -/
theorem invPowerOracleCost_powerOracleCost {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    invPowerOracleCost r (powerOracleCost r δ) = δ := by
  rw [powerOracleCost_of_pos hr, invPowerOracleCost_apply, ← Real.rpow_mul hδ.le,
    show -r * (-1 / r) = 1 by field_simp [hr.ne'], Real.rpow_one]

/-- Right-inverse identity $h_r(h_r^{-1}(y)) = y$ for $r > 0$ and $y > 0$. -/
theorem powerOracleCost_invPowerOracleCost {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    powerOracleCost r (invPowerOracleCost r y) = y := by
  rw [powerOracleCost_of_pos hr, invPowerOracleCost_apply, ← Real.rpow_mul hy.le,
    show -1 / r * -r = 1 by field_simp [hr.ne'], Real.rpow_one]

/-- Derivative of $h_0(\delta) = -\log(\delta)$ at $\delta > 0$ is $-\delta^{-1}$. -/
theorem hasDerivAt_powerOracleCost_zero {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (powerOracleCost 0) (-δ⁻¹) δ := by
  rw [show powerOracleCost 0 = fun x ↦ -Real.log x from funext powerOracleCost_zero]
  exact (Real.hasDerivAt_log hδ.ne').neg

/-- Derivative of $h_r(\delta) = \delta^{-r}$ ($r > 0$) at $\delta > 0$ is $-r\delta^{-(r+1)}$. -/
theorem hasDerivAt_powerOracleCost_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    HasDerivAt (powerOracleCost r) (-r * δ ^ (-(r + 1))) δ := by
  rw [show powerOracleCost r = fun x : ℝ ↦ x ^ (-r) from funext (powerOracleCost_of_pos hr)]
  simpa [show -r - 1 = -(r + 1) by ring] using
    Real.hasDerivAt_rpow_const (p := -r) (Or.inl hδ.ne')

/-- Explicit formula for `deriv (powerOracleCost 0)` at $\delta > 0$. -/
theorem deriv_powerOracleCost_zero {δ : ℝ} (hδ : 0 < δ) :
    deriv (powerOracleCost 0) δ = -δ⁻¹ := (hasDerivAt_powerOracleCost_zero hδ).deriv

/-- Explicit formula for `deriv (powerOracleCost r)` ($r > 0$) at $\delta > 0$. -/
theorem deriv_powerOracleCost_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    deriv (powerOracleCost r) δ = -r * δ ^ (-(r + 1)) :=
  (hasDerivAt_powerOracleCost_pos hr hδ).deriv

private lemma strictMonoOn_deriv_powerOracleCost_zero {l u : ℝ} (hl : 0 < l) :
    StrictMonoOn (deriv (powerOracleCost 0)) (Set.Ioo l u) := by
  intro x hx y hy hxy
  rw [deriv_powerOracleCost_zero (lt_trans hl hx.1),
    deriv_powerOracleCost_zero (lt_trans hl hy.1), neg_lt_neg_iff]
  exact inv_strictAnti₀ (lt_trans hl hx.1) hxy

private lemma strictMonoOn_deriv_powerOracleCost_pos {r l u : ℝ} (hr : 0 < r) (hl : 0 < l) :
    StrictMonoOn (deriv (powerOracleCost r)) (Set.Ioo l u) := by
  intro x hx y hy hxy
  rw [deriv_powerOracleCost_pos hr (lt_trans hl hx.1),
    deriv_powerOracleCost_pos hr (lt_trans hl hy.1)]
  have hrpow : y ^ (-(r + 1)) < x ^ (-(r + 1)) :=
    Real.rpow_lt_rpow_of_neg (lt_trans hl hx.1) hxy (by linarith)
  nlinarith

/-- Closed-form inverse derivative $(h_r')^{-1}(-\omega) = (\omega / r)^{-1/(r+1)}$ for $r > 0$
and $\omega > 0$ when $(\omega / r)^{-1/(r+1)} \in (l, u)$ and $0 < l$. -/
theorem invOracleDeriv_powerOracleCost_pos {r l u ω : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hω : 0 < ω) (hmem : (ω / r) ^ (-1 / (r + 1)) ∈ Set.Ioo l u) :
    invOracleDeriv (powerOracleCost r) (Set.Icc l u) (-ω) = (ω / r) ^ (-1 / (r + 1)) := by
  set x := (ω / r) ^ (-1 / (r + 1))
  have hderiv : deriv (powerOracleCost r) x = -ω := by
    rw [deriv_powerOracleCost_pos hr (lt_trans hl hmem.1)]
    dsimp [x]
    rw [← Real.rpow_mul (div_pos hω hr).le]
    have hr1 : r + 1 ≠ 0 := by linarith
    rw [show -1 / (r + 1) * -(r + 1) = 1 by field_simp [hr1], Real.rpow_one]
    field_simp [hr.ne']
  have hmono : StrictMonoOn (deriv (powerOracleCost r)) (interior (Set.Icc l u)) := by
    rw [interior_Icc]; exact strictMonoOn_deriv_powerOracleCost_pos hr hl
  rw [← hderiv]
  exact invOracleDeriv_deriv_eq hmono (by rwa [interior_Icc])

/-- Closed-form inverse derivative $(h_0')^{-1}(-\omega) = \omega^{-1}$ when
$\omega^{-1} \in (l, u)$ and $0 < l$. -/
theorem invOracleDeriv_powerOracleCost_zero {l u ω : ℝ} (hl : 0 < l)
    (hmem : ω⁻¹ ∈ Set.Ioo l u) :
    invOracleDeriv (powerOracleCost 0) (Set.Icc l u) (-ω) = ω⁻¹ := by
  have hderiv : deriv (powerOracleCost 0) ω⁻¹ = -ω := by
    rw [deriv_powerOracleCost_zero (lt_trans hl hmem.1), inv_inv]
  have hmono : StrictMonoOn (deriv (powerOracleCost 0)) (interior (Set.Icc l u)) := by
    rw [interior_Icc]; exact strictMonoOn_deriv_powerOracleCost_zero hl
  rw [← hderiv]
  exact invOracleDeriv_deriv_eq hmono (by rwa [interior_Icc])

/-- On $[l, u]$ with $0 < l$, the power cost $h_r(\delta) = \delta^{-r}$ ($r > 0$) is $C^1$. -/
theorem contDiffOn_powerOracleCost_pos {r l u : ℝ} (hr : 0 < r) (hl : 0 < l) :
    ContDiffOn ℝ 1 (powerOracleCost r) (Set.Icc l u) := by
  rw [show powerOracleCost r = fun x : ℝ ↦ x ^ (-r) from funext (powerOracleCost_of_pos hr)]
  exact fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hl hx.1).ne').contDiffWithinAt

/-- On $[l, u]$ with $0 < l$, the logarithmic cost $h_0(\delta) = -\log(\delta)$ is $C^1$. -/
theorem contDiffOn_powerOracleCost_zero {l u : ℝ} (hl : 0 < l) :
    ContDiffOn ℝ 1 (powerOracleCost 0) (Set.Icc l u) := by
  rw [show powerOracleCost 0 = fun x ↦ -Real.log x from funext powerOracleCost_zero]
  exact fun x hx ↦
    (Real.contDiffAt_log.mpr (lt_of_lt_of_le hl hx.1).ne').neg.contDiffWithinAt

/-- For $r > 0$, $0 < l$, and $b \succ 0$, the power cost $h_r(\delta) = \delta^{-r}$ satisfies
`IsTunableOracleCost` on $[l, u]$. -/
theorem isTunableOracleCost_powerOracleCost_pos {N : ℕ} {b : Fin N → ℝ} {r l u : ℝ}
    (hb : CoordLt 0 b) (hr : 0 < r) (hl : 0 < l) :
    IsTunableOracleCost b (powerOracleCost r) (Set.Icc l u) := by
  rw [isTunableOracleCost_iff]
  refine ⟨hb, fun x hx ↦ ?_, (contDiffOn_powerOracleCost_pos hr hl).continuousOn,
    fun x hx _ _ hxy ↦ ?_, ?_, ?_, ?_⟩
  · rw [powerOracleCost_of_pos hr]
    exact Real.rpow_nonneg (lt_of_lt_of_le hl hx.1).le _
  · rw [powerOracleCost_of_pos hr, powerOracleCost_of_pos hr]
    exact Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le hl hx.1) hxy (neg_lt_zero.mpr hr)
  · rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_powerOracleCost_pos hr (lt_trans hl hx.1)).differentiableAt
  · rw [interior_Icc]
    intro x hx
    rw [Set.mem_Iic, deriv_powerOracleCost_pos hr (lt_trans hl hx.1)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg (lt_trans hl hx.1).le _)
  · rw [interior_Icc]; exact strictMonoOn_deriv_powerOracleCost_pos hr hl

/-- For $0 < l$, $u \le 1$, and $b \succ 0$, the logarithmic cost $h_0(\delta) = -\log(\delta)$
satisfies `IsTunableOracleCost` on $[l, u]$. -/
theorem isTunableOracleCost_powerOracleCost_zero {N : ℕ} {b : Fin N → ℝ} {l u : ℝ}
    (hb : CoordLt 0 b) (hl : 0 < l) (hu : u ≤ 1) :
    IsTunableOracleCost b (powerOracleCost 0) (Set.Icc l u) := by
  rw [isTunableOracleCost_iff]
  refine ⟨hb, fun x hx ↦ ?_, (contDiffOn_powerOracleCost_zero hl).continuousOn,
    fun x hx _ _ hxy ↦ ?_, ?_, ?_, ?_⟩
  · rw [Set.mem_Ici, powerOracleCost_zero, Left.nonneg_neg_iff]
    exact Real.log_nonpos (lt_of_lt_of_le hl hx.1).le (hx.2.trans hu)
  · rw [powerOracleCost_zero, powerOracleCost_zero, neg_lt_neg_iff]
    exact Real.log_lt_log (lt_of_lt_of_le hl hx.1) hxy
  · rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_powerOracleCost_zero (lt_trans hl hx.1)).differentiableAt
  · rw [interior_Icc]
    intro x hx
    rw [Set.mem_Iic, deriv_powerOracleCost_zero (lt_trans hl hx.1), Left.neg_nonpos_iff]
    exact inv_nonneg.mpr (lt_trans hl hx.1).le
  · rw [interior_Icc]; exact strictMonoOn_deriv_powerOracleCost_zero hl

end PowerFamily

/-! ### 2. Poly-Logarithmic Oracle Cost and Lambert $W_0$ Inverse Derivative -/

section PolyLogCost

/-- Poly-logarithmic oracle cost function $h(\delta) = \log^2(\delta^{-1})$ on $(0, 1]$. -/
noncomputable def polyLogOracleCost (δ : ℝ) : ℝ := (Real.log (δ⁻¹)) ^ 2

theorem polyLogOracleCost_def :
    polyLogOracleCost = fun δ ↦ (Real.log (δ⁻¹)) ^ 2 := by rfl

@[simp, grind =]
theorem polyLogOracleCost_apply (δ : ℝ) :
    polyLogOracleCost δ = (Real.log (δ⁻¹)) ^ 2 := by rfl

/-- Algebraic simplification $\log^2(\delta^{-1}) = (\log \delta)^2$. -/
theorem polyLogOracleCost_eq_sq_log (δ : ℝ) :
    polyLogOracleCost δ = (Real.log δ) ^ 2 := by
  rw [polyLogOracleCost_apply, Real.log_inv, neg_sq]

/-- Derivative of $h(\delta) = \log^2(\delta^{-1})$ at $\delta > 0$ equals
$2 \log(\delta) / \delta$. -/
theorem hasDerivAt_polyLogOracleCost {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt polyLogOracleCost (2 * Real.log δ / δ) δ := by
  rw [show polyLogOracleCost = fun x ↦ (Real.log x) ^ 2 from funext polyLogOracleCost_eq_sq_log]
  convert (Real.hasDerivAt_log hδ.ne').pow 2 using 1
  ring

/-- Explicit formula for `deriv polyLogOracleCost` at $\delta > 0$. -/
theorem deriv_polyLogOracleCost {δ : ℝ} (hδ : 0 < δ) :
    deriv polyLogOracleCost δ = 2 * Real.log δ / δ :=
  (hasDerivAt_polyLogOracleCost hδ).deriv

/-- On $(l, u)$ with $0 < l$ and $u \le 1$, the derivative $h'(\delta) = 2 \log(\delta) / \delta$
is strictly increasing. -/
theorem strictMonoOn_deriv_polyLogOracleCost {l u : ℝ} (hl : 0 < l) (hu : u ≤ 1) :
    StrictMonoOn (deriv polyLogOracleCost) (Set.Ioo l u) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := lt_trans hl hx.1
  have hy₀ : 0 < y := lt_trans hl hy.1
  rw [deriv_polyLogOracleCost hx₀, deriv_polyLogOracleCost hy₀]
  have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx₀ hxy
  have hlogy_le : Real.log y ≤ 0 := Real.log_nonpos hy₀.le (hy.2.le.trans hu)
  have hinv_lt : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx₀ hxy
  have hmul₁ : (-Real.log y) * y⁻¹ ≤ (-Real.log y) * x⁻¹ :=
    mul_le_mul_of_nonneg_left hinv_lt.le (by linarith)
  have hmul₂ : (-Real.log y) * x⁻¹ < (-Real.log x) * x⁻¹ :=
    mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hx₀)
  have hx_eq : 2 * Real.log x / x = -2 * ((-Real.log x) * x⁻¹) := by ring
  have hy_eq : 2 * Real.log y / y = -2 * ((-Real.log y) * y⁻¹) := by ring
  linarith [lt_of_le_of_lt hmul₁ hmul₂]

/-- For $b \succ 0$, $0 < l$, and $u \le 1$, the poly-logarithmic cost
$h(\delta) = \log^2(\delta^{-1})$ satisfies `IsTunableOracleCost` on $[l, u]$. -/
theorem isTunableOracleCost_polyLogOracleCost {N : ℕ} {b : Fin N → ℝ} {l u : ℝ}
    (hb : CoordLt 0 b) (hl : 0 < l) (hu : u ≤ 1) :
    IsTunableOracleCost b polyLogOracleCost (Set.Icc l u) := by
  rw [isTunableOracleCost_iff]
  refine ⟨hb, fun x _ ↦ sq_nonneg _, ?_, fun x hx y hy hxy ↦ ?_, ?_, ?_, ?_⟩
  · rw [show polyLogOracleCost = fun x ↦ (Real.log x) ^ 2 from funext polyLogOracleCost_eq_sq_log]
    exact fun x hx ↦
      ((Real.continuousAt_log (lt_of_lt_of_le hl hx.1).ne').pow 2).continuousWithinAt
  · rw [polyLogOracleCost_eq_sq_log, polyLogOracleCost_eq_sq_log]
    have hlog_lt : Real.log x < Real.log y := Real.log_lt_log (lt_of_lt_of_le hl hx.1) hxy
    have hlogy_le : Real.log y ≤ 0 :=
      Real.log_nonpos (lt_of_lt_of_le hl hy.1).le (hy.2.trans hu)
    simpa [neg_sq] using pow_lt_pow_left₀ (a := -Real.log y) (b := -Real.log x)
      (by linarith) (by linarith) two_ne_zero
  · rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_polyLogOracleCost (lt_trans hl hx.1)).differentiableAt
  · rw [interior_Icc]
    intro x hx
    rw [Set.mem_Iic, deriv_polyLogOracleCost (lt_trans hl hx.1)]
    have hlog_le : Real.log x ≤ 0 := Real.log_nonpos (lt_trans hl hx.1).le (hx.2.le.trans hu)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (lt_trans hl hx.1).le
  · rw [interior_Icc]; exact strictMonoOn_deriv_polyLogOracleCost hl hu

/-- Closed-form Lambert $W_0$ inverse derivative $(h')^{-1}(-\omega) = 2\omega^{-1} W_0(\omega/2)$
for $h(\delta) = \log^2(\delta^{-1})$ when $0 < l$, $u \le 1$, $0 < \omega$, and
$2 \omega^{-1} W_0(\omega / 2) \in (l, u)$. -/
theorem invOracleDeriv_polyLogOracleCost {l u ω : ℝ} (hl : 0 < l) (hu : u ≤ 1) (hω : 0 < ω)
    (hmem : 2 * ω⁻¹ * Real.lambertW (ω / 2) ∈ Set.Ioo l u) :
    invOracleDeriv polyLogOracleCost (Set.Icc l u) (-ω) = 2 * ω⁻¹ * Real.lambertW (ω / 2) := by
  set w := Real.lambertW (ω / 2)
  set x := 2 * ω⁻¹ * w
  have hw_eq : w * Real.exp w = ω / 2 :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1 : ℝ)])
  have hx_mul_exp : x * Real.exp w = 1 := by
    rw [show x * Real.exp w = 2 * ω⁻¹ * (w * Real.exp w) by ring, hw_eq]; field_simp [hω.ne']
  have hx_exp : x = Real.exp (-w) := by
    rw [Real.exp_neg, eq_inv_of_mul_eq_one_left hx_mul_exp]
  have hderiv : deriv polyLogOracleCost x = -ω := by
    rw [deriv_polyLogOracleCost (lt_trans hl hmem.1), hx_exp, Real.log_exp, Real.exp_neg,
      div_inv_eq_mul]; linarith [hw_eq]
  have hmono : StrictMonoOn (deriv polyLogOracleCost) (interior (Set.Icc l u)) := by
    rw [interior_Icc]; exact strictMonoOn_deriv_polyLogOracleCost hl hu
  rw [← hderiv]; exact invOracleDeriv_deriv_eq hmono (by rwa [interior_Icc])

end PolyLogCost

/-! ### 3. Work-Controlled Master Problem, Homogeneity, and Constant-Distortion Equivalence -/

section WorkMaster

/-- Work-controlled objective $\sum_{k=0}^{N-1} a_k h^{-1}(\omega_k / b_k)$ expressing total
weighted inexactness as a function of per-iteration computational work $\omega$. -/
noncomputable def workObjective {N : ℕ} (a b : Fin N → ℝ) (hInv : ℝ → ℝ) (ω : Fin N → ℝ) : ℝ :=
  ∑ k, a k * hInv (ω k / b k)

theorem workObjective_def {N : ℕ} (a b : Fin N → ℝ) (hInv : ℝ → ℝ) :
    workObjective a b hInv = fun ω ↦ ∑ k, a k * hInv (ω k / b k) := by rfl

@[simp, grind =]
theorem workObjective_apply {N : ℕ} (a b : Fin N → ℝ) (hInv : ℝ → ℝ) (ω : Fin N → ℝ) :
    workObjective a b hInv ω = ∑ k, a k * hInv (ω k / b k) := by rfl

/-- Feasible set for the work-controlled master problem: schedules
$\omega \in [\omega_{\min}, \omega_{\max}]^N$ summing to $\bar{\omega}$. -/
def workFeasibleSet {N : ℕ} (ωBar ωMin ωMax : ℝ) : Set (Fin N → ℝ) :=
  {ω | (∀ k, ω k ∈ Set.Icc ωMin ωMax) ∧ ∑ k, ω k = ωBar}

theorem workFeasibleSet_def {N : ℕ} (ωBar ωMin ωMax : ℝ) :
    workFeasibleSet (N := N) ωBar ωMin ωMax =
      {ω : Fin N → ℝ | (∀ k, ω k ∈ Set.Icc ωMin ωMax) ∧ ∑ k, ω k = ωBar} := by rfl

@[simp, grind =]
theorem mem_workFeasibleSet_iff {N : ℕ} {ωBar ωMin ωMax : ℝ} {ω : Fin N → ℝ} :
    ω ∈ workFeasibleSet ωBar ωMin ωMax ↔
      (∀ k, ω k ∈ Set.Icc ωMin ωMax) ∧ ∑ k, ω k = ωBar := by rfl

/-- Global optimality of a work schedule $\omega^*$ for the work-controlled master problem under
the power cost inverse $h_r^{-1}$. -/
def IsOptimalWorkSchedule {N : ℕ} (a b : Fin N → ℝ) (r ωBar ωMin ωMax : ℝ)
    (ωStar : Fin N → ℝ) : Prop :=
  IsMinOn (workObjective a b (invPowerOracleCost r)) (workFeasibleSet ωBar ωMin ωMax) ωStar

theorem isOptimalWorkSchedule_def {N : ℕ} (a b : Fin N → ℝ) (r ωBar ωMin ωMax : ℝ)
    (ωStar : Fin N → ℝ) :
    IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar =
      IsMinOn (workObjective a b (invPowerOracleCost r))
        (workFeasibleSet ωBar ωMin ωMax) ωStar := by rfl

@[simp, grind =]
theorem isOptimalWorkSchedule_iff {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ωStar : Fin N → ℝ} :
    IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar ↔
      IsMinOn (workObjective a b (invPowerOracleCost r))
        (workFeasibleSet ωBar ωMin ωMax) ωStar := by rfl

/-- Piecewise work schedule assigning $\omega_{\min}$ on $\oplus$,
$\hat{\lambda} (a_k^r b_k)^{1/(r+1)}$ on $\mathcal{T}$, and $\omega_{\max}$ on $\ominus$. -/
noncomputable def piecewiseWorkSchedule {N : ℕ} (a b : Fin N → ℝ) (r ωMin ωMax : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) (k : Fin N) : ℝ :=
  if (ρ k : ℕ) < Nplus then ωMin
  else if (ρ k : ℕ) + Nminus < N then lamHat * (a k ^ r * b k) ^ (1 / (r + 1))
  else ωMax

theorem piecewiseWorkSchedule_def {N : ℕ} (a b : Fin N → ℝ) (r ωMin ωMax : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) :
    piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat = fun k ↦
      if (ρ k : ℕ) < Nplus then ωMin
      else if (ρ k : ℕ) + Nminus < N then lamHat * (a k ^ r * b k) ^ (1 / (r + 1))
      else ωMax := by rfl

theorem piecewiseWorkSchedule_apply {N : ℕ} (a b : Fin N → ℝ) (r ωMin ωMax : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) (k : Fin N) :
    piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat k =
      if (ρ k : ℕ) < Nplus then ωMin
      else if (ρ k : ℕ) + Nminus < N then lamHat * (a k ^ r * b k) ^ (1 / (r + 1))
      else ωMax := by rfl

@[simp]
theorem piecewiseWorkSchedule_of_mem_upperCutoffSet {N : ℕ} (a b : Fin N → ℝ)
    (r ωMin ωMax : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) {k : Fin N}
    (hk : k ∈ upperCutoffSet ρ Nplus) :
    piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat k = ωMin := by
  rw [mem_upperCutoffSet_iff] at hk; simp [piecewiseWorkSchedule, hk]

@[simp]
theorem piecewiseWorkSchedule_of_mem_transientSet {N : ℕ} (a b : Fin N → ℝ)
    (r ωMin ωMax : ℝ) (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) (lamHat : ℝ) {k : Fin N}
    (hk : k ∈ transientSet ρ Nplus Nminus) :
    piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat k =
      lamHat * (a k ^ r * b k) ^ (1 / (r + 1)) := by
  rw [mem_transientSet_iff] at hk; simp [piecewiseWorkSchedule, not_lt.mpr hk.1, hk.2]

@[simp]
theorem piecewiseWorkSchedule_of_mem_lowerCutoffSet {N : ℕ} (a b : Fin N → ℝ)
    (r ωMin ωMax : ℝ) (ρ : Equiv.Perm (Fin N)) {Nplus Nminus : ℕ} (hN : Nplus + Nminus ≤ N)
    (lamHat : ℝ) {k : Fin N} (hk : k ∈ lowerCutoffSet ρ Nminus) :
    piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat k = ωMax := by
  rw [mem_lowerCutoffSet_iff] at hk
  have hnot₁ : ¬ (ρ k : ℕ) < Nplus := by omega
  simp [piecewiseWorkSchedule, hnot₁, not_lt.mpr hk]

private lemma workObjective_mul_eta {N : ℕ} (a b : Fin N → ℝ) {r η : ℝ}
    (hb : CoordLt 0 b) (hη : 0 ≤ η) {ω : Fin N → ℝ} (hω : ∀ k, 0 ≤ ω k) :
    workObjective a b (invPowerOracleCost r) (fun k ↦ ω k * η) =
      η ^ (-1 / r) * workObjective a b (invPowerOracleCost r) ω := by
  simp only [workObjective_apply, invPowerOracleCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ω k * η / b k = (ω k / b k) * η by ring,
    Real.mul_rpow (div_nonneg (hω k) (hb.le k)) hη]; ring

/-- Homogeneity equivalence for the weighted work-controlled objective: for $\eta > 0$ and
$b \succ 0$, scaling $\omega$ by $\eta$ multiplies `workObjective a b (invPowerOracleCost r)` by
$\eta^{-1/r} > 0$, preserving `IsMinOn` on nonnegative schedules when $\omega^* \ge 0$. -/
theorem isMinOn_workObjective_mul_iff {N : ℕ} (a b : Fin N → ℝ) {r η : ℝ}
    (hb : CoordLt 0 b) (hη : 0 < η) {Ω : Set (Fin N → ℝ)} (hΩ : Ω ⊆ {ω | ∀ k, 0 ≤ ω k})
    {ωStar : Fin N → ℝ} (hωStar : ∀ k, 0 ≤ ωStar k) :
    IsMinOn (fun ω ↦ workObjective a b (invPowerOracleCost r) (fun k ↦ ω k * η)) Ω ωStar ↔
      IsMinOn (workObjective a b (invPowerOracleCost r)) Ω ωStar := by
  have hc_pos : 0 < η ^ (-1 / r) := Real.rpow_pos_of_pos hη _
  simp only [isMinOn_iff]
  refine ⟨fun h ω hω ↦ ?_, fun h ω hω ↦ ?_⟩
  · have hle := h ω hω
    rw [workObjective_mul_eta a b hb hη.le hωStar,
      workObjective_mul_eta a b hb hη.le (hΩ hω)] at hle
    exact le_of_mul_le_mul_left hle hc_pos
  · rw [workObjective_mul_eta a b hb hη.le hωStar,
      workObjective_mul_eta a b hb hη.le (hΩ hω)]
    exact mul_le_mul_of_nonneg_left (h ω hω) hc_pos.le

/-- Unweighted homogeneity equivalence
$\arg\min_{\omega \in \Omega} \sum_k h_r^{-1}(\omega_k \eta / b_k) =
\arg\min_{\omega \in \Omega} \sum_k h_r^{-1}(\omega_k / b_k)$ for $\eta > 0$ and $b \succ 0$. -/
theorem isMinOn_sum_invPowerOracleCost_mul_iff {N : ℕ} (b : Fin N → ℝ) {r η : ℝ}
    (hb : CoordLt 0 b) (hη : 0 < η) {Ω : Set (Fin N → ℝ)} (hΩ : Ω ⊆ {ω | ∀ k, 0 ≤ ω k})
    {ωStar : Fin N → ℝ} (hωStar : ∀ k, 0 ≤ ωStar k) :
    IsMinOn (fun ω : Fin N → ℝ ↦ ∑ k, invPowerOracleCost r (ω k * η / b k)) Ω ωStar ↔
      IsMinOn (fun ω : Fin N → ℝ ↦ ∑ k, invPowerOracleCost r (ω k / b k)) Ω ωStar := by
  simpa only [workObjective_def, one_mul] using
    isMinOn_workObjective_mul_iff (fun _ : Fin N ↦ (1 : ℝ)) b (r := r) hb hη hΩ hωStar

private lemma rpow_neg_le_iff {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    x ^ (-p) ≤ y ^ (-p) ↔ y ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Real.rpow_le_rpow_of_nonpos hy h (neg_nonpos.mpr hp.le)⟩
  have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx (-p)) h
    (div_neg_of_neg_of_pos neg_one_lt_zero hp).le
  rwa [← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le,
    show -p * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one, Real.rpow_one] at hle

/-- Per-iteration accuracy interval characterization under $h_r$ ($r > 0$): for $b_k > 0$ and
positive bounds/work, $\omega_k \in [\omega_{\min}, \omega_{\max}]$ iff
$h_r^{-1}(\omega_k / b_k) \in [h_r^{-1}(\omega_{\max} / b_k), h_r^{-1}(\omega_{\min} / b_k)]$. -/
theorem invPowerOracleCost_div_mem_Icc_iff {r bk ωMin ωMax ωk : ℝ} (hr : 0 < r)
    (hbk : 0 < bk) (hMin : 0 < ωMin) (hMax : 0 < ωMax) (hωk : 0 < ωk) :
    ωk ∈ Set.Icc ωMin ωMax ↔
      invPowerOracleCost r (ωk / bk) ∈
        Set.Icc (invPowerOracleCost r (ωMax / bk)) (invPowerOracleCost r (ωMin / bk)) := by
  have hp : 0 < 1 / r := one_div_pos.mpr hr
  simp only [Set.mem_Icc, invPowerOracleCost_apply, show -1 / r = -(1 / r) by ring]
  rw [rpow_neg_le_iff hp (div_pos hMax hbk) (div_pos hωk hbk),
    rpow_neg_le_iff hp (div_pos hωk hbk) (div_pos hMin hbk),
    div_le_div_iff_of_pos_right hbk, div_le_div_iff_of_pos_right hbk, and_comm]

/-- Feasibility bijection for constant $b_k = \beta > 0$: for $r > 0$, $\bar{\delta} > 0$,
$0 < m \le M$, and $\delta \ge 0$, the schedule $\omega_k = \beta \delta_k^{-r}$ lies in
`workFeasibleSet` iff $\delta$ lies in `accuracyFeasibleSet`. -/
theorem mem_workFeasibleSet_const_distortion_iff {N : ℕ} {β r δBar m M : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hδBar : 0 < δBar) (hm : 0 < m) (hmM : m ≤ M)
    {δ : Fin N → ℝ} (hδ : 0 ≤ δ) :
    (fun k ↦ β * δ k ^ (-r)) ∈
        workFeasibleSet ((N : ℝ) * β * δBar ^ (-r))
          (β * (M * δBar) ^ (-r)) (β * (m * δBar) ^ (-r)) ↔
      δ ∈ accuracyFeasibleSet (fun _ ↦ β) (powerOracleCost r) δBar m M := by
  have hmδ : 0 < m * δBar := mul_pos hm hδBar
  have hMδ : 0 < M * δBar := mul_pos (lt_of_lt_of_le hm hmM) hδBar
  have hbud_const : oracleBudget (fun _ : Fin N ↦ β) (powerOracleCost r) (fun _ ↦ δBar) =
      (N : ℝ) * β * δBar ^ (-r) := by
    rw [oracleBudget_const, powerOracleCost_of_pos hr]; simp [mul_assoc]
  rw [mem_workFeasibleSet_iff, mem_accuracyFeasibleSet_iff, hbud_const]
  have hbud_eq : (∑ k : Fin N, β * δ k ^ (-r)) =
      oracleBudget (fun _ : Fin N ↦ β) (powerOracleCost r) δ := by simp [oracleBudget_apply, hr]
  rw [hbud_eq]
  refine and_congr_left' ⟨fun hbox k ↦ ?_, fun hbox k ↦ ?_⟩
  · rcases hbox k with ⟨hlo, hhi⟩
    have hlo' : (M * δBar) ^ (-r) ≤ δ k ^ (-r) := le_of_mul_le_mul_left hlo hβ
    have hδk_pos : 0 < δ k := by
      refine lt_of_le_of_ne (hδ k) fun hzero ↦ ?_
      rw [← hzero, Real.zero_rpow (neg_ne_zero.mpr hr.ne')] at hlo'
      exact (not_lt_of_ge hlo') (Real.rpow_pos_of_pos hMδ (-r))
    exact ⟨(rpow_neg_le_iff hr hδk_pos hmδ).mp (le_of_mul_le_mul_left hhi hβ),
      (rpow_neg_le_iff hr hMδ hδk_pos).mp hlo'⟩
  · rcases hbox k with ⟨hlo, hhi⟩
    have hδk_pos : 0 < δ k := lt_of_lt_of_le hmδ hlo
    exact ⟨mul_le_mul_of_nonneg_left ((rpow_neg_le_iff hr hMδ hδk_pos).mpr hhi) hβ.le,
      mul_le_mul_of_nonneg_left ((rpow_neg_le_iff hr hδk_pos hmδ).mpr hlo) hβ.le⟩

/-- Neutral constant-distortion equivalence between the work-controlled and accuracy-controlled
master problems: for constant $b_k = \beta > 0$, $r > 0$, $\bar{\delta} > 0$, $0 < m \le M$,
$\omega_{\min} = \beta (M \bar{\delta})^{-r}$, $\omega_{\max} = \beta (m \bar{\delta})^{-r}$, and
$\bar{\omega} = N \beta \bar{\delta}^{-r}$, $\omega^*_k = \beta (\delta^*_k)^{-r}$ is feasible and
optimal for `workFeasibleSet` iff $\delta^* \ge 0$ is feasible and optimal for
`accuracyFeasibleSet`. -/
theorem isOptimalWorkSchedule_const_distortion_iff {N : ℕ} (a : Fin N → ℝ)
    {β r δBar m M : ℝ} (hβ : 0 < β) (hr : 0 < r) (hδBar : 0 < δBar) (hm : 0 < m)
    (hmM : m ≤ M) {δStar : Fin N → ℝ} (hδStar : 0 ≤ δStar) :
    ((fun k ↦ β * δStar k ^ (-r)) ∈
        workFeasibleSet ((N : ℝ) * β * δBar ^ (-r))
          (β * (M * δBar) ^ (-r)) (β * (m * δBar) ^ (-r)) ∧
      IsOptimalWorkSchedule a (fun _ ↦ β) r ((N : ℝ) * β * δBar ^ (-r))
        (β * (M * δBar) ^ (-r)) (β * (m * δBar) ^ (-r)) (fun k ↦ β * δStar k ^ (-r))) ↔
      (δStar ∈ accuracyFeasibleSet (fun _ ↦ β) (powerOracleCost r) δBar m M ∧
        IsOptimalAccuracySchedule a (fun _ ↦ β) (powerOracleCost r) δBar m M δStar) := by
  have hmδ : 0 < m * δBar := mul_pos hm hδBar
  have hMδ : 0 < M * δBar := mul_pos (lt_of_lt_of_le hm hmM) hδBar
  have hobj : ∀ {δ : Fin N → ℝ}, (∀ k, 0 < δ k) →
      workObjective a (fun _ ↦ β) (invPowerOracleCost r) (fun k ↦ β * δ k ^ (-r)) =
        linearInexactImpact a δ := fun hpos ↦ by
    rw [workObjective_apply, linearInexactImpact_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_cancel_left₀ _ hβ.ne', ← powerOracleCost_of_pos hr,
      invPowerOracleCost_powerOracleCost hr (hpos k)]
  rw [isOptimalWorkSchedule_iff, isOptimalAccuracySchedule_iff, isMinOn_iff, isMinOn_iff]
  refine ⟨fun ⟨hfeas, hopt⟩ ↦ ?_, fun ⟨hfeas, hopt⟩ ↦ ?_⟩
  · have hδ_feas := (mem_workFeasibleSet_const_distortion_iff hβ hr hδBar hm hmM hδStar).mp hfeas
    have hδStar_pos : ∀ k, 0 < δStar k := fun k ↦
      lt_of_lt_of_le hmδ ((mem_accuracyFeasibleSet_iff.mp hδ_feas).1 k).1
    refine ⟨hδ_feas, fun δ hδ_in ↦ ?_⟩
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦
      lt_of_lt_of_le hmδ ((mem_accuracyFeasibleSet_iff.mp hδ_in).1 k).1
    have hle := hopt _ ((mem_workFeasibleSet_const_distortion_iff hβ hr hδBar hm hmM
      (fun k ↦ (hδ_pos k).le)).mpr hδ_in)
    rwa [hobj hδStar_pos, hobj hδ_pos] at hle
  · have hω_feas := (mem_workFeasibleSet_const_distortion_iff hβ hr hδBar hm hmM hδStar).mpr hfeas
    have hδStar_pos : ∀ k, 0 < δStar k := fun k ↦
      lt_of_lt_of_le hmδ ((mem_accuracyFeasibleSet_iff.mp hfeas).1 k).1
    refine ⟨hω_feas, fun ω hω_in ↦ ?_⟩
    set δ : Fin N → ℝ := fun k ↦ invPowerOracleCost r (ω k / β)
    have hω_pos : ∀ k, 0 < ω k := fun k ↦
      lt_of_lt_of_le (mul_pos hβ (Real.rpow_pos_of_pos hMδ (-r)))
        ((mem_workFeasibleSet_iff.mp hω_in).1 k).1
    have hδ_nonneg : 0 ≤ δ := fun k ↦ (Real.rpow_pos_of_pos (div_pos (hω_pos k) hβ) _).le
    have hω_rec : (fun k ↦ β * δ k ^ (-r)) = ω := funext fun k ↦ by
      rw [← powerOracleCost_of_pos hr, powerOracleCost_invPowerOracleCost hr
        (div_pos (hω_pos k) hβ), mul_div_cancel₀ _ hβ.ne']
    have hδ_in : δ ∈ accuracyFeasibleSet (fun _ ↦ β) (powerOracleCost r) δBar m M := by
      apply (mem_workFeasibleSet_const_distortion_iff hβ hr hδBar hm hmM hδ_nonneg).mp
      rwa [hω_rec]
    rw [hobj hδStar_pos, workObjective_apply, ← linearInexactImpact_apply]
    exact hopt δ hδ_in

end WorkMaster

end Papers.arxiv_2309_07787

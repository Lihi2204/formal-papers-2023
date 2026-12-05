module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K Mishra, Pushpak Jagtap,
   "Approximation-free control for unknown systems with performance and input constraints",
   arXiv:2304.11198, https://arxiv.org/abs/2304.11198. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Performance Constraint Functions and Approximation-Free Controller

This module formalizes the exponentially decaying prescribed performance function $\psi_i(t)$,
the normalized auxiliary error $\theta_i = z_i / \psi_i$ on $\bar{\mathbb{X}} = (-1, 1)$, and the
approximation-free virtual/actual control law $\upsilon_i(\theta_i)$ together with its analytical
derivative $\phi_i(\theta_i)$ and structural properties $(P1)$, $(P2)$, and $(P3)$.

## Main declarations

- `Papers.arxiv_2304_11198.perfFun`: prescribed performance function
  $\psi(t) = (p - q) e^{-\mu t} + q$, with bounds `perfFun_mem_Icc` and derivative bounds
  `deriv_perfFun_mem_Icc` and `deriv_perfFun_div_perfFun_mem_Icc`.
- `Papers.arxiv_2304_11198.openUnitInterval`: the open interval $\bar{\mathbb{X}} = (-1, 1)$.
- `Papers.arxiv_2304_11198.auxError`: normalized tracking error $\theta = z / \psi$, with
  time-derivative identity `hasDerivAt_auxError`.
- `Papers.arxiv_2304_11198.approxFreeCtrl`: approximation-free control law
  $\upsilon(\bar{v}, c, \theta) =
  -\frac{2\bar{v}}{\pi}\arctan(\frac{\pi}{2c}\tan(\frac{\pi}{2}\theta))$.
- `Papers.arxiv_2304_11198.ctrlGain`, `Papers.arxiv_2304_11198.phiLower`,
  `Papers.arxiv_2304_11198.phiUpper`: analytical derivative
  $\phi = \mathrm{d}\upsilon/\mathrm{d}\theta$ and its lower and upper bounds
  $\underline{\phi}, \bar{\phi}$.
- `Papers.arxiv_2304_11198.ctrlGain_mem_Icc` (Property P1),
  `Papers.arxiv_2304_11198.ctrlGain_neg` (Property P2),
  `Papers.arxiv_2304_11198.abs_approxFreeCtrl_lt` (Property P3),
  `Papers.arxiv_2304_11198.tendsto_approxFreeCtrl_one`,
  `Papers.arxiv_2304_11198.tendsto_approxFreeCtrl_neg_one`:
  bounds and boundary limits of the approximation-free controller.

## Source correspondence

- `main.tex` (`arXiv:2304.11198`, Section II
  `\eqref{constr}`–`\eqref{psidb}`, Section III `\eqref{theta}`–`\eqref{vib}`, Section IV
  `\eqref{newtheta}`, `\eqref{dpsi1}`, `\eqref{liminff}`–`\eqref{limsupp}`).

## Formalization notes

- For $0 < c_i < \pi / 2$, the image of $\phi_i$ on $(-1, 1)$ is
  $[\underline{\phi}_i, \bar{\phi}_i)$ rather than $(\underline{\phi}_i, \bar{\phi}_i]$, since
  $\phi_i(0) = \underline{\phi}_i$; for $c_i = \pi / 2$, $\phi_i \equiv -\bar{v}_i$; both cases
  lie in $[\underline{\phi}_i, \bar{\phi}_i] \subset (-\infty, 0)$. See `## Formalization Notes`
  in `Papers/arxiv_2304_11198/README.md`.
-/

public section

namespace Papers.arxiv_2304_11198

open Filter Topology

/-! ### Prescribed performance function -/

/-- Prescribed performance constraint function $\psi(t) = (p - q) e^{-\mu t} + q$
(`\eqref{constr}`). -/
@[expose] noncomputable def perfFun (p q μ t : ℝ) : ℝ :=
  (p - q) * Real.exp (-μ * t) + q

/-- Unfolding lemma for `perfFun`. -/
theorem perfFun_def (p q μ t : ℝ) : perfFun p q μ t = (p - q) * Real.exp (-μ * t) + q :=
  rfl

/-- At $t = 0$, the prescribed performance function evaluates to $p$. -/
@[simp]
theorem perfFun_zero (p q μ : ℝ) : perfFun p q μ 0 = p := by
  simp [perfFun]

/-- Bounds $q \le \psi(t) \le p$ for all $t \ge 0$ when $p \ge q$ and $\mu > 0$ (`\eqref{psib}`). -/
theorem perfFun_mem_Icc {p q μ t : ℝ} (hq : q ≤ p) (hμ : 0 < μ) (ht : 0 ≤ t) :
    perfFun p q μ t ∈ Set.Icc q p := by
  have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-μ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hpq : 0 ≤ p - q := sub_nonneg.mpr hq
  refine ⟨?_, ?_⟩
  · unfold perfFun
    nlinarith
  · unfold perfFun
    nlinarith

/-- Strict positivity $\psi(t) > 0$ for all $t \ge 0$ when $0 < q \le p$ and $\mu > 0$. -/
theorem perfFun_pos {p q μ t : ℝ} (hq0 : 0 < q) (hq : q ≤ p) (hμ : 0 < μ) (ht : 0 ≤ t) :
    0 < perfFun p q μ t :=
  lt_of_lt_of_le hq0 (perfFun_mem_Icc hq hμ ht).1

/-- Time derivative of the prescribed performance function $\psi(t)$ (`\eqref{psidb}`). -/
theorem hasDerivAt_perfFun (p q μ t : ℝ) :
    HasDerivAt (perfFun p q μ) (-μ * (p - q) * Real.exp (-μ * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -μ * s) (-μ) t := by
    simpa using (hasDerivAt_id t).const_mul (-μ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (p - q) * Real.exp (-μ * s))
      ((p - q) * (Real.exp (-μ * t) * -μ)) t :=
    (Real.hasDerivAt_exp (-μ * t) |>.comp t h1).const_mul (p - q)
  have h3 := h2.add_const q
  have hfn : (fun s : ℝ ↦ (p - q) * Real.exp (-μ * s) + q) = perfFun p q μ := rfl
  rw [hfn] at h3
  convert h3 using 1
  ring

/-- Derivative within any set $s \subseteq \mathbb{R}$ of the prescribed performance function
$\psi(t)$. -/
theorem hasDerivWithinAt_perfFun (p q μ t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (perfFun p q μ) (-μ * (p - q) * Real.exp (-μ * t)) s t :=
  (hasDerivAt_perfFun p q μ t).hasDerivWithinAt

/-- `perfFun p q μ` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_perfFun (p q μ : ℝ) : Differentiable ℝ (perfFun p q μ) :=
  fun t ↦ (hasDerivAt_perfFun p q μ t).differentiableAt

/-- Explicit formula for `deriv (perfFun p q μ) t`. -/
theorem deriv_perfFun_eq (p q μ t : ℝ) :
    deriv (perfFun p q μ) t = -μ * (p - q) * Real.exp (-μ * t) :=
  (hasDerivAt_perfFun p q μ t).deriv

/-- Bounds $\mu(q - p) \le \dot{\psi}(t) \le 0$ for all $t \ge 0$ (`\eqref{psidb}`). -/
theorem deriv_perfFun_mem_Icc {p q μ t : ℝ} (hq : q ≤ p) (hμ : 0 < μ) (ht : 0 ≤ t) :
    deriv (perfFun p q μ) t ∈ Set.Icc (μ * (q - p)) 0 := by
  rw [deriv_perfFun_eq]
  have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-μ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hpq : 0 ≤ p - q := sub_nonneg.mpr hq
  have hprod_nonneg : 0 ≤ (p - q) * Real.exp (-μ * t) := mul_nonneg hpq hexp_pos.le
  have hprod_le : (p - q) * Real.exp (-μ * t) ≤ p - q := mul_le_of_le_one_right hpq hexp_le
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Logarithmic derivative bound $\frac{\mu(q - p)}{p} \le \frac{\dot{\psi}(t)}{\psi(t)} \le 0$
for all $t \ge 0$ (`\eqref{dpsi1}`). -/
theorem deriv_perfFun_div_perfFun_mem_Icc {p q μ t : ℝ}
    (hq0 : 0 < q) (hq : q ≤ p) (hμ : 0 < μ) (ht : 0 ≤ t) :
    deriv (perfFun p q μ) t / perfFun p q μ t ∈ Set.Icc (μ * (q - p) / p) 0 := by
  have hψ := perfFun_mem_Icc hq hμ ht
  have hdψ := deriv_perfFun_mem_Icc hq hμ ht
  have hψ_pos : 0 < perfFun p q μ t := lt_of_lt_of_le hq0 hψ.1
  have hp_pos : 0 < p := lt_of_lt_of_le hq0 hq
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hdψ.2 hψ_pos.le⟩
  rw [div_le_div_iff₀ hp_pos hψ_pos, deriv_perfFun_eq, perfFun_def]
  have hexp_le : Real.exp (-μ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hid : (-μ * (p - q) * Real.exp (-μ * t)) * p -
      (μ * (q - p)) * ((p - q) * Real.exp (-μ * t) + q) =
      μ * ((p - q) * (q * (1 - Real.exp (-μ * t)))) := by ring
  have hpos : 0 ≤ μ * ((p - q) * (q * (1 - Real.exp (-μ * t)))) :=
    mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hq0.le (sub_nonneg.mpr hexp_le)))
  linarith

/-! ### Normalized auxiliary error $\theta = z / \psi$ -/

/-- Open interval $\bar{\mathbb{X}} = (-1, 1)$ in which normalized errors $\theta_i$ evolve. -/
def openUnitInterval : Set ℝ :=
  Set.Ioo (-1) 1

/-- Membership in `openUnitInterval` is equivalent to $|x| < 1$. -/
@[simp]
theorem mem_openUnitInterval_iff {x : ℝ} : x ∈ openUnitInterval ↔ |x| < 1 :=
  abs_lt.symm

/-- Normalized auxiliary error $\theta = z / \psi$ (`\eqref{theta}`). -/
@[expose] noncomputable def auxError (z ψ : ℝ) : ℝ :=
  z / ψ

/-- Unfolding lemma for `auxError`. -/
theorem auxError_def (z ψ : ℝ) : auxError z ψ = z / ψ :=
  rfl

/-- If $z / \psi \in (-1, 1)$ and $\psi > 0$, then $|z| < \psi$. -/
theorem abs_lt_of_auxError_mem {z ψ : ℝ} (hψ : 0 < ψ) (hθ : auxError z ψ ∈ openUnitInterval) :
    |z| < ψ := by
  rw [mem_openUnitInterval_iff, auxError, abs_div, abs_of_pos hψ, div_lt_one hψ] at hθ
  exact hθ

/-- Conversely, if $|z| < \psi$, then $z / \psi \in (-1, 1)$ (since $0 \le |z| < \psi$). -/
theorem auxError_mem_of_abs_lt {z ψ : ℝ} (hz : |z| < ψ) :
    auxError z ψ ∈ openUnitInterval := by
  have hψ : 0 < ψ := lt_of_le_of_lt (abs_nonneg z) hz
  rw [mem_openUnitInterval_iff, auxError, abs_div, abs_of_pos hψ, div_lt_one hψ]
  exact hz

/-- Quotient-rule derivative identity $\dot{\theta} = \frac{\dot{z}\psi - z\dot{\psi}}{\psi^2}$
(`\eqref{thetad}`). -/
theorem hasDerivAt_auxError {z ψ : ℝ → ℝ} {z' ψ' t : ℝ}
    (hz : HasDerivAt z z' t) (hψ : HasDerivAt ψ ψ' t) (hψ0 : ψ t ≠ 0) :
    HasDerivAt (fun s ↦ auxError (z s) (ψ s)) ((z' * ψ t - z t * ψ') / ψ t ^ 2) t :=
  hz.div hψ hψ0

/-- Rewritten derivative identity $\dot{\theta} = \frac{\dot{z} - \theta \dot{\psi}}{\psi}$
(`\eqref{newtheta}`). -/
theorem auxError_deriv_rewrite {z z' ψ ψ' : ℝ} (hψ0 : ψ ≠ 0) :
    (z' * ψ - z * ψ') / ψ ^ 2 = (z' - auxError z ψ * ψ') / ψ := by
  unfold auxError
  field_simp [hψ0]

/-! ### Approximation-free controller $\upsilon(\bar{v}, c, \theta)$
and gain $\phi(\bar{v}, c, \theta)$ -/

/-- Approximation-free control law
$\upsilon(\bar{v}, c, \theta) =
-\frac{2\bar{v}}{\pi}\arctan\left(\frac{\pi}{2c}\tan\left(\frac{\pi}{2}\theta\right)\right)$
(`\eqref{vi}`). -/
@[expose] noncomputable def approxFreeCtrl (vBar c θ : ℝ) : ℝ :=
  -(2 * vBar / Real.pi) * Real.arctan ((Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ))

/-- Unfolding lemma for `approxFreeCtrl`. -/
theorem approxFreeCtrl_def (vBar c θ : ℝ) :
    approxFreeCtrl vBar c θ =
      -(2 * vBar / Real.pi) * Real.arctan ((Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ)) :=
  rfl

/-- At $\theta = 0$, the approximation-free controller evaluates to $0$. -/
@[simp]
theorem approxFreeCtrl_zero (vBar c : ℝ) : approxFreeCtrl vBar c 0 = 0 := by
  simp [approxFreeCtrl]

/-- Analytical derivative $\phi(\bar{v}, c, \theta) = \frac{\mathrm{d}\upsilon}{\mathrm{d}\theta}
= -\frac{2\pi \bar{v} c}{(4c^2 - \pi^2)\cos^2(\frac{\pi}{2}\theta) + \pi^2}$ (`\eqref{phidr}`). -/
@[expose] noncomputable def ctrlGain (vBar c θ : ℝ) : ℝ :=
  -(2 * Real.pi * vBar * c) /
    ((4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2)

/-- Unfolding lemma for `ctrlGain`. -/
theorem ctrlGain_def (vBar c θ : ℝ) :
    ctrlGain vBar c θ =
      -(2 * Real.pi * vBar * c) /
        ((4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2) :=
  rfl

/-- Lower gain bound $\underline{\phi}_i$ (`\eqref{ran1}`). -/
noncomputable def phiLower (vBar c : ℝ) : ℝ :=
  if c < Real.pi / 2 then -(Real.pi * vBar / (2 * c)) else -(2 / Real.pi) * vBar * c

/-- Unfolding lemma for `phiLower`. -/
theorem phiLower_def (vBar c : ℝ) :
    phiLower vBar c =
      if c < Real.pi / 2 then -(Real.pi * vBar / (2 * c)) else -(2 / Real.pi) * vBar * c := by
  unfold phiLower
  rfl

/-- Explicit formula for `phiLower` when $c < \pi / 2$ (`\eqref{ran1}`). -/
theorem phiLower_of_lt {vBar c : ℝ} (hc : c < Real.pi / 2) :
    phiLower vBar c = -(Real.pi * vBar / (2 * c)) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)

/-- Explicit formula for `phiLower` when $c \ge \pi / 2$ (`\eqref{ran1}`). -/
theorem phiLower_of_ge {vBar c : ℝ} (hc : Real.pi / 2 ≤ c) :
    phiLower vBar c = -(2 / Real.pi) * vBar * c :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge hc h)

/-- Upper gain bound $\bar{\phi}_i$ (`\eqref{ran2}`). -/
noncomputable def phiUpper (vBar c : ℝ) : ℝ :=
  if c < Real.pi / 2 then -(2 / Real.pi) * vBar * c else -(Real.pi * vBar / (2 * c))

/-- Unfolding lemma for `phiUpper`. -/
theorem phiUpper_def (vBar c : ℝ) :
    phiUpper vBar c =
      if c < Real.pi / 2 then -(2 / Real.pi) * vBar * c else -(Real.pi * vBar / (2 * c)) := by
  unfold phiUpper
  rfl

/-- Explicit formula for `phiUpper` when $c < \pi / 2$ (`\eqref{ran2}`). -/
theorem phiUpper_of_lt {vBar c : ℝ} (hc : c < Real.pi / 2) :
    phiUpper vBar c = -(2 / Real.pi) * vBar * c :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)

/-- Explicit formula for `phiUpper` when $c \ge \pi / 2$ (`\eqref{ran2}`). -/
theorem phiUpper_of_ge {vBar c : ℝ} (hc : Real.pi / 2 ≤ c) :
    phiUpper vBar c = -(Real.pi * vBar / (2 * c)) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge hc h)

/-- When $c = \pi / 2$, `phiLower vBar (π / 2) = -vBar`. -/
@[simp]
theorem phiLower_pi_div_two (vBar : ℝ) : phiLower vBar (Real.pi / 2) = -vBar := by
  unfold phiLower
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- When $c = \pi / 2$, `phiUpper vBar (π / 2) = -vBar`. -/
@[simp]
theorem phiUpper_pi_div_two (vBar : ℝ) : phiUpper vBar (Real.pi / 2) = -vBar := by
  unfold phiUpper
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- For $\theta \in (-1, 1)$, $\frac{\pi}{2}\theta \in (-\frac{\pi}{2}, \frac{\pi}{2})$. -/
theorem pi_div_two_mul_mem_Ioo {θ : ℝ} (hθ : θ ∈ openUnitInterval) :
    (Real.pi / 2) * θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  rcases hθ with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- For $\theta \in (-1, 1)$, $\cos(\frac{\pi}{2}\theta) > 0$. -/
theorem cos_pi_div_two_mul_pos {θ : ℝ} (hθ : θ ∈ openUnitInterval) :
    0 < Real.cos ((Real.pi / 2) * θ) :=
  Real.cos_pos_of_mem_Ioo (pi_div_two_mul_mem_Ioo hθ)

/-- Positivity of the denominator $(4c^2 - \pi^2)\cos^2(\frac{\pi}{2}\theta) + \pi^2$
for all $c \ne 0$ and $\theta \in (-1, 1)$. -/
theorem ctrlGain_denom_pos {c θ : ℝ} (hc : c ≠ 0) (hθ : θ ∈ openUnitInterval) :
    0 < (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 := by
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * θ) := cos_pi_div_two_mul_pos hθ
  have hcos_sq_pos : 0 < (Real.cos ((Real.pi / 2) * θ)) ^ 2 := sq_pos_of_pos hcos_pos
  have hcos_sq_le : (Real.cos ((Real.pi / 2) * θ)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  by_cases hcase : 0 ≤ 4 * c ^ 2 - Real.pi ^ 2
  · have hmul : 0 ≤ (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 :=
      mul_nonneg hcase hcos_sq_pos.le
    linarith
  · push Not at hcase
    have hmul : (4 * c ^ 2 - Real.pi ^ 2) * 1 ≤
        (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 :=
      mul_le_mul_of_nonpos_left hcos_sq_le hcase.le
    linarith

/-- Exact derivative
$\frac{\mathrm{d}\upsilon}{\mathrm{d}\theta}(\theta) = \phi(\bar{v}, c, \theta)$
for $\theta \in (-1, 1)$ and $c \ne 0$ (`\eqref{phidr}`). -/
theorem hasDerivAt_approxFreeCtrl {vBar c θ : ℝ} (hc : c ≠ 0) (hθ : θ ∈ openUnitInterval) :
    HasDerivAt (approxFreeCtrl vBar c) (ctrlGain vBar c θ) θ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (Real.pi / 2) * x) (Real.pi / 2) θ := by
    simpa using (hasDerivAt_id θ).const_mul (Real.pi / 2)
  have htan : HasDerivAt (fun x : ℝ ↦ Real.tan ((Real.pi / 2) * x))
      ((1 / Real.cos ((Real.pi / 2) * θ) ^ 2) * (Real.pi / 2)) θ :=
    (Real.hasDerivAt_tan_of_mem_Ioo (pi_div_two_mul_mem_Ioo hθ)).comp θ hlin
  have harg : HasDerivAt (fun x : ℝ ↦ (Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * x))
      ((Real.pi / (2 * c)) * ((1 / Real.cos ((Real.pi / 2) * θ) ^ 2) * (Real.pi / 2))) θ :=
    htan.const_mul (Real.pi / (2 * c))
  have harctan := (Real.hasDerivAt_arctan _).comp θ harg
  have hfull := harctan.const_mul (-(2 * vBar / Real.pi))
  refine hfull.congr_deriv ?_
  unfold ctrlGain
  set u := (Real.pi / 2) * θ
  have hcos_ne : Real.cos u ≠ 0 := (cos_pi_div_two_mul_pos hθ).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_ne : (4 * c ^ 2 - Real.pi ^ 2) * Real.cos u ^ 2 + Real.pi ^ 2 ≠ 0 :=
    (ctrlGain_denom_pos hc hθ).ne'
  have htan_eq : Real.tan u = Real.sin u / Real.cos u := Real.tan_eq_sin_div_cos u
  have hpyth : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hden_eq : (4 * c ^ 2 - Real.pi ^ 2) * Real.cos u ^ 2 + Real.pi ^ 2 =
      Real.pi ^ 2 * Real.sin u ^ 2 + 4 * c ^ 2 * Real.cos u ^ 2 := by
    linear_combination -Real.pi ^ 2 * hpyth
  have hden2_ne : Real.pi ^ 2 * Real.sin u ^ 2 + 4 * c ^ 2 * Real.cos u ^ 2 ≠ 0 :=
    hden_eq ▸ hden_ne
  rw [htan_eq, hden_eq]
  have h1 : 1 + (Real.pi / (2 * c) * (Real.sin u / Real.cos u)) ^ 2 ≠ 0 := by positivity
  field_simp [hc, hcos_ne, hpi_ne, hden2_ne, h1]
  ring

/-- Derivative of `approxFreeCtrl vBar c` at $\theta \in (-1, 1)$. -/
theorem deriv_approxFreeCtrl_eq {vBar c θ : ℝ} (hc : c ≠ 0) (hθ : θ ∈ openUnitInterval) :
    deriv (approxFreeCtrl vBar c) θ = ctrlGain vBar c θ :=
  (hasDerivAt_approxFreeCtrl hc hθ).deriv

/-- Property (P1): $\phi(\bar{v}, c, \theta) \in [\underline{\phi}, \bar{\phi}]$
for all $\theta \in (-1, 1)$ when $\bar{v} > 0$ and $c > 0$ (`\eqref{vidrange}`). -/
theorem ctrlGain_mem_Icc {vBar c θ : ℝ} (hv : 0 < vBar) (hc : 0 < c) (hθ : θ ∈ openUnitInterval) :
    ctrlGain vBar c θ ∈ Set.Icc (phiLower vBar c) (phiUpper vBar c) := by
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * θ) := cos_pi_div_two_mul_pos hθ
  have hcos_sq_pos : 0 < (Real.cos ((Real.pi / 2) * θ)) ^ 2 := sq_pos_of_pos hcos_pos
  have hcos_sq_le : (Real.cos ((Real.pi / 2) * θ)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hden_pos :
      0 < (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 :=
    ctrlGain_denom_pos hc.ne' hθ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hneg_form : -(2 / Real.pi) * vBar * c = -(2 * vBar * c / Real.pi) := by ring
  unfold ctrlGain phiLower phiUpper
  by_cases hlt : c < Real.pi / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    have h4c_lt : 4 * c ^ 2 < Real.pi ^ 2 := by nlinarith
    have hdiff_neg : 4 * c ^ 2 - Real.pi ^ 2 < 0 := sub_neg.mpr h4c_lt
    have hmul_gt : (4 * c ^ 2 - Real.pi ^ 2) * 1 ≤
        (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 :=
      mul_le_mul_of_nonpos_left hcos_sq_le hdiff_neg.le
    have hmul_lt : (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hdiff_neg hcos_sq_pos
    have hden_ge : 4 * c ^ 2 ≤
        (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 := by
      linarith
    have hden_lt : (4 * c ^ 2 - Real.pi ^ 2) *
        (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 < Real.pi ^ 2 := by
      linarith
    refine ⟨?_, ?_⟩
    · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : 2 * Real.pi * vBar * c * (2 * c) = Real.pi * vBar * (4 * c ^ 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    · rw [hneg_form, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hden_pos]
      have h1 : 2 * vBar * c *
          ((4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2) ≤
          2 * vBar * c * Real.pi ^ 2 :=
        mul_le_mul_of_nonneg_left hden_lt.le (by positivity)
      have h2 : 2 * vBar * c * Real.pi ^ 2 = 2 * Real.pi * vBar * c * Real.pi := by ring
      linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]
    have h4c_ge : Real.pi ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    have hdiff_nonneg : 0 ≤ 4 * c ^ 2 - Real.pi ^ 2 := sub_nonneg.mpr h4c_ge
    have hmul_nonneg : 0 ≤ (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 :=
      mul_nonneg hdiff_nonneg hcos_sq_pos.le
    have hmul_le : (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 ≤
        (4 * c ^ 2 - Real.pi ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hcos_sq_le hdiff_nonneg
    have hden_ge : Real.pi ^ 2 ≤
        (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 := by
      linarith
    have hden_le : (4 * c ^ 2 - Real.pi ^ 2) *
        (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 ≤ 4 * c ^ 2 := by
      linarith
    refine ⟨?_, ?_⟩
    · rw [hneg_form, neg_div, neg_le_neg_iff, div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : 2 * vBar * c * Real.pi ^ 2 ≤
          2 * vBar * c *
            ((4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have h2 : 2 * Real.pi * vBar * c * Real.pi = 2 * vBar * c * Real.pi ^ 2 := by ring
      linarith
    · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hden_pos]
      have h1 : 2 * Real.pi * vBar * c * (2 * c) = Real.pi * vBar * (4 * c ^ 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hden_le (by positivity)

/-- Property (P1) sharp case for $c > \pi / 2$:
$\phi(\bar{v}, c, \theta) \in (\underline{\phi}, \bar{\phi}]$ (`\eqref{vidrange}`). -/
theorem ctrlGain_mem_Ioc_of_gt {vBar c θ : ℝ} (hv : 0 < vBar) (hc : Real.pi / 2 < c)
    (hθ : θ ∈ openUnitInterval) :
    ctrlGain vBar c θ ∈ Set.Ioc (phiLower vBar c) (phiUpper vBar c) := by
  have hc_pos : 0 < c := lt_trans (half_pos Real.pi_pos) hc
  have hmem := ctrlGain_mem_Icc hv hc_pos hθ
  refine ⟨?_, hmem.2⟩
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * θ) := cos_pi_div_two_mul_pos hθ
  have hcos_sq_pos : 0 < (Real.cos ((Real.pi / 2) * θ)) ^ 2 := sq_pos_of_pos hcos_pos
  have hden_pos :
      0 < (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 :=
    ctrlGain_denom_pos hc_pos.ne' hθ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hneg_form : -(2 / Real.pi) * vBar * c = -(2 * vBar * c / Real.pi) := by ring
  unfold ctrlGain phiLower
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hc h))]
  have h4c_gt : Real.pi ^ 2 < 4 * c ^ 2 := by nlinarith
  have hdiff_pos : 0 < 4 * c ^ 2 - Real.pi ^ 2 := sub_pos.mpr h4c_gt
  have hmul_pos : 0 < (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 :=
    mul_pos hdiff_pos hcos_sq_pos
  have hden_gt : Real.pi ^ 2 <
      (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 := by
    linarith
  rw [hneg_form, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ hden_pos (by positivity)]
  have h1 : 2 * vBar * c * Real.pi ^ 2 <
      2 * vBar * c *
        ((4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2) :=
    mul_lt_mul_of_pos_left hden_gt (by positivity)
  have h2 : 2 * Real.pi * vBar * c * Real.pi = 2 * vBar * c * Real.pi ^ 2 := by ring
  linarith

/-- Property (P1) sharp case for $0 < c < \pi / 2$:
$\phi(\bar{v}, c, \theta) \in [\underline{\phi}, \bar{\phi})$ (`\eqref{vidrange}`). -/
theorem ctrlGain_mem_Ico_of_lt {vBar c θ : ℝ} (hv : 0 < vBar) (hc0 : 0 < c)
    (hc : c < Real.pi / 2) (hθ : θ ∈ openUnitInterval) :
    ctrlGain vBar c θ ∈ Set.Ico (phiLower vBar c) (phiUpper vBar c) := by
  have hmem := ctrlGain_mem_Icc hv hc0 hθ
  refine ⟨hmem.1, ?_⟩
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * θ) := cos_pi_div_two_mul_pos hθ
  have hcos_sq_pos : 0 < (Real.cos ((Real.pi / 2) * θ)) ^ 2 := sq_pos_of_pos hcos_pos
  have hden_pos :
      0 < (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 :=
    ctrlGain_denom_pos hc0.ne' hθ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hneg_form : -(2 / Real.pi) * vBar * c = -(2 * vBar * c / Real.pi) := by ring
  rw [phiUpper_of_lt hc, hneg_form, ctrlGain_def, neg_div, neg_lt_neg_iff,
    div_lt_div_iff₀ (by positivity) hden_pos]
  have h4c_lt : 4 * c ^ 2 < Real.pi ^ 2 := by nlinarith
  have hdiff_neg : 4 * c ^ 2 - Real.pi ^ 2 < 0 := sub_neg.mpr h4c_lt
  have hmul_neg : (4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hdiff_neg hcos_sq_pos
  have hden_lt : (4 * c ^ 2 - Real.pi ^ 2) *
      (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2 < Real.pi ^ 2 := by
    linarith
  have h1 : 2 * vBar * c *
      ((4 * c ^ 2 - Real.pi ^ 2) * (Real.cos ((Real.pi / 2) * θ)) ^ 2 + Real.pi ^ 2) <
      2 * vBar * c * Real.pi ^ 2 :=
    mul_lt_mul_of_pos_left hden_lt (by positivity)
  have h2 : 2 * vBar * c * Real.pi ^ 2 = 2 * Real.pi * vBar * c * Real.pi := by ring
  linarith

/-- At $\theta = 0$, $\phi(\bar{v}, c, 0) = \underline{\phi}$ when $0 < c < \pi / 2$
(`\eqref{vidrange}`). -/
theorem ctrlGain_zero_of_lt {vBar c : ℝ} (hc0 : 0 < c) (hc : c < Real.pi / 2) :
    ctrlGain vBar c 0 = phiLower vBar c := by
  rw [ctrlGain_def, phiLower_of_lt hc]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one, sub_add_cancel]
  have hc_ne : c ≠ 0 := hc0.ne'
  field_simp [hc_ne]
  ring

/-- At $\theta = 0$, $\phi(\bar{v}, c, 0) = \bar{\phi}$ when $c \ge \pi / 2$
(`\eqref{vidrange}`). -/
theorem ctrlGain_zero_of_ge {vBar c : ℝ} (hc : Real.pi / 2 ≤ c) :
    ctrlGain vBar c 0 = phiUpper vBar c := by
  rw [ctrlGain_def, phiUpper_of_ge hc]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one, sub_add_cancel]
  have hc_ne : c ≠ 0 := (lt_of_lt_of_le (half_pos Real.pi_pos) hc).ne'
  field_simp [hc_ne]
  ring

/-- Property (P2): $\phi(\bar{v}, c, \theta) < 0$ for all $\theta \in (-1, 1)$ when $\bar{v} > 0$
and $c > 0$ (`\eqref{deriv}`). -/
theorem ctrlGain_neg {vBar c θ : ℝ} (hv : 0 < vBar) (hc : 0 < c) (hθ : θ ∈ openUnitInterval) :
    ctrlGain vBar c θ < 0 := by
  unfold ctrlGain
  have hden_pos := ctrlGain_denom_pos hc.ne' hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum_pos : 0 < 2 * Real.pi * vBar * c := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos

/-- Upper gain bound $\bar{\phi} < 0$ when $\bar{v} > 0$ and $c > 0$. -/
theorem phiUpper_neg {vBar c : ℝ} (hv : 0 < vBar) (hc : 0 < c) :
    phiUpper vBar c < 0 := by
  unfold phiUpper
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs
  · have : 0 < (2 / Real.pi) * vBar * c := by positivity
    linarith
  · have : 0 < Real.pi * vBar / (2 * c) := by positivity
    linarith

/-- Magnitude bound $|\phi(\bar{v}, c, \theta)| \le |\underline{\phi}|$
for all $\theta \in (-1, 1)$. -/
theorem abs_ctrlGain_le_abs_phiLower {vBar c θ : ℝ}
    (hv : 0 < vBar) (hc : 0 < c) (hθ : θ ∈ openUnitInterval) :
    |ctrlGain vBar c θ| ≤ |phiLower vBar c| := by
  have hmem := ctrlGain_mem_Icc hv hc hθ
  have hneg := ctrlGain_neg hv hc hθ
  have hlow_neg : phiLower vBar c < 0 := lt_of_le_of_lt hmem.1 hneg
  rw [abs_of_neg hneg, abs_of_neg hlow_neg]
  linarith [hmem.1]

/-- Property (P3): $|\upsilon(\bar{v}, c, \theta)| < \bar{v}$ for all $\theta \in (-1, 1)$
when $\bar{v} > 0$ (`\eqref{vib}`). -/
theorem abs_approxFreeCtrl_lt {vBar c θ : ℝ} (hv : 0 < vBar) :
    |approxFreeCtrl vBar c θ| < vBar := by
  unfold approxFreeCtrl
  have hpi : 0 < Real.pi := Real.pi_pos
  have harctan : |Real.arctan ((Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ))| <
      Real.pi / 2 := by
    rw [abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * vBar / Real.pi)]
  calc
    (2 * vBar / Real.pi) * |Real.arctan ((Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ))| <
        (2 * vBar / Real.pi) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left harctan (by positivity)
    _ = vBar := by field_simp [hpi.ne']

/-- Left-hand boundary limit $\lim_{\theta \uparrow 1} \upsilon(\bar{v}, c, \theta) = -\bar{v}$
for $c > 0$ (`\eqref{liminff}`). -/
theorem tendsto_approxFreeCtrl_one {vBar c : ℝ} (hc : 0 < c) :
    Tendsto (approxFreeCtrl vBar c) (𝓝[<] (1 : ℝ)) (𝓝 (-vBar)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlin : Tendsto (fun θ : ℝ ↦ (Real.pi / 2) * θ) (𝓝[<] (1 : ℝ)) (𝓝[<] (Real.pi / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun θ (hθ : θ < 1) ↦ ?_⟩
    · have hc1 : Tendsto (fun θ : ℝ ↦ (Real.pi / 2) * θ) (𝓝 (1 : ℝ)) (𝓝 ((Real.pi / 2) * 1)) :=
        tendsto_id.const_mul (Real.pi / 2)
      rw [mul_one] at hc1
      exact hc1.mono_left nhdsWithin_le_nhds
    · change (Real.pi / 2) * θ < Real.pi / 2
      nlinarith
  have htan : Tendsto (fun θ : ℝ ↦ Real.tan ((Real.pi / 2) * θ)) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_tan_pi_div_two.comp hlin
  have hscale : Tendsto (fun θ : ℝ ↦ (Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ))
      (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < Real.pi / (2 * c)) htan
  have harctan : Tendsto (fun θ : ℝ ↦
      Real.arctan ((Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hscale
  have hfull : Tendsto (approxFreeCtrl vBar c) (𝓝[<] (1 : ℝ))
      (𝓝 (-(2 * vBar / Real.pi) * (Real.pi / 2))) :=
    harctan.const_mul (-(2 * vBar / Real.pi))
  convert hfull using 2
  field_simp [hpi.ne']

/-- Right-hand boundary limit $\lim_{\theta \downarrow -1} \upsilon(\bar{v}, c, \theta) = \bar{v}$
for $c > 0$ (`\eqref{limsupp}`). -/
theorem tendsto_approxFreeCtrl_neg_one {vBar c : ℝ} (hc : 0 < c) :
    Tendsto (approxFreeCtrl vBar c) (𝓝[>] (-1 : ℝ)) (𝓝 vBar) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlin : Tendsto (fun θ : ℝ ↦ (Real.pi / 2) * θ) (𝓝[>] (-1 : ℝ))
      (𝓝[>] (-(Real.pi / 2))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun θ (hθ : -1 < θ) ↦ ?_⟩
    · have hc1 : Tendsto (fun θ : ℝ ↦ (Real.pi / 2) * θ) (𝓝 (-1 : ℝ))
          (𝓝 ((Real.pi / 2) * (-1))) :=
        tendsto_id.const_mul (Real.pi / 2)
      rw [mul_neg_one] at hc1
      exact hc1.mono_left nhdsWithin_le_nhds
    · change -(Real.pi / 2) < (Real.pi / 2) * θ
      nlinarith
  have htan : Tendsto (fun θ : ℝ ↦ Real.tan ((Real.pi / 2) * θ)) (𝓝[>] (-1 : ℝ)) atBot :=
    Real.tendsto_tan_neg_pi_div_two.comp hlin
  have hscale : Tendsto (fun θ : ℝ ↦ (Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ))
      (𝓝[>] (-1 : ℝ)) atBot :=
    Tendsto.const_mul_atBot (by positivity : 0 < Real.pi / (2 * c)) htan
  have harctan : Tendsto (fun θ : ℝ ↦
      Real.arctan ((Real.pi / (2 * c)) * Real.tan ((Real.pi / 2) * θ)))
      (𝓝[>] (-1 : ℝ)) (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp hscale
  have hfull : Tendsto (approxFreeCtrl vBar c) (𝓝[>] (-1 : ℝ))
      (𝓝 (-(2 * vBar / Real.pi) * (-(Real.pi / 2)))) :=
    harctan.const_mul (-(2 * vBar / Real.pi))
  convert hfull using 2
  field_simp [hpi.ne']

end Papers.arxiv_2304_11198

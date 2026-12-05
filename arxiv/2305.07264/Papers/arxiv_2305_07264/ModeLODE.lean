module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mode-`l` Radial ODEs and Green's Operator

Homogeneous fundamental solutions $F_1, F_2$, Wronskian identities, variation-of-parameters
Green's operator `modeLGreen`, pointwise $C^2$ ODE satisfaction on $(0, R)$ across both
regimes $1 - 2\alpha < l$ and $l \le 1 - 2\alpha$, linearity under subtraction, and continuity
on $[0, R]$ in the non-quantized regime $\alpha > -1$, $\alpha \notin \mathbb{N}$.

## Main declarations

* `modeLSol1`, `modeLSol2`, `modeLWronskianConst`: mode-$l$ homogeneous solutions and Wronskian
  constant $2l(1 - (l/(1+\alpha))^2)$, with non-vanishing, sharp bounds, ODEs, and Wronskian.
* `modeLGreen`, `modeLGreen_zero`, `modeLGreen_sub`, `modeLGreen_ode`,
  `modeLGreen_continuousOn`: mode-$l$ Green's operator across all $\alpha > -1$ and $l \ge 1$.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2: `\label{equ-l}` and
`\label{two-fun}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter MeasureTheory Set Topology
open scoped ContDiff Topology

/-! ### Mode-`l` Homogeneous Solutions and Wronskian -/

/-- First homogeneous radial solution `F₁(r)` for angular mode `l ≥ 1`. -/
def modeLSol1 (α : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (((l : ℝ) / (1 + α) + 1) * r ^ l + ((l : ℝ) / (1 + α) - 1) * r ^ ((l : ℝ) + 2 * (1 + α))) /
    (1 + r ^ (2 * (1 + α)))
/-- Definitional unfolding of `modeLSol1`. -/
theorem modeLSol1_def (α : ℝ) (l : ℕ) (r : ℝ) :
    modeLSol1 α l r = (((l : ℝ) / (1 + α) + 1) * r ^ l +
      ((l : ℝ) / (1 + α) - 1) * r ^ ((l : ℝ) + 2 * (1 + α))) / (1 + r ^ (2 * (1 + α))) := by rfl
@[simp] theorem modeLSol1_zero {α : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) :
    modeLSol1 α l 0 = 0 := by
  have hp1 : (l : ℝ) + 2 * (1 + α) ≠ 0 := by have : (0 : ℝ) < l := Nat.cast_pos.mpr hl; linarith
  simp [modeLSol1, zero_pow (Nat.one_le_iff_ne_zero.mp hl), Real.zero_rpow hp1,
    Real.zero_rpow (by linarith : 2 * (1 + α) ≠ 0)]

/-- Second homogeneous radial solution `F₂(r)` for angular mode `l ≥ 1`. -/
def modeLSol2 (α : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (((l : ℝ) / (1 + α) + 1) * r ^ (-(l : ℝ) + 2 * (1 + α)) +
    ((l : ℝ) / (1 + α) - 1) * r ^ (-(l : ℝ))) / (1 + r ^ (2 * (1 + α)))
/-- Definitional unfolding of `modeLSol2`. -/
theorem modeLSol2_def (α : ℝ) (l : ℕ) (r : ℝ) :
    modeLSol2 α l r = (((l : ℝ) / (1 + α) + 1) * r ^ (-(l : ℝ) + 2 * (1 + α)) +
      ((l : ℝ) / (1 + α) - 1) * r ^ (-(l : ℝ))) / (1 + r ^ (2 * (1 + α))) := by rfl

/-- Wronskian constant `2 * l * (1 - (l / (1 + α)) ^ 2)` for angular mode `l`. -/
def modeLWronskianConst (α : ℝ) (l : ℕ) : ℝ := 2 * (l : ℝ) * (1 - ((l : ℝ) / (1 + α)) ^ 2)
/-- Definitional unfolding of `modeLWronskianConst`. -/
theorem modeLWronskianConst_def (α : ℝ) (l : ℕ) :
    modeLWronskianConst α l = 2 * (l : ℝ) * (1 - ((l : ℝ) / (1 + α)) ^ 2) := by rfl

/-- Non-vanishing of `modeLWronskianConst α l` for `-1 < α`, `α ∉ ℕ`, and `1 ≤ l`. -/
theorem modeLWronskianConst_ne_zero {α : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    {l : ℕ} (hl : 1 ≤ l) : modeLWronskianConst α l ≠ 0 := by
  have hα1 : 0 < 1 + α := by linarith
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  intro h0; rw [modeLWronskianConst, mul_eq_zero] at h0
  rcases h0 with h2l | hsq
  · linarith
  · have hdiv_pos : 0 < (l : ℝ) / (1 + α) := div_pos hl_pos hα1
    have h2 : (l : ℝ) = 1 + α := (div_eq_one_iff_eq hα1.ne').mp (by nlinarith)
    exact hα_nat (l - 1) (by rw [Nat.cast_sub hl, Nat.cast_one]; linarith)

private lemma abs_linear_div_one_add_le {A B s M : ℝ} (hs : 0 ≤ s)
    (hA : |A| ≤ M) (hB : |B| ≤ M) : |(A + B * s) / (1 + s)| ≤ M := by
  have h1s : 0 < 1 + s := by linarith
  rw [abs_div, abs_of_pos h1s, div_le_iff₀ h1s]
  calc |A + B * s| ≤ |A| + |B| * s :=
      (abs_add_le A (B * s)).trans_eq (by rw [abs_mul, abs_of_nonneg hs])
    _ ≤ M + M * s := add_le_add hA (mul_le_mul_of_nonneg_right hB hs)
    _ = M * (1 + s) := by ring

/-- Global sharp bound `|modeLSol1 α l r| ≤ (l / (1 + α) + 1) * r ^ l` for `-1 < α`, `1 ≤ l`,
and `0 ≤ r`. -/
theorem abs_modeLSol1_le {α r : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hr : 0 ≤ r) :
    |modeLSol1 α l r| ≤ ((l : ℝ) / (1 + α) + 1) * r ^ l := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp [modeLSol1_zero hα hl, zero_pow (Nat.one_le_iff_ne_zero.mp hl)]
  · have ha : 0 < (l : ℝ) / (1 + α) := div_pos (Nat.cast_pos.mpr hl) (by linarith)
    have hsplit : modeLSol1 α l r = r ^ l * ((((l : ℝ) / (1 + α) + 1) +
        ((l : ℝ) / (1 + α) - 1) * r ^ (2 * (1 + α))) / (1 + r ^ (2 * (1 + α)))) := by
      rw [modeLSol1, Real.rpow_add hr0, Real.rpow_natCast]; ring
    rw [hsplit, abs_mul, abs_of_pos (pow_pos hr0 l), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_linear_div_one_add_le (Real.rpow_nonneg hr0.le _)
      (by rw [abs_of_pos (by linarith)]) (abs_le.mpr ⟨by linarith, by linarith⟩))
      (pow_nonneg hr0.le l)

/-- Global sharp bound `|modeLSol2 α l r| ≤ (l / (1 + α) + 1) * r ^ (-l)` for `-1 < α`, `1 ≤ l`,
and `0 < r`. -/
theorem abs_modeLSol2_le {α r : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hr : 0 < r) :
    |modeLSol2 α l r| ≤ ((l : ℝ) / (1 + α) + 1) * r ^ (-(l : ℝ)) := by
  have ha : 0 < (l : ℝ) / (1 + α) := div_pos (Nat.cast_pos.mpr hl) (by linarith)
  have hsplit : modeLSol2 α l r = r ^ (-(l : ℝ)) * ((((l : ℝ) / (1 + α) - 1) +
      ((l : ℝ) / (1 + α) + 1) * r ^ (2 * (1 + α))) / (1 + r ^ (2 * (1 + α)))) := by
    rw [modeLSol2, Real.rpow_add hr]; ring
  rw [hsplit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_linear_div_one_add_le (Real.rpow_nonneg hr.le _)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (by rw [abs_of_pos (by linarith)]))
    (Real.rpow_nonneg hr.le _)

/-- Rewrite `Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α)))` as `(1 + r ^ (2 + 2 * α))⁻¹ ^ 2`. -/
lemma exp_neg_two_log_one_add {α r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) = (1 + r ^ (2 + 2 * α))⁻¹ ^ 2 := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by linarith [Real.rpow_nonneg hr (2 + 2 * α)]
  rw [mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hpos,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]

private lemma rpow_one_add_two_mul {α r : ℝ} (hr : 0 < r) :
    r ^ (1 + 2 * α) = r ^ (2 * α) * r := by
  rw [show (1 + 2 * α : ℝ) = 2 * α + 1 by ring, Real.rpow_add hr, Real.rpow_one]

private lemma rpow_two_add_two_mul {α r : ℝ} (hr : 0 < r) :
    r ^ (2 + 2 * α) = r ^ (2 * α) * r ^ 2 := by
  rw [show (2 + 2 * α : ℝ) = 2 * α + 2 by ring, Real.rpow_add hr, Real.rpow_two]

/-- Auxiliary radial profile `(1 - r ^ (2 + 2 * α)) / (1 + r ^ (2 + 2 * α))` used in the shared
ODE computation. -/
def bubbleU (α r : ℝ) : ℝ := (1 - r ^ (2 + 2 * α)) / (1 + r ^ (2 + 2 * α))
/-- Definitional unfolding of `bubbleU`. -/
theorem bubbleU_def (α r : ℝ) :
    bubbleU α r = (1 - r ^ (2 + 2 * α)) / (1 + r ^ (2 + 2 * α)) := by rfl

private lemma hasDerivAt_bubbleU {α r : ℝ} (hr : 0 < r) :
    HasDerivAt (bubbleU α) (-4 * (1 + α) * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2) r := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have h1 := ((Real.hasDerivAt_rpow_const (p := 2 + 2 * α) (Or.inl hr.ne')).const_sub
    1).congr_deriv (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
  have h2 := ((Real.hasDerivAt_rpow_const (p := 2 + 2 * α) (Or.inl hr.ne')).const_add
    1).congr_deriv (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
  exact (h1.fun_div h2 hpos.ne').congr_deriv (by field_simp [hpos.ne']; ring)

private lemma contDiffAt_bubbleU {α r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (bubbleU α) r :=
  (contDiffAt_const.sub (Real.contDiffAt_rpow_const_of_ne hr.ne')).div
    (contDiffAt_const.add (Real.contDiffAt_rpow_const_of_ne hr.ne')) (by positivity)

private lemma hasDerivAt_deriv_bubbleU {α r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (bubbleU α))
      ((-4 * (1 + α) * ((1 + 2 * α) * r ^ (2 * α)) * (1 + r ^ (2 + 2 * α)) ^ 2 -
        (-4 * (1 + α) * r ^ (1 + 2 * α)) *
          (2 * (1 + r ^ (2 + 2 * α)) * ((2 + 2 * α) * r ^ (1 + 2 * α)))) /
        ((1 + r ^ (2 + 2 * α)) ^ 2) ^ 2) r := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have hev : deriv (bubbleU α) =ᶠ[𝓝 r] fun x : ℝ ↦
      -4 * (1 + α) * x ^ (1 + 2 * α) / (1 + x ^ (2 + 2 * α)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (hasDerivAt_bubbleU hx).deriv
  have hnum := ((Real.hasDerivAt_rpow_const (p := 1 + 2 * α) (Or.inl hr.ne')).const_mul
    (-4 * (1 + α))).congr_deriv (by rw [show (1 + 2 * α) - 1 = 2 * α by ring])
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ (2 + 2 * α)) ^ 2)
      (2 * (1 + r ^ (2 + 2 * α)) * ((2 + 2 * α) * r ^ (1 + 2 * α))) r := by
    have hbase := ((Real.hasDerivAt_rpow_const (p := 2 + 2 * α) (Or.inl hr.ne')).const_add
      1).congr_deriv (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
    exact (hbase.fun_pow 2).congr_deriv (by push_cast; norm_num)
  exact (hnum.fun_div hden (pow_ne_zero 2 hpos.ne')).congr_of_eventuallyEq hev

/-- Shared `C²` radial-product ODE computation for `f(r) = c * p(r) * (γ + bubbleU α r)`. -/
lemma radial_u_comb_ode {α σ γ c r : ℝ} (hα : -1 < α) (hr : 0 < r)
    {p f : ℝ → ℝ} (hp_c2 : ContDiffAt ℝ 2 p r)
    (hp_d : ∀ x : ℝ, 0 < x → HasDerivAt p (σ * x⁻¹ * p x) x)
    (hf_ev : f =ᶠ[𝓝 r] fun x : ℝ ↦ c * p x * (γ + bubbleU α x)) :
    ContDiffAt ℝ 2 f r ∧
      HasDerivAt f (c * p r * (σ * r⁻¹ * (γ + bubbleU α r) + deriv (bubbleU α) r)) r ∧
      deriv (deriv f) r + r⁻¹ * deriv f r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          σ ^ 2 * r⁻¹ ^ 2) * f r =
        c * (γ - σ / (1 + α)) * p r *
          (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α)))) := by
  have hα1 : 1 + α ≠ 0 := by linarith
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have hc2 : ContDiffAt ℝ 2 f r := ((contDiffAt_const.mul hp_c2).mul
    (contDiffAt_const.add (contDiffAt_bubbleU hr))).congr_of_eventuallyEq hf_ev
  have hd_fun : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ ↦ c * p t * (γ + bubbleU α t))
      (c * p x * (σ * x⁻¹ * (γ + bubbleU α x) + deriv (bubbleU α) x)) x := fun x hx ↦ by
    have h1 := ((hp_d x hx).const_mul c).fun_mul ((hasDerivAt_bubbleU (α := α) hx).const_add γ)
    rw [← (hasDerivAt_bubbleU (α := α) hx).deriv] at h1; exact h1.congr_deriv (by ring)
  have hdf := (hd_fun r hr).congr_of_eventuallyEq hf_ev
  refine ⟨hc2, hdf, ?_⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := eventually_nhds_iff.mp hf_ev
  have hdf_ev : deriv f =ᶠ[𝓝 r] fun x : ℝ ↦
      c * p x * (σ * x⁻¹ * (γ + bubbleU α x) + deriv (bubbleU α) x) := by
    filter_upwards [isOpen_iff_mem_nhds.mp hs_eq.1 r hs_eq.2, Ioi_mem_nhds hr] with x hxs hx0
    exact ((hd_fun x hx0).congr_of_eventuallyEq
      (eventually_nhds_iff.mpr ⟨s, hs_mem, hs_eq.1, hxs⟩)).deriv
  have hd_inner : HasDerivAt (fun x : ℝ ↦ σ * x⁻¹ * (γ + bubbleU α x) + deriv (bubbleU α) x)
      (σ * (-(r ^ 2)⁻¹ * (γ + bubbleU α r) + r⁻¹ * deriv (bubbleU α) r) +
        ((-4 * (1 + α) * ((1 + 2 * α) * r ^ (2 * α)) * (1 + r ^ (2 + 2 * α)) ^ 2 -
          (-4 * (1 + α) * r ^ (1 + 2 * α)) *
            (2 * (1 + r ^ (2 + 2 * α)) * ((2 + 2 * α) * r ^ (1 + 2 * α)))) /
          ((1 + r ^ (2 + 2 * α)) ^ 2) ^ 2)) r := by
    have h1 := ((hasDerivAt_inv hr.ne').fun_mul
      ((hasDerivAt_bubbleU (α := α) hr).const_add γ)).const_mul σ
    rw [← (hasDerivAt_bubbleU (α := α) hr).deriv] at h1
    exact (h1.fun_add (hasDerivAt_deriv_bubbleU (α := α) hr)).congr_of_eventuallyEq
      (EventuallyEq.of_eq (by funext x; ring))
  have hd2 := (((hp_d r hr).const_mul c).fun_mul hd_inner).congr_of_eventuallyEq hdf_ev
  rw [hd2.deriv, hdf.deriv, hf_ev.self_of_nhds]; dsimp only
  rw [(hasDerivAt_bubbleU (α := α) hr).deriv, exp_neg_two_log_one_add hr.le, inv_pow, bubbleU,
    rpow_one_add_two_mul hr, rpow_two_add_two_mul hr]
  have hne : 1 + r ^ (2 * α) * r ^ 2 ≠ 0 := by rw [← rpow_two_add_two_mul hr]; exact hpos.ne'
  field_simp [hr.ne', hα1, hne]; ring

private lemma hasDerivAt_pow_pos {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ x ^ l) ((l : ℝ) * r⁻¹ * r ^ l) r :=
  (hasDerivAt_pow l r).congr_deriv (by
    rw [show r ^ l = r ^ (l - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hl]]
    field_simp [hr.ne'])

private lemma hasDerivAt_inv_pow_pos {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ (x ^ l)⁻¹) ((-(l : ℝ)) * r⁻¹ * (r ^ l)⁻¹) r :=
  ((hasDerivAt_pow_pos hl hr).inv (pow_ne_zero l hr.ne')).congr_deriv (by
    have hne : r ^ l ≠ 0 := pow_ne_zero l hr.ne'; field_simp [hr.ne', hne])

private lemma modeLSol1_eventuallyEq {α r : ℝ} (hα : -1 < α) (l : ℕ) (hr : 0 < r) :
    modeLSol1 α l =ᶠ[𝓝 r] fun x : ℝ ↦ 1 * x ^ l * ((l : ℝ) / (1 + α) + bubbleU α x) := by
  have hα1 : 1 + α ≠ 0 := by linarith
  filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x)
  have hpos : 0 < 1 + x ^ (2 + 2 * α) := by positivity
  rw [modeLSol1, bubbleU, Real.rpow_add hx, Real.rpow_natCast,
    show 2 * (1 + α) = 2 + 2 * α by ring]; field_simp [hα1, hpos.ne']; ring

private lemma modeLSol2_eventuallyEq {α r : ℝ} (hα : -1 < α) (l : ℕ) (hr : 0 < r) :
    modeLSol2 α l =ᶠ[𝓝 r]
      fun x : ℝ ↦ (-1) * (x ^ l)⁻¹ * ((-(l : ℝ)) / (1 + α) + bubbleU α x) := by
  have hα1 : 1 + α ≠ 0 := by linarith
  filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x)
  have hpos : 0 < 1 + x ^ (2 + 2 * α) := by positivity
  have hxp : x ^ l ≠ 0 := pow_ne_zero l hx.ne'
  rw [modeLSol2, bubbleU, Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_natCast,
    show 2 * (1 + α) = 2 + 2 * α by ring]; field_simp [hα1, hpos.ne', hxp]; ring

/-- `modeLSol1 α l` is `C²` at every `0 < r` and solves the homogeneous mode-`l` radial ODE
for `-1 < α` and `1 ≤ l`. -/
theorem modeLSol1_ode {α r : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hr : 0 < r) :
    ContDiffAt ℝ 2 (modeLSol1 α l) r ∧
      deriv (deriv (modeLSol1 α l)) r + r⁻¹ * deriv (modeLSol1 α l) r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          (l : ℝ) ^ 2 * r⁻¹ ^ 2) * modeLSol1 α l r = 0 := by
  have h := radial_u_comb_ode (p := fun x : ℝ ↦ x ^ l) (σ := (l : ℝ)) (γ := (l : ℝ) / (1 + α))
    (c := 1) hα hr (contDiffAt_fun_id.pow l) (fun _ hx ↦ hasDerivAt_pow_pos hl hx)
    (modeLSol1_eventuallyEq hα l hr)
  exact ⟨h.1, by simpa [sub_self] using h.2.2⟩

/-- `modeLSol2 α l` is `C²` at every `0 < r` and solves the homogeneous mode-`l` radial ODE
for `-1 < α` and `1 ≤ l`. -/
theorem modeLSol2_ode {α r : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hr : 0 < r) :
    ContDiffAt ℝ 2 (modeLSol2 α l) r ∧
      deriv (deriv (modeLSol2 α l)) r + r⁻¹ * deriv (modeLSol2 α l) r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          (l : ℝ) ^ 2 * r⁻¹ ^ 2) * modeLSol2 α l r = 0 := by
  have h := radial_u_comb_ode (p := fun x : ℝ ↦ (x ^ l)⁻¹) (σ := -(l : ℝ))
    (γ := (-(l : ℝ)) / (1 + α)) (c := -1) hα hr
    ((contDiffAt_fun_id.pow l).inv (pow_ne_zero l hr.ne'))
    (fun _ hx ↦ hasDerivAt_inv_pow_pos hl hx) (modeLSol2_eventuallyEq hα l hr)
  exact ⟨h.1, by simpa [neg_sq, sub_self] using h.2.2⟩

/-- Wronskian of `modeLSol1 α l` and `modeLSol2 α l` at `0 < r` for `-1 < α` and `1 ≤ l`. -/
theorem modeL_wronskian {α r : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hr : 0 < r) :
    modeLSol1 α l r * deriv (modeLSol2 α l) r -
      deriv (modeLSol1 α l) r * modeLSol2 α l r = modeLWronskianConst α l * r⁻¹ := by
  have hα1 : 1 + α ≠ 0 := by linarith
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have h1 := radial_u_comb_ode (p := fun x : ℝ ↦ x ^ l) (σ := (l : ℝ)) (γ := (l : ℝ) / (1 + α))
    (c := 1) hα hr (contDiffAt_fun_id.pow l) (fun _ hx ↦ hasDerivAt_pow_pos hl hx)
    (modeLSol1_eventuallyEq hα l hr)
  have h2 := radial_u_comb_ode (p := fun x : ℝ ↦ (x ^ l)⁻¹) (σ := -(l : ℝ))
    (γ := (-(l : ℝ)) / (1 + α)) (c := -1) hα hr
    ((contDiffAt_fun_id.pow l).inv (pow_ne_zero l hr.ne'))
    (fun _ hx ↦ hasDerivAt_inv_pow_pos hl hx) (modeLSol2_eventuallyEq hα l hr)
  rw [h1.2.1.deriv, h2.2.1.deriv, (modeLSol1_eventuallyEq hα l hr).self_of_nhds,
    (modeLSol2_eventuallyEq hα l hr).self_of_nhds]; dsimp only
  rw [(hasDerivAt_bubbleU (α := α) hr).deriv, modeLWronskianConst, bubbleU,
    rpow_one_add_two_mul hr, rpow_two_add_two_mul hr]
  have hne : 1 + r ^ (2 * α) * r ^ 2 ≠ 0 := by rw [← rpow_two_add_two_mul hr]; exact hpos.ne'
  field_simp [hr.ne', hα1, hne, pow_ne_zero l hr.ne']; ring

/-! ### Mode-`l` Green's Operator: Linearity, ODE, and Continuity -/

/-- Mode-`l` Green's operator on `[0, R]` solving `u'' + r⁻¹ u' + (V_α - l² r⁻²) u = g`
with `u(0) = 0`. Integrates the `F₁` term on `[r, R]` when `1 - 2 * α < l`, and on `[0, r]`
when `l ≤ 1 - 2 * α`. -/
def modeLGreen (α : ℝ) (l : ℕ) (R : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else
    if 1 - 2 * α < (l : ℝ) then
      (modeLWronskianConst α l)⁻¹ *
        ((modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t) +
          modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t)
    else
      (modeLWronskianConst α l)⁻¹ *
        ((-modeLSol1 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t) +
          modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t)
/-- Definitional unfolding of `modeLGreen`. -/
theorem modeLGreen_def (α : ℝ) (l : ℕ) (R : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    modeLGreen α l R g r =
      if r ≤ 0 then 0 else
        if 1 - 2 * α < (l : ℝ) then
          (modeLWronskianConst α l)⁻¹ *
            ((modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t) +
              modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t)
        else
          (modeLWronskianConst α l)⁻¹ *
            ((-modeLSol1 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t) +
              modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t) := by rfl
@[simp] theorem modeLGreen_zero (α : ℝ) (l : ℕ) (R : ℝ) (g : ℝ → ℝ) :
    modeLGreen α l R g 0 = 0 := by simp [modeLGreen]

/-- Regime `l ≤ 1 - 2 * α` implies `l ≤ 2` when `-1 < α`. -/
lemma le_two_of_le_one_sub_two_mul {α : ℝ} (hα : -1 < α) {l : ℕ}
    (hle : (l : ℝ) ≤ 1 - 2 * α) : (l : ℝ) ≤ 2 := by
  have hlt : (l : ℝ) < (3 : ℕ) := by push_cast; linarith
  exact_mod_cast Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

/-- Combine `t * t ^ p * t ^ q = t ^ (1 + p + q)` for `0 < t`. -/
lemma mul_rpow_rpow {t p q : ℝ} (ht : 0 < t) : t * t ^ p * t ^ q = t ^ (1 + p + q) := by
  nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht, ← Real.rpow_add ht]

private lemma continuousOn_modeLSol1 {α : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) :
    ContinuousOn (modeLSol1 α l) (Ici 0) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  exact ContinuousOn.div
    ((continuousOn_const.mul (continuousOn_id.pow l)).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))))
    (ContinuousOn.add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun r : ℝ ↦ r ^ (2 * (1 + α)))
      continuousOn_const (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    fun _ (ht : 0 ≤ _) ↦ by linarith [Real.rpow_nonneg ht (2 * (1 + α))]

private lemma continuousOn_modeLSol2 {α : ℝ} (hα : -1 < α) (l : ℕ) :
    ContinuousOn (modeLSol2 α l) (Ioi 0) :=
  ContinuousOn.div
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne')).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦ Or.inl ht.ne')))
    (ContinuousOn.add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun r : ℝ ↦ r ^ (2 * (1 + α)))
      continuousOn_const (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    fun _ (ht : 0 < _) ↦ by linarith [Real.rpow_nonneg ht.le (2 * (1 + α))]

/-- Interval integrability of `t * g t * modeLSol1 α l t` on `[a, b] ⊆ [0, R]`. -/
lemma intervalIntegrable_mul_modeLSol1 {α R : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) {a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    IntervalIntegrable (fun t ↦ t * g t * modeLSol1 α l t) volume a b :=
  (((continuousOn_id.mul hg).mul
    ((continuousOn_modeLSol1 hα hl).mono fun _ (h : _ ∈ Icc 0 R) ↦ h.1)).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Interval integrability of `t * g t * modeLSol2 α l t` on `[a, b] ⊆ (0, R]`. -/
lemma intervalIntegrable_mul_modeLSol2_pos {α R : ℝ} (hα : -1 < α) (l : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) {a b : ℝ} (ha : a ∈ Ioc 0 R) (hb : b ∈ Ioc 0 R) :
    IntervalIntegrable (fun t ↦ t * g t * modeLSol2 α l t) volume a b :=
  (((continuousOn_id.mul (hg.mono Ioc_subset_Icc_self)).mul
    ((continuousOn_modeLSol2 hα l).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1)).mono fun _ ht ↦ by
      rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ha.1.trans_le h1, h2.trans hb.2⟩
      · exact ⟨hb.1.trans_le h1, h2.trans ha.2⟩).intervalIntegrable

/-- Interval integrability of `t * g t * modeLSol2 α l t` down to `0` when `l ≤ 1 - 2 * α`. -/
lemma intervalIntegrable_mul_modeLSol2_zero {α R M : ℝ} (hα : -1 < α)
    {l : ℕ} (hl : 1 ≤ l) (hl_le : (l : ℝ) ≤ 1 - 2 * α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)))
    {a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    IntervalIntegrable (fun t ↦ t * g t * modeLSol2 α l t) volume a b := by
  have hl2 : (l : ℝ) ≤ 2 := le_two_of_le_one_sub_two_mul hα hl_le
  have hR : 0 ≤ R := ha.1.trans ha.2; have hα1 : 0 < 1 + α := by linarith
  set K : ℝ := ((l : ℝ) / (1 + α) + 1) * max M 0 * (1 + R) ^ (max (-3 - 4 * α) 0)
  have hK : 0 ≤ K := by positivity
  have hmeas : AEStronglyMeasurable (fun t ↦ t * g t * modeLSol2 α l t)
      (volume.restrict (uIoc a b)) := by
    rcases hR.eq_or_lt with rfl | _
    · rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1, uIoc_of_le le_rfl, Ioc_self,
        Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
    refine (((continuousOn_id.mul (hg.mono Ioc_subset_Icc_self)).mul
      ((continuousOn_modeLSol2 hα l).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1)).mono fun t ht ↦
        ⟨lt_of_le_of_ne (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)).1
          (by rintro rfl; linarith [ht.1, le_min ha.1 hb.1]),
         (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)).2⟩).aestronglyMeasurable measurableSet_uIoc
  refine ((intervalIntegral.intervalIntegrable_rpow'
    (by linarith : -1 < 3 + 2 * α - (l : ℝ))).const_mul K).mono_fun hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have htIcc := uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)
  have ht0 : 0 < t := lt_of_le_of_ne htIcc.1 (by rintro rfl; linarith [ht.1, le_min ha.1 hb.1])
  have h1t : (1 + t) ^ (-3 - 4 * α) ≤ (1 + R) ^ (max (-3 - 4 * α) 0) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left (-3 - 4 * α) 0)).trans
      (Real.rpow_le_rpow (by linarith) (by linarith [htIcc.2]) (le_max_right (-3 - 4 * α) 0))
  have hgt : |g t| ≤ max M 0 * (t ^ (2 + 2 * α) * (1 + R) ^ (max (-3 - 4 * α) 0)) :=
    (hg_bd t htIcc).trans (mul_le_mul (le_max_left M 0)
      (mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg ht0.le _)) (by positivity)
      (le_max_right M 0))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hK (Real.rpow_nonneg ht0.le _)),
    abs_mul, abs_mul, abs_of_pos ht0]
  calc t * |g t| * |modeLSol2 α l t|
      ≤ t * (max M 0 * (t ^ (2 + 2 * α) * (1 + R) ^ (max (-3 - 4 * α) 0))) *
          (((l : ℝ) / (1 + α) + 1) * t ^ (-(l : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgt ht0.le) (abs_modeLSol2_le hα hl ht0)
          (abs_nonneg _) (by positivity)
    _ = K * (t * t ^ (2 + 2 * α) * t ^ (-(l : ℝ))) := by ring
    _ = K * t ^ (3 + 2 * α - (l : ℝ)) := by rw [mul_rpow_rpow ht0]; congr 2; ring

/-- Linearity of `modeLGreen` under subtraction for continuous weighted right-hand sides. -/
theorem modeLGreen_sub {α R M₁ M₂ : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    (hM₁ : ∀ t ∈ Icc 0 R, |g₁ t| ≤ M₁ * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)))
    (hM₂ : ∀ t ∈ Icc 0 R, |g₂ t| ≤ M₂ * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    modeLGreen α l R g₁ r - modeLGreen α l R g₂ r =
      modeLGreen α l R (fun t ↦ g₁ t - g₂ t) r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp
  have hR0 : 0 ≤ R := hr0.le.trans hr.2
  have hsub1 : (∫ t in (0 : ℝ)..r, t * (g₁ t - g₂ t) * modeLSol1 α l t) =
      (∫ t in (0 : ℝ)..r, t * g₁ t * modeLSol1 α l t) -
        ∫ t in (0 : ℝ)..r, t * g₂ t * modeLSol1 α l t := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_mul_modeLSol1 hα hl hg₁ (left_mem_Icc.2 hR0) hr)
      (intervalIntegrable_mul_modeLSol1 hα hl hg₂ (left_mem_Icc.2 hR0) hr)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp only [modeLGreen, not_le.mpr hr0, ↓reduceIte]
  split_ifs with hreg
  · have hsub2 : (∫ t in r..R, t * (g₁ t - g₂ t) * modeLSol2 α l t) =
        (∫ t in r..R, t * g₁ t * modeLSol2 α l t) -
          ∫ t in r..R, t * g₂ t * modeLSol2 α l t := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_mul_modeLSol2_pos hα l hg₁ ⟨hr0, hr.2⟩ ⟨hr0.trans_le hr.2, le_rfl⟩)
        (intervalIntegrable_mul_modeLSol2_pos hα l hg₂ ⟨hr0, hr.2⟩ ⟨hr0.trans_le hr.2, le_rfl⟩)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsub1, hsub2]; ring
  · have hle : (l : ℝ) ≤ 1 - 2 * α := not_lt.mp hreg
    have hsub2 : (∫ t in (0 : ℝ)..r, t * (g₁ t - g₂ t) * modeLSol2 α l t) =
        (∫ t in (0 : ℝ)..r, t * g₁ t * modeLSol2 α l t) -
          ∫ t in (0 : ℝ)..r, t * g₂ t * modeLSol2 α l t := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg₁ hM₁ (left_mem_Icc.2 hR0) hr)
        (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg₂ hM₂ (left_mem_Icc.2 hR0) hr)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsub1, hsub2]; ring

private lemma contDiffAt_succ_of_hasDerivAt {n : ℕ} {f f' : ℝ → ℝ} {r : ℝ}
    (hf : ∀ᶠ x in 𝓝 r, HasDerivAt f (f' x) x) (hf' : ContDiffAt ℝ (n : ℕ) f' r) :
    ContDiffAt ℝ ((n + 1 : ℕ) : ℕ) f r := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  obtain ⟨u, huf, hu_open, hru⟩ := eventually_nhds_iff.mp hf
  exact ⟨fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x),
    ⟨u, hu_open.mem_nhds hru, fun x hx ↦ (huf x hx).hasFDerivAt⟩,
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.contDiffAt).comp r hf'⟩

/-- Shared variation-of-parameters `C²` ODE verification for Green-type operators on `(0, R)`. -/
lemma green_modeL_ode {α R : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hWne : modeLWronskianConst α l ≠ 0) {g I₁ hf : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hI₁ : ∀ x ∈ Ioo 0 R, HasDerivAt I₁ (-(x * g x * modeLSol2 α l x)) x)
    (hf_eq : ∀ x ∈ Ioo 0 R, hf x = (modeLWronskianConst α l)⁻¹ *
      (modeLSol1 α l x * I₁ x + modeLSol2 α l x * ∫ t in (0 : ℝ)..x, t * g t * modeLSol1 α l t))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ContDiffAt ℝ 2 hf r ∧
      deriv (deriv hf) r + r⁻¹ * deriv hf r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          (l : ℝ) ^ 2 * r⁻¹ ^ 2) * hf r = g r := by
  let u₁ : ℝ → ℝ := modeLSol1 α l; let u₂ : ℝ → ℝ := modeLSol2 α l
  let I₂ : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, t * g t * u₁ t
  let c : ℝ := (modeLWronskianConst α l)⁻¹
  let q : ℝ := 8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
    (l : ℝ) ^ 2 * r⁻¹ ^ 2
  have hmem : Ioo 0 R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  have hu₁C : ContDiffOn ℝ 2 u₁ (Ioo 0 R) :=
    isOpen_Ioo.contDiffOn_iff.mpr fun _ hx ↦ (modeLSol1_ode hα hl hx.1).1
  have hu₂C : ContDiffOn ℝ 2 u₂ (Ioo 0 R) :=
    isOpen_Ioo.contDiffOn_iff.mpr fun _ hx ↦ (modeLSol2_ode hα hl hx.1).1
  have hc1 : ContinuousOn (fun t ↦ t * g t * u₁ t) (Ioo 0 R) :=
    (continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul hu₁C.continuousOn
  have hI₂ : ∀ x ∈ Ioo 0 R, HasDerivAt I₂ (x * g x * u₁ x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_mul_modeLSol1 hα hl hg (left_mem_Icc.2 (hr.1.le.trans hr.2.le))
        (Ioo_subset_Icc_self hx))
      (hc1.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc1.continuousAt (isOpen_Ioo.mem_nhds hx))
  have huA : ∀ {u : ℝ → ℝ}, ContDiffOn ℝ 2 u (Ioo 0 R) →
      ∀ x ∈ Ioo 0 R, HasDerivAt u (deriv u x) x :=
    fun hu x hx ↦ ((hu.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hd_uC : ∀ {u : ℝ → ℝ}, ContDiffOn ℝ 2 u (Ioo 0 R) → ContDiffAt ℝ 1 (deriv u) r :=
    fun hu ↦ (hu.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hmem
  have hI₁_C : ContDiffAt ℝ 1 I₁ r := contDiffAt_succ_of_hasDerivAt (n := 0)
    (by filter_upwards [hmem] with x hx using hI₁ x hx)
    (contDiffAt_zero.2 ⟨Ioo 0 R, hmem, ((continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul
      hu₂C.continuousOn).neg⟩)
  have hI₂_C : ContDiffAt ℝ 1 I₂ r := contDiffAt_succ_of_hasDerivAt (n := 0)
    (by filter_upwards [hmem] with x hx using hI₂ x hx) (contDiffAt_zero.2 ⟨Ioo 0 R, hmem, hc1⟩)
  have hd_hf : ∀ x ∈ Ioo 0 R, HasDerivAt (fun x ↦ c * (u₁ x * I₁ x + u₂ x * I₂ x))
      (c * (deriv u₁ x * I₁ x + deriv u₂ x * I₂ x)) x := fun x hx ↦
    (((huA hu₁C x hx).fun_mul (hI₁ x hx)).fun_add
      ((huA hu₂C x hx).fun_mul (hI₂ x hx))).const_mul c |>.congr_deriv (by ring)
  have hf'_C : ContDiffAt ℝ 1 (fun x ↦ c * (deriv u₁ x * I₁ x + deriv u₂ x * I₂ x)) r :=
    contDiffAt_const.mul (((hd_uC hu₁C).mul hI₁_C).add ((hd_uC hu₂C).mul hI₂_C))
  refine ⟨(contDiffAt_succ_of_hasDerivAt (n := 1)
    (by filter_upwards [hmem] with x hx using hd_hf x hx) hf'_C).congr_of_eventuallyEq
      (eventuallyEq_of_mem hmem hf_eq), ?_⟩
  have hdx : ∀ x ∈ Ioo 0 R, HasDerivAt hf (c * (deriv u₁ x * I₁ x + deriv u₂ x * I₂ x)) x :=
    fun x hx ↦ (hd_hf x hx).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hf_eq)
  have hd2 := ((((hd_uC hu₁C).differentiableAt (by simp)).hasDerivAt.fun_mul (hI₁ r hr)).fun_add
    (((hd_uC hu₂C).differentiableAt (by simp)).hasDerivAt.fun_mul (hI₂ r hr))).const_mul c
  change deriv (deriv hf) r + r⁻¹ * deriv hf r + q * hf r = g r
  rw [Filter.EventuallyEq.deriv_eq (by filter_upwards [hmem] with x hx using (hdx x hx).deriv),
    hd2.deriv, (hdx r hr).deriv, show hf r = c * (u₁ r * I₁ r + u₂ r * I₂ r) from hf_eq r hr]
  have hu₁_ode : deriv (deriv u₁) r + r⁻¹ * deriv u₁ r + q * u₁ r = 0 :=
    (modeLSol1_ode hα hl hr.1).2
  have hu₂_ode : deriv (deriv u₂) r + r⁻¹ * deriv u₂ r + q * u₂ r = 0 :=
    (modeLSol2_ode hα hl hr.1).2
  have hW : u₁ r * deriv u₂ r - deriv u₁ r * u₂ r = modeLWronskianConst α l * r⁻¹ :=
    modeL_wronskian hα hl hr.1
  have hring : c * (deriv (deriv u₁) r * I₁ r + deriv u₁ r * -(r * g r * u₂ r) +
        (deriv (deriv u₂) r * I₂ r + deriv u₂ r * (r * g r * u₁ r))) +
      r⁻¹ * (c * (deriv u₁ r * I₁ r + deriv u₂ r * I₂ r)) +
      q * (c * (u₁ r * I₁ r + u₂ r * I₂ r)) =
      c * ((deriv (deriv u₁) r + r⁻¹ * deriv u₁ r + q * u₁ r) * I₁ r +
        (deriv (deriv u₂) r + r⁻¹ * deriv u₂ r + q * u₂ r) * I₂ r +
        r * (u₁ r * deriv u₂ r - deriv u₁ r * u₂ r) * g r) := by ring
  rw [hring, hu₁_ode, hu₂_ode, hW]; dsimp [c]; field_simp [hWne, hr.1.ne']; ring

/-- On `(0, R)`, `modeLGreen α l R g` is `C²` and solves the inhomogeneous mode-`l` radial ODE
`u'' + r⁻¹ u' + (V_α - l² r⁻²) u = g` in both regimes (`1 - 2 α < l` and `l ≤ 1 - 2 α`). -/
theorem modeLGreen_ode {α R M : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    {l : ℕ} (hl : 1 ≤ l) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ContDiffAt ℝ 2 (modeLGreen α l R g) r ∧
      deriv (deriv (modeLGreen α l R g)) r + r⁻¹ * deriv (modeLGreen α l R g) r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          (l : ℝ) ^ 2 * r⁻¹ ^ 2) * modeLGreen α l R g r = g r := by
  have hWne : modeLWronskianConst α l ≠ 0 := modeLWronskianConst_ne_zero hα hα_nat hl
  have hc2 : ContinuousOn (fun t ↦ t * g t * modeLSol2 α l t) (Ioo 0 R) :=
    (continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul
      ((continuousOn_modeLSol2 hα l).mono fun _ (h : _ ∈ Ioo 0 R) ↦ h.1)
  by_cases hreg : 1 - 2 * α < (l : ℝ)
  · exact green_modeL_ode hα hl hWne hg
      (fun x hx ↦ intervalIntegral.integral_hasDerivAt_left
        (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hx.2, le_rfl⟩)
        (hc2.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hc2.continuousAt (isOpen_Ioo.mem_nhds hx)))
      (fun x hx ↦ by simp only [modeLGreen, not_le.mpr hx.1, hreg, ↓reduceIte]) hr
  · exact green_modeL_ode hα hl hWne hg
      (I₁ := fun y ↦ -(∫ t in (0 : ℝ)..y, t * g t * modeLSol2 α l t))
      (fun x hx ↦ (intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_mul_modeLSol2_zero hα hl (not_lt.mp hreg) hg hg_bd
          (left_mem_Icc.2 (hr.1.le.trans hr.2.le)) (Ioo_subset_Icc_self hx))
        (hc2.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hc2.continuousAt (isOpen_Ioo.mem_nhds hx))).neg)
      (fun x hx ↦ by simp only [modeLGreen, not_le.mpr hx.1, hreg, ↓reduceIte, neg_mul, mul_neg]) hr

/-- Shared continuity helper at `r = 0` via dominating continuous envelope vanishing at `0`. -/
lemma continuousWithinAt_zero_of_abs_le {R : ℝ} {f B : ℝ → ℝ} (hf0 : f 0 = 0)
    (hB0 : B 0 = 0) (hB_cont : ContinuousOn B (Icc 0 R))
    (hbd : ∀ r ∈ Icc 0 R, |f r| ≤ B r) : ContinuousWithinAt f (Icc 0 R) 0 := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [ContinuousWithinAt, Icc_eq_empty_of_lt hR]
  have ht : Tendsto B (𝓝[Icc 0 R] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, hB0] using hB_cont 0 (left_mem_Icc.2 hR)
  rw [ContinuousWithinAt, hf0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using neg_le_of_abs_le (hbd r hr)
  · filter_upwards [self_mem_nhdsWithin] with r hr using le_of_abs_le (hbd r hr)

/-- Shared continuity on `Ioc 0 R` for the outer `[r, R]` Green integral formula. -/
lemma outerGreen_continuousWithinAt_pos {α R : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    {g hf : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hf_eq : ∀ y ∈ Ioc 0 R, hf y = (modeLWronskianConst α l)⁻¹ *
      ((modeLSol1 α l y * ∫ t in y..R, t * g t * modeLSol2 α l t) +
        modeLSol2 α l y * ∫ t in (0 : ℝ)..y, t * g t * modeLSol1 α l t))
    {r : ℝ} (hr : r ∈ Ioc 0 R) : ContinuousWithinAt hf (Ioc 0 R) r := by
  have hR0 : 0 ≤ R := hr.1.le.trans hr.2
  have hI1 : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, t * g t * modeLSol1 α l t) (Icc 0 R) := by
    simpa [uIcc_of_le hR0] using intervalIntegral.continuousOn_primitive_interval' (a := 0)
      (intervalIntegrable_mul_modeLSol1 hα hl hg (left_mem_Icc.2 hR0) (right_mem_Icc.2 hR0))
      (by rw [uIcc_of_le hR0]; exact left_mem_Icc.2 hR0)
  have hI2 : ContinuousWithinAt (fun y ↦ ∫ t in y..R, t * g t * modeLSol2 α l t) (Ioc 0 R) r := by
    have hr2_le : r / 2 ≤ R := by linarith [hr.1, hr.2]
    have hc' : ContinuousOn (fun y ↦ ∫ t in R..y, t * g t * modeLSol2 α l t)
        (Icc (r / 2) R) := by
      simpa [uIcc_of_le hr2_le] using intervalIntegral.continuousOn_primitive_interval' (a := R)
        (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨by linarith [hr.1], hr2_le⟩
          ⟨hr.1.trans_le hr.2, le_rfl⟩)
        (by rw [uIcc_of_le hr2_le]; exact right_mem_Icc.2 hr2_le)
    have hsub : Icc (r / 2) R ∈ 𝓝[Ioc 0 R] r := by
      rw [show Icc (r / 2) R = Ioc 0 R ∩ Ici (r / 2) by
        ext x; exact ⟨fun h ↦ ⟨⟨by linarith [hr.1, h.1], h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ici_mem_nhds (by linarith [hr.1])))
    exact ((hc'.neg.congr fun y _ ↦ intervalIntegral.integral_symm R y) r
      ⟨by linarith [hr.1], hr.2⟩).mono_of_mem_nhdsWithin hsub
  have hev : hf =ᶠ[𝓝[Ioc 0 R] r] fun y ↦ (modeLWronskianConst α l)⁻¹ *
      ((modeLSol1 α l y * ∫ t in y..R, t * g t * modeLSol2 α l t) +
        modeLSol2 α l y * ∫ t in (0 : ℝ)..y, t * g t * modeLSol1 α l t) := by
    filter_upwards [self_mem_nhdsWithin] with y hy using hf_eq y hy
  exact (continuousWithinAt_const.mul
    (((((continuousOn_modeLSol1 hα hl).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1.le) r hr).mul hI2).add
      ((((continuousOn_modeLSol2 hα l).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1) r hr).mul
        (hI1.mono Ioc_subset_Icc_self r hr)))).congr_of_eventuallyEq hev (hf_eq r hr)

private lemma abs_integral_rpow_bd {f : ℝ → ℝ} {a b : ℝ} (K p : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hp : -1 < p)
    (hbd : ∀ t ∈ Ioc a b, |f t| ≤ K * t ^ p) :
    |∫ t in a..b, f t| ≤ K * ∫ t in a..b, t ^ p := by
  have hint_p : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), |f t| ≤ K * t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton a))] with t ht hne
    exact hbd t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩
  calc |∫ t in a..b, f t| ≤ ∫ t in a..b, |f t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, K * t ^ p :=
        intervalIntegral.integral_mono_ae_restrict hab hf.abs (hint_p.const_mul K) hae
    _ = K * ∫ t in a..b, t ^ p := intervalIntegral.integral_const_mul K _

private lemma modeLGreen_zero_bound_on_Icc {α R M : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hR : 0 < R) (hM0 : 0 ≤ M) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α))) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ r ∈ Ioc 0 R, |modeLGreen α l R g r| ≤ B₀ * r ^ (min (1 : ℝ) (2 + 2 * α)) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  set W : ℝ := |(modeLWronskianConst α l)⁻¹|
  set A : ℝ := (l : ℝ) / (1 + α) + 1
  set K : ℝ := M * (1 + R) ^ (max (-3 - 4 * α) 0)
  have hA : 0 < A := by positivity
  have hK : 0 ≤ K := mul_nonneg hM0 (Real.rpow_nonneg (by linarith) _)
  set θ : ℝ := min (1 : ℝ) (2 + 2 * α)
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by linarith)
  have hθ_le1 : θ ≤ 1 := min_le_left 1 (2 + 2 * α)
  have hθ_le2 : θ ≤ 2 + 2 * α := min_le_right 1 (2 + 2 * α)
  have hgs : ∀ t ∈ Icc 0 R, |g t| ≤ K * t ^ (2 + 2 * α) := fun t ht ↦ by
    have h1t : (1 + t) ^ (-3 - 4 * α) ≤ (1 + R) ^ (max (-3 - 4 * α) 0) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1])
        (le_max_left (-3 - 4 * α) 0)).trans
        (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2])
          (le_max_right (-3 - 4 * α) 0))
    exact ((hg_bd t ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg ht.1 _)) hM0)).trans_eq (by ring)
  have hr_le_θ : ∀ r ∈ Ioc 0 R, r ^ (4 + 2 * α) ≤ R ^ (4 + 2 * α - θ) * r ^ θ := fun r hr ↦ by
    have hrp : r ^ (4 + 2 * α) = r ^ (4 + 2 * α - θ) * r ^ θ := by
      rw [← Real.rpow_add hr.1]; congr 1; ring
    rw [hrp]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr.1.le hr.2 (by linarith)) (Real.rpow_nonneg hr.1.le _)
  have hI1 : ∀ r ∈ Ioc 0 R,
      |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
        A ^ 2 * K * R ^ (4 + 2 * α - θ) * r ^ θ := fun r hr ↦ by
    have hi := abs_integral_rpow_bd (A * K) (3 + 2 * α + (l : ℝ)) hr.1.le
      (intervalIntegrable_mul_modeLSol1 hα hl hg (left_mem_Icc.2 hR.le) ⟨hr.1.le, hr.2⟩)
      (by linarith) fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        rw [abs_mul, abs_mul, abs_of_pos ht0]
        calc t * |g t| * |modeLSol1 α l t|
            ≤ t * (K * t ^ (2 + 2 * α)) * (A * t ^ l) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hgs t ⟨ht0.le, ht.2.trans hr.2⟩) ht0.le)
                (abs_modeLSol1_le hα hl ht0.le) (abs_nonneg _) (by positivity)
          _ = (A * K) * (t * t ^ (2 + 2 * α) * t ^ (l : ℝ)) := by rw [Real.rpow_natCast]; ring
          _ = (A * K) * t ^ (3 + 2 * α + (l : ℝ)) := by rw [mul_rpow_rpow ht0]; congr 2; ring
    have hrp : ∫ t in (0 : ℝ)..r, t ^ (3 + 2 * α + (l : ℝ)) ≤ r ^ (4 + 2 * α + (l : ℝ)) := by
      rw [integral_rpow (Or.inl (by linarith)), div_eq_inv_mul,
        show 3 + 2 * α + (l : ℝ) + 1 = 4 + 2 * α + (l : ℝ) by ring, Real.zero_rpow (by linarith),
        sub_zero]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hr.1.le _) (inv_le_one_of_one_le₀ (by linarith))
    have hpow : r ^ (-(l : ℝ)) * r ^ (4 + 2 * α + (l : ℝ)) ≤ R ^ (4 + 2 * α - θ) * r ^ θ := by
      rw [← Real.rpow_add hr.1, show -(l : ℝ) + (4 + 2 * α + (l : ℝ)) = 4 + 2 * α by ring]
      exact hr_le_θ r hr
    rw [abs_mul]
    calc |modeLSol2 α l r| * |∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t|
        ≤ (A * r ^ (-(l : ℝ))) * ((A * K) * r ^ (4 + 2 * α + (l : ℝ))) :=
          mul_le_mul (abs_modeLSol2_le hα hl hr.1)
            (hi.trans (mul_le_mul_of_nonneg_left hrp (mul_nonneg hA.le hK))) (abs_nonneg _)
            (mul_nonneg hA.le (Real.rpow_nonneg hr.1.le _))
      _ = A ^ 2 * K * (r ^ (-(l : ℝ)) * r ^ (4 + 2 * α + (l : ℝ))) := by ring
      _ ≤ A ^ 2 * K * (R ^ (4 + 2 * α - θ) * r ^ θ) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg A) hK)
      _ = A ^ 2 * K * R ^ (4 + 2 * α - θ) * r ^ θ := by ring
  by_cases hreg : 1 - 2 * α < (l : ℝ)
  · set q : ℝ := 4 + 2 * α - θ
    have hq_pos : 0 < q := by dsimp [q]; linarith
    set C₂ : ℝ := A ^ 2 * K * q⁻¹ * R ^ q
    have hC₂ : 0 ≤ C₂ := by positivity
    refine ⟨W * (A ^ 2 * K * R ^ (4 + 2 * α - θ) + C₂), by positivity, fun r hr ↦ ?_⟩
    have h_int : |∫ t in r..R, t * g t * modeLSol2 α l t| ≤
        (A * K * r ^ (θ - (l : ℝ))) * (q⁻¹ * R ^ q) := by
      have hi := abs_integral_rpow_bd (A * K * r ^ (θ - (l : ℝ))) (q - 1) hr.2
        (intervalIntegrable_mul_modeLSol2_pos hα l hg hr ⟨hR, le_rfl⟩)
        (by dsimp [q]; linarith) fun t ht ↦ by
          have ht0 : 0 < t := hr.1.trans ht.1
          have hrt : t ^ (θ - (l : ℝ)) ≤ r ^ (θ - (l : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hr.1 ht.1.le (by linarith)
          have hexp : t * t ^ (2 + 2 * α) * t ^ (-(l : ℝ)) = t ^ (θ - (l : ℝ)) * t ^ (q - 1) := by
            rw [mul_rpow_rpow ht0, ← Real.rpow_add ht0]; congr 1; dsimp [q]; ring
          rw [abs_mul, abs_mul, abs_of_pos ht0]
          calc t * |g t| * |modeLSol2 α l t|
              ≤ t * (K * t ^ (2 + 2 * α)) * (A * t ^ (-(l : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hgs t ⟨ht0.le, ht.2⟩) ht0.le)
                  (abs_modeLSol2_le hα hl ht0) (abs_nonneg _) (by positivity)
            _ = (A * K) * (t * t ^ (2 + 2 * α) * t ^ (-(l : ℝ))) := by ring
            _ = (A * K * t ^ (θ - (l : ℝ))) * t ^ (q - 1) := by rw [hexp]; ring
            _ ≤ (A * K * r ^ (θ - (l : ℝ))) * t ^ (q - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (mul_nonneg hA.le hK))
                  (Real.rpow_nonneg ht0.le _)
      have hrp : ∫ t in r..R, t ^ (q - 1) ≤ q⁻¹ * R ^ q := by
        rw [integral_rpow (Or.inl (by linarith)), div_eq_inv_mul, show q - 1 + 1 = q by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hr.1.le q])
          (inv_nonneg.mpr hq_pos.le)
      exact hi.trans (mul_le_mul_of_nonneg_left hrp (mul_nonneg (mul_nonneg hA.le hK)
        (Real.rpow_nonneg hr.1.le _)))
    have hpow : r ^ l * r ^ (θ - (l : ℝ)) = r ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]; congr 1; ring
    have ht1 : |modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t| ≤ C₂ * r ^ θ := by
      rw [abs_mul]
      calc |modeLSol1 α l r| * |∫ t in r..R, t * g t * modeLSol2 α l t|
          ≤ (A * r ^ l) * ((A * K * r ^ (θ - (l : ℝ))) * (q⁻¹ * R ^ q)) :=
            mul_le_mul (abs_modeLSol1_le hα hl hr.1.le) h_int (abs_nonneg _)
              (mul_nonneg hA.le (pow_nonneg hr.1.le l))
        _ = C₂ * (r ^ l * r ^ (θ - (l : ℝ))) := by dsimp [C₂]; ring
        _ = C₂ * r ^ θ := by rw [hpow]
    simp only [modeLGreen, not_le.mpr hr.1, hreg, ↓reduceIte]
    rw [abs_mul]
    calc W * |(modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t) +
          modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t|
        ≤ W * (|modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t| +
            |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ W * (C₂ * r ^ θ + A ^ 2 * K * R ^ (4 + 2 * α - θ) * r ^ θ) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 (hI1 r hr)) (abs_nonneg _)
      _ = W * (A ^ 2 * K * R ^ (4 + 2 * α - θ) + C₂) * r ^ θ := by ring
  · have hle : (l : ℝ) ≤ 1 - 2 * α := not_lt.mp hreg
    have hl2 : (l : ℝ) ≤ 2 := le_two_of_le_one_sub_two_mul hα hle
    have hexp : 0 < 4 + 2 * α - (l : ℝ) := by linarith
    refine ⟨W * (A ^ 2 * K * R ^ (4 + 2 * α - θ) * (1 + (4 + 2 * α - (l : ℝ))⁻¹)),
      by positivity, fun r hr ↦ ?_⟩
    have hi := abs_integral_rpow_bd (A * K) (3 + 2 * α - (l : ℝ)) hr.1.le
      (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg hg_bd (left_mem_Icc.2 hR.le)
        ⟨hr.1.le, hr.2⟩) (by linarith) fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        rw [abs_mul, abs_mul, abs_of_pos ht0]
        calc t * |g t| * |modeLSol2 α l t|
            ≤ t * (K * t ^ (2 + 2 * α)) * (A * t ^ (-(l : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hgs t ⟨ht0.le, ht.2.trans hr.2⟩) ht0.le)
                (abs_modeLSol2_le hα hl ht0) (abs_nonneg _) (by positivity)
          _ = (A * K) * (t * t ^ (2 + 2 * α) * t ^ (-(l : ℝ))) := by ring
          _ = (A * K) * t ^ (3 + 2 * α - (l : ℝ)) := by
              rw [mul_rpow_rpow ht0]; congr 2; ring
    have hrp : ∫ t in (0 : ℝ)..r, t ^ (3 + 2 * α - (l : ℝ)) ≤
        (4 + 2 * α - (l : ℝ))⁻¹ * r ^ (4 + 2 * α - (l : ℝ)) := by
      rw [integral_rpow (Or.inl (by linarith)), div_eq_inv_mul,
        show 3 + 2 * α - (l : ℝ) + 1 = 4 + 2 * α - (l : ℝ) by ring, Real.zero_rpow (by linarith),
        sub_zero]
    have hpow : r ^ l * r ^ (4 + 2 * α - (l : ℝ)) = r ^ (4 + 2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]; congr 1; ring
    have ht1 : |-modeLSol1 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t| ≤
        A ^ 2 * K * (4 + 2 * α - (l : ℝ))⁻¹ * R ^ (4 + 2 * α - θ) * r ^ θ := by
      rw [neg_mul, abs_neg, abs_mul]
      calc |modeLSol1 α l r| * |∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t|
          ≤ (A * r ^ l) * ((A * K) * ((4 + 2 * α - (l : ℝ))⁻¹ * r ^ (4 + 2 * α - (l : ℝ)))) :=
            mul_le_mul (abs_modeLSol1_le hα hl hr.1.le)
              (hi.trans (mul_le_mul_of_nonneg_left hrp (mul_nonneg hA.le hK))) (abs_nonneg _)
              (mul_nonneg hA.le (pow_nonneg hr.1.le l))
        _ = A ^ 2 * K * (4 + 2 * α - (l : ℝ))⁻¹ * (r ^ l * r ^ (4 + 2 * α - (l : ℝ))) := by ring
        _ = A ^ 2 * K * (4 + 2 * α - (l : ℝ))⁻¹ * r ^ (4 + 2 * α) := by rw [hpow]
        _ ≤ A ^ 2 * K * (4 + 2 * α - (l : ℝ))⁻¹ * (R ^ (4 + 2 * α - θ) * r ^ θ) :=
            mul_le_mul_of_nonneg_left (hr_le_θ r hr) (by positivity)
        _ = A ^ 2 * K * (4 + 2 * α - (l : ℝ))⁻¹ * R ^ (4 + 2 * α - θ) * r ^ θ := by ring
    simp only [modeLGreen, not_le.mpr hr.1, hreg, ↓reduceIte]
    rw [abs_mul]
    calc W * |(-modeLSol1 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t) +
          modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t|
        ≤ W * (|-modeLSol1 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t| +
            |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ W * (A ^ 2 * K * (4 + 2 * α - (l : ℝ))⁻¹ * R ^ (4 + 2 * α - θ) * r ^ θ +
            A ^ 2 * K * R ^ (4 + 2 * α - θ) * r ^ θ) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 (hI1 r hr)) (abs_nonneg _)
      _ = W * (A ^ 2 * K * R ^ (4 + 2 * α - θ) * (1 + (4 + 2 * α - (l : ℝ))⁻¹)) * r ^ θ := by ring

/-- Continuity of `modeLGreen α l R g` on `[0, R]` for `-1 < α`, `1 ≤ l`, and weighted continuous
`g` on `[0, R]`. -/
theorem modeLGreen_continuousOn {α R M : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α))) :
    ContinuousOn (modeLGreen α l R g) (Icc 0 R) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Icc_eq_empty_of_lt hR]
  rcases hR.eq_or_lt with rfl | hRp
  · intro r hr; rw [Icc_self] at hr ⊢; subst hr; exact continuousWithinAt_singleton
  have hg_bd' : ∀ t ∈ Icc 0 R, |g t| ≤ max M 0 * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)) :=
    fun t ht ↦ (hg_bd t ht).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
      (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.1]) _)))
  obtain ⟨B₀, hB₀, hbd⟩ := modeLGreen_zero_bound_on_Icc hα hl hRp (le_max_right M 0) hg hg_bd'
  set θ : ℝ := min (1 : ℝ) (2 + 2 * α)
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by linarith)
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hr0
  · exact continuousWithinAt_zero_of_abs_le (modeLGreen_zero α l R g)
      (by simp [Real.zero_rpow hθ_pos.ne'])
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hθ_pos.le))
      fun x hx ↦ by
        rcases hx.1.eq_or_lt with rfl | hx0
        · simp [hθ_pos.ne']
        · exact hbd x ⟨hx0, hx.2⟩
  · have hmem : Ioc 0 R ∈ 𝓝[Icc 0 R] r := by
      rw [show Ioc (0 : ℝ) R = Icc 0 R ∩ Ioi 0 by
        ext x; exact ⟨fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr0))
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
    by_cases hreg : 1 - 2 * α < (l : ℝ)
    · exact outerGreen_continuousWithinAt_pos hα hl hg
        (fun y hy ↦ by simp only [modeLGreen, not_le.mpr hy.1, hreg, ↓reduceIte]) ⟨hr0, hr.2⟩
    · have hle := not_lt.mp hreg
      have hI1 : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, t * g t * modeLSol1 α l t) (Icc 0 R) := by
        simpa [uIcc_of_le hR] using intervalIntegral.continuousOn_primitive_interval' (a := 0)
          (intervalIntegrable_mul_modeLSol1 hα hl hg (left_mem_Icc.2 hR) (right_mem_Icc.2 hR))
          (by rw [uIcc_of_le hR]; exact left_mem_Icc.2 hR)
      have hI2 : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, t * g t * modeLSol2 α l t) (Icc 0 R) := by
        simpa [uIcc_of_le hR] using intervalIntegral.continuousOn_primitive_interval' (a := 0)
          (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg hg_bd (left_mem_Icc.2 hR)
            (right_mem_Icc.2 hR))
          (by rw [uIcc_of_le hR]; exact left_mem_Icc.2 hR)
      have hev : modeLGreen α l R g =ᶠ[𝓝[Ioc 0 R] r] fun y ↦ (modeLWronskianConst α l)⁻¹ *
          ((-modeLSol1 α l y * ∫ t in (0 : ℝ)..y, t * g t * modeLSol2 α l t) +
            modeLSol2 α l y * ∫ t in (0 : ℝ)..y, t * g t * modeLSol1 α l t) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [modeLGreen, not_le.mpr hy.1, hreg, ↓reduceIte]
      exact (continuousWithinAt_const.mul
        ((((((continuousOn_modeLSol1 hα hl).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1.le) r
            ⟨hr0, hr.2⟩).neg).mul (hI2.mono Ioc_subset_Icc_self r ⟨hr0, hr.2⟩)).add
          ((((continuousOn_modeLSol2 hα l).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1) r ⟨hr0, hr.2⟩).mul
            (hI1.mono Ioc_subset_Icc_self r ⟨hr0, hr.2⟩)))).congr_of_eventuallyEq hev
        (by dsimp; simp only [modeLGreen, not_le.mpr hr0, hreg, ↓reduceIte])

end Papers.arxiv_2305_07264

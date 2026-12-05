module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark, "Analysing the
   impact of bottom friction on shallow water waves over idealised bottom topographies",
   arXiv:2304.14584 (v1), https://arxiv.org/abs/2304.14584, DOI:
   https://doi.org/10.1080/03091929.2023.2204430. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14584.Defs
public import Papers.arxiv_2304_14584.PowerSeriesODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Order.Basic

/-!
# Anticyclonic Vortex ADM Reduction and Formalization Notes (Section 3.2)

Formalization of Section 3.2 (initial conditions V-VII, vorticity, Lemmas 3-4, Theorems 3-4)
and Appendices D-E of Chang Liu and Antwan D. Clark, *Analysing the impact of bottom friction on
shallow water waves over idealised bottom topographies* (`arXiv:2304.14584v1`).

## Main declarations

* Initial Conditions V-VII (`condV_u₀`, `condV_v₀`, `condV_h₀`, `condVI_u₀`, `condVI_v₀`,
  `condVI_h₀`, `condVII_u₀`, `condVII_v₀`, `condVII_h₀`), definitions (`condV_u₀_def`,
  `condV_v₀_def`, `condV_h₀_def`, `condVI_u₀_def`, `condVI_v₀_def`, `condVI_h₀_def`,
  `condVII_u₀_def`, `condVII_v₀_def`, `condVII_h₀_def`), vorticity (`vorticity_condV`,
  `vorticity_condVI`, `vorticity_condVII`), and IC checks (`condV_satisfies_tan_u_ic`,
  `condVI_satisfies_tan_v_ic`, `condVII_satisfies_tan_u_ic`, `condVII_satisfies_tan_v_ic`).
* `tan_u` ADM reduction: `admSeq_tan_u_coeffs`, `lemma3_partialDeriv_coeff_tan_u`,
  `swe_iff_ode_tan_u`, `TanUADMSolutionOn`, `tanUADMSolutionOn_iff`,
  `thm3_adm_order_n_tan_u_on`, `thm3_adm_order_n_tan_u`.
* `tan_v` ADM reduction: `admSeq_tan_v_coeffs`, `lemma4_partialDeriv_coeff_tan_v`,
  `swe_iff_ode_tan_v`, `TanVADMSolutionOn`, `tanVADMSolutionOn_iff`,
  `thm4_adm_order_n_tan_v_on`, `thm4_adm_order_n_tan_v`.
* Counterexample and non-vacuity checks: `thm4_printed_ode_counterexample`,
  `thm3_nonvacuous`, `thm4_nonvacuous`.

## Source correspondence & formalization notes

Formalizes Section 3.2 (`eq:IC_cond_V`–`eq:IC_cond_VII`, Lemmas 3–4, Theorems 3–4) and
Appendices D–E (`proof_ADM:PartialDerivativeCoeffLemma_tan_u`,
`proof_ADM:PartialDerivativeCoeffLemma_tan_v`) of `main.tex`
(`arXiv:2304.14584v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Theorem 4's printed ODE (`eq:ODE_tan_v`, `main.tex:772`) omits `+ tauBar * h̃₀(t)` from
`∂_y(v h)`; `thm4_printed_ode_counterexample` refutes `eq:ODE_tan_v` (`main.tex:772`), while
`thm4_adm_order_n_tan_v`, `thm4_adm_order_n_tan_v_on`, and `swe_iff_ode_tan_v` formalize the
sharp repaired equation `-h̃₀(t) ũ_x(t) + tauBar * h̃₀(t)`. See
`Papers/arxiv-2304.14584/README.md` under `## Formalization Notes` for full details.
-/

public section

namespace Papers.arxiv_2304_14584

open scoped Topology

/-! ### 1. Initial Conditions V-VII and Anticyclonic Vorticity -/

/-- Condition V initial zonal velocity `u₀(x, y) = fBar * y - tauBar * x`. -/
def condV_u₀ (fBar tauBar x y : ℝ) : ℝ := fBar * y - tauBar * x
/-- Condition V initial meridional velocity `v₀(x, y) = 0`. -/
def condV_v₀ (_ _ : ℝ) : ℝ := 0
/-- Condition V initial free-surface height `h₀(x, y) = hInit`. -/
def condV_h₀ (hInit _ _ : ℝ) : ℝ := hInit
/-- Condition VI initial zonal velocity `u₀(x, y) = 0`. -/
def condVI_u₀ (_ _ : ℝ) : ℝ := 0
/-- Condition VI initial meridional velocity `v₀(x, y) = -fBar * x - tauBar * y`. -/
def condVI_v₀ (fBar tauBar x y : ℝ) : ℝ := -fBar * x - tauBar * y
/-- Condition VI initial free-surface height `h₀(x, y) = hInit`. -/
def condVI_h₀ (hInit _ _ : ℝ) : ℝ := hInit
/-- Condition VII initial zonal velocity `u₀(x, y) = fBar * y - tauBar * x`. -/
def condVII_u₀ (fBar tauBar x y : ℝ) : ℝ := fBar * y - tauBar * x
/-- Condition VII initial meridional velocity `v₀(x, y) = -fBar * x - tauBar * y`. -/
def condVII_v₀ (fBar tauBar x y : ℝ) : ℝ := -fBar * x - tauBar * y
/-- Condition VII initial free-surface height `h₀(x, y) = hInit`. -/
def condVII_h₀ (hInit _ _ : ℝ) : ℝ := hInit

/-- Unfolding equation for `condV_u₀`. -/
theorem condV_u₀_def (fBar tauBar : ℝ) :
    condV_u₀ fBar tauBar = fun x y ↦ fBar * y - tauBar * x := by rfl
/-- Unfolding equation for `condV_v₀`. -/
theorem condV_v₀_def : condV_v₀ = fun _ _ ↦ 0 := by rfl
/-- Unfolding equation for `condV_h₀`. -/
theorem condV_h₀_def (hInit : ℝ) : condV_h₀ hInit = fun _ _ ↦ hInit := by rfl
/-- Unfolding equation for `condVI_u₀`. -/
theorem condVI_u₀_def : condVI_u₀ = fun _ _ ↦ 0 := by rfl
/-- Unfolding equation for `condVI_v₀`. -/
theorem condVI_v₀_def (fBar tauBar : ℝ) :
    condVI_v₀ fBar tauBar = fun x y ↦ -fBar * x - tauBar * y := by rfl
/-- Unfolding equation for `condVI_h₀`. -/
theorem condVI_h₀_def (hInit : ℝ) : condVI_h₀ hInit = fun _ _ ↦ hInit := by rfl
/-- Unfolding equation for `condVII_u₀`. -/
theorem condVII_u₀_def (fBar tauBar : ℝ) :
    condVII_u₀ fBar tauBar = fun x y ↦ fBar * y - tauBar * x := by rfl
/-- Unfolding equation for `condVII_v₀`. -/
theorem condVII_v₀_def (fBar tauBar : ℝ) :
    condVII_v₀ fBar tauBar = fun x y ↦ -fBar * x - tauBar * y := by rfl
/-- Unfolding equation for `condVII_h₀`. -/
theorem condVII_h₀_def (hInit : ℝ) : condVII_h₀ hInit = fun _ _ ↦ hInit := by rfl

@[simp] theorem condV_u₀_apply (fBar tauBar x y : ℝ) :
    condV_u₀ fBar tauBar x y = fBar * y - tauBar * x := by rfl
@[simp] theorem condV_v₀_apply (x y : ℝ) : condV_v₀ x y = 0 := by rfl
@[simp] theorem condV_h₀_apply (hInit x y : ℝ) : condV_h₀ hInit x y = hInit := by rfl
@[simp] theorem condVI_u₀_apply (x y : ℝ) : condVI_u₀ x y = 0 := by rfl
@[simp] theorem condVI_v₀_apply (fBar tauBar x y : ℝ) :
    condVI_v₀ fBar tauBar x y = -fBar * x - tauBar * y := by rfl
@[simp] theorem condVI_h₀_apply (hInit x y : ℝ) : condVI_h₀ hInit x y = hInit := by rfl
@[simp] theorem condVII_u₀_apply (fBar tauBar x y : ℝ) :
    condVII_u₀ fBar tauBar x y = fBar * y - tauBar * x := by rfl
@[simp] theorem condVII_v₀_apply (fBar tauBar x y : ℝ) :
    condVII_v₀ fBar tauBar x y = -fBar * x - tauBar * y := by rfl
@[simp] theorem condVII_h₀_apply (hInit x y : ℝ) : condVII_h₀ hInit x y = hInit := by rfl

private lemma dx_of_affine {f : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ x y, f x y = a + b * x + c * y) (x y : ℝ) : dx f x y = b := by
  rw [show f = fun s t ↦ a + b * s + c * t from funext fun s ↦ funext fun t ↦ hf s t, dx_affine]
private lemma dy_of_affine {f : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ x y, f x y = a + b * x + c * y) (x y : ℝ) : dy f x y = c := by
  rw [show f = fun s t ↦ a + b * s + c * t from funext fun s ↦ funext fun t ↦ hf s t, dy_affine]
private lemma dx_of_const {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : ∀ x y, f x y = c) (x y : ℝ) : dx f x y = 0 := by
  rw [show f = fun _ _ ↦ c from funext fun s ↦ funext fun t ↦ hf s t, dx_const]
private lemma dy_of_const {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : ∀ x y, f x y = c) (x y : ℝ) : dy f x y = 0 := by
  rw [show f = fun _ _ ↦ c from funext fun s ↦ funext fun t ↦ hf s t, dy_const]

/-- Condition V has anticyclonic initial vorticity `-fBar`. -/
theorem vorticity_condV (fBar tauBar x y : ℝ) :
    vorticity (condV_u₀ fBar tauBar) condV_v₀ x y = -fBar := by
  rw [vorticity_apply, condV_v₀_def, dx_const,
    dy_of_affine (a := 0) (b := -tauBar) (c := fBar) (fun s t ↦ by simp; ring), zero_sub]

/-- Condition VI has anticyclonic initial vorticity `-fBar`. -/
theorem vorticity_condVI (fBar tauBar x y : ℝ) :
    vorticity condVI_u₀ (condVI_v₀ fBar tauBar) x y = -fBar := by
  rw [vorticity_apply, condVI_u₀_def, dy_const,
    dx_of_affine (a := 0) (b := -fBar) (c := -tauBar) (fun s t ↦ by simp; ring), sub_zero]

/-- Condition VII has anticyclonic initial vorticity `-2 * fBar`. -/
theorem vorticity_condVII (fBar tauBar x y : ℝ) :
    vorticity (condVII_u₀ fBar tauBar) (condVII_v₀ fBar tauBar) x y = -2 * fBar := by
  rw [vorticity_apply,
    dx_of_affine (a := 0) (b := -fBar) (c := -tauBar) (fun s t ↦ by simp; ring),
    dy_of_affine (a := 0) (b := -tauBar) (c := fBar) (fun s t ↦ by simp; ring)]; ring

private lemma affine_partials_zero {f g : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hf : ∀ x y, f x y = a + b * x + c * y) (hg : ∀ x y, g x y = d) (x y : ℝ) :
    dx (dx f) x y = 0 ∧ dy (dy f) x y = 0 ∧ dx (dy f) x y = 0 ∧
    dx g x y = 0 ∧ dy g x y = 0 :=
  ⟨dx_of_const (dx_of_affine hf) x y, dy_of_const (dy_of_affine hf) x y,
    dx_of_const (dy_of_affine hf) x y, dx_of_const hg x y, dy_of_const hg x y⟩

private lemma ic_props_of_affine {f g : ℝ → ℝ → ℝ} (a b c d : ℝ)
    (hf : ∀ x y, f x y = a + b * x + c * y) (hg : ∀ x y, g x y = d) :
    ContDiff ℝ 2 (Function.uncurry f) ∧ ContDiff ℝ 1 (Function.uncurry g) ∧
    (∀ x y, dx (dx f) x y = 0) ∧ (∀ x y, dy (dy f) x y = 0) ∧
    (∀ x y, dx (dy f) x y = 0) ∧ (∀ x y, dx g x y = 0) ∧ (∀ x y, dy g x y = 0) :=
  let hp x y := affine_partials_zero hf hg x y
  ⟨by rw [show f = fun s t ↦ a + b * s + c * t from funext fun s ↦ funext fun t ↦ hf s t]
      exact contDiff_affine a b c,
    by rw [show g = fun _ _ ↦ d from funext fun s ↦ funext fun t ↦ hg s t]; exact contDiff_const,
    fun x y ↦ (hp x y).1, fun x y ↦ (hp x y).2.1, fun x y ↦ (hp x y).2.2.1,
    fun x y ↦ (hp x y).2.2.2.1, fun x y ↦ (hp x y).2.2.2.2⟩

/-- Condition V satisfies the initial derivative hypotheses of Lemma 3 and Theorem 3. -/
theorem condV_satisfies_tan_u_ic (fBar tauBar hInit : ℝ) :
    (∀ x y, condV_u₀ fBar tauBar x y = fBar * y - tauBar * x) ∧
    ContDiff ℝ 2 (Function.uncurry condV_v₀) ∧ ContDiff ℝ 1 (Function.uncurry (condV_h₀ hInit)) ∧
    (∀ x y, dx (dx condV_v₀) x y = 0) ∧ (∀ x y, dy (dy condV_v₀) x y = 0) ∧
    (∀ x y, dx (dy condV_v₀) x y = 0) ∧
    (∀ x y, dx (condV_h₀ hInit) x y = 0) ∧ (∀ x y, dy (condV_h₀ hInit) x y = 0) :=
  ⟨fun _ _ ↦ rfl, ic_props_of_affine 0 0 0 hInit (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)⟩

/-- Condition VI satisfies the initial derivative hypotheses of Lemma 4 and Theorem 4. -/
theorem condVI_satisfies_tan_v_ic (fBar tauBar hInit : ℝ) :
    (∀ x y, condVI_v₀ fBar tauBar x y = -fBar * x - tauBar * y) ∧
    ContDiff ℝ 2 (Function.uncurry condVI_u₀) ∧ ContDiff ℝ 1 (Function.uncurry (condVI_h₀ hInit)) ∧
    (∀ x y, dx (dx condVI_u₀) x y = 0) ∧ (∀ x y, dy (dy condVI_u₀) x y = 0) ∧
    (∀ x y, dx (dy condVI_u₀) x y = 0) ∧
    (∀ x y, dx (condVI_h₀ hInit) x y = 0) ∧ (∀ x y, dy (condVI_h₀ hInit) x y = 0) :=
  ⟨fun _ _ ↦ rfl, ic_props_of_affine 0 0 0 hInit (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)⟩

/-- Condition VII satisfies the initial derivative hypotheses of Lemma 3 and Theorem 3. -/
theorem condVII_satisfies_tan_u_ic (fBar tauBar hInit : ℝ) :
    (∀ x y, condVII_u₀ fBar tauBar x y = fBar * y - tauBar * x) ∧
    ContDiff ℝ 2 (Function.uncurry (condVII_v₀ fBar tauBar)) ∧
    ContDiff ℝ 1 (Function.uncurry (condVII_h₀ hInit)) ∧
    (∀ x y, dx (dx (condVII_v₀ fBar tauBar)) x y = 0) ∧
    (∀ x y, dy (dy (condVII_v₀ fBar tauBar)) x y = 0) ∧
    (∀ x y, dx (dy (condVII_v₀ fBar tauBar)) x y = 0) ∧
    (∀ x y, dx (condVII_h₀ hInit) x y = 0) ∧ (∀ x y, dy (condVII_h₀ hInit) x y = 0) :=
  ⟨fun _ _ ↦ rfl, ic_props_of_affine 0 (-fBar) (-tauBar) hInit
    (fun s t ↦ by simp; ring) (fun _ _ ↦ rfl)⟩

/-- Condition VII satisfies the initial derivative hypotheses of Lemma 4 and Theorem 4. -/
theorem condVII_satisfies_tan_v_ic (fBar tauBar hInit : ℝ) :
    (∀ x y, condVII_v₀ fBar tauBar x y = -fBar * x - tauBar * y) ∧
    ContDiff ℝ 2 (Function.uncurry (condVII_u₀ fBar tauBar)) ∧
    ContDiff ℝ 1 (Function.uncurry (condVII_h₀ hInit)) ∧
    (∀ x y, dx (dx (condVII_u₀ fBar tauBar)) x y = 0) ∧
    (∀ x y, dy (dy (condVII_u₀ fBar tauBar)) x y = 0) ∧
    (∀ x y, dx (dy (condVII_u₀ fBar tauBar)) x y = 0) ∧
    (∀ x y, dx (condVII_h₀ hInit) x y = 0) ∧ (∀ x y, dy (condVII_h₀ hInit) x y = 0) :=
  ⟨fun _ _ ↦ rfl, ic_props_of_affine 0 (-tauBar) fBar hInit
    (fun s t ↦ by simp; ring) (fun _ _ ↦ rfl)⟩

/-! ### 2. Private Integration, Summation, and Adomian Polynomial Helpers -/

private lemma tsum_zero_tail {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = 0) : (∑' n, g n) = g 0 :=
  tsum_eq_single 0 fun n hn ↦ by rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩; exact hg k

private lemma tsum_pow_zero (a : ℕ → ℝ) : (∑' n : ℕ, a n * (0 : ℝ) ^ n) = a 0 := by
  rw [tsum_zero_tail fun k ↦ by simp [zero_pow (Nat.succ_ne_zero k)]]; simp

private lemma neg_integral_mul_pow (c t : ℝ) (m : ℕ) :
    -∫ s in (0 : ℝ)..t, c * s ^ m = -(c / ((m + 1 : ℕ) : ℝ)) * t ^ (m + 1) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (c / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1)) (c * s ^ m) s := by
    intro s _
    refine ((hasDerivAt_pow (m + 1) s).const_mul (c / ((m + 1 : ℕ) : ℝ))).congr_deriv ?_
    have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.add_sub_cancel]; field_simp [hn]
  have hcont : Continuous (fun s : ℝ ↦ c * s ^ m) := continuous_const.mul (continuous_pow m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t),
    zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero]
  ring

private lemma sum_range_mul_pow_add {m : ℕ} (f g : ℕ → ℝ) (s : ℝ) :
    (∑ j ∈ Finset.range (m + 1), (f j * s ^ j) * (g (m - j) * s ^ (m - j))) =
      (∑ j ∈ Finset.range (m + 1), f j * g (m - j)) * s ^ m := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc
    (f j * s ^ j) * (g (m - j) * s ^ (m - j))
      = f j * g (m - j) * (s ^ j * s ^ (m - j)) := by ring
    _ = f j * g (m - j) * s ^ (j + (m - j)) := by rw [← pow_add]
    _ = f j * g (m - j) * s ^ m := by rw [Nat.add_sub_cancel' hjn]

private lemma sum_range_comm_sub {m : ℕ} (f g : ℕ → ℝ) :
    (∑ j ∈ Finset.range (m + 1), f j * g (m - j)) =
      ∑ j ∈ Finset.range (m + 1), g j * f (m - j) := by
  rw [← Finset.sum_range_reflect (fun j ↦ g j * f (m - j)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have heq1 : m + 1 - 1 - j = m - j := by omega
  have heq2 : m - (m - j) = j := by omega
  rw [heq1, heq2, mul_comm]

private lemma adomianPoly_u0_head {m : ℕ} {fBar tauBar : ℝ} {uSeq g : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hu0 : ∀ x y s, uSeq 0 x y s = fBar * y - tauBar * x)
    (huz : ∀ j, 0 < j → j ≤ m → ∀ x y s, uSeq j x y s = 0) (x y s : ℝ) :
    adomianPoly uSeq g m x y s = (fBar * y - tauBar * x) * g m x y s := by
  rw [adomianPoly_apply, Finset.sum_eq_single 0 (fun j hj hne ↦ by
      rw [huz j (Nat.pos_of_ne_zero hne) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul])
    (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hm), Nat.sub_zero, hu0]

private lemma adomianPoly_affine_mul {m : ℕ} (a₀ ax ay d : ℕ → ℝ → ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ j ≤ m, ∀ x y s, f j x y s = a₀ j s + ax j s * x + ay j s * y)
    (hg : ∀ j ≤ m, ∀ x y s, g j x y s = d j s) (x y s : ℝ) :
    adomianPoly f g m x y s =
      (∑ j ∈ Finset.range (m + 1), a₀ j s * d (m - j) s) +
      (∑ j ∈ Finset.range (m + 1), ax j s * d (m - j) s) * x +
      (∑ j ∈ Finset.range (m + 1), ay j s * d (m - j) s) * y := by
  simp only [adomianPoly_apply]
  rw [Finset.sum_congr rfl fun j hj ↦ show f j x y s * g (m - j) x y s =
      a₀ j s * d (m - j) s + ax j s * d (m - j) s * x + ay j s * d (m - j) s * y by
    rw [hf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x y s,
      hg (m - j) (Nat.sub_le m j) x y s]; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]

private lemma isSWESolutionOn_congr {F fBar tauBar : ℝ} {D : ℝ → ℝ → ℝ} {T : Set ℝ}
    (hTo : IsOpen T) {u₁ u₂ v₁ v₂ h₁ h₂ : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ t ∈ T, ∀ x y, u₁ x y t = u₂ x y t)
    (hv : ∀ t ∈ T, ∀ x y, v₁ x y t = v₂ x y t)
    (hh : ∀ t ∈ T, ∀ x y, h₁ x y t = h₂ x y t)
    (hsol : IsSWESolutionOn F fBar tauBar D T u₁ v₁ h₁) :
    IsSWESolutionOn F fBar tauBar D T u₂ v₂ h₂ := by
  rw [isSWESolutionOn_iff] at hsol ⊢
  have hfx : ∀ {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} {t}, (∀ x y, f₁ x y t = f₂ x y t) →
      (fun a b ↦ f₁ a b t) = fun a b ↦ f₂ a b t := fun hf ↦
    funext fun a ↦ funext fun b ↦ hf a b
  refine ⟨fun x y t ht ↦ ?_, fun x y t ht ↦ ?_⟩
  · have h1 := hsol.1 x y t ht
    rw [← hfx (hu t ht), ← hfx (hv t ht), ← hfx (hh t ht)]
    exact h1
  · obtain ⟨hdu, hdv, hdh⟩ := hsol.2 x y t ht
    have hev {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} (hf : ∀ s ∈ T, ∀ a b, f₁ a b s = f₂ a b s) :
        (fun s ↦ f₁ x y s) =ᶠ[𝓝 t] fun s ↦ f₂ x y s :=
      Filter.mem_of_superset (hTo.mem_nhds ht) fun s hs ↦ hf s hs x y
    rw [← hfx (hu t ht), ← hfx (hv t ht), ← hfx (hh t ht)]
    refine ⟨(hdu.congr_of_eventuallyEq (hev hu).symm).congr_deriv ?_,
      (hdv.congr_of_eventuallyEq (hev hv).symm).congr_deriv ?_,
      (hdh.congr_of_eventuallyEq (hev hh).symm).congr_deriv ?_⟩
    · simp only [hu t ht, hv t ht]
    · simp only [hu t ht, hv t ht]
    · simp only [hu t ht, hv t ht, hh t ht]

/-! ### 3. Lemma 3, Taylor/Adomian Recurrence, and Theorem 3 (`tan_u` Case) -/

private noncomputable def tanUCoeffs (fBar tauBar b₀ bx₀ by₀ c₀ : ℝ) :
    ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (b₀, bx₀, by₀, c₀)
  | m + 1 =>
    let bm := (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ m).1
    let bxm := (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ m).2.1
    let bym := (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ m).2.2.1
    let cm := (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ m).2.2.2
    let invN : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    (invN * (-(∑ j ∈ Finset.range (m + 1),
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (min j m)).1 *
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (m - j)).2.2.1) - tauBar * bm),
     invN * ((if m = 0 then fBar * tauBar else 0) -
       ∑ j ∈ Finset.range (m + 1),
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (min j m)).2.1 *
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (m - j)).2.2.1),
     invN * (-fBar * bxm -
       (∑ j ∈ Finset.range (m + 1),
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (min j m)).2.2.1 *
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (m - j)).2.2.1) -
       (if m = 0 then fBar ^ 2 else 0) - tauBar * bym),
     invN * (tauBar * cm -
       ∑ j ∈ Finset.range (m + 1),
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (min j m)).2.2.2 *
        (tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀ (m - j)).2.2.1))
termination_by n => n
decreasing_by all_goals omega

private lemma tanUCoeffs_isRec (fBar tauBar b₀ bx₀ by₀ c₀ : ℝ) :
    let seq := tanUCoeffs fBar tauBar b₀ bx₀ by₀ c₀
    IsTanUODECoeffRec fBar tauBar
      (fun n ↦ (seq n).1) (fun n ↦ (seq n).2.1)
      (fun n ↦ (seq n).2.2.1) (fun n ↦ (seq n).2.2.2) := by
  intro seq
  rw [isTanUODECoeffRec_iff]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩ <;>
  · have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    dsimp only [seq]
    rw [tanUCoeffs.eq_2]
    field_simp [hn]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]

/-- Explicit monomial-in-`t` Taylor/Adomian structure and ODE coefficient recurrence
`IsTanUODECoeffRec` for any ADM sequence satisfying Lemma 3's `tan_u` initial conditions. -/
theorem admSeq_tan_u_coeffs {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∀ x y, u₀ x y = fBar * y - tauBar * x)
    (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hv_xx : ∀ x y, dx (dx v₀) x y = 0) (hv_yy : ∀ x y, dy (dy v₀) x y = 0)
    (hv_xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    ∃ B Bx By C : ℕ → ℝ,
      (B 0 = v₀ 0 0 ∧ Bx 0 = dx v₀ 0 0 ∧ By 0 = dy v₀ 0 0 ∧ C 0 = h₀ 0 0) ∧
      IsTanUODECoeffRec fBar tauBar B Bx By C ∧
      (∀ x y t, uSeq 0 x y t = fBar * y - tauBar * x) ∧
      (∀ n, 0 < n → ∀ x y t, uSeq n x y t = 0) ∧
      (∀ n x y t, vSeq n x y t = (B n + Bx n * x + By n * y) * t ^ n) ∧
      (∀ n x y t, hSeq n x y t = C n * t ^ n) := by
  obtain ⟨v₀₀, v₀x, v₀y, hv₀_aff⟩ := eq_affine_of_second_partials_eq_zero hv₀ hv_xx hv_yy hv_xy
  have hh₀_const : ∀ x y, h₀ x y = h₀ 0 0 := eq_const_of_dx_dy_eq_zero hh₀ hh_x hh_y
  have hv₀_eq : ∀ x y, v₀ x y = v₀ 0 0 + dx v₀ 0 0 * x + dy v₀ 0 0 * y := fun x y ↦ by
    rw [hv₀_aff 0 0, dx_of_affine hv₀_aff, dy_of_affine hv₀_aff, hv₀_aff x y]; ring
  let seq := tanUCoeffs fBar tauBar (v₀ 0 0) (dx v₀ 0 0) (dy v₀ 0 0) (h₀ 0 0)
  let B : ℕ → ℝ := fun n ↦ (seq n).1
  let Bx : ℕ → ℝ := fun n ↦ (seq n).2.1
  let By : ℕ → ℝ := fun n ↦ (seq n).2.2.1
  let C : ℕ → ℝ := fun n ↦ (seq n).2.2.2
  rw [isADMSeq_iff] at hadm
  have hmain : ∀ n : ℕ,
      ((n = 0 → ∀ x y t, uSeq n x y t = fBar * y - tauBar * x) ∧
       (0 < n → ∀ x y t, uSeq n x y t = 0)) ∧
      (∀ x y t, vSeq n x y t = (B n + Bx n * x + By n * y) * t ^ n) ∧
      (∀ x y t, hSeq n x y t = C n * t ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | m
    · refine ⟨⟨fun _ x y t ↦ by rw [(hadm.1 x y t).1, hu₀], fun h ↦ absurd h (lt_irrefl 0)⟩,
        fun x y t ↦ ?_, fun x y t ↦ ?_⟩
      · simp only [B, Bx, By, seq, tanUCoeffs.eq_1, pow_zero, mul_one]
        rw [(hadm.1 x y t).2.1, hv₀_eq]
      · simp only [C, seq, tanUCoeffs.eq_1, pow_zero, mul_one]
        rw [(hadm.1 x y t).2.2, hh₀_const]
    · have hu0_eq := (ih 0 (Nat.succ_pos m)).1.1 rfl
      have hu_zero : ∀ j, 0 < j → j ≤ m → ∀ x y t, uSeq j x y t = 0 := fun j hp hj ↦
        (ih j (Nat.lt_succ_of_le hj)).1.2 hp
      have hv_repr : ∀ j ≤ m, ∀ x y s,
          vSeq j x y s = B j * s ^ j + Bx j * s ^ j * x + By j * s ^ j * y :=
        fun j hj x y s ↦ by
          rw [(ih j (Nat.lt_succ_of_le hj)).2.1 x y s]; ring
      have hh_repr : ∀ j ≤ m, ∀ x y s, hSeq j x y s = C j * s ^ j :=
        fun j hj x y s ↦ (ih j (Nat.lt_succ_of_le hj)).2.2 x y s
      have hu_succ : ∀ x y t, uSeq (m + 1) x y t = 0 := fun x y t ↦ by
        rw [(hadm.2 m x y t).1]
        trans -∫ _ in (0 : ℝ)..t, (0 : ℝ)
        · congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have ha1 := adomianPoly_u0_head
            (g := fun k a b r ↦ dx (fun x' y' ↦ uSeq k x' y' r) a b) hu0_eq hu_zero x y s
          have ha2 : adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ uSeq k x' y' r) a b)
              m x y s = vSeq m x y s * fBar := by
            rw [adomianPoly_apply, Finset.sum_eq_single m (fun j hj hne ↦ by
                rw [dy_of_const (fun x' y' ↦ hu_zero _ (Nat.sub_pos_of_lt
                  (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne))
                  (Nat.sub_le _ _) x' y' s), mul_zero])
              (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm), Nat.sub_self,
              dy_of_affine (a := 0) (b := -tauBar) (c := fBar) (fun x' y' ↦ by rw [hu0_eq]; ring)]
          rw [ha1, ha2, dx_of_const (fun x' y' ↦ hh_repr m le_rfl x' y' s)]
          rcases m with _ | m'
          · rw [dx_of_affine (a := 0) (b := -tauBar) (c := fBar)
              (fun x' y' ↦ by rw [hu0_eq]; ring), hu0_eq]; ring
          · rw [dx_of_const (fun x' y' ↦ hu_zero _ (Nat.succ_pos m') le_rfl x' y' s),
              hu_zero _ (Nat.succ_pos m') le_rfl]; ring
        · simp only [intervalIntegral.integral_zero, neg_zero]
      have hrec := (isTanUODECoeffRec_iff fBar tauBar B Bx By C).mp
        (tanUCoeffs_isRec fBar tauBar (v₀ 0 0) (dx v₀ 0 0) (dy v₀ 0 0) (h₀ 0 0))
      have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hv_succ : ∀ x y t, vSeq (m + 1) x y t =
          (B (m + 1) + Bx (m + 1) * x + By (m + 1) * y) * t ^ (m + 1) := fun x y t ↦ by
        let p₀ : ℝ := (∑ j ∈ Finset.range (m + 1), B j * By (m - j)) + tauBar * B m
        let px : ℝ := (∑ j ∈ Finset.range (m + 1), Bx j * By (m - j)) -
          if m = 0 then fBar * tauBar else 0
        let py : ℝ := fBar * Bx m + (∑ j ∈ Finset.range (m + 1), By j * By (m - j)) +
          (if m = 0 then fBar ^ 2 else 0) + tauBar * By m
        rw [(hadm.2 m x y t).2.1]
        have hint : (fun s ↦ adomianPoly uSeq (fun k a b r ↦ dx (fun x' y' ↦ vSeq k x' y' r) a b)
            m x y s + adomianPoly vSeq (fun k a b r ↦ dy (fun x' y' ↦ vSeq k x' y' r) a b)
            m x y s + (1 / F ^ 2) * dy (fun x' y' ↦ hSeq m x' y' s) x y +
            fBar * uSeq m x y s + tauBar * vSeq m x y s) =
            fun s ↦ (p₀ + px * x + py * y) * s ^ m := by
          ext s
          have ha1 := adomianPoly_u0_head
            (g := fun k a b r ↦ dx (fun x' y' ↦ vSeq k x' y' r) a b) hu0_eq hu_zero x y s
          rw [dx_of_affine (fun x' y' ↦ hv_repr m le_rfl x' y' s)] at ha1
          have ha2 := adomianPoly_affine_mul (fun j s ↦ B j * s ^ j) (fun j s ↦ Bx j * s ^ j)
            (fun j s ↦ By j * s ^ j) (fun j s ↦ By j * s ^ j) vSeq
            (fun k a b r ↦ dy (fun x' y' ↦ vSeq k x' y' r) a b) hv_repr
            (fun j hj a b r ↦ dy_of_affine (fun x' y' ↦ hv_repr j hj x' y' r) a b) x y s
          rw [sum_range_mul_pow_add B By s, sum_range_mul_pow_add Bx By s,
            sum_range_mul_pow_add By By s] at ha2
          have hum : fBar * uSeq m x y s =
              (-(if m = 0 then fBar * tauBar else 0) * x +
                (if m = 0 then fBar ^ 2 else 0) * y) * s ^ m := by
            rcases m with _ | m'
            · simp only [↓reduceIte, hu0_eq, pow_zero, mul_one]; ring
            · simp [hu_zero (m' + 1) (Nat.succ_pos m') le_rfl x y s]
          rw [ha1, ha2, dy_of_const (fun x' y' ↦ hh_repr m le_rfl x' y' s), hum,
            hv_repr m le_rfl x y s]
          dsimp only [p₀, px, py]; ring
        rw [hint, neg_integral_mul_pow (p₀ + px * x + py * y) t m]
        have hB : -p₀ / ((m + 1 : ℕ) : ℝ) = B (m + 1) := by
          have := hrec.1 m; dsimp only [p₀]; field_simp [hn]; linarith
        have hBx : -px / ((m + 1 : ℕ) : ℝ) = Bx (m + 1) := by
          have := hrec.2.1 m; dsimp only [px]; field_simp [hn]; linarith
        have hBy : -py / ((m + 1 : ℕ) : ℝ) = By (m + 1) := by
          have := hrec.2.2.1 m; dsimp only [py]; field_simp [hn]; linarith
        rw [← hB, ← hBx, ← hBy]; ring
      have hh_succ : ∀ x y t, hSeq (m + 1) x y t = C (m + 1) * t ^ (m + 1) := fun x y t ↦ by
        let q : ℝ := -(tauBar * C m) + ∑ j ∈ Finset.range (m + 1), C j * By (m - j)
        rw [(hadm.2 m x y t).2.2]
        have hint : (fun s ↦ dx (fun x' y' ↦ adomianPoly uSeq hSeq m x' y' s) x y +
            dy (fun x' y' ↦ adomianPoly vSeq hSeq m x' y' s) x y +
            dx (fun x' y' ↦ uSeq m x' y' s * 0) x y +
            dy (fun x' y' ↦ vSeq m x' y' s * 0) x y) = fun s ↦ q * s ^ m := by
          ext s
          have hdy_vh : dy (fun x' y' ↦ adomianPoly vSeq hSeq m x' y' s) x y =
              (∑ j ∈ Finset.range (m + 1), C j * By (m - j)) * s ^ m := by
            rw [dy_of_affine (fun x' y' ↦ adomianPoly_affine_mul (fun j s ↦ B j * s ^ j)
              (fun j s ↦ Bx j * s ^ j) (fun j s ↦ By j * s ^ j) (fun j s ↦ C j * s ^ j)
              vSeq hSeq hv_repr hh_repr x' y' s), sum_range_mul_pow_add By C s,
              sum_range_comm_sub By C]
          rw [dx_of_affine (a := 0) (b := -tauBar * (C m * s ^ m)) (c := fBar * (C m * s ^ m))
              (fun x' y' ↦ by rw [adomianPoly_u0_head hu0_eq hu_zero, hh_repr m le_rfl]; ring),
            hdy_vh, dx_of_const (fun _ _ ↦ mul_zero _), dy_of_const (fun _ _ ↦ mul_zero _)]
          dsimp only [q]; ring
        rw [hint, neg_integral_mul_pow q t m]
        have hC : -q / ((m + 1 : ℕ) : ℝ) = C (m + 1) := by
          have := hrec.2.2.2 m; dsimp only [q]; field_simp [hn]; linarith
        rw [← hC]; ring
      exact ⟨⟨fun h ↦ absurd h (Nat.succ_ne_zero m), fun _ ↦ hu_succ⟩, hv_succ, hh_succ⟩
  refine ⟨B, Bx, By, C,
    ⟨by simp only [B, seq, tanUCoeffs.eq_1], by simp only [Bx, seq, tanUCoeffs.eq_1],
      by simp only [By, seq, tanUCoeffs.eq_1], by simp only [C, seq, tanUCoeffs.eq_1]⟩,
    tanUCoeffs_isRec fBar tauBar (v₀ 0 0) (dx v₀ 0 0) (dy v₀ 0 0) (h₀ 0 0),
    (hmain 0).1.1 rfl, fun n hn ↦ (hmain n).1.2 hn,
    fun n ↦ (hmain n).2.1, fun n ↦ (hmain n).2.2⟩

/-- Lemma 3 (`ADM:PartialDerivativeCoeffLemma_tan_u`): under flat topography `D = 0` and
initial conditions `u₀(x, y) = fBar * y - tauBar * x`, `∂²v₀/∂x² = ∂²v₀/∂y² = ∂²v₀/∂x∂y = 0`,
and `∂h₀/∂x = ∂h₀/∂y = 0`, higher-order ADM components `u_n` (`n ≥ 1`) vanish identically, `v_n`
have vanishing second partials, and `h_n` have vanishing first partials. -/
theorem lemma3_partialDeriv_coeff_tan_u {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∀ x y, u₀ x y = fBar * y - tauBar * x)
    (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hv_xx : ∀ x y, dx (dx v₀) x y = 0) (hv_yy : ∀ x y, dy (dy v₀) x y = 0)
    (hv_xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    (∀ n, 0 < n → ∀ x y t, uSeq n x y t = 0) ∧
    (∀ n x y t,
      dx (dx (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dy (dy (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ vSeq n a b t)) x y = 0 ∧
      dx (fun a b ↦ hSeq n a b t) x y = 0 ∧
      dy (fun a b ↦ hSeq n a b t) x y = 0) := by
  obtain ⟨B, Bx, By, C, _, _, _, hu_pos, hv_eq, hh_eq⟩ :=
    admSeq_tan_u_coeffs hadm hu₀ hv₀ hh₀ hv_xx hv_yy hv_xy hh_x hh_y
  refine ⟨hu_pos, fun n x y t ↦ affine_partials_zero
    (a := B n * t ^ n) (b := Bx n * t ^ n) (c := By n * t ^ n) (d := C n * t ^ n)
    (fun a b ↦ by rw [hv_eq n a b t]; ring) (fun a b ↦ hh_eq n a b t) x y⟩

private lemma ode_of_isSWESolutionOn_at_t_tan_u {F fBar tauBar : ℝ}
    {u v h : ℝ → ℝ → ℝ → ℝ} {T : Set ℝ} {t : ℝ} (ht : t ∈ T)
    (hsol : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h)
    (hu_eq : ∀ a b, u a b t = fBar * b - tauBar * a)
    (hv_eq : ∀ a b, v a b t = v 0 0 t + (v 1 0 t - v 0 0 t) * a + (v 0 1 t - v 0 0 t) * b)
    (hh_eq : ∀ a b, h a b t = h 0 0 t) :
    HasDerivAt (fun s ↦ v 0 0 s)
      (-(v 0 0 t) * (v 0 1 t - v 0 0 t) - tauBar * v 0 0 t) t ∧
    HasDerivAt (fun s ↦ v 1 0 s - v 0 0 s)
      (fBar * tauBar - (v 1 0 t - v 0 0 t) * (v 0 1 t - v 0 0 t)) t ∧
    HasDerivAt (fun s ↦ v 0 1 s - v 0 0 s)
      (-fBar * (v 1 0 t - v 0 0 t) - (v 0 1 t - v 0 0 t) ^ 2 - fBar ^ 2 -
        tauBar * (v 0 1 t - v 0 0 t)) t ∧
    HasDerivAt (fun s ↦ h 0 0 s)
      (-(h 0 0 t) * (v 0 1 t - v 0 0 t) + tauBar * h 0 0 t) t := by
  rw [isSWESolutionOn_iff] at hsol
  have hvpt (a b : ℝ) : HasDerivAt (fun s ↦ v a b s)
      (-((fBar * b - tauBar * a) * (v 1 0 t - v 0 0 t)) -
        (v 0 0 t + (v 1 0 t - v 0 0 t) * a + (v 0 1 t - v 0 0 t) * b) * (v 0 1 t - v 0 0 t) -
        fBar * (fBar * b - tauBar * a) -
        tauBar * (v 0 0 t + (v 1 0 t - v 0 0 t) * a + (v 0 1 t - v 0 0 t) * b)) t := by
    have hp := (hsol.2 a b t ht).2.1
    rw [hu_eq a b, hv_eq a b, dx_of_affine hv_eq, dy_of_affine hv_eq, dy_of_const hh_eq] at hp
    exact hp.congr_deriv (by ring)
  have hh00 := (hsol.2 0 0 t ht).2.2
  rw [dx_of_affine (a := 0) (b := -tauBar * h 0 0 t) (c := fBar * h 0 0 t)
      (fun a b ↦ by rw [hu_eq a b, hh_eq a b]; ring) 0 0,
    dy_of_affine (a := v 0 0 t * h 0 0 t) (b := (v 1 0 t - v 0 0 t) * h 0 0 t)
      (c := (v 0 1 t - v 0 0 t) * h 0 0 t)
      (fun a b ↦ by rw [hv_eq a b, hh_eq a b]; ring) 0 0] at hh00
  exact ⟨(hvpt 0 0).congr_deriv (by ring), ((hvpt 1 0).sub (hvpt 0 0)).congr_deriv (by ring),
    ((hvpt 0 1).sub (hvpt 0 0)).congr_deriv (by ring), hh00.congr_deriv (by ring)⟩

/-- Equivalence between the shallow-water PDE system (`eq:SWE_non_dimen`) and the reduced ODE
system (`eq:ODE_tan_u`, `main.tex:630`) for fields of Theorem 3's `tan_u` affine ansatz form. -/
theorem swe_iff_ode_tan_u (F fBar tauBar : ℝ) (T : Set ℝ)
    (vTil₀ vTilx vTily hTil₀ : ℝ → ℝ) :
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T
      (fun x y _ ↦ fBar * y - tauBar * x)
      (fun x y t ↦ vTil₀ t + vTilx t * x + vTily t * y)
      (fun _ _ t ↦ hTil₀ t) ↔
    ∀ t ∈ T,
      HasDerivAt vTil₀ (-vTil₀ t * vTily t - tauBar * vTil₀ t) t ∧
      HasDerivAt vTilx (fBar * tauBar - vTilx t * vTily t) t ∧
      HasDerivAt vTily (-fBar * vTilx t - vTily t ^ 2 - fBar ^ 2 - tauBar * vTily t) t ∧
      HasDerivAt hTil₀ (-hTil₀ t * vTily t + tauBar * hTil₀ t) t := by
  refine ⟨fun hsol t ht ↦ ?_, fun hode ↦ ?_⟩
  · simpa only [mul_zero, add_zero, mul_one, add_sub_cancel_left] using
      ode_of_isSWESolutionOn_at_t_tan_u ht hsol (fun _ _ ↦ rfl) (fun _ _ ↦ by ring)
        (fun _ _ ↦ rfl)
  · rw [isSWESolutionOn_iff]
    refine ⟨fun x y t _ ↦ ⟨(differentiableAt_snd.const_mul fBar).sub
        (differentiableAt_fst.const_mul tauBar),
      ((differentiableAt_const _).add (differentiableAt_fst.const_mul _)).add
        (differentiableAt_snd.const_mul _),
      differentiableAt_const _, differentiableAt_const _⟩, fun x y t ht ↦ ?_⟩
    obtain ⟨hv₀, hvx, hvy, hh₀⟩ := hode t ht
    rw [dx_of_affine (a := 0) (b := -tauBar) (c := fBar) (fun a b ↦ by ring) x y,
      dy_of_affine (a := 0) (b := -tauBar) (c := fBar) (fun a b ↦ by ring) x y,
      dx_const, dx_affine, dy_affine, dy_const,
      dx_of_affine (a := 0) (b := -tauBar * hTil₀ t) (c := fBar * hTil₀ t)
        (fun a b ↦ by ring) x y,
      dy_of_affine (a := vTil₀ t * hTil₀ t) (b := vTilx t * hTil₀ t) (c := vTily t * hTil₀ t)
        (fun a b ↦ by ring) x y]
    exact ⟨(hasDerivAt_const t _).congr_deriv (by ring),
      ((hv₀.add (hvx.mul_const x)).add (hvy.mul_const y)).congr_deriv (by ring),
      hh₀.congr_deriv (by ring)⟩

/-- Conclusion predicate for Theorem 3 (`thm:ADM_order_n_tan_u`): initial values, reduced `tan_u`
affine ansatz representation, vanishing higher spatial partials, `eq:ODE_tan_u` (`HasDerivAt`) on
`T`, and shallow-water PDE satisfaction (`IsSWESolutionOn`) on `T`. -/
def TanUADMSolutionOn (F fBar tauBar : ℝ) (v₀ h₀ : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (T : Set ℝ)
    (vTil₀ vTilx vTily hTil₀ : ℝ → ℝ) : Prop :=
  (vTil₀ 0 = v₀ 0 0 ∧ vTilx 0 = dx v₀ 0 0 ∧ vTily 0 = dy v₀ 0 0 ∧ hTil₀ 0 = h₀ 0 0) ∧
  (∀ x y t, (∑' n, uSeq n x y t) = fBar * y - tauBar * x) ∧
  (∀ t ∈ T, ∀ x y,
    (∑' n, vSeq n x y t) = vTil₀ t + vTilx t * x + vTily t * y ∧
    (∑' n, hSeq n x y t) = hTil₀ t) ∧
  (∀ t ∈ T, ∀ x y,
    dx (dx (fun a b ↦ ∑' n, vSeq n a b t)) x y = 0 ∧
    dy (dy (fun a b ↦ ∑' n, vSeq n a b t)) x y = 0 ∧
    dx (dy (fun a b ↦ ∑' n, vSeq n a b t)) x y = 0 ∧
    dx (fun a b ↦ ∑' n, hSeq n a b t) x y = 0 ∧
    dy (fun a b ↦ ∑' n, hSeq n a b t) x y = 0) ∧
  (∀ t ∈ T,
    HasDerivAt vTil₀ (-vTil₀ t * vTily t - tauBar * vTil₀ t) t ∧
    HasDerivAt vTilx (fBar * tauBar - vTilx t * vTily t) t ∧
    HasDerivAt vTily (-fBar * vTilx t - vTily t ^ 2 - fBar ^ 2 - tauBar * vTily t) t ∧
    HasDerivAt hTil₀ (-hTil₀ t * vTily t + tauBar * hTil₀ t) t) ∧
  IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T
    (fun x y t ↦ ∑' n, uSeq n x y t)
    (fun x y t ↦ ∑' n, vSeq n x y t)
    (fun x y t ↦ ∑' n, hSeq n x y t)

/-- Unfolding equivalence for `TanUADMSolutionOn`. -/
theorem tanUADMSolutionOn_iff (F fBar tauBar : ℝ) (v₀ h₀ : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (T : Set ℝ) (vTil₀ vTilx vTily hTil₀ : ℝ → ℝ) :
    TanUADMSolutionOn F fBar tauBar v₀ h₀ uSeq vSeq hSeq T vTil₀ vTilx vTily hTil₀ ↔
      (vTil₀ 0 = v₀ 0 0 ∧ vTilx 0 = dx v₀ 0 0 ∧ vTily 0 = dy v₀ 0 0 ∧ hTil₀ 0 = h₀ 0 0) ∧
      (∀ x y t, (∑' n, uSeq n x y t) = fBar * y - tauBar * x) ∧
      (∀ t ∈ T, ∀ x y, (∑' n, vSeq n x y t) = vTil₀ t + vTilx t * x + vTily t * y ∧
        (∑' n, hSeq n x y t) = hTil₀ t) ∧
      (∀ t ∈ T, ∀ x y, dx (dx (fun a b ↦ ∑' n, vSeq n a b t)) x y = 0 ∧
        dy (dy (fun a b ↦ ∑' n, vSeq n a b t)) x y = 0 ∧
        dx (dy (fun a b ↦ ∑' n, vSeq n a b t)) x y = 0 ∧
        dx (fun a b ↦ ∑' n, hSeq n a b t) x y = 0 ∧
        dy (fun a b ↦ ∑' n, hSeq n a b t) x y = 0) ∧
      (∀ t ∈ T, HasDerivAt vTil₀ (-vTil₀ t * vTily t - tauBar * vTil₀ t) t ∧
        HasDerivAt vTilx (fBar * tauBar - vTilx t * vTily t) t ∧
        HasDerivAt vTily (-fBar * vTilx t - vTily t ^ 2 - fBar ^ 2 - tauBar * vTily t) t ∧
        HasDerivAt hTil₀ (-hTil₀ t * vTily t + tauBar * hTil₀ t) t) ∧
      IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T (fun x y t ↦ ∑' n, uSeq n x y t)
        (fun x y t ↦ ∑' n, vSeq n x y t) (fun x y t ↦ ∑' n, hSeq n x y t) := by rfl

/-- Open-domain Theorem 3 (`thm:ADM_order_n_tan_u`): on any open set `T` containing `0` where
`vSeq` and `hSeq` converge pointwise, the ADM series satisfies `TanUADMSolutionOn` (reduced affine
ansatz, vanishing higher spatial partials, `eq:ODE_tan_u`, and `IsSWESolutionOn` on `T`). -/
theorem thm3_adm_order_n_tan_u_on {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {T : Set ℝ}
    (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∀ x y, u₀ x y = fBar * y - tauBar * x)
    (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hv_xx : ∀ x y, dx (dx v₀) x y = 0) (hv_yy : ∀ x y, dy (dy v₀) x y = 0)
    (hv_xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0)
    (hsv : ∀ x y t, t ∈ T → Summable (fun n ↦ vSeq n x y t))
    (hsh : ∀ x y t, t ∈ T → Summable (fun n ↦ hSeq n x y t)) :
    ∃ vTil₀ vTilx vTily hTil₀ : ℝ → ℝ,
      TanUADMSolutionOn F fBar tauBar v₀ h₀ uSeq vSeq hSeq T vTil₀ vTilx vTily hTil₀ := by
  obtain ⟨B, Bx, By, C, hinit_c, hrec, hu0_seq, hu_pos, hv_seq, hh_seq⟩ :=
    admSeq_tan_u_coeffs hadm hu₀ hv₀ hh₀ hv_xx hv_yy hv_xy hh_x hh_y
  have hsB : ∀ t ∈ T, Summable fun n ↦ B n * t ^ n := fun t ht ↦
    (hsv 0 0 t ht).congr fun n ↦ by simp [hv_seq]
  have hsBx : ∀ t ∈ T, Summable fun n ↦ Bx n * t ^ n := fun t ht ↦
    ((hsv 1 0 t ht).sub (hsv 0 0 t ht)).congr fun n ↦ by simp only [hv_seq]; ring
  have hsBy : ∀ t ∈ T, Summable fun n ↦ By n * t ^ n := fun t ht ↦
    ((hsv 0 1 t ht).sub (hsv 0 0 t ht)).congr fun n ↦ by simp only [hv_seq]; ring
  have hsC : ∀ t ∈ T, Summable fun n ↦ C n * t ^ n := fun t ht ↦
    (hsh 0 0 t ht).congr fun n ↦ by simp [hh_seq]
  let vTil₀ t := ∑' n, B n * t ^ n
  let vTilx t := ∑' n, Bx n * t ^ n
  let vTily t := ∑' n, By n * t ^ n
  let hTil₀ t := ∑' n, C n * t ^ n
  have hsum_u : ∀ x y t, (∑' n, uSeq n x y t) = fBar * y - tauBar * x := fun x y t ↦ by
    rw [tsum_zero_tail fun k ↦ hu_pos (k + 1) (Nat.succ_pos k) x y t, hu0_seq]
  have hrepr : ∀ t ∈ T, ∀ x y,
      (∑' n, vSeq n x y t) = vTil₀ t + vTilx t * x + vTily t * y ∧
      (∑' n, hSeq n x y t) = hTil₀ t := fun t ht x y ↦ by
    have h1 := hsB t ht
    have h2 := (hsBx t ht).mul_right x
    have h3 := (hsBy t ht).mul_right y
    refine ⟨?_, tsum_congr fun n ↦ hh_seq n x y t⟩
    rw [tsum_congr fun n ↦ show vSeq n x y t = B n * t ^ n + Bx n * t ^ n * x +
        By n * t ^ n * y by rw [hv_seq]; ring,
      (h1.add h2).tsum_add h3, h1.tsum_add h2, tsum_mul_right, tsum_mul_right]
  have hode := hasDerivAt_tsum_of_isTanUODECoeffRec hTo hT0 hrec hsB hsBx hsBy hsC
  have hsol := isSWESolutionOn_congr hTo (fun t _ x y ↦ (hsum_u x y t).symm)
    (fun t ht x y ↦ (hrepr t ht x y).1.symm) (fun t ht x y ↦ (hrepr t ht x y).2.symm)
    ((swe_iff_ode_tan_u F fBar tauBar T vTil₀ vTilx vTily hTil₀).mpr hode)
  refine ⟨vTil₀, vTilx, vTily, hTil₀, ?_⟩
  rw [tanUADMSolutionOn_iff]
  exact ⟨⟨by dsimp [vTil₀]; rw [tsum_pow_zero, hinit_c.1],
      by dsimp [vTilx]; rw [tsum_pow_zero, hinit_c.2.1],
      by dsimp [vTily]; rw [tsum_pow_zero, hinit_c.2.2.1],
      by dsimp [hTil₀]; rw [tsum_pow_zero, hinit_c.2.2.2]⟩,
    hsum_u, hrepr, fun t ht x y ↦ affine_partials_zero (fun a d ↦ (hrepr t ht a d).1)
      (fun a d ↦ (hrepr t ht a d).2) x y, hode, hsol⟩

/-- Theorem 3 (`thm:ADM_order_n_tan_u`): unconditionally from flat topography `D = 0` and Lemma 3's
initial conditions, there exists `r > 0` such that on `T = (-r, r)` all three ADM series
converge pointwise and satisfy `TanUADMSolutionOn` (the reduced affine ansatz, vanishing higher
spatial partials, `eq:ODE_tan_u` at `main.tex:630`, and `IsSWESolutionOn`). -/
theorem thm3_adm_order_n_tan_u {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ∀ x y, u₀ x y = fBar * y - tauBar * x)
    (hv₀ : ContDiff ℝ 2 (Function.uncurry v₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hv_xx : ∀ x y, dx (dx v₀) x y = 0) (hv_yy : ∀ x y, dy (dy v₀) x y = 0)
    (hv_xy : ∀ x y, dx (dy v₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    ∃ r > 0, ∃ vTil₀ vTilx vTily hTil₀ : ℝ → ℝ,
      let T : Set ℝ := Set.Ioo (-r) r
      (∀ x y t, t ∈ T →
        Summable (fun n ↦ uSeq n x y t) ∧
        Summable (fun n ↦ vSeq n x y t) ∧
        Summable (fun n ↦ hSeq n x y t)) ∧
      TanUADMSolutionOn F fBar tauBar v₀ h₀ uSeq vSeq hSeq T vTil₀ vTilx vTily hTil₀ := by
  obtain ⟨B, Bx, By, C, _, hrec, _, hu_pos, hv_seq, hh_seq⟩ :=
    admSeq_tan_u_coeffs hadm hu₀ hv₀ hh₀ hv_xx hv_yy hv_xy hh_x hh_y
  obtain ⟨r, hr, hsum_c⟩ := exists_summable_of_isTanUODECoeffRec hrec
  have hsum : ∀ x y t, t ∈ Set.Ioo (-r) r →
      Summable (fun n ↦ uSeq n x y t) ∧
      Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t) := fun x y t ht ↦ by
    have hc := hsum_c t ht
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        hu_pos n (Nat.pos_of_ne_zero (Finset.mem_singleton.not.mp hn)) x y t,
      (hc.1.add ((hc.2.1.mul_right x).add (hc.2.2.1.mul_right y))).congr fun n ↦ ?_,
      hc.2.2.2.congr fun n ↦ (hh_seq n x y t).symm⟩
    rw [hv_seq]; ring
  obtain ⟨vTil₀, vTilx, vTily, hTil₀, htanU⟩ := thm3_adm_order_n_tan_u_on
    isOpen_Ioo ⟨neg_lt_zero.mpr hr, hr⟩ hadm hu₀ hv₀ hh₀ hv_xx hv_yy hv_xy hh_x hh_y
    (fun x y t ht ↦ (hsum x y t ht).2.1) (fun x y t ht ↦ (hsum x y t ht).2.2)
  exact ⟨r, hr, vTil₀, vTilx, vTily, hTil₀, hsum, htanU⟩

/-! ### 4. Coordinate-Swap Symmetry, Lemma 4, and Repaired Theorem 4 (`tan_v` Case) -/

private def swapXY (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y ↦ f y x
private def swapXYT (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ f y x t

private lemma dx_swapXY (f : ℝ → ℝ → ℝ) (x y : ℝ) : dx (swapXY f) x y = dy f y x := by
  simp [dx_apply, dy_apply, swapXY]
private lemma dy_swapXY (f : ℝ → ℝ → ℝ) (x y : ℝ) : dy (swapXY f) x y = dx f y x := by
  simp [dx_apply, dy_apply, swapXY]
private lemma dx_dx_swapXY (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    dx (dx (swapXY f)) x y = dy (dy f) y x := by
  rw [show dx (swapXY f) = swapXY (dy f) from by ext a b; exact dx_swapXY f a b, dx_swapXY]
private lemma dy_dy_swapXY (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    dy (dy (swapXY f)) x y = dx (dx f) y x := by
  rw [show dy (swapXY f) = swapXY (dx f) from by ext a b; exact dy_swapXY f a b, dy_swapXY]
private lemma dx_dy_swapXY {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    dx (dy (swapXY f)) x y = dx (dy f) y x := by
  rw [show dy (swapXY f) = swapXY (dx f) from by ext a b; exact dy_swapXY f a b,
    dx_swapXY, ← dx_dy_comm hf y x]
private lemma contDiff_swapXY {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) : ContDiff ℝ n (Function.uncurry (swapXY f)) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)
private lemma differentiableAt_swapXY {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (y, x)) :
    DifferentiableAt ℝ (Function.uncurry (swapXY f)) (x, y) := by
  change DifferentiableAt ℝ (Function.uncurry f ∘ fun p : ℝ × ℝ ↦ (p.2, p.1)) (x, y)
  exact hf.comp (x, y) (differentiableAt_snd.prodMk differentiableAt_fst)

private lemma isADMSeq_swap {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq) :
    IsADMSeq F (-fBar) tauBar (fun _ _ ↦ 0)
      (swapXY v₀) (swapXY u₀) (swapXY h₀)
      (fun n ↦ swapXYT (vSeq n)) (fun n ↦ swapXYT (uSeq n)) (fun n ↦ swapXYT (hSeq n)) := by
  rw [isADMSeq_iff] at hadm ⊢
  refine ⟨fun x y t ↦ ⟨(hadm.1 y x t).2.1, (hadm.1 y x t).1, (hadm.1 y x t).2.2⟩,
    fun n x y t ↦ ⟨?_, ?_, ?_⟩⟩ <;>
  [rw [show swapXYT (vSeq (n + 1)) x y t = vSeq (n + 1) y x t from rfl, (hadm.2 n y x t).2.1];
   rw [show swapXYT (uSeq (n + 1)) x y t = uSeq (n + 1) y x t from rfl, (hadm.2 n y x t).1];
   rw [show swapXYT (hSeq (n + 1)) x y t = hSeq (n + 1) y x t from rfl, (hadm.2 n y x t).2.2]] <;>
  · congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [adomianPoly_apply, swapXYT, dx_apply, dy_apply]; ring

private lemma isSWESolutionOn_swap {F fBar tauBar : ℝ} {T : Set ℝ} {u v h : ℝ → ℝ → ℝ → ℝ} :
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T u v h ↔
    IsSWESolutionOn F (-fBar) tauBar (fun _ _ ↦ 0) T
      (swapXYT v) (swapXYT u) (swapXYT h) := by
  have half : ∀ (F' f' : ℝ) (u' v' h' : ℝ → ℝ → ℝ → ℝ),
      IsSWESolutionOn F' f' tauBar (fun _ _ ↦ 0) T u' v' h' →
      IsSWESolutionOn F' (-f') tauBar (fun _ _ ↦ 0) T
        (swapXYT v') (swapXYT u') (swapXYT h') := by
    intro F' f' u' v' h' hs
    rw [isSWESolutionOn_iff] at hs ⊢
    refine ⟨fun x y t ht ↦ ?_, fun x y t ht ↦ ?_⟩
    · obtain ⟨du, dv, dh, _⟩ := hs.1 y x t ht
      exact ⟨differentiableAt_swapXY dv, differentiableAt_swapXY du,
        differentiableAt_swapXY dh, differentiableAt_const _⟩
    · obtain ⟨hu, hv, hh⟩ := hs.2 y x t ht
      have hdx (g : ℝ → ℝ → ℝ → ℝ) : dx (fun a b ↦ swapXYT g a b t) x y =
          dy (fun a b ↦ g a b t) y x := dx_swapXY (fun a b ↦ g a b t) x y
      have hdy (g : ℝ → ℝ → ℝ → ℝ) : dy (fun a b ↦ swapXYT g a b t) x y =
          dx (fun a b ↦ g a b t) y x := dy_swapXY (fun a b ↦ g a b t) x y
      refine ⟨by rw [hdx v', hdy v', hdx h']; exact hv.congr_deriv (by dsimp only [swapXYT]; ring),
        by rw [hdx u', hdy u', hdy h']; exact hu.congr_deriv (by dsimp only [swapXYT]; ring), ?_⟩
      rw [show (fun a b ↦ swapXYT v' a b t * (0 + swapXYT h' a b t)) =
          fun a b ↦ swapXYT (fun a b r ↦ v' a b r * (0 + h' a b r)) a b t from rfl,
        show (fun a b ↦ swapXYT u' a b t * (0 + swapXYT h' a b t)) =
          fun a b ↦ swapXYT (fun a b r ↦ u' a b r * (0 + h' a b r)) a b t from rfl, hdx, hdy]
      exact hh.congr_deriv (by ring)
  refine ⟨half F fBar u v h, fun hs ↦ ?_⟩
  have hs' := half F (-fBar) (swapXYT v) (swapXYT u) (swapXYT h) hs
  rwa [show swapXYT (swapXYT u) = u from rfl, show swapXYT (swapXYT v) = v from rfl,
    show swapXYT (swapXYT h) = h from rfl, neg_neg] at hs'

/-- Explicit monomial-in-`t` Taylor/Adomian structure and swapped ODE coefficient recurrence
`IsTanUODECoeffRec (-fBar) tauBar A Ay Ax C` for Lemma 4's `tan_v` initial conditions. -/
theorem admSeq_tan_v_coeffs {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hv₀ : ∀ x y, v₀ x y = -fBar * x - tauBar * y)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hu_xx : ∀ x y, dx (dx u₀) x y = 0) (hu_yy : ∀ x y, dy (dy u₀) x y = 0)
    (hu_xy : ∀ x y, dx (dy u₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    ∃ A Ax Ay C : ℕ → ℝ,
      (A 0 = u₀ 0 0 ∧ Ax 0 = dx u₀ 0 0 ∧ Ay 0 = dy u₀ 0 0 ∧ C 0 = h₀ 0 0) ∧
      IsTanUODECoeffRec (-fBar) tauBar A Ay Ax C ∧
      (∀ x y t, vSeq 0 x y t = -fBar * x - tauBar * y) ∧
      (∀ n, 0 < n → ∀ x y t, vSeq n x y t = 0) ∧
      (∀ n x y t, uSeq n x y t = (A n + Ax n * x + Ay n * y) * t ^ n) ∧
      (∀ n x y t, hSeq n x y t = C n * t ^ n) := by
  obtain ⟨A, Ay, Ax, C, hinit, hrec, hv0, hv_pos, hu_eq, hh_eq⟩ :=
    admSeq_tan_u_coeffs (isADMSeq_swap hadm) (fun x y ↦ by simp only [swapXY, hv₀])
      (contDiff_swapXY hu₀) (contDiff_swapXY hh₀)
      (fun x y ↦ by rw [dx_dx_swapXY]; exact hu_yy y x)
      (fun x y ↦ by rw [dy_dy_swapXY]; exact hu_xx y x)
      (fun x y ↦ by rw [dx_dy_swapXY hu₀]; exact hu_xy y x)
      (fun x y ↦ by rw [dx_swapXY]; exact hh_y y x)
      (fun x y ↦ by rw [dy_swapXY]; exact hh_x y x)
  refine ⟨A, Ax, Ay, C,
    ⟨hinit.1, by have h := hinit.2.2.1; rwa [dy_swapXY] at h,
      by have h := hinit.2.1; rwa [dx_swapXY] at h, hinit.2.2.2⟩,
    hrec, fun x y t ↦ by have h := hv0 y x t; simp only [swapXYT] at h; linarith,
    fun n hn x y t ↦ hv_pos n hn y x t,
    fun n x y t ↦ by have h := hu_eq n y x t; simp only [swapXYT] at h; linarith,
    fun n x y t ↦ hh_eq n y x t⟩

/-- Lemma 4 (`ADM:PartialDerivativeCoeffLemma_tan_v`): under flat topography `D = 0` and
initial conditions `v₀(x, y) = -fBar * x - tauBar * y`, `∂²u₀/∂x² = ∂²u₀/∂y² = ∂²u₀/∂x∂y = 0`,
and `∂h₀/∂x = ∂h₀/∂y = 0`, higher-order ADM components `v_n` (`n ≥ 1`) vanish identically, `u_n`
have vanishing second partials, and `h_n` have vanishing first partials. -/
theorem lemma4_partialDeriv_coeff_tan_v {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hv₀ : ∀ x y, v₀ x y = -fBar * x - tauBar * y)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hu_xx : ∀ x y, dx (dx u₀) x y = 0) (hu_yy : ∀ x y, dy (dy u₀) x y = 0)
    (hu_xy : ∀ x y, dx (dy u₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    (∀ n, 0 < n → ∀ x y t, vSeq n x y t = 0) ∧
    (∀ n x y t,
      dx (dx (fun a b ↦ uSeq n a b t)) x y = 0 ∧
      dy (dy (fun a b ↦ uSeq n a b t)) x y = 0 ∧
      dx (dy (fun a b ↦ uSeq n a b t)) x y = 0 ∧
      dx (fun a b ↦ hSeq n a b t) x y = 0 ∧
      dy (fun a b ↦ hSeq n a b t) x y = 0) := by
  obtain ⟨A, Ax, Ay, C, _, _, _, hv_pos, hu_eq, hh_eq⟩ :=
    admSeq_tan_v_coeffs hadm hv₀ hu₀ hh₀ hu_xx hu_yy hu_xy hh_x hh_y
  refine ⟨hv_pos, fun n x y t ↦ affine_partials_zero
    (a := A n * t ^ n) (b := Ax n * t ^ n) (c := Ay n * t ^ n) (d := C n * t ^ n)
    (fun a b ↦ by rw [hu_eq n a b t]; ring) (fun a b ↦ hh_eq n a b t) x y⟩

/-- Equivalence between the shallow-water PDE system (`eq:SWE_non_dimen`) and the sharp repaired
ODE system (`eq:ODE_tan_v` at `main.tex:767-772`, repaired) for fields of Theorem 4's `tan_v`
affine ansatz form, including `+ tauBar * hTil₀ t`. -/
theorem swe_iff_ode_tan_v (F fBar tauBar : ℝ) (T : Set ℝ)
    (uTil₀ uTilx uTily hTil₀ : ℝ → ℝ) :
    IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T
      (fun x y t ↦ uTil₀ t + uTilx t * x + uTily t * y)
      (fun x y _ ↦ -fBar * x - tauBar * y)
      (fun _ _ t ↦ hTil₀ t) ↔
    ∀ t ∈ T,
      HasDerivAt uTil₀ (-uTil₀ t * uTilx t - tauBar * uTil₀ t) t ∧
      HasDerivAt uTilx (-uTilx t ^ 2 + fBar * uTily t - fBar ^ 2 - tauBar * uTilx t) t ∧
      HasDerivAt uTily (-uTily t * uTilx t - tauBar * fBar) t ∧
      HasDerivAt hTil₀ (-hTil₀ t * uTilx t + tauBar * hTil₀ t) t := by
  have hsw : IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T
      (fun x y t ↦ uTil₀ t + uTilx t * x + uTily t * y)
      (fun x y _ ↦ -fBar * x - tauBar * y) (fun _ _ t ↦ hTil₀ t) ↔
      IsSWESolutionOn F (-fBar) tauBar (fun _ _ ↦ 0) T (fun x y _ ↦ (-fBar) * y - tauBar * x)
      (fun x y t ↦ uTil₀ t + uTily t * x + uTilx t * y) (fun _ _ t ↦ hTil₀ t) := by
    rw [isSWESolutionOn_swap,
      show swapXYT (fun x y _ ↦ -fBar * x - tauBar * y) =
        fun x y _ ↦ (-fBar) * y - tauBar * x from by funext x y _; simp [swapXYT],
      show swapXYT (fun x y t ↦ uTil₀ t + uTilx t * x + uTily t * y) =
        fun x y t ↦ uTil₀ t + uTily t * x + uTilx t * y from by
        funext x y t; simp [swapXYT]; ring]; rfl
  rw [hsw, swe_iff_ode_tan_u]
  exact ⟨fun h t ht ↦ let ⟨h0, hy, hx, hh⟩ := h t ht
      ⟨h0, hx.congr_deriv (by ring), hy.congr_deriv (by ring), hh⟩,
    fun h t ht ↦ let ⟨h0, hx, hy, hh⟩ := h t ht
      ⟨h0, hy.congr_deriv (by ring), hx.congr_deriv (by ring), hh⟩⟩

/-- Conclusion predicate for sharp repaired Theorem 4 (`thm:ADM_order_n_tan_v`): initial values,
reduced `tan_v` affine ansatz representation, vanishing higher spatial partials, repaired
`eq:ODE_tan_v` (`HasDerivAt`) on `T` with `+ tauBar * h̃₀(t)`, and `IsSWESolutionOn` on `T`. -/
def TanVADMSolutionOn (F fBar tauBar : ℝ) (u₀ h₀ : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (T : Set ℝ)
    (uTil₀ uTilx uTily hTil₀ : ℝ → ℝ) : Prop :=
  (uTil₀ 0 = u₀ 0 0 ∧ uTilx 0 = dx u₀ 0 0 ∧ uTily 0 = dy u₀ 0 0 ∧ hTil₀ 0 = h₀ 0 0) ∧
  (∀ x y t, (∑' n, vSeq n x y t) = -fBar * x - tauBar * y) ∧
  (∀ t ∈ T, ∀ x y,
    (∑' n, uSeq n x y t) = uTil₀ t + uTilx t * x + uTily t * y ∧
    (∑' n, hSeq n x y t) = hTil₀ t) ∧
  (∀ t ∈ T, ∀ x y,
    dx (dx (fun a b ↦ ∑' n, uSeq n a b t)) x y = 0 ∧
    dy (dy (fun a b ↦ ∑' n, uSeq n a b t)) x y = 0 ∧
    dx (dy (fun a b ↦ ∑' n, uSeq n a b t)) x y = 0 ∧
    dx (fun a b ↦ ∑' n, hSeq n a b t) x y = 0 ∧
    dy (fun a b ↦ ∑' n, hSeq n a b t) x y = 0) ∧
  (∀ t ∈ T,
    HasDerivAt uTil₀ (-uTil₀ t * uTilx t - tauBar * uTil₀ t) t ∧
    HasDerivAt uTilx (-uTilx t ^ 2 + fBar * uTily t - fBar ^ 2 - tauBar * uTilx t) t ∧
    HasDerivAt uTily (-uTily t * uTilx t - tauBar * fBar) t ∧
    HasDerivAt hTil₀ (-hTil₀ t * uTilx t + tauBar * hTil₀ t) t) ∧
  IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T
    (fun x y t ↦ ∑' n, uSeq n x y t)
    (fun x y t ↦ ∑' n, vSeq n x y t)
    (fun x y t ↦ ∑' n, hSeq n x y t)

/-- Unfolding equivalence for `TanVADMSolutionOn`. -/
theorem tanVADMSolutionOn_iff (F fBar tauBar : ℝ) (u₀ h₀ : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (T : Set ℝ) (uTil₀ uTilx uTily hTil₀ : ℝ → ℝ) :
    TanVADMSolutionOn F fBar tauBar u₀ h₀ uSeq vSeq hSeq T uTil₀ uTilx uTily hTil₀ ↔
      (uTil₀ 0 = u₀ 0 0 ∧ uTilx 0 = dx u₀ 0 0 ∧ uTily 0 = dy u₀ 0 0 ∧ hTil₀ 0 = h₀ 0 0) ∧
      (∀ x y t, (∑' n, vSeq n x y t) = -fBar * x - tauBar * y) ∧
      (∀ t ∈ T, ∀ x y, (∑' n, uSeq n x y t) = uTil₀ t + uTilx t * x + uTily t * y ∧
        (∑' n, hSeq n x y t) = hTil₀ t) ∧
      (∀ t ∈ T, ∀ x y, dx (dx (fun a b ↦ ∑' n, uSeq n a b t)) x y = 0 ∧
        dy (dy (fun a b ↦ ∑' n, uSeq n a b t)) x y = 0 ∧
        dx (dy (fun a b ↦ ∑' n, uSeq n a b t)) x y = 0 ∧
        dx (fun a b ↦ ∑' n, hSeq n a b t) x y = 0 ∧
        dy (fun a b ↦ ∑' n, hSeq n a b t) x y = 0) ∧
      (∀ t ∈ T, HasDerivAt uTil₀ (-uTil₀ t * uTilx t - tauBar * uTil₀ t) t ∧
        HasDerivAt uTilx (-uTilx t ^ 2 + fBar * uTily t - fBar ^ 2 - tauBar * uTilx t) t ∧
        HasDerivAt uTily (-uTily t * uTilx t - tauBar * fBar) t ∧
        HasDerivAt hTil₀ (-hTil₀ t * uTilx t + tauBar * hTil₀ t) t) ∧
      IsSWESolutionOn F fBar tauBar (fun _ _ ↦ 0) T (fun x y t ↦ ∑' n, uSeq n x y t)
        (fun x y t ↦ ∑' n, vSeq n x y t) (fun x y t ↦ ∑' n, hSeq n x y t) := by rfl

private lemma tanVADMSolutionOn_of_swap {F fBar tauBar : ℝ} {u₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {T : Set ℝ} {uTil₀ uTilx uTily hTil₀ : ℝ → ℝ}
    (htanU : TanUADMSolutionOn F (-fBar) tauBar (swapXY u₀) (swapXY h₀)
      (fun n ↦ swapXYT (vSeq n)) (fun n ↦ swapXYT (uSeq n)) (fun n ↦ swapXYT (hSeq n))
      T uTil₀ uTily uTilx hTil₀) :
    TanVADMSolutionOn F fBar tauBar u₀ h₀ uSeq vSeq hSeq T uTil₀ uTilx uTily hTil₀ := by
  rw [tanUADMSolutionOn_iff] at htanU
  rw [tanVADMSolutionOn_iff]
  obtain ⟨hinit, hsum_v, hrepr, _, hode, hsol⟩ := htanU
  have hrep : ∀ t ∈ T, ∀ x y, (∑' n, uSeq n x y t) = uTil₀ t + uTilx t * x + uTily t * y ∧
      (∑' n, hSeq n x y t) = hTil₀ t := fun t ht x y ↦ by
    obtain ⟨hu, hh⟩ := hrepr t ht y x; simp only [swapXYT] at hu hh; exact ⟨by linarith, hh⟩
  refine ⟨⟨hinit.1, by have h := hinit.2.2.1; rwa [dy_swapXY] at h,
      by have h := hinit.2.1; rwa [dx_swapXY] at h, hinit.2.2.2⟩,
    fun x y t ↦ by have h := hsum_v y x t; simp only [swapXYT] at h; linarith,
    hrep, fun t ht x y ↦ affine_partials_zero (fun a d ↦ (hrep t ht a d).1)
      (fun a d ↦ (hrep t ht a d).2) x y,
    fun t ht ↦ ?_, ?_⟩
  · obtain ⟨h0, hy, hx, hh⟩ := hode t ht
    exact ⟨h0, hx.congr_deriv (by ring), hy.congr_deriv (by ring), hh⟩
  · exact isSWESolutionOn_swap.mpr hsol

/-- Open-domain sharp repaired Theorem 4 (`thm:ADM_order_n_tan_v`): on any open set `T`
containing `0` where `uSeq` and `hSeq` converge pointwise, the ADM series satisfies
`TanVADMSolutionOn` (reduced affine ansatz, vanishing higher spatial partials, repaired
`eq:ODE_tan_v` with `+ tauBar * h̃₀(t)`, and `IsSWESolutionOn` on `T`). -/
theorem thm4_adm_order_n_tan_v_on {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {T : Set ℝ}
    (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hv₀ : ∀ x y, v₀ x y = -fBar * x - tauBar * y)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hu_xx : ∀ x y, dx (dx u₀) x y = 0) (hu_yy : ∀ x y, dy (dy u₀) x y = 0)
    (hu_xy : ∀ x y, dx (dy u₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0)
    (hsu : ∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t))
    (hsh : ∀ x y t, t ∈ T → Summable (fun n ↦ hSeq n x y t)) :
    ∃ uTil₀ uTilx uTily hTil₀ : ℝ → ℝ,
      TanVADMSolutionOn F fBar tauBar u₀ h₀ uSeq vSeq hSeq T uTil₀ uTilx uTily hTil₀ := by
  obtain ⟨uTil₀, uTily, uTilx, hTil₀, htanU⟩ :=
    thm3_adm_order_n_tan_u_on hTo hT0 (isADMSeq_swap hadm)
      (fun x y ↦ by simp only [swapXY, hv₀]) (contDiff_swapXY hu₀) (contDiff_swapXY hh₀)
      (fun x y ↦ by rw [dx_dx_swapXY]; exact hu_yy y x)
      (fun x y ↦ by rw [dy_dy_swapXY]; exact hu_xx y x)
      (fun x y ↦ by rw [dx_dy_swapXY hu₀]; exact hu_xy y x)
      (fun x y ↦ by rw [dx_swapXY]; exact hh_y y x) (fun x y ↦ by rw [dy_swapXY]; exact hh_x y x)
      (fun x y t ht ↦ hsu y x t ht) (fun x y t ht ↦ hsh y x t ht)
  exact ⟨uTil₀, uTilx, uTily, hTil₀, tanVADMSolutionOn_of_swap htanU⟩

/-- Sharp repaired Theorem 4 (`thm:ADM_order_n_tan_v`): unconditionally from flat topography
`D = 0` and Lemma 4's initial conditions, there exists `r > 0` such that on `T = (-r, r)` all
three ADM series converge pointwise and satisfy `TanVADMSolutionOn` (the reduced affine ansatz,
vanishing higher spatial partials, repaired `eq:ODE_tan_v` at `main.tex:767-772` with
`+ tauBar * h̃₀(t)`, and `IsSWESolutionOn`). -/
theorem thm4_adm_order_n_tan_v {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hv₀ : ∀ x y, v₀ x y = -fBar * x - tauBar * y)
    (hu₀ : ContDiff ℝ 2 (Function.uncurry u₀)) (hh₀ : ContDiff ℝ 1 (Function.uncurry h₀))
    (hu_xx : ∀ x y, dx (dx u₀) x y = 0) (hu_yy : ∀ x y, dy (dy u₀) x y = 0)
    (hu_xy : ∀ x y, dx (dy u₀) x y = 0)
    (hh_x : ∀ x y, dx h₀ x y = 0) (hh_y : ∀ x y, dy h₀ x y = 0) :
    ∃ r > 0, ∃ uTil₀ uTilx uTily hTil₀ : ℝ → ℝ,
      let T : Set ℝ := Set.Ioo (-r) r
      (∀ x y t, t ∈ T →
        Summable (fun n ↦ uSeq n x y t) ∧
        Summable (fun n ↦ vSeq n x y t) ∧
        Summable (fun n ↦ hSeq n x y t)) ∧
      TanVADMSolutionOn F fBar tauBar u₀ h₀ uSeq vSeq hSeq T uTil₀ uTilx uTily hTil₀ := by
  obtain ⟨r, hr, uTil₀, uTily, uTilx, hTil₀, hsum, htanU⟩ :=
    thm3_adm_order_n_tan_u (isADMSeq_swap hadm)
      (fun x y ↦ by simp only [swapXY, hv₀]) (contDiff_swapXY hu₀) (contDiff_swapXY hh₀)
      (fun x y ↦ by rw [dx_dx_swapXY]; exact hu_yy y x)
      (fun x y ↦ by rw [dy_dy_swapXY]; exact hu_xx y x)
      (fun x y ↦ by rw [dx_dy_swapXY hu₀]; exact hu_xy y x)
      (fun x y ↦ by rw [dx_swapXY]; exact hh_y y x) (fun x y ↦ by rw [dy_swapXY]; exact hh_x y x)
  exact ⟨r, hr, uTil₀, uTilx, uTily, hTil₀,
    fun x y t ht ↦ let ⟨hv, hu, hh⟩ := hsum y x t ht; ⟨hu, hv, hh⟩,
    tanVADMSolutionOn_of_swap htanU⟩

/-! ### 5. Theorem 4 Counterexample and Non-Vacuity Witnesses -/

/-- Counterexample refuting the printed ODE `eq:ODE_tan_v` (`main.tex:772`,
`d/dt h̃₀(t) = -h̃₀(t) ũ_x(t)`) in Theorem 4: for `F = 1, fBar = 1, tauBar = 1, hInit = 1` on
`T = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)`, the exact reduced solution
`u(x,y,t) = (-x - y) * Real.tan t`, `v(x,y,t) = -x - y`, `h(x,y,t) = Real.exp t / Real.cos t`
satisfies the shallow-water PDE `IsSWESolutionOn` on `T`, whereas at `t = 0 ∈ T`,
`HasDerivAt h̃₀ 1 0` while `-h̃₀ 0 * ũ_x 0 = 0 ≠ 1`. -/
theorem thm4_printed_ode_counterexample :
    (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    IsSWESolutionOn 1 1 1 (fun _ _ ↦ 0) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (fun x y t ↦ (-x - y) * Real.tan t)
      (fun x y _ ↦ -x - y)
      (fun _ _ t ↦ Real.exp t / Real.cos t) ∧
    (∀ x y t : ℝ, (-x - y) * Real.tan t = 0 + (-Real.tan t) * x + (-Real.tan t) * y ∧
      (-x - y : ℝ) = -(1 : ℝ) * x - (1 : ℝ) * y) ∧
    HasDerivAt (fun t ↦ Real.exp t / Real.cos t) 1 0 ∧
    -(Real.exp 0 / Real.cos 0) * (-Real.tan 0) = (0 : ℝ) ∧
    ¬ HasDerivAt (fun t ↦ Real.exp t / Real.cos t)
        (-(Real.exp 0 / Real.cos 0) * (-Real.tan 0)) 0 := by
  have h0T : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩
  have hode : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-0 * (-Real.tan t) - 1 * 0) t ∧
      HasDerivAt (fun s ↦ -Real.tan s)
        (-((-Real.tan t) ^ 2) + 1 * (-Real.tan t) - 1 ^ 2 - 1 * (-Real.tan t)) t ∧
      HasDerivAt (fun s ↦ -Real.tan s) (-(-Real.tan t) * (-Real.tan t) - 1 * 1) t ∧
      HasDerivAt (fun s ↦ Real.exp s / Real.cos s)
        (-(Real.exp t / Real.cos t) * (-Real.tan t) + 1 * (Real.exp t / Real.cos t)) t := by
    intro t ht
    have hc : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
    have htan : HasDerivAt (fun s ↦ -Real.tan s) (-(Real.tan t ^ 2) - 1) t := by
      convert (Real.hasDerivAt_tan hc).neg using 1
      rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq t]
    exact ⟨(hasDerivAt_const t _).congr_deriv (by ring), htan.congr_deriv (by ring),
      htan.congr_deriv (by ring), ((Real.hasDerivAt_exp t).fun_div
        (Real.hasDerivAt_cos t) hc).congr_deriv (by rw [Real.tan_eq_sin_div_cos]; field_simp; ring)⟩
  have hsol := (swe_iff_ode_tan_v 1 1 1 (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (fun _ ↦ 0) (fun t ↦ -Real.tan t) (fun t ↦ -Real.tan t)
    (fun t ↦ Real.exp t / Real.cos t)).mpr hode
  rw [show (fun x y t ↦ 0 + (-Real.tan t) * x + (-Real.tan t) * y) =
      fun x y t ↦ (-x - y) * Real.tan t from by funext x y t; ring,
    show (fun x y (_ : ℝ) ↦ -(1 : ℝ) * x - (1 : ℝ) * y) =
      fun x y _ ↦ -x - y from by funext x y _; ring] at hsol
  have hd0 : HasDerivAt (fun t ↦ Real.exp t / Real.cos t) 1 0 := by
    simpa using (hode 0 h0T).2.2.2
  have h0 : -(Real.exp 0 / Real.cos 0) * (-Real.tan 0) = (0 : ℝ) := by simp
  exact ⟨h0T, hsol, fun _ _ _ ↦ ⟨by ring, by ring⟩, hd0, h0,
    fun hb ↦ one_ne_zero (hd0.unique (by rwa [h0] at hb))⟩

/-- Non-degenerate joint-hypothesis witness for Lemma 3 (`lemma3_partialDeriv_coeff_tan_u`) and
Theorem 3 (`thm3_adm_order_n_tan_u`) under Condition V with `F = 1`, `fBar = 2`, `tauBar = 1`, and
`hInit = 3` (all nonzero). -/
theorem thm3_nonvacuous :
    let u₀ := condV_u₀ 2 1; let v₀ := condV_v₀; let h₀ := condV_h₀ 3
    let adm := admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀
    let uSeq := fun n ↦ (adm n).1; let vSeq := fun n ↦ (adm n).2.1
    let hSeq := fun n ↦ (adm n).2.2
    ((1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0) ∧
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq ∧
    (∀ x y, u₀ x y = 2 * y - 1 * x) ∧
    ContDiff ℝ 2 (Function.uncurry v₀) ∧ ContDiff ℝ 1 (Function.uncurry h₀) ∧
    (∀ x y, dx (dx v₀) x y = 0) ∧ (∀ x y, dy (dy v₀) x y = 0) ∧
    (∀ x y, dx (dy v₀) x y = 0) ∧ (∀ x y, dx h₀ x y = 0) ∧ (∀ x y, dy h₀ x y = 0) ∧
    ∃ r > 0, ∃ vTil₀ vTilx vTily hTil₀ : ℝ → ℝ,
      let T : Set ℝ := Set.Ioo (-r) r
      (∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t) ∧
        Summable (fun n ↦ vSeq n x y t) ∧ Summable (fun n ↦ hSeq n x y t)) ∧
      TanUADMSolutionOn 1 2 1 v₀ h₀ uSeq vSeq hSeq T vTil₀ vTilx vTily hTil₀ := by
  intro u₀ v₀ h₀ adm uSeq vSeq hSeq
  have hadm := isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀
  obtain ⟨hu, hcv, hch, hxx, hyy, hxy, hx, hy⟩ := condV_satisfies_tan_u_ic 2 1 3
  exact ⟨by norm_num, hadm, hu, hcv, hch, hxx, hyy, hxy, hx, hy,
    thm3_adm_order_n_tan_u hadm hu hcv hch hxx hyy hxy hx hy⟩

/-- Non-degenerate joint-hypothesis witness for Lemma 4 (`lemma4_partialDeriv_coeff_tan_v`) and
repaired Theorem 4 (`thm4_adm_order_n_tan_v`) under Condition VI with `F = 1`, `fBar = 2`,
`tauBar = 1`, and `hInit = 3` (all nonzero). -/
theorem thm4_nonvacuous :
    let u₀ := condVI_u₀; let v₀ := condVI_v₀ 2 1; let h₀ := condVI_h₀ 3
    let uSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ n).1
    let vSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ n).2.1
    let hSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ n).2.2
    ((1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0) ∧
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq ∧
    (∀ x y, v₀ x y = -2 * x - 1 * y) ∧
    ContDiff ℝ 2 (Function.uncurry u₀) ∧ ContDiff ℝ 1 (Function.uncurry h₀) ∧
    (∀ x y, dx (dx u₀) x y = 0) ∧ (∀ x y, dy (dy u₀) x y = 0) ∧
    (∀ x y, dx (dy u₀) x y = 0) ∧ (∀ x y, dx h₀ x y = 0) ∧ (∀ x y, dy h₀ x y = 0) ∧
    ∃ r > 0, ∃ uTil₀ uTilx uTily hTil₀ : ℝ → ℝ,
      let T : Set ℝ := Set.Ioo (-r) r
      (∀ x y t, t ∈ T → Summable (fun n ↦ uSeq n x y t) ∧
        Summable (fun n ↦ vSeq n x y t) ∧ Summable (fun n ↦ hSeq n x y t)) ∧
      TanVADMSolutionOn 1 2 1 u₀ h₀ uSeq vSeq hSeq T uTil₀ uTilx uTily hTil₀ := by
  intro u₀ v₀ h₀ uSeq vSeq hSeq
  have hadm := isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀
  obtain ⟨hv, hcu, hch, hxx, hyy, hxy, hx, hy⟩ := condVI_satisfies_tan_v_ic 2 1 3
  exact ⟨by norm_num, hadm, hv, hcu, hch, hxx, hyy, hxy, hx, hy,
    thm4_adm_order_n_tan_v hadm hv hcu hch hxx hyy hxy hx hy⟩

end Papers.arxiv_2304_14584

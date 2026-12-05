module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Karapetyants, "A fast continuous
   time approach for non-smooth convex optimization using Tikhonov regularization technique",
   arXiv:2303.09980 (v1), https://arxiv.org/abs/2303.09980. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09980.Conditions
public import Papers.arxiv_2303_09980.MainResult
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Convergence Rates and Infinite-Dimensional Witness for `arXiv:2303.09980v1`

This module formalizes Section 6 (explicit closed-form damping, integrating-factor, and forcing
evaluations for polynomial Tikhonov–Moreau schedules `ε(t) = 1 / t^d` and `λ(t) = t^l`, sublinear
exponential antiderivative bounds, `O(t^{-(d/2+1)})` Lyapunov energy decay, and concrete
polynomial convergence rates for objective values, proximal displacements, and trajectories) from
Mikhail Karapetyants, *"A fast continuous time approach for non-smooth convex optimization using
Tikhonov regularization technique"* (`arXiv:2303.09980v1`), together with an infinite-dimensional
nonsmooth instantiation on `ℓ²(ℕ; ℝ)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.dampingRate_polynomial`,
  `Papers.arxiv_2303_09980.integratingFactor_polynomial`,
  `Papers.arxiv_2303_09980.forcingTerm_polynomial`: closed-form evaluations of `μ(t)`, `Γ(t)`,
  and `g(t)` for `ε(t) = 1 / t^d` and `λ(t) = t^l`.
* `Papers.arxiv_2303_09980.hasDerivAt_exp_sublinear_div_mul`: derivative identity for the
  sublinear exponential comparison function `exp(((α - γ) / (1 - d / 2)) t^{1 - d / 2}) / (δ t)`.
* `Papers.arxiv_2303_09980.polynomial_lyapunovEnergy_rate`: `O(t^{-(d/2+1)})` decay of
  `lyapunovEnergy` for `0 ≤ l < d` and `(1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1)`.
* `Papers.arxiv_2303_09980.polynomial_convergence_rates`: strong trajectory convergence to
  `minNormMinimizer Φ` and polynomial convergence rates for `moreauEnvelope`, proximal objective
  values, squared proximal displacements, and squared Tikhonov minimizer distances.
* `Papers.arxiv_2303_09980.polynomial_prox_rate_of_minNormMinimizer_eq_zero`: accelerated
  `O(t^{-(d/2+1-l)})` squared proximal displacement bound when `minNormMinimizer Φ = 0`.
* `Papers.arxiv_2303_09980.counterexample_section6_prox_rate`: compiling scalar counterexample
  refuting `O(t^{-(d/2+1-l)})` squared proximal displacement decay when `minNormMinimizer Φ ≠ 0`.
* `Papers.arxiv_2303_09980.lpBallDeadzone`,
  `Papers.arxiv_2303_09980.lp_two_nonsmooth_tikhonov_witness`: infinite-dimensional nonsmooth
  convex deadzone objective on `ℓ²(ℕ; ℝ)` with a closed unit ball of global minimizers,
  minimal-norm selection `e₀`, and strong convergence with `O(t^{-3/2})` objective rates.

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 6 Subsections 6.1–6.2 (`L949–972`): `dampingRate_polynomial`,
  `integratingFactor_polynomial`, `forcingTerm_polynomial` (note that `L975–1026` is inside a
  `\begin{comment}...\end{comment}` block in the compiled source and is excluded).
* Section 6 Subsections 6.3–6.4 (`L1028–1060`): `hasDerivAt_exp_sublinear_div_mul`,
  `polynomial_lyapunovEnergy_rate`.
* Section 6 Subsection 6.5 (`L1061–1090`): `polynomial_convergence_rates`,
  `polynomial_prox_rate_of_minNormMinimizer_eq_zero`.
* Infinite-dimensional intended-domain verification on `ℓ²(ℕ; ℝ)`: `lpBallDeadzone`,
  `lp_two_nonsmooth_tikhonov_witness`.

## Formalization Notes

See `README.md#formalization-notes` for full details:

1. **Section 6.5 consolidated proximal rate (`L1085`)**: From the intermediate bound (`L1071`)
   `‖prox_{λ(t) Φ}(x(t)) - x(t)‖² ≤ 2 C₃ t^{l - d/2 - 1} + t^{l - d} ‖x*‖²` with `1 ≤ d < 2`,
   we have `l - d > l - d/2 - 1`, so when `x* ≠ 0` the `t^{l - d} ‖x*‖² = ‖x*‖² / t^{d - l}` term
   dominates (`polynomial_convergence_rates` proves `O(t^{-(d - l)})`). The faster rate
   `O(t^{-(d/2 + 1 - l)})` printed on `L1085` holds when `x* = 0`
   (`polynomial_prox_rate_of_minNormMinimizer_eq_zero`), whereas for `Φ(z) = |z - 1|` (`x* = 1`),
   `d = 6 / 5`, `l = 23 / 20`, `‖prox_{λ(t) Φ}(x(t)) - x(t)‖²` decays at order `t^{-1/10}` rather
   than `O(t^{-9/20})` (`counterexample_section6_prox_rate`).
2. **Endpoint parameter feasibility (`d = 1, β < 1`)**: Inherited from Section 5.1
   (`Conditions.lean`), polynomial parameter assumptions hold iff `0 ≤ l < d` and
   `(1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Subsections 6.1–6.2 (`L949–972`): Closed-Form Evaluations for `μ`, `Γ`, and `g` -/

section PolynomialClosedForms

private lemma sqrt_one_div_rpow {d t : ℝ} (ht : 0 < t) :
    Real.sqrt (1 / t ^ d) = 1 / t ^ (d / 2) := by
  rw [one_div_rpow_eq_rpow_neg ht.le d, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
    show -d * (1 / 2 : ℝ) = -(d / 2) by ring, ← one_div_rpow_eq_rpow_neg ht.le (d / 2)]

private lemma hasDerivAt_one_div_rpow_all (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ 1 / s ^ d) (-d * t ^ (-d - 1)) t := by
  have heq : (fun s : ℝ ↦ 1 / s ^ d) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (-d) := by
    filter_upwards [lt_mem_nhds ht] with s hs using one_div_rpow_eq_rpow_neg hs.le d
  exact (Real.hasDerivAt_rpow_const (p := -d) (Or.inl ht.ne')).congr_of_eventuallyEq heq

/-- Closed-form evaluation of `dampingRate α γ (fun s ↦ 1 / s ^ d) t` at `t > 0` for the
polynomial Tikhonov schedule `s ↦ 1 / s ^ d`. -/
theorem dampingRate_polynomial (α γ d : ℝ) {t : ℝ} (ht : 0 < t) :
    dampingRate α γ (fun s : ℝ ↦ 1 / s ^ d) t =
      (α - γ) / t ^ (d / 2) + d / (2 * t) := by
  rw [dampingRate_apply, sqrt_one_div_rpow ht, (hasDerivAt_one_div_rpow_all d ht).deriv]
  have hpow : t ^ (-d - 1) = 1 / (t ^ d * t) := by
    rw [show -d - 1 = -(d + 1) by ring, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_one,
      one_div]
  have htd_ne : t ^ d ≠ 0 := (Real.rpow_pos_of_pos ht d).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  rw [hpow]
  field_simp
  ring

/-- Closed-form evaluation of `integratingFactor α γ (fun s ↦ 1 / s ^ d) t₁ t` for `d ≠ 2` and
positive times `t₁ > 0` and `t > 0`. -/
theorem integratingFactor_polynomial (α γ : ℝ) {d t₁ t : ℝ}
    (hd : d ≠ 2) (ht₁ : 0 < t₁) (ht : 0 < t) :
    integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ d) t₁ t =
      (t / t₁) ^ (d / 2) *
        Real.exp (((α - γ) / (1 - d / 2)) * (t ^ (1 - d / 2) - t₁ ^ (1 - d / 2))) := by
  set q := 1 - d / 2
  have hq : q ≠ 0 := by simp only [q]; intro h; apply hd; linarith
  have huIcc_pos : ∀ s ∈ uIcc t₁ t, 0 < s := fun s hs ↦
    (lt_min ht₁ ht).trans_le hs.1
  let F : ℝ → ℝ := fun s ↦ (d / 2) * Real.log s + ((α - γ) / q) * s ^ q
  let f : ℝ → ℝ := fun s ↦ (α - γ) / s ^ (d / 2) + d / (2 * s)
  have hderiv : ∀ s ∈ uIcc t₁ t, HasDerivAt F (f s) s := by
    intro s hs
    have hs_pos : 0 < s := huIcc_pos s hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ (d / 2) * Real.log r) (d / (2 * s)) s := by
      convert (Real.hasDerivAt_log hs_pos.ne').const_mul (d / 2) using 1
      field_simp
    have hd2 : HasDerivAt (fun r : ℝ ↦ ((α - γ) / q) * r ^ q) ((α - γ) / s ^ (d / 2)) s := by
      convert (Real.hasDerivAt_rpow_const (p := q) (Or.inl hs_pos.ne')).const_mul
        ((α - γ) / q) using 1
      have hqm1 : q - 1 = -(d / 2) := by simp only [q]; ring
      rw [hqm1, Real.rpow_neg hs_pos.le]
      field_simp [hq]
    simpa only [F, f, add_comm (d / (2 * s))] using hd1.fun_add hd2
  have hcont_f : ContinuousOn f (uIcc t₁ t) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.div
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (huIcc_pos s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (huIcc_pos s hs) _).ne'
    · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun s hs ↦ mul_ne_zero two_ne_zero (huIcc_pos s hs).ne'
  have hint_congr : (∫ s in t₁..t, dampingRate α γ (fun r : ℝ ↦ 1 / r ^ d) s) =
      ∫ s in t₁..t, f s :=
    intervalIntegral.integral_congr fun s hs ↦ dampingRate_polynomial α γ d (huIcc_pos s hs)
  have hint_eq : (∫ s in t₁..t, f s) = F t - F t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f.intervalIntegrable
  rw [integratingFactor_apply, hint_congr, hint_eq]
  have hF_sub : F t - F t₁ =
      Real.log (t / t₁) * (d / 2) + ((α - γ) / q) * (t ^ q - t₁ ^ q) := by
    simp only [F]
    rw [Real.log_div ht.ne' ht₁.ne']
    ring
  rw [hF_sub, Real.exp_add, ← Real.rpow_def_of_pos (div_pos ht ht₁)]

/-- Closed-form evaluation of `forcingTerm β γ a c (fun s ↦ 1 / s ^ d) (fun s ↦ s ^ l) t` at
`t > 0` for polynomial schedules `s ↦ 1 / s ^ d` and `s ↦ s ^ l`. -/
theorem forcingTerm_polynomial (β γ a c d l : ℝ) {t : ℝ} (ht : 0 < t) :
    forcingTerm β γ a c (fun s : ℝ ↦ 1 / s ^ d) (fun s : ℝ ↦ s ^ l) t =
      l / t ^ (2 * d - l + 1) + d / t ^ (d + 1) -
        γ * β * d / (2 * t ^ (d + 1 + d / 2)) +
        γ * (2 * a + c * γ) * (2 * l + d) ^ 2 / t ^ (d / 2 + 2) := by
  have hd_lam : deriv (fun s : ℝ ↦ s ^ l) t = l * t ^ (l - 1) :=
    (Real.hasDerivAt_rpow_const (p := l) (Or.inl ht.ne')).deriv
  have hd_eps : deriv (fun s : ℝ ↦ 1 / s ^ d) t = -d * t ^ (-d - 1) :=
    (hasDerivAt_one_div_rpow_all d ht).deriv
  rw [forcingTerm_apply, hd_lam, hd_eps, sqrt_one_div_rpow ht]
  have h1 : l * t ^ (l - 1) * (1 / t ^ d) ^ 2 = l / t ^ (2 * d - l + 1) := by
    rw [one_div_rpow_eq_rpow_neg ht.le d, ← Real.rpow_natCast (t ^ (-d)) 2, ← Real.rpow_mul ht.le,
      mul_assoc, ← Real.rpow_add ht,
      show l - 1 + -d * (2 : ℕ) = -(2 * d - l + 1) by push_cast; ring,
      Real.rpow_neg ht.le, div_eq_mul_inv]
  have h2 : -(-d * t ^ (-d - 1)) = d / t ^ (d + 1) := by
    rw [show -d - 1 = -(d + 1) by ring, Real.rpow_neg ht.le]
    ring
  have h3 : γ * β * (-d * t ^ (-d - 1)) * (1 / t ^ (d / 2)) / 2 =
      -(γ * β * d / (2 * t ^ (d + 1 + d / 2))) := by
    have hp : t ^ (-d - 1) * (1 / t ^ (d / 2)) = 1 / t ^ (d + 1 + d / 2) := by
      rw [one_div_rpow_eq_rpow_neg ht.le (d / 2), ← Real.rpow_add ht,
        show -d - 1 + -(d / 2) = -(d + 1 + d / 2) by ring, Real.rpow_neg ht.le, one_div]
    calc γ * β * (-d * t ^ (-d - 1)) * (1 / t ^ (d / 2)) / 2
        = -(γ * β * d * (t ^ (-d - 1) * (1 / t ^ (d / 2))) / 2) := by ring
      _ = -(γ * β * d / (2 * t ^ (d + 1 + d / 2))) := by rw [hp]; ring
  have h4_inner : 2 * (l * t ^ (l - 1)) / t ^ l - -d * t ^ (-d - 1) / (1 / t ^ d) =
      (2 * l + d) / t := by
    have hl_div : t ^ (l - 1) / t ^ l = 1 / t := by
      rw [← Real.rpow_sub ht, show l - 1 - l = -1 by ring, Real.rpow_neg_one, one_div]
    have hd_div : t ^ (-d - 1) / (1 / t ^ d) = 1 / t := by
      rw [one_div_rpow_eq_rpow_neg ht.le d, ← Real.rpow_sub ht,
        show -d - 1 - -d = -1 by ring, Real.rpow_neg_one, one_div]
    calc 2 * (l * t ^ (l - 1)) / t ^ l - -d * t ^ (-d - 1) / (1 / t ^ d)
        = 2 * l * (t ^ (l - 1) / t ^ l) + d * (t ^ (-d - 1) / (1 / t ^ d)) := by ring
      _ = 2 * l * (1 / t) + d * (1 / t) := by rw [hl_div, hd_div]
      _ = (2 * l + d) / t := by ring
  have h4 : γ * (2 * a + c * γ) * (1 / t ^ (d / 2)) *
      (2 * (l * t ^ (l - 1)) / t ^ l - -d * t ^ (-d - 1) / (1 / t ^ d)) ^ 2 =
      γ * (2 * a + c * γ) * (2 * l + d) ^ 2 / t ^ (d / 2 + 2) := by
    rw [h4_inner]
    have hpow2 : t ^ (d / 2 + 2) = t ^ (d / 2) * t ^ 2 := by
      rw [Real.rpow_add ht, Real.rpow_ofNat]
    rw [hpow2]
    field_simp
  rw [h1, sub_eq_add_neg, h2, h3, h4]
  ring

end PolynomialClosedForms

/-! ### 2. Subsections 6.3–6.4 (`L1028–1060`): Sublinear Exponential Antiderivative & Decay -/

section PolynomialEnergyRate

/-- Pointwise derivative of `s ↦ exp(((α - γ) / (1 - d / 2)) s ^ (1 - d / 2)) / (δ s)` at `t > 0`
when `d ≠ 2` and `δ ≠ 0`. -/
theorem hasDerivAt_exp_sublinear_div_mul (α γ : ℝ) {d δ t : ℝ}
    (hd : d ≠ 2) (hδ : δ ≠ 0) (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ Real.exp (((α - γ) / (1 - d / 2)) * s ^ (1 - d / 2)) / (δ * s))
      ((-1 / (δ * t ^ 2) + (α - γ) / (δ * t ^ (d / 2 + 1))) *
        Real.exp (((α - γ) / (1 - d / 2)) * t ^ (1 - d / 2))) t := by
  set q := 1 - d / 2
  have hq : q ≠ 0 := by simp only [q]; intro h; apply hd; linarith
  have hd_inner : HasDerivAt (fun s : ℝ ↦ ((α - γ) / q) * s ^ q)
      ((α - γ) / t ^ (d / 2)) t := by
    convert (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne')).const_mul
      ((α - γ) / q) using 1
    have hqm1 : q - 1 = -(d / 2) := by simp only [q]; ring
    rw [hqm1, Real.rpow_neg ht.le]
    field_simp [hq]
  have hd_num := hd_inner.exp
  have hd_den : HasDerivAt (fun s : ℝ ↦ δ * s) δ t := by
    simpa using (hasDerivAt_id t).const_mul δ
  have hquot := hd_num.div hd_den (mul_ne_zero hδ ht.ne')
  convert hquot using 1
  have hpow : t ^ (d / 2 + 1) = t ^ (d / 2) * t := by rw [Real.rpow_add ht, Real.rpow_one]
  have htd_ne : t ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  rw [hpow]
  field_simp
  ring

private lemma tendsto_mul_div_exp_sublinear_nhds_zero {κ q : ℝ} (hκ : 0 < κ) (hq : 0 < q)
    (M : ℝ) :
    Tendsto (fun t : ℝ ↦ M * t / Real.exp (κ * t ^ q)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun u : ℝ ↦ u ^ (1 / q) * Real.exp (-κ * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / q) κ hκ
  have hcomp : Tendsto (fun t : ℝ ↦ (t ^ q) ^ (1 / q) * Real.exp (-κ * t ^ q)) atTop (𝓝 0) :=
    hbase.comp (tendsto_rpow_atTop hq)
  have hmul : Tendsto (fun t : ℝ ↦ M * ((t ^ q) ^ (1 / q) * Real.exp (-κ * t ^ q)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hcomp
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← Real.rpow_mul ht.le, mul_one_div_cancel hq.ne', Real.rpow_one, neg_mul, Real.exp_neg]
  ring

private lemma eventually_scaled_forcing_le_sublinear_deriv
    {α β γ a c d l : ℝ} (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_hi : γ < α)
    (hd_pos : 0 < d) (hd_lt_two : d < 2) (hld : l < d) :
    let δ := (α - γ) / (2 * d)
    0 < δ ∧
      ∀ᶠ s : ℝ in atTop,
        s ^ (d / 2) * forcingTerm β γ a c (fun r : ℝ ↦ 1 / r ^ d) (fun r : ℝ ↦ r ^ l) s ≤
          -1 / (δ * s ^ 2) + (α - γ) / (δ * s ^ (d / 2 + 1)) := by
  intro δ
  have hδ_pos : 0 < δ := div_pos (sub_pos.2 hγ_hi) (by positivity)
  refine ⟨hδ_pos, ?_⟩
  set C₁ := γ * (2 * a + c * γ) * (2 * l + d) ^ 2
  have hlim1 : Tendsto (fun s : ℝ ↦ l * s ^ (l - d)) atTop (𝓝 0) := by
    simpa only [mul_zero, show -(d - l) = l - d by ring] using
      (tendsto_const_nhds (x := l)).mul (tendsto_rpow_neg_atTop (sub_pos.2 hld))
  have hlim2 : Tendsto (fun s : ℝ ↦ (C₁ + 1 / δ) * s ^ (d / 2 - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, show -(1 - d / 2) = d / 2 - 1 by ring] using
      (tendsto_const_nhds (x := C₁ + 1 / δ)).mul
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - d / 2))
  have hsum_lim : Tendsto (fun s : ℝ ↦ l * s ^ (l - d) + (C₁ + 1 / δ) * s ^ (d / 2 - 1))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsum_lim.eventually (gt_mem_nhds hd_pos)]
    with s hs hsmall
  rw [forcingTerm_polynomial β γ a c d l hs]
  have hs_d21_pos : 0 < s ^ (d / 2 + 1) := Real.rpow_pos_of_pos hs _
  have h1 : s ^ (d / 2) * (l / s ^ (2 * d - l + 1)) =
      (l * s ^ (l - d)) / s ^ (d / 2 + 1) := by
    have hsplit : s ^ (2 * d - l + 1) = s ^ (d / 2) * s ^ (d / 2 + 1) * s ^ (d - l) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    have hneg : s ^ (l - d) = 1 / s ^ (d - l) := by
      rw [show l - d = -(d - l) by ring, Real.rpow_neg hs.le, one_div]
    rw [hsplit, hneg]
    have hsd2 : s ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hsdl : s ^ (d - l) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp
  have h2 : s ^ (d / 2) * (d / s ^ (d + 1)) = d / s ^ (d / 2 + 1) := by
    have hsplit : s ^ (d + 1) = s ^ (d / 2) * s ^ (d / 2 + 1) := by
      rw [← Real.rpow_add hs]
      congr 1; ring
    have hsd2 : s ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    rw [hsplit]
    field_simp
  have h3_nonneg : 0 ≤ s ^ (d / 2) * (γ * β * d / (2 * s ^ (d + 1 + d / 2))) := by positivity
  have h4 : s ^ (d / 2) * (C₁ / s ^ (d / 2 + 2)) =
      (C₁ * s ^ (d / 2 - 1)) / s ^ (d / 2 + 1) := by
    have hsplit : s ^ (d / 2 + 2) = s ^ (d / 2) * s ^ (d / 2 + 1) * s ^ (1 - d / 2) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    have hneg : s ^ (d / 2 - 1) = 1 / s ^ (1 - d / 2) := by
      rw [show d / 2 - 1 = -(1 - d / 2) by ring, Real.rpow_neg hs.le, one_div]
    have hsd2 : s ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hs1d : s ^ (1 - d / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    rw [hsplit, hneg]
    field_simp
  have h5 : -1 / (δ * s ^ 2) + (α - γ) / (δ * s ^ (d / 2 + 1)) =
      (2 * d - (1 / δ) * s ^ (d / 2 - 1)) / s ^ (d / 2 + 1) := by
    have hαδ : (α - γ) / δ = 2 * d := by
      simp only [δ]
      have hne : α - γ ≠ 0 := (sub_pos.2 hγ_hi).ne'
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp
    have hs2 : 1 / s ^ 2 = s ^ (d / 2 - 1) / s ^ (d / 2 + 1) := by
      rw [← Real.rpow_sub hs, show d / 2 - 1 - (d / 2 + 1) = -((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hs.le, Real.rpow_natCast, one_div]
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hs_ne : s ≠ 0 := hs.ne'
    have hsd_ne : s ^ (d / 2 + 1) ≠ 0 := hs_d21_pos.ne'
    calc -1 / (δ * s ^ 2) + (α - γ) / (δ * s ^ (d / 2 + 1))
        = -((1 / δ) * (1 / s ^ 2)) + ((α - γ) / δ) / s ^ (d / 2 + 1) := by field_simp
      _ = -((1 / δ) * (s ^ (d / 2 - 1) / s ^ (d / 2 + 1))) + (2 * d) / s ^ (d / 2 + 1) := by
          rw [hs2, hαδ]
      _ = (2 * d - (1 / δ) * s ^ (d / 2 - 1)) / s ^ (d / 2 + 1) := by ring
  have hlhs_le :
      s ^ (d / 2) * (l / s ^ (2 * d - l + 1) + d / s ^ (d + 1) -
        γ * β * d / (2 * s ^ (d + 1 + d / 2)) + C₁ / s ^ (d / 2 + 2)) ≤
      (d + l * s ^ (l - d) + C₁ * s ^ (d / 2 - 1)) / s ^ (d / 2 + 1) := by
    have hexp :
        s ^ (d / 2) * (l / s ^ (2 * d - l + 1) + d / s ^ (d + 1) -
          γ * β * d / (2 * s ^ (d + 1 + d / 2)) + C₁ / s ^ (d / 2 + 2)) =
        s ^ (d / 2) * (l / s ^ (2 * d - l + 1)) + s ^ (d / 2) * (d / s ^ (d + 1)) -
          s ^ (d / 2) * (γ * β * d / (2 * s ^ (d + 1 + d / 2))) +
          s ^ (d / 2) * (C₁ / s ^ (d / 2 + 2)) := by ring
    rw [hexp, h1, h2, h4]
    have hcomb : (l * s ^ (l - d)) / s ^ (d / 2 + 1) + d / s ^ (d / 2 + 1) +
        (C₁ * s ^ (d / 2 - 1)) / s ^ (d / 2 + 1) =
        (d + l * s ^ (l - d) + C₁ * s ^ (d / 2 - 1)) / s ^ (d / 2 + 1) := by ring
    linarith
  rw [h5]
  exact hlhs_le.trans (div_le_div_of_nonneg_right (by linarith) hs_d21_pos.le)

section HilbertPolynomialRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Polynomial `O(t ^ -(d / 2 + 1))` decay of `lyapunovEnergy` along any strong global solution
under schedules `s ↦ 1 / s ^ d` and `s ↦ s ^ l` when `0 < t₀`, `0 < α`, `0 < β`, `0 ≤ l < d`, and
either `1 < d < 2` or `d = 1 ∧ β < 1`. -/
theorem polynomial_lyapunovEnergy_rate {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β l d t₀ : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (hβ : 0 < β)
    (hl : 0 ≤ l) (hld : l < d) (hdβ : (1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1))
    {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β (fun t ↦ 1 / t ^ d) (fun t ↦ t ^ l) t₀ x₀ x₁ x) :
    ∃ γ C₃ t₂ : ℝ, α / 2 ≤ γ ∧ γ < α ∧ 0 < C₃ ∧ t₀ ≤ t₂ ∧
      ∀ t ≥ t₂,
        lyapunovEnergy Φ β γ (fun s ↦ 1 / s ^ d) (fun s ↦ s ^ l) t₀ x t ≤
            (C₃ / 2) / t ^ (d / 2 + 1) ∧
          lyapunovEnergy Φ β γ (fun s ↦ 1 / s ^ d) (fun s ↦ s ^ l) t₀ x t ≤
            C₃ / t ^ (d / 2 + 1) := by
  have hd_ge_one : 1 ≤ d := by rcases hdβ with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hd_lt_two : d < 2 := by rcases hdβ with ⟨_, h2⟩ | ⟨rfl, _⟩ <;> linarith
  have hd_pos : 0 < d := zero_lt_one.trans_le hd_ge_one
  set eps : ℝ → ℝ := fun s ↦ 1 / s ^ d
  set lam : ℝ → ℝ := fun s ↦ s ^ l
  obtain ⟨_, γ, a, c, hγ_lo, hγ_hi, ha, hc, hev_conds⟩ :=
    polynomial_lyapunov_conditions_of_valid hα hβ hl hld hdβ
  have hγ_pos : 0 < γ := (half_pos hα).trans_le hγ_lo
  have hlam_pos : ∀ t ≥ t₀, 0 < lam t := fun t ht ↦
    Real.rpow_pos_of_pos (ht₀.trans_le ht) l
  have heps_pos : ∀ t ≥ t₀, 0 < eps t := fun t ht ↦
    one_div_pos.2 (Real.rpow_pos_of_pos (ht₀.trans_le ht) d)
  have hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀) := (contDiffOn_rpow_Ici hl ht₀).1
  have heps_c1_lim := contDiffOn_inv_rpow_Ici hd_pos ht₀
  have hdlam : ∀ t > t₀, 0 ≤ deriv lam t := fun t ht ↦
    (hasDerivAt_rpow_lam hl (ht₀.trans ht)).2.2
  have hdeps : ∀ t > t₀, deriv eps t ≤ 0 := fun t ht ↦
    (hasDerivAt_inv_rpow_eps hd_pos (ht₀.trans ht)).2.2.le
  obtain ⟨t₁, ht₁_gt, hlyap⟩ := lyapunov_energy_and_gradient_estimates hΦ hconv hlsc hmin
    hα hβ hγ_lo hγ_hi ha hc hlam_pos heps_pos hlam_c1 heps_c1_lim.1 hdlam hdeps heps_c1_lim.2 hx
    (hev_conds.mono fun _ h ↦ h.1)
    (hev_conds.mono fun _ h ↦ h.2.1)
    (hev_conds.mono fun _ h ↦ h.2.2.1)
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
  obtain ⟨hδ_pos, hev_dom⟩ := eventually_scaled_forcing_le_sublinear_deriv
    (a := a) (c := c) hβ hγ_pos hγ_hi hd_pos hd_lt_two hld
  set δ := (α - γ) / (2 * d)
  obtain ⟨t_dom, ht_dom⟩ := eventually_atTop.1 hev_dom
  set t₂' := max t₁ t_dom
  have ht₁_le_t₂' : t₁ ≤ t₂' := le_max_left _ _
  have ht₂'_pos : 0 < t₂' := ht₁_pos.trans_le ht₁_le_t₂'
  set q := 1 - d / 2
  have hq_pos : 0 < q := by simp only [q]; linarith
  set κ := (α - γ) / q
  have hκ_pos : 0 < κ := div_pos (sub_pos.2 hγ_hi) hq_pos
  let expSub : ℝ → ℝ := fun s ↦ Real.exp (κ * s ^ q)
  set C₀ := (t₁ ^ (d / 2) * expSub t₁)⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.2 (mul_pos (Real.rpow_pos_of_pos ht₁_pos _) (Real.exp_pos _))
  have hΓ_eq : ∀ s > 0, integratingFactor α γ eps t₁ s = C₀ * s ^ (d / 2) * expSub s := by
    intro s hs
    rw [integratingFactor_polynomial α γ hd_lt_two.ne ht₁_pos hs, Real.div_rpow hs.le ht₁_pos.le]
    simp only [C₀, expSub, κ, q]
    rw [mul_sub, Real.exp_sub]
    field_simp
  set I₁ := ∫ s in t₁..t₂', integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s
  set E₁ := integratingFactor α γ eps t₁ t₁ * lyapunovEnergy Φ β γ eps lam t₀ x t₁
  set K := max ((‖minNormMinimizer Φ‖ ^ 2 / 2) * I₁ + E₁) 0
  have htail_lim : Tendsto (fun t : ℝ ↦ (K / C₀) * t / expSub t) atTop (𝓝 0) :=
    tendsto_mul_div_exp_sublinear_nhds_zero hκ_pos hq_pos (K / C₀)
  obtain ⟨t_exp, ht_exp⟩ := eventually_atTop.1 (htail_lim.eventually (gt_mem_nhds zero_lt_one))
  set t₂ := max t₂' t_exp
  have ht₀_le_t₂ : t₀ ≤ t₂ := (ht₁_gt.le.trans ht₁_le_t₂').trans (le_max_left _ _)
  set C₃ := 2 * (1 + ‖minNormMinimizer Φ‖ ^ 2 / (2 * δ))
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨γ, C₃, t₂, hγ_lo, hγ_hi, hC₃_pos, ht₀_le_t₂, fun t ht ↦ ?_⟩
  have ht_ge_t₂' : t₂' ≤ t := (le_max_left _ _).trans ht
  have ht_ge_t₁ : t₁ ≤ t := ht₁_le_t₂'.trans ht_ge_t₂'
  have ht_pos : 0 < t := ht₁_pos.trans_le ht_ge_t₁
  obtain ⟨_, _, _, hint_Γg_t, _, hE_bound⟩ := hlyap t ht_ge_t₁
  have hint_Γg_t₂' := (hlyap t₂' ht₁_le_t₂').2.2.2.1
  let maj : ℝ → ℝ := fun s ↦
    C₀ * ((-1 / (δ * s ^ 2) + (α - γ) / (δ * s ^ (d / 2 + 1))) * expSub s)
  let prim : ℝ → ℝ := fun s ↦ C₀ * (expSub s / (δ * s))
  have huIcc_pos : ∀ s ∈ uIcc t₂' t, 0 < s := by
    rw [uIcc_of_le ht_ge_t₂']
    exact fun s hs ↦ ht₂'_pos.trans_le hs.1
  have hprim_deriv : ∀ s ∈ uIcc t₂' t, HasDerivAt prim (maj s) s := by
    intro s hs
    exact (hasDerivAt_exp_sublinear_div_mul α γ hd_lt_two.ne hδ_pos.ne'
      (huIcc_pos s hs)).const_mul C₀
  have hmaj_cont : ContinuousOn maj (uIcc t₂' t) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
          fun s hs ↦ mul_ne_zero hδ_pos.ne' (pow_ne_zero 2 (huIcc_pos s hs).ne')
      · exact continuousOn_const.div
          (continuousOn_const.mul
            (continuousOn_id.rpow_const fun s hs ↦ Or.inl (huIcc_pos s hs).ne'))
          fun s hs ↦ mul_ne_zero hδ_pos.ne' (Real.rpow_pos_of_pos (huIcc_pos s hs) _).ne'
    · exact Real.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
        continuousOn_id.rpow_const fun s hs ↦ Or.inl (huIcc_pos s hs).ne'
  have hint_Γg_sub : IntervalIntegrable
      (fun s ↦ integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) volume t₂' t :=
    hint_Γg_t.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le ht_ge_t₁]; exact ⟨ht₁_le_t₂', ht_ge_t₂'⟩)
      (by rw [uIcc_of_le ht_ge_t₁]; exact ⟨ht_ge_t₁, le_rfl⟩))
  have hint_maj : IntervalIntegrable maj volume t₂' t := hmaj_cont.intervalIntegrable
  have hmono_int :
      (∫ s in t₂'..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) ≤
        prim t - prim t₂' := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hprim_deriv hint_maj]
    refine intervalIntegral.integral_mono_on ht_ge_t₂' hint_Γg_sub hint_maj fun s hs ↦ ?_
    have hs_pos : 0 < s := ht₂'_pos.trans_le hs.1
    have hs_dom := ht_dom s ((le_max_right t₁ t_dom).trans hs.1)
    rw [hΓ_eq s hs_pos, show C₀ * s ^ (d / 2) * expSub s * forcingTerm β γ a c eps lam s =
      C₀ * ((s ^ (d / 2) * forcingTerm β γ a c eps lam s) * expSub s) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs_dom (Real.exp_pos _).le) hC₀_pos.le
  have hprim_t₂'_pos : 0 < prim t₂' := by
    simp only [prim]
    exact mul_pos hC₀_pos (div_pos (Real.exp_pos _) (mul_pos hδ_pos ht₂'_pos))
  have hint_split :
      (∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) ≤
        I₁ + prim t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_Γg_t₂' hint_Γg_sub]
    linarith
  have hΓt_pos : 0 < integratingFactor α γ eps t₁ t := integratingFactor_pos α γ eps t₁ t
  have hprim_div_Γ : prim t / integratingFactor α γ eps t₁ t = 1 / (δ * t ^ (d / 2 + 1)) := by
    rw [hΓ_eq t ht_pos]
    simp only [prim]
    have hpow : t ^ (d / 2 + 1) = t ^ (d / 2) * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
    have hexp_ne : expSub t ≠ 0 := (Real.exp_pos _).ne'
    have hC₀_ne : C₀ ≠ 0 := hC₀_pos.ne'
    have htd_ne : t ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    rw [hpow]
    field_simp
  have hK_div_Γ : K / integratingFactor α γ eps t₁ t ≤ 1 / t ^ (d / 2 + 1) := by
    have ht_lt_one := ht_exp t ((le_max_right t₂' t_exp).trans ht)
    rw [hΓ_eq t ht_pos]
    have hpow : t ^ (d / 2 + 1) = t ^ (d / 2) * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
    have hident : (K / (C₀ * t ^ (d / 2) * expSub t)) * t ^ (d / 2 + 1) =
        (K / C₀) * t / expSub t := by
      have htd_ne : t ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      rw [hpow]
      field_simp
    have hpos_pow : 0 < t ^ (d / 2 + 1) := Real.rpow_pos_of_pos ht_pos _
    rw [le_div_iff₀ hpos_pow, hident]
    exact ht_lt_one.le
  have hhalf_bound : lyapunovEnergy Φ β γ eps lam t₀ x t ≤ (C₃ / 2) / t ^ (d / 2 + 1) := by
    have hstep1 :
        (‖minNormMinimizer Φ‖ ^ 2 / (2 * integratingFactor α γ eps t₁ t)) *
            (∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) +
          E₁ / integratingFactor α γ eps t₁ t ≤
        K / integratingFactor α γ eps t₁ t +
          (‖minNormMinimizer Φ‖ ^ 2 / 2) * (prim t / integratingFactor α γ eps t₁ t) := by
      have hm := mul_le_mul_of_nonneg_left hint_split
        (show 0 ≤ ‖minNormMinimizer Φ‖ ^ 2 / (2 * integratingFactor α γ eps t₁ t) by positivity)
      have hK_ge : (‖minNormMinimizer Φ‖ ^ 2 / 2) * I₁ + E₁ ≤ K := le_max_left _ _
      have hK_div := div_le_div_of_nonneg_right hK_ge hΓt_pos.le
      have hrewrite :
          (‖minNormMinimizer Φ‖ ^ 2 / (2 * integratingFactor α γ eps t₁ t)) * (I₁ + prim t) +
            E₁ / integratingFactor α γ eps t₁ t =
          ((‖minNormMinimizer Φ‖ ^ 2 / 2) * I₁ + E₁) / integratingFactor α γ eps t₁ t +
            (‖minNormMinimizer Φ‖ ^ 2 / 2) * (prim t / integratingFactor α γ eps t₁ t) := by
        have hΓ_ne : integratingFactor α γ eps t₁ t ≠ 0 := hΓt_pos.ne'
        field_simp
        ring
      linarith
    rw [hprim_div_Γ] at hstep1
    have hC₃_half : C₃ / 2 = 1 + ‖minNormMinimizer Φ‖ ^ 2 / (2 * δ) := by simp only [C₃]; ring
    have hrhs_eq :
        1 / t ^ (d / 2 + 1) +
          (‖minNormMinimizer Φ‖ ^ 2 / 2) * (1 / (δ * t ^ (d / 2 + 1))) =
        (C₃ / 2) / t ^ (d / 2 + 1) := by
      rw [hC₃_half]
      field_simp
    linarith [hE_bound]
  refine ⟨hhalf_bound, hhalf_bound.trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos ht_pos _).le

/-! ### 3. Subsection 6.5 (`L1061–1090`): Polynomial Objective, Proximal, and Trajectory Rates -/

/-- Strong trajectory convergence to `minNormMinimizer Φ` together with explicit polynomial
convergence rates for the Moreau envelope, proximal objective value, squared proximal
displacement, and squared distance to the Tikhonov minimizer along strong global solutions under
schedules `s ↦ 1 / s ^ d` and `s ↦ s ^ l` when `0 < t₀`, `0 < α`, `0 < β`, `0 ≤ l < d`, and
either `1 < d < 2` or `d = 1 ∧ β < 1`. -/
theorem polynomial_convergence_rates {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β l d t₀ : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (hβ : 0 < β)
    (hl : 0 ≤ l) (hld : l < d) (hdβ : (1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1))
    {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β (fun t ↦ 1 / t ^ d) (fun t ↦ t ^ l) t₀ x₀ x₁ x) :
    Tendsto x atTop (𝓝 (minNormMinimizer Φ)) ∧
      ∃ C₃ > 0, ∃ C₄ > 0, ∃ C₅ > 0, ∃ t₂ ≥ t₀, ∀ t ≥ t₂,
        moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
            C₃ / t ^ (d / 2 + 1) + ‖minNormMinimizer Φ‖ ^ 2 / (2 * t ^ d) ∧
          moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₄ / t ^ d ∧
          (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤
            C₃ / t ^ (d / 2 + 1) + ‖minNormMinimizer Φ‖ ^ 2 / (2 * t ^ d) ∧
          (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤ C₄ / t ^ d ∧
          ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤
            2 * C₃ * t ^ (l - d / 2 - 1) + t ^ (l - d) * ‖minNormMinimizer Φ‖ ^ 2 ∧
          ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤ C₅ / t ^ (d - l) ∧
          ‖x t - tikhonovMinimizer Φ (fun s ↦ 1 / s ^ d) (fun s ↦ s ^ l) t‖ ^ 2 ≤
            C₃ / t ^ (1 - d / 2) := by
  have hd_ge_one : 1 ≤ d := by rcases hdβ with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hd_lt_two : d < 2 := by rcases hdβ with ⟨_, h2⟩ | ⟨rfl, _⟩ <;> linarith
  have hd_pos : 0 < d := zero_lt_one.trans_le hd_ge_one
  set eps : ℝ → ℝ := fun s ↦ 1 / s ^ d
  set lam : ℝ → ℝ := fun s ↦ s ^ l
  obtain ⟨γ, C₃, t₂₀, _, _, hC₃_pos, ht₀_le_t₂₀, hE_rate⟩ :=
    polynomial_lyapunovEnergy_rate hΦ hconv hlsc hmin ht₀ hα hβ hl hld hdβ hx
  have hlam_pos : ∀ t ≥ t₀, 0 < lam t := fun t ht ↦
    Real.rpow_pos_of_pos (ht₀.trans_le ht) l
  have heps_pos : ∀ t ≥ t₀, 0 < eps t := fun t ht ↦
    one_div_pos.2 (Real.rpow_pos_of_pos (ht₀.trans_le ht) d)
  have hE_div_lim : Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / eps t)
      atTop (𝓝 0) := by
    have hmaj_lim : Tendsto (fun t : ℝ ↦ (C₃ / 2) * t ^ (-(1 - d / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := C₃ / 2)).mul
          (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - d / 2))
    refine squeeze_zero' ?_ ?_ hmaj_lim
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact div_nonneg
        (lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x (hlam_pos t ht) (heps_pos t ht))
        (heps_pos t ht).le
    · filter_upwards [eventually_ge_atTop t₂₀] with t ht
      have ht_pos : 0 < t := (ht₀.trans_le ht₀_le_t₂₀).trans_le ht
      have hdiv_le := div_le_div_of_nonneg_right (hE_rate t ht).1
        (heps_pos t (ht₀_le_t₂₀.trans ht)).le
      refine hdiv_le.trans_eq ?_
      dsimp only [eps]
      have hsplit : t ^ (d / 2 + 1) = t ^ d * t ^ (1 - d / 2) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have htd_ne : t ^ d ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      rw [hsplit, Real.rpow_neg ht_pos.le]
      field_simp
  have htend : Tendsto x atTop (𝓝 (minNormMinimizer Φ)) :=
    tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero hΦ hconv hlsc hmin
      hlam_pos heps_pos (contDiffOn_inv_rpow_Ici hd_pos ht₀).2
      (tendsto_rpow_mul_inv_rpow_nhds_zero_iff.2 hld) hE_div_lim
  set C₄ := C₃ + ‖minNormMinimizer Φ‖ ^ 2 / 2
  set C₅ := 2 * C₃ + ‖minNormMinimizer Φ‖ ^ 2
  set t₂ := max t₂₀ 1
  refine ⟨htend, C₃, hC₃_pos, C₄, by positivity, C₅, by positivity, t₂,
    ht₀_le_t₂₀.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_ge_t₂₀ : t₂₀ ≤ t := (le_max_left _ _).trans ht
  have ht_ge_one : 1 ≤ t := (le_max_right _ _).trans ht
  have ht_ge_t₀ : t₀ ≤ t := ht₀_le_t₂₀.trans ht_ge_t₂₀
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge_one
  obtain ⟨hE_half, hE_full⟩ := hE_rate t ht_ge_t₂₀
  obtain ⟨hb1, hb2, hb3, hb4⟩ := moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy
    hΦ hconv hlsc hmin β γ t₀ x (hlam_pos t ht_ge_t₀) (heps_pos t ht_ge_t₀)
  have heps_half : (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 =
      ‖minNormMinimizer Φ‖ ^ 2 / (2 * t ^ d) := by
    dsimp only [eps]; ring
  have h1_inter : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
      C₃ / t ^ (d / 2 + 1) + ‖minNormMinimizer Φ‖ ^ 2 / (2 * t ^ d) := by
    dsimp only [lam] at hb1; linarith
  have h2_inter : (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤
      C₃ / t ^ (d / 2 + 1) + ‖minNormMinimizer Φ‖ ^ 2 / (2 * t ^ d) := by
    dsimp only [lam] at hb2; linarith
  have hpow_dom : t ^ d ≤ t ^ (d / 2 + 1) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
  have hinv_dom : C₃ / t ^ (d / 2 + 1) ≤ C₃ / t ^ d :=
    div_le_div_of_nonneg_left hC₃_pos.le (Real.rpow_pos_of_pos ht_pos d) hpow_dom
  have hC₄_eq : C₃ / t ^ d + ‖minNormMinimizer Φ‖ ^ 2 / (2 * t ^ d) = C₄ / t ^ d := by
    simp only [C₄]; ring
  have h3_inter : ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤
      2 * C₃ * t ^ (l - d / 2 - 1) + t ^ (l - d) * ‖minNormMinimizer Φ‖ ^ 2 := by
    have hm1 : 2 * lam t * lyapunovEnergy Φ β γ eps lam t₀ x t ≤
        2 * C₃ * t ^ (l - d / 2 - 1) := by
      have hm := mul_le_mul_of_nonneg_left hE_full
        (mul_nonneg zero_le_two (hlam_pos t ht_ge_t₀).le)
      refine hm.trans_eq ?_
      dsimp only [lam]
      have hsub : t ^ (l - d / 2 - 1) = t ^ l / t ^ (d / 2 + 1) := by
        rw [← Real.rpow_sub ht_pos]; congr 1; ring
      rw [hsub]
      ring
    have hm2 : lam t * eps t * ‖minNormMinimizer Φ‖ ^ 2 =
        t ^ (l - d) * ‖minNormMinimizer Φ‖ ^ 2 := by
      dsimp only [lam, eps]
      rw [one_div_rpow_eq_rpow_neg ht_pos.le d, ← Real.rpow_add ht_pos, sub_eq_add_neg]
    dsimp only [lam] at hb3
    linarith
  have h3_cons : ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤ C₅ / t ^ (d - l) := by
    have hexp_le : t ^ (l - d / 2 - 1) ≤ t ^ (l - d) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
    have hld_eq : t ^ (l - d) = 1 / t ^ (d - l) := by
      rw [show l - d = -(d - l) by ring, Real.rpow_neg ht_pos.le, one_div]
    calc ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2
        ≤ 2 * C₃ * t ^ (l - d / 2 - 1) + t ^ (l - d) * ‖minNormMinimizer Φ‖ ^ 2 := h3_inter
      _ ≤ 2 * C₃ * t ^ (l - d) + t ^ (l - d) * ‖minNormMinimizer Φ‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * C₃)]
      _ = C₅ * t ^ (l - d) := by simp only [C₅]; ring
      _ = C₅ / t ^ (d - l) := by rw [hld_eq, mul_one_div]
  have h4_rate : ‖x t - tikhonovMinimizer Φ eps lam t‖ ^ 2 ≤ C₃ / t ^ (1 - d / 2) := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE_half zero_le_two) (heps_pos t ht_ge_t₀).le
    refine hb4.trans (hdiv.trans_eq ?_)
    dsimp only [eps]
    have hsplit : t ^ (d / 2 + 1) = t ^ d * t ^ (1 - d / 2) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have htd_ne : t ^ d ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    rw [hsplit]
    field_simp
  exact ⟨h1_inter, by linarith, h2_inter, by linarith, h3_inter, h3_cons, h4_rate⟩

/-- Accelerated `O(t ^ -(d / 2 + 1 - l))` decay of the squared proximal displacement along a
strong global solution under polynomial schedules when `minNormMinimizer Φ = 0`. -/
theorem polynomial_prox_rate_of_minNormMinimizer_eq_zero {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    (hzero : minNormMinimizer Φ = 0)
    {α β l d t₀ : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (hβ : 0 < β)
    (hl : 0 ≤ l) (hld : l < d) (hdβ : (1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1))
    {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β (fun t ↦ 1 / t ^ d) (fun t ↦ t ^ l) t₀ x₀ x₁ x) :
    ∃ C₅ > 0, ∃ t₂ ≥ t₀, ∀ t ≥ t₂,
      ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤ C₅ / t ^ (d / 2 + 1 - l) := by
  obtain ⟨_, C₃, hC₃_pos, _, _, _, _, t₂, ht₂_ge, hrates⟩ :=
    polynomial_convergence_rates hΦ hconv hlsc hmin ht₀ hα hβ hl hld hdβ hx
  refine ⟨2 * C₃, by positivity, t₂, ht₂_ge, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (ht₀.trans_le ht₂_ge).trans_le ht
  have hprox := (hrates t ht).2.2.2.2.1
  rw [hzero, norm_zero] at hprox
  refine hprox.trans_eq ?_
  rw [show l - d / 2 - 1 = -(d / 2 + 1 - l) by ring, Real.rpow_neg ht_pos.le]
  ring

end HilbertPolynomialRates

end PolynomialEnergyRate

/-! ### 4. Erratum 3 Counterexample (`L1085`): Proximal Rate When `minNormMinimizer Φ ≠ 0` -/

section ProximalRateCounterexample

private def shiftedAbsObj (z : ℝ) : EReal := ((|z - 1| : ℝ) : EReal)

private lemma shiftedAbsObj_props :
    IsProper shiftedAbsObj ∧
      Convex ℝ {p : ℝ × ℝ | shiftedAbsObj p.1 ≤ p.2} ∧
      LowerSemicontinuous shiftedAbsObj ∧
      {z : ℝ | IsMinOn shiftedAbsObj univ z} = {1} ∧
      minNormMinimizer shiftedAbsObj = 1 := by
  have hprop : IsProper shiftedAbsObj := isProper_coe (fun z : ℝ ↦ |z - 1|)
  have hconv : Convex ℝ {p : ℝ × ℝ | shiftedAbsObj p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [shiftedAbsObj, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    calc |a * p₁.1 + b * p₂.1 - 1|
        = |a * (p₁.1 - 1) + b * (p₂.1 - 1)| := congrArg abs (by linarith)
      _ ≤ a * |p₁.1 - 1| + b * |p₂.1 - 1| := by
          simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            abs_add_le (a * (p₁.1 - 1)) (b * (p₂.1 - 1))
      _ ≤ a * p₁.2 + b * p₂.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
  have hlsc : LowerSemicontinuous shiftedAbsObj :=
    (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous fun z : ℝ ↦ |z - 1|)).lowerSemicontinuous
  have hmin_set : {z : ℝ | IsMinOn shiftedAbsObj univ z} = {1} := by
    ext z
    simp only [shiftedAbsObj, mem_ofPred_eq, mem_singleton_iff, isMinOn_univ_iff,
      EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using h 1)),
      fun hz y ↦ by subst hz; simp [abs_nonneg]⟩
  have hmin_ne : {z : ℝ | IsMinOn shiftedAbsObj univ z}.Nonempty :=
    hmin_set ▸ singleton_nonempty 1
  have hmin_norm : minNormMinimizer shiftedAbsObj = 1 := by
    have hmem : minNormMinimizer shiftedAbsObj ∈ {z : ℝ | IsMinOn shiftedAbsObj univ z} :=
      isMinOn_minNormMinimizer hconv hlsc hmin_ne
    rwa [hmin_set, mem_singleton_iff] at hmem
  exact ⟨hprop, hconv, hlsc, hmin_set, hmin_norm⟩

private lemma proximalMap_shiftedAbsObj_eq_one {τ : ℝ≥0} (hτ : 0 < τ) {y : ℝ}
    (hy : |y - 1| ≤ (τ : ℝ)) :
    proximalMap shiftedAbsObj τ y = 1 := by
  obtain ⟨hprop, hconv, hlsc, -, -⟩ := shiftedAbsObj_props
  set p := proximalMap shiftedAbsObj τ y
  have heq := moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ y
  have hle := moreauEnvelope_le_toReal_add_div hprop hconv hlsc hτ y
    (z := (1 : ℝ)) (EReal.coe_ne_top _)
  rw [heq] at hle
  change (shiftedAbsObj p).toReal + ‖y - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
    (shiftedAbsObj 1).toReal + ‖y - 1‖ ^ 2 / (2 * (τ : ℝ)) at hle
  simp only [shiftedAbsObj, EReal.toReal_coe, sub_self, abs_zero, zero_add,
    Real.norm_eq_abs, sq_abs] at hle
  have hmul : 2 * (τ : ℝ) * |p - 1| + (y - p) ^ 2 ≤ (y - 1) ^ 2 := by
    have hdiv : (2 * (τ : ℝ) * |p - 1| + (y - p) ^ 2) / (2 * (τ : ℝ)) ≤
        (y - 1) ^ 2 / (2 * (τ : ℝ)) := by
      rwa [show (2 * (τ : ℝ) * |p - 1| + (y - p) ^ 2) / (2 * (τ : ℝ)) =
        |p - 1| + (y - p) ^ 2 / (2 * (τ : ℝ)) by field_simp]
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (τ : ℝ))).1 hdiv
  have hprod : (y - 1) * (p - 1) ≤ (τ : ℝ) * |p - 1| :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- Scalar counterexample with `Φ(z) = |z - 1|`, `t₀ = 1`, `α = 2`, `β = 1`, `d = 6 / 5`,
`l = 23 / 20`, and initial data `(x₀, x₁) = (1, 0)` showing that when
`minNormMinimizer Φ = 1 ≠ 0`, no strong global solution satisfies a bound of order
`O(t ^ -(d / 2 + 1 - l))` on `‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2`. -/
theorem counterexample_section6_prox_rate :
    let Φ : ℝ → EReal := fun z ↦ ((|z - 1| : ℝ) : EReal)
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ ((6 : ℝ) / 5)
    let lam : ℝ → ℝ := fun t ↦ t ^ ((23 : ℝ) / 20)
    IsProper Φ ∧
      Convex ℝ {p : ℝ × ℝ | Φ p.1 ≤ p.2} ∧
      LowerSemicontinuous Φ ∧
      minNormMinimizer Φ = 1 ∧
      (∃ x : ℝ → ℝ, IsStrongGlobalSolution Φ 2 1 eps lam 1 1 0 x) ∧
      ∀ x : ℝ → ℝ,
        IsStrongGlobalSolution Φ 2 1 eps lam 1 1 0 x →
        ∀ C₅ : ℝ, ∀ t₂ ≥ (1 : ℝ),
          ¬ ∀ t ≥ t₂,
            ‖proximalMap Φ (t ^ ((23 : ℝ) / 20)).toNNReal (x t) - x t‖ ^ 2 ≤
              C₅ / t ^ (((6 : ℝ) / 5) / 2 + 1 - 23 / 20) := by
  change IsProper shiftedAbsObj ∧ Convex ℝ {p : ℝ × ℝ | shiftedAbsObj p.1 ≤ p.2} ∧
    LowerSemicontinuous shiftedAbsObj ∧ minNormMinimizer shiftedAbsObj = 1 ∧ _
  obtain ⟨hprop, hconv, hlsc, hmin_set, hmin_norm⟩ := shiftedAbsObj_props
  have hmin_ne : {z : ℝ | IsMinOn shiftedAbsObj univ z}.Nonempty :=
    hmin_set ▸ singleton_nonempty 1
  set d : ℝ := 6 / 5
  set l : ℝ := 23 / 20
  set eps : ℝ → ℝ := fun t ↦ 1 / t ^ d
  set lam : ℝ → ℝ := fun t ↦ t ^ l
  have hl_nn : 0 ≤ l := by simp only [l]; norm_num
  have hld : l < d := by simp only [l, d]; norm_num
  have hd_pos : 0 < d := by simp only [d]; norm_num
  have hdβ : (1 < d ∧ d < 2) ∨ (d = 1 ∧ (1 : ℝ) < 1) :=
    Or.inl ⟨by simp only [d]; norm_num, by simp only [d]; norm_num⟩
  have hlam_c1 := contDiffOn_rpow_Ici hl_nn zero_lt_one
  have heps_c1 := contDiffOn_inv_rpow_Ici hd_pos zero_lt_one
  obtain ⟨x_wit, hx_wit, _⟩ := existsUnique_isStrongGlobalSolution hprop hconv hlsc
    zero_le_one (lam₀ := 1) zero_lt_one
    (fun t ht ↦ by simpa only [lam, Real.one_rpow] using hlam_c1.2 t ht)
    (fun t ht ↦ one_div_pos.2 (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) d))
    hlam_c1.1 heps_c1.1 1 0
  refine ⟨hprop, hconv, hlsc, hmin_norm, ⟨x_wit, hx_wit⟩, fun x hx C₅ t₂ ht₂ hfalse ↦ ?_⟩
  obtain ⟨htend, C₃, hC₃_pos, _, _, _, _, t₃, ht₃_ge, hrates⟩ :=
    polynomial_convergence_rates hprop hconv hlsc hmin_ne zero_lt_one zero_lt_two zero_lt_one
      hl_nn hld hdβ hx
  rw [hmin_norm] at htend
  have hev_near1 : ∀ᶠ t in atTop, |x t - 1| < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 htend).eventually (gt_mem_nhds zero_lt_one)
  have hev_err : ∀ᶠ t : ℝ in atTop,
      Real.sqrt C₃ * t ^ (-(3 : ℝ) / 20) < 1 / 4 := by
    have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt C₃ * t ^ (-(3 : ℝ) / 20)) atTop (𝓝 0) := by
      simpa only [mul_zero, show -((3 : ℝ) / 20) = -(3 : ℝ) / 20 by ring] using
        (tendsto_const_nhds (x := Real.sqrt C₃)).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 20))
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_rhs : ∀ᶠ t : ℝ in atTop,
      C₅ * t ^ (-(7 : ℝ) / 20) < 1 / 16 := by
    have hlim : Tendsto (fun t : ℝ ↦ C₅ * t ^ (-(7 : ℝ) / 20)) atTop (𝓝 0) := by
      simpa only [mul_zero, show -((7 : ℝ) / 20) = -(7 : ℝ) / 20 by ring] using
        (tendsto_const_nhds (x := C₅)).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 20))
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨t, ht⟩ :=
    ((eventually_ge_atTop (max t₂ t₃)).and (hev_near1.and (hev_err.and hev_rhs))) |>.exists
  rcases ht with ⟨ht_max, hx_near1, herr_small, hrhs_small⟩
  have ht_ge_t₂ : t₂ ≤ t := (le_max_left _ _).trans ht_max
  have ht_ge_t₃ : t₃ ≤ t := (le_max_right _ _).trans ht_max
  have ht_ge_one : 1 ≤ t := ht₂.trans ht_ge_t₂
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge_one
  have hl_pos : 0 < lam t := Real.rpow_pos_of_pos ht_pos l
  have he_pos : 0 < eps t := one_div_pos.2 (Real.rpow_pos_of_pos ht_pos d)
  have hlam_ge_one : 1 ≤ lam t := by
    simpa only [lam, Real.one_rpow] using Real.rpow_le_rpow zero_le_one ht_ge_one hl_nn
  have htik_eq : tikhonovMinimizer shiftedAbsObj eps lam t = 1 / (t ^ (-(1 : ℝ) / 20) + 1) := by
    rw [tikhonovMinimizer_def]
    have hsum_pos : 0 < (lam t).toNNReal + (eps t).toNNReal⁻¹ :=
      add_pos (Real.toNNReal_pos.2 hl_pos) (inv_pos.2 (Real.toNNReal_pos.2 he_pos))
    have h0_le : |(0 : ℝ) - 1| ≤ (((lam t).toNNReal + (eps t).toNNReal⁻¹ : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ hl_pos.le, NNReal.coe_inv,
        Real.coe_toNNReal _ he_pos.le]
      have h_abs : |(0 : ℝ) - 1| = 1 := by norm_num
      rw [h_abs]
      linarith [inv_nonneg.2 he_pos.le]
    rw [proximalMap_shiftedAbsObj_eq_one hsum_pos h0_le, smul_eq_mul, mul_one, one_div]
    congr 1
    dsimp only [lam, eps, l, d]
    rw [one_div_rpow_eq_rpow_neg ht_pos.le (6 / 5), ← Real.rpow_add ht_pos,
      show (23 : ℝ) / 20 + -(6 / 5) = -(1 : ℝ) / 20 by ring]
  have htik_gap : (1 / 2) * t ^ (-(1 : ℝ) / 20) ≤
      1 - tikhonovMinimizer shiftedAbsObj eps lam t := by
    rw [htik_eq]
    set u := t ^ (-(1 : ℝ) / 20)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
    have hu_le_one : u ≤ 1 := by
      simpa only [u, Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le ht_ge_one (by norm_num : -(1 : ℝ) / 20 ≤ 0)
    have hsub : 1 - 1 / (u + 1) = u / (u + 1) := by field_simp; ring
    rw [hsub, show (1 / 2 : ℝ) * u = u / 2 by ring]
    exact div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)
  have hx_tik_dist : |x t - tikhonovMinimizer shiftedAbsObj eps lam t| ≤
      (1 / 4) * t ^ (-(1 : ℝ) / 20) := by
    have hsq := (hrates t ht_ge_t₃).2.2.2.2.2.2
    have hsq_rpow : C₃ / t ^ (1 - d / 2) = (Real.sqrt C₃ * t ^ (-(1 : ℝ) / 5)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC₃_pos.le, ← Real.rpow_natCast (t ^ (-(1 : ℝ) / 5)) 2,
        ← Real.rpow_mul ht_pos.le,
        show (-(1 : ℝ) / 5) * (2 : ℕ) = -(1 - d / 2) by simp only [d]; push_cast; ring,
        Real.rpow_neg ht_pos.le, div_eq_mul_inv]
    rw [Real.norm_eq_abs, hsq_rpow] at hsq
    have hle_sqrt : |x t - tikhonovMinimizer shiftedAbsObj eps lam t| ≤
        Real.sqrt C₃ * t ^ (-(1 : ℝ) / 5) := by
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, abs_abs,
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht_pos.le _))] at hs
    refine hle_sqrt.trans ?_
    have hsplit : Real.sqrt C₃ * t ^ (-(1 : ℝ) / 5) =
        (Real.sqrt C₃ * t ^ (-(3 : ℝ) / 20)) * t ^ (-(1 : ℝ) / 20) := by
      rw [mul_assoc, ← Real.rpow_add ht_pos,
        show -(3 : ℝ) / 20 + -(1 : ℝ) / 20 = -(1 : ℝ) / 5 by ring]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right herr_small.le (Real.rpow_nonneg ht_pos.le _)
  have h1_sub_x : (1 / 4) * t ^ (-(1 : ℝ) / 20) ≤ 1 - x t := by
    have hle_abs := le_abs_self (x t - tikhonovMinimizer shiftedAbsObj eps lam t)
    linarith
  have hprox_x : proximalMap shiftedAbsObj (lam t).toNNReal (x t) = 1 :=
    proximalMap_shiftedAbsObj_eq_one (Real.toNNReal_pos.2 hl_pos)
      (by rw [Real.coe_toNNReal _ hl_pos.le]; linarith)
  have hlhs_ge : (1 / 16) * t ^ (-(1 : ℝ) / 10) ≤
      ‖proximalMap shiftedAbsObj (lam t).toNNReal (x t) - x t‖ ^ 2 := by
    rw [hprox_x, Real.norm_eq_abs, sq_abs]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 4) * t ^ (-(1 : ℝ) / 20)) h1_sub_x 2
    refine le_trans ?_ hsq
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 : ℝ) / 20)) 2, ← Real.rpow_mul ht_pos.le,
      show (-(1 : ℝ) / 20) * (2 : ℕ) = -(1 : ℝ) / 10 by push_cast; ring]
    norm_num
  have hclaimed : ‖proximalMap shiftedAbsObj (lam t).toNNReal (x t) - x t‖ ^ 2 ≤
      C₅ / t ^ (((6 : ℝ) / 5) / 2 + 1 - 23 / 20) := hfalse t ht_ge_t₂
  have hrhs_lt : C₅ / t ^ (((6 : ℝ) / 5) / 2 + 1 - 23 / 20) <
      (1 / 16) * t ^ (-(1 : ℝ) / 10) := by
    have hident : C₅ / t ^ (((6 : ℝ) / 5) / 2 + 1 - 23 / 20) =
        (C₅ * t ^ (-(7 : ℝ) / 20)) * t ^ (-(1 : ℝ) / 10) := by
      rw [mul_assoc, ← Real.rpow_add ht_pos,
        show -(7 : ℝ) / 20 + -(1 : ℝ) / 10 = -(((6 : ℝ) / 5) / 2 + 1 - 23 / 20) by ring,
        Real.rpow_neg ht_pos.le, div_eq_mul_inv]
    rw [hident]
    exact mul_lt_mul_of_pos_right hrhs_small (Real.rpow_pos_of_pos ht_pos _)
  linarith

end ProximalRateCounterexample

/-! ### 5. Infinite-Dimensional Nonsmooth Witness on `ℓ²(ℕ; ℝ)` -/

section LpTwoNonsmoothWitness

/-- Nonsmooth convex deadzone objective on `ℓ²(ℕ; ℝ)` vanishing on the closed unit ball around
`2 • lp.single 2 0 1` and growing linearly with distance outside that ball. -/
def lpBallDeadzone (u : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  ((max (‖u - (2 : ℝ) • lp.single 2 0 (1 : ℝ)‖ - 1) 0 : ℝ) : EReal)

/-- Unapplied definitional unfolding of `lpBallDeadzone`. -/
theorem lpBallDeadzone_def :
    lpBallDeadzone =
      fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ((max (‖u - (2 : ℝ) • lp.single 2 0 (1 : ℝ)‖ - 1) 0 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem lpBallDeadzone_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpBallDeadzone u =
      ((max (‖u - (2 : ℝ) • lp.single 2 0 (1 : ℝ)‖ - 1) 0 : ℝ) : EReal) := by rfl

private lemma norm_lp_single_zero_one :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
  simp

private lemma isProper_lpBallDeadzone : IsProper lpBallDeadzone :=
  isProper_iff.2
    ⟨fun u ↦ by rw [lpBallDeadzone_apply]; exact EReal.coe_ne_bot _,
      0, by rw [lpBallDeadzone_apply]; exact EReal.coe_ne_top _⟩

private lemma convex_epigraph_lpBallDeadzone :
    Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | lpBallDeadzone p.1 ≤ p.2} := by
  set c₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • lp.single 2 0 (1 : ℝ)
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [lpBallDeadzone_apply, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  change max (‖a • p₁.1 + b • p₂.1 - c₀‖ - 1) 0 ≤ a * p₁.2 + b * p₂.2
  have hp₁_nn : 0 ≤ p₁.2 := (le_max_right _ _).trans hp₁
  have hp₂_nn : 0 ≤ p₂.2 := (le_max_right _ _).trans hp₂
  refine max_le ?_ (by positivity)
  have hsub : a • p₁.1 + b • p₂.1 - c₀ = a • (p₁.1 - c₀) + b • (p₂.1 - c₀) := by
    calc a • p₁.1 + b • p₂.1 - c₀
        = a • p₁.1 + b • p₂.1 - (a + b) • c₀ := by rw [hab, one_smul]
      _ = a • (p₁.1 - c₀) + b • (p₂.1 - c₀) := by rw [add_smul]; module
  have htri : ‖a • p₁.1 + b • p₂.1 - c₀‖ ≤ a * ‖p₁.1 - c₀‖ + b * ‖p₂.1 - c₀‖ := by
    rw [hsub]
    calc ‖a • (p₁.1 - c₀) + b • (p₂.1 - c₀)‖
        ≤ ‖a • (p₁.1 - c₀)‖ + ‖b • (p₂.1 - c₀)‖ := norm_add_le _ _
      _ = a * ‖p₁.1 - c₀‖ + b * ‖p₂.1 - c₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : ‖p₁.1 - c₀‖ - 1 ≤ p₁.2 := (le_max_left _ _).trans hp₁
  have h2 : ‖p₂.1 - c₀‖ - 1 ≤ p₂.2 := (le_max_left _ _).trans hp₂
  calc ‖a • p₁.1 + b • p₂.1 - c₀‖ - 1
      ≤ a * ‖p₁.1 - c₀‖ + b * ‖p₂.1 - c₀‖ - (a + b) * 1 := by rw [hab]; linarith
    _ = a * (‖p₁.1 - c₀‖ - 1) + b * (‖p₂.1 - c₀‖ - 1) := by ring
    _ ≤ a * p₁.2 + b * p₂.2 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma lowerSemicontinuous_lpBallDeadzone : LowerSemicontinuous lpBallDeadzone := by
  rw [lpBallDeadzone_def]
  exact (continuous_coe_real_ereal.comp
    (by fun_prop : Continuous fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      max (‖u - (2 : ℝ) • lp.single 2 0 (1 : ℝ)‖ - 1) 0)).lowerSemicontinuous

/-- Infinite-dimensional instantiation on `ℓ²(ℕ; ℝ)` for `lpBallDeadzone`: properness, epigraph
convexity, lower semicontinuity, non-differentiability at `e₀ = lp.single 2 0 1`, an
infinite-dimensional closed-ball minimizer set, minimal-norm selection `minNormMinimizer = e₀`,
and existence of a global trajectory converging strongly to `e₀` with `O(t ^ -(3 / 2))` Moreau
envelope and proximal objective decay. -/
theorem lp_two_nonsmooth_tikhonov_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let lam : ℝ → ℝ := fun t ↦ t ^ (1 : ℝ)
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ ((3 : ℝ) / 2)
    (IsProper lpBallDeadzone ∧
      Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | lpBallDeadzone p.1 ≤ p.2} ∧
      LowerSemicontinuous lpBallDeadzone) ∧
    ¬ DifferentiableAt ℝ
        (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ max (‖u - (2 : ℝ) • e₀‖ - 1) 0) e₀ ∧
    {u : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn lpBallDeadzone univ u} =
      Metric.closedBall ((2 : ℝ) • e₀) 1 ∧
    (minNormMinimizer lpBallDeadzone = e₀ ∧
      ‖minNormMinimizer lpBallDeadzone‖ = 1 ∧
      optValue lpBallDeadzone = 0) ∧
    ∃ x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      IsStrongGlobalSolution lpBallDeadzone 2 1 eps lam 1 ((3 : ℝ) • e₀) 0 x ∧
        Tendsto x atTop (𝓝 e₀) ∧
        ∃ C > 0, ∃ t₂ ≥ (1 : ℝ), ∀ t ≥ t₂,
          moreauEnvelope lpBallDeadzone (t ^ (1 : ℝ)).toNNReal (x t) ≤
              C / t ^ ((3 : ℝ) / 2) ∧
            (lpBallDeadzone (proximalMap lpBallDeadzone (t ^ (1 : ℝ)).toNNReal (x t))).toReal ≤
              C / t ^ ((3 : ℝ) / 2) := by
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set lam : ℝ → ℝ := fun t ↦ t ^ (1 : ℝ)
  set eps : ℝ → ℝ := fun t ↦ 1 / t ^ ((3 : ℝ) / 2)
  have he₀_norm : ‖e₀‖ = 1 := norm_lp_single_zero_one
  have hprop := isProper_lpBallDeadzone
  have hconv := convex_epigraph_lpBallDeadzone
  have hlsc := lowerSemicontinuous_lpBallDeadzone
  have hnot_diff : ¬ DifferentiableAt ℝ
      (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ max (‖u - (2 : ℝ) • e₀‖ - 1) 0) e₀ := by
    intro hdiff
    let φ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun s ↦ (2 - s) • e₀
    have hφ_diff : DifferentiableAt ℝ φ 1 :=
      ((differentiableAt_const (2 : ℝ)).sub differentiableAt_id).smul_const e₀
    have hφ_one : φ 1 = e₀ := by
      dsimp only [φ]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
    have hdiff_φ : DifferentiableAt ℝ
        (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ max (‖u - (2 : ℝ) • e₀‖ - 1) 0) (φ 1) := by
      rwa [hφ_one]
    have hcomp : DifferentiableAt ℝ
        ((fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ max (‖u - (2 : ℝ) • e₀‖ - 1) 0) ∘ φ) 1 :=
      hdiff_φ.comp 1 hφ_diff
    have hcongr : ((fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ max (‖u - (2 : ℝ) • e₀‖ - 1) 0) ∘ φ) =
        fun s : ℝ ↦ max (|s| - 1) 0 := by
      ext s
      simp only [Function.comp_apply, φ]
      rw [show (2 - s) • e₀ - (2 : ℝ) • e₀ = (-s) • e₀ by module,
        norm_smul, Real.norm_eq_abs, abs_neg, he₀_norm, mul_one]
    rw [hcongr] at hcomp
    exact not_differentiableAt_deadzoneObjective_one hcomp
  have hargmin : {u : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn lpBallDeadzone univ u} =
      Metric.closedBall ((2 : ℝ) • e₀) 1 := by
    ext u
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, isMinOn_univ_iff,
      lpBallDeadzone_apply, EReal.coe_le_coe_iff]
    refine ⟨fun h ↦ ?_, fun hu y ↦ ?_⟩
    · have hc := h ((2 : ℝ) • e₀)
      rw [sub_self, norm_zero, zero_sub, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at hc
      linarith [le_max_left (‖u - (2 : ℝ) • e₀‖ - 1) 0]
    · rw [max_eq_right (sub_nonpos.2 hu)]
      exact le_max_right _ _
  have he₀_mem_ball : e₀ ∈ Metric.closedBall ((2 : ℝ) • e₀) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show e₀ - (2 : ℝ) • e₀ = (-1 : ℝ) • e₀ by module, norm_smul, he₀_norm]
    norm_num
  have he₀_min : IsMinOn lpBallDeadzone univ e₀ := by
    have hmem : e₀ ∈ {u : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn lpBallDeadzone univ u} := by
      rwa [hargmin]
    exact hmem
  have hmin_ne : {u : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn lpBallDeadzone univ u}.Nonempty :=
    ⟨e₀, he₀_min⟩
  have hmin_norm_ge : 1 ≤ ‖minNormMinimizer lpBallDeadzone‖ := by
    have hmem : minNormMinimizer lpBallDeadzone ∈ Metric.closedBall ((2 : ℝ) • e₀) 1 := by
      rw [← hargmin]
      exact isMinOn_minNormMinimizer hconv hlsc hmin_ne
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have h2 : (2 : ℝ) = ‖(2 : ℝ) • e₀‖ := by
      rw [norm_smul, he₀_norm]; norm_num
    have htri : ‖(2 : ℝ) • e₀‖ ≤
        ‖minNormMinimizer lpBallDeadzone‖ + ‖minNormMinimizer lpBallDeadzone - (2 : ℝ) • e₀‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (minNormMinimizer lpBallDeadzone)
          (minNormMinimizer lpBallDeadzone - (2 : ℝ) • e₀)
    linarith
  have hmin_eq : minNormMinimizer lpBallDeadzone = e₀ :=
    (eq_minNormMinimizer_of_isMinOn_of_norm_le hconv hlsc hmin_ne he₀_min
      (he₀_norm.le.trans hmin_norm_ge)).symm
  have hopt_zero : optValue lpBallDeadzone = 0 := by
    rw [(optValue_eq_toReal_of_isMinOn hprop he₀_min).1, lpBallDeadzone_apply, EReal.toReal_coe,
      show e₀ - (2 : ℝ) • e₀ = (-1 : ℝ) • e₀ by module, norm_smul, he₀_norm]
    norm_num
  have hlam_c1 := contDiffOn_rpow_Ici (l := 1) zero_le_one zero_lt_one
  have heps_c1 := contDiffOn_inv_rpow_Ici (d := 3 / 2) (by norm_num) zero_lt_one
  obtain ⟨x, hx, _⟩ := existsUnique_isStrongGlobalSolution hprop hconv hlsc
    zero_le_one (lam₀ := 1) zero_lt_one
    (fun t ht ↦ by simpa only [lam, Real.one_rpow] using hlam_c1.2 t ht)
    (fun t ht ↦ one_div_pos.2 (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _))
    hlam_c1.1 heps_c1.1 ((3 : ℝ) • e₀) 0
  obtain ⟨htend, _, _, C₄, hC₄_pos, _, _, t₂, ht₂_ge, hrates⟩ :=
    polynomial_convergence_rates hprop hconv hlsc hmin_ne zero_lt_one zero_lt_two zero_lt_one
      zero_le_one (by norm_num : (1 : ℝ) < 3 / 2)
      (Or.inl ⟨by norm_num, by norm_num⟩) hx
  rw [hmin_eq] at htend
  refine ⟨⟨hprop, hconv, hlsc⟩, hnot_diff, hargmin,
    ⟨hmin_eq, hmin_eq ▸ he₀_norm, hopt_zero⟩,
    x, hx, htend, C₄, hC₄_pos, t₂, ht₂_ge, fun t ht ↦ ?_⟩
  obtain ⟨_, hm_c4, _, hp_c4, _, _, _⟩ := hrates t ht
  rw [hopt_zero, sub_zero] at hm_c4 hp_c4
  exact ⟨hm_c4, hp_c4⟩

end LpTwoNonsmoothWitness

end Papers.arxiv_2303_09980

end

end

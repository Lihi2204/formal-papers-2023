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

public import Papers.arxiv_2303_09980.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Parameter Analysis and Nonsmooth Examples for `arXiv:2303.09980v1`

This module formalizes the polynomial parameter schedule analysis (`λ(t) = t^l`,
`ε(t) = 1 / t^d`) and the concrete nonsmooth convex objective examples studied in Mikhail
Karapetyants, *"A fast continuous time approach for non-smooth convex optimization using Tikhonov
regularization technique"* (`arXiv:2303.09980v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.one_div_rpow_eq_rpow_neg`,
  `Papers.arxiv_2303_09980.hasDerivAt_rpow_lam`,
  `Papers.arxiv_2303_09980.hasDerivAt_inv_rpow_eps`,
  `Papers.arxiv_2303_09980.hasDerivAt_inv_sqrt_inv_rpow`,
  `Papers.arxiv_2303_09980.contDiffOn_rpow_Ici`,
  `Papers.arxiv_2303_09980.contDiffOn_inv_rpow_Ici`,
  `Papers.arxiv_2303_09980.tendsto_rpow_mul_inv_rpow_nhds_zero_iff`: calculus, smoothness,
  monotonicity, and asymptotic decay identities for the polynomial schedules `t ↦ t^l` and
  `t ↦ 1 / t^d`.
* `Papers.arxiv_2303_09980.two_mul_sub_lt_one_of_lt_sqrt_two`,
  `Papers.arxiv_2303_09980.two_mul_sub_lt_one_iff_of_sqrt_two_le`,
  `Papers.arxiv_2303_09980.exists_gamma_mem_Ioo_and_two_mul_sub_lt_one`,
  `Papers.arxiv_2303_09980.exists_gamma_mem_Ico_and_two_mul_sub_lt_one`: quadratic root
  characterization and existence of `γ ∈ [α / 2, α)` satisfying `2 γ (α - γ) < 1`.
* `Papers.arxiv_2303_09980.not_eventually_polynomial_lyapunov_at_d_eq_two`,
  `Papers.arxiv_2303_09980.not_eventually_polynomial_condition_iv_at_d_eq_one_of_one_le_beta`:
  incompatibility of the boundary parameter regimes `d = 2` and `d = 1, β ≥ 1` with the
  asymptotic Lyapunov inequalities.
* `Papers.arxiv_2303_09980.polynomial_lyapunov_conditions_of_valid`,
  `Papers.arxiv_2303_09980.polynomial_lyapunov_conditions_iff`,
  `Papers.arxiv_2303_09980.polynomial_section4_conditions`: joint sufficiency and exact
  necessary-and-sufficient characterization `l < d ∧ ((1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1))` of the
  polynomial Lyapunov assumptions, together with verification of all asymptotic rate conditions.
* `Papers.arxiv_2303_09980.absAddHalfSq`, `Papers.arxiv_2303_09980.deadzoneObjective` and
  their properness, epigraph convexity, lower semicontinuity, corner non-differentiability,
  global minimizer sets, optimal values, and minimal-norm minimizers.

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 5 (`L856–920`), `\eqref{assumption_0}`–`\eqref{assumption_3}`:
  `hasDerivAt_rpow_lam`, `hasDerivAt_inv_rpow_eps`, `hasDerivAt_inv_sqrt_inv_rpow`,
  `contDiffOn_rpow_Ici`, `contDiffOn_inv_rpow_Ici`,
  `tendsto_rpow_mul_inv_rpow_nhds_zero_iff`,
  `not_eventually_polynomial_lyapunov_at_d_eq_two`,
  `not_eventually_polynomial_condition_iv_at_d_eq_one_of_one_le_beta`,
  `polynomial_lyapunov_conditions_of_valid`, `polynomial_lyapunov_conditions_iff`.
* Section 4 (`L752–757`, `L797–804`), `\eqref{Cond_0}`, `\eqref{Cond_1}` under polynomial
  schedules: `polynomial_section4_conditions`.
* Section 5 Remark 2 (`L922–939`): `two_mul_sub_lt_one_of_lt_sqrt_two`,
  `two_mul_sub_lt_one_iff_of_sqrt_two_le`, `exists_gamma_mem_Ioo_and_two_mul_sub_lt_one`,
  `exists_gamma_mem_Ico_and_two_mul_sub_lt_one`.
* Section 8.1 (`L1199–1219`): `absAddHalfSq`, `isProper_absAddHalfSq`,
  `convex_epigraph_absAddHalfSq`, `lowerSemicontinuous_absAddHalfSq`,
  `not_differentiableAt_absAddHalfSq_zero`, `setOf_isMinOn_absAddHalfSq`,
  `optValue_absAddHalfSq`, `minNormMinimizer_absAddHalfSq`.
* Section 8.2 (`L1221–1270`): `deadzoneObjective`, `deadzoneObjective_eq_max`,
  `isProper_deadzoneObjective`, `convex_epigraph_deadzoneObjective`,
  `lowerSemicontinuous_deadzoneObjective`, `not_differentiableAt_deadzoneObjective_one`,
  `setOf_isMinOn_deadzoneObjective`, `optValue_deadzoneObjective`,
  `minNormMinimizer_deadzoneObjective`.

## Formalization Notes

In Section 5.1 (`L898–920`), the paper summarizes the polynomial Lyapunov inequalities
`(ii)`–`(v)` as `1 ≤ d ≤ 2` and `0 ≤ l < d`. At the upper endpoint `d = 2`, however,
`(d / 2) t^{d / 2 - 1}` equals `1` rather than decaying to `0`, forcing `1 ≤ 2 γ - α` and
`1 < α - γ`, hence `γ > 2` and `2 γ (α - γ) > 4`, which contradicts `2 γ (α - γ) < 1` from `(iii)`
(`not_eventually_polynomial_lyapunov_at_d_eq_two`). At the lower endpoint `d = 1`, `(iv)` reduces
to `(2 (β - 1) + γ β / √t) / t^2 ≤ 0`, which requires `β < 1` and fails for all `t > 0` whenever
`β ≥ 1` and `γ > 0` (`not_eventually_polynomial_condition_iv_at_d_eq_one_of_one_le_beta`). The
exact feasible regime for `α > 0`, `β > 0`, `0 ≤ l`, `0 < d` is
`l < d ∧ ((1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1))` (`polynomial_lyapunov_conditions_iff`); see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal

/-! ### 1. Section 5.1 (`L878–903`): Calculus and Asymptotics of Polynomial Schedules -/

section PolynomialCalculus

/-- Reciprocal real-power identity `1 / t ^ d = t ^ (-d)` for nonnegative `t`. -/
theorem one_div_rpow_eq_rpow_neg {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    1 / t ^ d = t ^ (-d) := by
  rw [one_div, Real.rpow_neg ht]

private lemma sqrt_inv_rpow_eq {d t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 / t ^ d) = t ^ (-d / 2) := by
  rw [one_div_rpow_eq_rpow_neg ht d, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  congr 1
  ring

private lemma inv_sqrt_inv_rpow_eq {d s : ℝ} (hs : 0 < s) :
    1 / Real.sqrt (1 / s ^ d) = s ^ (d / 2) := by
  rw [sqrt_inv_rpow_eq hs.le, one_div, ← Real.rpow_neg hs.le]
  congr 1
  ring

private lemma tendsto_const_mul_rpow_of_neg (c : ℝ) {p : ℝ} (hp : p < 0) :
    Tendsto (fun t : ℝ ↦ c * t ^ p) atTop (𝓝 0) := by
  simpa only [mul_zero, neg_neg] using
    (tendsto_const_nhds (x := c)).mul (tendsto_rpow_neg_atTop (neg_pos.2 hp))

private lemma tendsto_const_add_div_atTop (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ a + b / t) atTop (𝓝 a) := by
  have hdiv : Tendsto (fun t : ℝ ↦ b / t) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := b)).div_atTop fun ⦃_⦄ h ↦ h
  simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hdiv

/-- Pointwise derivative and nonnegativity of the polynomial Moreau parameter schedule
`s ↦ s ^ l` at `t > 0` when `0 ≤ l`. -/
theorem hasDerivAt_rpow_lam {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ l) (l * t ^ (l - 1)) t ∧
      deriv (fun s : ℝ ↦ s ^ l) t = l * t ^ (l - 1) ∧
      0 ≤ deriv (fun s : ℝ ↦ s ^ l) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ l) (l * t ^ (l - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  refine ⟨hd, hd.deriv, ?_⟩
  rw [hd.deriv]
  exact mul_nonneg hl (Real.rpow_nonneg ht.le _)

/-- Pointwise derivative and strict negativity of the polynomial Tikhonov regularization schedule
`s ↦ 1 / s ^ d` at `t > 0` when `0 < d`. -/
theorem hasDerivAt_inv_rpow_eps {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ 1 / s ^ d) (-d / t ^ (d + 1)) t ∧
      deriv (fun s : ℝ ↦ 1 / s ^ d) t = -d / t ^ (d + 1) ∧
      deriv (fun s : ℝ ↦ 1 / s ^ d) t < 0 := by
  have heq : (fun s : ℝ ↦ 1 / s ^ d) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (-d) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact one_div_rpow_eq_rpow_neg hs.le d
  have hd_neg : HasDerivAt (fun s : ℝ ↦ s ^ (-d)) (-d / t ^ (d + 1)) t := by
    convert Real.hasDerivAt_rpow_const (p := -d) (Or.inl ht.ne') using 1
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, show -(d + 1) = -d - 1 by ring]
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / s ^ d) (-d / t ^ (d + 1)) t :=
    hd_neg.congr_of_eventuallyEq heq
  refine ⟨hd_inv, hd_inv.deriv, ?_⟩
  rw [hd_inv.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hd) (Real.rpow_pos_of_pos ht _)

/-- Pointwise derivative of `s ↦ 1 / √(1 / s ^ d)` at `t > 0`, evaluating to
`(d / 2) * t ^ (d / 2 - 1)`. -/
theorem hasDerivAt_inv_sqrt_inv_rpow {d t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d)) ((d / 2) * t ^ (d / 2 - 1)) t ∧
      deriv (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d)) t = (d / 2) * t ^ (d / 2 - 1) := by
  have heq : (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d)) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (d / 2) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact inv_sqrt_inv_rpow_eq hs
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d))
      ((d / 2) * t ^ (d / 2 - 1)) t :=
    (Real.hasDerivAt_rpow_const (p := d / 2) (Or.inl ht.ne')).congr_of_eventuallyEq heq
  exact ⟨hd, hd.deriv⟩

/-- Continuous differentiability and lower bound of `s ↦ s ^ l` on `[t₀, +∞)` for `0 ≤ l` and
`0 < t₀`. -/
theorem contDiffOn_rpow_Ici {l t₀ : ℝ} (hl : 0 ≤ l) (ht₀ : 0 < t₀) :
    ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ l) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, t₀ ^ l ≤ t ^ l := by
  refine ⟨?_, fun t ht ↦ Real.rpow_le_rpow ht₀.le ht hl⟩
  exact contDiffOn_id.rpow_const_of_ne fun s hs ↦ (ht₀.trans_le hs).ne'

/-- Continuous differentiability on `[t₀, +∞)` (`t₀ > 0`) and decay to `0` at `+∞` (`d > 0`) of
the polynomial Tikhonov schedule `s ↦ 1 / s ^ d`. -/
theorem contDiffOn_inv_rpow_Ici {d t₀ : ℝ} (hd : 0 < d) (ht₀ : 0 < t₀) :
    ContDiffOn ℝ 1 (fun s : ℝ ↦ 1 / s ^ d) (Ici t₀) ∧
      Tendsto (fun t : ℝ ↦ 1 / t ^ d) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · refine (contDiffOn_id.rpow_const_of_ne (p := -d)
        fun s hs ↦ (ht₀.trans_le hs).ne').congr fun s hs ↦ ?_
    exact one_div_rpow_eq_rpow_neg (ht₀.trans_le hs).le d
  · refine (tendsto_rpow_neg_atTop hd).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (one_div_rpow_eq_rpow_neg ht d).symm

/-- Necessary and sufficient exponent condition `l < d` for the product `t ^ l * (1 / t ^ d)` to
converge to `0` as `t → +∞`. -/
theorem tendsto_rpow_mul_inv_rpow_nhds_zero_iff {l d : ℝ} :
    Tendsto (fun t : ℝ ↦ t ^ l * (1 / t ^ d)) atTop (𝓝 0) ↔ l < d := by
  have heq : (fun t : ℝ ↦ t ^ l * (1 / t ^ d)) =ᶠ[atTop] fun t : ℝ ↦ t ^ (l - d) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [one_div_rpow_eq_rpow_neg ht.le d, ← Real.rpow_add ht, sub_eq_add_neg]
  rw [tendsto_congr' heq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · simp only [sub_self, Real.rpow_zero] at h
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
    · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop (sub_pos.2 hgt)) 0 h
  · simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 h)

end PolynomialCalculus

/-! ### 2. Section 5 Remark 2 (`L922–939`): Quadratic Parameter Condition `2 γ (α - γ) < 1` -/

section Remark2

/-- When `0 ≤ α < √2`, every `γ : ℝ` satisfies `2 * γ * (α - γ) < 1`. -/
theorem two_mul_sub_lt_one_of_lt_sqrt_two {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.sqrt 2)
    (γ : ℝ) :
    2 * γ * (α - γ) < 1 := by
  have hsq : α ^ 2 < 2 := by
    calc α ^ 2 < (Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ hα hα₀ two_ne_zero
      _ = 2 := Real.sq_sqrt zero_le_two
  have hident : 1 - 2 * γ * (α - γ) = 2 * (γ - α / 2) ^ 2 + (2 - α ^ 2) / 2 := by ring
  have hpos : 0 < 2 * (γ - α / 2) ^ 2 + (2 - α ^ 2) / 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (by linarith)
  linarith

/-- When `√2 ≤ α`, the quadratic inequality `2 * γ * (α - γ) < 1` holds if and only if `γ` lies
strictly outside the root interval
`[(α - √(α ^ 2 - 2)) / 2, (α + √(α ^ 2 - 2)) / 2]`, and the upper root lies in `[α / 2, α)`. -/
theorem two_mul_sub_lt_one_iff_of_sqrt_two_le {α : ℝ} (hα : Real.sqrt 2 ≤ α) :
    α / 2 ≤ (α + Real.sqrt (α ^ 2 - 2)) / 2 ∧
      (α + Real.sqrt (α ^ 2 - 2)) / 2 < α ∧
      ∀ γ : ℝ, 2 * γ * (α - γ) < 1 ↔
        γ < (α - Real.sqrt (α ^ 2 - 2)) / 2 ∨ (α + Real.sqrt (α ^ 2 - 2)) / 2 < γ := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hα_pos : 0 < α := hsqrt2_pos.trans_le hα
  have hα_sq : 2 ≤ α ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt zero_le_two).symm
      _ ≤ α ^ 2 := pow_le_pow_left₀ hsqrt2_pos.le hα 2
  set s := Real.sqrt (α ^ 2 - 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = α ^ 2 - 2 := Real.sq_sqrt (sub_nonneg.2 hα_sq)
  have hs_lt_α : s < α := by
    calc s < Real.sqrt (α ^ 2) := Real.sqrt_lt_sqrt (sub_nonneg.2 hα_sq) (by linarith)
      _ = α := Real.sqrt_sq hα_pos.le
  refine ⟨by linarith, by linarith, fun γ ↦ ?_⟩
  have hfac : 1 - 2 * γ * (α - γ) = 2 * ((γ - (α - s) / 2) * (γ - (α + s) / 2)) := by
    calc 1 - 2 * γ * (α - γ)
        = 2 * ((γ - α / 2) ^ 2 - (α ^ 2 - 2) / 4) := by ring
      _ = 2 * ((γ - α / 2) ^ 2 - s ^ 2 / 4) := by rw [hs_sq]
      _ = 2 * ((γ - (α - s) / 2) * (γ - (α + s) / 2)) := by ring
  refine ⟨fun hlt ↦ ?_, fun hor ↦ ?_⟩
  · have hprod : 0 < (γ - (α - s) / 2) * (γ - (α + s) / 2) := by linarith
    rcases mul_pos_iff.1 hprod with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr (sub_pos.1 h2)
    · exact Or.inl (sub_neg.1 h1)
  · have hprod : 0 < (γ - (α - s) / 2) * (γ - (α + s) / 2) := by
      rcases hor with h1 | h2
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    linarith

/-- For every `α > 0`, there exists `γ ∈ (α / 2, α)` satisfying `2 * γ * (α - γ) < 1`. -/
theorem exists_gamma_mem_Ioo_and_two_mul_sub_lt_one {α : ℝ} (hα : 0 < α) :
    ∃ γ : ℝ, α / 2 < γ ∧ γ < α ∧ 2 * γ * (α - γ) < 1 := by
  rcases lt_or_ge α (Real.sqrt 2) with hlt | hge
  · refine ⟨3 * α / 4, by linarith, by linarith, ?_⟩
    exact two_mul_sub_lt_one_of_lt_sqrt_two hα.le hlt (3 * α / 4)
  · obtain ⟨hle, hlt_root, hiff⟩ := two_mul_sub_lt_one_iff_of_sqrt_two_le hge
    set r := (α + Real.sqrt (α ^ 2 - 2)) / 2
    refine ⟨(r + α) / 2, by linarith, by linarith, ?_⟩
    exact (hiff ((r + α) / 2)).2 (Or.inr (by linarith))

/-- For every `α > 0`, there exists `γ ∈ [α / 2, α)` satisfying `2 * γ * (α - γ) < 1`. -/
theorem exists_gamma_mem_Ico_and_two_mul_sub_lt_one {α : ℝ} (hα : 0 < α) :
    ∃ γ : ℝ, α / 2 ≤ γ ∧ γ < α ∧ 2 * γ * (α - γ) < 1 := by
  obtain ⟨γ, hγ₁, hγ₂, hγ₃⟩ := exists_gamma_mem_Ioo_and_two_mul_sub_lt_one hα
  exact ⟨γ, hγ₁.le, hγ₂, hγ₃⟩

end Remark2

/-! ### 3. Section 5.1 (`L898–920`): Boundary Disproofs and Exact Characterization -/

section BoundaryAndCharacterization

/-- At `d = 2`, for every `α > 0`, `β : ℝ`, `γ : ℝ`, `a > 0`, and `c > 0`, the polynomial
schedule `s ↦ 1 / s ^ 2` cannot eventually satisfy both the damping dominance inequality and the
quadratic Tikhonov decay inequality as `t → +∞`. -/
theorem not_eventually_polynomial_lyapunov_at_d_eq_two {α : ℝ} (hα : 0 < α) (β γ : ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ¬ ∀ᶠ t : ℝ in atTop,
      deriv (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ (2 : ℝ))) t ≤
          min (2 * γ - α -
            γ * β * deriv (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t / (2 * (1 / t ^ (2 : ℝ))))
            (α - γ * ((a + 1) / a)) ∧
        (2 * γ * (α - γ) + γ / c - 1) * (1 / t ^ (2 : ℝ)) -
          β * deriv (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t ≤ 0 := by
  intro hev
  have hev' : ∀ᶠ t : ℝ in atTop,
      (1 ≤ (2 * γ - α) + (γ * β) / t ∧ 1 ≤ α - γ * ((a + 1) / a)) ∧
        (2 * γ * (α - γ) + γ / c - 1) + (2 * β) / t ≤ 0 := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ⟨hii, hiii⟩ ht
    have hsqrt_d := (hasDerivAt_inv_sqrt_inv_rpow (d := 2) ht).2
    have heps_d := (hasDerivAt_inv_rpow_eps two_pos ht).2.1
    rw [hsqrt_d, show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero,
      show (2 : ℝ) / 2 * 1 = 1 by norm_num, heps_d,
      show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
      Real.rpow_two, le_min_iff] at hii
    rw [heps_d, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
      Real.rpow_two] at hiii
    have h1 : 2 * γ - α - γ * β * (-2 / t ^ 3) / (2 * (1 / t ^ 2)) =
        (2 * γ - α) + (γ * β) / t := by field_simp; ring
    rw [h1] at hii
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
    have h2 : ((2 * γ * (α - γ) + γ / c - 1) * (1 / t ^ 2) - β * (-2 / t ^ 3)) * t ^ 2 =
        (2 * γ * (α - γ) + γ / c - 1) + (2 * β) / t := by field_simp; ring
    have hiii' : (2 * γ * (α - γ) + γ / c - 1) + (2 * β) / t ≤ 0 := by
      rw [← h2]
      exact mul_nonpos_of_nonpos_of_nonneg hiii ht2_pos.le
    exact ⟨hii, hiii'⟩
  have hlim1 : 1 ≤ 2 * γ - α :=
    ge_of_tendsto (tendsto_const_add_div_atTop (2 * γ - α) (γ * β))
      (hev'.mono fun _ h ↦ h.1.1)
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨_, ⟨_, ha_bound⟩, _⟩ := hev'.exists
  have hga_pos : 0 < γ / a := div_pos hγ_pos ha
  have hga_eq : γ * ((a + 1) / a) = γ + γ / a := by field_simp
  rw [hga_eq] at ha_bound
  have hα_sub : 1 < α - γ := by linarith
  have hγ_gt_two : 2 < γ := by linarith
  have hquad_gt : 4 < 2 * γ * (α - γ) := by nlinarith
  have hlim2 : 2 * γ * (α - γ) + γ / c - 1 ≤ 0 :=
    le_of_tendsto (tendsto_const_add_div_atTop (2 * γ * (α - γ) + γ / c - 1) (2 * β))
      (hev'.mono fun _ h ↦ h.2)
  have hgc_pos : 0 < γ / c := div_pos hγ_pos hc
  linarith

/-- At `d = 1`, whenever `1 ≤ β` and `0 < γ`, the quantity
`2 * β * (1 / t ^ 1) ^ 2 + (2 - γ * β * √(1 / t ^ 1)) * (d/dt)(1 / t ^ 1)` is strictly positive
for all sufficiently large `t`, so its nonpositivity condition cannot hold eventually at `+∞`. -/
theorem not_eventually_polynomial_condition_iv_at_d_eq_one_of_one_le_beta
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ : 0 < γ) :
    (∀ᶠ t : ℝ in atTop,
      0 < 2 * β * (1 / t ^ (1 : ℝ)) ^ 2 +
        (2 - γ * β * Real.sqrt (1 / t ^ (1 : ℝ))) *
          deriv (fun s : ℝ ↦ 1 / s ^ (1 : ℝ)) t) ∧
    ¬ ∀ᶠ t : ℝ in atTop,
      2 * β * (1 / t ^ (1 : ℝ)) ^ 2 +
        (2 - γ * β * Real.sqrt (1 / t ^ (1 : ℝ))) *
          deriv (fun s : ℝ ↦ 1 / s ^ (1 : ℝ)) t ≤ 0 := by
  have hpos_ev : ∀ᶠ t : ℝ in atTop,
      0 < 2 * β * (1 / t ^ (1 : ℝ)) ^ 2 +
        (2 - γ * β * Real.sqrt (1 / t ^ (1 : ℝ))) *
          deriv (fun s : ℝ ↦ 1 / s ^ (1 : ℝ)) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have heps_d := (hasDerivAt_inv_rpow_eps zero_lt_one ht).2.1
    rw [heps_d, Real.rpow_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsqrt_pos : 0 < Real.sqrt (1 / t) := Real.sqrt_pos.2 (one_div_pos.2 ht)
    have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
    have hnum_pos : 0 < 2 * (β - 1) + γ * β * Real.sqrt (1 / t) :=
      add_pos_of_nonneg_of_pos (by linarith) (by positivity)
    have hident : 2 * β * (1 / t) ^ 2 + (2 - γ * β * Real.sqrt (1 / t)) * (-1 / t ^ 2) =
        (2 * (β - 1) + γ * β * Real.sqrt (1 / t)) / t ^ 2 := by ring
    rw [hident]
    exact div_pos hnum_pos (sq_pos_of_pos ht)
  refine ⟨hpos_ev, fun hle_ev ↦ ?_⟩
  obtain ⟨t, ht_pos, ht_le⟩ := (hpos_ev.and hle_ev).exists
  exact lt_irrefl _ (ht_pos.trans_le ht_le)

private lemma eventually_poly_cond_ii {α β γ d : ℝ} (hβ : 0 < β) (hd_pos : 0 < d)
    (hd_lt_two : d < 2) (hγ_gt : α / 2 < γ) (hγ_lt : γ < α) (hγ_pos : 0 < γ) :
    let a := 2 * γ / (α - γ)
    ∀ᶠ t : ℝ in atTop,
      deriv (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d)) t ≤
        min (2 * γ - α - γ * β * deriv (fun s : ℝ ↦ 1 / s ^ d) t / (2 * (1 / t ^ d)))
          (α - γ * ((a + 1) / a)) := by
  intro a
  have hα_sub_pos : 0 < α - γ := sub_pos.2 hγ_lt
  have hm_pos : 0 < min (2 * γ - α) ((α - γ) / 2) :=
    lt_min (by linarith) (half_pos hα_sub_pos)
  have htend_ii : Tendsto (fun t : ℝ ↦ (d / 2) * t ^ (d / 2 - 1)) atTop (𝓝 0) :=
    tendsto_const_mul_rpow_of_neg (d / 2) (by linarith)
  filter_upwards [htend_ii.eventually (gt_mem_nhds hm_pos), eventually_gt_atTop (0 : ℝ)]
    with t ht_lt ht_pos
  rw [(hasDerivAt_inv_sqrt_inv_rpow (d := d) ht_pos).2,
    (hasDerivAt_inv_rpow_eps hd_pos ht_pos).2.1]
  have htd_pos : 0 < t ^ d := Real.rpow_pos_of_pos ht_pos d
  have htd1_eq : t ^ (d + 1) = t ^ d * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
  have hbr1 : 2 * γ - α ≤
      2 * γ - α - γ * β * (-d / t ^ (d + 1)) / (2 * (1 / t ^ d)) := by
    rw [htd1_eq]
    have hsimp : γ * β * (-d / (t ^ d * t)) / (2 * (1 / t ^ d)) =
        -(γ * β * d / (2 * t)) := by field_simp
    rw [hsimp, sub_neg_eq_add]
    linarith [div_pos (mul_pos (mul_pos hγ_pos hβ) hd_pos) (by positivity : 0 < 2 * t)]
  have hbr2 : α - γ * ((a + 1) / a) = (α - γ) / 2 := by
    have ha_ne : α - γ ≠ 0 := hα_sub_pos.ne'
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    simp only [a]
    field_simp
    ring
  rw [hbr2]
  exact ht_lt.le.trans (min_le_min hbr1 le_rfl)

private lemma eventually_poly_cond_iii {α β γ d : ℝ} (hd_pos : 0 < d) (hγ_pos : 0 < γ)
    (hγ_quad : 2 * γ * (α - γ) < 1) :
    let c := 2 * γ / (1 - 2 * γ * (α - γ))
    ∀ᶠ t : ℝ in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * (1 / t ^ d) -
        β * deriv (fun s : ℝ ↦ 1 / s ^ d) t ≤ 0 := by
  intro c
  have hquad_gap : 0 < 1 - 2 * γ * (α - γ) := sub_pos.2 hγ_quad
  set q := -(1 - 2 * γ * (α - γ)) / 2
  have hq_neg : q < 0 := by simp only [q]; linarith
  filter_upwards [(tendsto_const_add_div_atTop q (d * β)).eventually (gt_mem_nhds hq_neg),
    eventually_gt_atTop (0 : ℝ)] with t ht_neg ht_pos
  rw [(hasDerivAt_inv_rpow_eps hd_pos ht_pos).2.1, Real.rpow_add ht_pos, Real.rpow_one]
  have htd_pos : 0 < t ^ d := Real.rpow_pos_of_pos ht_pos d
  have hc_simp : 2 * γ * (α - γ) + γ / c - 1 = q := by
    have hq_ne : 1 - 2 * γ * (α - γ) ≠ 0 := hquad_gap.ne'
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    simp only [c, q]
    field_simp
    ring
  rw [hc_simp]
  have hident : q * (1 / t ^ d) - β * (-d / (t ^ d * t)) =
      (q + (d * β) / t) * (1 / t ^ d) := by field_simp; ring
  rw [hident]
  exact mul_nonpos_of_nonpos_of_nonneg ht_neg.le (one_div_nonneg.2 htd_pos.le)

private lemma eventually_poly_cond_iv {β γ d : ℝ} (hd_pos : 0 < d)
    (hdβ : (1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1)) :
    ∀ᶠ t : ℝ in atTop,
      2 * β * (1 / t ^ d) ^ 2 +
        (2 - γ * β * Real.sqrt (1 / t ^ d)) * deriv (fun s : ℝ ↦ 1 / s ^ d) t ≤ 0 := by
  have hev_num : ∀ᶠ t : ℝ in atTop,
      2 * β * t ^ (1 - d) - 2 * d + d * γ * β * t ^ (-d / 2) ≤ 0 := by
    have htend_half : Tendsto (fun t : ℝ ↦ d * γ * β * t ^ (-d / 2)) atTop (𝓝 0) :=
      tendsto_const_mul_rpow_of_neg (d * γ * β) (by linarith)
    rcases hdβ with ⟨hd1, _⟩ | ⟨rfl, hβ1⟩
    · have htend_1d : Tendsto (fun t : ℝ ↦ 2 * β * t ^ (1 - d)) atTop (𝓝 0) :=
        tendsto_const_mul_rpow_of_neg (2 * β) (by linarith)
      have htend_sum : Tendsto
          (fun t : ℝ ↦ 2 * β * t ^ (1 - d) - 2 * d + d * γ * β * t ^ (-d / 2))
          atTop (𝓝 (-(2 * d))) := by
        simpa only [zero_sub, add_zero] using
          (htend_1d.sub (tendsto_const_nhds (x := 2 * d))).add htend_half
      exact (htend_sum.eventually (gt_mem_nhds (by linarith : -(2 * d) < 0))).mono
        fun _ h ↦ h.le
    · have htend_base : Tendsto
          (fun t : ℝ ↦ 2 * (β - 1) + (1 : ℝ) * γ * β * t ^ (-(1 : ℝ) / 2))
          atTop (𝓝 (2 * (β - 1))) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := 2 * (β - 1))).add htend_half
      have htend_sum : Tendsto
          (fun t : ℝ ↦ 2 * β * t ^ (1 - (1 : ℝ)) - 2 * (1 : ℝ) +
            (1 : ℝ) * γ * β * t ^ (-(1 : ℝ) / 2))
          atTop (𝓝 (2 * (β - 1))) := by
        refine htend_base.congr fun t ↦ ?_
        rw [sub_self, Real.rpow_zero]
        ring
      exact (htend_sum.eventually (gt_mem_nhds (by linarith : 2 * (β - 1) < 0))).mono
        fun _ h ↦ h.le
  filter_upwards [hev_num, eventually_gt_atTop (0 : ℝ)] with t ht_num ht_pos
  rw [(hasDerivAt_inv_rpow_eps hd_pos ht_pos).2.1, sqrt_inv_rpow_eq ht_pos.le]
  have htd1_pos : 0 < t ^ (d + 1) := Real.rpow_pos_of_pos ht_pos (d + 1)
  have h1d : t ^ (1 - d) / t ^ (d + 1) = (1 / t ^ d) ^ 2 := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos,
      show 1 - d + -(d + 1) = -(2 * d) by ring, Real.rpow_neg ht_pos.le,
      show (2 : ℝ) * d = d * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul ht_pos.le, Real.rpow_natCast, one_div, inv_pow]
  have hident : 2 * β * (1 / t ^ d) ^ 2 +
      (2 - γ * β * t ^ (-d / 2)) * (-d / t ^ (d + 1)) =
      (2 * β * t ^ (1 - d) - 2 * d + d * γ * β * t ^ (-d / 2)) / t ^ (d + 1) := by
    calc 2 * β * (1 / t ^ d) ^ 2 + (2 - γ * β * t ^ (-d / 2)) * (-d / t ^ (d + 1))
        = 2 * β * (t ^ (1 - d) / t ^ (d + 1)) +
            (2 - γ * β * t ^ (-d / 2)) * (-d / t ^ (d + 1)) := by rw [h1d]
      _ = (2 * β * t ^ (1 - d) - 2 * d + d * γ * β * t ^ (-d / 2)) / t ^ (d + 1) := by ring
  rw [hident]
  exact div_nonpos_of_nonpos_of_nonneg ht_num htd1_pos.le

private lemma eventually_poly_cond_v {α β γ a l d : ℝ} (hβ : 0 < β) (hl : 0 ≤ l)
    (hd_pos : 0 < d) :
    ∀ᶠ t : ℝ in atTop,
      (γ / a + 2 * (α - γ)) * β ^ 2 * Real.sqrt (1 / t ^ d) -
        3 * β ^ 2 * deriv (fun s : ℝ ↦ 1 / s ^ d) t / (2 * (1 / t ^ d)) -
        deriv (fun s : ℝ ↦ s ^ l) t ≤ β := by
  have h1 : Tendsto (fun t : ℝ ↦ (γ / a + 2 * (α - γ)) * β ^ 2 * t ^ (-d / 2))
      atTop (𝓝 0) :=
    tendsto_const_mul_rpow_of_neg ((γ / a + 2 * (α - γ)) * β ^ 2) (by linarith)
  have h2 : Tendsto (fun t : ℝ ↦ (3 * d * β ^ 2 / 2) / t) atTop (𝓝 0) := by
    simpa only [zero_add] using tendsto_const_add_div_atTop 0 (3 * d * β ^ 2 / 2)
  have htend_v : Tendsto
      (fun t : ℝ ↦ (γ / a + 2 * (α - γ)) * β ^ 2 * t ^ (-d / 2) + (3 * d * β ^ 2 / 2) / t)
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  filter_upwards [htend_v.eventually (gt_mem_nhds hβ), eventually_gt_atTop (0 : ℝ)]
    with t ht_lt ht_pos
  have hdlam_nonneg := (hasDerivAt_rpow_lam hl ht_pos).2.2
  rw [(hasDerivAt_inv_rpow_eps hd_pos ht_pos).2.1, Real.rpow_add ht_pos, Real.rpow_one,
    sqrt_inv_rpow_eq ht_pos.le]
  have htd_pos : 0 < t ^ d := Real.rpow_pos_of_pos ht_pos d
  have hdiv : 3 * β ^ 2 * (-d / (t ^ d * t)) / (2 * (1 / t ^ d)) =
      -((3 * d * β ^ 2 / 2) / t) := by field_simp
  rw [hdiv, sub_neg_eq_add]
  linarith

/-- Joint sufficiency of `0 ≤ l < d` together with `(1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1)` for all
polynomial parameter conditions of the Tikhonov-regularized inertial Lyapunov analysis when
`0 < α` and `0 < β`. -/
theorem polynomial_lyapunov_conditions_of_valid {α β l d : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hl : 0 ≤ l) (hld : l < d) (hdβ : (1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1)) :
    Tendsto (fun t : ℝ ↦ t ^ l * (1 / t ^ d)) atTop (𝓝 0) ∧
      ∃ γ a c : ℝ, α / 2 ≤ γ ∧ γ < α ∧ 0 < a ∧ 0 < c ∧
        ∀ᶠ t : ℝ in atTop,
          deriv (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d)) t ≤
              min (2 * γ - α -
                γ * β * deriv (fun s : ℝ ↦ 1 / s ^ d) t / (2 * (1 / t ^ d)))
                (α - γ * ((a + 1) / a)) ∧
            (2 * γ * (α - γ) + γ / c - 1) * (1 / t ^ d) -
                β * deriv (fun s : ℝ ↦ 1 / s ^ d) t ≤ 0 ∧
            2 * β * (1 / t ^ d) ^ 2 +
                (2 - γ * β * Real.sqrt (1 / t ^ d)) *
                  deriv (fun s : ℝ ↦ 1 / s ^ d) t ≤ 0 ∧
            (γ / a + 2 * (α - γ)) * β ^ 2 * Real.sqrt (1 / t ^ d) -
                3 * β ^ 2 * deriv (fun s : ℝ ↦ 1 / s ^ d) t / (2 * (1 / t ^ d)) -
                deriv (fun s : ℝ ↦ s ^ l) t ≤ β := by
  refine ⟨tendsto_rpow_mul_inv_rpow_nhds_zero_iff.2 hld, ?_⟩
  have hd_ge_one : 1 ≤ d := by rcases hdβ with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hd_lt_two : d < 2 := by rcases hdβ with ⟨_, h2⟩ | ⟨rfl, _⟩ <;> linarith
  have hd_pos : 0 < d := zero_lt_one.trans_le hd_ge_one
  obtain ⟨γ, hγ_gt, hγ_lt, hγ_quad⟩ := exists_gamma_mem_Ioo_and_two_mul_sub_lt_one hα
  have hγ_pos : 0 < γ := (half_pos hα).trans hγ_gt
  set a := 2 * γ / (α - γ)
  set c := 2 * γ / (1 - 2 * γ * (α - γ))
  have ha_pos : 0 < a := div_pos (by positivity) (sub_pos.2 hγ_lt)
  have hc_pos : 0 < c := div_pos (by positivity) (sub_pos.2 hγ_quad)
  refine ⟨γ, a, c, hγ_gt.le, hγ_lt, ha_pos, hc_pos, ?_⟩
  filter_upwards [eventually_poly_cond_ii hβ hd_pos hd_lt_two hγ_gt hγ_lt hγ_pos,
    eventually_poly_cond_iii hd_pos hγ_pos hγ_quad,
    eventually_poly_cond_iv hd_pos hdβ,
    eventually_poly_cond_v hβ hl hd_pos] with t h2 h3 h4 h5
  exact ⟨h2, h3, h4, h5⟩

/-- Exact necessary and sufficient characterization of the polynomial schedule exponents
`(l, d)` (`0 ≤ l`, `0 < d`) and Hessian damping parameter `β > 0` (`α > 0`) for the five
standing Lyapunov conditions to hold simultaneously. -/
theorem polynomial_lyapunov_conditions_iff {α β l d : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hl : 0 ≤ l) (hd : 0 < d) :
    (Tendsto (fun t : ℝ ↦ t ^ l * (1 / t ^ d)) atTop (𝓝 0) ∧
      ∃ γ a c : ℝ, α / 2 ≤ γ ∧ γ < α ∧ 0 < a ∧ 0 < c ∧
        ∀ᶠ t : ℝ in atTop,
          deriv (fun s : ℝ ↦ 1 / Real.sqrt (1 / s ^ d)) t ≤
              min (2 * γ - α -
                γ * β * deriv (fun s : ℝ ↦ 1 / s ^ d) t / (2 * (1 / t ^ d)))
                (α - γ * ((a + 1) / a)) ∧
            (2 * γ * (α - γ) + γ / c - 1) * (1 / t ^ d) -
                β * deriv (fun s : ℝ ↦ 1 / s ^ d) t ≤ 0 ∧
            2 * β * (1 / t ^ d) ^ 2 +
                (2 - γ * β * Real.sqrt (1 / t ^ d)) *
                  deriv (fun s : ℝ ↦ 1 / s ^ d) t ≤ 0 ∧
            (γ / a + 2 * (α - γ)) * β ^ 2 * Real.sqrt (1 / t ^ d) -
                3 * β ^ 2 * deriv (fun s : ℝ ↦ 1 / s ^ d) t / (2 * (1 / t ^ d)) -
                deriv (fun s : ℝ ↦ s ^ l) t ≤ β) ↔
      l < d ∧ ((1 < d ∧ d < 2) ∨ (d = 1 ∧ β < 1)) := by
  refine ⟨fun ⟨htend, γ, a, c, hγ_ge, _, ha, hc, hev⟩ ↦ ?_,
    fun ⟨hld, hdβ⟩ ↦ polynomial_lyapunov_conditions_of_valid hα hβ hl hld hdβ⟩
  refine ⟨tendsto_rpow_mul_inv_rpow_nhds_zero_iff.1 htend, ?_⟩
  have hγ_pos : 0 < γ := (half_pos hα).trans_le hγ_ge
  have hd_le_two : d ≤ 2 := by
    by_contra! hd_gt_two
    have hatTop : Tendsto (fun t : ℝ ↦ (d / 2) * t ^ (d / 2 - 1)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hd) (tendsto_rpow_atTop (by linarith : 0 < d / 2 - 1))
    have hev_gt := hatTop.eventually_gt_atTop (α - γ * ((a + 1) / a))
    have hev_le : ∀ᶠ t : ℝ in atTop,
        (d / 2) * t ^ (d / 2 - 1) ≤ α - γ * ((a + 1) / a) := by
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
      have hii := ht.1
      rw [(hasDerivAt_inv_sqrt_inv_rpow (d := d) ht_pos).2] at hii
      exact hii.trans (min_le_right _ _)
    obtain ⟨t, ht_gt, ht_le⟩ := (hev_gt.and hev_le).exists
    exact lt_irrefl _ (ht_gt.trans_le ht_le)
  have hd_ne_two : d ≠ 2 := by
    rintro rfl
    exact not_eventually_polynomial_lyapunov_at_d_eq_two hα β γ ha hc
      (hev.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hd_lt_two : d < 2 := lt_of_le_of_ne hd_le_two hd_ne_two
  have hd_ge_one : 1 ≤ d := by
    by_contra! hd_lt_one
    have hev_iv : ∀ᶠ t : ℝ in atTop,
        2 * β - d * (2 - γ * β * t ^ (-d / 2)) * t ^ (d - 1) ≤ 0 := by
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
      have hiv := ht.2.2.1
      rw [(hasDerivAt_inv_rpow_eps hd ht_pos).2.1, sqrt_inv_rpow_eq ht_pos.le] at hiv
      have ht2d_pos : 0 < t ^ (2 * d) := Real.rpow_pos_of_pos ht_pos (2 * d)
      have hmul := mul_nonpos_of_nonpos_of_nonneg hiv ht2d_pos.le
      have htd_sq : (1 / t ^ d) ^ 2 * t ^ (2 * d) = 1 := by
        have htd_ne : t ^ d ≠ 0 := (Real.rpow_pos_of_pos ht_pos d).ne'
        rw [show (2 : ℝ) * d = d * (2 : ℕ) by push_cast; ring,
          Real.rpow_mul ht_pos.le, Real.rpow_natCast]
        field_simp
      have hd1_mul : (-d / t ^ (d + 1)) * t ^ (2 * d) = -d * t ^ (d - 1) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos,
          show -(d + 1) + 2 * d = d - 1 by ring]
      have hident : (2 * β * (1 / t ^ d) ^ 2 +
          (2 - γ * β * t ^ (-d / 2)) * (-d / t ^ (d + 1))) * t ^ (2 * d) =
          2 * β - d * (2 - γ * β * t ^ (-d / 2)) * t ^ (d - 1) := by
        calc (2 * β * (1 / t ^ d) ^ 2 +
            (2 - γ * β * t ^ (-d / 2)) * (-d / t ^ (d + 1))) * t ^ (2 * d)
            = 2 * β * ((1 / t ^ d) ^ 2 * t ^ (2 * d)) +
                (2 - γ * β * t ^ (-d / 2)) * ((-d / t ^ (d + 1)) * t ^ (2 * d)) := by ring
          _ = 2 * β - d * (2 - γ * β * t ^ (-d / 2)) * t ^ (d - 1) := by
                rw [htd_sq, hd1_mul]; ring
      rwa [hident] at hmul
    have h1 : Tendsto (fun t : ℝ ↦ 2 - γ * β * t ^ (-d / 2)) atTop (𝓝 2) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).sub
          (tendsto_const_mul_rpow_of_neg (γ * β) (by linarith))
    have h2 : Tendsto (fun t : ℝ ↦ t ^ (d - 1)) atTop (𝓝 0) := by
      simpa only [one_mul] using tendsto_const_mul_rpow_of_neg 1 (by linarith : d - 1 < 0)
    have hprod : Tendsto (fun t : ℝ ↦ d * (2 - γ * β * t ^ (-d / 2)) * t ^ (d - 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := d)).mul h1).mul h2
    have htend_iv : Tendsto
        (fun t : ℝ ↦ 2 * β - d * (2 - γ * β * t ^ (-d / 2)) * t ^ (d - 1))
        atTop (𝓝 (2 * β)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := 2 * β)).sub hprod
    linarith [le_of_tendsto htend_iv hev_iv]
  rcases eq_or_lt_of_le hd_ge_one with h1 | hgt1
  · right
    subst h1
    refine ⟨rfl, ?_⟩
    by_contra! hβ_ge
    exact (not_eventually_polynomial_condition_iv_at_d_eq_one_of_one_le_beta hβ_ge hγ_pos).2
      (hev.mono fun _ h ↦ h.2.2.1)
  · exact Or.inl ⟨hgt1, hd_lt_two⟩

/-! ### 4. Section 4 (`L752–757`, `L797–804`): Polynomial Asymptotic Rate Conditions -/

private lemma tendsto_sqrt_inv_rpow_mul_exp_integral_atTop {α γ d t₁ : ℝ} (hγα : γ < α)
    (hd₂ : d < 2) (ht₁ : 0 < t₁) :
    Tendsto (fun t : ℝ ↦ Real.sqrt (1 / t ^ d) *
      Real.exp ((α - γ) * ∫ s in t₁..t, Real.sqrt (1 / s ^ d))) atTop atTop := by
  set p := 1 - d / 2
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hα_sub : 0 < α - γ := sub_pos.2 hγα
  set κ := (α - γ) / p
  have hκ_pos : 0 < κ := div_pos hα_sub hp_pos
  set N : ℕ := Nat.ceil (d / (2 * p))
  have hN_ge : d / (2 * p) ≤ (N : ℝ) := Nat.le_ceil _
  have hu_atTop : Tendsto (fun t : ℝ ↦ κ * t ^ p) atTop atTop :=
    Tendsto.const_mul_atTop hκ_pos (tendsto_rpow_atTop hp_pos)
  have hexp_pow : Tendsto (fun t : ℝ ↦ Real.exp (κ * t ^ p) / (κ * t ^ p) ^ N)
      atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop N).comp hu_atTop
  have hconst_pos : 0 < Real.exp (-κ * t₁ ^ p) * κ ^ (d / (2 * p)) :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hκ_pos _)
  have hscaled : Tendsto
      (fun t : ℝ ↦ (Real.exp (-κ * t₁ ^ p) * κ ^ (d / (2 * p))) *
        (Real.exp (κ * t ^ p) / (κ * t ^ p) ^ N))
      atTop atTop :=
    Tendsto.const_mul_atTop hconst_pos hexp_pow
  refine tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards [eventually_ge_atTop t₁, hu_atTop.eventually_ge_atTop 1] with t ht hu_ge1
  have ht_pos : 0 < t := ht₁.trans_le ht
  have hprim : ∀ s ∈ uIcc t₁ t,
      HasDerivAt (fun r : ℝ ↦ r ^ p / p) (Real.sqrt (1 / s ^ d)) s := by
    rw [uIcc_of_le ht]
    intro s hs
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    rw [sqrt_inv_rpow_eq hs_pos.le]
    convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs_pos.ne')).div_const p using 1
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hexp : p - 1 = -d / 2 := by simp only [p]; ring
    rw [hexp]
    field_simp
  have hint_cont : IntervalIntegrable (fun s : ℝ ↦ Real.sqrt (1 / s ^ d)) volume t₁ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ d) (Icc t₁ t) :=
      continuousOn_id.rpow_const fun s (hs : s ∈ Icc t₁ t) ↦
        Or.inl (ht₁.trans_le hs.1).ne'
    have hinv : ContinuousOn (fun s : ℝ ↦ (s ^ d)⁻¹) (Icc t₁ t) :=
      hpow.inv₀ fun s (hs : s ∈ Icc t₁ t) ↦
        (Real.rpow_pos_of_pos (ht₁.trans_le hs.1) d).ne'
    simpa only [one_div] using hinv.sqrt
  have hint_val : ∫ s in t₁..t, Real.sqrt (1 / s ^ d) = (t ^ p - t₁ ^ p) / p := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_cont]
    ring
  rw [hint_val]
  have hexp_arg : (α - γ) * ((t ^ p - t₁ ^ p) / p) = -κ * t₁ ^ p + κ * t ^ p := by
    simp only [κ]
    ring
  rw [hexp_arg, Real.exp_add]
  have hsqrt_t : Real.sqrt (1 / t ^ d) = κ ^ (d / (2 * p)) * (κ * t ^ p) ^ (-d / (2 * p)) := by
    rw [sqrt_inv_rpow_eq ht_pos.le, Real.mul_rpow hκ_pos.le (Real.rpow_nonneg ht_pos.le p),
      ← mul_assoc, ← Real.rpow_add hκ_pos, ← Real.rpow_mul ht_pos.le]
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have h1 : d / (2 * p) + -d / (2 * p) = 0 := by ring
    have h2 : p * (-d / (2 * p)) = -d / 2 := by field_simp
    rw [h1, Real.rpow_zero, one_mul, h2]
  rw [hsqrt_t]
  have hu_pos : 0 < κ * t ^ p := mul_pos hκ_pos (Real.rpow_pos_of_pos ht_pos p)
  have hneg_le : -(N : ℝ) ≤ -d / (2 * p) := by rw [neg_div]; linarith
  have hpow_le : (κ * t ^ p) ^ (-(N : ℝ)) ≤ (κ * t ^ p) ^ (-d / (2 * p)) :=
    Real.rpow_le_rpow_of_exponent_le hu_ge1 hneg_le
  have hdiv_eq : Real.exp (κ * t ^ p) / (κ * t ^ p) ^ N =
      (κ * t ^ p) ^ (-(N : ℝ)) * Real.exp (κ * t ^ p) := by
    rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast, div_eq_inv_mul]
  calc Real.exp (-κ * t₁ ^ p) * κ ^ (d / (2 * p)) *
        (Real.exp (κ * t ^ p) / (κ * t ^ p) ^ N)
      = (Real.exp (-κ * t₁ ^ p) * κ ^ (d / (2 * p)) * Real.exp (κ * t ^ p)) *
          (κ * t ^ p) ^ (-(N : ℝ)) := by rw [hdiv_eq]; ring
    _ ≤ (Real.exp (-κ * t₁ ^ p) * κ ^ (d / (2 * p)) * Real.exp (κ * t ^ p)) *
          (κ * t ^ p) ^ (-d / (2 * p)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = κ ^ (d / (2 * p)) * (κ * t ^ p) ^ (-d / (2 * p)) *
          (Real.exp (-κ * t₁ ^ p) * Real.exp (κ * t ^ p)) := by ring

/-- Verification of all six asymptotic rate conditions for `s ↦ s ^ l` and `s ↦ 1 / s ^ d`
whenever `γ < α`, `0 < d < 2`, `l < d`, and `0 < t₁`. -/
theorem polynomial_section4_conditions {α γ l d t₁ : ℝ} (hγα : γ < α) (hd₀ : 0 < d)
    (hd₂ : d < 2) (hld : l < d) (ht₁ : 0 < t₁) :
    Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s ^ l) t * (1 / t ^ d) ^ ((3 : ℝ) / 2))
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s ^ l) t / t ^ l) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.sqrt (1 / t ^ d) *
          Real.exp ((α - γ) * ∫ s in t₁..t, Real.sqrt (1 / s ^ d))) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ 1 / s ^ d) t / (1 / t ^ d) ^ ((3 : ℝ) / 2))
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s ^ l) t * Real.sqrt (1 / t ^ d))
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s ^ l) t / (t ^ l * Real.sqrt (1 / t ^ d)))
        atTop (𝓝 0) := by
  have hdlam_eq : ∀ t > 0, deriv (fun s : ℝ ↦ s ^ l) t = l * t ^ (l - 1) := fun t ht ↦
    (Real.hasDerivAt_rpow_const (p := l) (Or.inl ht.ne')).deriv
  refine ⟨?_, ?_, tendsto_sqrt_inv_rpow_mul_exp_integral_atTop hγα hd₂ ht₁, ?_, ?_, ?_⟩
  · refine (tendsto_const_mul_rpow_of_neg l (by linarith : l - 1 - 3 * d / 2 < 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    symm
    rw [hdlam_eq t ht, one_div_rpow_eq_rpow_neg ht.le d, ← Real.rpow_mul ht.le, mul_assoc,
      ← Real.rpow_add ht, show l - 1 + -d * (3 / 2) = l - 1 - 3 * d / 2 by ring]
  · have htend : Tendsto (fun t : ℝ ↦ l / t) atTop (𝓝 0) := by
      simpa only [zero_add] using tendsto_const_add_div_atTop 0 l
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    symm
    rw [hdlam_eq t ht, mul_div_assoc, ← Real.rpow_sub ht, show l - 1 - l = -1 by ring,
      Real.rpow_neg_one, div_eq_mul_inv]
  · refine (tendsto_const_mul_rpow_of_neg (-d) (by linarith : d / 2 - 1 < 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    symm
    rw [(hasDerivAt_inv_rpow_eps hd₀ ht).2.1, one_div_rpow_eq_rpow_neg ht.le d,
      ← Real.rpow_mul ht.le, div_eq_mul_inv (-d / t ^ (d + 1)), div_eq_mul_inv (-d),
      mul_assoc (-d), ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      show -(d + 1) + -(-d * (3 / 2)) = d / 2 - 1 by ring]
  · refine (tendsto_const_mul_rpow_of_neg l (by linarith : l - 1 - d / 2 < 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    symm
    rw [hdlam_eq t ht, sqrt_inv_rpow_eq ht.le, mul_assoc, ← Real.rpow_add ht,
      show l - 1 + -d / 2 = l - 1 - d / 2 by ring]
  · refine (tendsto_const_mul_rpow_of_neg l (by linarith : d / 2 - 1 < 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    symm
    rw [hdlam_eq t ht, sqrt_inv_rpow_eq ht.le, ← Real.rpow_add ht, mul_div_assoc,
      ← Real.rpow_sub ht, show l - 1 - (l + -d / 2) = d / 2 - 1 by ring]

end BoundaryAndCharacterization

/-! ### 5. Section 8 (`L1197–1271`): Concrete Nonsmooth Convex Objectives -/

section NonsmoothExamples

private lemma convex_epigraph_coe_of_convexOn (f : ℝ → ℝ) (hf : ConvexOn ℝ univ f) :
    Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  exact (hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))

/-! #### 5.1 Subsection 8.1 (`L1199–1219`): `Φ(x) = |x| + x² / 2` -/

/-- Nonsmooth strongly convex scalar objective `x ↦ |x| + x ^ 2 / 2` coerced into `EReal`. -/
def absAddHalfSq (x : ℝ) : EReal :=
  ((|x| + x ^ 2 / 2 : ℝ) : EReal)

/-- Unapplied definitional unfolding of `absAddHalfSq`. -/
theorem absAddHalfSq_def :
    absAddHalfSq = fun x : ℝ ↦ ((|x| + x ^ 2 / 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem absAddHalfSq_apply (x : ℝ) :
    absAddHalfSq x = ((|x| + x ^ 2 / 2 : ℝ) : EReal) := by rfl

/-- Properness of `absAddHalfSq`. -/
theorem isProper_absAddHalfSq : IsProper absAddHalfSq :=
  isProper_coe (fun x : ℝ ↦ |x| + x ^ 2 / 2)

/-- Convexity of the real epigraph of `absAddHalfSq`. -/
theorem convex_epigraph_absAddHalfSq :
    Convex ℝ {p : ℝ × ℝ | absAddHalfSq p.1 ≤ p.2} := by
  simpa only [absAddHalfSq_apply] using
    convex_epigraph_coe_of_convexOn (fun x : ℝ ↦ |x| + x ^ 2 / 2)
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
          calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
            _ = a * |x| + b * |y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        have hb_eq : b = 1 - a := by linarith
        have hsq : (a * x + b * y) ^ 2 / 2 ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
          rw [hb_eq]
          have h1a : 0 ≤ 1 - a := by linarith
          have hdiff : a * (x ^ 2 / 2) + (1 - a) * (y ^ 2 / 2) -
              (a * x + (1 - a) * y) ^ 2 / 2 = a * (1 - a) * (x - y) ^ 2 / 2 := by ring
          linarith [show 0 ≤ a * (1 - a) * (x - y) ^ 2 / 2 by positivity]
        linarith⟩

/-- Lower semicontinuity of `absAddHalfSq`. -/
theorem lowerSemicontinuous_absAddHalfSq : LowerSemicontinuous absAddHalfSq :=
  (continuous_coe_real_ereal.comp
    (by fun_prop : Continuous fun x : ℝ ↦ |x| + x ^ 2 / 2)).lowerSemicontinuous

/-- Non-differentiability of `x ↦ |x| + x ^ 2 / 2` at the origin `x = 0`. -/
theorem not_differentiableAt_absAddHalfSq_zero :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x| + x ^ 2 / 2) 0 := by
  set f : ℝ → ℝ := fun x ↦ |x| + x ^ 2 / 2
  intro hdiff
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)
  have hleft : HasDerivWithinAt f (-1) (Iic 0) 0 := by
    have hg := ((hasDerivAt_id (0 : ℝ)).neg.add hsq).hasDerivWithinAt (s := Iic 0)
    rw [show -(1 : ℝ) + 0 = -1 by norm_num] at hg
    exact hg.congr (fun x (hx : x ≤ 0) ↦ by simp [f, abs_of_nonpos hx]) (by simp [f])
  have hright : HasDerivWithinAt f 1 (Ici 0) 0 := by
    have hg := ((hasDerivAt_id (0 : ℝ)).add hsq).hasDerivWithinAt (s := Ici 0)
    rw [show (1 : ℝ) + 0 = 1 by norm_num] at hg
    exact hg.congr (fun x (hx : 0 ≤ x) ↦ by simp [f, abs_of_nonneg hx]) (by simp [f])
  have hd0 : deriv f 0 = -1 :=
    (uniqueDiffOn_Iic 0 0 Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hleft
  have hd1 : deriv f 0 = 1 :=
    (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hright
  linarith

/-- The set of global minimizers of `absAddHalfSq` is `{0}`. -/
theorem setOf_isMinOn_absAddHalfSq :
    {x : ℝ | IsMinOn absAddHalfSq univ x} = {0} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff, isMinOn_univ_iff, absAddHalfSq_apply,
    EReal.coe_le_coe_iff]
  refine ⟨fun h ↦ ?_, fun hx y ↦ ?_⟩
  · have h0 := h 0
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at h0
    have habs : |x| ≤ 0 := le_trans (le_add_of_nonneg_right (by positivity)) h0
    exact abs_nonpos_iff.1 habs
  · subst hx
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero]
    positivity

/-- Optimal value `optValue absAddHalfSq = 0`. -/
theorem optValue_absAddHalfSq : optValue absAddHalfSq = 0 := by
  have hmin0 : IsMinOn absAddHalfSq univ (0 : ℝ) := by
    have hmem : (0 : ℝ) ∈ {x : ℝ | IsMinOn absAddHalfSq univ x} := by
      rw [setOf_isMinOn_absAddHalfSq]
      exact mem_singleton 0
    exact hmem
  rw [(optValue_eq_toReal_of_isMinOn isProper_absAddHalfSq hmin0).1, absAddHalfSq_apply]
  norm_num

/-- Minimal-norm global minimizer `minNormMinimizer absAddHalfSq = 0`. -/
theorem minNormMinimizer_absAddHalfSq : minNormMinimizer absAddHalfSq = 0 := by
  have hmin0 : IsMinOn absAddHalfSq univ (0 : ℝ) := by
    have hmem : (0 : ℝ) ∈ {x : ℝ | IsMinOn absAddHalfSq univ x} := by
      rw [setOf_isMinOn_absAddHalfSq]
      exact mem_singleton 0
    exact hmem
  exact (eq_minNormMinimizer_of_isMinOn_of_norm_le convex_epigraph_absAddHalfSq
    lowerSemicontinuous_absAddHalfSq ⟨0, hmin0⟩ hmin0 (by simp)).symm

/-! #### 5.2 Subsection 8.2 (`L1221–1270`): Piecewise Deadzone Objective on `ℝ` -/

/-- Piecewise nonsmooth convex deadzone objective vanishing on `[-1, 1]` and growing linearly as
`|x - 1|` for `x > 1` and `|x + 1|` for `x < -1`. -/
def deadzoneObjective (x : ℝ) : EReal :=
  ((if 1 < x then |x - 1| else if x ∈ Icc (-1 : ℝ) 1 then 0 else |x + 1| : ℝ) : EReal)

/-- Unapplied definitional unfolding of `deadzoneObjective`. -/
theorem deadzoneObjective_def :
    deadzoneObjective = fun x : ℝ ↦
      ((if 1 < x then |x - 1| else if x ∈ Icc (-1 : ℝ) 1 then 0 else |x + 1| : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem deadzoneObjective_apply (x : ℝ) :
    deadzoneObjective x =
      ((if 1 < x then |x - 1| else if x ∈ Icc (-1 : ℝ) 1 then 0 else |x + 1| : ℝ) : EReal) := by
  rfl

/-- Closed-form hinge representation `deadzoneObjective x = ((max (|x| - 1) 0 : ℝ) : EReal)`. -/
theorem deadzoneObjective_eq_max (x : ℝ) :
    deadzoneObjective x = ((max (|x| - 1) 0 : ℝ) : EReal) := by
  rw [deadzoneObjective_apply]
  congr 1
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.2 h1), abs_of_pos (zero_lt_one.trans h1),
      max_eq_left (by linarith)]
  · have habs : |x| ≤ 1 := abs_le.2 h2
    rw [max_eq_right (by linarith)]
  · have hx_lt : x < -1 := by
      by_contra! hge
      exact h2 ⟨hge, le_of_not_gt h1⟩
    rw [abs_of_neg (by linarith : x + 1 < 0), abs_of_neg (by linarith : x < 0),
      max_eq_left (by linarith)]
    ring

/-- Properness of `deadzoneObjective`. -/
theorem isProper_deadzoneObjective : IsProper deadzoneObjective :=
  isProper_coe (fun x : ℝ ↦
    if 1 < x then |x - 1| else if x ∈ Icc (-1 : ℝ) 1 then 0 else |x + 1|)

/-- Convexity of the real epigraph of `deadzoneObjective`. -/
theorem convex_epigraph_deadzoneObjective :
    Convex ℝ {p : ℝ × ℝ | deadzoneObjective p.1 ≤ p.2} := by
  simpa only [deadzoneObjective_eq_max] using
    convex_epigraph_coe_of_convexOn (fun x : ℝ ↦ max (|x| - 1) 0)
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        refine max_le ?_ (by positivity)
        have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
          calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
            _ = a * |x| + b * |y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        have hx_le : |x| - 1 ≤ max (|x| - 1) 0 := le_max_left _ _
        have hy_le : |y| - 1 ≤ max (|y| - 1) 0 := le_max_left _ _
        calc |a * x + b * y| - 1
            ≤ a * |x| + b * |y| - (a + b) * 1 := by rw [hab]; linarith
          _ = a * (|x| - 1) + b * (|y| - 1) := by ring
          _ ≤ a * max (|x| - 1) 0 + b * max (|y| - 1) 0 :=
              add_le_add (mul_le_mul_of_nonneg_left hx_le ha)
                (mul_le_mul_of_nonneg_left hy_le hb)⟩

/-- Lower semicontinuity of `deadzoneObjective`. -/
theorem lowerSemicontinuous_deadzoneObjective : LowerSemicontinuous deadzoneObjective := by
  have heq : deadzoneObjective = fun x : ℝ ↦ ((max (|x| - 1) 0 : ℝ) : EReal) :=
    funext deadzoneObjective_eq_max
  rw [heq]
  exact (continuous_coe_real_ereal.comp
    (by fun_prop : Continuous fun x : ℝ ↦ max (|x| - 1) 0)).lowerSemicontinuous

/-- Non-differentiability of `x ↦ max (|x| - 1) 0` at the boundary kink `x = 1`. -/
theorem not_differentiableAt_deadzoneObjective_one :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ max (|x| - 1) 0) 1 := by
  set f : ℝ → ℝ := fun x ↦ max (|x| - 1) 0
  intro hdiff
  have hleft : HasDerivWithinAt f 0 (Iic 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with x hx_gt hx_le
      have habs : |x| ≤ 1 := abs_le.2 ⟨hx_gt.le, hx_le⟩
      exact max_eq_right (by linarith)
    · simp [f]
  have hright : HasDerivWithinAt f 1 (Ici 1) 1 := by
    have hg : HasDerivAt (fun x : ℝ ↦ x - 1) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).sub_const 1
    exact hg.hasDerivWithinAt.congr
      (fun x (hx : 1 ≤ x) ↦ by
        simp only [f, abs_of_nonneg (zero_le_one.trans hx), max_eq_left (sub_nonneg.2 hx)])
      (by simp [f])
  have hd0 : deriv f 1 = 0 :=
    (uniqueDiffOn_Iic 1 1 Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hleft
  have hd1 : deriv f 1 = 1 :=
    (uniqueDiffOn_Ici 1 1 Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hright
  linarith

/-- The set of global minimizers of `deadzoneObjective` is the closed interval `[-1, 1]`. -/
theorem setOf_isMinOn_deadzoneObjective :
    {x : ℝ | IsMinOn deadzoneObjective univ x} = Icc (-1 : ℝ) 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc, isMinOn_univ_iff, deadzoneObjective_eq_max,
    EReal.coe_le_coe_iff]
  refine ⟨fun h ↦ ?_, fun hx y ↦ ?_⟩
  · have h0 := h 0
    have hrhs : max (|(0 : ℝ)| - 1) 0 = 0 := by norm_num
    rw [hrhs] at h0
    exact abs_le.1 (by linarith [le_max_left (|x| - 1) 0])
  · have habs : |x| ≤ 1 := abs_le.2 hx
    rw [max_eq_right (by linarith)]
    exact le_max_right _ _

/-- Optimal value `optValue deadzoneObjective = 0`. -/
theorem optValue_deadzoneObjective : optValue deadzoneObjective = 0 := by
  have hmin0 : IsMinOn deadzoneObjective univ (0 : ℝ) := by
    have hmem : (0 : ℝ) ∈ {x : ℝ | IsMinOn deadzoneObjective univ x} := by
      rw [setOf_isMinOn_deadzoneObjective]
      exact ⟨by norm_num, by norm_num⟩
    exact hmem
  rw [(optValue_eq_toReal_of_isMinOn isProper_deadzoneObjective hmin0).1,
    deadzoneObjective_eq_max]
  norm_num

/-- Minimal-norm global minimizer `minNormMinimizer deadzoneObjective = 0`, selecting `0` out of
the continuum `[-1, 1]` of global minimizers. -/
theorem minNormMinimizer_deadzoneObjective : minNormMinimizer deadzoneObjective = 0 := by
  have hmin0 : IsMinOn deadzoneObjective univ (0 : ℝ) := by
    have hmem : (0 : ℝ) ∈ {x : ℝ | IsMinOn deadzoneObjective univ x} := by
      rw [setOf_isMinOn_deadzoneObjective]
      exact ⟨by norm_num, by norm_num⟩
    exact hmem
  exact (eq_minNormMinimizer_of_isMinOn_of_norm_le convex_epigraph_deadzoneObjective
    lowerSemicontinuous_deadzoneObjective ⟨0, hmin0⟩ hmin0 (by simp)).symm

end NonsmoothExamples

end Papers.arxiv_2303_09980

end

end

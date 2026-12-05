module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2307_00596.PotentialNormalForm

/-!
# Mie–Lennard–Jones Potentials, Potential Well, and Taylor Invariant Asymptotics

Formalization of the Mie–Lennard–Jones (MLJ) molecular pair potential `\Phi_{nm}` and its
dimensionless reduced form `g_{nm}`, their strict global potential-well minimum and higher
derivatives, their `\lambda`-normal form `V_{nm}` in closed form, and the hard-core `O(1 / n)`
convergence of the normalized Taylor invariants `k_{nm, j}` to `1` from Giancarlo Benettin,
Giuseppe Orsatti, and Antonio Ponno, *On the role of the integrable Toda model in one-dimensional
molecular dynamics* (`arXiv:2307.00596v1`), Sections 1, 2.1, and 2.2.

## Main declarations

- **MLJ potentials and well geometry**: `mljPotential`, `mljReducedPotential`,
  `mljPotential_eq_scaleReduced`, `mljReducedPotential_one`, `mljPotential_apply_eq`,
  `analyticAt_mljReducedPotential`, `analyticAt_mljPotential`,
  `iteratedDeriv_mljReducedPotential`, `deriv_mljPotential_eq_zero`,
  `iteratedDeriv_two_mljPotential`, `iteratedDeriv_three_mljPotential`,
  `isGenericMinimumAt_mljReducedPotential`, `isGenericMinimumAt_mljPotential`,
  `neg_one_le_mljReducedPotential`, `mljReducedPotential_eq_neg_one_iff`,
  `neg_le_mljPotential`, `mljPotential_eq_neg_iff`,
  `mlj_tilf2_printed_omits_lambda_counterexample`.
- **MLJ normal form and invariant asymptotics**: `mljNormalForm`, `lambdaNormalForm_mljPotential`,
  `potentialInvariantCoeff_mljPotential_eq_reduced`, `isLambdaNormalForm_mljNormalForm`,
  `analyticAt_mljNormalForm`, `potentialInvariantCoeff_mljReducedPotential_eq`,
  `potentialInvariantCoeff_mljPotential`,
  `potentialInvariantCoeff_mljReducedPotential_sub_one_isBigO`,
  `potentialInvariantCoeff_mljPotential_sub_one_isBigO`,
  `tendsto_potentialInvariantCoeff_mljReducedPotential`,
  `tendsto_potentialInvariantCoeff_mljPotential`, `mljNormalForm_eq_closedForm`,
  `lambdaNormalForm_mljPotential_eq_closedForm`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 1 & 2.1: `mljPotential`,
  `mljReducedPotential`, `isGenericMinimumAt_mljPotential`, `neg_le_mljPotential`,
  `mljPotential_eq_neg_iff`, `mlj_tilf2_printed_omits_lambda_counterexample`.
- Section 2.2 Proposition:
  `mljNormalForm`, `potentialInvariantCoeff_mljPotential`,
  `potentialInvariantCoeff_mljPotential_sub_one_isBigO`, `mljNormalForm_eq_closedForm`.

## Formalization Notes

Section 2.1 Eq. `(9)` omits `\lambda`, giving third derivative `1` rather
than `\lambda = -2` at `0` on the `12`–`6` MLJ potential
(`mlj_tilf2_printed_omits_lambda_counterexample`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

/-! ### 1. Mie–Lennard–Jones Potentials, Derivatives, and Potential Well -/

section MLJPotential

/-- The Mie–Lennard–Jones (MLJ) interparticle pair potential
`\Phi_{nm}(r) = \frac{\varepsilon_0}{n - m} [m (a / r)^n - n (a / r)^m]`. -/
noncomputable def mljPotential (ε₀ a : ℝ) (n m : ℕ) (r : ℝ) : ℝ :=
  ε₀ / ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * (a / r) ^ n - (n : ℝ) * (a / r) ^ m)

theorem mljPotential_def (ε₀ a : ℝ) (n m : ℕ) (r : ℝ) : mljPotential ε₀ a n m r =
    ε₀ / ((n : ℝ) - (m : ℝ)) * ((m : ℝ) * (a / r) ^ n - (n : ℝ) * (a / r) ^ m) := by rfl

/-- Dimensionless reduced Mie–Lennard–Jones potential
`g_{nm}(\rho) = \frac{1}{n - m} (m \rho^{-n} - n \rho^{-m})`. -/
noncomputable def mljReducedPotential (n m : ℕ) (ρ : ℝ) : ℝ :=
  ((m : ℝ) * ρ ^ (-(n : ℤ)) - (n : ℝ) * ρ ^ (-(m : ℤ))) / ((n : ℝ) - (m : ℝ))

theorem mljReducedPotential_def (n m : ℕ) (ρ : ℝ) : mljReducedPotential n m ρ =
    ((m : ℝ) * ρ ^ (-(n : ℤ)) - (n : ℝ) * ρ ^ (-(m : ℤ))) / ((n : ℝ) - (m : ℝ)) := by rfl

/-- Scale reduction `\Phi_{nm}(r) = \varepsilon_0 g_{nm}(r / a)`. -/
theorem mljPotential_eq_scaleReduced (ε₀ a : ℝ) (n m : ℕ) (r : ℝ) :
    mljPotential ε₀ a n m r = ε₀ * mljReducedPotential n m (r / a) := by
  have hzpow (k : ℕ) : (r / a) ^ (-(k : ℤ)) = (a / r) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  rw [mljPotential_def, mljReducedPotential_def, hzpow n, hzpow m]; ring

private lemma sub_natCast_ne_zero_of_ne {n m : ℕ} (hmn : m ≠ n) : (n : ℝ) - (m : ℝ) ≠ 0 :=
  sub_ne_zero.mpr (mod_cast hmn.symm)

/-- At `\rho = 1`, `g_{nm}(1) = -1` whenever `m \ne n`. -/
theorem mljReducedPotential_one {n m : ℕ} (hmn : m ≠ n) : mljReducedPotential n m 1 = -1 := by
  have hsub := sub_natCast_ne_zero_of_ne hmn
  rw [mljReducedPotential_def, one_zpow, one_zpow]; field_simp [hsub]; ring

/-- Potential-well depth `\Phi_{nm}(a) = -\varepsilon_0` (`a \ne 0`, `m \ne n`). -/
theorem mljPotential_apply_eq (ε₀ : ℝ) {a : ℝ} (ha : a ≠ 0) {n m : ℕ} (hmn : m ≠ n) :
    mljPotential ε₀ a n m a = -ε₀ := by
  rw [mljPotential_eq_scaleReduced, div_self ha, mljReducedPotential_one hmn, mul_neg_one]

/-- `mljReducedPotential n m` is real-analytic at every `\rho > 0`. -/
theorem analyticAt_mljReducedPotential (n m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    AnalyticAt ℝ (mljReducedPotential n m) ρ := by
  unfold mljReducedPotential
  exact ((analyticAt_const.mul (analyticAt_id.zpow hρ.ne')).sub
    (analyticAt_const.mul (analyticAt_id.zpow hρ.ne'))).div_const

/-- `mljPotential \varepsilon_0 a n m` is real-analytic at every `r > 0` when `a > 0`. -/
theorem analyticAt_mljPotential (ε₀ : ℝ) (n m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    AnalyticAt ℝ (mljPotential ε₀ a n m) r := by
  rw [funext (mljPotential_eq_scaleReduced ε₀ a n m)]
  exact analyticAt_const.mul ((analyticAt_mljReducedPotential n m (div_pos hr ha)).fun_comp_of_eq
    (analyticAt_id.div_const : AnalyticAt ℝ (fun t : ℝ ↦ t / a) r) rfl)

/-- `mljReducedPotential n m` is differentiable at every `\rho > 0`. -/
theorem differentiableAt_mljReducedPotential (n m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    DifferentiableAt ℝ (mljReducedPotential n m) ρ :=
  (analyticAt_mljReducedPotential n m hρ).differentiableAt

/-- `mljPotential \varepsilon_0 a n m` is differentiable at every `r > 0` when `a > 0`. -/
theorem differentiableAt_mljPotential (ε₀ : ℝ) (n m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    DifferentiableAt ℝ (mljPotential ε₀ a n m) r :=
  (analyticAt_mljPotential ε₀ n m ha hr).differentiableAt

private lemma prod_range_add_one_eq_prod_Icc (k d : ℕ) :
    (∏ i ∈ Finset.range d, ((k : ℝ) + ((i + 1 : ℕ) : ℝ))) =
      ∏ i ∈ Finset.Icc 1 d, ((k : ℝ) + i) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 d)]

private lemma prod_range_neg_sub_eq {k j : ℕ} (hj : 1 ≤ j) :
    (∏ i ∈ Finset.range j, (-(k : ℝ) - i)) =
      (-1) ^ j * (k : ℝ) * ∏ i ∈ Finset.Icc 1 (j - 1), ((k : ℝ) + i) := by
  have hneg : (∏ i ∈ Finset.range j, (-(k : ℝ) - i)) =
      (-1) ^ j * ∏ i ∈ Finset.range j, ((k : ℝ) + i) := by
    have hfac : ∀ i : ℕ, -(k : ℝ) - i = (-1 : ℝ) * ((k : ℝ) + i) := fun _ ↦ by ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hneg, Nat.add_sub_cancel, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    prod_range_add_one_eq_prod_Icc k d]; ring

/-- `j`-th derivative (`j \ge 1`) of `mljReducedPotential n m` at any `\rho > 0`. -/
theorem iteratedDeriv_mljReducedPotential (n m : ℕ) {j : ℕ} (hj : 1 ≤ j) {ρ : ℝ} (hρ : 0 < ρ) :
    iteratedDeriv j (mljReducedPotential n m) ρ = (-1) ^ j * (m : ℝ) * (n : ℝ) *
      ((∏ k ∈ Finset.Icc 1 (j - 1), ((n : ℝ) + k)) * ρ ^ (-(n : ℤ) - j) -
        (∏ k ∈ Finset.Icc 1 (j - 1), ((m : ℝ) + k)) * ρ ^ (-(m : ℤ) - j)) / ((n : ℝ) - m) := by
  have cd1 : ContDiffAt ℝ j (fun t : ℝ ↦ (m : ℝ) * t ^ (-(n : ℤ))) ρ :=
    (analyticAt_const.mul (analyticAt_id.zpow hρ.ne')).contDiffAt
  have cd2 : ContDiffAt ℝ j (fun t : ℝ ↦ (n : ℝ) * t ^ (-(m : ℤ))) ρ :=
    (analyticAt_const.mul (analyticAt_id.zpow hρ.ne')).contDiffAt
  rw [show mljReducedPotential n m = fun t : ℝ ↦
      ((n : ℝ) - m)⁻¹ * ((m : ℝ) * t ^ (-(n : ℤ)) - (n : ℝ) * t ^ (-(m : ℤ))) by
    ext t; rw [mljReducedPotential_def, div_eq_inv_mul], iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub cd1 cd2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iter_deriv_zpow, iter_deriv_zpow]
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [prod_range_neg_sub_eq hj, prod_range_neg_sub_eq hj]; ring

/-- First derivative of `mljReducedPotential n m` at any `\rho > 0`. -/
theorem deriv_mljReducedPotential (n m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (mljReducedPotential n m) ρ =
      (m : ℝ) * (n : ℝ) / ((n : ℝ) - m) * (ρ ^ (-(m : ℤ) - 1) - ρ ^ (-(n : ℤ) - 1)) := by
  rw [← iteratedDeriv_one, iteratedDeriv_mljReducedPotential n m le_rfl hρ,
    show Finset.Icc 1 (1 - 1) = (∅ : Finset ℕ) by decide, Finset.prod_empty, pow_one, Nat.cast_one]
  ring

/-- Rising-product formula for `g_{nm}^{(j)}(1)` (`j \ge 1`). -/
theorem iteratedDeriv_mljReducedPotential_one (n m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (mljReducedPotential n m) 1 = (-1) ^ j * (m : ℝ) * (n : ℝ) *
      ((∏ k ∈ Finset.Icc 1 (j - 1), ((n : ℝ) + k)) -
        (∏ k ∈ Finset.Icc 1 (j - 1), ((m : ℝ) + k))) / ((n : ℝ) - m) := by
  rw [iteratedDeriv_mljReducedPotential n m hj zero_lt_one, one_zpow, one_zpow, mul_one, mul_one]

@[simp]
theorem deriv_mljReducedPotential_one (n m : ℕ) : deriv (mljReducedPotential n m) 1 = 0 := by
  rw [deriv_mljReducedPotential n m zero_lt_one, one_zpow, one_zpow, sub_self, mul_zero]

/-- Zero-pressure equilibrium condition `\Phi_{nm}'(a) = 0` (`a \ne 0`). -/
theorem deriv_mljPotential_eq_zero (ε₀ : ℝ) {a : ℝ} (ha : a ≠ 0) (n m : ℕ) :
    deriv (mljPotential ε₀ a n m) a = 0 := by
  rw [← iteratedDeriv_one, funext (mljPotential_eq_scaleReduced ε₀ a n m),
    iteratedDeriv_scaleReduced, div_self ha, iteratedDeriv_one, deriv_mljReducedPotential_one,
    mul_zero]

/-- Second derivative `g_{nm}''(1) = m n` (`m \ne n`). -/
theorem iteratedDeriv_two_mljReducedPotential_one {n m : ℕ} (hmn : m ≠ n) :
    iteratedDeriv 2 (mljReducedPotential n m) 1 = (m : ℝ) * (n : ℝ) := by
  have hsub := sub_natCast_ne_zero_of_ne hmn
  rw [iteratedDeriv_mljReducedPotential_one n m (by decide)]
  simp only [show (2 - 1 : ℕ) = 1 from rfl, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one]
  field_simp [hsub]; ring

/-- Second derivative `\Phi_{nm}''(a) = \varepsilon_0 m n / a^2` (`a \ne 0`, `m \ne n`). -/
theorem iteratedDeriv_two_mljPotential (ε₀ : ℝ) {a : ℝ} (ha : a ≠ 0) {n m : ℕ} (hmn : m ≠ n) :
    iteratedDeriv 2 (mljPotential ε₀ a n m) a = ε₀ * (m : ℝ) * (n : ℝ) / a ^ 2 := by
  rw [funext (mljPotential_eq_scaleReduced ε₀ a n m), iteratedDeriv_scaleReduced, div_self ha,
    iteratedDeriv_two_mljReducedPotential_one hmn]; field_simp [ha]

/-- Third derivative `g_{nm}'''(1) = - m n (n + m + 3)` (`m \ne n`). -/
theorem iteratedDeriv_three_mljReducedPotential_one {n m : ℕ} (hmn : m ≠ n) :
    iteratedDeriv 3 (mljReducedPotential n m) 1 = -(m : ℝ) * (n : ℝ) * ((n : ℝ) + m + 3) := by
  have hsub := sub_natCast_ne_zero_of_ne hmn
  rw [iteratedDeriv_mljReducedPotential_one n m (by decide),
    show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  push_cast; field_simp [hsub]; ring

/-- Third derivative `\Phi_{nm}'''(a) = -\varepsilon_0 m n (n + m + 3) / a^3`. -/
theorem iteratedDeriv_three_mljPotential (ε₀ : ℝ) {a : ℝ} (ha : a ≠ 0) {n m : ℕ} (hmn : m ≠ n) :
    iteratedDeriv 3 (mljPotential ε₀ a n m) a =
      -ε₀ * (m : ℝ) * (n : ℝ) * ((n : ℝ) + m + 3) / a ^ 3 := by
  rw [funext (mljPotential_eq_scaleReduced ε₀ a n m), iteratedDeriv_scaleReduced, div_self ha,
    iteratedDeriv_three_mljReducedPotential_one hmn]; field_simp [ha]

/-- `mljReducedPotential n m` has a generic minimum at `1` whenever `0 < m < n`. -/
theorem isGenericMinimumAt_mljReducedPotential {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    IsGenericMinimumAt (mljReducedPotential n m) 1 := by
  have hn := hm.trans hmn; rw [isGenericMinimumAt_iff]
  refine ⟨analyticAt_mljReducedPotential n m zero_lt_one, deriv_mljReducedPotential_one n m,
    by rw [iteratedDeriv_two_mljReducedPotential_one hmn.ne]; positivity, ?_⟩
  rw [iteratedDeriv_three_mljReducedPotential_one hmn.ne]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)) (by positivity)

/-- `mljPotential \varepsilon_0 a n m` has a generic minimum at `a` (`0 < \varepsilon_0`, `0 < a`,
`0 < m < n`). -/
theorem isGenericMinimumAt_mljPotential {ε₀ a : ℝ} (hε₀ : 0 < ε₀) (ha : 0 < a)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) : IsGenericMinimumAt (mljPotential ε₀ a n m) a := by
  have hn := hm.trans hmn; rw [isGenericMinimumAt_iff]
  refine ⟨analyticAt_mljPotential ε₀ n m ha ha, deriv_mljPotential_eq_zero ε₀ ha.ne' n m,
    by rw [iteratedDeriv_two_mljPotential ε₀ ha.ne' hmn.ne]; positivity, ?_⟩
  rw [iteratedDeriv_three_mljPotential ε₀ ha.ne' hmn.ne]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε₀.ne')
    (by positivity)) (by positivity)) (by positivity)) (pow_ne_zero 3 ha.ne')

private lemma neg_one_lt_mljReducedPotential_of_ne {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) : -1 < mljReducedPotential n m ρ := by
  have hn : 0 < n := hm.trans hmn
  have hsub : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have hcoef : 0 < (m : ℝ) * (n : ℝ) / ((n : ℝ) - m) := by positivity
  have hexp : -(n : ℤ) - 1 < -(m : ℤ) - 1 := by omega
  rcases lt_or_gt_of_ne hρ1 with hlt | hgt
  · have hcont : ContinuousOn (mljReducedPotential n m) (Icc ρ 1) := fun x hx ↦
      (differentiableAt_mljReducedPotential n m (hρ.trans_le hx.1)).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn (mljReducedPotential n m) (Icc ρ 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc ρ 1) hcont ?_
      rw [interior_Icc]; intro x hx; rw [deriv_mljReducedPotential n m (hρ.trans hx.1)]
      exact mul_neg_of_pos_of_neg hcoef
        (sub_neg.mpr (zpow_lt_zpow_right_of_lt_one₀ (hρ.trans hx.1) hx.2 hexp))
    rw [← mljReducedPotential_one hmn.ne]
    exact hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · have hcont : ContinuousOn (mljReducedPotential n m) (Icc 1 ρ) := fun x hx ↦
      (differentiableAt_mljReducedPotential n m
        (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (mljReducedPotential n m) (Icc 1 ρ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 1 ρ) hcont ?_
      rw [interior_Icc]; intro x hx; rw [deriv_mljReducedPotential n m (zero_lt_one.trans hx.1)]
      exact mul_pos hcoef (sub_pos.mpr (zpow_lt_zpow_right₀ hx.1 hexp))
    rw [← mljReducedPotential_one hmn.ne]
    exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

/-- Global potential-well lower bound `-1 \le g_{nm}(\rho)` on `(0, \infty)` (`0 < m < n`). -/
theorem neg_one_le_mljReducedPotential {n m : ℕ} (hm : 0 < m) (hmn : m < n) {ρ : ℝ} (hρ : 0 < ρ) :
    -1 ≤ mljReducedPotential n m ρ := by
  rcases eq_or_ne ρ 1 with rfl | hne
  · rw [mljReducedPotential_one hmn.ne]
  · exact (neg_one_lt_mljReducedPotential_of_ne hm hmn hρ hne).le

/-- `\rho = 1` is the unique global minimizer of `g_{nm}` on `(0, \infty)` (`0 < m < n`). -/
theorem mljReducedPotential_eq_neg_one_iff {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {ρ : ℝ} (hρ : 0 < ρ) : mljReducedPotential n m ρ = -1 ↔ ρ = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ mljReducedPotential_one hmn.ne⟩
  by_contra hne; exact (neg_one_lt_mljReducedPotential_of_ne hm hmn hρ hne).ne' heq

/-- Global potential-well lower bound `-\varepsilon_0 \le \Phi_{nm}(r)` on `(0, \infty)`. -/
theorem neg_le_mljPotential {ε₀ a : ℝ} (hε₀ : 0 < ε₀) (ha : 0 < a)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : ℝ} (hr : 0 < r) :
    -ε₀ ≤ mljPotential ε₀ a n m r := by
  rw [mljPotential_eq_scaleReduced]
  have hle := neg_one_le_mljReducedPotential hm hmn (div_pos hr ha); nlinarith

/-- `r = a` is the unique global minimizer of `\Phi_{nm}` on `(0, \infty)`. -/
theorem mljPotential_eq_neg_iff {ε₀ a : ℝ} (hε₀ : 0 < ε₀) (ha : 0 < a)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : ℝ} (hr : 0 < r) :
    mljPotential ε₀ a n m r = -ε₀ ↔ r = a := by
  rw [mljPotential_eq_scaleReduced]
  have hmul : ε₀ * mljReducedPotential n m (r / a) = -ε₀ ↔ mljReducedPotential n m (r / a) = -1 :=
    ⟨fun h ↦ mul_left_cancel₀ hε₀.ne' (by linarith), fun h ↦ by rw [h, mul_neg_one]⟩
  rw [hmul, mljReducedPotential_eq_neg_one_iff hm hmn (div_pos hr ha), div_eq_one_iff_eq ha.ne']

/-- Concrete `12`–`6` MLJ witness showing the `\lambda`-free scale-reduced formula has third
derivative `1 ≠ -2` at `0`, whereas `lambdaNormalForm (-2) (mljPotential 1 1 12 6) 1` has third
derivative `-2`. -/
theorem mlj_tilf2_printed_omits_lambda_counterexample :
    IsGenericMinimumAt (mljPotential 1 1 12 6) 1 ∧ mljReducedPotential 12 6 1 = -1 ∧
      iteratedDeriv 3 (lambdaNormalForm (-2) (mljPotential 1 1 12 6) 1) 0 = -2 ∧
      iteratedDeriv 3 (fun ξ ↦
        (mljReducedPotential 12 6
            (1 + iteratedDeriv 2 (mljReducedPotential 12 6) 1 * ξ /
              iteratedDeriv 3 (mljReducedPotential 12 6) 1) + 1) /
          ((iteratedDeriv 2 (mljReducedPotential 12 6) 1) ^ 3 /
            (iteratedDeriv 3 (mljReducedPotential 12 6) 1) ^ 2)) 0 = 1 := by
  have hf := isGenericMinimumAt_mljPotential zero_lt_one zero_lt_one
    (n := 12) (m := 6) (by decide) (by decide)
  have hg1 : mljReducedPotential 12 6 1 = -1 := mljReducedPotential_one (by decide)
  have hg := isGenericMinimumAt_mljReducedPotential (n := 12) (m := 6) (by decide) (by decide)
  exact ⟨hf, hg1, (isLambdaNormalForm_lambdaNormalForm (-2) (mljPotential 1 1 12 6) 1
    (by norm_num) hf).iteratedDeriv_three_zero, (lambdaNormalForm_scaleReduced_printed_eq hg1 hg).2⟩

end MLJPotential

/-! ### 2. Normalized MLJ Potential and Hard-Core Convergence to Toda -/

section MLJNormalForm

/-- Normalized Mie–Lennard–Jones potential `V_{nm}`, defined as
`lambdaNormalForm lam (mljReducedPotential n m) 1`. -/
noncomputable def mljNormalForm (lam : ℝ) (n m : ℕ) : ℝ → ℝ :=
  lambdaNormalForm lam (mljReducedPotential n m) 1

theorem mljNormalForm_def (lam : ℝ) (n m : ℕ) :
    mljNormalForm lam n m = lambdaNormalForm lam (mljReducedPotential n m) 1 := by rfl

@[simp, grind =]
theorem mljNormalForm_apply (lam : ℝ) (n m : ℕ) (ξ : ℝ) :
    mljNormalForm lam n m ξ = lambdaNormalForm lam (mljReducedPotential n m) 1 ξ := by rfl

/-- Scale independence of the `\lambda`-normal form (`\varepsilon_0 \ne 0`, `a \ne 0`). -/
theorem lambdaNormalForm_mljPotential {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) {n m : ℕ}
    (hmn : m ≠ n) (lam : ℝ) :
    lambdaNormalForm lam (mljPotential ε₀ a n m) a = mljNormalForm lam n m := by
  ext ξ; rw [funext (mljPotential_eq_scaleReduced ε₀ a n m),
    lambdaNormalForm_scaleReduced hε₀ ha (mljReducedPotential_one hmn),
    mljNormalForm_apply, lambdaNormalForm_def, mljReducedPotential_one hmn, sub_neg_eq_add]

/-- Scale independence of the normalized Taylor invariants `k_{nm, j}`. -/
theorem potentialInvariantCoeff_mljPotential_eq_reduced {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    (n m j : ℕ) : potentialInvariantCoeff (mljPotential ε₀ a n m) a j =
      potentialInvariantCoeff (mljReducedPotential n m) 1 j := by
  rw [funext (mljPotential_eq_scaleReduced ε₀ a n m)]
  exact potentialInvariantCoeff_scaleReduced hε₀ ha (mljReducedPotential n m) j

/-- `mljNormalForm lam n m` satisfies `IsLambdaNormalForm` at `0` (`\lambda \ne 0`, `0 < m < n`). -/
theorem isLambdaNormalForm_mljNormalForm {lam : ℝ} (hlam : lam ≠ 0) {n m : ℕ} (hm : 0 < m)
    (hmn : m < n) : IsLambdaNormalForm (mljNormalForm lam n m) lam := by
  rw [mljNormalForm_def]
  exact isLambdaNormalForm_lambdaNormalForm lam (mljReducedPotential n m) 1 hlam
    (isGenericMinimumAt_mljReducedPotential hm hmn)

/-- `mljNormalForm lam n m` is real-analytic where `1 - \lambda \xi / (n + m + 3) > 0`. -/
theorem analyticAt_mljNormalForm {lam : ℝ} (hlam : lam ≠ 0) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {ξ : ℝ} (hξ : 0 < 1 - lam * ξ / ((n : ℝ) + m + 3)) :
    AnalyticAt ℝ (mljNormalForm lam n m) ξ := by
  have hn := hm.trans hmn
  have hmn_prod : (m : ℝ) * (n : ℝ) ≠ 0 := by positivity
  have hs_ne : (n : ℝ) + m + 3 ≠ 0 := by positivity
  set hg := isGenericMinimumAt_mljReducedPotential hm hmn
  rw [mljNormalForm_def, ← normalizerTransform_smul_eq_lambdaNormalForm lam _ 1 hlam hg]
  have harg : (normalizerTransform lam (mljReducedPotential n m) 1 hlam hg).argScale * ξ +
      (normalizerTransform lam (mljReducedPotential n m) 1 hlam hg).argShift =
      1 - lam * ξ / ((n : ℝ) + m + 3) := by
    rw [normalizerTransform_argScale, normalizerTransform_argShift,
      iteratedDeriv_two_mljReducedPotential_one hmn.ne,
      iteratedDeriv_three_mljReducedPotential_one hmn.ne]; field_simp [hmn_prod, hs_ne]; ring
  rw [analyticAt_smul_iff harg]; exact analyticAt_mljReducedPotential n m hξ

/-- Explicit rising-product formula for `k_{nm, j}` of `g_{nm}` (`0 < m < n`, `2 ≤ j`). -/
theorem potentialInvariantCoeff_mljReducedPotential_eq {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {j : ℕ} (hj : 2 ≤ j) : potentialInvariantCoeff (mljReducedPotential n m) 1 j =
      ((∏ k ∈ Finset.Icc 1 (j - 1), ((n : ℝ) + k)) - (∏ k ∈ Finset.Icc 1 (j - 1), ((m : ℝ) + k))) /
        (((n : ℝ) - m) * ((n : ℝ) + m + 3) ^ (j - 2)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm.trans hmn).ne'
  have hs : (n : ℝ) + m + 3 ≠ 0 := by positivity
  have hsub := sub_natCast_ne_zero_of_ne hmn.ne
  rw [potentialInvariantCoeff_def, iteratedDeriv_two_mljReducedPotential_one hmn.ne,
    iteratedDeriv_three_mljReducedPotential_one hmn.ne,
    iteratedDeriv_mljReducedPotential_one n m (le_trans (by decide) hj),
    show ((m : ℝ) * n) ^ ((j : ℤ) - 3) = ((m : ℝ) * n) ^ (j - 2) * ((m : ℝ) * n)⁻¹ by
      rw [show (j : ℤ) - 3 = ((j - 2 : ℕ) : ℤ) - 1 by omega,
        zpow_sub_one₀ (mul_ne_zero hm_ne hn_ne), zpow_natCast],
    show (-(m : ℝ) * n * ((n : ℝ) + m + 3)) ^ ((j : ℤ) - 2) =
        (-1 : ℝ) ^ (j - 2) * ((m : ℝ) * n) ^ (j - 2) * ((n : ℝ) + m + 3) ^ (j - 2) by
      rw [show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega, zpow_natCast, show -(m : ℝ) * n *
        ((n : ℝ) + m + 3) = (-1) * ((m : ℝ) * n) * ((n : ℝ) + m + 3) by ring, mul_pow, mul_pow],
    show (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j - 2) by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_add]; norm_num, mul_pow, mul_inv]
  have hsign_ne : (-1 : ℝ) ^ (j - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hsign_ne, hm_ne, hn_ne, hs, hsub]

/-- Explicit rising-product formula for `k_{nm, j}` of `\Phi_{nm}` (`0 < m < n`, `2 ≤ j`,
`\varepsilon_0 \ne 0`, `a \ne 0`). -/
theorem potentialInvariantCoeff_mljPotential {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {j : ℕ} (hj : 2 ≤ j) :
    potentialInvariantCoeff (mljPotential ε₀ a n m) a j =
      ((∏ k ∈ Finset.Icc 1 (j - 1), ((n : ℝ) + k)) - (∏ k ∈ Finset.Icc 1 (j - 1), ((m : ℝ) + k))) /
        (((n : ℝ) - m) * ((n : ℝ) + m + 3) ^ (j - 2)) := by
  rw [potentialInvariantCoeff_mljPotential_eq_reduced hε₀ ha,
    potentialInvariantCoeff_mljReducedPotential_eq hm hmn hj]

private lemma exists_prod_add_sub_pow_le (d : ℕ) (c : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 1 ≤ x → |(∏ i ∈ Finset.range d, (x + c i)) - x ^ d| ≤ C * x ^ (d - 1) := by
  induction d with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | succ d ih =>
    rcases d with _ | d
    · exact ⟨|c 0|, abs_nonneg _, fun _ _ ↦ by simp⟩
    · obtain ⟨Cd, hCd0, hCd⟩ := ih
      refine ⟨Cd + (1 + Cd) * |c (d + 1)|, by positivity, fun x hx ↦ ?_⟩
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      set Pd := ∏ i ∈ Finset.range (d + 1), (x + c i)
      have hPd_sub : |Pd - x ^ (d + 1)| ≤ Cd * x ^ d := hCd x hx
      have hxd_le : x ^ d ≤ x ^ (d + 1) := by
        simpa [pow_succ] using mul_le_mul_of_nonneg_left hx (pow_nonneg hx0 d)
      have hPd_abs : |Pd| ≤ (1 + Cd) * x ^ (d + 1) := by
        have htri : |Pd| ≤ |Pd - x ^ (d + 1)| + |x ^ (d + 1)| := by
          simpa using abs_add_le (Pd - x ^ (d + 1)) (x ^ (d + 1))
        rw [abs_of_nonneg (pow_nonneg hx0 _)] at htri; nlinarith
      rw [show (∏ i ∈ Finset.range (d + 2), (x + c i)) - x ^ (d + 2) =
        (Pd - x ^ (d + 1)) * x + Pd * c (d + 1) by rw [Finset.prod_range_succ]; ring,
        Nat.add_sub_cancel]
      have h1 : |(Pd - x ^ (d + 1)) * x + Pd * c (d + 1)| ≤
          |Pd - x ^ (d + 1)| * x + |Pd| * |c (d + 1)| := by
        simpa [abs_mul, abs_of_nonneg hx0] using
          abs_add_le ((Pd - x ^ (d + 1)) * x) (Pd * c (d + 1))
      have h2 : |Pd - x ^ (d + 1)| * x + |Pd| * |c (d + 1)| ≤
          (Cd * x ^ d) * x + ((1 + Cd) * x ^ (d + 1)) * |c (d + 1)| := by gcongr
      exact (h1.trans h2).trans_eq (by rw [mul_assoc Cd (x ^ d) x, ← pow_succ]; ring)

/-- Hard-core asymptotic `k_{nm, j} - 1 = O(1 / n)` for `g_{nm}` (`0 < m`, `2 ≤ j`). -/
theorem potentialInvariantCoeff_mljReducedPotential_sub_one_isBigO {m j : ℕ} (hm : 0 < m)
    (hj : 2 ≤ j) : (fun n : ℕ ↦ potentialInvariantCoeff (mljReducedPotential n m) 1 j - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_prod_add_sub_pow_le (j - 1) (fun i ↦ ((i + 1 : ℕ) : ℝ))
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_prod_add_sub_pow_le (j - 1)
    (fun i ↦ if i = 0 then -(m : ℝ) else (m : ℝ) + 3)
  set C₃ := |∏ k ∈ Finset.Icc 1 (j - 1), ((m : ℝ) + k)|
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (C₁ + C₂ + C₃), Filter.eventually_atTop.mpr ⟨2 * m + 1, fun n hn ↦ ?_⟩⟩
  have hmn : m < n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  rw [potentialInvariantCoeff_mljReducedPotential_eq hm hmn hj]
  set P_n := ∏ k ∈ Finset.Icc 1 (j - 1), ((n : ℝ) + k)
  set P_m := ∏ k ∈ Finset.Icc 1 (j - 1), ((m : ℝ) + k)
  set Q_n := ((n : ℝ) - m) * ((n : ℝ) + m + 3) ^ (j - 2)
  have hQ_low : (n : ℝ) ^ (j - 1) / 2 ≤ Q_n := by
    have h2m : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
    have hnm_half : (n : ℝ) / 2 ≤ (n : ℝ) - m := by linarith
    have hs_ge : (n : ℝ) ^ (j - 2) ≤ ((n : ℝ) + m + 3) ^ (j - 2) := by gcongr; linarith
    have hj_pow : (n : ℝ) * (n : ℝ) ^ (j - 2) = (n : ℝ) ^ (j - 1) := by
      rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
    exact (show (n : ℝ) ^ (j - 1) / 2 = ((n : ℝ) / 2) * (n : ℝ) ^ (j - 2) by
      rw [← hj_pow]; ring).trans_le (mul_le_mul hnm_half hs_ge (by positivity) (by linarith))
  have hQ_pos : 0 < Q_n := lt_of_lt_of_le (by positivity) hQ_low
  have hPn_bd : |P_n - (n : ℝ) ^ (j - 1)| ≤ C₁ * (n : ℝ) ^ (j - 2) := by
    simpa [P_n, ← prod_range_add_one_eq_prod_Icc, show j - 1 - 1 = j - 2 by omega] using hC₁ n hn1
  have hQn_eq : Q_n = ∏ i ∈ Finset.range (j - 1),
      ((n : ℝ) + if i = 0 then -(m : ℝ) else (m : ℝ) + 3) := by
    rw [show j - 1 = (j - 2) + 1 by omega, Finset.prod_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.prod_const,
      Finset.card_range]; ring
  have hQn_bd : |Q_n - (n : ℝ) ^ (j - 1)| ≤ C₂ * (n : ℝ) ^ (j - 2) := by
    simpa [hQn_eq, show j - 1 - 1 = j - 2 by omega] using hC₂ n hn1
  have hPm_bd : |P_m| ≤ C₃ * (n : ℝ) ^ (j - 2) := by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (j - 2))
      (abs_nonneg P_m)
  have hnum_bd : |(P_n - (n : ℝ) ^ (j - 1)) - (Q_n - (n : ℝ) ^ (j - 1)) - P_m| ≤
      (C₁ + C₂ + C₃) * (n : ℝ) ^ (j - 2) :=
    ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans
      ((add_le_add (add_le_add hPn_bd hQn_bd) hPm_bd).trans_eq (by ring))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos),
    show (P_n - P_m) / Q_n - 1 =
      ((P_n - (n : ℝ) ^ (j - 1)) - (Q_n - (n : ℝ) ^ (j - 1)) - P_m) / Q_n by
      field_simp [hQ_pos.ne']; ring, abs_div, abs_of_pos hQ_pos]
  have hpow_div : (n : ℝ) ^ (j - 2) / ((n : ℝ) ^ (j - 1) / 2) = 2 * (1 / (n : ℝ)) := by
    rw [show (n : ℝ) ^ (j - 1) = (n : ℝ) ^ (j - 2) * (n : ℝ) by
      rw [← pow_succ, show j - 2 + 1 = j - 1 by omega]]
    have hpow_ne : (n : ℝ) ^ (j - 2) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    field_simp [hn_pos.ne', hpow_ne]
  exact (div_le_div₀ (by positivity) hnum_bd (by positivity) hQ_low).trans_eq
    (by rw [mul_div_assoc, hpow_div]; ring)

/-- Hard-core asymptotic `k_{nm, j} - 1 = O(1 / n)` for `\Phi_{nm}` (`0 < m`, `2 ≤ j`,
`\varepsilon_0 \ne 0`, `a \ne 0`). -/
theorem potentialInvariantCoeff_mljPotential_sub_one_isBigO {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    {m j : ℕ} (hm : 0 < m) (hj : 2 ≤ j) :
    (fun n : ℕ ↦ potentialInvariantCoeff (mljPotential ε₀ a n m) a j - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  simp_rw [potentialInvariantCoeff_mljPotential_eq_reduced hε₀ ha]
  exact potentialInvariantCoeff_mljReducedPotential_sub_one_isBigO hm hj

/-- `k_{nm, j}` (`j \ge 2`) of `g_{nm}` converges to `1` as `n \to \infty` (`0 < m`). -/
theorem tendsto_potentialInvariantCoeff_mljReducedPotential {m j : ℕ} (hm : 0 < m) (hj : 2 ≤ j) :
    Tendsto (fun n : ℕ ↦ potentialInvariantCoeff (mljReducedPotential n m) 1 j)
      Filter.atTop (𝓝 1) := by
  simpa using ((potentialInvariantCoeff_mljReducedPotential_sub_one_isBigO hm hj).trans_tendsto
    tendsto_one_div_atTop_nhds_zero_nat).add_const (1 : ℝ)

/-- `k_{nm, j}` (`j \ge 2`) of `\Phi_{nm}` converges to `1` as `n \to \infty`. -/
theorem tendsto_potentialInvariantCoeff_mljPotential {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    {m j : ℕ} (hm : 0 < m) (hj : 2 ≤ j) : Tendsto
      (fun n : ℕ ↦ potentialInvariantCoeff (mljPotential ε₀ a n m) a j) Filter.atTop (𝓝 1) := by
  simp_rw [potentialInvariantCoeff_mljPotential_eq_reduced hε₀ ha]
  exact tendsto_potentialInvariantCoeff_mljReducedPotential hm hj

/-- Explicit closed-form expression for `mljNormalForm lam n m`. -/
theorem mljNormalForm_eq_closedForm {lam : ℝ} (hlam : lam ≠ 0) {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (ξ : ℝ) : mljNormalForm lam n m ξ =
      ((1 - lam * ξ / ((n : ℝ) + m + 3)) ^ (-(n : ℤ)) -
        ((n : ℝ) / m) * (1 - lam * ξ / ((n : ℝ) + m + 3)) ^ (-(m : ℤ)) + (n : ℝ) / m - 1) /
      (lam ^ 2 * ((n : ℝ) * ((n : ℝ) - m) / ((n : ℝ) + m + 3) ^ 2)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm.trans hmn).ne'
  have hs_ne : (n : ℝ) + m + 3 ≠ 0 := by positivity
  have hsub_ne := sub_natCast_ne_zero_of_ne hmn.ne
  rw [mljNormalForm_apply, lambdaNormalForm_def, iteratedDeriv_two_mljReducedPotential_one hmn.ne,
    iteratedDeriv_three_mljReducedPotential_one hmn.ne, mljReducedPotential_one hmn.ne,
    show 1 + lam * ((m : ℝ) * n) * ξ / (-(m : ℝ) * n * ((n : ℝ) + m + 3)) =
      1 - lam * ξ / ((n : ℝ) + m + 3) by field_simp [hm_ne, hn_ne, hs_ne]; ring,
    mljReducedPotential_def]
  field_simp [hlam, hm_ne, hn_ne, hs_ne, hsub_ne]; ring

/-- Closed-form expression for `lambdaNormalForm lam (\Phi_{nm}) a`. -/
theorem lambdaNormalForm_mljPotential_eq_closedForm {ε₀ a lam : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    (hlam : lam ≠ 0) {n m : ℕ} (hm : 0 < m) (hmn : m < n) (ξ : ℝ) :
    lambdaNormalForm lam (mljPotential ε₀ a n m) a ξ =
      ((1 - lam * ξ / ((n : ℝ) + m + 3)) ^ (-(n : ℤ)) -
        ((n : ℝ) / m) * (1 - lam * ξ / ((n : ℝ) + m + 3)) ^ (-(m : ℤ)) + (n : ℝ) / m - 1) /
      (lam ^ 2 * ((n : ℝ) * ((n : ℝ) - m) / ((n : ℝ) + m + 3) ^ 2)) := by
  rw [lambdaNormalForm_mljPotential hε₀ ha hmn.ne, mljNormalForm_eq_closedForm hlam hm hmn]


end MLJNormalForm

end Papers.arxiv_2307_00596

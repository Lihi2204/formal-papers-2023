module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan EF Díaz, Ana
   Foulquié Moreno, Manuel Mañas, "Hypergeometric Expressions for Type I Jacobi-Pi\~neiro
   Orthogonal Polynomials with Arbitrary Number of Weights", arXiv:2310.18294,
   https://arxiv.org/abs/2310.18294, DOI: https://doi.org/10.1090/bproc/225. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18294.Weights
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Asymptotic Scaling Limits from Type I Jacobi--Piñeiro to Type I Laguerre Polynomials

Continuous Stirling Gamma-ratio limits, Pochhammer scaling asymptotics, coefficientwise and
pointwise convergence of rescaled type I Jacobi--Piñeiro polynomials to type I Laguerre of the
first kind polynomials, uniform polynomial and exponential kernel bounds, and the Dominated
Convergence integral limit as `β → ∞`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18294.tendsto_gamma_add_div_gamma_mul_rpow_atTop`,
  `Papers.arxiv_2310_18294.tendsto_gamma_add_shift_div_gamma_add_mul_rpow_atTop`:
  continuous real Stirling Gamma-ratio limit `Γ(β + a) / (Γ(β) * β ^ a) → 1` as `β → ∞` and its
  shifted base corollary.
* `Papers.arxiv_2310_18294.tendsto_ascPochhammer_div_pow_atTop`,
  `Papers.arxiv_2310_18294.jacobiPineiroIntegralPrefactor`,
  `Papers.arxiv_2310_18294.tendsto_jacobiPineiroIntegralPrefactor_atTop`:
  ascending Pochhammer scaling limit `(c + β)_m / β ^ m → 1` and convergence to `1` of the
  rescaled Jacobi--Piñeiro orthogonality prefactor for `j < multiIndexNorm n`.
* `Papers.arxiv_2310_18294.rescaledJacobiPineiroPoly`,
  `Papers.arxiv_2310_18294.rescaledJacobiPineiroPoly_coeff_eq`,
  `Papers.arxiv_2310_18294.tendsto_rescaledJacobiPineiro_eval_atTop`:
  rescaled Jacobi--Piñeiro polynomial, exact coefficient relation with `laguerreITypeIPoly`, and
  pointwise limit as `β → ∞`.
* `Papers.arxiv_2310_18294.exists_poly_majorant_rescaledJacobiPineiroPoly`,
  `Papers.arxiv_2310_18294.exists_abs_rescaledJacobiPineiroPoly_eval_le_max`,
  `Papers.arxiv_2310_18294.rescaledJacobiPineiroPoly_errata_counterexample_small_beta`:
  uniform polynomial domination of `rescaledJacobiPineiroPoly` for `β ≥ 1` and `x ≥ 0`, together
  with a concrete counterexample refuting the unguarded `β > 0` domination claimed in the proof
  of Theorem 3.
* `Papers.arxiv_2310_18294.indicator_one_sub_div_rpow_nonneg`,
  `Papers.arxiv_2310_18294.indicator_one_sub_div_rpow_le_exp_neg`,
  `Papers.arxiv_2310_18294.tendsto_indicator_one_sub_div_rpow_atTop`:
  nonnegativity, exponential domination `(1 - x / β) ^ β 1_{[0, β)}(x) ≤ exp (-x)`, and pointwise
  limit as `β → ∞`.
* `Papers.arxiv_2310_18294.div_pow_mul_integral_jacobiPineiro_eq`,
  `Papers.arxiv_2310_18294.tendsto_integral_rescaledJacobiPineiroPoly_atTop`,
  `Papers.arxiv_2310_18294.tendsto_div_pow_mul_integral_jacobiPineiro_atTop`:
  rescaled Jacobi--Piñeiro moment integral identity and Lebesgue Dominated Convergence limit to
  the Laguerre of the first kind moment integral.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.18294`):

* `\label{LaguerreITypeIasLimitJPTypeI}` (Section 3, lines 717–721):
  `Papers.arxiv_2310_18294.rescaledJacobiPineiroPoly`,
  `Papers.arxiv_2310_18294.rescaledJacobiPineiroPoly_coeff_eq`,
  `Papers.arxiv_2310_18294.tendsto_rescaledJacobiPineiroPoly_eval_atTop`,
  `Papers.arxiv_2310_18294.tendsto_rescaledJacobiPineiro_eval_atTop`.
* Proof of Theorem 3.1 (Section 3, lines 725–772):
  `Papers.arxiv_2310_18294.jacobiPineiroIntegralPrefactor`,
  `Papers.arxiv_2310_18294.tendsto_jacobiPineiroIntegralPrefactor_atTop`,
  `Papers.arxiv_2310_18294.indicator_one_sub_div_rpow_le_exp_neg`,
  `Papers.arxiv_2310_18294.tendsto_indicator_one_sub_div_rpow_atTop`,
  `Papers.arxiv_2310_18294.exists_abs_rescaledJacobiPineiroPoly_eval_le_max`,
  `Papers.arxiv_2310_18294.exists_poly_majorant_rescaledJacobiPineiroPoly`,
  `Papers.arxiv_2310_18294.rescaledJacobiPineiroPoly_errata_counterexample_small_beta`,
  `Papers.arxiv_2310_18294.div_pow_mul_integral_jacobiPineiro_eq`,
  `Papers.arxiv_2310_18294.tendsto_integral_rescaledJacobiPineiroPoly_atTop`,
  `Papers.arxiv_2310_18294.tendsto_div_pow_mul_integral_jacobiPineiro_atTop`.

## Formalization Notes

* Proof of Theorem 3 (`\label{LaguerreITypeITheorem}`, Section 3, lines 745–758): the claimed
  `β > 0`-uniform coefficient domination by `laguerreITypeIPoly` fails for every `β > 0` and
  diverges as `β → 0⁺`, violating any `β > 0`-uniform modulus bound with a fixed additive
  constant (`rescaledJacobiPineiroPoly_errata_counterexample_small_beta`). Restricting to `β ≥ 1`
  and incorporating `(ascPochhammer ℝ l).eval (α i + |n| + 1)` yields a valid polynomial
  majorant (`exists_poly_majorant_rescaledJacobiPineiroPoly`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_18294

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### Continuous Real Stirling Gamma-Ratio Asymptotics -/

private lemma abs_log_gamma_sub_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) -
      ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤ 2 / x := by
  have hδ : 0 < Real.pi / 2 := div_pos Real.pi_pos two_pos
  have hδπ : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have harg : (x : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hx.le
  have hs : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [harg, abs_zero]
    linarith [Real.pi_pos]
  have hs0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ hδπ hs hs0
  have hgam_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hnorm_gam : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hgam_pos.le]
  have hnorm_x : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  rw [hnorm_gam, hnorm_x, harg, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  exact hst

private lemma tendsto_mul_log_one_add_div_atTop (a : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ β * Real.log (1 + a / β)) Filter.atTop (nhds a) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hderiv : HasDerivAt Real.log 1 1 := by
      simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.log (1 + t) - Real.log 1))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simp only [Real.log_one, sub_zero] at hslope
    have hdiv0 : Filter.Tendsto (fun β : ℝ ↦ a / β) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul a)
    have hdiv_nhds : Filter.Tendsto (fun β : ℝ ↦ a / β) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hdiv0, ?_⟩
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      exact Set.mem_compl_singleton_iff.mpr (div_ne_zero ha hβ.ne')
    have hcomp := (hslope.comp hdiv_nhds).const_mul a
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    dsimp only [Function.comp_apply]
    have hβ0 : β ≠ 0 := hβ.ne'
    field_simp [ha, hβ0]

private lemma tendsto_stirling_error_shift_atTop (c : ℝ) :
    Filter.Tendsto
      (fun β : ℝ ↦
        Real.log (Real.Gamma (β + c)) -
          ((β + c - 1 / 2) * Real.log (β + c) - (β + c) + Real.log (2 * Real.pi) / 2))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Filter.Tendsto (fun β : ℝ ↦ 2 / (β + c)) Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun β : ℝ ↦ β + c) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hshift).const_mul (2 : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_gt_atTop (-c)] with β hβ
  have hpos : 0 < β + c := by linarith
  simpa [Real.norm_eq_abs] using abs_log_gamma_sub_stirling_le hpos

/-- Continuous real Stirling Gamma-ratio limit: for every `a : ℝ`,
`Γ(β + a) / (Γ(β) * β ^ a) → 1` as `β → ∞`. -/
theorem tendsto_gamma_add_div_gamma_mul_rpow_atTop (a : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ Real.Gamma (β + a) / (Real.Gamma β * β ^ a))
      Filter.atTop (nhds 1) := by
  have hlog1 : Filter.Tendsto (fun β : ℝ ↦ β * Real.log (1 + a / β) - a)
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_mul_log_one_add_div_atTop a).sub_const a
  have hlog2 : Filter.Tendsto (fun β : ℝ ↦ (a - 1 / 2) * Real.log (1 + a / β))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun β : ℝ ↦ 1 + a / β) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun β : ℝ ↦ a / β) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul a)
      simpa using h0.const_add (1 : ℝ)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Real.log_one] using hlog.const_mul (a - 1 / 2)
  let S : ℝ → ℝ := fun x ↦ (x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2
  have herr1 : Filter.Tendsto (fun β : ℝ ↦ Real.log (Real.Gamma (β + a)) - S (β + a))
      Filter.atTop (nhds 0) := tendsto_stirling_error_shift_atTop a
  have herr0 : Filter.Tendsto (fun β : ℝ ↦ Real.log (Real.Gamma β) - S β)
      Filter.atTop (nhds 0) := by
    simpa [S] using tendsto_stirling_error_shift_atTop 0
  have hsum : Filter.Tendsto
      (fun β : ℝ ↦
        ((β * Real.log (1 + a / β) - a) + (a - 1 / 2) * Real.log (1 + a / β)) +
          ((Real.log (Real.Gamma (β + a)) - S (β + a)) - (Real.log (Real.Gamma β) - S β)))
      Filter.atTop (nhds 0) := by
    simpa using (hlog1.add hlog2).add (herr1.sub herr0)
  have hlog_ratio : Filter.Tendsto
      (fun β : ℝ ↦ Real.log (Real.Gamma (β + a) / (Real.Gamma β * β ^ a)))
      Filter.atTop (nhds 0) := by
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 (-a))] with β hβ
    have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_left 0 (-a)) hβ
    have hβa_pos : 0 < β + a := by linarith [lt_of_le_of_lt (le_max_right 0 (-a)) hβ]
    have hgam1 : 0 < Real.Gamma (β + a) := Real.Gamma_pos_of_pos hβa_pos
    have hgam0 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ_pos
    have hrpow : 0 < β ^ a := Real.rpow_pos_of_pos hβ_pos a
    have hlog_diff : Real.log (β + a) - Real.log β = Real.log (1 + a / β) := by
      rw [← Real.log_div hβa_pos.ne' hβ_pos.ne', add_div, div_self hβ_pos.ne']
    rw [Real.log_div hgam1.ne' (mul_pos hgam0 hrpow).ne',
      Real.log_mul hgam0.ne' hrpow.ne', Real.log_rpow hβ_pos]
    dsimp only [S]
    rw [← hlog_diff]
    ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_ratio
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 (-a))] with β hβ
  have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_left 0 (-a)) hβ
  have hβa_pos : 0 < β + a := by linarith [lt_of_le_of_lt (le_max_right 0 (-a)) hβ]
  exact Real.exp_log (div_pos (Real.Gamma_pos_of_pos hβa_pos)
    (mul_pos (Real.Gamma_pos_of_pos hβ_pos) (Real.rpow_pos_of_pos hβ_pos a)))

/-- Shifted continuous real Stirling Gamma-ratio limit: for all `a, c : ℝ`,
`Γ(a + β + c) / (Γ(β + c) * β ^ a) → 1` as `β → ∞`. -/
theorem tendsto_gamma_add_shift_div_gamma_add_mul_rpow_atTop (a c : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ Real.Gamma (a + β + c) / (Real.Gamma (β + c) * β ^ a))
      Filter.atTop (nhds 1) := by
  have hshift : Filter.Tendsto (fun β : ℝ ↦ β + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id
  have hgam := (tendsto_gamma_add_div_gamma_mul_rpow_atTop a).comp hshift
  have hrpow : Filter.Tendsto (fun β : ℝ ↦ (1 + c / β) ^ a) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun β : ℝ ↦ 1 + c / β) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun β : ℝ ↦ c / β) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul c)
      simpa using h0.const_add (1 : ℝ)
    have hc := (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp h1
    rwa [Real.one_rpow] at hc
  have hmul := hgam.mul hrpow
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 (-c))] with β hβ
  dsimp only [Function.comp_apply]
  have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_left 0 (-c)) hβ
  have hβc_pos : 0 < β + c := by linarith [lt_of_le_of_lt (le_max_right 0 (-c)) hβ]
  have hdiv : 1 + c / β = (β + c) / β := by rw [add_div, div_self hβ_pos.ne']
  have hrpow_ne : (β + c) ^ a ≠ 0 := (Real.rpow_pos_of_pos hβc_pos a).ne'
  have harg : β + c + a = a + β + c := by ring
  rw [hdiv, Real.div_rpow hβc_pos.le hβ_pos.le, harg]
  field_simp [hrpow_ne]

/-! ### Pochhammer Scaling Limit and Orthogonality Integral Prefactor -/

/-- Ascending Pochhammer scaling limit: for every `c : ℝ` and `m : ℕ`,
`(c + β)_m / β ^ m → 1` as `β → ∞`. -/
theorem tendsto_ascPochhammer_div_pow_atTop (c : ℝ) (m : ℕ) :
    Filter.Tendsto (fun β : ℝ ↦ (ascPochhammer ℝ m).eval (c + β) / β ^ m)
      Filter.atTop (nhds 1) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hlin : Filter.Tendsto (fun β : ℝ ↦ 1 + (c + (m : ℝ)) / β) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun β : ℝ ↦ (c + (m : ℝ)) / β) Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (c + (m : ℝ)))
        simpa using h0.const_add (1 : ℝ)
      have hmul := ih.mul hlin
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hβ0 : β ≠ 0 := hβ.ne'
      have hstep : 1 + (c + (m : ℝ)) / β = (c + β + (m : ℝ)) / β := by
        field_simp [hβ0]
        ring
      rw [ascPochhammer_succ_eval, pow_succ, hstep, mul_div_mul_comm]

/-- Scalar prefactor in front of the `i`-th rescaled Jacobi--Piñeiro orthogonality integral at
monomial degree `j`. -/
noncomputable def jacobiPineiroIntegralPrefactor {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ)
    (i : Fin p) (j : ℕ) (β : ℝ) : ℝ :=
  (1 / β ^ (multiIndexNorm n - 1 - j)) *
    (((∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
        Real.Gamma (α i + β + (multiIndexNorm n : ℝ))) /
      (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1)))

/-- Definitional expansion of `jacobiPineiroIntegralPrefactor`. -/
theorem jacobiPineiroIntegralPrefactor_def {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ)
    (i : Fin p) (j : ℕ) :
    jacobiPineiroIntegralPrefactor α n i j = fun β ↦
      (1 / β ^ (multiIndexNorm n - 1 - j)) *
        (((∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
            Real.Gamma (α i + β + (multiIndexNorm n : ℝ))) /
          (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1))) := by
  rfl

/-- Pointwise evaluation of `jacobiPineiroIntegralPrefactor`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralPrefactor_apply {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ)
    (i : Fin p) (j : ℕ) (β : ℝ) :
    jacobiPineiroIntegralPrefactor α n i j β =
      (1 / β ^ (multiIndexNorm n - 1 - j)) *
        (((∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
            Real.Gamma (α i + β + (multiIndexNorm n : ℝ))) /
          (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1))) := by
  rfl

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ k ∈ s, Filter.Tendsto (f k) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun β : ℝ ↦ ∏ k ∈ s, f k β) Filter.atTop (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).mul
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma tendsto_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ k ∈ s, Filter.Tendsto (f k) Filter.atTop (nhds (g k))) :
    Filter.Tendsto (fun β : ℝ ↦ ∑ k ∈ s, f k β) Filter.atTop (nhds (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- For every `j < multiIndexNorm n`, the Jacobi--Piñeiro integral prefactor converges to `1` as
`β → ∞`. -/
theorem tendsto_jacobiPineiroIntegralPrefactor_atTop {p : ℕ} (α : Fin p → ℝ)
    {n : Fin p → ℕ} (i : Fin p) {j : ℕ} (hj : j < multiIndexNorm n) :
    Filter.Tendsto (jacobiPineiroIntegralPrefactor α n i j) Filter.atTop (nhds 1) := by
  have hprod : Filter.Tendsto
      (fun β : ℝ ↦ ∏ k : Fin p,
        ((ascPochhammer ℝ (n k)).eval ((α k + (multiIndexNorm n : ℝ)) + β) / β ^ (n k)))
      Filter.atTop (nhds 1) :=
    tendsto_finset_prod_one Finset.univ _ fun k _ ↦
      tendsto_ascPochhammer_div_pow_atTop (α k + (multiIndexNorm n : ℝ)) (n k)
  have hgam :=
    tendsto_gamma_add_shift_div_gamma_add_mul_rpow_atTop (α i) (multiIndexNorm n : ℝ)
  have hmul := hprod.mul hgam
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [jacobiPineiroIntegralPrefactor_apply, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, ← multiIndexNorm_def]
  have hexp_nat : (multiIndexNorm n - 1 - j) + (j + 1) = multiIndexNorm n := by omega
  have hexp_real :
      ((multiIndexNorm n - 1 - j : ℕ) : ℝ) + (α i + (j : ℝ) + 1) =
        (multiIndexNorm n : ℝ) + α i := by
    have hcast : ((multiIndexNorm n - 1 - j : ℕ) : ℝ) + ((j : ℝ) + 1) =
        (multiIndexNorm n : ℝ) := by exact_mod_cast hexp_nat
    linarith
  have hpow_comb :
      β ^ (multiIndexNorm n - 1 - j) * β ^ (α i + (j : ℝ) + 1) =
        β ^ (multiIndexNorm n) * β ^ (α i) := by
    rw [← Real.rpow_natCast β (multiIndexNorm n - 1 - j), ← Real.rpow_add hβ, hexp_real,
      Real.rpow_add hβ, Real.rpow_natCast]
  have hnum_eq :
      (∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + (multiIndexNorm n : ℝ) + β)) =
        ∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring_nf
  rw [hnum_eq, div_mul_div_comm, one_div_mul_eq_div, div_div]
  congr 1
  calc
    β ^ multiIndexNorm n * (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ α i)
      = Real.Gamma (β + (multiIndexNorm n : ℝ)) * (β ^ multiIndexNorm n * β ^ α i) := by ring
    _ = Real.Gamma (β + (multiIndexNorm n : ℝ)) *
          (β ^ (multiIndexNorm n - 1 - j) * β ^ (α i + (j : ℝ) + 1)) := by rw [← hpow_comb]
    _ = Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1) *
          β ^ (multiIndexNorm n - 1 - j) := by ring

/-! ### Rescaled Jacobi--Piñeiro Polynomial, Coefficient Identity, and Pointwise Limit -/

private lemma poly_eq_zero_of_degree_lt_zero {P : Polynomial ℝ}
    (h : P.degree < (0 : WithBot ℕ)) :
    P = 0 := by
  by_contra hne
  rw [Polynomial.degree_eq_natDegree hne] at h
  exact not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le _)) h

private lemma jacobiPineiroTypeIPoly_of_eq_zero {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : n i = 0) :
    jacobiPineiroTypeIPoly α β n i = 0 := by
  apply poly_eq_zero_of_degree_lt_zero
  simpa [hni] using jacobiPineiroTypeIPoly_degree_lt α β n i

private lemma laguerreITypeIPoly_of_eq_zero {p : ℕ} (α : Fin p → ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : n i = 0) :
    laguerreITypeIPoly α n i = 0 := by
  apply poly_eq_zero_of_degree_lt_zero
  simpa [hni] using laguerreITypeIPoly_degree_lt α n i

/-- Rescaled type I Jacobi--Piñeiro polynomial
`Γ(β + |n|) / ((∏ k, (α_k + β + |n|)_{n_k}) * Γ(α_i + β + |n|)) * P_n^{(i)}(X / β; α, β)`. -/
noncomputable def rescaledJacobiPineiroPoly {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) : Polynomial ℝ :=
  Polynomial.C
    (Real.Gamma (β + (multiIndexNorm n : ℝ)) /
      ((∏ k : Fin p,
          (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
        Real.Gamma (α i + β + (multiIndexNorm n : ℝ)))) *
    (jacobiPineiroTypeIPoly α β n i).comp (Polynomial.C β⁻¹ * Polynomial.X)

/-- Definitional expansion of `rescaledJacobiPineiroPoly`. -/
theorem rescaledJacobiPineiroPoly_def {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) :
    rescaledJacobiPineiroPoly α β n i =
      Polynomial.C
        (Real.Gamma (β + (multiIndexNorm n : ℝ)) /
          ((∏ k : Fin p,
              (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
            Real.Gamma (α i + β + (multiIndexNorm n : ℝ)))) *
        (jacobiPineiroTypeIPoly α β n i).comp (Polynomial.C β⁻¹ * Polynomial.X) := by
  rfl

/-- Pointwise evaluation of `rescaledJacobiPineiroPoly`. -/
@[simp, grind =]
theorem rescaledJacobiPineiroPoly_eval {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) (x : ℝ) :
    (rescaledJacobiPineiroPoly α β n i).eval x =
      (Real.Gamma (β + (multiIndexNorm n : ℝ)) /
        ((∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
          Real.Gamma (α i + β + (multiIndexNorm n : ℝ)))) *
        (jacobiPineiroTypeIPoly α β n i).eval (x / β) := by
  rw [rescaledJacobiPineiroPoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    mul_comm β⁻¹ x, ← div_eq_mul_inv]

/-- When `n i = 0`, `rescaledJacobiPineiroPoly α β n i = 0`. -/
theorem rescaledJacobiPineiroPoly_of_eq_zero {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : n i = 0) :
    rescaledJacobiPineiroPoly α β n i = 0 := by
  simp [rescaledJacobiPineiroPoly_def, jacobiPineiroTypeIPoly_of_eq_zero α β hni]

/-- Every `rescaledJacobiPineiroPoly α β n i` has `natDegree` at most `n i - 1`. -/
theorem rescaledJacobiPineiroPoly_natDegree_le {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) :
    (rescaledJacobiPineiroPoly α β n i).natDegree ≤ n i - 1 := by
  by_cases hni0 : n i = 0
  · simp [rescaledJacobiPineiroPoly_of_eq_zero α β hni0]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hni0
    rw [rescaledJacobiPineiroPoly_def]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    have hlin : (Polynomial.C β⁻¹ * Polynomial.X).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_le β⁻¹ Polynomial.X
    calc
      ((jacobiPineiroTypeIPoly α β n i).comp (Polynomial.C β⁻¹ * Polynomial.X)).natDegree
        ≤ (jacobiPineiroTypeIPoly α β n i).natDegree *
            (Polynomial.C β⁻¹ * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
      _ ≤ (jacobiPineiroTypeIPoly α β n i).natDegree * 1 := Nat.mul_le_mul_left _ hlin
      _ ≤ n i - 1 := by simpa using jacobiPineiroTypeIPoly_natDegree_le α β hni

/-- Every `rescaledJacobiPineiroPoly α β n i` has `WithBot ℕ` degree strictly below `n i`. -/
theorem rescaledJacobiPineiroPoly_degree_lt {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) :
    (rescaledJacobiPineiroPoly α β n i).degree < (n i : WithBot ℕ) := by
  by_cases hni0 : n i = 0
  · simp [rescaledJacobiPineiroPoly_of_eq_zero α β hni0, hni0]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hni0
    by_cases hp0 : rescaledJacobiPineiroPoly α β n i = 0
    · rw [hp0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (n i)
    · rw [Polynomial.degree_eq_natDegree hp0]
      have hle := rescaledJacobiPineiroPoly_natDegree_le α β n i
      exact Nat.cast_lt.mpr (by omega)

private lemma coeff_terminatingGeneralizedPoly_comp_C_mul_X {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) (r : K) (l : ℕ) :
    ((terminatingGeneralizedPoly m a b).comp (Polynomial.C r * Polynomial.X)).coeff l =
      (terminatingGeneralizedPoly m a b).coeff l * r ^ l := by
  have hcomp :
      (terminatingGeneralizedPoly m a b).comp (Polynomial.C r * Polynomial.X) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (Hypergeometric.generalizedCoeff a b 1 k * r ^ k) * Polynomial.X ^ k := by
    rw [terminatingGeneralizedPoly_def, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  have hcoeff_sum : ∀ (N : ℕ) (f : ℕ → Polynomial K),
      (∑ k ∈ Finset.range N, f k).coeff l = ∑ k ∈ Finset.range N, (f k).coeff l := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih]
  rw [hcomp, terminatingGeneralizedPoly_def, hcoeff_sum, hcoeff_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hlk
  · subst hlk
    ring
  · ring

private lemma generalizedCoeff_jacobiPineiro_eq_laguerreI {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) (l : ℕ) :
    Hypergeometric.generalizedCoeff (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i) 1 l =
      Hypergeometric.generalizedCoeff (laguerreIUpper α n i) (laguerreILower α i) 1 l *
        (ascPochhammer ℝ l).eval (α i + β + (multiIndexNorm n : ℝ)) := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    ← laguerreILower_def, one_pow, mul_one, mul_one]
  have hprod :
      (∏ u : Fin ((p - 1) + 1 + 1), (ascPochhammer ℝ l).eval (jacobiPineiroUpper α β n i u)) =
        (∏ u : Fin ((p - 1) + 1), (ascPochhammer ℝ l).eval (laguerreIUpper α n i u)) *
          (ascPochhammer ℝ l).eval (α i + β + (multiIndexNorm n : ℝ)) := by
    have hsucc0 : (Fin.succ (0 : Fin ((p - 1) + 1))) = 1 := rfl
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, hsucc0,
      jacobiPineiroUpper_zero, jacobiPineiroUpper_one, laguerreIUpper_zero]
    have htail :
        (∏ j : Fin (p - 1),
            (ascPochhammer ℝ l).eval (jacobiPineiroUpper α β n i j.succ.succ)) =
          ∏ j : Fin (p - 1),
            (ascPochhammer ℝ l).eval (laguerreIUpper α n i j.succ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [jacobiPineiroUpper_succ_succ, laguerreIUpper_succ]
    rw [htail]
    ring
  rw [hprod, div_mul_eq_mul_div]

/-- Exact coefficient relation between `rescaledJacobiPineiroPoly` and `laguerreITypeIPoly` for
`-1 < α k` and `0 < β`. -/
theorem rescaledJacobiPineiroPoly_coeff_eq {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) {β : ℝ} (hβ : 0 < β) (n : Fin p → ℕ) (i : Fin p) (l : ℕ) :
    (rescaledJacobiPineiroPoly α β n i).coeff l =
      (laguerreITypeIPoly α n i).coeff l *
        ((ascPochhammer ℝ l).eval (α i + β + (multiIndexNorm n : ℝ)) / β ^ l) := by
  by_cases hni0 : n i = 0
  · simp [rescaledJacobiPineiroPoly_of_eq_zero α β hni0, laguerreITypeIPoly_of_eq_zero α hni0]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hni0
    have hn_real : (1 : ℝ) ≤ (multiIndexNorm n : ℝ) :=
      Nat.one_le_cast.mpr (le_trans hni (le_multiIndexNorm n i))
    rw [rescaledJacobiPineiroPoly_def, jacobiPineiroTypeIPoly_of_one_le α β hni,
      laguerreITypeIPoly_of_one_le α hni, mul_comp, C_comp, ← mul_assoc, ← C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      coeff_terminatingGeneralizedPoly_comp_C_mul_X]
    set G0 := Real.Gamma (β + (multiIndexNorm n : ℝ))
    set P := ∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))
    set G1 := Real.Gamma (α i + β + (multiIndexNorm n : ℝ))
    set S := (-1 : ℝ) ^ (multiIndexNorm n - 1)
    set D := ((n i - 1)! : ℝ) *
      ∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)
    set G2 := Real.Gamma (α i + 1)
    have hgam0_ne : G0 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hgam1_ne : G1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hα i])).ne'
    have hprod_ne : P ≠ 0 :=
      (Finset.prod_pos fun k _ ↦ ascPochhammer_pos (n k) _ (by linarith [hα k])).ne'
    have hconst : (G0 / (P * G1)) * (S * (P / D) * (G1 / (G0 * G2))) = S / (D * G2) := by
      calc
        (G0 / (P * G1)) * (S * (P / D) * (G1 / (G0 * G2)))
          = (G0 * G0⁻¹) * (P * P⁻¹) * (G1 * G1⁻¹) * (S * (D⁻¹ * G2⁻¹)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = S / (D * G2) := by
              rw [mul_inv_cancel₀ hgam0_ne, mul_inv_cancel₀ hprod_ne, mul_inv_cancel₀ hgam1_ne,
                div_eq_mul_inv, mul_inv]
              ring
    rw [hconst]
    by_cases hl : l ≤ n i - 1
    · rw [terminatingGeneralizedPoly_coeff_of_le (n i - 1) _ _ hl,
        terminatingGeneralizedPoly_coeff_of_le (n i - 1) _ _ hl,
        generalizedCoeff_jacobiPineiro_eq_laguerreI, inv_pow, div_eq_mul_inv]
      ring
    · have hgt1 := lt_of_le_of_lt
        (terminatingGeneralizedPoly_natDegree_le (n i - 1)
          (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i)) (not_le.mp hl)
      have hgt2 := lt_of_le_of_lt
        (terminatingGeneralizedPoly_natDegree_le (n i - 1)
          (laguerreIUpper α n i) (laguerreILower α i)) (not_le.mp hl)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt2]
      ring

private lemma eval_eq_sum_range_index {p : ℕ} {P : Polynomial ℝ} {n : Fin p → ℕ} {i : Fin p}
    (h0 : n i = 0 → P = 0) (hdeg : P.natDegree ≤ n i - 1) (x : ℝ) :
    P.eval x = ∑ l ∈ Finset.range (n i), P.coeff l * x ^ l := by
  by_cases hni0 : n i = 0
  · simp [h0 hni0, hni0]
  · have hlt : P.natDegree < n i := by omega
    exact Polynomial.eval_eq_sum_range' hlt x

/-- Pointwise convergence
`(rescaledJacobiPineiroPoly α β n i).eval x → (laguerreITypeIPoly α n i).eval x` as `β → ∞`
whenever `-1 < α k` for all `k`. -/
theorem tendsto_rescaledJacobiPineiroPoly_eval_atTop {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) (n : Fin p → ℕ) (i : Fin p) (x : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ (rescaledJacobiPineiroPoly α β n i).eval x)
      Filter.atTop (nhds ((laguerreITypeIPoly α n i).eval x)) := by
  have hLag_sum :
      (laguerreITypeIPoly α n i).eval x =
        ∑ l ∈ Finset.range (n i), (laguerreITypeIPoly α n i).coeff l * x ^ l :=
    eval_eq_sum_range_index
      (laguerreITypeIPoly_of_eq_zero α)
      (by
        by_cases hni0 : n i = 0
        · simp [laguerreITypeIPoly_of_eq_zero α hni0]
        · exact laguerreITypeIPoly_natDegree_le α (Nat.pos_of_ne_zero hni0))
      x
  rw [hLag_sum]
  have hsum : Filter.Tendsto
      (fun β : ℝ ↦ ∑ l ∈ Finset.range (n i),
        (laguerreITypeIPoly α n i).coeff l *
          ((ascPochhammer ℝ l).eval ((α i + (multiIndexNorm n : ℝ)) + β) / β ^ l) * x ^ l)
      Filter.atTop
      (nhds (∑ l ∈ Finset.range (n i), (laguerreITypeIPoly α n i).coeff l * x ^ l)) := by
    refine tendsto_finset_sum_apply (Finset.range (n i)) _ _ fun l _ ↦ ?_
    have hp := tendsto_ascPochhammer_div_pow_atTop (α i + (multiIndexNorm n : ℝ)) l
    simpa using (hp.const_mul ((laguerreITypeIPoly α n i).coeff l)).mul_const (x ^ l)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [eval_eq_sum_range_index (rescaledJacobiPineiroPoly_of_eq_zero α β)
    (rescaledJacobiPineiroPoly_natDegree_le α β n i) x]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rescaledJacobiPineiroPoly_coeff_eq hα hβ n i l]
  have harg : α i + (multiIndexNorm n : ℝ) + β = α i + β + (multiIndexNorm n : ℝ) := by ring
  rw [harg]

/-- Limit formula expressing `laguerreITypeIPoly` as the `β → ∞` scaling limit of
`jacobiPineiroTypeIPoly` at `x / β`. -/
theorem tendsto_rescaledJacobiPineiro_eval_atTop {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) (n : Fin p → ℕ) (i : Fin p) (x : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦
      (Real.Gamma (β + (multiIndexNorm n : ℝ)) /
        ((∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
          Real.Gamma (α i + β + (multiIndexNorm n : ℝ)))) *
        (jacobiPineiroTypeIPoly α β n i).eval (x / β))
      Filter.atTop (nhds ((laguerreITypeIPoly α n i).eval x)) := by
  simp_rw [← rescaledJacobiPineiroPoly_eval]
  exact tendsto_rescaledJacobiPineiroPoly_eval_atTop hα n i x

/-! ### Uniform Polynomial Domination for `β ≥ 1` and `x ≥ 0` -/

private lemma ascPochhammer_div_pow_nonneg_and_le_of_one_le {c β : ℝ}
    (hc : 0 ≤ c) (hβ : 1 ≤ β) (l : ℕ) :
    0 ≤ (ascPochhammer ℝ l).eval (c + β) / β ^ l ∧
      (ascPochhammer ℝ l).eval (c + β) / β ^ l ≤ (ascPochhammer ℝ l).eval (c + 1) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  induction l with
  | zero =>
      simp
  | succ l ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ, mul_div_mul_comm]
      have hfac_nonneg : 0 ≤ (c + β + (l : ℝ)) / β :=
        div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l]) hβ_pos.le
      have hfac_le : (c + β + (l : ℝ)) / β ≤ c + 1 + (l : ℝ) := by
        have hsplit : (c + β + (l : ℝ)) / β = 1 + (c + (l : ℝ)) / β := by
          field_simp [hβ_pos.ne']
          ring
        have hdiv : (c + (l : ℝ)) / β ≤ c + (l : ℝ) :=
          div_le_self (by linarith [Nat.cast_nonneg (α := ℝ) l]) hβ
        linarith
      exact ⟨mul_nonneg ih.1 hfac_nonneg,
        mul_le_mul ih.2 hfac_le hfac_nonneg (le_trans ih.1 ih.2)⟩

private lemma abs_rescaledJacobiPineiroPoly_coeff_le_of_one_le {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) {β : ℝ} (hβ : 1 ≤ β) (n : Fin p → ℕ) (i : Fin p) (l : ℕ) :
    |(rescaledJacobiPineiroPoly α β n i).coeff l| ≤
      |(laguerreITypeIPoly α n i).coeff l| *
        |(ascPochhammer ℝ l).eval (α i + (multiIndexNorm n : ℝ) + 1)| := by
  by_cases hni0 : n i = 0
  · simp [rescaledJacobiPineiroPoly_of_eq_zero α β hni0, laguerreITypeIPoly_of_eq_zero α hni0]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hni0
    have hn : 1 ≤ multiIndexNorm n := le_trans hni (le_multiIndexNorm n i)
    have hn_real : (1 : ℝ) ≤ (multiIndexNorm n : ℝ) := Nat.one_le_cast.mpr hn
    have hc : 0 ≤ α i + (multiIndexNorm n : ℝ) := by linarith [hα i]
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    have hbound := ascPochhammer_div_pow_nonneg_and_le_of_one_le hc hβ l
    have harg : α i + β + (multiIndexNorm n : ℝ) = (α i + (multiIndexNorm n : ℝ)) + β := by ring
    rw [rescaledJacobiPineiroPoly_coeff_eq hα hβ_pos n i l, abs_mul, harg,
      abs_of_nonneg hbound.1]
    exact mul_le_mul_of_nonneg_left (le_trans hbound.2 (le_abs_self _)) (abs_nonneg _)

private lemma sum_range_eval_poly (N : ℕ) (f : ℕ → Polynomial ℝ) (x : ℝ) :
    (∑ l ∈ Finset.range N, f l).eval x = ∑ l ∈ Finset.range N, (f l).eval x := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, eval_add, ih]

/-- Uniform polynomial majorant for `rescaledJacobiPineiroPoly`: when `-1 < α k` for all `k`,
there exists `Q ∈ ℝ[X]` dominating `|(rescaledJacobiPineiroPoly α β n i).eval x|` for all
`β ≥ 1` and `x ≥ 0`. -/
theorem exists_poly_majorant_rescaledJacobiPineiroPoly {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) (n : Fin p → ℕ) (i : Fin p) :
    ∃ Q : Polynomial ℝ, ∀ β ≥ 1, ∀ x ≥ 0,
      |(rescaledJacobiPineiroPoly α β n i).eval x| ≤ Q.eval x := by
  let b : ℕ → ℝ := fun l ↦
    |(laguerreITypeIPoly α n i).coeff l| *
      |(ascPochhammer ℝ l).eval (α i + (multiIndexNorm n : ℝ) + 1)|
  refine ⟨∑ l ∈ Finset.range (n i), Polynomial.C (b l) * Polynomial.X ^ l, ?_⟩
  intro β hβ x hx
  have hevalQ :
      (∑ l ∈ Finset.range (n i), Polynomial.C (b l) * Polynomial.X ^ l).eval x =
        ∑ l ∈ Finset.range (n i), b l * x ^ l := by
    rw [sum_range_eval_poly]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
  rw [hevalQ, eval_eq_sum_range_index (rescaledJacobiPineiroPoly_of_eq_zero α β)
    (rescaledJacobiPineiroPoly_natDegree_le α β n i) x]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx l)]
  exact mul_le_mul_of_nonneg_right
    (abs_rescaledJacobiPineiroPoly_coeff_le_of_one_le hα hβ n i l) (pow_nonneg hx l)

/-- Uniform piecewise monomial domination for `rescaledJacobiPineiroPoly`: when `-1 < α k` for
all `k`, there exists `C ≥ 0` bounding `|(rescaledJacobiPineiroPoly α β n i).eval x|` by
`C * (if 1 < x then x ^ (n i - 1) else 1)` for all `β ≥ 1` and `x ≥ 0`. -/
theorem exists_abs_rescaledJacobiPineiroPoly_eval_le_max {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) (n : Fin p → ℕ) (i : Fin p) :
    ∃ C ≥ 0, ∀ β ≥ 1, ∀ x ≥ 0,
      |(rescaledJacobiPineiroPoly α β n i).eval x| ≤
        C * if 1 < x then x ^ (n i - 1) else 1 := by
  let b : ℕ → ℝ := fun l ↦
    |(laguerreITypeIPoly α n i).coeff l| *
      |(ascPochhammer ℝ l).eval (α i + (multiIndexNorm n : ℝ) + 1)|
  have hb_nonneg : ∀ l, 0 ≤ b l := fun l ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ l ∈ Finset.range (n i), b l, Finset.sum_nonneg fun l _ ↦ hb_nonneg l, ?_⟩
  intro β hβ x hx
  rw [eval_eq_sum_range_index (rescaledJacobiPineiroPoly_of_eq_zero α β)
    (rescaledJacobiPineiroPoly_natDegree_le α β n i) x, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hlt : l < n i := Finset.mem_range.mp hl
  have hle : l ≤ n i - 1 := by omega
  have hpow : x ^ l ≤ if 1 < x then x ^ (n i - 1) else 1 := by
    split_ifs with hx1
    · exact pow_le_pow_right₀ hx1.le hle
    · exact pow_le_one₀ hx (not_lt.mp hx1)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx l)]
  exact mul_le_mul
    (abs_rescaledJacobiPineiroPoly_coeff_le_of_one_le hα hβ n i l)
    hpow (pow_nonneg hx l) (hb_nonneg l)

/-- Concrete counterexample on genuine AT parameters (`p = 2`, `α = ![0, 1 / 2]`, `n = ![2, 1]`,
`i = 0`) refuting the unguarded `β > 0` coefficient and uniform modulus bounds claimed in the
proof of Theorem 3 (`main.tex`, lines 745–758): `(laguerreITypeIPoly α n 0).coeff 1 = 2`, whereas
for every `β > 0`, `(rescaledJacobiPineiroPoly α β n 0).coeff 1 = 2 + 6 / β > 2` and
`(rescaledJacobiPineiroPoly α β n 0).eval 1 = 4 + 6 / β` diverges to `+∞` as `β → 0⁺`, violating
any `β > 0`-uniform bound
`|(rescaledJacobiPineiroPoly α β n i).eval x| ≤ C * (if 1 < x then x ^ (n i - 1) else 1)`. -/
theorem rescaledJacobiPineiroPoly_errata_counterexample_small_beta :
    let α : Fin 2 → ℝ := ![0, (1 : ℝ) / 2]
    let n : Fin 2 → ℕ := ![2, 1]
    IsATParams α ∧
      (∀ i : Fin 2, 0 < n i) ∧
      (laguerreITypeIPoly α n 0).coeff 0 = 2 ∧
      (laguerreITypeIPoly α n 0).coeff 1 = 2 ∧
      (∀ β : ℝ, 0 < β →
        (rescaledJacobiPineiroPoly α β n 0).coeff 1 = 2 + 6 / β ∧
        |(laguerreITypeIPoly α n 0).coeff 1| < |(rescaledJacobiPineiroPoly α β n 0).coeff 1| ∧
        (rescaledJacobiPineiroPoly α β n 0).eval 1 = 4 + 6 / β) ∧
      (∀ M : ℝ, ∃ β : ℝ, 0 < β ∧
        M < |(rescaledJacobiPineiroPoly α β n 0).eval 1|) := by
  intro α n
  have hα_neg : ∀ k : Fin 2, -1 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hα_AT : IsATParams α := by
    rw [isATParams_iff]
    refine ⟨hα_neg, fun i j hij k h ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hk : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        norm_num [α] at h
        push_cast
        linarith
      exact absurd (Int.cast_injective hk) (by omega)
    · have hk : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        norm_num [α] at h
        push_cast
        linarith
      exact absurd (Int.cast_injective hk) (by omega)
    · exact absurd rfl hij
  have hn_pos : ∀ i : Fin 2, 0 < n i := fun i ↦ by fin_cases i <;> norm_num [n]
  have hnormN : multiIndexNorm n = 3 := by
    rw [multiIndexNorm_def, Fin.sum_univ_two]
    norm_num [n]
  have hnorm : (multiIndexNorm n : ℝ) = 3 := by
    rw [hnormN]
    norm_num
  have hLag_def :
      laguerreITypeIPoly α n 0 =
        Polynomial.C (2 : ℝ) *
          terminatingGeneralizedPoly 1 (laguerreIUpper α n 0) (laguerreILower α 0) := by
    have hni : 1 ≤ n 0 := by norm_num [n]
    rw [laguerreITypeIPoly_of_one_le α hni]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hpref :
        ((-1 : ℝ) ^ (multiIndexNorm n - 1) /
          (((n 0 - 1)! : ℝ) *
            (∏ k ∈ Finset.univ.erase (0 : Fin 2),
              (ascPochhammer ℝ (n k)).eval (α k - α 0)) *
            Real.Gamma (α 0 + 1))) = 2 := by
      rw [hnormN, herase, Finset.prod_singleton]
      simp [α, n, Real.Gamma_one]
    have hdeg : n 0 - 1 = 1 := by norm_num [n]
    rw [hpref, hdeg]
  have hri : removeIndex (0 : Fin 2) (0 : Fin 1) = 1 :=
    Fin.ext (by rw [removeIndex_val]; decide)
  have hU0 : laguerreIUpper α n 0 0 = -1 := by
    simp [α, n]
    norm_num
  have hU1 : laguerreIUpper α n 0 1 = -1 / 2 := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h1, laguerreIUpper_succ, hri]
    simp [α, n]
    norm_num
  have hL0 : laguerreILower α 0 0 = 1 := by
    simp [α]
  have hL1 : laguerreILower α 0 1 = 1 / 2 := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h1, laguerreILower_succ, hri]
    simp [α]
    norm_num
  have hc0 : (laguerreITypeIPoly α n 0).coeff 0 = 2 := by
    rw [hLag_def, Polynomial.coeff_C_mul, terminatingGeneralizedPoly_coeff_of_le 1 _ _ (by decide),
      Hypergeometric.generalizedCoeff_def]
    simp
  have hc1 : (laguerreITypeIPoly α n 0).coeff 1 = 2 := by
    rw [hLag_def, Polynomial.coeff_C_mul, terminatingGeneralizedPoly_coeff_of_le 1 _ _ (by decide),
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two,
      hU0, hU1, hL0, hL1]
    simp
  have hbeta : ∀ β : ℝ, 0 < β →
      (rescaledJacobiPineiroPoly α β n 0).coeff 1 = 2 + 6 / β ∧
      |(laguerreITypeIPoly α n 0).coeff 1| <
        |(rescaledJacobiPineiroPoly α β n 0).coeff 1| ∧
      (rescaledJacobiPineiroPoly α β n 0).eval 1 = 4 + 6 / β := by
    intro β hβ
    have hc_beta1 : (rescaledJacobiPineiroPoly α β n 0).coeff 1 = 2 + 6 / β := by
      rw [rescaledJacobiPineiroPoly_coeff_eq hα_neg hβ n 0 1, hc1, hnorm]
      have hα0 : α 0 = 0 := rfl
      rw [hα0, ascPochhammer_one, Polynomial.eval_X]
      field_simp [hβ.ne']
      ring
    have hc_abs :
        |(laguerreITypeIPoly α n 0).coeff 1| <
          |(rescaledJacobiPineiroPoly α β n 0).coeff 1| := by
      rw [hc1, hc_beta1]
      have hpos : 0 < 6 / β := div_pos (by norm_num) hβ
      rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]
      linarith
    have hc_beta0 : (rescaledJacobiPineiroPoly α β n 0).coeff 0 = 2 := by
      rw [rescaledJacobiPineiroPoly_coeff_eq hα_neg hβ n 0 0, hc0]
      simp
    have hev : (rescaledJacobiPineiroPoly α β n 0).eval 1 = 4 + 6 / β := by
      rw [eval_eq_sum_range_index (rescaledJacobiPineiroPoly_of_eq_zero α β)
        (rescaledJacobiPineiroPoly_natDegree_le α β n 0) 1]
      have hn0 : n 0 = 2 := rfl
      rw [hn0, Finset.sum_range_succ, Finset.sum_range_one, hc_beta0, hc_beta1]
      ring
    exact ⟨hc_beta1, hc_abs, hev⟩
  refine ⟨hα_AT, hn_pos, hc0, hc1, hbeta, fun M ↦ ?_⟩
  have hm_pos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hpos_b : 0 < 6 / (max M 0 + 1) := div_pos (by norm_num) hm_pos
  refine ⟨6 / (max M 0 + 1), hpos_b, ?_⟩
  rw [(hbeta _ hpos_b).2.2]
  have heq_val : 4 + 6 / (6 / (max M 0 + 1)) = max M 0 + 5 := by
    field_simp [hm_pos.ne']
    ring
  rw [heq_val, abs_of_pos (by linarith [le_max_right M 0])]
  linarith [le_max_left M 0]

/-! ### Exponential Kernel Domination and Pointwise Limit -/

private lemma one_sub_div_rpow_nonneg {β x : ℝ} (hβ : 0 < β) (hx : x ≤ β) :
    0 ≤ (1 - x / β) ^ β := by
  exact Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hβ).mpr hx)) β

private lemma one_sub_div_rpow_le_exp_neg {β x : ℝ} (hβ : 0 < β) (hx : x ≤ β) :
    (1 - x / β) ^ β ≤ Real.exp (-x) := by
  have hsub : 0 ≤ 1 - x / β := sub_nonneg.mpr ((div_le_one hβ).mpr hx)
  have hexp_step : 1 - x / β ≤ Real.exp (-(x / β)) := by
    linarith [Real.add_one_le_exp (-(x / β))]
  calc
    (1 - x / β) ^ β ≤ (Real.exp (-(x / β))) ^ β := Real.rpow_le_rpow hsub hexp_step hβ.le
    _ = Real.exp (-(x / β) * β) := (Real.exp_mul (-(x / β)) β).symm
    _ = Real.exp (-x) := by rw [neg_mul, div_mul_cancel₀ x hβ.ne']

/-- Nonnegativity of the truncated kernel `(1 - x / β) ^ β 1_{[0, β)}(x)`. -/
theorem indicator_one_sub_div_rpow_nonneg (β x : ℝ) :
    0 ≤ Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x := by
  by_cases hmem : x ∈ Set.Ico (0 : ℝ) β
  · rw [Set.indicator_of_mem hmem]
    exact one_sub_div_rpow_nonneg (lt_of_le_of_lt hmem.1 hmem.2) hmem.2.le
  · simp [Set.indicator_of_notMem hmem]

/-- Exponential domination `(1 - x / β) ^ β 1_{[0, β)}(x) ≤ exp (-x)`. -/
theorem indicator_one_sub_div_rpow_le_exp_neg (β x : ℝ) :
    Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x ≤ Real.exp (-x) := by
  by_cases hmem : x ∈ Set.Ico (0 : ℝ) β
  · rw [Set.indicator_of_mem hmem]
    exact one_sub_div_rpow_le_exp_neg (lt_of_le_of_lt hmem.1 hmem.2) hmem.2.le
  · rw [Set.indicator_of_notMem hmem]
    exact (Real.exp_pos (-x)).le

/-- Pointwise convergence `(1 - x / β) ^ β → exp (-x)` as `β → ∞` for every `x : ℝ`. -/
theorem tendsto_one_sub_div_rpow_atTop (x : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ (1 - x / β) ^ β) Filter.atTop (nhds (Real.exp (-x))) := by
  have hexp :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_mul_log_one_add_div_atTop (-x))
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 x)] with β hβ
  dsimp only [Function.comp_apply]
  have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_left 0 x) hβ
  have hx_lt : x < β := lt_of_le_of_lt (le_max_right 0 x) hβ
  have hsub_pos : 0 < 1 - x / β := sub_pos.mpr ((div_lt_one hβ_pos).mpr hx_lt)
  have harg : 1 + -x / β = 1 - x / β := by ring
  rw [harg, Real.rpow_def_of_pos hsub_pos, mul_comm]

/-- Pointwise convergence `(1 - x / β) ^ β 1_{[0, β)}(x) → exp (-x)` as `β → ∞` for `0 ≤ x`. -/
theorem tendsto_indicator_one_sub_div_rpow_atTop {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto
      (fun β : ℝ ↦ Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x)
      Filter.atTop (nhds (Real.exp (-x))) := by
  refine (tendsto_one_sub_div_rpow_atTop x).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop x] with β hβ
  have hmem : x ∈ Set.Ico (0 : ℝ) β := ⟨hx, hβ⟩
  exact (Set.indicator_of_mem hmem (fun y : ℝ ↦ (1 - y / β) ^ β)).symm

/-! ### Rescaled Moment Integral Identity and Dominated Convergence Limit -/

/-- Change-of-variables identity rewriting `(1 / β ^ (|n| - 1 - j))` times the `i`-th
Jacobi--Piñeiro moment integral on `[0, 1]` as `jacobiPineiroIntegralPrefactor` times the
rescaled integral over `[0, ∞)`. -/
theorem div_pow_mul_integral_jacobiPineiro_eq {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) {β : ℝ} (hβ : 0 < β) (n : Fin p → ℕ) (i : Fin p) (j : ℕ) :
    (1 / β ^ (multiIndexNorm n - 1 - j)) *
        ∫ y in Set.Icc (0 : ℝ) 1,
          y ^ j * (jacobiPineiroTypeIPoly α β n i).eval y * jacobiPineiroWeight α i y
            ∂(jacobiPineiroMeasure β) =
      jacobiPineiroIntegralPrefactor α n i j β *
        ∫ x in Set.Ici (0 : ℝ),
          x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
            Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x := by
  by_cases hni0 : n i = 0
  · simp [rescaledJacobiPineiroPoly_of_eq_zero α β hni0,
      jacobiPineiroTypeIPoly_of_eq_zero α β hni0]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hni0
    have hn_real : (1 : ℝ) ≤ (multiIndexNorm n : ℝ) :=
      Nat.one_le_cast.mpr (le_trans hni (le_multiIndexNorm n i))
    have hgam0_ne : Real.Gamma (β + (multiIndexNorm n : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hgam1_ne : Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [hα i])).ne'
    have hprod_ne :
        (∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) ≠ 0 :=
      (Finset.prod_pos fun k _ ↦ ascPochhammer_pos (n k) _ (by linarith [hα k])).ne'
    let D :=
      (∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) *
        Real.Gamma (α i + β + (multiIndexNorm n : ℝ))
    have hD_ne : D ≠ 0 := mul_ne_zero hprod_ne hgam1_ne
    let g : ℝ → ℝ := fun y ↦
      y ^ j * (jacobiPineiroTypeIPoly α β n i).eval y * jacobiPineiroWeight α i y * (1 - y) ^ β
    let f : ℝ → ℝ := fun x ↦
      x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
        Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x
    rw [integral_Icc_jacobiPineiroMeasure]
    have hcv := intervalIntegral.inv_mul_integral_comp_div (f := g) (a := 0) (b := β) (c := β)
    rw [zero_div, div_self hβ.ne'] at hcv
    have hset_ind :
        (∫ x in Set.Ico (0 : ℝ) β, g (x / β)) =
          ∫ x in Set.Ici (0 : ℝ), Set.indicator (Set.Ico (0 : ℝ) β) (fun x ↦ g (x / β)) x := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico,
        Set.inter_eq_right.mpr Set.Ico_subset_Ici_self]
    change (1 / β ^ (multiIndexNorm n - 1 - j)) * ∫ y in (0 : ℝ)..1, g y =
      jacobiPineiroIntegralPrefactor α n i j β * ∫ x in Set.Ici (0 : ℝ), f x
    rw [← hcv, intervalIntegral.integral_of_le hβ.le,
      setIntegral_congr_set Ico_ae_eq_Ioc.symm, hset_ind]
    have hind_eq :
        (fun x : ℝ ↦ Set.indicator (Set.Ico (0 : ℝ) β) (fun x ↦ g (x / β)) x) =
          fun x : ℝ ↦
            ((D / (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1))) * β) *
              f x := by
      ext x
      by_cases hmem : x ∈ Set.Ico (0 : ℝ) β
      · dsimp only [g, f]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, jacobiPineiroWeight_apply,
          div_pow, Real.div_rpow hmem.1 hβ.le, rescaledJacobiPineiroPoly_eval]
        have hpow_comb : β ^ (α i + (j : ℝ) + 1) = β ^ (α i) * β ^ j * β := by
          rw [Real.rpow_add hβ, Real.rpow_add hβ, Real.rpow_natCast, Real.rpow_one]
        have hpow_ne1 : β ^ j ≠ 0 := pow_ne_zero j hβ.ne'
        have hpow_ne2 : β ^ (α i) ≠ 0 := (Real.rpow_pos_of_pos hβ (α i)).ne'
        have hβ_ne : β ≠ 0 := hβ.ne'
        rw [hpow_comb]
        change (x ^ j / β ^ j) * (jacobiPineiroTypeIPoly α β n i).eval (x / β) *
            (x ^ α i / β ^ α i) * (1 - x / β) ^ β =
          ((D / (Real.Gamma (β + (multiIndexNorm n : ℝ)) * (β ^ α i * β ^ j * β))) * β) *
            (x ^ j * ((Real.Gamma (β + (multiIndexNorm n : ℝ)) / D) *
              (jacobiPineiroTypeIPoly α β n i).eval (x / β)) * x ^ α i * (1 - x / β) ^ β)
        field_simp [hD_ne, hgam0_ne, hpow_ne1, hpow_ne2, hβ_ne]
      · simp [f, Set.indicator_of_notMem hmem]
    rw [hind_eq, MeasureTheory.integral_const_mul, jacobiPineiroIntegralPrefactor_apply]
    have hβ_ne : β ≠ 0 := hβ.ne'
    set I := ∫ x in Set.Ici (0 : ℝ), f x
    change (1 / β ^ (multiIndexNorm n - 1 - j)) *
        (β⁻¹ * (((D / (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1))) * β) *
          I)) =
      ((1 / β ^ (multiIndexNorm n - 1 - j)) *
        (D / (Real.Gamma (β + (multiIndexNorm n : ℝ)) * β ^ (α i + (j : ℝ) + 1)))) * I
    field_simp [hβ_ne]

private lemma measurable_poly_eval (P : Polynomial ℝ) : Measurable (fun x : ℝ ↦ P.eval x) := by
  have heq : (fun x : ℝ ↦ P.eval x) =
      fun x ↦ ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * x ^ l := by
    ext x
    rw [Polynomial.eval_eq_sum_range]
  rw [heq]
  fun_prop

/-- Dominated Convergence limit of the rescaled Jacobi--Piñeiro moment integral to the Laguerre of
the first kind moment integral as `β → ∞`. -/
theorem tendsto_integral_rescaledJacobiPineiroPoly_atTop {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) (n : Fin p → ℕ) (i : Fin p) (j : ℕ) :
    Filter.Tendsto
      (fun β : ℝ ↦
        ∫ x in Set.Ici (0 : ℝ),
          x ^ j * (rescaledJacobiPineiroPoly α β n i).eval x * x ^ (α i) *
            Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x)
      Filter.atTop
      (nhds
        (∫ x in Set.Ici (0 : ℝ),
          x ^ j * (laguerreITypeIPoly α n i).eval x * laguerreIWeight α i x)) := by
  obtain ⟨Q, hQ⟩ := exists_poly_majorant_rescaledJacobiPineiroPoly hα n i
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ x ^ j * Q.eval x * (Real.exp (-x) * x ^ (α i))) ?_ ?_
    (integrableOn_laguerreI_poly (hα i) j Q) ?_
  · refine Filter.Eventually.of_forall fun β ↦ ?_
    have hm1 : Measurable (fun x : ℝ ↦ x ^ j) := measurable_id.pow_const j
    have hm2 : Measurable (fun x : ℝ ↦ (rescaledJacobiPineiroPoly α β n i).eval x) :=
      measurable_poly_eval (rescaledJacobiPineiroPoly α β n i)
    have hm3 : Measurable (fun x : ℝ ↦ x ^ (α i)) := by fun_prop
    have hm4 : Measurable
        (Set.indicator (Set.Ico (0 : ℝ) β) (fun y : ℝ ↦ (1 - y / β) ^ β)) :=
      Measurable.indicator (by fun_prop) measurableSet_Ico
    exact (((hm1.mul hm2).mul hm3).mul hm4).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with β hβ
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx0 : 0 ≤ x := hx
    have hpow_nonneg : 0 ≤ x ^ j := pow_nonneg hx0 j
    have hrpow_nonneg : 0 ≤ x ^ (α i) := Real.rpow_nonneg hx0 (α i)
    have hind_nonneg := indicator_one_sub_div_rpow_nonneg β x
    have hind_le := indicator_one_sub_div_rpow_le_exp_neg β x
    have hpoly_le := hQ β hβ x hx0
    have hQ_nonneg : 0 ≤ Q.eval x := le_trans (abs_nonneg _) hpoly_le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hpow_nonneg, abs_of_nonneg hrpow_nonneg, abs_of_nonneg hind_nonneg]
    calc
      x ^ j * |(rescaledJacobiPineiroPoly α β n i).eval x| * x ^ α i *
          Set.indicator (Set.Ico (0 : ℝ) β) (fun y ↦ (1 - y / β) ^ β) x
        ≤ x ^ j * Q.eval x * x ^ α i * Real.exp (-x) := by
            refine mul_le_mul ?_ hind_le hind_nonneg
              (mul_nonneg (mul_nonneg hpow_nonneg hQ_nonneg) hrpow_nonneg)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly_le hpow_nonneg) hrpow_nonneg
      _ = x ^ j * Q.eval x * (Real.exp (-x) * x ^ α i) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have h1 := ((tendsto_rescaledJacobiPineiroPoly_eval_atTop hα n i x).const_mul
      (x ^ j)).mul_const (x ^ (α i))
    have h2 := tendsto_indicator_one_sub_div_rpow_atTop hx
    have hmul := h1.mul h2
    have hlim_eq :
        x ^ j * (laguerreITypeIPoly α n i).eval x * x ^ (α i) * Real.exp (-x) =
          x ^ j * (laguerreITypeIPoly α n i).eval x * laguerreIWeight α i x := by
      rw [laguerreIWeight_apply]
      ring
    rwa [hlim_eq] at hmul

/-- Combined scaling limit of `(1 / β ^ (|n| - 1 - j))` times the `i`-th Jacobi--Piñeiro moment
integral to the `i`-th Laguerre of the first kind moment integral for `j < multiIndexNorm n`. -/
theorem tendsto_div_pow_mul_integral_jacobiPineiro_atTop {p : ℕ} {α : Fin p → ℝ}
    (hα : ∀ k : Fin p, -1 < α k) {n : Fin p → ℕ} (i : Fin p) {j : ℕ}
    (hj : j < multiIndexNorm n) :
    Filter.Tendsto
      (fun β : ℝ ↦
        (1 / β ^ (multiIndexNorm n - 1 - j)) *
          ∫ y in Set.Icc (0 : ℝ) 1,
            y ^ j * (jacobiPineiroTypeIPoly α β n i).eval y * jacobiPineiroWeight α i y
              ∂(jacobiPineiroMeasure β))
      Filter.atTop
      (nhds
        (∫ x in Set.Ici (0 : ℝ),
          x ^ j * (laguerreITypeIPoly α n i).eval x * laguerreIWeight α i x)) := by
  have h1 := tendsto_jacobiPineiroIntegralPrefactor_atTop α i hj
  have h2 := tendsto_integral_rescaledJacobiPineiroPoly_atTop hα n i j
  have hmul := h1.mul h2
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (div_pow_mul_integral_jacobiPineiro_eq hα hβ n i j).symm

end Papers.arxiv_2310_18294

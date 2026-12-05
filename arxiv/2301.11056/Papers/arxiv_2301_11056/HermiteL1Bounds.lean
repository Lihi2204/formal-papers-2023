module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Lower Bound in the
   $abc$ Conjecture", arXiv:2301.11056 (v1), https://arxiv.org/abs/2301.11056v1, DOI:
   https://doi.org/10.4153/S0008439523000784. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.L1MinkowskiHlawka
public import PaperLib.NumberTheory.GeometryOfNumbers.RankinL1Bound
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# $\ell_1$ Hermite Constant Bounds and Rankin Optimization

This module formalizes Subsection 2.3 of Curtis Bright,
*A new lower bound in the $abc$ conjecture* (`arXiv:2301.11056`, lines 232–270):

1. **Rankin's upper bound and asymptotic equivalence (`rankin_l1HermiteConst_le`,
   `rankin_bound_isEquivalent`, Lemma 2.3 / )**: for all $n \ge 1$ and
   $x \in [1/2, 1]$,
   $$\delta_n \le \left(\frac{2-x}{1-x}\right)^{x-1}
     \left(\frac{1+xn}{x}\Gamma(xn+1)\right)^{1/n} \frac{n^{1-x}}{\Gamma(x+1)}
     \sim \left(\frac{2-x}{1-x}\right)^{x-1} \left(\frac{x}{e}\right)^x \frac{n}{\Gamma(x+1)}.$$
2. **Permissible asymptotic slope (`exists_maxOn_rankinDelta_permissible`,
   Corollary 2.4 / )**: $\Delta(x) = \left(\frac{1-x}{2-x}\right)^{x-1}
   \left(\frac{e}{x}\right)^x \Gamma(x+1)$ attains its maximum on $[1/2, 1]$ at some $x_0$ with
   $\Delta(x_0) > 3.65931$, yielding $\delta_n \le n / \Delta(x_0) + O(\log n)$.
3. **$\ell_1$ Minkowski--Hlawka lower bound and upper limit (`minkowski_hlawka_l1HermiteConst_ge`,
   `delta_le_two_mul_exp_one`)**: $\delta_n \ge (n!)^{1/n} / 2$ for $n \ge 2$, and any constant
   $\delta > 0$ satisfying $\delta_n \le n / \delta + O(\log n)$ must satisfy $\delta \le 2e$.

## Main declarations

- `rankin_l1HermiteConst_le`
- `rankin_bound_isEquivalent`
- `exists_maxOn_rankinDelta_permissible`
- `minkowski_hlawka_l1HermiteConst_ge`
- `delta_le_two_mul_exp_one`

## Source correspondence

- `abc-lower-clean.tex`, Subsection 2.3:
  `rankin_l1HermiteConst_le`, `rankin_bound_isEquivalent`.
- `abc-lower-clean.tex`, Subsection 2.3:
  `exists_maxOn_rankinDelta_permissible`.
- `abc-lower-clean.tex`, Subsection 2.3 (Minkowski--Hlawka):
  `minkowski_hlawka_l1HermiteConst_ge`, `delta_le_two_mul_exp_one`.
-/

public section

namespace Papers.arxiv_2301_11056

open Asymptotics Filter Topology

/-! ### 1. Rankin's Upper Bound and Asymptotic Equivalence -/

/-- Positivity of the Rankin prefactor `((2 - x) / (1 - x)) ^ (x - 1)` for `x ∈ [1/2, 1]`. -/
private theorem rankinPrefactor_pos {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 < ((2 - x) / (1 - x)) ^ (x - 1) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp
  · have h1 : 0 < 1 - x := by linarith
    have h2 : 0 < 2 - x := by linarith
    exact Real.rpow_pos_of_pos (by positivity) _

/-- `Real.log ((1 + x * n) / x) / n → 0` as `n → ∞` for `x ∈ [1/2, 1]`. -/
private theorem tendsto_log_one_add_mul_div_nat {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.log ((1 + x * (n : ℝ)) / x) / (n : ℝ)) Filter.atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hupper : Tendsto (fun n : ℕ ↦ Real.log 3 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hupper
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      have hge1 : 1 ≤ (1 + x * (n : ℝ)) / x := (one_le_div hx0).mpr (by nlinarith [hx.1])
      exact div_nonneg (Real.log_nonneg hge1) hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hle3n : (1 + x * (n : ℝ)) / x ≤ 3 * (n : ℝ) := by
      rw [div_le_iff₀ hx0]
      nlinarith [hx.1]
    have hlog_le : Real.log ((1 + x * (n : ℝ)) / x) ≤ Real.log 3 + Real.log (n : ℝ) := by
      rw [← Real.log_mul (by norm_num) hn_pos.ne']
      exact Real.log_le_log (by positivity) hle3n
    calc
      Real.log ((1 + x * (n : ℝ)) / x) / (n : ℝ)
        ≤ (Real.log 3 + Real.log (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = Real.log 3 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ) := add_div _ _ _

/-- Stirling error `(Real.log (Real.Gamma (x * n + 1)) - x * n * Real.log (x * n) + x * n) / n → 0`
as `n → ∞` for `x ∈ [1/2, 1]`. -/
private theorem tendsto_stirling_gamma_err {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      (Real.log (Real.Gamma (x * (n : ℝ) + 1)) -
        x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ)) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith [hx.1]
  set C₀ : ℝ := |Real.log (2 * Real.pi) / 2| + 4 + (1 / 2) * Real.log 2
  have hupper : Tendsto (fun n : ℕ ↦ C₀ / (n : ℝ) + (1 / 2) * (Real.log (n : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C₀ / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    simpa using h1.add h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hxn_pos : 0 < x * (n : ℝ) := mul_pos hx0 hn_pos
  set y : ℝ := x * (n : ℝ) + 1
  have hy_ge : (3 / 2 : ℝ) ≤ y := by dsimp only [y]; nlinarith [hx.1]
  have hy_pos : 0 < y := by linarith
  have hGy_pos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy_pos
  have hstirl := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (y : ℂ)) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hy_pos.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hy_pos.ne')
  have hnorm_y : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
  have hnorm_Gy : ‖Complex.Gamma (y : ℂ)‖ = Real.Gamma y := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hGy_pos.le]
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, hnorm_y, hnorm_Gy,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hstirl
  have h2y : 2 / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by linarith)
  have hlog_step : Real.log y - Real.log (x * (n : ℝ)) ≤ 1 / (x * (n : ℝ)) := by
    have h1 : Real.log y - Real.log (x * (n : ℝ)) = Real.log (1 + 1 / (x * (n : ℝ))) := by
      rw [← Real.log_div hy_pos.ne' hxn_pos.ne']
      congr 1; dsimp only [y]; field_simp
    rw [h1]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (x * (n : ℝ)))]
  have hlog_step_nn : 0 ≤ Real.log y - Real.log (x * (n : ℝ)) :=
    sub_nonneg.mpr (Real.log_le_log hxn_pos (by dsimp only [y]; linarith))
  have hmul_step_nn : 0 ≤ x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ))) :=
    mul_nonneg hxn_pos.le hlog_step_nn
  have hmul_step_le : x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ))) ≤ 1 := by
    calc
      x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ)))
        ≤ x * (n : ℝ) * (1 / (x * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_step hxn_pos.le
      _ = 1 := mul_one_div_cancel hxn_pos.ne'
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlogy_le : Real.log y ≤ Real.log 2 + Real.log (n : ℝ) := by
    rw [← Real.log_mul (by norm_num) hn_pos.ne']
    exact Real.log_le_log hy_pos (by dsimp only [y]; nlinarith [hx.2])
  have hdiff_id : Real.log (Real.Gamma y) - x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ) =
      (Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)) +
        Real.log (2 * Real.pi) / 2 +
        x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ))) +
        (1 / 2) * Real.log y - 1 := by
    dsimp only [y]; ring
  have habs_num :
      |Real.log (Real.Gamma y) - x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ)| ≤
        C₀ + (1 / 2) * Real.log (n : ℝ) := by
    rw [hdiff_id]
    have hstirl' :
        |Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)| ≤
          2 / y := by
      simpa only [abs_sub_comm] using hstirl
    have htri :
        |(Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)) +
            Real.log (2 * Real.pi) / 2 +
            x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ))) +
            (1 / 2) * Real.log y - 1| ≤
          |Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)| +
            |Real.log (2 * Real.pi) / 2| +
            |x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ)))| +
            |(1 / 2) * Real.log y| + 1 := by
      calc
        _ ≤ |(Real.log (Real.Gamma y) -
              ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)) +
              Real.log (2 * Real.pi) / 2 +
              x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ))) +
              (1 / 2) * Real.log y| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ |(Real.log (Real.Gamma y) -
              ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)) +
              Real.log (2 * Real.pi) / 2 +
              x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ)))| +
              |(1 / 2) * Real.log y| + 1 := by
            rw [abs_one]; gcongr; exact abs_add_le _ _
        _ ≤ |(Real.log (Real.Gamma y) -
              ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2)) +
              Real.log (2 * Real.pi) / 2| +
              |x * (n : ℝ) * (Real.log y - Real.log (x * (n : ℝ)))| +
              |(1 / 2) * Real.log y| + 1 := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    rw [abs_of_nonneg hmul_step_nn, abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * Real.log y)]
      at htri
    dsimp only [C₀]
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
  calc
    |Real.log (Real.Gamma y) - x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ)| / (n : ℝ)
      ≤ (C₀ + (1 / 2) * Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right habs_num hn_pos.le
    _ = C₀ / (n : ℝ) + (1 / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- Exact exponential expression for the ratio of the Rankin upper bound to its asymptotic
main term for `n ≥ 1`. -/
private theorem rankin_ratio_eq_exp {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (((2 - x) / (1 - x)) ^ (x - 1) *
        ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
        (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1)) /
      (((2 - x) / (1 - x)) ^ (x - 1) * (x / Real.exp 1) ^ x *
        ((n : ℝ) / Real.Gamma (x + 1))) =
      Real.exp (Real.log ((1 + x * (n : ℝ)) / x) / (n : ℝ) +
        (Real.log (Real.Gamma (x * (n : ℝ) + 1)) -
          x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ)) / (n : ℝ)) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hA_ne : ((2 - x) / (1 - x)) ^ (x - 1) ≠ 0 := (rankinPrefactor_pos hx).ne'
  have hGx_ne : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGxn_pos : 0 < Real.Gamma (x * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have harg_pos : 0 < (1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1) := by positivity
  have hxe_pos : 0 < x / Real.exp 1 := by positivity
  have hcancel :
      (((2 - x) / (1 - x)) ^ (x - 1) *
          ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
          (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1)) /
        (((2 - x) / (1 - x)) ^ (x - 1) * (x / Real.exp 1) ^ x *
          ((n : ℝ) / Real.Gamma (x + 1))) =
      (((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
        (n : ℝ) ^ (1 - x)) / ((x / Real.exp 1) ^ x * (n : ℝ)) := by
    field_simp [hA_ne, hGx_ne, hn_pos.ne', (Real.rpow_pos_of_pos hxe_pos x).ne']
  rw [hcancel, Real.rpow_def_of_pos harg_pos, Real.rpow_def_of_pos hn_pos,
    Real.rpow_def_of_pos hxe_pos, ← Real.exp_add,
    Real.log_mul (by positivity) hGxn_pos.ne',
    Real.log_div hx0.ne' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul hx0.ne' hn_pos.ne']
  have hden : Real.exp ((Real.log x - 1) * x) * (n : ℝ) =
      Real.exp ((Real.log x - 1) * x + Real.log (n : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hn_pos]
  rw [hden, ← Real.exp_sub]
  congr 1
  field_simp [hn_pos.ne']
  ring

/-- Rankin's upper bound on the $\ell_1$ Hermite constant. -/
theorem rankin_l1HermiteConst_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ZLattice.l1HermiteConst n ≤
      ((2 - x) / (1 - x)) ^ (x - 1) *
        ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
        (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1) :=
  ZLattice.l1HermiteConst_le_rankin hn hx

/-- Asymptotic equivalence of Rankin's upper bound. -/
theorem rankin_bound_isEquivalent {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (fun n : ℕ ↦
      ((2 - x) / (1 - x)) ^ (x - 1) *
        ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
        (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1)) ~[Filter.atTop]
      fun n : ℕ ↦
        ((2 - x) / (1 - x)) ^ (x - 1) * (x / Real.exp 1) ^ x *
          ((n : ℝ) / Real.Gamma (x + 1)) := by
  have hne : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 - x) / (1 - x)) ^ (x - 1) * (x / Real.exp 1) ^ x *
        ((n : ℝ) / Real.Gamma (x + 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hx0 : 0 < x := by linarith [hx.1]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hA_pos : 0 < ((2 - x) / (1 - x)) ^ (x - 1) := rankinPrefactor_pos hx
    have hxe_pos : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (by positivity) x
    have hGx_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact ne_of_gt (by positivity)
  rw [isEquivalent_iff_tendsto_one hne]
  have htend_exp :
      Tendsto (fun n : ℕ ↦
        Real.exp (Real.log ((1 + x * (n : ℝ)) / x) / (n : ℝ) +
          (Real.log (Real.Gamma (x * (n : ℝ) + 1)) -
            x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ)) / (n : ℝ)))
        Filter.atTop (𝓝 1) := by
    have hsum :
        Tendsto (fun n : ℕ ↦
          Real.log ((1 + x * (n : ℝ)) / x) / (n : ℝ) +
            (Real.log (Real.Gamma (x * (n : ℝ) + 1)) -
              x * (n : ℝ) * Real.log (x * (n : ℝ)) + x * (n : ℝ)) / (n : ℝ))
          Filter.atTop (𝓝 0) := by
      simpa using (tendsto_log_one_add_mul_div_nat hx).add (tendsto_stirling_gamma_err hx)
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hsum
    rwa [Real.exp_zero] at hcomp
  refine htend_exp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (rankin_ratio_eq_exp hx hn).symm

/-! ### 2. Maximum of Rankin's Constant on `[1/2, 1]` -/

/-- Continuity of `ZLattice.rankinDelta` on the closed interval `[1/2, 1]`. -/
private theorem continuousOn_rankinDelta :
    ContinuousOn ZLattice.rankinDelta (Set.Icc (1 / 2 : ℝ) 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ ((1 - t) / (2 - t)) ^ (t - 1))
      (Set.Icc (1 / 2 : ℝ) 1) := by
    have hcont_alt : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-((1 - t) * Real.log (1 - t)) + (1 - t) * Real.log (2 - t)))
        (Set.Icc (1 / 2 : ℝ) 1) := by
      refine Real.continuous_exp.continuousOn.comp (ContinuousOn.add ?_ ?_)
        (Set.mapsTo_univ _ _)
      · exact (Continuous.comp Real.continuous_mul_log
          (continuous_const.sub continuous_id)).neg.continuousOn
      · refine (continuous_const.sub continuous_id).continuousOn.mul ?_
        refine Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro t ht
        exact ne_of_gt (by linarith [ht.2])
    refine hcont_alt.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp
    · have h1t : 0 < 1 - t := by linarith
      have h2t : 0 < 2 - t := by linarith
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div h1t.ne' h2t.ne']
      congr 1
      ring
  have h2 : ContinuousOn (fun t : ℝ ↦ (Real.exp 1 / t) ^ t) (Set.Icc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.rpow
      (continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt (by linarith [ht.1]))
      continuousOn_id (fun t ht ↦ Or.inl ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    positivity
  have h3 : ContinuousOn (fun t : ℝ ↦ Real.Gamma (t + 1)) (Set.Icc (1 / 2 : ℝ) 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (Real.differentiableAt_Gamma fun m ↦ ?_).continuousAt.comp
      (continuousAt_id.add continuousAt_const)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [ht.1]
  exact (h1.mul h2).mul h3

/-- Attainment of the maximum of `ZLattice.rankinDelta` on `[1/2, 1]` with numerical lower bound
`3.65931` and permissible slope bound. -/
theorem exists_maxOn_rankinDelta_permissible :
    ∃ x₀ ∈ Set.Icc (1 / 2 : ℝ) 1,
      IsMaxOn ZLattice.rankinDelta (Set.Icc (1 / 2 : ℝ) 1) x₀ ∧
      (365931 / 100000 : ℝ) < ZLattice.rankinDelta x₀ ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
        ZLattice.l1HermiteConst n ≤ (n : ℝ) / ZLattice.rankinDelta x₀ + C * Real.log n := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num)) continuousOn_rankinDelta
  have hmem : (645467 / 1000000 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgt : (365931 / 100000 : ℝ) < ZLattice.rankinDelta x₀ :=
    ZLattice.rankinDelta_opt_gt.trans_le (hmax hmem)
  obtain ⟨C, hC⟩ := ZLattice.exists_l1MinNorm_le_rankin_const hx₀
  exact ⟨x₀, hx₀, hmax, hgt, C, Filter.eventually_atTop.mpr ⟨2, hC⟩⟩

/-! ### 3. $\ell_1$ Minkowski--Hlawka Lower Bound and Upper Limit -/

/-- The $\ell_1$ Minkowski--Hlawka lower bound `(n!) ^ (1 / n) / 2 ≤ δ_n` for `2 ≤ n`. -/
theorem minkowski_hlawka_l1HermiteConst_ge {n : ℕ} (hn : 2 ≤ n) :
    (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2 ≤ ZLattice.l1HermiteConst n :=
  ZLattice.factorial_rpow_div_two_le_l1HermiteConst hn

/-- Upper limit `δ ≤ 2e` for any permissible constant in `δ_n ≤ n / δ + O(log n)`. -/
theorem delta_le_two_mul_exp_one {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C * Real.log n) :
    δ ≤ 2 * Real.exp 1 :=
  ZLattice.le_two_mul_exp_one_of_l1HermiteConst_le hδ hbound

end Papers.arxiv_2301_11056

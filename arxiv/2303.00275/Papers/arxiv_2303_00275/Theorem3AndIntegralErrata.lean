module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim, Dae San Kim, and Hye Kyung Kim, "Multi-Stirling
numbers of the second kind", arXiv:2303.00275 (2023-03-01),
https://arxiv.org/abs/2303.00275. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_00275/README.md. -/

public import Papers.arxiv_2303_00275.Defs
public import Papers.arxiv_2303_00275.MultiPolylogSeries
public import Papers.arxiv_2303_00275.MultiSpecialNumbers

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Equation (21) Integral Erratum and Theorem 3 Disproofs & Repairs (`arXiv:2303.00275`)

Formalization of the errata, counterexamples, and sharp repairs for Equation (21) and Theorem 3
(Equations (26)–(27)) of Taekyun Kim, Dae San Kim, and Hye Kyung Kim, *Multi-Stirling numbers of
the second kind* (`arXiv:2303.00275`), strictly inside `namespace Papers.arxiv_2303_00275`:

1. **Equation (21) integral erratum & repair (`main.tex`, line 245)**:
   `eq21_integral_counterexample` and `eq21_real_integral_counterexample` show that omitting
   $e^x \frac{d}{dx}$ makes $\int_0^1 \mathrm{Li}_{1, 1}(1 - e^{1 - e^x})\, dx \neq
   \frac{1}{2}(e - 1)^2$, while `eq21_repaired_integral` and `eq21_repaired_integral_closed_form`
   establish $\mathrm{Li}_{1, 1}(1 - e^{1 - e^t}) =
   \int_0^t e^x \mathrm{Li}_1(1 - e^{1 - e^x})\, dx = \frac{1}{2}(e^t - 1)^2$ for $t \ge 0$.
2. **Equation (26) and Theorem 3 disproofs & repairs (`main.tex`, lines 310–357)**:
   `subst_exp_sub_one_multiBernoulliSeries` and `coeff_subst_exp_sub_one_multiBernoulliSeries`
   establish \eqref{eq26}; `theorem3_part1_not_summable`, `theorem3_part1_tsum_counterexample`,
   and `theorem3_part1_disproof` refute Part 1; `theorem3_part2_counterexample_zero`,
   `theorem3_part2_counterexample_pos`, and `theorem3_part2_disproof` refute Part 2; and
   `repaired_theorem3`, `repaired_theorem3_lt`, and `sum_multiBernoulli_mul_stirlingSecond`
   establish the cleared-denominator Touchard identity and direct finite closed form.
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open Finset PaperLib

/-! ### Private algebraic and analytic helpers -/

private lemma constantCoeff_exp_sub_one :
    PowerSeries.constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by
  simp [PowerSeries.constantCoeff_exp]

private lemma constantCoeff_one_sub_exp :
    PowerSeries.constantCoeff (1 - PowerSeries.exp ℚ) = 0 := by
  simp [PowerSeries.constantCoeff_exp]

private lemma hasSubst_one_sub_exp : PowerSeries.HasSubst (1 - PowerSeries.exp ℚ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_exp

private lemma constantCoeff_innerExpSub :
    PowerSeries.constantCoeff (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) = 0 := by
  have h0 : MvPowerSeries.constantCoeff (1 - PowerSeries.exp ℚ) = 0 := by
    rw [← PowerSeries.constantCoeff_eq, constantCoeff_one_sub_exp]
  rw [map_sub, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
    PowerSeries.constantCoeff_exp, Algebra.algebraMap_self_apply, sub_self]

private lemma hasSubst_innerExpSub :
    PowerSeries.HasSubst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_innerExpSub

private lemma constantCoeff_one_sub_exp_neg :
    PowerSeries.constantCoeff (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = 0 := by
  rw [map_sub, PowerSeries.constantCoeff_one, PowerSeries.evalNegHom,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, sub_self]

private lemma hasSubst_one_sub_exp_neg :
    PowerSeries.HasSubst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_exp_neg

private lemma subst_exp_sub_one_evalNegHom_exp :
    (PowerSeries.evalNegHom (PowerSeries.exp ℚ)).subst (PowerSeries.exp ℚ - 1) =
      (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hexp : PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
      (PowerSeries.exp ℚ).subst (-PowerSeries.X) := by
    rw [PowerSeries.evalNegHom, PowerSeries.rescale_eq_subst, neg_one_smul]
  have hneg : (-PowerSeries.X : PowerSeries ℚ).subst (PowerSeries.exp ℚ - 1) =
      1 - PowerSeries.exp ℚ := by
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.exp_sub_one, map_neg,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one]
    ring
  rw [hexp, PowerSeries.subst_comp_subst_apply hnegX PowerSeries.HasSubst.exp_sub_one, hneg]

private lemma coeff_one_innerExpSub :
    PowerSeries.coeff 1 (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) = 1 := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right Nat.one_ne_zero, zero_sub,
    PowerSeries.coeff_one_subst constantCoeff_one_sub_exp, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_exp, map_sub, PowerSeries.coeff_one,
    ite_eq_right Nat.one_ne_zero, PowerSeries.coeff_exp]
  norm_num

private lemma multiStirlingSecond_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiStirlingSecond k n = 0 := by
  have hdvd : (PowerSeries.X : PowerSeries ℚ) ^ k.length ∣ multiStirlingSecondSeries k := by
    rw [multiStirlingSecondSeries_def]
    exact PowerSeries.X_pow_dvd_subst constantCoeff_innerExpSub
      ⟨shiftedMultiLogSeries k, (X_pow_mul_shiftedMultiLogSeries k).symm⟩
  rw [multiStirlingSecond_def, PowerSeries.X_pow_dvd_iff.mp hdvd n h, mul_zero]

private lemma multiStirlingSecond_length (k : List ℤ) :
    multiStirlingSecond k k.length = (k.length.factorial : ℚ) * multiLogCoeff k k.length := by
  have hord : (k.length : ℕ∞) ≤ (multiLogSeries ℚ k).order :=
    PowerSeries.nat_le_order _ _ fun m hm ↦ by
      rw [coeff_multiLogSeries, Algebra.algebraMap_self, RingHom.id_apply]
      exact multiLogCoeff_eq_zero_of_lt hm
  rw [multiStirlingSecond_def, multiStirlingSecondSeries_def,
    PowerSeries.coeff_subst_eq_mul_pow constantCoeff_innerExpSub hord, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_multiLogSeries, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_one_innerExpSub, one_pow, mul_one]

private lemma multiStirlingSecond_length_ne_zero (k : List ℤ) :
    multiStirlingSecond k k.length ≠ 0 := by
  rw [multiStirlingSecond_length]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.length))
    (multiLogCoeff_length_ne_zero k)

private lemma subst_exp_neg_natCast_mul_exp_sub_one (l : ℕ) :
    ((PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ l =
      PowerSeries.mk fun j : ℕ ↦
        (j.factorial : ℚ)⁻¹ * Combinatorics.touchardBellPoly j (-l : ℚ) := by
  have hpow : ((PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ l =
      (PowerSeries.exp ℚ).subst (PowerSeries.expGenSeries fun _ ↦ (-l : ℚ)) := by
    have hhas : PowerSeries.HasSubst ((l : ℚ) • PowerSeries.X : PowerSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have hgen : PowerSeries.expGenSeries (fun _ ↦ (-l : ℚ)) =
        (-l : ℚ) • (PowerSeries.exp ℚ - 1) := by
      ext m
      cases m with
      | zero => simp [PowerSeries.constantCoeff_exp]
      | succ m =>
        rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_smul, map_sub,
          PowerSeries.coeff_exp, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
          sub_zero, smul_eq_mul]
        simp [mul_comm]
    have harg : PowerSeries.subst (1 - PowerSeries.exp ℚ)
        ((l : ℚ) • PowerSeries.X : PowerSeries ℚ) =
        PowerSeries.expGenSeries (fun _ ↦ (-l : ℚ)) := by
      rw [hgen, PowerSeries.subst_smul hasSubst_one_sub_exp,
        PowerSeries.subst_X hasSubst_one_sub_exp, PowerSeries.smul_eq_C_mul,
        PowerSeries.smul_eq_C_mul, map_neg]
      ring
    rw [← PowerSeries.subst_pow hasSubst_one_sub_exp, PowerSeries.exp_pow_eq_rescale_exp,
      PowerSeries.rescale_eq_subst]
    change PowerSeries.subst (1 - PowerSeries.exp ℚ)
        (PowerSeries.subst ((l : ℚ) • PowerSeries.X : PowerSeries ℚ) (PowerSeries.exp ℚ)) = _
    rw [PowerSeries.subst_comp_subst_apply hhas hasSubst_one_sub_exp, harg]
  rw [hpow, PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]
  ext j
  simp [PowerSeries.coeff_completeBellSeries,
    Combinatorics.completeBellPoly_const_eq_touchardBellPoly]

private lemma norm_one_sub_innerExpSub_lt_one {x : ℝ} (hx : 0 ≤ x) :
    ‖((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)‖ < 1 := by
  have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hexp_pos : 0 < Real.exp (1 - Real.exp x) := Real.exp_pos _
  have hexp_le_one : Real.exp (1 - Real.exp x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

private lemma neg_log_one_sub_innerExpSub (x : ℝ) :
    -Complex.log (1 - ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)) =
      ((Real.exp x - 1 : ℝ) : ℂ) := by
  have hsub : (1 - ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)) =
      ((Real.exp (1 - Real.exp x) : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast
  ring

private lemma multiplePolylog_one_innerExpSub {x : ℝ} (hx : 0 ≤ x) :
    MultipleZeta.multiplePolylog [1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ) =
      ((Real.exp x - 1 : ℝ) : ℂ) := by
  have hpoly := MultipleZeta.multiplePolylog_replicate_one 1 (norm_one_sub_innerExpSub_lt_one hx)
  rw [List.replicate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    neg_log_one_sub_innerExpSub] at hpoly
  exact hpoly

private lemma multiplePolylog_two_ones_innerExpSub {x : ℝ} (hx : 0 ≤ x) :
    MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ) =
      (((Real.exp x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hpoly := MultipleZeta.multiplePolylog_replicate_one 2 (norm_one_sub_innerExpSub_lt_one hx)
  rw [show List.replicate 2 1 = [1, 1] from rfl, neg_log_one_sub_innerExpSub] at hpoly
  rw [hpoly]
  push_cast
  norm_num [Nat.factorial]

/-! ### Equation (21) integral erratum and repair (`main.tex`, line 245) -/

/-- Real-part counterexample showing the omitted $e^x \frac{d}{dx}$ in the middle integrand of
equation (21) of `arXiv:2303.00275` (line 245):
$\mathrm{Re}\int_0^1 \mathrm{Li}_{1, 1}(1 - e^{1 - e^x})\, dx \neq \frac{1}{2!}(e^1 - 1)^2$. -/
theorem eq21_real_integral_counterexample :
    (∫ x in (0 : ℝ)..1,
        (MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)).re) ≠
      (Real.exp 1 - 1) ^ 2 / 2 := by
  have hcongr : Set.EqOn
      (fun x : ℝ ↦
        (MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)).re)
      (fun x : ℝ ↦ (Real.exp x - 1) ^ 2 / 2) (Set.Icc 0 1) := by
    intro x hx
    dsimp only
    rw [multiplePolylog_two_ones_innerExpSub hx.1, Complex.ofReal_re]
  rw [intervalIntegral.integral_congr (fun x hx ↦ hcongr (by simpa using hx))]
  have hcont : Continuous (fun x : ℝ ↦ (Real.exp x - 1) ^ 2 / 2) := by fun_prop
  have hmono : MonotoneOn (fun x : ℝ ↦ (Real.exp x - 1) ^ 2 / 2) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have h1 : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx.1]
    have h2 : Real.exp x - 1 ≤ Real.exp y - 1 := by linarith [Real.exp_le_exp.mpr hxy]
    nlinarith
  have h12 : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), (Real.exp x - 1) ^ 2 / 2) ≤
      (1 / 2 - 0) * ((Real.exp (1 / 2) - 1) ^ 2 / 2) := by
    rw [← show (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), ((Real.exp (1 / 2) - 1) ^ 2 / 2 : ℝ)) =
        (1 / 2 - 0) * ((Real.exp (1 / 2) - 1) ^ 2 / 2) by simp; ring]
    exact intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx ↦ hmono ⟨hx.1, by linarith [hx.2]⟩
      ⟨by norm_num, by norm_num⟩ hx.2
  have h21 : (∫ x in (1 / 2 : ℝ)..1, (Real.exp x - 1) ^ 2 / 2) ≤
      (1 - 1 / 2) * ((Real.exp 1 - 1) ^ 2 / 2) := by
    rw [← show (∫ _ in (1 / 2 : ℝ)..1, ((Real.exp 1 - 1) ^ 2 / 2 : ℝ)) =
        (1 - 1 / 2) * ((Real.exp 1 - 1) ^ 2 / 2) by simp; ring]
    exact intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx ↦ hmono ⟨by linarith [hx.1], hx.2⟩
      ⟨by norm_num, by norm_num⟩ hx.2
  have hsplit : (∫ x in (0 : ℝ)..1, (Real.exp x - 1) ^ 2 / 2) =
      (∫ x in (0 : ℝ)..(1 / 2 : ℝ), (Real.exp x - 1) ^ 2 / 2) +
        (∫ x in (1 / 2 : ℝ)..1, (Real.exp x - 1) ^ 2 / 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hlt : (Real.exp (1 / 2) - 1) ^ 2 / 2 < (Real.exp 1 - 1) ^ 2 / 2 := by
    have h0 : 0 ≤ Real.exp (1 / 2) - 1 := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_strictMono (by norm_num)
    nlinarith
  linarith

/-- Direct complex counterexample showing the omitted $e^x \frac{d}{dx}$ in the middle integrand
of equation (21) of `arXiv:2303.00275` (line 245):
$\int_0^1 \mathrm{Li}_{1, 1}(1 - e^{1 - e^x})\, dx \neq \frac{1}{2!}(e^1 - 1)^2$. -/
theorem eq21_integral_counterexample :
    (∫ x in (0 : ℝ)..1,
        MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)) ≠
      (((Real.exp 1 - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  have hcongr : Set.EqOn
      (fun x : ℝ ↦
        MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))
      (fun x : ℝ ↦ (((Real.exp x - 1) ^ 2 / 2 : ℝ) : ℂ)) (Set.Icc 0 1) := fun x hx ↦
    multiplePolylog_two_ones_innerExpSub hx.1
  have h1 : (∫ x in (0 : ℝ)..1,
      MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)) =
      (((∫ x in (0 : ℝ)..1, (Real.exp x - 1) ^ 2 / 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ hcongr (by simpa using hx)),
      intervalIntegral.integral_ofReal]
  have h2 : (∫ x in (0 : ℝ)..1,
      (MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)).re) =
      ∫ x in (0 : ℝ)..1, (Real.exp x - 1) ^ 2 / 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have h3 :
          MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ) =
            (((Real.exp x - 1) ^ 2 / 2 : ℝ) : ℂ) := hcongr (by simpa using hx)
      rw [h3, Complex.ofReal_re]
  rw [h1, Complex.ofReal_re] at hre
  exact eq21_real_integral_counterexample (h2.trans hre)

/-- Closed-form evaluation of the repaired integral in equation (21) for all $t \ge 0$:
$\int_0^t e^x \mathrm{Li}_1(1 - e^{1 - e^x})\, dx = \frac{1}{2}(e^t - 1)^2$. -/
theorem eq21_repaired_integral_closed_form {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..t,
        ((Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))) =
      (((Real.exp t - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hcongr : Set.EqOn
      (fun x : ℝ ↦
        (Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))
      (fun x : ℝ ↦ (((Real.exp x * (Real.exp x - 1) : ℝ) : ℂ))) (Set.uIcc 0 t) := by
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    dsimp only
    rw [multiplePolylog_one_innerExpSub hx.1]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ (((Real.exp y - 1) ^ 2 / 2 : ℝ) : ℂ))
        (((Real.exp x * (Real.exp x - 1) : ℝ) : ℂ)) x := by
    intro x
    have hreal : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 2 / 2)
        (Real.exp x * (Real.exp x - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y - 1) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).sub_const 1
      have h2 : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 2)
          (2 * (Real.exp x - 1) ^ 1 * Real.exp x) x := h1.fun_pow 2
      convert h2.div_const 2 using 1
      ring
    exact hreal.ofReal_comp
  have hcont : ContinuousOn (fun x : ℝ ↦ (((Real.exp x * (Real.exp x - 1) : ℝ) : ℂ)))
      (Set.uIcc 0 t) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      (((Real.exp x * (Real.exp x - 1) : ℝ) : ℂ))).continuousOn
  rw [intervalIntegral.integral_deriv_eq_sub' (fun y : ℝ ↦ (((Real.exp y - 1) ^ 2 / 2 : ℝ) : ℂ))
    (funext fun x ↦ (hderiv x).deriv) (fun x _ ↦ (hderiv x).differentiableAt) hcont]
  simp

/-- Repaired equation (21) of `arXiv:2303.00275` (line 245) for all $t \ge 0$:
$\mathrm{Li}_{1, 1}(1 - e^{1 - e^t}) = \int_0^t e^x \mathrm{Li}_1(1 - e^{1 - e^x})\, dx$. -/
theorem eq21_repaired_integral {t : ℝ} (ht : 0 ≤ t) :
    MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp t) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..t,
        ((Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ)) :=
  (multiplePolylog_two_ones_innerExpSub ht).trans (eq21_repaired_integral_closed_form ht).symm

/-- Integral recurrence and closed-form evaluation at depth $3$ (`\eqref{eq22}`, `main.tex`
lines 251–255) for all $t \ge 0$:
$\mathrm{Li}_{1, 1, 1}(1 - e^{1 - e^t}) = \int_0^t e^x \mathrm{Li}_{1, 1}(1 - e^{1 - e^x})\, dx =
\frac{1}{3!}(e^t - 1)^3$. -/
theorem eq22_integral_identity {t : ℝ} (ht : 0 ≤ t) :
    MultipleZeta.multiplePolylog [1, 1, 1] ((1 - Real.exp (1 - Real.exp t) : ℝ) : ℂ) =
      (∫ x in (0 : ℝ)..t,
        ((Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))) ∧
      (∫ x in (0 : ℝ)..t,
        ((Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))) =
        (((Real.exp t - 1) ^ 3 / 6 : ℝ) : ℂ) := by
  have hclosed_lhs :
      MultipleZeta.multiplePolylog [1, 1, 1] ((1 - Real.exp (1 - Real.exp t) : ℝ) : ℂ) =
        (((Real.exp t - 1) ^ 3 / 6 : ℝ) : ℂ) := by
    have hpoly := MultipleZeta.multiplePolylog_replicate_one 3 (norm_one_sub_innerExpSub_lt_one ht)
    rw [show List.replicate 3 1 = [1, 1, 1] from rfl, neg_log_one_sub_innerExpSub] at hpoly
    rw [hpoly]
    push_cast
    norm_num [Nat.factorial]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦
        (Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))
      (fun x : ℝ ↦ (((Real.exp x * ((Real.exp x - 1) ^ 2 / 2) : ℝ) : ℂ))) (Set.uIcc 0 t) := by
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    dsimp only
    rw [multiplePolylog_two_ones_innerExpSub hx.1]
    push_cast
    ring
  have hint :
      (∫ x in (0 : ℝ)..t,
        ((Real.exp x : ℂ) *
          MultipleZeta.multiplePolylog [1, 1] ((1 - Real.exp (1 - Real.exp x) : ℝ) : ℂ))) =
        (((Real.exp t - 1) ^ 3 / 6 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun y : ℝ ↦ (((Real.exp y - 1) ^ 3 / 6 : ℝ) : ℂ))
          (((Real.exp x * ((Real.exp x - 1) ^ 2 / 2) : ℝ) : ℂ)) x := by
      intro x
      have hreal : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 3 / 6)
          (Real.exp x * ((Real.exp x - 1) ^ 2 / 2)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y - 1) (Real.exp x) x :=
          (Real.hasDerivAt_exp x).sub_const 1
        have h2 : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 3)
            (3 * (Real.exp x - 1) ^ 2 * Real.exp x) x := h1.fun_pow 3
        convert h2.div_const 6 using 1
        ring
      exact hreal.ofReal_comp
    have hcont : ContinuousOn
        (fun x : ℝ ↦ (((Real.exp x * ((Real.exp x - 1) ^ 2 / 2) : ℝ) : ℂ))) (Set.uIcc 0 t) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (((Real.exp x * ((Real.exp x - 1) ^ 2 / 2) : ℝ) : ℂ))).continuousOn
    rw [intervalIntegral.integral_deriv_eq_sub' (fun y : ℝ ↦ (((Real.exp y - 1) ^ 3 / 6 : ℝ) : ℂ))
      (funext fun x ↦ (hderiv x).deriv) (fun x _ ↦ (hderiv x).differentiableAt) hcont]
    simp
  exact ⟨hclosed_lhs.trans hint.symm, hint⟩

/-! ### Equation (26) and Theorem 3 disproofs and repairs (`main.tex`, lines 310–357) -/

/-- Left-hand generating series identity for equation (26) of `arXiv:2303.00275`:
$(1 - e^{1 - e^X})^{|k|} \mathcal{B}^{(k)}(e^X - 1) = \mathcal{S}_2^{(k)}(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem subst_exp_sub_one_multiBernoulliSeries (k : List ℤ) :
    (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ k.length *
        (multiBernoulliSeries k).subst (PowerSeries.exp ℚ - 1) =
      multiStirlingSecondSeries k := by
  have hL := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1))
    (one_sub_exp_neg_pow_mul_multiBernoulliSeries k)
  have hsub1 : ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ k.length).subst
      (PowerSeries.exp ℚ - 1) =
      (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ k.length := by
    rw [PowerSeries.subst_pow PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_one,
      subst_exp_sub_one_evalNegHom_exp]
  have hsub2 :
      PowerSeries.subst (PowerSeries.exp ℚ - 1)
          (PowerSeries.subst ((1 : PowerSeries ℚ) - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
            (multiLogSeries ℚ k)) =
        multiStirlingSecondSeries k := by
    rw [PowerSeries.subst_comp_subst_apply hasSubst_one_sub_exp_neg
        PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_one,
      subst_exp_sub_one_evalNegHom_exp, ← multiStirlingSecondSeries_def]
  change PowerSeries.subst (PowerSeries.exp ℚ - 1) _ =
      PowerSeries.subst (PowerSeries.exp ℚ - 1)
        (PowerSeries.subst ((1 : PowerSeries ℚ) - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
          (multiLogSeries ℚ k)) at hL
  rwa [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one, hsub1, hsub2] at hL

/-- Binomial-Touchard power expansion of $(1 - e^{1 - e^X})^r$ in $\mathbb{Q}\llbracket X
\rrbracket$:
$(1 - e^{1 - e^X})^r = \sum_{j=0}^{\infty}
\left(\sum_{l=0}^r (-1)^l \binom{r}{l} T_j(-l)\right) \frac{X^j}{j!}$. -/
theorem one_sub_innerExpSub_pow_eq_mk_touchard (r : ℕ) :
    (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ r =
      PowerSeries.mk fun j : ℕ ↦ (j.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (r + 1), (-1 : ℚ) ^ l * (r.choose l : ℚ) *
          Combinatorics.touchardBellPoly j (-l : ℚ) := by
  have hbin : (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ r =
      ∑ l ∈ Finset.range (r + 1),
        ((-1 : ℚ) ^ l * (r.choose l : ℚ)) •
          ((PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) ^ l := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, PowerSeries.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [hbin]
  ext j
  rw [map_sum, PowerSeries.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, subst_exp_neg_natCast_mul_exp_sub_one,
    PowerSeries.coeff_mk]
  ring

/-- Coefficient expansion of $\mathcal{B}^{(k)}(e^X - 1)$ (equation (26) of `arXiv:2303.00275`):
$[X^n] \mathcal{B}^{(k)}(e^X - 1) = \frac{1}{n!} \sum_{m=0}^n B_m^{(k)}
\genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem coeff_subst_exp_sub_one_multiBernoulliSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n ((multiBernoulliSeries k).subst (PowerSeries.exp ℚ - 1)) =
      (n.factorial : ℚ)⁻¹ *
        ∑ m ∈ Finset.range (n + 1), multiBernoulli k m * (Nat.stirlingSecond n m : ℚ) := by
  rw [PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_exp_sub_one n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← multiBernoulli_div_factorial, smul_eq_mul,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply]
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Counterexample showing non-summability of the $l$-series in Theorem 3 (Part 1) of
`arXiv:2303.00275` (line 345) for **every** nonempty index list $k \neq []$ at $n = |k|$. -/
theorem theorem3_part1_not_summable {k : List ℤ} (hk : k ≠ []) :
    ¬ Summable fun l : ℕ ↦
      ∑ j ∈ Finset.range (k.length - k.length + 1),
        (((k.length + l - 1).choose l : ℝ)) * Combinatorics.touchardBellPoly j (-l : ℝ) *
          (k.length.choose j : ℝ) * (multiStirlingSecond k (k.length - j) : ℝ) := by
  intro hsumm
  have hpos : 0 < |(multiStirlingSecond k k.length : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (multiStirlingSecond_length_ne_zero k))
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp hsumm.tendsto_atTop_zero) _ hpos
  have hbound : |(multiStirlingSecond k k.length : ℝ)| ≤
      ‖∑ j ∈ Finset.range (k.length - k.length + 1),
        (((k.length + L - 1).choose L : ℝ)) * Combinatorics.touchardBellPoly j (-L : ℝ) *
          (k.length.choose j : ℝ) * (multiStirlingSecond k (k.length - j) : ℝ)‖ := by
    conv_rhs =>
      rw [Nat.sub_self, Finset.range_one, Finset.sum_singleton, Combinatorics.touchardBellPoly_zero,
        Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg ((k.length + L - 1).choose L))]
    have hch : (1 : ℝ) ≤ (((k.length + L - 1).choose L : ℕ) : ℝ) := by
      have hkpos : 1 ≤ k.length := List.length_pos_of_ne_nil hk
      exact_mod_cast Nat.choose_pos (by omega : L ≤ k.length + L - 1)
    exact le_mul_of_one_le_left (abs_nonneg _) hch
  have hstrict := hL L le_rfl
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hstrict
  linarith

/-- Concrete totalized `tsum` counterexample to Theorem 3 (Part 1) at $k = [1], n = 1$: the
printed RHS evaluates to $0$ (by totalization of a divergent series) whereas the LHS equals
$1 / 2$. -/
theorem theorem3_part1_tsum_counterexample :
    (∑ m ∈ Finset.range 2, (multiBernoulli [1] m : ℝ) * (Nat.stirlingSecond 1 m : ℝ)) ≠
      ∑' l : ℕ, ∑ j ∈ Finset.range 1,
        (((1 + l - 1).choose l : ℝ)) * Combinatorics.touchardBellPoly j (-l : ℝ) *
          ((1 : ℕ).choose j : ℝ) * (multiStirlingSecond [1] (1 - j) : ℝ) := by
  have hlhs : (∑ m ∈ Finset.range 2,
      (multiBernoulli [1] m : ℝ) * (Nat.stirlingSecond 1 m : ℝ)) = 1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hb0 : multiBernoulli [1] 0 = 1 := by
      rw [multiBernoulli_singleton, Bernoulli.intPolyBernoulli_zero_right]
    have hb1 : multiBernoulli [1] 1 = 1 / 2 := by
      rw [multiBernoulli_singleton, Bernoulli.intPolyBernoulli_one_left, bernoulli'_one]
    simp [hb0, hb1, Nat.stirlingSecond_self, Nat.stirlingSecond_succ_zero]
  have hrhs_fn : (fun l : ℕ ↦ ∑ j ∈ Finset.range 1,
      (((1 + l - 1).choose l : ℝ)) * Combinatorics.touchardBellPoly j (-l : ℝ) *
        ((1 : ℕ).choose j : ℝ) * (multiStirlingSecond [1] (1 - j) : ℝ)) =
      fun _ ↦ 1 := by
    ext l
    have hs : multiStirlingSecond [1] 1 = 1 := by
      change multiStirlingSecond [1] ([1] : List ℤ).length = 1
      rw [multiStirlingSecond_length, multiLogCoeff_singleton]
      simp
    simp [hs]
  have hrhs : (∑' l : ℕ, (1 : ℝ)) = 0 :=
    tsum_eq_zero_of_not_summable (by
      intro h
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h.tendsto_atTop_zero (1 / 2) (by norm_num)
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_one] at hlt
      norm_num at hlt)
  rw [hlhs, hrhs_fn, hrhs]
  norm_num

/-- Disproof of the universally quantified printed Theorem 3 (Part 1) of `arXiv:2303.00275`
(line 345). -/
theorem theorem3_part1_disproof :
    ¬ ∀ (k : List ℤ) (n : ℕ), k.length ≤ n →
      (Summable fun l : ℕ ↦
        ∑ j ∈ Finset.range (n - k.length + 1),
          (((k.length + l - 1).choose l : ℝ)) * Combinatorics.touchardBellPoly j (-l : ℝ) *
            (k.length.choose j : ℝ) * (multiStirlingSecond k (n - j) : ℝ)) ∧
      (∑ m ∈ Finset.range (n + 1),
        (multiBernoulli k m : ℝ) * (Nat.stirlingSecond n m : ℝ)) =
        ∑' l : ℕ, ∑ j ∈ Finset.range (n - k.length + 1),
          (((k.length + l - 1).choose l : ℝ)) * Combinatorics.touchardBellPoly j (-l : ℝ) *
            (k.length.choose j : ℝ) * (multiStirlingSecond k (n - j) : ℝ) :=
  fun h ↦ theorem3_part1_tsum_counterexample (h [1] 1 le_rfl).2

/-- Counterexample to Theorem 3 (Part 2) of `arXiv:2303.00275` (line 353) at $n = 0 < |k|$ for
**every** nonempty index list $k \neq []$: the printed LHS equals $B_0^{(k)} \neq 0$. -/
theorem theorem3_part2_counterexample_zero {k : List ℤ} (hk : k ≠ []) :
    0 < k.length ∧
      (∑ m ∈ Finset.range 1, multiBernoulli k m * (Nat.stirlingSecond 0 m : ℚ)) ≠ 0 :=
  ⟨List.length_pos_of_ne_nil hk, by simpa using multiBernoulli_zero_right_ne_zero k⟩

/-- Concrete positive-degree counterexample to Theorem 3 (Part 2) of `arXiv:2303.00275` (line 353)
at $k = [1, 1], r = 2, n = 1$ ($0 < 1 < 2$): the printed LHS equals $1 / 2 \neq 0$. -/
theorem theorem3_part2_counterexample_pos :
    (∑ m ∈ Finset.range 2, multiBernoulli [1, 1] m * (Nat.stirlingSecond 1 m : ℚ)) = 1 / 2 ∧
      (∑ m ∈ Finset.range 2, multiBernoulli [1, 1] m * (Nat.stirlingSecond 1 m : ℚ)) ≠ 0 := by
  have h1 : multiBernoulli [1, 1] 1 = 1 / 2 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl,
      multiBernoulli_replicate_one_eq_eval, Polynomial.higherOrderBernoulli_one_right]
    norm_num
  have hval : (∑ m ∈ Finset.range 2,
      multiBernoulli [1, 1] m * (Nat.stirlingSecond 1 m : ℚ)) = 1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self, h1]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Disproof of the universally quantified printed Theorem 3 (Part 2) of `arXiv:2303.00275`
(line 353). -/
theorem theorem3_part2_disproof :
    ¬ ∀ (k : List ℤ) (n : ℕ), n < k.length →
      ∑ m ∈ Finset.range (n + 1), multiBernoulli k m * (Nat.stirlingSecond n m : ℚ) = 0 :=
  fun h ↦ theorem3_part2_counterexample_pos.2 (h [1, 1] 1 (by decide))

/-- **Repaired Theorem 3** of `arXiv:2303.00275`: clearing the denominator $(1 - e^{1 - e^t})^r$ in
equation (26) yields, for every $k \in \mathbb{Z}^r$ and every $n \in \mathbb{N}$, the finite
Touchard--Bernoulli--Stirling identity. -/
theorem repaired_theorem3 (k : List ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) *
          (∑ l ∈ Finset.range (k.length + 1), (-1 : ℚ) ^ l * (k.length.choose l : ℚ) *
            Combinatorics.touchardBellPoly j (-l : ℚ)) *
          (∑ m ∈ Finset.range (n - j + 1),
            multiBernoulli k m * (Nat.stirlingSecond (n - j) m : ℚ)) =
      multiStirlingSecond k n := by
  have hc := congrArg (PowerSeries.coeff n) (subst_exp_sub_one_multiBernoulliSeries k)
  rw [one_sub_innerExpSub_pow_eq_mk_touchard, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hc
  rw [Finset.mul_sum, ← multiStirlingSecond_def] at hmul
  dsimp only at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_mk, coeff_subst_exp_sub_one_multiBernoulliSeries]
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  field_simp; rw [← hch]; ring

/-- **Repaired Theorem 3 (Part 2)**: for $0 \le n < |k|$, the cleared finite Touchard--Bernoulli--
Stirling sum vanishes (`= 0`). -/
theorem repaired_theorem3_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) *
          (∑ l ∈ Finset.range (k.length + 1), (-1 : ℚ) ^ l * (k.length.choose l : ℚ) *
            Combinatorics.touchardBellPoly j (-l : ℚ)) *
          (∑ m ∈ Finset.range (n - j + 1),
            multiBernoulli k m * (Nat.stirlingSecond (n - j) m : ℚ)) = 0 :=
  (repaired_theorem3 k n).trans (multiStirlingSecond_eq_zero_of_lt h)

/-- Direct finite closed-form formula for the LHS sum of Theorem 3 for **all** $k \in \mathbb{Z}^r$
and $n \in \mathbb{N}$, obtained by substituting $1 - e^{1 - e^X}$ into
$\widetilde{\mathrm{Li}}_k(X)$.
-/
theorem sum_multiBernoulli_mul_stirlingSecond (k : List ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), multiBernoulli k m * (Nat.stirlingSecond n m : ℚ) =
      ∑ s ∈ Finset.range (n + 1),
        (unsignedMultiStirlingFirst k (s + k.length) / (((s + k.length).factorial : ℕ) : ℚ)) *
          ∑ l ∈ Finset.range (s + 1),
            (-1 : ℚ) ^ l * (s.choose l : ℚ) * Combinatorics.touchardBellPoly n (-l : ℚ) := by
  have hsubst : (multiBernoulliSeries k).subst (PowerSeries.exp ℚ - 1) =
      (shiftedMultiLogSeries k).subst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) := by
    rw [multiBernoulliSeries_def,
      PowerSeries.subst_comp_subst_apply hasSubst_one_sub_exp_neg
        PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_one,
      subst_exp_sub_one_evalNegHom_exp]
  have hc := congrArg (PowerSeries.coeff n) hsubst
  rw [coeff_subst_exp_sub_one_multiBernoulliSeries,
    PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_innerExpSub n] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hc
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, coeff_shiftedMultiLogSeries]
  rw [show MultiLogarithm.multiLogCoeff k (s + k.length) = multiLogCoeff k (s + k.length) from rfl,
    ← unsignedMultiStirlingFirst_div_factorial, one_sub_innerExpSub_pow_eq_mk_touchard,
    PowerSeries.coeff_mk]
  field_simp

end Papers.arxiv_2303_00275

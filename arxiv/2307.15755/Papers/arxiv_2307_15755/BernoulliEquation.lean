module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2307_15755.FractionalGronwall

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Bernoulli Fractional Differential Equation, Examples, and Errata Witnesses

Formalizes the closed-form integrating-factor solution, initial-value formula, and local
uniqueness theory (`Theorem 8`, `\label{t:linearfr}`) for the generalized Bernoulli fractional
differential equation $G_T^\alpha y + p(t) y = q(t) y^n$, together with Examples 1, 2, and 3
(`\label{eq1}`–`\label{y1}`, `\label{eq2}`–`\label{y2}`, `\label{CE}`) and unconditional
counterexamples to four misstatements in Section 2.1 of Carmenate, Bosch, Nápoles, and Sigarreta,
*Generalized Bernoulli Differential Equation* (`arXiv:2307.15755v1`).

## Main declarations

* `bernoulliAuxLinSol`, `bernoulliGenSol`, `oddRatPow`, `bernoulliGenSolOdd`,
  `bernoulliInitConst`, `bernoulliInitSol`, `bernoulliInitSol_self`:
  auxiliary linear integrating-factor solution, principal and signed odd-rational-power Bernoulli
  solution families, and initial-value constant.
* `hasGenLocalDerivWithinAt_bernoulliGenSol`, `genLocalDerivWithin_bernoulliGenSol`,
  `hasGenLocalDerivWithinAt_bernoulliGenSolOdd`, `hasGenLocalDerivWithinAt_bernoulliInitSol`,
  `eqOn_bernoulliInitSol_of_pos`, `existsUnique_bernoulli_pos_local`,
  `existsUnique_bernoulli_zero`, `existsUnique_bernoulli_odd_local`:
  all four parts of `Theorem 8` (`\label{t:linearfr}`).
* `example1Sol`, `bernoulliGenSol_example1_eq`, `hasGenLocalDerivWithinAt_example1Sol`,
  `genLocalDerivWithin_example1Sol`, `example2Sol`, `bernoulliGenSol_example2_C_neg_two_eq`,
  `bernoulliGenSol_example2_C_one_eq`, `hasGenLocalDerivWithinAt_example2Sol`, `example3Sol`,
  `example3Aux_pos_on_Icc_neg_three_zero`,
  `hasGenLocalDerivWithinAt_example3Sol_Icc_neg_three_zero`,
  `hasGenLocalDerivWithinAt_example3Sol_of_pos`:
  Examples 1, 2, and 3 (`\label{eq1}`–`\label{y1}`, `\label{eq2}`–`\label{y2}`, `\label{CE}`).
* `linearHomog_stable_not_tendsto_atTop`,
  `bernoulli_trivialSol_not_asymptoticallyStable_of_lt_one`,
  `theorem8_part4_zero_formula_counterexample`, `theorem8_part4_even_num_counterexample`:
  Section 2.1 counterexamples (`\label{b:3}`–`\label{Jlim}`, `Corollary 1`, `Theorem 8(4)`).

## Notes

* `\label{b:3}`–`\label{Jlim}` (lines 699–703): `T ≡ 1, p ≡ 0, α = 1` has Lyapunov-stable zero
  solution while `J_{T,0}^α(p)(x) = 0`.
* `Corollary 1` (lines 743–745): for `n = 1/2`, `T ≡ 1, p ≡ 1, q ≡ 1, α = 1`, positive solutions
  with `y(1) = y₀ > 0` converge to `1 ≠ 0`.
* `Theorem 8(4)` (lines 778–781): at `y₀ = 0, n = 2, p ≡ 0, q ≡ 1`, `bernoulliInitSol` gives
  `-2 ≠ 0` at `t = 1/2`; at `n = 5/2` (`1/(1 - n) = -2/3`), `((-1)^(1 - 5/2))^((1 - 5/2)⁻¹) = 0`.
* Example 2 (line 889): `y(t) = (1 - 3 exp((t - 0.5) exp α))⁻¹` corresponds to `C = -2` (printed
  `C = 1` gives `y ≡ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Auxiliary Linear Solution, Bernoulli Solution Families, and Initial Constants -/

section Definitions

/-- Auxiliary linear generalized fractional ODE solution
`z(t) = exp(-(1 - n) J_{T,a}^α(p)(t)) * ((1 - n) J_{T,a}^α(q exp((1 - n) J_{T,a}^α(p)))(t) + C)`
solving `G_T^α z + (1 - n) p(t) z = (1 - n) q(t)`. -/
noncomputable def bernoulliAuxLinSol (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n C t : ℝ) : ℝ :=
  linearGenSol T α a (fun s ↦ (1 - n) * p s) (fun s ↦ (1 - n) * q s) C t

/-- Definitional unfolding formula for `bernoulliAuxLinSol`. -/
theorem bernoulliAuxLinSol_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (n C t : ℝ) :
    bernoulliAuxLinSol T α a p q n C t =
      linearGenSol T α a (fun s ↦ (1 - n) * p s) (fun s ↦ (1 - n) * q s) C t :=
  rfl

/-- Pointwise evaluation formula for `bernoulliAuxLinSol`. -/
@[simp, grind =]
theorem bernoulliAuxLinSol_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (n C t : ℝ) :
    bernoulliAuxLinSol T α a p q n C t =
      linearGenSol T α a (fun s ↦ (1 - n) * p s) (fun s ↦ (1 - n) * q s) C t :=
  rfl

/-- Value of `bernoulliAuxLinSol` at the basepoint `a`. -/
theorem bernoulliAuxLinSol_self (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (n C : ℝ) :
    bernoulliAuxLinSol T α a p q n C a = C := by
  simp [bernoulliAuxLinSol_apply]

/-- Principal real-power Bernoulli solution family
`y(t) = (bernoulliAuxLinSol T α a p q n C t) ^ ((1 - n)⁻¹)`. -/
noncomputable def bernoulliGenSol (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n C t : ℝ) : ℝ :=
  (bernoulliAuxLinSol T α a p q n C t) ^ ((1 - n)⁻¹)

/-- Definitional unfolding formula for `bernoulliGenSol`. -/
theorem bernoulliGenSol_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (n C t : ℝ) :
    bernoulliGenSol T α a p q n C t =
      (bernoulliAuxLinSol T α a p q n C t) ^ ((1 - n)⁻¹) :=
  rfl

/-- Pointwise evaluation formula for `bernoulliGenSol`. -/
@[simp, grind =]
theorem bernoulliGenSol_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (n C t : ℝ) :
    bernoulliGenSol T α a p q n C t =
      (bernoulliAuxLinSol T α a p q n C t) ^ ((1 - n)⁻¹) :=
  rfl

/-- Real signed rational power `Real.sign x * |x| ^ ((r : ℝ) / (s : ℝ))`, matching the real `s`-th
root of `x ^ r` when `r` and `s` are both odd integers. -/
noncomputable def oddRatPow (r s : ℤ) (x : ℝ) : ℝ :=
  Real.sign x * |x| ^ ((r : ℝ) / (s : ℝ))

/-- Definitional unfolding formula for `oddRatPow`. -/
theorem oddRatPow_def (r s : ℤ) (x : ℝ) :
    oddRatPow r s x = Real.sign x * |x| ^ ((r : ℝ) / (s : ℝ)) :=
  rfl

/-- Pointwise evaluation formula for `oddRatPow`. -/
@[simp, grind =]
theorem oddRatPow_apply (r s : ℤ) (x : ℝ) :
    oddRatPow r s x = Real.sign x * |x| ^ ((r : ℝ) / (s : ℝ)) :=
  rfl

/-- `oddRatPow r s 0 = 0` for all integers `r, s`. -/
theorem oddRatPow_zero (r s : ℤ) : oddRatPow r s 0 = 0 := by
  simp [oddRatPow_apply]

/-- On positive arguments `0 < x`, `oddRatPow r s x` equals `x ^ ((r : ℝ) / (s : ℝ))`. -/
theorem oddRatPow_of_pos (r s : ℤ) {x : ℝ} (hx : 0 < x) :
    oddRatPow r s x = x ^ ((r : ℝ) / (s : ℝ)) := by
  rw [oddRatPow_apply, Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- On negative arguments `x < 0`, `oddRatPow r s x` equals `-((-x) ^ ((r : ℝ) / (s : ℝ)))`. -/
theorem oddRatPow_of_neg (r s : ℤ) {x : ℝ} (hx : x < 0) :
    oddRatPow r s x = -((-x) ^ ((r : ℝ) / (s : ℝ))) := by
  rw [oddRatPow_apply, Real.sign_of_neg hx, abs_of_neg hx]
  ring

/-- `oddRatPow r s` is an odd function on `ℝ`. -/
theorem oddRatPow_neg (r s : ℤ) (x : ℝ) :
    oddRatPow r s (-x) = -oddRatPow r s x := by
  rw [oddRatPow_apply, oddRatPow_apply, Real.sign_neg, abs_neg]
  ring

/-- `oddRatPow r s x = 0` if and only if `x = 0`. -/
theorem oddRatPow_eq_zero_iff (r s : ℤ) {x : ℝ} :
    oddRatPow r s x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [oddRatPow_of_neg r s hx, neg_eq_zero]
    exact ⟨fun h ↦ False.elim ((Real.rpow_pos_of_pos (neg_pos.mpr hx) _).ne' h),
      fun h ↦ False.elim (hx.ne h)⟩
  · simp
  · rw [oddRatPow_of_pos r s hx]
    exact ⟨fun h ↦ False.elim ((Real.rpow_pos_of_pos hx _).ne' h),
      fun h ↦ False.elim (hx.ne' h)⟩

/-- Mutual inverse symmetry `oddRatPow r s (oddRatPow s r x) = x` when `r` and `s` are odd. -/
theorem oddRatPow_symm {r s : ℤ} (hr : Odd r) (hs : Odd s) (x : ℝ) :
    oddRatPow r s (oddRatPow s r x) = x := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from fun h ↦ by simp [h] at hr)
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 from fun h ↦ by simp [h] at hs)
  have hmul : ((s : ℝ) / (r : ℝ)) * ((r : ℝ) / (s : ℝ)) = 1 := by field_simp [hr0, hs0]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < (-x) ^ ((s : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
    rw [oddRatPow_of_neg s r hx, oddRatPow_of_neg r s (neg_lt_zero.mpr hpos), neg_neg,
      ← Real.rpow_mul (neg_nonneg.mpr hx.le), hmul, Real.rpow_one, neg_neg]
  · simp
  · have hpos : 0 < x ^ ((s : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hx _
    rw [oddRatPow_of_pos s r hx, oddRatPow_of_pos r s hpos,
      ← Real.rpow_mul hx.le, hmul, Real.rpow_one]

/-- Equivalence `oddRatPow r s x = y ↔ oddRatPow s r y = x` when `r` and `s` are odd. -/
theorem oddRatPow_eq_iff {r s : ℤ} (hr : Odd r) (hs : Odd s) (x y : ℝ) :
    oddRatPow r s x = y ↔ oddRatPow s r y = x :=
  ⟨by rintro rfl; exact oddRatPow_symm hs hr x, by rintro rfl; exact oddRatPow_symm hr hs y⟩

/-- Classical derivative of `oddRatPow r s` at any nonzero point `x ≠ 0`. -/
theorem hasDerivAt_oddRatPow (r s : ℤ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (oddRatPow r s) (((r : ℝ) / (s : ℝ)) * (oddRatPow r s x / x)) x := by
  set q : ℝ := (r : ℝ) / (s : ℝ)
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : oddRatPow r s =ᶠ[𝓝 x] fun u : ℝ ↦ -((-u) ^ q) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu using oddRatPow_of_neg r s hu
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne') (p := q)).comp x
      (hasDerivAt_neg x)
    have hval : -(q * (-x) ^ (q - 1) * -1) = q * (oddRatPow r s x / x) := by
      rw [oddRatPow_of_neg r s hneg, Real.rpow_sub_one (neg_pos.mpr hneg).ne']
      field_simp [hneg.ne]
      dsimp only [q]
    exact (hval ▸ hpow.neg).congr_of_eventuallyEq hev
  · have hev : oddRatPow r s =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ q := by
      filter_upwards [Ioi_mem_nhds hpos] with u hu using oddRatPow_of_pos r s hu
    have hpow := Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := q)
    have hval : q * x ^ (q - 1) = q * (oddRatPow r s x / x) := by
      rw [oddRatPow_of_pos r s hpos, Real.rpow_sub_one hpos.ne']
    exact (hval ▸ hpow).congr_of_eventuallyEq hev

/-- Signed odd-rational-power Bernoulli solution family
`y(t) = oddRatPow r s (bernoulliAuxLinSol T α a p q n C t)`. -/
noncomputable def bernoulliGenSolOdd (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n : ℝ) (r s : ℤ) (C t : ℝ) : ℝ :=
  oddRatPow r s (bernoulliAuxLinSol T α a p q n C t)

/-- Definitional unfolding formula for `bernoulliGenSolOdd`. -/
theorem bernoulliGenSolOdd_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n : ℝ) (r s : ℤ) (C t : ℝ) :
    bernoulliGenSolOdd T α a p q n r s C t =
      oddRatPow r s (bernoulliAuxLinSol T α a p q n C t) :=
  rfl

/-- Pointwise evaluation formula for `bernoulliGenSolOdd`. -/
@[simp, grind =]
theorem bernoulliGenSolOdd_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n : ℝ) (r s : ℤ) (C t : ℝ) :
    bernoulliGenSolOdd T α a p q n r s C t =
      oddRatPow r s (bernoulliAuxLinSol T α a p q n C t) :=
  rfl

/-- Integration constant `C(t₀, y₀)` from `Theorem 8(2)` (`\label{t:linearfr}`):
`C = y₀^(1 - n) exp((1 - n) J_{T,a}^α(p)(t₀)) - (1 - n) J_{T,a}^α(q exp((1 - n) J_{T,a}^α(p)))(t₀)`.
-/
noncomputable def bernoulliInitConst (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ : ℝ) : ℝ :=
  y₀ ^ (1 - n) * Real.exp ((1 - n) * genLocalIntegral T α a p t₀) -
    (1 - n) * genLocalIntegral T α a
      (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀

/-- Definitional unfolding formula for `bernoulliInitConst`. -/
theorem bernoulliInitConst_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ : ℝ) :
    bernoulliInitConst T α a p q n t₀ y₀ =
      y₀ ^ (1 - n) * Real.exp ((1 - n) * genLocalIntegral T α a p t₀) -
        (1 - n) * genLocalIntegral T α a
          (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀ :=
  rfl

/-- Pointwise evaluation formula for `bernoulliInitConst`. -/
@[simp, grind =]
theorem bernoulliInitConst_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ : ℝ) :
    bernoulliInitConst T α a p q n t₀ y₀ =
      y₀ ^ (1 - n) * Real.exp ((1 - n) * genLocalIntegral T α a p t₀) -
        (1 - n) * genLocalIntegral T α a
          (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀ :=
  rfl

/-- Explicit initial-value solution candidate `y(t; t₀, y₀)` of `Theorem 8(2)`. -/
noncomputable def bernoulliInitSol (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ t : ℝ) : ℝ :=
  bernoulliGenSol T α a p q n (bernoulliInitConst T α a p q n t₀ y₀) t

/-- Definitional unfolding formula for `bernoulliInitSol`. -/
theorem bernoulliInitSol_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ t : ℝ) :
    bernoulliInitSol T α a p q n t₀ y₀ t =
      bernoulliGenSol T α a p q n (bernoulliInitConst T α a p q n t₀ y₀) t :=
  rfl

/-- Pointwise evaluation formula for `bernoulliInitSol`. -/
@[simp, grind =]
theorem bernoulliInitSol_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ t : ℝ) :
    bernoulliInitSol T α a p q n t₀ y₀ t =
      bernoulliGenSol T α a p q n (bernoulliInitConst T α a p q n t₀ y₀) t :=
  rfl

private lemma bernoulliAuxLinSol_init_gen (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ z₀ : ℝ) :
    bernoulliAuxLinSol T α a p q n
      (z₀ * Real.exp ((1 - n) * genLocalIntegral T α a p t₀) -
        (1 - n) * genLocalIntegral T α a
          (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀) t₀ = z₀ := by
  have hp_scale : ∀ s : ℝ, genLocalIntegral T α a (fun u ↦ (1 - n) * p u) s =
      (1 - n) * genLocalIntegral T α a p s := fun s ↦ by
    simp only [genLocalIntegral_apply, mul_div_assoc, intervalIntegral.integral_const_mul]
  have hq_scale :
      genLocalIntegral T α a
        (fun ω ↦ (1 - n) * q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀ =
      (1 - n) * genLocalIntegral T α a
        (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀ := by
    simp only [genLocalIntegral_apply, mul_assoc, mul_div_assoc,
      intervalIntegral.integral_const_mul]
  simp only [bernoulliAuxLinSol_apply, linearGenSol_apply, hp_scale, hq_scale]
  have hexp : Real.exp (-((1 - n) * genLocalIntegral T α a p t₀)) *
      Real.exp ((1 - n) * genLocalIntegral T α a p t₀) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-((1 - n) * genLocalIntegral T α a p t₀)) *
        ((1 - n) * genLocalIntegral T α a
          (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀ +
          (z₀ * Real.exp ((1 - n) * genLocalIntegral T α a p t₀) -
            (1 - n) * genLocalIntegral T α a
              (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀))
      = z₀ * (Real.exp (-((1 - n) * genLocalIntegral T α a p t₀)) *
          Real.exp ((1 - n) * genLocalIntegral T α a p t₀)) := by ring
    _ = z₀ := by rw [hexp, mul_one]

/-- At `t = t₀`, `bernoulliAuxLinSol` with constant `bernoulliInitConst` evaluates to
`y₀ ^ (1 - n)`. -/
theorem bernoulliAuxLinSol_initConst_self (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ : ℝ) :
    bernoulliAuxLinSol T α a p q n (bernoulliInitConst T α a p q n t₀ y₀) t₀ =
      y₀ ^ (1 - n) :=
  bernoulliAuxLinSol_init_gen T α a p q n t₀ (y₀ ^ (1 - n))

/-- Initial condition `bernoulliInitSol T α a p q n t₀ y₀ t₀ = y₀` whenever
`(y₀ ^ (1 - n)) ^ ((1 - n)⁻¹) = y₀`. -/
theorem bernoulliInitSol_self (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ)
    (n t₀ y₀ : ℝ) (hy₀ : (y₀ ^ (1 - n)) ^ ((1 - n)⁻¹) = y₀) :
    bernoulliInitSol T α a p q n t₀ y₀ t₀ = y₀ := by
  rw [bernoulliInitSol_apply, bernoulliGenSol_apply, bernoulliAuxLinSol_initConst_self, hy₀]

end Definitions

/-! ### 2. Theorem 8: Solution, Initial Value Problem, and Uniqueness -/

section Theorem8

private lemma continuousOn_bernoulliAuxLinSol {T : ℝ → ℝ → ℝ} {α a n C : ℝ} {p q : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) :
    ContinuousOn (bernoulliAuxLinSol T α a p q n C) I := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  have hp' : ContinuousOn (fun s ↦ (1 - n) * p s) I := continuousOn_const.mul hp
  have hq' : ContinuousOn (fun s ↦ (1 - n) * q s) I := continuousOn_const.mul hq
  have hP : ContinuousOn (genLocalIntegral T α a (fun s ↦ (1 - n) * p s)) I :=
    continuousOn_genLocalIntegral hI ha (hp'.locallyIntegrableOn hI.measurableSet) hTcont hTne
  have hQ : ContinuousOn
      (genLocalIntegral T α a (fun ω ↦ ((1 - n) * q ω) *
        Real.exp (genLocalIntegral T α a (fun s ↦ (1 - n) * p s) ω))) I :=
    continuousOn_genLocalIntegral hI ha
      ((hq'.mul (Real.continuous_exp.comp_continuousOn hP)).locallyIntegrableOn hI.measurableSet)
      hTcont hTne
  exact (Real.continuous_exp.comp_continuousOn hP.neg).mul (hQ.add continuousOn_const)

private lemma exists_nhdsWithin_Icc_inter_subset {I : Set ℝ} {t₀ : ℝ} {P : ℝ → Prop}
    (hev : ∀ᶠ t in 𝓝[I] t₀, P t) :
    ∃ h > (0 : ℝ), ∀ t ∈ Set.Icc (t₀ - h) (t₀ + h) ∩ I, P t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ hball ⟨?_, ht.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have ht1 := ht.1.1
  have ht2 := ht.1.2
  constructor <;> linarith

/-- **`Theorem 8(1)`** (`\label{t:linearfr}`, principal real-power form): wherever
`bernoulliAuxLinSol T α a p q n C t > 0` (`n ≠ 1`, `0 < α ≤ 1`), `bernoulliGenSol T α a p q n C`
solves the generalized Bernoulli differential equation `G_T^α y + p(t) y = q(t) y^n`. -/
theorem hasGenLocalDerivWithinAt_bernoulliGenSol {T : ℝ → ℝ → ℝ} {α a n C t : ℝ}
    {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hn : n ≠ 1) (hz : 0 < bernoulliAuxLinSol T α a p q n C t) :
    HasGenLocalDerivWithinAt T α (bernoulliGenSol T α a p q n C) I
      (q t * (bernoulliGenSol T α a p q n C t) ^ n -
        p t * bernoulliGenSol T α a p q n C t) t := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  set z : ℝ → ℝ := bernoulliAuxLinSol T α a p q n C
  have hz_deriv : HasGenLocalDerivWithinAt T α z I
      ((1 - n) * q t - (1 - n) * p t * z t) t :=
    hasGenLocalDerivWithinAt_linearGenSol hI ha ht hα0 hα1 hTcont hTpos
      (continuousOn_const.mul hp) (continuousOn_const.mul hq) C
  have hcomp := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 ht (hTpos t ht)
    hz_deriv (Real.hasDerivAt_rpow_const (Or.inl hz.ne') (p := (1 - n)⁻¹))
  have hexp_n : ((z t) ^ ((1 - n)⁻¹)) ^ n = (z t) ^ ((1 - n)⁻¹ - 1) := by
    rw [← Real.rpow_mul hz.le]
    congr 1
    field_simp [h1n]
    ring
  have hexp_1 : (z t) ^ ((1 - n)⁻¹ - 1) * z t = (z t) ^ ((1 - n)⁻¹) := by
    rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  have hval : ((1 - n)⁻¹ * (z t) ^ ((1 - n)⁻¹ - 1)) *
      ((1 - n) * q t - (1 - n) * p t * z t) =
      q t * (bernoulliGenSol T α a p q n C t) ^ n -
        p t * bernoulliGenSol T α a p q n C t := by
    simp only [bernoulliGenSol_apply]
    calc
      ((1 - n)⁻¹ * (z t) ^ ((1 - n)⁻¹ - 1)) * ((1 - n) * q t - (1 - n) * p t * z t)
        = ((1 - n)⁻¹ * (1 - n)) *
            (q t * (z t) ^ ((1 - n)⁻¹ - 1) - p t * ((z t) ^ ((1 - n)⁻¹ - 1) * z t)) := by ring
      _ = q t * ((z t) ^ ((1 - n)⁻¹)) ^ n - p t * (z t) ^ ((1 - n)⁻¹) := by
            rw [inv_mul_cancel₀ h1n, one_mul, hexp_n, hexp_1]
  rwa [hval] at hcomp

/-- Totalized generalized derivative form of `hasGenLocalDerivWithinAt_bernoulliGenSol` on a
nontrivial interval `I`. -/
theorem genLocalDerivWithin_bernoulliGenSol {T : ℝ → ℝ → ℝ} {α a n C t : ℝ}
    {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ha : a ∈ I)
    (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hn : n ≠ 1) (hz : 0 < bernoulliAuxLinSol T α a p q n C t) :
    genLocalDerivWithin T α (bernoulliGenSol T α a p q n C) I t +
        p t * bernoulliGenSol T α a p q n C t =
      q t * (bernoulliGenSol T α a p q n C t) ^ n := by
  have hd := (hasGenLocalDerivWithinAt_bernoulliGenSol hI ha ht hα0 hα1 hTcont hTpos
    hp hq hn hz).genLocalDerivWithin hI hIn ht (hTpos t ht)
  rw [hd]
  ring

/-- **`Theorem 8(1)`** (`\label{t:linearfr}`, signed odd-rational-power form): when
`1 / (1 - n) = r / s` with both `r` and `s` odd integers and `bernoulliAuxLinSol ... t ≠ 0`,
`bernoulliGenSolOdd T α a p q n r s C` solves `G_T^α y + p(t) y = q(t) |y|^n` on both positive
and negative branches. -/
theorem hasGenLocalDerivWithinAt_bernoulliGenSolOdd {T : ℝ → ℝ → ℝ} {α a n C t : ℝ}
    {r s : ℤ} {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hn : n ≠ 1) (hr : Odd r) (hs : Odd s)
    (hrs : 1 / (1 - n) = (r : ℝ) / (s : ℝ))
    (hz : bernoulliAuxLinSol T α a p q n C t ≠ 0) :
    HasGenLocalDerivWithinAt T α (bernoulliGenSolOdd T α a p q n r s C) I
      (q t * |bernoulliGenSolOdd T α a p q n r s C t| ^ n -
        p t * bernoulliGenSolOdd T α a p q n r s C t) t := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from fun h ↦ by simp [h] at hr)
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 from fun h ↦ by simp [h] at hs)
  have hsr : (s : ℝ) / (r : ℝ) = 1 - n := by
    have hinv : ((r : ℝ) / (s : ℝ))⁻¹ = (1 / (1 - n))⁻¹ := congrArg Inv.inv hrs.symm
    rw [inv_div, one_div, inv_inv] at hinv
    exact hinv
  set z : ℝ → ℝ := bernoulliAuxLinSol T α a p q n C
  set y : ℝ → ℝ := bernoulliGenSolOdd T α a p q n r s C
  have hz_deriv : HasGenLocalDerivWithinAt T α z I
      ((1 - n) * q t - (1 - n) * p t * z t) t :=
    hasGenLocalDerivWithinAt_linearGenSol hI ha ht hα0 hα1 hTcont hTpos
      (continuousOn_const.mul hp) (continuousOn_const.mul hq) C
  have hcomp := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 ht (hTpos t ht)
    hz_deriv (hasDerivAt_oddRatPow r s hz)
  have hzy : z t = oddRatPow s r (y t) := by
    simp only [y, bernoulliGenSolOdd_apply]
    exact (oddRatPow_symm hs hr (z t)).symm
  have hy_ne : y t ≠ 0 := fun hy0 ↦ hz (by rw [hzy, hy0, oddRatPow_zero])
  have hy_div_z : y t / z t = |y t| ^ n := by
    rcases hy_ne.lt_or_gt with hyneg | hypos
    · have hpos : 0 < -y t := neg_pos.mpr hyneg
      rw [hzy, oddRatPow_of_neg s r hyneg, hsr, abs_of_neg hyneg]
      calc
        y t / -((-y t) ^ (1 - n)) = (-y t) ^ (1 : ℝ) / (-y t) ^ (1 - n) := by
            rw [Real.rpow_one]
            field_simp [hpos.ne']
        _ = (-y t) ^ (1 - (1 - n)) := (Real.rpow_sub hpos 1 (1 - n)).symm
        _ = (-y t) ^ n := by ring_nf
    · rw [hzy, oddRatPow_of_pos s r hypos, hsr, abs_of_pos hypos]
      calc
        y t / (y t) ^ (1 - n) = (y t) ^ (1 : ℝ) / (y t) ^ (1 - n) := by rw [Real.rpow_one]
        _ = (y t) ^ (1 - (1 - n)) := (Real.rpow_sub hypos 1 (1 - n)).symm
        _ = (y t) ^ n := by ring_nf
  have hval : (((r : ℝ) / (s : ℝ)) * (oddRatPow r s (z t) / z t)) *
      ((1 - n) * q t - (1 - n) * p t * z t) =
      q t * |y t| ^ n - p t * y t := by
    change (((r : ℝ) / (s : ℝ)) * (y t / z t)) * ((1 - n) * q t - (1 - n) * p t * z t) = _
    rw [← hrs, one_div]
    calc
      ((1 - n)⁻¹ * (y t / z t)) * ((1 - n) * q t - (1 - n) * p t * z t)
        = ((1 - n)⁻¹ * (1 - n)) * (q t * (y t / z t) - p t * ((y t / z t) * z t)) := by ring
      _ = q t * |y t| ^ n - p t * y t := by
            rw [inv_mul_cancel₀ h1n, one_mul, div_mul_cancel₀ _ hz, hy_div_z]
  rwa [hval] at hcomp

/-- **`Theorem 8(2)`** (`\label{t:linearfr}`): on any subinterval `U ⊆ I` containing `t₀` where
`bernoulliAuxLinSol T α a p q n (bernoulliInitConst T α a p q n t₀ y₀) t > 0`,
`bernoulliInitSol T α a p q n t₀ y₀` solves the generalized Bernoulli equation within `U`. -/
theorem hasGenLocalDerivWithinAt_bernoulliInitSol {T : ℝ → ℝ → ℝ} {α a n t₀ y₀ t : ℝ}
    {p q : ℝ → ℝ} {I U : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I)
    (hUI : U ⊆ I) (ht : t ∈ U) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) (hn : n ≠ 1)
    (hz : 0 < bernoulliAuxLinSol T α a p q n (bernoulliInitConst T α a p q n t₀ y₀) t) :
    HasGenLocalDerivWithinAt T α (bernoulliInitSol T α a p q n t₀ y₀) U
      (q t * (bernoulliInitSol T α a p q n t₀ y₀ t) ^ n -
        p t * bernoulliInitSol T α a p q n t₀ y₀ t) t :=
  (hasGenLocalDerivWithinAt_bernoulliGenSol hI ha (hUI ht) hα0 hα1 hTcont hTpos
    hp hq hn hz).mono hUI

private lemma eqOn_of_hasGenLocalDerivWithinAt_tube {T : ℝ → ℝ → ℝ} {α t₀ : ℝ}
    {v : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {U : Set ℝ} (hU : U.OrdConnected) (ht₀ : t₀ ∈ U)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hTpos : ∀ ω ∈ U, 0 < T ω α)
    (hy₁ : ∀ t ∈ U, HasGenLocalDerivWithinAt T α y₁ U (T t α * v t (y₁ t)) t)
    (hy₂ : ∀ t ∈ U, HasGenLocalDerivWithinAt T α y₂ U (T t α * v t (y₂ t)) t)
    (hinit : y₁ t₀ = y₂ t₀)
    (htube : ∀ a' b' : ℝ, Set.Icc a' b' ⊆ U →
      ∃ s : ℝ → Set ℝ, ∃ K : ℝ≥0,
        (∀ t ∈ Set.Icc a' b', LipschitzOnWith K (v t) (s t)) ∧
        (∀ t ∈ Set.Icc a' b', y₁ t ∈ s t ∧ y₂ t ∈ s t)) :
    Set.EqOn y₁ y₂ U := by
  have hd : ∀ {y : ℝ → ℝ}, (∀ t ∈ U, HasGenLocalDerivWithinAt T α y U (T t α * v t (y t)) t) →
      ∀ t ∈ U, HasDerivWithinAt y (v t (y t)) U t := fun hy t ht ↦ by
    have h := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTpos t ht)).mp
      (hy t ht)
    rwa [mul_div_cancel_left₀ _ (hTpos t ht).ne'] at h
  have hd₁ := hd hy₁
  have hd₂ := hd hy₂
  have hcont₁ : ContinuousOn y₁ U := fun t ht ↦ (hd₁ t ht).continuousWithinAt
  have hcont₂ : ContinuousOn y₂ U := fun t ht ↦ (hd₂ t ht).continuousWithinAt
  intro t₁ ht₁
  rcases le_total t₀ t₁ with hle | hge
  · have hsub : Set.Icc t₀ t₁ ⊆ U := by
      simpa only [Set.uIcc_of_le hle] using hU.uIcc_subset ht₀ ht₁
    obtain ⟨s, K, hK, hmem⟩ := htube t₀ t₁ hsub
    have hr : ∀ {y}, (∀ t ∈ U, HasDerivWithinAt y (v t (y t)) U t) →
        ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt y (v t (y t)) (Set.Ici t) t := fun hy t ht ↦
      (hy t (hsub (Set.Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) ((Set.Icc_subset_Icc_left ht.1).trans hsub))
    exact ODE_solution_unique_of_mem_Icc_right (fun t ht ↦ hK t (Set.Ico_subset_Icc_self ht))
      (hcont₁.mono hsub) (hr hd₁) (fun t ht ↦ (hmem t (Set.Ico_subset_Icc_self ht)).1)
      (hcont₂.mono hsub) (hr hd₂) (fun t ht ↦ (hmem t (Set.Ico_subset_Icc_self ht)).2)
      hinit (Set.right_mem_Icc.mpr hle)
  · have hsub : Set.Icc t₁ t₀ ⊆ U := by
      simpa only [Set.uIcc_of_le hge] using hU.uIcc_subset ht₁ ht₀
    obtain ⟨s, K, hK, hmem⟩ := htube t₁ t₀ hsub
    have hl : ∀ {y}, (∀ t ∈ U, HasDerivWithinAt y (v t (y t)) U t) →
        ∀ t ∈ Set.Ioc t₁ t₀, HasDerivWithinAt y (v t (y t)) (Set.Iic t) t := fun hy t ht ↦
      (hy t (hsub (Set.Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsLE ht.1) ((Set.Icc_subset_Icc_right ht.2).trans hsub))
    exact ODE_solution_unique_of_mem_Icc_left (fun t ht ↦ hK t (Set.Ioc_subset_Icc_self ht))
      (hcont₁.mono hsub) (hl hd₁) (fun t ht ↦ (hmem t (Set.Ioc_subset_Icc_self ht)).1)
      (hcont₂.mono hsub) (hl hd₂) (fun t ht ↦ (hmem t (Set.Ioc_subset_Icc_self ht)).2)
      hinit (Set.left_mem_Icc.mpr hge)

private lemma hasDerivAt_abs_rpow_of_one_lt {n : ℝ} (hn : 1 < n) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ n) (n * Real.sign u * |u| ^ (n - 1)) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hev : (fun x : ℝ ↦ |x| ^ n) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ n := by
      filter_upwards [Iio_mem_nhds hneg] with x hx using by rw [abs_of_neg hx]
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne') (p := n)).comp u
      (hasDerivAt_neg u)
    have hval : n * (-u) ^ (n - 1) * -1 = n * Real.sign u * |u| ^ (n - 1) := by
      rw [Real.sign_of_neg hneg, abs_of_neg hneg]
      ring
    exact (hval ▸ hpow).congr_of_eventuallyEq hev
  · simp only [Real.sign_zero, mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ (n - 1)) :=
      (Real.continuous_rpow_const (by linarith)).comp continuous_abs
    have htend : Tendsto (fun x : ℝ ↦ |x| ^ (n - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : |(0 : ℝ)| ^ (n - 1) = 0 := by simp [Real.zero_rpow (by linarith : n - 1 ≠ 0)]
      exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith : n ≠ 0), sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv]
    have h1 : |x| ^ n = |x| * |x| ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by ring]
      exact Real.rpow_one_add' (abs_nonneg x) (by linarith)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), h1, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hx), one_mul]
  · have hev : (fun x : ℝ ↦ |x| ^ n) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ n := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx using by rw [abs_of_pos hx]
    have hpow := Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := n)
    have hval : n * u ^ (n - 1) = n * Real.sign u * |u| ^ (n - 1) := by
      rw [Real.sign_of_pos hpos, abs_of_pos hpos, mul_one]
    exact (hval ▸ hpow).congr_of_eventuallyEq hev

private lemma hasDerivAt_rpow_of_one_lt {n : ℝ} (hn : 1 < n) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ n)
      (if 0 < u then n * u ^ (n - 1)
       else if u < 0 then -n * (-u) ^ (n - 1) * Real.cos (Real.pi * n)
       else 0) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt,
      ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
    have hev : (fun x : ℝ ↦ x ^ n) =ᶠ[𝓝 u]
        fun x : ℝ ↦ (-x) ^ n * Real.cos (Real.pi * n) := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      rw [Real.rpow_def_of_neg hx, Real.rpow_def_of_pos (neg_pos.mpr hx),
        Real.log_neg_eq_log, mul_comm n Real.pi]
    have hpow := ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne') (p := n)).comp u
      (hasDerivAt_neg u)).mul_const (Real.cos (Real.pi * n))
    have hval : n * (-u) ^ (n - 1) * -1 * Real.cos (Real.pi * n) =
        -n * (-u) ^ (n - 1) * Real.cos (Real.pi * n) := by ring
    exact (hval ▸ hpow).congr_of_eventuallyEq hev
  · simp only [lt_irrefl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ (n - 1)) :=
      (Real.continuous_rpow_const (by linarith)).comp continuous_abs
    have htend : Tendsto (fun x : ℝ ↦ |x| ^ (n - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : |(0 : ℝ)| ^ (n - 1) = 0 := by simp [Real.zero_rpow (by linarith : n - 1 ≠ 0)]
      exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [smul_eq_mul, zero_add, Real.zero_rpow (by linarith : n ≠ 0), sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv]
    have habs_le : |x ^ n| ≤ |x| ^ n := by
      rcases lt_trichotomy x 0 with hxn | rfl | hxp
      · rw [Real.rpow_def_of_neg hxn, abs_mul, abs_of_pos (Real.exp_pos _),
          ← Real.log_abs, ← Real.rpow_def_of_pos (abs_pos.mpr hx)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) n) (Real.abs_cos_le_one _)
      · exact False.elim (hx rfl)
      · rw [abs_of_pos (Real.rpow_pos_of_pos hxp n), abs_of_pos hxp]
    have h1 : |x| ^ n = |x| * |x| ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by ring]
      exact Real.rpow_one_add' (abs_nonneg x) (by linarith)
    rw [abs_of_nonneg (abs_nonneg x), abs_of_nonneg (abs_nonneg (x ^ n))]
    calc
      |x|⁻¹ * |x ^ n| ≤ |x|⁻¹ * |x| ^ n :=
        mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr (abs_nonneg x))
      _ = |x| ^ (n - 1) := by
        rw [h1, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hx), one_mul]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact Real.hasDerivAt_rpow_const (Or.inl hpos.ne')

private lemma compact_tube_lipschitz_of_deriv_bound {T : ℝ → ℝ → ℝ} {α a' b' m M B : ℝ}
    {p q : ℝ → ℝ} {v dv : ℝ → ℝ → ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a' b'))
    (hTpos : ∀ ω ∈ Set.Icc a' b', 0 < T ω α)
    (hp : ContinuousOn p (Set.Icc a' b')) (hq : ContinuousOn q (Set.Icc a' b'))
    (hB0 : 0 ≤ B)
    (hderiv : ∀ t ∈ Set.Icc a' b', ∀ u ∈ Set.Icc m M,
      HasDerivWithinAt (v t) ((-p t + q t * dv t u) / T t α) (Set.Icc m M) u)
    (hdv : ∀ t ∈ Set.Icc a' b', ∀ u ∈ Set.Icc m M, |dv t u| ≤ B) :
    ∃ K : ℝ≥0, ∀ t ∈ Set.Icc a' b', LipschitzOnWith K (v t) (Set.Icc m M) := by
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hTinv_cont : ContinuousOn (fun t ↦ (T t α)⁻¹) (Set.Icc a' b') :=
    hTcont.inv₀ fun t ht ↦ (hTpos t ht).ne'
  obtain ⟨CT, hCT⟩ := isCompact_Icc.exists_bound_of_continuousOn hTinv_cont
  let K : ℝ≥0 := Real.toNNReal ((max Cp 0 + max Cq 0 * B) * max CT 0)
  refine ⟨K, fun t ht ↦ ?_⟩
  refine (convex_Icc m M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun u hu ↦ hderiv t ht u hu) (fun u hu ↦ ?_)
  have hpt : |p t| ≤ max Cp 0 := (Real.norm_eq_abs _ ▸ hCp t ht).trans (le_max_left _ _)
  have hqt : |q t| ≤ max Cq 0 := (Real.norm_eq_abs _ ▸ hCq t ht).trans (le_max_left _ _)
  have hTt : |(T t α)⁻¹| ≤ max CT 0 := (Real.norm_eq_abs _ ▸ hCT t ht).trans (le_max_left _ _)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _
    (mul_nonneg (add_nonneg (le_max_right Cp 0) (mul_nonneg (le_max_right Cq 0) hB0))
      (le_max_right CT 0)), div_eq_mul_inv, abs_mul]
  refine mul_le_mul ?_ hTt (abs_nonneg _)
    (add_nonneg (le_max_right Cp 0) (mul_nonneg (le_max_right Cq 0) hB0))
  calc
    |-p t + q t * dv t u| ≤ |-p t| + |q t * dv t u| := abs_add_le _ _
    _ = |p t| + |q t| * |dv t u| := by rw [abs_neg, abs_mul]
    _ ≤ max Cp 0 + max Cq 0 * B :=
        add_le_add hpt (mul_le_mul hqt (hdv t ht u hu) (abs_nonneg _) (le_max_right Cq 0))

/-- **`Theorem 8(3)`** (`\label{t:linearfr}`, uniqueness on any positive subinterval): any
strictly positive solution `y` on a subinterval `U ⊆ I` containing `t₀` with `y t₀ = y₀ > 0`
agrees on `U` with `bernoulliInitSol T α a p q n t₀ y₀` (proved via Picard–Lindelöf uniqueness
`ODE_solution_unique_of_mem_Icc_right` and `ODE_solution_unique_of_mem_Icc_left`). -/
theorem eqOn_bernoulliInitSol_of_pos {T : ℝ → ℝ → ℝ} {α a n t₀ y₀ : ℝ}
    {p q y : ℝ → ℝ} {I U : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I)
    (hU : U.OrdConnected) (hUI : U ⊆ I) (ht₀ : t₀ ∈ U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) (hn : n ≠ 1)
    (hy₀ : 0 < y₀) (hy_pos : ∀ t ∈ U, 0 < y t) (hy_init : y t₀ = y₀)
    (hy_sol : ∀ t ∈ U, HasGenLocalDerivWithinAt T α y U (q t * (y t) ^ n - p t * y t) t) :
    Set.EqOn y (bernoulliInitSol T α a p q n t₀ y₀) U := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  have hTU : ContinuousOn (fun ω ↦ T ω α) U := hTcont.mono hUI
  have hTposU : ∀ ω ∈ U, 0 < T ω α := fun ω hω ↦ hTpos ω (hUI hω)
  have hpU : ContinuousOn p U := hp.mono hUI
  have hqU : ContinuousOn q U := hq.mono hUI
  let w : ℝ → ℝ := fun t ↦ (y t) ^ (1 - n)
  have hw_sol : ∀ t ∈ U, HasGenLocalDerivWithinAt T α w U
      ((1 - n) * q t - (1 - n) * p t * w t) t := by
    intro t ht
    have hpow := Real.hasDerivAt_rpow_const (Or.inl (hy_pos t ht).ne') (p := 1 - n)
    have hcomp := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 ht (hTposU t ht)
      (hy_sol t ht) hpow
    have hexp1 : (y t) ^ (1 - n - 1) * y t = (y t) ^ (1 - n) := by
      rw [← Real.rpow_add_one (hy_pos t ht).ne', sub_add_cancel]
    have hexpn : (y t) ^ (1 - n - 1) * (y t) ^ n = 1 := by
      rw [← Real.rpow_add (hy_pos t ht), show 1 - n - 1 + n = 0 by ring, Real.rpow_zero]
    have hval : ((1 - n) * (y t) ^ (1 - n - 1)) * (q t * (y t) ^ n - p t * y t) =
        (1 - n) * q t - (1 - n) * p t * w t := by
      simp only [w]
      calc
        ((1 - n) * (y t) ^ (1 - n - 1)) * (q t * (y t) ^ n - p t * y t)
          = (1 - n) * q t * ((y t) ^ (1 - n - 1) * (y t) ^ n) -
              (1 - n) * p t * ((y t) ^ (1 - n - 1) * y t) := by ring
        _ = (1 - n) * q t - (1 - n) * p t * (y t) ^ (1 - n) := by
              rw [hexpn, mul_one, hexp1]
    rwa [hval] at hcomp
  have hw_eq := eqOn_linearGenSol_of_hasGenLocalDerivWithinAt hU ht₀ hα0 hα1 hTU hTposU
    (continuousOn_const.mul hpU) (continuousOn_const.mul hqU) hw_sol
  let C := bernoulliInitConst T α a p q n t₀ y₀
  let z := bernoulliAuxLinSol T α a p q n C
  have hz_eq_w : ∀ t ∈ U, z t = w t := by
    intro t ht
    have hlin_z : ∀ s ∈ U, HasGenLocalDerivWithinAt T α z U
        ((1 - n) * q s - (1 - n) * p s * z s) s := fun s hs ↦
      (hasGenLocalDerivWithinAt_linearGenSol hI ha (hUI hs) hα0 hα1 hTcont hTpos
        (continuousOn_const.mul hp) (continuousOn_const.mul hq) C).mono hUI
    have hz_eq := eqOn_linearGenSol_of_hasGenLocalDerivWithinAt hU ht₀ hα0 hα1 hTU hTposU
      (continuousOn_const.mul hpU) (continuousOn_const.mul hqU) hlin_z
    have hzt₀ : z t₀ = w t₀ := by
      simp only [z, C, w, hy_init, bernoulliAuxLinSol_initConst_self]
    rw [hz_eq ht, hzt₀, ← hw_eq ht]
  have hz_pos : ∀ t ∈ U, 0 < z t := fun t ht ↦
    hz_eq_w t ht ▸ Real.rpow_pos_of_pos (hy_pos t ht) (1 - n)
  let y_star := bernoulliInitSol T α a p q n t₀ y₀
  have hy_star_pos : ∀ t ∈ U, 0 < y_star t := fun t ht ↦
    Real.rpow_pos_of_pos (hz_pos t ht) ((1 - n)⁻¹)
  have hy_star_init : y_star t₀ = y₀ := bernoulliInitSol_self T α a p q n t₀ y₀
    (by rw [← Real.rpow_mul hy₀.le, mul_inv_cancel₀ h1n, Real.rpow_one])
  have hy_star_sol : ∀ t ∈ U, HasGenLocalDerivWithinAt T α y_star U
      (q t * (y_star t) ^ n - p t * y_star t) t := fun t ht ↦
    hasGenLocalDerivWithinAt_bernoulliInitSol hI ha hUI ht hα0 hα1 hTcont hTpos hp hq hn
      (hz_pos t ht)
  let v : ℝ → ℝ → ℝ := fun t u ↦ (-p t * u + q t * u ^ n) / T t α
  have hcont₁ : ContinuousOn y U := fun t ht ↦
    ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTposU t ht)).mp
      (hy_sol t ht)).continuousWithinAt
  have hcont₂ : ContinuousOn y_star U := fun t ht ↦
    ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTposU t ht)).mp
      (hy_star_sol t ht)).continuousWithinAt
  have hv_eq : ∀ t ∈ U, ∀ u, T t α * v t u = q t * u ^ n - p t * u := fun t ht u ↦ by
    dsimp only [v]; rw [mul_div_cancel₀ _ (hTposU t ht).ne']; ring
  refine eqOn_of_hasGenLocalDerivWithinAt_tube (v := v) hU ht₀ hα0 hα1 hTposU
    (fun t ht ↦ (hv_eq t ht _) ▸ hy_sol t ht) (fun t ht ↦ (hv_eq t ht _) ▸ hy_star_sol t ht)
    (hy_init.trans hy_star_init.symm) (fun a' b' hsub ↦ ?_)
  rcases lt_or_ge b' a' with hlt | hle
  · exact ⟨fun _ ↦ Set.Icc 1 1, 0, fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hlt),
      fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hlt)⟩
  · have hne : (Set.Icc a' b').Nonempty := ⟨a', Set.left_mem_Icc.mpr hle⟩
    obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := isCompact_Icc.exists_isMinOn hne
      (ContinuousOn.inf (hcont₁.mono hsub) (hcont₂.mono hsub))
    obtain ⟨t_max, _, ht_max_ge⟩ := isCompact_Icc.exists_isMaxOn hne
      (ContinuousOn.sup (hcont₁.mono hsub) (hcont₂.mono hsub))
    set m := min (y t_min) (y_star t_min)
    set M := max (y t_max) (y_star t_max)
    have hm_pos : 0 < m :=
      lt_min (hy_pos t_min (hsub ht_min_mem)) (hy_star_pos t_min (hsub ht_min_mem))
    set B := |n| * max (m ^ (n - 1)) (M ^ (n - 1))
    have hB0 : 0 ≤ B :=
      mul_nonneg (abs_nonneg n) ((Real.rpow_nonneg hm_pos.le _).trans (le_max_left _ _))
    obtain ⟨K, hK⟩ := compact_tube_lipschitz_of_deriv_bound (hTU.mono hsub)
      (fun ω hω ↦ hTposU ω (hsub hω)) (hpU.mono hsub) (hqU.mono hsub) hB0
      (v := v) (dv := fun _ u ↦ n * u ^ (n - 1))
      (fun t _ u hu ↦ by
        have hu_pos : 0 < u := hm_pos.trans_le hu.1
        have hlin : HasDerivAt (fun x : ℝ ↦ -p t * x) (-p t) u := by
          simpa using (hasDerivAt_id u).const_mul (-p t)
        have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne') (p := n)).const_mul (q t)
        exact ((hlin.add hpow).div_const (T t α)).hasDerivWithinAt)
      (fun t _ u hu ↦ by
        have hu_pos : 0 < u := hm_pos.trans_le hu.1
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg n)
        rcases le_total 0 (n - 1) with hn1 | hn1
        · exact (Real.rpow_le_rpow hu_pos.le hu.2 hn1).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hm_pos hu.1 hn1).trans (le_max_left _ _))
    exact ⟨fun _ ↦ Set.Icc m M, K, hK, fun t ht ↦
      ⟨⟨(ht_min_le ht).trans (min_le_left _ _), (le_max_left _ _).trans (ht_max_ge ht)⟩,
       ⟨(ht_min_le ht).trans (min_le_right _ _), (le_max_right _ _).trans (ht_max_ge ht)⟩⟩⟩

/-- **`Theorem 8(3)`** (`\label{t:linearfr}`, local existence and uniqueness for `y₀ > 0`):
for any `t₀ ∈ I` and `y₀ > 0`, there exists `h > 0` such that on `U = [t₀ - h, t₀ + h] ∩ I`,
`bernoulliInitSol T α a p q n t₀ y₀` is strictly positive, satisfies `y(t₀) = y₀`, solves
`G_T^α y + p(t) y = q(t) y^n` within `U`, and is the unique positive solution on `U`. -/
theorem existsUnique_bernoulli_pos_local {T : ℝ → ℝ → ℝ} {α a n t₀ y₀ : ℝ}
    {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht₀ : t₀ ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) (hn : n ≠ 1) (hy₀ : 0 < y₀) :
    ∃ h > (0 : ℝ),
      let U := Set.Icc (t₀ - h) (t₀ + h) ∩ I
      (∀ t ∈ U, 0 < bernoulliInitSol T α a p q n t₀ y₀ t) ∧
      bernoulliInitSol T α a p q n t₀ y₀ t₀ = y₀ ∧
      (∀ t ∈ U, HasGenLocalDerivWithinAt T α (bernoulliInitSol T α a p q n t₀ y₀) U
        (q t * (bernoulliInitSol T α a p q n t₀ y₀ t) ^ n -
          p t * bernoulliInitSol T α a p q n t₀ y₀ t) t) ∧
      (∀ y : ℝ → ℝ,
        (∀ t ∈ U, 0 < y t) →
        y t₀ = y₀ →
        (∀ t ∈ U, HasGenLocalDerivWithinAt T α y U (q t * (y t) ^ n - p t * y t) t) →
        Set.EqOn y (bernoulliInitSol T α a p q n t₀ y₀) U) := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  let C := bernoulliInitConst T α a p q n t₀ y₀
  let z := bernoulliAuxLinSol T α a p q n C
  have hz_cont : ContinuousOn z I := continuousOn_bernoulliAuxLinSol hI ha hTcont hTpos hp hq
  have hzt₀ : 0 < z t₀ := by
    simp only [z, C, bernoulliAuxLinSol_initConst_self]
    exact Real.rpow_pos_of_pos hy₀ (1 - n)
  obtain ⟨h, hh, hzU⟩ := exists_nhdsWithin_Icc_inter_subset
    ((hz_cont.continuousWithinAt ht₀).eventually_const_lt hzt₀)
  refine ⟨h, hh, ?_⟩
  intro U
  have hU : U.OrdConnected := ordConnected_Icc.inter hI
  have hUI : U ⊆ I := inter_subset_right
  have ht₀U : t₀ ∈ U := ⟨⟨by linarith, by linarith⟩, ht₀⟩
  refine ⟨fun t ht ↦ Real.rpow_pos_of_pos (hzU t ht) ((1 - n)⁻¹),
    bernoulliInitSol_self T α a p q n t₀ y₀
      (by rw [← Real.rpow_mul hy₀.le, mul_inv_cancel₀ h1n, Real.rpow_one]),
    fun t ht ↦ hasGenLocalDerivWithinAt_bernoulliInitSol hI ha hUI ht hα0 hα1
      hTcont hTpos hp hq hn (hzU t ht),
    fun y hy_pos hy_init hy_sol ↦ eqOn_bernoulliInitSol_of_pos hI ha hU hUI ht₀U
      hα0 hα1 hTcont hTpos hp hq hn hy₀ hy_pos hy_init hy_sol⟩

/-- **`Theorem 8(4)`** (`\label{t:linearfr}`, zero-initial-value case `y₀ = 0` for `1 < n`):
for `1 < n` and any `t₀ ∈ I`, the identically zero function `fun _ ↦ 0` solves
`G_T^α y + p(t) y = q(t) y^n` on `I` with `y(t₀) = 0` and is the unique solution on `I`. -/
theorem existsUnique_bernoulli_zero {T : ℝ → ℝ → ℝ} {α n t₀ : ℝ}
    {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) (hn : 1 < n) :
    (∀ t ∈ I, HasGenLocalDerivWithinAt T α (fun _ : ℝ ↦ (0 : ℝ)) I
      (q t * ((0 : ℝ) ^ n) - p t * 0) t) ∧
    (∀ y : ℝ → ℝ,
      y t₀ = 0 →
      (∀ t ∈ I, HasGenLocalDerivWithinAt T α y I (q t * (y t) ^ n - p t * y t) t) →
      Set.EqOn y (fun _ : ℝ ↦ (0 : ℝ)) I) := by
  have hzero_sol : ∀ t ∈ I, HasGenLocalDerivWithinAt T α (fun _ : ℝ ↦ (0 : ℝ)) I
      (q t * ((0 : ℝ) ^ n) - p t * 0) t := fun t _ ↦ by
    have hc := hasGenLocalDerivWithinAt_const (T := T) hα0 (0 : ℝ) I t
    have hval : q t * ((0 : ℝ) ^ n) - p t * 0 = 0 := by
      rw [Real.zero_rpow (by linarith : n ≠ 0), mul_zero, mul_zero, sub_zero]
    rwa [hval]
  refine ⟨hzero_sol, fun y hy₀ hy_sol ↦ ?_⟩
  let v : ℝ → ℝ → ℝ := fun t u ↦ (-p t * u + q t * u ^ n) / T t α
  have hcont : ContinuousOn y I := fun t ht ↦
    ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTpos t ht)).mp
      (hy_sol t ht)).continuousWithinAt
  have hv_eq : ∀ t ∈ I, ∀ u, T t α * v t u = q t * u ^ n - p t * u := fun t ht u ↦ by
    dsimp only [v]; rw [mul_div_cancel₀ _ (hTpos t ht).ne']; ring
  refine eqOn_of_hasGenLocalDerivWithinAt_tube (v := v) hI ht₀ hα0 hα1 hTpos
    (fun t ht ↦ (hv_eq t ht _) ▸ hy_sol t ht) (fun t ht ↦ (hv_eq t ht _) ▸ hzero_sol t ht)
    hy₀ (fun a' b' hsub ↦ ?_)
  rcases lt_or_ge b' a' with hlt | hle
  · exact ⟨fun _ ↦ Set.Icc 0 0, 0, fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hlt),
      fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hlt)⟩
  · have hne : (Set.Icc a' b').Nonempty := ⟨a', Set.left_mem_Icc.mpr hle⟩
    obtain ⟨t_max, _, ht_max_ge⟩ := isCompact_Icc.exists_isMaxOn hne
      (continuous_abs.comp_continuousOn (hcont.mono hsub))
    set M := |y t_max|
    have hM0 : 0 ≤ M := abs_nonneg _
    set B := |n| * M ^ (n - 1)
    have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg n) (Real.rpow_nonneg hM0 _)
    obtain ⟨K, hK⟩ := compact_tube_lipschitz_of_deriv_bound (hTcont.mono hsub)
      (fun ω hω ↦ hTpos ω (hsub hω)) (hp.mono hsub) (hq.mono hsub) hB0
      (v := v) (dv := fun _ u ↦
        if 0 < u then n * u ^ (n - 1)
        else if u < 0 then -n * (-u) ^ (n - 1) * Real.cos (Real.pi * n)
        else 0)
      (fun t _ u _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -p t * x) (-p t) u := by
          simpa using (hasDerivAt_id u).const_mul (-p t)
        have hpow := (hasDerivAt_rpow_of_one_lt hn u).const_mul (q t)
        exact ((hlin.add hpow).div_const (T t α)).hasDerivWithinAt)
      (fun t _ u hu ↦ by
        have hu_abs : |u| ≤ M := abs_le.mpr hu
        rcases lt_trichotomy u 0 with hneg | rfl | hpos
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt,
            ite_eq_left_iff.mpr fun h ↦ absurd hneg h, abs_mul, abs_mul, abs_neg]
          calc
            |n| * |(-u) ^ (n - 1)| * |Real.cos (Real.pi * n)|
              ≤ |n| * ((-u) ^ (n - 1)) * 1 := by
                rw [abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hneg) _)]
                exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                  (mul_nonneg (abs_nonneg n) (Real.rpow_nonneg (neg_nonneg.mpr hneg.le) _))
            _ ≤ |n| * M ^ (n - 1) := by
                rw [mul_one]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg n)
                exact Real.rpow_le_rpow (neg_nonneg.mpr hneg.le)
                  (by simpa [abs_of_neg hneg] using hu_abs) (by linarith)
        · simp only [lt_irrefl, ↓reduceIte, abs_zero]; exact hB0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hpos _)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg n)
          exact Real.rpow_le_rpow hpos.le (by simpa [abs_of_pos hpos] using hu_abs) (by linarith))
    exact ⟨fun _ ↦ Set.Icc (-M) M, K, hK,
      fun t ht ↦ ⟨abs_le.mp (ht_max_ge ht), ⟨neg_nonpos.mpr hM0, hM0⟩⟩⟩

/-- **`Theorem 8(4)`** (`\label{t:linearfr}`, signed odd-numerator/odd-denominator case for
`1 < n` and `y₀ ≠ 0`): when `1 / (1 - n) = r / s` with both `r` and `s` odd integers and
`y₀ ≠ 0`, there exists `h > 0` and an explicit constant `C_odd` such that on
`U = [t₀ - h, t₀ + h] ∩ I`, `bernoulliGenSolOdd T α a p q n r s C_odd` solves
`G_T^α y + p(t) y = q(t) |y|^n` with `y(t₀) = y₀` and is the unique solution on `U`. -/
theorem existsUnique_bernoulli_odd_local {T : ℝ → ℝ → ℝ} {α a n t₀ y₀ : ℝ}
    {r s : ℤ} {p q : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht₀ : t₀ ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hn : 1 < n) (hr : Odd r) (hs : Odd s)
    (hrs : 1 / (1 - n) = (r : ℝ) / (s : ℝ)) (hy₀ : y₀ ≠ 0) :
    ∃ h > (0 : ℝ), ∃ C : ℝ,
      let U := Set.Icc (t₀ - h) (t₀ + h) ∩ I
      bernoulliGenSolOdd T α a p q n r s C t₀ = y₀ ∧
      (∀ t ∈ U, bernoulliGenSolOdd T α a p q n r s C t ≠ 0) ∧
      (∀ t ∈ U, HasGenLocalDerivWithinAt T α (bernoulliGenSolOdd T α a p q n r s C) U
        (q t * |bernoulliGenSolOdd T α a p q n r s C t| ^ n -
          p t * bernoulliGenSolOdd T α a p q n r s C t) t) ∧
      (∀ y : ℝ → ℝ,
        y t₀ = y₀ →
        (∀ t ∈ U, HasGenLocalDerivWithinAt T α y U (q t * |y t| ^ n - p t * y t) t) →
        Set.EqOn y (bernoulliGenSolOdd T α a p q n r s C) U) := by
  have hn1 : n ≠ 1 := by linarith
  let C : ℝ := oddRatPow s r y₀ * Real.exp ((1 - n) * genLocalIntegral T α a p t₀) -
    (1 - n) * genLocalIntegral T α a
      (fun ω ↦ q ω * Real.exp ((1 - n) * genLocalIntegral T α a p ω)) t₀
  let z := bernoulliAuxLinSol T α a p q n C
  have hz_cont : ContinuousOn z I := continuousOn_bernoulliAuxLinSol hI ha hTcont hTpos hp hq
  have hzt₀_eq : z t₀ = oddRatPow s r y₀ :=
    bernoulliAuxLinSol_init_gen T α a p q n t₀ (oddRatPow s r y₀)
  have hzt₀_ne : z t₀ ≠ 0 := by
    rw [hzt₀_eq]
    exact mt (oddRatPow_eq_zero_iff s r).mp hy₀
  obtain ⟨h, hh, hzU⟩ := exists_nhdsWithin_Icc_inter_subset
    ((hz_cont.continuousWithinAt ht₀).eventually_ne hzt₀_ne)
  refine ⟨h, hh, C, ?_⟩
  intro U
  have hU : U.OrdConnected := ordConnected_Icc.inter hI
  have hUI : U ⊆ I := inter_subset_right
  have ht₀U : t₀ ∈ U := ⟨⟨by linarith, by linarith⟩, ht₀⟩
  let y_star := bernoulliGenSolOdd T α a p q n r s C
  have hinit_odd : y_star t₀ = y₀ := by
    rw [show y_star t₀ = oddRatPow r s (z t₀) from rfl, hzt₀_eq, oddRatPow_symm hr hs]
  have hsol_odd : ∀ t ∈ U, HasGenLocalDerivWithinAt T α y_star U
      (q t * |y_star t| ^ n - p t * y_star t) t := fun t ht ↦
    (hasGenLocalDerivWithinAt_bernoulliGenSolOdd hI ha (hUI ht) hα0 hα1 hTcont hTpos hp hq
      hn1 hr hs hrs (hzU t ht)).mono hUI
  refine ⟨hinit_odd, fun t ht ↦ mt (oddRatPow_eq_zero_iff r s).mp (hzU t ht), hsol_odd, ?_⟩
  intro y hy_init hy_sol
  have hTU : ContinuousOn (fun ω ↦ T ω α) U := hTcont.mono hUI
  have hTposU : ∀ ω ∈ U, 0 < T ω α := fun ω hω ↦ hTpos ω (hUI hω)
  have hpU : ContinuousOn p U := hp.mono hUI
  have hqU : ContinuousOn q U := hq.mono hUI
  let v : ℝ → ℝ → ℝ := fun t u ↦ (-p t * u + q t * |u| ^ n) / T t α
  have hcont₁ : ContinuousOn y U := fun t ht ↦
    ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTposU t ht)).mp
      (hy_sol t ht)).continuousWithinAt
  have hcont₂ : ContinuousOn y_star U := fun t ht ↦
    ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTposU t ht)).mp
      (hsol_odd t ht)).continuousWithinAt
  have hv_eq : ∀ t ∈ U, ∀ u, T t α * v t u = q t * |u| ^ n - p t * u := fun t ht u ↦ by
    dsimp only [v]; rw [mul_div_cancel₀ _ (hTposU t ht).ne']; ring
  refine eqOn_of_hasGenLocalDerivWithinAt_tube (v := v) hU ht₀U hα0 hα1 hTposU
    (fun t ht ↦ (hv_eq t ht _) ▸ hy_sol t ht) (fun t ht ↦ (hv_eq t ht _) ▸ hsol_odd t ht)
    (hy_init.trans hinit_odd.symm) (fun a' b' hsub ↦ ?_)
  rcases lt_or_ge b' a' with hlt | hle
  · exact ⟨fun _ ↦ Set.Icc 0 0, 0, fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hlt),
      fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hlt)⟩
  · have hne : (Set.Icc a' b').Nonempty := ⟨a', Set.left_mem_Icc.mpr hle⟩
    obtain ⟨t_max, _, ht_max_ge⟩ := isCompact_Icc.exists_isMaxOn hne
      (ContinuousOn.sup (continuous_abs.comp_continuousOn (hcont₁.mono hsub))
        (continuous_abs.comp_continuousOn (hcont₂.mono hsub)))
    set M := max |y t_max| |y_star t_max|
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
    set B := |n| * M ^ (n - 1)
    have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg n) (Real.rpow_nonneg hM0 _)
    obtain ⟨K, hK⟩ := compact_tube_lipschitz_of_deriv_bound (hTU.mono hsub)
      (fun ω hω ↦ hTposU ω (hsub hω)) (hpU.mono hsub) (hqU.mono hsub) hB0
      (v := v) (dv := fun _ u ↦ n * Real.sign u * |u| ^ (n - 1))
      (fun t _ u _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -p t * x) (-p t) u := by
          simpa using (hasDerivAt_id u).const_mul (-p t)
        have hpow := (hasDerivAt_abs_rpow_of_one_lt hn u).const_mul (q t)
        exact ((hlin.add hpow).div_const (T t α)).hasDerivWithinAt)
      (fun t _ u hu ↦ by
        have hu_abs : |u| ≤ M := abs_le.mpr hu
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
        have hs : |Real.sign u| ≤ 1 := by
          rcases Real.sign_apply_eq u with h | h | h <;> simp [h]
        calc
          |n| * |Real.sign u| * |u| ^ (n - 1) ≤ |n| * 1 * M ^ (n - 1) := by gcongr
          _ = |n| * M ^ (n - 1) := by ring)
    exact ⟨fun _ ↦ Set.Icc (-M) M, K, hK, fun t ht ↦
      ⟨abs_le.mp ((le_max_left _ _).trans (ht_max_ge ht)),
       abs_le.mp ((le_max_right _ _).trans (ht_max_ge ht))⟩⟩

end Theorem8

/-! ### 3. Worked Examples 1, 2, and 3 -/

section Examples

/-- Closed-form solution `y(t) = (1 - 2 exp((t^α - (1/2)^α) / α))⁻¹` of Example 1
(`\label{eq1}`–`\label{y1}`, lines 863–873). -/
noncomputable def example1Sol (α t : ℝ) : ℝ :=
  (1 - 2 * Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α))⁻¹

/-- Definitional unfolding formula for `example1Sol`. -/
theorem example1Sol_def (α t : ℝ) :
    example1Sol α t = (1 - 2 * Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α))⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `example1Sol`. -/
@[simp, grind =]
theorem example1Sol_apply (α t : ℝ) :
    example1Sol α t = (1 - 2 * Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α))⁻¹ :=
  rfl

private lemma example1_aux_eq {α t : ℝ} (hα0 : 0 < α) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    bernoulliAuxLinSol (fun s α' ↦ s ^ (1 - α')) α (1 / 2)
      (fun _ ↦ 1) (fun _ ↦ 1) 2 (-1) t =
      1 - 2 * Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α) := by
  let P : ℝ → ℝ := genLocalIntegral (fun s α' ↦ s ^ (1 - α')) α (1 / 2) (fun _ ↦ (1 - 2) * 1)
  have hP_eval : ∀ s : ℝ, 0 < s → P s = -((s ^ α - (1 / 2 : ℝ) ^ α) / α) := by
    intro s hs
    simp only [P, genLocalIntegral_apply]
    have hint_eq : Set.EqOn (fun ω : ℝ ↦ (1 - (2 : ℝ)) * 1 / ω ^ (1 - α))
        (fun ω : ℝ ↦ -(ω ^ (α - 1))) (Set.uIcc (1 / 2 : ℝ) s) := by
      intro ω hω
      have hω_pos : 0 < ω := (ordConnected_Ioi.uIcc_subset (by norm_num) hs) hω
      dsimp only
      rw [show (1 - (2 : ℝ)) * 1 / ω ^ (1 - α) = -(ω ^ (1 - α))⁻¹ by ring,
        ← Real.rpow_neg hω_pos.le, neg_sub]
    rw [intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_neg,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), show α - 1 + 1 = α by ring]
  have hQ_eval : genLocalIntegral (fun s α' ↦ s ^ (1 - α')) α (1 / 2)
      (fun ω ↦ ((1 - 2) * 1) * Real.exp (P ω)) t = Real.exp (P t) - 1 := by
    simp only [genLocalIntegral_apply]
    have hderiv_P : ∀ ω ∈ Set.uIcc (1 / 2 : ℝ) t,
        HasDerivAt (fun x ↦ Real.exp (P x))
          (((1 - (2 : ℝ)) * 1) * Real.exp (P ω) / ω ^ (1 - α)) ω := by
      intro ω hω
      have hω_pos : 0 < ω :=
        (ordConnected_Ioi.uIcc_subset (by norm_num) (lt_of_lt_of_le (by norm_num) ht.1)) hω
      have hev : P =ᶠ[𝓝 ω] fun x : ℝ ↦ -((x ^ α - (1 / 2 : ℝ) ^ α) / α) := by
        filter_upwards [Ioi_mem_nhds hω_pos] with x hx using hP_eval x hx
      have hpow : HasDerivAt (fun x : ℝ ↦ -((x ^ α - (1 / 2 : ℝ) ^ α) / α))
          (-(α * ω ^ (α - 1) / α)) ω :=
        (((Real.hasDerivAt_rpow_const (Or.inl hω_pos.ne')).sub_const _).div_const α).neg
      have hP_at : HasDerivAt P (-(ω ^ (α - 1))) ω := by
        have hsimp : -(α * ω ^ (α - 1) / α) = -(ω ^ (α - 1)) := by field_simp [hα0.ne']
        exact (hsimp ▸ hpow).congr_of_eventuallyEq hev
      have hcomp := (Real.hasDerivAt_exp (P ω)).comp ω hP_at
      have hval : Real.exp (P ω) * -(ω ^ (α - 1)) =
          ((1 - (2 : ℝ)) * 1) * Real.exp (P ω) / ω ^ (1 - α) := by
        rw [show ((1 - (2 : ℝ)) * 1) * Real.exp (P ω) / ω ^ (1 - α) =
            -(Real.exp (P ω) * (ω ^ (1 - α))⁻¹) by ring, ← Real.rpow_neg hω_pos.le, neg_sub]
        ring
      rwa [hval] at hcomp
    have hint_g : IntervalIntegrable
        (fun ω ↦ ((1 - (2 : ℝ)) * 1) * Real.exp (P ω) / ω ^ (1 - α)) volume (1 / 2) t := by
      have hTcont : ContinuousOn (fun ω : ℝ ↦ ω ^ (1 - α)) (Set.Icc (1 / 2 : ℝ) 2) :=
        fun ω hω ↦ (Real.continuousAt_rpow_const _ _
          (Or.inl (lt_of_lt_of_le (by norm_num) hω.1).ne')).continuousWithinAt
      have hTne : ∀ ω ∈ Set.Icc (1 / 2 : ℝ) 2, ω ^ (1 - α) ≠ 0 := fun ω hω ↦
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hω.1) _).ne'
      have hP_cont : ContinuousOn P (Set.Icc (1 / 2 : ℝ) 2) :=
        continuousOn_genLocalIntegral ordConnected_Icc ⟨le_rfl, by norm_num⟩
          (continuousOn_const.locallyIntegrableOn measurableSet_Icc) hTcont hTne
      exact intervalIntegrable_div_kernel_of_continuousOn ordConnected_Icc
        ⟨le_rfl, by norm_num⟩ ht
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hP_cont)) hTcont hTne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_P hint_g,
      hP_eval (1 / 2) (by norm_num)]
    simp
  simp only [bernoulliAuxLinSol_apply, linearGenSol_apply]
  change Real.exp (-P t) * (genLocalIntegral (fun s α' ↦ s ^ (1 - α')) α (1 / 2)
    (fun ω ↦ ((1 - 2) * 1) * Real.exp (P ω)) t + -1) = _
  rw [hQ_eval, hP_eval t (lt_of_lt_of_le (by norm_num) ht.1), neg_neg]
  have hexp : Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α) *
      Real.exp (-((t ^ α - (1 / 2 : ℝ) ^ α) / α)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α) *
        (Real.exp (-((t ^ α - (1 / 2 : ℝ) ^ α) / α)) - 1 + -1)
      = Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α) *
          Real.exp (-((t ^ α - (1 / 2 : ℝ) ^ α) / α)) -
          2 * Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α) := by ring
    _ = 1 - 2 * Real.exp ((t ^ α - (1 / 2 : ℝ) ^ α) / α) := by rw [hexp]

/-- Equivalence between `bernoulliGenSol` with `C = -1` and `example1Sol` (`\label{y1}`) on
`[1/2, 2]` for `0 < α`. -/
theorem bernoulliGenSol_example1_eq {α t : ℝ} (hα0 : 0 < α) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    bernoulliGenSol (fun s α' ↦ s ^ (1 - α')) α (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) 2 (-1) t =
      example1Sol α t := by
  rw [bernoulliGenSol_apply, example1_aux_eq hα0 ht, show (1 - (2 : ℝ))⁻¹ = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one, example1Sol_apply]

/-- `example1Sol α` solves `G_T^α y + y = y^2` (`\label{eq1}`) on `[1/2, 2]` for `0 < α ≤ 1`. -/
theorem hasGenLocalDerivWithinAt_example1Sol {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    HasGenLocalDerivWithinAt (fun s α' ↦ s ^ (1 - α')) α (example1Sol α) (Set.Icc (1 / 2 : ℝ) 2)
      ((example1Sol α t) ^ (2 : ℝ) - example1Sol α t) t := by
  have hTcont : ContinuousOn (fun ω : ℝ ↦ ω ^ (1 - α)) (Set.Icc (1 / 2 : ℝ) 2) :=
    fun ω hω ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (lt_of_lt_of_le (by norm_num) hω.1).ne')).continuousWithinAt
  have hTpos : ∀ ω ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < ω ^ (1 - α) := fun ω hω ↦
    Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hω.1) _
  have hz_neg : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 2,
      bernoulliAuxLinSol (fun ω α' ↦ ω ^ (1 - α')) α (1 / 2)
        (fun _ ↦ 1) (fun _ ↦ 1) 2 (-1) s < 0 := fun s hs ↦ by
    rw [example1_aux_eq hα0 hs]
    have hexp : 1 ≤ Real.exp ((s ^ α - (1 / 2 : ℝ) ^ α) / α) :=
      Real.one_le_exp (div_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow (by norm_num) hs.1 hα0.le)) hα0.le)
    linarith
  have hodd := hasGenLocalDerivWithinAt_bernoulliGenSolOdd ordConnected_Icc
    (⟨le_rfl, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2) ht hα0 hα1 hTcont hTpos
    continuousOn_const continuousOn_const (by norm_num : (2 : ℝ) ≠ 1)
    (⟨-1, by norm_num⟩ : Odd (-1 : ℤ)) (⟨0, by norm_num⟩ : Odd (1 : ℤ))
    (by norm_num) (hz_neg t ht).ne
  have hev : bernoulliGenSolOdd (fun ω α' ↦ ω ^ (1 - α')) α (1 / 2)
      (fun _ ↦ 1) (fun _ ↦ 1) 2 (-1) 1 (-1) =ᶠ[𝓝[Set.Icc (1 / 2 : ℝ) 2] t] example1Sol α := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    rw [bernoulliGenSolOdd_apply, oddRatPow_of_neg (-1) 1 (hz_neg s hs),
      example1_aux_eq hα0 hs, show (((-1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one, neg_inv, neg_neg, example1Sol_apply]
  have hconv := hodd.congr_of_eventuallyEq hev
  rw [hev.self_of_nhdsWithin ht, one_mul, one_mul, Real.rpow_two, sq_abs, ← Real.rpow_two] at hconv
  exact hconv

/-- Totalized generalized derivative form of `hasGenLocalDerivWithinAt_example1Sol`. -/
theorem genLocalDerivWithin_example1Sol {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
    genLocalDerivWithin (fun s α' ↦ s ^ (1 - α')) α (example1Sol α) (Set.Icc (1 / 2 : ℝ) 2) t +
        example1Sol α t =
      (example1Sol α t) ^ (2 : ℝ) := by
  have hIn : (Set.Icc (1 / 2 : ℝ) 2).Nontrivial := ⟨1 / 2, ⟨le_rfl, by norm_num⟩,
    2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  have hTpos : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) ht.1) _
  have hd := HasGenLocalDerivWithinAt.genLocalDerivWithin (T := fun s α' ↦ s ^ (1 - α'))
    ordConnected_Icc hIn ht hTpos (hasGenLocalDerivWithinAt_example1Sol hα0 hα1 ht)
  rw [hd]
  ring

/-- Closed-form solution `y(t) = (1 - 3 exp((t - 1/2) exp α))⁻¹` of Example 2
(`\label{eq2}`–`\label{y2}`, lines 884–893). -/
noncomputable def example2Sol (α t : ℝ) : ℝ :=
  (1 - 3 * Real.exp ((t - 1 / 2) * Real.exp α))⁻¹

/-- Definitional unfolding formula for `example2Sol`. -/
theorem example2Sol_def (α t : ℝ) :
    example2Sol α t = (1 - 3 * Real.exp ((t - 1 / 2) * Real.exp α))⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `example2Sol`. -/
@[simp, grind =]
theorem example2Sol_apply (α t : ℝ) :
    example2Sol α t = (1 - 3 * Real.exp ((t - 1 / 2) * Real.exp α))⁻¹ :=
  rfl

private lemma example2_aux_eq (α C t : ℝ) :
    bernoulliAuxLinSol (fun s α' ↦ Real.exp (s - α')) α (1 / 2)
      Real.exp Real.exp 2 C t =
      1 + (C - 1) * Real.exp ((t - 1 / 2) * Real.exp α) := by
  let P : ℝ → ℝ := genLocalIntegral (fun s α' ↦ Real.exp (s - α')) α (1 / 2)
    (fun s ↦ (1 - 2) * Real.exp s)
  have hP_eval : ∀ s : ℝ, P s = -((s - 1 / 2) * Real.exp α) := by
    intro s
    simp only [P, genLocalIntegral_apply]
    have hint_eq : ∀ ω : ℝ, (1 - (2 : ℝ)) * Real.exp ω / Real.exp (ω - α) = -Real.exp α := by
      intro ω
      rw [show (1 - (2 : ℝ)) * Real.exp ω = -Real.exp ω by ring, neg_div,
        ← Real.exp_sub, sub_sub_cancel]
    simp_rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hQ_eval : genLocalIntegral (fun s α' ↦ Real.exp (s - α')) α (1 / 2)
      (fun ω ↦ ((1 - 2) * Real.exp ω) * Real.exp (P ω)) t = Real.exp (P t) - 1 := by
    simp only [genLocalIntegral_apply]
    have hderiv_P : ∀ ω ∈ Set.uIcc (1 / 2 : ℝ) t,
        HasDerivAt (fun x ↦ Real.exp (P x))
          (((1 - (2 : ℝ)) * Real.exp ω) * Real.exp (P ω) / Real.exp (ω - α)) ω := by
      intro ω _
      have heq_fn : P = fun x : ℝ ↦ -((x - 1 / 2) * Real.exp α) := funext hP_eval
      rw [heq_fn]
      have hinner : HasDerivAt (fun x : ℝ ↦ -((x - 1 / 2) * Real.exp α)) (-Real.exp α) ω := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (-Real.exp α) * x + (1 / 2) * Real.exp α)
            (-Real.exp α) ω := by
          simpa using ((hasDerivAt_id ω).const_mul (-Real.exp α)).add_const ((1 / 2) * Real.exp α)
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        ring
      have hcomp := (Real.hasDerivAt_exp (-((ω - 1 / 2) * Real.exp α))).comp ω hinner
      have hval : Real.exp (-((ω - 1 / 2) * Real.exp α)) * -Real.exp α =
          ((1 - (2 : ℝ)) * Real.exp ω) * Real.exp (-((ω - 1 / 2) * Real.exp α)) /
            Real.exp (ω - α) := by
        have hexp_div : Real.exp ω / Real.exp (ω - α) = Real.exp α := by
          rw [← Real.exp_sub, sub_sub_cancel]
        calc
          Real.exp (-((ω - 1 / 2) * Real.exp α)) * -Real.exp α
            = -((Real.exp ω / Real.exp (ω - α)) *
                Real.exp (-((ω - 1 / 2) * Real.exp α))) := by rw [hexp_div]; ring
          _ = ((1 - (2 : ℝ)) * Real.exp ω) * Real.exp (-((ω - 1 / 2) * Real.exp α)) /
                Real.exp (ω - α) := by ring
      rwa [hval] at hcomp
    have hint_g : IntervalIntegrable
        (fun ω ↦ ((1 - (2 : ℝ)) * Real.exp ω) * Real.exp (P ω) / Real.exp (ω - α))
        volume (1 / 2) t := by
      have heq_fn : P = fun x : ℝ ↦ -((x - 1 / 2) * Real.exp α) := funext hP_eval
      rw [heq_fn]
      have hcont : Continuous
          (fun ω : ℝ ↦ ((1 - (2 : ℝ)) * Real.exp ω) *
            Real.exp (-((ω - 1 / 2) * Real.exp α)) / Real.exp (ω - α)) :=
        ((continuous_const.mul Real.continuous_exp).mul
          (Real.continuous_exp.comp
            ((continuous_id.sub continuous_const).mul continuous_const).neg)).div
          (Real.continuous_exp.comp (continuous_id.sub continuous_const))
          fun ω ↦ (Real.exp_pos (ω - α)).ne'
      exact hcont.intervalIntegrable (1 / 2) t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_P hint_g, hP_eval (1 / 2)]
    simp
  simp only [bernoulliAuxLinSol_apply, linearGenSol_apply]
  change Real.exp (-P t) * (genLocalIntegral (fun s α' ↦ Real.exp (s - α')) α (1 / 2)
    (fun ω ↦ ((1 - 2) * Real.exp ω) * Real.exp (P ω)) t + C) = _
  rw [hQ_eval, hP_eval t, neg_neg]
  have hexp : Real.exp ((t - 1 / 2) * Real.exp α) *
      Real.exp (-((t - 1 / 2) * Real.exp α)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp ((t - 1 / 2) * Real.exp α) *
        (Real.exp (-((t - 1 / 2) * Real.exp α)) - 1 + C)
      = Real.exp ((t - 1 / 2) * Real.exp α) *
          Real.exp (-((t - 1 / 2) * Real.exp α)) +
          (C - 1) * Real.exp ((t - 1 / 2) * Real.exp α) := by ring
    _ = 1 + (C - 1) * Real.exp ((t - 1 / 2) * Real.exp α) := by rw [hexp]

/-- With `C = -2`, `bernoulliGenSol` yields `example2Sol α t` (`\label{y2}`). -/
theorem bernoulliGenSol_example2_C_neg_two_eq (α t : ℝ) :
    bernoulliGenSol (fun s α' ↦ Real.exp (s - α')) α (1 / 2)
      Real.exp Real.exp 2 (-2) t = example2Sol α t := by
  rw [bernoulliGenSol_apply, example2_aux_eq α (-2) t,
    show (1 - (2 : ℝ))⁻¹ = (-1 : ℝ) by norm_num, Real.rpow_neg_one, example2Sol_apply]
  ring_nf

/-- With the printed `C = 1` in line 889 of `main.tex`, `bernoulliGenSol` evaluates to the
constant equilibrium `1` rather than `example2Sol`. -/
theorem bernoulliGenSol_example2_C_one_eq (α t : ℝ) :
    bernoulliGenSol (fun s α' ↦ Real.exp (s - α')) α (1 / 2)
      Real.exp Real.exp 2 1 t = 1 := by
  rw [bernoulliGenSol_apply, example2_aux_eq α 1 t]
  norm_num

/-- `example2Sol α` solves `G_T^α y + e^t y = e^t y^2` (`\label{eq2}`) on `[1/2, 6]` for
`0 < α ≤ 1`. -/
theorem hasGenLocalDerivWithinAt_example2Sol {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 6) :
    HasGenLocalDerivWithinAt (fun s α' ↦ Real.exp (s - α')) α (example2Sol α)
      (Set.Icc (1 / 2 : ℝ) 6)
      (Real.exp t * (example2Sol α t) ^ (2 : ℝ) - Real.exp t * example2Sol α t) t := by
  have hTcont : ContinuousOn (fun ω : ℝ ↦ Real.exp (ω - α)) (Set.Icc (1 / 2 : ℝ) 6) :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
  have hz_neg : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 6,
      bernoulliAuxLinSol (fun ω α' ↦ Real.exp (ω - α')) α (1 / 2)
        Real.exp Real.exp 2 (-2) s < 0 := fun s hs ↦ by
    rw [example2_aux_eq α (-2) s]
    have hexp : 1 ≤ Real.exp ((s - 1 / 2) * Real.exp α) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hs.1) (Real.exp_pos α).le)
    linarith
  have hodd := hasGenLocalDerivWithinAt_bernoulliGenSolOdd (T := fun s α' ↦ Real.exp (s - α'))
    ordConnected_Icc (⟨le_rfl, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 6)
    ht hα0 hα1 hTcont (fun ω _ ↦ Real.exp_pos _) Real.continuous_exp.continuousOn
    Real.continuous_exp.continuousOn (by norm_num : (2 : ℝ) ≠ 1)
    (⟨-1, by norm_num⟩ : Odd (-1 : ℤ)) (⟨0, by norm_num⟩ : Odd (1 : ℤ))
    (by norm_num) (hz_neg t ht).ne
  have hev : bernoulliGenSolOdd (fun ω α' ↦ Real.exp (ω - α')) α (1 / 2)
      Real.exp Real.exp 2 (-1) 1 (-2) =ᶠ[𝓝[Set.Icc (1 / 2 : ℝ) 6] t] example2Sol α := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    rw [bernoulliGenSolOdd_apply, oddRatPow_of_neg (-1) 1 (hz_neg s hs),
      example2_aux_eq α (-2) s, show (((-1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one, neg_inv, neg_neg, example2Sol_apply]
    ring_nf
  have hconv := hodd.congr_of_eventuallyEq hev
  rw [hev.self_of_nhdsWithin ht, Real.rpow_two, sq_abs, ← Real.rpow_two] at hconv
  exact hconv

/-- Explicit integral-representation solution of Example 3 (`\label{CE}`, lines 1021–1048) with
`p(t) = exp(-t^2)`, `q(t) = t`, `n = 2`, `T(t, α) = exp((1 - α) t)`, `a = -3`, and `C = 1`. -/
noncomputable def example3Sol (α t : ℝ) : ℝ :=
  bernoulliGenSol (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
    (fun s ↦ Real.exp (-s ^ 2)) (fun s ↦ s) 2 1 t

/-- Definitional unfolding formula for `example3Sol`. -/
theorem example3Sol_def (α t : ℝ) :
    example3Sol α t =
      bernoulliGenSol (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
        (fun s ↦ Real.exp (-s ^ 2)) (fun s ↦ s) 2 1 t :=
  rfl

/-- Pointwise evaluation formula for `example3Sol`. -/
@[simp, grind =]
theorem example3Sol_apply (α t : ℝ) :
    example3Sol α t =
      bernoulliGenSol (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
        (fun s ↦ Real.exp (-s ^ 2)) (fun s ↦ s) 2 1 t :=
  rfl

/-- On `[-3, 0]`, the auxiliary linear solution of Example 3 is strictly positive because the
integrand `((-s) * exp(P(s))) / exp((1 - α) s)` is nonnegative for `-3 ≤ s ≤ t ≤ 0`. -/
theorem example3Aux_pos_on_Icc_neg_three_zero (α : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-3 : ℝ) 0) :
    0 < bernoulliAuxLinSol (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
      (fun s ↦ Real.exp (-s ^ 2)) (fun s ↦ s) 2 1 t := by
  simp only [bernoulliAuxLinSol_apply, linearGenSol_apply]
  refine mul_pos (Real.exp_pos _) ?_
  have hint_nonneg : 0 ≤ genLocalIntegral (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
      (fun ω ↦ ((1 - 2) * ω) *
        Real.exp (genLocalIntegral (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
          (fun s ↦ (1 - 2) * Real.exp (-s ^ 2)) ω)) t := by
    rw [genLocalIntegral_apply]
    refine intervalIntegral.integral_nonneg ht.1 fun ω hω ↦ ?_
    have hω0 : 0 ≤ (1 - (2 : ℝ)) * ω := by linarith [hω.2, ht.2]
    exact div_nonneg (mul_nonneg hω0 (Real.exp_pos _).le) (Real.exp_pos _).le
  linarith

/-- On `[-3, 3]`, `example3Sol α` solves `G_T^α y + exp(-t^2) y = t y^2` (`\label{CE}`) at every
point `t` where `bernoulliAuxLinSol ... t > 0`. -/
theorem hasGenLocalDerivWithinAt_example3Sol_of_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ Set.Icc (-3 : ℝ) 3)
    (hz : 0 < bernoulliAuxLinSol (fun s α' ↦ Real.exp ((1 - α') * s)) α (-3)
      (fun s ↦ Real.exp (-s ^ 2)) (fun s ↦ s) 2 1 t) :
    HasGenLocalDerivWithinAt (fun s α' ↦ Real.exp ((1 - α') * s)) α (example3Sol α)
      (Set.Icc (-3 : ℝ) 3)
      (t * (example3Sol α t) ^ (2 : ℝ) - Real.exp (-t ^ 2) * example3Sol α t) t := by
  have hTcont : ContinuousOn (fun ω : ℝ ↦ Real.exp ((1 - α) * ω)) (Set.Icc (-3 : ℝ) 3) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hp : ContinuousOn (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Set.Icc (-3 : ℝ) 3) :=
    (Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousOn
  exact hasGenLocalDerivWithinAt_bernoulliGenSol
    (T := fun s α' ↦ Real.exp ((1 - α') * s)) ordConnected_Icc
    (⟨le_rfl, by norm_num⟩ : (-3 : ℝ) ∈ Set.Icc (-3 : ℝ) 3) ht hα0 hα1
    hTcont (fun ω _ ↦ Real.exp_pos _) hp continuous_id.continuousOn
    (by norm_num : (2 : ℝ) ≠ 1) hz

/-- `example3Sol α` solves `G_T^α y + exp(-t^2) y = t y^2` (`\label{CE}`) on `[-3, 0]` for
`0 < α ≤ 1`. -/
theorem hasGenLocalDerivWithinAt_example3Sol_Icc_neg_three_zero {α t : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ht : t ∈ Set.Icc (-3 : ℝ) 0) :
    HasGenLocalDerivWithinAt (fun s α' ↦ Real.exp ((1 - α') * s)) α (example3Sol α)
      (Set.Icc (-3 : ℝ) 0)
      (t * (example3Sol α t) ^ (2 : ℝ) - Real.exp (-t ^ 2) * example3Sol α t) t := by
  have hsub : Set.Icc (-3 : ℝ) 0 ⊆ Set.Icc (-3 : ℝ) 3 := Set.Icc_subset_Icc_right (by norm_num)
  exact (hasGenLocalDerivWithinAt_example3Sol_of_pos hα0 hα1 (hsub ht)
    (example3Aux_pos_on_Icc_neg_three_zero α ht)).mono hsub

end Examples

/-! ### 4. Section 2.1 Source-Erratum Counterexamples -/

section ErrataCounterexamples

/-- **Counterexample to `\label{b:3}`–`\label{Jlim}` (lines 699–703)**:
for `T ≡ 1`, `α = 1`, `p ≡ 0`, and `x₀ = 0`, every solution of `G_T^α y + p(x) y = 0` with
`y(0) = y₀` is constant (`linearGenSol ... y₀ x = y₀`), so the trivial solution `y ≡ 0` is
Lyapunov-stable (`∀ ε > 0, ∃ δ > 0, ∀ y₀, |y₀| < δ → ∀ x ≥ 0, |y(x)| < ε`), yet
`genLocalIntegral (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) x = 0` does not tend to `+∞` as `x → +∞`. -/
theorem linearHomog_stable_not_tendsto_atTop :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y₀ : ℝ, |y₀| < δ → ∀ x : ℝ, (0 : ℝ) ≤ x →
        |linearGenSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 0) y₀ x| < ε) ∧
    (∀ x : ℝ, genLocalIntegral (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) x = 0) ∧
    ¬ Tendsto (genLocalIntegral (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0)) atTop atTop := by
  have hsol : ∀ y₀ x : ℝ,
      linearGenSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 0) y₀ x = y₀ := fun y₀ x ↦ by
    simp [linearGenSol_apply, genLocalIntegral_apply]
  have hint : ∀ x : ℝ, genLocalIntegral (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) x = 0 := fun x ↦ by
    simp [genLocalIntegral_apply]
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun y₀ hy₀ x _ ↦ by rwa [hsol]⟩, hint, ?_⟩
  intro hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlim) 1)
  have h1 := hN (max N 0) (le_max_left N 0)
  rw [hint] at h1
  linarith

/-- **Counterexample to `Corollary 1` (lines 743–745) for `0 < n < 1` (`n = 1/2`)**:
for `T ≡ 1`, `α = 1`, `p ≡ 1` (`p(x) ≥ 1 > 0`), `q ≡ 1` (bounded), and `n = 1/2`, for every
initial value `y₀ > 0` (arbitrarily close to `0`), the positive solution
`y(x) = (1 + (√y₀ - 1) exp(-(x - 1) / 2))^2` solves `G_T^α y + y = y^(1/2)` on `(0, ∞)` with
`y(1) = y₀` and converges to `1 ≠ 0` as `x → +∞`, refuting asymptotic stability of `y ≡ 0`. -/
theorem bernoulli_trivialSol_not_asymptoticallyStable_of_lt_one {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let y : ℝ → ℝ := fun x ↦ (1 + (Real.sqrt y₀ - 1) * Real.exp (-(x - 1) / 2)) ^ 2
    y 1 = y₀ ∧
    (∀ x : ℝ, 1 ≤ x → 0 < y x) ∧
    (∀ x : ℝ, 1 ≤ x →
      HasGenLocalDerivWithinAt (fun _ _ ↦ 1) 1 y (Set.Ioi 0)
        ((y x) ^ (1 / 2 : ℝ) - y x) x) ∧
    Tendsto y atTop (𝓝 1) := by
  intro y
  have hy1 : y 1 = y₀ := by simp [y, Real.sq_sqrt hy₀.le]
  have hu_pos : ∀ x : ℝ, 1 ≤ x → 0 < 1 + (Real.sqrt y₀ - 1) * Real.exp (-(x - 1) / 2) := by
    intro x hx
    have hexp_pos : 0 < Real.exp (-(x - 1) / 2) := Real.exp_pos _
    have hexp_le : Real.exp (-(x - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases le_total 1 (Real.sqrt y₀) with hge | hle
    · nlinarith
    · have hsqrt_pos : 0 < Real.sqrt y₀ := Real.sqrt_pos.mpr hy₀
      nlinarith
  have hy_pos : ∀ x : ℝ, 1 ≤ x → 0 < y x := fun x hx ↦ sq_pos_of_pos (hu_pos x hx)
  have hy_sol : ∀ x : ℝ, 1 ≤ x →
      HasGenLocalDerivWithinAt (fun _ _ ↦ 1) 1 y (Set.Ioi 0)
        ((y x) ^ (1 / 2 : ℝ) - y x) x := by
    intro x hx
    have hx_Ioi : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one hx
    let u : ℝ → ℝ := fun s ↦ 1 + (Real.sqrt y₀ - 1) * Real.exp (-(s - 1) / 2)
    have hux : 0 < u x := hu_pos x hx
    have hu_deriv : HasDerivAt u ((Real.sqrt y₀ - 1) * (Real.exp (-(x - 1) / 2) * (-1 / 2))) x := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s - 1) / 2) (-1 / 2) x := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(s - 1)) (-1) x := ((hasDerivAt_id x).sub_const 1).neg
        simpa using h1.div_const (2 : ℝ)
      exact (((Real.hasDerivAt_exp (-(x - 1) / 2)).comp x hlin).const_mul
        (Real.sqrt y₀ - 1)).const_add (1 : ℝ)
    have hy_deriv : HasDerivAt y
        (2 * u x ^ (2 - 1) * ((Real.sqrt y₀ - 1) * (Real.exp (-(x - 1) / 2) * (-1 / 2)))) x :=
      hu_deriv.pow 2
    have hy_half : (y x) ^ (1 / 2 : ℝ) = u x := by
      change (u x ^ 2) ^ (1 / 2 : ℝ) = u x
      rw [← Real.rpow_natCast (u x) 2, ← Real.rpow_mul hux.le]
      norm_num
    have hval : 2 * u x ^ (2 - 1) * ((Real.sqrt y₀ - 1) * (Real.exp (-(x - 1) / 2) * (-1 / 2))) =
        (y x) ^ (1 / 2 : ℝ) - y x := by
      rw [hy_half]
      change 2 * u x ^ (2 - 1) * ((Real.sqrt y₀ - 1) * (Real.exp (-(x - 1) / 2) * (-1 / 2))) =
        u x - u x ^ 2
      dsimp only [u]
      ring
    rw [hval] at hy_deriv
    refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real hx_Ioi zero_lt_one le_rfl
      zero_lt_one).mpr ?_
    rw [div_one]
    exact hy_deriv.hasDerivWithinAt
  have hy_tendsto : Tendsto y atTop (𝓝 1) := by
    have hlin : Tendsto (fun x : ℝ ↦ -(x - 1) / 2) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨1 - 2 * b, fun x hx ↦ by linarith⟩
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x - 1) / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hu_lim : Tendsto (fun x : ℝ ↦ 1 + (Real.sqrt y₀ - 1) * Real.exp (-(x - 1) / 2))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hexp.const_mul (Real.sqrt y₀ - 1))
    simpa [y] using hu_lim.pow 2
  exact ⟨hy1, hy_pos, hy_sol, hy_tendsto⟩

/-- **Counterexample to `Theorem 8(4)` at `y₀ = 0` (`n = 2`, `p ≡ 0`, `q ≡ 1`, `T ≡ 1`, `a = 0`,
`t₀ = 0`)**: at `y₀ = 0` and `n = 2 > 1`, `0 ^ (1 - 2) = 0 ^ (-1 : ℝ) = 0`, so
`bernoulliInitConst = 0`, `bernoulliAuxLinSol ... (1 / 2) = -1 / 2`, and
`bernoulliInitSol ... (1 / 2) = -2 ≠ 0` (whereas the unique solution with `y(0) = 0` is
`y ≡ 0`). -/
theorem theorem8_part4_zero_formula_counterexample :
    bernoulliInitConst (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 = 0 ∧
    bernoulliAuxLinSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 (1 / 2) = -(1 / 2) ∧
    bernoulliInitSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 (1 / 2) = -2 ∧
    bernoulliInitSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 (1 / 2) ≠ 0 := by
  have hC : bernoulliInitConst (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 = 0 := by
    simp only [bernoulliInitConst_apply, genLocalIntegral_apply,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, inv_zero]
    norm_num
  have hz : bernoulliAuxLinSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 (1 / 2) =
      -(1 / 2) := by
    simp only [bernoulliAuxLinSol_apply, linearGenSol_apply, genLocalIntegral_apply]
    norm_num
  have hy : bernoulliInitSol (fun _ _ ↦ 1) 1 0 (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 (1 / 2) = -2 := by
    rw [bernoulliInitSol_apply, bernoulliGenSol_apply, hC, hz,
      show (1 - (2 : ℝ))⁻¹ = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  exact ⟨hC, hz, hy, by rw [hy]; norm_num⟩

/-- **Counterexample to `Theorem 8(4)` when `1 / (1 - n) = r / s` has odd denominator `s` but
even numerator `r` (`n = 5 / 2`)**: `1 / (1 - (5 / 2 : ℝ)) = (-2 : ℤ) / (3 : ℤ)` with `Odd 3`,
yet `((-1 : ℝ) ^ (1 - (5 / 2 : ℝ))) ^ ((1 - (5 / 2 : ℝ))⁻¹) = 0 ≠ -1`. -/
theorem theorem8_part4_even_num_counterexample :
    1 / (1 - (5 / 2 : ℝ)) = ((-2 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) ∧
    Odd (3 : ℤ) ∧
    ((-1 : ℝ) ^ (1 - (5 / 2 : ℝ))) ^ ((1 - (5 / 2 : ℝ))⁻¹) = 0 ∧
    ((-1 : ℝ) ^ (1 - (5 / 2 : ℝ))) ^ ((1 - (5 / 2 : ℝ))⁻¹) ≠ -1 := by
  have hfrac : 1 / (1 - (5 / 2 : ℝ)) = ((-2 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) := by norm_num
  have hodd3 : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  have hbase : (-1 : ℝ) ^ (1 - (5 / 2 : ℝ)) = 0 := by
    rw [show 1 - (5 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
    have hcos : Real.cos (-(3 / 2 : ℝ) * Real.pi) = 0 := by
      have harg : -(3 / 2 : ℝ) * Real.pi = Real.pi / 2 + (-1 : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
    rw [hcos, mul_zero]
  have hpow : ((-1 : ℝ) ^ (1 - (5 / 2 : ℝ))) ^ ((1 - (5 / 2 : ℝ))⁻¹) = 0 := by
    rw [hbase, Real.zero_rpow (by norm_num)]
  exact ⟨hfrac, hodd3, hpow, by rw [hpow]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2307_15755

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import PaperLib.RingTheory.LaurentSeries.ParshinResidue

import TauCeti.RingTheory.PowerSeries.Exp

/-!
# Constant Term Method via Exponential Substitution on Rational Functions

This module formalizes Section 5.1 of Feihu Liu and Guoce Xin,
*A Combinatorial Approach to Frobenius Numbers of Some Special Sequences* (`arXiv:2303.07149v1`),
developing the exponential-substitution constant-term method on `RatFunc K`, `LaurentPolynomial K`,
`PowerSeries K`, and `LaurentSeries K` over any characteristic-zero field `K`.

## Main declarations

- `Papers.arxiv_2303_07149.expMinusOneSeries`, `Papers.arxiv_2303_07149.expMinusOneSeries_def`,
  `Papers.arxiv_2303_07149.constantCoeff_expMinusOneSeries`,
  `Papers.arxiv_2303_07149.coeff_one_expMinusOneSeries`,
  `Papers.arxiv_2303_07149.expMinusOneSeries_ne_zero`: the zero-constant, order-one power series
  `e^t - 1`.
- `Papers.arxiv_2303_07149.expLaurentHom`, `Papers.arxiv_2303_07149.expLaurentHom_def`,
  `Papers.arxiv_2303_07149.expLaurentHom_C`, `Papers.arxiv_2303_07149.expLaurentHom_smul`,
  `Papers.arxiv_2303_07149.expLaurentHom_X`, `Papers.arxiv_2303_07149.expLaurentHom_algebraMap`,
  `Papers.arxiv_2303_07149.expLaurentHom_X_zpow`: the exponential substitution `K`-algebra
  homomorphism `RatFunc K →ₐ[K] LaurentSeries K` sending `X ↦ e^t` and `X ^ n ↦ e^{nt}` (`n : ℤ`).
- `Papers.arxiv_2303_07149.expLaurentHom_mem_powerSeries_of_eval_ne_zero`,
  `Papers.arxiv_2303_07149.evalAt_one_eq_constTerm_expLaurentHom`: regularity preservation at
  `X = 1` and equality `evalAt 1 f = constTerm (expLaurentHom f)`.
- `Papers.arxiv_2303_07149.evalAt_one_sum_eq_sum_constTerm_expLaurentHom`: finite-sum
  constant-term formula when the total rational function `E = ∑ i ∈ s, F i` is regular at `X = 1`.
- `Papers.arxiv_2303_07149.exp_coeff_div_factorial`,
  `Papers.arxiv_2303_07149.invOneSubExpFactor`,
  `Papers.arxiv_2303_07149.invOneSubExpFactor_def`,
  `Papers.arxiv_2303_07149.single_one_div_one_sub_exp`,
  `Papers.arxiv_2303_07149.coeff_invOneSubExpFactor`: power-series expansions for `e^t` and
  `t / (1 - e^{bt})` in terms of Bernoulli numbers.
- `Papers.arxiv_2303_07149.laurentPolyExpSeries`,
  `Papers.arxiv_2303_07149.laurentPolyExpSeries_def`,
  `Papers.arxiv_2303_07149.coeff_laurentPolyExpSeries`,
  `Papers.arxiv_2303_07149.coe_laurentPolyExpSeries`,
  `Papers.arxiv_2303_07149.constTerm_expLaurentHom_div_prod_one_sub`: constant-term formula for a
  simple Elliott-rational function `L(X) / ∏ j, (1 - X ^ b j)`.
- `Papers.arxiv_2303_07149.constTerm_expLaurentHom_one_sub_X_cube_div_one_sub_X_rat`,
  `Papers.arxiv_2303_07149.evalAt_one_elliott_cancellation_rat`,
  `Papers.arxiv_2303_07149.constTerm_expLaurentHom_two_factor_rat`: concrete witnesses over `ℚ`.

## Source correspondence

Source file: `main.tex` (Section 5.1, lines 1121–1179).

- Exponential substitution `x ↦ e^t` (lines 1136–1140):
  `Papers.arxiv_2303_07149.expMinusOneSeries`, `Papers.arxiv_2303_07149.expLaurentHom`,
  `Papers.arxiv_2303_07149.expLaurentHom_X`, `Papers.arxiv_2303_07149.expLaurentHom_X_zpow`,
  `Papers.arxiv_2303_07149.expLaurentHom_mem_powerSeries_of_eval_ne_zero`,
  `Papers.arxiv_2303_07149.evalAt_one_eq_constTerm_expLaurentHom`.
- Proposition (lines 1141–1146):
  `Papers.arxiv_2303_07149.evalAt_one_sum_eq_sum_constTerm_expLaurentHom`.
- `\label{tet}`, `\label{et}` (lines 1148–1155):
  `Papers.arxiv_2303_07149.exp_coeff_div_factorial`,
  `Papers.arxiv_2303_07149.invOneSubExpFactor`,
  `Papers.arxiv_2303_07149.single_one_div_one_sub_exp`,
  `Papers.arxiv_2303_07149.coeff_invOneSubExpFactor`.
- `\label{ctpolynomE}` (lines 1157–1175):
  `Papers.arxiv_2303_07149.laurentPolyExpSeries`,
  `Papers.arxiv_2303_07149.coeff_laurentPolyExpSeries`,
  `Papers.arxiv_2303_07149.coe_laurentPolyExpSeries`,
  `Papers.arxiv_2303_07149.constTerm_expLaurentHom_div_prod_one_sub`.

## Formalization notes

None.
-/

public section

open scoped LaurentPolynomial LaurentSeries PowerSeries Polynomial

namespace Papers.arxiv_2303_07149

open RatFunc PaperLib.RatFunc

section ExponentialSubstitution

variable (K : Type*) [Field K] [CharZero K]

/-- The formal power series `e^t - 1` over `K`, used for substituting `X ↦ e^t` at `X = 1`. -/
noncomputable def expMinusOneSeries : PowerSeries K :=
  PowerSeries.exp K - 1

/-- Definitional formula for `expMinusOneSeries`. -/
theorem expMinusOneSeries_def :
    expMinusOneSeries K = PowerSeries.exp K - 1 := by
  unfold expMinusOneSeries; rfl

/-- The power series `e^t - 1` has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_expMinusOneSeries :
    PowerSeries.constantCoeff (expMinusOneSeries K) = 0 := by
  rw [expMinusOneSeries_def, map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]

/-- The linear coefficient of `e^t - 1` equals `1`. -/
@[simp, grind =]
theorem coeff_one_expMinusOneSeries :
    PowerSeries.coeff 1 (expMinusOneSeries K) = 1 := by
  rw [expMinusOneSeries_def, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
  simp

/-- The power series `e^t - 1` is nonzero. -/
theorem expMinusOneSeries_ne_zero : expMinusOneSeries K ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [coeff_one_expMinusOneSeries, map_zero] at hc
  exact one_ne_zero hc

variable {K}

/-- The exponential substitution `K`-algebra homomorphism `RatFunc K →ₐ[K] LaurentSeries K`
sending `X ↦ e^t`, constructed by composing `TauCeti.LaurentSeries.substAlgHom` for `e^t - 1`
with the localization `RatFunc.locAtOneHom` around `X = 1`. -/
noncomputable def expLaurentHom : RatFunc K →ₐ[K] LaurentSeries K :=
  (TauCeti.LaurentSeries.substAlgHom (constantCoeff_expMinusOneSeries K)
    (expMinusOneSeries_ne_zero K)).comp
    { (locAtOneHom (K := K)) with
      commutes' := fun r ↦ by
        change locAtOneHom (algebraMap K (RatFunc K) r) = algebraMap K (LaurentSeries K) r
        rw [algebraMap_eq_C, locAtOneHom_C, _root_.LaurentSeries.algebraMap_apply] }

/-- Definitional formula for `expLaurentHom`. -/
theorem expLaurentHom_def (f : RatFunc K) :
    expLaurentHom f =
      TauCeti.LaurentSeries.substAlgHom (constantCoeff_expMinusOneSeries K)
        (expMinusOneSeries_ne_zero K) (locAtOneHom f) := by
  unfold expLaurentHom; rfl

/-- `expLaurentHom` maps constants `C r` to `HahnSeries.C r`. -/
@[simp, grind =]
theorem expLaurentHom_C (r : K) : expLaurentHom (C r) = HahnSeries.C r := by
  rw [expLaurentHom_def, locAtOneHom_C, ← _root_.LaurentSeries.algebraMap_apply, AlgHom.commutes]

/-- `expLaurentHom` is `K`-linear for scalar multiplication. -/
@[simp, grind =]
theorem expLaurentHom_smul (r : K) (f : RatFunc K) :
    expLaurentHom (r • f) = r • expLaurentHom f := by
  rw [smul_eq_C_mul, map_mul, expLaurentHom_C, HahnSeries.C_mul_eq_smul]

/-- `expLaurentHom` maps the indeterminate `X` to `PowerSeries.exp K` inside
`LaurentSeries K`. -/
@[simp, grind =]
theorem expLaurentHom_X :
    expLaurentHom (RatFunc.X : RatFunc K) = (PowerSeries.exp K : LaurentSeries K) := by
  rw [expLaurentHom_def, locAtOneHom_X, map_add, map_one,
    TauCeti.LaurentSeries.substAlgHom_single_one, ← PowerSeries.coe_one, ← PowerSeries.coe_add,
    expMinusOneSeries_def, add_sub_cancel]

/-- `expLaurentHom` maps a polynomial `p : K[X]` to `p(e^t)` in `PowerSeries K` coerced
to `LaurentSeries K`. -/
@[simp, grind =]
theorem expLaurentHom_algebraMap (p : K[X]) :
    expLaurentHom (algebraMap K[X] (RatFunc K) p) =
      ((Polynomial.aeval (PowerSeries.exp K) p : PowerSeries K) : LaurentSeries K) := by
  have h : (expLaurentHom (K := K)).toRingHom.comp (algebraMap K[X] (RatFunc K)) =
      (HahnSeries.ofPowerSeries ℤ K).comp
        (Polynomial.aeval (PowerSeries.exp K)).toRingHom := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · simp [algebraMap_C, PowerSeries.algebraMap_eq]
    · simp [algebraMap_X]
  exact DFunLike.congr_fun h p

/-- `expLaurentHom` maps every integer power `X ^ n` (`n : ℤ`) to `e^{n t}` inside
`LaurentSeries K`. -/
theorem expLaurentHom_X_zpow (n : ℤ) :
    expLaurentHom ((RatFunc.X : RatFunc K) ^ n) =
      (PowerSeries.rescale (n : K) (PowerSeries.exp K) : LaurentSeries K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, map_pow, expLaurentHom_X, ← PowerSeries.coe_pow,
      PowerSeries.exp_pow_eq_rescale_exp, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, expLaurentHom_X, ← PowerSeries.coe_pow,
      PowerSeries.exp_pow_eq_rescale_exp, Int.cast_neg, Int.cast_natCast]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← PowerSeries.coe_mul, PowerSeries.rescale_exp_mul_rescale_neg_exp, PowerSeries.coe_one]

/-- Regularity preservation: if `f : RatFunc K` has `f.denom.eval 1 ≠ 0`, then `expLaurentHom f`
lies in `PowerSeries K ⊆ LaurentSeries K` with constant coefficient `evalAt 1 f`. -/
theorem expLaurentHom_mem_powerSeries_of_eval_ne_zero {f : RatFunc K}
    (hf : f.denom.eval 1 ≠ 0) :
    ∃ s : PowerSeries K,
      (s : LaurentSeries K) = expLaurentHom f ∧ PowerSeries.constantCoeff s = evalAt 1 f := by
  have hf1 : f.denom.eval (1 : K)⁻¹ ≠ 0 := by rwa [inv_one]
  obtain ⟨t, ht, htc⟩ :=
    shiftLaurentHom_div_mem_powerSeries (ζ := (1 : K)) one_ne_zero (p := f.num) hf1
  rw [num_div_denom, ← locAtOneHom_def] at ht
  rw [inv_one, ← evalAt_def] at htc
  refine ⟨t.subst (expMinusOneSeries K), ?_, ?_⟩
  · rw [expLaurentHom_def, ← ht, TauCeti.LaurentSeries.substAlgHom_coe]
  · exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_expMinusOneSeries K) t).trans
      ((Algebra.algebraMap_self_apply _).trans htc)

/-- If `f : RatFunc K` is regular at `X = 1` (`f.denom.eval 1 ≠ 0`), then `evalAt 1 f` equals
the Laurent-series constant term of `expLaurentHom f`. -/
theorem evalAt_one_eq_constTerm_expLaurentHom {f : RatFunc K} (hf : f.denom.eval 1 ≠ 0) :
    evalAt 1 f = LaurentSeries.constTerm (expLaurentHom f) := by
  obtain ⟨s, hs, hsc⟩ := expLaurentHom_mem_powerSeries_of_eval_ne_zero hf
  rw [← hs, LaurentSeries.constTerm_ofPowerSeries, hsc]

end ExponentialSubstitution

section SumConstantTerm

variable {K : Type*} [Field K] [CharZero K]

/-- If a rational function `E` equals a finite sum `∑ i ∈ s, F i` and is regular at `X = 1`
(`E.denom.eval 1 ≠ 0`), then `evalAt 1 E` equals the sum of the Laurent-series constant terms
`LaurentSeries.constTerm (expLaurentHom (F i))`. -/
theorem evalAt_one_sum_eq_sum_constTerm_expLaurentHom {ι : Type*} {s : Finset ι}
    {E : RatFunc K} {F : ι → RatFunc K} (hsum : E = ∑ i ∈ s, F i)
    (hreg : E.denom.eval 1 ≠ 0) :
    evalAt 1 E = ∑ i ∈ s, LaurentSeries.constTerm (expLaurentHom (F i)) := by
  rw [evalAt_one_eq_constTerm_expLaurentHom hreg, hsum, map_sum, LaurentSeries.constTerm_def,
    HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LaurentSeries.constTerm_def]

end SumConstantTerm

section BernoulliFactor

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, the `n`-th coefficient of `PowerSeries.exp K` is
`(n.factorial : K)⁻¹`. -/
theorem exp_coeff_div_factorial (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp K) = (n.factorial : K)⁻¹ := by
  rw [PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]

variable (K)

/-- The formal power series `t / (1 - e^{b t}) = -b⁻¹ * B(b t)` over `K`, where `B` is the
Bernoulli generating series `bernoulliPowerSeries K`. -/
noncomputable def invOneSubExpFactor (b : ℤ) : PowerSeries K :=
  -((b : K)⁻¹ • PowerSeries.rescale (b : K) (bernoulliPowerSeries K))

/-- Definitional formula for `invOneSubExpFactor`. -/
theorem invOneSubExpFactor_def (b : ℤ) :
    invOneSubExpFactor K b =
      -((b : K)⁻¹ • PowerSeries.rescale (b : K) (bernoulliPowerSeries K)) := by
  unfold invOneSubExpFactor; rfl

variable {K}

/-- For nonzero `b : ℤ`, `t / (1 - e^{b t})` in `LaurentSeries K` agrees with
`invOneSubExpFactor K b` coerced from `PowerSeries K`. -/
theorem single_one_div_one_sub_exp {b : ℤ} (hb : b ≠ 0) :
    HahnSeries.single (1 : ℤ) (1 : K) / (1 - expLaurentHom (X ^ b)) =
      (invOneSubExpFactor K b : LaurentSeries K) := by
  have hbK : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hps : invOneSubExpFactor K b * (1 - PowerSeries.rescale (b : K) (PowerSeries.exp K)) =
      PowerSeries.X := by
    have hresc := congrArg (PowerSeries.rescale (b : K))
      (bernoulliPowerSeries_mul_exp_sub_one K)
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hresc
    calc
      invOneSubExpFactor K b * (1 - PowerSeries.rescale (b : K) (PowerSeries.exp K)) =
          (b : K)⁻¹ • (PowerSeries.rescale (b : K) (bernoulliPowerSeries K) *
            (PowerSeries.rescale (b : K) (PowerSeries.exp K) - 1)) := by
        rw [invOneSubExpFactor_def, neg_mul, smul_mul_assoc, ← smul_neg, ← mul_neg, neg_sub]
      _ = (b : K)⁻¹ • (PowerSeries.C (b : K) * PowerSeries.X) := by rw [hresc]
      _ = PowerSeries.C ((b : K)⁻¹ * (b : K)) * PowerSeries.X := by
        rw [← smul_mul_assoc, PowerSeries.smul_eq_C_mul, ← map_mul]
      _ = PowerSeries.X := by rw [inv_mul_cancel₀ hbK, map_one, one_mul]
  have hls : (invOneSubExpFactor K b : LaurentSeries K) * (1 - expLaurentHom (X ^ b)) =
      HahnSeries.single (1 : ℤ) (1 : K) := by
    have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hps
    rwa [map_mul, map_sub, map_one, PowerSeries.coe_X, ← expLaurentHom_X_zpow] at hcoe
  have hden_ne : (1 - expLaurentHom (X ^ b) : LaurentSeries K) ≠ 0 :=
    right_ne_zero_of_mul (hls.symm ▸ HahnSeries.single_ne_zero (one_ne_zero : (1 : K) ≠ 0))
  exact (div_eq_iff hden_ne).mpr hls.symm

private lemma coeff_bernoulliPowerSeries (n : ℕ) :
    PowerSeries.coeff n (bernoulliPowerSeries K) =
      algebraMap ℚ K (bernoulli n / (n.factorial : ℚ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n)
      (PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp K)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at hcoeff
    dsimp only at hcoeff
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
      PaperLib.PowerSeries.constantCoeff_dividedExp, mul_one, PowerSeries.coeff_one] at hcoeff
    have hspec := bernoulli_spec' n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hspec
    dsimp only at hspec
    rw [Nat.sub_self, add_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add,
      div_one, one_mul] at hspec
    have hsum_eq :
        ∑ i ∈ Finset.range n,
          PowerSeries.coeff i (bernoulliPowerSeries K) *
            PowerSeries.coeff (n - i) (PaperLib.PowerSeries.dividedExp K) =
        ∑ i ∈ Finset.range n,
          algebraMap ℚ K
            (((i + (n - i)).choose (n - i) : ℚ) / ((n - i : ℕ) + 1) *
              bernoulli i / (n.factorial : ℚ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      rw [ih i hi_lt, PaperLib.PowerSeries.coeff_dividedExp, ← map_mul]
      congr 1
      have hdvd : i.factorial * (n - i).factorial ∣ (i + (n - i)).factorial :=
        Nat.factorial_mul_factorial_dvd_factorial_add i (n - i)
      have hch : ((i + (n - i)).choose (n - i) : ℚ) =
          ((i + (n - i)).factorial : ℚ) /
            ((i.factorial : ℚ) * ((n - i).factorial : ℚ)) := by
        rw [Nat.add_choose, Nat.cast_div hdvd (by positivity), Nat.cast_mul]
      have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
      have h3 : (((n - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      rw [hch, add_tsub_cancel_of_le hi_lt.le, Nat.factorial_succ]
      push_cast
      field_simp
    have htot := congrArg (fun q : ℚ ↦ algebraMap ℚ K (q / (n.factorial : ℚ))) hspec
    rw [add_div, map_add, Finset.sum_div, map_sum, ← hsum_eq] at htot
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte] at hcoeff
      simpa using hcoeff
    · simp only [hn, ↓reduceIte] at hcoeff htot
      rw [zero_div, map_zero] at htot
      linear_combination hcoeff - htot

/-- For nonzero `b : ℤ` and any `n : ℕ`, the `X^n`-coefficient of `invOneSubExpFactor K b`
is `- ((bernoulli n : K) * (b : K) ^ ((n : ℤ) - 1) / (n.factorial : K))`. -/
theorem coeff_invOneSubExpFactor {b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (invOneSubExpFactor K b) =
      -((bernoulli n : K) * (b : K) ^ ((n : ℤ) - 1) / (n.factorial : K)) := by
  have hbK : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [invOneSubExpFactor_def, map_neg, LinearMap.map_smul, smul_eq_mul,
    PowerSeries.coeff_rescale, coeff_bernoulliPowerSeries, map_div₀, eq_ratCast, map_natCast]
  have hpow : (b : K)⁻¹ * (b : K) ^ n = (b : K) ^ ((n : ℤ) - 1) := by
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hbK, add_comm (-1 : ℤ) n, sub_eq_add_neg]
  calc
    -((b : K)⁻¹ * ((b : K) ^ n * ((bernoulli n : K) / (n.factorial : K)))) =
        -((bernoulli n : K) * ((b : K)⁻¹ * (b : K) ^ n) / (n.factorial : K)) := by ring
    _ = -((bernoulli n : K) * (b : K) ^ ((n : ℤ) - 1) / (n.factorial : K)) := by rw [hpow]

end BernoulliFactor

section ElliottConstantTerm

variable {K : Type*} [Field K] [CharZero K]

/-- The power series `L(e^t) = ∑_k c_k e^{k t}` associated to a Laurent polynomial
`L : LaurentPolynomial K`. -/
noncomputable def laurentPolyExpSeries (L : LaurentPolynomial K) : PowerSeries K :=
  L.coeff.sum fun k c ↦ c • PowerSeries.rescale (k : K) (PowerSeries.exp K)

/-- Definitional formula for `laurentPolyExpSeries`. -/
theorem laurentPolyExpSeries_def (L : LaurentPolynomial K) :
    laurentPolyExpSeries L =
      L.coeff.sum fun k c ↦ c • PowerSeries.rescale (k : K) (PowerSeries.exp K) := by
  unfold laurentPolyExpSeries; rfl

/-- Coefficient formula for `laurentPolyExpSeries`: the coefficient of `t^n` in `L(e^t)` is
`(∑_k c_k k^n) / n!`. -/
theorem coeff_laurentPolyExpSeries (L : LaurentPolynomial K) (n : ℕ) :
    PowerSeries.coeff n (laurentPolyExpSeries L) =
      (L.coeff.sum fun k c ↦ c * (k : K) ^ n) * (n.factorial : K)⁻¹ := by
  rw [laurentPolyExpSeries_def, Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, PowerSeries.coeff_rescale, exp_coeff_div_factorial,
    mul_assoc]

/-- Additivity of `laurentPolyExpSeries`. -/
@[simp, grind =]
theorem laurentPolyExpSeries_add (L₁ L₂ : LaurentPolynomial K) :
    laurentPolyExpSeries (L₁ + L₂) = laurentPolyExpSeries L₁ + laurentPolyExpSeries L₂ := by
  rw [laurentPolyExpSeries_def, laurentPolyExpSeries_def, laurentPolyExpSeries_def,
    AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul K _) fun _ _ _ ↦ add_smul _ _ _

/-- Negation compatibility of `laurentPolyExpSeries`. -/
@[simp, grind =]
theorem laurentPolyExpSeries_neg (L : LaurentPolynomial K) :
    laurentPolyExpSeries (-L) = -laurentPolyExpSeries L := by
  apply eq_neg_of_add_eq_zero_left
  rw [← laurentPolyExpSeries_add, neg_add_cancel, laurentPolyExpSeries_def]
  simp

/-- Subtraction compatibility of `laurentPolyExpSeries`. -/
@[simp, grind =]
theorem laurentPolyExpSeries_sub (L₁ L₂ : LaurentPolynomial K) :
    laurentPolyExpSeries (L₁ - L₂) = laurentPolyExpSeries L₁ - laurentPolyExpSeries L₂ := by
  rw [sub_eq_add_neg, laurentPolyExpSeries_add, laurentPolyExpSeries_neg, sub_eq_add_neg]

private lemma laurentPolyExpSeries_C_mul_T (r : K) (k : ℤ) :
    laurentPolyExpSeries (LaurentPolynomial.C r * LaurentPolynomial.T k) =
      r • PowerSeries.rescale (k : K) (PowerSeries.exp K) := by
  rw [laurentPolyExpSeries_def, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_smul K (PowerSeries.rescale (k : K) (PowerSeries.exp K)))]

/-- `laurentPolyExpSeries` maps constants `LaurentPolynomial.C r` to `PowerSeries.C r`. -/
@[simp, grind =]
theorem laurentPolyExpSeries_C (r : K) :
    laurentPolyExpSeries (LaurentPolynomial.C r) = PowerSeries.C r := by
  rw [← mul_one (LaurentPolynomial.C r), ← LaurentPolynomial.T_zero, laurentPolyExpSeries_C_mul_T]
  simp [PowerSeries.smul_eq_C_mul]

/-- `laurentPolyExpSeries` maps `LaurentPolynomial.T k` to `e^{k t}`. -/
@[simp, grind =]
theorem laurentPolyExpSeries_T (k : ℤ) :
    laurentPolyExpSeries (LaurentPolynomial.T k) =
      PowerSeries.rescale (k : K) (PowerSeries.exp K) := by
  rw [← one_mul (LaurentPolynomial.T k), ← map_one LaurentPolynomial.C,
    laurentPolyExpSeries_C_mul_T, one_smul]

/-- `laurentPolyExpSeries` maps `1` to `1`. -/
@[simp, grind =]
theorem laurentPolyExpSeries_one : laurentPolyExpSeries (1 : LaurentPolynomial K) = 1 := by
  rw [← LaurentPolynomial.T_zero, laurentPolyExpSeries_T, Int.cast_zero, PowerSeries.rescale_zero,
    RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one]

/-- Coercing `laurentPolyExpSeries L` to `LaurentSeries K` coincides with
`expLaurentHom (laurentPolyAlgHom K L)`. -/
@[simp, grind =]
theorem coe_laurentPolyExpSeries (L : LaurentPolynomial K) :
    (laurentPolyExpSeries L : LaurentSeries K) = expLaurentHom (laurentPolyAlgHom K L) := by
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [laurentPolyExpSeries_add, PowerSeries.coe_add, hp, hq, map_add, map_add]
  | C_mul_T k r =>
    rw [laurentPolyExpSeries_C_mul_T, PowerSeries.coe_smul, map_mul, laurentPolyAlgHom_C,
      laurentPolyAlgHom_T, map_mul, expLaurentHom_C, expLaurentHom_X_zpow,
      HahnSeries.C_mul_eq_smul]

/-- Constant-term formula for a simple Elliott-rational function: for any Laurent polynomial
`L : LaurentPolynomial K` and nonzero integers `b : Fin m → ℤ`, the constant term of
`expLaurentHom (laurentPolyAlgHom K L / ∏ j : Fin m, (1 - X ^ b j))` equals the `[t^m]`
coefficient of `laurentPolyExpSeries L * ∏ j : Fin m, invOneSubExpFactor K (b j)`. -/
theorem constTerm_expLaurentHom_div_prod_one_sub {m : ℕ} (L : LaurentPolynomial K)
    {b : Fin m → ℤ} (hb : ∀ j, b j ≠ 0) :
    LaurentSeries.constTerm
        (expLaurentHom (laurentPolyAlgHom K L / ∏ j : Fin m, (1 - X ^ b j))) =
      ∑ n ∈ Finset.range (m + 1),
        PowerSeries.coeff n (laurentPolyExpSeries L) *
          PowerSeries.coeff (m - n) (∏ j : Fin m, invOneSubExpFactor K (b j)) := by
  let D : LaurentSeries K := ∏ j : Fin m, (1 - expLaurentHom (X ^ b j))
  let P : PowerSeries K := ∏ j : Fin m, invOneSubExpFactor K (b j)
  have hprod :
      HahnSeries.single (m : ℤ) (1 : K) / D = (P : LaurentSeries K) := by
    have hfac : ∀ j : Fin m,
        HahnSeries.single (1 : ℤ) (1 : K) / (1 - expLaurentHom (X ^ b j)) =
          (invOneSubExpFactor K (b j) : LaurentSeries K) :=
      fun j ↦ single_one_div_one_sub_exp (hb j)
    have hLHS : ∏ _j : Fin m, HahnSeries.single (1 : ℤ) (1 : K) =
        (HahnSeries.single (m : ℤ) (1 : K) : LaurentSeries K) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, HahnSeries.single_pow,
        nsmul_eq_mul, mul_one, one_pow]
    calc
      HahnSeries.single (m : ℤ) (1 : K) / D =
          (∏ _j : Fin m, HahnSeries.single (1 : ℤ) (1 : K)) /
            ∏ j : Fin m, (1 - expLaurentHom (X ^ b j)) := by rw [hLHS]
      _ = ∏ j : Fin m, (HahnSeries.single (1 : ℤ) (1 : K) / (1 - expLaurentHom (X ^ b j))) :=
        (Finset.prod_div_distrib _ _).symm
      _ = ∏ j : Fin m, (invOneSubExpFactor K (b j) : LaurentSeries K) :=
        Finset.prod_congr rfl fun j _ ↦ hfac j
      _ = (P : LaurentSeries K) := (map_prod (HahnSeries.ofPowerSeries ℤ K) _ Finset.univ).symm
  have hseries :
      expLaurentHom (laurentPolyAlgHom K L / ∏ j : Fin m, (1 - X ^ b j)) =
        HahnSeries.single (-(m : ℤ)) (1 : K) * ((laurentPolyExpSeries L * P : PowerSeries K) :
          LaurentSeries K) := by
    have h1 : (HahnSeries.single (-(m : ℤ)) (1 : K) : LaurentSeries K) *
        HahnSeries.single (m : ℤ) (1 : K) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    rw [map_div₀, ← coe_laurentPolyExpSeries, map_prod]
    simp only [map_sub, map_one]
    change (laurentPolyExpSeries L : LaurentSeries K) / D = _
    rw [PowerSeries.coe_mul, ← hprod]
    calc
      (laurentPolyExpSeries L : LaurentSeries K) / D =
          ((laurentPolyExpSeries L : LaurentSeries K) *
            (HahnSeries.single (-(m : ℤ)) (1 : K) * HahnSeries.single (m : ℤ) (1 : K))) / D := by
        rw [h1, mul_one]
      _ = HahnSeries.single (-(m : ℤ)) (1 : K) *
          ((laurentPolyExpSeries L : LaurentSeries K) * (HahnSeries.single (m : ℤ) (1 : K) / D)) :=
        by ring
  rw [hseries, LaurentSeries.constTerm_def, HahnSeries.coeff_single_mul, zero_sub, neg_neg,
    one_mul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end ElliottConstantTerm

section Witnesses

private lemma rat_one_sub_X_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (1 - X ^ k : RatFunc ℚ) ≠ 0 := fun h0 ↦ by
  have hp := (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp
    (by simpa [algebraMap_X] using h0 :
      algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X ^ k) = 0)
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hp
  simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ k by omega] at hc

private lemma rat_inv_one_sub_X_pow_denom_eval_one {k : ℕ} (hk : 1 ≤ k) :
    (1 - X ^ k : RatFunc ℚ)⁻¹.denom.eval 1 = 0 := by
  by_contra hf
  have h1 := congrArg (evalAt (1 : ℚ)) (mul_inv_cancel₀ (rat_one_sub_X_pow_ne_zero hk))
  have hreg : (1 - X ^ k : RatFunc ℚ).denom.eval 1 ≠ 0 := by
    rw [show (1 - X ^ k : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X ^ k) by simp [algebraMap_X], denom_algebraMap]
    simp
  rw [evalAt_mul hreg hf, evalAt_one] at h1
  have hz : evalAt (1 : ℚ) (1 - X ^ k) = 0 := by
    rw [show (1 - X ^ k : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X ^ k) by simp [algebraMap_X], evalAt_algebraMap]
    simp
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

/-- Concrete witness over `ℚ`: `(1 - X^3) / (1 - X)` evaluates to `3` at `X = 1`, matching the
constant term of its exponential substitution and the Elliott constant-term formula. -/
theorem constTerm_expLaurentHom_one_sub_X_cube_div_one_sub_X_rat :
    LaurentSeries.constTerm (expLaurentHom ((1 - X ^ 3 : RatFunc ℚ) / (1 - X))) = 3 ∧
      evalAt 1 ((1 - X ^ 3 : RatFunc ℚ) / (1 - X)) = 3 := by
  have hL : (1 - X ^ 3 : RatFunc ℚ) / (1 - X) =
      laurentPolyAlgHom ℚ (1 - LaurentPolynomial.T 3) / ∏ _j : Fin 1, (1 - X ^ (1 : ℤ)) := by
    simp
  have hb : ∀ _j : Fin 1, (1 : ℤ) ≠ 0 := fun _ ↦ one_ne_zero
  have hct : LaurentSeries.constTerm (expLaurentHom ((1 - X ^ 3 : RatFunc ℚ) / (1 - X))) = 3 := by
    rw [hL, constTerm_expLaurentHom_div_prod_one_sub _ hb, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Fin.prod_univ_one]
    have hc0 : PowerSeries.coeff 0
        (laurentPolyExpSeries (1 - LaurentPolynomial.T 3 : LaurentPolynomial ℚ)) = 0 := by
      simp
    have hc1 : PowerSeries.coeff 1
        (laurentPolyExpSeries (1 - LaurentPolynomial.T 3 : LaurentPolynomial ℚ)) = -3 := by
      simp [PowerSeries.coeff_rescale]
    have hf0 : PowerSeries.coeff 0 (invOneSubExpFactor ℚ 1) = -1 := by
      rw [coeff_invOneSubExpFactor one_ne_zero 0]; norm_num
    rw [hc0, hc1, hf0]; norm_num
  have hev : evalAt 1 ((1 - X ^ 3 : RatFunc ℚ) / (1 - X)) = 3 := by
    have hpoly : (1 - X ^ 3 : RatFunc ℚ) / (1 - X) =
        algebraMap ℚ[X] (RatFunc ℚ) (1 + Polynomial.X + Polynomial.X ^ 2) := by
      rw [div_eq_iff (by simpa using rat_one_sub_X_pow_ne_zero (k := 1) le_rfl)]
      simp only [map_add, map_one, algebraMap_X, map_pow]
      ring
    rw [hpoly, evalAt_algebraMap]
    norm_num
  exact ⟨hct, hev⟩

/-- Concrete pole-cancellation witness over `ℚ`: individual summands `2 / (1 - X^2)` and
`-1 / (1 - X)` each have a pole at `X = 1`, yet their sum is regular at `X = 1` with value `1/2`,
computed via `evalAt_one_sum_eq_sum_constTerm_expLaurentHom` as `1 - 1/2 = 1/2`. -/
theorem evalAt_one_elliott_cancellation_rat :
    (1 - X : RatFunc ℚ)⁻¹.denom.eval 1 = 0 ∧
      (1 - X ^ 2 : RatFunc ℚ)⁻¹.denom.eval 1 = 0 ∧
      LaurentSeries.constTerm (expLaurentHom (2 / (1 - X ^ 2 : RatFunc ℚ))) = 1 ∧
      LaurentSeries.constTerm (expLaurentHom (1 / (1 - X : RatFunc ℚ))) = 1 / 2 ∧
      evalAt 1 (2 / (1 - X ^ 2) - 1 / (1 - X) : RatFunc ℚ) = 1 / 2 := by
  have hp1 : (1 - X : RatFunc ℚ)⁻¹.denom.eval 1 = 0 := by
    simpa using rat_inv_one_sub_X_pow_denom_eval_one (k := 1) le_rfl
  have hp2 : (1 - X ^ 2 : RatFunc ℚ)⁻¹.denom.eval 1 = 0 :=
    rat_inv_one_sub_X_pow_denom_eval_one (k := 2) (by decide)
  have hct2 : LaurentSeries.constTerm (expLaurentHom (2 / (1 - X ^ 2 : RatFunc ℚ))) = 1 := by
    have hL : (2 / (1 - X ^ 2 : RatFunc ℚ)) =
        laurentPolyAlgHom ℚ (LaurentPolynomial.C 2) / ∏ _j : Fin 1, (1 - X ^ (2 : ℤ)) := by
      simp
    rw [hL, constTerm_expLaurentHom_div_prod_one_sub _ (fun _ ↦ by decide), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Fin.prod_univ_one]
    have hc0 : PowerSeries.coeff 0
        (laurentPolyExpSeries (LaurentPolynomial.C 2 : LaurentPolynomial ℚ)) = 2 := by simp
    have hc1 : PowerSeries.coeff 1
        (laurentPolyExpSeries (LaurentPolynomial.C 2 : LaurentPolynomial ℚ)) = 0 := by simp
    have hf1 : PowerSeries.coeff 1 (invOneSubExpFactor ℚ 2) = 1 / 2 := by
      rw [coeff_invOneSubExpFactor (by decide) 1]; norm_num
    rw [hc0, hc1, hf1]; norm_num
  have hct1 : LaurentSeries.constTerm (expLaurentHom (1 / (1 - X : RatFunc ℚ))) = 1 / 2 := by
    have hL : (1 / (1 - X : RatFunc ℚ)) =
        laurentPolyAlgHom ℚ (LaurentPolynomial.C 1) / ∏ _j : Fin 1, (1 - X ^ (1 : ℤ)) := by
      simp
    rw [hL, constTerm_expLaurentHom_div_prod_one_sub _ (fun _ ↦ one_ne_zero), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Fin.prod_univ_one]
    have hc0 : PowerSeries.coeff 0
        (laurentPolyExpSeries (LaurentPolynomial.C 1 : LaurentPolynomial ℚ)) = 1 := by simp
    have hc1 : PowerSeries.coeff 1
        (laurentPolyExpSeries (LaurentPolynomial.C 1 : LaurentPolynomial ℚ)) = 0 := by simp
    have hf1 : PowerSeries.coeff 1 (invOneSubExpFactor ℚ 1) = 1 / 2 := by
      rw [coeff_invOneSubExpFactor one_ne_zero 1]; norm_num
    rw [hc0, hc1, hf1]; norm_num
  have hsum : (2 / (1 - X ^ 2) - 1 / (1 - X) : RatFunc ℚ) =
      ∑ i : Fin 2, if i = 0 then (2 / (1 - X ^ 2) : RatFunc ℚ) else -(1 / (1 - X)) := by
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  have hreg : (2 / (1 - X ^ 2) - 1 / (1 - X) : RatFunc ℚ).denom.eval 1 ≠ 0 := by
    have hred : (2 / (1 - X ^ 2) - 1 / (1 - X) : RatFunc ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) (1 + Polynomial.X) := by
      have h1X : (1 - X : RatFunc ℚ) ≠ 0 := by
        simpa using rat_one_sub_X_pow_ne_zero (k := 1) le_rfl
      have h1X' : (1 + X : RatFunc ℚ) ≠ 0 := fun h0 ↦ by
        have hp := (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp
          (by simpa [algebraMap_X] using h0 :
            algebraMap ℚ[X] (RatFunc ℚ) (1 + Polynomial.X) = 0)
        simpa using congrArg (fun p : ℚ[X] ↦ p.coeff 0) hp
      have h1X2 : (1 - X ^ 2 : RatFunc ℚ) ≠ 0 := rat_one_sub_X_pow_ne_zero (k := 2) (by decide)
      rw [map_one, map_add, map_one, algebraMap_X, div_sub_div _ _ h1X2 h1X,
        div_eq_div_iff (mul_ne_zero h1X2 h1X) h1X']
      ring
    rw [hred]
    obtain ⟨r, hr⟩ := denom_div_dvd (1 : ℚ[X]) (1 + Polynomial.X)
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) hr
    rw [Polynomial.eval_mul, h0, zero_mul] at h1
    norm_num at h1
  have hev : evalAt 1 (2 / (1 - X ^ 2) - 1 / (1 - X) : RatFunc ℚ) = 1 / 2 := by
    rw [evalAt_one_sum_eq_sum_constTerm_expLaurentHom hsum hreg, Fin.sum_univ_two,
      ite_eq_left rfl, ite_eq_right (by decide), map_neg, LaurentSeries.constTerm_neg, hct2, hct1]
    norm_num
  exact ⟨hp1, hp2, hct2, hct1, hev⟩

/-- Two-factor witness over `ℚ` exercising `B_2 = 1/6`: the Elliott constant-term formula
computes `constTerm (expLaurentHom (1 / ((1 - X) * (1 - X^2)))) = 11/24`. -/
theorem constTerm_expLaurentHom_two_factor_rat :
    LaurentSeries.constTerm (expLaurentHom (1 / ((1 - X) * (1 - X ^ 2)) : RatFunc ℚ)) =
      11 / 24 := by
  let b : Fin 2 → ℤ := ![1, 2]
  have hb : ∀ j, b j ≠ 0 := fun j ↦ by fin_cases j <;> decide
  have hL : (1 / ((1 - X) * (1 - X ^ 2)) : RatFunc ℚ) =
      laurentPolyAlgHom ℚ 1 / ∏ j : Fin 2, (1 - X ^ b j) := by
    simp [b, Fin.prod_univ_two]
  rw [hL, constTerm_expLaurentHom_div_prod_one_sub _ hb, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : PowerSeries.coeff 0 (laurentPolyExpSeries (1 : LaurentPolynomial ℚ)) = 1 := by simp
  have hc1 : PowerSeries.coeff 1 (laurentPolyExpSeries (1 : LaurentPolynomial ℚ)) = 0 := by simp
  have hc2 : PowerSeries.coeff 2 (laurentPolyExpSeries (1 : LaurentPolynomial ℚ)) = 0 := by simp
  have hf_prod :
      PowerSeries.coeff 2 (∏ j : Fin 2, invOneSubExpFactor ℚ (b j)) = 11 / 24 := by
    rw [Fin.prod_univ_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    have ha0 : PowerSeries.coeff 0 (invOneSubExpFactor ℚ (b 0)) = -1 := by
      rw [coeff_invOneSubExpFactor (hb 0) 0]; norm_num [b]
    have ha1 : PowerSeries.coeff 1 (invOneSubExpFactor ℚ (b 0)) = 1 / 2 := by
      rw [coeff_invOneSubExpFactor (hb 0) 1]; norm_num [b]
    have ha2 : PowerSeries.coeff 2 (invOneSubExpFactor ℚ (b 0)) = -1 / 12 := by
      rw [coeff_invOneSubExpFactor (hb 0) 2]; norm_num [b, Nat.factorial]
    have hb0 : PowerSeries.coeff 0 (invOneSubExpFactor ℚ (b 1)) = -1 / 2 := by
      rw [coeff_invOneSubExpFactor (hb 1) 0]; norm_num [b]
    have hb1 : PowerSeries.coeff 1 (invOneSubExpFactor ℚ (b 1)) = 1 / 2 := by
      rw [coeff_invOneSubExpFactor (hb 1) 1]; norm_num [b]
    have hb2 : PowerSeries.coeff 2 (invOneSubExpFactor ℚ (b 1)) = -1 / 6 := by
      rw [coeff_invOneSubExpFactor (hb 1) 2]; norm_num [b, Nat.factorial]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, ha0, ha1, ha2, hb0, hb1, hb2]
    norm_num
  rw [hc0, hc1, hc2, Nat.sub_zero, hf_prod]
  ring

end Witnesses

end Papers.arxiv_2303_07149

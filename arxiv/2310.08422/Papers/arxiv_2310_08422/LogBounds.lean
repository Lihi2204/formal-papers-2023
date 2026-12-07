module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilizimbeye Edjeou, Bernadette Faye, "Pell
   and Pell-Lucas numbers as difference of two repdigits", arXiv:2310.08422,
   https://arxiv.org/abs/2310.08422v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08422/README.md.
-/

public import Papers.arxiv_2310_08422.ScaledInterval

import PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots
import TauCeti.NumberTheory.Height.NumberField

/-!
# Explicit Logarithm Enclosures and Continued-Fraction Bounds (`arXiv:2310.08422`)

This module provides the computational and analytic infrastructure used in the reduction and
elimination proofs of Section 3 and the unnumbered section "Proof of Theorem 2" of
`arXiv:2310.08422v1`:

* **Linear-time Pell and Pell-Lucas evaluation**: private evaluators compute
  `(P_k, P_{k+1})` and `(Q_k, Q_{k+1})` in `O(k)` integer additions so `decide` verifies all
  small indices `k ≤ 65` via `isRepdigitDiffMinLen`.
* **68-digit, 42-digit, and 28-digit enclosures**: explicit Loney–Lehmer identities give certified
  `10^68` enclosures for `√2`, `log 2`, `log 3`, `log 5`, `log 7`, `log 10`, and `log α`
  (`α = 1 + √2`), yielding concrete rational bounds (`log_two_bounds`, `log_three_bounds`,
  `log_ten_bounds`, `log_pellAlpha_bounds`), `τ₁ = log α / log 10` and `τ₂ = log 10 / log α`
  convergent bounds (`tau1_q70_approx`, `tau1_q42_approx`, `distInt_tau2_q46_le`), and certified
  BD1/BD2 gap certificates (`distInt_mu1Pell_q70_ge`, `distInt_mu1Pell_q42_ge`,
  `distInt_mu1PellLucas_q70_ge`, `distInt_mu1PellLucas_q42_ge`, `distInt_mu2Pell_q46_ge`,
  `distInt_mu2PellLucas_q46_ge`).
* **Analytic and height helpers**: irrationality of `α^k` and `α^k / √2`, derivative-free
  monotonicity bounds `one_add_log_le_mul_div` and `one_add_log_sq_le_mul_div`, and the
  rational quotient Weil height bound `absLogHeight₁_nat_div_le`.

## Main declarations

* `Papers.arxiv_2310_08422.isPellRepdigitDiff_iff_of_le_65`,
  `Papers.arxiv_2310_08422.isPellLucasRepdigitDiff_iff_of_le_65`: verified `k ≤ 65` checks.
* `Papers.arxiv_2310_08422.log_two_bounds`, `Papers.arxiv_2310_08422.log_three_bounds`,
  `Papers.arxiv_2310_08422.log_ten_bounds`, `Papers.arxiv_2310_08422.log_pellAlpha_bounds`:
  certified rational logarithm bounds.
* `Papers.arxiv_2310_08422.pConvTau1Big`, `Papers.arxiv_2310_08422.qConvTau1Big`,
  `Papers.arxiv_2310_08422.pConvTau1Small`, `Papers.arxiv_2310_08422.qConvTau1Small`,
  `Papers.arxiv_2310_08422.pConvTau2`, `Papers.arxiv_2310_08422.qConvTau2`,
  `Papers.arxiv_2310_08422.tau1_q70_approx`, `Papers.arxiv_2310_08422.tau1_q42_approx`,
  `Papers.arxiv_2310_08422.distInt_tau2_q46_le`,
  `Papers.arxiv_2310_08422.distInt_mu1Pell_q70_ge`,
  `Papers.arxiv_2310_08422.distInt_mu1Pell_q42_ge`,
  `Papers.arxiv_2310_08422.distInt_mu1PellLucas_q70_ge`,
  `Papers.arxiv_2310_08422.distInt_mu1PellLucas_q42_ge`,
  `Papers.arxiv_2310_08422.distInt_mu2Pell_q46_ge`,
  `Papers.arxiv_2310_08422.distInt_mu2PellLucas_q46_ge`: convergent approximations and gap
  certificates.
* `Papers.arxiv_2310_08422.pellAlpha_pow_eq_add_mul_sqrt_two`,
  `Papers.arxiv_2310_08422.pellAlpha_pow_irrat`,
  `Papers.arxiv_2310_08422.pellAlpha_pow_div_sqrt_two_irrat`,
  `Papers.arxiv_2310_08422.absLogHeight₁_nat_div_le`,
  `Papers.arxiv_2310_08422.one_add_log_le_mul_div`,
  `Papers.arxiv_2310_08422.one_add_log_sq_le_mul_div`: nonvanishing, height, and Matveev
  elimination helpers.

## Source correspondence

* Supports computational verifications (`k ≤ 65`), Matveev elimination (`k < 1.5 · 10^30`,
  `k < 3 · 10^16`), and Baker–Davenport reductions in Section 3 and the unnumbered section
  "Proof of Theorem 2" of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08422

/-! ### Linear-Time Evaluators for `Nat.pell` and `Nat.pellLucas` -/

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := pellPair n
    (p.2, 2 * p.2 + p.1)

private theorem pellPair_eq (k : ℕ) : pellPair k = (Nat.pell k, Nat.pell (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pellPair, ih]
    exact Prod.ext rfl (Nat.pell_add_two k).symm

private theorem pellPair_fst_eq_pell (k : ℕ) : (pellPair k).1 = Nat.pell k :=
  congrArg Prod.fst (pellPair_eq k)

private def pellLucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | n + 1 =>
    let p := pellLucasPair n
    (p.2, 2 * p.2 + p.1)

private theorem pellLucasPair_eq (k : ℕ) :
    pellLucasPair k = (Nat.pellLucas k, Nat.pellLucas (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pellLucasPair, ih]
    exact Prod.ext rfl (Nat.pellLucas_add_two k).symm

private theorem pellLucasPair_fst_eq_pellLucas (k : ℕ) : (pellLucasPair k).1 = Nat.pellLucas k :=
  congrArg Prod.fst (pellLucasPair_eq k)

/-! ### Irrationality of `α^k` and `α^k / √2`, Height Bounds, and Analytic Monotonicity -/

/-- Expansion `α^k = Q_k / 2 + P_k * √2` via Binet formulas (`α = 1 + √2`). -/
theorem pellAlpha_pow_eq_add_mul_sqrt_two (k : ℕ) :
    pellAlpha ^ k = (Nat.pellLucas k : ℝ) / 2 + (Nat.pell k : ℝ) * Real.sqrt 2 := by
  have hb1 := pell_eq_binet k
  have hb2 := pellLucas_eq_binet k
  rw [pellAlpha_sub_pellBeta] at hb1
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h1 : (Nat.pell k : ℝ) * (2 * Real.sqrt 2) = pellAlpha ^ k - pellBeta ^ k :=
    ((div_eq_iff (mul_ne_zero two_ne_zero hs)).mp hb1.symm).symm
  linarith

/-- For every `k ≥ 1`, `α^k ∉ ℚ`. -/
theorem pellAlpha_pow_irrat {k : ℕ} (hk : 1 ≤ k) (q : ℚ) :
    pellAlpha ^ k ≠ (q : ℝ) := by
  intro hq
  have hp : (0 : ℝ) < Nat.pell k := Nat.cast_pos.mpr (Nat.pell_pos hk)
  have hexp := pellAlpha_pow_eq_add_mul_sqrt_two k
  have hsqrt : Real.sqrt 2 = ((q - (Nat.pellLucas k : ℚ) / 2) / Nat.pell k : ℚ) := by
    push_cast
    rw [eq_div_iff hp.ne']
    linarith [hexp, hq]
  exact irrational_sqrt_two ⟨(q - (Nat.pellLucas k : ℚ) / 2) / Nat.pell k, hsqrt.symm⟩

/-- For every `k : ℕ`, `α^k / √2 ∉ ℚ`. -/
theorem pellAlpha_pow_div_sqrt_two_irrat (k : ℕ) (q : ℚ) :
    pellAlpha ^ k / Real.sqrt 2 ≠ (q : ℝ) := by
  intro hq
  have hQ : (0 : ℝ) < Nat.pellLucas k := Nat.cast_pos.mpr (Nat.pellLucas_pos k)
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hexp := pellAlpha_pow_eq_add_mul_sqrt_two k
  have hmul : pellAlpha ^ k * Real.sqrt 2 = 2 * (q : ℝ) := by
    have h1 : pellAlpha ^ k = (q : ℝ) * Real.sqrt 2 := (div_eq_iff hs).mp hq
    calc pellAlpha ^ k * Real.sqrt 2 = (q : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by rw [h1]; ring
      _ = 2 * (q : ℝ) := by rw [Real.mul_self_sqrt zero_le_two]; ring
  have hexp2 : pellAlpha ^ k * Real.sqrt 2 =
      2 * (Nat.pell k : ℝ) + ((Nat.pellLucas k : ℝ) / 2) * Real.sqrt 2 := by
    calc pellAlpha ^ k * Real.sqrt 2
        = ((Nat.pellLucas k : ℝ) / 2) * Real.sqrt 2 +
            (Nat.pell k : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by rw [hexp]; ring
      _ = 2 * (Nat.pell k : ℝ) + ((Nat.pellLucas k : ℝ) / 2) * Real.sqrt 2 := by
        rw [Real.mul_self_sqrt zero_le_two]; ring
  have hsqrt : Real.sqrt 2 = ((4 * q - 4 * (Nat.pell k : ℚ)) / Nat.pellLucas k : ℚ) := by
    push_cast
    rw [eq_div_iff hQ.ne']
    linarith [hmul, hexp2]
  exact irrational_sqrt_two ⟨(4 * q - 4 * (Nat.pell k : ℚ)) / Nat.pellLucas k, hsqrt.symm⟩

/-- Rational quotient logarithmic Weil height bound `h(a / b) ≤ log (max a b)` for natural
numbers `a` and `1 ≤ b`. -/
theorem absLogHeight₁_nat_div_le {a b : ℕ} (hb : 1 ≤ b) :
    NumberField.absLogHeight₁ ((a : ℝ) / (b : ℝ)) ≤ Real.log (max a b : ℕ) := by
  rcases Nat.eq_zero_or_pos a with rfl | _ha
  · rw [Nat.cast_zero, zero_div, NumberField.absLogHeight₁_zero]
    exact Real.log_nonneg (by exact_mod_cast le_trans hb (le_max_right 0 b))
  · let q : ℚ := (a : ℚ) / (b : ℚ)
    have hcast : ((a : ℝ) / (b : ℝ)) = (q : ℝ) := by simp [q]
    rw [hcast, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁,
      Rat.mulHeight₁_eq_max]
    have hpos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le q.pos (le_max_right _ _))
    refine Real.log_le_log hpos (Nat.cast_le.mpr ?_)
    have h_eq : (q.num : ℤ) * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by
      have hq0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (q.num : ℚ) / q.den = (a : ℚ) / b := q.num_div_den
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr q.pos.ne') hq0] at h1
      exact_mod_cast h1
    have hnat : q.num.natAbs * b = q.den * a := by
      have habs := congrArg Int.natAbs h_eq
      simpa [Int.natAbs_mul, Nat.mul_comm] using habs
    have hdvd_den : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left ⟨a, hnat⟩
    have hden_le : q.den ≤ b := Nat.le_of_dvd hb hdvd_den
    have hnum_le : q.num.natAbs ≤ a := by
      have hmul : q.num.natAbs * b ≤ a * b := by
        rw [hnat, Nat.mul_comm q.den a]
        exact Nat.mul_le_mul_left a hden_le
      exact Nat.le_of_mul_le_mul_right hmul hb
    exact max_le (hnum_le.trans (le_max_left a b)) (hden_le.trans (le_max_right a b))

/-- Derivative-free linear growth bound `1 + log x ≤ ((1 + log k0) / k0) * x` for `1 ≤ k0 ≤ x`. -/
theorem one_add_log_le_mul_div {k0 x : ℝ} (hk0 : 1 ≤ k0) (hx : k0 ≤ x) :
    1 + Real.log x ≤ ((1 + Real.log k0) / k0) * x := by
  have hk0_pos : 0 < k0 := zero_lt_one.trans_le hk0
  have hx_pos : 0 < x := hk0_pos.trans_le hx
  have hlog : Real.log (x / k0) ≤ x / k0 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx_pos hk0_pos)
  rw [Real.log_div hx_pos.ne' hk0_pos.ne'] at hlog
  have hlogk0 : 0 ≤ Real.log k0 := Real.log_nonneg hk0
  have hx_div : 1 ≤ x / k0 := (one_le_div hk0_pos).mpr hx
  have h1 : Real.log k0 ≤ Real.log k0 * (x / k0) :=
    le_mul_of_one_le_right hlogk0 hx_div
  have h2 : 1 + Real.log x ≤ Real.log k0 + x / k0 := by linarith
  have h3 : Real.log k0 + x / k0 ≤ ((1 + Real.log k0) / k0) * x := by
    calc Real.log k0 + x / k0
        ≤ Real.log k0 * (x / k0) + x / k0 := by linarith
      _ = ((1 + Real.log k0) / k0) * x := by field_simp [hk0_pos.ne']; ring
  exact h2.trans h3

/-- Derivative-free quadratic growth bound `(1 + log x)^2 ≤ ((1 + log k0)^2 / k0) * x` for
`e ≤ k0 ≤ x`. -/
theorem one_add_log_sq_le_mul_div {k0 x : ℝ} (hk0 : Real.exp 1 ≤ k0) (hx : k0 ≤ x) :
    (1 + Real.log x) ^ 2 ≤ ((1 + Real.log k0) ^ 2 / k0) * x := by
  have he : 1 ≤ Real.exp 1 := by simp
  have hk0_one : 1 ≤ k0 := he.trans hk0
  have hk0_pos : 0 < k0 := zero_lt_one.trans_le hk0_one
  have hx_pos : 0 < x := hk0_pos.trans_le hx
  have hsqrt_k0 : 0 < Real.sqrt k0 := Real.sqrt_pos.mpr hk0_pos
  have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_rt : Real.log (Real.sqrt x / Real.sqrt k0) ≤ Real.sqrt x / Real.sqrt k0 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hsqrt_x hsqrt_k0)
  rw [Real.log_div hsqrt_x.ne' hsqrt_k0.ne'] at hlog_rt
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx_pos.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
  have hlog_k0 : Real.log k0 = 2 * Real.log (Real.sqrt k0) := by
    calc Real.log k0 = Real.log (Real.sqrt k0 ^ 2) := by rw [Real.sq_sqrt hk0_pos.le]
      _ = 2 * Real.log (Real.sqrt k0) := by rw [Real.log_pow]; ring
  have h1_le_logk0 : 1 ≤ Real.log k0 := by
    have h := Real.log_le_log (Real.exp_pos 1) hk0
    rwa [Real.log_exp] at h
  have h_half_le : 1 / 2 ≤ Real.log (Real.sqrt k0) := by linarith
  have hsqrt_div : 1 ≤ Real.sqrt x / Real.sqrt k0 :=
    (one_le_div hsqrt_k0).mpr (Real.sqrt_le_sqrt hx)
  have hhalf_step : 1 / 2 + Real.log (Real.sqrt x) ≤
      (1 / 2 + Real.log (Real.sqrt k0)) * (Real.sqrt x / Real.sqrt k0) := by
    have ha : 1 / 2 + Real.log (Real.sqrt x) ≤
        Real.log (Real.sqrt k0) + Real.sqrt x / Real.sqrt k0 - 1 / 2 := by linarith
    have hb : Real.log (Real.sqrt k0) - 1 / 2 ≤
        (Real.log (Real.sqrt k0) - 1 / 2) * (Real.sqrt x / Real.sqrt k0) :=
      le_mul_of_one_le_right (by linarith) hsqrt_div
    linarith
  have hlin : 1 + Real.log x ≤ ((1 + Real.log k0) / Real.sqrt k0) * Real.sqrt x := by
    calc 1 + Real.log x
        = 2 * (1 / 2 + Real.log (Real.sqrt x)) := by rw [hlog_x]; ring
      _ ≤ 2 * ((1 / 2 + Real.log (Real.sqrt k0)) * (Real.sqrt x / Real.sqrt k0)) := by linarith
      _ = ((1 + Real.log k0) / Real.sqrt k0) * Real.sqrt x := by rw [hlog_k0]; ring
  have h_nn : 0 ≤ 1 + Real.log x := by
    have : 1 ≤ x := hk0_one.trans hx
    linarith [Real.log_nonneg this]
  calc (1 + Real.log x) ^ 2
      ≤ (((1 + Real.log k0) / Real.sqrt k0) * Real.sqrt x) ^ 2 :=
        pow_le_pow_left₀ h_nn hlin 2
    _ = ((1 + Real.log k0) ^ 2 / (Real.sqrt k0) ^ 2) * (Real.sqrt x) ^ 2 := by ring
    _ = ((1 + Real.log k0) ^ 2 / k0) * x := by
        rw [Real.sq_sqrt hk0_pos.le, Real.sq_sqrt hx_pos.le]

/-! ### 68-Digit Enclosures of `√2`, `log 2`, `log 3`, `log 5`, `log 7`, `log 10`, and `log α` -/

private def iv68Sqrt2 : ScaledInterval :=
  ⟨141421356237309504880168872420969807856967187537694807317667973799073,
   141421356237309504880168872420969807856967187537694807317667973799074⟩

private theorem mem_iv68Sqrt2 : iv68Sqrt2.mem scaleHi (Real.sqrt 2) := by
  have hlo : ((iv68Sqrt2.lo : ℝ) / scaleHi) ^ 2 ≤ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    norm_num [iv68Sqrt2]
  have hhi : 2 ≤ ((iv68Sqrt2.hi : ℝ) / scaleHi) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    norm_num [iv68Sqrt2]
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt' (by norm_num [iv68Sqrt2])]
    exact hlo
  · rw [Real.sqrt_le_left (by norm_num [iv68Sqrt2])]
    exact hhi

private def ivAtanh2Inv (S : ℕ) (invx n : ℕ) : ScaledInterval :=
  ivAtanh2 S (ivDivNat (ScaledInterval.ofInt S 1) invx) n

private theorem mem_atanh2Inv {S : ℕ} (hS : 0 < S) {invx n : ℕ} (hinv : 2 ≤ invx)
    (hx0 : 0 ≤ (ivDivNat (ScaledInterval.ofInt S 1) invx).lo)
    (hx1 : (ivDivNat (ScaledInterval.ofInt S 1) invx).hi < S) :
    (ivAtanh2Inv S invx n).mem S (Real.log (((invx : ℝ) + 1) / ((invx : ℝ) - 1))) := by
  have hinv_pos : (0 : ℝ) < invx := by positivity
  have hinv_sub : (0 : ℝ) < (invx : ℝ) - 1 := by
    have : (2 : ℝ) ≤ invx := by exact_mod_cast hinv
    linarith
  have hfrac : (1 + ((invx : ℝ))⁻¹) / (1 - ((invx : ℝ))⁻¹) =
      ((invx : ℝ) + 1) / ((invx : ℝ) - 1) := by
    field_simp [hinv_pos.ne', hinv_sub.ne']
  rw [← hfrac]
  have hinv_enc : (ivDivNat (ScaledInterval.ofInt S 1) invx).mem S ((invx : ℝ)⁻¹) := by
    have h1 := mem_ivDivNat hS (k := invx) (by omega)
      (by simpa using ScaledInterval.mem_ofInt hS 1)
    rwa [one_div] at h1
  exact mem_ivAtanh2 hS hx0 hx1 hinv_enc n

private theorem log_16_div_15_eq :
    Real.log (16 / 15 : ℝ) = Real.log (((31 : ℕ) + 1 : ℝ) / ((31 : ℕ) - 1 : ℝ)) := by
  norm_num

private theorem log_25_div_24_eq :
    Real.log (25 / 24 : ℝ) = Real.log (((49 : ℕ) + 1 : ℝ) / ((49 : ℕ) - 1 : ℝ)) := by
  norm_num

private theorem log_81_div_80_eq :
    Real.log (81 / 80 : ℝ) = Real.log (((161 : ℕ) + 1 : ℝ) / ((161 : ℕ) - 1 : ℝ)) := by
  norm_num

private theorem log_49_div_48_eq :
    Real.log (49 / 48 : ℝ) = Real.log (((97 : ℕ) + 1 : ℝ) / ((97 : ℕ) - 1 : ℝ)) := by
  norm_num

private def iv68U1 : ScaledInterval := ivAtanh2Inv scaleHi 31 23
private def iv68U2 : ScaledInterval := ivAtanh2Inv scaleHi 49 21
private def iv68U3 : ScaledInterval := ivAtanh2Inv scaleHi 161 16
private def iv68U4 : ScaledInterval := ivAtanh2Inv scaleHi 97 18

private def iv68Log2Comp : ScaledInterval :=
  ((ivSmulNat 7 iv68U1).add (ivSmulNat 5 iv68U2)).add (ivSmulNat 3 iv68U3)

private def iv68Log3Comp : ScaledInterval :=
  ((ivSmulNat 11 iv68U1).add (ivSmulNat 8 iv68U2)).add (ivSmulNat 5 iv68U3)

private def iv68Log5Comp : ScaledInterval :=
  ((ivSmulNat 16 iv68U1).add (ivSmulNat 12 iv68U2)).add (ivSmulNat 7 iv68U3)

private def iv68Log7Comp : ScaledInterval :=
  ivDivNat ((iv68U4.add (ivSmulNat 4 iv68Log2Comp)).add iv68Log3Comp) 2

private def iv68Log10Comp : ScaledInterval := iv68Log2Comp.add iv68Log5Comp

private def iv68LogAlphaComp : ScaledInterval :=
  let u := ivDivNat ((ScaledInterval.ofInt scaleHi 3281).sub (ivSmulNat 2320 iv68Sqrt2)) 6561
  let nl := ivNegLogOneSub scaleHi u 13
  let five :=
    (((ivSmulNat 8 iv68Log3Comp).sub (ivSmulNat 4 iv68Log2Comp)).sub iv68Log5Comp).sub nl
  ivDivNat five 5

private def iv68Log2 : ScaledInterval :=
  ⟨69314718055994530941723212145817656807550013436025525412068000949042,
   69314718055994530941723212145817656807550013436025525412068000949715⟩

private def iv68Log3 : ScaledInterval :=
  ⟨109861228866810969139524523692252570464749055782274945173469433363276,
   109861228866810969139524523692252570464749055782274945173469433364350⟩

private def iv68Log5 : ScaledInterval :=
  ⟨160943791243410037460075933322618763952560135426851772191264789146726,
   160943791243410037460075933322618763952560135426851772191264789148295⟩

private def iv68Log7 : ScaledInterval :=
  ⟨194591014905531330510535274344317972963708472958186118845939014992919,
   194591014905531330510535274344317972963708472958186118845939014994822⟩

private def iv68Log10 : ScaledInterval :=
  ⟨230258509299404568401799145468436420760110148862877297603332790095768,
   230258509299404568401799145468436420760110148862877297603332790098010⟩

private def iv68LogAlpha : ScaledInterval :=
  ⟨88137358701954302523260932497979230902816032826163541075329560864102,
   88137358701954302523260932497979230902816032826163541075329560866677⟩

private theorem iv68Log_eq_comp :
    iv68Log2 = iv68Log2Comp ∧ iv68Log3 = iv68Log3Comp ∧ iv68Log5 = iv68Log5Comp ∧
      iv68Log7 = iv68Log7Comp ∧ iv68Log10 = iv68Log10Comp ∧
      iv68LogAlpha = iv68LogAlphaComp := by
  decide

private theorem mem_iv68Log2_log3_log5 :
    iv68Log2.mem scaleHi (Real.log 2) ∧
      iv68Log3.mem scaleHi (Real.log 3) ∧
      iv68Log5.mem scaleHi (Real.log 5) := by
  have h1 : iv68U1.mem scaleHi (Real.log (16 / 15 : ℝ)) := by
    rw [log_16_div_15_eq]
    exact mem_atanh2Inv (by positivity) (by decide : 2 ≤ 31) (by decide) (by decide)
  have h2 : iv68U2.mem scaleHi (Real.log (25 / 24 : ℝ)) := by
    rw [log_25_div_24_eq]
    exact mem_atanh2Inv (by positivity) (by decide : 2 ≤ 49) (by decide) (by decide)
  have h3 : iv68U3.mem scaleHi (Real.log (81 / 80 : ℝ)) := by
    rw [log_81_div_80_eq]
    exact mem_atanh2Inv (by positivity) (by decide : 2 ≤ 161) (by decide) (by decide)
  have id2 : Real.log (2 : ℝ) =
      7 * Real.log (16 / 15 : ℝ) + 5 * Real.log (25 / 24 : ℝ) + 3 * Real.log (81 / 80 : ℝ) := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num),
      ← Real.log_rpow (by norm_num), ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1; norm_num
  have id3 : Real.log (3 : ℝ) =
      11 * Real.log (16 / 15 : ℝ) + 8 * Real.log (25 / 24 : ℝ) + 5 * Real.log (81 / 80 : ℝ) := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num),
      ← Real.log_rpow (by norm_num), ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1; norm_num
  have id5 : Real.log (5 : ℝ) =
      16 * Real.log (16 / 15 : ℝ) + 12 * Real.log (25 / 24 : ℝ) + 7 * Real.log (81 / 80 : ℝ) := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num),
      ← Real.log_rpow (by norm_num), ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1; norm_num
  rcases iv68Log_eq_comp with ⟨heq2, heq3, heq5, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [heq2, id2]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (mem_ivSmulNat 7 h1) (mem_ivSmulNat 5 h2)) (mem_ivSmulNat 3 h3)
  · rw [heq3, id3]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (mem_ivSmulNat 11 h1) (mem_ivSmulNat 8 h2)) (mem_ivSmulNat 5 h3)
  · rw [heq5, id5]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (mem_ivSmulNat 16 h1) (mem_ivSmulNat 12 h2)) (mem_ivSmulNat 7 h3)

private theorem mem_iv68Log7 : iv68Log7.mem scaleHi (Real.log 7) := by
  have h4 : iv68U4.mem scaleHi (Real.log (49 / 48 : ℝ)) := by
    rw [log_49_div_48_eq]
    exact mem_atanh2Inv (by positivity) (by decide : 2 ≤ 97) (by decide) (by decide)
  obtain ⟨hl2, hl3, _⟩ := mem_iv68Log2_log3_log5
  rcases iv68Log_eq_comp with ⟨heq2, heq3, _, heq7, _⟩
  rw [heq2] at hl2
  rw [heq3] at hl3
  have id7 : Real.log (7 : ℝ) = (Real.log (49 / 48 : ℝ) + 4 * Real.log 2 + Real.log 3) / 2 := by
    have h2 : 2 * Real.log (7 : ℝ) = Real.log (49 / 48 : ℝ) + 4 * Real.log 2 + Real.log 3 := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num),
        ← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; norm_num
    linarith
  rw [heq7, id7]
  exact mem_ivDivNat (by positivity) (by decide)
    (ScaledInterval.mem_add (ScaledInterval.mem_add h4 (mem_ivSmulNat 4 hl2)) hl3)

private theorem mem_iv68Log10 : iv68Log10.mem scaleHi (Real.log 10) := by
  obtain ⟨hl2, _, hl5⟩ := mem_iv68Log2_log3_log5
  rcases iv68Log_eq_comp with ⟨heq2, _, heq5, _, heq10, _⟩
  rw [heq2] at hl2
  rw [heq5] at hl5
  have id10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [heq10, id10]
  exact ScaledInterval.mem_add hl2 hl5

private theorem mem_iv68LogAlpha : iv68LogAlpha.mem scaleHi (Real.log pellAlpha) := by
  obtain ⟨hl2, hl3, hl5⟩ := mem_iv68Log2_log3_log5
  rcases iv68Log_eq_comp with ⟨heq2, heq3, heq5, _, _, heqα⟩
  rw [heq2] at hl2
  rw [heq3] at hl3
  rw [heq5] at hl5
  set uVal : ℝ := (3281 - 2320 * Real.sqrt 2) / 6561
  have hu_iv : (ivDivNat ((ScaledInterval.ofInt scaleHi 3281).sub
      (ivSmulNat 2320 iv68Sqrt2)) 6561).mem scaleHi uVal := by
    refine mem_ivDivNat (by positivity) (by decide) ?_
    exact ScaledInterval.mem_sub (by simpa using ScaledInterval.mem_ofInt (by positivity) 3281)
      (mem_ivSmulNat 2320 mem_iv68Sqrt2)
  have h1mu : 1 - uVal = 80 * pellAlpha ^ 5 / 6561 := by
    have hα5 : pellAlpha ^ 5 = 41 + 29 * Real.sqrt 2 := by
      have h5 : Nat.pell 5 = 29 := by decide
      have hQ5 : Nat.pellLucas 5 = 82 := by decide
      rw [pellAlpha_pow_eq_add_mul_sqrt_two 5, h5, hQ5]; norm_num
    rw [hα5]; dsimp [uVal]; ring
  have hid : Real.log pellAlpha =
      (8 * Real.log 3 - 4 * Real.log 2 - Real.log 5 - (-Real.log (1 - uVal))) / 5 := by
    have hpos5 : 0 < pellAlpha ^ 5 := pow_pos pellAlpha_pos 5
    have hlog1 : Real.log (1 - uVal) = Real.log 5 + 4 * Real.log 2 + 5 * Real.log pellAlpha -
        8 * Real.log 3 := by
      rw [h1mu, Real.log_div (mul_pos (by norm_num) hpos5).ne' (by norm_num),
        Real.log_mul (by norm_num) hpos5.ne',
        Real.log_pow,
        show (80 : ℝ) = 5 * 2 ^ 4 by norm_num, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, show (6561 : ℝ) = 3 ^ 8 by norm_num, Real.log_pow]
      ring
    linarith
  have hu_bounds :
      let iu := ivDivNat ((ScaledInterval.ofInt scaleHi 3281).sub
        (ivSmulNat 2320 iv68Sqrt2)) 6561
      0 ≤ iu.lo ∧ iu.hi < scaleHi := by
    decide
  rw [heqα, hid]
  exact mem_ivDivNat (by positivity) (by decide)
    (ScaledInterval.mem_sub
      (ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (mem_ivSmulNat 8 hl3) (mem_ivSmulNat 4 hl2)) hl5)
      (mem_ivNegLogOneSub (by positivity) hu_bounds.1 hu_bounds.2 hu_iv 13))

/-! ### 42-Digit and 28-Digit Enclosures and Rational Logarithm Bounds -/

private def iv42Log2 : ScaledInterval := ivDownscale scaleDiff iv68Log2
private def iv42Log3 : ScaledInterval := ivDownscale scaleDiff iv68Log3
private def iv42Log5 : ScaledInterval := ivDownscale scaleDiff iv68Log5
private def iv42Log7 : ScaledInterval := ivDownscale scaleDiff iv68Log7
private def iv42Log10 : ScaledInterval := ivDownscale scaleDiff iv68Log10
private def iv42LogAlpha : ScaledInterval := ivDownscale scaleDiff iv68LogAlpha

private theorem mem_iv42_consts :
    iv42Log2.mem scaleS (Real.log 2) ∧
      iv42Log3.mem scaleS (Real.log 3) ∧
      iv42Log5.mem scaleS (Real.log 5) ∧
      iv42Log7.mem scaleS (Real.log 7) ∧
      iv42Log10.mem scaleS (Real.log 10) ∧
      iv42LogAlpha.mem scaleS (Real.log pellAlpha) := by
  have hS : scaleS * scaleDiff = scaleHi := by norm_num
  obtain ⟨hl2, hl3, hl5⟩ := mem_iv68Log2_log3_log5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ hl2)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ hl3)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ hl5)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ mem_iv68Log7)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ mem_iv68Log10)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ mem_iv68LogAlpha)

private def iv28Log2 : ScaledInterval := ivDownscale scaleDiff28 iv68Log2
private def iv28Log3 : ScaledInterval := ivDownscale scaleDiff28 iv68Log3
private def iv28Log5 : ScaledInterval := ivDownscale scaleDiff28 iv68Log5
private def iv28Log7 : ScaledInterval := ivDownscale scaleDiff28 iv68Log7
private def iv28Log10 : ScaledInterval := ivDownscale scaleDiff28 iv68Log10
private def iv28LogAlpha : ScaledInterval := ivDownscale scaleDiff28 iv68LogAlpha

private theorem mem_iv28_consts :
    iv28Log2.mem scaleBD2 (Real.log 2) ∧
      iv28Log3.mem scaleBD2 (Real.log 3) ∧
      iv28Log5.mem scaleBD2 (Real.log 5) ∧
      iv28Log7.mem scaleBD2 (Real.log 7) ∧
      iv28Log10.mem scaleBD2 (Real.log 10) ∧
      iv28LogAlpha.mem scaleBD2 (Real.log pellAlpha) := by
  have hS : scaleBD2 * scaleDiff28 = scaleHi := by norm_num
  obtain ⟨hl2, hl3, hl5⟩ := mem_iv68Log2_log3_log5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ hl2)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ hl3)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ hl5)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ mem_iv68Log7)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ mem_iv68Log10)
  · exact mem_ivDownscale (by positivity) (by positivity) (hS ▸ mem_iv68LogAlpha)

private theorem rational_bounds_of_scaled {x : ℝ} {iv : ScaledInterval}
    (hx : iv.mem scaleS x) {loNum loDen hiNum hiDen : ℕ}
    (hloDen : 0 < loDen) (hhiDen : 0 < hiDen)
    (hlo : (loNum : ℤ) * scaleS ≤ (loDen : ℤ) * iv.lo)
    (hhi : (hiDen : ℤ) * iv.hi ≤ (hiNum : ℤ) * scaleS) :
    (loNum : ℝ) / loDen ≤ x ∧ x ≤ (hiNum : ℝ) / hiDen := by
  have hSR : (0 : ℝ) < scaleS := by positivity
  have hloR : ((loNum : ℝ) / loDen) * scaleS ≤ iv.lo := by
    have h1 : (loNum : ℝ) * scaleS ≤ (loDen : ℝ) * iv.lo := by
      have h1Z : (((loNum : ℤ) * scaleS : ℤ) : ℝ) ≤ (((loDen : ℤ) * iv.lo : ℤ) : ℝ) :=
        Int.cast_le.mpr hlo
      push_cast at h1Z
      exact h1Z
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hloDen)]
    linarith
  have hhiR : (iv.hi : ℝ) ≤ ((hiNum : ℝ) / hiDen) * scaleS := by
    have h2 : (hiDen : ℝ) * iv.hi ≤ (hiNum : ℝ) * scaleS := by
      have h2Z : (((hiDen : ℤ) * iv.hi : ℤ) : ℝ) ≤ (((hiNum : ℤ) * scaleS : ℤ) : ℝ) :=
        Int.cast_le.mpr hhi
      push_cast at h2Z
      exact h2Z
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hhiDen)]
    linarith
  refine ⟨?_, ?_⟩
  · calc (loNum : ℝ) / loDen = (((loNum : ℝ) / loDen) * scaleS) / scaleS := by
          field_simp [hSR.ne']
      _ ≤ (iv.lo : ℝ) / scaleS := div_le_div_of_nonneg_right hloR hSR.le
      _ ≤ x := hx.1
  · calc x ≤ (iv.hi : ℝ) / scaleS := hx.2
      _ ≤ (((hiNum : ℝ) / hiDen) * scaleS) / scaleS := div_le_div_of_nonneg_right hhiR hSR.le
      _ = (hiNum : ℝ) / hiDen := by field_simp [hSR.ne']

/-- Rational bounds `0.693 ≤ Real.log 2 ≤ 0.6932`. -/
theorem log_two_bounds : (693 / 1000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6932 / 10000 :=
  rational_bounds_of_scaled mem_iv42_consts.1 (by norm_num) (by norm_num)
    (by decide) (by decide)

/-- Rational bounds `1.0986 ≤ Real.log 3 ≤ 1.0987`. -/
theorem log_three_bounds : (10986 / 10000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 10987 / 10000 :=
  rational_bounds_of_scaled mem_iv42_consts.2.1 (by norm_num) (by norm_num)
    (by decide) (by decide)

/-- Rational bounds `2.3025 ≤ Real.log 10 ≤ 2.3026`. -/
theorem log_ten_bounds : (23025 / 10000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 23026 / 10000 :=
  rational_bounds_of_scaled mem_iv42_consts.2.2.2.2.1 (by norm_num) (by norm_num)
    (by decide) (by decide)

/-- Rational bounds `0.8813 ≤ Real.log pellAlpha ≤ 0.8814`. -/
theorem log_pellAlpha_bounds :
    (8813 / 10000 : ℝ) ≤ Real.log pellAlpha ∧ Real.log pellAlpha ≤ 8814 / 10000 :=
  rational_bounds_of_scaled mem_iv42_consts.2.2.2.2.2 (by norm_num) (by norm_num)
    (by decide) (by decide)

/-! ### Explicit Convergents and Distance Bounds for `τ₁` and `τ₂` -/

/-- `70`-th continued-fraction convergent numerator of `τ₁ = log α / log 10`. -/
@[expose] def pConvTau1Big : ℕ := 55427428345597681707941677863061

/-- `70`-th continued-fraction convergent denominator of `τ₁ = log α / log 10`. -/
@[expose] def qConvTau1Big : ℕ := 144803942540586860757348134097483

/-- `42`-nd continued-fraction convergent numerator of `τ₁ = log α / log 10`. -/
@[expose] def pConvTau1Small : ℕ := 42346959850673334

/-- `42`-nd continued-fraction convergent denominator of `τ₁ = log α / log 10`. -/
@[expose] def qConvTau1Small : ℕ := 110631269102934563

/-- `46`-th continued-fraction convergent numerator of `τ₂ = log 10 / log α`. -/
@[expose] def pConvTau2 : ℕ := 533699366905378825513

/-- `46`-th continued-fraction convergent denominator of `τ₂ = log 10 / log α`. -/
@[expose] def qConvTau2 : ℕ := 204287140931590021120

private theorem abs_sub_convergent_bound_of_enc {S : ℕ} (hS : 0 < S) {τ : ℝ}
    {iv : ScaledInterval} (hτ : iv.mem S τ) (p q : ℕ) {num den : ℕ} (hden : 0 < den)
    (h1 : (den : ℤ) * |(q : ℤ) * iv.lo - (p : ℤ) * (S : ℤ)| ≤ (num : ℤ) * (S : ℤ))
    (h2 : (den : ℤ) * |(q : ℤ) * iv.hi - (p : ℤ) * (S : ℤ)| ≤ (num : ℤ) * (S : ℤ)) :
    |τ * q - p| ≤ (num : ℝ) / den := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hlo : -((num : ℝ) / den) ≤ τ * q - p := by
    have h1R : -((num : ℝ) / den * S) ≤ ((q : ℤ) * iv.lo : ℝ) - (p : ℤ) * (S : ℝ) := by
      have hmul :
          ((den : ℝ) * (((p : ℤ) * (S : ℤ) : ℝ) - ((q : ℤ) * iv.lo : ℝ))) ≤ (num : ℝ) * S := by
        have h1' : (den : ℤ) * ((p : ℤ) * (S : ℤ) - (q : ℤ) * iv.lo) ≤ (num : ℤ) * (S : ℤ) := by
          have := neg_le_abs ((q : ℤ) * iv.lo - (p : ℤ) * (S : ℤ))
          nlinarith [h1, (by positivity : (0 : ℤ) ≤ den)]
        exact_mod_cast h1'
      have hdiv : ((p : ℤ) * (S : ℤ) : ℝ) - ((q : ℤ) * iv.lo : ℝ) ≤ (num : ℝ) * S / den :=
        (le_div_iff₀ hdenR).mpr (by linarith)
      push_cast at hdiv ⊢
      linarith [show (num : ℝ) * S / den = (num : ℝ) / den * S by ring]
    have hq_lo : ((q : ℤ) * iv.lo : ℝ) / S ≤ τ * q := by
      have : ((q : ℤ) * iv.lo : ℝ) / S = ((iv.lo : ℝ) / S) * q := by push_cast; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hτ.1 (Nat.cast_nonneg q)
    have h1'' : -((num : ℝ) / den) ≤ ((q : ℤ) * iv.lo : ℝ) / S - p := by
      rw [div_sub' hSR.ne']
      refine (le_div_iff₀ hSR).mpr ?_
      have heq : -((num : ℝ) / den) * S = -((num : ℝ) / den * S) := by ring
      rw [heq]
      push_cast at h1R ⊢
      linarith
    linarith
  have hhi : τ * q - p ≤ (num : ℝ) / den := by
    have h2R : ((q : ℤ) * iv.hi : ℝ) - (p : ℤ) * (S : ℝ) ≤ (num : ℝ) / den * S := by
      have hmul : (den : ℝ) * (((q : ℤ) * iv.hi : ℝ) - (p : ℤ) * (S : ℝ)) ≤ (num : ℝ) * S := by
        have h2' : (den : ℤ) * ((q : ℤ) * iv.hi - (p : ℤ) * (S : ℤ)) ≤ (num : ℤ) * (S : ℤ) := by
          have := le_abs_self ((q : ℤ) * iv.hi - (p : ℤ) * (S : ℤ))
          nlinarith [h2, (by positivity : (0 : ℤ) ≤ den)]
        have h2R' : (((den : ℤ) * ((q : ℤ) * iv.hi - (p : ℤ) * (S : ℤ)) : ℤ) : ℝ) ≤
            (((num : ℤ) * (S : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h2'
        push_cast at h2R' ⊢
        exact h2R'
      calc ((q : ℤ) * iv.hi : ℝ) - (p : ℤ) * (S : ℝ) ≤ (num : ℝ) * S / den :=
          (le_div_iff₀ hdenR).mpr (by linarith)
        _ = (num : ℝ) / den * S := by ring
    have hq_hi : τ * q ≤ ((q : ℤ) * iv.hi : ℝ) / S := by
      have : ((q : ℤ) * iv.hi : ℝ) / S = ((iv.hi : ℝ) / S) * q := by push_cast; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hτ.2 (Nat.cast_nonneg q)
    have h2'' : ((q : ℤ) * iv.hi : ℝ) / S - p ≤ (num : ℝ) / den := by
      rw [div_sub' hSR.ne']
      refine (div_le_iff₀ hSR).mpr ?_
      push_cast at h2R ⊢
      linarith
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

private def iv68Tau1 : ScaledInterval := (iv68LogAlpha.div? scaleHi iv68Log10).getD ⟨0, 0⟩

private theorem iv68Tau1_eq : iv68LogAlpha.div? scaleHi iv68Log10 = some iv68Tau1 := by
  decide

private def iv42Tau1 : ScaledInterval := (iv42LogAlpha.div? scaleS iv42Log10).getD ⟨0, 0⟩

private theorem iv42Tau1_eq : iv42LogAlpha.div? scaleS iv42Log10 = some iv42Tau1 := by
  decide

private def iv42Tau2 : ScaledInterval := (iv42Log10.div? scaleS iv42LogAlpha).getD ⟨0, 0⟩

private theorem iv42Tau2_eq : iv42Log10.div? scaleS iv42LogAlpha = some iv42Tau2 := by
  decide

/-- `|τ₁ * q₇₀ - p₇₀| ≤ 27 / 10^34`, `‖τ₁ * q₇₀‖_ℤ ≤ 27 / 10^34`, and `gcd(p₇₀, q₇₀) = 1`. -/
theorem tau1_q70_approx :
    |Real.log pellAlpha / Real.log 10 * qConvTau1Big - pConvTau1Big| ≤ 27 / (10 : ℝ) ^ 34 ∧
      distInt (Real.log pellAlpha / Real.log 10 * qConvTau1Big) ≤ 27 / (10 : ℝ) ^ 34 ∧
      Nat.Coprime pConvTau1Big qConvTau1Big := by
  have hτ1 : iv68Tau1.mem scaleHi (Real.log pellAlpha / Real.log 10) :=
    ScaledInterval.mem_div? (by positivity) iv68Tau1_eq mem_iv68LogAlpha mem_iv68Log10
  have hchk :
      ((10 ^ 34 : ℕ) : ℤ) * |(qConvTau1Big : ℤ) * iv68Tau1.lo - (pConvTau1Big : ℤ) * scaleHi| ≤
        (27 : ℤ) * scaleHi ∧
      ((10 ^ 34 : ℕ) : ℤ) * |(qConvTau1Big : ℤ) * iv68Tau1.hi - (pConvTau1Big : ℤ) * scaleHi| ≤
        (27 : ℤ) * scaleHi ∧
      Nat.Coprime pConvTau1Big qConvTau1Big := by
    decide
  have habs := abs_sub_convergent_bound_of_enc (by positivity) hτ1
    pConvTau1Big qConvTau1Big (by positivity : 0 < 10 ^ 34) hchk.1 hchk.2.1
  have habs' : |Real.log pellAlpha / Real.log 10 * qConvTau1Big - pConvTau1Big| ≤
      27 / (10 : ℝ) ^ 34 := by
    convert habs using 2
    norm_num
  have hdist : distInt (Real.log pellAlpha / Real.log 10 * qConvTau1Big) ≤
      27 / (10 : ℝ) ^ 34 :=
    (distInt_le_abs_sub_int _ pConvTau1Big).trans habs'
  exact ⟨habs', hdist, hchk.2.2⟩

/-- `|τ₁ * q₄₂ - p₄₂| ≤ 45 / 10^20`, `‖τ₁ * q₄₂‖_ℤ ≤ 45 / 10^20`, and `gcd(p₄₂, q₄₂) = 1`. -/
theorem tau1_q42_approx :
    |Real.log pellAlpha / Real.log 10 * qConvTau1Small - pConvTau1Small| ≤ 45 / (10 : ℝ) ^ 20 ∧
      distInt (Real.log pellAlpha / Real.log 10 * qConvTau1Small) ≤ 45 / (10 : ℝ) ^ 20 ∧
      Nat.Coprime pConvTau1Small qConvTau1Small := by
  have hτ1 : iv42Tau1.mem scaleS (Real.log pellAlpha / Real.log 10) :=
    ScaledInterval.mem_div? (by positivity) iv42Tau1_eq
      mem_iv42_consts.2.2.2.2.2 mem_iv42_consts.2.2.2.2.1
  have hchk :
      ((10 ^ 20 : ℕ) : ℤ) * |(qConvTau1Small : ℤ) * iv42Tau1.lo - (pConvTau1Small : ℤ) * scaleS| ≤
        (45 : ℤ) * scaleS ∧
      ((10 ^ 20 : ℕ) : ℤ) * |(qConvTau1Small : ℤ) * iv42Tau1.hi - (pConvTau1Small : ℤ) * scaleS| ≤
        (45 : ℤ) * scaleS ∧
      Nat.Coprime pConvTau1Small qConvTau1Small := by
    decide
  have habs := abs_sub_convergent_bound_of_enc (by positivity) hτ1
    pConvTau1Small qConvTau1Small (by positivity : 0 < 10 ^ 20) hchk.1 hchk.2.1
  have habs' : |Real.log pellAlpha / Real.log 10 * qConvTau1Small - pConvTau1Small| ≤
      45 / (10 : ℝ) ^ 20 := by
    convert habs using 2
    norm_num
  have hdist : distInt (Real.log pellAlpha / Real.log 10 * qConvTau1Small) ≤
      45 / (10 : ℝ) ^ 20 :=
    (distInt_le_abs_sub_int _ pConvTau1Small).trans habs'
  exact ⟨habs', hdist, hchk.2.2⟩

/-- `‖τ₂ * q₄₆‖_ℤ ≤ 7 / 10^22` for `τ₂ = log 10 / log α`. -/
theorem distInt_tau2_q46_le :
    distInt (Real.log 10 / Real.log pellAlpha * qConvTau2) ≤ 7 / (10 : ℝ) ^ 22 := by
  have hτ2 : iv42Tau2.mem scaleS (Real.log 10 / Real.log pellAlpha) :=
    ScaledInterval.mem_div? (by positivity) iv42Tau2_eq
      mem_iv42_consts.2.2.2.2.1 mem_iv42_consts.2.2.2.2.2
  have hchk :
      ((10 ^ 22 : ℕ) : ℤ) * |(qConvTau2 : ℤ) * iv42Tau2.lo - (pConvTau2 : ℤ) * scaleS| ≤
        (7 : ℤ) * scaleS ∧
      ((10 ^ 22 : ℕ) : ℤ) * |(qConvTau2 : ℤ) * iv42Tau2.hi - (pConvTau2 : ℤ) * scaleS| ≤
        (7 : ℤ) * scaleS := by
    decide
  have habs := abs_sub_convergent_bound_of_enc (by positivity) hτ2
    pConvTau2 qConvTau2 (by positivity : 0 < 10 ^ 22) hchk.1 hchk.2
  have habs' : |Real.log 10 / Real.log pellAlpha * qConvTau2 - pConvTau2| ≤
      7 / (10 : ℝ) ^ 22 := by
    convert habs using 2
    norm_num
  exact (distInt_le_abs_sub_int _ pConvTau2).trans habs'

/-! ### Certified Nonhomogeneous Gap Lemmas for BD1 and BD2 -/

/-- Integer-scaled enclosure of `log a` (`1 ≤ a ≤ 9`) built from `log 2, log 3, log 5, log 7`. -/
private def ivLogDigit (l2 l3 l5 l7 : ScaledInterval) (a : ℕ) : ScaledInterval :=
  match a with
  | 1 => ⟨0, 0⟩
  | 2 => l2
  | 3 => l3
  | 4 => ivSmulNat 2 l2
  | 5 => l5
  | 6 => l2.add l3
  | 7 => l7
  | 8 => ivSmulNat 3 l2
  | 9 => ivSmulNat 2 l3
  | _ => ⟨0, 0⟩

private theorem mem_ivLogDigit {S : ℕ} {l2 l3 l5 l7 : ScaledInterval}
    (hl2 : l2.mem S (Real.log 2)) (hl3 : l3.mem S (Real.log 3))
    (hl5 : l5.mem S (Real.log 5)) (hl7 : l7.mem S (Real.log 7))
    {a : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) :
    (ivLogDigit l2 l3 l5 l7 a).mem S (Real.log a) := by
  interval_cases a <;> simp only [ivLogDigit]
  · rw [ScaledInterval.mem_def]; norm_num
  · exact hl2
  · exact hl3
  · rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    exact mem_ivSmulNat 2 hl2
  · exact hl5
  · rw [show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    exact ScaledInterval.mem_add hl2 hl3
  · exact hl7
  · rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    exact mem_ivSmulNat 3 hl2
  · rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    exact mem_ivSmulNat 2 hl3

private def iv68InvLog10 : ScaledInterval := (iv68Log10.inv? scaleHi).getD ⟨0, 0⟩

private theorem iv68InvLog10_eq : iv68Log10.inv? scaleHi = some iv68InvLog10 := by
  decide

private theorem mem_iv68InvLog10 : iv68InvLog10.mem scaleHi (Real.log 10)⁻¹ :=
  ScaledInterval.mem_inv? (by positivity) iv68InvLog10_eq mem_iv68Log10

private def iv42InvLog10 : ScaledInterval := (iv42Log10.inv? scaleS).getD ⟨0, 0⟩

private theorem iv42InvLog10_eq : iv42Log10.inv? scaleS = some iv42InvLog10 := by
  decide

private theorem mem_iv42InvLog10 : iv42InvLog10.mem scaleS (Real.log 10)⁻¹ :=
  ScaledInterval.mem_inv? (by positivity) iv42InvLog10_eq mem_iv42_consts.2.2.2.2.1

/-- Sound `10^68`-scaled enclosure of `Real.log (9 / (a₁ * 2 * √2)) / Real.log 10`. -/
private def iv68Mu1Pell (a₁ : ℕ) : ScaledInterval :=
  let half3Log2 := ivDivNat (ivSmulNat 3 iv68Log2) 2
  let ld := ivLogDigit iv68Log2 iv68Log3 iv68Log5 iv68Log7 a₁
  (((ivSmulNat 2 iv68Log3).sub ld).sub half3Log2).mul scaleHi iv68InvLog10

/-- Sound `10^42`-scaled enclosure of `Real.log (9 / (a₁ * 2 * √2)) / Real.log 10`. -/
private def iv42Mu1Pell (a₁ : ℕ) : ScaledInterval :=
  let half3Log2 := ivDivNat (ivSmulNat 3 iv42Log2) 2
  let ld := ivLogDigit iv42Log2 iv42Log3 iv42Log5 iv42Log7 a₁
  (((ivSmulNat 2 iv42Log3).sub ld).sub half3Log2).mul scaleS iv42InvLog10

private theorem log_two_mul_sqrt_two_eq :
    Real.log (2 * Real.sqrt 2) = 3 * Real.log 2 / 2 := by
  have hs : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    have h := Real.log_pow (Real.sqrt 2) 2
    rw [Real.sq_sqrt zero_le_two] at h
    push_cast at h
    linarith
  rw [Real.log_mul two_ne_zero (Real.sqrt_ne_zero'.mpr two_pos), hs]
  ring

private theorem log_pell_mu1_eq {a₁ : ℕ} (ha₁ : 1 ≤ a₁) :
    Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) =
      2 * Real.log 3 - Real.log a₁ - 3 * Real.log 2 / 2 := by
  have haR : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have hs : 0 < 2 * Real.sqrt 2 := by positivity
  rw [Real.log_div (by norm_num) (mul_pos haR hs).ne',
    Real.log_mul haR.ne' hs.ne',
    show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow, log_two_mul_sqrt_two_eq]
  push_cast
  ring

/-- `q₇₀(τ₁)` gap certificate for Pell BD1: `6 / 1000 ≤ ‖μ₁ q₇₀‖_ℤ` for all `1 ≤ a₁ ≤ 9`. -/
theorem distInt_mu1Pell_q70_ge {a₁ : ℕ} (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) :
    6 / (1000 : ℝ) ≤
      distInt
        (Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10 * qConvTau1Big) := by
  obtain ⟨hl2, hl3, hl5⟩ := mem_iv68Log2_log3_log5
  have hhalf := mem_ivDivNat (by positivity) (by decide : 1 ≤ 2) (mem_ivSmulNat 3 hl2)
  have hnum :
      (((ivSmulNat 2 iv68Log3).sub (ivLogDigit iv68Log2 iv68Log3 iv68Log5 iv68Log7 a₁)).sub
        (ivDivNat (ivSmulNat 3 iv68Log2) 2)).mem scaleHi
        (Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2)))) := by
    rw [log_pell_mu1_eq ha₁1]
    exact ScaledInterval.mem_sub
      (ScaledInterval.mem_sub (mem_ivSmulNat 2 hl3)
        (mem_ivLogDigit hl2 hl3 hl5 mem_iv68Log7 ha₁1 ha₁9))
      hhalf
  have hmu : (iv68Mu1Pell a₁).mem scaleHi
      (Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10) := by
    rw [div_eq_mul_inv]
    exact ScaledInterval.mem_mul (by positivity) hnum mem_iv68InvLog10
  have hchk : ∀ a ∈ Finset.Icc 1 9,
      checkDistIntGap scaleHi (6 * 10 ^ 65) qConvTau1Big (iv68Mu1Pell a) = true := by
    decide
  have hgap := distInt_ge_of_checkDistIntGap (by positivity) hmu
    (hchk a₁ (Finset.mem_Icc.mpr ⟨ha₁1, ha₁9⟩))
  exact (by norm_num : (6 : ℝ) / 1000 ≤ ((6 * 10 ^ 65 : ℤ) : ℝ) / scaleHi).trans hgap

/-- `q₄₂(τ₁)` gap certificate for bootstrapped Pell BD1:
`26 / 1000 ≤ ‖μ₁ q₄₂‖_ℤ` for all `1 ≤ a₁ ≤ 9`. -/
theorem distInt_mu1Pell_q42_ge {a₁ : ℕ} (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) :
    26 / (1000 : ℝ) ≤
      distInt
        (Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10 * qConvTau1Small) := by
  obtain ⟨hl2, hl3, hl5, hl7, _, _⟩ := mem_iv42_consts
  have hhalf := mem_ivDivNat (by positivity) (by decide : 1 ≤ 2) (mem_ivSmulNat 3 hl2)
  have hnum :
      (((ivSmulNat 2 iv42Log3).sub (ivLogDigit iv42Log2 iv42Log3 iv42Log5 iv42Log7 a₁)).sub
        (ivDivNat (ivSmulNat 3 iv42Log2) 2)).mem scaleS
        (Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2)))) := by
    rw [log_pell_mu1_eq ha₁1]
    exact ScaledInterval.mem_sub
      (ScaledInterval.mem_sub (mem_ivSmulNat 2 hl3)
        (mem_ivLogDigit hl2 hl3 hl5 hl7 ha₁1 ha₁9))
      hhalf
  have hmu : (iv42Mu1Pell a₁).mem scaleS
      (Real.log (9 / ((a₁ : ℝ) * (2 * Real.sqrt 2))) / Real.log 10) := by
    rw [div_eq_mul_inv]
    exact ScaledInterval.mem_mul (by positivity) hnum mem_iv42InvLog10
  have hchk : ∀ a ∈ Finset.Icc 1 9,
      checkDistIntGap scaleS (26 * 10 ^ 39) qConvTau1Small (iv42Mu1Pell a) = true := by
    decide
  have hgap := distInt_ge_of_checkDistIntGap (by positivity) hmu
    (hchk a₁ (Finset.mem_Icc.mpr ⟨ha₁1, ha₁9⟩))
  exact (by norm_num : (26 : ℝ) / 1000 ≤ ((26 * 10 ^ 39 : ℤ) : ℝ) / scaleS).trans hgap

/-- Sound `10^68`-scaled enclosure of `Real.log (9 / a₁) / Real.log 10`. -/
private def iv68Mu1PellLucas (a₁ : ℕ) : ScaledInterval :=
  ((ivSmulNat 2 iv68Log3).sub (ivLogDigit iv68Log2 iv68Log3 iv68Log5 iv68Log7 a₁)).mul
    scaleHi iv68InvLog10

/-- Sound `10^42`-scaled enclosure of `Real.log (9 / a₁) / Real.log 10`. -/
private def iv42Mu1PellLucas (a₁ : ℕ) : ScaledInterval :=
  ((ivSmulNat 2 iv42Log3).sub (ivLogDigit iv42Log2 iv42Log3 iv42Log5 iv42Log7 a₁)).mul
    scaleS iv42InvLog10

private theorem log_pellLucas_mu1_eq {a₁ : ℕ} (ha₁ : 1 ≤ a₁) :
    Real.log (9 / (a₁ : ℝ)) = 2 * Real.log 3 - Real.log a₁ := by
  have haR : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  rw [Real.log_div (by norm_num) haR.ne',
    show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- `q₇₀(τ₁)` gap certificate for Pell-Lucas BD1:
`6 / 1000 ≤ ‖μ₁ q₇₀‖_ℤ` for all `1 ≤ a₁ ≤ 8`. -/
theorem distInt_mu1PellLucas_q70_ge {a₁ : ℕ} (ha₁1 : 1 ≤ a₁) (ha₁8 : a₁ ≤ 8) :
    6 / (1000 : ℝ) ≤ distInt (Real.log (9 / (a₁ : ℝ)) / Real.log 10 * qConvTau1Big) := by
  obtain ⟨hl2, hl3, hl5⟩ := mem_iv68Log2_log3_log5
  have hnum :
      ((ivSmulNat 2 iv68Log3).sub (ivLogDigit iv68Log2 iv68Log3 iv68Log5 iv68Log7 a₁)).mem scaleHi
        (Real.log (9 / (a₁ : ℝ))) := by
    rw [log_pellLucas_mu1_eq ha₁1]
    exact ScaledInterval.mem_sub (mem_ivSmulNat 2 hl3)
      (mem_ivLogDigit hl2 hl3 hl5 mem_iv68Log7 ha₁1 (by omega))
  have hmu : (iv68Mu1PellLucas a₁).mem scaleHi (Real.log (9 / (a₁ : ℝ)) / Real.log 10) := by
    rw [div_eq_mul_inv]
    exact ScaledInterval.mem_mul (by positivity) hnum mem_iv68InvLog10
  have hchk : ∀ a ∈ Finset.Icc 1 8,
      checkDistIntGap scaleHi (6 * 10 ^ 65) qConvTau1Big (iv68Mu1PellLucas a) = true := by
    decide
  have hgap := distInt_ge_of_checkDistIntGap (by positivity) hmu
    (hchk a₁ (Finset.mem_Icc.mpr ⟨ha₁1, ha₁8⟩))
  exact (by norm_num : (6 : ℝ) / 1000 ≤ ((6 * 10 ^ 65 : ℤ) : ℝ) / scaleHi).trans hgap

/-- `q₄₂(τ₁)` gap certificate for bootstrapped Pell-Lucas BD1:
`26 / 1000 ≤ ‖μ₁ q₄₂‖_ℤ` for all `1 ≤ a₁ ≤ 8`. -/
theorem distInt_mu1PellLucas_q42_ge {a₁ : ℕ} (ha₁1 : 1 ≤ a₁) (ha₁8 : a₁ ≤ 8) :
    26 / (1000 : ℝ) ≤ distInt (Real.log (9 / (a₁ : ℝ)) / Real.log 10 * qConvTau1Small) := by
  obtain ⟨hl2, hl3, hl5, hl7, _, _⟩ := mem_iv42_consts
  have hnum :
      ((ivSmulNat 2 iv42Log3).sub (ivLogDigit iv42Log2 iv42Log3 iv42Log5 iv42Log7 a₁)).mem scaleS
        (Real.log (9 / (a₁ : ℝ))) := by
    rw [log_pellLucas_mu1_eq ha₁1]
    exact ScaledInterval.mem_sub (mem_ivSmulNat 2 hl3)
      (mem_ivLogDigit hl2 hl3 hl5 hl7 ha₁1 (by omega))
  have hmu : (iv42Mu1PellLucas a₁).mem scaleS (Real.log (9 / (a₁ : ℝ)) / Real.log 10) := by
    rw [div_eq_mul_inv]
    exact ScaledInterval.mem_mul (by positivity) hnum mem_iv42InvLog10
  have hchk : ∀ a ∈ Finset.Icc 1 8,
      checkDistIntGap scaleS (26 * 10 ^ 39) qConvTau1Small (iv42Mu1PellLucas a) = true := by
    decide
  have hgap := distInt_ge_of_checkDistIntGap (by positivity) hmu
    (hchk a₁ (Finset.mem_Icc.mpr ⟨ha₁1, ha₁8⟩))
  exact (by norm_num : (26 : ℝ) / 1000 ≤ ((26 * 10 ^ 39 : ℤ) : ℝ) / scaleS).trans hgap

/-- Number of `atanh` terms used at precision `10^28` as a function of `d = n - m`. -/
private def termsBD2 (d : ℕ) : ℕ :=
  if d ≤ 1 then 27 else if d = 2 then 11 else if d ≤ 5 then 6 else if d ≤ 13 then 3 else 1

/-- `10^28`-scaled enclosure of `Real.log ((a₁ - a₂ * 10^(-d)) / 9)`. -/
private def iv28LogDiffDiv9 (d a₁ a₂ : ℕ) : ScaledInterval :=
  if d = 0 then
    (ivLogDigit iv28Log2 iv28Log3 iv28Log5 iv28Log7 (a₁ - a₂)).sub (ivSmulNat 2 iv28Log3)
  else if d = 1 ∧ a₁ = 1 then
    ((ivLogDigit iv28Log2 iv28Log3 iv28Log5 iv28Log7 (10 - a₂)).sub
      (ivSmulNat 2 iv28Log3)).sub iv28Log10
  else
    let den : ℕ := 2 * a₁ * 10 ^ d - a₂
    let x := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) den
    ((ivLogDigit iv28Log2 iv28Log3 iv28Log5 iv28Log7 a₁).sub (ivSmulNat 2 iv28Log3)).sub
      (ivAtanh2 scaleBD2 x (termsBD2 d))

private def iv28InvLogAlpha : ScaledInterval := (iv28LogAlpha.inv? scaleBD2).getD ⟨0, 0⟩

private theorem iv28InvLogAlpha_eq : iv28LogAlpha.inv? scaleBD2 = some iv28InvLogAlpha := by
  decide

private theorem mem_iv28InvLogAlpha : iv28InvLogAlpha.mem scaleBD2 (Real.log pellAlpha)⁻¹ :=
  ScaledInterval.mem_inv? (by positivity) iv28InvLogAlpha_eq mem_iv28_consts.2.2.2.2.2

/-- `10^28`-scaled enclosure of `Real.log (2 * √2 * (a₁ - a₂ * 10^(-d)) / 9) / Real.log α`. -/
private def iv28Mu2Pell (d a₁ a₂ : ℕ) : ScaledInterval :=
  let half3Log2 := ivDivNat (ivSmulNat 3 iv28Log2) 2
  ((iv28LogDiffDiv9 d a₁ a₂).add half3Log2).mul scaleBD2 iv28InvLogAlpha

/-- `10^28`-scaled enclosure of `Real.log ((a₁ - a₂ * 10^(-d)) / 9) / Real.log α`. -/
private def iv28Mu2PellLucas (d a₁ a₂ : ℕ) : ScaledInterval :=
  (iv28LogDiffDiv9 d a₁ a₂).mul scaleBD2 iv28InvLogAlpha

private theorem mem_Icc_chunk_of_le_19 {d : ℕ} (hd : d ≤ 19) :
    d ∈ Finset.Icc 0 2 ∨ d ∈ Finset.Icc 3 5 ∨ d ∈ Finset.Icc 6 8 ∨
      d ∈ Finset.Icc 9 11 ∨ d ∈ Finset.Icc 12 14 ∨ d ∈ Finset.Icc 15 17 ∨
      d ∈ Finset.Icc 18 19 := by
  simp only [Finset.mem_Icc]
  omega

private theorem iv28_ix_bounds :
    ∀ d ∈ Finset.Icc (0 : ℕ) 19, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9, ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      d ≠ 0 → ¬ (d = 1 ∧ a₁ = 1) →
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by
  have h0 : ∀ d ∈ Finset.Icc (0 : ℕ) 2, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9, d ≠ 0 → ¬ (d = 1 ∧ a₁ = 1) →
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  have h1 : ∀ d ∈ Finset.Icc (3 : ℕ) 5, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  have h2 : ∀ d ∈ Finset.Icc (6 : ℕ) 8, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  have h3 : ∀ d ∈ Finset.Icc (9 : ℕ) 11, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  have h4 : ∀ d ∈ Finset.Icc (12 : ℕ) 14, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  have h5 : ∀ d ∈ Finset.Icc (15 : ℕ) 17, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  have h6 : ∀ d ∈ Finset.Icc (18 : ℕ) 19, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
      ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
      let ix := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) (2 * a₁ * 10 ^ d - a₂)
      0 ≤ ix.lo ∧ ix.hi < scaleBD2 := by decide
  intro d hd a₁ ha₁ a₂ ha₂ hd0 h11
  rcases mem_Icc_chunk_of_le_19 (Finset.mem_Icc.mp hd).2 with
    hc | hc | hc | hc | hc | hc | hc
  · exact h0 d hc a₁ ha₁ a₂ ha₂ hd0 h11
  · exact h1 d hc a₁ ha₁ a₂ ha₂
  · exact h2 d hc a₁ ha₁ a₂ ha₂
  · exact h3 d hc a₁ ha₁ a₂ ha₂
  · exact h4 d hc a₁ ha₁ a₂ ha₂
  · exact h5 d hc a₁ ha₁ a₂ ha₂
  · exact h6 d hc a₁ ha₁ a₂ ha₂

private theorem mem_iv28LogDiffDiv9 {d a₁ a₂ : ℕ}
    (hd19 : d ≤ 19) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9)
    (hd : d = 0 → a₂ < a₁) :
    (iv28LogDiffDiv9 d a₁ a₂).mem scaleBD2
      (Real.log (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9)) := by
  obtain ⟨hl2, hl3, hl5, hl7, hl10, _⟩ := mem_iv28_consts
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
  rw [iv28LogDiffDiv9]
  by_cases hd0 : d = 0
  · subst hd0
    have hlt : a₂ < a₁ := hd rfl
    have hsub_pos : (0 : ℝ) < ((a₁ - a₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hid : Real.log (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(0 : ℤ))) / 9) =
        Real.log ((a₁ - a₂ : ℕ) : ℝ) - 2 * Real.log 3 := by
      rw [show ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(0 : ℤ))) / 9 =
          ((a₁ - a₂ : ℕ) : ℝ) / 9 by push_cast [Nat.cast_sub hlt.le]; ring,
        Real.log_div hsub_pos.ne' (by norm_num), h9]
    simp only [↓reduceIte]
    rw [show (-(0 : ℕ) : ℤ) = -(0 : ℤ) from rfl, hid]
    exact ScaledInterval.mem_sub (mem_ivLogDigit hl2 hl3 hl5 hl7 (by omega) (by omega))
      (mem_ivSmulNat 2 hl3)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
    by_cases h11 : d = 1 ∧ a₁ = 1
    · rcases h11 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hsub_pos : (0 : ℝ) < ((10 - a₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hid : Real.log ((((1 : ℕ) : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-((1 : ℕ) : ℤ))) / 9) =
          Real.log ((10 - a₂ : ℕ) : ℝ) - 2 * Real.log 3 - Real.log 10 := by
        have hrat : ((((1 : ℕ) : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-((1 : ℕ) : ℤ))) / 9) =
            ((10 - a₂ : ℕ) : ℝ) / (9 * 10) := by
          push_cast [Nat.cast_sub (by omega : a₂ ≤ 10)]
          rw [show (10 : ℝ) ^ (-(1 : ℤ)) = 1 / 10 by norm_num]
          ring
        rw [hrat, Real.log_div hsub_pos.ne' (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), h9]
        ring
      rw [hid]
      exact ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (mem_ivLogDigit hl2 hl3 hl5 hl7 (by omega) (by omega))
          (mem_ivSmulNat 2 hl3))
        hl10
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h11)]
      have ha₁R : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁1
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have h10d_ge : 10 ≤ 10 ^ d := by
        simpa using (Nat.pow_le_pow_right (by decide : 1 ≤ 10) hd1)
      have ha₂_lt : a₂ < 2 * a₁ * 10 ^ d := by nlinarith
      set den : ℕ := 2 * a₁ * 10 ^ d - a₂
      have hden_pos : 0 < den := by omega
      have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden_pos
      let xR : ℝ := (a₂ : ℝ) / (den : ℝ)
      let ix : ScaledInterval := ivDivNat (ScaledInterval.ofInt scaleBD2 a₂) den
      have hx_enc : ix.mem scaleBD2 xR := by
        simpa [xR, ix] using mem_ivDivNat (by positivity) hden_pos
          (by simpa using ScaledInterval.mem_ofInt (by positivity) a₂)
      have hix_bounds := iv28_ix_bounds d (Finset.mem_Icc.mpr ⟨Nat.zero_le d, hd19⟩)
        a₁ (Finset.mem_Icc.mpr ⟨ha₁1, ha₁9⟩) a₂ (Finset.mem_Icc.mpr ⟨ha₂1, ha₂9⟩) hd0 h11
      have hx0 : 0 ≤ ix.lo := hix_bounds.1
      have hx1 : ix.hi < scaleBD2 := hix_bounds.2
      have hat := mem_ivAtanh2 (by positivity) hx0 hx1 hx_enc (termsBD2 d)
      have hx_ratio : (1 + xR) / (1 - xR) = (1 - ((a₂ : ℝ) / a₁) * (10 : ℝ) ^ (-(d : ℤ)))⁻¹ := by
        have h10d : (10 : ℝ) ^ (-(d : ℤ)) = ((10 : ℝ) ^ d)⁻¹ :=
          zpow_neg_coe_of_pos 10 (by positivity)
        have hden_eq : (den : ℝ) = 2 * (a₁ : ℝ) * (10 : ℝ) ^ d - (a₂ : ℝ) := by
          dsimp [den]; push_cast [Nat.cast_sub ha₂_lt.le]; ring
        have hsub_pos : 0 < (a₁ : ℝ) * (10 : ℝ) ^ d - (a₂ : ℝ) := by
          have hlt : (a₂ : ℝ) < (a₁ : ℝ) * (10 : ℝ) ^ d := by
            exact_mod_cast (by nlinarith : a₂ < a₁ * 10 ^ d)
          linarith
        have h10d_pos : (0 : ℝ) < (10 : ℝ) ^ d := by positivity
        have hnum_eq : 1 + xR = (2 * (a₁ : ℝ) * (10 : ℝ) ^ d) / (den : ℝ) := by
          dsimp [xR]; rw [one_add_div hdenR.ne', hden_eq]; ring
        have hden_eq' : 1 - xR = (2 * ((a₁ : ℝ) * (10 : ℝ) ^ d - (a₂ : ℝ))) / (den : ℝ) := by
          dsimp [xR]; rw [one_sub_div hdenR.ne', hden_eq]; ring
        have hrhs : (1 - ((a₂ : ℝ) / a₁) * ((10 : ℝ) ^ d)⁻¹)⁻¹ =
            ((a₁ : ℝ) * (10 : ℝ) ^ d) / ((a₁ : ℝ) * (10 : ℝ) ^ d - (a₂ : ℝ)) := by
          rw [inv_eq_one_div, div_eq_div_iff (by
              have : 0 < ((a₁ : ℝ) * (10 : ℝ) ^ d - (a₂ : ℝ)) / ((a₁ : ℝ) * (10 : ℝ) ^ d) :=
                div_pos hsub_pos (mul_pos ha₁R h10d_pos)
              have hrew : 1 - ((a₂ : ℝ) / a₁) * ((10 : ℝ) ^ d)⁻¹ =
                  ((a₁ : ℝ) * (10 : ℝ) ^ d - (a₂ : ℝ)) / ((a₁ : ℝ) * (10 : ℝ) ^ d) := by
                field_simp [ha₁R.ne', h10d_pos.ne']
              linarith) hsub_pos.ne']
          field_simp [ha₁R.ne', h10d_pos.ne']
        rw [h10d, hnum_eq, hden_eq', hrhs, div_div_div_cancel_right₀ hdenR.ne',
          div_eq_div_iff (by positivity) hsub_pos.ne']
        ring
      have hlog_eq : Real.log (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) =
          (Real.log a₁ - 2 * Real.log 3) - Real.log ((1 + xR) / (1 - xR)) := by
        have hprod : (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) =
            ((a₁ : ℝ) / 9) * (1 - ((a₂ : ℝ) / a₁) * (10 : ℝ) ^ (-(d : ℤ))) := by
          field_simp [ha₁R.ne']
        have hsub_pos : 0 < 1 - ((a₂ : ℝ) / a₁) * (10 : ℝ) ^ (-(d : ℤ)) := by
          have h10d : (10 : ℝ) ^ (-(d : ℤ)) = ((10 : ℝ) ^ d)⁻¹ :=
            zpow_neg_coe_of_pos 10 (by positivity)
          rw [h10d]
          have hlt : (a₂ : ℝ) < (a₁ : ℝ) * (10 : ℝ) ^ d := by
            exact_mod_cast (by nlinarith : a₂ < a₁ * 10 ^ d)
          have h10d_pos : (0 : ℝ) < (10 : ℝ) ^ d := by positivity
          have hdiv : ((a₂ : ℝ) / a₁) * ((10 : ℝ) ^ d)⁻¹ < 1 := by
            rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
              div_lt_one (mul_pos ha₁R h10d_pos)]
            exact hlt
          linarith
        rw [hprod, Real.log_mul (div_pos ha₁R (by norm_num)).ne' hsub_pos.ne',
          Real.log_div ha₁R.ne' (by norm_num), h9, hx_ratio, Real.log_inv]
        ring
      rw [hlog_eq]
      exact ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (mem_ivLogDigit hl2 hl3 hl5 hl7 ha₁1 ha₁9)
          (mem_ivSmulNat 2 hl3))
        hat

private theorem mem_iv28Mu2Pell {d a₁ a₂ : ℕ}
    (hd19 : d ≤ 19) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9)
    (hd : d = 0 → a₂ < a₁) :
    (iv28Mu2Pell d a₁ a₂).mem scaleBD2
      (Real.log (2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) /
        Real.log pellAlpha) := by
  obtain ⟨hl2, _, _, _, _, _⟩ := mem_iv28_consts
  have hhalf := mem_ivDivNat (by positivity) (by decide : 1 ≤ 2) (mem_ivSmulNat 3 hl2)
  have hld := mem_iv28LogDiffDiv9 hd19 ha₁1 ha₁9 ha₂1 ha₂9 hd
  have hdiff_pos : 0 < ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9 := by
    by_cases hd0 : d = 0
    · subst hd0; have hlt := hd rfl
      have : (a₂ : ℝ) < a₁ := Nat.cast_lt.mpr hlt
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]; linarith
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have h10d : (10 : ℝ) ≤ (10 : ℝ) ^ d := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hd1)
      have hdiv : (10 : ℝ) ^ (-(d : ℤ)) ≤ 1 / 10 := by
        rw [zpow_neg_coe_of_pos 10 (by positivity), one_div]
        exact inv_anti₀ (by norm_num) h10d
      have : (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ)) ≤ 9 / 10 := by
        have : (a₂ : ℝ) ≤ 9 := by exact_mod_cast ha₂9
        nlinarith
      have : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁1
      linarith
  have hnum_eq :
      Real.log (2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) =
        Real.log (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) + 3 * Real.log 2 / 2 := by
    rw [show 2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9 =
        (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) * (2 * Real.sqrt 2) by ring,
      Real.log_mul hdiff_pos.ne' (by positivity), log_two_mul_sqrt_two_eq]
  rw [hnum_eq, div_eq_mul_inv]
  exact ScaledInterval.mem_mul (by positivity) (ScaledInterval.mem_add hld hhalf)
    mem_iv28InvLogAlpha

private theorem mem_iv28Mu2PellLucas {d a₁ a₂ : ℕ}
    (hd19 : d ≤ 19) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9)
    (hd : d = 0 → a₂ < a₁) :
    (iv28Mu2PellLucas d a₁ a₂).mem scaleBD2
      (Real.log (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) / Real.log pellAlpha) := by
  rw [div_eq_mul_inv]
  exact ScaledInterval.mem_mul (by positivity)
    (mem_iv28LogDiffDiv9 hd19 ha₁1 ha₁9 ha₂1 ha₂9 hd) mem_iv28InvLogAlpha

private theorem chk_mu2Pell_0_2 : ∀ d ∈ Finset.Icc (0 : ℕ) 2, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9, (d = 0 → a₂ < a₁) →
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

private theorem chk_mu2Pell_3_5 : ∀ d ∈ Finset.Icc (3 : ℕ) 5, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

private theorem chk_mu2Pell_6_8 : ∀ d ∈ Finset.Icc (6 : ℕ) 8, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

private theorem chk_mu2Pell_9_11 : ∀ d ∈ Finset.Icc (9 : ℕ) 11, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

private theorem chk_mu2Pell_12_14 : ∀ d ∈ Finset.Icc (12 : ℕ) 14, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

private theorem chk_mu2Pell_15_17 : ∀ d ∈ Finset.Icc (15 : ℕ) 17, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

private theorem chk_mu2Pell_18_19 : ∀ d ∈ Finset.Icc (18 : ℕ) 19, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2Pell d a₁ a₂) = true := by
  decide

/-- BD2 `q₄₆(τ₂)` gap certificate for Pell numbers (`0 ≤ d ≤ 19`, `1 ≤ a₁, a₂ ≤ 9`,
`d = 0 → a₂ < a₁`). -/
theorem distInt_mu2Pell_q46_ge {d a₁ a₂ : ℕ}
    (hd19 : d ≤ 19) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9)
    (hd : d = 0 → a₂ < a₁) :
    215 / (1000000 : ℝ) ≤
      distInt
        (Real.log (2 * Real.sqrt 2 * ((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) /
          Real.log pellAlpha * qConvTau2) := by
  have henc := mem_iv28Mu2Pell hd19 ha₁1 ha₁9 ha₂1 ha₂9 hd
  have hchk : checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2
      (iv28Mu2Pell d a₁ a₂) = true := by
    have ha₁ := Finset.mem_Icc.mpr ⟨ha₁1, ha₁9⟩
    have ha₂ := Finset.mem_Icc.mpr ⟨ha₂1, ha₂9⟩
    rcases mem_Icc_chunk_of_le_19 hd19 with hc | hc | hc | hc | hc | hc | hc
    · exact chk_mu2Pell_0_2 d hc a₁ ha₁ a₂ ha₂ hd
    · exact chk_mu2Pell_3_5 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2Pell_6_8 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2Pell_9_11 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2Pell_12_14 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2Pell_15_17 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2Pell_18_19 d hc a₁ ha₁ a₂ ha₂
  have hgap := distInt_ge_of_checkDistIntGap (by positivity) henc hchk
  exact (by norm_num : (215 : ℝ) / 1000000 ≤ ((215 * 10 ^ 22 : ℤ) : ℝ) / scaleBD2).trans hgap

private theorem chk_mu2PL_0_2 : ∀ d ∈ Finset.Icc (0 : ℕ) 2, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9, (d = 0 → a₂ < a₁) → (d = 1 → a₁ ≠ a₂) →
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

private theorem chk_mu2PL_3_5 : ∀ d ∈ Finset.Icc (3 : ℕ) 5, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

private theorem chk_mu2PL_6_8 : ∀ d ∈ Finset.Icc (6 : ℕ) 8, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

private theorem chk_mu2PL_9_11 : ∀ d ∈ Finset.Icc (9 : ℕ) 11, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

private theorem chk_mu2PL_12_14 : ∀ d ∈ Finset.Icc (12 : ℕ) 14, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

private theorem chk_mu2PL_15_17 : ∀ d ∈ Finset.Icc (15 : ℕ) 17, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

private theorem chk_mu2PL_18_19 : ∀ d ∈ Finset.Icc (18 : ℕ) 19, ∀ a₁ ∈ Finset.Icc (1 : ℕ) 9,
    ∀ a₂ ∈ Finset.Icc (1 : ℕ) 9,
    checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2 (iv28Mu2PellLucas d a₁ a₂) = true := by
  decide

/-- BD2 `q₄₆(τ₂)` gap certificate for Pell-Lucas numbers (`0 ≤ d ≤ 19`, `1 ≤ a₁, a₂ ≤ 9`,
`d = 0 → a₂ < a₁`, and `d = 1 → a₁ ≠ a₂`). -/
theorem distInt_mu2PellLucas_q46_ge {d a₁ a₂ : ℕ}
    (hd19 : d ≤ 19) (ha₁1 : 1 ≤ a₁) (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂) (ha₂9 : a₂ ≤ 9)
    (hd : d = 0 → a₂ < a₁) (hd1 : d = 1 → a₁ ≠ a₂) :
    215 / (1000000 : ℝ) ≤
      distInt
        (Real.log (((a₁ : ℝ) - (a₂ : ℝ) * (10 : ℝ) ^ (-(d : ℤ))) / 9) /
          Real.log pellAlpha * qConvTau2) := by
  have henc := mem_iv28Mu2PellLucas hd19 ha₁1 ha₁9 ha₂1 ha₂9 hd
  have hchk : checkDistIntGap scaleBD2 (215 * 10 ^ 22) qConvTau2
      (iv28Mu2PellLucas d a₁ a₂) = true := by
    have ha₁ := Finset.mem_Icc.mpr ⟨ha₁1, ha₁9⟩
    have ha₂ := Finset.mem_Icc.mpr ⟨ha₂1, ha₂9⟩
    rcases mem_Icc_chunk_of_le_19 hd19 with hc | hc | hc | hc | hc | hc | hc
    · exact chk_mu2PL_0_2 d hc a₁ ha₁ a₂ ha₂ hd hd1
    · exact chk_mu2PL_3_5 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2PL_6_8 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2PL_9_11 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2PL_12_14 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2PL_15_17 d hc a₁ ha₁ a₂ ha₂
    · exact chk_mu2PL_18_19 d hc a₁ ha₁ a₂ ha₂
  have hgap := distInt_ge_of_checkDistIntGap (by positivity) henc hchk
  exact (by norm_num : (215 : ℝ) / 1000000 ≤ ((215 * 10 ^ 22 : ℤ) : ℝ) / scaleBD2).trans hgap

/-! ### Verified Small-`k` Searches (`1 ≤ k ≤ 65` and `0 ≤ k ≤ 65`) -/

/-- Exhaustive verification of `IsPellRepdigitDiff k` for `1 ≤ k ≤ 65`. -/
theorem isPellRepdigitDiff_iff_of_le_65 {k : ℕ} (hk1 : 1 ≤ k) (hk65 : k ≤ 65) :
    IsPellRepdigitDiff k ↔ k ∈ ({2, 3, 4, 5, 6} : Finset ℕ) := by
  rw [isPellRepdigitDiff_iff_isRepdigitDiffMinLen hk1, ← pellPair_fst_eq_pell k]
  have hchk : ∀ k ∈ Finset.Icc 1 65,
      (isRepdigitDiffMinLen 10 2 (pellPair k).1 = true ↔
        k ∈ ({2, 3, 4, 5, 6} : Finset ℕ)) := by
    decide
  exact hchk k (Finset.mem_Icc.mpr ⟨hk1, hk65⟩)

/-- Exhaustive verification of `IsPellLucasRepdigitDiff k` for `k ≤ 65`. -/
theorem isPellLucasRepdigitDiff_iff_of_le_65 {k : ℕ} (hk65 : k ≤ 65) :
    IsPellLucasRepdigitDiff k ↔ k ∈ ({0, 1, 2, 3, 4, 5, 7} : Finset ℕ) := by
  rw [isPellLucasRepdigitDiff_iff_isRepdigitDiffMinLen k, ← pellLucasPair_fst_eq_pellLucas k]
  have hchk : ∀ k ∈ Finset.Icc 0 65,
      (isRepdigitDiffMinLen 10 2 (pellLucasPair k).1 = true ↔
        k ∈ ({0, 1, 2, 3, 4, 5, 7} : Finset ℕ)) := by
    decide
  exact hchk k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk65⟩)

end Papers.arxiv_2310_08422

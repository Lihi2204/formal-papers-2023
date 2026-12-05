module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Order.LeftRight
public import Papers.arxiv_2309_05861.HalfPlaneLBounds
public import Papers.arxiv_2309_05861.NaturalBoundaryStrip
public import Papers.arxiv_2309_05861.ZetaOrthogonality

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Mod-8 Character Weights and Residue Limits on $\mathrm{Re}(s_2) = 0$

This module develops the explicit mod-8 character weight expansions `wCoeff` for $A \in \{1, 4\}$
(after clearing $1 - 2^{-2s_1}$) and the dominated-convergence residue limit along
$z_0 + \sigma$ ($\sigma \to 0^+$) at $z_0 = i\pi / \log p_0$ used in
`Papers.arxiv_2309_05861.NaturalBoundary` for Eun Hye Lee and Ramin Takloo-Bighash,
*A two variable zeta function associated to the space of binary forms of degree $d$*
(`arXiv:2309.05861v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_05861.corrCoeff_mod8_periodic_of_one_or_four`: period-8 invariance of
  `corrCoeff n A 1 s₁` for $A \in \{1, 4\}$.
* `Papers.arxiv_2309_05861.wCoeff`,
  `Papers.arxiv_2309_05861.one_sub_two_cpow_mul_mod8CharWeight`,
  `Papers.arxiv_2309_05861.wCoeff_one_zero`, `Papers.arxiv_2309_05861.wCoeff_four_zero`:
  degree-3 polynomial weights in $2^{-s_1}$ and their constant terms.
* `Papers.arxiv_2309_05861.χ₄Mod4`, `Papers.arxiv_2309_05861.χ₄Mod4_natCast`,
  `Papers.arxiv_2309_05861.χ₄Mod8`, `Papers.arxiv_2309_05861.χ₄Mod8_def`,
  `Papers.arxiv_2309_05861.χ₄Mod4_ne_one`: quadratic character mod $4$ lifted to modulus $8$.
* `Papers.arxiv_2309_05861.oddKResCoeff`,
  `Papers.arxiv_2309_05861.norm_oddKResCoeff_le`,
  `Papers.arxiv_2309_05861.tendsto_sigma_mul_tsum_oddKTerm`: odd-$k$ residue coefficient and
  dominated-convergence limit as $\sigma \to 0^+$.
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset Metric Set
open scoped Topology

/-! ### 1. Mod-8 Character Weights and Explicit `2 ^ (-s₁)` Expansion for `A ∈ {1, 4}` -/

private def u₁ : (ZMod 8)ˣ := ⟨1, 1, by decide, by decide⟩
private def u₃ : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
private def u₅ : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
private def u₇ : (ZMod 8)ˣ := ⟨7, 7, by decide, by decide⟩

private lemma zmod8_units_univ :
    (Finset.univ : Finset (ZMod 8)ˣ) = {u₁, u₃, u₅, u₇} := by decide

private lemma sum_zmod8_units {M : Type*} [AddCommMonoid M] (f : (ZMod 8)ˣ → M) :
    ∑ j : (ZMod 8)ˣ, f j = f u₁ + f u₃ + f u₅ + f u₇ := by
  rw [zmod8_units_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma bOddCorr_one (s₁ : ℂ) : bOddCorr 1 s₁ = 1 := by
  rw [bOddCorr_def]
  simp

private lemma aCoeffOdd_one (n : ℕ) (s₁ : ℂ) : aCoeffOdd n 1 1 s₁ = 1 := by
  rw [aCoeffOdd_def]
  simp

private lemma aCoeffOdd_four (n : ℕ) (s₁ : ℂ) : aCoeffOdd n 4 1 s₁ = 1 := by
  rw [aCoeffOdd_def]
  have h4 : (4 : ℤ).natAbs = 2 ^ 2 := by norm_num
  rw [h4, Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    show ({2} : Finset ℕ).filter (· ≠ 2) = ∅ by decide, Finset.prod_empty]

private lemma gammaFactor_one_two (n : ℕ) (x : ℂ) :
    gammaFactor n 1 1 2 x =
      if (n : ZMod 8) = -(1 : ZMod 8) then 2 * x ^ 2 - x + 1
      else if (n : ZMod 8) = -(1 : ZMod 8) + 4 then 1 + x + 2 * x ^ 2
      else 1 - (TauCeti.kroneckerSym (-((n : ℤ) * 1)) 2 : ℂ) * x := by
  have h1 : (1 : ℤ).natAbs.factorization 2 = 0 := by norm_num
  rw [gammaFactor_def,
    ite_eq_right (by decide : ¬ (¬ Nat.Prime 2 ∨ ¬ 2 ∣ 2 * (1 : ℤ).natAbs)),
    ite_eq_left rfl]
  dsimp only
  rw [h1, ite_eq_left rfl]
  simp

private lemma gammaFactor_four_two (n : ℕ) (x : ℂ) :
    gammaFactor n 4 1 2 x = if (n : ZMod 4) = -(1 : ZMod 4) then 2 else 0 := by
  have h4 : (4 : ℤ).natAbs.factorization 2 = 2 := by
    rw [show (4 : ℤ).natAbs = 2 ^ 2 by norm_num,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [gammaFactor_def,
    ite_eq_right (by decide : ¬ (¬ Nat.Prime 2 ∨ ¬ 2 ∣ 2 * (4 : ℤ).natAbs)),
    ite_eq_left rfl]
  dsimp only
  rw [h4, ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1),
    ite_eq_left rfl]
  simp

/-- Period-8 invariance of `corrCoeff n A 1 s₁` in `n` when `A = 1` or `A = 4`. -/
theorem corrCoeff_mod8_periodic_of_one_or_four {A : ℤ} (hA : A = 1 ∨ A = 4) (s₁ : ℂ) :
    ∀ n₁ n₂ : ℕ, n₁ ≡ n₂ [MOD 8] → corrCoeff n₁ A 1 s₁ = corrCoeff n₂ A 1 s₁ := by
  intro n₁ n₂ hn
  rcases hA with rfl | rfl
  · exact corrCoeff_congr (by simpa using hn)
  · simp_rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_four, dyadicCorr_def,
      ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_four_two]
    have hz8 : (n₁ : ZMod 8) = (n₂ : ZMod 8) := (ZMod.natCast_eq_natCast_iff n₁ n₂ 8).mpr hn
    have hz4 : (n₁ : ZMod 4) = (n₂ : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff n₁ n₂ 4).mpr (hn.of_dvd (by decide : 4 ∣ 8))
    have hkron : TauCeti.kroneckerSym (-((n₁ : ℤ) * 1)) 2 =
        TauCeti.kroneckerSym (-((n₂ : ℤ) * 1)) 2 := by
      rw [TauCeti.kroneckerSym_two_right, TauCeti.kroneckerSym_two_right]
      exact congrArg (fun z : ZMod 8 ↦ ZMod.χ₈ z) (by push_cast; rw [hz8])
    rw [hz4, hkron]

/-- Polynomial coefficient of `(1 - 2 ^ (-2 s₁)) * mod8CharWeight A χ s₁` at `2 ^ (-m s₁)`
(`m ∈ {0, 1, 2, 3}`) for `A ∈ {1, 4}`. -/
noncomputable def wCoeff (A : ℤ) (χ : DirichletCharacter ℂ 8) : Fin 4 → ℂ
  | 0 => if A = 1 then (χ 1 + χ 3 + χ 5 + χ 7) / 4 else (χ 3 + χ 7) / 2
  | 1 => if A = 1 then 0 else (-χ 3 + χ 7) / 2
  | 2 => if A = 1 then (-χ 1 + χ 3 - χ 5 + χ 7) / 4 else 0
  | 3 => if A = 1 then (-χ 3 + χ 7) / 2 else 0

/-- Uniform upper bound `‖wCoeff A χ m‖ ≤ 1`. -/
theorem norm_wCoeff_le_one (A : ℤ) (χ : DirichletCharacter ℂ 8) (m : Fin 4) :
    ‖wCoeff A χ m‖ ≤ 1 := by
  have h1 : ‖χ 1‖ ≤ 1 := χ.norm_le_one 1
  have h3 : ‖χ 3‖ ≤ 1 := χ.norm_le_one 3
  have h5 : ‖χ 5‖ ≤ 1 := χ.norm_le_one 5
  have h7 : ‖χ 7‖ ≤ 1 := χ.norm_le_one 7
  fin_cases m <;> dsimp only [wCoeff] <;> split_ifs
  · have hsum : ‖χ 1 + χ 3 + χ 5 + χ 7‖ ≤ ‖χ 1‖ + ‖χ 3‖ + ‖χ 5‖ + ‖χ 7‖ := by
      have ha := norm_add_le (χ 1 + χ 3 + χ 5) (χ 7)
      have hb := norm_add_le (χ 1 + χ 3) (χ 5)
      have hc := norm_add_le (χ 1) (χ 3)
      linarith
    calc ‖(χ 1 + χ 3 + χ 5 + χ 7) / 4‖
        = ‖χ 1 + χ 3 + χ 5 + χ 7‖ / 4 := by rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
      _ ≤ (‖χ 1‖ + ‖χ 3‖ + ‖χ 5‖ + ‖χ 7‖) / 4 := div_le_div_of_nonneg_right hsum (by norm_num)
      _ ≤ (1 + 1 + 1 + 1) / 4 := by gcongr
      _ = 1 := by norm_num
  · calc ‖(χ 3 + χ 7) / 2‖
        = ‖χ 3 + χ 7‖ / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ (‖χ 3‖ + ‖χ 7‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (1 + 1) / 2 := by gcongr
      _ = 1 := by norm_num
  · simp
  · calc ‖(-χ 3 + χ 7) / 2‖
        = ‖-χ 3 + χ 7‖ / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ (‖χ 3‖ + ‖χ 7‖) / 2 := by
          gcongr; simpa [norm_neg] using norm_add_le (-χ 3) (χ 7)
      _ ≤ (1 + 1) / 2 := by gcongr
      _ = 1 := by norm_num
  · have hsum : ‖-χ 1 + χ 3 - χ 5 + χ 7‖ ≤ ‖χ 1‖ + ‖χ 3‖ + ‖χ 5‖ + ‖χ 7‖ := by
      have ha := norm_add_le (-χ 1 + χ 3 - χ 5) (χ 7)
      have hb := norm_sub_le (-χ 1 + χ 3) (χ 5)
      have hc : ‖-χ 1 + χ 3‖ ≤ ‖χ 1‖ + ‖χ 3‖ := by
        simpa [norm_neg] using norm_add_le (-χ 1) (χ 3)
      linarith
    calc ‖(-χ 1 + χ 3 - χ 5 + χ 7) / 4‖
        = ‖-χ 1 + χ 3 - χ 5 + χ 7‖ / 4 := by rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
      _ ≤ (‖χ 1‖ + ‖χ 3‖ + ‖χ 5‖ + ‖χ 7‖) / 4 := div_le_div_of_nonneg_right hsum (by norm_num)
      _ ≤ (1 + 1 + 1 + 1) / 4 := by gcongr
      _ = 1 := by norm_num
  · simp
  · calc ‖(-χ 3 + χ 7) / 2‖
        = ‖-χ 3 + χ 7‖ / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ (‖χ 3‖ + ‖χ 7‖) / 2 := by
          gcongr; simpa [norm_neg] using norm_add_le (-χ 3) (χ 7)
      _ ≤ (1 + 1) / 2 := by gcongr
      _ = 1 := by norm_num
  · simp

private lemma two_pow_cpow_inv {s₁ : ℂ} (m : ℕ) :
    (((2 ^ m : ℕ) : ℂ) ^ s₁)⁻¹ = ((2 : ℂ) ^ (-s₁)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (2 ^ m), ← Complex.ofReal_natCast 2,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (by norm_num),
      Complex.ofReal_natCast, Complex.ofReal_natCast, mul_inv, ih, pow_succ, Complex.cpow_neg]
    norm_cast

/-- Explicit expansion of `(1 - 2 ^ (-2 s₁)) * mod8CharWeight A χ s₁` as a degree-3 polynomial in
`2 ^ (-s₁)` when `A = 1` or `A = 4` and `0 < s₁.re`. -/
theorem one_sub_two_cpow_mul_mod8CharWeight {A : ℤ} (hA : A = 1 ∨ A = 4)
    (χ : DirichletCharacter ℂ 8) {s₁ : ℂ} (hs₁ : 0 < s₁.re) :
    (1 - (2 : ℂ) ^ (-2 * s₁)) * mod8CharWeight A χ s₁ =
      ∑ m : Fin 4, wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ s₁ := by
  let x : ℂ := (2 : ℂ) ^ (-s₁)
  have hx_norm : ‖x‖ < 1 := by
    dsimp [x]
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mx : 1 - x ≠ 0 := fun h ↦ hx_norm.ne (by rw [← sub_eq_zero.mp h, norm_one])
  have h1px : 1 + x ≠ 0 := fun h ↦
    hx_norm.ne (by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one])
  have hx2 : (2 : ℂ) ^ (-2 * s₁) = x ^ 2 := by
    dsimp [x]
    rw [show -2 * s₁ = ((2 : ℕ) : ℂ) * (-s₁) by push_cast; ring, Complex.cpow_nat_mul]
  have hk1 : TauCeti.kroneckerSym (-(((1 : ℕ) : ℤ) * 1)) 2 = 1 := by
    rw [TauCeti.kroneckerSym_two_right]; decide
  have hk3 : TauCeti.kroneckerSym (-(((3 : ℕ) : ℤ) * 1)) 2 = -1 := by
    rw [TauCeti.kroneckerSym_two_right]; decide
  have hk5 : TauCeti.kroneckerSym (-(((5 : ℕ) : ℤ) * 1)) 2 = -1 := by
    rw [TauCeti.kroneckerSym_two_right]; decide
  have hk7 : TauCeti.kroneckerSym (-(((7 : ℕ) : ℤ) * 1)) 2 = 1 := by
    rw [TauCeti.kroneckerSym_two_right]; decide
  have hsum_rhs : (∑ m : Fin 4, wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ s₁) =
      wCoeff A χ 0 + wCoeff A χ 1 * x + wCoeff A χ 2 * x ^ 2 + wCoeff A χ 3 * x ^ 3 := by
    rw [Fin.sum_univ_four]
    simp only [div_eq_mul_inv]
    rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
      show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      two_pow_cpow_inv 0, two_pow_cpow_inv 1, two_pow_cpow_inv 2, two_pow_cpow_inv 3]
    change wCoeff A χ 0 * x ^ 0 + wCoeff A χ 1 * x ^ 1 + wCoeff A χ 2 * x ^ 2 +
      wCoeff A χ 3 * x ^ 3 = _
    ring
  rw [mod8CharWeight_def, sum_zmod8_units]
  simp_rw [dirichletChar_mod8_inv_apply χ]
  rw [show (u₁ : ZMod 8) = (1 : ℕ) from rfl, show (u₃ : ZMod 8) = (3 : ℕ) from rfl,
    show (u₅ : ZMod 8) = (5 : ℕ) from rfl, show (u₇ : ZMod 8) = (7 : ℕ) from rfl,
    show ((1 : ℕ) : ZMod 8).val = 1 by decide, show ((3 : ℕ) : ZMod 8).val = 3 by decide,
    show ((5 : ℕ) : ZMod 8).val = 5 by decide, show ((7 : ℕ) : ZMod 8).val = 7 by decide,
    hsum_rhs, hx2]
  rcases hA with rfl | rfl
  · have hc1 : corrCoeff 1 1 1 s₁ = (1 - x) * (1 - x)⁻¹ := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_one, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_one_two,
        ite_eq_right (by decide : ((1 : ℕ) : ZMod 8) ≠ -(1 : ZMod 8)),
        ite_eq_right (by decide : ((1 : ℕ) : ZMod 8) ≠ -(1 : ZMod 8) + 4), hk1]
      simp [x]
    have hc3 : corrCoeff 3 1 1 s₁ = (1 + x + 2 * x ^ 2) * (1 + x)⁻¹ := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_one, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_one_two,
        ite_eq_right (by decide : ((3 : ℕ) : ZMod 8) ≠ -(1 : ZMod 8)),
        ite_eq_left (by decide : ((3 : ℕ) : ZMod 8) = -(1 : ZMod 8) + 4), hk3]
      simp [x]
    have hc5 : corrCoeff 5 1 1 s₁ = (1 + x) * (1 + x)⁻¹ := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_one, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_one_two,
        ite_eq_right (by decide : ((5 : ℕ) : ZMod 8) ≠ -(1 : ZMod 8)),
        ite_eq_right (by decide : ((5 : ℕ) : ZMod 8) ≠ -(1 : ZMod 8) + 4), hk5]
      simp [x]
    have hc7 : corrCoeff 7 1 1 s₁ = (2 * x ^ 2 - x + 1) * (1 - x)⁻¹ := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_one, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_one_two,
        ite_eq_left (by decide : ((7 : ℕ) : ZMod 8) = -(1 : ZMod 8)), hk7]
      simp [x]
    rw [hc1, hc3, hc5, hc7]
    simp only [wCoeff, ite_true]
    field_simp [h1mx, h1px]
    ring
  · have hc1 : corrCoeff 1 4 1 s₁ = 0 := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_four, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_four_two,
        ite_eq_right (by decide : ((1 : ℕ) : ZMod 4) ≠ -(1 : ZMod 4)), zero_mul]
    have hc3 : corrCoeff 3 4 1 s₁ = 2 * (1 + x)⁻¹ := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_four, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_four_two,
        ite_eq_left (by decide : ((3 : ℕ) : ZMod 4) = -(1 : ZMod 4)), hk3]
      simp [x]
    have hc5 : corrCoeff 5 4 1 s₁ = 0 := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_four, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_four_two,
        ite_eq_right (by decide : ((5 : ℕ) : ZMod 4) ≠ -(1 : ZMod 4)), zero_mul]
    have hc7 : corrCoeff 7 4 1 s₁ = 2 * (1 - x)⁻¹ := by
      rw [corrCoeff_def, bOddCorr_one, aCoeffOdd_four, mul_one, mul_one, dyadicCorr_def,
        ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), gammaFactor_four_two,
        ite_eq_left (by decide : ((7 : ℕ) : ZMod 4) = -(1 : ZMod 4)), hk7]
      simp [x]
    rw [hc1, hc3, hc5, hc7]
    simp only [wCoeff, ite_eq_right (by norm_num : (4 : ℤ) ≠ 1)]
    field_simp [h1mx, h1px]
    ring

/-- The nontrivial quadratic Dirichlet character `χ₄` modulo `4` with values in `ℂ`. -/
noncomputable def χ₄Mod4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The nontrivial quadratic character `χ₄` lifted to modulus `8`. -/
noncomputable def χ₄Mod8 : DirichletCharacter ℂ 8 :=
  DirichletCharacter.changeLevel (by decide : 4 ∣ 8) χ₄Mod4

/-- Definitional unfolding of `χ₄Mod8`. -/
theorem χ₄Mod8_def :
    χ₄Mod8 = DirichletCharacter.changeLevel (by decide : 4 ∣ 8) χ₄Mod4 := by
  rw [χ₄Mod8]

/-- Evaluation of `χ₄Mod4` on natural numbers. -/
theorem χ₄Mod4_natCast (n : ℕ) : χ₄Mod4 n = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  rw [χ₄Mod4, MulChar.ringHomComp_apply, eq_intCast]

/-- `χ₄Mod4` is non-principal. -/
theorem χ₄Mod4_ne_one : χ₄Mod4 ≠ 1 := by
  intro h
  have hev := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ (3 : ℕ)) h
  have h3 : χ₄Mod4 (3 : ℕ) = -1 := by
    rw [χ₄Mod4_natCast, ZMod.χ₄_nat_three_mod_four (by decide)]
    norm_num
  have hu3 : IsUnit ((3 : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
  rw [h3, MulChar.one_apply hu3] at hev
  norm_num at hev

private lemma χ₄Mod8_eval_three : χ₄Mod8 ((3 : ℕ) : ZMod 8) = -1 := by
  have hcop : IsCoprime ((3 : ℕ) : ℤ) ((8 : ℕ) : ℤ) := ⟨3, -1, by norm_num⟩
  rw [χ₄Mod8, ← Int.cast_natCast 3,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₄Mod4 (by decide : 4 ∣ 8) hcop,
    Int.cast_natCast, χ₄Mod4_natCast, ZMod.χ₄_nat_three_mod_four (by decide)]
  norm_num

private lemma χ₄Mod8_eval_seven : χ₄Mod8 ((7 : ℕ) : ZMod 8) = -1 := by
  have hcop : IsCoprime ((7 : ℕ) : ℤ) ((8 : ℕ) : ℤ) := ⟨-1, 1, by norm_num⟩
  rw [χ₄Mod8, ← Int.cast_natCast 7,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₄Mod4 (by decide : 4 ∣ 8) hcop,
    Int.cast_natCast, χ₄Mod4_natCast, ZMod.χ₄_nat_three_mod_four (by decide)]
  norm_num

private lemma χ₄Mod8_ne_one : χ₄Mod8 ≠ 1 := by
  intro h
  have hev := congrArg (fun χ : DirichletCharacter ℂ 8 ↦ χ ((3 : ℕ) : ZMod 8)) h
  have hu : IsUnit ((3 : ℕ) : ZMod 8) := (ZMod.isUnit_iff_coprime 3 8).mpr (by decide)
  rw [χ₄Mod8_eval_three, MulChar.one_apply hu] at hev
  norm_num at hev

private lemma dirichletChar_mod8_vals (χ : DirichletCharacter ℂ 8) :
    χ ((1 : ℕ) : ZMod 8) = 1 ∧
      (χ ((3 : ℕ) : ZMod 8) = 1 ∨ χ ((3 : ℕ) : ZMod 8) = -1) ∧
      (χ ((7 : ℕ) : ZMod 8) = 1 ∨ χ ((7 : ℕ) : ZMod 8) = -1) ∧
      χ ((5 : ℕ) : ZMod 8) = χ ((3 : ℕ) : ZMod 8) * χ ((7 : ℕ) : ZMod 8) := by
  have h1 : χ ((1 : ℕ) : ZMod 8) = 1 := by
    simpa only [Nat.cast_one] using map_one χ
  have h3sq : χ ((3 : ℕ) : ZMod 8) ^ 2 = 1 := by
    rw [sq, ← map_mul, show ((3 : ℕ) : ZMod 8) * ((3 : ℕ) : ZMod 8) = 1 by decide, map_one]
  have h7sq : χ ((7 : ℕ) : ZMod 8) ^ 2 = 1 := by
    rw [sq, ← map_mul, show ((7 : ℕ) : ZMod 8) * ((7 : ℕ) : ZMod 8) = 1 by decide, map_one]
  have h5 : χ ((5 : ℕ) : ZMod 8) = χ ((3 : ℕ) : ZMod 8) * χ ((7 : ℕ) : ZMod 8) := by
    rw [← map_mul, show ((3 : ℕ) : ZMod 8) * ((7 : ℕ) : ZMod 8) = ((5 : ℕ) : ZMod 8) by decide]
  exact ⟨h1, sq_eq_one_iff.mp h3sq, sq_eq_one_iff.mp h7sq, h5⟩

private lemma dirichletChar_mod8_ext {χ₁ χ₂ : DirichletCharacter ℂ 8}
    (h3 : χ₁ ((3 : ℕ) : ZMod 8) = χ₂ ((3 : ℕ) : ZMod 8))
    (h7 : χ₁ ((7 : ℕ) : ZMod 8) = χ₂ ((7 : ℕ) : ZMod 8)) : χ₁ = χ₂ := by
  ext x
  have hx : x ∈ ({u₁, u₃, u₅, u₇} : Finset (ZMod 8)ˣ) := by
    rw [← zmod8_units_univ]; exact Finset.mem_univ x
  have h5_1 := (dirichletChar_mod8_vals χ₁).2.2.2
  have h5_2 := (dirichletChar_mod8_vals χ₂).2.2.2
  rcases Finset.mem_insert.mp hx with rfl | hx
  · change χ₁ (1 : ZMod 8) = χ₂ (1 : ZMod 8); rw [map_one, map_one]
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h3
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · change χ₁ ((5 : ℕ) : ZMod 8) = χ₂ ((5 : ℕ) : ZMod 8)
        rw [h5_1, h5_2, h3, h7]
      · rw [Finset.mem_singleton] at hx; subst hx; exact h7

/-- For `A = 1`, the `m = 0` weight `wCoeff 1 χ 0` detects the principal character modulo `8`. -/
theorem wCoeff_one_zero (χ : DirichletCharacter ℂ 8) :
    wCoeff 1 χ 0 = by classical exact if χ = 1 then 1 else 0 := by
  classical
  obtain ⟨h1, h3, h7, h5⟩ := dirichletChar_mod8_vals χ
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h7 h5
  dsimp only [wCoeff]
  rw [ite_eq_left rfl]
  rcases h3 with h3p | h3n <;> rcases h7 with h7p | h7n
  · have hχ : χ = 1 := dirichletChar_mod8_ext
      (by simp only [Nat.cast_ofNat]; rw [h3p]
          exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide))).symm)
      (by simp only [Nat.cast_ofNat]; rw [h7p]
          exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 8).mpr (by decide))).symm)
    rw [ite_eq_left hχ, h1, h5, h3p, h7p]
    norm_num
  · have hne : χ ≠ 1 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ (7 : ZMod 8)) h
      rw [h7n, show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by simp,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 8).mpr (by decide))] at this
      norm_num at this
    rw [ite_eq_right hne, h1, h5, h3p, h7n]
    norm_num
  · have hne : χ ≠ 1 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ (3 : ZMod 8)) h
      rw [h3n, show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by simp,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide))] at this
      norm_num at this
    rw [ite_eq_right hne, h1, h5, h3n, h7p]
    norm_num
  · have hne : χ ≠ 1 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ (3 : ZMod 8)) h
      rw [h3n, show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by simp,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide))] at this
      norm_num at this
    rw [ite_eq_right hne, h1, h5, h3n, h7n]
    norm_num

/-- For `A = 4`, `wCoeff 4 χ 0` equals `(if χ = 1 then 1 else 0) - (if χ = χ₄Mod8 then 1 else 0)`.
-/
theorem wCoeff_four_zero (χ : DirichletCharacter ℂ 8) :
    wCoeff 4 χ 0 =
      by classical exact (if χ = 1 then 1 else 0) - (if χ = χ₄Mod8 then 1 else 0) := by
  classical
  obtain ⟨_, h3, h7, _⟩ := dirichletChar_mod8_vals χ
  simp only [Nat.cast_ofNat] at h3 h7
  dsimp only [wCoeff]
  rw [ite_eq_right (by norm_num : (4 : ℤ) ≠ 1)]
  rcases h3 with h3p | h3n <;> rcases h7 with h7p | h7n
  · have hχ1 : χ = 1 := dirichletChar_mod8_ext
      (by simp only [Nat.cast_ofNat]; rw [h3p]
          exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide))).symm)
      (by simp only [Nat.cast_ofNat]; rw [h7p]
          exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 8).mpr (by decide))).symm)
    rw [ite_eq_left hχ1, ite_eq_right (hχ1 ▸ χ₄Mod8_ne_one.symm), h3p, h7p]
    norm_num
  · have hne1 : χ ≠ 1 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ (7 : ZMod 8)) h
      rw [h7n, show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by simp,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 8).mpr (by decide))] at this
      norm_num at this
    have hne4 : χ ≠ χ₄Mod8 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ ((3 : ℕ) : ZMod 8)) h
      simp only [Nat.cast_ofNat] at this
      rw [h3p, show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by simp, χ₄Mod8_eval_three] at this
      norm_num at this
    rw [ite_eq_right hne1, ite_eq_right hne4, h3p, h7n]
    norm_num
  · have hne1 : χ ≠ 1 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ (3 : ZMod 8)) h
      rw [h3n, show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by simp,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide))] at this
      norm_num at this
    have hne4 : χ ≠ χ₄Mod8 := fun h ↦ by
      have := congrArg (fun φ : DirichletCharacter ℂ 8 ↦ φ ((7 : ℕ) : ZMod 8)) h
      simp only [Nat.cast_ofNat] at this
      rw [h7p, show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by simp, χ₄Mod8_eval_seven] at this
      norm_num at this
    rw [ite_eq_right hne1, ite_eq_right hne4, h3n, h7p]
    norm_num
  · have hχ4 : χ = χ₄Mod8 := dirichletChar_mod8_ext
      (by simp only [Nat.cast_ofNat]; rw [h3n, show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by simp,
            χ₄Mod8_eval_three])
      (by simp only [Nat.cast_ofNat]; rw [h7n, show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by simp,
            χ₄Mod8_eval_seven])
    rw [ite_eq_right (hχ4 ▸ χ₄Mod8_ne_one), ite_eq_left hχ4, h3n, h7n]
    norm_num

/-! ### 2. Residue Limit of `oddKTerm` Along `z₀ + σ` (`σ → 0⁺`) via Dominated Convergence -/

/-- Odd-`k` residue coefficient at `z₀ = imagPolePoint p₀`, supported on odd `k` divisible by `p₀`.
-/
noncomputable def oddKResCoeff (χ : DirichletCharacter ℂ 8) (k p₀ : ℕ) (z₀ : ℂ) : ℂ :=
  if hk : Odd k ∧ p₀ ∣ k then
    let _ : NeZero (8 * k) := ⟨mul_ne_zero (by decide) hk.1.pos.ne'⟩
    (jacobiSym (-1) k : ℂ) * (twistChar χ k hk.1).LFunction z₀ /
      ∏ q ∈ k.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * z₀))
  else 0

/-- Definitional unfolding of `oddKResCoeff`. -/
theorem oddKResCoeff_def (χ : DirichletCharacter ℂ 8) (k p₀ : ℕ) (z₀ : ℂ) :
    oddKResCoeff χ k p₀ z₀ =
      if hk : Odd k ∧ p₀ ∣ k then
        let _ : NeZero (8 * k) := ⟨mul_ne_zero (by decide) hk.1.pos.ne'⟩
        (jacobiSym (-1) k : ℂ) * (twistChar χ k hk.1).LFunction z₀ /
          ∏ q ∈ k.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * z₀))
      else 0 := by
  rw [oddKResCoeff]

/-- Evaluation `(p₀ : ℂ) ^ (-imagPolePoint p₀) = -1` for primes `p₀`. -/
theorem prime_cpow_neg_imagPolePoint {p₀ : ℕ} (hp₀ : p₀.Prime) :
    (p₀ : ℂ) ^ (-imagPolePoint p₀) = -1 := by
  have hp₀_pos : (0 : ℝ) < p₀ := Nat.cast_pos.mpr hp₀.pos
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp₀.ne_zero),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hp₀_pos.le, imagPolePoint_def]
  have harg : (Real.log p₀ : ℂ) * -(Complex.I * ((Real.pi / Real.log p₀ : ℝ) : ℂ)) =
      ((-Real.pi : ℝ) : ℂ) * Complex.I := by
    have hcancel : (Real.log p₀ : ℂ) * ((Real.pi : ℂ) / (Real.log p₀ : ℂ)) = (Real.pi : ℂ) :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlog_pos.ne')
    rw [Complex.ofReal_div, Complex.ofReal_neg]
    linear_combination -Complex.I * hcancel
  rw [harg, Complex.exp_ofReal_mul_I]
  simp

private lemma prime_cpow_neg_two_add_imagPolePoint {p₀ : ℕ} (hp₀ : p₀.Prime) (σ : ℝ) :
    (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ))) =
      ((Real.exp (-2 * Real.log p₀ * σ) : ℝ) : ℂ) := by
  have hp₀_pos : (0 : ℝ) < p₀ := Nat.cast_pos.mpr hp₀.pos
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp₀.ne_zero),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hp₀_pos.le, imagPolePoint_def]
  have harg : (Real.log p₀ : ℂ) *
      (-2 * (Complex.I * ((Real.pi / Real.log p₀ : ℝ) : ℂ) + (σ : ℂ))) =
      ((-2 * Real.log p₀ * σ : ℝ) : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcancel : (Real.log p₀ : ℂ) * ((Real.pi : ℂ) / (Real.log p₀ : ℂ)) = (Real.pi : ℂ) :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlog_pos.ne')
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination -2 * Complex.I * hcancel
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp]

private lemma norm_sigma_div_one_sub_prime_cpow_le {p₀ : ℕ} (hp₀ : p₀.Prime)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ‖(σ : ℂ) / (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ))))‖ ≤
      (p₀ : ℝ) / (2 * Real.log p₀) := by
  have hp₀_pos : (0 : ℝ) < p₀ := Nat.cast_pos.mpr hp₀.pos
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  let t : ℝ := 2 * Real.log p₀ * σ
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ Real.log p₀ := by dsimp [t]; nlinarith
  have hexp_t : Real.exp t ≤ (p₀ : ℝ) := by
    calc Real.exp t ≤ Real.exp (Real.log p₀) := Real.exp_le_exp.mpr ht_le
      _ = (p₀ : ℝ) := Real.exp_log hp₀_pos
  have hadd : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have h1mex : t / (p₀ : ℝ) ≤ 1 - Real.exp (-t) := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    calc t / (p₀ : ℝ) ≤ t / Real.exp t := div_le_div_of_nonneg_left ht_pos.le hexp_pos hexp_t
      _ ≤ (Real.exp t - 1) / Real.exp t := div_le_div_of_nonneg_right hadd hexp_pos.le
      _ = 1 - (Real.exp t)⁻¹ := by field_simp [hexp_pos.ne']
  have h1mex_pos : 0 < 1 - Real.exp (-t) := lt_of_lt_of_le (by positivity) h1mex
  have ht_eq : (-2 * Real.log p₀ * σ : ℝ) = -t := by dsimp [t]; ring
  rw [prime_cpow_neg_two_add_imagPolePoint hp₀ σ, ht_eq]
  have hcast : (σ : ℂ) / (1 - ((Real.exp (-t) : ℝ) : ℂ)) =
      ((σ / (1 - Real.exp (-t)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hσ0 h1mex_pos)]
  calc σ / (1 - Real.exp (-t))
      ≤ σ / (t / (p₀ : ℝ)) := div_le_div_of_nonneg_left hσ0.le (by positivity) h1mex
    _ = (p₀ : ℝ) / (2 * Real.log p₀) := by
        dsimp [t]; field_simp [hlog_pos.ne', hσ0.ne']

private lemma tendsto_sigma_div_one_sub_prime_cpow {p₀ : ℕ} (hp₀ : p₀.Prime) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) / (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))))
      (𝓝[>] 0) (𝓝 ((2 * Real.log p₀ : ℂ)⁻¹)) := by
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  let φ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-2 * Real.log p₀ * u)
  have hlin : HasDerivAt (fun u : ℝ ↦ -2 * Real.log p₀ * u) (-2 * Real.log p₀) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * Real.log p₀)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * Real.log p₀ * u))
      (Real.exp (-2 * Real.log p₀ * 0) * (-2 * Real.log p₀)) 0 :=
    HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_exp _) hlin
  have hderiv : HasDerivAt φ (2 * Real.log p₀) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp using 1
    simp
  have hslope := hderiv.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) fun σ (hσ : σ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hσ)
  have hinv := hslope.inv₀ (by positivity : (2 * Real.log p₀ : ℝ) ≠ 0)
  have hreal : Tendsto (fun σ : ℝ ↦ σ / (1 - Real.exp (-2 * Real.log p₀ * σ)))
      (𝓝[>] 0) (𝓝 ((2 * Real.log p₀)⁻¹)) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ _
    dsimp only [φ]
    rw [zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul, mul_inv_rev,
      inv_inv, div_eq_mul_inv, mul_comm]
  have hC : Tendsto (fun σ : ℝ ↦ ((σ / (1 - Real.exp (-2 * Real.log p₀ * σ)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((2 * Real.log p₀ : ℂ)⁻¹)) := by
    have hC' : Tendsto (fun σ : ℝ ↦ ((σ / (1 - Real.exp (-2 * Real.log p₀ * σ)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((2 * Real.log p₀)⁻¹ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using hC'
  refine hC.congr' (Eventually.of_forall fun σ ↦ ?_)
  dsimp only
  rw [prime_cpow_neg_two_add_imagPolePoint hp₀ σ]
  push_cast
  rfl

private lemma norm_prod_erase_one_sub_prime_cpow_inv_le {k p₀ : ℕ} (hk : Odd k)
    (_hp₀5 : 5 < p₀) (hp₀ : p₀.Prime) {A_ω : ℝ} (_hA_ω_pos : 0 < A_ω)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ)) (σ : ℝ) :
    ‖(∏ q ∈ k.primeFactors.erase p₀,
        (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))))⁻¹‖ ≤
      A_ω * (k : ℝ) ^ (5 / 2 : ℝ) := by
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have hlog1 : 0 < 1 + Real.log p₀ := by linarith
  have hk_ne : k ≠ 0 := hk.pos.ne'
  rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  have hterm : ∀ q ∈ k.primeFactors.erase p₀,
      ‖1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))‖⁻¹ ≤
        (q : ℝ) ^ (2 : ℕ) * (4 * (1 + Real.log p₀)) := fun q hq ↦ by
    obtain ⟨hqne, hqk⟩ := Finset.mem_erase.mp hq
    have hq_prime := Nat.prime_of_mem_primeFactors hqk
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
    have hlow := one_div_four_sq_le_norm_one_sub_prime_cpow_neg_two hq_prime hp₀ hqne σ
    have hlow_eq : 1 / (4 * (q : ℝ) ^ 2 * (1 + Real.log p₀)) ≤
        ‖1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))‖ := by
      have hz : (imagPolePoint p₀ + (σ : ℂ)) =
          (σ : ℂ) + Complex.I * ((Real.pi / Real.log p₀ : ℝ) : ℂ) := by
        rw [imagPolePoint_def]; ring
      simpa only [hz, Complex.ofReal_div] using hlow
    have hpos_low : 0 < 1 / (4 * (q : ℝ) ^ 2 * (1 + Real.log p₀)) := by positivity
    calc ‖1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))‖⁻¹
        ≤ (1 / (4 * (q : ℝ) ^ 2 * (1 + Real.log p₀)))⁻¹ := inv_anti₀ hpos_low hlow_eq
      _ = (q : ℝ) ^ (2 : ℕ) * (4 * (1 + Real.log p₀)) := by rw [one_div, inv_inv]; ring
  have hprod_q : (∏ q ∈ k.primeFactors.erase p₀, (q : ℝ) ^ (2 : ℕ)) ≤ (k : ℝ) ^ (2 : ℝ) := by
    have h1 : (∏ q ∈ k.primeFactors.erase p₀, q) ∣ k :=
      (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset p₀ k.primeFactors)).trans
        (Nat.prod_primeFactors_dvd k)
    have hle : ((∏ q ∈ k.primeFactors.erase p₀, q : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hk.pos h1
    calc ∏ q ∈ k.primeFactors.erase p₀, (q : ℝ) ^ (2 : ℕ)
        = (∏ q ∈ k.primeFactors.erase p₀, (q : ℝ)) ^ 2 :=
          Finset.prod_pow (k.primeFactors.erase p₀) 2 (fun q : ℕ ↦ (q : ℝ))
      _ ≤ (k : ℝ) ^ 2 := by
          have hnn : 0 ≤ ∏ q ∈ k.primeFactors.erase p₀, (q : ℝ) :=
            Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
          exact pow_le_pow_left₀ hnn (by simpa [Nat.cast_prod] using hle) 2
      _ = (k : ℝ) ^ (2 : ℝ) := (Real.rpow_two (k : ℝ)).symm
  have hcard : (k.primeFactors.erase p₀).card ≤ k.primeFactors.card :=
    Finset.card_le_card (Finset.erase_subset p₀ k.primeFactors)
  have hC1 : 1 ≤ 4 * (1 + Real.log p₀) := by linarith
  have hprod_c : (4 * (1 + Real.log p₀)) ^ (k.primeFactors.erase p₀).card ≤
      A_ω * (k : ℝ) ^ (1 / 2 : ℝ) :=
    (pow_le_pow_right₀ hC1 hcard).trans (hω_bd k hk_ne)
  calc ∏ q ∈ k.primeFactors.erase p₀, ‖1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))‖⁻¹
      ≤ ∏ q ∈ k.primeFactors.erase p₀, ((q : ℝ) ^ (2 : ℕ) * (4 * (1 + Real.log p₀))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    _ = (∏ q ∈ k.primeFactors.erase p₀, (q : ℝ) ^ (2 : ℕ)) *
          (4 * (1 + Real.log p₀)) ^ (k.primeFactors.erase p₀).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (k : ℝ) ^ (2 : ℝ) * (A_ω * (k : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hprod_q hprod_c (by positivity) (by positivity)
    _ = A_ω * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = A_ω * (k : ℝ) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hk.pos)]; congr 2; norm_num

/-- Polynomial-in-`k` upper bound for `oddKResCoeff χ k p₀ (imagPolePoint p₀)`. -/
theorem norm_oddKResCoeff_le {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (χ : DirichletCharacter ℂ 8) (k : ℕ) :
    ‖oddKResCoeff χ k p₀ (imagPolePoint p₀)‖ ≤
      (C_z * 8 ^ α * A_ω) * (k : ℝ) ^ (α + 5 / 2 : ℝ) := by
  dsimp only [oddKResCoeff]
  split_ifs with hk
  · let _ : NeZero (8 * k) := ⟨mul_ne_zero (by decide) hk.1.pos.ne'⟩
    have hjac : ‖(jacobiSym (-1) k : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (-1) k with h | h | h <;> simp [h]
    have hL : ‖(twistChar χ k hk.1).LFunction (imagPolePoint p₀)‖ ≤
        C_z * 8 ^ α * (k : ℝ) ^ α := by
      have h1 := hL_bd (8 * k) (twistChar χ k hk.1) 0 ⟨le_rfl, by norm_num⟩
      simp only [Complex.ofReal_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat] at h1
      rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg k), ← mul_assoc] at h1
    have hden := norm_prod_erase_one_sub_prime_cpow_inv_le hk.1 hp₀5 hp₀ hA_ω hω_bd 0
    simp only [Complex.ofReal_zero, add_zero] at hden
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1.pos
    rw [div_eq_mul_inv, norm_mul, norm_mul, mul_assoc]
    calc ‖(jacobiSym (-1) k : ℂ)‖ *
          (‖(twistChar χ k hk.1).LFunction (imagPolePoint p₀)‖ *
            ‖(∏ q ∈ k.primeFactors.erase p₀,
              (1 - (q : ℂ) ^ (-2 * imagPolePoint p₀)))⁻¹‖)
        ≤ 1 * ((C_z * 8 ^ α * (k : ℝ) ^ α) * (A_ω * (k : ℝ) ^ (5 / 2 : ℝ))) :=
          mul_le_mul hjac (mul_le_mul hL hden (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = (C_z * 8 ^ α * A_ω) * ((k : ℝ) ^ α * (k : ℝ) ^ (5 / 2 : ℝ)) := by ring
      _ = (C_z * 8 ^ α * A_ω) * (k : ℝ) ^ (α + 5 / 2 : ℝ) := by
          rw [← Real.rpow_add hk_pos]
  · rw [norm_zero]
    positivity

private lemma norm_sigma_mul_oddKTerm_le {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (χ : DirichletCharacter ℂ 8) (k : { k : ℕ // Odd k }) (s₁ : ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ‖(σ : ℂ) * oddKTerm χ k (↑s₁, imagPolePoint p₀ + ↑σ)‖ ≤
      (max (1 / 2) ((p₀ : ℝ) / (2 * Real.log p₀)) * (C_z * 8 ^ α * A_ω)) *
        (k.1 : ℝ) ^ (α + 5 / 2 - s₁) := by
  let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
  have hk_pos : (0 : ℝ) < k.1 := Nat.cast_pos.mpr k.2.pos
  have hjac : ‖(jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)‖ ≤ (k.1 : ℝ) ^ (-s₁) := by
    have h1 : ‖(jacobiSym (-1) k.1 : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (-1) k.1 with h | h | h <;> simp [h]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos k.2.pos, div_eq_mul_inv,
      ← Real.rpow_neg hk_pos.le]
    simpa only [Complex.ofReal_re, one_mul] using
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hk_pos.le _)
  have hL : ‖(twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ)‖ ≤
      C_z * 8 ^ α * (k.1 : ℝ) ^ α := by
    have h1 := hL_bd (8 * k.1) (twistChar χ k.1 k.2) σ ⟨hσ0.le, hσ1.le⟩
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h1
    rwa [Real.mul_rpow (by norm_num) hk_pos.le, ← mul_assoc] at h1
  have hden := norm_prod_erase_one_sub_prime_cpow_inv_le k.2 hp₀5 hp₀ hA_ω hω_bd σ
  let M_σ : ℝ := max (1 / 2) ((p₀ : ℝ) / (2 * Real.log p₀))
  have hM_σ : 0 ≤ M_σ := le_trans (by norm_num) (le_max_left _ _)
  by_cases hp₀k : p₀ ∣ k.1
  · have hp₀_mem : p₀ ∈ k.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀k, k.2.pos.ne'⟩
    have hprod_split :
        ∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) =
          (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) *
            ∏ q ∈ k.1.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) :=
      (Finset.mul_prod_erase k.1.primeFactors
        (fun q ↦ 1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) hp₀_mem).symm
    have hsplit : (σ : ℂ) * oddKTerm χ k (↑s₁, imagPolePoint p₀ + ↑σ) =
        ((σ : ℂ) / (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ)))) *
          (((jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)) *
            ((twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ) *
              (∏ q ∈ k.1.primeFactors.erase p₀,
                (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))))⁻¹)) := by
      rw [oddKTerm_def]
      dsimp only
      rw [div_eq_mul_inv (a := (twistChar χ k.1 k.2).LFunction _), hprod_split, mul_inv]
      ring
    have hσ_bd : ‖(σ : ℂ) / (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ)))‖ ≤ M_σ :=
      (norm_sigma_div_one_sub_prime_cpow_le hp₀ hσ0 hσ1).trans (le_max_right _ _)
    rw [hsplit, norm_mul, norm_mul, norm_mul]
    calc ‖(σ : ℂ) / (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ)))‖ *
          (‖(jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)‖ *
            (‖(twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ)‖ *
              ‖(∏ q ∈ k.1.primeFactors.erase p₀,
                (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))))⁻¹‖))
        ≤ M_σ * ((k.1 : ℝ) ^ (-s₁) *
            ((C_z * 8 ^ α * (k.1 : ℝ) ^ α) * (A_ω * (k.1 : ℝ) ^ (5 / 2 : ℝ)))) :=
          mul_le_mul hσ_bd (mul_le_mul hjac (mul_le_mul hL hden (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)) (by positivity) hM_σ
      _ = (M_σ * (C_z * 8 ^ α * A_ω)) *
            ((k.1 : ℝ) ^ (-s₁) * ((k.1 : ℝ) ^ α * (k.1 : ℝ) ^ (5 / 2 : ℝ))) := by ring
      _ = (M_σ * (C_z * 8 ^ α * A_ω)) * (k.1 : ℝ) ^ (α + 5 / 2 - s₁) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 2; ring
  · have herase_eq : k.1.primeFactors.erase p₀ = k.1.primeFactors :=
      Finset.erase_eq_of_notMem fun h ↦ hp₀k (Nat.dvd_of_mem_primeFactors h)
    rw [herase_eq] at hden
    have hσ_bd : ‖(σ : ℂ)‖ ≤ M_σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
      exact hσ1.le.trans (le_max_left _ _)
    rw [oddKTerm_def]
    dsimp only
    rw [div_eq_mul_inv (a := (twistChar χ k.1 k.2).LFunction _), norm_mul, norm_mul, norm_mul]
    calc ‖(σ : ℂ)‖ * (‖(jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)‖ *
          (‖(twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ)‖ *
            ‖(∏ q ∈ k.1.primeFactors,
              (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))))⁻¹‖))
        ≤ M_σ * ((k.1 : ℝ) ^ (-s₁) *
            ((C_z * 8 ^ α * (k.1 : ℝ) ^ α) * (A_ω * (k.1 : ℝ) ^ (5 / 2 : ℝ)))) :=
          mul_le_mul hσ_bd (mul_le_mul hjac (mul_le_mul hL hden (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)) (by positivity) hM_σ
      _ = (M_σ * (C_z * 8 ^ α * A_ω)) *
            ((k.1 : ℝ) ^ (-s₁) * ((k.1 : ℝ) ^ α * (k.1 : ℝ) ^ (5 / 2 : ℝ))) := by ring
      _ = (M_σ * (C_z * 8 ^ α * A_ω)) * (k.1 : ℝ) ^ (α + 5 / 2 - s₁) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 2; ring

private lemma tendsto_finset_prod_local {ι : Type*} (S : Finset ι) {α : Type*}
    {l : Filter α} (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ S, f i x) l (𝓝 (∏ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s has ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hmul.congr' (Eventually.of_forall fun x ↦ (Finset.prod_insert has).symm)
      |>.trans_eq (by rw [Finset.prod_insert has])

private lemma tendsto_prod_erase_one_sub_prime_cpow {k p₀ : ℕ} (hp₀ : p₀.Prime)
    {z₀ : ℂ} (hz₀_eq : z₀ = imagPolePoint p₀) :
    Tendsto (fun σ : ℝ ↦ ∏ q ∈ k.primeFactors.erase p₀,
        (1 - (q : ℂ) ^ (-2 * (z₀ + (σ : ℂ))))) (𝓝[>] 0)
      (𝓝 (∏ q ∈ k.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * z₀)))) ∧
      (∏ q ∈ k.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * z₀))) ≠ 0 := by
  subst hz₀_eq
  refine ⟨tendsto_finset_prod_local _ _ _ fun q hq ↦ ?_,
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_⟩
  · have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    have hcont : Continuous (fun σ : ℝ ↦
        1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + (σ : ℂ)))) :=
      continuous_const.sub ((continuous_const.mul (continuous_const.add
        Complex.continuous_ofReal)).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq_prime.ne_zero)))
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Complex.ofReal_zero, add_zero] using h0
  · obtain ⟨hqne, hqk⟩ := Finset.mem_erase.mp hq
    have hq_prime := Nat.prime_of_mem_primeFactors hqk
    have hlow := one_div_four_sq_le_norm_one_sub_prime_cpow_neg_two hq_prime hp₀ hqne 0
    have hlog_pos : 0 < 1 + Real.log p₀ := by
      linarith [Real.log_pos (by exact_mod_cast hp₀.one_lt : (1 : ℝ) < p₀)]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
    have hpos : (0 : ℝ) < 1 / (4 * (q : ℝ) ^ 2 * (1 + Real.log p₀)) := by positivity
    have hnorm : 0 < ‖1 - (q : ℂ) ^ (-2 * imagPolePoint p₀)‖ := by
      rw [imagPolePoint_def, Complex.ofReal_div]
      simpa only [zero_add, Complex.ofReal_zero] using lt_of_lt_of_le hpos hlow
    exact norm_pos_iff.mp hnorm

private lemma tendsto_sigma_mul_oddKTerm {p₀ : ℕ} (hp₀ : p₀.Prime)
    (χ : DirichletCharacter ℂ 8) (k : { k : ℕ // Odd k }) (s₁ : ℝ) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) * oddKTerm χ k (↑s₁, imagPolePoint p₀ + ↑σ))
      (𝓝[>] 0)
      (𝓝 ((2 * Real.log p₀ : ℂ)⁻¹ *
        (oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) / (k.1 : ℂ) ^ (s₁ : ℂ)))) := by
  let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
  have hz₀_ne1 : imagPolePoint p₀ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    rw [imagPolePoint_re, Complex.one_re] at this
    norm_num at this
  have hL_tend : Tendsto (fun σ : ℝ ↦ (twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ))
      (𝓝[>] 0) (𝓝 ((twistChar χ k.1 k.2).LFunction (imagPolePoint p₀))) := by
    have hadd : ContinuousAt (fun σ : ℝ ↦ imagPolePoint p₀ + (σ : ℂ)) 0 :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    have hL_at : ContinuousAt (twistChar χ k.1 k.2).LFunction (imagPolePoint p₀) :=
      (DirichletCharacter.differentiableAt_LFunction _ (imagPolePoint p₀)
        (Or.inl hz₀_ne1)).continuousAt
    have hL_at' : ContinuousAt (twistChar χ k.1 k.2).LFunction
        (imagPolePoint p₀ + ((0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_zero, add_zero] using hL_at
    have hcont : ContinuousAt
        (fun σ : ℝ ↦ (twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ)) 0 :=
      ContinuousAt.comp (g := (twistChar χ k.1 k.2).LFunction)
        (f := fun σ : ℝ ↦ imagPolePoint p₀ + (σ : ℂ)) hL_at' hadd
    simpa only [Complex.ofReal_zero, add_zero] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨hden_tend, hden_ne⟩ := tendsto_prod_erase_one_sub_prime_cpow (k := k.1) hp₀ rfl
  by_cases hp₀k : p₀ ∣ k.1
  · have hp₀_mem : p₀ ∈ k.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀k, k.2.pos.ne'⟩
    have hprod_split : ∀ σ : ℝ,
        ∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) =
          (1 - (p₀ : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) *
            ∏ q ∈ k.1.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) :=
      fun σ ↦ (Finset.mul_prod_erase k.1.primeFactors
        (fun q ↦ 1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ))) hp₀_mem).symm
    have hslope := tendsto_sigma_div_one_sub_prime_cpow hp₀
    have hrest : Tendsto (fun σ : ℝ ↦
        ((jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)) *
          ((twistChar χ k.1 k.2).LFunction (imagPolePoint p₀ + ↑σ) /
            ∏ q ∈ k.1.primeFactors.erase p₀, (1 - (q : ℂ) ^ (-2 * (imagPolePoint p₀ + ↑σ)))))
        (𝓝[>] 0)
        (𝓝 (oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) / (k.1 : ℂ) ^ (s₁ : ℂ))) := by
      let c : ℂ := (jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)
      have hdiv := (tendsto_const_nhds (x := c)).mul (hL_tend.div hden_tend hden_ne)
      refine hdiv.trans_eq ?_
      rw [oddKResCoeff, dite_eq_left ⟨k.2, hp₀k⟩]
      dsimp only [c]
      ring
    refine (hslope.mul hrest).congr' (Eventually.of_forall fun σ ↦ ?_)
    dsimp only
    rw [oddKTerm_def]
    dsimp only
    rw [hprod_split σ]
    simp_rw [div_eq_mul_inv]
    rw [mul_inv]
    ring
  · have herase : k.1.primeFactors.erase p₀ = k.1.primeFactors :=
      Finset.erase_eq_of_notMem fun h ↦ hp₀k (Nat.dvd_of_mem_primeFactors h)
    rw [herase] at hden_tend hden_ne
    have hσ_tend : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    let c : ℂ := (jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ (s₁ : ℂ)
    have hterm_tend := hσ_tend.mul
      ((tendsto_const_nhds (x := c)).mul (hL_tend.div hden_tend hden_ne))
    have hzero : oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) = 0 := by
      rw [oddKResCoeff, dite_eq_right (fun h ↦ hp₀k h.2)]
    rw [hzero, zero_div, mul_zero]
    rw [zero_mul] at hterm_tend
    refine hterm_tend.congr' (Eventually.of_forall fun σ ↦ ?_)
    simp only [Pi.div_apply]
    dsimp only [c]
    rw [oddKTerm_def]

/-- Dominated convergence limit as `σ → 0⁺` for `σ * ∑' k, oddKTerm χ k (s₁, z₀ + σ)` when
`s₁ > α + 4`. -/
theorem tendsto_sigma_mul_tsum_oddKTerm {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (χ : DirichletCharacter ℂ 8) {s₁ : ℝ} (hs₁ : α + 4 < s₁) :
    Tendsto (fun σ : ℝ ↦ ∑' k : { k : ℕ // Odd k },
        (σ : ℂ) * oddKTerm χ k (↑s₁, imagPolePoint p₀ + ↑σ))
      (𝓝[>] 0)
      (𝓝 (∑' k : { k : ℕ // Odd k },
        (2 * Real.log p₀ : ℂ)⁻¹ *
          (oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) / (k.1 : ℂ) ^ (s₁ : ℂ)))) := by
  let M_term : ℝ := max (1 / 2) ((p₀ : ℝ) / (2 * Real.log p₀)) * (C_z * 8 ^ α * A_ω)
  let bound : { k : ℕ // Odd k } → ℝ := fun k ↦ M_term * (k.1 : ℝ) ^ (α + 5 / 2 - s₁)
  have hsum : Summable bound := by
    have hs := (summable_odd_rpow_local (σ := s₁ - (α + 5 / 2)) (by linarith)).mul_left M_term
    refine hs.congr fun k ↦ ?_
    dsimp only [bound]
    congr 2
    ring
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun k ↦ tendsto_sigma_mul_oddKTerm hp₀ χ k s₁) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ k
  exact norm_sigma_mul_oddKTerm_le hp₀5 hp₀ hC_z hA_ω hL_bd hω_bd χ k s₁ hσ.1 hσ.2

end Papers.arxiv_2309_05861

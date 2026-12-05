module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2309_08762.ThreePlayerChain

/-!
# Explicit Moments of the Fair Three-Player Gambler's Ruin Duration

This module derives closed-form expressions for the first four binomial, raw, and central moments
of the duration `D(A, B, C)` of the fair three-player gambler's ruin (Arthur Engel's three-tower
peg transfer game) stopped when any player goes broke in `arXiv:2309.08762v1`, proved under
standard Lean axioms from the Markov chain and discrete maximum-principle uniqueness in
`ThreePlayerChain`.

## Main declarations

* `Papers.arxiv_2309_08762.threePlayerBinomMoment_one`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment_two`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment_three`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment_four`: closed-form binomial moments
  `f₁, ..., f₄` in terms of the elementary symmetric polynomials `e₁, e₂, e₃`.
* `Papers.arxiv_2309_08762.threePlayerRawMoment_one`,
  `Papers.arxiv_2309_08762.engel_ansatz_unique_coeff`: Arthur Engel's expected duration formula
  `E[D] = 3 A B C / (A + B + C)` and the undetermined-coefficient ansatz uniqueness (`k = 3`).
* `Papers.arxiv_2309_08762.threePlayerCentralMoment_two`,
  `Papers.arxiv_2309_08762.threePlayer_variance_eq`: the Bruss–Louchard–Turner / Stirzaker
  variance formula.
* `Papers.arxiv_2309_08762.threePlayerM3Poly`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_three`,
  `Papers.arxiv_2309_08762.erratum_threePlayerCentralMoment_three_printed_eq_three_mul`,
  `Papers.arxiv_2309_08762.erratum_threePlayerCentralMoment_three_printed_false`: repaired third
  central moment and explicit counterexample at `(1, 1, 2)` to the printed prefactor.
* `Papers.arxiv_2309_08762.threePlayerM4Poly`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_four`: exact fourth central moment.
* `Papers.arxiv_2309_08762.threePlayerRawMoment_one_diag`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_two_diag`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_two_diag_isBigO`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_three_diag`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_four_diag`: equal-capital specializations
  and asymptotic variance bound.

## Source correspondence

* `main.tex` lines 125–245 (Engel's expectation and ansatz,
  Bruss–Louchard–Turner / Stirzaker variance, third and fourth central moments), lines 310–338
  (binomial-moment recurrence and rational ansatz), and lines 388–395 (equal-capital mean and
  variance asymptotics).

## Formalization Notes

* `main.tex` line 178 prints the prefactor of `m₃(D)` as
  `3 A B C / (40 (A + B + C)^3)`, which is three times the true third central moment
  `A B C / (40 (A + B + C)^3) * threePlayerM3Poly A B C`. At `(1, 1, 2)`, the true value is `3 / 2`
  while the printed expression evaluates to `9 / 2`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2309_08762

/-! ### Elementary symmetric polynomials and the six-neighbor discrete Laplacian -/

section DiscreteLaplacian

private def sym1 (a b c : ℝ) : ℝ := a + b + c

private def sym2 (a b c : ℝ) : ℝ := a * b + b * c + c * a

private def sym3 (a b c : ℝ) : ℝ := a * b * c

private def stepAvg6 (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (F (a + 1) (b - 1) c + F (a - 1) (b + 1) c +
    F (a + 1) b (c - 1) + F (a - 1) b (c + 1) +
    F a (b + 1) (c - 1) + F a (b - 1) (c + 1))

private def stepDelta6 (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  F a b c - stepAvg6 F a b c

private lemma stepAvg6_eq_sub_stepDelta6 (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepAvg6 F a b c = F a b c - stepDelta6 F a b c := by
  dsimp only [stepDelta6]; ring

private lemma stepDelta6_add (F G : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ F x y z + G x y z) a b c =
      stepDelta6 F a b c + stepDelta6 G a b c := by
  dsimp only [stepDelta6, stepAvg6]; ring

private lemma stepDelta6_sub (F G : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ F x y z - G x y z) a b c =
      stepDelta6 F a b c - stepDelta6 G a b c := by
  dsimp only [stepDelta6, stepAvg6]; ring

private lemma stepDelta6_const_mul (r : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ r * F x y z) a b c = r * stepDelta6 F a b c := by
  dsimp only [stepDelta6, stepAvg6]; ring

private lemma stepAvg6_sym1_pow_mul (k : ℕ) (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepAvg6 (fun x y z ↦ sym1 x y z ^ k * F x y z) a b c =
      sym1 a b c ^ k * stepAvg6 F a b c := by
  dsimp only [stepAvg6, sym1]
  have h1 : a + 1 + (b - 1) + c = a + b + c := by ring
  have h2 : a - 1 + (b + 1) + c = a + b + c := by ring
  have h3 : a + 1 + b + (c - 1) = a + b + c := by ring
  have h4 : a - 1 + b + (c + 1) = a + b + c := by ring
  have h5 : a + (b + 1) + (c - 1) = a + b + c := by ring
  have h6 : a + (b - 1) + (c + 1) = a + b + c := by ring
  rw [h1, h2, h3, h4, h5, h6]; ring

private lemma stepDelta6_sym1_pow_mul (k : ℕ) (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym1 x y z ^ k * F x y z) a b c =
      sym1 a b c ^ k * stepDelta6 F a b c := by
  dsimp only [stepDelta6]
  rw [stepAvg6_sym1_pow_mul]; ring

private lemma stepDelta6_sym1_mul (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym1 x y z * F x y z) a b c =
      sym1 a b c * stepDelta6 F a b c := by
  simpa only [pow_one] using stepDelta6_sym1_pow_mul 1 F a b c

private lemma stepAvg6_sym1 (a b c : ℝ) :
    stepAvg6 sym1 a b c = sym1 a b c := by
  dsimp only [stepAvg6, sym1]; ring

private lemma stepDelta6_sym3 (a b c : ℝ) :
    stepDelta6 sym3 a b c = (1 / 3 : ℝ) * sym1 a b c := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym3]; ring

private lemma stepDelta6_sym3_mul_sym2 (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym3 x y z * sym2 x y z) a b c =
      4 * sym3 a b c - (1 / 3 : ℝ) * sym1 a b c := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym2, sym3]; ring

private lemma stepDelta6_sym3_mul_sym2_sq (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym3 x y z * sym2 x y z ^ 2) a b c =
      10 * sym2 a b c * sym3 a b c - (2 / 3 : ℝ) * sym1 a b c ^ 2 * sym3 a b c -
        (1 / 3 : ℝ) * sym1 a b c * sym2 a b c ^ 2 - 10 * sym3 a b c +
        (1 / 3 : ℝ) * sym1 a b c * sym2 a b c + (1 / 3 : ℝ) * sym1 a b c := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym2, sym3]; ring

private lemma stepDelta6_sym3_sq (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym3 x y z ^ 2) a b c =
      (8 / 3 : ℝ) * sym1 a b c * sym3 a b c - (2 / 3 : ℝ) * sym2 a b c ^ 2 +
        (2 / 3 : ℝ) * sym2 a b c - (1 / 3 : ℝ) * sym1 a b c ^ 2 := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym2, sym3]; ring

private lemma stepDelta6_sym3_mul_sym2_cube (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym3 x y z * sym2 x y z ^ 3) a b c =
      18 * sym2 a b c ^ 2 * sym3 a b c - 2 * sym1 a b c ^ 2 * sym2 a b c * sym3 a b c -
        (2 / 3 : ℝ) * sym1 a b c * sym2 a b c ^ 3 - 45 * sym2 a b c * sym3 a b c +
        5 * sym1 a b c ^ 2 * sym3 a b c + 3 * sym1 a b c * sym2 a b c ^ 2 -
        (1 / 3 : ℝ) * sym1 a b c ^ 3 * sym2 a b c + 19 * sym3 a b c -
        sym1 a b c * sym2 a b c - (1 / 3 : ℝ) * sym1 a b c := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym2, sym3]; ring

private lemma stepDelta6_sym3_sq_mul_sym2 (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym3 x y z ^ 2 * sym2 x y z) a b c =
      7 * sym3 a b c ^ 2 + 2 * sym1 a b c * sym2 a b c * sym3 a b c -
        (2 / 3 : ℝ) * sym2 a b c ^ 3 - (20 / 3 : ℝ) * sym1 a b c * sym3 a b c +
        (8 / 3 : ℝ) * sym2 a b c ^ 2 - (1 / 3 : ℝ) * sym1 a b c ^ 2 * sym2 a b c -
        (2 / 3 : ℝ) * sym2 a b c + (1 / 3 : ℝ) * sym1 a b c ^ 2 := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym2, sym3]; ring

private lemma stepDelta6_sym3_cube (a b c : ℝ) :
    stepDelta6 (fun x y z ↦ sym3 x y z ^ 3) a b c =
      7 * sym1 a b c * sym3 a b c ^ 2 - 2 * sym2 a b c ^ 2 * sym3 a b c +
        5 * sym2 a b c * sym3 a b c - 5 * sym1 a b c ^ 2 * sym3 a b c +
        sym1 a b c * sym2 a b c ^ 2 + sym3 a b c - sym1 a b c * sym2 a b c +
        (1 / 3 : ℝ) * sym1 a b c ^ 3 := by
  dsimp only [stepDelta6, stepAvg6, sym1, sym2, sym3]; ring

private lemma threePlayerBinomMoment_eq_of_delta6 {i : ℕ} (hi : 0 < i)
    (N M : ℝ → ℝ → ℝ → ℝ) (d : ℝ)
    (hbdry : ∀ a b c : ℕ, a = 0 ∨ b = 0 ∨ c = 0 → N a b c = 0)
    (hprev : ∀ a b c : ℕ, 0 < a + b + c →
      threePlayerBinomMoment a b c (i - 1) = M a b c / (d * ((a : ℝ) + b + c)))
    (hdelta : ∀ a b c : ℝ, stepDelta6 N a b c = stepAvg6 M a b c)
    (A B C : ℕ) :
    threePlayerBinomMoment A B C i = N A B C / (d * ((A : ℝ) + B + C)) := by
  symm
  refine threePlayerBinomMoment_unique hi
    (g := fun a b c ↦ N a b c / (d * ((a : ℝ) + b + c)))
    (fun a b c h ↦ by rw [hbdry a b c h, zero_div])
    (fun a b c ha hb hc ↦ ?_) A B C
  have h1 : 0 < (a + 1) + (b - 1) + c := by omega
  have h2 : 0 < (a - 1) + (b + 1) + c := by omega
  have h3 : 0 < (a + 1) + b + (c - 1) := by omega
  have h4 : 0 < (a - 1) + b + (c + 1) := by omega
  have h5 : 0 < a + (b + 1) + (c - 1) := by omega
  have h6 : 0 < a + (b - 1) + (c + 1) := by omega
  rw [hprev _ _ _ h1, hprev _ _ _ h2, hprev _ _ _ h3, hprev _ _ _ h4, hprev _ _ _ h5,
    hprev _ _ _ h6]
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
  have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
  simp only [Nat.cast_add, Nat.cast_one, ha1, hb1, hc1]
  have hs1 : (a : ℝ) + 1 + ((b : ℝ) - 1) + c = (a : ℝ) + b + c := by ring
  have hs2 : (a : ℝ) - 1 + ((b : ℝ) + 1) + c = (a : ℝ) + b + c := by ring
  have hs3 : (a : ℝ) + 1 + b + ((c : ℝ) - 1) = (a : ℝ) + b + c := by ring
  have hs4 : (a : ℝ) - 1 + b + ((c : ℝ) + 1) = (a : ℝ) + b + c := by ring
  have hs5 : (a : ℝ) + ((b : ℝ) + 1) + ((c : ℝ) - 1) = (a : ℝ) + b + c := by ring
  have hs6 : (a : ℝ) + ((b : ℝ) - 1) + ((c : ℝ) + 1) = (a : ℝ) + b + c := by ring
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  have halg : stepDelta6 N a b c / (d * ((a : ℝ) + b + c)) =
      stepAvg6 M a b c / (d * ((a : ℝ) + b + c)) := congrArg (· / _) (hdelta a b c)
  dsimp only [stepDelta6, stepAvg6] at halg
  simpa only [sub_div, add_div, mul_div_assoc] using halg

end DiscreteLaplacian

/-! ### Closed-form three-player binomial moments `f₁ .. f₄` -/

section BinomialMoments

/-- Closed form for the first three-player binomial moment `f₁(A, B, C) = 3 A B C / (A + B + C)`.
-/
theorem threePlayerBinomMoment_one (A B C : ℕ) :
    threePlayerBinomMoment A B C 1 = 3 * (A : ℝ) * B * C / ((A : ℝ) + B + C) := by
  have h := threePlayerBinomMoment_eq_of_delta6 (i := 1) Nat.zero_lt_one
    (fun a b c ↦ 3 * sym3 a b c) sym1 1
    (fun a b c h ↦ by rcases h with rfl | rfl | rfl <;> simp [sym3])
    (fun a b c hpos ↦ by
      have hne : (a : ℝ) + b + c ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [Nat.sub_self, threePlayerBinomMoment_zero, one_mul, sym1]
      exact (div_self hne).symm)
    (fun a b c ↦ by rw [stepDelta6_const_mul, stepDelta6_sym3, stepAvg6_sym1]; ring) A B C
  simpa only [one_mul, sym3, mul_assoc] using h

/-- Closed form for the second three-player binomial moment `f₂(A, B, C)`. -/
theorem threePlayerBinomMoment_two (A B C : ℕ) :
    threePlayerBinomMoment A B C 2 =
      let e1 : ℝ := (A : ℝ) + B + C
      let e2 : ℝ := (A : ℝ) * B + B * C + C * A
      let e3 : ℝ := (A : ℝ) * B * C
      e3 * (3 * e2 - 9) / (4 * e1) := by
  have h := threePlayerBinomMoment_eq_of_delta6 (i := 2) (by decide)
    (fun a b c ↦ 3 * (sym3 a b c * sym2 a b c) - 9 * sym3 a b c)
    (fun a b c ↦ 12 * sym3 a b c) 4
    (fun a b c h ↦ by rcases h with rfl | rfl | rfl <;> simp [sym3])
    (fun a b c hpos ↦ by
      have hne : (a : ℝ) + b + c ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show 2 - 1 = 1 by rfl, threePlayerBinomMoment_one]
      dsimp only [sym3]; field_simp [hne]; ring)
    (fun a b c ↦ by
      rw [stepDelta6_sub, stepDelta6_const_mul, stepDelta6_const_mul,
        stepDelta6_sym3_mul_sym2, stepDelta6_sym3,
        stepAvg6_eq_sub_stepDelta6, stepDelta6_const_mul, stepDelta6_sym3]
      ring) A B C
  dsimp only [sym1, sym2, sym3] at h ⊢
  rw [h]; ring

/-- Closed form for the third three-player binomial moment `f₃(A, B, C)`. -/
theorem threePlayerBinomMoment_three (A B C : ℕ) :
    threePlayerBinomMoment A B C 3 =
      let e1 : ℝ := (A : ℝ) + B + C
      let e2 : ℝ := (A : ℝ) * B + B * C + C * A
      let e3 : ℝ := (A : ℝ) * B * C
      e3 * (3 * e1 ^ 2 * e2 + 6 * e2 ^ 2 - 3 * e1 * e3 - 90 * e2 + 144) / (80 * e1) := by
  have h := threePlayerBinomMoment_eq_of_delta6 (i := 3) (by decide)
    (fun a b c ↦
      3 * (sym1 a b c ^ 2 * (sym3 a b c * sym2 a b c)) +
      6 * (sym3 a b c * sym2 a b c ^ 2) -
      3 * (sym1 a b c * sym3 a b c ^ 2) -
      90 * (sym3 a b c * sym2 a b c) +
      144 * sym3 a b c)
    (fun a b c ↦ 60 * (sym3 a b c * sym2 a b c) - 180 * sym3 a b c) 80
    (fun a b c h ↦ by rcases h with rfl | rfl | rfl <;> simp [sym3])
    (fun a b c hpos ↦ by
      have hne : (a : ℝ) + b + c ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show 3 - 1 = 2 by rfl, threePlayerBinomMoment_two]
      dsimp only [sym2, sym3]; field_simp [hne]; ring)
    (fun a b c ↦ by
      simp only [stepAvg6_eq_sub_stepDelta6, stepDelta6_add, stepDelta6_sub,
        stepDelta6_const_mul, stepDelta6_sym1_pow_mul, stepDelta6_sym1_mul,
        stepDelta6_sym3, stepDelta6_sym3_mul_sym2, stepDelta6_sym3_mul_sym2_sq,
        stepDelta6_sym3_sq]
      ring) A B C
  dsimp only [sym1, sym2, sym3] at h ⊢
  rw [h]; ring

/-- Closed form for the fourth three-player binomial moment `f₄(A, B, C)`. -/
theorem threePlayerBinomMoment_four (A B C : ℕ) :
    threePlayerBinomMoment A B C 4 =
      let e1 : ℝ := (A : ℝ) + B + C
      let e2 : ℝ := (A : ℝ) * B + B * C + C * A
      let e3 : ℝ := (A : ℝ) * B * C
      e3 * (6 * e1 ^ 4 * e2 + 12 * e1 ^ 2 * e2 ^ 2 + 9 * e2 ^ 3 - 6 * e1 ^ 3 * e3 -
        9 * e1 * e2 * e3 - 3 * e3 ^ 2 - 189 * e1 ^ 2 * e2 - 378 * e2 ^ 2 +
        189 * e1 * e3 + 2961 * e2 - 3372) / (2240 * e1) := by
  have h := threePlayerBinomMoment_eq_of_delta6 (i := 4) (by decide)
    (fun a b c ↦
      6 * (sym1 a b c ^ 4 * (sym3 a b c * sym2 a b c)) +
      12 * (sym1 a b c ^ 2 * (sym3 a b c * sym2 a b c ^ 2)) +
      9 * (sym3 a b c * sym2 a b c ^ 3) -
      6 * (sym1 a b c ^ 3 * sym3 a b c ^ 2) -
      9 * (sym1 a b c * (sym3 a b c ^ 2 * sym2 a b c)) -
      3 * sym3 a b c ^ 3 -
      189 * (sym1 a b c ^ 2 * (sym3 a b c * sym2 a b c)) -
      378 * (sym3 a b c * sym2 a b c ^ 2) +
      189 * (sym1 a b c * sym3 a b c ^ 2) +
      2961 * (sym3 a b c * sym2 a b c) -
      3372 * sym3 a b c)
    (fun a b c ↦
      84 * (sym1 a b c ^ 2 * (sym3 a b c * sym2 a b c)) +
      168 * (sym3 a b c * sym2 a b c ^ 2) -
      84 * (sym1 a b c * sym3 a b c ^ 2) -
      2520 * (sym3 a b c * sym2 a b c) +
      4032 * sym3 a b c) 2240
    (fun a b c h ↦ by rcases h with rfl | rfl | rfl <;> simp [sym3])
    (fun a b c hpos ↦ by
      have hne : (a : ℝ) + b + c ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show 4 - 1 = 3 by rfl, threePlayerBinomMoment_three]
      dsimp only [sym1, sym2, sym3]; field_simp [hne]; ring)
    (fun a b c ↦ by
      simp only [stepAvg6_eq_sub_stepDelta6, stepDelta6_add, stepDelta6_sub,
        stepDelta6_const_mul, stepDelta6_sym1_pow_mul, stepDelta6_sym1_mul,
        stepDelta6_sym3, stepDelta6_sym3_mul_sym2, stepDelta6_sym3_mul_sym2_sq,
        stepDelta6_sym3_sq, stepDelta6_sym3_mul_sym2_cube,
        stepDelta6_sym3_sq_mul_sym2, stepDelta6_sym3_cube]
      ring) A B C
  dsimp only [sym1, sym2, sym3] at h ⊢
  rw [h]; ring

end BinomialMoments

/-! ### Engel's expected duration formula, undetermined-coefficient ansatz, and raw moments -/

section RawMoments

/-- **Arthur Engel's expected duration formula**: the expected duration of the fair three-player
gambler's ruin with initial capitals `(A, B, C)` is `3 A B C / (A + B + C)`. -/
theorem threePlayerRawMoment_one (A B C : ℕ) :
    threePlayerRawMoment A B C 1 = 3 * (A : ℝ) * B * C / ((A : ℝ) + B + C) := by
  rw [threePlayerRawMoment_eq_stirling]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show Nat.stirlingSecond 1 0 = 0 by decide, show Nat.stirlingSecond 1 1 = 1 by decide,
    threePlayerBinomMoment_one]
  norm_num

/-- **Arthur Engel's undetermined-coefficient ansatz**: at any interior state `(A, B, C)` with
`0 < A`, `0 < B`, `0 < C`, the rational ansatz `g(a, b, c) = k a b c / (a + b + c)` satisfies the
six-neighbor expected-duration recurrence if and only if `k = 3`. -/
theorem engel_ansatz_unique_coeff {k : ℝ} {A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (let g (a b c : ℕ) : ℝ := k * a * b * c / (a + b + c);
      g A B C = 1 + (1 / 6 : ℝ) * (g (A + 1) (B - 1) C + g (A - 1) (B + 1) C +
        g (A + 1) B (C - 1) + g (A - 1) B (C + 1) +
        g A (B + 1) (C - 1) + g A (B - 1) (C + 1))) ↔ k = 3 := by
  dsimp only
  have ha1 : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hb1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
  have hc1 : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
  simp only [Nat.cast_add, Nat.cast_one, ha1, hb1, hc1]
  have hne : (A : ℝ) + B + C ≠ 0 := by positivity
  have hs1 : (A : ℝ) + 1 + ((B : ℝ) - 1) + C = (A : ℝ) + B + C := by ring
  have hs2 : (A : ℝ) - 1 + ((B : ℝ) + 1) + C = (A : ℝ) + B + C := by ring
  have hs3 : (A : ℝ) + 1 + B + ((C : ℝ) - 1) = (A : ℝ) + B + C := by ring
  have hs4 : (A : ℝ) - 1 + B + ((C : ℝ) + 1) = (A : ℝ) + B + C := by ring
  have hs5 : (A : ℝ) + ((B : ℝ) + 1) + ((C : ℝ) - 1) = (A : ℝ) + B + C := by ring
  have hs6 : (A : ℝ) + ((B : ℝ) - 1) + ((C : ℝ) + 1) = (A : ℝ) + B + C := by ring
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  have hdiff : k * (A : ℝ) * B * C / ((A : ℝ) + B + C) -
      (1 / 6 : ℝ) * (k * ((A : ℝ) + 1) * ((B : ℝ) - 1) * C / ((A : ℝ) + B + C) +
        k * ((A : ℝ) - 1) * ((B : ℝ) + 1) * C / ((A : ℝ) + B + C) +
        k * ((A : ℝ) + 1) * B * ((C : ℝ) - 1) / ((A : ℝ) + B + C) +
        k * ((A : ℝ) - 1) * B * ((C : ℝ) + 1) / ((A : ℝ) + B + C) +
        k * A * ((B : ℝ) + 1) * ((C : ℝ) - 1) / ((A : ℝ) + B + C) +
        k * A * ((B : ℝ) - 1) * ((C : ℝ) + 1) / ((A : ℝ) + B + C)) = k / 3 := by
    field_simp [hne]; ring
  constructor <;> intro h <;> linarith

private lemma threePlayerRawMoment_two_eq (A B C : ℕ) :
    threePlayerRawMoment A B C 2 =
      threePlayerBinomMoment A B C 1 + 2 * threePlayerBinomMoment A B C 2 := by
  rw [threePlayerRawMoment_eq_stirling]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show Nat.stirlingSecond 2 0 = 0 by decide, show Nat.stirlingSecond 2 1 = 1 by decide,
    show Nat.stirlingSecond 2 2 = 1 by decide]
  norm_num

private lemma threePlayerRawMoment_three_eq (A B C : ℕ) :
    threePlayerRawMoment A B C 3 =
      threePlayerBinomMoment A B C 1 + 6 * threePlayerBinomMoment A B C 2 +
        6 * threePlayerBinomMoment A B C 3 := by
  rw [threePlayerRawMoment_eq_stirling]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show Nat.stirlingSecond 3 0 = 0 by decide, show Nat.stirlingSecond 3 1 = 1 by decide,
    show Nat.stirlingSecond 3 2 = 3 by decide, show Nat.stirlingSecond 3 3 = 1 by decide]
  norm_num

private lemma threePlayerRawMoment_four_eq (A B C : ℕ) :
    threePlayerRawMoment A B C 4 =
      threePlayerBinomMoment A B C 1 + 14 * threePlayerBinomMoment A B C 2 +
        36 * threePlayerBinomMoment A B C 3 + 24 * threePlayerBinomMoment A B C 4 := by
  rw [threePlayerRawMoment_eq_stirling]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show Nat.stirlingSecond 4 0 = 0 by decide, show Nat.stirlingSecond 4 1 = 1 by decide,
    show Nat.stirlingSecond 4 2 = 7 by decide, show Nat.stirlingSecond 4 3 = 6 by decide,
    show Nat.stirlingSecond 4 4 = 1 by decide]
  norm_num

private lemma fst_eq_zero_of_add3_eq_zero {A B C : ℕ} (h : (A : ℝ) + B + C = 0) : A = 0 := by
  have : (A : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) C]
  exact_mod_cast le_antisymm this (Nat.cast_nonneg _)

end RawMoments

/-! ### Variance, third central moment (with erratum), and fourth central moment -/

section CentralMoments

/-- **Bruss–Louchard–Turner / Stirzaker variance formula** for the three-player gambler's ruin
expressed via the second central moment `threePlayerCentralMoment A B C 2`. -/
theorem threePlayerCentralMoment_two (A B C : ℕ) :
    threePlayerCentralMoment A B C 2 =
      3 * (A : ℝ) * B * C *
        ((A : ℝ) ^ 2 * B + (A : ℝ) ^ 2 * C + (A : ℝ) * B ^ 2 - 3 * (A : ℝ) * B * C +
          (A : ℝ) * C ^ 2 + (B : ℝ) ^ 2 * C + (B : ℝ) * C ^ 2 - A - B - C) /
        (2 * ((A : ℝ) + B + C) ^ 2) := by
  rw [threePlayerCentralMoment_def, centralMoment_two_eq (threePlayer_memLp A B C 2),
    ← threePlayerRawMoment_def, ← threePlayerRawMoment_def,
    threePlayerRawMoment_two_eq, threePlayerRawMoment_one,
    threePlayerBinomMoment_one, threePlayerBinomMoment_two]
  by_cases hsum : (A : ℝ) + B + C = 0
  · have hA := fst_eq_zero_of_add3_eq_zero hsum; subst hA; simp
  · dsimp only; field_simp [hsum]; ring

/-- **Bruss–Louchard–Turner / Stirzaker variance formula** stated directly on `variance`. -/
theorem threePlayer_variance_eq (A B C : ℕ) :
    variance (fun ω ↦ (threePlayerDuration ω : ℝ))
        (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel) =
      3 * (A : ℝ) * B * C *
        ((A : ℝ) ^ 2 * B + (A : ℝ) ^ 2 * C + (A : ℝ) * B ^ 2 - 3 * (A : ℝ) * B * C +
          (A : ℝ) * C ^ 2 + (B : ℝ) ^ 2 * C + (B : ℝ) * C ^ 2 - A - B - C) /
        (2 * ((A : ℝ) + B + C) ^ 2) := by
  rw [← centralMoment_two_eq_variance
    (threePlayer_memLp A B C 2).aestronglyMeasurable.aemeasurable,
    ← threePlayerCentralMoment_def, threePlayerCentralMoment_two]

/-- The symmetric degree-six polynomial factor appearing in the third central moment of the
three-player gambler's ruin duration. -/
def threePlayerM3Poly (a b c : ℝ) : ℝ :=
  9 * a ^ 5 * b + 9 * a ^ 5 * c + 54 * a ^ 4 * b ^ 2 + 108 * a ^ 4 * b * c +
    54 * a ^ 4 * c ^ 2 + 90 * a ^ 3 * b ^ 3 - 225 * a ^ 3 * b ^ 2 * c -
    225 * a ^ 3 * b * c ^ 2 + 90 * a ^ 3 * c ^ 3 + 54 * a ^ 2 * b ^ 4 -
    225 * a ^ 2 * b ^ 3 * c + 1080 * a ^ 2 * b ^ 2 * c ^ 2 - 225 * a ^ 2 * b * c ^ 3 +
    54 * a ^ 2 * c ^ 4 + 9 * a * b ^ 5 + 108 * a * b ^ 4 * c - 225 * a * b ^ 3 * c ^ 2 -
    225 * a * b ^ 2 * c ^ 3 + 108 * a * b * c ^ 4 + 9 * a * c ^ 5 + 9 * b ^ 5 * c +
    54 * b ^ 4 * c ^ 2 + 90 * b ^ 3 * c ^ 3 + 54 * b ^ 2 * c ^ 4 + 9 * b * c ^ 5 -
    90 * a ^ 3 * b - 90 * a ^ 3 * c - 180 * a ^ 2 * b ^ 2 + 90 * a ^ 2 * b * c -
    180 * a ^ 2 * c ^ 2 - 90 * a * b ^ 3 + 90 * a * b ^ 2 * c + 90 * a * b * c ^ 2 -
    90 * a * c ^ 3 - 90 * b ^ 3 * c - 180 * b ^ 2 * c ^ 2 - 90 * b * c ^ 3 + 12 * a ^ 2 +
    24 * a * b + 24 * a * c + 12 * b ^ 2 + 24 * b * c + 12 * c ^ 2

/-- Definitional unfolding of `threePlayerM3Poly`. -/
theorem threePlayerM3Poly_def (a b c : ℝ) :
    threePlayerM3Poly a b c =
      9 * a ^ 5 * b + 9 * a ^ 5 * c + 54 * a ^ 4 * b ^ 2 + 108 * a ^ 4 * b * c +
      54 * a ^ 4 * c ^ 2 + 90 * a ^ 3 * b ^ 3 - 225 * a ^ 3 * b ^ 2 * c -
      225 * a ^ 3 * b * c ^ 2 + 90 * a ^ 3 * c ^ 3 + 54 * a ^ 2 * b ^ 4 -
      225 * a ^ 2 * b ^ 3 * c + 1080 * a ^ 2 * b ^ 2 * c ^ 2 - 225 * a ^ 2 * b * c ^ 3 +
      54 * a ^ 2 * c ^ 4 + 9 * a * b ^ 5 + 108 * a * b ^ 4 * c - 225 * a * b ^ 3 * c ^ 2 -
      225 * a * b ^ 2 * c ^ 3 + 108 * a * b * c ^ 4 + 9 * a * c ^ 5 + 9 * b ^ 5 * c +
      54 * b ^ 4 * c ^ 2 + 90 * b ^ 3 * c ^ 3 + 54 * b ^ 2 * c ^ 4 + 9 * b * c ^ 5 -
      90 * a ^ 3 * b - 90 * a ^ 3 * c - 180 * a ^ 2 * b ^ 2 + 90 * a ^ 2 * b * c -
      180 * a ^ 2 * c ^ 2 - 90 * a * b ^ 3 + 90 * a * b ^ 2 * c + 90 * a * b * c ^ 2 -
      90 * a * c ^ 3 - 90 * b ^ 3 * c - 180 * b ^ 2 * c ^ 2 - 90 * b * c ^ 3 + 12 * a ^ 2 +
      24 * a * b + 24 * a * c + 12 * b ^ 2 + 24 * b * c + 12 * c ^ 2 := (rfl)

/-- Elementary-symmetric expression for `threePlayerM3Poly`. -/
theorem threePlayerM3Poly_eq_elemSym (a b c : ℝ) :
    threePlayerM3Poly a b c =
      let e1 : ℝ := a + b + c
      let e2 : ℝ := a * b + b * c + c * a
      let e3 : ℝ := a * b * c
      9 * e1 ^ 4 * e2 + 18 * e1 ^ 2 * e2 ^ 2 - 9 * e1 ^ 3 * e3 - 540 * e1 * e2 * e3 +
        2160 * e3 ^ 2 - 90 * e1 ^ 2 * e2 + 540 * e1 * e3 + 12 * e1 ^ 2 := by
  rw [threePlayerM3Poly_def]; dsimp only; ring

/-- **Repaired third central moment** of the fair three-player gambler's ruin duration:
`m₃(D(A, B, C)) = A B C / (40 (A + B + C)^3) * threePlayerM3Poly A B C`. -/
theorem threePlayerCentralMoment_three (A B C : ℕ) :
    threePlayerCentralMoment A B C 3 =
      (A : ℝ) * B * C / (40 * ((A : ℝ) + B + C) ^ 3) * threePlayerM3Poly A B C := by
  rw [threePlayerCentralMoment_def, centralMoment_three_eq (threePlayer_memLp A B C 3),
    ← threePlayerRawMoment_def, ← threePlayerRawMoment_def, ← threePlayerRawMoment_def,
    threePlayerRawMoment_three_eq, threePlayerRawMoment_two_eq, threePlayerRawMoment_one,
    threePlayerBinomMoment_one, threePlayerBinomMoment_two, threePlayerBinomMoment_three,
    threePlayerM3Poly_eq_elemSym]
  by_cases hsum : (A : ℝ) + B + C = 0
  · have hA := fst_eq_zero_of_add3_eq_zero hsum; subst hA; simp
  · set e1 : ℝ := (A : ℝ) + B + C
    set e2 : ℝ := (A : ℝ) * B + B * C + C * A
    set e3 : ℝ := (A : ℝ) * B * C
    have hmul : 3 * (A : ℝ) * B * C = 3 * e3 := by ring
    dsimp only; rw [hmul]; field_simp [hsum]; ring

/-- The printed third central moment expression with prefactor `3 A B C / (40 (A + B + C)^3)`
equals `3 * threePlayerCentralMoment A B C 3` for all `(A, B, C)`. -/
theorem erratum_threePlayerCentralMoment_three_printed_eq_three_mul (A B C : ℕ) :
    3 * (A : ℝ) * B * C / (40 * ((A : ℝ) + B + C) ^ 3) * threePlayerM3Poly A B C =
      3 * threePlayerCentralMoment A B C 3 := by
  rw [threePlayerCentralMoment_three]; ring

/-- Concrete counterexample at initial capitals `(1, 1, 2)` to the printed third-moment prefactor:
the true third central moment is `3 / 2`, whereas the printed expression evaluates to `9 / 2`. -/
theorem erratum_threePlayerCentralMoment_three_printed_false :
    threePlayerCentralMoment 1 1 2 3 = 3 / 2 ∧
      3 * (1 : ℝ) * 1 * 2 / (40 * ((1 : ℝ) + 1 + 2) ^ 3) * threePlayerM3Poly 1 1 2 = 9 / 2 ∧
      threePlayerCentralMoment 1 1 2 3 ≠
        3 * (1 : ℝ) * 1 * 2 / (40 * ((1 : ℝ) + 1 + 2) ^ 3) * threePlayerM3Poly 1 1 2 := by
  have hpoly : threePlayerM3Poly 1 1 2 = 1920 := by
    rw [threePlayerM3Poly_eq_elemSym]; norm_num
  have htrue : threePlayerCentralMoment 1 1 2 3 = 3 / 2 := by
    rw [threePlayerCentralMoment_three]; push_cast; rw [hpoly]; norm_num
  have hprinted :
      3 * (1 : ℝ) * 1 * 2 / (40 * ((1 : ℝ) + 1 + 2) ^ 3) * threePlayerM3Poly 1 1 2 = 9 / 2 := by
    rw [hpoly]; norm_num
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]; norm_num

private def m4Deg9a (a b c : ℝ) : ℝ :=
  6 * a ^ 8 * b + 6 * a ^ 8 * c + 54 * a ^ 7 * b ^ 2 + 108 * a ^ 7 * b * c +
  54 * a ^ 7 * c ^ 2 + 195 * a ^ 6 * b ^ 3 + 354 * a ^ 6 * b ^ 2 * c + 354 * a ^ 6 * b * c ^ 2 +
  195 * a ^ 6 * c ^ 3 + 357 * a ^ 5 * b ^ 4 + 63 * a ^ 5 * b ^ 3 * c -
  588 * a ^ 5 * b ^ 2 * c ^ 2 + 63 * a ^ 5 * b * c ^ 3 + 357 * a ^ 5 * c ^ 4 +
  357 * a ^ 4 * b ^ 5 - 378 * a ^ 4 * b ^ 4 * c + 3423 * a ^ 4 * b ^ 3 * c ^ 2 +
  3423 * a ^ 4 * b ^ 2 * c ^ 3 - 378 * a ^ 4 * b * c ^ 4 + 357 * a ^ 4 * c ^ 5 +
  195 * a ^ 3 * b ^ 6 + 63 * a ^ 3 * b ^ 5 * c + 3423 * a ^ 3 * b ^ 4 * c ^ 2 -
  8505 * a ^ 3 * b ^ 3 * c ^ 3 + 3423 * a ^ 3 * b ^ 2 * c ^ 4 + 63 * a ^ 3 * b * c ^ 5

private def m4Deg9b (a b c : ℝ) : ℝ :=
  195 * a ^ 3 * c ^ 6 + 54 * a ^ 2 * b ^ 7 + 354 * a ^ 2 * b ^ 6 * c -
  588 * a ^ 2 * b ^ 5 * c ^ 2 + 3423 * a ^ 2 * b ^ 4 * c ^ 3 + 3423 * a ^ 2 * b ^ 3 * c ^ 4 -
  588 * a ^ 2 * b ^ 2 * c ^ 5 + 354 * a ^ 2 * b * c ^ 6 + 54 * a ^ 2 * c ^ 7 + 6 * a * b ^ 8 +
  108 * a * b ^ 7 * c + 354 * a * b ^ 6 * c ^ 2 + 63 * a * b ^ 5 * c ^ 3 -
  378 * a * b ^ 4 * c ^ 4 + 63 * a * b ^ 3 * c ^ 5 + 54 * b ^ 2 * c ^ 7 + 6 * b * c ^ 8 +
  354 * a * b ^ 2 * c ^ 6 + 108 * a * b * c ^ 7 + 6 * a * c ^ 8 + 6 * b ^ 8 * c +
  54 * b ^ 7 * c ^ 2 + 195 * b ^ 6 * c ^ 3 + 357 * b ^ 5 * c ^ 4 + 357 * b ^ 4 * c ^ 5 +
  195 * b ^ 3 * c ^ 6

private def m4Deg7 (a b c : ℝ) : ℝ :=
  -63 * a ^ 6 * b - 63 * a ^ 6 * c - 441 * a ^ 5 * b ^ 2 - 882 * a ^ 5 * b * c -
  441 * a ^ 5 * c ^ 2 - 1008 * a ^ 4 * b ^ 3 - 819 * a ^ 4 * b ^ 2 * c -
  819 * a ^ 4 * b * c ^ 2 - 1008 * a ^ 4 * c ^ 3 - 1008 * a ^ 3 * b ^ 4 -
  3150 * a ^ 3 * b ^ 2 * c ^ 2 - 1008 * a ^ 3 * c ^ 4 - 441 * a ^ 2 * b ^ 5 -
  819 * a ^ 2 * b ^ 4 * c - 3150 * a ^ 2 * b ^ 3 * c ^ 2 - 3150 * a ^ 2 * b ^ 2 * c ^ 3 -
  819 * a ^ 2 * b * c ^ 4 - 441 * a ^ 2 * c ^ 5 - 63 * a * b ^ 6 - 882 * a * b ^ 5 * c -
  819 * a * b ^ 4 * c ^ 2 - 819 * a * b ^ 2 * c ^ 4 - 882 * a * b * c ^ 5 - 63 * a * c ^ 6 -
  63 * b ^ 6 * c - 441 * b ^ 5 * c ^ 2 - 1008 * b ^ 4 * c ^ 3 - 1008 * b ^ 3 * c ^ 4 -
  441 * b ^ 2 * c ^ 5 - 63 * b * c ^ 6

private def m4Deg5 (a b c : ℝ) : ℝ :=
  161 * a ^ 4 * b + 161 * a ^ 4 * c + 483 * a ^ 3 * b ^ 2 + 791 * a ^ 3 * b * c +
  483 * a ^ 3 * c ^ 2 + 483 * a ^ 2 * b ^ 3 + 1260 * a ^ 2 * b ^ 2 * c +
  1260 * a ^ 2 * b * c ^ 2 + 483 * a ^ 2 * c ^ 3 + 161 * a * b ^ 4 + 791 * a * b ^ 3 * c +
  1260 * a * b ^ 2 * c ^ 2 + 791 * a * b * c ^ 3 + 161 * a * c ^ 4 + 161 * b ^ 4 * c +
  483 * b ^ 3 * c ^ 2 + 483 * b ^ 2 * c ^ 3 + 161 * b * c ^ 4

private def m4Deg3 (a b c : ℝ) : ℝ :=
  16 * a ^ 3 + 48 * a ^ 2 * b + 48 * a ^ 2 * c + 48 * a * b ^ 2 + 96 * a * b * c +
  48 * a * c ^ 2 + 16 * b ^ 3 + 48 * b ^ 2 * c + 48 * b * c ^ 2 + 16 * c ^ 3

/-- The symmetric degree-nine polynomial factor appearing in the fourth central moment of the
three-player gambler's ruin duration, summing the exact degree-9, degree-7, degree-5, and
degree-3 monomial terms. -/
def threePlayerM4Poly (a b c : ℝ) : ℝ :=
  m4Deg9a a b c + m4Deg9b a b c + m4Deg7 a b c + m4Deg5 a b c + m4Deg3 a b c

private lemma m4Deg9_eq_elemSym (a b c : ℝ) :
    m4Deg9a a b c + m4Deg9b a b c =
      6 * sym1 a b c ^ 7 * sym2 a b c + 12 * sym1 a b c ^ 5 * sym2 a b c ^ 2 +
        9 * sym1 a b c ^ 3 * sym2 a b c ^ 3 - 6 * sym1 a b c ^ 6 * sym3 a b c -
        261 * sym1 a b c ^ 4 * sym2 a b c * sym3 a b c -
        504 * sym1 a b c ^ 2 * sym2 a b c ^ 2 * sym3 a b c +
        249 * sym1 a b c ^ 3 * sym3 a b c ^ 2 +
        7560 * sym1 a b c * sym2 a b c * sym3 a b c ^ 2 - 22680 * sym3 a b c ^ 3 := by
  dsimp only [m4Deg9a, m4Deg9b, sym1, sym2, sym3]; ring

private lemma m4Deg7_eq_elemSym (a b c : ℝ) :
    m4Deg7 a b c =
      -63 * sym1 a b c ^ 5 * sym2 a b c - 126 * sym1 a b c ^ 3 * sym2 a b c ^ 2 +
        63 * sym1 a b c ^ 4 * sym3 a b c + 2520 * sym1 a b c ^ 2 * sym2 a b c * sym3 a b c -
        7560 * sym1 a b c * sym3 a b c ^ 2 := by
  dsimp only [m4Deg7, sym1, sym2, sym3]; ring

private lemma m4Deg5_eq_elemSym (a b c : ℝ) :
    m4Deg5 a b c = 161 * sym1 a b c ^ 3 * sym2 a b c - 336 * sym1 a b c ^ 2 * sym3 a b c := by
  dsimp only [m4Deg5, sym1, sym2, sym3]; ring

private lemma m4Deg3_eq_elemSym (a b c : ℝ) :
    m4Deg3 a b c = 16 * sym1 a b c ^ 3 := by
  dsimp only [m4Deg3, sym1]; ring

/-- Elementary-symmetric expression for `threePlayerM4Poly`. -/
theorem threePlayerM4Poly_eq_elemSym (a b c : ℝ) :
    threePlayerM4Poly a b c =
      let e1 : ℝ := a + b + c
      let e2 : ℝ := a * b + b * c + c * a
      let e3 : ℝ := a * b * c
      6 * e1 ^ 7 * e2 + 12 * e1 ^ 5 * e2 ^ 2 + 9 * e1 ^ 3 * e2 ^ 3 - 6 * e1 ^ 6 * e3 -
        261 * e1 ^ 4 * e2 * e3 - 504 * e1 ^ 2 * e2 ^ 2 * e3 + 249 * e1 ^ 3 * e3 ^ 2 +
        7560 * e1 * e2 * e3 ^ 2 - 22680 * e3 ^ 3 - 63 * e1 ^ 5 * e2 - 126 * e1 ^ 3 * e2 ^ 2 +
        63 * e1 ^ 4 * e3 + 2520 * e1 ^ 2 * e2 * e3 - 7560 * e1 * e3 ^ 2 + 161 * e1 ^ 3 * e2 -
        336 * e1 ^ 2 * e3 + 16 * e1 ^ 3 := by
  dsimp only [threePlayerM4Poly]
  rw [m4Deg9_eq_elemSym, m4Deg7_eq_elemSym, m4Deg5_eq_elemSym, m4Deg3_eq_elemSym]
  dsimp only [sym1, sym2, sym3]; ring

/-- **Fourth central moment** of the fair three-player gambler's ruin duration:
`m₄(D(A, B, C)) = 3 A B C / (280 (A + B + C)^4) * threePlayerM4Poly A B C`. -/
theorem threePlayerCentralMoment_four (A B C : ℕ) :
    threePlayerCentralMoment A B C 4 =
      3 * (A : ℝ) * B * C / (280 * ((A : ℝ) + B + C) ^ 4) * threePlayerM4Poly A B C := by
  rw [threePlayerCentralMoment_def, centralMoment_four_eq (threePlayer_memLp A B C 4),
    ← threePlayerRawMoment_def, ← threePlayerRawMoment_def, ← threePlayerRawMoment_def,
    ← threePlayerRawMoment_def,
    threePlayerRawMoment_four_eq, threePlayerRawMoment_three_eq, threePlayerRawMoment_two_eq,
    threePlayerRawMoment_one,
    threePlayerBinomMoment_one, threePlayerBinomMoment_two,
    threePlayerBinomMoment_three, threePlayerBinomMoment_four,
    threePlayerM4Poly_eq_elemSym]
  by_cases hsum : (A : ℝ) + B + C = 0
  · have hA := fst_eq_zero_of_add3_eq_zero hsum; subst hA; simp
  · set e1 : ℝ := (A : ℝ) + B + C
    set e2 : ℝ := (A : ℝ) * B + B * C + C * A
    set e3 : ℝ := (A : ℝ) * B * C
    have hmul : 3 * (A : ℝ) * B * C = 3 * e3 := by ring
    dsimp only; rw [hmul]; field_simp [hsum]; ring

end CentralMoments

/-! ### Equal-capital specializations and asymptotics -/

section EqualCapitals

/-- Expected duration of the fair three-player gambler's ruin with equal initial capitals
`(a, a, a)` equals `a^2`. -/
theorem threePlayerRawMoment_one_diag (a : ℕ) :
    threePlayerRawMoment a a a 1 = (a : ℝ) ^ 2 := by
  rw [threePlayerRawMoment_one]
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    field_simp [hne]; ring

/-- Exact variance (second central moment) of the fair three-player gambler's ruin with equal
initial capitals `(a, a, a)`: `m₂(D(a, a, a)) = (1 / 2) a^4 - (1 / 2) a^2`. -/
theorem threePlayerCentralMoment_two_diag (a : ℕ) :
    threePlayerCentralMoment a a a 2 = (1 / 2 : ℝ) * (a : ℝ) ^ 4 - (1 / 2 : ℝ) * (a : ℝ) ^ 2 := by
  rw [threePlayerCentralMoment_two]
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    field_simp [hne]; ring

/-- Asymptotic variance remainder for equal initial capitals:
`m₂(D(a, a, a)) - (1 / 2) a^4 = O(a^3)` as `a → ∞`. -/
theorem threePlayerCentralMoment_two_diag_isBigO :
    (fun a : ℕ ↦ threePlayerCentralMoment a a a 2 - (1 / 2 : ℝ) * (a : ℝ) ^ 4) =O[atTop]
      (fun a : ℕ ↦ (a : ℝ) ^ 3) := by
  refine IsBigO.of_bound (1 / 2 : ℝ) (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [threePlayerCentralMoment_two_diag]
  have hsub : (1 / 2 : ℝ) * (a : ℝ) ^ 4 - (1 / 2 : ℝ) * (a : ℝ) ^ 2 - (1 / 2 : ℝ) * (a : ℝ) ^ 4 =
      -((1 / 2 : ℝ) * (a : ℝ) ^ 2) := by ring
  rw [hsub, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  by_cases ha : a = 0
  · subst ha; norm_num
  · have h1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero ha
    have h23 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 := by nlinarith [sq_nonneg (a : ℝ)]
    linarith

/-- Exact third central moment of the fair three-player gambler's ruin with equal initial capitals
`(a, a, a)`: `m₃(D(a, a, a)) = (13 / 20) a^6 - (3 / 4) a^4 + (1 / 10) a^2`. -/
theorem threePlayerCentralMoment_three_diag (a : ℕ) :
    threePlayerCentralMoment a a a 3 =
      (13 / 20 : ℝ) * (a : ℝ) ^ 6 - (3 / 4 : ℝ) * (a : ℝ) ^ 4 + (1 / 10 : ℝ) * (a : ℝ) ^ 2 := by
  rw [threePlayerCentralMoment_three, threePlayerM3Poly_eq_elemSym]
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    dsimp only; field_simp [hne]; ring

/-- Exact fourth central moment of the fair three-player gambler's ruin with equal initial capitals
`(a, a, a)`: `m₄(D(a, a, a)) = (579 / 280) a^8 - (69 / 20) a^6 + (53 / 40) a^4 + (2 / 35) a^2`. -/
theorem threePlayerCentralMoment_four_diag (a : ℕ) :
    threePlayerCentralMoment a a a 4 =
      (579 / 280 : ℝ) * (a : ℝ) ^ 8 - (69 / 20 : ℝ) * (a : ℝ) ^ 6 +
        (53 / 40 : ℝ) * (a : ℝ) ^ 4 + (2 / 35 : ℝ) * (a : ℝ) ^ 2 := by
  rw [threePlayerCentralMoment_four, threePlayerM4Poly_eq_elemSym]
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    dsimp only; field_simp [hne]; ring

end EqualCapitals

end Papers.arxiv_2309_08762

end

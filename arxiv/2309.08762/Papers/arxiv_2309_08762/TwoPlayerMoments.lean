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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2309_08762.TwoPlayerChain

/-!
# Explicit Two-Player Gambler's Ruin Moments, Polynomiality, and Asymptotics

This module derives the explicit closed-form binomial moments `f₁ .. f₆`, general degree-`2i`
bivariate polynomiality of `twoPlayerBinomMoment`, the explicit expectation `E[D]`, variance
`Var(D)`, and central moments `m₃ .. m₆`, equal-capital diagonal formulas and asymptotics, and
the counterexample to the printed central-moment conversion formula for the fair two-player
gambler's ruin game in `arXiv:2309.08762v1`.

## Main declarations

* `Papers.arxiv_2309_08762.twoPlayerBinomMoment_one`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_two`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_three`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_four`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_five`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_six`: closed-form binomial moments via the
  discrete Poisson maximum principle.
* `Papers.arxiv_2309_08762.exists_poly_twoPlayerBinomMoment`: general degree-`2i` bivariate
  polynomiality of `twoPlayerBinomMoment A B i`.
* `Papers.arxiv_2309_08762.twoPlayerRawMoment_one`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_two`,
  `Papers.arxiv_2309_08762.twoPlayer_variance_eq`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_three`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_four`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_five`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_six`: explicit expectation, variance, and
  central moments up to order six.
* `Papers.arxiv_2309_08762.twoPlayerRawMoment_one_diag`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_two_diag`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_two_diag_isBigO`: equal-capital diagonal
  formulas and variance asymptotics.
* `Papers.arxiv_2309_08762.twoPlayerCentralMoment_two_one_two`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_printed_rhs_two_one_two`,
  `Papers.arxiv_2309_08762.erratum_twoPlayerCentralMoment_printed_false`: explicit
  counterexample to the printed central-moment conversion formula.

## Formalization notes

All results in this module are proved under standard Lean axioms. The printed central-moment
conversion formula in the two-player derivation writes `E[D(A, B)]^j` in place of `E[D(A, B)^j]`;
at `(A, B) = (2, 1)` and `i = 2`, the true central moment equals `2` while the printed sum
evaluates to `0` (`erratum_twoPlayerCentralMoment_printed_false`).
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory MvPolynomial ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2309_08762

section ClosedFormBinomMoments

private lemma twoPlayerBinomMoment_eq_of_rec {i : ℕ} (hi : 0 < i)
    (P Q : ℝ → ℝ → ℝ)
    (hprev : ∀ a b : ℕ, twoPlayerBinomMoment a b (i - 1) = Q a b)
    (h0 : ∀ b : ℝ, P 0 b = 0) (h1 : ∀ a : ℝ, P a 0 = 0)
    (hrec : ∀ a b : ℝ,
      P a b - (1 / 2 : ℝ) * (P (a + 1) (b - 1) + P (a - 1) (b + 1)) =
        (1 / 2 : ℝ) * (Q (a + 1) (b - 1) + Q (a - 1) (b + 1)))
    (A B : ℕ) : twoPlayerBinomMoment A B i = P A B := by
  symm
  refine twoPlayerBinomMoment_unique hi (g := fun a b ↦ P a b) ?_ ?_ A B
  · intro a b hab
    rcases hab with rfl | rfl
    · simpa only [Nat.cast_zero] using h0 b
    · simpa only [Nat.cast_zero] using h1 a
  · intro a b ha hb
    rw [hprev (a + 1) (b - 1), hprev (a - 1) (b + 1)]
    have ha' : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simpa using Nat.cast_sub ha
    have hb' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by simpa using Nat.cast_sub hb
    simpa only [Nat.cast_add, Nat.cast_one, ha', hb'] using hrec a b

private def polyU (c0 c1 c2 c3 c4 c5 c6 u : ℝ) : ℝ :=
  c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6

private def avgPolyU (c0 c1 c2 c3 c4 c5 c6 S u : ℝ) : ℝ :=
  c0 + c1 * (u - 1) + c2 * ((u - 1) ^ 2 + (S - 4 * u)) +
    c3 * ((u - 1) ^ 3 + 3 * (u - 1) * (S - 4 * u)) +
    c4 * ((u - 1) ^ 4 + 6 * (u - 1) ^ 2 * (S - 4 * u) + (S - 4 * u) ^ 2) +
    c5 * ((u - 1) ^ 5 + 10 * (u - 1) ^ 3 * (S - 4 * u) + 5 * (u - 1) * (S - 4 * u) ^ 2) +
    c6 * ((u - 1) ^ 6 + 15 * (u - 1) ^ 4 * (S - 4 * u) +
      15 * (u - 1) ^ 2 * (S - 4 * u) ^ 2 + (S - 4 * u) ^ 3)

private lemma half_add_polyU (c0 c1 c2 c3 c4 c5 c6 a b : ℝ) :
    (1 / 2 : ℝ) * (polyU c0 c1 c2 c3 c4 c5 c6 ((a + 1) * (b - 1)) +
        polyU c0 c1 c2 c3 c4 c5 c6 ((a - 1) * (b + 1))) =
      avgPolyU c0 c1 c2 c3 c4 c5 c6 ((a + b) ^ 2) (a * b) := by
  have hstep (v d w : ℝ) (hw : d ^ 2 = w) :
      (1 / 2 : ℝ) * (polyU c0 c1 c2 c3 c4 c5 c6 (v - d) + polyU c0 c1 c2 c3 c4 c5 c6 (v + d)) =
        c0 + c1 * v + c2 * (v ^ 2 + w) + c3 * (v ^ 3 + 3 * v * w) +
          c4 * (v ^ 4 + 6 * v ^ 2 * w + w ^ 2) +
          c5 * (v ^ 5 + 10 * v ^ 3 * w + 5 * v * w ^ 2) +
          c6 * (v ^ 6 + 15 * v ^ 4 * w + 15 * v ^ 2 * w ^ 2 + w ^ 3) := by
    dsimp only [polyU]
    have hw2 : d ^ 4 = w ^ 2 := by rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hw]
    have hw3 : d ^ 6 = w ^ 3 := by rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, hw]
    linear_combination
      (c2 + 3 * c3 * v + 6 * c4 * v ^ 2 + 10 * c5 * v ^ 3 + 15 * c6 * v ^ 4) * hw +
        (c4 + 5 * c5 * v + 15 * c6 * v ^ 2) * hw2 + c6 * hw3
  have hm : (a + 1) * (b - 1) = (a * b - 1) - (a - b) := by ring
  have hp : (a - 1) * (b + 1) = (a * b - 1) + (a - b) := by ring
  rw [hm, hp]
  simpa only [avgPolyU] using hstep (a * b - 1) (a - b) ((a + b) ^ 2 - 4 * (a * b)) (by ring)

private lemma twoPlayerBinomMoment_eq_of_polyU {i : ℕ} (hi : 0 < i)
    (kP kQ : ℝ) (hkP : kP ≠ 0) (hkQ : kQ ≠ 0)
    (c1 c2 c3 c4 c5 c6 d0 d1 d2 d3 d4 d5 d6 : ℝ → ℝ)
    (hprev : ∀ a b : ℕ, twoPlayerBinomMoment a b (i - 1) =
      polyU (d0 (((a : ℝ) + b) ^ 2)) (d1 (((a : ℝ) + b) ^ 2)) (d2 (((a : ℝ) + b) ^ 2))
        (d3 (((a : ℝ) + b) ^ 2)) (d4 (((a : ℝ) + b) ^ 2)) (d5 (((a : ℝ) + b) ^ 2))
        (d6 (((a : ℝ) + b) ^ 2)) ((a : ℝ) * b) / kQ)
    (hrec : ∀ S u : ℝ,
      kQ * (polyU 0 (c1 S) (c2 S) (c3 S) (c4 S) (c5 S) (c6 S) u -
          avgPolyU 0 (c1 S) (c2 S) (c3 S) (c4 S) (c5 S) (c6 S) S u) =
        kP * avgPolyU (d0 S) (d1 S) (d2 S) (d3 S) (d4 S) (d5 S) (d6 S) S u)
    (A B : ℕ) :
    twoPlayerBinomMoment A B i =
      polyU 0 (c1 (((A : ℝ) + B) ^ 2)) (c2 (((A : ℝ) + B) ^ 2)) (c3 (((A : ℝ) + B) ^ 2))
        (c4 (((A : ℝ) + B) ^ 2)) (c5 (((A : ℝ) + B) ^ 2)) (c6 (((A : ℝ) + B) ^ 2))
        ((A : ℝ) * B) / kP := by
  refine twoPlayerBinomMoment_eq_of_rec hi
    (fun a b ↦ polyU 0 (c1 ((a + b) ^ 2)) (c2 ((a + b) ^ 2)) (c3 ((a + b) ^ 2))
      (c4 ((a + b) ^ 2)) (c5 ((a + b) ^ 2)) (c6 ((a + b) ^ 2)) (a * b) / kP)
    (fun a b ↦ polyU (d0 ((a + b) ^ 2)) (d1 ((a + b) ^ 2)) (d2 ((a + b) ^ 2))
      (d3 ((a + b) ^ 2)) (d4 ((a + b) ^ 2)) (d5 ((a + b) ^ 2)) (d6 ((a + b) ^ 2)) (a * b) / kQ)
    hprev (fun b ↦ by dsimp only [polyU]; simp) (fun a ↦ by dsimp only [polyU]; simp)
    (fun a b ↦ ?_) A B
  rw [show (a + 1 + (b - 1)) ^ 2 = (a + b) ^ 2 by ring,
    show (a - 1 + (b + 1)) ^ 2 = (a + b) ^ 2 by ring,
    ← add_div, ← mul_div_assoc, half_add_polyU, ← sub_div,
    ← add_div, ← mul_div_assoc, half_add_polyU, div_eq_div_iff hkP hkQ]
  have hr := hrec ((a + b) ^ 2) (a * b)
  linarith

private def f0Su (_S u : ℝ) : ℝ := polyU 1 0 0 0 0 0 0 u / 1
private def f1Su (_S u : ℝ) : ℝ := polyU 0 1 0 0 0 0 0 u / 1
private def f2Su (S u : ℝ) : ℝ := polyU 0 (S - 5) 1 0 0 0 0 u / 6
private def f3Su (S u : ℝ) : ℝ :=
  polyU 0 (3 * S ^ 2 - 25 * S + 64) (3 * S - 25) 1 0 0 0 u / 90
private def f4Su (S u : ℝ) : ℝ :=
  polyU 0 (17 * S ^ 3 - 210 * S ^ 2 + 889 * S - 1560)
    (17 * S ^ 2 - 210 * S + 889) (6 * S - 70) 1 0 0 u / 2520
private def f5Su (S u : ℝ) : ℝ :=
  polyU 0 (155 * S ^ 4 - 2550 * S ^ 3 + 15939 * S ^ 2 - 45800 * S + 62136)
    (155 * S ^ 3 - 2550 * S ^ 2 + 15939 * S - 45800)
    (55 * S ^ 2 - 900 * S + 5313) (10 * S - 150) 1 0 u / 113400
private def f6Su (S u : ℝ) : ℝ :=
  polyU 0
    (2073 * S ^ 5 - 42625 * S ^ 4 + 353991 * S ^ 3 - 1494735 * S ^ 2 + 3284776 * S - 3680280)
    (2073 * S ^ 4 - 42625 * S ^ 3 + 353991 * S ^ 2 - 1494735 * S + 3284776)
    (736 * S ^ 3 - 15125 * S ^ 2 + 124938 * S - 498245)
    (135 * S ^ 2 - 2750 * S + 20823) (15 * S - 275) 1 u / 7484400

private lemma twoPlayerBinomMoment_zero_su (A B : ℕ) :
    twoPlayerBinomMoment A B 0 = f0Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) := by
  rw [twoPlayerBinomMoment_zero]; dsimp only [f0Su, polyU]; ring

private lemma twoPlayerBinomMoment_one_su (A B : ℕ) :
    twoPlayerBinomMoment A B 1 = f1Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) :=
  twoPlayerBinomMoment_eq_of_polyU (i := 1) (by omega) 1 1 (by norm_num) (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    twoPlayerBinomMoment_zero_su (fun S u ↦ by dsimp only [polyU, avgPolyU]; ring) A B

private lemma twoPlayerBinomMoment_two_su (A B : ℕ) :
    twoPlayerBinomMoment A B 2 = f2Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) :=
  twoPlayerBinomMoment_eq_of_polyU (i := 2) (by omega) 6 1 (by norm_num) (by norm_num)
    (fun S ↦ S - 5) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    twoPlayerBinomMoment_one_su (fun S u ↦ by dsimp only [polyU, avgPolyU]; ring) A B

private lemma twoPlayerBinomMoment_three_su (A B : ℕ) :
    twoPlayerBinomMoment A B 3 = f3Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) :=
  twoPlayerBinomMoment_eq_of_polyU (i := 3) (by omega) 90 6 (by norm_num) (by norm_num)
    (fun S ↦ 3 * S ^ 2 - 25 * S + 64) (fun S ↦ 3 * S - 25)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun S ↦ S - 5) (fun _ ↦ 1)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    twoPlayerBinomMoment_two_su (fun S u ↦ by dsimp only [polyU, avgPolyU]; ring) A B

private lemma twoPlayerBinomMoment_four_su (A B : ℕ) :
    twoPlayerBinomMoment A B 4 = f4Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) :=
  twoPlayerBinomMoment_eq_of_polyU (i := 4) (by omega) 2520 90 (by norm_num) (by norm_num)
    (fun S ↦ 17 * S ^ 3 - 210 * S ^ 2 + 889 * S - 1560)
    (fun S ↦ 17 * S ^ 2 - 210 * S + 889) (fun S ↦ 6 * S - 70) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun S ↦ 3 * S ^ 2 - 25 * S + 64) (fun S ↦ 3 * S - 25)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    twoPlayerBinomMoment_three_su (fun S u ↦ by dsimp only [polyU, avgPolyU]; ring) A B

private lemma twoPlayerBinomMoment_five_su (A B : ℕ) :
    twoPlayerBinomMoment A B 5 = f5Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) :=
  twoPlayerBinomMoment_eq_of_polyU (i := 5) (by omega) 113400 2520 (by norm_num) (by norm_num)
    (fun S ↦ 155 * S ^ 4 - 2550 * S ^ 3 + 15939 * S ^ 2 - 45800 * S + 62136)
    (fun S ↦ 155 * S ^ 3 - 2550 * S ^ 2 + 15939 * S - 45800)
    (fun S ↦ 55 * S ^ 2 - 900 * S + 5313) (fun S ↦ 10 * S - 150) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 0)
    (fun S ↦ 17 * S ^ 3 - 210 * S ^ 2 + 889 * S - 1560)
    (fun S ↦ 17 * S ^ 2 - 210 * S + 889) (fun S ↦ 6 * S - 70) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    twoPlayerBinomMoment_four_su (fun S u ↦ by dsimp only [polyU, avgPolyU]; ring) A B

private lemma twoPlayerBinomMoment_six_su (A B : ℕ) :
    twoPlayerBinomMoment A B 6 = f6Su (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) :=
  twoPlayerBinomMoment_eq_of_polyU (i := 6) (by omega) 7484400 113400 (by norm_num) (by norm_num)
    (fun S ↦ 2073 * S ^ 5 - 42625 * S ^ 4 + 353991 * S ^ 3 - 1494735 * S ^ 2 +
      3284776 * S - 3680280)
    (fun S ↦ 2073 * S ^ 4 - 42625 * S ^ 3 + 353991 * S ^ 2 - 1494735 * S + 3284776)
    (fun S ↦ 736 * S ^ 3 - 15125 * S ^ 2 + 124938 * S - 498245)
    (fun S ↦ 135 * S ^ 2 - 2750 * S + 20823) (fun S ↦ 15 * S - 275) (fun _ ↦ 1)
    (fun _ ↦ 0)
    (fun S ↦ 155 * S ^ 4 - 2550 * S ^ 3 + 15939 * S ^ 2 - 45800 * S + 62136)
    (fun S ↦ 155 * S ^ 3 - 2550 * S ^ 2 + 15939 * S - 45800)
    (fun S ↦ 55 * S ^ 2 - 900 * S + 5313) (fun S ↦ 10 * S - 150) (fun _ ↦ 1) (fun _ ↦ 0)
    twoPlayerBinomMoment_five_su (fun S u ↦ by dsimp only [polyU, avgPolyU]; ring) A B

/-- First binomial moment of the two-player gambler's ruin duration: `f₁(A, B) = A * B`. -/
theorem twoPlayerBinomMoment_one (A B : ℕ) :
    twoPlayerBinomMoment A B 1 = (A : ℝ) * B := by
  rw [twoPlayerBinomMoment_one_su]; dsimp only [f1Su, polyU]; ring

/-- Second binomial moment of the two-player gambler's ruin duration. -/
theorem twoPlayerBinomMoment_two (A B : ℕ) :
    twoPlayerBinomMoment A B 2 =
      (A : ℝ) * B * ((A : ℝ) ^ 2 + 3 * (A : ℝ) * B + (B : ℝ) ^ 2 - 5) / 6 := by
  rw [twoPlayerBinomMoment_two_su]; dsimp only [f2Su, polyU]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Third binomial moment of the two-player gambler's ruin duration. -/
theorem twoPlayerBinomMoment_three (A B : ℕ) :
    twoPlayerBinomMoment A B 3 =
      (A : ℝ) * B *
        (3 * (A : ℝ) ^ 4 + 15 * (A : ℝ) ^ 3 * B + 25 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 +
          15 * (A : ℝ) * (B : ℝ) ^ 3 + 3 * (B : ℝ) ^ 4 -
          25 * (A : ℝ) ^ 2 - 75 * (A : ℝ) * B - 25 * (B : ℝ) ^ 2 + 64) / 90 := by
  rw [twoPlayerBinomMoment_three_su]; dsimp only [f3Su, polyU]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Fourth binomial moment of the two-player gambler's ruin duration. -/
theorem twoPlayerBinomMoment_four (A B : ℕ) :
    twoPlayerBinomMoment A B 4 =
      (A : ℝ) * B *
        (17 * (A : ℝ) ^ 6 + 119 * (A : ℝ) ^ 5 * B + 329 * (A : ℝ) ^ 4 * (B : ℝ) ^ 2 +
          455 * (A : ℝ) ^ 3 * (B : ℝ) ^ 3 + 329 * (A : ℝ) ^ 2 * (B : ℝ) ^ 4 +
          119 * (A : ℝ) * (B : ℝ) ^ 5 + 17 * (B : ℝ) ^ 6 -
          210 * (A : ℝ) ^ 4 - 1050 * (A : ℝ) ^ 3 * B - 1750 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 -
          1050 * (A : ℝ) * (B : ℝ) ^ 3 - 210 * (B : ℝ) ^ 4 +
          889 * (A : ℝ) ^ 2 + 2667 * (A : ℝ) * B + 889 * (B : ℝ) ^ 2 - 1560) / 2520 := by
  rw [twoPlayerBinomMoment_four_su]; dsimp only [f4Su, polyU]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Fifth binomial moment of the two-player gambler's ruin duration. -/
theorem twoPlayerBinomMoment_five (A B : ℕ) :
    twoPlayerBinomMoment A B 5 =
      (A : ℝ) * B *
        (155 * (A : ℝ) ^ 8 + 1395 * (A : ℝ) ^ 7 * B + 5325 * (A : ℝ) ^ 6 * (B : ℝ) ^ 2 +
          11235 * (A : ℝ) ^ 5 * (B : ℝ) ^ 3 + 14301 * (A : ℝ) ^ 4 * (B : ℝ) ^ 4 +
          11235 * (A : ℝ) ^ 3 * (B : ℝ) ^ 5 + 5325 * (A : ℝ) ^ 2 * (B : ℝ) ^ 6 +
          1395 * (A : ℝ) * (B : ℝ) ^ 7 + 155 * (B : ℝ) ^ 8 -
          2550 * (A : ℝ) ^ 6 - 17850 * (A : ℝ) ^ 5 * B - 49350 * (A : ℝ) ^ 4 * (B : ℝ) ^ 2 -
          68250 * (A : ℝ) ^ 3 * (B : ℝ) ^ 3 - 49350 * (A : ℝ) ^ 2 * (B : ℝ) ^ 4 -
          17850 * (A : ℝ) * (B : ℝ) ^ 5 - 2550 * (B : ℝ) ^ 6 +
          15939 * (A : ℝ) ^ 4 + 79695 * (A : ℝ) ^ 3 * B + 132825 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 +
          79695 * (A : ℝ) * (B : ℝ) ^ 3 + 15939 * (B : ℝ) ^ 4 -
          45800 * (A : ℝ) ^ 2 - 137400 * (A : ℝ) * B - 45800 * (B : ℝ) ^ 2 + 62136) / 113400 := by
  rw [twoPlayerBinomMoment_five_su]; dsimp only [f5Su, polyU]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Sixth binomial moment of the two-player gambler's ruin duration. -/
theorem twoPlayerBinomMoment_six (A B : ℕ) :
    twoPlayerBinomMoment A B 6 =
      (A : ℝ) * B *
        (2073 * (A : ℝ) ^ 10 + 22803 * (A : ℝ) ^ 9 * B + 110605 * (A : ℝ) ^ 8 * (B : ℝ) ^ 2 +
          311355 * (A : ℝ) ^ 7 * (B : ℝ) ^ 3 + 563013 * (A : ℝ) ^ 6 * (B : ℝ) ^ 4 +
          683067 * (A : ℝ) ^ 5 * (B : ℝ) ^ 5 + 563013 * (A : ℝ) ^ 4 * (B : ℝ) ^ 6 +
          311355 * (A : ℝ) ^ 3 * (B : ℝ) ^ 7 + 110605 * (A : ℝ) ^ 2 * (B : ℝ) ^ 8 +
          22803 * (A : ℝ) * (B : ℝ) ^ 9 + 2073 * (B : ℝ) ^ 10 -
          42625 * (A : ℝ) ^ 8 - 383625 * (A : ℝ) ^ 7 * B -
          1464375 * (A : ℝ) ^ 6 * (B : ℝ) ^ 2 - 3089625 * (A : ℝ) ^ 5 * (B : ℝ) ^ 3 -
          3932775 * (A : ℝ) ^ 4 * (B : ℝ) ^ 4 - 3089625 * (A : ℝ) ^ 3 * (B : ℝ) ^ 5 -
          1464375 * (A : ℝ) ^ 2 * (B : ℝ) ^ 6 - 383625 * (A : ℝ) * (B : ℝ) ^ 7 -
          42625 * (B : ℝ) ^ 8 +
          353991 * (A : ℝ) ^ 6 + 2477937 * (A : ℝ) ^ 5 * B +
          6850767 * (A : ℝ) ^ 4 * (B : ℝ) ^ 2 + 9474465 * (A : ℝ) ^ 3 * (B : ℝ) ^ 3 +
          6850767 * (A : ℝ) ^ 2 * (B : ℝ) ^ 4 + 2477937 * (A : ℝ) * (B : ℝ) ^ 5 +
          353991 * (B : ℝ) ^ 6 -
          1494735 * (A : ℝ) ^ 4 - 7473675 * (A : ℝ) ^ 3 * B -
          12456125 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 - 7473675 * (A : ℝ) * (B : ℝ) ^ 3 -
          1494735 * (B : ℝ) ^ 4 +
          3284776 * (A : ℝ) ^ 2 + 9854328 * (A : ℝ) * B + 3284776 * (B : ℝ) ^ 2 -
          3680280) / 7484400 := by
  rw [twoPlayerBinomMoment_six_su]; dsimp only [f6Su, polyU]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

end ClosedFormBinomMoments

section Polynomiality

private lemma totalDegree_sub_le (p q : MvPolynomial (Fin 2) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    simpa only [neg_one_smul] using MvPolynomial.totalDegree_smul_le (-1 : ℝ) q
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left _ hneg)

private lemma totalDegree_eval₂_C_le {g : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (hg : ∀ j, (g j).totalDegree ≤ 1) (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, MvPolynomial.eval₂_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.eval₂_monomial]
  calc
    (MvPolynomial.C (p.coeff s) * s.prod fun i e ↦ g i ^ e).totalDegree
        ≤ (MvPolynomial.C (p.coeff s)).totalDegree +
            (s.prod fun i e ↦ g i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (∏ i ∈ s.support, g i ^ s i).totalDegree := by
          rw [MvPolynomial.totalDegree_C, zero_add]; rfl
    _ ≤ ∑ i ∈ s.support, (g i ^ s i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ s.support, s i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
    _ = s.sum fun _ e ↦ e := by simp only [mul_one]; rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

private lemma eval_eval₂_C (x : Fin 2 → ℝ) (g : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval x (MvPolynomial.eval₂ MvPolynomial.C g p) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (g j)) p := by
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by ext r; simp
  rw [hcomp, MvPolynomial.eval₂_id]

private lemma discrete_laplacian_pow (k : ℕ) (a : ℝ) :
    a ^ (k + 2) - (1 / 2 : ℝ) * ((a + 1) ^ (k + 2) + (a - 1) ^ (k + 2)) =
      -(((k + 2).choose k : ℝ)) * a ^ k -
        ∑ j ∈ Finset.range k,
          ((1 / 2 : ℝ) * ((k + 2).choose j : ℝ) * (1 + (-1 : ℝ) ^ (k + 2 - j))) * a ^ j := by
  have hplus : (a + 1) ^ (k + 2) =
      ∑ j ∈ Finset.range (k + 3), a ^ j * ((k + 2).choose j : ℝ) := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, mul_one]
  have hminus : (a - 1) ^ (k + 2) =
      ∑ j ∈ Finset.range (k + 3), a ^ j * (-1 : ℝ) ^ (k + 2 - j) * ((k + 2).choose j : ℝ) := by
    rw [sub_eq_add_neg, add_pow]
  rw [hplus, hminus, ← Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, show k + 2 - (k + 2) = 0 by omega,
    show k + 2 - (k + 1) = 1 by omega, show k + 2 - k = 2 by omega, Nat.choose_self]
  have hsum :
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
        (a ^ j * ((k + 2).choose j : ℝ) +
          a ^ j * (-1 : ℝ) ^ (k + 2 - j) * ((k + 2).choose j : ℝ)) =
        ∑ j ∈ Finset.range k,
          ((1 / 2 : ℝ) * ((k + 2).choose j : ℝ) * (1 + (-1 : ℝ) ^ (k + 2 - j))) * a ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hsum]

private lemma exists_discrete_antideriv_monomial (k : ℕ) :
    ∃ v : ℕ → ℝ, ∀ a : ℝ,
      (∑ m ∈ Finset.range (k + 2), v m * a ^ (m + 1)) -
        (1 / 2 : ℝ) * ((∑ m ∈ Finset.range (k + 2), v m * (a + 1) ^ (m + 1)) +
          (∑ m ∈ Finset.range (k + 2), v m * (a - 1) ^ (m + 1))) = a ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let c : ℝ := -(((k + 2).choose k : ℝ))
    have hc_ne : c ≠ 0 := by
      have : (0 : ℝ) < ((k + 2).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      dsimp only [c]; linarith
    let d : ℕ → ℝ := fun j ↦
      c⁻¹ * ((1 / 2 : ℝ) * ((k + 2).choose j : ℝ) * (1 + (-1 : ℝ) ^ (k + 2 - j)))
    let W : ℕ → ℕ → ℝ := fun j ↦ if h : j < k then (ih j h).choose else 0
    have hW : ∀ j < k, ∀ a : ℝ,
        (∑ m ∈ Finset.range (j + 2), W j m * a ^ (m + 1)) -
          (1 / 2 : ℝ) * ((∑ m ∈ Finset.range (j + 2), W j m * (a + 1) ^ (m + 1)) +
            (∑ m ∈ Finset.range (j + 2), W j m * (a - 1) ^ (m + 1))) = a ^ j :=
      fun j hj a ↦ by simpa only [W, hj, ↓reduceDIte] using (ih j hj).choose_spec a
    refine ⟨fun m ↦ (if m = k + 1 then c⁻¹ else 0) +
      ∑ j ∈ Finset.range k, if m < j + 2 then d j * W j m else 0, fun a ↦ ?_⟩
    have heval (x : ℝ) :
        ∑ m ∈ Finset.range (k + 2),
          ((if m = k + 1 then c⁻¹ else 0) +
            ∑ j ∈ Finset.range k, if m < j + 2 then d j * W j m else 0) * x ^ (m + 1) =
          c⁻¹ * x ^ (k + 2) +
            ∑ j ∈ Finset.range k, d j * ∑ m ∈ Finset.range (j + 2), W j m * x ^ (m + 1) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (k + 1)]
        · simp
        · intro m _ hm; simp [hm]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
      · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [Finset.mul_sum]
        calc
          ∑ m ∈ Finset.range (k + 2), (if m < j + 2 then d j * W j m else 0) * x ^ (m + 1)
              = ∑ m ∈ Finset.range (k + 2),
                  if m ∈ Finset.range (j + 2) then d j * (W j m * x ^ (m + 1)) else 0 :=
                Finset.sum_congr rfl fun m _ ↦ by simp only [Finset.mem_range]; split_ifs <;> ring
          _ = ∑ m ∈ Finset.range (j + 2), d j * (W j m * x ^ (m + 1)) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
    rw [heval a, heval (a + 1), heval (a - 1)]
    have hsub : ∀ f g h : ℕ → ℝ,
        (∑ j ∈ Finset.range k, d j * f j) -
          (1 / 2 : ℝ) * ((∑ j ∈ Finset.range k, d j * g j) +
            (∑ j ∈ Finset.range k, d j * h j)) =
          ∑ j ∈ Finset.range k, d j * (f j - (1 / 2 : ℝ) * (g j + h j)) := by
      intro f g h
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlap :
        (∑ j ∈ Finset.range k, d j * ∑ m ∈ Finset.range (j + 2), W j m * a ^ (m + 1)) -
          (1 / 2 : ℝ) *
            ((∑ j ∈ Finset.range k,
                d j * ∑ m ∈ Finset.range (j + 2), W j m * (a + 1) ^ (m + 1)) +
              (∑ j ∈ Finset.range k,
                d j * ∑ m ∈ Finset.range (j + 2), W j m * (a - 1) ^ (m + 1))) =
          ∑ j ∈ Finset.range k, d j * a ^ j := by
      rw [hsub]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hW j (Finset.mem_range.mp hj) a]
    have hc_mul :
        c⁻¹ * (a ^ (k + 2) - (1 / 2 : ℝ) * ((a + 1) ^ (k + 2) + (a - 1) ^ (k + 2))) =
          a ^ k - ∑ j ∈ Finset.range k, d j * a ^ j := by
      rw [discrete_laplacian_pow k a]
      change c⁻¹ * (c * a ^ k - _) = _
      rw [mul_sub, inv_mul_cancel_left₀ hc_ne, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; ring
    linarith [hlap, hc_mul]

private lemma exists_poly_discrete_poisson_step (p : MvPolynomial (Fin 2) ℝ) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ p.totalDegree + 2 ∧
      (∀ b : ℝ, MvPolynomial.eval ![0, b] q = 0) ∧
      (∀ a : ℝ, MvPolynomial.eval ![a, 0] q = 0) ∧
      (∀ a b : ℝ,
        MvPolynomial.eval ![a, b] q -
          (1 / 2 : ℝ) * (MvPolynomial.eval ![a + 1, b - 1] q +
            MvPolynomial.eval ![a - 1, b + 1] q) =
          (1 / 2 : ℝ) * (MvPolynomial.eval ![a + 1, b - 1] p +
            MvPolynomial.eval ![a - 1, b + 1] p)) := by
  let x0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hx0 : x0.totalDegree = 1 := MvPolynomial.totalDegree_X 0
  have hx1 : x1.totalDegree = 1 := MvPolynomial.totalDegree_X 1
  let gPlus : Fin 2 → MvPolynomial (Fin 2) ℝ := ![x0 + 1, x1 - x0 - 1]
  let gMinus : Fin 2 → MvPolynomial (Fin 2) ℝ := ![x0 - 1, x1 - x0 + 1]
  have hgPlus : ∀ j, (gPlus j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j
    · exact (MvPolynomial.totalDegree_add _ _).trans (by simp [hx0])
    · exact (totalDegree_sub_le _ _).trans
        (max_le ((totalDegree_sub_le _ _).trans (by simp [hx0, hx1])) (by simp))
  have hgMinus : ∀ j, (gMinus j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j
    · exact (totalDegree_sub_le _ _).trans (by simp [hx0])
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((totalDegree_sub_le _ _).trans (by simp [hx0, hx1])) (by simp))
  let r : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
      (MvPolynomial.eval₂ MvPolynomial.C gPlus p + MvPolynomial.eval₂ MvPolynomial.C gMinus p)
  have hr_deg : r.totalDegree ≤ p.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_eval₂_C_le hgPlus p) (totalDegree_eval₂_C_le hgMinus p))
  have hr_eval (a b : ℝ) :
      MvPolynomial.eval ![a, a + b] r =
        (1 / 2 : ℝ) * (MvPolynomial.eval ![a + 1, b - 1] p +
          MvPolynomial.eval ![a - 1, b + 1] p) := by
    dsimp only [r]; rw [map_mul, map_add, MvPolynomial.eval_C, eval_eval₂_C, eval_eval₂_C]
    have h1 : (fun j ↦ MvPolynomial.eval ![a, a + b] (gPlus j)) = ![a + 1, b - 1] := by
      ext j; fin_cases j <;> simp [gPlus, x0, x1]
    have h2 : (fun j ↦ MvPolynomial.eval ![a, a + b] (gMinus j)) = ![a - 1, b + 1] := by
      ext j; fin_cases j <;> simp [gMinus, x0, x1]
    rw [h1, h2]
  let W : ℕ → MvPolynomial (Fin 2) ℝ := fun k ↦
    x0 * ∑ m ∈ Finset.range (k + 2),
      MvPolynomial.C ((exists_discrete_antideriv_monomial k).choose m) * (x0 ^ m - x1 ^ m)
  have hW_deg (k : ℕ) : (W k).totalDegree ≤ k + 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [hx0]
    have hsum : (∑ m ∈ Finset.range (k + 2),
        MvPolynomial.C ((exists_discrete_antideriv_monomial k).choose m) *
          (x0 ^ m - x1 ^ m)).totalDegree ≤ k + 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
      have hmk : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_sub_le _ _).trans
        (max_le ((MvPolynomial.totalDegree_pow _ _).trans (by simp [hx0, hmk]))
          ((MvPolynomial.totalDegree_pow _ _).trans (by simp [hx1, hmk])))
    omega
  have hW_lap (k : ℕ) (a m : ℝ) :
      MvPolynomial.eval ![a, m] (W k) -
        (1 / 2 : ℝ) * (MvPolynomial.eval ![a + 1, m] (W k) +
          MvPolynomial.eval ![a - 1, m] (W k)) = a ^ k := by
    let v := (exists_discrete_antideriv_monomial k).choose
    have hev (t : ℝ) :
        MvPolynomial.eval ![t, m] (W k) =
          (∑ j ∈ Finset.range (k + 2), v j * t ^ (j + 1)) -
            t * ∑ j ∈ Finset.range (k + 2), v j * m ^ j := by
      dsimp only [W, v]
      rw [map_mul, map_sum, MvPolynomial.eval_X, Matrix.cons_val_zero, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x0, x1]; ring
    rw [hev a, hev (a + 1), hev (a - 1)]
    linarith [(exists_discrete_antideriv_monomial k).choose_spec a]
  let Q : MvPolynomial (Fin 2) ℝ :=
    ∑ s ∈ r.support, MvPolynomial.C (r.coeff s) * x1 ^ s 1 * W (s 0)
  have hQ_deg : Q.totalDegree ≤ p.totalDegree + 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
    have hs_deg : s 0 + s 1 ≤ r.totalDegree := by
      have h := MvPolynomial.le_totalDegree hs
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (r.coeff s) * x1 ^ s 1) (W (s 0))
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (r.coeff s)) (x1 ^ s 1)
    have h3 : (x1 ^ s 1).totalDegree ≤ s 1 := by
      simpa [hx1] using MvPolynomial.totalDegree_pow x1 (s 1)
    have h4 := hW_deg (s 0)
    rw [MvPolynomial.totalDegree_C] at h2
    omega
  have hQ_lap (a m : ℝ) :
      MvPolynomial.eval ![a, m] Q -
        (1 / 2 : ℝ) * (MvPolynomial.eval ![a + 1, m] Q +
          MvPolynomial.eval ![a - 1, m] Q) = MvPolynomial.eval ![a, m] r := by
    have hev (t : ℝ) :
        MvPolynomial.eval ![t, m] Q =
          ∑ s ∈ r.support, r.coeff s * m ^ s 1 * MvPolynomial.eval ![t, m] (W (s 0)) := by
      dsimp only [Q]; rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by simp [x1]
    rw [hev a, hev (a + 1), hev (a - 1), ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    conv_rhs => rw [r.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination r.coeff s * m ^ s 1 * hW_lap (s 0) a m
  let gBack : Fin 2 → MvPolynomial (Fin 2) ℝ := ![x0, x0 + x1]
  have hgBack : ∀ j, (gBack j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j
    · simp [gBack, hx0]
    · exact (MvPolynomial.totalDegree_add _ _).trans (by simp [hx0, hx1])
  let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.eval₂ MvPolynomial.C gBack Q
  have hq_eval (a b : ℝ) : MvPolynomial.eval ![a, b] q = MvPolynomial.eval ![a, a + b] Q := by
    dsimp only [q]; rw [eval_eval₂_C]
    have hvec : (fun j ↦ MvPolynomial.eval ![a, b] (gBack j)) = ![a, a + b] := by
      ext j; fin_cases j <;> simp [gBack, x0, x1]
    rw [hvec]
  refine ⟨q, (totalDegree_eval₂_C_le hgBack Q).trans hQ_deg, ?_, ?_, ?_⟩
  · intro b; rw [hq_eval, zero_add]; simp [Q, W, x0]
  · intro a; rw [hq_eval, add_zero]; simp [Q, W, x0, x1]
  · intro a b
    rw [hq_eval a b, hq_eval (a + 1) (b - 1), hq_eval (a - 1) (b + 1),
      show a + 1 + (b - 1) = a + b by ring, show a - 1 + (b + 1) = a + b by ring,
      hQ_lap a (a + b), hr_eval a b]

/-- **General polynomiality of two-player binomial moments**: for every `i : ℕ`, there exists a
bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` of total degree at most `2 * i` whose evaluation
at `(A, B)` equals `twoPlayerBinomMoment A B i` for all `A B : ℕ`. -/
theorem exists_poly_twoPlayerBinomMoment (i : ℕ) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 * i ∧
      ∀ A B : ℕ, MvPolynomial.eval ![(A : ℝ), (B : ℝ)] p = twoPlayerBinomMoment A B i := by
  induction i with
  | zero =>
    refine ⟨1, by simp, fun A B ↦ ?_⟩
    simp [twoPlayerBinomMoment_zero]
  | succ i ih =>
    obtain ⟨p, hp_deg, hp_eq⟩ := ih
    obtain ⟨q, hq_deg, hq0, hq1, hq_rec⟩ := exists_poly_discrete_poisson_step p
    refine ⟨q, by omega, fun A B ↦ ?_⟩
    exact (twoPlayerBinomMoment_eq_of_rec (Nat.succ_pos i)
      (fun a b ↦ MvPolynomial.eval ![a, b] q) (fun a b ↦ MvPolynomial.eval ![a, b] p)
      (fun a b ↦ (hp_eq a b).symm) hq0 hq1 hq_rec A B).symm

end Polynomiality

section ExplicitMoments

/-- Expected duration of the two-player fair gambler's ruin game: `E[D(A, B)] = A * B`. -/
theorem twoPlayerRawMoment_one (A B : ℕ) :
    twoPlayerRawMoment A B 1 = (A : ℝ) * B := by
  rw [twoPlayerRawMoment_eq_stirling]
  simp [Finset.sum_range_succ, Nat.stirlingSecond, twoPlayerBinomMoment_one]

private def fSu : ℕ → ℝ → ℝ → ℝ
  | 0, S, u => f0Su S u
  | 1, S, u => f1Su S u
  | 2, S, u => f2Su S u
  | 3, S, u => f3Su S u
  | 4, S, u => f4Su S u
  | 5, S, u => f5Su S u
  | _, S, u => f6Su S u

private lemma twoPlayerBinomMoment_eq_fSu {k : ℕ} (hk : k ≤ 6) (A B : ℕ) :
    twoPlayerBinomMoment A B k = fSu k (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · exact twoPlayerBinomMoment_zero_su A B
  · exact twoPlayerBinomMoment_one_su A B
  · exact twoPlayerBinomMoment_two_su A B
  · exact twoPlayerBinomMoment_three_su A B
  · exact twoPlayerBinomMoment_four_su A B
  · exact twoPlayerBinomMoment_five_su A B
  · exact twoPlayerBinomMoment_six_su A B
  · omega

private lemma twoPlayerCentralMoment_eq_su_div {n : ℕ} (hn : n ≤ 6) (d : ℝ) (M : ℝ → ℝ → ℝ)
    (hsu : ∀ S u : ℝ,
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (-u) ^ (n - j) *
          (∑ k ∈ Finset.range (j + 1),
            (Nat.stirlingSecond j k : ℝ) * (k.factorial : ℝ) * fSu k S u) =
        M S u / d)
    (A B : ℕ) : twoPlayerCentralMoment A B n = M (((A : ℝ) + B) ^ 2) ((A : ℝ) * B) / d := by
  rw [twoPlayerCentralMoment_eq_sum_rawMoment, twoPlayerRawMoment_one]
  have hsum :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (-((A : ℝ) * B)) ^ (n - j) * twoPlayerRawMoment A B j =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (-((A : ℝ) * B)) ^ (n - j) *
          (∑ k ∈ Finset.range (j + 1),
            (Nat.stirlingSecond j k : ℝ) * (k.factorial : ℝ) *
              fSu k (((A : ℝ) + B) ^ 2) ((A : ℝ) * B)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj6 : j ≤ 6 := by have := Finset.mem_range.mp hj; omega
    congr 1; rw [twoPlayerRawMoment_eq_stirling]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk6 : k ≤ 6 := by have := Finset.mem_range.mp hk; omega
    rw [twoPlayerBinomMoment_eq_fSu hk6]
  rw [hsum, hsu (((A : ℝ) + B) ^ 2) ((A : ℝ) * B)]

/-- Second central moment of the two-player gambler's ruin duration:
`m₂(D(A, B)) = A * B * (A^2 + B^2 - 2) / 3`. -/
theorem twoPlayerCentralMoment_two (A B : ℕ) :
    twoPlayerCentralMoment A B 2 =
      (A : ℝ) * B * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 - 2) / 3 := by
  rw [twoPlayerCentralMoment_eq_su_div (by omega) 3 (fun S u ↦ u * (S - 2 * u - 2)) (fun S u ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.stirlingSecond,
      Nat.factorial, fSu]
    norm_num only; dsimp only [f0Su, f1Su, f2Su, polyU]; ring)]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Variance of the two-player gambler's ruin duration:
`Var(D(A, B)) = A * B * (A^2 + B^2 - 2) / 3`. -/
theorem twoPlayer_variance_eq (A B : ℕ) :
    variance (fun ω ↦ (twoPlayerDuration ω : ℝ))
      (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel) =
      (A : ℝ) * B * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 - 2) / 3 := by
  rw [← centralMoment_two_eq_variance
      (twoPlayer_memLp A B 2).aestronglyMeasurable.aemeasurable,
    ← twoPlayerCentralMoment_def]
  exact twoPlayerCentralMoment_two A B

/-- Third central moment of the two-player gambler's ruin duration. -/
theorem twoPlayerCentralMoment_three (A B : ℕ) :
    twoPlayerCentralMoment A B 3 =
      (A : ℝ) * B *
        (3 * (A : ℝ) ^ 4 + 10 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 + 3 * (B : ℝ) ^ 4 -
          10 * (A : ℝ) ^ 2 - 10 * (B : ℝ) ^ 2 + 4) / 15 := by
  rw [twoPlayerCentralMoment_eq_su_div (by omega) 15
    (fun S u ↦ u * (3 * S ^ 2 - 12 * S * u + 16 * u ^ 2 - 10 * S + 20 * u + 4)) (fun S u ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.stirlingSecond,
        Nat.factorial, fSu]
      norm_num only; dsimp only [f0Su, f1Su, f2Su, f3Su, polyU]; ring)]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Fourth central moment of the two-player gambler's ruin duration. -/
theorem twoPlayerCentralMoment_four (A B : ℕ) :
    twoPlayerCentralMoment A B 4 =
      (A : ℝ) * B *
        (17 * (A : ℝ) ^ 6 + 35 * (A : ℝ) ^ 5 * B + 119 * (A : ℝ) ^ 4 * (B : ℝ) ^ 2 +
          70 * (A : ℝ) ^ 3 * (B : ℝ) ^ 3 + 119 * (A : ℝ) ^ 2 * (B : ℝ) ^ 4 +
          35 * (A : ℝ) * (B : ℝ) ^ 5 + 17 * (B : ℝ) ^ 6 -
          84 * (A : ℝ) ^ 4 - 140 * (A : ℝ) ^ 3 * B - 280 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 -
          140 * (A : ℝ) * (B : ℝ) ^ 3 - 84 * (B : ℝ) ^ 4 +
          84 * (A : ℝ) ^ 2 + 140 * (A : ℝ) * B + 84 * (B : ℝ) ^ 2 + 8) / 105 := by
  rw [twoPlayerCentralMoment_eq_su_div (by omega) 105
    (fun S u ↦ u * (17 * S ^ 3 - 67 * S ^ 2 * u + 132 * S * u ^ 2 - 132 * u ^ 3 -
      84 * S ^ 2 + 196 * S * u - 168 * u ^ 2 + 84 * S - 28 * u + 8)) (fun S u ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.stirlingSecond,
        Nat.factorial, fSu]
      norm_num only; dsimp only [f0Su, f1Su, f2Su, f3Su, f4Su, polyU]; ring)]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Fifth central moment of the two-player gambler's ruin duration. -/
theorem twoPlayerCentralMoment_five (A B : ℕ) :
    twoPlayerCentralMoment A B 5 =
      (A : ℝ) * B *
        (155 * (A : ℝ) ^ 8 + 630 * (A : ℝ) ^ 7 * B + 1860 * (A : ℝ) ^ 6 * (B : ℝ) ^ 2 +
          2730 * (A : ℝ) ^ 5 * (B : ℝ) ^ 3 + 3906 * (A : ℝ) ^ 4 * (B : ℝ) ^ 4 +
          2730 * (A : ℝ) ^ 3 * (B : ℝ) ^ 5 + 1860 * (A : ℝ) ^ 2 * (B : ℝ) ^ 6 +
          630 * (A : ℝ) * (B : ℝ) ^ 7 + 155 * (B : ℝ) ^ 8 -
          1020 * (A : ℝ) ^ 6 - 3360 * (A : ℝ) ^ 5 * B - 7140 * (A : ℝ) ^ 4 * (B : ℝ) ^ 2 -
          8400 * (A : ℝ) ^ 3 * (B : ℝ) ^ 3 - 7140 * (A : ℝ) ^ 2 * (B : ℝ) ^ 4 -
          3360 * (A : ℝ) * (B : ℝ) ^ 5 - 1020 * (B : ℝ) ^ 6 +
          1764 * (A : ℝ) ^ 4 + 5040 * (A : ℝ) ^ 3 * B + 5880 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 +
          5040 * (A : ℝ) * (B : ℝ) ^ 3 + 1764 * (B : ℝ) ^ 4 -
          440 * (A : ℝ) ^ 2 - 1680 * (A : ℝ) * B - 440 * (B : ℝ) ^ 2 - 144) / 945 := by
  rw [twoPlayerCentralMoment_eq_su_div (by omega) 945
    (fun S u ↦ u * (155 * S ^ 4 - 610 * S ^ 3 * u + 1180 * S ^ 2 * u ^ 2 - 1520 * S * u ^ 3 +
      1216 * u ^ 4 - 1020 * S ^ 3 + 2760 * S ^ 2 * u - 2880 * S * u ^ 2 + 1200 * u ^ 3 +
      1764 * S ^ 2 - 2016 * S * u - 672 * u ^ 2 - 440 * S - 800 * u - 144)) (fun S u ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.stirlingSecond,
        Nat.factorial, fSu]
      norm_num only; dsimp only [f0Su, f1Su, f2Su, f3Su, f4Su, f5Su, polyU]; ring)]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

/-- Sixth central moment of the two-player gambler's ruin duration. -/
theorem twoPlayerCentralMoment_six (A B : ℕ) :
    twoPlayerCentralMoment A B 6 =
      (A : ℝ) * B *
        (2073 * (A : ℝ) ^ 10 + 12573 * (A : ℝ) ^ 9 * B + 43780 * (A : ℝ) ^ 8 * (B : ℝ) ^ 2 +
          95040 * (A : ℝ) ^ 7 * (B : ℝ) ^ 3 + 154143 * (A : ℝ) ^ 6 * (B : ℝ) ^ 4 +
          172326 * (A : ℝ) ^ 5 * (B : ℝ) ^ 5 + 154143 * (A : ℝ) ^ 4 * (B : ℝ) ^ 6 +
          95040 * (A : ℝ) ^ 3 * (B : ℝ) ^ 7 + 43780 * (A : ℝ) ^ 2 * (B : ℝ) ^ 8 +
          12573 * (A : ℝ) * (B : ℝ) ^ 9 + 2073 * (B : ℝ) ^ 10 -
          17050 * (A : ℝ) ^ 8 - 86130 * (A : ℝ) ^ 7 * B -
          239250 * (A : ℝ) ^ 6 * (B : ℝ) ^ 2 - 418110 * (A : ℝ) ^ 5 * (B : ℝ) ^ 3 -
          498960 * (A : ℝ) ^ 4 * (B : ℝ) ^ 4 - 418110 * (A : ℝ) ^ 3 * (B : ℝ) ^ 5 -
          239250 * (A : ℝ) ^ 2 * (B : ℝ) ^ 6 - 86130 * (A : ℝ) * (B : ℝ) ^ 7 -
          17050 * (B : ℝ) ^ 8 +
          42636 * (A : ℝ) ^ 6 + 182028 * (A : ℝ) ^ 5 * B +
          367752 * (A : ℝ) ^ 4 * (B : ℝ) ^ 2 + 489720 * (A : ℝ) ^ 3 * (B : ℝ) ^ 3 +
          367752 * (A : ℝ) ^ 2 * (B : ℝ) ^ 4 + 182028 * (A : ℝ) * (B : ℝ) ^ 5 +
          42636 * (B : ℝ) ^ 6 -
          29040 * (A : ℝ) ^ 4 - 116160 * (A : ℝ) ^ 3 * B -
          143000 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 - 116160 * (A : ℝ) * (B : ℝ) ^ 3 -
          29040 * (B : ℝ) ^ 4 -
          3344 * (A : ℝ) ^ 2 - 528 * (A : ℝ) * B - 3344 * (B : ℝ) ^ 2 - 1440) / 10395 := by
  rw [twoPlayerCentralMoment_eq_su_div (by omega) 10395
    (fun S u ↦ u * (2073 * S ^ 5 - 8157 * S ^ 4 * u + 15751 * S ^ 3 * u ^ 2 -
      19830 * S ^ 2 * u ^ 3 + 18660 * S * u ^ 4 - 12440 * u ^ 5 - 17050 * S ^ 4 +
      50270 * S ^ 3 * u - 63470 * S ^ 2 * u ^ 2 + 36520 * S * u ^ 3 - 3080 * u ^ 4 +
      42636 * S ^ 3 - 73788 * S ^ 2 * u + 23364 * S * u ^ 2 + 33000 * u ^ 3 - 29040 * S ^ 2 +
      31240 * u ^ 2 - 3344 * S + 6160 * u - 1440)) (fun S u ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.stirlingSecond,
        Nat.factorial, fSu]
      norm_num only; dsimp only [f0Su, f1Su, f2Su, f3Su, f4Su, f5Su, f6Su, polyU]; ring)]
  congr 1; generalize (A : ℝ) = a, (B : ℝ) = b; ring

end ExplicitMoments

section EqualCapitalAndErratum

/-- Equal-capital expected duration for two players: `E[D(a, a)] = a^2`. -/
theorem twoPlayerRawMoment_one_diag (a : ℕ) :
    twoPlayerRawMoment a a 1 = (a : ℝ) ^ 2 := by
  rw [twoPlayerRawMoment_one]; ring

/-- Equal-capital variance for two players: `m₂(D(a, a)) = (2 / 3) * a^4 - (2 / 3) * a^2`. -/
theorem twoPlayerCentralMoment_two_diag (a : ℕ) :
    twoPlayerCentralMoment a a 2 = (2 / 3 : ℝ) * (a : ℝ) ^ 4 - (2 / 3 : ℝ) * (a : ℝ) ^ 2 := by
  rw [twoPlayerCentralMoment_two]; ring

/-- Equal-capital variance asymptotics: `m₂(D(a, a)) = (2 / 3) * a^4 + O(a^3)` as `a → ∞`. -/
theorem twoPlayerCentralMoment_two_diag_isBigO :
    (fun a : ℕ ↦ twoPlayerCentralMoment a a 2 - (2 / 3 : ℝ) * (a : ℝ) ^ 4) =O[atTop]
      (fun a : ℕ ↦ (a : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / 3, Filter.eventually_atTop.mpr ⟨1, fun a ha ↦ ?_⟩⟩
  rw [twoPlayerCentralMoment_two_diag]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := by linarith
  have hsub : (2 / 3 : ℝ) * (a : ℝ) ^ 4 - (2 / 3 : ℝ) * (a : ℝ) ^ 2 - (2 / 3 : ℝ) * (a : ℝ) ^ 4 =
      -((2 / 3 : ℝ) * (a : ℝ) ^ 2) := by ring
  rw [hsub, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hsq : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 := by nlinarith
  nlinarith

/-- Explicit value of the second central moment at `(A, B) = (2, 1)`: `m₂(D(2, 1)) = 2`. -/
theorem twoPlayerCentralMoment_two_one_two :
    twoPlayerCentralMoment 2 1 2 = 2 := by
  rw [twoPlayerCentralMoment_two]
  norm_num

/-- Evaluation of the printed central-moment sum with `E[D]^j` in place of `E[D^j]` at
`(A, B) = (2, 1)` and `i = 2`, which vanishes identically. -/
theorem twoPlayerCentralMoment_printed_rhs_two_one_two :
    ∑ j ∈ Finset.range 3,
      ((2 : ℕ).choose j : ℝ) * (-twoPlayerRawMoment 2 1 1) ^ (2 - j) *
        (twoPlayerRawMoment 2 1 1) ^ j = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [twoPlayerRawMoment_one]
  norm_num

/-- Counterexample showing that replacing `E[D(A, B)^j]` by `E[D(A, B)]^j` in the binomial
central-moment conversion formula is false at `(A, B) = (2, 1)` and `i = 2`. -/
theorem erratum_twoPlayerCentralMoment_printed_false :
    twoPlayerCentralMoment 2 1 2 ≠
      ∑ j ∈ Finset.range 3,
        ((2 : ℕ).choose j : ℝ) * (-twoPlayerRawMoment 2 1 1) ^ (2 - j) *
          (twoPlayerRawMoment 2 1 1) ^ j := by
  rw [twoPlayerCentralMoment_two_one_two, twoPlayerCentralMoment_printed_rhs_two_one_two]
  norm_num

end EqualCapitalAndErratum

end Papers.arxiv_2309_08762

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2302_00154.MachinMachine

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unit-Ball Reflection and Machin-Type Examples ($R_j(n, x)$)

This module completes the formalization of Sections 3.3 and 3.4 of Gasull, Luca, and Varona,
*Three essays on Machin's type formulas* (`arXiv:2302.00154v2`), under standard Lean axioms:
the unit-ball index reflection `machinUnitJ` reducing every argument $|R_{j_k}(n_k, x)| \neq 1$
strictly inside $(-1, 1)$ while preserving the zero-sum weights $r_k$, an explicit counterexample
to the coefficient-negation slip in Section 3.3, all seven remaining sporadic powers-of-two
Machin-type examples in $R_j(n, x)$ notation, the complex-power evaluation formulas for
$R_0, R_1, R_2, R_3$ via $(1 + i x)^n$, the Gaussian-integer verification principle and explicit
multiplications, and the higher-order small-Lehmer-measure examples at $x = 1 / 2$, $x = 1 / 28$,
$x = 1 / 42$, and $x = 9 / 550$.

## Main declarations

* `machinUnitJ`, `machinUnitJ_def`, `machinUnitJ_of_one_lt_abs`, `machinUnitJ_of_abs_le_one`,
  `abs_machinRat_machinUnitJ_lt_one`, `arctan_machinRat_machinUnitJ`,
  `machin_machine_unit_ball_reduction`, `machin_unit_ball_reduction_can_vanish`: unit-ball index
  selector $j'_k$, strict unit-interval containment, single-term $\pi / 2$ shift, repaired sum
  reduction preserving $\sum_k r_k = 0$, and an example where the rational multiple of $\pi$
  becomes $0$ after reflection.
* `machinFlip_negated_coeff_not_rat_mul_pi`: counterexample at $N = 2$, $r = (1, -1)$,
  $n = (1, 1)$, $j = (0, 3)$, $x = 2$ showing that negating $r_k$ on reflected terms violates
  $\sum_k r'_k = 0$ and produces $\arctan(1 / 2) - \arctan(1 / 3) \notin \mathbb{Q}\pi$.
* `machin_example_sporadic_three`, `machin_example_sporadic_four`,
  `machin_example_sporadic_five`, `machin_example_sporadic_six`,
  `machin_example_sporadic_seven`, `machin_example_sporadic_nine`,
  `machin_example_sporadic_ten`: the seven remaining sporadic two-power formulas in $R_j$ notation.
* `machinR_zero_eq_im_div_re`, `machinR_one_eq_re_add_im_div`,
  `machinR_two_eq_neg_re_div_im`, `machinR_three_eq_im_sub_re_div`: complex $(1 + i x)^n$
  evaluation formulas for $R_0, R_1, R_2, R_3$.
* `gaussianInt_check_gi`, `gaussianInt_check_gi2`, `two_term_machin_of_gaussianInt`,
  `machin_example_gi2`, `isRationalMachinFormula_gi2`: Gaussian-integer checks and the $(22, 17)$
  rational Machin-like formula at $x = 1 / 2$.
* `n_mul_arctan_sub_arctan_machinR_three`, `machin_example_inv_28`,
  `isRationalMachinFormula_inv_28`, `machin_example_inv_42`, `machin_example_nine_div_550`:
  small-angle $R_3(n, x)$ identity and higher-order examples at $x = 1 / 28$, $1 / 42$, $9 / 550$.

## Source correspondence

`Machin-three-issues-final.tex` (`arXiv:2302.00154v2`,
Sections 3.3–3.4, lines 956–1131):
* Section 3.3 unit-ball reflection (`\label{eq:jj'}`, `\label{eq:atant}`, lines 956–971):
  `machinUnitJ`, `abs_machinRat_machinUnitJ_lt_one`, `arctan_machinRat_machinUnitJ`,
  `machin_machine_unit_ball_reduction`, `machin_unit_ball_reduction_can_vanish`,
  `machinFlip_negated_coeff_not_rat_mul_pi`.
* Section 3.4 sporadic powers-of-two list (lines 996–1022, items 3–7, 9–10):
  `machin_example_sporadic_three` through `machin_example_sporadic_ten`.
* `\label{eq:GI2}` and Gaussian-integer identities (lines 1042–1063):
  `gaussianInt_check_gi`, `gaussianInt_check_gi2`, `two_term_machin_of_gaussianInt`,
  `machin_example_gi2`, `isRationalMachinFormula_gi2`.
* Higher-order small-measure examples at $x = 1 / 28$, $x = 1 / 42$, $x = 9 / 550$
  (lines 1051–1058, 1078–1087): `n_mul_arctan_sub_arctan_machinR_three`, `machin_example_inv_28`,
  `isRationalMachinFormula_inv_28`, `machin_example_inv_42`, `machin_example_nine_div_550`.
* Complex $(1 + i x)^n$ evaluation formulas (lines 1094–1130): `machinR_zero_eq_im_div_re`,
  `machinR_one_eq_re_add_im_div`, `machinR_two_eq_neg_re_div_im`, `machinR_three_eq_im_sub_re_div`.

## Formalization notes

In `arXiv:2302.00154v2`, Section 3.3, page 13 (line 970 of `Machin-three-issues-final.tex`), when
replacing $R_{j_k}(n_k, x)$ with $|R_{j_k}(n_k, x)| > 1$ by
$R_{j'_k}(n_k, x) = -1 / R_{j_k}(n_k, x)$, the prose states that "since
$\arctan(-1 / t) = -\arctan(1 / t)$, the corresponding $r_k$ in the condition
$\sum_{k=1}^N r_k = 0$ on the coefficients becomes $-r_k$." Combining
$\arctan(-1 / t) = -\arctan(1 / t)$ with
$\arctan(1 / t) = \mathrm{sgn}(t)\frac{\pi}{2} - \arctan(t)$ cancels the two minus signs on
$\arctan(t)$, giving
$\arctan(R_{j'_k}(n_k, x)) = \arctan(R_{j_k}(n_k, x)) - \mathrm{sgn}(R_{j_k}(n_k, x))\frac{\pi}{2}$;
thus the weight $r_k$ and the zero-sum condition $\sum_{k=1}^N r_k = 0$ remain unchanged
(`machin_machine_unit_ball_reduction`). At $N = 2$, $r = (1, -1)$, $n = (1, 1)$, $j = (0, 3)$,
$x = 2$, only $k = 0$ has $|R_0(1, 2)| = 2 > 1$ while $|R_3(1, 2)| = 1 / 3 < 1$; negating $r_0$
gives $r' = (-1, -1)$ with $\sum r'_k = -2 \neq 0$ and
$-\arctan(R_2(1, 2)) - \arctan(R_3(1, 2)) = \arctan(1 / 2) - \arctan(1 / 3) \notin \mathbb{Q}\pi$
(`machinFlip_negated_coeff_not_rat_mul_pi`).
-/

public section

namespace Papers.arxiv_2302_00154

open Real Polynomial

/-! ### Unit-ball index reflection and sign-preservation repair -/

/-- Unit-ball index selector replacing `j` by `machinFlip j` whenever `1 < |machinRat j n x|`,
and leaving `j` unchanged otherwise. -/
noncomputable def machinUnitJ (j : Fin 4) (n : ℕ) (x : ℚ) : Fin 4 :=
  if 1 < |machinRat j n x| then machinFlip j else j

/-- Definitional formula for `machinUnitJ`. -/
theorem machinUnitJ_def (j : Fin 4) (n : ℕ) (x : ℚ) :
    machinUnitJ j n x = if 1 < |machinRat j n x| then machinFlip j else j := by
  unfold machinUnitJ; rfl

/-- When `1 < |machinRat j n x|`, `machinUnitJ j n x` flips `j` to `machinFlip j`. -/
@[simp, grind =]
theorem machinUnitJ_of_one_lt_abs {j : Fin 4} {n : ℕ} {x : ℚ} (h : 1 < |machinRat j n x|) :
    machinUnitJ j n x = machinFlip j := by
  rw [machinUnitJ_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- When `|machinRat j n x| ≤ 1`, `machinUnitJ j n x` leaves `j` unchanged. -/
@[simp, grind =]
theorem machinUnitJ_of_abs_le_one {j : Fin 4} {n : ℕ} {x : ℚ} (h : |machinRat j n x| ≤ 1) :
    machinUnitJ j n x = j := by
  rw [machinUnitJ_def]; exact ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (not_lt.mpr h)

private lemma aeval_machinRDenPoly_machinFlip_ne_zero {j : Fin 4} {n : ℕ} {x : ℚ}
    (hgt : 1 < |machinRat j n x|) : aeval x (machinRDenPoly (machinFlip j) n) ≠ 0 := by
  have hne : machinRat j n x ≠ 0 := abs_pos.mp (zero_lt_one.trans hgt)
  rw [machinRat_def] at hne
  have hnum : aeval x (machinRNumPoly j n) ≠ 0 := (div_ne_zero_iff.mp hne).1
  rcases j with ⟨_ | _ | _ | _ | j, hj⟩
  · change aeval x (machinRNumPoly 0 n) ≠ 0 at hnum
    rw [show machinFlip ⟨0, hj⟩ = 2 by rw [machinFlip_def]; ext; simp, machinRDenPoly_two]
    rwa [machinRNumPoly_zero] at hnum
  · change aeval x (machinRNumPoly 1 n) ≠ 0 at hnum
    rw [show machinFlip ⟨1, hj⟩ = 3 by rw [machinFlip_def]; ext; simp, machinRDenPoly_three,
      map_add, add_comm]
    rwa [machinRNumPoly_one, map_add] at hnum
  · change aeval x (machinRNumPoly 2 n) ≠ 0 at hnum
    rw [show machinFlip ⟨2, hj⟩ = 0 by rw [machinFlip_def]; ext; simp, machinRDenPoly_zero]
    rwa [machinRNumPoly_two, map_neg, neg_ne_zero] at hnum
  · change aeval x (machinRNumPoly 3 n) ≠ 0 at hnum
    rw [show machinFlip ⟨3, hj⟩ = 1 by rw [machinFlip_def]; ext; simp, machinRDenPoly_one,
      map_sub, ← neg_ne_zero, neg_sub]
    rwa [machinRNumPoly_three, map_sub] at hnum
  · omega

/-- Away from denominator poles, whenever `|machinRat j n x| ≠ 1`, replacing `j` by
`machinUnitJ j n x` avoids denominator poles and places `machinRat (machinUnitJ j n x) n x`
strictly inside `(-1, 1)`. -/
theorem abs_machinRat_machinUnitJ_lt_one {j : Fin 4} {n : ℕ} {x : ℚ}
    (hden : aeval x (machinRDenPoly j n) ≠ 0) (hne : |machinRat j n x| ≠ 1) :
    aeval x (machinRDenPoly (machinUnitJ j n x) n) ≠ 0 ∧
      |machinRat (machinUnitJ j n x) n x| < 1 := by
  rw [machinUnitJ_def]; split_ifs with hgt
  · exact ⟨aeval_machinRDenPoly_machinFlip_ne_zero hgt, abs_machinRat_machinFlip_lt_one hgt⟩
  · exact ⟨hden, lt_of_le_of_ne (not_lt.mp hgt) hne⟩

/-- Single-term arctangent identity for `machinUnitJ`: away from denominator poles, reflecting an
out-of-ball argument avoids denominator poles and preserves `+arctan (machinRat j n x)` up to
`-sign (machinRat j n x) * (π / 2)`. -/
theorem arctan_machinRat_machinUnitJ {j : Fin 4} {n : ℕ} {x : ℚ}
    (hden : aeval x (machinRDenPoly j n) ≠ 0) :
    aeval x (machinRDenPoly (machinUnitJ j n x) n) ≠ 0 ∧
      arctan (machinRat (machinUnitJ j n x) n x : ℝ) = arctan (machinRat j n x : ℝ) -
        (if 1 < |machinRat j n x| then Real.sign (machinRat j n x : ℝ) else 0) * (π / 2) := by
  rw [machinUnitJ_def]; split_ifs with hgt
  · have hne0 : machinR j n (x : ℝ) ≠ 0 := by
      rw [← cast_machinRat]; exact Rat.cast_ne_zero.mpr (abs_pos.mp (zero_lt_one.trans hgt))
    exact ⟨aeval_machinRDenPoly_machinFlip_ne_zero hgt, by
      rw [cast_machinRat, cast_machinRat, arctan_machinR_machinFlip hne0]⟩
  · exact ⟨hden, by simp⟩

/-- Repaired unit-ball reduction for Machin-machine linear combinations: replacing each index
`j k` by `machinUnitJ (j k) (n k) x` avoids denominator poles, puts every rational argument
strictly inside `(-1, 1)`, shifts the weighted sum by a rational multiple of `π / 2` with the
same unchanged weights `r k` (`∑ k, r k = 0`), and yields a rational multiple of `π`. -/
theorem machin_machine_unit_ball_reduction {N : ℕ} (r : Fin N → ℤ) (hr : ∑ k, r k = 0)
    (n : Fin N → ℕ) (hn : ∀ k, 1 ≤ n k) (j : Fin N → Fin 4) (x : ℚ)
    (hx : ∀ k, aeval x (machinRDenPoly (j k) (n k)) ≠ 0)
    (habs : ∀ k, |machinRat (j k) (n k) x| ≠ 1) :
    (∀ k, aeval x (machinRDenPoly (machinUnitJ (j k) (n k) x) (n k)) ≠ 0) ∧
      (∀ k, |machinRat (machinUnitJ (j k) (n k) x) (n k) x| < 1) ∧
      (∃ s : ℚ,
        (∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) *
            arctan (machinRat (machinUnitJ (j k) (n k) x) (n k) x : ℝ)) -
          (∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) * arctan (machinRat (j k) (n k) x : ℝ)) =
            (s : ℝ) * (π / 2)) ∧
      ∃ q' : ℚ, ∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) *
        arctan (machinRat (machinUnitJ (j k) (n k) x) (n k) x : ℝ) = (q' : ℝ) * π := by
  have hden' : ∀ k, aeval x (machinRDenPoly (machinUnitJ (j k) (n k) x) (n k)) ≠ 0 :=
    fun k ↦ (abs_machinRat_machinUnitJ_lt_one (hx k) (habs k)).1
  refine ⟨hden', fun k ↦ (abs_machinRat_machinUnitJ_lt_one (hx k) (habs k)).2, ?_,
    machin_machine_rat_mul_pi r hr n hn (fun k ↦ machinUnitJ (j k) (n k) x) x hden'⟩
  let σ : Fin N → ℚ := fun k ↦
    if 1 < |machinRat (j k) (n k) x| then (if 0 < machinRat (j k) (n k) x then 1 else -1) else 0
  have hσ (k : Fin N) : (σ k : ℝ) =
      if 1 < |machinRat (j k) (n k) x| then Real.sign (machinRat (j k) (n k) x : ℝ) else 0 := by
    dsimp only [σ]; split_ifs with hgt hpos
    · rw [Rat.cast_one, Real.sign_of_pos (by exact_mod_cast hpos)]
    · have hne : machinRat (j k) (n k) x ≠ 0 := abs_pos.mp (zero_lt_one.trans hgt)
      have hneg : machinRat (j k) (n k) x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      rw [Rat.cast_neg, Rat.cast_one, Real.sign_of_neg (by exact_mod_cast hneg)]
    · exact Rat.cast_zero
  have harctan (k : Fin N) := (arctan_machinRat_machinUnitJ (hx k)).2
  refine ⟨-∑ k : Fin N, ((r k : ℚ) / (n k : ℚ)) * σ k, ?_⟩
  rw [← Finset.sum_sub_distrib]; simp only [harctan, ← hσ]; push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma machinRat_zero_one (x : ℚ) : machinRat 0 1 x = x := by
  rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_zero_one]

/-- Explicit example where unit-ball reflection turns `(1 / 2) * π` into `0 * π`: at `r = ![1, -1]`,
`n = ![1, 1]`, `j = ![0, 2]`, `x = 2`, the original sum is `π / 2` and the reflected sum is `0`. -/
theorem machin_unit_ball_reduction_can_vanish :
    arctan (machinRat 0 1 2 : ℝ) - arctan (machinRat 2 1 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) * π ∧
      arctan (machinRat (machinUnitJ 0 1 2) 1 2 : ℝ) -
        arctan (machinRat (machinUnitJ 2 1 2) 1 2 : ℝ) = (0 : ℝ) * π := by
  have hr0 : machinRat 0 1 2 = 2 := machinRat_zero_one 2
  have hr2 : machinRat 2 1 2 = -1 / 2 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_two_eq_neg_one_div, machinR_zero_one]
    norm_num
  have hu0 : machinUnitJ 0 1 2 = 2 := by
    rw [machinUnitJ_of_one_lt_abs (by rw [hr0]; norm_num), machinFlip_def]; decide
  have hu2 : machinUnitJ 2 1 2 = 2 := machinUnitJ_of_abs_le_one (by rw [hr2]; norm_num)
  refine ⟨?_, by rw [hu0, hu2]; ring⟩
  rw [hr0, hr2]; push_cast
  have hinv := arctan_one_div_eq_sign_mul_pi_div_two_sub (x := (2 : ℝ)) (by norm_num)
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)] at hinv
  rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, arctan_neg]; linarith

/-- Counterexample at `N = 2`, `r = ![1, -1]`, `n = ![1, 1]`, `j = ![0, 3]`, `x = 2` refuting
coefficient negation under unit-ball reflection: `|machinRat 0 1 2| = 2 > 1` is reflected to
`machinRat 2 1 2 = -1 / 2` while `|machinRat 3 1 2| = 1 / 3 < 1` is unreflected; keeping `r 0 = 1`
gives `(-1 / 4) * π`, whereas negating `r 0` to `-1` breaks the zero-sum condition and yields
`-arctan (machinRat 2 1 2) - arctan (machinRat 3 1 2) ∉ ℚ * π`. -/
theorem machinFlip_negated_coeff_not_rat_mul_pi :
    (∀ k : Fin 2, aeval (2 : ℚ) (machinRDenPoly (![0, 3] k) 1) ≠ 0 ∧
        |machinRat (![0, 3] k) 1 2| ≠ 1) ∧
      1 < |machinRat 0 1 2| ∧ |machinRat 3 1 2| < 1 ∧
      arctan (machinRat (machinUnitJ 0 1 2) 1 2 : ℝ) -
          arctan (machinRat (machinUnitJ 3 1 2) 1 2 : ℝ) = ((-1 / 4 : ℚ) : ℝ) * π ∧
      ∑ k : Fin 2, (![-1, -1] : Fin 2 → ℤ) k ≠ 0 ∧
      ∀ q : ℚ, -arctan (machinRat 2 1 2 : ℝ) - arctan (machinRat 3 1 2 : ℝ) ≠ (q : ℝ) * π := by
  have hr0 : machinRat 0 1 2 = 2 := machinRat_zero_one 2
  have hr2 : machinRat 2 1 2 = -1 / 2 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_two_eq_neg_one_div, machinR_zero_one]
    norm_num
  have hr3 : machinRat 3 1 2 = 1 / 3 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_one]
    norm_num
  have hd0 : aeval (2 : ℚ) (machinRDenPoly 0 1) ≠ 0 := by
    rw [machinRDenPoly_zero, machinDenomPoly_one, map_one]; exact one_ne_zero
  have hd3 : aeval (2 : ℚ) (machinRDenPoly 3 1) ≠ 0 := by
    rw [machinRDenPoly_three, machinNumerPoly_one, machinDenomPoly_one, map_add, aeval_X, map_one]
    norm_num
  have hu0 : machinUnitJ 0 1 2 = 2 := by
    rw [machinUnitJ_of_one_lt_abs (by rw [hr0]; norm_num), machinFlip_def]; decide
  have hu3 : machinUnitJ 3 1 2 = 3 := machinUnitJ_of_abs_le_one (by rw [hr3]; norm_num)
  refine ⟨fun k ↦ ?_, by rw [hr0]; norm_num, by rw [hr3]; norm_num, ?_, by decide, ?_⟩
  · fin_cases k
    · exact ⟨hd0, by simp [hr0]⟩
    · exact ⟨hd3, by simp [hr3]⟩
  · rw [hu0, hu3, hr2, hr3]; push_cast
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, arctan_neg]; linarith [euler_two_term_formula]
  · intro q hq; rw [hr2, hr3] at hq; push_cast at hq
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, arctan_neg, neg_neg] at hq
    have hhalf : arctan ((1 / 2 : ℚ) : ℝ) = (((q + 1 / 4) / 2 : ℚ) : ℝ) * π := by
      push_cast; linarith [euler_two_term_formula]
    have hmem := arctan_rat_eq_rat_mul_pi_iff.mp ⟨(q + 1 / 4) / 2, hhalf⟩
    norm_num at hmem

/-! ### Remaining seven sporadic powers-of-two Machin-type examples in $R_j$ notation -/

private lemma two_mul_arctan_inv_three : 2 * arctan (1 / 3 : ℝ) = arctan (3 / 4 : ℝ) := by
  rw [two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num

private lemma three_mul_arctan_inv_three_sub :
    3 * arctan (1 / 3 : ℝ) - arctan (2 / 11 : ℝ) = π / 4 := by
  have h3 : 3 * arctan (1 / 3 : ℝ) = arctan (13 / 9 : ℝ) := by
    rw [show (3 : ℝ) * arctan (1 / 3) = 2 * arctan (1 / 3) + arctan (1 / 3) by ring,
      two_mul_arctan_inv_three, arctan_add (by norm_num)]; congr 1; norm_num
  rw [h3, sub_eq_add_neg, ← arctan_neg, arctan_add (by norm_num),
    show ((13 / 9 : ℝ) + -(2 / 11)) / (1 - (13 / 9) * -(2 / 11)) = 1 by norm_num, arctan_one]

/-- Two-power Machin-type identity at `x = 3`:
`-(3 / 2) * arctan (R_0(2, 3)) + arctan (R_3(3, 3)) = π / 4`, giving
`-(1) * arctan (2 / 11) + (3 / 2) * arctan (3 / 4) = π / 4`. -/
theorem machin_example_sporadic_three :
    machinRat 0 2 3 = -3 / 4 ∧ machinRat 3 3 3 = -2 / 11 ∧
      -(3 / 2 : ℝ) * arctan (machinRat 0 2 3 : ℝ) + arctan (machinRat 3 3 3 : ℝ) = π / 4 ∧
      -(1 : ℝ) * arctan (2 / 11 : ℝ) + (3 / 2 : ℝ) * arctan (3 / 4 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 2 3 = -3 / 4 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_zero_two]; norm_num
  have hr3 : machinRat 3 3 3 = -2 / 11 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_three]
    norm_num
  have hval : -(1 : ℝ) * arctan (2 / 11 : ℝ) + (3 / 2 : ℝ) * arctan (3 / 4 : ℝ) = π / 4 := by
    linarith [two_mul_arctan_inv_three, three_mul_arctan_inv_three_sub]
  refine ⟨hr0, hr3, ?_, hval⟩; rw [hr0, hr3]; push_cast
  rw [show (-3 : ℝ) / 4 = -(3 / 4) by ring, show (-2 : ℝ) / 11 = -(2 / 11) by ring,
    arctan_neg, arctan_neg]; linarith

/-- Two-power Machin-type identity at `x = 2`:
`-arctan (R_0(3, 2)) + 3 * arctan (R_3(1, 2)) = π / 4`, giving
`-arctan (2 / 11) + 3 * arctan (1 / 3) = π / 4`. -/
theorem machin_example_sporadic_four :
    machinRat 0 3 2 = 2 / 11 ∧ machinRat 3 1 2 = 1 / 3 ∧
      -arctan (machinRat 0 3 2 : ℝ) + 3 * arctan (machinRat 3 1 2 : ℝ) = π / 4 ∧
      -arctan (2 / 11 : ℝ) + 3 * arctan (1 / 3 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 3 2 = 2 / 11 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_zero_three]; norm_num
  have hr3 : machinRat 3 1 2 = 1 / 3 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_one]
    norm_num
  have hval : -arctan (2 / 11 : ℝ) + 3 * arctan (1 / 3 : ℝ) = π / 4 := by
    linarith [three_mul_arctan_inv_three_sub]
  exact ⟨hr0, hr3, by rw [hr0, hr3]; push_cast; exact hval, hval⟩

/-- Two-power Machin-type identity at `x = 2 / 3`:
`(4 / 3) * arctan (R_0(1, 2 / 3)) - (1 / 3) * arctan (R_1(4, 2 / 3)) = π / 4`, giving
`(4 / 3) * arctan (2 / 3) + (1 / 3) * arctan (1 / 239) = π / 4`. -/
theorem machin_example_sporadic_five :
    machinRat 0 1 (2 / 3) = 2 / 3 ∧ machinRat 1 4 (2 / 3) = -1 / 239 ∧
      (4 / 3 : ℝ) * arctan (machinRat 0 1 (2 / 3) : ℝ) -
          (1 / 3 : ℝ) * arctan (machinRat 1 4 (2 / 3) : ℝ) = π / 4 ∧
      (4 / 3 : ℝ) * arctan (2 / 3 : ℝ) + (1 / 3 : ℝ) * arctan (1 / 239 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 1 (2 / 3) = 2 / 3 := machinRat_zero_one (2 / 3)
  have hr1 : machinRat 1 4 (2 / 3) = -1 / 239 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_one_four]; norm_num
  have h23 : arctan (2 / 3 : ℝ) + arctan (1 / 5 : ℝ) = π / 4 := by
    rw [arctan_add (by norm_num),
      show ((2 / 3 : ℝ) + 1 / 5) / (1 - (2 / 3) * (1 / 5)) = 1 by norm_num, arctan_one]
  have hval : (4 / 3 : ℝ) * arctan (2 / 3 : ℝ) + (1 / 3 : ℝ) * arctan (1 / 239 : ℝ) = π / 4 := by
    linarith [machin_two_term_formula, h23]
  refine ⟨hr0, hr1, ?_, hval⟩
  rw [hr0, hr1]; push_cast; rw [show (-1 : ℝ) / 239 = -(1 / 239) by ring, arctan_neg]; linarith

/-- Two-power Machin-type identity at `x = 2`:
`(1 / 2) * arctan (R_0(3, 2)) - (3 / 2) * arctan (R_2(1, 2)) = π / 4`, giving
`(1 / 2) * arctan (2 / 11) + (3 / 2) * arctan (1 / 2) = π / 4`. -/
theorem machin_example_sporadic_six :
    machinRat 0 3 2 = 2 / 11 ∧ machinRat 2 1 2 = -1 / 2 ∧
      (1 / 2 : ℝ) * arctan (machinRat 0 3 2 : ℝ) -
          (3 / 2 : ℝ) * arctan (machinRat 2 1 2 : ℝ) = π / 4 ∧
      (1 / 2 : ℝ) * arctan (2 / 11 : ℝ) + (3 / 2 : ℝ) * arctan (1 / 2 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 3 2 = 2 / 11 := machin_example_sporadic_four.1
  have hr2 : machinRat 2 1 2 = -1 / 2 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_two_eq_neg_one_div, machinR_zero_one]
    norm_num
  have hval : (1 / 2 : ℝ) * arctan (2 / 11 : ℝ) + (3 / 2 : ℝ) * arctan (1 / 2 : ℝ) = π / 4 := by
    linarith [euler_two_term_formula, three_mul_arctan_inv_three_sub]
  refine ⟨hr0, hr2, ?_, hval⟩
  rw [hr0, hr2]; push_cast; rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, arctan_neg]; linarith

/-- Two-power Machin-type identity at `x = 2 / 5`:
`2 * arctan (R_0(1, 2 / 5)) - arctan (R_3(2, 2 / 5)) = π / 4`, giving
`2 * arctan (2 / 5) + arctan (1 / 41) = π / 4`. -/
theorem machin_example_sporadic_seven :
    machinRat 0 1 (2 / 5) = 2 / 5 ∧ machinRat 3 2 (2 / 5) = -1 / 41 ∧
      2 * arctan (machinRat 0 1 (2 / 5) : ℝ) - arctan (machinRat 3 2 (2 / 5) : ℝ) = π / 4 ∧
      2 * arctan (2 / 5 : ℝ) + arctan (1 / 41 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 1 (2 / 5) = 2 / 5 := machinRat_zero_one (2 / 5)
  have hr3 : machinRat 3 2 (2 / 5) = -1 / 41 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_two]
    norm_num
  have h25 : 2 * arctan (2 / 5 : ℝ) = arctan (20 / 21 : ℝ) := by
    rw [two_mul_arctan (by norm_num) (by norm_num)]; congr 1; norm_num
  have hval : 2 * arctan (2 / 5 : ℝ) + arctan (1 / 41 : ℝ) = π / 4 := by
    rw [h25, arctan_add (by norm_num),
      show ((20 / 21 : ℝ) + 1 / 41) / (1 - (20 / 21) * (1 / 41)) = 1 by norm_num, arctan_one]
  refine ⟨hr0, hr3, ?_, hval⟩
  rw [hr0, hr3]; push_cast; rw [show (-1 : ℝ) / 41 = -(1 / 41) by ring, arctan_neg]; linarith

/-- Two-power Machin-type identity at `x = 3`:
`-(1 / 2) * arctan (R_0(2, 3)) + arctan (R_3(1, 3)) = π / 4`, giving
`(1 / 2) * arctan (3 / 4) + arctan (1 / 2) = π / 4`. -/
theorem machin_example_sporadic_nine :
    machinRat 0 2 3 = -3 / 4 ∧ machinRat 3 1 3 = 1 / 2 ∧
      -(1 / 2 : ℝ) * arctan (machinRat 0 2 3 : ℝ) + arctan (machinRat 3 1 3 : ℝ) = π / 4 ∧
      (1 / 2 : ℝ) * arctan (3 / 4 : ℝ) + arctan (1 / 2 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 2 3 = -3 / 4 := machin_example_sporadic_three.1
  have hr3 : machinRat 3 1 3 = 1 / 2 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_three_eq_neg_one_div, machinR_one_one]
    norm_num
  have hval : (1 / 2 : ℝ) * arctan (3 / 4 : ℝ) + arctan (1 / 2 : ℝ) = π / 4 := by
    linarith [two_mul_arctan_inv_three, euler_two_term_formula]
  refine ⟨hr0, hr3, ?_, hval⟩
  rw [hr0, hr3]; push_cast; rw [show (-3 : ℝ) / 4 = -(3 / 4) by ring, arctan_neg]; linarith

/-- Two-power Machin-type identity at `x = 2`:
`2 * arctan (R_0(3, 2)) - 3 * arctan (R_1(2, 2)) = π / 4`, giving
`2 * arctan (2 / 11) + 3 * arctan (1 / 7) = π / 4`. -/
theorem machin_example_sporadic_ten :
    machinRat 0 3 2 = 2 / 11 ∧ machinRat 1 2 2 = -1 / 7 ∧
      2 * arctan (machinRat 0 3 2 : ℝ) - 3 * arctan (machinRat 1 2 2 : ℝ) = π / 4 ∧
      2 * arctan (2 / 11 : ℝ) + 3 * arctan (1 / 7 : ℝ) = π / 4 := by
  have hr0 : machinRat 0 3 2 = 2 / 11 := machin_example_sporadic_four.1
  have hr1 : machinRat 1 2 2 = -1 / 7 := by
    rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_one_two]; norm_num
  have hval : 2 * arctan (2 / 11 : ℝ) + 3 * arctan (1 / 7 : ℝ) = π / 4 := by
    linarith [hutton_two_term_formula, three_mul_arctan_inv_three_sub]
  refine ⟨hr0, hr1, ?_, hval⟩
  rw [hr0, hr1]; push_cast; rw [show (-1 : ℝ) / 7 = -(1 / 7) by ring, arctan_neg]; linarith

/-! ### Complex `(1 + i x)^n` evaluation formulas for $R_0, R_1, R_2, R_3$ -/

/-- Complex-power evaluation formula `R_0(n, x) = Im((1 + I * x)^n) / Re((1 + I * x)^n)`. -/
theorem machinR_zero_eq_im_div_re (n : ℕ) (x : ℝ) :
    machinR 0 n x = ((1 + Complex.I * (x : ℂ)) ^ n).im / ((1 + Complex.I * (x : ℂ)) ^ n).re := by
  simpa using (complex_im_div_re_pow_eq_machinR 0 n x).symm

/-- Complex-power evaluation formula
`R_1(n, x) = (Re((1 + I * x)^n) + Im((1 + I * x)^n)) / (Re((1 + I * x)^n) - Im((1 + I * x)^n))`. -/
theorem machinR_one_eq_re_add_im_div (n : ℕ) (x : ℝ) :
    machinR 1 n x =
      (((1 + Complex.I * (x : ℂ)) ^ n).re + ((1 + Complex.I * (x : ℂ)) ^ n).im) /
        (((1 + Complex.I * (x : ℂ)) ^ n).re - ((1 + Complex.I * (x : ℂ)) ^ n).im) := by
  rw [← complex_im_div_re_pow_eq_machinR 1 n x]
  simp only [Fin.val_one, pow_one, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  congr 1 <;> ring

/-- Complex-power evaluation formula `R_2(n, x) = -Re((1 + I * x)^n) / Im((1 + I * x)^n)`. -/
theorem machinR_two_eq_neg_re_div_im (n : ℕ) (x : ℝ) :
    machinR 2 n x = -((1 + Complex.I * (x : ℂ)) ^ n).re / ((1 + Complex.I * (x : ℂ)) ^ n).im := by
  rw [machinR_two_eq_neg_one_div, machinR_zero_eq_im_div_re, neg_div, one_div_div, neg_div]

/-- Complex-power evaluation formula
`R_3(n, x) = (Im((1 + I * x)^n) - Re((1 + I * x)^n)) / (Re((1 + I * x)^n) + Im((1 + I * x)^n))`. -/
theorem machinR_three_eq_im_sub_re_div (n : ℕ) (x : ℝ) :
    machinR 3 n x =
      (((1 + Complex.I * (x : ℂ)) ^ n).im - ((1 + Complex.I * (x : ℂ)) ^ n).re) /
        (((1 + Complex.I * (x : ℂ)) ^ n).re + ((1 + Complex.I * (x : ℂ)) ^ n).im) := by
  rw [machinR_three_eq_neg_one_div, machinR_one_eq_re_add_im_div, neg_div, one_div_div, ← neg_div]
  congr 1; ring

private lemma gaussianInt_pow_re_im (n : ℕ) {a b : ℤ} (hb : b ≠ 0) :
    (((⟨b, a⟩ : GaussianInt) ^ n).re : ℝ) =
        (b : ℝ) ^ n * ((1 + Complex.I * (((a : ℚ) / (b : ℚ) : ℝ) : ℂ)) ^ n).re ∧
      (((⟨b, a⟩ : GaussianInt) ^ n).im : ℝ) =
        (b : ℝ) ^ n * ((1 + Complex.I * (((a : ℚ) / (b : ℚ) : ℝ) : ℂ)) ^ n).im := by
  have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hpow : (((⟨b, a⟩ : GaussianInt) ^ n : GaussianInt) : ℂ) =
      (((b : ℝ) ^ n : ℝ) : ℂ) * (1 + Complex.I * (((a : ℚ) / (b : ℚ) : ℝ) : ℂ)) ^ n := by
    rw [map_pow, GaussianInt.toComplex_def', Complex.ofReal_pow, Complex.ofReal_intCast, ← mul_pow]
    congr 1; push_cast; field_simp [hbC]
  have hre := congrArg Complex.re hpow; have him := congrArg Complex.im hpow
  rw [← GaussianInt.intCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  rw [← GaussianInt.intCast_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  exact ⟨hre, him⟩

private lemma machinRat_two_eq_of_gaussianInt (n : ℕ) {a b : ℤ} (hb : b ≠ 0) :
    machinRat 2 n ((a : ℚ) / (b : ℚ)) =
      -(((⟨b, a⟩ : GaussianInt) ^ n).re : ℚ) / (((⟨b, a⟩ : GaussianInt) ^ n).im : ℚ) := by
  have hbn : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n (Int.cast_ne_zero.mpr hb)
  obtain ⟨hre, him⟩ := gaussianInt_pow_re_im n hb
  rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_two_eq_neg_re_div_im]
  push_cast at hre him ⊢; rw [hre, him, ← mul_neg, mul_div_mul_left _ _ hbn, neg_div]

private lemma machinRat_three_eq_of_gaussianInt (n : ℕ) {a b : ℤ} (hb : b ≠ 0) :
    machinRat 3 n ((a : ℚ) / (b : ℚ)) =
      ((((⟨b, a⟩ : GaussianInt) ^ n).im - ((⟨b, a⟩ : GaussianInt) ^ n).re : ℤ) : ℚ) /
        ((((⟨b, a⟩ : GaussianInt) ^ n).re + ((⟨b, a⟩ : GaussianInt) ^ n).im : ℤ) : ℚ) := by
  have hbn : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n (Int.cast_ne_zero.mpr hb)
  obtain ⟨hre, him⟩ := gaussianInt_pow_re_im n hb
  rw [← Rat.cast_inj (α := ℝ), cast_machinRat, machinR_three_eq_im_sub_re_div]
  push_cast at hre him ⊢; rw [hre, him, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hbn]

/-! ### Gaussian-integer verification and the `(22, 17)` Machin-like formula -/

private lemma two_add_I_pow :
    (⟨2, 1⟩ : GaussianInt) ^ 17 = ⟨-24478, 873121⟩ ∧
      (⟨2, 1⟩ : GaussianInt) ^ 22 = ⟨-34867797, -34182196⟩ := by
  have h2 : (⟨2, 1⟩ : GaussianInt) ^ 2 = ⟨3, 4⟩ := by ext <;> simp [sq]
  have h4 : (⟨2, 1⟩ : GaussianInt) ^ 4 = ⟨-7, 24⟩ := by
    rw [show 4 = 2 + 2 from rfl, pow_add, h2]; ext <;> simp
  have h6 : (⟨2, 1⟩ : GaussianInt) ^ 6 = ⟨-117, 44⟩ := by
    rw [show 6 = 2 + 4 from rfl, pow_add, h2, h4]; ext <;> simp
  have h8 : (⟨2, 1⟩ : GaussianInt) ^ 8 = ⟨-527, -336⟩ := by
    rw [show 8 = 4 + 4 from rfl, pow_add, h4]; ext <;> simp
  have h16 : (⟨2, 1⟩ : GaussianInt) ^ 16 = ⟨164833, 354144⟩ := by
    rw [show 16 = 8 + 8 from rfl, pow_add, h8]; ext <;> simp
  exact ⟨by rw [show 17 = 16 + 1 from rfl, pow_add, pow_one, h16]; ext <;> simp,
    by rw [show 22 = 16 + 6 from rfl, pow_add, h16, h6]; ext <;> simp⟩

/-- Gaussian-integer factorization `(7 + i)^5 * (79 + 3i)^2 = 2^3 * 5^10 * (1 + i)`
underlying `5 * arctan (1 / 7) + 2 * arctan (3 / 79) = π / 4`. -/
theorem gaussianInt_check_gi :
    (⟨7, 1⟩ : GaussianInt) ^ 5 * (⟨79, 3⟩ : GaussianInt) ^ 2 =
      2 ^ 3 * 5 ^ 10 * (⟨1, 1⟩ : GaussianInt) := by decide

/-- Gaussian-integer factorization
`(873121 + 24478i)^22 * (69049993 + 685601i)^17 = 2^8 * 5^374 * (1 + i)`
underlying `22 * arctan (24478 / 873121) + 17 * arctan (685601 / 69049993) = π / 4`. -/
theorem gaussianInt_check_gi2 :
    (⟨873121, 24478⟩ : GaussianInt) ^ 22 * (⟨69049993, 685601⟩ : GaussianInt) ^ 17 =
      2 ^ 8 * 5 ^ 374 * (⟨1, 1⟩ : GaussianInt) := by
  have hb1 : (⟨873121, 24478⟩ : GaussianInt) = ⟨0, -1⟩ * (⟨2, 1⟩ : GaussianInt) ^ 17 := by
    rw [two_add_I_pow.1]; ext <;> simp
  have hconj : (⟨2, -1⟩ : GaussianInt) ^ 22 = ⟨-34867797, 34182196⟩ := by
    have hs := congrArg star two_add_I_pow.2; rw [star_pow] at hs; simpa [Zsqrtd.star_mk] using hs
  have hb2 : (⟨69049993, 685601⟩ : GaussianInt) = ⟨-1, -1⟩ * (⟨2, -1⟩ : GaussianInt) ^ 22 := by
    rw [hconj]; ext <;> simp
  have h5 : (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 := by ext <;> simp
  have hunit : (⟨0, -1⟩ : GaussianInt) ^ 22 * (⟨-1, -1⟩ : GaussianInt) ^ 17 = 2 ^ 8 * ⟨1, 1⟩ := by
    rw [show 22 = 2 * 11 from rfl, pow_mul, show (⟨0, -1⟩ : GaussianInt) ^ 2 = -1 by decide,
      show 17 = 4 * 4 + 1 from rfl, pow_add, pow_mul, pow_one,
      show (⟨-1, -1⟩ : GaussianInt) ^ 4 = -4 by decide]; decide
  rw [hb1, hb2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 17 * 22 = 374 from rfl]
  generalize (374 : ℕ) = e
  calc (⟨0, -1⟩ : GaussianInt) ^ 22 * (⟨2, 1⟩ : GaussianInt) ^ e *
        ((⟨-1, -1⟩ : GaussianInt) ^ 17 * (⟨2, -1⟩ : GaussianInt) ^ e)
      = ((⟨0, -1⟩ : GaussianInt) ^ 22 * (⟨-1, -1⟩ : GaussianInt) ^ 17) *
          ((⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩) ^ e := by rw [mul_pow]; ring
    _ = 2 ^ 8 * 5 ^ e * ⟨1, 1⟩ := by rw [hunit, h5]; ring

private lemma complex_add_I_eq_div_cos_mul_exp {b a : ℝ} (hb : 0 < b) :
    (b : ℂ) + (a : ℂ) * Complex.I =
      ((b / cos (arctan (a / b)) : ℝ) : ℂ) * Complex.exp (Complex.I * arctan (a / b)) := by
  let θ : ℝ := arctan (a / b); have hc : 0 < cos θ := cos_arctan_pos (a / b)
  have hsin : sin θ = cos θ * (a / b) := by
    have ht := tan_arctan (a / b); rw [tan_eq_sin_div_cos, div_eq_iff hc.ne'] at ht; linarith
  change (b : ℂ) + (a : ℂ) * Complex.I = ((b / cos θ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hsin] <;>
    field_simp [hc.ne', hb.ne'] <;> ring

/-- Two-term Gaussian-integer verification criterion: if `(b₁ + a₁ i)^k₁ * (b₂ + a₂ i)^k₂`
is a positive integer multiple `c * (1 + i)` in `GaussianInt` (`b₁, b₂, c > 0`, `a₁, a₂ ≥ 0`) and
`k₁ * (a₁ / b₁) + k₂ * (a₂ / b₂) < 7 * π / 4`, then
`k₁ * arctan (a₁ / b₁) + k₂ * arctan (a₂ / b₂) = π / 4`. -/
theorem two_term_machin_of_gaussianInt {b₁ a₁ b₂ a₂ c : ℤ} {k₁ k₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc : 0 < c) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : (k₁ : ℝ) * ((a₁ : ℝ) / (b₁ : ℝ)) + (k₂ : ℝ) * ((a₂ : ℝ) / (b₂ : ℝ)) < 7 * π / 4)
    (hgi : (⟨b₁, a₁⟩ : GaussianInt) ^ k₁ * (⟨b₂, a₂⟩ : GaussianInt) ^ k₂ =
      (c : GaussianInt) * ⟨1, 1⟩) :
    (k₁ : ℝ) * arctan ((a₁ : ℝ) / (b₁ : ℝ)) + (k₂ : ℝ) * arctan ((a₂ : ℝ) / (b₂ : ℝ)) =
      π / 4 := by
  let θ₁ : ℝ := arctan ((a₁ : ℝ) / (b₁ : ℝ)); let θ₂ : ℝ := arctan ((a₂ : ℝ) / (b₂ : ℝ))
  have hb₁R : (0 : ℝ) < (b₁ : ℝ) := Int.cast_pos.mpr hb₁
  have hb₂R : (0 : ℝ) < (b₂ : ℝ) := Int.cast_pos.mpr hb₂
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  let r₁ : ℝ := (b₁ : ℝ) / cos θ₁; let r₂ : ℝ := (b₂ : ℝ) / cos θ₂
  let r₀ : ℝ := 1 / cos (arctan ((1 : ℝ) / 1))
  have hr₁ : 0 < r₁ := div_pos hb₁R (cos_arctan_pos _)
  have hr₂ : 0 < r₂ := div_pos hb₂R (cos_arctan_pos _)
  have hr₀ : 0 < r₀ := div_pos one_pos (cos_arctan_pos _)
  have hC := congrArg GaussianInt.toComplex hgi
  simp only [map_mul, map_pow, map_intCast, GaussianInt.toComplex_def'] at hC
  rw [show (b₁ : ℂ) = ((b₁ : ℝ) : ℂ) by simp, show (a₁ : ℂ) = ((a₁ : ℝ) : ℂ) by simp,
    show (b₂ : ℂ) = ((b₂ : ℝ) : ℂ) by simp, show (a₂ : ℂ) = ((a₂ : ℝ) : ℂ) by simp,
    show (1 : ℤ) = ((1 : ℝ) : ℂ) by simp,
    complex_add_I_eq_div_cos_mul_exp hb₁R, complex_add_I_eq_div_cos_mul_exp hb₂R,
    complex_add_I_eq_div_cos_mul_exp one_pos, mul_pow, mul_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hC
  change ((r₁ ^ k₁ : ℝ) : ℂ) * Complex.exp ((k₁ : ℂ) * (Complex.I * (θ₁ : ℂ))) *
      (((r₂ ^ k₂ : ℝ) : ℂ) * Complex.exp ((k₂ : ℂ) * (Complex.I * (θ₂ : ℂ)))) =
    (c : ℂ) * ((r₀ : ℂ) * Complex.exp (Complex.I * ↑(arctan ((1 : ℝ) / 1)))) at hC
  have h_rearr : (((r₁ ^ k₁ * r₂ ^ k₂ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ↑((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂))) =
        (((c : ℝ) * r₀ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(π / 4)) := by
    have h1 : arctan ((1 : ℝ) / 1) = π / 4 := by rw [div_one, arctan_one]
    have hadd : Complex.exp (Complex.I * ↑((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂)) =
        Complex.exp ((k₁ : ℂ) * (Complex.I * (θ₁ : ℂ))) *
          Complex.exp ((k₂ : ℂ) * (Complex.I * (θ₂ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hadd, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast, ← h1]
    linear_combination hC
  let R₁ : ℝ := r₁ ^ k₁ * r₂ ^ k₂; let R₂ : ℝ := (c : ℝ) * r₀
  have hR₁ : 0 < R₁ := mul_pos (pow_pos hr₁ k₁) (pow_pos hr₂ k₂)
  have hR₂ : 0 < R₂ := mul_pos hcR hr₀
  have hnorm := congrArg norm h_rearr
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hR₁.le, Real.norm_of_nonneg hR₂.le, mul_comm Complex.I, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one] at hnorm
  change R₁ = R₂ at hnorm; change (R₁ : ℂ) * _ = (R₂ : ℂ) * _ at h_rearr; rw [hnorm] at h_rearr
  refine Real.eq_of_exp_I_mul_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₂.ne') h_rearr) ?_
  have hq₁ : 0 ≤ (a₁ : ℝ) / (b₁ : ℝ) := div_nonneg (Int.cast_nonneg_iff.mpr ha₁) hb₁R.le
  have hq₂ : 0 ≤ (a₂ : ℝ) / (b₂ : ℝ) := div_nonneg (Int.cast_nonneg_iff.mpr ha₂) hb₂R.le
  have hθ₁_0 : 0 ≤ θ₁ := arctan_nonneg.mpr hq₁; have hθ₂_0 : 0 ≤ θ₂ := arctan_nonneg.mpr hq₂
  have hle_sum : (k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂ ≤
      (k₁ : ℝ) * ((a₁ : ℝ) / (b₁ : ℝ)) + (k₂ : ℝ) * ((a₂ : ℝ) / (b₂ : ℝ)) :=
    add_le_add (mul_le_mul_of_nonneg_left (arctan_le_self hq₁) (Nat.cast_nonneg k₁))
      (mul_le_mul_of_nonneg_left (arctan_le_self hq₂) (Nat.cast_nonneg k₂))
  have h0_sum : 0 ≤ (k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂ := by positivity
  exact abs_lt.mpr ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- Higher-order `(22, 17)` Machin-like identity at `x = 1 / 2`:
`22 * arctan (R_2(17, 1 / 2)) - 17 * arctan (R_3(22, 1 / 2)) = π / 4`, giving
`22 * arctan (24478 / 873121) + 17 * arctan (685601 / 69049993) = π / 4`. -/
theorem machin_example_gi2 :
    machinRat 2 17 (1 / 2) = 24478 / 873121 ∧ machinRat 3 22 (1 / 2) = -685601 / 69049993 ∧
      22 * arctan (machinRat 2 17 (1 / 2) : ℝ) -
          17 * arctan (machinRat 3 22 (1 / 2) : ℝ) = π / 4 ∧
      22 * arctan (24478 / 873121 : ℝ) + 17 * arctan (685601 / 69049993 : ℝ) = π / 4 := by
  have hr2 : machinRat 2 17 (1 / 2) = 24478 / 873121 := by
    have h := machinRat_two_eq_of_gaussianInt 17 (a := 1) (b := 2) (by decide)
    rw [two_add_I_pow.1] at h; simpa using h.trans (by norm_num)
  have hr3 : machinRat 3 22 (1 / 2) = -685601 / 69049993 := by
    have h := machinRat_three_eq_of_gaussianInt 22 (a := 1) (b := 2) (by decide)
    rw [two_add_I_pow.2] at h; simpa using h.trans (by norm_num)
  have hval : 22 * arctan (24478 / 873121 : ℝ) + 17 * arctan (685601 / 69049993 : ℝ) = π / 4 := by
    have hc (e : ℕ) : ((2 ^ 8 * 5 ^ e : ℤ) : GaussianInt) = 2 ^ 8 * 5 ^ e := by push_cast; rfl
    have hc_pos : (0 : ℤ) < 2 ^ 8 * 5 ^ 374 :=
      mul_pos (by decide : (0 : ℤ) < 2 ^ 8) (pow_pos (by decide : (0 : ℤ) < 5) 374)
    simpa using two_term_machin_of_gaussianInt (b₁ := 873121) (a₁ := 24478) (b₂ := 69049993)
      (a₂ := 685601) (c := 2 ^ 8 * 5 ^ 374) (k₁ := 22) (k₂ := 17)
      (by decide) (by decide) hc_pos (by decide) (by decide)
      (by linarith [pi_gt_three]) (by rw [hc 374]; exact gaussianInt_check_gi2)
  refine ⟨hr2, hr3, ?_, hval⟩; rw [hr2, hr3]; push_cast
  rw [show (-685601 : ℝ) / 69049993 = -(685601 / 69049993) by ring, arctan_neg]; linarith

/-- The `(22, 17)` formula `22 * arctan (24478 / 873121) + 17 * arctan (685601 / 69049993) = π / 4`
satisfies `IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_gi2 :
    IsRationalMachinFormula ![22, 17] ![24478, 685601] ![873121, 69049993] := by
  rw [isRationalMachinFormula_iff]; refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; exact machin_example_gi2.2.2.2

/-! ### Small-angle $R_3(n, x)$ identity and higher-order examples -/

/-- Whenever `-(π / 4) < n * arctan x < 3 * π / 4`, `R_3(n, x)` avoids poles and satisfies
`n * arctan x - arctan (R_3(n, x)) = π / 4`. -/
theorem n_mul_arctan_sub_arctan_machinR_three {n : ℕ} {x : ℝ}
    (hlo : -(π / 4) < (n : ℝ) * arctan x) (hhi : (n : ℝ) * arctan x < 3 * π / 4) :
    aeval x (machinRDenPoly 3 n) ≠ 0 ∧ (n : ℝ) * arctan x - arctan (machinR 3 n x) = π / 4 := by
  have hθ_lo : -(π / 2) < (n : ℝ) * arctan x - π / 4 := by linarith
  have hθ_hi : (n : ℝ) * arctan x - π / 4 < π / 2 := by linarith
  have hcos_θ : 0 < cos ((n : ℝ) * arctan x - π / 4) := cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have hangle : (n : ℝ) * arctan x + ((3 : Fin 4) : ℕ) * π / 4 =
      ((n : ℝ) * arctan x - π / 4) + π := by
    change (n : ℝ) * arctan x + (3 : ℕ) * π / 4 = ((n : ℝ) * arctan x - π / 4) + π
    push_cast; ring
  have hden : aeval x (machinRDenPoly 3 n) ≠ 0 := by
    rw [ne_eq, aeval_machinRDenPoly_eq_zero_iff_cos_eq_zero, hangle, cos_add_pi]
    exact neg_ne_zero.mpr hcos_θ.ne'
  exact ⟨hden, by rw [(machinR_eq_tan hden).2, hangle, tan_add_pi, arctan_tan hθ_lo hθ_hi]; ring⟩

private lemma abs_machinR_three_lt_one_of_pos_lt_pi_div_two {n : ℕ} {x : ℝ}
    (hlo : 0 < (n : ℝ) * arctan x) (hhi : (n : ℝ) * arctan x < π / 2) :
    |machinR 3 n x| < 1 := by
  have h := (n_mul_arctan_sub_arctan_machinR_three (n := n) (x := x)
    (by linarith [pi_pos]) (by linarith [pi_pos])).2
  have hat_lo : arctan (-1 : ℝ) < arctan (machinR 3 n x) := by
    rw [arctan_neg, arctan_one]; linarith
  have hat_hi : arctan (machinR 3 n x) < arctan 1 := by rw [arctan_one]; linarith
  exact abs_lt.mpr ⟨not_le.mp fun hle ↦ by linarith [arctan_le_arctan_iff.mpr hle],
    not_le.mp fun hle ↦ by linarith [arctan_le_arctan_iff.mpr hle]⟩

/-- Higher-order Machin-like identity at `n = 22`, `x = 1 / 28`:
`22 * arctan (R_0(1, 1 / 28)) - arctan (R_3(22, 1 / 28)) = π / 4`, with explicit evaluation of
`R_3(22, 1 / 28)`. -/
theorem machin_example_inv_28 :
    machinRat 3 22 (1 / 28) =
        -1744507482180328366854565127 / 98646395734210062276153190241239 ∧
      22 * arctan (machinRat 0 1 (1 / 28) : ℝ) - arctan (machinRat 3 22 (1 / 28) : ℝ) = π / 4 ∧
      22 * arctan (1 / 28 : ℝ) +
        arctan (1744507482180328366854565127 / 98646395734210062276153190241239 : ℝ) = π / 4 := by
  have hz2 : (⟨28, 1⟩ : GaussianInt) ^ 2 = ⟨783, 56⟩ := by ext <;> simp [sq]
  have hz4 : (⟨28, 1⟩ : GaussianInt) ^ 4 = ⟨609953, 87696⟩ := by
    rw [show 4 = 2 + 2 from rfl, pow_add, hz2]; ext <;> simp
  have hz6 : (⟨28, 1⟩ : GaussianInt) ^ 6 = ⟨472682223, 102823336⟩ := by
    rw [show 6 = 2 + 4 from rfl, pow_add, hz2, hz4]; ext <;> simp
  have hz8 : (⟨28, 1⟩ : GaussianInt) ^ 8 = ⟨364352073793, 106980876576⟩ := by
    rw [show 8 = 4 + 4 from rfl, pow_add, hz4]; ext <;> simp
  have hz16 : (⟨28, 1⟩ : GaussianInt) ^ 16 =
      ⟨121307525724290371923073, 77957408473317154345536⟩ := by
    rw [show 16 = 8 + 8 from rfl, pow_add, hz8]; ext <;> simp
  have hz22 : (⟨28, 1⟩ : GaussianInt) ^ 22 =
      ⟨49324070120846121302260022403183, 49322325613363940973893167838056⟩ := by
    rw [show 22 = 16 + 6 from rfl, pow_add, hz16, hz6]; ext <;> simp
  have hr3 : machinRat 3 22 (1 / 28) =
      -1744507482180328366854565127 / 98646395734210062276153190241239 := by
    have h := machinRat_three_eq_of_gaussianInt 22 (a := 1) (b := 28) (by decide)
    rw [hz22] at h; simpa using h.trans (by norm_num)
  have hat0 : 0 ≤ arctan (1 / 28 : ℝ) := arctan_nonneg.mpr (by norm_num)
  have hat1 : arctan (1 / 28 : ℝ) ≤ 1 / 28 := arctan_le_self (by norm_num)
  have hmain := (n_mul_arctan_sub_arctan_machinR_three (n := 22) (x := (1 / 28 : ℝ))
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])).2
  have hR : 22 * arctan (machinRat 0 1 (1 / 28) : ℝ) -
      arctan (machinRat 3 22 (1 / 28) : ℝ) = π / 4 := by
    rw [cast_machinRat, cast_machinRat, machinR_zero_one]; simpa using hmain
  refine ⟨hr3, hR, ?_⟩
  have hval := hR; rw [machinRat_zero_one, hr3] at hval; push_cast at hval
  rw [show (-1744507482180328366854565127 : ℝ) / 98646395734210062276153190241239 =
      -(1744507482180328366854565127 / 98646395734210062276153190241239) by ring,
    arctan_neg] at hval; linarith

/-- The `(22, 1)` formula at `x = 1 / 28` satisfies `IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_inv_28 :
    IsRationalMachinFormula ![22, 1] ![1, 1744507482180328366854565127]
      ![28, 98646395734210062276153190241239] := by
  rw [isRationalMachinFormula_iff]; refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; linarith [machin_example_inv_28.2.2]

/-- Higher-order small-measure Machin-like identity at `n = 33`, `x = 1 / 42`:
`R_3(33, 1 / 42)` avoids poles, lies strictly inside `(-1, 1)`, and satisfies
`33 * arctan (R_0(1, 1 / 42)) - arctan (R_3(33, 1 / 42)) = π / 4`. -/
theorem machin_example_inv_42 :
    aeval (1 / 42 : ℚ) (machinRDenPoly 3 33) ≠ 0 ∧ |machinRat 3 33 (1 / 42)| < 1 ∧
      33 * arctan (machinRat 0 1 (1 / 42) : ℝ) - arctan (machinRat 3 33 (1 / 42) : ℝ) = π / 4 := by
  have hat_pos : 0 < arctan (1 / 42 : ℝ) := arctan_pos.mpr (by norm_num)
  have hat_le : arctan (1 / 42 : ℝ) ≤ 1 / 42 := arctan_le_self (by norm_num)
  obtain ⟨hden, hmain⟩ := n_mul_arctan_sub_arctan_machinR_three (n := 33) (x := (1 / 42 : ℝ))
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have habs : |machinR 3 33 (1 / 42 : ℝ)| < 1 :=
    abs_machinR_three_lt_one_of_pos_lt_pi_div_two (by linarith) (by linarith [pi_gt_three])
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · have hq := aeval_machinRDenPoly_rat 3 33 (1 / 42 : ℚ); rw [h0, Rat.cast_zero] at hq
    exact hden (by simpa using hq)
  · rw [← Rat.cast_lt (K := ℝ), Rat.cast_abs, Rat.cast_one, cast_machinRat]; simpa using habs
  · rw [cast_machinRat, cast_machinRat, machinR_zero_one]; simpa using hmain

/-- Higher-order small-measure Machin-like identity at `n = 48`, `x = 9 / 550`:
`R_3(48, 9 / 550)` avoids poles, lies strictly inside `(-1, 1)`, and satisfies
`48 * arctan (R_0(1, 9 / 550)) - arctan (R_3(48, 9 / 550)) = π / 4`. -/
theorem machin_example_nine_div_550 :
    aeval (9 / 550 : ℚ) (machinRDenPoly 3 48) ≠ 0 ∧ |machinRat 3 48 (9 / 550)| < 1 ∧
      48 * arctan (machinRat 0 1 (9 / 550) : ℝ) -
        arctan (machinRat 3 48 (9 / 550) : ℝ) = π / 4 := by
  have hat_pos : 0 < arctan (9 / 550 : ℝ) := arctan_pos.mpr (by norm_num)
  have hat_le : arctan (9 / 550 : ℝ) ≤ 9 / 550 := arctan_le_self (by norm_num)
  obtain ⟨hden, hmain⟩ := n_mul_arctan_sub_arctan_machinR_three (n := 48) (x := (9 / 550 : ℝ))
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have habs : |machinR 3 48 (9 / 550 : ℝ)| < 1 :=
    abs_machinR_three_lt_one_of_pos_lt_pi_div_two (by linarith) (by linarith [pi_gt_three])
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · have hq := aeval_machinRDenPoly_rat 3 48 (9 / 550 : ℚ); rw [h0, Rat.cast_zero] at hq
    exact hden (by simpa using hq)
  · rw [← Rat.cast_lt (K := ℝ), Rat.cast_abs, Rat.cast_one, cast_machinRat]; simpa using habs
  · rw [cast_machinRat, cast_machinRat, machinR_zero_one]; simpa using hmain

end Papers.arxiv_2302_00154
